/* Keep platform layouts and constants in the system headers. Rust sees only
 * this fixed ABI, never an assumed Darwin/Linux stat or dirent layout. */
#include <sys/stat.h>
#include <sys/types.h>
#ifdef __APPLE__
#include <sys/attr.h>
#include <mach/thread_info.h>
#endif
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>
#include <limits.h>
#include <string.h>
#include <stdio.h>

/* Abort mode never returns from the panic handler. Thread-local state lets
 * a hook query its own thread and prevents recursive hooks from taking locks. */
static _Thread_local _Bool panic_active;

_Bool __urc_panic_begin(void) {
    if (panic_active) return 0;
    panic_active = 1;
    return 1;
}

_Bool __urc_panic_active(void) {
    return panic_active;
}

int __urc_tls_key_new(void (*destroy)(void *),uintptr_t *out) {
    pthread_key_t key;
    int result=pthread_key_create(&key,destroy);
    if (!result) *out=(uintptr_t)key;
    return result;
}
void *__urc_tls_get(uintptr_t key) { return pthread_getspecific((pthread_key_t)key); }
int __urc_tls_set(uintptr_t key,void *value) { return pthread_setspecific((pthread_key_t)key,value); }

/* Logical Rust IDs must not be recycled when pthread_t values are reused.
 * Darwin clears slots (including no-destructor keys) during thread exit.
 * Restore the logical ID on destructor passes so other TLS destructors
 * still see the same thread identity. The ID has no allocated payload. */
static _Atomic uintptr_t next_thread_id=1;
static pthread_once_t thread_id_once=PTHREAD_ONCE_INIT;
static pthread_key_t thread_id_key;
static void preserve_thread_id(void *id) {
    if (pthread_setspecific(thread_id_key,id)) abort();
}
static void create_thread_id_key(void) {
    if (pthread_key_create(&thread_id_key,preserve_thread_id)) abort();
}
uintptr_t __urc_next_thread_id(void) {
    uintptr_t id=atomic_fetch_add_explicit(&next_thread_id,1,memory_order_relaxed);
    if (!id) abort();
    return id;
}
void __urc_set_thread_id(uintptr_t id) {
    if (pthread_once(&thread_id_once,create_thread_id_key) ||
            pthread_setspecific(thread_id_key,(void *)id)) abort();
}
uintptr_t __urc_current_thread_id(void) {
    if (pthread_once(&thread_id_once,create_thread_id_key)) abort();
    uintptr_t id=(uintptr_t)pthread_getspecific(thread_id_key);
    if (!id) { id=__urc_next_thread_id(); __urc_set_thread_id(id); }
    return id;
}

int __urc_thread_create(uintptr_t *out,void *(*start)(void *),void *argument,size_t stack) {
    pthread_attr_t attributes;
    int result=pthread_attr_init(&attributes);
    if (result) return result;
    long page=sysconf(_SC_PAGESIZE);
    if (page<=0) { result=EINVAL; goto done; }
    if (stack<(size_t)PTHREAD_STACK_MIN) stack=PTHREAD_STACK_MIN;
    if (stack>SIZE_MAX-(size_t)page+1) { result=EINVAL; goto done; }
    stack=((stack+(size_t)page-1)/(size_t)page)*(size_t)page;
    result=pthread_attr_setstacksize(&attributes,stack);
    if (result) goto done;
    pthread_t thread;
    result=pthread_create(&thread,&attributes,start,argument);
    if (!result) *out=(uintptr_t)thread;
done:
    pthread_attr_destroy(&attributes);
    return result;
}

/* A Thread handle may outlive its OS thread. Keep the parking token and name
 * in reference-counted storage, separate from recyclable pthread identifiers. */
struct urc_thread_state {
    _Atomic size_t references;
    pthread_mutex_t mutex;
    pthread_cond_t condition;
    int token;
    unsigned destructor_passes;
    char *name;
    size_t name_length;
};
void __urc_thread_state_retain(void *pointer) {
    struct urc_thread_state *state=pointer;
    if (atomic_fetch_add_explicit(&state->references,1,memory_order_relaxed)==SIZE_MAX) abort();
}
void __urc_thread_state_release(void *pointer) {
    struct urc_thread_state *state=pointer;
    if (atomic_fetch_sub_explicit(&state->references,1,memory_order_acq_rel)!=1) return;
    if (pthread_cond_destroy(&state->condition) || pthread_mutex_destroy(&state->mutex)) abort();
    free(state->name);
    free(state);
}
void *__urc_thread_state_new(const char *name,size_t length) {
    struct urc_thread_state *state=calloc(1,sizeof(*state));
    if (!state) return NULL;
    atomic_init(&state->references,1);
    int error=pthread_mutex_init(&state->mutex,NULL);
    if (error) goto fail;
    pthread_condattr_t attributes;
    error=pthread_condattr_init(&attributes);
    if (error) goto mutex_fail;
#ifndef __APPLE__
    error=pthread_condattr_setclock(&attributes,CLOCK_MONOTONIC);
#endif
    if (!error) error=pthread_cond_init(&state->condition,&attributes);
    pthread_condattr_destroy(&attributes);
    if (error) goto mutex_fail;
    if (name) {
        if (length==SIZE_MAX) { error=ENOMEM; goto condition_fail; }
        state->name=malloc(length+1);
        if (!state->name) { error=ENOMEM; goto condition_fail; }
        for (size_t i=0;i<length;i++) state->name[i]=name[i];
        state->name[length]=0;
        state->name_length=length;
    }
    return state;
condition_fail:
    pthread_cond_destroy(&state->condition);
mutex_fail:
    pthread_mutex_destroy(&state->mutex);
fail:
    free(state);
    errno=error;
    return NULL;
}
static pthread_once_t thread_state_once=PTHREAD_ONCE_INIT;
static pthread_key_t thread_state_key;
static void thread_state_done(void *pointer) {
    struct urc_thread_state *state=pointer;
    /* User Rust TLS destructors may call current(), name(), or park(). Keep
     * their thread state available after pthread clears the slot on entry. */
    if (++state->destructor_passes<PTHREAD_DESTRUCTOR_ITERATIONS) {
        if (pthread_setspecific(thread_state_key,state)) abort();
    } else {
        __urc_thread_state_release(state);
    }
}
static void create_thread_state_key(void) {
    if (pthread_key_create(&thread_state_key,thread_state_done)) abort();
}
void __urc_thread_set_os_name(void *pointer) {
    const struct urc_thread_state *state = pointer;
    if (!state->name) return;
#ifdef __APPLE__
    char name[MAXTHREADNAMESIZE];
#else
    /* Linux includes the terminating NUL in its 16-byte comm limit. */
    char name[16];
#endif
    size_t length = state->name_length;
    if (length >= sizeof(name)) length = sizeof(name) - 1;
    memcpy(name, state->name, length);
    name[length] = '\0';
#ifdef __APPLE__
    (void)pthread_setname_np(name);
#elif defined(__linux__)
    (void)pthread_setname_np(pthread_self(), name);
#endif
}
void __urc_thread_state_set(void *pointer) {
    if (pthread_once(&thread_state_once,create_thread_state_key)) abort();
    void *old=pthread_getspecific(thread_state_key);
    if (old==pointer) return;
    __urc_thread_state_retain(pointer);
    if (pthread_setspecific(thread_state_key,pointer)) abort();
    if (old) __urc_thread_state_release(old);
}
void *__urc_thread_state_current(void) {
    if (pthread_once(&thread_state_once,create_thread_state_key)) abort();
    void *state=pthread_getspecific(thread_state_key);
    if (!state) {
        state=__urc_thread_state_new(NULL,0);
        if (!state || pthread_setspecific(thread_state_key,state)) abort();
    }
    __urc_thread_state_retain(state);
    return state;
}
void __urc_thread_state_clear(void) {
    if (pthread_once(&thread_state_once,create_thread_state_key)) abort();
    void *state=pthread_getspecific(thread_state_key);
    if (pthread_setspecific(thread_state_key,NULL)) abort();
    if (state) __urc_thread_state_release(state);
}
const char *__urc_thread_state_name(void *pointer,size_t *length) {
    struct urc_thread_state *state=pointer;
    *length=state->name_length;
    return state->name;
}
void __urc_thread_unpark(void *pointer) {
    struct urc_thread_state *state=pointer;
    if (pthread_mutex_lock(&state->mutex)) abort();
    state->token=1;
    if (pthread_cond_signal(&state->condition) || pthread_mutex_unlock(&state->mutex)) abort();
}
void __urc_thread_park(void *pointer,int timed,uint64_t seconds,uint32_t nanos) {
    struct urc_thread_state *state=pointer;
    struct timespec deadline;
    if (timed) {
        if (clock_gettime(CLOCK_MONOTONIC,&deadline)) abort();
        uint64_t carry=((uint64_t)deadline.tv_nsec+nanos)/1000000000;
        if (seconds>(uint64_t)INT64_MAX-(uint64_t)deadline.tv_sec-carry) {
            deadline.tv_sec=INT64_MAX;
            deadline.tv_nsec=999999999;
        } else {
            deadline.tv_sec+=(time_t)(seconds+carry);
            deadline.tv_nsec=(deadline.tv_nsec+nanos)%1000000000;
        }
    }
    if (pthread_mutex_lock(&state->mutex)) abort();
    while (!state->token) {
        int result;
        if (!timed) {
            result=pthread_cond_wait(&state->condition,&state->mutex);
        } else {
#ifdef __APPLE__
            struct timespec now,remaining;
            if (clock_gettime(CLOCK_MONOTONIC,&now)) abort();
            if (now.tv_sec>deadline.tv_sec || (now.tv_sec==deadline.tv_sec && now.tv_nsec>=deadline.tv_nsec)) break;
            remaining.tv_sec=deadline.tv_sec-now.tv_sec;
            remaining.tv_nsec=deadline.tv_nsec-now.tv_nsec;
            if (remaining.tv_nsec<0) { remaining.tv_sec--; remaining.tv_nsec+=1000000000; }
            result=pthread_cond_timedwait_relative_np(&state->condition,&state->mutex,&remaining);
#else
            result=pthread_cond_timedwait(&state->condition,&state->mutex,&deadline);
#endif
        }
        if (result==ETIMEDOUT) break;
        if (result) abort();
    }
    state->token=0;
    if (pthread_mutex_unlock(&state->mutex)) abort();
}

struct urc_metadata {
    uint64_t dev, ino, nlink, rdev, size, blocks, blksize;
    int64_t atime_sec, atime_nsec, mtime_sec, mtime_nsec, ctime_sec, ctime_nsec;
    int64_t birth_sec, birth_nsec;
    uint32_t mode, uid, gid;
};

int __urc_errno(void) { return errno; }
/* Private, fixed IDs consumed by std::io::error::os_kind. Do not pass platform
 * errno numbers or C enum layouts off as Rust ErrorKind discriminants. */
uint32_t __urc_error_kind(int code) {
    if (code==ENOENT) return 1;
    if (code==EPERM || code==EACCES) return 2;
    if (code==ECONNREFUSED) return 3;
    if (code==ECONNRESET) return 4;
    if (code==ECONNABORTED) return 5;
    if (code==ENOTCONN) return 6;
    if (code==EADDRINUSE) return 7;
    if (code==EADDRNOTAVAIL) return 8;
    if (code==EPIPE) return 9;
    if (code==EEXIST) return 10;
    if (code==EAGAIN || code==EWOULDBLOCK) return 11;
    if (code==EINVAL) return 12;
    if (code==ETIMEDOUT) return 13;
    if (code==EINTR) return 14;
    if (code==ENOSYS || code==EOPNOTSUPP) return 15;
    if (code==ENOMEM) return 16;
    if (code==ENOTEMPTY) return 17;
    if (code==EROFS) return 18;
    if (code==ELOOP) return 19;
    if (code==ESTALE) return 20;
    if (code==ENAMETOOLONG) return 21;
    if (code==E2BIG) return 22;
    if (code==ENETDOWN) return 23;
    if (code==ENETUNREACH) return 24;
    if (code==EHOSTUNREACH) return 25;
    if (code==ENOSPC) return 26;
    if (code==ENOTDIR) return 27;
    if (code==EISDIR) return 28;
    if (code==ESPIPE) return 29;
    if (code==EDQUOT) return 30;
    if (code==EFBIG) return 31;
    if (code==EBUSY) return 32;
    if (code==ETXTBSY) return 33;
    if (code==EDEADLK) return 34;
    if (code==EXDEV) return 35;
    if (code==EMLINK) return 36;
    if (code==EINPROGRESS) return 37;
    if (code==EMFILE || code==ENFILE) return 38;
    return 0;
}
void __urc_error_message(int code,unsigned char *output,size_t length) {
    if (!length) return;
    char *buffer=(char *)output;
    buffer[0]=0;
#if defined(__GLIBC__) && defined(_GNU_SOURCE)
    const char *message=strerror_r(code,buffer,length);
    if (message && message!=buffer) {
        size_t n=strlen(message);
        if (n>=length) n=length-1;
        memcpy(buffer,message,n);
        buffer[n]=0;
    }
#else
    /* Darwin/XSI strerror_r can return EINVAL while still writing the useful
     * unknown-error message. Preserve it rather than reporting a fake success. */
    (void)strerror_r(code,buffer,length);
#endif
    buffer[length-1]=0;
    if (!buffer[0]) (void)snprintf(buffer,length,"Unknown error %d",code);
}
int __urc_dup(int fd) { return fcntl(fd,F_DUPFD_CLOEXEC,0); }
int __urc_time(int monotonic, int64_t *seconds, int64_t *nanos) {
    struct timespec now;
    if (clock_gettime(monotonic ? CLOCK_MONOTONIC : CLOCK_REALTIME,&now)<0) return -1;
    *seconds=now.tv_sec; *nanos=now.tv_nsec; return 0;
}
int __urc_sleep(uint64_t seconds,uint32_t nanos) {
    if (seconds>INT64_MAX) { errno=EINVAL; return -1; }
    struct timespec remaining={(time_t)seconds,nanos};
    while (nanosleep(&remaining,&remaining)<0) { if (errno!=EINTR) return -1; }
    return 0;
}
int __urc_file_times(int fd,const int64_t seconds[3],const int64_t nanos[3],unsigned mask) {
#ifdef __APPLE__
    if (mask & 4) {
        struct attrlist attrs = {.bitmapcount = ATTR_BIT_MAP_COUNT};
        struct timespec values[3];
        size_t count = 0;
        const attrgroup_t flags[] = {ATTR_CMN_ACCTIME, ATTR_CMN_MODTIME, ATTR_CMN_CRTIME};
        /* Darwin expects the attribute values in ascending attribute order. */
        for (int i = 2; i >= 0; --i) {
            if (!(mask & (1u << i))) continue;
            attrs.commonattr |= flags[i];
            values[count++] = (struct timespec){seconds[i], nanos[i]};
        }
        return fsetattrlist(fd, &attrs, values, count * sizeof(*values), 0);
    }
#endif
    struct timespec times[2];
    for (int i=0;i<2;i++) {
        times[i].tv_sec=seconds[i];
        times[i].tv_nsec=(mask&(1u<<i)) ? nanos[i] : UTIME_OMIT;
    }
    return futimens(fd,times);
}
static void metadata(const struct stat *s, struct urc_metadata *m) {
    m->dev=s->st_dev; m->ino=s->st_ino; m->nlink=s->st_nlink;
    m->rdev=s->st_rdev; m->size=s->st_size;
    m->blocks=s->st_blocks; m->blksize=s->st_blksize;
    m->mode=s->st_mode; m->uid=s->st_uid; m->gid=s->st_gid;
#ifdef __APPLE__
    m->atime_sec=s->st_atimespec.tv_sec; m->atime_nsec=s->st_atimespec.tv_nsec;
    m->mtime_sec=s->st_mtimespec.tv_sec; m->mtime_nsec=s->st_mtimespec.tv_nsec;
    m->birth_sec=s->st_birthtimespec.tv_sec; m->birth_nsec=s->st_birthtimespec.tv_nsec;
    m->ctime_sec=s->st_ctimespec.tv_sec; m->ctime_nsec=s->st_ctimespec.tv_nsec;
#else
    m->atime_sec=s->st_atim.tv_sec; m->atime_nsec=s->st_atim.tv_nsec;
    m->mtime_sec=s->st_mtim.tv_sec; m->mtime_nsec=s->st_mtim.tv_nsec;
    m->birth_sec=0; m->birth_nsec=0;
    m->ctime_sec=s->st_ctim.tv_sec; m->ctime_nsec=s->st_ctim.tv_nsec;
#endif
}
int __urc_stat(const char *p, int follow, struct urc_metadata *m) {
    struct stat s;
    int result=follow ? stat(p,&s) : lstat(p,&s);
    if (result==0) metadata(&s,m);
    return result;
}
int __urc_fstat(int fd, struct urc_metadata *m) {
    struct stat s;
    int result=fstat(fd,&s);
    if (result==0) metadata(&s,m);
    return result;
}
/* The bits belong to our ABI, not the host's O_* constants. */
int __urc_open(const char *p, unsigned bits, unsigned mode, int custom) {
    if (!(bits&3) || ((bits&(8|16|32)) && !(bits&2))) { errno=EINVAL; return -1; }
    int flags=(bits&1) ? ((bits&2) ? O_RDWR : O_RDONLY) : O_WRONLY;
    if (bits&4) flags|=O_APPEND;
    if (bits&8) flags|=O_TRUNC;
    if (bits&16) flags|=O_CREAT;
    if (bits&32) flags|=O_CREAT|O_EXCL;
    return open(p,flags|(custom&~O_ACCMODE)|O_CLOEXEC,mode);
}
const char *__urc_readdir(DIR *d) {
    errno=0;
    struct dirent *entry=readdir(d);
    return entry ? entry->d_name : NULL;
}
