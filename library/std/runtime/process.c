#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <spawn.h>
#include <sys/wait.h>
#include <sys/types.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <poll.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <signal.h>

static int spawn_with_path(pid_t *pid,const char *program,
        posix_spawn_file_actions_t *actions,char *const argv[],char *const env[]) {
    if (strchr(program,'/')) return posix_spawn(pid,program,actions,NULL,argv,env);
    const char *path="/bin:/usr/bin";
    for (size_t i=0;env[i];i++) if (!strncmp(env[i],"PATH=",5)) { path=env[i]+5; break; }
    int denied=0;
    for (;;) {
        const char *end=strchr(path,':');
        size_t prefix=end ? (size_t)(end-path) : strlen(path);
        size_t name=strlen(program);
        if (prefix>SIZE_MAX-name-3) return ENOMEM;
        char *candidate=malloc(prefix+name+3);
        if (!candidate) return ENOMEM;
        if (prefix) { memcpy(candidate,path,prefix); candidate[prefix]='/'; }
        else { candidate[0]='.'; candidate[1]='/'; prefix=1; }
        memcpy(candidate+prefix+1,program,name+1);
        int result=posix_spawn(pid,candidate,actions,NULL,argv,env);
        free(candidate);
        if (!result) return 0;
        if (result==EACCES) denied=1;
        else if (result!=ENOENT && result!=ENOTDIR) return result;
        if (!end) break;
        path=end+1;
    }
    return denied ? EACCES : ENOENT;
}

/* streams: -1 inherit, -2 pipe, -3 /dev/null, otherwise an existing fd. */
int __urc_spawn(const char *program, char *const argv[], char *const env[],
                  const char *cwd, const int streams[3], int parent[3], int *pid) {
    posix_spawn_file_actions_t actions;
    int result=posix_spawn_file_actions_init(&actions);
    int pipes[3][2]={{-1,-1},{-1,-1},{-1,-1}};
    if (result) { errno=result; return -1; }
    for (int i=0;i<3;i++) parent[i]=-1;
    if (cwd && (result=posix_spawn_file_actions_addchdir_np(&actions,cwd))) goto done;
    for (int i=0;i<3;i++) {
        if (streams[i]==-2) {
            if (pipe(pipes[i])<0) { result=errno; goto done; }
            for (int j=0;j<2;j++) {
                /* Never let file actions accidentally close a standard stream
                 * because the parent started with that descriptor closed. */
                int old=pipes[i][j];
                int fd=fcntl(old,F_DUPFD_CLOEXEC,3);
                if (fd<0) { result=errno; goto done; }
                close(old); pipes[i][j]=fd;
            }
            int child=pipes[i][i==0 ? 0 : 1];
            parent[i]=pipes[i][i==0 ? 1 : 0];
            if ((result=posix_spawn_file_actions_adddup2(&actions,child,i))) goto done;
            for (int j=0;j<2;j++)
                if ((result=posix_spawn_file_actions_addclose(&actions,pipes[i][j]))) goto done;
        } else if (streams[i]==-3) {
            if ((result=posix_spawn_file_actions_addopen(&actions,i,"/dev/null",i==0 ? O_RDONLY : O_WRONLY,0))) goto done;
        } else if (streams[i]>=0) {
            if ((result=posix_spawn_file_actions_adddup2(&actions,streams[i],i))) goto done;
        }
    }
    pid_t child;
    result=spawn_with_path(&child,program,&actions,argv,env);
    if (!result) *pid=child;
done:
    posix_spawn_file_actions_destroy(&actions);
    for (int i=0;i<3;i++) for (int j=0;j<2;j++)
        if (pipes[i][j]>=0 && (result || pipes[i][j]!=parent[i])) close(pipes[i][j]);
    if (result) { errno=result; return -1; }
    return 0;
}

/* Allocate every path and descriptor before fork. After fork only descriptor,
 * signal, directory, exec and user-supplied async-signal-safe hook operations
 * are allowed: the parent may have other threads holding allocator locks. */
static int cloexec_pipe(int fds[2]) {
    int raw[2];
    if (pipe(raw)<0) return -1;
    fds[0]=fcntl(raw[0],F_DUPFD_CLOEXEC,3);
    fds[1]=fds[0]<0 ? -1 : fcntl(raw[1],F_DUPFD_CLOEXEC,3);
    int error=errno;
    close(raw[0]); close(raw[1]);
    if (fds[0]<0 || fds[1]<0) {
        if (fds[0]>=0) close(fds[0]);
        if (fds[1]>=0) close(fds[1]);
        fds[0]=fds[1]=-1; errno=error; return -1;
    }
    return 0;
}

static void free_exec_paths(char **paths) {
    if (paths) {
        for (size_t i=0;paths[i];i++) free(paths[i]);
        free(paths);
    }
}

static char **prepare_exec_paths(const char *program,char *const env[]) {
    const char *path="/bin:/usr/bin";
    for (size_t i=0;env[i];i++) if (!strncmp(env[i],"PATH=",5)) { path=env[i]+5; break; }
    int direct=strchr(program,'/')!=NULL;
    size_t count=1, name=strlen(program);
    if (!direct) for (const char *p=path;*p;p++) if (*p==':') count++;
    if (count>SIZE_MAX/sizeof(char *)-1) { errno=ENOMEM; return NULL; }
    char **paths=calloc(count+1,sizeof(char *));
    if (!paths) return NULL;
    for (size_t i=0;i<count;i++) {
        const char *end=direct ? NULL : strchr(path,':');
        size_t prefix=direct ? 0 : (end ? (size_t)(end-path) : strlen(path));
        if (prefix>SIZE_MAX-name-2) { errno=ENOMEM; goto fail; }
        paths[i]=malloc(prefix+name+2);
        if (!paths[i]) goto fail;
        if (prefix) { memcpy(paths[i],path,prefix); paths[i][prefix]='/'; }
        memcpy(paths[i]+prefix+(prefix!=0),program,name+1);
        if (end) path=end+1;
    }
    return paths;
fail:;
    int error=errno; free_exec_paths(paths); errno=error; return NULL;
}

static int prepare_exec_streams(const int streams[3],int parent[3],int children[3]) {
    for (int i=0;i<3;i++) {
        if (streams[i]==-2) {
            int pair[2];
            if (cloexec_pipe(pair)<0) return errno;
            children[i]=pair[i==0 ? 0 : 1];
            parent[i]=pair[i==0 ? 1 : 0];
        } else if (streams[i]==-3) {
            int fd=open("/dev/null",(i==0 ? O_RDONLY : O_WRONLY)|O_CLOEXEC);
            if (fd<0) return errno;
            children[i]=fcntl(fd,F_DUPFD_CLOEXEC,3);
            int result=children[i]<0 ? errno : 0;
            close(fd);
            if (result) return result;
        } else if (streams[i]>=0) {
            children[i]=fcntl(streams[i],F_DUPFD_CLOEXEC,3);
            if (children[i]<0) return errno;
        }
    }
    return 0;
}

static int try_exec(char **paths,char *const argv[],char *const env[],const char *cwd,
        const int children[3],int (*hook)(void *),void *context) {
    for (int i=0;i<3;i++) {
        if (children[i]<0) continue;
        int mapped;
        do { mapped=dup2(children[i],i); } while (mapped<0 && errno==EINTR);
        if (mapped<0) return errno;
    }
    if (cwd && chdir(cwd)<0) return errno;
    struct sigaction action;
    memset(&action,0,sizeof(action)); action.sa_handler=SIG_DFL;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGPIPE,&action,NULL)<0) return errno;
    int result=hook(context);
    if (result) return result;
    int denied=0;
    for (size_t i=0;paths[i];i++) {
        execve(paths[i],argv,env);
        result=errno;
        if (result==EACCES) denied=1;
        else if (result!=ENOENT && result!=ENOTDIR) return result;
    }
    return denied ? EACCES : ENOENT;
}

int __urc_exec(const char *program,char *const argv[],char *const env[],
        const char *cwd,const int streams[3],int (*hook)(void *),void *context) {
    int parent[3]={-1,-1,-1}, children[3]={-1,-1,-1};
    char **paths=prepare_exec_paths(program,env);
    if (!paths) return errno;
    int result=prepare_exec_streams(streams,parent,children);
    for (int i=0;i<3;i++) if (parent[i]>=0) close(parent[i]);
    if (!result) result=try_exec(paths,argv,env,cwd,children,hook,context);
    for (int i=0;i<3;i++) if (children[i]>=0) close(children[i]);
    free_exec_paths(paths);
    return result;
}

int __urc_spawn_with_hooks(const char *program,char *const argv[],char *const env[],
        const char *cwd,const int streams[3],int parent[3],int *pid,
        int (*hook)(void *),void *context) {
    int children[3]={-1,-1,-1}, errors[2]={-1,-1};
    char **paths=prepare_exec_paths(program,env);
    for (int i=0;i<3;i++) parent[i]=-1;
    if (!paths) return -1;
    int result=prepare_exec_streams(streams,parent,children);
    if (result) goto done;
    if (cloexec_pipe(errors)<0) { result=errno; goto done; }
    pid_t child=fork();
    if (child<0) { result=errno; goto done; }
    if (!child) {
        close(errors[0]);
        for (int i=0;i<3;i++) if (parent[i]>=0) close(parent[i]);
        result=try_exec(paths,argv,env,cwd,children,hook,context);
        ssize_t written;
        do { written=write(errors[1],&result,sizeof(result)); } while (written<0 && errno==EINTR);
        _exit(127);
    }
    close(errors[1]); errors[1]=-1;
    for (int i=0;i<3;i++) if (children[i]>=0) { close(children[i]); children[i]=-1; }
    int child_error=0;
    ssize_t received;
    do { received=read(errors[0],&child_error,sizeof(child_error)); } while (received<0 && errno==EINTR);
    if (received) {
        result=received==(ssize_t)sizeof(child_error) ? child_error : (received<0 ? errno : EIO);
        if (received<0) kill(child,SIGKILL);
        while (waitpid(child,NULL,0)<0 && errno==EINTR) {}
    } else {
        *pid=child;
    }
done:
    for (int i=0;i<2;i++) if (errors[i]>=0) close(errors[i]);
    for (int i=0;i<3;i++) {
        if (children[i]>=0) close(children[i]);
        if (result && parent[i]>=0) { close(parent[i]); parent[i]=-1; }
    }
    free_exec_paths(paths);
    if (result) { errno=result; return -1; }
    return 0;
}

int __urc_wait(int pid,int *status,int nonblocking) {
    int result;
    do { result=waitpid(pid,status,nonblocking ? WNOHANG : 0); } while (result<0 && errno==EINTR);
    return result;
}
struct urc_capture { unsigned char *out; size_t out_len; unsigned char *err; size_t err_len; };
/* Drain both streams together: sequential read_to_end can deadlock when the
 * child fills stderr while its parent waits for stdout to close. */
int __urc_capture(int out,int err,struct urc_capture *capture) {
    *capture=(struct urc_capture){0};
    struct pollfd fds[2]={{out,POLLIN,0},{err,POLLIN,0}};
    size_t capacity[2]={0,0};
    while (fds[0].fd>=0 || fds[1].fd>=0) {
        int ready;
        do { ready=poll(fds,2,-1); } while (ready<0 && errno==EINTR);
        if (ready<0) goto fail;
        for (int i=0;i<2;i++) if (fds[i].fd>=0 && fds[i].revents) {
            unsigned char scratch[8192];
            ssize_t n=read(fds[i].fd,scratch,sizeof(scratch));
            if (n<0) { if (errno==EINTR) continue; goto fail; }
            if (!n) { fds[i].fd=-1; continue; }
            unsigned char **data=i==0 ? &capture->out : &capture->err;
            size_t *len=i==0 ? &capture->out_len : &capture->err_len;
            if ((size_t)n>SIZE_MAX-*len) { errno=ENOMEM; goto fail; }
            size_t needed=*len+(size_t)n;
            if (needed>capacity[i]) {
                size_t next=capacity[i] && capacity[i]<=SIZE_MAX/2 ? capacity[i]*2 : needed;
                if (next<needed) next=needed;
                void *grown=realloc(*data,next);
                if (!grown) goto fail;
                *data=grown; capacity[i]=next;
            }
            memcpy(*data+*len,scratch,n); *len=needed;
        }
    }
    return 0;
fail:;
    int error=errno;
    free(capture->out); free(capture->err);
    *capture=(struct urc_capture){0};
    errno=error; return -1;
}
