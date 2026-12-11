/* Unix socket layouts, options and resolver ownership stay behind a fixed ABI. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/time.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>
#include <netdb.h>
#include <poll.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <time.h>
#include <limits.h>
#include <stddef.h>

struct urc_net_addr {
    uint8_t ip[16];
    uint16_t port, family;
    uint32_t flowinfo, scope;
};
_Static_assert(sizeof(struct urc_net_addr)==28,"socket address ABI");

static int net_encode(const struct urc_net_addr *in,struct sockaddr_storage *out,socklen_t *length) {
    memset(out,0,sizeof(*out));
    if (in->family==4) {
        struct sockaddr_in *v4=(struct sockaddr_in *)out;
        v4->sin_family=AF_INET;
        v4->sin_port=htons(in->port);
        memcpy(&v4->sin_addr,in->ip,4);
        *length=sizeof(*v4);
#ifdef __APPLE__
        v4->sin_len=*length;
#endif
    } else if (in->family==6) {
        struct sockaddr_in6 *v6=(struct sockaddr_in6 *)out;
        v6->sin6_family=AF_INET6;
        v6->sin6_port=htons(in->port);
        v6->sin6_flowinfo=in->flowinfo;
        v6->sin6_scope_id=in->scope;
        memcpy(&v6->sin6_addr,in->ip,16);
        *length=sizeof(*v6);
#ifdef __APPLE__
        v6->sin6_len=*length;
#endif
    } else { errno=EAFNOSUPPORT; return -1; }
    return 0;
}
static int net_decode(const struct sockaddr *in,socklen_t length,struct urc_net_addr *out) {
    memset(out,0,sizeof(*out));
    if (in->sa_family==AF_INET && length>=sizeof(struct sockaddr_in)) {
        const struct sockaddr_in *v4=(const struct sockaddr_in *)in;
        out->family=4;
        out->port=ntohs(v4->sin_port);
        memcpy(out->ip,&v4->sin_addr,4);
    } else if (in->sa_family==AF_INET6 && length>=sizeof(struct sockaddr_in6)) {
        const struct sockaddr_in6 *v6=(const struct sockaddr_in6 *)in;
        out->family=6;
        out->port=ntohs(v6->sin6_port);
        out->flowinfo=v6->sin6_flowinfo;
        out->scope=v6->sin6_scope_id;
        memcpy(out->ip,&v6->sin6_addr,16);
    } else { errno=EAFNOSUPPORT; return -1; }
    return 0;
}
static int net_close_error(int fd) {
    int error=errno;
    close(fd);
    errno=error;
    return -1;
}
static int net_configure(int fd) {
    if (fcntl(fd,F_SETFD,FD_CLOEXEC)<0) return -1;
#ifdef SO_NOSIGPIPE
    int yes=1;
    if (setsockopt(fd,SOL_SOCKET,SO_NOSIGPIPE,&yes,sizeof(yes))<0) return -1;
#endif
    return 0;
}

static int local_address(const char *path,struct sockaddr_un *address,socklen_t *length) {
    size_t size=strlen(path);
    if (size>=sizeof(address->sun_path)) { errno=EINVAL; return -1; }
    memset(address,0,sizeof(*address));
    address->sun_family=AF_UNIX;
    memcpy(address->sun_path,path,size+1);
    *length=(socklen_t)(offsetof(struct sockaddr_un,sun_path)+size+1);
#ifdef __APPLE__
    address->sun_len=*length;
#endif
    return 0;
}
int __urc_local_validate(const char *path) {
    struct sockaddr_un address;
    socklen_t length;
    return local_address(path,&address,&length);
}
int __urc_local_open(const char *path,int listener) {
    struct sockaddr_un address;
    socklen_t length;
    if (local_address(path,&address,&length)<0) return -1;
    int type=SOCK_STREAM;
#ifdef __linux__
    type|=SOCK_CLOEXEC;
#endif
    int fd=socket(AF_UNIX,type,0);
    if (fd<0) return -1;
    if (net_configure(fd)<0) return net_close_error(fd);
    if (listener) {
        if (bind(fd,(const struct sockaddr *)&address,length)<0 || listen(fd,SOMAXCONN)<0)
            return net_close_error(fd);
    } else if (connect(fd,(const struct sockaddr *)&address,length)<0) {
        return net_close_error(fd);
    }
    return fd;
}
int __urc_local_pair(int fds[2]) {
    int type=SOCK_STREAM;
#ifdef __linux__
    type|=SOCK_CLOEXEC;
#endif
    if (socketpair(AF_UNIX,type,0,fds)<0) return -1;
    if (net_configure(fds[0])<0 || net_configure(fds[1])<0) {
        int error=errno;
        close(fds[0]); close(fds[1]);
        errno=error;
        return -1;
    }
    return 0;
}
int __urc_local_accept(int fd) {
    int client;
    do {
#ifdef __linux__
        client=accept4(fd,NULL,NULL,SOCK_CLOEXEC);
#else
        client=accept(fd,NULL,NULL);
#endif
    } while (client<0 && errno==EINTR);
    if (client>=0 && net_configure(client)<0) return net_close_error(client);
    return client;
}
int __urc_local_address(int fd,int peer,uint8_t *path,size_t capacity) {
    struct sockaddr_un address={0};
    socklen_t length=sizeof(address);
    struct sockaddr *raw=(struct sockaddr *)&address;
    if ((peer ? getpeername(fd,raw,&length) : getsockname(fd,raw,&length))<0) return -1;
    const size_t offset=offsetof(struct sockaddr_un,sun_path);
    if (length<=offset) return 0;
    size_t size=length-offset;
    if (size>sizeof(address.sun_path)) size=sizeof(address.sun_path);
#ifdef __linux__
    if (address.sun_path[0]!='\0')
#endif
        size=strnlen(address.sun_path,size);
    if (size>capacity) { errno=EINVAL; return -1; }
    memcpy(path,address.sun_path,size);
    return (int)size;
}

int __urc_net_socket(int family,int datagram) {
    int domain=family==4 ? AF_INET : family==6 ? AF_INET6 : -1;
    if (domain<0) { errno=EAFNOSUPPORT; return -1; }
    int type=datagram ? SOCK_DGRAM : SOCK_STREAM;
#ifdef __linux__
    type|=SOCK_CLOEXEC;
#endif
    int fd=socket(domain,type,0);
    if (fd>=0 && net_configure(fd)<0) return net_close_error(fd);
    return fd;
}
int __urc_net_bind(int fd,const struct urc_net_addr *address,int listener) {
    struct sockaddr_storage native;
    socklen_t length;
    if (net_encode(address,&native,&length)<0) return -1;
    if (listener) {
        int yes=1;
        if (setsockopt(fd,SOL_SOCKET,SO_REUSEADDR,&yes,sizeof(yes))<0) return -1;
    }
    if (bind(fd,(struct sockaddr *)&native,length)<0) return -1;
    return listener ? listen(fd,128) : 0;
}
int __urc_net_connect(int fd,const struct urc_net_addr *address) {
    struct sockaddr_storage native;
    socklen_t length;
    if (net_encode(address,&native,&length)<0) return -1;
    return connect(fd,(struct sockaddr *)&native,length);
}
int __urc_net_accept(int fd,struct urc_net_addr *address) {
    struct sockaddr_storage native;
    socklen_t length=sizeof(native);
    int client;
    do {
#ifdef __linux__
        client=accept4(fd,(struct sockaddr *)&native,&length,SOCK_CLOEXEC);
#else
        client=accept(fd,(struct sockaddr *)&native,&length);
#endif
    } while (client<0 && errno==EINTR);
    if (client<0) return -1;
    if (net_configure(client)<0 || net_decode((struct sockaddr *)&native,length,address)<0)
        return net_close_error(client);
    return client;
}
int __urc_net_address(int fd,int peer,struct urc_net_addr *out) {
    struct sockaddr_storage native;
    socklen_t length=sizeof(native);
    int result=peer ? getpeername(fd,(struct sockaddr *)&native,&length) : getsockname(fd,(struct sockaddr *)&native,&length);
    return result<0 ? -1 : net_decode((struct sockaddr *)&native,length,out);
}
int __urc_net_nonblocking(int fd,int enabled) {
    int flags=fcntl(fd,F_GETFL);
    if (flags<0) return -1;
    return fcntl(fd,F_SETFL,enabled ? flags|O_NONBLOCK : flags&~O_NONBLOCK);
}
int __urc_net_shutdown(int fd,int how) {
    int direction=how==0 ? SHUT_RD : how==1 ? SHUT_WR : SHUT_RDWR;
    return shutdown(fd,direction);
}
ssize_t __urc_net_recv(int fd,void *bytes,size_t length,int peek,struct urc_net_addr *out) {
    if (!out) return recv(fd,bytes,length,peek ? MSG_PEEK : 0);
    struct sockaddr_storage native;
    socklen_t size=sizeof(native);
    ssize_t result=recvfrom(fd,bytes,length,peek ? MSG_PEEK : 0,(struct sockaddr *)&native,&size);
    if (result<0) return -1;
    if (net_decode((struct sockaddr *)&native,size,out)<0) return -1;
    return result;
}
ssize_t __urc_net_send(int fd,const void *bytes,size_t length,const struct urc_net_addr *to) {
    int flags=0;
#ifdef MSG_NOSIGNAL
    flags=MSG_NOSIGNAL;
#endif
    if (!to) return send(fd,bytes,length,flags);
    struct sockaddr_storage native;
    socklen_t size;
    if (net_encode(to,&native,&size)<0) return -1;
    return sendto(fd,bytes,length,flags,(struct sockaddr *)&native,size);
}

/* Private option IDs, independent of the system's socket constants. */
static int net_option(int option,int *level,int *name) {
    *level=SOL_SOCKET;
    switch (option) {
    case 0: *level=IPPROTO_TCP; *name=TCP_NODELAY; break;
    case 1: *level=IPPROTO_IP; *name=IP_TTL; break;
    case 2: *name=SO_BROADCAST; break;
    case 3: *level=IPPROTO_IP; *name=IP_MULTICAST_LOOP; break;
    case 4: *level=IPPROTO_IP; *name=IP_MULTICAST_TTL; break;
    case 5: *level=IPPROTO_IPV6; *name=IPV6_MULTICAST_LOOP; break;
    case 6: *name=SO_ERROR; break;
    default: errno=EINVAL; return -1;
    }
    return 0;
}
int __urc_net_set_option(int fd,int option,uint32_t value) {
    int level,name;
    if (net_option(option,&level,&name)<0) return -1;
    int integer=(int32_t)value;
    return setsockopt(fd,level,name,&integer,sizeof(integer));
}
int __urc_net_get_option(int fd,int option,uint32_t *value) {
    int level,name;
    if (net_option(option,&level,&name)<0) return -1;
    int integer=0;
    socklen_t length=sizeof(integer);
    if (getsockopt(fd,level,name,&integer,&length)<0) return -1;
    *value=(uint32_t)integer;
    return 0;
}
int __urc_net_set_timeout(int fd,int write,uint64_t seconds,uint32_t nanos) {
    struct timeval value;
    value.tv_sec=seconds>(uint64_t)INT64_MAX ? INT64_MAX : (int64_t)seconds;
    value.tv_usec=nanos/1000;
    if (nanos && !value.tv_sec && !value.tv_usec) value.tv_usec=1;
    return setsockopt(fd,SOL_SOCKET,write ? SO_SNDTIMEO : SO_RCVTIMEO,&value,sizeof(value));
}
int __urc_net_get_timeout(int fd,int write,uint64_t *seconds,uint32_t *nanos) {
    struct timeval value;
    socklen_t length=sizeof(value);
    if (getsockopt(fd,SOL_SOCKET,write ? SO_SNDTIMEO : SO_RCVTIMEO,&value,&length)<0) return -1;
    *seconds=(uint64_t)value.tv_sec;
    *nanos=(uint32_t)value.tv_usec*1000;
    return 0;
}
int __urc_net_multicast(int fd,int join,int ipv6,const uint8_t *group,const uint8_t *interface,uint32_t index) {
    if (ipv6) {
        struct ipv6_mreq request;
        memcpy(&request.ipv6mr_multiaddr,group,16);
        request.ipv6mr_interface=index;
        return setsockopt(fd,IPPROTO_IPV6,join ? IPV6_JOIN_GROUP : IPV6_LEAVE_GROUP,&request,sizeof(request));
    }
    struct ip_mreq request;
    memcpy(&request.imr_multiaddr,group,4);
    memcpy(&request.imr_interface,interface,4);
    return setsockopt(fd,IPPROTO_IP,join ? IP_ADD_MEMBERSHIP : IP_DROP_MEMBERSHIP,&request,sizeof(request));
}

int __urc_net_connect_timeout(int fd,const struct urc_net_addr *address,uint64_t seconds,uint32_t nanos) {
    if (!seconds && !nanos) { errno=EINVAL; return -1; }
    struct timespec deadline;
    if (clock_gettime(CLOCK_MONOTONIC,&deadline)<0) return -1;
    if (seconds>=(uint64_t)(INT64_MAX-deadline.tv_sec-1)) {
        deadline.tv_sec=INT64_MAX;
        deadline.tv_nsec=999999999;
    } else {
        deadline.tv_sec+=(int64_t)seconds;
        deadline.tv_nsec+=nanos;
        if (deadline.tv_nsec>=1000000000) { deadline.tv_sec++; deadline.tv_nsec-=1000000000; }
    }
    if (__urc_net_nonblocking(fd,1)<0) return -1;
    int result=__urc_net_connect(fd,address);
    if (result<0 && (errno==EINPROGRESS || errno==EINTR)) {
        for (;;) {
            struct timespec now;
            if (clock_gettime(CLOCK_MONOTONIC,&now)<0) break;
            int64_t sec=deadline.tv_sec-now.tv_sec;
            int64_t ns=deadline.tv_nsec-now.tv_nsec;
            if (ns<0) { sec--; ns+=1000000000; }
            if (sec<0 || (!sec && !ns)) { errno=ETIMEDOUT; break; }
            int milliseconds=sec>INT_MAX/1000-1 ? INT_MAX : (int)(sec*1000+(ns+999999)/1000000);
            struct pollfd descriptor={fd,POLLOUT,0};
            int ready=poll(&descriptor,1,milliseconds);
            if (ready<0) { if (errno==EINTR) continue; break; }
            if (!ready) continue;
            int error=0;
            socklen_t length=sizeof(error);
            if (getsockopt(fd,SOL_SOCKET,SO_ERROR,&error,&length)<0) break;
            if (error) { errno=error; break; }
            result=0;
            break;
        }
    }
    int error=errno;
    if (__urc_net_nonblocking(fd,0)<0) return -1;
    errno=error;
    return result;
}

int __urc_net_resolve(const char *host,uint16_t port,struct urc_net_addr **out,size_t *count) {
    struct addrinfo hints,*addresses=NULL;
    memset(&hints,0,sizeof(hints));
    hints.ai_family=AF_UNSPEC;
    hints.ai_socktype=SOCK_STREAM;
    int result=getaddrinfo(host,NULL,&hints,&addresses);
    if (result) return result;
    size_t size=0;
    for (struct addrinfo *p=addresses;p;p=p->ai_next)
        if (p->ai_family==AF_INET || p->ai_family==AF_INET6) size++;
    if (size>SIZE_MAX/sizeof(**out)) { freeaddrinfo(addresses); errno=ENOMEM; return EAI_SYSTEM; }
    struct urc_net_addr *buffer=malloc((size ? size : 1)*sizeof(*buffer));
    if (!buffer) { freeaddrinfo(addresses); errno=ENOMEM; return EAI_SYSTEM; }
    size_t index=0;
    for (struct addrinfo *p=addresses;p;p=p->ai_next) {
        if (p->ai_family!=AF_INET && p->ai_family!=AF_INET6) continue;
        if (net_decode(p->ai_addr,p->ai_addrlen,&buffer[index])<0) continue;
        buffer[index++].port=port;
    }
    freeaddrinfo(addresses);
    *out=buffer;
    *count=index;
    return 0;
}
const char *__urc_net_resolve_error(int code) { return gai_strerror(code); }
int __urc_net_resolve_is_system(int code) { return code==EAI_SYSTEM; }
