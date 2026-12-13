/* Tests are isolated in child processes. A Rust panic is identified through a
 * private pipe, never inferred from an arbitrary signal or failure exit code. */
static int urc_test_panic_fd=-1;
int __urc_test_active(void) { return urc_test_panic_fd>=0; }
void __urc_test_panic(const unsigned char *message,size_t length) {
    if (urc_test_panic_fd<0) return;
    const char marker[] = {'P', message ? 'S' : 'O'};
    (void)write(urc_test_panic_fd, marker, sizeof(marker));
    while (length) {
        ssize_t n=write(urc_test_panic_fd,message,length);
        if (n<0) { if (errno==EINTR) continue; break; }
        message+=n; length-=n;
    }
}
int __urc_test_run(int (*function)(void *),void *data,struct urc_capture *capture,int *status,int nocapture) {
    int output[2],panic_pipe[2];
    if (pipe(output)<0) return -1;
    if (pipe(panic_pipe)<0) { int e=errno;close(output[0]);close(output[1]);errno=e;return -1; }
    for (int i=0;i<2;i++) {
        fcntl(output[i],F_SETFD,FD_CLOEXEC);
        fcntl(panic_pipe[i],F_SETFD,FD_CLOEXEC);
    }
    pid_t pid=fork();
    if (pid==0) {
        close(output[0]);close(panic_pipe[0]);
        if (!nocapture) { dup2(output[1],1);dup2(output[1],2); }
        close(output[1]);
        urc_test_panic_fd=panic_pipe[1];
        int code=function(data);
        fflush(NULL);
        _exit(code);
    }
    int error=errno;
    close(output[1]);close(panic_pipe[1]);
    if (pid<0) { close(output[0]);close(panic_pipe[0]);errno=error;return -1; }
    int result=__urc_capture(output[0],panic_pipe[0],capture);
    error=errno;
    close(output[0]);close(panic_pipe[0]);
    if (__urc_wait(pid,status,0)<0 && !result) return -1;
    if (result) errno=error;
    return result;
}
