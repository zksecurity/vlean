// Linux/glibc sampler for the forked coverage worker. Write only raw PCs in
// the signal handler. Symbolize offline with the offsets from the same binary.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <execinfo.h>
#include <fcntl.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/time.h>
#include <signal.h>
#include <unistd.h>
static int out;
static uintptr_t base;
static int executable(struct dl_phdr_info *i, size_t n, void *ctx) {
    (void)n; (void)ctx;
    base = i->dlpi_addr;
    return 1;
}
static void sample(int sig) {
    (void)sig;
    void *frames[64];
    int n = backtrace(frames, 64);
    uintptr_t offsets[65] = {0};
    for (int j = 0; j < n; ++j) offsets[j] = (uintptr_t)frames[j] - base;
    if (write(out, offsets, sizeof offsets) != sizeof offsets) _exit(2);
}
pid_t fork(void) {
    pid_t (*real_fork)(void) = dlsym(RTLD_NEXT, "fork");
    pid_t pid = real_fork();
    if (pid == 0) {
        char path[4096];
        snprintf(path, sizeof path, "%s/%d.pcs", getenv("G6_SAMPLES"), getpid());
        out = open(path, O_WRONLY | O_CREAT | O_EXCL, 0600);
        if (out < 0) _exit(1);
        dl_iterate_phdr(executable, NULL);
        void *warm[2];
        backtrace(warm, 2);
        signal(SIGPROF, sample);
        struct itimerval t = {{0, 20000}, {0, 20000}};
        setitimer(ITIMER_PROF, &t, NULL);
    }
    return pid;
}
