#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static pid_t planner;
static const char *fault;
static const char *markers;
static const char *host_memory;
static const char *delay_key;

__attribute__((constructor)) static void configure(void) {
    planner = getpid();
    fault = getenv("VLEAN_CERTIFICATE_IO_FAULT");
    markers = getenv("VLEAN_CERTIFICATE_IO_MARKERS");
    host_memory = getenv("VLEAN_CERTIFICATE_IO_HOST_MEMORY");
    delay_key = getenv("VLEAN_CERTIFICATE_IO_DELAY_KEY");
}

static int marker(const char *name, int create) {
    char path[4096];
    if (snprintf(path, sizeof(path), "%s/%s", markers, name) >= sizeof(path))
        abort();
    if (!create)
        return access(path, F_OK) == 0;
    int fd = open(path, O_CREAT | O_WRONLY, 0600);
    if (fd < 0)
        abort();
    close(fd);
    return 1;
}

int open64(const char *path, int flags, ...) {
    int (*real_open)(const char *, int, ...) = dlsym(RTLD_NEXT, "open64");
    mode_t mode = 0;
    if ((flags & O_CREAT) || (flags & O_TMPFILE) == O_TMPFILE) {
        va_list args;
        va_start(args, flags);
        mode = va_arg(args, mode_t);
        va_end(args);
    }
    if (host_memory && planner == getpid()) {
        if (!strcmp(path, "/proc/meminfo"))
            return real_open(host_memory, flags, mode);
        if (!strcmp(path, "/proc/self/cgroup"))
            return real_open("/dev/null", flags, mode);
    }
    return real_open(path, flags, mode);
}

int rename(const char *source, const char *dest) {
    int (*real_rename)(const char *, const char *) = dlsym(RTLD_NEXT, "rename");
    if (!fault)
        return real_rename(source, dest);
    size_t length = strlen(dest);
    if (planner == getpid() && markers) {
        int plan_fault = (!strcmp(fault, "publication") || !strcmp(fault, "publication-once")) &&
                         length >= 10 && !strcmp(dest + length - 10, "/plan.json");
        int manifest_fault = !strcmp(fault, "publication-manifest") &&
                            length >= 14 && !strcmp(dest + length - 14, "/manifest.json");
        if ((plan_fault || manifest_fault) &&
            (strcmp(fault, "publication-once") || !marker("publication-failed", 0))) {
            marker("publication-failed", 1);
            errno = ENOSPC;
            return -1;
        }
    }
    if (planner != getpid() && strstr(dest, "/certificates/recordings/") &&
        length >= 4 && !strcmp(dest + length - 4, ".bin")) {
        if (!strcmp(fault, "space")) {
            errno = ENOSPC;
            return -1;
        }
        if (!strcmp(fault, "reorder") && delay_key && strstr(dest, delay_key)) {
            usleep(1500000);
            marker("delayed-recording", 1);
        }
    }
    return real_rename(source, dest);
}
