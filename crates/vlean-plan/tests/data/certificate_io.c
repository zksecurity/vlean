#define _GNU_SOURCE
#include <dirent.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

static pid_t planner;
static const char *fault;
static const char *markers;
static const char *host_memory;
static int failed_writer;
static int packing_published;
static int export_opened;
static int staging_seeded;
static int fallback_checked;

__attribute__((constructor)) static void configure(void) {
    planner = getpid();
    fault = getenv("VLEAN_CERTIFICATE_IO_FAULT");
    markers = getenv("VLEAN_CERTIFICATE_IO_MARKERS");
    host_memory = getenv("VLEAN_CERTIFICATE_IO_HOST_MEMORY");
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

static void wait_for(const char *name) {
    for (int i = 0; i < 60000; i++) {
        if (marker(name, 0))
            return;
        usleep(1000);
    }
    abort();
}

static void observe_selection_fallback(const char *path) {
    const char *run = getenv("VLEAN_CERTIFICATE_IO_RUN");
    const char *name = strrchr(path, '/');
    if (!run || !markers)
        abort();
    if (!name)
        return;
    // Budget validation reads meminfo before loading the export. Wait for
    // the selection admission check, which runs after that load.
    if (!staging_seeded && export_opened && !strcmp(path, "/proc/meminfo")) {
        char source[4096], cache[4096], staging[4096];
        if (snprintf(source, sizeof(source), "%s/packing", markers) >= sizeof(source) ||
            snprintf(cache, sizeof(cache), "%s/certificates", run) >= sizeof(cache) ||
            snprintf(staging, sizeof(staging), "%s/packing", cache) >= sizeof(staging))
            abort();
        if (mkdir(cache, 0700) || rename(source, staging))
            abort();
        staging_seeded = 1;
        marker("staging-seeded", 1);
    } else if (!strcmp(name, "/PhaseA.ndjson")) {
        export_opened = 1;
        if (staging_seeded && !fallback_checked) {
            char staged[4096];
            if (snprintf(staged, sizeof(staged), "%s/certificates/packing", run) >= sizeof(staged))
                abort();
            if (access(staged, F_OK) && errno == ENOENT)
                marker("staging-cleared-at-reload", 1);
            fallback_checked = 1;
        }
    }
}

static int after_packing(const char *name) {
    return fault && packing_published && planner == getpid() && !strcmp(fault, name);
}

DIR *opendir(const char *path) {
    DIR *(*real_opendir)(const char *) = dlsym(RTLD_NEXT, "opendir");
    if (after_packing("cannot-check-threads") && !strcmp(path, "/proc/self/task")) {
        errno = EACCES;
        return NULL;
    }
    return real_opendir(path);
}

pid_t fork(void) {
    pid_t (*real_fork)(void) = dlsym(RTLD_NEXT, "fork");
    if (after_packing("cannot-start-pool")) {
        errno = EAGAIN;
        return -1;
    }
    return real_fork();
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
    if (fault && planner == getpid()) {
        if (!strcmp(fault, "selection-fallback"))
            observe_selection_fallback(path);
        if ((!strcmp(fault, "unmeasured-export") && !strcmp(path, "/proc/self/smaps_rollup")) ||
            (!strcmp(fault, "unreadable-headroom") && packing_published &&
             !strcmp(path, "/proc/meminfo"))) {
            errno = EACCES;
            return -1;
        }
        if (after_packing("no-headroom") && !strcmp(path, "/proc/meminfo")) {
            char available[4096];
            if (snprintf(available, sizeof(available), "%s/available", markers) >= sizeof(available))
                abort();
            return real_open(available, flags, mode);
        }
        // Keep the admission test independent of host and cgroup headroom.
        if (host_memory && !strcmp(path, "/proc/meminfo"))
            return real_open(host_memory, flags, mode);
        if (host_memory && !strcmp(path, "/proc/self/cgroup"))
            return real_open("/dev/null", flags, mode);
    }
    return real_open(path, flags, mode);
}

int rename(const char *source, const char *dest) {
    int (*real_rename)(const char *, const char *) = dlsym(RTLD_NEXT, "rename");
    if (!fault || !markers)
        return real_rename(source, dest);
    if (planner == getpid()) {
        if (strstr(source, "/certificates/packing/"))
            packing_published = 1;
        size_t length = strlen(dest);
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
        return real_rename(source, dest);
    }
    const char *job = strstr(dest, "/certificates/packing/");
    size_t length = strlen(dest);
    if (!job || length < 4 || strcmp(dest + length - 4, ".bin"))
        return real_rename(source, dest);
    job += strlen("/certificates/packing/");
    if (!strcmp(fault, "stop") && !strncmp(job, "0/", 2)) {
        int result = real_rename(source, dest);
        if (!result) {
            marker("staged", 1);
            raise(SIGSTOP);
        }
        return result;
    }
    if (!strcmp(fault, "singleton-stop") && !strncmp(job, "singletons/0/", 13)) {
        int result = real_rename(source, dest);
        if (!result) {
            marker("staged", 1);
            raise(SIGSTOP);
        }
        return result;
    }
    if (strcmp(fault, "space"))
        return real_rename(source, dest);

    // Arrange for a second worker to have passed the write latch when the
    // first worker's publication fails. Observe the actual latch notification.
    if (!strncmp(job, "0/", 2)) {
        wait_for("writer-ready");
        failed_writer = 1;
        errno = ENOSPC;
        return -1;
    }
    if (marker("failure-latched", 0)) {
        marker("late-write", 1);
    } else {
        marker("writer-ready", 1);
        wait_for("failure-latched");
        marker("in-flight-write", 1);
    }
    return real_rename(source, dest);
}

static ssize_t track_notification(ssize_t result, const void *buffer, size_t length) {
    if (failed_writer && result > 0 && length > 5 && !memcmp(buffer, "save ", 5)) {
        failed_writer = 0;
        marker("failure-latched", 1);
    }
    return result;
}

ssize_t write(int fd, const void *buffer, size_t length) {
    ssize_t (*real_write)(int, const void *, size_t) = dlsym(RTLD_NEXT, "write");
    return track_notification(real_write(fd, buffer, length), buffer, length);
}

ssize_t send(int fd, const void *buffer, size_t length, int flags) {
    ssize_t (*real_send)(int, const void *, size_t, int) = dlsym(RTLD_NEXT, "send");
    return track_notification(real_send(fd, buffer, length, flags), buffer, length);
}

ssize_t sendto(int fd, const void *buffer, size_t length, int flags,
               const struct sockaddr *address, socklen_t address_length) {
    ssize_t (*real_sendto)(int, const void *, size_t, int, const struct sockaddr *, socklen_t) =
        dlsym(RTLD_NEXT, "sendto");
    return track_notification(real_sendto(fd, buffer, length, flags, address, address_length),
                              buffer, length);
}
