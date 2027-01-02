#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static const char *fault;
static const char *markers;

__attribute__((constructor)) static void configure(void) {
    fault = getenv("VLEAN_CERTIFICATE_IO_FAULT");
    markers = getenv("VLEAN_CERTIFICATE_IO_MARKERS");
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

int rename(const char *source, const char *dest) {
    int (*real_rename)(const char *, const char *) = dlsym(RTLD_NEXT, "rename");
    if (!fault)
        return real_rename(source, dest);
    size_t length = strlen(dest);
    if (markers) {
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
    // "space.EXT" fails to publish certificate files with that extension.
    if (!strncmp(fault, "space.", 6) && strstr(dest, "/certificates/")) {
        const char *extension = fault + 5;
        size_t suffix = strlen(extension);
        if (length >= suffix && !strcmp(dest + length - suffix, extension)) {
            errno = ENOSPC;
            return -1;
        }
    }
    return real_rename(source, dest);
}
