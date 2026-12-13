/* Test-only declarations for the preprocessing differential. */
#ifndef TEST_STDLIB_H
#define TEST_STDLIB_H
#include <stddef.h>
extern void *malloc(size_t);
extern void free(void *);
extern void exit(int);
extern void qsort(void *, size_t, size_t, int (*)(const void *, const void *));
#endif
