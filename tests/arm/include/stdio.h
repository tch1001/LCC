/* The part of the C library that tests/arm-run.py provides. */
#ifndef LCC_TEST_STDIO_H
#define LCC_TEST_STDIO_H
#include <stddef.h>
typedef struct FILE FILE;
extern FILE *stdin, *stdout, *stderr;
#define EOF (-1)
int printf(const char *, ...);
int fprintf(FILE *, const char *, ...);
int puts(const char *);
int putchar(int);
int getchar(void);
int putc(int, FILE *);
int fputc(int, FILE *);
#endif
