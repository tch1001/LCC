/* The C library for tests/arm-run.py, compiled by clang for the target of the
   code under test. Functions marked HOST are run by the emulator. */
typedef __SIZE_TYPE__ size_t;
typedef int (*cmp)(const void *, const void *);

#ifdef __thumb__
#define HOST(name) __asm__(".text\n.globl " #name "\n.balign 4\n.type " #name ",%function\n.thumb_func\n" #name ": bx lr\n");
#else
#define HOST(name) __asm__(".text\n.globl " #name "\n.balign 4\n.type " #name ",%function\n" #name ": bx lr\n");
#endif
extern int printf(const char *, ...);
HOST(printf) HOST(fprintf) HOST(exit) HOST(abort) HOST(write) HOST(getchar)
HOST(sin) HOST(cos) HOST(tan) HOST(asin) HOST(acos) HOST(atan) HOST(atan2) HOST(pow) HOST(sqrt)
HOST(floor) HOST(ceil) HOST(exp) HOST(log) HOST(fmod) HOST(fabs)
/* The run-time ABI. The code under test uses the first two; clang uses all. */
HOST(__aeabi_idiv) HOST(__aeabi_uidiv) HOST(__aeabi_idivmod) HOST(__aeabi_uidivmod)
HOST(__aeabi_ldivmod) HOST(__aeabi_uldivmod) HOST(__aeabi_l2d) HOST(__aeabi_ul2d) HOST(__aeabi_l2f)
HOST(__aeabi_ul2f) HOST(__aeabi_d2lz) HOST(__aeabi_d2ulz) HOST(__aeabi_f2lz) HOST(__aeabi_f2ulz)

void *stdin, *stdout, *stderr;
static char heap[1 << 25] __attribute__((aligned(16)));
static size_t used;

size_t strlen(const char *s) { size_t n = 0; while (s[n]) n++; return n; }
void *memcpy(void *d, const void *s, size_t n) {
  for (size_t i = 0; i < n; i++) ((volatile char *)d)[i] = ((const char *)s)[i];
  return d;
}
void *memmove(void *d, const void *s, size_t n) {
  if (d < s) return memcpy(d, s, n);
  while (n--) ((volatile char *)d)[n] = ((const char *)s)[n];
  return d;
}
void *memset(void *d, int c, size_t n) {
  for (size_t i = 0; i < n; i++) ((volatile char *)d)[i] = c;
  return d;
}
int memcmp(const void *a, const void *b, size_t n) {
  const unsigned char *x = a, *y = b;
  for (; n; n--, x++, y++) if (*x != *y) return *x - *y;
  return 0;
}
int strcmp(const char *a, const char *b) {
  while (*a && *a == *b) a++, b++;
  return (unsigned char)*a - (unsigned char)*b;
}
char *strcpy(char *d, const char *s) { memcpy(d, s, strlen(s) + 1); return d; }
static void *freed[256];  /* blocks of n * 16 bytes */
void *malloc(size_t n) {
  size_t at = used + 16;
  n = n ? (n + 15) & ~(size_t)15 : 16;
  if (n / 16 < 256 && freed[n / 16]) {
    void **p = freed[n / 16];
    freed[n / 16] = *p;
    return p;
  }
  if (n > sizeof heap - at) return 0;
  *(size_t *)(heap + used) = n;
  used = at + n;
  return heap + at;
}
void free(void *p) {
  size_t n = p ? *(size_t *)((char *)p - 16) / 16 : 256;
  if (n < 256) *(void **)p = freed[n], freed[n] = p;
}
void *calloc(size_t n, size_t k) {
  void *p = malloc(n * k);
  return p ? memset(p, 0, n * k) : p;
}
void *realloc(void *p, size_t n) {
  void *q = malloc(n);
  if (p && q) { size_t m = *(size_t *)((char *)p - 16); memcpy(q, p, m < n ? m : n); free(p); }
  return q;
}
int abs(int n) { return n < 0 ? -n : n; }
int atoi(const char *s) {
  int n = 0, neg = 0;
  while (*s == ' ') s++;
  if (*s == '-') neg = 1, s++;
  while (*s >= '0' && *s <= '9') n = n * 10 + *s++ - '0';
  return neg ? -n : n;
}
static void swap(char *a, char *b, size_t w) {
  while (w--) { char t = *a; *a++ = *b; *b++ = t; }
}
void qsort(void *base, size_t n, size_t w, cmp f) {  /* insertion sort: stable */
  for (size_t i = 1; i < n; i++)
    for (size_t j = i; j && f((char *)base + (j - 1) * w, (char *)base + j * w) > 0; j--)
      swap((char *)base + (j - 1) * w, (char *)base + j * w, w);
}
void *bsearch(const void *key, const void *base, size_t n, size_t w, cmp f) {
  while (n) {
    const char *mid = (const char *)base + n / 2 * w;
    int c = f(key, mid);
    if (!c) return (void *)mid;
    if (c > 0) base = mid + w, n -= n / 2 + 1; else n /= 2;
  }
  return 0;
}
int putchar(int c) { printf("%c", c); return c; }
int putc(int c, void *f) { (void)f; return putchar(c); }
int fputc(int c, void *f) { (void)f; return putchar(c); }
int puts(const char *s) { printf("%s\n", s); return 0; }
void __aeabi_memcpy(void *d, const void *s, size_t n) { memcpy(d, s, n); }
void __aeabi_memcpy4(void *d, const void *s, size_t n) { memcpy(d, s, n); }
void __aeabi_memcpy8(void *d, const void *s, size_t n) { memcpy(d, s, n); }
void __aeabi_memmove(void *d, const void *s, size_t n) { memmove(d, s, n); }
void __aeabi_memset(void *d, size_t n, int c) { memset(d, c, n); }
void __aeabi_memclr(void *d, size_t n) { memset(d, 0, n); }
void __aeabi_memclr4(void *d, size_t n) { memset(d, 0, n); }
void __aeabi_memclr8(void *d, size_t n) { memset(d, 0, n); }
