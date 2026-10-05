/* Reimplementations of the classic string.h functions, checked against
   each other and against a hand-rolled reference.
   Exercises: char pointers, pointer subtraction, const correctness,
   size_t, restrict-free copies, unsigned char comparison semantics. */
#include <stdio.h>

typedef unsigned long size_t_;

static size_t_ my_strlen(const char *s)
{
  const char *p = s;
  while (*p) p++;
  return (size_t_) (p - s);
}

static char *my_strcpy(char *d, const char *s)
{
  char *r = d;
  while ((*d++ = *s++) != 0) ;
  return r;
}

static char *my_strncpy(char *d, const char *s, size_t_ n)
{
  size_t_ i;
  for (i = 0; i < n && s[i]; i++) d[i] = s[i];
  for (; i < n; i++) d[i] = 0;
  return d;
}

static char *my_strcat(char *d, const char *s)
{
  char *p = d;
  while (*p) p++;
  while ((*p++ = *s++) != 0) ;
  return d;
}

static int my_strcmp(const char *a, const char *b)
{
  while (*a && (unsigned char) *a == (unsigned char) *b) { a++; b++; }
  return (int) (unsigned char) *a - (int) (unsigned char) *b;
}

static int my_strncmp(const char *a, const char *b, size_t_ n)
{
  size_t_ i;
  for (i = 0; i < n; i++) {
    unsigned char x = (unsigned char) a[i], y = (unsigned char) b[i];
    if (x != y) return (int) x - (int) y;
    if (x == 0) return 0;
  }
  return 0;
}

static char *my_strchr(const char *s, int c)
{
  char ch = (char) c;
  for (;;) {
    if (*s == ch) return (char *) s;
    if (*s == 0) return 0;
    s++;
  }
}

static char *my_strrchr(const char *s, int c)
{
  const char *last = 0;
  char ch = (char) c;
  for (;;) {
    if (*s == ch) last = s;
    if (*s == 0) break;
    s++;
  }
  return (char *) last;
}

static char *my_strstr(const char *h, const char *n)
{
  size_t_ nl = my_strlen(n);
  if (nl == 0) return (char *) h;
  for (; *h; h++)
    if (my_strncmp(h, n, nl) == 0) return (char *) h;
  return 0;
}

static void *my_memcpy(void *d, const void *s, size_t_ n)
{
  unsigned char *dp = (unsigned char *) d;
  const unsigned char *sp = (const unsigned char *) s;
  size_t_ i;
  for (i = 0; i < n; i++) dp[i] = sp[i];
  return d;
}

static void *my_memmove(void *d, const void *s, size_t_ n)
{
  unsigned char *dp = (unsigned char *) d;
  const unsigned char *sp = (const unsigned char *) s;
  if (dp < sp) { size_t_ i; for (i = 0; i < n; i++) dp[i] = sp[i]; }
  else { size_t_ i = n; while (i-- > 0) dp[i] = sp[i]; }
  return d;
}

static void *my_memset(void *d, int c, size_t_ n)
{
  unsigned char *dp = (unsigned char *) d;
  size_t_ i;
  for (i = 0; i < n; i++) dp[i] = (unsigned char) c;
  return d;
}

static int my_memcmp(const void *a, const void *b, size_t_ n)
{
  const unsigned char *x = (const unsigned char *) a;
  const unsigned char *y = (const unsigned char *) b;
  size_t_ i;
  for (i = 0; i < n; i++) if (x[i] != y[i]) return (int) x[i] - (int) y[i];
  return 0;
}

static char buf[128], buf2[128];

static const char *samples[] = {
  "", "a", "abc", "abcdef", "hello, world", "\xff\xfe", "zzz", "abd"
};
#define NS ((int) (sizeof(samples) / sizeof(samples[0])))

static int sgn(int x) { return (x > 0) - (x < 0); }

int main(void)
{
  int i, j;
  unsigned long acc = 0;

  for (i = 0; i < NS; i++)
    printf("len(%s) = %lu\n", samples[i], (unsigned long) my_strlen(samples[i]));

  for (i = 0; i < NS; i++) {
    for (j = 0; j < NS; j++) {
      int c = sgn(my_strcmp(samples[i], samples[j]));
      acc = acc * 3u + (unsigned long) (c + 1);
      printf("%d", c + 1);
    }
    printf("\n");
  }

  my_strcpy(buf, "hello");
  my_strcat(buf, ", ");
  my_strcat(buf, "world");
  printf("cat: %s (%lu)\n", buf, (unsigned long) my_strlen(buf));

  my_strncpy(buf2, buf, 20);
  printf("ncpy: %s cmp=%d ncmp5=%d\n", buf2, my_strcmp(buf, buf2), my_strncmp(buf, "hellX", 4));

  printf("chr o: %s  rchr o: %s  chr z: %s\n",
         my_strchr(buf, 'o'), my_strrchr(buf, 'o'),
         my_strchr(buf, 'z') ? "yes" : "(null)");
  printf("strstr: %s | %s | %s\n",
         my_strstr(buf, "world"), my_strstr(buf, ""),
         my_strstr(buf, "planet") ? "found" : "(null)");

  my_memset(buf2, '.', sizeof(buf2));
  my_memcpy(buf2, "0123456789", 10);
  my_memmove(buf2 + 3, buf2, 10);
  buf2[20] = 0;
  printf("mem: %s memcmp=%d %d\n", buf2,
         sgn(my_memcmp("abc", "abd", 3)), my_memcmp("abc", "abc", 3));

  printf("acc = %lu\n", acc);
  return (int) (acc & 0x7f);
}
