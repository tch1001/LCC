extern long write(int fd, const void *buf, unsigned long n);
static unsigned long slen(const char *s) { const char *p = s; while (*p) p++; return (unsigned long)(p - s); }
static void reverse(char *s) {
  unsigned long n = slen(s);
  for (unsigned long i = 0; i + 1 < n - i; i++) {
    char t = s[i]; s[i] = s[n-1-i]; s[n-1-i] = t;
  }
}
int main(void) {
  char buf[32];
  const char *src = "abcdefghij";
  unsigned long i;
  for (i = 0; src[i]; i++) buf[i] = src[i];
  buf[i] = 0;
  reverse(buf);
  write(1, buf, slen(buf));
  write(1, "\n", 1);
  return (int)buf[0];
}
