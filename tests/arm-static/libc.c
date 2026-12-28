/* Functions that some test programs declare themselves instead of including a
   header. tests/arm-static.py gives this file to lcc-arm as one more file of
   such a program, so that it is compiled and linked with it. */
int putchar(int c);

long write(int fd, const void *buf, unsigned long n)
{
  const char *s = buf;
  if (fd == 1) for (unsigned long k = 0; k < n; k++) putchar(s[k]);
  return n;
}

unsigned long strlen(const char *s)
{
  unsigned long n = 0;
  while (s[n]) n++;
  return n;
}
