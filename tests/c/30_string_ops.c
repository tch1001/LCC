extern long write(int fd, const void *buf, unsigned long n);
static char out[64];
static int itoa10(int v, char *b) {
  char tmp[16]; int n = 0, neg = 0, i;
  if (v < 0) { neg = 1; v = -v; }
  if (v == 0) tmp[n++] = '0';
  while (v) { tmp[n++] = (char)('0' + v % 10); v /= 10; }
  i = 0;
  if (neg) b[i++] = '-';
  while (n) b[i++] = tmp[--n];
  return i;
}
int main(void) {
  int len = 0;
  len += itoa10(-12345, out + len);
  out[len++] = ' ';
  len += itoa10(0, out + len);
  out[len++] = ' ';
  len += itoa10(2147483647, out + len);
  out[len++] = '\n';
  write(1, out, (unsigned long)len);
  return len;
}
