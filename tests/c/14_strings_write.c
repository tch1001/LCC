extern long write(int fd, const void *buf, unsigned long n);
extern unsigned long strlen(const char *s);
int main(void) {
  const char *s = "hello, world\n";
  write(1, s, strlen(s));
  write(1, "second line\n", 12);
  return 0;
}
