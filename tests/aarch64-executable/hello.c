/* A string, printed with putchar. */
int putchar(int c);

static void print(const char *s)
{
  while (*s) putchar(*s++);
}

int main(void)
{
  print("Hello from verified machine words!\n");
  return 0;
}
