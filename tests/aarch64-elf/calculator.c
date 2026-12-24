/* Evaluates expressions from the standard input, one per line. */
#include <stdio.h>

static long long values[100];
static char operators[100];
static int value_count, operator_count, failed;

static int level(int c) { return c == '(' ? 0 : c == '+' || c == '-' ? 1 : 2; }

static void apply(void)
{
  long long x, y;
  char c = operators[--operator_count];
  if (value_count < 2) { failed = 1; return; }
  y = values[--value_count];
  x = values[value_count - 1];
  switch (c) {
  case '+': x += y; break;
  case '-': x -= y; break;
  case '*': x *= y; break;
  case '/': if (y) x /= y; else failed = 1; break;
  case '%': if (y) x %= y; else failed = 1; break;
  default: failed = 1;
  }
  values[value_count - 1] = x;
}

int main(void)
{
  int c = getchar(), lines = 0;
  while (c != EOF) {
    value_count = operator_count = failed = 0;
    while (c != '\n' && c != EOF) {
      if (c >= '0' && c <= '9') {
        long long n = 0;
        while (c >= '0' && c <= '9') { n = n * 10 + (c - '0'); c = getchar(); }
        values[value_count++] = n;
        continue;
      }
      if (c == '(') operators[operator_count++] = c;
      else if (c == ')') {
        while (operator_count && operators[operator_count - 1] != '(') apply();
        if (operator_count) operator_count--; else failed = 1;
      } else if (c != ' ') {
        while (operator_count && level(operators[operator_count - 1]) >= level(c)) apply();
        operators[operator_count++] = c;
      }
      c = getchar();
    }
    while (operator_count) apply();
    lines++;
    if (failed || value_count != 1) printf("line %d: error\n", lines);
    else printf("line %d: %lld\n", lines, values[0]);
    c = getchar();
  }
  return lines;
}
