/* Alternating variadic classes force both register save areas to overflow. */
#include <stdarg.h>
#include <stdio.h>

static int sum_pairs(int count, ...)
{
  va_list arguments;
  long long integer_sum = 0;
  double floating_sum = 0.0;
  int index;

  va_start(arguments, count);
  for (index = 0; index < count; ++index) {
    integer_sum += va_arg(arguments, long long);
    floating_sum += va_arg(arguments, double);
  }
  va_end(arguments);

  printf("pairs %lld %.1f\n", integer_sum, floating_sum);
  return integer_sum == 55 && floating_sum == 27.5;
}

int main(void)
{
  return sum_pairs(10,
                   1LL, 0.5, 2LL, 1.0, 3LL, 1.5, 4LL, 2.0, 5LL, 2.5,
                   6LL, 3.0, 7LL, 3.5, 8LL, 4.0, 9LL, 4.5, 10LL, 5.0)
       ? 0 : 1;
}
