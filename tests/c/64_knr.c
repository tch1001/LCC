/* Old-style (K&R) function definitions and declarations, unprototyped
   calls, default argument promotions, and old-style aggregate handling.
   Exercises: LCC/Cparser/Elab's old-style parameter elaboration and the
   `declared without a function prototype` diagnostic path. */
#include <stdio.h>

int add3(a, b, c)
     int a;
     int b, c;
{
  return a + b + c;
}

double scale(x, k)
     double x;
     double k;
{
  return x * k;
}

char pick(s, i)
     const char *s;
     int i;
{
  return s[i];
}

long sum_array(v, n)
     int *v;
     int n;
{
  long s = 0;
  int i;
  for (i = 0; i < n; i++) s += v[i];
  return s;
}

/* short/char parameters are promoted */
int promoted(c, s, f)
     char c;
     short s;
     float f;
{
  return (int) c + (int) s + (int) f;
}

static int counter_knr(step)
     int step;
{
  static int n;
  n += step;
  return n;
}

/* no parameters at all, old style */
int nullary()
{
  return 4242;
}

/* mutual recursion declared old style */
int knr_even();
int knr_odd(n)
     int n;
{
  return n == 0 ? 0 : knr_even(n - 1);
}
int knr_even(n)
     int n;
{
  return n == 0 ? 1 : knr_odd(n - 1);
}

static int data[10] = { 3, 1, 4, 1, 5, 9, 2, 6, 5, 3 };

int main()
{
  int i;
  long acc = 0;

  printf("add3 = %d\n", add3(1, 2, 3));
  printf("scale = %.4f\n", scale(2.5, 1.5));
  printf("pick = %c%c%c\n", pick("abcdef", 0), pick("abcdef", 3), pick("abcdef", 5));
  printf("sum = %ld\n", sum_array(data, 10));
  printf("promoted = %d\n", promoted('A', -300, 2.75f));
  printf("nullary = %d\n", nullary());
  for (i = 1; i <= 5; i++) { acc += counter_knr(i); printf("counter %d\n", counter_knr(0)); }
  printf("even(10)=%d odd(10)=%d even(7)=%d\n", knr_even(10), knr_odd(10), knr_even(7));
  printf("acc = %ld\n", acc);
  return (int) (acc + sum_array(data, 10)) % 128;
}
