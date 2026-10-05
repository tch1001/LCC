/* Radix-2 Cooley-Tukey FFT on doubles, with a self-contained sin/cos
   (no libm at link time).  Exercises: double arithmetic, arrays of
   doubles, bit-reversal permutation, Horner polynomial evaluation,
   int<->double conversions. */
#include <stdio.h>

#define LOGN 10
#define N (1 << LOGN)

static const double PI      = 3.14159265358979323846;
static const double HALF_PI = 1.57079632679489661923;
static const double TWO_OVER_PI = 0.63661977236758134308;

static double poly_sin(double r)
{
  double r2 = r * r;
  return r * (1.0
       + r2 * (-1.0 / 6.0
       + r2 * (1.0 / 120.0
       + r2 * (-1.0 / 5040.0
       + r2 * (1.0 / 362880.0
       + r2 * (-1.0 / 39916800.0))))));
}

static double poly_cos(double r)
{
  double r2 = r * r;
  return 1.0
       + r2 * (-1.0 / 2.0
       + r2 * (1.0 / 24.0
       + r2 * (-1.0 / 720.0
       + r2 * (1.0 / 40320.0
       + r2 * (-1.0 / 3628800.0)))));
}

/* Reduce x to r in [-pi/4, pi/4] and a quadrant index 0..3. */
static int reduce(double x, double *r)
{
  double t = x * TWO_OVER_PI;
  long k = (long) (t >= 0.0 ? t + 0.5 : t - 0.5);
  *r = x - (double) k * HALF_PI;
  k = k % 4;
  if (k < 0) k += 4;
  return (int) k;
}

static double my_sin(double x)
{
  double r;
  int q = reduce(x, &r);
  switch (q) {
    case 0: return poly_sin(r);
    case 1: return poly_cos(r);
    case 2: return -poly_sin(r);
    default: return -poly_cos(r);
  }
}

static double my_cos(double x)
{
  double r;
  int q = reduce(x, &r);
  switch (q) {
    case 0: return poly_cos(r);
    case 1: return -poly_sin(r);
    case 2: return -poly_cos(r);
    default: return poly_sin(r);
  }
}

static double re[N];
static double im[N];

static void fft(double *ar, double *ai, int n, int logn)
{
  int i, j, m, step;

  /* bit-reversal permutation */
  j = 0;
  for (i = 1; i < n; i++) {
    int bit = n >> 1;
    while (j & bit) { j ^= bit; bit >>= 1; }
    j |= bit;
    if (i < j) {
      double t;
      t = ar[i]; ar[i] = ar[j]; ar[j] = t;
      t = ai[i]; ai[i] = ai[j]; ai[j] = t;
    }
  }
  (void) logn;

  for (step = 1; step < n; step <<= 1) {
    int len = step << 1;
    double ang = -PI / (double) step;
    for (i = 0; i < n; i += len) {
      for (m = 0; m < step; m++) {
        double w  = ang * (double) m;
        double wr = my_cos(w);
        double wi = my_sin(w);
        double xr = ar[i + m + step] * wr - ai[i + m + step] * wi;
        double xi = ar[i + m + step] * wi + ai[i + m + step] * wr;
        ar[i + m + step] = ar[i + m] - xr;
        ai[i + m + step] = ai[i + m] - xi;
        ar[i + m] += xr;
        ai[i + m] += xi;
      }
    }
  }
}

int main(void)
{
  int i;
  double total = 0.0;

  printf("sin(1) = %.9f  cos(1) = %.9f\n", my_sin(1.0), my_cos(1.0));
  printf("sin(10) = %.9f cos(-4) = %.9f\n", my_sin(10.0), my_cos(-4.0));

  for (i = 0; i < N; i++) {
    double t = (double) i / (double) N;
    re[i] = my_sin(2.0 * PI * 8.0 * t) + 0.5 * my_cos(2.0 * PI * 40.0 * t);
    im[i] = 0.0;
  }

  fft(re, im, N, LOGN);

  for (i = 0; i < N; i++) {
    double mag = re[i] * re[i] + im[i] * im[i];
    total += mag;
    if (mag > 1000.0)
      printf("bin %4d magnitude^2 %.4f\n", i, mag);
  }
  printf("energy %.4f\n", total / (double) N);
  return (int) ((long) total % 100);
}
