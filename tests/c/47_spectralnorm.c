/* Spectral norm (benchmarksgame): power iteration on the infinite matrix
   A[i][j] = 1/((i+j)(i+j+1)/2 + i + 1).
   Exercises: double division, int-to-double conversion in an inner loop,
   arrays of double, __builtin_sqrt, function pointers over two kernels. */
#include <stdio.h>

#define N 500

static double u[N], v[N], tmp[N];

static double eval_A(int i, int j)
{
  return 1.0 / (double) ((i + j) * (i + j + 1) / 2 + i + 1);
}

static void eval_A_times_u(int n, const double *src, double *dst)
{
  int i, j;
  for (i = 0; i < n; i++) {
    double s = 0.0;
    for (j = 0; j < n; j++) s += eval_A(i, j) * src[j];
    dst[i] = s;
  }
}

static void eval_At_times_u(int n, const double *src, double *dst)
{
  int i, j;
  for (i = 0; i < n; i++) {
    double s = 0.0;
    for (j = 0; j < n; j++) s += eval_A(j, i) * src[j];
    dst[i] = s;
  }
}

static void eval_AtA_times_u(int n, const double *src, double *dst)
{
  eval_A_times_u(n, src, tmp);
  eval_At_times_u(n, tmp, dst);
}

typedef void (*kernel)(int, const double *, double *);

int main(void)
{
  int i;
  double vBv = 0.0, vv = 0.0;
  kernel k = eval_AtA_times_u;

  for (i = 0; i < N; i++) u[i] = 1.0;
  for (i = 0; i < 10; i++) {
    k(N, u, v);
    k(N, v, u);
  }
  for (i = 0; i < N; i++) { vBv += u[i] * v[i]; vv += v[i] * v[i]; }
  printf("%.9f\n", __builtin_sqrt(vBv / vv));
  printf("u[0]=%.9f v[0]=%.9f\n", u[0], v[0]);
  return (int) (vv * 1000.0) % 100;
}
