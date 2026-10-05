// FLAGS: -fstruct-passing
/* 2-D arrays, arrays of structs, and arrays of arrays of structs.
   Exercises: multi-dimensional indexing, row pointers (int (*)[N]),
   struct assignment, arrays of structs passed by pointer, sizeof of
   composites, designated array initializers. */
#include <stdio.h>

#define N 12

static int a[N][N], b[N][N], c[N][N];

struct point { int x, y; };
struct cell { struct point p; char tag[4]; double w; };

static struct cell grid[4][3];

static void matmul(int n, int lhs[][N], int rhs[][N], int dst[][N])
{
  int i, j, k;
  for (i = 0; i < n; i++)
    for (j = 0; j < n; j++) {
      int s = 0;
      for (k = 0; k < n; k++) s += lhs[i][k] * rhs[k][j];
      dst[i][j] = s;
    }
}

static void transpose(int n, int m[][N])
{
  int i, j;
  for (i = 0; i < n; i++)
    for (j = i + 1; j < n; j++) { int t = m[i][j]; m[i][j] = m[j][i]; m[j][i] = t; }
}

static long trace(int n, int (*m)[N])
{
  long s = 0;
  int i;
  for (i = 0; i < n; i++) s += m[i][i];
  return s;
}

static struct point add_point(struct point p, struct point q)
{
  struct point r;
  r.x = p.x + q.x;
  r.y = p.y + q.y;
  return r;
}

static const int tri[3][4] = { {1}, {1, 2}, [2] = {1, 2, 3, 4} };

int main(void)
{
  int i, j;
  long t;

  for (i = 0; i < N; i++)
    for (j = 0; j < N; j++) { a[i][j] = i * N + j; b[i][j] = (i == j) ? 2 : (i - j); }

  matmul(N, a, b, c);
  t = trace(N, c);
  printf("trace(c) = %ld\n", t);
  for (i = 0; i < 4; i++) {
    for (j = 0; j < 4; j++) printf("%7d", c[i][j]);
    printf("\n");
  }
  transpose(N, c);
  printf("trace after transpose = %ld  c[0][3]=%d c[3][0]=%d\n", trace(N, c), c[0][3], c[3][0]);

  for (i = 0; i < 4; i++)
    for (j = 0; j < 3; j++) {
      grid[i][j].p.x = i;
      grid[i][j].p.y = j;
      grid[i][j].tag[0] = (char) ('A' + i);
      grid[i][j].tag[1] = (char) ('0' + j);
      grid[i][j].tag[2] = 0;
      grid[i][j].w = (double) (i * 3 + j) / 4.0;
    }
  for (i = 0; i < 4; i++) {
    for (j = 0; j < 3; j++)
      printf("(%s %d,%d %.2f) ", grid[i][j].tag, grid[i][j].p.x, grid[i][j].p.y, grid[i][j].w);
    printf("\n");
  }

  {
    struct cell tmp = grid[0][0];
    grid[0][0] = grid[3][2];
    grid[3][2] = tmp;
    printf("swapped: %s %s\n", grid[0][0].tag, grid[3][2].tag);
  }

  {
    struct point p = { 3, 4 }, q = { -1, 10 };
    struct point r = add_point(p, add_point(q, p));
    printf("point %d %d\n", r.x, r.y);
  }

  for (i = 0; i < 3; i++) {
    for (j = 0; j < 4; j++) printf("%d ", tri[i][j]);
    printf("\n");
  }

  printf("sizes: point=%d cell=%d grid=%d row=%d a=%d tri=%d\n",
         (int) sizeof(struct point), (int) sizeof(struct cell),
         (int) sizeof(grid), (int) sizeof(grid[0]),
         (int) sizeof(a), (int) sizeof(tri));
  return (int) (t % 128);
}
