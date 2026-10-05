/* Quicksort (median-of-three, explicit stack) and heapsort on int arrays,
   plus an insertion sort used as the reference.
   Exercises: recursion-free stack machine, swaps through pointers,
   array indexing with computed indices, do/while, unsigned arithmetic. */
#include <stdio.h>

#define N 4000

static int a[N], b[N], c[N];

static unsigned rng_state = 12345u;
static unsigned rnd(void)
{
  rng_state = rng_state * 1103515245u + 12345u;
  return (rng_state >> 16) & 0x7fffu;
}

static void swap(int *x, int *y) { int t = *x; *x = *y; *y = t; }

static void quicksort(int *v, int n)
{
  int lo_stack[64], hi_stack[64];
  int sp = 0;
  lo_stack[sp] = 0; hi_stack[sp] = n - 1; sp++;
  while (sp > 0) {
    int lo, hi;
    sp--;
    lo = lo_stack[sp]; hi = hi_stack[sp];
    while (lo < hi) {
      int mid = lo + (hi - lo) / 2;
      int i, j, pivot;
      if (v[mid] < v[lo]) swap(&v[mid], &v[lo]);
      if (v[hi] < v[lo]) swap(&v[hi], &v[lo]);
      if (v[hi] < v[mid]) swap(&v[hi], &v[mid]);
      pivot = v[mid];
      i = lo; j = hi;
      do {
        while (v[i] < pivot) i++;
        while (v[j] > pivot) j--;
        if (i <= j) { swap(&v[i], &v[j]); i++; j--; }
      } while (i <= j);
      if (j - lo < hi - i) {
        if (i < hi) { lo_stack[sp] = i; hi_stack[sp] = hi; sp++; }
        hi = j;
      } else {
        if (lo < j) { lo_stack[sp] = lo; hi_stack[sp] = j; sp++; }
        lo = i;
      }
    }
  }
}

static void sift_down(int *v, int start, int end)
{
  int root = start;
  while (2 * root + 1 <= end) {
    int child = 2 * root + 1;
    int s = root;
    if (v[s] < v[child]) s = child;
    if (child + 1 <= end && v[s] < v[child + 1]) s = child + 1;
    if (s == root) return;
    swap(&v[root], &v[s]);
    root = s;
  }
}

static void heapsort(int *v, int n)
{
  int start, end;
  for (start = (n - 2) / 2; start >= 0; start--) sift_down(v, start, n - 1);
  for (end = n - 1; end > 0; end--) { swap(&v[0], &v[end]); sift_down(v, 0, end - 1); }
}

static void insertion_sort(int *v, int n)
{
  int i, j;
  for (i = 1; i < n; i++) {
    int key = v[i];
    for (j = i - 1; j >= 0 && v[j] > key; j--) v[j + 1] = v[j];
    v[j + 1] = key;
  }
}

static int sorted(const int *v, int n)
{
  int i;
  for (i = 1; i < n; i++) if (v[i - 1] > v[i]) return 0;
  return 1;
}

static long checksum(const int *v, int n)
{
  long s = 0;
  int i;
  for (i = 0; i < n; i++) s += (long) v[i] * (i + 1);
  return s;
}

int main(void)
{
  int i;
  for (i = 0; i < N; i++) { a[i] = (int) rnd() - 16000; b[i] = a[i]; c[i] = a[i]; }
  quicksort(a, N);
  heapsort(b, N);
  insertion_sort(c, N);
  printf("quick sorted=%d sum=%ld\n", sorted(a, N), checksum(a, N));
  printf("heap  sorted=%d sum=%ld\n", sorted(b, N), checksum(b, N));
  printf("ins   sorted=%d sum=%ld\n", sorted(c, N), checksum(c, N));
  for (i = 0; i < N; i++)
    if (a[i] != b[i] || a[i] != c[i]) { printf("MISMATCH at %d\n", i); return 1; }
  printf("first %d %d %d last %d %d %d\n", a[0], a[1], a[2], a[N-3], a[N-2], a[N-1]);
  return (int) (checksum(a, N) % 100);
}
