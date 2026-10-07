/* Restrict-qualified ranges, one-past pointers, pointer subtraction, and
   pointers to complete rows.  All comparisons stay within one array. */
#include <stddef.h>
#include <stdio.h>

static int sum_forward(const int *restrict first, const int *restrict last)
{
  int total = 0;
  while (first != last) total += *first++;
  return total;
}

static int sum_reverse(const int *restrict first, const int *restrict last)
{
  int total = 0;
  while (last != first) total += *--last;
  return total;
}

static void blend(int *restrict destination, const int *restrict left,
                  const int *restrict right, int count)
{
  int i;
  for (i = 0; i < count; ++i) destination[i] = left[i] + right[i];
}

int main(void)
{
  int values[] = { 3, 1, 4, 1, 5, 9, 2, 6 };
  int left[] = { 1, 2, 3, 4, 5, 6 };
  int right[] = { 10, 20, 30, 40, 50, 60 };
  int mixed[6];
  int matrix[3][4];
  int (*rows)[4] = matrix;
  int (*rows_end)[4] = matrix + 3;
  int *begin = values;
  int *middle = values + 4;
  int *end = values + 8;
  int *chosen;
  int forward;
  int reverse;
  int matrix_sum = 0;
  int mixed_sum = 0;
  int i, j;

  for (i = 0; i < 3; ++i)
    for (j = 0; j < 4; ++j)
      rows[i][j] = i * 4 + j + 1;

  forward = sum_forward(begin, end);
  reverse = sum_reverse(begin, end);
  chosen = forward == reverse ? middle + 2 : begin;
  blend(mixed, left, right, 6);
  for (i = 0; i < 4; ++i) matrix_sum += rows[1][i];
  for (i = 0; i < 6; ++i) mixed_sum += mixed[i];

  printf("range %ld %ld %d %d chosen %d ordered %d\n",
         (long) (end - begin), (long) (middle - begin), forward, reverse,
         *chosen, begin < middle && middle < end);
  printf("rows %ld middle-sum %d mixed %d %d %d\n",
         (long) (rows_end - rows), matrix_sum,
         mixed[0], mixed[5], mixed_sum);

  return end - begin == 8 && middle - begin == 4
      && forward == 31 && reverse == 31 && *chosen == 2
      && rows_end - rows == 3 && matrix_sum == 26
      && mixed[0] == 11 && mixed[5] == 66 && mixed_sum == 231 ? 0 : 1;
}
