// FLAGS: -fstruct-passing
/* Small, mixed-class, and hidden-result aggregate calls. */
#include <stdio.h>

struct pair {
  int left;
  int right;
};

struct mixed {
  double scale;
  long long bias;
};

struct large {
  long long words[5];
  double fraction;
};

static struct pair alter_pair(struct pair value, int delta)
  __attribute__((noinline));
static struct mixed alter_mixed(struct mixed value)
  __attribute__((noinline));
static struct large alter_large(struct large value, long long delta)
  __attribute__((noinline));

static struct pair alter_pair(struct pair value, int delta)
{
  struct pair result = { value.right + delta, value.left - delta };
  return result;
}

static struct mixed alter_mixed(struct mixed value)
{
  value.scale *= 2.0;
  value.bias -= 9;
  return value;
}

static struct large alter_large(struct large value, long long delta)
{
  struct large result;
  int index;
  result.words[0] = value.words[4] + delta;
  for (index = 1; index < 5; ++index)
    result.words[index] = value.words[index - 1] - delta;
  result.fraction = value.fraction + 0.25;
  return result;
}

int main(void)
{
  struct pair pair_value = { 10, 20 };
  struct mixed mixed_value = { 1.5, 1000000 };
  struct large large_value = { { 1, 2, 3, 4, 5 }, 0.5 };
  long long large_sum = 0;
  int index;

  pair_value = alter_pair(pair_value, 3);
  mixed_value = alter_mixed(mixed_value);
  large_value = alter_large(large_value, 10);
  for (index = 0; index < 5; ++index) large_sum += large_value.words[index];

  printf("pair %d %d mixed %.1f %lld large %lld %.2f\n",
         pair_value.left, pair_value.right, mixed_value.scale, mixed_value.bias,
         large_sum, large_value.fraction);
  return pair_value.left == 23 && pair_value.right == 7
      && mixed_value.scale == 3.0 && mixed_value.bias == 999991
      && large_value.words[0] == 15 && large_value.words[1] == -9
      && large_value.words[2] == -8 && large_value.words[3] == -7
      && large_value.words[4] == -6 && large_sum == -15
      && large_value.fraction == 0.75 ? 0 : 1;
}
