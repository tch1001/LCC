// FLAGS: -fstruct-passing
/* Indirect calls that both accept and return an aggregate by value. */
#include <stdio.h>

struct vector {
  int x;
  int y;
  int z;
};

typedef struct vector (*vector_operation)(struct vector, struct vector);

static struct vector add_vector(struct vector left, struct vector right)
  __attribute__((noinline));
static struct vector cross_vector(struct vector left, struct vector right)
  __attribute__((noinline));

static struct vector add_vector(struct vector left, struct vector right)
{
  struct vector result = {
    left.x + right.x, left.y + right.y, left.z + right.z
  };
  return result;
}

static struct vector cross_vector(struct vector left, struct vector right)
{
  struct vector result = {
    left.y * right.z - left.z * right.y,
    left.z * right.x - left.x * right.z,
    left.x * right.y - left.y * right.x
  };
  return result;
}

static struct vector apply(vector_operation operation,
                           struct vector left, struct vector right)
  __attribute__((noinline));

static struct vector apply(vector_operation operation,
                           struct vector left, struct vector right)
{
  return operation(left, right);
}

int main(void)
{
  static vector_operation operations[2] = { add_vector, cross_vector };
  struct vector left = { 2, 3, 4 };
  struct vector right = { 5, 7, 11 };
  struct vector sum = apply(operations[0], left, right);
  struct vector cross = apply(operations[1], left, right);

  printf("sum %d %d %d cross %d %d %d\n",
         sum.x, sum.y, sum.z, cross.x, cross.y, cross.z);
  return sum.x == 7 && sum.y == 10 && sum.z == 15
      && cross.x == 5 && cross.y == -2 && cross.z == -1 ? 0 : 1;
}
