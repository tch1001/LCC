/* Argument prescan, token pasting, stringification, X macros, and variadics. */
#include <stdio.h>

#define CAT_RAW(left, right) left ## right
#define CAT(left, right) CAT_RAW(left, right)
#define STRING_RAW(value) #value
#define STRING(value) STRING_RAW(value)

#define VALUE_INDEX 3
#define VALUE_NAME(index) CAT(value_, index)
#define ALIAS STEP
#define STEP 11

static int value_3 = 17;

#define ITEMS(APPLY) \
  APPLY(alpha, 2)    \
  APPLY(beta, 3)     \
  APPLY(gamma, 5)    \
  APPLY(delta, 7)

#define DECLARE_ENUM(name, value) CAT(item_, name),
enum item { ITEMS(DECLARE_ENUM) item_count };

#define DECLARE_VALUE(name, value) value,
static const int item_values[] = { ITEMS(DECLARE_VALUE) };

#define DECLARE_NAME(name, value) STRING(name),
static const char *item_names[] = { ITEMS(DECLARE_NAME) };

static int sum3(int first, int second, int third)
{
  return first + second + third;
}

#define CALL_SUM(first, ...) sum3((first), __VA_ARGS__)
#define APPLY(macro, argument) macro(argument)
#define SQUARE(value) ((value) * (value))

int main(void)
{
  int pasted = VALUE_NAME(VALUE_INDEX);
  int rescanned = ALIAS;
  int variadic = CALL_SUM(10, 20, 30);
  int applied = APPLY(SQUARE, 9);
  int item_sum = 0;
  int index;

  for (index = 0; index < item_count; ++index) item_sum += item_values[index];
  printf("macro %d %d %d %d %s %s %d\n",
         pasted, rescanned, variadic, applied,
         STRING(VALUE_NAME(VALUE_INDEX)), item_names[item_gamma], item_sum);
  return pasted == 17 && rescanned == 11 && variadic == 60 && applied == 81
      && item_count == 4 && item_gamma == 2 && item_sum == 17
      && STRING(VALUE_NAME(VALUE_INDEX))[0] == 'v' ? 0 : 1;
}
