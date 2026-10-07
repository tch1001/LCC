/* Sequenced expressions plus lvalues whose address must be computed once.
   No result depends on the unspecified ordering of function arguments. */
#include <stdio.h>

static int data[] = { 1, 2, 3, 4, 5, 6 };
static int trace[16];
static int trace_count;
static int index_calls;
static int value_calls;
static int slot_calls;

static int mark(int value)
{
  trace[trace_count++] = value;
  return value;
}

static int index_once(void)
{
  ++index_calls;
  return 2;
}

static int value_once(void)
{
  ++value_calls;
  return 7;
}

static int *slot_once(void)
{
  ++slot_calls;
  return &data[4];
}

int main(void)
{
  int *cursor = data;
  int old;
  int comma_result;
  int logic_result;
  int conditional_result;
  int i;

  *cursor++ += 10;
  ++*cursor;
  old = (*cursor)++;
  data[index_once()] *= value_once();
  *slot_once() += 5;

  comma_result = (mark(1), mark(2), mark(3));
  logic_result = (mark(0) && mark(9)) + (mark(4) || mark(8));
  conditional_result = mark(0) ? mark(6) : mark(7);

  printf("data");
  for (i = 0; i < 6; ++i) printf(" %d", data[i]);
  printf("\ntrace");
  for (i = 0; i < trace_count; ++i) printf(" %d", trace[i]);
  printf("\nresults %d %d %d old %d calls %d %d %d\n",
         comma_result, logic_result, conditional_result, old,
         index_calls, value_calls, slot_calls);

  return data[0] == 11 && data[1] == 4 && data[2] == 21
      && data[4] == 10 && cursor == &data[1]
      && comma_result == 3 && logic_result == 1 && conditional_result == 7
      && old == 3 && index_calls == 1 && value_calls == 1 && slot_calls == 1
      && trace_count == 7 ? 0 : 1;
}
