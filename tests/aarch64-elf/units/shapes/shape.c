/* Data with addresses of functions and strings, for another unit. The names
   `count` and `buffer` belong to this unit, as in print.c. */
#include "shape.h"

static double rectangle(const struct shape *s) { return s->a * s->b; }
static double ellipse(const struct shape *s) { return 3.141592653589793 * s->a * s->b; }
static double triangle(const struct shape *s) { return s->a * s->b / 2; }

const struct shape shapes[3] = {
  { "rectangle", 2, 3.5, rectangle },
  { "ellipse", 1.5, 1.25, ellipse },
  { "triangle", 7, 0.75, triangle },
};
const int shape_count = sizeof shapes / sizeof shapes[0];

static int count = 1000;
static double buffer[4];

void scale(struct shape *s, double factor)
{
  buffer[count++ % 4] = factor;
  s->a *= buffer[(count - 1) % 4];
  s->b *= buffer[(count - 1) % 4];
}
