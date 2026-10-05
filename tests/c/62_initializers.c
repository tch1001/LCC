// FLAGS: -fstruct-passing
/* Designated initializers, compound literals, nested aggregate
   initialisation, enums with explicit values, and typedef chains.
   Exercises: LCC/Cparser/Elab's initializer elaboration, C2C's
   Init_array/Init_struct/Init_union construction, and Cutil. */
#include <stdio.h>

typedef int   integer;
typedef integer myint;
typedef myint  *myintp;
typedef myintp  myintpp_elem[4];
typedef struct point Point;
typedef Point PointAlias;

struct point { int x, y; };

struct rect { struct point tl, br; const char *name; };

struct config {
  int width;
  int height;
  const char *title;
  double scale;
  int palette[8];
  struct point origin;
  union { int i; double d; const char *s; } extra;
};

enum bits { B0 = 1, B1 = 2, B2 = 4, B3 = 8, ALL = B0 | B1 | B2 | B3, NEG = -3 };

static struct config cfg = {
  .height = 480,
  .width  = 640,
  .title  = "window",
  .palette = { [0] = 1, [3] = 8, [7] = 128, [1] = 2 },
  .origin = { .y = 9, .x = 4 },
  .scale  = 1.5,
  .extra  = { .d = 2.25 }
};

static struct rect rects[] = {
  { { 0, 0 }, { 10, 10 }, "unit" },
  { .tl = { .x = -5 }, .br = { 5, 5 }, .name = "centred" },
  [3] = { { 1, 2 }, { 3, 4 }, "fourth" }
};
#define NRECT ((int) (sizeof rects / sizeof rects[0]))

static int sparse_array[16] = { [15] = 15, [0] = 0, [7] = 7, 8, 9 };
static const char msg[] = { 'h', 'i', '!', 0 };
static const char msg2[8] = "hi!";
static int nested[3][4] = { { 1, 2 }, { [2] = 30 }, { 100, 200, 300, 400 } };

static int area(struct point tl, struct point br)
{
  return (br.x - tl.x) * (br.y - tl.y);
}

static int sum_arr(const int *a, int n) { int s = 0, i; for (i = 0; i < n; i++) s += a[i]; return s; }

int main(void)
{
  int i, j;
  myint a = 3;
  myintp p = &a;
  myintpp_elem arr = { &a, p, 0, &a };
  PointAlias pa = { 7, 8 };

  printf("cfg %d x %d \"%s\" scale %.2f origin (%d,%d) extra %.3f\n",
         cfg.width, cfg.height, cfg.title, cfg.scale,
         cfg.origin.x, cfg.origin.y, cfg.extra.d);
  printf("palette:");
  for (i = 0; i < 8; i++) printf(" %d", cfg.palette[i]);
  printf("\n");

  for (i = 0; i < NRECT; i++)
    printf("rect %d (%d,%d)-(%d,%d) %s area %d\n", i,
           rects[i].tl.x, rects[i].tl.y, rects[i].br.x, rects[i].br.y,
           rects[i].name ? rects[i].name : "(none)",
           area(rects[i].tl, rects[i].br));

  printf("sparse:");
  for (i = 0; i < 16; i++) printf(" %d", sparse_array[i]);
  printf("\n sum %d\n", sum_arr(sparse_array, 16));

  printf("msg=%s msg2=%s sizes %d %d\n", msg, msg2, (int) sizeof msg, (int) sizeof msg2);

  for (i = 0; i < 3; i++) {
    for (j = 0; j < 4; j++) printf("%4d", nested[i][j]);
    printf("\n");
  }

  printf("typedef chain: a=%d *p=%d arr[0]=%d arr[2]=%p pa=(%d,%d)\n",
         a, *p, *arr[0], (void *) arr[2], pa.x, pa.y);

  printf("enum: B0=%d B3=%d ALL=%d NEG=%d size=%d\n",
         B0, B3, ALL, NEG, (int) sizeof(enum bits));

  /* compound literals */
  printf("compound area = %d\n",
         area((struct point) { 1, 1 }, (struct point) { 4, 6 }));
  {
    struct point *cp = &(struct point) { .y = 21, .x = 20 };
    int *ca = (int[]) { 5, 4, 3, 2, 1 };
    struct config *cc = &(struct config) { .width = 1, .title = "lit", .palette = { [2] = 22 } };
    printf("cp (%d,%d) ca sum %d cc %d %s %d\n",
           cp->x, cp->y, sum_arr(ca, 5), cc->width, cc->title, cc->palette[2]);
  }

  return (cfg.width + sum_arr(sparse_array, 16)) % 128;
}
