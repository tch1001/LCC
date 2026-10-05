/* Wrap-around of unsigned arithmetic at every width, and the promotion
   rules that decide the width.  Everything is unsigned so the behaviour
   is defined; the signed cases go through explicit casts.
   Exercises: integer promotion, truncation on assignment, char/short
   arithmetic, mixed signed/unsigned comparison, modular hashes. */
#include <stdio.h>

static unsigned char  uc;
static signed char    sc;
static unsigned short us;
static short          ss;
static unsigned int   ui;
static int            si;

static unsigned hash = 2166136261u;
static void h(unsigned long long x) { hash = (unsigned) ((hash ^ (unsigned) x) * 16777619u); }

int main(void)
{
  int i;

  uc = 250;
  for (i = 0; i < 10; i++) { uc = (unsigned char) (uc + 1); h(uc); printf("uc %u\n", uc); }
  sc = 125;
  for (i = 0; i < 6; i++) { sc = (signed char) (sc + 1); h((unsigned long long)(long long) sc); printf("sc %d\n", sc); }
  us = 65530;
  for (i = 0; i < 8; i++) { us = (unsigned short) (us + 1); h(us); printf("us %u\n", us); }
  ss = 32765;
  for (i = 0; i < 5; i++) { ss = (short) (ss + 1); h((unsigned long long)(long long) ss); printf("ss %d\n", ss); }
  ui = 4294967290u;
  for (i = 0; i < 8; i++) { ui = ui + 1u; h(ui); printf("ui %u\n", ui); }
  si = 2147483645;
  for (i = 0; i < 5; i++) { si = (int) ((unsigned) si + 1u); h((unsigned) si); printf("si %d\n", si); }

  /* promotion: unsigned char * unsigned char is int arithmetic */
  uc = 200;
  printf("uc*uc = %d  (unsigned char)(uc*uc) = %u\n", uc * uc, (unsigned char) (uc * uc));
  us = 60000;
  printf("us*us = %d  (unsigned short)(us*us) = %u  as unsigned = %u\n",
         (int) (us * us), (unsigned short) (us * us), (unsigned) us * us);

  /* mixed signed/unsigned comparison */
  si = -1;
  ui = 1u;
  printf("(-1 < 1u) = %d   ((long)-1 < 1u) = %d\n", si < (int) ui ? 1 : 0, ((long) si < (long) ui));
  printf("(unsigned)-1 = %u   (int)4294967295u = %d\n", (unsigned) -1, (int) 4294967295u);

  /* multiply/add chains that wrap */
  {
    unsigned x = 1u;
    unsigned long long y = 1ULL;
    for (i = 0; i < 40; i++) { x = x * 2654435761u + 12345u; y = y * 6364136223846793005ULL + 1442695040888963407ULL; }
    printf("x=%u y=%llu\n", x, y);
    h(x); h(y);
  }

  /* division/modulo signs */
  printf("7/-2=%d 7%%-2=%d -7/2=%d -7%%2=%d\n", 7 / -2, 7 % -2, -7 / 2, -7 % 2);
  printf("7u/2=%u 4294967295u/7=%u 4294967295u%%7=%u\n", 7u / 2u, 4294967295u / 7u, 4294967295u % 7u);

  printf("hash=%u\n", hash);
  return (int) (hash % 128);
}
