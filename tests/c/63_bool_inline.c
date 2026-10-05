/* _Bool, inline functions, volatile accesses, and sizeof/alignment of
   composite types.  Exercises: Cop's bool casts, C2C's inline handling
   (iso inline definitions), volatile loads/stores that must not be
   coalesced, and Cutil's sizeof/alignof. */
#include <stdio.h>

typedef _Bool boolean;

struct s1 { char a; };
struct s2 { char a; int b; };
struct s3 { int a; char b; };
struct s4 { double a; char b; };
struct s5 { char a; short b; char c; long long d; };
struct s6 { struct s2 inner; char t[3]; };
struct s7 { unsigned a : 3; unsigned b : 5; unsigned c : 25; };
struct s8 { char a[7]; };
union  u1 { char a; int b; double c; };
union  u2 { struct s5 s; char pad[3]; };

static inline int imax(int a, int b) { return a > b ? a : b; }
static inline int isum3(int a, int b, int c) { return a + b + c; }
inline int iabs(int x) { return x < 0 ? -x : x; }
extern int iabs(int x);   /* makes the inline definition the external one (C99 6.7.4) */
static inline double dscale(double x, double k) { return x * k + 0.5; }

static volatile int vcounter;
static volatile unsigned char vbytes[8];
static volatile double vd;

static boolean truthy(int x) { return (boolean) x; }
static int from_bool(boolean b) { return b; }

int main(void)
{
  int i;
  boolean t = 1, f = 0;
  boolean arr[8];
  int acc = 0;

  printf("sizeof: char=%d short=%d int=%d long=%d ll=%d float=%d double=%d ptr=%d bool=%d\n",
         (int) sizeof(char), (int) sizeof(short), (int) sizeof(int),
         (int) sizeof(long), (int) sizeof(long long), (int) sizeof(float),
         (int) sizeof(double), (int) sizeof(void *), (int) sizeof(_Bool));
  printf("structs: s1=%d s2=%d s3=%d s4=%d s5=%d s6=%d s7=%d s8=%d u1=%d u2=%d\n",
         (int) sizeof(struct s1), (int) sizeof(struct s2), (int) sizeof(struct s3),
         (int) sizeof(struct s4), (int) sizeof(struct s5), (int) sizeof(struct s6),
         (int) sizeof(struct s7), (int) sizeof(struct s8),
         (int) sizeof(union u1), (int) sizeof(union u2));
  printf("alignof: s2=%d s4=%d s5=%d u1=%d\n",
         (int) __alignof__(struct s2), (int) __alignof__(struct s4),
         (int) __alignof__(struct s5), (int) __alignof__(union u1));
  printf("arrays: s8[3]=%d int[10]=%d double[4][5]=%d\n",
         (int) sizeof(struct s8[3]), (int) sizeof(int[10]), (int) sizeof(double[4][5]));

  printf("bool: t=%d f=%d !t=%d t+f=%d\n", (int) t, (int) f, (int) !t, (int) t + (int) f);
  {
    int vals[] = { 0, 1, -1, 2, 256, 1000000, -1000000 };
    for (i = 0; i < 7; i++)
      printf("truthy(%d)=%d from_bool=%d\n", vals[i], (int) truthy(vals[i]), from_bool(truthy(vals[i])));
  }
  {
    double dv[] = { 0.0, -0.0, 0.5, -0.5, 1e-300 };
    for (i = 0; i < 5; i++) printf("bool(%.1e)=%d\n", dv[i], (int) (boolean) dv[i]);
  }
  {
    char *p = 0;
    char c = 'x';
    printf("bool(ptr null)=%d bool(ptr)=%d\n", (int) (boolean) p, (int) (boolean) &c);
  }
  for (i = 0; i < 8; i++) arr[i] = (boolean) (i % 3);
  printf("boolarr:");
  for (i = 0; i < 8; i++) printf(" %d", (int) arr[i]);
  printf(" size %d\n", (int) sizeof arr);

  printf("inline: imax=%d isum3=%d iabs=%d dscale=%.3f\n",
         imax(3, 9), isum3(1, 2, 3), iabs(-77), dscale(2.5, 4.0));
  for (i = 0; i < 20; i++) acc = imax(acc, isum3(i, i * i, iabs(-i)));
  printf("inline acc = %d\n", acc);

  vcounter = 0;
  for (i = 0; i < 50; i++) { vcounter = vcounter + 1; vcounter += 2; }
  printf("vcounter = %d\n", vcounter);
  for (i = 0; i < 8; i++) vbytes[i] = (unsigned char) (i * 17);
  printf("vbytes:");
  for (i = 0; i < 8; i++) printf(" %u", (unsigned) vbytes[i]);
  printf("\n");
  vd = 1.0;
  vd = vd + vd;
  vd = vd * vd;
  printf("vd = %.1f\n", vd);

  return (int) (sizeof(struct s5) + sizeof(struct s6) + acc) % 128;
}
