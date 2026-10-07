/* Sign extension, zero extension, and scalar floating return values. */
#include <stdio.h>

static signed char return_schar(int value) __attribute__((noinline));
static unsigned short return_ushort(unsigned value) __attribute__((noinline));
static int return_int(int value) __attribute__((noinline));
static long long return_longlong(long long value) __attribute__((noinline));
static float return_float(float value) __attribute__((noinline));
static double return_double(double value) __attribute__((noinline));

static signed char return_schar(int value) { return (signed char) value; }
static unsigned short return_ushort(unsigned value) { return (unsigned short) value; }
static int return_int(int value) { return value; }
static long long return_longlong(long long value) { return value; }
static float return_float(float value) { return value; }
static double return_double(double value) { return value; }

int main(void)
{
  volatile int signed_source = -101;
  volatile unsigned unsigned_source = 60000U;
  volatile long long wide_source = -5000000000LL;
  signed char small_signed = return_schar(signed_source);
  unsigned short small_unsigned = return_ushort(unsigned_source);
  int ordinary = return_int(signed_source * 17);
  long long wide = return_longlong(wide_source);
  float single = return_float(13.5f);
  double precision = return_double(-29.25);

  printf("returns %d %u %d %lld %.1f %.2f\n",
         (int) small_signed, (unsigned) small_unsigned, ordinary, wide,
         (double) single, precision);
  return small_signed == -101 && small_unsigned == 60000U
      && ordinary == -1717 && wide == -5000000000LL
      && single == 13.5f && precision == -29.25 ? 0 : 1;
}
