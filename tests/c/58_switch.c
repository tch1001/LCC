// FLAGS: -funstructured-switch
/* switch statements of every shape: dense (jump table), sparse (binary
   search / compare chain), string-like character dispatch, fall-through,
   nested switches, switch on enum and on long long, Duff's device.
   Exercises: LCC/Cparser/SwitchNorm and backend/Switch.v's tree building. */
#include <stdio.h>

enum color { RED, GREEN, BLUE, MAGENTA = 10, CYAN, YELLOW = 100 };

static int dense(int x)
{
  switch (x) {
    case 0:  return 100;
    case 1:  return 101;
    case 2:  return 102;
    case 3:  return 103;
    case 4:  return 104;
    case 5:  return 105;
    case 6:  return 106;
    case 7:  return 107;
    case 8:  return 108;
    case 9:  return 109;
    case 10: return 110;
    case 11: return 111;
    case 12: return 112;
    case 13: return 113;
    case 14: return 114;
    case 15: return 115;
    default: return -1;
  }
}

static int sparse(long x)
{
  switch (x) {
    case -1000000: return 1;
    case -7:       return 2;
    case 0:        return 3;
    case 13:       return 4;
    case 1024:     return 5;
    case 65536:    return 6;
    case 1000000:  return 7;
    case 2000000003L: return 8;
    default:       return 0;
  }
}

static int fallthrough(int x)
{
  int r = 0;
  switch (x) {
    case 0: r += 1;
    case 1: r += 2;
    case 2: r += 4; break;
    case 3: r += 8;
    case 4: r += 16; break;
    default: r += 32;
  }
  return r;
}

static const char *classify(int c)
{
  switch (c) {
    case ' ': case '\t': case '\n': case '\r': return "space";
    case '0': case '1': case '2': case '3': case '4':
    case '5': case '6': case '7': case '8': case '9': return "digit";
    case '+': case '-': case '*': case '/': case '%': return "operator";
    case 'a': case 'e': case 'i': case 'o': case 'u': return "vowel";
    default:
      if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) return "letter";
      return "other";
  }
}

static int nested(int a, int b)
{
  int r = 0;
  switch (a) {
    case 1:
      switch (b) {
        case 1: r = 11; break;
        case 2: r = 12; break;
        default: r = 19;
      }
      break;
    case 2:
      switch (b) {
        case 1: r = 21; break;
        default:
          switch (b % 3) {
            case 0: r = 230; break;
            case 1: r = 231; break;
            default: r = 232;
          }
      }
      break;
    default:
      r = 99;
  }
  return r;
}

static int on_enum(enum color c)
{
  switch (c) {
    case RED:     return 1;
    case GREEN:   return 2;
    case BLUE:    return 3;
    case MAGENTA: return 4;
    case CYAN:    return 5;
    case YELLOW:  return 6;
  }
  return 0;
}

static long long on_ll(long long x)
{
  switch (x) {
    case 0LL: return 0;
    case 4294967296LL: return 1;
    case -4294967296LL: return 2;
    case 9223372036854775807LL: return 3;
    default: return -1;
  }
}

static void duff(char *to, const char *from, int count)
{
  int n = (count + 7) / 8;
  switch (count % 8) {
    case 0: do { *to++ = *from++;
    case 7:      *to++ = *from++;
    case 6:      *to++ = *from++;
    case 5:      *to++ = *from++;
    case 4:      *to++ = *from++;
    case 3:      *to++ = *from++;
    case 2:      *to++ = *from++;
    case 1:      *to++ = *from++;
            } while (--n > 0);
  }
}

static char dst[64];

int main(void)
{
  int i;
  long acc = 0;

  for (i = -2; i <= 17; i++) { acc += dense(i); printf("dense(%d)=%d\n", i, dense(i)); }
  {
    long xs[] = { -1000001L, -1000000L, -7L, 0L, 13L, 1023L, 1024L, 65536L,
                  1000000L, 2000000003L, 2000000004L };
    for (i = 0; i < 11; i++) { acc += sparse(xs[i]); printf("sparse(%ld)=%d\n", xs[i], sparse(xs[i])); }
  }
  for (i = -1; i <= 5; i++) { acc += fallthrough(i); printf("ft(%d)=%d\n", i, fallthrough(i)); }
  {
    const char *s = " \t5+aQz";
    for (i = 0; s[i]; i++) printf("classify('%c') = %s\n", s[i], classify(s[i]));
  }
  for (i = 1; i <= 3; i++) { int j; for (j = 0; j <= 4; j++) { acc += nested(i, j); printf("nested(%d,%d)=%d\n", i, j, nested(i, j)); } }
  {
    enum color cs[] = { RED, GREEN, BLUE, MAGENTA, CYAN, YELLOW };
    for (i = 0; i < 6; i++) { acc += on_enum(cs[i]); printf("enum %d -> %d\n", (int) cs[i], on_enum(cs[i])); }
  }
  {
    long long ls[] = { 0LL, 1LL, 4294967296LL, -4294967296LL, 9223372036854775807LL };
    for (i = 0; i < 5; i++) printf("ll %lld -> %lld\n", ls[i], on_ll(ls[i]));
  }
  for (i = 1; i <= 20; i++) {
    duff(dst, "abcdefghijklmnopqrstuvwxyz", i);
    dst[i] = 0;
    printf("duff %2d = %s\n", i, dst);
  }
  printf("acc = %ld\n", acc);
  return (int) (acc % 128);
}
