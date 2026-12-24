/* A structure that only occurs in offsetof has no place in the program. */
struct only { char c; long l; struct { int i[3]; } s[2]; };
enum { AT = __builtin_offsetof(struct only, s[1].i[2]) };
static const unsigned long at = __builtin_offsetof(struct only, l);

int main(void)
{
  int k[AT / 4];
  k[0] = at;
  return sizeof k + k[0] + __builtin_offsetof(struct only, s[1]) * 2;
}
