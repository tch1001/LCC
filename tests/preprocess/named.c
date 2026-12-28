/* GNU C: variable arguments of a macro with a name. */
#define T(ret, args...) p (args); if (p (args) != ret) a ();
#define Q(rest...) #rest
#define J(x, rest...) x ## rest
#define K(x, rest...) (x, rest, x)
int main(void)
{
  T (5, "%s", "hello")
  T (1, "a")
  const char *s = Q(x,  y, z);
  int J(a, b) = 1;
  K (1, 2, (3, 4));
  return 0;
}
