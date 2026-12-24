/* Declarations as in the system headers. */
int printf(const char *, ...);
extern int errno_;
typedef __builtin_va_list va;
int v(const char *, va);
static int abs1(int x) { return x < 0 ? -x : x; }
int main(void) { return abs1(-4); }
