/* Storage classes and qualifiers: file-scope and block-scope statics,
   extern declarations, const arrays in rodata, volatile objects, tentative
   definitions, register, and the initialisation order of statics.
   Exercises: LCC/Cfrontend/Atoms (atom_is_static, sections), C2C's
   handling of tentative definitions and of `static` inside functions. */
#include <stdio.h>

static int file_static = 7;
int file_global = 11;
int tentative;                       /* tentative definition */
extern int file_global;              /* redundant extern declaration */
static const char version[] = "corpus-2 v1.0";
static const int primes[] = { 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
static const double weights[] = { 0.5, 0.25, 0.125, 0.0625 };
static const char *const names[] = { "zero", "one", "two", "three" };
static char scratch[32];
static volatile int ticks;

static int counter(void)
{
  static int n = 0;
  static int history[8];
  static int pos;
  n++;
  history[pos % 8] = n * n;
  pos++;
  return history[(pos - 1) % 8];
}

static long accumulate(void)
{
  static long total;             /* zero initialised */
  static const long step = 3;
  total += step;
  return total;
}

static int next_id(void)
{
  static int id = 1000;
  return id++;
}

static void bump(void) { ticks++; }

static int sum_primes(void)
{
  register int i;
  register int s = 0;
  for (i = 0; i < (int) (sizeof primes / sizeof primes[0]); i++) s += primes[i];
  return s;
}

int main(void)
{
  int i;
  double w = 0.0;

  printf("version = %s (len %d)\n", version, (int) sizeof version - 1);
  printf("file_static=%d file_global=%d tentative=%d\n",
         file_static, file_global, tentative);

  for (i = 0; i < 10; i++) printf("counter %d\n", counter());
  for (i = 0; i < 5; i++) printf("accumulate %ld\n", accumulate());
  for (i = 0; i < 4; i++) printf("id %d\n", next_id());

  for (i = 0; i < 4; i++) w += weights[i] * (i + 1);
  printf("weights sum = %.6f\n", w);
  for (i = 0; i < 4; i++) printf("name[%d] = %s\n", i, names[i]);
  printf("sum of primes = %d\n", sum_primes());

  for (i = 0; i < 100; i++) bump();
  printf("ticks = %d\n", ticks);

  {
    const int fixed = 42;
    const int *p = &fixed;
    printf("fixed = %d via pointer %d\n", fixed, *p);
  }
  {
    static int inner = 5;
    inner *= 2;
    printf("inner = %d\n", inner);
  }

  for (i = 0; i < 26; i++) scratch[i] = (char) ('a' + i);
  scratch[26] = 0;
  printf("scratch = %s\n", scratch);

  tentative = 5;
  file_global += tentative;
  printf("final %d %d %d\n", file_static, file_global, tentative);
  return (sum_primes() + file_global) % 128;
}
