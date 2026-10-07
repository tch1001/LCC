// FLAGS: -std=c11 -DWAVE_LEVEL=4 -DWAVE_NAME=sol
/* Command-line definitions, integer #if expressions, and excluded branches. */
#include <stdio.h>

#ifndef WAVE_LEVEL
#error WAVE_LEVEL must be supplied by the test flags
#endif

#ifndef WAVE_NAME
#error WAVE_NAME must be supplied by the test flags
#endif

#define STRING_RAW(value) #value
#define STRING(value) STRING_RAW(value)

#if defined(WAVE_LEVEL) && WAVE_LEVEL >= 4 && !defined(WAVE_DISABLED)
#define FEATURE_SCORE 40
#elif WAVE_LEVEL == 3
#define FEATURE_SCORE 30
#else
#define FEATURE_SCORE 0
#endif

#if ((7 * 9 + 1) == 64) && ((0x35U & 0x0fU) == 5U)
#define EXPRESSION_SCORE 23
#else
#error preprocessor integer expression evaluated incorrectly
#endif

#define CONTINUED_SCORE (1 + \
                         2 + \
                         3 + \
                         4)

#define LOCAL_SWITCH 1
#undef LOCAL_SWITCH
#ifdef LOCAL_SWITCH
#error undefined macro remained defined
#else
#define UNDEF_SCORE 9
#endif

#if 0
#error excluded branch was processed
static int invalid declaration = ;
#endif

_Static_assert(FEATURE_SCORE == 40, "command-line macro mismatch");
_Static_assert(EXPRESSION_SCORE == 23, "#if arithmetic mismatch");

int main(void)
{
  int total = FEATURE_SCORE + EXPRESSION_SCORE + CONTINUED_SCORE + UNDEF_SCORE;
  printf("preprocessor %s %d %d %d %d total %d\n",
         STRING(WAVE_NAME), WAVE_LEVEL, FEATURE_SCORE,
         EXPRESSION_SCORE, UNDEF_SCORE, total);
  return total == 82 && STRING(WAVE_NAME)[0] == 's'
      && STRING(WAVE_NAME)[1] == 'o' && STRING(WAVE_NAME)[2] == 'l'
      && STRING(WAVE_NAME)[3] == '\0' ? 0 : 1;
}
