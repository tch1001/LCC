/* A filter: getchar, a jump table, putchar. */
#include <stdio.h>

int main(void)
{
  int c, letters = 0, lines = 0;
  while ((c = getchar()) != EOF) {
    switch (c) {
    case 'a': case 'b': case 'c': case 'd': case 'e': case 'f': case 'g': case 'h': case 'i': case 'j': case 'k': case 'l':
    case 'm': letters++; putchar(c + 13); break;
    case 'n': case 'o': case 'p': case 'q': case 'r': case 's': case 't': case 'u': case 'v': case 'w': case 'x': case 'y':
    case 'z': letters++; putchar(c - 13); break;
    case '\n': lines++; putchar(c); break;
    case 0: putchar('0'); break;
    case 255: putchar('?'); break;
    default: putchar(c);
    }
  }
  printf("%d letters, %d lines\n", letters, lines);
  return letters & 127;
}
