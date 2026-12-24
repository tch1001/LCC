/* Reads its input to the end, writes it with the letters rotated, and counts
   the lines. */
#include <stdio.h>

int main(void)
{
  int c, lines = 0, letters = 0;
  while ((c = getchar()) != EOF) {
    if (c >= 'a' && c <= 'z') { c = 'a' + (c - 'a' + 13) % 26; letters++; }
    else if (c >= 'A' && c <= 'Z') { c = 'A' + (c - 'A' + 13) % 26; letters++; }
    else if (c == '\n') lines++;
    putchar(c);
  }
  printf("%d lines, %d letters, then %d\n", lines, letters, getchar());
  return lines;
}
