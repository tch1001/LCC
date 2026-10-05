/* Goto-based state machines: a JSON-ish tokenizer and a run-length
   decoder, both written with explicit labels and gotos, plus a
   computed dispatch through a table of state numbers.
   Exercises: goto into/out of loops, labels at the end of blocks,
   backward and forward jumps, LCC/Cparser/Unblock. */
#include <stdio.h>

static const char *src =
  "{\"a\": 12, \"b\": [1, 22, 333], \"c\": \"str\\\"esc\", \"d\": -4.5e2 }";

enum tok { T_EOF, T_LBRACE, T_RBRACE, T_LBRACK, T_RBRACK, T_COLON,
           T_COMMA, T_STRING, T_NUMBER, T_ERROR };

static const char *tokname[] = {
  "EOF", "{", "}", "[", "]", ":", ",", "STRING", "NUMBER", "ERROR"
};

static char text[64];
static int textlen;

static int next_token(const char **pp)
{
  const char *p = *pp;
  int c;

  textlen = 0;

start:
  c = (unsigned char) *p;
  if (c == 0) { *pp = p; return T_EOF; }
  if (c == ' ' || c == '\t' || c == '\n') { p++; goto start; }
  switch (c) {
    case '{': p++; *pp = p; return T_LBRACE;
    case '}': p++; *pp = p; return T_RBRACE;
    case '[': p++; *pp = p; return T_LBRACK;
    case ']': p++; *pp = p; return T_RBRACK;
    case ':': p++; *pp = p; return T_COLON;
    case ',': p++; *pp = p; return T_COMMA;
    case '"': p++; goto in_string;
    default:  goto maybe_number;
  }

in_string:
  c = (unsigned char) *p;
  if (c == 0) { *pp = p; return T_ERROR; }
  if (c == '\\') { p++; c = (unsigned char) *p; if (c == 0) { *pp = p; return T_ERROR; } }
  else if (c == '"') { p++; *pp = p; text[textlen] = 0; return T_STRING; }
  if (textlen < 63) text[textlen++] = (char) c;
  p++;
  goto in_string;

maybe_number:
  if (c != '-' && c != '+' && (c < '0' || c > '9')) { p++; *pp = p; return T_ERROR; }
  text[textlen++] = (char) c;
  p++;
in_number:
  c = (unsigned char) *p;
  if ((c >= '0' && c <= '9') || c == '.' || c == 'e' || c == 'E'
      || c == '+' || c == '-') {
    if (textlen < 63) text[textlen++] = (char) c;
    p++;
    goto in_number;
  }
  text[textlen] = 0;
  *pp = p;
  return T_NUMBER;
}

/* run-length decoder: pairs of (count, char) */
static char rle_out[256];

static int rle_decode(const char *in)
{
  int n = 0, count = 0;
  const char *p = in;
  goto read_count;

read_count:
  if (*p == 0) goto done;
  if (*p < '0' || *p > '9') { count = 1; goto read_char; }
  count = 0;
  while (*p >= '0' && *p <= '9') { count = count * 10 + (*p - '0'); p++; }
  goto read_char;

read_char:
  if (*p == 0) goto done;
  {
    int i;
    for (i = 0; i < count && n < 255; i++) rle_out[n++] = *p;
  }
  p++;
  goto read_count;

done:
  rle_out[n] = 0;
  return n;
}

/* a table-driven machine: even states double, odd states add */
static long table_machine(long x, int steps)
{
  int state = 0;
  long acc = x;
  int i = 0;

loop:
  if (i >= steps) goto out;
  switch (state) {
    case 0: acc = acc * 2 + 1; state = 1; break;
    case 1: acc = acc + 7;     state = 2; break;
    case 2: acc = acc ^ 0x5a;  state = 3; break;
    case 3: acc = acc - 3;     state = 0; break;
  }
  i++;
  goto loop;
out:
  return acc;
}

int main(void)
{
  const char *p = src;
  int t;
  int count = 0;
  long acc = 0;

  do {
    t = next_token(&p);
    count++;
    if (t == T_STRING || t == T_NUMBER)
      printf("%-8s %s\n", tokname[t], text);
    else
      printf("%-8s\n", tokname[t]);
    acc = acc * 5 + t;
  } while (t != T_EOF && t != T_ERROR && count < 60);

  printf("tokens: %d acc: %ld\n", count, acc);

  printf("rle: %d \"%s\"\n", rle_decode("3a12b0c5d"), rle_out);
  printf("rle: %d \"%s\"\n", rle_decode("x2y"), rle_out);

  printf("machine: %ld %ld %ld\n",
         table_machine(1, 10), table_machine(-5, 17), table_machine(1000, 40));
  return (int) (acc % 128);
}
