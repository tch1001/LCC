/* Dense switches on 64-bit values. The range check before the jump covers all
   64 bits, so the upper half of the index is zero where the jump is taken. */
static int name(long long x)
{
  switch (x) {
  case 10: return 34;
  case 11: return 56;
  case 12: return 78;
  case 13: return 12;
  case 14: return 45;
  case 15: return 67;
  case 16: return 11;
  case 17: return 22;
  default: return -1;
  }
}

static int kind(unsigned long x)
{
  switch (x) {
  case 0: return 3;
  case 1: return 5;
  case 2: return 7;
  case 3: return 11;
  case 4: return 13;
  case 5: return 17;
  case 6: return 19;
  default: return 1;
  }
}

int main(void)
{
  long long i;
  unsigned long j;
  int sum = 0;
  for (i = 8; i < 20; i++) sum = 3 * sum % 1009 + name(i);
  sum += name(0x50000000aLL) + name(-0x500000006LL);
  for (j = 0; j < 9; j++) sum = 5 * sum % 1009 + kind(j) + kind(j << 32) + kind(~j);
  return sum & 0xff;
}
