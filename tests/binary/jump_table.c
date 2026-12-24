/* Two dense switches. The registers with the indices are written by 32-bit
   operations, so their upper halves are zero. */
int seen[12];

int digit(unsigned x) {
  switch (x % 12u) {
  case 0: return 7;
  case 1: return 3;
  case 2: return 9;
  case 3: return 1;
  case 4: return 12;
  case 5: return 5;
  case 6: return 31;
  case 7: return 2;
  case 8: return 17;
  case 9: return 8;
  default: return 40;
  }
}

int apply(int op, int a, int b) {
  switch (op) {
  case 4: return a + b;
  case 5: return a - b;
  case 6: return a * b;
  case 7: return a ^ b;
  case 8: return a & b;
  case 9: return a | b;
  case 10: return a < b;
  case 12: return b;
  default: return a;
  }
}

int main(void) {
  int total = 0;
  for (int i = 0; i < 12; i++) {
    seen[i] = digit((unsigned)i * 5u);
    total = apply(i + 2, total, seen[i] + i);
  }
  return total & 127;
}
