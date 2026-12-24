/* The validator has to refuse the image of this program. Its behaviour is
   defined and the value is 33, but CompCert 3.17 and the translation here
   leave the upper half of `x` in the register with the index, and the jump
   through the table uses all 64 bits. The program stops with a segmentation
   fault. See docs/progress/Round3-machine.md. */
int pick(long x) {
  switch ((int)x) {
  case 0: return 10;
  case 1: return 21;
  case 2: return 33;
  case 3: return 47;
  case 4: return 52;
  case 5: return 63;
  case 6: return 71;
  case 7: return 88;
  case 8: return 90;
  case 9: return 14;
  default: return 1;
  }
}

int main(void) { return pick(0x500000002L); }
