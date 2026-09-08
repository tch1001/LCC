int main(void) {
  unsigned int a = 4000000000u;
  unsigned int b = 7u;
  unsigned int c = a / b;
  unsigned int d = a % b;
  unsigned int e = a >> 3;
  int s = (int)((c + d + e) % 100u);
  unsigned char uc = 250;
  uc += 10;
  signed char sc = -100;
  sc -= 50;
  return (s + (int)uc + (int)(sc & 0x7f)) % 100;
}
