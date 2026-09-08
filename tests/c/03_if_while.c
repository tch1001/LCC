int main(void) {
  int i = 0, s = 0;
  while (i < 20) {
    if (i % 3 == 0) s += i;
    else if (i % 5 == 0) s -= 1;
    else s += 2;
    i++;
  }
  return s & 0x7f;
}
