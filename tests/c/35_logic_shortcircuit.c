static int calls;
static int side(int v) { calls++; return v; }
int main(void) {
  calls = 0;
  int r = 0;
  if (side(0) && side(1)) r += 1;
  if (side(1) || side(0)) r += 2;
  if (!side(0)) r += 4;
  r += calls * 10;
  return r % 100;
}
