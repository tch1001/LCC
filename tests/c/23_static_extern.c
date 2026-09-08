static int counter = 0;
static int bump(void) { counter += 3; return counter; }
extern int shared;
int shared = 11;
int main(void) {
  static int local_static = 5;
  int s = 0;
  for (int i = 0; i < 4; i++) { s += bump(); local_static += i; }
  return (s + local_static + shared) % 100;
}
