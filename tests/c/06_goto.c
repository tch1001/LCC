int main(void) {
  int i = 0, s = 0;
loop:
  if (i >= 10) goto done;
  s += i * i;
  i++;
  goto loop;
done:
  return s % 100;
}
