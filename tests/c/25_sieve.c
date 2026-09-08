#define N 200
static char sieve[N];
int main(void) {
  int count = 0;
  for (int i = 0; i < N; i++) sieve[i] = 1;
  sieve[0] = sieve[1] = 0;
  for (int i = 2; i * i < N; i++)
    if (sieve[i])
      for (int j = i*i; j < N; j += i) sieve[j] = 0;
  for (int i = 0; i < N; i++) if (sieve[i]) count++;
  return count;
}
