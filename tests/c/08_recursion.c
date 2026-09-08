int fib(int n) { return n < 2 ? n : fib(n-1) + fib(n-2); }
int fact(int n) { return n <= 1 ? 1 : n * fact(n-1); }
int main(void) { return (fib(20) + fact(6)) % 100; }
