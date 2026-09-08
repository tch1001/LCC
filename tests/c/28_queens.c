static int col[12];
static int n;
static int solutions;
static void place(int row) {
  if (row == n) { solutions++; return; }
  for (int c = 0; c < n; c++) {
    int ok = 1;
    for (int r = 0; r < row; r++) {
      int d = col[r] - c;
      if (d == 0 || d == row - r || d == r - row) { ok = 0; break; }
    }
    if (ok) { col[row] = c; place(row + 1); }
  }
}
int main(void) { n = 8; solutions = 0; place(0); return solutions % 100; }
