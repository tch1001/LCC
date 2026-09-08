static int m[5][5];
int main(void) {
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++)
      m[i][j] = i * 5 + j;
  int tr = 0;
  for (int i = 0; i < 5; i++) tr += m[i][i];
  int (*row)[5] = m;
  int s = 0;
  for (int j = 0; j < 5; j++) s += row[2][j];
  return (tr + s) % 100;
}
