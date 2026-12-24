/* Dense switches on a parameter, on the result of a call and on a value
   which is kept across a call. All calls are in this file and provide zero
   upper halves of the registers. */
int state;

int next(int step) {
  state = (state * 5 + step) & 1023;
  return state & 15;
}

int cost(int kind) {
  switch (kind) {
  case 0: return 7;
  case 1: return 3;
  case 2: return 9;
  case 3: return 1;
  case 4: return 12;
  case 5: return 5;
  case 6: return 31;
  case 7: return 2;
  case 8: return 17;
  case 9: return 8;
  default: return 40;
  }
}

int walk(int n) {
  int total = 0;
  while (n > 0) {
    n--;
    switch (next(n)) {
    case 0: total += 1; break;
    case 1: total += cost(n); break;
    case 2: total ^= 5; break;
    case 3: total += 11; break;
    case 4: total -= 3; break;
    case 5: total += n; break;
    case 6: total ^= n; break;
    case 7: total += 2; break;
    case 8: total -= cost(total & 7); break;
    default: total += 6; break;
    }
  }
  return total;
}

int kept(int kind, int n) {
  int before = walk(n);
  switch (kind) {
  case 0: return before;
  case 1: return before + 1;
  case 2: return before - 1;
  case 3: return before * 2;
  case 4: return before ^ 21;
  case 5: return before + n;
  case 6: return before - n;
  case 7: return n;
  default: return 0;
  }
}

int main(void) {
  int sum = 0;
  for (int i = 0; i < 9; i++) sum += kept(i, 6 + i);
  return sum & 127;
}
