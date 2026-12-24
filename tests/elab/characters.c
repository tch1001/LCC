/* Character constants with prefixes, whose types differ, and constants of
   several characters. */
int wide = L'\x1F34C', big = L'\xFFFFFFFF';
unsigned short half = u'\xFEDC';
unsigned full = U'\xFFFFFFFE';
int many = 'ab', four = '\x81\x02\x03\x04';
char text[] = {L'x', u'y', U'z', 0};
int *none = L'\0';

int main(void)
{
  int a[sizeof(u'a')], r = 0;
  a[1] = 3;
  r += sizeof a + sizeof(L'a') * 3 + sizeof('ab') + sizeof(U'a');
  r += (-1 < L'a') + 2 * (-1 < u'a') + 4 * (-1 < U'a') + 8 * (big == -1);
  r += (u'\xFFFF' + 1 == 0x10000) * 16 + (U'\xFFFFFFFF' + 1 == 0) * 32;
  switch (many) { case 'ab': r += 64; break; case 'ba': r += 1; }
  r += (wide == 0x1F34C) + (half == 0xFEDC) * 2 + (full == -2u) * 4 + (four == (int) 0x81020304) * 8;
  r += text[2] - 'z' + (none == L'\0') + (1 ? u'\0' : none ? 7 : 5) + a[1];
  return r + _Generic(u'a', unsigned short: 1, default: 100) + _Generic(U'a', unsigned: 2, default: 100);
}
