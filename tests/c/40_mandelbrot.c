/* Mandelbrot set, double arithmetic, one bit per pixel packed into bytes.
   Exercises: doubles in tight loops, bit packing, unsigned char output,
   early loop exit, printf of a PBM-like hex dump. */
#include <stdio.h>

#define W 96
#define H 64
#define MAXITER 50

static unsigned char row[(W + 7) / 8];

int main(void)
{
  int x, y;
  unsigned long hash = 1469598103934665603UL;
  long total_iters = 0;

  printf("P4 %d %d\n", W, H);
  for (y = 0; y < H; y++) {
    int bytes = 0;
    unsigned char bits = 0;
    int nbits = 0;
    double ci = 2.0 * (double) y / (double) H - 1.0;

    for (x = 0; x < W; x++) {
      double cr = 2.0 * (double) x / (double) W - 1.5;
      double zr = 0.0, zi = 0.0;
      int i;
      int inside = 1;
      for (i = 0; i < MAXITER; i++) {
        double zr2 = zr * zr;
        double zi2 = zi * zi;
        if (zr2 + zi2 > 4.0) { inside = 0; break; }
        zi = 2.0 * zr * zi + ci;
        zr = zr2 - zi2 + cr;
      }
      total_iters += i;
      bits = (unsigned char) ((bits << 1) | (unsigned) inside);
      nbits++;
      if (nbits == 8) { row[bytes++] = bits; bits = 0; nbits = 0; }
    }
    if (nbits != 0) {
      bits = (unsigned char) (bits << (8 - nbits));
      row[bytes++] = bits;
    }
    for (x = 0; x < bytes; x++) {
      hash = (hash ^ row[x]) * 1099511628211UL;
      printf("%02x", row[x]);
    }
    printf("\n");
  }
  printf("iters %ld hash %lu\n", total_iters, hash);
  return (int) (total_iters % 128);
}
