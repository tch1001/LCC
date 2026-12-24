/* The planets of the solar system, with floating point and structures. */
int putchar(int);

struct body { double x[3], v[3], mass; };

#define PI 3.141592653589793
#define SOLAR_MASS (4 * PI * PI)
#define DAYS 365.24

static struct body bodies[5] = {
  { { 0, 0, 0 }, { 0, 0, 0 }, SOLAR_MASS },
  { { 4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01 },
    { 1.66007664274403694e-03 * DAYS, 7.69901118419740425e-03 * DAYS, -6.90460016972063023e-05 * DAYS },
    9.54791938424326609e-04 * SOLAR_MASS },
  { { 8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01 },
    { -2.76742510726241177e-03 * DAYS, 4.99852801234917238e-03 * DAYS, 2.30417297573763929e-05 * DAYS },
    2.85885980666130812e-04 * SOLAR_MASS },
  { { 1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01 },
    { 2.96460137564761618e-03 * DAYS, 2.37847173959480950e-03 * DAYS, -2.96589568540237556e-05 * DAYS },
    4.36624404335156298e-05 * SOLAR_MASS },
  { { 1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01 },
    { 2.68067772490389322e-03 * DAYS, 1.62824170038242295e-03 * DAYS, -9.51592254519715870e-05 * DAYS },
    5.15138902046611451e-05 * SOLAR_MASS }
};

static double root(double x)
{
  double r = x > 1 ? x : 1, s;
  while ((s = (r + x / r) / 2) < r) r = s;
  return r;
}

static void advance(double dt)
{
  struct body *a, *b;
  int k;
  for (a = bodies; a < bodies + 5; a++)
    for (b = a + 1; b < bodies + 5; b++) {
      double d[3], square = 0, force;
      for (k = 0; k < 3; k++) {
        d[k] = a->x[k] - b->x[k];
        square += d[k] * d[k];
      }
      force = dt / (square * root(square));
      for (k = 0; k < 3; k++) {
        a->v[k] -= d[k] * b->mass * force;
        b->v[k] += d[k] * a->mass * force;
      }
    }
  for (a = bodies; a < bodies + 5; a++)
    for (k = 0; k < 3; k++) a->x[k] += dt * a->v[k];
}

static double energy(void)
{
  double e = 0;
  int i, j, k;
  for (i = 0; i < 5; i++) {
    for (k = 0; k < 3; k++) e += 0.5 * bodies[i].mass * bodies[i].v[k] * bodies[i].v[k];
    for (j = i + 1; j < 5; j++) {
      double square = 0;
      for (k = 0; k < 3; k++) {
        double d = bodies[i].x[k] - bodies[j].x[k];
        square += d * d;
      }
      e -= bodies[i].mass * bodies[j].mass / root(square);
    }
  }
  return e;
}

/* All digits of a number between -1 and 1 that a double can have. */
static void print(double x)
{
  int i;
  if (x < 0) { putchar('-'); x = -x; }
  putchar('0');
  putchar('.');
  for (i = 0; i < 60; i++) {
    int digit = (int) (x *= 10);
    putchar('0' + digit);
    x -= digit;
  }
  putchar('\n');
}

int main(void)
{
  double p[3] = { 0, 0, 0 };
  int i, k;
  for (i = 0; i < 5; i++)
    for (k = 0; k < 3; k++) p[k] += bodies[i].v[k] * bodies[i].mass;
  for (k = 0; k < 3; k++) bodies[0].v[k] = -p[k] / SOLAR_MASS;
  print(energy());
  for (i = 0; i < 20000; i++) advance(0.01);
  print(energy());
  return 0;
}
