/* N-body simulation of the outer solar system (benchmarksgame n-body).
   Exercises: array of structs of doubles, __builtin_sqrt, nested loops,
   double accumulation, printf %.9f. */
#include <stdio.h>

#define SOLAR_MASS (4.0 * 3.141592653589793 * 3.141592653589793)
#define DAYS_PER_YEAR 365.24

struct planet {
  double x, y, z;
  double vx, vy, vz;
  double mass;
};

#define NBODIES 5

static struct planet bodies[NBODIES] = {
  {                               /* sun */
    0, 0, 0, 0, 0, 0, SOLAR_MASS
  },
  {                               /* jupiter */
    4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
    1.66007664274403694e-03 * DAYS_PER_YEAR,
    7.69901118419740425e-03 * DAYS_PER_YEAR,
   -6.90460016972063023e-05 * DAYS_PER_YEAR,
    9.54791938424326609e-04 * SOLAR_MASS
  },
  {                               /* saturn */
    8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
   -2.76742510726862411e-03 * DAYS_PER_YEAR,
    4.99852801234917238e-03 * DAYS_PER_YEAR,
    2.30417297573763929e-05 * DAYS_PER_YEAR,
    2.85885980666130812e-04 * SOLAR_MASS
  },
  {                               /* uranus */
    1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
    2.96460137564761618e-03 * DAYS_PER_YEAR,
    2.37847173959480950e-03 * DAYS_PER_YEAR,
   -2.96589568540237556e-05 * DAYS_PER_YEAR,
    4.36624404335156298e-05 * SOLAR_MASS
  },
  {                               /* neptune */
    1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
    2.68067772490389322e-03 * DAYS_PER_YEAR,
    1.62824170038242295e-03 * DAYS_PER_YEAR,
   -9.51592254519715870e-05 * DAYS_PER_YEAR,
    5.15138902046611451e-05 * SOLAR_MASS
  }
};

static void advance(int nbodies, struct planet *b, double dt)
{
  int i, j;
  for (i = 0; i < nbodies; i++) {
    struct planet *bi = &b[i];
    for (j = i + 1; j < nbodies; j++) {
      struct planet *bj = &b[j];
      double dx = bi->x - bj->x;
      double dy = bi->y - bj->y;
      double dz = bi->z - bj->z;
      double d2 = dx * dx + dy * dy + dz * dz;
      double dist = __builtin_sqrt(d2);
      double mag = dt / (d2 * dist);
      bi->vx -= dx * bj->mass * mag;
      bi->vy -= dy * bj->mass * mag;
      bi->vz -= dz * bj->mass * mag;
      bj->vx += dx * bi->mass * mag;
      bj->vy += dy * bi->mass * mag;
      bj->vz += dz * bi->mass * mag;
    }
  }
  for (i = 0; i < nbodies; i++) {
    b[i].x += dt * b[i].vx;
    b[i].y += dt * b[i].vy;
    b[i].z += dt * b[i].vz;
  }
}

static double energy(int nbodies, struct planet *b)
{
  double e = 0.0;
  int i, j;
  for (i = 0; i < nbodies; i++) {
    struct planet *bi = &b[i];
    e += 0.5 * bi->mass * (bi->vx * bi->vx + bi->vy * bi->vy + bi->vz * bi->vz);
    for (j = i + 1; j < nbodies; j++) {
      struct planet *bj = &b[j];
      double dx = bi->x - bj->x;
      double dy = bi->y - bj->y;
      double dz = bi->z - bj->z;
      double dist = __builtin_sqrt(dx * dx + dy * dy + dz * dz);
      e -= (bi->mass * bj->mass) / dist;
    }
  }
  return e;
}

static void offset_momentum(int nbodies, struct planet *b)
{
  double px = 0.0, py = 0.0, pz = 0.0;
  int i;
  for (i = 0; i < nbodies; i++) {
    px += b[i].vx * b[i].mass;
    py += b[i].vy * b[i].mass;
    pz += b[i].vz * b[i].mass;
  }
  b[0].vx = -px / SOLAR_MASS;
  b[0].vy = -py / SOLAR_MASS;
  b[0].vz = -pz / SOLAR_MASS;
}

int main(void)
{
  int n = 200000;
  int i;
  offset_momentum(NBODIES, bodies);
  printf("%.9f\n", energy(NBODIES, bodies));
  for (i = 0; i < n; i++) advance(NBODIES, bodies, 0.01);
  printf("%.9f\n", energy(NBODIES, bodies));
  for (i = 0; i < NBODIES; i++)
    printf("body %d: %.6f %.6f %.6f\n", i, bodies[i].x, bodies[i].y, bodies[i].z);
  return 0;
}
