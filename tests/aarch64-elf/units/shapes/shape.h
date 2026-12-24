struct shape {
  const char *name;
  double a, b;
  double (*area)(const struct shape *);
};
extern const struct shape shapes[3];
extern const int shape_count;
void scale(struct shape *s, double factor);
