struct vector;
struct vector { int x; int y; int z; };
static signed char const __stringlit_1[29];
static void add_vector(struct vector *, struct vector, struct vector);
static void cross_vector(struct vector *, struct vector, struct vector);
static void apply(struct vector *, void (*)(struct vector *, struct vector, struct vector), struct vector, struct vector);
static void (*operations[2])(struct vector *, struct vector, struct vector);
extern int main(void);
extern unsigned int __compcert_va_int32(void *);
extern unsigned long long __compcert_va_int64(void *);
extern double __compcert_va_float64(void *);
extern void *__compcert_va_composite(void *, unsigned long long);
extern long long __compcert_i64_dtos(double);
extern unsigned long long __compcert_i64_dtou(double);
extern double __compcert_i64_stod(long long);
extern double __compcert_i64_utod(unsigned long long);
extern float __compcert_i64_stof(long long);
extern float __compcert_i64_utof(unsigned long long);
extern long long __compcert_i64_sdiv(long long, long long);
extern unsigned long long __compcert_i64_udiv(unsigned long long, unsigned long long);
extern long long __compcert_i64_smod(long long, long long);
extern unsigned long long __compcert_i64_umod(unsigned long long, unsigned long long);
extern long long __compcert_i64_shl(long long, int);
extern unsigned long long __compcert_i64_shr(unsigned long long, int);
extern long long __compcert_i64_sar(long long, int);
extern long long __compcert_i64_smulh(long long, long long);
extern unsigned long long __compcert_i64_umulh(unsigned long long, unsigned long long);
signed char const __stringlit_1[29] = "sum %d %d %d cross %d %d %d\012";
extern void __builtin_debug(int, ...);
extern int printf(signed char *, ...);
void add_vector(struct vector *_res, struct vector left, struct vector right) { struct vector result; result.x = left.x + right.x; result.y = left.y + right.y; result.z = left.z + right.z; *_res = result; return; }
void cross_vector(struct vector *_res, struct vector left, struct vector right) { struct vector result; result.x = left.y * right.z - left.z * right.y; result.y = left.z * right.x - left.x * right.z; result.z = left.x * right.y - left.y * right.x; *_res = result; return; }
void apply(struct vector *_res, void (*operation)(struct vector *, struct vector, struct vector), struct vector left, struct vector right) { struct vector _res__1; *_res = (operation(&_res__1, left, right), _res__1); return; }
void (*operations[2])(struct vector *, struct vector, struct vector) = { &add_vector, &cross_vector, };
int main(void) { struct vector left; struct vector right; struct vector sum; struct vector cross; struct vector _res; struct vector _res__1; left.x = 2; left.y = 3; left.z = 4; right.x = 5; right.y = 7; right.z = 11; apply(&_res__1, *(operations + 0), left, right), sum = _res__1; apply(&_res, *(operations + 1), left, right), cross = _res; printf(__stringlit_1, sum.x, sum.y, sum.z, cross.x, cross.y, cross.z); return sum.x == 7 && sum.y == 10 && sum.z == 15 && cross.x == 5 && cross.y == -2 && cross.z == -1 ? 0 : 1; return 0; }
