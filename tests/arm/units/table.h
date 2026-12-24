/* Shared by the files of this program. */
struct entry { int key; const char *name; struct entry *next; };
extern struct entry *first;
extern int lookups;
void insert(struct entry *e);
const struct entry *find(int key);
unsigned long long scale(unsigned long long x, double factor);
extern const int powers[8];
