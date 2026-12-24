int putchar(int c);
extern int depth;
struct node { struct node *left, *right; unsigned key; };
int even(unsigned n);
int odd(unsigned n);
unsigned square(unsigned x);
unsigned compose(unsigned (*f)(unsigned), unsigned (*g)(unsigned), unsigned x);
struct node *tree(int height);
unsigned walk(struct node *t, unsigned (*f)(unsigned));
