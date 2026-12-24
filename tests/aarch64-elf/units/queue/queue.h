void *malloc(unsigned long);
void free(void *);
int putchar(int);
struct queue;
struct queue *queue(void);
void put(struct queue *q, long value);
long take(struct queue *q);
int empty(const struct queue *q);
extern unsigned long cells;
