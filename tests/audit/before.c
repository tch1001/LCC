/* A second object file for the same image: it runs before `main` and changes
   a variable of the program. The program is tests/c/13_globals_init.c. */
extern int g1;
__attribute__((constructor)) static void before(void) { g1 = 50; }
