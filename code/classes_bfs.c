/* Exhaustive check of C0, C4 and C5 over ALL commutation classes of reduced
   words of w0 in S_n, for 3 <= n <= 8.

   Classes are enumerated by breadth-first search over braid moves, starting from
   the bubble word (the graph of classes is connected, by Matsumoto's theorem). A class is
   stored as its lexicographically smallest word, as in lib.normal_form.
   Damages come from simulating the comparators on all 2^n inputs. No formula from
   the paper is used here, so this is an independent test of the theorem.

   Build : gcc -O3 -march=native -o classes_bfs classes_bfs.c
   Run   : ./classes_bfs 7            summary
           ./classes_bfs 6 dump       one line per class: word, then eps(a,b), a<b
   Cross-check against lib.py on n <= 6: python code/crosscheck_bfs.py */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 8
#define MAXL 28
#define MAXV 4 /* 2^8 inputs = 4 words of 64 bits */

typedef struct { uint64_t w[MAXN][MAXV]; } State;

static int n, N, V;
static State init;
static uint8_t *store;
static uint32_t *table, count = 0, cap, mask;

static inline void step(State *s, int i) {
  for (int v = 0; v < V; v++) {
    uint64_t a = s->w[i][v], b = s->w[i + 1][v];
    s->w[i][v] = a & b;
    s->w[i + 1][v] = a | b;
  }
}

static int unsorted(const State *s) {
  int c = 0;
  for (int v = 0; v < V; v++) {
    uint64_t bad = 0;
    for (int i = 0; i < n - 1; i++) bad |= s->w[i][v] & ~s->w[i + 1][v];
    c += __builtin_popcountll(bad);
  }
  return c;
}

static void normal_form(const uint8_t *in, uint8_t *out) {
  uint8_t rem[MAXL];
  int m = N;
  memcpy(rem, in, N);
  for (int p = 0; p < N; p++) {
    int bi = -1;
    for (int k = 0; k < m; k++) {
      int free_letter = 1;
      for (int j = 0; j < k; j++)
        if (abs(rem[j] - rem[k]) <= 1) { free_letter = 0; break; }
      if (free_letter && (bi < 0 || rem[k] < rem[bi])) bi = k;
    }
    if (bi < 0) abort(); /* cannot happen: the first remaining letter is free */
    out[p] = rem[bi];
    m--;
    for (int j = bi; j < m; j++) rem[j] = rem[j + 1];
  }
}

static void insert(const uint8_t *word) {
  uint8_t nf[MAXL];
  normal_form(word, nf);
  uint64_t h = 1469598103934665603ULL;
  for (int i = 0; i < N; i++) h = (h ^ nf[i]) * 1099511628211ULL;
  uint32_t s = (uint32_t)(h ^ (h >> 32)) & mask;
  while (table[s]) {
    if (!memcmp(store + (size_t)(table[s] - 1) * N, nf, N)) return;
    s = (s + 1) & mask;
  }
  if (count == cap) { fprintf(stderr, "class store is full\n"); exit(1); }
  memcpy(store + (size_t)count * N, nf, N);
  table[s] = ++count;
}

/* Letters k < l equal to i with exactly one letter j = i-1 or i+1 between them:
   the class then contains ... i j i ..., and the braid move gives ... j i j ... */
static void neighbours(const uint8_t *w) {
  for (int k = 0; k < N; k++) {
    int i = w[k], mid = -1, near = 0, l;
    for (l = k + 1; l < N && w[l] != i; l++)
      if (abs(w[l] - i) == 1) { near++; mid = l; }
    if (l == N || near != 1) continue;
    uint8_t u[MAXL];
    int p = 0, j = w[mid];
    for (int t = 0; t < mid; t++) if (t != k) u[p++] = w[t];
    u[p++] = j; u[p++] = i; u[p++] = j;
    for (int t = mid + 1; t < N; t++) if (t != l) u[p++] = w[t];
    insert(u);
  }
}

static int64_t hist_syn[512], bad_third, bad_triple, bad_quad, nonzero_abcd, no_negative;
static int64_t patterns[3][3]; /* [number of '+'][number of '0'] among the three matchings */
static int max_syn = -1, min_syn = 1 << 30, min_add = 1 << 30;
static int64_t at_min_add = 0;

static void process(const uint8_t *w, int dump) {
  static int eps[MAXL][MAXL];
  int D1[MAXL], id[MAXN][MAXN], line[MAXN];
  State pre = init;
  for (int i = 0; i < n; i++) line[i] = i;
  for (int k = 0; k < N; k++) {
    int i = w[k], a = line[i], b = line[i + 1];
    if (a > b) { fprintf(stderr, "word is not reduced\n"); exit(1); }
    id[a][b] = k;
    line[i] = b; line[i + 1] = a;
  }
  for (int a = 0; a < N; a++) { /* pre = state before letter a */
    State one = pre;
    for (int b = a + 1; b < N; b++) { /* one = state before b with a deleted */
      State two = one;
      for (int k = b + 1; k < N; k++) step(&two, w[k]);
      eps[a][b] = unsorted(&two);
      step(&one, w[b]);
    }
    D1[a] = unsorted(&one);
    step(&pre, w[a]);
  }
  if (unsorted(&pre)) { fprintf(stderr, "word does not sort\n"); exit(1); }
  int syn = 0, add = 0;
  for (int a = 0; a < N; a++)
    for (int b = a + 1; b < N; b++) {
      int e = eps[a][b] -= D1[a] + D1[b];
      eps[b][a] = e;
      syn += e > 0;
      add += e == 0;
    }
  if (dump) {
    for (int k = 0; k < N; k++) printf("%d%c", w[k], k == N - 1 ? '|' : ' ');
    for (int a = 0; a < N; a++)
      for (int b = a + 1; b < N; b++) printf(" %d", eps[a][b]);
    puts("");
  }
  hist_syn[syn]++;
  if (syn > max_syn) max_syn = syn;
  if (syn < min_syn) min_syn = syn;
  if (add < min_add) { min_add = add; at_min_add = 0; }
  at_min_add += add == min_add;
  bad_third += syn > (n + 1) * n * (n - 1) * (n - 2) / 24;
  for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++) {
    int ab = id[a][b], ac = id[a][c], bc = id[b][c];
    bad_triple += !(eps[ab][bc] > 0 && eps[ab][ac] < 0 && eps[ac][bc] < 0);
    for (int d = c + 1; d < n; d++) {
      int e[3] = {eps[ab][id[c][d]], eps[ac][id[b][d]], eps[id[a][d]][bc]}, plus = 0, zero = 0;
      for (int t = 0; t < 3; t++) { plus += e[t] > 0; zero += e[t] == 0; }
      bad_quad += plus > 1;
      nonzero_abcd += e[0] != 0;
      no_negative += e[1] >= 0 && e[2] >= 0;
      if (plus < 3 && zero < 3) patterns[plus][zero]++;
    }
  }
}

int main(int argc, char **argv) {
  if (argc < 2 || (n = atoi(argv[1])) < 3 || n > MAXN) {
    fprintf(stderr, "usage: classes_bfs n [dump]   (3 <= n <= 8)\n");
    return 1;
  }
  int dump = argc > 2;
  N = n * (n - 1) / 2;
  V = n > 6 ? 1 << (n - 6) : 1;
  for (int x = 0; x < 1 << n; x++)
    for (int i = 0; i < n; i++)
      if (x >> i & 1) init.w[i][x / 64] |= 1ULL << (x % 64);
  cap = n == 8 ? 1500000 : 30000;
  mask = (n == 8 ? 1u << 22 : 1u << 17) - 1;
  store = malloc((size_t)cap * N);
  table = calloc((size_t)mask + 1, sizeof *table);
  if (!store || !table) { fprintf(stderr, "out of memory\n"); return 1; }

  uint8_t bubble[MAXL];
  int p = 0;
  for (int i = 0; i < n - 1; i++) for (int j = 0; j < n - 1 - i; j++) bubble[p++] = j;
  insert(bubble);
  for (uint32_t c = 0; c < count; c++) {
    uint8_t w[MAXL];
    memcpy(w, store + (size_t)c * N, N);
    neighbours(w);
    process(w, dump);
  }
  if (dump) return 0;

  int third = (n + 1) * n * (n - 1) * (n - 2) / 24;
  printf("n=%d classes=%u pairs=%d one_third=%d max_syn=%d min_syn=%d min_add=%d classes_at_one_third=%lld classes_at_min_add=%lld\n",
         n, count, N * (N - 1) / 2, third, max_syn, min_syn, min_add, (long long)hist_syn[third],
         (long long)at_min_add);
  printf("violations: C0=%lld C4=%lld C5=%lld | eps(ab,cd)!=0: %lld | no negative among (ac,bd),(ad,bc): %lld\n",
         (long long)bad_third, (long long)bad_triple, (long long)bad_quad,
         (long long)nonzero_abcd, (long long)no_negative);
  printf("4-set patterns: +-0:%lld --0:%lld -00:%lld\n", (long long)patterns[1][1],
         (long long)patterns[0][1], (long long)patterns[0][2]);
  printf("classes by syn:");
  for (int s = 0; s < 512; s++) if (hist_syn[s]) printf(" %d:%lld", s, (long long)hist_syn[s]);
  puts("");
  return 0;
}
