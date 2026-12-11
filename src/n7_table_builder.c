#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Self-contained exact N=7 flag-algebra table & Ramsey density builder.
 * Enumerates all 1,044 unlabeled 7-vertex graphs (OEIS A000088(7) = 1044),
 * writes exact integer clique & neighborhood densities to data/n7_ramsey_dens.tsv,
 * and writes exact integer averaging tables for all 39 ordered-root PSD blocks
 * (t=1, k=4; t=3, k=5; t=5, k=6) to data/n7_flag_tables.txt.
 */

static int nperm[8];
static int perms[8][5040][8];

static void gen_perms(int n) {
    int p[8];
    for (int i = 0; i < n; i++) p[i] = i;
    int cnt = 0;
    while (1) {
        for (int i = 0; i < n; i++) perms[n][cnt][i] = p[i];
        cnt++;
        int i = n - 2;
        while (i >= 0 && p[i] >= p[i+1]) i--;
        if (i < 0) break;
        int j = n - 1;
        while (p[j] <= p[i]) j--;
        int tmp = p[i]; p[i] = p[j]; p[j] = tmp;
        for (int l = i+1, r = n-1; l < r; l++, r--) {
            tmp = p[l]; p[l] = p[r]; p[r] = tmp;
        }
    }
    nperm[n] = cnt;
}

static inline int ebit(int n, int u, int v) {
    if (u > v) { int t = u; u = v; v = t; }
    return u * n - (u * (u + 1)) / 2 + (v - u - 1);
}

static uint32_t canon_flag(int n, int t, uint32_t mask) {
    uint8_t adj[8] = {0};
    int b = 0;
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++) {
            if ((mask >> b) & 1) { adj[u] |= (1 << v); adj[v] |= (1 << u); }
            b++;
        }
    int rem = n - t;
    if (rem <= 1) return mask;
    int key[8], ord[8];
    for (int i = 0; i < rem; i++) {
        int v = t + i;
        key[i] = ((adj[v] & ((1 << t) - 1)) << 4) | __builtin_popcount(adj[v]);
        ord[i] = v;
    }
    for (int i = 0; i < rem; i++)
        for (int j = i + 1; j < rem; j++)
            if (key[i] > key[j]) {
                int tk = key[i]; key[i] = key[j]; key[j] = tk;
                int to = ord[i]; ord[i] = ord[j]; ord[j] = to;
            }
    int groups[8][8], gsz[8], ng = 0;
    for (int i = 0; i < rem; ) {
        int j = i;
        while (j < rem && key[j] == key[i]) j++;
        gsz[ng] = j - i;
        for (int k = 0; k < gsz[ng]; k++) groups[ng][k] = ord[i + k];
        ng++;
        i = j;
    }
    uint32_t best = 0xFFFFFFFFu;
    int idx[8] = {0}, map[8];
    for (int i = 0; i < t; i++) map[i] = i;
    while (1) {
        int pos = t;
        for (int g = 0; g < ng; g++) {
            int sz = gsz[g];
            int *pr = perms[sz][idx[g]];
            for (int k = 0; k < sz; k++) map[pos++] = groups[g][pr[k]];
        }
        uint32_t m = 0;
        int bit = 0;
        for (int u = 0; u < n; u++) {
            uint8_t au = adj[map[u]];
            for (int v = u + 1; v < n; v++) {
                if ((au >> map[v]) & 1) m |= (1u << bit);
                bit++;
            }
        }
        if (m < best) best = m;
        int g = ng - 1;
        while (g >= 0) {
            idx[g]++;
            if (idx[g] < nperm[gsz[g]]) break;
            idx[g] = 0;
            g--;
        }
        if (g < 0) break;
    }
    return best;
}

static int gen_unlabeled(int t, uint32_t *out) {
    int e = t * (t - 1) / 2;
    uint8_t *seen = calloc(1u << e, 1);
    int cnt = 0;
    for (uint32_t m = 0; m < (1u << e); m++) {
        if (seen[m]) continue;
        uint32_t c = canon_flag(t, 0, m);
        if (!seen[c]) { seen[c] = 1; out[cnt++] = c; }
        seen[m] = 1;
    }
    free(seen);
    return cnt;
}

static int gen_flags(int t, uint32_t tmask, int k, uint32_t *out) {
    int free_u[32], free_v[32], nfree = 0;
    for (int u = 0; u < k; u++)
        for (int v = u + 1; v < k; v++)
            if (v >= t) { free_u[nfree] = u; free_v[nfree] = v; nfree++; }
    uint32_t base = 0;
    int b = 0;
    for (int u = 0; u < t; u++)
        for (int v = u + 1; v < t; v++) {
            if ((tmask >> b) & 1) base |= (1u << ebit(k, u, v));
            b++;
        }
    int ek = k * (k - 1) / 2;
    uint8_t *seen = calloc(1u << ek, 1);
    int cnt = 0;
    for (uint32_t fm = 0; fm < (1u << nfree); fm++) {
        uint32_t m = base;
        for (int i = 0; i < nfree; i++)
            if ((fm >> i) & 1) m |= (1u << ebit(k, free_u[i], free_v[i]));
        if (seen[m]) continue;
        uint32_t c = canon_flag(k, t, m);
        if (!seen[c]) { seen[c] = 1; out[cnt++] = c; }
        seen[m] = 1;
    }
    free(seen);
    return cnt;
}

static int is_red_clique(const uint8_t adj[7], int sub) {
    for (int u = 0; u < 7; u++) if ((sub >> u) & 1)
        for (int v = u + 1; v < 7; v++) if ((sub >> v) & 1)
            if (!((adj[u] >> v) & 1)) return 0;
    return 1;
}

static int is_blue_clique(const uint8_t adj[7], int sub) {
    for (int u = 0; u < 7; u++) if ((sub >> u) & 1)
        for (int v = u + 1; v < 7; v++) if ((sub >> v) & 1)
            if ((adj[u] >> v) & 1) return 0;
    return 1;
}

static int16_t mask7_to_id[1 << 21];
static uint32_t graphs7[1044];
static int ng7 = 0;

int main(int argc, char **argv) {
    const char *outdir = (argc > 1) ? argv[1] : "data";
    for (int n = 1; n <= 7; n++) gen_perms(n);
    memset(mask7_to_id, -1, sizeof(mask7_to_id));
    for (uint32_t m = 0; m < (1u << 21); m++) {
        if (mask7_to_id[m] != -1) continue;
        uint32_t c = canon_flag(7, 0, m);
        if (mask7_to_id[c] == -1) {
            mask7_to_id[c] = (int16_t)ng7;
            graphs7[ng7++] = c;
        }
        mask7_to_id[m] = mask7_to_id[c];
    }
    if (ng7 != 1044) { fprintf(stderr, "ERROR: ng7=%d != 1044\n", ng7); return 1; }

    char dens_path[512], tab_path[512];
    snprintf(dens_path, sizeof(dens_path), "%s/n7_ramsey_dens.tsv", outdir);
    snprintf(tab_path,  sizeof(tab_path),  "%s/n7_flag_tables.txt", outdir);

    uint32_t full21 = (1u << 21) - 1u;
    FILE *fd = fopen(dens_path, "w");
    if (!fd) { perror(dens_path); return 1; }
    fprintf(fd, "g\tcomp\tR3\tB3\tR4\tB4\tR5\tB5\tR6\tB6\tR7\tB7\tS6R\tK16RB\tS6B\tK16BR\tS5R\tK15RB\tS5B\tK15BR\tE2R5\tE2R5B\tE2B5\tE2B5R\tT3R4\tT3R4B\tT3B4\tT3B4R\tQ4R3\tQ4R3B\tQ4B3\tQ4B3R\n");
    for (int g = 0; g < ng7; g++) {
        uint32_t gm = graphs7[g];
        int cg = mask7_to_id[gm ^ full21];
        uint8_t adj[7] = {0};
        int bit = 0;
        for (int u = 0; u < 7; u++) for (int v = u+1; v < 7; v++) {
            if ((gm >> bit) & 1) { adj[u] |= (1<<v); adj[v] |= (1<<u); }
            bit++;
        }
        int R[8]={0}, B[8]={0};
        for (int sub = 0; sub < 128; sub++) {
            int k = __builtin_popcount(sub);
            if (k >= 3) {
                if (is_red_clique(adj, sub)) R[k]++;
                if (is_blue_clique(adj, sub)) B[k]++;
            }
        }
        int S6R=0,K16RB=0,S6B=0,K16BR=0, S5R=0,K15RB=0,S5B=0,K15BR=0;
        for (int x = 0; x < 7; x++) {
            int rest = 127 ^ (1 << x);
            if ((adj[x] & rest) == rest) { S6R++; if (is_blue_clique(adj, rest)) K16RB++; }
            if ((adj[x] & rest) == 0)    { S6B++; if (is_red_clique(adj, rest))  K16BR++; }
            for (int y = 0; y < 7; y++) if (y != x) {
                int sub5 = rest ^ (1 << y);
                if ((adj[x] & sub5) == sub5) { S5R++; if (is_blue_clique(adj, sub5)) K15RB++; }
                if ((adj[x] & sub5) == 0)    { S5B++; if (is_red_clique(adj, sub5))  K15BR++; }
            }
        }
        int E2R5=0,E2R5B=0,E2B5=0,E2B5R=0;
        for (int x = 0; x < 7; x++) for (int y = x+1; y < 7; y++) {
            int rest = 127 ^ (1 << x) ^ (1 << y);
            if ((adj[x] >> y) & 1) {
                if (((adj[x] & adj[y]) & rest) == rest) { E2R5++; if (is_blue_clique(adj, rest)) E2R5B++; }
            } else {
                if (((adj[x] | adj[y]) & rest) == 0)    { E2B5++; if (is_red_clique(adj, rest))  E2B5R++; }
            }
        }
        int T3R4=0,T3R4B=0,T3B4=0,T3B4R=0, Q4R3=0,Q4R3B=0,Q4B3=0,Q4B3R=0;
        for (int sub = 0; sub < 128; sub++) {
            int k = __builtin_popcount(sub), rest = 127 ^ sub;
            if (k == 3) {
                if (is_red_clique(adj, sub)) {
                    int ok=1; for (int u=0;u<7;u++) if ((sub>>u)&1) if ((adj[u]&rest)!=rest) ok=0;
                    if (ok) { T3R4++; if (is_blue_clique(adj, rest)) T3R4B++; }
                }
                if (is_blue_clique(adj, sub)) {
                    int ok=1; for (int u=0;u<7;u++) if ((sub>>u)&1) if ((adj[u]&rest)!=0) ok=0;
                    if (ok) { T3B4++; if (is_red_clique(adj, rest)) T3B4R++; }
                }
            } else if (k == 4) {
                if (is_red_clique(adj, sub)) {
                    int ok=1; for (int u=0;u<7;u++) if ((sub>>u)&1) if ((adj[u]&rest)!=rest) ok=0;
                    if (ok) { Q4R3++; if (is_blue_clique(adj, rest)) Q4R3B++; }
                }
                if (is_blue_clique(adj, sub)) {
                    int ok=1; for (int u=0;u<7;u++) if ((sub>>u)&1) if ((adj[u]&rest)!=0) ok=0;
                    if (ok) { Q4B3++; if (is_red_clique(adj, rest)) Q4B3R++; }
                }
            }
        }
        fprintf(fd, "%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n",
            g, cg, R[3],B[3],R[4],B[4],R[5],B[5],R[6],B[6],R[7],B[7],
            S6R,K16RB,S6B,K16BR,S5R,K15RB,S5B,K15BR,
            E2R5,E2R5B,E2B5,E2B5R,T3R4,T3R4B,T3B4,T3B4R,Q4R3,Q4R3B,Q4B3,Q4B3R);
    }
    fclose(fd);

    FILE *fp = fopen(tab_path, "w");
    if (!fp) { perror(tab_path); return 1; }
    fprintf(fp, "NG %d\n", ng7);
    int ts[3] = {1, 3, 5}, total_blocks = 0;
    for (int ti = 0; ti < 3; ti++) {
        int t = ts[ti], k = (7 + t) / 2, rem = k - t;
        uint32_t types[64];
        int nt = gen_unlabeled(t, types);
        for (int tau = 0; tau < nt; tau++) {
            uint32_t tmask = types[tau], flags[512];
            int nf = gen_flags(t, tmask, k, flags);
            int ek = k * (k - 1) / 2;
            int16_t *f2id = malloc((1u << ek) * sizeof(int16_t));
            memset(f2id, -1, (1u << ek) * sizeof(int16_t));
            for (int f = 0; f < nf; f++) f2id[flags[f]] = (int16_t)f;
            long long denom = 5040, rfact = 1;
            for (int i = 1; i <= rem; i++) rfact *= i;
            denom /= (rfact * rfact);
            fprintf(fp, "BLOCK %d %d %d %lld\n", t, tau, nf, denom);
            total_blocks++;

            int splitA[20][4], splitB[20][4], nsplits = 0, mrem = 2 * rem;
            for (int sm = 0; sm < (1 << mrem); sm++) {
                if (__builtin_popcount(sm) != rem) continue;
                int a = 0, b = 0;
                for (int i = 0; i < mrem; i++)
                    if ((sm >> i) & 1) splitA[nsplits][a++] = i; else splitB[nsplits][b++] = i;
                nsplits++;
            }
            int *cnt_mat = calloc((size_t)nf * nf, sizeof(int));
            for (int g = 0; g < ng7; g++) {
                uint32_t gmask = graphs7[g];
                uint8_t adj[7] = {0};
                int bit = 0;
                for (int u = 0; u < 7; u++) for (int v = u+1; v < 7; v++) {
                    if ((gmask >> bit) & 1) { adj[u] |= (1<<v); adj[v] |= (1<<u); }
                    bit++;
                }
                memset(cnt_mat, 0, (size_t)nf * nf * sizeof(int));
                int nz = 0;
                for (int sub = 0; sub < 128; sub++) {
                    if (__builtin_popcount(sub) != t) continue;
                    int tv[7], rv[7], nt_i = 0, nr_i = 0;
                    for (int v = 0; v < 7; v++) if ((sub >> v) & 1) tv[nt_i++] = v; else rv[nr_i++] = v;
                    for (int pi = 0; pi < nperm[t]; pi++) {
                        int theta[7];
                        for (int i = 0; i < t; i++) theta[i] = tv[perms[t][pi][i]];
                        uint32_t tm = 0; int tb = 0;
                        for (int u = 0; u < t; u++) for (int v = u+1; v < t; v++) {
                            if ((adj[theta[u]] >> theta[v]) & 1) tm |= (1u << tb);
                            tb++;
                        }
                        if (tm != tmask) continue;
                        int vA[7], vB[7];
                        for (int i = 0; i < t; i++) { vA[i] = theta[i]; vB[i] = theta[i]; }
                        for (int si = 0; si < nsplits; si++) {
                            for (int i = 0; i < rem; i++) {
                                vA[t + i] = rv[splitA[si][i]];
                                vB[t + i] = rv[splitB[si][i]];
                            }
                            uint32_t mA = 0, mB = 0; int kb = 0;
                            for (int u = 0; u < k; u++) {
                                uint8_t aA = adj[vA[u]], aB = adj[vB[u]];
                                for (int v = u+1; v < k; v++) {
                                    if ((aA >> vA[v]) & 1) mA |= (1u << kb);
                                    if ((aB >> vB[v]) & 1) mB |= (1u << kb);
                                    kb++;
                                }
                            }
                            int idA = f2id[canon_flag(k, t, mA)];
                            int idB = f2id[canon_flag(k, t, mB)];
                            if (idA > idB) { int tmp = idA; idA = idB; idB = tmp; }
                            if (cnt_mat[idA * nf + idB] == 0) nz++;
                            cnt_mat[idA * nf + idB]++;
                        }
                    }
                }
                if (nz > 0) {
                    fprintf(fp, "G %d %d", g, nz);
                    for (int i = 0; i < nf; i++)
                        for (int j = i; j < nf; j++) {
                            int c = cnt_mat[i * nf + j];
                            if (c > 0) fprintf(fp, " %d %d %d", i, j, c);
                        }
                    fprintf(fp, "\n");
                }
            }
            free(cnt_mat);
            free(f2id);
        }
    }
    fprintf(fp, "END\n");
    fclose(fp);
    printf("BUILT_N7_TABLES: ng=%d blocks=%d -> %s, %s\n", ng7, total_blocks, dens_path, tab_path);
    return 0;
}
