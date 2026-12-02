# The Hall Ratio Conjecture (Harris 2019) — Disproved

This directory is a self-contained Palomar submission disproving **Harris's Hall Ratio Conjecture** (first disproved by Dvořák–Ossona de Mendez–Wu 2020 and Blumenthal–Lidický–Martin–Norin–Pfender–Volec 2022), matching `HallRatioConjecture.hall_ratio_conjecture` and `HallRatioConjecture.hall_ratio_conjecture.variants.unbounded` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Theorem Statements

1. **Unbounded ratio (`HallRatioConjecture.hall_ratio_conjecture.variants.unbounded`)**: For every real $C$, there exists a finite simple graph $G$ such that $C \cdot \rho(G) < \chi_f(G)$.
2. **Disproof (`HallRatioConjecture.hall_ratio_conjecture`)**: There does not exist $C \in \mathbb{R}$ such that $\chi_f(G) \le C \cdot \rho(G)$ for all finite simple graphs $G$.

## Proof Outline

1. **High-girth bounded-degree graphs (`HallRatio/Lemmas.lean`)**:
   - Uses a finite Erdős–Rényi product space and vertex deletion (`exists_high_girth_bounded_deg_graph`) to show that for every $K \ge 2$, there is $\Delta \ge 1$ such that for every $T \ge 2$ there is a nonempty graph $H$ on `Fin m` with $\alpha(H) K < m$, $\Delta(H) < \Delta$, and no simple cycles of length in $[3, T]$.
   - Proves greedy independence lower bounds `indep_of_no_short_cycle` (on subsets of size $\le T$) and `indep_of_max_deg`.
2. **Graph join construction (`HallRatio/Proof.lean`)**:
   - Constructs the join `sigmaJoin G` of $\Delta$ recursively chosen high-girth bounded-degree graphs $G_i$ with $T_i \ge \sum_{j < i} |V(G_j)|$.
   - Proves $\chi_f(\text{sigmaJoin } G) \ge \sum_i |V(G_i)| / \alpha(G_i) > \Delta K$ and $\rho(\text{sigmaJoin } G) \le 4 \Delta$, giving $C \cdot \rho(G) < \chi_f(G)$ for $K > 4 C$.

## Build

```bash
lake exe cache get
lake --wfail build
```
