# Ben Green's Open Problem 3 (Franchi–Gowers–Yip, 2026)

This directory is a self-contained Palomar submission for **Ben Green's Open Problem 3** (Theorem 1.1 of Leonardo Franchi, W. T. Gowers, and Fredy Yip, *"Product-free subsets of $(0, 1)$"*, [arXiv:2607.06073](https://arxiv.org/abs/2607.06073)), matching `_root_.Green3.green_3` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Theorem Statement

If $A \subseteq [0, 1]$ is open and has Lebesgue measure strictly greater than $1/3$, then there exist $x, y, z \in A$ such that $x y = z$.

## Proof Outline

1. **Discrepancy, balanced intervals, and logarithmic reduction (`Green3/Lemmas.lean`)**:
   - Defines finite unions of closed intervals (`IsFinIntervals`), interval discrepancy `disc A a b = 2 |A ∩ [a, b]| - (b - a)`, maximum discrepancy `maxDisc A`, and balanced intervals.
   - Proves the off-diagonal sumset lower bound `offdiagonal_main2` ($|A + B| \ge 2|A| + 2|B| - d(A) - d(B)$ when $d(A) = d(B)$), its self-difference corollary `diff_self_lower_bound`, and 1D Brunn–Minkowski `brunn_minkowski_1d`.
   - Reduces `_root_.Green3.green_3` via inner approximation and $t \mapsto -\log t$ to `key_lemma` for sum-free `IsFinIntervals` sets $A \subseteq [1, \infty)$ with $1 \in A$.
2. **Key sum-free distribution inequality (`Green3/Proof.lean`)**:
   - Proves `key_lemma`: $F_A(u - 1) + F_A(u) + F_A(u + 1) \le u$ for all $u \ge 1$, by contradiction via rigidity of the discrepancy-maximizing interval and gaps around $y - 1$, $x$, and $2$.

## Build

```bash
lake exe cache get
lake --wfail build
```
