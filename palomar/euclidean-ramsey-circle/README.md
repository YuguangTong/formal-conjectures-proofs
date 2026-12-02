# Euclidean Ramsey Configurations on a Circle (At Most Five Points)

This directory is a self-contained Palomar submission for `EuclideanRamseyCircle.at_most_five_circle_points_ramsey` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), proving that every nonempty configuration of at most five distinct points on a circle in $\mathbb{R}^2$ is Euclidean Ramsey.

## Theorem Statement

Given $0 < s \le 5$ and an injective configuration $a : \operatorname{Fin} s \to \mathbb{R}^2$ lying on a circle ($\exists c, r, \forall i, \operatorname{dist}(a_i, c) = r$), for every $r \ge 2$ there exists $D \ge 1$ such that every $r$-coloring of $\mathbb{R}^D$ contains a monochromatic congruent copy of $a$.

## Proof Outline

1. **Circle extension & two-scale permutation configurations (`EuclideanRamseyCircle/Lemmas.lean`)**:
   - Extends any $2 \le s \le 5$ distinct points on a positive-radius circle to 5 distinct points on the same circle (`extend_circle_points_to_five`).
   - Builds quadratic interpolation certificates over $\mathbb{R} \otimes_{\mathbb{Q}} \mathbb{R}$, lifts via flat $\mathfrak{m}$-adic completion of Laurent polynomials, applies Gaussian smoothing via simultaneous diagonalization, and uses $2 \times 2$ Cholesky completion to obtain coordinate-permutation-equivalent embeddings at squared-distance scales $1$ and $\eta / (1 + \eta)$ (`exists_two_scale_perm_configs`).
2. **Path criterion & coordinate-permutation averaging (`EuclideanRamseyCircle/Proof.lean`)**:
   - Proves the Hales–Jewett path criterion via compactness and the Ellis–Numakura corner group in $\beta(\operatorname{List} E_\infty)$ (`path_criterion_ramsey`).
   - Establishes pair-projection surjectivity, right-fraction subgroups containing $N^{(s-2)}$, and orbit-by-orbit coordinate-permutation averaging (`two_scale_perm_to_equal_paths`) to deduce `at_most_five_circle_points_ramsey`.

## Build

```bash
lake exe cache get
lake --wfail build
```
