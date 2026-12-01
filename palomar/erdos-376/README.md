# Erdős Problem 376 (Two-Prime Variant, EGRS75 Theorem 1)

This directory is a self-contained Palomar submission for **Theorem 1** of Erdős, Graham, Ruzsa, and Straus (1975), *"On the prime factors of $\binom{2n}{n}$"*, Mathematics of Computation 29(129):83–92, matching `Erdos376.erdos_376.variants.prime` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Theorem Statement

For any two odd primes $p$ and $q$, there are infinitely many natural numbers $n$ such that $\binom{2n}{n}$ (`n.centralBinom`) is coprime to $p q$.

## Proof Outline

1. **Kummer's criterion (`Erdos376/Kummer.lean`)**: Using Lucas's theorem (`Choose.choose_modEq_choose_mod_mul_choose_div_nat`), if every base-$p$ digit $d$ of $n$ satisfies $2d < p$, then $p \nmid \binom{2n}{n}$. Applying this to both $p$ and $q$ yields $\gcd(\binom{2n}{n}, pq) = 1$.
2. **Simultaneous small-digit construction (`Erdos376/Construction.lean`)**:
   - If $p = q$, every power $p^k$ has all base-$p$ digits in $\{0, 1\}$, hence $2d < p$.
   - If $p \ne q$, at least one of $p, q$ is $\ge 5$. An elementary discrete gap-lemma recursion over $\mathbb{N}$ constructs nested $p$-blocks $[u p^a, u p^a + (p^a - 1)/2]$ and $q$-blocks $[v q^b, v q^b + (q^b - 1)/2]$ whose intersections contain arbitrarily large integers with all base-$p$ digits $< p/2$ and all base-$q$ digits $< q/2$.

## Build

```bash
lake exe cache get
lake --wfail build
```
