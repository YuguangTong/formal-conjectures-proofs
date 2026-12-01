# Erdős Problem 372 (Balog's Theorem, 2001)

This directory is a self-contained Palomar submission for **Erdős Problem 372**, conjectured by Erdős and Pomerance and proved by Antal Balog (2001), *"On the largest prime factor of consecutive integers"*, Journal of Number Theory 87(2):220–231, matching `_root_.Erdos372.erdos_372` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Theorem Statement

Let $P(n)$ (`Nat.maxPrimeFac n`) denote the largest prime factor of $n$ (with $P(0) = 0$ and $P(1) = 1$). There are infinitely many natural numbers $n$ such that
$$P(n) > P(n + 1) > P(n + 2).$$

## Proof Outline

For $m \in [2, X]$, consider the consecutive triple $(m^2 - 2, m^2 - 1, m^2)$:

1. **Structural reduction (`Erdos372/Lemmas.lean`)**: $P(m^2) = P(m)$ and $P(m^2 - 1) = \max(P(m-1), P(m+1)) \le X + 1$. Thus $n = m^2 - 2$ yields a strictly descending triple whenever $P(m) < P(m^2 - 1)$ (`NotPeak m`) and $P(m^2 - 2) > X + 1$ (`BigQuad X m`).
2. **Coprimality counting (`Erdos372/Lemmas.lean`)**: By coprimality of consecutive integers, at least $(X - 1)/2$ integers $m \in [2, X]$ satisfy `NotPeak m`.
3. **Chebyshev & Mertens lower bound (`Erdos372/Proof.lean`)**: Combining an elementary Chebyshev lower bound with an elementary Mertens upper bound for primes $p \equiv \pm 1 \pmod 8$ gives $\sum_{m \in \text{BigQuad}} \log P(m^2 - 2) \ge X \log X - O(X)$.
4. **Selberg sieve upper bound (`Erdos372/Proof.lean`)**: Using optimal weights in Mathlib's `SelbergSieve`, the count of $m \in [2, X]$ with $P(m^2 - 2) > X^{2 - \delta}$ is at most $C \delta X + o(X)$. Choosing $\delta > 0$ small forces $|\text{BigQuad}| \ge (\frac{1}{2} + \frac{\delta}{24}) X$, so pigeonhole produces arbitrarily large $m \in \text{BigQuad} \cap \text{NotPeak}$.

## Build

```bash
lake exe cache get
lake --wfail build
```
