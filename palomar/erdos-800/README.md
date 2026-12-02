# Erdős Problem 800 (Alon's Theorem, 1994)

This directory is a self-contained Palomar submission for **Erdős Problem 800** (posed by Burr and Erdős, proved by Noga Alon, *"Subdivided graphs have linear Ramsey numbers"*, Journal of Graph Theory 18(4):343–347, 1994), matching `_root_.Erdos800.erdos_800` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Theorem Statement

There exists an absolute constant $C > 0$ (proved here with $C = 12$) such that every finite graph $G$ on $n$ vertices with no two adjacent vertices of degree $\ge 3$ satisfies
$$R(G, G) \le C n.$$

## Proof Outline

1. **Structural decomposition & triangle-free packing (`Erdos800/Lemmas.lean`)**:
   - Decomposes $G$ into a maximal independent set $A$ containing all vertices of degree $\ge 3$, so every $b \notin A$ has degree $\le 2$ and at least one neighbor in $A$.
   - Constructs `auxGraph G A` on $A$ with at most $n$ edges.
   - In any 2-coloring of $K_{12n}$, extracts a majority color with at least $6n$ vertices of degree $\ge 6n$, proves that the low-common-neighborhood graph `badPairGraph` ($|N(u) \cap N(v)| < 2n$) is triangle-free, and packs `auxGraph G A` into its complement.
2. **Greedy Ramsey embedding (`Erdos800/Proof.lean`)**:
   - Extends the packed embedding of $A$ to a full monochromatic copy of $G$ in $K_{12n}$, proving `SimpleGraph.diagonalGraphRamsey G ≤ 12 * n`.

## Build

```bash
lake exe cache get
lake --wfail build
```
