/-
Copyright 2026 Yuguang Tong.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Finite.Basic
public import Erdos372.MaxPrimeFac
import Erdos372.Lemmas
import Erdos372.Proof

/-!
# Solution: Erdős Problem 372 (Balog's Theorem, 2001)

Proves `Erdos372.erdos_372` following Balog (2001) using:
1. Consecutive triples `(m^2 - 2, m^2 - 1, m^2)` for `m ∈ Finset.Icc 2 X`, where
   `P(m^2) = P(m)` and `P(m^2 - 1) = max (P(m - 1)) (P(m + 1)) ≤ X + 1`;
2. Coprimality of consecutive integers (`Erdos372.Lemmas`) giving at least `(X - 1) / 2`
   indices `m ∈ Finset.Icc 2 X` with `P(m) < P(m^2 - 1)`;
3. An elementary Chebyshev lower bound combined with a Mertens upper bound for primes
   `p ≡ ±1 (mod 8)` (`Erdos372.Proof`), showing `∑_{m ∈ BigQuad} log P(m^2 - 2) ≥ X log X - O(X)`;
4. Mathlib's `SelbergSieve` with optimal weights bounding the number of `m ≤ X` with
   `P(m^2 - 2) > X^(2 - δ)` by `C * δ * X + o(X)`, forcing `#(BigQuad) ≥ (1/2 + δ/24) X`
   for small `δ > 0` and yielding arbitrarily large `m ∈ BigQuad ∩ NotPeak` by pigeonhole.
-/

public section

namespace Erdos372

/--
Balog (2001): let `P(n) = Nat.maxPrimeFac n` denote the largest prime factor of `n`.
There are infinitely many natural numbers `n` such that `P(n) > P(n + 1) > P(n + 2)`.
-/
theorem erdos_372 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite :=
  erdos_372_main

end Erdos372
