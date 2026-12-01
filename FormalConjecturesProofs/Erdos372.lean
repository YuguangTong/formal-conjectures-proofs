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

public import FormalConjectures.ErdosProblems.«372»
public import FormalConjecturesProofs.Erdos372.Lemmas
public import FormalConjecturesProofs.Erdos372.Proof

/-!
# Erdős Problem 372 (Balog's Theorem)

This file proves Erdős Problem 372 (`_root_.Erdos372.erdos_372` from `formal_conjectures`),
originally conjectured by Erdős and Pomerance and proved by Antal Balog (2001):

There are infinitely many natural numbers `n` such that
`Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1)` and
`Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)`.

## Proof summary

For `m ∈ Finset.Icc 2 X`, consider the consecutive triple `(m^2 - 2, m^2 - 1, m^2)`.
1. `P(m^2) = P(m)` and `P(m^2 - 1) = max (P(m - 1)) (P(m + 1)) ≤ X + 1`, so `n = m^2 - 2` gives a
   strictly descending triple whenever `NotPeak m` (`P(m) < P(m^2 - 1)`) and
   `BigQuad X m` (`X + 1 < P(m^2 - 2)`).
2. By coprimality of consecutive integers (`FormalConjecturesProofs.Erdos372.Lemmas`), at least
   `(X - 1) / 2` integers `m ∈ Finset.Icc 2 X` satisfy `NotPeak m`.
3. By an elementary Chebyshev argument combined with an elementary Mertens upper bound for primes
   `p ≡ ±1 (mod 8)` (`chebyshev_bigQuad_lower_bound`), the sum of `log P(m^2 - 2)` over `BigQuad`
   is at least `X * log X - O(X)`.
4. Using optimal weights in Mathlib's `SelbergSieve` (`selberg_siftedSum_le`, `N2_upper_bound`),
   the number of `m ∈ Finset.Icc 2 X` with `P(m^2 - 2) > X^(2 - δ)` is at most
   `C * δ * X + o(X)`. Choosing `δ > 0` small enough forces
   `#(BigQuad) ≥ (1 / 2 + δ / 24) * X`, so pigeonhole yields arbitrarily large
   `m ∈ BigQuad ∩ NotPeak`.
-/


@[expose] public section

namespace FormalConjecturesProofs.Erdos372

/-- Balog (2001): there are infinitely many `n : ℕ` such that
`Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1)` and
`Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)`. -/
theorem erdos_372 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite :=
  erdos_372_main

/-- Explicit type-equivalence check verifying that `erdos_372` has the exact same statement as
upstream `_root_.Erdos372.erdos_372`. -/
example : @erdos_372 = @_root_.Erdos372.erdos_372 := rfl

end FormalConjecturesProofs.Erdos372
