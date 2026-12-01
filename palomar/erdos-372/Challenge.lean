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

/-!
# Erdős Problem 372 (Balog's Theorem, 2001)

Statement of Erdős Problem 372, conjectured by Erdős and Pomerance and proved by Antal Balog
(2001), "On the largest prime factor of consecutive integers", *Journal of Number Theory*
87(2):220–231, matching `_root_.Erdos372.erdos_372` in `google-deepmind/formal-conjectures`:

Let $P(n)$ (`Nat.maxPrimeFac n`) denote the largest prime factor of $n$ (with $P(0) = 0$ and
$P(1) = 1$). Then there are infinitely many natural numbers $n$ such that
$P(n) > P(n + 1) > P(n + 2)$.
-/

@[expose] public section

namespace Nat

/-- The greatest prime divisor of a natural number `n > 1`, defined as the last element of the
sorted list `n.primeFactorsList` of prime factors of `n` (with junk values `0` for `n = 0` and
`1` for `n = 1`). Matches `FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac`. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

end Nat

namespace Erdos372

/--
Balog (2001): let `P(n) = Nat.maxPrimeFac n` denote the largest prime factor of `n`.
There are infinitely many natural numbers `n` such that `P(n) > P(n + 1) > P(n + 2)`.
-/
theorem erdos_372 :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite := by
  sorry

end Erdos372
