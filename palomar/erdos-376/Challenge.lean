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

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic

/-!
# Erdős Problem 376 (Two-Prime Variant, EGRS75 Theorem 1)

Statement of Theorem 1 of Erdős, Graham, Ruzsa, and Straus (1975), "On the prime factors of
$\binom{2n}{n}$", *Mathematics of Computation* 29(129):83–92, formalized in
`google-deepmind/formal-conjectures` as `Erdos376.erdos_376.variants.prime`:

For any two odd primes $p$ and $q$, there are infinitely many natural numbers $n$ such that the
central binomial coefficient $\binom{2n}{n}$ (`Nat.centralBinom n`) is coprime to $p q$.
-/

public section

namespace Erdos376

/--
Erdős, Graham, Ruzsa, and Straus (1975, Theorem 1): for any two odd primes `p` and `q`,
there are infinitely many natural numbers `n` such that `n.centralBinom = (2 * n).choose n`
is coprime to `p * q`.
-/
theorem erdos_376.variants.prime {p q : ℕ} (h₁ : p.Prime)
    (h₂ : Odd p) (h₃ : q.Prime) (h₄ : Odd q) :
    { (n : ℕ) | n.centralBinom.Coprime (p * q) }.Infinite := by
  sorry

end Erdos376
