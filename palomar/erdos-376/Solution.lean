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
import Erdos376.Kummer
import Erdos376.Construction

/-!
# Solution: Erdős Problem 376 (Two-Prime Variant, EGRS75 Theorem 1)

Proves `Erdos376.erdos_376.variants.prime` by combining:
1. `Erdos376.exists_infinitely_many_small_digits` (`Erdos376.Construction`), an elementary
   discrete Newhouse gap-lemma argument over `ℕ` producing infinitely many `n` whose base-`p`
   digits all satisfy `2 * d < p` and whose base-`q` digits all satisfy `2 * d < q`;
2. `Erdos376.centralBinom_coprime_mul_of_digits_lt` (`Erdos376.Kummer`), Kummer's criterion
   via Lucas's theorem showing that every such `n` satisfies `n.centralBinom.Coprime (p * q)`.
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
  refine (exists_infinitely_many_small_digits h₁ h₂ h₃ h₄).mono ?_
  rintro n ⟨hp, hq⟩
  exact centralBinom_coprime_mul_of_digits_lt h₁ h₃ hp hq

end Erdos376
