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

public import FormalConjectures.ErdosProblems.«376»
public import FormalConjecturesProofs.Erdos376.Kummer
public import FormalConjecturesProofs.Erdos376.Construction

/-!
# Erdős Problem 376 (Two-Prime Variant)

This file proves the two-prime variant of Erdős Problem 376 (`Erdos376.erdos_376.variants.prime`
from `formal_conjectures`), originally established by Erdős, Graham, Ruzsa, and Straus [EGRS75]:

For any two odd primes `p` and `q`, there are infinitely many natural numbers `n` such that the
central binomial coefficient `n.centralBinom = (2 * n).choose n` is coprime to `p * q`.

## Proof summary

1. By `exists_infinitely_many_small_digits` (`FormalConjecturesProofs.Erdos376.Construction`),
   there are infinitely many `n : ℕ` whose base-`p` digits all satisfy `2 * d < p` and whose
   base-`q` digits all satisfy `2 * d < q`.
2. By `centralBinom_coprime_mul_of_digits_lt` (`FormalConjecturesProofs.Erdos376.Kummer`),
   every such `n` satisfies `n.centralBinom.Coprime (p * q)`.
-/


@[expose] public section

namespace FormalConjecturesProofs.Erdos376

/-- Erdős, Graham, Ruzsa, and Straus (1975): for any two odd primes `p` and `q`, there are
infinitely many `n : ℕ` such that `n.centralBinom` is coprime to `p * q`. -/
theorem erdos_376_variants_prime {p q : ℕ} (h₁ : p.Prime)
    (h₂ : Odd p) (h₃ : q.Prime) (h₄ : Odd q) :
    { (n : ℕ) | n.centralBinom.Coprime (p * q) }.Infinite :=
  (exists_infinitely_many_small_digits h₁ h₂ h₃ h₄).mono fun _ h =>
    centralBinom_coprime_mul_of_digits_lt h₁ h₃ h.1 h.2

/-- Explicit type-equivalence check verifying that `erdos_376_variants_prime` has the exact
same statement as upstream `Erdos376.erdos_376.variants.prime`. -/
example : @erdos_376_variants_prime = @Erdos376.erdos_376.variants.prime := rfl

end FormalConjecturesProofs.Erdos376
