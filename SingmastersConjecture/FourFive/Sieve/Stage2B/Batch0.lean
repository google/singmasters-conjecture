/-
Copyright 2026 Google LLC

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

public import Mathlib
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Sieve.Defs
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch0A
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch0B

/-!
# Mordell–Weil Sieve Stage 2B Batch0 (Pillar 6)

Proves `sieve45_stage2b_batch_0`: deep prime congruence certificates for `Batch0` of `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch0`). -/
theorem sieve45_stage2b_batch_0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(37, 14, 11, 32), (61, 56, 24, 4), (71, 18, 34, 50), (79, 64, 52, 77), (83, 13, 78,
      55)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact sieve45_stage2b_batch_0_a hArith hComb m v u hv hmu hgp _ (by simp)
  · exact sieve45_stage2b_batch_0_a hArith hComb m v u hv hmu hgp _ (by simp)
  · exact sieve45_stage2b_batch_0_a hArith hComb m v u hv hmu hgp _ (by simp)
  · exact sieve45_stage2b_batch_0_b hArith hComb m v u hv hmu hgp _ (by simp)
  · exact sieve45_stage2b_batch_0_b hArith hComb m v u hv hmu hgp _ (by simp)

end SingmastersConjecture
