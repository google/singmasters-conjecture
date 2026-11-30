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
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch29A
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch29B

/-!
# Mordell–Weil Sieve Stage 2B Batch29 (Pillar 6)

Proves `sieve45_stage2b_batch_29`: deep prime congruence certificates for `Batch29` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch29`). -/
theorem sieve45_stage2b_batch_29 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(1097, 1028, 903, 428)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sieve45_stage2b_batch_29_a hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_a hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_a hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_a hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_a hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_a hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_b hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_b hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_b hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_b hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_b hArith hComb m _ u (by simp) hmu hgp t ht
  · exact sieve45_stage2b_batch_29_b hArith hComb m _ u (by simp) hmu hgp t ht

end SingmastersConjecture
