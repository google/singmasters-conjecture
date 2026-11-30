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
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part0
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part1
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part2
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part3
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part4
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part5
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part6
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part7
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part8
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part9
public import SingmastersConjecture.FourFive.Sieve.Stage2A.Part10

/-!
# Mordell–Weil Sieve Stage 2A Stage2A (Pillar 6)

Proves `sieve45_stage2a_scalar_cascade` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`Stage2A`). -/
theorem sieve45_stage2a_scalar_cascade (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hs1 : ∃ v ∈ knownVectors45 ∪ sieve45Stage1Impostors, ∀ i : Fin 4, (12600 : ℤ) ∣ (m i - v i))
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∃ v ∈ knownVectors45, ∀ i : Fin 4, sieve45BBase ∣ (m i - v i) :=
  by
  have h0 := sieve45_stage2a_part_0 hArith hComb m hs1 hgp
  have h1 := sieve45_stage2a_part_1 hArith hComb m h0 hgp
  have h2 := sieve45_stage2a_part_2 hArith hComb m h1 hgp
  have h3 := sieve45_stage2a_part_3 hArith hComb m h2 hgp
  have h4 := sieve45_stage2a_part_4 hArith hComb m h3 hgp
  have h5 := sieve45_stage2a_part_5 hArith hComb m h4 hgp
  have h6 := sieve45_stage2a_part_6 hArith hComb m h5 hgp
  have h7 := sieve45_stage2a_part_7 hArith hComb m h6 hgp
  have h8 := sieve45_stage2a_part_8 hArith hComb m h7 hgp
  have h9 := sieve45_stage2a_part_9 hArith hComb m h8 hgp
  exact sieve45_stage2a_part_10 hArith hComb m h9 hgp

end SingmastersConjecture
