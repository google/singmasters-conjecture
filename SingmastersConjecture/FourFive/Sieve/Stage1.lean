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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PartPrimes0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PartPrimes1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PartPrimes2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PartFilters
public import SingmastersConjecture.FourFive.Sieve.Stage1.PartTrace03
public import SingmastersConjecture.FourFive.Sieve.Stage1.PartTrace1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PartTrace2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PartTrace4

/-!
# Mordell–Weil Sieve Stage 1 Stage1 (Pillar 6)

Proves `sieve45_stage1_bootstrap` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Stage1`). -/
theorem sieve45_stage1_bootstrap (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hmod2 : (fun i => (m i : ZMod 2)) ∈ allowedCosets45)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∃ v ∈ knownVectors45 ∪ sieve45Stage1Impostors, ∀ i : Fin 4, (12600 : ℤ) ∣ (m i - v i) :=
  by
  have hp0 := sieve45_stage1_part_primes_0 hArith hComb m hgp
  have hp1 := sieve45_stage1_part_primes_1 hArith hComb m hgp
  have hp2 := sieve45_stage1_part_primes_2 hArith hComb m hgp
  have hfilts := sieve45_stage1_part_filters m hp0 hp1 hp2
  simp only [allowedCosets45, Finset.mem_insert, Finset.mem_singleton] at hmod2
  rcases hmod2 with h0 | h1 | h2 | h3 | h4
  · exact sieve45_stage1_part_trace_03 m (Or.inl h0) hfilts
  · exact sieve45_stage1_part_trace_1 m h1 hfilts
  · exact sieve45_stage1_part_trace_2 m h2 hfilts
  · exact sieve45_stage1_part_trace_03 m (Or.inr h3) hfilts
  · exact sieve45_stage1_part_trace_4 m h4 hfilts

end SingmastersConjecture
