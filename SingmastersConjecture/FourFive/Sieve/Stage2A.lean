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
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S0
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S1
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S2
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S3
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S4
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S5
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S6
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S7
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S8
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S9
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S10
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S11
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S12
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S13
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S14
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S15
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S16
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S18

/-!
# Mordell–Weil Sieve Stage 2A (Pillar 6)

Proves `sieve45_stage2a_scalar_cascade` by chaining Stages 0 through 18.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Stage 2A scalar-cascade certificate (`Stage2A`). -/
theorem sieve45_stage2a_scalar_cascade (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hs1 : ∃ v ∈ knownVectors45 ∪ sieve45Stage1Impostors, ∀ i : Fin 4, (12600 : ℤ) ∣ (m i - v i))
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∃ v ∈ knownVectors45, ∀ i : Fin 4, sieve45BBase ∣ (m i - v i) := by
  have h0 := sieve45_stage2a_s0 hArith hComb m hs1 hgp
  have h1 := sieve45_stage2a_s1 hArith hComb m h0 hgp
  have h2 := sieve45_stage2a_s2 hArith hComb m h1 hgp
  have h3 := sieve45_stage2a_s3 hArith hComb m h2 hgp
  have h4 := sieve45_stage2a_s4 hArith hComb m h3 hgp
  have h5 := sieve45_stage2a_s5 hArith hComb m h4 hgp
  have h6 := sieve45_stage2a_s6 hArith hComb m h5 hgp
  have h7 := sieve45_stage2a_s7 hArith hComb m h6 hgp
  have h8 := sieve45_stage2a_s8 hArith hComb m h7 hgp
  have h9 := sieve45_stage2a_s9 hArith hComb m h8 hgp
  have h10 := sieve45_stage2a_s10 hArith hComb m h9 hgp
  have h11 := sieve45_stage2a_s11 hArith hComb m h10 hgp
  have h12 := sieve45_stage2a_s12 hArith hComb m h11 hgp
  have h13 := sieve45_stage2a_s13 hArith hComb m h12 hgp
  have h14 := sieve45_stage2a_s14 hArith hComb m h13 hgp
  have h15 := sieve45_stage2a_s15 hArith hComb m h14 hgp
  have h16 := sieve45_stage2a_s16 hArith hComb m h15 hgp
  have h17 := sieve45_stage2a_s17 hArith hComb m h16 hgp
  exact sieve45_stage2a_s18 hArith hComb m h17 hgp

end SingmastersConjecture
