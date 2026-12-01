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

public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1P0
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1P1
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1P2
public import SingmastersConjecture.FourFive.Sieve.Stage2A.S17M1P3

/-!
# Mordell–Weil Sieve Stage 2A S17M1 (Pillar 6)

Consolidated Method 1 certificate for `p = 3767` (Stage 17), replacing `S17M1C0..S17M1C58`.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Vector-to-allowed-residue table for Stage 17 Method 1 prime `p = 3767`. -/
def s17M1Tbl : List (S2AVec × List ℕ) := [
  ((0, 0, 1, 0), [0, 12]), ((0, 0, -1, 0), [0, 9]), ((0, 0, 0, 1), [0, 7, 9]),
  ((0, 0, 0, -1), [0, 4, 8]), ((1, 1, 1, 1), [0, 5, 12]), ((-1, -1, -1, -1), [0, 3, 8]),
  ((1, 0, 2, 2), [0, 7])
]

set_option maxHeartbeats 4000000 in
-- Kernel verification of 7 Method 1 walks requires >200k heartbeats
/-- Consolidated Method 1 prime certificate for `p = 3767` (Stage 17). -/
theorem sieve45_stage2a_s17_m1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    S2APrimeCert 511846838817559735089600 13 m (1, 5, 6, 6) s17M1Tbl := by
  refine s2a_m1_sound hArith hComb m hgp 3767 2230 1507 511846838817559735089600 13 (1, 5, 6, 6)
    0 (2347, 2838, 1994, 2295) s17M1ForbBST s17M1Tbl (by norm_num) (by decide +kernel) ?_
  intro _ _ h2 valid toJ hM x y W hy hs hW
  have hxlt : x.val < 3767 := x.val_lt
  by_cases h0 : x.val < 960
  · exact hComb.2.2.2.2.2.2.2.2.2 3767 2230 1507 h2 valid toJ hM (by decide) (by decide) false
      s17M1ForbBST 0 s17M1YTree0 s17M1P0_ok x y W hy hs (Nat.zero_le _)
      (by rw [s17M1P0_len]; exact h0) hW
  · by_cases h1 : x.val < 1920
    · exact hComb.2.2.2.2.2.2.2.2.2 3767 2230 1507 h2 valid toJ hM (by decide) (by decide) false
        s17M1ForbBST 960 s17M1YTree1 s17M1P1_ok x y W hy hs (by omega)
        (by rw [s17M1P1_len]; exact h1) hW
    · by_cases h2' : x.val < 2880
      · exact hComb.2.2.2.2.2.2.2.2.2 3767 2230 1507 h2 valid toJ hM (by decide) (by decide) false
          s17M1ForbBST 1920 s17M1YTree2 s17M1P2_ok x y W hy hs (by omega)
          (by rw [s17M1P2_len]; exact h2') hW
      · exact hComb.2.2.2.2.2.2.2.2.2 3767 2230 1507 h2 valid toJ hM (by decide) (by decide) false
          s17M1ForbBST 2880 s17M1YTree3 s17M1P3_ok x y W hy hs (by omega)
          (by rw [s17M1P3_len]; exact hxlt) hW

end SingmastersConjecture
