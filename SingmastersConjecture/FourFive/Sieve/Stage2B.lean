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
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch0
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch1
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch2
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch3
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch4
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch5
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch6
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch7
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch8
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch9
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch10
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch11
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch12
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch13
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch14
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch15
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch16
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch17
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch18
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch19
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch20
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch21
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch22
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch23
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch24
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch25
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch26
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch27
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch28
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch29
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch30
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch31
public import SingmastersConjecture.FourFive.Sieve.Stage2B.Batch32

/-!
# Mordell–Weil Sieve Stage 2B Deep Congruences (Pillar 6)

Proves `sieve45_stage2b_deep_congruences` by combining all 33 verified Stage 2B batch certificates
(`Batch0`..`Batch32`) covering all 58 congruence tuples in `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Glue over 33 batch certificates
/-- Stage 2B deep prime congruences for all 58 tuples in `sieve45Congs`. -/
theorem sieve45_stage2b_deep_congruences (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ sieve45Congs,
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  have hsplit : sieve45Congs = ([(37, 14, 11, 32), (61, 56, 24, 4), (71, 18, 34, 50), (79, 64, 52,
      77), (83, 13, 78, 55)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(89, 22, 60, 82), (97, 60, 58, 85), (107,
      106, 49, 61), (109, 48, 11, 102), (113, 54, 25, 104)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(131, 17,
      67, 104), (139, 96, 19, 81), (149, 113, 97, 90), (163, 56, 82,
      40)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(181, 19, 136, 45), (193, 21, 27, 173), (199, 28, 97, 136),
      (3, 2, 1, 2)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(223, 186, 179, 222), (233, 232, 117, 73), (257,
      13, 42, 24)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(263, 121, 115, 250), (281, 246, 160,
      75)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(307, 215, 4, 227), (311, 295, 182,
      233)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(313, 226, 266, 202), (353, 308, 319, 305), (11, 2, 1,
      10)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(383, 220, 200, 15), (397, 269, 12,
      15)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(419, 205, 122, 184), (433, 279, 104,
      287)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(449, 196, 403, 46), (479, 116, 300,
      278)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(491, 207, 400, 269), (499, 460, 443,
      419)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(503, 446, 60, 444)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(541,
      140, 273, 44)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(547, 233, 314,
      108)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(557, 53, 463, 379)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(563,
      534, 485, 321)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(601, 563, 427, 468), (17, 1, 15,
      3)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(739, 283, 186, 674)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(787,
      391, 760, 604)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(853, 104, 102,
      189)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(857, 111, 806, 296)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(863,
      153, 788, 586)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(907, 475, 771,
      43)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(937, 684, 185, 468)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(971,
      874, 522, 521)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(1069, 841, 86,
      187)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(1091, 563, 331, 698)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(1093,
      315, 149, 567)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(1097, 1028, 903,
      428)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(1193, 322, 228, 771)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(1201,
      1028, 86, 659)] : List (ℕ × ℕ × ℕ × ℕ)) ++ ([(1213, 178, 1017,
      475)] : List (ℕ × ℕ × ℕ × ℕ)) := rfl
  rw [hsplit] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((((((((((((((((((((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)
      | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15) | h16) | h17) | h18) | h19) | h20)
      | h21) | h22) | h23) | h24) | h25) | h26) | h27) | h28) | h29) | h30) | h31) | h32)
  · exact sieve45_stage2b_batch_0 hArith hComb m v u hv hmu hgp t h0
  · exact sieve45_stage2b_batch_1 hArith hComb m v u hv hmu hgp t h1
  · exact sieve45_stage2b_batch_2 hArith hComb m v u hv hmu hgp t h2
  · exact sieve45_stage2b_batch_3 hArith hComb m v u hv hmu hgp t h3
  · exact sieve45_stage2b_batch_4 hArith hComb m v u hv hmu hgp t h4
  · exact sieve45_stage2b_batch_5 hArith hComb m v u hv hmu hgp t h5
  · exact sieve45_stage2b_batch_6 hArith hComb m v u hv hmu hgp t h6
  · exact sieve45_stage2b_batch_7 hArith hComb m v u hv hmu hgp t h7
  · exact sieve45_stage2b_batch_8 hArith hComb m v u hv hmu hgp t h8
  · exact sieve45_stage2b_batch_9 hArith hComb m v u hv hmu hgp t h9
  · exact sieve45_stage2b_batch_10 hArith hComb m v u hv hmu hgp t h10
  · exact sieve45_stage2b_batch_11 hArith hComb m v u hv hmu hgp t h11
  · exact sieve45_stage2b_batch_12 hArith hComb m v u hv hmu hgp t h12
  · exact sieve45_stage2b_batch_13 hArith hComb m v u hv hmu hgp t h13
  · exact sieve45_stage2b_batch_14 hArith hComb m v u hv hmu hgp t h14
  · exact sieve45_stage2b_batch_15 hArith hComb m v u hv hmu hgp t h15
  · exact sieve45_stage2b_batch_16 hArith hComb m v u hv hmu hgp t h16
  · exact sieve45_stage2b_batch_17 hArith hComb m v u hv hmu hgp t h17
  · exact sieve45_stage2b_batch_18 hArith hComb m v u hv hmu hgp t h18
  · exact sieve45_stage2b_batch_19 hArith hComb m v u hv hmu hgp t h19
  · exact sieve45_stage2b_batch_20 hArith hComb m v u hv hmu hgp t h20
  · exact sieve45_stage2b_batch_21 hArith hComb m v u hv hmu hgp t h21
  · exact sieve45_stage2b_batch_22 hArith hComb m v u hv hmu hgp t h22
  · exact sieve45_stage2b_batch_23 hArith hComb m v u hv hmu hgp t h23
  · exact sieve45_stage2b_batch_24 hArith hComb m v u hv hmu hgp t h24
  · exact sieve45_stage2b_batch_25 hArith hComb m v u hv hmu hgp t h25
  · exact sieve45_stage2b_batch_26 hArith hComb m v u hv hmu hgp t h26
  · exact sieve45_stage2b_batch_27 hArith hComb m v u hv hmu hgp t h27
  · exact sieve45_stage2b_batch_28 hArith hComb m v u hv hmu hgp t h28
  · exact sieve45_stage2b_batch_29 hArith hComb m v u hv hmu hgp t h29
  · exact sieve45_stage2b_batch_30 hArith hComb m v u hv hmu hgp t h30
  · exact sieve45_stage2b_batch_31 hArith hComb m v u hv hmu hgp t h31
  · exact sieve45_stage2b_batch_32 hArith hComb m v u hv hmu hgp t h32

end SingmastersConjecture
