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
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.LocDefs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_mod29_nullstellensatz :
    (∀ k : Fin 4 → ZMod 29,
      rkummerQuarticR45 k = 0 →
      (∀ i : Fin 4, rkummerDeltaR45 k i = 0) →
      16 * k 0 - 4 * k 1 + k 2 = 0) ∧
    (∀ t : ZMod 29, rkummerDelta1R45 ![1, 8, 16, t] = 0 → t = 4) :=
by
  have h29 : (29 : ZMod 29) = 0 := by decide
  have h4ne : (4 : ZMod 29) ≠ 0 := by decide
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  constructor
  · intro k hk hdelta
    have hd0 : rkummerDelta1R45 k = 0 := by
      simpa [rkummerDeltaR45] using hdelta 0
    have hd1 : rkummerDelta2R45 k = 0 := by
      simpa [rkummerDeltaR45] using hdelta 1
    have hd2 : rkummerDelta3R45 k = 0 := by
      simpa [rkummerDeltaR45] using hdelta 2
    have hd3 : rkummerDelta4R45 k = 0 := by
      simpa [rkummerDeltaR45] using hdelta 3
    set L : ZMod 29 := 16 * k 0 - 4 * k 1 + k 2
    set M : ZMod 29 := 8 * k 0 + 13 * k 1 + k 3
    have hP : M ^ 4 + 4 * L ^ 2 * M ^ 2 + 6 * L ^ 3 * M - 8 * L ^ 4 = 0 := by
      have hid1 : 5 * rkummerQuarticR45 k + 8 * rkummerDelta1R45 k +
          13 * rkummerDelta2R45 k + rkummerDelta4R45 k -
          (M ^ 4 + 4 * L ^ 2 * M ^ 2 + 6 * L ^ 3 * M - 8 * L ^ 4) =
          (29 : ZMod 29) *
            (10 * k 0 * k 1 * k 2 * k 3 - 280 * k 0 * k 1 * k 2 ^ 2 -
              24 * k 0 * k 1 * k 3 ^ 2 + 1152 * k 0 * k 1 ^ 2 * k 2 -
              288 * k 0 * k 1 ^ 2 * k 3 - 3172 * k 0 * k 1 ^ 3 -
              32 * k 0 * k 2 * k 3 ^ 2 - 8 * k 0 * k 2 ^ 2 * k 3 +
              94 * k 0 * k 2 ^ 3 - 5148 * k 0 ^ 2 * k 1 * k 2 -
              504 * k 0 ^ 2 * k 1 * k 3 + 9200 * k 0 ^ 2 * k 1 ^ 2 -
              288 * k 0 ^ 2 * k 2 * k 3 + 585 * k 0 ^ 2 * k 2 ^ 2 -
              40 * k 0 ^ 2 * k 3 ^ 2 - 29996 * k 0 ^ 3 * k 1 +
              3416 * k 0 ^ 3 * k 2 - 1812 * k 0 ^ 3 * k 3 + 9440 * k 0 ^ 4 -
              30 * k 1 * k 2 ^ 2 * k 3 - 14 * k 1 * k 2 ^ 3 +
              16 * k 1 ^ 2 * k 2 * k 3 + 44 * k 1 ^ 2 * k 2 ^ 2 -
              37 * k 1 ^ 2 * k 3 ^ 2 + 16 * k 1 ^ 3 * k 2 -
              340 * k 1 ^ 3 * k 3 - 1109 * k 1 ^ 4 +
              2 * k 2 ^ 2 * k 3 ^ 2 + 2 * k 2 ^ 3 * k 3 + 10 * k 2 ^ 4) := by
        dsimp only [L, M, rkummerQuarticR45, rkummerDelta1R45, rkummerDelta2R45, rkummerDelta4R45]
        ring
      rw [h29, zero_mul, sub_eq_zero] at hid1
      rw [← hid1, hk, hd0, hd1, hd3]
      ring
    have hQ : L * M ^ 3 - 4 * L ^ 2 * M ^ 2 - 2 * L ^ 3 * M - 8 * L ^ 4 = 0 := by
      have hid2 : 12 * rkummerQuarticR45 k + 4 * rkummerDelta1R45 k -
          rkummerDelta2R45 k - 7 * rkummerDelta3R45 k -
          (L * M ^ 3 - 4 * L ^ 2 * M ^ 2 - 2 * L ^ 3 * M - 8 * L ^ 4) =
          (29 : ZMod 29) *
            (80 * k 0 * k 1 * k 2 * k 3 - 176 * k 0 * k 1 * k 2 ^ 2 -
              32 * k 0 * k 1 * k 3 ^ 2 + 752 * k 0 * k 1 ^ 2 * k 2 -
              568 * k 0 * k 1 ^ 2 * k 3 - 3664 * k 0 * k 1 ^ 3 +
              4 * k 0 * k 2 * k 3 ^ 2 + 16 * k 0 * k 2 ^ 2 * k 3 +
              36 * k 0 * k 2 ^ 3 - 2136 * k 0 ^ 2 * k 1 * k 2 -
              56 * k 0 ^ 2 * k 1 * k 3 + 5056 * k 0 ^ 2 * k 1 ^ 2 +
              96 * k 0 ^ 2 * k 2 * k 3 + 612 * k 0 ^ 2 * k 2 ^ 2 +
              36 * k 0 ^ 2 * k 3 ^ 2 - 10944 * k 0 ^ 3 * k 1 +
              5576 * k 0 ^ 3 * k 2 + 712 * k 0 ^ 3 * k 3 + 22560 * k 0 ^ 4 -
              3 * k 1 * k 2 * k 3 ^ 2 + 4 * k 1 * k 2 ^ 2 * k 3 -
              14 * k 1 * k 2 ^ 3 - 39 * k 1 ^ 2 * k 2 * k 3 +
              24 * k 1 ^ 2 * k 2 ^ 2 + 8 * k 1 ^ 2 * k 3 ^ 2 -
              289 * k 1 ^ 3 * k 2 + 132 * k 1 ^ 3 * k 3 + 692 * k 1 ^ 4 -
              k 2 * k 3 ^ 3 + 6 * k 2 ^ 3 * k 3) := by
        dsimp only [L, M, rkummerQuarticR45, rkummerDelta1R45, rkummerDelta2R45, rkummerDelta3R45]
        ring
      rw [h29, zero_mul, sub_eq_zero] at hid2
      rw [← hid2, hk, hd0, hd1, hd2]
      ring
    have hL7 : L ^ 7 = 0 := by
      have hid3 :
          (5 * L * M ^ 2 + 6 * L ^ 2 * M - 11 * L ^ 3) *
            (M ^ 4 + 4 * L ^ 2 * M ^ 2 + 6 * L ^ 3 * M - 8 * L ^ 4) +
          (-5 * M ^ 3 + 3 * L * M ^ 2 - 7 * L ^ 2 * M) *
            (L * M ^ 3 - 4 * L ^ 2 * M ^ 2 - 2 * L ^ 3 * M - 8 * L ^ 4) - L ^ 7 =
          (29 : ZMod 29) *
            (L ^ 2 * M ^ 5 + 4 * L ^ 4 * M ^ 3 - 2 * L ^ 5 * M ^ 2 - 2 * L ^ 6 * M + 3 * L ^ 7) :=
              by
        ring
      rw [h29, zero_mul, sub_eq_zero] at hid3
      rw [← hid3, hP, hQ]
      ring
    exact eq_zero_of_pow_eq_zero hL7
  · intro t ht
    have hcub : 4 * (t - 4) ^ 3 = 0 := by
      have hid4 : rkummerDelta1R45 ![1, 8, 16, t] - 4 * (t - 4) ^ 3 =
          (29 : ZMod 29) * (-16 * t ^ 2 + 1200 * t - 18556) := by
        dsimp only [rkummerDelta1R45]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [h29, zero_mul, sub_eq_zero] at hid4
      rw [← hid4]
      exact ht
    have hpow : (t - 4) ^ 3 = 0 := (mul_eq_zero.mp hcub).resolve_left h4ne
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)

end SingmastersConjecture
