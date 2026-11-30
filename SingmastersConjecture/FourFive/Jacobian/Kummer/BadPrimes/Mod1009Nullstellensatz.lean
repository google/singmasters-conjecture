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
theorem j45_kummer_mod1009_nullstellensatz :
    (∀ k : Fin 4 → ZMod 1009,
      rkummerQuarticR45 k = 0 →
      (∀ i : Fin 4, rkummerDeltaR45 k i = 0) →
      762 * k 0 - 830 * k 1 + k 2 = 0) ∧
    (∀ t : ZMod 1009,
      rkummerDelta1R45 ![1, 651, 762, t] = 0 →
      rkummerDelta4R45 ![1, 651, 762, t] = 0 →
      t = 163) ∧
    (∀ x : ZMod 1009, x ^ 2 ≠ 239) :=
by
  have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  have h1009 : (1009 : ZMod 1009) = 0 := by simpa using ZMod.natCast_self 1009
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hdelta
    have hd0 : rkummerDelta1R45 k = 0 := by
      simpa [rkummerDeltaR45] using hdelta 0
    have hd1 : rkummerDelta2R45 k = 0 := by
      simpa [rkummerDeltaR45] using hdelta 1
    have hd2 : rkummerDelta3R45 k = 0 := by
      simpa [rkummerDeltaR45] using hdelta 2
    have hd3 : rkummerDelta4R45 k = 0 := by
      simpa [rkummerDeltaR45] using hdelta 3
    set L : ZMod 1009 := 762 * k 0 - 830 * k 1 + k 2
    set M : ZMod 1009 := 480 * k 0 + 247 * k 1 + k 3
    have hP : M ^ 4 - 11 * L ^ 2 * M ^ 2 - 196 * L ^ 3 * M + 398 * L ^ 4 = 0 := by
      have hid1 : 486 * rkummerQuarticR45 k + 480 * rkummerDelta1R45 k +
          247 * rkummerDelta2R45 k + rkummerDelta4R45 k -
          (M ^ 4 - 11 * L ^ 2 * M ^ 2 - 196 * L ^ 3 * M + 398 * L ^ 4) =
          (1009 : ZMod 1009) *
            (-90327474800 * k 0 ^ 4 + 464058322664 * k 0 ^ 3 * k 1 -
              531851136 * k 0 ^ 3 * k 2 + 91585112 * k 0 ^ 3 * k 3 -
              870462043044 * k 0 ^ 2 * k 1 ^ 2 + 2010710536 * k 0 ^ 2 * k 1 * k 2 -
              291638136 * k 0 ^ 2 * k 1 * k 3 - 1158378 * k 0 ^ 2 * k 2 ^ 2 +
              354288 * k 0 ^ 2 * k 2 * k 3 + 4964 * k 0 ^ 2 * k 3 ^ 2 +
              710607408560 * k 0 * k 1 ^ 3 - 2477409300 * k 0 * k 1 ^ 2 * k 2 +
              305961920 * k 0 * k 1 ^ 2 * k 3 + 2873808 * k 0 * k 1 * k 2 ^ 2 -
              746284 * k 0 * k 1 * k 2 * k 3 - 15200 * k 0 * k 1 * k 3 ^ 2 -
              1064 * k 0 * k 2 ^ 3 + 464 * k 0 * k 2 ^ 2 * k 3 -
              214179258485 * k 1 ^ 4 + 1000221980 * k 1 ^ 3 * k 2 -
              107420260 * k 1 ^ 3 * k 3 - 1749221 * k 1 ^ 2 * k 2 ^ 2 +
              392520 * k 1 ^ 2 * k 2 * k 3 + 7148 * k 1 ^ 2 * k 3 ^ 2 +
              1348 * k 1 * k 2 ^ 3 - 494 * k 1 * k 2 ^ 2 * k 3 -
              20 * k 1 * k 2 * k 3 ^ 2 + 5 * k 2 ^ 4 +
              4 * k 2 ^ 3 * k 3 + k 2 ^ 2 * k 3 ^ 2) := by
        dsimp only [L, M, rkummerQuarticR45, rkummerDelta1R45, rkummerDelta2R45, rkummerDelta4R45]
        ring
      rw [h1009, zero_mul, sub_eq_zero] at hid1
      rw [← hid1, hk, hd0, hd1, hd3]
      ring
    have hQ : L * M ^ 3 + 179 * L ^ 2 * M ^ 2 - 499 * L ^ 3 * M - 480 * L ^ 4 = 0 := by
      have hid2 : (-366) * rkummerQuarticR45 k - 314 * rkummerDelta1R45 k +
          297 * rkummerDelta2R45 k - 252 * rkummerDelta3R45 k -
          (L * M ^ 3 + 179 * L ^ 2 * M ^ 2 - 499 * L ^ 3 * M - 480 * L ^ 4) =
          (1009 : ZMod 1009) *
            (241601207336 * k 0 ^ 4 - 960724557472 * k 0 ^ 3 * k 1 +
              1193033248 * k 0 ^ 3 * k 2 + 119403544 * k 0 ^ 3 * k 3 +
              1357809846716 * k 0 ^ 2 * k 1 ^ 2 - 3435639412 * k 0 ^ 2 * k 1 * k 2 -
              550450624 * k 0 ^ 2 * k 1 * k 3 + 2159378 * k 0 ^ 2 * k 2 ^ 2 +
              601204 * k 0 ^ 2 * k 2 * k 3 - 104076 * k 0 ^ 2 * k 3 ^ 2 -
              787675508046 * k 0 * k 1 ^ 3 + 3076998988 * k 0 * k 1 ^ 2 * k 2 +
              772804850 * k 0 * k 1 ^ 2 * k 3 - 3964346 * k 0 * k 1 * k 2 ^ 2 -
              1728204 * k 0 * k 1 * k 2 * k 3 + 225030 * k 0 * k 1 * k 3 ^ 2 +
              1752 * k 0 * k 2 ^ 3 + 962 * k 0 * k 2 ^ 2 * k 3 -
              288 * k 0 * k 2 * k 3 ^ 2 - 2 * k 0 * k 3 ^ 3 +
              148478469990 * k 1 ^ 4 - 817632223 * k 1 ^ 3 * k 2 -
              342999462 * k 1 ^ 3 * k 3 + 1651339 * k 1 ^ 2 * k 2 ^ 2 +
              1167385 * k 1 ^ 2 * k 2 * k 3 - 121604 * k 1 ^ 2 * k 3 ^ 2 -
              1459 * k 1 * k 2 ^ 3 - 1336 * k 1 * k 2 ^ 2 * k 3 +
              295 * k 1 * k 2 * k 3 ^ 2 + 2 * k 1 * k 3 ^ 3 +
              6 * k 2 ^ 4 + 3 * k 2 ^ 3 * k 3 + k 2 ^ 2 * k 3 ^ 2 - k 2 * k 3 ^ 3) := by
        dsimp only [L, M, rkummerQuarticR45, rkummerDelta1R45, rkummerDelta2R45, rkummerDelta3R45]
        ring
      rw [h1009, zero_mul, sub_eq_zero] at hid2
      rw [← hid2, hk, hd0, hd1, hd2]
      ring
    have hL7 : L ^ 7 = 0 := by
      have hid3 :
          (211 * L * M ^ 2 - 382 * L ^ 2 * M + 85 * L ^ 3) *
            (M ^ 4 - 11 * L ^ 2 * M ^ 2 - 196 * L ^ 3 * M + 398 * L ^ 4) +
          (-211 * M ^ 3 - 191 * L * M ^ 2 - 252 * L ^ 2 * M - 310 * L ^ 3) *
            (L * M ^ 3 + 179 * L ^ 2 * M ^ 2 - 499 * L ^ 3 * M - 480 * L ^ 4) - L ^ 7 =
          (1009 : ZMod 1009) *
            (181 * L ^ 7 + 106 * L ^ 6 * M + 317 * L ^ 5 * M ^ 2 +
              113 * L ^ 4 * M ^ 3 + 68 * L ^ 3 * M ^ 4 - 38 * L ^ 2 * M ^ 5) := by
        ring
      rw [h1009, zero_mul, sub_eq_zero] at hid3
      rw [← hid3, hP, hQ]
      ring
    exact eq_zero_of_pow_eq_zero hL7
  · intro t hd1 hd4
    have hsq : (t - 163) ^ 2 = 0 := by
      have hid4 : (56 * t - 316) * rkummerDelta1R45 ![1, 651, 762, t] -
          224 * rkummerDelta4R45 ![1, 651, 762, t] - (t - 163) ^ 2 =
          (1009 : ZMod 1009) *
            (-110128 * t ^ 3 + 196037519 * t ^ 2 + 72921584230 * t - 11259487411097) := by
        dsimp only [rkummerDelta1R45, rkummerDelta4R45]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [h1009, zero_mul, sub_eq_zero] at hid4
      rw [← hid4, hd1, hd4]
      ring
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  · intro x hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hx
      have hdvd : 1009 ∣ 239 := (ZMod.natCast_eq_zero_iff 239 1009).mp (by simpa using hx.symm)
      omega
    have hflt : x ^ 1008 = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have hpow : x ^ 1008 = (239 : ZMod 1009) ^ 504 := by
      rw [show (1008 : ℕ) = 2 * 504 by norm_num, pow_mul, hx]
    have hval : (239 : ZMod 1009) ^ 504 = 1008 := by
      have h2 : (239 : ZMod 1009) ^ 2 = 617 := by
        have h : (239 : ZMod 1009) ^ 2 - 617 = (1009 : ZMod 1009) * 56 := by ring
        rw [h1009, zero_mul, sub_eq_zero] at h; exact h
      have h4 : (239 : ZMod 1009) ^ 4 = 296 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]
        have h : (617 : ZMod 1009) ^ 2 - 296 = (1009 : ZMod 1009) * 377 := by ring
        rw [h1009, zero_mul, sub_eq_zero] at h; exact h
      have h8 : (239 : ZMod 1009) ^ 8 = 842 := by
        rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, h4]
        have h : (296 : ZMod 1009) ^ 2 - 842 = (1009 : ZMod 1009) * 86 := by ring
        rw [h1009, zero_mul, sub_eq_zero] at h; exact h
      have h24 : (239 : ZMod 1009) ^ 24 = 81 := by
        rw [show (24 : ℕ) = 8 * 3 by norm_num, pow_mul, h8]
        have h : (842 : ZMod 1009) ^ 3 - 81 = (1009 : ZMod 1009) * 591623 := by ring
        rw [h1009, zero_mul, sub_eq_zero] at h; exact h
      have h72 : (239 : ZMod 1009) ^ 72 = 707 := by
        rw [show (72 : ℕ) = 24 * 3 by norm_num, pow_mul, h24]
        have h : (81 : ZMod 1009) ^ 3 - 707 = (1009 : ZMod 1009) * 526 := by ring
        rw [h1009, zero_mul, sub_eq_zero] at h; exact h
      have h144 : (239 : ZMod 1009) ^ 144 = 394 := by
        rw [show (144 : ℕ) = 72 * 2 by norm_num, pow_mul, h72]
        have h : (707 : ZMod 1009) ^ 2 - 394 = (1009 : ZMod 1009) * 495 := by ring
        rw [h1009, zero_mul, sub_eq_zero] at h; exact h
      have h288 : (239 : ZMod 1009) ^ 288 = 859 := by
        rw [show (288 : ℕ) = 144 * 2 by norm_num, pow_mul, h144]
        have h : (394 : ZMod 1009) ^ 2 - 859 = (1009 : ZMod 1009) * 153 := by ring
        rw [h1009, zero_mul, sub_eq_zero] at h; exact h
      rw [show (504 : ℕ) = 72 + 144 + 288 by norm_num, pow_add, pow_add, h72, h144, h288]
      have h : (707 : ZMod 1009) * 394 * 859 - 1008 = (1009 : ZMod 1009) * 237146 := by ring
      rw [h1009, zero_mul, sub_eq_zero] at h; exact h
    rw [hpow, hval] at hflt
    have h1007 : ((1007 : ℕ) : ZMod 1009) = 0 := by
      have : (1008 : ZMod 1009) - 1 = 0 := sub_eq_zero.mpr hflt
      rw [show ((1007 : ℕ) : ZMod 1009) = (1008 : ZMod 1009) - 1 by norm_num]
      exact this
    have hdvd : 1009 ∣ 1007 := (ZMod.natCast_eq_zero_iff 1007 1009).mp h1007
    omega

end SingmastersConjecture
