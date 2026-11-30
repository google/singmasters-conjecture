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
public import SingmastersConjecture.FourFive.KummerFastDefs
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Defs
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Box8Classification
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Box8Double2Lower
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.BasisPairDouble4Bits
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.RegulatorDetBound

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_finite_certificates :
    (∀ k : Fin 4 → ℤ, IsPrimTuple45 k → rkummerInfNorm45 k ≤ 8 →
      rkummerQuartic45 k = 0 → k ≠ ![0, 0, 0, 1] → k ≠ -![0, 0, 0, 1] →
      162789 ≤ rkummerInfNorm45 (rkummerPrimDouble45^[2] k)) ∧
    ((13 : ℝ) / 20 ≤ (Real.log 162789 - Real.log 96 / 3) / 16) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.IsSymm →
      (∀ i : Fin 4,
        (rkummerTupleHeight45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 i)) -
          Real.log 96 / 3) / 256 ≤ M i i ∧
        M i i ≤
          (rkummerTupleHeight45 (rkummerPrimDouble45^[4] (rkummerBasisTuple45 i)) +
            Real.log 9788 / 3) / 256) →
      (∀ i j : Fin 4, i < j →
        (rkummerTupleHeight45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 i j)) -
          Real.log 96 / 3) / 256 ≤ M i i + 2 * M i j + M j j ∧
        M i i + 2 * M i j + M j j ≤
          (rkummerTupleHeight45 (rkummerPrimDouble45^[4] (rkummerPairTuple45 i j)) +
            Real.log 9788 / 3) / 256) →
      M.det ≤ (17 : ℝ) / 50) :=
by
  refine ⟨?_, ?_, ?_⟩
  · have hdelta_neg : ∀ k : Fin 4 → ℤ, rkummerDelta45 (-k) = rkummerDelta45 k := by
      intro k
      have h1 : rkummerDelta1_45 (-k) = rkummerDelta1_45 k := by
        simp only [rkummerDelta1_45, Pi.neg_apply]; ring
      have h2 : rkummerDelta2_45 (-k) = rkummerDelta2_45 k := by
        simp only [rkummerDelta2_45, Pi.neg_apply]; ring
      have h3 : rkummerDelta3_45 (-k) = rkummerDelta3_45 k := by
        simp only [rkummerDelta3_45, Pi.neg_apply]; ring
      have h4 : rkummerDelta4_45 (-k) = rkummerDelta4_45 k := by
        simp only [rkummerDelta4_45, Pi.neg_apply]; ring
      simp only [rkummerDelta45, h1, h2, h3, h4]
    have hprim_neg : ∀ k : Fin 4 → ℤ, rkummerPrimDouble45 (-k) = rkummerPrimDouble45 k := by
      intro k
      simp only [rkummerPrimDouble45, hdelta_neg]
    have hprim2_neg : ∀ k : Fin 4 → ℤ,
        rkummerPrimDouble45^[2] (-k) = rkummerPrimDouble45^[2] k := by
      intro k
      rw [show (2 : ℕ) = 1 + 1 from rfl]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hprim_neg]
    intro k hprim hnorm hq hne1 hne2
    rcases j45_kummer_box8_classification k hprim hnorm hq hne1 hne2 with ⟨t, ht, hkt | hkt⟩
    · rw [hkt]
      exact j45_kummer_box8_double2_lower_bound t ht
    · rw [hkt, hprim2_neg]
      exact j45_kummer_box8_double2_lower_bound t ht
  · have he1 : Real.exp 1 < (68 : ℝ) / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he31 : (Real.exp 1) ^ (31 : ℕ) < ((68 : ℝ) / 25) ^ (31 : ℕ) :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have he15 : Real.exp ((1 : ℝ) / 5) ≤ (5 : ℝ) / 4 := by
      have h45 : (4 : ℝ) / 5 ≤ (Real.exp ((1 : ℝ) / 5))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-((1 : ℝ) / 5))]
      have hmul : (4 : ℝ) / 5 * Real.exp ((1 : ℝ) / 5) ≤ 1 := by
        calc (4 : ℝ) / 5 * Real.exp ((1 : ℝ) / 5)
            ≤ (Real.exp ((1 : ℝ) / 5))⁻¹ * Real.exp ((1 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_right h45 (Real.exp_pos _).le
          _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
      linarith only [hmul]
    have hexp_eq : Real.exp ((156 : ℝ) / 5) =
        (Real.exp 1) ^ (31 : ℕ) * Real.exp ((1 : ℝ) / 5) := by
      rw [show (156 : ℝ) / 5 = ((31 : ℕ) : ℝ) * 1 + (1 : ℝ) / 5 by norm_num,
        Real.exp_add, Real.exp_nat_mul]
    have hexp_lt : Real.exp ((156 : ℝ) / 5) < (162789 : ℝ) ^ (3 : ℕ) / 96 := by
      calc Real.exp ((156 : ℝ) / 5)
          = (Real.exp 1) ^ (31 : ℕ) * Real.exp ((1 : ℝ) / 5) := hexp_eq
        _ ≤ (Real.exp 1) ^ (31 : ℕ) * ((5 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left he15 (by positivity)
        _ < ((68 : ℝ) / 25) ^ (31 : ℕ) * ((5 : ℝ) / 4) :=
            mul_lt_mul_of_pos_right he31 (by norm_num)
        _ < (162789 : ℝ) ^ (3 : ℕ) / 96 := by norm_num
    have hlog_lt : (156 : ℝ) / 5 < Real.log ((162789 : ℝ) ^ (3 : ℕ) / 96) := by
      rw [← Real.log_exp ((156 : ℝ) / 5)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hlog_eq : Real.log ((162789 : ℝ) ^ (3 : ℕ) / 96) =
        3 * Real.log 162789 - Real.log 96 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    linarith only [hlog_lt, hlog_eq]
  · intro M hMsymm hdiag hpair
    have hlog2_lo : (693 : ℝ) / 1000 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog2_hi : Real.log 2 < (694 : ℝ) / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog96 : Real.log 96 ≤ 7 * Real.log 2 := by
      calc Real.log (96 : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 7 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog9788 : Real.log 9788 ≤ 14 * Real.log 2 := by
      calc Real.log (9788 : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (14 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hbit_to_centered : ∀ (k : Fin 4 → ℤ) (b b1 : ℕ) (S s0 : ℝ),
        b1 = b + 1 →
        3 ≤ b →
        2 ^ b ≤ rkummerInfNorm45 k ∧ rkummerInfNorm45 k ≤ 2 ^ b1 →
        (rkummerTupleHeight45 k - Real.log 96 / 3) / 256 ≤ S ∧
          S ≤ (rkummerTupleHeight45 k + Real.log 9788 / 3) / 256 →
        s0 - (2 : ℝ) / 125 ≤ ((b : ℝ) - 7 / 3) * ((693 : ℝ) / 1000) / 256 →
        ((b : ℝ) + 17 / 3) * ((694 : ℝ) / 1000) / 256 ≤ s0 + (2 : ℝ) / 125 →
        |S - s0| ≤ (2 : ℝ) / 125 := by
      intro k b b1 S s0 hb1 hb ⟨hNlo, hNhi⟩ ⟨hSlo, hShi⟩ hrat_lo hrat_hi
      subst hb1
      set N : ℕ := rkummerInfNorm45 k
      dsimp only [rkummerTupleHeight45] at hSlo hShi
      have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
      have hNlo' : (2 : ℝ) ^ b ≤ (N : ℝ) := by exact_mod_cast hNlo
      have hNhi' : (N : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hNhi
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le h2b_pos hNlo'
      have hlogN_lo : (b : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        calc (b : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ b) := by rw [Real.log_pow]
          _ ≤ Real.log (N : ℝ) := Real.log_le_log h2b_pos hNlo'
      have hlogN_hi : Real.log (N : ℝ) ≤ ((b : ℝ) + 1) * Real.log 2 := by
        calc Real.log (N : ℝ)
            ≤ Real.log ((2 : ℝ) ^ (b + 1)) := Real.log_le_log hN_pos hNhi'
          _ = ((b : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have hb_r : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hlo_step : ((b : ℝ) - 7 / 3) * ((693 : ℝ) / 1000) ≤ ((b : ℝ) - 7 / 3) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_lo.le (by linarith only [hb_r])
      have hhi_step : ((b : ℝ) + 17 / 3) * Real.log 2 ≤ ((b : ℝ) + 17 / 3) * ((694 : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_left hlog2_hi.le (by linarith only [hb_r])
      rw [abs_le]
      constructor <;>
        linarith only [hSlo, hShi, hlogN_lo, hlogN_hi, hlog96, hlog9788,
          hlo_step, hhi_step, hrat_lo, hrat_hi]
    rcases j45_kummer_basis_pair_double4_bit_bounds with
      ⟨hb0, hb1, hb2, hb3, hp01, hp02, hp03, hp12, hp13, hp23⟩
    refine j45_regulator_det_centered_bound M hMsymm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hbit_to_centered _ 494 495 _ _ rfl (by norm_num) hb0 (hdiag 0) (by norm_num)
        (by norm_num)
    · exact hbit_to_centered _ 324 325 _ _ rfl (by norm_num) hb1 (hdiag 1) (by norm_num)
        (by norm_num)
    · exact hbit_to_centered _ 282 283 _ _ rfl (by norm_num) hb2 (hdiag 2) (by norm_num)
        (by norm_num)
    · exact hbit_to_centered _ 286 287 _ _ rfl (by norm_num) hb3 (hdiag 3) (by norm_num)
        (by norm_num)
    · exact hbit_to_centered _ 677 678 _ _ rfl (by norm_num) hp01 (hpair 0 1 (by decide))
        (by norm_num) (by norm_num)
    · exact hbit_to_centered _ 677 678 _ _ rfl (by norm_num) hp02 (hpair 0 2 (by decide))
        (by norm_num) (by norm_num)
    · exact hbit_to_centered _ 380 381 _ _ rfl (by norm_num) hp03 (hpair 0 3 (by decide))
        (by norm_num) (by norm_num)
    · exact hbit_to_centered _ 457 458 _ _ rfl (by norm_num) hp12 (hpair 1 2 (by decide))
        (by norm_num) (by norm_num)
    · exact hbit_to_centered _ 658 659 _ _ rfl (by norm_num) hp13 (hpair 1 3 (by decide))
        (by norm_num) (by norm_num)
    · exact hbit_to_centered _ 299 300 _ _ rfl (by norm_num) hp23 (hpair 2 3 (by decide))
        (by norm_num) (by norm_num)

end SingmastersConjecture
