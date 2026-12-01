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
public import SingmastersConjecture.Outer.Basic
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
namespace SingmastersConjecture
private lemma one_le_log_of_eight_pow_eight_le {L : ℝ} (hL : (8 : ℝ) ^ (8 : ℕ) ≤ L) :
    1 ≤ Real.log L := by
  have : Real.exp 1 ≤ L := by
    linarith [Real.exp_one_lt_three, show (3 : ℝ) ≤ (8 : ℝ) ^ (8 : ℕ) by norm_num]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
private lemma log_rpow_le_sqrt {L α : ℝ} (hL : (8 : ℝ) ^ (8 : ℕ) ≤ L)
    (hα : α ≤ (3 : ℝ) / 2) : (Real.log L) ^ α ≤ L ^ ((1 : ℝ) / 2) := by
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hlg1 := one_le_log_of_eight_pow_eight_le hL
  have hq : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
    have h := Real.add_one_le_exp (Real.log (L ^ ((1 : ℝ) / 4)))
    rw [Real.exp_log (Real.rpow_pos_of_pos hLp _), Real.log_rpow hLp] at h; linarith
  have h4 : (4 * L ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) = 8 * L ^ ((3 : ℝ) / 8) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLp.le,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h8 : (8 : ℝ) ≤ L ^ ((1 : ℝ) / 8) := by
    have hr := Real.rpow_le_rpow (by norm_num) hL (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast 8 8, ← Real.rpow_mul (by norm_num),
      show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at hr
  calc (Real.log L) ^ α ≤ (Real.log L) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hlg1 hα
    _ ≤ 8 * L ^ ((3 : ℝ) / 8) := (Real.rpow_le_rpow (by linarith) hq (by norm_num)).trans_eq h4
    _ ≤ L ^ ((1 : ℝ) / 8) * L ^ ((3 : ℝ) / 8) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = L ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hLp]; norm_num
theorem outerLeftSet_snd_le_const_mul_log_div_loglog_rpow {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 3) :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t → ∀ p ∈ outerLeftSet ε t,
      (p.2 : ℝ) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3 + ε)⁻¹ + 1) *
        (Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ (((2 : ℝ) / 3 + ε)⁻¹)) := by
  set α : ℝ := ((2 : ℝ) / 3 + ε)⁻¹ with hα_def
  have hden : (0 : ℝ) < 2 / 3 + ε := by linarith
  have hα_gt1 : 1 < α := by rw [hα_def, inv_eq_one_div, lt_div_iff₀ hden]; linarith
  have hα_lt : α < (3 : ℝ) / 2 := by rw [hα_def, inv_eq_one_div, div_lt_iff₀ hden]; linarith
  have hα_pos : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  set C₀ : ℝ := (2 : ℝ) ^ (α + 1)
  have hC₀_ge1 : (1 : ℝ) ≤ C₀ := Real.one_le_rpow (by norm_num) (by linarith)
  set L₀ : ℝ := max ((8 : ℝ) ^ (8 : ℕ)) (Real.exp (2 * (2 : ℝ) ^ (α - 1)⁻¹))
  refine ⟨max 3 (⌈Real.exp L₀⌉₊ + 1), le_max_left _ _,
    fun t ht ⟨n, m⟩ ⟨hch, hm2, houter, h2m⟩ => ?_⟩
  dsimp only at hch hm2 houter h2m ⊢
  have hexp_le : Real.exp L₀ ≤ t := (Nat.le_ceil _).trans
    (by exact_mod_cast (by have := (le_max_right 3 _).trans ht; omega : ⌈Real.exp L₀⌉₊ ≤ t))
  have hL₀ : L₀ ≤ Real.log (t : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  set L : ℝ := Real.log (t : ℝ); have hL8 : (8 : ℝ) ^ (8 : ℕ) ≤ L := (le_max_left _ _).trans hL₀
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL8
  have hLLp : 0 < Real.log L := lt_of_lt_of_le zero_lt_one (one_le_log_of_eight_pow_eight_le hL8)
  have hLLr : 0 < (Real.log L) ^ α := Real.rpow_pos_of_pos hLLp α
  have hLL_lb : 2 * (2 : ℝ) ^ (α - 1)⁻¹ ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hL₀)
  rcases le_or_gt (m : ℝ) (L ^ ((1 : ℝ) / 2)) with hm_sm | hm_lg
  · have hsq : L ^ ((1 : ℝ) / 2) ≤ L / (Real.log L) ^ α := by
      rw [le_div_iff₀ hLLr]
      calc L ^ ((1 : ℝ) / 2) * (Real.log L) ^ α
          ≤ L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (log_rpow_le_sqrt hL8 hα_lt.le) (by positivity)
        _ = L := by rw [← Real.rpow_add hLp]; norm_num
    exact (hm_sm.trans hsq).trans
      (by simpa using mul_le_mul_of_nonneg_right hC₀_ge1 (div_nonneg hLp.le hLLr.le))
  · have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogm_p : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hhalf_LL : Real.log L / 2 < Real.log (m : ℝ) := by
      have h := Real.log_lt_log (Real.rpow_pos_of_pos hLp _) hm_lg
      rw [Real.log_rpow hLp] at h; linarith
    have h2_le : (2 : ℝ) ≤ (Real.log (m : ℝ)) ^ (α - 1) := by
      have hr := Real.rpow_le_rpow (by positivity)
        (by linarith : (2 : ℝ) ^ (α - 1)⁻¹ ≤ Real.log (m : ℝ)) hα1.le
      rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα1.ne', Real.rpow_one] at hr
    have h2logm : 2 * Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ α :=
      (mul_le_mul_of_nonneg_right h2_le hlogm_p.le).trans_eq
        (by rw [← Real.rpow_add_one hlogm_p.ne', sub_add_cancel])
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) ^ α⁻¹ := by
      simpa only [Real.log_exp, hα_def, inv_inv] using Real.log_le_log hmp houter.le
    have hlogm_rpow : (Real.log (m : ℝ)) ^ α ≤ Real.log (n : ℝ) := by
      have hr := Real.rpow_le_rpow hlogm_p.le hlogm_le hα_pos.le
      rwa [← Real.rpow_mul hlogn_nn, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at hr
    have hmlog : (m : ℝ) * (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ L := by
      simpa only [Real.log_pow, Real.log_div hnp.ne' hmp.ne'] using
        Real.log_le_log (by positivity) (hch ▸ div_pow_le_choose (by omega) : ((n : ℝ) / m) ^ m ≤ t)
    have hcoeff : ((Real.log L / 2) ^ α) / 2 = (Real.log L) ^ α / C₀ := by
      rw [Real.div_rpow hLLp.le (by norm_num), div_div]
      simp only [C₀, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have hprod : (m : ℝ) * ((Real.log L) ^ α / C₀) ≤ L := by
      rw [← hcoeff]; refine (mul_le_mul_of_nonneg_left ?_ hmp.le).trans hmlog
      have hr := Real.rpow_le_rpow (by linarith) hhalf_LL.le hα_pos.le; linarith
    have hC₀p : 0 < C₀ := by linarith
    exact ((le_div_iff₀ (div_pos hLLr hC₀p)).mpr hprod).trans_eq (by field_simp)
theorem outerLeftCount_le_const_mul_log_div_loglog_rpow {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 3) :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (outerLeftCount ε t : ℝ) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3 + ε)⁻¹ + 1) *
        (Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ (((2 : ℝ) / 3 + ε)⁻¹)) := by
  obtain ⟨T, hT3, hT⟩ := outerLeftSet_snd_le_const_mul_log_div_loglog_rpow hε0 hε1
  refine ⟨T, hT3, fun t ht => ?_⟩
  have hlg : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le (hT3.trans ht)
  have hB_nn : 0 ≤ (2 : ℝ) ^ (((2 : ℝ) / 3 + ε)⁻¹ + 1) *
      (Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ (((2 : ℝ) / 3 + ε)⁻¹)) :=
    mul_nonneg (by positivity) (div_nonneg (by linarith) (Real.rpow_nonneg (Real.log_pos hlg).le _))
  exact (Nat.cast_le.mpr (ncard_le_of_subset_leftHalfSet_of_snd_le (by omega)
    (outerLeftSet_subset_leftHalfSet ε t) fun p hp => Nat.le_floor (hT t ht p hp))).trans
    (Nat.floor_le hB_nn)
theorem multiplicity_le_const_mul_log_div_loglog_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (N t : ℝ) ≤ C * (Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ)) := by
  set δ' : ℝ := min δ (1 / 4)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < (1 : ℝ) / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _; set α : ℝ := (3 : ℝ) / 2 - δ' with hα_def
  have hα_gt1 : 1 < α := by linarith
  have hα_pos : 0 < α := by linarith
  set ε : ℝ := α⁻¹ - (2 : ℝ) / 3 with hε_def
  have hε0 : 0 < ε := by
    have : (2 : ℝ) / 3 < α⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hα_pos]; linarith
    linarith
  have hε_lt : ε < (1 : ℝ) / 3 := by
    have : α⁻¹ < 1 := by rw [inv_eq_one_div, div_lt_one hα_pos]; exact hα_gt1
    linarith
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outer ε hε0 (by linarith)
  obtain ⟨T₂, hT₂_3, hT₂⟩ := outerLeftCount_le_const_mul_log_div_loglog_rpow hε0 hε_lt
  set C₀ : ℝ := (2 : ℝ) ^ (α + 1)
  have hC₀p : 0 < C₀ := by positivity
  set T₃ : ℕ := ⌈Real.exp ((8 : ℝ) ^ (8 : ℕ))⌉₊ + 1
  refine ⟨6 + 2 * C₀, by linarith, max (max T₁ T₂) T₃,
    hT₂_3.trans ((le_max_right _ _).trans (le_max_left _ _)), fun t ht => ?_⟩
  have hN : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount ε t : ℝ) := by
    exact_mod_cast hT₁ t (((le_max_left _ _).trans (le_max_left _ _)).trans ht)
  have hO := hT₂ t (((le_max_right _ _).trans (le_max_left _ _)).trans ht)
  rw [show ((2 : ℝ) / 3 + ε)⁻¹ = α by rw [show (2 : ℝ) / 3 + ε = α⁻¹ by linarith, inv_inv]] at hO
  have hexp_le : Real.exp ((8 : ℝ) ^ (8 : ℕ)) ≤ t := (Nat.le_ceil _).trans
    (by exact_mod_cast (by have := (le_max_right _ _).trans ht; dsimp only [T₃] at this; omega :
      ⌈Real.exp ((8 : ℝ) ^ (8 : ℕ))⌉₊ ≤ t))
  set L : ℝ := Real.log (t : ℝ)
  have hL8 : (8 : ℝ) ^ (8 : ℕ) ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL8
  have hLL1 : 1 ≤ Real.log L := one_le_log_of_eight_pow_eight_le hL8
  have hLLp : 0 < Real.log L := by linarith
  have hLLr : 0 < (Real.log L) ^ α := Real.rpow_pos_of_pos hLLp α
  have h1_div : (1 : ℝ) ≤ L / (Real.log L) ^ α := by
    rw [le_div_iff₀ hLLr, one_mul]
    calc (Real.log L) ^ α ≤ L ^ ((1 : ℝ) / 2) := log_rpow_le_sqrt hL8 (by linarith)
      _ ≤ L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) := by
          simpa using mul_le_mul_of_nonneg_right
            (Real.one_le_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by positivity)
      _ = L := by rw [← Real.rpow_add hLp]; norm_num
  have hdiv_le : L / (Real.log L) ^ α ≤ L / (Real.log L) ^ ((3 : ℝ) / 2 - δ) :=
    div_le_div_of_nonneg_left hLp.le (Real.rpow_pos_of_pos hLLp _)
      (Real.rpow_le_rpow_of_exponent_le hLL1 (by linarith))
  calc (N t : ℝ) ≤ (6 + 2 * C₀) * (L / (Real.log L) ^ α) := by linarith
    _ ≤ (6 + 2 * C₀) * (L / (Real.log L) ^ ((3 : ℝ) / 2 - δ)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by linarith)
theorem multiplicity_isBigO_log_div_loglog_rpow (δ : ℝ) (hδ : 0 < δ) :
    (fun t : ℕ => (N t : ℝ)) =O[Filter.atTop]
      (fun t : ℕ => Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ)) := by
  obtain ⟨C, _, T, hT3, hT⟩ := multiplicity_le_const_mul_log_div_loglog_rpow δ hδ
  rw [Asymptotics.isBigO_iff]; refine ⟨C, Filter.eventually_atTop.mpr ⟨T, fun t ht => ?_⟩⟩
  have hL1 : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le (hT3.trans ht)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
    (div_nonneg (by linarith) (Real.rpow_nonneg (Real.log_pos hL1).le _))]
  exact hT t ht
end SingmastersConjecture
