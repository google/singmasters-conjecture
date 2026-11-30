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

/-!
# Unconditional Global Multiplicity Bound from MRSTT (H5)

This module proves the unconditional asymptotic bound

`N(t) = O(log t / (log log t)^(3 / 2 - δ))`

for every `δ > 0`, derived directly from the unconditional master outer-region bound
`multiplicity_le_six_add_two_mul_outer` in `SingmastersConjecture.Outer.Basic` (which rests on
the verified MRSTT Theorem 1.3). This improves on Abbott–Erdős–Hanson (1974),
`O(log t / log log t)`.

Both the `Asymptotics.IsBigO` form (`multiplicity_isBigO_log_div_loglog_rpow`) and the explicit
non-asymptotic threshold form (`multiplicity_le_const_mul_log_div_loglog_rpow`, with `T ≥ 3`
guaranteeing `Real.log (Real.log t) > 0`) are exported unconditionally.
-/

@[expose] public section

namespace SingmastersConjecture

/-! ## Elementary Logarithmic Helpers -/

private lemma log_le_self_of_pos {u : ℝ} (hu : 0 < u) : Real.log u ≤ u := by
  have h := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu] at h
  linarith

private lemma log_le_four_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have h := log_le_self_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / 4))
  rw [Real.log_rpow hx] at h
  linarith

private lemma one_le_log_of_eight_pow_eight_le {L : ℝ} (hL : (8 : ℝ) ^ (8 : ℕ) ≤ L) :
    1 ≤ Real.log L := by
  have hexp : Real.exp 1 ≤ L := by
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h8 : (3 : ℝ) ≤ (8 : ℝ) ^ (8 : ℕ) := by norm_num
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private lemma log_rpow_le_sqrt {L α : ℝ} (hL : (8 : ℝ) ^ (8 : ℕ) ≤ L)
    (hα : α ≤ (3 : ℝ) / 2) : (Real.log L) ^ α ≤ L ^ ((1 : ℝ) / 2) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hlog_ge1 : 1 ≤ Real.log L := one_le_log_of_eight_pow_eight_le hL
  have h1 : (Real.log L) ^ α ≤ (Real.log L) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 hα
  have h2 : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := log_le_four_mul_rpow_quarter hL_pos
  have h3 : (Real.log L) ^ ((3 : ℝ) / 2) ≤ (4 * L ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by linarith) h2 (by norm_num)
  have h4 : (4 * L ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) = 8 * L ^ ((3 : ℝ) / 8) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hL_pos.le]
    have h4pow : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hexp : ((1 : ℝ) / 4) * ((3 : ℝ) / 2) = (3 : ℝ) / 8 := by norm_num
    rw [h4pow, hexp]
  have h8 : (8 : ℝ) ≤ L ^ ((1 : ℝ) / 8) := by
    have hr := Real.rpow_le_rpow (by norm_num) hL (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 8)
    rw [← Real.rpow_natCast (8 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at hr
    have hexp : ((8 : ℕ) : ℝ) * ((1 : ℝ) / 8) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at hr
  have h5 : 8 * L ^ ((3 : ℝ) / 8) ≤ L ^ ((1 : ℝ) / 2) := by
    calc (8 : ℝ) * L ^ ((3 : ℝ) / 8)
        ≤ L ^ ((1 : ℝ) / 8) * L ^ ((3 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hL_pos.le _)
      _ = L ^ (((1 : ℝ) / 8) + ((3 : ℝ) / 8)) := (Real.rpow_add hL_pos _ _).symm
      _ = L ^ ((1 : ℝ) / 2) := by norm_num
  exact h1.trans (h3.trans (h4.trans_le h5))

/-! ## Outer Column & Outer Count Bounds -/

/-- Uniform upper bound on the column coordinate `m` of every outer left-half solution
`(n, m) ∈ outerLeftSet ε t` when `0 < ε < 1 / 3` (exponent `α = (2 / 3 + ε)⁻¹ ∈ (1, 3 / 2)`). -/
theorem outerLeftSet_snd_le_const_mul_log_div_loglog_rpow {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 3) :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      ∀ p ∈ outerLeftSet ε t,
        (p.2 : ℝ) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3 + ε)⁻¹ + 1) *
          (Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ (((2 : ℝ) / 3 + ε)⁻¹)) := by
  set α : ℝ := ((2 : ℝ) / 3 + ε)⁻¹
  have hden_pos : (0 : ℝ) < (2 : ℝ) / 3 + ε := by linarith
  have hden_lt1 : (2 : ℝ) / 3 + ε < 1 := by linarith
  have hα_gt1 : 1 < α := by
    dsimp only [α]
    rw [inv_eq_one_div, lt_div_iff₀ hden_pos]
    linarith
  have hα_lt : α < (3 : ℝ) / 2 := by
    dsimp only [α]
    rw [inv_eq_one_div, div_lt_iff₀ hden_pos]
    linarith
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  set C₀ : ℝ := (2 : ℝ) ^ (α + 1)
  have hC₀_ge1 : (1 : ℝ) ≤ C₀ := Real.one_le_rpow (by norm_num) (by linarith)
  have hC₀_pos : 0 < C₀ := by linarith
  set L₀ : ℝ := max ((8 : ℝ) ^ (8 : ℕ)) (Real.exp (2 * (2 : ℝ) ^ (α - 1)⁻¹))
  refine ⟨max 3 (⌈Real.exp L₀⌉₊ + 1), le_max_left _ _, fun t ht p hp => ?_⟩
  rcases p with ⟨n, m⟩
  rcases hp with ⟨hch, hm2, houter, h2m⟩
  dsimp only at hch hm2 houter h2m ⊢
  have hexp_le : Real.exp L₀ ≤ (t : ℝ) := by
    have hceil : ⌈Real.exp L₀⌉₊ ≤ t := by
      have := le_trans (le_max_right _ _) ht
      omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hL₀_le : L₀ ≤ Real.log (t : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hexp_le
  set L : ℝ := Real.log (t : ℝ)
  have hL8 : (8 : ℝ) ^ (8 : ℕ) ≤ L := le_trans (le_max_left _ _) hL₀_le
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL8
  have hLL_ge1 : 1 ≤ Real.log L := one_le_log_of_eight_pow_eight_le hL8
  have hLL_pos : 0 < Real.log L := by linarith
  have hLL_rpow_pos : 0 < (Real.log L) ^ α := Real.rpow_pos_of_pos hLL_pos α
  have hL_exp : Real.exp (2 * (2 : ℝ) ^ (α - 1)⁻¹) ≤ L := le_trans (le_max_right _ _) hL₀_le
  have hLL_lb : 2 * (2 : ℝ) ^ (α - 1)⁻¹ ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL_exp
  rcases le_or_gt (m : ℝ) (L ^ ((1 : ℝ) / 2)) with hm_small | hm_large
  · have hLL_le_sqrt : (Real.log L) ^ α ≤ L ^ ((1 : ℝ) / 2) := log_rpow_le_sqrt hL8 hα_lt.le
    have hsqrt_le : L ^ ((1 : ℝ) / 2) ≤ L / (Real.log L) ^ α := by
      rw [le_div_iff₀ hLL_rpow_pos]
      calc L ^ ((1 : ℝ) / 2) * (Real.log L) ^ α
          ≤ L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hLL_le_sqrt (Real.rpow_nonneg hL_pos.le _)
        _ = L ^ (((1 : ℝ) / 2) + ((1 : ℝ) / 2)) := (Real.rpow_add hL_pos _ _).symm
        _ = L := by norm_num
    have hdiv_nn : 0 ≤ L / (Real.log L) ^ α := div_nonneg hL_pos.le hLL_rpow_pos.le
    calc (m : ℝ) ≤ L ^ ((1 : ℝ) / 2) := hm_small
      _ ≤ L / (Real.log L) ^ α := hsqrt_le
      _ ≤ C₀ * (L / (Real.log L) ^ α) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hC₀_ge1 hdiv_nn
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hhalf_LL : Real.log L / 2 < Real.log (m : ℝ) := by
      have h := Real.log_lt_log (Real.rpow_pos_of_pos hL_pos _) hm_large
      rw [Real.log_rpow hL_pos] at h
      linarith
    have h2pow_le : (2 : ℝ) ^ (α - 1)⁻¹ ≤ Real.log (m : ℝ) := by linarith
    have h2_le_rpow : (2 : ℝ) ≤ (Real.log (m : ℝ)) ^ (α - 1) := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow_le hα1_pos.le
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα1_pos.ne', Real.rpow_one] at hr
      exact hr
    have h2logm : 2 * Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ α := by
      calc 2 * Real.log (m : ℝ)
          ≤ (Real.log (m : ℝ)) ^ (α - 1) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_right h2_le_rpow hlogm_pos.le
        _ = (Real.log (m : ℝ)) ^ (α - 1) * (Real.log (m : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.log (m : ℝ)) ^ ((α - 1) + 1) := (Real.rpow_add hlogm_pos _ _).symm
        _ = (Real.log (m : ℝ)) ^ α := by ring_nf
    have hlogm_le_outer : Real.log (m : ℝ) ≤ Real.log (n : ℝ) ^ α⁻¹ := by
      have h := Real.log_le_log hm_pos houter.le
      rw [Real.log_exp] at h
      have hinv : (2 : ℝ) / 3 + ε = α⁻¹ := (inv_inv ((2 : ℝ) / 3 + ε)).symm
      rwa [hinv] at h
    have hlogm_rpow_le : (Real.log (m : ℝ)) ^ α ≤ Real.log (n : ℝ) := by
      have hr := Real.rpow_le_rpow hlogm_pos.le hlogm_le_outer hα_pos.le
      rwa [← Real.rpow_mul hlogn_nn, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at hr
    have hsub_ge : Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by linarith
    have hdiv_pow : ((n : ℝ) / (m : ℝ)) ^ m ≤ (t : ℝ) := by
      rw [← hch]
      exact div_pow_le_choose (by omega)
    have hmlog : (m : ℝ) * (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ L := by
      have h := Real.log_le_log (pow_pos (div_pos hn_pos hm_pos) m) hdiv_pow
      rw [Real.log_pow, Real.log_div hn_pos.ne' hm_pos.ne'] at h
      exact h
    have hhalf_rpow : (Real.log L / 2) ^ α ≤ (Real.log (m : ℝ)) ^ α :=
      Real.rpow_le_rpow (by linarith) hhalf_LL.le hα_pos.le
    have hcoeff : ((Real.log L / 2) ^ α) / 2 = (Real.log L) ^ α / C₀ := by
      rw [Real.div_rpow hLL_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_div]
      have hC : (2 : ℝ) ^ α * 2 = C₀ := by
        dsimp only [C₀]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [hC]
    have hprod : (m : ℝ) * ((Real.log L) ^ α / C₀) ≤ L := by
      calc (m : ℝ) * ((Real.log L) ^ α / C₀)
          = (m : ℝ) * (((Real.log L / 2) ^ α) / 2) := by rw [← hcoeff]
        _ ≤ (m : ℝ) * ((Real.log (m : ℝ)) ^ α / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhalf_rpow (by norm_num))
              hm_pos.le
        _ ≤ (m : ℝ) * (Real.log (n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogm_rpow_le (by norm_num))
              hm_pos.le
        _ ≤ (m : ℝ) * (Real.log (n : ℝ) - Real.log (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hsub_ge hm_pos.le
        _ ≤ L := hmlog
    have hres : (m : ℝ) ≤ L / ((Real.log L) ^ α / C₀) :=
      (le_div_iff₀ (div_pos hLL_rpow_pos hC₀_pos)).mpr hprod
    calc (m : ℝ) ≤ L / ((Real.log L) ^ α / C₀) := hres
      _ = C₀ * (L / (Real.log L) ^ α) := by field_simp

/-- Unconditional upper bound on `outerLeftCount ε t` for any `0 < ε < 1 / 3`. -/
theorem outerLeftCount_le_const_mul_log_div_loglog_rpow {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 3) :
    ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (outerLeftCount ε t : ℝ) ≤ (2 : ℝ) ^ (((2 : ℝ) / 3 + ε)⁻¹ + 1) *
        (Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ (((2 : ℝ) / 3 + ε)⁻¹)) := by
  obtain ⟨T, hT3, hT⟩ := outerLeftSet_snd_le_const_mul_log_div_loglog_rpow hε0 hε1
  refine ⟨T, hT3, fun t ht => ?_⟩
  set B : ℝ := (2 : ℝ) ^ (((2 : ℝ) / 3 + ε)⁻¹ + 1) *
    (Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ (((2 : ℝ) / 3 + ε)⁻¹))
  have ht3 : 3 ≤ t := le_trans hT3 ht
  have hlog_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le ht3
  have hLL_pos : 0 < Real.log (Real.log (t : ℝ)) := Real.log_pos hlog_gt1
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ (2 : ℝ) ^ (((2 : ℝ) / 3 + ε)⁻¹ + 1) := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ Real.log (t : ℝ) := by linarith
    have h3 : 0 ≤ (Real.log (Real.log (t : ℝ))) ^ (((2 : ℝ) / 3 + ε)⁻¹) :=
      Real.rpow_nonneg hLL_pos.le _
    exact mul_nonneg h1 (div_nonneg h2 h3)
  have hcard : outerLeftCount ε t ≤ ⌊B⌋₊ :=
    ncard_le_of_subset_leftHalfSet_of_snd_le (by omega) (outerLeftSet_subset_leftHalfSet ε t)
      fun p hp => Nat.le_floor (hT t ht p hp)
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hB_nn)

/-! ## Unconditional Global Multiplicity Bounds (H5) -/

private theorem multiplicity_le_const_mul_log_div_loglog_rpow_of_lt_half {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (N t : ℝ) ≤ C * (Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ)) := by
  set α : ℝ := (3 : ℝ) / 2 - δ
  have hα_gt1 : 1 < α := by dsimp only [α]; linarith
  have hα_lt : α < (3 : ℝ) / 2 := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  set ε : ℝ := α⁻¹ - (2 : ℝ) / 3
  have hε0 : 0 < ε := by
    dsimp only [ε]
    have : (2 : ℝ) / 3 < α⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hα_pos]
      linarith
    linarith
  have hε_lt_third : ε < (1 : ℝ) / 3 := by
    dsimp only [ε]
    have : α⁻¹ < 1 := by
      rw [inv_eq_one_div, div_lt_one hα_pos]
      exact hα_gt1
    linarith
  have hε1 : ε < 1 := by linarith
  have hinv : ((2 : ℝ) / 3 + ε)⁻¹ = α := by
    have hsum : (2 : ℝ) / 3 + ε = α⁻¹ := by dsimp only [ε]; ring
    rw [hsum, inv_inv]
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outer ε hε0 hε1
  obtain ⟨T₂, hT₂_3, hT₂⟩ := outerLeftCount_le_const_mul_log_div_loglog_rpow hε0 hε_lt_third
  set C₀ : ℝ := (2 : ℝ) ^ (α + 1)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (by norm_num) _
  set T₃ : ℕ := ⌈Real.exp ((8 : ℝ) ^ (8 : ℕ))⌉₊ + 1
  refine ⟨6 + 2 * C₀, by linarith, max (max T₁ T₂) T₃, ?_, fun t ht => ?_⟩
  · exact le_trans hT₂_3 (le_trans (le_max_right _ _) (le_max_left _ _))
  · have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
    have ht2 : T₂ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht)
    have ht3 : T₃ ≤ t := le_trans (le_max_right _ _) ht
    have hN_nat : N t ≤ 6 + 2 * outerLeftCount ε t := hT₁ t ht1
    have hN : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount ε t : ℝ) := by exact_mod_cast hN_nat
    have hO := hT₂ t ht2
    rw [hinv] at hO
    have hexp_le : Real.exp ((8 : ℝ) ^ (8 : ℕ)) ≤ (t : ℝ) := by
      have hceil : ⌈Real.exp ((8 : ℝ) ^ (8 : ℕ))⌉₊ ≤ t := by dsimp only [T₃] at ht3; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hL8 : (8 : ℝ) ^ (8 : ℕ) ≤ Real.log (t : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    set L : ℝ := Real.log (t : ℝ)
    have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL8
    have hLL_ge1 : 1 ≤ Real.log L := one_le_log_of_eight_pow_eight_le hL8
    have hLL_rpow_pos : 0 < (Real.log L) ^ α := Real.rpow_pos_of_pos (by linarith) α
    have hLL_le_sqrt : (Real.log L) ^ α ≤ L ^ ((1 : ℝ) / 2) := log_rpow_le_sqrt hL8 hα_lt.le
    have h1_le_sqrt : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (le_trans (by norm_num) hL8) (by norm_num)
    have h1_le_div : (1 : ℝ) ≤ L / (Real.log L) ^ α := by
      rw [le_div_iff₀ hLL_rpow_pos, one_mul]
      calc (Real.log L) ^ α ≤ L ^ ((1 : ℝ) / 2) := hLL_le_sqrt
        _ = 1 * L ^ ((1 : ℝ) / 2) := (one_mul _).symm
        _ ≤ L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h1_le_sqrt (Real.rpow_nonneg hL_pos.le _)
        _ = L ^ (((1 : ℝ) / 2) + ((1 : ℝ) / 2)) := (Real.rpow_add hL_pos _ _).symm
        _ = L := by norm_num
    calc (N t : ℝ) ≤ 6 + 2 * (outerLeftCount ε t : ℝ) := hN
      _ ≤ 6 * (L / (Real.log L) ^ α) + 2 * (C₀ * (L / (Real.log L) ^ α)) := by linarith
      _ = (6 + 2 * C₀) * (L / (Real.log L) ^ α) := by ring

/-- Explicit unconditional H5 global bound: for every `δ > 0`, there exist `C > 0` and `T ≥ 3`
(guaranteeing `Real.log (Real.log t) > 0`) such that
`N(t) ≤ C * (log t / (log log t)^(3 / 2 - δ))` for all `t ≥ T`. -/
theorem multiplicity_le_const_mul_log_div_loglog_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (N t : ℝ) ≤ C * (Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ)) := by
  set δ' : ℝ := min δ ((1 : ℝ) / 4)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < (1 : ℝ) / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  obtain ⟨C, hC_pos, T₀, hT₀_3, hT₀⟩ :=
    multiplicity_le_const_mul_log_div_loglog_rpow_of_lt_half hδ'0 hδ'1
  set T₁ : ℕ := ⌈Real.exp (Real.exp 1)⌉₊ + 1
  refine ⟨C, hC_pos, max T₀ T₁, le_trans hT₀_3 (le_max_left _ _), fun t ht => ?_⟩
  have ht0 : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : T₁ ≤ t := le_trans (le_max_right _ _) ht
  have hbase := hT₀ t ht0
  have hexp_le : Real.exp (Real.exp 1) ≤ (t : ℝ) := by
    have hceil : ⌈Real.exp (Real.exp 1)⌉₊ ≤ t := by dsimp only [T₁] at ht1; omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hL_ge : Real.exp 1 ≤ Real.log (t : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hLL_ge1 : 1 ≤ Real.log (Real.log (t : ℝ)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL_ge
  have hLL_pos : 0 < Real.log (Real.log (t : ℝ)) := by linarith
  have hrpow_le : (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ) ≤
      (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ') :=
    Real.rpow_le_rpow_of_exponent_le hLL_ge1 (by linarith)
  have hdiv_le : Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ') ≤
      Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ) :=
    div_le_div_of_nonneg_left (le_trans (Real.exp_pos 1).le hL_ge)
      (Real.rpow_pos_of_pos hLL_pos _) hrpow_le
  exact hbase.trans (mul_le_mul_of_nonneg_left hdiv_le hC_pos.le)

/-- Unconditional H5 global asymptotic bound from MRSTT Theorem 1.3:
for every `δ > 0`, `N(t) = O(log t / (log log t)^(3 / 2 - δ))` as `t → ∞`. -/
theorem multiplicity_isBigO_log_div_loglog_rpow (δ : ℝ) (hδ : 0 < δ) :
    (fun t : ℕ => (N t : ℝ)) =O[Filter.atTop]
      (fun t : ℕ => Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ)) := by
  obtain ⟨C, _, T, hT3, hT⟩ := multiplicity_le_const_mul_log_div_loglog_rpow δ hδ
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨T, fun t ht => ?_⟩⟩
  have ht3 : 3 ≤ t := le_trans hT3 ht
  have hL_gt1 : 1 < Real.log (t : ℝ) := one_lt_log_of_three_le ht3
  have hLL_pos : 0 < Real.log (Real.log (t : ℝ)) := Real.log_pos hL_gt1
  have hrhs_nn : 0 ≤ Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((3 : ℝ) / 2 - δ) :=
    div_nonneg (by linarith) (Real.rpow_nonneg hLL_pos.le _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg (N t)), Real.norm_of_nonneg hrhs_nn]
  exact hT t ht

end SingmastersConjecture
