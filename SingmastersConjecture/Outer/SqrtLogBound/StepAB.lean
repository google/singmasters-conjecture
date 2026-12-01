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
public import SingmastersConjecture.Outer.SqrtLogBound.BernoulliCurve
public import SingmastersConjecture.Outer.SqrtLogBound.BinomialBP
public import SingmastersConjecture.Outer.SqrtLogBound.PolyaECT

/-!
# Step A + Step B on a subinterval: the local polynomial-exponential relation

This module provides a unified parametric subinterval regime (`GenRegime`) and Step A + Step B
engine shared across `StepAB`, `SharpStepAB`, and `SharpStepAB1`, together with the canonical
`StepAB` parameters (`epsParam`, `cDisk`, `gammaWidth`, `cStar`) and `stepAB_local_relation`.
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 0: Shared elementary helpers and unified parametric regime -/

/-- `exp x ≥ 10 ^ 73` once `x ≥ 10 ^ 8`. -/
lemma rg_exp_ge {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) : (10 : ℝ) ^ 73 ≤ Real.exp x := by
  have h1 := Real.pow_div_factorial_le_exp x (le_trans (by positivity) hx) 10
  have h2 : ((10 : ℝ) ^ 8) ^ 10 ≤ x ^ 10 := pow_le_pow_left₀ (by positivity) hx 10
  have h3 : ((Nat.factorial 10 : ℕ) : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [h3, div_le_iff₀ (by norm_num)] at h1; linarith

/-- Cubing a real cube root. -/
lemma rg_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `x ^ (4 / 3) ≥ 10 ^ 24 * x` once `x ≥ 10 ^ 73`. -/
lemma rg_rpow_four_thirds {x : ℝ} (hx : (10 : ℝ) ^ 73 ≤ x) :
    (10 : ℝ) ^ 24 * x ≤ x ^ ((4 : ℝ) / 3) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : x ^ ((4 : ℝ) / 3) = x ^ ((1 : ℝ) / 3) * x := by
    rw [show ((4 : ℝ) / 3) = 1 / 3 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h2 : (10 : ℝ) ^ 24 ≤ x ^ ((1 : ℝ) / 3) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (Real.rpow_nonneg hx0.le _) ?_
    rw [rg_cube hx0.le]; exact le_trans (by norm_num) hx
  rw [h1]; exact mul_le_mul_of_nonneg_right h2 hx0.le

/-- `log u - 2 * t ≤ log y` whenever `u * (1 - t) ≤ y` and `0 ≤ t ≤ 1 / 2`. -/
lemma sa_log_lower {u y t : ℝ} (hu : 0 < u) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
    (hy : u * (1 - t) ≤ y) : Real.log u - 2 * t ≤ Real.log y := by
  have h1 : (0 : ℝ) < 1 - t := by linarith
  have h2 : Real.log (u * (1 - t)) ≤ Real.log y := Real.log_le_log (mul_pos hu h1) hy
  rw [Real.log_mul hu.ne' h1.ne'] at h2
  have h3 : 1 - (1 - t)⁻¹ ≤ Real.log (1 - t) := Real.one_sub_inv_le_log_of_pos h1
  have h4 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ h1]
    nlinarith [mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  linarith

/-- `log y ≤ log u + t` whenever `0 < y ≤ u * (1 + t)` and `0 ≤ t`. -/
lemma sa_log_upper {u y t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hy0 : 0 < y)
    (hy : y ≤ u * (1 + t)) : Real.log y ≤ Real.log u + t := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have h2 : Real.log y ≤ Real.log (u * (1 + t)) := Real.log_le_log hy0 hy
  rw [Real.log_mul hu.ne' h1.ne'] at h2
  linarith [Real.log_le_sub_one_of_pos h1]

/-- Unified normalized numeric subinterval regime shared by `StepAB`, `SharpStepAB`, and
`SharpStepAB1`. -/
structure GenRegime (L L2 Λ m0 Δ ε : ℝ) (m K : ℕ) : Prop where
  hL2 : (10 : ℝ) ^ 73 ≤ L2
  hLexp : L = Real.exp L2
  hΛ : Λ = L / m0
  hm0pos : 0 < m0
  hL_m0_sq : L ≤ m0 ^ 2
  hL2Λ : (10 : ℝ) ^ 22 * L2 ≤ Λ
  hε_lo : (1 : ℝ) / 100 ≤ ε
  hε_hi : ε ≤ 1
  hm_le : (m : ℝ) ≤ ε * Λ
  hm_lt : ε * Λ < (m : ℝ) + 1
  hΔpos : 0 < Δ
  hΔ_ge : (10 : ℝ) ^ 20 ≤ Δ
  hΔ_le : Δ ≤ 1 / 2000 * m0
  hm_le_m0 : (m : ℝ) ≤ 1 / 1000 * m0
  hK_ge : 200 * ((m : ℝ) + (m : ℝ) ^ 2 * L2 / Λ) ≤ (K : ℝ)
  hK_lt : (K : ℝ) < 200 * ((m : ℝ) + (m : ℝ) ^ 2 * L2 / Λ) + 1

namespace GenRegime

variable {L L2 Λ m0 Δ ε : ℝ} {m K : ℕ}

theorem L_pos (h : GenRegime L L2 Λ m0 Δ ε m K) : 0 < L := by
  rw [h.hLexp]; exact Real.exp_pos L2

theorem log_L (h : GenRegime L L2 Λ m0 Δ ε m K) : Real.log L = L2 := by
  rw [h.hLexp, Real.log_exp]

theorem L2_sq_le_L (h : GenRegime L L2 Λ m0 Δ ε m K) : L2 ^ 2 ≤ L := by
  have h6 : (6 : ℝ) ≤ L2 := le_trans (by norm_num) h.hL2
  have h1 := Real.pow_div_factorial_le_exp L2 (by linarith) 3
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3, ← h.hLexp, div_le_iff₀ (by norm_num)] at h1
  linarith [mul_nonneg (sq_nonneg L2) (sub_nonneg.mpr h6)]

theorem L_ge (h : GenRegime L L2 Λ m0 Δ ε m K) : (10 : ℝ) ^ 146 ≤ L := by
  have h2 : ((10 : ℝ) ^ 73) ^ 2 ≤ L2 ^ 2 := pow_le_pow_left₀ (by positivity) h.hL2 2
  linarith [h.L2_sq_le_L]

theorem m0_ge (h : GenRegime L L2 Λ m0 Δ ε m K) : (10 : ℝ) ^ 73 ≤ m0 := by
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h.hm0pos.le ?_
  linarith [h.L_ge, h.hL_m0_sq]

theorem Λ_ge (h : GenRegime L L2 Λ m0 Δ ε m K) : (10 : ℝ) ^ 95 ≤ Λ := by
  linarith [h.hL2, h.hL2Λ]

theorem m0_le_L (h : GenRegime L L2 Λ m0 Δ ε m K) : (10 : ℝ) ^ 95 * m0 ≤ L := by
  have h1 := h.Λ_ge; rwa [h.hΛ, le_div_iff₀ h.hm0pos] at h1

theorem m_ge (h : GenRegime L L2 Λ m0 Δ ε m K) : (10 : ℝ) ^ 92 ≤ (m : ℝ) := by
  have h1 : (10 : ℝ) ^ 93 ≤ ε * Λ := by
    nlinarith [h.hε_lo, h.Λ_ge]
  linarith [h.hm_lt]

theorem one_le_m (h : GenRegime L L2 Λ m0 Δ ε m K) : 1 ≤ m := by
  exact_mod_cast le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 92) h.m_ge

theorem L2_le_m (h : GenRegime L L2 Λ m0 Δ ε m K) : (10 : ℝ) ^ 19 * L2 ≤ (m : ℝ) := by
  have hL2 : 0 ≤ L2 := le_trans (by positivity) h.hL2
  have h1 : (10 : ℝ) ^ 20 * L2 ≤ ε * Λ := by nlinarith [h.hε_lo, h.hL2Λ]
  linarith [h.hm_lt, h.hL2]

theorem K_ge (h : GenRegime L L2 Λ m0 Δ ε m K) : 200 * (m : ℝ) ≤ (K : ℝ) := by
  have hΛ : 0 ≤ Λ := le_trans (by positivity) h.Λ_ge
  have hL2 : 0 ≤ L2 := le_trans (by positivity) h.hL2
  have h2 : 0 ≤ (m : ℝ) ^ 2 * L2 / Λ := div_nonneg (mul_nonneg (sq_nonneg _) hL2) hΛ
  linarith [h.hK_ge]

theorem K_le (h : GenRegime L L2 Λ m0 Δ ε m K) : (K : ℝ) ≤ Λ ^ 2 := by
  have hΛ95 := h.Λ_ge
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ95
  have hL2 : 0 ≤ L2 := le_trans (by positivity) h.hL2
  have hm1 : (m : ℝ) ≤ Λ := by nlinarith [h.hm_le, h.hε_hi]
  have hm2 : (m : ℝ) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm1 2
  have hL2Λ : L2 ≤ Λ / 10 ^ 22 := by rw [le_div_iff₀ (by positivity)]; linarith [h.hL2Λ]
  have h3 : (m : ℝ) ^ 2 * L2 / Λ ≤ Λ ^ 2 / 10 ^ 22 := by
    rw [div_le_iff₀ hΛ]
    calc (m : ℝ) ^ 2 * L2 ≤ Λ ^ 2 * (Λ / 10 ^ 22) := mul_le_mul hm2 hL2Λ hL2 (by positivity)
      _ = Λ ^ 2 / 10 ^ 22 * Λ := by ring
  have h5 : 0 ≤ (Λ - 10 ^ 95) * Λ := mul_nonneg (sub_nonneg.mpr hΛ95) hΛ.le
  linarith [h.hK_lt]

theorem KΛ_ge (h : GenRegime L L2 Λ m0 Δ ε m K) :
    200 * ((m : ℝ) * Λ + (m : ℝ) ^ 2 * L2) ≤ (K : ℝ) * Λ := by
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) h.Λ_ge
  have h1 := mul_le_mul_of_nonneg_right h.hK_ge hΛ.le
  have h2 : (m : ℝ) ^ 2 * L2 / Λ * Λ = (m : ℝ) ^ 2 * L2 := div_mul_cancel₀ _ hΛ.ne'
  linarith

theorem log_le_L2 (h : GenRegime L L2 Λ m0 Δ ε m K) {y : ℝ} (hy0 : 0 < y) (hy : y ≤ L) :
    Real.log y ≤ L2 :=
  (Real.log_le_log hy0 hy).trans h.log_L.le

theorem x0_facts (h : GenRegime L L2 Λ m0 Δ ε m K) {x0 : ℝ}
    (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2) :
    m0 ≤ x0 ∧ x0 ≤ 2 * m0 ∧ 2 * x0 ≤ L :=
  ⟨by linarith [h.hΔ_ge], by linarith [h.hΔ_le, h.hm0pos],
    by linarith [h.m0_le_L, h.hΔ_le, h.hm0pos]⟩

/-- Smallness of the `n`, `K`, `C` product for any Cauchy disk ratio `0 ≤ c ≤ 1 / 5`. -/
theorem nKC_small (h : GenRegime L L2 Λ m0 Δ ε m K) {c x0 : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 5) (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2) :
    16 * max ((1 + c) * x0) (2 * (K : ℝ)) *
      ((21 / ((1 - c) * x0)) * Real.exp (-L / ((1 + c) * x0))) ≤ 1 / 4 := by
  obtain ⟨hx0m0, -, -⟩ := h.x0_facts hx0_lo hx0_hi
  have hm0 := h.hm0pos; have hΛ95 := h.Λ_ge; have hm0ge := h.m0_ge
  have hx0 : 0 < x0 := lt_of_lt_of_le hm0 hx0m0
  have hx01 : 1 ≤ x0 := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
  have hLΛ : L = Λ * m0 := by rw [h.hΛ, div_mul_cancel₀ L hm0.ne']
  have h1c : (4 : ℝ) / 5 ≤ 1 - c := by linarith
  have hD0 : 0 < 21 / ((1 - c) * x0) := by positivity
  have hD : 21 / ((1 - c) * x0) * x0 ≤ 105 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 21 * x0 / x0 = 21 := mul_div_cancel_right₀ 21 hx0.ne'
    nlinarith
  have hE1 : Real.exp (-L / ((1 + c) * x0)) ≤ Real.exp (-(4 / 5 * Λ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hx : 4 / 5 * ((1 + c) * x0) ≤ m0 := by nlinarith [h.hΔ_le]
    have hx' := mul_le_mul_of_nonneg_left hx hΛ0.le
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), hLΛ]; linarith
  have hE0 : 0 < Real.exp (-L / ((1 + c) * x0)) := Real.exp_pos _
  generalize Real.exp (-L / ((1 + c) * x0)) = E at hE1 hE0 ⊢
  have hy3 : (4 / 5 * Λ) ^ 3 / 6 ≤ Real.exp (4 / 5 * Λ) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (4 / 5 * Λ) (by positivity) 3
  have hE2 : E * Λ ^ 3 ≤ 12 := by
    have h1 := mul_le_mul hE1 hy3 (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1; linarith
  have hE3 : Λ ^ 2 * E * 10 ^ 95 ≤ 12 := by
    have h1 : Λ ^ 2 * E * 10 ^ 95 ≤ Λ ^ 2 * E * Λ :=
      mul_le_mul_of_nonneg_left hΛ95 (by positivity)
    linarith
  have hmax : max ((1 + c) * x0) (2 * (K : ℝ)) ≤ 2 * Λ ^ 2 * x0 := by
    refine max_le (by nlinarith) ?_
    have := mul_le_mul_of_nonneg_left hx01 (sq_nonneg Λ)
    linarith [h.K_le]
  calc 16 * max ((1 + c) * x0) (2 * (K : ℝ)) * (21 / ((1 - c) * x0) * E)
      ≤ 16 * (2 * Λ ^ 2 * x0) * (21 / ((1 - c) * x0) * E) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num))
          (mul_pos hD0 hE0).le
    _ = 32 * (21 / ((1 - c) * x0) * x0) * (Λ ^ 2 * E) := by ring
    _ ≤ 32 * (105 / 4) * (Λ ^ 2 * E) := by gcongr
    _ ≤ 1 / 4 := by linarith

theorem norm_nKC_le_on_disk (h : GenRegime L L2 Λ m0 Δ ε m K) {c x0 : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 5) (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2)
    {z : ℂ} (hz : z ∈ Metric.closedBall (x0 : ℂ) (c * x0)) :
    ‖nKC L K z‖ ≤ 10 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0)) := by
  have hx0_ge : m0 ≤ x0 := (h.x0_facts hx0_lo hx0_hi).1
  have hx0_pos : 0 < x0 := by linarith [h.m0_ge]
  have hc1 : c < 1 := by linarith
  have hx0' : 1 < (1 - c) * x0 := by nlinarith [h.m0_ge]
  have hK1 : 1 ≤ K := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le_m
    have : (1 : ℝ) ≤ (K : ℝ) := by linarith [h.K_ge]
    exact_mod_cast this
  obtain ⟨-, -, hy0⟩ := norm_F0C_y0C_disk_bounds h.L_pos.le hc0 hc1 hx0' hz
  have hznorm : ‖z‖ ≤ (1 + c) * x0 := by
    have h1 := norm_add_le (z - (x0 : ℂ)) (x0 : ℂ)
    rw [sub_add_cancel] at h1
    have h2 : ‖z - (x0 : ℂ)‖ ≤ c * x0 := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hz
    have h3 : ‖(x0 : ℂ)‖ = x0 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0_pos]
    linarith
  refine norm_nKC_le_of_disk hK1 h.L_pos.le hc0 hc1 hx0' hz ?_
  calc 16 * max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
      ≤ 16 * max ((1 + c) * x0) (2 * (K : ℝ)) *
          ((21 / ((1 - c) * x0)) * Real.exp (-L / ((1 + c) * x0))) := by gcongr
    _ ≤ 1 / 4 := h.nKC_small hc0 hc hx0_lo hx0_hi

private lemma pow_le_exp {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.exp y) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * y) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hx0 hx n

private lemma fact_le_exp {y : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ Real.exp y) :
    (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) * y) :=
  (by exact_mod_cast Nat.factorial_le_pow n : (n.factorial : ℝ) ≤ (n : ℝ) ^ n).trans
    (pow_le_exp (Nat.cast_nonneg n) hn n)

private lemma pert_common (h : GenRegime L L2 Λ m0 Δ ε m K) :
    (1 : ℝ) ≤ m ∧ (4 : ℝ) ≤ L2 ∧ (1 : ℝ) ≤ Λ ∧ Real.log 2 ≤ 1 ∧
    3 * (m : ℝ) ≤ L ∧ Δ / 2 + 1 + (m : ℝ) ≤ L ∧ 0 < Δ / 2 + 1 + (m : ℝ) ∧
    1 ≤ Real.exp (Λ + L2) ∧ Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le_m
  have hL2 : (4 : ℝ) ≤ L2 := le_trans (by norm_num) h.hL2
  have hΛ : (1 : ℝ) ≤ Λ := le_trans (by norm_num) h.Λ_ge
  refine ⟨hm1, hL2, hΛ, by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)],
    by linarith [h.hm_le_m0, h.m0_le_L, h.hm0pos],
    by linarith [h.hm_le_m0, h.m0_le_L, h.hm0pos, h.hΔ_le],
    by linarith [h.hΔpos], Real.one_le_exp (by linarith),
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) K])⟩

theorem pert_exponent_lt_dn2 (h : GenRegime L L2 Λ m0 Δ ε m K) :
    (3 * (m : ℝ) + 1) * Real.log (3 * (m : ℝ)) +
      3 * (m : ℝ) ^ 2 * Real.log (Δ / 2 + 1 + (m : ℝ)) +
      3 * (m : ℝ) * Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) +
      Real.log (2 * Real.exp (-(9 / 10) * (K : ℝ) * Λ)) < -Real.log 2 := by
  obtain ⟨hm1, hL2, hΛ, hl1, h3m, hbase, hbase0, hY, hε⟩ := h.pert_common
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ha := mul_le_mul_of_nonneg_left (h.log_le_L2 (y := 3 * (m : ℝ)) (by linarith) h3m)
    (show (0 : ℝ) ≤ 3 * m + 1 by positivity)
  have hb := mul_le_mul_of_nonneg_left (h.log_le_L2 hbase0 hbase)
    (show (0 : ℝ) ≤ 3 * (m : ℝ) ^ 2 by positivity)
  have hc0 : Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) ≤
      Real.log 2 + (Λ + L2) := by
    calc _ ≤ Real.log (2 * Real.exp (Λ + L2)) :=
          Real.log_le_log (by positivity) (by rw [max_eq_right hY]; linarith)
      _ = Real.log 2 + (Λ + L2) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hc := mul_le_mul_of_nonneg_left hc0 (show (0 : ℝ) ≤ 3 * m by positivity)
  have hd : Real.log (2 * Real.exp (-(9 / 10) * (K : ℝ) * Λ)) =
      Real.log 2 + -(9 / 10) * (K : ℝ) * Λ := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hK := h.KΛ_ge
  have p1 : 0 ≤ (m : ℝ) * L2 * ((m : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
  have p2 : 0 ≤ L2 * ((m : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ (m : ℝ) * (1 - Real.log 2) := mul_nonneg hm0 (by linarith)
  have p4 : 0 ≤ (m : ℝ) * (Λ - 1) := mul_nonneg hm0 (by linarith)
  linarith

theorem pert_exponent_lt_dn1 (h : GenRegime L L2 Λ m0 Δ ε m K) :
    (2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ)) +
      2 * (m : ℝ) ^ 2 * Real.log (Δ / 2 + 1 + (m : ℝ)) +
      (m : ℝ) * Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) +
      Real.log (Real.exp (-(9 / 10) * (K : ℝ) * Λ)) < -Real.log 2 := by
  obtain ⟨hm1, hL2, hΛ, hl1, h3m, hbase, hbase0, hY, hε⟩ := h.pert_common
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ha := mul_le_mul_of_nonneg_left (h.log_le_L2 (y := 2 * (m : ℝ)) (by linarith) (by linarith))
    (show (0 : ℝ) ≤ 2 * m + 1 by positivity)
  have hb := mul_le_mul_of_nonneg_left (h.log_le_L2 hbase0 hbase)
    (show (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2 by positivity)
  have hc0 : Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) ≤
      Real.log 2 + (Λ + L2) := by
    calc _ ≤ Real.log (2 * Real.exp (Λ + L2)) :=
          Real.log_le_log (by positivity) (by rw [max_eq_right hY]; linarith)
      _ = Real.log 2 + (Λ + L2) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hc := mul_le_mul_of_nonneg_left hc0 hm0
  rw [Real.log_exp]
  have hK := h.KΛ_ge
  have p1 : 0 ≤ (m : ℝ) * L2 * ((m : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
  have p2 : 0 ≤ L2 * ((m : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ (m : ℝ) * (1 - Real.log 2) := mul_nonneg hm0 (by linarith)
  have p4 : 0 ≤ (m : ℝ) * (Λ - 1) := mul_nonneg hm0 (by linarith)
  linarith

theorem residual_le_dn2 (h : GenRegime L L2 Λ m0 Δ ε m K) :
    (m : ℝ) * (((3 * m).factorial : ℝ) * ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (3 * m) *
        (max 1 (Real.exp (Λ + L2))) ^ (3 * m)) * (Δ / 2 + 1 + (m : ℝ)) ^ m *
      (1 + 2 * Real.exp (Λ + L2) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) *
      Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤
    Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := by
  obtain ⟨hm1, hL2, hΛ, -, h3m, hbase, hbase0, hY, hε⟩ := h.pert_common
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hBL : Δ / 2 + 1 + (m : ℝ) ≤ Real.exp L2 := h.hLexp ▸ hbase
  have h1 : (m : ℝ) ≤ Real.exp L2 := by rw [← h.hLexp]; linarith
  have h2 : ((3 * m).factorial : ℝ) ≤ Real.exp (((3 * m : ℕ) : ℝ) * L2) :=
    fact_le_exp (by rw [← h.hLexp]; push_cast; exact h3m)
  have h3 : ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (3 * m) ≤ Real.exp (((m * (3 * m) : ℕ) : ℝ) * L2) := by
    rw [← pow_mul]; exact pow_le_exp hbase0.le hBL _
  have h4 : (max 1 (Real.exp (Λ + L2))) ^ (3 * m) ≤ Real.exp (((3 * m : ℕ) : ℝ) * (Λ + L2)) := by
    rw [max_eq_right hY]; exact pow_le_exp (Real.exp_pos _).le le_rfl _
  have h5 : (Δ / 2 + 1 + (m : ℝ)) ^ m ≤ Real.exp ((m : ℝ) * L2) := pow_le_exp hbase0.le hBL m
  have h6 : 1 + 2 * Real.exp (Λ + L2) + Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤
      Real.exp (L2 + (Λ + L2)) := by
    rw [Real.exp_add L2 (Λ + L2)]; nlinarith [Real.add_one_le_exp L2]
  have hK := h.KΛ_ge
  have p1 : 0 ≤ (m : ℝ) * L2 * ((m : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
  have p2 : 0 ≤ L2 * ((m : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  have p5 : 0 ≤ Λ * ((m : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  calc _ ≤ Real.exp L2 * (Real.exp (((3 * m : ℕ) : ℝ) * L2) *
          Real.exp (((m * (3 * m) : ℕ) : ℝ) * L2) *
          Real.exp (((3 * m : ℕ) : ℝ) * (Λ + L2))) * Real.exp ((m : ℝ) * L2) *
        Real.exp (L2 + (Λ + L2)) * Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by gcongr
    _ ≤ Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := by
        simp only [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; push_cast; linarith

theorem residual_le_dn1 (h : GenRegime L L2 Λ m0 Δ ε m K) :
    (m : ℝ) * (((2 * m).factorial : ℝ) * ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (2 * m) *
        (max 1 (Real.exp (Λ + L2))) ^ m) * (Δ / 2 + 1 + (m : ℝ)) ^ m *
      Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤
    Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := by
  obtain ⟨hm1, hL2, hΛ, -, h3m, hbase, hbase0, hY, -⟩ := h.pert_common
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hBL : Δ / 2 + 1 + (m : ℝ) ≤ Real.exp L2 := h.hLexp ▸ hbase
  have h1 : (m : ℝ) ≤ Real.exp L2 := by rw [← h.hLexp]; linarith
  have h2 : ((2 * m).factorial : ℝ) ≤ Real.exp (((2 * m : ℕ) : ℝ) * L2) :=
    fact_le_exp (by rw [← h.hLexp]; push_cast; linarith)
  have h3 : ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (2 * m) ≤ Real.exp (((m * (2 * m) : ℕ) : ℝ) * L2) := by
    rw [← pow_mul]; exact pow_le_exp hbase0.le hBL _
  have h4 : (max 1 (Real.exp (Λ + L2))) ^ m ≤ Real.exp ((m : ℝ) * (Λ + L2)) := by
    rw [max_eq_right hY]; exact pow_le_exp (Real.exp_pos _).le le_rfl _
  have h5 : (Δ / 2 + 1 + (m : ℝ)) ^ m ≤ Real.exp ((m : ℝ) * L2) := pow_le_exp hbase0.le hBL m
  have hK := h.KΛ_ge
  have p1 : 0 ≤ (m : ℝ) * L2 * ((m : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
  have p2 : 0 ≤ L2 * ((m : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  have p5 : 0 ≤ Λ * ((m : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  calc _ ≤ Real.exp L2 * (Real.exp (((2 * m : ℕ) : ℝ) * L2) *
          Real.exp (((m * (2 * m) : ℕ) : ℝ) * L2) *
          Real.exp ((m : ℝ) * (Λ + L2))) * Real.exp ((m : ℝ) * L2) *
        Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by gcongr
    _ ≤ Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := by
        simp only [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; push_cast; linarith

theorem floor_le (h : GenRegime L L2 Λ m0 Δ ε m K) {lam0 : ℝ}
    (hlam1 : 1 ≤ lam0) (hlam : lam0 ≤ 2 * L) :
    Real.exp (-4 * (m : ℝ) * L2) ≤ 1 / (((m - 1).factorial : ℝ) * lam0 ^ (m - 1)) := by
  obtain ⟨-, hL2, -, -, h3m, -, -, -, -⟩ := h.pert_common
  have hlam0 : 0 < lam0 := zero_lt_one.trans_le hlam1
  have hpred : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
  have hlamL : lam0 ≤ Real.exp (L2 + L2) := by
    rw [Real.exp_add]
    exact (h.hLexp ▸ hlam).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp L2]) (Real.exp_pos L2).le)
  have hf := fact_le_exp (hpred.trans (by rw [← h.hLexp]; linarith : (m : ℝ) ≤ Real.exp L2))
  have hp := pow_le_exp hlam0.le hlamL (m - 1)
  have hD : ((m - 1).factorial : ℝ) * lam0 ^ (m - 1) ≤ Real.exp (4 * (m : ℝ) * L2) := by
    calc _ ≤ Real.exp (((m - 1 : ℕ) : ℝ) * L2) * Real.exp (((m - 1 : ℕ) : ℝ) * (L2 + L2)) :=
          mul_le_mul hf hp (pow_nonneg hlam0.le _) (Real.exp_pos _).le
      _ ≤ Real.exp (4 * (m : ℝ) * L2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  rw [show -4 * (m : ℝ) * L2 = -(4 * (m : ℝ) * L2) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hlam0 _)) hD

private lemma log_choose_bounds {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    (x : ℝ) * Real.log ((y : ℝ) / (x : ℝ)) ≤ Real.log (y.choose x : ℝ) ∧
      Real.log (y.choose x : ℝ) ≤ (x : ℝ) * Real.log ((y : ℝ) / (x : ℝ)) + (x : ℝ) := by
  have hx0 : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hy0 : (0 : ℝ) < y := Nat.cast_pos.mpr (lt_of_lt_of_le hx hxy)
  have hr0 : (0 : ℝ) < (y : ℝ) / x := div_pos hy0 hx0
  have hc0 : (0 : ℝ) < (y.choose x : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hxy)
  refine ⟨by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hr0 x) (SingmastersConjecture.div_pow_le_choose hxy), ?_⟩
  have hA := SingmastersConjecture.choose_le_pow_div_factorial y x
  have hB := Real.pow_div_factorial_le_exp (x : ℝ) hx0.le x
  have hfact : (0 : ℝ) < (x.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos x)
  rw [div_le_iff₀ hfact] at hB
  have hC : (y.choose x : ℝ) ≤ ((y : ℝ) / x) ^ x * Real.exp x := by
    rw [div_pow, div_mul_eq_mul_div]
    refine hA.trans ?_
    rw [div_le_div_iff₀ hfact (pow_pos hx0 x)]
    linarith [mul_le_mul_of_nonneg_left hB (pow_nonneg hy0.le x)]
  have hD := Real.log_le_log hc0 hC
  rwa [Real.log_mul (pow_pos hr0 x).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hD

theorem solution_bounds (h : GenRegime L L2 Λ m0 Δ ε m K) {t x y : ℕ}
    (hL : L = Real.log (t : ℝ)) (hchoose : y.choose x = t) (hxy : 2 * x ≤ y)
    (hx_lo : m0 ≤ (x : ℝ)) (hx_hi : (x : ℝ) ≤ m0 + Δ) :
    16 * x ≤ y ∧ (y : ℝ) ≤ Real.exp (Λ + L2) ∧
      256 * (y : ℝ) * (8 * (x : ℝ) / (y : ℝ)) ^ (K + 1) ≤
        Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by
  have hm0 := h.hm0pos; have hΛ95 := h.Λ_ge; have hΛpos : 0 < Λ := by linarith
  have hLeq : L = Λ * m0 := (div_eq_iff hm0.ne').mp h.hΛ.symm
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hm0 hx_lo
  have hxn : 0 < x := Nat.cast_pos.mp hx0
  have hxy' : x ≤ y := by omega
  have hy0 : (0 : ℝ) < y := Nat.cast_pos.mpr (lt_of_lt_of_le hxn hxy')
  have hxL : (x : ℝ) ≤ L := by linarith [h.hΔ_le, h.m0_le_L]
  obtain ⟨hlo, hhi⟩ := log_choose_bounds hxn hxy'
  rw [hchoose, ← hL] at hlo hhi
  set u : ℝ := Real.log ((y : ℝ) / x) with hu
  have hu_le : u ≤ Λ := by nlinarith [hLeq]
  have hu_ge : 99 / 100 * Λ + 8 ≤ u := by
    by_contra hcon; push Not at hcon
    have h1 : (x : ℝ) * (u + 1) < (x : ℝ) * (99 / 100 * Λ + 9) :=
      mul_lt_mul_of_pos_left (by linarith) hx0
    have h2 : (x : ℝ) * (99 / 100 * Λ + 9) ≤ (m0 + 1 / 2000 * m0) * (99 / 100 * Λ + 9) :=
      mul_le_mul_of_nonneg_right (by linarith [h.hΔ_le]) (by linarith)
    nlinarith [hLeq]
  have hyx : (y : ℝ) = Real.exp u * x :=
    (div_eq_iff hx0.ne').mp (Real.exp_log (div_pos hy0 hx0)).symm
  refine ⟨?_, ?_, ?_⟩
  · have : (16 : ℝ) * x ≤ y := by
      rw [hyx]; exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) hx0.le
    exact_mod_cast this
  · rw [← Real.log_le_iff_le_exp hy0]
    have hlogy : Real.log (y : ℝ) = u + Real.log (x : ℝ) := by
      rw [hu, Real.log_div hy0.ne' hx0.ne']; ring
    linarith [h.log_le_L2 hx0 hxL]
  · set r : ℝ := 8 * (x : ℝ) / y with hr
    have hr_le : r ≤ Real.exp (-(99 / 100 * Λ)) := by
      rw [hr, div_le_iff₀ hy0, hyx, ← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (-(99 / 100 * Λ) + u)]) hx0.le
    have hyr : (y : ℝ) * r = 8 * x := by rw [hr]; field_simp
    have h2048 : 2048 * (x : ℝ) ≤ Real.exp (2048 + L2) := by
      rw [Real.exp_add, ← h.hLexp]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (2048 : ℝ)]) hxL hx0.le (Real.exp_pos _).le
    have hKΛ : 200 * Λ ≤ (K : ℝ) * Λ :=
      mul_le_mul_of_nonneg_right (by linarith [h.K_ge, h.m_ge]) hΛpos.le
    calc 256 * (y : ℝ) * r ^ (K + 1) = 2048 * (x : ℝ) * r ^ K := by
          rw [pow_succ]; linear_combination 256 * r ^ K * hyr
      _ ≤ Real.exp (2048 + L2) * Real.exp ((K : ℝ) * (-(99 / 100 * Λ))) :=
          mul_le_mul h2048 (pow_le_exp (by positivity) hr_le K) (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [h.hL2Λ, h.hL2])

theorem one_le_A0 (h : GenRegime L L2 Λ m0 Δ ε m K) {x0 : ℝ}
    (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2) :
    1 ≤ 1 / x0 * Real.exp ((L + Analytic.logFact x0) / x0) := by
  have hx1 : 1 ≤ x0 := by linarith [h.m0_ge, h.hΔ_ge]
  have hx0 : 0 < x0 := by linarith
  have hLx : 2 ≤ L / x0 := by rw [le_div_iff₀ hx0]; linarith [h.m0_le_L, h.hΔ_le, h.hm0pos]
  have hx0_le : x0 ≤ Real.exp ((L + Analytic.logFact x0) / x0) := by
    rw [← Real.log_le_iff_le_exp hx0, add_div]
    linarith [(Analytic.logFact_div_bounds hx1).1]
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hx0, one_mul]; exact hx0_le

theorem node_gap (h : GenRegime L L2 Λ m0 Δ ε m K) {S lam0 : ℝ} (hS : 0 < S)
    (hbound : m0 + Δ ≤ 21 / 10 * S) (hlam : L < lam0) {a b : ℕ} (hab : a < b)
    (ha : m0 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ m0 + Δ) :
    L / (5 * S ^ 2) ≤ lam0 * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le h.hm0pos ha
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hb0 : (0 : ℝ) < b := by linarith
  have hprod : (a : ℝ) * b ≤ 5 * S ^ 2 := by nlinarith
  have hdiff : 1 / (a : ℝ) - 1 / (b : ℝ) = ((b : ℝ) - a) / (a * b) := by field_simp
  have h1 : 1 / (5 * S ^ 2) ≤ ((b : ℝ) - a) / (a * b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [hdiff]
  calc L / (5 * S ^ 2) = L * (1 / (5 * S ^ 2)) := by ring
    _ ≤ lam0 * (((b : ℝ) - a) / (a * b)) :=
        mul_le_mul hlam.le h1 (by positivity) (by linarith [h.L_pos])

theorem node_abs (h : GenRegime L L2 Λ m0 Δ ε m K) {lam0 x0 : ℝ}
    (hlam0 : 0 < lam0) (hlam : lam0 ≤ 2 * L) (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) {a : ℕ} (ha : m0 ≤ (a : ℝ)) (hb : (a : ℝ) ≤ m0 + Δ) :
    |lam0 * (1 / (a : ℝ) - 1 / x0)| ≤ 1 / 1000 * Λ := by
  have hm0 := h.hm0pos; have hx0 : m0 ≤ x0 := (h.x0_facts hx0_lo hx0_hi).1
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le hm0 ha
  have hx00 : 0 < x0 := lt_of_lt_of_le hm0 hx0
  have hdiff : 1 / (a : ℝ) - 1 / x0 = (x0 - a) / (a * x0) := by field_simp
  have hnum : |x0 - (a : ℝ)| ≤ Δ / 2 + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : |x0 - (a : ℝ)| / ((a : ℝ) * x0) ≤ (Δ / 2 + 1) / m0 ^ 2 :=
    div_le_div₀ (by linarith [h.hΔpos]) hnum (by positivity) (by nlinarith)
  have h2 : (Δ / 2 + 1) / m0 ^ 2 ≤ 1 / 2000 * (1 / m0) := by
    rw [div_le_iff₀ (by positivity), show 1 / 2000 * (1 / m0) * m0 ^ 2 = m0 / 2000 by field_simp]
    linarith [h.hΔ_le, h.m0_ge]
  rw [hdiff, abs_mul, abs_of_pos hlam0, abs_div, abs_of_pos (mul_pos ha0 hx00)]
  calc lam0 * (|x0 - (a : ℝ)| / ((a : ℝ) * x0)) ≤ 2 * L * (1 / 2000 * (1 / m0)) :=
        mul_le_mul hlam (h1.trans h2) (by positivity) (by linarith [h.L_pos])
    _ = 1 / 1000 * Λ := by rw [h.hΛ]; ring

/-- Center & slope facts for `m_star = ⌊m0 + Δ / 2⌋`, `u0 = 1 / m_star`, `lam0 = (gReal L)' u0`. -/
theorem center_facts (h : GenRegime L L2 Λ m0 Δ ε m K) :
    let m_star : ℤ := ⌊m0 + Δ / 2⌋
    let u0 : ℝ := 1 / (m_star : ℝ)
    m0 + Δ / 2 - 1 < (m_star : ℝ) ∧ (m_star : ℝ) ≤ m0 + Δ / 2 ∧
    L < deriv (gReal L) u0 ∧ deriv (gReal L) u0 < 2 * L := by
  intro m_star u0
  have hlo : m0 + Δ / 2 - 1 < (m_star : ℝ) := by linarith [Int.lt_floor_add_one (m0 + Δ / 2)]
  have hhi : (m_star : ℝ) ≤ m0 + Δ / 2 := Int.floor_le _
  obtain ⟨h1, -, h3⟩ := h.x0_facts hlo hhi
  have hx0 : (0 : ℝ) < (m_star : ℝ) := lt_of_lt_of_le h.hm0pos h1
  have hu0 : 0 < u0 := one_div_pos.mpr hx0
  have hu1 : u0 ≤ 1 := by
    rw [show u0 = 1 / (m_star : ℝ) from rfl, div_le_one hx0]; linarith [h.m0_ge]
  refine ⟨hlo, hhi, lt_deriv_gReal _ hu0 hu1, deriv_gReal_lt_two_mul hu0 hu1 ?_⟩
  rw [show 2 / u0 = 2 * (m_star : ℝ) by dsimp [u0]; field_simp]; exact h3

/-- Unified Step A exponent bound for `d_n = 2`, shared by `StepAB` and `SharpStepAB`. -/
theorem stepAExponent_lt_dn2 (h : GenRegime L L2 Λ m0 Δ ε m K)
    {M c γ B t1 t2 margin x0 : ℝ}
    (hMpos : 0 < M) (hMm0 : M ≤ m0) (hΔ3 : Δ ^ 3 = γ ^ 3 * M * L)
    (hγ : 0 < γ) (hc0 : 1 / 100 ≤ c) (hc : c ≤ 1 / 5) (hB : 1 / ((1 - c) * ε) ≤ B)
    (hB_hi : B ≤ 100) (ht1_0 : 0 ≤ t1) (ht1_h : t1 ≤ 1 / 2) (ht2_0 : 0 ≤ t2)
    (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2)
    (hb_arg : c * m0 * (1 - t1) ≤ c * x0 - (Δ / 2 + 1))
    (hc_arg : c * x0 + m ≤ c * m0 * (1 + t2))
    (hκ : 9 / 2 * Real.log γ - 9 * Real.log 2 - 3 * Real.log c - 3 / 2 * Real.log ε +
      9 / 4 + 3 * B ≤ -margin)
    (hmar : 8 * t1 + t2 + 3 / 10 ^ 7 + 1 / 1000 ≤ margin) :
    stepAExponent m Δ (Δ / 2 + 1) (c * x0)
      (10 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0))) < -Real.log 2 := by
  obtain ⟨hx0m0, hx02, -⟩ := h.x0_facts hx0_lo hx0_hi
  have hm0 := h.hm0pos; have hL := h.L_pos; have hΔ := h.hΔpos
  have hε0 : 0 < ε := by linarith [h.hε_lo]
  have hΛ0 : 0 < Λ := by linarith [h.Λ_ge]
  have hcpos : 0 < c := by linarith
  have h1c : 0 < 1 - c := by linarith
  have hx0 : 0 < x0 := lt_of_lt_of_le hm0 hx0m0
  have hmpos : (0 : ℝ) < m := by linarith [h.m_ge]
  have hcm0 : 0 < c * m0 := mul_pos hcpos hm0
  have hεΛ : 0 < ε * Λ := mul_pos hε0 hΛ0
  have hA : 9 / 2 * Real.log (Δ / 4) - 4 * Real.log (c * x0 - (Δ / 2 + 1)) +
      Real.log (c * x0 + m) - 3 / 2 * Real.log m + 9 / 4 ≤
      -(3 * B) - margin + (8 * t1 + t2 + 3 / 10 ^ 7) := by
    have ha : 3 * Real.log Δ = 3 * Real.log γ + Real.log M + L2 := by
      have h1 : Real.log (Δ ^ 3) = Real.log (γ ^ 3 * M * L) := by rw [hΔ3]
      rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hγ 3) hMpos).ne' hL.ne',
        Real.log_mul (pow_pos hγ 3).ne' hMpos.ne', Real.log_pow, h.log_L] at h1
      push_cast at h1; linarith
    have ha' : Real.log (Δ / 4) = Real.log Δ - 2 * Real.log 2 := by
      rw [Real.log_div hΔ.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have hM := Real.log_le_log hMpos hMm0
    have hcm0log : Real.log (c * m0) = Real.log c + Real.log m0 := Real.log_mul hcpos.ne' hm0.ne'
    have hb := sa_log_lower hcm0 ht1_0 ht1_h hb_arg
    have hcc := sa_log_upper hcm0 ht2_0 (by positivity) hc_arg
    have hd : Real.log (ε * Λ) - 2 * (1 / 10 ^ 7) ≤ Real.log m :=
      sa_log_lower hεΛ (by norm_num) (by norm_num) (by nlinarith [h.hm_lt, h.hε_lo, h.Λ_ge])
    have hd' : Real.log (ε * Λ) = Real.log ε + L2 - Real.log m0 := by
      rw [Real.log_mul hε0.ne' hΛ0.ne', h.hΛ, Real.log_div hL.ne' hm0.ne', h.log_L]; ring
    linarith
  have hB' : 3 * Real.log (10 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0))) +
      2 * Real.log (c * x0) - Real.log (c * x0 - (Δ / 2 + 1)) - Real.log (c * x0 + m) -
      3 / 2 * Real.log (Δ / 4) + 3 / 2 * Real.log m + 3 * Real.log (3 * m) +
      2 * Real.log (2 * m) + 3 * Real.log 2 ≤ 3 * B * ((m : ℝ) + 1) + 12 * L2 := by
    have h1 : Real.log (10 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0))) =
        Real.log (10 * (1 + c) * x0) + L / ((1 - c) * x0) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have h3 : L / ((1 - c) * x0) ≤ B * ((m : ℝ) + 1) := by
      have hLΛ : L = Λ * m0 := by rw [h.hΛ, div_mul_cancel₀ L hm0.ne']
      have hΛm : Λ ≤ ((m : ℝ) + 1) / ε := by rw [le_div_iff₀ hε0]; linarith [h.hm_lt]
      rw [div_le_iff₀ (mul_pos h1c hx0), hLΛ]
      calc Λ * m0 ≤ ((m : ℝ) + 1) / ε * x0 := mul_le_mul hΛm hx0m0 hm0.le (by positivity)
        _ = (1 / ((1 - c) * ε)) * ((m : ℝ) + 1) * ((1 - c) * x0) := by
            have := h1c.ne'; field_simp
        _ ≤ B * ((m : ℝ) + 1) * ((1 - c) * x0) := by
            have h1cx : 0 ≤ (1 - c) * x0 := (mul_pos h1c hx0).le
            gcongr
    have hcx_ge : 1 / 100 * m0 ≤ c * x0 := by nlinarith only [hc0, hx0m0, hm0]
    have h10x : 10 * (1 + c) * x0 ≤ L := by nlinarith only [hc, hx02, hx0, hm0, h.m0_le_L]
    have hcxL : c * x0 ≤ L := by nlinarith only [hc, hx02, hx0, hm0, h.m0_le_L]
    have h2 := h.log_le_L2 (y := 10 * (1 + c) * x0) (by positivity) h10x
    have h4 := h.log_le_L2 (y := c * x0) (by positivity) hcxL
    have h5 : 0 ≤ Real.log (c * x0 - (Δ / 2 + 1)) :=
      Real.log_nonneg (by linarith only [hcx_ge, h.m0_ge, h.hΔ_le])
    have h6 : 0 ≤ Real.log (c * x0 + m) :=
      Real.log_nonneg (by linarith only [hcx_ge, h.m0_ge, hmpos])
    have h7 : 0 ≤ Real.log (Δ / 4) := Real.log_nonneg (by linarith only [h.hΔ_ge])
    have h3mL : 3 * (m : ℝ) ≤ L := by linarith only [h.hm_le_m0, h.m0_le_L, hm0]
    have h8 := h.log_le_L2 hmpos (by linarith only [h3mL, hmpos])
    have h9 := h.log_le_L2 (y := 3 * (m : ℝ)) (by positivity) h3mL
    have h10 := h.log_le_L2 (y := 2 * (m : ℝ)) (by positivity) (by linarith only [h3mL, hmpos])
    rw [h1]; linarith only [h2, h3, h4, h5, h6, h7, h8, h9, h10, h.hL2, Real.log_two_lt_d9]
  have hexp : stepAExponent m Δ (Δ / 2 + 1) (c * x0)
      (10 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0))) ≤
      (m : ℝ) ^ 2 * (-(3 * B) - margin + (8 * t1 + t2 + 3 / 10 ^ 7)) +
      (m : ℝ) * (3 * B * ((m : ℝ) + 1) + 12 * L2) := by
    unfold stepAExponent
    exact add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hB' (Nat.cast_nonneg _))
  refine lt_of_le_of_lt hexp ?_
  have h1 : (m : ℝ) * (10 ^ 19 * L2) ≤ (m : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h.L2_le_m (Nat.cast_nonneg m)
  have h2 : (m : ℝ) * 10 ^ 92 ≤ (m : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h.m_ge (Nat.cast_nonneg m)
  have hm2 : (m : ℝ) ^ 2 * (1 / 1000) ≤
      (m : ℝ) ^ 2 * (margin - (8 * t1 + t2 + 3 / 10 ^ 7)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hmar]) (sq_nonneg _)
  have hBm : (m : ℝ) * (3 * B) ≤ (m : ℝ) * 300 :=
    mul_le_mul_of_nonneg_left (by linarith only [hB_hi]) (Nat.cast_nonneg m)
  have h3 := Real.log_two_lt_d9
  have h4 := h.m_ge
  linarith only [h1, h2, hm2, hBm, h3, h4]

end GenRegime

/-! ## Section 1: Step B algebra (pole removal, basis expansion, coefficient floor) -/

section StepBAlgebra

open Polynomial

private lemma alg_eval_reflect {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) {u : ℝ} (hu : u ≠ 0) :
    (reflect N p).eval u = u ^ N * p.eval (1 / u) := by
  have : Invertible u := invertibleOfNonzero hu
  have hr : (reflect N p).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hp)
  have h := eval₂_reflect_mul_pow (RingHom.id ℝ) u N (reflect N p) hr
  rw [reflect_reflect, invOf_eq_inv] at h
  rw [one_div, mul_comm]; exact h.symm

private lemma alg_sum_pow_mul_coeff {n : ℕ} {D : ℝ[X]} (hD : D.natDegree < n) (w : ℝ) :
    ∑ i : Fin n, w ^ (i : ℕ) * D.coeff (i : ℕ) = D.eval w := by
  rw [eval_eq_sum_range' hD, ← Fin.sum_univ_eq_sum_range (fun i => D.coeff i * w ^ i) n]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma alg_sum_pow_mul_mul_coeff {n : ℕ} {D : ℝ[X]} (hD : D.natDegree < n) (w y : ℝ) :
    ∑ i : Fin n, w ^ (i : ℕ) * y * D.coeff (i : ℕ) = D.eval w * y := by
  rw [← alg_sum_pow_mul_coeff hD, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma alg_natDegree_reflect_comp_le {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (u0 a : ℝ) : ((reflect N p).comp (C u0 + C a * X)).natDegree ≤ N := by
  have h1 : (reflect N p).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hp)
  have h2 : (C u0 + C a * X : ℝ[X]).natDegree ≤ 1 := by rw [add_comm]; exact natDegree_linear_le
  exact (natDegree_comp_le.trans (Nat.mul_le_mul h1 h2)).trans (by simp)

private lemma alg_floor {N : ℕ} {P : ℝ[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ N) {F : ℝ}
    (hF : 0 < F) (hint : ∀ n, ∃ z : ℤ, P.coeff n = (z : ℝ) / F) (u0 : ℝ) {lam0 : ℝ}
    (hlam : 1 ≤ lam0) :
    ∃ e, e ≤ N ∧
      1 / (F * lam0 ^ N) ≤ |((reflect N P).comp (C u0 + C lam0⁻¹ * X)).coeff e| := by
  have hE0 : reflect N P ≠ 0 := fun h => hP (reflect_eq_zero_iff.mp h)
  have hEdeg : (reflect N P).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hdeg)
  have hlam0 : 0 < lam0 := lt_of_lt_of_le one_pos hlam
  have hinv : lam0⁻¹ ≠ 0 := inv_ne_zero hlam0.ne'
  have hℓdeg : (C u0 + C lam0⁻¹ * X : ℝ[X]).natDegree = 1 := by
    rw [add_comm]; exact natDegree_linear hinv
  have hℓlead : (C u0 + C lam0⁻¹ * X : ℝ[X]).leadingCoeff = lam0⁻¹ := by
    rw [add_comm]; exact leadingCoeff_linear hinv
  refine ⟨(reflect N P).natDegree, hEdeg, ?_⟩
  have hcoeff : ((reflect N P).comp (C u0 + C lam0⁻¹ * X)).coeff (reflect N P).natDegree =
      (reflect N P).leadingCoeff * lam0⁻¹ ^ (reflect N P).natDegree := by
    have h1 : ((reflect N P).comp (C u0 + C lam0⁻¹ * X)).natDegree = (reflect N P).natDegree := by
      rw [natDegree_comp, hℓdeg, mul_one]
    have h2 := leadingCoeff_comp (p := reflect N P) (q := C u0 + C lam0⁻¹ * X)
      (by rw [hℓdeg]; exact one_ne_zero)
    rw [hℓlead] at h2; rw [← h2, leadingCoeff, h1]
  rw [hcoeff, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hlam0) _)]
  obtain ⟨z, hz⟩ := hint (revAt N (reflect N P).natDegree)
  have hlc : (reflect N P).leadingCoeff = (z : ℝ) / F := by
    rw [← hz, ← coeff_reflect, coeff_natDegree]
  have hz0 : z ≠ 0 := by
    rintro rfl; exact leadingCoeff_ne_zero.mpr hE0 (by rw [hlc, Int.cast_zero, zero_div])
  have habs : 1 / F ≤ |(reflect N P).leadingCoeff| := by
    rw [hlc, abs_div, abs_of_pos hF]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hz0) hF.le
  have hpow : lam0⁻¹ ^ N ≤ lam0⁻¹ ^ (reflect N P).natDegree :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hlam0.le) (inv_le_one_of_one_le₀ hlam) hEdeg
  calc 1 / (F * lam0 ^ N) = 1 / F * lam0⁻¹ ^ N := by rw [inv_pow, one_div, one_div, mul_inv]
    _ ≤ |(reflect N P).leadingCoeff| * lam0⁻¹ ^ (reflect N P).natDegree :=
        mul_le_mul habs hpow (by positivity) (abs_nonneg _)

private lemma alg_exists_poly {m : ℕ} (m_star : ℤ) (c : Fin m → ℤ) :
    ∃ A : ℝ[X], A.natDegree ≤ m - 1 ∧
      (∀ x, A.eval x = ∑ i : Fin m, (c i : ℝ) * shiftedBinomR m_star (i : ℕ) x) ∧
      (∀ n, ∃ z : ℤ, A.coeff n = (z : ℝ) / ((m - 1).factorial : ℝ)) ∧
      ((∃ i, c i ≠ 0) → A ≠ 0) := by
  let A : ℝ[X] := ∑ i : Fin m, C (c i : ℝ) *
    (C (((i : ℕ).factorial : ℝ)⁻¹) *
      ∏ j ∈ Finset.range (i : ℕ), (X - C ((m_star : ℝ) + (j : ℝ))))
  let Q : ℤ[X] := ∑ i : Fin m,
    C (c i * (((m - 1).factorial / (i : ℕ).factorial : ℕ) : ℤ)) *
      ∏ j ∈ Finset.range (i : ℕ), (X - C (m_star + (j : ℤ)))
  have heval : ∀ x : ℝ,
      A.eval x = ∑ i : Fin m, (c i : ℝ) * shiftedBinomR m_star (i : ℕ) x := fun x => by
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [shiftedBinomR, eval_mul, eval_C, eval_prod, eval_sub, eval_X, div_eq_inv_mul]
    congr 2; exact Finset.prod_congr rfl fun _ _ => by ring
  refine ⟨A, ?_, heval, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]; omega
  · have hF : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmap : C (((m - 1).factorial : ℕ) : ℝ) * A = Q.map (Int.castRingHom ℝ) := by
      rw [Finset.mul_sum, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) ≤ m - 1 := by omega
      have hfac : ((i : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
        Polynomial.map_X, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Int.cast_add,
        Nat.cast_div (Nat.factorial_dvd_factorial hi) hfac]
      rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]; congr 2; field_simp
    intro n; refine ⟨Q.coeff n, ?_⟩
    have h := congrArg (fun p : ℝ[X] => p.coeff n) hmap
    simp only [coeff_C_mul, coeff_map, eq_intCast] at h
    rw [← h, mul_div_cancel_left₀ _ hF]
  · rintro ⟨i₀, hi₀⟩ hA0
    have h0 : (fun i : Fin m => ((c i : ℝ) : ℂ)) = 0 := by
      have hinj : Function.Injective (fun r : Fin m => (((r : ℕ) : ℝ) : ℂ)) := fun a b hab => by
        have hab' : (((a : ℕ) : ℝ) : ℂ) = (((b : ℕ) : ℝ) : ℂ) := hab
        exact Fin.ext (by exact_mod_cast hab')
      refine eq_zero_of_sum_shiftedBinomC_eq_zero (le_refl m) m_star _ hinj _ (fun r => ?_)
      have h := heval ((r : ℕ) : ℝ); rw [hA0, eval_zero] at h
      simp only [shiftedBinomC_ofReal]
      rw [← Complex.ofReal_zero, h, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun _ _ => (Complex.ofReal_mul _ _).symm
    have h1 := congrFun h0 i₀
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero, Int.cast_eq_zero] at h1
    exact hi₀ h1

/-- **Step B, pure algebra, `dn = 2`**: pole removal via reflected polynomials. -/
theorem exists_coeffs_dn2 {m : ℕ} (hm : 1 ≤ m) (m_star : ℤ) (c : Fin 3 → Fin m → ℤ)
    (u0 lam0 A0 : ℝ) (hlam : 1 ≤ lam0) (hA0 : 1 ≤ A0) (hc2 : ∃ i, c 2 i ≠ 0) :
    ∃ d : Fin (m + 2 + (m + 1) + m) → ℝ,
      (∃ s0, 1 / (((m - 1).factorial : ℝ) * lam0 ^ (m - 1)) ≤ |d s0|) ∧
      ∀ (G1 G2 : ℝ → ℝ) (w : ℝ), G2 w = G1 w ^ 2 → u0 + w / lam0 ≠ 0 →
        ∑ s, realSystem2 (m + 2) (m + 1) m G1 G2 s w * d s =
          (u0 + w / lam0) ^ (m + 1) *
            ∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) *
              shiftedBinomR m_star (i : ℕ) (1 / (u0 + w / lam0))) *
              (1 / (u0 + w / lam0) * (A0 * G1 w) + (1 / (u0 + w / lam0) - 1) / 2) ^ (j : ℕ) := by
  obtain ⟨P0, h0, he0, -, -⟩ := alg_exists_poly m_star (c 0)
  obtain ⟨P1, h1, he1, -, -⟩ := alg_exists_poly m_star (c 1)
  obtain ⟨P2, h2, he2, hint, hne⟩ := alg_exists_poly m_star (c 2)
  let B0 : ℝ[X] := P0 + C (1 / 2) * (P1 * (X - C 1)) + C (1 / 4) * (P2 * (X - C 1) ^ 2)
  let B1 : ℝ[X] := P1 + P2 * (X - C 1)
  have hB0deg : B0.natDegree ≤ m + 1 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (h0.trans (by omega))
      ((natDegree_C_mul_le _ _).trans
        ((natDegree_mul_le_of_le h1 (natDegree_X_sub_C_le 1)).trans (by omega))))
      ((natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le h2
        (natDegree_pow_le_of_le 2 (natDegree_X_sub_C_le 1))).trans (by omega)))
  have hB1deg : B1.natDegree ≤ m :=
    natDegree_add_le_of_degree_le (h1.trans (by omega))
      ((natDegree_mul_le_of_le h2 (natDegree_X_sub_C_le 1)).trans (by omega))
  let D0 := (reflect (m + 1) B0).comp (C u0 + C lam0⁻¹ * X)
  let D1 := C A0 * (reflect m B1).comp (C u0 + C lam0⁻¹ * X)
  let D2 := C (A0 ^ 2) * (reflect (m - 1) P2).comp (C u0 + C lam0⁻¹ * X)
  have hD0deg : D0.natDegree < m + 2 :=
    Nat.lt_succ_of_le (alg_natDegree_reflect_comp_le hB0deg u0 lam0⁻¹)
  have hD1deg : D1.natDegree < m + 1 := Nat.lt_succ_of_le
    ((natDegree_C_mul_le _ _).trans (alg_natDegree_reflect_comp_le hB1deg u0 lam0⁻¹))
  have hD2deg : D2.natDegree < m := by
    have : D2.natDegree ≤ m - 1 :=
      (natDegree_C_mul_le (A0 ^ 2) _).trans (alg_natDegree_reflect_comp_le h2 u0 lam0⁻¹)
    omega
  obtain ⟨e, he, hfloor⟩ :=
    alg_floor (hne hc2) h2 (Nat.cast_pos.mpr (Nat.factorial_pos _)) hint u0 hlam
  refine ⟨Fin.addCases (Fin.addCases (fun i : Fin (m + 2) => D0.coeff i)
      (fun j : Fin (m + 1) => D1.coeff j)) (fun k : Fin m => D2.coeff k),
    ⟨Fin.natAdd _ ⟨e, by omega⟩, ?_⟩, fun G1 G2 w hG hu => ?_⟩
  · have hA2 : 1 ≤ A0 ^ 2 := one_le_pow₀ hA0
    simp only [Fin.addCases_right, D2, coeff_C_mul, abs_mul,
      abs_of_pos (lt_of_lt_of_le one_pos hA2)]
    exact hfloor.trans (le_mul_of_one_le_left (abs_nonneg _) hA2)
  · have hℓ : (C u0 + C lam0⁻¹ * X : ℝ[X]).eval w = u0 + w / lam0 := by
      simp [div_eq_inv_mul]
    rw [realSystem2_eq_addCases, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [alg_sum_pow_mul_coeff hD0deg, alg_sum_pow_mul_mul_coeff hD1deg,
      alg_sum_pow_mul_mul_coeff hD2deg, hG, Fin.sum_univ_three, ← he0, ← he1, ← he2]
    simp only [D0, D1, D2, B0, B1, eval_mul, eval_C, eval_comp, hℓ, alg_eval_reflect hB0deg hu,
      alg_eval_reflect hB1deg hu, alg_eval_reflect h2 hu, eval_add, eval_sub, eval_pow, eval_X,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    generalize u0 + w / lam0 = u at hu ⊢
    generalize P0.eval (1 / u) = p0; generalize P1.eval (1 / u) = p1
    generalize P2.eval (1 / u) = p2
    field_simp; ring

/-- **Step B, pure algebra, `dn = 1`**: pole removal when the `y ^ 2` coefficients vanish. -/
theorem exists_coeffs_dn1 {m : ℕ} (hm : 1 ≤ m) (m_star : ℤ) (c : Fin 3 → Fin m → ℤ)
    (u0 lam0 A0 : ℝ) (hlam : 1 ≤ lam0) (hA0 : 1 ≤ A0) (hc2 : ∀ i, c 2 i = 0)
    (hc1 : ∃ i, c 1 i ≠ 0) :
    ∃ d : Fin (m + 1 + m) → ℝ,
      (∃ s0, 1 / (((m - 1).factorial : ℝ) * lam0 ^ (m - 1)) ≤ |d s0|) ∧
      ∀ (G1 : ℝ → ℝ) (w : ℝ), u0 + w / lam0 ≠ 0 →
        ∑ s, realSystem1 (m + 1) m G1 s w * d s =
          (u0 + w / lam0) ^ m *
            ∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) *
              shiftedBinomR m_star (i : ℕ) (1 / (u0 + w / lam0))) *
              (1 / (u0 + w / lam0) * (A0 * G1 w) + (1 / (u0 + w / lam0) - 1) / 2) ^ (j : ℕ) := by
  obtain ⟨P0, h0, he0, -, -⟩ := alg_exists_poly m_star (c 0)
  obtain ⟨P1, h1, he1, hint, hne⟩ := alg_exists_poly m_star (c 1)
  let B0 : ℝ[X] := P0 + C (1 / 2) * (P1 * (X - C 1))
  have hB0deg : B0.natDegree ≤ m :=
    natDegree_add_le_of_degree_le (h0.trans (by omega))
      ((natDegree_C_mul_le _ _).trans
        ((natDegree_mul_le_of_le h1 (natDegree_X_sub_C_le 1)).trans (by omega)))
  let D0 := (reflect m B0).comp (C u0 + C lam0⁻¹ * X)
  let D1 := C A0 * (reflect (m - 1) P1).comp (C u0 + C lam0⁻¹ * X)
  have hD0deg : D0.natDegree < m + 1 :=
    Nat.lt_succ_of_le (alg_natDegree_reflect_comp_le hB0deg u0 lam0⁻¹)
  have hD1deg : D1.natDegree < m := by
    have : D1.natDegree ≤ m - 1 :=
      (natDegree_C_mul_le A0 _).trans (alg_natDegree_reflect_comp_le h1 u0 lam0⁻¹)
    omega
  obtain ⟨e, he, hfloor⟩ :=
    alg_floor (hne hc1) h1 (Nat.cast_pos.mpr (Nat.factorial_pos _)) hint u0 hlam
  refine ⟨Fin.addCases (fun i : Fin (m + 1) => D0.coeff i) (fun j : Fin m => D1.coeff j),
    ⟨Fin.natAdd _ ⟨e, by omega⟩, ?_⟩, fun G1 w hu => ?_⟩
  · simp only [Fin.addCases_right, D1, coeff_C_mul, abs_mul,
      abs_of_pos (lt_of_lt_of_le one_pos hA0)]
    exact hfloor.trans (le_mul_of_one_le_left (abs_nonneg _) hA0)
  · have hℓ : (C u0 + C lam0⁻¹ * X : ℝ[X]).eval w = u0 + w / lam0 := by
      simp [div_eq_inv_mul]
    have hz : ∑ i : Fin m, (c 2 i : ℝ) *
        shiftedBinomR m_star (i : ℕ) (1 / (u0 + w / lam0)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc2 i, Int.cast_zero, zero_mul]
    rw [realSystem1_eq_addCases, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [alg_sum_pow_mul_coeff hD0deg, alg_sum_pow_mul_mul_coeff hD1deg, Fin.sum_univ_three,
      hz, ← he0, ← he1]
    simp only [D0, D1, B0, eval_mul, eval_C, eval_comp, hℓ, alg_eval_reflect hB0deg hu,
      alg_eval_reflect h1 hu, eval_add, eval_sub, eval_X,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, zero_mul, add_zero]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    generalize u0 + w / lam0 = u at hu ⊢
    generalize P0.eval (1 / u) = p0; generalize P1.eval (1 / u) = p1
    field_simp; ring

end StepBAlgebra

/-! ## Section 2: Shared Step A + Step B core on `GenRegime` -/

/-- Exact value of `GhatC` at a local node `lam0 * (1 / x - u0)` when `nKC` is real. -/
lemma ghatC_node (L : ℝ) (K : ℕ) {u0 x n : ℝ} (hu0 : 0 < u0) (hx : 0 < x)
    (hlam : deriv (gReal L) u0 ≠ 0) (hn : nKC L K (x : ℂ) = (n : ℂ)) :
    GhatC L K u0 ((deriv (gReal L) u0 * (1 / x - u0) : ℝ) : ℂ) =
      (((1 / x * n - (1 - 1 / x) / 2) /
        (u0 * Real.exp ((L + Analytic.logFact (1 / u0)) / (1 / u0))) : ℝ) : ℂ) := by
  have h1u : 0 < 1 / u0 := by positivity
  have hlamC : ((deriv (gReal L) u0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have harg : (u0 : ℂ) + ((deriv (gReal L) u0 * (1 / x - u0) : ℝ) : ℂ) /
      ((deriv (gReal L) u0 : ℝ) : ℂ) = ((1 / x : ℝ) : ℂ) := by push_cast; field_simp; ring
  have hinv : (1 : ℂ) / ((1 / x : ℝ) : ℂ) = (x : ℂ) := by push_cast; field_simp
  unfold GhatC GtildeC
  rw [harg, hinv, hn, F0C_ofReal L h1u]; push_cast; ring

/-- Bound on `|∑ i, c_i binom(x - m_star, i)|` for Step A residual estimates. -/
lemma sum_shiftedBinomR_le {m : ℕ} (m_star : ℤ) (a : Fin m → ℤ) {x δ Cmax : ℝ}
    (hδm : 1 ≤ δ + (m : ℝ)) (hx : |x - (m_star : ℝ)| ≤ δ) (hCmax : 0 ≤ Cmax)
    (hc : ∀ i, |(a i : ℝ)| ≤ Cmax) :
    |∑ i : Fin m, (a i : ℝ) * shiftedBinomR m_star (i : ℕ) x| ≤
      (m : ℝ) * Cmax * (δ + (m : ℝ)) ^ m := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hx
  have hbin : ∀ i : Fin m, |shiftedBinomR m_star (i : ℕ) x| ≤ (δ + (m : ℝ)) ^ m := fun i => by
    refine (abs_shiftedBinomR_le m_star i x).trans ?_
    have hi' : ((i : ℕ) : ℝ) ≤ m := by exact_mod_cast i.isLt.le
    have h1 : (|x - (m_star : ℝ)| + ((i : ℕ) : ℝ)) ^ (i : ℕ) ≤ (δ + m) ^ (i : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : (δ + (m : ℝ)) ^ (i : ℕ) ≤ (δ + (m : ℝ)) ^ m := pow_le_pow_right₀ hδm i.isLt.le
    have h3 : (1 : ℝ) ≤ ((i : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    exact (div_le_self (by positivity) h3).trans (h1.trans h2)
  calc |∑ i : Fin m, (a i : ℝ) * shiftedBinomR m_star (i : ℕ) x|
      ≤ ∑ i : Fin m, |(a i : ℝ) * shiftedBinomR m_star (i : ℕ) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, Cmax * (δ + (m : ℝ)) ^ m := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hc i) (hbin i) (abs_nonneg _) hCmax
    _ = (m : ℝ) * Cmax * (δ + (m : ℝ)) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma quad_residual_le {m : ℕ} (m_star : ℤ) (c : Fin 3 → Fin m → ℤ)
    {x y n δ Cmax Y ε : ℝ} (hδm : 1 ≤ δ + (m : ℝ)) (hx : |x - (m_star : ℝ)| ≤ δ)
    (hCmax : 0 ≤ Cmax) (hc : ∀ j i, |(c j i : ℝ)| ≤ Cmax)
    (hrel : ∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) x) *
      y ^ (j : ℕ) = 0)
    (hy : |y| ≤ Y) (hn : |y - n| ≤ ε) :
    |∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) x) * n ^ (j : ℕ)| ≤
      (m : ℝ) * Cmax * (δ + (m : ℝ)) ^ m * (1 + 2 * Y + ε) * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hn
  set T : ℝ := (m : ℝ) * Cmax * (δ + (m : ℝ)) ^ m
  have hT0 : 0 ≤ T := by positivity
  have h1 := sum_shiftedBinomR_le m_star (c 1) hδm hx hCmax (hc 1)
  have h2 := sum_shiftedBinomR_le m_star (c 2) hδm hx hCmax (hc 2)
  rw [Fin.sum_univ_three] at hrel ⊢
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one] at hrel ⊢
  generalize (∑ i : Fin m, (c 0 i : ℝ) * shiftedBinomR m_star (i : ℕ) x) = a0 at hrel ⊢
  generalize (∑ i : Fin m, (c 1 i : ℝ) * shiftedBinomR m_star (i : ℕ) x) = a1 at hrel h1 ⊢
  generalize (∑ i : Fin m, (c 2 i : ℝ) * shiftedBinomR m_star (i : ℕ) x) = a2 at hrel h2 ⊢
  have e : a0 + a1 * n + a2 * n ^ 2 = a1 * (n - y) + a2 * ((n - y) * (n + y)) := by
    have : a0 = -(a1 * y + a2 * y ^ 2) := by linarith
    rw [this]; ring
  have hny : |n - y| ≤ ε := by rwa [abs_sub_comm]
  have hnpy : |n + y| ≤ 2 * Y + ε := by
    have := abs_sub_abs_le_abs_sub n y
    exact (abs_add_le n y).trans (by linarith)
  rw [e]
  calc |a1 * (n - y) + a2 * ((n - y) * (n + y))|
      ≤ |a1 * (n - y)| + |a2 * ((n - y) * (n + y))| := abs_add_le _ _
    _ ≤ T * ε + T * (ε * (2 * Y + ε)) := by
        rw [abs_mul, abs_mul, abs_mul]
        exact add_le_add (mul_le_mul h1 hny (abs_nonneg _) hT0)
          (mul_le_mul h2 (mul_le_mul hny hnpy (abs_nonneg _) hε0) (by positivity) hT0)
    _ = T * (1 + 2 * Y + ε) * ε := by ring

/-- Shared analytic setup for Step A on any `GenRegime` and any `N` solutions in `[m0, m0 + Δ]`. -/
lemma GenRegime.stepA_setup {L L2 Λ m0 Δ ε c : ℝ} {m K t N : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K) (ht2 : 2 ≤ t) (hL : L = Real.log (t : ℝ))
    (hc0 : 1 / 100 ≤ c) (hc : c ≤ 1 / 5) (xs ys : Fin N → ℕ)
    (hsol : ∀ r, (ys r, xs r) ∈ leftHalfSet t)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + Δ)) :
    let m_star : ℤ := ⌊m0 + Δ / 2⌋
    let x0 : ℝ := (m_star : ℝ)
    let εy : ℝ := Real.exp (-(9 / 10) * (K : ℝ) * Λ)
    let Ymax : ℝ := Real.exp (Λ + L2)
    (0 : ℝ) ≤ Δ / 2 + 1 ∧ Δ / 2 + 1 < c * x0 ∧
    0 < 10 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0)) ∧
    DifferentiableOn ℂ (nKC L K) (Metric.closedBall (m_star : ℂ) (c * x0)) ∧
    (∀ z ∈ Metric.sphere (m_star : ℂ) (c * x0),
      ‖nKC L K z‖ ≤ 10 * (1 + c) * x0 * Real.exp (L / ((1 - c) * x0))) ∧
    (∀ r, |((xs r : ℤ) : ℝ) - (m_star : ℝ)| ≤ Δ / 2 + 1) ∧
    (∀ r, |((ys r : ℤ) : ℝ)| ≤ Ymax) ∧
    (∀ r, |(ys r : ℝ) - (nKC L K (xs r : ℂ)).re| ≤ εy) ∧
    (∀ r, ‖(((ys r : ℤ) : ℂ) - nKC L K ((xs r : ℤ) : ℂ))‖ ≤ εy) := by
  intro m_star x0 εy Ymax
  obtain ⟨hx0_lo, hx0_hi, -, -⟩ := hnum.center_facts
  obtain ⟨hx0_ge, -, -⟩ := hnum.x0_facts hx0_lo hx0_hi
  have hx0_pos : 0 < x0 := by linarith [hnum.m0_ge]
  have hxpos : ∀ r, (0 : ℝ) < (xs r : ℝ) := fun r => by linarith [(hI r).1, hnum.hm0pos]
  have hx2 : ∀ r, 2 ≤ xs r := fun r => by
    exact_mod_cast (by linarith [(hI r).1, hnum.m0_ge] : (2 : ℝ) ≤ xs r)
  have hsolb : ∀ r, 16 * xs r ≤ ys r ∧ (ys r : ℝ) ≤ Ymax ∧
      256 * (ys r : ℝ) * (8 * (xs r : ℝ) / (ys r : ℝ)) ^ (K + 1) ≤ εy :=
    fun r => hnum.solution_bounds hL (hsol r).1 (hsol r).2 (hI r).1 (hI r).2
  have hacc : ∀ r, |(ys r : ℝ) - (nKC L K (xs r : ℂ)).re| ≤ εy := fun r => by
    rw [hL]; exact (abs_nat_sub_nKC_re_le ht2 (hx2 r) (hsolb r).1 (hsol r).1).trans (hsolb r).2.2
  have hreal : ∀ r, (nKC L K (xs r : ℂ)).im = 0 := fun r => by
    simpa [Complex.ofReal_natCast] using im_nKC_ofReal L K (hxpos r)
  have hcenter : ((m_star : ℤ) : ℂ) = ((x0 : ℝ) : ℂ) := by push_cast [x0]; rfl
  have hcx0 : 1 / 100 * m0 ≤ c * x0 := by nlinarith
  refine ⟨by linarith [hnum.hΔpos], by linarith [hnum.hΔ_le, hnum.m0_ge], by positivity, ?_,
    fun z hz => hnum.norm_nKC_le_on_disk (by linarith) hc hx0_lo hx0_hi
      (by rw [← hcenter]; exact Metric.sphere_subset_closedBall hz),
    fun r => by push_cast; exact abs_le.mpr ⟨by linarith [(hI r).1], by linarith [(hI r).2]⟩,
    fun r => by push_cast; rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (hsolb r).2.1,
    hacc, fun r => ?_⟩
  · refine differentiableOn_nKC L K fun z hz => ?_
    have h1 : ‖z - (x0 : ℂ)‖ ≤ c * x0 := by
      rw [← hcenter, ← dist_eq_norm]; exact Metric.mem_closedBall.mp hz
    have h2 : |z.re - x0| ≤ c * x0 := by
      simpa using (Complex.abs_re_le_norm (z - (x0 : ℂ))).trans h1
    nlinarith [(abs_le.mp h2).1, hnum.m0_ge]
  · have h1 : (((ys r : ℤ) : ℂ) - nKC L K ((xs r : ℤ) : ℂ)) =
        (((ys r : ℝ) - (nKC L K (xs r : ℂ)).re : ℝ) : ℂ) := by
      push_cast; apply Complex.ext <;> simp [hreal r]
    rw [h1, Complex.norm_real, Real.norm_eq_abs]; exact hacc r

/-- Shared Step B node-evaluation bridge on any `GenRegime`. -/
lemma GenRegime.stepB_bridge {L L2 Λ m0 Δ ε : ℝ} {m K N : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K) (xs : Fin N → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + Δ)) :
    let m_star : ℤ := ⌊m0 + Δ / 2⌋
    let u0 : ℝ := 1 / (m_star : ℝ)
    let lam0 : ℝ := deriv (gReal L) u0
    let A0 : ℝ := u0 * Real.exp ((L + Analytic.logFact (1 / u0)) / (1 / u0))
    let G1 : ℝ → ℝ := fun w => (GhatC L K u0 (w : ℂ)).re
    let G2 : ℝ → ℝ := fun w => ((GhatC L K u0 (w : ℂ)) ^ 2).re
    1 ≤ lam0 ∧ 1 ≤ A0 ∧
    Real.exp (-4 * (m : ℝ) * L2) ≤ 1 / (((m - 1).factorial : ℝ) * lam0 ^ (m - 1)) ∧
    (∀ r, G2 (lam0 * (1 / (xs r : ℝ) - u0)) = G1 (lam0 * (1 / (xs r : ℝ) - u0)) ^ 2) ∧
    (∀ r, u0 + lam0 * (1 / (xs r : ℝ) - u0) / lam0 = 1 / (xs r : ℝ)) ∧
    (∀ r, u0 + lam0 * (1 / (xs r : ℝ) - u0) / lam0 ≠ 0) ∧
    (∀ r, (xs r : ℝ) * (A0 * G1 (lam0 * (1 / (xs r : ℝ) - u0))) + ((xs r : ℝ) - 1) / 2 =
      (nKC L K (xs r : ℂ)).re) ∧
    (∀ r (k : ℕ), |(1 / (xs r : ℝ)) ^ k| ≤ 1) := by
  intro m_star u0 lam0 A0 G1 G2
  obtain ⟨hx0_lo, hx0_hi, hlam_gt, hlam_lt⟩ := hnum.center_facts
  obtain ⟨hx0_ge, -, -⟩ := hnum.x0_facts hx0_lo hx0_hi
  have hx0pos : (0 : ℝ) < (m_star : ℝ) := by linarith [hnum.m0_ge]
  have hu0pos : 0 < u0 := by positivity
  have hL1 : 1 ≤ L := by linarith [hnum.L_ge]
  have hlam1 : 1 ≤ lam0 := by linarith
  have hlam_ne : lam0 ≠ 0 := by linarith
  have hA0 : 1 ≤ A0 := by
    have h1 : 1 / u0 = (m_star : ℝ) := by dsimp [u0]; rw [one_div_one_div]
    dsimp [A0]; rw [h1]; exact hnum.one_le_A0 hx0_lo hx0_hi
  have hA0pos : 0 < A0 := lt_of_lt_of_le one_pos hA0
  have hxpos : ∀ r, (0 : ℝ) < (xs r : ℝ) := fun r => by linarith [(hI r).1, hnum.hm0pos]
  have hx1 : ∀ r, (1 : ℝ) ≤ (xs r : ℝ) := fun r => by linarith [(hI r).1, hnum.m0_ge]
  have hGhat : ∀ r, GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ) =
      (((1 / (xs r : ℝ) * (nKC L K (xs r : ℂ)).re - (1 - 1 / (xs r : ℝ)) / 2) / A0 : ℝ) : ℂ) := by
    intro r
    have him : (nKC L K ((xs r : ℝ) : ℂ)).im = 0 := im_nKC_ofReal L K (hxpos r)
    have hn : nKC L K ((xs r : ℝ) : ℂ) = (((nKC L K (xs r : ℂ)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_natCast] at him ⊢; exact Complex.ext rfl (by simp [him])
    exact ghatC_node L K hu0pos (hxpos r) hlam_ne hn
  have hu : ∀ r, u0 + lam0 * (1 / (xs r : ℝ) - u0) / lam0 = 1 / (xs r : ℝ) := fun r => by
    field_simp; ring
  refine ⟨hlam1, hA0, hnum.floor_le hlam1 hlam_lt.le,
    fun r => by dsimp [G1, G2]; rw [hGhat r, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_re],
    hu, fun r => by rw [hu r]; exact (one_div_pos.mpr (hxpos r)).ne',
    fun r => by
      have hG1 : A0 * G1 (lam0 * (1 / (xs r : ℝ) - u0)) =
          1 / (xs r : ℝ) * (nKC L K (xs r : ℂ)).re - (1 - 1 / (xs r : ℝ)) / 2 := by
        dsimp [G1]; rw [hGhat r, Complex.ofReal_re, mul_div_cancel₀ _ hA0pos.ne']
      have hx := (hxpos r).ne'; rw [hG1]; field_simp; ring,
    fun r k => by
      rw [abs_pow, abs_of_pos (one_div_pos.mpr (hxpos r))]
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (hxpos r)]; exact hx1 r)⟩

/-- Unified Step A + Step B (`d_n = 2`) local relation theorem on any `GenRegime`. -/
theorem GenRegime.stepAB_local_relation_dn2 {L L2 Λ m0 Δ ε c : ℝ} {m K t : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K) (ht2 : 2 ≤ t) (hL : L = Real.log (t : ℝ))
    (hc0 : 1 / 100 ≤ c) (hc : c ≤ 1 / 5)
    (hstepA : stepAExponent m Δ (Δ / 2 + 1) (c * ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ))
      (10 * (1 + c) * ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ) *
        Real.exp (L / ((1 - c) * ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)))) < -Real.log 2)
    (xs ys : Fin (3 * m + 3) → ℕ) (hxs : StrictMono xs)
    (hsol : ∀ r, (ys r, xs r) ∈ leftHalfSet t)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + Δ)) :
    let u0 : ℝ := 1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)
    let lam0 : ℝ := deriv (gReal L) u0
    let G1 : ℝ → ℝ := fun w => (GhatC L K u0 (w : ℂ)).re
    let G2 : ℝ → ℝ := fun w => ((GhatC L K u0 (w : ℂ)) ^ 2).re
    let nodes : Fin (3 * m + 3) → ℝ := fun r' => lam0 * (1 / (xs (Fin.rev r') : ℝ) - u0)
    (∃ d : Fin (m + 2 + (m + 1) + m) → ℝ,
      (∃ s0, Real.exp (-4 * (m : ℝ) * L2) ≤ |d s0|) ∧
      ∀ r' : Fin (m + 2 + (m + 1) + m),
        |∑ s, realSystem2 (m + 2) (m + 1) m G1 G2 s (nodes (Fin.cast (by omega) r')) * d s| ≤
          Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2)) ∨
    (∃ d : Fin (m + 1 + m) → ℝ,
      (∃ s0, Real.exp (-4 * (m : ℝ) * L2) ≤ |d s0|) ∧
      ∀ r' : Fin (m + 1 + m),
        |∑ s, realSystem1 (m + 1) m G1 s (nodes (Fin.castLE (by omega) r')) * d s| ≤
          Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2)) := by
  intro u0 lam0 G1 G2 nodes
  set m_star : ℤ := ⌊m0 + Δ / 2⌋
  have hm1 : 1 ≤ m := hnum.one_le_m
  obtain ⟨hδ0, hδR, hBfpos, hf, hBf, hxdiff, hybd, hacc, herrC⟩ :=
    hnum.stepA_setup ht2 hL hc0 hc xs ys hsol hI
  obtain ⟨c_rel, hc_ne, hrel, hcbd⟩ := exists_int_quad_relation_of_interval hm1 m_star (a := m0)
    (Y_max := Real.exp (Λ + L2)) (ε_y := Real.exp (-(9 / 10) * (K : ℝ) * Λ))
    hnum.hΔpos hδ0 hδR hf subset_rfl hBf
    (fun r => (xs r : ℤ)) (fun r => (ys r : ℤ)) (fun _ _ hij => Int.ofNat_lt.mpr (hxs hij))
    (fun r => by simpa using hI r) hxdiff hybd herrC
    (stepABound_lt_half hm1 hnum.hΔpos hδ0 hδR hBfpos hstepA)
    (stepAPert_lt_half hm1 hδ0 (Real.exp_pos _) hnum.pert_exponent_lt_dn2)
  obtain ⟨i0, hi0⟩ := exists_ne_zero_of_int_quad_relation (by omega : m ≤ 3 * m + 3) m_star
    (fun r => (xs r : ℤ)) (fun r => (ys r : ℤ))
    (fun _ _ hab => hxs.injective (Int.natCast_inj.mp hab)) c_rel hc_ne hrel
  have hres : ∀ r, |∑ j : Fin 3, (∑ i : Fin m, (c_rel j i : ℝ) *
      shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ)| ≤
      Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := fun r => by
    have hrel' := hrel r; simp only [Int.cast_natCast] at hrel'
    have hδm : (1 : ℝ) ≤ Δ / 2 + 1 + (m : ℝ) := by linarith [hnum.hΔpos, Nat.cast_nonneg (α := ℝ) m]
    have hxδ : |(xs r : ℝ) - (m_star : ℝ)| ≤ Δ / 2 + 1 := by simpa using hxdiff r
    have hy : |(ys r : ℝ)| ≤ Real.exp (Λ + L2) := by simpa using hybd r
    exact (quad_residual_le m_star c_rel hδm hxδ (by positivity) hcbd hrel' hy (hacc r)).trans
      hnum.residual_le_dn2
  obtain ⟨hlam1, hA0, hfloor, hG2, hu, hune, hn, hpow⟩ := hnum.stepB_bridge xs hI
  set A0 : ℝ := u0 * Real.exp ((L + Analytic.logFact (1 / u0)) / (1 / u0))
  by_cases hc2 : ∃ i, c_rel 2 i ≠ 0
  · left
    obtain ⟨d, ⟨s0, hs0⟩, hev⟩ := exists_coeffs_dn2 hm1 m_star c_rel u0 lam0 A0 hlam1 hA0 hc2
    refine ⟨d, ⟨s0, hfloor.trans hs0⟩, fun r' => ?_⟩
    set r : Fin (3 * m + 3) := Fin.rev (Fin.cast (by omega) r')
    rw [show nodes (Fin.cast (by omega) r') = lam0 * (1 / (xs r : ℝ) - u0) from rfl,
      hev G1 G2 _ (hG2 r) (hune r), hu r, one_div_one_div, hn r, abs_mul]
    simpa [one_mul] using mul_le_mul (hpow r (m + 1)) (hres r) (abs_nonneg _) zero_le_one
  · right; push Not at hc2
    have hc1 : ∃ i, c_rel 1 i ≠ 0 := ⟨i0, hi0.resolve_right (by simp [hc2 i0])⟩
    obtain ⟨d, ⟨s0, hs0⟩, hev⟩ := exists_coeffs_dn1 hm1 m_star c_rel u0 lam0 A0 hlam1 hA0 hc2 hc1
    refine ⟨d, ⟨s0, hfloor.trans hs0⟩, fun r' => ?_⟩
    set r : Fin (3 * m + 3) := Fin.rev (Fin.castLE (by omega) r')
    rw [show nodes (Fin.castLE (by omega) r') = lam0 * (1 / (xs r : ℝ) - u0) from rfl,
      hev G1 _ (hune r), hu r, one_div_one_div, hn r, abs_mul]
    simpa [one_mul] using mul_le_mul (hpow r m) (hres r) (abs_nonneg _) zero_le_one

/-! ## Section 3: Canonical `StepAB` parameters, regime, and exports -/

/-- The degree parameter `ε = 190 / 2701`. -/
noncomputable def epsParam : ℝ := 190 / 2701

/-- The Cauchy disk ratio `c = 3 / 50`. -/
noncomputable def cDisk : ℝ := 3 / 50

/-- The subinterval width constant `γ = 63 / 10000000`. -/
noncomputable def gammaWidth : ℝ := 63 / 10000000

/-- The lower threshold constant `C_* = 3550`. -/
noncomputable def cStar : ℝ := 3550

/-- The subinterval width `Δ_M = γ * M ^ (1 / 3) * L ^ (1 / 3)`. -/
noncomputable def subWidth (L M : ℝ) : ℝ :=
  gammaWidth * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)

/-- The degree `m = ⌊ε * L / m0⌋`. -/
noncomputable def mDeg (L m0 : ℝ) : ℕ := Nat.floor (epsParam * L / m0)

/-- The Bernoulli truncation order `K = ⌈200 * (m + m ^ 2 * log L / (L / m0))⌉`. -/
noncomputable def kOrder (L m0 : ℝ) : ℕ :=
  Nat.ceil (200 * ((mDeg L m0 : ℝ) + (mDeg L m0 : ℝ) ^ 2 * Real.log L / (L / m0)))

/-- The subinterval regime hypotheses for `t`, the dyadic scale `M` and the left endpoint `m0`. -/
structure InSubintervalRegime (t : ℕ) (M m0 : ℝ) : Prop where
  ht : 16 ≤ t
  hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))
  hM : cStar * Real.sqrt (Real.log (t : ℝ)) ≤ M
  hMm0 : M ≤ m0
  hm0M : m0 ≤ 2 * M
  hm0 : m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)

/-- Normalized numeric form of the regime. -/
structure RegimeNum (L L2 Λ M m0 Δ : ℝ) (m K : ℕ) : Prop where
  hL2 : (10 : ℝ) ^ 73 ≤ L2
  hLexp : L = Real.exp L2
  hΛ : Λ = L / m0
  hMpos : 0 < M
  hM : 3550 ^ 2 * L ≤ M ^ 2
  hMm0 : M ≤ m0
  hm0M : m0 ≤ 2 * M
  hL2Λ : (10 : ℝ) ^ 22 * L2 ≤ Λ
  hm_le : (m : ℝ) ≤ epsParam * Λ
  hm_lt : epsParam * Λ < (m : ℝ) + 1
  hΔpos : 0 < Δ
  hΔ3 : Δ ^ 3 = gammaWidth ^ 3 * M * L
  hK_ge : 200 * ((m : ℝ) + (m : ℝ) ^ 2 * L2 / Λ) ≤ (K : ℝ)
  hK_lt : (K : ℝ) < 200 * ((m : ℝ) + (m : ℝ) ^ 2 * L2 / Λ) + 1

/-- The regime implies its normalized numeric form. -/
theorem regimeNum_of_inSubintervalRegime {t : ℕ} {M m0 : ℝ} (h : InSubintervalRegime t M m0) :
    RegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ))) (Real.log (t : ℝ) / m0) M m0
      (subWidth (Real.log (t : ℝ)) M) (mDeg (Real.log (t : ℝ)) m0)
      (kOrder (Real.log (t : ℝ)) m0) := by
  have ht : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h.ht
  have hL1 : 1 < Real.log (t : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_three]
  set L := Real.log (t : ℝ)
  have hL : 0 < L := by linarith
  have hL2pos : 0 < Real.log L := Real.log_pos hL1
  have hL2 : (10 : ℝ) ^ 73 ≤ Real.log L := by
    have h1 := rg_exp_ge h.hL3; rwa [Real.exp_log hL2pos] at h1
  have hcs : 0 < cStar * Real.sqrt L := mul_pos (by unfold cStar; norm_num) (Real.sqrt_pos.mpr hL)
  have hMpos : 0 < M := lt_of_lt_of_le hcs h.hM
  have hm0pos : 0 < m0 := lt_of_lt_of_le hMpos h.hMm0
  have hm_nn : 0 ≤ epsParam * L / m0 :=
    div_nonneg (mul_nonneg (by unfold epsParam; norm_num) hL.le) hm0pos.le
  have hK_nn : 0 ≤ 200 * ((mDeg L m0 : ℝ) + (mDeg L m0 : ℝ) ^ 2 * Real.log L / (L / m0)) := by
    positivity
  refine ⟨hL2, (Real.exp_log hL).symm, rfl, hMpos, ?_, h.hMm0, h.hm0M, ?_, ?_, ?_, ?_, ?_,
    Nat.le_ceil _, Nat.ceil_lt_add_one hK_nn⟩
  · have h1 := pow_le_pow_left₀ hcs.le h.hM 2
    rw [mul_pow, Real.sq_sqrt hL.le] at h1; exact h1
  · have h43 := mul_le_mul_of_nonneg_left (rg_rpow_four_thirds hL2) hm0pos.le
    have hm0 := h.hm0
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL2pos _)] at hm0
    rw [le_div_iff₀ hm0pos]; linarith
  · unfold mDeg; rw [← mul_div_assoc]; exact Nat.floor_le hm_nn
  · unfold mDeg; rw [← mul_div_assoc]; exact Nat.lt_floor_add_one _
  · exact mul_pos (mul_pos (by unfold gammaWidth; norm_num) (Real.rpow_pos_of_pos hMpos _))
      (Real.rpow_pos_of_pos hL _)
  · unfold subWidth; rw [mul_pow, mul_pow, rg_cube hMpos.le, rg_cube hL.le]

namespace RegimeNum

variable {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}

theorem L_pos (h : RegimeNum L L2 Λ M m0 Δ m K) : 0 < L := by
  rw [h.hLexp]; exact Real.exp_pos L2

theorem log_L (h : RegimeNum L L2 Λ M m0 Δ m K) : Real.log L = L2 := by
  rw [h.hLexp, Real.log_exp]

theorem L2_sq_le_L (h : RegimeNum L L2 Λ M m0 Δ m K) : L2 ^ 2 ≤ L := by
  have h6 : (6 : ℝ) ≤ L2 := le_trans (by norm_num) h.hL2
  have h1 := Real.pow_div_factorial_le_exp L2 (by linarith) 3
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3, ← h.hLexp, div_le_iff₀ (by norm_num)] at h1
  linarith [mul_nonneg (sq_nonneg L2) (sub_nonneg.mpr h6)]

theorem m0_pos (h : RegimeNum L L2 Λ M m0 Δ m K) : 0 < m0 := lt_of_lt_of_le h.hMpos h.hMm0

theorem L_le_m0_sq (h : RegimeNum L L2 Λ M m0 Δ m K) : 3550 ^ 2 * L ≤ m0 ^ 2 :=
  le_trans h.hM (pow_le_pow_left₀ h.hMpos.le h.hMm0 2)

theorem m_le_m0 (h : RegimeNum L L2 Λ M m0 Δ m K) : (m : ℝ) ≤ 6 / 10 ^ 9 * m0 := by
  have hm0 := h.m0_pos
  have h1 := mul_le_mul_of_nonneg_right h.hm_le hm0.le
  have h3 : Λ * m0 = L := by rw [h.hΛ, div_mul_cancel₀ _ hm0.ne']
  unfold epsParam at h1
  refine le_of_mul_le_mul_right (a := m0) ?_ hm0
  linarith [h.L_le_m0_sq, sq_nonneg m0]

theorem Δ_le_M (h : RegimeNum L L2 Λ M m0 Δ m K) : Δ ≤ 3 / 10 ^ 8 * M := by
  have hM := h.hMpos
  have h2 := mul_le_mul_of_nonneg_left h.hM hM.le
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [h.hΔ3]; unfold gammaWidth; nlinarith [pow_pos hM 3]

theorem Δ_le_m0 (h : RegimeNum L L2 Λ M m0 Δ m K) : Δ ≤ 3 / 10 ^ 8 * m0 := by
  linarith [h.Δ_le_M, h.hMm0]

theorem Δ_ge (h : RegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 20 ≤ Δ := by
  have hL : (10 : ℝ) ^ 146 ≤ L := by
    have := pow_le_pow_left₀ (by positivity) h.hL2 2; linarith [h.L2_sq_le_L]
  have hM1 : 1 ≤ M :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h.hMpos.le (by linarith [h.hM])
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) h.hΔpos.le ?_
  rw [h.hΔ3]; unfold gammaWidth
  nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (by linarith : (0 : ℝ) ≤ L)]

theorem toGen (h : RegimeNum L L2 Λ M m0 Δ m K) : GenRegime L L2 Λ m0 Δ epsParam m K :=
  ⟨h.hL2, h.hLexp, h.hΛ, h.m0_pos, by linarith [h.L_le_m0_sq, h.L_pos], h.hL2Λ,
    by unfold epsParam; norm_num, by unfold epsParam; norm_num, h.hm_le, h.hm_lt,
    h.hΔpos, h.Δ_ge, by linarith [h.Δ_le_m0, h.m0_pos], by linarith [h.m_le_m0, h.m0_pos],
    h.hK_ge, h.hK_lt⟩

theorem m0_le_L (h : RegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 95 * m0 ≤ L := h.toGen.m0_le_L
theorem m_ge (h : RegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 93 ≤ (m : ℝ) := by
  have h1 := h.toGen.Λ_ge; have h2 := h.hm_lt; unfold epsParam at h2; linarith
theorem one_le_m (h : RegimeNum L L2 Λ M m0 Δ m K) : 1 ≤ m := h.toGen.one_le_m
theorem K_ge (h : RegimeNum L L2 Λ M m0 Δ m K) : 200 * (m : ℝ) ≤ (K : ℝ) := h.toGen.K_ge
theorem K_le (h : RegimeNum L L2 Λ M m0 Δ m K) : (K : ℝ) ≤ Λ ^ 2 := h.toGen.K_le
theorem KΛ_ge (h : RegimeNum L L2 Λ M m0 Δ m K) :
    200 * ((m : ℝ) * Λ + (m : ℝ) ^ 2 * L2) ≤ (K : ℝ) * Λ := h.toGen.KΛ_ge
theorem m0_ge (h : RegimeNum L L2 Λ M m0 Δ m K) : 3550 ≤ m0 := by linarith [h.toGen.m0_ge]

end RegimeNum

private lemma sa_kappa :
    9 / 2 * Real.log gammaWidth - 9 * Real.log 2 - 3 * Real.log cDisk -
      3 / 2 * Real.log epsParam + 9 / 4 + 3 * (13505 / 893) ≤ -(1 / 200) := by
  have hγ : gammaWidth ≠ 0 := by unfold gammaWidth; norm_num
  have hc : cDisk ≠ 0 := by unfold cDisk; norm_num
  have hε : epsParam ≠ 0 := by unfold epsParam; norm_num
  have hlog : Real.log (75041883 / 4864000000000000000000) =
      3 * Real.log gammaWidth - 6 * Real.log 2 - 2 * Real.log cDisk - Real.log epsParam := by
    have hq : (75041883 / 4864000000000000000000 : ℝ) =
        gammaWidth ^ 3 / (2 ^ 6 * cDisk ^ 2 * epsParam) := by
      unfold gammaWidth cDisk epsParam; norm_num
    rw [hq, Real.log_div (pow_ne_zero 3 hγ)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hε),
      Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hε,
      Real.log_mul (by norm_num) (pow_ne_zero 2 hc), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hexp : Real.exp (127 / 4) ≤ 64000000000000 := by
    have h2 : Real.exp (127 / 4) ^ 4 = Real.exp 1 ^ 127 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [h2]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 127).trans (by norm_num)
  have hle : Real.log (75041883 / 4864000000000000000000) ≤ -(127 / 4) := by
    rw [Real.log_le_iff_le_exp (by norm_num), Real.exp_neg]
    exact le_trans (by norm_num) (inv_anti₀ (Real.exp_pos _) hexp)
  linarith

/-! ## Section 4: Centre, slope, local functions, nodes, and `stepAB_local_relation` -/

/-- The integer centre `m_star = ⌊m0 + Δ_M / 2⌋` of the subinterval `[m0, m0 + Δ_M]`. -/
noncomputable def stepCenter (L M m0 : ℝ) : ℤ := ⌊m0 + subWidth L M / 2⌋

/-- The reciprocal centre `u0 = 1 / m_star`. -/
noncomputable def stepU0 (L M m0 : ℝ) : ℝ := 1 / (stepCenter L M m0 : ℝ)

/-- The local slope `lam0 = (gReal L)' u0`. -/
noncomputable def stepLam0 (L M m0 : ℝ) : ℝ := deriv (gReal L) (stepU0 L M m0)

/-- The local real function `G1 w = Re (GhatC L K u0 w)`. -/
noncomputable def stepG1 (L M m0 : ℝ) (w : ℝ) : ℝ :=
  (GhatC L (kOrder L m0) (stepU0 L M m0) (w : ℂ)).re

/-- The local real function `G2 w = Re (GhatC L K u0 w ^ 2)`. -/
noncomputable def stepG2 (L M m0 : ℝ) (w : ℝ) : ℝ :=
  ((GhatC L (kOrder L m0) (stepU0 L M m0) (w : ℂ)) ^ 2).re

/-- The reversed (strictly increasing) local nodes `w_{r'} = lam0 * (1 / x_{rev r'} - u0)`. -/
noncomputable def stepNodes (L M m0 : ℝ) {n : ℕ} (xs : Fin n → ℕ) (r' : Fin n) : ℝ :=
  stepLam0 L M m0 * (1 / (xs (Fin.rev r') : ℝ) - stepU0 L M m0)

theorem stepCenter_facts {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) :
    m0 + subWidth (Real.log (t : ℝ)) M / 2 - 1 < (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) ∧
    (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) ≤ m0 + subWidth (Real.log (t : ℝ)) M / 2 ∧
    Real.log (t : ℝ) < stepLam0 (Real.log (t : ℝ)) M m0 ∧
    stepLam0 (Real.log (t : ℝ)) M m0 < 2 * Real.log (t : ℝ) :=
  (regimeNum_of_inSubintervalRegime hreg).toGen.center_facts

theorem stepU0_pos_le {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) :
    0 < stepU0 (Real.log (t : ℝ)) M m0 ∧ stepU0 (Real.log (t : ℝ)) M m0 ≤ 1 / 3550 := by
  have h := regimeNum_of_inSubintervalRegime hreg
  obtain ⟨hlo, hhi, -, -⟩ := stepCenter_facts hreg
  have hx0 : (3550 : ℝ) ≤ (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) :=
    le_trans h.m0_ge (h.toGen.x0_facts hlo hhi).1
  unfold stepU0
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩

theorem stepNodes_gap {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) {n : ℕ}
    (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + subWidth (Real.log (t : ℝ)) M))
    {i j : Fin n} (hij : i < j) :
    Real.log (t : ℝ) / (5 * M ^ 2) ≤
      stepNodes (Real.log (t : ℝ)) M m0 xs j - stepNodes (Real.log (t : ℝ)) M m0 xs i := by
  have h := regimeNum_of_inSubintervalRegime hreg
  have hg := h.toGen.node_gap h.hMpos (by linarith [h.hm0M, h.Δ_le_M, h.hMpos])
    (stepCenter_facts hreg).2.2.1 (hxs (Fin.rev_lt_rev.mpr hij)) (hI _).1 (hI _).2
  unfold stepNodes; linarith

theorem stepNodes_strictMono {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) {n : ℕ}
    (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + subWidth (Real.log (t : ℝ)) M)) :
    StrictMono (stepNodes (Real.log (t : ℝ)) M m0 xs) := fun _ _ hij => by
  have h := regimeNum_of_inSubintervalRegime hreg
  have hpos : 0 < Real.log (t : ℝ) / (5 * M ^ 2) :=
    div_pos h.L_pos (by have := h.hMpos; positivity)
  linarith [stepNodes_gap hreg xs hxs hI hij]

theorem abs_stepNodes_le {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) {n : ℕ}
    (xs : Fin n → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + subWidth (Real.log (t : ℝ)) M)) (r' : Fin n) :
    |stepNodes (Real.log (t : ℝ)) M m0 xs r'| ≤ 1 / 1000 * (Real.log (t : ℝ) / m0) := by
  have h := regimeNum_of_inSubintervalRegime hreg
  obtain ⟨hlo, hhi, hlam, hlam2⟩ := stepCenter_facts hreg
  exact h.toGen.node_abs (lt_trans h.L_pos hlam) hlam2.le hlo hhi (hI _).1 (hI _).2

/-- **Step A + Step B** (`stepAB_local_relation`). -/
theorem stepAB_local_relation {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) {m : ℕ}
    (hm : m = mDeg (Real.log (t : ℝ)) m0) (xs ys : Fin (3 * m + 3) → ℕ) (hxs : StrictMono xs)
    (hsol : ∀ r, (ys r, xs r) ∈ leftHalfSet t)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + subWidth (Real.log (t : ℝ)) M)) :
    (∃ d : Fin (m + 2 + (m + 1) + m) → ℝ,
      (∃ s0, Real.exp (-4 * (m : ℝ) * Real.log (Real.log (t : ℝ))) ≤ |d s0|) ∧
      ∀ r' : Fin (m + 2 + (m + 1) + m),
        |∑ s, realSystem2 (m + 2) (m + 1) m (stepG1 (Real.log (t : ℝ)) M m0)
            (stepG2 (Real.log (t : ℝ)) M m0) s
            (stepNodes (Real.log (t : ℝ)) M m0 xs (Fin.cast (by omega) r')) * d s| ≤
          Real.exp (-50 * (m : ℝ) * (Real.log (t : ℝ) / m0) -
            50 * (m : ℝ) ^ 2 * Real.log (Real.log (t : ℝ)))) ∨
    (∃ d : Fin (m + 1 + m) → ℝ,
      (∃ s0, Real.exp (-4 * (m : ℝ) * Real.log (Real.log (t : ℝ))) ≤ |d s0|) ∧
      ∀ r' : Fin (m + 1 + m),
        |∑ s, realSystem1 (m + 1) m (stepG1 (Real.log (t : ℝ)) M m0) s
            (stepNodes (Real.log (t : ℝ)) M m0 xs (Fin.castLE (by omega) r')) * d s| ≤
          Real.exp (-50 * (m : ℝ) * (Real.log (t : ℝ) / m0) -
            50 * (m : ℝ) ^ 2 * Real.log (Real.log (t : ℝ)))) := by
  have hnum : RegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ)))
      (Real.log (t : ℝ) / m0) M m0 (subWidth (Real.log (t : ℝ)) M) m
      (kOrder (Real.log (t : ℝ)) m0) := hm ▸ regimeNum_of_inSubintervalRegime hreg
  have hgen := hnum.toGen
  obtain ⟨hlo, hhi, -, -⟩ := hgen.center_facts
  obtain ⟨hx0m0, -, -⟩ := hgen.x0_facts hlo hhi
  have hstepA := hgen.stepAExponent_lt_dn2 (M := M) (c := cDisk) (γ := gammaWidth)
    (B := 13505 / 893) (t1 := 3 / 10 ^ 7) (t2 := 2 / 10 ^ 7) (margin := 1 / 200)
    hnum.hMpos hnum.hMm0 hnum.hΔ3 (by unfold gammaWidth; norm_num) (by unfold cDisk; norm_num)
    (by unfold cDisk; norm_num) (by unfold cDisk epsParam; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi
    (by unfold cDisk; linarith [hnum.Δ_le_m0, hgen.m0_ge])
    (by unfold cDisk; linarith [hnum.Δ_le_m0, hnum.m_le_m0, hgen.m0_ge])
    sa_kappa (by norm_num)
  exact hgen.stepAB_local_relation_dn2 (le_trans (by norm_num) hreg.ht) rfl
    (by unfold cDisk; norm_num) (by unfold cDisk; norm_num) hstepA xs ys hxs hsol hI

end SingmastersConjecture.Outer.SqrtLogBound
