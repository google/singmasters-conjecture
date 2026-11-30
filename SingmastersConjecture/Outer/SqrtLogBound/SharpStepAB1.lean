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
public import SingmastersConjecture.Outer.SqrtLogBound.PolyaECT
public import SingmastersConjecture.Outer.SqrtLogBound.StepAB
public import SingmastersConjecture.Outer.SqrtLogBound.SharpBinomialBP1

/-!
# Linear (`d_n = 1`) Step A + Step B on a Subinterval for Milestone 2

This module sets up the linear (`d_n = 1`, `2 * m + 1` nodes) subinterval regime with parameters
`sharp1Eps = 103 / 500`, `sharp1CDisk = 3 / 20`, `sharp1GammaWidth = 93 / 5000`, and lower
threshold `sharp1CStar = 42`, where the subinterval width is `Δ = sharp1GammaWidth * √L`.
It proves `sharp1StepAB_local_relation`, forcing an approximate linear relation in `realSystem1`
whenever a subinterval `[m0, m0 + Δ]` contains `2 * m + 1` representations `C(y, x) = t`.
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 0: Linear (`d_n = 1`) parameters and subinterval regime -/

/-- Linear (`d_n = 1`) degree parameter `ε₁ = 103 / 500`. -/
noncomputable def sharp1Eps : ℝ := 103 / 500

/-- Linear (`d_n = 1`) Cauchy disk ratio `c₁ = 3 / 20`. -/
noncomputable def sharp1CDisk : ℝ := 3 / 20

/-- Linear (`d_n = 1`) subinterval width constant `γ₁ = 93 / 5000`. -/
noncomputable def sharp1GammaWidth : ℝ := 93 / 5000

/-- Linear (`d_n = 1`) lower threshold constant `C₁ = 42`. -/
noncomputable def sharp1CStar : ℝ := 42

/-- Linear (`d_n = 1`) subinterval width `Δ₁(L) = sharp1GammaWidth * √L`. -/
noncomputable def sharp1SubWidth (L : ℝ) : ℝ := sharp1GammaWidth * Real.sqrt L

/-- Linear (`d_n = 1`) degree `m = ⌊sharp1Eps * L / m0⌋`. -/
noncomputable def sharp1MDeg (L m0 : ℝ) : ℕ := Nat.floor (sharp1Eps * L / m0)

/-- Linear (`d_n = 1`) Bernoulli truncation order `K = ⌈200 * (m + m ^ 2 * log L / (L / m0))⌉`. -/
noncomputable def sharp1KOrder (L m0 : ℝ) : ℕ :=
  Nat.ceil (200 * ((sharp1MDeg L m0 : ℝ) +
    (sharp1MDeg L m0 : ℝ) ^ 2 * Real.log L / (L / m0)))

/-- Subinterval regime hypotheses for `t` and the left endpoint `m0` in the `d_n = 1` range. -/
structure InSharp1SubintervalRegime (t : ℕ) (m0 : ℝ) : Prop where
  ht : 16 ≤ t
  hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))
  hm0_lo : sharp1CStar * Real.sqrt (Real.log (t : ℝ)) ≤ m0
  hm0 : m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)

/-- Normalized numeric form of the linear (`d_n = 1`) regime. -/
structure Sharp1RegimeNum (L L2 Λ m0 Δ : ℝ) (m K : ℕ) : Prop where
  hL2 : (10 : ℝ) ^ 73 ≤ L2
  hLexp : L = Real.exp L2
  hΛ : Λ = L / m0
  hm0pos : 0 < m0
  hL_m0_sq : 42 ^ 2 * L ≤ m0 ^ 2
  hL2Λ : (10 : ℝ) ^ 22 * L2 ≤ Λ
  hm_le : (m : ℝ) ≤ sharp1Eps * Λ
  hm_lt : sharp1Eps * Λ < (m : ℝ) + 1
  hΔpos : 0 < Δ
  hΔ2 : Δ ^ 2 = sharp1GammaWidth ^ 2 * L
  hK_ge : 200 * ((m : ℝ) + (m : ℝ) ^ 2 * L2 / Λ) ≤ (K : ℝ)
  hK_lt : (K : ℝ) < 200 * ((m : ℝ) + (m : ℝ) ^ 2 * L2 / Λ) + 1

/-! ## Section 1: Regime toolbox -/

private lemma srg1_exp_ge {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) : (10 : ℝ) ^ 73 ≤ Real.exp x := by
  have hx0 : (0 : ℝ) ≤ x := le_trans (by positivity) hx
  have h1 := Real.pow_div_factorial_le_exp x hx0 10
  have hf : ((Nat.factorial 10 : ℕ) : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [hf] at h1
  have h2 : ((10 : ℝ) ^ 8) ^ 10 / 3628800 ≤ x ^ 10 / 3628800 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 10) (by norm_num)
  linarith

private lemma srg1_rpow_four_thirds {x : ℝ} (hx : (10 : ℝ) ^ 73 ≤ x) :
    (10 : ℝ) ^ 24 * x ≤ x ^ ((4 : ℝ) / 3) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : x ^ ((4 : ℝ) / 3) = x ^ ((1 : ℝ) / 3) * x := by
    rw [show ((4 : ℝ) / 3) = 1 / 3 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h2 : (10 : ℝ) ^ 24 ≤ x ^ ((1 : ℝ) / 3) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (Real.rpow_nonneg hx0.le _) ?_
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hx0.le]
    norm_num
    exact le_trans (by norm_num) hx
  rw [h1]
  exact mul_le_mul_of_nonneg_right h2 hx0.le

private lemma srg1_core {L m0 : ℝ} (hL1 : 1 < L)
    (hL3 : (10 : ℝ) ^ 8 ≤ Real.log (Real.log L)) (hm0_lo : sharp1CStar * Real.sqrt L ≤ m0)
    (hm0 : m0 ≤ 32 * L / (Real.log L) ^ ((4 : ℝ) / 3)) :
    Sharp1RegimeNum L (Real.log L) (L / m0) m0 (sharp1SubWidth L)
      (sharp1MDeg L m0) (sharp1KOrder L m0) := by
  have hL : 0 < L := by linarith
  have hL2pos : 0 < Real.log L := Real.log_pos hL1
  have hL2 : (10 : ℝ) ^ 73 ≤ Real.log L := by
    have h1 := srg1_exp_ge hL3
    rwa [Real.exp_log hL2pos] at h1
  have hcs : 0 < sharp1CStar * Real.sqrt L :=
    mul_pos (by unfold sharp1CStar; norm_num) (Real.sqrt_pos.mpr hL)
  have hm0pos : 0 < m0 := lt_of_lt_of_le hcs hm0_lo
  have hm_nonneg : 0 ≤ sharp1Eps * L / m0 :=
    div_nonneg (mul_nonneg (by unfold sharp1Eps; norm_num) hL.le) hm0pos.le
  have hK_nonneg : 0 ≤ 200 * ((sharp1MDeg L m0 : ℝ) +
      (sharp1MDeg L m0 : ℝ) ^ 2 * Real.log L / (L / m0)) :=
    mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) hL2pos.le) (div_nonneg hL.le hm0pos.le)))
  refine ⟨hL2, (Real.exp_log hL).symm, rfl, hm0pos, ?_, ?_, ?_, ?_, ?_, ?_,
    Nat.le_ceil _, Nat.ceil_lt_add_one hK_nonneg⟩
  · have h1 := pow_le_pow_left₀ hcs.le hm0_lo 2
    rw [mul_pow, Real.sq_sqrt hL.le] at h1
    unfold sharp1CStar at h1
    exact h1
  · have h43 := mul_le_mul_of_nonneg_left (srg1_rpow_four_thirds hL2) hm0pos.le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL2pos _)] at hm0
    rw [le_div_iff₀ hm0pos]
    linarith
  · have h1 : ((sharp1MDeg L m0 : ℕ) : ℝ) ≤ sharp1Eps * L / m0 := Nat.floor_le hm_nonneg
    rwa [mul_div_assoc] at h1
  · have h1 : sharp1Eps * L / m0 < ((sharp1MDeg L m0 : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    rwa [mul_div_assoc] at h1
  · exact mul_pos (by unfold sharp1GammaWidth; norm_num) (Real.sqrt_pos.mpr hL)
  · unfold sharp1SubWidth
    rw [mul_pow, Real.sq_sqrt hL.le]

/-- Convert `InSharp1SubintervalRegime` to its normalized numeric form. -/
theorem sharp1RegimeNum_of_inRegime {t : ℕ} {m0 : ℝ} (h : InSharp1SubintervalRegime t m0) :
    Sharp1RegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ))) (Real.log (t : ℝ) / m0)
      m0 (sharp1SubWidth (Real.log (t : ℝ))) (sharp1MDeg (Real.log (t : ℝ)) m0)
      (sharp1KOrder (Real.log (t : ℝ)) m0) := by
  have ht : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h.ht
  have hL1 : 1 < Real.log (t : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_three]
  exact srg1_core hL1 h.hL3 h.hm0_lo h.hm0

namespace Sharp1RegimeNum

variable {L L2 Λ m0 Δ : ℝ} {m K : ℕ}

theorem L_pos (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : 0 < L := by
  rw [h.hLexp]
  exact Real.exp_pos L2

theorem log_L (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : Real.log L = L2 := by
  rw [h.hLexp, Real.log_exp]

theorem L2_sq_le_L (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : L2 ^ 2 ≤ L := by
  have h6 : (6 : ℝ) ≤ L2 := le_trans (by norm_num) h.hL2
  have h1 := Real.pow_div_factorial_le_exp L2 (by linarith) 3
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3, ← h.hLexp, div_le_iff₀ (by norm_num)] at h1
  linarith [mul_nonneg (sq_nonneg L2) (sub_nonneg.mpr h6)]

theorem L_ge (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (10 : ℝ) ^ 146 ≤ L := by
  have h1 := h.L2_sq_le_L
  have h2 : ((10 : ℝ) ^ 73) ^ 2 ≤ L2 ^ 2 := pow_le_pow_left₀ (by positivity) h.hL2 2
  linarith

theorem Λ_ge (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (10 : ℝ) ^ 95 ≤ Λ := by
  have h1 := h.hL2
  have h2 := h.hL2Λ
  linarith

theorem m0_le_L (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (10 : ℝ) ^ 95 * m0 ≤ L := by
  have h1 := h.Λ_ge
  rwa [h.hΛ, le_div_iff₀ h.hm0pos] at h1

theorem m_ge (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (10 : ℝ) ^ 93 ≤ (m : ℝ) := by
  have h1 := h.Λ_ge
  have h2 := h.hm_lt
  unfold sharp1Eps at h2
  linarith

theorem one_le_m (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : 1 ≤ m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) := le_trans (by norm_num) h.m_ge
  exact_mod_cast h1

theorem L2_le_m (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (10 : ℝ) ^ 20 * L2 ≤ (m : ℝ) := by
  have h1 := h.m_ge
  have h2 := h.hm_lt
  have h3 := h.hL2Λ
  unfold sharp1Eps at h2
  linarith

theorem Λ_le_m (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : Λ ≤ 5 * (m : ℝ) := by
  have h1 := h.m_ge
  have h2 := h.hm_lt
  unfold sharp1Eps at h2
  linarith

theorem m_le_m0 (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (m : ℝ) ≤ 12 / 10 ^ 5 * m0 := by
  have hm0 := h.hm0pos
  have h1 := mul_le_mul_of_nonneg_right h.hm_le hm0.le
  have h2 := h.hL_m0_sq
  have h3 : Λ * m0 = L := by rw [h.hΛ, div_mul_cancel₀ _ hm0.ne']
  unfold sharp1Eps at h1
  refine le_of_mul_le_mul_right (a := m0) ?_ hm0
  linarith [sq_nonneg m0]

theorem Δ_le_m0 (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : Δ ≤ 45 / 10 ^ 5 * m0 := by
  have hm0 := h.hm0pos
  have h1 := h.hΔ2
  have h2 := h.hL_m0_sq
  unfold sharp1GammaWidth at h1
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [h1]
  have hm0sq : 0 ≤ m0 ^ 2 := sq_nonneg m0
  linarith

theorem Δ_ge (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (10 : ℝ) ^ 20 ≤ Δ := by
  have hL := h.L_ge
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h.hΔpos.le ?_
  rw [h.hΔ2]
  unfold sharp1GammaWidth
  linarith

theorem K_ge (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : 200 * (m : ℝ) ≤ (K : ℝ) := by
  have h1 := h.hK_ge
  have hΛ : 0 ≤ Λ := le_trans (by positivity) h.Λ_ge
  have hL2 : 0 ≤ L2 := le_trans (by positivity) h.hL2
  have h2 : 0 ≤ (m : ℝ) ^ 2 * L2 / Λ := div_nonneg (mul_nonneg (sq_nonneg _) hL2) hΛ
  linarith

theorem K_le (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (K : ℝ) ≤ Λ ^ 2 := by
  have hΛ95 := h.Λ_ge
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ95
  have hL2 : 0 ≤ L2 := le_trans (by positivity) h.hL2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmle := h.hm_le
  unfold sharp1Eps at hmle
  have hm1 : (m : ℝ) ≤ Λ := by linarith
  have hm2 : (m : ℝ) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hm0 hm1 2
  have hL2Λ : L2 ≤ Λ / 10 ^ 22 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [h.hL2Λ]
  have h3 : (m : ℝ) ^ 2 * L2 / Λ ≤ Λ ^ 2 / 10 ^ 22 := by
    rw [div_le_iff₀ hΛ]
    calc (m : ℝ) ^ 2 * L2 ≤ Λ ^ 2 * (Λ / 10 ^ 22) := mul_le_mul hm2 hL2Λ hL2 (by positivity)
      _ = Λ ^ 2 / 10 ^ 22 * Λ := by ring
  have h4 := h.hK_lt
  have h5 : 0 ≤ (Λ - 10 ^ 95) * Λ := mul_nonneg (sub_nonneg.mpr hΛ95) hΛ.le
  linarith

theorem KΛ_ge (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) :
    200 * ((m : ℝ) * Λ + (m : ℝ) ^ 2 * L2) ≤ (K : ℝ) * Λ := by
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) h.Λ_ge
  have h1 := mul_le_mul_of_nonneg_right h.hK_ge hΛ.le
  have h2 : (m : ℝ) ^ 2 * L2 / Λ * Λ = (m : ℝ) ^ 2 * L2 := div_mul_cancel₀ _ hΛ.ne'
  linarith

theorem log_le_L2 (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {y : ℝ} (hy0 : 0 < y) (hy : y ≤ L) :
    Real.log y ≤ L2 :=
  (Real.log_le_log hy0 hy).trans h.log_L.le

theorem m0_ge (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (10 : ℝ) ^ 73 ≤ m0 := by
  have hL := h.L_ge
  have hsq : ((10 : ℝ) ^ 73) ^ 2 ≤ m0 ^ 2 := by linarith [h.hL_m0_sq]
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h.hm0pos.le hsq

end Sharp1RegimeNum

/-! ## Section 2: Linear (`d_n = 1`) Step A numerics -/

private lemma sharp1_sa_exp_bound : Real.exp 29 ≤ (27183 / 10000 : ℝ) ^ 29 := by
  have h1 : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp 29 = Real.exp 1 ^ 29 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 29

private lemma sharp1_sa_kappa :
    2 * Real.log sharp1GammaWidth - 4 * Real.log 2 - Real.log sharp1CDisk -
      Real.log sharp1Eps + 3 / 2 + 10000 / 1751 ≤ -(3 / 100) := by
  have hγ : sharp1GammaWidth ≠ 0 := by unfold sharp1GammaWidth; norm_num
  have hc : sharp1CDisk ≠ 0 := by unfold sharp1CDisk; norm_num
  have hε : sharp1Eps ≠ 0 := by unfold sharp1Eps; norm_num
  have hlog : Real.log (2883 / 4120000 : ℝ) =
      2 * Real.log sharp1GammaWidth - 4 * Real.log 2 - Real.log sharp1CDisk -
        Real.log sharp1Eps := by
    have hq : (2883 / 4120000 : ℝ) =
        sharp1GammaWidth ^ 2 / (2 ^ 4 * sharp1CDisk * sharp1Eps) := by
      unfold sharp1GammaWidth sharp1CDisk sharp1Eps
      norm_num
    rw [hq, Real.log_div (pow_ne_zero 2 hγ)
      (mul_ne_zero (mul_ne_zero (by norm_num) hc) hε),
      Real.log_mul (mul_ne_zero (by norm_num) hc) hε,
      Real.log_mul (by norm_num) hc, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog4 : 4 * Real.log (2883 / 4120000 : ℝ) ≤ -29 := by
    rw [show (4 : ℝ) * Real.log (2883 / 4120000 : ℝ) =
        Real.log ((2883 / 4120000 : ℝ) ^ 4) by rw [Real.log_pow]; push_cast; ring,
      Real.log_le_iff_le_exp (by positivity), Real.exp_neg]
    have hnum : (2883 / 4120000 : ℝ) ^ 4 ≤ ((27183 / 10000 : ℝ) ^ 29)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      norm_num
    exact hnum.trans (inv_anti₀ (Real.exp_pos 29) sharp1_sa_exp_bound)
  linarith

private lemma sharp1_sa_log_lower {u y t : ℝ} (hu : 0 < u) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
    (hy : u * (1 - t) ≤ y) : Real.log u - 2 * t ≤ Real.log y := by
  have h1 : (0 : ℝ) < 1 - t := by linarith
  have h2 : Real.log (u * (1 - t)) ≤ Real.log y := Real.log_le_log (mul_pos hu h1) hy
  rw [Real.log_mul hu.ne' h1.ne'] at h2
  have h3 : 1 - (1 - t)⁻¹ ≤ Real.log (1 - t) := Real.one_sub_inv_le_log_of_pos h1
  have h4 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ h1]
    nlinarith [mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  linarith

private lemma sharp1_sa_log_upper {u y t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hy0 : 0 < y)
    (hy : y ≤ u * (1 + t)) : Real.log y ≤ Real.log u + t := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have h2 : Real.log y ≤ Real.log (u * (1 + t)) := Real.log_le_log hy0 hy
  rw [Real.log_mul hu.ne' h1.ne'] at h2
  have h3 : Real.log (1 + t) ≤ 1 + t - 1 := Real.log_le_sub_one_of_pos h1
  linarith

private lemma sharp1_sa_basic {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    m0 ≤ x0 ∧ x0 ≤ 2 * m0 ∧ (10 : ℝ) ^ 9 ≤ m0 := by
  have hΔ20 := h.Δ_ge
  have hΔm0 := h.Δ_le_m0
  have hmm0 := h.m_le_m0
  have hm0 := h.m0_ge
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma sharp1_sa_A_le {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    2 * Real.log (Δ / 4) - 3 / 2 * Real.log (sharp1CDisk * x0 - (Δ / 2 + 1)) +
      1 / 2 * Real.log (sharp1CDisk * x0 + m) - Real.log m + 3 / 2 ≤
      -(10000 / 1751) - 3 / 100 + 11 / 1000 := by
  obtain ⟨hx0m0, -, hm09⟩ := sharp1_sa_basic h hx0_lo hx0_hi
  have hm0 := h.hm0pos
  have hL := h.L_pos
  have hΔ := h.hΔpos
  have hΔm0 := h.Δ_le_m0
  have hmm0 := h.m_le_m0
  have hm93 := h.m_ge
  have hΛ95 := h.Λ_ge
  have hΛ0 : 0 < Λ := by linarith
  have hc : sharp1CDisk = 3 / 20 := rfl
  have hε : sharp1Eps = 103 / 500 := rfl
  have hγ : (0 : ℝ) < sharp1GammaWidth := by unfold sharp1GammaWidth; norm_num
  have hcm0 : (0 : ℝ) < sharp1CDisk * m0 := by rw [hc]; positivity
  have hεΛ : (0 : ℝ) < sharp1Eps * Λ := by rw [hε]; positivity
  have ha : 2 * Real.log Δ = 2 * Real.log sharp1GammaWidth + L2 := by
    have h1 : Real.log (Δ ^ 2) = Real.log (sharp1GammaWidth ^ 2 * L) := by rw [h.hΔ2]
    rw [Real.log_pow, Real.log_mul (pow_ne_zero 2 hγ.ne') hL.ne', Real.log_pow, h.log_L] at h1
    push_cast at h1
    linarith
  have ha' : Real.log (Δ / 4) = Real.log Δ - 2 * Real.log 2 := by
    rw [Real.log_div hΔ.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hcm0log : Real.log (sharp1CDisk * m0) = Real.log sharp1CDisk + Real.log m0 :=
    Real.log_mul (by rw [hc]; norm_num) hm0.ne'
  have hb : Real.log (sharp1CDisk * m0) - 2 * (3 / 10 ^ 3) ≤
      Real.log (sharp1CDisk * x0 - (Δ / 2 + 1)) := by
    refine sharp1_sa_log_lower hcm0 (by norm_num) (by norm_num) ?_
    rw [hc]
    linarith
  have hcc : Real.log (sharp1CDisk * x0 + m) ≤ Real.log (sharp1CDisk * m0) + 2 / 10 ^ 3 := by
    refine sharp1_sa_log_upper hcm0 (by norm_num) ?_ ?_
    · rw [hc]; linarith
    · rw [hc]; linarith
  have hd : Real.log (sharp1Eps * Λ) - 2 * (1 / 10 ^ 7) ≤ Real.log m := by
    refine sharp1_sa_log_lower hεΛ (by norm_num) (by norm_num) ?_
    have hlt := h.hm_lt
    rw [hε] at hlt ⊢
    linarith
  have hd' : Real.log (sharp1Eps * Λ) = Real.log sharp1Eps + L2 - Real.log m0 := by
    rw [Real.log_mul (by rw [hε]; norm_num) hΛ0.ne', h.hΛ, Real.log_div hL.ne' hm0.ne', h.log_L]
    ring
  have hκ := sharp1_sa_kappa
  linarith

private lemma sharp1_sa_B_le {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    Real.log (10 * (1 + sharp1CDisk) * x0 * Real.exp (L / ((1 - sharp1CDisk) * x0))) +
      Real.log (sharp1CDisk * x0) - 1 / 2 * Real.log (sharp1CDisk * x0 - (Δ / 2 + 1)) -
      1 / 2 * Real.log (sharp1CDisk * x0 + m) - Real.log (Δ / 4) + 2 * Real.log m +
      2 * Real.log (2 * m) + 2 * Real.log 2 ≤
      10000 / 1751 * ((m : ℝ) + 1) + 8 * L2 := by
  obtain ⟨hx0m0, hx02, hm09⟩ := sharp1_sa_basic h hx0_lo hx0_hi
  have hm0 := h.hm0pos
  have hΔm0 := h.Δ_le_m0
  have hΔ20 := h.Δ_ge
  have hmm0 := h.m_le_m0
  have hm93 := h.m_ge
  have hm0L := h.m0_le_L
  have hL273 := h.hL2
  have hx0 : 0 < x0 := lt_of_lt_of_le hm0 hx0m0
  have hmpos : (0 : ℝ) < m := by linarith
  have hc : sharp1CDisk = 3 / 20 := rfl
  have h1 : Real.log (10 * (1 + sharp1CDisk) * x0 *
        Real.exp (L / ((1 - sharp1CDisk) * x0))) =
      Real.log (10 * (1 + sharp1CDisk) * x0) + L / ((1 - sharp1CDisk) * x0) := by
    rw [Real.log_mul (by rw [hc]; positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h2 : Real.log (10 * (1 + sharp1CDisk) * x0) ≤ L2 :=
    h.log_le_L2 (by rw [hc]; positivity) (by rw [hc]; linarith)
  have h3 : L / ((1 - sharp1CDisk) * x0) ≤ 10000 / 1751 * ((m : ℝ) + 1) := by
    have hLΛ : L = Λ * m0 := by rw [h.hΛ, div_mul_cancel₀ L hm0.ne']
    have hΛm : Λ ≤ 500 / 103 * ((m : ℝ) + 1) := by
      have hlt := h.hm_lt
      rw [show sharp1Eps = 103 / 500 from rfl] at hlt
      linarith
    have hmul : Λ * m0 ≤ 500 / 103 * ((m : ℝ) + 1) * x0 :=
      mul_le_mul hΛm hx0m0 hm0.le (by positivity)
    rw [div_le_iff₀ (by rw [hc]; positivity), hLΛ, hc]
    linarith
  have h4 : Real.log (sharp1CDisk * x0) ≤ L2 :=
    h.log_le_L2 (by rw [hc]; positivity) (by rw [hc]; linarith)
  have h5 : 0 ≤ Real.log (sharp1CDisk * x0 - (Δ / 2 + 1)) :=
    Real.log_nonneg (by rw [hc]; linarith)
  have h6 : 0 ≤ Real.log (sharp1CDisk * x0 + m) :=
    Real.log_nonneg (by rw [hc]; linarith)
  have h7 : 0 ≤ Real.log (Δ / 4) := Real.log_nonneg (by linarith)
  have h8 : Real.log m ≤ L2 := h.log_le_L2 hmpos (by linarith)
  have h9 : Real.log (2 * m) ≤ L2 := h.log_le_L2 (by positivity) (by linarith)
  have h10 := Real.log_two_lt_d9
  rw [h1]
  linarith

private lemma sharp1_sa_exponent_le {m : ℕ} {Δ δ R Bf a b : ℝ}
    (hA : 2 * Real.log (Δ / 4) - 3 / 2 * Real.log (R - δ) + 1 / 2 * Real.log (R + m) -
      Real.log m + 3 / 2 ≤ a)
    (hB : Real.log Bf + Real.log R - 1 / 2 * Real.log (R - δ) - 1 / 2 * Real.log (R + m) -
      Real.log (Δ / 4) + 2 * Real.log m + 2 * Real.log (2 * m) + 2 * Real.log 2 ≤ b) :
    stepAExponent1 m Δ δ R Bf ≤ (m : ℝ) ^ 2 * a + (m : ℝ) * b := by
  unfold stepAExponent1
  exact add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))

/-- Step A exponent inequality in the linear (`d_n = 1`) regime. -/
theorem Sharp1RegimeNum.stepAExponent1_lt {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    stepAExponent1 m Δ (Δ / 2 + 1) (sharp1CDisk * x0)
      (10 * (1 + sharp1CDisk) * x0 * Real.exp (L / ((1 - sharp1CDisk) * x0))) < -Real.log 2 := by
  refine lt_of_le_of_lt
    (sharp1_sa_exponent_le (sharp1_sa_A_le h hx0_lo hx0_hi) (sharp1_sa_B_le h hx0_lo hx0_hi)) ?_
  have hm93 := h.m_ge
  have h1 : (m : ℝ) * (10 ^ 20 * L2) ≤ (m : ℝ) * m :=
    mul_le_mul_of_nonneg_left h.L2_le_m (Nat.cast_nonneg m)
  have h2 : (m : ℝ) * 10 ^ 93 ≤ (m : ℝ) * m :=
    mul_le_mul_of_nonneg_left hm93 (Nat.cast_nonneg m)
  have h3 := Real.log_two_lt_d9
  linarith

/-- Smallness of the `n`, `K`, `C` product used in Step B for the linear (`d_n = 1`) regime. -/
theorem Sharp1RegimeNum.nKC_small {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    16 * max ((1 + sharp1CDisk) * x0) (2 * (K : ℝ)) *
      ((21 / ((1 - sharp1CDisk) * x0)) * Real.exp (-L / ((1 + sharp1CDisk) * x0))) ≤ 1 / 4 := by
  obtain ⟨hx0m0, -, hm09⟩ := sharp1_sa_basic h hx0_lo hx0_hi
  have hm0 := h.hm0pos
  have hΛ95 := h.Λ_ge
  have hΔm0 := h.Δ_le_m0
  have hK := h.K_le
  have hx0 : 0 < x0 := lt_of_lt_of_le hm0 hx0m0
  have hx01 : 1 ≤ x0 := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
  have hc : sharp1CDisk = 3 / 20 := rfl
  have hLΛ : L = Λ * m0 := by rw [h.hΛ, div_mul_cancel₀ L hm0.ne']
  have hD0 : 0 < 21 / ((1 - sharp1CDisk) * x0) := by rw [hc]; positivity
  have hD : 21 / ((1 - sharp1CDisk) * x0) * x0 = 420 / 17 := by
    rw [hc]
    field_simp
    norm_num
  have hE1 : Real.exp (-L / ((1 + sharp1CDisk) * x0)) ≤ Real.exp (-(4 / 5 * Λ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hx : 4 / 5 * ((1 + 3 / 20) * x0) ≤ m0 := by linarith
    have hx' := mul_le_mul_of_nonneg_left hx hΛ0.le
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by rw [hc]; positivity), hLΛ, hc]
    linarith
  have hE0 : 0 < Real.exp (-L / ((1 + sharp1CDisk) * x0)) := Real.exp_pos _
  generalize Real.exp (-L / ((1 + sharp1CDisk) * x0)) = E at hE1 hE0 ⊢
  have hy : 0 ≤ 4 / 5 * Λ := by positivity
  have hy3 : (4 / 5 * Λ) ^ 3 / 6 ≤ Real.exp (4 / 5 * Λ) := by
    have h3 := Real.pow_div_factorial_le_exp _ hy 3
    simpa [Nat.factorial] using h3
  have hmul : Real.exp (-(4 / 5 * Λ)) * Real.exp (4 / 5 * Λ) = 1 := by
    rw [← Real.exp_add]
    simp
  have hE2 : E * Λ ^ 3 ≤ 12 := by
    have h1 : E * ((4 / 5 * Λ) ^ 3 / 6) ≤
        Real.exp (-(4 / 5 * Λ)) * Real.exp (4 / 5 * Λ) :=
      mul_le_mul hE1 hy3 (by positivity) (Real.exp_pos _).le
    rw [hmul] at h1
    linarith
  have hE3 : Λ ^ 2 * E * 10 ^ 95 ≤ 12 := by
    have h1 : Λ ^ 2 * E * 10 ^ 95 ≤ Λ ^ 2 * E * Λ :=
      mul_le_mul_of_nonneg_left hΛ95 (by positivity)
    linarith
  have hmax : max ((1 + sharp1CDisk) * x0) (2 * (K : ℝ)) ≤ 2 * Λ ^ 2 * x0 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 + 3 / 20 : ℝ) ≤ 2 * Λ ^ 2) hx0.le
    have h2 := mul_le_mul_of_nonneg_left hx01 (sq_nonneg Λ)
    refine max_le ?_ ?_
    · rw [hc]
      linarith
    · linarith
  calc 16 * max ((1 + sharp1CDisk) * x0) (2 * (K : ℝ)) *
        (21 / ((1 - sharp1CDisk) * x0) * E)
      ≤ 16 * (2 * Λ ^ 2 * x0) * (21 / ((1 - sharp1CDisk) * x0) * E) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num))
          (mul_pos hD0 hE0).le
    _ = 32 * (21 / ((1 - sharp1CDisk) * x0) * x0) * (Λ ^ 2 * E) := by ring
    _ = 32 * (420 / 17) * (Λ ^ 2 * E) := by rw [hD]
    _ ≤ 1 / 4 := by linarith

/-! ## Section 3: Perturbation, residual, floor, and solution numerics -/

private lemma snu1_log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

private lemma snu1_pow_le_exp {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.exp y) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * y) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx0 hx n

private lemma snu1_factorial_le_exp {y : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ Real.exp y) :
    (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) * y) := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  exact h1.trans (snu1_pow_le_exp (Nat.cast_nonneg n) hn n)

private lemma snu1_one_le_m {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (1 : ℝ) ≤ (m : ℝ) := by
  exact_mod_cast h.one_le_m

private lemma snu1_four_le_L2 {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (4 : ℝ) ≤ L2 :=
  le_trans (by norm_num) h.hL2

private lemma snu1_one_le_Λ {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (1 : ℝ) ≤ Λ :=
  le_trans (by norm_num) h.Λ_ge

private lemma snu1_two_m_le {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : 2 * (m : ℝ) ≤ L := by
  linarith [h.m_le_m0, h.m0_le_L, h.hm0pos]

private lemma snu1_base_le {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : Δ / 2 + 1 + (m : ℝ) ≤ L := by
  linarith [h.m_le_m0, h.m0_le_L, h.hm0pos, h.Δ_le_m0, snu1_one_le_m h]

private lemma snu1_base_pos {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : 0 < Δ / 2 + 1 + (m : ℝ) := by
  linarith [h.hΔpos, snu1_one_le_m h]

private lemma snu1_m_le_exp {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : (m : ℝ) ≤ Real.exp L2 := by
  have h1 := snu1_two_m_le h
  have h2 := snu1_one_le_m h
  rw [h.hLexp] at h1
  linarith

private lemma snu1_one_le_expY {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (_h : Sharp1RegimeNum L L2 Λ m0 Δ m K) : 1 ≤ Real.exp (Λ + L2) :=
  Real.one_le_exp (by linarith [snu1_four_le_L2 _h, snu1_one_le_Λ _h])

private lemma snu1_eps_le_one {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) :
    Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤ 1 := by
  have hΛ : (0 : ℝ) ≤ Λ := zero_le_one.trans (snu1_one_le_Λ h)
  have hK : (0 : ℝ) ≤ (K : ℝ) * Λ := mul_nonneg (Nat.cast_nonneg K) hΛ
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- Perturbation exponent in Step B is below `-log 2` for `d_n = 1`. -/
theorem Sharp1RegimeNum.pert_exponent_lt {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) :
    (2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ)) +
      2 * (m : ℝ) ^ 2 * Real.log (Δ / 2 + 1 + (m : ℝ)) +
      (m : ℝ) * Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) +
      Real.log (Real.exp (-(9 / 10) * (K : ℝ) * Λ)) < -Real.log 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := snu1_one_le_m h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hL2 : (4 : ℝ) ≤ L2 := snu1_four_le_L2 h
  have hΛ : (1 : ℝ) ≤ Λ := snu1_one_le_Λ h
  have hK := h.KΛ_ge
  have hl1 := snu1_log_two_le_one
  have ha : Real.log (2 * (m : ℝ)) ≤ L2 := h.log_le_L2 (by linarith) (snu1_two_m_le h)
  have hb : Real.log (Δ / 2 + 1 + (m : ℝ)) ≤ L2 := h.log_le_L2 (snu1_base_pos h) (snu1_base_le h)
  have hc : Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) ≤
      Real.log 2 + (Λ + L2) := by
    have hY := snu1_one_le_expY h
    have hε := snu1_eps_le_one h
    calc Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ))
        ≤ Real.log (2 * Real.exp (Λ + L2)) := by
          refine Real.log_le_log (by positivity) ?_
          rw [max_eq_right hY]
          linarith
      _ = Real.log 2 + (Λ + L2) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hd : Real.log (Real.exp (-(9 / 10) * (K : ℝ) * Λ)) = -(9 / 10) * (K : ℝ) * Λ :=
    Real.log_exp _
  have ha' := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 2 * (m : ℝ) + 1 by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2 by positivity)
  have hc' := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ (m : ℝ) by positivity)
  have p1 : 0 ≤ (m : ℝ) * L2 * ((m : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hm0 (by linarith)) (sub_nonneg.mpr hm1)
  have p2 : 0 ≤ L2 * ((m : ℝ) - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hm1)
  have p3 : 0 ≤ (m : ℝ) * (1 - Real.log 2) := mul_nonneg hm0 (sub_nonneg.mpr hl1)
  have p4 : 0 ≤ (m : ℝ) * (Λ - 1) := mul_nonneg hm0 (sub_nonneg.mpr hΛ)
  linarith

/-- The Step B residual is at most `exp (-50 m Λ - 50 m^2 L2)` for `d_n = 1`. -/
theorem Sharp1RegimeNum.residual_le {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) :
    (m : ℝ) * (((2 * m).factorial : ℝ) * ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (2 * m) *
        (max 1 (Real.exp (Λ + L2))) ^ m) * (Δ / 2 + 1 + (m : ℝ)) ^ m *
      Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤
    Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := snu1_one_le_m h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hL2 : (4 : ℝ) ≤ L2 := snu1_four_le_L2 h
  have hΛ : (1 : ℝ) ≤ Λ := snu1_one_le_Λ h
  have hK := h.KΛ_ge
  have hY := snu1_one_le_expY h
  have hB0 : 0 ≤ Δ / 2 + 1 + (m : ℝ) := (snu1_base_pos h).le
  have hBL : Δ / 2 + 1 + (m : ℝ) ≤ Real.exp L2 := h.hLexp ▸ snu1_base_le h
  have h2m : ((2 * m : ℕ) : ℝ) ≤ Real.exp L2 := by
    rw [← h.hLexp]
    push_cast
    exact snu1_two_m_le h
  have h1 : (m : ℝ) ≤ Real.exp L2 := snu1_m_le_exp h
  have h2 : ((2 * m).factorial : ℝ) ≤ Real.exp (((2 * m : ℕ) : ℝ) * L2) :=
    snu1_factorial_le_exp h2m
  have h3 : ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (2 * m) ≤
      Real.exp (((m * (2 * m) : ℕ) : ℝ) * L2) := by
    rw [← pow_mul]
    exact snu1_pow_le_exp hB0 hBL _
  have h4 : (max 1 (Real.exp (Λ + L2))) ^ m ≤ Real.exp ((m : ℝ) * (Λ + L2)) := by
    rw [max_eq_right hY]
    exact snu1_pow_le_exp (Real.exp_pos _).le le_rfl _
  have h5 : (Δ / 2 + 1 + (m : ℝ)) ^ m ≤ Real.exp ((m : ℝ) * L2) := snu1_pow_le_exp hB0 hBL m
  have p1 : 0 ≤ (m : ℝ) * L2 * ((m : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hm0 (by linarith)) (sub_nonneg.mpr hm1)
  have p2 : 0 ≤ L2 * ((m : ℝ) - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hm1)
  have p5 : 0 ≤ Λ * ((m : ℝ) - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hm1)
  calc (m : ℝ) * (((2 * m).factorial : ℝ) * ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (2 * m) *
          (max 1 (Real.exp (Λ + L2))) ^ m) * (Δ / 2 + 1 + (m : ℝ)) ^ m *
        Real.exp (-(9 / 10) * (K : ℝ) * Λ)
      ≤ Real.exp L2 * (Real.exp (((2 * m : ℕ) : ℝ) * L2) *
          Real.exp (((m * (2 * m) : ℕ) : ℝ) * L2) *
          Real.exp ((m : ℝ) * (Λ + L2))) * Real.exp ((m : ℝ) * L2) *
        Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by
        gcongr
    _ ≤ Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := by
        simp only [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        linarith

/-- The floor term `1 / ((m - 1)! * lam0 ^ (m - 1))` dominates `exp (-4 m L2)`. -/
theorem Sharp1RegimeNum.floor_le {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {lam0 : ℝ} (hlam1 : 1 ≤ lam0) (hlam : lam0 ≤ 2 * L) :
    Real.exp (-4 * (m : ℝ) * L2) ≤ 1 / ((((m - 1).factorial : ℕ) : ℝ) * lam0 ^ (m - 1)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := snu1_one_le_m h
  have hL2 : (4 : ℝ) ≤ L2 := snu1_four_le_L2 h
  have hl1 : Real.log 2 ≤ 1 := snu1_log_two_le_one
  have hm_exp : ((m - 1 : ℕ) : ℝ) ≤ Real.exp L2 := by
    have h1 := snu1_m_le_exp h
    have h2 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
    linarith
  have hfact : (((m - 1).factorial : ℕ) : ℝ) ≤ Real.exp (((m - 1 : ℕ) : ℝ) * L2) :=
    snu1_factorial_le_exp hm_exp
  have hlam_exp : lam0 ≤ Real.exp (2 * L2) := by
    have h2L2 : 2 * L ≤ Real.exp (2 * L2) := by
      have e : Real.exp (2 * L2) = Real.exp L2 * Real.exp L2 := by
        rw [two_mul, Real.exp_add]
      have hexp : 4 ≤ Real.exp L2 := by linarith [Real.add_one_le_exp L2]
      have he : Real.exp L2 = L := h.hLexp.symm
      rw [e, he]
      nlinarith
    linarith
  have hpow : lam0 ^ (m - 1) ≤ Real.exp (((m - 1 : ℕ) : ℝ) * (2 * L2)) :=
    snu1_pow_le_exp (by linarith) hlam_exp (m - 1)
  have hden : ((((m - 1).factorial : ℕ) : ℝ) * lam0 ^ (m - 1)) ≤
      Real.exp (4 * (m : ℝ) * L2) := by
    calc ((((m - 1).factorial : ℕ) : ℝ) * lam0 ^ (m - 1))
        ≤ Real.exp (((m - 1 : ℕ) : ℝ) * L2) * Real.exp (((m - 1 : ℕ) : ℝ) * (2 * L2)) :=
          mul_le_mul hfact hpow (pow_nonneg (by linarith) _) (Real.exp_pos _).le
      _ = Real.exp (((m - 1 : ℕ) : ℝ) * L2 + ((m - 1 : ℕ) : ℝ) * (2 * L2)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (4 * (m : ℝ) * L2) := by
          apply Real.exp_le_exp.mpr
          have hm1' : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
          have hL20 : 0 ≤ L2 := by linarith
          nlinarith
  have hden_pos : 0 < (((m - 1).factorial : ℕ) : ℝ) * lam0 ^ (m - 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (by linarith) _)
  rw [show -4 * (m : ℝ) * L2 = -(4 * (m : ℝ) * L2) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ hden_pos hden

private lemma sso1_log_choose_bounds {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    (x : ℝ) * Real.log ((y : ℝ) / (x : ℝ)) ≤ Real.log ((y.choose x : ℕ) : ℝ) ∧
      Real.log ((y.choose x : ℕ) : ℝ) ≤ (x : ℝ) * (Real.log ((y : ℝ) / (x : ℝ)) + 1) := by
  have hx0 : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hy0 : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hx hxy)
  have hr0 : (0 : ℝ) < (y : ℝ) / (x : ℝ) := div_pos hy0 hx0
  have hc0 : (0 : ℝ) < (y.choose x : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hxy)
  constructor
  · rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hr0 x) (SingmastersConjecture.div_pow_le_choose hxy)
  · have hA := SingmastersConjecture.choose_le_pow_div_factorial y x
    have hB := Real.pow_div_factorial_le_exp (x : ℝ) hx0.le x
    have hfact : (0 : ℝ) < (x.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos x)
    have hxx : (0 : ℝ) < (x : ℝ) ^ x := pow_pos hx0 x
    rw [div_le_iff₀ hfact] at hB
    have hC : (y.choose x : ℝ) ≤ ((y : ℝ) / (x : ℝ)) ^ x * Real.exp (x : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div]
      refine hA.trans ?_
      rw [div_le_div_iff₀ hfact hxx]
      have hmul := mul_le_mul_of_nonneg_left hB (pow_nonneg hy0.le x)
      linarith
    have hD := Real.log_le_log hc0 hC
    rw [Real.log_mul (pow_pos hr0 x).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hD
    linarith

/-- Bounds on a binomial solution `y.choose x = t` in the linear (`d_n = 1`) subinterval. -/
theorem Sharp1RegimeNum.solution_bounds {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {t x y : ℕ} (hL : L = Real.log (t : ℝ))
    (hchoose : y.choose x = t) (_hxy : 2 * x ≤ y) (hx_lo : m0 ≤ (x : ℝ))
    (hx_hi : (x : ℝ) ≤ m0 + Δ) :
    16 * x ≤ y ∧ (y : ℝ) ≤ Real.exp (Λ + L2) ∧
      256 * (y : ℝ) * (8 * (x : ℝ) / (y : ℝ)) ^ (K + 1) ≤
        Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by
  have hm0 : 0 < m0 := h.hm0pos
  have hΛ95 : (10 : ℝ) ^ 95 ≤ Λ := h.Λ_ge
  have hΛpos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ95
  have hL2pos : 0 < L2 := lt_of_lt_of_le (by norm_num) h.hL2
  have hLeq : L = Λ * m0 := (div_eq_iff hm0.ne').mp h.hΛ.symm
  have hΔ : Δ ≤ 45 / 10 ^ 5 * m0 := h.Δ_le_m0
  have hm0L : (10 : ℝ) ^ 95 * m0 ≤ L := h.m0_le_L
  have hx0 : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hm0 hx_lo
  have hxn : 0 < x := Nat.cast_pos.mp hx0
  have hxy' : x ≤ y := by omega
  have hy0 : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hxn hxy')
  have hxL : (x : ℝ) ≤ L := by linarith
  obtain ⟨hlo, hhi⟩ := sso1_log_choose_bounds hxn hxy'
  rw [hchoose, ← hL] at hlo hhi
  set u : ℝ := Real.log ((y : ℝ) / (x : ℝ)) with hu
  have hu_le : u ≤ Λ := by
    by_contra hcon
    push Not at hcon
    have h1 := mul_lt_mul_of_pos_left hcon hx0
    have h2 := mul_le_mul_of_nonneg_right hx_lo hΛpos.le
    linarith
  have hu_ge : 99 / 100 * Λ + 8 ≤ u := by
    by_contra hcon
    push Not at hcon
    have h1 : (x : ℝ) * (u + 1) < (x : ℝ) * (99 / 100 * Λ + 9) :=
      mul_lt_mul_of_pos_left (by linarith) hx0
    have h2 : (x : ℝ) * (99 / 100 * Λ + 9) ≤ (m0 + 45 / 10 ^ 5 * m0) * (99 / 100 * Λ + 9) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : 0 ≤ m0 * (Λ - 10 ^ 4) := mul_nonneg hm0.le (by linarith)
    linarith
  have hratio : (y : ℝ) / (x : ℝ) = Real.exp u := (Real.exp_log (div_pos hy0 hx0)).symm
  have hyx : (y : ℝ) = Real.exp u * (x : ℝ) := (div_eq_iff hx0.ne').mp hratio
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (16 : ℝ) * (x : ℝ) ≤ (y : ℝ) := by
      rw [hyx]
      have hexp := Real.add_one_le_exp u
      exact mul_le_mul_of_nonneg_right (by linarith) hx0.le
    exact_mod_cast h1
  · have hlogx : Real.log (x : ℝ) ≤ L2 := h.log_le_L2 hx0 hxL
    have hlogy : Real.log (y : ℝ) = u + Real.log (x : ℝ) := by
      rw [hu, Real.log_div hy0.ne' hx0.ne']
      ring
    rw [← Real.log_le_iff_le_exp hy0]
    linarith
  · set r : ℝ := 8 * (x : ℝ) / (y : ℝ) with hr
    have hr0 : 0 ≤ r := by positivity
    have hr_le : r ≤ Real.exp (-(99 / 100 * Λ)) := by
      rw [hr, div_le_iff₀ hy0, hyx, ← mul_assoc, ← Real.exp_add]
      have hexp := Real.add_one_le_exp (-(99 / 100 * Λ) + u)
      exact mul_le_mul_of_nonneg_right (by linarith) hx0.le
    have hyr : (y : ℝ) * r = 8 * (x : ℝ) := by
      rw [hr]
      field_simp
    have hpow : r ^ K ≤ Real.exp ((K : ℝ) * (-(99 / 100 * Λ))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ hr0 hr_le K
    have h2048 : 2048 * (x : ℝ) ≤ Real.exp (2048 + L2) := by
      rw [Real.exp_add, ← h.hLexp]
      have hexp := Real.add_one_le_exp (2048 : ℝ)
      exact mul_le_mul (by linarith) hxL hx0.le (Real.exp_pos _).le
    have hK : (200 : ℝ) ≤ (K : ℝ) := by
      have hK1 := h.K_ge
      have hm1 := h.m_ge
      linarith
    have hKΛ : 200 * Λ ≤ (K : ℝ) * Λ := mul_le_mul_of_nonneg_right hK hΛpos.le
    have hL2Λ := h.hL2Λ
    calc 256 * (y : ℝ) * r ^ (K + 1) = 2048 * (x : ℝ) * r ^ K := by
          rw [pow_succ]
          linear_combination 256 * r ^ K * hyr
      _ ≤ Real.exp (2048 + L2) * Real.exp ((K : ℝ) * (-(99 / 100 * Λ))) :=
          mul_le_mul h2048 hpow (pow_nonneg hr0 K) (Real.exp_pos _).le
      _ = Real.exp (2048 + L2 + (K : ℝ) * (-(99 / 100 * Λ))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by
          apply Real.exp_le_exp.mpr
          linarith

/-- Normalized amplitude `A0` at the midpoint `x0` is at least `1`. -/
theorem Sharp1RegimeNum.one_le_A0 {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    1 ≤ 1 / x0 * Real.exp ((L + Analytic.logFact x0) / x0) := by
  have hm0 : 0 < m0 := h.hm0pos
  have hΔ20 : (10 : ℝ) ^ 20 ≤ Δ := h.Δ_ge
  have hΔ : Δ ≤ 45 / 10 ^ 5 * m0 := h.Δ_le_m0
  have hm0L : (10 : ℝ) ^ 95 * m0 ≤ L := h.m0_le_L
  have hx1 : 1 ≤ x0 := by linarith
  have hx0 : 0 < x0 := by linarith
  have hLx : 2 ≤ L / x0 := by
    rw [le_div_iff₀ hx0]
    linarith
  have hlf := (Analytic.logFact_div_bounds hx1).1
  have hexp : Real.log x0 ≤ (L + Analytic.logFact x0) / x0 := by
    rw [add_div]
    linarith
  have hx0_le : x0 ≤ Real.exp ((L + Analytic.logFact x0) / x0) := by
    rw [← Real.log_le_iff_le_exp hx0]
    exact hexp
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hx0, one_mul]
  exact hx0_le

/-! ## Section 4: Curve evaluation and `sharp1StepAB_local_relation` -/

/-- Center `m_star = ⌊m0 + Δ₁(L) / 2⌋` for the linear (`d_n = 1`) subinterval. -/
noncomputable def sharp1StepCenter (L m0 : ℝ) : ℤ := ⌊m0 + sharp1SubWidth L / 2⌋

/-- Center inverse coordinate `u0 = 1 / m_star`. -/
noncomputable def sharp1StepU0 (L m0 : ℝ) : ℝ := 1 / (sharp1StepCenter L m0 : ℝ)

/-- Slope `λ0 = deriv (gReal L) u0`. -/
noncomputable def sharp1StepLam0 (L m0 : ℝ) : ℝ :=
  deriv (gReal L) (sharp1StepU0 L m0)

/-- Recentered first Bernoulli curve component `G1`. -/
noncomputable def sharp1StepG1 (L m0 : ℝ) (w : ℝ) : ℝ :=
  (GhatC L (sharp1KOrder L m0) (sharp1StepU0 L m0) (w : ℂ)).re

/-- Node coordinates `w_r' = λ0 * (1 / x_{rev r'} - u0)`. -/
noncomputable def sharp1StepNodes (L m0 : ℝ) {n : ℕ} (xs : Fin n → ℕ) (r' : Fin n) : ℝ :=
  sharp1StepLam0 L m0 * (1 / (xs (Fin.rev r') : ℝ) - sharp1StepU0 L m0)

private lemma Sharp1RegimeNum.x0_facts {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    m0 ≤ x0 ∧ x0 ≤ 2 * m0 ∧ 2 * x0 ≤ L := by
  have h1 := h.Δ_ge
  have h2 := h.Δ_le_m0
  have h3 := h.m0_le_L
  have h4 := h.hm0pos
  refine ⟨by linarith, by linarith, by nlinarith⟩

private lemma Sharp1RegimeNum.node_gap {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {lam0 : ℝ} (hlam : L < lam0) {a b : ℕ} (hab : a < b)
    (ha : m0 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ m0 + Δ) :
    L / (5 * m0 ^ 2) ≤ lam0 * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
  have hm0 := h.hm0pos
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le hm0 ha
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hb0 : (0 : ℝ) < b := by linarith
  have hΔ := h.Δ_le_m0
  have hbM : (b : ℝ) ≤ 2 * m0 := by linarith
  have haM : (a : ℝ) ≤ 2 * m0 := by linarith
  have hprod : (a : ℝ) * b ≤ 5 * m0 ^ 2 := by nlinarith
  have hdiff : 1 / (a : ℝ) - 1 / (b : ℝ) = ((b : ℝ) - a) / (a * b) := by field_simp
  have h1 : 1 / (5 * m0 ^ 2) ≤ ((b : ℝ) - a) / (a * b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hdiff]
  calc L / (5 * m0 ^ 2) = L * (1 / (5 * m0 ^ 2)) := by ring
    _ ≤ lam0 * (((b : ℝ) - a) / (a * b)) :=
        mul_le_mul hlam.le h1 (by positivity) (by linarith [h.L_pos])

private lemma Sharp1RegimeNum.node_abs {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {lam0 x0 : ℝ} (hlam0 : 0 < lam0) (hlam : lam0 ≤ 2 * L)
    (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2) {a : ℕ}
    (ha : m0 ≤ (a : ℝ)) (hb : (a : ℝ) ≤ m0 + Δ) :
    |lam0 * (1 / (a : ℝ) - 1 / x0)| ≤ 1 / 1000 * Λ := by
  have hm0 := h.hm0pos
  have hm0_ge := h.m0_ge
  have hΔ := h.Δ_le_m0
  have hΔpos := h.hΔpos
  have hx0 : m0 ≤ x0 := (h.x0_facts hx0_lo hx0_hi).1
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le hm0 ha
  have hx00 : 0 < x0 := lt_of_lt_of_le hm0 hx0
  have hdiff : 1 / (a : ℝ) - 1 / x0 = (x0 - a) / (a * x0) := by field_simp
  have hnum : |x0 - (a : ℝ)| ≤ Δ / 2 + 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hden : m0 ^ 2 ≤ (a : ℝ) * x0 := by nlinarith
  have h1 : |x0 - (a : ℝ)| / ((a : ℝ) * x0) ≤ (Δ / 2 + 1) / m0 ^ 2 :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  have h2 : (Δ / 2 + 1) / m0 ^ 2 ≤ 1 / 2000 * (1 / m0) := by
    rw [div_le_iff₀ (by positivity)]
    have e : 1 / 2000 * (1 / m0) * m0 ^ 2 = m0 / 2000 := by field_simp
    rw [e]
    linarith
  rw [hdiff, abs_mul, abs_of_pos hlam0, abs_div, abs_of_pos (mul_pos ha0 hx00)]
  calc lam0 * (|x0 - (a : ℝ)| / ((a : ℝ) * x0)) ≤ 2 * L * (1 / 2000 * (1 / m0)) :=
        mul_le_mul hlam (h1.trans h2) (by positivity) (by linarith [h.L_pos])
    _ = 1 / 1000 * Λ := by
        rw [h.hΛ]
        ring

/-- Center facts in the linear (`d_n = 1`) regime. -/
theorem sharp1StepCenter_facts {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0) :
    m0 + sharp1SubWidth (Real.log (t : ℝ)) / 2 - 1 <
      (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) ∧
    (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) ≤
      m0 + sharp1SubWidth (Real.log (t : ℝ)) / 2 ∧
    Real.log (t : ℝ) < sharp1StepLam0 (Real.log (t : ℝ)) m0 ∧
    sharp1StepLam0 (Real.log (t : ℝ)) m0 < 2 * Real.log (t : ℝ) := by
  have h := sharp1RegimeNum_of_inRegime hreg
  have hlo : m0 + sharp1SubWidth (Real.log (t : ℝ)) / 2 - 1 <
      (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) := by
    have h1 := Int.lt_floor_add_one (m0 + sharp1SubWidth (Real.log (t : ℝ)) / 2)
    unfold sharp1StepCenter
    linarith
  have hhi : (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) ≤
      m0 + sharp1SubWidth (Real.log (t : ℝ)) / 2 := Int.floor_le _
  obtain ⟨h1, -, h3⟩ := h.x0_facts hlo hhi
  have hx0 : (0 : ℝ) < (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) :=
    lt_of_lt_of_le h.hm0pos h1
  have hu0 : 0 < sharp1StepU0 (Real.log (t : ℝ)) m0 := by
    unfold sharp1StepU0
    positivity
  have hu1 : sharp1StepU0 (Real.log (t : ℝ)) m0 ≤ 1 := by
    unfold sharp1StepU0
    rw [div_le_one hx0]
    linarith [h.m0_ge]
  refine ⟨hlo, hhi, lt_deriv_gReal _ hu0 hu1, deriv_gReal_lt_two_mul hu0 hu1 ?_⟩
  have e : 2 / sharp1StepU0 (Real.log (t : ℝ)) m0 =
      2 * (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) := by
    unfold sharp1StepU0
    field_simp
  rw [e]
  exact h3

/-- Positivity and upper bound `≤ 1 / 42` for `sharp1StepU0`. -/
theorem sharp1StepU0_pos_le {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0) :
    0 < sharp1StepU0 (Real.log (t : ℝ)) m0 ∧
    sharp1StepU0 (Real.log (t : ℝ)) m0 ≤ 1 / 42 := by
  have h := sharp1RegimeNum_of_inRegime hreg
  obtain ⟨hlo, hhi, -, -⟩ := sharp1StepCenter_facts hreg
  obtain ⟨h1, -, -⟩ := h.x0_facts hlo hhi
  have h2 := h.m0_ge
  have hx0 : (0 : ℝ) < (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) := by linarith
  unfold sharp1StepU0
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hx0 (by norm_num)]
  linarith

/-- Uniform separation of the recentered `d_n = 1` nodes. -/
theorem sharp1StepNodes_gap {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0)
    {n : ℕ} (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharp1SubWidth (Real.log (t : ℝ))))
    {i j : Fin n} (hij : i < j) :
    Real.log (t : ℝ) / (5 * m0 ^ 2) ≤
      sharp1StepNodes (Real.log (t : ℝ)) m0 xs j -
        sharp1StepNodes (Real.log (t : ℝ)) m0 xs i := by
  have h := sharp1RegimeNum_of_inRegime hreg
  obtain ⟨-, -, hlam, -⟩ := sharp1StepCenter_facts hreg
  have hx : xs (Fin.rev j) < xs (Fin.rev i) := hxs (Fin.rev_lt_rev.mpr hij)
  have hg := h.node_gap hlam hx (hI _).1 (hI _).2
  unfold sharp1StepNodes
  calc Real.log (t : ℝ) / (5 * m0 ^ 2)
      ≤ sharp1StepLam0 (Real.log (t : ℝ)) m0 *
          (1 / (xs (Fin.rev j) : ℝ) - 1 / (xs (Fin.rev i) : ℝ)) := hg
    _ = _ := by ring

/-- Strict monotonicity of the recentered `d_n = 1` nodes. -/
theorem sharp1StepNodes_strictMono {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0)
    {n : ℕ} (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharp1SubWidth (Real.log (t : ℝ)))) :
    StrictMono (sharp1StepNodes (Real.log (t : ℝ)) m0 xs) := by
  intro i j hij
  have h := sharp1RegimeNum_of_inRegime hreg
  have hgap := sharp1StepNodes_gap hreg xs hxs hI hij
  have hpos : 0 < Real.log (t : ℝ) / (5 * m0 ^ 2) :=
    div_pos h.L_pos (by have := h.hm0pos; positivity)
  linarith

/-- Uniform `|w| ≤ (1 / 1000) * (L / m0)` bound on all recentered `d_n = 1` nodes. -/
theorem abs_sharp1StepNodes_le {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0)
    {n : ℕ} (xs : Fin n → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharp1SubWidth (Real.log (t : ℝ))))
    (r' : Fin n) :
    |sharp1StepNodes (Real.log (t : ℝ)) m0 xs r'| ≤ 1 / 1000 * (Real.log (t : ℝ) / m0) := by
  have h := sharp1RegimeNum_of_inRegime hreg
  obtain ⟨hlo, hhi, hlam, hlam2⟩ := sharp1StepCenter_facts hreg
  have hlam0 : 0 < sharp1StepLam0 (Real.log (t : ℝ)) m0 := lt_trans h.L_pos hlam
  exact h.node_abs hlam0 hlam2.le hlo hhi (hI _).1 (hI _).2

private lemma sharp1_ghatC_node (L : ℝ) (K : ℕ) {u0 x n : ℝ} (hu0 : 0 < u0) (hx : 0 < x)
    (hlam : deriv (gReal L) u0 ≠ 0) (hn : nKC L K (x : ℂ) = (n : ℂ)) :
    GhatC L K u0 ((deriv (gReal L) u0 * (1 / x - u0) : ℝ) : ℂ) =
      (((1 / x * n - (1 - 1 / x) / 2) /
        (u0 * Real.exp ((L + Analytic.logFact (1 / u0)) / (1 / u0))) : ℝ) : ℂ) := by
  have h1u : 0 < 1 / u0 := by positivity
  have hlamC : ((deriv (gReal L) u0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have harg : (u0 : ℂ) + ((deriv (gReal L) u0 * (1 / x - u0) : ℝ) : ℂ) /
      ((deriv (gReal L) u0 : ℝ) : ℂ) = ((1 / x : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  have hinv : (1 : ℂ) / ((1 / x : ℝ) : ℂ) = (x : ℂ) := by
    push_cast
    field_simp
  unfold GhatC GtildeC
  rw [harg, hinv, hn, F0C_ofReal L h1u]
  push_cast
  ring

private lemma sharp1_lin_residual_le {m : ℕ} (m_star : ℤ) (c : Fin 2 → Fin m → ℤ)
    {x y n δ Cmax ε : ℝ} (hδm : 1 ≤ δ + (m : ℝ)) (hx : |x - (m_star : ℝ)| ≤ δ)
    (hCmax : 0 ≤ Cmax) (hc : ∀ j i, |(c j i : ℝ)| ≤ Cmax)
    (hrel : ∑ j : Fin 2, (∑ i : Fin m, (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) x) *
      y ^ (j : ℕ) = 0)
    (hn : |y - n| ≤ ε) :
    |∑ j : Fin 2, (∑ i : Fin m, (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) x) * n ^ (j : ℕ)| ≤
      (m : ℝ) * Cmax * (δ + (m : ℝ)) ^ m * ε := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hx
  have hbin : ∀ i : Fin m, |shiftedBinomR m_star (i : ℕ) x| ≤ (δ + (m : ℝ)) ^ m := by
    intro i
    refine (abs_shiftedBinomR_le m_star i x).trans ?_
    have hi' : ((i : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast i.isLt.le
    have h1 : (|x - (m_star : ℝ)| + ((i : ℕ) : ℝ)) ^ (i : ℕ) ≤ (δ + (m : ℝ)) ^ (i : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : (δ + (m : ℝ)) ^ (i : ℕ) ≤ (δ + (m : ℝ)) ^ m := pow_le_pow_right₀ hδm i.isLt.le
    have h3 : (1 : ℝ) ≤ ((i : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    exact (div_le_self (by positivity) h3).trans (h1.trans h2)
  set T : ℝ := (m : ℝ) * Cmax * (δ + (m : ℝ)) ^ m with hT
  have hT0 : 0 ≤ T := by positivity
  have h1 : |∑ i : Fin m, (c 1 i : ℝ) * shiftedBinomR m_star (i : ℕ) x| ≤ T := by
    calc |∑ i : Fin m, (c 1 i : ℝ) * shiftedBinomR m_star (i : ℕ) x|
        ≤ ∑ i : Fin m, |(c 1 i : ℝ) * shiftedBinomR m_star (i : ℕ) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, Cmax * (δ + (m : ℝ)) ^ m := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hc 1 i) (hbin i) (abs_nonneg _) hCmax
      _ = T := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hT]
          ring
  rw [Fin.sum_univ_two] at hrel ⊢
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at hrel ⊢
  generalize (∑ i : Fin m, (c 0 i : ℝ) * shiftedBinomR m_star (i : ℕ) x) = a0 at hrel ⊢
  generalize (∑ i : Fin m, (c 1 i : ℝ) * shiftedBinomR m_star (i : ℕ) x) = a1 at hrel h1 ⊢
  have e : a0 + a1 * n = a1 * (n - y) := by
    have e0 : a0 = -(a1 * y) := by linarith
    rw [e0]
    ring
  have hny : |n - y| ≤ ε := by
    rw [abs_sub_comm]
    exact hn
  rw [e, abs_mul]
  exact mul_le_mul h1 hny (abs_nonneg _) hT0

private lemma Sharp1RegimeNum.norm_nKC_le_on_disk {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : Sharp1RegimeNum L L2 Λ m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2)
    {z : ℂ} (hz : z ∈ Metric.closedBall (x0 : ℂ) (sharp1CDisk * x0)) :
    ‖nKC L K z‖ ≤ 10 * (1 + sharp1CDisk) * x0 * Real.exp (L / ((1 - sharp1CDisk) * x0)) := by
  have hx0_ge : m0 ≤ x0 := (h.x0_facts hx0_lo hx0_hi).1
  have hm0_ge := h.m0_ge
  have hx0_pos : 0 < x0 := by linarith
  have hc0 : (0 : ℝ) ≤ sharp1CDisk := by unfold sharp1CDisk; norm_num
  have hc1 : sharp1CDisk < 1 := by unfold sharp1CDisk; norm_num
  have hx0' : 1 < (1 - sharp1CDisk) * x0 := by unfold sharp1CDisk; linarith
  have hK1 : 1 ≤ K := by
    have h1 := h.K_ge
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h.one_le_m
    have h3 : (1 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast h3
  have hL0 : 0 ≤ L := h.L_pos.le
  obtain ⟨-, -, hy0⟩ := norm_F0C_y0C_disk_bounds hL0 hc0 hc1 hx0' hz
  have hznorm : ‖z‖ ≤ (1 + sharp1CDisk) * x0 := by
    have h1 : ‖z‖ ≤ ‖z - (x0 : ℂ)‖ + ‖(x0 : ℂ)‖ := by
      have h2 := norm_add_le (z - (x0 : ℂ)) (x0 : ℂ)
      rwa [sub_add_cancel] at h2
    have h2 : ‖z - (x0 : ℂ)‖ ≤ sharp1CDisk * x0 := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hz
    have h3 : ‖(x0 : ℂ)‖ = x0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0_pos]
    linarith
  refine norm_nKC_le_of_disk hK1 hL0 hc0 hc1 hx0' hz ?_
  calc 16 * max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
      ≤ 16 * max ((1 + sharp1CDisk) * x0) (2 * (K : ℝ)) *
          ((21 / ((1 - sharp1CDisk) * x0)) * Real.exp (-L / ((1 + sharp1CDisk) * x0))) := by
        gcongr
    _ ≤ 1 / 4 := h.nKC_small hx0_lo hx0_hi

private theorem sharp1StepA_core {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0)
    {m : ℕ} (hm : m = sharp1MDeg (Real.log (t : ℝ)) m0) (xs ys : Fin (2 * m + 1) → ℕ)
    (hxs : StrictMono xs) (hsol : ∀ r, (ys r, xs r) ∈ leftHalfSet t)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharp1SubWidth (Real.log (t : ℝ)))) :
    ∃ c : Fin 2 → Fin m → ℤ, (∃ i, c 1 i ≠ 0) ∧
      ∀ r, |∑ j : Fin 2, (∑ i : Fin m, (c j i : ℝ) *
          shiftedBinomR (sharp1StepCenter (Real.log (t : ℝ)) m0) (i : ℕ) (xs r : ℝ)) *
          (nKC (Real.log (t : ℝ)) (sharp1KOrder (Real.log (t : ℝ)) m0)
            (xs r : ℂ)).re ^ (j : ℕ)| ≤
        Real.exp (-50 * (m : ℝ) * (Real.log (t : ℝ) / m0) -
          50 * (m : ℝ) ^ 2 * Real.log (Real.log (t : ℝ))) := by
  have hnum : Sharp1RegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ)))
      (Real.log (t : ℝ) / m0) m0 (sharp1SubWidth (Real.log (t : ℝ))) m
      (sharp1KOrder (Real.log (t : ℝ)) m0) := by
    rw [hm]
    exact sharp1RegimeNum_of_inRegime hreg
  obtain ⟨hx0_lo, hx0_hi, -, -⟩ := sharp1StepCenter_facts hreg
  have ht2 : 2 ≤ t := le_trans (by norm_num) hreg.ht
  set L : ℝ := Real.log (t : ℝ) with hL
  set L2 : ℝ := Real.log L with hL2
  set Λ : ℝ := L / m0 with hΛ
  set Δ : ℝ := sharp1SubWidth L with hΔ
  set K : ℕ := sharp1KOrder L m0 with hK
  set m_star : ℤ := sharp1StepCenter L m0 with hms
  set x0 : ℝ := (m_star : ℝ) with hx0
  set εy : ℝ := Real.exp (-(9 / 10) * (K : ℝ) * Λ) with hεy
  set Ymax : ℝ := Real.exp (Λ + L2) with hY
  obtain ⟨hx0_ge, -, -⟩ := hnum.x0_facts hx0_lo hx0_hi
  have hm0_ge := hnum.m0_ge
  have hm1 : 1 ≤ m := hnum.one_le_m
  have hΔpos : 0 < Δ := hnum.hΔpos
  have hx0_pos : 0 < x0 := by linarith
  have hxr : ∀ r, m0 ≤ (xs r : ℝ) ∧ (xs r : ℝ) ≤ m0 + Δ := fun r => hI r
  have hxpos : ∀ r, (0 : ℝ) < (xs r : ℝ) := fun r => by linarith [(hxr r).1]
  have hx2 : ∀ r, 2 ≤ xs r := fun r => by
    have h1 : (2 : ℝ) ≤ (xs r : ℝ) := by linarith [(hxr r).1]
    exact_mod_cast h1
  have hsolb : ∀ r, 16 * xs r ≤ ys r ∧ (ys r : ℝ) ≤ Ymax ∧
      256 * (ys r : ℝ) * (8 * (xs r : ℝ) / (ys r : ℝ)) ^ (K + 1) ≤ εy :=
    fun r => hnum.solution_bounds hL (hsol r).1 (hsol r).2 (hxr r).1 (hxr r).2
  have hacc : ∀ r, |(ys r : ℝ) - (nKC L K (xs r : ℂ)).re| ≤ εy := fun r =>
    (abs_nat_sub_nKC_re_le ht2 (hx2 r) (hsolb r).1 (hsol r).1).trans (hsolb r).2.2
  have hreal : ∀ r, (nKC L K (xs r : ℂ)).im = 0 := fun r => by
    have h1 := im_nKC_ofReal L K (hxpos r)
    rwa [Complex.ofReal_natCast] at h1
  have hδ0 : (0 : ℝ) ≤ Δ / 2 + 1 := by linarith
  have hδR : Δ / 2 + 1 < sharp1CDisk * x0 := by
    have h1 := hnum.Δ_le_m0
    unfold sharp1CDisk
    linarith
  have hBfpos : 0 < 10 * (1 + sharp1CDisk) * x0 * Real.exp (L / ((1 - sharp1CDisk) * x0)) := by
    unfold sharp1CDisk
    positivity
  have hcenter : ((m_star : ℤ) : ℂ) = ((x0 : ℝ) : ℂ) := by
    rw [hx0]
    push_cast
    rfl
  have hf : DifferentiableOn ℂ (nKC L K)
      (Metric.closedBall (m_star : ℂ) (sharp1CDisk * x0)) := by
    refine differentiableOn_nKC L K fun z hz => ?_
    have h1 : ‖z - (x0 : ℂ)‖ ≤ sharp1CDisk * x0 := by
      rw [← hcenter, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp hz
    have h2 : |(z - (x0 : ℂ)).re| ≤ ‖z - (x0 : ℂ)‖ := Complex.abs_re_le_norm _
    have h3 : (z - (x0 : ℂ)).re = z.re - x0 := by simp
    rw [h3] at h2
    have h4 := abs_le.mp (h2.trans h1)
    unfold sharp1CDisk at h4
    linarith [h4.1]
  have hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) (sharp1CDisk * x0),
      ‖nKC L K z‖ ≤ 10 * (1 + sharp1CDisk) * x0 * Real.exp (L / ((1 - sharp1CDisk) * x0)) := by
    intro z hz
    refine hnum.norm_nKC_le_on_disk hx0_lo hx0_hi ?_
    rw [← hcenter]
    exact Metric.sphere_subset_closedBall hz
  obtain ⟨c, hc, hrel, hcbd⟩ := exists_int_lin_relation_of_interval hm1 m_star (a := m0)
    (Y_max := Ymax) (ε_y := εy) hΔpos hδ0 hδR hf subset_rfl hBf
    (fun r => (xs r : ℤ)) (fun r => (ys r : ℤ)) (fun i j hij => Int.ofNat_lt.mpr (hxs hij))
    (fun r => by
      have h1 := hxr r
      simpa using h1)
    (fun r => by
      have h1 := hxr r
      rw [abs_le]
      push_cast
      constructor <;> linarith)
    (fun r => by
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact (hsolb r).2.1)
    (fun r => by
      have h1 : (((ys r : ℕ) : ℤ) : ℂ) - nKC L K (((xs r : ℕ) : ℤ) : ℂ) =
          (((ys r : ℝ) - (nKC L K (xs r : ℂ)).re : ℝ) : ℂ) := by
        push_cast
        apply Complex.ext <;> simp [hreal r]
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
      exact hacc r)
    (stepABound1_lt_half hm1 hΔpos hδ0 hδR hBfpos (hnum.stepAExponent1_lt hx0_lo hx0_hi))
    (stepAPert1_lt_half hm1 hδ0 (Real.exp_pos _) hnum.pert_exponent_lt)
  have hne := exists_ne_zero_of_int_lin_relation (by omega : m ≤ 2 * m + 1) m_star
    (fun r => (xs r : ℤ)) (fun r => (ys r : ℤ))
    (fun a b hab => hxs.injective (Int.natCast_inj.mp hab)) c hc hrel
  refine ⟨c, hne, fun r => ?_⟩
  have hrel' := hrel r
  simp only [Int.cast_natCast] at hrel'
  have hδm : (1 : ℝ) ≤ Δ / 2 + 1 + (m : ℝ) := by
    have h1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have hxδ : |(xs r : ℝ) - (m_star : ℝ)| ≤ Δ / 2 + 1 := by
    have h1 := hxr r
    rw [abs_le]
    constructor <;> linarith
  have hCmax : (0 : ℝ) ≤ ((2 * m).factorial : ℝ) * ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (2 * m) *
      (max 1 Ymax) ^ m := by positivity
  exact (sharp1_lin_residual_le m_star c hδm hxδ hCmax hcbd hrel' (hacc r)).trans
    hnum.residual_le

/-- **Linear (`d_n = 1`) Step A + Step B**: `2 * m + 1` representations in `[m0, m0 + Δ₁]` force
a nontrivial approximate linear relation in `realSystem1 (m + 1) m (sharp1StepG1 L m0)`. -/
theorem sharp1StepAB_local_relation {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0)
    {m : ℕ} (hm : m = sharp1MDeg (Real.log (t : ℝ)) m0) (xs ys : Fin (2 * m + 1) → ℕ)
    (hxs : StrictMono xs) (hsol : ∀ r, (ys r, xs r) ∈ leftHalfSet t)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharp1SubWidth (Real.log (t : ℝ)))) :
    ∃ d : Fin (m + 1 + m) → ℝ,
      (∃ s0, Real.exp (-4 * (m : ℝ) * Real.log (Real.log (t : ℝ))) ≤ |d s0|) ∧
      ∀ r' : Fin (m + 1 + m),
        |∑ s, realSystem1 (m + 1) m (sharp1StepG1 (Real.log (t : ℝ)) m0) s
            (sharp1StepNodes (Real.log (t : ℝ)) m0 xs (Fin.cast (by omega) r')) * d s| ≤
          Real.exp (-50 * (m : ℝ) * (Real.log (t : ℝ) / m0) -
            50 * (m : ℝ) ^ 2 * Real.log (Real.log (t : ℝ))) := by
  obtain ⟨c, ⟨i0, hi0⟩, hres⟩ := sharp1StepA_core hreg hm xs ys hxs hsol hI
  have hnum : Sharp1RegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ)))
      (Real.log (t : ℝ) / m0) m0 (sharp1SubWidth (Real.log (t : ℝ))) m
      (sharp1KOrder (Real.log (t : ℝ)) m0) := by
    rw [hm]
    exact sharp1RegimeNum_of_inRegime hreg
  obtain ⟨hx0_lo, hx0_hi, hlam_gt, hlam_lt⟩ := sharp1StepCenter_facts hreg
  set L : ℝ := Real.log (t : ℝ) with hL
  set L2 : ℝ := Real.log L with hL2
  set K : ℕ := sharp1KOrder L m0 with hK
  set m_star : ℤ := sharp1StepCenter L m0 with hms
  set u0 : ℝ := sharp1StepU0 L m0 with hu0def
  set lam0 : ℝ := sharp1StepLam0 L m0 with hlamdef
  obtain ⟨hx0_ge, -, -⟩ := hnum.x0_facts hx0_lo hx0_hi
  have hm0_ge := hnum.m0_ge
  have hm1 : 1 ≤ m := hnum.one_le_m
  have hLpos : 0 < L := hnum.L_pos
  have hx0pos : (0 : ℝ) < (m_star : ℝ) := by linarith
  have hu0_eq : u0 = 1 / (m_star : ℝ) := rfl
  have hu0pos : 0 < u0 := by
    rw [hu0_eq]
    positivity
  have hL1 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ L2 := le_trans (by norm_num) hnum.hL2
    nlinarith [hnum.L2_sq_le_L]
  have hlam1 : 1 ≤ lam0 := by linarith
  have hlam_ne : lam0 ≠ 0 := by linarith
  set A0 : ℝ := u0 * Real.exp ((L + Analytic.logFact (1 / u0)) / (1 / u0)) with hA0def
  have hA0 : 1 ≤ A0 := by
    have h := hnum.one_le_A0 hx0_lo hx0_hi
    have h1 : 1 / u0 = (m_star : ℝ) := by rw [hu0_eq, one_div_one_div]
    rw [hA0def, h1, hu0_eq]
    exact h
  have hA0pos : 0 < A0 := lt_of_lt_of_le one_pos hA0
  have hxr : ∀ r, m0 ≤ (xs r : ℝ) ∧ (xs r : ℝ) ≤ m0 + sharp1SubWidth L := fun r => hI r
  have hxpos : ∀ r, (0 : ℝ) < (xs r : ℝ) := fun r => by linarith [(hxr r).1]
  have hx1 : ∀ r, (1 : ℝ) ≤ (xs r : ℝ) := fun r => by linarith [(hxr r).1]
  have hGhat : ∀ r, GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ) =
      (((1 / (xs r : ℝ) * (nKC L K (xs r : ℂ)).re - (1 - 1 / (xs r : ℝ)) / 2) / A0 : ℝ) : ℂ) := by
    intro r
    have him : (nKC L K ((xs r : ℝ) : ℂ)).im = 0 := im_nKC_ofReal L K (hxpos r)
    have hn : nKC L K ((xs r : ℝ) : ℂ) = (((nKC L K (xs r : ℂ)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_natCast] at him ⊢
      exact Complex.ext rfl (by simp [him])
    exact sharp1_ghatC_node L K hu0pos (hxpos r) hlam_ne hn
  have hG1 : ∀ r, A0 * sharp1StepG1 L m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
      1 / (xs r : ℝ) * (nKC L K (xs r : ℂ)).re - (1 - 1 / (xs r : ℝ)) / 2 := by
    intro r
    have h1 : sharp1StepG1 L m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
        (GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ)).re := rfl
    rw [h1, hGhat r, Complex.ofReal_re, mul_div_cancel₀ _ hA0pos.ne']
  have hu : ∀ r, u0 + lam0 * (1 / (xs r : ℝ) - u0) / lam0 = 1 / (xs r : ℝ) := by
    intro r
    field_simp
    ring
  have hune : ∀ r, u0 + lam0 * (1 / (xs r : ℝ) - u0) / lam0 ≠ 0 := by
    intro r
    rw [hu r]
    exact (one_div_pos.mpr (hxpos r)).ne'
  have hn : ∀ r, (xs r : ℝ) * (A0 * sharp1StepG1 L m0 (lam0 * (1 / (xs r : ℝ) - u0))) +
      ((xs r : ℝ) - 1) / 2 = (nKC L K (xs r : ℂ)).re := by
    intro r
    have hx := (hxpos r).ne'
    rw [hG1 r]
    field_simp
    ring
  have hpow : ∀ (r : Fin (2 * m + 1)) (k : ℕ), |(1 / (xs r : ℝ)) ^ k| ≤ 1 := by
    intro r k
    rw [abs_pow, abs_of_pos (one_div_pos.mpr (hxpos r))]
    exact pow_le_one₀ (by positivity) (by rw [div_le_one (hxpos r)]; exact hx1 r)
  have hfloor := hnum.floor_le hlam1 hlam_lt.le
  let c3 : Fin 3 → Fin m → ℤ := fun j i => if h : (j : ℕ) < 2 then c ⟨j, h⟩ i else 0
  have hc2 : ∀ i, c3 2 i = 0 := fun _ => rfl
  have hc1 : ∃ i, c3 1 i ≠ 0 := ⟨i0, hi0⟩
  obtain ⟨d, ⟨s0, hs0⟩, hev⟩ := exists_coeffs_dn1 hm1 m_star c3 u0 lam0 A0 hlam1 hA0 hc2 hc1
  refine ⟨d, ⟨s0, hfloor.trans hs0⟩, fun r' => ?_⟩
  set r : Fin (2 * m + 1) := Fin.rev (Fin.cast (by omega) r') with hr
  have hnode : sharp1StepNodes L m0 xs (Fin.cast (by omega) r') =
      lam0 * (1 / (xs r : ℝ) - u0) := rfl
  rw [hnode, hev (sharp1StepG1 L m0) _ (hune r), hu r, one_div_one_div, hn r, abs_mul]
  have heq_sum : ∑ j : Fin 3, (∑ i : Fin m, (c3 j i : ℝ) *
        shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ) =
      ∑ j : Fin 2, (∑ i : Fin m, (c j i : ℝ) *
        shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    have hc2_z : ∑ i : Fin m, (c3 2 i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc2 i, Int.cast_zero, zero_mul]
    rw [hc2_z, zero_mul, add_zero]
    rfl
  rw [heq_sum]
  calc |(1 / (xs r : ℝ)) ^ m| * |∑ j : Fin 2, (∑ i : Fin m, (c j i : ℝ) *
        shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ)|
      ≤ 1 * Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * L2) :=
        mul_le_mul (hpow r _) (hres r) (abs_nonneg _) zero_le_one
    _ = Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * L2) := one_mul _

end SingmastersConjecture.Outer.SqrtLogBound
