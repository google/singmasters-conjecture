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
public import SingmastersConjecture.Outer.SqrtLogBound.StepAB

/-!
# Sharp Step A + Step B on a subinterval for Milestone 1 (`d_n = 2`)

This module mirrors `StepAB.lean` with optimized `d_n = 2` parameters
`sharpEps = 137 / 1000`, `sharpCDisk = 114 / 1000`, `sharpGammaWidth = 1201 / 1000000`, and
lower threshold `sharpCStar = 92`, reusing the parameter-independent `BinomialBP` and Step B
algebra (`exists_coeffs_dn2`, `exists_coeffs_dn1`) from `StepAB.lean`.
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 0: Sharp parameters and subinterval regime -/

/-- Sharp degree parameter `ε = 137 / 1000`. -/
noncomputable def sharpEps : ℝ := 137 / 1000

/-- Sharp Cauchy disk ratio `c = 114 / 1000`. -/
noncomputable def sharpCDisk : ℝ := 114 / 1000

/-- Sharp subinterval width constant `γ = 1201 / 1000000`. -/
noncomputable def sharpGammaWidth : ℝ := 1201 / 1000000

/-- Sharp lower threshold constant `C_* = 92`. -/
noncomputable def sharpCStar : ℝ := 92

/-- Sharp subinterval width `Δ_M = sharpGammaWidth * M ^ (1 / 3) * L ^ (1 / 3)`. -/
noncomputable def sharpSubWidth (L M : ℝ) : ℝ :=
  sharpGammaWidth * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)

/-- Sharp degree `m = ⌊sharpEps * L / m0⌋`. -/
noncomputable def sharpMDeg (L m0 : ℝ) : ℕ := Nat.floor (sharpEps * L / m0)

/-- Sharp Bernoulli truncation order `K = ⌈200 * (m + m ^ 2 * log L / (L / m0))⌉`. -/
noncomputable def sharpKOrder (L m0 : ℝ) : ℕ :=
  Nat.ceil (200 * ((sharpMDeg L m0 : ℝ) +
    (sharpMDeg L m0 : ℝ) ^ 2 * Real.log L / (L / m0)))

/-- Sharp subinterval regime hypotheses for `t`, the scale `M`, and the left endpoint `m0`. -/
structure InSharpSubintervalRegime (t : ℕ) (M m0 : ℝ) : Prop where
  ht : 16 ≤ t
  hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))
  hM : sharpCStar * Real.sqrt (Real.log (t : ℝ)) ≤ M
  hMm0 : M ≤ m0
  hm0M : m0 ≤ 2 * M
  hm0 : m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)

/-- Normalized numeric form of the sharp regime. -/
structure SharpRegimeNum (L L2 Λ M m0 Δ : ℝ) (m K : ℕ) : Prop where
  hL2 : (10 : ℝ) ^ 73 ≤ L2
  hLexp : L = Real.exp L2
  hΛ : Λ = L / m0
  hMpos : 0 < M
  hM : 92 ^ 2 * L ≤ M ^ 2
  hMm0 : M ≤ m0
  hm0M : m0 ≤ 2 * M
  hL2Λ : (10 : ℝ) ^ 22 * L2 ≤ Λ
  hm_le : (m : ℝ) ≤ sharpEps * Λ
  hm_lt : sharpEps * Λ < (m : ℝ) + 1
  hΔpos : 0 < Δ
  hΔ3 : Δ ^ 3 = sharpGammaWidth ^ 3 * M * L
  hK_ge : 200 * ((m : ℝ) + (m : ℝ) ^ 2 * L2 / Λ) ≤ (K : ℝ)
  hK_lt : (K : ℝ) < 200 * ((m : ℝ) + (m : ℝ) ^ 2 * L2 / Λ) + 1

/-! ## Section 1: Regime toolbox -/

private lemma srg_exp_ge {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) : (10 : ℝ) ^ 73 ≤ Real.exp x := by
  have hx0 : (0 : ℝ) ≤ x := le_trans (by positivity) hx
  have h1 := Real.pow_div_factorial_le_exp x hx0 10
  have h2 : ((10 : ℝ) ^ 8) ^ 10 ≤ x ^ 10 := pow_le_pow_left₀ (by positivity) hx 10
  have h3 : ((Nat.factorial 10 : ℕ) : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [h3, div_le_iff₀ (by norm_num)] at h1
  linarith

private lemma srg_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma srg_rpow_four_thirds {x : ℝ} (hx : (10 : ℝ) ^ 73 ≤ x) :
    (10 : ℝ) ^ 24 * x ≤ x ^ ((4 : ℝ) / 3) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : x ^ ((4 : ℝ) / 3) = x ^ ((1 : ℝ) / 3) * x := by
    rw [show ((4 : ℝ) / 3) = 1 / 3 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h2 : (10 : ℝ) ^ 24 ≤ x ^ ((1 : ℝ) / 3) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (Real.rpow_nonneg hx0.le _) ?_
    rw [srg_cube hx0.le]
    exact le_trans (by norm_num) hx
  rw [h1]
  exact mul_le_mul_of_nonneg_right h2 hx0.le

private lemma srg_core {L M m0 : ℝ} (hL1 : 1 < L)
    (hL3 : (10 : ℝ) ^ 8 ≤ Real.log (Real.log L)) (hM : sharpCStar * Real.sqrt L ≤ M)
    (hMm0 : M ≤ m0) (hm0M : m0 ≤ 2 * M)
    (hm0 : m0 ≤ 32 * L / (Real.log L) ^ ((4 : ℝ) / 3)) :
    SharpRegimeNum L (Real.log L) (L / m0) M m0 (sharpSubWidth L M)
      (sharpMDeg L m0) (sharpKOrder L m0) := by
  have hL : 0 < L := by linarith
  have hL2pos : 0 < Real.log L := Real.log_pos hL1
  have hL2 : (10 : ℝ) ^ 73 ≤ Real.log L := by
    have h1 := srg_exp_ge hL3
    rwa [Real.exp_log hL2pos] at h1
  have hcs : 0 < sharpCStar * Real.sqrt L :=
    mul_pos (by unfold sharpCStar; norm_num) (Real.sqrt_pos.mpr hL)
  have hMpos : 0 < M := lt_of_lt_of_le hcs hM
  have hm0pos : 0 < m0 := lt_of_lt_of_le hMpos hMm0
  have hm_nonneg : 0 ≤ sharpEps * L / m0 :=
    div_nonneg (mul_nonneg (by unfold sharpEps; norm_num) hL.le) hm0pos.le
  have hK_nonneg : 0 ≤ 200 * ((sharpMDeg L m0 : ℝ) +
      (sharpMDeg L m0 : ℝ) ^ 2 * Real.log L / (L / m0)) :=
    mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) hL2pos.le) (div_nonneg hL.le hm0pos.le)))
  refine ⟨hL2, (Real.exp_log hL).symm, rfl, hMpos, ?_, hMm0, hm0M, ?_, ?_, ?_, ?_, ?_,
    Nat.le_ceil _, Nat.ceil_lt_add_one hK_nonneg⟩
  · have h1 := pow_le_pow_left₀ hcs.le hM 2
    rw [mul_pow, Real.sq_sqrt hL.le] at h1
    unfold sharpCStar at h1
    exact h1
  · have h43 := mul_le_mul_of_nonneg_left (srg_rpow_four_thirds hL2) hm0pos.le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL2pos _)] at hm0
    rw [le_div_iff₀ hm0pos]
    linarith
  · have h1 : ((sharpMDeg L m0 : ℕ) : ℝ) ≤ sharpEps * L / m0 := Nat.floor_le hm_nonneg
    rwa [mul_div_assoc] at h1
  · have h1 : sharpEps * L / m0 < ((sharpMDeg L m0 : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    rwa [mul_div_assoc] at h1
  · exact mul_pos (mul_pos (by unfold sharpGammaWidth; norm_num) (Real.rpow_pos_of_pos hMpos _))
      (Real.rpow_pos_of_pos hL _)
  · unfold sharpSubWidth
    rw [mul_pow, mul_pow, srg_cube hMpos.le, srg_cube hL.le]

/-- Convert `InSharpSubintervalRegime` to its normalized numeric form. -/
theorem sharpRegimeNum_of_inSharpSubintervalRegime {t : ℕ} {M m0 : ℝ}
    (h : InSharpSubintervalRegime t M m0) :
    SharpRegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ))) (Real.log (t : ℝ) / m0) M m0
      (sharpSubWidth (Real.log (t : ℝ)) M) (sharpMDeg (Real.log (t : ℝ)) m0)
      (sharpKOrder (Real.log (t : ℝ)) m0) := by
  have ht : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h.ht
  have hL1 : 1 < Real.log (t : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_three]
  exact srg_core hL1 h.hL3 h.hM h.hMm0 h.hm0M h.hm0

namespace SharpRegimeNum

variable {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}

theorem L_pos (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : 0 < L := by
  rw [h.hLexp]
  exact Real.exp_pos L2

theorem log_L (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : Real.log L = L2 := by
  rw [h.hLexp, Real.log_exp]

theorem L2_sq_le_L (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : L2 ^ 2 ≤ L := by
  have h6 : (6 : ℝ) ≤ L2 := le_trans (by norm_num) h.hL2
  have h1 := Real.pow_div_factorial_le_exp L2 (by linarith) 3
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3, ← h.hLexp, div_le_iff₀ (by norm_num)] at h1
  linarith [mul_nonneg (sq_nonneg L2) (sub_nonneg.mpr h6)]

theorem L_ge (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 146 ≤ L := by
  have h1 := h.L2_sq_le_L
  have h2 : ((10 : ℝ) ^ 73) ^ 2 ≤ L2 ^ 2 := pow_le_pow_left₀ (by positivity) h.hL2 2
  linarith

theorem m0_pos (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : 0 < m0 :=
  lt_of_lt_of_le h.hMpos h.hMm0

theorem Λ_ge (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 95 ≤ Λ := by
  have h1 := h.hL2
  have h2 := h.hL2Λ
  linarith

theorem m0_le_L (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 95 * m0 ≤ L := by
  have h1 := h.Λ_ge
  rwa [h.hΛ, le_div_iff₀ h.m0_pos] at h1

theorem m_ge (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 93 ≤ (m : ℝ) := by
  have h1 := h.Λ_ge
  have h2 := h.hm_lt
  unfold sharpEps at h2
  linarith

theorem one_le_m (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : 1 ≤ m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) := le_trans (by norm_num) h.m_ge
  exact_mod_cast h1

theorem L2_le_m (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 20 * L2 ≤ (m : ℝ) := by
  have h1 := h.m_ge
  have h2 := h.hm_lt
  have h3 := h.hL2Λ
  unfold sharpEps at h2
  linarith

theorem Λ_le_m (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : Λ ≤ 8 * (m : ℝ) := by
  have h1 := h.m_ge
  have h2 := h.hm_lt
  unfold sharpEps at h2
  linarith

theorem L_le_m0_sq (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : 92 ^ 2 * L ≤ m0 ^ 2 :=
  le_trans h.hM (pow_le_pow_left₀ h.hMpos.le h.hMm0 2)

theorem m_le_m0 (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (m : ℝ) ≤ 2 / 10 ^ 5 * m0 := by
  have hm0 := h.m0_pos
  have h1 := mul_le_mul_of_nonneg_right h.hm_le hm0.le
  have h2 := h.L_le_m0_sq
  have h3 : Λ * m0 = L := by rw [h.hΛ, div_mul_cancel₀ _ hm0.ne']
  unfold sharpEps at h1
  refine le_of_mul_le_mul_right (a := m0) ?_ hm0
  linarith [sq_nonneg m0]

theorem Δ_le_M (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : Δ ≤ 6 / 10 ^ 5 * M := by
  have hM := h.hMpos
  have h1 := h.hΔ3
  have h2 := mul_le_mul_of_nonneg_left h.hM hM.le
  unfold sharpGammaWidth at h1
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [h1]
  have h3 : (1201 / 1000000 : ℝ) ^ 3 * M * L ≤
      ((1201 / 1000000 : ℝ) ^ 3 / 92 ^ 2) * (M * M ^ 2) := by
    calc (1201 / 1000000 : ℝ) ^ 3 * M * L
        = ((1201 / 1000000 : ℝ) ^ 3 / 92 ^ 2) * (M * (92 ^ 2 * L)) := by ring
      _ ≤ ((1201 / 1000000 : ℝ) ^ 3 / 92 ^ 2) * (M * M ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM.le 3
  linarith

theorem Δ_le_m0 (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : Δ ≤ 6 / 10 ^ 5 * m0 := by
  have h1 := h.Δ_le_M
  have h2 := h.hMm0
  linarith

theorem Δ_ge (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 20 ≤ Δ := by
  have hL := h.L_ge
  have hM1 : 1 ≤ M := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h.hMpos.le ?_
    have h1 := h.hM
    linarith
  have hML : 0 ≤ (M - 1) * L := mul_nonneg (sub_nonneg.mpr hM1) (le_trans (by positivity) hL)
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) h.hΔpos.le ?_
  rw [h.hΔ3]
  unfold sharpGammaWidth
  linarith

theorem K_ge (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : 200 * (m : ℝ) ≤ (K : ℝ) := by
  have h1 := h.hK_ge
  have hΛ : 0 ≤ Λ := le_trans (by positivity) h.Λ_ge
  have hL2 : 0 ≤ L2 := le_trans (by positivity) h.hL2
  have h2 : 0 ≤ (m : ℝ) ^ 2 * L2 / Λ := div_nonneg (mul_nonneg (sq_nonneg _) hL2) hΛ
  linarith

theorem K_le (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (K : ℝ) ≤ Λ ^ 2 := by
  have hΛ95 := h.Λ_ge
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ95
  have hL2 : 0 ≤ L2 := le_trans (by positivity) h.hL2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmle := h.hm_le
  unfold sharpEps at hmle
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

theorem KΛ_ge (h : SharpRegimeNum L L2 Λ M m0 Δ m K) :
    200 * ((m : ℝ) * Λ + (m : ℝ) ^ 2 * L2) ≤ (K : ℝ) * Λ := by
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) h.Λ_ge
  have h1 := mul_le_mul_of_nonneg_right h.hK_ge hΛ.le
  have h2 : (m : ℝ) ^ 2 * L2 / Λ * Λ = (m : ℝ) ^ 2 * L2 := div_mul_cancel₀ _ hΛ.ne'
  linarith

theorem log_le_L2 (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {y : ℝ} (hy0 : 0 < y) (hy : y ≤ L) :
    Real.log y ≤ L2 :=
  (Real.log_le_log hy0 hy).trans h.log_L.le

theorem m0_ge (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 73 ≤ m0 := by
  have hL := h.L_ge
  have hsq : ((10 : ℝ) ^ 73) ^ 2 ≤ m0 ^ 2 := by linarith [h.L_le_m0_sq]
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h.m0_pos.le hsq

end SharpRegimeNum

/-! ## Section 2: Sharp Step A numerics -/

private lemma sharp_sa_exp_bound : Real.exp 18 ≤ 65660000 := by
  have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have h2 : Real.exp 18 = Real.exp 1 ^ 18 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp 1 ^ 18 ≤ (2.7182818286 : ℝ) ^ 18 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h1 18
  have h4 : (2.7182818286 : ℝ) ^ 18 ≤ 65660000 := by norm_num
  linarith

private lemma sharp_sa_kappa :
    9 / 2 * Real.log sharpGammaWidth - 9 * Real.log 2 - 3 * Real.log sharpCDisk -
      3 / 2 * Real.log sharpEps + 9 / 4 + 1500000 / 60691 ≤ -(1 / 100) := by
  have hγ : sharpGammaWidth ≠ 0 := by unfold sharpGammaWidth; norm_num
  have hc : sharpCDisk ≠ 0 := by unfold sharpCDisk; norm_num
  have hε : sharpEps ≠ 0 := by unfold sharpEps; norm_num
  have hlog : Real.log (1732323601 / 113948928000000000) =
      3 * Real.log sharpGammaWidth - 6 * Real.log 2 - 2 * Real.log sharpCDisk -
        Real.log sharpEps := by
    have hq : (1732323601 / 113948928000000000 : ℝ) =
        sharpGammaWidth ^ 3 / (2 ^ 6 * sharpCDisk ^ 2 * sharpEps) := by
      unfold sharpGammaWidth sharpCDisk sharpEps
      norm_num
    rw [hq, Real.log_div (pow_ne_zero 3 hγ)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hε),
      Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hε,
      Real.log_mul (by norm_num) (pow_ne_zero 2 hc), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hle : Real.log (1732323601 / 113948928000000000) ≤ -18 := by
    rw [Real.log_le_iff_le_exp (by norm_num), Real.exp_neg]
    calc (1732323601 / 113948928000000000 : ℝ) ≤ (65660000 : ℝ)⁻¹ := by norm_num
      _ ≤ (Real.exp 18)⁻¹ := inv_anti₀ (Real.exp_pos _) sharp_sa_exp_bound
  linarith

private lemma sharp_sa_log_lower {u y t : ℝ} (hu : 0 < u) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
    (hy : u * (1 - t) ≤ y) : Real.log u - 2 * t ≤ Real.log y := by
  have h1 : (0 : ℝ) < 1 - t := by linarith
  have h2 : Real.log (u * (1 - t)) ≤ Real.log y := Real.log_le_log (mul_pos hu h1) hy
  rw [Real.log_mul hu.ne' h1.ne'] at h2
  have h3 : 1 - (1 - t)⁻¹ ≤ Real.log (1 - t) := Real.one_sub_inv_le_log_of_pos h1
  have h4 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ h1]
    nlinarith [mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  linarith

private lemma sharp_sa_log_upper {u y t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hy0 : 0 < y)
    (hy : y ≤ u * (1 + t)) : Real.log y ≤ Real.log u + t := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have h2 : Real.log y ≤ Real.log (u * (1 + t)) := Real.log_le_log hy0 hy
  rw [Real.log_mul hu.ne' h1.ne'] at h2
  have h3 : Real.log (1 + t) ≤ 1 + t - 1 := Real.log_le_sub_one_of_pos h1
  linarith

private lemma sharp_sa_basic {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    m0 ≤ x0 ∧ x0 ≤ 2 * m0 ∧ (10 : ℝ) ^ 9 ≤ m0 := by
  have hΔ20 := h.Δ_ge
  have hΔm0 := h.Δ_le_m0
  have hmm0 := h.m_le_m0
  have hm0 := h.m0_ge
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma sharp_sa_A_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    9 / 2 * Real.log (Δ / 4) - 4 * Real.log (sharpCDisk * x0 - (Δ / 2 + 1)) +
      Real.log (sharpCDisk * x0 + m) - 3 / 2 * Real.log m + 9 / 4 ≤
      -(1500000 / 60691) - 1 / 100 + 3001 / 10 ^ 6 := by
  obtain ⟨hx0m0, -, hm09⟩ := sharp_sa_basic h hx0_lo hx0_hi
  have hm0 := h.m0_pos
  have hL := h.L_pos
  have hΔ := h.hΔpos
  have hΔm0 := h.Δ_le_m0
  have hmm0 := h.m_le_m0
  have hm93 := h.m_ge
  have hΛ95 := h.Λ_ge
  have hΛ0 : 0 < Λ := by linarith
  have hc : sharpCDisk = 114 / 1000 := rfl
  have hε : sharpEps = 137 / 1000 := rfl
  have hγ : (0 : ℝ) < sharpGammaWidth := by unfold sharpGammaWidth; norm_num
  have hcm0 : (0 : ℝ) < sharpCDisk * m0 := by rw [hc]; positivity
  have hεΛ : (0 : ℝ) < sharpEps * Λ := by rw [hε]; positivity
  have ha : 3 * Real.log Δ = 3 * Real.log sharpGammaWidth + Real.log M + L2 := by
    have h1 : Real.log (Δ ^ 3) = Real.log (sharpGammaWidth ^ 3 * M * L) := by rw [h.hΔ3]
    rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hγ 3) h.hMpos).ne' hL.ne',
      Real.log_mul (pow_pos hγ 3).ne' h.hMpos.ne', Real.log_pow, h.log_L] at h1
    push_cast at h1
    linarith
  have ha' : Real.log (Δ / 4) = Real.log Δ - 2 * Real.log 2 := by
    rw [Real.log_div hΔ.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hM : Real.log M ≤ Real.log m0 := Real.log_le_log h.hMpos h.hMm0
  have hcm0log : Real.log (sharpCDisk * m0) = Real.log sharpCDisk + Real.log m0 :=
    Real.log_mul (by rw [hc]; norm_num) hm0.ne'
  have hb : Real.log (sharpCDisk * m0) - 2 * (3 / 10 ^ 4) ≤
      Real.log (sharpCDisk * x0 - (Δ / 2 + 1)) := by
    refine sharp_sa_log_lower hcm0 (by norm_num) (by norm_num) ?_
    rw [hc]
    linarith
  have hcc : Real.log (sharpCDisk * x0 + m) ≤ Real.log (sharpCDisk * m0) + 6 / 10 ^ 4 := by
    refine sharp_sa_log_upper hcm0 (by norm_num) ?_ ?_
    · rw [hc]; linarith
    · rw [hc]; linarith
  have hd : Real.log (sharpEps * Λ) - 2 * (1 / 10 ^ 7) ≤ Real.log m := by
    refine sharp_sa_log_lower hεΛ (by norm_num) (by norm_num) ?_
    have hlt := h.hm_lt
    rw [hε] at hlt ⊢
    linarith
  have hd' : Real.log (sharpEps * Λ) = Real.log sharpEps + L2 - Real.log m0 := by
    rw [Real.log_mul (by rw [hε]; norm_num) hΛ0.ne', h.hΛ, Real.log_div hL.ne' hm0.ne', h.log_L]
    ring
  have hκ := sharp_sa_kappa
  linarith

private lemma sharp_sa_B_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    3 * Real.log (10 * (1 + sharpCDisk) * x0 * Real.exp (L / ((1 - sharpCDisk) * x0))) +
      2 * Real.log (sharpCDisk * x0) - Real.log (sharpCDisk * x0 - (Δ / 2 + 1)) -
      Real.log (sharpCDisk * x0 + m) - 3 / 2 * Real.log (Δ / 4) + 3 / 2 * Real.log m +
      3 * Real.log (3 * m) + 2 * Real.log (2 * m) + 3 * Real.log 2 ≤
      1500000 / 60691 * ((m : ℝ) + 1) + 12 * L2 := by
  obtain ⟨hx0m0, hx02, hm09⟩ := sharp_sa_basic h hx0_lo hx0_hi
  have hm0 := h.m0_pos
  have hΔm0 := h.Δ_le_m0
  have hΔ20 := h.Δ_ge
  have hmm0 := h.m_le_m0
  have hm93 := h.m_ge
  have hm0L := h.m0_le_L
  have hL273 := h.hL2
  have hx0 : 0 < x0 := lt_of_lt_of_le hm0 hx0m0
  have hmpos : (0 : ℝ) < m := by linarith
  have hc : sharpCDisk = 114 / 1000 := rfl
  have h1 : Real.log (10 * (1 + sharpCDisk) * x0 *
        Real.exp (L / ((1 - sharpCDisk) * x0))) =
      Real.log (10 * (1 + sharpCDisk) * x0) + L / ((1 - sharpCDisk) * x0) := by
    rw [Real.log_mul (by rw [hc]; positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h2 : Real.log (10 * (1 + sharpCDisk) * x0) ≤ L2 :=
    h.log_le_L2 (by rw [hc]; positivity) (by rw [hc]; linarith)
  have h3 : L / ((1 - sharpCDisk) * x0) ≤ 500000 / 60691 * ((m : ℝ) + 1) := by
    have hLΛ : L = Λ * m0 := by rw [h.hΛ, div_mul_cancel₀ L hm0.ne']
    have hΛm : Λ ≤ 1000 / 137 * ((m : ℝ) + 1) := by
      have hlt := h.hm_lt
      rw [show sharpEps = 137 / 1000 from rfl] at hlt
      linarith
    have hmul : Λ * m0 ≤ 1000 / 137 * ((m : ℝ) + 1) * x0 :=
      mul_le_mul hΛm hx0m0 hm0.le (by positivity)
    rw [div_le_iff₀ (by rw [hc]; positivity), hLΛ, hc]
    linarith
  have h4 : Real.log (sharpCDisk * x0) ≤ L2 :=
    h.log_le_L2 (by rw [hc]; positivity) (by rw [hc]; linarith)
  have h5 : 0 ≤ Real.log (sharpCDisk * x0 - (Δ / 2 + 1)) :=
    Real.log_nonneg (by rw [hc]; linarith)
  have h6 : 0 ≤ Real.log (sharpCDisk * x0 + m) :=
    Real.log_nonneg (by rw [hc]; linarith)
  have h7 : 0 ≤ Real.log (Δ / 4) := Real.log_nonneg (by linarith)
  have h8 : Real.log m ≤ L2 := h.log_le_L2 hmpos (by linarith)
  have h9 : Real.log (3 * m) ≤ L2 := h.log_le_L2 (by positivity) (by linarith)
  have h10 : Real.log (2 * m) ≤ L2 := h.log_le_L2 (by positivity) (by linarith)
  have h11 := Real.log_two_lt_d9
  rw [h1]
  linarith

private lemma sharp_sa_exponent_le {m : ℕ} {Δ δ R Bf a b : ℝ}
    (hA : 9 / 2 * Real.log (Δ / 4) - 4 * Real.log (R - δ) + Real.log (R + m) -
      3 / 2 * Real.log m + 9 / 4 ≤ a)
    (hB : 3 * Real.log Bf + 2 * Real.log R - Real.log (R - δ) - Real.log (R + m) -
      3 / 2 * Real.log (Δ / 4) + 3 / 2 * Real.log m + 3 * Real.log (3 * m) +
      2 * Real.log (2 * m) + 3 * Real.log 2 ≤ b) :
    stepAExponent m Δ δ R Bf ≤ (m : ℝ) ^ 2 * a + (m : ℝ) * b := by
  unfold stepAExponent
  exact add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))

/-- Step A exponent inequality in the sharp regime. -/
theorem SharpRegimeNum.stepAExponent_lt {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    stepAExponent m Δ (Δ / 2 + 1) (sharpCDisk * x0)
      (10 * (1 + sharpCDisk) * x0 * Real.exp (L / ((1 - sharpCDisk) * x0))) < -Real.log 2 := by
  refine lt_of_le_of_lt
    (sharp_sa_exponent_le (sharp_sa_A_le h hx0_lo hx0_hi) (sharp_sa_B_le h hx0_lo hx0_hi)) ?_
  have hm93 := h.m_ge
  have h1 : (m : ℝ) * (10 ^ 20 * L2) ≤ (m : ℝ) * m :=
    mul_le_mul_of_nonneg_left h.L2_le_m (Nat.cast_nonneg m)
  have h2 : (m : ℝ) * 10 ^ 93 ≤ (m : ℝ) * m :=
    mul_le_mul_of_nonneg_left hm93 (Nat.cast_nonneg m)
  have h3 := Real.log_two_lt_d9
  linarith

/-- Smallness of the `n`, `K`, `C` product used in Step B for the sharp regime. -/
theorem SharpRegimeNum.nKC_small {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    16 * max ((1 + sharpCDisk) * x0) (2 * (K : ℝ)) *
      ((21 / ((1 - sharpCDisk) * x0)) * Real.exp (-L / ((1 + sharpCDisk) * x0))) ≤ 1 / 4 := by
  obtain ⟨hx0m0, -, hm09⟩ := sharp_sa_basic h hx0_lo hx0_hi
  have hm0 := h.m0_pos
  have hΛ95 := h.Λ_ge
  have hΔm0 := h.Δ_le_m0
  have hK := h.K_le
  have hx0 : 0 < x0 := lt_of_lt_of_le hm0 hx0m0
  have hx01 : 1 ≤ x0 := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
  have hc : sharpCDisk = 114 / 1000 := rfl
  have hLΛ : L = Λ * m0 := by rw [h.hΛ, div_mul_cancel₀ L hm0.ne']
  have hD0 : 0 < 21 / ((1 - sharpCDisk) * x0) := by rw [hc]; positivity
  have hD : 21 / ((1 - sharpCDisk) * x0) * x0 = 10500 / 443 := by
    rw [hc]
    field_simp
    norm_num
  have hE1 : Real.exp (-L / ((1 + sharpCDisk) * x0)) ≤ Real.exp (-(4 / 5 * Λ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hx : 4 / 5 * ((1 + 114 / 1000) * x0) ≤ m0 := by linarith
    have hx' := mul_le_mul_of_nonneg_left hx hΛ0.le
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by rw [hc]; positivity), hLΛ, hc]
    linarith
  have hE0 : 0 < Real.exp (-L / ((1 + sharpCDisk) * x0)) := Real.exp_pos _
  generalize Real.exp (-L / ((1 + sharpCDisk) * x0)) = E at hE1 hE0 ⊢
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
  have hmax : max ((1 + sharpCDisk) * x0) (2 * (K : ℝ)) ≤ 2 * Λ ^ 2 * x0 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 + 114 / 1000 : ℝ) ≤ 2 * Λ ^ 2) hx0.le
    have h2 := mul_le_mul_of_nonneg_left hx01 (sq_nonneg Λ)
    refine max_le ?_ ?_
    · rw [hc]
      linarith
    · linarith
  calc 16 * max ((1 + sharpCDisk) * x0) (2 * (K : ℝ)) *
        (21 / ((1 - sharpCDisk) * x0) * E)
      ≤ 16 * (2 * Λ ^ 2 * x0) * (21 / ((1 - sharpCDisk) * x0) * E) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num))
          (mul_pos hD0 hE0).le
    _ = 32 * (21 / ((1 - sharpCDisk) * x0) * x0) * (Λ ^ 2 * E) := by ring
    _ = 32 * (10500 / 443) * (Λ ^ 2 * E) := by rw [hD]
    _ ≤ 1 / 4 := by linarith

/-! ## Section 3: Perturbation, residual, floor, and solution numerics -/

private lemma snu_log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

private lemma snu_pow_le_exp {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.exp y) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * y) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx0 hx n

private lemma snu_factorial_le_exp {y : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ Real.exp y) :
    (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) * y) := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  exact h1.trans (snu_pow_le_exp (Nat.cast_nonneg n) hn n)

private lemma snu_one_le_m {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (1 : ℝ) ≤ (m : ℝ) := by
  exact_mod_cast h.one_le_m

private lemma snu_four_le_L2 {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (4 : ℝ) ≤ L2 :=
  le_trans (by norm_num) h.hL2

private lemma snu_one_le_Λ {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (1 : ℝ) ≤ Λ :=
  le_trans (by norm_num) h.Λ_ge

private lemma snu_three_m_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : 3 * (m : ℝ) ≤ L := by
  linarith [h.m_le_m0, h.m0_le_L, h.m0_pos]

private lemma snu_base_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : Δ / 2 + 1 + (m : ℝ) ≤ L := by
  linarith [h.m_le_m0, h.m0_le_L, h.m0_pos, h.Δ_le_m0, snu_one_le_m h]

private lemma snu_base_pos {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : 0 < Δ / 2 + 1 + (m : ℝ) := by
  linarith [h.hΔpos, snu_one_le_m h]

private lemma snu_m_le_exp {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) : (m : ℝ) ≤ Real.exp L2 := by
  have h1 := snu_three_m_le h
  have h2 := snu_one_le_m h
  rw [h.hLexp] at h1
  linarith

private lemma snu_one_le_expY {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (_h : SharpRegimeNum L L2 Λ M m0 Δ m K) : 1 ≤ Real.exp (Λ + L2) :=
  Real.one_le_exp (by linarith [snu_four_le_L2 _h, snu_one_le_Λ _h])

private lemma snu_eps_le_one {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) :
    Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤ 1 := by
  have hΛ : (0 : ℝ) ≤ Λ := zero_le_one.trans (snu_one_le_Λ h)
  have hK : (0 : ℝ) ≤ (K : ℝ) * Λ := mul_nonneg (Nat.cast_nonneg K) hΛ
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- Perturbation exponent in Step B is below `-log 2`. -/
theorem SharpRegimeNum.pert_exponent_lt {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) :
    (3 * (m : ℝ) + 1) * Real.log (3 * (m : ℝ)) +
      3 * (m : ℝ) ^ 2 * Real.log (Δ / 2 + 1 + (m : ℝ)) +
      3 * (m : ℝ) * Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) +
      Real.log (2 * Real.exp (-(9 / 10) * (K : ℝ) * Λ)) < -Real.log 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := snu_one_le_m h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hL2 : (4 : ℝ) ≤ L2 := snu_four_le_L2 h
  have hΛ : (1 : ℝ) ≤ Λ := snu_one_le_Λ h
  have hK := h.KΛ_ge
  have hl1 := snu_log_two_le_one
  have ha : Real.log (3 * (m : ℝ)) ≤ L2 := h.log_le_L2 (by linarith) (snu_three_m_le h)
  have hb : Real.log (Δ / 2 + 1 + (m : ℝ)) ≤ L2 := h.log_le_L2 (snu_base_pos h) (snu_base_le h)
  have hc : Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) ≤
      Real.log 2 + (Λ + L2) := by
    have hY := snu_one_le_expY h
    have hε := snu_eps_le_one h
    calc Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ))
        ≤ Real.log (2 * Real.exp (Λ + L2)) := by
          refine Real.log_le_log (by positivity) ?_
          rw [max_eq_right hY]
          linarith
      _ = Real.log 2 + (Λ + L2) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hd : Real.log (2 * Real.exp (-(9 / 10) * (K : ℝ) * Λ)) =
      Real.log 2 + -(9 / 10) * (K : ℝ) * Λ := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have ha' := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 3 * (m : ℝ) + 1 by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 3 * (m : ℝ) ^ 2 by positivity)
  have hc' := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 3 * (m : ℝ) by positivity)
  have p1 : 0 ≤ (m : ℝ) * L2 * ((m : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hm0 (by linarith)) (sub_nonneg.mpr hm1)
  have p2 : 0 ≤ L2 * ((m : ℝ) - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hm1)
  have p3 : 0 ≤ (m : ℝ) * (1 - Real.log 2) := mul_nonneg hm0 (sub_nonneg.mpr hl1)
  have p4 : 0 ≤ (m : ℝ) * (Λ - 1) := mul_nonneg hm0 (sub_nonneg.mpr hΛ)
  linarith

/-- The Step B residual is at most `exp (-50 m Λ - 50 m^2 L2)`. -/
theorem SharpRegimeNum.residual_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) :
    (m : ℝ) * (((3 * m).factorial : ℝ) * ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (3 * m) *
        (max 1 (Real.exp (Λ + L2))) ^ (3 * m)) * (Δ / 2 + 1 + (m : ℝ)) ^ m *
      (1 + 2 * Real.exp (Λ + L2) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) *
      Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤
    Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := snu_one_le_m h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hL2 : (4 : ℝ) ≤ L2 := snu_four_le_L2 h
  have hΛ : (1 : ℝ) ≤ Λ := snu_one_le_Λ h
  have hK := h.KΛ_ge
  have hY := snu_one_le_expY h
  have hB0 : 0 ≤ Δ / 2 + 1 + (m : ℝ) := (snu_base_pos h).le
  have hBL : Δ / 2 + 1 + (m : ℝ) ≤ Real.exp L2 := h.hLexp ▸ snu_base_le h
  have h3m : ((3 * m : ℕ) : ℝ) ≤ Real.exp L2 := by
    rw [← h.hLexp]
    push_cast
    exact snu_three_m_le h
  have h1 : (m : ℝ) ≤ Real.exp L2 := snu_m_le_exp h
  have h2 : ((3 * m).factorial : ℝ) ≤ Real.exp (((3 * m : ℕ) : ℝ) * L2) :=
    snu_factorial_le_exp h3m
  have h3 : ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (3 * m) ≤
      Real.exp (((m * (3 * m) : ℕ) : ℝ) * L2) := by
    rw [← pow_mul]
    exact snu_pow_le_exp hB0 hBL _
  have h4 : (max 1 (Real.exp (Λ + L2))) ^ (3 * m) ≤
      Real.exp (((3 * m : ℕ) : ℝ) * (Λ + L2)) := by
    rw [max_eq_right hY]
    exact snu_pow_le_exp (Real.exp_pos _).le le_rfl _
  have h5 : (Δ / 2 + 1 + (m : ℝ)) ^ m ≤ Real.exp ((m : ℝ) * L2) := snu_pow_le_exp hB0 hBL m
  have h6 : 1 + 2 * Real.exp (Λ + L2) + Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤
      Real.exp (L2 + (Λ + L2)) := by
    have hε := snu_eps_le_one h
    have h4' : (4 : ℝ) ≤ Real.exp L2 := by linarith [Real.add_one_le_exp L2]
    have h4Y := mul_le_mul_of_nonneg_right h4' (zero_le_one.trans hY)
    rw [Real.exp_add L2 (Λ + L2)]
    linarith
  have p1 : 0 ≤ (m : ℝ) * L2 * ((m : ℝ) - 1) :=
    mul_nonneg (mul_nonneg hm0 (by linarith)) (sub_nonneg.mpr hm1)
  have p2 : 0 ≤ L2 * ((m : ℝ) - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hm1)
  have p5 : 0 ≤ Λ * ((m : ℝ) - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hm1)
  calc (m : ℝ) * (((3 * m).factorial : ℝ) * ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (3 * m) *
          (max 1 (Real.exp (Λ + L2))) ^ (3 * m)) * (Δ / 2 + 1 + (m : ℝ)) ^ m *
        (1 + 2 * Real.exp (Λ + L2) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) *
        Real.exp (-(9 / 10) * (K : ℝ) * Λ)
      ≤ Real.exp L2 * (Real.exp (((3 * m : ℕ) : ℝ) * L2) *
          Real.exp (((m * (3 * m) : ℕ) : ℝ) * L2) *
          Real.exp (((3 * m : ℕ) : ℝ) * (Λ + L2))) * Real.exp ((m : ℝ) * L2) *
        Real.exp (L2 + (Λ + L2)) * Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by
        gcongr
    _ ≤ Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := by
        simp only [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        linarith

/-- The floor term `1 / ((m - 1)! * lam0 ^ (m - 1))` dominates `exp (-4 m L2)`. -/
theorem SharpRegimeNum.floor_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {lam0 : ℝ} (hlam1 : 1 ≤ lam0) (hlam : lam0 ≤ 2 * L) :
    Real.exp (-4 * (m : ℝ) * L2) ≤ 1 / (((m - 1).factorial : ℝ) * lam0 ^ (m - 1)) := by
  have hL2 : (4 : ℝ) ≤ L2 := snu_four_le_L2 h
  have hlam0 : 0 < lam0 := zero_lt_one.trans_le hlam1
  have hpred : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
  have h2 : (2 : ℝ) ≤ Real.exp L2 := by linarith [Real.add_one_le_exp L2]
  have hlamL : lam0 ≤ Real.exp (L2 + L2) := by
    rw [Real.exp_add]
    calc lam0 ≤ 2 * Real.exp L2 := h.hLexp ▸ hlam
      _ ≤ Real.exp L2 * Real.exp L2 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos L2).le
  have hf : ((m - 1).factorial : ℝ) ≤ Real.exp (((m - 1 : ℕ) : ℝ) * L2) :=
    snu_factorial_le_exp (hpred.trans (snu_m_le_exp h))
  have hp : lam0 ^ (m - 1) ≤ Real.exp (((m - 1 : ℕ) : ℝ) * (L2 + L2)) :=
    snu_pow_le_exp hlam0.le hlamL _
  have hDpos : 0 < ((m - 1).factorial : ℝ) * lam0 ^ (m - 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hlam0 _)
  have hD : ((m - 1).factorial : ℝ) * lam0 ^ (m - 1) ≤ Real.exp (4 * (m : ℝ) * L2) := by
    have hpL := mul_le_mul_of_nonneg_right hpred (show (0 : ℝ) ≤ L2 by linarith)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) * L2 := mul_nonneg (Nat.cast_nonneg m) (by linarith)
    calc ((m - 1).factorial : ℝ) * lam0 ^ (m - 1)
        ≤ Real.exp (((m - 1 : ℕ) : ℝ) * L2) * Real.exp (((m - 1 : ℕ) : ℝ) * (L2 + L2)) :=
          mul_le_mul hf hp (pow_nonneg hlam0.le _) (Real.exp_pos _).le
      _ ≤ Real.exp (4 * (m : ℝ) * L2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          linarith
  rw [show -4 * (m : ℝ) * L2 = -(4 * (m : ℝ) * L2) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ hDpos hD

private lemma sso_log_choose_bounds {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    (x : ℝ) * Real.log ((y : ℝ) / (x : ℝ)) ≤ Real.log (y.choose x : ℝ) ∧
      Real.log (y.choose x : ℝ) ≤ (x : ℝ) * Real.log ((y : ℝ) / (x : ℝ)) + (x : ℝ) := by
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
    rwa [Real.log_mul (pow_pos hr0 x).ne' (Real.exp_pos _).ne', Real.log_pow,
      Real.log_exp] at hD

/-- Bounds on a binomial solution `y.choose x = t` in the sharp subinterval. -/
theorem SharpRegimeNum.solution_bounds {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {t x y : ℕ} (hL : L = Real.log (t : ℝ))
    (hchoose : y.choose x = t) (_hxy : 2 * x ≤ y) (hx_lo : m0 ≤ (x : ℝ))
    (hx_hi : (x : ℝ) ≤ m0 + Δ) :
    16 * x ≤ y ∧ (y : ℝ) ≤ Real.exp (Λ + L2) ∧
      256 * (y : ℝ) * (8 * (x : ℝ) / (y : ℝ)) ^ (K + 1) ≤
        Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by
  have hm0 : 0 < m0 := h.m0_pos
  have hΛ95 : (10 : ℝ) ^ 95 ≤ Λ := h.Λ_ge
  have hΛpos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ95
  have hL2pos : 0 < L2 := lt_of_lt_of_le (by norm_num) h.hL2
  have hLeq : L = Λ * m0 := (div_eq_iff hm0.ne').mp h.hΛ.symm
  have hΔ : Δ ≤ 6 / 10 ^ 5 * m0 := h.Δ_le_m0
  have hm0L : (10 : ℝ) ^ 95 * m0 ≤ L := h.m0_le_L
  have hx0 : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hm0 hx_lo
  have hxn : 0 < x := Nat.cast_pos.mp hx0
  have hxy' : x ≤ y := by omega
  have hy0 : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hxn hxy')
  have hxL : (x : ℝ) ≤ L := by linarith
  obtain ⟨hlo, hhi⟩ := sso_log_choose_bounds hxn hxy'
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
    have h2 : (x : ℝ) * (99 / 100 * Λ + 9) ≤ (m0 + 6 / 10 ^ 5 * m0) * (99 / 100 * Λ + 9) :=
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

/-- The normalized amplitude `A0` at the midpoint `x0` is at least `1`. -/
theorem SharpRegimeNum.one_le_A0 {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    1 ≤ 1 / x0 * Real.exp ((L + Analytic.logFact x0) / x0) := by
  have hm0 : 0 < m0 := h.m0_pos
  have hΔ20 : (10 : ℝ) ^ 20 ≤ Δ := h.Δ_ge
  have hΔ : Δ ≤ 6 / 10 ^ 5 * m0 := h.Δ_le_m0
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

/-! ## Section 4: Local centre, slope, functions, nodes, and Step A+B relation -/

noncomputable def sharpStepCenter (L M m0 : ℝ) : ℤ := ⌊m0 + sharpSubWidth L M / 2⌋

noncomputable def sharpStepU0 (L M m0 : ℝ) : ℝ := 1 / (sharpStepCenter L M m0 : ℝ)

noncomputable def sharpStepLam0 (L M m0 : ℝ) : ℝ :=
  deriv (gReal L) (sharpStepU0 L M m0)

noncomputable def sharpStepG1 (L M m0 : ℝ) (w : ℝ) : ℝ :=
  (GhatC L (sharpKOrder L m0) (sharpStepU0 L M m0) (w : ℂ)).re

noncomputable def sharpStepG2 (L M m0 : ℝ) (w : ℝ) : ℝ :=
  ((GhatC L (sharpKOrder L m0) (sharpStepU0 L M m0) (w : ℂ)) ^ 2).re

noncomputable def sharpStepNodes (L M m0 : ℝ) {n : ℕ} (xs : Fin n → ℕ) (r' : Fin n) : ℝ :=
  sharpStepLam0 L M m0 * (1 / (xs (Fin.rev r') : ℝ) - sharpStepU0 L M m0)

theorem SharpRegimeNum.x0_facts {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) : m0 ≤ x0 ∧ x0 ≤ 2 * m0 ∧ 2 * x0 ≤ L := by
  have h1 := h.Δ_ge
  have h2 := h.Δ_le_m0
  have h3 := h.m0_le_L
  have h4 := h.m0_pos
  refine ⟨by linarith, by linarith, by nlinarith⟩

private lemma SharpRegimeNum.node_gap {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {lam0 : ℝ} (hlam : L < lam0) {a b : ℕ} (hab : a < b)
    (ha : m0 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ m0 + Δ) :
    L / (5 * M ^ 2) ≤ lam0 * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
  have hm0 := h.m0_pos
  have hMpos := h.hMpos
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le hm0 ha
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hb0 : (0 : ℝ) < b := by linarith
  have hΔ := h.Δ_le_M
  have hbM : (b : ℝ) ≤ 21 / 10 * M := by linarith [h.hm0M]
  have haM : (a : ℝ) ≤ 21 / 10 * M := by linarith
  have hprod : (a : ℝ) * b ≤ 5 * M ^ 2 := by nlinarith
  have hdiff : 1 / (a : ℝ) - 1 / (b : ℝ) = ((b : ℝ) - a) / (a * b) := by field_simp
  have h1 : 1 / (5 * M ^ 2) ≤ ((b : ℝ) - a) / (a * b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hdiff]
  calc L / (5 * M ^ 2) = L * (1 / (5 * M ^ 2)) := by ring
    _ ≤ lam0 * (((b : ℝ) - a) / (a * b)) :=
        mul_le_mul hlam.le h1 (by positivity) (by linarith [h.L_pos])

private lemma SharpRegimeNum.node_abs {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {lam0 x0 : ℝ} (hlam0 : 0 < lam0) (hlam : lam0 ≤ 2 * L)
    (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2) {a : ℕ}
    (ha : m0 ≤ (a : ℝ)) (hb : (a : ℝ) ≤ m0 + Δ) :
    |lam0 * (1 / (a : ℝ) - 1 / x0)| ≤ 1 / 1000 * Λ := by
  have hm0 := h.m0_pos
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

theorem sharpStepCenter_facts {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0) :
    m0 + sharpSubWidth (Real.log (t : ℝ)) M / 2 - 1 <
      (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) ∧
    (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) ≤
      m0 + sharpSubWidth (Real.log (t : ℝ)) M / 2 ∧
    Real.log (t : ℝ) < sharpStepLam0 (Real.log (t : ℝ)) M m0 ∧
    sharpStepLam0 (Real.log (t : ℝ)) M m0 < 2 * Real.log (t : ℝ) := by
  have h := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  have hlo : m0 + sharpSubWidth (Real.log (t : ℝ)) M / 2 - 1 <
      (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) := by
    have h1 := Int.lt_floor_add_one (m0 + sharpSubWidth (Real.log (t : ℝ)) M / 2)
    unfold sharpStepCenter
    linarith
  have hhi : (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) ≤
      m0 + sharpSubWidth (Real.log (t : ℝ)) M / 2 := Int.floor_le _
  obtain ⟨h1, -, h3⟩ := h.x0_facts hlo hhi
  have hx0 : (0 : ℝ) < (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) :=
    lt_of_lt_of_le h.m0_pos h1
  have hu0 : 0 < sharpStepU0 (Real.log (t : ℝ)) M m0 := by
    unfold sharpStepU0
    positivity
  have hu1 : sharpStepU0 (Real.log (t : ℝ)) M m0 ≤ 1 := by
    unfold sharpStepU0
    rw [div_le_one hx0]
    linarith [h.m0_ge]
  refine ⟨hlo, hhi, lt_deriv_gReal _ hu0 hu1, deriv_gReal_lt_two_mul hu0 hu1 ?_⟩
  have e : 2 / sharpStepU0 (Real.log (t : ℝ)) M m0 =
      2 * (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) := by
    unfold sharpStepU0
    field_simp
  rw [e]
  exact h3

theorem sharpStepU0_pos_le {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0) :
    0 < sharpStepU0 (Real.log (t : ℝ)) M m0 ∧
    sharpStepU0 (Real.log (t : ℝ)) M m0 ≤ 1 / 92 := by
  have h := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  obtain ⟨hlo, hhi, -, -⟩ := sharpStepCenter_facts hreg
  obtain ⟨h1, -, -⟩ := h.x0_facts hlo hhi
  have h2 := h.m0_ge
  have hx0 : (0 : ℝ) < (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) := by linarith
  unfold sharpStepU0
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hx0 (by norm_num)]
  linarith

theorem sharpStepG2_eq_sharpStepG1_sq {t : ℕ} {M m0 : ℝ}
    (hreg : InSharpSubintervalRegime t M m0) {w : ℝ}
    (hw : 0 < sharpStepU0 (Real.log (t : ℝ)) M m0 +
      w / sharpStepLam0 (Real.log (t : ℝ)) M m0) :
    sharpStepG2 (Real.log (t : ℝ)) M m0 w =
      sharpStepG1 (Real.log (t : ℝ)) M m0 w ^ 2 := by
  have him : (GhatC (Real.log (t : ℝ)) (sharpKOrder (Real.log (t : ℝ)) m0)
      (sharpStepU0 (Real.log (t : ℝ)) M m0) (w : ℂ)).im = 0 :=
    im_GhatC_ofReal _ _ (sharpStepU0_pos_le hreg).1 hw
  unfold sharpStepG2 sharpStepG1
  rw [sq, Complex.mul_re, him, mul_zero, sub_zero, sq]

theorem sharpStepNodes_gap {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0)
    {n : ℕ} (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharpSubWidth (Real.log (t : ℝ)) M))
    {i j : Fin n} (hij : i < j) :
    Real.log (t : ℝ) / (5 * M ^ 2) ≤
      sharpStepNodes (Real.log (t : ℝ)) M m0 xs j -
        sharpStepNodes (Real.log (t : ℝ)) M m0 xs i := by
  have h := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  obtain ⟨-, -, hlam, -⟩ := sharpStepCenter_facts hreg
  have hx : xs (Fin.rev j) < xs (Fin.rev i) := hxs (Fin.rev_lt_rev.mpr hij)
  have hg := h.node_gap hlam hx (hI _).1 (hI _).2
  unfold sharpStepNodes
  calc Real.log (t : ℝ) / (5 * M ^ 2)
      ≤ sharpStepLam0 (Real.log (t : ℝ)) M m0 *
          (1 / (xs (Fin.rev j) : ℝ) - 1 / (xs (Fin.rev i) : ℝ)) := hg
    _ = _ := by ring

theorem sharpStepNodes_strictMono {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0)
    {n : ℕ} (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) :
    StrictMono (sharpStepNodes (Real.log (t : ℝ)) M m0 xs) := by
  intro i j hij
  have h := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  have hgap := sharpStepNodes_gap hreg xs hxs hI hij
  have hpos : 0 < Real.log (t : ℝ) / (5 * M ^ 2) :=
    div_pos h.L_pos (by have := h.hMpos; positivity)
  linarith

theorem abs_sharpStepNodes_le {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0)
    {n : ℕ} (xs : Fin n → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharpSubWidth (Real.log (t : ℝ)) M))
    (r' : Fin n) :
    |sharpStepNodes (Real.log (t : ℝ)) M m0 xs r'| ≤ 1 / 1000 * (Real.log (t : ℝ) / m0) := by
  have h := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  obtain ⟨hlo, hhi, hlam, hlam2⟩ := sharpStepCenter_facts hreg
  have hlam0 : 0 < sharpStepLam0 (Real.log (t : ℝ)) M m0 := lt_trans h.L_pos hlam
  exact h.node_abs hlam0 hlam2.le hlo hhi (hI _).1 (hI _).2

private lemma sharp_ghatC_node (L : ℝ) (K : ℕ) {u0 x n : ℝ} (hu0 : 0 < u0) (hx : 0 < x)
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

private lemma sharp_quad_residual_le {m : ℕ} (m_star : ℤ) (c : Fin 3 → Fin m → ℤ)
    {x y n δ Cmax Y ε : ℝ} (hδm : 1 ≤ δ + (m : ℝ)) (hx : |x - (m_star : ℝ)| ≤ δ)
    (hCmax : 0 ≤ Cmax) (hc : ∀ j i, |(c j i : ℝ)| ≤ Cmax)
    (hrel : ∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) x) *
      y ^ (j : ℕ) = 0)
    (hy : |y| ≤ Y) (hn : |y - n| ≤ ε) :
    |∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) x) * n ^ (j : ℕ)| ≤
      (m : ℝ) * Cmax * (δ + (m : ℝ)) ^ m * (1 + 2 * Y + ε) * ε := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hx
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hn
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
  have hA : ∀ j : Fin 3,
      |∑ i : Fin m, (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) x| ≤ T := by
    intro j
    calc |∑ i : Fin m, (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) x|
        ≤ ∑ i : Fin m, |(c j i : ℝ) * shiftedBinomR m_star (i : ℕ) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, Cmax * (δ + (m : ℝ)) ^ m := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hc j i) (hbin i) (abs_nonneg _) hCmax
      _ = T := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hT]
          ring
  have h1 := hA 1
  have h2 := hA 2
  rw [Fin.sum_univ_three] at hrel ⊢
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one] at hrel ⊢
  generalize (∑ i : Fin m, (c 0 i : ℝ) * shiftedBinomR m_star (i : ℕ) x) = a0 at hrel ⊢
  generalize (∑ i : Fin m, (c 1 i : ℝ) * shiftedBinomR m_star (i : ℕ) x) = a1 at hrel h1 ⊢
  generalize (∑ i : Fin m, (c 2 i : ℝ) * shiftedBinomR m_star (i : ℕ) x) = a2 at hrel h2 ⊢
  have e : a0 + a1 * n + a2 * n ^ 2 = a1 * (n - y) + a2 * ((n - y) * (n + y)) := by
    have e0 : a0 = -(a1 * y + a2 * y ^ 2) := by linarith
    rw [e0]
    ring
  have hny : |n - y| ≤ ε := by
    rw [abs_sub_comm]
    exact hn
  have hnpy : |n + y| ≤ 2 * Y + ε := by
    have h3 : |n| ≤ Y + ε := by
      have h4 := abs_sub_abs_le_abs_sub n y
      linarith
    calc |n + y| ≤ |n| + |y| := abs_add_le _ _
      _ ≤ 2 * Y + ε := by linarith
  rw [e]
  calc |a1 * (n - y) + a2 * ((n - y) * (n + y))|
      ≤ |a1 * (n - y)| + |a2 * ((n - y) * (n + y))| := abs_add_le _ _
    _ ≤ T * ε + T * (ε * (2 * Y + ε)) := by
        rw [abs_mul, abs_mul, abs_mul]
        exact add_le_add (mul_le_mul h1 hny (abs_nonneg _) hT0)
          (mul_le_mul h2 (mul_le_mul hny hnpy (abs_nonneg _) hε0) (by positivity) hT0)
    _ = T * (1 + 2 * Y + ε) * ε := by ring

private lemma SharpRegimeNum.norm_nKC_le_on_disk {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : SharpRegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2)
    {z : ℂ} (hz : z ∈ Metric.closedBall (x0 : ℂ) (sharpCDisk * x0)) :
    ‖nKC L K z‖ ≤ 10 * (1 + sharpCDisk) * x0 * Real.exp (L / ((1 - sharpCDisk) * x0)) := by
  have hx0_ge : m0 ≤ x0 := (h.x0_facts hx0_lo hx0_hi).1
  have hm0_ge := h.m0_ge
  have hx0_pos : 0 < x0 := by linarith
  have hc0 : (0 : ℝ) ≤ sharpCDisk := by unfold sharpCDisk; norm_num
  have hc1 : sharpCDisk < 1 := by unfold sharpCDisk; norm_num
  have hx0' : 1 < (1 - sharpCDisk) * x0 := by unfold sharpCDisk; linarith
  have hK1 : 1 ≤ K := by
    have h1 := h.K_ge
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h.one_le_m
    have h3 : (1 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast h3
  have hL0 : 0 ≤ L := h.L_pos.le
  obtain ⟨-, -, hy0⟩ := norm_F0C_y0C_disk_bounds hL0 hc0 hc1 hx0' hz
  have hznorm : ‖z‖ ≤ (1 + sharpCDisk) * x0 := by
    have h1 : ‖z‖ ≤ ‖z - (x0 : ℂ)‖ + ‖(x0 : ℂ)‖ := by
      have h2 := norm_add_le (z - (x0 : ℂ)) (x0 : ℂ)
      rwa [sub_add_cancel] at h2
    have h2 : ‖z - (x0 : ℂ)‖ ≤ sharpCDisk * x0 := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hz
    have h3 : ‖(x0 : ℂ)‖ = x0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0_pos]
    linarith
  refine norm_nKC_le_of_disk hK1 hL0 hc0 hc1 hx0' hz ?_
  calc 16 * max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
      ≤ 16 * max ((1 + sharpCDisk) * x0) (2 * (K : ℝ)) *
          ((21 / ((1 - sharpCDisk) * x0)) * Real.exp (-L / ((1 + sharpCDisk) * x0))) := by
        gcongr
    _ ≤ 1 / 4 := h.nKC_small hx0_lo hx0_hi

private theorem sharpStepA_core {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0)
    {m : ℕ} (hm : m = sharpMDeg (Real.log (t : ℝ)) m0) (xs ys : Fin (3 * m + 3) → ℕ)
    (hxs : StrictMono xs) (hsol : ∀ r, (ys r, xs r) ∈ leftHalfSet t)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) :
    ∃ c : Fin 3 → Fin m → ℤ, (∃ i, c 1 i ≠ 0 ∨ c 2 i ≠ 0) ∧
      ∀ r, |∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) *
          shiftedBinomR (sharpStepCenter (Real.log (t : ℝ)) M m0) (i : ℕ) (xs r : ℝ)) *
          (nKC (Real.log (t : ℝ)) (sharpKOrder (Real.log (t : ℝ)) m0)
            (xs r : ℂ)).re ^ (j : ℕ)| ≤
        Real.exp (-50 * (m : ℝ) * (Real.log (t : ℝ) / m0) -
          50 * (m : ℝ) ^ 2 * Real.log (Real.log (t : ℝ))) := by
  have hnum : SharpRegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ)))
      (Real.log (t : ℝ) / m0) M m0 (sharpSubWidth (Real.log (t : ℝ)) M) m
      (sharpKOrder (Real.log (t : ℝ)) m0) := by
    rw [hm]
    exact sharpRegimeNum_of_inSharpSubintervalRegime hreg
  obtain ⟨hx0_lo, hx0_hi, -, -⟩ := sharpStepCenter_facts hreg
  have ht2 : 2 ≤ t := le_trans (by norm_num) hreg.ht
  set L : ℝ := Real.log (t : ℝ) with hL
  set L2 : ℝ := Real.log L with hL2
  set Λ : ℝ := L / m0 with hΛ
  set Δ : ℝ := sharpSubWidth L M with hΔ
  set K : ℕ := sharpKOrder L m0 with hK
  set m_star : ℤ := sharpStepCenter L M m0 with hms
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
  have hδR : Δ / 2 + 1 < sharpCDisk * x0 := by
    have h1 := hnum.Δ_le_m0
    unfold sharpCDisk
    linarith
  have hBfpos : 0 < 10 * (1 + sharpCDisk) * x0 * Real.exp (L / ((1 - sharpCDisk) * x0)) := by
    unfold sharpCDisk
    positivity
  have hcenter : ((m_star : ℤ) : ℂ) = ((x0 : ℝ) : ℂ) := by
    rw [hx0]
    push_cast
    rfl
  have hf : DifferentiableOn ℂ (nKC L K)
      (Metric.closedBall (m_star : ℂ) (sharpCDisk * x0)) := by
    refine differentiableOn_nKC L K fun z hz => ?_
    have h1 : ‖z - (x0 : ℂ)‖ ≤ sharpCDisk * x0 := by
      rw [← hcenter, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp hz
    have h2 : |(z - (x0 : ℂ)).re| ≤ ‖z - (x0 : ℂ)‖ := Complex.abs_re_le_norm _
    have h3 : (z - (x0 : ℂ)).re = z.re - x0 := by simp
    rw [h3] at h2
    have h4 := abs_le.mp (h2.trans h1)
    unfold sharpCDisk at h4
    linarith [h4.1]
  have hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) (sharpCDisk * x0),
      ‖nKC L K z‖ ≤ 10 * (1 + sharpCDisk) * x0 * Real.exp (L / ((1 - sharpCDisk) * x0)) := by
    intro z hz
    refine hnum.norm_nKC_le_on_disk hx0_lo hx0_hi ?_
    rw [← hcenter]
    exact Metric.sphere_subset_closedBall hz
  obtain ⟨c, hc, hrel, hcbd⟩ := exists_int_quad_relation_of_interval hm1 m_star (a := m0)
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
    (stepABound_lt_half hm1 hΔpos hδ0 hδR hBfpos (hnum.stepAExponent_lt hx0_lo hx0_hi))
    (stepAPert_lt_half hm1 hδ0 (Real.exp_pos _) hnum.pert_exponent_lt)
  have hne := exists_ne_zero_of_int_quad_relation (by omega : m ≤ 3 * m + 3) m_star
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
  have hy : |(ys r : ℝ)| ≤ Ymax := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (hsolb r).2.1
  have hCmax : (0 : ℝ) ≤ ((3 * m).factorial : ℝ) * ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (3 * m) *
      (max 1 Ymax) ^ (3 * m) := by positivity
  exact (sharp_quad_residual_le m_star c hδm hxδ hCmax hcbd hrel' hy (hacc r)).trans
    hnum.residual_le

/-- **Sharp Step A + Step B**: in the sharp subinterval regime, `3 * m + 3` solutions force
a nontrivial approximate linear relation in `realSystem2` or `realSystem1`. -/
theorem sharpStepAB_local_relation {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0)
    {m : ℕ} (hm : m = sharpMDeg (Real.log (t : ℝ)) m0) (xs ys : Fin (3 * m + 3) → ℕ)
    (hxs : StrictMono xs) (hsol : ∀ r, (ys r, xs r) ∈ leftHalfSet t)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) :
    (∃ d : Fin (m + 2 + (m + 1) + m) → ℝ,
      (∃ s0, Real.exp (-4 * (m : ℝ) * Real.log (Real.log (t : ℝ))) ≤ |d s0|) ∧
      ∀ r' : Fin (m + 2 + (m + 1) + m),
        |∑ s, realSystem2 (m + 2) (m + 1) m (sharpStepG1 (Real.log (t : ℝ)) M m0)
            (sharpStepG2 (Real.log (t : ℝ)) M m0) s
            (sharpStepNodes (Real.log (t : ℝ)) M m0 xs (Fin.cast (by omega) r')) * d s| ≤
          Real.exp (-50 * (m : ℝ) * (Real.log (t : ℝ) / m0) -
            50 * (m : ℝ) ^ 2 * Real.log (Real.log (t : ℝ)))) ∨
    (∃ d : Fin (m + 1 + m) → ℝ,
      (∃ s0, Real.exp (-4 * (m : ℝ) * Real.log (Real.log (t : ℝ))) ≤ |d s0|) ∧
      ∀ r' : Fin (m + 1 + m),
        |∑ s, realSystem1 (m + 1) m (sharpStepG1 (Real.log (t : ℝ)) M m0) s
            (sharpStepNodes (Real.log (t : ℝ)) M m0 xs (Fin.castLE (by omega) r')) * d s| ≤
          Real.exp (-50 * (m : ℝ) * (Real.log (t : ℝ) / m0) -
            50 * (m : ℝ) ^ 2 * Real.log (Real.log (t : ℝ)))) := by
  obtain ⟨c, ⟨i0, hi0⟩, hres⟩ := sharpStepA_core hreg hm xs ys hxs hsol hI
  have hnum : SharpRegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ)))
      (Real.log (t : ℝ) / m0) M m0 (sharpSubWidth (Real.log (t : ℝ)) M) m
      (sharpKOrder (Real.log (t : ℝ)) m0) := by
    rw [hm]
    exact sharpRegimeNum_of_inSharpSubintervalRegime hreg
  obtain ⟨hx0_lo, hx0_hi, hlam_gt, hlam_lt⟩ := sharpStepCenter_facts hreg
  set L : ℝ := Real.log (t : ℝ) with hL
  set L2 : ℝ := Real.log L with hL2
  set K : ℕ := sharpKOrder L m0 with hK
  set m_star : ℤ := sharpStepCenter L M m0 with hms
  set u0 : ℝ := sharpStepU0 L M m0 with hu0def
  set lam0 : ℝ := sharpStepLam0 L M m0 with hlamdef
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
  have hxr : ∀ r, m0 ≤ (xs r : ℝ) ∧ (xs r : ℝ) ≤ m0 + sharpSubWidth L M := fun r => hI r
  have hxpos : ∀ r, (0 : ℝ) < (xs r : ℝ) := fun r => by linarith [(hxr r).1]
  have hx1 : ∀ r, (1 : ℝ) ≤ (xs r : ℝ) := fun r => by linarith [(hxr r).1]
  have hGhat : ∀ r, GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ) =
      (((1 / (xs r : ℝ) * (nKC L K (xs r : ℂ)).re - (1 - 1 / (xs r : ℝ)) / 2) / A0 : ℝ) : ℂ) := by
    intro r
    have him : (nKC L K ((xs r : ℝ) : ℂ)).im = 0 := im_nKC_ofReal L K (hxpos r)
    have hn : nKC L K ((xs r : ℝ) : ℂ) = (((nKC L K (xs r : ℂ)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_natCast] at him ⊢
      exact Complex.ext rfl (by simp [him])
    exact sharp_ghatC_node L K hu0pos (hxpos r) hlam_ne hn
  have hG1 : ∀ r, A0 * sharpStepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
      1 / (xs r : ℝ) * (nKC L K (xs r : ℂ)).re - (1 - 1 / (xs r : ℝ)) / 2 := by
    intro r
    have h1 : sharpStepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
        (GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ)).re := rfl
    rw [h1, hGhat r, Complex.ofReal_re, mul_div_cancel₀ _ hA0pos.ne']
  have hG2 : ∀ r, sharpStepG2 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
      sharpStepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) ^ 2 := by
    intro r
    have h1 : sharpStepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
        (GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ)).re := rfl
    have h2 : sharpStepG2 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
        ((GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ)) ^ 2).re := rfl
    rw [h1, h2, hGhat r, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
  have hu : ∀ r, u0 + lam0 * (1 / (xs r : ℝ) - u0) / lam0 = 1 / (xs r : ℝ) := by
    intro r
    field_simp
    ring
  have hune : ∀ r, u0 + lam0 * (1 / (xs r : ℝ) - u0) / lam0 ≠ 0 := by
    intro r
    rw [hu r]
    exact (one_div_pos.mpr (hxpos r)).ne'
  have hn : ∀ r, (xs r : ℝ) * (A0 * sharpStepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0))) +
      ((xs r : ℝ) - 1) / 2 = (nKC L K (xs r : ℂ)).re := by
    intro r
    have hx := (hxpos r).ne'
    rw [hG1 r]
    field_simp
    ring
  have hpow : ∀ (r : Fin (3 * m + 3)) (k : ℕ), |(1 / (xs r : ℝ)) ^ k| ≤ 1 := by
    intro r k
    rw [abs_pow, abs_of_pos (one_div_pos.mpr (hxpos r))]
    exact pow_le_one₀ (by positivity) (by rw [div_le_one (hxpos r)]; exact hx1 r)
  have hfloor := hnum.floor_le hlam1 hlam_lt.le
  by_cases hc2 : ∃ i, c 2 i ≠ 0
  · left
    obtain ⟨d, ⟨s0, hs0⟩, hev⟩ := exists_coeffs_dn2 hm1 m_star c u0 lam0 A0 hlam1 hA0 hc2
    refine ⟨d, ⟨s0, hfloor.trans hs0⟩, fun r' => ?_⟩
    set r : Fin (3 * m + 3) := Fin.rev (Fin.cast (by omega) r') with hr
    have hnode : sharpStepNodes L M m0 xs (Fin.cast (by omega) r') =
        lam0 * (1 / (xs r : ℝ) - u0) := rfl
    rw [hnode, hev (sharpStepG1 L M m0) (sharpStepG2 L M m0) _ (hG2 r) (hune r), hu r,
      one_div_one_div, hn r, abs_mul]
    calc |(1 / (xs r : ℝ)) ^ (m + 1)| * |∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) *
          shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ)|
        ≤ 1 * Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * L2) :=
          mul_le_mul (hpow r _) (hres r) (abs_nonneg _) zero_le_one
      _ = Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * L2) := one_mul _
  · right
    push Not at hc2
    have hc1 : ∃ i, c 1 i ≠ 0 := ⟨i0, hi0.resolve_right (by simp [hc2 i0])⟩
    obtain ⟨d, ⟨s0, hs0⟩, hev⟩ := exists_coeffs_dn1 hm1 m_star c u0 lam0 A0 hlam1 hA0 hc2 hc1
    refine ⟨d, ⟨s0, hfloor.trans hs0⟩, fun r' => ?_⟩
    set r : Fin (3 * m + 3) := Fin.rev (Fin.castLE (by omega) r') with hr
    have hnode : sharpStepNodes L M m0 xs (Fin.castLE (by omega) r') =
        lam0 * (1 / (xs r : ℝ) - u0) := rfl
    rw [hnode, hev (sharpStepG1 L M m0) _ (hune r), hu r, one_div_one_div, hn r, abs_mul]
    calc |(1 / (xs r : ℝ)) ^ m| * |∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) *
          shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ)|
        ≤ 1 * Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * L2) :=
          mul_le_mul (hpow r _) (hres r) (abs_nonneg _) zero_le_one
      _ = Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * L2) := one_mul _

end SingmastersConjecture.Outer.SqrtLogBound
