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

This module executes Steps A and B of the unconditional `N(t) = O(√(log t))` argument on one
subinterval `[m0, m0 + Δ_M]` of a dyadic block `[M, 2 * M]`.

## Main definitions

* `epsParam`, `cDisk`, `gammaWidth`, `cStar`, `subWidth`, `mDeg`, `kOrder`: the canonical shared
  parameters; `InSubintervalRegime t M m0`: the regime hypotheses; `RegimeNum`: their
  normalized numeric form (`regimeNum_of_inSubintervalRegime`) with a toolbox of consequences.
* `stepCenter`, `stepU0`, `stepLam0`: the integer centre `m_star = ⌊m0 + Δ_M / 2⌋`, its
  reciprocal `u0` and the local slope `lam0 = (gReal L)' u0`.
* `stepG1`, `stepG2`: the local real functions `Re Ĝ` and `Re Ĝ ^ 2` of
  `Ĝ = GhatC L K u0`; `stepNodes`: the reversed local nodes `w = lam0 * (1 / x - u0)`.

## Main results

* `stepNodes_strictMono`, `stepNodes_gap`, `abs_stepNodes_le`: node geometry.
* `RegimeNum.stepAExponent_lt`, `RegimeNum.pert_exponent_lt`: the two smallness hypotheses of
  the Step A integer relation extraction hold in the regime.
* `exists_coeffs_dn2`, `exists_coeffs_dn1`: the Step B algebra (pole removal via reflected
  polynomials, affine re-expansion, coefficient floor from integrality).
* `stepAB_local_relation`: `3 * m + 3` solutions in the subinterval force an approximate linear
  relation in `realSystem2 (m + 2) (m + 1) m G1 G2` (or in `realSystem1 (m + 1) m G1`) at the
  nodes, with a coefficient of size `≥ exp (-4 * m * log L)` and residuals
  `≤ exp (-50 * m * (L / m0) - 50 * m ^ 2 * log L)`.
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 0: Canonical parameters and the subinterval regime -/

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

/-- The subinterval regime hypotheses for `t`, the dyadic scale `M` and the left endpoint
`m0`. -/
structure InSubintervalRegime (t : ℕ) (M m0 : ℝ) : Prop where
  ht : 16 ≤ t
  hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))
  hM : cStar * Real.sqrt (Real.log (t : ℝ)) ≤ M
  hMm0 : M ≤ m0
  hm0M : m0 ≤ 2 * M
  hm0 : m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)

/-- Normalized numeric form of the regime: `L = log t`, `L2 = log L`, `Λ = L / m0`,
`Δ = subWidth L M`, `m = mDeg L m0`, `K = kOrder L m0`. -/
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

/-! ## Section 1: Regime toolbox -/

/-- `exp x ≥ x ^ 10 / 10!`, so `exp x ≥ 10 ^ 73` once `x ≥ 10 ^ 8`. -/
private lemma rg_exp_ge {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) : (10 : ℝ) ^ 73 ≤ Real.exp x := by
  have hx0 : (0 : ℝ) ≤ x := le_trans (by positivity) hx
  have h1 := Real.pow_div_factorial_le_exp x hx0 10
  have h2 : ((10 : ℝ) ^ 8) ^ 10 ≤ x ^ 10 := pow_le_pow_left₀ (by positivity) hx 10
  have h3 : ((Nat.factorial 10 : ℕ) : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [h3, div_le_iff₀ (by norm_num)] at h1
  linarith

/-- Cubing a real cube root. -/
private lemma rg_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `x ^ (4 / 3) ≥ 10 ^ 24 * x` once `x ≥ 10 ^ 73`. -/
private lemma rg_rpow_four_thirds {x : ℝ} (hx : (10 : ℝ) ^ 73 ≤ x) :
    (10 : ℝ) ^ 24 * x ≤ x ^ ((4 : ℝ) / 3) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : x ^ ((4 : ℝ) / 3) = x ^ ((1 : ℝ) / 3) * x := by
    rw [show ((4 : ℝ) / 3) = 1 / 3 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h2 : (10 : ℝ) ^ 24 ≤ x ^ ((1 : ℝ) / 3) := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (Real.rpow_nonneg hx0.le _) ?_
    rw [rg_cube hx0.le]
    exact le_trans (by norm_num) hx
  rw [h1]
  exact mul_le_mul_of_nonneg_right h2 hx0.le

/-- The regime toolbox entry point with `L = log t` abstracted (only `1 < L` is used). -/
private lemma rg_core {L M m0 : ℝ} (hL1 : 1 < L)
    (hL3 : (10 : ℝ) ^ 8 ≤ Real.log (Real.log L)) (hM : cStar * Real.sqrt L ≤ M)
    (hMm0 : M ≤ m0) (hm0M : m0 ≤ 2 * M)
    (hm0 : m0 ≤ 32 * L / (Real.log L) ^ ((4 : ℝ) / 3)) :
    RegimeNum L (Real.log L) (L / m0) M m0 (subWidth L M) (mDeg L m0) (kOrder L m0) := by
  have hL : 0 < L := by linarith
  have hL2pos : 0 < Real.log L := Real.log_pos hL1
  have hL2 : (10 : ℝ) ^ 73 ≤ Real.log L := by
    have h1 := rg_exp_ge hL3
    rwa [Real.exp_log hL2pos] at h1
  have hcs : 0 < cStar * Real.sqrt L :=
    mul_pos (by unfold cStar; norm_num) (Real.sqrt_pos.mpr hL)
  have hMpos : 0 < M := lt_of_lt_of_le hcs hM
  have hm0pos : 0 < m0 := lt_of_lt_of_le hMpos hMm0
  have hm_nonneg : 0 ≤ epsParam * L / m0 :=
    div_nonneg (mul_nonneg (by unfold epsParam; norm_num) hL.le) hm0pos.le
  have hK_nonneg : 0 ≤ 200 * ((mDeg L m0 : ℝ) + (mDeg L m0 : ℝ) ^ 2 * Real.log L / (L / m0)) :=
    mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) hL2pos.le) (div_nonneg hL.le hm0pos.le)))
  refine ⟨hL2, (Real.exp_log hL).symm, rfl, hMpos, ?_, hMm0, hm0M, ?_, ?_, ?_, ?_, ?_,
    Nat.le_ceil _, Nat.ceil_lt_add_one hK_nonneg⟩
  · have h1 := pow_le_pow_left₀ hcs.le hM 2
    rw [mul_pow, Real.sq_sqrt hL.le] at h1
    unfold cStar at h1
    exact h1
  · have h43 := mul_le_mul_of_nonneg_left (rg_rpow_four_thirds hL2) hm0pos.le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL2pos _)] at hm0
    rw [le_div_iff₀ hm0pos]
    linarith
  · have h1 : ((mDeg L m0 : ℕ) : ℝ) ≤ epsParam * L / m0 := Nat.floor_le hm_nonneg
    rwa [mul_div_assoc] at h1
  · have h1 : epsParam * L / m0 < ((mDeg L m0 : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    rwa [mul_div_assoc] at h1
  · exact mul_pos (mul_pos (by unfold gammaWidth; norm_num) (Real.rpow_pos_of_pos hMpos _))
      (Real.rpow_pos_of_pos hL _)
  · unfold subWidth
    rw [mul_pow, mul_pow, rg_cube hMpos.le, rg_cube hL.le]

/-- The regime implies its normalized numeric form. -/
theorem regimeNum_of_inSubintervalRegime {t : ℕ} {M m0 : ℝ} (h : InSubintervalRegime t M m0) :
    RegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ))) (Real.log (t : ℝ) / m0) M m0
      (subWidth (Real.log (t : ℝ)) M) (mDeg (Real.log (t : ℝ)) m0)
      (kOrder (Real.log (t : ℝ)) m0) := by
  have ht : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h.ht
  have hL1 : 1 < Real.log (t : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_three]
  exact rg_core hL1 h.hL3 h.hM h.hMm0 h.hm0M h.hm0

namespace RegimeNum

variable {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}

theorem L_pos (h : RegimeNum L L2 Λ M m0 Δ m K) : 0 < L := by
  rw [h.hLexp]
  exact Real.exp_pos L2

theorem log_L (h : RegimeNum L L2 Λ M m0 Δ m K) : Real.log L = L2 := by
  rw [h.hLexp, Real.log_exp]

theorem L2_sq_le_L (h : RegimeNum L L2 Λ M m0 Δ m K) : L2 ^ 2 ≤ L := by
  have h6 : (6 : ℝ) ≤ L2 := le_trans (by norm_num) h.hL2
  have h1 := Real.pow_div_factorial_le_exp L2 (by linarith) 3
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3, ← h.hLexp, div_le_iff₀ (by norm_num)] at h1
  linarith [mul_nonneg (sq_nonneg L2) (sub_nonneg.mpr h6)]

theorem m0_pos (h : RegimeNum L L2 Λ M m0 Δ m K) : 0 < m0 := by
  exact lt_of_lt_of_le h.hMpos h.hMm0

theorem Λ_ge (h : RegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 95 ≤ Λ := by
  have h1 := h.hL2
  have h2 := h.hL2Λ
  linarith

theorem m0_le_L (h : RegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 95 * m0 ≤ L := by
  have h1 := h.Λ_ge
  rwa [h.hΛ, le_div_iff₀ h.m0_pos] at h1

theorem m_ge (h : RegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 93 ≤ (m : ℝ) := by
  have h1 := h.Λ_ge
  have h2 := h.hm_lt
  unfold epsParam at h2
  linarith

theorem one_le_m (h : RegimeNum L L2 Λ M m0 Δ m K) : 1 ≤ m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) := le_trans (by norm_num) h.m_ge
  exact_mod_cast h1

theorem L2_le_m (h : RegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 20 * L2 ≤ (m : ℝ) := by
  have h1 := h.m_ge
  have h2 := h.hm_lt
  have h3 := h.hL2Λ
  unfold epsParam at h2
  linarith

theorem Λ_le_m (h : RegimeNum L L2 Λ M m0 Δ m K) : Λ ≤ 15 * (m : ℝ) := by
  have h1 := h.m_ge
  have h2 := h.hm_lt
  unfold epsParam at h2
  linarith

theorem L_le_m0_sq (h : RegimeNum L L2 Λ M m0 Δ m K) : 3550 ^ 2 * L ≤ m0 ^ 2 := by
  exact le_trans h.hM (pow_le_pow_left₀ h.hMpos.le h.hMm0 2)

theorem m_le_m0 (h : RegimeNum L L2 Λ M m0 Δ m K) : (m : ℝ) ≤ 6 / 10 ^ 9 * m0 := by
  have hm0 := h.m0_pos
  have h1 := mul_le_mul_of_nonneg_right h.hm_le hm0.le
  have h2 := h.L_le_m0_sq
  have h3 : Λ * m0 = L := by rw [h.hΛ, div_mul_cancel₀ _ hm0.ne']
  unfold epsParam at h1
  refine le_of_mul_le_mul_right (a := m0) ?_ hm0
  linarith [sq_nonneg m0]

theorem Δ_le_M (h : RegimeNum L L2 Λ M m0 Δ m K) : Δ ≤ 3 / 10 ^ 8 * M := by
  have hM := h.hMpos
  have h1 := h.hΔ3
  have h2 := mul_le_mul_of_nonneg_left h.hM hM.le
  have hM3 : 0 < M ^ 3 := pow_pos hM 3
  unfold gammaWidth at h1
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by linarith) ?_
  rw [h1]
  linarith

theorem Δ_le_m0 (h : RegimeNum L L2 Λ M m0 Δ m K) : Δ ≤ 3 / 10 ^ 8 * m0 := by
  have h1 := h.Δ_le_M
  have h2 := h.hMm0
  linarith

theorem Δ_ge (h : RegimeNum L L2 Λ M m0 Δ m K) : (10 : ℝ) ^ 20 ≤ Δ := by
  have hL : (10 : ℝ) ^ 146 ≤ L := by
    have h1 := h.L2_sq_le_L
    have h2 : ((10 : ℝ) ^ 73) ^ 2 ≤ L2 ^ 2 := pow_le_pow_left₀ (by positivity) h.hL2 2
    linarith
  have hM1 : 1 ≤ M := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) h.hMpos.le ?_
    have h1 := h.hM
    linarith
  have hML : 0 ≤ (M - 1) * L := mul_nonneg (sub_nonneg.mpr hM1) (le_trans (by positivity) hL)
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) h.hΔpos.le ?_
  rw [h.hΔ3]
  unfold gammaWidth
  linarith

theorem K_ge (h : RegimeNum L L2 Λ M m0 Δ m K) : 200 * (m : ℝ) ≤ (K : ℝ) := by
  have h1 := h.hK_ge
  have hΛ : 0 ≤ Λ := le_trans (by positivity) h.Λ_ge
  have hL2 : 0 ≤ L2 := le_trans (by positivity) h.hL2
  have h2 : 0 ≤ (m : ℝ) ^ 2 * L2 / Λ := div_nonneg (mul_nonneg (sq_nonneg _) hL2) hΛ
  linarith

theorem K_le (h : RegimeNum L L2 Λ M m0 Δ m K) : (K : ℝ) ≤ Λ ^ 2 := by
  have hΛ95 := h.Λ_ge
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ95
  have hL2 : 0 ≤ L2 := le_trans (by positivity) h.hL2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmle := h.hm_le
  unfold epsParam at hmle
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

theorem KΛ_ge (h : RegimeNum L L2 Λ M m0 Δ m K) :
    200 * ((m : ℝ) * Λ + (m : ℝ) ^ 2 * L2) ≤ (K : ℝ) * Λ := by
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) h.Λ_ge
  have h1 := mul_le_mul_of_nonneg_right h.hK_ge hΛ.le
  have h2 : (m : ℝ) ^ 2 * L2 / Λ * Λ = (m : ℝ) ^ 2 * L2 := div_mul_cancel₀ _ hΛ.ne'
  linarith

theorem log_le_L2 (h : RegimeNum L L2 Λ M m0 Δ m K) {y : ℝ} (hy0 : 0 < y) (hy : y ≤ L) :
    Real.log y ≤ L2 := by
  exact (Real.log_le_log hy0 hy).trans h.log_L.le

end RegimeNum

/-! ## Section 2: Step A numerics (the tight exponent inequality) -/

/-- `exp (127 / 4) ≤ 6.4 * 10 ^ 13`, from `exp 1 < 2.7182818286`. -/
private lemma sa_exp_bound : Real.exp (127 / 4) ≤ 64000000000000 := by
  have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have h2 : Real.exp (127 / 4) ^ 4 = Real.exp 1 ^ 127 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h4 : Real.exp 1 ^ 127 ≤ (2.7182818286 : ℝ) ^ 127 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h1 127
  have h5 : (2.7182818286 : ℝ) ^ 127 ≤ (64000000000000 : ℝ) ^ 4 := by norm_num
  have h6 : Real.exp (127 / 4) ^ 4 ≤ (64000000000000 : ℝ) ^ 4 := by
    rw [h2]
    exact h4.trans h5
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h6

/-- The numeric core of Step A: `κ ≤ -1 / 200`, where `3 / ((1 - c) * ε) = 40515 / 893`. -/
private lemma sa_kappa :
    9 / 2 * Real.log gammaWidth - 9 * Real.log 2 - 3 * Real.log cDisk -
      3 / 2 * Real.log epsParam + 9 / 4 + 40515 / 893 ≤ -(1 / 200) := by
  have hγ : gammaWidth ≠ 0 := by unfold gammaWidth; norm_num
  have hc : cDisk ≠ 0 := by unfold cDisk; norm_num
  have hε : epsParam ≠ 0 := by unfold epsParam; norm_num
  have hlog : Real.log (75041883 / 4864000000000000000000) =
      3 * Real.log gammaWidth - 6 * Real.log 2 - 2 * Real.log cDisk - Real.log epsParam := by
    have hq : (75041883 / 4864000000000000000000 : ℝ) =
        gammaWidth ^ 3 / (2 ^ 6 * cDisk ^ 2 * epsParam) := by
      unfold gammaWidth cDisk epsParam
      norm_num
    rw [hq, Real.log_div (pow_ne_zero 3 hγ)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hε),
      Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hε,
      Real.log_mul (by norm_num) (pow_ne_zero 2 hc), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hle : Real.log (75041883 / 4864000000000000000000) ≤ -(127 / 4) := by
    rw [Real.log_le_iff_le_exp (by norm_num), Real.exp_neg]
    calc (75041883 / 4864000000000000000000 : ℝ) ≤ (64000000000000 : ℝ)⁻¹ := by norm_num
      _ ≤ (Real.exp (127 / 4))⁻¹ := inv_anti₀ (Real.exp_pos _) sa_exp_bound
  linarith

/-- `log u - 2 * t ≤ log y` whenever `u * (1 - t) ≤ y` and `0 ≤ t ≤ 1 / 2`. -/
private lemma sa_log_lower {u y t : ℝ} (hu : 0 < u) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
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
private lemma sa_log_upper {u y t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hy0 : 0 < y)
    (hy : y ≤ u * (1 + t)) : Real.log y ≤ Real.log u + t := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have h2 : Real.log y ≤ Real.log (u * (1 + t)) := Real.log_le_log hy0 hy
  rw [Real.log_mul hu.ne' h1.ne'] at h2
  have h3 : Real.log (1 + t) ≤ 1 + t - 1 := Real.log_le_sub_one_of_pos h1
  linarith

/-- Basic size facts about the centre `x0` of the Step A disk. -/
private lemma sa_basic {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K)
    {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2) :
    m0 ≤ x0 ∧ x0 ≤ 2 * m0 ∧ (10 : ℝ) ^ 9 ≤ m0 := by
  have hΔ20 := h.Δ_ge
  have hΔm0 := h.Δ_le_m0
  have hmm0 := h.m_le_m0
  have hm93 := h.m_ge
  have hm0 := h.m0_pos
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The `m ^ 2` coefficient of the Step A exponent is at most
`-(3 / ((1 - c) * ε)) - 1 / 200 + 3 / 10 ^ 6`. -/
private lemma sa_A_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K)
    {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2) :
    9 / 2 * Real.log (Δ / 4) - 4 * Real.log (cDisk * x0 - (Δ / 2 + 1)) +
      Real.log (cDisk * x0 + m) - 3 / 2 * Real.log m + 9 / 4 ≤
      -(40515 / 893) - 1 / 200 + 3 / 10 ^ 6 := by
  obtain ⟨hx0m0, -, hm09⟩ := sa_basic h hx0_lo hx0_hi
  have hm0 := h.m0_pos
  have hL := h.L_pos
  have hΔ := h.hΔpos
  have hΔm0 := h.Δ_le_m0
  have hmm0 := h.m_le_m0
  have hm93 := h.m_ge
  have hΛ95 := h.Λ_ge
  have hΛ0 : 0 < Λ := by linarith
  have hc : cDisk = 3 / 50 := rfl
  have hε : epsParam = 190 / 2701 := rfl
  have hγ : (0 : ℝ) < gammaWidth := by unfold gammaWidth; norm_num
  have hcm0 : (0 : ℝ) < cDisk * m0 := by rw [hc]; positivity
  have hεΛ : (0 : ℝ) < epsParam * Λ := by rw [hε]; positivity
  -- (a) `3 log Δ = 3 log γ + log M + L2`
  have ha : 3 * Real.log Δ = 3 * Real.log gammaWidth + Real.log M + L2 := by
    have h1 : Real.log (Δ ^ 3) = Real.log (gammaWidth ^ 3 * M * L) := by rw [h.hΔ3]
    rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hγ 3) h.hMpos).ne' hL.ne',
      Real.log_mul (pow_pos hγ 3).ne' h.hMpos.ne', Real.log_pow, h.log_L] at h1
    push_cast at h1
    linarith
  have ha' : Real.log (Δ / 4) = Real.log Δ - 2 * Real.log 2 := by
    rw [Real.log_div hΔ.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hM : Real.log M ≤ Real.log m0 := Real.log_le_log h.hMpos h.hMm0
  have hcm0log : Real.log (cDisk * m0) = Real.log cDisk + Real.log m0 :=
    Real.log_mul (by rw [hc]; norm_num) hm0.ne'
  -- (b) `log (R - δ) ≥ log c + log m0 - 6e-7`
  have hb : Real.log (cDisk * m0) - 2 * (3 / 10 ^ 7) ≤
      Real.log (cDisk * x0 - (Δ / 2 + 1)) := by
    refine sa_log_lower hcm0 (by norm_num) (by norm_num) ?_
    rw [hc]
    linarith
  -- (c) `log (R + m) ≤ log c + log m0 + 2e-7`
  have hcc : Real.log (cDisk * x0 + m) ≤ Real.log (cDisk * m0) + 2 / 10 ^ 7 := by
    refine sa_log_upper hcm0 (by norm_num) ?_ ?_
    · rw [hc]
      linarith
    · rw [hc]
      linarith
  -- (d) `log m ≥ log ε + L2 - log m0 - 2e-7`
  have hd : Real.log (epsParam * Λ) - 2 * (1 / 10 ^ 7) ≤ Real.log m := by
    refine sa_log_lower hεΛ (by norm_num) (by norm_num) ?_
    have hlt := h.hm_lt
    rw [hε] at hlt ⊢
    linarith
  have hd' : Real.log (epsParam * Λ) = Real.log epsParam + L2 - Real.log m0 := by
    rw [Real.log_mul (by rw [hε]; norm_num) hΛ0.ne', h.hΛ, Real.log_div hL.ne' hm0.ne',
      h.log_L]
    ring
  have hκ := sa_kappa
  linarith

/-- The `m` coefficient of the Step A exponent is at most
`3 / ((1 - c) * ε) * (m + 1) + 12 * L2`. -/
private lemma sa_B_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K)
    {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2) :
    3 * Real.log (10 * (1 + cDisk) * x0 * Real.exp (L / ((1 - cDisk) * x0))) +
      2 * Real.log (cDisk * x0) - Real.log (cDisk * x0 - (Δ / 2 + 1)) -
      Real.log (cDisk * x0 + m) - 3 / 2 * Real.log (Δ / 4) + 3 / 2 * Real.log m +
      3 * Real.log (3 * m) + 2 * Real.log (2 * m) + 3 * Real.log 2 ≤
      40515 / 893 * ((m : ℝ) + 1) + 12 * L2 := by
  obtain ⟨hx0m0, hx02, hm09⟩ := sa_basic h hx0_lo hx0_hi
  have hm0 := h.m0_pos
  have hΔm0 := h.Δ_le_m0
  have hΔ20 := h.Δ_ge
  have hmm0 := h.m_le_m0
  have hm93 := h.m_ge
  have hm0L := h.m0_le_L
  have hL273 := h.hL2
  have hx0 : 0 < x0 := lt_of_lt_of_le hm0 hx0m0
  have hmpos : (0 : ℝ) < m := by linarith
  have hc : cDisk = 3 / 50 := rfl
  have h1 : Real.log (10 * (1 + cDisk) * x0 * Real.exp (L / ((1 - cDisk) * x0))) =
      Real.log (10 * (1 + cDisk) * x0) + L / ((1 - cDisk) * x0) := by
    rw [Real.log_mul (by rw [hc]; positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h2 : Real.log (10 * (1 + cDisk) * x0) ≤ L2 :=
    h.log_le_L2 (by rw [hc]; positivity) (by rw [hc]; linarith)
  have h3 : L / ((1 - cDisk) * x0) ≤ 13505 / 893 * ((m : ℝ) + 1) := by
    have hLΛ : L = Λ * m0 := by rw [h.hΛ, div_mul_cancel₀ L hm0.ne']
    have hΛm : Λ ≤ 2701 / 190 * ((m : ℝ) + 1) := by
      have hlt := h.hm_lt
      rw [show epsParam = 190 / 2701 from rfl] at hlt
      linarith
    have hmul : Λ * m0 ≤ 2701 / 190 * ((m : ℝ) + 1) * x0 :=
      mul_le_mul hΛm hx0m0 hm0.le (by positivity)
    rw [div_le_iff₀ (by rw [hc]; positivity), hLΛ, hc]
    linarith
  have h4 : Real.log (cDisk * x0) ≤ L2 :=
    h.log_le_L2 (by rw [hc]; positivity) (by rw [hc]; linarith)
  have h5 : 0 ≤ Real.log (cDisk * x0 - (Δ / 2 + 1)) :=
    Real.log_nonneg (by rw [hc]; linarith)
  have h6 : 0 ≤ Real.log (cDisk * x0 + m) :=
    Real.log_nonneg (by rw [hc]; linarith)
  have h7 : 0 ≤ Real.log (Δ / 4) := Real.log_nonneg (by linarith)
  have h8 : Real.log m ≤ L2 := h.log_le_L2 hmpos (by linarith)
  have h9 : Real.log (3 * m) ≤ L2 := h.log_le_L2 (by positivity) (by linarith)
  have h10 : Real.log (2 * m) ≤ L2 := h.log_le_L2 (by positivity) (by linarith)
  have h11 := Real.log_two_lt_d9
  rw [h1]
  linarith

/-- Monotonicity of `stepAExponent` in its two bracketed coefficients. -/
private lemma sa_exponent_le {m : ℕ} {Δ δ R Bf a b : ℝ}
    (hA : 9 / 2 * Real.log (Δ / 4) - 4 * Real.log (R - δ) + Real.log (R + m) -
      3 / 2 * Real.log m + 9 / 4 ≤ a)
    (hB : 3 * Real.log Bf + 2 * Real.log R - Real.log (R - δ) - Real.log (R + m) -
      3 / 2 * Real.log (Δ / 4) + 3 / 2 * Real.log m + 3 * Real.log (3 * m) +
      2 * Real.log (2 * m) + 3 * Real.log 2 ≤ b) :
    stepAExponent m Δ δ R Bf ≤ (m : ℝ) ^ 2 * a + (m : ℝ) * b := by
  unfold stepAExponent
  exact add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))

/-- **Step A exponent inequality**: in the regime, with the Cauchy disk of radius `c * x0`
around the centre `x0` of the subinterval, the Step A exponent is below `-log 2`. -/
theorem RegimeNum.stepAExponent_lt {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    stepAExponent m Δ (Δ / 2 + 1) (cDisk * x0)
      (10 * (1 + cDisk) * x0 * Real.exp (L / ((1 - cDisk) * x0))) < -Real.log 2 := by
  refine lt_of_le_of_lt
    (sa_exponent_le (sa_A_le h hx0_lo hx0_hi) (sa_B_le h hx0_lo hx0_hi)) ?_
  have hm93 := h.m_ge
  have h1 : (m : ℝ) * (10 ^ 20 * L2) ≤ (m : ℝ) * m :=
    mul_le_mul_of_nonneg_left h.L2_le_m (Nat.cast_nonneg m)
  have h2 : (m : ℝ) * 10 ^ 93 ≤ (m : ℝ) * m :=
    mul_le_mul_of_nonneg_left hm93 (Nat.cast_nonneg m)
  have h3 := Real.log_two_lt_d9
  linarith

/-- **Smallness of the `n`, `K`, `C` product** used in Step B. -/
theorem RegimeNum.nKC_small {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    16 * max ((1 + cDisk) * x0) (2 * (K : ℝ)) *
      ((21 / ((1 - cDisk) * x0)) * Real.exp (-L / ((1 + cDisk) * x0))) ≤ 1 / 4 := by
  obtain ⟨hx0m0, -, hm09⟩ := sa_basic h hx0_lo hx0_hi
  have hm0 := h.m0_pos
  have hΛ95 := h.Λ_ge
  have hΔm0 := h.Δ_le_m0
  have hK := h.K_le
  have hx0 : 0 < x0 := lt_of_lt_of_le hm0 hx0m0
  have hx01 : 1 ≤ x0 := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
  have hc : cDisk = 3 / 50 := rfl
  have hLΛ : L = Λ * m0 := by rw [h.hΛ, div_mul_cancel₀ L hm0.ne']
  have hD0 : 0 < 21 / ((1 - cDisk) * x0) := by rw [hc]; positivity
  have hD : 21 / ((1 - cDisk) * x0) * x0 = 1050 / 47 := by
    rw [hc]
    field_simp
    norm_num
  -- the exponential factor is at most `exp (-(9 / 10) * Λ)`
  have hE1 : Real.exp (-L / ((1 + cDisk) * x0)) ≤ Real.exp (-(9 / 10 * Λ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hx : 9 / 10 * ((1 + 3 / 50) * x0) ≤ m0 := by linarith
    have hx' := mul_le_mul_of_nonneg_left hx hΛ0.le
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by rw [hc]; positivity), hLΛ, hc]
    linarith
  have hE0 : 0 < Real.exp (-L / ((1 + cDisk) * x0)) := Real.exp_pos _
  generalize Real.exp (-L / ((1 + cDisk) * x0)) = E at hE1 hE0 ⊢
  -- `exp (-y) * y ^ 3 ≤ 6` for `y = (9 / 10) * Λ`
  have hy : 0 ≤ 9 / 10 * Λ := by positivity
  have hy3 : (9 / 10 * Λ) ^ 3 / 6 ≤ Real.exp (9 / 10 * Λ) := by
    have h3 := Real.pow_div_factorial_le_exp _ hy 3
    simpa [Nat.factorial] using h3
  have hmul : Real.exp (-(9 / 10 * Λ)) * Real.exp (9 / 10 * Λ) = 1 := by
    rw [← Real.exp_add]
    simp
  have hE2 : E * Λ ^ 3 ≤ 9 := by
    have h1 : E * ((9 / 10 * Λ) ^ 3 / 6) ≤
        Real.exp (-(9 / 10 * Λ)) * Real.exp (9 / 10 * Λ) :=
      mul_le_mul hE1 hy3 (by positivity) (Real.exp_pos _).le
    rw [hmul] at h1
    linarith
  have hE3 : Λ ^ 2 * E * 10 ^ 95 ≤ 9 := by
    have h1 : Λ ^ 2 * E * 10 ^ 95 ≤ Λ ^ 2 * E * Λ :=
      mul_le_mul_of_nonneg_left hΛ95 (by positivity)
    linarith
  have hmax : max ((1 + cDisk) * x0) (2 * (K : ℝ)) ≤ 2 * Λ ^ 2 * x0 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 + 3 / 50 : ℝ) ≤ 2 * Λ ^ 2) hx0.le
    have h2 := mul_le_mul_of_nonneg_left hx01 (sq_nonneg Λ)
    refine max_le ?_ ?_
    · rw [hc]
      linarith
    · linarith
  calc 16 * max ((1 + cDisk) * x0) (2 * (K : ℝ)) * (21 / ((1 - cDisk) * x0) * E)
      ≤ 16 * (2 * Λ ^ 2 * x0) * (21 / ((1 - cDisk) * x0) * E) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num))
          (mul_pos hD0 hE0).le
    _ = 32 * (21 / ((1 - cDisk) * x0) * x0) * (Λ ^ 2 * E) := by ring
    _ = 32 * (1050 / 47) * (Λ ^ 2 * E) := by rw [hD]
    _ ≤ 1 / 4 := by linarith

/-! ## Section 3: Perturbation, residual and floor numerics -/

private lemma nu_log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

private lemma nu_pow_le_exp {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.exp y) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * y) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx0 hx n

private lemma nu_factorial_le_exp {y : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ Real.exp y) :
    (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) * y) := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  exact h1.trans (nu_pow_le_exp (Nat.cast_nonneg n) hn n)

private lemma nu_one_le_m {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K) :
    (1 : ℝ) ≤ (m : ℝ) := by
  exact_mod_cast h.one_le_m

private lemma nu_four_le_L2 {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K) :
    (4 : ℝ) ≤ L2 :=
  le_trans (by norm_num) h.hL2

private lemma nu_one_le_Λ {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K) :
    (1 : ℝ) ≤ Λ :=
  le_trans (by norm_num) h.Λ_ge

private lemma nu_three_m_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K) :
    3 * (m : ℝ) ≤ L := by
  linarith [h.m_le_m0, h.m0_le_L, h.m0_pos]

private lemma nu_base_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K) :
    Δ / 2 + 1 + (m : ℝ) ≤ L := by
  linarith [h.m_le_m0, h.m0_le_L, h.m0_pos, h.Δ_le_m0, nu_one_le_m h]

private lemma nu_base_pos {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K) :
    0 < Δ / 2 + 1 + (m : ℝ) := by
  linarith [h.hΔpos, nu_one_le_m h]

private lemma nu_m_le_exp {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K) :
    (m : ℝ) ≤ Real.exp L2 := by
  have h1 := nu_three_m_le h
  have h2 := nu_one_le_m h
  rw [h.hLexp] at h1
  linarith

private lemma nu_one_le_expY {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K) :
    1 ≤ Real.exp (Λ + L2) :=
  Real.one_le_exp (by linarith [nu_four_le_L2 h, nu_one_le_Λ h])

private lemma nu_eps_le_one {L L2 Λ M m0 Δ : ℝ} {m K : ℕ} (h : RegimeNum L L2 Λ M m0 Δ m K) :
    Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤ 1 := by
  have hΛ : (0 : ℝ) ≤ Λ := zero_le_one.trans (nu_one_le_Λ h)
  have hK : (0 : ℝ) ≤ (K : ℝ) * Λ := mul_nonneg (Nat.cast_nonneg K) hΛ
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- The perturbation exponent in Step B is below `-log 2`. -/
theorem RegimeNum.pert_exponent_lt {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) :
    (3 * (m : ℝ) + 1) * Real.log (3 * (m : ℝ)) +
      3 * (m : ℝ) ^ 2 * Real.log (Δ / 2 + 1 + (m : ℝ)) +
      3 * (m : ℝ) * Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) +
      Real.log (2 * Real.exp (-(9 / 10) * (K : ℝ) * Λ)) < -Real.log 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := nu_one_le_m h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hL2 : (4 : ℝ) ≤ L2 := nu_four_le_L2 h
  have hΛ : (1 : ℝ) ≤ Λ := nu_one_le_Λ h
  have hK := h.KΛ_ge
  have hl1 := nu_log_two_le_one
  have ha : Real.log (3 * (m : ℝ)) ≤ L2 := h.log_le_L2 (by linarith) (nu_three_m_le h)
  have hb : Real.log (Δ / 2 + 1 + (m : ℝ)) ≤ L2 := h.log_le_L2 (nu_base_pos h) (nu_base_le h)
  have hc : Real.log (max 1 (Real.exp (Λ + L2)) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) ≤
      Real.log 2 + (Λ + L2) := by
    have hY := nu_one_le_expY h
    have hε := nu_eps_le_one h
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

/-- The Step B residual is at most `exp (-50 m Λ - 50 m² L2)`. -/
theorem RegimeNum.residual_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) :
    (m : ℝ) * (((3 * m).factorial : ℝ) * ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (3 * m) *
        (max 1 (Real.exp (Λ + L2))) ^ (3 * m)) * (Δ / 2 + 1 + (m : ℝ)) ^ m *
      (1 + 2 * Real.exp (Λ + L2) + Real.exp (-(9 / 10) * (K : ℝ) * Λ)) *
      Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤
    Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := nu_one_le_m h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hL2 : (4 : ℝ) ≤ L2 := nu_four_le_L2 h
  have hΛ : (1 : ℝ) ≤ Λ := nu_one_le_Λ h
  have hK := h.KΛ_ge
  have hY := nu_one_le_expY h
  have hB0 : 0 ≤ Δ / 2 + 1 + (m : ℝ) := (nu_base_pos h).le
  have hBL : Δ / 2 + 1 + (m : ℝ) ≤ Real.exp L2 := h.hLexp ▸ nu_base_le h
  have h3m : ((3 * m : ℕ) : ℝ) ≤ Real.exp L2 := by
    rw [← h.hLexp]
    push_cast
    exact nu_three_m_le h
  have h1 : (m : ℝ) ≤ Real.exp L2 := nu_m_le_exp h
  have h2 : ((3 * m).factorial : ℝ) ≤ Real.exp (((3 * m : ℕ) : ℝ) * L2) :=
    nu_factorial_le_exp h3m
  have h3 : ((Δ / 2 + 1 + (m : ℝ)) ^ m) ^ (3 * m) ≤
      Real.exp (((m * (3 * m) : ℕ) : ℝ) * L2) := by
    rw [← pow_mul]
    exact nu_pow_le_exp hB0 hBL _
  have h4 : (max 1 (Real.exp (Λ + L2))) ^ (3 * m) ≤
      Real.exp (((3 * m : ℕ) : ℝ) * (Λ + L2)) := by
    rw [max_eq_right hY]
    exact nu_pow_le_exp (Real.exp_pos _).le le_rfl _
  have h5 : (Δ / 2 + 1 + (m : ℝ)) ^ m ≤ Real.exp ((m : ℝ) * L2) := nu_pow_le_exp hB0 hBL m
  have h6 : 1 + 2 * Real.exp (Λ + L2) + Real.exp (-(9 / 10) * (K : ℝ) * Λ) ≤
      Real.exp (L2 + (Λ + L2)) := by
    have hε := nu_eps_le_one h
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
theorem RegimeNum.floor_le {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) {lam0 : ℝ} (hlam1 : 1 ≤ lam0) (hlam : lam0 ≤ 2 * L) :
    Real.exp (-4 * (m : ℝ) * L2) ≤ 1 / (((m - 1).factorial : ℝ) * lam0 ^ (m - 1)) := by
  have hL2 : (4 : ℝ) ≤ L2 := nu_four_le_L2 h
  have hlam0 : 0 < lam0 := zero_lt_one.trans_le hlam1
  have hpred : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
  have h2 : (2 : ℝ) ≤ Real.exp L2 := by linarith [Real.add_one_le_exp L2]
  have hlamL : lam0 ≤ Real.exp (L2 + L2) := by
    rw [Real.exp_add]
    calc lam0 ≤ 2 * Real.exp L2 := h.hLexp ▸ hlam
      _ ≤ Real.exp L2 * Real.exp L2 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos L2).le
  have hf : ((m - 1).factorial : ℝ) ≤ Real.exp (((m - 1 : ℕ) : ℝ) * L2) :=
    nu_factorial_le_exp (hpred.trans (nu_m_le_exp h))
  have hp : lam0 ^ (m - 1) ≤ Real.exp (((m - 1 : ℕ) : ℝ) * (L2 + L2)) :=
    nu_pow_le_exp hlam0.le hlamL _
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

/-! ## Section 4: Binomial solutions in the regime -/

/-- Logarithmic sandwich `x * log (y / x) ≤ log (y.choose x) ≤ x * log (y / x) + x`. -/
private lemma so_log_choose_bounds {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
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

/-- Bounds on a binomial solution `y.choose x = t` with `x` in the subinterval
`[m0, m0 + Δ]`: `y` is at least `16 * x`, at most `exp (Λ + L2)`, and the geometric
tail `256 * y * (8 * x / y) ^ (K + 1)` is at most `exp (-(9 / 10) * K * Λ)`. -/
theorem RegimeNum.solution_bounds {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) {t x y : ℕ} (hL : L = Real.log (t : ℝ))
    (hchoose : y.choose x = t) (hxy : 2 * x ≤ y) (hx_lo : m0 ≤ (x : ℝ))
    (hx_hi : (x : ℝ) ≤ m0 + Δ) :
    16 * x ≤ y ∧ (y : ℝ) ≤ Real.exp (Λ + L2) ∧
      256 * (y : ℝ) * (8 * (x : ℝ) / (y : ℝ)) ^ (K + 1) ≤
        Real.exp (-(9 / 10) * (K : ℝ) * Λ) := by
  have hm0 : 0 < m0 := h.m0_pos
  have hΛ95 : (10 : ℝ) ^ 95 ≤ Λ := h.Λ_ge
  have hΛpos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ95
  have hL2pos : 0 < L2 := lt_of_lt_of_le (by norm_num) h.hL2
  have hLeq : L = Λ * m0 := (div_eq_iff hm0.ne').mp h.hΛ.symm
  have hΔ : Δ ≤ 3 / 10 ^ 8 * m0 := h.Δ_le_m0
  have hm0L : (10 : ℝ) ^ 95 * m0 ≤ L := h.m0_le_L
  have hx0 : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hm0 hx_lo
  have hxn : 0 < x := Nat.cast_pos.mp hx0
  have hxy' : x ≤ y := by omega
  have hy0 : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hxn hxy')
  have hxL : (x : ℝ) ≤ L := by linarith
  obtain ⟨hlo, hhi⟩ := so_log_choose_bounds hxn hxy'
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
    have h2 : (x : ℝ) * (99 / 100 * Λ + 9) ≤ (m0 + 3 / 10 ^ 8 * m0) * (99 / 100 * Λ + 9) :=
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

/-- The normalized amplitude `A0 = exp ((L + logFact x0) / x0) / x0` at the midpoint
`x0` of the subinterval is at least `1`. -/
theorem RegimeNum.one_le_A0 {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) :
    1 ≤ 1 / x0 * Real.exp ((L + Analytic.logFact x0) / x0) := by
  have hm0 : 0 < m0 := h.m0_pos
  have hΔ20 : (10 : ℝ) ^ 20 ≤ Δ := h.Δ_ge
  have hΔ : Δ ≤ 3 / 10 ^ 8 * m0 := h.Δ_le_m0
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

/-! ## Section 5: Step B algebra: pole removal, basis expansion and the coefficient floor
(owner: `ab-algebra`) -/

section StepBAlgebra

open Polynomial

/-- Pole removal: for `natDegree p ≤ N` and `u ≠ 0`, the reflected polynomial evaluates to
`u ^ N * p (1 / u)`. -/
private lemma alg_eval_reflect {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N) {u : ℝ} (hu : u ≠ 0) :
    (reflect N p).eval u = u ^ N * p.eval (1 / u) := by
  have : Invertible u := invertibleOfNonzero hu
  have hr : (reflect N p).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hp)
  have h := eval₂_reflect_mul_pow (RingHom.id ℝ) u N (reflect N p) hr
  rw [reflect_reflect, invOf_eq_inv] at h
  rw [one_div, mul_comm]
  exact h.symm

/-- Basis expansion of a polynomial of degree `< n` in the monomials `w ^ i`, `i < n`. -/
private lemma alg_sum_pow_mul_coeff {n : ℕ} {D : ℝ[X]} (hD : D.natDegree < n) (w : ℝ) :
    ∑ i : Fin n, w ^ (i : ℕ) * D.coeff (i : ℕ) = D.eval w := by
  rw [eval_eq_sum_range' hD, ← Fin.sum_univ_eq_sum_range (fun i => D.coeff i * w ^ i) n]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Basis expansion of a polynomial of degree `< n` in the functions `w ^ i * y`, `i < n`. -/
private lemma alg_sum_pow_mul_mul_coeff {n : ℕ} {D : ℝ[X]} (hD : D.natDegree < n) (w y : ℝ) :
    ∑ i : Fin n, w ^ (i : ℕ) * y * D.coeff (i : ℕ) = D.eval w * y := by
  rw [← alg_sum_pow_mul_coeff hD, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A linear combination of `realSystem2` with the coefficients of three polynomials. -/
private lemma alg_sum_realSystem2 {a b c : ℕ} {D0 D1 D2 : ℝ[X]} (h0 : D0.natDegree < a)
    (h1 : D1.natDegree < b) (h2 : D2.natDegree < c) (G1 G2 : ℝ → ℝ) (w : ℝ) :
    ∑ s, realSystem2 a b c G1 G2 s w *
        (Fin.addCases (Fin.addCases (fun i : Fin a => D0.coeff (i : ℕ))
          (fun j : Fin b => D1.coeff (j : ℕ))) (fun k : Fin c => D2.coeff (k : ℕ)) :
          Fin (a + b + c) → ℝ) s =
      D0.eval w + D1.eval w * G1 w + D2.eval w * G2 w := by
  rw [realSystem2_eq_addCases, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [alg_sum_pow_mul_coeff h0, alg_sum_pow_mul_mul_coeff h1, alg_sum_pow_mul_mul_coeff h2]

/-- A linear combination of `realSystem1` with the coefficients of two polynomials. -/
private lemma alg_sum_realSystem1 {a b : ℕ} {D0 D1 : ℝ[X]} (h0 : D0.natDegree < a)
    (h1 : D1.natDegree < b) (G1 : ℝ → ℝ) (w : ℝ) :
    ∑ s, realSystem1 a b G1 s w *
        (Fin.addCases (fun i : Fin a => D0.coeff (i : ℕ))
          (fun j : Fin b => D1.coeff (j : ℕ)) : Fin (a + b) → ℝ) s =
      D0.eval w + D1.eval w * G1 w := by
  rw [realSystem1_eq_addCases, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [alg_sum_pow_mul_coeff h0, alg_sum_pow_mul_mul_coeff h1]

/-- Degree bound for a reflected polynomial composed with an affine map. -/
private lemma alg_natDegree_reflect_comp_le {N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (u0 a : ℝ) : ((reflect N p).comp (C u0 + C a * X)).natDegree ≤ N := by
  have h1 : (reflect N p).natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hp)
  have h2 : (C u0 + C a * X : ℝ[X]).natDegree ≤ 1 := by
    rw [add_comm]
    exact natDegree_linear_le
  calc ((reflect N p).comp (C u0 + C a * X)).natDegree
      ≤ (reflect N p).natDegree * (C u0 + C a * X : ℝ[X]).natDegree := natDegree_comp_le
    _ ≤ N * 1 := Nat.mul_le_mul h1 h2
    _ = N := mul_one N

/-- Coefficient floor: if `P ≠ 0` has all coefficients in `ℤ / F`, then the reflected polynomial
composed with `u0 + X / lam0` (`lam0 ≥ 1`) has a coefficient of size at least
`1 / (F * lam0 ^ N)`. -/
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
    rw [add_comm]
    exact natDegree_linear hinv
  have hℓlead : (C u0 + C lam0⁻¹ * X : ℝ[X]).leadingCoeff = lam0⁻¹ := by
    rw [add_comm]
    exact leadingCoeff_linear hinv
  refine ⟨(reflect N P).natDegree, hEdeg, ?_⟩
  have hcoeff : ((reflect N P).comp (C u0 + C lam0⁻¹ * X)).coeff (reflect N P).natDegree =
      (reflect N P).leadingCoeff * lam0⁻¹ ^ (reflect N P).natDegree := by
    have h1 : ((reflect N P).comp (C u0 + C lam0⁻¹ * X)).natDegree =
        (reflect N P).natDegree := by
      rw [natDegree_comp, hℓdeg, mul_one]
    have h2 := leadingCoeff_comp (p := reflect N P) (q := C u0 + C lam0⁻¹ * X)
      (by rw [hℓdeg]; exact one_ne_zero)
    rw [hℓlead] at h2
    rw [← h2, leadingCoeff, h1]
  rw [hcoeff, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hlam0) _)]
  obtain ⟨z, hz⟩ := hint (revAt N (reflect N P).natDegree)
  have hlc : (reflect N P).leadingCoeff = (z : ℝ) / F := by
    rw [← hz, ← coeff_reflect, coeff_natDegree]
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply leadingCoeff_ne_zero.mpr hE0
    rw [hlc, Int.cast_zero, zero_div]
  have habs : 1 / F ≤ |(reflect N P).leadingCoeff| := by
    rw [hlc, abs_div, abs_of_pos hF]
    refine div_le_div_of_nonneg_right ?_ hF.le
    have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
    exact_mod_cast h1
  have hpow : lam0⁻¹ ^ N ≤ lam0⁻¹ ^ (reflect N P).natDegree :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hlam0.le) (inv_le_one_of_one_le₀ hlam) hEdeg
  calc 1 / (F * lam0 ^ N) = 1 / F * lam0⁻¹ ^ N := by
        rw [inv_pow, one_div, one_div, mul_inv]
    _ ≤ |(reflect N P).leadingCoeff| * lam0⁻¹ ^ (reflect N P).natDegree :=
        mul_le_mul habs hpow (pow_nonneg (inv_nonneg.mpr hlam0.le) _) (abs_nonneg _)

/-- The polynomial `∑ i, c i * binom(X - m_star, i)`: degree bound, evaluation, integrality of
the coefficients up to the denominator `(m - 1)!`, and non-vanishing. -/
private lemma alg_exists_poly {m : ℕ} (m_star : ℤ) (c : Fin m → ℤ) :
    ∃ A : ℝ[X], A.natDegree ≤ m - 1 ∧
      (∀ x, A.eval x = ∑ i : Fin m, (c i : ℝ) * shiftedBinomR m_star (i : ℕ) x) ∧
      (∀ n, ∃ z : ℤ, A.coeff n = (z : ℝ) / ((m - 1).factorial : ℝ)) ∧
      ((∃ i, c i ≠ 0) → A ≠ 0) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ[X], A = ∑ i : Fin m, C (c i : ℝ) *
      (C (((i : ℕ).factorial : ℝ)⁻¹) *
        ∏ j ∈ Finset.range (i : ℕ), (X - C ((m_star : ℝ) + (j : ℝ)))) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ[X], Q = ∑ i : Fin m,
      C (c i * (((m - 1).factorial / (i : ℕ).factorial : ℕ) : ℤ)) *
        ∏ j ∈ Finset.range (i : ℕ), (X - C (m_star + (j : ℤ))) := ⟨_, rfl⟩
  have heval : ∀ x : ℝ,
      A.eval x = ∑ i : Fin m, (c i : ℝ) * shiftedBinomR m_star (i : ℕ) x := by
    intro x
    rw [hA, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [shiftedBinomR, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [div_eq_inv_mul]
    congr 2
    exact Finset.prod_congr rfl fun j _ => by ring
  refine ⟨A, ?_, heval, ?_, ?_⟩
  · rw [hA]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
    have := i.isLt
    omega
  · have hF : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmap : C (((m - 1).factorial : ℕ) : ℝ) * A = Q.map (Int.castRingHom ℝ) := by
      rw [hA, hQ, Finset.mul_sum, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) ≤ m - 1 := by
        have := i.isLt
        omega
      have hfac : ((i : ℕ).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
        Int.cast_mul, Int.cast_natCast, Int.cast_add,
        Nat.cast_div (Nat.factorial_dvd_factorial hi) hfac]
      rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
      congr 2
      field_simp
    intro n
    refine ⟨Q.coeff n, ?_⟩
    have h := congrArg (fun p : ℝ[X] => p.coeff n) hmap
    simp only [coeff_C_mul, coeff_map, eq_intCast] at h
    rw [← h, mul_div_cancel_left₀ _ hF]
  · rintro ⟨i₀, hi₀⟩ hA0
    have h0 : (fun i : Fin m => ((c i : ℝ) : ℂ)) = 0 := by
      have hinj : Function.Injective (fun r : Fin m => (((r : ℕ) : ℝ) : ℂ)) := by
        intro a b hab
        have hab' : (((a : ℕ) : ℝ) : ℂ) = (((b : ℕ) : ℝ) : ℂ) := hab
        exact Fin.ext (by exact_mod_cast hab')
      refine eq_zero_of_sum_shiftedBinomC_eq_zero (le_refl m) m_star _ hinj _ (fun r => ?_)
      have h := heval ((r : ℕ) : ℝ)
      rw [hA0, eval_zero] at h
      simp only [shiftedBinomC_ofReal]
      rw [← Complex.ofReal_zero, h, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_mul _ _).symm
    have h1 := congrFun h0 i₀
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero, Int.cast_eq_zero] at h1
    exact hi₀ h1

/-- Polynomial form of `exists_coeffs_dn2`: pole removal, basis expansion and coefficient floor
for `P0 (x) + P1 (x) * n + P2 (x) * n ^ 2`, `x = 1 / u`, `n = x * (A0 * G1 w) + (x - 1) / 2`. -/
private lemma alg_coeffs_dn2 {m : ℕ} (hm : 1 ≤ m) {P0 P1 P2 : ℝ[X]}
    (h0 : P0.natDegree ≤ m - 1) (h1 : P1.natDegree ≤ m - 1) (h2 : P2.natDegree ≤ m - 1)
    (hP2 : P2 ≠ 0) {F : ℝ} (hF : 0 < F) (hint : ∀ n, ∃ z : ℤ, P2.coeff n = (z : ℝ) / F)
    (u0 : ℝ) {lam0 A0 : ℝ} (hlam : 1 ≤ lam0) (hA0 : 1 ≤ A0) :
    ∃ d : Fin (m + 2 + (m + 1) + m) → ℝ,
      (∃ s0, 1 / (F * lam0 ^ (m - 1)) ≤ |d s0|) ∧
      ∀ (G1 G2 : ℝ → ℝ) (w : ℝ), G2 w = G1 w ^ 2 → u0 + w / lam0 ≠ 0 →
        ∑ s, realSystem2 (m + 2) (m + 1) m G1 G2 s w * d s =
          (u0 + w / lam0) ^ (m + 1) *
            (P0.eval (1 / (u0 + w / lam0)) +
              P1.eval (1 / (u0 + w / lam0)) *
                (1 / (u0 + w / lam0) * (A0 * G1 w) + (1 / (u0 + w / lam0) - 1) / 2) +
              P2.eval (1 / (u0 + w / lam0)) *
                (1 / (u0 + w / lam0) * (A0 * G1 w) + (1 / (u0 + w / lam0) - 1) / 2) ^ 2) := by
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ[X], B0 = P0 + C (1 / 2) * (P1 * (X - C 1)) +
      C (1 / 4) * (P2 * (X - C 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ[X], B1 = P1 + P2 * (X - C 1) := ⟨_, rfl⟩
  have hB0deg : B0.natDegree ≤ m + 1 := by
    rw [hB0]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (h0.trans (by omega))
      ((natDegree_C_mul_le _ _).trans ?_)) ((natDegree_C_mul_le _ _).trans ?_)
    · exact (natDegree_mul_le_of_le h1 (natDegree_X_sub_C_le 1)).trans (by omega)
    · exact (natDegree_mul_le_of_le h2
        (natDegree_pow_le_of_le 2 (natDegree_X_sub_C_le 1))).trans (by omega)
  have hB1deg : B1.natDegree ≤ m := by
    rw [hB1]
    exact natDegree_add_le_of_degree_le (h1.trans (by omega))
      ((natDegree_mul_le_of_le h2 (natDegree_X_sub_C_le 1)).trans (by omega))
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ[X],
      D0 = (reflect (m + 1) B0).comp (C u0 + C lam0⁻¹ * X) := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℝ[X],
      D1 = C A0 * (reflect m B1).comp (C u0 + C lam0⁻¹ * X) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2 : ℝ[X],
      D2 = C (A0 ^ 2) * (reflect (m - 1) P2).comp (C u0 + C lam0⁻¹ * X) := ⟨_, rfl⟩
  have hD0deg : D0.natDegree < m + 2 := by
    rw [hD0]
    exact Nat.lt_succ_of_le (alg_natDegree_reflect_comp_le hB0deg u0 lam0⁻¹)
  have hD1deg : D1.natDegree < m + 1 := by
    rw [hD1]
    exact Nat.lt_succ_of_le
      ((natDegree_C_mul_le _ _).trans (alg_natDegree_reflect_comp_le hB1deg u0 lam0⁻¹))
  have hD2deg : D2.natDegree < m := by
    rw [hD2]
    have h := (natDegree_C_mul_le (A0 ^ 2) _).trans
      (alg_natDegree_reflect_comp_le h2 u0 lam0⁻¹)
    omega
  obtain ⟨e, he, hfloor⟩ := alg_floor hP2 h2 hF hint u0 hlam
  refine ⟨Fin.addCases (Fin.addCases (fun i : Fin (m + 2) => D0.coeff (i : ℕ))
      (fun j : Fin (m + 1) => D1.coeff (j : ℕ))) (fun k : Fin m => D2.coeff (k : ℕ)),
    ⟨Fin.natAdd _ ⟨e, by omega⟩, ?_⟩, ?_⟩
  · have hA2 : 1 ≤ A0 ^ 2 := one_le_pow₀ hA0
    simp only [Fin.addCases_right]
    rw [hD2, coeff_C_mul, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hA2)]
    exact hfloor.trans (le_mul_of_one_le_left (abs_nonneg _) hA2)
  · intro G1 G2 w hG hu
    have hℓ : (C u0 + C lam0⁻¹ * X : ℝ[X]).eval w = u0 + w / lam0 := by
      rw [eval_add, eval_mul, eval_C, eval_C, eval_X, div_eq_inv_mul]
    rw [alg_sum_realSystem2 hD0deg hD1deg hD2deg, hG, hD0, hD1, hD2, eval_mul, eval_mul,
      eval_C, eval_C, eval_comp, eval_comp, eval_comp, hℓ, alg_eval_reflect hB0deg hu,
      alg_eval_reflect hB1deg hu, alg_eval_reflect h2 hu, hB0, hB1]
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    generalize u0 + w / lam0 = u at hu ⊢
    generalize P0.eval (1 / u) = p0
    generalize P1.eval (1 / u) = p1
    generalize P2.eval (1 / u) = p2
    field_simp
    ring

/-- Polynomial form of `exists_coeffs_dn1`: pole removal, basis expansion and coefficient floor
for `P0 (x) + P1 (x) * n`, `x = 1 / u`, `n = x * (A0 * G1 w) + (x - 1) / 2`. -/
private lemma alg_coeffs_dn1 {m : ℕ} (hm : 1 ≤ m) {P0 P1 : ℝ[X]}
    (h0 : P0.natDegree ≤ m - 1) (h1 : P1.natDegree ≤ m - 1)
    (hP1 : P1 ≠ 0) {F : ℝ} (hF : 0 < F) (hint : ∀ n, ∃ z : ℤ, P1.coeff n = (z : ℝ) / F)
    (u0 : ℝ) {lam0 A0 : ℝ} (hlam : 1 ≤ lam0) (hA0 : 1 ≤ A0) :
    ∃ d : Fin (m + 1 + m) → ℝ,
      (∃ s0, 1 / (F * lam0 ^ (m - 1)) ≤ |d s0|) ∧
      ∀ (G1 : ℝ → ℝ) (w : ℝ), u0 + w / lam0 ≠ 0 →
        ∑ s, realSystem1 (m + 1) m G1 s w * d s =
          (u0 + w / lam0) ^ m *
            (P0.eval (1 / (u0 + w / lam0)) +
              P1.eval (1 / (u0 + w / lam0)) *
                (1 / (u0 + w / lam0) * (A0 * G1 w) + (1 / (u0 + w / lam0) - 1) / 2)) := by
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ[X], B0 = P0 + C (1 / 2) * (P1 * (X - C 1)) := ⟨_, rfl⟩
  have hB0deg : B0.natDegree ≤ m := by
    rw [hB0]
    refine natDegree_add_le_of_degree_le (h0.trans (by omega))
      ((natDegree_C_mul_le _ _).trans ?_)
    exact (natDegree_mul_le_of_le h1 (natDegree_X_sub_C_le 1)).trans (by omega)
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ[X],
      D0 = (reflect m B0).comp (C u0 + C lam0⁻¹ * X) := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℝ[X],
      D1 = C A0 * (reflect (m - 1) P1).comp (C u0 + C lam0⁻¹ * X) := ⟨_, rfl⟩
  have hD0deg : D0.natDegree < m + 1 := by
    rw [hD0]
    exact Nat.lt_succ_of_le (alg_natDegree_reflect_comp_le hB0deg u0 lam0⁻¹)
  have hD1deg : D1.natDegree < m := by
    rw [hD1]
    have h := (natDegree_C_mul_le A0 _).trans (alg_natDegree_reflect_comp_le h1 u0 lam0⁻¹)
    omega
  obtain ⟨e, he, hfloor⟩ := alg_floor hP1 h1 hF hint u0 hlam
  refine ⟨Fin.addCases (fun i : Fin (m + 1) => D0.coeff (i : ℕ))
      (fun j : Fin m => D1.coeff (j : ℕ)), ⟨Fin.natAdd _ ⟨e, by omega⟩, ?_⟩, ?_⟩
  · simp only [Fin.addCases_right]
    rw [hD1, coeff_C_mul, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hA0)]
    exact hfloor.trans (le_mul_of_one_le_left (abs_nonneg _) hA0)
  · intro G1 w hu
    have hℓ : (C u0 + C lam0⁻¹ * X : ℝ[X]).eval w = u0 + w / lam0 := by
      rw [eval_add, eval_mul, eval_C, eval_C, eval_X, div_eq_inv_mul]
    rw [alg_sum_realSystem1 hD0deg hD1deg, hD0, hD1, eval_mul, eval_C, eval_comp, eval_comp,
      hℓ, alg_eval_reflect hB0deg hu, alg_eval_reflect h1 hu, hB0]
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    generalize u0 + w / lam0 = u at hu ⊢
    generalize P0.eval (1 / u) = p0
    generalize P1.eval (1 / u) = p1
    field_simp
    ring

/-- **Step B, pure algebra, `dn = 2`**: multiplying the quadratic relation in the
shifted-binomial basis by `u ^ (m + 1)`, `u = u0 + w / lam0`, removes the pole of `x = 1 / u`
and yields a real linear combination of the `(m + 2, m + 1, m)` system with a coefficient of
absolute value at least `1 / ((m - 1)! * lam0 ^ (m - 1))`. -/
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
  obtain ⟨d, hd, hsum⟩ := alg_coeffs_dn2 hm h0 h1 h2 (hne hc2)
    (Nat.cast_pos.mpr (Nat.factorial_pos _)) hint u0 hlam hA0
  refine ⟨d, hd, fun G1 G2 w hG hu => ?_⟩
  rw [hsum G1 G2 w hG hu, Fin.sum_univ_three, ← he0, ← he1, ← he2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]

/-- **Step B, pure algebra, `dn = 1`**: if the `y ^ 2` coefficients vanish, multiplying the
relation by `u ^ m`, `u = u0 + w / lam0`, removes the pole of `x = 1 / u` and yields a real
linear combination of the `(m + 1, m)` system with a coefficient of absolute value at least
`1 / ((m - 1)! * lam0 ^ (m - 1))`. -/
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
  obtain ⟨d, hd, hsum⟩ := alg_coeffs_dn1 hm h0 h1 (hne hc1)
    (Nat.cast_pos.mpr (Nat.factorial_pos _)) hint u0 hlam hA0
  refine ⟨d, hd, fun G1 w hu => ?_⟩
  have hz : ∑ i : Fin m, (c 2 i : ℝ) *
      shiftedBinomR m_star (i : ℕ) (1 / (u0 + w / lam0)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hc2 i, Int.cast_zero, zero_mul]
  rw [hsum G1 w hu, Fin.sum_univ_three, hz, ← he0, ← he1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, zero_mul, add_zero]

end StepBAlgebra

/-! ## Section 6: Centre, slope, local functions and nodes -/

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

/-- In the regime, `m0 ≥ 3550`. -/
theorem RegimeNum.m0_ge {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) : 3550 ≤ m0 := by
  have hL2 : (1 : ℝ) ≤ L2 := le_trans (by norm_num) h.hL2
  have hL1 : 1 ≤ L := by nlinarith [h.L2_sq_le_L]
  have hM : (3550 : ℝ) ≤ M := by
    by_contra hlt
    push Not at hlt
    nlinarith [h.hM, h.hMpos]
  exact hM.trans h.hMm0

/-- Any centre `x0 ∈ (m0 + Δ / 2 - 1, m0 + Δ / 2]` satisfies `m0 ≤ x0 ≤ 2 * m0` and
`2 * x0 ≤ L`. -/
theorem RegimeNum.x0_facts {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) : m0 ≤ x0 ∧ x0 ≤ 2 * m0 ∧ 2 * x0 ≤ L := by
  have h1 := h.Δ_ge
  have h2 := h.Δ_le_m0
  have h3 := h.m0_le_L
  have h4 := h.m0_pos
  refine ⟨by linarith, by linarith, by nlinarith⟩

private lemma RegimeNum.node_gap {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) {lam0 : ℝ} (hlam : L < lam0) {a b : ℕ} (hab : a < b)
    (ha : m0 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ m0 + Δ) :
    L / (5 * M ^ 2) ≤ lam0 * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
  have hm0 := h.m0_pos
  have hL := h.L_pos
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
        mul_le_mul hlam.le h1 (by positivity) (by linarith)

private lemma RegimeNum.node_abs {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) {lam0 x0 : ℝ} (hlam0 : 0 < lam0) (hlam : lam0 ≤ 2 * L)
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

/-- Basic facts on the centre `m_star = stepCenter L M m0` and the slope `lam0 = stepLam0 L M m0`:
`m0 + Δ / 2 - 1 < m_star ≤ m0 + Δ / 2` and `L < lam0 < 2 * L`. -/
theorem stepCenter_facts {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) :
    m0 + subWidth (Real.log (t : ℝ)) M / 2 - 1 < (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) ∧
    (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) ≤ m0 + subWidth (Real.log (t : ℝ)) M / 2 ∧
    Real.log (t : ℝ) < stepLam0 (Real.log (t : ℝ)) M m0 ∧
    stepLam0 (Real.log (t : ℝ)) M m0 < 2 * Real.log (t : ℝ) := by
  have h := regimeNum_of_inSubintervalRegime hreg
  have hlo : m0 + subWidth (Real.log (t : ℝ)) M / 2 - 1 <
      (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) := by
    have h1 := Int.lt_floor_add_one (m0 + subWidth (Real.log (t : ℝ)) M / 2)
    unfold stepCenter
    linarith
  have hhi : (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) ≤
      m0 + subWidth (Real.log (t : ℝ)) M / 2 := Int.floor_le _
  obtain ⟨h1, -, h3⟩ := h.x0_facts hlo hhi
  have hx0 : (0 : ℝ) < (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) := lt_of_lt_of_le h.m0_pos h1
  have hu0 : 0 < stepU0 (Real.log (t : ℝ)) M m0 := by
    unfold stepU0
    positivity
  have hu1 : stepU0 (Real.log (t : ℝ)) M m0 ≤ 1 := by
    unfold stepU0
    rw [div_le_one hx0]
    linarith [h.m0_ge]
  refine ⟨hlo, hhi, lt_deriv_gReal _ hu0 hu1, deriv_gReal_lt_two_mul hu0 hu1 ?_⟩
  have e : 2 / stepU0 (Real.log (t : ℝ)) M m0 =
      2 * (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) := by
    unfold stepU0
    field_simp
  rw [e]
  exact h3

/-- The reciprocal centre satisfies `0 < u0 ≤ 1 / 3550`. -/
theorem stepU0_pos_le {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) :
    0 < stepU0 (Real.log (t : ℝ)) M m0 ∧ stepU0 (Real.log (t : ℝ)) M m0 ≤ 1 / 3550 := by
  have h := regimeNum_of_inSubintervalRegime hreg
  obtain ⟨hlo, hhi, -, -⟩ := stepCenter_facts hreg
  obtain ⟨h1, -, -⟩ := h.x0_facts hlo hhi
  have h2 := h.m0_ge
  have hx0 : (0 : ℝ) < (stepCenter (Real.log (t : ℝ)) M m0 : ℝ) := by linarith
  unfold stepU0
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hx0 (by norm_num)]
  linarith

/-- On real `w` with `0 < u0 + w / lam0` the local curve is real, so `G2 w = G1 w ^ 2`. -/
theorem stepG2_eq_stepG1_sq {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) {w : ℝ}
    (hw : 0 < stepU0 (Real.log (t : ℝ)) M m0 + w / stepLam0 (Real.log (t : ℝ)) M m0) :
    stepG2 (Real.log (t : ℝ)) M m0 w = stepG1 (Real.log (t : ℝ)) M m0 w ^ 2 := by
  have him : (GhatC (Real.log (t : ℝ)) (kOrder (Real.log (t : ℝ)) m0)
      (stepU0 (Real.log (t : ℝ)) M m0) (w : ℂ)).im = 0 :=
    im_GhatC_ofReal _ _ (stepU0_pos_le hreg).1 hw
  unfold stepG2 stepG1
  rw [sq, Complex.mul_re, him, mul_zero, sub_zero, sq]

/-- **Node spacing**: consecutive (indeed any two ordered) local nodes are separated by at least
`L / (5 * M ^ 2)`. -/
theorem stepNodes_gap {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) {n : ℕ}
    (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + subWidth (Real.log (t : ℝ)) M))
    {i j : Fin n} (hij : i < j) :
    Real.log (t : ℝ) / (5 * M ^ 2) ≤
      stepNodes (Real.log (t : ℝ)) M m0 xs j - stepNodes (Real.log (t : ℝ)) M m0 xs i := by
  have h := regimeNum_of_inSubintervalRegime hreg
  obtain ⟨-, -, hlam, -⟩ := stepCenter_facts hreg
  have hx : xs (Fin.rev j) < xs (Fin.rev i) := hxs (Fin.rev_lt_rev.mpr hij)
  have hg := h.node_gap hlam hx (hI _).1 (hI _).2
  unfold stepNodes
  calc Real.log (t : ℝ) / (5 * M ^ 2)
      ≤ stepLam0 (Real.log (t : ℝ)) M m0 *
          (1 / (xs (Fin.rev j) : ℝ) - 1 / (xs (Fin.rev i) : ℝ)) := hg
    _ = _ := by ring

/-- The local nodes are strictly increasing. -/
theorem stepNodes_strictMono {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) {n : ℕ}
    (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + subWidth (Real.log (t : ℝ)) M)) :
    StrictMono (stepNodes (Real.log (t : ℝ)) M m0 xs) := by
  intro i j hij
  have h := regimeNum_of_inSubintervalRegime hreg
  have hgap := stepNodes_gap hreg xs hxs hI hij
  have hpos : 0 < Real.log (t : ℝ) / (5 * M ^ 2) :=
    div_pos h.L_pos (by have := h.hMpos; positivity)
  linarith

/-- **Node size**: all local nodes satisfy `|w| ≤ (1 / 1000) * (L / m0)`. -/
theorem abs_stepNodes_le {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) {n : ℕ}
    (xs : Fin n → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + subWidth (Real.log (t : ℝ)) M)) (r' : Fin n) :
    |stepNodes (Real.log (t : ℝ)) M m0 xs r'| ≤ 1 / 1000 * (Real.log (t : ℝ) / m0) := by
  have h := regimeNum_of_inSubintervalRegime hreg
  obtain ⟨hlo, hhi, hlam, hlam2⟩ := stepCenter_facts hreg
  have hlam0 : 0 < stepLam0 (Real.log (t : ℝ)) M m0 := lt_trans h.L_pos hlam
  exact h.node_abs hlam0 hlam2.le hlo hhi (hI _).1 (hI _).2

/-! ## Section 7: Step A in the subinterval regime -/

private lemma ghatC_node (L : ℝ) (K : ℕ) {u0 x n : ℝ} (hu0 : 0 < u0) (hx : 0 < x)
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

private lemma quad_residual_le {m : ℕ} (m_star : ℤ) (c : Fin 3 → Fin m → ℤ)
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

private lemma RegimeNum.norm_nKC_le_on_disk {L L2 Λ M m0 Δ : ℝ} {m K : ℕ}
    (h : RegimeNum L L2 Λ M m0 Δ m K) {x0 : ℝ} (hx0_lo : m0 + Δ / 2 - 1 < x0)
    (hx0_hi : x0 ≤ m0 + Δ / 2) {z : ℂ} (hz : z ∈ Metric.closedBall (x0 : ℂ) (cDisk * x0)) :
    ‖nKC L K z‖ ≤ 10 * (1 + cDisk) * x0 * Real.exp (L / ((1 - cDisk) * x0)) := by
  have hx0_ge : m0 ≤ x0 := (h.x0_facts hx0_lo hx0_hi).1
  have hm0_ge := h.m0_ge
  have hx0_pos : 0 < x0 := by linarith
  have hc0 : (0 : ℝ) ≤ cDisk := by
    unfold cDisk
    norm_num
  have hc1 : cDisk < 1 := by
    unfold cDisk
    norm_num
  have hx0' : 1 < (1 - cDisk) * x0 := by
    unfold cDisk
    linarith
  have hK1 : 1 ≤ K := by
    have h1 := h.K_ge
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h.one_le_m
    have h3 : (1 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast h3
  have hL0 : 0 ≤ L := h.L_pos.le
  obtain ⟨-, -, hy0⟩ := norm_F0C_y0C_disk_bounds hL0 hc0 hc1 hx0' hz
  have hznorm : ‖z‖ ≤ (1 + cDisk) * x0 := by
    have h1 : ‖z‖ ≤ ‖z - (x0 : ℂ)‖ + ‖(x0 : ℂ)‖ := by
      have h2 := norm_add_le (z - (x0 : ℂ)) (x0 : ℂ)
      rwa [sub_add_cancel] at h2
    have h2 : ‖z - (x0 : ℂ)‖ ≤ cDisk * x0 := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.mp hz
    have h3 : ‖(x0 : ℂ)‖ = x0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0_pos]
    linarith
  refine norm_nKC_le_of_disk hK1 hL0 hc0 hc1 hx0' hz ?_
  calc 16 * max ‖z‖ (2 * (K : ℝ)) * ‖y0C L z‖
      ≤ 16 * max ((1 + cDisk) * x0) (2 * (K : ℝ)) *
          ((21 / ((1 - cDisk) * x0)) * Real.exp (-L / ((1 + cDisk) * x0))) := by
        gcongr
    _ ≤ 1 / 4 := h.nKC_small hx0_lo hx0_hi

/-- **Step A in the regime**: from `3 * m + 3` solutions in the subinterval one obtains an
integer quadratic relation in the shifted-binomial basis, genuinely involving `y`, whose value
at `(x_r, Re nKC (x_r))` is super-exponentially small at every node. -/
private theorem stepA_core {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) {m : ℕ}
    (hm : m = mDeg (Real.log (t : ℝ)) m0) (xs ys : Fin (3 * m + 3) → ℕ) (hxs : StrictMono xs)
    (hsol : ∀ r, (ys r, xs r) ∈ leftHalfSet t)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + subWidth (Real.log (t : ℝ)) M)) :
    ∃ c : Fin 3 → Fin m → ℤ, (∃ i, c 1 i ≠ 0 ∨ c 2 i ≠ 0) ∧
      ∀ r, |∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) *
          shiftedBinomR (stepCenter (Real.log (t : ℝ)) M m0) (i : ℕ) (xs r : ℝ)) *
          (nKC (Real.log (t : ℝ)) (kOrder (Real.log (t : ℝ)) m0) (xs r : ℂ)).re ^ (j : ℕ)| ≤
        Real.exp (-50 * (m : ℝ) * (Real.log (t : ℝ) / m0) -
          50 * (m : ℝ) ^ 2 * Real.log (Real.log (t : ℝ))) := by
  have hnum : RegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ)))
      (Real.log (t : ℝ) / m0) M m0 (subWidth (Real.log (t : ℝ)) M) m
      (kOrder (Real.log (t : ℝ)) m0) := by
    rw [hm]
    exact regimeNum_of_inSubintervalRegime hreg
  obtain ⟨hx0_lo, hx0_hi, -, -⟩ := stepCenter_facts hreg
  have ht2 : 2 ≤ t := le_trans (by norm_num) hreg.ht
  set L : ℝ := Real.log (t : ℝ) with hL
  set L2 : ℝ := Real.log L with hL2
  set Λ : ℝ := L / m0 with hΛ
  set Δ : ℝ := subWidth L M with hΔ
  set K : ℕ := kOrder L m0 with hK
  set m_star : ℤ := stepCenter L M m0 with hms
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
  have hδR : Δ / 2 + 1 < cDisk * x0 := by
    have h1 := hnum.Δ_le_m0
    unfold cDisk
    linarith
  have hBfpos : 0 < 10 * (1 + cDisk) * x0 * Real.exp (L / ((1 - cDisk) * x0)) := by
    unfold cDisk
    positivity
  have hcenter : ((m_star : ℤ) : ℂ) = ((x0 : ℝ) : ℂ) := by
    rw [hx0]
    push_cast
    rfl
  have hf : DifferentiableOn ℂ (nKC L K) (Metric.closedBall (m_star : ℂ) (cDisk * x0)) := by
    refine differentiableOn_nKC L K fun z hz => ?_
    have h1 : ‖z - (x0 : ℂ)‖ ≤ cDisk * x0 := by
      rw [← hcenter, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp hz
    have h2 : |(z - (x0 : ℂ)).re| ≤ ‖z - (x0 : ℂ)‖ := Complex.abs_re_le_norm _
    have h3 : (z - (x0 : ℂ)).re = z.re - x0 := by simp
    rw [h3] at h2
    have h4 := abs_le.mp (h2.trans h1)
    unfold cDisk at h4
    linarith [h4.1]
  have hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) (cDisk * x0),
      ‖nKC L K z‖ ≤ 10 * (1 + cDisk) * x0 * Real.exp (L / ((1 - cDisk) * x0)) := by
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
  exact (quad_residual_le m_star c hδm hxδ hCmax hcbd hrel' hy (hacc r)).trans hnum.residual_le

/-! ## Section 8: Step A + Step B local relation -/

/-- **Step A + Step B** (`stepAB_local_relation`). In the subinterval regime, `3 * m + 3`
left-half solutions `(ys r, xs r)` with `xs r ∈ [m0, m0 + Δ_M]` force a nontrivial approximate
linear relation among the local functions at the nodes `ws = stepNodes L M m0 xs`:

* either (`dn = 2`) a coefficient vector `d` for the system
  `realSystem2 (m + 2) (m + 1) m G1 G2` at all `3 * m + 3` nodes,
* or (`dn = 1`) a coefficient vector `d` for the system `realSystem1 (m + 1) m G1` at the first
  `2 * m + 1` nodes,

in both cases with some coefficient of size at least `exp (-4 * m * log L)` and all residuals at
most `exp (-50 * m * (L / m0) - 50 * m ^ 2 * log L)`. -/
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
  obtain ⟨c, ⟨i0, hi0⟩, hres⟩ := stepA_core hreg hm xs ys hxs hsol hI
  have hnum : RegimeNum (Real.log (t : ℝ)) (Real.log (Real.log (t : ℝ)))
      (Real.log (t : ℝ) / m0) M m0 (subWidth (Real.log (t : ℝ)) M) m
      (kOrder (Real.log (t : ℝ)) m0) := by
    rw [hm]
    exact regimeNum_of_inSubintervalRegime hreg
  obtain ⟨hx0_lo, hx0_hi, hlam_gt, hlam_lt⟩ := stepCenter_facts hreg
  set L : ℝ := Real.log (t : ℝ) with hL
  set L2 : ℝ := Real.log L with hL2
  set K : ℕ := kOrder L m0 with hK
  set m_star : ℤ := stepCenter L M m0 with hms
  set u0 : ℝ := stepU0 L M m0 with hu0def
  set lam0 : ℝ := stepLam0 L M m0 with hlamdef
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
  have hxr : ∀ r, m0 ≤ (xs r : ℝ) ∧ (xs r : ℝ) ≤ m0 + subWidth L M := fun r => hI r
  have hxpos : ∀ r, (0 : ℝ) < (xs r : ℝ) := fun r => by linarith [(hxr r).1]
  have hx1 : ∀ r, (1 : ℝ) ≤ (xs r : ℝ) := fun r => by linarith [(hxr r).1]
  have hGhat : ∀ r, GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ) =
      (((1 / (xs r : ℝ) * (nKC L K (xs r : ℂ)).re - (1 - 1 / (xs r : ℝ)) / 2) / A0 : ℝ) : ℂ) := by
    intro r
    have him : (nKC L K ((xs r : ℝ) : ℂ)).im = 0 := im_nKC_ofReal L K (hxpos r)
    have hn : nKC L K ((xs r : ℝ) : ℂ) = (((nKC L K (xs r : ℂ)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_natCast] at him ⊢
      exact Complex.ext rfl (by simp [him])
    exact ghatC_node L K hu0pos (hxpos r) hlam_ne hn
  have hG1 : ∀ r, A0 * stepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
      1 / (xs r : ℝ) * (nKC L K (xs r : ℂ)).re - (1 - 1 / (xs r : ℝ)) / 2 := by
    intro r
    have h1 : stepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
        (GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ)).re := rfl
    rw [h1, hGhat r, Complex.ofReal_re, mul_div_cancel₀ _ hA0pos.ne']
  have hG2 : ∀ r, stepG2 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
      stepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) ^ 2 := by
    intro r
    have h1 : stepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
        (GhatC L K u0 ((lam0 * (1 / (xs r : ℝ) - u0) : ℝ) : ℂ)).re := rfl
    have h2 : stepG2 L M m0 (lam0 * (1 / (xs r : ℝ) - u0)) =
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
  have hn : ∀ r, (xs r : ℝ) * (A0 * stepG1 L M m0 (lam0 * (1 / (xs r : ℝ) - u0))) +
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
    have hnode : stepNodes L M m0 xs (Fin.cast (by omega) r') =
        lam0 * (1 / (xs r : ℝ) - u0) := rfl
    rw [hnode, hev (stepG1 L M m0) (stepG2 L M m0) _ (hG2 r) (hune r), hu r, one_div_one_div,
      hn r, abs_mul]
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
    have hnode : stepNodes L M m0 xs (Fin.castLE (by omega) r') =
        lam0 * (1 / (xs r : ℝ) - u0) := rfl
    rw [hnode, hev (stepG1 L M m0) _ (hune r), hu r, one_div_one_div, hn r, abs_mul]
    calc |(1 / (xs r : ℝ)) ^ m| * |∑ j : Fin 3, (∑ i : Fin m, (c j i : ℝ) *
          shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ)|
        ≤ 1 * Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * L2) :=
          mul_le_mul (hpow r _) (hres r) (abs_nonneg _) zero_le_one
      _ = Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * L2) := one_mul _

end SingmastersConjecture.Outer.SqrtLogBound
