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

Instantiates the unified `GenRegime` machinery from `StepAB.lean` for the linear (`d_n = 1`)
subinterval regime (`sharp1Eps = 103 / 500`, `sharp1CDisk = 3 / 20`, `sharp1GammaWidth = 93 / 5000`,
`sharp1CStar = 42`).
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Outer.SqrtLogBound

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

/-- Linear (`d_n = 1`) Bernoulli truncation order `K`. -/
noncomputable def sharp1KOrder (L m0 : ℝ) : ℕ :=
  Nat.ceil (200 * ((sharp1MDeg L m0 : ℝ) +
    (sharp1MDeg L m0 : ℝ) ^ 2 * Real.log L / (L / m0)))

/-- Subinterval regime hypotheses for `t` and the left endpoint `m0` in the `d_n = 1` range. -/
structure InSharp1SubintervalRegime (t : ℕ) (m0 : ℝ) : Prop where
  ht : 16 ≤ t
  hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))
  hm0_lo : sharp1CStar * Real.sqrt (Real.log (t : ℝ)) ≤ m0
  hm0 : m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)

/-- Convert `InSharp1SubintervalRegime` to `GenRegime` plus linear-regime bounds. -/
theorem sharp1GenRegime_of_inRegime {t : ℕ} {m0 : ℝ} (h : InSharp1SubintervalRegime t m0) :
    let L := Real.log (t : ℝ)
    let Δ := sharp1SubWidth L
    let m := sharp1MDeg L m0
    GenRegime L (Real.log L) (L / m0) m0 Δ sharp1Eps m (sharp1KOrder L m0) ∧
    Δ ^ 2 = sharp1GammaWidth ^ 2 * L ∧ Δ ≤ 45 / 10 ^ 5 * m0 ∧ (m : ℝ) ≤ 12 / 10 ^ 5 * m0 := by
  intro L Δ m
  have ht : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h.ht
  have hL1 : 1 < L := by
    dsimp [L]; rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_three]
  have hL : 0 < L := by linarith
  have hL2pos : 0 < Real.log L := Real.log_pos hL1
  have hL2 : (10 : ℝ) ^ 73 ≤ Real.log L := by
    have h1 := rg_exp_ge h.hL3; rwa [Real.exp_log hL2pos] at h1
  have hL_ge : (10 : ℝ) ^ 146 ≤ L := by
    have h1 := Real.pow_div_factorial_le_exp (Real.log L) (by linarith) 3
    have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h3, Real.exp_log hL, div_le_iff₀ (by norm_num)] at h1
    have hsq : ((10 : ℝ) ^ 73) ^ 2 ≤ Real.log L ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
    nlinarith [mul_nonneg (sq_nonneg (Real.log L)) (by linarith : (0 : ℝ) ≤ Real.log L - 6)]
  have hcs : 0 < sharp1CStar * Real.sqrt L :=
    mul_pos (by unfold sharp1CStar; norm_num) (Real.sqrt_pos.mpr hL)
  have hm0pos : 0 < m0 := lt_of_lt_of_le hcs h.hm0_lo
  have hLm0 : 42 ^ 2 * L ≤ m0 ^ 2 := by
    have h1 := pow_le_pow_left₀ hcs.le h.hm0_lo 2
    rw [mul_pow, Real.sq_sqrt hL.le] at h1; exact h1
  have hm_nn : 0 ≤ sharp1Eps * L / m0 :=
    div_nonneg (mul_nonneg (by unfold sharp1Eps; norm_num) hL.le) hm0pos.le
  have hm_le : (m : ℝ) ≤ sharp1Eps * (L / m0) := by
    dsimp [m, sharp1MDeg]; rw [← mul_div_assoc]; exact Nat.floor_le hm_nn
  have hm_lt : sharp1Eps * (L / m0) < (m : ℝ) + 1 := by
    dsimp [m, sharp1MDeg]; rw [← mul_div_assoc]; exact Nat.lt_floor_add_one _
  have hΔpos : 0 < Δ := mul_pos (by unfold sharp1GammaWidth; norm_num) (Real.sqrt_pos.mpr hL)
  have hΔ2 : Δ ^ 2 = sharp1GammaWidth ^ 2 * L := by
    dsimp [Δ, sharp1SubWidth]; rw [mul_pow, Real.sq_sqrt hL.le]
  have hΔ_le : Δ ≤ 45 / 10 ^ 5 * m0 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [hΔ2]; unfold sharp1GammaWidth; linarith [sq_nonneg m0]
  have hΔ_ge : (10 : ℝ) ^ 20 ≤ Δ := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hΔpos.le ?_
    rw [hΔ2]; unfold sharp1GammaWidth; linarith
  have hm_le_m0 : (m : ℝ) ≤ 12 / 10 ^ 5 * m0 := by
    have h1 := mul_le_mul_of_nonneg_right hm_le hm0pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hm0pos.ne'] at h1
    unfold sharp1Eps at h1
    refine le_of_mul_le_mul_right (a := m0) ?_ hm0pos
    linarith [sq_nonneg m0]
  have hL2Λ : (10 : ℝ) ^ 22 * Real.log L ≤ L / m0 := by
    have h43 := mul_le_mul_of_nonneg_left (rg_rpow_four_thirds hL2) hm0pos.le
    have hm0 := h.hm0
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL2pos _)] at hm0
    rw [le_div_iff₀ hm0pos]; linarith
  have hK_nn : 0 ≤ 200 * ((m : ℝ) + (m : ℝ) ^ 2 * Real.log L / (L / m0)) := by positivity
  exact ⟨⟨hL2, (Real.exp_log hL).symm, rfl, hm0pos, by linarith, hL2Λ,
      by unfold sharp1Eps; norm_num, by unfold sharp1Eps; norm_num, hm_le, hm_lt,
      hΔpos, hΔ_ge, by linarith, by linarith, Nat.le_ceil _, Nat.ceil_lt_add_one hK_nn⟩,
    hΔ2, hΔ_le, hm_le_m0⟩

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
      unfold sharp1GammaWidth sharp1CDisk sharp1Eps; norm_num
    rw [hq, Real.log_div (pow_ne_zero 2 hγ) (mul_ne_zero (mul_ne_zero (by norm_num) hc) hε),
      Real.log_mul (mul_ne_zero (by norm_num) hc) hε, Real.log_mul (by norm_num) hc,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hexp : Real.exp 29 ≤ (27183 / 10000 : ℝ) ^ 29 := by
    rw [show (29 : ℝ) = (29 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 29
  have hlog4 : 4 * Real.log (2883 / 4120000 : ℝ) ≤ -29 := by
    rw [show (4 : ℝ) * Real.log (2883 / 4120000 : ℝ) =
        Real.log ((2883 / 4120000 : ℝ) ^ 4) by rw [Real.log_pow]; push_cast; ring,
      Real.log_le_iff_le_exp (by positivity), Real.exp_neg]
    have hnum : (2883 / 4120000 : ℝ) ^ 4 ≤ ((27183 / 10000 : ℝ) ^ 29)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]; norm_num
    exact hnum.trans (inv_anti₀ (Real.exp_pos 29) hexp)
  linarith

private lemma sharp1_stepAExponent1_lt {L L2 Λ m0 Δ : ℝ} {m K : ℕ}
    (h : GenRegime L L2 Λ m0 Δ sharp1Eps m K)
    (hΔ2 : Δ ^ 2 = sharp1GammaWidth ^ 2 * L) (hΔm0 : Δ ≤ 45 / 10 ^ 5 * m0)
    (hmm0 : (m : ℝ) ≤ 12 / 10 ^ 5 * m0) {x0 : ℝ}
    (hx0_lo : m0 + Δ / 2 - 1 < x0) (hx0_hi : x0 ≤ m0 + Δ / 2) :
    stepAExponent1 m Δ (Δ / 2 + 1) (sharp1CDisk * x0)
      (10 * (1 + sharp1CDisk) * x0 * Real.exp (L / ((1 - sharp1CDisk) * x0))) < -Real.log 2 := by
  obtain ⟨hx0m0, hx02, -⟩ := h.x0_facts hx0_lo hx0_hi
  have hm0 := h.hm0pos; have hL := h.L_pos; have hΔ := h.hΔpos
  have hΛ0 : 0 < Λ := by linarith [h.Λ_ge]
  have hx0 : 0 < x0 := lt_of_lt_of_le hm0 hx0m0
  have hmpos : (0 : ℝ) < m := by linarith [h.m_ge]
  have hc : sharp1CDisk = 3 / 20 := rfl
  have hε : sharp1Eps = 103 / 500 := rfl
  have hγ : (0 : ℝ) < sharp1GammaWidth := by unfold sharp1GammaWidth; norm_num
  have hcm0 : 0 < sharp1CDisk * m0 := by rw [hc]; positivity
  have hεΛ : 0 < sharp1Eps * Λ := by rw [hε]; positivity
  have hA : 2 * Real.log (Δ / 4) - 3 / 2 * Real.log (sharp1CDisk * x0 - (Δ / 2 + 1)) +
      1 / 2 * Real.log (sharp1CDisk * x0 + m) - Real.log m + 3 / 2 ≤
      -(10000 / 1751) - 3 / 100 + 11 / 1000 := by
    have ha : 2 * Real.log Δ = 2 * Real.log sharp1GammaWidth + L2 := by
      have h1 : Real.log (Δ ^ 2) = Real.log (sharp1GammaWidth ^ 2 * L) := by rw [hΔ2]
      rw [Real.log_pow, Real.log_mul (pow_ne_zero 2 hγ.ne') hL.ne', Real.log_pow, h.log_L] at h1
      push_cast at h1; linarith
    have ha' : Real.log (Δ / 4) = Real.log Δ - 2 * Real.log 2 := by
      rw [Real.log_div hΔ.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have hcm0log : Real.log (sharp1CDisk * m0) = Real.log sharp1CDisk + Real.log m0 :=
      Real.log_mul (by rw [hc]; norm_num) hm0.ne'
    have hb := sa_log_lower hcm0 (y := sharp1CDisk * x0 - (Δ / 2 + 1)) (t := 3 / 10 ^ 3)
      (by norm_num) (by norm_num) (by rw [hc]; linarith [h.m0_ge])
    have hcc := sa_log_upper hcm0 (y := sharp1CDisk * x0 + m) (t := 2 / 10 ^ 3)
      (by norm_num) (by rw [hc]; linarith) (by rw [hc]; linarith)
    have hd : Real.log (sharp1Eps * Λ) - 2 * (1 / 10 ^ 7) ≤ Real.log m :=
      sa_log_lower hεΛ (by norm_num) (by norm_num) (by
        have hlt := h.hm_lt; rw [hε] at hlt ⊢; linarith [h.Λ_ge])
    have hd' : Real.log (sharp1Eps * Λ) = Real.log sharp1Eps + L2 - Real.log m0 := by
      rw [Real.log_mul (by rw [hε]; norm_num) hΛ0.ne', h.hΛ, Real.log_div hL.ne' hm0.ne', h.log_L]
      ring
    linarith [sharp1_sa_kappa]
  have hB : Real.log (10 * (1 + sharp1CDisk) * x0 * Real.exp (L / ((1 - sharp1CDisk) * x0))) +
      Real.log (sharp1CDisk * x0) - 1 / 2 * Real.log (sharp1CDisk * x0 - (Δ / 2 + 1)) -
      1 / 2 * Real.log (sharp1CDisk * x0 + m) - Real.log (Δ / 4) + 2 * Real.log m +
      2 * Real.log (2 * m) + 2 * Real.log 2 ≤ 10000 / 1751 * ((m : ℝ) + 1) + 8 * L2 := by
    have h1 : Real.log (10 * (1 + sharp1CDisk) * x0 *
          Real.exp (L / ((1 - sharp1CDisk) * x0))) =
        Real.log (10 * (1 + sharp1CDisk) * x0) + L / ((1 - sharp1CDisk) * x0) := by
      rw [Real.log_mul (by rw [hc]; positivity) (Real.exp_pos _).ne', Real.log_exp]
    have h3 : L / ((1 - sharp1CDisk) * x0) ≤ 10000 / 1751 * ((m : ℝ) + 1) := by
      have hLΛ : L = Λ * m0 := by rw [h.hΛ, div_mul_cancel₀ L hm0.ne']
      have hΛm : Λ ≤ 500 / 103 * ((m : ℝ) + 1) := by
        have := h.hm_lt; rw [hε] at this; linarith
      have hmul := mul_le_mul hΛm hx0m0 hm0.le (by positivity)
      rw [div_le_iff₀ (by rw [hc]; positivity), hLΛ, hc]; linarith
    have h2mL : 2 * (m : ℝ) ≤ L := by linarith [h.m0_le_L]
    have h2 := h.log_le_L2 (y := 10 * (1 + sharp1CDisk) * x0) (by rw [hc]; positivity)
      (by rw [hc]; linarith [h.m0_le_L])
    have h4 := h.log_le_L2 (y := sharp1CDisk * x0) (by rw [hc]; positivity)
      (by rw [hc]; linarith [h.m0_le_L])
    have h5 : 0 ≤ Real.log (sharp1CDisk * x0 - (Δ / 2 + 1)) :=
      Real.log_nonneg (by rw [hc]; linarith [h.m0_ge])
    have h6 : 0 ≤ Real.log (sharp1CDisk * x0 + m) :=
      Real.log_nonneg (by rw [hc]; linarith [h.m0_ge])
    have h7 : 0 ≤ Real.log (Δ / 4) := Real.log_nonneg (by linarith [h.hΔ_ge])
    have h8 := h.log_le_L2 hmpos (by linarith)
    have h9 := h.log_le_L2 (y := 2 * (m : ℝ)) (by positivity) h2mL
    rw [h1]; linarith [Real.log_two_lt_d9, h.hL2]
  have hexp : stepAExponent1 m Δ (Δ / 2 + 1) (sharp1CDisk * x0)
      (10 * (1 + sharp1CDisk) * x0 * Real.exp (L / ((1 - sharp1CDisk) * x0))) ≤
      (m : ℝ) ^ 2 * (-(10000 / 1751) - 3 / 100 + 11 / 1000) +
      (m : ℝ) * (10000 / 1751 * ((m : ℝ) + 1) + 8 * L2) := by
    unfold stepAExponent1
    exact add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
  refine lt_of_le_of_lt hexp ?_
  have h1 : (m : ℝ) * (10 ^ 19 * L2) ≤ (m : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h.L2_le_m (Nat.cast_nonneg m)
  have h2 : (m : ℝ) * 10 ^ 92 ≤ (m : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h.m_ge (Nat.cast_nonneg m)
  linarith [Real.log_two_lt_d9, h.m_ge]

noncomputable def sharp1StepCenter (L m0 : ℝ) : ℤ := ⌊m0 + sharp1SubWidth L / 2⌋
noncomputable def sharp1StepU0 (L m0 : ℝ) : ℝ := 1 / (sharp1StepCenter L m0 : ℝ)
noncomputable def sharp1StepLam0 (L m0 : ℝ) : ℝ := deriv (gReal L) (sharp1StepU0 L m0)
noncomputable def sharp1StepG1 (L m0 : ℝ) (w : ℝ) : ℝ :=
  (GhatC L (sharp1KOrder L m0) (sharp1StepU0 L m0) (w : ℂ)).re
noncomputable def sharp1StepNodes (L m0 : ℝ) {n : ℕ} (xs : Fin n → ℕ) (r' : Fin n) : ℝ :=
  sharp1StepLam0 L m0 * (1 / (xs (Fin.rev r') : ℝ) - sharp1StepU0 L m0)

theorem sharp1StepCenter_facts {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0) :
    m0 + sharp1SubWidth (Real.log (t : ℝ)) / 2 - 1 <
      (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) ∧
    (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) ≤
      m0 + sharp1SubWidth (Real.log (t : ℝ)) / 2 ∧
    Real.log (t : ℝ) < sharp1StepLam0 (Real.log (t : ℝ)) m0 ∧
    sharp1StepLam0 (Real.log (t : ℝ)) m0 < 2 * Real.log (t : ℝ) :=
  (sharp1GenRegime_of_inRegime hreg).1.center_facts

theorem sharp1StepU0_pos_le {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0) :
    0 < sharp1StepU0 (Real.log (t : ℝ)) m0 ∧
    sharp1StepU0 (Real.log (t : ℝ)) m0 ≤ 1 / 42 := by
  have h := (sharp1GenRegime_of_inRegime hreg).1
  obtain ⟨hlo, hhi, -, -⟩ := sharp1StepCenter_facts hreg
  have hx0 : (42 : ℝ) ≤ (sharp1StepCenter (Real.log (t : ℝ)) m0 : ℝ) := by
    linarith [h.m0_ge, (h.x0_facts hlo hhi).1]
  unfold sharp1StepU0
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩

theorem sharp1StepNodes_gap {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0)
    {n : ℕ} (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharp1SubWidth (Real.log (t : ℝ))))
    {i j : Fin n} (hij : i < j) :
    Real.log (t : ℝ) / (5 * m0 ^ 2) ≤
      sharp1StepNodes (Real.log (t : ℝ)) m0 xs j -
        sharp1StepNodes (Real.log (t : ℝ)) m0 xs i := by
  have h := (sharp1GenRegime_of_inRegime hreg).1
  have hg := h.node_gap h.hm0pos (by linarith [h.hΔ_le, h.hm0pos])
    (sharp1StepCenter_facts hreg).2.2.1 (hxs (Fin.rev_lt_rev.mpr hij)) (hI _).1 (hI _).2
  unfold sharp1StepNodes; linarith

theorem sharp1StepNodes_strictMono {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0)
    {n : ℕ} (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharp1SubWidth (Real.log (t : ℝ)))) :
    StrictMono (sharp1StepNodes (Real.log (t : ℝ)) m0 xs) := fun _ _ hij => by
  have h := (sharp1GenRegime_of_inRegime hreg).1
  have hpos : 0 < Real.log (t : ℝ) / (5 * m0 ^ 2) :=
    div_pos h.L_pos (by have := h.hm0pos; positivity)
  linarith [sharp1StepNodes_gap hreg xs hxs hI hij]

theorem abs_sharp1StepNodes_le {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0)
    {n : ℕ} (xs : Fin n → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharp1SubWidth (Real.log (t : ℝ))))
    (r' : Fin n) :
    |sharp1StepNodes (Real.log (t : ℝ)) m0 xs r'| ≤ 1 / 1000 * (Real.log (t : ℝ) / m0) := by
  have h := (sharp1GenRegime_of_inRegime hreg).1
  obtain ⟨hlo, hhi, hlam, hlam2⟩ := sharp1StepCenter_facts hreg
  exact h.node_abs (lt_trans h.L_pos hlam) hlam2.le hlo hhi (hI _).1 (hI _).2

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
  subst hm
  obtain ⟨hnum, hΔ2, hΔm0, hmm0⟩ := sharp1GenRegime_of_inRegime hreg
  have hm1 : 1 ≤ sharp1MDeg (Real.log (t : ℝ)) m0 := hnum.one_le_m
  obtain ⟨hx0_lo, hx0_hi, -, -⟩ := hnum.center_facts
  obtain ⟨hδ0, hδR, hBfpos, hf, hBf, hxdiff, hybd, hacc, herrC⟩ :=
    hnum.stepA_setup (c := sharp1CDisk) (le_trans (by norm_num) hreg.ht) rfl
      (by unfold sharp1CDisk; norm_num) (by unfold sharp1CDisk; norm_num) xs ys hsol hI
  let L : ℝ := Real.log (t : ℝ)
  let L2 : ℝ := Real.log L
  let Λ : ℝ := L / m0
  let Δ : ℝ := sharp1SubWidth L
  let K : ℕ := sharp1KOrder L m0
  let m_star : ℤ := ⌊m0 + Δ / 2⌋
  let u0 : ℝ := 1 / (m_star : ℝ)
  let lam0 : ℝ := deriv (gReal L) u0
  obtain ⟨c_rel, hc_ne, hrel, hcbd⟩ := exists_int_lin_relation_of_interval hm1 m_star (a := m0)
    (Y_max := Real.exp (Λ + L2)) (ε_y := Real.exp (-(9 / 10) * (K : ℝ) * Λ))
    hnum.hΔpos hδ0 hδR hf subset_rfl hBf
    (fun r => (xs r : ℤ)) (fun r => (ys r : ℤ)) (fun _ _ hij => Int.ofNat_lt.mpr (hxs hij))
    (fun r => by simpa using hI r) hxdiff hybd herrC
    (stepABound1_lt_half hm1 hnum.hΔpos hδ0 hδR hBfpos
      (sharp1_stepAExponent1_lt hnum hΔ2 hΔm0 hmm0 hx0_lo hx0_hi))
    (stepAPert1_lt_half hm1 hδ0 (Real.exp_pos _) hnum.pert_exponent_lt_dn1)
  obtain ⟨i0, hi0⟩ := exists_ne_zero_of_int_lin_relation (by omega) m_star
    (fun r => (xs r : ℤ)) (fun r => (ys r : ℤ))
    (fun _ _ hab => hxs.injective (Int.natCast_inj.mp hab)) c_rel hc_ne hrel
  have hres : ∀ r, |∑ j : Fin 2, (∑ i : Fin (sharp1MDeg (Real.log (t : ℝ)) m0), (c_rel j i : ℝ) *
      shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ)| ≤
      Real.exp (-50 * (sharp1MDeg (Real.log (t : ℝ)) m0 : ℝ) * Λ -
        50 * (sharp1MDeg (Real.log (t : ℝ)) m0 : ℝ) ^ 2 * L2) := by
    intro r
    have hrel' := hrel r; simp only [Int.cast_natCast] at hrel'
    have hδm : (1 : ℝ) ≤ Δ / 2 + 1 + (sharp1MDeg (Real.log (t : ℝ)) m0 : ℝ) := by
      linarith [hnum.hΔpos, Nat.cast_nonneg (α := ℝ) (sharp1MDeg (Real.log (t : ℝ)) m0)]
    have hxδ : |(xs r : ℝ) - (m_star : ℝ)| ≤ Δ / 2 + 1 := by simpa using hxdiff r
    have hMnn : (0 : ℝ) ≤ ((2 * sharp1MDeg (Real.log (t : ℝ)) m0).factorial : ℝ) *
        ((Δ / 2 + 1 + (sharp1MDeg (Real.log (t : ℝ)) m0 : ℝ)) ^
          (sharp1MDeg (Real.log (t : ℝ)) m0)) ^ (2 * sharp1MDeg (Real.log (t : ℝ)) m0) *
        max 1 (Real.exp (Λ + L2)) ^ (sharp1MDeg (Real.log (t : ℝ)) m0) := by positivity
    have h1 := sum_shiftedBinomR_le m_star (c_rel 1) hδm hxδ hMnn (hcbd 1)
    rw [Fin.sum_univ_two] at hrel' ⊢
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at hrel' ⊢
    set a0 := ∑ i : Fin (sharp1MDeg (Real.log (t : ℝ)) m0),
      (c_rel 0 i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)
    set a1 := ∑ i : Fin (sharp1MDeg (Real.log (t : ℝ)) m0),
      (c_rel 1 i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)
    have e : a0 + a1 * (nKC L K (xs r : ℂ)).re = a1 * ((nKC L K (xs r : ℂ)).re - (ys r : ℝ)) := by
      linarith
    rw [e, abs_mul, abs_sub_comm]
    have h1nn : (0 : ℝ) ≤ (sharp1MDeg (Real.log (t : ℝ)) m0 : ℝ) *
        (((2 * sharp1MDeg (Real.log (t : ℝ)) m0).factorial : ℝ) *
        ((Δ / 2 + 1 + (sharp1MDeg (Real.log (t : ℝ)) m0 : ℝ)) ^
          (sharp1MDeg (Real.log (t : ℝ)) m0)) ^ (2 * sharp1MDeg (Real.log (t : ℝ)) m0) *
        max 1 (Real.exp (Λ + L2)) ^ (sharp1MDeg (Real.log (t : ℝ)) m0)) *
        (Δ / 2 + 1 + (sharp1MDeg (Real.log (t : ℝ)) m0 : ℝ)) ^
          (sharp1MDeg (Real.log (t : ℝ)) m0) := by positivity
    exact (mul_le_mul h1 (hacc r) (abs_nonneg _) h1nn).trans hnum.residual_le_dn1
  obtain ⟨hlam1, hA0, hfloor, -, hu, hune, hn, hpow⟩ := hnum.stepB_bridge xs hI
  let A0 : ℝ := u0 * Real.exp ((L + Analytic.logFact (1 / u0)) / (1 / u0))
  let c3 : Fin 3 → Fin (sharp1MDeg (Real.log (t : ℝ)) m0) → ℤ :=
    fun j i => if h : (j : ℕ) < 2 then c_rel ⟨j, h⟩ i else 0
  have hc2 : ∀ i, c3 2 i = 0 := fun _ => rfl
  obtain ⟨d, ⟨s0, hs0⟩, hev⟩ := exists_coeffs_dn1 hm1 m_star c3 u0 lam0 A0 hlam1 hA0 hc2 ⟨i0, hi0⟩
  refine ⟨d, ⟨s0, hfloor.trans hs0⟩, fun r' => ?_⟩
  let r : Fin (2 * sharp1MDeg (Real.log (t : ℝ)) m0 + 1) := Fin.rev (Fin.cast (by omega) r')
  have hnode : sharp1StepNodes (Real.log (t : ℝ)) m0 xs (Fin.cast (by omega) r') =
      lam0 * (1 / (xs r : ℝ) - u0) := rfl
  rw [hnode, hev (sharp1StepG1 (Real.log (t : ℝ)) m0) _ (hune r), hu r, one_div_one_div,
    show sharp1StepG1 (Real.log (t : ℝ)) m0 =
      (fun w : ℝ => (GhatC (Real.log (t : ℝ)) K u0 (w : ℂ)).re) from rfl, hn r, abs_mul]
  have heq : ∑ j : Fin 3, (∑ i : Fin (sharp1MDeg (Real.log (t : ℝ)) m0), (c3 j i : ℝ) *
        shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ) =
      ∑ j : Fin 2, (∑ i : Fin (sharp1MDeg (Real.log (t : ℝ)) m0), (c_rel j i : ℝ) *
        shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (nKC L K (xs r : ℂ)).re ^ (j : ℕ) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    have hz : ∑ i : Fin (sharp1MDeg (Real.log (t : ℝ)) m0), (c3 2 i : ℝ) *
        shiftedBinomR m_star (i : ℕ) (xs r : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc2 i, Int.cast_zero, zero_mul]
    rw [hz, zero_mul, add_zero]; rfl
  rw [heq]
  simpa [one_mul] using
    mul_le_mul (hpow r (sharp1MDeg (Real.log (t : ℝ)) m0)) (hres r) (abs_nonneg _) zero_le_one

end SingmastersConjecture.Outer.SqrtLogBound
