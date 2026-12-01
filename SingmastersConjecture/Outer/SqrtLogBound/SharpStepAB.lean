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

Instantiates the unified `GenRegime` Step A + Step B engine from `StepAB.lean` at the optimized
`d_n = 2` parameters (`sharpEps = 137 / 1000`, `sharpCDisk = 114 / 1000`,
`sharpGammaWidth = 1201 / 1000000`, `sharpCStar = 92`).
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Outer.SqrtLogBound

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

/-- Convert `InSharpSubintervalRegime` to `GenRegime` plus the sharp scale-specific bounds. -/
theorem sharpGenRegime_of_inRegime {t : ℕ} {M m0 : ℝ} (h : InSharpSubintervalRegime t M m0) :
    let L := Real.log (t : ℝ)
    let Δ := sharpSubWidth L M
    let m := sharpMDeg L m0
    GenRegime L (Real.log L) (L / m0) m0 Δ sharpEps m (sharpKOrder L m0) ∧
    0 < M ∧ 92 ^ 2 * L ≤ M ^ 2 ∧ Δ ^ 3 = sharpGammaWidth ^ 3 * M * L ∧
    Δ ≤ 6 / 10 ^ 5 * M ∧ (m : ℝ) ≤ 2 / 10 ^ 5 * m0 := by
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
  have hcs : 0 < sharpCStar * Real.sqrt L :=
    mul_pos (by unfold sharpCStar; norm_num) (Real.sqrt_pos.mpr hL)
  have hMpos : 0 < M := lt_of_lt_of_le hcs h.hM
  have hm0pos : 0 < m0 := lt_of_lt_of_le hMpos h.hMm0
  have hM2 : 92 ^ 2 * L ≤ M ^ 2 := by
    have h1 := pow_le_pow_left₀ hcs.le h.hM 2
    rw [mul_pow, Real.sq_sqrt hL.le] at h1; exact h1
  have hLm0 : 92 ^ 2 * L ≤ m0 ^ 2 := hM2.trans (pow_le_pow_left₀ hMpos.le h.hMm0 2)
  have hm_nn : 0 ≤ sharpEps * L / m0 :=
    div_nonneg (mul_nonneg (by unfold sharpEps; norm_num) hL.le) hm0pos.le
  have hm_le : (m : ℝ) ≤ sharpEps * (L / m0) := by
    dsimp [m, sharpMDeg]; rw [← mul_div_assoc]; exact Nat.floor_le hm_nn
  have hm_lt : sharpEps * (L / m0) < (m : ℝ) + 1 := by
    dsimp [m, sharpMDeg]; rw [← mul_div_assoc]; exact Nat.lt_floor_add_one _
  have hΔpos : 0 < Δ := mul_pos (mul_pos (by unfold sharpGammaWidth; norm_num)
    (Real.rpow_pos_of_pos hMpos _)) (Real.rpow_pos_of_pos hL _)
  have hΔ3 : Δ ^ 3 = sharpGammaWidth ^ 3 * M * L := by
    dsimp [Δ, sharpSubWidth]; rw [mul_pow, mul_pow, rg_cube hMpos.le, rg_cube hL.le]
  have hΔ_le_M : Δ ≤ 6 / 10 ^ 5 * M := by
    have h2 := mul_le_mul_of_nonneg_left hM2 hMpos.le
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [hΔ3]; unfold sharpGammaWidth; nlinarith [pow_nonneg hMpos.le 3]
  have hΔ_ge : (10 : ℝ) ^ 20 ≤ Δ := by
    have hM1 : 1 ≤ M := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hMpos.le (by linarith)
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hΔpos.le ?_
    rw [hΔ3]; unfold sharpGammaWidth
    nlinarith [mul_nonneg (sub_nonneg.mpr hM1) hL.le]
  have hm_le_m0 : (m : ℝ) ≤ 2 / 10 ^ 5 * m0 := by
    have h1 := mul_le_mul_of_nonneg_right hm_le hm0pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hm0pos.ne'] at h1
    unfold sharpEps at h1
    refine le_of_mul_le_mul_right (a := m0) ?_ hm0pos
    linarith [sq_nonneg m0]
  have hL2Λ : (10 : ℝ) ^ 22 * Real.log L ≤ L / m0 := by
    have h43 := mul_le_mul_of_nonneg_left (rg_rpow_four_thirds hL2) hm0pos.le
    have hm0 := h.hm0
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL2pos _)] at hm0
    rw [le_div_iff₀ hm0pos]; linarith
  have hK_nn : 0 ≤ 200 * ((m : ℝ) + (m : ℝ) ^ 2 * Real.log L / (L / m0)) := by positivity
  exact ⟨⟨hL2, (Real.exp_log hL).symm, rfl, hm0pos, by linarith, hL2Λ,
      by unfold sharpEps; norm_num, by unfold sharpEps; norm_num, hm_le, hm_lt,
      hΔpos, hΔ_ge, by linarith [h.hMm0], by linarith,
      Nat.le_ceil _, Nat.ceil_lt_add_one hK_nn⟩,
    hMpos, hM2, hΔ3, hΔ_le_M, hm_le_m0⟩

private lemma sharp_sa_kappa :
    9 / 2 * Real.log sharpGammaWidth - 9 * Real.log 2 - 3 * Real.log sharpCDisk -
      3 / 2 * Real.log sharpEps + 9 / 4 + 3 * (500000 / 60691) ≤ -(1 / 100) := by
  have hγ : sharpGammaWidth ≠ 0 := by unfold sharpGammaWidth; norm_num
  have hc : sharpCDisk ≠ 0 := by unfold sharpCDisk; norm_num
  have hε : sharpEps ≠ 0 := by unfold sharpEps; norm_num
  have hlog : Real.log (1732323601 / 113948928000000000) =
      3 * Real.log sharpGammaWidth - 6 * Real.log 2 - 2 * Real.log sharpCDisk -
        Real.log sharpEps := by
    have hq : (1732323601 / 113948928000000000 : ℝ) =
        sharpGammaWidth ^ 3 / (2 ^ 6 * sharpCDisk ^ 2 * sharpEps) := by
      unfold sharpGammaWidth sharpCDisk sharpEps; norm_num
    rw [hq, Real.log_div (pow_ne_zero 3 hγ)
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hε),
      Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hε,
      Real.log_mul (by norm_num) (pow_ne_zero 2 hc), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hexp : Real.exp 18 ≤ 65660000 := by
    rw [show (18 : ℝ) = (18 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 18).trans (by norm_num)
  have hle : Real.log (1732323601 / 113948928000000000) ≤ -18 := by
    rw [Real.log_le_iff_le_exp (by norm_num), Real.exp_neg]
    exact le_trans (by norm_num) (inv_anti₀ (Real.exp_pos _) hexp)
  linarith

noncomputable def sharpStepCenter (L M m0 : ℝ) : ℤ := ⌊m0 + sharpSubWidth L M / 2⌋
noncomputable def sharpStepU0 (L M m0 : ℝ) : ℝ := 1 / (sharpStepCenter L M m0 : ℝ)
noncomputable def sharpStepLam0 (L M m0 : ℝ) : ℝ := deriv (gReal L) (sharpStepU0 L M m0)
noncomputable def sharpStepG1 (L M m0 : ℝ) (w : ℝ) : ℝ :=
  (GhatC L (sharpKOrder L m0) (sharpStepU0 L M m0) (w : ℂ)).re
noncomputable def sharpStepG2 (L M m0 : ℝ) (w : ℝ) : ℝ :=
  ((GhatC L (sharpKOrder L m0) (sharpStepU0 L M m0) (w : ℂ)) ^ 2).re
noncomputable def sharpStepNodes (L M m0 : ℝ) {n : ℕ} (xs : Fin n → ℕ) (r' : Fin n) : ℝ :=
  sharpStepLam0 L M m0 * (1 / (xs (Fin.rev r') : ℝ) - sharpStepU0 L M m0)

theorem sharpStepCenter_facts {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0) :
    m0 + sharpSubWidth (Real.log (t : ℝ)) M / 2 - 1 <
      (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) ∧
    (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) ≤
      m0 + sharpSubWidth (Real.log (t : ℝ)) M / 2 ∧
    Real.log (t : ℝ) < sharpStepLam0 (Real.log (t : ℝ)) M m0 ∧
    sharpStepLam0 (Real.log (t : ℝ)) M m0 < 2 * Real.log (t : ℝ) :=
  (sharpGenRegime_of_inRegime hreg).1.center_facts

theorem sharpStepU0_pos_le {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0) :
    0 < sharpStepU0 (Real.log (t : ℝ)) M m0 ∧
    sharpStepU0 (Real.log (t : ℝ)) M m0 ≤ 1 / 92 := by
  have h := (sharpGenRegime_of_inRegime hreg).1
  obtain ⟨hlo, hhi, -, -⟩ := sharpStepCenter_facts hreg
  have hx0 : (92 : ℝ) ≤ (sharpStepCenter (Real.log (t : ℝ)) M m0 : ℝ) := by
    linarith [h.m0_ge, (h.x0_facts hlo hhi).1]
  unfold sharpStepU0
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩

theorem sharpStepNodes_gap {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0)
    {n : ℕ} (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharpSubWidth (Real.log (t : ℝ)) M))
    {i j : Fin n} (hij : i < j) :
    Real.log (t : ℝ) / (5 * M ^ 2) ≤
      sharpStepNodes (Real.log (t : ℝ)) M m0 xs j -
        sharpStepNodes (Real.log (t : ℝ)) M m0 xs i := by
  obtain ⟨h, hMpos, -, -, hΔM, -⟩ := sharpGenRegime_of_inRegime hreg
  have hg := h.node_gap hMpos (by linarith [hreg.hm0M])
    (sharpStepCenter_facts hreg).2.2.1 (hxs (Fin.rev_lt_rev.mpr hij)) (hI _).1 (hI _).2
  unfold sharpStepNodes; linarith

theorem sharpStepNodes_strictMono {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0)
    {n : ℕ} (xs : Fin n → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) :
    StrictMono (sharpStepNodes (Real.log (t : ℝ)) M m0 xs) := fun _ _ hij => by
  obtain ⟨h, hMpos, -, -, -, -⟩ := sharpGenRegime_of_inRegime hreg
  have hpos : 0 < Real.log (t : ℝ) / (5 * M ^ 2) := div_pos h.L_pos (by positivity)
  linarith [sharpStepNodes_gap hreg xs hxs hI hij]

theorem abs_sharpStepNodes_le {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0)
    {n : ℕ} (xs : Fin n → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharpSubWidth (Real.log (t : ℝ)) M))
    (r' : Fin n) :
    |sharpStepNodes (Real.log (t : ℝ)) M m0 xs r'| ≤ 1 / 1000 * (Real.log (t : ℝ) / m0) := by
  have h := (sharpGenRegime_of_inRegime hreg).1
  obtain ⟨hlo, hhi, hlam, hlam2⟩ := sharpStepCenter_facts hreg
  exact h.node_abs (lt_trans h.L_pos hlam) hlam2.le hlo hhi (hI _).1 (hI _).2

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
  subst hm
  obtain ⟨hgen, hMpos, -, hΔ3, hΔM, hmm0⟩ := sharpGenRegime_of_inRegime hreg
  obtain ⟨hlo, hhi, -, -⟩ := hgen.center_facts
  obtain ⟨hx0m0, -, -⟩ := hgen.x0_facts hlo hhi
  have hΔm0 : sharpSubWidth (Real.log (t : ℝ)) M ≤ 6 / 10 ^ 5 * m0 := by linarith [hreg.hMm0]
  have hstepA := hgen.stepAExponent_lt_dn2 (M := M) (c := sharpCDisk) (γ := sharpGammaWidth)
    (B := 500000 / 60691) (t1 := 3 / 10 ^ 4) (t2 := 6 / 10 ^ 4) (margin := 1 / 100)
    hMpos hreg.hMm0 hΔ3 (by unfold sharpGammaWidth; norm_num) (by unfold sharpCDisk; norm_num)
    (by unfold sharpCDisk; norm_num) (by unfold sharpCDisk sharpEps; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi
    (by unfold sharpCDisk; linarith [hgen.m0_ge])
    (by unfold sharpCDisk; linarith [hgen.m0_ge])
    sharp_sa_kappa (by norm_num)
  exact hgen.stepAB_local_relation_dn2 (le_trans (by norm_num) hreg.ht) rfl
    (by unfold sharpCDisk; norm_num) (by unfold sharpCDisk; norm_num) hstepA xs ys hxs hsol hI

end SingmastersConjecture.Outer.SqrtLogBound
