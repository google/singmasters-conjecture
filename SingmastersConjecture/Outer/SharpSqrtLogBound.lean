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
public import SingmastersConjecture.Outer.SqrtLogBound.DyadicSum
public import SingmastersConjecture.Outer.SqrtLogBound.HermitePade
public import SingmastersConjecture.Outer.SqrtLogBound.LocalWronskian
public import SingmastersConjecture.Outer.SqrtLogBound.SharpStepAB

/-!
# Sharp Unconditional `N(t) ≤ 650 * √(log t)` Bound (Milestone 1)

This module proves `SingmastersConjecture.Outer.multiplicity_le_650_sqrt_log` (and corollary
`multiplicity_le_765_sqrt_log`) unconditionally without changing any theorem in `SqrtLogBound.lean`,
slashing the explicit unconditional constant `28,400` by over `43x`:

1. Combines `SharpStepAB.sharpStepAB_local_relation` with the parameterized `BernoulliCurve` bound
   (`localPerturb_bounds_gen` with `η = 97 / 100` and exact `1 / 2` FTC Taylor factor) and
   parameterized `HermitePade` stability (`wronskian_stability_dn2_gen` / `_dn1_gen` with
   `r1 = 9 / 4`, `r0 = 47 / 20`, `w_opt = 17 / 20`, `K_op = 520` / `230`) to prove
   `sharpSubintervalBoundProp_holds` down to `sharpCStar = 92`.
2. Covers `[C * √L, 32 L / (log L)^{4/3}]` with fine geometric shells of ratio `33 / 32`
   (`ρ = 1 / 32`) instead of dyadic blocks (`ratio = 2`), yielding `sharpTailCoeff 92 ≤ 232.5`
   and total multiplicity bound `N(t) ≤ 650 * √(log t)`.
-/

@[expose] public section

open Complex Metric

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 1: Solution Extraction and Local Step C Estimates -/

private lemma sharp_extract_subinterval_solutions {t : ℕ} {m0 Δ : ℝ} {N : ℕ} (ht : 2 ≤ t)
    (hcard : N ≤ {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard) :
    ∃ xs ys : Fin N → ℕ, StrictMono xs ∧
      (∀ r, (ys r, xs r) ∈ leftHalfSet t) ∧
      (∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + Δ)) := by
  let S : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}
  have hS_sub : S ⊆ leftHalfSet t := fun _ hp => hp.1
  have hS_fin : S.Finite := (leftHalfSet_finite ht).subset hS_sub
  let F : Finset (ℕ × ℕ) := hS_fin.toFinset
  let X : Finset ℕ := F.image Prod.snd
  have hinj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
    refine (injOn_snd_leftHalfSet ht).mono ?_
    intro p hp
    exact hS_sub (hS_fin.mem_toFinset.mp hp)
  have hX_card : X.card = S.ncard := by
    rw [Finset.card_image_of_injOn hinj, ← Set.ncard_eq_toFinset_card S hS_fin]
  have hN : N ≤ X.card := hX_card ▸ hcard
  let emb := X.orderEmbOfFin rfl
  let xs : Fin N → ℕ := fun r => emb (Fin.castLE hN r)
  have hxs_mono : StrictMono xs := fun _ _ hij => emb.strictMono (by simpa using hij)
  have hmem : ∀ r : Fin N, ∃ p ∈ F, p.2 = xs r := fun r =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem X rfl (Fin.castLE hN r))
  let ys : Fin N → ℕ := fun r => (Classical.choose (hmem r)).1
  refine ⟨xs, ys, hxs_mono, fun r => ?_, fun r => ?_⟩
  · obtain ⟨hpF, hp2⟩ := Classical.choose_spec (hmem r)
    have hpS : Classical.choose (hmem r) ∈ S := hS_fin.mem_toFinset.mp hpF
    have heq : (ys r, xs r) = Classical.choose (hmem r) := Prod.ext rfl hp2.symm
    rw [heq]
    exact hpS.1
  · obtain ⟨hpF, hp2⟩ := Classical.choose_spec (hmem r)
    have hpS : Classical.choose (hmem r) ∈ S := hS_fin.mem_toFinset.mp hpF
    rw [← hp2]
    exact ⟨hpS.2.1, hpS.2.2⟩

private lemma sharp_recenterU_stepNodes_mem_Icc {t : ℕ} {M m0 : ℝ}
    (hreg : InSharpSubintervalRegime t M m0) {n : ℕ} (xs : Fin n → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharpSubWidth (Real.log (t : ℝ)) M))
    (r : Fin n) :
    recenterU (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0)
        (sharpStepNodes (Real.log (t : ℝ)) M m0 xs r) ∈
      Set.Icc (1 / (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) (1 / m0) := by
  set L : ℝ := Real.log (t : ℝ)
  have hnum := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  have hm0_pos : 0 < m0 := hnum.m0_pos
  have hlam0_gt : L < sharpStepLam0 L M m0 := (sharpStepCenter_facts hreg).2.2.1
  have hlam0_ne : deriv (gReal L) (sharpStepU0 L M m0) ≠ 0 := by
    change sharpStepLam0 L M m0 ≠ 0
    linarith [hnum.L_pos]
  have heq : recenterU L (sharpStepU0 L M m0) (sharpStepNodes L M m0 xs r) =
      1 / (xs (Fin.rev r) : ℝ) := by
    unfold recenterU sharpStepNodes
    change sharpStepU0 L M m0 +
      deriv (gReal L) (sharpStepU0 L M m0) * (1 / (xs (Fin.rev r) : ℝ) - sharpStepU0 L M m0) /
        deriv (gReal L) (sharpStepU0 L M m0) = _
    field_simp [hlam0_ne]
    ring
  rw [heq]
  obtain ⟨hlo, hhi⟩ := hI (Fin.rev r)
  have hx_pos : 0 < (xs (Fin.rev r) : ℝ) := lt_of_lt_of_le hm0_pos hlo
  exact ⟨one_div_le_one_div_of_le hx_pos hhi, one_div_le_one_div_of_le hm0_pos hlo⟩

private lemma sharp_recenterU_mono_of_pos {L u0 w1 w2 : ℝ} (hlam : 0 < deriv (gReal L) u0)
    (hw : w1 ≤ w2) : recenterU L u0 w1 ≤ recenterU L u0 w2 := by
  unfold recenterU
  have hdiv : w1 / deriv (gReal L) u0 ≤ w2 / deriv (gReal L) u0 :=
    div_le_div_of_nonneg_right hw hlam.le
  linarith

private lemma sharp_stepU0_mem_Icc {t : ℕ} {M m0 : ℝ} (hreg : InSharpSubintervalRegime t M m0) :
    sharpStepU0 (Real.log (t : ℝ)) M m0 ∈
      Set.Icc (1 / (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) (1 / m0) := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := sharpSubWidth L M
  have hnum := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  have hm0_pos : 0 < m0 := hnum.m0_pos
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  obtain ⟨hx0_lo, hx0_hi, -, -⟩ := sharpStepCenter_facts hreg
  obtain ⟨hx0_ge_m0, -, -⟩ := hnum.x0_facts hx0_lo hx0_hi
  have hx0_pos : 0 < (sharpStepCenter L M m0 : ℝ) := lt_of_lt_of_le hm0_pos hx0_ge_m0
  have hx0_le : (sharpStepCenter L M m0 : ℝ) ≤ m0 + Δ := by linarith
  unfold sharpStepU0
  exact ⟨one_div_le_one_div_of_le hx0_pos hx0_le,
    one_div_le_one_div_of_le hm0_pos hx0_ge_m0⟩

private lemma sharp_local_alpha_ge_half {t : ℕ} {M m0 w : ℝ}
    (hreg : InSharpSubintervalRegime t M m0)
    (hu : recenterU (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) (1 / m0)) :
    1 / 2 ≤ recenterAlpha (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0) w := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := sharpSubWidth L M
  set u0 : ℝ := sharpStepU0 L M m0
  set u_star : ℝ := recenterU L u0 w
  have hnum := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  have hm0_ge : (10 : ℝ) ^ 73 ≤ m0 := hnum.m0_ge
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hL_pos : 0 < L := hnum.L_pos
  have hu_pos : 0 < u_star := lt_of_lt_of_le (by positivity) hu.1
  have hu_le1 : u_star ≤ 1 := hu.2.trans (by rw [div_le_one (by linarith)]; linarith)
  have hlam_star : L < deriv (gReal L) u_star := lt_deriv_gReal L hu_pos hu_le1
  obtain ⟨-, -, hlam0_gt, hlam0_lt⟩ := sharpStepCenter_facts hreg
  have hlam0_pos : 0 < deriv (gReal L) u0 := lt_trans hL_pos hlam0_gt
  have hlam0_lt' : deriv (gReal L) u0 < 2 * L := hlam0_lt
  unfold recenterAlpha
  rw [le_div_iff₀ hlam0_pos]
  linarith

private lemma sharp_abs_gReal_sub_le {t : ℕ} {M m0 w : ℝ}
    (hreg : InSharpSubintervalRegime t M m0)
    (hw_abs : |w| ≤ (1 / 1000 : ℝ) * (Real.log (t : ℝ) / m0))
    (hu : recenterU (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) (1 / m0)) :
    |gReal (Real.log (t : ℝ))
        (recenterU (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0) w) -
      gReal (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0)| ≤
      (1 / 500 : ℝ) * (Real.log (t : ℝ) / m0) := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := sharpSubWidth L M
  set u0 : ℝ := sharpStepU0 L M m0
  set u_star : ℝ := recenterU L u0 w
  have hnum := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  have hm0_ge : (10 : ℝ) ^ 73 ≤ m0 := hnum.m0_ge
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hΔ_le : Δ ≤ 6 / 10 ^ 5 * m0 := hnum.Δ_le_m0
  have hm0_le_L : (10 : ℝ) ^ 95 * m0 ≤ L := hnum.m0_le_L
  have hL_pos : 0 < L := hnum.L_pos
  have hu0_mem : u0 ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := sharp_stepU0_mem_Icc hreg
  have hconv : Convex ℝ (Set.Icc (1 / (m0 + Δ)) (1 / m0)) := convex_Icc _ _
  have hd_within : ∀ x ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0),
      HasDerivWithinAt (gReal L) (deriv (gReal L) x)
        (Set.Icc (1 / (m0 + Δ)) (1 / m0)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hd := hasDerivAt_gReal L hx_pos
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  have hd_bound : ∀ x ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0),
      ‖deriv (gReal L) x‖ ≤ 2 * L := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hx_le1 : x ≤ 1 := hx.2.trans (by rw [div_le_one (by linarith)]; linarith)
    have h2x : 2 / x ≤ L := by
      have h1x : 1 / x ≤ m0 + Δ := by
        have := one_div_le_one_div_of_le (by positivity) hx.1
        rwa [one_div_one_div] at this
      have h2x_eq : 2 / x = 2 * (1 / x) := by ring
      linarith
    have hlo : L < deriv (gReal L) x := lt_deriv_gReal L hx_pos hx_le1
    have hhi : deriv (gReal L) x < 2 * L := deriv_gReal_lt_two_mul hx_pos hx_le1 h2x
    rw [Real.norm_eq_abs, abs_of_pos (lt_trans hL_pos hlo)]
    exact hhi.le
  have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => hd_within x hx) hd_bound hu0_mem hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  obtain ⟨-, -, hlam0_gt, -⟩ := sharpStepCenter_facts hreg
  have hlam0_gt' : L < deriv (gReal L) u0 := hlam0_gt
  have hlam0_pos : 0 < deriv (gReal L) u0 := lt_trans hL_pos hlam0_gt'
  have hdiff : |u_star - u0| = |w| / deriv (gReal L) u0 := by
    have hsub : u_star - u0 = w / deriv (gReal L) u0 := by
      unfold u_star recenterU; ring
    rw [hsub, abs_div, abs_of_pos hlam0_pos]
  have hdiv_le : |w| / deriv (gReal L) u0 ≤ ((1 / 1000 : ℝ) * (L / m0)) / L := by
    calc |w| / deriv (gReal L) u0
        ≤ |w| / L := div_le_div_of_nonneg_left (abs_nonneg w) hL_pos hlam0_gt'.le
      _ ≤ ((1 / 1000 : ℝ) * (L / m0)) / L := div_le_div_of_nonneg_right hw_abs hL_pos.le
  calc |gReal L u_star - gReal L u0|
      ≤ (2 * L) * |u_star - u0| := hmv
    _ = (2 * L) * (|w| / deriv (gReal L) u0) := by rw [hdiff]
    _ ≤ (2 * L) * (((1 / 1000 : ℝ) * (L / m0)) / L) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = (1 / 500 : ℝ) * (L / m0) := by
        field_simp [hL_pos.ne']
        ring

private lemma sharp_local_perturb_ready {t : ℕ} {M m0 w : ℝ}
    (hreg : InSharpSubintervalRegime t M m0)
    (hu : recenterU (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) (1 / m0))
    {k : ℕ} (hk1 : 1 ≤ k) (hk_hi : k ≤ 3 * sharpMDeg (Real.log (t : ℝ)) m0 + 3) :
    let L := Real.log (t : ℝ)
    let K := sharpKOrder L m0
    let u_star := recenterU L (sharpStepU0 L M m0) w
    let ρ0 := (47 / 20 : ℝ) * (k : ℝ)
    0 < u_star ∧ u_star ≤ 1 / 92 ∧
      DifferentiableOn ℂ (localPerturb1 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
      DifferentiableOn ℂ (localPerturb2 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
        ‖localPerturb1 L K u_star ζ‖ ≤ (861 / 100 : ℝ) / (1 / u_star) ∧
        ‖localPerturb2 L K u_star ζ‖ ≤ (1803 / 100 : ℝ) / (1 / u_star) := by
  intro L K u_star ρ0
  set Δ : ℝ := sharpSubWidth L M
  set m : ℕ := sharpMDeg L m0
  set Λ : ℝ := L / m0
  have hnum := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  have hm0_pos : 0 < m0 := hnum.m0_pos
  have hm0_ge : (10 : ℝ) ^ 73 ≤ m0 := hnum.m0_ge
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hΔ_le : Δ ≤ 6 / 10 ^ 5 * m0 := hnum.Δ_le_m0
  have hL_pos : 0 < L := hnum.L_pos
  have hΛ_ge : (10 : ℝ) ^ 95 ≤ Λ := hnum.Λ_ge
  have hm0_le_L : (10 : ℝ) ^ 95 * m0 ≤ L := hnum.m0_le_L
  have hm_ge1 : 1 ≤ m := hnum.one_le_m
  have hK_ge : 200 * (m : ℝ) ≤ (K : ℝ) := hnum.K_ge
  have hK1 : 1 ≤ K := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have hKR : (1 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast hKR
  have hu_pos : 0 < u_star := lt_of_lt_of_le (by positivity) hu.1
  have hu_le92 : u_star ≤ 1 / 92 :=
    hu.2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set x_star : ℝ := 1 / u_star
  have hx_lo : m0 ≤ x_star := by
    have h := one_div_le_one_div_of_le hu_pos hu.2
    rwa [one_div_one_div] at h
  have hx_hi : x_star ≤ m0 + Δ := by
    have h := one_div_le_one_div_of_le (by positivity) hu.1
    rwa [one_div_one_div] at h
  have hx_pos : 0 < x_star := lt_of_lt_of_le hm0_pos hx_lo
  have hL_ratio : 200 ≤ L / x_star := by
    rw [le_div_iff₀ hx_pos]
    linarith
  have hρ0_pos : 0 < ρ0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    dsimp only [ρ0]
    positivity
  have hρ0_le : ρ0 ≤ (97 / 100 : ℝ) * u_star * deriv (gReal L) u_star := by
    have hu1 : u_star ≤ 1 := hu_le92.trans (by norm_num)
    have hlam_gt : L < deriv (gReal L) u_star := lt_deriv_gReal L hu_pos hu1
    have hu_lo : (10 ^ 5 / (10 ^ 5 + 6) : ℝ) * (1 / m0) ≤ u_star := by
      have h1 : m0 + Δ ≤ ((10 ^ 5 + 6) / 10 ^ 5 : ℝ) * m0 := by linarith
      have h2 : 1 / (((10 ^ 5 + 6) / 10 ^ 5 : ℝ) * m0) ≤ 1 / (m0 + Δ) :=
        one_div_le_one_div_of_le (by positivity) h1
      have h3 : (10 ^ 5 / (10 ^ 5 + 6) : ℝ) * (1 / m0) =
          1 / (((10 ^ 5 + 6) / 10 ^ 5 : ℝ) * m0) := by
        field_simp [hm0_pos.ne']
      exact (h3 ▸ h2).trans hu.1
    have hprod_lo : (97 / 100 : ℝ) * (10 ^ 5 / (10 ^ 5 + 6) : ℝ) * Λ ≤
        (97 / 100 : ℝ) * u_star * deriv (gReal L) u_star := by
      calc (97 / 100 : ℝ) * (10 ^ 5 / (10 ^ 5 + 6) : ℝ) * Λ
          = (97 / 100 : ℝ) * (((10 ^ 5 / (10 ^ 5 + 6) : ℝ) * (1 / m0)) * L) := by
            dsimp only [Λ]; ring
        _ ≤ (97 / 100 : ℝ) * (u_star * deriv (gReal L) u_star) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hu_lo hlam_gt.le hL_pos.le hu_pos.le) (by norm_num)
        _ = (97 / 100 : ℝ) * u_star * deriv (gReal L) u_star := by ring
    have hkR : (k : ℝ) ≤ 3 * (m : ℝ) + 3 := by exact_mod_cast hk_hi
    have hm_le : (m : ℝ) ≤ (137 / 1000 : ℝ) * Λ := hnum.hm_le
    have hρ0_mid : ρ0 ≤ (97 / 100 : ℝ) * (10 ^ 5 / (10 ^ 5 + 6) : ℝ) * Λ := by
      dsimp only [ρ0]
      nlinarith
    exact hρ0_mid.trans hprod_lo
  have hsmall : 16 * max ((1 / (1 - (97 / 100 : ℝ))) * x_star) (2 * (K : ℝ)) *
      Real.exp (-(1 - (97 / 100 : ℝ)) * (L / x_star)) ≤ 1 / 100 := by
    set L2 : ℝ := Real.log L
    have hLexp : L = Real.exp L2 := hnum.hLexp
    have hL2Λ : (10 : ℝ) ^ 22 * L2 ≤ Λ := hnum.hL2Λ
    have hK_le : (K : ℝ) ≤ Λ ^ 2 := hnum.K_le
    have h40x : (1 / (1 - (97 / 100 : ℝ))) * x_star ≤ Real.exp (Λ / 100) := by
      have h1 : (1 / (1 - (97 / 100 : ℝ))) * x_star ≤ L := by linarith
      have h2 : L ≤ Real.exp (Λ / 100) := by
        rw [hLexp]
        exact Real.exp_le_exp.mpr (by linarith)
      exact h1.trans h2
    have h2K : 2 * (K : ℝ) ≤ Real.exp (Λ / 100) := by
      have hpow := Real.pow_div_factorial_le_exp (Λ / 100) (by positivity) 3
      have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac] at hpow
      have halg : 2 * Λ ^ 2 ≤ (Λ / 100) ^ 3 / 6 := by nlinarith
      exact (by linarith : 2 * (K : ℝ) ≤ 2 * Λ ^ 2).trans (halg.trans hpow)
    have hmax : max ((1 / (1 - (97 / 100 : ℝ))) * x_star) (2 * (K : ℝ)) ≤
        Real.exp (Λ / 100) := max_le h40x h2K
    have hexp_decay : Real.exp (-(1 - (97 / 100 : ℝ)) * (L / x_star)) ≤
        Real.exp (-(3 / 200 : ℝ) * Λ) := by
      apply Real.exp_le_exp.mpr
      have hx2m0 : x_star ≤ 2 * m0 := by linarith
      have hdiv_ge : Λ / 2 ≤ L / x_star := by
        dsimp only [Λ]
        rw [div_div, mul_comm m0 2]
        exact div_le_div_of_nonneg_left hL_pos.le hx_pos hx2m0
      linarith
    have hexp12 : Real.exp (-12 : ℝ) ≤ 1 / 4096 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he12 : (4096 : ℝ) ≤ Real.exp 12 := by
        calc (4096 : ℝ) = 2 ^ 12 := by norm_num
          _ ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) he1 12
          _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by positivity) (by norm_num; exact he12)
    calc 16 * max ((1 / (1 - (97 / 100 : ℝ))) * x_star) (2 * (K : ℝ)) *
          Real.exp (-(1 - (97 / 100 : ℝ)) * (L / x_star))
        ≤ 16 * Real.exp (Λ / 100) * Real.exp (-(3 / 200 : ℝ) * Λ) := by
          have hm0' : 0 ≤ max ((1 / (1 - (97 / 100 : ℝ))) * x_star) (2 * (K : ℝ)) :=
            le_trans (by positivity) (le_max_left _ _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmax (by norm_num)) hexp_decay
            (Real.exp_pos _).le (by positivity)
      _ = 16 * Real.exp (-(1 / 200 : ℝ) * Λ) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ 16 * Real.exp (-12 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ ≤ 16 * (1 / 4096 : ℝ) := mul_le_mul_of_nonneg_left hexp12 (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  obtain ⟨hd1, hd2, -, -, hbd⟩ := localPerturb_bounds_gen (η := 97 / 100) (s_eta := 6 / 25)
    (x_min := 92) (C2 := 1681 / 100) (Rg_bd := 791 / 100) (p1_bd := 861 / 100)
    (p2_bd := 1803 / 100) hK1 hu_pos (by norm_num) hu_le92 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hL_ratio hρ0_pos hρ0_le hsmall
  exact ⟨hu_pos, hu_le92, hd1, hd2, hbd⟩

private lemma sharp_pow_pert_sub_one_le_half {L m0 x_star : ℝ} {m n : ℕ}
    (hm0_ge : (10 : ℝ) ^ 73 ≤ m0) (hx_lo : m0 ≤ x_star) (hL_sq : 92 ^ 2 * L ≤ m0 ^ 2)
    (hm_le : (m : ℝ) ≤ (137 / 1000 : ℝ) * (L / m0)) (hn : n ≤ 2 * m + 1) :
    (1 + (520 : ℝ) * ((1803 / 100 : ℝ) / x_star)) ^ n - 1 ≤ 1 / 2 := by
  have hm0_pos : 0 < m0 := by linarith
  have hx_pos : 0 < x_star := lt_of_lt_of_le hm0_pos hx_lo
  have hδ_le : (1803 / 100 : ℝ) / x_star ≤ (1803 / 100 : ℝ) / m0 :=
    div_le_div_of_nonneg_left (by norm_num) hm0_pos hx_lo
  have hbase : 1 + (520 : ℝ) * ((1803 / 100 : ℝ) / x_star) ≤ Real.exp (93756 / 10 / m0) := by
    calc 1 + (520 : ℝ) * ((1803 / 100 : ℝ) / x_star)
        ≤ 1 + (520 : ℝ) * ((1803 / 100 : ℝ) / m0) := by linarith
      _ = 93756 / 10 / m0 + 1 := by ring
      _ ≤ Real.exp (93756 / 10 / m0) := Real.add_one_le_exp _
  have hm_m0 : (m : ℝ) / m0 ≤ 162 / 10 ^ 7 := by
    rw [div_le_iff₀ hm0_pos]
    have h1 : (m : ℝ) * m0 ≤ (137 / 1000 : ℝ) * L := by
      have h := mul_le_mul_of_nonneg_right hm_le hm0_pos.le
      have hcancel : L / m0 * m0 = L := div_mul_cancel₀ L hm0_pos.ne'
      linarith
    have h2 : (137 / 1000 : ℝ) * L ≤ (162 / 10 ^ 7 : ℝ) * m0 ^ 2 := by nlinarith
    have h3 : (m : ℝ) * m0 ≤ (162 / 10 ^ 7 : ℝ) * m0 * m0 := by linarith
    exact le_of_mul_le_mul_right h3 hm0_pos
  have hpow : (1 + (520 : ℝ) * ((1803 / 100 : ℝ) / x_star)) ^ n ≤ Real.exp (1 / 3 : ℝ) := by
    calc (1 + (520 : ℝ) * ((1803 / 100 : ℝ) / x_star)) ^ n
        ≤ Real.exp (93756 / 10 / m0) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ = Real.exp ((n : ℝ) * (93756 / 10 / m0)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 3 : ℝ) := by
          apply Real.exp_le_exp.mpr
          have hnR : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hn
          have h1 : (n : ℝ) * (93756 / 10 / m0) ≤ (2 * (m : ℝ) + 1) * (93756 / 10 / m0) :=
            mul_le_mul_of_nonneg_right hnR (by positivity)
          have h2 : (2 * (m : ℝ) + 1) * (93756 / 10 / m0) =
              187512 / 10 * ((m : ℝ) / m0) + 93756 / 10 / m0 := by ring
          have h3 : 93756 / 10 / m0 ≤ 1 / 10 ^ 5 := by
            rw [div_le_iff₀ hm0_pos]
            linarith
          linarith
  have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hcube : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by
      have heq : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      linarith [Real.exp_one_lt_d9]
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
    linarith
  linarith

private lemma sharp_curveG_node_bounds {t : ℕ} {M m0 w : ℝ}
    (hreg : InSharpSubintervalRegime t M m0)
    (hw_abs : |w| ≤ (1 / 1000 : ℝ) * (Real.log (t : ℝ) / m0))
    (hu : recenterU (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) (1 / m0)) :
    |curveG1 (Real.log (t : ℝ)) (sharpKOrder (Real.log (t : ℝ)) m0)
        (sharpStepU0 (Real.log (t : ℝ)) M m0) w| ≤
      4 * Real.exp ((1 / 500 : ℝ) * (Real.log (t : ℝ) / m0)) ∧
    |curveG2 (Real.log (t : ℝ)) (sharpKOrder (Real.log (t : ℝ)) m0)
        (sharpStepU0 (Real.log (t : ℝ)) M m0) w| ≤
      4 * Real.exp ((1 / 250 : ℝ) * (Real.log (t : ℝ) / m0)) := by
  set L : ℝ := Real.log (t : ℝ)
  set K : ℕ := sharpKOrder L m0
  set u0 : ℝ := sharpStepU0 L M m0
  set u_star : ℝ := recenterU L u0 w
  have hnum := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  have hm0_ge : (10 : ℝ) ^ 73 ≤ m0 := hnum.m0_ge
  have hL_pos : 0 < L := hnum.L_pos
  have hu0_pos : 0 < u0 := (sharpStepU0_pos_le hreg).1
  have hlam0_pos : 0 < deriv (gReal L) u0 :=
    lt_trans hL_pos (sharpStepCenter_facts hreg).2.2.1
  obtain ⟨hu_pos, hu92, -, -, hbd⟩ :=
    sharp_local_perturb_ready hreg hu (k := 1) le_rfl (by omega)
  have hlam_star_pos : 0 < deriv (gReal L) u_star :=
    lt_trans hL_pos (lt_deriv_gReal L hu_pos (hu92.trans (by norm_num)))
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) ((47 / 20 : ℝ) * ((1 : ℕ) : ℝ)) :=
    mem_closedBall_self (by positivity)
  obtain ⟨hΦ1, hΦ2⟩ := hbd 0 h0_mem
  have hx_lo : m0 ≤ 1 / u_star := by
    have h := one_div_le_one_div_of_le hu_pos hu.2
    rwa [one_div_one_div] at h
  have h861 : (861 / 100 : ℝ) / (1 / u_star) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1803 : (1803 / 100 : ℝ) / (1 / u_star) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hG1_0 : |curveG1 L K u_star 0| ≤ 2 := by
    unfold curveG1
    rw [Complex.ofReal_zero, GhatC_eq_exp_mul, Complex.exp_zero, one_mul]
    calc |(1 + localPerturb1 L K u_star 0).re|
        ≤ ‖(1 : ℂ) + localPerturb1 L K u_star 0‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(1 : ℂ)‖ + ‖localPerturb1 L K u_star 0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp only [norm_one]; linarith [hΦ1.trans h861]
      _ = 2 := by norm_num
  have hG2_0 : |curveG2 L K u_star 0| ≤ 2 := by
    unfold curveG2
    rw [Complex.ofReal_zero, GhatC_sq_eq_exp_mul, mul_zero, Complex.exp_zero, one_mul]
    calc |(1 + localPerturb2 L K u_star 0).re|
        ≤ ‖(1 : ℂ) + localPerturb2 L K u_star 0‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(1 : ℂ)‖ + ‖localPerturb2 L K u_star 0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp only [norm_one]; linarith [hΦ2.trans h1803]
      _ = 2 := by norm_num
  have hβ_pos : 0 < recenterBeta L u0 w := Real.exp_pos _
  have hβ_hi : recenterBeta L u0 w ≤ Real.exp ((1 / 500 : ℝ) * (L / m0)) := by
    unfold recenterBeta
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (sharp_abs_gReal_sub_le hreg hw_abs hu))
  have hβ2_hi : recenterBeta L u0 w ^ 2 ≤ Real.exp ((1 / 250 : ℝ) * (L / m0)) := by
    calc recenterBeta L u0 w ^ 2
        ≤ Real.exp ((1 / 500 : ℝ) * (L / m0)) ^ 2 := pow_le_pow_left₀ hβ_pos.le hβ_hi 2
      _ = Real.exp (2 * ((1 / 500 : ℝ) * (L / m0))) := (Real.exp_nat_mul _ 2).symm
      _ = Real.exp ((1 / 250 : ℝ) * (L / m0)) := by congr 1; ring
  have he1 : curveG1 L K u0 w = recenterBeta L u0 w * curveG1 L K u_star 0 := by
    simpa [u_star] using curveG1_recenter L K hu0_pos hlam0_pos hu_pos hlam_star_pos 0
  have he2 : curveG2 L K u0 w = recenterBeta L u0 w ^ 2 * curveG2 L K u_star 0 := by
    simpa [u_star] using curveG2_recenter L K hu0_pos hlam0_pos hu_pos hlam_star_pos 0
  rw [he1, he2, abs_mul, abs_mul, abs_of_pos hβ_pos, abs_of_pos (sq_pos_of_pos hβ_pos)]
  refine ⟨?_, ?_⟩
  · calc recenterBeta L u0 w * |curveG1 L K u_star 0|
        ≤ Real.exp ((1 / 500 : ℝ) * (L / m0)) * 2 :=
          mul_le_mul hβ_hi hG1_0 (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ 4 * Real.exp ((1 / 500 : ℝ) * (L / m0)) := by
          linarith [Real.exp_pos ((1 / 500 : ℝ) * (L / m0))]
  · calc recenterBeta L u0 w ^ 2 * |curveG2 L K u_star 0|
        ≤ Real.exp ((1 / 250 : ℝ) * (L / m0)) * 2 :=
          mul_le_mul hβ2_hi hG2_0 (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ 4 * Real.exp ((1 / 250 : ℝ) * (L / m0)) := by
          linarith [Real.exp_pos ((1 / 250 : ℝ) * (L / m0))]

private lemma sharp_local_wronskian_ratio_dn1 {t : ℕ} {M m0 w : ℝ}
    (hreg : InSharpSubintervalRegime t M m0)
    (hu : recenterU (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) (1 / m0))
    {ak bk : ℕ} (hbk1 : 1 ≤ bk) (hbk_ak : bk ≤ ak)
    (hsum : ak + bk ≤ 3 * sharpMDeg (Real.log (t : ℝ)) m0 + 3)
    (hbk_m : bk ≤ 2 * sharpMDeg (Real.log (t : ℝ)) m0 + 1) :
    let L := Real.log (t : ℝ)
    let K := sharpKOrder L m0
    let u_star := recenterU L (sharpStepU0 L M m0) w
    1 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 ≤
      realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 ∧
    realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 ≤
      3 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 := by
  intro L K u_star
  have hnum := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  obtain ⟨hu_pos, -, hd1, -, hbd⟩ :=
    sharp_local_perturb_ready hreg hu (by omega : 1 ≤ ak + bk) hsum
  set x_star : ℝ := 1 / u_star
  have hx_lo : m0 ≤ x_star := by
    have h := one_div_le_one_div_of_le hu_pos hu.2
    rwa [one_div_one_div] at h
  have hstab := wronskian_stability_dn1_gen hbk1 hbk_ak (9 / 4) (47 / 20) 230
    (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (localPerturb1 L K u_star) (δ := (861 / 100 : ℝ) / x_star) (by positivity) hd1
    (fun z hz => (hbd z hz).1)
  have hW_eq : complexWronskian (ak + bk)
      (hpSystem1 ak bk (fun z => Complex.exp z * (1 + localPerturb1 L K u_star z))) 0 =
      ((realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 : ℝ) : ℂ) :=
    realWronskian_GhatC_eq_complex_det_dn1 L K hu_pos ak bk
  have hE_eq : complexWronskian (ak + bk) (hpSystem1 ak bk Complex.exp) 0 =
      ((realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 : ℝ) : ℂ) :=
    realWronskian_realExpSystem1_eq_complex_det ak bk
  rw [hW_eq, hE_eq] at hstab
  have hE_pos : 0 < realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 := by
    rw [realSystem1_eq_realSystem2_zero ak bk Real.exp (fun z => Real.exp (2 * z))]
    change 0 < realWronskian (ak + bk + 0) (realExpSystem2 ak bk 0) 0
    rw [realWronskian_realExpSystem2]
    positivity
  have hx_pos : 0 < x_star := lt_of_lt_of_le hnum.m0_pos hx_lo
  have hδ_pow : (1 + (230 : ℝ) * ((861 / 100 : ℝ) / x_star)) ^ bk - 1 ≤ 1 / 2 := by
    have hle : (1 + (230 : ℝ) * ((861 / 100 : ℝ) / x_star)) ^ bk ≤
        (1 + (520 : ℝ) * ((1803 / 100 : ℝ) / x_star)) ^ bk := by
      refine pow_le_pow_left₀ (by positivity) ?_ bk
      have hdiv : (861 / 100 : ℝ) / x_star ≤ (1803 / 100 : ℝ) / x_star :=
        div_le_div_of_nonneg_right (by norm_num) hx_pos.le
      have hnn : (0 : ℝ) ≤ (861 / 100 : ℝ) / x_star := by positivity
      linarith
    have hhalf := sharp_pow_pert_sub_one_le_half hnum.m0_ge hx_lo hnum.L_le_m0_sq
      hnum.hm_le hbk_m
    linarith
  exact real_ratio_of_complex_norm_sub_one_le hE_pos hδ_pow hstab

private lemma sharp_local_wronskian_ratio_dn2 {t : ℕ} {M m0 w : ℝ}
    (hreg : InSharpSubintervalRegime t M m0)
    (hu : recenterU (Real.log (t : ℝ)) (sharpStepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + sharpSubWidth (Real.log (t : ℝ)) M)) (1 / m0))
    {ak bk ck : ℕ} (hck1 : 1 ≤ ck) (hck_bk : ck ≤ bk) (hbk_ak : bk ≤ ak)
    (hsum : ak + bk + ck ≤ 3 * sharpMDeg (Real.log (t : ℝ)) m0 + 3)
    (hbc_m : bk + ck ≤ 2 * sharpMDeg (Real.log (t : ℝ)) m0 + 1) :
    let L := Real.log (t : ℝ)
    let K := sharpKOrder L m0
    let u_star := recenterU L (sharpStepU0 L M m0) w
    1 / 2 * realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 ≤
      realWronskian (ak + bk + ck)
        (realSystem2 ak bk ck (curveG1 L K u_star) (curveG2 L K u_star)) 0 ∧
    realWronskian (ak + bk + ck)
        (realSystem2 ak bk ck (curveG1 L K u_star) (curveG2 L K u_star)) 0 ≤
      3 / 2 * realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 := by
  intro L K u_star
  have hnum := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  obtain ⟨hu_pos, -, hd1, hd2, hbd⟩ :=
    sharp_local_perturb_ready hreg hu (by omega : 1 ≤ ak + bk + ck) hsum
  set x_star : ℝ := 1 / u_star
  have hx_lo : m0 ≤ x_star := by
    have h := one_div_le_one_div_of_le hu_pos hu.2
    rwa [one_div_one_div] at h
  have hstab := wronskian_stability_dn2_gen hck1 hck_bk hbk_ak
    (9 / 4) (47 / 20) (17 / 20) 520
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (localPerturb1 L K u_star) (localPerturb2 L K u_star)
    (δ := (1803 / 100 : ℝ) / x_star) (by positivity) hd1 hd2
    (fun z hz => (hbd z hz).1.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun z hz => (hbd z hz).2)
  have hW_eq : complexWronskian (ak + bk + ck)
      (hpSystem2 ak bk ck
        (fun z => Complex.exp z * (1 + localPerturb1 L K u_star z))
        (fun z => Complex.exp (2 * z) * (1 + localPerturb2 L K u_star z))) 0 =
      ((realWronskian (ak + bk + ck)
        (realSystem2 ak bk ck (curveG1 L K u_star) (curveG2 L K u_star)) 0 : ℝ) : ℂ) :=
    realWronskian_GhatC_eq_complex_det_dn2 L K hu_pos ak bk ck
  have hE_eq : complexWronskian (ak + bk + ck)
      (hpSystem2 ak bk ck Complex.exp (fun z => Complex.exp (2 * z))) 0 =
      ((realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 : ℝ) : ℂ) :=
    realWronskian_realExpSystem2_eq_complex_det ak bk ck
  rw [hW_eq, hE_eq] at hstab
  have hE_pos : 0 < realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 := by
    rw [realWronskian_realExpSystem2]
    positivity
  have hδ_pow : (1 + (520 : ℝ) * ((1803 / 100 : ℝ) / x_star)) ^ (bk + ck) - 1 ≤ 1 / 2 :=
    sharp_pow_pert_sub_one_le_half hnum.m0_ge hx_lo hnum.L_le_m0_sq hnum.hm_le hbc_m
  exact real_ratio_of_complex_norm_sub_one_le hE_pos hδ_pow hstab

/-! ## Section 2: Sharp Subinterval Bound (`C_* = 92`) -/

/-- Sharp unconditional single-subinterval bound: for `92 √L ≤ M ≤ m0 ≤ 2M` and
`m0 ≤ 32 L / (log L)^(4/3)`, every subinterval `[m0, m0 + sharpSubWidth L M]` has at most
`3 ⌊(137 / 1000) L / m0⌋ + 2` left-half solutions. -/
theorem sharpSubintervalBoundProp_holds :
    ∃ L3_min : ℝ, ∀ {t : ℕ}, 16 ≤ t →
      L3_min ≤ Real.log (Real.log (Real.log (t : ℝ))) →
      ∀ {M m0 : ℝ},
        92 * Real.sqrt (Real.log (t : ℝ)) ≤ M →
        M ≤ m0 → m0 ≤ 2 * M →
        m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) →
        ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ m0 + (1201 / 1000000 : ℝ) * M ^ ((1 : ℝ) / 3) *
            (Real.log (t : ℝ)) ^ ((1 : ℝ) / 3)}.ncard : ℝ) ≤
          3 * (Nat.floor ((137 / 1000 : ℝ) * Real.log (t : ℝ) / m0) : ℝ) + 2 := by
  refine ⟨10 ^ 8, fun {t} ht hL3 {M m0} hM hMm0 hm0M hm0 => ?_⟩
  have hreg : InSharpSubintervalRegime t M m0 := ⟨ht, hL3, hM, hMm0, hm0M, hm0⟩
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := sharpSubWidth L M
  set m : ℕ := sharpMDeg L m0
  set K : ℕ := sharpKOrder L m0
  set u0 : ℝ := sharpStepU0 L M m0
  let S : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}
  change (S.ncard : ℝ) ≤ 3 * (m : ℝ) + 2
  by_contra hgt
  push Not at hgt
  have hcard : 3 * m + 3 ≤ S.ncard := by
    have hlt_nat : 3 * m + 2 < S.ncard := by exact_mod_cast hgt
    omega
  obtain ⟨xs, ys, hxs_mono, hsol, hI⟩ :=
    sharp_extract_subinterval_solutions (by omega : 2 ≤ t) hcard
  have hnum := sharpRegimeNum_of_inSharpSubintervalRegime hreg
  have hm100 : 100 ≤ m := by
    have hm_ge := hnum.m_ge
    have : (100 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hu0_pos, _⟩ := sharpStepU0_pos_le hreg
  have hu0_le100 : u0 ≤ 1 / 100 := by
    obtain ⟨hlo, hhi, -, -⟩ := sharpStepCenter_facts hreg
    obtain ⟨hx0_ge, -, -⟩ := hnum.x0_facts hlo hhi
    have hm0_ge := hnum.m0_ge
    have hx0_pos : 0 < (sharpStepCenter L M m0 : ℝ) := by linarith
    unfold u0 sharpStepU0
    rw [div_le_div_iff₀ hx0_pos (by norm_num)]
    linarith
  have hM_gt1 : 1 < M := by
    have hm0_ge := hnum.m0_ge
    linarith [hreg.hm0M]
  have hL_ge20 : (10 : ℝ) ^ 20 ≤ L := by
    have h := hnum.L_ge
    linarith
  have hΛL2 : (10 : ℝ) ^ 20 * Real.log L ≤ L / m0 := by
    rw [hnum.log_L]
    have hL2 := hnum.hL2
    have h := hnum.hL2Λ
    linarith
  have hmΛ : (m : ℝ) ≤ L / m0 := by
    have h := hnum.hm_le
    have hΛ_ge := hnum.Λ_ge
    unfold sharpEps at h
    linarith
  have hm0L : m0 ≤ L := by
    have hm0_pos := hnum.m0_pos
    have h := hnum.m0_le_L
    linarith
  have hlam0_pos : 0 < deriv (gReal L) u0 :=
    lt_trans hnum.L_pos (sharpStepCenter_facts hreg).2.2.1
  rcases sharpStepAB_local_relation hreg rfl xs ys hxs_mono hsol hI with
    ⟨d, hd_lo, hd_res⟩ | ⟨d, hd_lo, hd_res⟩
  · let idx : Fin (m + 2 + (m + 1) + m) → Fin (3 * m + 3) := Fin.cast (by omega)
    let ws : Fin (m + 2 + (m + 1) + m) → ℝ := fun r => sharpStepNodes L M m0 xs (idx r)
    have hidx_mono : StrictMono idx := fun _ _ hij => hij
    have hws_mono : StrictMono ws :=
      (sharpStepNodes_strictMono hreg xs hxs_mono hI).comp hidx_mono
    have hws_gap : ∀ i j, i < j → L / (5 * M ^ 2) ≤ ws j - ws i := fun i j hij =>
      sharpStepNodes_gap hreg xs hxs_mono hI (hidx_mono hij)
    have hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0) := fun r =>
      abs_sharpStepNodes_le hreg xs hI (idx r)
    let last2 : Fin (m + 2 + (m + 1) + m) := ⟨m + 2 + (m + 1) + m - 1, by omega⟩
    have hw_Icc : ∀ w ∈ Set.Icc (ws 0) (ws last2),
        |w| ≤ (1 / 1000 : ℝ) * (L / m0) ∧
          recenterU L u0 w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := by
      intro w ⟨hw0, hwl⟩
      have habs0 := abs_le.mp (hws_abs 0)
      have habsl := abs_le.mp (hws_abs last2)
      have hw_abs : |w| ≤ (1 / 1000 : ℝ) * (L / m0) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hu0_node := sharp_recenterU_stepNodes_mem_Icc hreg xs hI (idx 0)
      have hul_node := sharp_recenterU_stepNodes_mem_Icc hreg xs hI (idx last2)
      exact ⟨hw_abs,
        ⟨hu0_node.1.trans (sharp_recenterU_mono_of_pos hlam0_pos hw0),
          (sharp_recenterU_mono_of_pos hlam0_pos hwl).trans hul_node.2⟩⟩
    refine false_of_local_wronskian_ratio_dn2 hm100 hu0_pos hu0_le100 hM_gt1
      hL_ge20 hΛL2 hmΛ hMm0 hm0L ws hws_mono hws_gap hws_abs
      (fun w hw => lt_of_lt_of_le (by have := hnum.m0_pos; have := hnum.hΔpos; positivity)
        (hw_Icc w hw).2.1)
      (fun w hw => sharp_local_alpha_ge_half hreg (hw_Icc w hw).2)
      (fun w hw => by
        unfold recenterBeta
        apply Real.exp_le_exp.mpr
        have habs := abs_le.mp (sharp_abs_gReal_sub_le hreg (hw_Icc w hw).1 (hw_Icc w hw).2)
        linarith)
      (fun r => (sharp_curveG_node_bounds hreg (hws_abs r)
        (sharp_recenterU_stepNodes_mem_Icc hreg xs hI (idx r))).1)
      (fun r => (sharp_curveG_node_bounds hreg (hws_abs r)
        (sharp_recenterU_stepNodes_mem_Icc hreg xs hI (idx r))).2)
      (fun w hw k hk hk1 => ?_) d hd_lo hd_res
    intro ak bk ck
    by_cases hk_a : k ≤ m + 2
    · have hbk0 : bk = 0 := by dsimp [bk]; omega
      have hck0 : ck = 0 := by dsimp [ck]; omega
      rw [hbk0, hck0]
      have hsys : realSystem2 ak 0 0 (curveG1 L K (recenterU L u0 w))
          (curveG2 L K (recenterU L u0 w)) = realExpSystem2 ak 0 0 :=
        realSystem2_zero_zero ak _ _ _ _
      rw [hsys]
      have hE_pos : 0 < realWronskian (ak + 0 + 0) (realExpSystem2 ak 0 0) 0 := by
        rw [realWronskian_realExpSystem2]; positivity
      exact ⟨by linarith, by linarith⟩
    · by_cases hk_ab : k ≤ (m + 2) + (m + 1)
      · have hak : ak = m + 2 := by dsimp [ak]; omega
        have hbk1 : 1 ≤ bk := by dsimp [bk]; omega
        have hbk_ak : bk ≤ ak := by dsimp [ak, bk]; omega
        have hck0 : ck = 0 := by dsimp [ck]; omega
        rw [hck0]
        have hsysG : realSystem2 ak bk 0 (curveG1 L K (recenterU L u0 w))
            (curveG2 L K (recenterU L u0 w)) =
            realSystem1 ak bk (curveG1 L K (recenterU L u0 w)) :=
          (realSystem1_eq_realSystem2_zero ak bk _ _).symm
        have hsysE : realExpSystem2 ak bk 0 = realSystem1 ak bk Real.exp :=
          (realSystem1_eq_realSystem2_zero ak bk _ _).symm
        change 1 / 2 * realWronskian (ak + bk) (realExpSystem2 ak bk 0) 0 ≤
            realWronskian (ak + bk)
              (realSystem2 ak bk 0 (curveG1 L K (recenterU L u0 w))
                (curveG2 L K (recenterU L u0 w))) 0 ∧
          realWronskian (ak + bk)
              (realSystem2 ak bk 0 (curveG1 L K (recenterU L u0 w))
                (curveG2 L K (recenterU L u0 w))) 0 ≤
            3 / 2 * realWronskian (ak + bk) (realExpSystem2 ak bk 0) 0
        rw [hsysG, hsysE]
        exact sharp_local_wronskian_ratio_dn1 hreg (hw_Icc w hw).2 hbk1 hbk_ak
          (show ak + bk ≤ 3 * m + 3 by dsimp [ak, bk]; omega)
          (show bk ≤ 2 * m + 1 by dsimp [bk]; omega)
      · have hak : ak = m + 2 := by dsimp [ak]; omega
        have hbk : bk = m + 1 := by dsimp [bk]; omega
        have hck1 : 1 ≤ ck := by dsimp [ck]; omega
        have hck_bk : ck ≤ bk := by dsimp [bk, ck]; omega
        have hbk_ak : bk ≤ ak := by omega
        exact sharp_local_wronskian_ratio_dn2 hreg (hw_Icc w hw).2 hck1 hck_bk hbk_ak
          (show ak + bk + ck ≤ 3 * m + 3 by dsimp [ak, bk, ck]; omega)
          (show bk + ck ≤ 2 * m + 1 by dsimp [bk, ck]; omega)
  · let idx : Fin (m + 1 + m) → Fin (3 * m + 3) := Fin.castLE (by omega)
    let ws : Fin (m + 1 + m) → ℝ := fun r => sharpStepNodes L M m0 xs (idx r)
    have hidx_mono : StrictMono idx := fun _ _ hij => hij
    have hws_mono : StrictMono ws :=
      (sharpStepNodes_strictMono hreg xs hxs_mono hI).comp hidx_mono
    have hws_gap : ∀ i j, i < j → L / (5 * M ^ 2) ≤ ws j - ws i := fun i j hij =>
      sharpStepNodes_gap hreg xs hxs_mono hI (hidx_mono hij)
    have hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0) := fun r =>
      abs_sharpStepNodes_le hreg xs hI (idx r)
    let last1 : Fin (m + 1 + m) := ⟨m + 1 + m - 1, by omega⟩
    have hw_Icc : ∀ w ∈ Set.Icc (ws 0) (ws last1),
        |w| ≤ (1 / 1000 : ℝ) * (L / m0) ∧
          recenterU L u0 w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := by
      intro w ⟨hw0, hwl⟩
      have habs0 := abs_le.mp (hws_abs 0)
      have habsl := abs_le.mp (hws_abs last1)
      have hw_abs : |w| ≤ (1 / 1000 : ℝ) * (L / m0) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hu0_node := sharp_recenterU_stepNodes_mem_Icc hreg xs hI (idx 0)
      have hul_node := sharp_recenterU_stepNodes_mem_Icc hreg xs hI (idx last1)
      exact ⟨hw_abs,
        ⟨hu0_node.1.trans (sharp_recenterU_mono_of_pos hlam0_pos hw0),
          (sharp_recenterU_mono_of_pos hlam0_pos hwl).trans hul_node.2⟩⟩
    refine false_of_local_wronskian_ratio_dn1 hm100 hu0_pos hu0_le100 hM_gt1
      hL_ge20 hΛL2 hmΛ hMm0 hm0L ws hws_mono hws_gap hws_abs
      (fun w hw => lt_of_lt_of_le (by have := hnum.m0_pos; have := hnum.hΔpos; positivity)
        (hw_Icc w hw).2.1)
      (fun w hw => sharp_local_alpha_ge_half hreg (hw_Icc w hw).2)
      (fun w hw => by
        unfold recenterBeta
        apply Real.exp_le_exp.mpr
        have habs := abs_le.mp (sharp_abs_gReal_sub_le hreg (hw_Icc w hw).1 (hw_Icc w hw).2)
        linarith)
      (fun r => (sharp_curveG_node_bounds hreg (hws_abs r)
        (sharp_recenterU_stepNodes_mem_Icc hreg xs hI (idx r))).1)
      (fun w hw k hk hk1 => ?_) d hd_lo hd_res
    intro ak bk
    by_cases hk_a : k ≤ m + 1
    · have hbk0 : bk = 0 := by dsimp [bk]; omega
      rw [hbk0]
      have hsys : realSystem1 ak 0 (curveG1 L K (recenterU L u0 w)) =
          realSystem1 ak 0 Real.exp :=
        realSystem1_zero ak _ _
      rw [hsys]
      have hE_pos : 0 < realWronskian (ak + 0) (realSystem1 ak 0 Real.exp) 0 := by
        rw [realSystem1_eq_realSystem2_zero ak 0 Real.exp (fun z => Real.exp (2 * z))]
        change 0 < realWronskian (ak + 0 + 0) (realExpSystem2 ak 0 0) 0
        rw [realWronskian_realExpSystem2]; positivity
      exact ⟨by linarith, by linarith⟩
    · have hbk1 : 1 ≤ bk := by dsimp [bk]; omega
      have hbk_ak : bk ≤ ak := by dsimp [ak, bk]; omega
      exact sharp_local_wronskian_ratio_dn1 hreg (hw_Icc w hw).2 hbk1 hbk_ak
        (show ak + bk ≤ 3 * m + 3 by dsimp [ak, bk]; omega)
        (show bk ≤ 2 * m + 1 by dsimp [bk]; omega)

/-! ## Section 3: Geometric-Shell Tail Coefficient and Summation (`ρ = 1 / 32`) -/

/-- Geometric-shell tail coefficient at threshold `C` for ratio `33 / 32`. -/
noncomputable def sharpTailCoeff (C : ℝ) : ℝ :=
  3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
      (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) * C ^ (-(1 : ℝ) / 3) +
    3 * (137 / 1000 : ℝ) * 33 / C

private lemma sharp_q_rpow_lt : (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) ≤ 9898 / 10000 := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma sharp_92_rpow_third : (4514 / 1000 : ℝ) ≤ (92 : ℝ) ^ ((1 : ℝ) / 3) := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast ((92 : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `sharpTailCoeff 92 ≤ 232.5`. -/
theorem sharpTailCoeff_92_le : sharpTailCoeff 92 ≤ 2325 / 10 := by
  have h1 : (92 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1000 / 4514 := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
    calc ((92 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ≤ (4514 / 1000 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) sharp_92_rpow_third
      _ = 1000 / 4514 := by norm_num
  have hq : 0 < 1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) := by linarith [sharp_q_rpow_lt]
  have h2 : (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ≤ (1 - 9898 / 10000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [sharp_q_rpow_lt])
  have hc_pos : (0 : ℝ) ≤ 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) := by
    norm_num
  have hm1 : 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
      (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) ≤
      3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
        (1 - 9898 / 10000 : ℝ) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h2 hc_pos
  have hmain : 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
      (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) * (92 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
        (1 - 9898 / 10000 : ℝ) * (1000 / 4514 : ℝ) :=
    mul_le_mul hm1 h1 (by positivity) (by norm_num)
  unfold sharpTailCoeff
  linarith

private lemma sharp_tiling {t : ℕ} (ht : 2 ≤ t) {a top Δ K : ℝ} (hΔ : 0 < Δ) (hK : 0 ≤ K)
    (hat : a ≤ top)
    (hpiece : ∀ m0 : ℝ, a ≤ m0 → m0 ≤ top →
      ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard : ℝ) ≤ K) :
    ({p ∈ leftHalfSet t | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ top}.ncard : ℝ) ≤
      ((top - a) / Δ + 1) * K := by
  have hnn : 0 ≤ (top - a) / Δ := div_nonneg (sub_nonneg.mpr hat) hΔ.le
  set q : ℕ := Nat.floor ((top - a) / Δ) + 1 with hq
  have hq_le : (q : ℝ) ≤ (top - a) / Δ + 1 := by
    rw [hq]; push_cast; linarith [Nat.floor_le hnn]
  let piece : ℕ → Set (ℕ × ℕ) := fun i =>
    {p ∈ leftHalfSet t | a + (i : ℝ) * Δ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ a + (i : ℝ) * Δ + Δ}
  have hcover : {p ∈ leftHalfSet t | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ top} ⊆
      ⋃ i ∈ Finset.range q, piece i := by
    rintro p ⟨hp, hpa, hpt⟩
    have hpnn : 0 ≤ ((p.2 : ℝ) - a) / Δ := div_nonneg (by linarith) hΔ.le
    have hi_lt : Nat.floor (((p.2 : ℝ) - a) / Δ) < q := by
      have h1 : Nat.floor (((p.2 : ℝ) - a) / Δ) ≤ Nat.floor ((top - a) / Δ) :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hΔ.le)
      omega
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr hi_lt, hp, ?_, ?_⟩
    · have h1 : (Nat.floor (((p.2 : ℝ) - a) / Δ) : ℝ) ≤ ((p.2 : ℝ) - a) / Δ :=
        Nat.floor_le hpnn
      have h2 := (le_div_iff₀ hΔ).mp h1
      linarith
    · have h1 : ((p.2 : ℝ) - a) / Δ < (Nat.floor (((p.2 : ℝ) - a) / Δ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hΔ).mp h1
      linarith
  have hpiece_le : ∀ i ∈ Finset.range q, ((piece i).ncard : ℝ) ≤ K := by
    intro i hi
    have hi' : i ≤ Nat.floor ((top - a) / Δ) := by
      have := Finset.mem_range.mp hi; omega
    apply hpiece
    · have : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ.le; linarith
    · have h1 : (i : ℝ) ≤ (top - a) / Δ := (Nat.cast_le.mpr hi').trans (Nat.floor_le hnn)
      have h2 := (le_div_iff₀ hΔ).mp h1; linarith
  have hfinU : (⋃ i ∈ Finset.range q, piece i).Finite :=
    (leftHalfSet_finite ht).subset (Set.iUnion₂_subset fun _ _ _ hp => hp.1)
  have h1 := Set.ncard_le_ncard hcover hfinU
  have h2 := Finset.set_ncard_biUnion_le (Finset.range q) piece
  have h3 : ({p ∈ leftHalfSet t | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ top}.ncard : ℝ) ≤
      ∑ i ∈ Finset.range q, ((piece i).ncard : ℝ) := by exact_mod_cast h1.trans h2
  have h4 : ∑ i ∈ Finset.range q, ((piece i).ncard : ℝ) ≤ ∑ _i ∈ Finset.range q, K :=
    Finset.sum_le_sum hpiece_le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right hq_le hK))

private lemma sharp_geom_shells {t : ℕ} (ht : 2 ≤ t) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (F : ℝ → ℝ)
    (hblock : ∀ M : ℝ, A ≤ M → M ≤ B →
      ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ min ((33 / 32 : ℝ) * M) B}.ncard : ℝ) ≤
        F M) :
    ∃ J : ℕ, J ≤ 23 * (Nat.log 2 (Nat.floor (B / A)) + 1) ∧
      (∀ j < J, A * (33 / 32 : ℝ) ^ j ≤ B) ∧
      ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
        ∑ j ∈ Finset.range J, F (A * (33 / 32 : ℝ) ^ j) := by
  classical
  set k : ℕ := Nat.log 2 (Nat.floor (B / A)) + 1
  have hW : B / A < (33 / 32 : ℝ) ^ (23 * k) := by
    have h1 : B / A < ((Nat.floor (B / A) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : Nat.floor (B / A) + 1 ≤ 2 ^ k :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
    have h2R : ((Nat.floor (B / A) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2
    have hr23 : (2 : ℝ) ≤ (33 / 32 : ℝ) ^ 23 := by norm_num
    have h3 : (2 : ℝ) ^ k ≤ (33 / 32 : ℝ) ^ (23 * k) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hr23 k
    exact h1.trans_le (h2R.trans h3)
  have hex : ∃ n : ℕ, B / A < (33 / 32 : ℝ) ^ n := ⟨23 * k, hW⟩
  let J : ℕ := Nat.find hex
  have hJ_spec : B / A < (33 / 32 : ℝ) ^ J := Nat.find_spec hex
  have hJ_le : J ≤ 23 * k := Nat.find_min' hex hW
  have hJ_pos : 0 < J := by
    by_contra h0
    have hJ0 : J = 0 := by omega
    rw [hJ0, pow_zero] at hJ_spec
    have h1 : (1 : ℝ) ≤ B / A := (one_le_div hA).mpr hAB
    linarith
  have hbound : ∀ j < J, A * (33 / 32 : ℝ) ^ j ≤ B := by
    intro j hj
    have hle : (33 / 32 : ℝ) ^ j ≤ B / A := not_lt.mp (Nat.find_min hex hj)
    have := (le_div_iff₀ hA).mp hle
    linarith
  let blk : ℕ → Set (ℕ × ℕ) := fun j =>
    {p ∈ leftHalfSet t | A * (33 / 32 : ℝ) ^ j ≤ (p.2 : ℝ) ∧
      (p.2 : ℝ) ≤ min ((33 / 32 : ℝ) * (A * (33 / 32 : ℝ) ^ j)) B}
  have hcover : {p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} ⊆
      ⋃ j ∈ Finset.range J, blk j := by
    rintro p ⟨hp, hpA, hpB⟩
    let S_p : Finset ℕ := (Finset.range J).filter (fun j => A * (33 / 32 : ℝ) ^ j ≤ (p.2 : ℝ))
    have h0_mem : 0 ∈ S_p := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hJ_pos, ?_⟩
      simpa using hpA
    let j : ℕ := S_p.max' ⟨0, h0_mem⟩
    have hj_mem : j ∈ S_p := S_p.max'_mem ⟨0, h0_mem⟩
    rw [Finset.mem_filter, Finset.mem_range] at hj_mem
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_mem.1, hp, hj_mem.2, le_min ?_ hpB⟩
    by_cases hj1 : j + 1 < J
    · have hnot : j + 1 ∉ S_p := fun hmem => by
        have hle := S_p.le_max' (j + 1) hmem
        omega
      rw [Finset.mem_filter, Finset.mem_range, not_and] at hnot
      have hlt : (p.2 : ℝ) < A * (33 / 32 : ℝ) ^ (j + 1) := not_le.mp (hnot hj1)
      have heq : (33 / 32 : ℝ) * (A * (33 / 32 : ℝ) ^ j) = A * (33 / 32 : ℝ) ^ (j + 1) := by
        rw [pow_succ]; ring
      linarith
    · have hj_eq : j + 1 = J := by omega
      have hB_lt : B < A * (33 / 32 : ℝ) ^ J :=
        ((div_lt_iff₀ hA).mp hJ_spec).trans_eq (mul_comm _ _)
      have heq : (33 / 32 : ℝ) * (A * (33 / 32 : ℝ) ^ j) = A * (33 / 32 : ℝ) ^ J := by
        rw [← hj_eq, pow_succ]; ring
      linarith
  have hfinU : (⋃ j ∈ Finset.range J, blk j).Finite :=
    (leftHalfSet_finite ht).subset (Set.iUnion₂_subset fun _ _ _ hp => hp.1)
  have hcard1 := Set.ncard_le_ncard hcover hfinU
  have hcard2 := Finset.set_ncard_biUnion_le (Finset.range J) blk
  have hcardR : ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      ∑ j ∈ Finset.range J, ((blk j).ncard : ℝ) := by exact_mod_cast hcard1.trans hcard2
  refine ⟨J, hJ_le, hbound, hcardR.trans (Finset.sum_le_sum fun j hj => ?_)⟩
  have hj_lt : j < J := Finset.mem_range.mp hj
  have hMj_ge : A ≤ A * (33 / 32 : ℝ) ^ j := by
    have h1 : (1 : ℝ) ≤ (33 / 32 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  exact hblock (A * (33 / 32 : ℝ) ^ j) hMj_ge (hbound j hj_lt)

private lemma sharp_rpow_third_mul_sqrt {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) :
    (C * Real.sqrt L) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) =
      C ^ ((1 : ℝ) / 3) * Real.sqrt L := by
  rw [Real.mul_rpow hC (Real.sqrt_nonneg L), mul_assoc, ← Real.mul_rpow (Real.sqrt_nonneg L) hL]
  congr 1
  have h : Real.sqrt L * L = Real.sqrt L ^ (3 : ℕ) := by
    rw [pow_succ, Real.sq_sqrt hL]; ring
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg L)]
  norm_num

private lemma sharp_term_bound {C L B : ℝ} (hC : 1 ≤ C) (hL : 0 < L) (j : ℕ)
    (hMB : C * Real.sqrt L * (33 / 32 : ℝ) ^ j ≤ B) :
    ((1 / 32 : ℝ) * (C * Real.sqrt L * (33 / 32 : ℝ) ^ j) /
        ((1201 / 1000000 : ℝ) * (C * Real.sqrt L * (33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) *
          L ^ ((1 : ℝ) / 3)) + 1) *
        (3 * (137 / 1000 : ℝ) * L / (C * Real.sqrt L * (33 / 32 : ℝ) ^ j) + 2) ≤
      3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) *
          C ^ (-(1 : ℝ) / 3) * Real.sqrt L * ((32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) ^ j +
        3 * (137 / 1000 : ℝ) * Real.sqrt L / C * (32 / 33 : ℝ) ^ j +
        (B / (16 * (1201 / 1000000 : ℝ) * Real.sqrt L) + 2) := by
  set s : ℝ := Real.sqrt L
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL
  have hC0 : 0 < C := by linarith
  have hM0 : 0 < C * s * (33 / 32 : ℝ) ^ j := by positivity
  have hLs : L = s * s := (Real.mul_self_sqrt hL.le).symm
  have h33_rpow : ((33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) =
      ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hW_eq : (1201 / 1000000 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) *
        L ^ ((1 : ℝ) / 3) =
      (1201 / 1000000 : ℝ) * C ^ ((1 : ℝ) / 3) * s *
        ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j := by
    rw [Real.mul_rpow (by positivity) (by positivity), h33_rpow]
    have h := sharp_rpow_third_mul_sqrt hC0.le hL.le
    calc (1201 / 1000000 : ℝ) * ((C * s) ^ ((1 : ℝ) / 3) *
          ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j) * L ^ ((1 : ℝ) / 3)
        = (1201 / 1000000 : ℝ) * ((C * s) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) *
            ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j := by ring
      _ = _ := by rw [h]; ring
  have hCneg : C ^ (-(1 : ℝ) / 3) = (C ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [neg_div, Real.rpow_neg hC0.le]
  have hq_inv : ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ = (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.inv_rpow (by norm_num)]
    norm_num
  have e1 : ((1 / 32 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) /
        ((1201 / 1000000 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) *
          L ^ ((1 : ℝ) / 3))) *
        (3 * (137 / 1000 : ℝ) * L / (C * s * (33 / 32 : ℝ) ^ j)) =
      3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) *
        C ^ (-(1 : ℝ) / 3) * s * ((32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) ^ j := by
    rw [hW_eq, hCneg, ← hq_inv, inv_pow, hLs]
    have h1 : (0 : ℝ) < C ^ ((1 : ℝ) / 3) := by positivity
    have h2 : (0 : ℝ) < (33 / 32 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    field_simp [h1.ne', h2.ne', hs0.ne', hC0.ne']
  have hC1 : (1 : ℝ) ≤ C ^ ((1 : ℝ) / 3) := Real.one_le_rpow hC (by norm_num)
  have hρ1 : (1 : ℝ) ≤ ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j :=
    one_le_pow₀ (Real.one_le_rpow (by norm_num) (by norm_num))
  have hWs : (1201 / 1000000 : ℝ) * s ≤
      (1201 / 1000000 : ℝ) * C ^ ((1 : ℝ) / 3) * s * ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j := by
    have h1 : (1201 / 1000000 : ℝ) * s ≤ (1201 / 1000000 : ℝ) * C ^ ((1 : ℝ) / 3) * s := by
      nlinarith
    calc (1201 / 1000000 : ℝ) * s ≤ (1201 / 1000000 : ℝ) * C ^ ((1 : ℝ) / 3) * s := h1
      _ ≤ (1201 / 1000000 : ℝ) * C ^ ((1 : ℝ) / 3) * s * ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j :=
          le_mul_of_one_le_right (by positivity) hρ1
  have eb : 2 * ((1 / 32 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) /
        ((1201 / 1000000 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) *
          L ^ ((1 : ℝ) / 3))) ≤
      B / (16 * (1201 / 1000000 : ℝ) * s) := by
    rw [hW_eq]
    have hlhs : 2 * ((1 / 32 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) /
          ((1201 / 1000000 : ℝ) * C ^ ((1 : ℝ) / 3) * s * ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j)) =
        (C * s * (33 / 32 : ℝ) ^ j) /
          (16 * ((1201 / 1000000 : ℝ) * C ^ ((1 : ℝ) / 3) * s *
            ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j)) := by ring
    rw [hlhs]
    have hB0 : 0 ≤ B := le_trans (by positivity) hMB
    calc (C * s * (33 / 32 : ℝ) ^ j) /
          (16 * ((1201 / 1000000 : ℝ) * C ^ ((1 : ℝ) / 3) * s *
            ((33 / 32 : ℝ) ^ ((1 : ℝ) / 3)) ^ j))
        ≤ B / (16 * ((1201 / 1000000 : ℝ) * s)) :=
          div_le_div₀ hB0 hMB (by positivity) (by linarith [hWs])
      _ = B / (16 * (1201 / 1000000 : ℝ) * s) := by ring
  have ec : 3 * (137 / 1000 : ℝ) * L / (C * s * (33 / 32 : ℝ) ^ j) =
      3 * (137 / 1000 : ℝ) * s / C * (32 / 33 : ℝ) ^ j := by
    rw [hLs]
    have hq_inv_j : ((33 / 32 : ℝ) ^ j)⁻¹ = (32 / 33 : ℝ) ^ j := by
      rw [← inv_pow]; norm_num
    calc 3 * (137 / 1000 : ℝ) * (s * s) / (C * s * (33 / 32 : ℝ) ^ j)
        = (3 * (137 / 1000 : ℝ) * s / C) * ((33 / 32 : ℝ) ^ j)⁻¹ := by
          field_simp [hs0.ne', hC0.ne']
      _ = _ := by rw [hq_inv_j]
  calc ((1 / 32 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) /
          ((1201 / 1000000 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) *
            L ^ ((1 : ℝ) / 3)) + 1) *
          (3 * (137 / 1000 : ℝ) * L / (C * s * (33 / 32 : ℝ) ^ j) + 2)
      = ((1 / 32 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) /
          ((1201 / 1000000 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) *
            L ^ ((1 : ℝ) / 3))) *
          (3 * (137 / 1000 : ℝ) * L / (C * s * (33 / 32 : ℝ) ^ j)) +
        2 * ((1 / 32 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) /
          ((1201 / 1000000 : ℝ) * (C * s * (33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) *
            L ^ ((1 : ℝ) / 3))) +
        3 * (137 / 1000 : ℝ) * L / (C * s * (33 / 32 : ℝ) ^ j) + 2 := by ring
    _ ≤ 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) *
          C ^ (-(1 : ℝ) / 3) * s * ((32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) ^ j +
        3 * (137 / 1000 : ℝ) * s / C * (32 / 33 : ℝ) ^ j +
        (B / (16 * (1201 / 1000000 : ℝ) * s) + 2) := by
      rw [e1, ec]
      linarith

private lemma sharp_rpow_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma sharp_tail_sum_bound {C L B : ℝ} {J : ℕ} (hC : 1 ≤ C) (hL : 0 < L)
    (hJ_bd : ∀ j < J, C * Real.sqrt L * (33 / 32 : ℝ) ^ j ≤ B) :
    ∑ j ∈ Finset.range J,
        ((1 / 32 : ℝ) * (C * Real.sqrt L * (33 / 32 : ℝ) ^ j) /
            ((1201 / 1000000 : ℝ) * (C * Real.sqrt L * (33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) *
              L ^ ((1 : ℝ) / 3)) + 1) *
          (3 * (137 / 1000 : ℝ) * L / (C * Real.sqrt L * (33 / 32 : ℝ) ^ j) + 2) ≤
      sharpTailCoeff C * Real.sqrt L +
        (J : ℝ) * (B / (16 * (1201 / 1000000 : ℝ) * Real.sqrt L) + 2) := by
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hC0 : 0 < C := by linarith
  have hterm : ∀ j ∈ Finset.range J,
      ((1 / 32 : ℝ) * (C * Real.sqrt L * (33 / 32 : ℝ) ^ j) /
          ((1201 / 1000000 : ℝ) * (C * Real.sqrt L * (33 / 32 : ℝ) ^ j) ^ ((1 : ℝ) / 3) *
            L ^ ((1 : ℝ) / 3)) + 1) *
          (3 * (137 / 1000 : ℝ) * L / (C * Real.sqrt L * (33 / 32 : ℝ) ^ j) + 2) ≤
        3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) *
            C ^ (-(1 : ℝ) / 3) * Real.sqrt L * ((32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) ^ j +
          3 * (137 / 1000 : ℝ) * Real.sqrt L / C * (32 / 33 : ℝ) ^ j +
          (B / (16 * (1201 / 1000000 : ℝ) * Real.sqrt L) + 2) := fun j hj =>
    sharp_term_bound hC hL j (hJ_bd j (Finset.mem_range.mp hj))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hr0 : (0 : ℝ) < (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hr1 : (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hg1 : ∑ j ∈ Finset.range J, ((32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) ^ j ≤
      (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [Finset.range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := J) hr0.le hr1
  have hg2 : ∑ j ∈ Finset.range J, (32 / 33 : ℝ) ^ j ≤ 33 := by
    have h : ∑ j ∈ Finset.range J, (32 / 33 : ℝ) ^ j ≤ (1 - 32 / 33 : ℝ)⁻¹ := by
      rw [Finset.range_eq_Ico]
      simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := J)
        (by norm_num : (0 : ℝ) ≤ 32 / 33) (by norm_num)
    linarith
  have hc0 : 0 < C ^ (-(1 : ℝ) / 3) := by positivity
  have hk1 : 0 ≤ 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) *
      C ^ (-(1 : ℝ) / 3) * Real.sqrt L := by positivity
  have hk2 : 0 ≤ 3 * (137 / 1000 : ℝ) * Real.sqrt L / C := by positivity
  have m1 := mul_le_mul_of_nonneg_left hg1 hk1
  have m2 := mul_le_mul_of_nonneg_left hg2 hk2
  have e1 : sharpTailCoeff C * Real.sqrt L =
      3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) *
        C ^ (-(1 : ℝ) / 3) * Real.sqrt L * (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ +
      3 * (137 / 1000 : ℝ) * Real.sqrt L / C * 33 := by
    rw [sharpTailCoeff]
    ring
  linarith

private lemma sharp_tail_err_bound {L L2 s B δ : ℝ} {J : ℕ}
    (_hL_pos : 0 < L) (hL2_pos : 0 < L2) (hLs : L = s * s) (hs0 : 0 < s)
    (hB : B = 32 * L / L2 ^ ((4 : ℝ) / 3)) (hL_ge : L2 ^ 10 ≤ L)
    (hX1 : (276 / ((1201 / 1000000 : ℝ) * δ)) ^ 3 ≤ L2) (hX2 : 276 / δ ≤ L2) (hX3 : 1 ≤ L2)
    (hJ_L2 : (J : ℝ) ≤ 69 * L2) (hδ : 0 < δ) :
    (J : ℝ) * (B / (16 * (1201 / 1000000 : ℝ) * s) + 2) ≤ δ * s := by
  set c3 := L2 ^ ((1 : ℝ) / 3) with hc3
  have hL2c : 0 < c3 := by positivity
  have hsplit : L2 ^ ((4 : ℝ) / 3) = L2 * c3 := by
    rw [hc3, show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hL2_pos, Real.rpow_one]
  have hB2 : B / (16 * (1201 / 1000000 : ℝ) * s) =
      2 * s / ((1201 / 1000000 : ℝ) * (L2 * c3)) := by
    rw [hB, hsplit, hLs]
    field_simp
    ring
  have hcube : 276 / ((1201 / 1000000 : ℝ) * δ) ≤ c3 := by
    have h1 := Real.rpow_le_rpow (by positivity) hX1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [sharp_rpow_third_cube (by positivity)] at h1
  have hT1' : (J : ℝ) * (B / (16 * (1201 / 1000000 : ℝ) * s)) ≤ δ / 2 * s := by
    rw [hB2]
    have hk : 0 ≤ 2 * s / ((1201 / 1000000 : ℝ) * (L2 * c3)) := by positivity
    have e : 69 * L2 * (2 * s / ((1201 / 1000000 : ℝ) * (L2 * c3))) =
        138 * s / ((1201 / 1000000 : ℝ) * c3) := by
      field_simp
      ring
    have h1 : 276 ≤ (1201 / 1000000 : ℝ) * δ * c3 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (1201 / 1000000 : ℝ) * δ)).mp hcube
      linarith
    have h2 : 138 * s / ((1201 / 1000000 : ℝ) * c3) ≤ δ / 2 * s := by
      rw [div_le_iff₀ (by positivity)]
      have e2 : δ / 2 * s * ((1201 / 1000000 : ℝ) * c3) =
          s / 2 * ((1201 / 1000000 : ℝ) * δ * c3) := by ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ s / 2)
      linarith
    calc (J : ℝ) * (2 * s / ((1201 / 1000000 : ℝ) * (L2 * c3)))
        ≤ 69 * L2 * (2 * s / ((1201 / 1000000 : ℝ) * (L2 * c3))) :=
          mul_le_mul_of_nonneg_right hJ_L2 hk
      _ = 138 * s / ((1201 / 1000000 : ℝ) * c3) := e
      _ ≤ δ / 2 * s := h2
  have hT2' : 2 * (J : ℝ) ≤ δ / 2 * s := by
    have hsL2 : L2 ^ 5 ≤ s := by
      have h1 := Real.sqrt_le_sqrt hL_ge
      have h2 : Real.sqrt (L2 ^ 10) = L2 ^ 5 := by
        rw [show L2 ^ 10 = (L2 ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have hs_eq : Real.sqrt L = s := by rw [hLs, Real.sqrt_mul_self hs0.le]
      rwa [h2, hs_eq] at h1
    have hL24 : 276 / δ ≤ L2 ^ 4 := hX2.trans (le_self_pow₀ hX3 (by norm_num))
    have h12 : 276 ≤ δ * L2 ^ 4 := by
      have := (div_le_iff₀ hδ).mp hL24
      linarith
    have h6 : 138 * L2 ≤ δ / 2 * L2 ^ 5 := by
      have e : δ / 2 * L2 ^ 5 = L2 / 2 * (δ * L2 ^ 4) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ L2 / 2)
      linarith
    have h7 : δ / 2 * L2 ^ 5 ≤ δ / 2 * s := mul_le_mul_of_nonneg_left hsL2 (by positivity)
    linarith
  calc (J : ℝ) * (B / (16 * (1201 / 1000000 : ℝ) * s) + 2)
      = (J : ℝ) * (B / (16 * (1201 / 1000000 : ℝ) * s)) + 2 * (J : ℝ) := by ring
    _ ≤ δ / 2 * s + δ / 2 * s := add_le_add hT1' hT2'
    _ = δ * s := by ring

/-- Sharp geometric-shell tail bound above `C √(log t)` for every `C ≥ 92`. -/
theorem sharp_tail_bound {C : ℝ} (hC : 92 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ t ≥ T,
      ({p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) /
            (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)}.ncard : ℝ) ≤
        (sharpTailCoeff C + δ) * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨L3min, hsub⟩ := sharpSubintervalBoundProp_holds
  have htend2 : Filter.Tendsto (fun t : ℕ => Real.log (Real.log (t : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend3 : Filter.Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ))))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp htend2
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.mp
    (htend3.eventually_ge_atTop (max L3min (10 ^ 8)))
  obtain ⟨T2, hT2⟩ := Filter.eventually_atTop.mp (htend2.eventually_ge_atTop
    (max ((276 / ((1201 / 1000000 : ℝ) * δ)) ^ 3) (max (276 / δ) 1)))
  refine ⟨max 16 (max T1 T2), fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ≤ t := by omega
  have hL3 := hT1 t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
  have hL2X := hT2 t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  have hL3min : L3min ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    le_trans (le_max_left _ _) hL3
  have hL3' : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    le_trans (le_max_right _ _) hL3
  have hsub' := @hsub t ht16 hL3min
  obtain ⟨hL_pos, hL2_pos, _, hL_ge⟩ := dyadic_log_facts ht16 hL3'
  set L := Real.log (t : ℝ)
  set L2 := Real.log L
  set s := Real.sqrt L
  set B := 32 * L / L2 ^ ((4 : ℝ) / 3)
  have hBdef : B = 32 * L / L2 ^ ((4 : ℝ) / 3) := rfl
  have hX1 : (276 / ((1201 / 1000000 : ℝ) * δ)) ^ 3 ≤ L2 := le_trans (le_max_left _ _) hL2X
  have hX2 : 276 / δ ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2X
  have hX3 : 1 ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2X
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL_pos
  have hLs : L = s * s := (Real.mul_self_sqrt hL_pos.le).symm
  have hL1 : 1 ≤ L := (one_le_pow₀ hX3).trans hL_ge
  have hs1 : 1 ≤ s := by
    have h := Real.sqrt_le_sqrt hL1
    rwa [Real.sqrt_one] at h
  have hC0 : 0 < C := by linarith
  have hA0 : 0 < C * s := mul_pos hC0 hs0
  have htail_pos : 0 < sharpTailCoeff C := by
    have hq : 0 < 1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) := by linarith [sharp_q_rpow_lt]
    unfold sharpTailCoeff
    positivity
  have hRHS : 0 ≤ (sharpTailCoeff C + δ) * s := by positivity
  rcases lt_or_ge B (C * s) with hBA | hAB
  · have hempty : {p ∈ leftHalfSet t | C * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩
      linarith
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    exact hRHS
  have hblock : ∀ M : ℝ, C * s ≤ M → M ≤ B →
      ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ min ((33 / 32 : ℝ) * M) B}.ncard : ℝ) ≤
        ((1 / 32 : ℝ) * M / ((1201 / 1000000 : ℝ) * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) + 1) *
          (3 * (137 / 1000 : ℝ) * L / M + 2) := by
    intro M hAM hMB
    have hM0 : 0 < M := lt_of_lt_of_le hA0 hAM
    have hW0 : 0 < (1201 / 1000000 : ℝ) * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) := by positivity
    have hK0 : 0 ≤ 3 * (137 / 1000 : ℝ) * L / M + 2 := by positivity
    have htop : M ≤ min ((33 / 32 : ℝ) * M) B := le_min (by linarith) hMB
    have hpiece : ∀ m0 : ℝ, M ≤ m0 → m0 ≤ min ((33 / 32 : ℝ) * M) B →
        ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤
          m0 + (1201 / 1000000 : ℝ) * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)}.ncard : ℝ) ≤
          3 * (137 / 1000 : ℝ) * L / M + 2 := by
      intro m0 hm0 hm0t
      have hm0_pos : 0 < m0 := lt_of_lt_of_le hM0 hm0
      have h92 : 92 * s ≤ M := by nlinarith
      have hm0_2M : m0 ≤ 2 * M := (hm0t.trans (min_le_left _ _)).trans (by linarith)
      have hp := hsub' h92 hm0 hm0_2M (hm0t.trans (min_le_right _ _))
      have hfl : (Nat.floor ((137 / 1000 : ℝ) * L / m0) : ℝ) ≤ (137 / 1000 : ℝ) * L / m0 :=
        Nat.floor_le (by positivity)
      have hdiv : (137 / 1000 : ℝ) * L / m0 ≤ (137 / 1000 : ℝ) * L / M :=
        div_le_div_of_nonneg_left (by positivity) hM0 hm0
      calc _ ≤ 3 * (Nat.floor ((137 / 1000 : ℝ) * L / m0) : ℝ) + 2 := hp
        _ ≤ 3 * ((137 / 1000 : ℝ) * L / M) + 2 := by linarith
        _ = 3 * (137 / 1000 : ℝ) * L / M + 2 := by ring
    have h := sharp_tiling ht2 hW0 hK0 htop hpiece
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hK0)
    have h1 : min ((33 / 32 : ℝ) * M) B - M ≤ (1 / 32 : ℝ) * M := by
      linarith [min_le_left ((33 / 32 : ℝ) * M) B]
    linarith [div_le_div_of_nonneg_right h1 hW0.le]
  obtain ⟨J, hJ_le, hJ_bd, hdy⟩ := sharp_geom_shells ht2 hA0 hAB _ hblock
  have hL2_43 : 1 ≤ L2 ^ ((4 : ℝ) / 3) := Real.one_le_rpow hX3 (by norm_num)
  have hBA_le : B / (C * s) ≤ L := by
    rw [div_le_iff₀ hA0, hBdef, div_le_iff₀ (by positivity)]
    have h1 : 32 ≤ C * s := by nlinarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hL_pos.le) hL2_43 (by norm_num)
      (by positivity)
    linarith
  have hJ_L2 : (J : ℝ) ≤ 69 * L2 := by
    have hlog_pow : (2 : ℝ) ^ Nat.log 2 (Nat.floor (B / (C * s))) ≤
        (Nat.floor (B / (C * s)) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by
        have : 1 ≤ Nat.floor (B / (C * s)) :=
          Nat.le_floor (by rw [Nat.cast_one, one_le_div hA0]; exact hAB)
        omega)
    have h1 : (2 : ℝ) ^ Nat.log 2 (Nat.floor (B / (C * s))) ≤ L :=
      hlog_pow.trans ((Nat.floor_le (div_nonneg (by positivity) hA0.le)).trans hBA_le)
    have h2 : ((Nat.log 2 (Nat.floor (B / (C * s))) : ℕ) : ℝ) * Real.log 2 ≤ L2 := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : ((Nat.log 2 (Nat.floor (B / (C * s))) : ℕ) : ℝ) ≤ 2 * L2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Nat.floor (B / (C * s))))]
    have hJR : (J : ℝ) ≤ 23 * (((Nat.log 2 (Nat.floor (B / (C * s))) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hJ_le
    linarith
  have hsum := sharp_tail_sum_bound (by linarith : 1 ≤ C) hL_pos hJ_bd
  have herr := sharp_tail_err_bound hL_pos hL2_pos hLs hs0 hBdef hL_ge hX1 hX2 hX3 hJ_L2 hδ
  have hbound : ({p ∈ leftHalfSet t | C * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      sharpTailCoeff C * s + (J : ℝ) * (B / (16 * (1201 / 1000000 : ℝ) * s) + 2) :=
    hdy.trans hsum
  linarith

private lemma sharp_tendsto_log3 :
    Filter.Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ))))
      Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

end SingmastersConjecture.Outer.SqrtLogBound

namespace SingmastersConjecture.Outer

/-- **Sharp unconditional `√(log t)` bound (`650`)**: for all sufficiently large `t`,
the number `N(t)` of representations `C(n, m) = t` in Pascal's triangle satisfies
`N(t) ≤ 650 * √(log t)`. -/
theorem multiplicity_le_650_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 650 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T1, hT1⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := SqrtLogBound.sharp_tail_bound (le_refl (92 : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨T3, hT3⟩ := Filter.eventually_atTop.mp
    (SqrtLogBound.sharp_tendsto_log3.eventually_ge_atTop (10 ^ 8 : ℝ))
  refine ⟨max 16 (max T1 (max T2 T3)), fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have htT1 : T1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htT2 : T2 ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  have htT3 : T3 ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  have hL3 := hT3 t htT3
  obtain ⟨_, _, hL2_large, hL_ge⟩ := SqrtLogBound.dyadic_log_facts ht16 hL3
  have hL_ge144 : 144 ≤ Real.log (t : ℝ) := by
    have h1 : (10 ^ 8 : ℝ) ^ 10 ≤ Real.log (Real.log (t : ℝ)) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hL2_large 10
    linarith
  have hs12 : 12 ≤ Real.sqrt (Real.log (t : ℝ)) := by
    have h := Real.sqrt_le_sqrt hL_ge144
    have hsq : Real.sqrt 144 = 12 := by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hsq] at h
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by
    exact_mod_cast hT1 t htT1
  have hsplit := SqrtLogBound.outerLeftCount_le_smallWindow_add_tail ht16 hL3 92
  have hsmall := SqrtLogBound.smallWindowSet_ncard_le (by omega : 2 ≤ t)
    (by norm_num : (0 : ℝ) ≤ 92)
  have htail := hT2 t htT2
  have hK := SqrtLogBound.sharpTailCoeff_92_le
  have hs0 : 0 ≤ Real.sqrt (Real.log (t : ℝ)) := Real.sqrt_nonneg _
  have hK' : (SqrtLogBound.sharpTailCoeff 92 + 1 / 10) * Real.sqrt (Real.log (t : ℝ)) ≤
      (2326 / 10 : ℝ) * Real.sqrt (Real.log (t : ℝ)) := by nlinarith
  nlinarith

/-- **Milestone 1 unconditional bound (`765`)**: `N(t) ≤ 765 * √(log t)` for all large `t`. -/
theorem multiplicity_le_765_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 765 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T, hT⟩ := multiplicity_le_650_sqrt_log
  refine ⟨T, fun t ht => (hT t ht).trans ?_⟩
  have hs : 0 ≤ Real.sqrt (Real.log (t : ℝ)) := Real.sqrt_nonneg _
  nlinarith

end SingmastersConjecture.Outer
