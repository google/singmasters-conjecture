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
public import SingmastersConjecture.Outer.BulkSmoothness
public import SingmastersConjecture.Outer.SqrtLogBound.BernoulliCurve
public import SingmastersConjecture.Outer.SqrtLogBound.HermitePade
public import SingmastersConjecture.Outer.SqrtLogBound.PolyaECT
public import SingmastersConjecture.Outer.SqrtLogBound.BinomialBP
public import SingmastersConjecture.Outer.SqrtLogBound.StepAB
public import SingmastersConjecture.Outer.SqrtLogBound.LocalWronskian
public import SingmastersConjecture.Outer.SqrtLogBound.DyadicSum

/-!
# Unconditional `N(t) = O(√(log t))` Bound for Pascal's Triangle Multiplicities

This module completes the unconditional proof that the multiplicity `N(t)` of `t` in Pascal's
triangle satisfies `N(t) ≤ 28400 * √(log t)` (and `N(t) ≤ 30000 * √(log t)`) for all sufficiently
large `t`, improving on Abbott–Erdős–Hanson's 1974 bound `O(log t / log log t)`. It also proves
the conditional refinement `N(t) = o(√(log t))` assuming `BulkSmoothnessHypothesis`.

## Architecture

1. **Steps A & B (`SqrtLogBound.StepAB`, `SqrtLogBound.BinomialBP`,
   `SqrtLogBound.BernoulliCurve`)**:
   On a subinterval `[m0, m0 + Δ_M]` with `Δ_M = (63 / 10^7) * M^(1/3) * L^(1/3)`, assuming
   `3 * m + 3` left-half solutions (`m = ⌊(190 / 2701) * L / m0⌋`), shifted-binomial divided
   differences extract a nontrivial integer quadratic relation `P_0(x) + P_1(x) y + P_2(x) y^2 = 0`
   and convert it into an approximate linear relation on the recentered Bernoulli curve
   `(1, G1, G2)` (`dn = 2`) or `(1, G1)` (`dn = 1`).
2. **Step C (`SqrtLogBound.HermitePade`, `SqrtLogBound.BernoulliCurve`,
   `SqrtLogBound.LocalWronskian`)**:
   At every point `w ∈ [ws 0, ws last]`, recentering to `u_* = u0 + w / λ(u0)` places the local
   perturbations `Φ1, Φ2` inside the disk `closedBall 0 ((9 / 2) * k)` with norm `≤ 120 / x_*`.
   All-order Exterior-MMP Hermite–Padé Wronskian stability (`wronskian_stability_dn2` and
   `wronskian_stability_dn1`) keeps every leading principal local Wronskian within `[1/2, 3/2]` of
   the exact confluent exponential Wronskian.
3. **Step D (`SqrtLogBound.PolyaECT`, `SqrtLogBound.LocalWronskian`)**:
   The Pólya ECT box-integral determinant lower bound and noisy Cramer's rule contradict the
   Step B residual bound (`false_of_local_wronskian_ratio_dn2`, `..._dn1`), establishing
   `SqrtLogBound.SubintervalBoundProp`.
4. **Global Dyadic Summation (`SqrtLogBound.DyadicSum`)**:
   Summing the subinterval bound across dyadic blocks in `[3550 * √L, M_0]` and combining with
   `Outer.Basic.mrstt_base` yields `N(t) ≤ 28400 * √(log t)` unconditionally and
   `N(t) = o(√(log t))` under `BulkSmoothnessHypothesis`.
-/

@[expose] public section

open Real Filter Topology Asymptotics Metric

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Ordered Extraction of Left-Half Solutions in a Subinterval -/

private lemma extract_subinterval_solutions {t : ℕ} {m0 Δ : ℝ} {N : ℕ} (ht : 2 ≤ t)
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
  have hxs_mono : StrictMono xs := fun i j hij => emb.strictMono (by simpa using hij)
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

/-! ## Local Recentering & Step C Estimates on `[ws 0, ws last]` -/

private lemma recenterU_stepNodes_mem_Icc {t : ℕ} {M m0 : ℝ}
    (hreg : InSubintervalRegime t M m0) {n : ℕ} (xs : Fin n → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + subWidth (Real.log (t : ℝ)) M)) (r : Fin n) :
    recenterU (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0)
        (stepNodes (Real.log (t : ℝ)) M m0 xs r) ∈
      Set.Icc (1 / (m0 + subWidth (Real.log (t : ℝ)) M)) (1 / m0) := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := subWidth L M
  have hnum := regimeNum_of_inSubintervalRegime hreg
  have hm0_pos : 0 < m0 := hnum.m0_pos
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hL_pos : 0 < L := hnum.L_pos
  have hlam0_gt : L < stepLam0 L M m0 := (stepCenter_facts hreg).2.2.1
  have hlam0_ne : deriv (gReal L) (stepU0 L M m0) ≠ 0 := by
    change stepLam0 L M m0 ≠ 0
    linarith
  have heq : recenterU L (stepU0 L M m0) (stepNodes L M m0 xs r) =
      1 / (xs (Fin.rev r) : ℝ) := by
    unfold recenterU stepNodes
    change stepU0 L M m0 +
      deriv (gReal L) (stepU0 L M m0) * (1 / (xs (Fin.rev r) : ℝ) - stepU0 L M m0) /
        deriv (gReal L) (stepU0 L M m0) = _
    field_simp [hlam0_ne]
    ring
  rw [heq]
  obtain ⟨hlo, hhi⟩ := hI (Fin.rev r)
  have hx_pos : 0 < (xs (Fin.rev r) : ℝ) := lt_of_lt_of_le hm0_pos hlo
  exact ⟨one_div_le_one_div_of_le hx_pos hhi, one_div_le_one_div_of_le hm0_pos hlo⟩

private lemma recenterU_mono_of_pos {L u0 w1 w2 : ℝ} (hlam : 0 < deriv (gReal L) u0)
    (hw : w1 ≤ w2) : recenterU L u0 w1 ≤ recenterU L u0 w2 := by
  unfold recenterU
  have hdiv : w1 / deriv (gReal L) u0 ≤ w2 / deriv (gReal L) u0 :=
    div_le_div_of_nonneg_right hw hlam.le
  linarith

private lemma stepU0_mem_Icc {t : ℕ} {M m0 : ℝ} (hreg : InSubintervalRegime t M m0) :
    stepU0 (Real.log (t : ℝ)) M m0 ∈
      Set.Icc (1 / (m0 + subWidth (Real.log (t : ℝ)) M)) (1 / m0) := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := subWidth L M
  have hnum := regimeNum_of_inSubintervalRegime hreg
  have hm0_pos : 0 < m0 := hnum.m0_pos
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  obtain ⟨hx0_lo, hx0_hi, -, -⟩ := stepCenter_facts hreg
  obtain ⟨hx0_ge_m0, -, -⟩ := hnum.x0_facts hx0_lo hx0_hi
  have hx0_pos : 0 < (stepCenter L M m0 : ℝ) := lt_of_lt_of_le hm0_pos hx0_ge_m0
  have hx0_le : (stepCenter L M m0 : ℝ) ≤ m0 + Δ := by linarith
  unfold stepU0
  exact ⟨one_div_le_one_div_of_le hx0_pos hx0_le,
    one_div_le_one_div_of_le hm0_pos hx0_ge_m0⟩

private lemma local_alpha_ge_half {t : ℕ} {M m0 w : ℝ} (hreg : InSubintervalRegime t M m0)
    (hu : recenterU (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + subWidth (Real.log (t : ℝ)) M)) (1 / m0)) :
    1 / 2 ≤ recenterAlpha (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0) w := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := subWidth L M
  set u0 : ℝ := stepU0 L M m0
  set u_star : ℝ := recenterU L u0 w
  have hnum := regimeNum_of_inSubintervalRegime hreg
  have hm0_ge : 3550 ≤ m0 := hnum.m0_ge
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hL_pos : 0 < L := hnum.L_pos
  have hu_pos : 0 < u_star := lt_of_lt_of_le (by positivity) hu.1
  have hu_le1 : u_star ≤ 1 := hu.2.trans (by rw [div_le_one (by linarith)]; linarith)
  have hlam_star : L < deriv (gReal L) u_star := lt_deriv_gReal L hu_pos hu_le1
  obtain ⟨-, -, hlam0_gt, hlam0_lt⟩ := stepCenter_facts hreg
  have hlam0_pos : 0 < deriv (gReal L) u0 := lt_trans hL_pos hlam0_gt
  have hlam0_lt' : deriv (gReal L) u0 < 2 * L := hlam0_lt
  unfold recenterAlpha
  rw [le_div_iff₀ hlam0_pos]
  linarith

private lemma abs_gReal_sub_le {t : ℕ} {M m0 w : ℝ} (hreg : InSubintervalRegime t M m0)
    (hw_abs : |w| ≤ (1 / 1000 : ℝ) * (Real.log (t : ℝ) / m0))
    (hu : recenterU (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + subWidth (Real.log (t : ℝ)) M)) (1 / m0)) :
    |gReal (Real.log (t : ℝ))
        (recenterU (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0) w) -
      gReal (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0)| ≤
      (1 / 500 : ℝ) * (Real.log (t : ℝ) / m0) := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := subWidth L M
  set u0 : ℝ := stepU0 L M m0
  set u_star : ℝ := recenterU L u0 w
  have hnum := regimeNum_of_inSubintervalRegime hreg
  have hm0_ge : 3550 ≤ m0 := hnum.m0_ge
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hΔ_le : Δ ≤ 3 / 10 ^ 8 * m0 := hnum.Δ_le_m0
  have hm0_le_L : (10 : ℝ) ^ 95 * m0 ≤ L := hnum.m0_le_L
  have hL_pos : 0 < L := hnum.L_pos
  have hu0_mem : u0 ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := stepU0_mem_Icc hreg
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
  obtain ⟨-, -, hlam0_gt, -⟩ := stepCenter_facts hreg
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

private lemma local_perturb_ready {t : ℕ} {M m0 w : ℝ} (hreg : InSubintervalRegime t M m0)
    (hu : recenterU (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + subWidth (Real.log (t : ℝ)) M)) (1 / m0))
    {k : ℕ} (hk1 : 1 ≤ k) (hk_hi : k ≤ 3 * mDeg (Real.log (t : ℝ)) m0 + 3) :
    let L := Real.log (t : ℝ)
    let K := kOrder L m0
    let u_star := recenterU L (stepU0 L M m0) w
    let ρ0 := (9 / 2 : ℝ) * (k : ℝ)
    0 < u_star ∧ u_star ≤ 1 / 100 ∧
      DifferentiableOn ℂ (localPerturb1 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
      DifferentiableOn ℂ (localPerturb2 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
        ‖localPerturb1 L K u_star ζ‖ ≤ 120 / (1 / u_star) ∧
        ‖localPerturb2 L K u_star ζ‖ ≤ 120 / (1 / u_star) := by
  intro L K u_star ρ0
  set Δ : ℝ := subWidth L M
  set m : ℕ := mDeg L m0
  set Λ : ℝ := L / m0
  have hnum := regimeNum_of_inSubintervalRegime hreg
  have hm0_pos : 0 < m0 := hnum.m0_pos
  have hm0_ge : 3550 ≤ m0 := hnum.m0_ge
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hΔ_le : Δ ≤ 3 / 10 ^ 8 * m0 := hnum.Δ_le_m0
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
  have hu100 : u_star ≤ 1 / 100 :=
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
  have hρ0_le : ρ0 ≤ (19 / 20 : ℝ) * u_star * deriv (gReal L) u_star := by
    have hlam_gt : L < deriv (gReal L) u_star :=
      lt_deriv_gReal L hu_pos (hu100.trans (by norm_num))
    have hu_lo : (10 ^ 8 / (10 ^ 8 + 3) : ℝ) * (1 / m0) ≤ u_star := by
      have h1 : m0 + Δ ≤ ((10 ^ 8 + 3) / 10 ^ 8 : ℝ) * m0 := by linarith
      have h2 : 1 / (((10 ^ 8 + 3) / 10 ^ 8 : ℝ) * m0) ≤ 1 / (m0 + Δ) :=
        one_div_le_one_div_of_le (by positivity) h1
      have h3 : (10 ^ 8 / (10 ^ 8 + 3) : ℝ) * (1 / m0) =
          1 / (((10 ^ 8 + 3) / 10 ^ 8 : ℝ) * m0) := by
        field_simp [hm0_pos.ne']
      exact (h3 ▸ h2).trans hu.1
    have hprod_lo : (19 / 20 : ℝ) * (10 ^ 8 / (10 ^ 8 + 3) : ℝ) * Λ ≤
        (19 / 20 : ℝ) * u_star * deriv (gReal L) u_star := by
      calc (19 / 20 : ℝ) * (10 ^ 8 / (10 ^ 8 + 3) : ℝ) * Λ
          = (19 / 20 : ℝ) * (((10 ^ 8 / (10 ^ 8 + 3) : ℝ) * (1 / m0)) * L) := by
            dsimp only [Λ]; ring
        _ ≤ (19 / 20 : ℝ) * (u_star * deriv (gReal L) u_star) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hu_lo hlam_gt.le hL_pos.le hu_pos.le) (by norm_num)
        _ = (19 / 20 : ℝ) * u_star * deriv (gReal L) u_star := by ring
    have hkR : (k : ℝ) ≤ 3 * (m : ℝ) + 3 := by exact_mod_cast hk_hi
    have hm_le : (m : ℝ) ≤ (190 / 2701 : ℝ) * Λ := hnum.hm_le
    have hnum_gap : (27 / 2 : ℝ) * (190 / 2701 : ℝ) + 1 / 10 ^ 6 ≤
        (19 / 20 : ℝ) * (10 ^ 8 / (10 ^ 8 + 3) : ℝ) := by norm_num
    have hρ0_mid : ρ0 ≤ (19 / 20 : ℝ) * (10 ^ 8 / (10 ^ 8 + 3) : ℝ) * Λ := by
      dsimp only [ρ0]
      nlinarith
    exact hρ0_mid.trans hprod_lo
  have hsmall : 16 * max (40 * x_star) (2 * (K : ℝ)) *
      Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star)) ≤ 1 / 100 := by
    set L2 : ℝ := Real.log L
    have hLexp : L = Real.exp L2 := hnum.hLexp
    have hL2Λ : (10 : ℝ) ^ 22 * L2 ≤ Λ := hnum.hL2Λ
    have hK_le : (K : ℝ) ≤ Λ ^ 2 := hnum.K_le
    have h40x : 40 * x_star ≤ Real.exp (Λ / 100) := by
      have h1 : 40 * x_star ≤ L := by linarith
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
    have hmax : max (40 * x_star) (2 * (K : ℝ)) ≤ Real.exp (Λ / 100) := max_le h40x h2K
    have hexp_decay : Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star)) ≤ Real.exp (-Λ / 40) := by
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
    calc 16 * max (40 * x_star) (2 * (K : ℝ)) *
          Real.exp (-(1 - (19 / 20 : ℝ)) * (L / x_star))
        ≤ 16 * Real.exp (Λ / 100) * Real.exp (-Λ / 40) := by
          have hm0' : 0 ≤ max (40 * x_star) (2 * (K : ℝ)) :=
            le_trans (by positivity) (le_max_left _ _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmax (by norm_num)) hexp_decay
            (Real.exp_pos _).le (by positivity)
      _ = 16 * Real.exp (-(3 / 200 : ℝ) * Λ) := by
          rw [ mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ 16 * Real.exp (-12 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ ≤ 16 * (1 / 4096 : ℝ) := mul_le_mul_of_nonneg_left hexp12 (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  obtain ⟨hd1, hd2, -, -, hbd⟩ :=
    localPerturb_bounds hK1 hu_pos hu100 hL_ratio hρ0_pos hρ0_le hsmall
  refine ⟨hu_pos, hu100, hd1, hd2, fun ζ hζ => ?_⟩
  obtain ⟨h1, h2⟩ := hbd ζ hζ
  exact ⟨h1.trans (div_le_div_of_nonneg_right (by norm_num) hx_pos.le), h2⟩

private lemma pow_pert_sub_one_le_half {m n : ℕ} {m0 x_star : ℝ}
    (hm0_pos : 0 < m0) (hx_lo : m0 ≤ x_star) (hm_le : (m : ℝ) ≤ 6 / 10 ^ 9 * m0)
    (hn : n ≤ 3 * m) :
    (1 + (9 / 2 : ℝ) * (120 / x_star)) ^ n - 1 ≤ 1 / 2 := by
  have hx_pos : 0 < x_star := lt_of_lt_of_le hm0_pos hx_lo
  have hδ_le : 120 / x_star ≤ 120 / m0 := div_le_div_of_nonneg_left (by norm_num) hm0_pos hx_lo
  have hbase : 1 + (9 / 2 : ℝ) * (120 / x_star) ≤ Real.exp (540 / m0) := by
    calc 1 + (9 / 2 : ℝ) * (120 / x_star)
        ≤ 1 + (9 / 2 : ℝ) * (120 / m0) := by linarith
      _ = 540 / m0 + 1 := by ring
      _ ≤ Real.exp (540 / m0) := Real.add_one_le_exp (540 / m0)
  have hpow : (1 + (9 / 2 : ℝ) * (120 / x_star)) ^ n ≤ Real.exp (1 / 3 : ℝ) := by
    calc (1 + (9 / 2 : ℝ) * (120 / x_star)) ^ n
        ≤ Real.exp (540 / m0) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ = Real.exp ((n : ℝ) * (540 / m0)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 3 : ℝ) := by
          apply Real.exp_le_exp.mpr
          have hnR : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hn
          have h1 : (n : ℝ) * (540 / m0) ≤ (3 * (m : ℝ)) * (540 / m0) :=
            mul_le_mul_of_nonneg_right hnR (by positivity)
          have h2 : (3 * (m : ℝ)) * (540 / m0) = 1620 * ((m : ℝ) / m0) := by ring
          have hdiv : (m : ℝ) / m0 ≤ 6 / 10 ^ 9 := (div_le_iff₀ hm0_pos).mpr (by linarith)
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

private lemma curveG_node_bounds {t : ℕ} {M m0 w : ℝ} (hreg : InSubintervalRegime t M m0)
    (hw_abs : |w| ≤ (1 / 1000 : ℝ) * (Real.log (t : ℝ) / m0))
    (hu : recenterU (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + subWidth (Real.log (t : ℝ)) M)) (1 / m0)) :
    |curveG1 (Real.log (t : ℝ)) (kOrder (Real.log (t : ℝ)) m0)
        (stepU0 (Real.log (t : ℝ)) M m0) w| ≤
      4 * Real.exp ((1 / 500 : ℝ) * (Real.log (t : ℝ) / m0)) ∧
    |curveG2 (Real.log (t : ℝ)) (kOrder (Real.log (t : ℝ)) m0)
        (stepU0 (Real.log (t : ℝ)) M m0) w| ≤
      4 * Real.exp ((1 / 250 : ℝ) * (Real.log (t : ℝ) / m0)) := by
  set L : ℝ := Real.log (t : ℝ)
  set K : ℕ := kOrder L m0
  set u0 : ℝ := stepU0 L M m0
  set u_star : ℝ := recenterU L u0 w
  have hnum := regimeNum_of_inSubintervalRegime hreg
  have hm0_ge : 3550 ≤ m0 := hnum.m0_ge
  have hL_pos : 0 < L := hnum.L_pos
  have hu0_pos : 0 < u0 := (stepU0_pos_le hreg).1
  have hlam0_pos : 0 < deriv (gReal L) u0 := lt_trans hL_pos (stepCenter_facts hreg).2.2.1
  obtain ⟨hu_pos, hu100, -, -, hbd⟩ := local_perturb_ready hreg hu (k := 1) le_rfl (by omega)
  have hlam_star_pos : 0 < deriv (gReal L) u_star :=
    lt_trans hL_pos (lt_deriv_gReal L hu_pos (hu100.trans (by norm_num)))
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) ((9 / 2 : ℝ) * ((1 : ℕ) : ℝ)) :=
    mem_closedBall_self (by positivity)
  obtain ⟨hΦ1, hΦ2⟩ := hbd 0 h0_mem
  have h120 : 120 / (1 / u_star) ≤ 1 := by
    have hx_lo : m0 ≤ 1 / u_star := by
      have h := one_div_le_one_div_of_le hu_pos hu.2
      rwa [one_div_one_div] at h
    rw [div_le_one (by linarith)]
    linarith
  have hG1_0 : |curveG1 L K u_star 0| ≤ 2 := by
    unfold curveG1
    rw [Complex.ofReal_zero, GhatC_eq_exp_mul, Complex.exp_zero, one_mul]
    calc |(1 + localPerturb1 L K u_star 0).re|
        ≤ ‖(1 : ℂ) + localPerturb1 L K u_star 0‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(1 : ℂ)‖ + ‖localPerturb1 L K u_star 0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp only [norm_one]; linarith [hΦ1.trans h120]
      _ = 2 := by norm_num
  have hG2_0 : |curveG2 L K u_star 0| ≤ 2 := by
    unfold curveG2
    rw [Complex.ofReal_zero, GhatC_sq_eq_exp_mul, mul_zero, Complex.exp_zero, one_mul]
    calc |(1 + localPerturb2 L K u_star 0).re|
        ≤ ‖(1 : ℂ) + localPerturb2 L K u_star 0‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(1 : ℂ)‖ + ‖localPerturb2 L K u_star 0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp only [norm_one]; linarith [hΦ2.trans h120]
      _ = 2 := by norm_num
  have hβ_pos : 0 < recenterBeta L u0 w := Real.exp_pos _
  have hβ_hi : recenterBeta L u0 w ≤ Real.exp ((1 / 500 : ℝ) * (L / m0)) := by
    unfold recenterBeta
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_gReal_sub_le hreg hw_abs hu))
  have hβ2_hi : recenterBeta L u0 w ^ 2 ≤ Real.exp ((1 / 250 : ℝ) * (L / m0)) := by
    calc recenterBeta L u0 w ^ 2
        ≤ Real.exp ((1 / 500 : ℝ) * (L / m0)) ^ 2 := pow_le_pow_left₀ hβ_pos.le hβ_hi 2
      _ = Real.exp ((1 / 250 : ℝ) * (L / m0)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hrec1 : curveG1 L K u0 w = recenterBeta L u0 w * curveG1 L K u_star 0 := by
    simpa using curveG1_recenter L K hu0_pos hlam0_pos hu_pos hlam_star_pos 0
  have hrec2 : curveG2 L K u0 w = recenterBeta L u0 w ^ 2 * curveG2 L K u_star 0 := by
    simpa using curveG2_recenter L K hu0_pos hlam0_pos hu_pos hlam_star_pos 0
  refine ⟨?_, ?_⟩
  · rw [hrec1, abs_mul, abs_of_pos hβ_pos]
    calc recenterBeta L u0 w * |curveG1 L K u_star 0|
        ≤ Real.exp ((1 / 500 : ℝ) * (L / m0)) * 2 :=
          mul_le_mul hβ_hi hG1_0 (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ 4 * Real.exp ((1 / 500 : ℝ) * (L / m0)) := by
          linarith [Real.exp_pos ((1 / 500 : ℝ) * (L / m0))]
  · rw [hrec2, abs_mul, abs_of_pos (sq_pos_of_pos hβ_pos)]
    calc recenterBeta L u0 w ^ 2 * |curveG2 L K u_star 0|
        ≤ Real.exp ((1 / 250 : ℝ) * (L / m0)) * 2 :=
          mul_le_mul hβ2_hi hG2_0 (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ 4 * Real.exp ((1 / 250 : ℝ) * (L / m0)) := by
          linarith [Real.exp_pos ((1 / 250 : ℝ) * (L / m0))]

/-! ## Local Wronskian Ratio Helpers (`dn = 1` and `dn = 2`) -/

private lemma local_wronskian_ratio_dn1 {t : ℕ} {M m0 w : ℝ} (hreg : InSubintervalRegime t M m0)
    (hu : recenterU (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + subWidth (Real.log (t : ℝ)) M)) (1 / m0))
    {ak bk : ℕ} (hbk1 : 1 ≤ bk) (hbk_ak : bk ≤ ak)
    (hsum : ak + bk ≤ 3 * mDeg (Real.log (t : ℝ)) m0 + 3)
    (hbk_m : bk ≤ 3 * mDeg (Real.log (t : ℝ)) m0) :
    let L := Real.log (t : ℝ)
    let K := kOrder L m0
    let u_star := recenterU L (stepU0 L M m0) w
    1 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 ≤
      realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 ∧
    realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 ≤
      3 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 := by
  intro L K u_star
  have hnum := regimeNum_of_inSubintervalRegime hreg
  obtain ⟨hu_pos, -, hd1, -, hbd⟩ := local_perturb_ready hreg hu (by omega : 1 ≤ ak + bk) hsum
  set x_star : ℝ := 1 / u_star
  have hx_lo : m0 ≤ x_star := by
    have h := one_div_le_one_div_of_le hu_pos hu.2
    rwa [one_div_one_div] at h
  have hx_pos : 0 < x_star := lt_of_lt_of_le hnum.m0_pos hx_lo
  have hstab := wronskian_stability_dn1 hbk1 hbk_ak (localPerturb1 L K u_star)
    (δ := 120 / x_star) (by positivity) hd1 (fun z hz => (hbd z hz).1)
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
  have hδ_pow : (1 + (7 / 2 : ℝ) * (120 / x_star)) ^ bk - 1 ≤ 1 / 2 := by
    have hle : (1 + (7 / 2 : ℝ) * (120 / x_star)) ^ bk ≤
        (1 + (9 / 2 : ℝ) * (120 / x_star)) ^ bk :=
      pow_le_pow_left₀ (by positivity) (by linarith [show 0 ≤ 120 / x_star by positivity]) bk
    linarith [pow_pert_sub_one_le_half hnum.m0_pos hx_lo hnum.m_le_m0 hbk_m]
  exact real_ratio_of_complex_norm_sub_one_le hE_pos hδ_pow hstab

private lemma local_wronskian_ratio_dn2 {t : ℕ} {M m0 w : ℝ} (hreg : InSubintervalRegime t M m0)
    (hu : recenterU (Real.log (t : ℝ)) (stepU0 (Real.log (t : ℝ)) M m0) w ∈
      Set.Icc (1 / (m0 + subWidth (Real.log (t : ℝ)) M)) (1 / m0))
    {ak bk ck : ℕ} (hck1 : 1 ≤ ck) (hck_bk : ck ≤ bk) (hbk_ak : bk ≤ ak)
    (hsum : ak + bk + ck ≤ 3 * mDeg (Real.log (t : ℝ)) m0 + 3)
    (hbc_m : bk + ck ≤ 3 * mDeg (Real.log (t : ℝ)) m0) :
    let L := Real.log (t : ℝ)
    let K := kOrder L m0
    let u_star := recenterU L (stepU0 L M m0) w
    1 / 2 * realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 ≤
      realWronskian (ak + bk + ck)
        (realSystem2 ak bk ck (curveG1 L K u_star) (curveG2 L K u_star)) 0 ∧
    realWronskian (ak + bk + ck)
        (realSystem2 ak bk ck (curveG1 L K u_star) (curveG2 L K u_star)) 0 ≤
      3 / 2 * realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 := by
  intro L K u_star
  have hnum := regimeNum_of_inSubintervalRegime hreg
  obtain ⟨hu_pos, -, hd1, hd2, hbd⟩ :=
    local_perturb_ready hreg hu (by omega : 1 ≤ ak + bk + ck) hsum
  set x_star : ℝ := 1 / u_star
  have hx_lo : m0 ≤ x_star := by
    have h := one_div_le_one_div_of_le hu_pos hu.2
    rwa [one_div_one_div] at h
  have hx_pos : 0 < x_star := lt_of_lt_of_le hnum.m0_pos hx_lo
  have hstab := wronskian_stability_dn2 hck1 hck_bk hbk_ak
    (localPerturb1 L K u_star) (localPerturb2 L K u_star)
    (δ := 120 / x_star) (by positivity) hd1 hd2
    (fun z hz => (hbd z hz).1) (fun z hz => (hbd z hz).2)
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
  have hδ_pow : (1 + (9 / 2 : ℝ) * (120 / x_star)) ^ (bk + ck) - 1 ≤ 1 / 2 :=
    pow_pert_sub_one_le_half hnum.m0_pos hx_lo hnum.m_le_m0 hbc_m
  exact real_ratio_of_complex_norm_sub_one_le hE_pos hδ_pow hstab

/-! ## Proof of `SubintervalBoundProp` (Steps A–D Combined) -/

/-- **Unconditional single-subinterval multiplicity bound (Steps A–D)**: every subinterval
`[m0, m0 + Δ_M]` in the outer mesoscopic regime contains at most
`3 * ⌊(190 / 2701) * log t / m0⌋ + 2` left-half solutions to `C(n, m) = t`. -/
theorem subintervalBoundProp_holds : SubintervalBoundProp := by
  refine ⟨10 ^ 8, fun {t} ht hL3 {M m0} hM hMm0 hm0M hm0 => ?_⟩
  have hreg : InSubintervalRegime t M m0 := ⟨ht, hL3, hM, hMm0, hm0M, hm0⟩
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := subWidth L M
  set m : ℕ := mDeg L m0
  set K : ℕ := kOrder L m0
  set u0 : ℝ := stepU0 L M m0
  let S : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}
  change (S.ncard : ℝ) ≤ 3 * (m : ℝ) + 2
  by_contra hgt
  push Not at hgt
  have hcard : 3 * m + 3 ≤ S.ncard := by
    have hlt_nat : 3 * m + 2 < S.ncard := by exact_mod_cast hgt
    omega
  obtain ⟨xs, ys, hxs_mono, hsol, hI⟩ := extract_subinterval_solutions (by omega : 2 ≤ t) hcard
  have hnum := regimeNum_of_inSubintervalRegime hreg
  have hm100 : 100 ≤ m := by
    have hm_ge := hnum.m_ge
    have : (100 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hu0_pos, hu0_le3550⟩ := stepU0_pos_le hreg
  have hu0_le100 : u0 ≤ 1 / 100 := hu0_le3550.trans (by norm_num)
  have hM_gt1 : 1 < M := by
    have hm0_ge := hnum.m0_ge
    linarith [hreg.hm0M]
  have hL_ge20 : (10 : ℝ) ^ 20 ≤ L := by
    have hL2 := hnum.hL2
    have hsq := hnum.L2_sq_le_L
    nlinarith
  have hΛL2 : (10 : ℝ) ^ 20 * Real.log L ≤ L / m0 := by
    rw [hnum.log_L]
    have hL2 := hnum.hL2
    have h := hnum.hL2Λ
    linarith
  have hmΛ : (m : ℝ) ≤ L / m0 := by
    have h := hnum.hm_le
    have hΛ_ge := hnum.Λ_ge
    unfold epsParam at h
    linarith
  have hm0L : m0 ≤ L := by
    have hm0_pos := hnum.m0_pos
    have h := hnum.m0_le_L
    linarith
  have hlam0_pos : 0 < deriv (gReal L) u0 :=
    lt_trans hnum.L_pos (stepCenter_facts hreg).2.2.1
  rcases stepAB_local_relation hreg rfl xs ys hxs_mono hsol hI with
    ⟨d, hd_lo, hd_res⟩ | ⟨d, hd_lo, hd_res⟩
  · -- Branch 1: `dn = 2` (`(m + 2, m + 1, m)`)
    let idx : Fin (m + 2 + (m + 1) + m) → Fin (3 * m + 3) := Fin.cast (by omega)
    let ws : Fin (m + 2 + (m + 1) + m) → ℝ := fun r => stepNodes L M m0 xs (idx r)
    have hidx_mono : StrictMono idx := fun _ _ hij => hij
    have hws_mono : StrictMono ws := (stepNodes_strictMono hreg xs hxs_mono hI).comp hidx_mono
    have hws_gap : ∀ i j, i < j → L / (5 * M ^ 2) ≤ ws j - ws i := fun i j hij =>
      stepNodes_gap hreg xs hxs_mono hI (hidx_mono hij)
    have hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0) := fun r =>
      abs_stepNodes_le hreg xs hI (idx r)
    let last2 : Fin (m + 2 + (m + 1) + m) := ⟨m + 2 + (m + 1) + m - 1, by omega⟩
    have hw_Icc : ∀ w ∈ Set.Icc (ws 0) (ws last2),
        |w| ≤ (1 / 1000 : ℝ) * (L / m0) ∧
          recenterU L u0 w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := by
      intro w ⟨hw0, hwl⟩
      have habs0 := abs_le.mp (hws_abs 0)
      have habsl := abs_le.mp (hws_abs last2)
      have hw_abs : |w| ≤ (1 / 1000 : ℝ) * (L / m0) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hu0_node := recenterU_stepNodes_mem_Icc hreg xs hI (idx 0)
      have hul_node := recenterU_stepNodes_mem_Icc hreg xs hI (idx last2)
      exact ⟨hw_abs,
        ⟨hu0_node.1.trans (recenterU_mono_of_pos hlam0_pos hw0),
          (recenterU_mono_of_pos hlam0_pos hwl).trans hul_node.2⟩⟩
    refine false_of_local_wronskian_ratio_dn2 hm100 hu0_pos hu0_le100 hM_gt1
      hL_ge20 hΛL2 hmΛ hMm0 hm0L ws hws_mono hws_gap hws_abs
      (fun w hw => lt_of_lt_of_le (by have := hnum.m0_pos; have := hnum.hΔpos; positivity)
        (hw_Icc w hw).2.1)
      (fun w hw => local_alpha_ge_half hreg (hw_Icc w hw).2)
      (fun w hw => by
        unfold recenterBeta
        apply Real.exp_le_exp.mpr
        have habs := abs_le.mp (abs_gReal_sub_le hreg (hw_Icc w hw).1 (hw_Icc w hw).2)
        linarith)
      (fun r => (curveG_node_bounds hreg (hws_abs r)
        (recenterU_stepNodes_mem_Icc hreg xs hI (idx r))).1)
      (fun r => (curveG_node_bounds hreg (hws_abs r)
        (recenterU_stepNodes_mem_Icc hreg xs hI (idx r))).2)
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
        exact local_wronskian_ratio_dn1 hreg (hw_Icc w hw).2 hbk1 hbk_ak
          (show ak + bk ≤ 3 * m + 3 by dsimp [ak, bk]; omega)
          (show bk ≤ 3 * m by dsimp [bk]; omega)
      · have hak : ak = m + 2 := by dsimp [ak]; omega
        have hbk : bk = m + 1 := by dsimp [bk]; omega
        have hck1 : 1 ≤ ck := by dsimp [ck]; omega
        have hck_bk : ck ≤ bk := by dsimp [bk, ck]; omega
        have hbk_ak : bk ≤ ak := by omega
        exact local_wronskian_ratio_dn2 hreg (hw_Icc w hw).2 hck1 hck_bk hbk_ak
          (show ak + bk + ck ≤ 3 * m + 3 by dsimp [ak, bk, ck]; omega)
          (show bk + ck ≤ 3 * m by dsimp [bk, ck]; omega)
  · -- Branch 2: `dn = 1` (`(m + 1, m)`)
    let idx : Fin (m + 1 + m) → Fin (3 * m + 3) := Fin.castLE (by omega)
    let ws : Fin (m + 1 + m) → ℝ := fun r => stepNodes L M m0 xs (idx r)
    have hidx_mono : StrictMono idx := fun _ _ hij => hij
    have hws_mono : StrictMono ws := (stepNodes_strictMono hreg xs hxs_mono hI).comp hidx_mono
    have hws_gap : ∀ i j, i < j → L / (5 * M ^ 2) ≤ ws j - ws i := fun i j hij =>
      stepNodes_gap hreg xs hxs_mono hI (hidx_mono hij)
    have hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0) := fun r =>
      abs_stepNodes_le hreg xs hI (idx r)
    let last1 : Fin (m + 1 + m) := ⟨m + 1 + m - 1, by omega⟩
    have hw_Icc : ∀ w ∈ Set.Icc (ws 0) (ws last1),
        |w| ≤ (1 / 1000 : ℝ) * (L / m0) ∧
          recenterU L u0 w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := by
      intro w ⟨hw0, hwl⟩
      have habs0 := abs_le.mp (hws_abs 0)
      have habsl := abs_le.mp (hws_abs last1)
      have hw_abs : |w| ≤ (1 / 1000 : ℝ) * (L / m0) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hu0_node := recenterU_stepNodes_mem_Icc hreg xs hI (idx 0)
      have hul_node := recenterU_stepNodes_mem_Icc hreg xs hI (idx last1)
      exact ⟨hw_abs,
        ⟨hu0_node.1.trans (recenterU_mono_of_pos hlam0_pos hw0),
          (recenterU_mono_of_pos hlam0_pos hwl).trans hul_node.2⟩⟩
    refine false_of_local_wronskian_ratio_dn1 hm100 hu0_pos hu0_le100 hM_gt1
      hL_ge20 hΛL2 hmΛ hMm0 hm0L ws hws_mono hws_gap hws_abs
      (fun w hw => lt_of_lt_of_le (by have := hnum.m0_pos; have := hnum.hΔpos; positivity)
        (hw_Icc w hw).2.1)
      (fun w hw => local_alpha_ge_half hreg (hw_Icc w hw).2)
      (fun w hw => by
        unfold recenterBeta
        apply Real.exp_le_exp.mpr
        have habs := abs_le.mp (abs_gReal_sub_le hreg (hw_Icc w hw).1 (hw_Icc w hw).2)
        linarith)
      (fun r => (curveG_node_bounds hreg (hws_abs r)
        (recenterU_stepNodes_mem_Icc hreg xs hI (idx r))).1)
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
      exact local_wronskian_ratio_dn1 hreg (hw_Icc w hw).2 hbk1 hbk_ak
        (show ak + bk ≤ 3 * m + 3 by dsimp [ak, bk]; omega)
        (show bk ≤ 3 * m by dsimp [bk]; omega)

end SingmastersConjecture.Outer.SqrtLogBound

namespace SingmastersConjecture.Outer

/-- **Unconditional explicit `√(log t)` bound (`28,400`)**: for all sufficiently large `t`,
the number `N(t)` of representations `C(n, m) = t` in Pascal's triangle satisfies
`N(t) ≤ 28400 * √(log t)`. -/
theorem multiplicity_le_28400_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 28400 * Real.sqrt (Real.log (t : ℝ)) :=
  SqrtLogBound.multiplicity_le_28400_sqrt_log_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds

/-- **Unconditional explicit `√(log t)` bound (`30,000`)**: for all sufficiently large `t`,
`N(t) ≤ 30000 * √(log t)`. -/
theorem multiplicity_le_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 30000 * Real.sqrt (Real.log (t : ℝ)) :=
  SqrtLogBound.multiplicity_le_30000_sqrt_log_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds

/-- **Unconditional asymptotic `O(√(log t))` bound**: `N(t) = O(√(log t))` as `t → ∞`,
breaking Abbott–Erdős–Hanson's 1974 record `O(log t / log log t)`. -/
theorem multiplicity_isBigO_sqrt_log :
    (fun t : ℕ => (N t : ℝ)) =O[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) :=
  SqrtLogBound.multiplicity_isBigO_sqrt_log_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds

/-- **Conditional `o(√(log t))` bound under `BulkSmoothnessHypothesis`**: combining the
unconditional `√(log t)` tail bound on `[C * √(log t), M_0]` (`tailCoeff C → 0` as `C → ∞`)
with the `BS(A)` arithmetic compression bound on `[2, C * √(log t)]` yields
`N(t) = o(√(log t))`. -/
theorem multiplicity_isLittleO_sqrt_log_of_BS (hBS : BulkSmoothnessHypothesis) :
    (fun t : ℕ => (N t : ℝ)) =o[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) :=
  SqrtLogBound.multiplicity_isLittleO_sqrt_log_of_BS_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds hBS

end SingmastersConjecture.Outer
