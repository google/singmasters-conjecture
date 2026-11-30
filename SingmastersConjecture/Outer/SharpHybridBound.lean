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
public import SingmastersConjecture.Outer.SqrtLogBound.SharpStepAB1
public import SingmastersConjecture.Outer.SharpSqrtLogBound

/-!
# Sharp Unconditional `N(t) ≤ 420 * √(log t)` Hybrid Bound (Milestone 2)

This module combines the linear (`d_n = 1`, `2 * m + 1` nodes) subinterval bound from
`SharpStepAB1.lean` on `[42 * √L, 2688 * √L]` (summed via uniform subintervals of width
`93 / 5000 * √L` and telescoping logarithms) with the sharp quadratic (`d_n = 2`) geometric-shell
tail bound `sharp_tail_bound` from `SharpSqrtLogBound.lean` above `2688 * √L` to prove:

* `SingmastersConjecture.Outer.multiplicity_le_420_sqrt_log`: `N(t) ≤ 420 * √(log t)`
* `SingmastersConjecture.Outer.multiplicity_le_436_sqrt_log`: `N(t) ≤ 436 * √(log t)`

unconditionally, without modifying any existing definition or theorem in `SqrtLogBound.lean` or
`SharpSqrtLogBound.lean`.
-/

@[expose] public section

open Complex Metric

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 1: Local Perturbation, Wronskian Stability, and `d_n = 1` Subinterval Bound -/

private lemma sharp1_extract_subinterval_solutions {t : ℕ} {m0 Δ : ℝ} {N : ℕ} (ht : 2 ≤ t)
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

private lemma sharp1_recenterU_stepNodes_mem_Icc {t : ℕ} {m0 : ℝ}
    (hreg : InSharp1SubintervalRegime t m0) {n : ℕ} (xs : Fin n → ℕ)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + sharp1SubWidth (Real.log (t : ℝ))))
    (r : Fin n) :
    recenterU (Real.log (t : ℝ)) (sharp1StepU0 (Real.log (t : ℝ)) m0)
        (sharp1StepNodes (Real.log (t : ℝ)) m0 xs r) ∈
      Set.Icc (1 / (m0 + sharp1SubWidth (Real.log (t : ℝ)))) (1 / m0) := by
  set L : ℝ := Real.log (t : ℝ)
  have hnum := sharp1RegimeNum_of_inRegime hreg
  have hm0_pos : 0 < m0 := hnum.hm0pos
  have hlam0_gt : L < sharp1StepLam0 L m0 := (sharp1StepCenter_facts hreg).2.2.1
  have hlam0_ne : deriv (gReal L) (sharp1StepU0 L m0) ≠ 0 := by
    change sharp1StepLam0 L m0 ≠ 0
    linarith [hnum.L_pos]
  have heq : recenterU L (sharp1StepU0 L m0) (sharp1StepNodes L m0 xs r) =
      1 / (xs (Fin.rev r) : ℝ) := by
    unfold recenterU sharp1StepNodes
    change sharp1StepU0 L m0 +
      deriv (gReal L) (sharp1StepU0 L m0) * (1 / (xs (Fin.rev r) : ℝ) - sharp1StepU0 L m0) /
        deriv (gReal L) (sharp1StepU0 L m0) = _
    field_simp [hlam0_ne]
    ring
  rw [heq]
  obtain ⟨hlo, hhi⟩ := hI (Fin.rev r)
  have hx_pos : 0 < (xs (Fin.rev r) : ℝ) := lt_of_lt_of_le hm0_pos hlo
  exact ⟨one_div_le_one_div_of_le hx_pos hhi, one_div_le_one_div_of_le hm0_pos hlo⟩

private lemma sharp1_recenterU_mono_of_pos {L u0 w1 w2 : ℝ} (hlam : 0 < deriv (gReal L) u0)
    (hw : w1 ≤ w2) : recenterU L u0 w1 ≤ recenterU L u0 w2 := by
  unfold recenterU
  have hdiv : w1 / deriv (gReal L) u0 ≤ w2 / deriv (gReal L) u0 :=
    div_le_div_of_nonneg_right hw hlam.le
  linarith

private lemma sharp1_stepU0_mem_Icc {t : ℕ} {m0 : ℝ} (hreg : InSharp1SubintervalRegime t m0) :
    sharp1StepU0 (Real.log (t : ℝ)) m0 ∈
      Set.Icc (1 / (m0 + sharp1SubWidth (Real.log (t : ℝ)))) (1 / m0) := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := sharp1SubWidth L
  have hnum := sharp1RegimeNum_of_inRegime hreg
  have hm0_pos : 0 < m0 := hnum.hm0pos
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  obtain ⟨hx0_lo, hx0_hi, -, -⟩ := sharp1StepCenter_facts hreg
  have hx0_ge_m0 : m0 ≤ (sharp1StepCenter L m0 : ℝ) := by
    have h1 := hnum.Δ_ge
    linarith
  have hx0_pos : 0 < (sharp1StepCenter L m0 : ℝ) := lt_of_lt_of_le hm0_pos hx0_ge_m0
  have hx0_le : (sharp1StepCenter L m0 : ℝ) ≤ m0 + Δ := by linarith
  unfold sharp1StepU0
  exact ⟨one_div_le_one_div_of_le hx0_pos hx0_le,
    one_div_le_one_div_of_le hm0_pos hx0_ge_m0⟩

private lemma sharp1_local_alpha_ge_half {t : ℕ} {m0 w : ℝ}
    (hreg : InSharp1SubintervalRegime t m0)
    (hu : recenterU (Real.log (t : ℝ)) (sharp1StepU0 (Real.log (t : ℝ)) m0) w ∈
      Set.Icc (1 / (m0 + sharp1SubWidth (Real.log (t : ℝ)))) (1 / m0)) :
    1 / 2 ≤ recenterAlpha (Real.log (t : ℝ)) (sharp1StepU0 (Real.log (t : ℝ)) m0) w := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := sharp1SubWidth L
  set u0 : ℝ := sharp1StepU0 L m0
  set u_star : ℝ := recenterU L u0 w
  have hnum := sharp1RegimeNum_of_inRegime hreg
  have hm0_ge : (10 : ℝ) ^ 73 ≤ m0 := hnum.m0_ge
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hL_pos : 0 < L := hnum.L_pos
  have hu0_mem : u0 ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := sharp1_stepU0_mem_Icc hreg
  have h_pos_mem : ∀ x ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0), 0 < x ∧ x ≤ 1 := fun x hx =>
    ⟨lt_of_lt_of_le (by positivity) hx.1,
      hx.2.trans (by rw [div_le_one (by linarith)]; linarith)⟩
  have h2x_mem : ∀ x ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0), 2 / x ≤ L := by
    intro x hx
    have h1x : 1 / x ≤ m0 + Δ := by
      have := one_div_le_one_div_of_le (by positivity) hx.1
      rwa [one_div_one_div] at this
    have h2x : 2 / x = 2 * (1 / x) := by ring
    have hΔ_le := hnum.Δ_le_m0
    have hm0_le := hnum.m0_le_L
    linarith
  have h_lo := lt_deriv_gReal L (h_pos_mem u_star hu).1 (h_pos_mem u_star hu).2
  have h_hi := deriv_gReal_lt_two_mul (h_pos_mem u0 hu0_mem).1 (h_pos_mem u0 hu0_mem).2
    (h2x_mem u0 hu0_mem)
  unfold recenterAlpha
  rw [le_div_iff₀ (lt_trans hL_pos (lt_deriv_gReal L (h_pos_mem u0 hu0_mem).1
    (h_pos_mem u0 hu0_mem).2))]
  linarith

private lemma sharp1_abs_gReal_sub_le {t : ℕ} {m0 w : ℝ}
    (hreg : InSharp1SubintervalRegime t m0)
    (hw_abs : |w| ≤ (1 / 1000 : ℝ) * (Real.log (t : ℝ) / m0))
    (hu : recenterU (Real.log (t : ℝ)) (sharp1StepU0 (Real.log (t : ℝ)) m0) w ∈
      Set.Icc (1 / (m0 + sharp1SubWidth (Real.log (t : ℝ)))) (1 / m0)) :
    |gReal (Real.log (t : ℝ))
        (recenterU (Real.log (t : ℝ)) (sharp1StepU0 (Real.log (t : ℝ)) m0) w) -
      gReal (Real.log (t : ℝ)) (sharp1StepU0 (Real.log (t : ℝ)) m0)| ≤
      (1 / 500 : ℝ) * (Real.log (t : ℝ) / m0) := by
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := sharp1SubWidth L
  set u0 : ℝ := sharp1StepU0 L m0
  set u_star : ℝ := recenterU L u0 w
  have hnum := sharp1RegimeNum_of_inRegime hreg
  have hm0_ge : (10 : ℝ) ^ 73 ≤ m0 := hnum.m0_ge
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hΔ_le : Δ ≤ 45 / 10 ^ 5 * m0 := hnum.Δ_le_m0
  have hm0_le_L : (10 : ℝ) ^ 95 * m0 ≤ L := hnum.m0_le_L
  have hL_pos : 0 < L := hnum.L_pos
  have hu0_mem : u0 ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := sharp1_stepU0_mem_Icc hreg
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
  obtain ⟨-, -, hlam0_gt, -⟩ := sharp1StepCenter_facts hreg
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

private lemma sharp1_local_perturb_ready {t : ℕ} {m0 w : ℝ}
    (hreg : InSharp1SubintervalRegime t m0)
    (hu : recenterU (Real.log (t : ℝ)) (sharp1StepU0 (Real.log (t : ℝ)) m0) w ∈
      Set.Icc (1 / (m0 + sharp1SubWidth (Real.log (t : ℝ)))) (1 / m0))
    {k : ℕ} (hk1 : 1 ≤ k) (hk_hi : k ≤ 2 * sharp1MDeg (Real.log (t : ℝ)) m0 + 1) :
    let L := Real.log (t : ℝ)
    let K := sharp1KOrder L m0
    let u_star := recenterU L (sharp1StepU0 L m0) w
    let ρ0 := (47 / 20 : ℝ) * (k : ℝ)
    0 < u_star ∧ u_star ≤ 1 / 92 ∧
      DifferentiableOn ℂ (localPerturb1 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
        ‖localPerturb1 L K u_star ζ‖ ≤ (861 / 100 : ℝ) / (1 / u_star) := by
  intro L K u_star ρ0
  set Δ : ℝ := sharp1SubWidth L
  set m : ℕ := sharp1MDeg L m0
  set Λ : ℝ := L / m0
  have hnum := sharp1RegimeNum_of_inRegime hreg
  have hm0_pos : 0 < m0 := hnum.hm0pos
  have hm0_ge : (10 : ℝ) ^ 73 ≤ m0 := hnum.m0_ge
  have hΔ_pos : 0 < Δ := hnum.hΔpos
  have hΔ_le : Δ ≤ 45 / 10 ^ 5 * m0 := hnum.Δ_le_m0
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
  have hu_le92 : u_star ≤ 1 / 92 := hu.2.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by linarith))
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
    have hu_lo : (10 ^ 5 / (10 ^ 5 + 45) : ℝ) * (1 / m0) ≤ u_star := by
      have h1 : m0 + Δ ≤ ((10 ^ 5 + 45) / 10 ^ 5 : ℝ) * m0 := by linarith
      have h2 : 1 / (((10 ^ 5 + 45) / 10 ^ 5 : ℝ) * m0) ≤ 1 / (m0 + Δ) :=
        one_div_le_one_div_of_le (by positivity) h1
      have h3 : (10 ^ 5 / (10 ^ 5 + 45) : ℝ) * (1 / m0) =
          1 / (((10 ^ 5 + 45) / 10 ^ 5 : ℝ) * m0) := by
        field_simp [hm0_pos.ne']
      exact (h3 ▸ h2).trans hu.1
    have hprod_lo : (97 / 100 : ℝ) * (10 ^ 5 / (10 ^ 5 + 45) : ℝ) * Λ ≤
        (97 / 100 : ℝ) * u_star * deriv (gReal L) u_star := by
      calc (97 / 100 : ℝ) * (10 ^ 5 / (10 ^ 5 + 45) : ℝ) * Λ
          = (97 / 100 : ℝ) * (((10 ^ 5 / (10 ^ 5 + 45) : ℝ) * (1 / m0)) * L) := by
            dsimp only [Λ]; ring
        _ ≤ (97 / 100 : ℝ) * (u_star * deriv (gReal L) u_star) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hu_lo hlam_gt.le hL_pos.le hu_pos.le) (by norm_num)
        _ = (97 / 100 : ℝ) * u_star * deriv (gReal L) u_star := by ring
    have hkR : (k : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hk_hi
    have hm_le : (m : ℝ) ≤ (103 / 500 : ℝ) * Λ := hnum.hm_le
    have hρ0_mid : ρ0 ≤ (97 / 100 : ℝ) * (10 ^ 5 / (10 ^ 5 + 45) : ℝ) * Λ := by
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
  obtain ⟨hd1, -, -, -, hbd⟩ := localPerturb_bounds_gen (η := 97 / 100) (s_eta := 6 / 25)
    (x_min := 92) (C2 := 1681 / 100) (Rg_bd := 791 / 100) (p1_bd := 861 / 100)
    (p2_bd := 1803 / 100) hK1 hu_pos (by norm_num) hu_le92 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hL_ratio hρ0_pos hρ0_le hsmall
  exact ⟨hu_pos, hu_le92, hd1, fun ζ hζ => (hbd ζ hζ).1⟩

private lemma sharp1_pow_pert_sub_one_le_half {L m0 x_star : ℝ} {m n : ℕ}
    (hm0_ge : (10 : ℝ) ^ 73 ≤ m0) (hx_lo : m0 ≤ x_star) (hL_sq : 42 ^ 2 * L ≤ m0 ^ 2)
    (hm_le : (m : ℝ) ≤ (103 / 500 : ℝ) * (L / m0)) (hn : n ≤ m + 1) :
    (1 + (230 : ℝ) * ((861 / 100 : ℝ) / x_star)) ^ n - 1 ≤ 1 / 2 := by
  have hm0_pos : 0 < m0 := by linarith
  have hx_pos : 0 < x_star := lt_of_lt_of_le hm0_pos hx_lo
  have hδ_le : (861 / 100 : ℝ) / x_star ≤ (861 / 100 : ℝ) / m0 :=
    div_le_div_of_nonneg_left (by norm_num) hm0_pos hx_lo
  have hbase : 1 + (230 : ℝ) * ((861 / 100 : ℝ) / x_star) ≤ Real.exp (19803 / 10 / m0) := by
    calc 1 + (230 : ℝ) * ((861 / 100 : ℝ) / x_star)
        ≤ 1 + (230 : ℝ) * ((861 / 100 : ℝ) / m0) := by linarith
      _ = 19803 / 10 / m0 + 1 := by ring
      _ ≤ Real.exp (19803 / 10 / m0) := Real.add_one_le_exp _
  have hm_m0 : (m : ℝ) / m0 ≤ 117 / 10 ^ 6 := by
    rw [div_le_iff₀ hm0_pos]
    have h1 : (m : ℝ) * m0 ≤ (103 / 500 : ℝ) * L := by
      have h := mul_le_mul_of_nonneg_right hm_le hm0_pos.le
      have hcancel : L / m0 * m0 = L := div_mul_cancel₀ L hm0_pos.ne'
      linarith
    have h2 : (103 / 500 : ℝ) * L ≤ (117 / 10 ^ 6 : ℝ) * m0 ^ 2 := by nlinarith
    have h3 : (m : ℝ) * m0 ≤ (117 / 10 ^ 6 : ℝ) * m0 * m0 := by linarith
    exact le_of_mul_le_mul_right h3 hm0_pos
  have hpow : (1 + (230 : ℝ) * ((861 / 100 : ℝ) / x_star)) ^ n ≤ Real.exp (1 / 3 : ℝ) := by
    calc (1 + (230 : ℝ) * ((861 / 100 : ℝ) / x_star)) ^ n
        ≤ Real.exp (19803 / 10 / m0) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ = Real.exp ((n : ℝ) * (19803 / 10 / m0)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 3 : ℝ) := by
          apply Real.exp_le_exp.mpr
          have hnR : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hn
          have h1 : (n : ℝ) * (19803 / 10 / m0) ≤ ((m : ℝ) + 1) * (19803 / 10 / m0) :=
            mul_le_mul_of_nonneg_right hnR (by positivity)
          have h2 : ((m : ℝ) + 1) * (19803 / 10 / m0) =
              19803 / 10 * ((m : ℝ) / m0) + 19803 / 10 / m0 := by ring
          have h3 : 19803 / 10 / m0 ≤ 1 / 10 ^ 5 := by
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

private lemma sharp1_curveG1_node_bound {t : ℕ} {m0 w : ℝ}
    (hreg : InSharp1SubintervalRegime t m0)
    (hw_abs : |w| ≤ (1 / 1000 : ℝ) * (Real.log (t : ℝ) / m0))
    (hu : recenterU (Real.log (t : ℝ)) (sharp1StepU0 (Real.log (t : ℝ)) m0) w ∈
      Set.Icc (1 / (m0 + sharp1SubWidth (Real.log (t : ℝ)))) (1 / m0)) :
    |curveG1 (Real.log (t : ℝ)) (sharp1KOrder (Real.log (t : ℝ)) m0)
        (sharp1StepU0 (Real.log (t : ℝ)) m0) w| ≤
      4 * Real.exp ((1 / 500 : ℝ) * (Real.log (t : ℝ) / m0)) := by
  set L : ℝ := Real.log (t : ℝ)
  set K : ℕ := sharp1KOrder L m0
  set u0 : ℝ := sharp1StepU0 L m0
  set u_star : ℝ := recenterU L u0 w
  have hnum := sharp1RegimeNum_of_inRegime hreg
  have hm0_ge : (10 : ℝ) ^ 73 ≤ m0 := hnum.m0_ge
  have hL_pos : 0 < L := hnum.L_pos
  have hu0_pos : 0 < u0 := (sharp1StepU0_pos_le hreg).1
  have hlam0_pos : 0 < deriv (gReal L) u0 :=
    lt_trans hL_pos (sharp1StepCenter_facts hreg).2.2.1
  obtain ⟨hu_pos, hu92, -, hbd⟩ :=
    sharp1_local_perturb_ready hreg hu (k := 1) le_rfl (by omega)
  have hlam_star_pos : 0 < deriv (gReal L) u_star :=
    lt_trans hL_pos (lt_deriv_gReal L hu_pos (hu92.trans (by norm_num)))
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) ((47 / 20 : ℝ) * ((1 : ℕ) : ℝ)) :=
    mem_closedBall_self (by positivity)
  have hΦ1 := hbd 0 h0_mem
  have hx_lo : m0 ≤ 1 / u_star := by
    have h := one_div_le_one_div_of_le hu_pos hu.2
    rwa [one_div_one_div] at h
  have h861 : (861 / 100 : ℝ) / (1 / u_star) ≤ 1 := by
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
  have hβ_pos : 0 < recenterBeta L u0 w := Real.exp_pos _
  have hβ_hi : recenterBeta L u0 w ≤ Real.exp ((1 / 500 : ℝ) * (L / m0)) := by
    unfold recenterBeta
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (sharp1_abs_gReal_sub_le hreg hw_abs hu))
  have he1 : curveG1 L K u0 w = recenterBeta L u0 w * curveG1 L K u_star 0 := by
    simpa [u_star] using curveG1_recenter L K hu0_pos hlam0_pos hu_pos hlam_star_pos 0
  rw [he1, abs_mul, abs_of_pos hβ_pos]
  calc recenterBeta L u0 w * |curveG1 L K u_star 0|
      ≤ Real.exp ((1 / 500 : ℝ) * (L / m0)) * 2 :=
        mul_le_mul hβ_hi hG1_0 (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ 4 * Real.exp ((1 / 500 : ℝ) * (L / m0)) := by
        linarith [Real.exp_pos ((1 / 500 : ℝ) * (L / m0))]

private lemma sharp1_local_wronskian_ratio_dn1 {t : ℕ} {m0 w : ℝ}
    (hreg : InSharp1SubintervalRegime t m0)
    (hu : recenterU (Real.log (t : ℝ)) (sharp1StepU0 (Real.log (t : ℝ)) m0) w ∈
      Set.Icc (1 / (m0 + sharp1SubWidth (Real.log (t : ℝ)))) (1 / m0))
    {ak bk : ℕ} (hbk1 : 1 ≤ bk) (hbk_ak : bk ≤ ak)
    (hsum : ak + bk ≤ 2 * sharp1MDeg (Real.log (t : ℝ)) m0 + 1)
    (hbk_m : bk ≤ sharp1MDeg (Real.log (t : ℝ)) m0 + 1) :
    let L := Real.log (t : ℝ)
    let K := sharp1KOrder L m0
    let u_star := recenterU L (sharp1StepU0 L m0) w
    1 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 ≤
      realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 ∧
    realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 ≤
      3 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 := by
  intro L K u_star
  have hnum := sharp1RegimeNum_of_inRegime hreg
  obtain ⟨hu_pos, -, hd1, hbd⟩ :=
    sharp1_local_perturb_ready hreg hu (by omega : 1 ≤ ak + bk) hsum
  set x_star : ℝ := 1 / u_star
  have hx_lo : m0 ≤ x_star := by
    have h := one_div_le_one_div_of_le hu_pos hu.2
    rwa [one_div_one_div] at h
  have hstab := wronskian_stability_dn1_gen hbk1 hbk_ak (9 / 4) (47 / 20) 230
    (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (localPerturb1 L K u_star) (δ := (861 / 100 : ℝ) / x_star) (by positivity) hd1 hbd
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
  have hδ_pow : (1 + (230 : ℝ) * ((861 / 100 : ℝ) / x_star)) ^ bk - 1 ≤ 1 / 2 :=
    sharp1_pow_pert_sub_one_le_half hnum.m0_ge hx_lo hnum.hL_m0_sq hnum.hm_le hbk_m
  exact real_ratio_of_complex_norm_sub_one_le hE_pos hδ_pow hstab

/-- **Linear (`d_n = 1`) unconditional subinterval bound (`C₁ = 42`)**: for `42 √L ≤ m0` and
`m0 ≤ 32 L / (log L)^(4/3)`, every subinterval `[m0, m0 + (93 / 5000) √L]` has at most
`2 ⌊(103 / 500) L / m0⌋` left-half representations. -/
theorem sharp1SubintervalBoundProp_holds :
    ∃ L3_min : ℝ, ∀ {t : ℕ}, 16 ≤ t →
      L3_min ≤ Real.log (Real.log (Real.log (t : ℝ))) →
      ∀ {m0 : ℝ},
        42 * Real.sqrt (Real.log (t : ℝ)) ≤ m0 →
        m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) →
        ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ m0 + (93 / 5000 : ℝ) * Real.sqrt (Real.log (t : ℝ))}.ncard : ℝ) ≤
          2 * (Nat.floor ((103 / 500 : ℝ) * Real.log (t : ℝ) / m0) : ℝ) := by
  refine ⟨10 ^ 8, fun {t} ht hL3 {m0} hm0_lo hm0 => ?_⟩
  have hreg : InSharp1SubintervalRegime t m0 := ⟨ht, hL3, hm0_lo, hm0⟩
  set L : ℝ := Real.log (t : ℝ)
  set Δ : ℝ := sharp1SubWidth L
  set m : ℕ := sharp1MDeg L m0
  set K : ℕ := sharp1KOrder L m0
  set u0 : ℝ := sharp1StepU0 L m0
  let S : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}
  change (S.ncard : ℝ) ≤ 2 * (m : ℝ)
  by_contra hgt
  push Not at hgt
  have hcard : 2 * m + 1 ≤ S.ncard := by
    have hlt_nat : 2 * m < S.ncard := by exact_mod_cast hgt
    omega
  obtain ⟨xs, ys, hxs_mono, hsol, hI⟩ :=
    sharp1_extract_subinterval_solutions (by omega : 2 ≤ t) hcard
  have hnum := sharp1RegimeNum_of_inRegime hreg
  have hm100 : 100 ≤ m := by
    have hm_ge := hnum.m_ge
    have : (100 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hu0_pos, _⟩ := sharp1StepU0_pos_le hreg
  have hu0_le100 : u0 ≤ 1 / 100 := by
    obtain ⟨hlo, hhi, -, -⟩ := sharp1StepCenter_facts hreg
    have hm0_ge := hnum.m0_ge
    have hΔ_ge := hnum.Δ_ge
    have hx0_pos : 0 < (sharp1StepCenter L m0 : ℝ) := by linarith
    unfold u0 sharp1StepU0
    rw [div_le_div_iff₀ hx0_pos (by norm_num)]
    linarith
  have hm0_gt1 : 1 < m0 := by
    have hm0_ge := hnum.m0_ge
    linarith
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
    unfold sharp1Eps at h
    linarith
  have hm0L : m0 ≤ L := by
    have hm0_pos := hnum.hm0pos
    have h := hnum.m0_le_L
    linarith
  have hlam0_pos : 0 < deriv (gReal L) u0 :=
    lt_trans hnum.L_pos (sharp1StepCenter_facts hreg).2.2.1
  obtain ⟨d, hd_lo, hd_res⟩ := sharp1StepAB_local_relation hreg rfl xs ys hxs_mono hsol hI
  let idx : Fin (m + 1 + m) → Fin (2 * m + 1) := Fin.cast (by omega)
  let ws : Fin (m + 1 + m) → ℝ := fun r => sharp1StepNodes L m0 xs (idx r)
  have hidx_mono : StrictMono idx := fun _ _ hij => hij
  have hws_mono : StrictMono ws :=
    (sharp1StepNodes_strictMono hreg xs hxs_mono hI).comp hidx_mono
  have hws_gap : ∀ i j, i < j → L / (5 * m0 ^ 2) ≤ ws j - ws i := fun i j hij =>
    sharp1StepNodes_gap hreg xs hxs_mono hI (hidx_mono hij)
  have hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0) := fun r =>
    abs_sharp1StepNodes_le hreg xs hI (idx r)
  let last1 : Fin (m + 1 + m) := ⟨m + 1 + m - 1, by omega⟩
  have hw_Icc : ∀ w ∈ Set.Icc (ws 0) (ws last1),
      |w| ≤ (1 / 1000 : ℝ) * (L / m0) ∧
        recenterU L u0 w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := by
    intro w ⟨hw0, hwl⟩
    have habs0 := abs_le.mp (hws_abs 0)
    have habsl := abs_le.mp (hws_abs last1)
    have hw_abs : |w| ≤ (1 / 1000 : ℝ) * (L / m0) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hu0_node := sharp1_recenterU_stepNodes_mem_Icc hreg xs hI (idx 0)
    have hul_node := sharp1_recenterU_stepNodes_mem_Icc hreg xs hI (idx last1)
    exact ⟨hw_abs,
      ⟨hu0_node.1.trans (sharp1_recenterU_mono_of_pos hlam0_pos hw0),
        (sharp1_recenterU_mono_of_pos hlam0_pos hwl).trans hul_node.2⟩⟩
  refine false_of_local_wronskian_ratio_dn1 hm100 hu0_pos hu0_le100 hm0_gt1
    hL_ge20 hΛL2 hmΛ le_rfl hm0L ws hws_mono hws_gap hws_abs
    (fun w hw => lt_of_lt_of_le (by have := hnum.hm0pos; have := hnum.hΔpos; positivity)
      (hw_Icc w hw).2.1)
    (fun w hw => sharp1_local_alpha_ge_half hreg (hw_Icc w hw).2)
    (fun w hw => by
      unfold recenterBeta
      apply Real.exp_le_exp.mpr
      have habs := abs_le.mp (sharp1_abs_gReal_sub_le hreg (hw_Icc w hw).1 (hw_Icc w hw).2)
      linarith)
    (fun r => sharp1_curveG1_node_bound hreg (hws_abs r)
      (sharp1_recenterU_stepNodes_mem_Icc hreg xs hI (idx r)))
    (fun w hw k hk hk1 => ?_) d hd_lo hd_res
  intro ak bk
  by_cases hk_a : k ≤ m + 1
  · have hbk0 : bk = 0 := by dsimp [bk]; omega
    rw [hbk0]
    have hsys : realSystem1 ak 0 (curveG1 L K (recenterU L u0 w)) =
        realSystem1 ak 0 Real.exp := by
      rw [realSystem1_eq_realSystem2_zero ak 0 _ (curveG2 L K (recenterU L u0 w)),
        realSystem2_zero_zero ak _ _ _ _,
        realSystem1_eq_realSystem2_zero ak 0 _ (fun z => Real.exp (2 * z))]
    rw [hsys]
    have hE_pos : 0 < realWronskian (ak + 0) (realSystem1 ak 0 Real.exp) 0 := by
      rw [realSystem1_eq_realSystem2_zero ak 0 Real.exp (fun z => Real.exp (2 * z))]
      change 0 < realWronskian (ak + 0 + 0) (realExpSystem2 ak 0 0) 0
      rw [realWronskian_realExpSystem2]
      positivity
    exact ⟨by linarith, by linarith⟩
  · have hbk1 : 1 ≤ bk := by dsimp [bk]; omega
    have hbk_ak : bk ≤ ak := by dsimp [ak, bk]; omega
    exact sharp1_local_wronskian_ratio_dn1 hreg (hw_Icc w hw).2 hbk1 hbk_ak
      (show ak + bk ≤ 2 * m + 1 by dsimp [ak, bk]; omega)
      (show bk ≤ m + 1 by dsimp [bk]; omega)

/-! ## Section 2: Uniform Telescoping Window `[42 √L, 2688 √L]` + Hybrid Tail -/

private lemma sharp_q_rpow_lt_hyb : (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) ≤ 9898 / 10000 := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast ((32 / 33 : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma sharp_2688_rpow_third : (139 / 10 : ℝ) ≤ (2688 : ℝ) ^ ((1 : ℝ) / 3) := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast ((2688 : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma sharpTailCoeff_2688_le : sharpTailCoeff 2688 ≤ 755 / 10 := by
  have h1 : (2688 : ℝ) ^ (-(1 : ℝ) / 3) ≤ 10 / 139 := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
    calc ((2688 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ≤ (139 / 10 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) sharp_2688_rpow_third
      _ = 10 / 139 := by norm_num
  have hq : 0 < 1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) := by linarith [sharp_q_rpow_lt_hyb]
  have h2 : (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ≤ (1 - 9898 / 10000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [sharp_q_rpow_lt_hyb])
  have hc_pos : (0 : ℝ) ≤ 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) := by
    norm_num
  have hm1 : 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
      (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) ≤
      3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
        (1 - 9898 / 10000 : ℝ) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h2 hc_pos
  have hmain : 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
      (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) * (2688 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
        (1 - 9898 / 10000 : ℝ) * (10 / 139 : ℝ) :=
    mul_le_mul hm1 h1 (by positivity) (by norm_num)
  unfold sharpTailCoeff
  linarith

private lemma sharp1_exists_grid :
    ∃ M : ℕ, (4410000 / 31 : ℝ) < ((M + 1 : ℕ) : ℝ) ∧
      42 + (M : ℝ) * (93 / 5000) ≤ 2688 :=
  ⟨142258, by norm_num, by norm_num⟩

private lemma sharp1_harmonic_sum_le {M : ℕ} (hM_hi : 42 + (M : ℝ) * (93 / 5000) ≤ 2688) :
    ∑ k ∈ Finset.range (M + 1),
        2 * (103 / 500 : ℝ) / (42 + (k : ℝ) * (93 / 5000)) ≤ 922 / 10 := by
  let a : ℕ → ℝ := fun k => 42 + (k : ℝ) * (93 / 5000)
  have ha_pos : ∀ k, 0 < a k := fun k => by dsimp [a]; positivity
  have hstep : ∀ k : ℕ,
      (93 / 5000 : ℝ) / a (k + 1) ≤ Real.log (a (k + 1)) - Real.log (a k) := by
    intro k
    have hk0 : 0 < a k := ha_pos k
    have hk1 : 0 < a (k + 1) := ha_pos (k + 1)
    have hdiv : 0 < a k / a (k + 1) := div_pos hk0 hk1
    have hlog := Real.log_le_sub_one_of_pos hdiv
    rw [Real.log_div hk0.ne' hk1.ne'] at hlog
    have e : a (k + 1) - a k = 93 / 5000 := by
      dsimp [a]
      push_cast
      ring
    have e2 : 1 - a k / a (k + 1) = (93 / 5000 : ℝ) / a (k + 1) := by
      rw [← e]
      field_simp [hk1.ne']
    linarith
  have htail : ∑ k ∈ Finset.range M, (93 / 5000 : ℝ) / a (k + 1) ≤ 6 * Real.log 2 := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range M) => hstep k
    rw [Finset.sum_range_sub (fun k => Real.log (a k)) M] at h1
    have ha0 : a 0 = 42 := by dsimp [a]; simp
    have ha_hi : a M ≤ 2688 := by dsimp [a]; exact hM_hi
    have hlog_hi : Real.log (a M) - Real.log (a 0) ≤ 6 * Real.log 2 := by
      have hle : Real.log (a M) ≤ Real.log 2688 := Real.log_le_log (ha_pos M) ha_hi
      have h6 : Real.log (2688 : ℝ) - Real.log (42 : ℝ) = 6 * Real.log 2 := by
        rw [← Real.log_div (by norm_num) (by norm_num),
          show (2688 : ℝ) / 42 = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]
        push_cast
        ring
      rw [ha0]
      linarith
    exact h1.trans hlog_hi
  have hsplit : ∑ k ∈ Finset.range (M + 1), 2 * (103 / 500 : ℝ) / a k =
      2 * (103 / 500 : ℝ) / a 0 +
        (2 * (103 / 500 : ℝ) / (93 / 5000 : ℝ)) *
          ∑ k ∈ Finset.range M, (93 / 5000 : ℝ) / a (k + 1) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have e : ∑ k ∈ Finset.range M,
          2 * (103 / 500 : ℝ) / (93 / 5000 : ℝ) * ((93 / 5000 : ℝ) / a (k + 1)) =
        ∑ k ∈ Finset.range M, 2 * (103 / 500 : ℝ) / a (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e, add_comm]
  have ha0 : a 0 = 42 := by dsimp [a]; simp
  have hlog2 := Real.log_two_lt_d9
  have hcoef_pos : (0 : ℝ) ≤ 2 * (103 / 500 : ℝ) / (93 / 5000 : ℝ) := by norm_num
  have hm := mul_le_mul_of_nonneg_left htail hcoef_pos
  change ∑ k ∈ Finset.range (M + 1), 2 * (103 / 500 : ℝ) / a k ≤ 922 / 10
  rw [hsplit, ha0]
  linarith

private lemma sharp1_tile_cover_bound {t M : ℕ} (ht : 2 ≤ t) {L s : ℝ} (hs0 : 0 < s)
    (hLs : L = s * s) (hgrid : (4410000 / 31 : ℝ) < ((M + 1 : ℕ) : ℝ))
    (hM_hi : 42 + (M : ℝ) * (93 / 5000) ≤ 2688)
    (hpiece_fn : ∀ m0 : ℝ, 42 * s ≤ m0 → m0 ≤ 2688 * s →
      ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧
        (p.2 : ℝ) ≤ m0 + (93 / 5000 : ℝ) * s}.ncard : ℝ) ≤
        2 * (Nat.floor ((103 / 500 : ℝ) * L / m0) : ℝ)) :
    ({p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s}.ncard : ℝ) ≤
      (922 / 10 : ℝ) * s := by
  have hΔpos : 0 < (93 / 5000 : ℝ) * s := by positivity
  let m0s : ℕ → ℝ := fun k => (42 + (k : ℝ) * (93 / 5000)) * s
  let blk : ℕ → Set (ℕ × ℕ) := fun k =>
    {p ∈ leftHalfSet t | m0s k ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0s k + (93 / 5000 : ℝ) * s}
  have hcover : {p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s} ⊆
      ⋃ k ∈ Finset.range (M + 1), blk k := by
    intro p ⟨hp, hpA, hpB⟩
    let k : ℕ := Nat.floor (((p.2 : ℝ) - 42 * s) / ((93 / 5000 : ℝ) * s))
    have hq_nn : 0 ≤ ((p.2 : ℝ) - 42 * s) / ((93 / 5000 : ℝ) * s) :=
      div_nonneg (sub_nonneg.mpr hpA) hΔpos.le
    have hq_lt : ((p.2 : ℝ) - 42 * s) / ((93 / 5000 : ℝ) * s) < ((M + 1 : ℕ) : ℝ) := by
      have hdiv : ((p.2 : ℝ) - 42 * s) / ((93 / 5000 : ℝ) * s) ≤
          (2688 * s - 42 * s) / ((93 / 5000 : ℝ) * s) :=
        div_le_div_of_nonneg_right (by linarith) hΔpos.le
      have hnum : (2688 * s - 42 * s) / ((93 / 5000 : ℝ) * s) = 4410000 / 31 := by
        field_simp [hs0.ne']
        norm_num
      linarith
    have hk_lt : k < M + 1 := (Nat.floor_lt hq_nn).mpr hq_lt
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hp, ?_, ?_⟩
    · have hk_le := Nat.floor_le hq_nn
      have := (le_div_iff₀ hΔpos).mp hk_le
      dsimp only [m0s]
      linarith
    · have hk_lt1 := Nat.lt_floor_add_one (((p.2 : ℝ) - 42 * s) / ((93 / 5000 : ℝ) * s))
      have := (div_lt_iff₀ hΔpos).mp hk_lt1
      dsimp only [m0s]
      linarith
  have hfinU : (⋃ k ∈ Finset.range (M + 1), blk k).Finite :=
    (leftHalfSet_finite ht).subset (Set.iUnion₂_subset fun _ _ _ hp => hp.1)
  have hcard1 := Set.ncard_le_ncard hcover hfinU
  have hcard2 := Finset.set_ncard_biUnion_le (Finset.range (M + 1)) blk
  have hcardR : ({p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s}.ncard : ℝ) ≤
      ∑ k ∈ Finset.range (M + 1), ((blk k).ncard : ℝ) := by exact_mod_cast hcard1.trans hcard2
  have hpiece : ∀ k ∈ Finset.range (M + 1),
      ((blk k).ncard : ℝ) ≤ 2 * (103 / 500 : ℝ) / (42 + (k : ℝ) * (93 / 5000)) * s := by
    intro k hk
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkR : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_le
    have hk_lo : 42 * s ≤ m0s k := by
      dsimp only [m0s]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_hi : m0s k ≤ 2688 * s := by
      dsimp only [m0s]
      have hc : (42 : ℝ) + (k : ℝ) * (93 / 5000) ≤ 2688 := by nlinarith
      nlinarith
    have hp := hpiece_fn (m0s k) hk_lo hk_hi
    have hm0k_pos : 0 < m0s k := by dsimp only [m0s]; positivity
    have hL0 : 0 ≤ L := by rw [hLs]; positivity
    have hfl : (Nat.floor ((103 / 500 : ℝ) * L / m0s k) : ℝ) ≤ (103 / 500 : ℝ) * L / m0s k :=
      Nat.floor_le (by positivity)
    have heq : 2 * ((103 / 500 : ℝ) * L / m0s k) =
        2 * (103 / 500 : ℝ) / (42 + (k : ℝ) * (93 / 5000)) * s := by
      dsimp only [m0s]
      rw [hLs]
      field_simp [hs0.ne']
    calc ((blk k).ncard : ℝ)
        ≤ 2 * (Nat.floor ((103 / 500 : ℝ) * L / m0s k) : ℝ) := hp
      _ ≤ 2 * ((103 / 500 : ℝ) * L / m0s k) := by linarith
      _ = _ := heq
  calc ({p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s}.ncard : ℝ)
      ≤ ∑ k ∈ Finset.range (M + 1), ((blk k).ncard : ℝ) := hcardR
    _ ≤ ∑ k ∈ Finset.range (M + 1),
          2 * (103 / 500 : ℝ) / (42 + (k : ℝ) * (93 / 5000)) * s := Finset.sum_le_sum hpiece
    _ = (∑ k ∈ Finset.range (M + 1),
          2 * (103 / 500 : ℝ) / (42 + (k : ℝ) * (93 / 5000))) * s := (Finset.sum_mul _ _ _).symm
    _ ≤ (922 / 10 : ℝ) * s := mul_le_mul_of_nonneg_right (sharp1_harmonic_sum_le hM_hi) hs0.le

/-- Total left-half solutions in `[42 √L, 2688 √L]` are at most `92.2 √L` for large `t`. -/
theorem sharp1_mid_window_bound :
    ∃ T : ℕ, ∀ t ≥ T,
      ({p ∈ leftHalfSet t | 42 * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 2688 * Real.sqrt (Real.log (t : ℝ))}.ncard : ℝ) ≤
        (922 / 10 : ℝ) * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨L3min, hsub⟩ := sharp1SubintervalBoundProp_holds
  obtain ⟨M, hgrid, hM_hi⟩ := sharp1_exists_grid
  have htend2 : Filter.Tendsto (fun t : ℕ => Real.log (Real.log (t : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend3 : Filter.Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ))))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp htend2
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.mp
    (htend3.eventually_ge_atTop (max L3min (10 ^ 8)))
  refine ⟨max 16 T1, fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ≤ t := by omega
  have hL3 := hT1 t (le_trans (le_max_right _ _) ht)
  have hL3min : L3min ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    le_trans (le_max_left _ _) hL3
  have hL3' : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    le_trans (le_max_right _ _) hL3
  have hsub' := @hsub t ht16 hL3min
  obtain ⟨hL_pos, _, hL2_large, hL_ge⟩ := dyadic_log_facts ht16 hL3'
  set L : ℝ := Real.log (t : ℝ)
  set L2 : ℝ := Real.log L
  set s : ℝ := Real.sqrt L
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL_pos
  have hLs : L = s * s := (Real.mul_self_sqrt hL_pos.le).symm
  have hL2_1 : 1 ≤ L2 := by linarith
  have hsL2 : L2 ^ 5 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hL_ge
    have h2 : Real.sqrt (L2 ^ 10) = L2 ^ 5 := by
      rw [show L2 ^ 10 = (L2 ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rwa [h2] at h1
  have hupper_B : 2688 * s ≤ 32 * L / L2 ^ ((4 : ℝ) / 3) := by
    have h43 : L2 ^ ((4 : ℝ) / 3) ≤ L2 ^ 2 := by
      rw [← Real.rpow_natCast L2 2]
      exact Real.rpow_le_rpow_of_exponent_le hL2_1 (by norm_num)
    have h2688 : 2688 * L2 ^ ((4 : ℝ) / 3) ≤ 32 * L2 ^ 5 := by
      have h1 : 2688 * L2 ^ 2 ≤ 32 * L2 ^ 5 := by
        have hL23 : (84 : ℝ) ≤ L2 ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 8) hL2_large 3
          linarith
        nlinarith [sq_nonneg L2]
      nlinarith
    have hs_pos : 0 < L2 ^ ((4 : ℝ) / 3) := by positivity
    rw [le_div_iff₀ hs_pos]
    calc 2688 * s * L2 ^ ((4 : ℝ) / 3) = s * (2688 * L2 ^ ((4 : ℝ) / 3)) := by ring
      _ ≤ s * (32 * L2 ^ 5) := mul_le_mul_of_nonneg_left h2688 hs0.le
      _ ≤ s * (32 * s) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ = 32 * L := by rw [hLs]; ring
  exact sharp1_tile_cover_bound ht2 hs0 hLs hgrid hM_hi
    (fun m0 hm0_lo hm0_hi => hsub' hm0_lo (hm0_hi.trans hupper_B))

private lemma hyb_tendsto_log3 :
    Filter.Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ))))
      Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

end SingmastersConjecture.Outer.SqrtLogBound

namespace SingmastersConjecture.Outer

/-- **Hybrid unconditional `√(log t)` bound (`420`)**: for all sufficiently large `t`,
the number `N(t)` of representations `C(n, m) = t` in Pascal's triangle satisfies
`N(t) ≤ 420 * √(log t)`. -/
theorem multiplicity_le_420_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 420 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T1, hT1⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := SqrtLogBound.sharp1_mid_window_bound
  obtain ⟨T3, hT3⟩ := SqrtLogBound.sharp_tail_bound (show (92 : ℝ) ≤ 2688 by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 10)
  obtain ⟨T4, hT4⟩ := Filter.eventually_atTop.mp
    (SqrtLogBound.hyb_tendsto_log3.eventually_ge_atTop (10 ^ 8 : ℝ))
  refine ⟨max 16 (max T1 (max T2 (max T3 T4))), fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ≤ t := by omega
  have htT1 : T1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htT2 : T2 ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  have htT3 : T3 ≤ t :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) ht
  have htT4 : T4 ≤ t :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) ht
  have hL3 := hT4 t htT4
  obtain ⟨_, _, hL2_large, hL_ge⟩ := SqrtLogBound.dyadic_log_facts ht16 hL3
  have hL_ge225 : 225 ≤ Real.log (t : ℝ) := by
    have h1 : (10 ^ 8 : ℝ) ^ 10 ≤ Real.log (Real.log (t : ℝ)) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hL2_large 10
    linarith
  have hs15 : 15 ≤ Real.sqrt (Real.log (t : ℝ)) := by
    have h := Real.sqrt_le_sqrt hL_ge225
    have hsq : Real.sqrt 225 = 15 := by
      rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hsq] at h
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by
    exact_mod_cast hT1 t htT1
  have hsplit := SqrtLogBound.outerLeftCount_le_smallWindow_add_tail ht16 hL3 42
  have hsmall := SqrtLogBound.smallWindowSet_ncard_le ht2 (by norm_num : (0 : ℝ) ≤ 42)
  set s := Real.sqrt (Real.log (t : ℝ))
  set B := 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)
  have htail_sub : {p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} ⊆
      {p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s} ∪
      {p ∈ leftHalfSet t | 2688 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} := by
    intro p ⟨hp, h1, h2⟩
    rcases le_total (p.2 : ℝ) (2688 * s) with hmid | hmid
    · exact Or.inl ⟨hp, h1, hmid⟩
    · exact Or.inr ⟨hp, hmid, h2⟩
  have hfin1 : {p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s}.Finite :=
    (leftHalfSet_finite ht2).subset fun _ hp => hp.1
  have hfin2 : {p ∈ leftHalfSet t | 2688 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.Finite :=
    (leftHalfSet_finite ht2).subset fun _ hp => hp.1
  have htail_split : ({p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      ({p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s}.ncard : ℝ) +
      ({p ∈ leftHalfSet t | 2688 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) := by
    have hc := (Set.ncard_le_ncard htail_sub (hfin1.union hfin2)).trans
      (Set.ncard_union_le _ _)
    exact_mod_cast hc
  have hmid := hT2 t htT2
  have htail2 := hT3 t htT3
  have hK := SqrtLogBound.sharpTailCoeff_2688_le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hK' : (SqrtLogBound.sharpTailCoeff 2688 + 1 / 10) * s ≤ (756 / 10 : ℝ) * s := by
    nlinarith
  nlinarith

/-- **Milestone 2 unconditional bound (`436`)**: `N(t) ≤ 436 * √(log t)` for all large `t`. -/
theorem multiplicity_le_436_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 436 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T, hT⟩ := multiplicity_le_420_sqrt_log
  refine ⟨T, fun t ht => (hT t ht).trans ?_⟩
  have hs : 0 ≤ Real.sqrt (Real.log (t : ℝ)) := Real.sqrt_nonneg _
  nlinarith

end SingmastersConjecture.Outer
