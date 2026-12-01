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
# Unconditional `N(t) = O(√(log t))` Bound and Unified Steps C–D Engine

Provides the shared `GenRegime` Steps C–D contradiction engine (`extract_subinterval_solutions`,
`GenRegime.false_of_stepAB_dn1`, `GenRegime.false_of_stepAB_dn2`) reused by `SqrtLogBound`,
`SharpSqrtLogBound`, and `SharpHybridBound`, and establishes `subintervalBoundProp_holds`,
`multiplicity_le_28400_sqrt_log`, `multiplicity_le_sqrt_log`, `multiplicity_isBigO_sqrt_log`,
and `multiplicity_isLittleO_sqrt_log_of_BS`.
-/

@[expose] public section

open Real Filter Topology Asymptotics Metric

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Unified Steps C–D Engine on `GenRegime` -/

/-- Extract `N` strictly increasing left-half solutions in `[m0, m0 + Δ]`. -/
lemma extract_subinterval_solutions {t : ℕ} {m0 Δ : ℝ} {N : ℕ} (ht : 2 ≤ t)
    (hcard : N ≤ {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard) :
    ∃ xs ys : Fin N → ℕ, StrictMono xs ∧
      (∀ r, (ys r, xs r) ∈ leftHalfSet t) ∧
      (∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + Δ)) := by
  let S : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}
  have hS_fin : S.Finite := (leftHalfSet_finite ht).subset fun _ hp => hp.1
  let F : Finset (ℕ × ℕ) := hS_fin.toFinset
  let X : Finset ℕ := F.image Prod.snd
  have hinj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) :=
    (injOn_snd_leftHalfSet ht).mono fun _ hp => (hS_fin.mem_toFinset.mp hp).1
  have hX_card : X.card = S.ncard := by
    rw [Finset.card_image_of_injOn hinj, ← Set.ncard_eq_toFinset_card S hS_fin]
  have hN : N ≤ X.card := hX_card ▸ hcard
  let emb := X.orderEmbOfFin rfl
  let xs : Fin N → ℕ := fun r => emb (Fin.castLE hN r)
  have hmem : ∀ r : Fin N, ∃ p ∈ F, p.2 = xs r := fun r =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem X rfl (Fin.castLE hN r))
  refine ⟨xs, fun r => (Classical.choose (hmem r)).1,
    fun _ _ hij => emb.strictMono (by simpa using hij), fun r => ?_, fun r => ?_⟩
  · obtain ⟨hpF, hp2⟩ := Classical.choose_spec (hmem r)
    have hpS := hS_fin.mem_toFinset.mp hpF
    have heq : ((Classical.choose (hmem r)).1, xs r) = Classical.choose (hmem r) :=
      Prod.ext rfl hp2.symm
    exact heq ▸ hpS.1
  · obtain ⟨hpF, hp2⟩ := Classical.choose_spec (hmem r)
    have hpS := hS_fin.mem_toFinset.mp hpF
    rw [← hp2]; exact ⟨hpS.2.1, hpS.2.2⟩

private lemma recenterU_mono_of_pos {L u0 w1 w2 : ℝ} (hlam : 0 < deriv (gReal L) u0)
    (hw : w1 ≤ w2) : recenterU L u0 w1 ≤ recenterU L u0 w2 := by
  unfold recenterU; linarith [div_le_div_of_nonneg_right hw hlam.le]

private lemma pow_pert_sub_one_le_half {C_stab c_pert m0 x_star : ℝ} {n : ℕ}
    (hm0 : 0 < m0) (hx : m0 ≤ x_star) (hCc : 0 ≤ C_stab * c_pert)
    (hbd : (n : ℝ) * (C_stab * c_pert / m0) ≤ 1 / 3) :
    (1 + C_stab * (c_pert / x_star)) ^ n - 1 ≤ 1 / 2 := by
  have hx_pos : 0 < x_star := lt_of_lt_of_le hm0 hx
  have hbase : 1 + C_stab * (c_pert / x_star) ≤ Real.exp (C_stab * c_pert / m0) := by
    have h1 : C_stab * (c_pert / x_star) = C_stab * c_pert / x_star := by ring
    have h2 : C_stab * c_pert / x_star ≤ C_stab * c_pert / m0 :=
      div_le_div_of_nonneg_left hCc hm0 hx
    linarith [Real.add_one_le_exp (C_stab * c_pert / m0)]
  have hnn : 0 ≤ 1 + C_stab * (c_pert / x_star) := by
    rw [show C_stab * (c_pert / x_star) = C_stab * c_pert / x_star by ring]; positivity
  have hpow : (1 + C_stab * (c_pert / x_star)) ^ n ≤ Real.exp (1 / 3 : ℝ) := by
    calc (1 + C_stab * (c_pert / x_star)) ^ n
        ≤ Real.exp (C_stab * c_pert / m0) ^ n := pow_le_pow_left₀ hnn hbase n
      _ = Real.exp ((n : ℝ) * (C_stab * c_pert / m0)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 3 : ℝ) := Real.exp_le_exp.mpr hbd
  have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  linarith

private lemma gen_abs_gReal_sub_le {L L2 Λ m0 Δ ε w : ℝ} {m K : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K)
    (hw_abs : |w| ≤ (1 / 1000 : ℝ) * Λ)
    (hu : recenterU L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)) w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0)) :
    |gReal L (recenterU L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)) w) -
      gReal L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ))| ≤ (1 / 500 : ℝ) * Λ := by
  set u0 : ℝ := 1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)
  set u_star : ℝ := recenterU L u0 w
  have hm0_pos := hnum.hm0pos; have hL_pos := hnum.L_pos
  obtain ⟨hx0_lo, hx0_hi, hlam0_gt, -⟩ := hnum.center_facts
  obtain ⟨hx0_ge, -, -⟩ := hnum.x0_facts hx0_lo hx0_hi
  have hu0_mem : u0 ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) :=
    ⟨one_div_le_one_div_of_le (lt_of_lt_of_le hm0_pos hx0_ge) (by linarith [hnum.hΔpos]),
      one_div_le_one_div_of_le hm0_pos hx0_ge⟩
  have hd_within : ∀ x ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0),
      HasDerivWithinAt (gReal L) (deriv (gReal L) x) (Set.Icc (1 / (m0 + Δ)) (1 / m0)) x := by
    intro x hx
    have hd := hasDerivAt_gReal L (lt_of_lt_of_le (by have := hnum.hΔpos; positivity) hx.1)
    rw [hd.deriv]; exact hd.hasDerivWithinAt
  have hd_bound : ∀ x ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0), ‖deriv (gReal L) x‖ ≤ 2 * L := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by have := hnum.hΔpos; positivity) hx.1
    have hx_le1 : x ≤ 1 := hx.2.trans (by rw [div_le_one hm0_pos]; linarith [hnum.m0_ge])
    have h1x : 1 / x ≤ m0 + Δ := by
      have := one_div_le_one_div_of_le (by have := hnum.hΔpos; positivity) hx.1
      rwa [one_div_one_div] at this
    have h2x : 2 / x ≤ L := by
      rw [show 2 / x = 2 * (1 / x) by ring]; linarith [hnum.hΔ_le, hnum.m0_le_L]
    have hlo := lt_deriv_gReal L hx_pos hx_le1
    have hhi := deriv_gReal_lt_two_mul hx_pos hx_le1 h2x
    rw [Real.norm_eq_abs, abs_of_pos (lt_trans hL_pos hlo)]; exact hhi.le
  have hmv := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd_within hd_bound hu0_mem hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hlam0_pos : 0 < deriv (gReal L) u0 := lt_trans hL_pos hlam0_gt
  have hdiff : |u_star - u0| = |w| / deriv (gReal L) u0 := by
    rw [show u_star - u0 = w / deriv (gReal L) u0 by unfold u_star recenterU; ring,
      abs_div, abs_of_pos hlam0_pos]
  have hdiv_le : |w| / deriv (gReal L) u0 ≤ ((1 / 1000 : ℝ) * Λ) / L :=
    (div_le_div_of_nonneg_left (abs_nonneg w) hL_pos hlam0_gt.le).trans
      (div_le_div_of_nonneg_right hw_abs hL_pos.le)
  calc |gReal L u_star - gReal L u0| ≤ (2 * L) * |u_star - u0| := hmv
    _ = (2 * L) * (|w| / deriv (gReal L) u0) := by rw [hdiff]
    _ ≤ (2 * L) * (((1 / 1000 : ℝ) * Λ) / L) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = (1 / 500 : ℝ) * Λ := by field_simp [hL_pos.ne']; ring

private lemma gen_local_perturb_ready {L L2 Λ m0 Δ ε w : ℝ} {m K k : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K)
    (hu : recenterU L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)) w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0))
    (hk1 : 1 ≤ k) (hk_ρ : (47 / 20 : ℝ) * (k : ℝ) ≤ (97 / 100) * (2000 / 2001) * Λ) :
    let u_star := recenterU L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)) w
    let ρ0 := (47 / 20 : ℝ) * (k : ℝ)
    0 < u_star ∧ u_star ≤ 1 / 92 ∧
      DifferentiableOn ℂ (localPerturb1 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
      DifferentiableOn ℂ (localPerturb2 L K u_star) (closedBall (0 : ℂ) ρ0) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) ρ0,
        ‖localPerturb1 L K u_star ζ‖ ≤ (861 / 100 : ℝ) / (1 / u_star) ∧
        ‖localPerturb2 L K u_star ζ‖ ≤ (1803 / 100 : ℝ) / (1 / u_star) := by
  intro u_star ρ0
  have hm0_pos := hnum.hm0pos; have hL_pos := hnum.L_pos; have hΛ_ge := hnum.Λ_ge
  have hK1 : 1 ≤ K := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hnum.one_le_m
    have : (1 : ℝ) ≤ K := by linarith [hnum.K_ge]
    exact_mod_cast this
  have hu_pos : 0 < u_star := lt_of_lt_of_le (by have := hnum.hΔpos; positivity) hu.1
  have hu_le92 : u_star ≤ 1 / 92 :=
    hu.2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [hnum.m0_ge]))
  set x_star : ℝ := 1 / u_star
  have hx_lo : m0 ≤ x_star := by
    have := one_div_le_one_div_of_le hu_pos hu.2; rwa [one_div_one_div] at this
  have hx_hi : x_star ≤ m0 + Δ := by
    have := one_div_le_one_div_of_le (by have := hnum.hΔpos; positivity) hu.1
    rwa [one_div_one_div] at this
  have hx_pos : 0 < x_star := lt_of_lt_of_le hm0_pos hx_lo
  have hL_ratio : 200 ≤ L / x_star := by
    rw [le_div_iff₀ hx_pos]; linarith [hnum.hΔ_le, hnum.m0_le_L]
  have hρ0_pos : 0 < ρ0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk1
    dsimp [ρ0]; positivity
  have hρ0_le : ρ0 ≤ (97 / 100 : ℝ) * u_star * deriv (gReal L) u_star := by
    have hlam_gt := lt_deriv_gReal L hu_pos (hu_le92.trans (by norm_num))
    have hu_lo : (2000 / 2001 : ℝ) * (1 / m0) ≤ u_star := by
      have h1 : m0 + Δ ≤ (2001 / 2000 : ℝ) * m0 := by linarith [hnum.hΔ_le]
      have h2 := one_div_le_one_div_of_le (by have := hnum.hΔpos; positivity) h1
      have h3 : (2000 / 2001 : ℝ) * (1 / m0) = 1 / ((2001 / 2000 : ℝ) * m0) := by
        field_simp [hm0_pos.ne']
      exact (h3 ▸ h2).trans hu.1
    refine hk_ρ.trans ?_
    calc (97 / 100 : ℝ) * (2000 / 2001) * Λ
        = (97 / 100 : ℝ) * (((2000 / 2001 : ℝ) * (1 / m0)) * L) := by rw [hnum.hΛ]; ring
      _ ≤ (97 / 100 : ℝ) * (u_star * deriv (gReal L) u_star) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hu_lo hlam_gt.le hL_pos.le hu_pos.le) (by norm_num)
      _ = (97 / 100 : ℝ) * u_star * deriv (gReal L) u_star := by ring
  have hsmall : 16 * max ((1 / (1 - (97 / 100 : ℝ))) * x_star) (2 * (K : ℝ)) *
      Real.exp (-(1 - (97 / 100 : ℝ)) * (L / x_star)) ≤ 1 / 100 := by
    have h40x : (1 / (1 - (97 / 100 : ℝ))) * x_star ≤ Real.exp (Λ / 100) := by
      refine (by linarith [hnum.hΔ_le, hnum.m0_le_L] : _ ≤ L).trans ?_
      rw [hnum.hLexp]; exact Real.exp_le_exp.mpr (by linarith [hnum.hL2Λ, hnum.hL2])
    have h2K : 2 * (K : ℝ) ≤ Real.exp (Λ / 100) := by
      have hpow : (Λ / 100) ^ 3 / 6 ≤ Real.exp (Λ / 100) := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (Λ / 100) (by linarith) 3
      exact (by nlinarith [hnum.K_le] : 2 * (K : ℝ) ≤ (Λ / 100) ^ 3 / 6).trans hpow
    have hexp_decay : Real.exp (-(1 - (97 / 100 : ℝ)) * (L / x_star)) ≤
        Real.exp (-(3 / 200 : ℝ) * Λ) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv_ge : Λ / 2 ≤ L / x_star := by
        rw [hnum.hΛ, div_div, mul_comm m0 2]
        exact div_le_div_of_nonneg_left hL_pos.le hx_pos (by linarith [hnum.hΔ_le])
      linarith
    have hexp12 : Real.exp (-12 : ℝ) ≤ 1 / 4096 := by
      have he12 : (4096 : ℝ) ≤ Real.exp 12 := by
        rw [show (4096 : ℝ) = 2 ^ 12 by norm_num,
          show (12 : ℝ) = (12 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 12
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by positivity) (by norm_num; exact he12)
    calc 16 * max ((1 / (1 - (97 / 100 : ℝ))) * x_star) (2 * (K : ℝ)) *
          Real.exp (-(1 - (97 / 100 : ℝ)) * (L / x_star))
        ≤ 16 * Real.exp (Λ / 100) * Real.exp (-(3 / 200 : ℝ) * Λ) := by
          have hm0' : 0 ≤ max ((1 / (1 - (97 / 100 : ℝ))) * x_star) (2 * (K : ℝ)) :=
            le_trans (by positivity) (le_max_left _ _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (max_le h40x h2K) (by norm_num))
            hexp_decay (Real.exp_pos _).le (by positivity)
      _ = 16 * Real.exp (-(1 / 200 : ℝ) * Λ) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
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

private lemma gen_curveG_node_bounds {L L2 Λ m0 Δ ε w : ℝ} {m K : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K)
    (hw_abs : |w| ≤ (1 / 1000 : ℝ) * Λ)
    (hu : recenterU L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)) w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0)) :
    let u0 := 1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)
    |curveG1 L K u0 w| ≤ 4 * Real.exp ((1 / 500 : ℝ) * Λ) ∧
    |curveG2 L K u0 w| ≤ 4 * Real.exp ((1 / 250 : ℝ) * Λ) := by
  intro u0
  set u_star := recenterU L u0 w
  obtain ⟨hx0_lo, hx0_hi, hlam0_gt, -⟩ := hnum.center_facts
  have hx0_ge := (hnum.x0_facts hx0_lo hx0_hi).1
  have hu0_pos : 0 < u0 := one_div_pos.mpr (lt_of_lt_of_le hnum.hm0pos hx0_ge)
  have hlam0_pos : 0 < deriv (gReal L) u0 := lt_trans hnum.L_pos hlam0_gt
  obtain ⟨hu_pos, hu92, -, -, hbd⟩ := gen_local_perturb_ready hnum hu (k := 1) le_rfl
    (by push_cast; linarith [hnum.Λ_ge])
  have hlam_star_pos : 0 < deriv (gReal L) u_star :=
    lt_trans hnum.L_pos (lt_deriv_gReal L hu_pos (hu92.trans (by norm_num)))
  obtain ⟨hΦ1, hΦ2⟩ := hbd 0 (mem_closedBall_self (by positivity))
  have hx_lo : m0 ≤ 1 / u_star := by
    have := one_div_le_one_div_of_le hu_pos hu.2; rwa [one_div_one_div] at this
  have hG1_0 : |curveG1 L K u_star 0| ≤ 2 := by
    unfold curveG1
    rw [Complex.ofReal_zero, GhatC_eq_exp_mul, Complex.exp_zero, one_mul]
    have h1 : (861 / 100 : ℝ) / (1 / u_star) ≤ 1 := by
      rw [div_le_one (by linarith [hnum.m0_ge])]; linarith [hnum.m0_ge]
    calc |(1 + localPerturb1 L K u_star 0).re|
        ≤ ‖(1 : ℂ) + localPerturb1 L K u_star 0‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(1 : ℂ)‖ + ‖localPerturb1 L K u_star 0‖ := norm_add_le _ _
      _ ≤ 2 := by simp only [norm_one]; linarith [hΦ1.trans h1]
  have hG2_0 : |curveG2 L K u_star 0| ≤ 2 := by
    unfold curveG2
    rw [Complex.ofReal_zero, GhatC_sq_eq_exp_mul, mul_zero, Complex.exp_zero, one_mul]
    have h2 : (1803 / 100 : ℝ) / (1 / u_star) ≤ 1 := by
      rw [div_le_one (by linarith [hnum.m0_ge])]; linarith [hnum.m0_ge]
    calc |(1 + localPerturb2 L K u_star 0).re|
        ≤ ‖(1 : ℂ) + localPerturb2 L K u_star 0‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(1 : ℂ)‖ + ‖localPerturb2 L K u_star 0‖ := norm_add_le _ _
      _ ≤ 2 := by simp only [norm_one]; linarith [hΦ2.trans h2]
  have hβ_pos : 0 < recenterBeta L u0 w := Real.exp_pos _
  have hβ_hi : recenterBeta L u0 w ≤ Real.exp ((1 / 500 : ℝ) * Λ) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (gen_abs_gReal_sub_le hnum hw_abs hu))
  have hβ2_hi : recenterBeta L u0 w ^ 2 ≤ Real.exp ((1 / 250 : ℝ) * Λ) := by
    calc recenterBeta L u0 w ^ 2 ≤ Real.exp ((1 / 500 : ℝ) * Λ) ^ 2 :=
          pow_le_pow_left₀ hβ_pos.le hβ_hi 2
      _ = Real.exp ((1 / 250 : ℝ) * Λ) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have he1 : curveG1 L K u0 w = recenterBeta L u0 w * curveG1 L K u_star 0 := by
    simpa [u_star] using curveG1_recenter L K hu0_pos hlam0_pos hu_pos hlam_star_pos 0
  have he2 : curveG2 L K u0 w = recenterBeta L u0 w ^ 2 * curveG2 L K u_star 0 := by
    simpa [u_star] using curveG2_recenter L K hu0_pos hlam0_pos hu_pos hlam_star_pos 0
  rw [he1, he2, abs_mul, abs_mul, abs_of_pos hβ_pos, abs_of_pos (sq_pos_of_pos hβ_pos)]
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul hβ_hi hG1_0 (abs_nonneg _) (Real.exp_pos _).le).trans
      (by linarith [Real.exp_pos ((1 / 500 : ℝ) * Λ)])
  · exact (mul_le_mul hβ2_hi hG2_0 (abs_nonneg _) (Real.exp_pos _).le).trans
      (by linarith [Real.exp_pos ((1 / 250 : ℝ) * Λ)])

private lemma gen_local_wronskian_ratio_dn1 {L L2 Λ m0 Δ ε w : ℝ} {m K ak bk : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K)
    (hu : recenterU L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)) w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0))
    (hbk1 : 1 ≤ bk) (hbk_ak : bk ≤ ak)
    (hk_ρ : (47 / 20 : ℝ) * ((ak + bk : ℕ) : ℝ) ≤ (97 / 100) * (2000 / 2001) * Λ)
    (hpert : (bk : ℝ) * (230 * (861 / 100) / m0) ≤ 1 / 3) :
    let u_star := recenterU L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)) w
    1 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 ≤
      realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 ∧
    realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 ≤
      3 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 := by
  intro u_star
  obtain ⟨hu_pos, -, hd1, -, hbd⟩ := gen_local_perturb_ready hnum hu (by omega) hk_ρ
  set x_star : ℝ := 1 / u_star
  have hx_lo : m0 ≤ x_star := by
    have := one_div_le_one_div_of_le hu_pos hu.2; rwa [one_div_one_div] at this
  have hstab := wronskian_stability_dn1_gen hbk1 hbk_ak (9 / 4) (47 / 20) 230
    (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (localPerturb1 L K u_star) (δ := (861 / 100 : ℝ) / x_star) (by positivity) hd1
    (fun z hz => (hbd z hz).1)
  rw [show complexWronskian (ak + bk)
        (hpSystem1 ak bk (fun w => Complex.exp w * (1 + localPerturb1 L K u_star w))) 0 =
      ((realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K u_star)) 0 : ℝ) : ℂ) from
        realWronskian_GhatC_eq_complex_det_dn1 L K hu_pos ak bk,
    show complexWronskian (ak + bk) (hpSystem1 ak bk Complex.exp) 0 =
      ((realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 : ℝ) : ℂ) from
        realWronskian_realExpSystem1_eq_complex_det ak bk] at hstab
  have hE_pos : 0 < realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 := by
    rw [realSystem1_eq_realSystem2_zero ak bk Real.exp (fun z => Real.exp (2 * z))]
    change 0 < realWronskian (ak + bk + 0) (realExpSystem2 ak bk 0) 0
    rw [realWronskian_realExpSystem2]; positivity
  exact real_ratio_of_complex_norm_sub_one_le hE_pos
    (pow_pert_sub_one_le_half hnum.hm0pos hx_lo (by norm_num) hpert) hstab

private lemma gen_local_wronskian_ratio_dn2 {L L2 Λ m0 Δ ε w : ℝ} {m K ak bk ck : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K)
    (hu : recenterU L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)) w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0))
    (hck1 : 1 ≤ ck) (hck_bk : ck ≤ bk) (hbk_ak : bk ≤ ak)
    (hk_ρ : (47 / 20 : ℝ) * ((ak + bk + ck : ℕ) : ℝ) ≤ (97 / 100) * (2000 / 2001) * Λ)
    (hpert : ((bk + ck : ℕ) : ℝ) * (520 * (1803 / 100) / m0) ≤ 1 / 3) :
    let u_star := recenterU L (1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)) w
    1 / 2 * realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 ≤
      realWronskian (ak + bk + ck)
        (realSystem2 ak bk ck (curveG1 L K u_star) (curveG2 L K u_star)) 0 ∧
    realWronskian (ak + bk + ck)
        (realSystem2 ak bk ck (curveG1 L K u_star) (curveG2 L K u_star)) 0 ≤
      3 / 2 * realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 := by
  intro u_star
  obtain ⟨hu_pos, -, hd1, hd2, hbd⟩ := gen_local_perturb_ready hnum hu (by omega) hk_ρ
  set x_star : ℝ := 1 / u_star
  have hx_lo : m0 ≤ x_star := by
    have := one_div_le_one_div_of_le hu_pos hu.2; rwa [one_div_one_div] at this
  have hstab := wronskian_stability_dn2_gen hck1 hck_bk hbk_ak
    (9 / 4) (47 / 20) (17 / 20) 520
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (localPerturb1 L K u_star) (localPerturb2 L K u_star)
    (δ := (1803 / 100 : ℝ) / x_star) (by positivity) hd1 hd2
    (fun z hz => (hbd z hz).1.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun z hz => (hbd z hz).2)
  rw [show complexWronskian (ak + bk + ck)
        (hpSystem2 ak bk ck (fun w => Complex.exp w * (1 + localPerturb1 L K u_star w))
          (fun w => Complex.exp (2 * w) * (1 + localPerturb2 L K u_star w))) 0 =
      ((realWronskian (ak + bk + ck)
        (realSystem2 ak bk ck (curveG1 L K u_star) (curveG2 L K u_star)) 0 : ℝ) : ℂ) from
        realWronskian_GhatC_eq_complex_det_dn2 L K hu_pos ak bk ck,
    show complexWronskian (ak + bk + ck)
        (hpSystem2 ak bk ck Complex.exp (fun w => Complex.exp (2 * w))) 0 =
      ((realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 : ℝ) : ℂ) from
        realWronskian_realExpSystem2_eq_complex_det ak bk ck] at hstab
  have hE_pos : 0 < realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 := by
    rw [realWronskian_realExpSystem2]; positivity
  exact real_ratio_of_complex_norm_sub_one_le hE_pos
    (pow_pert_sub_one_le_half hnum.hm0pos hx_lo (by norm_num) hpert) hstab

/-- Unified Steps C–D contradiction for a `d_n = 1` local relation on any `GenRegime`. -/
theorem GenRegime.false_of_stepAB_dn1 {L L2 Λ m0 Δ ε S : ℝ} {m K N : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K) (hS1 : 1 < S) (hSm0 : S ≤ m0)
    (hbound : m0 + Δ ≤ 21 / 10 * S) (hN : m + 1 + m ≤ N) (xs : Fin N → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + Δ))
    (hρ : (47 / 20 : ℝ) * (2 * (m : ℝ) + 1) ≤ (97 / 100) * (2000 / 2001) * Λ)
    (hpert : ((m : ℝ) + 1) * (230 * (861 / 100) / m0) ≤ 1 / 3)
    (d : Fin (m + 1 + m) → ℝ)
    (hd_lo : ∃ s0, Real.exp (-4 * (m : ℝ) * L2) ≤ |d s0|)
    (hd_res : ∀ r' : Fin (m + 1 + m),
      let u0 := 1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)
      let lam0 := deriv (gReal L) u0
      |∑ s, realSystem1 (m + 1) m (fun w => (GhatC L K u0 (w : ℂ)).re) s
          (lam0 * (1 / (xs (Fin.rev (Fin.castLE hN r')) : ℝ) - u0)) * d s| ≤
        Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2)) : False := by
  set u0 : ℝ := 1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)
  set lam0 : ℝ := deriv (gReal L) u0
  obtain ⟨hx0_lo, hx0_hi, hlam_gt, hlam_lt⟩ := hnum.center_facts
  obtain ⟨hx0_ge, -, -⟩ := hnum.x0_facts hx0_lo hx0_hi
  have hm100 : 100 ≤ m := by exact_mod_cast (by linarith [hnum.m_ge] : (100 : ℝ) ≤ m)
  have hu0_pos : 0 < u0 := one_div_pos.mpr (lt_of_lt_of_le hnum.hm0pos hx0_ge)
  have hu0_le100 : u0 ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [hnum.m0_ge])
  have hlam0_pos : 0 < lam0 := lt_trans hnum.L_pos hlam_gt
  let idx : Fin (m + 1 + m) → Fin N := Fin.castLE hN
  let ws : Fin (m + 1 + m) → ℝ := fun r => lam0 * (1 / (xs (Fin.rev (idx r)) : ℝ) - u0)
  have hws_gap : ∀ i j, i < j → L / (5 * S ^ 2) ≤ ws j - ws i := fun i j hij => by
    have hij' : idx i < idx j := hij
    have hg := hnum.node_gap (by linarith) hbound hlam_gt (hxs (Fin.rev_lt_rev.mpr hij'))
      (hI _).1 (hI _).2
    dsimp [ws]; linarith
  have hws_mono : StrictMono ws := fun i j hij => by
    have hpos : 0 < L / (5 * S ^ 2) := div_pos hnum.L_pos (by positivity)
    linarith [hws_gap i j hij]
  have hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0) := fun r =>
    hnum.hΛ ▸ hnum.node_abs hlam0_pos hlam_lt.le hx0_lo hx0_hi (hI _).1 (hI _).2
  have hrec_mem : ∀ r, recenterU L u0 (ws r) ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := fun r => by
    have heq : recenterU L u0 (ws r) = 1 / (xs (Fin.rev (idx r)) : ℝ) := by
      have hne : deriv (gReal L) u0 ≠ 0 := hlam0_pos.ne'
      unfold recenterU; dsimp [ws, lam0]; field_simp [hne]; ring
    rw [heq]; obtain ⟨hlo, hhi⟩ := hI (Fin.rev (idx r))
    exact ⟨one_div_le_one_div_of_le (lt_of_lt_of_le hnum.hm0pos hlo) hhi,
      one_div_le_one_div_of_le hnum.hm0pos hlo⟩
  let last1 : Fin (m + 1 + m) := ⟨m + 1 + m - 1, by omega⟩
  have hw_Icc : ∀ w ∈ Set.Icc (ws 0) (ws last1),
      |w| ≤ (1 / 1000 : ℝ) * Λ ∧ recenterU L u0 w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := by
    intro w ⟨hw0, hwl⟩
    have habs0 := abs_le.mp (hnum.hΛ ▸ hws_abs 0)
    have habsl := abs_le.mp (hnum.hΛ ▸ hws_abs last1)
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      ⟨(hrec_mem 0).1.trans (recenterU_mono_of_pos hlam0_pos hw0),
        (recenterU_mono_of_pos hlam0_pos hwl).trans (hrec_mem last1).2⟩⟩
  rw [← hnum.log_L] at hd_lo hd_res
  rw [hnum.hΛ] at hd_res
  refine false_of_local_wronskian_ratio_dn1 (M := S) hm100 hu0_pos hu0_le100 hS1
    (by linarith [hnum.L_ge])
    (by rw [hnum.log_L, ← hnum.hΛ]; linarith [hnum.hL2Λ, hnum.hL2])
    (by rw [← hnum.hΛ]; nlinarith [hnum.hm_le, hnum.hε_hi, hnum.Λ_ge])
    hSm0 (by linarith [hnum.m0_le_L, hnum.hm0pos]) ws hws_mono hws_gap hws_abs
    (fun w hw => lt_of_lt_of_le (by have := hnum.hm0pos; have := hnum.hΔpos; positivity)
      (hw_Icc w hw).2.1)
    (fun w hw => by
      have hu := (hw_Icc w hw).2
      have hu_pos : 0 < recenterU L u0 w :=
        lt_of_lt_of_le (by have := hnum.hm0pos; have := hnum.hΔpos; positivity) hu.1
      have hu_le1 : recenterU L u0 w ≤ 1 :=
        hu.2.trans (by rw [div_le_one hnum.hm0pos]; linarith [hnum.m0_ge])
      unfold recenterAlpha; rw [le_div_iff₀ hlam0_pos]
      linarith [lt_deriv_gReal L hu_pos hu_le1])
    (fun w hw => Real.exp_le_exp.mpr
      (by linarith [(abs_le.mp (gen_abs_gReal_sub_le hnum (hw_Icc w hw).1 (hw_Icc w hw).2)).1,
        hnum.hΛ]))
    (fun r => by
      dsimp only [u0]; rw [← hnum.hΛ]
      exact (gen_curveG_node_bounds hnum (hnum.hΛ ▸ hws_abs r) (hrec_mem r)).1)
    (fun w hw k hk hk1 => ?_) d hd_lo hd_res
  intro ak bk
  by_cases hk_a : k ≤ m + 1
  · have hbk0 : bk = 0 := by dsimp [bk]; omega
    rw [hbk0, realSystem1_zero ak (curveG1 L K (recenterU L u0 w)) Real.exp]
    have hE_pos : 0 < realWronskian (ak + 0) (realSystem1 ak 0 Real.exp) 0 := by
      rw [realSystem1_eq_realSystem2_zero ak 0 Real.exp (fun z => Real.exp (2 * z))]
      change 0 < realWronskian (ak + 0 + 0) (realExpSystem2 ak 0 0) 0
      rw [realWronskian_realExpSystem2]; positivity
    exact ⟨by linarith, by linarith⟩
  · have hbk1 : 1 ≤ bk := by dsimp [bk]; omega
    have hbk_ak : bk ≤ ak := by dsimp [ak, bk]; omega
    have hsum : ((ak + bk : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      exact_mod_cast (show ak + bk ≤ 2 * m + 1 by dsimp [ak, bk]; omega)
    have hbk_le : (bk : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast (show bk ≤ m + 1 by dsimp [bk]; omega)
    exact gen_local_wronskian_ratio_dn1 hnum (hw_Icc w hw).2 hbk1 hbk_ak
      (by nlinarith)
      (le_trans (mul_le_mul_of_nonneg_right hbk_le (by have := hnum.hm0pos; positivity)) hpert)

/-- Unified Steps C–D contradiction for a `d_n = 2` (or fallen-back `d_n = 1`) local relation
on any `GenRegime`. -/
theorem GenRegime.false_of_stepAB_dn2 {L L2 Λ m0 Δ ε M : ℝ} {m K : ℕ}
    (hnum : GenRegime L L2 Λ m0 Δ ε m K) (hM1 : 1 < M) (hMm0 : M ≤ m0)
    (hbound : m0 + Δ ≤ 21 / 10 * M) (xs : Fin (3 * m + 3) → ℕ) (hxs : StrictMono xs)
    (hI : ∀ r, (xs r : ℝ) ∈ Set.Icc m0 (m0 + Δ))
    (hρ : (47 / 20 : ℝ) * (3 * (m : ℝ) + 3) ≤ (97 / 100) * (2000 / 2001) * Λ)
    (hpert : (2 * (m : ℝ) + 1) * (520 * (1803 / 100) / m0) ≤ 1 / 3)
    (hrel :
      let u0 := 1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)
      let lam0 := deriv (gReal L) u0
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
            Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * L2))) : False := by
  have hm0_pos := hnum.hm0pos
  have hpert1 : ((m : ℝ) + 1) * (230 * (861 / 100) / m0) ≤ 1 / 3 := by
    have h1 : (230 * (861 / 100) / m0 : ℝ) ≤ 520 * (1803 / 100) / m0 :=
      div_le_div_of_nonneg_right (by norm_num) hm0_pos.le
    exact (mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) + 1 ≤ 2 * m + 1)
      h1 (by positivity) (by positivity)).trans hpert
  rcases hrel with ⟨d, hd_lo, hd_res⟩ | ⟨d, hd_lo, hd_res⟩
  · set u0 : ℝ := 1 / ((⌊m0 + Δ / 2⌋ : ℤ) : ℝ)
    set lam0 : ℝ := deriv (gReal L) u0
    obtain ⟨hx0_lo, hx0_hi, hlam_gt, hlam_lt⟩ := hnum.center_facts
    obtain ⟨hx0_ge, -, -⟩ := hnum.x0_facts hx0_lo hx0_hi
    have hm100 : 100 ≤ m := by exact_mod_cast (by linarith [hnum.m_ge] : (100 : ℝ) ≤ m)
    have hu0_pos : 0 < u0 := one_div_pos.mpr (lt_of_lt_of_le hm0_pos hx0_ge)
    have hu0_le100 : u0 ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [hnum.m0_ge])
    have hlam0_pos : 0 < lam0 := lt_trans hnum.L_pos hlam_gt
    let idx : Fin (m + 2 + (m + 1) + m) → Fin (3 * m + 3) := Fin.cast (by omega)
    let ws : Fin (m + 2 + (m + 1) + m) → ℝ := fun r => lam0 * (1 / (xs (Fin.rev (idx r)) : ℝ) - u0)
    have hws_gap : ∀ i j, i < j → L / (5 * M ^ 2) ≤ ws j - ws i := fun i j hij => by
      have hij' : idx i < idx j := hij
      have hg := hnum.node_gap (by linarith) hbound hlam_gt (hxs (Fin.rev_lt_rev.mpr hij'))
        (hI _).1 (hI _).2
      dsimp [ws]; linarith
    have hws_mono : StrictMono ws := fun i j hij => by
      have hpos : 0 < L / (5 * M ^ 2) := div_pos hnum.L_pos (by positivity)
      linarith [hws_gap i j hij]
    have hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0) := fun r =>
      hnum.hΛ ▸ hnum.node_abs hlam0_pos hlam_lt.le hx0_lo hx0_hi (hI _).1 (hI _).2
    have hrec_mem : ∀ r, recenterU L u0 (ws r) ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := fun r => by
      have heq : recenterU L u0 (ws r) = 1 / (xs (Fin.rev (idx r)) : ℝ) := by
        have hne : deriv (gReal L) u0 ≠ 0 := hlam0_pos.ne'
        unfold recenterU; dsimp [ws, lam0]; field_simp [hne]; ring
      rw [heq]; obtain ⟨hlo, hhi⟩ := hI (Fin.rev (idx r))
      exact ⟨one_div_le_one_div_of_le (lt_of_lt_of_le hm0_pos hlo) hhi,
        one_div_le_one_div_of_le hm0_pos hlo⟩
    let last2 : Fin (m + 2 + (m + 1) + m) := ⟨m + 2 + (m + 1) + m - 1, by omega⟩
    have hw_Icc : ∀ w ∈ Set.Icc (ws 0) (ws last2),
        |w| ≤ (1 / 1000 : ℝ) * Λ ∧ recenterU L u0 w ∈ Set.Icc (1 / (m0 + Δ)) (1 / m0) := by
      intro w ⟨hw0, hwl⟩
      have habs0 := abs_le.mp (hnum.hΛ ▸ hws_abs 0)
      have habsl := abs_le.mp (hnum.hΛ ▸ hws_abs last2)
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
        ⟨(hrec_mem 0).1.trans (recenterU_mono_of_pos hlam0_pos hw0),
          (recenterU_mono_of_pos hlam0_pos hwl).trans (hrec_mem last2).2⟩⟩
    rw [← hnum.log_L] at hd_lo hd_res
    rw [hnum.hΛ] at hd_res
    refine false_of_local_wronskian_ratio_dn2 hm100 hu0_pos hu0_le100 hM1
      (by linarith [hnum.L_ge])
      (by rw [hnum.log_L, ← hnum.hΛ]; linarith [hnum.hL2Λ, hnum.hL2])
      (by rw [← hnum.hΛ]; nlinarith [hnum.hm_le, hnum.hε_hi, hnum.Λ_ge])
      hMm0 (by linarith [hnum.m0_le_L, hm0_pos]) ws hws_mono hws_gap hws_abs
      (fun w hw => lt_of_lt_of_le (by have := hnum.hΔpos; positivity) (hw_Icc w hw).2.1)
      (fun w hw => by
        have hu := (hw_Icc w hw).2
        have hu_pos : 0 < recenterU L u0 w :=
          lt_of_lt_of_le (by have := hnum.hΔpos; positivity) hu.1
        have hu_le1 : recenterU L u0 w ≤ 1 :=
          hu.2.trans (by rw [div_le_one hm0_pos]; linarith [hnum.m0_ge])
        unfold recenterAlpha; rw [le_div_iff₀ hlam0_pos]
        linarith [lt_deriv_gReal L hu_pos hu_le1])
      (fun w hw => Real.exp_le_exp.mpr
        (by linarith [(abs_le.mp (gen_abs_gReal_sub_le hnum (hw_Icc w hw).1 (hw_Icc w hw).2)).1,
          hnum.hΛ]))
      (fun r => by
        dsimp only [u0]; rw [← hnum.hΛ]
        exact (gen_curveG_node_bounds hnum (hnum.hΛ ▸ hws_abs r) (hrec_mem r)).1)
      (fun r => by
        dsimp only [u0]; rw [← hnum.hΛ]
        exact (gen_curveG_node_bounds hnum (hnum.hΛ ▸ hws_abs r) (hrec_mem r)).2)
      (fun w hw k hk hk1 => ?_) d hd_lo hd_res
    intro ak bk ck
    by_cases hk_a : k ≤ m + 2
    · have hbk0 : bk = 0 := by dsimp [bk]; omega
      have hck0 : ck = 0 := by dsimp [ck]; omega
      rw [hbk0, hck0, realSystem2_zero_zero ak (curveG1 L K (recenterU L u0 w))
        (curveG2 L K (recenterU L u0 w)) Real.exp (fun z => Real.exp (2 * z))]
      change 1 / 2 * realWronskian (ak + 0 + 0) (realExpSystem2 ak 0 0) 0 ≤
          realWronskian (ak + 0 + 0) (realExpSystem2 ak 0 0) 0 ∧
        realWronskian (ak + 0 + 0) (realExpSystem2 ak 0 0) 0 ≤
          3 / 2 * realWronskian (ak + 0 + 0) (realExpSystem2 ak 0 0) 0
      have hE_pos : 0 < realWronskian (ak + 0 + 0) (realExpSystem2 ak 0 0) 0 := by
        rw [realWronskian_realExpSystem2]; positivity
      exact ⟨by linarith, by linarith⟩
    · by_cases hk_ab : k ≤ (m + 2) + (m + 1)
      · have hbk1 : 1 ≤ bk := by dsimp [bk]; omega
        have hbk_ak : bk ≤ ak := by dsimp [ak, bk]; omega
        have hck0 : ck = 0 := by dsimp [ck]; omega
        rw [hck0]
        change 1 / 2 * realWronskian (ak + bk) (realExpSystem2 ak bk 0) 0 ≤
            realWronskian (ak + bk) (realSystem2 ak bk 0 _ _) 0 ∧
          realWronskian (ak + bk) (realSystem2 ak bk 0 _ _) 0 ≤
            3 / 2 * realWronskian (ak + bk) (realExpSystem2 ak bk 0) 0
        unfold realExpSystem2
        rw [← realSystem1_eq_realSystem2_zero ak bk (curveG1 L K (recenterU L u0 w))
            (curveG2 L K (recenterU L u0 w)),
          ← realSystem1_eq_realSystem2_zero ak bk Real.exp (fun z => Real.exp (2 * z))]
        have hsum : ((ak + bk : ℕ) : ℝ) ≤ 3 * (m : ℝ) + 3 := by
          exact_mod_cast (show ak + bk ≤ 3 * m + 3 by dsimp [ak, bk]; omega)
        have hbk_le : (bk : ℝ) ≤ (m : ℝ) + 1 := by
          exact_mod_cast (show bk ≤ m + 1 by dsimp [bk]; omega)
        exact gen_local_wronskian_ratio_dn1 hnum (hw_Icc w hw).2 hbk1 hbk_ak (by nlinarith)
          (le_trans (mul_le_mul_of_nonneg_right hbk_le (by positivity)) hpert1)
      · have hck1 : 1 ≤ ck := by dsimp [ck]; omega
        have hck_bk : ck ≤ bk := by dsimp [bk, ck]; omega
        have hbk_ak : bk ≤ ak := by dsimp [ak, bk]; omega
        have hsum : ((ak + bk + ck : ℕ) : ℝ) ≤ 3 * (m : ℝ) + 3 := by
          exact_mod_cast (show ak + bk + ck ≤ 3 * m + 3 by dsimp [ak, bk, ck]; omega)
        have hbc_le : ((bk + ck : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by
          exact_mod_cast (show bk + ck ≤ 2 * m + 1 by dsimp [bk, ck]; omega)
        exact gen_local_wronskian_ratio_dn2 hnum (hw_Icc w hw).2 hck1 hck_bk hbk_ak (by nlinarith)
          (le_trans (mul_le_mul_of_nonneg_right hbc_le (by positivity)) hpert)
  · exact hnum.false_of_stepAB_dn1 hM1 hMm0 hbound (by omega) xs hxs hI
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) hpert1 d hd_lo hd_res

/-! ## Proof of `SubintervalBoundProp` and Unconditional Global Bounds -/

/-- **Unconditional single-subinterval multiplicity bound (Steps A–D)**. -/
theorem subintervalBoundProp_holds : SubintervalBoundProp := by
  refine ⟨10 ^ 8, fun {t} ht hL3 {M m0} hM hMm0 hm0M hm0 => ?_⟩
  have hreg : InSubintervalRegime t M m0 := ⟨ht, hL3, hM, hMm0, hm0M, hm0⟩
  set L : ℝ := Real.log (t : ℝ); set Δ : ℝ := subWidth L M; set m : ℕ := mDeg L m0
  change ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard : ℝ) ≤ 3 * (m : ℝ) + 2
  by_contra hgt; push Not at hgt
  have hcard : 3 * m + 3 ≤ {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard := by
    have : 3 * m + 2 < {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard := by
      exact_mod_cast hgt
    omega
  obtain ⟨xs, ys, hxs, hsol, hI⟩ := extract_subinterval_solutions (by omega) hcard
  have hnum := regimeNum_of_inSubintervalRegime hreg
  have hgen := hnum.toGen
  have hpert : (2 * (m : ℝ) + 1) * (520 * (1803 / 100) / m0) ≤ 1 / 3 := by
    have hm0p := hgen.hm0pos
    rw [← mul_div_assoc, div_le_iff₀ hm0p]
    linarith [hnum.m_le_m0, hgen.m0_ge]
  have hρ : (47 / 20 : ℝ) * (3 * (m : ℝ) + 3) ≤ (97 / 100) * (2000 / 2001) * (L / m0) := by
    have hmle := hnum.hm_le; unfold epsParam at hmle; linarith [hgen.Λ_ge]
  exact hgen.false_of_stepAB_dn2 (by linarith [hnum.m0_ge, hm0M]) hMm0
    (by linarith [hm0M, hnum.Δ_le_M, hnum.hMpos]) xs hxs hI hρ hpert
    (stepAB_local_relation hreg rfl xs ys hxs hsol hI)

end SingmastersConjecture.Outer.SqrtLogBound

namespace SingmastersConjecture.Outer

/-- **Unconditional explicit `√(log t)` bound (`28,400`)**. -/
theorem multiplicity_le_28400_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 28400 * Real.sqrt (Real.log (t : ℝ)) :=
  SqrtLogBound.multiplicity_le_28400_sqrt_log_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds

/-- **Unconditional explicit `√(log t)` bound (`30,000`)**. -/
theorem multiplicity_le_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 30000 * Real.sqrt (Real.log (t : ℝ)) :=
  SqrtLogBound.multiplicity_le_30000_sqrt_log_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds

/-- **Unconditional asymptotic `O(√(log t))` bound**. -/
theorem multiplicity_isBigO_sqrt_log :
    (fun t : ℕ => (N t : ℝ)) =O[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) :=
  SqrtLogBound.multiplicity_isBigO_sqrt_log_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds

/-- **Conditional `o(√(log t))` bound under `BulkSmoothnessHypothesis`**. -/
theorem multiplicity_isLittleO_sqrt_log_of_BS (hBS : BulkSmoothnessHypothesis) :
    (fun t : ℕ => (N t : ℝ)) =o[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) :=
  SqrtLogBound.multiplicity_isLittleO_sqrt_log_of_BS_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds hBS

end SingmastersConjecture.Outer
