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

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Binomial

/-!
# Step A: Divided-Difference Shifted-Binomial Bombieri–Pila (`d_n = 2`)

This module formalizes Step A of the unconditional `N(t) = O(√(log t))` argument: the
divided-difference shifted-binomial Bombieri–Pila determinant method for the quadratic system
`{binom(x - m_star, i) * y ^ j : i < m, j < 3}`.

## Main definitions

* `shiftedBinomC`, `shiftedBinomR`, `shiftedBinomZ`, `shiftedBinomPoly`: the shifted binomial
  `binom(x - m_star, i)` as a complex function, real function, integer function and polynomial.
* `nodeDivDiff S x g`: the Lagrange-form divided difference
  `∑ a ∈ S, g (x a) / ∏ b ∈ S.erase a, (x a - x b)`.
* `stepABound m Δ δ R Bf`: the explicit Step A determinant bound.
* `stepAExponent m Δ δ R Bf`: the exponent of the closed-form bound for `stepABound`.

## Main results

* `shiftedBinom_int_val`, `norm_shiftedBinomC_le`, `abs_shiftedBinomR_le`: integrality on
  integers and size bounds of shifted binomials.
* `abs_vandermonde_le_chebyshev`: the Chebyshev Vandermonde bound
  `|∏_{i<j} (x_j - x_i)| ≤ D! * 2^(D-1) * (Δ/4)^(D(D-1)/2)` for `D` nodes in an interval of
  length `Δ`.
* `det_eval_eq_vandermonde_mul_det_divDiff`: Newton's divided-difference factorization
  `det (φ_s (x_r)) = (∏_{i<j} (x_j - x_i)) * det (φ_s[x_0, …, x_r])`.
* `nodeDivDiff_polynomial`: divided differences of polynomials are coefficients.
* `nodeDivDiff_eq_circleIntegral`, `divDiff_eq_circleIntegral`, `norm_nodeDivDiff_le`: Cauchy's
  residue formula and contour bound for divided differences of holomorphic functions.
* `norm_det_le_factorial_mul_prod`, `norm_det_sub_det_le`, `exists_int_kernel_vector`: Leibniz
  determinant bound, determinant perturbation bound, and integer cofactor kernel vectors.
* `norm_det_shiftedBinom_le`, `abs_det_shiftedBinom_le`: the Step A determinant bound.
* `exists_int_quad_relation_of_interval`, `exists_int_quad_relation`: extraction of a nonzero
  integer quadratic relation vanishing at all given integer points close to a holomorphic curve.
* `eq_zero_of_sum_shiftedBinomC_eq_zero`, `exists_ne_zero_of_int_quad_relation`: shifted
  binomials are linearly independent on `≥ m` distinct nodes, so such a relation genuinely
  involves `y` (some coefficient of `y` or `y ^ 2` is nonzero).
* `sum_log_factorial_ge`, `stepABound_le_exp`, `stepABound_lt_half`, `stepAPert_lt_half`:
  superfactorial Stirling bound, the closed form `stepABound ≤ exp (stepAExponent)` and
  logarithmic sufficient criteria for the two smallness hypotheses of the extraction theorem.
-/

@[expose] public section

open scoped BigOperators

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 1: Shifted binomial functions -/

/-- The complex shifted binomial function `z ↦ binom(z - m_star, i)`. -/
noncomputable def shiftedBinomC (m_star : ℤ) (i : ℕ) (z : ℂ) : ℂ :=
  (∏ j ∈ Finset.range i, (z - (m_star : ℂ) - (j : ℂ))) / (i.factorial : ℂ)

/-- The real shifted binomial function `x ↦ binom(x - m_star, i)`. -/
noncomputable def shiftedBinomR (m_star : ℤ) (i : ℕ) (x : ℝ) : ℝ :=
  (∏ j ∈ Finset.range i, (x - (m_star : ℝ) - (j : ℝ))) / (i.factorial : ℝ)

/-- The integer shifted binomial coefficient `binom(x - m_star, i)` for integer `x`. -/
def shiftedBinomZ (m_star : ℤ) (i : ℕ) (x : ℤ) : ℤ :=
  Ring.choose (x - m_star) i

/-- The shifted binomial polynomial `binom(X - m_star, i)`, of degree `i` with leading
coefficient `1 / i!`. -/
noncomputable def shiftedBinomPoly (m_star : ℤ) (i : ℕ) : Polynomial ℂ :=
  Polynomial.C ((i.factorial : ℂ)⁻¹) *
    ∏ j ∈ Finset.range i, (Polynomial.X - Polynomial.C ((m_star : ℂ) + (j : ℂ)))

/-- On real inputs the complex shifted binomial is the real shifted binomial. -/
theorem shiftedBinomC_ofReal (m_star : ℤ) (i : ℕ) (x : ℝ) :
    shiftedBinomC m_star i (x : ℂ) = (shiftedBinomR m_star i x : ℂ) := by
  simp [shiftedBinomC, shiftedBinomR]

private lemma prod_range_sub_eq_factorial_mul (a : ℤ) (i : ℕ) :
    ∏ j ∈ Finset.range i, (a - (j : ℤ)) = (i.factorial : ℤ) * Ring.choose a i := by
  rw [← descPochhammer_eval_eq_prod_range, Polynomial.eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

/-- On integers the real shifted binomial is the integer `shiftedBinomZ`. -/
theorem shiftedBinomR_intCast (m_star x : ℤ) (i : ℕ) :
    shiftedBinomR m_star i (x : ℝ) = (shiftedBinomZ m_star i x : ℝ) := by
  have h : ∏ j ∈ Finset.range i, ((x : ℝ) - (m_star : ℝ) - (j : ℝ)) =
      (i.factorial : ℝ) * (Ring.choose (x - m_star) i : ℤ) := by
    have h' := congrArg (Int.cast : ℤ → ℝ) (prod_range_sub_eq_factorial_mul (x - m_star) i)
    push_cast at h'
    exact h'
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [shiftedBinomR, h, shiftedBinomZ, mul_div_cancel_left₀ _ hfac]

/-- **Integrality** of shifted binomials at integer points. -/
theorem shiftedBinom_int_val (m_star x : ℤ) (i : ℕ) :
    ∃ z : ℤ, shiftedBinomR m_star i (x : ℝ) = (z : ℝ) :=
  ⟨shiftedBinomZ m_star i x, shiftedBinomR_intCast m_star x i⟩

/-- On integers the complex shifted binomial is the integer `shiftedBinomZ`. -/
theorem shiftedBinomC_intCast (m_star x : ℤ) (i : ℕ) :
    shiftedBinomC m_star i (x : ℂ) = (shiftedBinomZ m_star i x : ℂ) := by
  have h := shiftedBinomC_ofReal m_star i (x : ℝ)
  rw [shiftedBinomR_intCast] at h
  simpa using h

/-- Norm bound for the complex shifted binomial. -/
theorem norm_shiftedBinomC_le (m_star : ℤ) (i : ℕ) (z : ℂ) :
    ‖shiftedBinomC m_star i z‖ ≤ (‖z - (m_star : ℂ)‖ + (i : ℝ)) ^ i / (i.factorial : ℝ) := by
  rw [shiftedBinomC, norm_div, Complex.norm_natCast, norm_prod]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc ∏ j ∈ Finset.range i, ‖z - (m_star : ℂ) - (j : ℂ)‖
      ≤ ∏ _j ∈ Finset.range i, (‖z - (m_star : ℂ)‖ + (i : ℝ)) := by
        refine Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j hj => ?_)
        have hj' : (j : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hj).le
        calc ‖z - (m_star : ℂ) - (j : ℂ)‖ ≤ ‖z - (m_star : ℂ)‖ + ‖(j : ℂ)‖ := norm_sub_le _ _
          _ = ‖z - (m_star : ℂ)‖ + (j : ℝ) := by rw [Complex.norm_natCast]
          _ ≤ ‖z - (m_star : ℂ)‖ + (i : ℝ) := by linarith
    _ = (‖z - (m_star : ℂ)‖ + (i : ℝ)) ^ i := by rw [Finset.prod_const, Finset.card_range]

/-- Absolute value bound for the real shifted binomial. -/
theorem abs_shiftedBinomR_le (m_star : ℤ) (i : ℕ) (x : ℝ) :
    |shiftedBinomR m_star i x| ≤ (|x - (m_star : ℝ)| + (i : ℝ)) ^ i / (i.factorial : ℝ) := by
  have h := norm_shiftedBinomC_le m_star i (x : ℂ)
  rw [shiftedBinomC_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  have h2 : ‖(x : ℂ) - (m_star : ℂ)‖ = |x - (m_star : ℝ)| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rwa [h2] at h

/-- The complex shifted binomial is the evaluation of `shiftedBinomPoly`. -/
theorem shiftedBinomC_eq_eval (m_star : ℤ) (i : ℕ) (z : ℂ) :
    shiftedBinomC m_star i z = (shiftedBinomPoly m_star i).eval z := by
  simp only [shiftedBinomC, shiftedBinomPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  rw [div_eq_inv_mul]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by ring

/-- `binom(X - m_star, i)` has degree at most `i`. -/
theorem natDegree_shiftedBinomPoly_le (m_star : ℤ) (i : ℕ) :
    (shiftedBinomPoly m_star i).natDegree ≤ i := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

/-- The `X ^ i` coefficient of `binom(X - m_star, i)` is `1 / i!`. -/
theorem coeff_shiftedBinomPoly (m_star : ℤ) (i : ℕ) :
    (shiftedBinomPoly m_star i).coeff i = ((i.factorial : ℂ))⁻¹ := by
  have hmonic := Polynomial.monic_prod_X_sub_C (fun j : ℕ => (m_star : ℂ) + (j : ℂ))
    (Finset.range i)
  have hdeg : (∏ j ∈ Finset.range i,
      (Polynomial.X - Polynomial.C ((m_star : ℂ) + (j : ℂ)))).natDegree = i := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
  have hc := hmonic.coeff_natDegree
  rw [hdeg] at hc
  rw [shiftedBinomPoly, Polynomial.coeff_C_mul, hc, mul_one]

/-! ## Section 2: Divided differences, Cauchy's formula and Newton's factorization -/

/-- The Lagrange-form divided difference of `g` at the nodes `x a`, `a ∈ S`. -/
noncomputable def nodeDivDiff {K ι : Type*} [Field K] [DecidableEq ι] (S : Finset ι) (x : ι → K)
    (g : K → K) : K :=
  ∑ a ∈ S, g (x a) / ∏ b ∈ S.erase a, (x a - x b)

/-- The divided difference of a polynomial of degree `< #S` on `#S` distinct nodes is its
coefficient of index `#S - 1`. -/
theorem nodeDivDiff_polynomial {K ι : Type*} [Field K] [DecidableEq ι] {S : Finset ι}
    {x : ι → K} (hx : Set.InjOn x S) {p : Polynomial K} (hp : p.degree < S.card) :
    nodeDivDiff S x (fun z => p.eval z) = p.coeff (S.card - 1) :=
  (Lagrange.coeff_eq_sum hx hp).symm

/-- The divided difference of a polynomial on more than `natDegree + 1` distinct nodes
vanishes. -/
theorem nodeDivDiff_polynomial_eq_zero {K ι : Type*} [Field K] [DecidableEq ι] {S : Finset ι}
    {x : ι → K} (hx : Set.InjOn x S) {p : Polynomial K} (hp : p.natDegree + 1 < S.card) :
    nodeDivDiff S x (fun z => p.eval z) = 0 := by
  have hdeg : p.degree < S.card :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (Nat.lt_succ_self _).trans hp)
  rw [nodeDivDiff_polynomial hx hdeg]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- The divided difference of a polynomial on exactly `natDegree + 1` distinct nodes is its
leading coefficient. -/
theorem nodeDivDiff_polynomial_eq_leadingCoeff {K ι : Type*} [Field K] [DecidableEq ι]
    {S : Finset ι} {x : ι → K} (hx : Set.InjOn x S) {p : Polynomial K}
    (hp : S.card = p.natDegree + 1) :
    nodeDivDiff S x (fun z => p.eval z) = p.leadingCoeff := by
  have hdeg : p.degree < S.card :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by rw [hp]; exact_mod_cast Nat.lt_succ_self _)
  rw [nodeDivDiff_polynomial hx hdeg, hp, Nat.add_sub_cancel, Polynomial.leadingCoeff]

private lemma inv_prod_sub_eq_sum {K ι : Type*} [Field K] [DecidableEq ι] {S : Finset ι}
    (hS : S.Nonempty) {x : ι → K} (hx : Set.InjOn x S) {z : K} (hz : ∀ a ∈ S, z ≠ x a) :
    (∏ b ∈ S, (z - x b))⁻¹ = ∑ a ∈ S, (∏ b ∈ S.erase a, (x a - x b))⁻¹ * (z - x a)⁻¹ := by
  have h := Lagrange.eval_interpolate_not_at_node (s := S) (v := x) 1 hz
  rw [Lagrange.interpolate_one hx hS, Polynomial.eval_one, Lagrange.eval_nodal] at h
  rw [inv_eq_of_mul_eq_one_right h.symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Lagrange.nodalWeight, Finset.prod_inv_distrib, Pi.one_apply, mul_one]

/-- **Cauchy's residue formula for divided differences** (general finite node set). -/
theorem nodeDivDiff_eq_circleIntegral {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (hS : S.Nonempty) {x : ι → ℂ} {c : ℂ} {R : ℝ} {g : ℂ → ℂ} (hx : Set.InjOn x S)
    (hmem : ∀ a ∈ S, x a ∈ Metric.ball c R) (hg : DiffContOnCl ℂ g (Metric.ball c R)) :
    nodeDivDiff S x g =
      (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), g z / ∏ b ∈ S, (z - x b) := by
  obtain ⟨a₀, ha₀⟩ := hS
  have hR : 0 < R := Metric.pos_of_mem_ball (hmem a₀ ha₀)
  have hne : ∀ z ∈ Metric.sphere c R, ∀ a ∈ S, z ≠ x a := by
    intro z hz a ha h
    have h1 := hmem a ha
    rw [← h, Metric.mem_ball] at h1
    rw [Metric.mem_sphere] at hz
    exact absurd hz h1.ne
  have hcongr : ∮ z in C(c, R), g z / ∏ b ∈ S, (z - x b) =
      ∮ z in C(c, R), ∑ a ∈ S,
        (∏ b ∈ S.erase a, (x a - x b))⁻¹ • ((z - x a)⁻¹ • g z) := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    simp only [smul_eq_mul]
    rw [div_eq_mul_inv, inv_prod_sub_eq_sum ⟨a₀, ha₀⟩ hx (hne z hz), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hint : ∀ a ∈ S, CircleIntegrable
      (fun z => (∏ b ∈ S.erase a, (x a - x b))⁻¹ • ((z - x a)⁻¹ • g z)) c R := by
    intro a ha
    refine ContinuousOn.circleIntegrable hR.le ?_
    have hgc : ContinuousOn g (Metric.sphere c R) :=
      hg.continuousOn_ball.mono Metric.sphere_subset_closedBall
    have hinv : ContinuousOn (fun z : ℂ => (z - x a)⁻¹) (Metric.sphere c R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
        sub_ne_zero.mpr (hne z hz a ha)
    exact (hinv.smul hgc).const_smul ((∏ b ∈ S.erase a, (x a - x b))⁻¹)
  rw [hcongr, circleIntegral.integral_fun_sum hint, Finset.smul_sum, nodeDivDiff]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [circleIntegral.integral_smul, smul_comm,
    hg.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hmem a ha), smul_eq_mul, div_eq_inv_mul]

/-- **Cauchy's residue formula for divided differences** on `k + 1` nodes. -/
theorem divDiff_eq_circleIntegral {k : ℕ} {xs : Fin (k + 1) → ℂ} (hxs : Function.Injective xs)
    {z0 : ℂ} {R : ℝ} {g : ℂ → ℂ} (hmem : ∀ a, xs a ∈ Metric.ball z0 R)
    (hg : DiffContOnCl ℂ g (Metric.ball z0 R)) :
    ∑ a : Fin (k + 1), g (xs a) / ∏ b ∈ Finset.univ.erase a, (xs a - xs b) =
      (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(z0, R), g z / ∏ b : Fin (k + 1), (z - xs b) :=
  nodeDivDiff_eq_circleIntegral Finset.univ_nonempty hxs.injOn (fun a _ => hmem a) hg

/-- **Cauchy contour bound for divided differences.** -/
theorem norm_nodeDivDiff_le {ι : Type*} [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty)
    {x : ι → ℂ} {c : ℂ} {R δ G : ℝ} {g : ℂ → ℂ} (hx : Set.InjOn x S)
    (hδ : ∀ a ∈ S, ‖x a - c‖ ≤ δ) (hδR : δ < R) (hg : DiffContOnCl ℂ g (Metric.ball c R))
    (hG : ∀ z ∈ Metric.sphere c R, ‖g z‖ ≤ G) :
    ‖nodeDivDiff S x g‖ ≤ R / (R - δ) ^ S.card * G := by
  obtain ⟨a₀, ha₀⟩ := hS
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ a₀ ha₀)
  have hR : 0 < R := lt_of_le_of_lt hδ0 hδR
  have hmem : ∀ a ∈ S, x a ∈ Metric.ball c R := fun a ha => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (hδ a ha) hδR
  rw [nodeDivDiff_eq_circleIntegral ⟨a₀, ha₀⟩ hx hmem hg]
  have hRδ : 0 < R - δ := sub_pos.mpr hδR
  have hbound : ∀ z ∈ Metric.sphere c R,
      ‖g z / ∏ b ∈ S, (z - x b)‖ ≤ G / (R - δ) ^ S.card := by
    intro z hz
    have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG z hz)
    rw [norm_div, norm_prod]
    have hprod : (R - δ) ^ S.card ≤ ∏ b ∈ S, ‖z - x b‖ := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => hRδ.le) fun b hb => ?_
      have h1 : ‖z - c‖ = R := by
        rw [← dist_eq_norm]
        exact hz
      have h2 : ‖z - c‖ ≤ ‖z - x b‖ + ‖x b - c‖ := by
        have h3 := norm_add_le (z - x b) (x b - c)
        rwa [sub_add_sub_cancel] at h3
      linarith [hδ b hb]
    exact div_le_div₀ hG0 (hG z hz) (pow_pos hRδ _) hprod
  calc ‖(2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), g z / ∏ b ∈ S, (z - x b)‖
      ≤ R * (G / (R - δ) ^ S.card) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbound
    _ = R / (R - δ) ^ S.card * G := by ring

/-- **Newton's divided-difference factorization** of generalized Vandermonde determinants. -/
theorem det_eval_eq_vandermonde_mul_det_divDiff {K : Type*} [Field K] {D : ℕ} (x : Fin D → K)
    (hx : Function.Injective x) (φ : Fin D → K → K) :
    (Matrix.of fun r s : Fin D => φ s (x r)).det =
      (∏ i : Fin D, ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i)) *
        (Matrix.of fun r s : Fin D => nodeDivDiff (Finset.Iic r) x (φ s)).det := by
  classical
  let L : Matrix (Fin D) (Fin D) K := Matrix.of fun r a =>
    if a ≤ r then (∏ b ∈ (Finset.Iic r).erase a, (x a - x b))⁻¹ else 0
  have hmul : (Matrix.of fun r s : Fin D => nodeDivDiff (Finset.Iic r) x (φ s)) =
      L * Matrix.of fun r s : Fin D => φ s (x r) := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply, nodeDivDiff, L]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic r))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_pos (Finset.mem_Iic.mp ha), div_eq_inv_mul]
    · intro a _ ha
      rw [if_neg (by simpa using ha), zero_mul]
  have hLtri : L.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [L, Matrix.of_apply]
    rw [if_neg (not_le.mpr hij')]
  have hLdet : L.det = ∏ r, (∏ b ∈ (Finset.Iic r).erase r, (x r - x b))⁻¹ := by
    rw [Matrix.det_of_isLowerTriangular L hLtri]
    exact Finset.prod_congr rfl fun r _ => by simp [L]
  have hV : (∏ i : Fin D, ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i)) =
      ∏ r : Fin D, ∏ b ∈ (Finset.Iic r).erase r, (x r - x b) := by
    refine (Finset.prod_comm' (fun r b => ?_)).symm
    simp only [Finset.mem_univ, true_and, and_true, Finset.mem_erase, Finset.mem_Iic,
      Finset.mem_filter]
    exact ⟨fun h => lt_of_le_of_ne h.2 h.1, fun h => ⟨h.ne, h.le⟩⟩
  have hne : (∏ r : Fin D, ∏ b ∈ (Finset.Iic r).erase r, (x r - x b)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hb).1 (hx h).symm
  rw [hmul, Matrix.det_mul, hLdet, Finset.prod_inv_distrib, hV, mul_inv_cancel_left₀ hne]

/-! ## Section 3: Chebyshev Vandermonde bound -/

/-- A constant product over the pairs `i < j` in `Fin D` is a `D * (D - 1) / 2`-th power. -/
private lemma prod_prod_Ioi_const (D : ℕ) (c : ℝ) :
    ∏ i : Fin D, ∏ _j ∈ Finset.Ioi i, c = c ^ (D * (D - 1) / 2) := by
  simp only [Finset.prod_const, Fin.card_Ioi]
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => D - 1 - i) D,
    Finset.sum_range_reflect (fun i => i) D, Finset.sum_range_id]

/-- The product of the leading coefficients of the Chebyshev polynomials `T_0, …, T_n`,
times `2 ^ n`, is `2 ^ ((n + 1) * n / 2)`. -/
private lemma prod_two_pow_pred_mul (n : ℕ) :
    (∏ i : Fin (n + 1), (2 : ℝ) ^ ((i : ℕ) - 1)) * 2 ^ n = 2 ^ ((n + 1) * n / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n + 1 + 1) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1) := by
      rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
    rw [Fin.prod_univ_castSucc, h, pow_add _ ((n + 1) * n / 2), ← ih]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]

/-- The determinant of the matrix of the Chebyshev polynomials `T_0, …, T_{D-1}` evaluated at
the nodes `t` is the Vandermonde determinant times the product of the leading coefficients. -/
private lemma det_eval_chebyshev (D : ℕ) (t : Fin D → ℝ) :
    (Matrix.of fun i j : Fin D => (Polynomial.Chebyshev.T ℝ ((j : ℕ) : ℤ)).eval (t i)).det =
      (Matrix.vandermonde t).det * ∏ i : Fin D, (2 : ℝ) ^ ((i : ℕ) - 1) := by
  have h_deg : ∀ i : Fin D, (Polynomial.Chebyshev.T ℝ ((i : ℕ) : ℤ)).natDegree = i := fun i => by
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials t
      (fun i : Fin D => Polynomial.Chebyshev.T ℝ ((i : ℕ) : ℤ)) (fun i => (h_deg i).le),
    Matrix.det_mul, Matrix.det_of_isUpperTriangular
      (Matrix.matrixOfPolynomials_blockTriangular _ (fun i => (h_deg i).le))]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := Polynomial.Chebyshev.leadingCoeff_T ℝ ((i : ℕ) : ℤ)
  rw [← Polynomial.coeff_natDegree, h_deg i, Int.natAbs_natCast] at h
  rw [Matrix.of_apply, h]

/-- **Chebyshev Vandermonde bound.** -/
theorem abs_vandermonde_le_chebyshev {D : ℕ} (hD : 1 ≤ D) {a Δ : ℝ} (hΔ : 0 < Δ)
    (xs : Fin D → ℝ) (hxs : ∀ r, xs r ∈ Set.Icc a (a + Δ)) :
    |∏ i : Fin D, ∏ j ∈ Finset.univ.filter (i < ·), (xs j - xs i)| ≤
      (D.factorial : ℝ) * (2 : ℝ) ^ (D - 1) * (Δ / 4) ^ (D * (D - 1) / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set N := (n + 1) * n / 2 with hN
  set t : Fin (n + 1) → ℝ := fun r => 2 * (xs r - (a + Δ / 2)) / Δ with ht
  have ht_abs : ∀ r, |t r| ≤ 1 := fun r => by
    obtain ⟨h1, h2⟩ := hxs r
    rw [abs_le, ht]
    constructor
    · rw [le_div_iff₀ hΔ]; linarith
    · rw [div_le_iff₀ hΔ]; linarith
  have hprod : ∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (i < ·), (xs j - xs i) =
      (Δ / 2) ^ N * (Matrix.vandermonde t).det := by
    have hcard := prod_prod_Ioi_const (n + 1) (Δ / 2)
    rw [Nat.add_sub_cancel] at hcard
    rw [Matrix.det_vandermonde, hN, ← hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr (by ext; simp) fun j _ => ?_
    simp only [ht]
    field_simp
    ring
  set c : ℝ := ∏ i : Fin (n + 1), (2 : ℝ) ^ ((i : ℕ) - 1)
  have hc_pos : 0 < c := Finset.prod_pos fun i _ => by positivity
  have hdet := det_eval_chebyshev (n + 1) t
  have hle : |(Matrix.vandermonde t).det| * c ≤ (n + 1).factorial := by
    have h := Matrix.det_le (A := Matrix.of fun i j : Fin (n + 1) =>
      (Polynomial.Chebyshev.T ℝ ((j : ℕ) : ℤ)).eval (t i)) (abv := AbsoluteValue.abs) (x := 1)
      (fun i j => Polynomial.Chebyshev.abs_eval_T_real_le_one _ (ht_abs i))
    rw [hdet] at h
    simpa [abs_mul, abs_of_pos hc_pos] using h
  have h2 : (2 : ℝ) ^ N = c * 2 ^ n := (prod_two_pow_pred_mul n).symm
  rw [hprod, abs_mul, abs_of_nonneg (by positivity)]
  calc (Δ / 2) ^ N * |(Matrix.vandermonde t).det|
      = 2 ^ n * (Δ / 4) ^ N * (|(Matrix.vandermonde t).det| * c) := by
        rw [show Δ / 2 = Δ / 4 * 2 by ring, mul_pow, h2]; ring
    _ ≤ 2 ^ n * (Δ / 4) ^ N * (n + 1).factorial := by gcongr
    _ = (n + 1).factorial * 2 ^ n * (Δ / 4) ^ N := by ring

/-! ## Section 4: Determinant bounds and integer cofactor kernel vectors -/

private lemma norm_sign_intCast {𝕜 : Type*} [NormedField 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (σ : Equiv.Perm n) : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Leibniz bound with row and column factors. -/
theorem norm_det_le_factorial_mul_prod {𝕜 : Type*} [NormedField 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) (rowb colb : n → ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ rowb i * colb j) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * (∏ i, rowb i) * ∏ j, colb j := by
  rw [Matrix.det_apply']
  calc ‖∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, A (σ i) i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, (∏ i, rowb i) * ∏ j, colb j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_sign_intCast σ, one_mul, norm_prod]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ i, rowb (σ i) * colb i :=
              Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hA (σ i) i)
          _ = (∏ i, rowb i) * ∏ j, colb j := by
              rw [Finset.prod_mul_distrib, Equiv.prod_comp σ rowb]
    _ = ((Fintype.card n).factorial : ℝ) * (∏ i, rowb i) * ∏ j, colb j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_assoc]

private lemma norm_prod_sub_prod_le {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} (S : Finset ι)
    (a b : ι → 𝕜) (c : ι → ℝ) (η : ℝ) (ha : ∀ i ∈ S, ‖a i‖ ≤ c i) (hb : ∀ i ∈ S, ‖b i‖ ≤ c i)
    (hab : ∀ i ∈ S, ‖a i - b i‖ ≤ c i * η) :
    ‖∏ i ∈ S, a i - ∏ i ∈ S, b i‖ ≤ (S.card : ℝ) * (∏ i ∈ S, c i) * η := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i₀ S hi₀ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons, Finset.card_cons]
    have ha₀ := ha i₀ (Finset.mem_cons_self _ _)
    have hab₀ := hab i₀ (Finset.mem_cons_self _ _)
    have ih' := ih (fun i hi => ha i (Finset.mem_cons_of_mem hi))
      (fun i hi => hb i (Finset.mem_cons_of_mem hi))
      (fun i hi => hab i (Finset.mem_cons_of_mem hi))
    have hc₀ : 0 ≤ c i₀ := (norm_nonneg _).trans ha₀
    have hcη₀ : 0 ≤ c i₀ * η := (norm_nonneg _).trans hab₀
    have hPb : ‖∏ i ∈ S, b i‖ ≤ ∏ i ∈ S, c i := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _)
        (fun i hi => hb i (Finset.mem_cons_of_mem hi))
    have key : a i₀ * ∏ i ∈ S, a i - b i₀ * ∏ i ∈ S, b i =
        a i₀ * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a i₀ - b i₀) * ∏ i ∈ S, b i := by ring
    rw [key]
    calc ‖a i₀ * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a i₀ - b i₀) * ∏ i ∈ S, b i‖
        ≤ ‖a i₀‖ * ‖∏ i ∈ S, a i - ∏ i ∈ S, b i‖ + ‖a i₀ - b i₀‖ * ‖∏ i ∈ S, b i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ c i₀ * ((S.card : ℝ) * (∏ i ∈ S, c i) * η) + c i₀ * η * ∏ i ∈ S, c i :=
          add_le_add (mul_le_mul ha₀ ih' (norm_nonneg _) hc₀)
            (mul_le_mul hab₀ hPb (norm_nonneg _) hcη₀)
      _ = ((S.card + 1 : ℕ) : ℝ) * (c i₀ * ∏ i ∈ S, c i) * η := by
          push_cast
          ring

/-- Column-wise relative perturbation bound for determinants. -/
theorem norm_det_sub_det_le {𝕜 : Type*} [NormedField 𝕜] {n : Type*} [Fintype n]
    [DecidableEq n] (A B : Matrix n n 𝕜) (colb : n → ℝ) (η : ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ colb j) (hB : ∀ i j, ‖B i j‖ ≤ colb j)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ colb j * η) :
    ‖A.det - B.det‖ ≤
      ((Fintype.card n).factorial : ℝ) * (Fintype.card n : ℝ) * (∏ j, colb j) * η := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  calc ‖∑ σ : Equiv.Perm n, (((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, A (σ i) i -
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, B (σ i) i)‖
      ≤ ∑ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, A (σ i) i -
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i, B (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, (Fintype.card n : ℝ) * (∏ j, colb j) * η := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [← mul_sub, norm_mul, norm_sign_intCast σ, one_mul]
        have h := norm_prod_sub_prod_le Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)
          colb η (fun i _ => hA (σ i) i) (fun i _ => hB (σ i) i) (fun i _ => hAB (σ i) i)
        rwa [Finset.card_univ] at h
    _ = ((Fintype.card n).factorial : ℝ) * (Fintype.card n : ℝ) * (∏ j, colb j) * η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
        ring

/-- If all maximal minors of an integer `n × k` matrix vanish, some nonzero integer vector of
bounded cofactors lies in its kernel. -/
theorem exists_int_kernel_vector {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin k) ℤ)
    (colb : Fin k → ℝ) (hcol : ∀ s, 1 ≤ colb s) (hA : ∀ r s, |(A r s : ℝ)| ≤ colb s)
    (hdet : ∀ ι : Fin k → Fin n, (A.submatrix ι id).det = 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧ (∀ r, ∑ s, c s * A r s = 0) ∧
      ∀ s, |(c s : ℝ)| ≤ (k.factorial : ℝ) * ∏ s', colb s' := by
  induction k with
  | zero => exact absurd (hdet Fin.elim0) (by simp)
  | succ k ih =>
    have hbd : ∀ j : Fin (k + 1), (k.factorial : ℝ) * ∏ s, colb (j.succAbove s) ≤
        ((k + 1).factorial : ℝ) * ∏ s', colb s' := by
      intro j
      rw [Fin.prod_univ_succAbove colb j]
      have hP : 0 ≤ ∏ s, colb (j.succAbove s) :=
        Finset.prod_nonneg fun s _ => zero_le_one.trans (hcol _)
      exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k)))
        (le_mul_of_one_le_left hP (hcol j)) hP (Nat.cast_nonneg _)
    by_cases h : ∀ ι : Fin k → Fin n, (A.submatrix ι Fin.castSucc).det = 0
    · obtain ⟨c', hc'0, hc'ker, hc'bd⟩ := ih (A.submatrix id Fin.castSucc)
        (fun s => colb s.castSucc) (fun s => hcol _) (fun r s => hA r _) h
      refine ⟨Fin.snoc c' 0, fun hzero => hc'0 ?_, fun r => ?_, fun s => ?_⟩
      · funext s
        have hs := congrFun hzero s.castSucc
        simpa using hs
      · rw [Fin.sum_univ_castSucc]
        simpa using hc'ker r
      · induction s using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last, Int.cast_zero, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun s _ => zero_le_one.trans (hcol s))
        | cast s =>
          rw [Fin.snoc_castSucc]
          have hlast := hbd (Fin.last k)
          rw [Fin.succAbove_last] at hlast
          exact (hc'bd s).trans hlast
    · obtain ⟨ι, hι⟩ := not_forall.mp h
      refine ⟨fun j => (-1) ^ (j : ℕ) * (A.submatrix ι j.succAbove).det,
        fun hzero => hι ?_, fun r => ?_, fun j => ?_⟩
      · have hlast := congrFun hzero (Fin.last k)
        simpa [Fin.succAbove_last] using hlast
      · have hsub : ∀ j : Fin (k + 1),
            (A.submatrix (Fin.cons r ι) id).submatrix Fin.succ j.succAbove =
              A.submatrix ι j.succAbove := by
          intro j
          ext a b
          simp
        calc ∑ s : Fin (k + 1), (-1) ^ (s : ℕ) * (A.submatrix ι s.succAbove).det * A r s
            = ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * (A.submatrix (Fin.cons r ι) id) 0 j *
                ((A.submatrix (Fin.cons r ι) id).submatrix Fin.succ j.succAbove).det := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hsub j, Matrix.submatrix_apply, Fin.cons_zero, id]
              ring
          _ = 0 := by rw [← Matrix.det_succ_row_zero, hdet]
      · have h1 : |(((-1) ^ (j : ℕ) * (A.submatrix ι j.succAbove).det : ℤ) : ℝ)| =
            ‖((A.submatrix ι j.succAbove).map fun x => (x : ℝ)).det‖ := by
          rw [Int.cast_mul, abs_mul, Int.cast_pow, abs_pow, Int.cast_neg, Int.cast_one, abs_neg,
            abs_one, one_pow, one_mul, Int.cast_det, Real.norm_eq_abs]
        have h2 := norm_det_le_factorial_mul_prod
          ((A.submatrix ι j.succAbove).map fun x => (x : ℝ)) (fun _ => 1)
          (fun s => colb (j.succAbove s)) (fun i s => by simpa using hA (ι i) (j.succAbove s))
        rw [Fintype.card_fin, Finset.prod_const_one, mul_one] at h2
        rw [h1]
        exact h2.trans (hbd j)

/-! ## Section 5: Step A determinant bound for the shifted-binomial system -/

/-- Determinant bound for a divided-difference matrix whose first `m` columns come from
polynomials `p s` of degree at most `s`: the top-left `m × m` block is upper triangular with
diagonal `(p s).coeff s`, the bottom-left block vanishes, and the bottom-right block is
bounded by the Leibniz expansion. -/
theorem norm_det_divDiff_le {D m n : ℕ} (hD : D = m + n) (x : Fin D → ℂ)
    (hx : Function.Injective x) (Φ : ℕ → ℂ → ℂ) (p : ℕ → Polynomial ℂ)
    (hp : ∀ s < m, (p s).natDegree ≤ s) (hΦ : ∀ s < m, ∀ z, Φ s z = (p s).eval z)
    (rowb colb : ℕ → ℝ)
    (hbd : ∀ r s : Fin D, m ≤ (r : ℕ) → m ≤ (s : ℕ) →
      ‖nodeDivDiff (Finset.Iic r) x (Φ s)‖ ≤ rowb ((r : ℕ) - m) * colb ((s : ℕ) - m)) :
    ‖(Matrix.of fun r s : Fin D => nodeDivDiff (Finset.Iic r) x (Φ s)).det‖ ≤
      (∏ i ∈ Finset.range m, ‖(p i).coeff i‖) * (n.factorial : ℝ) *
        (∏ r ∈ Finset.range n, rowb r) * ∏ s ∈ Finset.range n, colb s := by
  subst hD
  set M : Matrix (Fin (m + n)) (Fin (m + n)) ℂ :=
    Matrix.of fun r s => nodeDivDiff (Finset.Iic r) x (Φ s) with hM
  have hpoly : ∀ r s : Fin (m + n), (s : ℕ) < m → (s : ℕ) ≤ (r : ℕ) →
      M r s = (p s).coeff r := by
    intro r s hs hsr
    have hcard : (Finset.Iic r).card = (r : ℕ) + 1 := Fin.card_Iic r
    have hfun : Φ s = fun z => (p s).eval z := funext (hΦ s hs)
    have hdeg : (p s).degree < ((Finset.Iic r).card : WithBot ℕ) := by
      rw [hcard]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      exact_mod_cast Nat.lt_succ_of_le ((hp s hs).trans hsr)
    rw [hM, Matrix.of_apply, hfun, nodeDivDiff_polynomial hx.injOn hdeg, hcard,
      Nat.add_sub_cancel]
  have hzero : ∀ r s : Fin (m + n), (s : ℕ) < m → (s : ℕ) < (r : ℕ) → M r s = 0 := by
    intro r s hs hsr
    rw [hpoly r s hs hsr.le]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hp s hs) hsr)
  have hblock : M.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks
      (Matrix.of fun i j : Fin m => M (Fin.castAdd n i) (Fin.castAdd n j))
      (Matrix.of fun (i : Fin m) (j : Fin n) => M (Fin.castAdd n i) (Fin.natAdd m j)) 0
      (Matrix.of fun i j : Fin n => M (Fin.natAdd m i) (Fin.natAdd m j)) := by
    ext (i | i) (j | j)
    · simp
    · simp
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hzero _ _ (by simp) (by simp; omega)
    · simp
  have hA : (Matrix.of fun i j : Fin m => M (Fin.castAdd n i) (Fin.castAdd n j)).det =
      ∏ i : Fin m, (p i).coeff i := by
    rw [Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_congr rfl fun i _ => by
        rw [Matrix.of_apply, hpoly _ _ (by simp) le_rfl]
        simp
    · intro i j hij
      exact hzero _ _ (by simp) (by simpa using hij)
  have hB : ‖(Matrix.of fun i j : Fin n => M (Fin.natAdd m i) (Fin.natAdd m j)).det‖ ≤
      (n.factorial : ℝ) * (∏ r ∈ Finset.range n, rowb r) * ∏ s ∈ Finset.range n, colb s := by
    have h := norm_det_le_factorial_mul_prod
      (Matrix.of fun i j : Fin n => M (Fin.natAdd m i) (Fin.natAdd m j))
      (fun i => rowb i) (fun j => colb j) (fun i j => by
        have h1 := hbd (Fin.natAdd m i) (Fin.natAdd m j) (by simp) (by simp)
        simpa [hM] using h1)
    rwa [Fintype.card_fin, Fin.prod_univ_eq_prod_range rowb n,
      Fin.prod_univ_eq_prod_range colb n] at h
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M, hblock,
    Matrix.det_fromBlocks_zero₂₁, norm_mul, hA, norm_prod,
    Fin.prod_univ_eq_prod_range (fun i => ‖(p i).coeff i‖) m]
  calc (∏ i ∈ Finset.range m, ‖(p i).coeff i‖) *
        ‖(Matrix.of fun i j : Fin n => M (Fin.natAdd m i) (Fin.natAdd m j)).det‖
      ≤ (∏ i ∈ Finset.range m, ‖(p i).coeff i‖) * ((n.factorial : ℝ) *
          (∏ r ∈ Finset.range n, rowb r) * ∏ s ∈ Finset.range n, colb s) :=
        mul_le_mul_of_nonneg_left hB (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (∏ i ∈ Finset.range m, ‖(p i).coeff i‖) * (n.factorial : ℝ) *
          (∏ r ∈ Finset.range n, rowb r) * ∏ s ∈ Finset.range n, colb s := by ring

/-- The explicit Step A upper bound for the shifted-binomial Bombieri–Pila determinant with
`3 * m` nodes in an interval of length `Δ`, all within distance `δ` of the centre `m_star`,
contour radius `R` and `‖f‖ ≤ Bf` on the contour. -/
noncomputable def stepABound (m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  ((3 * m).factorial : ℝ) * 2 ^ (3 * m - 1) * (Δ / 4) ^ (3 * m * (3 * m - 1) / 2) *
    (∏ i ∈ Finset.range m, (1 / (i.factorial : ℝ))) * ((2 * m).factorial : ℝ) *
    (∏ r ∈ Finset.range (2 * m), R / (R - δ) ^ (m + r + 1)) *
    (∏ i ∈ Finset.range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ))) ^ 2 * Bf ^ m * (Bf ^ 2) ^ m

private lemma prod_range_two_mul_col {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (B : ℝ) :
    ∏ s ∈ Finset.range (2 * m), (c (s % m) * B ^ (1 + s / m)) =
      (∏ i ∈ Finset.range m, c i) ^ 2 * B ^ m * (B ^ 2) ^ m := by
  have h1 : ∀ s ∈ Finset.range m, c (s % m) * B ^ (1 + s / m) = c s * B := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rw [Nat.mod_eq_of_lt hs', Nat.div_eq_of_lt hs', add_zero, pow_one]
  have h2 : ∀ s ∈ Finset.range m, c ((m + s) % m) * B ^ (1 + (m + s) / m) = c s * B ^ 2 := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    have e : 1 + (m + s) / m = 2 := by
      rw [Nat.add_div_left _ hm, Nat.div_eq_of_lt hs']
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs', e]
  rw [two_mul, Finset.prod_range_add, Finset.prod_congr rfl h1, Finset.prod_congr rfl h2,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range]
  ring

private lemma prod_fin_three_mul_col {m : ℕ} (hm : 0 < m) (B Y : ℝ) :
    ∏ s : Fin (3 * m), (B * Y ^ ((s : ℕ) / m)) = B ^ (3 * m) * Y ^ (3 * m) := by
  have h0 : ∀ s ∈ Finset.range m, B * Y ^ (s / m) = B := by
    intro s hs
    rw [Nat.div_eq_of_lt (Finset.mem_range.mp hs), pow_zero, mul_one]
  have h1 : ∀ s ∈ Finset.range m, B * Y ^ ((m + s) / m) = B * Y := by
    intro s hs
    rw [Nat.add_div_left _ hm, Nat.div_eq_of_lt (Finset.mem_range.mp hs), zero_add, pow_one]
  have h2 : ∀ s ∈ Finset.range m, B * Y ^ ((m + m + s) / m) = B * Y ^ 2 := by
    intro s hs
    rw [Nat.add_assoc, Nat.add_div_left _ hm, Nat.add_div_left _ hm,
      Nat.div_eq_of_lt (Finset.mem_range.mp hs)]
  rw [Fin.prod_univ_eq_prod_range (fun s => B * Y ^ (s / m)) (3 * m),
    show 3 * m = m + m + m by ring, Finset.prod_range_add, Finset.prod_range_add,
    Finset.prod_congr rfl h0, Finset.prod_congr rfl h1, Finset.prod_congr rfl h2,
    Finset.prod_const, Finset.prod_const, Finset.prod_const, Finset.card_range]
  ring

/-- **Step A determinant bound** (Newton divided differences + Chebyshev Vandermonde bound +
Cauchy contour bound) for the complex shifted-binomial matrix
`(binom(x_r - m_star, s % m) * f(x_r) ^ (s / m))` on `3 * m` distinct real nodes. -/
theorem norm_det_shiftedBinom_le {m : ℕ} (hm : 1 ≤ m) (m_star : ℤ) {a Δ δ R Bf : ℝ}
    (hΔ : 0 < Δ) (hδR : δ < R) {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : Metric.closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf)
    (x : Fin (3 * m) → ℝ) (hx : Function.Injective x) (hxa : ∀ r, x r ∈ Set.Icc a (a + Δ))
    (hxδ : ∀ r, |x r - (m_star : ℝ)| ≤ δ) :
    ‖(Matrix.of fun r s : Fin (3 * m) =>
        shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)).det‖ ≤
      stepABound m Δ δ R Bf := by
  have hD : 3 * m = m + 2 * m := by ring
  have hm0 : 0 < m := hm
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hxδ ⟨0, by omega⟩)
  have hR : 0 < R := lt_of_le_of_lt hδ0 hδR
  have hRδ : 0 < R - δ := sub_pos.mpr hδR
  have hBf0 : 0 ≤ Bf := by
    have hz : ((m_star : ℂ) + (R : ℂ)) ∈ Metric.sphere (m_star : ℂ) R := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
    exact (norm_nonneg _).trans (hBf _ hz)
  let xc : Fin (3 * m) → ℂ := fun r => (x r : ℂ)
  have hxc_inj : Function.Injective xc := fun i j h => hx (Complex.ofReal_injective h)
  let Φ : ℕ → ℂ → ℂ := fun s z => shiftedBinomC m_star (s % m) z * f z ^ (s / m)
  have hmat : (Matrix.of fun r s : Fin (3 * m) =>
      shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)) =
      Matrix.of fun r s : Fin (3 * m) => Φ s (xc r) := rfl
  have hNewton := det_eval_eq_vandermonde_mul_det_divDiff xc hxc_inj
    (fun s : Fin (3 * m) => Φ s)
  have hV : ‖∏ i : Fin (3 * m), ∏ j ∈ Finset.univ.filter (i < ·), (xc j - xc i)‖ ≤
      ((3 * m).factorial : ℝ) * 2 ^ (3 * m - 1) * (Δ / 4) ^ (3 * m * (3 * m - 1) / 2) := by
    have h := abs_vandermonde_le_chebyshev (by omega : 1 ≤ 3 * m) hΔ x hxa
    have hcast : (∏ i : Fin (3 * m), ∏ j ∈ Finset.univ.filter (i < ·), (xc j - xc i)) =
        ((∏ i : Fin (3 * m), ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact h
  have hΦdiff : ∀ s, DiffContOnCl ℂ (Φ s) (Metric.ball (m_star : ℂ) R) := by
    intro s
    have hb : Differentiable ℂ (shiftedBinomC m_star (s % m)) := by
      have h1 : shiftedBinomC m_star (s % m) =
          fun z => (shiftedBinomPoly m_star (s % m)).eval z :=
        funext (shiftedBinomC_eq_eval m_star _)
      rw [h1]
      exact Polynomial.differentiable _
    exact (hb.differentiableOn.mul (hf.pow _)).diffContOnCl_ball hU
  have hxcδ : ∀ r, ‖xc r - (m_star : ℂ)‖ ≤ δ := by
    intro r
    have h1 : xc r - (m_star : ℂ) = ((x r - (m_star : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    exact hxδ r
  have hsphere : ∀ s, ∀ z ∈ Metric.sphere (m_star : ℂ) R,
      ‖Φ s z‖ ≤ (R + ((s % m : ℕ) : ℝ)) ^ (s % m) / ((s % m).factorial : ℝ) *
        Bf ^ (s / m) := by
    intro s z hz
    have hzR : ‖z - (m_star : ℂ)‖ = R := mem_sphere_iff_norm.mp hz
    have h1 := norm_shiftedBinomC_le m_star (s % m) z
    rw [hzR] at h1
    have h2 : ‖Φ s z‖ = ‖shiftedBinomC m_star (s % m) z‖ * ‖f z‖ ^ (s / m) := by
      rw [← norm_pow, ← norm_mul]
    rw [h2]
    exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (hBf z hz) _) (by positivity)
      (by positivity)
  have hDD := norm_det_divDiff_le hD xc hxc_inj Φ (fun s => shiftedBinomPoly m_star s)
    (fun s _ => natDegree_shiftedBinomPoly_le m_star s)
    (fun s hs z => by
      change shiftedBinomC m_star (s % m) z * f z ^ (s / m) = _
      rw [Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs, pow_zero, mul_one, shiftedBinomC_eq_eval])
    (fun r => R / (R - δ) ^ (m + r + 1))
    (fun s => (R + ((s % m : ℕ) : ℝ)) ^ (s % m) / ((s % m).factorial : ℝ) * Bf ^ (1 + s / m))
    (by
      intro r s hr hs
      have h := norm_nodeDivDiff_le (S := Finset.Iic r) ⟨r, Finset.mem_Iic.mpr le_rfl⟩
        hxc_inj.injOn (fun a _ => hxcδ a) hδR (hΦdiff s) (hsphere s)
      rw [Fin.card_Iic] at h
      obtain ⟨t, ht⟩ : ∃ t, (s : ℕ) = m + t := ⟨(s : ℕ) - m, by omega⟩
      have e1 : m + ((r : ℕ) - m) + 1 = (r : ℕ) + 1 := by omega
      have e2 : ((s : ℕ) - m) % m = (s : ℕ) % m := by
        rw [ht, Nat.add_sub_cancel_left, Nat.add_mod_left]
      have e3 : 1 + ((s : ℕ) - m) / m = (s : ℕ) / m := by
        rw [ht, Nat.add_sub_cancel_left, Nat.add_div_left _ hm0, add_comm]
      rw [e1, e2, e3]
      exact h)
  have hcoef : ∏ i ∈ Finset.range m, ‖(shiftedBinomPoly m_star i).coeff i‖ =
      ∏ i ∈ Finset.range m, (1 / (i.factorial : ℝ)) :=
    Finset.prod_congr rfl fun i _ => by
      rw [coeff_shiftedBinomPoly, norm_inv, Complex.norm_natCast, one_div]
  have hcol := prod_range_two_mul_col hm0 (fun i => (R + (i : ℝ)) ^ i / (i.factorial : ℝ)) Bf
  rw [hcoef, hcol] at hDD
  rw [hmat, hNewton, norm_mul, stepABound]
  calc ‖∏ i : Fin (3 * m), ∏ j ∈ Finset.univ.filter (i < ·), (xc j - xc i)‖ *
        ‖(Matrix.of fun r s : Fin (3 * m) => nodeDivDiff (Finset.Iic r) xc (Φ s)).det‖
      ≤ (((3 * m).factorial : ℝ) * 2 ^ (3 * m - 1) * (Δ / 4) ^ (3 * m * (3 * m - 1) / 2)) *
        ((∏ i ∈ Finset.range m, (1 / (i.factorial : ℝ))) * ((2 * m).factorial : ℝ) *
          (∏ r ∈ Finset.range (2 * m), R / (R - δ) ^ (m + r + 1)) *
          ((∏ i ∈ Finset.range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ))) ^ 2 * Bf ^ m *
            (Bf ^ 2) ^ m)) :=
        mul_le_mul hV hDD (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Real form of `norm_det_shiftedBinom_le`: if `f` is real at the nodes, the real matrix
`(binom(x_r - m_star, s % m) * (Re f(x_r)) ^ (s / m))` satisfies the same bound. -/
theorem abs_det_shiftedBinom_le {m : ℕ} (hm : 1 ≤ m) (m_star : ℤ) {a Δ δ R Bf : ℝ}
    (hΔ : 0 < Δ) (hδR : δ < R) {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : Metric.closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf)
    (x : Fin (3 * m) → ℝ) (hx : Function.Injective x) (hxa : ∀ r, x r ∈ Set.Icc a (a + Δ))
    (hxδ : ∀ r, |x r - (m_star : ℝ)| ≤ δ) (hreal : ∀ r, (f (x r)).im = 0) :
    |(Matrix.of fun r s : Fin (3 * m) =>
        shiftedBinomR m_star ((s : ℕ) % m) (x r) * (f (x r)).re ^ ((s : ℕ) / m)).det| ≤
      stepABound m Δ δ R Bf := by
  have h := norm_det_shiftedBinom_le hm m_star hΔ hδR hf hU hBf x hx hxa hxδ
  have hmap : (Matrix.of fun r s : Fin (3 * m) =>
      shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)) =
      Complex.ofRealHom.mapMatrix (Matrix.of fun r s : Fin (3 * m) =>
        shiftedBinomR m_star ((s : ℕ) % m) (x r) * (f (x r)).re ^ ((s : ℕ) / m)) := by
    ext r s
    have hfr : f (x r) = ((f (x r)).re : ℂ) := Complex.ext rfl (by simp [hreal r])
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [shiftedBinomC_ofReal, ← hfr]
  rw [hmap, ← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

/-! ## Section 6: Integer quadratic relation extraction -/

private lemma norm_pow_sub_pow_le_of_lt_three {y w : ℂ} {W ε : ℝ} (hW : 1 ≤ W) (hy : ‖y‖ ≤ W)
    (hw : ‖w‖ ≤ W) (hyw : ‖y - w‖ ≤ ε) {j : ℕ} (hj : j < 3) :
    ‖y ^ j - w ^ j‖ ≤ W ^ j * (2 * ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hyw
  interval_cases j
  · simp only [pow_zero, sub_self, norm_zero, one_mul]
    linarith
  · simp only [pow_one]
    nlinarith
  · have h1 : y ^ 2 - w ^ 2 = (y - w) * (y + w) := by ring
    have h2 : ‖y + w‖ ≤ 2 * W := (norm_add_le _ _).trans (by linarith)
    rw [h1, norm_mul]
    have h3 : 0 ≤ ε * W * (W - 1) := mul_nonneg (mul_nonneg hε (by linarith)) (by linarith)
    calc ‖y - w‖ * ‖y + w‖ ≤ ε * (2 * W) := mul_le_mul hyw h2 (norm_nonneg _) hε
      _ ≤ W ^ 2 * (2 * ε) := by nlinarith [h3]

/-- **Step A integer quadratic relation extraction** (general interval form).

If `N` integer points `(xs r, ys r)` with strictly increasing `xs r ∈ [a, a + Δ]`,
`|xs r - m_star| ≤ δ < R`, lie within `ε_y` of the graph of a function `f` holomorphic on the
closed disc `|z - m_star| ≤ R`, and both the divided-difference bound `stepABound` and the
perturbation bound are `< 1 / 2`, then there is a nonzero integer relation
`∑ j < 3, (∑ i < m, c j i * binom(x - m_star, i)) * y ^ j = 0` vanishing at all `N` points,
with explicitly bounded coefficients. -/
theorem exists_int_quad_relation_of_interval {m N : ℕ} (hm : 1 ≤ m) (m_star : ℤ)
    {a Δ δ R Bf Y_max ε_y : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ) (hδR : δ < R) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hU : Metric.closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf)
    (xs ys : Fin N → ℤ) (hxs : StrictMono xs)
    (hxa : ∀ r, (xs r : ℝ) ∈ Set.Icc a (a + Δ))
    (hxδ : ∀ r, |(xs r : ℝ) - (m_star : ℝ)| ≤ δ)
    (hys : ∀ r, |(ys r : ℝ)| ≤ Y_max)
    (hε : ∀ r, ‖(ys r : ℂ) - f (xs r : ℂ)‖ ≤ ε_y)
    (hsmall : stepABound m Δ δ R Bf < 1 / 2)
    (hpert : ((3 * m).factorial : ℝ) * (3 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (3 * m) *
      (max 1 Y_max + ε_y) ^ (3 * m) * (2 * ε_y) < 1 / 2) :
    ∃ c : Fin 3 → Fin m → ℤ, (∃ j i, c j i ≠ 0) ∧
      (∀ r, ∑ j : Fin 3, (∑ i : Fin m,
        (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) ∧
      ∀ j i, |(c j i : ℝ)| ≤ ((3 * m).factorial : ℝ) * ((δ + (m : ℝ)) ^ m) ^ (3 * m) *
        (max 1 Y_max) ^ (3 * m) := by
  classical
  have hm0 : 0 < m := hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set Bb : ℝ := (δ + (m : ℝ)) ^ m with hBb
  have hBb1 : 1 ≤ Bb := one_le_pow₀ (by linarith)
  set Yb : ℝ := max 1 Y_max with hYb
  have hYb1 : 1 ≤ Yb := le_max_left _ _
  have hbinom : ∀ i : ℕ, i < m → ∀ r, |shiftedBinomR m_star i (xs r : ℝ)| ≤ Bb := by
    intro i hi r
    refine (abs_shiftedBinomR_le m_star i _).trans ?_
    have hi' : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.le
    have h1 : (|(xs r : ℝ) - (m_star : ℝ)| + (i : ℝ)) ^ i ≤ (δ + (m : ℝ)) ^ i :=
      pow_le_pow_left₀ (by positivity) (by linarith [hxδ r]) i
    have h2 : (δ + (m : ℝ)) ^ i ≤ (δ + (m : ℝ)) ^ m := pow_le_pow_right₀ (by linarith) hi.le
    have h3 : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    exact (div_le_self (by positivity) h3).trans (h1.trans h2)
  let A : Matrix (Fin N) (Fin (3 * m)) ℤ := Matrix.of fun r s =>
    shiftedBinomZ m_star ((s : ℕ) % m) (xs r) * ys r ^ ((s : ℕ) / m)
  have hAbd : ∀ r s, |(A r s : ℝ)| ≤ Bb * Yb ^ ((s : ℕ) / m) := by
    intro r s
    have h1 : (A r s : ℝ) = shiftedBinomR m_star ((s : ℕ) % m) (xs r : ℝ) *
        (ys r : ℝ) ^ ((s : ℕ) / m) := by
      rw [shiftedBinomR_intCast]
      simp only [A, Matrix.of_apply]
      push_cast
      rfl
    rw [h1, abs_mul, abs_pow]
    exact mul_le_mul (hbinom _ (Nat.mod_lt _ hm0) r)
      (pow_le_pow_left₀ (abs_nonneg _) ((hys r).trans (le_max_right _ _)) _) (by positivity)
      (by positivity)
  have hdet : ∀ ι : Fin (3 * m) → Fin N, (A.submatrix ι id).det = 0 := by
    intro ι
    by_cases hι : Function.Injective ι
    · have hι0 : 0 < 3 * m := by omega
      let x : Fin (3 * m) → ℝ := fun r => (xs (ι r) : ℝ)
      have hx_inj : Function.Injective x := fun i j h =>
        hι (hxs.injective (Int.cast_injective h))
      have hε0 : 0 ≤ ε_y := (norm_nonneg _).trans (hε (ι ⟨0, hι0⟩))
      set W : ℝ := Yb + ε_y with hW
      have hW1 : 1 ≤ W := by linarith
      let B : Matrix (Fin (3 * m)) (Fin (3 * m)) ℂ := Matrix.of fun r s =>
        shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)
      have hBdet : ‖B.det‖ ≤ stepABound m Δ δ R Bf :=
        norm_det_shiftedBinom_le hm m_star hΔ hδR hf hU hBf x hx_inj (fun r => hxa (ι r))
          (fun r => hxδ (ι r))
      let AC : Matrix (Fin (3 * m)) (Fin (3 * m)) ℂ := Matrix.of fun r s =>
        shiftedBinomC m_star ((s : ℕ) % m) (x r) * (ys (ι r) : ℂ) ^ ((s : ℕ) / m)
      have hxcast : ∀ r, ((x r : ℝ) : ℂ) = ((xs (ι r) : ℤ) : ℂ) := fun r => by
        simp only [x, Complex.ofReal_intCast]
      have hACdet : AC.det = (((A.submatrix ι id).det : ℤ) : ℂ) := by
        rw [Int.cast_det]
        congr 1
        ext r s
        simp only [AC, A, Matrix.of_apply, Matrix.map_apply, Matrix.submatrix_apply, id]
        rw [hxcast, shiftedBinomC_intCast]
        push_cast
        rfl
      have hbC : ∀ r s, ‖shiftedBinomC m_star ((s : ℕ) % m) (x r)‖ ≤ Bb := by
        intro r s
        rw [shiftedBinomC_ofReal, Complex.norm_real, Real.norm_eq_abs]
        exact hbinom _ (Nat.mod_lt _ hm0) (ι r)
      have hyW : ∀ r, ‖(ys (ι r) : ℂ)‖ ≤ W := by
        intro r
        rw [Complex.norm_intCast]
        exact ((hys (ι r)).trans (le_max_right _ _)).trans (by linarith)
      have hfW : ∀ r, ‖f (x r)‖ ≤ W := by
        intro r
        have h1 : ‖f (x r)‖ ≤ ‖(ys (ι r) : ℂ)‖ + ‖(ys (ι r) : ℂ) - f (x r)‖ := by
          have h2 := norm_sub_le (ys (ι r) : ℂ) ((ys (ι r) : ℂ) - f (x r))
          rwa [sub_sub_cancel] at h2
        have h3 : ‖(ys (ι r) : ℂ)‖ ≤ Yb := by
          rw [Complex.norm_intCast]
          exact (hys (ι r)).trans (le_max_right _ _)
        have h4 := hε (ι r)
        rw [← hxcast] at h4
        linarith
      have hsm : ∀ s : Fin (3 * m), (s : ℕ) / m < 3 := fun s =>
        Nat.div_lt_of_lt_mul (by have := s.isLt; omega)
      have hpertb : ‖AC.det - B.det‖ ≤ ((3 * m).factorial : ℝ) * (3 * (m : ℝ)) *
          Bb ^ (3 * m) * W ^ (3 * m) * (2 * ε_y) := by
        have h := norm_det_sub_det_le AC B (fun s => Bb * W ^ ((s : ℕ) / m)) (2 * ε_y)
          (fun r s => by
            simp only [AC, Matrix.of_apply]
            rw [norm_mul, norm_pow]
            exact mul_le_mul (hbC r s) (pow_le_pow_left₀ (norm_nonneg _) (hyW r) _)
              (by positivity) (by positivity))
          (fun r s => by
            simp only [B, Matrix.of_apply]
            rw [norm_mul, norm_pow]
            exact mul_le_mul (hbC r s) (pow_le_pow_left₀ (norm_nonneg _) (hfW r) _)
              (by positivity) (by positivity))
          (fun r s => by
            simp only [AC, B, Matrix.of_apply]
            rw [← mul_sub, norm_mul, mul_assoc]
            have h4 := hε (ι r)
            rw [← hxcast] at h4
            exact mul_le_mul (hbC r s)
              (norm_pow_sub_pow_le_of_lt_three hW1 (hyW r) (hfW r) h4 (hsm s))
              (norm_nonneg _) (by positivity))
        rw [Fintype.card_fin, prod_fin_three_mul_col hm0 Bb W] at h
        calc ‖AC.det - B.det‖ ≤ ((3 * m).factorial : ℝ) * ((3 * m : ℕ) : ℝ) *
              (Bb ^ (3 * m) * W ^ (3 * m)) * (2 * ε_y) := h
          _ = ((3 * m).factorial : ℝ) * (3 * (m : ℝ)) * Bb ^ (3 * m) * W ^ (3 * m) *
              (2 * ε_y) := by
            push_cast
            ring
      have hlt : ‖AC.det‖ < 1 := by
        have h1 : ‖AC.det‖ ≤ ‖AC.det - B.det‖ + ‖B.det‖ := by
          have h2 := norm_add_le (AC.det - B.det) B.det
          rwa [sub_add_cancel] at h2
        linarith
      rw [hACdet, Complex.norm_intCast] at hlt
      have hlt' : |(A.submatrix ι id).det| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.mp hlt'
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, ι i = ι j ∧ i ≠ j := by
        simpa [Function.Injective] using hι
      exact Matrix.det_zero_of_row_eq hne (by
        ext s
        simp only [Matrix.submatrix_apply, hij])
  obtain ⟨c', hc'ne, hc'ker, hc'bd⟩ := exists_int_kernel_vector (3 * m) A
    (fun s => Bb * Yb ^ ((s : ℕ) / m))
    (fun s => one_le_mul_of_one_le_of_one_le hBb1 (one_le_pow₀ hYb1)) hAbd hdet
  rw [prod_fin_three_mul_col hm0 Bb Yb] at hc'bd
  let e : Fin 3 × Fin m ≃ Fin (3 * m) := finProdFinEquiv
  have he : ∀ (j : Fin 3) (i : Fin m), ((e (j, i) : Fin (3 * m)) : ℕ) = (i : ℕ) + m * (j : ℕ) :=
    fun j i => rfl
  have hmod : ∀ (j : Fin 3) (i : Fin m), ((e (j, i) : Fin (3 * m)) : ℕ) % m = (i : ℕ) :=
    fun j i => by rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hdiv : ∀ (j : Fin 3) (i : Fin m), ((e (j, i) : Fin (3 * m)) : ℕ) / m = (j : ℕ) :=
    fun j i => by rw [he, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt i.isLt, zero_add]
  refine ⟨fun j i => c' (e (j, i)), ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := Function.ne_iff.mp hc'ne
    refine ⟨(e.symm s).1, (e.symm s).2, ?_⟩
    simpa using hs
  · intro r
    have h := (Equiv.sum_comp e (fun s => c' s * A r s)).trans (hc'ker r)
    rw [Fintype.sum_prod_type] at h
    have h' := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at h'
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h'
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A, Matrix.of_apply, hmod, hdiv]
    push_cast
    rw [shiftedBinomR_intCast]
    ring
  · intro j i
    have h := hc'bd (e (j, i))
    rw [← mul_assoc] at h
    exact h

/-- **Step A integer quadratic relation extraction** (`exists_int_quad_relation`).

Symmetric-interval form with `|xs r - m_star| ≤ Δ_half < R`, `f` real at the nodes and
`|ys r - Re f(xs r)| ≤ ε_y`. -/
theorem exists_int_quad_relation {m N : ℕ} (hm : 1 ≤ m) (m_star : ℤ)
    {Δ_half R Bf Y_max ε_y : ℝ} (hΔ : 0 < Δ_half) (hΔR : Δ_half < R) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hU : Metric.closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf)
    (xs ys : Fin N → ℤ) (hxs : StrictMono xs)
    (hxΔ : ∀ r, |(xs r : ℝ) - (m_star : ℝ)| ≤ Δ_half)
    (hys : ∀ r, |(ys r : ℝ)| ≤ Y_max)
    (hreal : ∀ r, (f (xs r : ℂ)).im = 0)
    (hε : ∀ r, |(ys r : ℝ) - (f (xs r : ℂ)).re| ≤ ε_y)
    (hsmall : stepABound m (2 * Δ_half) Δ_half R Bf < 1 / 2)
    (hpert : ((3 * m).factorial : ℝ) * (3 * (m : ℝ)) * ((Δ_half + (m : ℝ)) ^ m) ^ (3 * m) *
      (max 1 Y_max + ε_y) ^ (3 * m) * (2 * ε_y) < 1 / 2) :
    ∃ c : Fin 3 → Fin m → ℤ, (∃ j i, c j i ≠ 0) ∧
      (∀ r, ∑ j : Fin 3, (∑ i : Fin m,
        (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) ∧
      ∀ j i, |(c j i : ℝ)| ≤ ((3 * m).factorial : ℝ) * ((Δ_half + (m : ℝ)) ^ m) ^ (3 * m) *
        (max 1 Y_max) ^ (3 * m) := by
  refine exists_int_quad_relation_of_interval hm m_star (a := (m_star : ℝ) - Δ_half)
    (by linarith : (0 : ℝ) < 2 * Δ_half) hΔ.le hΔR hf hU hBf xs ys hxs (fun r => ?_) hxΔ hys
    (fun r => ?_) hsmall hpert
  · have h := abs_le.mp (hxΔ r)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hfr : f (xs r : ℂ) = ((f (xs r : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hreal r])
    have h1 : (ys r : ℂ) - f (xs r : ℂ) = (((ys r : ℝ) - (f (xs r : ℂ)).re : ℝ) : ℂ) := by
      rw [hfr]
      push_cast
      rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    exact hε r

/-! ## Section 7: Non-degeneracy of shifted-binomial combinations -/

/-- If all coefficients above index `k` vanish, the `X ^ k` coefficient of the combination
`∑ i, c i • binom(X - m_star, i)` is `c k / k!`. -/
theorem coeff_sum_shiftedBinomPoly {m : ℕ} (m_star : ℤ) (c : Fin m → ℂ) (k : Fin m)
    (hk : ∀ i, k < i → c i = 0) :
    (∑ i : Fin m, Polynomial.C (c i) * shiftedBinomPoly m_star i).coeff k =
      c k * ((k : ℕ).factorial : ℂ)⁻¹ := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul, coeff_shiftedBinomPoly]
  · intro i _ hik
    rw [Polynomial.coeff_C_mul]
    rcases lt_or_gt_of_ne hik with h | h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_shiftedBinomPoly_le m_star i) h), mul_zero]
    · rw [hk i h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The combination `∑ i < m, c i • binom(X - m_star, i)` has degree less than `m`. -/
theorem natDegree_sum_shiftedBinomPoly_lt {m : ℕ} (hm : 0 < m) (m_star : ℤ) (c : Fin m → ℂ) :
    (∑ i : Fin m, Polynomial.C (c i) * shiftedBinomPoly m_star i).natDegree < m := by
  have h : (∑ i : Fin m, Polynomial.C (c i) * shiftedBinomPoly m_star i).natDegree ≤ m - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((natDegree_shiftedBinomPoly_le m_star i).trans (by omega))
  omega

/-- **Linear independence of shifted binomials on `≥ m` distinct nodes**: a combination
`∑ i < m, c i * binom(x - m_star, i)` vanishing at `N ≥ m` distinct points has `c = 0`. -/
theorem eq_zero_of_sum_shiftedBinomC_eq_zero {m N : ℕ} (hmN : m ≤ N) (m_star : ℤ)
    (x : Fin N → ℂ) (hx : Function.Injective x) (c : Fin m → ℂ)
    (h : ∀ r, ∑ i : Fin m, c i * shiftedBinomC m_star (i : ℕ) (x r) = 0) : c = 0 := by
  by_contra hc
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hc
  obtain ⟨k, hk_mem, hk_max⟩ := (Finset.univ.filter fun i => c i ≠ 0).exists_max_image id
    ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
  have hck : c k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hP0 : (∑ i : Fin m, Polynomial.C (c i) * shiftedBinomPoly m_star i) = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx (fun r => ?_) ?_
    · rw [Polynomial.eval_finsetSum, ← h r]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, shiftedBinomC_eq_eval]
    · rw [Fintype.card_fin]
      exact lt_of_lt_of_le (natDegree_sum_shiftedBinomPoly_lt hm m_star c) hmN
  have hcoef := coeff_sum_shiftedBinomPoly m_star c k (fun i hi => by
    by_contra hne
    exact absurd (hk_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) (not_le.mpr hi))
  rw [hP0, Polynomial.coeff_zero] at hcoef
  have hfac : ((k : ℕ).factorial : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact (mul_ne_zero hck hfac) hcoef.symm

/-- **Non-degeneracy of the Step A relation**: an integer quadratic relation in the
shifted-binomial basis vanishing at `N ≥ m` points with distinct abscissae cannot be a pure
polynomial relation in `x`: some coefficient of `y` or `y ^ 2` is nonzero. -/
theorem exists_ne_zero_of_int_quad_relation {m N : ℕ} (hmN : m ≤ N) (m_star : ℤ)
    (xs ys : Fin N → ℤ) (hxs : Function.Injective xs) (c : Fin 3 → Fin m → ℤ)
    (hc : ∃ j i, c j i ≠ 0)
    (hrel : ∀ r, ∑ j : Fin 3, (∑ i : Fin m,
      (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) :
    ∃ i, c 1 i ≠ 0 ∨ c 2 i ≠ 0 := by
  by_contra hcon
  have h12 : ∀ i, c 1 i = 0 ∧ c 2 i = 0 := fun i =>
    ⟨by_contra fun h => hcon ⟨i, Or.inl h⟩, by_contra fun h => hcon ⟨i, Or.inr h⟩⟩
  have h0 : (fun i : Fin m => ((c 0 i : ℤ) : ℂ)) = 0 := by
    refine eq_zero_of_sum_shiftedBinomC_eq_zero hmN m_star (fun r => ((xs r : ℤ) : ℂ))
      (fun a b hab => hxs (Int.cast_injective hab)) _ (fun r => ?_)
    have hr := hrel r
    rw [Fin.sum_univ_three] at hr
    have hz1 : ∑ i : Fin m, (c 1 i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(h12 i).1, Int.cast_zero, zero_mul]
    have hz2 : ∑ i : Fin m, (c 2 i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(h12 i).2, Int.cast_zero, zero_mul]
    rw [hz1, hz2, zero_mul, zero_mul, add_zero, add_zero, Fin.val_zero, pow_zero, mul_one] at hr
    have hr' : ∑ i : Fin m, ((c 0 i * shiftedBinomZ m_star (i : ℕ) (xs r) : ℤ) : ℝ) = 0 := by
      rw [← hr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [shiftedBinomR_intCast, Int.cast_mul]
    have hz : ∑ i : Fin m, c 0 i * shiftedBinomZ m_star (i : ℕ) (xs r) = 0 := by
      exact_mod_cast hr'
    have hzC := congrArg (Int.cast : ℤ → ℂ) hz
    rw [Int.cast_sum, Int.cast_zero] at hzC
    rw [← hzC]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [shiftedBinomC_intCast, Int.cast_mul]
  obtain ⟨j, i, hji⟩ := hc
  have h0i : c 0 i = 0 := by
    have := congrFun h0 i
    simpa using this
  fin_cases j
  · exact hji h0i
  · exact hji (h12 i).1
  · exact hji (h12 i).2

/-! ## Section 8: Closed-form exponential bound for `stepABound` -/

private lemma log_factorial_ge (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn'.le n
  rw [div_le_iff₀ hfac] at h
  have h2 := Real.log_le_log (pow_pos hn' n) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac.ne', Real.log_exp] at h2
  linarith

/-- **Stirling-type lower bound for the superfactorial**:
`∑_{i<m} log (i!) ≥ m (m - 1) / 2 * log m - 3 / 4 * m ^ 2`. -/
theorem sum_log_factorial_ge {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log m - 3 / 4 * (m : ℝ) ^ 2 ≤
      ∑ i ∈ Finset.range m, Real.log (i.factorial : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfac := log_factorial_ge n hn
    have hlog : Real.log ((n : ℝ) + 1) ≤ Real.log n + 1 / n := by
      have h1 : (n : ℝ) + 1 = n * (1 + 1 / n) := by field_simp
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / n by positivity)
      rw [h1, Real.log_mul hn'.ne' (by positivity)]
      linarith
    have h3 : ((n : ℝ) + 1) * n / 2 * Real.log ((n : ℝ) + 1) ≤
        ((n : ℝ) + 1) * n / 2 * Real.log n + ((n : ℝ) + 1) / 2 := by
      have h4 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * n / 2)
      have h5 : ((n : ℝ) + 1) * n / 2 * (1 / n) = ((n : ℝ) + 1) / 2 := by field_simp
      rw [mul_add, h5] at h4
      exact h4
    rw [Finset.sum_range_succ]
    push_cast
    have h6 : ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2 = ((n : ℝ) + 1) * n / 2 := by ring
    rw [h6]
    nlinarith [ih, hfac, h3]

private lemma natCast_factorial_le_exp (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) ≤ Real.exp (n * Real.log n) := by
  have h : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  rwa [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hn)]

private lemma sum_range_natCast (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_add_succ_natCast (m n : ℕ) :
    ∑ r ∈ Finset.range n, ((m + r + 1 : ℕ) : ℝ) =
      (n : ℝ) * m + (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The exponent of the closed-form bound `stepABound_le_exp` for `stepABound`: a main term of
order `m ^ 2` and an explicit lower-order term of order `m`. -/
noncomputable def stepAExponent (m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  (m : ℝ) ^ 2 * (9 / 2 * Real.log (Δ / 4) - 4 * Real.log (R - δ) + Real.log (R + m) -
      3 / 2 * Real.log m + 9 / 4) +
    (m : ℝ) * (3 * Real.log Bf + 2 * Real.log R - Real.log (R - δ) - Real.log (R + m) -
      3 / 2 * Real.log (Δ / 4) + 3 / 2 * Real.log m + 3 * Real.log (3 * m) +
      2 * Real.log (2 * m) + 3 * Real.log 2)

/-- **Closed-form bound for the Step A determinant bound**:
`stepABound m Δ δ R Bf ≤ exp (stepAExponent m Δ δ R Bf)`. -/
theorem stepABound_le_exp {m : ℕ} (hm : 1 ≤ m) {Δ δ R Bf : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ)
    (hδR : δ < R) (hBf : 0 < Bf) :
    stepABound m Δ δ R Bf ≤ Real.exp (stepAExponent m Δ δ R Bf) := by
  have hR : 0 < R := lt_of_le_of_lt hδ hδR
  have hRδ : 0 < R - δ := sub_pos.mpr hδR
  have hRm : 0 < R + (m : ℝ) := by positivity
  have hΔ4 : 0 < Δ / 4 := by positivity
  set S : ℝ := ∑ i ∈ Finset.range m, Real.log (i.factorial : ℝ) with hS_def
  have hS : (m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log m - 3 / 4 * (m : ℝ) ^ 2 ≤ S :=
    sum_log_factorial_ge hm
  have h1 : ((3 * m).factorial : ℝ) ≤ Real.exp (3 * (m : ℝ) * Real.log (3 * (m : ℝ))) := by
    have h := natCast_factorial_le_exp (3 * m) (by omega)
    push_cast at h
    exact h
  have h2 : (2 : ℝ) ^ (3 * m - 1) ≤ Real.exp (3 * (m : ℝ) * Real.log 2) := by
    have h : (2 : ℝ) ^ (3 * m - 1) ≤ 2 ^ (3 * m) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have e : Real.exp (3 * (m : ℝ) * Real.log 2) = 2 ^ (3 * m) := by
      have e1 : 3 * (m : ℝ) * Real.log 2 = ((3 * m : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      rw [e1, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e]
    exact h
  have h3 : (Δ / 4) ^ (3 * m * (3 * m - 1) / 2) =
      Real.exp ((9 * (m : ℝ) ^ 2 - 3 * (m : ℝ)) / 2 * Real.log (Δ / 4)) := by
    have e1 : (9 * (m : ℝ) ^ 2 - 3 * (m : ℝ)) / 2 = ((3 * m * (3 * m - 1) / 2 : ℕ) : ℝ) := by
      rw [← Nat.choose_two_right, Nat.cast_choose_two]
      push_cast
      ring
    rw [e1, Real.exp_nat_mul, Real.exp_log hΔ4]
  have h4 : ∏ i ∈ Finset.range m, (1 / (i.factorial : ℝ)) = Real.exp (-S) := by
    rw [hS_def, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos i)), one_div]
  have h5 : ((2 * m).factorial : ℝ) ≤ Real.exp (2 * (m : ℝ) * Real.log (2 * (m : ℝ))) := by
    have h := natCast_factorial_le_exp (2 * m) (by omega)
    push_cast at h
    exact h
  have h6 : ∏ r ∈ Finset.range (2 * m), R / (R - δ) ^ (m + r + 1) =
      Real.exp (2 * (m : ℝ) * Real.log R - (4 * (m : ℝ) ^ 2 + (m : ℝ)) * Real.log (R - δ)) := by
    have e1 : 2 * (m : ℝ) * Real.log R - (4 * (m : ℝ) ^ 2 + (m : ℝ)) * Real.log (R - δ) =
        ∑ r ∈ Finset.range (2 * m),
          (Real.log R - ((m + r + 1 : ℕ) : ℝ) * Real.log (R - δ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul,
        sum_range_add_succ_natCast, nsmul_eq_mul]
      push_cast
      ring
    rw [e1, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Real.exp_sub, Real.exp_log hR, Real.exp_nat_mul, Real.exp_log hRδ]
  have h7 : ∏ i ∈ Finset.range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ)) ≤
      Real.exp ((m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log (R + (m : ℝ)) - S) := by
    have e1 : (m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log (R + (m : ℝ)) - S =
        ∑ i ∈ Finset.range m,
          ((i : ℝ) * Real.log (R + (m : ℝ)) - Real.log (i.factorial : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_natCast]
    rw [e1, Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i hi => ?_
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hRm,
      Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos i))]
    have hi' : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) i) (Nat.cast_nonneg _)
  have h7nn : 0 ≤ ∏ i ∈ Finset.range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ)) :=
    Finset.prod_nonneg fun i _ => by positivity
  have h8 : Bf ^ m = Real.exp ((m : ℝ) * Real.log Bf) := by
    rw [Real.exp_nat_mul, Real.exp_log hBf]
  have h9 : (Bf ^ 2) ^ m = Real.exp (2 * (m : ℝ) * Real.log Bf) := by
    have e1 : 2 * (m : ℝ) * Real.log Bf = ((2 * m : ℕ) : ℝ) * Real.log Bf := by push_cast; ring
    rw [e1, Real.exp_nat_mul, Real.exp_log hBf, pow_mul]
  calc stepABound m Δ δ R Bf
      ≤ Real.exp (3 * (m : ℝ) * Real.log (3 * (m : ℝ))) *
          Real.exp (3 * (m : ℝ) * Real.log 2) *
          Real.exp ((9 * (m : ℝ) ^ 2 - 3 * (m : ℝ)) / 2 * Real.log (Δ / 4)) *
          Real.exp (-S) *
          Real.exp (2 * (m : ℝ) * Real.log (2 * (m : ℝ))) *
          Real.exp (2 * (m : ℝ) * Real.log R -
            (4 * (m : ℝ) ^ 2 + (m : ℝ)) * Real.log (R - δ)) *
          Real.exp ((m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log (R + (m : ℝ)) - S) ^ 2 *
          Real.exp ((m : ℝ) * Real.log Bf) * Real.exp (2 * (m : ℝ) * Real.log Bf) := by
        rw [stepABound, h3, h4, h6, h8, h9]
        gcongr
    _ = Real.exp (3 * (m : ℝ) * Real.log (3 * (m : ℝ)) + 3 * (m : ℝ) * Real.log 2 +
          (9 * (m : ℝ) ^ 2 - 3 * (m : ℝ)) / 2 * Real.log (Δ / 4) + -S +
          2 * (m : ℝ) * Real.log (2 * (m : ℝ)) +
          (2 * (m : ℝ) * Real.log R - (4 * (m : ℝ) ^ 2 + (m : ℝ)) * Real.log (R - δ)) +
          ((2 : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log (R + (m : ℝ)) - S) +
          (m : ℝ) * Real.log Bf + 2 * (m : ℝ) * Real.log Bf) := by
        rw [← Real.exp_nat_mul]
        simp only [Real.exp_add]
    _ ≤ Real.exp (stepAExponent m Δ δ R Bf) := by
        refine Real.exp_le_exp.mpr ?_
        rw [stepAExponent]
        push_cast
        linarith [hS]

/-- **Step A smallness criterion**: if `stepAExponent m Δ δ R Bf < - log 2`, then
`stepABound m Δ δ R Bf < 1 / 2`. -/
theorem stepABound_lt_half {m : ℕ} (hm : 1 ≤ m) {Δ δ R Bf : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ)
    (hδR : δ < R) (hBf : 0 < Bf) (h : stepAExponent m Δ δ R Bf < -Real.log 2) :
    stepABound m Δ δ R Bf < 1 / 2 := by
  refine lt_of_le_of_lt (stepABound_le_exp hm hΔ hδ hδR hBf) ?_
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [← h2]
  exact Real.exp_lt_exp.mpr h

/-- **Step A perturbation smallness criterion** in logarithmic form: a sufficient condition
for the perturbation hypothesis of `exists_int_quad_relation_of_interval`. -/
theorem stepAPert_lt_half {m : ℕ} (hm : 1 ≤ m) {δ Y_max ε_y : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε_y)
    (h : (3 * (m : ℝ) + 1) * Real.log (3 * (m : ℝ)) +
      3 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ)) +
      3 * (m : ℝ) * Real.log (max 1 Y_max + ε_y) + Real.log (2 * ε_y) < -Real.log 2) :
    ((3 * m).factorial : ℝ) * (3 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (3 * m) *
      (max 1 Y_max + ε_y) ^ (3 * m) * (2 * ε_y) < 1 / 2 := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδm : 0 < δ + (m : ℝ) := by linarith
  have hW : 0 < max 1 Y_max + ε_y := by
    have := le_max_left 1 Y_max
    linarith
  have h1 : ((3 * m).factorial : ℝ) ≤ Real.exp (3 * (m : ℝ) * Real.log (3 * (m : ℝ))) := by
    have h := natCast_factorial_le_exp (3 * m) (by omega)
    push_cast at h
    exact h
  have h2 : 3 * (m : ℝ) ≤ Real.exp (Real.log (3 * (m : ℝ))) :=
    (Real.exp_log (by positivity)).ge
  have h3 : ((δ + (m : ℝ)) ^ m) ^ (3 * m) ≤
      Real.exp (3 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ))) := by
    have e1 : 3 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ)) =
        ((m * (3 * m) : ℕ) : ℝ) * Real.log (δ + (m : ℝ)) := by
      push_cast
      ring
    rw [e1, Real.exp_nat_mul, Real.exp_log hδm, ← pow_mul]
  have h4 : (max 1 Y_max + ε_y) ^ (3 * m) ≤
      Real.exp (3 * (m : ℝ) * Real.log (max 1 Y_max + ε_y)) := by
    have e1 : 3 * (m : ℝ) * Real.log (max 1 Y_max + ε_y) =
        ((3 * m : ℕ) : ℝ) * Real.log (max 1 Y_max + ε_y) := by
      push_cast
      ring
    rw [e1, Real.exp_nat_mul, Real.exp_log hW]
  have h5 : 2 * ε_y ≤ Real.exp (Real.log (2 * ε_y)) := (Real.exp_log (by positivity)).ge
  have h6 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  calc ((3 * m).factorial : ℝ) * (3 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (3 * m) *
        (max 1 Y_max + ε_y) ^ (3 * m) * (2 * ε_y)
      ≤ Real.exp (3 * (m : ℝ) * Real.log (3 * (m : ℝ))) *
          Real.exp (Real.log (3 * (m : ℝ))) *
          Real.exp (3 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ))) *
          Real.exp (3 * (m : ℝ) * Real.log (max 1 Y_max + ε_y)) *
          Real.exp (Real.log (2 * ε_y)) := by
        gcongr
    _ = Real.exp (3 * (m : ℝ) * Real.log (3 * (m : ℝ)) + Real.log (3 * (m : ℝ)) +
          3 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ)) +
          3 * (m : ℝ) * Real.log (max 1 Y_max + ε_y) + Real.log (2 * ε_y)) := by
        simp only [Real.exp_add]
    _ < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 / 2 := h6

end SingmastersConjecture.Outer.SqrtLogBound
