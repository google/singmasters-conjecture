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
# Step A: Divided-Difference Shifted-Binomial Bombieri–Pila

Unified `q`-block shifted-binomial determinant bounds, integer relation extraction, non-degeneracy,
and closed-form smallness criteria (`q = 3` here, `q = 2` in `SharpBinomialBP1`).
-/

@[expose] public section

open Finset Matrix Metric Real

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 1: Shifted binomial functions -/

/-- The complex shifted binomial function `z ↦ binom(z - m_star, i)`. -/
noncomputable def shiftedBinomC (m_star : ℤ) (i : ℕ) (z : ℂ) : ℂ :=
  (∏ j ∈ range i, (z - (m_star : ℂ) - (j : ℂ))) / (i.factorial : ℂ)

/-- The real shifted binomial function `x ↦ binom(x - m_star, i)`. -/
noncomputable def shiftedBinomR (m_star : ℤ) (i : ℕ) (x : ℝ) : ℝ :=
  (∏ j ∈ range i, (x - (m_star : ℝ) - (j : ℝ))) / (i.factorial : ℝ)

/-- The integer shifted binomial coefficient `binom(x - m_star, i)`. -/
def shiftedBinomZ (m_star : ℤ) (i : ℕ) (x : ℤ) : ℤ := Ring.choose (x - m_star) i

/-- The shifted binomial polynomial `binom(X - m_star, i)`. -/
noncomputable def shiftedBinomPoly (m_star : ℤ) (i : ℕ) : Polynomial ℂ :=
  Polynomial.C ((i.factorial : ℂ)⁻¹) *
    ∏ j ∈ range i, (Polynomial.X - Polynomial.C ((m_star : ℂ) + (j : ℂ)))

/-- On real inputs the complex shifted binomial is the real shifted binomial. -/
theorem shiftedBinomC_ofReal (m_star : ℤ) (i : ℕ) (x : ℝ) :
    shiftedBinomC m_star i (x : ℂ) = (shiftedBinomR m_star i x : ℂ) := by
  simp [shiftedBinomC, shiftedBinomR]

private lemma shiftedBinomR_intCast (m_star x : ℤ) (i : ℕ) :
    shiftedBinomR m_star i (x : ℝ) = (shiftedBinomZ m_star i x : ℝ) := by
  have h : ∏ j ∈ range i, (x - m_star - (j : ℤ)) = (i.factorial : ℤ) * Ring.choose (x - m_star) i :=
    by rw [← descPochhammer_eval_eq_prod_range, Polynomial.eval_eq_smeval,
      Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  have h' := congrArg (Int.cast : ℤ → ℝ) h; push_cast at h'
  rw [shiftedBinomR, h', shiftedBinomZ, mul_div_cancel_left₀ _ (by positivity)]
private lemma shiftedBinomC_intCast (m_star x : ℤ) (i : ℕ) :
    shiftedBinomC m_star i (x : ℂ) = (shiftedBinomZ m_star i x : ℂ) := by
  simpa [shiftedBinomR_intCast] using shiftedBinomC_ofReal m_star i (x : ℝ)
private lemma norm_shiftedBinomC_le (m_star : ℤ) (i : ℕ) (z : ℂ) :
    ‖shiftedBinomC m_star i z‖ ≤ (‖z - (m_star : ℂ)‖ + (i : ℝ)) ^ i / (i.factorial : ℝ) := by
  rw [shiftedBinomC, norm_div, Complex.norm_natCast, norm_prod]; gcongr
  refine (prod_le_prod (g := fun _ => ‖z - (m_star : ℂ)‖ + (i : ℝ))
    (fun _ _ => norm_nonneg _) fun j hj => ?_).trans_eq (by simp)
  have : ‖(j : ℂ)‖ ≤ i := by rw [Complex.norm_natCast]; exact Nat.cast_le.mpr (mem_range.mp hj).le
  exact (norm_sub_le (z - (m_star : ℂ)) (j : ℂ)).trans (by linarith)

/-- Absolute value bound for the real shifted binomial. -/
theorem abs_shiftedBinomR_le (m_star : ℤ) (i : ℕ) (x : ℝ) :
    |shiftedBinomR m_star i x| ≤ (|x - (m_star : ℝ)| + (i : ℝ)) ^ i / (i.factorial : ℝ) := by
  simpa [shiftedBinomC_ofReal, ← Complex.ofReal_intCast, ← Complex.ofReal_sub] using
    norm_shiftedBinomC_le m_star i (x : ℂ)

private lemma shiftedBinomC_eq_eval (m_star : ℤ) (i : ℕ) (z : ℂ) :
    shiftedBinomC m_star i z = (shiftedBinomPoly m_star i).eval z := by
  simp only [shiftedBinomC, shiftedBinomPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul]
  exact congrArg _ (prod_congr rfl fun _ _ => by ring)
private lemma natDegree_shiftedBinomPoly_le (m_star : ℤ) (i : ℕ) :
    (shiftedBinomPoly m_star i).natDegree ≤ i :=
  (Polynomial.natDegree_C_mul_le _ _).trans <| by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_range]
private lemma coeff_shiftedBinomPoly (m_star : ℤ) (i : ℕ) :
    (shiftedBinomPoly m_star i).coeff i = ((i.factorial : ℂ))⁻¹ := by
  have hm := (Polynomial.monic_prod_X_sub_C
    (fun j : ℕ => (m_star : ℂ) + (j : ℂ)) (range i)).coeff_natDegree
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_range] at hm
  rw [shiftedBinomPoly, Polynomial.coeff_C_mul, hm, mul_one]

/-! ## Section 2: Divided differences, Cauchy's formula and Newton's factorization -/

/-- The Lagrange-form divided difference of `g` at the nodes `x a`, `a ∈ S`. -/
noncomputable def nodeDivDiff {K ι : Type*} [Field K] [DecidableEq ι] (S : Finset ι) (x : ι → K)
    (g : K → K) : K := ∑ a ∈ S, g (x a) / ∏ b ∈ S.erase a, (x a - x b)

private lemma norm_nodeDivDiff_le {ι : Type*} [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty)
    {x : ι → ℂ} {c : ℂ} {R δ G : ℝ} {g : ℂ → ℂ} (hx : Set.InjOn x S)
    (hδ : ∀ a ∈ S, ‖x a - c‖ ≤ δ) (hδR : δ < R) (hg : DiffContOnCl ℂ g (ball c R))
    (hG : ∀ z ∈ sphere c R, ‖g z‖ ≤ G) : ‖nodeDivDiff S x g‖ ≤ R / (R - δ) ^ S.card * G := by
  obtain ⟨a₀, ha₀⟩ := hS
  have hR : 0 < R := lt_of_le_of_lt ((norm_nonneg _).trans (hδ a₀ ha₀)) hδR
  have hRδ : 0 < R - δ := sub_pos.mpr hδR
  have hmem : ∀ a ∈ S, x a ∈ ball c R := fun a ha =>
    mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_le_of_lt (hδ a ha) hδR)
  have hne : ∀ z ∈ sphere c R, ∀ a ∈ S, z ≠ x a := fun z hz a ha h =>
    (mem_ball.mp (h ▸ hmem a ha)).ne (mem_sphere.mp hz)
  have hcongr : ∮ z in C(c, R), g z / ∏ b ∈ S, (z - x b) =
      ∮ z in C(c, R), ∑ a ∈ S, (∏ b ∈ S.erase a, (x a - x b))⁻¹ • ((z - x a)⁻¹ • g z) := by
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    have h := Lagrange.eval_interpolate_not_at_node (s := S) (v := x) 1 (hne z hz)
    rw [Lagrange.interpolate_one hx ⟨a₀, ha₀⟩, Polynomial.eval_one, Lagrange.eval_nodal] at h
    simp only [smul_eq_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h.symm, mul_sum]
    exact sum_congr rfl fun _ _ => by simp [Lagrange.nodalWeight, prod_inv_distrib]; ring
  have hint : ∀ a ∈ S, CircleIntegrable
      (fun z => (∏ b ∈ S.erase a, (x a - x b))⁻¹ • ((z - x a)⁻¹ • g z)) c R := fun a ha => by
    refine ContinuousOn.circleIntegrable hR.le ?_
    have hinv : ContinuousOn (fun z : ℂ => (z - x a)⁻¹) (sphere c R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.mpr (hne z hz a ha)
    exact (hinv.smul (hg.continuousOn_ball.mono sphere_subset_closedBall)).const_smul
      ((∏ b ∈ S.erase a, (x a - x b))⁻¹)
  rw [show nodeDivDiff S x g =
      (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(c, R), g z / ∏ b ∈ S, (z - x b) by
    rw [hcongr, circleIntegral.integral_fun_sum hint, smul_sum, nodeDivDiff]
    exact sum_congr rfl fun a ha => by
      rw [circleIntegral.integral_smul, smul_comm,
        hg.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hmem a ha), smul_eq_mul, div_eq_inv_mul]]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (C := G / (R - δ) ^ S.card) hR.le fun z hz => ?_).trans_eq (by ring)
  rw [norm_div, norm_prod]
  refine div_le_div₀ ((norm_nonneg _).trans (hG z hz)) (hG z hz) (pow_pos hRδ _) ?_
  rw [← prod_const]
  refine prod_le_prod (fun _ _ => hRδ.le) fun b hb => ?_
  have h2 := norm_add_le (z - x b) (x b - c)
  rw [sub_add_sub_cancel, mem_sphere_iff_norm.mp hz] at h2; linarith [hδ b hb]
private lemma det_eval_eq_vandermonde_mul_det_divDiff {K : Type*} [Field K] {D : ℕ}
    (x : Fin D → K) (hx : Function.Injective x) (φ : Fin D → K → K) :
    (of fun r s : Fin D => φ s (x r)).det =
      (∏ i : Fin D, ∏ j ∈ univ.filter (i < ·), (x j - x i)) *
        (of fun r s : Fin D => nodeDivDiff (Iic r) x (φ s)).det := by
  classical
  let L : Matrix (Fin D) (Fin D) K := of fun r a =>
    if a ≤ r then (∏ b ∈ (Iic r).erase a, (x a - x b))⁻¹ else 0
  have hmul : (of fun r s : Fin D => nodeDivDiff (Iic r) x (φ s)) =
      L * of fun r s : Fin D => φ s (x r) := by
    ext r s; simp only [mul_apply, of_apply, nodeDivDiff, L]
    rw [← sum_subset (subset_univ (Iic r)) fun _ _ ha => by
      rw [if_neg (by simpa using ha), zero_mul]]
    exact sum_congr rfl fun a ha => by rw [if_pos (mem_Iic.mp ha), div_eq_inv_mul]
  have hLdet : L.det = ∏ r, (∏ b ∈ (Iic r).erase r, (x r - x b))⁻¹ :=
    (det_of_isLowerTriangular L fun i j (hij : i < j) => by simp [L, not_le.mpr hij]).trans <|
      prod_congr rfl fun _ _ => by simp [L]
  have hV : (∏ i : Fin D, ∏ j ∈ univ.filter (i < ·), (x j - x i)) =
      ∏ r : Fin D, ∏ b ∈ (Iic r).erase r, (x r - x b) :=
    (prod_comm' fun _ _ => by simp [lt_iff_le_and_ne, and_comm, ne_comm]).symm
  have hne : (∏ r : Fin D, ∏ b ∈ (Iic r).erase r, (x r - x b)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ hb =>
      sub_ne_zero.mpr fun h => (mem_erase.mp hb).1 (hx h).symm
  rw [hmul, det_mul, hLdet, prod_inv_distrib, hV, mul_inv_cancel_left₀ hne]

/-! ## Section 3: Chebyshev Vandermonde bound -/

private lemma prod_two_pow_pred_mul (n : ℕ) :
    (∏ i : Fin (n + 1), (2 : ℝ) ^ ((i : ℕ) - 1)) * 2 ^ n = 2 ^ ((n + 1) * n / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, show (n + 1 + 1) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1) by
      rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)], pow_add _ ((n + 1) * n / 2), ← ih]
    simp

/-- **Chebyshev Vandermonde bound.** -/
theorem abs_vandermonde_le_chebyshev {D : ℕ} (hD : 1 ≤ D) {a Δ : ℝ} (hΔ : 0 < Δ)
    (xs : Fin D → ℝ) (hxs : ∀ r, xs r ∈ Set.Icc a (a + Δ)) :
    |∏ i : Fin D, ∏ j ∈ univ.filter (i < ·), (xs j - xs i)| ≤
      (D.factorial : ℝ) * (2 : ℝ) ^ (D - 1) * (Δ / 4) ^ (D * (D - 1) / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set N := (n + 1) * n / 2; set t : Fin (n + 1) → ℝ := fun r => 2 * (xs r - (a + Δ / 2)) / Δ
  have ht_abs : ∀ r, |t r| ≤ 1 := fun r => abs_le.mpr
    ⟨(le_div_iff₀ hΔ).mpr (by linarith [(hxs r).1]), (div_le_iff₀ hΔ).mpr (by linarith [(hxs r).2])⟩
  have hprod : ∏ i : Fin (n + 1), ∏ j ∈ univ.filter (i < ·), (xs j - xs i) =
      (Δ / 2) ^ N * (vandermonde t).det := by
    have hcard : ∏ i : Fin (n + 1), ∏ _j ∈ Ioi i, (Δ / 2) = (Δ / 2) ^ N := by
      simp only [prod_const, Fin.card_Ioi]
      rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => n + 1 - 1 - i) (n + 1),
        sum_range_reflect (fun i => i) (n + 1), sum_range_id, Nat.add_sub_cancel]
    rw [det_vandermonde, ← hcard, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      rw [← prod_mul_distrib]
      exact prod_congr (by ext; simp) fun j _ => by simp only [t]; field_simp; ring
  set c : ℝ := ∏ i : Fin (n + 1), (2 : ℝ) ^ ((i : ℕ) - 1)
  have hdeg : ∀ i : Fin (n + 1), (Polynomial.Chebyshev.T ℝ ((i : ℕ) : ℤ)).natDegree = i :=
    fun i => by rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hle : |(vandermonde t).det| * c ≤ (n + 1).factorial := by
    have h := det_le (A := of fun i j : Fin (n + 1) =>
      (Polynomial.Chebyshev.T ℝ ((j : ℕ) : ℤ)).eval (t i)) (abv := AbsoluteValue.abs) (x := 1)
      (fun i _ => Polynomial.Chebyshev.abs_eval_T_real_le_one _ (ht_abs i))
    rw [eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials t _ (fun i => (hdeg i).le),
      det_mul, det_of_isUpperTriangular
        (matrixOfPolynomials_blockTriangular _ fun i => (hdeg i).le)] at h
    have hdiag : (∏ i : Fin (n + 1),
        (Polynomial.Chebyshev.T ℝ ((i : ℕ) : ℤ)).coeff i) = c := prod_congr rfl fun i _ => by
      have hc := Polynomial.Chebyshev.leadingCoeff_T ℝ ((i : ℕ) : ℤ)
      rw [← Polynomial.coeff_natDegree, hdeg i, Int.natAbs_natCast] at hc; exact hc
    have hc : 0 < c := prod_pos fun _ _ => by positivity
    simpa [hdiag, abs_mul, abs_of_pos hc] using h
  rw [hprod, abs_mul, abs_of_nonneg (by positivity),
    show (Δ / 2) ^ N * |(vandermonde t).det| = 2 ^ n * (Δ / 4) ^ N * (|(vandermonde t).det| * c) by
      rw [show Δ / 2 = Δ / 4 * 2 by ring, mul_pow, ← prod_two_pow_pred_mul n]; ring]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

/-! ## Section 4: Determinant bounds and integer cofactor kernel vectors -/

private lemma norm_sign_intCast {𝕜 n : Type*} [NormedField 𝕜] [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
private lemma norm_det_le_factorial_mul_prod {𝕜 n : Type*} [NormedField 𝕜] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) (rowb colb : n → ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ rowb i * colb j) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * (∏ i, rowb i) * ∏ j, colb j := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans <|
    (sum_le_sum (g := fun _ => (∏ i, rowb i) * ∏ j, colb j) fun σ _ => ?_).trans_eq
      (by simp [Fintype.card_perm, mul_assoc])
  rw [norm_mul, norm_sign_intCast σ, one_mul, norm_prod]
  exact (prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hA (σ i) i).trans_eq
    (by rw [prod_mul_distrib, Equiv.prod_comp σ rowb])
private lemma norm_prod_sub_prod_le {𝕜 ι : Type*} [NormedField 𝕜] (S : Finset ι)
    (a b : ι → 𝕜) (c : ι → ℝ) (η : ℝ) (ha : ∀ i ∈ S, ‖a i‖ ≤ c i) (hb : ∀ i ∈ S, ‖b i‖ ≤ c i)
    (hab : ∀ i ∈ S, ‖a i - b i‖ ≤ c i * η) :
    ‖∏ i ∈ S, a i - ∏ i ∈ S, b i‖ ≤ (S.card : ℝ) * (∏ i ∈ S, c i) * η := by
  induction S using cons_induction with
  | empty => simp
  | cons i₀ S _ ih =>
    rw [prod_cons, prod_cons, prod_cons, card_cons]
    have ha₀ := ha i₀ (mem_cons_self _ _); have hab₀ := hab i₀ (mem_cons_self _ _)
    have hPb : ‖∏ i ∈ S, b i‖ ≤ ∏ i ∈ S, c i := (norm_prod _ _).trans_le
      (prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => hb i (mem_cons_of_mem hi))
    rw [show a i₀ * ∏ i ∈ S, a i - b i₀ * ∏ i ∈ S, b i =
      a i₀ * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a i₀ - b i₀) * ∏ i ∈ S, b i by ring]
    have htri : ‖a i₀ * (∏ i ∈ S, a i - ∏ i ∈ S, b i) + (a i₀ - b i₀) * ∏ i ∈ S, b i‖ ≤
        ‖a i₀‖ * ‖∏ i ∈ S, a i - ∏ i ∈ S, b i‖ + ‖a i₀ - b i₀‖ * ‖∏ i ∈ S, b i‖ := by
      simpa [norm_mul] using
        norm_add_le (a i₀ * (∏ i ∈ S, a i - ∏ i ∈ S, b i)) ((a i₀ - b i₀) * ∏ i ∈ S, b i)
    exact htri.trans <| (add_le_add
      (mul_le_mul ha₀ (ih (fun i hi => ha i (mem_cons_of_mem hi))
        (fun i hi => hb i (mem_cons_of_mem hi)) (fun i hi => hab i (mem_cons_of_mem hi)))
        (norm_nonneg _) ((norm_nonneg _).trans ha₀))
      (mul_le_mul hab₀ hPb (norm_nonneg _) ((norm_nonneg _).trans hab₀))).trans_eq
      (by push_cast; ring)
private lemma norm_det_sub_det_le {𝕜 n : Type*} [NormedField 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix n n 𝕜) (colb : n → ℝ) (η : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ colb j)
    (hB : ∀ i j, ‖B i j‖ ≤ colb j) (hAB : ∀ i j, ‖A i j - B i j‖ ≤ colb j * η) :
    ‖A.det - B.det‖ ≤
      ((Fintype.card n).factorial : ℝ) * (Fintype.card n : ℝ) * (∏ j, colb j) * η := by
  rw [det_apply', det_apply', ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans <|
    (sum_le_sum (g := fun _ => (Fintype.card n : ℝ) * (∏ j, colb j) * η) fun σ _ => ?_).trans_eq
      (by simp only [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]; ring)
  rw [← mul_sub, norm_mul, norm_sign_intCast σ, one_mul]
  simpa [card_univ] using norm_prod_sub_prod_le univ (fun i => A (σ i) i) (fun i => B (σ i) i)
    colb η (fun i _ => hA (σ i) i) (fun i _ => hB (σ i) i) (fun i _ => hAB (σ i) i)
private lemma exists_int_kernel_vector {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin k) ℤ)
    (colb : Fin k → ℝ) (hcol : ∀ s, 1 ≤ colb s) (hA : ∀ r s, |(A r s : ℝ)| ≤ colb s)
    (hdet : ∀ ι : Fin k → Fin n, (A.submatrix ι id).det = 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧ (∀ r, ∑ s, c s * A r s = 0) ∧
      ∀ s, |(c s : ℝ)| ≤ (k.factorial : ℝ) * ∏ s', colb s' := by
  induction k with
  | zero => exact absurd (hdet Fin.elim0) (by simp)
  | succ k ih =>
    have hbd : ∀ j : Fin (k + 1), (k.factorial : ℝ) * ∏ s, colb (j.succAbove s) ≤
        ((k + 1).factorial : ℝ) * ∏ s', colb s' := fun j => by
      rw [Fin.prod_univ_succAbove colb j]
      have hP : 0 ≤ ∏ s, colb (j.succAbove s) := prod_nonneg fun _ _ => zero_le_one.trans (hcol _)
      exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k)))
        (le_mul_of_one_le_left hP (hcol j)) hP (Nat.cast_nonneg _)
    by_cases h : ∀ ι : Fin k → Fin n, (A.submatrix ι Fin.castSucc).det = 0
    · obtain ⟨c', hc'0, hc'ker, hc'bd⟩ := ih (A.submatrix id Fin.castSucc)
        (fun s => colb s.castSucc) (fun _ => hcol _) (fun r _ => hA r _) h
      refine ⟨Fin.snoc c' 0,
        fun hz => hc'0 (funext fun s => by simpa using congrFun hz s.castSucc),
        fun r => by rw [Fin.sum_univ_castSucc]; simpa using hc'ker r, fun s => ?_⟩
      induction s using Fin.lastCases with
      | last =>
        simpa using mul_nonneg (Nat.cast_nonneg _)
          (prod_nonneg fun s _ => zero_le_one.trans (hcol s))
      | cast s =>
        rw [Fin.snoc_castSucc]
        exact (hc'bd s).trans (by simpa [Fin.succAbove_last] using hbd (Fin.last k))
    · obtain ⟨ι, hι⟩ := not_forall.mp h
      refine ⟨fun j => (-1) ^ (j : ℕ) * (A.submatrix ι j.succAbove).det,
        fun hz => hι (by simpa [Fin.succAbove_last] using congrFun hz (Fin.last k)),
        fun r => ?_, fun j => ?_⟩
      · rw [← hdet (Fin.cons r ι), det_succ_row_zero]
        refine sum_congr rfl fun j _ => ?_
        have hsub : (A.submatrix (Fin.cons r ι) id).submatrix Fin.succ j.succAbove =
            A.submatrix ι j.succAbove := by ext a b; simp
        rw [hsub, submatrix_apply, Fin.cons_zero, id]; ring
      · have h2 := norm_det_le_factorial_mul_prod
          ((A.submatrix ι j.succAbove).map fun x => (x : ℝ)) (fun _ => 1)
          (fun s => colb (j.succAbove s)) (fun i s => by simpa using hA (ι i) (j.succAbove s))
        rw [Fintype.card_fin, prod_const_one, mul_one, ← Int.cast_det, norm_eq_abs] at h2
        simpa [abs_mul] using h2.trans (hbd j)

/-! ## Section 5: Unified `q`-block Step A determinant bound -/

private lemma norm_det_divDiff_le {D m n : ℕ} (hD : D = m + n) (x : Fin D → ℂ)
    (hx : Function.Injective x) (Φ : ℕ → ℂ → ℂ) (p : ℕ → Polynomial ℂ)
    (hp : ∀ s < m, (p s).natDegree ≤ s) (hΦ : ∀ s < m, ∀ z, Φ s z = (p s).eval z)
    (rowb colb : ℕ → ℝ) (hbd : ∀ r s : Fin D, m ≤ (r : ℕ) → m ≤ (s : ℕ) →
      ‖nodeDivDiff (Iic r) x (Φ s)‖ ≤ rowb ((r : ℕ) - m) * colb ((s : ℕ) - m)) :
    ‖(of fun r s : Fin D => nodeDivDiff (Iic r) x (Φ s)).det‖ ≤
      (∏ i ∈ range m, ‖(p i).coeff i‖) * (n.factorial : ℝ) *
        (∏ r ∈ range n, rowb r) * ∏ s ∈ range n, colb s := by
  subst hD
  set M : Matrix (Fin (m + n)) (Fin (m + n)) ℂ := of fun r s => nodeDivDiff (Iic r) x (Φ s)
  have hpoly : ∀ r s : Fin (m + n), (s : ℕ) < m → (s : ℕ) ≤ (r : ℕ) → M r s = (p s).coeff r := by
    intro r s hs hsr
    have hdeg : (p s).degree < ((Iic r).card : WithBot ℕ) := by
      rw [Fin.card_Iic]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast Nat.lt_succ_of_le ((hp s hs).trans hsr))
    simpa [M, nodeDivDiff, funext (hΦ s hs), Fin.card_Iic] using
      (Lagrange.coeff_eq_sum hx.injOn hdeg).symm
  have hzero : ∀ r s : Fin (m + n), (s : ℕ) < m → (s : ℕ) < (r : ℕ) → M r s = 0 := fun r s hs h =>
    (hpoly r s hs h.le).trans (Polynomial.coeff_eq_zero_of_natDegree_lt ((hp s hs).trans_lt h))
  have hblock : M.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks
      (of fun i j : Fin m => M (Fin.castAdd n i) (Fin.castAdd n j))
      (of fun (i : Fin m) (j : Fin n) => M (Fin.castAdd n i) (Fin.natAdd m j)) 0
      (of fun i j : Fin n => M (Fin.natAdd m i) (Fin.natAdd m j)) := by
    ext (i | i) (j | j) <;> first
      | (simp; done)
      | (simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          fromBlocks_apply₂₁, Matrix.zero_apply]; exact hzero _ _ (by simp) (by simp; omega))
  have hA : (of fun i j : Fin m => M (Fin.castAdd n i) (Fin.castAdd n j)).det =
      ∏ i : Fin m, (p i).coeff i := by
    rw [det_of_isUpperTriangular]
    · exact prod_congr rfl fun i _ => by rw [of_apply, hpoly _ _ (by simp) le_rfl]; simp
    · exact fun i j hij => hzero _ _ (by simp) (by simpa using hij)
  have hB := norm_det_le_factorial_mul_prod
    (of fun i j : Fin n => M (Fin.natAdd m i) (Fin.natAdd m j)) (fun i => rowb i) (fun j => colb j)
    fun i j => by simpa [M] using hbd (Fin.natAdd m i) (Fin.natAdd m j) (by simp) (by simp)
  rw [Fintype.card_fin, Fin.prod_univ_eq_prod_range rowb n,
    Fin.prod_univ_eq_prod_range colb n] at hB
  rw [← det_submatrix_equiv_self finSumFinEquiv M, hblock, det_fromBlocks_zero₂₁, norm_mul, hA,
    norm_prod, Fin.prod_univ_eq_prod_range (fun i => ‖(p i).coeff i‖) m]
  exact (mul_le_mul_of_nonneg_left hB (prod_nonneg fun _ _ => norm_nonneg _)).trans_eq (by ring)
private lemma finProdFinEquiv_mod {q m : ℕ} (j : Fin q) (i : Fin m) :
    ((finProdFinEquiv (j, i) : Fin (q * m)) : ℕ) % m = i := by
  change ((i : ℕ) + m * (j : ℕ)) % m = i
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
private lemma finProdFinEquiv_div {q m : ℕ} (hm : 0 < m) (j : Fin q) (i : Fin m) :
    ((finProdFinEquiv (j, i) : Fin (q * m)) : ℕ) / m = j := by
  change ((i : ℕ) + m * (j : ℕ)) / m = j
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt i.isLt, zero_add]
private lemma prod_range_mul_col {k m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (B : ℝ) :
    ∏ s ∈ range (k * m), (c (s % m) * B ^ (1 + s / m)) =
      (∏ i ∈ range m, c i) ^ k * B ^ ((k + 1) * k / 2 * m) := by
  rw [← Fin.prod_univ_eq_prod_range, ← Equiv.prod_comp (finProdFinEquiv (m := k) (n := m)),
    Fintype.prod_prod_type]
  simp only [finProdFinEquiv_mod, finProdFinEquiv_div hm, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← pow_mul, prod_pow_eq_pow_sum, Fin.prod_univ_eq_prod_range, ← sum_mul,
    sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) k, sum_range_id,
    show (k + 1) * k = k * (k - 1) + 2 * k by cases k with | zero => simp | succ k => simp; ring,
    Nat.add_mul_div_left _ _ (by norm_num), add_comm]
private lemma prod_fin_mul_col {q m : ℕ} (hm : 0 < m) (B Y : ℝ) :
    ∏ s : Fin (q * m), (B * Y ^ ((s : ℕ) / m)) = B ^ (q * m) * Y ^ (q * (q - 1) / 2 * m) := by
  rw [← Equiv.prod_comp (finProdFinEquiv (m := q) (n := m)), Fintype.prod_prod_type]
  simp only [finProdFinEquiv_div hm, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, prod_pow_eq_pow_sum, ← sum_mul, mul_comm m]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) q, sum_range_id]

/-- Unified `q`-block Step A determinant upper bound. -/
noncomputable def stepABoundQ (q m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  ((q * m).factorial : ℝ) * 2 ^ (q * m - 1) * (Δ / 4) ^ (q * m * (q * m - 1) / 2) *
    (∏ i ∈ range m, (1 / (i.factorial : ℝ))) * (((q - 1) * m).factorial : ℝ) *
    (∏ r ∈ range ((q - 1) * m), R / (R - δ) ^ (m + r + 1)) *
    (∏ i ∈ range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ))) ^ (q - 1) *
    Bf ^ (q * (q - 1) / 2 * m)

/-- The explicit Step A upper bound for the shifted-binomial Bombieri–Pila determinant (`q = 3`). -/
noncomputable def stepABound (m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  ((3 * m).factorial : ℝ) * 2 ^ (3 * m - 1) * (Δ / 4) ^ (3 * m * (3 * m - 1) / 2) *
    (∏ i ∈ range m, (1 / (i.factorial : ℝ))) * ((2 * m).factorial : ℝ) *
    (∏ r ∈ range (2 * m), R / (R - δ) ^ (m + r + 1)) *
    (∏ i ∈ range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ))) ^ 2 * Bf ^ m * (Bf ^ 2) ^ m

private lemma stepABound_eq (m : ℕ) (Δ δ R Bf : ℝ) :
    stepABound m Δ δ R Bf = stepABoundQ 3 m Δ δ R Bf := by
  simp only [stepABound, stepABoundQ, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, ← pow_mul]
  rw [mul_assoc _ (Bf ^ m), ← pow_add, show m + 2 * m = 3 * m by ring]

/-- Unified `q`-block Step A determinant bound on `q * m` distinct real nodes. -/
theorem norm_det_shiftedBinomQ_le {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (m_star : ℤ)
    {a Δ δ R Bf : ℝ} (hΔ : 0 < Δ) (hδR : δ < R) {U : Set ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf) (x : Fin (q * m) → ℝ)
    (hx : Function.Injective x) (hxa : ∀ r, x r ∈ Set.Icc a (a + Δ))
    (hxδ : ∀ r, |x r - (m_star : ℝ)| ≤ δ) :
    ‖(of fun r s : Fin (q * m) =>
        shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)).det‖ ≤
      stepABoundQ q m Δ δ R Bf := by
  have hD : q * m = m + (q - 1) * m := by
    cases q with | zero => omega | succ k => simp [Nat.succ_mul, add_comm]
  have hqm : 1 ≤ q * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hR : 0 < R := lt_of_le_of_lt ((abs_nonneg _).trans (hxδ ⟨0, hqm⟩)) hδR
  have hBf0 : 0 ≤ Bf := (norm_nonneg _).trans (hBf ((m_star : ℂ) + R) (by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, norm_eq_abs, abs_of_pos hR]))
  let xc : Fin (q * m) → ℂ := fun r => (x r : ℂ)
  have hxc_inj : Function.Injective xc := fun _ _ h => hx (Complex.ofReal_injective h)
  let Φ : ℕ → ℂ → ℂ := fun s z => shiftedBinomC m_star (s % m) z * f z ^ (s / m)
  have hV := abs_vandermonde_le_chebyshev hqm hΔ x hxa
  rw [← norm_eq_abs, ← Complex.norm_real,
    show ((∏ i : Fin (q * m), ∏ j ∈ univ.filter (i < ·), (x j - x i) : ℝ) : ℂ) =
      ∏ i : Fin (q * m), ∏ j ∈ univ.filter (i < ·), (xc j - xc i) by push_cast; rfl] at hV
  have hΦdiff : ∀ s, DiffContOnCl ℂ (Φ s) (ball (m_star : ℂ) R) := fun s =>
    (((by simpa [funext (shiftedBinomC_eq_eval m_star (s % m))] using
      (shiftedBinomPoly m_star (s % m)).differentiable : Differentiable ℂ _).differentiableOn).mul
      (hf.pow _)).diffContOnCl_ball hU
  have hDD := norm_det_divDiff_le hD xc hxc_inj Φ (fun s => shiftedBinomPoly m_star s)
    (fun s _ => natDegree_shiftedBinomPoly_le m_star s)
    (fun s hs z => by
      change shiftedBinomC m_star (s % m) z * f z ^ (s / m) = _
      rw [Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs, pow_zero, mul_one, shiftedBinomC_eq_eval])
    (fun r => R / (R - δ) ^ (m + r + 1))
    (fun s => (R + ((s % m : ℕ) : ℝ)) ^ (s % m) / ((s % m).factorial : ℝ) * Bf ^ (1 + s / m))
    fun r s hr hs => by
      have h := norm_nodeDivDiff_le (S := Iic r) ⟨r, mem_Iic.mpr le_rfl⟩ hxc_inj.injOn
        (fun a _ => by simpa [xc, ← Complex.ofReal_intCast, ← Complex.ofReal_sub] using hxδ a)
        hδR (hΦdiff s) fun z hz => by
          rw [show ‖Φ s z‖ = ‖shiftedBinomC m_star ((s : ℕ) % m) z‖ * ‖f z‖ ^ ((s : ℕ) / m) by
            rw [← norm_pow, ← norm_mul]]
          exact mul_le_mul (mem_sphere_iff_norm.mp hz ▸ norm_shiftedBinomC_le m_star _ z)
            (pow_le_pow_left₀ (norm_nonneg _) (hBf z hz) _) (by positivity) (by positivity)
      obtain ⟨t, ht⟩ : ∃ t, (s : ℕ) = m + t := ⟨(s : ℕ) - m, by omega⟩
      rw [Fin.card_Iic, show (r : ℕ) + 1 = m + ((r : ℕ) - m) + 1 by omega] at h
      rwa [show ((s : ℕ) - m) % m = (s : ℕ) % m by
          rw [ht, Nat.add_sub_cancel_left, Nat.add_mod_left],
        show 1 + ((s : ℕ) - m) / m = (s : ℕ) / m by
          rw [ht, Nat.add_sub_cancel_left, Nat.add_div_left _ hm, add_comm]]
  have hcol := prod_range_mul_col (k := q - 1) hm
    (fun i => (R + (i : ℝ)) ^ i / (i.factorial : ℝ)) Bf
  rw [Nat.sub_add_cancel hq] at hcol
  rw [show (∏ i ∈ range m, ‖(shiftedBinomPoly m_star i).coeff i‖) =
    ∏ i ∈ range m, (1 / (i.factorial : ℝ)) from prod_congr rfl fun i _ => by
      rw [coeff_shiftedBinomPoly, norm_inv, Complex.norm_natCast, one_div], hcol] at hDD
  change ‖(of fun r s : Fin (q * m) => Φ s (xc r)).det‖ ≤ _
  rw [det_eval_eq_vandermonde_mul_det_divDiff xc hxc_inj (fun s : Fin (q * m) => Φ s), norm_mul,
    stepABoundQ]
  exact (mul_le_mul hV hDD (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Step A determinant bound** for the quadratic (`q = 3`) shifted-binomial matrix. -/
theorem norm_det_shiftedBinom_le {m : ℕ} (hm : 1 ≤ m) (m_star : ℤ) {a Δ δ R Bf : ℝ}
    (hΔ : 0 < Δ) (hδR : δ < R) {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : closedBall (m_star : ℂ) R ⊆ U) (hBf : ∀ z ∈ sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf)
    (x : Fin (3 * m) → ℝ) (hx : Function.Injective x) (hxa : ∀ r, x r ∈ Set.Icc a (a + Δ))
    (hxδ : ∀ r, |x r - (m_star : ℝ)| ≤ δ) :
    ‖(of fun r s : Fin (3 * m) =>
        shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)).det‖ ≤
      stepABound m Δ δ R Bf :=
  stepABound_eq m Δ δ R Bf ▸
    norm_det_shiftedBinomQ_le (by omega) hm m_star hΔ hδR hf hU hBf x hx hxa hxδ

/-! ## Section 6: Unified integer relation extraction -/

private lemma norm_pow_sub_pow_le {y w : ℂ} {W ε : ℝ} (hW : 1 ≤ W) (hy : ‖y‖ ≤ W)
    (hw : ‖w‖ ≤ W) (hyw : ‖y - w‖ ≤ ε) (j : ℕ) : ‖y ^ j - w ^ j‖ ≤ (j : ℝ) * W ^ j * ε := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hε : 0 ≤ ε := (norm_nonneg _).trans hyw
    have hWj : W ^ j ≤ W ^ (j + 1) := pow_le_pow_right₀ hW (Nat.le_succ j)
    rw [show y ^ (j + 1) - w ^ (j + 1) = y * (y ^ j - w ^ j) + (y - w) * w ^ j by ring]
    have htri : ‖y * (y ^ j - w ^ j) + (y - w) * w ^ j‖ ≤
        ‖y‖ * ‖y ^ j - w ^ j‖ + ‖y - w‖ * ‖w‖ ^ j := by
      simpa [norm_mul, norm_pow] using norm_add_le (y * (y ^ j - w ^ j)) ((y - w) * w ^ j)
    refine htri.trans <| (add_le_add (mul_le_mul hy ih (norm_nonneg _) (by linarith))
      (mul_le_mul hyw (pow_le_pow_left₀ (norm_nonneg _) hw j) (by positivity) hε)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hWj hε
    have h2 : W * ((j : ℝ) * W ^ j * ε) + ε * W ^ (j + 1) =
        ((j + 1 : ℕ) : ℝ) * W ^ (j + 1) * ε := by push_cast; ring
    linarith

/-- Unified `q`-block Step A integer relation extraction on `[a, a + Δ]`. -/
theorem exists_int_relation_of_interval {q m N : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (m_star : ℤ)
    {a Δ δ R Bf Y_max ε_y : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ) (hδR : δ < R) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hU : closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf) (xs ys : Fin N → ℤ) (hxs : StrictMono xs)
    (hxa : ∀ r, (xs r : ℝ) ∈ Set.Icc a (a + Δ)) (hxδ : ∀ r, |(xs r : ℝ) - (m_star : ℝ)| ≤ δ)
    (hys : ∀ r, |(ys r : ℝ)| ≤ Y_max) (hε : ∀ r, ‖(ys r : ℂ) - f (xs r : ℂ)‖ ≤ ε_y)
    (hsmall : stepABoundQ q m Δ δ R Bf < 1 / 2)
    (hpert : ((q * m).factorial : ℝ) * ((q : ℝ) * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (q * m) *
      (max 1 Y_max + ε_y) ^ (q * (q - 1) / 2 * m) * (((q - 1 : ℕ) : ℝ) * ε_y) < 1 / 2) :
    ∃ c : Fin q → Fin m → ℤ, (∃ j i, c j i ≠ 0) ∧
      (∀ r, ∑ j : Fin q, (∑ i : Fin m,
        (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) ∧
      ∀ j i, |(c j i : ℝ)| ≤ ((q * m).factorial : ℝ) * ((δ + (m : ℝ)) ^ m) ^ (q * m) *
        (max 1 Y_max) ^ (q * (q - 1) / 2 * m) := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set Bb : ℝ := (δ + (m : ℝ)) ^ m; set Yb : ℝ := max 1 Y_max
  have hBb1 : 1 ≤ Bb := one_le_pow₀ (by linarith); have hYb1 : 1 ≤ Yb := le_max_left _ _
  have hbinom : ∀ i < m, ∀ r, |shiftedBinomR m_star i (xs r : ℝ)| ≤ Bb := fun i hi r => by
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi.le
    exact (abs_shiftedBinomR_le m_star i _).trans <|
      (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos i)).trans <|
        (pow_le_pow_left₀ (by positivity) (by linarith [hxδ r]) i).trans
          (pow_le_pow_right₀ (by linarith) hi.le)
  let A : Matrix (Fin N) (Fin (q * m)) ℤ := of fun r s =>
    shiftedBinomZ m_star ((s : ℕ) % m) (xs r) * ys r ^ ((s : ℕ) / m)
  have hAbd : ∀ r s, |(A r s : ℝ)| ≤ Bb * Yb ^ ((s : ℕ) / m) := fun r s => by
    rw [show (A r s : ℝ) = shiftedBinomR m_star ((s : ℕ) % m) (xs r : ℝ) *
      (ys r : ℝ) ^ ((s : ℕ) / m) by simp [A, shiftedBinomR_intCast], abs_mul, abs_pow]
    exact mul_le_mul (hbinom _ (Nat.mod_lt _ hm) r)
      (pow_le_pow_left₀ (abs_nonneg _) ((hys r).trans (le_max_right _ _)) _)
      (by positivity) (by positivity)
  have hdet : ∀ ι : Fin (q * m) → Fin N, (A.submatrix ι id).det = 0 := fun ι => by
    by_cases hι : Function.Injective ι
    · let x : Fin (q * m) → ℝ := fun r => (xs (ι r) : ℝ)
      have hε0 : 0 ≤ ε_y := (norm_nonneg _).trans (hε (ι ⟨0, Nat.mul_pos hq hm⟩))
      set W : ℝ := Yb + ε_y
      let B : Matrix (Fin (q * m)) (Fin (q * m)) ℂ := of fun r s =>
        shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)
      have hBdet := norm_det_shiftedBinomQ_le hq hm m_star hΔ hδR hf hU hBf x
        (fun _ _ h => hι (hxs.injective (Int.cast_injective h)))
        (fun r => hxa (ι r)) (fun r => hxδ (ι r))
      let AC : Matrix (Fin (q * m)) (Fin (q * m)) ℂ := of fun r s =>
        shiftedBinomC m_star ((s : ℕ) % m) (x r) * (ys (ι r) : ℂ) ^ ((s : ℕ) / m)
      have hεx : ∀ r, ‖(ys (ι r) : ℂ) - f (x r)‖ ≤ ε_y := fun r => by simpa [x] using hε (ι r)
      have hACdet : AC.det = (((A.submatrix ι id).det : ℤ) : ℂ) := by
        rw [Int.cast_det]; congr 1; ext r s; simp [AC, A, x, shiftedBinomC_intCast]
      have hbC : ∀ r s, ‖shiftedBinomC m_star ((s : ℕ) % m) (x r)‖ ≤ Bb := fun r s => by
        rw [shiftedBinomC_ofReal, Complex.norm_real, norm_eq_abs]
        exact hbinom _ (Nat.mod_lt _ hm) (ι r)
      have hyYb : ∀ r, ‖(ys (ι r) : ℂ)‖ ≤ Yb := fun r => by
        rw [Complex.norm_intCast]; exact (hys (ι r)).trans (le_max_right _ _)
      have hfW : ∀ r, ‖f (x r)‖ ≤ W := fun r => by
        have h1 := norm_sub_le (ys (ι r) : ℂ) ((ys (ι r) : ℂ) - f (x r)); rw [sub_sub_cancel] at h1
        linarith [hyYb r, hεx r]
      have hpertb := norm_det_sub_det_le AC B (fun s => Bb * W ^ ((s : ℕ) / m))
        (((q - 1 : ℕ) : ℝ) * ε_y)
        (fun r s => by
          simpa [AC, norm_mul, norm_pow] using mul_le_mul (hbC r s)
            (pow_le_pow_left₀ (norm_nonneg _) ((hyYb r).trans (by linarith)) _) (by positivity)
            (by positivity))
        (fun r s => by
          simpa [B, norm_mul, norm_pow] using mul_le_mul (hbC r s)
            (pow_le_pow_left₀ (norm_nonneg _) (hfW r) _) (by positivity) (by positivity))
        fun r s => by
          simp only [AC, B, of_apply, ← mul_sub, norm_mul, mul_assoc]
          have hle : (((s : ℕ) / m : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hm).mpr s.isLt))
          refine mul_le_mul (hbC r s) ((norm_pow_sub_pow_le (by linarith)
            ((hyYb r).trans (by linarith)) (hfW r) (hεx r) _).trans <|
              (by gcongr : (((s : ℕ) / m : ℕ) : ℝ) * W ^ ((s : ℕ) / m) * ε_y ≤
                ((q - 1 : ℕ) : ℝ) * W ^ ((s : ℕ) / m) * ε_y).trans_eq (by ring))
            (norm_nonneg _) (by positivity)
      rw [Fintype.card_fin, prod_fin_mul_col hm Bb W] at hpertb
      have hlt : ‖AC.det‖ < 1 := by
        have h1 := norm_add_le (AC.det - B.det) B.det; rw [sub_add_cancel] at h1
        push_cast at hpertb; ring_nf at hpertb hpert; linarith
      rw [hACdet, Complex.norm_intCast] at hlt; exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, ι i = ι j ∧ i ≠ j := by simpa [Function.Injective] using hι
      exact det_zero_of_row_eq hne (by ext s; simp [hij])
  obtain ⟨c', hc'ne, hc'ker, hc'bd⟩ := exists_int_kernel_vector (q * m) A
    (fun s => Bb * Yb ^ ((s : ℕ) / m))
    (fun _ => one_le_mul_of_one_le_of_one_le hBb1 (one_le_pow₀ hYb1)) hAbd hdet
  rw [prod_fin_mul_col hm Bb Yb] at hc'bd
  let e : Fin q × Fin m ≃ Fin (q * m) := finProdFinEquiv
  refine ⟨fun j i => c' (e (j, i)),
    let ⟨s, hs⟩ := Function.ne_iff.mp hc'ne; ⟨(e.symm s).1, (e.symm s).2, by simpa using hs⟩,
    fun r => ?_, fun j i => by simpa [mul_assoc] using hc'bd (e (j, i))⟩
  have h := (Equiv.sum_comp e (fun s => c' s * A r s)).trans (hc'ker r)
  rw [Fintype.sum_prod_type] at h
  have h' : ∑ j : Fin q, ∑ i : Fin m, ((c' (e (j, i)) : ℝ) * (A r (e (j, i)) : ℝ)) = 0 := by
    exact_mod_cast h
  refine (sum_congr rfl fun j _ => (sum_mul _ _ _).trans <| sum_congr rfl fun i _ => by
    simp only [A, of_apply, e, finProdFinEquiv_mod, finProdFinEquiv_div hm, shiftedBinomR_intCast]
    push_cast; ring).trans h'

/-- **Step A integer quadratic relation extraction** (general interval form). -/
theorem exists_int_quad_relation_of_interval {m N : ℕ} (hm : 1 ≤ m) (m_star : ℤ)
    {a Δ δ R Bf Y_max ε_y : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ) (hδR : δ < R) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hU : closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf) (xs ys : Fin N → ℤ) (hxs : StrictMono xs)
    (hxa : ∀ r, (xs r : ℝ) ∈ Set.Icc a (a + Δ)) (hxδ : ∀ r, |(xs r : ℝ) - (m_star : ℝ)| ≤ δ)
    (hys : ∀ r, |(ys r : ℝ)| ≤ Y_max) (hε : ∀ r, ‖(ys r : ℂ) - f (xs r : ℂ)‖ ≤ ε_y)
    (hsmall : stepABound m Δ δ R Bf < 1 / 2)
    (hpert : ((3 * m).factorial : ℝ) * (3 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (3 * m) *
      (max 1 Y_max + ε_y) ^ (3 * m) * (2 * ε_y) < 1 / 2) :
    ∃ c : Fin 3 → Fin m → ℤ, (∃ j i, c j i ≠ 0) ∧
      (∀ r, ∑ j : Fin 3, (∑ i : Fin m,
        (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) ∧
      ∀ j i, |(c j i : ℝ)| ≤ ((3 * m).factorial : ℝ) * ((δ + (m : ℝ)) ^ m) ^ (3 * m) *
        (max 1 Y_max) ^ (3 * m) := by
  rw [stepABound_eq] at hsmall
  simpa using exists_int_relation_of_interval (q := 3) (by omega) hm m_star hΔ hδ hδR hf hU hBf
    xs ys hxs hxa hxδ hys hε hsmall (by simpa using hpert)

/-- **Step A integer quadratic relation extraction** (symmetric-interval form). -/
theorem exists_int_quad_relation {m N : ℕ} (hm : 1 ≤ m) (m_star : ℤ)
    {Δ_half R Bf Y_max ε_y : ℝ} (hΔ : 0 < Δ_half) (hΔR : Δ_half < R) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hU : closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf) (xs ys : Fin N → ℤ) (hxs : StrictMono xs)
    (hxΔ : ∀ r, |(xs r : ℝ) - (m_star : ℝ)| ≤ Δ_half) (hys : ∀ r, |(ys r : ℝ)| ≤ Y_max)
    (hreal : ∀ r, (f (xs r : ℂ)).im = 0) (hε : ∀ r, |(ys r : ℝ) - (f (xs r : ℂ)).re| ≤ ε_y)
    (hsmall : stepABound m (2 * Δ_half) Δ_half R Bf < 1 / 2)
    (hpert : ((3 * m).factorial : ℝ) * (3 * (m : ℝ)) * ((Δ_half + (m : ℝ)) ^ m) ^ (3 * m) *
      (max 1 Y_max + ε_y) ^ (3 * m) * (2 * ε_y) < 1 / 2) :
    ∃ c : Fin 3 → Fin m → ℤ, (∃ j i, c j i ≠ 0) ∧
      (∀ r, ∑ j : Fin 3, (∑ i : Fin m,
        (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) ∧
      ∀ j i, |(c j i : ℝ)| ≤ ((3 * m).factorial : ℝ) * ((Δ_half + (m : ℝ)) ^ m) ^ (3 * m) *
        (max 1 Y_max) ^ (3 * m) :=
  exists_int_quad_relation_of_interval hm m_star (a := (m_star : ℝ) - Δ_half)
    (by linarith) hΔ.le hΔR hf hU hBf xs ys hxs
    (fun r => by have h := abs_le.mp (hxΔ r); exact ⟨by linarith, by linarith⟩) hxΔ hys
    (fun r => by
      have h1 : (ys r : ℂ) - f (xs r : ℂ) = (((ys r : ℝ) - (f (xs r : ℂ)).re : ℝ) : ℂ) := by
        rw [show f (xs r : ℂ) = ((f (xs r : ℂ)).re : ℂ) from Complex.ext rfl (by simp [hreal r])]
        push_cast; rfl
      rw [h1, Complex.norm_real, norm_eq_abs]; exact hε r)
    hsmall hpert

/-! ## Section 7: Non-degeneracy of shifted-binomial combinations -/

/-- **Linear independence of shifted binomials on `≥ m` distinct nodes.** -/
theorem eq_zero_of_sum_shiftedBinomC_eq_zero {m N : ℕ} (hmN : m ≤ N) (m_star : ℤ)
    (x : Fin N → ℂ) (hx : Function.Injective x) (c : Fin m → ℂ)
    (h : ∀ r, ∑ i : Fin m, c i * shiftedBinomC m_star (i : ℕ) (x r) = 0) : c = 0 := by
  by_contra hc
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hc
  obtain ⟨k, hk_mem, hk_max⟩ := (univ.filter fun i => c i ≠ 0).exists_max_image id
    ⟨i₁, mem_filter.mpr ⟨mem_univ _, hi₁⟩⟩
  set P : Polynomial ℂ := ∑ i : Fin m, Polynomial.C (c i) * shiftedBinomPoly m_star i
  have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx
    (fun r => by simpa [P, Polynomial.eval_finsetSum, shiftedBinomC_eq_eval] using h r) <| by
      have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) k.isLt
      have hdeg : P.natDegree ≤ m - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((natDegree_shiftedBinomPoly_le m_star i).trans (by omega))
      rw [Fintype.card_fin]; omega
  have hcoef : P.coeff k = c k * ((k : ℕ).factorial : ℂ)⁻¹ := by
    rw [Polynomial.finsetSum_coeff, sum_eq_single k (fun i _ hik => by
      rw [Polynomial.coeff_C_mul]
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((natDegree_shiftedBinomPoly_le m_star i).trans_lt hlt), mul_zero]
      · rw [show c i = 0 from by_contra fun hne =>
          not_le.mpr hgt (hk_max i (mem_filter.mpr ⟨mem_univ _, hne⟩)), zero_mul])
      (fun h => absurd (mem_univ k) h), Polynomial.coeff_C_mul, coeff_shiftedBinomPoly]
  rw [hP0, Polynomial.coeff_zero] at hcoef
  exact mul_ne_zero (mem_filter.mp hk_mem).2
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hcoef.symm

/-- Unified non-degeneracy: a nonzero `q`-block relation on `N ≥ m` distinct abscissae has some
nonzero coefficient with `j ≠ 0`. -/
theorem exists_ne_zero_of_int_relation {q m N : ℕ} (hq : 1 ≤ q) (hmN : m ≤ N) (m_star : ℤ)
    (xs ys : Fin N → ℤ) (hxs : Function.Injective xs) (c : Fin q → Fin m → ℤ)
    (hc : ∃ j i, c j i ≠ 0)
    (hrel : ∀ r, ∑ j : Fin q, (∑ i : Fin m,
      (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) :
    ∃ j : Fin q, (j : ℕ) ≠ 0 ∧ ∃ i, c j i ≠ 0 := by
  by_contra hcon; push Not at hcon
  have h0 : (fun i : Fin m => ((c ⟨0, hq⟩ i : ℤ) : ℂ)) = 0 :=
    eq_zero_of_sum_shiftedBinomC_eq_zero hmN m_star (fun r => (xs r : ℂ))
      (fun _ _ hab => hxs (Int.cast_injective hab)) _ fun r => by
        have hr := hrel r
        rw [sum_eq_single ⟨0, hq⟩ (fun j _ hj => by
          simp [hcon j (fun h => hj (Fin.ext h))]) (by simp)] at hr
        simpa [← shiftedBinomC_ofReal] using congrArg Complex.ofReal hr
  obtain ⟨j, i, hji⟩ := hc
  exact hji <| if hj : (j : ℕ) = 0 then by
    simpa [show j = ⟨0, hq⟩ from Fin.ext hj] using congrFun h0 i
  else hcon j hj i

/-- **Non-degeneracy of the Step A quadratic relation**: some `c 1 i` or `c 2 i` is nonzero. -/
theorem exists_ne_zero_of_int_quad_relation {m N : ℕ} (hmN : m ≤ N) (m_star : ℤ)
    (xs ys : Fin N → ℤ) (hxs : Function.Injective xs) (c : Fin 3 → Fin m → ℤ)
    (hc : ∃ j i, c j i ≠ 0)
    (hrel : ∀ r, ∑ j : Fin 3, (∑ i : Fin m,
      (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) :
    ∃ i, c 1 i ≠ 0 ∨ c 2 i ≠ 0 := by
  obtain ⟨j, hj, i, hi⟩ :=
    exists_ne_zero_of_int_relation (by omega) hmN m_star xs ys hxs c hc hrel
  fin_cases j <;> [exact absurd rfl hj; exact ⟨i, Or.inl hi⟩; exact ⟨i, Or.inr hi⟩]

/-! ## Section 8: Closed-form exponential and perturbation bounds -/

private lemma sum_log_factorial_ge {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * ((m : ℝ) - 1) / 2 * log m - 3 / 4 * (m : ℝ) ^ 2 ≤
      ∑ i ∈ range m, log (i.factorial : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfac : (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
      have h2 := log_le_log (pow_pos hn' n) <|
        (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
          (pow_div_factorial_le_exp (x := (n : ℝ)) hn'.le n)
      rw [log_pow, log_mul (exp_pos _).ne' (by positivity), log_exp] at h2; linarith
    have hlog : log ((n : ℝ) + 1) ≤ log n + 1 / n := by
      rw [show (n : ℝ) + 1 = n * (1 + 1 / n) by field_simp, log_mul hn'.ne' (by positivity)]
      linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / n by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * n / 2)
    rw [mul_add, show ((n : ℝ) + 1) * n / 2 * (1 / n) = ((n : ℝ) + 1) / 2 by field_simp] at h3
    rw [sum_range_succ]; push_cast; nlinarith
private lemma log_factorial_le (n : ℕ) : log (n.factorial : ℝ) ≤ (n : ℝ) * log n := by
  simpa [log_pow] using log_le_log (by positivity)
    (show (n.factorial : ℝ) ≤ (n : ℝ) ^ n by exact_mod_cast Nat.factorial_le_pow n)
private lemma sum_range_natCast (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [← Nat.cast_sum, sum_range_id, ← Nat.choose_two_right, Nat.cast_choose_two]

/-- Unified `q`-block Step A closed-form exponent. -/
noncomputable def stepAExponentQ (q m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  let Q : ℝ := q
  (m : ℝ) ^ 2 * (Q ^ 2 / 2 * log (Δ / 4) - (Q ^ 2 - 1) / 2 * log (R - δ) +
      (Q - 1) / 2 * log (R + m) - Q / 2 * log m + 3 * Q / 4) +
    (m : ℝ) * (Q * (Q - 1) / 2 * log Bf + (Q - 1) * log R - (Q - 1) / 2 * log (R - δ) -
      (Q - 1) / 2 * log (R + m) - Q / 2 * log (Δ / 4) + Q / 2 * log m + Q * log (Q * m) +
      (Q - 1) * log ((Q - 1) * m) + Q * log 2)

/-- The exponent of the closed-form bound for `stepABound` (`q = 3`). -/
noncomputable def stepAExponent (m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  (m : ℝ) ^ 2 * (9 / 2 * log (Δ / 4) - 4 * log (R - δ) + log (R + m) -
      3 / 2 * log m + 9 / 4) +
    (m : ℝ) * (3 * log Bf + 2 * log R - log (R - δ) - log (R + m) -
      3 / 2 * log (Δ / 4) + 3 / 2 * log m + 3 * log (3 * m) +
      2 * log (2 * m) + 3 * log 2)

/-- Unified `q`-block Step A smallness criterion. -/
theorem stepABoundQ_lt_half {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) {Δ δ R Bf : ℝ} (hΔ : 0 < Δ)
    (hδ : 0 ≤ δ) (hδR : δ < R) (hBf : 0 < Bf) (h : stepAExponentQ q m Δ δ R Bf < -log 2) :
    stepABoundQ q m Δ δ R Bf < 1 / 2 := by
  have hR : 0 < R := lt_of_le_of_lt hδ hδR; have hRδ : 0 < R - δ := sub_pos.mpr hδR
  have hRm : 0 < R + (m : ℝ) := by positivity
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  set S : ℝ := ∑ i ∈ range m, log (i.factorial : ℝ)
  rw [show (1 / 2 : ℝ) = exp (-log 2) by rw [exp_neg, exp_log (by norm_num), one_div],
    ← log_lt_iff_lt_exp (by unfold stepABoundQ; positivity)]
  unfold stepABoundQ; repeat rw [log_mul (by positivity) (by positivity)]
  have h1 := log_factorial_le (q * m); rw [Nat.cast_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (show ((q * m - 1 : ℕ) : ℝ) ≤ (q : ℝ) * m by
    exact_mod_cast Nat.sub_le (q * m) 1) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have h4 : log (∏ i ∈ range m, (1 / (i.factorial : ℝ))) = -S := by
    rw [log_prod (fun _ _ => by positivity), ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by rw [one_div, log_inv]
  have h5 := log_factorial_le ((q - 1) * m); rw [Nat.cast_mul, hq1] at h5
  have h6 : log (∏ r ∈ range ((q - 1) * m), R / (R - δ) ^ (m + r + 1)) =
      ((q : ℝ) - 1) * m * log R -
        (((q : ℝ) ^ 2 - 1) / 2 * (m : ℝ) ^ 2 + ((q : ℝ) - 1) / 2 * m) * log (R - δ) := by
    rw [log_prod (fun _ _ => by positivity),
      sum_congr rfl fun r _ => by rw [log_div hR.ne' (pow_pos hRδ _).ne', log_pow],
      sum_sub_distrib, sum_const, card_range, ← sum_mul, nsmul_eq_mul]
    simp only [Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_range_natCast, Nat.cast_mul, hq1]; ring
  have h7 : ((q - 1 : ℕ) : ℝ) * log (∏ i ∈ range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ))) ≤
      ((q : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) / 2 * log (R + m) - S) := by
    rw [hq1, log_prod (fun _ _ => by positivity)]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum
      (g := fun i : ℕ => (i : ℝ) * log (R + m) - log (i.factorial : ℝ)) fun i hi => by
        rw [log_div (by positivity) (by positivity), log_pow]
        have hi' : (i : ℝ) ≤ m := Nat.cast_le.mpr (mem_range.mp hi).le; gcongr).trans_eq
      (by rw [sum_sub_distrib, ← sum_mul, sum_range_natCast]))
      (by linarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq])
  have hQS : 0 ≤ (q : ℝ) * (S - ((m : ℝ) * ((m : ℝ) - 1) / 2 * log m - 3 / 4 * (m : ℝ) ^ 2)) :=
    mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr (sum_log_factorial_ge hm))
  rw [h4, h6]
  simp only [log_pow, Nat.cast_mul, ← Nat.choose_two_right, Nat.cast_choose_two]
  simp only [stepAExponentQ] at h; ring_nf at h1 h2 h5 h7 hQS h ⊢; linarith

/-- **Step A smallness criterion** (`q = 3`). -/
theorem stepABound_lt_half {m : ℕ} (hm : 1 ≤ m) {Δ δ R Bf : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ)
    (hδR : δ < R) (hBf : 0 < Bf) (h : stepAExponent m Δ δ R Bf < -log 2) :
    stepABound m Δ δ R Bf < 1 / 2 := by
  rw [stepABound_eq]
  refine stepABoundQ_lt_half (by omega) hm hΔ hδ hδR hBf ?_
  simpa [show stepAExponentQ 3 m Δ δ R Bf = stepAExponent m Δ δ R Bf by
    simp only [stepAExponentQ, stepAExponent]; norm_num] using h

/-- Unified `q`-block Step A perturbation smallness criterion. -/
theorem stepAPertQ_lt_half {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) {δ Y_max ε_y : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε_y)
    (h : ((q : ℝ) * m + 1) * log ((q : ℝ) * m) + (q : ℝ) * (m : ℝ) ^ 2 * log (δ + (m : ℝ)) +
      ((q * (q - 1) / 2 : ℕ) : ℝ) * (m : ℝ) * log (max 1 Y_max + ε_y) +
      log (((q - 1 : ℕ) : ℝ) * ε_y) < -log 2) :
    ((q * m).factorial : ℝ) * ((q : ℝ) * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (q * m) *
      (max 1 Y_max + ε_y) ^ (q * (q - 1) / 2 * m) * (((q - 1 : ℕ) : ℝ) * ε_y) < 1 / 2 := by
  have hm' : (0 : ℝ) < m := by positivity
  have hq1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδm : 0 < δ + (m : ℝ) := by positivity
  have hW : 0 < max 1 Y_max + ε_y := by linarith [le_max_left 1 Y_max]
  rw [show (1 / 2 : ℝ) = exp (-log 2) by rw [exp_neg, exp_log (by norm_num), one_div],
    ← log_lt_iff_lt_exp (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  have hfac := log_factorial_le (q * m)
  simp only [log_pow, Nat.cast_mul] at hfac ⊢; ring_nf at hfac h ⊢; linarith

/-- **Step A perturbation smallness criterion** (`q = 3`). -/
theorem stepAPert_lt_half {m : ℕ} (hm : 1 ≤ m) {δ Y_max ε_y : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε_y)
    (h : (3 * (m : ℝ) + 1) * log (3 * (m : ℝ)) + 3 * (m : ℝ) ^ 2 * log (δ + (m : ℝ)) +
      3 * (m : ℝ) * log (max 1 Y_max + ε_y) + log (2 * ε_y) < -log 2) :
    ((3 * m).factorial : ℝ) * (3 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (3 * m) *
      (max 1 Y_max + ε_y) ^ (3 * m) * (2 * ε_y) < 1 / 2 := by
  simpa using stepAPertQ_lt_half (q := 3) (by omega) hm hδ hε (by simpa using h)

end SingmastersConjecture.Outer.SqrtLogBound
