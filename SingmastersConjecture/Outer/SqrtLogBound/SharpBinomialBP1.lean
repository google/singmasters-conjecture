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

public import SingmastersConjecture.Outer.SqrtLogBound.BinomialBP

/-!
# Linear (`d_n = 1`) Step A Shifted-Binomial Baker-Pólya Determinant and Sieve Bounds

This module specializes the Vandermonde / divided-difference / Siegel machinery from
`BinomialBP.lean` to linear (`d_n = 1`, `2 * m` columns) integer relations in `(x, y)`.
-/

@[expose] public section

open Complex Real Metric

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 1: Determinant bound (`2 * m` columns) -/

/-- Closed-form Step A determinant upper bound for the linear (`d_n = 1`, `2 * m` column)
shifted-binomial matrix `(binom(x_r - m_star, s % m) * f(x_r) ^ (s / m))`. -/
noncomputable def stepABound1 (m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  ((2 * m).factorial : ℝ) * 2 ^ (2 * m - 1) * (Δ / 4) ^ (2 * m * (2 * m - 1) / 2) *
    (∏ i ∈ Finset.range m, (1 / (i.factorial : ℝ))) * (m.factorial : ℝ) *
    (∏ r ∈ Finset.range m, R / (R - δ) ^ (m + r + 1)) *
    (∏ i ∈ Finset.range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ))) * Bf ^ m

private lemma prod_range_one_mul_col {m : ℕ} (_hm : 0 < m) (c : ℕ → ℝ) (B : ℝ) :
    ∏ s ∈ Finset.range m, (c ((m + s) % m) * B ^ (1 + (m + s - m) / m)) =
      (∏ i ∈ Finset.range m, c i) * B ^ m := by
  have h1 : ∀ s ∈ Finset.range m,
      c ((m + s) % m) * B ^ (1 + (m + s - m) / m) = c s * B := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    rw [Nat.add_sub_cancel_left, Nat.div_eq_of_lt hs', add_zero, pow_one,
      Nat.add_mod_left, Nat.mod_eq_of_lt hs']
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma prod_fin_two_mul_col {m : ℕ} (hm : 0 < m) (B Y : ℝ) :
    ∏ s : Fin (2 * m), (B * Y ^ ((s : ℕ) / m)) = B ^ (2 * m) * Y ^ m := by
  have h0 : ∀ s ∈ Finset.range m, B * Y ^ (s / m) = B := by
    intro s hs
    rw [Nat.div_eq_of_lt (Finset.mem_range.mp hs), pow_zero, mul_one]
  have h1 : ∀ s ∈ Finset.range m, B * Y ^ ((m + s) / m) = B * Y := by
    intro s hs
    rw [Nat.add_div_left _ hm, Nat.div_eq_of_lt (Finset.mem_range.mp hs), zero_add, pow_one]
  rw [Fin.prod_univ_eq_prod_range (fun s => B * Y ^ (s / m)) (2 * m),
    two_mul, Finset.prod_range_add, Finset.prod_congr rfl h0, Finset.prod_congr rfl h1,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_range]
  ring

/-- **Linear (`d_n = 1`) Step A determinant bound** for `2 * m` distinct real nodes. -/
theorem norm_det_shiftedBinom1_le {m : ℕ} (hm : 1 ≤ m) (m_star : ℤ) {a Δ δ R Bf : ℝ}
    (hΔ : 0 < Δ) (hδR : δ < R) {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : Metric.closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf)
    (x : Fin (2 * m) → ℝ) (hx : Function.Injective x) (hxa : ∀ r, x r ∈ Set.Icc a (a + Δ))
    (hxδ : ∀ r, |x r - (m_star : ℝ)| ≤ δ) :
    ‖(Matrix.of fun r s : Fin (2 * m) =>
        shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)).det‖ ≤
      stepABound1 m Δ δ R Bf := by
  have hD : 2 * m = m + m := by ring
  have hm0 : 0 < m := hm
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hxδ ⟨0, by omega⟩)
  have hR : 0 < R := lt_of_le_of_lt hδ0 hδR
  have hBf0 : 0 ≤ Bf := by
    have hz : ((m_star : ℂ) + (R : ℂ)) ∈ Metric.sphere (m_star : ℂ) R := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
    exact (norm_nonneg _).trans (hBf _ hz)
  let xc : Fin (2 * m) → ℂ := fun r => (x r : ℂ)
  have hxc_inj : Function.Injective xc := fun i j h => hx (Complex.ofReal_injective h)
  let Φ : ℕ → ℂ → ℂ := fun s z => shiftedBinomC m_star (s % m) z * f z ^ (s / m)
  have hmat : (Matrix.of fun r s : Fin (2 * m) =>
      shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)) =
      Matrix.of fun r s : Fin (2 * m) => Φ s (xc r) := rfl
  have hNewton := det_eval_eq_vandermonde_mul_det_divDiff xc hxc_inj (fun s : Fin (2 * m) => Φ s)
  have hV : ‖∏ i : Fin (2 * m), ∏ j ∈ Finset.univ.filter (i < ·), (xc j - xc i)‖ ≤
      ((2 * m).factorial : ℝ) * 2 ^ (2 * m - 1) * (Δ / 4) ^ (2 * m * (2 * m - 1) / 2) := by
    have h := abs_vandermonde_le_chebyshev (by omega : 1 ≤ 2 * m) hΔ x hxa
    have hcast : (∏ i : Fin (2 * m), ∏ j ∈ Finset.univ.filter (i < ·), (xc j - xc i)) =
        ((∏ i : Fin (2 * m), ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i) : ℝ) : ℂ) := by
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
  have hcol : ∏ s ∈ Finset.range m,
      ((R + ((m + s) % m : ℕ)) ^ ((m + s) % m) / (((m + s) % m).factorial : ℝ) *
        Bf ^ (1 + (m + s - m) / m)) =
      (∏ i ∈ Finset.range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ))) * Bf ^ m :=
    prod_range_one_mul_col hm0 (fun i => (R + (i : ℝ)) ^ i / (i.factorial : ℝ)) Bf
  have hprod_eq : ∏ s ∈ Finset.range m,
      ((R + (((m + s) % m : ℕ) : ℝ)) ^ ((m + s) % m) / (((m + s) % m).factorial : ℝ) *
        Bf ^ (1 + (m + s - m) / m)) =
      ∏ s ∈ Finset.range m,
        ((R + ((s % m : ℕ) : ℝ)) ^ (s % m) / ((s % m).factorial : ℝ) * Bf ^ (1 + s / m)) := by
    refine Finset.prod_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    rw [Nat.add_sub_cancel_left, Nat.add_mod_left, Nat.mod_eq_of_lt hs', Nat.div_eq_of_lt hs']
  rw [hcoef, ← hprod_eq, hcol] at hDD
  rw [hmat, hNewton, norm_mul, stepABound1]
  calc ‖∏ i : Fin (2 * m), ∏ j ∈ Finset.univ.filter (i < ·), (xc j - xc i)‖ *
        ‖(Matrix.of fun r s : Fin (2 * m) => nodeDivDiff (Finset.Iic r) xc (Φ s)).det‖
      ≤ (((2 * m).factorial : ℝ) * 2 ^ (2 * m - 1) * (Δ / 4) ^ (2 * m * (2 * m - 1) / 2)) *
        ((∏ i ∈ Finset.range m, (1 / (i.factorial : ℝ))) * (m.factorial : ℝ) *
          (∏ r ∈ Finset.range m, R / (R - δ) ^ (m + r + 1)) *
          ((∏ i ∈ Finset.range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ))) * Bf ^ m)) :=
        mul_le_mul hV hDD (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Real form of `norm_det_shiftedBinom1_le`. -/
theorem abs_det_shiftedBinom1_le {m : ℕ} (hm : 1 ≤ m) (m_star : ℤ) {a Δ δ R Bf : ℝ}
    (hΔ : 0 < Δ) (hδR : δ < R) {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : Metric.closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf)
    (x : Fin (2 * m) → ℝ) (hx : Function.Injective x) (hxa : ∀ r, x r ∈ Set.Icc a (a + Δ))
    (hxδ : ∀ r, |x r - (m_star : ℝ)| ≤ δ) (hreal : ∀ r, (f (x r)).im = 0) :
    |(Matrix.of fun r s : Fin (2 * m) =>
        shiftedBinomR m_star ((s : ℕ) % m) (x r) * (f (x r)).re ^ ((s : ℕ) / m)).det| ≤
      stepABound1 m Δ δ R Bf := by
  have h := norm_det_shiftedBinom1_le hm m_star hΔ hδR hf hU hBf x hx hxa hxδ
  have hmap : (Matrix.of fun r s : Fin (2 * m) =>
      shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)) =
      Complex.ofRealHom.mapMatrix (Matrix.of fun r s : Fin (2 * m) =>
        shiftedBinomR m_star ((s : ℕ) % m) (x r) * (f (x r)).re ^ ((s : ℕ) / m)) := by
    ext r s
    have hfr : f (x r) = ((f (x r)).re : ℂ) := Complex.ext rfl (by simp [hreal r])
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [shiftedBinomC_ofReal, ← hfr]
  rw [hmap, ← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

/-! ## Section 2: Integer linear relation extraction (`Fin 2 → Fin m → ℤ`) -/

private lemma norm_pow_sub_pow_le_of_lt_two {y w : ℂ} {ε : ℝ} (hε : ‖y - w‖ ≤ ε) {k : ℕ}
    (hk : k < 2) : ‖y ^ k - w ^ k‖ ≤ ε := by
  interval_cases k
  · simpa using (norm_nonneg _).trans hε
  · simpa using hε

/-- **Linear (`d_n = 1`) integer relation extraction on an arbitrary interval `[a, a + Δ]`. -/
theorem exists_int_lin_relation_of_interval {m N : ℕ} (hm : 1 ≤ m) (m_star : ℤ)
    {a Δ δ R Bf Y_max ε_y : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ) (hδR : δ < R) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hU : Metric.closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ Metric.sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf)
    (xs ys : Fin N → ℤ) (hxs : StrictMono xs)
    (hxa : ∀ r, (xs r : ℝ) ∈ Set.Icc a (a + Δ))
    (hxδ : ∀ r, |(xs r : ℝ) - (m_star : ℝ)| ≤ δ)
    (hys : ∀ r, |(ys r : ℝ)| ≤ Y_max)
    (hε : ∀ r, ‖(ys r : ℂ) - f (xs r : ℂ)‖ ≤ ε_y)
    (hsmall : stepABound1 m Δ δ R Bf < 1 / 2)
    (hpert : ((2 * m).factorial : ℝ) * (2 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (2 * m) *
      (max 1 Y_max + ε_y) ^ m * ε_y < 1 / 2) :
    ∃ c : Fin 2 → Fin m → ℤ, (∃ j i, c j i ≠ 0) ∧
      (∀ r, ∑ j : Fin 2, (∑ i : Fin m,
        (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) ∧
      ∀ j i, |(c j i : ℝ)| ≤ ((2 * m).factorial : ℝ) * ((δ + (m : ℝ)) ^ m) ^ (2 * m) *
        (max 1 Y_max) ^ m := by
  classical
  have hm0 : 0 < m := hm
  set Bb : ℝ := (δ + (m : ℝ)) ^ m with hBb
  have hBb1 : 1 ≤ Bb := one_le_pow₀ (by linarith [show (1 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm])
  set Yb : ℝ := max 1 Y_max with hYb
  have hYb1 : 1 ≤ Yb := le_max_left _ _
  have hbinom : ∀ i : ℕ, i < m → ∀ r, |shiftedBinomR m_star i (xs r : ℝ)| ≤ Bb := by
    intro i hi r
    refine (abs_shiftedBinomR_le m_star i _).trans ?_
    have hi' : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.le
    have h1 : (|(xs r : ℝ) - (m_star : ℝ)| + (i : ℝ)) ^ i ≤ (δ + (m : ℝ)) ^ i :=
      pow_le_pow_left₀ (by positivity) (by linarith [hxδ r]) i
    have h2 : (δ + (m : ℝ)) ^ i ≤ (δ + (m : ℝ)) ^ m :=
      pow_le_pow_right₀ (by linarith [show (1 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm]) hi.le
    have h3 : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    exact (div_le_self (by positivity) h3).trans (h1.trans h2)
  let A : Matrix (Fin N) (Fin (2 * m)) ℤ := Matrix.of fun r s =>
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
  have hdet : ∀ ι : Fin (2 * m) → Fin N, (A.submatrix ι id).det = 0 := by
    intro ι
    by_cases hι : Function.Injective ι
    · have hι0 : 0 < 2 * m := by omega
      let x : Fin (2 * m) → ℝ := fun r => (xs (ι r) : ℝ)
      have hx_inj : Function.Injective x := fun i j h =>
        hι (hxs.injective (Int.cast_injective h))
      have hε0 : 0 ≤ ε_y := (norm_nonneg _).trans (hε (ι ⟨0, hι0⟩))
      set W : ℝ := Yb + ε_y with hW
      have hW1 : 1 ≤ W := by linarith
      let B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.of fun r s =>
        shiftedBinomC m_star ((s : ℕ) % m) (x r) * f (x r) ^ ((s : ℕ) / m)
      have hBdet : ‖B.det‖ ≤ stepABound1 m Δ δ R Bf :=
        norm_det_shiftedBinom1_le hm m_star hΔ hδR hf hU hBf x hx_inj (fun r => hxa (ι r))
          (fun r => hxδ (ι r))
      let AC : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := Matrix.of fun r s =>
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
      have hsm : ∀ s : Fin (2 * m), (s : ℕ) / m < 2 := fun s =>
        Nat.div_lt_of_lt_mul (by have := s.isLt; omega)
      have hpertb : ‖AC.det - B.det‖ ≤ ((2 * m).factorial : ℝ) * (2 * (m : ℝ)) *
          Bb ^ (2 * m) * W ^ m * ε_y := by
        have h := norm_det_sub_det_le AC B (fun s => Bb * W ^ ((s : ℕ) / m)) ε_y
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
            rw [← mul_sub, norm_mul]
            have h4 := hε (ι r)
            rw [← hxcast] at h4
            have h1 : ‖(ys (ι r) : ℂ) ^ ((s : ℕ) / m) - f (x r) ^ ((s : ℕ) / m)‖ ≤
                1 * ε_y := by
              rw [one_mul]
              exact norm_pow_sub_pow_le_of_lt_two h4 (hsm s)
            have h2 : (1 : ℝ) ≤ W ^ ((s : ℕ) / m) := one_le_pow₀ hW1
            calc ‖shiftedBinomC m_star ((s : ℕ) % m) (x r)‖ *
                  ‖(ys (ι r) : ℂ) ^ ((s : ℕ) / m) - f (x r) ^ ((s : ℕ) / m)‖
                ≤ Bb * ε_y := mul_le_mul (hbC r s) (by simpa using h1) (norm_nonneg _)
                  (by positivity)
              _ = (Bb * 1) * ε_y := by ring
              _ ≤ (Bb * W ^ ((s : ℕ) / m)) * ε_y := by gcongr)
        rw [Fintype.card_fin, prod_fin_two_mul_col hm0 Bb W] at h
        calc ‖AC.det - B.det‖ ≤ ((2 * m).factorial : ℝ) * ((2 * m : ℕ) : ℝ) *
              (Bb ^ (2 * m) * W ^ m) * ε_y := h
          _ = ((2 * m).factorial : ℝ) * (2 * (m : ℝ)) * Bb ^ (2 * m) * W ^ m * ε_y := by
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
  obtain ⟨c', hc'ne, hc'ker, hc'bd⟩ := exists_int_kernel_vector (2 * m) A
    (fun s => Bb * Yb ^ ((s : ℕ) / m))
    (fun s => one_le_mul_of_one_le_of_one_le hBb1 (one_le_pow₀ hYb1)) hAbd hdet
  rw [prod_fin_two_mul_col hm0 Bb Yb] at hc'bd
  let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
  have he : ∀ (j : Fin 2) (i : Fin m), ((e (j, i) : Fin (2 * m)) : ℕ) = (i : ℕ) + m * (j : ℕ) :=
    fun j i => rfl
  have hmod : ∀ (j : Fin 2) (i : Fin m), ((e (j, i) : Fin (2 * m)) : ℕ) % m = (i : ℕ) :=
    fun j i => by rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hdiv : ∀ (j : Fin 2) (i : Fin m), ((e (j, i) : Fin (2 * m)) : ℕ) / m = (j : ℕ) :=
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

/-- **Non-degeneracy of the linear relation**: some `c 1 i` is nonzero when `m ≤ N`. -/
theorem exists_ne_zero_of_int_lin_relation {m N : ℕ} (hmN : m ≤ N) (m_star : ℤ)
    (xs ys : Fin N → ℤ) (hxs : Function.Injective xs) (c : Fin 2 → Fin m → ℤ)
    (hc : ∃ j i, c j i ≠ 0)
    (hrel : ∀ r, ∑ j : Fin 2, (∑ i : Fin m,
      (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) :
    ∃ i, c 1 i ≠ 0 := by
  by_contra hcon
  have h1 : ∀ i, c 1 i = 0 := fun i => by_contra fun h => hcon ⟨i, h⟩
  have h0 : (fun i : Fin m => ((c 0 i : ℤ) : ℂ)) = 0 := by
    refine eq_zero_of_sum_shiftedBinomC_eq_zero hmN m_star (fun r => ((xs r : ℤ) : ℂ))
      (fun a b hab => hxs (Int.cast_injective hab)) _ (fun r => ?_)
    have hr := hrel r
    rw [Fin.sum_univ_two] at hr
    have hz1 : ∑ i : Fin m, (c 1 i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [h1 i, Int.cast_zero, zero_mul]
    rw [hz1, zero_mul, add_zero, Fin.val_zero, pow_zero, mul_one] at hr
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
  · exact hji (h1 i)

/-! ## Section 3: Closed-form exponential bound for `stepABound1` -/

private lemma natCast_fact_le_exp (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact h1.trans_eq (by rw [Real.exp_nat_mul, Real.exp_log hn0])

private lemma sum_range_nat (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_shift_nat (m n : ℕ) :
    ∑ r ∈ Finset.range n, ((m + r + 1 : ℕ) : ℝ) =
      (n : ℝ) * (2 * (m : ℝ) + (n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exponent of the closed-form bound `stepABound1_le_exp` for `stepABound1`. -/
noncomputable def stepAExponent1 (m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  (m : ℝ) ^ 2 * (2 * Real.log (Δ / 4) - 3 / 2 * Real.log (R - δ) + 1 / 2 * Real.log (R + m) -
      Real.log m + 3 / 2) +
    (m : ℝ) * (Real.log Bf + Real.log R - 1 / 2 * Real.log (R - δ) - 1 / 2 * Real.log (R + m) -
      Real.log (Δ / 4) + 2 * Real.log m + 2 * Real.log (2 * m) + 2 * Real.log 2)

/-- **Closed-form bound for the linear Step A determinant bound**:
`stepABound1 m Δ δ R Bf ≤ exp (stepAExponent1 m Δ δ R Bf)`. -/
theorem stepABound1_le_exp {m : ℕ} (hm : 1 ≤ m) {Δ δ R Bf : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ)
    (hδR : δ < R) (hBf : 0 < Bf) :
    stepABound1 m Δ δ R Bf ≤ Real.exp (stepAExponent1 m Δ δ R Bf) := by
  have hR : 0 < R := lt_of_le_of_lt hδ hδR
  have hRδ : 0 < R - δ := sub_pos.mpr hδR
  have hRm : 0 < R + (m : ℝ) := by positivity
  have hΔ4 : 0 < Δ / 4 := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set S : ℝ := ∑ i ∈ Finset.range m, Real.log (i.factorial : ℝ) with hS_def
  have hS : (m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log m - 3 / 4 * (m : ℝ) ^ 2 ≤ S :=
    sum_log_factorial_ge hm
  have h1 : ((2 * m).factorial : ℝ) ≤ Real.exp (2 * (m : ℝ) * Real.log (2 * (m : ℝ))) := by
    have h := natCast_fact_le_exp (2 * m) (by omega)
    push_cast at h
    exact h
  have h2 : (2 : ℝ) ^ (2 * m - 1) ≤ Real.exp (2 * (m : ℝ) * Real.log 2) := by
    have h : (2 : ℝ) ^ (2 * m - 1) ≤ 2 ^ (2 * m) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have e : Real.exp (2 * (m : ℝ) * Real.log 2) = 2 ^ (2 * m) := by
      have e1 : 2 * (m : ℝ) * Real.log 2 = ((2 * m : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      rw [e1, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e]
    exact h
  have h3 : (Δ / 4) ^ (2 * m * (2 * m - 1) / 2) =
      Real.exp ((2 * (m : ℝ) ^ 2 - (m : ℝ)) * Real.log (Δ / 4)) := by
    have e1 : 2 * (m : ℝ) ^ 2 - (m : ℝ) = ((2 * m * (2 * m - 1) / 2 : ℕ) : ℝ) := by
      rw [← Nat.choose_two_right, Nat.cast_choose_two]
      push_cast
      ring
    rw [e1, Real.exp_nat_mul, Real.exp_log hΔ4]
  have h4 : ∏ i ∈ Finset.range m, (1 / (i.factorial : ℝ)) = Real.exp (-S) := by
    rw [hS_def, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos i)), one_div]
  have h5 : (m.factorial : ℝ) ≤ Real.exp ((m : ℝ) * Real.log (m : ℝ)) :=
    natCast_fact_le_exp m hm
  have h6 : ∏ r ∈ Finset.range m, R / (R - δ) ^ (m + r + 1) =
      Real.exp ((m : ℝ) * Real.log R - (3 * (m : ℝ) ^ 2 + (m : ℝ)) / 2 * Real.log (R - δ)) := by
    have e1 : (m : ℝ) * Real.log R - (3 * (m : ℝ) ^ 2 + (m : ℝ)) / 2 * Real.log (R - δ) =
        ∑ r ∈ Finset.range m,
          (Real.log R - ((m + r + 1 : ℕ) : ℝ) * Real.log (R - δ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul,
        sum_range_shift_nat, nsmul_eq_mul]
      ring
    rw [e1, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Real.exp_sub, Real.exp_log hR, Real.exp_nat_mul, Real.exp_log hRδ]
  have h7 : ∏ i ∈ Finset.range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ)) ≤
      Real.exp ((m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log (R + (m : ℝ)) - S) := by
    have e1 : (m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log (R + (m : ℝ)) - S =
        ∑ i ∈ Finset.range m,
          ((i : ℝ) * Real.log (R + (m : ℝ)) - Real.log (i.factorial : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_nat]
    rw [e1, Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i hi => ?_
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hRm,
      Real.exp_log (Nat.cast_pos.mpr (Nat.factorial_pos i))]
    have hi' : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) i) (Nat.cast_nonneg _)
  have h8 : Bf ^ m = Real.exp ((m : ℝ) * Real.log Bf) := by
    rw [Real.exp_nat_mul, Real.exp_log hBf]
  calc stepABound1 m Δ δ R Bf
      ≤ Real.exp (2 * (m : ℝ) * Real.log (2 * (m : ℝ))) *
          Real.exp (2 * (m : ℝ) * Real.log 2) *
          Real.exp ((2 * (m : ℝ) ^ 2 - (m : ℝ)) * Real.log (Δ / 4)) *
          Real.exp (-S) *
          Real.exp ((m : ℝ) * Real.log (m : ℝ)) *
          Real.exp ((m : ℝ) * Real.log R -
            (3 * (m : ℝ) ^ 2 + (m : ℝ)) / 2 * Real.log (R - δ)) *
          Real.exp ((m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log (R + (m : ℝ)) - S) *
          Real.exp ((m : ℝ) * Real.log Bf) := by
        rw [stepABound1, h3, h4, h6, h8]
        gcongr
    _ = Real.exp (2 * (m : ℝ) * Real.log (2 * (m : ℝ)) + 2 * (m : ℝ) * Real.log 2 +
          (2 * (m : ℝ) ^ 2 - (m : ℝ)) * Real.log (Δ / 4) + -S +
          (m : ℝ) * Real.log (m : ℝ) +
          ((m : ℝ) * Real.log R - (3 * (m : ℝ) ^ 2 + (m : ℝ)) / 2 * Real.log (R - δ)) +
          ((m : ℝ) * ((m : ℝ) - 1) / 2 * Real.log (R + (m : ℝ)) - S) +
          (m : ℝ) * Real.log Bf) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (stepAExponent1 m Δ δ R Bf) := by
        refine Real.exp_le_exp.mpr ?_
        rw [stepAExponent1]
        linarith [hS]

/-- **Linear (`d_n = 1`) Step A smallness criterion**. -/
theorem stepABound1_lt_half {m : ℕ} (hm : 1 ≤ m) {Δ δ R Bf : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ)
    (hδR : δ < R) (hBf : 0 < Bf) (h : stepAExponent1 m Δ δ R Bf < -Real.log 2) :
    stepABound1 m Δ δ R Bf < 1 / 2 := by
  refine lt_of_le_of_lt (stepABound1_le_exp hm hΔ hδ hδR hBf) ?_
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [← h2]
  exact Real.exp_lt_exp.mpr h

/-- **Linear (`d_n = 1`) Step A perturbation smallness criterion**. -/
theorem stepAPert1_lt_half {m : ℕ} (hm : 1 ≤ m) {δ Y_max ε_y : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε_y)
    (h : (2 * (m : ℝ) + 1) * Real.log (2 * (m : ℝ)) +
      2 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ)) +
      (m : ℝ) * Real.log (max 1 Y_max + ε_y) + Real.log ε_y < -Real.log 2) :
    ((2 * m).factorial : ℝ) * (2 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (2 * m) *
      (max 1 Y_max + ε_y) ^ m * ε_y < 1 / 2 := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδm : 0 < δ + (m : ℝ) := by linarith
  have hW : 0 < max 1 Y_max + ε_y := by
    have := le_max_left 1 Y_max
    linarith
  have h1 : ((2 * m).factorial : ℝ) ≤ Real.exp (2 * (m : ℝ) * Real.log (2 * (m : ℝ))) := by
    have h := natCast_fact_le_exp (2 * m) (by omega)
    push_cast at h
    exact h
  have h2 : 2 * (m : ℝ) ≤ Real.exp (Real.log (2 * (m : ℝ))) :=
    (Real.exp_log (by positivity)).ge
  have h3 : ((δ + (m : ℝ)) ^ m) ^ (2 * m) ≤
      Real.exp (2 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ))) := by
    have e1 : 2 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ)) =
        ((m * (2 * m) : ℕ) : ℝ) * Real.log (δ + (m : ℝ)) := by
      push_cast
      ring
    rw [e1, Real.exp_nat_mul, Real.exp_log hδm, ← pow_mul]
  have h4 : (max 1 Y_max + ε_y) ^ m ≤
      Real.exp ((m : ℝ) * Real.log (max 1 Y_max + ε_y)) := by
    rw [Real.exp_nat_mul, Real.exp_log hW]
  have h5 : ε_y ≤ Real.exp (Real.log ε_y) := (Real.exp_log hε).ge
  have h6 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  calc ((2 * m).factorial : ℝ) * (2 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (2 * m) *
        (max 1 Y_max + ε_y) ^ m * ε_y
      ≤ Real.exp (2 * (m : ℝ) * Real.log (2 * (m : ℝ))) *
          Real.exp (Real.log (2 * (m : ℝ))) *
          Real.exp (2 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ))) *
          Real.exp ((m : ℝ) * Real.log (max 1 Y_max + ε_y)) *
          Real.exp (Real.log ε_y) := by
        gcongr
    _ = Real.exp (2 * (m : ℝ) * Real.log (2 * (m : ℝ)) + Real.log (2 * (m : ℝ)) +
          2 * (m : ℝ) ^ 2 * Real.log (δ + (m : ℝ)) +
          (m : ℝ) * Real.log (max 1 Y_max + ε_y) + Real.log ε_y) := by
        simp only [Real.exp_add]
    _ < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 / 2 := h6

end SingmastersConjecture.Outer.SqrtLogBound
