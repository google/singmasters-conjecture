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

public import Mathlib
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem compositum_L_and_lambda_bounds (r : ℤ)
    [Fact (Irreducible (polyGs45 ℚ))]
    [Fact (Irreducible (quadPoly45 r))]
    [NumberField (N45 r)]
    (ι : N45 r ≃ₐ[F45] N45 r)
    (hι_root : ι (sqrtAlpha45 r) = -sqrtAlpha45 r)
    (hι_norm : ∀ x : N45 r, algebraMap F45 (N45 r) (Algebra.norm F45 x) = x * ι x)
    (hdegF : Module.finrank ℚ F45 = 10)
    (hs_int : IsIntegral ℤ s45)
    (hp_int : IsIntegral ℤ p45)
    (hδ_norm : Algebra.norm ℚ delta45 = 848569)
    (hdegN : Module.finrank ℚ (N45 r) = 20)
    (s₁ s₂ : ℝ)
    (hs₁_root : (polyGs45 ℝ).IsRoot s₁)
    (hs₂_root : (polyGs45 ℝ).IsRoot s₂)
    (hs₁_lo : (3359 : ℝ) / 1000 < s₁) (hs₁_hi : s₁ < (3360 : ℝ) / 1000)
    (hs₂_lo : -(1207 : ℝ) / 1000 < s₂) (hs₂_hi : s₂ < -(1206 : ℝ) / 1000)
    (hI₁_lo : (634 : ℝ) / 10000 < Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4)
    (hI₁_hi : Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 < (646 : ℝ) / 10000)
    (hI₂_lo : (4316 : ℝ) / 10000 < Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4)
    (hI₂_hi : Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 < (4432 : ℝ) / 10000)
    (hcubic : s₂ ^ 3 + 2 * s₁ * s₂ ^ 2 +
      (2 * s₁ ^ 2 - Polynomial.aeval s₁ p45Poly - 5) * s₂ +
      s₁ * Polynomial.aeval s₁ p45Poly = 0)
    (h_emb : ∀ τ : F45 →+* ℂ,
      ∃ ζ₁ ζ₂ : ℂ,
        (polyF45 ℂ).IsRoot ζ₁ ∧ (polyF45 ℂ).IsRoot ζ₂ ∧
        τ s45 = ζ₁ + ζ₂ ∧ τ p45 = ζ₁ * ζ₂ ∧
        ‖ζ₁‖ < (216 : ℝ) / 100 ∧ ‖ζ₂‖ < (216 : ℝ) / 100 ∧
        (1 : ℝ) / 4 < ‖ζ₁ - ζ₂‖ ^ 2 ∧ ‖ζ₁ - ζ₂‖ ^ 2 < 20) :
    ∃ (L : Type) (instFieldL : Field L) (instNFL : NumberField L)
      (φ₁ φ₂ : N45 r →+* L) (ιL : L →+* ℝ) (c₀ : L),
      let := instFieldL
      let := instNFL
      20 ≤ Module.finrank ℚ L ∧
      Module.finrank ℚ L ≤ 120 ∧
      0 < ιL c₀ ∧
      absLogHeight c₀ ≤ 6 ∧
      (∀ (u : ℤ), 10 ≤ u → ∀ (β : K45), β ∈ ZTheta45 →
        (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2 →
        ∃ lam : NumberField.RingOfIntegers (N45 r),
          lam ≠ 0 ∧
          |Algebra.norm ℚ (lam : N45 r)| = 848569 ∧
          0 < ιL (φ₁ (lam : N45 r)) ∧
          0 < ιL (φ₂ (lam : N45 r)) ∧
          ιL (c₀ * (φ₂ ((lam : N45 r) / ι (lam : N45 r)) /
            φ₁ ((lam : N45 r) / ι (lam : N45 r)))) =
            (ιL (φ₂ (lam : N45 r)) / ιL (φ₁ (lam : N45 r))) ^ 2 ∧
          0 < 2 * Real.log (ιL (φ₂ (lam : N45 r)) / ιL (φ₁ (lam : N45 r))) ∧
          2 * Real.log (ιL (φ₂ (lam : N45 r)) / ιL (φ₁ (lam : N45 r))) < 6 / (u : ℝ) ∧
          (∀ σ : N45 r →+* ℂ, |Real.log ‖σ (lam : N45 r)‖| ≤ Real.log (u : ℝ) + 3)) :=
by
  set p₁ : ℝ := Polynomial.aeval s₁ p45Poly
  set p₂ : ℝ := Polynomial.aeval s₂ p45Poly
  set I₁ : ℝ := p₁ - s₁ ^ 2 / 4
  set I₂ : ℝ := p₂ - s₂ ^ 2 / 4
  have hI₁_pos : 0 < I₁ := lt_trans (by norm_num) hI₁_lo
  have hI₂_pos : 0 < I₂ := lt_trans (by norm_num) hI₂_lo
  have h_eval_p45 : ∀ {K : Type} [Field K] [Algebra ℚ K] (ιK : K →+* ℝ) (x : K),
      ιK (Polynomial.aeval x p45Poly) = Polynomial.aeval (ιK x) p45Poly := by
    intro K _ _ ιK x
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext q
    simp only [RingHom.comp_apply]
    rw [← Rat.cast_id q, map_ratCast, map_ratCast, map_ratCast]
  have h_real_gap : ∀ (u : ℝ), 10 ≤ u →
      let L₁ : ℝ := 2 * ((u - s₁ / 2) + Real.sqrt ((u - s₁ / 2) ^ 2 + I₁))
      let L₂ : ℝ := 2 * ((u - s₂ / 2) + Real.sqrt ((u - s₂ / 2) ^ 2 + I₂))
      0 < L₁ ∧ 0 < L₂ ∧ 0 < 2 * Real.log (L₂ / L₁) ∧ 2 * Real.log (L₂ / L₁) < 6 / u := by
    intro u hu L₁ L₂
    set A₁ : ℝ := u - s₁ / 2 with hA₁_def
    set A₂ : ℝ := u - s₂ / 2 with hA₂_def
    have hL₁_def : L₁ = 2 * (A₁ + Real.sqrt (A₁ ^ 2 + I₁)) := rfl
    have hL₂_def : L₂ = 2 * (A₂ + Real.sqrt (A₂ ^ 2 + I₂)) := rfl
    have hA₁_pos : 0 < A₁ := by linarith only [hA₁_def, hu, hs₁_hi]
    have hA₂_gt10 : 10 < A₂ := by linarith only [hA₂_def, hu, hs₂_hi]
    have hA₁_lt_A₂ : A₁ < A₂ := by linarith only [hA₁_def, hA₂_def, hs₁_lo, hs₂_hi]
    have hI₁_lt_I₂ : I₁ < I₂ := by linarith only [hI₁_hi, hI₂_lo]
    have hsq1 : A₁ < Real.sqrt (A₁ ^ 2 + I₁) :=
      calc A₁ = Real.sqrt (A₁ ^ 2) := (Real.sqrt_sq hA₁_pos.le).symm
        _ < Real.sqrt (A₁ ^ 2 + I₁) := Real.sqrt_lt_sqrt (sq_nonneg A₁) (by linarith only [hI₁_pos])
    have h4A₁ : 4 * A₁ < L₁ := by linarith only [hL₁_def, hsq1]
    have hL₁_lb : 3328 / 1000 * u < L₁ := by linarith only [h4A₁, hA₁_def, hu, hs₁_hi]
    have hL₁_pos : 0 < L₁ := lt_trans (by positivity) hL₁_lb
    have hsq12 : Real.sqrt (A₁ ^ 2 + I₁) < Real.sqrt (A₂ ^ 2 + I₂) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith only [hA₁_pos, hA₁_lt_A₂, hI₁_lt_I₂])
    have hL₁_lt_L₂ : L₁ < L₂ := by linarith only [hL₁_def, hL₂_def, hA₁_lt_A₂, hsq12]
    have hL₂_pos : 0 < L₂ := lt_trans hL₁_pos hL₁_lt_L₂
    have hlog_pos : 0 < 2 * Real.log (L₂ / L₁) := by
      have hgt1 : 1 < L₂ / L₁ := (one_lt_div hL₁_pos).mpr hL₁_lt_L₂
      linarith only [Real.log_pos hgt1]
    have hA₂_ne : A₂ ≠ 0 := by linarith only [hA₂_gt10]
    have hsq2_ub : Real.sqrt (A₂ ^ 2 + I₂) < A₂ + I₂ / (2 * A₂) := by
      rw [Real.sqrt_lt' (by positivity)]
      have hpos_term : 0 < I₂ ^ 2 / (4 * A₂ ^ 2) := by positivity
      have hexp : (A₂ + I₂ / (2 * A₂)) ^ 2 = A₂ ^ 2 + I₂ + I₂ ^ 2 / (4 * A₂ ^ 2) := by
        field_simp [hA₂_ne]; ring
      linarith only [hexp, hpos_term]
    have hI₂_div : I₂ / A₂ < 5 / 100 := by
      rw [div_lt_iff₀ (by linarith only [hA₂_gt10])]
      linarith only [hI₂_hi, hA₂_gt10]
    have hL₂_ub : L₂ < 4 * A₂ + 5 / 100 := by
      have h2mul : 2 * (I₂ / (2 * A₂)) = I₂ / A₂ := by field_simp [hA₂_ne]
      have : L₂ < 4 * A₂ + I₂ / A₂ := by linarith only [hL₂_def, hsq2_ub, h2mul]
      linarith only [this, hI₂_div]
    have hdiff_ub : L₂ - L₁ < 9184 / 1000 := by
      linarith only [hL₂_ub, h4A₁, hA₁_def, hA₂_def, hs₁_hi, hs₂_lo]
    have hlog_ub : 2 * Real.log (L₂ / L₁) < 6 / u := by
      have hlog1 : Real.log (L₂ / L₁) ≤ L₂ / L₁ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hL₂_pos hL₁_pos)
      have hsub_eq : 2 * (L₂ / L₁ - 1) = 2 * (L₂ - L₁) / L₁ := by
        field_simp [hL₁_pos.ne']
      have hu_pos : 0 < u := by linarith only [hu]
      have hstep1 : 2 * (L₂ - L₁) / L₁ < 2 * (9184 / 1000 : ℝ) / (3328 / 1000 * u) := by
        rw [div_lt_div_iff₀ hL₁_pos (by positivity)]
        have hdiff_pos : 0 < L₂ - L₁ := by linarith only [hL₁_lt_L₂]
        nlinarith only [hL₁_lb, hdiff_ub, hdiff_pos, hu_pos]
      have hstep2 : 2 * (9184 / 1000 : ℝ) / (3328 / 1000 * u) < 6 / u := by
        rw [div_lt_div_iff₀ (by positivity) hu_pos]
        linarith only [hu_pos]
      linarith only [hlog1, hsub_eq, hstep1, hstep2]
    exact ⟨hL₁_pos, hL₂_pos, hlog_pos, hlog_ub⟩
  have h_cplx_log : ∀ (u : ℝ), 10 ≤ u → ∀ (ζ₁ ζ₂ w : ℂ),
      ‖ζ₁‖ < (216 : ℝ) / 100 → ‖ζ₂‖ < (216 : ℝ) / 100 →
      (1 : ℝ) / 4 < ‖ζ₁ - ζ₂‖ ^ 2 →
      w ^ 2 = ((u : ℂ) - ζ₁) * ((u : ℂ) - ζ₂) →
      |Real.log ‖(2 * (u : ℂ) - (ζ₁ + ζ₂)) + 2 * w‖| ≤ Real.log u + 3 := by
    intro u hu ζ₁ ζ₂ w hζ₁ hζ₂ hdiff hw_sq
    set z₁ : ℂ := (2 * (u : ℂ) - (ζ₁ + ζ₂)) + 2 * w
    set z₂ : ℂ := (2 * (u : ℂ) - (ζ₁ + ζ₂)) - 2 * w
    have hu_pos : 0 < u := by linarith only [hu]
    have hnorm_u : ‖(u : ℂ)‖ = u := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
    have hw_ub : ‖w‖ < u + 216 / 100 := by
      have h1 : ‖w‖ ^ 2 = ‖(u : ℂ) - ζ₁‖ * ‖(u : ℂ) - ζ₂‖ := by
        rw [← norm_pow, hw_sq, norm_mul]
      have hd1 : ‖(u : ℂ) - ζ₁‖ < u + 216 / 100 := by
        have := norm_sub_le (u : ℂ) ζ₁
        linarith only [this, hnorm_u, hζ₁]
      have hd2 : ‖(u : ℂ) - ζ₂‖ < u + 216 / 100 := by
        have := norm_sub_le (u : ℂ) ζ₂
        linarith only [this, hnorm_u, hζ₂]
      have hsq : ‖w‖ ^ 2 < (u + 216 / 100) ^ 2 := by
        rw [h1]
        nlinarith only [hd1, hd2, norm_nonneg ((u : ℂ) - ζ₁), norm_nonneg ((u : ℂ) - ζ₂), hu_pos]
      nlinarith only [hsq, norm_nonneg w, hu_pos]
    have hbase_ub : ‖2 * (u : ℂ) - (ζ₁ + ζ₂)‖ < 2 * u + 432 / 100 := by
      have h1 := norm_sub_le (2 * (u : ℂ)) (ζ₁ + ζ₂)
      have h2 := norm_add_le ζ₁ ζ₂
      have h3 : ‖2 * (u : ℂ)‖ = 2 * u := by
        rw [norm_mul, Complex.norm_ofNat, hnorm_u]
      linarith only [h1, h2, h3, hζ₁, hζ₂]
    have h2w : ‖2 * w‖ = 2 * ‖w‖ := by rw [norm_mul, Complex.norm_ofNat]
    have hz₁_ub : ‖z₁‖ < 5 * u := by
      have := norm_add_le (2 * (u : ℂ) - (ζ₁ + ζ₂)) (2 * w)
      dsimp only [z₁]; linarith only [this, hbase_ub, h2w, hw_ub, hu]
    have hz₂_ub : ‖z₂‖ < 5 * u := by
      have := norm_sub_le (2 * (u : ℂ) - (ζ₁ + ζ₂)) (2 * w)
      dsimp only [z₂]; linarith only [this, hbase_ub, h2w, hw_ub, hu]
    have hprod : z₁ * z₂ = (ζ₁ - ζ₂) ^ 2 := by
      dsimp only [z₁, z₂]
      linear_combination -4 * hw_sq
    have hnorm_prod : ‖z₁‖ * ‖z₂‖ = ‖ζ₁ - ζ₂‖ ^ 2 := by
      rw [← norm_mul, hprod, norm_pow]
    have hz₁_pos : 0 < ‖z₁‖ := by
      by_contra hle; push Not at hle
      have h0 : ‖z₁‖ = 0 := le_antisymm hle (norm_nonneg z₁)
      rw [h0, zero_mul] at hnorm_prod
      linarith only [hnorm_prod, hdiff]
    have hz₁_lb : 1 / (20 * u) < ‖z₁‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : ‖z₁‖ * ‖z₂‖ < ‖z₁‖ * (5 * u) := mul_lt_mul_of_pos_left hz₂_ub hz₁_pos
      linarith only [h1, hnorm_prod, hdiff]
    have hexp3 : (20 : ℝ) < Real.exp 3 := by
      have he1 : (2718 : ℝ) / 1000 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (20 : ℝ) < ((2718 : ℝ) / 1000) ^ (3 : ℕ) := by norm_num
        _ < Real.exp 1 ^ (3 : ℕ) := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 3).symm
        _ = Real.exp 3 := by norm_num
    rw [abs_le]
    constructor
    · have hlow : Real.exp (-3) / u < ‖z₁‖ := by
        have h1 : Real.exp (-3) / u < 1 / (20 * u) := by
          rw [Real.exp_neg, ← one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hexp3, hu_pos]
        exact lt_trans h1 hz₁_lb
      have hlog := Real.log_le_log (by positivity) hlow.le
      rw [Real.log_div (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp] at hlog
      linarith only [hlog]
    · have hhigh : ‖z₁‖ < Real.exp 3 * u := by nlinarith only [hexp3, hz₁_ub, hu_pos]
      have hlog := Real.log_le_log hz₁_pos hhigh.le
      rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp] at hlog
      linarith only [hlog]
  have h_s1 : ∃ (L : Type) (iFL : Field L) (iNFL : NumberField L)
      (τ₁ τ₂ : F45 →+* L) (φ₁ φ₂ : N45 r →+* L) (ιL : L →+* ℝ),
      let := iFL
      let := iNFL
      20 ≤ Module.finrank ℚ L ∧
      Module.finrank ℚ L ≤ 120 ∧
      (∀ x : F45, φ₁ (algebraMap F45 (N45 r) x) = τ₁ x) ∧
      (∀ x : F45, φ₂ (algebraMap F45 (N45 r) x) = τ₂ x) ∧
      ιL (τ₁ s45) = s₁ ∧ ιL (τ₂ s45) = s₂ ∧
      ιL (τ₁ p45) = p₁ ∧ ιL (τ₂ p45) = p₂ ∧
      0 < ιL (φ₁ (sqrtAlpha45 r)) ∧ 0 < ιL (φ₂ (sqrtAlpha45 r)) := by
    have hstep : ∀ (K : Type) [Field K] [NumberField K] (ιK : K →+* ℝ) (x : ℝ)
        (p : Polynomial K), p.Monic → Polynomial.eval₂ ιK x p = 0 →
        ∃ (K' : Type) (iF : Field K') (iNF : NumberField K')
          (j : K →+* K') (ιK' : K' →+* ℝ) (x' : K'),
          let := iF
          let := iNF
          Module.finrank ℚ K' ≤ Module.finrank ℚ K * p.natDegree ∧
          ιK'.comp j = ιK ∧
          ιK' x' = x := by
      intro K _ _ ιK x p hp hpx
      let : Algebra K ℝ := ιK.toAlgebra
      have : IsScalarTower ℚ K ℝ := IsScalarTower.rat
      have hx : IsIntegral K x := ⟨p, hp, hpx⟩
      let K' : IntermediateField K ℝ := IntermediateField.adjoin K {x}
      have : FiniteDimensional K ↥K' := IntermediateField.adjoin.finiteDimensional hx
      have : FiniteDimensional ℚ ↥K' := Module.Finite.trans K ↥K'
      have : CharZero ↥K' :=
        charZero_of_injective_algebraMap (algebraMap ℚ ↥K').injective
      let iNF : NumberField ↥K' := NumberField.mk
      have hfin : Module.finrank K ↥K' ≤ p.natDegree := by
        rw [IntermediateField.adjoin.finrank hx]
        exact Polynomial.natDegree_le_of_dvd
          (minpoly.dvd K x (by rw [Polynomial.aeval_def]; exact hpx)) hp.ne_zero
      have hfinQ : Module.finrank ℚ ↥K' ≤ Module.finrank ℚ K * p.natDegree := by
        rw [← Module.finrank_mul_finrank ℚ K ↥K']
        exact Nat.mul_le_mul_left _ hfin
      refine ⟨↥K', inferInstance, iNF, algebraMap K ↥K', K'.val.toRingHom,
        ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩, hfinQ, ?_, rfl⟩
      ext y
      exact K'.val.commutes y
    have hmapGs : (polyGs45 ℚ).map (algebraMap ℚ ℝ) = polyGs45 ℝ := by
      simp only [polyGs45, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    have hGs_deg : (polyGs45 ℚ).natDegree = 10 := by
      simp only [polyGs45]; compute_degree!
    have hGs_monic : (polyGs45 ℚ).Monic := by
      have hlow : (-(15 : Polynomial ℚ) * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 -
          55 * Polynomial.X ^ 5 - 85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 +
          36 * Polynomial.X ^ 2 - 45 * Polynomial.X - 25).natDegree <
          (Polynomial.X ^ 10 : Polynomial ℚ).natDegree := by
        compute_degree!
      have heq : polyGs45 ℚ = Polynomial.X ^ 10 +
          (-(15 : Polynomial ℚ) * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 -
          55 * Polynomial.X ^ 5 - 85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 +
          36 * Polynomial.X ^ 2 - 45 * Polynomial.X - 25) := by
        simp only [polyGs45]; ring
      rw [heq]
      exact (Polynomial.monic_X_pow 10).add_of_left (Polynomial.degree_lt_degree hlow)
    have hs₁_evalQ : Polynomial.eval₂ (algebraMap ℚ ℝ) s₁ (polyGs45 ℚ) = 0 := by
      rw [← Polynomial.eval_map, hmapGs]; exact hs₁_root
    rcases hstep ℚ (algebraMap ℚ ℝ) s₁ (polyGs45 ℚ) hGs_monic hs₁_evalQ with
      ⟨F₁, iFF₁, iNFF₁, j₁, ι₁, s₁', hdegF₁, hι₁_comp, hs₁'_eq⟩
    let := iFF₁
    let := iNFF₁
    have hdegF₁_le : Module.finrank ℚ F₁ ≤ 10 := by
      rw [Module.finrank_self, hGs_deg, one_mul] at hdegF₁; exact hdegF₁
    let p₁' : F₁ := Polynomial.aeval s₁' p45Poly
    have hp₁'_eq : ι₁ p₁' = p₁ := by
      simpa [p₁', p₁, hs₁'_eq] using h_eval_p45 ι₁ s₁'
    let q₂low : Polynomial F₁ :=
      Polynomial.C (2 * s₁') * Polynomial.X ^ 2 +
      Polynomial.C (2 * s₁' ^ 2 - p₁' - 5) * Polynomial.X +
      Polynomial.C (s₁' * p₁')
    let q₂ : Polynomial F₁ := Polynomial.X ^ 3 + q₂low
    have hq₂low_deg : q₂low.natDegree < (Polynomial.X ^ 3 : Polynomial F₁).natDegree := by
      simp only [q₂low]; compute_degree!
    have hq₂_monic : q₂.Monic :=
      (Polynomial.monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree hq₂low_deg)
    have hq₂_deg : q₂.natDegree = 3 := by
      change (Polynomial.X ^ 3 + q₂low).natDegree = 3
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hq₂low_deg, Polynomial.natDegree_X_pow]
    have hq₂_eval : Polynomial.eval₂ ι₁ s₂ q₂ = 0 := by
      simp only [q₂, q₂low, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp only [map_mul, map_sub, map_pow, map_ofNat, hs₁'_eq, hp₁'_eq]
      linear_combination hcubic
    rcases hstep F₁ ι₁ s₂ q₂ hq₂_monic hq₂_eval with
      ⟨E, iFE, iNFE, j₂, ι₂, s₂', hdegE, hι₂_comp, hs₂'_eq⟩
    let := iFE
    let := iNFE
    have hdegE_le : Module.finrank ℚ E ≤ 30 := by
      rw [hq₂_deg] at hdegE; omega
    have hα₁_pos : 0 < (r : ℝ) ^ 2 - (r : ℝ) * s₁ + p₁ := by
      have : (r : ℝ) ^ 2 - (r : ℝ) * s₁ + p₁ = ((r : ℝ) - s₁ / 2) ^ 2 + I₁ := by
        simp only [I₁]; ring
      rw [this]; positivity
    have hα₂_pos : 0 < (r : ℝ) ^ 2 - (r : ℝ) * s₂ + p₂ := by
      have : (r : ℝ) ^ 2 - (r : ℝ) * s₂ + p₂ = ((r : ℝ) - s₂ / 2) ^ 2 + I₂ := by
        simp only [I₂]; ring
      rw [this]; positivity
    set w₁ : ℝ := Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ) * s₁ + p₁)
    set w₂ : ℝ := Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ) * s₂ + p₂)
    have hw₁_pos : 0 < w₁ := Real.sqrt_pos.mpr hα₁_pos
    have hw₂_pos : 0 < w₂ := Real.sqrt_pos.mpr hα₂_pos
    have hw₁_sq : w₁ ^ 2 = (r : ℝ) ^ 2 - (r : ℝ) * s₁ + p₁ := Real.sq_sqrt hα₁_pos.le
    have hw₂_sq : w₂ ^ 2 = (r : ℝ) ^ 2 - (r : ℝ) * s₂ + p₂ := Real.sq_sqrt hα₂_pos.le
    let s₁E : E := j₂ s₁'
    let p₁E : E := j₂ p₁'
    let α₁E : E := (r : E) ^ 2 - (r : E) * s₁E + p₁E
    have hs₁E_eq : ι₂ s₁E = s₁ := by
      change (ι₂.comp j₂) s₁' = s₁; rw [hι₂_comp, hs₁'_eq]
    have hp₁E_eq : ι₂ p₁E = p₁ := by
      change (ι₂.comp j₂) p₁' = p₁; rw [hι₂_comp, hp₁'_eq]
    let q₃ : Polynomial E := Polynomial.X ^ 2 - Polynomial.C α₁E
    have hq₃_monic : q₃.Monic := Polynomial.monic_X_pow_sub_C α₁E (by norm_num)
    have hq₃_deg : q₃.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    have hq₃_eval : Polynomial.eval₂ ι₂ w₁ q₃ = 0 := by
      simp only [q₃, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp only [α₁E, map_add, map_sub, map_mul, map_pow, map_intCast, hs₁E_eq, hp₁E_eq]
      linarith only [hw₁_sq]
    rcases hstep E ι₂ w₁ q₃ hq₃_monic hq₃_eval with
      ⟨E₁, iFE₁, iNFE₁, j₃, ι₃, w₁', hdegE₁, hι₃_comp, hw₁'_eq⟩
    let := iFE₁
    let := iNFE₁
    have hdegE₁_le : Module.finrank ℚ E₁ ≤ 60 := by
      rw [hq₃_deg] at hdegE₁; omega
    let s₂E₁ : E₁ := j₃ s₂'
    have hs₂E₁_eq : ι₃ s₂E₁ = s₂ := by
      change (ι₃.comp j₃) s₂' = s₂; rw [hι₃_comp, hs₂'_eq]
    let p₂E₁ : E₁ := Polynomial.aeval s₂E₁ p45Poly
    have hp₂E₁_eq : ι₃ p₂E₁ = p₂ := by
      simpa [p₂E₁, p₂, hs₂E₁_eq] using h_eval_p45 ι₃ s₂E₁
    let α₂E₁ : E₁ := (r : E₁) ^ 2 - (r : E₁) * s₂E₁ + p₂E₁
    let q₄ : Polynomial E₁ := Polynomial.X ^ 2 - Polynomial.C α₂E₁
    have hq₄_monic : q₄.Monic := Polynomial.monic_X_pow_sub_C α₂E₁ (by norm_num)
    have hq₄_deg : q₄.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    have hq₄_eval : Polynomial.eval₂ ι₃ w₂ q₄ = 0 := by
      simp only [q₄, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp only [α₂E₁, map_add, map_sub, map_mul, map_pow, map_intCast, hs₂E₁_eq, hp₂E₁_eq]
      linarith only [hw₂_sq]
    rcases hstep E₁ ι₃ w₂ q₄ hq₄_monic hq₄_eval with
      ⟨L, iFL, iNFL, j₄, ιL, w₂', hdegL, hιL_comp, hw₂'_eq⟩
    let := iFL
    let := iNFL
    have hdegL_le : Module.finrank ℚ L ≤ 120 := by
      rw [hq₄_deg] at hdegL; omega
    let s₁L : L := j₄ (j₃ s₁E)
    let s₂L : L := j₄ s₂E₁
    let w₁L : L := j₄ w₁'
    let w₂L : L := w₂'
    have hs₁L : ιL s₁L = s₁ := by
      calc ιL (j₄ (j₃ s₁E)) = (ιL.comp j₄) (j₃ s₁E) := rfl
        _ = ι₃ (j₃ s₁E) := by rw [hιL_comp]
        _ = (ι₃.comp j₃) s₁E := rfl
        _ = ι₂ s₁E := by rw [hι₃_comp]
        _ = s₁ := hs₁E_eq
    have hs₂L : ιL s₂L = s₂ := by
      change (ιL.comp j₄) s₂E₁ = s₂; rw [hιL_comp, hs₂E₁_eq]
    have hw₁L : ιL w₁L = w₁ := by
      change (ιL.comp j₄) w₁' = w₁; rw [hιL_comp, hw₁'_eq]
    have hw₂L : ιL w₂L = w₂ := hw₂'_eq
    have hGs_eval_L : ∀ (sL : L) (s : ℝ), ιL sL = s → (polyGs45 ℝ).IsRoot s →
        Polynomial.eval₂ (algebraMap ℚ L) sL (polyGs45 ℚ) = 0 := by
      intro sL s hsL hs_root
      apply ιL.injective
      rw [map_zero, Polynomial.hom_eval₂, hsL]
      have hcomp : ιL.comp (algebraMap ℚ L) = algebraMap ℚ ℝ := by
        ext q; simp only [RingHom.comp_apply]
        rw [← Rat.cast_id q, map_ratCast, map_ratCast, map_ratCast]
      rw [hcomp, ← Polynomial.eval_map, hmapGs]
      exact hs_root
    let τ₁ : F45 →+* L := AdjoinRoot.lift (algebraMap ℚ L) s₁L (hGs_eval_L s₁L s₁ hs₁L hs₁_root)
    let τ₂ : F45 →+* L := AdjoinRoot.lift (algebraMap ℚ L) s₂L (hGs_eval_L s₂L s₂ hs₂L hs₂_root)
    have hτ₁_s : ιL (τ₁ s45) = s₁ := by
      have : τ₁ s45 = s₁L := AdjoinRoot.lift_root _
      rw [this, hs₁L]
    have hτ₂_s : ιL (τ₂ s45) = s₂ := by
      have : τ₂ s45 = s₂L := AdjoinRoot.lift_root _
      rw [this, hs₂L]
    have hτ₁_p : ιL (τ₁ p45) = p₁ := by
      change (ιL.comp τ₁) (Polynomial.aeval s45 p45Poly) = p₁
      rw [h_eval_p45 (ιL.comp τ₁) s45, RingHom.comp_apply, hτ₁_s]
    have hτ₂_p : ιL (τ₂ p45) = p₂ := by
      change (ιL.comp τ₂) (Polynomial.aeval s45 p45Poly) = p₂
      rw [h_eval_p45 (ιL.comp τ₂) s45, RingHom.comp_apply, hτ₂_s]
    have hQ_eval_L : ∀ (τ : F45 →+* L) (wL : L) (s p w : ℝ),
        ιL (τ s45) = s → ιL (τ p45) = p → ιL wL = w →
        w ^ 2 = (r : ℝ) ^ 2 - (r : ℝ) * s + p →
        Polynomial.eval₂ τ wL (quadPoly45 r) = 0 := by
      intro τ wL s p w hs hp hw hwsq
      apply ιL.injective
      simp only [quadPoly45, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp only [alpha45, map_zero, map_sub, map_add, map_mul, map_pow, map_intCast, hw, hs, hp]
      linarith only [hwsq]
    let φ₁ : N45 r →+* L :=
      AdjoinRoot.lift τ₁ w₁L (hQ_eval_L τ₁ w₁L s₁ p₁ w₁ hτ₁_s hτ₁_p hw₁L hw₁_sq)
    let φ₂ : N45 r →+* L :=
      AdjoinRoot.lift τ₂ w₂L (hQ_eval_L τ₂ w₂L s₂ p₂ w₂ hτ₂_s hτ₂_p hw₂L hw₂_sq)
    have hφ₁_w : 0 < ιL (φ₁ (sqrtAlpha45 r)) := by
      have : φ₁ (sqrtAlpha45 r) = w₁L := AdjoinRoot.lift_root _
      rw [this, hw₁L]; exact hw₁_pos
    have hφ₂_w : 0 < ιL (φ₂ (sqrtAlpha45 r)) := by
      have : φ₂ (sqrtAlpha45 r) = w₂L := AdjoinRoot.lift_root _
      rw [this, hw₂L]; exact hw₂_pos
    have hφ₁_of : ∀ x : F45, φ₁ (algebraMap F45 (N45 r) x) = τ₁ x := fun x => AdjoinRoot.lift_of _
    have hφ₂_of : ∀ x : F45, φ₂ (algebraMap F45 (N45 r) x) = τ₂ x := fun x => AdjoinRoot.lift_of _
    have h_finrank_le_of_hom : ∀ (K₁ K₂ : Type) [Field K₁] [NumberField K₁]
        [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂),
        Module.finrank ℚ K₁ ≤ Module.finrank ℚ K₂ := by
      intro K₁ K₂ _ _ _ _ φ
      let : Algebra K₁ K₂ := φ.toAlgebra
      have : IsScalarTower ℚ K₁ K₂ :=
        IsScalarTower.of_algebraMap_eq fun q => by
          change algebraMap ℚ K₂ q = φ (algebraMap ℚ K₁ q)
          rw [← Rat.cast_id q, map_ratCast, map_ratCast, map_ratCast]
      have : FiniteDimensional K₁ K₂ := Module.Finite.of_restrictScalars_finite ℚ K₁ K₂
      have hmul := Module.finrank_mul_finrank ℚ K₁ K₂
      have hpos : 0 < Module.finrank K₁ K₂ := Module.finrank_pos
      rw [← hmul]
      exact Nat.le_mul_of_pos_right _ hpos
    have hdegL_ge : 20 ≤ Module.finrank ℚ L := by
      have hle := h_finrank_le_of_hom (N45 r) L φ₁
      omega
    exact ⟨L, iFL, iNFL, τ₁, τ₂, φ₁, φ₂, ιL, hdegL_ge, hdegL_le,
      hφ₁_of, hφ₂_of, hτ₁_s, hτ₂_s, hτ₁_p, hτ₂_p, hφ₁_w, hφ₂_w⟩
  rcases h_s1 with ⟨L, iFL, iNFL, τ₁, τ₂, φ₁, φ₂, ιL, hdegL_ge, hdegL_le,
    hφ₁_of, hφ₂_of, hτ₁_s, hτ₂_s, hτ₁_p, hτ₂_p, hφ₁_w_pos, hφ₂_w_pos⟩
  let := iFL
  let := iNFL
  have h_height_div : ∀ (x y : L), y ≠ 0 → IsIntegral ℤ x → IsIntegral ℤ y →
      ∀ (M : ℝ), 1 ≤ M → (∀ σ : L →+* ℂ, ‖σ x‖ ≤ M ∧ ‖σ y‖ ≤ M) →
      absLogHeight (x / y) ≤ Real.log M := by
    intro x y hy hx_int hy_int M hM hbnd
    have h_fin_le_one : ∀ (v : NumberField.FinitePlace L) (z : L), IsIntegral ℤ z → v z ≤ 1 := by
      intro v z hz
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact NumberField.FinitePlace.norm_le_one (K := L) (v := v.maximalIdeal) ⟨z, hz⟩
    have hf_supp : (Function.mulSupport (fun v : NumberField.FinitePlace L =>
        max (v (x / y)) 1)).Finite := by
      by_cases hx : x = 0
      · subst hx
        have : Function.mulSupport (fun v : NumberField.FinitePlace L =>
            max (v (0 / y)) 1) = ∅ := by
          ext v; simp
        rw [this]; exact Set.finite_empty
      · exact (NumberField.FinitePlace.hasFiniteMulSupport (div_ne_zero hx hy)).subset fun v
          hv => by
          simp only [Function.mem_mulSupport] at hv ⊢
          intro h1; exact hv (by rw [h1, max_self])
    have hg_supp : (Function.mulSupport (fun v : NumberField.FinitePlace L => (v y)⁻¹)).Finite :=
      (NumberField.FinitePlace.hasFiniteMulSupport hy).subset fun v hv => by
        simp only [Function.mem_mulSupport] at hv ⊢
        intro h1; exact hv (by rw [h1, inv_one])
    have hfin_le : (∏ᶠ v : NumberField.FinitePlace L, max (v (x / y)) 1) ≤
        (∏ᶠ v : NumberField.FinitePlace L, (v y)⁻¹) := by
      classical
      let S : Finset (NumberField.FinitePlace L) := hf_supp.toFinset ∪ hg_supp.toFinset
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun v hv =>
            Finset.mem_union_left _ (hf_supp.mem_toFinset.mpr hv)),
          finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun v hv =>
            Finset.mem_union_right _ (hg_supp.mem_toFinset.mpr hv))]
      refine Finset.prod_le_prod (fun v _ => by positivity) fun v _ => ?_
      have hvy_pos : 0 < v y := NumberField.FinitePlace.pos_iff.mpr hy
      have hvx_le : v x ≤ 1 := h_fin_le_one v x hx_int
      have hvy_le : v y ≤ 1 := h_fin_le_one v y hy_int
      rw [map_div₀]
      refine max_le ?_ ?_
      · rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hvy_pos.le) hvx_le
      · exact (one_le_inv₀ hvy_pos).mpr hvy_le
    have hprod_fin : (∏ᶠ v : NumberField.FinitePlace L, (v y)⁻¹) =
        ∏ w : NumberField.InfinitePlace L, w y ^ w.mult := by
      rw [finprod_inv_distrib]
      have hpf := NumberField.prod_abs_eq_one hy
      have hne : (∏ᶠ v : NumberField.FinitePlace L, v y) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpf; exact zero_ne_one hpf
      field_simp [hne]
      linarith only [hpf]
    have hmul_le : Height.mulHeight₁ (x / y) ≤ M ^ Module.finrank ℚ L := by
      rw [NumberField.mulHeight₁_eq]
      have h1 : (∏ w : NumberField.InfinitePlace L, max (w (x / y)) 1 ^ w.mult) *
          (∏ᶠ v : NumberField.FinitePlace L, max (v (x / y)) 1) ≤
          (∏ w : NumberField.InfinitePlace L, max (w (x / y)) 1 ^ w.mult) *
          (∏ w : NumberField.InfinitePlace L, w y ^ w.mult) :=
        mul_le_mul_of_nonneg_left (hfin_le.trans hprod_fin.le)
          (Finset.prod_nonneg fun _ _ => by positivity)
      have h2 : (∏ w : NumberField.InfinitePlace L, max (w (x / y)) 1 ^ w.mult) *
          (∏ w : NumberField.InfinitePlace L, w y ^ w.mult) ≤
          ∏ w : NumberField.InfinitePlace L, M ^ w.mult := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun w _ => ?_
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have hwy_pos : 0 < w y := w.pos_iff.mpr hy
        rw [map_div₀, max_mul_of_nonneg _ _ hwy_pos.le, div_mul_cancel₀ _ hwy_pos.ne', one_mul]
        have ⟨hbx, hby⟩ := hbnd w.embedding
        rw [NumberField.InfinitePlace.norm_embedding_eq] at hbx hby
        exact max_le hbx hby
      have h3 : (∏ w : NumberField.InfinitePlace L, M ^ w.mult) = M ^ Module.finrank ℚ L := by
        rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
      exact (h1.trans h2).trans h3.le
    have hD_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := L)
    simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁]
    rw [div_le_iff₀ hD_pos]
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) hmul_le
    rw [Real.log_pow] at hlog
    linarith only [hlog]
  have hτ₁_δ : ιL (τ₁ delta45) = -4 * I₁ := by
    simp only [delta45, map_sub, map_pow, map_mul, map_ofNat, hτ₁_s, hτ₁_p, I₁]; ring
  have hτ₂_δ : ιL (τ₂ delta45) = -4 * I₂ := by
    simp only [delta45, map_sub, map_pow, map_mul, map_ofNat, hτ₂_s, hτ₂_p, I₂]; ring
  have hτ₁_δ_ne : τ₁ delta45 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hτ₁_δ; linarith only [hτ₁_δ, hI₁_pos]
  have hτ₂_δ_ne : τ₂ delta45 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hτ₂_δ; linarith only [hτ₂_δ, hI₂_pos]
  let c₀ : L := τ₂ delta45 / τ₁ delta45
  have hc₀_pos : 0 < ιL c₀ := by
    simp only [c₀, map_div₀, hτ₁_δ, hτ₂_δ]
    have : (-4 * I₂) / (-4 * I₁) = I₂ / I₁ := by field_simp [hI₁_pos.ne']
    rw [this]
    exact div_pos hI₂_pos hI₁_pos
  have h_int_F : ∀ m : ℤ, IsIntegral ℤ (m : F45) := fun m => by
    simpa only [eq_intCast] using (isIntegral_algebraMap (R := ℤ) (A := F45) (x := m))
  have hδ_int : IsIntegral ℤ delta45 := by
    have h4 : IsIntegral ℤ (4 : F45) := by simpa using h_int_F 4
    simpa only [delta45] using (hs_int.pow 2).sub (h4.mul hp_int)
  have hc₀_h : absLogHeight c₀ ≤ 6 := by
    have hτ_bnd : ∀ (τ : F45 →+* L) (σ : L →+* ℂ), ‖σ (τ delta45)‖ ≤ 20 := by
      intro τ σ
      rcases h_emb (σ.comp τ) with ⟨ζ₁, ζ₂, _, _, hs, hp, _, _, _, hdiff_hi⟩
      have heq : σ (τ delta45) = (ζ₁ - ζ₂) ^ 2 := by
        change (σ.comp τ) (s45 ^ 2 - 4 * p45) = (ζ₁ - ζ₂) ^ 2
        simp only [map_sub, map_pow, map_mul, map_ofNat, hs, hp]
        ring
      rw [heq, norm_pow]
      exact hdiff_hi.le
    have hlog20 : absLogHeight c₀ ≤ Real.log 20 :=
      h_height_div (τ₂ delta45) (τ₁ delta45) hτ₁_δ_ne
        (hδ_int.map τ₂.toIntAlgHom) (hδ_int.map τ₁.toIntAlgHom) 20 (by norm_num)
        (fun σ => ⟨hτ_bnd τ₂ σ, hτ_bnd τ₁ σ⟩)
    have h20_le : (20 : ℝ) ≤ Real.exp 6 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (20 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num
        _ ≤ Real.exp 1 ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 6
        _ = Real.exp ((6 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 6).symm
        _ = Real.exp 6 := by norm_num
    have hlog_le : Real.log 20 ≤ 6 := by
      calc Real.log 20 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) h20_le
        _ = 6 := Real.log_exp 6
    exact hlog20.trans hlog_le
  have h_s3 : ∀ (u : ℤ) (β : K45), β ∈ ZTheta45 →
      (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2 →
      ∃ q : F45, IsIntegral ℤ q ∧
        (u : F45) ^ 2 - (u : F45) * s45 + p45 = alpha45 r * q ^ 2 ∧
        (∀ τ : F45 →+* ℝ, 0 < τ p45 - (τ s45) ^ 2 / 4 → 0 ≤ τ q) := by
    have h_poly_id : ∀ {R : Type} [CommRing R] (s p t : R),
        t ^ 5 - 5 * t ^ 3 + 4 * t + 5 =
        (t ^ 2 - s * t + p) *
          (t ^ 3 + s * t ^ 2 + (s ^ 2 - p - 5) * t + (s ^ 3 - (2 * p + 5) * s)) +
        (p ^ 2 + (5 - 3 * s ^ 2) * p + s ^ 4 - 5 * s ^ 2 + 4) * t +
        (2 * s * p ^ 2 + (5 * s - s ^ 3) * p + 5) := by
      intro R _ s p t; ring
    let AF : F45 := p45 ^ 2 + (5 - 3 * s45 ^ 2) * p45 + s45 ^ 4 - 5 * s45 ^ 2 + 4
    let BF : F45 := 2 * s45 * p45 ^ 2 + (5 * s45 - s45 ^ 3) * p45 + 5
    have hAB_zero : AF = 0 ∧ BF = 0 := by
      let τ₀ : F45 →+* ℂ := Complex.ofRealHom.comp (ιL.comp τ₁)
      rcases h_emb τ₀ with ⟨ζ₁, ζ₂, hζ₁, hζ₂, hs, hp, _, _, hdiff_lo, _⟩
      have hζ_ne : ζ₁ - ζ₂ ≠ 0 := by
        intro h0
        rw [h0, norm_zero, zero_pow (by norm_num)] at hdiff_lo
        linarith only [hdiff_lo]
      have hroot : ∀ ζ : ℂ, (polyF45 ℂ).IsRoot ζ → ζ ^ 5 - 5 * ζ ^ 3 + 4 * ζ + 5 = 0 := by
        intro ζ hζ
        simpa only [Polynomial.IsRoot.def, polyF45, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_ofNat] using hζ
      have hlin : ∀ ζ : ℂ, (polyF45 ℂ).IsRoot ζ → ζ ^ 2 - (ζ₁ + ζ₂) * ζ + ζ₁ * ζ₂ = 0 →
          τ₀ AF * ζ + τ₀ BF = 0 := by
        intro ζ hζ hq
        have hid := h_poly_id (ζ₁ + ζ₂) (ζ₁ * ζ₂) ζ
        rw [hroot ζ hζ, hq, zero_mul, zero_add] at hid
        have hA_eq : τ₀ AF = (ζ₁ * ζ₂) ^ 2 + (5 - 3 * (ζ₁ + ζ₂) ^ 2) * (ζ₁ * ζ₂) +
            (ζ₁ + ζ₂) ^ 4 - 5 * (ζ₁ + ζ₂) ^ 2 + 4 := by
          simp only [AF, map_add, map_sub, map_mul, map_pow, map_ofNat, hs, hp]
        have hB_eq : τ₀ BF = 2 * (ζ₁ + ζ₂) * (ζ₁ * ζ₂) ^ 2 +
            (5 * (ζ₁ + ζ₂) - (ζ₁ + ζ₂) ^ 3) * (ζ₁ * ζ₂) + 5 := by
          simp only [BF, map_add, map_sub, map_mul, map_pow, map_ofNat, hs, hp]
        rw [hA_eq, hB_eq]
        exact hid.symm
      have h1 := hlin ζ₁ hζ₁ (by ring)
      have h2 := hlin ζ₂ hζ₂ (by ring)
      have hsub : τ₀ AF * (ζ₁ - ζ₂) = 0 := by linear_combination h1 - h2
      have hτA : τ₀ AF = 0 := (mul_eq_zero.mp hsub).resolve_right hζ_ne
      have hτB : τ₀ BF = 0 := by rw [hτA, zero_mul, zero_add] at h1; exact h1
      exact ⟨τ₀.injective (by rw [hτA, map_zero]), τ₀.injective (by rw [hτB, map_zero])⟩
    let Q : Type := QuadraticAlgebra F45 (-p45) s45
    let η : Q := ⟨0, 1⟩
    let f_rat : ℚ →+* Q := (algebraMap F45 Q).comp (algebraMap ℚ F45)
    have hC : ∀ x : F45, algebraMap F45 Q x = ⟨x, 0⟩ := fun _ => rfl
    have hη_quad : η ^ 2 - algebraMap F45 Q s45 * η + algebraMap F45 Q p45 = 0 := by
      rw [sq, hC s45, hC p45]
      apply QuadraticAlgebra.ext
      · dsimp only [Q, η]
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul]
        change _ = (0 : F45); ring
      · dsimp only [Q, η]
        simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]
        change _ = (0 : F45); ring
    have hη_eval : Polynomial.eval₂ f_rat η (polyF45 ℚ) = 0 := by
      have hev : Polynomial.eval₂ f_rat η (polyF45 ℚ) = η ^ 5 - 5 * η ^ 3 + 4 * η + 5 := by
        simp only [polyF45, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
          Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
      rw [hev, h_poly_id (algebraMap F45 Q s45) (algebraMap F45 Q p45) η, hη_quad, zero_mul,
        zero_add]
      have hAQ : (algebraMap F45 Q p45) ^ 2 + (5 - 3 * (algebraMap F45 Q s45) ^ 2) *
          (algebraMap F45 Q p45) + (algebraMap F45 Q s45) ^ 4 -
          5 * (algebraMap F45 Q s45) ^ 2 + 4 = 0 := by
        have h1 := congrArg (algebraMap F45 Q) hAB_zero.1
        simp only [AF, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h1
        exact h1
      have hBQ : 2 * (algebraMap F45 Q s45) * (algebraMap F45 Q p45) ^ 2 +
          (5 * (algebraMap F45 Q s45) - (algebraMap F45 Q s45) ^ 3) * (algebraMap F45 Q p45) +
            5 = 0 := by
        have h1 := congrArg (algebraMap F45 Q) hAB_zero.2
        simp only [BF, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h1
        exact h1
      rw [hAQ, hBQ, zero_mul, add_zero]
    let ψ : K45 →+* Q := AdjoinRoot.lift f_rat η hη_eval
    have hψ_θ : ψ theta45 = η := AdjoinRoot.lift_root _
    let OF : Type := integralClosure ℤ F45
    let sO : OF := ⟨s45, hs_int⟩
    let pO : OF := ⟨p45, hp_int⟩
    let QO : Type := QuadraticAlgebra OF (-pO) sO
    let ηO : QO := ⟨0, 1⟩
    let jQ : QO →+* Q :=
      { toFun := fun z => ⟨(z.re : F45), (z.im : F45)⟩
        map_one' := by apply QuadraticAlgebra.ext <;> rfl
        map_mul' := fun z₁ z₂ => by
          apply QuadraticAlgebra.ext
          · dsimp only [Q, QO, OF]
            simp only [QuadraticAlgebra.re_mul, Subalgebra.coe_add, Subalgebra.coe_mul,
              Subalgebra.coe_neg, pO]
          · dsimp only [Q, QO, OF]
            simp only [QuadraticAlgebra.im_mul, Subalgebra.coe_add, Subalgebra.coe_mul, sO]
        map_zero' := by apply QuadraticAlgebra.ext <;> rfl
        map_add' := fun z₁ z₂ => by apply QuadraticAlgebra.ext <;> rfl }
    intro u β hβ heq
    have hmem_range : β ∈ (Polynomial.aeval (R := ℤ) theta45).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact hβ
    rcases hmem_range with ⟨P, hP⟩
    have hP' : Polynomial.aeval (R := ℤ) theta45 P = β := hP
    let zO : QO := Polynomial.eval₂ (Int.castRingHom QO) ηO P
    let qO : OF := QuadraticAlgebra.norm zO
    let q : F45 := (qO : F45)
    have hq_int : IsIntegral ℤ q := qO.2
    have hjzO : jQ zO = ψ β := by
      rw [← hP', Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hψ_θ]
      have hηO : jQ ηO = η := by apply QuadraticAlgebra.ext <;> rfl
      rw [hηO]
      congr 1
      exact RingHom.ext_int _ _
    have hq_norm : q = QuadraticAlgebra.norm (ψ β) := by
      rw [← hjzO]
      change ((QuadraticAlgebra.norm zO : OF) : F45) = QuadraticAlgebra.norm (jQ zO)
      dsimp only [Q, QO, OF]
      simp only [QuadraticAlgebra.norm_def,
        Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_neg, sO, pO]
      have hjre : (jQ zO).re = (zO.re : F45) := rfl
      have hjim : (jQ zO).im = (zO.im : F45) := rfl
      rw [hjre, hjim]
    have hq_sq : (u : F45) ^ 2 - (u : F45) * s45 + p45 = alpha45 r * q ^ 2 := by
      have hψ_eq := congrArg ψ heq
      simp only [map_sub, map_mul, map_pow, map_intCast, hψ_θ] at hψ_eq
      have hnorm := congrArg QuadraticAlgebra.norm hψ_eq
      simp only [map_mul, map_pow, ← hq_norm] at hnorm
      have hsub_norm : ∀ m : ℤ,
          QuadraticAlgebra.norm ((m : Q) - η) = (m : F45) ^ 2 - (m : F45) * s45 + p45 := by
        intro m
        have hmQ : (m : Q) = ⟨(m : F45), 0⟩ := by
          rw [← map_intCast (algebraMap F45 Q) m]; rfl
        rw [hmQ, QuadraticAlgebra.norm_def]
        dsimp only [Q, η]
        simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
        ring
      rw [hsub_norm u, hsub_norm r] at hnorm
      simpa only [alpha45] using hnorm
    have hq_nn : ∀ τ : F45 →+* ℝ, 0 < τ p45 - (τ s45) ^ 2 / 4 → 0 ≤ τ q := by
      intro τ hIτ
      have hq_exp : q = (zO.re : F45) ^ 2 + s45 * (zO.re : F45) * (zO.im : F45) +
          p45 * (zO.im : F45) ^ 2 := by
        change ((QuadraticAlgebra.norm zO : OF) : F45) = _
        dsimp only [QO, OF]
        simp only [QuadraticAlgebra.norm_def, Subalgebra.coe_add, Subalgebra.coe_sub,
          Subalgebra.coe_mul, Subalgebra.coe_neg, sO, pO]
        ring
      rw [hq_exp]
      simp only [map_add, map_mul, map_pow]
      have hcomp_sq : τ (zO.re : F45) ^ 2 + τ s45 * τ (zO.re : F45) * τ (zO.im : F45) +
          τ p45 * τ (zO.im : F45) ^ 2 =
          (τ (zO.re : F45) + (τ s45 / 2) * τ (zO.im : F45)) ^ 2 +
          (τ p45 - (τ s45) ^ 2 / 4) * τ (zO.im : F45) ^ 2 := by ring
      rw [hcomp_sq]
      positivity
    exact ⟨q, hq_int, hq_sq, hq_nn⟩
  have hω_sq : sqrtAlpha45 r ^ 2 = algebraMap F45 (N45 r) (alpha45 r) := by
    have hr0 : Polynomial.eval₂ (algebraMap F45 (N45 r)) (sqrtAlpha45 r)
        (Polynomial.X ^ 2 - Polynomial.C (alpha45 r)) = 0 :=
      AdjoinRoot.eval₂_root (quadPoly45 r)
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr0
    exact sub_eq_zero.mp hr0
  have hα_int : IsIntegral ℤ (alpha45 r) := by
    simpa only [alpha45] using (((h_int_F r).pow 2).sub ((h_int_F r).mul hs_int)).add hp_int
  have hω_int : IsIntegral ℤ (sqrtAlpha45 r) := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hω_sq]
    exact hα_int.map (algebraMap F45 (N45 r)).toIntAlgHom
  have h_norm_tower : ∀ (F N : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
      [Field N] [Algebra ℚ N] [Algebra F N] [IsScalarTower ℚ F N] [FiniteDimensional F N] (x : N),
      Algebra.norm ℚ (Algebra.norm F x) = Algebra.norm ℚ x := fun F N _ _ _ _ _ _ _ _ x =>
    Algebra.norm_norm (a := x)
  refine ⟨L, iFL, iNFL, φ₁, φ₂, ιL, c₀, hdegL_ge, hdegL_le, hc₀_pos, hc₀_h, ?_⟩
  intro u hu β hβ heq
  rcases h_s3 u β hβ heq with ⟨q, hq_int, hq_sq, hq_nn⟩
  let lam_val : N45 r :=
    algebraMap F45 (N45 r) (2 * (u : F45) - s45) +
    algebraMap F45 (N45 r) (2 * q) * sqrtAlpha45 r
  have hlam_int : IsIntegral ℤ lam_val := by
    have h2F : IsIntegral ℤ (2 : F45) := by simpa using h_int_F 2
    have h1 : IsIntegral ℤ (2 * (u : F45) - s45) := (h2F.mul (h_int_F u)).sub hs_int
    have h2 : IsIntegral ℤ (2 * q) := h2F.mul hq_int
    exact (h1.map (algebraMap F45 (N45 r)).toIntAlgHom).add
      ((h2.map (algebraMap F45 (N45 r)).toIntAlgHom).mul hω_int)
  let lam : NumberField.RingOfIntegers (N45 r) := ⟨lam_val, hlam_int⟩
  have hlam_prod : lam_val * ι lam_val = algebraMap F45 (N45 r) delta45 := by
    have hι_lam : ι lam_val =
        algebraMap F45 (N45 r) (2 * (u : F45) - s45) -
        algebraMap F45 (N45 r) (2 * q) * sqrtAlpha45 r := by
      simp only [lam_val, map_add, map_mul, AlgEquiv.commutes, hι_root, mul_neg]
      ring
    rw [hι_lam]
    calc lam_val * (algebraMap F45 (N45 r) (2 * (u : F45) - s45) -
            algebraMap F45 (N45 r) (2 * q) * sqrtAlpha45 r)
        = (algebraMap F45 (N45 r) (2 * (u : F45) - s45)) ^ 2 -
          (algebraMap F45 (N45 r) (2 * q)) ^ 2 * (sqrtAlpha45 r) ^ 2 := by
            simp only [lam_val]; ring
      _ = algebraMap F45 (N45 r) ((2 * (u : F45) - s45) ^ 2 - 4 * (alpha45 r * q ^ 2)) := by
            rw [hω_sq]; simp only [map_sub, map_pow, map_mul, map_ofNat]; ring
      _ = algebraMap F45 (N45 r) delta45 := by
            rw [← hq_sq]; congr 1; simp only [delta45]; ring
  have hnorm_F : Algebra.norm F45 lam_val = delta45 := by
    apply (algebraMap F45 (N45 r)).injective
    rw [hι_norm lam_val, hlam_prod]
  have hnorm_Q : Algebra.norm ℚ lam_val = 848569 := by
    have : IsScalarTower ℚ F45 (N45 r) :=
      IsScalarTower.of_algebraMap_eq fun x => by
        change algebraMap ℚ (N45 r) x = algebraMap F45 (N45 r) (algebraMap ℚ F45 x)
        rw [← Rat.cast_id x, map_ratCast, map_ratCast, map_ratCast]
    have : FiniteDimensional ℚ F45 := Module.finite_of_finrank_pos (by omega)
    have hQ_ne : quadPoly45 r ≠ 0 := by
      intro h0
      have hdeg : (quadPoly45 r).natDegree = 2 := by simp only [quadPoly45]; compute_degree!
      rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    have : FiniteDimensional F45 (N45 r) := (AdjoinRoot.powerBasis hQ_ne).finite
    rw [← h_norm_tower F45 (N45 r) lam_val, hnorm_F, hδ_norm]
  have hlam_norm_abs : |Algebra.norm ℚ (lam : N45 r)| = 848569 := by
    change |Algebra.norm ℚ lam_val| = 848569
    rw [hnorm_Q]; norm_num
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hval0 : lam_val = 0 := congrArg Subtype.val h0
    rw [hval0, Algebra.norm_zero] at hnorm_Q
    norm_num at hnorm_Q
  have h_eval_lam : ∀ (τ : F45 →+* L) (φ : N45 r →+* L) (s p I : ℝ),
      (∀ x : F45, φ (algebraMap F45 (N45 r) x) = τ x) →
      ιL (τ s45) = s → ιL (τ p45) = p → I = p - s ^ 2 / 4 → 0 < I →
      0 < ιL (φ (sqrtAlpha45 r)) →
      ιL (φ lam_val) = 2 * (((u : ℝ) - s / 2) + Real.sqrt (((u : ℝ) - s / 2) ^ 2 + I)) := by
    intro τ φ s p I hφ_of hs hp hI hI_pos hw_pos
    have hq_ge : 0 ≤ ιL (τ q) := by
      have hpos : 0 < (ιL.comp τ) p45 - ((ιL.comp τ) s45) ^ 2 / 4 := by
        simp only [RingHom.comp_apply, hs, hp]; linarith only [hI, hI_pos]
      exact hq_nn (ιL.comp τ) hpos
    set t : ℝ := ιL (τ q) * ιL (φ (sqrtAlpha45 r))
    have ht_nn : 0 ≤ t := mul_nonneg hq_ge hw_pos.le
    have ht_sq : t ^ 2 = ((u : ℝ) - s / 2) ^ 2 + I := by
      have h1 : t ^ 2 = ιL (τ (alpha45 r * q ^ 2)) := by
        have hw2 : ιL (φ (sqrtAlpha45 r)) ^ 2 = ιL (τ (alpha45 r)) := by
          rw [← map_pow, ← map_pow, hω_sq, hφ_of]
        dsimp only [t]
        rw [mul_pow, hw2, map_mul, map_pow, map_mul, map_pow, mul_comm]
      rw [h1, ← hq_sq]
      simp only [map_add, map_sub, map_mul, map_pow, map_intCast, hs, hp, hI]
      ring
    have ht_eq : t = Real.sqrt (((u : ℝ) - s / 2) ^ 2 + I) :=
      ((Real.sqrt_eq_iff_eq_sq (by positivity) ht_nn).mpr ht_sq.symm).symm
    simp only [lam_val, map_add, map_mul, hφ_of, map_sub, map_ofNat, map_intCast, hs]
    rw [mul_assoc]
    change 2 * (u : ℝ) - s + 2 * t = _
    rw [ht_eq]; ring
  have hlam1_eq : ιL (φ₁ lam_val) =
      2 * (((u : ℝ) - s₁ / 2) + Real.sqrt (((u : ℝ) - s₁ / 2) ^ 2 + I₁)) :=
    h_eval_lam τ₁ φ₁ s₁ p₁ I₁ hφ₁_of hτ₁_s hτ₁_p rfl hI₁_pos hφ₁_w_pos
  have hlam2_eq : ιL (φ₂ lam_val) =
      2 * (((u : ℝ) - s₂ / 2) + Real.sqrt (((u : ℝ) - s₂ / 2) ^ 2 + I₂)) :=
    h_eval_lam τ₂ φ₂ s₂ p₂ I₂ hφ₂_of hτ₂_s hτ₂_p rfl hI₂_pos hφ₂_w_pos
  have hu_real : (10 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  rcases h_real_gap (u : ℝ) hu_real with ⟨hL1_pos, hL2_pos, hgap_pos, hgap_lt⟩
  have hlam1_pos : 0 < ιL (φ₁ (lam : N45 r)) := by
    change 0 < ιL (φ₁ lam_val); rw [hlam1_eq]; exact hL1_pos
  have hlam2_pos : 0 < ιL (φ₂ (lam : N45 r)) := by
    change 0 < ιL (φ₂ lam_val); rw [hlam2_eq]; exact hL2_pos
  have hgap_pos' : 0 < 2 * Real.log (ιL (φ₂ (lam : N45 r)) / ιL (φ₁ (lam : N45 r))) := by
    change 0 < 2 * Real.log (ιL (φ₂ lam_val) / ιL (φ₁ lam_val))
    rw [hlam1_eq, hlam2_eq]; exact hgap_pos
  have hgap_lt' : 2 * Real.log (ιL (φ₂ (lam : N45 r)) / ιL (φ₁ (lam : N45 r))) < 6 / (u : ℝ) := by
    change 2 * Real.log (ιL (φ₂ lam_val) / ιL (φ₁ lam_val)) < 6 / (u : ℝ)
    rw [hlam1_eq, hlam2_eq]; exact hgap_lt
  have hratio : ιL (c₀ * (φ₂ ((lam : N45 r) / ι (lam : N45 r)) /
      φ₁ ((lam : N45 r) / ι (lam : N45 r)))) =
      (ιL (φ₂ (lam : N45 r)) / ιL (φ₁ (lam : N45 r))) ^ 2 := by
    change ιL (c₀ * (φ₂ (lam_val / ι lam_val) / φ₁ (lam_val / ι lam_val))) =
      (ιL (φ₂ lam_val) / ιL (φ₁ lam_val)) ^ 2
    have hprod1 : φ₁ lam_val * φ₁ (ι lam_val) = τ₁ delta45 := by
      rw [← map_mul, hlam_prod, hφ₁_of]
    have hprod2 : φ₂ lam_val * φ₂ (ι lam_val) = τ₂ delta45 := by
      rw [← map_mul, hlam_prod, hφ₂_of]
    have hφ1_ne : φ₁ lam_val ≠ 0 := fun h0 => by
      have := hlam1_pos; change 0 < ιL (φ₁ lam_val) at this; rw [h0, map_zero] at this;
        exact lt_irrefl 0 this
    have hφ2_ne : φ₂ lam_val ≠ 0 := fun h0 => by
      have := hlam2_pos; change 0 < ιL (φ₂ lam_val) at this; rw [h0, map_zero] at this;
        exact lt_irrefl 0 this
    have hφι1_ne : φ₁ (ι lam_val) ≠ 0 := fun h0 => hτ₁_δ_ne (by rw [← hprod1, h0, mul_zero])
    have hφι2_ne : φ₂ (ι lam_val) ≠ 0 := fun h0 => hτ₂_δ_ne (by rw [← hprod2, h0, mul_zero])
    have hL_eq : c₀ * (φ₂ (lam_val / ι lam_val) / φ₁ (lam_val / ι lam_val)) =
        (φ₂ lam_val / φ₁ lam_val) ^ 2 := by
      simp only [c₀, map_div₀]
      field_simp [hτ₁_δ_ne, hφ1_ne, hφ2_ne, hφι1_ne, hφι2_ne]
      rw [← hprod1, ← hprod2]
      ring
    rw [hL_eq, map_pow, map_div₀]
  have hlam_emb : ∀ σ : N45 r →+* ℂ, |Real.log ‖σ (lam : N45 r)‖| ≤ Real.log (u : ℝ) + 3 := by
    intro σ
    let τ : F45 →+* ℂ := σ.comp (algebraMap F45 (N45 r))
    rcases h_emb τ with ⟨ζ₁, ζ₂, _, _, hs, hp, hζ₁, hζ₂, hdiff_lo, _⟩
    let w : ℂ := σ (algebraMap F45 (N45 r) q * sqrtAlpha45 r)
    have hσ_lam : σ (lam : N45 r) = (2 * (((u : ℝ) : ℂ)) - (ζ₁ + ζ₂)) + 2 * w := by
      change σ lam_val = _
      simp only [lam_val, map_add, map_mul, map_sub, map_ofNat, map_intCast, Complex.ofReal_intCast]
      have hs' : σ (algebraMap F45 (N45 r) s45) = ζ₁ + ζ₂ := hs
      rw [hs']
      simp only [w, map_mul]
      ring
    have hw_sq : w ^ 2 = (((u : ℝ) : ℂ) - ζ₁) * (((u : ℝ) : ℂ) - ζ₂) := by
      have h1 : w ^ 2 = τ (alpha45 r * q ^ 2) := by
        simp only [w, mul_pow, map_mul, τ, RingHom.comp_apply, map_pow]
        rw [← map_pow σ (sqrtAlpha45 r) 2, hω_sq]
        ring
      rw [h1, ← hq_sq]
      simp only [map_add, map_sub, map_mul, map_pow, map_intCast, Complex.ofReal_intCast, hs, hp]
      ring
    rw [hσ_lam]
    exact h_cplx_log (u : ℝ) hu_real ζ₁ ζ₂ w hζ₁ hζ₂ hdiff_lo hw_sq
  exact ⟨lam, hlam_ne, hlam_norm_abs, hlam1_pos, hlam2_pos, hratio, hgap_pos', hgap_lt', hlam_emb⟩

end SingmastersConjecture
