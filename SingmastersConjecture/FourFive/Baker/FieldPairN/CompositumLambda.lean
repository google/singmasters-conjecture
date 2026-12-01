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
public import SingmastersConjecture.FourFive.Baker.Common
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported compositum construction and linear-form bounds require >200k heartbeats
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
  set p₁ := Polynomial.aeval s₁ p45Poly; set p₂ := Polynomial.aeval s₂ p45Poly
  set I₁ := p₁ - s₁ ^ 2 / 4; set I₂ := p₂ - s₂ ^ 2 / 4
  have hI₁_pos : 0 < I₁ := lt_trans (by norm_num) hI₁_lo
  have hI₂_pos : 0 < I₂ := lt_trans (by norm_num) hI₂_lo
  have h_eval_p45 {K : Type} [Field K] [Algebra ℚ K] (ιK : K →+* ℝ) (x : K) :
      ιK (Polynomial.aeval x p45Poly) = Polynomial.aeval (ιK x) p45Poly := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    exact congrArg (fun f => Polynomial.eval₂ f (ιK x) p45Poly) (RingHom.ext_rat _ _)
  have h_real_gap (u : ℝ) (hu : 10 ≤ u) :
      let L₁ : ℝ := 2 * ((u - s₁ / 2) + Real.sqrt ((u - s₁ / 2) ^ 2 + I₁))
      let L₂ : ℝ := 2 * ((u - s₂ / 2) + Real.sqrt ((u - s₂ / 2) ^ 2 + I₂))
      0 < L₁ ∧ 0 < L₂ ∧ 0 < 2 * Real.log (L₂ / L₁) ∧ 2 * Real.log (L₂ / L₁) < 6 / u := by
    intro L₁ L₂; set A₁ : ℝ := u - s₁ / 2; set A₂ : ℝ := u - s₂ / 2
    have hA₁_pos : 0 < A₁ := by dsimp [A₁]; linarith only [hu, hs₁_hi]
    have hA₂_gt10 : 10 < A₂ := by dsimp [A₂]; linarith only [hu, hs₂_hi]
    have hA₁_lt_A₂ : A₁ < A₂ := by dsimp [A₁, A₂]; linarith only [hs₁_lo, hs₂_hi]
    have hsq1 : A₁ < Real.sqrt (A₁ ^ 2 + I₁) := (Real.sqrt_sq hA₁_pos.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg A₁) (by linarith only [hI₁_pos]))
    have h4A₁ : 4 * A₁ < L₁ := by dsimp [L₁]; change _ < 2 * (A₁ + _); linarith only [hsq1]
    have hL₁_lb : 3328 / 1000 * u < L₁ := by
      have h4 := h4A₁; dsimp [A₁] at h4; linarith only [h4, hu, hs₁_hi]
    have hL₁_pos : 0 < L₁ := lt_trans (by positivity) hL₁_lb
    have hL₁_lt_L₂ : L₁ < L₂ := by
      have hsq12 := Real.sqrt_lt_sqrt (by positivity)
        (by nlinarith only [hA₁_pos, hA₁_lt_A₂, hI₁_hi, hI₂_lo] : A₁ ^ 2 + I₁ < A₂ ^ 2 + I₂)
      dsimp [L₁, L₂]; change 2 * (A₁ + _) < 2 * (A₂ + _); linarith only [hA₁_lt_A₂, hsq12]
    have hsq2_ub : Real.sqrt (A₂ ^ 2 + I₂) < A₂ + I₂ / (2 * A₂) := by
      rw [Real.sqrt_lt' (by positivity), show (A₂ + I₂ / (2 * A₂)) ^ 2 =
        A₂ ^ 2 + I₂ + I₂ ^ 2 / (4 * A₂ ^ 2) by field_simp [hA₂_gt10.ne']; ring]
      linarith only [show 0 < I₂ ^ 2 / (4 * A₂ ^ 2) by positivity]
    have hL₂_ub : L₂ < 4 * A₂ + 5 / 100 := by
      have hI₂_div : I₂ / A₂ < 5 / 100 :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith only [hI₂_hi, hA₂_gt10])
      dsimp [L₂]; change 2 * (A₂ + _) < _; linarith only [hsq2_ub, hI₂_div,
        show 2 * (I₂ / (2 * A₂)) = I₂ / A₂ by field_simp [hA₂_gt10.ne']]
    have hu_pos : 0 < u := by linarith only [hu]
    have hdiff_ub : L₂ - L₁ < 9184 / 1000 := by
      have h4 := h4A₁; have h2 := hL₂_ub; dsimp [A₁] at h4; dsimp [A₂] at h2
      linarith only [h2, h4, hs₁_hi, hs₂_lo]
    have hstep1 : 2 * (L₂ - L₁) / L₁ < 2 * (9184 / 1000 : ℝ) / (3328 / 1000 * u) :=
      (div_lt_div_iff₀ hL₁_pos (by positivity)).mpr
        (by nlinarith only [hL₁_lb, hdiff_ub, hL₁_lt_L₂, hu_pos])
    refine ⟨hL₁_pos, lt_trans hL₁_pos hL₁_lt_L₂,
      by linarith only [Real.log_pos ((one_lt_div hL₁_pos).mpr hL₁_lt_L₂)], ?_⟩
    linarith only [Real.log_le_sub_one_of_pos (div_pos (lt_trans hL₁_pos hL₁_lt_L₂) hL₁_pos),
      show 2 * (L₂ / L₁ - 1) = 2 * (L₂ - L₁) / L₁ by field_simp [hL₁_pos.ne'], hstep1,
      (div_lt_div_iff₀ (by positivity) hu_pos).mpr (by linarith only [hu_pos] :
        2 * (9184 / 1000 : ℝ) * u < 6 * (3328 / 1000 * u))]
  have h_cplx_log (u : ℝ) (hu : 10 ≤ u) (ζ₁ ζ₂ w : ℂ) (hζ₁ : ‖ζ₁‖ < (216 : ℝ) / 100)
      (hζ₂ : ‖ζ₂‖ < (216 : ℝ) / 100) (hdiff : (1 : ℝ) / 4 < ‖ζ₁ - ζ₂‖ ^ 2)
      (hw_sq : w ^ 2 = ((u : ℂ) - ζ₁) * ((u : ℂ) - ζ₂)) :
      |Real.log ‖(2 * (u : ℂ) - (ζ₁ + ζ₂)) + 2 * w‖| ≤ Real.log u + 3 := by
    set z₁ := (2 * (u : ℂ) - (ζ₁ + ζ₂)) + 2 * w; set z₂ := (2 * (u : ℂ) - (ζ₁ + ζ₂)) - 2 * w
    have hu_pos : 0 < u := by linarith only [hu]
    have hnorm_u : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
    have hd_ub (ζ : ℂ) (hζ : ‖ζ‖ < 216 / 100) : ‖(u : ℂ) - ζ‖ < u + 216 / 100 := by
      linarith only [norm_sub_le (u : ℂ) ζ, hnorm_u, hζ]
    have hw_ub : ‖w‖ < u + 216 / 100 := by
      have hsq : ‖w‖ ^ 2 < (u + 216 / 100) ^ 2 := by
        rw [← norm_pow, hw_sq, norm_mul]; nlinarith only [hd_ub ζ₁ hζ₁, hd_ub ζ₂ hζ₂,
          norm_nonneg ((u : ℂ) - ζ₁), norm_nonneg ((u : ℂ) - ζ₂), hu_pos]
      nlinarith only [hsq, norm_nonneg w, hu_pos]
    have hbase : ‖2 * (u : ℂ) - (ζ₁ + ζ₂)‖ < 2 * u + 432 / 100 := by
      have h3 : ‖2 * (u : ℂ)‖ = 2 * u := by rw [norm_mul, Complex.norm_ofNat, hnorm_u]
      linarith only [norm_sub_le (2 * (u : ℂ)) (ζ₁ + ζ₂), norm_add_le ζ₁ ζ₂, h3, hζ₁, hζ₂]
    have h2w : ‖2 * w‖ = 2 * ‖w‖ := by rw [norm_mul, Complex.norm_ofNat]
    have hz₁_ub : ‖z₁‖ < 5 * u := by linarith only [norm_add_le (2 * (u : ℂ) - (ζ₁ + ζ₂)) (2 * w),
      hbase, h2w, hw_ub, hu]
    have hz₂_ub : ‖z₂‖ < 5 * u := by linarith only [norm_sub_le (2 * (u : ℂ) - (ζ₁ + ζ₂)) (2 * w),
      hbase, h2w, hw_ub, hu]
    have hnorm_prod : ‖z₁‖ * ‖z₂‖ = ‖ζ₁ - ζ₂‖ ^ 2 := by
      rw [← norm_mul, show z₁ * z₂ = (ζ₁ - ζ₂) ^ 2 by
        dsimp only [z₁, z₂]; linear_combination -4 * hw_sq, norm_pow]
    have hz₁_pos : 0 < ‖z₁‖ := by_contra fun hle => by
      push Not at hle; rw [le_antisymm hle (norm_nonneg z₁), zero_mul] at hnorm_prod
      linarith only [hnorm_prod, hdiff]
    have hexp3 : (20 : ℝ) < Real.exp 3 :=
      (by norm_num : (20 : ℝ) < ((2718 : ℝ) / 1000) ^ (3 : ℕ)).trans <| (pow_lt_pow_left₀
        (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num)
    rw [abs_le]; constructor
    · have h1 : Real.exp (-3) / u < 1 / (20 * u) := by
        rw [Real.exp_neg, ← one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hexp3, hu_pos]
      have hz₁_lb : 1 / (20 * u) < ‖z₁‖ := by
        rw [div_lt_iff₀ (by positivity)]
        linarith only [mul_lt_mul_of_pos_left hz₂_ub hz₁_pos, hnorm_prod, hdiff]
      have hlog := Real.log_le_log (by positivity) (lt_trans h1 hz₁_lb).le
      rw [Real.log_div (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp] at hlog; linarith only [hlog]
    · have hlog := Real.log_le_log hz₁_pos
        (by nlinarith only [hexp3, hz₁_ub, hu_pos] : ‖z₁‖ ≤ Real.exp 3 * u)
      rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp] at hlog; linarith only [hlog]
  have h_s1 : ∃ (L : Type) (iFL : Field L) (iNFL : NumberField L)
      (τ₁ τ₂ : F45 →+* L) (φ₁ φ₂ : N45 r →+* L) (ιL : L →+* ℝ),
      let := iFL; let := iNFL; 20 ≤ Module.finrank ℚ L ∧ Module.finrank ℚ L ≤ 120 ∧
      (∀ x : F45, φ₁ (algebraMap F45 (N45 r) x) = τ₁ x) ∧
      (∀ x : F45, φ₂ (algebraMap F45 (N45 r) x) = τ₂ x) ∧
      ιL (τ₁ s45) = s₁ ∧ ιL (τ₂ s45) = s₂ ∧ ιL (τ₁ p45) = p₁ ∧ ιL (τ₂ p45) = p₂ ∧
      0 < ιL (φ₁ (sqrtAlpha45 r)) ∧ 0 < ιL (φ₂ (sqrtAlpha45 r)) := by
    have hstep (K : Type) [Field K] [NumberField K] (ιK : K →+* ℝ) (x : ℝ)
        (p : Polynomial K) (hp : p.Monic) (hpx : Polynomial.eval₂ ιK x p = 0) :
        ∃ (K' : Type) (iF : Field K') (iNF : NumberField K') (j : K →+* K') (ιK' : K' →+* ℝ)
          (x' : K'), let := iF; let := iNF; Module.finrank ℚ K' ≤ Module.finrank ℚ K * p.natDegree ∧
          ιK'.comp j = ιK ∧ ιK' x' = x := by
      let : Algebra K ℝ := ιK.toAlgebra; have : IsScalarTower ℚ K ℝ := IsScalarTower.rat
      have hx : IsIntegral K x := ⟨p, hp, hpx⟩
      let K' : IntermediateField K ℝ := IntermediateField.adjoin K {x}
      have : FiniteDimensional K ↥K' := IntermediateField.adjoin.finiteDimensional hx
      have : FiniteDimensional ℚ ↥K' := Module.Finite.trans K ↥K'
      have : CharZero ↥K' := charZero_of_injective_algebraMap (algebraMap ℚ ↥K').injective
      refine ⟨↥K', inferInstance, NumberField.mk, algebraMap K ↥K', K'.val.toRingHom,
        ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩, ?_,
        RingHom.ext fun y => K'.val.commutes y, rfl⟩
      rw [← Module.finrank_mul_finrank ℚ K ↥K', IntermediateField.adjoin.finrank hx]
      exact Nat.mul_le_mul_left _ (Polynomial.natDegree_le_of_dvd
        (minpoly.dvd K x (by rw [Polynomial.aeval_def]; exact hpx)) hp.ne_zero)
    have hstep_sq (K : Type) [Field K] [NumberField K] (ιK : K →+* ℝ) (sK pK : K) (w : ℝ)
        (hs : ιK sK = (ιK sK)) (hwsq : w ^ 2 = (r : ℝ) ^ 2 - (r : ℝ) * ιK sK + ιK pK) :
        ∃ (K' : Type) (iF : Field K') (iNF : NumberField K') (j : K →+* K') (ιK' : K' →+* ℝ)
          (w' : K'), let := iF; let := iNF
          Module.finrank ℚ K' ≤ Module.finrank ℚ K * 2 ∧ ιK'.comp j = ιK ∧ ιK' w' = w := by
      have _ := hs
      rcases hstep K ιK w (Polynomial.X ^ 2 - Polynomial.C ((r : K) ^ 2 - (r : K) * sK + pK))
        (Polynomial.monic_X_pow_sub_C _ (by norm_num)) (by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
          simp only [map_add, map_sub, map_mul, map_pow, map_intCast]; rw [hwsq, sub_self]) with
        ⟨K', iF, iNF, j, ιK', w', hdeg, hcomp, hw'⟩
      let := iF; let := iNF; rw [Polynomial.natDegree_X_pow_sub_C] at hdeg
      exact ⟨K', iF, iNF, j, ιK', w', hdeg, hcomp, hw'⟩
    have hmapGs : (polyGs45 ℚ).map (algebraMap ℚ ℝ) = polyGs45 ℝ := polyGs45_map _
    rcases hstep ℚ (algebraMap ℚ ℝ) s₁ (polyGs45 ℚ) (polyGs45_monic ℚ)
        (by rw [← Polynomial.eval_map, hmapGs]; exact hs₁_root) with
      ⟨F₁, iFF₁, iNFF₁, _, ι₁, s₁', hdegF₁, _, hs₁'_eq⟩
    let := iFF₁; let := iNFF₁; rw [Module.finrank_self, polyGs45_natDegree ℚ, one_mul] at hdegF₁
    let p₁' : F₁ := Polynomial.aeval s₁' p45Poly
    have hp₁'_eq : ι₁ p₁' = p₁ := by simpa [p₁', p₁, hs₁'_eq] using h_eval_p45 ι₁ s₁'
    let q₂low : Polynomial F₁ := Polynomial.C (2 * s₁') * Polynomial.X ^ 2 +
      Polynomial.C (2 * s₁' ^ 2 - p₁' - 5) * Polynomial.X + Polynomial.C (s₁' * p₁')
    let q₂ : Polynomial F₁ := Polynomial.X ^ 3 + q₂low
    have hq₂low_deg : q₂low.natDegree < (Polynomial.X ^ 3 : Polynomial F₁).natDegree := by
      simp only [q₂low]; compute_degree!
    have hq₂_deg : q₂.natDegree = 3 := by
      rw [show q₂ = Polynomial.X ^ 3 + q₂low from rfl,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hq₂low_deg, Polynomial.natDegree_X_pow]
    rcases hstep F₁ ι₁ s₂ q₂ ((Polynomial.monic_X_pow 3).add_of_left
        (Polynomial.degree_lt_degree hq₂low_deg)) (by
          dsimp only [q₂, q₂low]; simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
            Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
          simp only [map_mul, map_sub, map_pow, map_ofNat, hs₁'_eq, hp₁'_eq]
          linear_combination hcubic) with
      ⟨E, iFE, iNFE, j₂, ι₂, s₂', hdegE, hι₂_comp, hs₂'_eq⟩
    let := iFE; let := iNFE; rw [hq₂_deg] at hdegE
    have hα_pos (s p I : ℝ) (_ : 0 < I) (hI : I = p - s ^ 2 / 4) :
        0 < (r : ℝ) ^ 2 - (r : ℝ) * s + p := by
      rw [show (r : ℝ) ^ 2 - (r : ℝ) * s + p = ((r : ℝ) - s / 2) ^ 2 + I by rw [hI]; ring]
      positivity
    have hα₁_pos := hα_pos s₁ p₁ I₁ hI₁_pos rfl; have hα₂_pos := hα_pos s₂ p₂ I₂ hI₂_pos rfl
    set w₁ := Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ) * s₁ + p₁)
    set w₂ := Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ) * s₂ + p₂)
    have hw₁_sq : w₁ ^ 2 = (r : ℝ) ^ 2 - (r : ℝ) * s₁ + p₁ := Real.sq_sqrt hα₁_pos.le
    have hw₂_sq : w₂ ^ 2 = (r : ℝ) ^ 2 - (r : ℝ) * s₂ + p₂ := Real.sq_sqrt hα₂_pos.le
    let s₁E := j₂ s₁'; let p₁E := j₂ p₁'
    have hs₁E_eq : ι₂ s₁E = s₁ := by rw [← RingHom.comp_apply, hι₂_comp, hs₁'_eq]
    have hp₁E_eq : ι₂ p₁E = p₁ := by rw [← RingHom.comp_apply, hι₂_comp, hp₁'_eq]
    rcases hstep_sq E ι₂ s₁E p₁E w₁ rfl (by rw [hs₁E_eq, hp₁E_eq, hw₁_sq]) with
      ⟨E₁, iFE₁, iNFE₁, j₃, ι₃, w₁', hdegE₁, hι₃_comp, hw₁'_eq⟩
    let := iFE₁; let := iNFE₁; let s₂E₁ := j₃ s₂'
    have hs₂E₁_eq : ι₃ s₂E₁ = s₂ := by rw [← RingHom.comp_apply, hι₃_comp, hs₂'_eq]
    let p₂E₁ : E₁ := Polynomial.aeval s₂E₁ p45Poly
    have hp₂E₁_eq : ι₃ p₂E₁ = p₂ := by simpa [p₂E₁, p₂, hs₂E₁_eq] using h_eval_p45 ι₃ s₂E₁
    rcases hstep_sq E₁ ι₃ s₂E₁ p₂E₁ w₂ rfl (by rw [hs₂E₁_eq, hp₂E₁_eq, hw₂_sq]) with
      ⟨L, iFL, iNFL, j₄, ιL, w₂', hdegL, hιL_comp, hw₂'_eq⟩
    let := iFL; let := iNFL; let s₁L := j₄ (j₃ s₁E); let s₂L := j₄ s₂E₁; let w₁L := j₄ w₁'
    have hs₁L : ιL s₁L = s₁ := by
      rw [← RingHom.comp_apply, hιL_comp, ← RingHom.comp_apply, hι₃_comp, hs₁E_eq]
    have hs₂L : ιL s₂L = s₂ := by rw [← RingHom.comp_apply, hιL_comp, hs₂E₁_eq]
    have hw₁L : ιL w₁L = w₁ := by rw [← RingHom.comp_apply, hιL_comp, hw₁'_eq]
    have hGs_eval_L (sL : L) (s : ℝ) (hsL : ιL sL = s) (hrt : (polyGs45 ℝ).IsRoot s) :
        Polynomial.eval₂ (algebraMap ℚ L) sL (polyGs45 ℚ) = 0 := ιL.injective <| by
      rw [map_zero, Polynomial.hom_eval₂, hsL,
        RingHom.ext_rat (ιL.comp (algebraMap ℚ L)) (algebraMap ℚ ℝ), ← Polynomial.eval_map, hmapGs]
      exact hrt
    let τ₁ : F45 →+* L := AdjoinRoot.lift (algebraMap ℚ L) s₁L (hGs_eval_L s₁L s₁ hs₁L hs₁_root)
    let τ₂ : F45 →+* L := AdjoinRoot.lift (algebraMap ℚ L) s₂L (hGs_eval_L s₂L s₂ hs₂L hs₂_root)
    have hτ₁_s : ιL (τ₁ s45) = s₁ := by rw [show τ₁ s45 = s₁L from AdjoinRoot.lift_root _, hs₁L]
    have hτ₂_s : ιL (τ₂ s45) = s₂ := by rw [show τ₂ s45 = s₂L from AdjoinRoot.lift_root _, hs₂L]
    have hτp (τ : F45 →+* L) (s : ℝ) (hs : ιL (τ s45) = s) :
        ιL (τ p45) = Polynomial.aeval s p45Poly := by
      change (ιL.comp τ) (Polynomial.aeval s45 p45Poly) = _
      rw [h_eval_p45 (ιL.comp τ) s45, RingHom.comp_apply, hs]
    have hτ₁_p : ιL (τ₁ p45) = p₁ := hτp τ₁ s₁ hτ₁_s
    have hτ₂_p : ιL (τ₂ p45) = p₂ := hτp τ₂ s₂ hτ₂_s
    have hQ_eval_L (τ : F45 →+* L) (wL : L) (s p w : ℝ) (hs : ιL (τ s45) = s)
        (hp : ιL (τ p45) = p) (hw : ιL wL = w) (hwsq : w ^ 2 = (r : ℝ) ^ 2 - (r : ℝ) * s + p) :
        Polynomial.eval₂ τ wL (quadPoly45 r) = 0 := ιL.injective <| by
      dsimp only [quadPoly45, alpha45]; rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C]
      simp only [map_zero, map_sub, map_add, map_mul, map_pow, map_intCast, hw, hs, hp]
      linarith only [hwsq]
    let φ₁ : N45 r →+* L := AdjoinRoot.lift τ₁ w₁L
      (hQ_eval_L τ₁ w₁L s₁ p₁ w₁ hτ₁_s hτ₁_p hw₁L hw₁_sq)
    let φ₂ : N45 r →+* L := AdjoinRoot.lift τ₂ w₂'
      (hQ_eval_L τ₂ w₂' s₂ p₂ w₂ hτ₂_s hτ₂_p hw₂'_eq hw₂_sq)
    have hdegL_ge : 20 ≤ Module.finrank ℚ L := by
      let : Algebra (N45 r) L := φ₁.toAlgebra
      have : IsScalarTower ℚ (N45 r) L := IsScalarTower.of_algebraMap_eq fun q => by
        change algebraMap ℚ L q = φ₁ (algebraMap ℚ (N45 r) q); simp [eq_ratCast]
      have : FiniteDimensional (N45 r) L := Module.Finite.of_restrictScalars_finite ℚ (N45 r) L
      have := Module.finrank_mul_finrank ℚ (N45 r) L
      have := Module.finrank_pos (R := N45 r) (M := L)
      nlinarith
    exact ⟨L, iFL, iNFL, τ₁, τ₂, φ₁, φ₂, ιL, hdegL_ge, by omega,
      fun _ => AdjoinRoot.lift_of _, fun _ => AdjoinRoot.lift_of _, hτ₁_s, hτ₂_s, hτ₁_p, hτ₂_p,
      (by rw [show φ₁ (sqrtAlpha45 r) = w₁L from AdjoinRoot.lift_root _, hw₁L]
          exact Real.sqrt_pos.mpr hα₁_pos),
      (by rw [show φ₂ (sqrtAlpha45 r) = w₂' from AdjoinRoot.lift_root _, hw₂'_eq]
          exact Real.sqrt_pos.mpr hα₂_pos)⟩
  rcases h_s1 with ⟨L, iFL, iNFL, τ₁, τ₂, φ₁, φ₂, ιL, hdegL_ge, hdegL_le,
    hφ₁_of, hφ₂_of, hτ₁_s, hτ₂_s, hτ₁_p, hτ₂_p, hφ₁_w_pos, hφ₂_w_pos⟩
  let := iFL; let := iNFL
  have hτ₁_δ : ιL (τ₁ delta45) = -4 * I₁ := by
    simp only [delta45, map_sub, map_pow, map_mul, map_ofNat, hτ₁_s, hτ₁_p, I₁]; ring
  have hτ₂_δ : ιL (τ₂ delta45) = -4 * I₂ := by
    simp only [delta45, map_sub, map_pow, map_mul, map_ofNat, hτ₂_s, hτ₂_p, I₂]; ring
  have hτ₁_δ_ne : τ₁ delta45 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hτ₁_δ; linarith only [hτ₁_δ, hI₁_pos]
  let c₀ : L := τ₂ delta45 / τ₁ delta45
  have hc₀_pos : 0 < ιL c₀ := by
    simp only [c₀, map_div₀, hτ₁_δ, hτ₂_δ,
      show (-4 * I₂) / (-4 * I₁) = I₂ / I₁ by field_simp [hI₁_pos.ne']]
    exact div_pos hI₂_pos hI₁_pos
  have h_int_F : ∀ m : ℤ, IsIntegral ℤ (m : F45) := fun m => by
    simpa only [eq_intCast] using isIntegral_algebraMap (R := ℤ) (A := F45) (x := m)
  have hδ_int : IsIntegral ℤ delta45 := by
    simpa only [delta45, Int.cast_ofNat] using (hs_int.pow 2).sub ((h_int_F 4).mul hp_int)
  have hc₀_h : absLogHeight c₀ ≤ 6 := by
    have hτ_bnd (τ : F45 →+* L) (σ : L →+* ℂ) : ‖σ (τ delta45)‖ ≤ 20 := by
      rcases h_emb (σ.comp τ) with ⟨ζ₁, ζ₂, _, _, hs, hp, _, _, _, hdiff_hi⟩
      rw [show σ (τ delta45) = (ζ₁ - ζ₂) ^ 2 by
        change (σ.comp τ) (s45 ^ 2 - 4 * p45) = _
        simp only [map_sub, map_pow, map_mul, map_ofNat, hs, hp]; ring, norm_pow]; exact hdiff_hi.le
    exact (absLogHeight_div_le_of_emb_le (τ₂ delta45) (τ₁ delta45) hτ₁_δ_ne
      (hδ_int.map τ₂.toIntAlgHom) (hδ_int.map τ₁.toIntAlgHom) 20 (by norm_num)
      fun σ => ⟨hτ_bnd τ₂ σ, hτ_bnd τ₁ σ⟩).trans ((Real.log_le_log (by norm_num) <|
        (by norm_num : (20 : ℝ) ≤ 2 ^ 6).trans <| (pow_le_pow_left₀ (by norm_num)
          (by linarith only [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 6).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num)).trans_eq (Real.log_exp 6))
  have h_s3 (u : ℤ) (β : K45) (hβ : β ∈ ZTheta45)
      (heq : (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2) :
      ∃ q : F45, IsIntegral ℤ q ∧ (u : F45) ^ 2 - (u : F45) * s45 + p45 = alpha45 r * q ^ 2 ∧
        (∀ τ : F45 →+* ℝ, 0 < τ p45 - (τ s45) ^ 2 / 4 → 0 ≤ τ q) := by
    have h_poly_id {R : Type} [CommRing R] (s p t : R) : t ^ 5 - 5 * t ^ 3 + 4 * t + 5 =
        (t ^ 2 - s * t + p) *
          (t ^ 3 + s * t ^ 2 + (s ^ 2 - p - 5) * t + (s ^ 3 - (2 * p + 5) * s)) +
        (p ^ 2 + (5 - 3 * s ^ 2) * p + s ^ 4 - 5 * s ^ 2 + 4) * t +
        (2 * s * p ^ 2 + (5 * s - s ^ 3) * p + 5) := by ring
    let AF : F45 := p45 ^ 2 + (5 - 3 * s45 ^ 2) * p45 + s45 ^ 4 - 5 * s45 ^ 2 + 4
    let BF : F45 := 2 * s45 * p45 ^ 2 + (5 * s45 - s45 ^ 3) * p45 + 5
    have hAB_zero : AF = 0 ∧ BF = 0 := by
      let τ₀ : F45 →+* ℂ := Complex.ofRealHom.comp (ιL.comp τ₁)
      rcases h_emb τ₀ with ⟨ζ₁, ζ₂, hζ₁, hζ₂, hs, hp, _, _, hdiff_lo, _⟩
      have hζ_ne : ζ₁ - ζ₂ ≠ 0 := fun h0 => by
        rw [h0, norm_zero, zero_pow (by norm_num)] at hdiff_lo; linarith only [hdiff_lo]
      have hlin (ζ : ℂ) (hζ : (polyF45 ℂ).IsRoot ζ) (hq : ζ ^ 2 - (ζ₁ + ζ₂) * ζ + ζ₁ * ζ₂ = 0) :
          τ₀ AF * ζ + τ₀ BF = 0 := by
        have hid := h_poly_id (ζ₁ + ζ₂) (ζ₁ * ζ₂) ζ
        rw [show ζ ^ 5 - 5 * ζ ^ 3 + 4 * ζ + 5 = 0 from by
          simpa only [Polynomial.IsRoot.def, polyF45, Polynomial.eval_add, Polynomial.eval_sub,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
            using hζ, hq, zero_mul, zero_add] at hid
        simp only [AF, BF, map_add, map_sub, map_mul, map_pow, map_ofNat, hs, hp]; exact hid.symm
      have h1 := hlin ζ₁ hζ₁ (by ring); have h2 := hlin ζ₂ hζ₂ (by ring)
      have hτA : τ₀ AF = 0 :=
        (mul_eq_zero.mp (by linear_combination h1 - h2 : τ₀ AF * (ζ₁ - ζ₂) = 0)).resolve_right hζ_ne
      exact ⟨τ₀.injective (by rw [hτA, map_zero]),
        τ₀.injective (by rw [hτA, zero_mul, zero_add] at h1; rw [h1, map_zero])⟩
    let Q := QuadraticAlgebra F45 (-p45) s45; let η : Q := ⟨0, 1⟩
    let f_rat : ℚ →+* Q := (algebraMap F45 Q).comp (algebraMap ℚ F45)
    have hη_quad : η ^ 2 - algebraMap F45 Q s45 * η + algebraMap F45 Q p45 = 0 := by
      rw [sq, show algebraMap F45 Q s45 = ⟨s45, 0⟩ from rfl,
        show algebraMap F45 Q p45 = ⟨p45, 0⟩ from rfl]
      apply QuadraticAlgebra.ext <;>
        (dsimp only [Q, η]; simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
          QuadraticAlgebra.re_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
          QuadraticAlgebra.im_mul]; change _ = (0 : F45); ring)
    have hη_eval : Polynomial.eval₂ f_rat η (polyF45 ℚ) = 0 := by
      have hid := h_poly_id (algebraMap F45 Q s45) (algebraMap F45 Q p45) η
      have h1 := congrArg (algebraMap F45 Q) hAB_zero.1
      have h2 := congrArg (algebraMap F45 Q) hAB_zero.2
      simp only [AF, BF, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h1 h2
      rw [hη_quad, zero_mul, zero_add, h1, h2, zero_mul, add_zero] at hid
      rw [show polyF45 ℚ = Polynomial.X ^ 5 - Polynomial.C 5 * Polynomial.X ^ 3 +
          Polynomial.C 4 * Polynomial.X + Polynomial.C 5 from by simp only [polyF45]; rfl]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
      change η ^ 5 - f_rat 5 * η ^ 3 + f_rat 4 * η + f_rat 5 = 0; simp only [map_ofNat]
      exact hid
    let ψ : K45 →+* Q := AdjoinRoot.lift f_rat η hη_eval
    have hψ_θ : ψ theta45 = η := AdjoinRoot.lift_root _
    let OF := integralClosure ℤ F45; let sO : OF := ⟨s45, hs_int⟩; let pO : OF := ⟨p45, hp_int⟩
    let QO := QuadraticAlgebra OF (-pO) sO; let ηO : QO := ⟨0, 1⟩
    let jQ : QO →+* Q :=
      { toFun := fun z => ⟨(z.re : F45), (z.im : F45)⟩
        map_one' := QuadraticAlgebra.ext rfl rfl
        map_zero' := QuadraticAlgebra.ext rfl rfl
        map_add' := fun _ _ => QuadraticAlgebra.ext rfl rfl
        map_mul' := fun _ _ => QuadraticAlgebra.ext
          (by dsimp only [Q, QO, OF]; simp only [QuadraticAlgebra.re_mul, Subalgebra.coe_add,
            Subalgebra.coe_mul, Subalgebra.coe_neg, sO, pO])
          (by dsimp only [Q, QO, OF]; simp only [QuadraticAlgebra.im_mul, Subalgebra.coe_add,
            Subalgebra.coe_mul, sO, pO]) }
    change β ∈ Algebra.adjoin ℤ ({theta45} : Set K45) at hβ
    rw [Algebra.adjoin_singleton_eq_range_aeval (R := ℤ) theta45] at hβ; rcases hβ with ⟨P, hP⟩
    let zO : QO := Polynomial.eval₂ (Int.castRingHom QO) ηO P
    let qO : OF := QuadraticAlgebra.norm zO; let q : F45 := (qO : F45)
    have hjzO : jQ zO = ψ β := by
      rw [← hP]; change jQ zO = ψ (Polynomial.aeval theta45 P)
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hψ_θ,
        show jQ ηO = η from QuadraticAlgebra.ext rfl rfl]; congr 1; exact RingHom.ext_int _ _
    have hq_norm : q = QuadraticAlgebra.norm (ψ β) := by
      rw [← hjzO]; change ((QuadraticAlgebra.norm zO : OF) : F45) = QuadraticAlgebra.norm (jQ zO)
      dsimp only [Q, QO, OF]; simp only [QuadraticAlgebra.norm_def, Subalgebra.coe_add,
        Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_neg, sO, pO]; rfl
    have hq_sq : (u : F45) ^ 2 - (u : F45) * s45 + p45 = alpha45 r * q ^ 2 := by
      have hnorm := congrArg QuadraticAlgebra.norm (by
        have h := congrArg ψ heq; simpa only [map_sub, map_mul, map_pow, map_intCast, hψ_θ] using h)
      simp only [map_mul, map_pow, ← hq_norm] at hnorm; have hsub (m : ℤ) :
          QuadraticAlgebra.norm ((m : Q) - η) = (m : F45) ^ 2 - (m : F45) * s45 + p45 := by
        rw [show (m : Q) = ⟨(m : F45), 0⟩ by rw [← map_intCast (algebraMap F45 Q) m]; rfl,
          QuadraticAlgebra.norm_def]
        dsimp only [Q, η]; simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]; ring
      rw [hsub u, hsub r] at hnorm; simpa only [alpha45] using hnorm
    refine ⟨q, qO.2, hq_sq, fun τ hIτ => ?_⟩
    have hq_exp : q = (zO.re : F45) ^ 2 + s45 * (zO.re : F45) * (zO.im : F45) +
        p45 * (zO.im : F45) ^ 2 := by
      change ((QuadraticAlgebra.norm zO : OF) : F45) = _
      dsimp only [QO, OF]; simp only [QuadraticAlgebra.norm_def, Subalgebra.coe_add,
        Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_neg, sO, pO]; ring
    rw [hq_exp]; simp only [map_add, map_mul, map_pow]
    rw [show τ (zO.re : F45) ^ 2 + τ s45 * τ (zO.re : F45) * τ (zO.im : F45) +
        τ p45 * τ (zO.im : F45) ^ 2 = (τ (zO.re : F45) + (τ s45 / 2) * τ (zO.im : F45)) ^ 2 +
        (τ p45 - (τ s45) ^ 2 / 4) * τ (zO.im : F45) ^ 2 by ring]; positivity
  have hω_sq : sqrtAlpha45 r ^ 2 = algebraMap F45 (N45 r) (alpha45 r) := sub_eq_zero.mp <| by
    have hr0 := AdjoinRoot.eval₂_root (quadPoly45 r)
    rwa [show quadPoly45 r = Polynomial.X ^ 2 - Polynomial.C (alpha45 r) from rfl,
      Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr0
  have hα_int : IsIntegral ℤ (alpha45 r) := by
    simpa only [alpha45] using (((h_int_F r).pow 2).sub ((h_int_F r).mul hs_int)).add hp_int
  have hω_int : IsIntegral ℤ (sqrtAlpha45 r) := IsIntegral.of_pow (n := 2) (by norm_num) <| by
    rw [hω_sq]; exact hα_int.map (algebraMap F45 (N45 r)).toIntAlgHom
  refine ⟨L, iFL, iNFL, φ₁, φ₂, ιL, c₀, hdegL_ge, hdegL_le, hc₀_pos, hc₀_h, fun u hu β hβ heq => ?_⟩
  rcases h_s3 u β hβ heq with ⟨q, hq_int, hq_sq, hq_nn⟩
  let lam_val : N45 r :=
    algebraMap F45 (N45 r) (2 * (u : F45) - s45) + algebraMap F45 (N45 r) (2 * q) * sqrtAlpha45 r
  have hlam_int : IsIntegral ℤ lam_val := by
    have h2F : IsIntegral ℤ (2 : F45) := by simpa using h_int_F 2
    exact (((h2F.mul (h_int_F u)).sub hs_int).map (algebraMap F45 (N45 r)).toIntAlgHom).add
      (((h2F.mul hq_int).map (algebraMap F45 (N45 r)).toIntAlgHom).mul hω_int)
  let lam : NumberField.RingOfIntegers (N45 r) := ⟨lam_val, hlam_int⟩
  have hlam_prod : lam_val * ι lam_val = algebraMap F45 (N45 r) delta45 := by
    have hι_lam : ι lam_val = algebraMap F45 (N45 r) (2 * (u : F45) - s45) -
        algebraMap F45 (N45 r) (2 * q) * sqrtAlpha45 r := by
      simp only [lam_val, map_add, map_mul, AlgEquiv.commutes, hι_root, mul_neg]; ring
    rw [hι_lam]
    calc lam_val * (algebraMap F45 (N45 r) (2 * (u : F45) - s45) -
            algebraMap F45 (N45 r) (2 * q) * sqrtAlpha45 r) =
          (algebraMap F45 (N45 r) (2 * (u : F45) - s45)) ^ 2 -
            (algebraMap F45 (N45 r) (2 * q)) ^ 2 * (sqrtAlpha45 r) ^ 2 := by simp [lam_val]; ring
      _ = algebraMap F45 (N45 r) ((2 * (u : F45) - s45) ^ 2 - 4 * (alpha45 r * q ^ 2)) := by
            rw [hω_sq]; simp only [map_sub, map_pow, map_mul, map_ofNat]; ring
      _ = algebraMap F45 (N45 r) delta45 := by rw [← hq_sq]; congr 1; simp only [delta45]; ring
  have hnorm_F : Algebra.norm F45 lam_val = delta45 :=
    (algebraMap F45 (N45 r)).injective <| by rw [hι_norm lam_val, hlam_prod]
  have hnorm_Q : Algebra.norm ℚ lam_val = 848569 := by
    have : IsScalarTower ℚ F45 (N45 r) := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap ℚ (N45 r) x = algebraMap F45 (N45 r) (algebraMap ℚ F45 x); simp [eq_ratCast]
    have : FiniteDimensional ℚ F45 := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional F45 (N45 r) := (AdjoinRoot.powerBasis fun h0 => by
      have hd : (quadPoly45 r).natDegree = 2 := by simp only [quadPoly45]; compute_degree!
      rw [h0, Polynomial.natDegree_zero] at hd; omega).finite
    rw [← Algebra.norm_norm (R := ℚ) (S := F45) (A := N45 r) (a := lam_val), hnorm_F, hδ_norm]
  have hlam_ne : lam ≠ 0 := fun h0 => by
    rw [show lam_val = 0 from congrArg Subtype.val h0, Algebra.norm_zero] at hnorm_Q
    norm_num at hnorm_Q
  have h_eval_lam (τ : F45 →+* L) (φ : N45 r →+* L) (s p I : ℝ)
      (hφ_of : ∀ x : F45, φ (algebraMap F45 (N45 r) x) = τ x) (hs : ιL (τ s45) = s)
      (hp : ιL (τ p45) = p) (hI : I = p - s ^ 2 / 4) (hI_pos : 0 < I)
      (hw_pos : 0 < ιL (φ (sqrtAlpha45 r))) :
      ιL (φ lam_val) = 2 * (((u : ℝ) - s / 2) + Real.sqrt (((u : ℝ) - s / 2) ^ 2 + I)) := by
    have hq_ge : 0 ≤ ιL (τ q) := hq_nn (ιL.comp τ) (by
      simp only [RingHom.comp_apply, hs, hp]; linarith only [hI, hI_pos])
    set t := ιL (τ q) * ιL (φ (sqrtAlpha45 r))
    have ht_sq : t ^ 2 = ((u : ℝ) - s / 2) ^ 2 + I := by
      have hw2 : ιL (φ (sqrtAlpha45 r)) ^ 2 = ιL (τ (alpha45 r)) := by
        rw [← map_pow, ← map_pow, hω_sq, hφ_of]
      rw [show t ^ 2 = ιL (τ (alpha45 r * q ^ 2)) by
        dsimp only [t]; rw [mul_pow, hw2, map_mul, map_pow, map_mul, map_pow, mul_comm], ← hq_sq]
      simp only [map_add, map_sub, map_mul, map_pow, map_intCast, hs, hp, hI]; ring
    have ht_eq : t = Real.sqrt (((u : ℝ) - s / 2) ^ 2 + I) :=
      ((Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg hq_ge hw_pos.le)).mpr ht_sq.symm).symm
    simp only [lam_val, map_add, map_mul, hφ_of, map_sub, map_ofNat, map_intCast, hs]
    rw [mul_assoc]; change 2 * (u : ℝ) - s + 2 * t = _; rw [ht_eq]; ring
  have hlam1_eq := h_eval_lam τ₁ φ₁ s₁ p₁ I₁ hφ₁_of hτ₁_s hτ₁_p rfl hI₁_pos hφ₁_w_pos
  have hlam2_eq := h_eval_lam τ₂ φ₂ s₂ p₂ I₂ hφ₂_of hτ₂_s hτ₂_p rfl hI₂_pos hφ₂_w_pos
  have hu_real : (10 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  rcases h_real_gap (u : ℝ) hu_real with ⟨_, _, _, _⟩
  have hlam1_pos : 0 < ιL (φ₁ (lam : N45 r)) := by change 0 < ιL (φ₁ lam_val); rwa [hlam1_eq]
  have hlam2_pos : 0 < ιL (φ₂ (lam : N45 r)) := by change 0 < ιL (φ₂ lam_val); rwa [hlam2_eq]
  have hratio : ιL (c₀ * (φ₂ ((lam : N45 r) / ι (lam : N45 r)) /
      φ₁ ((lam : N45 r) / ι (lam : N45 r)))) =
      (ιL (φ₂ (lam : N45 r)) / ιL (φ₁ (lam : N45 r))) ^ 2 := by
    change ιL (c₀ * (φ₂ (lam_val / ι lam_val) / φ₁ (lam_val / ι lam_val))) =
      (ιL (φ₂ lam_val) / ιL (φ₁ lam_val)) ^ 2
    have hprod1 : φ₁ lam_val * φ₁ (ι lam_val) = τ₁ delta45 := by rw [← map_mul, hlam_prod, hφ₁_of]
    have hprod2 : φ₂ lam_val * φ₂ (ι lam_val) = τ₂ delta45 := by rw [← map_mul, hlam_prod, hφ₂_of]
    have hne (φ : N45 r →+* L) (τ : F45 →+* L) (hp : φ lam_val * φ (ι lam_val) = τ delta45)
        (hδ : τ delta45 ≠ 0) (hpos : 0 < ιL (φ lam_val)) : φ lam_val ≠ 0 ∧ φ (ι lam_val) ≠ 0 :=
      ⟨fun h0 => by rw [h0, map_zero] at hpos; exact lt_irrefl 0 hpos,
        fun h0 => hδ (by rw [← hp, h0, mul_zero])⟩
    rcases hne φ₁ τ₁ hprod1 hτ₁_δ_ne hlam1_pos with ⟨hφ1_ne, hφι1_ne⟩
    rcases hne φ₂ τ₂ hprod2 (fun h0 => by
      rw [h0, map_zero] at hτ₂_δ; linarith only [hτ₂_δ, hI₂_pos]) hlam2_pos with ⟨hφ2_ne, hφι2_ne⟩
    rw [show c₀ * (φ₂ (lam_val / ι lam_val) / φ₁ (lam_val / ι lam_val)) =
        (φ₂ lam_val / φ₁ lam_val) ^ 2 by
      simp only [c₀, map_div₀]; field_simp [hτ₁_δ_ne, hφ1_ne, hφ2_ne, hφι1_ne, hφι2_ne]
      rw [← hprod1, ← hprod2]; ring, map_pow, map_div₀]
  refine ⟨lam, hlam_ne, by change |Algebra.norm ℚ lam_val| = 848569; rw [hnorm_Q]; norm_num,
    hlam1_pos, hlam2_pos, hratio,
    by change 0 < 2 * Real.log (ιL (φ₂ lam_val) / ιL (φ₁ lam_val)); rwa [hlam1_eq, hlam2_eq],
    by change 2 * Real.log (ιL (φ₂ lam_val) / ιL (φ₁ lam_val)) < 6 / (u : ℝ)
       rwa [hlam1_eq, hlam2_eq], fun σ => by
    let τ : F45 →+* ℂ := σ.comp (algebraMap F45 (N45 r))
    rcases h_emb τ with ⟨ζ₁, ζ₂, _, _, hs, hp, hζ₁, hζ₂, hdiff_lo, _⟩
    let w : ℂ := σ (algebraMap F45 (N45 r) q * sqrtAlpha45 r)
    rw [show σ (lam : N45 r) = (2 * ((u : ℝ) : ℂ) - (ζ₁ + ζ₂)) + 2 * w by
      change σ lam_val = _; simp only [lam_val, map_add, map_mul, map_sub, map_ofNat, map_intCast,
        Complex.ofReal_intCast, show σ (algebraMap F45 (N45 r) s45) = ζ₁ + ζ₂ from hs]
      simp only [w, map_mul]; ring]
    exact h_cplx_log (u : ℝ) hu_real ζ₁ ζ₂ w hζ₁ hζ₂ hdiff_lo (by
      rw [show w ^ 2 = τ (alpha45 r * q ^ 2) by
        simp only [w, mul_pow, map_mul, τ, RingHom.comp_apply, map_pow]
        rw [← map_pow σ (sqrtAlpha45 r) 2, hω_sq]; ring, ← hq_sq]
      simp only [map_add, map_sub, map_mul, map_pow, map_intCast, Complex.ofReal_intCast, hs, hp]
      ring)⟩

end SingmastersConjecture
