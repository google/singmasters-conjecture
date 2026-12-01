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
public import SingmastersConjecture.FourFive.CoordBound.Defs
public import SingmastersConjecture.FourFive.CoordBound.CantorHelpers

/-!
# Cantor Symmetry and Degree-<=1 Biquadratic Laws (Pillar 5)

Proves `kummer45_cantor_sym_and_diag_zero`: symmetry, commutativity, identity, and negation laws
for `cantorAdd45`, plus the degree-`<= 1` biquadratic and diagonal-zero identities.
-/

@[expose] public section

namespace SingmastersConjecture

open Polynomial

private abbrev BiquadLaw45 (D E : (ℚ)[X] × (ℚ)[X]) : Prop :=
  ∃ lam : ℚ, lam ≠ 0 ∧ ∀ i j : Fin 4,
    kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
      lam * (if i = j then
          kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
        else
          kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
          kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i)

private lemma biquad_zero_left {E : (ℚ)[X] × (ℚ)[X]} (hE : IsMumfordRed45 E.1 E.2) :
    BiquadLaw45 cantorZero45 E := by
  refine ⟨1, one_ne_zero, fun i j => ?_⟩
  rw [cantorAdd45_zero_left hE, cantorAdd45_zero_left (isMumfordRed45_neg hE), kummerVec45_neg,
    show kummerVec45 cantorZero45 = ![0, 0, 0, 1] by simp [kummerVec45, cantorZero45]]
  fin_cases i <;> fin_cases j <;>
    dsimp [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM13_45, kummerM14_45,
      kummerM22_45, kummerM23_45, kummerM24_45, kummerM33_45, kummerM34_45, kummerM44_45] <;> ring

private lemma dup_deg_le_one {D : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2)
    (hdeg : D.1.natDegree ≤ 1) :
    ∃ lam2 : ℚ, lam2 ≠ 0 ∧
      kummerDup45 (kummerVec45 D) = fun i => lam2 * kummerVec45 (cantorAdd45 D D) i := by
  by_cases hd0 : D.1.natDegree = 0
  · have hDz := eq_zero_of_deg0_45 hD hd0
    rw [hDz, cantorAdd45_zero_left (hDz ▸ hD)]
    refine ⟨1, one_ne_zero, funext fun i => ?_⟩
    rw [show kummerVec45 cantorZero45 = ![0, 0, 0, 1] by simp [kummerVec45, cantorZero45]]
    fin_cases i <;> simp [kummerDup45, kummerBiquad45, kummerM14_45, kummerM24_45, kummerM34_45,
      kummerM44_45]
  · have hd1 : D.1.natDegree = 1 := by omega
    set a := D.1; set b := D.2; set u : ℚ := -a.coeff 0; set y₀ : ℚ := b.coeff 0
    set F_u : ℚ := (curvePoly45 ℚ).eval u; set F_u' : ℚ := (curvePoly45 ℚ).derivative.eval u
    obtain ⟨ha, hb⟩ := deg1_poly_form_45 hD hd1
    change a = X - C u at ha; change b = C y₀ at hb
    have hy0 : y₀ ^ 2 = F_u := by
      rcases hD.2.2.2 with ⟨q, hq⟩
      have hev := congrArg (eval u) hq
      rw [ha, hb] at hev
      simp only [eval_sub, eval_pow, eval_C, eval_mul, eval_X, sub_self, zero_mul] at hev
      linarith only [hev]
    have hFu : F_u ≠ 0 := curvePoly45_eval_ne_zero_45 u
    have h2y0 : 2 * y₀ ≠ 0 := fun h0 => by
      have hy : y₀ = 0 := by linarith only [h0]
      rw [hy, zero_pow (by norm_num)] at hy0; exact hFu hy0.symm
    have hFu_val : F_u = 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) := by simp [F_u, curvePoly45, polyF45]
    have hFud_val : F_u' = 5 * (5 * u ^ 4 - 15 * u ^ 2 + 4) := by
      have hd : (curvePoly45 ℚ).derivative =
          (5 : (ℚ)[X]) * (5 * X ^ 4 - 15 * X ^ 2 + 4) := by
        simp only [curvePoly45, polyF45, show (5 : (ℚ)[X]) = C 5 from rfl,
          show (4 : (ℚ)[X]) = C 4 from rfl, derivative_C_mul, derivative_add, derivative_sub,
          derivative_X_pow, derivative_X, derivative_C]
        simp only [map_ofNat, map_natCast]; norm_num; ring
      dsimp only [F_u']; rw [hd]
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat]
    let H : (ℚ)[X] := C y₀ + C (F_u' / (2 * y₀)) * (X - C u)
    have ha_div_Hb : a ∣ H - b := ⟨C (F_u' / (2 * y₀)), by dsimp only [H]; rw [ha, hb]; ring⟩
    have haa_deg : (a * a).natDegree = 2 := by
      rw [natDegree_mul hD.1.ne_zero hD.1.ne_zero, hd1]
    have hH_deg : H.degree < (a * a).degree := by
      rw [degree_eq_natDegree (hD.1.mul hD.1).ne_zero, haa_deg, degree_lt_iff_coeff_zero]
      intro n hn; simp [H, coeff_X, coeff_C, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
    have haa_dvd : a * a ∣ curvePoly45 ℚ - H ^ 2 := by
      refine ⟨C 5 * (X ^ 3 + C (2 * u) * X ^ 2 + C (3 * u ^ 2 - 5) * X + C (4 * u ^ 3 - 10 * u)) -
        C (F_u' ^ 2 / (4 * F_u)), ?_⟩
      have hH2 : H ^ 2 = C F_u + C F_u' * (X - C u) + C (F_u' ^ 2 / (4 * F_u)) * (X - C u) ^ 2 := by
        have hc2 : 2 * y₀ * (F_u' / (2 * y₀)) = F_u' := mul_div_cancel₀ F_u' h2y0
        have hc3 : (F_u' / (2 * y₀)) ^ 2 = F_u' ^ 2 / (4 * F_u) := by
          rw [div_pow, mul_pow, hy0]; ring
        calc H ^ 2 = C (y₀ ^ 2) + C (2 * y₀ * (F_u' / (2 * y₀))) * (X - C u) +
              C ((F_u' / (2 * y₀)) ^ 2) * (X - C u) ^ 2 := by
                dsimp only [H]; simp only [map_mul, map_pow, map_ofNat]; ring
          _ = _ := by rw [hy0, hc2, hc3]
      have hpoly : curvePoly45 ℚ - (C F_u + C F_u' * (X - C u)) = (X - C u) * (X - C u) *
          (C 5 * (X ^ 3 + C (2 * u) * X ^ 2 + C (3 * u ^ 2 - 5) * X +
            C (4 * u ^ 3 - 10 * u))) := by
        rw [hFu_val, hFud_val]
        simp only [curvePoly45, polyF45, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
      rw [ha, hH2]; linear_combination hpoly
    have hd_unit : IsUnit (cantor_d45 D D) := by
      have hd_b2 : cantor_d45 D D ∣ b + b := EuclideanDomain.gcd_dvd_right _ _
      rw [show b + b = C (2 * y₀) by rw [hb, map_mul, map_ofNat]; ring] at hd_b2
      exact isUnit_of_dvd_unit hd_b2 (isUnit_iff.mpr ⟨2 * y₀, isUnit_iff_ne_zero.mpr h2y0, rfl⟩)
    have hadd_eq : cantorAdd45 D D = (a * a, H) :=
      cantorAdd45_of_unit_d hD hD hd_unit haa_deg.le H hH_deg ha_div_Hb ha_div_Hb haa_dvd
    have haa_eq : a * a = X ^ 2 - C (2 * u) * X + C (u ^ 2) := by
      rw [ha]; simp only [map_mul, map_pow, map_ofNat]; ring
    have H_eq : H = C (F_u' / (2 * y₀)) * X + C (y₀ - u * (F_u' / (2 * y₀))) := by
      dsimp only [H]; simp only [map_sub, map_mul]; ring
    refine ⟨100 * F_u, mul_ne_zero (by norm_num) hFu, funext fun i => ?_⟩
    have hx : kummerVec45 D = ![0, 1, u, 5 * u ^ 2] := by
      dsimp only [kummerVec45]; rw [if_neg (by omega), if_pos hd1]
    have haa1 : -(a * a).coeff 1 = 2 * u := by rw [haa_eq]; simp [coeff_X_pow, coeff_C, -map_pow]
    have haa0 : (a * a).coeff 0 = u ^ 2 := by rw [haa_eq]; simp [coeff_X_pow, coeff_C, -map_pow]
    have hHb1 : H.coeff 1 = F_u' / (2 * y₀) := by rw [H_eq]; simp
    have hz : kummerVec45 (cantorAdd45 D D) =
        ![1, 2 * u, u ^ 2, (F_u' / (2 * y₀)) ^ 2 - 5 * (2 * u) * ((2 * u) ^ 2 - u ^ 2 - 5)] := by
      rw [hadd_eq]; dsimp only [kummerVec45]
      rw [if_neg (by omega), if_neg (by omega), haa1, haa0, hHb1]
    rw [hx, hz]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      dsimp only [kummerDup45, kummerBiquad45, kummerM14_45, kummerM24_45, kummerM34_45,
        kummerM44_45] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · rw [hFu_val]; ring
    · rw [hFu_val]; ring
    · rw [hFu_val]; ring
    · rw [show (F_u' / (2 * y₀)) ^ 2 = F_u' ^ 2 / (4 * F_u) by rw [div_pow, mul_pow, hy0]; ring]
      field_simp [hFu]; rw [hFu_val, hFud_val]; ring

private lemma biquad_diag {D E : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2)
    (hdup : ∃ lam2 : ℚ, lam2 ≠ 0 ∧
      kummerDup45 (kummerVec45 D) = fun i => lam2 * kummerVec45 (cantorAdd45 D D) i)
    (hEeq : E = D ∨ E = cantorNeg45 D) : BiquadLaw45 D E := by
  rcases hdup with ⟨lam2, hlam2_ne, hdup_eq⟩
  have hK := kummerQuartic45_eq_zero hD
  have hz : kummerVec45 cantorZero45 = ![0, 0, 0, 1] := by simp [kummerVec45, cantorZero45]
  have hdiag : ∀ i j : Fin 4, kummerBiquad45 i j (kummerVec45 D) (kummerVec45 D) =
      lam2 * (if i = j then
          kummerVec45 (cantorAdd45 D D) i * (![0, 0, 0, 1] : Fin 4 → ℚ) i
        else
          kummerVec45 (cantorAdd45 D D) i * (![0, 0, 0, 1] : Fin 4 → ℚ) j +
          kummerVec45 (cantorAdd45 D D) j * (![0, 0, 0, 1] : Fin 4 → ℚ) i) := fun i j => by
    have hdup_i : ∀ t : Fin 4, kummerBiquad45 t 3 (kummerVec45 D) (kummerVec45 D) =
        lam2 * kummerVec45 (cantorAdd45 D D) t := fun t => congrFun hdup_eq t
    have h02 : kummerM13_45 (kummerVec45 D) (kummerVec45 D) =
        -2 * kummerQuartic45 (kummerVec45 D) := by
      dsimp only [kummerM13_45, kummerQuartic45]; ring
    have h11 : kummerM22_45 (kummerVec45 D) (kummerVec45 D) =
        2 * kummerQuartic45 (kummerVec45 D) := by
      dsimp only [kummerM22_45, kummerQuartic45]; ring
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
        rfl | rfl | rfl | rfl <;>
      simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      first
      | (simpa using hdup_i _)
      | (rw [kummerBiquad45_swap_idx]; simpa using hdup_i _)
      | (dsimp only [kummerBiquad45]; rw [h02, hK]; ring)
      | (dsimp only [kummerBiquad45]; rw [h11, hK]; ring)
      | (dsimp [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM23_45, kummerM33_45]; ring)
  refine ⟨lam2, hlam2_ne, fun i j => ?_⟩
  rcases hEeq with hEq | hEq
  · rw [hEq, cantorAdd45_neg_self hD, hz]; exact hdiag i j
  · have hnn : cantorNeg45 (cantorNeg45 D) = D := Prod.ext rfl (neg_neg D.2)
    rw [hEq, kummerVec45_neg, cantorAdd45_neg_self hD, hnn, hz, hdiag i j]; split_ifs <;> ring

private lemma biquad_deg1_deg1 {D E : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2)
    (hE : IsMumfordRed45 E.1 E.2) (hdegD : D.1.natDegree = 1) (hdegE : E.1.natDegree = 1) :
    BiquadLaw45 D E := by
  set u₁ : ℚ := -D.1.coeff 0; set y₁ : ℚ := D.2.coeff 0
  set u₂ : ℚ := -E.1.coeff 0; set y₂ : ℚ := E.2.coeff 0
  obtain ⟨ha₁, hb₁⟩ := deg1_poly_form_45 hD hdegD
  obtain ⟨ha₂, hb₂⟩ := deg1_poly_form_45 hE hdegE
  change D.1 = X - C u₁ at ha₁; change D.2 = C y₁ at hb₁
  change E.1 = X - C u₂ at ha₂; change E.2 = C y₂ at hb₂
  have hy_ev : ∀ {P : (ℚ)[X] × (ℚ)[X]} {u y : ℚ}, IsMumfordRed45 P.1 P.2 → P.1 = X - C u →
      P.2 = C y → y ^ 2 = (curvePoly45 ℚ).eval u := fun {P u y} hP hP1 hP2 => by
    rcases hP.2.2.2 with ⟨q, hq⟩
    have hev := congrArg (eval u) hq; rw [hP1, hP2] at hev
    simp only [eval_sub, eval_pow, eval_C, eval_mul, eval_X, sub_self, zero_mul] at hev
    linarith only [hev]
  have hy₁ := hy_ev hD ha₁ hb₁; have hy₂ := hy_ev hE ha₂ hb₂
  by_cases hu : u₁ = u₂
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hy₂, ← hu, ← hy₁] : y₂ ^ 2 = y₁ ^ 2) with hy | hy
    · exact biquad_diag hD (dup_deg_le_one hD (by omega))
        (Or.inl (Prod.ext (by rw [ha₂, ← hu, ← ha₁]) (by rw [hb₂, hy, ← hb₁])))
    · exact biquad_diag hD (dup_deg_le_one hD (by omega))
        (Or.inr (Prod.ext (by rw [ha₂, ← hu, ← ha₁]; rfl) (by rw [hb₂, hy, map_neg, ← hb₁]; rfl)))
  · have hd : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu
    set A := D.1 * E.1
    have hA_deg : A.natDegree = 2 := by rw [natDegree_mul hD.1.ne_zero hE.1.ne_zero, hdegD, hdegE]
    have hcop : IsCoprime D.1 E.1 := ⟨-C (u₁ - u₂)⁻¹, C (u₁ - u₂)⁻¹, by
      rw [ha₁, ha₂]; calc _ = C (u₁ - u₂)⁻¹ * C (u₁ - u₂) := by rw [map_sub]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]⟩
    have mk_add : ∀ (E' : (ℚ)[X] × (ℚ)[X]) (y' : ℚ),
        IsMumfordRed45 E'.1 E'.2 → E'.1 = E.1 → E'.2 = C y' → y' ^ 2 = (curvePoly45 ℚ).eval u₂ →
        cantorAdd45 D E' = (A, C ((y₁ - y') / (u₁ - u₂)) * X +
          C ((u₁ * y' - u₂ * y₁) / (u₁ - u₂))) := fun E' y' hE' hE1 hE2 hy' => by
      set H := C ((y₁ - y') / (u₁ - u₂)) * X + C ((u₁ * y' - u₂ * y₁) / (u₁ - u₂))
      have hdeg2 : (D.1 * E'.1).natDegree = 2 := by rw [hE1]; exact hA_deg
      have hHdeg : H.degree < (D.1 * E'.1).degree := by
        rw [degree_eq_natDegree (hD.1.mul hE'.1).ne_zero, hdeg2, degree_lt_iff_coeff_zero]
        intro m hm; simp [H, coeff_X, coeff_C, show 1 ≠ m by omega, show m ≠ 0 by omega]
      have hu1 : H.eval u₁ = y₁ := by simp [H]; field_simp [hd]; ring
      have hu2 : H.eval u₂ = y' := by simp [H]; field_simp [hd]; ring
      have hd1 : D.1 ∣ H - D.2 := by
        rw [ha₁, hb₁, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, hu1, sub_self]
      have hd2 : E'.1 ∣ H - E'.2 := by
        rw [hE1, ha₂, hE2, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, hu2, sub_self]
      have hcop' : IsCoprime D.1 E'.1 := hE1 ▸ hcop
      have hdF : D.1 * E'.1 ∣ curvePoly45 ℚ - H ^ 2 := hcop'.mul_dvd
        (by rw [ha₁, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, hu1, hy₁, sub_self])
        (by rw [hE1, ha₂, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, hu2, hy', sub_self])
      have hS := cantor_spec45 hD hE'
      rw [show A = D.1 * E'.1 by dsimp [A]; rw [hE1]]
      exact cantorAdd45_of_unit_d hD hE' (hcop'.isUnit_of_dvd' hS.2.1 hS.2.2.1)
        hdeg2.le H hHdeg hd1 hd2 hdF
    have hadd_p := mk_add E y₂ hE rfl hb₂ hy₂
    have hadd_m := mk_add (cantorNeg45 E) (-y₂) (isMumfordRed45_neg hE) rfl
      (by dsimp [cantorNeg45]; rw [hb₂, map_neg]) (by rw [neg_sq]; exact hy₂)
    have hA_eq : A = X ^ 2 - C (u₁ + u₂) * X + C (u₁ * u₂) := by
      dsimp only [A]; rw [ha₁, ha₂]; simp only [map_add, map_mul]; ring
    let s₁ := u₁ + u₂; let s₂ := u₁ * u₂; let c := 5 * s₁ * (s₁ ^ 2 - s₂ - 5)
    let z₃ := ((y₁ - y₂) / (u₁ - u₂)) ^ 2 - c; let w₃ := ((y₁ + y₂) / (u₁ - u₂)) ^ 2 - c
    have hx_vec : kummerVec45 D = ![0, 1, u₁, 5 * u₁ ^ 2] := by
      dsimp only [kummerVec45]; rw [if_neg (by omega), if_pos hdegD]
    have hy_vec : kummerVec45 E = ![0, 1, u₂, 5 * u₂ ^ 2] := by
      dsimp only [kummerVec45]; rw [if_neg (by omega), if_pos hdegE]
    have hA1 : -A.coeff 1 = s₁ := by rw [hA_eq]; simp [coeff_X_pow, coeff_C, s₁]
    have hA0 : A.coeff 0 = s₂ := by rw [hA_eq]; simp [coeff_X_pow, coeff_C, s₂]
    have hz_vec : kummerVec45 (cantorAdd45 D E) = ![1, s₁, s₂, z₃] := by
      rw [hadd_p]; dsimp only [kummerVec45]
      rw [if_neg (by omega), if_neg (by omega), hA1, hA0]; simp [z₃, c]
    have hw_vec : kummerVec45 (cantorAdd45 D (cantorNeg45 E)) = ![1, s₁, s₂, w₃] := by
      rw [hadd_m]; dsimp only [kummerVec45]
      rw [if_neg (by omega), if_neg (by omega), hA1, hA0]; simp [w₃, c, sub_neg_eq_add]
    have hy₁' : y₁ ^ 2 = 5 * (u₁ ^ 5 - 5 * u₁ ^ 3 + 4 * u₁ + 5) := by
      rw [hy₁]; simp [curvePoly45, polyF45]
    have hy₂' : y₂ ^ 2 = 5 * (u₂ ^ 5 - 5 * u₂ ^ 3 + 4 * u₂ + 5) := by
      rw [hy₂]; simp [curvePoly45, polyF45]
    let B03 : ℚ := 5 * (u₁ ^ 3 * u₂ ^ 2 + u₁ ^ 2 * u₂ ^ 3 - 5 * u₁ ^ 2 * u₂ -
      5 * u₁ * u₂ ^ 2 + 4 * u₁ + 4 * u₂ + 10)
    let B33 : ℚ := 25 * (u₁ ^ 4 * u₂ ^ 4 + 10 * u₁ ^ 3 * u₂ ^ 3 - 16 * u₁ ^ 3 * u₂ -
      20 * u₁ ^ 3 + u₁ ^ 2 * u₂ ^ 2 - 40 * u₁ ^ 2 * u₂ - 16 * u₁ * u₂ ^ 3 -
      40 * u₁ * u₂ ^ 2 + 40 * u₁ * u₂ + 100 * u₁ - 20 * u₂ ^ 3 + 100 * u₂ + 16)
    have hz3w3_sum : z₃ + w₃ = 2 * B03 / (u₁ - u₂) ^ 2 := by
      have hs : (u₁ - u₂) ^ 2 * (z₃ + w₃) = 2 * (y₁ ^ 2 + y₂ ^ 2) - 2 * (u₁ - u₂) ^ 2 * c := by
        dsimp only [z₃, w₃]; field_simp [hd]; ring
      rw [eq_div_iff (pow_ne_zero 2 hd), mul_comm, hs, hy₁', hy₂']
      dsimp only [B03, c, s₁, s₂]; ring
    have hz3w3_prod : z₃ * w₃ = B33 / (u₁ - u₂) ^ 2 := by
      have hp : (u₁ - u₂) ^ 4 * (z₃ * w₃) =
          (y₁ ^ 2 - y₂ ^ 2) ^ 2 - 2 * (u₁ - u₂) ^ 2 * c * (y₁ ^ 2 + y₂ ^ 2) +
            (u₁ - u₂) ^ 4 * c ^ 2 := by dsimp only [z₃, w₃]; field_simp [hd]; ring
      rw [hy₁', hy₂'] at hp
      have hp2 : (u₁ - u₂) ^ 4 * (z₃ * w₃) = (u₁ - u₂) ^ 2 * B33 := by
        rw [hp]; dsimp only [B33, c, s₁, s₂]; ring
      rw [eq_div_iff (pow_ne_zero 2 hd), mul_comm]
      exact mul_left_cancel₀ (pow_ne_zero 2 hd) (by linear_combination hp2)
    have h1w : ∀ c : ℚ, c * w₃ + z₃ * c = c * (z₃ + w₃) := fun c => by ring
    have hw1 : ∀ c : ℚ, z₃ * c + c * w₃ = c * (z₃ + w₃) := fun c => by ring
    refine ⟨25 * (u₁ - u₂) ^ 2, mul_ne_zero (by norm_num) (pow_ne_zero 2 hd), fun i j => ?_⟩
    rw [hx_vec, hy_vec, hz_vec, hw_vec]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
        rfl | rfl | rfl | rfl <;>
      dsimp only [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM13_45, kummerM14_45,
        kummerM22_45, kummerM23_45, kummerM24_45, kummerM33_45, kummerM34_45, kummerM44_45] <;>
      simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    all_goals
      first
      | (rw [h1w, hz3w3_sum]; field_simp [hd]; dsimp only [B03]; (try dsimp only [s₁, s₂]); ring)
      | (rw [hw1, hz3w3_sum]; field_simp [hd]; dsimp only [B03]; (try dsimp only [s₁, s₂]); ring)
      | (rw [hz3w3_prod]; field_simp [hd]; dsimp only [B33]; ring)
      | ((try dsimp only [s₁, s₂]); ring)

/-- Cantor addition symmetries and degree-`≤ 1` / diagonal biquadratic laws on `MumfordRed45`. -/
theorem kummer45_cantor_sym_and_diag_zero (D E : Polynomial ℚ × Polynomial ℚ)
    (hD : IsMumfordRed45 D.1 D.2) (hE : IsMumfordRed45 E.1 E.2) :
    (cantorAdd45 D E = cantorAdd45 E D) ∧
    (cantorAdd45 (cantorNeg45 D) (cantorNeg45 E) = cantorNeg45 (cantorAdd45 D E)) ∧
    (cantorAdd45 D (cantorNeg45 D) = cantorZero45) ∧
    (kummerQuartic45 (kummerVec45 D) = 0) ∧
    ((D.1.natDegree = 0 ∨ E.1.natDegree = 0) →
      ∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
            lam * (if i = j then
                kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
              else
                kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
                kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i)) ∧
    ((D.1.natDegree = 1 ∧ E.1.natDegree = 1) →
      ∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
            lam * (if i = j then
                kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
              else
                kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
                kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i)) ∧
    (D.1.natDegree ≤ 1 →
      ∃ lam2 : ℚ, lam2 ≠ 0 ∧
        kummerDup45 (kummerVec45 D) = fun i => lam2 * kummerVec45 (cantorAdd45 D D) i) ∧
    ((∃ lam2 : ℚ, lam2 ≠ 0 ∧
        kummerDup45 (kummerVec45 D) = fun i => lam2 * kummerVec45 (cantorAdd45 D D) i) →
      (E = D ∨ E = cantorNeg45 D) →
      ∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
            lam * (if i = j then
                kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
              else
                kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
                kummerVec45 (cantorAdd45 D E) j *
                  kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i)) := by
  refine ⟨cantorAdd45_comm hD hE, cantorAdd45_neg hD hE, cantorAdd45_neg_self hD,
    kummerQuartic45_eq_zero hD, ?_, fun ⟨hd1, he1⟩ => biquad_deg1_deg1 hD hE hd1 he1,
    fun hdeg => dup_deg_le_one hD hdeg, fun hdup hEeq => biquad_diag hD hdup hEeq⟩
  rintro (hd0 | he0)
  · rw [eq_zero_of_deg0_45 hD hd0]; exact biquad_zero_left hE
  · have hEz := eq_zero_of_deg0_45 hE he0
    rw [hEz, show cantorNeg45 cantorZero45 = cantorZero45 by simp [cantorNeg45, cantorZero45],
      cantorAdd45_comm hD (hEz ▸ hE)]
    rcases biquad_zero_left hD with ⟨lam, hlam_ne, hlam⟩
    refine ⟨lam, hlam_ne, fun i j => ?_⟩
    rw [kummerBiquad45_symm, hlam i j, cantorAdd45_zero_left hD,
      cantorAdd45_zero_left (isMumfordRed45_neg hD), kummerVec45_neg]

end SingmastersConjecture
