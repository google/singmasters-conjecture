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
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_dup_deg1_algebra (hirred : Irreducible (polyF45 ℚ))
    (a b : Polynomial ℚ) (hred : IsReducedMumford45 a b) (hdeg : a.natDegree = 1) :
    let u : ℚ := -a.coeff 0
    let y₀ : ℚ := b.coeff 0
    let F_u : ℚ := (curvePoly45 ℚ).eval u
    let F_u' : ℚ := (curvePoly45 ℚ).derivative.eval u
    let H : Polynomial ℚ :=
      Polynomial.C y₀ + Polynomial.C (F_u' / (2 * y₀)) * (Polynomial.X - Polynomial.C u)
    (a = Polynomial.X - Polynomial.C u ∧ b = Polynomial.C y₀ ∧
      y₀ ^ 2 = F_u ∧ F_u ≠ 0 ∧ 2 * y₀ ≠ 0) ∧
    (a ∣ H - b ∧ IsReducedMumford45 (a * a) H) ∧
    (4 * F_u ≠ 0 ∧
      ∀ i : Fin 4, 5 * rkummerDeltaR45 (rkummerRat45 a b) i =
        (4 * F_u) * rkummerRat45 (a * a) H i) :=
by
  intro u y₀ F_u F_u' H
  have ha : a = Polynomial.X - Polynomial.C u := by
    rw [Polynomial.Monic.eq_X_add_C hred.1 hdeg]
    simp only [u, map_neg, sub_neg_eq_add]
  have ha_deg : a.degree = (1 : ℕ) := by
    rw [ha, Polynomial.degree_X_sub_C]
    rfl
  have hb : b = Polynomial.C y₀ := by
    have hlt : b.degree < (1 : ℕ) := ha_deg ▸ hred.2.2.1
    by_cases hb0 : b = 0
    · simp [hb0, y₀]
    · rw [Polynomial.degree_eq_natDegree hb0] at hlt
      have hnat : b.natDegree ≤ 0 := by
        have h0 : b.natDegree < 1 := WithBot.coe_lt_coe.mp hlt
        omega
      exact Polynomial.eq_C_of_natDegree_le_zero hnat
  have hy0 : y₀ ^ 2 = F_u := by
    rcases hred.2.2.2 with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval u) hq
    rw [ha, hb] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, sub_self, zero_mul] at hev
    change F_u - y₀ ^ 2 = 0 at hev
    linarith only [hev]
  have hdeg_f : (polyF45 ℚ).natDegree = 5 := by
    have hX5 : (Polynomial.X ^ 5 : Polynomial ℚ).natDegree = 5 := Polynomial.natDegree_X_pow 5
    have hlow : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have heq : polyF45 ℚ = Polynomial.X ^ 5 +
        (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]
      ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact hX5
  have hf_ne : polyF45 ℚ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_f
    omega
  have hFu_val : F_u = 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) := by
    dsimp only [F_u]
    simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have hFu : F_u ≠ 0 := by
    intro hFu0
    have hroot : (polyF45 ℚ).IsRoot u := by
      rw [Polynomial.IsRoot.def]
      have h5 : 5 * (polyF45 ℚ).eval u = F_u := by
        dsimp only [F_u, curvePoly45]
        simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
      linarith only [h5, hFu0]
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact hf_ne hr
    rcases hirred.isUnit_or_isUnit hr with hxu | hru
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hxu
      rw [Polynomial.natDegree_X_sub_C] at h0
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hru
      have hd := congrArg Polynomial.natDegree hr
      rw [hdeg_f, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u) hr_ne,
        Polynomial.natDegree_X_sub_C, h0] at hd
      omega
  have h2y0 : 2 * y₀ ≠ 0 := by
    intro h0
    have hy : y₀ = 0 := by linarith only [h0]
    rw [hy, zero_pow (by norm_num)] at hy0
    exact hFu hy0.symm
  have hFud_val : F_u' = 5 * (5 * u ^ 4 - 15 * u ^ 2 + 4) := by
    have hderiv : (curvePoly45 ℚ).derivative =
        (5 : Polynomial ℚ) * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4) := by
      simp only [curvePoly45, polyF45,
        show (5 : Polynomial ℚ) = Polynomial.C 5 from rfl,
        show (4 : Polynomial ℚ) = Polynomial.C 4 from rfl,
        Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
        Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C]
      simp only [map_ofNat, map_natCast]
      norm_num
      ring
    dsimp only [F_u']
    rw [hderiv]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have ha_div_Hb : a ∣ H - b := by
    refine ⟨Polynomial.C (F_u' / (2 * y₀)), ?_⟩
    dsimp only [H]
    rw [ha, hb]
    ring
  have haa_monic : (a * a).Monic := hred.1.mul hred.1
  have haa_deg : (a * a).natDegree = 2 := by
    rw [Polynomial.natDegree_mul hred.1.ne_zero hred.1.ne_zero, hdeg]
  have haa_deg_lt : H.degree < (a * a).degree := by
    have hH_deg : H.degree ≤ (1 : ℕ) := by
      dsimp only [H]
      refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (by norm_num))
      · refine le_trans (Polynomial.degree_mul_le _ _) ?_
        calc (Polynomial.C (F_u' / (2 * y₀))).degree + (Polynomial.X - Polynomial.C u).degree
            ≤ (0 : ℕ) + (1 : ℕ) :=
              add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_sub_C]; rfl)
          _ = (1 : ℕ) := rfl
    rw [Polynomial.degree_eq_natDegree haa_monic.ne_zero, haa_deg]
    exact lt_of_le_of_lt hH_deg (WithBot.coe_lt_coe.mpr (by norm_num))
  have hc2 : 2 * y₀ * (F_u' / (2 * y₀)) = F_u' := mul_div_cancel₀ F_u' h2y0
  have hc3 : (F_u' / (2 * y₀)) ^ 2 = F_u' ^ 2 / (4 * F_u) := by
    rw [div_pow, mul_pow, hy0]
    ring
  have haa_dvd : a * a ∣ curvePoly45 ℚ - H ^ 2 := by
    let Q₁ : Polynomial ℚ :=
      Polynomial.C 5 * (Polynomial.X ^ 3 + Polynomial.C (2 * u) * Polynomial.X ^ 2 +
        Polynomial.C (3 * u ^ 2 - 5) * Polynomial.X + Polynomial.C (4 * u ^ 3 - 10 * u)) -
      Polynomial.C (F_u' ^ 2 / (4 * F_u))
    refine ⟨Q₁, ?_⟩
    have hH2 : H ^ 2 = Polynomial.C F_u + Polynomial.C F_u' * (Polynomial.X - Polynomial.C u) +
        Polynomial.C (F_u' ^ 2 / (4 * F_u)) * (Polynomial.X - Polynomial.C u) ^ 2 := by
      calc H ^ 2
          = Polynomial.C (y₀ ^ 2) + Polynomial.C (2 * y₀ * (F_u' / (2 * y₀))) * (Polynomial.X -
            Polynomial.C u) +
              Polynomial.C ((F_u' / (2 * y₀)) ^ 2) * (Polynomial.X - Polynomial.C u) ^ 2 := by
            dsimp only [H]
            simp only [map_mul, map_pow, map_ofNat]
            ring
        _ = Polynomial.C F_u + Polynomial.C F_u' * (Polynomial.X - Polynomial.C u) +
              Polynomial.C (F_u' ^ 2 / (4 * F_u)) * (Polynomial.X - Polynomial.C u) ^ 2 := by
            rw [hy0, hc2, hc3]
    have hpoly : curvePoly45 ℚ - (Polynomial.C F_u + Polynomial.C F_u' * (Polynomial.X -
        Polynomial.C u)) =
        (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u) *
          (Polynomial.C 5 * (Polynomial.X ^ 3 + Polynomial.C (2 * u) * Polynomial.X ^ 2 +
            Polynomial.C (3 * u ^ 2 - 5) * Polynomial.X + Polynomial.C (4 * u ^ 3 - 10 * u))) := by
      rw [hFu_val, hFud_val]
      simp only [curvePoly45, polyF45, map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [ha, hH2]
    dsimp only [Q₁]
    linear_combination hpoly
  have hred2 : IsReducedMumford45 (a * a) H :=
    ⟨haa_monic, by omega, haa_deg_lt, haa_dvd⟩
  have h4Fu : 4 * F_u ≠ 0 := mul_ne_zero (by norm_num) hFu
  have hrab : rkummerRat45 a b = ![0, 1, u, u ^ 2] := by
    simp only [rkummerRat45, hdeg, Nat.add_one_ne_zero, ↓reduceIte]
    rfl
  have haa_eq : a * a = Polynomial.X ^ 2 - Polynomial.C (2 * u) * Polynomial.X +
      Polynomial.C (u ^ 2) := by
    rw [ha]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have H_eq : H = Polynomial.C (F_u' / (2 * y₀)) * Polynomial.X +
      Polynomial.C (y₀ - u * (F_u' / (2 * y₀))) := by
    dsimp only [H]
    simp only [map_sub, map_mul]
    ring
  have haa_c1 : (a * a).coeff 1 = -(2 * u) := by
    rw [haa_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have haa_c0 : (a * a).coeff 0 = u ^ 2 := by
    rw [haa_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have H_c1 : H.coeff 1 = F_u' / (2 * y₀) := by
    rw [H_eq]
    simp
  have hraaH : rkummerRat45 (a * a) H =
      ![1, 2 * u, u ^ 2, (1 / 5 : ℚ) * (F_u' / (2 * y₀)) ^ 2 - (2 * u) * ((2 * u) ^ 2 - u ^ 2 -
        5)] := by
    simp only [rkummerRat45, haa_deg, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
      haa_c1, haa_c0, H_c1, neg_neg]
  have hkummer : ∀ i : Fin 4, 5 * rkummerDeltaR45 (rkummerRat45 a b) i =
      (4 * F_u) * rkummerRat45 (a * a) H i := by
    intro i
    rw [hrab, hraaH]
    fin_cases i
    · simp only [rkummerDeltaR45, rkummerDelta1R45, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hFu_val]
      ring
    · simp only [rkummerDeltaR45, rkummerDelta2R45, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hFu_val]
      ring
    · simp only [rkummerDeltaR45, rkummerDelta3R45, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hFu_val]
      ring
    · simp only [rkummerDeltaR45, rkummerDelta4R45, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [hc3]
      have hcancel : (4 * F_u) *
          ((1 / 5 : ℚ) * (F_u' ^ 2 / (4 * F_u)) - 2 * u * ((2 * u) ^ 2 - u ^ 2 - 5)) =
          (1 / 5 : ℚ) * F_u' ^ 2 - 8 * F_u * u * (3 * u ^ 2 - 5) := by
        field_simp [hFu]
        ring
      rw [hcancel, hFu_val, hFud_val]
      ring
  exact ⟨⟨ha, hb, hy0, hFu, h2y0⟩, ⟨ha_div_Hb, hred2⟩, ⟨h4Fu, hkummer⟩⟩

end SingmastersConjecture
