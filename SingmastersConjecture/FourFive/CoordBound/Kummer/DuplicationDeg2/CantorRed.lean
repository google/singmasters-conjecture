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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Deg4Reduction

/-!
# Degree-2 Cantor Doubling Reduction (Pillar 5)

Proves `kummer45_dup_deg2_cantor_red`: nonvanishing of the doubling resultant `D_h`, Hensel lift
polynomial `H`, single Cantor reduction step `(a_red, (-H) %ₘ a_red)`, and explicit rational
Biquadratic/Kummer formula matching `cantorAdd45 D D`.
-/

@[expose] public section

namespace SingmastersConjecture

open Polynomial

private lemma match_deg4_quad_aux
    (D' E₁' E₂' E₃' E₄' c₃' c₂' c₁' c₀' q₂' q₁' q₀' z₁' z₂' z₃' : ℚ)
    (hz1' : z₁' = c₃' ^ 2) (hz2' : z₂' = 5 * D' ^ 2 - 2 * c₃' * c₂' - E₁' * c₃' ^ 2)
    (hz3' : z₃' = c₂' ^ 2 + 2 * c₃' * c₁' - E₁' * z₂' - E₂' * c₃' ^ 2)
    (heq : (C c₃' * X ^ 3 + C c₂' * X ^ 2 + C c₁' * X + C c₀') ^ 2 - C D' ^ 2 * curvePoly45 ℚ =
      (X ^ 4 - C E₁' * X ^ 3 + C E₂' * X ^ 2 - C E₃' * X + C E₄') *
        (C q₂' * X ^ 2 + C q₁' * X + C q₀')) :
    C q₂' * X ^ 2 + C q₁' * X + C q₀' = C z₁' * X ^ 2 - C z₂' * X + C z₃' := by
  have hexp : (C c₃' * X ^ 3 + C c₂' * X ^ 2 + C c₁' * X + C c₀') ^ 2 - C D' ^ 2 * curvePoly45 ℚ -
      (X ^ 4 - C E₁' * X ^ 3 + C E₂' * X ^ 2 - C E₃' * X + C E₄') *
        (C q₂' * X ^ 2 + C q₁' * X + C q₀') =
      C (c₃' ^ 2 - q₂') * X ^ 6 + C (2 * c₃' * c₂' - 5 * D' ^ 2 - (q₁' - E₁' * q₂')) * X ^ 5 +
      C (c₂' ^ 2 + 2 * c₃' * c₁' - (q₀' - E₁' * q₁' + E₂' * q₂')) * X ^ 4 +
      C (2 * c₃' * c₀' + 2 * c₂' * c₁' + 25 * D' ^ 2 - (-E₁' * q₀' + E₂' * q₁' - E₃' * q₂')) *
        X ^ 3 +
      C (c₁' ^ 2 + 2 * c₂' * c₀' - (E₂' * q₀' - E₃' * q₁' + E₄' * q₂')) * X ^ 2 +
      C (2 * c₁' * c₀' - 20 * D' ^ 2 - (-E₃' * q₀' + E₄' * q₁')) * X +
      C (c₀' ^ 2 - 25 * D' ^ 2 - E₄' * q₀') := by
    simp only [curvePoly45, polyF45, C_add, C_sub, C_mul, C_neg, C_pow, map_ofNat]; ring
  have heq0 : _ = (0 : (ℚ)[X]) := sub_eq_zero.mpr heq; rw [hexp] at heq0
  have hc6 : c₃' ^ 2 - q₂' = 0 := by
    have h := congrArg (coeff · 6) heq0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h; norm_num at h; exact h
  have hc5 : 2 * c₃' * c₂' - 5 * D' ^ 2 - (q₁' - E₁' * q₂') = 0 := by
    have h := congrArg (coeff · 5) heq0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h; norm_num at h; exact h
  have hc4 : c₂' ^ 2 + 2 * c₃' * c₁' - (q₀' - E₁' * q₁' + E₂' * q₂') = 0 := by
    have h := congrArg (coeff · 4) heq0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h; norm_num at h; exact h
  have hq2 : q₂' = z₁' := by rw [hz1']; linarith only [hc6]
  have hq1 : q₁' = -z₂' := by rw [hz2']; linear_combination -hc5 - E₁' * hc6
  have hq0 : q₀' = z₃' := by rw [hz3']; linear_combination -hc4 + E₁' * hq1 + E₂' * hc6
  rw [hq2, hq1, hq0, C_neg]; ring

private lemma dup_cantor_eq_gen_aux {D : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2)
    (hdeg : D.1.natDegree = 2) (a_r : (ℚ)[X]) (D_h' ℓ' c₃' c₂' c₁' c₀' : ℚ)
    (hD'_ne : D_h' ≠ 0) (hℓ'_ne : ℓ' ≠ 0) (ha_monic : a_r.Monic)
    (hcop : IsCoprime D.1 (D.2 + D.2))
    (hdiv : D.1 ∣ (C c₃' * X ^ 3 + C c₂' * X ^ 2 + C c₁' * X + C c₀') - C D_h' * D.2)
    (hfac : (C D_h'⁻¹ * (C c₃' * X ^ 3 + C c₂' * X ^ 2 + C c₁' * X + C c₀')) ^ 2 - curvePoly45 ℚ =
      D.1 ^ 2 * (C ℓ' * a_r)) :
    cantorAdd45 D D = (a_r, (-(C D_h'⁻¹ * (C c₃' * X ^ 3 + C c₂' * X ^ 2 + C c₁' * X + C c₀'))) %ₘ
      a_r) := by
  set H_num' := C c₃' * X ^ 3 + C c₂' * X ^ 2 + C c₁' * X + C c₀'
  set H' := C D_h'⁻¹ * H_num'
  have hS := cantor_spec45 hD hD
  have hd_unit : IsUnit (cantor_d45 D D) :=
    hcop.isUnit_of_dvd' hS.2.1 (EuclideanDomain.gcd_dvd_right _ _)
  have hdd_unit := hd_unit.mul hd_unit
  have haa_monic : (D.1 ^ 2).Monic := hD.1.pow 2
  have ha3_eq : cantor_a3_45 D D = D.1 ^ 2 := by
    have hdiv_assoc : Associated ((D.1 * D.1) / (cantor_d45 D D * cantor_d45 D D)) (D.1 ^ 2) :=
      ⟨hdd_unit.unit, by rw [mul_comm, IsUnit.unit_spec,
        EuclideanDomain.mul_div_cancel' hdd_unit.ne_zero (mul_dvd_mul hS.2.1 hS.2.1), sq]⟩
    refine (polyMonic45_eq_of_assoc (fun h0 => ?_) hdiv_assoc).trans
      (polyMonic45_of_monic haa_monic)
    rcases hdiv_assoc with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact haa_monic.ne_zero hu.symm
  have ha_dvd_Hb : D.1 ∣ H' - D.2 := by
    rcases hdiv with ⟨q, hq⟩; refine ⟨C D_h'⁻¹ * q, ?_⟩
    have hm := congrArg (C D_h'⁻¹ * ·) hq
    have hinv : C D_h'⁻¹ * C D_h' = (1 : (ℚ)[X]) := by
      rw [← map_mul, inv_mul_cancel₀ hD'_ne, map_one]
    calc H' - D.2 = C D_h'⁻¹ * H_num' - 1 * D.2 := by simp [H']
      _ = C D_h'⁻¹ * (H_num' - C D_h' * D.2) := by rw [← hinv]; ring
      _ = D.1 * (C D_h'⁻¹ * q) := by rw [hm]; ring
  have ha2_dvd_HF : D.1 ^ 2 ∣ curvePoly45 ℚ - H' ^ 2 :=
    ⟨-(C ℓ' * a_r), by rw [mul_neg, ← hfac, neg_sub]⟩
  have hH_deg : H'.degree < (D.1 ^ 2).degree := by
    rw [degree_eq_natDegree haa_monic.ne_zero, natDegree_pow, hdeg, degree_lt_iff_coeff_zero]
    intro m hm; dsimp only [H', H_num']; simp only [coeff_C_mul, coeff_add, coeff_X_pow, coeff_X,
      coeff_C]; split_ifs <;> first | omega | ring
  have ha_dvd_ad : D.1 / cantor_d45 D D ∣ D.1 :=
    ⟨cantor_d45 D D, by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hS.1 hS.2.1).symm⟩
  have hb3_eq_H : cantor_b3_45 D D = H' := by
    have huniq := cantor_b3_unique45 hD hD H' (ha_dvd_ad.trans ha_dvd_Hb)
      (ha_dvd_ad.trans ha_dvd_Hb) (ha3_eq ▸ ha2_dvd_HF)
    rw [ha3_eq, modByMonic_eq_self_45 haa_monic hH_deg] at huniq; exact huniq.symm
  rw [cantorAdd45_eq, if_neg (by rw [ha3_eq, natDegree_pow, hdeg]; omega), hb3_eq_H, ha3_eq]
  have hquot_eq : (curvePoly45 ℚ - H' ^ 2) / D.1 ^ 2 = C (-ℓ') * a_r :=
    mul_left_cancel₀ haa_monic.ne_zero
      (by rw [EuclideanDomain.mul_div_cancel' haa_monic.ne_zero ha2_dvd_HF, map_neg]
          linear_combination -hfac)
  rw [hquot_eq, polyMonic45_C_mul (neg_ne_zero.mpr hℓ'_ne) ha_monic]

/-- Explicit Cantor doubling reduction for a degree-2 reduced Mumford divisor. -/
theorem kummer45_dup_deg2_cantor_red (D : Polynomial ℚ × Polynomial ℚ)
    (hD : IsMumfordRed45 D.1 D.2) (hdeg : D.1.natDegree = 2) :
    let s₁ : ℚ := -D.1.coeff 1
    let s₂ : ℚ := D.1.coeff 0
    let b₁ : ℚ := D.2.coeff 1
    let b₀ : ℚ := D.2.coeff 0
    let x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
    let N_b : ℚ := b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2
    let D_h : ℚ := 2 * N_b
    let c₃ : ℚ :=
      15 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ - 25 * b₀ + b₁ ^ 3 - 5 * b₁ * s₁ ^ 3 +
        20 * b₁ * s₁ * s₂ + 25 * b₁ * s₁
    let c₂ : ℚ :=
      -b₀ * b₁ ^ 2 - 10 * b₀ * s₁ ^ 3 - 10 * b₀ * s₁ * s₂ - 2 * b₁ ^ 3 * s₁ +
        10 * b₁ * s₁ ^ 4 - 25 * b₁ * s₁ ^ 2 * s₂ - 50 * b₁ * s₁ ^ 2 -
        10 * b₁ * s₂ ^ 2 - 25 * b₁ * s₂
    let c₁ : ℚ :=
      2 * b₀ ^ 2 * b₁ + 3 * b₀ * b₁ ^ 2 * s₁ - 5 * b₀ * s₁ ^ 4 + 35 * b₀ * s₁ ^ 2 * s₂ +
        25 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ ^ 2 - 25 * b₀ * s₂ + b₁ ^ 3 * s₁ ^ 2 +
        3 * b₁ ^ 3 * s₂ - 5 * b₁ * s₁ ^ 5 + 25 * b₁ * s₁ ^ 3 + 30 * b₁ * s₁ * s₂ ^ 2 +
        50 * b₁ * s₁ * s₂
    let E₁ : ℚ := 2 * s₁
    let E₂ : ℚ := s₁ ^ 2 + 2 * s₂
    let z₁ : ℚ := c₃ ^ 2
    let z₂ : ℚ := 5 * D_h ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
    let rest : ℚ :=
      -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_h ^ 2 -
        4 * E₂ * c₂ * c₃ + 25 * D_h ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
    let z₄ : ℚ := W ^ 2 / (5 * D_h ^ 2) + rest
    (2 * b₁ * b₀ =
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 - s₁ * b₁ ^ 2) ∧
    (b₀ ^ 2 =
      -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2) ∧
    D_h ≠ 0 ∧
    b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) ∧
    kummerQuartic45 ![1, s₁, s₂, 5 * x₄] = 0 ∧
    ∃ μ : ℚ, μ ≠ 0 ∧
      ∀ i : Fin 4,
        (![z₁, z₂, z₃, 5 * z₄] : Fin 4 → ℚ) i = μ * kummerVec45 (cantorAdd45 D D) i :=
  by
  intro s₁ s₂ b₁ b₀ x₄ N_b D_h c₃ c₂ c₁ E₁ E₂ z₁ z₂ z₃ W rest z₄
  set a : (ℚ)[X] := D.1; set b : (ℚ)[X] := D.2
  obtain ⟨ha_eq, hb_eq⟩ := deg2_poly_form_45 hD hdeg
  change a = X ^ 2 - C s₁ * X + C s₂ at ha_eq; change b = C b₁ * X + C b₀ at hb_eq
  set E₃ : ℚ := 2 * s₁ * s₂; set E₄ : ℚ := s₂ ^ 2
  have ha2_eq : a ^ 2 = X ^ 4 - C E₁ * X ^ 3 + C E₂ * X ^ 2 - C E₃ * X + C E₄ := by
    rw [ha_eq]; dsimp only [E₁, E₂, E₃, E₄]; simp only [C_add, C_mul, C_pow, map_ofNat]; ring
  set A₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
  set A₀ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
  set q_poly : (ℚ)[X] := C 5 * X ^ 3 + C (5 * s₁) * X ^ 2 + C (5 * s₁ ^ 2 - 5 * s₂ - 25) * X +
    C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)
  set R₁ : ℚ := A₁ - s₁ * b₁ ^ 2 - 2 * b₁ * b₀; set R₀ : ℚ := A₀ + s₂ * b₁ ^ 2 - b₀ ^ 2
  have hF_rem : curvePoly45 ℚ - b ^ 2 - a * q_poly = C R₁ * X + C R₀ := by
    rw [ha_eq, hb_eq]; simp only [q_poly, R₁, R₀, A₁, A₀, curvePoly45, polyF45, C_add, C_sub, C_mul,
      C_neg, C_pow, map_ofNat]; ring
  have hrem_zero : C R₁ * X + C R₀ = 0 := by
    apply eq_zero_of_dvd_of_degree_lt (hF_rem ▸ dvd_sub hD.2.2.2 (dvd_mul_right a q_poly))
    rw [degree_eq_natDegree hD.1.ne_zero, hdeg, degree_lt_iff_coeff_zero]; intro n hn
    simp [coeff_X, coeff_C, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
  have hR1_zero : R₁ = 0 := by simpa using congrArg (coeff · 1) hrem_zero
  have hR0_zero : R₀ = 0 := by simpa using congrArg (coeff · 0) hrem_zero
  have hR1 : 2 * b₁ * b₀ = 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 +
      25 * s₂ + 20 - s₁ * b₁ ^ 2 := by dsimp only [R₁, A₁] at hR1_zero; linarith only [hR1_zero]
  have hR0 : b₀ ^ 2 = -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2 := by
    dsimp only [R₀, A₀] at hR0_zero; linarith only [hR0_zero]
  have hF_eq : curvePoly45 ℚ = b ^ 2 + a * q_poly := by
    linear_combination (hF_rem.trans hrem_zero)
  have hNb_ne : N_b ≠ 0 := fun hNb0 => by
    by_cases hb1 : b₁ = 0
    · have hb0 : b₀ = 0 := sq_eq_zero_iff.mp
        (by dsimp only [N_b] at hNb0; rw [hb1] at hNb0; linarith)
      have hb_zero : b = 0 := by rw [hb_eq, hb1, hb0]; simp
      have ha_ni : ¬IsUnit a := fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega
      rcases WfDvdMonoid.exists_irreducible_factor ha_ni hD.1.ne_zero with ⟨g, hg_irr, hg_dvd⟩
      exact no_dvd_polyF45_deg_le_four_45 hg_irr (hg_dvd.trans (polyF45_dvd_of_curvePoly_dvd_45
        (by simpa [hb_zero] using hD.2.2.2)))
        (by have := natDegree_le_of_dvd hg_dvd hD.1.ne_zero; omega)
    · set r : ℚ := -b₀ / b₁
      have hb_eval : b.eval r = 0 := by rw [hb_eq]; simp [r]; field_simp [hb1]; ring
      have ha_eval : a.eval r = 0 := by
        rw [ha_eq]; simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, r]
        rw [show (-b₀ / b₁) ^ 2 - s₁ * (-b₀ / b₁) + s₂ = N_b / b₁ ^ 2 by
          dsimp only [N_b]; field_simp [hb1]; ring, hNb0, zero_div]
      exact polyF45_eval_ne_zero_45 r <| by
        have hev := congrArg (eval r) hF_eq
        simp only [curvePoly45, eval_mul, eval_ofNat, eval_add, eval_pow, hb_eval, ha_eval,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at hev
        linarith only [hev]
  have hDh_ne : D_h ≠ 0 := mul_ne_zero (by norm_num) hNb_ne
  have hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) := by dsimp only [x₄]; ring
  have hK : kummerQuartic45 ![1, s₁, s₂, 5 * x₄] = 0 := by
    rw [show kummerQuartic45 ![1, s₁, s₂, 5 * x₄] = R₁ ^ 2 + 4 * b₁ * b₀ * R₁ - 4 * b₁ ^ 2 * R₀ by
      dsimp only [kummerQuartic45, R₁, R₀, A₁, A₀, x₄]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring,
      hR1_zero, hR0_zero]
    ring
  set c₀ : ℚ := 2 * b₀ ^ 3 + 2 * b₀ ^ 2 * b₁ * s₁ + b₀ * b₁ ^ 2 * s₂ + 5 * b₀ * s₁ ^ 3 * s₂ -
    20 * b₀ * s₁ * s₂ ^ 2 - 25 * b₀ * s₁ * s₂ - b₁ ^ 3 * s₁ * s₂ + 5 * b₁ * s₁ ^ 4 * s₂ -
    5 * b₁ * s₁ ^ 2 * s₂ ^ 2 - 25 * b₁ * s₁ ^ 2 * s₂ - 10 * b₁ * s₂ ^ 3 - 25 * b₁ * s₂ ^ 2
  set H_num : (ℚ)[X] := C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀
  set qr₁ : ℚ := 15 * s₁ ^ 2 - 10 * s₂ - 25
  set qr₀ : ℚ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 20 * s₁ * s₂ - 25 * s₁
  set q_div : (ℚ)[X] := C 5 * X + C (10 * s₁); set q_rem : (ℚ)[X] := C qr₁ * X + C qr₀
  set L : (ℚ)[X] := -C b₁ * X + C (b₁ * s₁ + b₀); set w₀ : ℚ := -b₁ * qr₁
  set nh₁ : ℚ := 15 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ - 25 * b₀ + b₁ ^ 3 - 5 * b₁ * s₁ ^ 3 +
    20 * b₁ * s₁ * s₂ + 25 * b₁ * s₁
  set nh₀ : ℚ := -b₀ * b₁ ^ 2 + b₀ * (5 * s₁ ^ 3 - 20 * s₁ * s₂ - 25 * s₁) - b₁ ^ 3 * s₁ +
    b₁ * (5 * s₁ ^ 4 - 5 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 - 10 * s₂ ^ 2 - 25 * s₂)
  set n_h : (ℚ)[X] := C nh₁ * X + C nh₀
  have hq_poly_eq : q_poly = a * q_div + q_rem := by
    rw [ha_eq]; dsimp only [q_poly, q_div, q_rem, qr₁, qr₀]
    simp only [C_add, C_sub, C_mul, C_neg, C_pow, map_ofNat]; ring
  have hLb : L * b = -C (b₁ ^ 2) * a + C N_b := by
    rw [ha_eq, hb_eq]; dsimp only [L, N_b]; simp only [C_add, C_mul, C_pow]; ring
  have hLq : L * q_rem = a * C w₀ + n_h := by
    rw [ha_eq]; dsimp only [L, q_rem, w₀, n_h, qr₁, qr₀, nh₁, nh₀]
    simp only [C_add, C_sub, C_mul, C_neg, C_pow, map_ofNat]; ring
  have hH_eq : H_num = C D_h * b + a * n_h := by
    have hc2 : c₂ = nh₀ - s₁ * nh₁ := by dsimp only [c₂, nh₀, nh₁]; ring
    have hc1 : c₁ = D_h * b₁ + s₂ * nh₁ - s₁ * nh₀ := by dsimp only [c₁, D_h, N_b, nh₁, nh₀]; ring
    have hc0 : c₀ = D_h * b₀ + s₂ * nh₀ := by dsimp only [c₀, D_h, N_b, nh₀]; ring
    rw [ha_eq, hb_eq]; dsimp only [H_num, n_h]
    rw [show c₃ = nh₁ from rfl, hc2, hc1, hc0]; simp only [C_add, C_sub, C_mul]; ring
  have hdiv_Hb : a ∣ H_num - C D_h * b := ⟨n_h, by linear_combination hH_eq⟩
  set Q_quad : (ℚ)[X] := n_h ^ 2 - 2 * C D_h * (C (b₁ ^ 2) * q_rem + b * C w₀ + C N_b * q_div)
  have hfac_struct : H_num ^ 2 - C D_h ^ 2 * curvePoly45 ℚ = a ^ 2 * Q_quad := by
    have hD_eq : C D_h = 2 * C N_b := by dsimp only [D_h]; simp only [C_mul, map_ofNat]
    have hbn : b * n_h - C N_b * q_rem = -a * (C (b₁ ^ 2) * q_rem + b * C w₀) := by
      have h0 : L * b * q_rem - b * (L * q_rem) = 0 := by ring
      rw [hLb, hLq] at h0; linear_combination -h0
    calc H_num ^ 2 - C D_h ^ 2 * curvePoly45 ℚ
        = (C D_h * b + a * n_h) ^ 2 - C D_h ^ 2 * (b ^ 2 + a * (a * q_div + q_rem)) := by
          rw [hH_eq, hF_eq, hq_poly_eq]
      _ = a * (a * n_h ^ 2 + 2 * C D_h * (b * n_h - C N_b * q_rem - C N_b * a * q_div)) := by
          rw [hD_eq]; ring
      _ = a ^ 2 * Q_quad := by rw [hbn]; dsimp only [Q_quad]; ring
  set q₂ : ℚ := nh₁ ^ 2
  set q₁ : ℚ := 2 * nh₁ * nh₀ - 2 * D_h * (b₁ ^ 2 * qr₁ + b₁ * w₀ + 5 * N_b)
  set q₀ : ℚ := nh₀ ^ 2 - 2 * D_h * (b₁ ^ 2 * qr₀ + b₀ * w₀ + 10 * N_b * s₁)
  have hQ_eq : Q_quad = C q₂ * X ^ 2 + C q₁ * X + C q₀ := by
    dsimp only [Q_quad, n_h, q_rem, q_div, q₂, q₁, q₀]; rw [hb_eq]
    simp only [C_add, C_sub, C_mul, C_pow, map_ofNat]; ring
  have hfac_H : H_num ^ 2 - C D_h ^ 2 * curvePoly45 ℚ =
      (X ^ 4 - C E₁ * X ^ 3 + C E₂ * X ^ 2 - C E₃ * X + C E₄) *
        (C z₁ * X ^ 2 - C z₂ * X + C z₃) := by
    rw [← ha2_eq, hfac_struct, hQ_eq, match_deg4_quad_aux D_h E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ q₂ q₁ q₀
      z₁ z₂ z₃ rfl rfl rfl (by
        dsimp only [H_num] at hfac_struct; rw [← ha2_eq, ← hQ_eq]; exact hfac_struct)]
  obtain ⟨_, a_red, ℓ, μ, ha_red_monic, ha_red_le, hℓ_ne, hμ_ne, hfac_red, hz_kummer⟩ :=
    j45_kummer_of_deg4_reduction E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D_h hDh_ne hfac_H
  set H : (ℚ)[X] := C D_h⁻¹ * H_num
  have hcop_a_2b : IsCoprime a (b + b) := ⟨C (b₁ ^ 2 / N_b),
    C ((2 * N_b)⁻¹) * (-C b₁ * X + C (b₁ * s₁ + b₀)), by
    have h2 : C ((2 * N_b)⁻¹) * (2 : (ℚ)[X]) = C (N_b⁻¹) := by
      rw [show (2 : (ℚ)[X]) = C 2 from rfl, ← map_mul]; congr 1; field_simp [hNb_ne]
    calc C (b₁ ^ 2 / N_b) * a + C ((2 * N_b)⁻¹) * L * (b + b)
        = C (N_b⁻¹) * (C (b₁ ^ 2) * a) + (C ((2 * N_b)⁻¹) * 2) * (L * b) := by
          rw [show C (b₁ ^ 2 / N_b) = C N_b⁻¹ * C (b₁ ^ 2) by
            rw [← map_mul]; congr 1; field_simp [hNb_ne]]; ring
      _ = C (N_b⁻¹) * (C (b₁ ^ 2) * a + L * b) := by rw [h2]; ring
      _ = C (N_b⁻¹) * C N_b := by rw [hLb]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hNb_ne, map_one]⟩
  have hcantor_eq : cantorAdd45 D D = (a_red, (-H) %ₘ a_red) :=
    dup_cantor_eq_gen_aux hD hdeg a_red D_h ℓ c₃ c₂ c₁ c₀ hDh_ne hℓ_ne ha_red_monic hcop_a_2b
      hdiv_Hb (by rw [← ha2_eq] at hfac_red; exact hfac_red)
  have ha_pos : a_red.natDegree = 1 ∨ a_red.natDegree = 2 := by
    by_contra h0
    have hdeg_rhs : (a ^ 2 * (C ℓ * a_red)).natDegree ≤ 4 := by
      have h1 : (C ℓ * a_red).natDegree = 0 := by rw [natDegree_C_mul hℓ_ne]; omega
      rw [natDegree_mul (hD.1.pow 2).ne_zero (mul_ne_zero (C_ne_zero.mpr hℓ_ne)
        ha_red_monic.ne_zero), natDegree_pow, hdeg, h1]
    have hH_exp : H = C (c₃ / D_h) * X ^ 3 + C (c₂ / D_h) * X ^ 2 +
        C (c₁ / D_h) * X + C (c₀ / D_h) := by
      dsimp only [H, H_num]; simp only [div_eq_inv_mul, C_mul]; ring
    rw [← ha2_eq] at hfac_red
    by_cases hc3 : c₃ = 0
    · have h5 := congrArg (coeff · 5) hfac_red.symm
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (a ^ 2 * (C ℓ * a_red)).natDegree < 5),
        coeff_sub, hH_exp, hc3, zero_div, map_zero, zero_mul, zero_add] at h5
      have hsq : ((C (c₂ / D_h) * X ^ 2 + C (c₁ / D_h) * X + C (c₀ / D_h)) ^ 2).natDegree < 5 := by
        compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt hsq, zero_sub, curvePoly45, polyF45] at h5
      simp [coeff_X_pow, coeff_X] at h5
    · have h6 := congrArg (coeff · 6) hfac_red.symm
      have hF6 : (curvePoly45 ℚ).natDegree < 6 := by
        simp only [curvePoly45, polyF45]; compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (a ^ 2 * (C ℓ * a_red)).natDegree < 6),
        coeff_sub, coeff_eq_zero_of_natDegree_lt hF6, sub_zero, hH_exp] at h6
      set r_l := C (c₂ / D_h) * X ^ 2 + C (c₁ / D_h) * X + C (c₀ / D_h)
      have hrem : (2 * C (c₃ / D_h) * X ^ 3 * r_l + r_l ^ 2).natDegree < 6 := by
        dsimp only [r_l]; compute_degree!
      have hsq : (C (c₃ / D_h) * X ^ 3 + C (c₂ / D_h) * X ^ 2 + C (c₁ / D_h) * X +
          C (c₀ / D_h)) ^ 2 = C ((c₃ / D_h) ^ 2) * X ^ 6 +
            (2 * C (c₃ / D_h) * X ^ 3 * r_l + r_l ^ 2) := by
        dsimp [r_l]; rw [C_pow]; ring
      rw [hsq, coeff_add, coeff_eq_zero_of_natDegree_lt hrem, add_zero, coeff_C_mul,
        coeff_X_pow_self, mul_one] at h6
      exact pow_ne_zero 2 (div_ne_zero hc3 hDh_ne) h6.symm
  refine ⟨hR1, hR0, hDh_ne, hb1sq, hK, μ, hμ_ne, fun i => ?_⟩
  rw [hcantor_eq]
  have hS : (![1, 1, 1, 5] : Fin 4 → ℚ) i * rkummerRat45 a_red ((-H) %ₘ a_red) i =
      kummerVec45 (a_red, (-H) %ₘ a_red) i := by
    rcases ha_pos with hd | hd <;> fin_cases i <;>
      (simp [rkummerRat45, kummerVec45, hd]; try ring)
  have hzi := hz_kummer i
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · change (1 : ℚ) * _ = _ at hS; rw [one_mul] at hS; change z₁ = _ at hzi; change z₁ = _
    rw [← hS, ← hzi]
  · change (1 : ℚ) * _ = _ at hS; rw [one_mul] at hS; change z₂ = _ at hzi; change z₂ = _
    rw [← hS, ← hzi]
  · change (1 : ℚ) * _ = _ at hS; rw [one_mul] at hS; change z₃ = _ at hzi; change z₃ = _
    rw [← hS, ← hzi]
  · change (5 : ℚ) * _ = _ at hS; change z₄ = _ at hzi; change 5 * z₄ = _
    have h5 := congrArg (5 * ·) hzi; rw [← hS, mul_left_comm, ← h5]

end SingmastersConjecture
