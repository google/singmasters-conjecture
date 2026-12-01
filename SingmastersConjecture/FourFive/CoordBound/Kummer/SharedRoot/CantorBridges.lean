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
# Shared-Root Degree-2 Cantor Bridges (Pillar 5)

Proves `kummer45_shared_root_cantor_bridges`: Cantor composition/reduction bridges for shared-root
degree-2 Mumford divisors, reusing `j45_kummer_of_deg4_reduction`.
-/

@[expose] public section

namespace SingmastersConjecture

open Polynomial

/-- Cantor composition and degree-4 reduction bridges for shared-root degree-2 divisors. -/
theorem kummer45_shared_root_cantor_bridges :
    let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]
    let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v i => wsc i * v i
    Irreducible (polyF45 ℚ) ∧
    (∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ)
        (_h₁ : IsMumfordRed45 D₁.1 D₁.2) (_h₂ : IsMumfordRed45 D₂.1 D₂.2)
        (r v₁ v₂ : ℚ) (H : Polynomial ℚ),
        D₁.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₁) →
        D₂.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₂) →
        Associated (EuclideanDomain.gcd (EuclideanDomain.gcd D₁.1 D₂.1) (D₁.2 + D₂.2))
          (Polynomial.X - Polynomial.C r) →
        H.degree < ((2 : ℕ) : WithBot ℕ) →
        Polynomial.X - Polynomial.C v₁ ∣ H - D₁.2 →
        Polynomial.X - Polynomial.C v₂ ∣ H - D₂.2 →
        (Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂) ∣ curvePoly45 ℚ -
          H ^ 2 →
        cantorAdd45 D₁ D₂ = ((Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂),
          H)) ∧
    (∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ)
        (_h₁ : IsMumfordRed45 D₁.1 D₁.2) (_h₂ : IsMumfordRed45 D₂.1 D₂.2)
        (E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D_den : ℚ) (H_num : Polynomial ℚ),
        IsUnit (EuclideanDomain.gcd (EuclideanDomain.gcd D₁.1 D₂.1) (D₁.2 + D₂.2)) →
        D_den ≠ 0 →
        D₁.1 * D₂.1 = Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
          Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄ →
        H_num = Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
          Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ →
        D₁.1 ∣ H_num - Polynomial.C D_den * D₁.2 →
        D₂.1 ∣ H_num - Polynomial.C D_den * D₂.2 →
        let z₁ : ℚ := c₃ ^ 2
        let z₂ : ℚ := 5 * D_den ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
        let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
        let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
        let rest : ℚ :=
          -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_den ^ 2 -
            4 * E₂ * c₂ * c₃ + 25 * D_den ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
        let z₄ : ℚ := W ^ 2 / (5 * D_den ^ 2) + rest
        let z : Fin 4 → ℚ := ![z₁, z₂, z₃, z₄]
        H_num ^ 2 - Polynomial.C D_den ^ 2 * curvePoly45 ℚ =
          (D₁.1 * D₂.1) * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
            Polynomial.C z₃) →
        ∃ μ : ℚ, μ ≠ 0 ∧ ∀ i : Fin 4, S z i = μ * kummerVec45 (cantorAdd45 D₁ D₂) i) := by
  let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]
  let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v i => wsc i * v i
  have hS_rat : ∀ (a b : (ℚ)[X]), (a.natDegree = 1 ∨ a.natDegree = 2) →
      S (rkummerRat45 a b) = kummerVec45 (a, b) := fun a b hdeg => by
    rcases hdeg with h1 | h2
    · ext i; fin_cases i <;> simp [S, wsc, rkummerRat45, kummerVec45, h1]
    · ext i; fin_cases i <;> simp [S, wsc, rkummerRat45, kummerVec45, h2]; ring
  refine ⟨irred_polyF45_45, fun D₁ D₂ h₁ h₂ => cantorAdd45_cancel_lin h₁ h₂, ?_⟩
  intro D₁ D₂ h₁ h₂ E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D_den H_num hd_unit hD_ne hA hH hd1 hd2
    z₁ z₂ z₃ W rest z₄ z hfac
  have hred4 := j45_kummer_of_deg4_reduction E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D_den hD_ne
  dsimp only at hred4
  have hfac' :
      (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀) ^ 2 - C D_den ^ 2 * curvePoly45 ℚ =
      (X ^ 4 - C E₁ * X ^ 3 + C E₂ * X ^ 2 - C E₃ * X + C E₄) *
      (C (c₃ ^ 2) * X ^ 2 - C (5 * D_den ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2) * X +
        C (c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * (5 * D_den ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2) -
          E₂ * c₃ ^ 2)) := by rw [← hH, ← hA]; exact hfac
  obtain ⟨_, a_red, ℓ, μ, ha_mon, _, hℓ_ne, hμ_ne, hH_fac, hz_eq⟩ := hred4 hfac'
  rw [← hH, ← hA] at hH_fac
  rw [← hH] at hz_eq
  set b3_c := C D_den⁻¹ * H_num
  have hspec := cantor_spec45 h₁ h₂
  have hprod_mon : (D₁.1 * D₂.1).Monic := h₁.1.mul h₂.1
  change IsUnit (cantor_d45 D₁ D₂) at hd_unit
  have ha3_eq : cantor_a3_45 D₁ D₂ = D₁.1 * D₂.1 := by
    have hdd := hd_unit.mul hd_unit
    have hass : Associated ((D₁.1 * D₂.1) / (cantor_d45 D₁ D₂ * cantor_d45 D₁ D₂))
        (D₁.1 * D₂.1) := ⟨hdd.unit, by
      rw [mul_comm, hdd.unit_spec,
        EuclideanDomain.mul_div_cancel' (mul_ne_zero hspec.1 hspec.1)
          (mul_dvd_mul hspec.2.1 hspec.2.2.1)]⟩
    exact (polyMonic45_eq_of_assoc (fun h0 =>
      hprod_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hass.dvd))) hass).trans
      (polyMonic45_of_monic hprod_mon)
  have ha3_deg : (D₁.1 * D₂.1).natDegree = 4 := by
    have heq : D₁.1 * D₂.1 = X ^ 4 + (-C E₁ * X ^ 3 + C E₂ * X ^ 2 - C E₃ * X + C E₄) := by
      rw [hA]; ring
    have hlow : (-C E₁ * X ^ 3 + C E₂ * X ^ 2 - C E₃ * X + C E₄).natDegree < 4 := by compute_degree!
    rw [heq, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hlow),
      natDegree_X_pow]
  have hinv_c : C D_den⁻¹ * C D_den = (1 : (ℚ)[X]) := by
    rw [← C_mul, inv_mul_cancel₀ hD_ne, map_one]
  have hdiv : ∀ (A B : (ℚ)[X]), cantor_d45 D₁ D₂ ∣ A → A ∣ H_num - C D_den * B →
      A / cantor_d45 D₁ D₂ ∣ b3_c - B := fun A B hda hAB => by
    have h1 : A / cantor_d45 D₁ D₂ ∣ A := ⟨cantor_d45 D₁ D₂, by
      rw [mul_comm, EuclideanDomain.mul_div_cancel' hspec.1 hda]⟩
    have hsub : b3_c - B = C D_den⁻¹ * (H_num - C D_den * B) := by
      dsimp only [b3_c]; rw [mul_sub, ← mul_assoc, hinv_c, one_mul]
    rw [hsub]; exact dvd_mul_of_dvd_right (h1.trans hAB) _
  have hF_sub : curvePoly45 ℚ - b3_c ^ 2 = (D₁.1 * D₂.1) * (C (-ℓ) * a_red) := by
    rw [map_neg]; linear_combination -hH_fac
  have hb3_F : cantor_a3_45 D₁ D₂ ∣ curvePoly45 ℚ - b3_c ^ 2 :=
    ⟨C (-ℓ) * a_red, by rw [ha3_eq, hF_sub]⟩
  have hb3_lt : b3_c.degree < (cantor_a3_45 D₁ D₂).degree := by
    rw [ha3_eq, degree_eq_natDegree hprod_mon.ne_zero, ha3_deg, degree_lt_iff_coeff_zero]
    intro m hm; dsimp only [b3_c]; rw [hH]
    simp [coeff_X_pow, coeff_X, coeff_C, show m ≠ 3 by omega, show m ≠ 2 by omega,
      show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega]
  have hb3_eq : cantor_b3_45 D₁ D₂ = b3_c := by
    have hu := cantor_b3_unique45 h₁ h₂ b3_c (hdiv _ _ hspec.2.1 hd1)
      (hdiv _ _ hspec.2.2.1 hd2) hb3_F
    rwa [modByMonic_eq_self_45 (ha3_eq ▸ hprod_mon) hb3_lt, eq_comm] at hu
  have hquot_red : (curvePoly45 ℚ - b3_c ^ 2) / (D₁.1 * D₂.1) = C (-ℓ) * a_red :=
    mul_left_cancel₀ hprod_mon.ne_zero <| by
      rw [EuclideanDomain.mul_div_cancel' hprod_mon.ne_zero (ha3_eq ▸ hb3_F), hF_sub]
  have hared_eq : polyMonic45 ((curvePoly45 ℚ - b3_c ^ 2) / (D₁.1 * D₂.1)) = a_red := by
    rw [hquot_red]; exact polyMonic45_C_mul (neg_ne_zero.mpr hℓ_ne) ha_mon
  have hadd_eq : cantorAdd45 D₁ D₂ = (a_red, (-b3_c) %ₘ a_red) := by
    rw [cantorAdd45_eq, if_neg (by rw [ha3_eq, ha3_deg]; omega), ha3_eq, hb3_eq, hared_eq]
  have ha_pos : a_red.natDegree = 1 ∨ a_red.natDegree = 2 := by
    by_contra h0
    have hdeg_rhs : ((D₁.1 * D₂.1) * (C (-ℓ) * a_red)).natDegree ≤ 4 := by
      have h1 : (C (-ℓ) * a_red).natDegree = 0 := by
        rw [natDegree_C_mul (neg_ne_zero.mpr hℓ_ne)]; omega
      rw [natDegree_mul hprod_mon.ne_zero (mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hℓ_ne))
        ha_mon.ne_zero), ha3_deg, h1]
    have hb3_exp : b3_c = C (c₃ / D_den) * X ^ 3 + C (c₂ / D_den) * X ^ 2 +
        C (c₁ / D_den) * X + C (c₀ / D_den) := by
      dsimp only [b3_c]; rw [hH]; simp only [div_eq_inv_mul, C_mul]; ring
    by_cases hc3 : c₃ = 0
    · have h5 := congrArg (coeff · 5) hF_sub.symm
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (D₁.1 * D₂.1 * (C (-ℓ) * a_red)).natDegree < 5),
        coeff_sub, hb3_exp, hc3, zero_div, map_zero, zero_mul, zero_add] at h5
      have hsq : ((C (c₂ / D_den) * X ^ 2 + C (c₁ / D_den) * X +
          C (c₀ / D_den)) ^ 2).natDegree < 5 := by compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt hsq, sub_zero, curvePoly45, polyF45] at h5
      simp [coeff_X_pow, coeff_X] at h5
    · have h6 := congrArg (coeff · 6) hF_sub.symm
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (D₁.1 * D₂.1 * (C (-ℓ) * a_red)).natDegree < 6),
        coeff_sub, coeff_eq_zero_of_natDegree_lt (by rw [curvePoly45, polyF45]; compute_degree!),
        zero_sub, hb3_exp] at h6
      set r_l := C (c₂ / D_den) * X ^ 2 + C (c₁ / D_den) * X + C (c₀ / D_den)
      have hrem : (2 * C (c₃ / D_den) * X ^ 3 * r_l + r_l ^ 2).natDegree < 6 := by
        dsimp only [r_l]; compute_degree!
      have hsq : (C (c₃ / D_den) * X ^ 3 + C (c₂ / D_den) * X ^ 2 + C (c₁ / D_den) * X +
          C (c₀ / D_den)) ^ 2 = C ((c₃ / D_den) ^ 2) * X ^ 6 +
            (2 * C (c₃ / D_den) * X ^ 3 * r_l + r_l ^ 2) := by
        dsimp [r_l]; rw [C_pow]; ring
      rw [hsq, coeff_add, coeff_eq_zero_of_natDegree_lt hrem, add_zero, coeff_C_mul,
        coeff_X_pow_self, mul_one] at h6
      exact pow_ne_zero 2 (div_ne_zero hc3 hD_ne) (neg_eq_zero.mp h6.symm)
  refine ⟨μ, hμ_ne, fun i => ?_⟩
  rw [hadd_eq]
  have h2 := congrFun (hS_rat a_red ((-b3_c) %ₘ a_red) ha_pos) i
  dsimp only [S, z, z₁, z₂, z₃, z₄, W, rest] at h2 ⊢
  rw [hz_eq i, mul_left_comm, h2]

end SingmastersConjecture
