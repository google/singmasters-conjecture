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
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CoprimeDeg2.Defs

/-!
# Coprime Degree-2 CRT and Degree-4 Kummer Formula (Pillar 5)

Proves `kummer45_coprime_deg2_crt_and_deg4`: nonvanishing of the resultant `R`, curve relations,
and projective equality of `kummer45CoprimeU4` with `kummerVec45 (cantorAdd45 D (±E))`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Explicit CRT and degree-4 Kummer formula for coprime degree-2 reduced Mumford divisors. -/
theorem kummer45_coprime_deg2_crt_and_deg4 (D E : Polynomial ℚ × Polynomial ℚ)
    (hD : IsMumfordRed45 D.1 D.2) (hE : IsMumfordRed45 E.1 E.2)
    (hdegD : D.1.natDegree = 2) (hdegE : E.1.natDegree = 2)
    (hcop : IsCoprime D.1 E.1) :
    let s₁ : ℚ := -D.1.coeff 1
    let s₂ : ℚ := D.1.coeff 0
    let b₁ : ℚ := D.2.coeff 1
    let b₀ : ℚ := D.2.coeff 0
    let t₁ : ℚ := -E.1.coeff 1
    let t₂ : ℚ := E.1.coeff 0
    let d₁ : ℚ := E.2.coeff 1
    let d₀ : ℚ := E.2.coeff 0
    let R : ℚ := (t₁ - s₁) ^ 2 * s₂ + (t₁ - s₁) * (s₂ - t₂) * s₁ + (s₂ - t₂) ^ 2
    R ≠ 0 ∧
    2 * b₁ * b₀ = 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ + 4) - s₁ * b₁ ^ 2 ∧
    b₀ ^ 2 = 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2 ∧
    2 * d₁ * d₀ = 5 * (t₁ ^ 4 - 3 * t₁ ^ 2 * t₂ + t₂ ^ 2 - 5 * t₁ ^ 2 + 5 * t₂ + 4) - t₁ * d₁ ^ 2 ∧
    d₀ ^ 2 = 5 * (-t₁ ^ 3 * t₂ + 2 * t₁ * t₂ ^ 2 + 5 * t₁ * t₂ + 5) + t₂ * d₁ ^ 2 ∧
    ∃ rp rm : ℚ, rp ≠ 0 ∧ rm ≠ 0 ∧
      (∀ i : Fin 4, kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 i =
        rp * kummerVec45 (cantorAdd45 D E) i) ∧
      (∀ i : Fin 4, kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) i =
        rm * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i) :=
  by
  have hU4_scale : ∀ (R A₂ A₃ C₁ C₂ C₃ : ℚ), R ≠ 0 →
      (C₃ ^ 2 = R ^ 2 * (C₃ / R) ^ 2) ∧
      (A₃ * C₃ ^ 2 - 2 * C₂ * C₃ + 5 * R ^ 2 =
        R ^ 2 * (5 - 2 * (C₃ / R) * (C₂ / R) - (-A₃) * (C₃ / R) ^ 2)) ∧
      ((A₃ ^ 2 - A₂) * C₃ ^ 2 - 2 * A₃ * C₂ * C₃ + 5 * A₃ * R ^ 2 + 2 * C₁ * C₃ + C₂ ^ 2 =
        R ^ 2 * ((C₂ / R) ^ 2 + 2 * (C₃ / R) * (C₁ / R) -
          (-A₃) * (5 - 2 * (C₃ / R) * (C₂ / R) - (-A₃) * (C₃ / R) ^ 2) - A₂ * (C₃ / R) ^ 2)) ∧
      ((A₂ * C₃ ^ 2 - A₃ * C₂ * C₃ - C₁ * C₃ + C₂ ^ 2) ^ 2 / R ^ 2 +
          5 * (A₂ * A₃ * C₃ ^ 2 - 4 * A₂ * C₂ * C₃ + 5 * A₂ * R ^ 2 +
            A₃ * C₂ ^ 2 + 5 * A₃ * C₃ ^ 2 + 2 * C₁ * C₂ - 10 * C₂ * C₃ + 25 * R ^ 2) =
        R ^ 2 * (((-A₃) * (C₂ / R) * (C₃ / R) + A₂ * (C₃ / R) ^ 2 - (C₁ / R) * (C₃ / R) +
          (C₂ / R) ^ 2) ^ 2 +
          5 * (-(-A₃) * A₂ * (C₃ / R) ^ 2 - (-A₃) * (C₂ / R) ^ 2 - 5 * (-A₃) * (C₃ / R) ^ 2 +
            5 * A₂ -
            4 * A₂ * (C₂ / R) * (C₃ / R) + 25 + 2 * (C₁ / R) * (C₂ / R) -
              10 * (C₂ / R) * (C₃ / R)))) := by
    intro R A₂ A₃ C₁ C₂ C₃ hR
    refine ⟨by field_simp [hR], by field_simp [hR]; ring, by field_simp [hR]; ring,
        by field_simp [hR]; ring⟩
  dsimp only
  set s₁ : ℚ := -D.1.coeff 1
  set s₂ : ℚ := D.1.coeff 0
  set b₁ : ℚ := D.2.coeff 1
  set b₀ : ℚ := D.2.coeff 0
  set t₁ : ℚ := -E.1.coeff 1
  set t₂ : ℚ := E.1.coeff 0
  set d₁ : ℚ := E.2.coeff 1
  set d₀ : ℚ := E.2.coeff 0
  set al₁ : ℚ := t₁ - s₁
  set al₀ : ℚ := s₂ - t₂
  set R : ℚ := al₁ ^ 2 * s₂ + al₁ * al₀ * s₁ + al₀ ^ 2
  have hunpack_deg2 : ∀ (a b : Polynomial ℚ), IsMumfordRed45 a b → a.natDegree = 2 →
      let u₁ := -a.coeff 1
      let u₂ := a.coeff 0
      let v₁ := b.coeff 1
      let v₀ := b.coeff 0
      a = Polynomial.X ^ 2 - Polynomial.C u₁ * Polynomial.X + Polynomial.C u₂ ∧
      b = Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ ∧
      2 * v₁ * v₀ = 5 * (u₁ ^ 4 - 3 * u₁ ^ 2 * u₂ + u₂ ^ 2 - 5 * u₁ ^ 2 + 5 * u₂ +
        4) - u₁ * v₁ ^ 2 ∧
      v₀ ^ 2 = 5 * (-u₁ ^ 3 * u₂ + 2 * u₁ * u₂ ^ 2 + 5 * u₁ * u₂ + 5) + u₂ * v₁ ^ 2 := by
    intro a b hred hdeg
    dsimp only
    set u₁ := -a.coeff 1
    set u₂ := a.coeff 0
    set v₁ := b.coeff 1
    set v₀ := b.coeff 0
    have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C u₁ * Polynomial.X + Polynomial.C u₂ := by
      ext n
      match n with
      | 0 => simp [u₂]
      | 1 => simp [u₁]
      | 2 =>
        have hlc : a.coeff 2 = 1 := by rw [← hdeg]; exact hred.1.leadingCoeff
        simp [hlc]
      | n + 3 =>
        have hlt : a.natDegree < n + 3 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_X_pow]
    have hb_eq : b = Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀ := by
      have ha_deg : a.degree = 2 := by
        rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg]; rfl
      have hb_lt : b.degree < 2 := ha_deg ▸ hred.2.2.1
      ext n
      match n with
      | 0 => simp [v₀]
      | 1 => simp [v₁]
      | n + 2 =>
        have hlt : b.degree < (n + 2 : ℕ) :=
          lt_of_lt_of_le hb_lt (by exact_mod_cast (by omega : 2 ≤ n + 2))
        simp [Polynomial.coeff_eq_zero_of_degree_lt hlt]
    let q₂ : ℚ := 5 * u₁
    let q₁ : ℚ := 5 * u₁ ^ 2 - 5 * u₂ - 25
    let q₀ : ℚ := u₁ * q₁ - u₂ * q₂ - v₁ ^ 2
    let q : Polynomial ℚ :=
      Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C q₂ * Polynomial.X ^ 2 +
        Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
    have hrem : (curvePoly45 ℚ - b ^ 2) - a * q =
        Polynomial.C (5 * (u₁ ^ 4 - 3 * u₁ ^ 2 * u₂ + u₂ ^ 2 - 5 * u₁ ^ 2 + 5 * u₂ + 4) -
          u₁ * v₁ ^ 2 - 2 * v₁ * v₀) * Polynomial.X +
        Polynomial.C (5 * (-u₁ ^ 3 * u₂ + 2 * u₁ * u₂ ^ 2 + 5 * u₁ * u₂ + 5) +
          u₂ * v₁ ^ 2 - v₀ ^ 2) := by
      rw [ha_eq, hb_eq]
      simp only [curvePoly45, polyF45, q, q₂, q₁, q₀, map_add, map_sub, map_mul, map_pow,
        map_ofNat, map_neg]
      ring
    have hdvd : a ∣ (curvePoly45 ℚ - b ^ 2) - a * q := dvd_sub hred.2.2.2 (dvd_mul_right a q)
    have hdeg_lt : ((curvePoly45 ℚ - b ^ 2) - a * q).degree < a.degree := by
      have ha_deg : a.degree = 2 := by
        rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg]; rfl
      rw [hrem, ha_deg]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        calc (Polynomial.C _).degree + Polynomial.X.degree ≤ 0 + 1 :=
              add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
          _ < 2 := by decide
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hzero : (curvePoly45 ℚ - b ^ 2) - a * q = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
    rw [hrem] at hzero
    have hc1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hzero
    have hc0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hzero
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      Polynomial.coeff_zero, mul_one, mul_zero, add_zero, zero_add, ite_true, ite_false,
      Nat.one_ne_zero] at hc1 hc0
    exact ⟨ha_eq, hb_eq, by linarith, by linarith⟩
  rcases hunpack_deg2 D.1 D.2 hD hdegD with ⟨hD1_eq, hD2_eq, hD_eq1, hD_eq2⟩
  rcases hunpack_deg2 E.1 E.2 hE hdegE with ⟨hE1_eq, hE2_eq, hE_eq1, hE_eq2⟩
  change D.1 = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ at hD1_eq
  change D.2 = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ at hD2_eq
  change E.1 = Polynomial.X ^ 2 - Polynomial.C t₁ * Polynomial.X + Polynomial.C t₂ at hE1_eq
  change E.2 = Polynomial.C d₁ * Polynomial.X + Polynomial.C d₀ at hE2_eq
  have hdiv_exact : ∀ (a b c : Polynomial ℚ), a ≠ 0 → b = a * c → b / a = c := by
    intro a b c ha hbc
    apply mul_left_cancel₀ ha
    rw [EuclideanDomain.mul_div_cancel' ha ⟨c, hbc⟩, hbc]
  let U₂ : Polynomial ℚ := Polynomial.C al₁ * Polynomial.X - Polynomial.C (al₀ + al₁ * s₁)
  let U₁ : Polynomial ℚ := Polynomial.C (-al₁) * Polynomial.X + Polynomial.C (al₀ + al₁ * t₁)
  have hbez_R : U₁ * D.1 + U₂ * E.1 = Polynomial.C R := by
    rw [hD1_eq, hE1_eq]
    dsimp only [U₁, U₂, R, al₁, al₀]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg]
    ring
  have hR_ne : R ≠ 0 := by
    intro hR0
    rw [hR0, map_zero] at hbez_R
    have hU2_eq : D.1 * U₁ = E.1 * (-U₂) := by linear_combination hbez_R
    have hdvd_U2 : D.1 ∣ -U₂ := hcop.dvd_of_dvd_mul_left ⟨U₁, hU2_eq.symm⟩
    have hdeg_U2 : (-U₂).degree < D.1.degree := by
      have ha_deg : D.1.degree = 2 := by
        rw [Polynomial.degree_eq_natDegree hD.1.ne_zero, hdegD]; rfl
      rw [ha_deg, Polynomial.degree_neg]
      dsimp only [U₂]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        calc (Polynomial.C al₁).degree + Polynomial.X.degree ≤ 0 + 1 :=
              add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
          _ < 2 := by decide
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hU2_zero : U₂ = 0 :=
        neg_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_U2 hdeg_U2)
    have hal1 : al₁ = 0 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) hU2_zero
      simpa [U₂] using h
    have hal0 : al₀ = 0 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) hU2_zero
      simpa [U₂, hal1] using h
    have hDE_eq : D.1 = E.1 := by
      rw [hD1_eq, hE1_eq]
      have hs1 : t₁ = s₁ := by dsimp only [al₁] at hal1; linarith
      have hs2 : t₂ = s₂ := by dsimp only [al₀] at hal0; linarith
      rw [hs1, hs2]
    rw [hDE_eq] at hcop
    have hu : IsUnit E.1 := isCoprime_self.mp hcop
    have hdeg0 : E.1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hdeg4_extract : ∀ (A H : Polynomial ℚ),
      A.Monic → A.natDegree = 4 → H.natDegree ≤ 3 → A ∣ curvePoly45 ℚ - H ^ 2 →
      let E₁ := -A.coeff 3
      let E₂ := A.coeff 2
      let c₃ := H.coeff 3
      let c₂ := H.coeff 2
      let c₁ := H.coeff 1
      let z₁ := c₃ ^ 2
      let z₂ := 5 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
      let z₃ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
      let W := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
      let rest :=
        -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ -
          4 * E₂ * c₂ * c₃ + 25 + 2 * c₁ * c₂ - 10 * c₂ * c₃
      let z₄ := W ^ 2 + 5 * rest
      ∃ (a_new : Polynomial ℚ) (α : ℚ),
        a_new = polyMonic45 ((curvePoly45 ℚ - H ^ 2) / A) ∧
        α ≠ 0 ∧
        ∀ t : Fin 4, α * kummerVec45 (a_new, (-H) %ₘ a_new) t = ![z₁, z₂, z₃, z₄] t := by
    intro A H hA_mon hA_deg hH_deg hA_dvd
    dsimp only
    set E₁ := -A.coeff 3
    set E₂ := A.coeff 2
    set E₃ := -A.coeff 1
    set E₄ := A.coeff 0
    set c₃ := H.coeff 3
    set c₂ := H.coeff 2
    set c₁ := H.coeff 1
    set c₀ := H.coeff 0
    set z₁ := c₃ ^ 2
    set z₂ := 5 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    set z₃ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    set W := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
    set rest :=
      -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ -
        4 * E₂ * c₂ * c₃ + 25 + 2 * c₁ * c₂ - 10 * c₂ * c₃
    set z₄ := W ^ 2 + 5 * rest
    let Q := -(Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
        Polynomial.C z₃)
    have hA_eq : A = Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
        Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄ := by
      ext n
      rcases lt_or_ge n 5 with hn | hn
      · interval_cases n <;> simp [E₁, E₂, E₃, E₄, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          Polynomial.coeff_C]
        have := hA_mon.coeff_natDegree
        rwa [hA_deg] at this
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
          show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega,
          show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
    have hH_eq : H = Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
      ext n
      rcases lt_or_ge n 4 with hn | hn
      · interval_cases n <;> simp [c₃, c₂, c₁, c₀, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          Polynomial.coeff_C]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
          show n ≠ 3 by omega, show n ≠ 2 by omega,
          show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
    have hF_eq : curvePoly45 ℚ =
        5 * Polynomial.X ^ 5 - 25 * Polynomial.X ^ 3 + 20 * Polynomial.X + 25 := by
      simp only [curvePoly45, polyF45]; ring
    let poly6 (a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ) : Polynomial ℚ :=
      Polynomial.C a₆ * Polynomial.X ^ 6 + Polynomial.C a₅ * Polynomial.X ^ 5 +
      Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
      Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
    have hp6_6 : ∀ a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ, (poly6 a₆ a₅ a₄ a₃ a₂ a₁ a₀).coeff 6 = a₆ := by
      intro a₆ a₅ a₄ a₃ a₂ a₁ a₀
      simp [poly6, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hp6_5 : ∀ a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ, (poly6 a₆ a₅ a₄ a₃ a₂ a₁ a₀).coeff 5 = a₅ := by
      intro a₆ a₅ a₄ a₃ a₂ a₁ a₀
      simp [poly6, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hp6_4 : ∀ a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ, (poly6 a₆ a₅ a₄ a₃ a₂ a₁ a₀).coeff 4 = a₄ := by
      intro a₆ a₅ a₄ a₃ a₂ a₁ a₀
      simp [poly6, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hp6_3 : ∀ a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ, (poly6 a₆ a₅ a₄ a₃ a₂ a₁ a₀).coeff 3 = a₃ := by
      intro a₆ a₅ a₄ a₃ a₂ a₁ a₀
      simp [poly6, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hFH_expand : curvePoly45 ℚ - H ^ 2 =
        poly6 (-c₃ ^ 2) (5 - 2 * c₃ * c₂) (-c₂ ^ 2 - 2 * c₃ * c₁)
          (-25 - 2 * c₃ * c₀ - 2 * c₂ * c₁) (-c₁ ^ 2 - 2 * c₂ * c₀)
          (20 - 2 * c₁ * c₀) (25 - c₀ ^ 2) := by
      rw [hF_eq, hH_eq]
      dsimp only [poly6]
      simp only [map_neg, map_sub, map_mul, map_pow, map_ofNat]
      ring
    rcases hA_dvd with ⟨Q', hQ'⟩
    have hQ'_ne : Q' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ'
      by_cases hc3 : c₃ = 0
      · have h5 := congrArg (fun p : Polynomial ℚ => p.coeff 5) hQ'
        rw [hFH_expand, hp6_5] at h5
        simp [hc3] at h5
      · have h6 := congrArg (fun p : Polynomial ℚ => p.coeff 6) hQ'
        rw [hFH_expand, hp6_6] at h6
        simp [hc3] at h6
    have hFH_deg_le : (curvePoly45 ℚ - H ^ 2).natDegree ≤ 6 := by
      rw [hFH_expand]
      dsimp only [poly6]
      compute_degree!
    have hQ'_deg_le : Q'.natDegree ≤ 2 := by
      have hmul_deg := Polynomial.natDegree_mul hA_mon.ne_zero hQ'_ne
      rw [← hQ', hA_deg] at hmul_deg
      omega
    set q₂ := Q'.coeff 2
    set q₁ := Q'.coeff 1
    set q₀ := Q'.coeff 0
    have hQ'_eq : Q' = Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X +
        Polynomial.C q₀ := by
      ext n
      rcases lt_or_ge n 3 with hn | hn
      · interval_cases n <;> simp [q₂, q₁, q₀, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          Polynomial.coeff_C]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
          show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
    have hAQ'_expand : A * Q' =
        poly6 q₂ (q₁ - E₁ * q₂) (q₀ - E₁ * q₁ + E₂ * q₂) (-E₁ * q₀ + E₂ * q₁ - E₃ * q₂)
          (E₂ * q₀ - E₃ * q₁ + E₄ * q₂) (-E₃ * q₀ + E₄ * q₁) (E₄ * q₀) := by
      rw [hA_eq, hQ'_eq]
      dsimp only [poly6]
      simp only [map_neg, map_sub, map_add, map_mul]
      ring
    have hrel : curvePoly45 ℚ - H ^ 2 = A * Q' := hQ'
    rw [hFH_expand, hAQ'_expand] at hrel
    have hc6 : -c₃ ^ 2 = q₂ := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 6) hrel
      rwa [hp6_6, hp6_6] at h
    have hc5 : 5 - 2 * c₃ * c₂ = q₁ - E₁ * q₂ := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 5) hrel
      rwa [hp6_5, hp6_5] at h
    have hc4 : -c₂ ^ 2 - 2 * c₃ * c₁ = q₀ - E₁ * q₁ + E₂ * q₂ := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 4) hrel
      rwa [hp6_4, hp6_4] at h
    have hc3_id : -25 - 2 * c₃ * c₀ - 2 * c₂ * c₁ = -E₁ * q₀ + E₂ * q₁ - E₃ * q₂ := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 3) hrel
      rwa [hp6_3, hp6_3] at h
    have hq2 : q₂ = -z₁ := by dsimp only [z₁]; linarith only [hc6]
    have hq1 : q₁ = z₂ := by
      dsimp only [z₂, z₁]; rw [hq2] at hc5; linear_combination -hc5
    have hq0 : q₀ = -z₃ := by
      dsimp only [z₃, z₂, z₁]; rw [hq2, hq1] at hc4; linear_combination -hc4
    have hQQ' : Q' = Q := by
      rw [hQ'_eq, hq2, hq1, hq0]
      dsimp only [Q]; simp only [map_neg]; ring
    have hQ_fac : curvePoly45 ℚ - H ^ 2 = A * Q := hQQ' ▸ hQ'
    have hdiv_Q : (curvePoly45 ℚ - H ^ 2) / A = Q :=
      hdiv_exact A (curvePoly45 ℚ - H ^ 2) Q hA_mon.ne_zero hQ_fac
    have hpolyMonic_scale : ∀ (p : Polynomial ℚ) (c : ℚ), p.Monic → c ≠ 0 →
        polyMonic45 (Polynomial.C c * p) = p := by
      intro p c hp hc
      dsimp only [polyMonic45]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    by_cases hc3z : c₃ = 0
    · have hz1 : z₁ = 0 := by dsimp only [z₁]; rw [hc3z]; ring
      have hz2 : z₂ = 5 := by dsimp only [z₂]; rw [hc3z]; ring
      have hX3 : 2 * c₁ * c₂ + 25 + 5 * E₂ + E₁ * z₃ = 0 := by
        rw [hq2, hq1, hq0, hz1, hz2, hc3z] at hc3_id
        linarith only [hc3_id]
      set a_new : Polynomial ℚ := Polynomial.X - Polynomial.C (z₃ / 5)
      have ha_mon : a_new.Monic := Polynomial.monic_X_sub_C _
      have ha_deg : a_new.natDegree = 1 := Polynomial.natDegree_X_sub_C _
      have hQ_eq : Q = Polynomial.C (5 : ℚ) * a_new := by
        dsimp only [Q, a_new]
        rw [hz1, hz2]
        calc -(Polynomial.C 0 * Polynomial.X ^ 2 - Polynomial.C 5 * Polynomial.X + Polynomial.C z₃)
            = Polynomial.C 5 * Polynomial.X - Polynomial.C (5 * (z₃ / 5)) := by
              rw [show (5 : ℚ) * (z₃ / 5) = z₃ by ring]
              simp only [map_zero, zero_mul, zero_sub]; ring
          _ = Polynomial.C 5 * (Polynomial.X - Polynomial.C (z₃ / 5)) := by rw [mul_sub, map_mul]
      have ha_new_eq : a_new = polyMonic45 ((curvePoly45 ℚ - H ^ 2) / A) := by
        rw [hdiv_Q, hQ_eq, hpolyMonic_scale a_new 5 ha_mon (by norm_num)]
      refine ⟨a_new, 5, ha_new_eq, by norm_num, ?_⟩
      intro t
      have ha0 : a_new.coeff 0 = -(z₃ / 5) := by
        simp [a_new]
      have hkv : kummerVec45 (a_new, (-H) %ₘ a_new) = ![0, 1, z₃ / 5, 5 * (z₃ / 5) ^ 2] := by
        simp [kummerVec45, ha_deg, ha0]
      rw [hkv]
      fin_cases t
      · simp [hz1]
      · simp [hz2]
      · simp; ring
      · have hW : W = c₂ ^ 2 := by dsimp only [W]; rw [hc3z]; ring
        have hrest : rest = -E₁ * c₂ ^ 2 + 5 * E₂ + 25 + 2 * c₁ * c₂ := by
          dsimp only [rest]; rw [hc3z]; ring
        have hz3' : z₃ = c₂ ^ 2 - 5 * E₁ := by
          dsimp only [z₃]; rw [hc3z, hz2]; ring
        change (5 : ℚ) * (5 * (z₃ / 5) ^ 2) = z₄
        dsimp only [z₄]
        rw [hW, hrest]
        have h21 : 2 * c₁ * c₂ + 25 + 5 * E₂ = -E₁ * z₃ := by linarith only [hX3]
        have hsq : z₃ ^ 2 = (c₂ ^ 2) ^ 2 - 5 * E₁ * c₂ ^ 2 - 5 * E₁ * z₃ := by rw [hz3']; ring
        linear_combination hsq - 5 * h21
    · have hz1_ne : z₁ ≠ 0 := by dsimp only [z₁]; exact pow_ne_zero 2 hc3z
      set s₁n : ℚ := z₂ / z₁
      set s₂n : ℚ := z₃ / z₁
      set a_new : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C s₁n * Polynomial.X +
          Polynomial.C s₂n
      have ha_mon : a_new.Monic := by
        have hX2 : (Polynomial.X ^ 2 : Polynomial ℚ).Monic := Polynomial.monic_X_pow 2
        have hlow : (-Polynomial.C s₁n * Polynomial.X + Polynomial.C s₂n).degree <
            (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
          rw [Polynomial.degree_X_pow]
          exact (Polynomial.degree_lt_iff_coeff_zero _ 2).mpr fun m hm => by
            simp [Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ m by omega,
                show m ≠ 0 by omega]
        simpa [a_new, add_assoc, sub_eq_add_neg] using hX2.add_of_left hlow
      have ha_deg : a_new.natDegree = 2 := by
        have ha_eq : a_new = Polynomial.X ^ 2 + (-Polynomial.C s₁n * Polynomial.X +
            Polynomial.C s₂n) := by
          dsimp only [a_new]; ring
        have hlow : (-Polynomial.C s₁n * Polynomial.X + Polynomial.C s₂n).natDegree < 2 := by
          compute_degree!
        rw [ha_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlow),
            Polynomial.natDegree_X_pow]
      have hQ_eq : Q = Polynomial.C (-z₁) * a_new := by
        dsimp only [Q, a_new, s₁n, s₂n]
        have h1 : z₁ * (z₂ / z₁) = z₂ := mul_div_cancel₀ _ hz1_ne
        have h2 : z₁ * (z₃ / z₁) = z₃ := mul_div_cancel₀ _ hz1_ne
        ext n
        rcases lt_or_ge n 3 with hn | hn
        · interval_cases n <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_C, h1, h2]
        · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      have ha_new_eq : a_new = polyMonic45 ((curvePoly45 ℚ - H ^ 2) / A) := by
        rw [hdiv_Q, hQ_eq, hpolyMonic_scale a_new (-z₁) ha_mon (neg_ne_zero.mpr hz1_ne)]
      set h₁ : ℚ := c₃ * (s₁n ^ 2 - s₂n) + c₂ * s₁n + c₁
      set h₀ : ℚ := -c₃ * s₁n * s₂n - c₂ * s₂n + c₀
      have hrem_eq : (-H) %ₘ a_new = Polynomial.C (-h₁) * Polynomial.X + Polynomial.C (-h₀) := by
        set r_lin : Polynomial ℚ := Polynomial.C (-h₁) * Polynomial.X + Polynomial.C (-h₀)
        have hsub_dvd : a_new ∣ (-H) - r_lin := by
          refine ⟨-(Polynomial.C c₃ * Polynomial.X + Polynomial.C (c₂ + c₃ * s₁n)), ?_⟩
          rw [hH_eq]
          dsimp only [a_new, r_lin, h₁, h₀]
          simp only [map_neg, map_add, map_mul, map_sub, map_pow]
          ring
        have hdiv_mod : a_new ∣ (-H) - (-H) %ₘ a_new := by
          have h := Polynomial.modByMonic_add_div (-H) a_new
          exact ⟨(-H) /ₘ a_new, by linear_combination -h⟩
        have hdiv_diff : a_new ∣ (-H) %ₘ a_new - r_lin := by
          simpa [sub_sub_sub_cancel_left] using dvd_sub hsub_dvd hdiv_mod
        have hdeg_r : r_lin.degree < a_new.degree := by
          rw [Polynomial.degree_eq_natDegree ha_mon.ne_zero, ha_deg]
          exact (Polynomial.degree_lt_iff_coeff_zero _ 2).mpr fun m hm => by
            simp [r_lin, Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ m by omega,
                show m ≠ 0 by omega]
        have hdeg_diff : ((-H) %ₘ a_new - r_lin).degree < a_new.degree :=
          lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (Polynomial.degree_modByMonic_lt
            (-H) ha_mon) hdeg_r)
        exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdiv_diff hdeg_diff)
      refine ⟨a_new, z₁, ha_new_eq, hz1_ne, ?_⟩
      intro t
      have ha1 : -a_new.coeff 1 = s₁n := by
        simp [a_new, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have ha0 : a_new.coeff 0 = s₂n := by
        simp [a_new, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      have hb1 : ((-H) %ₘ a_new).coeff 1 = -h₁ := by
        rw [hrem_eq]; simp [Polynomial.coeff_C]
      have hkv : kummerVec45 (a_new, (-H) %ₘ a_new) =
          ![1, s₁n, s₂n, (-h₁) ^ 2 - 5 * s₁n * (s₁n ^ 2 - s₂n - 5)] := by
        simp [kummerVec45, ha_deg, ha1, ha0, hb1]
      rw [hkv]
      fin_cases t
      · simp
      · simp [s₁n, mul_div_cancel₀ _ hz1_ne]
      · simp [s₂n, mul_div_cancel₀ _ hz1_ne]
      · change z₁ * ((-h₁) ^ 2 - 5 * s₁n * (s₁n ^ 2 - s₂n - 5)) = z₄
        have hh1_id : c₃ ^ 3 * h₁ = 25 - 15 * c₂ * c₃ - 5 * E₁ * c₃ ^ 2 + c₃ ^ 2 * W := by
          dsimp only [h₁, s₁n, s₂n, z₃, z₂, z₁, W]
          field_simp [hc3z]
          ring
        have hh1_val : h₁ = (25 - 15 * c₂ * c₃ - 5 * E₁ * c₃ ^ 2 + c₃ ^ 2 * W) / c₃ ^ 3 :=
          eq_div_of_mul_eq (pow_ne_zero 3 hc3z) (by rw [mul_comm]; exact hh1_id)
        rw [show (-h₁) ^ 2 = h₁ ^ 2 by ring, hh1_val]
        dsimp only [z₄, W, rest, s₁n, s₂n, z₃, z₂, z₁]
        field_simp [hc3z]
        ring
  have hcantor_eps : ∀ (eps : ℚ), eps ^ 2 = 1 →
      ∃ r : ℚ, r ≠ 0 ∧
        ∀ i : Fin 4, kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps i =
          r * kummerVec45 (cantorAdd45 D (E.1, Polynomial.C eps * E.2)) i := by
    intro eps heps
    set E' : Polynomial ℚ × Polynomial ℚ := (E.1, Polynomial.C eps * E.2)
    set p₁ : ℚ := al₁ * b₀ - al₀ * b₁
    set p₀ : ℚ := -al₁ * s₂ * b₁ - (al₀ + al₁ * s₁) * b₀
    set q₁ : ℚ := -al₁ * d₀ + al₀ * d₁
    set q₀ : ℚ := al₁ * t₂ * d₁ + (al₀ + al₁ * t₁) * d₀
    set A₃ : ℚ := -(s₁ + t₁)
    set A₂ : ℚ := s₂ + t₂ + s₁ * t₁
    set C₃ : ℚ := p₁ + eps * q₁
    set C₂ : ℚ := (p₀ - t₁ * p₁) + eps * (q₀ - s₁ * q₁)
    set C₁ : ℚ := (t₂ * p₁ - t₁ * p₀) + eps * (s₂ * q₁ - s₁ * q₀)
    set C₀ : ℚ := t₂ * p₀ + eps * s₂ * q₀
    set A : Polynomial ℚ := D.1 * E.1
    have hA_mon : A.Monic := hD.1.mul hE.1
    have hA_deg : A.natDegree = 4 := by
      rw [Polynomial.natDegree_mul hD.1.ne_zero hE.1.ne_zero, hdegD, hdegE]
    have hA_expand : A = Polynomial.X ^ 4 + Polynomial.C A₃ * Polynomial.X ^ 3 +
        Polynomial.C A₂ * Polynomial.X ^ 2 + Polynomial.C (-(s₁ * t₂ + s₂ * t₁)) * Polynomial.X +
        Polynomial.C (s₂ * t₂) := by
      dsimp only [A, A₃, A₂]
      rw [hD1_eq, hE1_eq]
      simp only [map_add, map_mul, map_neg]
      ring
    have hA_c3 : -A.coeff 3 = -A₃ := by
      rw [hA_expand]
      simp [Polynomial.coeff_X_pow]
    have hA_c2 : A.coeff 2 = A₂ := by
      rw [hA_expand]
      simp [Polynomial.coeff_X_pow]
    set P_lin : Polynomial ℚ := Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀
    set Q_lin : Polynomial ℚ := Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
    set H : Polynomial ℚ := Polynomial.C R⁻¹ * (E.1 * P_lin + Polynomial.C eps * D.1 * Q_lin)
    have hH_expand : H = Polynomial.C (C₃ / R) * Polynomial.X ^ 3 +
        Polynomial.C (C₂ / R) * Polynomial.X ^ 2 +
        Polynomial.C (C₁ / R) * Polynomial.X + Polynomial.C (C₀ / R) := by
      dsimp only [H, P_lin, Q_lin, C₃, C₂, C₁, C₀]
      rw [hD1_eq, hE1_eq]
      simp only [div_eq_inv_mul, map_add, map_sub, map_mul]
      ring
    have hH_deg : H.natDegree ≤ 3 := by
      rw [hH_expand]; compute_degree!
    have hH_c3 : H.coeff 3 = C₃ / R := by
      rw [hH_expand]; simp [Polynomial.coeff_X_pow]
    have hH_c2 : H.coeff 2 = C₂ / R := by
      rw [hH_expand]; simp [Polynomial.coeff_X_pow]
    have hH_c1 : H.coeff 1 = C₁ / R := by
      rw [hH_expand]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
    have hp_rem : P_lin - U₂ * D.2 = Polynomial.C (-al₁ * b₁) * D.1 := by
      rw [hD1_eq, hD2_eq]
      dsimp only [P_lin, U₂, p₁, p₀, al₁, al₀]
      simp only [map_add, map_sub, map_mul, map_neg]
      ring
    have hq_rem : Q_lin - U₁ * E.2 = Polynomial.C (al₁ * d₁) * E.1 := by
      rw [hE1_eq, hE2_eq]
      dsimp only [Q_lin, U₁, q₁, q₀, al₁, al₀]
      simp only [map_add, map_sub, map_mul, map_neg]
      ring
    have hD1_dvd_H : D.1 ∣ H - D.2 := by
      refine ⟨Polynomial.C R⁻¹ * (Polynomial.C eps * Q_lin - U₁ * D.2 +
          Polynomial.C (-al₁ * b₁) * E.1), ?_⟩
      have hR_inv : Polynomial.C R⁻¹ * Polynomial.C R = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hR_ne, map_one]
      have hR_inv' : Polynomial.C R * Polynomial.C R⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hR_ne, map_one]
      have h1 : Polynomial.C R * (H - D.2) =
          D.1 * (Polynomial.C eps * Q_lin - U₁ * D.2 + Polynomial.C (-al₁ * b₁) * E.1) := by
        dsimp only [H]
        linear_combination (E.1 * P_lin + Polynomial.C eps * D.1 * Q_lin) * hR_inv' +
          D.2 * hbez_R + E.1 * hp_rem
      calc H - D.2 = (Polynomial.C R⁻¹ * Polynomial.C R) * (H - D.2) := by rw [hR_inv, one_mul]
        _ = Polynomial.C R⁻¹ * (Polynomial.C R * (H - D.2)) := mul_assoc _ _ _
        _ = D.1 * (Polynomial.C R⁻¹ * (Polynomial.C eps * Q_lin - U₁ * D.2 +
          Polynomial.C (-al₁ * b₁) * E.1)) := by
              rw [h1]; ring
    have hE1_dvd_H : E.1 ∣ H - E'.2 := by
      refine ⟨Polynomial.C R⁻¹ * (P_lin - Polynomial.C eps * U₂ * E.2 +
          Polynomial.C eps * Polynomial.C (al₁ * d₁) * D.1), ?_⟩
      have hR_inv : Polynomial.C R⁻¹ * Polynomial.C R = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hR_ne, map_one]
      have hR_inv' : Polynomial.C R * Polynomial.C R⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hR_ne, map_one]
      have h1 : Polynomial.C R * (H - E'.2) =
          E.1 * (P_lin - Polynomial.C eps * U₂ * E.2 + Polynomial.C eps * Polynomial.C (al₁ * d₁) *
            D.1) := by
        dsimp only [H, E']
        linear_combination (E.1 * P_lin + Polynomial.C eps * D.1 * Q_lin) * hR_inv' +
          (Polynomial.C eps * E.2) * hbez_R + (Polynomial.C eps * D.1) * hq_rem
      calc H - E'.2 = (Polynomial.C R⁻¹ * Polynomial.C R) * (H - E'.2) := by rw [hR_inv, one_mul]
        _ = Polynomial.C R⁻¹ * (Polynomial.C R * (H - E'.2)) := mul_assoc _ _ _
        _ = E.1 * (Polynomial.C R⁻¹ * (P_lin - Polynomial.C eps * U₂ * E.2 +
          Polynomial.C eps * Polynomial.C (al₁ * d₁) * D.1)) := by
              rw [h1]; ring
    have hE'_dvd_F : E.1 ∣ curvePoly45 ℚ - E'.2 ^ 2 := by
      have hsq : E'.2 ^ 2 = E.2 ^ 2 := by
        dsimp only [E']
        rw [mul_pow, ← map_pow, heps, map_one, one_mul]
      rw [hsq]; exact hE.2.2.2
    have hA_dvd_FH : A ∣ curvePoly45 ℚ - H ^ 2 := by
      have h1 : D.1 ∣ curvePoly45 ℚ - H ^ 2 := by
        have hsq : curvePoly45 ℚ - H ^ 2 = (curvePoly45 ℚ - D.2 ^ 2) - (H - D.2) * (H + D.2) := by
          ring
        rw [hsq]
        exact dvd_sub hD.2.2.2 (dvd_mul_of_dvd_left hD1_dvd_H _)
      have h2 : E.1 ∣ curvePoly45 ℚ - H ^ 2 := by
        have hsq : curvePoly45 ℚ - H ^ 2 = (curvePoly45 ℚ - E'.2 ^ 2) - (H - E'.2) * (H + E'.2) :=
            by ring
        rw [hsq]
        exact dvd_sub hE'_dvd_F (dvd_mul_of_dvd_left hE1_dvd_H _)
      exact hcop.mul_dvd h1 h2
    have hcantor_eq : cantorAdd45 D E' =
        (polyMonic45 ((curvePoly45 ℚ - H ^ 2) / A), (-H) %ₘ polyMonic45 ((curvePoly45 ℚ -
          H ^ 2) / A)) := by
      dsimp only [cantorAdd45]
      set g₁ := EuclideanDomain.gcd D.1 E.1
      set e₁ := EuclideanDomain.gcdA D.1 E.1
      set e₂ := EuclideanDomain.gcdB D.1 E.1
      set g := EuclideanDomain.gcd g₁ (D.2 + E'.2)
      set c₁g := EuclideanDomain.gcdA g₁ (D.2 + E'.2)
      set c₂g := EuclideanDomain.gcdB g₁ (D.2 + E'.2)
      set s₁g := c₁g * e₁
      set s₂g := c₁g * e₂
      set s₃g := c₂g
      have hg₁_unit : IsUnit g₁ := by
        rcases hcop with ⟨u, v, huv⟩
        apply isUnit_of_dvd_one
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left D.1 E.1) u)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right D.1 E.1) v)
      have hg_unit : IsUnit g := isUnit_of_dvd_unit (EuclideanDomain.gcd_dvd_left g₁ (D.2 +
          E'.2)) hg₁_unit
      rcases Polynomial.isUnit_iff.mp hg_unit with ⟨u, hu_unit, hu_eq⟩
      have hu_ne : u ≠ 0 := hu_unit.ne_zero
      have hg_ne : g ≠ 0 := hg_unit.ne_zero
      have ha₃_eq : polyMonic45 (A / (g * g)) = A := by
        have hdiv : A / (g * g) = Polynomial.C (u * u)⁻¹ * A :=
          hdiv_exact (g * g) A (Polynomial.C (u * u)⁻¹ * A) (mul_ne_zero hg_ne hg_ne) (by
            rw [← hu_eq, ← mul_assoc, ← map_mul, ← map_mul,
                mul_inv_cancel₀ (mul_ne_zero hu_ne hu_ne),
              map_one, one_mul])
        rw [hdiv]
        dsimp only [polyMonic45]
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hA_mon.leadingCoeff, mul_one,
          ← mul_assoc, ← map_mul, inv_mul_cancel₀ (inv_ne_zero (mul_ne_zero hu_ne hu_ne)),
          map_one, one_mul]
      have hg_bez : s₁g * D.1 + s₂g * E.1 + s₃g * (D.2 + E'.2) = g := by
        have h1 : g₁ = D.1 * e₁ + E.1 * e₂ := EuclideanDomain.gcd_eq_gcd_ab D.1 E.1
        have h2 : g = g₁ * c₁g + (D.2 + E'.2) * c₂g := EuclideanDomain.gcd_eq_gcd_ab g₁ (D.2 + E'.2)
        dsimp only [s₁g, s₂g, s₃g]
        linear_combination -h2 - c₁g * h1
      set bNum := s₁g * D.1 * E'.2 + s₂g * E.1 * D.2 + s₃g * (D.2 * E'.2 + curvePoly45 ℚ)
      set b₀g := bNum / g
      have hb₀_mul : g * b₀g = bNum :=
        EuclideanDomain.mul_div_cancel' hg_ne ⟨Polynomial.C u⁻¹ * bNum, by
          rw [← hu_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu_ne, map_one, one_mul]⟩
      have hD1_dvd_b0 : D.1 ∣ b₀g - D.2 := by
        rcases hD.2.2.2 with ⟨qD, hqD⟩
        refine ⟨Polynomial.C u⁻¹ * (s₁g * (E'.2 - D.2) + s₃g * qD), ?_⟩
        have h1 : g * (b₀g - D.2) = D.1 * (s₁g * (E'.2 - D.2) + s₃g * qD) := by
          linear_combination hb₀_mul + D.2 * hg_bez + s₃g * hqD
        have h2 : Polynomial.C u⁻¹ * g = 1 := by
          rw [← hu_eq, ← map_mul, inv_mul_cancel₀ hu_ne, map_one]
        calc b₀g - D.2 = (Polynomial.C u⁻¹ * g) * (b₀g - D.2) := by rw [h2, one_mul]
          _ = Polynomial.C u⁻¹ * (g * (b₀g - D.2)) := mul_assoc _ _ _
          _ = D.1 * (Polynomial.C u⁻¹ * (s₁g * (E'.2 - D.2) + s₃g * qD)) := by rw [h1]; ring
      have hE1_dvd_b0 : E.1 ∣ b₀g - E'.2 := by
        rcases hE'_dvd_F with ⟨qE, hqE⟩
        refine ⟨Polynomial.C u⁻¹ * (s₂g * (D.2 - E'.2) + s₃g * qE), ?_⟩
        have h1 : g * (b₀g - E'.2) = E.1 * (s₂g * (D.2 - E'.2) + s₃g * qE) := by
          linear_combination hb₀_mul + E'.2 * hg_bez + s₃g * hqE
        have h2 : Polynomial.C u⁻¹ * g = 1 := by
          rw [← hu_eq, ← map_mul, inv_mul_cancel₀ hu_ne, map_one]
        calc b₀g - E'.2 = (Polynomial.C u⁻¹ * g) * (b₀g - E'.2) := by rw [h2, one_mul]
          _ = Polynomial.C u⁻¹ * (g * (b₀g - E'.2)) := mul_assoc _ _ _
          _ = E.1 * (Polynomial.C u⁻¹ * (s₂g * (D.2 - E'.2) + s₃g * qE)) := by rw [h1]; ring
      set b₃ := b₀g %ₘ A
      have hb₃_eq_H : b₀g %ₘ A = H := by
        have hA_dvd_mod : A ∣ b₀g - b₃ := by
          have h := Polynomial.modByMonic_add_div b₀g A
          exact ⟨b₀g /ₘ A, by linear_combination -h⟩
        have hD1_diff : D.1 ∣ b₃ - H := by
          have h1 : D.1 ∣ b₀g - b₃ := dvd_trans (dvd_mul_right D.1 E.1) hA_dvd_mod
          have h2 : b₃ - H = (b₀g - D.2) - (b₀g - b₃) - (H - D.2) := by ring
          rw [h2]; exact dvd_sub (dvd_sub hD1_dvd_b0 h1) hD1_dvd_H
        have hE1_diff : E.1 ∣ b₃ - H := by
          have h1 : E.1 ∣ b₀g - b₃ := dvd_trans (dvd_mul_left E.1 D.1) hA_dvd_mod
          have h2 : b₃ - H = (b₀g - E'.2) - (b₀g - b₃) - (H - E'.2) := by ring
          rw [h2]; exact dvd_sub (dvd_sub hE1_dvd_b0 h1) hE1_dvd_H
        have hA_diff : A ∣ b₃ - H := hcop.mul_dvd hD1_diff hE1_diff
        have hH_deg_lt : H.degree < A.degree := by
          rw [Polynomial.degree_eq_natDegree hA_mon.ne_zero, hA_deg]
          exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega :
              H.natDegree < 4))
        have hdiff_lt : (b₃ - H).degree < A.degree :=
          lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (Polynomial.degree_modByMonic_lt b₀g
            hA_mon) hH_deg_lt)
        exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hA_diff hdiff_lt)
      change (let a₃ := polyMonic45 (A / (g * g));
        let b₃' := b₀g %ₘ a₃;
        if a₃.natDegree ≤ 2 then (a₃, b₃')
        else (polyMonic45 ((curvePoly45 ℚ - b₃' ^ 2) / a₃),
              (-b₃') %ₘ polyMonic45 ((curvePoly45 ℚ - b₃' ^ 2) / a₃))) = _
      dsimp only
      rw [ha₃_eq, hb₃_eq_H]
      rw [if_neg (by omega : ¬ A.natDegree ≤ 2)]
    rcases hdeg4_extract A H hA_mon hA_deg hH_deg hA_dvd_FH with ⟨a_new, α, ha_new_eq, hα_ne, hvec⟩
    refine ⟨R ^ 2 * α, mul_ne_zero (pow_ne_zero 2 hR_ne) hα_ne, ?_⟩
    intro i
    rw [hcantor_eq, ← ha_new_eq, mul_assoc, hvec i]
    dsimp only [kummer45CoprimeU4]
    rw [hA_c3, hA_c2, hH_c3, hH_c2, hH_c1]
    rcases hU4_scale R A₂ A₃ C₁ C₂ C₃ hR_ne with ⟨hu0, hu1, hu2, hu3⟩
    fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  rcases hcantor_eps 1 (by norm_num) with ⟨rp, hrp, hvec_p⟩
  rcases hcantor_eps (-1) (by norm_num) with ⟨rm, hrm, hvec_m⟩
  have hE_pos : (E.1, Polynomial.C (1 : ℚ) * E.2) = E := by
    cases E; simp
  have hE_neg : (E.1, Polynomial.C (-1 : ℚ) * E.2) = cantorNeg45 E := by
    cases E; simp [cantorNeg45]
  rw [hE_pos] at hvec_p
  rw [hE_neg] at hvec_m
  exact ⟨hR_ne, hD_eq1, hD_eq2, hE_eq1, hE_eq2, rp, rm, hrp, hrm, hvec_p, hvec_m⟩

end SingmastersConjecture
