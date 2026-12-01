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
public import SingmastersConjecture.FourFive.CoordBound.Kummer.SharedRoot.ScaleBridge
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.Coprime
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.SharedDistinctScaled
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.SharedDouble

/-!
# Degree-(2, 1) Kummer Biquadratic Law (Pillar 5)

Proves `kummer45_biquad_deg2_deg1`: the projective biquadratic addition law for a degree-2 and a
degree-1 reduced Mumford divisor, reusing the Pillar 4 algebraic identities via the `(1, 1, 1, 5)`
scaling bridge.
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

private lemma dvd_X_sub_C_of_not_isUnit {g : (ℚ)[X]} {v : ℚ} (hnu : ¬ IsUnit g)
    (hg : g ∣ X - C v) : X - C v ∣ g := by
  have hpos : 0 < g.natDegree := natDegree_pos_of_not_isUnit_of_dvd_monic (monic_X_sub_C v) hnu hg
  rcases hg with ⟨q, hq⟩
  have hqne : q ≠ 0 := fun h0 => X_sub_C_ne_zero v (by rw [hq, h0, mul_zero])
  have hgne : g ≠ 0 := fun h0 => X_sub_C_ne_zero v (by rw [hq, h0, zero_mul])
  have hqdeg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq; rw [natDegree_X_sub_C, natDegree_mul hgne hqne] at hd; omega
  set c := q.coeff 0; have hqc : q = C c := eq_C_of_natDegree_eq_zero hqdeg
  have hqc_ne : c ≠ 0 := fun h0 => hqne (by rw [hqc, h0, map_zero])
  refine ⟨C c⁻¹, ?_⟩
  rw [hq, hqc, mul_assoc, ← map_mul, mul_inv_cancel₀ hqc_ne, map_one, mul_one]

private lemma hdeg3_red {D₁ D₂ : (ℚ)[X] × (ℚ)[X]}
    (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2)
    (E₁ E₂ E₃ d_den c₂ c₁ c₀ : ℚ) (H_num : (ℚ)[X])
    (hd_unit : IsUnit (cantor_d45 D₁ D₂)) (hd_ne : d_den ≠ 0)
    (hprod : D₁.1 * D₂.1 = X ^ 3 - C E₁ * X ^ 2 + C E₂ * X - C E₃)
    (hH : H_num = C c₂ * X ^ 2 + C c₁ * X + C c₀)
    (hd1 : D₁.1 ∣ H_num - C d_den * D₁.2) (hd2 : D₂.1 ∣ H_num - C d_den * D₂.2)
    (hdF : D₁.1 * D₂.1 ∣ C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) :
    let z : Fin 4 → ℚ :=
      ![5 * d_den ^ 2, c₂ ^ 2 - 5 * d_den ^ 2 * E₁,
        -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) - 5 * d_den ^ 2 * E₂,
        5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2]
    ∀ i : Fin 4, (![1, 1, 1, 5] : Fin 4 → ℚ) i * z i =
      (5 * d_den ^ 2) * kummerVec45 (cantorAdd45 D₁ D₂) i := by
  intro z i
  set d := cantor_d45 D₁ D₂; have hspec := cantor_spec45 h₁ h₂
  have hprod_mon : (D₁.1 * D₂.1).Monic := h₁.1.mul h₂.1
  have hdd_unit := hd_unit.mul hd_unit
  have hquot_assoc : Associated ((D₁.1 * D₂.1) / (d * d)) (D₁.1 * D₂.1) := ⟨hdd_unit.unit, by
    rw [mul_comm, hdd_unit.unit_spec,
      EuclideanDomain.mul_div_cancel' (mul_ne_zero hspec.1 hspec.1)
        (mul_dvd_mul hspec.2.1 hspec.2.2.1)]⟩
  have ha3_eq : cantor_a3_45 D₁ D₂ = D₁.1 * D₂.1 :=
    (polyMonic45_eq_of_assoc (fun h0 =>
      hprod_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hquot_assoc.dvd))) hquot_assoc).trans
      (polyMonic45_of_monic hprod_mon)
  have ha3_deg : (D₁.1 * D₂.1).natDegree = 3 := by
    have hlow : (-C E₁ * X ^ 2 + C E₂ * X - C E₃).natDegree < 3 := by compute_degree!
    have heq : D₁.1 * D₂.1 = X ^ 3 + (-C E₁ * X ^ 2 + C E₂ * X - C E₃) := by rw [hprod]; ring
    rw [heq, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hlow),
      natDegree_X_pow]
  set b3_c : (ℚ)[X] := C d_den⁻¹ * H_num
  have hinv_c : C d_den⁻¹ * C d_den = (1 : (ℚ)[X]) := by
    rw [← C_mul, inv_mul_cancel₀ hd_ne, map_one]
  have hinv_c2 : C (d_den⁻¹ ^ 2) * C (d_den ^ 2) = (1 : (ℚ)[X]) := by
    rw [← C_mul, ← mul_pow, inv_mul_cancel₀ hd_ne, one_pow, map_one]
  have hdiv : ∀ (A B : (ℚ)[X]), d ∣ A → A ∣ H_num - C d_den * B → A / d ∣ b3_c - B :=
    fun A B hda hAB => by
      have h1 : A / d ∣ A := ⟨d, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hspec.1 hda]⟩
      have hsub : b3_c - B = C d_den⁻¹ * (H_num - C d_den * B) := by
        dsimp only [b3_c]; rw [mul_sub, ← mul_assoc, hinv_c, one_mul]
      rw [hsub]; exact dvd_mul_of_dvd_right (h1.trans hAB) _
  have hb3_F : cantor_a3_45 D₁ D₂ ∣ curvePoly45 ℚ - b3_c ^ 2 := by
    rw [ha3_eq]
    have hsub : curvePoly45 ℚ - b3_c ^ 2 =
        C (d_den⁻¹ ^ 2) * (C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) := by
      dsimp only [b3_c]; rw [mul_pow, ← C_pow, mul_sub, ← mul_assoc, hinv_c2, one_mul]
    rw [hsub]; exact dvd_mul_of_dvd_right hdF _
  have hb3_exp : b3_c = C (c₂ / d_den) * X ^ 2 + C (c₁ / d_den) * X + C (c₀ / d_den) := by
    dsimp only [b3_c]; rw [hH]; simp only [div_eq_inv_mul, C_mul]; ring
  have hb3_lt : b3_c.degree < (cantor_a3_45 D₁ D₂).degree := by
    rw [ha3_eq, degree_eq_natDegree hprod_mon.ne_zero, ha3_deg, hb3_exp, degree_lt_iff_coeff_zero]
    intro m hm; simp [coeff_X_pow, coeff_X, coeff_C, show m ≠ 2 by omega,
      show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega]
  have hb3_eq : cantor_b3_45 D₁ D₂ = b3_c := by
    have hu := cantor_b3_unique45 h₁ h₂ b3_c (hdiv _ _ hspec.2.1 hd1)
      (hdiv _ _ hspec.2.2.1 hd2) hb3_F
    rwa [modByMonic_eq_self_45 (ha3_eq ▸ hprod_mon) hb3_lt, eq_comm] at hu
  set Q := (curvePoly45 ℚ - b3_c ^ 2) / (D₁.1 * D₂.1)
  have hadd_eq : cantorAdd45 D₁ D₂ = (polyMonic45 Q, (-b3_c) %ₘ polyMonic45 Q) := by
    rw [cantorAdd45_eq, if_neg (by rw [ha3_eq, ha3_deg]; omega), ha3_eq, hb3_eq]
  have hQ_mul : (D₁.1 * D₂.1) * Q = curvePoly45 ℚ - b3_c ^ 2 :=
    EuclideanDomain.mul_div_cancel' hprod_mon.ne_zero (ha3_eq ▸ hb3_F)
  have hF_exp : curvePoly45 ℚ = C 5 * X ^ 5 - C 25 * X ^ 3 + C 20 * X + C 25 := by
    simp only [curvePoly45, polyF45, map_ofNat]; ring
  have hRHS_c5 : (curvePoly45 ℚ - b3_c ^ 2).coeff 5 = 5 := by
    rw [hF_exp, hb3_exp]
    have hlow : ((C (c₂ / d_den) * X ^ 2 + C (c₁ / d_den) * X + C (c₀ / d_den)) ^ 2).natDegree <
        5 := by compute_degree!
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hlow, sub_zero]; simp [coeff_X_pow]
  have hQ_ne : Q ≠ 0 := fun h0 => by
    have : curvePoly45 ℚ - b3_c ^ 2 = 0 := by rw [← hQ_mul, h0, mul_zero]
    rw [this, coeff_zero] at hRHS_c5; norm_num at hRHS_c5
  have hQ_deg : Q.natDegree ≤ 2 := by
    have hRHS_deg : (curvePoly45 ℚ - b3_c ^ 2).natDegree ≤ 5 := by
      rw [hF_exp, hb3_exp]; compute_degree!
    have hd := congrArg natDegree hQ_mul
    rw [natDegree_mul hprod_mon.ne_zero hQ_ne, ha3_deg] at hd; omega
  have hQ_form : Q = C (Q.coeff 2) * X ^ 2 + C (Q.coeff 1) * X + C (Q.coeff 0) := by
    ext n; rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [coeff_X_pow, coeff_X, coeff_C]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_C, show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega,
        show n ≠ 0 by omega]
  have heq0 :
      C (Q.coeff 2 - 5) * X ^ 5 + C (Q.coeff 1 - E₁ * Q.coeff 2 + (c₂ / d_den) ^ 2) * X ^ 4 +
      C (Q.coeff 0 - E₁ * Q.coeff 1 + E₂ * Q.coeff 2 + 25 +
        2 * (c₂ / d_den) * (c₁ / d_den)) * X ^ 3 +
      C (-E₁ * Q.coeff 0 + E₂ * Q.coeff 1 - E₃ * Q.coeff 2 + 2 * (c₂ / d_den) * (c₀ / d_den) +
        (c₁ / d_den) ^ 2) * X ^ 2 +
      C (E₂ * Q.coeff 0 - E₃ * Q.coeff 1 - 20 + 2 * (c₁ / d_den) * (c₀ / d_den)) * X +
      C (-E₃ * Q.coeff 0 - 25 + (c₀ / d_den) ^ 2) = (0 : (ℚ)[X]) := by
    calc _ = (D₁.1 * D₂.1) * Q - (curvePoly45 ℚ - b3_c ^ 2) := by
          rw [hprod]; (conv_rhs => rw [hQ_form, hF_exp, hb3_exp])
          simp only [C_add, C_sub, C_mul, C_pow, C_neg, map_ofNat]; ring
      _ = 0 := sub_eq_zero.mpr hQ_mul
  have hz1 : z 1 = c₂ ^ 2 - 5 * d_den ^ 2 * E₁ := rfl
  have hz2 : z 2 = -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) -
      5 * d_den ^ 2 * E₂ := rfl
  have hQc2 : Q.coeff 2 = 5 := by
    have h := congrArg (coeff · 5) heq0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
    norm_num at h; linarith only [h]
  have hQc1 : Q.coeff 1 = -z 1 / d_den ^ 2 := by
    have h := congrArg (coeff · 4) heq0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
    norm_num at h; rw [hQc2] at h; rw [hz1]; field_simp [hd_ne] at h ⊢; linarith only [h]
  have hQc0 : Q.coeff 0 = z 2 / d_den ^ 2 := by
    have h := congrArg (coeff · 3) heq0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
    norm_num at h; rw [hQc2, hQc1, hz1] at h; rw [hz2]
    field_simp [hd_ne] at h ⊢; linarith only [h]
  have hQ_deg_eq : Q.natDegree = 2 :=
    le_antisymm hQ_deg (le_natDegree_of_ne_zero (by rw [hQc2]; norm_num))
  have hQ_lc : Q.leadingCoeff = 5 := by rw [leadingCoeff, hQ_deg_eq, hQc2]
  set a' := polyMonic45 Q
  set s₁' : ℚ := z 1 / (5 * d_den ^ 2); set s₂' : ℚ := z 2 / (5 * d_den ^ 2)
  have ha'_eq : a' = X ^ 2 - C s₁' * X + C s₂' := by
    dsimp only [a', polyMonic45]; rw [hQ_lc]
    conv_lhs => rw [hQ_form, hQc2, hQc1, hQc0]
    dsimp only [s₁', s₂']; ext n; simp [coeff_X_pow, coeff_X, coeff_C]
    split_ifs <;> field_simp [hd_ne] <;> ring
  have ha'_mon := polyMonic45_monic hQ_ne
  have ha'_deg : a'.natDegree = 2 := by rw [ha'_eq]; compute_degree!
  set b' := (-b3_c) %ₘ a'
  set b₁' : ℚ := -(c₁ / d_den) - (c₂ / d_den) * s₁'
  set b₀' : ℚ := -(c₀ / d_den) + (c₂ / d_den) * s₂'
  have hb'_eq : b' = C b₁' * X + C b₀' := by
    set r_c : (ℚ)[X] := C b₁' * X + C b₀'
    have hdiff : -b3_c - r_c = C (-(c₂ / d_den)) * a' := by
      rw [hb3_exp, ha'_eq]; dsimp [r_c, b₁', b₀']; simp only [C_add, C_sub, C_mul, C_neg]; ring
    have hdvd : a' ∣ b' - r_c := by
      have hdiff' : a' ∣ -b3_c - r_c := ⟨C (-(c₂ / d_den)), by rw [hdiff]; ring⟩
      have := dvd_sub hdiff' (dvd_sub_modByMonic_45 (-b3_c) a'); convert this using 1; ring
    have hr_lt : r_c.degree < a'.degree := by
      rw [degree_eq_natDegree ha'_mon.ne_zero, ha'_deg, degree_lt_iff_coeff_zero]; intro m hm
      simp [r_c, coeff_X, coeff_C, show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega]
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd
      ((degree_sub_le _ _).trans_lt (max_lt (degree_modByMonic_lt _ ha'_mon) hr_lt)))
  rw [hadd_eq]; dsimp only [kummerVec45]
  rw [if_neg (by omega), if_neg (by omega), ha'_eq, hb'_eq]
  have hc1 : (X ^ 2 - C s₁' * X + C s₂').coeff 1 = -s₁' := by simp
  have hc0 : (X ^ 2 - C s₁' * X + C s₂').coeff 0 = s₂' := by simp
  have hb1c : (C b₁' * X + C b₀').coeff 1 = b₁' := by simp
  rw [hc1, hc0, hb1c, neg_neg]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simp [z]
  · change 1 * z 1 = (5 * d_den ^ 2) * (z 1 / (5 * d_den ^ 2)); field_simp [hd_ne]
  · change 1 * z 2 = (5 * d_den ^ 2) * (z 2 / (5 * d_den ^ 2)); field_simp [hd_ne]
  · change 5 * (5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2) =
      (5 * d_den ^ 2) * (b₁' ^ 2 - 5 * s₁' * (s₁' ^ 2 - s₂' - 5))
    dsimp only [b₁', s₁', s₂']; rw [hz1, hz2]; field_simp [hd_ne]; ring

/-- Biquadratic Kummer addition law for degree-2 and degree-1 reduced Mumford divisors. -/
theorem kummer45_biquad_deg2_deg1 (D E : Polynomial ℚ × Polynomial ℚ)
    (hD : IsMumfordRed45 D.1 D.2) (hE : IsMumfordRed45 E.1 E.2)
    (hdegD : D.1.natDegree = 2) (hdegE : E.1.natDegree = 1) :
    ∃ lam : ℚ, lam ≠ 0 ∧
      ∀ i j : Fin 4,
        kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
          lam * (if i = j then
              kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
            else
              kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
              kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i) := by
  let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]
  let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v i => wsc i * v i
  have hS_biquad := kummer45_biquad_scale_bridge.1
  have h_transfer : ∀ (D' E' : (ℚ)[X] × (ℚ)[X]) (X Y z w : Fin 4 → ℚ) (cz cw lam0 : ℚ),
      cz ≠ 0 → cw ≠ 0 → lam0 ≠ 0 → S X = kummerVec45 D' → S Y = kummerVec45 E' →
      (∀ i : Fin 4, S z i = cz * kummerVec45 (cantorAdd45 D' E') i) →
      (∀ i : Fin 4, S w i = cw * kummerVec45 (cantorAdd45 D' (cantorNeg45 E')) i) →
      (∀ i j : Fin 4, z i * w j + z j * w i = 2 * lam0 * rkummerBiquad45 i j X Y) →
      BiquadLaw45 D' E' :=
    fun D' E' X Y z w cz cw lam0 hcz hcw hlam0 hX hY hz hw hrel => by
      refine ⟨25 * cz * cw / lam0, div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcz) hcw)
        hlam0, fun i j => ?_⟩
      rw [← hX, ← hY, hS_biquad i j X Y]
      have h' : S z i * S w j + S z j * S w i =
          2 * lam0 * (wsc i * wsc j * rkummerBiquad45 i j X Y) := by
        dsimp only [S]; linear_combination (wsc i * wsc j) * hrel i j
      rw [hz i, hw j, hz j, hw i] at h'
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; field_simp [hlam0]; linarith only [h']
      · simp only [hij, ↓reduceIte]; field_simp [hlam0]; linarith only [h']
  have hS_rat : ∀ (a b : (ℚ)[X]), (a.natDegree = 1 ∨ a.natDegree = 2) →
      S (rkummerRat45 a b) = kummerVec45 (a, b) := fun a b hdeg => by
    rcases hdeg with h1 | h2
    · ext i; fin_cases i <;> simp [S, wsc, rkummerRat45, kummerVec45, h1]
    · ext i; fin_cases i <;> simp [S, wsc, rkummerRat45, kummerVec45, h2]; ring
  have hneg_E : ∀ (X Y : (ℚ)[X] × (ℚ)[X]), BiquadLaw45 X (cantorNeg45 Y) → BiquadLaw45 X Y :=
    fun X Y ⟨lam, hlam, h⟩ => ⟨lam, hlam, fun i j => by
      have hi := h i j
      rw [kummerVec45_neg Y, show cantorNeg45 (cantorNeg45 Y) = Y from Prod.ext rfl (neg_neg Y.2)]
        at hi
      rw [hi]; split_ifs <;> ring⟩
  set v : ℚ := -E.1.coeff 0; set y₂ : ℚ := E.2.coeff 0
  obtain ⟨hE1_eq, hE2_eq⟩ := deg1_poly_form_45 hE hdegE
  change E.1 = X - C v at hE1_eq; change E.2 = C y₂ at hE2_eq
  have hy2 : y₂ ^ 2 = (curvePoly45 ℚ).eval v := by
    have hroot : (curvePoly45 ℚ - E.2 ^ 2).eval v = 0 := dvd_iff_isRoot.mp (hE1_eq ▸ hE.2.2.2)
    rw [hE2_eq] at hroot; simp only [eval_sub, eval_pow, eval_C] at hroot; linarith only [hroot]
  have hy2_ne : y₂ ≠ 0 := fun h0 => curvePoly45_eval_ne_zero_45 v (by
    rw [← hy2, h0, zero_pow (by norm_num)])
  have hE_eq : E = (X - C v, C y₂) := Prod.ext hE1_eq hE2_eq
  have hSY_E : S ![0, 1, v, v ^ 2] = kummerVec45 E := by
    rw [← show rkummerRat45 E.1 E.2 = ![0, 1, v, v ^ 2] by simp [rkummerRat45, hdegE, v]]
    exact hS_rat E.1 E.2 (Or.inl hdegE)
  have hSX_D : S (rkummerRat45 D.1 D.2) = kummerVec45 D := hS_rat D.1 D.2 (Or.inr hdegD)
  by_cases hav : D.1.eval v ≠ 0
  · obtain ⟨hprod, ⟨hHp_f, hHm_f⟩, ⟨hHp1, hHp2, hHpF⟩, ⟨hHm1, hHm2, hHmF⟩, hbiquad⟩ :=
      j45_biquad_deg2_deg1_coprime_algebra D.1 D.2 hD hdegD v y₂ hy2 hav
    have hcop_poly : IsCoprime D.1 (X - C v) := by
      rw [← EuclideanDomain.gcd_isUnit_iff]; by_contra hnu
      exact hav (dvd_iff_isRoot.mp ((dvd_X_sub_C_of_not_isUnit hnu
        (EuclideanDomain.gcd_dvd_right _ _)).trans (EuclideanDomain.gcd_dvd_left _ _)))
    have hd_unit_p : IsUnit (cantor_d45 D E) := isUnit_of_dvd_unit
      (EuclideanDomain.gcd_dvd_left _ _)
      (by rw [EuclideanDomain.gcd_isUnit_iff, hE1_eq]; exact hcop_poly)
    have hd_unit_m : IsUnit (cantor_d45 D (cantorNeg45 E)) := isUnit_of_dvd_unit
      (EuclideanDomain.gcd_dvd_left _ _) (by
        rw [EuclideanDomain.gcd_isUnit_iff]; change IsCoprime D.1 E.1
        rw [hE1_eq]; exact hcop_poly)
    have hzp := hdeg3_red hD hE (-D.1.coeff 1 + v) (D.1.coeff 0 + -D.1.coeff 1 * v)
      (D.1.coeff 0 * v) (D.1.eval v) _ _ _ _ hd_unit_p hav (hE1_eq.symm ▸ hprod) hHp_f hHp1
      (hE1_eq.symm ▸ hE2_eq.symm ▸ hHp2) (hE1_eq.symm ▸ hHpF)
    have hzm := hdeg3_red hD (isMumfordRed45_neg hE) (-D.1.coeff 1 + v)
      (D.1.coeff 0 + -D.1.coeff 1 * v) (D.1.coeff 0 * v) (D.1.eval v) _ _ _ _ hd_unit_m hav
      (hE1_eq.symm ▸ hprod) hHm_f hHm1 (by
        change E.1 ∣ _; rw [hE1_eq, show (cantorNeg45 E).2 = -C y₂ from congrArg Neg.neg hE2_eq]
        exact hHm2) (hE1_eq.symm ▸ hHmF)
    exact h_transfer D E (rkummerRat45 D.1 D.2) ![0, 1, v, v ^ 2] _ _
      (5 * D.1.eval v ^ 2) (5 * D.1.eval v ^ 2) (25 * D.1.eval v ^ 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hav))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hav))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hav)) hSX_D hSY_E hzp hzm hbiquad
  · push Not at hav
    rcases dvd_iff_isRoot.mpr hav with ⟨q, hq⟩
    have hqne : q ≠ 0 := fun h0 => hD.1.ne_zero (by rw [hq, h0, mul_zero])
    have hqdeg : q.natDegree = 1 := by
      have hd := congrArg natDegree hq
      rw [hdegD, natDegree_mul (X_sub_C_ne_zero v) hqne, natDegree_X_sub_C] at hd; omega
    have hqmon : q.Monic := Monic.of_mul_monic_left (monic_X_sub_C v) (hq ▸ hD.1)
    set u : ℚ := -q.coeff 0
    have hq_eq : q = X - C u := by
      have hq1 : q.coeff 1 = 1 := by rw [← hqdeg]; exact hqmon.leadingCoeff
      calc q = C (q.coeff 1) * X + C (q.coeff 0) := eq_X_add_C_of_natDegree_le_one hqdeg.le
        _ = X - C u := by rw [hq1, map_one, one_mul]; simp [u]
    have ha1_fac : D.1 = (X - C v) * (X - C u) := by rw [hq, hq_eq]
    have hb1_v_sq : D.2.eval v ^ 2 = y₂ ^ 2 := by
      have hroot : (curvePoly45 ℚ - D.2 ^ 2).eval v = 0 :=
        dvd_iff_isRoot.mp (dvd_trans ⟨X - C u, ha1_fac⟩ hD.2.2.2)
      simp only [eval_sub, eval_pow] at hroot; linarith only [hroot, hy2]
    have hshared_main : ∀ (y' : ℚ) (hy' : y' ^ 2 = (curvePoly45 ℚ).eval v) (hy'_ne : y' ≠ 0)
        (hb1_v : D.2.eval v = y'), let E' : (ℚ)[X] × (ℚ)[X] := (X - C v, C y')
        IsMumfordRed45 E'.1 E'.2 → BiquadLaw45 D E' := by
      intro y' hy' hy'_ne hb1_v E' hE'
      have hE'_deg : E'.1.natDegree = 1 := natDegree_X_sub_C v
      have hSY_E' : S ![0, 1, v, v ^ 2] = kummerVec45 E' := by
        rw [← show rkummerRat45 E'.1 E'.2 = ![0, 1, v, v ^ 2] by simp [rkummerRat45, E']]
        exact hS_rat E'.1 E'.2 (Or.inl hE'_deg)
      have hd_unit_p : IsUnit (cantor_d45 D E') := by
        by_contra hnu
        have hx_dvd := dvd_X_sub_C_of_not_isUnit hnu
          ((EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _))
        have hroot := dvd_iff_isRoot.mp (hx_dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
        simp only [IsRoot.def, eval_add, E', eval_C, hb1_v] at hroot
        exact hy'_ne (by linarith only [hroot])
      have hsub_eq : cantorAdd45 D (cantorNeg45 E') = (X - C u, C (D.2.eval u)) := by
        have hspec_m := cantor_spec45 (D₂ := cantorNeg45 E') hD (isMumfordRed45_neg hE')
        set d := cantor_d45 D (cantorNeg45 E')
        have hdm_assoc : Associated d (X - C v) := associated_of_dvd_dvd
          ((EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _))
          (EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd ⟨X - C u, ha1_fac⟩ dvd_rfl)
            (by rw [dvd_iff_isRoot, IsRoot.def]; simp [cantorNeg45, E', hb1_v]))
        rcases hdm_assoc with ⟨u_d, hu_d⟩
        have ha3_m : cantor_a3_45 D (cantorNeg45 E') = X - C u := by
          have hquot : (D.1 * (cantorNeg45 E').1) / (d * d) =
              ((u_d * u_d : ((ℚ)[X])ˣ) : (ℚ)[X]) * (X - C u) := by
            apply mul_left_cancel₀ (mul_ne_zero hspec_m.1 hspec_m.1)
            rw [EuclideanDomain.mul_div_cancel' (mul_ne_zero hspec_m.1 hspec_m.1)
              (mul_dvd_mul hspec_m.2.1 hspec_m.2.2.1)]
            rw [ha1_fac, show (cantorNeg45 E').1 = X - C v from rfl, ← hu_d, Units.val_mul]; ring
          have hassoc : Associated ((D.1 * (cantorNeg45 E').1) / (d * d)) (X - C u) :=
            ⟨(u_d * u_d)⁻¹, by
              rw [hquot, mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
                one_mul]⟩
          exact (polyMonic45_eq_of_assoc (fun h0 =>
            (X_sub_C_ne_zero u) (zero_dvd_iff.mp (h0 ▸ hassoc.dvd))) hassoc).trans
            (polyMonic45_of_monic (monic_X_sub_C u))
        have hb3_m : cantor_b3_45 D (cantorNeg45 E') = C (D.2.eval u) := by
          have ha1d : D.1 / d = (u_d : (ℚ)[X]) * (X - C u) := mul_left_cancel₀ hspec_m.1
            (by rw [EuclideanDomain.mul_div_cancel' hspec_m.1 hspec_m.2.1, ha1_fac, ← hu_d]; ring)
          have ha2d : (cantorNeg45 E').1 / d = (u_d : (ℚ)[X]) := mul_left_cancel₀ hspec_m.1
            (by rw [EuclideanDomain.mul_div_cancel' hspec_m.1 hspec_m.2.2.1]
                change X - C v = _; exact hu_d.symm)
          have hh1 : D.1 / d ∣ C (D.2.eval u) - D.2 := by
            rw [ha1d]
            rcases dvd_iff_isRoot.mpr (by simp : (C (D.2.eval u) - D.2).IsRoot u) with ⟨w, hw⟩
            exact ⟨((u_d⁻¹ : ((ℚ)[X])ˣ) : (ℚ)[X]) * w, by
              calc _ = (X - C u) * w := hw
                _ = ((u_d : (ℚ)[X]) * ((u_d⁻¹ : ((ℚ)[X])ˣ) : (ℚ)[X])) * ((X - C u) * w) := by
                      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
                _ = _ := by ring⟩
          have hu := cantor_b3_unique45 hD (isMumfordRed45_neg hE') (C (D.2.eval u)) hh1
            (ha2d ▸ u_d.isUnit.dvd) (by
              rw [ha3_m, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_C]
              simpa using dvd_iff_isRoot.mp (dvd_trans ⟨X - C v, by rw [ha1_fac]; ring⟩ hD.2.2.2))
          rwa [ha3_m, modByMonic_X_sub_C_eq_C_eval, eval_C, eq_comm] at hu
        rw [cantorAdd45_eq, ha3_m, hb3_m, if_pos (by rw [natDegree_X_sub_C]; omega)]
      by_cases huv : u = v
      · obtain ⟨_, ⟨hd_ne, hprod⟩, hH_f, ⟨hH1, hH2, hHF⟩, _, hbiquad⟩ :=
          j45_biquad_deg2_deg1_shared_double_algebra D.1 D.2 hD hdegD v y' hy' hy'_ne
            (by rw [ha1_fac, huv, sq]) hb1_v
        have hzp := hdeg3_red hD hE' (3 * v) (3 * v ^ 2) (v ^ 3) (8 * y' ^ 3) _ _ _ _
          hd_unit_p hd_ne hprod hH_f hH1 hH2 hHF
        have hzm : ∀ i : Fin 4, S ![0, 1, v, v ^ 2] i =
            1 * kummerVec45 (cantorAdd45 D (cantorNeg45 E')) i := fun i => by
          rw [one_mul, hsub_eq, huv, hb1_v, ← hSY_E']
        exact h_transfer D E' (rkummerRat45 D.1 D.2) ![0, 1, v, v ^ 2] _ ![0, 1, v, v ^ 2]
          (5 * (8 * y' ^ 3) ^ 2) 1 (400 * ((curvePoly45 ℚ).eval v) ^ 2)
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_ne)) one_ne_zero
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 (curvePoly45_eval_ne_zero_45 v)))
          hSX_D hSY_E' hzp hzm hbiquad
      · obtain ⟨_, ⟨hd_ne, hprod⟩, hH_f, ⟨hH1, hH2, hHF⟩, _, hbiquad⟩ :=
          j45_biquad_deg2_deg1_shared_distinct_scaled_algebra D.1 D.2 hD hdegD u v y' huv hy'
            hy'_ne ha1_fac hb1_v
        have hzp := hdeg3_red hD hE' (u + 2 * v) (2 * u * v + v ^ 2) (u * v ^ 2)
          (2 * y' * (u - v) ^ 2) _ _ _ _ hd_unit_p hd_ne hprod hH_f hH1 hH2 hHF
        have hzm : ∀ i : Fin 4, S ![0, 1, u, u ^ 2] i =
            1 * kummerVec45 (cantorAdd45 D (cantorNeg45 E')) i := fun i => by
          rw [one_mul, hsub_eq, ← show rkummerRat45 (X - C u) (C (D.2.eval u)) =
            ![0, 1, u, u ^ 2] by simp [rkummerRat45]]
          exact congrFun (hS_rat _ _ (Or.inl (natDegree_X_sub_C u))) i
        exact h_transfer D E' (rkummerRat45 D.1 D.2) ![0, 1, v, v ^ 2] _ ![0, 1, u, u ^ 2]
          (5 * (2 * y' * (u - v) ^ 2) ^ 2) 1 (25 * (u - v) ^ 4)
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_ne)) one_ne_zero
          (mul_ne_zero (by norm_num) (pow_ne_zero 4 (sub_ne_zero.mpr huv)))
          hSX_D hSY_E' hzp hzm hbiquad
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb1_v_sq with hb_pos | hb_neg
    · rw [hE_eq]; exact hshared_main y₂ hy2 hy2_ne hb_pos (hE_eq ▸ hE)
    · apply hneg_E D E
      have hEneg : cantorNeg45 E = (X - C v, C (-y₂)) := by
        rw [hE_eq]; exact Prod.ext rfl C_neg.symm
      rw [hEneg]
      exact hshared_main (-y₂) (by rw [neg_sq]; exact hy2) (neg_ne_zero.mpr hy2_ne) hb_neg
        (hEneg ▸ isMumfordRed45_neg hE)

end SingmastersConjecture
