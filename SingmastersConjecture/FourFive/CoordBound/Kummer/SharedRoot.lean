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
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Defs
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CantorSymDiagZero
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.PolyClassify
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Case1
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Case2a
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Case2bSetupTop3
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Row4
public import SingmastersConjecture.FourFive.CoordBound.Kummer.SharedRoot.ScaleBridge
public import SingmastersConjecture.FourFive.CoordBound.Kummer.SharedRoot.CantorBridges

/-!
# Kummer biquadratic law for shared-root degree-2 divisors (Pillar 5)

Proves `kummer45_biquad_shared_root_deg2` (ported from the LEMMA proof graph).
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

private lemma isCoprime_lin (a b : ℚ) (hab : a ≠ b) : IsCoprime (X - C a) (X - C b) :=
  ⟨C (b - a)⁻¹, -C (b - a)⁻¹, by
    have h : C (b - a)⁻¹ * (X - C a) + (-C (b - a)⁻¹) * (X - C b) = C (b - a)⁻¹ * C (b - a) := by
      rw [map_sub]; ring
    rw [h, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]⟩

private lemma gcd_lin_assoc (r v₁ v₂ : ℚ) (hne : v₁ ≠ v₂) :
    Associated (EuclideanDomain.gcd ((X - C r) * (X - C v₁)) ((X - C r) * (X - C v₂)))
      (X - C r) := by
  apply associated_of_dvd_dvd _ (EuclideanDomain.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _))
  rcases isCoprime_lin v₁ v₂ hne with ⟨s, t, hst⟩
  have hsum := dvd_add
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left ((X - C r) * (X - C v₁))
      ((X - C r) * (X - C v₂))) s)
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right ((X - C r) * (X - C v₁))
      ((X - C r) * (X - C v₂))) t)
  rwa [show s * ((X - C r) * (X - C v₁)) + t * ((X - C r) * (X - C v₂)) = X - C r by
    calc _ = (X - C r) * (s * (X - C v₁) + t * (X - C v₂)) := by ring
      _ = _ := by rw [hst, mul_one]] at hsum

private lemma isUnit_of_dvd_lin {d : (ℚ)[X]} (r : ℚ) (hd : d ∣ X - C r)
    (hnd : ¬ (X - C r ∣ d)) : IsUnit d := by
  by_contra hnu
  have hpos : 0 < d.natDegree :=
    natDegree_pos_of_not_isUnit_of_dvd_monic (monic_X_sub_C r) hnu hd
  rcases hd with ⟨q, hq⟩
  have hqne : q ≠ 0 := fun h0 => X_sub_C_ne_zero r (by rw [hq, h0, mul_zero])
  have hdne : d ≠ 0 := fun h0 => X_sub_C_ne_zero r (by rw [hq, h0, zero_mul])
  have hqdeg : q.natDegree = 0 := by
    have := congrArg natDegree hq; rw [natDegree_X_sub_C, natDegree_mul hdne hqne] at this; omega
  have hqc := eq_C_of_natDegree_eq_zero hqdeg
  have hqc_ne : q.coeff 0 ≠ 0 := fun h0 => hqne (by rw [hqc, h0, map_zero])
  have hq1 : q * C (q.coeff 0)⁻¹ = 1 := by
    conv_lhs => arg 1; rw [hqc]
    rw [← map_mul, mul_inv_cancel₀ hqc_ne, map_one]
  exact hnd ⟨C (q.coeff 0)⁻¹, by rw [hq, mul_assoc, hq1, mul_one]⟩

private lemma lin_interp_spec (r₁ y₁ r₂ y₂ : ℚ) (hr : r₁ ≠ r₂)
    (hF1 : y₁ ^ 2 = (curvePoly45 ℚ).eval r₁) (hF2 : y₂ ^ 2 = (curvePoly45 ℚ).eval r₂) :
    let H := C ((y₂ - y₁) / (r₂ - r₁)) * (X - C r₁) + C y₁
    H.degree < ((2 : ℕ) : WithBot ℕ) ∧ H.eval r₁ = y₁ ∧ H.eval r₂ = y₂ ∧
      (X - C r₁) * (X - C r₂) ∣ curvePoly45 ℚ - H ^ 2 := by
  intro H
  have h1 : H.eval r₁ = y₁ := by simp [H]
  have h2 : H.eval r₂ = y₂ := by simp [H]; field_simp [sub_ne_zero.mpr hr.symm]; ring
  refine ⟨(degree_lt_iff_coeff_zero _ _).mpr fun m hm => by
    simp [H, coeff_X, coeff_C, show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega], h1, h2, ?_⟩
  exact (isCoprime_lin r₁ r₂ hr).mul_dvd
    (by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, h1, hF1, sub_self])
    (by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, h2, hF2, sub_self])

/-- Kummer biquadratic law for shared-root degree-2 divisors (Pillar 5). -/
theorem kummer45_biquad_shared_root_deg2 (D E : Polynomial ℚ × Polynomial ℚ)
    (hD : IsMumfordRed45 D.1 D.2) (hE : IsMumfordRed45 E.1 E.2)
    (hdegD : D.1.natDegree = 2) (hdegE : E.1.natDegree = 2)
    (hncop : ¬ IsCoprime D.1 E.1) (hne : E ≠ D) (hneneg : E ≠ cantorNeg45 D) :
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
  have ⟨hS_biquad, hS_quartic, hB_scale, hsymm⟩ := kummer45_biquad_scale_bridge
  have ⟨hirred, hcancel_lin, hdeg4_cantor_bridge⟩ := kummer45_shared_root_cantor_bridges
  have h_transfer : ∀ (D' E' : (ℚ)[X] × (ℚ)[X]) (X Y z w : Fin 4 → ℚ)
      (cX cY cz cw lam0 : ℚ), cX ≠ 0 → cY ≠ 0 → cz ≠ 0 → cw ≠ 0 → lam0 ≠ 0 →
      (∀ i : Fin 4, S X i = cX * kummerVec45 D' i) →
      (∀ i : Fin 4, S Y i = cY * kummerVec45 E' i) →
      (∀ i : Fin 4, S z i = cz * kummerVec45 (cantorAdd45 D' E') i) →
      (∀ i : Fin 4, S w i = cw * kummerVec45 (cantorAdd45 D' (cantorNeg45 E')) i) →
      (∀ i j : Fin 4, z i * w j + z j * w i = 2 * lam0 * rkummerBiquad45 i j X Y) →
      BiquadLaw45 D' E' :=
    fun D' E' X Y z w cX cY cz cw lam0 hcX hcY hcz hcw hlam0 hX hY hz hw hrel => by
      have hden : lam0 * cX ^ 2 * cY ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hlam0 (pow_ne_zero 2 hcX)) (pow_ne_zero 2 hcY)
      refine ⟨25 * cz * cw / (lam0 * cX ^ 2 * cY ^ 2),
        div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcz) hcw) hden, fun i j => ?_⟩
      have hB := hS_biquad i j X Y
      change kummerBiquad45 i j (S X) (S Y) = _ at hB
      rw [funext hX, funext hY, hB_scale] at hB
      have h' : S z i * S w j + S z j * S w i =
          2 * lam0 * (wsc i * wsc j * rkummerBiquad45 i j X Y) := by
        dsimp only [S]; linear_combination (wsc i * wsc j) * hrel i j
      rw [hz i, hw j, hz j, hw i] at h'
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte] at hB ⊢
        field_simp [hlam0, hcX, hcY]; linear_combination lam0 * hB - (25 / 2 : ℚ) * h'
      · simp only [hij, ↓reduceIte] at hB ⊢
        field_simp [hlam0, hcX, hcY]; linear_combination lam0 * hB - 25 * h'
  have hS_rat : ∀ (a b : (ℚ)[X]), (a.natDegree = 1 ∨ a.natDegree = 2) →
      S (rkummerRat45 a b) = kummerVec45 (a, b) := fun a b hdeg => by
    rcases hdeg with h1 | h2
    · ext i; fin_cases i <;> simp [S, wsc, rkummerRat45, kummerVec45, h1]
    · ext i; fin_cases i <;> simp [S, wsc, rkummerRat45, kummerVec45, h2]; ring
  have hneg_neg : ∀ X : (ℚ)[X] × (ℚ)[X], cantorNeg45 (cantorNeg45 X) = X := fun X =>
    Prod.ext rfl (neg_neg X.2)
  have hneg_E : ∀ (X Y : (ℚ)[X] × (ℚ)[X]), BiquadLaw45 X (cantorNeg45 Y) → BiquadLaw45 X Y :=
    fun X Y ⟨lam, hlam, h⟩ => ⟨lam, hlam, fun i j => by
      have hi := h i j; rw [kummerVec45_neg Y, hneg_neg Y] at hi; rw [hi]; split_ifs <;> ring⟩
  have hswap_DE : ∀ (X Y : (ℚ)[X] × (ℚ)[X]), IsMumfordRed45 X.1 X.2 → IsMumfordRed45 Y.1 Y.2 →
      BiquadLaw45 Y X → BiquadLaw45 X Y :=
    fun X Y hX hY ⟨lam, hlam, h⟩ => by
      have hsymX := kummer45_cantor_sym_and_diag_zero Y X hY hX
      have hsymNY := kummer45_cantor_sym_and_diag_zero (cantorNeg45 Y) X (isMumfordRed45_neg hY) hX
      have hdiff : cantorAdd45 Y (cantorNeg45 X) = cantorNeg45 (cantorAdd45 X (cantorNeg45 Y)) := by
        rw [← hsymNY.1, ← hsymNY.2.1, hneg_neg]
      refine ⟨lam, hlam, fun i j => ?_⟩
      have hi := h i j
      rw [hsymm i j (kummerVec45 X) (kummerVec45 Y), hsymX.1, hdiff, kummerVec45_neg] at hi
      exact hi
  have hne1 : (D.1, D.2) ≠ (E.1, E.2) :=
    fun h => hne (Prod.ext (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm)
  have hne2 : (D.1, D.2) ≠ (E.1, -E.2) := fun h => hneneg (Prod.ext (congrArg Prod.fst h).symm
    (by have hs := congrArg Prod.snd h; change E.2 = -D.2; rw [hs, neg_neg]))
  rcases j45_shared_root_deg2_poly_classify hirred D.1 D.2 E.1 E.2 hD hE hdegD hdegE
      hncop hne1 hne2 with
    ⟨ha_eq, r₁, r₂, y₁, y₂, hr_ne, hy₁, hy₂, hF₁, hF₂, ha1_fac, hb1_eq, hb2_eq⟩ |
    ⟨_, swapped, negated, r, u₂, y_r, y₂, hr_ne_u2, hyr, hy₂, hFr, hFu2, hp2_1, hb2'_eq, hsub⟩
  · obtain ⟨hd1_eq, hd2_eq, ⟨hf1_ne, hf2_ne⟩, hbiquad⟩ :=
      j45_shared_root_deg2_case1_alg r₁ r₂ y₁ y₂ hr_ne hy₁ hy₂ hF₁ hF₂
    let a := (X - C r₁) * (X - C r₂)
    set H₁ := C ((curvePoly45 ℚ).derivative.eval r₁ / (2 * y₁)) * (X - C r₁) + C y₁
    set H₂ := C ((curvePoly45 ℚ).derivative.eval r₂ / (2 * y₂)) * (X - C r₂) + C y₂
    have hH_spec : ∀ (rv yv : ℚ), yv ≠ 0 → yv ^ 2 = (curvePoly45 ℚ).eval rv →
        let Hv := C ((curvePoly45 ℚ).derivative.eval rv / (2 * yv)) * (X - C rv) + C yv
        Hv.degree < ((2 : ℕ) : WithBot ℕ) ∧ Hv.eval rv = yv ∧
          (X - C rv) ^ 2 ∣ curvePoly45 ℚ - Hv ^ 2 := by
      intro rv yv hyv hFv Hv
      refine ⟨(degree_lt_iff_coeff_zero _ _).mpr fun m hm => by
          simp [Hv, coeff_X, coeff_C, show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega],
        by simp [Hv], ?_⟩
      set T := X - C rv
      have hF_exp : curvePoly45 ℚ = C 5 * X ^ 5 - C 25 * X ^ 3 + C 20 * X + C 25 := by
        simp only [curvePoly45, polyF45, map_ofNat]; ring
      have hFv_val : (curvePoly45 ℚ).eval rv = 5 * (rv ^ 5 - 5 * rv ^ 3 + 4 * rv + 5) := by
        rw [hF_exp]; simp; ring
      have hFpv_val : (curvePoly45 ℚ).derivative.eval rv = 25 * rv ^ 4 - 75 * rv ^ 2 + 20 := by
        rw [hF_exp]; simp only [derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow,
          derivative_X, derivative_C, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
          Nat.cast_ofNat, mul_one, add_zero]; ring
      set sv := (curvePoly45 ℚ).derivative.eval rv / (2 * yv)
      have hsv : 2 * yv * sv = (curvePoly45 ℚ).derivative.eval rv := by
        dsimp only [sv]; field_simp [hyv]
      refine ⟨C (50 * rv ^ 3 - 75 * rv - sv ^ 2) + C (50 * rv ^ 2 - 25) * T +
        C (25 * rv) * T ^ 2 + 5 * T ^ 3, ?_⟩
      have hHsq : Hv ^ 2 = C ((curvePoly45 ℚ).eval rv) +
          C ((curvePoly45 ℚ).derivative.eval rv) * T + C (sv ^ 2) * T ^ 2 := by
        calc Hv ^ 2 = C (yv ^ 2) + C (2 * yv * sv) * T + C (sv ^ 2) * T ^ 2 := by
              dsimp only [Hv, T]; simp only [C_mul, C_pow, map_ofNat]; ring
          _ = _ := by rw [hFv, hsv]
      rw [hHsq, hFv_val, hFpv_val, hF_exp]; dsimp only [T]
      simp only [C_add, C_sub, C_mul, C_pow, map_ofNat]; ring
    have hH1 := hH_spec r₁ y₁ hy₁ hF₁; have hH2 := hH_spec r₂ y₂ hy₂ hF₂
    have hb1_r1 : D.2.eval r₁ = y₁ := by rw [hb1_eq]; simp
    have hb1_r2 : D.2.eval r₂ = y₂ := by
      rw [hb1_eq]; simp; field_simp [sub_ne_zero.mpr hr_ne.symm]; ring
    have hb2_r1 : E.2.eval r₁ = y₁ := by rw [hb2_eq]; simp
    have hb2_r2 : E.2.eval r₂ = -y₂ := by
      rw [hb2_eq]; simp; field_simp [sub_ne_zero.mpr hr_ne.symm]; ring
    have hdp_assoc : Associated (cantor_d45 D E) (X - C r₂) := by
      apply associated_of_dvd_dvd
      · have hda : cantor_d45 D E ∣ (X - C r₁) * (X - C r₂) :=
          ha1_fac ▸ (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
        have hcop_r1 : IsCoprime (X - C r₁) (cantor_d45 D E) := by
          rw [← EuclideanDomain.gcd_isUnit_iff]
          refine isUnit_of_dvd_lin r₁ (EuclideanDomain.gcd_dvd_left _ _) fun hxr => ?_
          have hrt := dvd_iff_isRoot.mp (hxr.trans ((EuclideanDomain.gcd_dvd_right _ _).trans
            (EuclideanDomain.gcd_dvd_right _ _)))
          simp only [IsRoot.def, eval_add, hb1_r1, hb2_r1] at hrt
          exact hy₁ (by linarith only [hrt])
        exact hcop_r1.symm.dvd_of_dvd_mul_left hda
      · exact EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd
          (by rw [ha1_fac]; exact dvd_mul_left _ _)
          (by rw [← ha_eq, ha1_fac]; exact dvd_mul_left _ _))
          (by rw [dvd_iff_isRoot, IsRoot.def, eval_add, hb1_r2, hb2_r2]; ring)
    have hadd_p : cantorAdd45 D E = ((X - C r₁) ^ 2, H₁) := by
      have h := hcancel_lin D E hD hE r₂ r₁ r₁ H₁ (by rw [ha1_fac]; ring)
        (by rw [← ha_eq, ha1_fac]; ring) hdp_assoc hH1.1
        (by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, hH1.2.1, hb1_r1, sub_self])
        (by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, hH1.2.1, hb2_r1, sub_self])
        (by rw [← sq]; exact hH1.2.2)
      rwa [← sq] at h
    have hdm_assoc : Associated (cantor_d45 D (cantorNeg45 E)) (X - C r₁) := by
      apply associated_of_dvd_dvd
      · have hda : cantor_d45 D (cantorNeg45 E) ∣ (X - C r₁) * (X - C r₂) :=
          ha1_fac ▸ (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
        have hcop_r2 : IsCoprime (X - C r₂) (cantor_d45 D (cantorNeg45 E)) := by
          rw [← EuclideanDomain.gcd_isUnit_iff]
          refine isUnit_of_dvd_lin r₂ (EuclideanDomain.gcd_dvd_left _ _) fun hxr => ?_
          have hrt := dvd_iff_isRoot.mp (hxr.trans ((EuclideanDomain.gcd_dvd_right _ _).trans
            (EuclideanDomain.gcd_dvd_right _ _)))
          simp only [cantorNeg45, IsRoot.def, eval_add, eval_neg, hb1_r2, hb2_r2] at hrt
          exact hy₂ (by linarith only [hrt])
        exact hcop_r2.symm.dvd_of_dvd_mul_right hda
      · exact EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd
          (by rw [ha1_fac]; exact dvd_mul_right _ _)
          (by change _ ∣ E.1; rw [← ha_eq, ha1_fac]; exact dvd_mul_right _ _))
          (by rw [dvd_iff_isRoot, IsRoot.def]; simp [cantorNeg45, hb1_r1, hb2_r1])
    have hadd_m : cantorAdd45 D (cantorNeg45 E) = ((X - C r₂) ^ 2, H₂) := by
      have h := hcancel_lin D (cantorNeg45 E) hD (isMumfordRed45_neg hE) r₁ r₂ r₂ H₂ ha1_fac
        (by change E.1 = _; rw [← ha_eq, ha1_fac]) hdm_assoc hH2.1
        (by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, hH2.2.1, hb1_r2, sub_self])
        (by rw [dvd_iff_isRoot, IsRoot.def]; simp only [cantorNeg45, eval_sub, eval_neg, hb2_r2]
            rw [hH2.2.1]; ring)
        (by rw [← sq]; exact hH2.2.2)
      rwa [← sq] at h
    have hdeg_r : ∀ rv : ℚ, ((X - C rv) ^ 2).natDegree = 2 := fun rv => by
      rw [natDegree_pow, natDegree_X_sub_C]
    exact h_transfer D E (rkummerRat45 a D.2) (rkummerRat45 a E.2)
      (rkummerDeltaR45 ![0, 1, r₁, r₁ ^ 2]) (rkummerDeltaR45 ![0, 1, r₂, r₂ ^ 2])
      1 1 (4 * (polyF45 ℚ).eval r₁) (4 * (polyF45 ℚ).eval r₂) ((r₁ - r₂) ^ 4)
      one_ne_zero one_ne_zero hf1_ne hf2_ne (pow_ne_zero 4 (sub_ne_zero.mpr hr_ne))
      (fun i => by
        dsimp only [a]; rw [one_mul, ← ha1_fac]; exact congrFun (hS_rat D.1 D.2 (Or.inr hdegD)) i)
      (fun i => by
        dsimp only [a]; rw [one_mul, ← ha1_fac, ha_eq]
        exact congrFun (hS_rat E.1 E.2 (Or.inr hdegE)) i)
      (fun i => by
        rw [hadd_p]; dsimp only [S]; rw [hd1_eq i]
        have h2 := congrFun (hS_rat _ H₁ (Or.inr (hdeg_r r₁))) i; dsimp only [S] at h2
        rw [mul_left_comm, h2])
      (fun i => by
        rw [hadd_m]; dsimp only [S]; rw [hd2_eq i]
        have h2 := congrFun (hS_rat _ H₂ (Or.inr (hdeg_r r₂))) i; dsimp only [S] at h2
        rw [mul_left_comm, h2])
      (by rw [hb1_eq, hb2_eq]; exact hbiquad)
  · let p₁ := if swapped then E else D
    let p₂ := if swapped then D else E
    let E' := if negated then cantorNeg45 p₂ else p₂
    have hp1_red : IsMumfordRed45 p₁.1 p₁.2 := by dsimp only [p₁]; split_ifs <;> assumption
    have hp2_red : IsMumfordRed45 p₂.1 p₂.2 := by dsimp only [p₂]; split_ifs <;> assumption
    have hp1_deg : p₁.1.natDegree = 2 := by dsimp only [p₁]; split_ifs <;> assumption
    have hp2_deg : p₂.1.natDegree = 2 := by dsimp only [p₂]; split_ifs <;> assumption
    have hE'_red : IsMumfordRed45 E'.1 E'.2 := by
      dsimp only [E']; split_ifs <;> first | exact isMumfordRed45_neg hp2_red | exact hp2_red
    have hE'_1 : E'.1 = (X - C r) * (X - C u₂) := by
      have h1 : E'.1 = p₂.1 := by dsimp only [E', cantorNeg45]; split_ifs <;> rfl
      rw [h1]; exact hp2_1
    have hE'_2 : E'.2 = C ((y₂ - y_r) / (u₂ - r)) * (X - C r) + C y_r := by
      have h2 : E'.2 = if negated then -p₂.2 else p₂.2 := by
        dsimp only [E', cantorNeg45]; split_ifs <;> rfl
      rw [h2]; exact hb2'_eq
    have hE'_deg : E'.1.natDegree = 2 := by
      have h1 : E'.1 = p₂.1 := by dsimp only [E', cantorNeg45]; split_ifs <;> rfl
      rw [h1]; exact hp2_deg
    have hE'_eval_r : E'.2.eval r = y_r := by rw [hE'_2]; simp
    have hE'_eval_u2 : E'.2.eval u₂ = y₂ := by
      rw [hE'_2]; simp; field_simp [sub_ne_zero.mpr hr_ne_u2.symm]; ring
    have hgoal_norm : BiquadLaw45 p₁ E' := by
      rcases hsub with ⟨hp1_1, hp1_2⟩ | ⟨u₁, y₁, hu1_r, hu1_u2, hy₁, hFu1, hp1_1, hp1_2⟩
      · obtain ⟨hDE2_ne, hAE2, hHE2, hfac, ⟨hd1, hd2⟩, hbiquad⟩ :=
          j45_shared_root_deg2_case2a_alg r u₂ y_r y₂ hr_ne_u2.symm hyr hy₂ hFr hFu2
        have hc1_dbl := j45_shared_root_deg2_case1_alg r u₂ y_r y₂ hr_ne_u2 hyr hy₂ hFr hFu2
        dsimp only at hc1_dbl
        have hp1_eval_r : p₁.2.eval r = y_r := by rw [hp1_2]; simp
        have hgcd_r : Associated (EuclideanDomain.gcd p₁.1 E'.1) (X - C r) := by
          rw [hp1_1, hE'_1, sq]; exact gcd_lin_assoc r r u₂ hr_ne_u2
        have hd_unit_p : IsUnit (cantor_d45 p₁ E') := by
          refine isUnit_of_dvd_lin r (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hgcd_r.dvd)
            fun hxr => ?_
          have hrt := dvd_iff_isRoot.mp (hxr.trans (EuclideanDomain.gcd_dvd_right _ _))
          simp only [IsRoot.def, eval_add, hp1_eval_r, hE'_eval_r] at hrt
          exact hyr (by linarith only [hrt])
        have hprod_eq : p₁.1 * E'.1 = j45Sr2aAE2 r u₂ := by
          rw [hp1_1, hE'_1]; dsimp [j45Sr2aAE2]; ring
        set HE2 := j45Sr2aHE2 r u₂ y_r y₂
        obtain ⟨μ, hμ_ne, hzp⟩ := hdeg4_cantor_bridge p₁ E' hp1_red hE'_red
          (3 * r + u₂) (3 * r ^ 2 + 3 * r * u₂) (r ^ 3 + 3 * r ^ 2 * u₂) (r ^ 3 * u₂)
          (HE2.coeff 3) (HE2.coeff 2) (HE2.coeff 1) (HE2.coeff 0)
          (j45Sr2aDE2 r u₂ y_r) HE2 hd_unit_p hDE2_ne (hprod_eq.trans hAE2) hHE2
          (by rw [hp1_1, hp1_2]; exact hd1) (by rw [hE'_1, hE'_2]; exact hd2)
          (by rw [hprod_eq]; exact hfac)
        have hdm_assoc : Associated (cantor_d45 p₁ (cantorNeg45 E')) (X - C r) :=
          associated_of_dvd_dvd (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hgcd_r.dvd)
            (EuclideanDomain.dvd_gcd hgcd_r.symm.dvd (by
              rw [dvd_iff_isRoot, IsRoot.def]; simp [cantorNeg45, hp1_eval_r, hE'_eval_r]))
        obtain ⟨hRmU_deg, hRmU_r, hRmU_u2, hRmU_F⟩ :=
          lin_interp_spec r y_r u₂ (-y₂) hr_ne_u2 hFr (by rw [neg_sq]; exact hFu2)
        let H_RmU := C ((-y₂ - y_r) / (u₂ - r)) * (X - C r) + C y_r
        have hadd_m : cantorAdd45 p₁ (cantorNeg45 E') = ((X - C r) * (X - C u₂), H_RmU) :=
          hcancel_lin p₁ (cantorNeg45 E') hp1_red (isMumfordRed45_neg hE'_red) r r u₂ H_RmU
            (by rw [hp1_1, sq]) hE'_1 hdm_assoc hRmU_deg
            (by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, hRmU_r, hp1_eval_r, sub_self])
            (by rw [dvd_iff_isRoot, IsRoot.def]; simp only [cantorNeg45, eval_sub, eval_neg,
                hE'_eval_u2]; rw [hRmU_u2]; ring) hRmU_F
        have h5ur_ne : 5 * (u₂ - r) ^ 2 ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hr_ne_u2.symm))
        have hdeg_ru : ((X - C r) * (X - C u₂)).natDegree = 2 := by
          rw [natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero u₂), natDegree_X_sub_C,
            natDegree_X_sub_C]
        exact h_transfer p₁ E' (rkummerDeltaR45 ![0, 1, r, r ^ 2]) (j45Sr2aYUs r u₂ y_r y₂)
          (fun i => j45Sr2aZE2 r u₂ y_r y₂ i / 125) (j45Sr2aYUs r u₂ y_r (-y₂))
          (4 * (polyF45 ℚ).eval r) (5 * (u₂ - r) ^ 2) (μ / 125) (5 * (u₂ - r) ^ 2)
          ((u₂ - r) ^ 2) hc1_dbl.2.2.1.1 h5ur_ne (div_ne_zero hμ_ne (by norm_num)) h5ur_ne
          (pow_ne_zero 2 (sub_ne_zero.mpr hr_ne_u2.symm))
          (fun i => by
            dsimp only [S]; rw [hc1_dbl.1 i]
            have h2 := congrFun (hS_rat p₁.1 p₁.2 (Or.inr hp1_deg)) i
            rw [hp1_1, hp1_2] at h2; dsimp only [S] at h2
            rw [mul_left_comm, h2, ← hp1_1, ← hp1_2])
          (fun i => by
            dsimp only [S, j45Sr2aYUs]
            have h2 := congrFun (hS_rat E'.1 E'.2 (Or.inr hE'_deg)) i
            rw [hE'_1, hE'_2] at h2; dsimp only [S] at h2
            rw [mul_left_comm, h2, ← hE'_1, ← hE'_2])
          (fun i => by
            dsimp only [S]
            have h1 : wsc i * j45Sr2aZE2 r u₂ y_r y₂ i = μ * kummerVec45 (cantorAdd45 p₁ E') i :=
              hzp i
            change wsc i * (j45Sr2aZE2 r u₂ y_r y₂ i / 125) = _; rw [mul_div_assoc', h1]; ring)
          (fun i => by
            rw [hadd_m]; dsimp only [S, j45Sr2aYUs]
            have h2 := congrFun (hS_rat _ H_RmU (Or.inr hdeg_ru)) i; dsimp only [S] at h2
            rw [mul_left_comm, h2])
          hbiquad
      · set h₁ : ℚ := u₁ - r; set h₂ : ℚ := u₂ - r
        have hh1 : h₁ ≠ 0 := sub_ne_zero.mpr hu1_r
        have hh2 : h₂ ≠ 0 := sub_ne_zero.mpr hr_ne_u2.symm
        have hdiff : h₁ ≠ h₂ := fun h => hu1_u2 (by dsimp [h₁, h₂] at h; linarith)
        have hrh1 : r + h₁ = u₁ := by dsimp [h₁]; ring
        have hrh2 : r + h₂ = u₂ := by dsimp [h₂]; ring
        obtain ⟨hDcl_ne, hFr_eq, hX_eq, hY_eq, hAcl, hHcl, ⟨_, _, _, hz0, hz1, hz2, hz3⟩, hfac,
          ⟨hd1, hd2⟩, hW_eq, htop3⟩ := j45_shared_root_deg2_case2b_setup_top3 r h₁ h₂ y_r y₁ y₂
            hh1 hh2 hdiff hyr hFr (by rw [hrh1]; exact hFu1) (by rw [hrh2]; exact hFu2)
        set x₄ := j45Sr2X4 r h₁ y_r y₁; set y₄ := j45Sr2X4 r h₂ y_r y₂
        set vX := j45Sr2X r h₁ x₄; set vY := j45Sr2X r h₂ y₄
        set ZE := j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂; set WP := j45Sr2WPoly r h₁ h₂ x₄ y₄
        have hSX : S vX = kummerVec45 p₁ := by
          rw [hX_eq, hrh1, ← hp1_1, show (y₁ - y_r) / h₁ = (y₁ - y_r) / (u₁ - r) from rfl, ← hp1_2]
          exact hS_rat p₁.1 p₁.2 (Or.inr hp1_deg)
        have hSY : S vY = kummerVec45 E' := by
          rw [hY_eq, hrh2, ← hE'_1, show (y₂ - y_r) / h₂ = (y₂ - y_r) / (u₂ - r) from rfl, ← hE'_2]
          exact hS_rat E'.1 E'.2 (Or.inr hE'_deg)
        have hKx : rkummerQuarticR45 vX = 0 := by
          have hq := (kummer45_cantor_sym_and_diag_zero p₁ E' hp1_red hE'_red).2.2.2.1
          rw [← hSX, hS_quartic] at hq; linarith only [hq]
        have hKy : rkummerQuarticR45 vY = 0 := by
          have hq := (kummer45_cantor_sym_and_diag_zero E' p₁ hE'_red hp1_red).2.2.2.1
          rw [← hSY, hS_quartic] at hq; linarith only [hq]
        obtain ⟨hr03, hr13, hr23, hr33⟩ :=
          j45_shared_root_deg2_case2b_row4_poly r h₁ h₂ x₄ y₄ hKx hKy
        have hFr_ne : j45Sr2Fr r ≠ 0 := by rw [← hFr_eq, ← hFr]; exact pow_ne_zero 2 hyr
        have h20Fr_ne : 20 * j45Sr2Fr r ≠ 0 := mul_ne_zero (by norm_num) hFr_ne
        have hbiquad_all : ∀ i j : Fin 4, ZE i * WP j + ZE j * WP i =
            2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) * rkummerBiquad45 i j vX vY := by
          have h_symm_B : ∀ a b : Fin 4, rkummerBiquad45 a b vX vY = rkummerBiquad45 b a vX vY :=
            fun a b => by fin_cases a <;> fin_cases b <;> rfl
          let rhs (a b : Fin 4) :=
            2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) * rkummerBiquad45 a b vX vY
          have h03' : ZE 0 * WP 3 + ZE 3 * WP 0 = rhs 0 3 := by
            rw [← hz0, ← hz3] at hr03; apply mul_left_cancel₀ h20Fr_ne; linear_combination hr03
          have h13' : ZE 1 * WP 3 + ZE 3 * WP 1 = rhs 1 3 := by
            rw [← hz1, ← hz3] at hr13; apply mul_left_cancel₀ h20Fr_ne; linear_combination hr13
          have h23' : ZE 2 * WP 3 + ZE 3 * WP 2 = rhs 2 3 := by
            rw [← hz2, ← hz3] at hr23; apply mul_left_cancel₀ h20Fr_ne; linear_combination hr23
          have h33' : ZE 3 * WP 3 + ZE 3 * WP 3 = rhs 3 3 := by
            rw [← hz3] at hr33; apply mul_left_cancel₀ h20Fr_ne; linear_combination hr33
          intro i j; fin_cases i <;> fin_cases j <;>
            first
            | exact htop3 hKx hKy _ _ (by decide) (by decide)
            | exact h03' | exact h13' | exact h23' | exact h33'
            | exact (add_comm _ _).trans (h03'.trans (congrArg _ (h_symm_B 0 3)))
            | exact (add_comm _ _).trans (h13'.trans (congrArg _ (h_symm_B 1 3)))
            | exact (add_comm _ _).trans (h23'.trans (congrArg _ (h_symm_B 2 3)))
        have hp1_eval_r : p₁.2.eval r = y_r := by rw [hp1_2]; simp
        have hp1_eval_u1 : p₁.2.eval u₁ = y₁ := by
          rw [hp1_2]; simp; field_simp [sub_ne_zero.mpr hu1_r]; ring
        have hgcd_r : Associated (EuclideanDomain.gcd p₁.1 E'.1) (X - C r) := by
          rw [hp1_1, hE'_1]; exact gcd_lin_assoc r u₁ u₂ hu1_u2
        have hd_unit_p : IsUnit (cantor_d45 p₁ E') := by
          refine isUnit_of_dvd_lin r (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hgcd_r.dvd)
            fun hxr => ?_
          have hrt := dvd_iff_isRoot.mp (hxr.trans (EuclideanDomain.gcd_dvd_right _ _))
          simp only [IsRoot.def, eval_add, hp1_eval_r, hE'_eval_r] at hrt
          exact hyr (by linarith only [hrt])
        have hprod_eq : p₁.1 * E'.1 = j45Sr2Acl r h₁ h₂ := by
          rw [hp1_1, hE'_1]; dsimp [j45Sr2Acl]; rw [hrh1, hrh2]; ring
        set Hcl := j45Sr2Hcl r h₁ h₂ y_r y₁ y₂
        obtain ⟨μ, hμ_ne, hzp⟩ := hdeg4_cantor_bridge p₁ E' hp1_red hE'_red
          (2 * r + (r + h₁) + (r + h₂))
          (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r + h₂))
          (r ^ 2 * ((r + h₁) + (r + h₂)) + 2 * r * (r + h₁) * (r + h₂))
          (r ^ 2 * (r + h₁) * (r + h₂))
          (Hcl.coeff 3) (Hcl.coeff 2) (Hcl.coeff 1) (Hcl.coeff 0)
          (2 * y_r * (h₁ - h₂)) Hcl hd_unit_p hDcl_ne
          (hprod_eq.trans hAcl) hHcl (by rw [hp1_1, hp1_2, ← hrh1]; exact hd1)
          (by rw [hE'_1, hE'_2, ← hrh2]; exact hd2) (by rw [hprod_eq]; exact hfac)
        have hdm_assoc : Associated (cantor_d45 p₁ (cantorNeg45 E')) (X - C r) :=
          associated_of_dvd_dvd (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hgcd_r.dvd)
            (EuclideanDomain.dvd_gcd hgcd_r.symm.dvd (by
              rw [dvd_iff_isRoot, IsRoot.def]; simp [cantorNeg45, hp1_eval_r, hE'_eval_r]))
        obtain ⟨hdiff_deg, hdiff_u1, hdiff_u2, hdiff_F⟩ :=
          lin_interp_spec u₁ y₁ u₂ (-y₂) hu1_u2 hFu1 (by rw [neg_sq]; exact hFu2)
        let H_diff := C ((-y₂ - y₁) / (u₂ - u₁)) * (X - C u₁) + C y₁
        have hadd_m : cantorAdd45 p₁ (cantorNeg45 E') = ((X - C u₁) * (X - C u₂), H_diff) :=
          hcancel_lin p₁ (cantorNeg45 E') hp1_red (isMumfordRed45_neg hE'_red) r u₁ u₂ H_diff
            hp1_1 hE'_1 hdm_assoc hdiff_deg
            (by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, hdiff_u1, hp1_eval_u1, sub_self])
            (by rw [dvd_iff_isRoot, IsRoot.def]; simp only [cantorNeg45, eval_sub, eval_neg,
                hE'_eval_u2]; rw [hdiff_u2]; ring) hdiff_F
        have h4Frh_ne : 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hFr_ne) (pow_ne_zero 2 (sub_ne_zero.mpr hdiff))
        have h100Frh_ne : 100 * j45Sr2Fr r * (h₁ - h₂) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hFr_ne) (pow_ne_zero 2 (sub_ne_zero.mpr hdiff))
        have hdeg_u12 : ((X - C u₁) * (X - C u₂)).natDegree = 2 := by
          rw [natDegree_mul (X_sub_C_ne_zero u₁) (X_sub_C_ne_zero u₂), natDegree_X_sub_C,
            natDegree_X_sub_C]
        exact h_transfer p₁ E' vX vY ZE WP
          1 1 μ (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2)
          one_ne_zero one_ne_zero hμ_ne h4Frh_ne h100Frh_ne (fun i => by rw [one_mul, hSX])
          (fun i => by rw [one_mul, hSY])
          (fun i => show S ZE i = μ * kummerVec45 (cantorAdd45 p₁ E') i from hzp i)
          (fun i => by
            rw [← hW_eq, hadd_m]; dsimp only [S, j45Sr2WVec]; rw [hrh1, hrh2]
            have h2 := congrFun (hS_rat _ H_diff (Or.inr hdeg_u12)) i; dsimp only [S] at h2
            rw [mul_left_comm, h2])
          hbiquad_all
    have hgoal_p : BiquadLaw45 p₁ p₂ := by
      dsimp only [E'] at hgoal_norm; split_ifs at hgoal_norm
      · exact hneg_E p₁ p₂ hgoal_norm
      · exact hgoal_norm
    dsimp only [p₁, p₂] at hgoal_p; split_ifs at hgoal_p
    · exact hswap_DE D E hD hE hgoal_p
    · exact hgoal_p

end SingmastersConjecture
