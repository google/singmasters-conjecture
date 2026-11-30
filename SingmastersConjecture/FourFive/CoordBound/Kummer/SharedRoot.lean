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

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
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
              kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i) :=
  by
  let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]
  let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v i => wsc i * v i
  have hS_biquad : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      kummerBiquad45 i j (S X) (S Y) =
        (if i = j then 25 else 50) * (wsc i * wsc j) * rkummerBiquad45 i j X Y :=
    kummer45_biquad_scale_bridge.1
  have hS_quartic : ∀ (X : Fin 4 → ℚ), kummerQuartic45 (S X) = 25 * rkummerQuarticR45 X :=
    kummer45_biquad_scale_bridge.2.1
  have hB_scale : ∀ (i j : Fin 4) (c₁ c₂ : ℚ) (k l : Fin 4 → ℚ),
      kummerBiquad45 i j (fun t => c₁ * k t) (fun t => c₂ * l t) =
        c₁ ^ 2 * c₂ ^ 2 * kummerBiquad45 i j k l :=
    kummer45_biquad_scale_bridge.2.2.1
  have p5cs_kummerBiquad45_symm : ∀ (i j : Fin 4) (k l : Fin 4 → ℚ),
      kummerBiquad45 i j l k = kummerBiquad45 i j k l :=
    kummer45_biquad_scale_bridge.2.2.2
  have p5cs_irred_polyF45 : Irreducible (polyF45 ℚ) :=
    kummer45_shared_root_cantor_bridges.1
  let p5cs_d : Polynomial ℚ × Polynomial ℚ → Polynomial ℚ × Polynomial ℚ → Polynomial ℚ :=
      fun D₁ D₂ =>
    EuclideanDomain.gcd (EuclideanDomain.gcd D₁.1 D₂.1) (D₁.2 + D₂.2)
  have hcancel_lin : ∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ)
      (_h₁ : IsMumfordRed45 D₁.1 D₁.2) (_h₂ : IsMumfordRed45 D₂.1 D₂.2)
      (r v₁ v₂ : ℚ) (H : Polynomial ℚ),
      D₁.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₁) →
      D₂.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₂) →
      Associated (p5cs_d D₁ D₂) (Polynomial.X - Polynomial.C r) →
      H.degree < ((2 : ℕ) : WithBot ℕ) →
      Polynomial.X - Polynomial.C v₁ ∣ H - D₁.2 →
      Polynomial.X - Polynomial.C v₂ ∣ H - D₂.2 →
      (Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂) ∣ curvePoly45 ℚ - H ^ 2 →
      cantorAdd45 D₁ D₂ = ((Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂),
        H) :=
    kummer45_shared_root_cantor_bridges.2.1
  have hdeg4_cantor_bridge : ∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ)
      (_h₁ : IsMumfordRed45 D₁.1 D₁.2) (_h₂ : IsMumfordRed45 D₂.1 D₂.2)
      (E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D_den : ℚ) (H_num : Polynomial ℚ),
      IsUnit (p5cs_d D₁ D₂) →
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
      ∃ μ : ℚ, μ ≠ 0 ∧ ∀ i : Fin 4, S z i = μ * kummerVec45 (cantorAdd45 D₁ D₂) i :=
    kummer45_shared_root_cantor_bridges.2.2
  have p5cs_isMumfordRed45_neg : ∀ {a b : Polynomial ℚ} (h : IsMumfordRed45 a b),
      IsMumfordRed45 a (-b) := by
    intro a b h
    refine ⟨h.1, h.2.1, ?_, ?_⟩
    · simpa [Polynomial.degree_neg] using h.2.2.1
    · simpa [neg_sq] using h.2.2.2
  have p5cs_kummerVec45_neg : ∀ (D : Polynomial ℚ × Polynomial ℚ),
      kummerVec45 (cantorNeg45 D) = kummerVec45 D := by
    intro D
    dsimp only [kummerVec45, cantorNeg45]
    split_ifs
    · rfl
    · rfl
    · simp only [Polynomial.coeff_neg, neg_sq]
  have h_transfer : ∀ (D' E' : Polynomial ℚ × Polynomial ℚ) (X Y z w : Fin 4 → ℚ)
      (cX cY cz cw lam0 : ℚ), cX ≠ 0 → cY ≠ 0 → cz ≠ 0 → cw ≠ 0 → lam0 ≠ 0 →
      (∀ i : Fin 4, S X i = cX * kummerVec45 D' i) →
      (∀ i : Fin 4, S Y i = cY * kummerVec45 E' i) →
      (∀ i : Fin 4, S z i = cz * kummerVec45 (cantorAdd45 D' E') i) →
      (∀ i : Fin 4, S w i = cw * kummerVec45 (cantorAdd45 D' (cantorNeg45 E')) i) →
      (∀ i j : Fin 4, z i * w j + z j * w i = 2 * lam0 * rkummerBiquad45 i j X Y) →
      ∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j (kummerVec45 D') (kummerVec45 E') =
            lam * (if i = j then
                kummerVec45 (cantorAdd45 D' E') i * kummerVec45 (cantorAdd45 D' (cantorNeg45 E')) i
              else
                kummerVec45 (cantorAdd45 D' E') i *
                  kummerVec45 (cantorAdd45 D' (cantorNeg45 E')) j +
                kummerVec45 (cantorAdd45 D' E') j *
                  kummerVec45 (cantorAdd45 D' (cantorNeg45 E')) i) := by
    intro D' E' X Y z w cX cY cz cw lam0 hcX hcY hcz hcw hlam0 hX hY hz hw hrel
    have hden : lam0 * cX ^ 2 * cY ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hlam0 (pow_ne_zero 2 hcX)) (pow_ne_zero 2 hcY)
    refine ⟨25 * cz * cw / (lam0 * cX ^ 2 * cY ^ 2),
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcz) hcw) hden, fun i j => ?_⟩
    have hSX : S X = fun t => cX * kummerVec45 D' t := funext hX
    have hSY : S Y = fun t => cY * kummerVec45 E' t := funext hY
    have hB := hS_biquad i j X Y
    rw [hSX, hSY, hB_scale] at hB
    have h := hrel i j
    have h' : S z i * S w j + S z j * S w i =
        2 * lam0 * (wsc i * wsc j * rkummerBiquad45 i j X Y) := by
      dsimp only [S]
      linear_combination (wsc i * wsc j) * h
    rw [hz i, hw j, hz j, hw i] at h'
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at hB ⊢
      field_simp [hlam0, hcX, hcY]
      linear_combination lam0 * hB - (25 / 2 : ℚ) * h'
    · simp only [hij, ↓reduceIte] at hB ⊢
      field_simp [hlam0, hcX, hcY]
      linear_combination lam0 * hB - 25 * h'
  have hS_rat : ∀ (a b : Polynomial ℚ), (a.natDegree = 1 ∨ a.natDegree = 2) →
      S (rkummerRat45 a b) = kummerVec45 (a, b) := by
    intro a b hdeg
    rcases hdeg with h1 | h2
    · ext i
      dsimp only [S, wsc, rkummerRat45, kummerVec45]
      simp only [h1, Nat.one_ne_zero, ↓reduceIte]
      fin_cases i
      · change 1 * 0 = 0; ring
      · change 1 * 1 = 1; ring
      · change 1 * (-a.coeff 0) = -a.coeff 0; ring
      · change 5 * (-a.coeff 0) ^ 2 = 5 * (-a.coeff 0) ^ 2; ring
    · ext i
      dsimp only [S, wsc, rkummerRat45, kummerVec45]
      simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      fin_cases i
      · change 1 * 1 = 1; ring
      · change 1 * (-a.coeff 1) = -a.coeff 1; ring
      · change 1 * a.coeff 0 = a.coeff 0; ring
      · change 5 * ((1 / 5 : ℚ) * b.coeff 1 ^ 2 - -a.coeff 1 * ((-a.coeff 1) ^ 2 - a.coeff 0 - 5)) =
          b.coeff 1 ^ 2 - 5 * -a.coeff 1 * ((-a.coeff 1) ^ 2 - a.coeff 0 - 5); ring
  have hneg_neg : ∀ X : Polynomial ℚ × Polynomial ℚ, cantorNeg45 (cantorNeg45 X) = X := fun X =>
    Prod.ext rfl (neg_neg X.2)
  have hneg_E : ∀ (X Y : Polynomial ℚ × Polynomial ℚ),
      (∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j (kummerVec45 X) (kummerVec45 (cantorNeg45 Y)) =
            lam * (if i = j then
                kummerVec45 (cantorAdd45 X (cantorNeg45 Y)) i *
                  kummerVec45 (cantorAdd45 X (cantorNeg45 (cantorNeg45 Y))) i
              else
                kummerVec45 (cantorAdd45 X (cantorNeg45 Y)) i *
                  kummerVec45 (cantorAdd45 X (cantorNeg45 (cantorNeg45 Y))) j +
                kummerVec45 (cantorAdd45 X (cantorNeg45 Y)) j *
                  kummerVec45 (cantorAdd45 X (cantorNeg45 (cantorNeg45 Y))) i)) →
      ∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j (kummerVec45 X) (kummerVec45 Y) =
            lam * (if i = j then
                kummerVec45 (cantorAdd45 X Y) i * kummerVec45 (cantorAdd45 X (cantorNeg45 Y)) i
              else
                kummerVec45 (cantorAdd45 X Y) i * kummerVec45 (cantorAdd45 X (cantorNeg45 Y)) j +
                kummerVec45 (cantorAdd45 X Y) j * kummerVec45 (cantorAdd45 X (cantorNeg45 Y)) i) :=
                  by
    intro X Y ⟨lam, hlam, h⟩
    refine ⟨lam, hlam, fun i j => ?_⟩
    have hi := h i j
    rw [p5cs_kummerVec45_neg Y, hneg_neg Y] at hi
    rw [hi]
    split_ifs <;> ring
  have hswap_DE : ∀ (X Y : Polynomial ℚ × Polynomial ℚ),
      IsMumfordRed45 X.1 X.2 → IsMumfordRed45 Y.1 Y.2 →
      (∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j (kummerVec45 Y) (kummerVec45 X) =
            lam * (if i = j then
                kummerVec45 (cantorAdd45 Y X) i * kummerVec45 (cantorAdd45 Y (cantorNeg45 X)) i
              else
                kummerVec45 (cantorAdd45 Y X) i * kummerVec45 (cantorAdd45 Y (cantorNeg45 X)) j +
                kummerVec45 (cantorAdd45 Y X) j * kummerVec45 (cantorAdd45 Y (cantorNeg45 X)) i)) →
      ∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j (kummerVec45 X) (kummerVec45 Y) =
            lam * (if i = j then
                kummerVec45 (cantorAdd45 X Y) i * kummerVec45 (cantorAdd45 X (cantorNeg45 Y)) i
              else
                kummerVec45 (cantorAdd45 X Y) i * kummerVec45 (cantorAdd45 X (cantorNeg45 Y)) j +
                kummerVec45 (cantorAdd45 X Y) j * kummerVec45 (cantorAdd45 X (cantorNeg45 Y)) i) :=
                  by
    intro X Y hX hY ⟨lam, hlam, h⟩
    have hcomm : cantorAdd45 Y X = cantorAdd45 X Y :=
      (kummer45_cantor_sym_and_diag_zero Y X hY hX).1
    have hdiff : cantorAdd45 Y (cantorNeg45 X) = cantorNeg45 (cantorAdd45 X (cantorNeg45 Y)) := by
      have h1 : cantorAdd45 Y (cantorNeg45 X) =
          cantorAdd45 (cantorNeg45 (cantorNeg45 Y)) (cantorNeg45 X) := by
        rw [hneg_neg Y]
      rw [h1,
          (kummer45_cantor_sym_and_diag_zero (cantorNeg45 Y) X (p5cs_isMumfordRed45_neg hY) hX).2.1,
        (kummer45_cantor_sym_and_diag_zero (cantorNeg45 Y) X (p5cs_isMumfordRed45_neg hY) hX).1]
    refine ⟨lam, hlam, fun i j => ?_⟩
    have hi := h i j
    rw [p5cs_kummerBiquad45_symm i j (kummerVec45 X) (kummerVec45 Y), hcomm, hdiff,
      p5cs_kummerVec45_neg] at hi
    exact hi
  have hcop_lin : ∀ a b : ℚ, a ≠ b → IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X -
      Polynomial.C b) := by
    intro a b hab
    have hne' : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
    have hinv : Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ hne', map_one]
    calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
          (-Polynomial.C (b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
        = Polynomial.C (b - a)⁻¹ * (Polynomial.C b - Polynomial.C a) := by ring
      _ = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by rw [map_sub]
      _ = 1 := hinv
  have hgcd_lin_assoc : ∀ r v₁ v₂ : ℚ, v₁ ≠ v₂ →
      Associated (EuclideanDomain.gcd ((Polynomial.X - Polynomial.C r) * (Polynomial.X -
        Polynomial.C v₁))
        ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₂)))
        (Polynomial.X - Polynomial.C r) := by
    intro r v₁ v₂ hne'
    apply associated_of_dvd_dvd
    · have hcop := hcop_lin v₁ v₂ hne'
      rcases hcop with ⟨s, t, hst⟩
      set g := EuclideanDomain.gcd ((Polynomial.X - Polynomial.C r) * (Polynomial.X -
          Polynomial.C v₁))
        ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₂))
      have h1 : g ∣ (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₁) :=
        EuclideanDomain.gcd_dvd_left _ _
      have h2 : g ∣ (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₂) :=
        EuclideanDomain.gcd_dvd_right _ _
      have hsum := dvd_add (dvd_mul_of_dvd_right h1 s) (dvd_mul_of_dvd_right h2 t)
      have heq : s * ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₁)) +
          t * ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₂)) =
          Polynomial.X - Polynomial.C r := by
        calc _ = (Polynomial.X - Polynomial.C r) *
              (s * (Polynomial.X - Polynomial.C v₁) + t * (Polynomial.X - Polynomial.C v₂)) := by
                ring
          _ = (Polynomial.X - Polynomial.C r) * 1 := by rw [hst]
          _ = Polynomial.X - Polynomial.C r := mul_one _
      rwa [heq] at hsum
    · exact EuclideanDomain.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hisUnit_of_dvd_lin : ∀ (d : Polynomial ℚ) (r : ℚ),
      d ∣ Polynomial.X - Polynomial.C r → ¬ (Polynomial.X - Polynomial.C r ∣ d) → IsUnit d := by
    intro d r hd hnd
    by_contra hnu
    have hpos : 0 < d.natDegree :=
      Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic (Polynomial.monic_X_sub_C r) hnu hd
    have hle : d.natDegree ≤ 1 := by
      have := Polynomial.natDegree_le_of_dvd hd (Polynomial.X_sub_C_ne_zero r)
      rwa [Polynomial.natDegree_X_sub_C] at this
    have hdeg1 : d.natDegree = 1 := by omega
    rcases hd with ⟨q, hq⟩
    have hqne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact Polynomial.X_sub_C_ne_zero r hq
    have hdne : d ≠ 0 := by intro h0; rw [h0, zero_mul] at hq; exact Polynomial.X_sub_C_ne_zero r hq
    have hqdeg : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_mul hdne hqne, hdeg1] at this; omega
    have hqc := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
    set qc0 : ℚ := q.coeff 0
    have hqc_ne : qc0 ≠ 0 := by intro h0; rw [hqc, h0, map_zero] at hqne; exact hqne rfl
    have hq_eq_c : q = Polynomial.C qc0 := hqc
    apply hnd
    refine ⟨Polynomial.C qc0⁻¹, ?_⟩
    rw [hq, hq_eq_c]
    have hinv : Polynomial.C qc0 * Polynomial.C qc0⁻¹ = (1 : Polynomial ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hqc_ne, map_one]
    calc d = d * (Polynomial.C qc0 * Polynomial.C qc0⁻¹) := by rw [hinv, mul_one]
      _ = d * Polynomial.C qc0 * Polynomial.C qc0⁻¹ := by ring
  have hne1 : (D.1, D.2) ≠ (E.1, E.2) :=
      fun h => hne (Prod.ext (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm)
  have hne2 : (D.1, D.2) ≠ (E.1, -E.2) := fun h =>
    hneneg (Prod.ext (congrArg Prod.fst h).symm (by
      have hs := congrArg Prod.snd h
      change E.2 = -D.2
      rw [hs, neg_neg]))
  have hcls := j45_shared_root_deg2_poly_classify p5cs_irred_polyF45 D.1 D.2 E.1 E.2
    hD hE hdegD hdegE hncop hne1 hne2
  rcases hcls with ⟨ha_eq, r₁, r₂, y₁, y₂, hr_ne, hy₁, hy₂, hF₁, hF₂, ha1_fac, hb1_eq, hb2_eq⟩ |
    ⟨_, swapped, negated, r, u₂, y_r, y₂, hr_ne_u2, hyr, hy₂, hFr, hFu2, hp2_1, hb2'_eq, hsub⟩
  · have hc1 := j45_shared_root_deg2_case1_alg r₁ r₂ y₁ y₂ hr_ne hy₁ hy₂ hF₁ hF₂
    dsimp only at hc1
    rcases hc1 with ⟨hd1_eq, hd2_eq, ⟨hf1_ne, hf2_ne⟩, hbiquad⟩
    set a := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
    set H₁ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₁ / (2 * y₁)) *
        (Polynomial.X - Polynomial.C r₁) + Polynomial.C y₁
    set H₂ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₂ / (2 * y₂)) *
        (Polynomial.X - Polynomial.C r₂) + Polynomial.C y₂
    have hH_spec : ∀ (rv yv : ℚ), yv ≠ 0 → yv ^ 2 = (curvePoly45 ℚ).eval rv →
        let Hv := Polynomial.C ((curvePoly45 ℚ).derivative.eval rv / (2 * yv)) *
          (Polynomial.X - Polynomial.C rv) + Polynomial.C yv
        Hv.degree < ((2 : ℕ) : WithBot ℕ) ∧ Hv.eval rv = yv ∧
        (Polynomial.X - Polynomial.C rv) ^ 2 ∣ curvePoly45 ℚ - Hv ^ 2 := by
      intro rv yv hyv hFv Hv
      refine ⟨?_, ?_, ?_⟩
      · rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
        dsimp only [Hv]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ m by omega,
          show m ≠ 0 by omega, ↓reduceIte, sub_zero, mul_zero, add_zero]
      · simp [Hv]
      · set T := Polynomial.X - Polynomial.C rv
        have hF_exp : curvePoly45 ℚ =
            Polynomial.C 5 * Polynomial.X ^ 5 - Polynomial.C 25 * Polynomial.X ^ 3 +
              Polynomial.C 20 * Polynomial.X + Polynomial.C 25 := by
          simp only [curvePoly45, polyF45, map_ofNat]; ring
        have hFv_val : (curvePoly45 ℚ).eval rv = 5 * (rv ^ 5 - 5 * rv ^ 3 + 4 * rv + 5) := by
          rw [hF_exp]; simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
        have hFpv_val : (curvePoly45 ℚ).derivative.eval rv = 25 * rv ^ 4 - 75 * rv ^ 2 + 20 := by
          rw [hF_exp]
          simp only [Polynomial.derivative_add, Polynomial.derivative_sub,
              Polynomial.derivative_C_mul,
            Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C,
            Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat, mul_one, add_zero]
          ring
        set sv := (curvePoly45 ℚ).derivative.eval rv / (2 * yv)
        have hsv : 2 * yv * sv = (curvePoly45 ℚ).derivative.eval rv := by
          dsimp only [sv]; field_simp [hyv]
        refine ⟨Polynomial.C (50 * rv ^ 3 - 75 * rv - sv ^ 2) +
            Polynomial.C (50 * rv ^ 2 - 25) * T + Polynomial.C (25 * rv) * T ^ 2 + 5 * T ^ 3, ?_⟩
        have hHsq : Hv ^ 2 = Polynomial.C ((curvePoly45 ℚ).eval rv) +
            Polynomial.C ((curvePoly45 ℚ).derivative.eval rv) * T +
              Polynomial.C (sv ^ 2) * T ^ 2 := by
          dsimp only [Hv, T]
          calc (Polynomial.C sv * T + Polynomial.C yv) ^ 2
              = Polynomial.C (yv ^ 2) + Polynomial.C (2 * yv * sv) * T +
                Polynomial.C (sv ^ 2) * T ^ 2 := by
                simp only [Polynomial.C_mul, Polynomial.C_pow, map_ofNat]; ring
            _ = _ := by rw [hFv, hsv]
        rw [hHsq, hFv_val, hFpv_val, hF_exp]
        dsimp only [T]
        simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow,
            map_ofNat]
        ring
    have hH1_s := hH_spec r₁ y₁ hy₁ hF₁
    have hH2_s := hH_spec r₂ y₂ hy₂ hF₂
    have hb1_r1 : D.2.eval r₁ = y₁ := by rw [hb1_eq]; simp
    have hb1_r2 : D.2.eval r₂ = y₂ := by
      rw [hb1_eq]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      field_simp [sub_ne_zero.mpr hr_ne.symm]; ring
    have hb2_r1 : E.2.eval r₁ = y₁ := by rw [hb2_eq]; simp
    have hb2_r2 : E.2.eval r₂ = -y₂ := by
      rw [hb2_eq]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      field_simp [sub_ne_zero.mpr hr_ne.symm]; ring
    have hdp_assoc : Associated (p5cs_d D E) (Polynomial.X - Polynomial.C r₂) := by
      apply associated_of_dvd_dvd
      · have hd_a : p5cs_d D E ∣ (Polynomial.X - Polynomial.C r₁) * (Polynomial.X -
          Polynomial.C r₂) := by
          change p5cs_d D E ∣ a; rw [← ha1_fac]; exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _)
              (EuclideanDomain.gcd_dvd_left _ _)
        have hd_b : p5cs_d D E ∣ D.2 + E.2 := EuclideanDomain.gcd_dvd_right _ _
        have hcop_r1 : IsCoprime (Polynomial.X - Polynomial.C r₁) (p5cs_d D E) := by
          rw [← EuclideanDomain.gcd_isUnit_iff]
          apply hisUnit_of_dvd_lin _ r₁ (EuclideanDomain.gcd_dvd_left _ _)
          intro hxr1
          have hroot : (D.2 + E.2).IsRoot r₁ :=
            Polynomial.dvd_iff_isRoot.mp (dvd_trans hxr1 (dvd_trans (EuclideanDomain.gcd_dvd_right _
              _) hd_b))
          simp only [Polynomial.IsRoot.def, Polynomial.eval_add, hb1_r1, hb2_r1] at hroot
          exact hy₁ (by linarith only [hroot])
        exact hcop_r1.symm.dvd_of_dvd_mul_left hd_a
      · apply EuclideanDomain.dvd_gcd
        · apply EuclideanDomain.dvd_gcd
          · rw [ha1_fac]; exact dvd_mul_left _ _
          · rw [← ha_eq, ha1_fac]; exact dvd_mul_left _ _
        · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_add, hb1_r2,
            hb2_r2]; ring
    have hadd_p : cantorAdd45 D E = ((Polynomial.X - Polynomial.C r₁) ^ 2, H₁) := by
      have h := hcancel_lin D E hD hE r₂ r₁ r₁ H₁ (by
          rw [ha1_fac]; ring) (by rw [← ha_eq, ha1_fac]; ring)
        hdp_assoc hH1_s.1
        (by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, hH1_s.2.1,
                hb1_r1, sub_self])
        (by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, hH1_s.2.1,
                hb2_r1, sub_self])
        (by rw [← sq]; exact hH1_s.2.2)
      rwa [← sq] at h
    have hdm_assoc : Associated (p5cs_d D (cantorNeg45 E)) (Polynomial.X - Polynomial.C r₁) := by
      apply associated_of_dvd_dvd
      · have hd_a : p5cs_d D (cantorNeg45 E) ∣ (Polynomial.X - Polynomial.C r₁) * (Polynomial.X -
          Polynomial.C r₂) := by
          change p5cs_d D (cantorNeg45 E) ∣ a; rw [← ha1_fac]; exact dvd_trans
              (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
        have hd_b : p5cs_d D (cantorNeg45 E) ∣ D.2 + (cantorNeg45 E).2 :=
            EuclideanDomain.gcd_dvd_right _ _
        have hcop_r2 : IsCoprime (Polynomial.X - Polynomial.C r₂) (p5cs_d D (cantorNeg45 E)) := by
          rw [← EuclideanDomain.gcd_isUnit_iff]
          apply hisUnit_of_dvd_lin _ r₂ (EuclideanDomain.gcd_dvd_left _ _)
          intro hxr2
          have hroot : (D.2 + (cantorNeg45 E).2).IsRoot r₂ :=
            Polynomial.dvd_iff_isRoot.mp (dvd_trans hxr2 (dvd_trans (EuclideanDomain.gcd_dvd_right _
              _) hd_b))
          simp only [cantorNeg45, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_neg,
              hb1_r2, hb2_r2] at hroot
          exact hy₂ (by linarith only [hroot])
        exact hcop_r2.symm.dvd_of_dvd_mul_right hd_a
      · apply EuclideanDomain.dvd_gcd
        · apply EuclideanDomain.dvd_gcd
          · rw [ha1_fac]; exact dvd_mul_right _ _
          · change _ ∣ E.1; rw [← ha_eq, ha1_fac]; exact dvd_mul_right _ _
        · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          simp only [cantorNeg45, Polynomial.eval_add, Polynomial.eval_neg, hb1_r1, hb2_r1]; ring
    have hadd_m : cantorAdd45 D (cantorNeg45 E) = ((Polynomial.X - Polynomial.C r₂) ^ 2, H₂) := by
      have h := hcancel_lin D (cantorNeg45 E) hD (p5cs_isMumfordRed45_neg hE) r₁ r₂ r₂ H₂ ha1_fac
        (by change E.1 = _; rw [← ha_eq, ha1_fac]) hdm_assoc hH2_s.1
        (by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, hH2_s.2.1,
                hb1_r2, sub_self])
        (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp only [cantorNeg45, Polynomial.eval_sub, Polynomial.eval_neg,
                hb2_r2]; rw [hH2_s.2.1]; ring)
        (by rw [← sq]; exact hH2_s.2.2)
      rwa [← sq] at h
    have hdeg_r1 : ((Polynomial.X - Polynomial.C r₁) ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    have hdeg_r2 : ((Polynomial.X - Polynomial.C r₂) ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    exact h_transfer D E (rkummerRat45 a D.2) (rkummerRat45 a E.2)
      (rkummerDeltaR45 ![0, 1, r₁, r₁ ^ 2]) (rkummerDeltaR45 ![0, 1, r₂, r₂ ^ 2])
      1 1 (4 * (polyF45 ℚ).eval r₁) (4 * (polyF45 ℚ).eval r₂) ((r₁ - r₂) ^ 4)
      one_ne_zero one_ne_zero hf1_ne hf2_ne (pow_ne_zero 4 (sub_ne_zero.mpr hr_ne))
      (fun i => by rw [one_mul, ← ha1_fac]; exact congrFun (hS_rat D.1 D.2 (Or.inr hdegD)) i)
      (fun i => by rw [one_mul, ← ha1_fac, ha_eq]; exact congrFun (hS_rat E.1 E.2 (Or.inr hdegE)) i)
      (fun i => by
        rw [hadd_p]; dsimp only [S]; rw [hd1_eq i]
        have h2 := congrFun (hS_rat _ H₁ (Or.inr hdeg_r1)) i; dsimp only [S] at h2
        calc wsc i * (4 * (polyF45 ℚ).eval r₁ * rkummerRat45 ((Polynomial.X -
            Polynomial.C r₁) ^ 2) H₁ i)
            = 4 * (polyF45 ℚ).eval r₁ * (wsc i * rkummerRat45 ((Polynomial.X -
              Polynomial.C r₁) ^ 2) H₁ i) := by ring
          _ = _ := by rw [h2])
      (fun i => by
        rw [hadd_m]; dsimp only [S]; rw [hd2_eq i]
        have h2 := congrFun (hS_rat _ H₂ (Or.inr hdeg_r2)) i; dsimp only [S] at h2
        calc wsc i * (4 * (polyF45 ℚ).eval r₂ * rkummerRat45 ((Polynomial.X -
            Polynomial.C r₂) ^ 2) H₂ i)
            = 4 * (polyF45 ℚ).eval r₂ * (wsc i * rkummerRat45 ((Polynomial.X -
              Polynomial.C r₂) ^ 2) H₂ i) := by ring
          _ = _ := by rw [h2])
      (by rw [hb1_eq, hb2_eq]; exact hbiquad)
  · let p₁ : Polynomial ℚ × Polynomial ℚ := if swapped then E else D
    let p₂ : Polynomial ℚ × Polynomial ℚ := if swapped then D else E
    let E' : Polynomial ℚ × Polynomial ℚ := if negated then cantorNeg45 p₂ else p₂
    have hp1_red : IsMumfordRed45 p₁.1 p₁.2 := by dsimp only [p₁]; split_ifs <;> assumption
    have hp2_red : IsMumfordRed45 p₂.1 p₂.2 := by dsimp only [p₂]; split_ifs <;> assumption
    have hp1_deg : p₁.1.natDegree = 2 := by dsimp only [p₁]; split_ifs <;> assumption
    have hp2_deg : p₂.1.natDegree = 2 := by dsimp only [p₂]; split_ifs <;> assumption
    have hE'_red : IsMumfordRed45 E'.1 E'.2 := by
      dsimp only [E']; split_ifs
      · exact p5cs_isMumfordRed45_neg hp2_red
      · exact hp2_red
    have hE'_1 : E'.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂) := by
      have h1 : E'.1 = p₂.1 := by dsimp only [E', cantorNeg45]; split_ifs <;> rfl
      rw [h1]; exact hp2_1
    have hE'_2 : E'.2 = Polynomial.C ((y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
        Polynomial.C y_r := by
      have h2 : E'.2 = if negated then -p₂.2 else p₂.2 := by
        dsimp only [E', cantorNeg45]; split_ifs <;> rfl
      rw [h2]; exact hb2'_eq
    have hE'_deg : E'.1.natDegree = 2 := by
      have h1 : E'.1 = p₂.1 := by dsimp only [E', cantorNeg45]; split_ifs <;> rfl
      rw [h1]; exact hp2_deg
    have hE'_eval_r : E'.2.eval r = y_r := by rw [hE'_2]; simp
    have hE'_eval_u2 : E'.2.eval u₂ = y₂ := by
      rw [hE'_2]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      field_simp [sub_ne_zero.mpr hr_ne_u2.symm]; ring
    have hgoal_norm :
        ∃ lam : ℚ, lam ≠ 0 ∧
          ∀ i j : Fin 4,
            kummerBiquad45 i j (kummerVec45 p₁) (kummerVec45 E') =
              lam * (if i = j then
                  kummerVec45 (cantorAdd45 p₁ E') i *
                    kummerVec45 (cantorAdd45 p₁ (cantorNeg45 E')) i
                else
                  kummerVec45 (cantorAdd45 p₁ E') i *
                    kummerVec45 (cantorAdd45 p₁ (cantorNeg45 E')) j +
                  kummerVec45 (cantorAdd45 p₁ E') j *
                    kummerVec45 (cantorAdd45 p₁ (cantorNeg45 E')) i) := by
      rcases hsub with ⟨hp1_1, hp1_2⟩ | ⟨u₁, y₁, hu1_r, hu1_u2, hy₁, hFu1, hp1_1, hp1_2⟩
      · have hc2a := j45_shared_root_deg2_case2a_alg r u₂ y_r y₂ hr_ne_u2.symm hyr hy₂ hFr hFu2
        rcases hc2a with ⟨hDE2_ne, hAE2, hHE2, hfac, ⟨hd1, hd2⟩, hbiquad⟩
        have hc1_dbl := (j45_shared_root_deg2_case1_alg r u₂ y_r y₂ hr_ne_u2 hyr hy₂ hFr hFu2)
        dsimp only at hc1_dbl
        have hd_2r_eq := hc1_dbl.1
        have h4fr_ne := hc1_dbl.2.2.1.1
        have hp1_eval_r : p₁.2.eval r = y_r := by rw [hp1_2]; simp
        have hgcd_r : Associated (EuclideanDomain.gcd p₁.1 E'.1) (Polynomial.X - Polynomial.C r) :=
            by
          rw [hp1_1, hE'_1, sq]; exact hgcd_lin_assoc r r u₂ hr_ne_u2
        have hd_unit_p : IsUnit (p5cs_d p₁ E') := by
          apply hisUnit_of_dvd_lin _ r (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hgcd_r.dvd)
          intro hxr
          have hroot : (p₁.2 + E'.2).IsRoot r :=
            Polynomial.dvd_iff_isRoot.mp (dvd_trans hxr (EuclideanDomain.gcd_dvd_right _ _))
          simp only [Polynomial.IsRoot.def, Polynomial.eval_add, hp1_eval_r, hE'_eval_r] at hroot
          exact hyr (by linarith only [hroot])
        have hprod_eq : p₁.1 * E'.1 = j45Sr2aAE2 r u₂ := by
          rw [hp1_1, hE'_1]; dsimp only [j45Sr2aAE2]; ring
        obtain ⟨μ, hμ_ne, hzp⟩ := hdeg4_cantor_bridge p₁ E' hp1_red hE'_red
          (3 * r + u₂) (3 * r ^ 2 + 3 * r * u₂) (r ^ 3 + 3 * r ^ 2 * u₂) (r ^ 3 * u₂)
          ((j45Sr2aHE2 r u₂ y_r y₂).coeff 3) ((j45Sr2aHE2 r u₂ y_r y₂).coeff 2)
          ((j45Sr2aHE2 r u₂ y_r y₂).coeff 1) ((j45Sr2aHE2 r u₂ y_r y₂).coeff 0)
          (j45Sr2aDE2 r u₂ y_r) (j45Sr2aHE2 r u₂ y_r y₂)
          hd_unit_p hDE2_ne (hprod_eq.trans hAE2) hHE2
          (by rw [hp1_1, hp1_2]; exact hd1) (by rw [hE'_1, hE'_2]; exact hd2)
          (by rw [hprod_eq]; exact hfac)
        have hdm_assoc : Associated (p5cs_d p₁ (cantorNeg45 E')) (Polynomial.X - Polynomial.C r) :=
            by
          apply associated_of_dvd_dvd
          · exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hgcd_r.dvd
          · apply EuclideanDomain.dvd_gcd
            · exact hgcd_r.symm.dvd
            · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
              simp only [cantorNeg45, Polynomial.eval_add, Polynomial.eval_neg, hp1_eval_r,
                  hE'_eval_r]; ring
        set H_RmU := Polynomial.C ((-y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
            Polynomial.C y_r
        have hRmU_r : H_RmU.eval r = y_r := by simp [H_RmU]
        have hRmU_u2 : H_RmU.eval u₂ = -y₂ := by
          simp only [H_RmU, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_C, Polynomial.eval_X]
          field_simp [sub_ne_zero.mpr hr_ne_u2.symm]; ring
        have hRmU_deg : H_RmU.degree < ((2 : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
          dsimp only [H_RmU]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
            Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ m by omega,
            show m ≠ 0 by omega, ↓reduceIte, sub_zero, mul_zero, add_zero]
        have hRmU_F : (Polynomial.X - Polynomial.C r) * (Polynomial.X -
            Polynomial.C u₂) ∣ curvePoly45 ℚ - H_RmU ^ 2 := by
          apply (hcop_lin r u₂ hr_ne_u2).mul_dvd
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_pow, hRmU_r, hFr, sub_self]
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_pow, hRmU_u2, neg_sq, hFu2, sub_self]
        have hadd_m : cantorAdd45 p₁ (cantorNeg45 E') =
            ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂), H_RmU) :=
          hcancel_lin p₁ (cantorNeg45 E') hp1_red (p5cs_isMumfordRed45_neg hE'_red) r r u₂ H_RmU
            (by rw [hp1_1, sq]) hE'_1 hdm_assoc hRmU_deg
            (by
                rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, hRmU_r,
                    hp1_eval_r, sub_self])
            (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
                simp only [cantorNeg45, Polynomial.eval_sub, Polynomial.eval_neg, hRmU_u2,
                    hE'_eval_u2]; ring)
            hRmU_F
        have h5ur_ne : 5 * (u₂ - r) ^ 2 ≠ 0 := mul_ne_zero (by
            norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hr_ne_u2.symm))
        have hdeg_ru : ((Polynomial.X - Polynomial.C r) * (Polynomial.X -
            Polynomial.C u₂)).natDegree = 2 := by
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (Polynomial.X_sub_C_ne_zero
              u₂),
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
        exact h_transfer p₁ E' (rkummerDeltaR45 ![0, 1, r, r ^ 2]) (j45Sr2aYUs r u₂ y_r y₂)
          (fun i => j45Sr2aZE2 r u₂ y_r y₂ i / 125) (j45Sr2aYUs r u₂ y_r (-y₂))
          (4 * (polyF45 ℚ).eval r) (5 * (u₂ - r) ^ 2) (μ / 125) (5 * (u₂ - r) ^ 2) ((u₂ - r) ^ 2)
          h4fr_ne h5ur_ne (div_ne_zero hμ_ne (by
              norm_num)) h5ur_ne (pow_ne_zero 2 (sub_ne_zero.mpr hr_ne_u2.symm))
          (fun i => by
            dsimp only [S]; rw [hd_2r_eq i]
            have h2 := congrFun (hS_rat p₁.1 p₁.2 (Or.inr hp1_deg)) i
            rw [hp1_1, hp1_2] at h2; dsimp only [S] at h2
            calc wsc i * (4 * (polyF45 ℚ).eval r * rkummerRat45 ((Polynomial.X -
                Polynomial.C r) ^ 2) _ i)
                = 4 * (polyF45 ℚ).eval r * (wsc i * rkummerRat45 ((Polynomial.X -
                  Polynomial.C r) ^ 2) _ i) := by ring
              _ = 4 * (polyF45 ℚ).eval r * kummerVec45 p₁ i := by rw [h2, ← hp1_1, ← hp1_2])
          (fun i => by
            dsimp only [S, j45Sr2aYUs]
            have h2 := congrFun (hS_rat E'.1 E'.2 (Or.inr hE'_deg)) i
            rw [hE'_1, hE'_2] at h2; dsimp only [S] at h2
            calc wsc i * (5 * (u₂ - r) ^ 2 * rkummerRat45 _ _ i)
                = 5 * (u₂ - r) ^ 2 * (wsc i * rkummerRat45 _ _ i) := by ring
              _ = 5 * (u₂ - r) ^ 2 * kummerVec45 E' i := by rw [h2, ← hE'_1, ← hE'_2])
          (fun i => by
            dsimp only [S]
            have h1 : wsc i * j45Sr2aZE2 r u₂ y_r y₂ i = μ * kummerVec45 (cantorAdd45 p₁ E') i :=
                hzp i
            change wsc i * (j45Sr2aZE2 r u₂ y_r y₂ i / 125) = _
            calc wsc i * (j45Sr2aZE2 r u₂ y_r y₂ i / 125)
                = (wsc i * j45Sr2aZE2 r u₂ y_r y₂ i) / 125 := by ring
              _ = (μ * kummerVec45 (cantorAdd45 p₁ E') i) / 125 := by rw [h1]
              _ = μ / 125 * kummerVec45 (cantorAdd45 p₁ E') i := by ring)
          (fun i => by
            rw [hadd_m]; dsimp only [S, j45Sr2aYUs]
            have h2 := congrFun (hS_rat _ H_RmU (Or.inr hdeg_ru)) i; dsimp only [S] at h2
            calc wsc i * (5 * (u₂ - r) ^ 2 * rkummerRat45 _ _ i)
                = 5 * (u₂ - r) ^ 2 * (wsc i * rkummerRat45 _ _ i) := by ring
              _ = _ := by rw [h2])
          hbiquad
      · set h₁ : ℚ := u₁ - r
        set h₂ : ℚ := u₂ - r
        have hh1 : h₁ ≠ 0 := sub_ne_zero.mpr hu1_r
        have hh2 : h₂ ≠ 0 := sub_ne_zero.mpr hr_ne_u2.symm
        have hdiff : h₁ ≠ h₂ := fun h => hu1_u2 (by dsimp only [h₁, h₂] at h; linarith)
        have hrh1 : r + h₁ = u₁ := by dsimp only [h₁]; ring
        have hrh2 : r + h₂ = u₂ := by dsimp only [h₂]; ring
        have hsetup := j45_shared_root_deg2_case2b_setup_top3 r h₁ h₂ y_r y₁ y₂
          hh1 hh2 hdiff hyr hFr (hrh1.symm ▸ hFu1) (hrh2.symm ▸ hFu2)
        rcases hsetup with ⟨hDcl_ne, hFr_eq, hX_eq, hY_eq, hAcl, hHcl,
          ⟨_, _, _, hz0, hz1, hz2, hz3⟩, hfac, ⟨hd1, hd2⟩, hW_eq, htop3⟩
        set x₄ := j45Sr2X4 r h₁ y_r y₁
        set y₄ := j45Sr2X4 r h₂ y_r y₂
        set X := j45Sr2X r h₁ x₄
        set Y := j45Sr2X r h₂ y₄
        have hSX : S X = kummerVec45 p₁ := by
          rw [hX_eq, hrh1, ← hp1_1, show (y₁ - y_r) / h₁ = (y₁ - y_r) / (u₁ - r) from rfl, ← hp1_2]
          exact hS_rat p₁.1 p₁.2 (Or.inr hp1_deg)
        have hSY : S Y = kummerVec45 E' := by
          rw [hY_eq, hrh2, ← hE'_1, show (y₂ - y_r) / h₂ = (y₂ - y_r) / (u₂ - r) from rfl, ← hE'_2]
          exact hS_rat E'.1 E'.2 (Or.inr hE'_deg)
        have hKx : rkummerQuarticR45 X = 0 := by
          have hq : kummerQuartic45 (kummerVec45 p₁) = 0 :=
            (kummer45_cantor_sym_and_diag_zero p₁ E' hp1_red hE'_red).2.2.2.1
          rw [← hSX, hS_quartic] at hq
          linarith only [hq]
        have hKy : rkummerQuarticR45 Y = 0 := by
          have hq : kummerQuartic45 (kummerVec45 E') = 0 :=
            (kummer45_cantor_sym_and_diag_zero E' p₁ hE'_red hp1_red).2.2.2.1
          rw [← hSY, hS_quartic] at hq
          linarith only [hq]
        have hrow4 := j45_shared_root_deg2_case2b_row4_poly r h₁ h₂ x₄ y₄ hKx hKy
        rcases hrow4 with ⟨hr03, hr13, hr23, hr33⟩
        have hFr_ne : j45Sr2Fr r ≠ 0 := by
          rw [← hFr_eq, ← hFr]; exact pow_ne_zero 2 hyr
        have h20Fr_ne : 20 * j45Sr2Fr r ≠ 0 := mul_ne_zero (by norm_num) hFr_ne
        have h40Fr_ne : 40 * j45Sr2Fr r ≠ 0 := mul_ne_zero (by norm_num) hFr_ne
        have hbiquad_all : ∀ i j : Fin 4,
            j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ i * j45Sr2WPoly r h₁ h₂ x₄ y₄ j +
            j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ j * j45Sr2WPoly r h₁ h₂ x₄ y₄ i =
              2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) * rkummerBiquad45 i j X Y := by
          have h_symm_B : ∀ a b : Fin 4, rkummerBiquad45 a b X Y = rkummerBiquad45 b a X Y := by
            intro a b; fin_cases a <;> fin_cases b <;> rfl
          have h03' : j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ 0 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 +
              j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ 3 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 0 =
              2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) * rkummerBiquad45 0 3 X Y := by
            rw [← hz0, ← hz3] at hr03
            apply mul_left_cancel₀ h20Fr_ne; linear_combination hr03
          have h13' : j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ 1 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 +
              j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ 3 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 1 =
              2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) * rkummerBiquad45 1 3 X Y := by
            rw [← hz1, ← hz3] at hr13
            apply mul_left_cancel₀ h20Fr_ne; linear_combination hr13
          have h23' : j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ 2 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 +
              j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ 3 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 2 =
              2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) * rkummerBiquad45 2 3 X Y := by
            rw [← hz2, ← hz3] at hr23
            apply mul_left_cancel₀ h20Fr_ne; linear_combination hr23
          have h33' : j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ 3 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 +
              j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂ 3 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 3 =
              2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) * rkummerBiquad45 3 3 X Y := by
            rw [← hz3] at hr33
            apply mul_left_cancel₀ h20Fr_ne; linear_combination hr33
          intro i j
          fin_cases i <;> fin_cases j
          · exact htop3 hKx hKy 0 0 (by decide) (by decide)
          · exact htop3 hKx hKy 0 1 (by decide) (by decide)
          · exact htop3 hKx hKy 0 2 (by decide) (by decide)
          · exact h03'
          · exact htop3 hKx hKy 1 0 (by decide) (by decide)
          · exact htop3 hKx hKy 1 1 (by decide) (by decide)
          · exact htop3 hKx hKy 1 2 (by decide) (by decide)
          · exact h13'
          · exact htop3 hKx hKy 2 0 (by decide) (by decide)
          · exact htop3 hKx hKy 2 1 (by decide) (by decide)
          · exact htop3 hKx hKy 2 2 (by decide) (by decide)
          · exact h23'
          · exact (add_comm _ _).trans (h03'.trans (congrArg _ (h_symm_B 0 3)))
          · exact (add_comm _ _).trans (h13'.trans (congrArg _ (h_symm_B 1 3)))
          · exact (add_comm _ _).trans (h23'.trans (congrArg _ (h_symm_B 2 3)))
          · exact h33'
        have hp1_eval_r : p₁.2.eval r = y_r := by rw [hp1_2]; simp
        have hp1_eval_u1 : p₁.2.eval u₁ = y₁ := by
          rw [hp1_2]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_C, Polynomial.eval_X]
          field_simp [sub_ne_zero.mpr hu1_r]; ring
        have hgcd_r : Associated (EuclideanDomain.gcd p₁.1 E'.1) (Polynomial.X - Polynomial.C r) :=
            by
          rw [hp1_1, hE'_1]; exact hgcd_lin_assoc r u₁ u₂ hu1_u2
        have hd_unit_p : IsUnit (p5cs_d p₁ E') := by
          apply hisUnit_of_dvd_lin _ r (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hgcd_r.dvd)
          intro hxr
          have hroot : (p₁.2 + E'.2).IsRoot r :=
            Polynomial.dvd_iff_isRoot.mp (dvd_trans hxr (EuclideanDomain.gcd_dvd_right _ _))
          simp only [Polynomial.IsRoot.def, Polynomial.eval_add, hp1_eval_r, hE'_eval_r] at hroot
          exact hyr (by linarith only [hroot])
        have hprod_eq : p₁.1 * E'.1 = j45Sr2Acl r h₁ h₂ := by
          rw [hp1_1, hE'_1]; dsimp only [j45Sr2Acl]; rw [hrh1, hrh2]; ring
        obtain ⟨μ, hμ_ne, hzp⟩ := hdeg4_cantor_bridge p₁ E' hp1_red hE'_red
          (2 * r + (r + h₁) + (r + h₂))
          (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r + h₂))
          (r ^ 2 * ((r + h₁) + (r + h₂)) + 2 * r * (r + h₁) * (r + h₂))
          (r ^ 2 * (r + h₁) * (r + h₂))
          ((j45Sr2Hcl r h₁ h₂ y_r y₁ y₂).coeff 3) ((j45Sr2Hcl r h₁ h₂ y_r y₁ y₂).coeff 2)
          ((j45Sr2Hcl r h₁ h₂ y_r y₁ y₂).coeff 1) ((j45Sr2Hcl r h₁ h₂ y_r y₁ y₂).coeff 0)
          (2 * y_r * (h₁ - h₂)) (j45Sr2Hcl r h₁ h₂ y_r y₁ y₂)
          hd_unit_p hDcl_ne (hprod_eq.trans hAcl) hHcl
          (by rw [hp1_1, hp1_2, ← hrh1]; exact hd1)
          (by rw [hE'_1, hE'_2, ← hrh2]; exact hd2)
          (by rw [hprod_eq]; exact hfac)
        have hdm_assoc : Associated (p5cs_d p₁ (cantorNeg45 E')) (Polynomial.X - Polynomial.C r) :=
            by
          apply associated_of_dvd_dvd
          · exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _) hgcd_r.dvd
          · apply EuclideanDomain.dvd_gcd
            · exact hgcd_r.symm.dvd
            · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
              simp only [cantorNeg45, Polynomial.eval_add, Polynomial.eval_neg, hp1_eval_r,
                  hE'_eval_r]; ring
        set H_diff := Polynomial.C ((-y₂ - y₁) / (u₂ - u₁)) * (Polynomial.X - Polynomial.C u₁) +
            Polynomial.C y₁
        have hdiff_u1 : H_diff.eval u₁ = y₁ := by simp [H_diff]
        have hdiff_u2 : H_diff.eval u₂ = -y₂ := by
          simp only [H_diff, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_C, Polynomial.eval_X]
          field_simp [sub_ne_zero.mpr hu1_u2.symm]; ring
        have hdiff_deg : H_diff.degree < ((2 : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
          dsimp only [H_diff]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
            Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ m by omega,
            show m ≠ 0 by omega, ↓reduceIte, sub_zero, mul_zero, add_zero]
        have hdiff_F : (Polynomial.X - Polynomial.C u₁) * (Polynomial.X -
            Polynomial.C u₂) ∣ curvePoly45 ℚ - H_diff ^ 2 := by
          apply (hcop_lin u₁ u₂ hu1_u2).mul_dvd
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_pow, hdiff_u1, hFu1, sub_self]
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_pow, hdiff_u2, neg_sq, hFu2, sub_self]
        have hadd_m : cantorAdd45 p₁ (cantorNeg45 E') =
            ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂), H_diff) :=
          hcancel_lin p₁ (cantorNeg45 E') hp1_red (p5cs_isMumfordRed45_neg hE'_red) r u₁ u₂ H_diff
            hp1_1 hE'_1 hdm_assoc hdiff_deg
            (by
                rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
                    hdiff_u1, hp1_eval_u1, sub_self])
            (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
                simp only [cantorNeg45, Polynomial.eval_sub, Polynomial.eval_neg, hdiff_u2,
                    hE'_eval_u2]; ring)
            hdiff_F
        have h4Frh_ne : 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hFr_ne) (pow_ne_zero 2 (sub_ne_zero.mpr hdiff))
        have h100Frh_ne : 100 * j45Sr2Fr r * (h₁ - h₂) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hFr_ne) (pow_ne_zero 2 (sub_ne_zero.mpr hdiff))
        have hdeg_u12 : ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X -
            Polynomial.C u₂)).natDegree = 2 := by
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u₁) (Polynomial.X_sub_C_ne_zero
              u₂),
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
        exact h_transfer p₁ E' X Y (j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂) (j45Sr2WPoly r h₁ h₂ x₄ y₄)
          1 1 μ (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2)
          one_ne_zero one_ne_zero hμ_ne h4Frh_ne h100Frh_ne
          (fun i => by rw [one_mul, hSX])
          (fun i => by rw [one_mul, hSY])
          hzp
          (fun i => by
            rw [← hW_eq, hadd_m]; dsimp only [S, j45Sr2WVec]; rw [hrh1, hrh2]
            have h2 := congrFun (hS_rat _ H_diff (Or.inr hdeg_u12)) i; dsimp only [S] at h2
            calc wsc i * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 * rkummerRat45 _ _ i)
                = 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 * (wsc i * rkummerRat45 _ _ i) := by ring
              _ = _ := by rw [h2])
          hbiquad_all
    have hgoal_p :
        ∃ lam : ℚ, lam ≠ 0 ∧
          ∀ i j : Fin 4,
            kummerBiquad45 i j (kummerVec45 p₁) (kummerVec45 p₂) =
              lam * (if i = j then
                  kummerVec45 (cantorAdd45 p₁ p₂) i *
                    kummerVec45 (cantorAdd45 p₁ (cantorNeg45 p₂)) i
                else
                  kummerVec45 (cantorAdd45 p₁ p₂) i *
                    kummerVec45 (cantorAdd45 p₁ (cantorNeg45 p₂)) j +
                  kummerVec45 (cantorAdd45 p₁ p₂) j *
                    kummerVec45 (cantorAdd45 p₁ (cantorNeg45 p₂)) i) := by
      dsimp only [E'] at hgoal_norm
      split_ifs at hgoal_norm
      · exact hneg_E p₁ p₂ hgoal_norm
      · exact hgoal_norm
    dsimp only [p₁, p₂] at hgoal_p
    split_ifs at hgoal_p
    · exact hswap_DE D E hD hE hgoal_p
    · exact hgoal_p

end SingmastersConjecture
