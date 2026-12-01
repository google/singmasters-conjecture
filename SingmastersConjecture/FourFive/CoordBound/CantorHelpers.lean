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

/-!
# Shared Cantor / Mumford / Kummer Helpers for CoordBound

Deduplicates `Irreducible (polyF45 ℚ)`, `polyMonic45` lemmas, Cantor addition specification and
uniqueness, Kummer symmetry/quartic identities, and Mumford degree-1/degree-2 decompositions across
`Mod2Parity`, `CantorEmbedding`, `CantorSymDiagZero`, `BiquadDeg2Deg1`, `DuplicationDeg2`,
and `SharedRoot`.
-/

@[expose] public section

namespace SingmastersConjecture

open Polynomial

private lemma fZ_irred_45 : Irreducible (X ^ 5 - C 5 * X ^ 3 + C 4 * X + C 5 : ℤ[X]) := by
  set fZ : ℤ[X] := X ^ 5 - C 5 * X ^ 3 + C 4 * X + C 5
  have hfZ_deg : fZ.natDegree = 5 := by dsimp [fZ]; compute_degree!
  have hfZ_monic : fZ.Monic := by
    rw [Monic, leadingCoeff, hfZ_deg]; dsimp [fZ]; simp [coeff_X_pow, coeff_X]
  let φ := Int.castRingHom (ZMod 2)
  set f2 : (ZMod 2)[X] := X ^ 5 + X ^ 3 + 1
  have hf2_deg : f2.natDegree = 5 := by dsimp [f2]; compute_degree!
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hf2_map : fZ.map φ = f2 := by
    dsimp [fZ, f2]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rw [show φ 5 = 1 from rfl, show φ 4 = 0 from rfl, map_one, map_zero, zero_mul, add_zero,
      one_mul, sub_eq_add_neg, CharTwo.neg_eq]
  have hf2_eval : ∀ r : ZMod 2, f2.eval r ≠ 0 := fun r => by
    rcases hz2 r with rfl | rfl
    · dsimp [f2]; simp
    · dsimp [f2]; simp only [eval_add, eval_pow, eval_X, one_pow, eval_one]; decide
  have hf2_irr : Irreducible f2 := by
    refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun {a b} hab => ?_⟩
    by_contra hnu; push Not at hnu
    have hpos : ∀ {p q : (ZMod 2)[X]}, p * q = f2 → ¬IsUnit p → p ≠ 0 ∧ 0 < p.natDegree := by
      intro p q hpq hpu
      have hp0 : p ≠ 0 := fun h => by
        rw [h, zero_mul] at hpq; exact absurd (congrArg natDegree hpq) (by simp [hf2_deg])
      refine ⟨hp0, Nat.pos_of_ne_zero fun h0 => ?_⟩
      have hpC := eq_C_of_natDegree_eq_zero h0
      exact hpu (hpC ▸ isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr fun hc => hp0 (by rw [hpC, hc, map_zero])))
    obtain ⟨ha0, hda⟩ := hpos hab.symm hnu.1
    obtain ⟨hb0, hdb⟩ := hpos (mul_comm b a ▸ hab.symm) hnu.2
    have hsum : a.natDegree + b.natDegree = 5 := by rw [← natDegree_mul ha0 hb0, ← hab, hf2_deg]
    set g := if a.natDegree ≤ 2 then a else b
    have hg_dvd : g ∣ f2 := by
      dsimp [g]; split_ifs
      · exact ⟨b, hab⟩
      · exact ⟨a, hab.trans (mul_comm _ _)⟩
    have hdg : 1 ≤ g.natDegree ∧ g.natDegree ≤ 2 := by dsimp [g]; split_ifs <;> omega
    have hg0 : g ≠ 0 := by dsimp [g]; split_ifs <;> assumption
    by_cases hg1 : g.natDegree = 1
    · have hlc1 : g.coeff 1 = 1 :=
        (hz2 _).resolve_left (by simpa [leadingCoeff, hg1] using leadingCoeff_ne_zero.mpr hg0)
      have hgm := eq_X_add_C_of_natDegree_le_one (by omega : g.natDegree ≤ 1)
      rw [hgm, hlc1, map_one, one_mul, show X + C (g.coeff 0) = X - C (g.coeff 0) from
        by rw [sub_eq_add_neg, CharTwo.neg_eq]] at hg_dvd
      exact hf2_eval (g.coeff 0) (dvd_iff_isRoot.mp hg_dvd)
    · have hg2 : g.natDegree = 2 := by omega
      have hlc2 : g.coeff 2 = 1 :=
        (hz2 _).resolve_left (by simpa [leadingCoeff, hg2] using leadingCoeff_ne_zero.mpr hg0)
      have hg_form : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
        ext n; rcases lt_or_ge n 3 with hn | hn
        · interval_cases n <;> simp [hlc2]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [coeff_X_pow, coeff_X, coeff_C, show n ≠ 2 by omega,
            show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      rcases hz2 (g.coeff 1) with hc1 | hc1 <;> rcases hz2 (g.coeff 0) with hc0 | hc0 <;>
          rw [hc1, hc0] at hg_form
      · exact hf2_eval 0 <| dvd_iff_isRoot.mp <| dvd_trans ⟨X, by rw [hg_form]; simp; ring⟩ hg_dvd
      · have hX1 : X - C (1 : ZMod 2) ∣ X ^ 2 + 1 := dvd_iff_isRoot.mpr (by
          simp only [IsRoot.def, eval_add, eval_pow, eval_X, one_pow, eval_one]; decide)
        exact hf2_eval 1 <| dvd_iff_isRoot.mp
          (((by rw [hg_form]; simp : g = X ^ 2 + 1) ▸ hX1).trans hg_dvd)
      · exact hf2_eval 0 <| dvd_iff_isRoot.mp <|
          dvd_trans ⟨X + 1, by rw [hg_form]; simp; ring⟩ hg_dvd
      · have hm := congrArg (Polynomial.map φ)
          (by ring : (X ^ 5 + X ^ 3 + 1 - (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + X) : ℤ[X]) =
            -2 * (X ^ 4 + X ^ 3 + X ^ 2) + (-X + 1))
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one, Polynomial.map_neg, Polynomial.map_ofNat,
          CharTwo.two_eq_zero, zero_mul, neg_zero, zero_add] at hm
        have hdvd_rem : g ∣ -X + 1 := by
          rcases hg_dvd with ⟨q, hq⟩
          exact ⟨q - (X ^ 3 + X ^ 2 + X), by
            rw [← hm, ← (by rw [hg_form]; simp : g = X ^ 2 + X + 1)]; linear_combination hq⟩
        have hrem0 : (-X + 1 : (ZMod 2)[X]) ≠ 0 := fun h0 => by
          have := congrArg (eval 0) h0; simp at this
        have := natDegree_le_of_dvd hdvd_rem hrem0
        have : (-X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by compute_degree!
        omega
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun {a b} hab => ?_⟩
  have hlc_mul : a.leadingCoeff * b.leadingCoeff = 1 := by rw [← leadingCoeff_mul, ← hab, hfZ_monic]
  have hua : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one _ hlc_mul
  have hub : IsUnit b.leadingCoeff := IsUnit.of_mul_eq_one _ (by rw [mul_comm, hlc_mul])
  have hdeg_map : ∀ p : ℤ[X], IsUnit p.leadingCoeff → (p.map φ).natDegree = 0 →
      p.natDegree = 0 := fun p hp hm => by
    have hle : p.natDegree ≤ (p.map φ).natDegree := le_natDegree_of_ne_zero <| by
      rw [coeff_map]; change φ p.leadingCoeff ≠ 0
      rcases Int.isUnit_iff.mp hp with h | h <;> rw [h] <;> decide
    omega
  rcases hf2_irr.isUnit_or_isUnit (by rw [← hf2_map, hab, Polynomial.map_mul] :
      f2 = a.map φ * b.map φ) with hua2 | hub2
  · have hd0 := hdeg_map a hua (natDegree_eq_zero_of_isUnit hua2)
    rw [leadingCoeff, hd0] at hua; exact Or.inl (eq_C_of_natDegree_eq_zero hd0 ▸ isUnit_C.mpr hua)
  · have hd0 := hdeg_map b hub (natDegree_eq_zero_of_isUnit hub2)
    rw [leadingCoeff, hd0] at hub; exact Or.inr (eq_C_of_natDegree_eq_zero hd0 ▸ isUnit_C.mpr hub)

theorem irred_polyF45_45 : Irreducible (polyF45 ℚ) := by
  let fZ : ℤ[X] := X ^ 5 - C 5 * X ^ 3 + C 4 * X + C 5
  have hfZ_deg : fZ.natDegree = 5 := by dsimp [fZ]; compute_degree!
  have hfZ_monic : fZ.Monic := by
    rw [Monic, leadingCoeff, hfZ_deg]; dsimp [fZ]; simp [coeff_X_pow, coeff_X]
  have hcast : fZ.map (algebraMap ℤ ℚ) = polyF45 ℚ := by dsimp [fZ, polyF45]; simp [map_ofNat]
  exact hcast ▸ (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive).mp
    fZ_irred_45

theorem polyF45_natDegree_45 : (polyF45 ℚ).natDegree = 5 := by rw [polyF45]; compute_degree!
theorem polyF45_ne_zero_45 : polyF45 ℚ ≠ 0 := irred_polyF45_45.ne_zero

theorem no_dvd_polyF45_deg_le_four_45 {g : (ℚ)[X]} (hg_irr : Irreducible g)
    (hg_dvd : g ∣ polyF45 ℚ) (hdeg : g.natDegree ≤ 4) : False := by
  rcases hg_dvd with ⟨r, hr⟩
  rcases irred_polyF45_45.isUnit_or_isUnit hr with hgu | hru
  · exact hg_irr.1 hgu
  · have hr0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr; exact polyF45_ne_zero_45 hr
    have hd := congrArg natDegree hr
    rw [polyF45_natDegree_45, natDegree_mul hg_irr.ne_zero hr0,
      natDegree_eq_zero_of_isUnit hru] at hd
    omega

theorem polyF45_dvd_of_curvePoly_dvd_45 {g : (ℚ)[X]} (hg : g ∣ curvePoly45 ℚ) : g ∣ polyF45 ℚ := by
  rcases hg with ⟨q, hq⟩
  refine ⟨C (1 / 5 : ℚ) * q, ?_⟩
  have hm := congrArg (C (1 / 5 : ℚ) * ·) hq
  rw [show curvePoly45 ℚ = C 5 * polyF45 ℚ from rfl] at hm
  calc polyF45 ℚ = C (1 / 5 : ℚ) * (C 5 * polyF45 ℚ) := by rw [← mul_assoc, ← map_mul]; norm_num
    _ = g * (C (1 / 5 : ℚ) * q) := by rw [hm]; ring

theorem mumford_no_common_factor_45 {A B g : (ℚ)[X]} (hA0 : A ≠ 0) (hAdeg : A.natDegree ≤ 2)
    (hAF : A ∣ curvePoly45 ℚ - B ^ 2) (hg_irr : Irreducible g) (hgA : g ∣ A) (hgB : g ∣ B) :
    False := by
  have hgF : g ∣ curvePoly45 ℚ := by
    have := dvd_add (dvd_trans hgA hAF) (sq B ▸ dvd_mul_of_dvd_left hgB B)
    convert this using 1; ring
  have := natDegree_le_of_dvd hgA hA0
  exact no_dvd_polyF45_deg_le_four_45 hg_irr (polyF45_dvd_of_curvePoly_dvd_45 hgF) (by omega)

theorem polyF45_eval_ne_zero_45 (x : ℚ) : (polyF45 ℚ).eval x ≠ 0 := fun hx =>
  no_dvd_polyF45_deg_le_four_45 (irreducible_X_sub_C x) (dvd_iff_isRoot.mpr hx) (by simp)

theorem curvePoly45_eval_ne_zero_45 (x : ℚ) : (curvePoly45 ℚ).eval x ≠ 0 := fun hx =>
  polyF45_eval_ne_zero_45 x <| by
    have : 5 * (polyF45 ℚ).eval x = 0 := by simpa [curvePoly45] using hx
    linarith

theorem polyMonic45_monic {p : (ℚ)[X]} (hp : p ≠ 0) : (polyMonic45 p).Monic := by
  dsimp [polyMonic45]; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hp

theorem polyMonic45_assoc {p : (ℚ)[X]} (hp : p ≠ 0) : Associated (polyMonic45 p) p := by
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, mul_comm, polyMonic45, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hp), map_one, one_mul]

theorem polyMonic45_eq_of_assoc {p q : (ℚ)[X]} (_hp : p ≠ 0) (h : Associated p q) :
    polyMonic45 p = polyMonic45 q := by
  rcases h with ⟨u, rfl⟩
  rcases isUnit_iff.mp u.isUnit with ⟨c, hcu, hu_eq⟩
  have hc0 : c ≠ 0 := isUnit_iff_ne_zero.mp hcu
  have hlc : (p * (u : (ℚ)[X])).leadingCoeff = p.leadingCoeff * c := by
    rw [← hu_eq, leadingCoeff_mul, leadingCoeff_C]
  dsimp [polyMonic45]; rw [hlc, ← hu_eq, mul_inv, map_mul]
  calc C p.leadingCoeff⁻¹ * p = (C p.leadingCoeff⁻¹ * p) * (C c⁻¹ * C c) := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one, mul_one]
    _ = C p.leadingCoeff⁻¹ * C c⁻¹ * (p * C c) := by ring

theorem polyMonic45_of_monic {p : (ℚ)[X]} (hp : p.Monic) : polyMonic45 p = p := by
  dsimp [polyMonic45]; rw [hp.leadingCoeff, inv_one, map_one, one_mul]

theorem polyMonic45_C_mul {c : ℚ} {p : (ℚ)[X]} (hc : c ≠ 0) (hp : p.Monic) :
    polyMonic45 (C c * p) = p := by
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hass : Associated (C c * p) p := ⟨hu.unit⁻¹, by
    rw [show C c * p * ↑hu.unit⁻¹ = ((hu.unit : (ℚ)[X]) * ↑hu.unit⁻¹) * p by
        rw [hu.unit_spec]; ring,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
  rw [polyMonic45_eq_of_assoc (mul_ne_zero (C_ne_zero.mpr hc) hp.ne_zero) hass,
    polyMonic45_of_monic hp]

theorem polyMonic45_natDegree {p : (ℚ)[X]} (hp : p ≠ 0) :
    (polyMonic45 p).natDegree = p.natDegree :=
  natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp))

theorem modByMonic_eq_self_45 {h a : (ℚ)[X]} (ha : a.Monic) (hdeg : h.degree < a.degree) :
    h %ₘ a = h := by
  rw [← sub_eq_zero]
  refine eq_zero_of_dvd_of_degree_lt (p := a)
    ⟨-(h /ₘ a), by linear_combination modByMonic_add_div h a⟩ ?_
  exact (degree_sub_le _ _).trans_lt (max_lt (degree_modByMonic_lt h ha) hdeg)

theorem dvd_sub_modByMonic_45 (h a : (ℚ)[X]) : a ∣ h - h %ₘ a :=
  ⟨h /ₘ a, by linear_combination -modByMonic_add_div h a⟩

theorem isMumfordRed45_zero : IsMumfordRed45 cantorZero45.1 cantorZero45.2 := by
  refine ⟨monic_one, ?_, ?_, ?_⟩ <;> simp [cantorZero45]

theorem isMumfordRed45_neg {a b : (ℚ)[X]} (h : IsMumfordRed45 a b) : IsMumfordRed45 a (-b) :=
  ⟨h.1, h.2.1, by simpa [degree_neg] using h.2.2.1, by simpa [neg_sq] using h.2.2.2⟩

theorem isMumfordRed45_neg_pair {D : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2) :
    IsMumfordRed45 (cantorNeg45 D).1 (cantorNeg45 D).2 := isMumfordRed45_neg hD

theorem eq_zero_of_deg0_45 {D : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2)
    (hd0 : D.1.natDegree = 0) : D = cantorZero45 := by
  have ha1 : D.1 = 1 := eq_one_of_monic_natDegree_zero hD.1 hd0
  refine Prod.ext ha1 ?_
  have hlt := hD.2.2.1; rw [ha1, degree_one] at hlt
  by_contra hbne; rw [degree_eq_natDegree hbne] at hlt; simp at hlt

theorem deg1_poly_form_45 {D : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2)
    (hd1 : D.1.natDegree = 1) : D.1 = X - C (-D.1.coeff 0) ∧ D.2 = C (D.2.coeff 0) := by
  refine ⟨by rw [hD.1.eq_X_add_C hd1]; simp, ?_⟩
  have hlt : D.2.degree < (1 : ℕ) :=
    (by rw [degree_eq_natDegree hD.1.ne_zero, hd1] : D.1.degree = (1 : ℕ)) ▸ hD.2.2.1
  by_cases hb0 : D.2 = 0
  · simp [hb0]
  · rw [degree_eq_natDegree hb0, Nat.cast_lt] at hlt; exact eq_C_of_natDegree_le_zero (by omega)

theorem deg2_poly_form_45 {D : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2)
    (hd2 : D.1.natDegree = 2) :
    D.1 = X ^ 2 - C (-D.1.coeff 1) * X + C (D.1.coeff 0) ∧
    D.2 = C (D.2.coeff 1) * X + C (D.2.coeff 0) := by
  constructor
  · have ha2 : D.1.coeff 2 = 1 := hd2 ▸ hD.1.coeff_natDegree
    ext n; rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [ha2]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X_pow, coeff_C, coeff_X, show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega,
        show n ≠ 0 by omega]
  · have hb_cz := (degree_lt_iff_coeff_zero D.2 2).mp <|
      (by rw [degree_eq_natDegree hD.1.ne_zero, hd2] : D.1.degree = (2 : ℕ)) ▸ hD.2.2.1
    ext n; rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · rw [hb_cz n hn]; simp [coeff_X, coeff_C, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]

theorem kummerVec45_neg (D : (ℚ)[X] × (ℚ)[X]) : kummerVec45 (cantorNeg45 D) = kummerVec45 D := by
  dsimp [kummerVec45, cantorNeg45]; split_ifs <;> simp

theorem kummerBiquad45_symm (i j : Fin 4) (k l : Fin 4 → ℚ) :
    kummerBiquad45 i j l k = kummerBiquad45 i j k l := by
  fin_cases i <;> fin_cases j <;>
    dsimp [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM13_45, kummerM14_45, kummerM22_45,
      kummerM23_45, kummerM24_45, kummerM33_45, kummerM34_45, kummerM44_45] <;> ring

theorem kummerBiquad45_swap_idx (i j : Fin 4) (k l : Fin 4 → ℚ) :
    kummerBiquad45 j i k l = kummerBiquad45 i j k l := by
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def cantor_d45 (D₁ D₂ : (ℚ)[X] × (ℚ)[X]) : (ℚ)[X] :=
  EuclideanDomain.gcd (EuclideanDomain.gcd D₁.1 D₂.1) (D₁.2 + D₂.2)

noncomputable def cantor_a3_45 (D₁ D₂ : (ℚ)[X] × (ℚ)[X]) : (ℚ)[X] :=
  polyMonic45 ((D₁.1 * D₂.1) / (cantor_d45 D₁ D₂ * cantor_d45 D₁ D₂))

noncomputable def cantor_b3_45 (D₁ D₂ : (ℚ)[X] × (ℚ)[X]) : (ℚ)[X] :=
  let a₁ := D₁.1; let b₁ := D₁.2; let a₂ := D₂.1; let b₂ := D₂.2
  let d₁ := EuclideanDomain.gcd a₁ a₂
  let d := EuclideanDomain.gcd d₁ (b₁ + b₂)
  let c₁ := EuclideanDomain.gcdA d₁ (b₁ + b₂)
  let s₁ := c₁ * EuclideanDomain.gcdA a₁ a₂
  let s₂ := c₁ * EuclideanDomain.gcdB a₁ a₂
  let s₃ := EuclideanDomain.gcdB d₁ (b₁ + b₂)
  ((s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)) / d) %ₘ cantor_a3_45 D₁ D₂

theorem cantorAdd45_eq (D₁ D₂ : (ℚ)[X] × (ℚ)[X]) :
    cantorAdd45 D₁ D₂ =
    if (cantor_a3_45 D₁ D₂).natDegree ≤ 2 then (cantor_a3_45 D₁ D₂, cantor_b3_45 D₁ D₂)
    else
      let a' := polyMonic45 ((curvePoly45 ℚ - (cantor_b3_45 D₁ D₂) ^ 2) / cantor_a3_45 D₁ D₂)
      (a', (-(cantor_b3_45 D₁ D₂)) %ₘ a') := rfl

theorem cantor_spec45 {D₁ D₂ : (ℚ)[X] × (ℚ)[X]}
    (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2) :
    cantor_d45 D₁ D₂ ≠ 0 ∧ cantor_d45 D₁ D₂ ∣ D₁.1 ∧ cantor_d45 D₁ D₂ ∣ D₂.1 ∧
    (cantor_a3_45 D₁ D₂).Monic ∧
    Associated (cantor_a3_45 D₁ D₂) ((D₁.1 / cantor_d45 D₁ D₂) * (D₂.1 / cantor_d45 D₁ D₂)) ∧
    (D₁.1 / cantor_d45 D₁ D₂) ∣ (cantor_b3_45 D₁ D₂ - D₁.2) ∧
    (D₂.1 / cantor_d45 D₁ D₂) ∣ (cantor_b3_45 D₁ D₂ - D₂.2) ∧
    cantor_a3_45 D₁ D₂ ∣ (curvePoly45 ℚ - (cantor_b3_45 D₁ D₂) ^ 2) ∧
    (cantor_b3_45 D₁ D₂) %ₘ cantor_a3_45 D₁ D₂ = cantor_b3_45 D₁ D₂ := by
  set a₁ := D₁.1; set b₁ := D₁.2; set a₂ := D₂.1; set b₂ := D₂.2
  set d₁ := EuclideanDomain.gcd a₁ a₂
  set c₁ := EuclideanDomain.gcdA d₁ (b₁ + b₂); set d := cantor_d45 D₁ D₂
  set s₁ := c₁ * EuclideanDomain.gcdA a₁ a₂; set s₂ := c₁ * EuclideanDomain.gcdB a₁ a₂
  set s₃ := EuclideanDomain.gcdB d₁ (b₁ + b₂); set a₃ := cantor_a3_45 D₁ D₂
  have hd_d1 : d ∣ d₁ := EuclideanDomain.gcd_dvd_left d₁ (b₁ + b₂)
  have hd_b : d ∣ b₁ + b₂ := EuclideanDomain.gcd_dvd_right d₁ (b₁ + b₂)
  have hd_a1 : d ∣ a₁ := hd_d1.trans (EuclideanDomain.gcd_dvd_left a₁ a₂)
  have hd_a2 : d ∣ a₂ := hd_d1.trans (EuclideanDomain.gcd_dvd_right a₁ a₂)
  have hd_ne : d ≠ 0 := fun h0 => h₁.1.ne_zero (zero_dvd_iff.mp (h0 ▸ hd_a1))
  have hdd_ne : d * d ≠ 0 := mul_ne_zero hd_ne hd_ne
  have hdd_dvd : d * d ∣ a₁ * a₂ := mul_dvd_mul hd_a1 hd_a2
  have ha1_div : d * (a₁ / d) = a₁ := EuclideanDomain.mul_div_cancel' hd_ne hd_a1
  have ha2_div : d * (a₂ / d) = a₂ := EuclideanDomain.mul_div_cancel' hd_ne hd_a2
  have hprod_div : (a₁ * a₂) / (d * d) = (a₁ / d) * (a₂ / d) := mul_left_cancel₀ hdd_ne <| by
    rw [EuclideanDomain.mul_div_cancel' hdd_ne hdd_dvd]
    calc a₁ * a₂ = (d * (a₁ / d)) * (d * (a₂ / d)) := by rw [ha1_div, ha2_div]
      _ = d * d * ((a₁ / d) * (a₂ / d)) := by ring
  have hq_ne : (a₁ * a₂) / (d * d) ≠ 0 := fun h0 => by
    have hm := EuclideanDomain.mul_div_cancel' hdd_ne hdd_dvd
    rw [h0, mul_zero] at hm; exact mul_ne_zero h₁.1.ne_zero h₂.1.ne_zero hm.symm
  have ha3_monic : a₃.Monic := polyMonic45_monic hq_ne
  have ha3_assoc : Associated a₃ ((a₁ / d) * (a₂ / d)) := hprod_div ▸ polyMonic45_assoc hq_ne
  have ha1d_dvd_a3 : a₁ / d ∣ a₃ := (dvd_mul_right _ _).trans ha3_assoc.symm.dvd
  have ha2d_dvd_a3 : a₂ / d ∣ a₃ := (dvd_mul_left _ _).trans ha3_assoc.symm.dvd
  have hbez : s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂) = d := by
    have h1 := EuclideanDomain.gcd_eq_gcd_ab a₁ a₂
    have h2 : d = d₁ * c₁ + (b₁ + b₂) * s₃ := EuclideanDomain.gcd_eq_gcd_ab d₁ (b₁ + b₂)
    dsimp [s₁, s₂, s₃]; linear_combination -(h2 + c₁ * h1)
  set N := s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)
  have hd_dvd_N : d ∣ N := by
    have hd_bb : d ∣ b₁ * b₂ + curvePoly45 ℚ := by
      rw [show b₁ * b₂ + curvePoly45 ℚ = b₁ * (b₁ + b₂) + (curvePoly45 ℚ - b₁ ^ 2) by ring]
      exact dvd_add (dvd_mul_of_dvd_right hd_b b₁) (hd_a1.trans h₁.2.2.2)
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_a1 s₁) b₂)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_a2 s₂) b₁)) (dvd_mul_of_dvd_right hd_bb s₃)
  set h₀ := N / d
  have hdh0 : d * h₀ = N := EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_N
  have hside : ∀ {A B : (ℚ)[X]}, A ∣ curvePoly45 ℚ - B ^ 2 → d * (A / d) = A →
      A ∣ d * (h₀ - B) → A / d ∣ h₀ - B := fun _ hAd ⟨q, hq⟩ =>
    ⟨q, mul_left_cancel₀ hd_ne <| by linear_combination hq - q * hAd⟩
  have hdiff1 : d * (h₀ - b₁) = s₁ * a₁ * (b₂ - b₁) + s₃ * (curvePoly45 ℚ - b₁ ^ 2) := by
    rw [mul_sub, hdh0, ← hbez]; dsimp [N]; ring
  have hdiff2 : d * (h₀ - b₂) = s₂ * a₂ * (b₁ - b₂) + s₃ * (curvePoly45 ℚ - b₂ ^ 2) := by
    rw [mul_sub, hdh0, ← hbez]; dsimp [N]; ring
  have hdvd_h0_1 : a₁ / d ∣ h₀ - b₁ := hside h₁.2.2.2 ha1_div <| by
    rw [hdiff1]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left a₁ s₁) _) (dvd_mul_of_dvd_right h₁.2.2.2 s₃)
  have hdvd_h0_2 : a₂ / d ∣ h₀ - b₂ := hside h₂.2.2.2 ha2_div <| by
    rw [hdiff2]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left a₂ s₂) _) (dvd_mul_of_dvd_right h₂.2.2.2 s₃)
  have hdvd_h0_F : a₃ ∣ curvePoly45 ℚ - h₀ ^ 2 := by
    have ha12_prod : a₁ * a₂ ∣ d * (h₀ - b₁) * (d * (h₀ - b₂)) := by
      rcases hdvd_h0_1 with ⟨q₁, hq₁⟩; rcases hdvd_h0_2 with ⟨q₂, hq₂⟩
      refine ⟨q₁ * q₂, ?_⟩
      calc d * (h₀ - b₁) * (d * (h₀ - b₂)) = (d * (a₁ / d) * q₁) * (d * (a₂ / d) * q₂) := by
            rw [hq₁, hq₂]; ring
        _ = a₁ * a₂ * (q₁ * q₂) := by rw [ha1_div, ha2_div]; ring
    have hid : d ^ 2 * (h₀ ^ 2 - curvePoly45 ℚ) = d * (h₀ - b₁) * (d * (h₀ - b₂)) +
        d * (s₁ * a₁ * (b₂ ^ 2 - curvePoly45 ℚ) + s₂ * a₂ * (b₁ ^ 2 - curvePoly45 ℚ)) := by
      have hs3 : s₃ * (b₁ + b₂) = d - s₁ * a₁ - s₂ * a₂ := by linear_combination hbez
      have ht : N * (b₁ + b₂) - d * (b₁ * b₂ + curvePoly45 ℚ) =
          s₁ * a₁ * (b₂ ^ 2 - curvePoly45 ℚ) + s₂ * a₂ * (b₁ ^ 2 - curvePoly45 ℚ) := by
        calc N * (b₁ + b₂) - d * (b₁ * b₂ + curvePoly45 ℚ) = s₁ * a₁ * b₂ * (b₁ + b₂) +
              s₂ * a₂ * b₁ * (b₁ + b₂) + (s₃ * (b₁ + b₂)) * (b₁ * b₂ + curvePoly45 ℚ) -
              d * (b₁ * b₂ + curvePoly45 ℚ) := by dsimp [N]; ring
          _ = _ := by rw [hs3]; ring
      calc d ^ 2 * (h₀ ^ 2 - curvePoly45 ℚ) = d * (h₀ - b₁) * (d * (h₀ - b₂)) +
            d * (N * (b₁ + b₂) - d * (b₁ * b₂ + curvePoly45 ℚ)) := by rw [← hdh0]; ring
        _ = _ := by rw [ht]
    have ha12_rem : a₁ * a₂ ∣
        d * (s₁ * a₁ * (b₂ ^ 2 - curvePoly45 ℚ) + s₂ * a₂ * (b₁ ^ 2 - curvePoly45 ℚ)) := by
      refine dvd_mul_of_dvd_right (dvd_add ?_ ?_) d
      · rcases dvd_neg.mpr h₂.2.2.2 with ⟨q, hq⟩
        exact ⟨s₁ * q, by linear_combination s₁ * a₁ * hq⟩
      · rcases dvd_neg.mpr h₁.2.2.2 with ⟨q, hq⟩
        exact ⟨s₂ * q, by linear_combination s₂ * a₂ * hq⟩
    have ha12_dvd : a₁ * a₂ ∣ d * d * (curvePoly45 ℚ - h₀ ^ 2) := by
      rcases dvd_add ha12_prod ha12_rem with ⟨q, hq⟩
      rw [← hid] at hq; exact ⟨-q, by linear_combination -hq⟩
    have hq_dvd : (a₁ * a₂) / (d * d) ∣ curvePoly45 ℚ - h₀ ^ 2 := by
      rcases ha12_dvd with ⟨q, hq⟩
      refine ⟨q, mul_left_cancel₀ hdd_ne ?_⟩
      rw [← mul_assoc (d * d), EuclideanDomain.mul_div_cancel' hdd_ne hdd_dvd, hq]
    exact (polyMonic45_assoc hq_ne).dvd.trans hq_dvd
  set b₃ := cantor_b3_45 D₁ D₂
  have hb3_diff : a₃ ∣ h₀ - b₃ := dvd_sub_modByMonic_45 h₀ a₃
  refine ⟨hd_ne, hd_a1, hd_a2, ha3_monic, ha3_assoc, ?_, ?_, ?_,
    modByMonic_eq_self_45 ha3_monic (degree_modByMonic_lt h₀ ha3_monic)⟩
  · have := dvd_sub hdvd_h0_1 (ha1d_dvd_a3.trans hb3_diff); convert this using 1; ring
  · have := dvd_sub hdvd_h0_2 (ha2d_dvd_a3.trans hb3_diff); convert this using 1; ring
  · have hsq : (curvePoly45 ℚ - b₃ ^ 2) - (curvePoly45 ℚ - h₀ ^ 2) =
        (h₀ - b₃) * (h₀ + b₃) := by ring
    have := dvd_add (hsq ▸ dvd_mul_of_dvd_left hb3_diff _) hdvd_h0_F; convert this using 1; ring

theorem cantor_b3_unique45 {D₁ D₂ : (ℚ)[X] × (ℚ)[X]}
    (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2) (h : (ℚ)[X])
    (hh1 : D₁.1 / cantor_d45 D₁ D₂ ∣ h - D₁.2) (hh2 : D₂.1 / cantor_d45 D₁ D₂ ∣ h - D₂.2)
    (hhF : cantor_a3_45 D₁ D₂ ∣ curvePoly45 ℚ - h ^ 2) :
    h %ₘ cantor_a3_45 D₁ D₂ = cantor_b3_45 D₁ D₂ := by
  rcases cantor_spec45 h₁ h₂ with
    ⟨hd_ne, hd_a1, hd_a2, ha3_monic, ha3_assoc, hb3_1, hb3_2, hb3_F, _⟩
  set d := cantor_d45 D₁ D₂; set a₃ := cantor_a3_45 D₁ D₂; set b₃ := cantor_b3_45 D₁ D₂
  set h' := h %ₘ a₃
  have hh'_diff : a₃ ∣ h - h' := dvd_sub_modByMonic_45 h a₃
  have hh'_1 : D₁.1 / d ∣ h' - D₁.2 := by
    have := dvd_sub hh1 ((dvd_mul_right _ _).trans ha3_assoc.symm.dvd |>.trans hh'_diff)
    convert this using 1; ring
  have hh'_2 : D₂.1 / d ∣ h' - D₂.2 := by
    have := dvd_sub hh2 ((dvd_mul_left _ _).trans ha3_assoc.symm.dvd |>.trans hh'_diff)
    convert this using 1; ring
  have hh'_F : a₃ ∣ curvePoly45 ℚ - h' ^ 2 := by
    have hsq : (curvePoly45 ℚ - h' ^ 2) - (curvePoly45 ℚ - h ^ 2) = (h - h') * (h + h') := by ring
    have := dvd_add (hsq ▸ dvd_mul_of_dvd_left hh'_diff _) hhF; convert this using 1; ring
  have hcop : IsCoprime a₃ (h' + b₃) := by
    set g0 := EuclideanDomain.gcd a₃ (h' + b₃)
    by_cases hgu : IsUnit g0
    · rcases hgu.exists_right_inv with ⟨u, hu⟩
      refine ⟨EuclideanDomain.gcdA a₃ (h' + b₃) * u, EuclideanDomain.gcdB a₃ (h' + b₃) * u, ?_⟩
      calc _ = (a₃ * EuclideanDomain.gcdA a₃ (h' + b₃) +
          (h' + b₃) * EuclideanDomain.gcdB a₃ (h' + b₃)) * u := by ring
        _ = g0 * u := by rw [← EuclideanDomain.gcd_eq_gcd_ab a₃ (h' + b₃)]
        _ = 1 := hu
    · exfalso
      have hg0_ne : g0 ≠ 0 := fun h0 =>
        ha3_monic.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a₃ (h' + b₃)))
      rcases WfDvdMonoid.exists_irreducible_factor hgu hg0_ne with ⟨g, hg_irr, hg_dvd⟩
      have hg_a3 := hg_dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      have hg_sum := hg_dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
      have hcontra : ∀ {A B : (ℚ)[X]}, IsMumfordRed45 A B → g ∣ A → g ∣ h' - B → g ∣ b₃ - B →
          False := fun {A B} hAB hg_A hg_hB hg_bB => by
        have hg_2b3 : g ∣ C (2 : ℚ) * b₃ := by
          have : g ∣ h' - b₃ := by convert dvd_sub hg_hB hg_bB using 1; ring
          have := dvd_sub hg_sum this; convert this using 1; rw [show C (2 : ℚ) = 2 from rfl]; ring
        have hg_b3 : g ∣ b₃ := by
          rcases hg_2b3 with ⟨q, hq⟩; refine ⟨C (1 / 2 : ℚ) * q, ?_⟩
          have hm := congrArg (C (1 / 2 : ℚ) * ·) hq
          calc b₃ = C (1 / 2 : ℚ) * (C (2 : ℚ) * b₃) := by rw [← mul_assoc, ← map_mul]; norm_num
            _ = g * (C (1 / 2 : ℚ) * q) := by rw [hm]; ring
        exact mumford_no_common_factor_45 hAB.1.ne_zero hAB.2.1 hAB.2.2.2 hg_irr hg_A
          (by have := dvd_sub hg_b3 hg_bB; convert this using 1; ring)
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr).dvd_or_dvd
          (hg_a3.trans ha3_assoc.dvd) with hg1 | hg2
      · exact hcontra h₁
          (hg1.trans ⟨d, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hd_ne hd_a1]⟩)
          (hg1.trans hh'_1) (hg1.trans hb3_1)
      · exact hcontra h₂
          (hg2.trans ⟨d, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hd_ne hd_a2]⟩)
          (hg2.trans hh'_2) (hg2.trans hb3_2)
  rw [← sub_eq_zero]
  exact eq_zero_of_dvd_of_degree_lt
    (hcop.dvd_of_dvd_mul_right (by have := dvd_sub hb3_F hh'_F; convert this using 1; ring))
    ((degree_sub_le _ _).trans_lt (max_lt (degree_modByMonic_lt h ha3_monic)
      (degree_modByMonic_lt _ ha3_monic)))

private lemma cantor_div_assoc_45 {d₁ d₂ A : (ℚ)[X]} (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0)
    (hd : Associated d₁ d₂) (h1 : d₁ ∣ A) (h2 : d₂ ∣ A) : Associated (A / d₁) (A / d₂) := by
  rcases hd with ⟨u, hu⟩
  refine ⟨u⁻¹, mul_left_cancel₀ hd2 ?_⟩
  rw [EuclideanDomain.mul_div_cancel' hd2 h2]
  have ha := EuclideanDomain.mul_div_cancel' hd1 h1
  calc d₂ * (A / d₁ * ((u⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X]))
      = d₁ * ((u : (ℚ)[X]) * ((u⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X])) * (A / d₁) := by rw [← hu]; ring
    _ = A := by simp [ha]

private lemma cantor_sq_div_assoc_45 {d₁ d₂ P Q : (ℚ)[X]} (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0)
    (hd : Associated d₁ d₂) (hPQ : P = Q) (h1 : d₁ * d₁ ∣ P) (h2 : d₂ * d₂ ∣ Q) :
    Associated (P / (d₁ * d₁)) (Q / (d₂ * d₂)) := by
  rcases hd with ⟨u, hu⟩
  have h11 := mul_ne_zero hd1 hd1; have h22 := mul_ne_zero hd2 hd2
  refine ⟨(u * u)⁻¹, mul_left_cancel₀ h22 ?_⟩
  rw [EuclideanDomain.mul_div_cancel' h22 h2, ← hPQ]
  have ha := EuclideanDomain.mul_div_cancel' h11 h1
  have hu2 : d₂ * d₂ * (((u * u)⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X]) = d₁ * d₁ := by
    rw [show d₂ * d₂ = d₁ * d₁ * ((u * u : (ℚ)[X]ˣ) : (ℚ)[X]) by rw [← hu]; simp; ring,
      mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [show d₂ * d₂ * (P / (d₁ * d₁) * (((u * u)⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X])) =
    (d₂ * d₂ * (((u * u)⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X])) * (P / (d₁ * d₁)) by ring, hu2, ha]

private lemma cantor_q_ne_zero_45 {D₁ D₂ : (ℚ)[X] × (ℚ)[X]}
    (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2)
    (hS : cantor_d45 D₁ D₂ ≠ 0 ∧ cantor_d45 D₁ D₂ ∣ D₁.1 ∧ cantor_d45 D₁ D₂ ∣ D₂.1) :
    (D₁.1 * D₂.1) / (cantor_d45 D₁ D₂ * cantor_d45 D₁ D₂) ≠ 0 := fun h0 => by
  have hm := EuclideanDomain.mul_div_cancel' (mul_ne_zero hS.1 hS.1) (mul_dvd_mul hS.2.1 hS.2.2)
  rw [h0, mul_zero] at hm; exact mul_ne_zero h₁.1.ne_zero h₂.1.ne_zero hm.symm

private lemma cantor_a3_eq_of_assoc_45 {D₁ D₂ : (ℚ)[X] × (ℚ)[X]} {A : (ℚ)[X]}
    (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2) (hA : A.Monic)
    (hS1 : cantor_d45 D₁ D₂ ≠ 0) (hd1 : cantor_d45 D₁ D₂ ∣ D₁.1) (hd2 : cantor_d45 D₁ D₂ ∣ D₂.1)
    (hd : Associated ((D₁.1 * D₂.1) / (cantor_d45 D₁ D₂ * cantor_d45 D₁ D₂)) A) :
    cantor_a3_45 D₁ D₂ = A := by
  rw [cantor_a3_45, polyMonic45_eq_of_assoc (cantor_q_ne_zero_45 h₁ h₂ ⟨hS1, hd1, hd2⟩) hd,
    polyMonic45_of_monic hA]

theorem cantorAdd45_comm {D E : (ℚ)[X] × (ℚ)[X]}
    (hD : IsMumfordRed45 D.1 D.2) (hE : IsMumfordRed45 E.1 E.2) :
    cantorAdd45 D E = cantorAdd45 E D := by
  have hd_assoc : Associated (cantor_d45 D E) (cantor_d45 E D) := by
    apply associated_of_dvd_dvd <;> exact EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd
      ((EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _))
      ((EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)))
      (by rw [add_comm]; exact EuclideanDomain.gcd_dvd_right _ _)
  have hDE := cantor_spec45 hD hE; have hED := cantor_spec45 hE hD
  have ha3_eq : cantor_a3_45 D E = cantor_a3_45 E D :=
    polyMonic45_eq_of_assoc (cantor_q_ne_zero_45 hD hE ⟨hDE.1, hDE.2.1, hDE.2.2.1⟩) <|
      cantor_sq_div_assoc_45 hDE.1 hED.1 hd_assoc (mul_comm D.1 E.1)
        (mul_dvd_mul hDE.2.1 hDE.2.2.1) (mul_dvd_mul hED.2.1 hED.2.2.1)
  have hb3_eq : cantor_b3_45 D E = cantor_b3_45 E D := by
    have h1 := cantor_div_assoc_45 hDE.1 hED.1 hd_assoc hDE.2.1 hED.2.2.1
    have h2 := cantor_div_assoc_45 hDE.1 hED.1 hd_assoc hDE.2.2.1 hED.2.1
    have huniq := cantor_b3_unique45 hD hE (cantor_b3_45 E D) (h1.dvd.trans hED.2.2.2.2.2.2.1)
      (h2.dvd.trans hED.2.2.2.2.2.1) (ha3_eq ▸ hED.2.2.2.2.2.2.2.1)
    rw [ha3_eq, hED.2.2.2.2.2.2.2.2] at huniq; exact huniq.symm
  rw [cantorAdd45_eq, cantorAdd45_eq, ha3_eq, hb3_eq]

theorem cantorAdd45_neg {D E : (ℚ)[X] × (ℚ)[X]}
    (hD : IsMumfordRed45 D.1 D.2) (hE : IsMumfordRed45 E.1 E.2) :
    cantorAdd45 (cantorNeg45 D) (cantorNeg45 E) = cantorNeg45 (cantorAdd45 D E) := by
  have hDn := isMumfordRed45_neg_pair hD; have hEn := isMumfordRed45_neg_pair hE
  have hd_assoc : Associated (cantor_d45 (cantorNeg45 D) (cantorNeg45 E)) (cantor_d45 D E) := by
    apply associated_of_dvd_dvd <;>
      refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
    · simpa [cantor_d45, cantorNeg45, show D.2 + E.2 = -(-D.2 + -E.2) by ring] using dvd_neg.mpr
        (EuclideanDomain.gcd_dvd_right (EuclideanDomain.gcd D.1 E.1) (-D.2 + -E.2))
    · simpa [cantor_d45, cantorNeg45, show -D.2 + -E.2 = -(D.2 + E.2) by ring] using dvd_neg.mpr
        (EuclideanDomain.gcd_dvd_right (EuclideanDomain.gcd D.1 E.1) (D.2 + E.2))
  have hN := cantor_spec45 hDn hEn; have hS := cantor_spec45 hD hE
  have ha3_eq : cantor_a3_45 (cantorNeg45 D) (cantorNeg45 E) = cantor_a3_45 D E :=
    polyMonic45_eq_of_assoc (cantor_q_ne_zero_45 hDn hEn ⟨hN.1, hN.2.1, hN.2.2.1⟩) <|
      cantor_sq_div_assoc_45 hN.1 hS.1 hd_assoc rfl
        (mul_dvd_mul hN.2.1 hN.2.2.1) (mul_dvd_mul hS.2.1 hS.2.2.1)
  have hb3_eq : cantor_b3_45 (cantorNeg45 D) (cantorNeg45 E) = -cantor_b3_45 D E := by
    have h1 := cantor_div_assoc_45 hN.1 hS.1 hd_assoc hN.2.1 hS.2.1
    have h2 := cantor_div_assoc_45 hN.1 hS.1 hd_assoc hN.2.2.1 hS.2.2.1
    have hc1 : D.1 / cantor_d45 D E ∣ -cantor_b3_45 D E - (cantorNeg45 D).2 := by
      dsimp [cantorNeg45]; rw [show -cantor_b3_45 D E - -D.2 = -(cantor_b3_45 D E - D.2) by ring]
      exact dvd_neg.mpr hS.2.2.2.2.2.1
    have hc2 : E.1 / cantor_d45 D E ∣ -cantor_b3_45 D E - (cantorNeg45 E).2 := by
      dsimp [cantorNeg45]; rw [show -cantor_b3_45 D E - -E.2 = -(cantor_b3_45 D E - E.2) by ring]
      exact dvd_neg.mpr hS.2.2.2.2.2.2.1
    have huniq := cantor_b3_unique45 hDn hEn (-cantor_b3_45 D E) (h1.dvd.trans hc1)
      (h2.dvd.trans hc2) (by rw [ha3_eq, neg_sq]; exact hS.2.2.2.2.2.2.2.1)
    rw [ha3_eq, neg_modByMonic, hS.2.2.2.2.2.2.2.2] at huniq; exact huniq.symm
  rw [cantorAdd45_eq, cantorAdd45_eq, ha3_eq, hb3_eq]
  split_ifs
  · rfl
  · dsimp [cantorNeg45]; rw [neg_sq, neg_modByMonic]

theorem cantorAdd45_neg_self {D : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2) :
    cantorAdd45 D (cantorNeg45 D) = cantorZero45 := by
  have hd_assoc : Associated (cantor_d45 D (cantorNeg45 D)) D.1 := associated_of_dvd_dvd
    ((EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _))
    (EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd dvd_rfl dvd_rfl)
      (by change D.1 ∣ D.2 + -D.2; simp))
  have hS := cantor_spec45 hD (isMumfordRed45_neg_pair hD)
  rcases hd_assoc with ⟨u, hu⟩
  have hdd_ne := mul_ne_zero hS.1 hS.1
  have hdiv : (D.1 * (cantorNeg45 D).1) / (cantor_d45 D (cantorNeg45 D) *
      cantor_d45 D (cantorNeg45 D)) = ((u * u : (ℚ)[X]ˣ) : (ℚ)[X]) :=
    mul_left_cancel₀ hdd_ne <| by
      rw [EuclideanDomain.mul_div_cancel' hdd_ne (mul_dvd_mul hS.2.1 hS.2.2.1)]
      change D.1 * D.1 = _; rw [← hu]; simp only [Units.val_mul]; ring
  have ha3_eq : cantor_a3_45 D (cantorNeg45 D) = 1 :=
    cantor_a3_eq_of_assoc_45 hD (isMumfordRed45_neg_pair hD) monic_one hS.1 hS.2.1 hS.2.2.1
      (hdiv ▸ ⟨(u * u)⁻¹, by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]⟩)
  have hb3_eq : cantor_b3_45 D (cantorNeg45 D) = 0 := by
    have h := hS.2.2.2.2.2.2.2.2; rw [ha3_eq, modByMonic_one] at h; exact h.symm
  rw [cantorAdd45_eq, ha3_eq, hb3_eq]; simp [cantorZero45]

theorem cantorAdd45_zero_left {E : (ℚ)[X] × (ℚ)[X]} (hE : IsMumfordRed45 E.1 E.2) :
    cantorAdd45 cantorZero45 E = E := by
  have hS := cantor_spec45 isMumfordRed45_zero hE
  have hd_unit : IsUnit (cantor_d45 cantorZero45 E) := isUnit_of_dvd_one hS.2.1
  have hdd := hd_unit.mul hd_unit
  have ha3_eq : cantor_a3_45 cantorZero45 E = E.1 :=
    cantor_a3_eq_of_assoc_45 isMumfordRed45_zero hE hE.1 hS.1 hS.2.1 hS.2.2.1 ⟨hdd.unit, by
      rw [mul_comm, IsUnit.unit_spec,
        EuclideanDomain.mul_div_cancel' hdd.ne_zero (mul_dvd_mul hS.2.1 hS.2.2.1)]
      simp [cantorZero45]⟩
  have hb3_eq : cantor_b3_45 cantorZero45 E = E.2 := by
    have h1u : IsUnit (cantorZero45.1 / cantor_d45 cantorZero45 E) :=
      IsUnit.of_mul_eq_one (cantor_d45 cantorZero45 E) <| by
        have h := EuclideanDomain.mul_div_cancel' hd_unit.ne_zero hS.2.1
        dsimp [cantorZero45] at h; rwa [mul_comm]
    have huniq := cantor_b3_unique45 isMumfordRed45_zero hE E.2 h1u.dvd (by simp)
      (ha3_eq ▸ hE.2.2.2)
    rw [ha3_eq, modByMonic_eq_self_45 hE.1 hE.2.2.1] at huniq; exact huniq.symm
  rw [cantorAdd45_eq, ha3_eq, hb3_eq, if_pos hE.2.1]

theorem kummerQuartic45_eq_zero {D : (ℚ)[X] × (ℚ)[X]} (hD : IsMumfordRed45 D.1 D.2) :
    kummerQuartic45 (kummerVec45 D) = 0 := by
  by_cases hd0 : D.1.natDegree = 0
  · dsimp [kummerVec45, kummerQuartic45]; rw [if_pos hd0]; simp
  · by_cases hd1 : D.1.natDegree = 1
    · dsimp [kummerVec45, kummerQuartic45]; rw [if_neg hd0, if_pos hd1]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · have hd2 : D.1.natDegree = 2 := by have := hD.2.1; omega
      rcases deg2_poly_form_45 hD hd2 with ⟨ha_eq, hb_eq⟩
      set s₁ := -D.1.coeff 1; set s₂ := D.1.coeff 0
      set b₁ := D.2.coeff 1; set b₀ := D.2.coeff 0
      set A₁ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
      set A₀ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
      set q_poly : (ℚ)[X] := C 5 * X ^ 3 + C (5 * s₁) * X ^ 2 +
        C (5 * s₁ ^ 2 - 5 * s₂ - 25) * X + C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)
      set R₁ := A₁ - s₁ * b₁ ^ 2 - 2 * b₁ * b₀
      set R₀ := A₀ + s₂ * b₁ ^ 2 - b₀ ^ 2
      have hF_rem : curvePoly45 ℚ - D.2 ^ 2 - D.1 * q_poly = C R₁ * X + C R₀ := by
        rw [ha_eq, hb_eq]; simp only [curvePoly45, polyF45, q_poly, R₁, R₀, A₁, A₀,
          C_add, C_sub, C_mul, C_neg, C_pow, map_ofNat]; ring
      have hdeg_lt : (C R₁ * X + C R₀).degree < D.1.degree := by
        rw [degree_eq_natDegree hD.1.ne_zero, hd2, degree_lt_iff_coeff_zero]; intro n hn
        simp [coeff_X, coeff_C, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      have hrem0 := eq_zero_of_dvd_of_degree_lt
        (hF_rem ▸ dvd_sub hD.2.2.2 (dvd_mul_right _ _)) hdeg_lt
      have hR1 : R₁ = 0 := by simpa using congrArg (coeff · 1) hrem0
      have hR0 : R₀ = 0 := by simpa using congrArg (coeff · 0) hrem0
      have hkvec : kummerVec45 D = ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)] := by
        dsimp [kummerVec45]; rw [if_neg hd0, if_neg hd1]
      have hid : kummerQuartic45 ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)] =
          R₁ ^ 2 + 4 * b₁ * b₀ * R₁ - 4 * b₁ ^ 2 * R₀ := by
        dsimp [kummerQuartic45, R₁, R₀, A₁, A₀]; ring
      rw [hkvec, hid, hR1, hR0]; ring

theorem cantorAdd45_of_unit_d {D₁ D₂ : (ℚ)[X] × (ℚ)[X]}
    (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2)
    (hd : IsUnit (cantor_d45 D₁ D₂)) (hdeg : (D₁.1 * D₂.1).natDegree ≤ 2)
    (H : (ℚ)[X]) (hHdeg : H.degree < (D₁.1 * D₂.1).degree)
    (hH1 : D₁.1 ∣ H - D₁.2) (hH2 : D₂.1 ∣ H - D₂.2)
    (hHF : D₁.1 * D₂.1 ∣ curvePoly45 ℚ - H ^ 2) : cantorAdd45 D₁ D₂ = (D₁.1 * D₂.1, H) := by
  have hS := cantor_spec45 h₁ h₂
  have hA_mon : (D₁.1 * D₂.1).Monic := h₁.1.mul h₂.1
  have hdd := hd.mul hd
  have ha3_eq : cantor_a3_45 D₁ D₂ = D₁.1 * D₂.1 :=
    cantor_a3_eq_of_assoc_45 h₁ h₂ hA_mon hS.1 hS.2.1 hS.2.2.1 ⟨hdd.unit, by
      rw [mul_comm, IsUnit.unit_spec,
        EuclideanDomain.mul_div_cancel' hdd.ne_zero (mul_dvd_mul hS.2.1 hS.2.2.1)]⟩
  have hb3_eq : cantor_b3_45 D₁ D₂ = H := by
    have hd_mul : ∀ {A : (ℚ)[X]}, cantor_d45 D₁ D₂ ∣ A → A / cantor_d45 D₁ D₂ ∣ A := fun hA =>
      ⟨cantor_d45 D₁ D₂, by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hS.1 hA).symm⟩
    have huniq := cantor_b3_unique45 h₁ h₂ H ((hd_mul hS.2.1).trans hH1)
      ((hd_mul hS.2.2.1).trans hH2) (ha3_eq ▸ hHF)
    rw [ha3_eq, modByMonic_eq_self_45 hA_mon hHdeg] at huniq; exact huniq.symm
  rw [cantorAdd45_eq, ha3_eq, hb3_eq, if_pos hdeg]

theorem cantorAdd45_cancel_lin {D₁ D₂ : (ℚ)[X] × (ℚ)[X]}
    (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2)
    (r v₁ v₂ : ℚ) (H : (ℚ)[X])
    (hD1 : D₁.1 = (X - C r) * (X - C v₁)) (hD2 : D₂.1 = (X - C r) * (X - C v₂))
    (hass : Associated (cantor_d45 D₁ D₂) (X - C r))
    (hHdeg : H.degree < ((2 : ℕ) : WithBot ℕ))
    (hH1 : X - C v₁ ∣ H - D₁.2) (hH2 : X - C v₂ ∣ H - D₂.2)
    (hHF : (X - C v₁) * (X - C v₂) ∣ curvePoly45 ℚ - H ^ 2) :
    cantorAdd45 D₁ D₂ = ((X - C v₁) * (X - C v₂), H) := by
  have hS := cantor_spec45 h₁ h₂
  rcases hass with ⟨u_d, hu_d⟩
  set a_t := (X - C v₁) * (X - C v₂)
  have ha_mon : a_t.Monic := (monic_X_sub_C v₁).mul (monic_X_sub_C v₂)
  have ha_deg : a_t.natDegree = 2 := by
    dsimp [a_t]; rw [natDegree_mul (X_sub_C_ne_zero v₁) (X_sub_C_ne_zero v₂),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have ha1d_eq : D₁.1 / cantor_d45 D₁ D₂ = (u_d : (ℚ)[X]) * (X - C v₁) :=
    mul_left_cancel₀ hS.1 <| by rw [EuclideanDomain.mul_div_cancel' hS.1 hS.2.1, hD1, ← hu_d]; ring
  have ha2d_eq : D₂.1 / cantor_d45 D₁ D₂ = (u_d : (ℚ)[X]) * (X - C v₂) :=
    mul_left_cancel₀ hS.1 <| by
      rw [EuclideanDomain.mul_div_cancel' hS.1 hS.2.2.1, hD2, ← hu_d]; ring
  have ha3_eq : cantor_a3_45 D₁ D₂ = a_t := by
    have hass' : Associated (cantor_a3_45 D₁ D₂) a_t := hS.2.2.2.2.1.trans ⟨(u_d * u_d)⁻¹, by
      rw [ha1d_eq, ha2d_eq, show (u_d : (ℚ)[X]) * (X - C v₁) * ((u_d : (ℚ)[X]) * (X - C v₂)) *
        (((u_d * u_d)⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X]) = a_t * (((u_d * u_d : (ℚ)[X]ˣ) : (ℚ)[X]) *
        (((u_d * u_d)⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X])) by simp only [Units.val_mul]; ring,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
    rw [← polyMonic45_of_monic hS.2.2.2.1,
      polyMonic45_eq_of_assoc hS.2.2.2.1.ne_zero hass', polyMonic45_of_monic ha_mon]
  have hb3_eq : cantor_b3_45 D₁ D₂ = H := by
    have hdvd_u : ∀ (v : ℚ) (B : (ℚ)[X]), X - C v ∣ H - B →
        ((u_d : (ℚ)[X]) * (X - C v)) ∣ H - B := fun v B ⟨w, hw⟩ =>
      ⟨((u_d⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X]) * w, by
        rw [hw, show (u_d : (ℚ)[X]) * (X - C v) * (((u_d⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X]) * w) =
          ((u_d : (ℚ)[X]) * ((u_d⁻¹ : (ℚ)[X]ˣ) : (ℚ)[X])) * ((X - C v) * w) by ring,
          Units.mul_inv, one_mul]⟩
    have huniq := cantor_b3_unique45 h₁ h₂ H
      (ha1d_eq ▸ hdvd_u v₁ D₁.2 hH1) (ha2d_eq ▸ hdvd_u v₂ D₂.2 hH2) (ha3_eq ▸ hHF)
    have ha_wb : a_t.degree = ((2 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree ha_mon.ne_zero, ha_deg]
    rw [ha3_eq, modByMonic_eq_self_45 ha_mon (ha_wb ▸ hHdeg)] at huniq; exact huniq.symm
  rw [cantorAdd45_eq, ha3_eq, hb3_eq, if_pos (by omega)]

end SingmastersConjecture
