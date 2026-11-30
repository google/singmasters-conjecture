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
# Cantor Symmetry and Degree-<=1 Biquadratic Laws (Pillar 5)

Proves `kummer45_cantor_sym_and_diag_zero`: symmetry, commutativity, identity, and negation laws
for `cantorAdd45`, plus the degree-`<= 1` biquadratic and diagonal-zero identities.
-/

@[expose] public section

namespace SingmastersConjecture


set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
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
                kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i)) :=
by
  have p5cs_irred_polyF45 : Irreducible (polyF45 ℚ) := by
    clear hE hD E D
    have hlowZ : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have heqZ : polyF45 ℤ = Polynomial.X ^ 5 +
        (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    have hdegZ : (polyF45 ℤ).natDegree = 5 := by
      rw [heqZ, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlowZ), Polynomial.natDegree_X_pow]
    have hfZ_monic : (polyF45 ℤ).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegZ, heqZ, Polynomial.coeff_add,
        Polynomial.coeff_X_pow_self, Polynomial.coeff_eq_zero_of_natDegree_lt hlowZ, add_zero]
    have hmapQ : Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) = polyF45 ℚ := by
      simp [polyF45]
    rw [← hmapQ,
        ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive]
    apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) (polyF45 ℤ)
      hfZ_monic
    let f2 : Polynomial (ZMod 2) := Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1
    have htwo2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from rfl,
        show (2 : ZMod 2) = 0 from rfl, map_zero]
    have hmap2 : Polynomial.map (Int.castRingHom (ZMod 2)) (polyF45 ℤ) = f2 := by
      simp only [polyF45, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      calc Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5
          = f2 + 2 * (-3 * Polynomial.X ^ 3 + 2 * Polynomial.X + 2) := by simp only [f2]; ring
        _ = f2 := by rw [htwo2, zero_mul, add_zero]
    rw [hmap2]
    have hlow2 : (Polynomial.X ^ 3 + (1 : Polynomial (ZMod 2))).natDegree < 5 := by
      compute_degree!
    have hf2_deg : f2.natDegree = 5 := by
      have heq2 : f2 = Polynomial.X ^ 5 + (Polynomial.X ^ 3 + 1) := by simp only [f2]; ring
      rw [heq2, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlow2), Polynomial.natDegree_X_pow]
    have hf2_ne : f2 ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at hf2_deg; omega
    have hf2_not_unit : ¬ IsUnit f2 := by
      intro hu
      rcases Polynomial.isUnit_iff.mp hu with ⟨c, _, hc⟩
      rw [← hc, Polynomial.natDegree_C] at hf2_deg
      omega
    have hzmod2_eq_one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hf2_0 : f2.eval 0 = 1 := by simp [f2]
    have hf2_1 : f2.eval 1 = 1 := by
      simp only [f2, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      decide
    have hno_deg12 : ∀ r : Polynomial (ZMod 2), r ∣ f2 → 1 ≤ r.natDegree → r.natDegree ≤ 2 →
        False := by
      intro r hr_dvd hge1 hle2
      rcases hr_dvd with ⟨q, hq⟩
      have hr_ne : r ≠ 0 := by intro h0; rw [h0, zero_mul] at hq; exact hf2_ne hq
      have hr0 : r.eval 0 = 1 := by
        apply hzmod2_eq_one
        intro h0
        have := congrArg (Polynomial.eval 0) hq
        rw [hf2_0, Polynomial.eval_mul, h0, zero_mul] at this
        exact one_ne_zero this
      have hr1 : r.eval 1 = 1 := by
        apply hzmod2_eq_one
        intro h1
        have := congrArg (Polynomial.eval 1) hq
        rw [hf2_1, Polynomial.eval_mul, h1, zero_mul] at this
        exact one_ne_zero this
      have hrlc : r.leadingCoeff = 1 := hzmod2_eq_one _ (Polynomial.leadingCoeff_ne_zero.mpr hr_ne)
      have hc0 : r.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, hr0]
      by_cases hdeg1 : r.natDegree = 1
      · have hr_eq : r = Polynomial.X + 1 := by
          have hc1 : r.coeff 1 = 1 := by rw [← hdeg1, ← Polynomial.leadingCoeff, hrlc]
          rw [Polynomial.as_sum_range_C_mul_X_pow r, hdeg1, Finset.sum_range_succ,
            Finset.sum_range_one, hc0, hc1]
          simp [add_comm]
        rw [hr_eq] at hr1
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hr1
        revert hr1; decide
      · have hdeg2 : r.natDegree = 2 := by omega
        have hr_form : r = Polynomial.X ^ 2 + Polynomial.C (r.coeff 1) * Polynomial.X + 1 := by
          have hc2 : r.coeff 2 = 1 := by rw [← hrlc, Polynomial.leadingCoeff, hdeg2]
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow r, hdeg2]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc2]
          simp only [pow_zero, mul_one, pow_one, map_one, one_mul]
          ring
        have hc1 : r.coeff 1 = 1 := by
          have h := congrArg (Polynomial.eval 1) hr_form
          simp only [hr1, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, one_pow, mul_one] at h
          have hz : ∀ c : ZMod 2, (1 : ZMod 2) = 1 + c + 1 → c = 1 := by decide
          exact hz _ h
        have hr_eq : r = Polynomial.X ^ 2 + Polynomial.X + 1 := by
          rw [hr_form, hc1, map_one, one_mul]
        have hid : f2 = r * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) +
            Polynomial.X ^ 2 := by
          rw [hr_eq]
          calc f2 = (Polynomial.X ^ 2 + Polynomial.X + 1) *
                  (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) + Polynomial.X ^ 2 -
                  2 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 +
                    Polynomial.X) := by
                simp only [f2]; ring
            _ = _ := by rw [htwo2, zero_mul, sub_zero]
        let s : Polynomial (ZMod 2) := q - (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)
        have hs : Polynomial.X ^ 2 = r * s := by
          simp only [s]; linear_combination -(hq.symm.trans hid)
        have hx2_ne : (Polynomial.X ^ 2 : Polynomial (ZMod 2)) ≠ 0 :=
            pow_ne_zero 2 Polynomial.X_ne_zero
        have hs_ne : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact hx2_ne hs
        have hs_deg : s.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hs
          rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_mul hr_ne hs_ne, hdeg2] at this
          omega
        have hs_eq : s = 1 := by
          have hsc := Polynomial.eq_C_of_natDegree_eq_zero hs_deg
          have hsc_ne : s.coeff 0 ≠ 0 := by
            intro h0; rw [hsc, h0, map_zero] at hs_ne; exact hs_ne rfl
          rw [hsc, hzmod2_eq_one _ hsc_ne, map_one]
        rw [hs_eq, mul_one, hr_eq] at hs
        have h0 := congrArg (Polynomial.eval 0) hs
        simp at h0
    refine ⟨hf2_not_unit, ?_⟩
    intro p q hpq
    have hp_ne : p ≠ 0 := by intro h0; rw [h0, zero_mul] at hpq; exact hf2_ne hpq
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hpq; exact hf2_ne hpq
    have hdeg_sum : p.natDegree + q.natDegree = 5 := by
      have := congrArg Polynomial.natDegree hpq
      rw [hf2_deg, Polynomial.natDegree_mul hp_ne hq_ne] at this
      exact this.symm
    by_cases hp0 : p.natDegree = 0
    · left
      have hpc := Polynomial.eq_C_of_natDegree_eq_zero hp0
      have hpc_ne : p.coeff 0 ≠ 0 := by
        intro h0; rw [hpc, h0, map_zero] at hp_ne; exact hp_ne rfl
      rw [hpc, hzmod2_eq_one _ hpc_ne, map_one]
      exact isUnit_one
    · by_cases hq0 : q.natDegree = 0
      · right
        have hqc := Polynomial.eq_C_of_natDegree_eq_zero hq0
        have hqc_ne : q.coeff 0 ≠ 0 := by
          intro h0; rw [hqc, h0, map_zero] at hq_ne; exact hq_ne rfl
        rw [hqc, hzmod2_eq_one _ hqc_ne, map_one]
        exact isUnit_one
      · by_cases hp2 : p.natDegree ≤ 2
        · exfalso; exact hno_deg12 p ⟨q, hpq⟩ (by omega) hp2
        · exfalso; exact hno_deg12 q ⟨p, hpq.trans (mul_comm p q)⟩ (by omega) (by omega)
  have p5cs_polyMonic45_monic : ∀ {p : Polynomial ℚ} (hp : p ≠ 0),
      (polyMonic45 p).Monic := by
    clear p5cs_irred_polyF45 hE hD E D
    intro p hp
    rw [polyMonic45, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)]
  have p5cs_polyMonic45_assoc : ∀ {p : Polynomial ℚ} (hp : p ≠ 0),
      Associated (polyMonic45 p) p := by
    clear p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro p hp
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hu : IsUnit (Polynomial.C p.leadingCoeff) :=
      Polynomial.isUnit_iff.mpr ⟨p.leadingCoeff, isUnit_iff_ne_zero.mpr hlc, rfl⟩
    refine ⟨hu.unit, ?_⟩
    simp only [IsUnit.unit_spec, polyMonic45]
    calc Polynomial.C p.leadingCoeff⁻¹ * p * Polynomial.C p.leadingCoeff
        = (Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff) * p := by ring
      _ = 1 * p := by rw [← map_mul, inv_mul_cancel₀ hlc, map_one]
      _ = p := one_mul p
  have p5cs_polyMonic45_eq_of_assoc : ∀ {p q : Polynomial ℚ} (_hp : p ≠ 0) (hass : Associated p q),
      polyMonic45 p = polyMonic45 q := by
    clear p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro p q _hp hass
    rcases hass with ⟨u, rfl⟩
    rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨c, hc, hcu⟩
    have hc0 : c ≠ 0 := isUnit_iff_ne_zero.mp hc
    have hlc : (p * (u : Polynomial ℚ)).leadingCoeff = p.leadingCoeff * c := by
      rw [← hcu, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    dsimp only [polyMonic45]
    rw [hlc, ← hcu, mul_inv, map_mul]
    calc Polynomial.C p.leadingCoeff⁻¹ * p
        = (Polynomial.C p.leadingCoeff⁻¹ * p) * (Polynomial.C c⁻¹ * Polynomial.C c) := by
            rw [← map_mul, inv_mul_cancel₀ hc0, map_one, mul_one]
      _ = Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C c⁻¹ * (p * Polynomial.C c) := by ring
  have p5cs_polyMonic45_of_monic : ∀ {p : Polynomial ℚ} (hp : p.Monic),
      polyMonic45 p = p := by
    clear p5cs_polyMonic45_eq_of_assoc p5cs_polyMonic45_assoc p5cs_polyMonic45_monic
      p5cs_irred_polyF45 hE hD E D
    intro p hp
    dsimp only [polyMonic45]
    rw [hp.leadingCoeff, inv_one, map_one, one_mul]
  have p5cs_modByMonic_eq_self : ∀ {h a : Polynomial ℚ} (ha : a.Monic) (hdeg : h.degree < a.degree),
      h %ₘ a = h := by
    clear p5cs_polyMonic45_of_monic p5cs_polyMonic45_eq_of_assoc p5cs_polyMonic45_assoc
      p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro h a ha hdeg
    rw [← sub_eq_zero]
    apply Polynomial.eq_zero_of_dvd_of_degree_lt (p := a)
    · refine ⟨-(h /ₘ a), ?_⟩
      have hsum := Polynomial.modByMonic_add_div h a
      linear_combination hsum
    · calc (h %ₘ a - h).degree
          ≤ max (h %ₘ a).degree h.degree := Polynomial.degree_sub_le _ _
        _ < a.degree := max_lt (Polynomial.degree_modByMonic_lt h ha) hdeg
  have p5cs_isMumfordRed45_neg : ∀ {a b : Polynomial ℚ} (h : IsMumfordRed45 a b),
      IsMumfordRed45 a (-b) := by
    clear p5cs_modByMonic_eq_self p5cs_polyMonic45_of_monic p5cs_polyMonic45_eq_of_assoc
      p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro a b h
    refine ⟨h.1, h.2.1, ?_, ?_⟩
    · simpa [Polynomial.degree_neg] using h.2.2.1
    · simpa [neg_sq] using h.2.2.2
  have p5cs_kummerVec45_neg : ∀ (D : Polynomial ℚ × Polynomial ℚ),
      kummerVec45 (cantorNeg45 D) = kummerVec45 D := by
    clear p5cs_isMumfordRed45_neg p5cs_modByMonic_eq_self p5cs_polyMonic45_of_monic
      p5cs_polyMonic45_eq_of_assoc p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45
      hE hD E D
    intro D
    dsimp only [kummerVec45, cantorNeg45]
    split_ifs
    · rfl
    · rfl
    · simp only [Polynomial.coeff_neg, neg_sq]
  have p5cs_kummerBiquad45_symm : ∀ (i j : Fin 4) (k l : Fin 4 → ℚ),
      kummerBiquad45 i j l k = kummerBiquad45 i j k l := by
    clear p5cs_kummerVec45_neg p5cs_isMumfordRed45_neg p5cs_modByMonic_eq_self
      p5cs_polyMonic45_of_monic p5cs_polyMonic45_eq_of_assoc p5cs_polyMonic45_assoc
      p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro i j k l
    fin_cases i <;> fin_cases j <;>
      dsimp only [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM13_45, kummerM14_45,
        kummerM22_45, kummerM23_45, kummerM24_45, kummerM33_45, kummerM34_45, kummerM44_45] <;>
      ring
  have p5cs_kummerBiquad45_swap_idx : ∀ (i j : Fin 4) (k l : Fin 4 → ℚ),
      kummerBiquad45 j i k l = kummerBiquad45 i j k l := by
    clear p5cs_kummerBiquad45_symm p5cs_kummerVec45_neg p5cs_isMumfordRed45_neg
      p5cs_modByMonic_eq_self p5cs_polyMonic45_of_monic p5cs_polyMonic45_eq_of_assoc
      p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro i j k l
    fin_cases i <;> fin_cases j <;> rfl
  let p5cs_d : Polynomial ℚ × Polynomial ℚ → Polynomial ℚ × Polynomial ℚ → Polynomial ℚ :=
      fun D₁ D₂ =>
    EuclideanDomain.gcd (EuclideanDomain.gcd D₁.1 D₂.1) (D₁.2 + D₂.2)
  let p5cs_a3 : Polynomial ℚ × Polynomial ℚ → Polynomial ℚ × Polynomial ℚ → Polynomial ℚ :=
      fun D₁ D₂ =>
    polyMonic45 ((D₁.1 * D₂.1) / (p5cs_d D₁ D₂ * p5cs_d D₁ D₂))
  let p5cs_b3 : Polynomial ℚ × Polynomial ℚ → Polynomial ℚ × Polynomial ℚ → Polynomial ℚ :=
      fun D₁ D₂ =>
    let a₁ := D₁.1
    let b₁ := D₁.2
    let a₂ := D₂.1
    let b₂ := D₂.2
    let d₁ := EuclideanDomain.gcd a₁ a₂
    let e₁ := EuclideanDomain.gcdA a₁ a₂
    let e₂ := EuclideanDomain.gcdB a₁ a₂
    let d := EuclideanDomain.gcd d₁ (b₁ + b₂)
    let c₁ := EuclideanDomain.gcdA d₁ (b₁ + b₂)
    let c₂ := EuclideanDomain.gcdB d₁ (b₁ + b₂)
    let s₁ := c₁ * e₁
    let s₂ := c₁ * e₂
    let s₃ := c₂
    let a₃ := polyMonic45 ((a₁ * a₂) / (d * d))
    ((s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)) / d) %ₘ a₃
  have p5cs_cantorAdd45_eq : ∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ),
      cantorAdd45 D₁ D₂ =
      if (p5cs_a3 D₁ D₂).natDegree ≤ 2 then
      (p5cs_a3 D₁ D₂, p5cs_b3 D₁ D₂)
      else
      let a' := polyMonic45 ((curvePoly45 ℚ - (p5cs_b3 D₁ D₂) ^ 2) / p5cs_a3 D₁ D₂)
      let b' := (-(p5cs_b3 D₁ D₂)) %ₘ a'
      (a', b') := fun D₁ D₂ => rfl
  have p5cs_cantor_spec : ∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ) (h₁ : IsMumfordRed45 D₁.1 D₁.2)
      (h₂ : IsMumfordRed45 D₂.1 D₂.2),
      p5cs_d D₁ D₂ ≠ 0 ∧
      p5cs_d D₁ D₂ ∣ D₁.1 ∧
      p5cs_d D₁ D₂ ∣ D₂.1 ∧
      (p5cs_a3 D₁ D₂).Monic ∧
      Associated (p5cs_a3 D₁ D₂) ((D₁.1 / p5cs_d D₁ D₂) * (D₂.1 / p5cs_d D₁ D₂)) ∧
      (D₁.1 / p5cs_d D₁ D₂) ∣ (p5cs_b3 D₁ D₂ - D₁.2) ∧
      (D₂.1 / p5cs_d D₁ D₂) ∣ (p5cs_b3 D₁ D₂ - D₂.2) ∧
      p5cs_a3 D₁ D₂ ∣ (curvePoly45 ℚ - (p5cs_b3 D₁ D₂) ^ 2) ∧
      (p5cs_b3 D₁ D₂) %ₘ p5cs_a3 D₁ D₂ = p5cs_b3 D₁ D₂ := by
    clear p5cs_cantorAdd45_eq p5cs_kummerBiquad45_swap_idx p5cs_kummerBiquad45_symm
      p5cs_kummerVec45_neg p5cs_isMumfordRed45_neg p5cs_polyMonic45_of_monic
      p5cs_polyMonic45_eq_of_assoc p5cs_irred_polyF45 hE hD E D
    intro D₁ D₂ h₁ h₂
    set a₁ := D₁.1
    set b₁ := D₁.2
    set a₂ := D₂.1
    set b₂ := D₂.2
    set d₁ := EuclideanDomain.gcd a₁ a₂
    set e₁ := EuclideanDomain.gcdA a₁ a₂
    set e₂ := EuclideanDomain.gcdB a₁ a₂
    set d := EuclideanDomain.gcd d₁ (b₁ + b₂)
    set c₁ := EuclideanDomain.gcdA d₁ (b₁ + b₂)
    set c₂ := EuclideanDomain.gcdB d₁ (b₁ + b₂)
    set s₁ := c₁ * e₁
    set s₂ := c₁ * e₂
    set s₃ := c₂
    set a₃ := polyMonic45 ((a₁ * a₂) / (d * d))
    have hd_d1 : d ∣ d₁ := EuclideanDomain.gcd_dvd_left d₁ (b₁ + b₂)
    have hd_b : d ∣ b₁ + b₂ := EuclideanDomain.gcd_dvd_right d₁ (b₁ + b₂)
    have hd_a1 : d ∣ a₁ := dvd_trans hd_d1 (EuclideanDomain.gcd_dvd_left a₁ a₂)
    have hd_a2 : d ∣ a₂ := dvd_trans hd_d1 (EuclideanDomain.gcd_dvd_right a₁ a₂)
    have hd_ne : d ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at hd_a1; exact h₁.1.ne_zero hd_a1
    have hdd_ne : d * d ≠ 0 := mul_ne_zero hd_ne hd_ne
    have hdd_dvd : d * d ∣ a₁ * a₂ := mul_dvd_mul hd_a1 hd_a2
    have ha1_div : d * (a₁ / d) = a₁ := EuclideanDomain.mul_div_cancel' hd_ne hd_a1
    have ha2_div : d * (a₂ / d) = a₂ := EuclideanDomain.mul_div_cancel' hd_ne hd_a2
    have hprod_div : (a₁ * a₂) / (d * d) = (a₁ / d) * (a₂ / d) := by
      apply mul_left_cancel₀ hdd_ne
      rw [EuclideanDomain.mul_div_cancel' hdd_ne hdd_dvd]
      calc a₁ * a₂ = (d * (a₁ / d)) * (d * (a₂ / d)) := by rw [ha1_div, ha2_div]
        _ = d * d * ((a₁ / d) * (a₂ / d)) := by ring
    have hq_ne : (a₁ * a₂) / (d * d) ≠ 0 := by
      intro h0
      have hmul := EuclideanDomain.mul_div_cancel' hdd_ne hdd_dvd
      rw [h0, mul_zero] at hmul
      exact mul_ne_zero h₁.1.ne_zero h₂.1.ne_zero hmul.symm
    have ha3_monic : a₃.Monic := p5cs_polyMonic45_monic hq_ne
    have ha3_assoc : Associated a₃ ((a₁ / d) * (a₂ / d)) := by
      rw [← hprod_div]
      exact p5cs_polyMonic45_assoc hq_ne
    have ha1d_dvd_a3 : a₁ / d ∣ a₃ := dvd_trans (dvd_mul_right _ _) ha3_assoc.symm.dvd
    have ha2d_dvd_a3 : a₂ / d ∣ a₃ := dvd_trans (dvd_mul_left _ _) ha3_assoc.symm.dvd
    have hbez1 : d₁ = a₁ * e₁ + a₂ * e₂ := EuclideanDomain.gcd_eq_gcd_ab a₁ a₂
    have hbez2 : d = d₁ * c₁ + (b₁ + b₂) * c₂ := EuclideanDomain.gcd_eq_gcd_ab d₁ (b₁ + b₂)
    have hbez : s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂) = d := by
      dsimp only [s₁, s₂, s₃]
      linear_combination -(hbez2 + c₁ * hbez1)
    set N := s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)
    have hd_dvd_N : d ∣ N := by
      have hF1 : d ∣ curvePoly45 ℚ - b₁ ^ 2 := dvd_trans hd_a1 h₁.2.2.2
      have hbb : b₁ * b₂ + curvePoly45 ℚ = b₁ * (b₁ + b₂) + (curvePoly45 ℚ - b₁ ^ 2) := by ring
      have hd_bb : d ∣ b₁ * b₂ + curvePoly45 ℚ := by
        rw [hbb]
        exact dvd_add (dvd_mul_of_dvd_right hd_b b₁) hF1
      dsimp only [N]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_a1 s₁) b₂)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_a2 s₂) b₁))
        (dvd_mul_of_dvd_right hd_bb s₃)
    set h₀ := N / d
    have hdh0 : d * h₀ = N := EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_N
    have hdvd_h0_1 : a₁ / d ∣ h₀ - b₁ := by
      have h1 : d * (h₀ - b₁) = s₁ * a₁ * (b₂ - b₁) + s₃ * (curvePoly45 ℚ - b₁ ^ 2) := by
        calc d * (h₀ - b₁) = N - d * b₁ := by rw [mul_sub, hdh0]
          _ = N - (s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂)) * b₁ := by rw [hbez]
          _ = s₁ * a₁ * (b₂ - b₁) + s₃ * (curvePoly45 ℚ - b₁ ^ 2) := by dsimp only [N]; ring
      have ha1_dvd : a₁ ∣ d * (h₀ - b₁) := by
        rw [h1]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left a₁ s₁) _) (dvd_mul_of_dvd_right h₁.2.2.2
            s₃)
      rcases ha1_dvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hd_ne
      calc d * (h₀ - b₁) = a₁ * q := hq
        _ = d * (a₁ / d) * q := by rw [ha1_div]
        _ = d * ((a₁ / d) * q) := by ring
    have hdvd_h0_2 : a₂ / d ∣ h₀ - b₂ := by
      have h2 : d * (h₀ - b₂) = s₂ * a₂ * (b₁ - b₂) + s₃ * (curvePoly45 ℚ - b₂ ^ 2) := by
        calc d * (h₀ - b₂) = N - d * b₂ := by rw [mul_sub, hdh0]
          _ = N - (s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂)) * b₂ := by rw [hbez]
          _ = s₂ * a₂ * (b₁ - b₂) + s₃ * (curvePoly45 ℚ - b₂ ^ 2) := by dsimp only [N]; ring
      have ha2_dvd : a₂ ∣ d * (h₀ - b₂) := by
        rw [h2]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left a₂ s₂) _) (dvd_mul_of_dvd_right h₂.2.2.2
            s₃)
      rcases ha2_dvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hd_ne
      calc d * (h₀ - b₂) = a₂ * q := hq
        _ = d * (a₂ / d) * q := by rw [ha2_div]
        _ = d * ((a₂ / d) * q) := by ring
    have hdvd_h0_F : a₃ ∣ curvePoly45 ℚ - h₀ ^ 2 := by
      have ha12_dvd_prod : a₁ * a₂ ∣ d * (h₀ - b₁) * (d * (h₀ - b₂)) := by
        rcases hdvd_h0_1 with ⟨q₁, hq₁⟩
        rcases hdvd_h0_2 with ⟨q₂, hq₂⟩
        refine ⟨q₁ * q₂, ?_⟩
        calc d * (h₀ - b₁) * (d * (h₀ - b₂))
            = (d * (a₁ / d) * q₁) * (d * (a₂ / d) * q₂) := by rw [hq₁, hq₂]; ring
          _ = (a₁ * q₁) * (a₂ * q₂) := by rw [ha1_div, ha2_div]
          _ = a₁ * a₂ * (q₁ * q₂) := by ring
      have hid : d ^ 2 * (h₀ ^ 2 - curvePoly45 ℚ) =
          d * (h₀ - b₁) * (d * (h₀ - b₂)) +
          d * (s₁ * a₁ * (b₂ ^ 2 - curvePoly45 ℚ) + s₂ * a₂ * (b₁ ^ 2 - curvePoly45 ℚ)) := by
        have hterm : N * (b₁ + b₂) - d * (b₁ * b₂ + curvePoly45 ℚ) =
            s₁ * a₁ * (b₂ ^ 2 - curvePoly45 ℚ) + s₂ * a₂ * (b₁ ^ 2 - curvePoly45 ℚ) := by
          have hs3 : s₃ * (b₁ + b₂) = d - s₁ * a₁ - s₂ * a₂ := by linear_combination hbez
          calc N * (b₁ + b₂) - d * (b₁ * b₂ + curvePoly45 ℚ)
              = s₁ * a₁ * b₂ * (b₁ + b₂) + s₂ * a₂ * b₁ * (b₁ + b₂) +
                  (s₃ * (b₁ + b₂)) * (b₁ * b₂ + curvePoly45 ℚ) - d * (b₁ * b₂ + curvePoly45 ℚ) := by
                dsimp only [N]; ring
            _ = s₁ * a₁ * b₂ * (b₁ + b₂) + s₂ * a₂ * b₁ * (b₁ + b₂) +
                  (d - s₁ * a₁ - s₂ * a₂) * (b₁ * b₂ + curvePoly45 ℚ) - d * (b₁ * b₂ +
                    curvePoly45 ℚ) := by
                rw [hs3]
            _ = s₁ * a₁ * (b₂ ^ 2 - curvePoly45 ℚ) + s₂ * a₂ * (b₁ ^ 2 - curvePoly45 ℚ) := by ring
        calc d ^ 2 * (h₀ ^ 2 - curvePoly45 ℚ)
            = d * (h₀ - b₁) * (d * (h₀ - b₂)) +
                d * ((d * h₀) * (b₁ + b₂) - d * (b₁ * b₂ + curvePoly45 ℚ)) := by ring
          _ = d * (h₀ - b₁) * (d * (h₀ - b₂)) +
                d * (N * (b₁ + b₂) - d * (b₁ * b₂ + curvePoly45 ℚ)) := by rw [hdh0]
          _ = d * (h₀ - b₁) * (d * (h₀ - b₂)) +
                d * (s₁ * a₁ * (b₂ ^ 2 - curvePoly45 ℚ) + s₂ * a₂ * (b₁ ^ 2 - curvePoly45 ℚ)) := by
              rw [hterm]
      have ha12_dvd_rem : a₁ * a₂ ∣
          d * (s₁ * a₁ * (b₂ ^ 2 - curvePoly45 ℚ) + s₂ * a₂ * (b₁ ^ 2 - curvePoly45 ℚ)) := by
        have h1' : a₁ ∣ b₁ ^ 2 - curvePoly45 ℚ := by
          rcases h₁.2.2.2 with ⟨q, hq⟩; exact ⟨-q, by linear_combination -hq⟩
        have h2' : a₂ ∣ b₂ ^ 2 - curvePoly45 ℚ := by
          rcases h₂.2.2.2 with ⟨q, hq⟩; exact ⟨-q, by linear_combination -hq⟩
        apply dvd_mul_of_dvd_right
        apply dvd_add
        · rcases h2' with ⟨q, hq⟩; exact ⟨s₁ * q, by linear_combination s₁ * a₁ * hq⟩
        · rcases h1' with ⟨q, hq⟩; exact ⟨s₂ * q, by linear_combination s₂ * a₂ * hq⟩
      have ha12_dvd : a₁ * a₂ ∣ d * d * (curvePoly45 ℚ - h₀ ^ 2) := by
        have hsub := dvd_add ha12_dvd_prod ha12_dvd_rem
        rw [← hid] at hsub
        rcases hsub with ⟨q, hq⟩
        exact ⟨-q, by linear_combination -hq⟩
      have hq_dvd : (a₁ * a₂) / (d * d) ∣ curvePoly45 ℚ - h₀ ^ 2 := by
        rcases ha12_dvd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        apply mul_left_cancel₀ hdd_ne
        calc d * d * (curvePoly45 ℚ - h₀ ^ 2) = a₁ * a₂ * q := hq
          _ = d * d * ((a₁ * a₂) / (d * d)) * q := by
            rw [EuclideanDomain.mul_div_cancel' hdd_ne hdd_dvd]
          _ = d * d * ((a₁ * a₂) / (d * d) * q) := by ring
      exact dvd_trans (p5cs_polyMonic45_assoc hq_ne).dvd hq_dvd
    set b₃ := h₀ %ₘ a₃
    have hb3_diff : a₃ ∣ h₀ - b₃ := by
      refine ⟨h₀ /ₘ a₃, ?_⟩
      have hsum := Polynomial.modByMonic_add_div h₀ a₃
      linear_combination -hsum
    have hb3_1 : a₁ / d ∣ b₃ - b₁ := by
      have hdiff := dvd_sub hdvd_h0_1 (dvd_trans ha1d_dvd_a3 hb3_diff)
      convert hdiff using 1; ring
    have hb3_2 : a₂ / d ∣ b₃ - b₂ := by
      have hdiff := dvd_sub hdvd_h0_2 (dvd_trans ha2d_dvd_a3 hb3_diff)
      convert hdiff using 1; ring
    have hb3_F : a₃ ∣ curvePoly45 ℚ - b₃ ^ 2 := by
      have hsq : (curvePoly45 ℚ - b₃ ^ 2) - (curvePoly45 ℚ - h₀ ^ 2) = (h₀ - b₃) * (h₀ + b₃) := by
        ring
      have hdvd_sq : a₃ ∣ (curvePoly45 ℚ - b₃ ^ 2) - (curvePoly45 ℚ - h₀ ^ 2) := by
        rw [hsq]; exact dvd_mul_of_dvd_left hb3_diff _
      have hadd := dvd_add hdvd_sq hdvd_h0_F
      convert hadd using 1; ring
    have hb3_mod : b₃ %ₘ a₃ = b₃ :=
      p5cs_modByMonic_eq_self ha3_monic (Polynomial.degree_modByMonic_lt h₀ ha3_monic)
    exact ⟨hd_ne, hd_a1, hd_a2, ha3_monic, ha3_assoc, hb3_1, hb3_2, hb3_F, hb3_mod⟩
  have p5cs_cantor_b3_unique : ∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ) (h₁ : IsMumfordRed45 D₁.1
      D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2) (h : Polynomial ℚ) (hh1 : D₁.1 / p5cs_d D₁ D₂ ∣ h -
      D₁.2) (hh2 : D₂.1 / p5cs_d D₁ D₂ ∣ h - D₂.2) (hhF : p5cs_a3 D₁ D₂ ∣ curvePoly45 ℚ - h ^ 2),
      h %ₘ p5cs_a3 D₁ D₂ = p5cs_b3 D₁ D₂ := by
    clear p5cs_cantorAdd45_eq p5cs_kummerBiquad45_swap_idx p5cs_kummerBiquad45_symm
      p5cs_kummerVec45_neg p5cs_isMumfordRed45_neg p5cs_modByMonic_eq_self p5cs_polyMonic45_of_monic
      p5cs_polyMonic45_eq_of_assoc p5cs_polyMonic45_assoc p5cs_polyMonic45_monic hE hD E D
    intro D₁ D₂ h₁ h₂ h hh1 hh2 hhF
    have hspec := p5cs_cantor_spec D₁ D₂ h₁ h₂
    rcases hspec with ⟨hd_ne, hd_a1, hd_a2, ha3_monic, ha3_assoc, hb3_1, hb3_2, hb3_F, _⟩
    set d := p5cs_d D₁ D₂
    set a₃ := p5cs_a3 D₁ D₂
    set b₃ := p5cs_b3 D₁ D₂
    set h' := h %ₘ a₃
    have ha1d_dvd_a3 : D₁.1 / d ∣ a₃ := dvd_trans (dvd_mul_right _ _) ha3_assoc.symm.dvd
    have ha2d_dvd_a3 : D₂.1 / d ∣ a₃ := dvd_trans (dvd_mul_left _ _) ha3_assoc.symm.dvd
    have hh'_diff : a₃ ∣ h - h' := by
      refine ⟨h /ₘ a₃, ?_⟩
      have hsum := Polynomial.modByMonic_add_div h a₃
      linear_combination -hsum
    have hh'_1 : D₁.1 / d ∣ h' - D₁.2 := by
      have := dvd_sub hh1 (dvd_trans ha1d_dvd_a3 hh'_diff)
      convert this using 1; ring
    have hh'_2 : D₂.1 / d ∣ h' - D₂.2 := by
      have := dvd_sub hh2 (dvd_trans ha2d_dvd_a3 hh'_diff)
      convert this using 1; ring
    have hh'_F : a₃ ∣ curvePoly45 ℚ - h' ^ 2 := by
      have hsq : (curvePoly45 ℚ - h' ^ 2) - (curvePoly45 ℚ - h ^ 2) = (h - h') * (h + h') := by ring
      have hdvd_sq : a₃ ∣ (curvePoly45 ℚ - h' ^ 2) - (curvePoly45 ℚ - h ^ 2) := by
        rw [hsq]; exact dvd_mul_of_dvd_left hh'_diff _
      have := dvd_add hdvd_sq hhF
      convert this using 1; ring
    have ha3_dvd_prod : a₃ ∣ (h' - b₃) * (h' + b₃) := by
      have := dvd_sub hb3_F hh'_F
      convert this using 1; ring
    have hcop : IsCoprime a₃ (h' + b₃) := by
      set g0 := EuclideanDomain.gcd a₃ (h' + b₃)
      by_cases hgu : IsUnit g0
      · rcases hgu.exists_right_inv with ⟨u, hu⟩
        refine ⟨EuclideanDomain.gcdA a₃ (h' + b₃) * u, EuclideanDomain.gcdB a₃ (h' + b₃) * u, ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab a₃ (h' + b₃)
        calc EuclideanDomain.gcdA a₃ (h' + b₃) * u * a₃ +
              EuclideanDomain.gcdB a₃ (h' + b₃) * u * (h' + b₃)
            = (a₃ * EuclideanDomain.gcdA a₃ (h' + b₃) + (h' + b₃) * EuclideanDomain.gcdB a₃ (h' +
              b₃)) * u := by ring
          _ = g0 * u := by rw [← hbez]
          _ = 1 := hu
      · exfalso
        have hg0_ne : g0 ≠ 0 := by
          intro h0
          have hdvd : g0 ∣ a₃ := EuclideanDomain.gcd_dvd_left a₃ (h' + b₃)
          rw [h0, zero_dvd_iff] at hdvd
          exact ha3_monic.ne_zero hdvd
        rcases WfDvdMonoid.exists_irreducible_factor hgu hg0_ne with ⟨g, hg_irr, hg_dvd_g0⟩
        have hg_a3 : g ∣ a₃ := dvd_trans hg_dvd_g0 (EuclideanDomain.gcd_dvd_left _ _)
        have hg_sum : g ∣ h' + b₃ := dvd_trans hg_dvd_g0 (EuclideanDomain.gcd_dvd_right _ _)
        have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
        have hg_prod : g ∣ (D₁.1 / d) * (D₂.1 / d) := dvd_trans hg_a3 ha3_assoc.dvd
        have hdeg_f : (polyF45 ℚ).natDegree = 5 := by rw [polyF45]; compute_degree!
        have hcontra : ∀ (A B : Polynomial ℚ), IsMumfordRed45 A B → g ∣ A → g ∣ h' - B →
            g ∣ b₃ - B → False := by
          intro A B hAB hg_A hg_hB hg_bB
          have hg_diff : g ∣ h' - b₃ := by
            have := dvd_sub hg_hB hg_bB
            convert this using 1; ring
          have hg_2b3 : g ∣ Polynomial.C (2 : ℚ) * b₃ := by
            have := dvd_sub hg_sum hg_diff
            convert this using 1
            rw [show Polynomial.C (2 : ℚ) = 2 from rfl]; ring
          have hg_b3 : g ∣ b₃ := by
            rcases hg_2b3 with ⟨q, hq⟩
            refine ⟨Polynomial.C (1 / 2 : ℚ) * q, ?_⟩
            have hmul := congrArg (fun p : Polynomial ℚ => Polynomial.C (1 / 2 : ℚ) * p) hq
            calc b₃ = Polynomial.C (1 / 2 : ℚ) * (Polynomial.C (2 : ℚ) * b₃) := by
                  rw [← mul_assoc, ← map_mul]; norm_num
              _ = Polynomial.C (1 / 2 : ℚ) * (g * q) := hmul
              _ = g * (Polynomial.C (1 / 2 : ℚ) * q) := by ring
          have hg_B : g ∣ B := by
            have := dvd_sub hg_b3 hg_bB
            convert this using 1; ring
          have hg_F : g ∣ curvePoly45 ℚ := by
            have h1 := dvd_trans hg_A hAB.2.2.2
            have h2 : g ∣ B ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hg_B B
            have := dvd_add h1 h2
            convert this using 1; ring
          have hg_f : g ∣ polyF45 ℚ := by
            rcases hg_F with ⟨q, hq⟩
            refine ⟨Polynomial.C (1 / 5 : ℚ) * q, ?_⟩
            have h5 : curvePoly45 ℚ = Polynomial.C 5 * polyF45 ℚ := rfl
            have hmul := congrArg (fun p : Polynomial ℚ => Polynomial.C (1 / 5 : ℚ) * p) hq
            rw [h5] at hmul
            calc polyF45 ℚ = Polynomial.C (1 / 5 : ℚ) * (Polynomial.C 5 * polyF45 ℚ) := by
                  rw [← mul_assoc, ← map_mul]; norm_num
              _ = Polynomial.C (1 / 5 : ℚ) * (g * q) := hmul
              _ = g * (Polynomial.C (1 / 5 : ℚ) * q) := by ring
          rcases hg_f with ⟨r, hr⟩
          rcases p5cs_irred_polyF45.isUnit_or_isUnit hr with hgu' | hru
          · exact hg_irr.1 hgu'
          · have hr_ne : r ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hr
              rw [hr, Polynomial.natDegree_zero] at hdeg_f; omega
            have hg_ne : g ≠ 0 := hg_irr.ne_zero
            have hg_deg : g.natDegree = 5 := by
              have hd := congrArg Polynomial.natDegree hr
              rw [hdeg_f, Polynomial.natDegree_mul hg_ne hr_ne,
                Polynomial.natDegree_eq_zero_of_isUnit hru] at hd
              omega
            have hgle : g.natDegree ≤ A.natDegree :=
                Polynomial.natDegree_le_of_dvd hg_A hAB.1.ne_zero
            have hAle : A.natDegree ≤ 2 := hAB.2.1
            omega
        rcases hg_prime.dvd_or_dvd hg_prod with hg1 | hg2
        · have hg_a1 : g ∣ D₁.1 := by
            have ha1d : D₁.1 / d ∣ D₁.1 := ⟨d, by rw [mul_comm,
                EuclideanDomain.mul_div_cancel' hd_ne hd_a1]⟩
            exact dvd_trans hg1 ha1d
          exact hcontra D₁.1 D₁.2 h₁ hg_a1 (dvd_trans hg1 hh'_1) (dvd_trans hg1 hb3_1)
        · have hg_a2 : g ∣ D₂.1 := by
            have ha2d : D₂.1 / d ∣ D₂.1 := ⟨d, by rw [mul_comm,
                EuclideanDomain.mul_div_cancel' hd_ne hd_a2]⟩
            exact dvd_trans hg2 ha2d
          exact hcontra D₂.1 D₂.2 h₂ hg_a2 (dvd_trans hg2 hh'_2) (dvd_trans hg2 hb3_2)
    have ha3_dvd_diff : a₃ ∣ h' - b₃ := hcop.dvd_of_dvd_mul_right ha3_dvd_prod
    rw [← sub_eq_zero]
    apply Polynomial.eq_zero_of_dvd_of_degree_lt ha3_dvd_diff
    calc (h' - b₃).degree
        ≤ max h'.degree b₃.degree := Polynomial.degree_sub_le _ _
      _ < a₃.degree := max_lt (Polynomial.degree_modByMonic_lt h ha3_monic)
            (Polynomial.degree_modByMonic_lt _ ha3_monic)
  have p5cs_cantorAdd45_comm : ∀ (D E : Polynomial ℚ × Polynomial ℚ) (hD : IsMumfordRed45 D.1 D.2)
      (hE : IsMumfordRed45 E.1 E.2),
      cantorAdd45 D E = cantorAdd45 E D := by
    clear p5cs_kummerBiquad45_swap_idx p5cs_kummerBiquad45_symm p5cs_kummerVec45_neg
      p5cs_isMumfordRed45_neg p5cs_modByMonic_eq_self p5cs_polyMonic45_of_monic
      p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro D E hD hE
    have hd_assoc : Associated (p5cs_d D E) (p5cs_d E D) := by
      apply associated_of_dvd_dvd
      · apply EuclideanDomain.dvd_gcd
        · exact EuclideanDomain.dvd_gcd
            (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
            (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
        · rw [add_comm]; exact EuclideanDomain.gcd_dvd_right _ _
      · apply EuclideanDomain.dvd_gcd
        · exact EuclideanDomain.dvd_gcd
            (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
            (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
        · rw [add_comm]; exact EuclideanDomain.gcd_dvd_right _ _
    have hspecDE := p5cs_cantor_spec D E hD hE
    have hspecED := p5cs_cantor_spec E D hE hD
    have ha3_eq : p5cs_a3 D E = p5cs_a3 E D := by
      have hq_assoc : Associated ((D.1 * E.1) / (p5cs_d D E * p5cs_d D E))
          ((E.1 * D.1) / (p5cs_d E D * p5cs_d E D)) := by
        rcases hd_assoc with ⟨u, hu⟩
        have hdd1 : p5cs_d D E * p5cs_d D E ∣ D.1 * E.1 := mul_dvd_mul hspecDE.2.1 hspecDE.2.2.1
        have hdd2 : p5cs_d E D * p5cs_d E D ∣ E.1 * D.1 := mul_dvd_mul hspecED.2.1 hspecED.2.2.1
        have hdd1_ne : p5cs_d D E * p5cs_d D E ≠ 0 := mul_ne_zero hspecDE.1 hspecDE.1
        have hdd2_ne : p5cs_d E D * p5cs_d E D ≠ 0 := mul_ne_zero hspecED.1 hspecED.1
        refine ⟨(u * u)⁻¹, ?_⟩
        apply mul_left_cancel₀ hdd2_ne
        rw [EuclideanDomain.mul_div_cancel' hdd2_ne hdd2, mul_comm E.1 D.1]
        have h1 := EuclideanDomain.mul_div_cancel' hdd1_ne hdd1
        have hu2 : p5cs_d E D * p5cs_d E D * (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) =
            p5cs_d D E * p5cs_d D E := by
          rw [← hu]
          calc p5cs_d D E * (u : Polynomial ℚ) * (p5cs_d D E * (u : Polynomial ℚ)) *
                (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)
              = p5cs_d D E * p5cs_d D E * (((u * u : (Polynomial ℚ)ˣ) : Polynomial ℚ) *
                  (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) := by
                simp only [Units.val_mul]; ring
            _ = p5cs_d D E * p5cs_d D E * 1 := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            _ = p5cs_d D E * p5cs_d D E := mul_one _
        calc p5cs_d E D * p5cs_d E D * ((D.1 * E.1) / (p5cs_d D E * p5cs_d D E) *
              (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ))
            = (p5cs_d E D * p5cs_d E D * (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) *
                ((D.1 * E.1) / (p5cs_d D E * p5cs_d D E)) := by ring
          _ = p5cs_d D E * p5cs_d D E * ((D.1 * E.1) / (p5cs_d D E * p5cs_d D E)) := by rw [hu2]
          _ = D.1 * E.1 := h1
      have hq_ne : (D.1 * E.1) / (p5cs_d D E * p5cs_d D E) ≠ 0 := by
        intro h0
        have hmul := EuclideanDomain.mul_div_cancel' (mul_ne_zero hspecDE.1 hspecDE.1)
          (mul_dvd_mul hspecDE.2.1 hspecDE.2.2.1)
        rw [h0, mul_zero] at hmul
        exact mul_ne_zero hD.1.ne_zero hE.1.ne_zero hmul.symm
      exact p5cs_polyMonic45_eq_of_assoc hq_ne hq_assoc
    have hb3_eq : p5cs_b3 D E = p5cs_b3 E D := by
      have hdiv_assoc : ∀ A : Polynomial ℚ, p5cs_d D E ∣ A → p5cs_d E D ∣ A →
          Associated (A / p5cs_d D E) (A / p5cs_d E D) := by
        intro A hA1 hA2
        rcases hd_assoc with ⟨u, hu⟩
        refine ⟨u⁻¹, ?_⟩
        apply mul_left_cancel₀ hspecED.1
        rw [EuclideanDomain.mul_div_cancel' hspecED.1 hA2]
        have h1 := EuclideanDomain.mul_div_cancel' hspecDE.1 hA1
        calc p5cs_d E D * (A / p5cs_d D E * ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ))
            = p5cs_d D E * ((u : Polynomial ℚ) * ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) *
                (A / p5cs_d D E) := by rw [← hu]; ring
          _ = p5cs_d D E * 1 * (A / p5cs_d D E) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = A := by rw [mul_one]; exact h1
      have h1 := hdiv_assoc D.1 hspecDE.2.1 hspecED.2.2.1
      have h2 := hdiv_assoc E.1 hspecDE.2.2.1 hspecED.2.1
      have huniq := p5cs_cantor_b3_unique D E hD hE (p5cs_b3 E D)
        (dvd_trans h1.dvd hspecED.2.2.2.2.2.2.1)
        (dvd_trans h2.dvd hspecED.2.2.2.2.2.1)
        (by rw [ha3_eq]; exact hspecED.2.2.2.2.2.2.2.1)
      rw [ha3_eq, hspecED.2.2.2.2.2.2.2.2] at huniq
      exact huniq.symm
    rw [p5cs_cantorAdd45_eq, p5cs_cantorAdd45_eq, ha3_eq, hb3_eq]
  have p5cs_cantorAdd45_neg : ∀ (D E : Polynomial ℚ × Polynomial ℚ) (hD : IsMumfordRed45 D.1 D.2)
      (hE : IsMumfordRed45 E.1 E.2),
      cantorAdd45 (cantorNeg45 D) (cantorNeg45 E) = cantorNeg45 (cantorAdd45 D E) := by
    clear p5cs_cantorAdd45_comm p5cs_kummerBiquad45_swap_idx p5cs_kummerBiquad45_symm
      p5cs_kummerVec45_neg p5cs_modByMonic_eq_self p5cs_polyMonic45_of_monic p5cs_polyMonic45_assoc
      p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro D E hD hE
    have hDn : IsMumfordRed45 (cantorNeg45 D).1 (cantorNeg45 D).2 := p5cs_isMumfordRed45_neg hD
    have hEn : IsMumfordRed45 (cantorNeg45 E).1 (cantorNeg45 E).2 := p5cs_isMumfordRed45_neg hE
    have hd_assoc : Associated (p5cs_d (cantorNeg45 D) (cantorNeg45 E)) (p5cs_d D E) := by
      apply associated_of_dvd_dvd
      · apply EuclideanDomain.dvd_gcd
        · exact EuclideanDomain.gcd_dvd_left _ _
        · have h := EuclideanDomain.gcd_dvd_right (EuclideanDomain.gcd D.1 E.1) (-D.2 + -E.2)
          have heq : D.2 + E.2 = -(-D.2 + -E.2) := by ring
          rw [heq]; exact dvd_neg.mpr h
      · apply EuclideanDomain.dvd_gcd
        · exact EuclideanDomain.gcd_dvd_left _ _
        · have h := EuclideanDomain.gcd_dvd_right (EuclideanDomain.gcd D.1 E.1) (D.2 + E.2)
          have heq : -D.2 + -E.2 = -(D.2 + E.2) := by ring
          change p5cs_d D E ∣ -D.2 + -E.2
          rw [heq]; exact dvd_neg.mpr h
    have hspecN := p5cs_cantor_spec (cantorNeg45 D) (cantorNeg45 E) hDn hEn
    have hspec := p5cs_cantor_spec D E hD hE
    have ha3_eq : p5cs_a3 (cantorNeg45 D) (cantorNeg45 E) = p5cs_a3 D E := by
      rcases hd_assoc with ⟨u, hu⟩
      have hdd1 := mul_dvd_mul hspecN.2.1 hspecN.2.2.1
      have hdd2 := mul_dvd_mul hspec.2.1 hspec.2.2.1
      have hdd1_ne : p5cs_d (cantorNeg45 D) (cantorNeg45 E) *
          p5cs_d (cantorNeg45 D) (cantorNeg45 E) ≠ 0 :=
        mul_ne_zero hspecN.1 hspecN.1
      have hdd2_ne : p5cs_d D E * p5cs_d D E ≠ 0 := mul_ne_zero hspec.1 hspec.1
      have hq_assoc : Associated (((cantorNeg45 D).1 * (cantorNeg45 E).1) /
            (p5cs_d (cantorNeg45 D) (cantorNeg45 E) * p5cs_d (cantorNeg45 D) (cantorNeg45 E)))
          ((D.1 * E.1) / (p5cs_d D E * p5cs_d D E)) := by
        refine ⟨(u * u)⁻¹, ?_⟩
        apply mul_left_cancel₀ hdd2_ne
        rw [EuclideanDomain.mul_div_cancel' hdd2_ne hdd2]
        have h1 := EuclideanDomain.mul_div_cancel' hdd1_ne hdd1
        have hu2 : p5cs_d D E * p5cs_d D E * (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) =
            p5cs_d (cantorNeg45 D) (cantorNeg45 E) * p5cs_d (cantorNeg45 D) (cantorNeg45 E) := by
          rw [← hu]
          calc p5cs_d (cantorNeg45 D) (cantorNeg45 E) * (u : Polynomial ℚ) *
                (p5cs_d (cantorNeg45 D) (cantorNeg45 E) * (u : Polynomial ℚ)) *
                (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)
              = p5cs_d (cantorNeg45 D) (cantorNeg45 E) * p5cs_d (cantorNeg45 D) (cantorNeg45 E) *
                  (((u * u : (Polynomial ℚ)ˣ) : Polynomial ℚ) *
                  (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) := by
                simp only [Units.val_mul]; ring
            _ = p5cs_d (cantorNeg45 D) (cantorNeg45 E) * p5cs_d (cantorNeg45 D) (cantorNeg45 E) *
              1 := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            _ = _ := mul_one _
        calc p5cs_d D E * p5cs_d D E *
              (((cantorNeg45 D).1 * (cantorNeg45 E).1) /
                (p5cs_d (cantorNeg45 D) (cantorNeg45 E) * p5cs_d (cantorNeg45 D) (cantorNeg45 E)) *
                (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ))
            = (p5cs_d D E * p5cs_d D E * (((u * u)⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) *
                (((cantorNeg45 D).1 * (cantorNeg45 E).1) /
                  (p5cs_d (cantorNeg45 D) (cantorNeg45 E) *
                    p5cs_d (cantorNeg45 D) (cantorNeg45 E))) := by ring
          _ = (cantorNeg45 D).1 * (cantorNeg45 E).1 := by rw [hu2]; exact h1
          _ = D.1 * E.1 := rfl
      have hq_ne : ((cantorNeg45 D).1 * (cantorNeg45 E).1) /
          (p5cs_d (cantorNeg45 D) (cantorNeg45 E) * p5cs_d (cantorNeg45 D) (cantorNeg45 E)) ≠ 0 :=
            by
        intro h0
        have hmul := EuclideanDomain.mul_div_cancel' hdd1_ne hdd1
        rw [h0, mul_zero] at hmul
        exact mul_ne_zero hDn.1.ne_zero hEn.1.ne_zero hmul.symm
      exact p5cs_polyMonic45_eq_of_assoc hq_ne hq_assoc
    have hb3_eq : p5cs_b3 (cantorNeg45 D) (cantorNeg45 E) = -p5cs_b3 D E := by
      have hdiv_assoc : ∀ A : Polynomial ℚ, p5cs_d (cantorNeg45 D) (cantorNeg45 E) ∣ A →
          p5cs_d D E ∣ A →
          Associated (A / p5cs_d (cantorNeg45 D) (cantorNeg45 E)) (A / p5cs_d D E) := by
        intro A hA1 hA2
        rcases hd_assoc with ⟨u, hu⟩
        refine ⟨u⁻¹, ?_⟩
        apply mul_left_cancel₀ hspec.1
        rw [EuclideanDomain.mul_div_cancel' hspec.1 hA2]
        have h1 := EuclideanDomain.mul_div_cancel' hspecN.1 hA1
        calc p5cs_d D E * (A / p5cs_d (cantorNeg45 D) (cantorNeg45 E) *
              ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ))
            = p5cs_d (cantorNeg45 D) (cantorNeg45 E) *
                ((u : Polynomial ℚ) * ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) *
                (A / p5cs_d (cantorNeg45 D) (cantorNeg45 E)) := by rw [← hu]; ring
          _ = p5cs_d (cantorNeg45 D) (cantorNeg45 E) * 1 *
                (A / p5cs_d (cantorNeg45 D) (cantorNeg45 E)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = A := by rw [mul_one]; exact h1
      have h1 := hdiv_assoc D.1 hspecN.2.1 hspec.2.1
      have h2 := hdiv_assoc E.1 hspecN.2.2.1 hspec.2.2.1
      have huniq := p5cs_cantor_b3_unique (cantorNeg45 D) (cantorNeg45 E) hDn hEn (-p5cs_b3 D E)
        (by
          have h' : D.1 / p5cs_d D E ∣ -p5cs_b3 D E - -D.2 := by
            have := dvd_neg.mpr hspec.2.2.2.2.2.1
            convert this using 1; ring
          exact dvd_trans h1.dvd h')
        (by
          have h' : E.1 / p5cs_d D E ∣ -p5cs_b3 D E - -E.2 := by
            have := dvd_neg.mpr hspec.2.2.2.2.2.2.1
            convert this using 1; ring
          exact dvd_trans h2.dvd h')
        (by rw [ha3_eq, neg_sq]; exact hspec.2.2.2.2.2.2.2.1)
      rw [ha3_eq, Polynomial.neg_modByMonic, hspec.2.2.2.2.2.2.2.2] at huniq
      exact huniq.symm
    rw [p5cs_cantorAdd45_eq, p5cs_cantorAdd45_eq, ha3_eq, hb3_eq]
    split_ifs
    · rfl
    · dsimp only [cantorNeg45]
      rw [neg_sq, Polynomial.neg_modByMonic]
  have p5cs_cantorAdd45_neg_self : ∀ (D : Polynomial ℚ × Polynomial ℚ) (hD : IsMumfordRed45 D.1
      D.2),
      cantorAdd45 D (cantorNeg45 D) = cantorZero45 := by
    clear p5cs_cantorAdd45_neg p5cs_cantorAdd45_comm p5cs_cantor_b3_unique
      p5cs_kummerBiquad45_swap_idx p5cs_kummerBiquad45_symm p5cs_kummerVec45_neg
      p5cs_modByMonic_eq_self p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD
      E D
    intro D hD
    have hd_assoc : Associated (p5cs_d D (cantorNeg45 D)) D.1 := by
      apply associated_of_dvd_dvd
      · exact dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
      · apply EuclideanDomain.dvd_gcd
        · exact EuclideanDomain.dvd_gcd dvd_rfl dvd_rfl
        · change D.1 ∣ D.2 + -D.2; simp
    have hspec := p5cs_cantor_spec D (cantorNeg45 D) hD (p5cs_isMumfordRed45_neg hD)
    have ha3_eq : p5cs_a3 D (cantorNeg45 D) = 1 := by
      rcases hd_assoc with ⟨u, hu⟩
      have hdd := mul_dvd_mul hspec.2.1 hspec.2.2.1
      have hdd_ne : p5cs_d D (cantorNeg45 D) * p5cs_d D (cantorNeg45 D) ≠ 0 :=
        mul_ne_zero hspec.1 hspec.1
      have hdiv_eq : (D.1 * (cantorNeg45 D).1) / (p5cs_d D (cantorNeg45 D) *
          p5cs_d D (cantorNeg45 D)) =
          ((u * u : (Polynomial ℚ)ˣ) : Polynomial ℚ) := by
        apply mul_left_cancel₀ hdd_ne
        rw [EuclideanDomain.mul_div_cancel' hdd_ne hdd]
        change D.1 * D.1 = _
        rw [← hu]; simp only [Units.val_mul]; ring
      have hu_assoc : Associated (((u * u : (Polynomial ℚ)ˣ) : Polynomial ℚ)) (1 : Polynomial ℚ) :=
          by
        refine ⟨(u * u)⁻¹, ?_⟩
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      dsimp only [p5cs_a3]
      rw [hdiv_eq, p5cs_polyMonic45_eq_of_assoc (u * u).ne_zero hu_assoc,
        p5cs_polyMonic45_of_monic Polynomial.monic_one]
    have hb3_eq : p5cs_b3 D (cantorNeg45 D) = 0 := by
      have h := hspec.2.2.2.2.2.2.2.2
      rw [ha3_eq, Polynomial.modByMonic_one] at h
      exact h.symm
    rw [p5cs_cantorAdd45_eq, ha3_eq, hb3_eq]
    simp [cantorZero45]
  have p5cs_kummerQuartic45_eq_zero : ∀ (D : Polynomial ℚ × Polynomial ℚ) (hD : IsMumfordRed45 D.1
      D.2),
      kummerQuartic45 (kummerVec45 D) = 0 := by
    clear p5cs_cantorAdd45_neg_self p5cs_cantorAdd45_neg p5cs_cantorAdd45_comm p5cs_cantor_b3_unique
      p5cs_cantor_spec p5cs_cantorAdd45_eq p5cs_b3 p5cs_a3 p5cs_d p5cs_kummerBiquad45_swap_idx
      p5cs_kummerBiquad45_symm p5cs_kummerVec45_neg p5cs_isMumfordRed45_neg p5cs_modByMonic_eq_self
      p5cs_polyMonic45_of_monic p5cs_polyMonic45_eq_of_assoc p5cs_polyMonic45_assoc
      p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro D hD
    by_cases hd0 : D.1.natDegree = 0
    · simp [kummerVec45, hd0, kummerQuartic45]
    · by_cases hd1 : D.1.natDegree = 1
      · dsimp only [kummerVec45]
        rw [if_neg hd0, if_pos hd1]
        dsimp only [kummerQuartic45]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      · have hd2 : D.1.natDegree = 2 := by have := hD.2.1; omega
        set a := D.1
        set b := D.2
        set s₁ : ℚ := -a.coeff 1
        set s₂ : ℚ := a.coeff 0
        set b₁ : ℚ := b.coeff 1
        set b₀ : ℚ := b.coeff 0
        have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
          have ha2 : a.coeff 2 = 1 := by rw [← hd2]; exact hD.1.coeff_natDegree
          ext n
          rcases lt_or_ge n 3 with hn | hn
          · interval_cases n
            · simp [s₂]
            · simp [s₁]
            · simp [ha2]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
              show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
        have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
          have ha_deg : a.degree = (2 : ℕ) := by
            rw [Polynomial.degree_eq_natDegree hD.1.ne_zero, hd2]
          have hb_lt2 : b.degree < (2 : ℕ) := ha_deg ▸ hD.2.2.1
          have hb_cz := (Polynomial.degree_lt_iff_coeff_zero b 2).mp hb_lt2
          ext n
          rcases lt_or_ge n 2 with hn | hn
          · interval_cases n
            · simp [b₀]
            · simp [b₁]
          · rw [hb_cz n hn]
            simp [Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ n by omega, show n ≠ 0 by omega]
        set A₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
        set A₀ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
        set q_poly : Polynomial ℚ :=
          Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C (5 * s₁) * Polynomial.X ^ 2 +
          Polynomial.C (5 * s₁ ^ 2 - 5 * s₂ - 25) * Polynomial.X +
          Polynomial.C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)
        set R₁ : ℚ := A₁ - s₁ * b₁ ^ 2 - 2 * b₁ * b₀
        set R₀ : ℚ := A₀ + s₂ * b₁ ^ 2 - b₀ ^ 2
        have hF_rem : curvePoly45 ℚ - b ^ 2 - a * q_poly =
            Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
          rw [ha_eq, hb_eq]
          simp only [curvePoly45, polyF45, q_poly, R₁, R₀, A₁, A₀,
            Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
            Polynomial.C_pow, map_ofNat]
          ring
        have hrem_zero : Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ = 0 := by
          have hdvd : a ∣ Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
            rw [← hF_rem]
            exact dvd_sub hD.2.2.2 (dvd_mul_right a q_poly)
          have hdeg_lt : (Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀).degree < a.degree := by
            have ha_deg : a.degree = (2 : ℕ) := by
              rw [Polynomial.degree_eq_natDegree hD.1.ne_zero, hd2]
            rw [ha_deg, Polynomial.degree_lt_iff_coeff_zero]
            intro n hn
            simp [Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ n by omega, show n ≠ 0 by omega]
          exact Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
        have hR1_zero : R₁ = 0 := by
          have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) hrem_zero
          simpa using h
        have hR0_zero : R₀ = 0 := by
          have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) hrem_zero
          simpa using h
        have hkvec : kummerVec45 D = ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)] := by
          dsimp only [kummerVec45]; rw [if_neg hd0, if_neg hd1]
        rw [hkvec]
        have h_id : kummerQuartic45 ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)] =
            R₁ ^ 2 + 4 * b₁ * b₀ * R₁ - 4 * b₁ ^ 2 * R₀ := by
          dsimp only [kummerQuartic45, R₁, R₀, A₁, A₀]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        rw [h_id, hR1_zero, hR0_zero]
        ring
  have p5cs_eq_zero_of_deg0 : ∀ (D : Polynomial ℚ × Polynomial ℚ) (hD : IsMumfordRed45 D.1 D.2) (hd0
      : D.1.natDegree = 0),
      D = cantorZero45 := by
    clear p5cs_kummerQuartic45_eq_zero p5cs_cantorAdd45_neg_self p5cs_cantorAdd45_neg
      p5cs_cantorAdd45_comm p5cs_cantor_b3_unique p5cs_cantor_spec p5cs_cantorAdd45_eq p5cs_b3
      p5cs_a3 p5cs_d p5cs_kummerBiquad45_swap_idx p5cs_kummerBiquad45_symm p5cs_kummerVec45_neg
      p5cs_isMumfordRed45_neg p5cs_modByMonic_eq_self p5cs_polyMonic45_of_monic
      p5cs_polyMonic45_eq_of_assoc p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45
      hE hD E D
    intro D hD hd0
    have ha1 : D.1 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hD.1 hd0
    have hb0 : D.2 = 0 := by
      have hlt := hD.2.2.1
      rw [ha1, Polynomial.degree_one] at hlt
      by_contra hbne
      rw [Polynomial.degree_eq_natDegree hbne] at hlt
      simp at hlt
    exact Prod.ext ha1 hb0
  have p5cs_cantorAdd45_zero_left : ∀ (E : Polynomial ℚ × Polynomial ℚ) (hE : IsMumfordRed45 E.1
      E.2),
      cantorAdd45 cantorZero45 E = E := by
    clear p5cs_eq_zero_of_deg0 p5cs_kummerQuartic45_eq_zero p5cs_cantorAdd45_neg_self
      p5cs_cantorAdd45_neg p5cs_cantorAdd45_comm p5cs_kummerBiquad45_swap_idx
      p5cs_kummerBiquad45_symm p5cs_kummerVec45_neg p5cs_isMumfordRed45_neg p5cs_polyMonic45_assoc
      p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro E hE
    have hZ : IsMumfordRed45 cantorZero45.1 cantorZero45.2 := by
      refine ⟨Polynomial.monic_one, by simp [cantorZero45], ?_, ?_⟩
      · simp [cantorZero45]
      · simp [cantorZero45]
    have hspec := p5cs_cantor_spec cantorZero45 E hZ hE
    have hd_unit : IsUnit (p5cs_d cantorZero45 E) := isUnit_of_dvd_one hspec.2.1
    have ha3_eq : p5cs_a3 cantorZero45 E = E.1 := by
      have hdd_unit : IsUnit (p5cs_d cantorZero45 E * p5cs_d cantorZero45 E) := hd_unit.mul hd_unit
      have hdiv_assoc : Associated ((cantorZero45.1 * E.1) / (p5cs_d cantorZero45 E *
          p5cs_d cantorZero45 E)) E.1 := by
        refine ⟨hdd_unit.unit, ?_⟩
        rw [mul_comm, IsUnit.unit_spec,
          EuclideanDomain.mul_div_cancel' hdd_unit.ne_zero (mul_dvd_mul hspec.2.1 hspec.2.2.1)]
        exact one_mul E.1
      have hq_ne : (cantorZero45.1 * E.1) / (p5cs_d cantorZero45 E * p5cs_d cantorZero45 E) ≠ 0 :=
          by
        intro h0
        rcases hdiv_assoc with ⟨u, hu⟩
        rw [h0, zero_mul] at hu
        exact hE.1.ne_zero hu.symm
      dsimp only [p5cs_a3]
      rw [p5cs_polyMonic45_eq_of_assoc hq_ne hdiv_assoc, p5cs_polyMonic45_of_monic hE.1]
    have hb3_eq : p5cs_b3 cantorZero45 E = E.2 := by
      have h1d : cantorZero45.1 / p5cs_d cantorZero45 E ∣ E.2 - cantorZero45.2 := by
        have hu : IsUnit (cantorZero45.1 / p5cs_d cantorZero45 E) := by
          refine IsUnit.of_mul_eq_one (p5cs_d cantorZero45 E) ?_
          rw [mul_comm]
          exact EuclideanDomain.mul_div_cancel' hd_unit.ne_zero hspec.2.1
        exact hu.dvd
      have h2d : E.1 / p5cs_d cantorZero45 E ∣ E.2 - E.2 := by simp
      have hF : p5cs_a3 cantorZero45 E ∣ curvePoly45 ℚ - E.2 ^ 2 := by
        rw [ha3_eq]; exact hE.2.2.2
      have huniq := p5cs_cantor_b3_unique cantorZero45 E hZ hE E.2 h1d h2d hF
      rw [ha3_eq, p5cs_modByMonic_eq_self hE.1 hE.2.2.1] at huniq
      exact huniq.symm
    rw [p5cs_cantorAdd45_eq, ha3_eq, hb3_eq, if_pos hE.2.1]
  have p5cs_biquad_zero_left : ∀ (E : Polynomial ℚ × Polynomial ℚ) (hE : IsMumfordRed45 E.1 E.2),
      ∃ lam : ℚ, lam ≠ 0 ∧
      ∀ i j : Fin 4,
      kummerBiquad45 i j (kummerVec45 cantorZero45) (kummerVec45 E) =
      lam * (if i = j then
      kummerVec45 (cantorAdd45 cantorZero45 E) i *
      kummerVec45 (cantorAdd45 cantorZero45 (cantorNeg45 E)) i
      else
      kummerVec45 (cantorAdd45 cantorZero45 E) i *
      kummerVec45 (cantorAdd45 cantorZero45 (cantorNeg45 E)) j +
      kummerVec45 (cantorAdd45 cantorZero45 E) j *
      kummerVec45 (cantorAdd45 cantorZero45 (cantorNeg45 E)) i) := by
    clear p5cs_eq_zero_of_deg0 p5cs_kummerQuartic45_eq_zero p5cs_cantorAdd45_neg_self
      p5cs_cantorAdd45_neg p5cs_cantorAdd45_comm p5cs_cantor_b3_unique p5cs_cantor_spec
      p5cs_cantorAdd45_eq p5cs_b3 p5cs_a3 p5cs_d p5cs_kummerBiquad45_swap_idx
      p5cs_kummerBiquad45_symm p5cs_modByMonic_eq_self p5cs_polyMonic45_of_monic
      p5cs_polyMonic45_eq_of_assoc p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45
      hE hD E D
    intro E hE
    refine ⟨1, one_ne_zero, fun i j => ?_⟩
    rw [p5cs_cantorAdd45_zero_left E hE,
      p5cs_cantorAdd45_zero_left (cantorNeg45 E) (p5cs_isMumfordRed45_neg hE),
      p5cs_kummerVec45_neg]
    have hz : kummerVec45 cantorZero45 = ![0, 0, 0, 1] := by simp [kummerVec45, cantorZero45]
    rw [hz]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      dsimp only [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM13_45, kummerM14_45,
        kummerM22_45, kummerM23_45, kummerM24_45, kummerM33_45, kummerM34_45, kummerM44_45] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq,
          ↓reduceIte] <;>
      ring
  have p5cs_dup_deg_le_one : ∀ (D : Polynomial ℚ × Polynomial ℚ) (hD : IsMumfordRed45 D.1 D.2) (hdeg
      : D.1.natDegree ≤ 1),
      ∃ lam2 : ℚ, lam2 ≠ 0 ∧
      kummerDup45 (kummerVec45 D) = fun i => lam2 * kummerVec45 (cantorAdd45 D D) i := by
    clear p5cs_biquad_zero_left p5cs_kummerQuartic45_eq_zero p5cs_cantorAdd45_neg_self
      p5cs_cantorAdd45_neg p5cs_cantorAdd45_comm p5cs_kummerBiquad45_swap_idx
      p5cs_kummerBiquad45_symm p5cs_kummerVec45_neg p5cs_isMumfordRed45_neg p5cs_polyMonic45_assoc
      p5cs_polyMonic45_monic hE hD E D
    intro D hD hdeg
    by_cases hd0 : D.1.natDegree = 0
    · have hDz : D = cantorZero45 := p5cs_eq_zero_of_deg0 D hD hd0
      rw [hDz, p5cs_cantorAdd45_zero_left cantorZero45 (hDz ▸ hD)]
      refine ⟨1, one_ne_zero, ?_⟩
      funext i
      have hz : kummerVec45 cantorZero45 = ![0, 0, 0, 1] := by simp [kummerVec45, cantorZero45]
      rw [hz]
      fin_cases i <;>
        dsimp only [kummerDup45, kummerBiquad45, kummerM14_45, kummerM24_45, kummerM34_45,
          kummerM44_45] <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num
    · have hd1 : D.1.natDegree = 1 := by omega
      set a := D.1
      set b := D.2
      set u : ℚ := -a.coeff 0
      set y₀ : ℚ := b.coeff 0
      set F_u : ℚ := (curvePoly45 ℚ).eval u
      set F_u' : ℚ := (curvePoly45 ℚ).derivative.eval u
      have ha : a = Polynomial.X - Polynomial.C u := by
        rw [Polynomial.Monic.eq_X_add_C hD.1 hd1]
        simp only [u, map_neg, sub_neg_eq_add]
      have hb : b = Polynomial.C y₀ := by
        have ha_deg : a.degree = (1 : ℕ) := by rw [ha, Polynomial.degree_X_sub_C]; rfl
        have hlt : b.degree < (1 : ℕ) := ha_deg ▸ hD.2.2.1
        by_cases hb0 : b = 0
        · simp [hb0, y₀]
        · rw [Polynomial.degree_eq_natDegree hb0] at hlt
          have hnat : b.natDegree < 1 := WithBot.coe_lt_coe.mp hlt
          exact Polynomial.eq_C_of_natDegree_le_zero (by omega)
      have hy0 : y₀ ^ 2 = F_u := by
        rcases hD.2.2.2 with ⟨q, hq⟩
        have hev := congrArg (Polynomial.eval u) hq
        rw [ha, hb] at hev
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, sub_self, zero_mul] at hev
        change F_u - y₀ ^ 2 = 0 at hev
        linarith only [hev]
      have hdeg_f : (polyF45 ℚ).natDegree = 5 := by rw [polyF45]; compute_degree!
      have hf_ne : polyF45 ℚ ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_f; omega
      have hFu_val : F_u = 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) := by
        dsimp only [F_u, curvePoly45, polyF45]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      have hFu : F_u ≠ 0 := by
        intro hFu0
        have hroot : (polyF45 ℚ).IsRoot u := by
          rw [Polynomial.IsRoot.def]
          have h5 : 5 * (polyF45 ℚ).eval u = F_u := by
            dsimp only [F_u, curvePoly45]; simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
          linarith only [h5, hFu0]
        rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨r, hr⟩
        have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hf_ne hr
        rcases p5cs_irred_polyF45.isUnit_or_isUnit hr with hxu | hru
        · have := Polynomial.natDegree_eq_zero_of_isUnit hxu
          rw [Polynomial.natDegree_X_sub_C] at this; omega
        · have hd := congrArg Polynomial.natDegree hr
          rw [hdeg_f, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u) hr_ne,
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hru] at hd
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
          norm_num; ring
        dsimp only [F_u']; rw [hderiv]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      let H : Polynomial ℚ :=
        Polynomial.C y₀ + Polynomial.C (F_u' / (2 * y₀)) * (Polynomial.X - Polynomial.C u)
      have ha_div_Hb : a ∣ H - b :=
        ⟨Polynomial.C (F_u' / (2 * y₀)), by dsimp only [H]; rw [ha, hb]; ring⟩
      have haa_monic : (a * a).Monic := hD.1.mul hD.1
      have haa_deg : (a * a).natDegree = 2 := by
        rw [Polynomial.natDegree_mul hD.1.ne_zero hD.1.ne_zero, hd1]
      have hH_deg : H.degree < (a * a).degree := by
        have hH_le : H.degree ≤ (1 : ℕ) := by
          dsimp only [H]
          refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
          · exact le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (by norm_num))
          · refine le_trans (Polynomial.degree_mul_le _ _) ?_
            calc (Polynomial.C (F_u' / (2 * y₀))).degree + (Polynomial.X - Polynomial.C u).degree
                ≤ (0 : ℕ) + (1 : ℕ) :=
                  add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_sub_C]; rfl)
              _ = (1 : ℕ) := rfl
        rw [Polynomial.degree_eq_natDegree haa_monic.ne_zero, haa_deg]
        exact lt_of_le_of_lt hH_le (WithBot.coe_lt_coe.mpr (by norm_num))
      have hc2 : 2 * y₀ * (F_u' / (2 * y₀)) = F_u' := mul_div_cancel₀ F_u' h2y0
      have hc3 : (F_u' / (2 * y₀)) ^ 2 = F_u' ^ 2 / (4 * F_u) := by rw [div_pow, mul_pow, hy0]; ring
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
                dsimp only [H]; simp only [map_mul, map_pow, map_ofNat]; ring
            _ = _ := by rw [hy0, hc2, hc3]
        have hpoly : curvePoly45 ℚ - (Polynomial.C F_u + Polynomial.C F_u' * (Polynomial.X -
            Polynomial.C u)) =
            (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u) *
              (Polynomial.C 5 * (Polynomial.X ^ 3 + Polynomial.C (2 * u) * Polynomial.X ^ 2 +
                Polynomial.C (3 * u ^ 2 - 5) * Polynomial.X + Polynomial.C (4 * u ^ 3 -
                  10 * u))) := by
          rw [hFu_val, hFud_val]
          simp only [curvePoly45, polyF45, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
        rw [ha, hH2]; dsimp only [Q₁]; linear_combination hpoly
      have hspec := p5cs_cantor_spec D D hD hD
      have hd_unit : IsUnit (p5cs_d D D) := by
        have hd_b2 : p5cs_d D D ∣ b + b := EuclideanDomain.gcd_dvd_right _ _
        have hb2_eq : b + b = Polynomial.C (2 * y₀) := by rw [hb, map_mul, map_ofNat]; ring
        rw [hb2_eq] at hd_b2
        exact isUnit_of_dvd_unit hd_b2 (Polynomial.isUnit_iff.mpr ⟨2 * y₀,
            isUnit_iff_ne_zero.mpr h2y0, rfl⟩)
      have ha3_eq : p5cs_a3 D D = a * a := by
        have hdd_unit := hd_unit.mul hd_unit
        have hdiv_assoc : Associated ((a * a) / (p5cs_d D D * p5cs_d D D)) (a * a) := by
          refine ⟨hdd_unit.unit, ?_⟩
          rw [mul_comm, IsUnit.unit_spec]
          exact EuclideanDomain.mul_div_cancel' hdd_unit.ne_zero (mul_dvd_mul hspec.2.1 hspec.2.2.1)
        have hq_ne : (a * a) / (p5cs_d D D * p5cs_d D D) ≠ 0 := by
          intro h0; rcases hdiv_assoc with ⟨u, hu⟩; rw [h0, zero_mul] at hu
          exact haa_monic.ne_zero hu.symm
        dsimp only [p5cs_a3]
        rw [p5cs_polyMonic45_eq_of_assoc hq_ne hdiv_assoc, p5cs_polyMonic45_of_monic haa_monic]
      have hb3_eq : p5cs_b3 D D = H := by
        have ha_div_d : a / p5cs_d D D ∣ H - b := by
          have hda : a / p5cs_d D D ∣ a := ⟨p5cs_d D D, by
            rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.1).symm⟩
          exact dvd_trans hda ha_div_Hb
        have huniq := p5cs_cantor_b3_unique D D hD hD H ha_div_d ha_div_d (ha3_eq ▸ haa_dvd)
        rw [ha3_eq, p5cs_modByMonic_eq_self haa_monic hH_deg] at huniq
        exact huniq.symm
      have hadd_eq : cantorAdd45 D D = (a * a, H) := by
        rw [p5cs_cantorAdd45_eq, ha3_eq, hb3_eq, if_pos (by omega)]
      have haa_eq : a * a = Polynomial.X ^ 2 - Polynomial.C (2 * u) * Polynomial.X +
          Polynomial.C (u ^ 2) := by
        rw [ha]; simp only [map_mul, map_pow, map_ofNat]; ring
      have H_eq : H = Polynomial.C (F_u' / (2 * y₀)) * Polynomial.X +
          Polynomial.C (y₀ - u * (F_u' / (2 * y₀))) := by
        dsimp only [H]; simp only [map_sub, map_mul]; ring
      have haa_c1 : (a * a).coeff 1 = -(2 * u) := by
        rw [haa_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
      have haa_c0 : (a * a).coeff 0 = u ^ 2 := by
        rw [haa_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
      have H_c1 : H.coeff 1 = F_u' / (2 * y₀) := by rw [H_eq]; simp
      have hkD : kummerVec45 D = ![0, 1, u, 5 * u ^ 2] := by
        dsimp only [kummerVec45]; rw [if_neg hd0, if_pos hd1]
      have hk2D : kummerVec45 (cantorAdd45 D D) =
          ![1, 2 * u, u ^ 2, (F_u' / (2 * y₀)) ^ 2 - 5 * (2 * u) * ((2 * u) ^ 2 - u ^ 2 - 5)] := by
        rw [hadd_eq]
        simp only [kummerVec45, haa_deg, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          haa_c1, haa_c0, H_c1, neg_neg]
      refine ⟨100 * F_u, mul_ne_zero (by norm_num) hFu, ?_⟩
      funext i
      rw [hkD, hk2D]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl | rfl
      · dsimp only [kummerDup45, kummerBiquad45, kummerM14_45]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hFu_val]; ring
      · dsimp only [kummerDup45, kummerBiquad45, kummerM24_45]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hFu_val]; ring
      · dsimp only [kummerDup45, kummerBiquad45, kummerM34_45]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hFu_val]; ring
      · dsimp only [kummerDup45, kummerBiquad45, kummerM44_45]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hc3]
        have hcancel : (100 * F_u) *
            (F_u' ^ 2 / (4 * F_u) - 5 * (2 * u) * ((2 * u) ^ 2 - u ^ 2 - 5)) =
            25 * F_u' ^ 2 - 1000 * F_u * u * (3 * u ^ 2 - 5) := by
          field_simp [hFu]; ring
        rw [hcancel, hFu_val, hFud_val]; ring
  have p5cs_biquad_diag : ∀ (D E : Polynomial ℚ × Polynomial ℚ) (hD : IsMumfordRed45 D.1 D.2) (hdup
      : ∃ lam2 : ℚ, lam2 ≠ 0 ∧
      kummerDup45 (kummerVec45 D) = fun i => lam2 * kummerVec45 (cantorAdd45 D D) i) (hEeq : E =
        D ∨ E = cantorNeg45 D),
      ∃ lam : ℚ, lam ≠ 0 ∧
      ∀ i j : Fin 4,
      kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
      lam * (if i = j then
      kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
      else
      kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
      kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i) := by
    clear p5cs_dup_deg_le_one p5cs_biquad_zero_left p5cs_cantorAdd45_zero_left p5cs_eq_zero_of_deg0
      p5cs_cantorAdd45_neg p5cs_cantorAdd45_comm p5cs_cantor_b3_unique p5cs_cantor_spec
      p5cs_cantorAdd45_eq p5cs_b3 p5cs_a3 p5cs_d p5cs_kummerBiquad45_symm p5cs_isMumfordRed45_neg
      p5cs_modByMonic_eq_self p5cs_polyMonic45_of_monic p5cs_polyMonic45_eq_of_assoc
      p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E D
    intro D E hD hdup hEeq
    rcases hdup with ⟨lam2, hlam2_ne, hdup_eq⟩
    have hK : kummerQuartic45 (kummerVec45 D) = 0 := p5cs_kummerQuartic45_eq_zero D hD
    have hz : kummerVec45 cantorZero45 = ![0, 0, 0, 1] := by simp [kummerVec45, cantorZero45]
    have hdiag_core : ∀ i j : Fin 4,
        kummerBiquad45 i j (kummerVec45 D) (kummerVec45 D) =
          lam2 * (if i = j then
              kummerVec45 (cantorAdd45 D D) i * (![0, 0, 0, 1] : Fin 4 → ℚ) i
            else
              kummerVec45 (cantorAdd45 D D) i * (![0, 0, 0, 1] : Fin 4 → ℚ) j +
              kummerVec45 (cantorAdd45 D D) j * (![0, 0, 0, 1] : Fin 4 → ℚ) i) := by
      intro i j
      have hdup_i : ∀ t : Fin 4, kummerBiquad45 t 3 (kummerVec45 D) (kummerVec45 D) =
          lam2 * kummerVec45 (cantorAdd45 D D) t := fun t => congrFun hdup_eq t
      have h00 : kummerM11_45 (kummerVec45 D) (kummerVec45 D) = 0 := by
        dsimp only [kummerM11_45]; ring
      have h01 : kummerM12_45 (kummerVec45 D) (kummerVec45 D) = 0 := by
        dsimp only [kummerM12_45]; ring
      have h02 : kummerM13_45 (kummerVec45 D) (kummerVec45 D) = -2 *
          kummerQuartic45 (kummerVec45 D) := by
        dsimp only [kummerM13_45, kummerQuartic45]; ring
      have h11 : kummerM22_45 (kummerVec45 D) (kummerVec45 D) = 2 *
          kummerQuartic45 (kummerVec45 D) := by
        dsimp only [kummerM22_45, kummerQuartic45]; ring
      have h12 : kummerM23_45 (kummerVec45 D) (kummerVec45 D) = 0 := by
        dsimp only [kummerM23_45]; ring
      have h22 : kummerM33_45 (kummerVec45 D) (kummerVec45 D) = 0 := by
        dsimp only [kummerM33_45]; ring
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
        simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
      · dsimp only [kummerBiquad45]; rw [h00]; ring
      · dsimp only [kummerBiquad45]; rw [h01]; ring
      · dsimp only [kummerBiquad45]; rw [h02, hK]; ring
      · simpa using hdup_i 0
      · dsimp only [kummerBiquad45]; rw [h01]; ring
      · dsimp only [kummerBiquad45]; rw [h11, hK]; ring
      · dsimp only [kummerBiquad45]; rw [h12]; ring
      · simpa using hdup_i 1
      · dsimp only [kummerBiquad45]; rw [h02, hK]; ring
      · dsimp only [kummerBiquad45]; rw [h12]; ring
      · dsimp only [kummerBiquad45]; rw [h22]; ring
      · simpa using hdup_i 2
      · rw [p5cs_kummerBiquad45_swap_idx]; simpa using hdup_i 0
      · rw [p5cs_kummerBiquad45_swap_idx]; simpa using hdup_i 1
      · rw [p5cs_kummerBiquad45_swap_idx]; simpa using hdup_i 2
      · simpa using hdup_i 3
    refine ⟨lam2, hlam2_ne, fun i j => ?_⟩
    rcases hEeq with hEq | hEq
    · rw [hEq, p5cs_cantorAdd45_neg_self D hD, hz]
      exact hdiag_core i j
    · have hnn : cantorNeg45 (cantorNeg45 D) = D := by
        dsimp only [cantorNeg45]; exact Prod.ext rfl (neg_neg D.2)
      rw [hEq, p5cs_kummerVec45_neg, p5cs_cantorAdd45_neg_self D hD, hnn, hz]
      rw [hdiag_core i j]
      split_ifs <;> ring
  have p5cs_biquad_deg1_deg1 : ∀ (D E : Polynomial ℚ × Polynomial ℚ) (hD : IsMumfordRed45 D.1 D.2)
      (hE : IsMumfordRed45 E.1 E.2) (hdegD : D.1.natDegree = 1) (hdegE : E.1.natDegree = 1),
      ∃ lam : ℚ, lam ≠ 0 ∧
      ∀ i j : Fin 4,
      kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E) =
      lam * (if i = j then
      kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i
      else
      kummerVec45 (cantorAdd45 D E) i * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) j +
      kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i) := by
    clear p5cs_biquad_zero_left p5cs_cantorAdd45_zero_left p5cs_eq_zero_of_deg0
      p5cs_kummerQuartic45_eq_zero p5cs_cantorAdd45_neg_self p5cs_cantorAdd45_neg
      p5cs_cantorAdd45_comm p5cs_kummerBiquad45_swap_idx p5cs_kummerBiquad45_symm
      p5cs_kummerVec45_neg p5cs_polyMonic45_assoc p5cs_polyMonic45_monic p5cs_irred_polyF45 hE hD E
      D
    intro D E hD hE hdegD hdegE
    set u₁ : ℚ := -D.1.coeff 0
    set y₁ : ℚ := D.2.coeff 0
    set u₂ : ℚ := -E.1.coeff 0
    set y₂ : ℚ := E.2.coeff 0
    have ha₁ : D.1 = Polynomial.X - Polynomial.C u₁ := by
      rw [Polynomial.Monic.eq_X_add_C hD.1 hdegD]; simp [u₁]
    have ha₂ : E.1 = Polynomial.X - Polynomial.C u₂ := by
      rw [Polynomial.Monic.eq_X_add_C hE.1 hdegE]; simp [u₂]
    have hb₁ : D.2 = Polynomial.C y₁ := by
      have ha_deg : D.1.degree = (1 : ℕ) := by rw [ha₁, Polynomial.degree_X_sub_C]; rfl
      have hlt : D.2.degree < (1 : ℕ) := ha_deg ▸ hD.2.2.1
      by_cases h0 : D.2 = 0
      · simp [h0, y₁]
      · rw [Polynomial.degree_eq_natDegree h0] at hlt
        have hnat : D.2.natDegree < 1 := WithBot.coe_lt_coe.mp hlt
        exact Polynomial.eq_C_of_natDegree_le_zero (by omega)
    have hb₂ : E.2 = Polynomial.C y₂ := by
      have ha_deg : E.1.degree = (1 : ℕ) := by rw [ha₂, Polynomial.degree_X_sub_C]; rfl
      have hlt : E.2.degree < (1 : ℕ) := ha_deg ▸ hE.2.2.1
      by_cases h0 : E.2 = 0
      · simp [h0, y₂]
      · rw [Polynomial.degree_eq_natDegree h0] at hlt
        have hnat : E.2.natDegree < 1 := WithBot.coe_lt_coe.mp hlt
        exact Polynomial.eq_C_of_natDegree_le_zero (by omega)
    have hy₁ : y₁ ^ 2 = (curvePoly45 ℚ).eval u₁ := by
      rcases hD.2.2.2 with ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval u₁) hq
      rw [ha₁, hb₁] at hev
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, sub_self, zero_mul] at hev
      linarith only [hev]
    have hy₂ : y₂ ^ 2 = (curvePoly45 ℚ).eval u₂ := by
      rcases hE.2.2.2 with ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval u₂) hq
      rw [ha₂, hb₂] at hev
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, sub_self, zero_mul] at hev
      linarith only [hev]
    by_cases hu : u₁ = u₂
    · have hysq : y₂ ^ 2 = y₁ ^ 2 := by rw [hy₂, ← hu, ← hy₁]
      have hcases : y₂ = y₁ ∨ y₂ = -y₁ := sq_eq_sq_iff_eq_or_eq_neg.mp hysq
      have hEeq : E = D ∨ E = cantorNeg45 D := by
        rcases hcases with hy | hy
        · left; exact Prod.ext (by rw [ha₂, ← hu, ← ha₁]) (by rw [hb₂, hy, ← hb₁])
        · right; dsimp only [cantorNeg45]; exact Prod.ext (by rw [ha₂, ← hu, ← ha₁]) (by rw [hb₂,
            hy, map_neg, ← hb₁])
      exact p5cs_biquad_diag D E hD (p5cs_dup_deg_le_one D hD (by omega)) hEeq
    · have hd : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu
      set A := D.1 * E.1
      set H_p : Polynomial ℚ :=
        Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X +
        Polynomial.C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))
      set H_m : Polynomial ℚ :=
        Polynomial.C ((y₁ + y₂) / (u₁ - u₂)) * Polynomial.X +
        Polynomial.C ((-u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))
      have hA_monic : A.Monic := hD.1.mul hE.1
      have hA_deg : A.natDegree = 2 := by
        rw [Polynomial.natDegree_mul hD.1.ne_zero hE.1.ne_zero, hdegD, hdegE]
      have hA_degree : A.degree = ((2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hA_monic.ne_zero, hA_deg]
      have hdeg_lin : ∀ α β : ℚ,
          (Polynomial.C α * Polynomial.X + Polynomial.C β).degree < ((2 : ℕ) : WithBot ℕ) := by
        intro α β
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            Polynomial.coeff_C]
        simp [show 1 ≠ m by omega, show m ≠ 0 by omega]
      have hHp_deg : H_p.degree < A.degree := hA_degree ▸ hdeg_lin _ _
      have hHm_deg : H_m.degree < A.degree := hA_degree ▸ hdeg_lin _ _
      have hHp_u1 : H_p.eval u₁ = y₁ := by
        dsimp only [H_p]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        field_simp [hd]; ring
      have hHp_u2 : H_p.eval u₂ = y₂ := by
        dsimp only [H_p]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        field_simp [hd]; ring
      have hHm_u1 : H_m.eval u₁ = y₁ := by
        dsimp only [H_m]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        field_simp [hd]; ring
      have hHm_u2 : H_m.eval u₂ = -y₂ := by
        dsimp only [H_m]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        field_simp [hd]; ring
      have hdvd_1p : D.1 ∣ H_p - D.2 := by
        rw [ha₁, hb₁, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, hHp_u1, sub_self]
      have hdvd_2p : E.1 ∣ H_p - E.2 := by
        rw [ha₂, hb₂, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, hHp_u2, sub_self]
      have hdvd_1m : D.1 ∣ H_m - D.2 := by
        rw [ha₁, hb₁, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, hHm_u1, sub_self]
      have hdvd_2m : E.1 ∣ H_m - (-E.2) := by
        rw [ha₂, hb₂, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_neg, Polynomial.eval_C, hHm_u2, sub_self]
      have hcop : IsCoprime D.1 E.1 := by
        refine ⟨-Polynomial.C (u₁ - u₂)⁻¹, Polynomial.C (u₁ - u₂)⁻¹, ?_⟩
        rw [ha₁, ha₂]
        calc (-Polynomial.C (u₁ - u₂)⁻¹) * (Polynomial.X - Polynomial.C u₁) +
              Polynomial.C (u₁ - u₂)⁻¹ * (Polynomial.X - Polynomial.C u₂)
            = Polynomial.C (u₁ - u₂)⁻¹ * Polynomial.C (u₁ - u₂) := by rw [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]
      have hdvd_Ap : A ∣ curvePoly45 ℚ - H_p ^ 2 := by
        apply hcop.mul_dvd
        · rw [ha₁, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, hHp_u1, hy₁, sub_self]
        · rw [ha₂, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, hHp_u2, hy₂, sub_self]
      have hdvd_Am : A ∣ curvePoly45 ℚ - H_m ^ 2 := by
        apply hcop.mul_dvd
        · rw [ha₁, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, hHm_u1, hy₁, sub_self]
        · rw [ha₂, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, hHm_u2, neg_sq, hy₂, sub_self]
      have hadd_p : cantorAdd45 D E = (A, H_p) := by
        have hspec := p5cs_cantor_spec D E hD hE
        have hd_unit : IsUnit (p5cs_d D E) := hcop.isUnit_of_dvd' hspec.2.1 hspec.2.2.1
        have hdd_unit := hd_unit.mul hd_unit
        have ha3_eq : p5cs_a3 D E = A := by
          have hdiv_assoc : Associated (A / (p5cs_d D E * p5cs_d D E)) A := by
            refine ⟨hdd_unit.unit, ?_⟩
            rw [mul_comm, IsUnit.unit_spec]
            exact EuclideanDomain.mul_div_cancel' hdd_unit.ne_zero (mul_dvd_mul hspec.2.1
                hspec.2.2.1)
          have hq_ne : A / (p5cs_d D E * p5cs_d D E) ≠ 0 := by
            intro h0; rcases hdiv_assoc with ⟨u, hu⟩; rw [h0, zero_mul] at hu
            exact hA_monic.ne_zero hu.symm
          dsimp only [p5cs_a3]
          rw [p5cs_polyMonic45_eq_of_assoc hq_ne hdiv_assoc, p5cs_polyMonic45_of_monic hA_monic]
        have hb3_eq : p5cs_b3 D E = H_p := by
          have h1d : D.1 / p5cs_d D E ∣ H_p - D.2 := dvd_trans
            ⟨p5cs_d D E,
              by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.1).symm⟩
            hdvd_1p
          have h2d : E.1 / p5cs_d D E ∣ H_p - E.2 := dvd_trans
            ⟨p5cs_d D E,
              by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.2.1).symm⟩
            hdvd_2p
          have huniq := p5cs_cantor_b3_unique D E hD hE H_p h1d h2d (ha3_eq ▸ hdvd_Ap)
          rw [ha3_eq, p5cs_modByMonic_eq_self hA_monic hHp_deg] at huniq
          exact huniq.symm
        rw [p5cs_cantorAdd45_eq, ha3_eq, hb3_eq, if_pos (by omega)]
      have hadd_m : cantorAdd45 D (cantorNeg45 E) = (A, H_m) := by
        have hEn := p5cs_isMumfordRed45_neg hE
        have hspec := p5cs_cantor_spec D (cantorNeg45 E) hD hEn
        have hd_unit : IsUnit (p5cs_d D (cantorNeg45 E)) :=
            hcop.isUnit_of_dvd' hspec.2.1 hspec.2.2.1
        have hdd_unit := hd_unit.mul hd_unit
        have ha3_eq : p5cs_a3 D (cantorNeg45 E) = A := by
          have hdiv_assoc : Associated (A / (p5cs_d D (cantorNeg45 E) *
              p5cs_d D (cantorNeg45 E))) A := by
            refine ⟨hdd_unit.unit, ?_⟩
            rw [mul_comm, IsUnit.unit_spec]
            exact EuclideanDomain.mul_div_cancel' hdd_unit.ne_zero (mul_dvd_mul hspec.2.1
                hspec.2.2.1)
          have hq_ne : A / (p5cs_d D (cantorNeg45 E) * p5cs_d D (cantorNeg45 E)) ≠ 0 := by
            intro h0; rcases hdiv_assoc with ⟨u, hu⟩; rw [h0, zero_mul] at hu
            exact hA_monic.ne_zero hu.symm
          change polyMonic45 (A / (p5cs_d D (cantorNeg45 E) * p5cs_d D (cantorNeg45 E))) = A
          rw [p5cs_polyMonic45_eq_of_assoc hq_ne hdiv_assoc, p5cs_polyMonic45_of_monic hA_monic]
        have hb3_eq : p5cs_b3 D (cantorNeg45 E) = H_m := by
          have h1d : D.1 / p5cs_d D (cantorNeg45 E) ∣ H_m - D.2 := dvd_trans
            ⟨p5cs_d D (cantorNeg45 E),
              by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.1).symm⟩
            hdvd_1m
          have h2d : (cantorNeg45 E).1 / p5cs_d D (cantorNeg45 E) ∣ H_m - (cantorNeg45 E).2 :=
              dvd_trans
            ⟨p5cs_d D (cantorNeg45 E),
              by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.2.1).symm⟩
            hdvd_2m
          have huniq :=
              p5cs_cantor_b3_unique D (cantorNeg45 E) hD hEn H_m h1d h2d (ha3_eq ▸ hdvd_Am)
          rw [ha3_eq, p5cs_modByMonic_eq_self hA_monic hHm_deg] at huniq
          exact huniq.symm
        rw [p5cs_cantorAdd45_eq, ha3_eq, hb3_eq, if_pos (by omega)]
      have hA_eq : A = Polynomial.X ^ 2 - Polynomial.C (u₁ + u₂) * Polynomial.X +
          Polynomial.C (u₁ * u₂) := by
        dsimp only [A]; rw [ha₁, ha₂]; simp only [map_add, map_mul]; ring
      have hA_c1 : A.coeff 1 = -(u₁ + u₂) := by rw [hA_eq]; simp
      have hA_c0 : A.coeff 0 = u₁ * u₂ := by rw [hA_eq]; simp
      have hHp_c1 : H_p.coeff 1 = (y₁ - y₂) / (u₁ - u₂) := by dsimp only [H_p]; simp
      have hHm_c1 : H_m.coeff 1 = (y₁ + y₂) / (u₁ - u₂) := by dsimp only [H_m]; simp
      let s₁ : ℚ := u₁ + u₂
      let s₂ : ℚ := u₁ * u₂
      let c : ℚ := 5 * s₁ * (s₁ ^ 2 - s₂ - 5)
      let z₃ : ℚ := ((y₁ - y₂) / (u₁ - u₂)) ^ 2 - c
      let w₃ : ℚ := ((y₁ + y₂) / (u₁ - u₂)) ^ 2 - c
      have hx_vec : kummerVec45 D = ![0, 1, u₁, 5 * u₁ ^ 2] := by
        simp only [kummerVec45, hdegD, one_ne_zero, ↓reduceIte]; rfl
      have hy_vec : kummerVec45 E = ![0, 1, u₂, 5 * u₂ ^ 2] := by
        simp only [kummerVec45, hdegE, one_ne_zero, ↓reduceIte]; rfl
      have hz_vec : kummerVec45 (cantorAdd45 D E) = ![1, s₁, s₂, z₃] := by
        rw [hadd_p]
        simp only [kummerVec45, hA_deg, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          hA_c1, hA_c0, hHp_c1, neg_neg]; rfl
      have hw_vec : kummerVec45 (cantorAdd45 D (cantorNeg45 E)) = ![1, s₁, s₂, w₃] := by
        rw [hadd_m]
        simp only [kummerVec45, hA_deg, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          hA_c1, hA_c0, hHm_c1, neg_neg]; rfl
      have hy₁' : y₁ ^ 2 = 5 * (u₁ ^ 5 - 5 * u₁ ^ 3 + 4 * u₁ + 5) := by
        rw [hy₁]; simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      have hy₂' : y₂ ^ 2 = 5 * (u₂ ^ 5 - 5 * u₂ ^ 3 + 4 * u₂ + 5) := by
        rw [hy₂]; simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      let B03 : ℚ := 5 * (u₁ ^ 3 * u₂ ^ 2 + u₁ ^ 2 * u₂ ^ 3 - 5 * u₁ ^ 2 * u₂ -
        5 * u₁ * u₂ ^ 2 + 4 * u₁ + 4 * u₂ + 10)
      let B33 : ℚ := 25 * (u₁ ^ 4 * u₂ ^ 4 + 10 * u₁ ^ 3 * u₂ ^ 3 - 16 * u₁ ^ 3 * u₂ -
        20 * u₁ ^ 3 + u₁ ^ 2 * u₂ ^ 2 - 40 * u₁ ^ 2 * u₂ - 16 * u₁ * u₂ ^ 3 -
        40 * u₁ * u₂ ^ 2 + 40 * u₁ * u₂ + 100 * u₁ - 20 * u₂ ^ 3 + 100 * u₂ + 16)
      have hsum_z3w3 : (u₁ - u₂) ^ 2 * (z₃ + w₃) = 2 * B03 := by
        have hstep : (u₁ - u₂) ^ 2 * (z₃ + w₃) = 2 * (y₁ ^ 2 + y₂ ^ 2) - 2 * (u₁ - u₂) ^ 2 * c := by
          dsimp only [z₃, w₃]; field_simp [hd]; ring
        rw [hstep, hy₁', hy₂']
        dsimp only [B03, c, s₁, s₂]; ring
      have hprod_z3w3 : (u₁ - u₂) ^ 2 * (z₃ * w₃) = B33 := by
        have hstep : (u₁ - u₂) ^ 4 * (z₃ * w₃) =
            (y₁ ^ 2 - y₂ ^ 2) ^ 2 - 2 * (u₁ - u₂) ^ 2 * c * (y₁ ^ 2 + y₂ ^ 2) +
              (u₁ - u₂) ^ 4 * c ^ 2 := by
          dsimp only [z₃, w₃]; field_simp [hd]; ring
        rw [hy₁', hy₂'] at hstep
        have hstep2 : (u₁ - u₂) ^ 4 * (z₃ * w₃) = (u₁ - u₂) ^ 2 * B33 := by
          rw [hstep]; dsimp only [B33, c, s₁, s₂]; ring
        apply mul_left_cancel₀ (pow_ne_zero 2 hd)
        calc (u₁ - u₂) ^ 2 * ((u₁ - u₂) ^ 2 * (z₃ * w₃)) = (u₁ - u₂) ^ 4 * (z₃ * w₃) := by ring
          _ = (u₁ - u₂) ^ 2 * B33 := hstep2
      have hz3w3_sum : z₃ + w₃ = 2 * B03 / (u₁ - u₂) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hd), mul_comm]; exact hsum_z3w3
      have hz3w3_prod : z₃ * w₃ = B33 / (u₁ - u₂) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hd), mul_comm]; exact hprod_z3w3
      refine ⟨25 * (u₁ - u₂) ^ 2, mul_ne_zero (by norm_num) (pow_ne_zero 2 hd), fun i j => ?_⟩
      rw [hx_vec, hy_vec, hz_vec, hw_vec]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
        dsimp only [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM13_45, kummerM14_45,
          kummerM22_45, kummerM23_45, kummerM24_45, kummerM33_45, kummerM34_45, kummerM44_45] <;>
        simp only [Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
      · ring
      · dsimp only [s₁]; ring
      · dsimp only [s₂]; ring
      · rw [show 1 * w₃ + z₃ * 1 = z₃ + w₃ by ring,
          hz3w3_sum]; field_simp [hd]; dsimp only [B03]; ring
      · dsimp only [s₁]; ring
      · dsimp only [s₁]; ring
      · dsimp only [s₁, s₂]; ring
      · rw [show s₁ * w₃ + z₃ * s₁ = s₁ * (z₃ + w₃) by ring,
          hz3w3_sum]; field_simp [hd]; dsimp only [B03, s₁]; ring
      · dsimp only [s₂]; ring
      · dsimp only [s₁, s₂]; ring
      · dsimp only [s₂]; ring
      · rw [show s₂ * w₃ + z₃ * s₂ = s₂ * (z₃ + w₃) by ring,
          hz3w3_sum]; field_simp [hd]; dsimp only [B03, s₂]; ring
      · rw [show z₃ * 1 + 1 * w₃ = z₃ + w₃ by ring,
          hz3w3_sum]; field_simp [hd]; dsimp only [B03]; ring
      · rw [show z₃ * s₁ + s₁ * w₃ = s₁ * (z₃ + w₃) by ring,
          hz3w3_sum]; field_simp [hd]; dsimp only [B03, s₁]; ring
      · rw [show z₃ * s₂ + s₂ * w₃ = s₂ * (z₃ + w₃) by ring,
          hz3w3_sum]; field_simp [hd]; dsimp only [B03, s₂]; ring
      · rw [hz3w3_prod]; field_simp [hd]; dsimp only [B33]; ring
  refine ⟨p5cs_cantorAdd45_comm D E hD hE,
    p5cs_cantorAdd45_neg D E hD hE,
    p5cs_cantorAdd45_neg_self D hD,
    p5cs_kummerQuartic45_eq_zero D hD, ?_, ?_, ?_, ?_⟩
  · rintro (hd0 | he0)
    · have hDz : D = cantorZero45 := p5cs_eq_zero_of_deg0 D hD hd0
      rw [hDz]
      exact p5cs_biquad_zero_left E hE
    · have hEz : E = cantorZero45 := p5cs_eq_zero_of_deg0 E hE he0
      have hEz_neg : cantorNeg45 cantorZero45 = cantorZero45 := by
        simp [cantorNeg45, cantorZero45]
      rw [hEz, hEz_neg, p5cs_cantorAdd45_comm D cantorZero45 hD (hEz ▸ hE)]
      rcases p5cs_biquad_zero_left D hD with ⟨lam, hlam_ne, hlam⟩
      refine ⟨lam, hlam_ne, fun i j => ?_⟩
      rw [p5cs_kummerBiquad45_symm, hlam i j]
      rw [p5cs_cantorAdd45_zero_left D hD,
        p5cs_cantorAdd45_zero_left (cantorNeg45 D) (p5cs_isMumfordRed45_neg hD),
        p5cs_kummerVec45_neg]
  · rintro ⟨hd1, he1⟩
    exact p5cs_biquad_deg1_deg1 D E hD hE hd1 he1
  · intro hdeg
    exact p5cs_dup_deg_le_one D hD hdeg
  · intro hdup hEeq
    exact p5cs_biquad_diag D E hD hdup hEeq

end SingmastersConjecture
