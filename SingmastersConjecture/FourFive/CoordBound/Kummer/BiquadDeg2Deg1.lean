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

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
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
              kummerVec45 (cantorAdd45 D E) j * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i) :=
  by
  let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]
  let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v i => wsc i * v i
  have hS_biquad : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      kummerBiquad45 i j (S X) (S Y) =
        (if i = j then 25 else 50) * (wsc i * wsc j) * rkummerBiquad45 i j X Y := by
    clear D E hD hE hdegD hdegE
    intro i j X Y
    have hX0 : S X 0 = X 0 := one_mul _
    have hX1 : S X 1 = X 1 := one_mul _
    have hX2 : S X 2 = X 2 := one_mul _
    have hX3 : S X 3 = 5 * X 3 := rfl
    have hY0 : S Y 0 = Y 0 := one_mul _
    have hY1 : S Y 1 = Y 1 := one_mul _
    have hY2 : S Y 2 = Y 2 := one_mul _
    have hY3 : S Y 3 = 5 * Y 3 := rfl
    have h11 : kummerM11_45 (S X) (S Y) = 25 * rkummerB11_45 X Y := by
      dsimp only [kummerM11_45, rkummerB11_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h12 : kummerM12_45 (S X) (S Y) = 50 * rkummerB12_45 X Y := by
      dsimp only [kummerM12_45, rkummerB12_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h13 : kummerM13_45 (S X) (S Y) = 50 * rkummerB13_45 X Y := by
      dsimp only [kummerM13_45, rkummerB13_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h14 : kummerM14_45 (S X) (S Y) = 250 * rkummerB14_45 X Y := by
      dsimp only [kummerM14_45, rkummerB14_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h22 : kummerM22_45 (S X) (S Y) = 25 * rkummerB22_45 X Y := by
      dsimp only [kummerM22_45, rkummerB22_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h23 : kummerM23_45 (S X) (S Y) = 50 * rkummerB23_45 X Y := by
      dsimp only [kummerM23_45, rkummerB23_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h24 : kummerM24_45 (S X) (S Y) = 250 * rkummerB24_45 X Y := by
      dsimp only [kummerM24_45, rkummerB24_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h33 : kummerM33_45 (S X) (S Y) = 25 * rkummerB33_45 X Y := by
      dsimp only [kummerM33_45, rkummerB33_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h34 : kummerM34_45 (S X) (S Y) = 250 * rkummerB34_45 X Y := by
      dsimp only [kummerM34_45, rkummerB34_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h44 : kummerM44_45 (S X) (S Y) = 625 * rkummerB44_45 X Y := by
      dsimp only [kummerM44_45, rkummerB44_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    fin_cases i <;> fin_cases j <;> dsimp only [kummerBiquad45, rkummerBiquad45, wsc]
    · rw [h11]; change 25 * rkummerB11_45 X Y = 25 * (1 * 1) * rkummerB11_45 X Y; ring
    · rw [h12]; change 50 * rkummerB12_45 X Y = 50 * (1 * 1) * rkummerB12_45 X Y; ring
    · rw [h13]; change 50 * rkummerB13_45 X Y = 50 * (1 * 1) * rkummerB13_45 X Y; ring
    · rw [h14]; change 250 * rkummerB14_45 X Y = 50 * (1 * 5) * rkummerB14_45 X Y; ring
    · rw [h12]; change 50 * rkummerB12_45 X Y = 50 * (1 * 1) * rkummerB12_45 X Y; ring
    · rw [h22]; change 25 * rkummerB22_45 X Y = 25 * (1 * 1) * rkummerB22_45 X Y; ring
    · rw [h23]; change 50 * rkummerB23_45 X Y = 50 * (1 * 1) * rkummerB23_45 X Y; ring
    · rw [h24]; change 250 * rkummerB24_45 X Y = 50 * (1 * 5) * rkummerB24_45 X Y; ring
    · rw [h13]; change 50 * rkummerB13_45 X Y = 50 * (1 * 1) * rkummerB13_45 X Y; ring
    · rw [h23]; change 50 * rkummerB23_45 X Y = 50 * (1 * 1) * rkummerB23_45 X Y; ring
    · rw [h33]; change 25 * rkummerB33_45 X Y = 25 * (1 * 1) * rkummerB33_45 X Y; ring
    · rw [h34]; change 250 * rkummerB34_45 X Y = 50 * (1 * 5) * rkummerB34_45 X Y; ring
    · rw [h14]; change 250 * rkummerB14_45 X Y = 50 * (5 * 1) * rkummerB14_45 X Y; ring
    · rw [h24]; change 250 * rkummerB24_45 X Y = 50 * (5 * 1) * rkummerB24_45 X Y; ring
    · rw [h34]; change 250 * rkummerB34_45 X Y = 50 * (5 * 1) * rkummerB34_45 X Y; ring
    · rw [h44]; change 625 * rkummerB44_45 X Y = 25 * (5 * 5) * rkummerB44_45 X Y; ring
  have p5cs_irred_polyF45 : Irreducible (polyF45 ℚ) := by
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
    intro p hp
    rw [polyMonic45, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)]
  have p5cs_polyMonic45_assoc : ∀ {p : Polynomial ℚ} (hp : p ≠ 0),
      Associated (polyMonic45 p) p := by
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
    intro p hp
    dsimp only [polyMonic45]
    rw [hp.leadingCoeff, inv_one, map_one, one_mul]
  have p5cs_modByMonic_eq_self : ∀ {h a : Polynomial ℚ} (ha : a.Monic) (hdeg : h.degree < a.degree),
      h %ₘ a = h := by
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
  have p5cs_kummerBiquad45_swap_idx : ∀ (i j : Fin 4) (k l : Fin 4 → ℚ),
      kummerBiquad45 j i k l = kummerBiquad45 i j k l := by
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
            have ha1d : D₁.1 / d ∣ D₁.1 := ⟨d, by
              rw [mul_comm, EuclideanDomain.mul_div_cancel' hd_ne hd_a1]⟩
            exact dvd_trans hg1 ha1d
          exact hcontra D₁.1 D₁.2 h₁ hg_a1 (dvd_trans hg1 hh'_1) (dvd_trans hg1 hb3_1)
        · have hg_a2 : g ∣ D₂.1 := by
            have ha2d : D₂.1 / d ∣ D₂.1 := ⟨d, by
              rw [mul_comm, EuclideanDomain.mul_div_cancel' hd_ne hd_a2]⟩
            exact dvd_trans hg2 ha2d
          exact hcontra D₂.1 D₂.2 h₂ hg_a2 (dvd_trans hg2 hh'_2) (dvd_trans hg2 hb3_2)
    have ha3_dvd_diff : a₃ ∣ h' - b₃ := hcop.dvd_of_dvd_mul_right ha3_dvd_prod
    rw [← sub_eq_zero]
    apply Polynomial.eq_zero_of_dvd_of_degree_lt ha3_dvd_diff
    calc (h' - b₃).degree
        ≤ max h'.degree b₃.degree := Polynomial.degree_sub_le _ _
      _ < a₃.degree := max_lt (Polynomial.degree_modByMonic_lt h ha3_monic)
            (Polynomial.degree_modByMonic_lt _ ha3_monic)
  have h_transfer : ∀ (D' E' : Polynomial ℚ × Polynomial ℚ) (X Y z w : Fin 4 → ℚ)
      (cz cw lam0 : ℚ), cz ≠ 0 → cw ≠ 0 → lam0 ≠ 0 →
      S X = kummerVec45 D' → S Y = kummerVec45 E' →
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
    intro D' E' X Y z w cz cw lam0 hcz hcw hlam0 hX hY hz hw hrel
    refine ⟨25 * cz * cw / lam0,
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcz) hcw) hlam0, fun i j => ?_⟩
    rw [← hX, ← hY, hS_biquad i j X Y]
    have h := hrel i j
    have h' : S z i * S w j + S z j * S w i =
        2 * lam0 * (wsc i * wsc j * rkummerBiquad45 i j X Y) := by
      dsimp only [S]
      linear_combination (wsc i * wsc j) * h
    rw [hz i, hw j, hz j, hw i] at h'
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp [hlam0]
      linarith only [h']
    · simp only [hij, ↓reduceIte]
      field_simp [hlam0]
      linarith only [h']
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
  have hdegF5 : (polyF45 ℚ).natDegree = 5 := by
    have hX5 : ((Polynomial.X ^ 5 : Polynomial ℚ)).natDegree = 5 := by simp
    have hlow : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have heq : polyF45 ℚ =
        Polynomial.X ^ 5 + (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact hX5
  have hno_root : ∀ x : ℚ, (curvePoly45 ℚ).eval x ≠ 0 := by
    intro x hx
    have hFx : (polyF45 ℚ).eval x = 0 := by
      have h5 : (curvePoly45 ℚ).eval x = 5 * (polyF45 ℚ).eval x := by
        simp only [curvePoly45, Polynomial.eval_mul, Polynomial.eval_ofNat]
      rw [h5] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
    rcases Polynomial.dvd_iff_isRoot.mpr hFx with ⟨q, hq⟩
    have hFne : polyF45 ℚ ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegF5; omega
    have hqne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact hFne hq
    have hqdeg : q.natDegree = 4 := by
      have hd := congrArg Polynomial.natDegree hq
      rw [hdegF5, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hqne,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    rcases p5cs_irred_polyF45.isUnit_or_isUnit hq with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at this; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hdeg3_red : ∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ)
      (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2)
      (E₁ E₂ E₃ d_den c₂ c₁ c₀ : ℚ) (H_num : Polynomial ℚ),
      IsUnit (p5cs_d D₁ D₂) →
      d_den ≠ 0 →
      D₁.1 * D₂.1 = Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
        Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃ →
      H_num = Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
        Polynomial.C c₀ →
      D₁.1 ∣ H_num - Polynomial.C d_den * D₁.2 →
      D₂.1 ∣ H_num - Polynomial.C d_den * D₂.2 →
      D₁.1 * D₂.1 ∣ Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 →
      let z : Fin 4 → ℚ :=
        ![5 * d_den ^ 2, c₂ ^ 2 - 5 * d_den ^ 2 * E₁,
          -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) - 5 * d_den ^ 2 * E₂,
          5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2]
      ∀ i : Fin 4, S z i = (5 * d_den ^ 2) * kummerVec45 (cantorAdd45 D₁ D₂) i := by
    intro D₁ D₂ h₁ h₂ E₁ E₂ E₃ d_den c₂ c₁ c₀ H_num hd_unit hd_ne hprod hH hd1 hd2 hdF z
    set d := p5cs_d D₁ D₂
    have hspec := p5cs_cantor_spec D₁ D₂ h₁ h₂
    have hprod_mon : (D₁.1 * D₂.1).Monic := h₁.1.mul h₂.1
    have hdd_unit : IsUnit (d * d) := hd_unit.mul hd_unit
    have hquot_assoc : Associated ((D₁.1 * D₂.1) / (d * d)) (D₁.1 * D₂.1) := by
      refine ⟨hdd_unit.unit, ?_⟩
      simp only [IsUnit.unit_spec]
      rw [mul_comm, EuclideanDomain.mul_div_cancel' (mul_ne_zero hspec.1 hspec.1)
        (mul_dvd_mul hspec.2.1 hspec.2.2.1)]
    have hquot_ne : (D₁.1 * D₂.1) / (d * d) ≠ 0 := by
      intro h0
      rcases hquot_assoc with ⟨u, hu⟩
      rw [h0, zero_mul] at hu
      exact hprod_mon.ne_zero hu.symm
    have ha3_eq : p5cs_a3 D₁ D₂ = D₁.1 * D₂.1 := by
      dsimp only [p5cs_a3]
      rw [p5cs_polyMonic45_eq_of_assoc hquot_ne hquot_assoc, p5cs_polyMonic45_of_monic hprod_mon]
    have ha3_deg : (D₁.1 * D₂.1).natDegree = 3 := by
      have hlow : (-Polynomial.C E₁ * Polynomial.X ^ 2 + Polynomial.C E₂ * Polynomial.X -
          Polynomial.C E₃).natDegree < 3 := by
        compute_degree!
      have heq : D₁.1 * D₂.1 = Polynomial.X ^ 3 +
          (-Polynomial.C E₁ * Polynomial.X ^ 2 + Polynomial.C E₂ * Polynomial.X -
            Polynomial.C E₃) := by
        rw [hprod]; ring
      rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlow), Polynomial.natDegree_X_pow]
    have ha3_deg_wb : (D₁.1 * D₂.1).degree = ((3 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hprod_mon.ne_zero, ha3_deg]
    set b3_c : Polynomial ℚ := Polynomial.C d_den⁻¹ * H_num
    have hinv_c : Polynomial.C d_den⁻¹ * Polynomial.C d_den = (1 : Polynomial ℚ) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hd_ne, map_one]
    have hinv_c2 : Polynomial.C (d_den⁻¹ ^ 2) * Polynomial.C (d_den ^ 2) = (1 : Polynomial ℚ) := by
      rw [← Polynomial.C_mul, ← mul_pow, inv_mul_cancel₀ hd_ne, one_pow, map_one]
    have hb3_1 : D₁.1 / d ∣ b3_c - D₁.2 := by
      have hdiv_dvd : D₁.1 / d ∣ D₁.1 := ⟨d, by
        rw [mul_comm, EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.1]⟩
      have hsub : b3_c - D₁.2 = Polynomial.C d_den⁻¹ * (H_num - Polynomial.C d_den * D₁.2) := by
        dsimp only [b3_c]
        calc Polynomial.C d_den⁻¹ * H_num - D₁.2
            = Polynomial.C d_den⁻¹ * H_num - (Polynomial.C d_den⁻¹ * Polynomial.C d_den) * D₁.2 :=
              by rw [hinv_c, one_mul]
          _ = Polynomial.C d_den⁻¹ * (H_num - Polynomial.C d_den * D₁.2) := by ring
      rw [hsub]
      exact dvd_mul_of_dvd_right (dvd_trans hdiv_dvd hd1) _
    have hb3_2 : D₂.1 / d ∣ b3_c - D₂.2 := by
      have hdiv_dvd : D₂.1 / d ∣ D₂.1 := ⟨d, by
        rw [mul_comm, EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.2.1]⟩
      have hsub : b3_c - D₂.2 = Polynomial.C d_den⁻¹ * (H_num - Polynomial.C d_den * D₂.2) := by
        dsimp only [b3_c]
        calc Polynomial.C d_den⁻¹ * H_num - D₂.2
            = Polynomial.C d_den⁻¹ * H_num - (Polynomial.C d_den⁻¹ * Polynomial.C d_den) * D₂.2 :=
              by rw [hinv_c, one_mul]
          _ = Polynomial.C d_den⁻¹ * (H_num - Polynomial.C d_den * D₂.2) := by ring
      rw [hsub]
      exact dvd_mul_of_dvd_right (dvd_trans hdiv_dvd hd2) _
    have hb3_F : p5cs_a3 D₁ D₂ ∣ curvePoly45 ℚ - b3_c ^ 2 := by
      rw [ha3_eq]
      have hsub : curvePoly45 ℚ - b3_c ^ 2 =
          Polynomial.C (d_den⁻¹ ^ 2) * (Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) := by
        dsimp only [b3_c]
        rw [mul_pow, ← Polynomial.C_pow]
        calc curvePoly45 ℚ - Polynomial.C (d_den⁻¹ ^ 2) * H_num ^ 2
            = (Polynomial.C (d_den⁻¹ ^ 2) * Polynomial.C (d_den ^ 2)) * curvePoly45 ℚ -
                Polynomial.C (d_den⁻¹ ^ 2) * H_num ^ 2 := by rw [hinv_c2, one_mul]
          _ = Polynomial.C (d_den⁻¹ ^ 2) * (Polynomial.C (d_den ^ 2) * curvePoly45 ℚ -
            H_num ^ 2) := by ring
      rw [hsub]
      exact dvd_mul_of_dvd_right hdF _
    have hb3_exp : b3_c = Polynomial.C (c₂ / d_den) * Polynomial.X ^ 2 +
        Polynomial.C (c₁ / d_den) * Polynomial.X + Polynomial.C (c₀ / d_den) := by
      dsimp only [b3_c]; rw [hH]
      simp only [div_eq_inv_mul, Polynomial.C_mul]
      ring
    have hb3_lt : b3_c.degree < (p5cs_a3 D₁ D₂).degree := by
      rw [ha3_eq, ha3_deg_wb, hb3_exp, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, show m ≠ 2 by omega, show (1 : ℕ) ≠ m by omega,
        show m ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
    have hb3_eq : p5cs_b3 D₁ D₂ = b3_c := by
      have hu := p5cs_cantor_b3_unique D₁ D₂ h₁ h₂ b3_c hb3_1 hb3_2 hb3_F
      rw [p5cs_modByMonic_eq_self (ha3_eq ▸ hprod_mon) hb3_lt] at hu
      exact hu.symm
    have hnot_le2 : ¬ (p5cs_a3 D₁ D₂).natDegree ≤ 2 := by rw [ha3_eq, ha3_deg]; omega
    have hadd_eq : cantorAdd45 D₁ D₂ =
        (polyMonic45 ((curvePoly45 ℚ - b3_c ^ 2) / (D₁.1 * D₂.1)),
         (-b3_c) %ₘ polyMonic45 ((curvePoly45 ℚ - b3_c ^ 2) / (D₁.1 * D₂.1))) := by
      rw [p5cs_cantorAdd45_eq, if_neg hnot_le2, ha3_eq, hb3_eq]
    set Q := (curvePoly45 ℚ - b3_c ^ 2) / (D₁.1 * D₂.1)
    have hQ_mul : (D₁.1 * D₂.1) * Q = curvePoly45 ℚ - b3_c ^ 2 :=
      EuclideanDomain.mul_div_cancel' hprod_mon.ne_zero (ha3_eq ▸ hb3_F)
    have hF_exp : curvePoly45 ℚ =
        Polynomial.C 5 * Polynomial.X ^ 5 - Polynomial.C 25 * Polynomial.X ^ 3 +
          Polynomial.C 20 * Polynomial.X + Polynomial.C 25 := by
      simp only [curvePoly45, polyF45, map_ofNat]; ring
    have hRHS_deg : (curvePoly45 ℚ - b3_c ^ 2).natDegree ≤ 5 := by
      rw [hF_exp, hb3_exp]; compute_degree!
    have hRHS_c5 : (curvePoly45 ℚ - b3_c ^ 2).coeff 5 = 5 := by
      rw [hF_exp, hb3_exp]
      have hsq : (Polynomial.C (c₂ / d_den) * Polynomial.X ^ 2 +
          Polynomial.C (c₁ / d_den) * Polynomial.X + Polynomial.C (c₀ / d_den)) ^ 2 =
          Polynomial.C ((c₂ / d_den) ^ 2) * Polynomial.X ^ 4 +
          Polynomial.C (2 * (c₂ / d_den) * (c₁ / d_den)) * Polynomial.X ^ 3 +
          Polynomial.C (2 * (c₂ / d_den) * (c₀ / d_den) + (c₁ / d_den) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (2 * (c₁ / d_den) * (c₀ / d_den)) * Polynomial.X +
          Polynomial.C ((c₀ / d_den) ^ 2) := by
        simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]; ring
      rw [hsq]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hRHS_ne : curvePoly45 ℚ - b3_c ^ 2 ≠ 0 := by
      intro h0; rw [h0, Polynomial.coeff_zero] at hRHS_c5; norm_num at hRHS_c5
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ_mul; exact hRHS_ne hQ_mul.symm
    have hQ_deg : Q.natDegree ≤ 2 := by
      have hd := congrArg Polynomial.natDegree hQ_mul
      rw [Polynomial.natDegree_mul hprod_mon.ne_zero hQ_ne, ha3_deg] at hd
      omega
    have hQ_form : Q = Polynomial.C (Q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
      ext n
      rcases lt_or_ge n 3 with hn | hn
      · interval_cases n <;>
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C] <;> norm_num
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega,
          show n ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
    have hmul_exp : (D₁.1 * D₂.1) * Q =
        Polynomial.C (Q.coeff 2) * Polynomial.X ^ 5 +
        Polynomial.C (Q.coeff 1 - E₁ * Q.coeff 2) * Polynomial.X ^ 4 +
        Polynomial.C (Q.coeff 0 - E₁ * Q.coeff 1 + E₂ * Q.coeff 2) * Polynomial.X ^ 3 +
        Polynomial.C (-E₁ * Q.coeff 0 + E₂ * Q.coeff 1 - E₃ * Q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (E₂ * Q.coeff 0 - E₃ * Q.coeff 1) * Polynomial.X +
        Polynomial.C (-E₃ * Q.coeff 0) := by
      conv_lhs => rw [hprod, hQ_form]
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg]
      ring
    have hRHS_exp : curvePoly45 ℚ - b3_c ^ 2 =
        Polynomial.C 5 * Polynomial.X ^ 5 +
        Polynomial.C (-(c₂ / d_den) ^ 2) * Polynomial.X ^ 4 +
        Polynomial.C (-25 - 2 * (c₂ / d_den) * (c₁ / d_den)) * Polynomial.X ^ 3 +
        Polynomial.C (-(2 * (c₂ / d_den) * (c₀ / d_den) + (c₁ / d_den) ^ 2)) * Polynomial.X ^ 2 +
        Polynomial.C (20 - 2 * (c₁ / d_den) * (c₀ / d_den)) * Polynomial.X +
        Polynomial.C (25 - (c₀ / d_den) ^ 2) := by
      rw [hF_exp, hb3_exp]
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow,
        Polynomial.C_neg, map_ofNat]
      ring
    have heq_poly := hmul_exp.symm.trans (hQ_mul.trans hRHS_exp)
    have hQc2 : Q.coeff 2 = 5 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 5) heq_poly
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      exact h
    have hQc1 : Q.coeff 1 = -z 1 / d_den ^ 2 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 4) heq_poly
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      rw [hQc2] at h
      change Q.coeff 1 = -(c₂ ^ 2 - 5 * d_den ^ 2 * E₁) / d_den ^ 2
      field_simp [hd_ne] at h ⊢
      linarith only [h]
    have hQc0 : Q.coeff 0 = z 2 / d_den ^ 2 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 3) heq_poly
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      rw [hQc2, hQc1] at h
      change Q.coeff 0 - E₁ * (-(c₂ ^ 2 - 5 * d_den ^ 2 * E₁) / d_den ^ 2) + E₂ * 5 =
        -25 - 2 * (c₂ / d_den) * (c₁ / d_den) at h
      change Q.coeff 0 = (-25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) -
          5 * d_den ^ 2 * E₂) / d_den ^ 2
      field_simp [hd_ne] at h ⊢
      linarith only [h]
    have hQ_deg_eq : Q.natDegree = 2 := by
      apply le_antisymm hQ_deg
      apply Polynomial.le_natDegree_of_ne_zero
      rw [hQc2]; norm_num
    have hQ_lc : Q.leadingCoeff = 5 := by rw [Polynomial.leadingCoeff, hQ_deg_eq, hQc2]
    set a' := polyMonic45 Q
    set s₁' : ℚ := z 1 / (5 * d_den ^ 2)
    set s₂' : ℚ := z 2 / (5 * d_den ^ 2)
    have ha'_eq : a' = Polynomial.X ^ 2 - Polynomial.C s₁' * Polynomial.X + Polynomial.C s₂' := by
      dsimp only [a', polyMonic45]
      rw [hQ_lc]
      conv_lhs => rw [hQ_form, hQc2, hQc1, hQc0]
      dsimp only [s₁', s₂']
      ext n
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> field_simp [hd_ne] <;> ring
    have ha'_mon : a'.Monic := p5cs_polyMonic45_monic hQ_ne
    have ha'_deg : a'.natDegree = 2 := by
      rw [ha'_eq]
      have hlow : (-Polynomial.C s₁' * Polynomial.X + Polynomial.C s₂').natDegree < 2 := by
        compute_degree!
      have heq : Polynomial.X ^ 2 - Polynomial.C s₁' * Polynomial.X + Polynomial.C s₂' =
          Polynomial.X ^ 2 + (-Polynomial.C s₁' * Polynomial.X + Polynomial.C s₂') := by ring
      rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlow), Polynomial.natDegree_X_pow]
    have ha'_c1 : a'.coeff 1 = -s₁' := by
      rw [ha'_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have ha'_c0 : a'.coeff 0 = s₂' := by
      rw [ha'_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    set b' := (-b3_c) %ₘ a'
    set b₁' : ℚ := -(c₁ / d_den) - (c₂ / d_den) * s₁'
    set b₀' : ℚ := -(c₀ / d_den) + (c₂ / d_den) * s₂'
    have hb'_eq : b' = Polynomial.C b₁' * Polynomial.X + Polynomial.C b₀' := by
      set r_c : Polynomial ℚ := Polynomial.C b₁' * Polynomial.X + Polynomial.C b₀'
      have hdiff : -b3_c - r_c = Polynomial.C (-(c₂ / d_den)) * a' := by
        rw [hb3_exp, ha'_eq]
        dsimp only [r_c, b₁', b₀']
        simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg]
        ring
      have hdvd : a' ∣ b' - r_c := by
        have h1 : a' ∣ -b3_c - b' := by
          refine ⟨(-b3_c) /ₘ a', ?_⟩
          have hsum := Polynomial.modByMonic_add_div (-b3_c) a'
          linear_combination -hsum
        have h2 : a' ∣ -b3_c - r_c := ⟨Polynomial.C (-(c₂ / d_den)), by rw [hdiff]; ring⟩
        have := dvd_sub h2 h1
        convert this using 1; ring
      have ha'_deg_wb : a'.degree = ((2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree ha'_mon.ne_zero, ha'_deg]
      have hr_lt : r_c.degree < a'.degree := by
        rw [ha'_deg_wb, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        dsimp only [r_c]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C, show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega,
          ↓reduceIte, mul_zero, add_zero]
      have hlt : (b' - r_c).degree < a'.degree :=
        lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (Polynomial.degree_modByMonic_lt _ ha'_mon) hr_lt)
      exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hlt)
    have hb'_c1 : b'.coeff 1 = b₁' := by
      rw [hb'_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
      norm_num
    intro i
    rw [hadd_eq]
    change S z i = (5 * d_den ^ 2) * kummerVec45 (a', b') i
    have hd0 : a'.natDegree ≠ 0 := by omega
    have hd1' : a'.natDegree ≠ 1 := by omega
    dsimp only [kummerVec45]
    simp only [hd0, hd1', ↓reduceIte, ha'_c1, ha'_c0, hb'_c1, neg_neg]
    fin_cases i
    · change 1 * (5 * d_den ^ 2) = (5 * d_den ^ 2) * 1; ring
    · change 1 * z 1 = (5 * d_den ^ 2) * (z 1 / (5 * d_den ^ 2)); field_simp [hd_ne]
    · change 1 * z 2 = (5 * d_den ^ 2) * (z 2 / (5 * d_den ^ 2)); field_simp [hd_ne]
    · change 5 * (5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2) =
        (5 * d_den ^ 2) * (b₁' ^ 2 - 5 * s₁' * (s₁' ^ 2 - s₂' - 5))
      have hz1 : z 1 = c₂ ^ 2 - 5 * d_den ^ 2 * E₁ := rfl
      have hz2 : z 2 = -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) -
          5 * d_den ^ 2 * E₂ := rfl
      dsimp only [b₁', s₁', s₂']
      rw [hz1, hz2]
      field_simp [hd_ne]
      ring
  set v : ℚ := -E.1.coeff 0
  set y₂ : ℚ := E.2.coeff 0
  have hE1_eq : E.1 = Polynomial.X - Polynomial.C v := by
    have hlc : E.1.coeff 1 = 1 := by
      have h := hE.1.leadingCoeff; rwa [← Polynomial.coeff_natDegree, hdegE] at h
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : E.1.natDegree ≤ 1)
    calc E.1 = Polynomial.C (E.1.coeff 1) * Polynomial.X + Polynomial.C (E.1.coeff 0) := hlin
      _ = Polynomial.X + Polynomial.C (E.1.coeff 0) := by rw [hlc, map_one, one_mul]
      _ = Polynomial.X - Polynomial.C v := by dsimp only [v]; rw [map_neg, sub_neg_eq_add]
  have hE2_eq : E.2 = Polynomial.C y₂ := by
    have hdeg_lt1 : E.2.degree < ((1 : ℕ) : WithBot ℕ) := by
      have h1 : E.1.degree = ((1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hE.1.ne_zero, hdegE]
      have := hE.2.2.1; rwa [h1] at this
    have hnd0 : E.2.natDegree = 0 := by
      apply Nat.le_zero.mp
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      exact (Polynomial.degree_lt_iff_coeff_zero E.2 1).mp hdeg_lt1 m (by omega)
    exact Polynomial.eq_C_of_natDegree_eq_zero hnd0
  have hy2 : y₂ ^ 2 = (curvePoly45 ℚ).eval v := by
    have hroot : (curvePoly45 ℚ - E.2 ^ 2).eval v = 0 :=
      Polynomial.dvd_iff_isRoot.mp (hE1_eq ▸ hE.2.2.2)
    rw [hE2_eq] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C] at hroot
    linarith only [hroot]
  have hy2_ne : y₂ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hy2; exact hno_root v hy2.symm
  have hE_eq : E = (Polynomial.X - Polynomial.C v, Polynomial.C y₂) := Prod.ext hE1_eq hE2_eq
  have hE_rat : rkummerRat45 E.1 E.2 = ![0, 1, v, v ^ 2] := by
    dsimp only [rkummerRat45]
    simp only [hdegE, Nat.one_ne_zero, ↓reduceIte]
    rfl
  have hSY_E : S ![0, 1, v, v ^ 2] = kummerVec45 E := by
    rw [← hE_rat]
    exact hS_rat E.1 E.2 (Or.inl hdegE)
  have hSX_D : S (rkummerRat45 D.1 D.2) = kummerVec45 D :=
    hS_rat D.1 D.2 (Or.inr hdegD)
  have hredD : IsReducedMumford45 D.1 D.2 := hD
  by_cases hav : D.1.eval v ≠ 0
  · have hcop := j45_biquad_deg2_deg1_coprime_algebra D.1 D.2 hredD hdegD v y₂ hy2 hav
    dsimp only at hcop
    rcases hcop with ⟨hprod, ⟨hHp_f, hHm_f⟩, ⟨hHp1, hHp2, hHpF⟩, ⟨hHm1, hHm2, hHmF⟩, hbiquad⟩
    have hcop_poly : IsCoprime D.1 (Polynomial.X - Polynomial.C v) := by
      have h1 : ∀ g : Polynomial ℚ, g ∣ D.1 → g ∣ Polynomial.X - Polynomial.C v → IsUnit g := by
        intro g hg1 hg2
        by_contra hnu
        have hpos : 0 < g.natDegree :=
          Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic (Polynomial.monic_X_sub_C v) hnu hg2
        have hle : g.natDegree ≤ 1 := by
          have := Polynomial.natDegree_le_of_dvd hg2 (Polynomial.X_sub_C_ne_zero v)
          rwa [Polynomial.natDegree_X_sub_C] at this
        have hdeg1 : g.natDegree = 1 := by omega
        rcases hg2 with ⟨q, hq⟩
        have hqne : q ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hq; exact Polynomial.X_sub_C_ne_zero v hq
        have hqdeg : q.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hq
          rw [Polynomial.natDegree_X_sub_C,
              Polynomial.natDegree_mul
                (by intro h0; rw [h0, zero_mul] at hq; exact Polynomial.X_sub_C_ne_zero v hq) hqne,
              hdeg1] at this
          omega
        have hqc := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
        set qc0 : ℚ := q.coeff 0
        have hqc_ne : qc0 ≠ 0 := by intro h0; rw [hqc, h0, map_zero] at hqne; exact hqne rfl
        have hq_eq_c : q = Polynomial.C qc0 := hqc
        have hg_dvd_x : Polynomial.X - Polynomial.C v ∣ g := by
          refine ⟨Polynomial.C qc0⁻¹, ?_⟩
          rw [hq, hq_eq_c]
          have hinv : Polynomial.C qc0 * Polynomial.C qc0⁻¹ = (1 : Polynomial ℚ) := by
            rw [← map_mul, mul_inv_cancel₀ hqc_ne, map_one]
          calc g = g * (Polynomial.C qc0 * Polynomial.C qc0⁻¹) := by rw [hinv, mul_one]
            _ = g * Polynomial.C qc0 * Polynomial.C qc0⁻¹ := by ring
        have hroot : D.1.IsRoot v := Polynomial.dvd_iff_isRoot.mp (dvd_trans hg_dvd_x hg1)
        exact hav hroot
      rw [← EuclideanDomain.gcd_isUnit_iff]
      exact h1 _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
    have hd_unit_p : IsUnit (p5cs_d D E) := by
      have hd1 : IsUnit (EuclideanDomain.gcd D.1 E.1) := by
        rw [EuclideanDomain.gcd_isUnit_iff, hE1_eq]; exact hcop_poly
      exact isUnit_of_dvd_unit (EuclideanDomain.gcd_dvd_left _ _) hd1
    have hd_unit_m : IsUnit (p5cs_d D (cantorNeg45 E)) := by
      have hd1 : IsUnit (EuclideanDomain.gcd D.1 (cantorNeg45 E).1) := by
        rw [EuclideanDomain.gcd_isUnit_iff]; change IsCoprime D.1 E.1; rw [hE1_eq]; exact hcop_poly
      exact isUnit_of_dvd_unit (EuclideanDomain.gcd_dvd_left _ _) hd1
    have hzp := hdeg3_red D E hD hE (-D.1.coeff 1 + v) (D.1.coeff 0 + -D.1.coeff 1 * v)
      (D.1.coeff 0 * v) (D.1.eval v) _ _ _ _ hd_unit_p hav (hE1_eq.symm ▸ hprod) hHp_f hHp1
      (hE1_eq.symm ▸ hE2_eq.symm ▸ hHp2) (hE1_eq.symm ▸ hHpF)
    have hEneg_2 : (cantorNeg45 E).2 = -Polynomial.C y₂ := by
      dsimp only [cantorNeg45]; rw [hE2_eq]
    have hzm := hdeg3_red D (cantorNeg45 E) hD (p5cs_isMumfordRed45_neg hE)
      (-D.1.coeff 1 + v) (D.1.coeff 0 + -D.1.coeff 1 * v)
      (D.1.coeff 0 * v) (D.1.eval v) _ _ _ _ hd_unit_m hav (hE1_eq.symm ▸ hprod) hHm_f hHm1
      (by change E.1 ∣ _; rw [hE1_eq, hEneg_2]; exact hHm2) (hE1_eq.symm ▸ hHmF)
    exact h_transfer D E (rkummerRat45 D.1 D.2) ![0, 1, v, v ^ 2] _ _
      (5 * D.1.eval v ^ 2) (5 * D.1.eval v ^ 2) (25 * D.1.eval v ^ 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hav))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hav))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hav))
      hSX_D hSY_E hzp hzm hbiquad
  · push Not at hav
    have hxv_dvd : Polynomial.X - Polynomial.C v ∣ D.1 := Polynomial.dvd_iff_isRoot.mpr hav
    rcases hxv_dvd with ⟨q, hq⟩
    have hqne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hD.1.ne_zero hq
    have hqdeg : q.natDegree = 1 := by
      have hd := congrArg Polynomial.natDegree hq
      rw [hdegD, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero v) hqne,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    have hqmon : q.Monic :=
        Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C v) (hq ▸ hD.1)
    have hq1 : q.coeff 1 = 1 := by
      have h := hqmon.leadingCoeff; rwa [← Polynomial.coeff_natDegree, hqdeg] at h
    set u : ℚ := -q.coeff 0
    have hq_eq : q = Polynomial.X - Polynomial.C u := by
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : q.natDegree ≤ 1)
      calc q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := hlin
        _ = Polynomial.X + Polynomial.C (q.coeff 0) := by rw [hq1, map_one, one_mul]
        _ = Polynomial.X - Polynomial.C u := by dsimp only [u]; rw [map_neg, sub_neg_eq_add]
    have ha1_fac : D.1 = (Polynomial.X - Polynomial.C v) * (Polynomial.X - Polynomial.C u) := by
      rw [hq, hq_eq]
    have hb1_v_sq : D.2.eval v ^ 2 = y₂ ^ 2 := by
      have hroot : (curvePoly45 ℚ - D.2 ^ 2).eval v = 0 :=
        Polynomial.dvd_iff_isRoot.mp (dvd_trans ⟨Polynomial.X - Polynomial.C u, ha1_fac⟩ hD.2.2.2)
      simp only [Polynomial.eval_sub, Polynomial.eval_pow] at hroot
      linarith only [hroot, hy2]
    have hshared_main : ∀ (y' : ℚ) (hy' : y' ^ 2 = (curvePoly45 ℚ).eval v) (hy'_ne : y' ≠ 0)
        (hb1_v : D.2.eval v = y'),
        let E' : Polynomial ℚ × Polynomial ℚ := (Polynomial.X - Polynomial.C v, Polynomial.C y')
        IsMumfordRed45 E'.1 E'.2 →
        ∃ lam : ℚ, lam ≠ 0 ∧
          ∀ i j : Fin 4,
            kummerBiquad45 i j (kummerVec45 D) (kummerVec45 E') =
              lam * (if i = j then
                  kummerVec45 (cantorAdd45 D E') i * kummerVec45 (cantorAdd45 D (cantorNeg45 E')) i
                else
                  kummerVec45 (cantorAdd45 D E') i *
                    kummerVec45 (cantorAdd45 D (cantorNeg45 E')) j +
                  kummerVec45 (cantorAdd45 D E') j *
                    kummerVec45 (cantorAdd45 D (cantorNeg45 E')) i) := by
      intro y' hy' hy'_ne hb1_v E' hE'
      have hE'_deg : E'.1.natDegree = 1 := Polynomial.natDegree_X_sub_C v
      have hE'_c0 : -E'.1.coeff 0 = v := by
        dsimp only [E']; simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero]; ring
      have hSY_E' : S ![0, 1, v, v ^ 2] = kummerVec45 E' := by
        have hrat : rkummerRat45 E'.1 E'.2 = ![0, 1, v, v ^ 2] := by
          dsimp only [rkummerRat45]
          simp only [hE'_deg, Nat.one_ne_zero, ↓reduceIte, hE'_c0]
        rw [← hrat]
        exact hS_rat E'.1 E'.2 (Or.inl hE'_deg)
      have hd_unit_p : IsUnit (p5cs_d D E') := by
        by_contra hnu
        have hd_dvd_x : p5cs_d D E' ∣ Polynomial.X - Polynomial.C v :=
          dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
        have hpos : 0 < (p5cs_d D E').natDegree :=
          Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic (Polynomial.monic_X_sub_C v) hnu
            hd_dvd_x
        have hle : (p5cs_d D E').natDegree ≤ 1 := by
          have := Polynomial.natDegree_le_of_dvd hd_dvd_x (Polynomial.X_sub_C_ne_zero v)
          rwa [Polynomial.natDegree_X_sub_C] at this
        have hdeg1 : (p5cs_d D E').natDegree = 1 := by omega
        rcases hd_dvd_x with ⟨qq, hqq⟩
        have hqq_ne : qq ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hqq; exact Polynomial.X_sub_C_ne_zero v hqq
        have hqq_deg : qq.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hqq
          rw [Polynomial.natDegree_X_sub_C,
            Polynomial.natDegree_mul
              (by intro h0; rw [h0, zero_mul] at hqq; exact Polynomial.X_sub_C_ne_zero v hqq)
              hqq_ne,
            hdeg1] at this
          omega
        have hqq_c := Polynomial.eq_C_of_natDegree_eq_zero hqq_deg
        set qqc0 : ℚ := qq.coeff 0
        have hqq_cne : qqc0 ≠ 0 := by intro h0; rw [hqq_c, h0, map_zero] at hqq_ne; exact hqq_ne rfl
        have hqq_eq_c : qq = Polynomial.C qqc0 := hqq_c
        have hxv_dvd_d : Polynomial.X - Polynomial.C v ∣ p5cs_d D E' := by
          refine ⟨Polynomial.C qqc0⁻¹, ?_⟩
          rw [hqq, hqq_eq_c]
          have hinv : Polynomial.C qqc0 * Polynomial.C qqc0⁻¹ = (1 : Polynomial ℚ) := by
            rw [← map_mul, mul_inv_cancel₀ hqq_cne, map_one]
          calc p5cs_d D E' = p5cs_d D E' * (Polynomial.C qqc0 * Polynomial.C qqc0⁻¹) := by
                rw [hinv, mul_one]
            _ = p5cs_d D E' * Polynomial.C qqc0 * Polynomial.C qqc0⁻¹ := by ring
        have hroot_sum : (D.2 + E'.2).IsRoot v :=
          Polynomial.dvd_iff_isRoot.mp (dvd_trans hxv_dvd_d (EuclideanDomain.gcd_dvd_right _ _))
        simp only [Polynomial.IsRoot.def, Polynomial.eval_add, E', Polynomial.eval_C,
            hb1_v] at hroot_sum
        exact hy'_ne (by linarith only [hroot_sum])
      have hsub_eq : cantorAdd45 D (cantorNeg45 E') = (Polynomial.X - Polynomial.C u,
          Polynomial.C (D.2.eval u)) := by
        have hspec_m := p5cs_cantor_spec D (cantorNeg45 E') hD (p5cs_isMumfordRed45_neg hE')
        have hxv_dvd_dm : Polynomial.X - Polynomial.C v ∣ p5cs_d D (cantorNeg45 E') := by
          apply EuclideanDomain.dvd_gcd
          · apply EuclideanDomain.dvd_gcd
            · exact ⟨Polynomial.X - Polynomial.C u, ha1_fac⟩
            · exact dvd_refl _
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp only [cantorNeg45, E', Polynomial.eval_add, Polynomial.eval_neg,
                Polynomial.eval_C, hb1_v]
            ring
        have hdm_dvd_xv : p5cs_d D (cantorNeg45 E') ∣ Polynomial.X - Polynomial.C v :=
          dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
        have hdm_assoc : Associated (p5cs_d D (cantorNeg45 E')) (Polynomial.X - Polynomial.C v) :=
          associated_of_dvd_dvd hdm_dvd_xv hxv_dvd_dm
        rcases hdm_assoc with ⟨u_d, hu_d⟩
        have ha3_m : p5cs_a3 D (cantorNeg45 E') = Polynomial.X - Polynomial.C u := by
          have hnum_eq : D.1 * (cantorNeg45 E').1 = (Polynomial.X -
              Polynomial.C v) ^ 2 * (Polynomial.X - Polynomial.C u) := by
            change D.1 * (Polynomial.X - Polynomial.C v) = _
            rw [ha1_fac]; ring
          have hdd_eq : p5cs_d D (cantorNeg45 E') * p5cs_d D (cantorNeg45 E') *
              ((u_d : Polynomial ℚ) * (u_d : Polynomial ℚ)) =
              (Polynomial.X - Polynomial.C v) ^ 2 := by
            calc p5cs_d D (cantorNeg45 E') * p5cs_d D (cantorNeg45 E') * ((u_d : Polynomial ℚ) *
                (u_d : Polynomial ℚ))
                = (p5cs_d D (cantorNeg45 E') * (u_d : Polynomial ℚ)) * (p5cs_d D (cantorNeg45 E') *
                  (u_d : Polynomial ℚ)) := by ring
              _ = (Polynomial.X - Polynomial.C v) ^ 2 := by rw [hu_d, sq]
          have hquot_assoc : Associated ((D.1 * (cantorNeg45 E').1) / (p5cs_d D (cantorNeg45 E') *
              p5cs_d D (cantorNeg45 E')))
              (Polynomial.X - Polynomial.C u) := by
            refine ⟨(u_d⁻¹ * u_d⁻¹ : (Polynomial ℚ)ˣ), ?_⟩
            apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero v))
            have hmul := EuclideanDomain.mul_div_cancel' (mul_ne_zero hspec_m.1 hspec_m.1)
              (mul_dvd_mul hspec_m.2.1 hspec_m.2.2.1)
            rw [← hdd_eq]
            calc p5cs_d D (cantorNeg45 E') * p5cs_d D (cantorNeg45 E') * ((u_d : Polynomial ℚ) *
                (u_d : Polynomial ℚ)) *
                  ((D.1 * (cantorNeg45 E').1) / (p5cs_d D (cantorNeg45 E') *
                    p5cs_d D (cantorNeg45 E')) *
                    ((u_d⁻¹ * u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ))
                = (p5cs_d D (cantorNeg45 E') * p5cs_d D (cantorNeg45 E') *
                    ((D.1 * (cantorNeg45 E').1) / (p5cs_d D (cantorNeg45 E') *
                      p5cs_d D (cantorNeg45 E')))) *
                  (((u_d * u_d : (Polynomial ℚ)ˣ) * (u_d⁻¹ *
                    u_d⁻¹ : (Polynomial ℚ)ˣ) : (Polynomial ℚ)ˣ) : Polynomial ℚ) := by
                    simp only [Units.val_mul]; ring
              _ = (D.1 * (cantorNeg45 E').1) * 1 := by
                    rw [hmul, show (u_d * u_d) * (u_d⁻¹ * u_d⁻¹) =
                        (1 : (Polynomial ℚ)ˣ) by group, Units.val_one]
              _ = p5cs_d D (cantorNeg45 E') * p5cs_d D (cantorNeg45 E') * ((u_d : Polynomial ℚ) *
                (u_d : Polynomial ℚ)) *
                    (Polynomial.X - Polynomial.C u) := by rw [mul_one, hnum_eq, hdd_eq]
          have hq_ne : (D.1 * (cantorNeg45 E').1) / (p5cs_d D (cantorNeg45 E') *
              p5cs_d D (cantorNeg45 E')) ≠ 0 := by
            intro h0; rcases hquot_assoc with ⟨w, hw⟩; rw [h0, zero_mul] at hw
            exact Polynomial.X_sub_C_ne_zero u hw.symm
          dsimp only [p5cs_a3]
          rw [p5cs_polyMonic45_eq_of_assoc hq_ne hquot_assoc,
            p5cs_polyMonic45_of_monic (Polynomial.monic_X_sub_C u)]
        have hb3_m : p5cs_b3 D (cantorNeg45 E') = Polynomial.C (D.2.eval u) := by
          have ha1d_eq : D.1 / p5cs_d D (cantorNeg45 E') = (u_d : Polynomial ℚ) * (Polynomial.X -
              Polynomial.C u) := by
            apply mul_left_cancel₀ hspec_m.1
            rw [EuclideanDomain.mul_div_cancel' hspec_m.1 hspec_m.2.1, ha1_fac, ← hu_d]; ring
          have ha2d_eq : (cantorNeg45 E').1 / p5cs_d D (cantorNeg45 E') = (u_d : Polynomial ℚ) := by
            apply mul_left_cancel₀ hspec_m.1
            rw [EuclideanDomain.mul_div_cancel' hspec_m.1 hspec_m.2.2.1]
            change Polynomial.X - Polynomial.C v = _; exact hu_d.symm
          have hh1 : D.1 / p5cs_d D (cantorNeg45 E') ∣ Polynomial.C (D.2.eval u) - D.2 := by
            rw [ha1d_eq]
            have hxu : Polynomial.X - Polynomial.C u ∣ Polynomial.C (D.2.eval u) - D.2 := by
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
                  Polynomial.eval_C, sub_self]
            rcases hxu with ⟨w, hw⟩
            refine ⟨((u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * w, ?_⟩
            have h1 : (u_d : Polynomial ℚ) * ((u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) = 1 :=
                Units.mul_inv u_d
            calc Polynomial.C (D.2.eval u) - D.2 = (Polynomial.X - Polynomial.C u) * w := hw
              _ = 1 * ((Polynomial.X - Polynomial.C u) * w) := (one_mul _).symm
              _ = ((u_d : Polynomial ℚ) * ((u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) *
                ((Polynomial.X - Polynomial.C u) * w) := by rw [h1]
              _ = (u_d : Polynomial ℚ) * (Polynomial.X - Polynomial.C u) *
                (((u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * w) := by ring
          have hh2 : (cantorNeg45 E').1 / p5cs_d D (cantorNeg45 E') ∣
              Polynomial.C (D.2.eval u) - (cantorNeg45 E').2 := by
            rw [ha2d_eq]; exact u_d.isUnit.dvd
          have hhF : p5cs_a3 D (cantorNeg45 E') ∣ curvePoly45 ℚ - Polynomial.C (D.2.eval u) ^ 2 :=
              by
            rw [ha3_m, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_C]
            have hroot : (curvePoly45 ℚ - D.2 ^ 2).eval u = 0 :=
              Polynomial.dvd_iff_isRoot.mp (dvd_trans ⟨Polynomial.X - Polynomial.C v,
                by rw [ha1_fac]; ring⟩ hD.2.2.2)
            simp only [Polynomial.eval_sub, Polynomial.eval_pow] at hroot
            exact hroot
          have hu := p5cs_cantor_b3_unique D (cantorNeg45 E') hD (p5cs_isMumfordRed45_neg hE')
            (Polynomial.C (D.2.eval u)) hh1 hh2 hhF
          rw [ha3_m, Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_C] at hu
          exact hu.symm
        rw [p5cs_cantorAdd45_eq, ha3_m, hb3_m, if_pos (by rw [Polynomial.natDegree_X_sub_C]; omega)]
      by_cases huv : u = v
      · have ha1_sq : D.1 = (Polynomial.X - Polynomial.C v) ^ 2 := by rw [ha1_fac, huv, sq]
        have hdbl :=
            j45_biquad_deg2_deg1_shared_double_algebra D.1 D.2 hredD hdegD v y' hy' hy'_ne ha1_sq
            hb1_v
        dsimp only at hdbl
        rcases hdbl with ⟨_, ⟨hd_ne, hprod⟩, hH_f, ⟨hH1, hH2, hHF⟩, _, hbiquad⟩
        have hzp := hdeg3_red D E' hD hE' (3 * v) (3 * v ^ 2) (v ^ 3) (8 * y' ^ 3) _ _ _ _
          hd_unit_p hd_ne hprod hH_f hH1 hH2 hHF
        have hzm : ∀ i : Fin 4, S ![0, 1, v, v ^ 2] i =
            1 * kummerVec45 (cantorAdd45 D (cantorNeg45 E')) i := by
          intro i; rw [one_mul, hsub_eq, huv, hb1_v]
          have h1 : kummerVec45 (Polynomial.X - Polynomial.C v, Polynomial.C y') =
              kummerVec45 E' := rfl
          rw [h1, ← hSY_E']
        have hFv_ne : (curvePoly45 ℚ).eval v ≠ 0 := hno_root v
        exact h_transfer D E' (rkummerRat45 D.1 D.2) ![0, 1, v, v ^ 2] _ ![0, 1, v, v ^ 2]
          (5 * (8 * y' ^ 3) ^ 2) 1 (400 * ((curvePoly45 ℚ).eval v) ^ 2)
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_ne))
          one_ne_zero
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hFv_ne))
          hSX_D hSY_E' hzp hzm hbiquad
      · have hdist :=
          j45_biquad_deg2_deg1_shared_distinct_scaled_algebra D.1 D.2 hredD hdegD u v y' huv hy'
          hy'_ne ha1_fac hb1_v
        dsimp only at hdist
        rcases hdist with ⟨_, ⟨hd_ne, hprod⟩, hH_f, ⟨hH1, hH2, hHF⟩, _, hbiquad⟩
        have hzp := hdeg3_red D E' hD hE' (u + 2 * v) (2 * u * v + v ^ 2) (u * v ^ 2)
          (2 * y' * (u - v) ^ 2) _ _ _ _ hd_unit_p hd_ne hprod hH_f hH1 hH2 hHF
        have hzm : ∀ i : Fin 4, S ![0, 1, u, u ^ 2] i =
            1 * kummerVec45 (cantorAdd45 D (cantorNeg45 E')) i := by
          intro i; rw [one_mul, hsub_eq]
          have hdeg_u : (Polynomial.X - Polynomial.C u).natDegree = 1 :=
              Polynomial.natDegree_X_sub_C u
          have hc0_u : -(Polynomial.X - Polynomial.C u).coeff 0 = u := by
            simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]; ring
          have hrat_u : rkummerRat45 (Polynomial.X - Polynomial.C u) (Polynomial.C (D.2.eval u)) =
              ![0, 1, u, u ^ 2] := by
            dsimp only [rkummerRat45]
            simp only [hdeg_u, Nat.one_ne_zero, ↓reduceIte, hc0_u]
          rw [← hrat_u]
          exact congrFun (hS_rat _ _ (Or.inl hdeg_u)) i
        exact h_transfer D E' (rkummerRat45 D.1 D.2) ![0, 1, v, v ^ 2] _ ![0, 1, u, u ^ 2]
          (5 * (2 * y' * (u - v) ^ 2) ^ 2) 1 (25 * (u - v) ^ 4)
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_ne))
          one_ne_zero
          (mul_ne_zero (by norm_num) (pow_ne_zero 4 (sub_ne_zero.mpr huv)))
          hSX_D hSY_E' hzp hzm hbiquad
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb1_v_sq with hb_pos | hb_neg
    · rw [hE_eq]
      exact hshared_main y₂ hy2 hy2_ne hb_pos (hE_eq ▸ hE)
    · apply hneg_E D E
      have hEneg_eq : cantorNeg45 E = (Polynomial.X - Polynomial.C v, Polynomial.C (-y₂)) := by
        rw [hE_eq]; exact Prod.ext rfl Polynomial.C_neg.symm
      rw [hEneg_eq]
      exact hshared_main (-y₂) (by rw [neg_sq]; exact hy2) (neg_ne_zero.mpr hy2_ne) hb_neg
        (hEneg_eq ▸ p5cs_isMumfordRed45_neg hE)

end SingmastersConjecture
