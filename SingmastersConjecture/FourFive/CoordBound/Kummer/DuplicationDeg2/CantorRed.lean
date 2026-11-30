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
# Degree-2 Cantor Doubling Reduction (Pillar 5)

Proves `kummer45_dup_deg2_cantor_red`: nonvanishing of the doubling resultant `D_h`, Hensel lift
`H_num`, and degree-4 → degree-≤2 reduction for `cantorAdd45 D D`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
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
  have irred_polyF45 : Irreducible (polyF45 ℚ) := by
    clear * -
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
  have polyMonic45_eq_of_assoc :
      ∀ {p q : Polynomial ℚ}, p ≠ 0 → Associated p q → polyMonic45 p = polyMonic45 q := by
    clear * -
    intro p q _ hass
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
  have polyMonic45_of_monic : ∀ {p : Polynomial ℚ}, p.Monic → polyMonic45 p = p := by
    clear * -
    intro p hp
    dsimp only [polyMonic45]
    rw [hp.leadingCoeff, inv_one, map_one, one_mul]
  have polyMonic45_C_mul :
      ∀ {c : ℚ}, c ≠ 0 → ∀ {p : Polynomial ℚ}, p.Monic →
        polyMonic45 (Polynomial.C c * p) = p := by
    clear * - polyMonic45_eq_of_assoc polyMonic45_of_monic
    intro c hc p hp
    have hne : Polynomial.C c * p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hp.ne_zero
    have hu : IsUnit (Polynomial.C c) :=
      Polynomial.isUnit_iff.mpr ⟨c, isUnit_iff_ne_zero.mpr hc, rfl⟩
    have hass : Associated (Polynomial.C c * p) p := by
      refine ⟨hu.unit⁻¹, ?_⟩
      calc Polynomial.C c * p * ((hu.unit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)
          = (((hu.unit : (Polynomial ℚ)ˣ) : Polynomial ℚ) *
              ((hu.unit⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) * p := by
            simp only [IsUnit.unit_spec]; ring
        _ = 1 * p := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        _ = p := one_mul p
    rw [polyMonic45_eq_of_assoc hne hass, polyMonic45_of_monic hp]
  set a : Polynomial ℚ := D.1
  set b : Polynomial ℚ := D.2
  have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
    have ha2 : a.coeff 2 = 1 := by rw [← hdeg]; exact hD.1.coeff_natDegree
    ext n
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n
      · simp [s₂, a]
      · simp [s₁, a]
      · simp [ha2]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
    have ha_deg : a.degree = (2 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hD.1.ne_zero, hdeg]
    have hb_lt2 : b.degree < (2 : ℕ) := ha_deg ▸ hD.2.2.1
    have hb_coeff_zero := (Polynomial.degree_lt_iff_coeff_zero b 2).mp hb_lt2
    ext n
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [b₀, b]
      · simp [b₁, b]
    · rw [hb_coeff_zero n hn]
      simp [Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ n by omega, show n ≠ 0 by omega]
  set E₃ : ℚ := 2 * s₁ * s₂
  set E₄ : ℚ := s₂ ^ 2
  have ha2_eq : a ^ 2 = Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
      Polynomial.C E₂ * Polynomial.X ^ 2 -
      Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄ := by
    rw [ha_eq]
    dsimp only [E₁, E₂, E₃, E₄]
    simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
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
    dsimp only [q_poly, R₁, R₀, A₁, A₀]
    simp only [curvePoly45, polyF45,
      Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, map_ofNat]
    ring
  have hrem_zero : Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ = 0 := by
    have hdvd : a ∣ Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
      rw [← hF_rem]
      exact dvd_sub hD.2.2.2 (dvd_mul_right a q_poly)
    have hdeg_lt : (Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀).degree < a.degree := by
      have ha_deg : a.degree = (2 : ℕ) := by
        rw [Polynomial.degree_eq_natDegree hD.1.ne_zero, hdeg]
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
  have hR1 : 2 * b₁ * b₀ =
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 - s₁ * b₁ ^ 2 := by
    dsimp only [R₁, A₁] at hR1_zero
    linarith only [hR1_zero]
  have hR0 : b₀ ^ 2 = -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2 := by
    dsimp only [R₀, A₀] at hR0_zero
    linarith only [hR0_zero]
  have hF_eq : curvePoly45 ℚ = b ^ 2 + a * q_poly := by
    have h0 : curvePoly45 ℚ - b ^ 2 - a * q_poly = 0 := hF_rem.trans hrem_zero
    linear_combination h0
  have hNb_ne : N_b ≠ 0 := by
    intro hNb0
    have hf_deg : (polyF45 ℚ).natDegree = 5 := by rw [polyF45]; compute_degree!
    by_cases hb1 : b₁ = 0
    · have hb0_sq : b₀ ^ 2 = 0 := by
        have h : N_b = b₀ ^ 2 := by dsimp only [N_b]; rw [hb1]; ring
        rw [← h, hNb0]
      have hb0 : b₀ = 0 := sq_eq_zero_iff.mp hb0_sq
      have hb_zero : b = 0 := by rw [hb_eq, hb1, hb0]; simp
      have ha_dvd_F : a ∣ curvePoly45 ℚ := by simpa [hb_zero] using hD.2.2.2
      rcases ha_dvd_F with ⟨g, hg⟩
      have ha_dvd_f : polyF45 ℚ = a * (Polynomial.C (1 / 5 : ℚ) * g) := by
        have h5 : curvePoly45 ℚ = Polynomial.C 5 * polyF45 ℚ := rfl
        have hmul := congrArg (fun p : Polynomial ℚ => Polynomial.C (1 / 5 : ℚ) * p) hg
        rw [h5] at hmul
        calc polyF45 ℚ = Polynomial.C (1 / 5 : ℚ) * (Polynomial.C 5 * polyF45 ℚ) := by
              rw [← mul_assoc, ← Polynomial.C_mul]; norm_num
          _ = Polynomial.C (1 / 5 : ℚ) * (a * g) := hmul
          _ = a * (Polynomial.C (1 / 5 : ℚ) * g) := by ring
      rcases irred_polyF45.isUnit_or_isUnit ha_dvd_f with hua | hug
      · have := Polynomial.natDegree_eq_zero_of_isUnit hua; omega
      · have hg0 : Polynomial.C (1 / 5 : ℚ) * g ≠ 0 := by
          intro h0; rw [h0, mul_zero] at ha_dvd_f; rw [ha_dvd_f,
            Polynomial.natDegree_zero] at hf_deg; omega
        have hdeg_mul := congrArg Polynomial.natDegree ha_dvd_f
        rw [hf_deg, Polynomial.natDegree_mul hD.1.ne_zero hg0, hdeg,
          Polynomial.natDegree_eq_zero_of_isUnit hug] at hdeg_mul
        omega
    · set r : ℚ := -b₀ / b₁
      have hb_eval : b.eval r = 0 := by
        rw [hb_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            r]
        field_simp [hb1]; ring
      have ha_eval : a.eval r = 0 := by
        rw [ha_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
        have hnum : (-b₀ / b₁) ^ 2 - s₁ * (-b₀ / b₁) + s₂ = N_b / b₁ ^ 2 := by
          dsimp only [N_b]; field_simp [hb1]; ring
        rw [hnum, hNb0, zero_div]
      have hf_eval : (polyF45 ℚ).eval r = 0 := by
        have hev := congrArg (Polynomial.eval r) hF_eq
        simp only [curvePoly45, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add,
          Polynomial.eval_pow, hb_eval, ha_eval, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_mul, add_zero] at hev
        linarith only [hev]
      rcases Polynomial.dvd_iff_isRoot.mpr hf_eval with ⟨g, hg⟩
      rcases irred_polyF45.isUnit_or_isUnit hg with hur | hug
      · have := Polynomial.natDegree_eq_zero_of_isUnit hur
        rw [Polynomial.natDegree_X_sub_C] at this; omega
      · have hg0 : g ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hg; rw [hg, Polynomial.natDegree_zero] at hf_deg; omega
        have hdeg_mul := congrArg Polynomial.natDegree hg
        rw [hf_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hg0,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hug] at hdeg_mul
        omega
  have hDh_ne : D_h ≠ 0 := mul_ne_zero (by norm_num) hNb_ne
  have hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) := by dsimp only [x₄]; ring
  have hK : kummerQuartic45 ![1, s₁, s₂, 5 * x₄] = 0 := by
    have h_id : kummerQuartic45 ![1, s₁, s₂, 5 * x₄] =
        R₁ ^ 2 + 4 * b₁ * b₀ * R₁ - 4 * b₁ ^ 2 * R₀ := by
      dsimp only [kummerQuartic45, R₁, R₀, A₁, A₀, x₄]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [h_id, hR1_zero, hR0_zero]; ring
  set c₀ : ℚ :=
    2 * b₀ ^ 3 + 2 * b₀ ^ 2 * b₁ * s₁ + b₀ * b₁ ^ 2 * s₂ + 5 * b₀ * s₁ ^ 3 * s₂ -
      20 * b₀ * s₁ * s₂ ^ 2 - 25 * b₀ * s₁ * s₂ - b₁ ^ 3 * s₁ * s₂ +
      5 * b₁ * s₁ ^ 4 * s₂ - 5 * b₁ * s₁ ^ 2 * s₂ ^ 2 - 25 * b₁ * s₁ ^ 2 * s₂ -
      10 * b₁ * s₂ ^ 3 - 25 * b₁ * s₂ ^ 2
  set H_num : Polynomial ℚ :=
    Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  set qr₁ : ℚ := 15 * s₁ ^ 2 - 10 * s₂ - 25
  set qr₀ : ℚ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 20 * s₁ * s₂ - 25 * s₁
  set q_div : Polynomial ℚ := Polynomial.C 5 * Polynomial.X + Polynomial.C (10 * s₁)
  set q_rem : Polynomial ℚ := Polynomial.C qr₁ * Polynomial.X + Polynomial.C qr₀
  set L : Polynomial ℚ := -Polynomial.C b₁ * Polynomial.X + Polynomial.C (b₁ * s₁ + b₀)
  set w₀ : ℚ := -b₁ * qr₁
  set nh₁ : ℚ :=
    15 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ - 25 * b₀ + b₁ ^ 3 - 5 * b₁ * s₁ ^ 3 +
      20 * b₁ * s₁ * s₂ + 25 * b₁ * s₁
  set nh₀ : ℚ :=
    -b₀ * b₁ ^ 2 + b₀ * (5 * s₁ ^ 3 - 20 * s₁ * s₂ - 25 * s₁) - b₁ ^ 3 * s₁ +
      b₁ * (5 * s₁ ^ 4 - 5 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 - 10 * s₂ ^ 2 - 25 * s₂)
  set n_h : Polynomial ℚ := Polynomial.C nh₁ * Polynomial.X + Polynomial.C nh₀
  have hq_poly_eq : q_poly = a * q_div + q_rem := by
    rw [ha_eq]
    dsimp only [q_poly, q_div, q_rem, qr₁, qr₀]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, map_ofNat]
    ring
  have hLb : L * b = -Polynomial.C (b₁ ^ 2) * a + Polynomial.C N_b := by
    rw [ha_eq, hb_eq]
    dsimp only [L, N_b]
    simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hLq : L * q_rem = a * Polynomial.C w₀ + n_h := by
    rw [ha_eq]
    dsimp only [L, q_rem, w₀, n_h, qr₁, qr₀, nh₁, nh₀]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, map_ofNat]
    ring
  have hc3 : c₃ = nh₁ := rfl
  have hc2 : c₂ = nh₀ - s₁ * nh₁ := by dsimp only [c₂, nh₀, nh₁]; ring
  have hc1 : c₁ = D_h * b₁ + s₂ * nh₁ - s₁ * nh₀ := by dsimp only [c₁, D_h, N_b, nh₁, nh₀]; ring
  have hc0 : c₀ = D_h * b₀ + s₂ * nh₀ := by dsimp only [c₀, D_h, N_b, nh₀]; ring
  have hH_abstract : ∀ (D' s₁' s₂' b₁' b₀' nh₁' nh₀' : ℚ),
      Polynomial.C nh₁' * Polynomial.X ^ 3 + Polynomial.C (nh₀' - s₁' * nh₁') * Polynomial.X ^ 2 +
        Polynomial.C (D' * b₁' + s₂' * nh₁' - s₁' * nh₀') * Polynomial.X +
        Polynomial.C (D' * b₀' + s₂' * nh₀') =
      Polynomial.C D' * (Polynomial.C b₁' * Polynomial.X + Polynomial.C b₀') +
        (Polynomial.X ^ 2 - Polynomial.C s₁' * Polynomial.X + Polynomial.C s₂') *
          (Polynomial.C nh₁' * Polynomial.X + Polynomial.C nh₀') := by
    clear * -
    intro D' s₁' s₂' b₁' b₀' nh₁' nh₀'
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
    ring
  have hH_eq : H_num = Polynomial.C D_h * b + a * n_h := by
    rw [ha_eq, hb_eq]
    dsimp only [H_num, n_h]
    rw [hc3, hc2, hc1, hc0]
    exact hH_abstract D_h s₁ s₂ b₁ b₀ nh₁ nh₀
  have hdiv_Hb : a ∣ H_num - Polynomial.C D_h * b := ⟨n_h, by linear_combination hH_eq⟩
  set Q_quad : Polynomial ℚ :=
    n_h ^ 2 - 2 * Polynomial.C D_h *
      (Polynomial.C (b₁ ^ 2) * q_rem + b * Polynomial.C w₀ + Polynomial.C N_b * q_div)
  have hfac_struct : H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ = a ^ 2 * Q_quad := by
    have hD_eq : Polynomial.C D_h = 2 * Polynomial.C N_b := by
      dsimp only [D_h]; simp only [Polynomial.C_mul, map_ofNat]
    have hbn : b * n_h - Polynomial.C N_b * q_rem =
        -a * (Polynomial.C (b₁ ^ 2) * q_rem + b * Polynomial.C w₀) := by
      have h0 : L * b * q_rem - b * (L * q_rem) = 0 := by ring
      rw [hLb, hLq] at h0; linear_combination -h0
    calc H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ
        = (Polynomial.C D_h * b + a * n_h) ^ 2 -
            Polynomial.C D_h ^ 2 * (b ^ 2 + a * (a * q_div + q_rem)) := by
          rw [hH_eq, hF_eq, hq_poly_eq]
      _ = a * (a * n_h ^ 2 + Polynomial.C D_h *
            (2 * (b * n_h) - Polynomial.C D_h * q_rem - Polynomial.C D_h * a * q_div)) := by ring
      _ = a * (a * n_h ^ 2 + 2 * Polynomial.C D_h *
            (b * n_h - Polynomial.C N_b * q_rem - Polynomial.C N_b * a * q_div)) := by
              rw [hD_eq]; ring
      _ = a * (a * n_h ^ 2 + 2 * Polynomial.C D_h *
            (-a * (Polynomial.C (b₁ ^ 2) * q_rem + b * Polynomial.C w₀) -
              Polynomial.C N_b * a * q_div)) := by rw [hbn]
      _ = a ^ 2 * Q_quad := by dsimp only [Q_quad]; ring
  set q₂ : ℚ := nh₁ ^ 2
  set q₁ : ℚ := 2 * nh₁ * nh₀ - 2 * D_h * (b₁ ^ 2 * qr₁ + b₁ * w₀ + 5 * N_b)
  set q₀ : ℚ := nh₀ ^ 2 - 2 * D_h * (b₁ ^ 2 * qr₀ + b₀ * w₀ + 10 * N_b * s₁)
  have hQ_abstract : ∀ (D' N' nh₁' nh₀' b₁' b₀' qr₁' qr₀' w₀' s₁' : ℚ),
      (Polynomial.C nh₁' * Polynomial.X + Polynomial.C nh₀') ^ 2 -
        2 * Polynomial.C D' *
          (Polynomial.C (b₁' ^ 2) * (Polynomial.C qr₁' * Polynomial.X + Polynomial.C qr₀') +
            (Polynomial.C b₁' * Polynomial.X + Polynomial.C b₀') * Polynomial.C w₀' +
            Polynomial.C N' * (Polynomial.C 5 * Polynomial.X + Polynomial.C (10 * s₁'))) =
      Polynomial.C (nh₁' ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * nh₁' * nh₀' - 2 * D' * (b₁' ^ 2 * qr₁' + b₁' * w₀' + 5 * N')) *
          Polynomial.X +
        Polynomial.C (nh₀' ^ 2 - 2 * D' * (b₁' ^ 2 * qr₀' + b₀' * w₀' + 10 * N' * s₁')) := by
    clear * -
    intro D' N' nh₁' nh₀' b₁' b₀' qr₁' qr₀' w₀' s₁'
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  have hQ_eq : Q_quad =
      Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀ := by
    dsimp only [Q_quad, n_h, q_rem, q_div, q₂, q₁, q₀]
    rw [hb_eq]
    exact hQ_abstract D_h N_b nh₁ nh₀ b₁ b₀ qr₁ qr₀ w₀ s₁
  have hmatch_abstract :
      ∀ (D' E₁' E₂' E₃' E₄' c₃' c₂' c₁' c₀' q₂' q₁' q₀' z₁' z₂' z₃' : ℚ),
        z₁' = c₃' ^ 2 →
        z₂' = 5 * D' ^ 2 - 2 * c₃' * c₂' - E₁' * c₃' ^ 2 →
        z₃' = c₂' ^ 2 + 2 * c₃' * c₁' - E₁' * z₂' - E₂' * c₃' ^ 2 →
        (Polynomial.C c₃' * Polynomial.X ^ 3 + Polynomial.C c₂' * Polynomial.X ^ 2 +
          Polynomial.C c₁' * Polynomial.X + Polynomial.C c₀') ^ 2 -
        Polynomial.C D' ^ 2 * curvePoly45 ℚ =
        (Polynomial.X ^ 4 - Polynomial.C E₁' * Polynomial.X ^ 3 +
          Polynomial.C E₂' * Polynomial.X ^ 2 - Polynomial.C E₃' * Polynomial.X +
          Polynomial.C E₄') *
        (Polynomial.C q₂' * Polynomial.X ^ 2 + Polynomial.C q₁' * Polynomial.X + Polynomial.C q₀') →
        Polynomial.C q₂' * Polynomial.X ^ 2 + Polynomial.C q₁' * Polynomial.X + Polynomial.C q₀' =
          Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
            Polynomial.C z₃' := by
    clear * -
    intro D' E₁' E₂' E₃' E₄' c₃' c₂' c₁' c₀' q₂' q₁' q₀' z₁' z₂' z₃' hz1' hz2' hz3' heq
    have hlhs :
        (Polynomial.C c₃' * Polynomial.X ^ 3 + Polynomial.C c₂' * Polynomial.X ^ 2 +
          Polynomial.C c₁' * Polynomial.X + Polynomial.C c₀') ^ 2 -
        Polynomial.C D' ^ 2 * curvePoly45 ℚ =
        Polynomial.C (c₃' ^ 2) * Polynomial.X ^ 6 +
        Polynomial.C (2 * c₃' * c₂' - 5 * D' ^ 2) * Polynomial.X ^ 5 +
        Polynomial.C (c₂' ^ 2 + 2 * c₃' * c₁') * Polynomial.X ^ 4 +
        Polynomial.C (2 * c₃' * c₀' + 2 * c₂' * c₁' + 25 * D' ^ 2) * Polynomial.X ^ 3 +
        Polynomial.C (c₁' ^ 2 + 2 * c₂' * c₀') * Polynomial.X ^ 2 +
        Polynomial.C (2 * c₁' * c₀' - 20 * D' ^ 2) * Polynomial.X +
        Polynomial.C (c₀' ^ 2 - 25 * D' ^ 2) := by
      conv_lhs =>
        simp only [curvePoly45, polyF45,
          Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
          Polynomial.C_pow, map_ofNat]
      conv_rhs =>
        simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
          Polynomial.C_pow, map_ofNat]
      ring
    have hrhs :
        (Polynomial.X ^ 4 - Polynomial.C E₁' * Polynomial.X ^ 3 +
          Polynomial.C E₂' * Polynomial.X ^ 2 - Polynomial.C E₃' * Polynomial.X +
          Polynomial.C E₄') *
        (Polynomial.C q₂' * Polynomial.X ^ 2 + Polynomial.C q₁' * Polynomial.X + Polynomial.C q₀') =
        Polynomial.C q₂' * Polynomial.X ^ 6 +
        Polynomial.C (q₁' - E₁' * q₂') * Polynomial.X ^ 5 +
        Polynomial.C (q₀' - E₁' * q₁' + E₂' * q₂') * Polynomial.X ^ 4 +
        Polynomial.C (-E₁' * q₀' + E₂' * q₁' - E₃' * q₂') * Polynomial.X ^ 3 +
        Polynomial.C (E₂' * q₀' - E₃' * q₁' + E₄' * q₂') * Polynomial.X ^ 2 +
        Polynomial.C (-E₃' * q₀' + E₄' * q₁') * Polynomial.X +
        Polynomial.C (E₄' * q₀') := by
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg]
      ring
    have hpoly_match :
        (Polynomial.C (c₃' ^ 2) * Polynomial.X ^ 6 +
         Polynomial.C (2 * c₃' * c₂' - 5 * D' ^ 2) * Polynomial.X ^ 5 +
         Polynomial.C (c₂' ^ 2 + 2 * c₃' * c₁') * Polynomial.X ^ 4 +
         Polynomial.C (2 * c₃' * c₀' + 2 * c₂' * c₁' + 25 * D' ^ 2) * Polynomial.X ^ 3 +
         Polynomial.C (c₁' ^ 2 + 2 * c₂' * c₀') * Polynomial.X ^ 2 +
         Polynomial.C (2 * c₁' * c₀' - 20 * D' ^ 2) * Polynomial.X +
         Polynomial.C (c₀' ^ 2 - 25 * D' ^ 2)) =
        (Polynomial.C q₂' * Polynomial.X ^ 6 +
         Polynomial.C (q₁' - E₁' * q₂') * Polynomial.X ^ 5 +
         Polynomial.C (q₀' - E₁' * q₁' + E₂' * q₂') * Polynomial.X ^ 4 +
         Polynomial.C (-E₁' * q₀' + E₂' * q₁' - E₃' * q₂') * Polynomial.X ^ 3 +
         Polynomial.C (E₂' * q₀' - E₃' * q₁' + E₄' * q₂') * Polynomial.X ^ 2 +
         Polynomial.C (-E₃' * q₀' + E₄' * q₁') * Polynomial.X +
         Polynomial.C (E₄' * q₀')) := by
      rw [← hlhs, ← hrhs]; exact heq
    have hc6 : c₃' ^ 2 = q₂' := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 6) hpoly_match
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; exact h
    have hc5 : 2 * c₃' * c₂' - 5 * D' ^ 2 = q₁' - E₁' * q₂' := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 5) hpoly_match
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; exact h
    have hc4 : c₂' ^ 2 + 2 * c₃' * c₁' = q₀' - E₁' * q₁' + E₂' * q₂' := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 4) hpoly_match
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h; exact h
    have hq2_eq : q₂' = z₁' := by rw [hz1']; exact hc6.symm
    have hq1_eq : q₁' = -z₂' := by rw [hz2']; linear_combination hc5.symm + E₁' * hc6.symm
    have hq0_eq : q₀' = z₃' := by
      rw [hz3']; linear_combination hc4.symm + E₁' * hq1_eq - E₂' * hc6.symm
    rw [hq2_eq, hq1_eq, hq0_eq, Polynomial.C_neg]; ring
  have hmatch_z : Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X +
      Polynomial.C q₀ =
      Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X + Polynomial.C z₃ := by
    apply hmatch_abstract D_h E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ q₂ q₁ q₀ z₁ z₂ z₃ rfl rfl rfl
    dsimp only [H_num] at hfac_struct
    rw [← ha2_eq, ← hQ_eq]; exact hfac_struct
  have hfac_H : H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ =
      a ^ 2 * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
        Polynomial.C z₃) := by
    rw [hfac_struct, hQ_eq, hmatch_z]
  have hdeg4_red_gen :
      ∀ (E₁' E₂' E₃' E₄' c₃' c₂' c₁' c₀' D' z₁' z₂' z₃' W' rest' z₄' : ℚ),
        D' ≠ 0 →
        z₁' = c₃' ^ 2 →
        z₂' = 5 * D' ^ 2 - 2 * c₃' * c₂' - E₁' * c₃' ^ 2 →
        z₃' = c₂' ^ 2 + 2 * c₃' * c₁' - E₁' * z₂' - E₂' * c₃' ^ 2 →
        W' = E₁' * c₂' * c₃' + E₂' * c₃' ^ 2 - c₁' * c₃' + c₂' ^ 2 →
        rest' = -E₁' * E₂' * c₃' ^ 2 - E₁' * c₂' ^ 2 - 5 * E₁' * c₃' ^ 2 + 5 * E₂' * D' ^ 2 -
          4 * E₂' * c₂' * c₃' + 25 * D' ^ 2 + 2 * c₁' * c₂' - 10 * c₂' * c₃' →
        z₄' = W' ^ 2 / (5 * D' ^ 2) + rest' →
        (Polynomial.C c₃' * Polynomial.X ^ 3 + Polynomial.C c₂' * Polynomial.X ^ 2 +
          Polynomial.C c₁' * Polynomial.X + Polynomial.C c₀') ^ 2 -
          Polynomial.C D' ^ 2 * curvePoly45 ℚ =
          (Polynomial.X ^ 4 - Polynomial.C E₁' * Polynomial.X ^ 3 +
            Polynomial.C E₂' * Polynomial.X ^ 2 - Polynomial.C E₃' * Polynomial.X +
            Polynomial.C E₄') *
          (Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
            Polynomial.C z₃') →
        ∃ (a_red : Polynomial ℚ) (ℓ μ : ℚ),
          a_red.Monic ∧ a_red.natDegree ≤ 2 ∧ ℓ ≠ 0 ∧ μ ≠ 0 ∧
          (Polynomial.C D'⁻¹ *
            (Polynomial.C c₃' * Polynomial.X ^ 3 + Polynomial.C c₂' * Polynomial.X ^ 2 +
              Polynomial.C c₁' * Polynomial.X + Polynomial.C c₀')) ^ 2 - curvePoly45 ℚ =
            (Polynomial.X ^ 4 - Polynomial.C E₁' * Polynomial.X ^ 3 +
              Polynomial.C E₂' * Polynomial.X ^ 2 - Polynomial.C E₃' * Polynomial.X +
              Polynomial.C E₄') * (Polynomial.C ℓ * a_red) ∧
          ∀ i : Fin 4,
            (![z₁', z₂', z₃', 5 * z₄'] : Fin 4 → ℚ) i =
              μ * kummerVec45 (a_red,
                -(Polynomial.C D'⁻¹ *
                  (Polynomial.C c₃' * Polynomial.X ^ 3 + Polynomial.C c₂' * Polynomial.X ^ 2 +
                    Polynomial.C c₁' * Polynomial.X + Polynomial.C c₀')) %ₘ a_red) i := by
    clear * -
    intro E₁' E₂' E₃' E₄' c₃' c₂' c₁' c₀' D' z₁' z₂' z₃' W' rest' z₄'
      hD' hz1' hz2' hz3' hW' hrest' hz4' h_eq
    set A : Polynomial ℚ :=
      Polynomial.X ^ 4 - Polynomial.C E₁' * Polynomial.X ^ 3 +
        Polynomial.C E₂' * Polynomial.X ^ 2 - Polynomial.C E₃' * Polynomial.X + Polynomial.C E₄'
    set H_num' : Polynomial ℚ :=
      Polynomial.C c₃' * Polynomial.X ^ 3 + Polynomial.C c₂' * Polynomial.X ^ 2 +
        Polynomial.C c₁' * Polynomial.X + Polynomial.C c₀'
    set H' : Polynomial ℚ := Polynomial.C D'⁻¹ * H_num'
    set z : Fin 4 → ℚ := ![z₁', z₂', z₃', 5 * z₄']
    have hDinv_sq : D'⁻¹ ^ 2 * D' ^ 2 = 1 := by field_simp [hD']
    have hC_Dinv : Polynomial.C (D'⁻¹ ^ 2) * Polynomial.C D' ^ 2 = (1 : Polynomial ℚ) := by
      rw [← map_pow, ← map_mul, hDinv_sq, map_one]
    have h_rescaled :
        H' ^ 2 - curvePoly45 ℚ =
          A * (Polynomial.C (D'⁻¹ ^ 2) *
            (Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
              Polynomial.C z₃')) := by
      have hmul := congrArg (fun p : Polynomial ℚ => Polynomial.C (D'⁻¹ ^ 2) * p) h_eq
      have hlhs : Polynomial.C (D'⁻¹ ^ 2) * (H_num' ^ 2 - Polynomial.C D' ^ 2 * curvePoly45 ℚ) =
          H' ^ 2 - curvePoly45 ℚ := by
        calc Polynomial.C (D'⁻¹ ^ 2) * (H_num' ^ 2 - Polynomial.C D' ^ 2 * curvePoly45 ℚ)
            = Polynomial.C (D'⁻¹ ^ 2) * H_num' ^ 2 -
                (Polynomial.C (D'⁻¹ ^ 2) * Polynomial.C D' ^ 2) * curvePoly45 ℚ := by ring
          _ = (Polynomial.C D'⁻¹ * H_num') ^ 2 - 1 * curvePoly45 ℚ := by
            rw [hC_Dinv, mul_pow, ← map_pow]
          _ = H' ^ 2 - curvePoly45 ℚ := by simp [H']
      have hrhs : Polynomial.C (D'⁻¹ ^ 2) *
            (A * (Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
              Polynomial.C z₃')) =
          A * (Polynomial.C (D'⁻¹ ^ 2) *
            (Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
              Polynomial.C z₃')) := by ring
      change Polynomial.C (D'⁻¹ ^ 2) * (H_num' ^ 2 - Polynomial.C D' ^ 2 * curvePoly45 ℚ) =
        Polynomial.C (D'⁻¹ ^ 2) *
          (A * (Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
            Polynomial.C z₃')) at hmul
      rw [hlhs, hrhs] at hmul
      exact hmul
    by_cases hc₃ : c₃' = 0
    · have hz₁_val : z₁' = 0 := by rw [hz1', hc₃]; ring
      have hz₂_val : z₂' = 5 * D' ^ 2 := by rw [hz2', hc₃]; ring
      have hz₂_ne : z₂' ≠ 0 := by rw [hz₂_val]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hD')
      let μ : ℚ := z₂'
      let ℓ : ℚ := -5
      let u' : ℚ := z₃' / z₂'
      let a_red : Polynomial ℚ := Polynomial.X - Polynomial.C u'
      have ha_monic : a_red.Monic := Polynomial.monic_X_sub_C u'
      have ha_deg1 : a_red.natDegree = 1 := Polynomial.natDegree_X_sub_C u'
      have ha_deg_le : a_red.natDegree ≤ 2 := by omega
      have hℓ_ne : ℓ ≠ 0 := by norm_num [ℓ]
      have hc1' : ℓ = -(D'⁻¹ ^ 2 * z₂') := by dsimp only [ℓ]; rw [hz₂_val]; field_simp [hD']
      have hc0' : (5 : ℚ) * u' = D'⁻¹ ^ 2 * z₃' := by
        dsimp only [u']; rw [hz₂_val]; field_simp [hD']
      have hfac_red : Polynomial.C ℓ * a_red =
          Polynomial.C (D'⁻¹ ^ 2) *
            (Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
              Polynomial.C z₃') := by
        dsimp only [a_red]
        rw [hz₁_val, map_zero, zero_mul, zero_sub]
        calc Polynomial.C ℓ * (Polynomial.X - Polynomial.C u')
            = Polynomial.C ℓ * Polynomial.X + Polynomial.C (5 * u') := by
                dsimp only [ℓ]; rw [map_neg, map_mul]; ring
          _ = Polynomial.C (-(D'⁻¹ ^ 2 * z₂')) * Polynomial.X + Polynomial.C (D'⁻¹ ^ 2 * z₃') := by
            rw [hc1', hc0']
          _ = Polynomial.C (D'⁻¹ ^ 2) * (-(Polynomial.C z₂' * Polynomial.X) + Polynomial.C z₃') :=
            by
                simp only [map_neg, map_mul]; ring
      have hHnum_eq : H_num' =
          Polynomial.C c₂' * Polynomial.X ^ 2 + Polynomial.C c₁' * Polynomial.X +
            Polynomial.C c₀' := by
        simp [H_num', hc₃]
      have hlhs_exp : H_num' ^ 2 - Polynomial.C D' ^ 2 * curvePoly45 ℚ =
          Polynomial.C (-5 * D' ^ 2) * Polynomial.X ^ 5 +
          Polynomial.C (c₂' ^ 2) * Polynomial.X ^ 4 +
          Polynomial.C (2 * c₁' * c₂' + 25 * D' ^ 2) * Polynomial.X ^ 3 +
          Polynomial.C (c₁' ^ 2 + 2 * c₀' * c₂') * Polynomial.X ^ 2 +
          Polynomial.C (2 * c₀' * c₁' - 20 * D' ^ 2) * Polynomial.X +
          Polynomial.C (c₀' ^ 2 - 25 * D' ^ 2) := by
        rw [hHnum_eq]
        simp only [curvePoly45, polyF45, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
        ring
      have hrhs_exp :
          A * (Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
            Polynomial.C z₃') =
          Polynomial.C (-z₂') * Polynomial.X ^ 5 +
          Polynomial.C (z₃' + E₁' * z₂') * Polynomial.X ^ 4 +
          Polynomial.C (-E₁' * z₃' - E₂' * z₂') * Polynomial.X ^ 3 +
          Polynomial.C (E₂' * z₃' + E₃' * z₂') * Polynomial.X ^ 2 +
          Polynomial.C (-E₃' * z₃' - E₄' * z₂') * Polynomial.X +
          Polynomial.C (E₄' * z₃') := by
        dsimp only [A]; rw [hz₁_val]
        simp only [map_zero, zero_mul, zero_sub, map_add, map_sub, map_mul, map_neg]
        ring
      have h_coeff3 := congrArg (fun p : Polynomial ℚ => p.coeff 3)
        (hlhs_exp.symm.trans (h_eq.trans hrhs_exp))
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h_coeff3
      norm_num at h_coeff3
      have h_x3 : -5 * D' ^ 2 * E₁' ^ 2 + 5 * D' ^ 2 * E₂' + 25 * D' ^ 2 + E₁' * c₂' ^ 2 +
          2 * c₁' * c₂' = 0 := by
        have hz₃_val : z₃' = c₂' ^ 2 - 5 * E₁' * D' ^ 2 := by rw [hz3', hc₃, hz₂_val]; ring
        rw [hz₂_val, hz₃_val] at h_coeff3; linarith only [h_coeff3]
      refine ⟨a_red, ℓ, μ, ha_monic, ha_deg_le, hℓ_ne, hz₂_ne, ?_, ?_⟩
      · rw [h_rescaled, hfac_red]
      · intro i
        have ha_coeff0 : -a_red.coeff 0 = u' := by simp [a_red]
        have hrk_eq : kummerVec45 (a_red, (-H') %ₘ a_red) = ![0, 1, u', 5 * u' ^ 2] := by
          simp [kummerVec45, ha_deg1, ha_coeff0]
        change z i = μ * kummerVec45 (a_red, (-H') %ₘ a_red) i
        rw [hrk_eq]
        fin_cases i
        · simp [z, hz₁_val]
        · simp [z, μ]
        · simp [z, μ, u']; field_simp [hz₂_ne]
        · change 5 * z₄' = μ * (5 * u' ^ 2)
          dsimp only [μ, u']
          rw [hz4', hW', hrest', hz3', hz2', hc₃]; field_simp [hD']
          linear_combination (25 * D' ^ 4) * h_x3
    · have hz₁_ne : z₁' ≠ 0 := by rw [hz1']; exact pow_ne_zero 2 hc₃
      let μ : ℚ := z₁'
      let ℓ : ℚ := z₁' / D' ^ 2
      let s₁' : ℚ := z₂' / z₁'
      let s₂' : ℚ := z₃' / z₁'
      let a_red : Polynomial ℚ :=
        Polynomial.X ^ 2 - Polynomial.C s₁' * Polynomial.X + Polynomial.C s₂'
      have hℓ_ne : ℓ ≠ 0 := div_ne_zero hz₁_ne (pow_ne_zero 2 hD')
      have ha_eq_add : a_red =
          Polynomial.X ^ 2 + (Polynomial.C (-s₁') * Polynomial.X + Polynomial.C s₂') := by
        dsimp only [a_red]; rw [map_neg]; ring
      have hqa_deg :
          (Polynomial.C (-s₁') * Polynomial.X + Polynomial.C s₂').degree < ((2 : ℕ) : WithBot ℕ) :=
            by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        rw [if_neg (by omega), if_neg (by omega)]; ring
      have ha_monic : a_red.Monic := by rw [ha_eq_add]; exact Polynomial.monic_X_pow_add hqa_deg
      have ha_deg_le : a_red.natDegree ≤ 2 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        simp only [a_red, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      have ha_coeff2 : a_red.coeff 2 = 1 := by simp [a_red]
      have ha_deg2 : a_red.natDegree = 2 :=
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ha_deg_le (by rw [ha_coeff2]; norm_num)
      have ha_deg_eq : a_red.degree = ((2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree ha_monic.ne_zero, ha_deg2]
      have hl1 : ℓ = D'⁻¹ ^ 2 * z₁' := by dsimp only [ℓ]; field_simp [hD']
      have hl2 : -(ℓ * s₁') = -(D'⁻¹ ^ 2 * z₂') := by dsimp only [ℓ, s₁']; field_simp [hD', hz₁_ne]
      have hl3 : ℓ * s₂' = D'⁻¹ ^ 2 * z₃' := by dsimp only [ℓ, s₂']; field_simp [hD', hz₁_ne]
      have hfac_red : Polynomial.C ℓ * a_red =
          Polynomial.C (D'⁻¹ ^ 2) *
            (Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
              Polynomial.C z₃') := by
        calc Polynomial.C ℓ * a_red
            = Polynomial.C ℓ * Polynomial.X ^ 2 + Polynomial.C (-(ℓ * s₁')) * Polynomial.X +
                Polynomial.C (ℓ * s₂') := by
              dsimp only [a_red]; simp only [map_neg, map_mul]; ring
          _ = Polynomial.C (D'⁻¹ ^ 2 * z₁') * Polynomial.X ^ 2 +
                Polynomial.C (-(D'⁻¹ ^ 2 * z₂')) * Polynomial.X + Polynomial.C (D'⁻¹ ^ 2 * z₃') :=
                  by
              rw [hl2, hl3, hl1]
          _ = Polynomial.C (D'⁻¹ ^ 2) *
                (Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
                  Polynomial.C z₃') := by
              simp only [map_neg, map_mul]; ring
      let q_H : Polynomial ℚ :=
        Polynomial.C (-(D'⁻¹ * c₃')) * Polynomial.X + Polynomial.C (-(D'⁻¹ * (c₃' * s₁' + c₂')))
      let r_H : Polynomial ℚ :=
        Polynomial.C (-(D'⁻¹ * (c₃' * (s₁' ^ 2 - s₂') + c₂' * s₁' + c₁'))) * Polynomial.X +
          Polynomial.C (-(D'⁻¹ * (c₀' - c₃' * s₁' * s₂' - c₂' * s₂')))
      have hdiv_id : -H' = a_red * q_H + r_H := by
        dsimp only [H', H_num', a_red, q_H, r_H]
        simp only [map_neg, map_add, map_sub, map_mul, map_pow]; ring
      have hrH_deg : r_H.degree < a_red.degree := by
        rw [ha_deg_eq, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        dsimp only [r_H]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        rw [if_neg (by omega), if_neg (by omega)]; ring
      have hmod_eq : (-H') %ₘ a_red = r_H := by
        rw [← sub_eq_zero]
        apply Polynomial.eq_zero_of_dvd_of_degree_lt
        · refine ⟨q_H - (-H') /ₘ a_red, ?_⟩
          have hsum : (-H') %ₘ a_red + a_red * ((-H') /ₘ a_red) = a_red * q_H + r_H :=
            (Polynomial.modByMonic_add_div (-H') a_red).trans hdiv_id
          calc (-H') %ₘ a_red - r_H
              = ((-H') %ₘ a_red + a_red * ((-H') /ₘ a_red)) - r_H - a_red * ((-H') /ₘ a_red) := by
                ring
            _ = (a_red * q_H + r_H) - r_H - a_red * ((-H') /ₘ a_red) := by rw [hsum]
            _ = a_red * (q_H - (-H') /ₘ a_red) := by ring
        · calc ((-H') %ₘ a_red - r_H).degree
              ≤ max ((-H') %ₘ a_red).degree r_H.degree := Polynomial.degree_sub_le _ _
            _ < a_red.degree := max_lt (Polynomial.degree_modByMonic_lt (-H') ha_monic) hrH_deg
      have ha_coeff1 : -a_red.coeff 1 = s₁' := by simp [a_red]
      have ha_coeff0 : a_red.coeff 0 = s₂' := by simp [a_red]
      have hrH_coeff1 : r_H.coeff 1 = -(D'⁻¹ * (c₃' * (s₁' ^ 2 - s₂') + c₂' * s₁' + c₁')) := by
        dsimp only [r_H]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      have hW_rel : c₃' ^ 3 * (c₃' * (s₁' ^ 2 - s₂') + c₂' * s₁' + c₁') =
          c₃' ^ 2 * W' + 5 * D' ^ 2 * (5 * D' ^ 2 - E₁' * c₃' ^ 2 - 3 * c₂' * c₃') := by
        dsimp only [s₁', s₂']; rw [hW', hz3', hz2', hz1']; field_simp [hc₃]; ring
      refine ⟨a_red, ℓ, μ, ha_monic, ha_deg_le, hℓ_ne, hz₁_ne, ?_, ?_⟩
      · rw [h_rescaled, hfac_red]
      · intro i
        change z i = μ * kummerVec45 (a_red, (-H') %ₘ a_red) i
        rw [hmod_eq]
        have hrk_eq : kummerVec45 (a_red, r_H) =
            ![1, s₁', s₂',
              (-(D'⁻¹ * (c₃' * (s₁' ^ 2 - s₂') + c₂' * s₁' + c₁'))) ^ 2 -
                5 * s₁' * (s₁' ^ 2 - s₂' - 5)] := by
          simp [kummerVec45, ha_deg2, ha_coeff1, ha_coeff0, hrH_coeff1]
        rw [hrk_eq]
        fin_cases i
        · simp [z, μ]
        · simp [z, μ, s₁']; field_simp [hz₁_ne]
        · simp [z, μ, s₂']; field_simp [hz₁_ne]
        · change 5 * z₄' = μ * ((-(D'⁻¹ * (c₃' * (s₁' ^ 2 - s₂') + c₂' * s₁' + c₁'))) ^ 2 -
              5 * s₁' * (s₁' ^ 2 - s₂' - 5))
          have hb1_sq : (-(D'⁻¹ * (c₃' * (s₁' ^ 2 - s₂') + c₂' * s₁' + c₁'))) ^ 2 =
              (c₃' ^ 2 * W' + 5 * D' ^ 2 * (5 * D' ^ 2 - E₁' * c₃' ^ 2 - 3 * c₂' * c₃')) ^ 2 /
                (D' ^ 2 * c₃' ^ 6) := by
            have hsq : c₃' ^ 6 * (c₃' * (s₁' ^ 2 - s₂') + c₂' * s₁' + c₁') ^ 2 =
                (c₃' ^ 2 * W' + 5 * D' ^ 2 * (5 * D' ^ 2 - E₁' * c₃' ^ 2 - 3 * c₂' * c₃')) ^ 2 := by
              calc c₃' ^ 6 * (c₃' * (s₁' ^ 2 - s₂') + c₂' * s₁' + c₁') ^ 2
                  = (c₃' ^ 3 * (c₃' * (s₁' ^ 2 - s₂') + c₂' * s₁' + c₁')) ^ 2 := by ring
                _ = (c₃' ^ 2 * W' + 5 * D' ^ 2 * (5 * D' ^ 2 - E₁' * c₃' ^ 2 -
                  3 * c₂' * c₃')) ^ 2 := by
                    rw [hW_rel]
            field_simp [hc₃, hD']; linarith only [hsq]
          rw [hb1_sq]
          dsimp only [μ, s₁', s₂']
          rw [hz4', hW', hrest', hz3', hz2', hz1']
          field_simp [hc₃, hD']; ring
  have hdeg4_red := hdeg4_red_gen E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D_h z₁ z₂ z₃ W rest z₄
    hDh_ne rfl rfl rfl rfl rfl rfl (by rw [← ha2_eq]; exact hfac_H)
  rcases hdeg4_red with ⟨a_red, ℓ, μ, ha_red_monic, _, hℓ_ne, hμ_ne, hfac_red, hz_kummer⟩
  set H : Polynomial ℚ := Polynomial.C D_h⁻¹ * H_num
  have hcop_a_2b : IsCoprime a (b + b) := by
    refine ⟨Polynomial.C (b₁ ^ 2 / N_b),
      Polynomial.C ((2 * N_b)⁻¹) * (-Polynomial.C b₁ * Polynomial.X + Polynomial.C (b₁ * s₁ + b₀)),
        ?_⟩
    have h1 : Polynomial.C (b₁ ^ 2 / N_b) * a +
        Polynomial.C ((2 * N_b)⁻¹) * (-Polynomial.C b₁ * Polynomial.X + Polynomial.C (b₁ * s₁ +
          b₀)) * (b + b) =
        Polynomial.C (b₁ ^ 2 / N_b) * a +
        Polynomial.C (N_b⁻¹) * ((-Polynomial.C b₁ * Polynomial.X + Polynomial.C (b₁ * s₁ +
          b₀)) * b) := by
      have h2 : Polynomial.C ((2 * N_b)⁻¹) * (2 : Polynomial ℚ) = Polynomial.C (N_b⁻¹) := by
        rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← map_mul]
        congr 1; field_simp [hNb_ne]
      calc Polynomial.C (b₁ ^ 2 / N_b) * a +
            Polynomial.C ((2 * N_b)⁻¹) * (-Polynomial.C b₁ * Polynomial.X + Polynomial.C (b₁ * s₁ +
              b₀)) * (b + b)
          = Polynomial.C (b₁ ^ 2 / N_b) * a +
            (Polynomial.C ((2 * N_b)⁻¹) * 2) * ((-Polynomial.C b₁ * Polynomial.X +
              Polynomial.C (b₁ * s₁ + b₀)) * b) := by ring
        _ = _ := by rw [h2]
    rw [h1, hLb]
    have h3 : Polynomial.C (b₁ ^ 2 / N_b) = Polynomial.C (N_b⁻¹) * Polynomial.C (b₁ ^ 2) := by
      rw [← map_mul]; congr 1; field_simp [hNb_ne]
    have h4 : Polynomial.C (N_b⁻¹) * Polynomial.C N_b = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ hNb_ne, map_one]
    rw [h3]; linear_combination h4
  have hcantor_eq : cantorAdd45 D D = (a_red, (-H) %ₘ a_red) := by
    unfold cantorAdd45
    dsimp only
    set d₁ := EuclideanDomain.gcd a a
    set e₁ := EuclideanDomain.gcdA a a
    set e₂ := EuclideanDomain.gcdB a a
    set d := EuclideanDomain.gcd d₁ (b + b)
    set c₁' := EuclideanDomain.gcdA d₁ (b + b)
    set c₂' := EuclideanDomain.gcdB d₁ (b + b)
    set s₁' := c₁' * e₁
    set s₂' := c₁' * e₂
    set s₃' := c₂'
    set a₃ := polyMonic45 ((a * a) / (d * d))
    set b₃ := ((s₁' * a * b + s₂' * a * b + s₃' * (b * b + curvePoly45 ℚ)) / d) %ₘ a₃
    have hd_a : d ∣ a :=
        dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)
    have hd_2b : d ∣ b + b := EuclideanDomain.gcd_dvd_right _ _
    have hd_unit : IsUnit d := hcop_a_2b.isUnit_of_dvd' hd_a hd_2b
    have hdd_unit : IsUnit (d * d) := hd_unit.mul hd_unit
    have haa_monic : (a ^ 2).Monic := hD.1.pow 2
    have ha3_eq : a₃ = a ^ 2 := by
      have hdiv_assoc : Associated ((a * a) / (d * d)) (a ^ 2) := by
        refine ⟨hdd_unit.unit, ?_⟩
        rw [mul_comm, IsUnit.unit_spec,
          EuclideanDomain.mul_div_cancel' hdd_unit.ne_zero (mul_dvd_mul hd_a hd_a), sq]
      have hq_ne : (a * a) / (d * d) ≠ 0 := by
        intro h0; rcases hdiv_assoc with ⟨u, hu⟩; rw [h0, zero_mul] at hu
        exact haa_monic.ne_zero hu.symm
      exact (polyMonic45_eq_of_assoc hq_ne hdiv_assoc).trans (polyMonic45_of_monic haa_monic)
    have ha3_deg : a₃.natDegree = 4 := by
      rw [ha3_eq, Polynomial.natDegree_pow, hdeg]
    have hbez1 : d₁ = a * e₁ + a * e₂ := EuclideanDomain.gcd_eq_gcd_ab a a
    have hbez2 : d = d₁ * c₁' + (b + b) * c₂' := EuclideanDomain.gcd_eq_gcd_ab d₁ (b + b)
    have hbez : (s₁' + s₂') * a + s₃' * (b + b) = d := by
      dsimp only [s₁', s₂', s₃']; linear_combination -(hbez2 + c₁' * hbez1)
    set N := s₁' * a * b + s₂' * a * b + s₃' * (b * b + curvePoly45 ℚ)
    have hd_dvd_N : d ∣ N := hd_unit.dvd
    set h₀ := N / d
    have hdh0 : d * h₀ = N := EuclideanDomain.mul_div_cancel' hd_unit.ne_zero hd_dvd_N
    have ha_dvd_h0b : a ∣ h₀ - b := by
      have h1 : d * (h₀ - b) = s₃' * (curvePoly45 ℚ - b ^ 2) := by
        calc d * (h₀ - b) = N - d * b := by rw [mul_sub, hdh0]
          _ = N - ((s₁' + s₂') * a + s₃' * (b + b)) * b := by rw [hbez]
          _ = s₃' * (curvePoly45 ℚ - b ^ 2) := by dsimp only [N]; ring
      have ha_dvd : a ∣ d * (h₀ - b) := by rw [h1]; exact dvd_mul_of_dvd_right hD.2.2.2 s₃'
      rcases ha_dvd with ⟨q, hq⟩
      rcases hd_unit.exists_left_inv with ⟨u, hu⟩
      refine ⟨u * q, ?_⟩
      calc h₀ - b = 1 * (h₀ - b) := (one_mul _).symm
        _ = (u * d) * (h₀ - b) := by rw [hu]
        _ = u * (d * (h₀ - b)) := by ring
        _ = u * (a * q) := by rw [hq]
        _ = a * (u * q) := by ring
    have ha2_dvd_h0F : a ^ 2 ∣ curvePoly45 ℚ - h₀ ^ 2 := by
      have hid : d ^ 2 * (h₀ ^ 2 - curvePoly45 ℚ) =
          (d * (h₀ - b)) ^ 2 + d * ((s₁' + s₂') * a * (b ^ 2 - curvePoly45 ℚ)) := by
        have hs3 : s₃' * (b + b) = d - (s₁' + s₂') * a := by linear_combination hbez
        have hterm : N * (b + b) - d * (b * b + curvePoly45 ℚ) =
            (s₁' + s₂') * a * (b ^ 2 - curvePoly45 ℚ) := by
          calc N * (b + b) - d * (b * b + curvePoly45 ℚ)
              = (s₁' + s₂') * a * b * (b + b) + (s₃' * (b + b)) * (b * b + curvePoly45 ℚ) -
                  d * (b * b + curvePoly45 ℚ) := by dsimp only [N]; ring
            _ = (s₁' + s₂') * a * b * (b + b) + (d - (s₁' + s₂') * a) * (b * b + curvePoly45 ℚ) -
                  d * (b * b + curvePoly45 ℚ) := by rw [hs3]
            _ = (s₁' + s₂') * a * (b ^ 2 - curvePoly45 ℚ) := by ring
        calc d ^ 2 * (h₀ ^ 2 - curvePoly45 ℚ)
            = (d * (h₀ - b)) ^ 2 + d * ((d * h₀) * (b + b) - d * (b * b + curvePoly45 ℚ)) := by ring
          _ = (d * (h₀ - b)) ^ 2 + d * (N * (b + b) - d * (b * b + curvePoly45 ℚ)) := by rw [hdh0]
          _ = _ := by rw [hterm]
      have ha2_1 : a ^ 2 ∣ (d * (h₀ - b)) ^ 2 := by
        rcases ha_dvd_h0b with ⟨q, hq⟩; exact ⟨d ^ 2 * q ^ 2, by rw [hq]; ring⟩
      have ha2_2 : a ^ 2 ∣ d * ((s₁' + s₂') * a * (b ^ 2 - curvePoly45 ℚ)) := by
        rcases hD.2.2.2 with ⟨q, hq⟩
        exact ⟨-d * (s₁' + s₂') * q, by linear_combination -d * (s₁' + s₂') * a * hq⟩
      have ha2_d2 : a ^ 2 ∣ d ^ 2 * (curvePoly45 ℚ - h₀ ^ 2) := by
        have h := dvd_add ha2_1 ha2_2
        rw [← hid] at h
        rcases h with ⟨q, hq⟩
        exact ⟨-q, by linear_combination -hq⟩
      rcases ha2_d2 with ⟨q, hq⟩
      rcases (hd_unit.pow 2).exists_left_inv with ⟨u, hu⟩
      refine ⟨u * q, ?_⟩
      calc curvePoly45 ℚ - h₀ ^ 2 = (u * d ^ 2) * (curvePoly45 ℚ - h₀ ^ 2) := by rw [hu, one_mul]
        _ = u * (d ^ 2 * (curvePoly45 ℚ - h₀ ^ 2)) := by ring
        _ = a ^ 2 * (u * q) := by rw [hq]; ring
    have ha3_dvd_h0b3 : a ^ 2 ∣ h₀ - b₃ := by
      refine ⟨h₀ /ₘ a₃, ?_⟩
      have hsum := Polynomial.modByMonic_add_div h₀ a₃
      rw [← ha3_eq]; linear_combination -hsum
    have ha_dvd_b3b : a ∣ b₃ - b := by
      have ha_dvd_a2 : a ∣ a ^ 2 := ⟨a, by ring⟩
      have := dvd_sub ha_dvd_h0b (dvd_trans ha_dvd_a2 ha3_dvd_h0b3)
      convert this using 1; ring
    have ha2_dvd_b3F : a ^ 2 ∣ curvePoly45 ℚ - b₃ ^ 2 := by
      have hsq : (curvePoly45 ℚ - b₃ ^ 2) - (curvePoly45 ℚ - h₀ ^ 2) = (h₀ - b₃) * (h₀ + b₃) := by
        ring
      have hdvd_sq : a ^ 2 ∣ (curvePoly45 ℚ - b₃ ^ 2) - (curvePoly45 ℚ - h₀ ^ 2) := by
        rw [hsq]; exact dvd_mul_of_dvd_left ha3_dvd_h0b3 _
      have := dvd_add hdvd_sq ha2_dvd_h0F
      convert this using 1; ring
    have ha_dvd_Hb : a ∣ H - b := by
      rcases hdiv_Hb with ⟨q, hq⟩
      refine ⟨Polynomial.C D_h⁻¹ * q, ?_⟩
      have hmul := congrArg (fun p : Polynomial ℚ => Polynomial.C D_h⁻¹ * p) hq
      have hinv : Polynomial.C D_h⁻¹ * Polynomial.C D_h = (1 : Polynomial ℚ) := by
        rw [← map_mul, inv_mul_cancel₀ hDh_ne, map_one]
      calc H - b = Polynomial.C D_h⁻¹ * H_num - 1 * b := by simp [H]
        _ = Polynomial.C D_h⁻¹ * (H_num - Polynomial.C D_h * b) := by rw [← hinv]; ring
        _ = Polynomial.C D_h⁻¹ * (a * q) := hmul
        _ = a * (Polynomial.C D_h⁻¹ * q) := by ring
    have ha2_dvd_HF : a ^ 2 ∣ curvePoly45 ℚ - H ^ 2 := by
      refine ⟨-(Polynomial.C ℓ * a_red), ?_⟩
      have hfac' : H ^ 2 - curvePoly45 ℚ = a ^ 2 * (Polynomial.C ℓ * a_red) := by
        rw [← ha2_eq] at hfac_red; exact hfac_red
      linear_combination -hfac'
    have hH_deg : H.degree < (a ^ 2).degree := by
      have ha2_deg : (a ^ 2).degree = ((4 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree haa_monic.ne_zero, Polynomial.natDegree_pow, hdeg]
      rw [ha2_deg, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      dsimp only [H, H_num]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    have hcop_Hb3 : IsCoprime (a ^ 2) (H + b₃) := by
      set g0 := EuclideanDomain.gcd (a ^ 2) (H + b₃)
      by_cases hgu : IsUnit g0
      · rcases hgu.exists_right_inv with ⟨u, hu⟩
        refine ⟨EuclideanDomain.gcdA (a ^ 2) (H + b₃) * u, EuclideanDomain.gcdB (a ^ 2) (H +
            b₃) * u, ?_⟩
        have hbez' := EuclideanDomain.gcd_eq_gcd_ab (a ^ 2) (H + b₃)
        calc EuclideanDomain.gcdA (a ^ 2) (H + b₃) * u * a ^ 2 +
              EuclideanDomain.gcdB (a ^ 2) (H + b₃) * u * (H + b₃)
            = (a ^ 2 * EuclideanDomain.gcdA (a ^ 2) (H + b₃) +
                (H + b₃) * EuclideanDomain.gcdB (a ^ 2) (H + b₃)) * u := by ring
          _ = g0 * u := by rw [← hbez']
          _ = 1 := hu
      · exfalso
        have hg0_ne : g0 ≠ 0 := by
          intro h0; have hd : g0 ∣ a ^ 2 := EuclideanDomain.gcd_dvd_left (a ^ 2) (H + b₃)
          rw [h0, zero_dvd_iff] at hd; exact haa_monic.ne_zero hd
        rcases WfDvdMonoid.exists_irreducible_factor hgu hg0_ne with ⟨g, hg_irr, hg_dvd_g0⟩
        have hg_a2 : g ∣ a ^ 2 := dvd_trans hg_dvd_g0 (EuclideanDomain.gcd_dvd_left _ _)
        have hg_sum : g ∣ H + b₃ := dvd_trans hg_dvd_g0 (EuclideanDomain.gcd_dvd_right _ _)
        have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
        have hg_a : g ∣ a := hg_prime.dvd_of_dvd_pow hg_a2
        have hg_diff : g ∣ H - b₃ := by
          have := dvd_sub (dvd_trans hg_a ha_dvd_Hb) (dvd_trans hg_a ha_dvd_b3b)
          convert this using 1; ring
        have hg_2b3 : g ∣ Polynomial.C (2 : ℚ) * b₃ := by
          have := dvd_sub hg_sum hg_diff
          convert this using 1; rw [show Polynomial.C (2 : ℚ) = 2 from rfl]; ring
        have hg_b3 : g ∣ b₃ := by
          rcases hg_2b3 with ⟨q, hq⟩
          refine ⟨Polynomial.C (1 / 2 : ℚ) * q, ?_⟩
          have hmul := congrArg (fun p : Polynomial ℚ => Polynomial.C (1 / 2 : ℚ) * p) hq
          calc b₃ = Polynomial.C (1 / 2 : ℚ) * (Polynomial.C (2 : ℚ) * b₃) := by
                rw [← mul_assoc, ← map_mul]; norm_num
            _ = Polynomial.C (1 / 2 : ℚ) * (g * q) := hmul
            _ = g * (Polynomial.C (1 / 2 : ℚ) * q) := by ring
        have hg_b : g ∣ b := by
          have := dvd_sub hg_b3 (dvd_trans hg_a ha_dvd_b3b)
          convert this using 1; ring
        have hg_F : g ∣ curvePoly45 ℚ := by
          have hg_bsq : g ∣ b ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hg_b b
          have := dvd_add (dvd_trans hg_a hD.2.2.2) hg_bsq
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
        have hdeg_f : (polyF45 ℚ).natDegree = 5 := by rw [polyF45]; compute_degree!
        rcases hg_f with ⟨r, hr⟩
        rcases irred_polyF45.isUnit_or_isUnit hr with hgu' | hru
        · exact hg_irr.1 hgu'
        · have hr_ne : r ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hr; rw [hr, Polynomial.natDegree_zero] at hdeg_f; omega
          have hg_deg : g.natDegree = 5 := by
            have hd := congrArg Polynomial.natDegree hr
            rw [hdeg_f, Polynomial.natDegree_mul hg_irr.ne_zero hr_ne,
              Polynomial.natDegree_eq_zero_of_isUnit hru] at hd; omega
          have hgle : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hg_a hD.1.ne_zero
          omega
    have ha2_dvd_diff : a ^ 2 ∣ H - b₃ := by
      have ha2_prod : a ^ 2 ∣ (H - b₃) * (H + b₃) := by
        have := dvd_sub ha2_dvd_b3F ha2_dvd_HF
        convert this using 1; ring
      exact hcop_Hb3.dvd_of_dvd_mul_right ha2_prod
    have hb3_eq_H : b₃ = H := by
      symm
      rw [← sub_eq_zero]
      apply Polynomial.eq_zero_of_dvd_of_degree_lt ha2_dvd_diff
      calc (H - b₃).degree
          ≤ max H.degree b₃.degree := Polynomial.degree_sub_le _ _
        _ < (a ^ 2).degree :=
          max_lt hH_deg (ha3_eq ▸ Polynomial.degree_modByMonic_lt _ (ha3_eq ▸ haa_monic))
    have hnot_le2 : ¬ a₃.natDegree ≤ 2 := by omega
    rw [if_neg hnot_le2, hb3_eq_H, ha3_eq]
    have hquot_eq : (curvePoly45 ℚ - H ^ 2) / a ^ 2 = Polynomial.C (-ℓ) * a_red := by
      apply mul_left_cancel₀ haa_monic.ne_zero
      rw [EuclideanDomain.mul_div_cancel' haa_monic.ne_zero ha2_dvd_HF]
      have hfac' : H ^ 2 - curvePoly45 ℚ = a ^ 2 * (Polynomial.C ℓ * a_red) := by
        rw [← ha2_eq] at hfac_red; exact hfac_red
      rw [map_neg]; linear_combination -hfac'
    have ha'_eq : polyMonic45 ((curvePoly45 ℚ - H ^ 2) / a ^ 2) = a_red := by
      rw [hquot_eq]
      exact polyMonic45_C_mul (neg_ne_zero.mpr hℓ_ne) ha_red_monic
    rw [ha'_eq]
  refine ⟨hR1, hR0, hDh_ne, hb1sq, hK, μ, hμ_ne, ?_⟩
  rw [hcantor_eq]
  exact hz_kummer

end SingmastersConjecture
