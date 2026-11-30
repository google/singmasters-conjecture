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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Deg4Reduction

/-!
# Shared-Root Degree-2 Cantor Bridges (Pillar 5)

Proves `kummer45_shared_root_cantor_bridges`: Cantor composition/reduction bridges for shared-root
degree-2 Mumford divisors, reusing `j45_kummer_of_deg4_reduction`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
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
        ∃ μ : ℚ, μ ≠ 0 ∧ ∀ i : Fin 4, S z i = μ * kummerVec45 (cantorAdd45 D₁ D₂) i) :=
  by
  let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]
  let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v i => wsc i * v i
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
  have hcancel_lin : ∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ)
      (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2)
      (r v₁ v₂ : ℚ) (H : Polynomial ℚ),
      D₁.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₁) →
      D₂.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C v₂) →
      Associated (p5cs_d D₁ D₂) (Polynomial.X - Polynomial.C r) →
      H.degree < ((2 : ℕ) : WithBot ℕ) →
      Polynomial.X - Polynomial.C v₁ ∣ H - D₁.2 →
      Polynomial.X - Polynomial.C v₂ ∣ H - D₂.2 →
      (Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂) ∣ curvePoly45 ℚ - H ^ 2 →
      cantorAdd45 D₁ D₂ = ((Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂),
        H) := by
    intro D₁ D₂ h₁ h₂ r v₁ v₂ H hD1 hD2 hass hHdeg hH1 hH2 hHF
    have hspec := p5cs_cantor_spec D₁ D₂ h₁ h₂
    rcases hass with ⟨u_d, hu_d⟩
    set a_t := (Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂)
    have ha_mon : a_t.Monic := (Polynomial.monic_X_sub_C v₁).mul (Polynomial.monic_X_sub_C v₂)
    have ha_deg : a_t.natDegree = 2 := by
      dsimp only [a_t]
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero v₁) (Polynomial.X_sub_C_ne_zero v₂),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have ha1d_eq : D₁.1 / p5cs_d D₁ D₂ = (u_d : Polynomial ℚ) * (Polynomial.X - Polynomial.C v₁) :=
        by
      apply mul_left_cancel₀ hspec.1
      rw [EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.1, hD1, ← hu_d]; ring
    have ha2d_eq : D₂.1 / p5cs_d D₁ D₂ = (u_d : Polynomial ℚ) * (Polynomial.X - Polynomial.C v₂) :=
        by
      apply mul_left_cancel₀ hspec.1
      rw [EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.2.1, hD2, ← hu_d]; ring
    have ha3_eq : p5cs_a3 D₁ D₂ = a_t := by
      have hprod_eq : (D₁.1 / p5cs_d D₁ D₂) * (D₂.1 / p5cs_d D₁ D₂) =
          a_t * ((u_d * u_d : (Polynomial ℚ)ˣ) : Polynomial ℚ) := by
        rw [ha1d_eq, ha2d_eq]; simp only [Units.val_mul, a_t]; ring
      have hq_assoc : Associated (p5cs_a3 D₁ D₂) a_t := by
        have h1 := hspec.2.2.2.2.1
        rw [hprod_eq] at h1
        exact h1.trans ⟨(u_d * u_d)⁻¹, by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
      have ha3_m := p5cs_polyMonic45_eq_of_assoc hspec.2.2.2.1.ne_zero hq_assoc
      rw [p5cs_polyMonic45_of_monic hspec.2.2.2.1, p5cs_polyMonic45_of_monic ha_mon] at ha3_m
      exact ha3_m
    have hinv_u : (u_d : Polynomial ℚ) * ((u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) = 1 :=
        Units.mul_inv u_d
    have hh1 : D₁.1 / p5cs_d D₁ D₂ ∣ H - D₁.2 := by
      rw [ha1d_eq]; rcases hH1 with ⟨q, hq⟩
      refine ⟨((u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * q, ?_⟩
      calc H - D₁.2 = 1 * ((Polynomial.X - Polynomial.C v₁) * q) := by rw [one_mul, hq]
        _ = ((u_d : Polynomial ℚ) * ((u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) * ((Polynomial.X -
          Polynomial.C v₁) * q) := by rw [hinv_u]
        _ = _ := by ring
    have hh2 : D₂.1 / p5cs_d D₁ D₂ ∣ H - D₂.2 := by
      rw [ha2d_eq]; rcases hH2 with ⟨q, hq⟩
      refine ⟨((u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * q, ?_⟩
      calc H - D₂.2 = 1 * ((Polynomial.X - Polynomial.C v₂) * q) := by rw [one_mul, hq]
        _ = ((u_d : Polynomial ℚ) * ((u_d⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ)) * ((Polynomial.X -
          Polynomial.C v₂) * q) := by rw [hinv_u]
        _ = _ := by ring
    have hb3_eq : p5cs_b3 D₁ D₂ = H := by
      have hu := p5cs_cantor_b3_unique D₁ D₂ h₁ h₂ H hh1 hh2 (ha3_eq ▸ hHF)
      have ha_deg_wb : a_t.degree = ((2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree ha_mon.ne_zero, ha_deg]
      rw [ha3_eq, p5cs_modByMonic_eq_self ha_mon (ha_deg_wb.symm ▸ hHdeg)] at hu
      exact hu.symm
    rw [p5cs_cantorAdd45_eq, ha3_eq, hb3_eq, if_pos (by omega)]
  have hdeg4_cantor_bridge : ∀ (D₁ D₂ : Polynomial ℚ × Polynomial ℚ)
      (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2)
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
      ∃ μ : ℚ, μ ≠ 0 ∧ ∀ i : Fin 4, S z i = μ * kummerVec45 (cantorAdd45 D₁ D₂) i := by
    intro D₁ D₂ h₁ h₂ E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D_den H_num hd_unit hD_ne hA hH hd1 hd2 z₁ z₂ z₃ W
      rest z₄ z hfac
    have hred4 := j45_kummer_of_deg4_reduction E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D_den hD_ne
    dsimp only at hred4
    have hfac' :
        (Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
          Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) ^ 2 -
          Polynomial.C D_den ^ 2 * curvePoly45 ℚ =
        (Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
          Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄) *
        (Polynomial.C (c₃ ^ 2) * Polynomial.X ^ 2 -
          Polynomial.C (5 * D_den ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2) * Polynomial.X +
          Polynomial.C (c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * (5 * D_den ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2) -
            E₂ * c₃ ^ 2)) := by
      rw [← hH, ← hA]; exact hfac
    obtain ⟨_, a_red, ℓ, μ, ha_mon, ha_le2, hℓ_ne, hμ_ne, hH_fac, hz_eq⟩ := hred4 hfac'
    rw [← hH, ← hA] at hH_fac
    rw [← hH] at hz_eq
    set b3_c := Polynomial.C D_den⁻¹ * H_num
    have hspec := p5cs_cantor_spec D₁ D₂ h₁ h₂
    have hprod_mon : (D₁.1 * D₂.1).Monic := h₁.1.mul h₂.1
    have hquot_assoc : Associated ((D₁.1 * D₂.1) / (p5cs_d D₁ D₂ * p5cs_d D₁ D₂)) (D₁.1 * D₂.1) :=
        by
      refine ⟨(hd_unit.mul hd_unit).unit, ?_⟩
      simp only [IsUnit.unit_spec]
      rw [mul_comm, EuclideanDomain.mul_div_cancel' (mul_ne_zero hspec.1 hspec.1)
        (mul_dvd_mul hspec.2.1 hspec.2.2.1)]
    have hquot_ne : (D₁.1 * D₂.1) / (p5cs_d D₁ D₂ * p5cs_d D₁ D₂) ≠ 0 := by
      intro h0; rcases hquot_assoc with ⟨u, hu⟩; rw [h0, zero_mul] at hu
      exact hprod_mon.ne_zero hu.symm
    have ha3_eq : p5cs_a3 D₁ D₂ = D₁.1 * D₂.1 := by
      dsimp only [p5cs_a3]
      rw [p5cs_polyMonic45_eq_of_assoc hquot_ne hquot_assoc, p5cs_polyMonic45_of_monic hprod_mon]
    have ha3_deg : (D₁.1 * D₂.1).natDegree = 4 := by
      have hlow : (-Polynomial.C E₁ * Polynomial.X ^ 3 + Polynomial.C E₂ * Polynomial.X ^ 2 -
          Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄).natDegree < 4 := by compute_degree!
      have heq : D₁.1 * D₂.1 = Polynomial.X ^ 4 + (-Polynomial.C E₁ * Polynomial.X ^ 3 +
          Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄) :=
            by
        rw [hA]; ring
      rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlow), Polynomial.natDegree_X_pow]
    have hinv_c : Polynomial.C D_den⁻¹ * Polynomial.C D_den = (1 : Polynomial ℚ) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hD_ne, map_one]
    have hb3_1 : D₁.1 / p5cs_d D₁ D₂ ∣ b3_c - D₁.2 := by
      have hdiv_dvd : D₁.1 / p5cs_d D₁ D₂ ∣ D₁.1 :=
        ⟨p5cs_d D₁ D₂, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.1]⟩
      have hsub : b3_c - D₁.2 = Polynomial.C D_den⁻¹ * (H_num - Polynomial.C D_den * D₁.2) := by
        dsimp only [b3_c]
        calc Polynomial.C D_den⁻¹ * H_num - D₁.2
            = Polynomial.C D_den⁻¹ * H_num - (Polynomial.C D_den⁻¹ * Polynomial.C D_den) * D₁.2 :=
              by rw [hinv_c, one_mul]
          _ = Polynomial.C D_den⁻¹ * (H_num - Polynomial.C D_den * D₁.2) := by ring
      rw [hsub]; exact dvd_mul_of_dvd_right (dvd_trans hdiv_dvd hd1) _
    have hb3_2 : D₂.1 / p5cs_d D₁ D₂ ∣ b3_c - D₂.2 := by
      have hdiv_dvd : D₂.1 / p5cs_d D₁ D₂ ∣ D₂.1 :=
        ⟨p5cs_d D₁ D₂, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hspec.1 hspec.2.2.1]⟩
      have hsub : b3_c - D₂.2 = Polynomial.C D_den⁻¹ * (H_num - Polynomial.C D_den * D₂.2) := by
        dsimp only [b3_c]
        calc Polynomial.C D_den⁻¹ * H_num - D₂.2
            = Polynomial.C D_den⁻¹ * H_num - (Polynomial.C D_den⁻¹ * Polynomial.C D_den) * D₂.2 :=
              by rw [hinv_c, one_mul]
          _ = Polynomial.C D_den⁻¹ * (H_num - Polynomial.C D_den * D₂.2) := by ring
      rw [hsub]; exact dvd_mul_of_dvd_right (dvd_trans hdiv_dvd hd2) _
    have hF_sub : curvePoly45 ℚ - b3_c ^ 2 = (D₁.1 * D₂.1) * (Polynomial.C (-ℓ) * a_red) := by
      rw [map_neg]; linear_combination -hH_fac
    have hb3_F : p5cs_a3 D₁ D₂ ∣ curvePoly45 ℚ - b3_c ^ 2 := ⟨Polynomial.C (-ℓ) * a_red,
        by rw [ha3_eq, hF_sub]⟩
    have hb3_lt : b3_c.degree < (p5cs_a3 D₁ D₂).degree := by
      have ha3_wb : (D₁.1 * D₂.1).degree = ((4 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hprod_mon.ne_zero, ha3_deg]
      rw [ha3_eq, ha3_wb, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      dsimp only [b3_c]; rw [hH]
      simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show m ≠ 3 by omega, show m ≠ 2 by omega, show (1 : ℕ) ≠ m by omega,
        show m ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
    have hb3_eq : p5cs_b3 D₁ D₂ = b3_c := by
      have hu := p5cs_cantor_b3_unique D₁ D₂ h₁ h₂ b3_c hb3_1 hb3_2 hb3_F
      rw [p5cs_modByMonic_eq_self (ha3_eq ▸ hprod_mon) hb3_lt] at hu
      exact hu.symm
    have hquot_red : (curvePoly45 ℚ - b3_c ^ 2) / (D₁.1 * D₂.1) = Polynomial.C (-ℓ) * a_red := by
      apply mul_left_cancel₀ hprod_mon.ne_zero
      rw [EuclideanDomain.mul_div_cancel' hprod_mon.ne_zero (ha3_eq ▸ hb3_F), hF_sub]
    have hared_eq : polyMonic45 ((curvePoly45 ℚ - b3_c ^ 2) / (D₁.1 * D₂.1)) = a_red := by
      rw [hquot_red]
      have hu_l : IsUnit (Polynomial.C (-ℓ)) :=
        Polynomial.isUnit_iff.mpr ⟨-ℓ, isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hℓ_ne), rfl⟩
      have hass_l : Associated (Polynomial.C (-ℓ) * a_red) a_red := by
        rcases hu_l with ⟨u, hu⟩
        refine ⟨u⁻¹, ?_⟩
        rw [← hu, mul_comm (u : Polynomial ℚ), mul_assoc, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, mul_one]
      rw [p5cs_polyMonic45_eq_of_assoc (mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr
          hℓ_ne)) ha_mon.ne_zero) hass_l,
        p5cs_polyMonic45_of_monic ha_mon]
    have hadd_eq : cantorAdd45 D₁ D₂ = (a_red, (-b3_c) %ₘ a_red) := by
      rw [p5cs_cantorAdd45_eq, if_neg (by rw [ha3_eq, ha3_deg]; omega), ha3_eq, hb3_eq, hared_eq]
    have ha_pos : a_red.natDegree = 1 ∨ a_red.natDegree = 2 := by
      by_contra h0
      have ha0 : a_red.natDegree = 0 := by omega
      have hdeg_rhs : ((D₁.1 * D₂.1) * (Polynomial.C (-ℓ) * a_red)).natDegree ≤ 4 := by
        have h1 : (Polynomial.C (-ℓ) * a_red).natDegree = 0 := by
          rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr hℓ_ne), ha0]
        rw [Polynomial.natDegree_mul hprod_mon.ne_zero
          (mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hℓ_ne)) ha_mon.ne_zero),
          ha3_deg, h1]
      have hF_exp : curvePoly45 ℚ =
          Polynomial.C 5 * Polynomial.X ^ 5 - Polynomial.C 25 * Polynomial.X ^ 3 +
            Polynomial.C 20 * Polynomial.X + Polynomial.C 25 := by
        simp only [curvePoly45, polyF45, map_ofNat]; ring
      have hb3_exp : b3_c = Polynomial.C (c₃ / D_den) * Polynomial.X ^ 3 +
          Polynomial.C (c₂ / D_den) * Polynomial.X ^ 2 +
          Polynomial.C (c₁ / D_den) * Polynomial.X + Polynomial.C (c₀ / D_den) := by
        dsimp only [b3_c]; rw [hH]; simp only [div_eq_inv_mul, Polynomial.C_mul]; ring
      by_cases hc3 : c₃ = 0
      · have h5 := congrArg (fun p : Polynomial ℚ => p.coeff 5) hF_sub
        have hlt5 : ((D₁.1 * D₂.1) * (Polynomial.C (-ℓ) * a_red)).natDegree < 5 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt5] at h5
        rw [hF_exp, hb3_exp, hc3, zero_div, map_zero, zero_mul, zero_add] at h5
        have hsq_deg : ((Polynomial.C (c₂ / D_den) * Polynomial.X ^ 2 +
            Polynomial.C (c₁ / D_den) * Polynomial.X + Polynomial.C (c₀ / D_den)) ^ 2).natDegree <
              5 := by
          compute_degree!
        rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hsq_deg, sub_zero] at h5
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h5
        norm_num at h5
      · have h6 := congrArg (fun p : Polynomial ℚ => p.coeff 6) hF_sub
        have hlt6 : ((D₁.1 * D₂.1) * (Polynomial.C (-ℓ) * a_red)).natDegree < 6 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt6] at h6
        have hF_lt6 : (curvePoly45 ℚ).natDegree < 6 := by rw [hF_exp]; compute_degree!
        rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hF_lt6, zero_sub] at h6
        have hsq6 : (b3_c ^ 2).coeff 6 = (c₃ / D_den) ^ 2 := by
          rw [hb3_exp]
          have hlow : (Polynomial.C (c₂ / D_den) * Polynomial.X ^ 2 +
              Polynomial.C (c₁ / D_den) * Polynomial.X + Polynomial.C (c₀ / D_den)).natDegree <
                3 := by
            compute_degree!
          set r_l := Polynomial.C (c₂ / D_den) * Polynomial.X ^ 2 +
              Polynomial.C (c₁ / D_den) * Polynomial.X + Polynomial.C (c₀ / D_den)
          have hsq : (Polynomial.C (c₃ / D_den) * Polynomial.X ^ 3 + r_l) ^ 2 =
              Polynomial.C ((c₃ / D_den) ^ 2) * Polynomial.X ^ 6 +
              (2 * Polynomial.C (c₃ / D_den) * Polynomial.X ^ 3 * r_l + r_l ^ 2) := by
            rw [Polynomial.C_pow]; ring
          have hlow2 : (2 * Polynomial.C (c₃ / D_den) * Polynomial.X ^ 3 * r_l +
              r_l ^ 2).natDegree < 6 := by
            have h1 : (2 * Polynomial.C (c₃ / D_den) * Polynomial.X ^ 3 * r_l).natDegree < 6 := by
              calc _ ≤ (2 * Polynomial.C (c₃ / D_den) * Polynomial.X ^ 3).natDegree +
                  r_l.natDegree :=
                    Polynomial.natDegree_mul_le
                _ ≤ 3 + r_l.natDegree := by
                    have : (2 * Polynomial.C (c₃ / D_den) * Polynomial.X ^ 3).natDegree ≤ 3 := by
                      compute_degree!
                    omega
                _ < 6 := by omega
            have h2 : (r_l ^ 2).natDegree < 6 := by
              calc (r_l ^ 2).natDegree ≤ 2 * r_l.natDegree := Polynomial.natDegree_pow_le
                _ < 6 := by omega
            exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1 h2)
          have hb3_rl : Polynomial.C (c₃ / D_den) * Polynomial.X ^ 3 +
              Polynomial.C (c₂ / D_den) * Polynomial.X ^ 2 +
              Polynomial.C (c₁ / D_den) * Polynomial.X + Polynomial.C (c₀ / D_den) =
              Polynomial.C (c₃ / D_den) * Polynomial.X ^ 3 + r_l := by dsimp only [r_l]; ring
          rw [hb3_rl, hsq, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hlow2,
              add_zero,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        rw [hsq6] at h6
        have hne6 : (c₃ / D_den) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero hc3 hD_ne)
        exact hne6 (neg_eq_zero.mp h6)
    refine ⟨μ, hμ_ne, fun i => ?_⟩
    rw [hadd_eq]
    have h1 : z i = μ * rkummerRat45 a_red ((-b3_c) %ₘ a_red) i := hz_eq i
    have h2 : S (rkummerRat45 a_red ((-b3_c) %ₘ a_red)) i = kummerVec45 (a_red,
        (-b3_c) %ₘ a_red) i :=
      congrFun (hS_rat a_red ((-b3_c) %ₘ a_red) ha_pos) i
    dsimp only [S] at h2 ⊢
    rw [h1]
    calc wsc i * (μ * rkummerRat45 a_red ((-b3_c) %ₘ a_red) i)
        = μ * (wsc i * rkummerRat45 a_red ((-b3_c) %ₘ a_red) i) := by ring
      _ = μ * kummerVec45 (a_red, (-b3_c) %ₘ a_red) i := by rw [h2]
  exact ⟨p5cs_irred_polyF45, hcancel_lin, hdeg4_cantor_bridge⟩

end SingmastersConjecture
