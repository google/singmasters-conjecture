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
public import SingmastersConjecture.FourFive.Quintic.IntegralBasis
public import SingmastersConjecture.FourFive.Quintic.Signature
public import SingmastersConjecture.FourFive.Quintic.PID
public import SingmastersConjecture.FourFive.Quintic.RegulatorLower
public import SingmastersConjecture.FourFive.Quintic.UnitsUpper
public import SingmastersConjecture.FourFive.Quintic.UnitsSaturation

/-!
# Pillar 1: Ring of Integers, PID Property, and Fundamental Units of `K45`

Combines the six quintic field invariants into `quintic_ring_pid_and_units`.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Combines the six quintic field invariants into `quintic_ring_pid_and_units`. -/
theorem quintic_ring_pid_and_units : Irreducible (polyF45 ℚ) ∧
    ∀ [Fact (Irreducible (polyF45 ℚ))],
      integralClosure ℤ K45 = ZTheta45 ∧
      NumberField.discr K45 = 848569 ∧
      NumberField.InfinitePlace.nrRealPlaces K45 = 1 ∧
      NumberField.InfinitePlace.nrComplexPlaces K45 = 2 ∧
      IsPrincipalIdealRing (NumberField.RingOfIntegers K45) ∧
      ∃ (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ),
        ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45 ∧
        ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45 ∧
        Algebra.norm ℚ eps1_45 = -1 ∧
        Algebra.norm ℚ eps2_45 = 1 ∧
        Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂}) = ⊤ :=
by
  constructor
  · have hfZ_monic := QuinticAux.polyF45_monic ℤ
    have hmapQ : Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) = polyF45 ℚ := by simp [polyF45]
    rw [← hmapQ,
      ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive]
    apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) (polyF45 ℤ)
      hfZ_monic
    let f2 : Polynomial (ZMod 2) := Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1
    have htwo2 : (2 : Polynomial (ZMod 2)) = 0 := by
      change Polynomial.C (2 : ZMod 2) = 0; simp [show (2 : ZMod 2) = 0 from rfl]
    have hmap2 : Polynomial.map (Int.castRingHom (ZMod 2)) (polyF45 ℤ) = f2 := by
      simp only [polyF45, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      calc Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5
          = f2 + 2 * (-3 * Polynomial.X ^ 3 + 2 * Polynomial.X + 2) := by simp only [f2]; ring
        _ = f2 := by rw [htwo2, zero_mul, add_zero]
    rw [hmap2]
    have hf2_deg : f2.natDegree = 5 := by dsimp [f2]; compute_degree!
    have hf2_ne : f2 ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hf2_deg; omega
    have hf2_not_unit : ¬ IsUnit f2 := fun hu => by
      rcases Polynomial.isUnit_iff.mp hu with ⟨c, _, hc⟩
      rw [← hc, Polynomial.natDegree_C] at hf2_deg; omega
    have hz1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hf2_0 : f2.eval 0 = 1 := by simp [f2]
    have hf2_1 : f2.eval 1 = 1 := by
      simp only [f2, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]; decide
    have hunit_deg0 : ∀ g : Polynomial (ZMod 2), g ≠ 0 → g.natDegree = 0 → IsUnit g :=
      fun g hg hdeg => by
        have hgc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
        rw [hgc]; exact Polynomial.isUnit_C.mpr
          (isUnit_iff_ne_zero.mpr fun h0 => hg (by rw [hgc, h0, map_zero]))
    have hno_deg12 : ∀ r : Polynomial (ZMod 2), r ∣ f2 → 1 ≤ r.natDegree → r.natDegree ≤ 2 →
        False := fun r ⟨q, hq⟩ hge1 hle2 => by
      have hr_ne : r ≠ 0 := fun h0 => hf2_ne (by rw [h0, zero_mul] at hq; exact hq)
      have hev1 : ∀ a : ZMod 2, f2.eval a = 1 → r.eval a = 1 := fun a ha => hz1 _ fun h0 => by
        have := congrArg (Polynomial.eval a) hq
        rw [ha, Polynomial.eval_mul, h0, zero_mul] at this; exact one_ne_zero this
      have hr0 := hev1 0 hf2_0; have hr1 := hev1 1 hf2_1
      have hrlc : r.leadingCoeff = 1 := hz1 _ (Polynomial.leadingCoeff_ne_zero.mpr hr_ne)
      have hc0 : r.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, hr0]
      by_cases hdeg1 : r.natDegree = 1
      · have hr_eq : r = Polynomial.X + 1 := by
          have hc1 : r.coeff 1 = 1 := by rw [← hdeg1, ← Polynomial.leadingCoeff, hrlc]
          rw [Polynomial.as_sum_range_C_mul_X_pow r, hdeg1, Finset.sum_range_succ,
            Finset.sum_range_one, hc0, hc1]; simp [add_comm]
        rw [hr_eq] at hr1
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hr1
        revert hr1; decide
      · have hdeg2 : r.natDegree = 2 := by omega
        have hr_form : r = Polynomial.X ^ 2 + Polynomial.C (r.coeff 1) * Polynomial.X + 1 := by
          have hc2 : r.coeff 2 = 1 := by rw [← hrlc, Polynomial.leadingCoeff, hdeg2]
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow r, hdeg2]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc2]
          simp only [pow_zero, mul_one, pow_one, map_one, one_mul]; ring
        have hc1 : r.coeff 1 = 1 := by
          have h := congrArg (Polynomial.eval 1) hr_form
          simp only [hr1, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, one_pow, mul_one] at h
          exact (by decide : ∀ c : ZMod 2, (1 : ZMod 2) = 1 + c + 1 → c = 1) _ h
        have hr_eq : r = Polynomial.X ^ 2 + Polynomial.X + 1 := by
          rw [hr_form, hc1, map_one, one_mul]
        let s := q - (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)
        have hs : Polynomial.X ^ 2 = r * s := by
          have hid : f2 = r * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) +
              Polynomial.X ^ 2 := by
            rw [hr_eq]
            calc f2 = (Polynomial.X ^ 2 + Polynomial.X + 1) *
                    (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) + Polynomial.X ^ 2 -
                    2 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 +
                      Polynomial.X) := by simp only [f2]; ring
              _ = _ := by rw [htwo2, zero_mul, sub_zero]
          simp only [s]; linear_combination -(hq.symm.trans hid)
        have hs_ne : s ≠ 0 := fun h0 => (pow_ne_zero 2 Polynomial.X_ne_zero)
          (by rw [h0, mul_zero] at hs; exact hs)
        have hs_deg : s.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hs
          rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_mul hr_ne hs_ne, hdeg2] at this
          omega
        have hs_eq : s = 1 := by
          have hsc := Polynomial.eq_C_of_natDegree_eq_zero hs_deg
          rw [hsc, hz1 (s.coeff 0) fun h0 => hs_ne (by rw [hsc, h0, map_zero]), map_one]
        rw [hs_eq, mul_one, hr_eq] at hs; have h0 := congrArg (Polynomial.eval 0) hs; simp at h0
    refine ⟨hf2_not_unit, fun p q hpq => ?_⟩
    have hp_ne : p ≠ 0 := fun h0 => hf2_ne (by rw [h0, zero_mul] at hpq; exact hpq)
    have hq_ne : q ≠ 0 := fun h0 => hf2_ne (by rw [h0, mul_zero] at hpq; exact hpq)
    have hdeg_sum : p.natDegree + q.natDegree = 5 := by
      have := congrArg Polynomial.natDegree hpq
      rw [hf2_deg, Polynomial.natDegree_mul hp_ne hq_ne] at this; exact this.symm
    by_cases hp0 : p.natDegree = 0
    · exact Or.inl (hunit_deg0 p hp_ne hp0)
    · by_cases hq0 : q.natDegree = 0
      · exact Or.inr (hunit_deg0 q hq_ne hq0)
      · by_cases hp2 : p.natDegree ≤ 2
        · exact False.elim (hno_deg12 p ⟨q, hpq⟩ (by omega) hp2)
        · exact False.elim (hno_deg12 q ⟨p, by rw [mul_comm]; exact hpq⟩ (by omega) (by omega))
  · intro _
    obtain ⟨h_ok, h_discr⟩ := quintic_integral_basis_and_discr
    obtain ⟨h_real, h_cplx⟩ := quintic_signature_1_2
    have h_pid := quintic_ring_is_pid h_ok h_discr h_cplx
    have h_reg_low := quintic_regulator_lower_bound h_ok h_discr h_real h_cplx
    obtain ⟨u₁, u₂, hu₁, hu₂, hnorm₁, hnorm₂, h_reg_up⟩ :=
      quintic_eps_units_and_reg_upper h_ok h_real h_cplx
    obtain ⟨hG_ne, hG_sat⟩ := quintic_units_prime_saturation h_ok h_real h_cplx u₁ u₂ hu₁ hu₂
    refine ⟨h_ok, h_discr, h_real, h_cplx, h_pid, u₁, u₂, hu₁, hu₂, hnorm₁, hnorm₂, ?_⟩
    set G := Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂})
    have h_rk : NumberField.Units.rank K45 = 2 := by
      rw [NumberField.Units.rank,
        NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h_real, h_cplx]
    let u_fam : Fin (NumberField.Units.rank K45) → (NumberField.RingOfIntegers K45)ˣ :=
      fun i => (![u₁, u₂] : Fin 2 → (NumberField.RingOfIntegers K45)ˣ) (i.cast h_rk)
    have h_range : Set.range u_fam = {u₁, u₂} := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, u_fam]
      refine ⟨fun ⟨i, hi⟩ => ?_, fun h => h.elim (fun h => ⟨(0 : Fin 2).cast h_rk.symm, by
        simp [h]⟩) (fun h => ⟨(1 : Fin 2).cast h_rk.symm, by simp [h]⟩)⟩
      generalize i.cast h_rk = j at hi; fin_cases j <;> simp [← hi]
    have h_tors : NumberField.Units.torsion K45 =
        Subgroup.closure {(-1 : (NumberField.RingOfIntegers K45)ˣ)} :=
      le_antisymm (fun z hz => by
          rcases (QuinticAux.torsion_mem_iff z).mp hz with rfl | rfl
          exacts [Subgroup.one_mem _, Subgroup.subset_closure rfl])
        ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
          ((QuinticAux.torsion_mem_iff (-1)).mpr (Or.inr rfl))))
    have h_sup : Subgroup.closure (Set.range u_fam) ⊔ NumberField.Units.torsion K45 = G := by
      rw [h_range, h_tors, ← Subgroup.closure_union]; congr 1; ext x; simp [or_comm, or_assoc]
    have h_mul : (G.index : ℝ) * NumberField.Units.regulator K45 =
        NumberField.Units.regOfFamily u_fam := by
      have h_div := NumberField.Units.regOfFamily_div_regulator u_fam
      rw [h_sup] at h_div; exact ((div_eq_iff (NumberField.Units.regulator_pos K45).ne').mp
        h_div).symm
    have h0 : (0 : ℝ) ≤ G.index := Nat.cast_nonneg _
    have h_idx_lt : G.index < 50 := by
      exact_mod_cast (by nlinarith only [h_mul, h_reg_low, h_reg_up h_rk, h0] : (G.index : ℝ) < 50)
    have h_idx_one : G.index = 1 := by
      by_contra hne1; have hge2 : 2 ≤ G.index := by omega
      exact hG_sat G.index.minFac (Nat.minFac_prime (by omega))
        ((by decide : ∀ p ≤ 49, p.Prime → p ≤ 47) _
          ((Nat.minFac_le (by omega)).trans (by omega)) (Nat.minFac_prime (by omega)))
        (Nat.minFac_dvd G.index)
    exact Subgroup.index_eq_one.mp h_idx_one

end SingmastersConjecture
