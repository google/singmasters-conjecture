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
  · have hlowZ : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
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
          have hsc : s = Polynomial.C (s.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hs_deg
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
      rw [hpc]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hpc_ne)
    · by_cases hq0 : q.natDegree = 0
      · right
        have hqc := Polynomial.eq_C_of_natDegree_eq_zero hq0
        have hqc_ne : q.coeff 0 ≠ 0 := by
          intro h0; rw [hqc, h0, map_zero] at hq_ne; exact hq_ne rfl
        rw [hqc]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hqc_ne)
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
    obtain ⟨hG_ne, hG_sat⟩ :=
      quintic_units_prime_saturation h_ok h_real h_cplx u₁ u₂ hu₁ hu₂
    refine ⟨h_ok, h_discr, h_real, h_cplx, h_pid, u₁, u₂, hu₁, hu₂, hnorm₁, hnorm₂, ?_⟩
    set G : Subgroup (NumberField.RingOfIntegers K45)ˣ :=
      Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂})
    have h_rk : NumberField.Units.rank K45 = 2 := by
      rw [NumberField.Units.rank,
          NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        h_real, h_cplx]
    let u_fam : Fin (NumberField.Units.rank K45) → (NumberField.RingOfIntegers K45)ˣ :=
      fun i => (![u₁, u₂] : Fin 2 → (NumberField.RingOfIntegers K45)ˣ) (i.cast h_rk)
    have h_range : Set.range u_fam = {u₁, u₂} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        simp only [u_fam]
        generalize i.cast h_rk = j
        fin_cases j <;> simp
      · rintro (rfl | rfl)
        · exact ⟨(0 : Fin 2).cast h_rk.symm, by simp [u_fam]⟩
        · exact ⟨(1 : Fin 2).cast h_rk.symm, by simp [u_fam]⟩
    have hlowQ : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have hdegQ : (polyF45 ℚ).natDegree = 5 := by
      have heqQ : polyF45 ℚ = Polynomial.X ^ 5 +
          (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      rw [heqQ, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlowQ), Polynomial.natDegree_X_pow]
    have hfQ_ne : polyF45 ℚ ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at hdegQ; omega
    have h_finrank : Module.finrank ℚ K45 = 5 := by
      let pb := AdjoinRoot.powerBasis hfQ_ne
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdegQ]
    have h_tors : NumberField.Units.torsion K45 =
        Subgroup.closure {(-1 : (NumberField.RingOfIntegers K45)ˣ)} := by
      have h_tord : NumberField.Units.torsionOrder K45 = 2 :=
        NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [h_finrank]; exact ⟨2, rfl⟩)
      rw [← NumberField.Units.rootsOfUnity_eq_torsion, h_tord]
      apply le_antisymm
      · intro x hx
        rw [mem_rootsOfUnity] at hx
        have hval : ((x : NumberField.RingOfIntegers K45)) ^ 2 = 1 := by
          have := congrArg Units.val hx
          simpa using this
        rcases sq_eq_one_iff.mp hval with h1 | hm1
        · have : x = 1 := Units.ext h1
          rw [this]
          exact Subgroup.one_mem _
        · have : x = -1 := Units.ext hm1
          rw [this]
          exact Subgroup.subset_closure (Set.mem_singleton _)
      · rw [Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_rootsOfUnity]
        simp
    have h_sup : Subgroup.closure (Set.range u_fam) ⊔ NumberField.Units.torsion K45 = G := by
      rw [h_range, h_tors, ← Subgroup.closure_union]
      congr 1
      ext x
      simp [or_comm, or_assoc]
    have h_div := NumberField.Units.regOfFamily_div_regulator u_fam
    rw [h_sup] at h_div
    have h_rpos : 0 < NumberField.Units.regulator K45 := NumberField.Units.regulator_pos K45
    have h_reg_lt : NumberField.Units.regOfFamily u_fam < 33 := h_reg_up h_rk
    have h_mul : (G.index : ℝ) * NumberField.Units.regulator K45 =
        NumberField.Units.regOfFamily u_fam := ((div_eq_iff h_rpos.ne').mp h_div).symm
    have h_idx_nn : (0 : ℝ) ≤ (G.index : ℝ) := Nat.cast_nonneg G.index
    have h_idx_real : (G.index : ℝ) < 50 := by
      nlinarith only [h_mul, h_reg_low, h_reg_lt, h_idx_nn]
    have h_idx_lt : G.index < 50 := by exact_mod_cast h_idx_real
    have h_idx_one : G.index = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ G.index := by omega
      let ℓ := G.index.minFac
      have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
      have hℓ_dvd : ℓ ∣ G.index := Nat.minFac_dvd G.index
      have hℓ_le49 : ℓ ≤ 49 := (Nat.minFac_le (by omega)).trans (by omega)
      have hℓ_ne48 : ℓ ≠ 48 := by
        intro h; rw [h] at hℓ_prime; exact absurd hℓ_prime (by decide)
      have hℓ_ne49 : ℓ ≠ 49 := by
        intro h; rw [h] at hℓ_prime; exact absurd hℓ_prime (by decide)
      exact hG_sat ℓ hℓ_prime (by omega) hℓ_dvd
    exact Subgroup.index_eq_one.mp h_idx_one

end SingmastersConjecture
