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
public import SingmastersConjecture.FourFive.Quintic
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.XMinusThetaHom
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.CasselsHalving
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.MumfordNormSquare
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.EvenValOutsideFive
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.PidUnitCoset
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.Mod5UnitImpossible

@[expose] public section

namespace SingmastersConjecture

theorem j45_exact_two_descent (h_mum : J45MumfordRep ℚ)
    [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_discr : NumberField.discr K45 = 848569)
    (h_pid : IsPrincipalIdealRing (NumberField.RingOfIntegers K45))
    (h_units : ∃ (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ),
      ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45 ∧
      ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45 ∧
      Algebra.norm ℚ eps1_45 = -1 ∧
      Algebra.norm ℚ eps2_45 = 1 ∧
      Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂}) = ⊤) :
    (∀ D : J45 ℚ, ∃ (m : Fin 4 → ℤ) (E : J45 ℚ), D = j45LinComb m + (2 : ℤ) • E) ∧
    (∀ m : Fin 4 → ℤ, (∃ E : J45 ℚ, j45LinComb m = (2 : ℤ) • E) →
      ∀ i : Fin 4, (2 : ℤ) ∣ m i) :=
by
  have _ := h_discr
  rcases j45_x_minus_theta_hom h_mum with ⟨δ, hδ_mum, hδ_basis⟩
  rcases j45_mumford_norm_is_square with ⟨h_norm_deg2, h_norm_sq⟩
  rcases j45_pid_unit_square_coset_and_five_vals h_ok h_pid h_units with
    ⟨v5, hv_sq_iff, hv5_exh, hv5_sum, hv5_basis, hpid_coset⟩
  let ψ : Fin 5 → J45 ℚ →+ ZMod 2 := fun j =>
    { toFun := fun D =>
        Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (δ (Additive.toMul D)))
      map_zero' := by
        change Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (δ 1)) = 0
        rw [map_one, map_one]
        rfl
      map_add' := fun D₁ D₂ => by
        change Multiplicative.toAdd
            ((v5 j).valuationOfNeZeroMod 2 (δ (Additive.toMul D₁ * Additive.toMul D₂))) =
          Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (δ (Additive.toMul D₁))) +
          Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (δ (Additive.toMul D₂)))
        rw [map_mul, map_mul, toAdd_mul] }
  have hψ_two : ∀ (j : Fin 5) (E : J45 ℚ), ψ j ((2 : ℤ) • E) = 0 := by
    intro j E
    rw [map_zsmul, zsmul_eq_mul]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  have hψ_basis : ∀ (i : Fin 4) (j : Fin 5),
      ψ j (j45Basis i) = if j = i.castSucc then (0 : ZMod 2) else 1 := by
    intro i j
    rcases hδ_basis i with ⟨hne, hδi⟩
    dsimp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hδi]
    exact hv5_basis i j hne
  have hψ_lin : ∀ (m : Fin 4 → ℤ) (j : Fin 5),
      ψ j (j45LinComb m) =
        ∑ i : Fin 4, (m i : ZMod 2) * (if j = i.castSucc then (0 : ZMod 2) else 1) := by
    intro m j
    have hlin : j45LinComb m = ∑ i : Fin 4, m i • j45Basis i := by
      simp [j45LinComb, j45Basis, Fin.sum_univ_four]
    rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul, hψ_basis i j]
  have hψ_lin_4 : ∀ m : Fin 4 → ℤ,
      ψ 4 (j45LinComb m) = ∑ i : Fin 4, (m i : ZMod 2) := by
    intro m
    rw [hψ_lin]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (4 : Fin 5) ≠ i.castSucc := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [hne]
  have hψ_lin_cast : ∀ (m : Fin 4 → ℤ) (k : Fin 4),
      ψ k.castSucc (j45LinComb m) + (m k : ZMod 2) = ∑ i : Fin 4, (m i : ZMod 2) := by
    intro m k
    rw [hψ_lin]
    fin_cases k <;> simp [Fin.sum_univ_four] <;> ring
  constructor
  · intro D
    rcases (h_mum.2.2.2 D).exists with ⟨⟨a₀, b₀⟩, hred₀, hcls₀⟩
    rcases hδ_mum D a₀ b₀ hred₀ hcls₀ with ⟨hne₀, hδ₀⟩
    have hψ_sum : ∑ j : Fin 5, ψ j D = 0 := by
      let u₀ : K45ˣ :=
        Units.mk0 ((-5 : K45) ^ a₀.natDegree * Polynomial.aeval theta45 a₀) hne₀
      have hsum_u0 := hv5_sum u₀ (h_norm_sq a₀ b₀ hred₀)
      simpa only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hδ₀, u₀] using hsum_u0
    let m : Fin 4 → ℤ := fun i => if ψ 4 D = ψ i.castSucc D then 0 else 1
    have hm_mod : ∀ i : Fin 4, (m i : ZMod 2) = ψ 4 D + ψ i.castSucc D := by
      intro i
      dsimp only [m]
      generalize ψ 4 D = x
      generalize ψ i.castSucc D = y
      fin_cases x <;> fin_cases y <;> decide
    have hchar2 : ∀ z : ZMod 2, z + z = 0 := by
      intro z
      fin_cases z <;> decide
    have hm_sum : ∑ i : Fin 4, (m i : ZMod 2) = ψ 4 D := by
      have hsum5 : ψ 0 D + ψ 1 D + ψ 2 D + ψ 3 D + ψ 4 D = 0 := by
        simpa [Fin.sum_univ_five] using hψ_sum
      simp only [Fin.sum_univ_four, hm_mod]
      change (ψ 4 D + ψ 0 D) + (ψ 4 D + ψ 1 D) + (ψ 4 D + ψ 2 D) + (ψ 4 D + ψ 3 D) = ψ 4 D
      calc (ψ 4 D + ψ 0 D) + (ψ 4 D + ψ 1 D) + (ψ 4 D + ψ 2 D) + (ψ 4 D + ψ 3 D)
          = (ψ 0 D + ψ 1 D + ψ 2 D + ψ 3 D + ψ 4 D) + ψ 4 D + (ψ 4 D + ψ 4 D) := by ring
        _ = 0 + ψ 4 D + 0 := by rw [hsum5, hchar2]
        _ = ψ 4 D := by simp
    let D' : J45 ℚ := D - j45LinComb m
    have hψ_D' : ∀ j : Fin 5, ψ j D' = 0 := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · change ψ 4 (D - j45LinComb m) = 0
        rw [map_sub, hψ_lin_4 m, hm_sum, sub_self]
      · intro k
        change ψ k.castSucc (D - j45LinComb m) = 0
        rw [map_sub]
        have hck := hψ_lin_cast m k
        rw [hm_sum, hm_mod k] at hck
        have hlin_k : ψ k.castSucc (j45LinComb m) = ψ k.castSucc D := by
          have h1 : ψ k.castSucc (j45LinComb m) + (ψ 4 D + ψ k.castSucc D) +
              (ψ 4 D + ψ k.castSucc D) = ψ 4 D + (ψ 4 D + ψ k.castSucc D) :=
            congrArg (· + (ψ 4 D + ψ k.castSucc D)) hck
          rw [add_assoc, hchar2, add_zero, ← add_assoc, hchar2, zero_add] at h1
          exact h1
        rw [hlin_k, sub_self]
    rcases (h_mum.2.2.2 D').exists with ⟨⟨a, b⟩, hred, hcls⟩
    rcases hδ_mum D' a b hred hcls with ⟨hne, hδ'⟩
    let u : K45ˣ :=
      Units.mk0 ((-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a) hne
    have hall_sq :
        ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
          IsSquare (v.valuation K45 (u : K45)) := by
      intro v
      by_cases hv5 : (5 : NumberField.RingOfIntegers K45) ∈ v.asIdeal
      · rcases hv5_exh v hv5 with ⟨j, rfl⟩
        apply (hv_sq_iff (v5 j) u).mp
        have hj0 : Multiplicative.toAdd
            ((v5 j).valuationOfNeZeroMod 2 (QuotientGroup.mk u)) = 0 := by
          have := hψ_D' j
          dsimp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
          rw [hδ'] at this
          exact this
        exact Multiplicative.toAdd.injective (hj0.trans (by rfl))
      · exact j45_even_val_outside_five h_ok h_norm_deg2 h_norm_sq a b hred v hv5
    rcases hpid_coset u (h_norm_sq a b hred) hall_sq with ⟨η, hη, γ, hu_eq⟩
    have hη_one : η = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hη
      rcases hη with rfl | hrest
      · rfl
      · exfalso
        have hη_nt : η ∈ ({-eps1_45, eps2_45, -eps1_45 * eps2_45} : Finset K45) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hrest
        exact j45_mod5_nontrivial_unit_impossible h_ok a b hred η hη_nt γ hu_eq
    have hsq : (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a = γ ^ 2 := by
      simpa only [u, Units.val_mk0, hη_one, one_mul] using hu_eq
    rcases j45_cassels_halving_of_sq h_mum D' a b hred hcls ⟨γ, hsq⟩ with ⟨E, hE⟩
    refine ⟨m, E, ?_⟩
    have hsub : D - j45LinComb m = (2 : ℤ) • E := hE
    rw [sub_eq_iff_eq_add'] at hsub
    exact hsub
  · intro m ⟨E, hE⟩ i
    have h4 : ∑ k : Fin 4, (m k : ZMod 2) = 0 := by
      rw [← hψ_lin_4 m, hE, hψ_two 4 E]
    have hi : (m i : ZMod 2) = 0 := by
      have hci := hψ_lin_cast m i
      rw [hE, hψ_two i.castSucc E, zero_add, h4] at hci
      exact hci
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (m i) 2).mp hi

end SingmastersConjecture
