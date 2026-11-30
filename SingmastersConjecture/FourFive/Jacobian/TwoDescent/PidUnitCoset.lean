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
public import SingmastersConjecture.FourFive.Jacobian.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem j45_pid_unit_square_coset_and_five_vals [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_pid : IsPrincipalIdealRing (NumberField.RingOfIntegers K45))
    (h_units : ∃ (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ),
      ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45 ∧
      ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45 ∧
      Algebra.norm ℚ eps1_45 = -1 ∧
      Algebra.norm ℚ eps2_45 = 1 ∧
      Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂}) = ⊤) :
    ∃ v5 : Fin 5 → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
      (∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45)) (u : K45ˣ),
        v.valuationOfNeZeroMod 2 (QuotientGroup.mk u) = 1 ↔
          IsSquare (v.valuation K45 (u : K45))) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        (5 : NumberField.RingOfIntegers K45) ∈ v.asIdeal → ∃ j : Fin 5, v = v5 j) ∧
      (∀ u : K45ˣ, (∃ r : ℚ, r ≠ 0 ∧ Algebra.norm ℚ (u : K45) = r ^ 2) →
        ∑ j : Fin 5,
          Multiplicative.toAdd
            ((v5 j).valuationOfNeZeroMod 2 (QuotientGroup.mk u)) = (0 : ZMod 2)) ∧
      (∀ (i : Fin 4) (j : Fin 5)
          (hne : (5 : K45) * (((![-2, -1, 0, 1] : Fin 4 → ℚ) i : K45) - theta45) ≠ 0),
        Multiplicative.toAdd
          ((v5 j).valuationOfNeZeroMod 2
            (QuotientGroup.mk
              (Units.mk0
                ((5 : K45) * (((![-2, -1, 0, 1] : Fin 4 → ℚ) i : K45) - theta45)) hne))) =
          if j = i.castSucc then (0 : ZMod 2) else 1) ∧
      (∀ u : K45ˣ, (∃ r : ℚ, r ≠ 0 ∧ Algebra.norm ℚ (u : K45) = r ^ 2) →
        (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
          IsSquare (v.valuation K45 (u : K45))) →
        ∃ η ∈ ({(1 : K45), -eps1_45, eps2_45, -eps1_45 * eps2_45} : Finset K45),
          ∃ γ : K45, (u : K45) = η * γ ^ 2) :=
by
  have hsq_exp : ∀ k : ℤ, IsSquare (WithZero.exp k) ↔ (2 : ℤ) ∣ k := by
    intro k
    constructor
    · rintro ⟨y, hy⟩
      have hy_ne : y ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hy
        exact WithZero.exp_ne_zero hy
      let m : ℤ := Multiplicative.toAdd (WithZero.unzero hy_ne)
      have hy_eq : y = WithZero.exp m := by
        change y = ((Multiplicative.ofAdd m : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
        rw [ofAdd_toAdd, WithZero.coe_unzero hy_ne]
      rw [hy_eq, ← WithZero.exp_add] at hy
      have hk : k = m + m := WithZero.exp_inj.mp hy
      exact ⟨m, by omega⟩
    · rintro ⟨m, rfl⟩
      refine ⟨WithZero.exp m, ?_⟩
      rw [← WithZero.exp_add]
      congr 1
      omega
  have hsq_lt_one : ∀ x : WithZero (Multiplicative ℤ),
      x ≠ 0 → IsSquare x → x < 1 → x ≤ WithZero.exp (-2) := by
    intro x hx_ne hx_sq hx_lt
    let k : ℤ := Multiplicative.toAdd (WithZero.unzero hx_ne)
    have hx_eq : x = WithZero.exp k := by
      change x = ((Multiplicative.ofAdd k : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
      rw [ofAdd_toAdd, WithZero.coe_unzero hx_ne]
    rw [hx_eq] at hx_sq hx_lt ⊢
    rcases (hsq_exp k).mp hx_sq with ⟨m, hm⟩
    rw [hm] at hx_lt ⊢
    have hlt0 : WithZero.exp (2 * m) < WithZero.exp (0 : ℤ) := by
      simpa [WithZero.exp_zero] using hx_lt
    have hm_lt : 2 * m < 0 := WithZero.exp_lt_exp.mp hlt0
    exact WithZero.exp_le_exp.mpr (by omega)
  have hsq_cancel : ∀ a b : WithZero (Multiplicative ℤ),
      a ≠ 0 → b ≠ 0 → IsSquare (a ^ 2 * b) → IsSquare b := by
    intro a b ha_ne hb_ne hsq
    let ka : ℤ := Multiplicative.toAdd (WithZero.unzero ha_ne)
    let kb : ℤ := Multiplicative.toAdd (WithZero.unzero hb_ne)
    have ha_eq : a = WithZero.exp ka := by
      change a = ((Multiplicative.ofAdd ka : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
      rw [ofAdd_toAdd, WithZero.coe_unzero ha_ne]
    have hb_eq : b = WithZero.exp kb := by
      change b = ((Multiplicative.ofAdd kb : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
      rw [ofAdd_toAdd, WithZero.coe_unzero hb_ne]
    rw [ha_eq, hb_eq, sq, ← WithZero.exp_add, ← WithZero.exp_add] at hsq
    rcases (hsq_exp (ka + ka + kb)).mp hsq with ⟨m, hm⟩
    rw [hb_eq, hsq_exp]
    exact ⟨m - ka, by omega⟩
  have hC1 : ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45)) (u : K45ˣ),
      v.valuationOfNeZeroMod 2 (QuotientGroup.mk u) = 1 ↔
        IsSquare (v.valuation K45 (u : K45)) := by
    intro v u
    let k : ℤ := Multiplicative.toAdd (v.valuationOfNeZero u)
    have hval_eq : v.valuation K45 (u : K45) = WithZero.exp k := by
      rw [← v.valuationOfNeZero_eq u]
      change ((v.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        ((Multiplicative.ofAdd k : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
      rw [ofAdd_toAdd]
    have hlhs : v.valuationOfNeZeroMod 2 (QuotientGroup.mk u) = 1 ↔ (2 : ℤ) ∣ k := by
      rw [← toAdd_eq_zero]
      have hrfl : Multiplicative.toAdd (v.valuationOfNeZeroMod 2 (QuotientGroup.mk u)) =
          ((k : ℤ) : ZMod 2) := rfl
      rw [hrfl, ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_cast
    rw [hlhs, hval_eq, hsq_exp]
  have hclear_den : ∀ u : K45ˣ,
      ∃ (z b : NumberField.RingOfIntegers K45),
        z ≠ 0 ∧ b ≠ 0 ∧ (z : K45) = (u : K45) * (b : K45) ^ 2 := by
    intro u
    rcases IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K45) (u : K45) with
      ⟨a, b, hb_mem, hab⟩
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
    have hbK_ne : (b : K45) ≠ 0 := fun h0 => hb_ne (Subtype.ext h0)
    have hab' : (a : K45) / (b : K45) = (u : K45) := by
      simpa only [NumberField.RingOfIntegers.coe_eq_algebraMap] using hab
    have haK_eq : (a : K45) = (u : K45) * (b : K45) := (div_eq_iff hbK_ne).mp hab'
    have ha_ne : a ≠ 0 := by
      intro h0
      have haK : (a : K45) = 0 := congrArg Subtype.val h0
      rw [haK] at haK_eq
      exact (mul_ne_zero u.ne_zero hbK_ne) haK_eq.symm
    refine ⟨a * b, b, mul_ne_zero ha_ne hb_ne, hb_ne, ?_⟩
    change (a : K45) * (b : K45) = (u : K45) * (b : K45) ^ 2
    rw [haK_eq]
    ring
  have hFZ_monic : (polyF45 ℤ).Monic := by
    have heq : polyF45 ℤ = Polynomial.X ^ 5 +
        (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    rw [heq]
    exact (Polynomial.monic_X_pow 5).add_of_left (by compute_degree!)
  have hF_map : Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) = polyF45 ℚ := by
    simp [polyF45]
  have hFQ_monic : (polyF45 ℚ).Monic := by
    rw [← hF_map]
    exact hFZ_monic.map (Int.castRingHom ℚ)
  have hsplit :
      ∃ (v5 : Fin 5 → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45))
        (π : Fin 5 → NumberField.RingOfIntegers K45),
        (∀ j : Fin 5, ((π j : NumberField.RingOfIntegers K45) : K45) =
          (((![-2, -1, 0, 1, 2] : Fin 5 → ℤ) j : K45) - theta45)) ∧
        (∏ j : Fin 5, π j = (5 : NumberField.RingOfIntegers K45)) ∧
        (∀ j : Fin 5, (v5 j).asIdeal = Ideal.span {π j}) ∧
        (∀ j : Fin 5, Ideal.absNorm (v5 j).asIdeal = 5) ∧
        (∀ j k : Fin 5, j ≠ k → π k ∉ (v5 j).asIdeal) ∧
        (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
          (5 : NumberField.RingOfIntegers K45) ∈ v.asIdeal → ∃ j : Fin 5, v = v5 j) := by
    have hθ_mem : theta45 ∈ integralClosure ℤ K45 := by
      rw [h_ok]
      exact Algebra.subset_adjoin (Set.mem_singleton theta45)
    let θO : NumberField.RingOfIntegers K45 := ⟨theta45, hθ_mem⟩
    let x5 : Fin 5 → ℤ := ![-2, -1, 0, 1, 2]
    let π : Fin 5 → NumberField.RingOfIntegers K45 :=
      fun j => (x5 j : NumberField.RingOfIntegers K45) - θO
    have hπ_coe : ∀ j : Fin 5, ((π j : NumberField.RingOfIntegers K45) : K45) =
        ((x5 j : ℤ) : K45) - theta45 := by
      intro j
      push_cast [π, θO]
      rfl
    have hθ_rootQ : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
      rw [theta45, Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root (polyF45 ℚ)
    have hθ_eq : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
      simpa [polyF45, map_ofNat] using hθ_rootQ
    have hθO_eq : θO ^ 5 - 5 * θO ^ 3 + 4 * θO + 5 = 0 := by
      apply Subtype.ext
      push_cast [θO]
      exact hθ_eq
    have hprod : ∏ j : Fin 5, π j = (5 : NumberField.RingOfIntegers K45) := by
      rw [Fin.prod_univ_five]
      simp only [π, x5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      linear_combination -hθO_eq
    have hπ_ne : ∀ j : Fin 5, π j ≠ 0 := by
      intro j h0
      have h5zero : (5 : NumberField.RingOfIntegers K45) = 0 := by
        rw [← hprod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      have h5K : (5 : K45) = 0 := by
        simpa using congrArg (fun z : NumberField.RingOfIntegers K45 => (z : K45)) h5zero
      exact absurd h5K (by norm_num)
    have h5_mem_span : ∀ j : Fin 5, (5 : NumberField.RingOfIntegers K45) ∈ Ideal.span {π j} := by
      intro j
      rw [Ideal.mem_span_singleton, ← hprod]
      exact Finset.dvd_prod_of_mem π (Finset.mem_univ j)
    have hθ_rootZ : Polynomial.aeval theta45 (polyF45 ℤ) = 0 := by
      simpa [polyF45, map_ofNat] using hθ_eq
    have h_int : IsIntegral ℤ theta45 := ⟨polyF45 ℤ, hFZ_monic, hθ_rootZ⟩
    have hminQ : minpoly ℚ theta45 = polyF45 ℚ :=
      (minpoly.eq_of_irreducible_of_monic Fact.out hθ_rootQ hFQ_monic).symm
    have hminZ : minpoly ℤ theta45 = polyF45 ℤ := by
      have hmap : minpoly ℚ theta45 = Polynomial.map (Int.castRingHom ℚ) (minpoly ℤ theta45) :=
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h_int
      have hmap' : Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) =
          Polynomial.map (Int.castRingHom ℚ) (minpoly ℤ theta45) :=
        hF_map.trans (hminQ.symm.trans hmap)
      exact (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap').symm
    let e : NumberField.RingOfIntegers K45 ≃ₐ[ℤ] AdjoinRoot (minpoly ℤ theta45) :=
      (Subalgebra.equivOfEq (integralClosure ℤ K45) ZTheta45 h_ok).trans
        (minpoly.equivAdjoin h_int).symm
    have he_symm_root : e.symm (AdjoinRoot.root (minpoly ℤ theta45)) = θO := by
      apply Subtype.ext
      change ((minpoly.equivAdjoin h_int (AdjoinRoot.root (minpoly ℤ theta45)) : ZTheta45) : K45) =
          theta45
      rw [minpoly.coe_equivAdjoin]
      simp [AdjoinRoot.Minpoly.toAdjoin]
    have he_θO : e θO = AdjoinRoot.root (minpoly ℤ theta45) := by
      rw [← he_symm_root, AlgEquiv.apply_symm_apply]
    have heval_zero : ∀ j : Fin 5,
        Polynomial.eval₂ (Int.castRingHom (ZMod 5)) (x5 j : ZMod 5) (minpoly ℤ theta45) = 0 := by
      have hx5_root : ∀ j : Fin 5,
          ((x5 j : ZMod 5) ^ 5 - 5 * (x5 j : ZMod 5) ^ 3 + 4 * (x5 j : ZMod 5) + 5) = 0 := by
        decide
      intro j
      rw [hminZ]
      simp only [polyF45, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
      exact hx5_root j
    have hx5_ne : ∀ j k : Fin 5, j ≠ k → (x5 k : ZMod 5) - (x5 j : ZMod 5) ≠ 0 := by decide
    let φ : Fin 5 → NumberField.RingOfIntegers K45 →+* ZMod 5 := fun j =>
      (AdjoinRoot.lift (Int.castRingHom (ZMod 5)) (x5 j : ZMod 5) (heval_zero j)).comp e.toRingHom
    have hφ_apply : ∀ (j : Fin 5) (z : NumberField.RingOfIntegers K45),
        φ j z = AdjoinRoot.lift (Int.castRingHom (ZMod 5)) (x5 j : ZMod 5) (heval_zero j) (e z) :=
      fun _ _ => rfl
    have hφ_θO : ∀ j : Fin 5, φ j θO = (x5 j : ZMod 5) := by
      intro j
      rw [hφ_apply, he_θO, AdjoinRoot.lift_root]
    have hφ_surj : ∀ j : Fin 5, Function.Surjective (φ j) := by
      intro j y
      refine ⟨(y.val : NumberField.RingOfIntegers K45), ?_⟩
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hφ_ker : ∀ j : Fin 5, RingHom.ker (φ j) = Ideal.span {π j} := by
      intro j
      apply le_antisymm
      · intro z hz
        rw [RingHom.mem_ker, hφ_apply] at hz
        rcases AdjoinRoot.mk_surjective (e z) with ⟨g, hg⟩
        have hgeval0 : ((g.eval (x5 j) : ℤ) : ZMod 5) = 0 := by
          have h1 : Polynomial.eval₂ (Int.castRingHom (ZMod 5)) (x5 j : ZMod 5) g = 0 := by
            rw [← hg, AdjoinRoot.lift_mk] at hz
            exact hz
          have h2 := Polynomial.hom_eval₂ g (RingHom.id ℤ) (Int.castRingHom (ZMod 5)) (x5 j)
          simp only [RingHom.comp_id, eq_intCast] at h2
          change (Int.castRingHom (ZMod 5)) (g.eval (x5 j)) =
            Polynomial.eval₂ (Int.castRingHom (ZMod 5)) (x5 j : ZMod 5) g at h2
          simpa [h1] using h2
        have h5dvd : (5 : ℤ) ∣ g.eval (x5 j) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (g.eval (x5 j)) 5).mp hgeval0
        rcases h5dvd with ⟨c, hc⟩
        have hroot_sub : (g - Polynomial.C (g.eval (x5 j))).IsRoot (x5 j) := by
          simp [Polynomial.IsRoot.def]
        rcases Polynomial.dvd_iff_isRoot.mpr hroot_sub with ⟨q, hq⟩
        have hg_decomp : g = Polynomial.C c * Polynomial.C 5 +
            (-q) * (Polynomial.C (x5 j) - Polynomial.X) := by
          have hq' : g = Polynomial.C (g.eval (x5 j)) + (Polynomial.X - Polynomial.C (x5 j)) * q :=
            eq_add_of_sub_eq' hq
          rw [hq', hc, map_mul, map_ofNat]
          ring
        have hz_eq : z = (c : NumberField.RingOfIntegers K45) *
            (5 : NumberField.RingOfIntegers K45) +
            e.symm (AdjoinRoot.mk (minpoly ℤ theta45) (-q)) * π j := by
          have hmk : e.symm (AdjoinRoot.mk (minpoly ℤ theta45) g) = z := by
            rw [hg, AlgEquiv.symm_apply_apply]
          rw [← hmk, hg_decomp]
          have hmkC : ∀ a : ℤ, e.symm (AdjoinRoot.mk (minpoly ℤ theta45) (Polynomial.C a)) =
              (a : NumberField.RingOfIntegers K45) := by
            intro a
            change e.symm (AdjoinRoot.of (minpoly ℤ theta45) a) = _
            change e.symm (algebraMap ℤ (AdjoinRoot (minpoly ℤ theta45)) a) = _
            rw [AlgEquiv.commutes]
            rfl
          have hmkX : e.symm (AdjoinRoot.mk (minpoly ℤ theta45) Polynomial.X) = θO := by
            change e.symm (AdjoinRoot.root (minpoly ℤ theta45)) = θO
            exact he_symm_root
          simp only [map_add, map_mul, map_sub, hmkC, hmkX, π, Int.cast_ofNat]
        rw [hz_eq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (h5_mem_span j))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton (π j))))
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        simp only [π, map_sub, map_intCast, hφ_θO, sub_self]
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hmax : ∀ j : Fin 5, (Ideal.span {π j}).IsMaximal := by
      intro j
      rw [← hφ_ker j]
      exact RingHom.ker_isMaximal_of_surjective (φ j) (hφ_surj j)
    have hspan_ne_bot : ∀ j : Fin 5, Ideal.span {π j} ≠ ⊥ := fun j =>
      Ideal.span_singleton_eq_bot.not.mpr (hπ_ne j)
    let v5 : Fin 5 → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45) :=
      fun j => ⟨Ideal.span {π j}, (hmax j).isPrime, hspan_ne_bot j⟩
    have hv5_norm : ∀ j : Fin 5, Ideal.absNorm (v5 j).asIdeal = 5 := by
      intro j
      change Ideal.absNorm (Ideal.span {π j}) = 5
      rw [← hφ_ker j, Ideal.absNorm_apply, Submodule.cardQuot_apply,
        Nat.card_congr (RingHom.quotientKerEquivOfSurjective (hφ_surj j)).toEquiv, Nat.card_zmod]
    have hv5_disj : ∀ j k : Fin 5, j ≠ k → π k ∉ (v5 j).asIdeal := by
      intro j k hjk hmem
      change π k ∈ Ideal.span {π j} at hmem
      rw [← hφ_ker j, RingHom.mem_ker] at hmem
      simp only [π, map_sub, map_intCast, hφ_θO] at hmem
      exact hx5_ne j k hjk hmem
    have hC2 : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        (5 : NumberField.RingOfIntegers K45) ∈ v.asIdeal → ∃ j : Fin 5, v = v5 j := by
      intro v hv5
      rw [← hprod] at hv5
      rcases (v.isPrime.prod_mem_iff).mp hv5 with ⟨j, _, hj_mem⟩
      have hle : (v5 j).asIdeal ≤ v.asIdeal := by
        change Ideal.span {π j} ≤ v.asIdeal
        rw [Ideal.span_singleton_le_iff_mem]
        exact hj_mem
      have heq : (v5 j).asIdeal = v.asIdeal := (hmax j).eq_of_le v.isPrime.ne_top hle
      exact ⟨j, IsDedekindDomain.HeightOneSpectrum.ext heq.symm⟩
    exact ⟨v5, π, hπ_coe, hprod, fun _ => rfl, hv5_norm, hv5_disj, hC2⟩
  rcases hsplit with ⟨v5, π, hπ_coe, hprod, hv5_span, hv5_norm, hv5_disj, hC2⟩
  have hπ_ne : ∀ j : Fin 5, π j ≠ 0 := by
    intro j
    exact Ideal.span_singleton_eq_bot.not.mp (hv5_span j ▸ (v5 j).ne_bot)
  have hπ_prime : ∀ j : Fin 5, Prime (π j) := by
    intro j
    exact (Ideal.span_singleton_prime (hπ_ne j)).mp (hv5_span j ▸ (v5 j).isPrime)
  have hv5_val_π : ∀ j k : Fin 5,
      (v5 j).intValuation (π k) = if j = k then WithZero.exp (-1) else 1 := by
    classical
    intro j k
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, (v5 j).intValuation_if_neg (hπ_ne j), ← hv5_span j,
        Associates.count_self (Associates.irreducible_mk.mpr (v5 j).irreducible)]
      simp
    · rw [if_neg hjk]
      exact (v5 j).intValuation_eq_one_iff.mpr (hv5_disj j k hjk)
  have hexp_neg_one_pow : ∀ n : ℕ, (WithZero.exp (-1 : ℤ)) ^ n = WithZero.exp (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp [WithZero.exp_zero]
    | succ n ih =>
      rw [pow_succ, ih, ← WithZero.exp_add]
      congr 1
      omega
  have hstrip_one : ∀ (j : Fin 5) (x : NumberField.RingOfIntegers K45), x ≠ 0 →
      ∃ (e : ℕ) (x₀ : NumberField.RingOfIntegers K45),
        x = (π j) ^ e * x₀ ∧ x₀ ≠ 0 ∧ ¬ (π j ∣ x₀) := by
    intro j x hx
    suffices h : ∀ (N : ℕ) (x : NumberField.RingOfIntegers K45),
        Ideal.absNorm (Ideal.span {x}) = N → x ≠ 0 →
        ∃ (e : ℕ) (x₀ : NumberField.RingOfIntegers K45),
          x = (π j) ^ e * x₀ ∧ x₀ ≠ 0 ∧ ¬ (π j ∣ x₀) from h _ x rfl hx
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro x hN hx
      by_cases hdvd : π j ∣ x
      · rcases hdvd with ⟨x₁, rfl⟩
        have hx₁ : x₁ ≠ 0 := right_ne_zero_of_mul hx
        have hnorm_eq : Ideal.absNorm (Ideal.span {π j * x₁}) =
            5 * Ideal.absNorm (Ideal.span {x₁}) := by
          rw [← Ideal.span_singleton_mul_span_singleton, map_mul, ← hv5_span j, hv5_norm j]
        have hx₁_bot : Ideal.span {x₁} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx₁
        have hx₁_pos : 0 < Ideal.absNorm (Ideal.span {x₁}) :=
          Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hx₁_bot)
        have hlt : Ideal.absNorm (Ideal.span {x₁}) < N := by omega
        rcases ih (Ideal.absNorm (Ideal.span {x₁})) hlt x₁ rfl hx₁ with ⟨e₁, x₀, hx₁_eq, hx₀_ne,
            hx₀_ndvd⟩
        exact ⟨e₁ + 1, x₀, by rw [hx₁_eq, pow_succ', mul_assoc], hx₀_ne, hx₀_ndvd⟩
      · exact ⟨0, x, by simp, hx, hdvd⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hC3 : ∀ u : K45ˣ, (∃ r : ℚ, r ≠ 0 ∧ Algebra.norm ℚ (u : K45) = r ^ 2) →
      ∑ j : Fin 5,
        Multiplicative.toAdd
          ((v5 j).valuationOfNeZeroMod 2 (QuotientGroup.mk u)) = (0 : ZMod 2) := by
    rintro u ⟨r, hr_ne, hnorm_u⟩
    rcases hclear_den u with ⟨z, b, hz_ne, hb_ne, hzK_eq⟩
    have hbK_ne : (b : K45) ≠ 0 := fun h0 => hb_ne (Subtype.ext h0)
    have hzK_ne : (z : K45) ≠ 0 := fun h0 => hz_ne (Subtype.ext h0)
    let uz : K45ˣ := Units.mk0 (z : K45) hzK_ne
    let ub : K45ˣ := Units.mk0 (b : K45) hbK_ne
    have huz_eq : uz = u * ub ^ 2 := by
      apply Units.ext
      simpa [uz, ub] using hzK_eq
    rcases hstrip_one 0 z hz_ne with ⟨e0, z1, hz0, hz1_ne, hnd0⟩
    rcases hstrip_one 1 z1 hz1_ne with ⟨e1, z2, hz1, hz2_ne, hnd1⟩
    rcases hstrip_one 2 z2 hz2_ne with ⟨e2, z3, hz2, hz3_ne, hnd2⟩
    rcases hstrip_one 3 z3 hz3_ne with ⟨e3, z4, hz3, hz4_ne, hnd3⟩
    rcases hstrip_one 4 z4 hz4_ne with ⟨e4, y, hz4, hy_ne, hnd4⟩
    let e : Fin 5 → ℕ := ![e0, e1, e2, e3, e4]
    have hz_fac : z = (∏ j : Fin 5, (π j) ^ (e j)) * y := by
      rw [Fin.prod_univ_five]
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hz0, hz1, hz2, hz3, hz4]
      ring
    have hy_ndvd : ∀ j : Fin 5, ¬ (π j ∣ y) := by
      have hd4 : y ∣ z4 := ⟨(π 4) ^ e4, by rw [hz4, mul_comm]⟩
      have hd3 : y ∣ z3 := dvd_trans hd4 ⟨(π 3) ^ e3, by rw [hz3, mul_comm]⟩
      have hd2 : y ∣ z2 := dvd_trans hd3 ⟨(π 2) ^ e2, by rw [hz2, mul_comm]⟩
      have hd1 : y ∣ z1 := dvd_trans hd2 ⟨(π 1) ^ e1, by rw [hz1, mul_comm]⟩
      intro j hj
      fin_cases j
      · exact hnd0 (dvd_trans hj hd1)
      · exact hnd1 (dvd_trans hj hd2)
      · exact hnd2 (dvd_trans hj hd3)
      · exact hnd3 (dvd_trans hj hd4)
      · exact hnd4 hj
    have hv5_z : ∀ j : Fin 5, (v5 j).intValuation z = WithZero.exp (-(e j : ℤ)) := by
      intro j
      have hy_val : (v5 j).intValuation y = 1 := by
        apply (v5 j).intValuation_eq_one_iff.mpr
        rw [hv5_span j, Ideal.mem_span_singleton]
        exact hy_ndvd j
      rw [hz_fac, map_mul, map_prod, hy_val, mul_one, Finset.prod_eq_single j]
      · rw [map_pow, hv5_val_π j j, if_pos rfl, hexp_neg_one_pow]
      · intro k _ hkj
        rw [map_pow, hv5_val_π j k, if_neg (Ne.symm hkj), one_pow]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    have hval_u_mod2 : ∀ j : Fin 5,
        Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (QuotientGroup.mk u)) =
          ((e j : ℕ) : ZMod 2) := by
      intro j
      have hsame : Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (QuotientGroup.mk uz)) =
          Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (QuotientGroup.mk u)) := by
        rw [huz_eq, sq, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          ((v5 j).valuationOfNeZeroMod 2).map_mul, ((v5 j).valuationOfNeZeroMod 2).map_mul,
          toAdd_mul, toAdd_mul]
        have h2x : ∀ t : ZMod 2, t + t = 0 := by decide
        rw [h2x, add_zero]
      rw [← hsame]
      have hv_uz : ((v5 j).valuationOfNeZero uz : WithZero (Multiplicative ℤ)) =
          WithZero.exp (-(e j : ℤ)) := by
        rw [(v5 j).valuationOfNeZero_eq uz]
        change (v5 j).valuation K45 (z : K45) = _
        rw [NumberField.RingOfIntegers.coe_eq_algebraMap, (v5 j).valuation_of_algebraMap, hv5_z j]
      have hv_uz' : (v5 j).valuationOfNeZero uz = Multiplicative.ofAdd (-(e j : ℤ)) :=
        WithZero.coe_inj.mp hv_uz
      have hrfl : Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (QuotientGroup.mk uz)) =
          ((Multiplicative.toAdd ((v5 j).valuationOfNeZero uz) : ℤ) : ZMod 2) := rfl
      rw [hrfl, hv_uz', toAdd_ofAdd, Int.cast_neg, Int.cast_natCast]
      have hneg : ∀ t : ZMod 2, -t = t := by decide
      exact hneg _
    have h5_ndvd_y : ¬ (5 ∣ Ideal.absNorm (Ideal.span {y})) := by
      intro h5
      have hy_bot : Ideal.span {y} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hy_ne
      have : Finite (NumberField.RingOfIntegers K45 ⧸ Ideal.span {y}) :=
        Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {y}) hy_bot
      let : Fintype (NumberField.RingOfIntegers K45 ⧸ Ideal.span {y}) := Fintype.ofFinite _
      have h5_card : 5 ∣ Fintype.card (NumberField.RingOfIntegers K45 ⧸ Ideal.span {y}) := by
        rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at h5
      rcases exists_prime_addOrderOf_dvd_card 5 h5_card with ⟨wbar, hwbar⟩
      rcases Ideal.Quotient.mk_surjective wbar with ⟨w, rfl⟩
      have hw_ndvd : ¬ (y ∣ w) := by
        intro hyw
        have hmk0 : Ideal.Quotient.mk (Ideal.span {y}) w = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr hyw)
        rw [hmk0, addOrderOf_zero] at hwbar
        omega
      have h5w_dvd : y ∣ (5 : NumberField.RingOfIntegers K45) * w := by
        have h5smul : (5 : ℕ) • Ideal.Quotient.mk (Ideal.span {y}) w = 0 := by
          rw [← hwbar]
          exact addOrderOf_nsmul_eq_zero _
        rw [← map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton] at h5smul
        exact h5smul
      have hcancel : ∀ (p x : NumberField.RingOfIntegers K45),
          Prime p → ¬ (p ∣ y) → y ∣ p * x → y ∣ x := by
        intro p x hp hpy hypx
        rcases hypx with ⟨t, ht⟩
        have hp_dvd : p ∣ y * t := ⟨x, ht.symm⟩
        rcases hp.dvd_or_dvd hp_dvd with h1 | ⟨t', rfl⟩
        · exact absurd h1 hpy
        · refine ⟨t', ?_⟩
          apply mul_left_cancel₀ hp.ne_zero
          rw [ht]
          ring
      rw [← hprod, Fin.prod_univ_five, mul_assoc, mul_assoc, mul_assoc, mul_assoc] at h5w_dvd
      have h1 := hcancel (π 0) _ (hπ_prime 0) (hy_ndvd 0) h5w_dvd
      have h2 := hcancel (π 1) _ (hπ_prime 1) (hy_ndvd 1) h1
      have h3 := hcancel (π 2) _ (hπ_prime 2) (hy_ndvd 2) h2
      have h4 := hcancel (π 3) _ (hπ_prime 3) (hy_ndvd 3) h3
      have h5' := hcancel (π 4) _ (hπ_prime 4) (hy_ndvd 4) h4
      exact hw_ndvd h5'
    have hnorm_z_eq : Ideal.absNorm (Ideal.span {z}) =
        5 ^ (∑ j : Fin 5, e j) * Ideal.absNorm (Ideal.span {y}) := by
      have hspan_z : Ideal.span {z} =
          Ideal.span {π 0} ^ e0 * Ideal.span {π 1} ^ e1 * Ideal.span {π 2} ^ e2 *
            Ideal.span {π 3} ^ e3 * Ideal.span {π 4} ^ e4 * Ideal.span {y} := by
        rw [hz_fac, Fin.prod_univ_five]
        simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
      rw [hspan_z]
      simp only [map_mul, map_pow, ← hv5_span, hv5_norm, Fin.sum_univ_five, e,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hy_norm_ne : Ideal.absNorm (Ideal.span {y}) ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hy_ne)
    have hfac_z5 : (Ideal.absNorm (Ideal.span {z})).factorization 5 = ∑ j : Fin 5, e j := by
      rw [hnorm_z_eq, Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hy_norm_ne,
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_five, mul_one,
        Nat.factorization_eq_zero_of_not_dvd h5_ndvd_y, add_zero]
    let q : ℚ := r * Algebra.norm ℚ (b : K45)
    have hnorm_z_q : ((Algebra.norm ℤ z : ℤ) : ℚ) = q ^ 2 := by
      rw [Algebra.coe_norm_int z, hzK_eq, map_mul, map_pow, hnorm_u]
      simp only [q]
      ring
    have hz_norm_ne : Ideal.absNorm (Ideal.span {z}) ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hz_ne)
    have hnz_int_ne : Algebra.norm ℤ z ≠ 0 := by
      intro h0
      apply hz_norm_ne
      rw [Ideal.absNorm_span_singleton, h0, Int.natAbs_zero]
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hnorm_z_q
      exact hnz_int_ne (Int.cast_eq_zero.mp hnorm_z_q)
    have hnorm_nat_eq : Ideal.absNorm (Ideal.span {z}) * q.den ^ 2 = q.num.natAbs ^ 2 := by
      have hmulQ : ((Algebra.norm ℤ z * (q.den : ℤ) ^ 2 : ℤ) : ℚ) = ((q.num ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [hnorm_z_q, ← mul_pow, Rat.mul_den_eq_num]
      have hmulZ : Algebra.norm ℤ z * (q.den : ℤ) ^ 2 = q.num ^ 2 :=
        Int.cast_injective hmulQ
      have hnat := congrArg Int.natAbs hmulZ
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_pow,
        ← Ideal.absNorm_span_singleton z] at hnat
      exact hnat
    have hfac_eq := congrArg (fun n : ℕ => n.factorization 5) hnorm_nat_eq
    rw [Nat.factorization_mul hz_norm_ne (pow_ne_zero 2 q.den_ne_zero), Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, hfac_z5] at hfac_eq
    have heven : 2 ∣ ∑ j : Fin 5, e j := by omega
    calc
      ∑ j : Fin 5, Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (QuotientGroup.mk u))
          = ∑ j : Fin 5, ((e j : ℕ) : ZMod 2) := Finset.sum_congr rfl fun j _ => hval_u_mod2 j
      _ = (((∑ j : Fin 5, e j : ℕ) : ℕ) : ZMod 2) := (Nat.cast_sum Finset.univ e).symm
      _ = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr heven
  have hv5_five : ∀ j : Fin 5,
      (v5 j).intValuation (5 : NumberField.RingOfIntegers K45) = WithZero.exp (-1) := by
    intro j
    rw [← hprod, map_prod, Finset.prod_eq_single j]
    · rw [hv5_val_π j j, if_pos rfl]
    · intro k _ hkj
      rw [hv5_val_π j k, if_neg (Ne.symm hkj)]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have hC4 : ∀ (i : Fin 4) (j : Fin 5)
      (hne : (5 : K45) * (((![-2, -1, 0, 1] : Fin 4 → ℚ) i : K45) - theta45) ≠ 0),
      Multiplicative.toAdd
        ((v5 j).valuationOfNeZeroMod 2
          (QuotientGroup.mk
            (Units.mk0
              ((5 : K45) * (((![-2, -1, 0, 1] : Fin 4 → ℚ) i : K45) - theta45)) hne))) =
        if j = i.castSucc then (0 : ZMod 2) else 1 := by
    intro i j hne
    let ui : K45ˣ :=
      Units.mk0 ((5 : K45) * (((![-2, -1, 0, 1] : Fin 4 → ℚ) i : K45) - theta45)) hne
    have hxi_eq : (((![-2, -1, 0, 1] : Fin 4 → ℚ) i : K45) - theta45) =
        ((π i.castSucc : NumberField.RingOfIntegers K45) : K45) := by
      rw [hπ_coe i.castSucc]
      fin_cases i <;> simp
    have hui_eq : (ui : K45) =
        (((5 : NumberField.RingOfIntegers K45) * π i.castSucc :
          NumberField.RingOfIntegers K45) : K45) := by
      change (5 : K45) * (((![-2, -1, 0, 1] : Fin 4 → ℚ) i : K45) - theta45) = _
      rw [hxi_eq]
      symm
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat,
        ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    have hval_ui : ((v5 j).valuationOfNeZero ui : WithZero (Multiplicative ℤ)) =
        WithZero.exp (-1) * (if j = i.castSucc then WithZero.exp (-1) else 1) := by
      rw [(v5 j).valuationOfNeZero_eq ui, hui_eq,
        NumberField.RingOfIntegers.coe_eq_algebraMap, (v5 j).valuation_of_algebraMap,
        map_mul, hv5_five j, hv5_val_π j i.castSucc]
    have hrfl : Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (QuotientGroup.mk ui)) =
        ((Multiplicative.toAdd ((v5 j).valuationOfNeZero ui) : ℤ) : ZMod 2) := rfl
    by_cases hji : j = i.castSucc
    · rw [if_pos hji]
      rw [if_pos hji, ← WithZero.exp_add] at hval_ui
      have hv' : (v5 j).valuationOfNeZero ui = Multiplicative.ofAdd (-1 + -1) :=
        WithZero.coe_inj.mp hval_ui
      rw [hrfl, hv', toAdd_ofAdd]
      decide
    · rw [if_neg hji]
      rw [if_neg hji, mul_one] at hval_ui
      have hv' : (v5 j).valuationOfNeZero ui = Multiplicative.ofAdd (-1) :=
        WithZero.coe_inj.mp hval_ui
      rw [hrfl, hv', toAdd_ofAdd]
      decide
  have hpid_int_fac : ∀ z : NumberField.RingOfIntegers K45, z ≠ 0 →
      (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        IsSquare (v.intValuation z)) →
      ∃ (w : (NumberField.RingOfIntegers K45)ˣ) (c : NumberField.RingOfIntegers K45),
        z = (w : NumberField.RingOfIntegers K45) * c ^ 2 := by
    intro z hz hsq
    suffices h : ∀ (N : ℕ) (z : NumberField.RingOfIntegers K45),
        Ideal.absNorm (Ideal.span {z}) = N → z ≠ 0 →
        (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
          IsSquare (v.intValuation z)) →
        ∃ (w : (NumberField.RingOfIntegers K45)ˣ) (c : NumberField.RingOfIntegers K45),
          z = (w : NumberField.RingOfIntegers K45) * c ^ 2 from h _ z rfl hz hsq
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro z hN hz hsq
      by_cases hzu : IsUnit z
      · exact ⟨hzu.unit, 1, by simp [IsUnit.unit_spec]⟩
      · have hne_top : Ideal.span {z} ≠ ⊤ := Ideal.span_singleton_eq_top.not.mpr hzu
        rcases Ideal.exists_le_maximal (Ideal.span {z}) hne_top with ⟨M, hM_max, hle⟩
        have hzM : z ∈ M := hle (Ideal.subset_span (Set.mem_singleton z))
        have hM_ne_bot : M ≠ ⊥ := by
          intro hbot
          rw [hbot, Ideal.mem_bot] at hzM
          exact hz hzM
        let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45) :=
          ⟨M, hM_max.isPrime, hM_ne_bot⟩
        have hv_lt : v.intValuation z < 1 := (v.intValuation_lt_one_iff_mem z).mpr hzM
        have hv_ne : v.intValuation z ≠ 0 := by
          rw [v.intValuation_if_neg hz]
          exact WithZero.exp_ne_zero
        have hv_le2 : v.intValuation z ≤ WithZero.exp (-(2 : ℕ) : ℤ) := by
          simpa using hsq_lt_one _ hv_ne (hsq v) hv_lt
        have hz_mem_sq : z ∈ v.asIdeal ^ 2 := (v.intValuation_le_pow_iff_mem z 2).mp hv_le2
        have : v.asIdeal.IsPrincipal := h_pid.principal v.asIdeal
        let p : NumberField.RingOfIntegers K45 := Submodule.IsPrincipal.generator v.asIdeal
        have hp_span : Ideal.span {p} = v.asIdeal :=
          Submodule.IsPrincipal.span_singleton_generator v.asIdeal
        have hp_ne : p ≠ 0 := by
          intro h0
          apply hM_ne_bot
          change v.asIdeal = ⊥
          rw [← hp_span, h0, Ideal.span_singleton_eq_bot]
        have hz_dvd : p ^ 2 ∣ z := by
          rw [← hp_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz_mem_sq
          exact hz_mem_sq
        rcases hz_dvd with ⟨z', rfl⟩
        have hz'_ne : z' ≠ 0 := right_ne_zero_of_mul hz
        have hnorm_eq : Ideal.absNorm (Ideal.span {p ^ 2 * z'}) =
            Ideal.absNorm v.asIdeal ^ 2 * Ideal.absNorm (Ideal.span {z'}) := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
            hp_span, map_mul, map_pow]
        have hv_norm_ne0 : Ideal.absNorm v.asIdeal ≠ 0 :=
          Ideal.absNorm_eq_zero_iff.not.mpr hM_ne_bot
        have hv_norm_ne1 : Ideal.absNorm v.asIdeal ≠ 1 :=
          Ideal.absNorm_eq_one_iff.not.mpr hM_max.ne_top
        have hv_norm_ge2 : 2 ≤ Ideal.absNorm v.asIdeal := by omega
        have hz'_norm_ge1 : 1 ≤ Ideal.absNorm (Ideal.span {z'}) :=
          Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr
            hz'_ne))
        have hsq4 : 4 ≤ Ideal.absNorm v.asIdeal ^ 2 := by nlinarith
        have hmul4 : 4 * Ideal.absNorm (Ideal.span {z'}) ≤
            Ideal.absNorm v.asIdeal ^ 2 * Ideal.absNorm (Ideal.span {z'}) :=
          Nat.mul_le_mul_right _ hsq4
        have hlt : Ideal.absNorm (Ideal.span {z'}) < N := by omega
        have hsq' : ∀ v' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
            IsSquare (v'.intValuation z') := by
          intro v'
          have h1 := hsq v'
          rw [map_mul, map_pow] at h1
          have hpv_ne : v'.intValuation p ≠ 0 := by
            rw [v'.intValuation_if_neg hp_ne]
            exact WithZero.exp_ne_zero
          have hz'v_ne : v'.intValuation z' ≠ 0 := by
            rw [v'.intValuation_if_neg hz'_ne]
            exact WithZero.exp_ne_zero
          exact hsq_cancel _ _ hpv_ne hz'v_ne h1
        rcases ih (Ideal.absNorm (Ideal.span {z'})) hlt z' rfl hz'_ne hsq' with ⟨w, c', hc'⟩
        exact ⟨w, p * c', by rw [hc']; ring⟩
  have hfinrank : Module.finrank ℚ K45 = 5 := by
    have hdegQ : (polyF45 ℚ).natDegree = 5 := by
      have heq : polyF45 ℚ = Polynomial.X ^ 5 +
          (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by compute_degree!),
        Polynomial.natDegree_X_pow]
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hFQ_monic.ne_zero),
      AdjoinRoot.powerBasis_dim hFQ_monic.ne_zero, hdegQ]
  have hnorm_neg1 : Algebra.norm ℚ (-1 : K45) = -1 := by
    have hcast : (-1 : K45) = algebraMap ℚ K45 (-1) := by simp
    rw [hcast, Algebra.norm_algebraMap, hfinrank]
    norm_num
  have hC5 : ∀ u : K45ˣ, (∃ r : ℚ, r ≠ 0 ∧ Algebra.norm ℚ (u : K45) = r ^ 2) →
      (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        IsSquare (v.valuation K45 (u : K45))) →
      ∃ η ∈ ({(1 : K45), -eps1_45, eps2_45, -eps1_45 * eps2_45} : Finset K45),
        ∃ γ : K45, (u : K45) = η * γ ^ 2 := by
    rintro u ⟨r, hr_ne, hnorm_u⟩ hall_sq
    rcases hclear_den u with ⟨z, b, hz_ne, hb_ne, hzK_eq⟩
    have hbK_ne : (b : K45) ≠ 0 := fun h0 => hb_ne (Subtype.ext h0)
    have hz_sq : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        IsSquare (v.intValuation z) := by
      intro v
      rw [← v.valuation_of_algebraMap (K := K45) z]
      change IsSquare (v.valuation K45 (z : K45))
      rw [hzK_eq, map_mul, map_pow]
      exact (hall_sq v).mul (IsSquare.sq _)
    rcases hpid_int_fac z hz_ne hz_sq with ⟨w, c, hzwc⟩
    let γ₀ : K45 := (c : K45) / (b : K45)
    have hu_w : (u : K45) = ((w : NumberField.RingOfIntegers K45) : K45) * γ₀ ^ 2 := by
      have hzK_wc : (z : K45) = ((w : NumberField.RingOfIntegers K45) : K45) * (c : K45) ^ 2 := by
        simpa using congrArg (fun t : NumberField.RingOfIntegers K45 => (t : K45)) hzwc
      have h1 : (u : K45) * (b : K45) ^ 2 =
          ((w : NumberField.RingOfIntegers K45) : K45) * (c : K45) ^ 2 :=
        hzK_eq.symm.trans hzK_wc
      simp only [γ₀, div_pow, ← mul_div_assoc]
      exact (eq_div_iff (pow_ne_zero 2 hbK_ne)).mpr h1
    rcases h_units with ⟨u₁, u₂, hu₁_val, hu₂_val, hu₁_norm, hu₂_norm, hclosure⟩
    let bpow : (NumberField.RingOfIntegers K45)ˣ → Bool → (NumberField.RingOfIntegers K45)ˣ :=
      fun g d => if d then g else 1
    have hbpow_mul : ∀ (g : (NumberField.RingOfIntegers K45)ˣ) (d₁ d₂ : Bool),
        bpow g d₁ * bpow g d₂ = bpow g (xor d₁ d₂) * (bpow g (d₁ && d₂)) ^ 2 := by
      intro g d₁ d₂
      cases d₁ <;> cases d₂ <;> simp [bpow, sq]
    have hw_mem : w ∈ Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂}) := by
      rw [hclosure]
      trivial
    have hcoset : ∃ (a b c : Bool) (s : (NumberField.RingOfIntegers K45)ˣ),
        w = bpow (-1) a * bpow u₁ b * bpow u₂ c * s ^ 2 := by
      refine Subgroup.closure_induction
        (p := fun x _ => ∃ (a b c : Bool) (s : (NumberField.RingOfIntegers K45)ˣ),
          x = bpow (-1) a * bpow u₁ b * bpow u₂ c * s ^ 2)
        ?_ ?_ ?_ ?_ hw_mem
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨true, false, false, 1, by simp [bpow]⟩
        · exact ⟨false, true, false, 1, by simp [bpow]⟩
        · exact ⟨false, false, true, 1, by simp [bpow]⟩
      · exact ⟨false, false, false, 1, by simp [bpow]⟩
      · rintro x y _ _ ⟨a₁, b₁, c₁, s₁, rfl⟩ ⟨a₂, b₂, c₂, s₂, rfl⟩
        refine ⟨xor a₁ a₂, xor b₁ b₂, xor c₁ c₂,
          bpow (-1) (a₁ && a₂) * bpow u₁ (b₁ && b₂) * bpow u₂ (c₁ && c₂) * s₁ * s₂, ?_⟩
        calc
          bpow (-1) a₁ * bpow u₁ b₁ * bpow u₂ c₁ * s₁ ^ 2 *
              (bpow (-1) a₂ * bpow u₁ b₂ * bpow u₂ c₂ * s₂ ^ 2)
              = (bpow (-1) a₁ * bpow (-1) a₂) * (bpow u₁ b₁ * bpow u₁ b₂) *
                (bpow u₂ c₁ * bpow u₂ c₂) * (s₁ ^ 2 * s₂ ^ 2) := by ac_rfl
          _ = (bpow (-1) (xor a₁ a₂) * (bpow (-1) (a₁ && a₂)) ^ 2) *
              (bpow u₁ (xor b₁ b₂) * (bpow u₁ (b₁ && b₂)) ^ 2) *
              (bpow u₂ (xor c₁ c₂) * (bpow u₂ (c₁ && c₂)) ^ 2) *
              (s₁ ^ 2 * s₂ ^ 2) := by
                rw [hbpow_mul (-1) a₁ a₂, hbpow_mul u₁ b₁ b₂, hbpow_mul u₂ c₁ c₂]
          _ = bpow (-1) (xor a₁ a₂) * bpow u₁ (xor b₁ b₂) * bpow u₂ (xor c₁ c₂) *
              (bpow (-1) (a₁ && a₂) * bpow u₁ (b₁ && b₂) * bpow u₂ (c₁ && c₂) * s₁ * s₂) ^ 2 := by
                simp only [mul_pow]
                ac_rfl
      · rintro x _ ⟨a₁, b₁, c₁, s₁, rfl⟩
        let η₀ := bpow (-1) a₁ * bpow u₁ b₁ * bpow u₂ c₁
        refine ⟨a₁, b₁, c₁, η₀⁻¹ * s₁⁻¹, ?_⟩
        change (η₀ * s₁ ^ 2)⁻¹ = η₀ * (η₀⁻¹ * s₁⁻¹) ^ 2
        rw [mul_inv, mul_pow, sq η₀⁻¹, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, inv_pow]
    rcases hcoset with ⟨ba, bb, bc, s, hw_eq⟩
    let η₀ : (NumberField.RingOfIntegers K45)ˣ := bpow (-1) ba * bpow u₁ bb * bpow u₂ bc
    let γ : K45 := ((s : NumberField.RingOfIntegers K45) : K45) * γ₀
    have hu_η : (u : K45) = ((η₀ : NumberField.RingOfIntegers K45) : K45) * γ ^ 2 := by
      have hwK : ((w : NumberField.RingOfIntegers K45) : K45) =
          ((η₀ : NumberField.RingOfIntegers K45) : K45) *
            ((s : NumberField.RingOfIntegers K45) : K45) ^ 2 := by
        simpa [η₀] using congrArg (fun t : (NumberField.RingOfIntegers K45)ˣ => ((t :
            NumberField.RingOfIntegers K45) : K45)) hw_eq
      rw [hu_w, hwK]
      simp only [γ]
      ring
    have hnorm_eq : r ^ 2 = Algebra.norm ℚ ((η₀ : NumberField.RingOfIntegers K45) : K45) *
        (Algebra.norm ℚ γ) ^ 2 := by
      rw [← hnorm_u, hu_η, map_mul, map_pow]
    have hr_sq_pos : (0 : ℚ) < r ^ 2 := sq_pos_of_ne_zero hr_ne
    have hγ_sq_nn : (0 : ℚ) ≤ (Algebra.norm ℚ γ) ^ 2 := sq_nonneg _
    have hcoe_mul : ∀ x y : (NumberField.RingOfIntegers K45)ˣ,
        (((x * y : (NumberField.RingOfIntegers K45)ˣ) : NumberField.RingOfIntegers K45) : K45) =
          ((x : NumberField.RingOfIntegers K45) : K45) *
            ((y : NumberField.RingOfIntegers K45) : K45) := fun x y => by
      simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, Units.val_mul, map_mul]
    have hcoe_neg1 :
        (((-1 : (NumberField.RingOfIntegers K45)ˣ) : NumberField.RingOfIntegers K45) : K45) = -1 :=
          by
      simp only [Units.val_neg, Units.val_one, map_neg, map_one]
    have hcoe_one :
        (((1 : (NumberField.RingOfIntegers K45)ˣ) : NumberField.RingOfIntegers K45) : K45) = 1 := by
      simp only [Units.val_one, map_one]
    cases ba <;> cases bb <;> cases bc
    · have hηK : ((η₀ : NumberField.RingOfIntegers K45) : K45) = 1 := by
        simp only [η₀, bpow, Bool.false_eq_true, ↓reduceIte, hcoe_one, mul_one]
      exact ⟨1, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or], γ,
          by rwa [hηK] at hu_η⟩
    · have hηK : ((η₀ : NumberField.RingOfIntegers K45) : K45) = eps2_45 := by
        simp only [η₀, bpow, Bool.false_eq_true, ↓reduceIte, hu₂_val, one_mul]
      exact ⟨eps2_45, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true], γ,
          by rwa [hηK] at hu_η⟩
    · have hηK : ((η₀ : NumberField.RingOfIntegers K45) : K45) = eps1_45 := by
        simp only [η₀, bpow, Bool.false_eq_true, ↓reduceIte, hu₁_val, one_mul, mul_one]
      rw [hηK, hu₁_norm] at hnorm_eq
      linarith
    · have hηK : ((η₀ : NumberField.RingOfIntegers K45) : K45) = eps1_45 * eps2_45 := by
        simp only [η₀, bpow, Bool.false_eq_true, ↓reduceIte, hcoe_mul, hu₁_val, hu₂_val, one_mul]
      rw [hηK, map_mul, hu₁_norm, hu₂_norm] at hnorm_eq
      linarith
    · have hηK : ((η₀ : NumberField.RingOfIntegers K45) : K45) = -1 := by
        simp only [η₀, bpow, Bool.false_eq_true, ↓reduceIte, hcoe_mul, hcoe_neg1, hcoe_one]
        ring
      rw [hηK, hnorm_neg1] at hnorm_eq
      linarith
    · have hηK : ((η₀ : NumberField.RingOfIntegers K45) : K45) = (-1 : K45) * eps2_45 := by
        simp only [η₀, bpow, Bool.false_eq_true, ↓reduceIte, hcoe_mul, hcoe_neg1, hcoe_one, hu₂_val]
        ring
      rw [hηK, map_mul, hnorm_neg1, hu₂_norm] at hnorm_eq
      linarith
    · have hηK : ((η₀ : NumberField.RingOfIntegers K45) : K45) = -eps1_45 := by
        simp only [η₀, bpow, Bool.false_eq_true, ↓reduceIte, hcoe_mul, hcoe_neg1, hcoe_one, hu₁_val]
        ring
      exact ⟨-eps1_45, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true], γ,
          by rwa [hηK] at hu_η⟩
    · have hηK : ((η₀ : NumberField.RingOfIntegers K45) : K45) = -eps1_45 * eps2_45 := by
        simp only [η₀, bpow, ↓reduceIte, hcoe_mul, hcoe_neg1, hu₁_val, hu₂_val]
        ring
      exact ⟨-eps1_45 * eps2_45, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
          γ, by rwa [hηK] at hu_η⟩
  exact ⟨v5, hC1, hC2, hC3, hC4, hC5⟩

end SingmastersConjecture
