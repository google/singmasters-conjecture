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
public import SingmastersConjecture.FourFive.Jacobian.LocDefs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem j45_mod5_nontrivial_unit_impossible [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (a b : Polynomial ℚ) (hred : IsReducedMumford45 a b)
    (η : K45) (hη : η ∈ ({-eps1_45, eps2_45, -eps1_45 * eps2_45} : Finset K45))
    (γ : K45) :
    (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a ≠ η * γ ^ 2 :=
by
  let lift5 : ZMod 5 → ℤ := fun r =>
    if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 2 else if r = 3 then -2 else -1
  have hlift5_0 : lift5 0 = 0 := by dsimp only [lift5]; decide
  have hlift5_1 : lift5 1 = 1 := by dsimp only [lift5]; decide
  have hlift5_2 : lift5 2 = 2 := by dsimp only [lift5]; decide
  have hlift5_3 : lift5 3 = -2 := by dsimp only [lift5]; decide
  have hlift5_4 : lift5 4 = -1 := by dsimp only [lift5]; decide
  have hlift5_mod : ∀ r : ZMod 5, (lift5 r : ZMod 5) = r := by decide
  have huniv5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  have hω_mod : ∀ r : ZMod 5, (∏ s ∈ Finset.univ.erase r, (s - r)) ≠ 0 := by decide
  have hf_mod5 : ∀ r : ZMod 5, r ^ 5 - 5 * r ^ 3 + 4 * r + 5 = 0 := by decide
  have h_eps1_sq :
      (Finset.univ.filter (fun r : ZMod 5 =>
        IsSquare (-(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3)))).card ∈ ({1, 3} : Finset ℕ) ∧
      ∀ r : ZMod 5, -(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3) ≠ 0 := by decide
  have h_eps2_sq :
      (Finset.univ.filter (fun r : ZMod 5 =>
        IsSquare (r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3))).card ∈ ({1, 3} : Finset ℕ) ∧
      ∀ r : ZMod 5, r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3 ≠ 0 := by decide
  have h_eps12_sq :
      (Finset.univ.filter (fun r : ZMod 5 =>
        IsSquare (-(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3) *
          (r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3)))).card ∈ ({1, 3} : Finset ℕ) ∧
      ∀ r : ZMod 5, -(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3) *
        (r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3) ≠ 0 := by decide
  have h2ci_decide : ∀ u v : ZMod 5, (∀ r : ZMod 5, r ^ 2 - u * r + v ≠ 0) →
      (Finset.univ.filter (fun r : ZMod 5 => IsSquare (r ^ 2 - u * r + v))).card ∉
        ({1, 3} : Finset ℕ) := by decide
  have h2ciii_decide : ∀ x₁ x₂ : ZMod 5, x₁ ≠ x₂ →
      -(x₁ ^ 3 + (x₁ + x₂) * x₁ ^ 2 + ((x₁ + x₂) ^ 2 - x₁ * x₂) * x₁ +
        ((x₁ + x₂) ^ 3 - 2 * (x₁ + x₂) * (x₁ * x₂))) ≠ 0 := by decide
  have hzmod5_sq_cancel : ∀ a b c d : ZMod 5, b ≠ 0 → d ≠ 0 →
      a * b ^ 2 = c * d ^ 2 → (IsSquare a ↔ IsSquare c) := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    intro a b c d hb hd heq
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x * b * d⁻¹, mul_right_cancel₀ (pow_ne_zero 2 hd) ?_⟩
      calc c * d ^ 2 = x * x * b ^ 2 := heq.symm
        _ = (x * b * d⁻¹) * (x * b * d⁻¹) * d ^ 2 := by
          calc x * x * b ^ 2 = (x * b) * (x * b) * 1 := by ring
            _ = (x * b) * (x * b) * (d⁻¹ * d) ^ 2 := by rw [inv_mul_cancel₀ hd, one_pow]
            _ = (x * b * d⁻¹) * (x * b * d⁻¹) * d ^ 2 := by ring
    · rintro ⟨x, rfl⟩
      refine ⟨x * d * b⁻¹, mul_right_cancel₀ (pow_ne_zero 2 hb) ?_⟩
      calc a * b ^ 2 = x * x * d ^ 2 := heq
        _ = (x * d * b⁻¹) * (x * d * b⁻¹) * b ^ 2 := by
          calc x * x * d ^ 2 = (x * d) * (x * d) * 1 := by ring
            _ = (x * d) * (x * d) * (b⁻¹ * b) ^ 2 := by rw [inv_mul_cancel₀ hb, one_pow]
            _ = (x * d * b⁻¹) * (x * d * b⁻¹) * b ^ 2 := by ring
  have hzmod5_sq_mul : ∀ a d : ZMod 5, d ≠ 0 →
      (IsSquare (a * d ^ 2) ↔ IsSquare a) := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    intro a d hd
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x * d⁻¹, ?_⟩
      calc a = a * d ^ 2 * (d⁻¹) ^ 2 := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hd, one_pow, mul_one]
        _ = (x * x) * (d⁻¹) ^ 2 := by rw [hx]
        _ = (x * d⁻¹) * (x * d⁻¹) := by ring
    · rintro ⟨x, rfl⟩
      exact ⟨x * d, by ring⟩
  have hz5_inv : ∀ x : ZMod 5, x ≠ 0 → x * x ^ 3 = 1 := by decide
  have h5_not_13 : (5 : ℕ) ∉ ({1, 3} : Finset ℕ) := by decide
  have h0_not_13 : (0 : ℕ) ∉ ({1, 3} : Finset ℕ) := by decide
  have h_unif :
      ∃ (θ₀ : NumberField.RingOfIntegers K45)
        (φ : ZMod 5 → NumberField.RingOfIntegers K45 →+* ZMod 5),
        (θ₀ : K45) = theta45 ∧
        (∀ r : ZMod 5, φ r θ₀ = r) ∧
        (∀ (n : ℤ), ∀ r : ZMod 5, φ r (n : NumberField.RingOfIntegers K45) = (n : ZMod 5)) ∧
        (∀ η' ∈ ({-eps1_45, eps2_45, -eps1_45 * eps2_45} : Finset K45),
          ∃ η₀ : NumberField.RingOfIntegers K45,
            (η₀ : K45) = η' ∧
            (Finset.univ.filter (fun r : ZMod 5 => IsSquare (φ r η₀))).card ∈ ({1, 3} : Finset ℕ) ∧
            (∀ (r : ZMod 5) (c d : NumberField.RingOfIntegers K45) (γ' : K45),
              φ r c ≠ 0 → φ r d ≠ 0 →
              (5 : K45) * ((c : K45) / (d : K45)) ≠ η' * γ' ^ 2) ∧
            (∀ (r : ZMod 5) (c d : NumberField.RingOfIntegers K45) (γ' : K45),
              φ r c ≠ 0 → φ r d ≠ 0 →
              (c : K45) / (d : K45) = η' * γ' ^ 2 →
              (IsSquare (φ r c * φ r d) ↔ IsSquare (φ r η₀)))) := by
    clear a b hred η hη γ h2ci_decide h2ciii_decide hzmod5_sq_mul hz5_inv h5_not_13 h0_not_13
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hθ_mem : theta45 ∈ integralClosure ℤ K45 := by
      rw [h_ok]
      exact Algebra.subset_adjoin (Set.mem_singleton theta45)
    let θ₀ : NumberField.RingOfIntegers K45 := ⟨theta45, hθ_mem⟩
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
    have hθ_rootQ : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
      rw [theta45, Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root (polyF45 ℚ)
    have hθ_eq : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
      simpa [polyF45, map_ofNat] using hθ_rootQ
    have hθ₀_eq : θ₀ ^ 5 - 5 * θ₀ ^ 3 + 4 * θ₀ + 5 = 0 := by
      apply Subtype.ext
      push_cast [θ₀]
      exact hθ_eq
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
    have he_symm_root : e.symm (AdjoinRoot.root (minpoly ℤ theta45)) = θ₀ := by
      apply Subtype.ext
      change ((minpoly.equivAdjoin h_int (AdjoinRoot.root (minpoly ℤ theta45)) : ZTheta45) : K45) =
          theta45
      rw [minpoly.coe_equivAdjoin]
      simp [AdjoinRoot.Minpoly.toAdjoin]
    have he_θ₀ : e θ₀ = AdjoinRoot.root (minpoly ℤ theta45) := by
      rw [← he_symm_root, AlgEquiv.apply_symm_apply]
    let π : ZMod 5 → NumberField.RingOfIntegers K45 :=
      fun r => (lift5 r : NumberField.RingOfIntegers K45) - θ₀
    let ω : ZMod 5 → NumberField.RingOfIntegers K45 :=
      fun r => ∏ s ∈ Finset.univ.erase r, π s
    have hprod : ∏ s : ZMod 5, π s = (5 : NumberField.RingOfIntegers K45) := by
      rw [huniv5, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp only [π, hlift5_0, hlift5_1, hlift5_2, hlift5_3, hlift5_4,
        Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg]
      linear_combination -hθ₀_eq
    have hπω : ∀ r : ZMod 5, π r * ω r = (5 : NumberField.RingOfIntegers K45) := by
      intro r
      rw [← hprod]
      exact Finset.mul_prod_erase Finset.univ π (Finset.mem_univ r)
    have hπ_ne : ∀ r : ZMod 5, π r ≠ 0 := by
      intro r h0
      have h5z : (5 : NumberField.RingOfIntegers K45) = 0 := by
        rw [← hπω r, h0, zero_mul]
      have h5K : (5 : K45) = 0 := by
        simpa using congrArg (fun z : NumberField.RingOfIntegers K45 => (z : K45)) h5z
      exact absurd h5K (by norm_num)
    have heval_zero : ∀ r : ZMod 5,
        Polynomial.eval₂ (Int.castRingHom (ZMod 5)) r (minpoly ℤ theta45) = 0 := by
      intro r
      rw [hminZ]
      simp only [polyF45, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
      exact hf_mod5 r
    let φ : ZMod 5 → NumberField.RingOfIntegers K45 →+* ZMod 5 := fun r =>
      (AdjoinRoot.lift (Int.castRingHom (ZMod 5)) r (heval_zero r)).comp e.toRingHom
    have hφ_apply : ∀ (r : ZMod 5) (z : NumberField.RingOfIntegers K45),
        φ r z = AdjoinRoot.lift (Int.castRingHom (ZMod 5)) r (heval_zero r) (e z) :=
      fun _ _ => rfl
    have hφ_θ₀ : ∀ r : ZMod 5, φ r θ₀ = r := by
      intro r
      rw [hφ_apply, he_θ₀, AdjoinRoot.lift_root]
    have hφ_int : ∀ (n : ℤ) (r : ZMod 5),
        φ r (n : NumberField.RingOfIntegers K45) = (n : ZMod 5) := by
      intro n r
      change φ r (algebraMap ℤ (NumberField.RingOfIntegers K45) n) = _
      rw [hφ_apply, AlgEquiv.commutes]
      change AdjoinRoot.lift (Int.castRingHom (ZMod 5)) r (heval_zero r)
        (AdjoinRoot.of (minpoly ℤ theta45) n) = _
      rw [AdjoinRoot.lift_of]
      rfl
    have hφ_π : ∀ r : ZMod 5, φ r (π r) = 0 := by
      intro r
      simp only [π, map_sub, hφ_int, hφ_θ₀, hlift5_mod, sub_self]
    have hφ_ω : ∀ r : ZMod 5, φ r (ω r) ≠ 0 := by
      intro r
      dsimp only [ω]
      rw [map_prod]
      have heq : (∏ s ∈ Finset.univ.erase r, φ r (π s)) =
          ∏ s ∈ Finset.univ.erase r, (s - r) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        simp only [π, map_sub, hφ_int, hφ_θ₀, hlift5_mod]
      rw [heq]
      exact hω_mod r
    have hφ_surj : ∀ r : ZMod 5, Function.Surjective (φ r) := by
      intro r y
      refine ⟨(y.val : NumberField.RingOfIntegers K45), ?_⟩
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hφ_ker : ∀ r : ZMod 5, RingHom.ker (φ r) = Ideal.span {π r} := by
      intro r
      apply le_antisymm
      · intro z hz
        rw [RingHom.mem_ker, hφ_apply] at hz
        rcases AdjoinRoot.mk_surjective (e z) with ⟨g, hg⟩
        have hgeval0 : ((g.eval (lift5 r) : ℤ) : ZMod 5) = 0 := by
          have h1 : Polynomial.eval₂ (Int.castRingHom (ZMod 5)) r g = 0 := by
            rw [← hg, AdjoinRoot.lift_mk] at hz
            exact hz
          have h2 := Polynomial.hom_eval₂ g (RingHom.id ℤ) (Int.castRingHom (ZMod 5)) (lift5 r)
          simp only [RingHom.comp_id, eq_intCast, hlift5_mod] at h2
          change (Int.castRingHom (ZMod 5)) (g.eval (lift5 r)) =
            Polynomial.eval₂ (Int.castRingHom (ZMod 5)) r g at h2
          simpa [h1] using h2
        have h5dvd : (5 : ℤ) ∣ g.eval (lift5 r) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (g.eval (lift5 r)) 5).mp hgeval0
        rcases h5dvd with ⟨c, hc⟩
        have hroot_sub : (g - Polynomial.C (g.eval (lift5 r))).IsRoot (lift5 r) := by
          simp [Polynomial.IsRoot.def]
        rcases Polynomial.dvd_iff_isRoot.mpr hroot_sub with ⟨q, hq⟩
        have hg_decomp : g = Polynomial.C c * Polynomial.C 5 +
            (-q) * (Polynomial.C (lift5 r) - Polynomial.X) := by
          have hq' : g = Polynomial.C (g.eval (lift5 r)) + (Polynomial.X -
              Polynomial.C (lift5 r)) * q :=
            eq_add_of_sub_eq' hq
          rw [hq', hc, map_mul, map_ofNat]
          ring
        have hz_eq : z = (c : NumberField.RingOfIntegers K45) *
            (5 : NumberField.RingOfIntegers K45) +
            e.symm (AdjoinRoot.mk (minpoly ℤ theta45) (-q)) * π r := by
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
          have hmkX : e.symm (AdjoinRoot.mk (minpoly ℤ theta45) Polynomial.X) = θ₀ := by
            change e.symm (AdjoinRoot.root (minpoly ℤ theta45)) = θ₀
            exact he_symm_root
          simp only [map_add, map_mul, map_sub, hmkC, hmkX, π, Int.cast_ofNat]
        rw [hz_eq, ← hπω r]
        have hfact : (c : NumberField.RingOfIntegers K45) * (π r * ω r) +
            e.symm (AdjoinRoot.mk (minpoly ℤ theta45) (-q)) * π r =
            ((c : NumberField.RingOfIntegers K45) * ω r +
              e.symm (AdjoinRoot.mk (minpoly ℤ theta45) (-q))) * π r := by ring
        rw [hfact]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton (π r)))
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        exact hφ_π r
    have hπ_norm : ∀ r : ZMod 5, Ideal.absNorm (Ideal.span {π r}) = 5 := by
      intro r
      rw [← hφ_ker r, Ideal.absNorm_apply, Submodule.cardQuot_apply,
        Nat.card_congr (RingHom.quotientKerEquivOfSurjective (hφ_surj r)).toEquiv, Nat.card_zmod]
    have hπ_factor : ∀ (r : ZMod 5) (x : NumberField.RingOfIntegers K45), x ≠ 0 →
        ∃ (n : ℕ) (c : NumberField.RingOfIntegers K45), φ r c ≠ 0 ∧ x = π r ^ n * c := by
      intro r x hx
      suffices h : ∀ (N : ℕ) (x : NumberField.RingOfIntegers K45),
          Ideal.absNorm (Ideal.span {x}) = N → x ≠ 0 →
          ∃ (n : ℕ) (c : NumberField.RingOfIntegers K45), φ r c ≠ 0 ∧ x = π r ^ n * c from
        h _ x rfl hx
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro x hN hx
        by_cases hφ0 : φ r x = 0
        · have hx_ker : x ∈ RingHom.ker (φ r) := hφ0
          rw [hφ_ker r, Ideal.mem_span_singleton] at hx_ker
          rcases hx_ker with ⟨x', rfl⟩
          have hx'_ne : x' ≠ 0 := right_ne_zero_of_mul hx
          have hnorm_eq : Ideal.absNorm (Ideal.span {π r * x'}) =
              5 * Ideal.absNorm (Ideal.span {x'}) := by
            rw [← Ideal.span_singleton_mul_span_singleton, map_mul, hπ_norm r]
          have hx'_pos : 0 < Ideal.absNorm (Ideal.span {x'}) :=
            Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
              (Ideal.span_singleton_eq_bot.not.mpr hx'_ne))
          have hlt : Ideal.absNorm (Ideal.span {x'}) < N := by omega
          rcases ih _ hlt x' rfl hx'_ne with ⟨n', c, hc_ne, hx'_eq⟩
          exact ⟨n' + 1, c, hc_ne, by rw [hx'_eq, pow_succ', mul_assoc]⟩
        · exact ⟨0, x, hφ0, by simp⟩
    have hπ_cancel : ∀ (r : ZMod 5) (A B : NumberField.RingOfIntegers K45) (k₁ k₂ : ℕ),
        φ r A ≠ 0 → φ r B ≠ 0 → π r ^ k₁ * A = π r ^ k₂ * B → k₁ = k₂ ∧ A = B := by
      intro r A B k₁ k₂ hA hB heq
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exfalso
        have hk : k₂ = k₁ + (k₂ - k₁) := by omega
        rw [hk, pow_add, mul_assoc] at heq
        have hA_eq : A = π r ^ (k₂ - k₁) * B :=
          mul_left_cancel₀ (pow_ne_zero k₁ (hπ_ne r)) heq
        have h0 := congrArg (φ r) hA_eq
        rw [map_mul, map_pow, hφ_π r, zero_pow (by omega : k₂ - k₁ ≠ 0), zero_mul] at h0
        exact hA h0
      · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero k₁ (hπ_ne r)) heq⟩
      · exfalso
        have hk : k₁ = k₂ + (k₁ - k₂) := by omega
        rw [hk, pow_add, mul_assoc] at heq
        have hB_eq : π r ^ (k₁ - k₂) * A = B :=
          mul_left_cancel₀ (pow_ne_zero k₂ (hπ_ne r)) heq
        have h0 := congrArg (φ r) hB_eq
        rw [map_mul, map_pow, hφ_π r, zero_pow (by omega : k₁ - k₂ ≠ 0), zero_mul] at h0
        exact hB h0.symm
    have h_master : ∀ (η₀ : NumberField.RingOfIntegers K45) (η' : K45),
        (η₀ : K45) = η' → (∀ r : ZMod 5, φ r η₀ ≠ 0) →
        (∀ (r : ZMod 5) (c d : NumberField.RingOfIntegers K45) (γ' : K45),
          φ r c ≠ 0 → φ r d ≠ 0 →
          (5 : K45) * ((c : K45) / (d : K45)) ≠ η' * γ' ^ 2) ∧
        (∀ (r : ZMod 5) (c d : NumberField.RingOfIntegers K45) (γ' : K45),
          φ r c ≠ 0 → φ r d ≠ 0 →
          (c : K45) / (d : K45) = η' * γ' ^ 2 →
          (IsSquare (φ r c * φ r d) ↔ IsSquare (φ r η₀))) := by
      intro η₀ η' hη₀_coe hη₀_nz
      have hη₀_ne : η₀ ≠ 0 := fun h0 => hη₀_nz 0 (by rw [h0, map_zero])
      have hη'_ne : η' ≠ 0 := by
        intro h0
        apply hη₀_ne
        apply Subtype.ext
        exact hη₀_coe.trans h0
      constructor
      · intro r c d γ' hc hd heq5
        have hc_ne : c ≠ 0 := fun h0 => hc (by rw [h0, map_zero])
        have hd_ne : d ≠ 0 := fun h0 => hd (by rw [h0, map_zero])
        have hcK_ne : (c : K45) ≠ 0 := fun h0 => hc_ne (Subtype.ext h0)
        have hdK_ne : (d : K45) ≠ 0 := fun h0 => hd_ne (Subtype.ext h0)
        have hγ'_ne : γ' ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num), mul_zero] at heq5
          exact mul_ne_zero (by norm_num) (div_ne_zero hcK_ne hdK_ne) heq5
        rcases IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K45) γ' with
          ⟨x, y, hy_mem, hxy⟩
        have hy_ne : y ≠ 0 := nonZeroDivisors.ne_zero hy_mem
        have hyK_ne : (y : K45) ≠ 0 := fun h0 => hy_ne (Subtype.ext h0)
        have hx_ne : x ≠ 0 := by
          intro h0
          apply hγ'_ne
          rw [← hxy, h0, map_zero, zero_div]
        have hγ_eq : γ' = (x : K45) / (y : K45) := by
          simpa only [NumberField.RingOfIntegers.coe_eq_algebraMap] using hxy.symm
        have hK_eq : ((5 * c * y ^ 2 : NumberField.RingOfIntegers K45) : K45) =
            ((d * η₀ * x ^ 2 : NumberField.RingOfIntegers K45) : K45) := by
          simp only [map_mul, map_pow, map_ofNat]
          rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
            ← NumberField.RingOfIntegers.coe_eq_algebraMap,
            ← NumberField.RingOfIntegers.coe_eq_algebraMap,
            ← NumberField.RingOfIntegers.coe_eq_algebraMap,
            ← NumberField.RingOfIntegers.coe_eq_algebraMap,
            hη₀_coe]
          rw [hγ_eq] at heq5
          field_simp [hdK_ne, hyK_ne] at heq5
          linear_combination heq5
        have hO_eq : 5 * c * y ^ 2 = d * η₀ * x ^ 2 :=
          IsFractionRing.injective (NumberField.RingOfIntegers K45) K45 hK_eq
        rcases hπ_factor r x hx_ne with ⟨n₁, p, hp, hx_fac⟩
        rcases hπ_factor r y hy_ne with ⟨n₂, q, hq, hy_fac⟩
        have hpow_eq : π r ^ (2 * n₂ + 1) * (ω r * c * q ^ 2) =
            π r ^ (2 * n₁) * (d * η₀ * p ^ 2) := by
          calc π r ^ (2 * n₂ + 1) * (ω r * c * q ^ 2)
              = (π r * ω r) * c * (π r ^ n₂ * q) ^ 2 := by
                rw [pow_succ', mul_pow, ← pow_mul]; ring
            _ = 5 * c * y ^ 2 := by rw [hπω r, ← hy_fac]
            _ = d * η₀ * x ^ 2 := hO_eq
            _ = d * η₀ * (π r ^ n₁ * p) ^ 2 := by rw [hx_fac]
            _ = π r ^ (2 * n₁) * (d * η₀ * p ^ 2) := by
                rw [mul_pow, ← pow_mul]; ring
        have hL_nz : φ r (ω r * c * q ^ 2) ≠ 0 := by
          rw [map_mul, map_mul, map_pow]
          exact mul_ne_zero (mul_ne_zero (hφ_ω r) hc) (pow_ne_zero 2 hq)
        have hR_nz : φ r (d * η₀ * p ^ 2) ≠ 0 := by
          rw [map_mul, map_mul, map_pow]
          exact mul_ne_zero (mul_ne_zero hd (hη₀_nz r)) (pow_ne_zero 2 hp)
        have hdeg := (hπ_cancel r _ _ _ _ hL_nz hR_nz hpow_eq).1
        omega
      · intro r c d γ' hc hd heq_cd
        have hc_ne : c ≠ 0 := fun h0 => hc (by rw [h0, map_zero])
        have hd_ne : d ≠ 0 := fun h0 => hd (by rw [h0, map_zero])
        have hcK_ne : (c : K45) ≠ 0 := fun h0 => hc_ne (Subtype.ext h0)
        have hdK_ne : (d : K45) ≠ 0 := fun h0 => hd_ne (Subtype.ext h0)
        have hγ'_ne : γ' ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num), mul_zero] at heq_cd
          exact div_ne_zero hcK_ne hdK_ne heq_cd
        rcases IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K45) γ' with
          ⟨x, y, hy_mem, hxy⟩
        have hy_ne : y ≠ 0 := nonZeroDivisors.ne_zero hy_mem
        have hyK_ne : (y : K45) ≠ 0 := fun h0 => hy_ne (Subtype.ext h0)
        have hx_ne : x ≠ 0 := by
          intro h0
          apply hγ'_ne
          rw [← hxy, h0, map_zero, zero_div]
        have hγ_eq : γ' = (x : K45) / (y : K45) := by
          simpa only [NumberField.RingOfIntegers.coe_eq_algebraMap] using hxy.symm
        have hK_eq : ((c * y ^ 2 : NumberField.RingOfIntegers K45) : K45) =
            ((d * η₀ * x ^ 2 : NumberField.RingOfIntegers K45) : K45) := by
          simp only [map_mul, map_pow]
          rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
            ← NumberField.RingOfIntegers.coe_eq_algebraMap,
            ← NumberField.RingOfIntegers.coe_eq_algebraMap,
            ← NumberField.RingOfIntegers.coe_eq_algebraMap,
            ← NumberField.RingOfIntegers.coe_eq_algebraMap,
            hη₀_coe]
          rw [hγ_eq] at heq_cd
          field_simp [hdK_ne, hyK_ne] at heq_cd
          linear_combination heq_cd
        have hO_eq : c * y ^ 2 = d * η₀ * x ^ 2 :=
          IsFractionRing.injective (NumberField.RingOfIntegers K45) K45 hK_eq
        rcases hπ_factor r x hx_ne with ⟨n₁, p, hp, hx_fac⟩
        rcases hπ_factor r y hy_ne with ⟨n₂, q, hq, hy_fac⟩
        have hpow_eq : π r ^ (2 * n₂) * (c * q ^ 2) = π r ^ (2 * n₁) * (d * η₀ * p ^ 2) := by
          calc π r ^ (2 * n₂) * (c * q ^ 2)
              = c * (π r ^ n₂ * q) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
            _ = c * y ^ 2 := by rw [← hy_fac]
            _ = d * η₀ * x ^ 2 := hO_eq
            _ = d * η₀ * (π r ^ n₁ * p) ^ 2 := by rw [hx_fac]
            _ = π r ^ (2 * n₁) * (d * η₀ * p ^ 2) := by rw [mul_pow, ← pow_mul]; ring
        have hL_nz : φ r (c * q ^ 2) ≠ 0 := by
          rw [map_mul, map_pow]
          exact mul_ne_zero hc (pow_ne_zero 2 hq)
        have hR_nz : φ r (d * η₀ * p ^ 2) ≠ 0 := by
          rw [map_mul, map_mul, map_pow]
          exact mul_ne_zero (mul_ne_zero hd (hη₀_nz r)) (pow_ne_zero 2 hp)
        have hcore := (hπ_cancel r _ _ _ _ hL_nz hR_nz hpow_eq).2
        have hmod := congrArg (φ r) hcore
        simp only [map_mul, map_pow] at hmod
        have hscaled : (φ r c * φ r d) * (φ r q) ^ 2 = φ r η₀ * (φ r d * φ r p) ^ 2 := by
          linear_combination φ r d * hmod
        exact hzmod5_sq_cancel _ _ _ _ hq (mul_ne_zero hd hp) hscaled
    let ε₁₀ : NumberField.RingOfIntegers K45 := θ₀ ^ 4 + 2 * θ₀ ^ 3 - 2 * θ₀ ^ 2 - 4 * θ₀ - 3
    let ε₂₀ : NumberField.RingOfIntegers K45 := θ₀ ^ 4 + 2 * θ₀ ^ 3 - 2 * θ₀ ^ 2 - 5 * θ₀ - 3
    have hε₁_coe : (ε₁₀ : K45) = eps1_45 := by
      simp only [ε₁₀, eps1_45]
      push_cast [θ₀]
      rfl
    have hε₂_coe : (ε₂₀ : K45) = eps2_45 := by
      simp only [ε₂₀, eps2_45]
      push_cast [θ₀]
      rfl
    refine ⟨θ₀, φ, rfl, hφ_θ₀, hφ_int, ?_⟩
    intro η' hη'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hη'
    rcases hη' with rfl | rfl | rfl
    · refine ⟨-ε₁₀, by push_cast [hε₁_coe]; rfl, ?_, ?_⟩
      · have hval : ∀ r : ZMod 5, φ r (-ε₁₀) = -(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3) := by
          intro r
          simp only [ε₁₀, map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_θ₀]
        simp only [hval]
        exact h_eps1_sq.1
      · refine h_master (-ε₁₀) (-eps1_45) (by push_cast [hε₁_coe]; rfl) ?_
        intro r
        have hval : φ r (-ε₁₀) = -(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3) := by
          simp only [ε₁₀, map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_θ₀]
        rw [hval]
        exact h_eps1_sq.2 r
    · refine ⟨ε₂₀, hε₂_coe, ?_, ?_⟩
      · have hval : ∀ r : ZMod 5, φ r ε₂₀ = r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3 := by
          intro r
          simp only [ε₂₀, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_θ₀]
        simp only [hval]
        exact h_eps2_sq.1
      · refine h_master ε₂₀ eps2_45 hε₂_coe ?_
        intro r
        have hval : φ r ε₂₀ = r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3 := by
          simp only [ε₂₀, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_θ₀]
        rw [hval]
        exact h_eps2_sq.2 r
    · refine ⟨-ε₁₀ * ε₂₀, by push_cast [hε₁_coe, hε₂_coe]; ring, ?_, ?_⟩
      · have hval : ∀ r : ZMod 5, φ r (-ε₁₀ * ε₂₀) =
            -(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3) *
              (r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3) := by
          intro r
          simp only [ε₁₀, ε₂₀, map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_θ₀]
        simp only [hval]
        exact h_eps12_sq.1
      · refine h_master (-ε₁₀ * ε₂₀) (-eps1_45 * eps2_45) (by push_cast [hε₁_coe, hε₂_coe]; ring) ?_
        intro r
        have hval : φ r (-ε₁₀ * ε₂₀) =
            -(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3) *
              (r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3) := by
          simp only [ε₁₀, ε₂₀, map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_θ₀]
        rw [hval]
        exact h_eps12_sq.2 r
  have h_class :
      (∃ (g h : Polynomial ℚ) (r₀ : ZMod 5),
        g.natDegree ≤ 3 ∧
        (∀ i : ℕ, ((g.coeff i).den : ZMod 5) ≠ 0) ∧
        (∑ i ∈ Finset.range 4,
          ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r₀ ^ i) ≠ 0 ∧
        polyF45 ℚ ∣ Polynomial.C ((-5 : ℚ) ^ a.natDegree) * a * (Polynomial.C (5 : ℚ) * g) -
          h ^ 2) ∨
      (∃ (c : ℚ) (g : Polynomial ℚ),
        c ≠ 0 ∧
        g.natDegree ≤ 2 ∧
        (∀ i : ℕ, ((g.coeff i).den : ZMod 5) ≠ 0) ∧
        Polynomial.C ((-5 : ℚ) ^ a.natDegree) * a = Polynomial.C (c ^ 2) * g ∧
        ∀ S : Finset (ZMod 5),
          (∀ r : ZMod 5,
            let v := ∑ i ∈ Finset.range 4,
              ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r ^ i
            v ≠ 0 → (r ∈ S ↔ IsSquare v)) →
          S.card ∉ ({1, 3} : Finset ℕ)) := by
    clear h_ok h_unif η hη γ hlift5_0 hlift5_1 hlift5_2 hlift5_3 hlift5_4 hlift5_mod
      hω_mod hf_mod5 h_eps1_sq h_eps2_sq h_eps12_sq hzmod5_sq_cancel hzmod5_sq_mul
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let vp5 : IsDedekindDomain.HeightOneSpectrum ℤ :=
      { asIdeal := Ideal.span {(5 : ℤ)}
        isPrime := (Ideal.span_singleton_prime (by norm_num)).mpr
          (Int.prime_iff_natAbs_prime.mpr Nat.prime_five)
        ne_bot := Ideal.span_singleton_eq_bot.not.mpr (by norm_num) }
    let v5 : Valuation ℚ (WithZero (Multiplicative ℤ)) := vp5.valuation ℚ
    have hv5_int : ∀ n : ℤ, v5 (n : ℚ) ≤ 1 := by
      intro n
      have h1 : (n : ℚ) = algebraMap ℤ ℚ n := by simp
      change vp5.valuation ℚ (n : ℚ) ≤ 1
      rw [h1, vp5.valuation_of_algebraMap]
      exact vp5.intValuation_le_one n
    have hv5_5 : v5 (5 : ℚ) = WithZero.exp (-1) := by
      have h1 : (5 : ℚ) = algebraMap ℤ ℚ (5 : ℤ) := by simp
      change vp5.valuation ℚ (5 : ℚ) = WithZero.exp (-1)
      rw [h1, vp5.valuation_of_algebraMap]
      exact vp5.intValuation_singleton (by norm_num) rfl
    have hv5_unit_nat : ∀ k : ℕ, ¬ 5 ∣ k → v5 (k : ℚ) = 1 := by
      intro k hk
      have h1 : (k : ℚ) = algebraMap ℤ ℚ (k : ℤ) := by simp
      change vp5.valuation ℚ (k : ℚ) = 1
      rw [h1, vp5.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff,
        Ideal.mem_span_singleton]
      intro hdvd
      exact hk (Int.natCast_dvd_natCast.mp hdvd)
    have hv5_2 : v5 (2 : ℚ) = 1 := hv5_unit_nat 2 (by norm_num)
    have hv5_20 : v5 (20 : ℚ) = WithZero.exp (-1) := by
      rw [show (20 : ℚ) = ((4 : ℕ) : ℚ) * 5 by norm_num, map_mul,
        hv5_unit_nat 4 (by norm_num), one_mul, hv5_5]
    have hv5_25 : v5 (25 : ℚ) = WithZero.exp (-2) := by
      rw [show (25 : ℚ) = (5 : ℚ) ^ 2 by norm_num, map_pow, hv5_5, ← WithZero.exp_nsmul]
      rfl
    have hv5_10 : v5 (10 : ℚ) = WithZero.exp (-1) := by
      rw [show (10 : ℚ) = 2 * 5 by norm_num, map_mul, hv5_2, one_mul, hv5_5]
    have hv5_pow5 : ∀ k : ℕ, v5 ((5 : ℚ) ^ k) = WithZero.exp (-(k : ℤ)) := by
      intro k
      rw [map_pow, hv5_5, ← WithZero.exp_nsmul]
      congr 1
      simp
    have hv5_int_lt_iff : ∀ n : ℤ, v5 (n : ℚ) < 1 ↔ (n : ZMod 5) = 0 := by
      intro n
      have h1 : (n : ℚ) = algebraMap ℤ ℚ n := by simp
      change vp5.valuation ℚ (n : ℚ) < 1 ↔ _
      rw [h1, vp5.valuation_of_algebraMap, vp5.intValuation_lt_one_iff_mem]
      change n ∈ Ideal.span {(5 : ℤ)} ↔ _
      rw [Ideal.mem_span_singleton, ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_cast
    have hv5_int_eq1_iff : ∀ n : ℤ, v5 (n : ℚ) = 1 ↔ (n : ZMod 5) ≠ 0 := by
      intro n
      constructor
      · intro h h0
        have hlt := (hv5_int_lt_iff n).mpr h0
        rw [h] at hlt
        exact lt_irrefl _ hlt
      · intro h
        exact lt_or_eq_of_le (hv5_int n) |>.resolve_left (fun hlt => h ((hv5_int_lt_iff n).mp hlt))
    have hv5_le1_iff : ∀ x : ℚ, v5 x ≤ 1 ↔ ((x.den : ZMod 5) ≠ 0) := by
      intro x
      have hx_div : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      have hv_div : v5 x = v5 (x.num : ℚ) / v5 ((x.den : ℤ) : ℚ) := by
        conv_lhs => rw [hx_div]
        rw [map_div₀]
        simp
      rw [hv_div]
      by_cases hden : (x.den : ZMod 5) = 0
      · have hd5 : 5 ∣ x.den := (ZMod.natCast_eq_zero_iff x.den 5).mp hden
        have hnum_nz : (x.num : ZMod 5) ≠ 0 := by
          intro h0
          have hn5 : (5 : ℤ) ∣ x.num := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num 5).mp h0
          have hn5' : 5 ∣ x.num.natAbs := Int.natCast_dvd.mp hn5
          have hgcd : 5 ∣ x.num.natAbs.gcd x.den := Nat.dvd_gcd hn5' hd5
          rw [x.reduced.gcd_eq_one] at hgcd
          omega
        have hv_num : v5 (x.num : ℚ) = 1 := (hv5_int_eq1_iff x.num).mpr hnum_nz
        have hv_den_lt : v5 ((x.den : ℤ) : ℚ) < 1 := by
          rw [hv5_int_lt_iff]
          simpa using hden
        have hv_den_pos : 0 < v5 ((x.den : ℤ) : ℚ) := by
          rw [zero_lt_iff]
          exact (Valuation.ne_zero_iff v5).mpr (by exact_mod_cast x.den_nz)
        have hgt1 : 1 < v5 (x.num : ℚ) / v5 ((x.den : ℤ) : ℚ) := by
          rw [hv_num, lt_div_iff₀ hv_den_pos, one_mul]
          exact hv_den_lt
        exact ⟨fun hle => absurd (lt_of_lt_of_le hgt1 hle) (lt_irrefl _),
            fun hne => absurd hden hne⟩
      · have hv_den : v5 ((x.den : ℤ) : ℚ) = 1 := by
          rw [hv5_int_eq1_iff]
          simpa using hden
        rw [hv_den, div_one]
        exact ⟨fun _ => hden, fun _ => hv5_int x.num⟩
    have hv5_gt1_iff : ∀ x : ℚ, 1 < v5 x ↔ ((x.den : ZMod 5) = 0) := by
      intro x
      rw [← not_le, hv5_le1_iff, not_not]
    have hzloc_iff : ∀ x : ℚ, x ∈ ZLoc45 5 ↔ ((x.den : ZMod 5) ≠ 0) := by
      intro x
      change ¬ 5 ∣ x.den ↔ (x.den : ZMod 5) ≠ 0
      rw [not_iff_not, ZMod.natCast_eq_zero_iff]
    have hred_eq : ∀ (x : ℚ) (hx : x ∈ ZLoc45 5),
        redZLoc45 5 ⟨x, hx⟩ = (x.num : ZMod 5) * (x.den : ZMod 5) ^ 3 := by
      intro x hx
      have hne : (x.den : ZMod 5) ≠ 0 := (hzloc_iff x).mp hx
      have hinv : (x.den : ZMod 5)⁻¹ = (x.den : ZMod 5) ^ 3 :=
        (eq_inv_of_mul_eq_one_right (hz5_inv (x.den : ZMod 5) hne)).symm
      change (x.num : ZMod 5) * (x.den : ZMod 5)⁻¹ = _
      rw [hinv]
    have hv5_lt1_red0 : ∀ x : ℚ, v5 x < 1 →
        ∃ hx : x ∈ ZLoc45 5, redZLoc45 5 ⟨x, hx⟩ = 0 := by
      intro x hx_lt
      have hden : (x.den : ZMod 5) ≠ 0 := (hv5_le1_iff x).mp (le_of_lt hx_lt)
      have hx_mem : x ∈ ZLoc45 5 := (hzloc_iff x).mpr hden
      have hv_num_lt : v5 (x.num : ℚ) < 1 := by
        have hx_div : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
        have hv_den : v5 ((x.den : ℤ) : ℚ) = 1 := by
          rw [hv5_int_eq1_iff]; simpa using hden
        rw [hx_div, map_div₀, show ((x.den : ℚ)) = ((x.den : ℤ) : ℚ) by simp, hv_den,
            div_one] at hx_lt
        exact hx_lt
      have hnum0 : (x.num : ZMod 5) = 0 := (hv5_int_lt_iff x.num).mp hv_num_lt
      refine ⟨hx_mem, ?_⟩
      change (x.num : ZMod 5) * (x.den : ZMod 5)⁻¹ = 0
      rw [hnum0, zero_mul]
    have hv5_eq1_red_ne : ∀ x : ℚ, v5 x = 1 →
        ∃ hx : x ∈ ZLoc45 5, redZLoc45 5 ⟨x, hx⟩ ≠ 0 := by
      intro x hx1
      have hden : (x.den : ZMod 5) ≠ 0 := (hv5_le1_iff x).mp (le_of_eq hx1)
      have hx_mem : x ∈ ZLoc45 5 := (hzloc_iff x).mpr hden
      have hv_num1 : v5 (x.num : ℚ) = 1 := by
        have hx_div : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
        have hv_den : v5 ((x.den : ℤ) : ℚ) = 1 := by
          rw [hv5_int_eq1_iff]; simpa using hden
        rw [hx_div, map_div₀, show ((x.den : ℚ)) = ((x.den : ℤ) : ℚ) by simp, hv_den,
            div_one] at hx1
        exact hx1
      have hnum_ne : (x.num : ZMod 5) ≠ 0 := (hv5_int_eq1_iff x.num).mp hv_num1
      refine ⟨hx_mem, ?_⟩
      change (x.num : ZMod 5) * (x.den : ZMod 5)⁻¹ ≠ 0
      exact mul_ne_zero hnum_ne (inv_ne_zero hden)
    have hred0_lt1 : ∀ (x : ℚ) (hx : x ∈ ZLoc45 5), redZLoc45 5 ⟨x, hx⟩ = 0 → v5 x < 1 := by
      intro x hx h0
      have hden : (x.den : ZMod 5) ≠ 0 := (hzloc_iff x).mp hx
      change (x.num : ZMod 5) * (x.den : ZMod 5)⁻¹ = 0 at h0
      have hnum0 : (x.num : ZMod 5) = 0 :=
        (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hden)
      have hv_num_lt : v5 (x.num : ℚ) < 1 := (hv5_int_lt_iff x.num).mpr hnum0
      have hv_den : v5 ((x.den : ℤ) : ℚ) = 1 := by
        rw [hv5_int_eq1_iff]; simpa using hden
      have hx_div : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      rw [hx_div, map_div₀, show ((x.den : ℚ)) = ((x.den : ℤ) : ℚ) by simp, hv_den, div_one]
      exact hv_num_lt
    have hv5_gt1_exp : ∀ x : WithZero (Multiplicative ℤ), 1 < x →
        ∃ n : ℕ, 1 ≤ n ∧ x = WithZero.exp (n : ℤ) := by
      intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
      set t : ℤ := x.log
      have hx_exp : x = WithZero.exp t := (WithZero.exp_log hx_ne).symm
      have hpos : 0 < t := by
        rw [hx_exp, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
        exact hx
      refine ⟨t.toNat, by omega, ?_⟩
      rw [hx_exp]
      congr 1
      omega
    have h_const_S : ∀ (v₀ : ZMod 5), v₀ ≠ 0 →
        ∀ S : Finset (ZMod 5), (∀ r : ZMod 5, r ∈ S ↔ IsSquare v₀) →
        S.card ∉ ({1, 3} : Finset ℕ) := by
      intro v₀ _ S hS
      by_cases hsq : IsSquare v₀
      · have hSuniv : S = Finset.univ := by ext r; simp [hS r, hsq]
        rw [hSuniv, huniv5]
        decide
      · have hSempty : S = ∅ := by ext r; simp [hS r, hsq]
        rw [hSempty, Finset.card_empty]
        decide
    have hsum4_eval : ∀ (g : Polynomial ℚ) (c0 c1 c2 c3 : ℚ)
        (hc0 : c0 ∈ ZLoc45 5) (hc1 : c1 ∈ ZLoc45 5) (hc2 : c2 ∈ ZLoc45 5) (hc3 : c3 ∈ ZLoc45 5),
        g.coeff 0 = c0 → g.coeff 1 = c1 → g.coeff 2 = c2 → g.coeff 3 = c3 →
        ∀ r : ZMod 5,
          (∑ i ∈ Finset.range 4,
            ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r ^ i) =
          redZLoc45 5 ⟨c0, hc0⟩ + redZLoc45 5 ⟨c1, hc1⟩ * r +
          redZLoc45 5 ⟨c2, hc2⟩ * r ^ 2 + redZLoc45 5 ⟨c3, hc3⟩ * r ^ 3 := by
      intro g c0 c1 c2 c3 hc0 hc1 hc2 hc3 h0 h1 h2 h3 r
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [h0, h1, h2, h3, ← hred_eq c0 hc0, ← hred_eq c1 hc1, ← hred_eq c2 hc2, ← hred_eq c3 hc3]
      simp only [pow_zero, pow_one, mul_one]
    rcases hred with ⟨ha_monic, ha_deg_le, hb_deg_lt, ha_dvd⟩
    by_cases hdeg0 : a.natDegree = 0
    · right
      have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero ha_monic hdeg0
      have h1_mem : (1 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).one_mem
      have h0_mem : (0 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).zero_mem
      refine ⟨1, 1, one_ne_zero, by compute_degree!, ?_, ?_, ?_⟩
      · intro i
        rw [Polynomial.coeff_one]
        split_ifs <;> simp
      · rw [hdeg0, ha1]
        simp
      · intro S hS
        have hS' : ∀ r : ZMod 5, r ∈ S ↔ IsSquare (1 : ZMod 5) := by
          intro r
          have hv := hS r
          have hev : (∑ i ∈ Finset.range 4,
              (((1 : Polynomial ℚ).coeff i).num : ZMod 5) *
                (((1 : Polynomial ℚ).coeff i).den : ZMod 5) ^ 3 * r ^ i) = (1 : ZMod 5) := by
            rw [hsum4_eval 1 1 0 0 0 h1_mem h0_mem h0_mem h0_mem
              (by simp [Polynomial.coeff_one]) (by simp [Polynomial.coeff_one])
              (by simp [Polynomial.coeff_one]) (by simp [Polynomial.coeff_one])]
            rw [show (⟨1, h1_mem⟩ : ZLoc45 5) = 1 from rfl,
              show (⟨0, h0_mem⟩ : ZLoc45 5) = 0 from rfl, map_one, map_zero]
            ring
          dsimp only at hv
          rw [hev] at hv
          exact hv one_ne_zero
        exact h_const_S 1 one_ne_zero S hS'
    by_cases hdeg1 : a.natDegree = 1
    · let u : ℚ := -a.coeff 0
      let y₀ : ℚ := b.coeff 0
      have ha_eq : a = Polynomial.X - Polynomial.C u := by
        ext k
        match k with
        | 0 => simp [u]
        | 1 =>
          have hlc : a.coeff 1 = 1 := by rw [← hdeg1]; exact ha_monic
          simp [hlc]
        | k + 2 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 2)]
          simp [Polynomial.coeff_X]
      have hb_eq : b = Polynomial.C y₀ := by
        have ha_deg : a.degree = 1 := by
          rw [Polynomial.degree_eq_natDegree ha_monic.ne_zero, hdeg1]; rfl
        rw [ha_deg] at hb_deg_lt
        ext k
        match k with
        | 0 => simp [y₀]
        | k + 1 =>
          have hk : b.degree < (k + 1 : ℕ) := lt_of_lt_of_le hb_deg_lt (by norm_cast; omega)
          simp [Polynomial.coeff_eq_zero_of_degree_lt hk]
      have hy₀_sq : y₀ ^ 2 = 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) := by
        rcases ha_dvd with ⟨Q, hQ⟩
        have hev := congrArg (Polynomial.eval u) hQ
        rw [ha_eq, hb_eq] at hev
        simp only [curvePoly45, polyF45, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
          sub_self, zero_mul] at hev
        linarith only [hev]
      by_cases hu_le : v5 u ≤ 1
      · left
        let g : Polynomial ℚ := Polynomial.C u - Polynomial.X
        let h : Polynomial ℚ := Polynomial.C 5 * g
        have hu_mem : u ∈ ZLoc45 5 := (hzloc_iff u).mpr ((hv5_le1_iff u).mp hu_le)
        have hm1_mem : (-1 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).neg_mem (ZLoc45 5).one_mem
        have h0_mem : (0 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).zero_mem
        have hg_deg : g.natDegree ≤ 3 := by dsimp only [g]; compute_degree!
        have hg_den : ∀ i : ℕ, ((g.coeff i).den : ZMod 5) ≠ 0 := by
          intro i
          match i with
          | 0 => simpa [g] using (hzloc_iff u).mp hu_mem
          | 1 => simp [g]
          | i + 2 =>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
              have : g.natDegree ≤ 1 := by dsimp only [g]; compute_degree!
              omega)]
            simp
        let ubar : ZMod 5 := redZLoc45 5 ⟨u, hu_mem⟩
        let r₀ : ZMod 5 := if ubar = 0 then 1 else 0
        have hr₀_ne : ubar - r₀ ≠ 0 := by
          dsimp only [r₀]
          split_ifs with h0
          · rw [h0, zero_sub]; exact neg_ne_zero.mpr one_ne_zero
          · rw [sub_zero]; exact h0
        have hg_eval : ∀ r : ZMod 5,
            (∑ i ∈ Finset.range 4,
              ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r ^ i) =
            ubar - r := by
          intro r
          rw [hsum4_eval g u (-1) 0 0 hu_mem hm1_mem h0_mem h0_mem
            (by simp [g]) (by simp [g])
            (by simp [g, Polynomial.coeff_X])
            (by simp [g, Polynomial.coeff_X])]
          rw [show (⟨-1, hm1_mem⟩ : ZLoc45 5) = -1 from rfl,
            show (⟨0, h0_mem⟩ : ZLoc45 5) = 0 from rfl, map_neg, map_one, map_zero]
          simp only [ubar]
          ring
        refine ⟨g, h, r₀, hg_deg, hg_den, by rw [hg_eval r₀]; exact hr₀_ne, ?_⟩
        refine ⟨0, ?_⟩
        rw [hdeg1, ha_eq]
        dsimp only [g, h]
        simp only [pow_one, mul_zero, map_neg, map_ofNat]
        ring
      · right
        have hu_gt1 : 1 < v5 u := lt_of_not_ge hu_le
        rcases hv5_gt1_exp (v5 u) hu_gt1 with ⟨n, hn1, hn_exp⟩
        have hV_gt1 : 1 < v5 u := hu_gt1
        have hy_val : v5 (y₀ ^ 2) = WithZero.exp (5 * (n : ℤ) - 1) := by
          have hv5_5u5 : v5 (5 * u ^ 5) = WithZero.exp (5 * (n : ℤ) - 1) := by
            rw [map_mul, hv5_5, map_pow, hn_exp, ← WithZero.exp_nsmul, ← WithZero.exp_add]
            exact congrArg WithZero.exp (by simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring)
          have hrew : 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) =
              5 * u ^ 5 + (-25 * u ^ 3 + 20 * u + 25) := by ring
          have hlt : v5 (-25 * u ^ 3 + 20 * u + 25) < v5 (5 * u ^ 5) := by
            rw [hv5_5u5]
            refine lt_of_le_of_lt (v5.map_add _ _) (max_lt (lt_of_le_of_lt (v5.map_add _ _) (max_lt
                ?_ ?_)) ?_)
            · rw [map_mul, Valuation.map_neg, hv5_25, map_pow, hn_exp, ← WithZero.exp_nsmul,
                ← WithZero.exp_add, WithZero.exp_lt_exp]
              simp only [nsmul_eq_mul, Nat.cast_ofNat]
              omega
            · rw [map_mul, hv5_20, hn_exp, ← WithZero.exp_add, WithZero.exp_lt_exp]
              omega
            · rw [hv5_25, WithZero.exp_lt_exp]
              omega
          rw [hy₀_sq, hrew, Valuation.map_add_eq_of_lt_left v5 hlt, hv5_5u5]
        have hy₀_ne : y₀ ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num), map_zero] at hy_val
          exact WithZero.exp_ne_zero hy_val.symm
        have hvy₀_ne : v5 y₀ ≠ 0 := (Valuation.ne_zero_iff v5).mpr hy₀_ne
        have hn_odd : 2 * ((v5 y₀).log) = 5 * (n : ℤ) - 1 := by
          have hy_exp : v5 y₀ = WithZero.exp (v5 y₀).log := (WithZero.exp_log hvy₀_ne).symm
          rw [map_pow, hy_exp, ← WithZero.exp_nsmul] at hy_val
          have := WithZero.exp_injective hy_val
          simpa [nsmul_eq_mul] using this
        have hn_eq_odd : ∃ k : ℕ, n = 2 * k + 1 := by
          refine ⟨(n - 1) / 2, by omega⟩
        rcases hn_eq_odd with ⟨k, hn_eq⟩
        let u₀ : ℚ := (5 : ℚ) ^ n * u
        let c : ℚ := ((5 : ℚ) ^ k)⁻¹
        let g : Polynomial ℚ := Polynomial.C u₀ - Polynomial.C ((5 : ℚ) ^ n) * Polynomial.X
        have hu₀_val : v5 u₀ = 1 := by
          dsimp only [u₀]
          rw [map_mul, hv5_pow5 n, hn_exp, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
        have hm5n_val : v5 (-(5 : ℚ) ^ n) < 1 := by
          rw [Valuation.map_neg, hv5_pow5 n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          omega
        rcases hv5_eq1_red_ne u₀ hu₀_val with ⟨hu₀_mem, hv₀_ne⟩
        rcases hv5_lt1_red0 (-(5 : ℚ) ^ n) hm5n_val with ⟨hm5n_mem, hm5n_red0⟩
        have h0_mem : (0 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).zero_mem
        have hg_deg : g.natDegree ≤ 2 := by dsimp only [g]; compute_degree!
        have hg_den : ∀ i : ℕ, ((g.coeff i).den : ZMod 5) ≠ 0 := by
          intro i
          match i with
          | 0 =>
            have h0 : g.coeff 0 = u₀ := by
              simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_zero, mul_zero, sub_zero]
            rw [h0]; exact (hzloc_iff u₀).mp hu₀_mem
          | 1 =>
            have h1 : g.coeff 1 = -(5 : ℚ) ^ n := by
              simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_one, mul_one]; norm_num
            rw [h1]; exact (hzloc_iff _).mp hm5n_mem
          | i + 2 =>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
              have : g.natDegree ≤ 1 := by dsimp only [g]; compute_degree!
              omega)]
            simp
        have hc_ne : c ≠ 0 := inv_ne_zero (pow_ne_zero k (by norm_num))
        have ha_g_eq : Polynomial.C ((-5 : ℚ) ^ a.natDegree) * a = Polynomial.C (c ^ 2) * g := by
          rw [hdeg1, ha_eq]
          dsimp only [g, u₀, c]
          have h5n : (5 : ℚ) ^ n = 5 * ((5 : ℚ) ^ k) ^ 2 := by
            rw [hn_eq, pow_add, pow_one, two_mul, pow_add]; ring
          have h5k_ne : (5 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          have hc1 : (((5 : ℚ) ^ k)⁻¹) ^ 2 * ((5 : ℚ) ^ n * u) = 5 * u := by
            rw [h5n]; field_simp [h5k_ne]
          have hc2 : (((5 : ℚ) ^ k)⁻¹) ^ 2 * (5 : ℚ) ^ n = 5 := by
            rw [h5n]; field_simp [h5k_ne]
          have hL1 : Polynomial.C (-5 : ℚ) * Polynomial.C u = -Polynomial.C (5 * u) := by
            rw [← Polynomial.C_mul, neg_mul, map_neg]
          have hL2 : Polynomial.C (-5 : ℚ) * Polynomial.X = -(Polynomial.C 5 * Polynomial.X) := by
            rw [map_neg, neg_mul]
          have hR1 : Polynomial.C (((5 : ℚ) ^ k)⁻¹ ^ 2) * Polynomial.C ((5 : ℚ) ^ n * u) =
              Polynomial.C (5 * u) := by
            rw [← Polynomial.C_mul, hc1]
          have hR2 : Polynomial.C (((5 : ℚ) ^ k)⁻¹ ^ 2) * (Polynomial.C ((5 : ℚ) ^ n) *
              Polynomial.X) =
              Polynomial.C 5 * Polynomial.X := by
            rw [← mul_assoc, ← Polynomial.C_mul, hc2]
          rw [pow_one, mul_sub, mul_sub, hL1, hL2, hR1, hR2]
          ring
        refine ⟨c, g, hc_ne, hg_deg, hg_den, ha_g_eq, ?_⟩
        intro S hS
        have hS' : ∀ r : ZMod 5, r ∈ S ↔ IsSquare (redZLoc45 5 ⟨u₀, hu₀_mem⟩) := by
          intro r
          have hv := hS r
          have hev : (∑ i ∈ Finset.range 4,
              ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r ^ i) =
              redZLoc45 5 ⟨u₀, hu₀_mem⟩ := by
            have h0 : g.coeff 0 = u₀ := by
              simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_zero, mul_zero, sub_zero]
            have h1 : g.coeff 1 = -(5 : ℚ) ^ n := by
              simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_one, mul_one]; norm_num
            have h2 : g.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
              have : g.natDegree ≤ 1 := by dsimp only [g]; compute_degree!
              omega)
            have h3 : g.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
              have : g.natDegree ≤ 1 := by dsimp only [g]; compute_degree!
              omega)
            rw [hsum4_eval g u₀ (-(5 : ℚ) ^ n) 0 0 hu₀_mem hm5n_mem h0_mem h0_mem h0 h1 h2 h3]
            rw [hm5n_red0, show (⟨0, h0_mem⟩ : ZLoc45 5) = 0 from rfl, map_zero]
            ring
          dsimp only at hv
          rw [hev] at hv
          exact hv hv₀_ne
        exact h_const_S _ hv₀_ne S hS'
    · have hdeg2 : a.natDegree = 2 := by omega
      let s₁ : ℚ := -a.coeff 1
      let s₂ : ℚ := a.coeff 0
      let b₁ : ℚ := b.coeff 1
      let b₀ : ℚ := b.coeff 0
      have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
        ext k
        match k with
        | 0 => simp [s₂]
        | 1 => simp [s₁]
        | 2 =>
          have hlc : a.coeff 2 = 1 := by rw [← hdeg2]; exact ha_monic
          simp [hlc]
        | k + 3 =>
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 3)]
      have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
        have ha_deg : a.degree = 2 := by
          rw [Polynomial.degree_eq_natDegree ha_monic.ne_zero, hdeg2]; rfl
        rw [ha_deg] at hb_deg_lt
        ext k
        match k with
        | 0 => simp [b₀]
        | 1 => simp [b₁]
        | k + 2 =>
          have hk : b.degree < (k + 2 : ℕ) := lt_of_lt_of_le hb_deg_lt (by norm_cast; omega)
          simp [Polynomial.coeff_eq_zero_of_degree_lt hk]
      let q₂ : ℚ := 5 * s₁
      let q₁ : ℚ := 5 * s₁ ^ 2 - 5 * s₂ - 25
      let q₀ : ℚ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁
      let q : Polynomial ℚ := 5 * Polynomial.X ^ 3 + Polynomial.C q₂ * Polynomial.X ^ 2 +
        Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
      let rem₁ : ℚ := 20 + s₁ * q₀ - s₂ * q₁ - 2 * b₁ * b₀
      let rem₀ : ℚ := 25 - s₂ * q₀ - b₀ ^ 2
      have hdiv_id : curvePoly45 ℚ - b ^ 2 =
          a * q + (Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀) := by
        rw [ha_eq, hb_eq]
        simp only [curvePoly45, polyF45, q, q₂, q₁, q₀, rem₁, rem₀, map_add, map_sub, map_mul,
          map_neg, map_pow, map_ofNat]
        ring
      have hrem_zero : Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀ = 0 := by
        have hdvd_rem : a ∣ Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀ := by
          have h1 : Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀ =
              (curvePoly45 ℚ - b ^ 2) - a * q := by rw [hdiv_id]; ring
          rw [h1]
          exact dvd_sub ha_dvd (dvd_mul_right a q)
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne
        have hrem_deg : (Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀).natDegree ≤ 1 := by
          compute_degree!
        omega
      have hrem1 : 2 * b₁ * b₀ = 20 + s₁ * q₀ - s₂ * q₁ := by
        have h1 : rem₁ = 0 := by have := congrArg (fun P => P.coeff 1) hrem_zero; simpa using this
        dsimp only [rem₁] at h1; linarith only [h1]
      have hrem0 : b₀ ^ 2 = 25 - s₂ * q₀ := by
        have h0 : rem₀ = 0 := by have := congrArg (fun P => P.coeff 0) hrem_zero; simpa using this
        dsimp only [rem₀] at h0; linarith only [h0]
      have hdiv_exact : curvePoly45 ℚ - b ^ 2 = a * q := by
        rw [hdiv_id, hrem_zero, add_zero]
      by_cases hnonint : 1 < v5 s₁ ∨ 1 < v5 s₂
      · by_cases hs2_dom : v5 s₁ < v5 s₂
        · have hs2_gt1 : 1 < v5 s₂ := by
            rcases hnonint with h | h
            · exact lt_trans h hs2_dom
            · exact h
          rcases hv5_gt1_exp (v5 s₂) hs2_gt1 with ⟨n, hn1, hn_exp⟩
          let g : Polynomial ℚ := Polynomial.C ((5 : ℚ) ^ n) * a
          have hv_c2 : v5 ((5 : ℚ) ^ n) < 1 := by
            rw [hv5_pow5 n, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
          have hv_c1 : v5 (-(5 : ℚ) ^ n * s₁) < 1 := by
            rw [neg_mul, Valuation.map_neg, map_mul, hv5_pow5 n]
            have hlt : WithZero.exp (-(n : ℤ)) * v5 s₁ < WithZero.exp (-(n : ℤ)) * v5 s₂ :=
              mul_lt_mul_of_pos_left hs2_dom (by rw [zero_lt_iff]; exact WithZero.exp_ne_zero)
            have heq1 : WithZero.exp (-(n : ℤ)) * v5 s₂ = 1 := by
              rw [hn_exp, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
            exact heq1 ▸ hlt
          have hv_c0 : v5 ((5 : ℚ) ^ n * s₂) = 1 := by
            rw [map_mul, hv5_pow5 n, hn_exp, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
          rcases hv5_lt1_red0 ((5 : ℚ) ^ n) hv_c2 with ⟨hc2_mem, hc2_red0⟩
          rcases hv5_lt1_red0 (-(5 : ℚ) ^ n * s₁) hv_c1 with ⟨hc1_mem, hc1_red0⟩
          rcases hv5_eq1_red_ne ((5 : ℚ) ^ n * s₂) hv_c0 with ⟨hc0_mem, hv₀_ne⟩
          have h0_mem : (0 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).zero_mem
          have hg_deg : g.natDegree ≤ 2 := by
            dsimp only [g]
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
          have hg0_c : g.coeff 0 = (5 : ℚ) ^ n * s₂ := by
            simp only [g, Polynomial.coeff_C_mul]; rfl
          have hg1_c : g.coeff 1 = -(5 : ℚ) ^ n * s₁ := by
            simp only [g, Polynomial.coeff_C_mul, s₁]; ring
          have hg2_c : g.coeff 2 = (5 : ℚ) ^ n := by
            simp only [g, Polynomial.coeff_C_mul]
            rw [← hdeg2]
            change (5 : ℚ) ^ n * a.leadingCoeff = (5 : ℚ) ^ n
            rw [ha_monic, mul_one]
          have hg3_c : g.coeff 3 = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 3)
          have hg_den : ∀ i : ℕ, ((g.coeff i).den : ZMod 5) ≠ 0 := by
            intro i
            match i with
            | 0 => rw [hg0_c]; exact (hzloc_iff _).mp hc0_mem
            | 1 => rw [hg1_c]; exact (hzloc_iff _).mp hc1_mem
            | 2 => rw [hg2_c]; exact (hzloc_iff _).mp hc2_mem
            | i + 3 =>
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i + 3)]
              simp
          have hg_eval : ∀ r : ZMod 5,
              (∑ i ∈ Finset.range 4,
                ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r ^ i) =
              redZLoc45 5 ⟨(5 : ℚ) ^ n * s₂, hc0_mem⟩ := by
            intro r
            rw [hsum4_eval g ((5 : ℚ) ^ n * s₂) (-(5 : ℚ) ^ n * s₁) ((5 : ℚ) ^ n) 0
              hc0_mem hc1_mem hc2_mem h0_mem hg0_c hg1_c hg2_c hg3_c]
            rw [hc1_red0, hc2_red0, show (⟨0, h0_mem⟩ : ZLoc45 5) = 0 from rfl, map_zero]
            ring
          rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨m, hm⟩
          · right
            let c : ℚ := 5 * ((5 : ℚ) ^ k)⁻¹
            have hc_ne : c ≠ 0 :=
                mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero k (by norm_num)))
            have h5n : (5 : ℚ) ^ n = ((5 : ℚ) ^ k) ^ 2 := by
              rw [hk, pow_add]; ring
            have h5k_ne : (5 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
            have ha_g_eq : Polynomial.C ((-5 : ℚ) ^ a.natDegree) * a = Polynomial.C (c ^ 2) * g :=
                by
              rw [hdeg2]
              dsimp only [g, c]
              rw [← mul_assoc, ← Polynomial.C_mul]
              congr 1
              congr 1
              rw [h5n]
              field_simp [h5k_ne]
            refine ⟨c, g, hc_ne, hg_deg, hg_den, ha_g_eq, ?_⟩
            intro S hS
            have hS' : ∀ r : ZMod 5, r ∈ S ↔ IsSquare (redZLoc45 5 ⟨(5 : ℚ) ^ n * s₂, hc0_mem⟩) :=
                by
              intro r
              have hv := hS r
              dsimp only at hv
              rw [hg_eval r] at hv
              exact hv hv₀_ne
            exact h_const_S _ hv₀_ne S hS'
          · left
            let h : Polynomial ℚ := Polynomial.C (5 * ((5 : ℚ) ^ m)⁻¹) * g
            have h5n : (5 : ℚ) ^ n = 5 * ((5 : ℚ) ^ m) ^ 2 := by
              rw [hm, pow_add, pow_one, two_mul, pow_add]; ring
            have h5m_ne : (5 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
            have hzero : Polynomial.C ((-5 : ℚ) ^ a.natDegree) * a * (Polynomial.C (5 : ℚ) * g) -
                h ^ 2 = 0 := by
              rw [hdeg2]
              dsimp only [h, g]
              have hc_id : ((-5 : ℚ) ^ 2) * 5 * (5 : ℚ) ^ n = (5 * ((5 : ℚ) ^ m)⁻¹ *
                  (5 : ℚ) ^ n) ^ 2 := by
                rw [h5n]; field_simp [h5m_ne]
              calc Polynomial.C ((-5 : ℚ) ^ 2) * a * (Polynomial.C 5 *
                  (Polynomial.C ((5 : ℚ) ^ n) * a)) -
                    (Polynomial.C (5 * ((5 : ℚ) ^ m)⁻¹) * (Polynomial.C ((5 : ℚ) ^ n) * a)) ^ 2
                  = Polynomial.C (((-5 : ℚ) ^ 2) * 5 * (5 : ℚ) ^ n -
                      (5 * ((5 : ℚ) ^ m)⁻¹ * (5 : ℚ) ^ n) ^ 2) * a ^ 2 := by
                    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
                _ = 0 := by rw [hc_id, sub_self, map_zero, zero_mul]
            refine ⟨g, h, 0, by omega, hg_den, by rw [hg_eval 0]; exact hv₀_ne, ?_⟩
            rw [hzero]
            exact dvd_zero _
        · left
          have hs2_leV : v5 s₂ ≤ v5 s₁ := le_of_not_gt hs2_dom
          have hV_gt1 : 1 < v5 s₁ := by
            rcases hnonint with h | h
            · exact h
            · exact lt_of_lt_of_le h hs2_leV
          have hV_pos : 0 < v5 s₁ := lt_trans zero_lt_one hV_gt1
          rcases hv5_gt1_exp (v5 s₁) hV_gt1 with ⟨n, hn1, hn_exp⟩
          have hvq1 : v5 q₁ = WithZero.exp (2 * (n : ℤ) - 1) := by
            have h5s1_2 : v5 (5 * s₁ ^ 2) = WithZero.exp (2 * (n : ℤ) - 1) := by
              rw [map_mul, hv5_5, map_pow, hn_exp, ← WithZero.exp_nsmul, ← WithZero.exp_add]
              exact congrArg WithZero.exp (by simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring)
            have hrew : q₁ = 5 * s₁ ^ 2 + (-5 * s₂ - 25) := by dsimp only [q₁]; ring
            have hlt : v5 (-5 * s₂ - 25) < v5 (5 * s₁ ^ 2) := by
              rw [h5s1_2]
              refine lt_of_le_of_lt (v5.map_sub _ _) (max_lt ?_ ?_)
              · rw [map_mul, Valuation.map_neg, hv5_5]
                have hmul : WithZero.exp (-1) * v5 s₂ ≤ WithZero.exp (-1) * WithZero.exp (n : ℤ) :=
                  mul_le_mul_right (hn_exp ▸ hs2_leV) _
                refine lt_of_le_of_lt hmul ?_
                rw [← WithZero.exp_add, WithZero.exp_lt_exp]
                omega
              · rw [hv5_25, WithZero.exp_lt_exp]; omega
            rw [hrew, Valuation.map_add_eq_of_lt_left v5 hlt, h5s1_2]
          have hvb1q0 : v5 (b₁ ^ 2 + q₀) = WithZero.exp (3 * (n : ℤ) - 1) := by
            have h5s1_3 : v5 (5 * s₁ ^ 3) = WithZero.exp (3 * (n : ℤ) - 1) := by
              rw [map_mul, hv5_5, map_pow, hn_exp, ← WithZero.exp_nsmul, ← WithZero.exp_add]
              exact congrArg WithZero.exp (by simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring)
            have hrew : b₁ ^ 2 + q₀ = 5 * s₁ ^ 3 + (-10 * s₁ * s₂ - 25 * s₁) := by
              dsimp only [q₀]; ring
            have hlt : v5 (-10 * s₁ * s₂ - 25 * s₁) < v5 (5 * s₁ ^ 3) := by
              rw [h5s1_3]
              refine lt_of_le_of_lt (v5.map_sub _ _) (max_lt ?_ ?_)
              · rw [map_mul, map_mul, Valuation.map_neg, hv5_10, hn_exp]
                have hmul : WithZero.exp (-1) * WithZero.exp (n : ℤ) * v5 s₂ ≤
                    WithZero.exp (-1) * WithZero.exp (n : ℤ) * WithZero.exp (n : ℤ) :=
                  mul_le_mul_right (hn_exp ▸ hs2_leV) _
                refine lt_of_le_of_lt hmul ?_
                rw [← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_lt_exp]
                omega
              · rw [map_mul, hv5_25, hn_exp, ← WithZero.exp_add, WithZero.exp_lt_exp]
                omega
            rw [hrew, Valuation.map_add_eq_of_lt_left v5 hlt, h5s1_3]
          have hvb1_sq : v5 b₁ ^ 2 = WithZero.exp (3 * (n : ℤ) - 1) := by
            rcases lt_trichotomy (v5 b₁ ^ 2) (WithZero.exp (3 * (n : ℤ) - 1)) with hlt | heq | hgt
            · exfalso
              have hvq0 : v5 q₀ = WithZero.exp (3 * (n : ℤ) - 1) := by
                have hrew : q₀ = (b₁ ^ 2 + q₀) - b₁ ^ 2 := by ring
                rw [hrew, Valuation.map_sub_eq_of_lt_left v5 (by rw [map_pow, hvb1q0]; exact hlt),
                  hvb1q0]
              have hdom : v5 (20 - s₂ * q₁) < v5 (s₁ * q₀) := by
                rw [map_mul, hn_exp, hvq0, ← WithZero.exp_add]
                refine lt_of_le_of_lt (v5.map_sub _ _) (max_lt ?_ ?_)
                · rw [hv5_20, WithZero.exp_lt_exp]; omega
                · rw [map_mul, hvq1]
                  have hmul : v5 s₂ * WithZero.exp (2 * (n : ℤ) - 1) ≤
                      WithZero.exp (n : ℤ) * WithZero.exp (2 * (n : ℤ) - 1) :=
                    mul_le_mul_left (hn_exp ▸ hs2_leV) _
                  refine lt_of_le_of_lt hmul ?_
                  rw [← WithZero.exp_add, WithZero.exp_lt_exp]; omega
              have hb1b0 : v5 b₁ * v5 b₀ = WithZero.exp (4 * (n : ℤ) - 1) := by
                have hrew : 2 * b₁ * b₀ = s₁ * q₀ + (20 - s₂ * q₁) := by linarith only [hrem1]
                have h := congrArg v5 hrew
                rw [map_mul, map_mul, hv5_2, one_mul, Valuation.map_add_eq_of_lt_left v5 hdom,
                  map_mul, hn_exp, hvq0, ← WithZero.exp_add] at h
                convert h using 2
                omega
              have hb0_le : v5 b₀ ^ 2 ≤ WithZero.exp (4 * (n : ℤ) - 1) := by
                rw [← map_pow, hrem0]
                refine le_trans (v5.map_sub _ _) (max_le ?_ ?_)
                · rw [hv5_25, WithZero.exp_le_exp]; omega
                · rw [map_mul, hvq0]
                  have hmul : v5 s₂ * WithZero.exp (3 * (n : ℤ) - 1) ≤
                      WithZero.exp (n : ℤ) * WithZero.exp (3 * (n : ℤ) - 1) :=
                    mul_le_mul_left (hn_exp ▸ hs2_leV) _
                  refine le_trans hmul ?_
                  rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega
              have hprod_eq : WithZero.exp (8 * (n : ℤ) - 2) = v5 b₁ ^ 2 * v5 b₀ ^ 2 := by
                calc WithZero.exp (8 * (n : ℤ) - 2)
                    = (WithZero.exp (4 * (n : ℤ) - 1)) ^ 2 := by
                      rw [← WithZero.exp_nsmul]; congr 1; simp; omega
                  _ = (v5 b₁ * v5 b₀) ^ 2 := by rw [hb1b0]
                  _ = v5 b₁ ^ 2 * v5 b₀ ^ 2 := mul_pow _ _ 2
              have hcontra : WithZero.exp (8 * (n : ℤ) - 2) < WithZero.exp (8 * (n : ℤ) - 2) :=
                calc WithZero.exp (8 * (n : ℤ) - 2)
                    = v5 b₁ ^ 2 * v5 b₀ ^ 2 := hprod_eq
                  _ ≤ v5 b₁ ^ 2 * WithZero.exp (4 * (n : ℤ) - 1) := mul_le_mul_right hb0_le _
                  _ < WithZero.exp (3 * (n : ℤ) - 1) * WithZero.exp (4 * (n : ℤ) - 1) :=
                      mul_lt_mul_of_pos_right hlt (by rw [zero_lt_iff]; exact WithZero.exp_ne_zero)
                  _ = WithZero.exp (7 * (n : ℤ) - 2) := by
                      rw [← WithZero.exp_add]; congr 1; omega
                  _ < WithZero.exp (8 * (n : ℤ) - 2) := by
                      rw [WithZero.exp_lt_exp]; omega
              exact lt_irrefl _ hcontra
            · exact heq
            · exfalso
              have hvq0 : v5 q₀ = v5 b₁ ^ 2 := by
                have hrew : q₀ = (b₁ ^ 2 + q₀) - b₁ ^ 2 := by ring
                rw [hrew, Valuation.map_sub_eq_of_lt_right v5 (by rw [map_pow, hvb1q0]; exact hgt),
                  map_pow]
              have hvb1_gt2 : WithZero.exp (2 : ℤ) < v5 b₁ ^ 2 :=
                lt_of_le_of_lt (WithZero.exp_le_exp.mpr (by omega)) hgt
              have hvb1_gt1 : 1 < v5 b₁ ^ 2 :=
                lt_trans (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num) hvb1_gt2
              have hb0_le : v5 b₀ ^ 2 ≤ v5 s₁ * v5 b₁ ^ 2 := by
                rw [← map_pow, hrem0]
                refine le_trans (v5.map_sub _ _) (max_le ?_ ?_)
                · exact le_trans (by rw [hv5_25, ← WithZero.exp_zero,
                    WithZero.exp_le_exp]; norm_num)
                    (le_of_lt (lt_trans hvb1_gt1 (by
                      simpa using mul_lt_mul_of_pos_right hV_gt1 (lt_trans zero_lt_one hvb1_gt1))))
                · rw [map_mul, hvq0]; exact mul_le_mul_left hs2_leV _
              have hb1_4_pos : 0 < v5 b₁ ^ 4 := by
                have hpos2 : 0 < v5 b₁ ^ 2 := lt_trans zero_lt_one hvb1_gt1
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
                exact pow_pos hpos2 2
              have ht1_sq : v5 (2 * b₁ * b₀) ^ 2 < v5 (s₁ * q₀) ^ 2 := by
                rw [map_mul, map_mul, hv5_2, one_mul, map_mul, hvq0]
                calc (v5 b₁ * v5 b₀) ^ 2 = v5 b₁ ^ 2 * v5 b₀ ^ 2 := mul_pow _ _ 2
                  _ ≤ v5 b₁ ^ 2 * (v5 s₁ * v5 b₁ ^ 2) := mul_le_mul_right hb0_le _
                  _ = v5 s₁ * v5 b₁ ^ 4 := by rw [mul_left_comm, ← pow_add]
                  _ < v5 s₁ ^ 2 * v5 b₁ ^ 4 :=
                      mul_lt_mul_of_pos_right
                        (by simpa using pow_lt_pow_right₀ hV_gt1 (by norm_num : 1 < 2)) hb1_4_pos
                  _ = (v5 s₁ * v5 b₁ ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
              have ht1 : v5 (2 * b₁ * b₀) < v5 (s₁ * q₀) := by
                by_contra hge; push Not at hge
                exact not_lt_of_ge (pow_le_pow_left₀ zero_le hge 2) ht1_sq
              have ht2 : v5 (s₂ * q₁) < v5 (s₁ * q₀) := by
                rw [map_mul, hvq1, map_mul, hvq0]
                have hmul : v5 s₂ * WithZero.exp (2 * (n : ℤ) - 1) ≤
                    v5 s₁ * WithZero.exp (2 * (n : ℤ) - 1) := mul_le_mul_left hs2_leV _
                have hlt_pow : v5 s₁ * WithZero.exp (2 * (n : ℤ) - 1) <
                    v5 s₁ * v5 b₁ ^ 2 := by
                  rw [hn_exp]
                  have hlt3 : WithZero.exp (2 * (n : ℤ) - 1) < WithZero.exp (3 * (n : ℤ) - 1) := by
                    rw [WithZero.exp_lt_exp]; omega
                  exact mul_lt_mul_of_pos_left (lt_trans hlt3 hgt) (by rw [zero_lt_iff]; exact
                      WithZero.exp_ne_zero)
                exact lt_of_le_of_lt hmul hlt_pow
              have ht3 : v5 (20 : ℚ) < v5 (s₁ * q₀) := by
                rw [map_mul, hvq0]
                exact lt_trans (by rw [hv5_20, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
                  (lt_trans hvb1_gt1 (by simpa using mul_lt_mul_of_pos_right hV_gt1 (lt_trans
                    zero_lt_one hvb1_gt1)))
              have hsq0_eq : s₁ * q₀ = 2 * b₁ * b₀ + s₂ * q₁ - 20 := by linarith only [hrem1]
              have hcontra : v5 (s₁ * q₀) < v5 (s₁ * q₀) := by
                conv_lhs => rw [hsq0_eq]
                exact lt_of_le_of_lt (v5.map_sub _ _)
                  (max_lt (lt_of_le_of_lt (v5.map_add _ _) (max_lt ht1 ht2)) ht3)
              exact lt_irrefl _ hcontra
          have hb1_ne : b₁ ≠ 0 := by
            intro h0
            rw [h0, map_zero, zero_pow (by norm_num)] at hvb1_sq
            exact WithZero.exp_ne_zero hvb1_sq.symm
          have hvb1_ne : v5 b₁ ≠ 0 := (Valuation.ne_zero_iff v5).mpr hb1_ne
          have h2n3n : 2 * (v5 b₁).log = 3 * (n : ℤ) - 1 := by
            have he := (WithZero.exp_log hvb1_ne).symm
            rw [he, ← WithZero.exp_nsmul] at hvb1_sq
            have := WithZero.exp_injective hvb1_sq
            simpa [nsmul_eq_mul] using this
          have hn_odd : ∃ m : ℕ, n = 2 * m + 1 := ⟨(n - 1) / 2, by omega⟩
          rcases hn_odd with ⟨m, hm⟩
          let g : Polynomial ℚ := Polynomial.C ((5 : ℚ) ^ n) * a
          let h : Polynomial ℚ := Polynomial.C (5 * ((5 : ℚ) ^ m)⁻¹) * g
          have hv_c2 : v5 ((5 : ℚ) ^ n) < 1 := by
            rw [hv5_pow5 n, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
          have hv_c1 : v5 (-(5 : ℚ) ^ n * s₁) = 1 := by
            rw [neg_mul, Valuation.map_neg, map_mul, hv5_pow5 n, hn_exp, ← WithZero.exp_add,
              neg_add_cancel, WithZero.exp_zero]
          have hv_c0 : v5 ((5 : ℚ) ^ n * s₂) ≤ 1 := by
            rw [map_mul, hv5_pow5 n]
            have hmul : WithZero.exp (-(n : ℤ)) * v5 s₂ ≤
                WithZero.exp (-(n : ℤ)) * WithZero.exp (n : ℤ) :=
              mul_le_mul_right (hn_exp ▸ hs2_leV) _
            refine le_trans hmul ?_
            rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
          rcases hv5_lt1_red0 ((5 : ℚ) ^ n) hv_c2 with ⟨hc2_mem, hc2_red0⟩
          rcases hv5_eq1_red_ne (-(5 : ℚ) ^ n * s₁) hv_c1 with ⟨hc1_mem, hc1_red_ne⟩
          have hc0_mem : (5 : ℚ) ^ n * s₂ ∈ ZLoc45 5 :=
            (hzloc_iff _).mpr ((hv5_le1_iff _).mp hv_c0)
          have h0_mem : (0 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).zero_mem
          have hg_deg : g.natDegree ≤ 3 := by
            dsimp only [g]
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
          have hg0_c : g.coeff 0 = (5 : ℚ) ^ n * s₂ := by
            simp only [g, Polynomial.coeff_C_mul]; rfl
          have hg1_c : g.coeff 1 = -(5 : ℚ) ^ n * s₁ := by
            simp only [g, Polynomial.coeff_C_mul, s₁]; ring
          have hg2_c : g.coeff 2 = (5 : ℚ) ^ n := by
            simp only [g, Polynomial.coeff_C_mul]
            rw [← hdeg2]
            change (5 : ℚ) ^ n * a.leadingCoeff = (5 : ℚ) ^ n
            rw [ha_monic, mul_one]
          have hg3_c : g.coeff 3 = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by
              have : g.natDegree ≤ 2 := by
                dsimp only [g]
                exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
              omega)
          have hg_den : ∀ i : ℕ, ((g.coeff i).den : ZMod 5) ≠ 0 := by
            intro i
            match i with
            | 0 => rw [hg0_c]; exact (hzloc_iff _).mp hc0_mem
            | 1 => rw [hg1_c]; exact (hzloc_iff _).mp hc1_mem
            | 2 => rw [hg2_c]; exact (hzloc_iff _).mp hc2_mem
            | i + 3 =>
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
                have : g.natDegree ≤ 2 := by
                  dsimp only [g]
                  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
                omega)]
              simp
          let c1bar : ZMod 5 := redZLoc45 5 ⟨-(5 : ℚ) ^ n * s₁, hc1_mem⟩
          let c0bar : ZMod 5 := redZLoc45 5 ⟨(5 : ℚ) ^ n * s₂, hc0_mem⟩
          let r₀ : ZMod 5 := if c0bar = 0 then 1 else 0
          have hr₀_ne : c0bar + c1bar * r₀ ≠ 0 := by
            dsimp only [r₀]
            split_ifs with h0
            · rw [h0, zero_add, mul_one]; exact hc1_red_ne
            · rw [mul_zero, add_zero]; exact h0
          have hg_eval : ∀ r : ZMod 5,
              (∑ i ∈ Finset.range 4,
                ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r ^ i) =
              c0bar + c1bar * r := by
            intro r
            rw [hsum4_eval g ((5 : ℚ) ^ n * s₂) (-(5 : ℚ) ^ n * s₁) ((5 : ℚ) ^ n) 0
              hc0_mem hc1_mem hc2_mem h0_mem hg0_c hg1_c hg2_c hg3_c]
            rw [hc2_red0, show (⟨0, h0_mem⟩ : ZLoc45 5) = 0 from rfl, map_zero]
            simp only [c0bar, c1bar]
            ring
          have h5n : (5 : ℚ) ^ n = 5 * ((5 : ℚ) ^ m) ^ 2 := by
            rw [hm, pow_add, pow_one, two_mul, pow_add]; ring
          have h5m_ne : (5 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
          have hzero : Polynomial.C ((-5 : ℚ) ^ a.natDegree) * a * (Polynomial.C (5 : ℚ) * g) -
              h ^ 2 = 0 := by
            rw [hdeg2]
            dsimp only [h, g]
            have hc_id : ((-5 : ℚ) ^ 2) * 5 * (5 : ℚ) ^ n = (5 * ((5 : ℚ) ^ m)⁻¹ *
                (5 : ℚ) ^ n) ^ 2 := by
              rw [h5n]; field_simp [h5m_ne]
            calc Polynomial.C ((-5 : ℚ) ^ 2) * a * (Polynomial.C 5 * (Polynomial.C ((5 : ℚ) ^ n) *
                a)) -
                  (Polynomial.C (5 * ((5 : ℚ) ^ m)⁻¹) * (Polynomial.C ((5 : ℚ) ^ n) * a)) ^ 2
                = Polynomial.C (((-5 : ℚ) ^ 2) * 5 * (5 : ℚ) ^ n -
                    (5 * ((5 : ℚ) ^ m)⁻¹ * (5 : ℚ) ^ n) ^ 2) * a ^ 2 := by
                  simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
              _ = 0 := by rw [hc_id, sub_self, map_zero, zero_mul]
          refine ⟨g, h, r₀, hg_deg, hg_den, by rw [hg_eval r₀]; exact hr₀_ne, ?_⟩
          rw [hzero]
          exact dvd_zero _
      · push Not at hnonint
        rcases hnonint with ⟨hs1_le, hs2_le⟩
        have hs1_mem : s₁ ∈ ZLoc45 5 := (hzloc_iff s₁).mpr ((hv5_le1_iff s₁).mp hs1_le)
        have hs2_mem : s₂ ∈ ZLoc45 5 := (hzloc_iff s₂).mpr ((hv5_le1_iff s₂).mp hs2_le)
        have h1_mem : (1 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).one_mem
        have h0_mem : (0 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).zero_mem
        let s₁bar : ZMod 5 := redZLoc45 5 ⟨s₁, hs1_mem⟩
        let s₂bar : ZMod 5 := redZLoc45 5 ⟨s₂, hs2_mem⟩
        let abar : ZMod 5 → ZMod 5 := fun r => r ^ 2 - s₁bar * r + s₂bar
        have ha_den : ∀ i : ℕ, ((a.coeff i).den : ZMod 5) ≠ 0 := by
          intro i
          match i with
          | 0 => exact (hzloc_iff s₂).mp hs2_mem
          | 1 =>
            have h1 : a.coeff 1 = -s₁ := by simp [s₁]
            rw [h1, Rat.neg_den]
            exact (hzloc_iff s₁).mp hs1_mem
          | 2 =>
            have h2 : a.coeff 2 = 1 := by rw [← hdeg2]; exact ha_monic
            rw [h2]; simp
          | i + 3 =>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < i + 3)]
            simp
        have ha_eval : ∀ r : ZMod 5,
            (∑ i ∈ Finset.range 4,
              ((a.coeff i).num : ZMod 5) * ((a.coeff i).den : ZMod 5) ^ 3 * r ^ i) =
            abar r := by
          intro r
          have hms1_mem : -s₁ ∈ ZLoc45 5 := (ZLoc45 5).neg_mem hs1_mem
          rw [hsum4_eval a s₂ (-s₁) 1 0 hs2_mem hms1_mem h1_mem h0_mem
            (by simp [s₂]) (by simp [s₁]) (by rw [← hdeg2]; exact ha_monic)
            (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < 3))]
          have hms1_red : redZLoc45 5 ⟨-s₁, hms1_mem⟩ = -s₁bar := by
            change redZLoc45 5 (-⟨s₁, hs1_mem⟩) = -redZLoc45 5 ⟨s₁, hs1_mem⟩
            exact map_neg (redZLoc45 5) _
          rw [hms1_red, show (⟨1, h1_mem⟩ : ZLoc45 5) = 1 from rfl,
            show (⟨0, h0_mem⟩ : ZLoc45 5) = 0 from rfl, map_one, map_zero]
          simp only [s₂bar, abar]
          ring
        by_cases hroot : ∃ x₁ : ZMod 5, abar x₁ = 0
        · rcases hroot with ⟨x₁, hx₁_root⟩
          let x₂ : ZMod 5 := s₁bar - x₁
          by_cases hx_eq : x₂ = x₁
          · right
            have hs1_eq : s₁bar = 2 * x₁ := by
              have : s₁bar - x₁ = x₁ := hx_eq
              linear_combination this
            have hs2_eq : s₂bar = x₁ ^ 2 := by
              have h0 : x₁ ^ 2 - s₁bar * x₁ + s₂bar = 0 := hx₁_root
              rw [hs1_eq] at h0
              linear_combination h0
            have habar_sq : ∀ r : ZMod 5, abar r = (r - x₁) ^ 2 := by
              intro r
              dsimp only [abar]
              rw [hs1_eq, hs2_eq]
              ring
            refine ⟨5, a, by norm_num, by omega, ha_den, ?_, ?_⟩
            · rw [hdeg2]
              norm_num
            · intro S hS
              have hsub : Finset.univ.erase x₁ ⊆ S := by
                intro r hr
                have hne : r ≠ x₁ := (Finset.mem_erase.mp hr).1
                have hrm : r - x₁ ≠ 0 := sub_ne_zero.mpr hne
                have hnz : abar r ≠ 0 := by rw [habar_sq]; exact pow_ne_zero 2 hrm
                have hv := hS r
                dsimp only at hv
                rw [ha_eval r] at hv
                exact (hv hnz).mpr ⟨r - x₁, by rw [habar_sq, sq]⟩
              have hcard4 : 4 ≤ S.card := by
                have he4 : (Finset.univ.erase x₁).card = 4 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), huniv5]
                  decide
                exact he4 ▸ Finset.card_le_card hsub
              intro hmem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              omega
          · left
            have hb_lt1 : v5 b₁ < 1 ∧ v5 b₀ < 1 := by
              by_contra hnot
              have hmax_ge1 : 1 ≤ max (v5 b₁) (v5 b₀) := by
                by_contra hlt
                push Not at hlt
                exact hnot ⟨lt_of_le_of_lt (le_max_left _ _) hlt,
                  lt_of_le_of_lt (le_max_right _ _) hlt⟩
              have hmax_ne0 : max (v5 b₁) (v5 b₀) ≠ 0 :=
                ne_of_gt (lt_of_lt_of_le zero_lt_one hmax_ge1)
              have hlog_nn : 0 ≤ (max (v5 b₁) (v5 b₀)).log := by
                have he := (WithZero.exp_log hmax_ne0).symm
                rw [he, ← WithZero.exp_zero, WithZero.exp_le_exp] at hmax_ge1
                exact hmax_ge1
              let k : ℕ := (max (v5 b₁) (v5 b₀)).log.toNat
              have hmax_exp : max (v5 b₁) (v5 b₀) = WithZero.exp (k : ℤ) := by
                have he := (WithZero.exp_log hmax_ne0).symm
                rw [he]; congr 1; omega
              let b₁t : ℚ := (5 : ℚ) ^ k * b₁
              let b₀t : ℚ := (5 : ℚ) ^ k * b₀
              have hb1t_le : v5 b₁t ≤ 1 := by
                dsimp only [b₁t]
                rw [map_mul, hv5_pow5 k]
                have h1 : v5 b₁ ≤ WithZero.exp (k : ℤ) := hmax_exp ▸ le_max_left _ _
                refine le_trans (mul_le_mul_right h1 _) ?_
                rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
              have hb0t_le : v5 b₀t ≤ 1 := by
                dsimp only [b₀t]
                rw [map_mul, hv5_pow5 k]
                have h1 : v5 b₀ ≤ WithZero.exp (k : ℤ) := hmax_exp ▸ le_max_right _ _
                refine le_trans (mul_le_mul_right h1 _) ?_
                rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
              have hb1t_mem : b₁t ∈ ZLoc45 5 := (hzloc_iff b₁t).mpr ((hv5_le1_iff b₁t).mp hb1t_le)
              have hb0t_mem : b₀t ∈ ZLoc45 5 := (hzloc_iff b₀t).mpr ((hv5_le1_iff b₀t).mp hb0t_le)
              let b₁bar : ZMod 5 := redZLoc45 5 ⟨b₁t, hb1t_mem⟩
              let b₀bar : ZMod 5 := redZLoc45 5 ⟨b₀t, hb0t_mem⟩
              have hnz_bar : b₁bar ≠ 0 ∨ b₀bar ≠ 0 := by
                rcases le_total (v5 b₀) (v5 b₁) with hle | hle
                · have hmax_val : v5 b₁ = WithZero.exp (k : ℤ) := by
                    rw [← max_eq_left hle, hmax_exp]
                  have h1 : v5 b₁t = 1 := by
                    dsimp only [b₁t]
                    rw [map_mul, hv5_pow5 k, hmax_val, ← WithZero.exp_add, neg_add_cancel,
                      WithZero.exp_zero]
                  rcases hv5_eq1_red_ne b₁t h1 with ⟨_, hne⟩
                  exact Or.inl hne
                · have hmax_val : v5 b₀ = WithZero.exp (k : ℤ) := by
                    rw [← max_eq_right hle, hmax_exp]
                  have h1 : v5 b₀t = 1 := by
                    dsimp only [b₀t]
                    rw [map_mul, hv5_pow5 k, hmax_val, ← WithZero.exp_add, neg_add_cancel,
                      WithZero.exp_zero]
                  rcases hv5_eq1_red_ne b₀t h1 with ⟨_, hne⟩
                  exact Or.inr hne
              have h5_mem : (5 : ℚ) ∈ ZLoc45 5 := by change ¬ 5 ∣ (5 : ℚ).den; norm_num
              have h5_red : redZLoc45 5 ⟨5, h5_mem⟩ = 0 := by
                change (5 : ZMod 5) * (1 : ZMod 5)⁻¹ = 0
                rw [inv_one, mul_one]
                exact ZMod.natCast_self 5
              let S5 : ZLoc45 5 := ⟨5, h5_mem⟩
              let Ss₁ : ZLoc45 5 := ⟨s₁, hs1_mem⟩
              let Ss₂ : ZLoc45 5 := ⟨s₂, hs2_mem⟩
              let Sb₁ : ZLoc45 5 := ⟨b₁t, hb1t_mem⟩
              let Sb₀ : ZLoc45 5 := ⟨b₀t, hb0t_mem⟩
              have heq1_Q : b₁t ^ 2 * s₁ + 2 * b₁t * b₀t =
                  (5 : ℚ) ^ (2 * k + 1) * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ - 5 * s₁ ^ 2 +
                    s₂ ^ 2 + 5 * s₂ + 4) := by
                have h2k : ((5 : ℚ) ^ k) ^ 2 * (2 * b₁ * b₀ - (20 + s₁ * q₀ - s₂ * q₁)) = 0 := by
                  rw [hrem1, sub_self, mul_zero]
                dsimp only [b₁t, b₀t, q₀, q₁] at h2k ⊢
                linear_combination h2k
              have heq0_Q : b₀t ^ 2 - b₁t ^ 2 * s₂ =
                  (5 : ℚ) ^ (2 * k + 1) * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) := by
                have h2k : ((5 : ℚ) ^ k) ^ 2 * (b₀ ^ 2 - (25 - s₂ * q₀)) = 0 := by
                  rw [hrem0, sub_self, mul_zero]
                dsimp only [b₁t, b₀t, q₀] at h2k ⊢
                linear_combination h2k
              have heq1_loc : Sb₁ ^ 2 * Ss₁ + 2 * Sb₁ * Sb₀ =
                  S5 ^ (2 * k + 1) * (Ss₁ ^ 4 - 3 * Ss₁ ^ 2 * Ss₂ - 5 * Ss₁ ^ 2 +
                    Ss₂ ^ 2 + 5 * Ss₂ + 4) :=
                Subtype.ext (by push_cast [S5, Ss₁, Ss₂, Sb₁, Sb₀]; exact heq1_Q)
              have heq0_loc : Sb₀ ^ 2 - Sb₁ ^ 2 * Ss₂ =
                  S5 ^ (2 * k + 1) * (-Ss₁ ^ 3 * Ss₂ + 2 * Ss₁ * Ss₂ ^ 2 + 5 * Ss₁ * Ss₂ + 5) :=
                Subtype.ext (by push_cast [S5, Ss₁, Ss₂, Sb₁, Sb₀]; exact heq0_Q)
              have hmod1 : b₁bar ^ 2 * s₁bar + 2 * b₁bar * b₀bar = 0 := by
                have h := congrArg (redZLoc45 5) heq1_loc
                simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at h
                rw [show redZLoc45 5 S5 = 0 from h5_red,
                  zero_pow (by omega : 2 * k + 1 ≠ 0), zero_mul] at h
                exact h
              have hmod0 : b₀bar ^ 2 - b₁bar ^ 2 * s₂bar = 0 := by
                have h := congrArg (redZLoc45 5) heq0_loc
                simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at h
                rw [show redZLoc45 5 S5 = 0 from h5_red,
                  zero_pow (by omega : 2 * k + 1 ≠ 0), zero_mul] at h
                exact h
              have hs1_sum : s₁bar = x₁ + x₂ := by dsimp only [x₂]; ring
              have hs2_prod : s₂bar = x₁ * x₂ := by
                have h0 : x₁ ^ 2 - s₁bar * x₁ + s₂bar = 0 := hx₁_root
                rw [hs1_sum] at h0
                linear_combination h0
              have hx1_sq : (b₁bar * x₁ + b₀bar) ^ 2 = 0 := by
                have hx : x₁ ^ 2 = s₁bar * x₁ - s₂bar := by
                  have h0 : x₁ ^ 2 - s₁bar * x₁ + s₂bar = 0 := hx₁_root
                  linear_combination h0
                calc (b₁bar * x₁ + b₀bar) ^ 2
                    = b₁bar ^ 2 * x₁ ^ 2 + 2 * b₁bar * b₀bar * x₁ + b₀bar ^ 2 := by ring
                  _ = b₁bar ^ 2 * (s₁bar * x₁ - s₂bar) + 2 * b₁bar * b₀bar * x₁ + b₀bar ^ 2 := by
                      rw [hx]
                  _ = (b₁bar ^ 2 * s₁bar + 2 * b₁bar * b₀bar) * x₁ +
                    (b₀bar ^ 2 - b₁bar ^ 2 * s₂bar) := by
                      ring
                  _ = 0 := by rw [hmod1, hmod0, zero_mul, add_zero]
              have hx2_sq : (b₁bar * x₂ + b₀bar) ^ 2 = 0 := by
                have hx : x₂ ^ 2 = s₁bar * x₂ - s₂bar := by
                  rw [hs1_sum, hs2_prod]; ring
                calc (b₁bar * x₂ + b₀bar) ^ 2
                    = b₁bar ^ 2 * x₂ ^ 2 + 2 * b₁bar * b₀bar * x₂ + b₀bar ^ 2 := by ring
                  _ = b₁bar ^ 2 * (s₁bar * x₂ - s₂bar) + 2 * b₁bar * b₀bar * x₂ + b₀bar ^ 2 := by
                      rw [hx]
                  _ = (b₁bar ^ 2 * s₁bar + 2 * b₁bar * b₀bar) * x₂ +
                    (b₀bar ^ 2 - b₁bar ^ 2 * s₂bar) := by
                      ring
                  _ = 0 := by rw [hmod1, hmod0, zero_mul, add_zero]
              have hx1_lin : b₁bar * x₁ + b₀bar = 0 := eq_zero_of_pow_eq_zero hx1_sq
              have hx2_lin : b₁bar * x₂ + b₀bar = 0 := eq_zero_of_pow_eq_zero hx2_sq
              have hdiff : b₁bar * (x₁ - x₂) = 0 := by linear_combination hx1_lin - hx2_lin
              have hb1_0 : b₁bar = 0 :=
                  (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (Ne.symm hx_eq))
              have hb0_0 : b₀bar = 0 := by rw [hb1_0, zero_mul, zero_add] at hx1_lin; exact hx1_lin
              rcases hnz_bar with h | h
              · exact h hb1_0
              · exact h hb0_0
            have hb1_lt1 : v5 b₁ < 1 := hb_lt1.1
            let t₀ : ℚ := -b₁ ^ 2 / 5 + s₁ ^ 3 - 2 * s₁ * s₂ - 5 * s₁
            let q₁Star : Polynomial ℚ :=
              Polynomial.X ^ 3 + Polynomial.C s₁ * Polynomial.X ^ 2 +
                Polynomial.C (s₁ ^ 2 - s₂ - 5) * Polynomial.X + Polynomial.C t₀
            let g : Polynomial ℚ := -q₁Star
            let h : Polynomial ℚ := Polynomial.C 5 * b
            have hb1_sq5_lt1 : v5 (-b₁ ^ 2 / 5) < 1 := by
              by_cases hb10 : b₁ = 0
              · rw [hb10]
                simp [zero_lt_one]
              · have hvb1_ne : v5 b₁ ≠ 0 := (Valuation.ne_zero_iff v5).mpr hb10
                have he_neg : (v5 b₁).log < 0 := by
                  have he := (WithZero.exp_log hvb1_ne).symm
                  rwa [he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hb1_lt1
                have hv5_inv5 : v5 ((5 : ℚ)⁻¹) = WithZero.exp 1 := by
                  apply mul_left_cancel₀ (a := v5 5) (by rw [hv5_5]; exact WithZero.exp_ne_zero)
                  rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one, hv5_5,
                    ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
                rw [neg_div, div_eq_mul_inv, Valuation.map_neg, map_mul, map_pow, hv5_inv5,
                  (WithZero.exp_log hvb1_ne).symm, ← WithZero.exp_nsmul, ← WithZero.exp_add,
                  ← WithZero.exp_zero, WithZero.exp_lt_exp]
                simp only [nsmul_eq_mul, Nat.cast_ofNat]
                omega
            rcases hv5_lt1_red0 (-b₁ ^ 2 / 5) hb1_sq5_lt1 with ⟨hb1_sq5_mem, hb1_sq5_red0⟩
            have h5_mem : (5 : ℚ) ∈ ZLoc45 5 := by change ¬ 5 ∣ (5 : ℚ).den; norm_num
            have h5_red0 : redZLoc45 5 ⟨5, h5_mem⟩ = 0 := by
              change (5 : ZMod 5) * (1 : ZMod 5)⁻¹ = 0
              rw [inv_one, mul_one]
              exact ZMod.natCast_self 5
            have h2_mem : (2 : ℚ) ∈ ZLoc45 5 := by change ¬ 5 ∣ (2 : ℚ).den; norm_num
            have ht0_mem : t₀ ∈ ZLoc45 5 := by
              dsimp only [t₀]
              exact (ZLoc45 5).sub_mem
                ((ZLoc45 5).sub_mem
                  ((ZLoc45 5).add_mem hb1_sq5_mem ((ZLoc45 5).pow_mem hs1_mem 3))
                  ((ZLoc45 5).mul_mem ((ZLoc45 5).mul_mem h2_mem hs1_mem) hs2_mem))
                ((ZLoc45 5).mul_mem h5_mem hs1_mem)
            have hc1_mem : s₁ ^ 2 - s₂ - 5 ∈ ZLoc45 5 :=
              (ZLoc45 5).sub_mem ((ZLoc45 5).sub_mem ((ZLoc45 5).pow_mem hs1_mem 2) hs2_mem) h5_mem
            have hg_deg : g.natDegree ≤ 3 := by dsimp only [g, q₁Star]; compute_degree!
            have hmc0_mem : -t₀ ∈ ZLoc45 5 := (ZLoc45 5).neg_mem ht0_mem
            have hmc1_mem : -(s₁ ^ 2 - s₂ - 5) ∈ ZLoc45 5 := (ZLoc45 5).neg_mem hc1_mem
            have hmc2_mem : -s₁ ∈ ZLoc45 5 := (ZLoc45 5).neg_mem hs1_mem
            have hmc3_mem : (-1 : ℚ) ∈ ZLoc45 5 := (ZLoc45 5).neg_mem h1_mem
            have hg0_c : g.coeff 0 = -t₀ := by
              simp only [g, q₁Star, Polynomial.coeff_neg, Polynomial.coeff_add,
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                Polynomial.coeff_X, Polynomial.coeff_C]
              norm_num
            have hg1_c : g.coeff 1 = -(s₁ ^ 2 - s₂ - 5) := by
              simp only [g, q₁Star, Polynomial.coeff_neg, Polynomial.coeff_add,
                Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, Polynomial.coeff_X_pow,
                Polynomial.coeff_C]
              norm_num
            have hg2_c : g.coeff 2 = -s₁ := by
              simp only [g, q₁Star, Polynomial.coeff_neg, Polynomial.coeff_add,
                Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, Polynomial.coeff_X_pow,
                Polynomial.coeff_C]
              norm_num
            have hg3_c : g.coeff 3 = -1 := by
              simp only [g, q₁Star, Polynomial.coeff_neg, Polynomial.coeff_add,
                Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, Polynomial.coeff_X_pow,
                Polynomial.coeff_C]
              norm_num
            have hg_den : ∀ i : ℕ, ((g.coeff i).den : ZMod 5) ≠ 0 := by
              intro i
              match i with
              | 0 => rw [hg0_c]; exact (hzloc_iff _).mp hmc0_mem
              | 1 => rw [hg1_c]; exact (hzloc_iff _).mp hmc1_mem
              | 2 => rw [hg2_c]; exact (hzloc_iff _).mp hmc2_mem
              | 3 => rw [hg3_c]; exact (hzloc_iff _).mp hmc3_mem
              | i + 4 =>
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i + 4)]
                simp
            have ht0_red : redZLoc45 5 ⟨t₀, ht0_mem⟩ = s₁bar ^ 3 - 2 * s₁bar * s₂bar := by
              let St₀ : ZLoc45 5 := ⟨t₀, ht0_mem⟩
              let Sb5 : ZLoc45 5 := ⟨-b₁ ^ 2 / 5, hb1_sq5_mem⟩
              let Ss₁ : ZLoc45 5 := ⟨s₁, hs1_mem⟩
              let Ss₂ : ZLoc45 5 := ⟨s₂, hs2_mem⟩
              let S5 : ZLoc45 5 := ⟨5, h5_mem⟩
              have hSt₀ : St₀ = Sb5 + Ss₁ ^ 3 - 2 * Ss₁ * Ss₂ - S5 * Ss₁ :=
                Subtype.ext (by
                  change t₀ = (-b₁ ^ 2 / 5) + s₁ ^ 3 - 2 * s₁ * s₂ - 5 * s₁
                  rfl)
              have h := congrArg (redZLoc45 5) hSt₀
              simp only [map_sub, map_add, map_pow, map_mul, map_ofNat] at h
              rw [hb1_sq5_red0, h5_red0] at h
              change redZLoc45 5 ⟨t₀, ht0_mem⟩ = 0 + s₁bar ^ 3 - 2 * s₁bar * s₂bar - 0 * s₁bar at h
              rw [zero_add, zero_mul, sub_zero] at h
              exact h
            have hc1_red : redZLoc45 5 ⟨s₁ ^ 2 - s₂ - 5, hc1_mem⟩ = s₁bar ^ 2 - s₂bar := by
              let Sc₁ : ZLoc45 5 := ⟨s₁ ^ 2 - s₂ - 5, hc1_mem⟩
              let Ss₁ : ZLoc45 5 := ⟨s₁, hs1_mem⟩
              let Ss₂ : ZLoc45 5 := ⟨s₂, hs2_mem⟩
              let S5 : ZLoc45 5 := ⟨5, h5_mem⟩
              have hSc₁ : Sc₁ = Ss₁ ^ 2 - Ss₂ - S5 :=
                Subtype.ext (by push_cast [Sc₁, Ss₁, Ss₂, S5]; ring)
              have h := congrArg (redZLoc45 5) hSc₁
              simp only [map_sub, map_pow] at h
              rw [h5_red0, sub_zero] at h
              exact h
            have hgx1_ne :
                (∑ i ∈ Finset.range 4,
                  ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * x₁ ^ i) ≠ 0 := by
              rw [hsum4_eval g (-t₀) (-(s₁ ^ 2 - s₂ - 5)) (-s₁) (-1)
                hmc0_mem hmc1_mem hmc2_mem hmc3_mem hg0_c hg1_c hg2_c hg3_c]
              have hn0 : redZLoc45 5 ⟨-t₀, hmc0_mem⟩ = -redZLoc45 5 ⟨t₀, ht0_mem⟩ :=
                map_neg (redZLoc45 5) ⟨t₀, ht0_mem⟩
              have hn1 : redZLoc45 5 ⟨-(s₁ ^ 2 - s₂ - 5), hmc1_mem⟩ =
                  -redZLoc45 5 ⟨s₁ ^ 2 - s₂ - 5, hc1_mem⟩ :=
                map_neg (redZLoc45 5) ⟨s₁ ^ 2 - s₂ - 5, hc1_mem⟩
              have hn2 : redZLoc45 5 ⟨-s₁, hmc2_mem⟩ = -s₁bar :=
                map_neg (redZLoc45 5) ⟨s₁, hs1_mem⟩
              have hn3 : redZLoc45 5 ⟨-1, hmc3_mem⟩ = -1 := by
                rw [show (⟨-1, hmc3_mem⟩ : ZLoc45 5) = -1 from rfl, map_neg, map_one]
              rw [hn0, hn1, hn2, hn3, ht0_red, hc1_red]
              have hs1_sum : s₁bar = x₁ + x₂ := by dsimp only [x₂]; ring
              have hs2_prod : s₂bar = x₁ * x₂ := by
                have h0 : x₁ ^ 2 - s₁bar * x₁ + s₂bar = 0 := hx₁_root
                rw [hs1_sum] at h0
                linear_combination h0
              rw [hs1_sum, hs2_prod]
              have hgoal_eq : -((x₁ + x₂) ^ 3 - 2 * (x₁ + x₂) * (x₁ * x₂)) +
                  -((x₁ + x₂) ^ 2 - x₁ * x₂) * x₁ + -(x₁ + x₂) * x₁ ^ 2 + -1 * x₁ ^ 3 =
                  -(x₁ ^ 3 + (x₁ + x₂) * x₁ ^ 2 + ((x₁ + x₂) ^ 2 - x₁ * x₂) * x₁ +
                    ((x₁ + x₂) ^ 3 - 2 * (x₁ + x₂) * (x₁ * x₂))) := by ring
              rw [hgoal_eq]
              exact h2ciii_decide x₁ x₂ (Ne.symm hx_eq)
            refine ⟨g, h, x₁, hg_deg, hg_den, hgx1_ne, ⟨Polynomial.C (-125), ?_⟩⟩
            have h5q : Polynomial.C (5 : ℚ) * q₁Star = q := by
              have ht₀_eq : 5 * t₀ = q₀ := by dsimp only [t₀, q₀]; ring
              have hq1_eq : 5 * (s₁ ^ 2 - s₂ - 5) = q₁ := by dsimp only [q₁]; ring
              have hq2_eq : 5 * s₁ = q₂ := rfl
              dsimp only [q₁Star, q]
              rw [show (5 : Polynomial ℚ) = Polynomial.C 5 from rfl]
              simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul, ht₀_eq, hq1_eq, hq2_eq]
            have hFq : curvePoly45 ℚ = 5 * polyF45 ℚ := rfl
            have haq_b2 : a * (Polynomial.C (5 : ℚ) * q₁Star) + b ^ 2 = 5 * polyF45 ℚ := by
              rw [h5q, ← hdiv_exact, hFq]
              ring
            rw [hdeg2]
            dsimp only [g, h]
            calc Polynomial.C ((-5 : ℚ) ^ 2) * a * (Polynomial.C 5 * -q₁Star) -
                  (Polynomial.C 5 * b) ^ 2
                = -Polynomial.C (25 : ℚ) * (a * (Polynomial.C 5 * q₁Star) + b ^ 2) := by
                  simp only [map_neg, map_pow, map_ofNat]; ring
              _ = -Polynomial.C (25 : ℚ) * (5 * polyF45 ℚ) := by rw [haq_b2]
              _ = polyF45 ℚ * Polynomial.C (-125) := by
                  simp only [map_neg, map_ofNat]; ring
        · right
          have hno_root : ∀ r : ZMod 5, r ^ 2 - s₁bar * r + s₂bar ≠ 0 := by
            intro r hr
            exact hroot ⟨r, hr⟩
          refine ⟨5, a, by norm_num, by omega, ha_den, ?_, ?_⟩
          · rw [hdeg2]
            norm_num
          · intro S hS
            have hSeq : S = Finset.univ.filter (fun r : ZMod 5 => IsSquare (r ^ 2 - s₁bar * r +
                s₂bar)) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hv := hS r
              dsimp only at hv
              rw [ha_eval r] at hv
              exact hv (hno_root r)
            rw [hSeq]
            exact h2ci_decide s₁bar s₂bar hno_root
  rcases h_unif with ⟨θ₀, φ, hθ₀, hφθ, hφ_int, hη_unif⟩
  rcases hη_unif η hη with ⟨η₀, hη₀, hcard, hodd, heven⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hclear : ∀ (g : Polynomial ℚ), g.natDegree ≤ 3 →
      (∀ i : ℕ, ((g.coeff i).den : ZMod 5) ≠ 0) →
      ∃ (C D : NumberField.RingOfIntegers K45),
        (C : K45) / (D : K45) = Polynomial.aeval theta45 g ∧
        (∀ r : ZMod 5, φ r D ≠ 0) ∧
        (∀ r : ZMod 5, φ r C = φ r D *
          (∑ i ∈ Finset.range 4,
            ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r ^ i)) := by
    intro g hg_deg hg_den
    let c0 := g.coeff 0
    let c1 := g.coeff 1
    let c2 := g.coeff 2
    let c3 := g.coeff 3
    let d0 : ℕ := c0.den
    let d1 : ℕ := c1.den
    let d2 : ℕ := c2.den
    let d3 : ℕ := c3.den
    let D : NumberField.RingOfIntegers K45 := ((d0 * d1 * d2 *
        d3 : ℕ) : NumberField.RingOfIntegers K45)
    let C : NumberField.RingOfIntegers K45 :=
      ((c0.num * (d1 * d2 * d3 : ℕ) : ℤ) : NumberField.RingOfIntegers K45) +
      ((c1.num * (d0 * d2 * d3 : ℕ) : ℤ) : NumberField.RingOfIntegers K45) * θ₀ +
      ((c2.num * (d0 * d1 * d3 : ℕ) : ℤ) : NumberField.RingOfIntegers K45) * θ₀ ^ 2 +
      ((c3.num * (d0 * d1 * d2 : ℕ) : ℤ) : NumberField.RingOfIntegers K45) * θ₀ ^ 3
    have hd0_ne : (d0 : K45) ≠ 0 := Nat.cast_ne_zero.mpr c0.den_nz
    have hd1_ne : (d1 : K45) ≠ 0 := Nat.cast_ne_zero.mpr c1.den_nz
    have hd2_ne : (d2 : K45) ≠ 0 := Nat.cast_ne_zero.mpr c2.den_nz
    have hd3_ne : (d3 : K45) ≠ 0 := Nat.cast_ne_zero.mpr c3.den_nz
    have hg_eq : g = Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
        Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3 := by
      ext k
      match k with
      | 0 => simp [c0]
      | 1 => simp [c1]
      | 2 => simp [c2]
      | 3 => simp [c3]
      | k + 4 => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k + 4)]
    have hCD_eval : (C : K45) / (D : K45) = Polynomial.aeval theta45 g := by
      conv_rhs => rw [hg_eq]
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      have hc0 : (c0 : K45) = (c0.num : K45) / (d0 : K45) :=
        eq_div_of_mul_eq hd0_ne (by exact_mod_cast Rat.mul_den_eq_num c0)
      have hc1 : (c1 : K45) = (c1.num : K45) / (d1 : K45) :=
        eq_div_of_mul_eq hd1_ne (by exact_mod_cast Rat.mul_den_eq_num c1)
      have hc2 : (c2 : K45) = (c2.num : K45) / (d2 : K45) :=
        eq_div_of_mul_eq hd2_ne (by exact_mod_cast Rat.mul_den_eq_num c2)
      have hc3 : (c3 : K45) = (c3.num : K45) / (d3 : K45) :=
        eq_div_of_mul_eq hd3_ne (by exact_mod_cast Rat.mul_den_eq_num c3)
      rw [hc0, hc1, hc2, hc3]
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
        NumberField.RingOfIntegers.coe_eq_algebraMap]
      have hθ_alg : algebraMap (NumberField.RingOfIntegers K45) K45 θ₀ = theta45 :=
        (NumberField.RingOfIntegers.coe_eq_algebraMap θ₀).symm.trans hθ₀
      dsimp only [C, D]
      simp only [map_add, map_mul, map_pow, map_intCast, map_natCast,
        Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hθ_alg]
      field_simp [hd0_ne, hd1_ne, hd2_ne, hd3_ne]
    have hD_nz : ∀ r : ZMod 5, φ r D ≠ 0 := by
      intro r
      dsimp only [D]
      rw [map_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hg_den 0) (hg_den 1)) (hg_den 2)) (hg_den 3)
    have hφ_nat : ∀ (n : ℕ) (r : ZMod 5),
        φ r (n : NumberField.RingOfIntegers K45) = (n : ZMod 5) := by
      intro n r
      exact_mod_cast hφ_int n r
    have hC_mod : ∀ r : ZMod 5, φ r C = φ r D *
        (∑ i ∈ Finset.range 4,
          ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r ^ i) := by
      intro r
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hC_val : φ r C =
          ((c0.num : ZMod 5) * ((d1 : ZMod 5) * (d2 : ZMod 5) * (d3 : ZMod 5))) +
          ((c1.num : ZMod 5) * ((d0 : ZMod 5) * (d2 : ZMod 5) * (d3 : ZMod 5))) * r +
          ((c2.num : ZMod 5) * ((d0 : ZMod 5) * (d1 : ZMod 5) * (d3 : ZMod 5))) * r ^ 2 +
          ((c3.num : ZMod 5) * ((d0 : ZMod 5) * (d1 : ZMod 5) * (d2 : ZMod 5))) * r ^ 3 := by
        dsimp only [C]
        simp only [map_add, map_mul, map_pow, hφθ, hφ_int, hφ_nat, Int.cast_mul, Int.cast_natCast,
          Nat.cast_mul, mul_assoc]
      have hD_val : φ r D = (d0 : ZMod 5) * (d1 : ZMod 5) * (d2 : ZMod 5) * (d3 : ZMod 5) := by
        dsimp only [D]
        rw [hφ_nat]
        simp only [Nat.cast_mul]
      have hi0 : (d0 : ZMod 5) * (d0 : ZMod 5) ^ 3 = 1 := hz5_inv (d0 : ZMod 5) (hg_den 0)
      have hi1 : (d1 : ZMod 5) * (d1 : ZMod 5) ^ 3 = 1 := hz5_inv (d1 : ZMod 5) (hg_den 1)
      have hi2 : (d2 : ZMod 5) * (d2 : ZMod 5) ^ 3 = 1 := hz5_inv (d2 : ZMod 5) (hg_den 2)
      have hi3 : (d3 : ZMod 5) * (d3 : ZMod 5) ^ 3 = 1 := hz5_inv (d3 : ZMod 5) (hg_den 3)
      rw [hC_val, hD_val]
      change _ = (d0 : ZMod 5) * (d1 : ZMod 5) * (d2 : ZMod 5) * (d3 : ZMod 5) *
        ((c0.num : ZMod 5) * (d0 : ZMod 5) ^ 3 * r ^ 0 +
         (c1.num : ZMod 5) * (d1 : ZMod 5) ^ 3 * r ^ 1 +
         (c2.num : ZMod 5) * (d2 : ZMod 5) ^ 3 * r ^ 2 +
         (c3.num : ZMod 5) * (d3 : ZMod 5) ^ 3 * r ^ 3)
      simp only [pow_zero, pow_one, mul_one]
      linear_combination
        -((c0.num : ZMod 5) * (d1 : ZMod 5) * (d2 : ZMod 5) * (d3 : ZMod 5)) * hi0
        -((c1.num : ZMod 5) * (d0 : ZMod 5) * (d2 : ZMod 5) * (d3 : ZMod 5) * r) * hi1
        -((c2.num : ZMod 5) * (d0 : ZMod 5) * (d1 : ZMod 5) * (d3 : ZMod 5) * r ^ 2) * hi2
        -((c3.num : ZMod 5) * (d0 : ZMod 5) * (d1 : ZMod 5) * (d2 : ZMod 5) * r ^ 3) * hi3
    exact ⟨C, D, hCD_eval, hD_nz, hC_mod⟩
  intro heq
  have ha_eval_ne : Polynomial.aeval theta45 a ≠ 0 := by
    intro h0
    have hdvd : polyF45 ℚ ∣ a := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
      rw [congrArg (fun f => Polynomial.eval₂ f (AdjoinRoot.root (polyF45 ℚ)) a)
        (RingHom.ext_rat _ _)]
      exact h0
    have ha_ne : a ≠ 0 := hred.1.ne_zero
    have hle := Polynomial.natDegree_le_of_dvd hdvd ha_ne
    have hdegF : (polyF45 ℚ).natDegree = 5 := by
      have heqF : polyF45 ℚ = Polynomial.X ^ 5 +
          (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      rw [heqF, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by compute_degree!),
        Polynomial.natDegree_X_pow]
    have ha_le2 : a.natDegree ≤ 2 := hred.2.1
    omega
  have hlhs_ne : (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) ha_eval_ne
  have hη_ne : η ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heq; exact hlhs_ne heq
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), mul_zero] at heq; exact hlhs_ne heq
  rcases h_class with ⟨g, h, r₀, hg_deg, hg_den, hgr₀, hdvd⟩ |
      ⟨c, g, hc_ne, hg_deg, hg_den, ha_eq, hS_excl⟩
  · rcases hdvd with ⟨w, hw⟩
    have haev := congrArg (Polynomial.aeval theta45) hw
    have hf0 : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
      rw [theta45, Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root (polyF45 ℚ)
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, eq_ratCast, hf0, zero_mul] at haev
    have hprod_sq : ((-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a) *
        ((5 : K45) * Polynomial.aeval theta45 g) = (Polynomial.aeval theta45 h) ^ 2 := by
      push_cast at haev
      linear_combination haev
    rw [heq] at hprod_sq
    have h5g : (5 : K45) * Polynomial.aeval theta45 g =
        η * (Polynomial.aeval theta45 h / (η * γ)) ^ 2 := by
      field_simp [hη_ne, hγ_ne]
      linear_combination hprod_sq
    rcases hclear g hg_deg hg_den with ⟨C, D, hCD_eval, hD_nz, hC_mod⟩
    have hC_nz : φ r₀ C ≠ 0 := by
      rw [hC_mod r₀]
      exact mul_ne_zero (hD_nz r₀) hgr₀
    rw [← hCD_eval] at h5g
    exact hodd r₀ C D (Polynomial.aeval theta45 h / (η * γ)) hC_nz (hD_nz r₀) h5g
  · have haev := congrArg (Polynomial.aeval theta45) ha_eq
    simp only [map_mul, map_pow, Polynomial.aeval_C, eq_ratCast] at haev
    have hcK_ne : (c : K45) ≠ 0 := by
      intro h0
      exact hc_ne (Rat.cast_injective (α := K45) (by simpa using h0))
    have hc2_g : (c : K45) ^ 2 * Polynomial.aeval theta45 g = η * γ ^ 2 := by
      rw [← heq]
      push_cast at haev ⊢
      exact haev.symm
    have hg_eq : Polynomial.aeval theta45 g = η * ((c : K45)⁻¹ * γ) ^ 2 := by
      field_simp [hcK_ne]
      linear_combination hc2_g
    rcases hclear g (by omega) hg_den with ⟨C, D, hCD_eval, hD_nz, hC_mod⟩
    rw [← hCD_eval] at hg_eq
    let S : Finset (ZMod 5) := Finset.univ.filter (fun r : ZMod 5 => IsSquare (φ r η₀))
    have hS_cond : ∀ r : ZMod 5,
        let v := ∑ i ∈ Finset.range 4,
          ((g.coeff i).num : ZMod 5) * ((g.coeff i).den : ZMod 5) ^ 3 * r ^ i
        v ≠ 0 → (r ∈ S ↔ IsSquare v) := by
      intro r v hv_ne
      have hC_nz : φ r C ≠ 0 := by
        rw [hC_mod r]
        exact mul_ne_zero (hD_nz r) hv_ne
      have hev := heven r C D ((c : K45)⁻¹ * γ) hC_nz (hD_nz r) hg_eq
      have hCD_mul : φ r C * φ r D = v * (φ r D) ^ 2 := by
        rw [hC_mod r]
        change φ r D * v * φ r D = v * φ r D ^ 2
        ring
      have hsq_eq : IsSquare (φ r C * φ r D) ↔ IsSquare v := by
        rw [hCD_mul]
        exact hzmod5_sq_mul v (φ r D) (hD_nz r)
      dsimp only [S]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact hev.symm.trans hsq_eq
    exact hS_excl S hS_cond hcard

end SingmastersConjecture
