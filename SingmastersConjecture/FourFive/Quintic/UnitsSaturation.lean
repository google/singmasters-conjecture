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

/-!
# Prime Saturation of `⟨-1, ε₁, ε₂⟩` in `𝒪_{K45}ˣ`

Proves `⟨-1, eps1_45, eps2_45⟩` is saturated at all primes dividing the index bound.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Proves `⟨-1, eps1_45, eps2_45⟩` is saturated at all primes dividing the index bound. -/
theorem quintic_units_prime_saturation [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_real : NumberField.InfinitePlace.nrRealPlaces K45 = 1)
    (h_cplx : NumberField.InfinitePlace.nrComplexPlaces K45 = 2)
    (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ)
    (hu₁ : ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45)
    (hu₂ : ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45) :
    (Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂})).index ≠ 0 ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ 47 →
      ¬ (ℓ ∣ (Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂})).index) :=
by
  set G : Subgroup (NumberField.RingOfIntegers K45)ˣ :=
    Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂})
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
  have hfQ_monic : (polyF45 ℚ).Monic := by
    rw [← hmapQ]
    exact hfZ_monic.map _
  have hdegQ : (polyF45 ℚ).natDegree = 5 := by
    rw [← hmapQ, Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdegZ]
  have hfQ_ne : polyF45 ℚ ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdegQ; omega
  have h_aevalQ : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
    change Polynomial.eval₂ (AdjoinRoot.of (polyF45 ℚ)) (AdjoinRoot.root (polyF45 ℚ)) (polyF45 ℚ) =
        0
    exact AdjoinRoot.eval₂_root (polyF45 ℚ)
  have h_aevalZ : Polynomial.aeval theta45 (polyF45 ℤ) = 0 := by
    have h1 : Polynomial.aeval theta45 (Polynomial.map (algebraMap ℤ ℚ) (polyF45 ℤ)) =
        Polynomial.aeval theta45 (polyF45 ℤ) :=
          Polynomial.aeval_map_algebraMap ℚ theta45 (polyF45 ℤ)
    rw [← h1]
    have hmap' : Polynomial.map (algebraMap ℤ ℚ) (polyF45 ℤ) = polyF45 ℚ := by
      simp [polyF45]
    rw [hmap', h_aevalQ]
  have h_int : IsIntegral ℤ theta45 := ⟨polyF45 ℤ, hfZ_monic, h_aevalZ⟩
  have h_mpQ : minpoly ℚ theta45 = polyF45 ℚ :=
    (minpoly.eq_of_irreducible_of_monic (Fact.out : Irreducible (polyF45 ℚ)) h_aevalQ
      hfQ_monic).symm
  have h_mpZ : minpoly ℤ theta45 = polyF45 ℤ := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h_int
    rw [h_mpQ] at h1
    have hmap' : Polynomial.map (algebraMap ℤ ℚ) (polyF45 ℤ) = polyF45 ℚ := by
      simp [polyF45]
    exact (Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective (hmap'.trans h1)).symm
  let e : NumberField.RingOfIntegers K45 ≃ₐ[ℤ] AdjoinRoot (minpoly ℤ theta45) :=
    (Subalgebra.equivOfEq (integralClosure ℤ K45) ZTheta45 h_ok).trans
      (minpoly.equivAdjoin h_int).symm
  have hθ_mem : theta45 ∈ integralClosure ℤ K45 := by
    rw [h_ok]
    exact Algebra.subset_adjoin (Set.mem_singleton theta45)
  let θO : NumberField.RingOfIntegers K45 := ⟨theta45, hθ_mem⟩
  have he_θ : e θO = AdjoinRoot.root (minpoly ℤ theta45) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    symm
    change ((minpoly.equivAdjoin h_int (AdjoinRoot.root (minpoly ℤ theta45)) : ZTheta45) : K45) =
        theta45
    have hcoe := congrFun (minpoly.coe_equivAdjoin h_int) (AdjoinRoot.root (minpoly ℤ theta45))
    rw [hcoe]
    have hcoe2 := congrFun (AdjoinRoot.Minpoly.coe_toAdjoin (R := ℤ) (x := theta45))
      (AdjoinRoot.root (minpoly ℤ theta45))
    rw [hcoe2, AdjoinRoot.liftAlgHom_root]
  have hu₁_eq : (u₁ : NumberField.RingOfIntegers K45) =
      θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 4 * θO - 3 := by
    apply Subtype.ext
    change ((u₁ : NumberField.RingOfIntegers K45) : K45) =
      ((θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 4 * θO - 3 : NumberField.RingOfIntegers K45) : K45)
    rw [hu₁]
    simp only [eps1_45, θO, map_sub, map_add, map_mul]
    rfl
  have hu₂_eq : (u₂ : NumberField.RingOfIntegers K45) =
      θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 5 * θO - 3 := by
    apply Subtype.ext
    change ((u₂ : NumberField.RingOfIntegers K45) : K45) =
      ((θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 5 * θO - 3 : NumberField.RingOfIntegers K45) : K45)
    rw [hu₂]
    simp only [eps2_45, θO, map_sub, map_add, map_mul]
    rfl
  have h_eval : ∀ (q : ℕ) (r : ℤ), (q : ℤ) ∣ r ^ 5 - 5 * r ^ 3 + 4 * r + 5 →
      ∃ φ : NumberField.RingOfIntegers K45 →+* ZMod q,
        φ (u₁ : NumberField.RingOfIntegers K45) =
          ((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3 : ℤ) : ZMod q) ∧
        φ (u₂ : NumberField.RingOfIntegers K45) =
          ((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3 : ℤ) : ZMod q) := by
    intro q r hdiv
    have hroot : Polynomial.eval₂ (Int.castRingHom (ZMod q)) (r : ZMod q) (minpoly ℤ theta45) =
        0 := by
      rw [h_mpZ, polyF45]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
      have h0 : ((r ^ 5 - 5 * r ^ 3 + 4 * r + 5 : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
      push_cast at h0
      exact h0
    let φ : NumberField.RingOfIntegers K45 →+* ZMod q :=
      (AdjoinRoot.lift (Int.castRingHom (ZMod q)) (r : ZMod q) hroot).comp e.toRingHom
    have hφθ : φ θO = (r : ZMod q) := by
      change AdjoinRoot.lift (Int.castRingHom (ZMod q)) (r : ZMod q) hroot (e θO) = (r : ZMod q)
      rw [he_θ, AdjoinRoot.lift_root]
    refine ⟨φ, ?_, ?_⟩
    · rw [hu₁_eq]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hφθ]
      push_cast; rfl
    · rw [hu₂_eq]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hφθ]
      push_cast; rfl
  have h2 : ∀ (y : (NumberField.RingOfIntegers K45)ˣ) (a₀ b₀ c₀ : ℕ),
      a₀ < 2 → b₀ < 2 → c₀ < 2 →
      y ^ 2 = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * u₁ ^ b₀ * u₂ ^ c₀ →
      a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 := by
    intro y a₀ b₀ c₀ ha₀ hb₀ hc₀ hy2
    have hrel2 : ∀ (q k : ℕ) (r : ℤ), q.Prime → 2 * k = q - 1 →
        (q : ℤ) ∣ r ^ 5 - 5 * r ^ 3 + 4 * r + 5 →
        ((-1 : ZMod q) ^ k) ^ a₀ *
          (((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3 : ℤ) : ZMod q) ^ k) ^ b₀ *
          (((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3 : ℤ) : ZMod q) ^ k) ^ c₀ = 1 := by
      intro q k r hq hk hfr
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨φ, hφ₁, hφ₂⟩ := h_eval q r hfr
      have hφy_ne : φ (y : NumberField.RingOfIntegers K45) ≠ 0 :=
        (y.isUnit.map φ).ne_zero
      have hval : (y : NumberField.RingOfIntegers K45) ^ 2 =
          (-1 : NumberField.RingOfIntegers K45) ^ a₀ *
          (u₁ : NumberField.RingOfIntegers K45) ^ b₀ *
          (u₂ : NumberField.RingOfIntegers K45) ^ c₀ := by
        have := congrArg Units.val hy2
        simpa [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg, Units.val_one] using this
      have hφ_eq := congrArg (fun z => (φ z) ^ k) hval
      simp only [map_pow, map_mul, map_neg, map_one, hφ₁, hφ₂] at hφ_eq
      rw [← pow_mul, hk, ZMod.pow_card_sub_one_eq_one hφy_ne] at hφ_eq
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm a₀ k, mul_comm b₀ k, mul_comm c₀ k,
        pow_mul, pow_mul, pow_mul] at hφ_eq
      exact hφ_eq.symm
    have hc0 : c₀ = 0 := by
      have h := hrel2 5 2 1 (by norm_num) (by norm_num) ⟨1, by norm_num⟩
      have h1 : ((-1 : ZMod 5) ^ 2) = 1 := by decide
      have h2' : (((1 ^ 4 + 2 * 1 ^ 3 - 2 * 1 ^ 2 - 4 * 1 - 3 : ℤ) : ZMod 5) ^ 2) = 1 := by decide
      have h3 : (((1 ^ 4 + 2 * 1 ^ 3 - 2 * 1 ^ 2 - 5 * 1 - 3 : ℤ) : ZMod 5) ^ 2) = 4 := by decide
      rw [h1, h2', h3, one_pow, one_pow, one_mul, one_mul] at h
      interval_cases c₀
      · rfl
      · exfalso; revert h; decide
    have hb0 : b₀ = 0 := by
      have h := hrel2 5 2 2 (by norm_num) (by norm_num) ⟨1, by norm_num⟩
      have h1 : ((-1 : ZMod 5) ^ 2) = 1 := by decide
      have h2' : (((2 ^ 4 + 2 * 2 ^ 3 - 2 * 2 ^ 2 - 4 * 2 - 3 : ℤ) : ZMod 5) ^ 2) = 4 := by decide
      rw [hc0, h1, h2', one_pow, pow_zero, one_mul, mul_one] at h
      interval_cases b₀
      · rfl
      · exfalso; revert h; decide
    have ha0 : a₀ = 0 := by
      have h := hrel2 11 5 7 (by norm_num) (by norm_num) ⟨1375, by norm_num⟩
      have h1 : ((-1 : ZMod 11) ^ 5) = 10 := by decide
      rw [hb0, hc0, h1, pow_zero, pow_zero, mul_one, mul_one] at h
      interval_cases a₀
      · rfl
      · exfalso; revert h; decide
    exact ⟨ha0, hb0, hc0⟩
  have h_lin : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) {y : (NumberField.RingOfIntegers K45)ˣ} {b₀ c₀ : ℕ}
      (hy : y ^ ℓ = u₁ ^ b₀ * u₂ ^ c₀)
      (q k s t : ℕ) (r : ℤ) (g : ZMod q)
      (hq : q.Prime) (hk : q - 1 = ℓ * k)
      (hfr : (q : ℤ) ∣ r ^ 5 - 5 * r ^ 3 + 4 * r + 5)
      (hg_ne : g ≠ 1) (hst : s = 1 ∨ t = 1)
      (hE1 : ((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3 : ℤ) : ZMod q) ^ k = g ^ s)
      (hE2 : ((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3 : ℤ) : ZMod q) ^ k = g ^ t),
      ℓ ∣ s * b₀ + t * c₀ := by
    intro ℓ hℓ y b₀ c₀ hy q k s t r g hq hk hfr hg_ne hst hE1 hE2
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨φ, hφ₁, hφ₂⟩ := h_eval q r hfr
    have hφy_ne : φ (y : NumberField.RingOfIntegers K45) ≠ 0 := (y.isUnit.map φ).ne_zero
    have hφ1_ne : φ (u₁ : NumberField.RingOfIntegers K45) ≠ 0 := (u₁.isUnit.map φ).ne_zero
    have hφ2_ne : φ (u₂ : NumberField.RingOfIntegers K45) ≠ 0 := (u₂.isUnit.map φ).ne_zero
    have hgl : g ^ ℓ = 1 := by
      rcases hst with rfl | rfl
      · rw [pow_one, ← hφ₁] at hE1
        rw [← hE1, ← pow_mul, mul_comm k ℓ, ← hk]
        exact ZMod.pow_card_sub_one_eq_one hφ1_ne
      · rw [pow_one, ← hφ₂] at hE2
        rw [← hE2, ← pow_mul, mul_comm k ℓ, ← hk]
        exact ZMod.pow_card_sub_one_eq_one hφ2_ne
    have hord : orderOf g = ℓ := by
      have hdvd : orderOf g ∣ ℓ := orderOf_dvd_of_pow_eq_one hgl
      have hne1 : orderOf g ≠ 1 := fun h1 => hg_ne (orderOf_eq_one_iff.mp h1)
      exact (hℓ.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
    have hval : (y : NumberField.RingOfIntegers K45) ^ ℓ =
        (u₁ : NumberField.RingOfIntegers K45) ^ b₀ *
        (u₂ : NumberField.RingOfIntegers K45) ^ c₀ := by
      have := congrArg Units.val hy
      simpa [Units.val_pow_eq_pow_val, Units.val_mul] using this
    have hpow1 : g ^ (s * b₀ + t * c₀) = 1 := by
      rw [pow_add, pow_mul, pow_mul, ← hE1, ← hE2, ← hφ₁, ← hφ₂,
        ← pow_mul, ← pow_mul, mul_comm k b₀, mul_comm k c₀, pow_mul, pow_mul, ← mul_pow,
        ← map_pow, ← map_pow, ← map_mul, ← hval, map_pow, ← pow_mul, ← hk]
      exact ZMod.pow_card_sub_one_eq_one hφy_ne
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hpow1
  have h_kill : ∀ {ℓ b₀ c₀ : ℕ} (hℓ : ℓ.Prime) (hb : b₀ < ℓ) (hc : c₀ < ℓ)
      (s₁ t₁ s₂ t₂ : ℕ)
      (hr₁ : ℓ ∣ s₁ * b₀ + t₁ * c₀) (hr₂ : ℓ ∣ s₂ * b₀ + t₂ * c₀)
      (hΔ : ¬ ((ℓ : ℤ) ∣ (s₁ : ℤ) * (t₂ : ℤ) - (s₂ : ℤ) * (t₁ : ℤ))),
      b₀ = 0 ∧ c₀ = 0 := by
    intro ℓ b₀ c₀ hℓ hb hc s₁ t₁ s₂ t₂ hr₁ hr₂ hΔ
    have hz₁ : (ℓ : ℤ) ∣ (s₁ : ℤ) * (b₀ : ℤ) + (t₁ : ℤ) * (c₀ : ℤ) := by exact_mod_cast hr₁
    have hz₂ : (ℓ : ℤ) ∣ (s₂ : ℤ) * (b₀ : ℤ) + (t₂ : ℤ) * (c₀ : ℤ) := by exact_mod_cast hr₂
    set Δ : ℤ := (s₁ : ℤ) * (t₂ : ℤ) - (s₂ : ℤ) * (t₁ : ℤ)
    have hdb : (ℓ : ℤ) ∣ Δ * (b₀ : ℤ) := by
      have hid : Δ * (b₀ : ℤ) = (t₂ : ℤ) * ((s₁ : ℤ) * (b₀ : ℤ) + (t₁ : ℤ) * (c₀ : ℤ)) -
          (t₁ : ℤ) * ((s₂ : ℤ) * (b₀ : ℤ) + (t₂ : ℤ) * (c₀ : ℤ)) := by simp only [Δ]; ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hz₁ _) (dvd_mul_of_dvd_right hz₂ _)
    have hdc : (ℓ : ℤ) ∣ Δ * (c₀ : ℤ) := by
      have hid : Δ * (c₀ : ℤ) = (s₁ : ℤ) * ((s₂ : ℤ) * (b₀ : ℤ) + (t₂ : ℤ) * (c₀ : ℤ)) -
          (s₂ : ℤ) * ((s₁ : ℤ) * (b₀ : ℤ) + (t₁ : ℤ) * (c₀ : ℤ)) := by simp only [Δ]; ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hz₂ _) (dvd_mul_of_dvd_right hz₁ _)
    have hlb : ℓ ∣ b₀ := Int.natCast_dvd_natCast.mp ((Int.Prime.dvd_mul' hℓ hdb).resolve_left hΔ)
    have hlc : ℓ ∣ c₀ := Int.natCast_dvd_natCast.mp ((Int.Prime.dvd_mul' hℓ hdc).resolve_left hΔ)
    exact ⟨Nat.eq_zero_of_dvd_of_lt hlb hb, Nat.eq_zero_of_dvd_of_lt hlc hc⟩
  have h_cert : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) {y : (NumberField.RingOfIntegers K45)ˣ} {b₀ c₀ : ℕ}
      (hb : b₀ < ℓ) (hc : c₀ < ℓ) (hy : y ^ ℓ = u₁ ^ b₀ * u₂ ^ c₀)
      (q₁ k₁ s₁ t₁ : ℕ) (r₁ : ℤ) (g₁ : ZMod q₁)
      (q₂ k₂ s₂ t₂ : ℕ) (r₂ : ℤ) (g₂ : ZMod q₂),
      q₁.Prime → q₁ - 1 = ℓ * k₁ → (q₁ : ℤ) ∣ r₁ ^ 5 - 5 * r₁ ^ 3 + 4 * r₁ + 5 →
      g₁ ≠ 1 → (s₁ = 1 ∨ t₁ = 1) →
      ((r₁ ^ 4 + 2 * r₁ ^ 3 - 2 * r₁ ^ 2 - 4 * r₁ - 3 : ℤ) : ZMod q₁) ^ k₁ = g₁ ^ s₁ →
      ((r₁ ^ 4 + 2 * r₁ ^ 3 - 2 * r₁ ^ 2 - 5 * r₁ - 3 : ℤ) : ZMod q₁) ^ k₁ = g₁ ^ t₁ →
      q₂.Prime → q₂ - 1 = ℓ * k₂ → (q₂ : ℤ) ∣ r₂ ^ 5 - 5 * r₂ ^ 3 + 4 * r₂ + 5 →
      g₂ ≠ 1 → (s₂ = 1 ∨ t₂ = 1) →
      ((r₂ ^ 4 + 2 * r₂ ^ 3 - 2 * r₂ ^ 2 - 4 * r₂ - 3 : ℤ) : ZMod q₂) ^ k₂ = g₂ ^ s₂ →
      ((r₂ ^ 4 + 2 * r₂ ^ 3 - 2 * r₂ ^ 2 - 5 * r₂ - 3 : ℤ) : ZMod q₂) ^ k₂ = g₂ ^ t₂ →
      ¬ ((ℓ : ℤ) ∣ (s₁ : ℤ) * (t₂ : ℤ) - (s₂ : ℤ) * (t₁ : ℤ)) →
      b₀ = 0 ∧ c₀ = 0 := by
    intro ℓ hℓ y b₀ c₀ hb hc hy q₁ k₁ s₁ t₁ r₁ g₁ q₂ k₂ s₂ t₂ r₂ g₂
      hq₁ hk₁ hfr₁ hg₁ hst₁ hE1₁ hE2₁ hq₂ hk₂ hfr₂ hg₂ hst₂ hE1₂ hE2₂ hΔ
    exact h_kill hℓ hb hc s₁ t₁ s₂ t₂
      (h_lin hℓ hy q₁ k₁ s₁ t₁ r₁ g₁ hq₁ hk₁ hfr₁ hg₁ hst₁ hE1₁ hE2₁)
      (h_lin hℓ hy q₂ k₂ s₂ t₂ r₂ g₂ hq₂ hk₂ hfr₂ hg₂ hst₂ hE1₂ hE2₂) hΔ
  have h_odd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≤ 47 →
      ∀ (y : (NumberField.RingOfIntegers K45)ˣ) (b₀ c₀ : ℕ),
        b₀ < ℓ → c₀ < ℓ → y ^ ℓ = u₁ ^ b₀ * u₂ ^ c₀ → b₀ = 0 ∧ c₀ = 0 := by
    intro ℓ hℓ hℓ2 hℓ47 y b₀ c₀ hb hc hy
    have hmem : ℓ ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ) := by
      have hcheck : ∀ n ≤ 47, n.Prime → n ≠ 2 →
          n ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ) := by
        decide
      exact hcheck ℓ hℓ47 hℓ hℓ2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl
    · exact h_cert hℓ hb hc hy 13 4 0 1 9 9 79 26 1 0 11 55
        (by norm_num) (by norm_num) ⟨4265,
          by norm_num⟩ (by decide) (Or.inr rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨1955,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 11 2 0 1 7 9 41 8 1 1 21 10
        (by norm_num) (by norm_num) ⟨1375,
          by norm_num⟩ (by decide) (Or.inr rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨98485,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 29 4 1 5 4 20 71 10 1 2 46 45
        (by norm_num) (by norm_num) ⟨25,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨2894035,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 23 2 1 9 8 6 23 2 1 1 11 13
        (by norm_num) (by norm_num) ⟨1315,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨6715,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 53 4 1 6 25 46 79 6 1 10 11 10
        (by norm_num) (by norm_num) ⟨182785,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨1955,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 103 6 0 1 44 81 103 6 1 11 64 72
        (by norm_num) (by norm_num) ⟨1596995,
          by norm_num⟩ (by decide) (Or.inr rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨10411955,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 191 10 1 3 78 52 191 10 1 15 91 36
        (by norm_num) (by norm_num) ⟨15103675,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨32652115,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 47 2 1 15 19 42 139 6 1 9 25 100
        (by norm_num) (by norm_num) ⟨51955,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨69695,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 929 32 1 19 153 379 929 32 1 18 422 830
        (by norm_num) (by norm_num) ⟨90229525,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨14405699365,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 373 12 1 28 87 342 683 22 1 1 461 571
        (by norm_num) (by norm_num) ⟨13353665,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨30484123015,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 223 6 1 22 185 15 593 16 1 36 340 92
        (by norm_num) (by norm_num) ⟨971606315,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨7661628805,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 83 2 1 33 73 63 1559 38 1 13 1421 802
        (by norm_num) (by norm_num) ⟨24953335,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨3716406397915,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 431 10 1 38 151 18 431 10 1 29 277 256
        (by norm_num) (by norm_num) ⟨182100955,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨3783495955,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
    · exact h_cert hℓ hb hc hy 659 14 1 29 302 80 941 20 1 24 916 339
        (by norm_num) (by norm_num) ⟨3811759495,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide)
        (by norm_num) (by norm_num) ⟨685306982665,
          by norm_num⟩ (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)
  have h_finrank : Module.finrank ℚ K45 = 5 := by
    let pb := AdjoinRoot.powerBasis hfQ_ne
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdegQ]
  have h_tors_pm : ∀ z ∈ NumberField.Units.torsion K45,
      z = (1 : (NumberField.RingOfIntegers K45)ˣ) ∨ z = -1 := by
    intro z hz
    have h_tord : NumberField.Units.torsionOrder K45 = 2 :=
      NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [h_finrank]; exact ⟨2, rfl⟩)
    rw [← NumberField.Units.rootsOfUnity_eq_torsion, h_tord, mem_rootsOfUnity] at hz
    have hval : (z : NumberField.RingOfIntegers K45) ^ 2 = 1 := by
      have := congrArg Units.val hz
      simpa using this
    rcases sq_eq_one_iff.mp hval with h1 | hm1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext hm1)
  have h_neg1_mem : (-1 : (NumberField.RingOfIntegers K45)ˣ) ∈ G :=
    Subgroup.subset_closure (by simp)
  have hu₁_mem : u₁ ∈ G := Subgroup.subset_closure (by simp)
  have hu₂_mem : u₂ ∈ G := Subgroup.subset_closure (by simp)
  have h_tors_mem_G : ∀ z ∈ NumberField.Units.torsion K45, z ∈ G := by
    intro z hz
    rcases h_tors_pm z hz with rfl | rfl
    · exact Subgroup.one_mem G
    · exact h_neg1_mem
  have h_fin_order : ∀ (z : (NumberField.RingOfIntegers K45)ˣ) (n : ℕ),
      n ≠ 0 → z ^ n = 1 → z ∈ NumberField.Units.torsion K45 := by
    intro z n hn hzn
    rw [NumberField.Units.mem_torsion]
    intro w
    have hnn : 0 ≤
        w ((algebraMap (NumberField.RingOfIntegers K45) K45) (z : NumberField.RingOfIntegers K45))
        :=
      AbsoluteValue.nonneg _ _
    have hpow : w ((algebraMap (NumberField.RingOfIntegers K45) K45) (z : NumberField.RingOfIntegers
        K45)) ^ n = 1 := by
      rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hzn, Units.val_one, map_one, map_one]
    exact (pow_eq_one_iff_of_nonneg hnn hn).mp hpow
  have h_indep : ∀ b c : ℤ, u₁ ^ b * u₂ ^ c ∈ NumberField.Units.torsion K45 → b = 0 ∧ c = 0 := by
    intro b c hbc
    by_contra hne
    have hbc_ne : b ≠ 0 ∨ c ≠ 0 := by tauto
    set g : ℕ := b.gcd c
    have hg_pos : 0 < g := Int.gcd_pos_iff.mpr hbc_ne
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_left (a := b) (b := c)
    obtain ⟨c', hc'⟩ := Int.gcd_dvd_right (a := b) (b := c)
    have hnot_even : ¬ ((2 : ℤ) ∣ b' ∧ (2 : ℤ) ∣ c') := by
      rintro ⟨⟨b'', hb''⟩, ⟨c'', hc''⟩⟩
      have hd1 : ((2 * g : ℕ) : ℤ) ∣ b := ⟨b'', by push_cast; rw [hb', hb'']; ring⟩
      have hd2 : ((2 * g : ℕ) : ℤ) ∣ c := ⟨c'', by push_cast; rw [hc', hc'']; ring⟩
      have hdg : 2 * g ∣ g := Int.dvd_gcd hd1 hd2
      have hle : 2 * g ≤ g := Nat.le_of_dvd hg_pos hdg
      omega
    let w : (NumberField.RingOfIntegers K45)ˣ := u₁ ^ b' * u₂ ^ c'
    have hw_pow : w ^ (2 * g) = 1 := by
      have hwg : w ^ g = u₁ ^ b * u₂ ^ c := by
        rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b' (g : ℤ),
          mul_comm c' (g : ℤ), ← hb', ← hc']
      rw [mul_comm 2 g, pow_mul, hwg]
      rcases h_tors_pm _ hbc with h1 | hm1
      · rw [h1, one_pow]
      · rw [hm1]; exact neg_one_sq
    have hw_tors : w ∈ NumberField.Units.torsion K45 := h_fin_order w (2 * g) (by omega) hw_pow
    obtain ⟨a₀, ha₀, hwa₀⟩ : ∃ a₀ : ℕ, a₀ < 2 ∧ w =
        (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ := by
      rcases h_tors_pm w hw_tors with h1 | hm1
      · exact ⟨0, by omega, by simp [h1]⟩
      · exact ⟨1, by omega, by simp [hm1]⟩
    let b₁ : ℤ := b' / 2
    let c₁ : ℤ := c' / 2
    let b₀ : ℕ := (b' % 2).toNat
    let c₀ : ℕ := (c' % 2).toNat
    have hb_mod_nn : 0 ≤ b' % 2 := Int.emod_nonneg b' (by norm_num)
    have hc_mod_nn : 0 ≤ c' % 2 := Int.emod_nonneg c' (by norm_num)
    have hb_mod_lt : b' % 2 < 2 := Int.emod_lt_of_pos b' (by norm_num)
    have hc_mod_lt : c' % 2 < 2 := Int.emod_lt_of_pos c' (by norm_num)
    have hb₀_cast : (b₀ : ℤ) = b' % 2 := Int.toNat_of_nonneg hb_mod_nn
    have hc₀_cast : (c₀ : ℤ) = c' % 2 := Int.toNat_of_nonneg hc_mod_nn
    have hb₀_lt : b₀ < 2 := by omega
    have hc₀_lt : c₀ < 2 := by omega
    have hb'_eq : b' = 2 * b₁ + (b₀ : ℤ) := by
      rw [hb₀_cast]; exact (Int.mul_ediv_add_emod b' 2).symm
    have hc'_eq : c' = 2 * c₁ + (c₀ : ℤ) := by
      rw [hc₀_cast]; exact (Int.mul_ediv_add_emod c' 2).symm
    have hbc₀_ne : b₀ ≠ 0 ∨ c₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hnot_even
      exact ⟨⟨b₁, by rw [hb'_eq, h0.1]; ring⟩, ⟨c₁, by rw [hc'_eq, h0.2]; ring⟩⟩
    let y : (NumberField.RingOfIntegers K45)ˣ := u₁ ^ (-b₁) * u₂ ^ (-c₁)
    have hy2 : y ^ 2 = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * u₁ ^ b₀ * u₂ ^ c₀ := by
      have hm1_sq : ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm a₀ 2, pow_mul, neg_one_sq, one_pow]
      have hu1_split : u₁ ^ b₀ = u₁ ^ b' * (u₁ ^ (-b₁)) ^ 2 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 1; omega
      have hu2_split : u₂ ^ c₀ = u₂ ^ c' * (u₂ ^ (-c₁)) ^ 2 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 1; omega
      calc y ^ 2 = 1 * ((u₁ ^ (-b₁)) ^ 2 * (u₂ ^ (-c₁)) ^ 2) := by
            simp only [y, mul_pow, one_mul]
        _ = ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀) ^ 2 *
              ((u₁ ^ (-b₁)) ^ 2 * (u₂ ^ (-c₁)) ^ 2) := by rw [hm1_sq]
        _ = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * w *
              ((u₁ ^ (-b₁)) ^ 2 * (u₂ ^ (-c₁)) ^ 2) := by rw [sq, hwa₀]
        _ = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * (u₁ ^ b' * (u₁ ^ (-b₁)) ^ 2) *
              (u₂ ^ c' * (u₂ ^ (-c₁)) ^ 2) := by simp only [w]; ac_rfl
        _ = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * u₁ ^ b₀ * u₂ ^ c₀ := by
            rw [← hu1_split, ← hu2_split]
    have ⟨_, hb0, hc0⟩ := h2 y a₀ b₀ c₀ ha₀ hb₀_lt hc₀_lt hy2
    rcases hbc₀_ne with h | h <;> contradiction
  have h_rk : NumberField.Units.rank K45 = 2 := by
    rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      h_real, h_cplx]
  let f₀ := NumberField.Units.fundSystem K45 ((0 : Fin 2).cast h_rk.symm)
  let f₁ := NumberField.Units.fundSystem K45 ((1 : Fin 2).cast h_rk.symm)
  have h_decomp : ∀ x : (NumberField.RingOfIntegers K45)ˣ,
      ∃ ζ ∈ NumberField.Units.torsion K45, ∃ n₀ n₁ : ℤ, x = ζ * f₀ ^ n₀ * f₁ ^ n₁ := by
    intro x
    obtain ⟨⟨⟨ζ, hζ⟩, ex⟩, hx_eq, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K45 x
    dsimp only at hx_eq
    have hprod : ∏ i : Fin (NumberField.Units.rank K45),
        NumberField.Units.fundSystem K45 i ^ ex i =
        f₀ ^ ex ((0 : Fin 2).cast h_rk.symm) * f₁ ^ ex ((1 : Fin 2).cast h_rk.symm) := by
      rw [← Equiv.prod_comp (finCongr h_rk.symm)]
      rw [Fin.prod_univ_two]
      rfl
    refine ⟨ζ, hζ, ex ((0 : Fin 2).cast h_rk.symm), ex ((1 : Fin 2).cast h_rk.symm), ?_⟩
    rw [hx_eq, hprod, mul_assoc]
  obtain ⟨ζ₁, hζ₁, m₁₁, m₁₂, hu₁_dec⟩ := h_decomp u₁
  obtain ⟨ζ₂, hζ₂, m₂₁, m₂₂, hu₂_dec⟩ := h_decomp u₂
  have h_comb : ∀ p q : ℤ,
      u₁ ^ p * u₂ ^ q =
        (ζ₁ ^ p * ζ₂ ^ q) * f₀ ^ (m₁₁ * p + m₂₁ * q) * f₁ ^ (m₁₂ * p + m₂₂ * q) := by
    intro p q
    rw [hu₁_dec, hu₂_dec, mul_zpow, mul_zpow, mul_zpow, mul_zpow,
      ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, zpow_add, zpow_add]
    ac_rfl
  set D : ℤ := m₁₁ * m₂₂ - m₁₂ * m₂₁
  have hD_ne : D ≠ 0 := by
    intro hD0
    by_cases hm11 : m₁₁ = 0
    · by_cases hm12 : m₁₂ = 0
      · have hmem : u₁ ^ (1 : ℤ) * u₂ ^ (0 : ℤ) ∈ NumberField.Units.torsion K45 := by
          rw [zpow_one, zpow_zero, mul_one, hu₁_dec, hm11, hm12, zpow_zero, zpow_zero, mul_one,
              mul_one]
          exact hζ₁
        have ⟨h1, _⟩ := h_indep 1 0 hmem
        omega
      · have hmem : u₁ ^ m₂₂ * u₂ ^ (-m₁₂) ∈ NumberField.Units.torsion K45 := by
          rw [h_comb]
          have he0 : m₁₁ * m₂₂ + m₂₁ * -m₁₂ = 0 := by simp only [D] at hD0; linarith
          have he1 : m₁₂ * m₂₂ + m₂₂ * -m₁₂ = 0 := by ring
          rw [he0, he1, zpow_zero, zpow_zero, mul_one, mul_one]
          exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hζ₁ _) (Subgroup.zpow_mem _ hζ₂ _)
        have ⟨_, h2⟩ := h_indep m₂₂ (-m₁₂) hmem
        omega
    · have hmem : u₁ ^ m₂₁ * u₂ ^ (-m₁₁) ∈ NumberField.Units.torsion K45 := by
        rw [h_comb]
        have he0 : m₁₁ * m₂₁ + m₂₁ * -m₁₁ = 0 := by ring
        have he1 : m₁₂ * m₂₁ + m₂₂ * -m₁₁ = 0 := by simp only [D] at hD0; linarith
        rw [he0, he1, zpow_zero, zpow_zero, mul_one, mul_one]
        exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hζ₁ _) (Subgroup.zpow_mem _ hζ₂ _)
      have ⟨_, h2⟩ := h_indep m₂₁ (-m₁₁) hmem
      omega
  have hf₀D_mem : f₀ ^ D ∈ G := by
    have hmul := h_comb m₂₂ (-m₁₂)
    have he0 : m₁₁ * m₂₂ + m₂₁ * -m₁₂ = D := by simp only [D]; ring
    have he1 : m₁₂ * m₂₂ + m₂₂ * -m₁₂ = 0 := by ring
    rw [he0, he1, zpow_zero, mul_one] at hmul
    have hfeq : f₀ ^ D = (ζ₁ ^ m₂₂ * ζ₂ ^ (-m₁₂))⁻¹ * (u₁ ^ m₂₂ * u₂ ^ (-m₁₂)) := by
      rw [hmul, inv_mul_cancel_left]
    rw [hfeq]
    exact Subgroup.mul_mem G
      (Subgroup.inv_mem G (Subgroup.mul_mem G
        (Subgroup.zpow_mem G (h_tors_mem_G ζ₁ hζ₁) _)
        (Subgroup.zpow_mem G (h_tors_mem_G ζ₂ hζ₂) _)))
      (Subgroup.mul_mem G (Subgroup.zpow_mem G hu₁_mem _) (Subgroup.zpow_mem G hu₂_mem _))
  have hf₁D_mem : f₁ ^ D ∈ G := by
    have hmul := h_comb (-m₂₁) m₁₁
    have he0 : m₁₁ * -m₂₁ + m₂₁ * m₁₁ = 0 := by ring
    have he1 : m₁₂ * -m₂₁ + m₂₂ * m₁₁ = D := by simp only [D]; ring
    rw [he0, he1, zpow_zero, mul_one] at hmul
    have hfeq : f₁ ^ D = (ζ₁ ^ (-m₂₁) * ζ₂ ^ m₁₁)⁻¹ * (u₁ ^ (-m₂₁) * u₂ ^ m₁₁) := by
      rw [hmul, inv_mul_cancel_left]
    rw [hfeq]
    exact Subgroup.mul_mem G
      (Subgroup.inv_mem G (Subgroup.mul_mem G
        (Subgroup.zpow_mem G (h_tors_mem_G ζ₁ hζ₁) _)
        (Subgroup.zpow_mem G (h_tors_mem_G ζ₂ hζ₂) _)))
      (Subgroup.mul_mem G (Subgroup.zpow_mem G hu₁_mem _) (Subgroup.zpow_mem G hu₂_mem _))
  set d : ℕ := D.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hD_ne
  have hd_zpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have hf₀d_mem : f₀ ^ (d : ℤ) ∈ G := by
    rcases le_or_gt 0 D with hnn | hneg
    · rw [show (d : ℤ) = D from Int.natAbs_of_nonneg hnn]; exact hf₀D_mem
    · rw [show (d : ℤ) = -D from Int.ofNat_natAbs_of_nonpos hneg.le, zpow_neg]
      exact Subgroup.inv_mem G hf₀D_mem
  have hf₁d_mem : f₁ ^ (d : ℤ) ∈ G := by
    rcases le_or_gt 0 D with hnn | hneg
    · rw [show (d : ℤ) = D from Int.natAbs_of_nonneg hnn]; exact hf₁D_mem
    · rw [show (d : ℤ) = -D from Int.ofNat_natAbs_of_nonpos hneg.le, zpow_neg]
      exact Subgroup.inv_mem G hf₁D_mem
  let Φ : Fin d × Fin d → (NumberField.RingOfIntegers K45)ˣ ⧸ G :=
    fun p => QuotientGroup.mk (f₀ ^ (p.1.val : ℤ) * f₁ ^ (p.2.val : ℤ))
  have hΦ_surj : Function.Surjective Φ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨ζ, hζ, n₀, n₁, hx_eq⟩ := h_decomp x
    let q₀ : ℤ := n₀ / (d : ℤ)
    let q₁ : ℤ := n₁ / (d : ℤ)
    let r₀ : ℕ := (n₀ % (d : ℤ)).toNat
    let r₁ : ℕ := (n₁ % (d : ℤ)).toNat
    have hr₀_nn : 0 ≤ n₀ % (d : ℤ) := Int.emod_nonneg n₀ hd_zpos.ne'
    have hr₁_nn : 0 ≤ n₁ % (d : ℤ) := Int.emod_nonneg n₁ hd_zpos.ne'
    have hr₀_ltz : n₀ % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos n₀ hd_zpos
    have hr₁_ltz : n₁ % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos n₁ hd_zpos
    have hr₀_cast : (r₀ : ℤ) = n₀ % (d : ℤ) := Int.toNat_of_nonneg hr₀_nn
    have hr₁_cast : (r₁ : ℤ) = n₁ % (d : ℤ) := Int.toNat_of_nonneg hr₁_nn
    have hr₀_lt : r₀ < d := by omega
    have hr₁_lt : r₁ < d := by omega
    have hn₀_eq : n₀ = (d : ℤ) * q₀ + (r₀ : ℤ) := by
      rw [hr₀_cast]; exact (Int.mul_ediv_add_emod n₀ (d : ℤ)).symm
    have hn₁_eq : n₁ = (d : ℤ) * q₁ + (r₁ : ℤ) := by
      rw [hr₁_cast]; exact (Int.mul_ediv_add_emod n₁ (d : ℤ)).symm
    refine ⟨(⟨r₀, hr₀_lt⟩, ⟨r₁, hr₁_lt⟩), ?_⟩
    simp only [Φ]
    rw [QuotientGroup.eq]
    have hdiff : (f₀ ^ (r₀ : ℤ) * f₁ ^ (r₁ : ℤ))⁻¹ * x =
        ζ * (f₀ ^ (d : ℤ)) ^ q₀ * (f₁ ^ (d : ℤ)) ^ q₁ := by
      rw [hx_eq, hn₀_eq, hn₁_eq, zpow_add, zpow_add, zpow_mul, zpow_mul, mul_inv]
      have h0 : (f₀ ^ (r₀ : ℤ))⁻¹ * f₀ ^ (r₀ : ℤ) = 1 := inv_mul_cancel _
      have h1 : (f₁ ^ (r₁ : ℤ))⁻¹ * f₁ ^ (r₁ : ℤ) = 1 := inv_mul_cancel _
      calc (f₀ ^ (r₀ : ℤ))⁻¹ * (f₁ ^ (r₁ : ℤ))⁻¹ *
            (ζ * ((f₀ ^ (d : ℤ)) ^ q₀ * f₀ ^ (r₀ : ℤ)) * ((f₁ ^ (d : ℤ)) ^ q₁ * f₁ ^ (r₁ : ℤ)))
          = ζ * (f₀ ^ (d : ℤ)) ^ q₀ * (f₁ ^ (d : ℤ)) ^ q₁ *
              ((f₀ ^ (r₀ : ℤ))⁻¹ * f₀ ^ (r₀ : ℤ)) * ((f₁ ^ (r₁ : ℤ))⁻¹ * f₁ ^ (r₁ : ℤ)) := by ac_rfl
        _ = ζ * (f₀ ^ (d : ℤ)) ^ q₀ * (f₁ ^ (d : ℤ)) ^ q₁ := by rw [h0, h1, mul_one, mul_one]
    rw [hdiff]
    exact Subgroup.mul_mem G
      (Subgroup.mul_mem G (h_tors_mem_G ζ hζ) (Subgroup.zpow_mem G hf₀d_mem q₀))
      (Subgroup.zpow_mem G hf₁d_mem q₁)
  have : Finite ((NumberField.RingOfIntegers K45)ˣ ⧸ G) := Finite.of_surjective Φ hΦ_surj
  have hG_idx_ne : G.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h_closure_rep : ∀ g ∈ G, ∃ a b c : ℤ,
      g = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b * u₂ ^ c := by
    intro g hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, by simp⟩
    · rintro x y _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
      refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
      rw [zpow_add, zpow_add, zpow_add]
      ac_rfl
    · rintro x _ ⟨a, b, c, rfl⟩
      refine ⟨-a, -b, -c, ?_⟩
      rw [zpow_neg, zpow_neg, zpow_neg, mul_inv, mul_inv]
  refine ⟨hG_idx_ne, ?_⟩
  intro ℓ hℓ hℓ47 h_dvd
  let _ : Fintype ((NumberField.RingOfIntegers K45)ˣ ⧸ G) := Fintype.ofFinite _
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hcard : G.index = Fintype.card ((NumberField.RingOfIntegers K45)ˣ ⧸ G) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hcard] at h_dvd
  obtain ⟨xbar, hxbar_ord⟩ := exists_prime_orderOf_dvd_card ℓ h_dvd
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective xbar
  have hx_not_mem : x ∉ G := by
    intro hxG
    have h1 : (QuotientGroup.mk x : (NumberField.RingOfIntegers K45)ˣ ⧸ G) = 1 :=
      (QuotientGroup.eq_one_iff x).mpr hxG
    rw [h1, orderOf_one] at hxbar_ord
    exact hℓ.ne_one hxbar_ord.symm
  have hxl_mem : x ^ ℓ ∈ G := by
    have hpow1 : (QuotientGroup.mk x : (NumberField.RingOfIntegers K45)ˣ ⧸ G) ^ ℓ = 1 := by
      rw [← hxbar_ord, pow_orderOf_eq_one]
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow1
    exact hpow1
  obtain ⟨a, b, c, hxl_eq⟩ := h_closure_rep (x ^ ℓ) hxl_mem
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    let a₁ : ℤ := a / 2; let b₁ : ℤ := b / 2; let c₁ : ℤ := c / 2
    let a₀ : ℕ := (a % 2).toNat; let b₀ : ℕ := (b % 2).toNat; let c₀ : ℕ := (c % 2).toNat
    have ha_nn : 0 ≤ a % 2 := Int.emod_nonneg a (by norm_num)
    have hb_nn : 0 ≤ b % 2 := Int.emod_nonneg b (by norm_num)
    have hc_nn : 0 ≤ c % 2 := Int.emod_nonneg c (by norm_num)
    have ha_lt : a % 2 < 2 := Int.emod_lt_of_pos a (by norm_num)
    have hb_lt : b % 2 < 2 := Int.emod_lt_of_pos b (by norm_num)
    have hc_lt : c % 2 < 2 := Int.emod_lt_of_pos c (by norm_num)
    have ha₀_cast : (a₀ : ℤ) = a % 2 := Int.toNat_of_nonneg ha_nn
    have hb₀_cast : (b₀ : ℤ) = b % 2 := Int.toNat_of_nonneg hb_nn
    have hc₀_cast : (c₀ : ℤ) = c % 2 := Int.toNat_of_nonneg hc_nn
    have ha_eq : a = 2 * a₁ + (a₀ : ℤ) := by rw [ha₀_cast]; exact (Int.mul_ediv_add_emod a 2).symm
    have hb_eq : b = 2 * b₁ + (b₀ : ℤ) := by rw [hb₀_cast]; exact (Int.mul_ediv_add_emod b 2).symm
    have hc_eq : c = 2 * c₁ + (c₀ : ℤ) := by rw [hc₀_cast]; exact (Int.mul_ediv_add_emod c 2).symm
    let y : (NumberField.RingOfIntegers K45)ˣ :=
      x * (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁) * u₁ ^ (-b₁) * u₂ ^ (-c₁)
    have hy2 : y ^ 2 = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * u₁ ^ b₀ * u₂ ^ c₀ := by
      simp only [y, mul_pow, hxl_eq]
      have ha' : (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a *
          ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁)) ^ 2 =
          (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1; omega
      have hb' : u₁ ^ b * (u₁ ^ (-b₁)) ^ 2 = u₁ ^ b₀ := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1; omega
      have hc' : u₂ ^ c * (u₂ ^ (-c₁)) ^ 2 = u₂ ^ c₀ := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1; omega
      calc (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b * u₂ ^ c *
            ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁)) ^ 2 *
            (u₁ ^ (-b₁)) ^ 2 * (u₂ ^ (-c₁)) ^ 2
          = ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a *
              ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁)) ^ 2) *
            (u₁ ^ b * (u₁ ^ (-b₁)) ^ 2) * (u₂ ^ c * (u₂ ^ (-c₁)) ^ 2) := by ac_rfl
        _ = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * u₁ ^ b₀ * u₂ ^ c₀ := by
            rw [ha', hb', hc']
    have ⟨ha0, hb0, hc0⟩ := h2 y a₀ b₀ c₀ (by omega) (by omega) (by omega) hy2
    rw [ha0, hb0, hc0, pow_zero, pow_zero, pow_zero, mul_one, mul_one] at hy2
    have hy_mem : y ∈ G := h_tors_mem_G y (h_fin_order y 2 (by norm_num) hy2)
    have hx_eq : x = y * (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₁ * u₁ ^ b₁ * u₂ ^ c₁ := by
      simp only [y]
      have h1 : (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁) *
          (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₁ = 1 := by rw [← zpow_add]; simp
      have h2' : u₁ ^ (-b₁) * u₁ ^ b₁ = 1 := by rw [← zpow_add]; simp
      have h3 : u₂ ^ (-c₁) * u₂ ^ c₁ = 1 := by rw [← zpow_add]; simp
      calc x = x * 1 * 1 * 1 := by simp
        _ = x * ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁) *
              (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₁) *
            (u₁ ^ (-b₁) * u₁ ^ b₁) * (u₂ ^ (-c₁) * u₂ ^ c₁) := by rw [h1, h2', h3]
        _ = x * (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁) * u₁ ^ (-b₁) * u₂ ^ (-c₁) *
              (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₁ * u₁ ^ b₁ * u₂ ^ c₁ := by ac_rfl
    apply hx_not_mem
    rw [hx_eq]
    exact Subgroup.mul_mem G
      (Subgroup.mul_mem G
        (Subgroup.mul_mem G hy_mem (Subgroup.zpow_mem G h_neg1_mem a₁))
        (Subgroup.zpow_mem G hu₁_mem b₁))
      (Subgroup.zpow_mem G hu₂_mem c₁)
  · have hℓ_odd : Odd ℓ := hℓ.odd_of_ne_two hℓ2
    have hℓ_zpos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
    have hm1_pow : (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ ℓ = -1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      exact hℓ_odd.neg_one_pow
    have hm1a_pow : ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a) ^ ℓ =
        (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm a (ℓ : ℤ), zpow_mul, zpow_natCast, hm1_pow]
    let b₁ : ℤ := b / (ℓ : ℤ); let c₁ : ℤ := c / (ℓ : ℤ)
    let b₀ : ℕ := (b % (ℓ : ℤ)).toNat; let c₀ : ℕ := (c % (ℓ : ℤ)).toNat
    have hb_nn : 0 ≤ b % (ℓ : ℤ) := Int.emod_nonneg b hℓ_zpos.ne'
    have hc_nn : 0 ≤ c % (ℓ : ℤ) := Int.emod_nonneg c hℓ_zpos.ne'
    have hb_lt : b % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos b hℓ_zpos
    have hc_lt : c % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos c hℓ_zpos
    have hb₀_cast : (b₀ : ℤ) = b % (ℓ : ℤ) := Int.toNat_of_nonneg hb_nn
    have hc₀_cast : (c₀ : ℤ) = c % (ℓ : ℤ) := Int.toNat_of_nonneg hc_nn
    have hb_eq : b = (ℓ : ℤ) * b₁ + (b₀ : ℤ) := by
      rw [hb₀_cast]; exact (Int.mul_ediv_add_emod b (ℓ : ℤ)).symm
    have hc_eq : c = (ℓ : ℤ) * c₁ + (c₀ : ℤ) := by
      rw [hc₀_cast]; exact (Int.mul_ediv_add_emod c (ℓ : ℤ)).symm
    let y : (NumberField.RingOfIntegers K45)ˣ :=
      x * ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹ * u₁ ^ (-b₁) * u₂ ^ (-c₁)
    have hyl : y ^ ℓ = u₁ ^ b₀ * u₂ ^ c₀ := by
      simp only [y, mul_pow, inv_pow, hxl_eq, hm1a_pow]
      have ha' : (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a *
          ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹ = 1 := mul_inv_cancel _
      have hb' : u₁ ^ b * (u₁ ^ (-b₁)) ^ ℓ = u₁ ^ b₀ := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 1; linarith
      have hc' : u₂ ^ c * (u₂ ^ (-c₁)) ^ ℓ = u₂ ^ c₀ := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 1; linarith
      calc (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b * u₂ ^ c *
            ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹ *
            (u₁ ^ (-b₁)) ^ ℓ * (u₂ ^ (-c₁)) ^ ℓ
          = ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a *
              ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹) *
            (u₁ ^ b * (u₁ ^ (-b₁)) ^ ℓ) * (u₂ ^ c * (u₂ ^ (-c₁)) ^ ℓ) := by ac_rfl
        _ = u₁ ^ b₀ * u₂ ^ c₀ := by rw [ha', hb', hc', one_mul]
    have ⟨hb0, hc0⟩ := h_odd ℓ hℓ hℓ2 hℓ47 y b₀ c₀ (by omega) (by omega) hyl
    rw [hb0, hc0, pow_zero, pow_zero, mul_one] at hyl
    have hy_mem : y ∈ G := h_tors_mem_G y (h_fin_order y ℓ hℓ.ne_zero hyl)
    have hx_eq : x = y * (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b₁ * u₂ ^ c₁ := by
      simp only [y]
      have h1 : ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹ *
          (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a = 1 := inv_mul_cancel _
      have h2' : u₁ ^ (-b₁) * u₁ ^ b₁ = 1 := by rw [← zpow_add]; simp
      have h3 : u₂ ^ (-c₁) * u₂ ^ c₁ = 1 := by rw [← zpow_add]; simp
      calc x = x * 1 * 1 * 1 := by simp
        _ = x * (((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹ *
              (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a) *
            (u₁ ^ (-b₁) * u₁ ^ b₁) * (u₂ ^ (-c₁) * u₂ ^ c₁) := by rw [h1, h2', h3]
        _ = x * ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹ * u₁ ^ (-b₁) * u₂ ^ (-c₁) *
              (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b₁ * u₂ ^ c₁ := by ac_rfl
    apply hx_not_mem
    rw [hx_eq]
    exact Subgroup.mul_mem G
      (Subgroup.mul_mem G
        (Subgroup.mul_mem G hy_mem (Subgroup.zpow_mem G h_neg1_mem a))
        (Subgroup.zpow_mem G hu₁_mem b₁))
      (Subgroup.zpow_mem G hu₂_mem c₁)

end SingmastersConjecture
