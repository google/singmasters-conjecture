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
public import SingmastersConjecture.FourFive.Quintic.Signature

/-!
# Prime Saturation of `⟨-1, ε₁, ε₂⟩` in `𝒪_{K45}ˣ`

Proves `⟨-1, eps1_45, eps2_45⟩` is saturated at all primes dividing the index bound.
-/

@[expose] public section

namespace SingmastersConjecture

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
  let θO : NumberField.RingOfIntegers K45 :=
    ⟨theta45, h_ok ▸ Algebra.subset_adjoin (Set.mem_singleton theta45)⟩
  have hu₁_eq : (u₁ : NumberField.RingOfIntegers K45) =
      θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 4 * θO - 3 := Subtype.ext (by
    change ((u₁ : NumberField.RingOfIntegers K45) : K45) = _
    rw [hu₁]; simp only [eps1_45, θO]; rfl)
  have hu₂_eq : (u₂ : NumberField.RingOfIntegers K45) =
      θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 5 * θO - 3 := Subtype.ext (by
    change ((u₂ : NumberField.RingOfIntegers K45) : K45) = _
    rw [hu₂]; simp only [eps2_45, θO]; rfl)
  have h_eval : ∀ (q : ℕ) (r : ℤ), (q : ℤ) ∣ r ^ 5 - 5 * r ^ 3 + 4 * r + 5 →
      ∃ φ : NumberField.RingOfIntegers K45 →+* ZMod q,
        φ (u₁ : NumberField.RingOfIntegers K45) =
          ((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3 : ℤ) : ZMod q) ∧
        φ (u₂ : NumberField.RingOfIntegers K45) =
          ((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3 : ℤ) : ZMod q) := fun q r hfr => by
    obtain ⟨φ, hφθ, _⟩ := QuinticAux.eval_zmod_K45 h_ok q r hfr
    change φ θO = (r : ZMod q) at hφθ
    refine ⟨φ, ?_, ?_⟩
    · rw [hu₁_eq]; simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hφθ]; push_cast; rfl
    · rw [hu₂_eq]; simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hφθ]; push_cast; rfl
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
      have hφy_ne : φ (y : NumberField.RingOfIntegers K45) ≠ 0 := (y.isUnit.map φ).ne_zero
      have hval : (y : NumberField.RingOfIntegers K45) ^ 2 =
          (-1 : NumberField.RingOfIntegers K45) ^ a₀ *
          (u₁ : NumberField.RingOfIntegers K45) ^ b₀ *
          (u₂ : NumberField.RingOfIntegers K45) ^ c₀ := by
        simpa [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg, Units.val_one] using
          congrArg Units.val hy2
      have hφ_eq := congrArg (fun z => (φ z) ^ k) hval
      simp only [map_pow, map_mul, map_neg, map_one, hφ₁, hφ₂] at hφ_eq
      rw [← pow_mul, hk, ZMod.pow_card_sub_one_eq_one hφy_ne] at hφ_eq
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a₀ k, mul_comm b₀ k,
        mul_comm c₀ k, pow_mul, pow_mul, pow_mul] at hφ_eq
      exact hφ_eq.symm
    have hc0 : c₀ = 0 := by
      have h := hrel2 5 2 1 (by norm_num) (by norm_num) ⟨1, by norm_num⟩
      rw [show ((-1 : ZMod 5) ^ 2) = 1 from by decide,
        show (((1 ^ 4 + 2 * 1 ^ 3 - 2 * 1 ^ 2 - 4 * 1 - 3 : ℤ) : ZMod 5) ^ 2) = 1 from by
          decide, one_pow, one_pow, one_mul, one_mul] at h
      interval_cases c₀
      · rfl
      · exact absurd h (by decide)
    have hb0 : b₀ = 0 := by
      have h := hrel2 5 2 2 (by norm_num) (by norm_num) ⟨1, by norm_num⟩
      rw [hc0, show ((-1 : ZMod 5) ^ 2) = 1 from by decide, one_pow, pow_zero, one_mul,
        mul_one] at h
      interval_cases b₀
      · rfl
      · exact absurd h (by decide)
    have ha0 : a₀ = 0 := by
      have h := hrel2 11 5 7 (by norm_num) (by norm_num) ⟨1375, by norm_num⟩
      rw [hb0, hc0, pow_zero, pow_zero, mul_one, mul_one] at h
      interval_cases a₀
      · rfl
      · exact absurd h (by decide)
    exact ⟨ha0, hb0, hc0⟩
  have h_lin : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) {y : (NumberField.RingOfIntegers K45)ˣ} {b₀ c₀ : ℕ}
      (hy : y ^ ℓ = u₁ ^ b₀ * u₂ ^ c₀) (q k s t : ℕ) (r : ℤ) (g : ZMod q)
      (hq : q.Prime) (hk : q - 1 = ℓ * k) (hfr : (q : ℤ) ∣ r ^ 5 - 5 * r ^ 3 + 4 * r + 5)
      (hg_ne : g ≠ 1) (hst : s = 1 ∨ t = 1)
      (hE1 : ((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3 : ℤ) : ZMod q) ^ k = g ^ s)
      (hE2 : ((r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3 : ℤ) : ZMod q) ^ k = g ^ t),
      ℓ ∣ s * b₀ + t * c₀ := by
    intro ℓ hℓ y b₀ c₀ hy q k s t r g hq hk hfr hg_ne hst hE1 hE2
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨φ, hφ₁, hφ₂⟩ := h_eval q r hfr
    have hgl : g ^ ℓ = 1 := by
      rcases hst with rfl | rfl
      · rw [pow_one, ← hφ₁] at hE1; rw [← hE1, ← pow_mul, mul_comm k ℓ, ← hk]
        exact ZMod.pow_card_sub_one_eq_one (u₁.isUnit.map φ).ne_zero
      · rw [pow_one, ← hφ₂] at hE2; rw [← hE2, ← pow_mul, mul_comm k ℓ, ← hk]
        exact ZMod.pow_card_sub_one_eq_one (u₂.isUnit.map φ).ne_zero
    have hord : orderOf g = ℓ :=
      (hℓ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hgl)).resolve_left
        fun h1 => hg_ne (orderOf_eq_one_iff.mp h1)
    have hval : (y : NumberField.RingOfIntegers K45) ^ ℓ =
        (u₁ : NumberField.RingOfIntegers K45) ^ b₀ *
        (u₂ : NumberField.RingOfIntegers K45) ^ c₀ := by
      simpa [Units.val_pow_eq_pow_val, Units.val_mul] using congrArg Units.val hy
    have hpow1 : g ^ (s * b₀ + t * c₀) = 1 := by
      rw [pow_add, pow_mul, pow_mul, ← hE1, ← hE2, ← hφ₁, ← hφ₂, ← pow_mul, ← pow_mul,
        mul_comm k b₀, mul_comm k c₀, pow_mul, pow_mul, ← mul_pow, ← map_pow, ← map_pow,
        ← map_mul, ← hval, map_pow, ← pow_mul, ← hk]
      exact ZMod.pow_card_sub_one_eq_one (y.isUnit.map φ).ne_zero
    exact hord ▸ orderOf_dvd_of_pow_eq_one hpow1
  have h_cert : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) {y : (NumberField.RingOfIntegers K45)ˣ} {b₀ c₀ : ℕ}
      (hb : b₀ < ℓ) (hc : c₀ < ℓ) (hy : y ^ ℓ = u₁ ^ b₀ * u₂ ^ c₀)
      (q₁ k₁ s₁ t₁ : ℕ) (r₁ : ℤ) (g₁ : ZMod q₁)
      (q₂ k₂ s₂ t₂ : ℕ) (r₂ : ℤ) (g₂ : ZMod q₂),
      (q₁.Prime ∧ q₁ - 1 = ℓ * k₁ ∧ (r₁ ^ 5 - 5 * r₁ ^ 3 + 4 * r₁ + 5) % q₁ = 0 ∧
        (s₁ = 1 ∨ t₁ = 1) ∧ q₂.Prime ∧ q₂ - 1 = ℓ * k₂ ∧
        (r₂ ^ 5 - 5 * r₂ ^ 3 + 4 * r₂ + 5) % q₂ = 0 ∧ (s₂ = 1 ∨ t₂ = 1)) →
      (g₁ ≠ 1 ∧
        ((r₁ ^ 4 + 2 * r₁ ^ 3 - 2 * r₁ ^ 2 - 4 * r₁ - 3 : ℤ) : ZMod q₁) ^ k₁ = g₁ ^ s₁ ∧
        ((r₁ ^ 4 + 2 * r₁ ^ 3 - 2 * r₁ ^ 2 - 5 * r₁ - 3 : ℤ) : ZMod q₁) ^ k₁ = g₁ ^ t₁ ∧
        g₂ ≠ 1 ∧
        ((r₂ ^ 4 + 2 * r₂ ^ 3 - 2 * r₂ ^ 2 - 4 * r₂ - 3 : ℤ) : ZMod q₂) ^ k₂ = g₂ ^ s₂ ∧
        ((r₂ ^ 4 + 2 * r₂ ^ 3 - 2 * r₂ ^ 2 - 5 * r₂ - 3 : ℤ) : ZMod q₂) ^ k₂ = g₂ ^ t₂ ∧
        ¬ ((ℓ : ℤ) ∣ (s₁ : ℤ) * (t₂ : ℤ) - (s₂ : ℤ) * (t₁ : ℤ))) →
      b₀ = 0 ∧ c₀ = 0 := by
    intro ℓ hℓ y b₀ c₀ hb hc hy q₁ k₁ s₁ t₁ r₁ g₁ q₂ k₂ s₂ t₂ r₂ g₂
      ⟨hq₁, hk₁, hfr₁, hst₁, hq₂, hk₂, hfr₂, hst₂⟩ ⟨hg₁, hE1₁, hE2₁, hg₂, hE1₂, hE2₂, hΔ⟩
    have hz₁ : (ℓ : ℤ) ∣ (s₁ : ℤ) * b₀ + (t₁ : ℤ) * c₀ := by
      exact_mod_cast h_lin hℓ hy q₁ k₁ s₁ t₁ r₁ g₁ hq₁ hk₁
        (Int.dvd_of_emod_eq_zero hfr₁) hg₁ hst₁ hE1₁ hE2₁
    have hz₂ : (ℓ : ℤ) ∣ (s₂ : ℤ) * b₀ + (t₂ : ℤ) * c₀ := by
      exact_mod_cast h_lin hℓ hy q₂ k₂ s₂ t₂ r₂ g₂ hq₂ hk₂
        (Int.dvd_of_emod_eq_zero hfr₂) hg₂ hst₂ hE1₂ hE2₂
    set Δ : ℤ := (s₁ : ℤ) * t₂ - s₂ * t₁
    have hdb : (ℓ : ℤ) ∣ Δ * b₀ := by
      rw [show Δ * b₀ = t₂ * (s₁ * b₀ + t₁ * c₀) - t₁ * (s₂ * b₀ + t₂ * c₀) by simp only [Δ]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hz₁ _) (dvd_mul_of_dvd_right hz₂ _)
    have hdc : (ℓ : ℤ) ∣ Δ * c₀ := by
      rw [show Δ * c₀ = s₁ * (s₂ * b₀ + t₂ * c₀) - s₂ * (s₁ * b₀ + t₁ * c₀) by simp only [Δ]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hz₂ _) (dvd_mul_of_dvd_right hz₁ _)
    exact ⟨Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp
        ((Int.Prime.dvd_mul' hℓ hdb).resolve_left hΔ)) hb,
      Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp
        ((Int.Prime.dvd_mul' hℓ hdc).resolve_left hΔ)) hc⟩
  have h_odd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ≤ 47 →
      ∀ (y : (NumberField.RingOfIntegers K45)ˣ) (b₀ c₀ : ℕ),
        b₀ < ℓ → c₀ < ℓ → y ^ ℓ = u₁ ^ b₀ * u₂ ^ c₀ → b₀ = 0 ∧ c₀ = 0 := by
    intro ℓ hℓ hℓ2 hℓ47 y b₀ c₀ hb hc hy
    have hmem : ℓ ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ) :=
      (by decide : ∀ n ≤ 47, n.Prime → n ≠ 2 →
        n ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ)) ℓ hℓ47 hℓ hℓ2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl
    · exact h_cert hℓ hb hc hy 13 4 0 1 9 9 79 26 1 0 11 55 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 11 2 0 1 7 9 41 8 1 1 21 10 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 29 4 1 5 4 20 71 10 1 2 46 45 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 23 2 1 9 8 6 23 2 1 1 11 13 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 53 4 1 6 25 46 79 6 1 10 11 10 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 103 6 0 1 44 81 103 6 1 11 64 72 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 191 10 1 3 78 52 191 10 1 15 91 36 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 47 2 1 15 19 42 139 6 1 9 25 100 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 929 32 1 19 153 379 929 32 1 18 422 830 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 373 12 1 28 87 342 683 22 1 1 461 571 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 223 6 1 22 185 15 593 16 1 36 340 92 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 83 2 1 33 73 63 1559 38 1 13 1421 802 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 431 10 1 38 151 18 431 10 1 29 277 256 (by norm_num) (by decide)
    · exact h_cert hℓ hb hc hy 659 14 1 29 302 80 941 20 1 24 916 339 (by norm_num) (by decide)
  have h_tors_pm : ∀ z ∈ NumberField.Units.torsion K45,
      z = (1 : (NumberField.RingOfIntegers K45)ˣ) ∨ z = -1 := fun z hz =>
    (QuinticAux.torsion_mem_iff z).mp hz
  have h_neg1_mem : (-1 : (NumberField.RingOfIntegers K45)ˣ) ∈ G :=
    Subgroup.subset_closure (by simp)
  have hu₁_mem : u₁ ∈ G := Subgroup.subset_closure (by simp)
  have hu₂_mem : u₂ ∈ G := Subgroup.subset_closure (by simp)
  have h_tors_mem_G : ∀ z ∈ NumberField.Units.torsion K45, z ∈ G := fun z hz => by
    rcases h_tors_pm z hz with rfl | rfl
    · exact Subgroup.one_mem G
    · exact h_neg1_mem
  have h_fin_order : ∀ (z : (NumberField.RingOfIntegers K45)ˣ) (n : ℕ),
      n ≠ 0 → z ^ n = 1 → z ∈ NumberField.Units.torsion K45 := fun z n hn hzn => by
    rw [NumberField.Units.mem_torsion]; intro w
    have hnn : 0 ≤ w ((algebraMap (NumberField.RingOfIntegers K45) K45) ↑z) :=
      AbsoluteValue.nonneg _ _
    have hpow : w ((algebraMap (NumberField.RingOfIntegers K45) K45) ↑z) ^ n = 1 := by
      rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hzn, Units.val_one, map_one, map_one]
    exact (pow_eq_one_iff_of_nonneg hnn hn).mp hpow
  have h_pow_split : ∀ (u : (NumberField.RingOfIntegers K45)ˣ) (k : ℤ) (m : ℕ), 0 < m →
      ∃ q : ℤ, ∃ r : ℕ, r < m ∧ u ^ k * (u ^ (-q)) ^ m = u ^ r ∧
        u ^ (-q) * u ^ q = 1 ∧ k = (m : ℤ) * q + (r : ℤ) := fun u k m hm => by
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hnn := Int.emod_nonneg k hm_pos.ne'
    have hlt := Int.emod_lt_of_pos k hm_pos
    have heq : k = (m : ℤ) * (k / m) + ((k % m).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]; exact (Int.mul_ediv_add_emod k (m : ℤ)).symm
    refine ⟨k / m, (k % m).toNat, by omega, ?_, by rw [← zpow_add]; simp, heq⟩
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1
    linear_combination heq
  have h_indep : ∀ b c : ℤ, u₁ ^ b * u₂ ^ c ∈ NumberField.Units.torsion K45 → b = 0 ∧ c = 0 := by
    intro b c hbc; by_contra hne
    have hbc_ne : b ≠ 0 ∨ c ≠ 0 := by tauto
    set g : ℕ := b.gcd c
    have hg_pos : 0 < g := Int.gcd_pos_iff.mpr hbc_ne
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_left (a := b) (b := c)
    obtain ⟨c', hc'⟩ := Int.gcd_dvd_right (a := b) (b := c)
    have hnot_even : ¬ ((2 : ℤ) ∣ b' ∧ (2 : ℤ) ∣ c') := by
      rintro ⟨⟨b'', hb''⟩, ⟨c'', hc''⟩⟩
      have hd1 : ((2 * g : ℕ) : ℤ) ∣ b := ⟨b'', by push_cast; rw [hb', hb'']; ring⟩
      have hd2 : ((2 * g : ℕ) : ℤ) ∣ c := ⟨c'', by push_cast; rw [hc', hc'']; ring⟩
      exact absurd (Nat.le_of_dvd hg_pos (Int.dvd_gcd hd1 hd2)) (by omega)
    let w := u₁ ^ b' * u₂ ^ c'
    have hw_pow : w ^ (2 * g) = 1 := by
      have hwg : w ^ g = u₁ ^ b * u₂ ^ c := by
        rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b' g, mul_comm c' g,
          ← hb', ← hc']
      rw [mul_comm 2 g, pow_mul, hwg]
      rcases h_tors_pm _ hbc with h1 | hm1 <;> [rw [h1, one_pow]; rw [hm1, neg_one_sq]]
    have hw_tors : w ∈ NumberField.Units.torsion K45 := h_fin_order w (2 * g) (by omega) hw_pow
    obtain ⟨a₀, ha₀, hwa₀⟩ : ∃ a₀ < 2, w = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ := by
      rcases h_tors_pm w hw_tors with h1 | hm1
      · exact ⟨0, by omega, by simp [h1]⟩
      · exact ⟨1, by omega, by simp [hm1]⟩
    obtain ⟨b₁, b₀, hb₀, hbu, _, hb'_eq⟩ := h_pow_split u₁ b' 2 (by norm_num)
    obtain ⟨c₁, c₀, hc₀, hcu, _, hc'_eq⟩ := h_pow_split u₂ c' 2 (by norm_num)
    have hbc₀_ne : b₀ ≠ 0 ∨ c₀ ≠ 0 := by
      by_contra h0; push Not at h0
      exact hnot_even ⟨⟨b₁, by rw [hb'_eq, h0.1]; ring⟩, ⟨c₁, by rw [hc'_eq, h0.2]; ring⟩⟩
    let y := u₁ ^ (-b₁) * u₂ ^ (-c₁)
    have hy2 : y ^ 2 = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * u₁ ^ b₀ * u₂ ^ c₀ := by
      have hm1_sq : ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm a₀ 2, pow_mul, neg_one_sq, one_pow]
      calc y ^ 2 = ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀) ^ 2 *
              ((u₁ ^ (-b₁)) ^ 2 * (u₂ ^ (-c₁)) ^ 2) := by simp only [y, mul_pow, hm1_sq, one_mul]
        _ = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * w *
              ((u₁ ^ (-b₁)) ^ 2 * (u₂ ^ (-c₁)) ^ 2) := by rw [sq, hwa₀]
        _ = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ *
              (u₁ ^ b' * (u₁ ^ (-b₁)) ^ 2) * (u₂ ^ c' * (u₂ ^ (-c₁)) ^ 2) := by
            simp only [w]; ac_rfl
        _ = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * u₁ ^ b₀ * u₂ ^ c₀ := by rw [hbu, hcu]
    have ⟨_, hb0, hc0⟩ := h2 y a₀ b₀ c₀ ha₀ hb₀ hc₀ hy2
    rcases hbc₀_ne with h | h <;> contradiction
  have h_rk : NumberField.Units.rank K45 = 2 := by
    rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      h_real, h_cplx]
  let f₀ := NumberField.Units.fundSystem K45 ((0 : Fin 2).cast h_rk.symm)
  let f₁ := NumberField.Units.fundSystem K45 ((1 : Fin 2).cast h_rk.symm)
  have h_decomp : ∀ x : (NumberField.RingOfIntegers K45)ˣ,
      ∃ ζ ∈ NumberField.Units.torsion K45, ∃ n₀ n₁ : ℤ, x = ζ * f₀ ^ n₀ * f₁ ^ n₁ := by
    intro x; obtain ⟨⟨⟨ζ, hζ⟩, ex⟩, hx_eq, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K45 x
    refine ⟨ζ, hζ, ex ((0 : Fin 2).cast h_rk.symm), ex ((1 : Fin 2).cast h_rk.symm), ?_⟩
    have hprod : ∏ i : Fin (NumberField.Units.rank K45),
        NumberField.Units.fundSystem K45 i ^ ex i =
        f₀ ^ ex ((0 : Fin 2).cast h_rk.symm) * f₁ ^ ex ((1 : Fin 2).cast h_rk.symm) := by
      rw [← Equiv.prod_comp (finCongr h_rk.symm), Fin.prod_univ_two]; rfl
    rw [hx_eq, hprod, mul_assoc]
  obtain ⟨ζ₁, hζ₁, m₁₁, m₁₂, hu₁_dec⟩ := h_decomp u₁
  obtain ⟨ζ₂, hζ₂, m₂₁, m₂₂, hu₂_dec⟩ := h_decomp u₂
  have h_comb : ∀ p q : ℤ, u₁ ^ p * u₂ ^ q =
      (ζ₁ ^ p * ζ₂ ^ q) * f₀ ^ (m₁₁ * p + m₂₁ * q) * f₁ ^ (m₁₂ * p + m₂₂ * q) := fun p q => by
    rw [hu₁_dec, hu₂_dec, mul_zpow, mul_zpow, mul_zpow, mul_zpow,
      ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, zpow_add, zpow_add]; ac_rfl
  set D : ℤ := m₁₁ * m₂₂ - m₁₂ * m₂₁
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hkill : ∀ p q : ℤ, m₁₁ * p + m₂₁ * q = 0 → m₁₂ * p + m₂₂ * q = 0 → p = 0 ∧ q = 0 :=
      fun p q e0 e1 => h_indep p q (by
        rw [h_comb, e0, e1, zpow_zero, zpow_zero, mul_one, mul_one]
        exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hζ₁ _) (Subgroup.zpow_mem _ hζ₂ _))
    by_cases hm11 : m₁₁ = 0
    · by_cases hm12 : m₁₂ = 0
      · have := hkill 1 0 (by simp [hm11]) (by simp [hm12]); omega
      · have := hkill m₂₂ (-m₁₂) (by simp only [D] at hD0; linarith) (by ring); omega
    · have := hkill m₂₁ (-m₁₁) (by ring) (by simp only [D] at hD0; linarith); omega
  have h_comb_mem : ∀ p q : ℤ,
      f₀ ^ (m₁₁ * p + m₂₁ * q) * f₁ ^ (m₁₂ * p + m₂₂ * q) ∈ G := fun p q => by
    have hfeq : f₀ ^ (m₁₁ * p + m₂₁ * q) * f₁ ^ (m₁₂ * p + m₂₂ * q) =
        (ζ₁ ^ p * ζ₂ ^ q)⁻¹ * (u₁ ^ p * u₂ ^ q) := by
      rw [h_comb p q, mul_assoc, inv_mul_cancel_left]
    rw [hfeq]
    exact Subgroup.mul_mem G (Subgroup.inv_mem G (Subgroup.mul_mem G
      (Subgroup.zpow_mem G (h_tors_mem_G ζ₁ hζ₁) _)
      (Subgroup.zpow_mem G (h_tors_mem_G ζ₂ hζ₂) _)))
      (Subgroup.mul_mem G (Subgroup.zpow_mem G hu₁_mem _) (Subgroup.zpow_mem G hu₂_mem _))
  set d : ℕ := D.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hD_ne
  have hfd_mem : ∀ f : (NumberField.RingOfIntegers K45)ˣ, f ^ D ∈ G → f ^ (d : ℤ) ∈ G :=
    fun f hfD => by
      rcases le_or_gt 0 D with hnn | hneg
      · rwa [show (d : ℤ) = D from Int.natAbs_of_nonneg hnn]
      · rw [show (d : ℤ) = -D from Int.ofNat_natAbs_of_nonpos hneg.le, zpow_neg]
        exact Subgroup.inv_mem G hfD
  have hf₀d_mem : f₀ ^ (d : ℤ) ∈ G := hfd_mem f₀ (by
    have h := h_comb_mem m₂₂ (-m₁₂)
    simpa only [show m₁₁ * m₂₂ + m₂₁ * -m₁₂ = D by simp only [D]; ring,
      show m₁₂ * m₂₂ + m₂₂ * -m₁₂ = 0 by ring, zpow_zero, mul_one] using h)
  have hf₁d_mem : f₁ ^ (d : ℤ) ∈ G := hfd_mem f₁ (by
    have h := h_comb_mem (-m₂₁) m₁₁
    simpa only [show m₁₁ * -m₂₁ + m₂₁ * m₁₁ = 0 by ring,
      show m₁₂ * -m₂₁ + m₂₂ * m₁₁ = D by simp only [D]; ring, zpow_zero, one_mul] using h)
  let Φ : Fin d × Fin d → (NumberField.RingOfIntegers K45)ˣ ⧸ G :=
    fun p => QuotientGroup.mk (f₀ ^ (p.1.val : ℤ) * f₁ ^ (p.2.val : ℤ))
  have hΦ_surj : Function.Surjective Φ := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨ζ, hζ, n₀, n₁, hx_eq⟩ := h_decomp x
    obtain ⟨q₀, r₀, hr₀, _, _, hn₀_eq⟩ := h_pow_split f₀ n₀ d hd_pos
    obtain ⟨q₁, r₁, hr₁, _, _, hn₁_eq⟩ := h_pow_split f₁ n₁ d hd_pos
    refine ⟨(⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩), ?_⟩
    rw [show Φ _ = _ from rfl, QuotientGroup.eq]
    have hdiff : (f₀ ^ (r₀ : ℤ) * f₁ ^ (r₁ : ℤ))⁻¹ * x =
        ζ * (f₀ ^ (d : ℤ)) ^ q₀ * (f₁ ^ (d : ℤ)) ^ q₁ := by
      rw [hx_eq, hn₀_eq, hn₁_eq, zpow_add, zpow_add, zpow_mul, zpow_mul, mul_inv]
      calc (f₀ ^ (r₀ : ℤ))⁻¹ * (f₁ ^ (r₁ : ℤ))⁻¹ *
            (ζ * ((f₀ ^ (d : ℤ)) ^ q₀ * f₀ ^ (r₀ : ℤ)) * ((f₁ ^ (d : ℤ)) ^ q₁ * f₁ ^ (r₁ : ℤ)))
          = ζ * (f₀ ^ (d : ℤ)) ^ q₀ * (f₁ ^ (d : ℤ)) ^ q₁ *
              ((f₀ ^ (r₀ : ℤ))⁻¹ * f₀ ^ (r₀ : ℤ)) * ((f₁ ^ (r₁ : ℤ))⁻¹ * f₁ ^ (r₁ : ℤ)) := by
            ac_rfl
        _ = ζ * (f₀ ^ (d : ℤ)) ^ q₀ * (f₁ ^ (d : ℤ)) ^ q₁ := by
            rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
    rw [hdiff]
    exact Subgroup.mul_mem G
      (Subgroup.mul_mem G (h_tors_mem_G ζ hζ) (Subgroup.zpow_mem G hf₀d_mem q₀))
      (Subgroup.zpow_mem G hf₁d_mem q₁)
  have : Finite ((NumberField.RingOfIntegers K45)ˣ ⧸ G) := Finite.of_surjective Φ hΦ_surj
  refine ⟨Subgroup.index_ne_zero_of_finite, fun ℓ hℓ hℓ47 h_dvd => ?_⟩
  let _ : Fintype ((NumberField.RingOfIntegers K45)ˣ ⧸ G) := Fintype.ofFinite _
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at h_dvd
  obtain ⟨xbar, hxbar_ord⟩ := exists_prime_orderOf_dvd_card ℓ h_dvd
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective xbar
  have hx_not_mem : x ∉ G := fun hxG =>
    hℓ.ne_one (by simpa [(QuotientGroup.eq_one_iff x).mpr hxG] using hxbar_ord.symm)
  have hxl_mem : x ^ ℓ ∈ G := by
    have hpow1 : (QuotientGroup.mk x : (NumberField.RingOfIntegers K45)ˣ ⧸ G) ^ ℓ = 1 := by
      rw [← hxbar_ord, pow_orderOf_eq_one]
    exact (QuotientGroup.eq_one_iff _).mp (by simpa [QuotientGroup.mk_pow] using hpow1)
  have h_closure_rep : ∀ g ∈ G, ∃ a b c : ℤ,
      g = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b * u₂ ^ c := fun g hg => by
    refine Subgroup.closure_induction ?_ ⟨0, 0, 0, by simp⟩ ?_ ?_ hg
    · rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · rintro _ _ _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by rw [zpow_add, zpow_add, zpow_add]; ac_rfl⟩
    · rintro _ _ ⟨a, b, c, rfl⟩
      exact ⟨-a, -b, -c, by rw [zpow_neg, zpow_neg, zpow_neg, mul_inv, mul_inv]⟩
  obtain ⟨a, b, c, hxl_eq⟩ := h_closure_rep (x ^ ℓ) hxl_mem
  obtain ⟨b₁, b₀, hb₀, hbu, hbu_inv, _⟩ := h_pow_split u₁ b ℓ hℓ.pos
  obtain ⟨c₁, c₀, hc₀, hcu, hcu_inv, _⟩ := h_pow_split u₂ c ℓ hℓ.pos
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    obtain ⟨a₁, a₀, ha₀, hau, hau_inv, _⟩ := h_pow_split (-1) a 2 (by norm_num)
    let y := x * (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁) * u₁ ^ (-b₁) * u₂ ^ (-c₁)
    have hy2 : y ^ 2 = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * u₁ ^ b₀ * u₂ ^ c₀ := by
      simp only [y, mul_pow, hxl_eq]
      calc (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b * u₂ ^ c *
            ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁)) ^ 2 *
            (u₁ ^ (-b₁)) ^ 2 * (u₂ ^ (-c₁)) ^ 2
          = ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a *
              ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁)) ^ 2) *
            (u₁ ^ b * (u₁ ^ (-b₁)) ^ 2) * (u₂ ^ c * (u₂ ^ (-c₁)) ^ 2) := by ac_rfl
        _ = (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₀ * u₁ ^ b₀ * u₂ ^ c₀ := by
            rw [hau, hbu, hcu]
    have ⟨ha0, hb0, hc0⟩ := h2 y a₀ b₀ c₀ ha₀ hb₀ hc₀ hy2
    rw [ha0, hb0, hc0, pow_zero, pow_zero, pow_zero, mul_one, mul_one] at hy2
    have hy_mem := h_tors_mem_G y (h_fin_order y 2 (by norm_num) hy2)
    apply hx_not_mem
    rw [show x = y * (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₁ * u₁ ^ b₁ * u₂ ^ c₁ from by
      calc x = x * ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ (-a₁) *
              (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₁) *
            (u₁ ^ (-b₁) * u₁ ^ b₁) * (u₂ ^ (-c₁) * u₂ ^ c₁) := by
            rw [hau_inv, hbu_inv, hcu_inv]; simp
        _ = y * (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a₁ * u₁ ^ b₁ * u₂ ^ c₁ := by
            simp only [y]; ac_rfl]
    exact Subgroup.mul_mem G (Subgroup.mul_mem G (Subgroup.mul_mem G hy_mem
      (Subgroup.zpow_mem G h_neg1_mem a₁)) (Subgroup.zpow_mem G hu₁_mem b₁))
      (Subgroup.zpow_mem G hu₂_mem c₁)
  · have hm1a_pow : ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a) ^ ℓ =
        (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a := by
      have hm1 : (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ ℓ = -1 :=
        Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
                      exact (hℓ.odd_of_ne_two hℓ2).neg_one_pow)
      rw [← zpow_natCast, ← zpow_mul, mul_comm a ℓ, zpow_mul, zpow_natCast, hm1]
    let y := x * ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹ * u₁ ^ (-b₁) * u₂ ^ (-c₁)
    have hyl : y ^ ℓ = u₁ ^ b₀ * u₂ ^ c₀ := by
      simp only [y, mul_pow, inv_pow, hxl_eq, hm1a_pow]
      calc (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b * u₂ ^ c *
            ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹ *
            (u₁ ^ (-b₁)) ^ ℓ * (u₂ ^ (-c₁)) ^ ℓ
          = ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a *
              ((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹) *
            (u₁ ^ b * (u₁ ^ (-b₁)) ^ ℓ) * (u₂ ^ c * (u₂ ^ (-c₁)) ^ ℓ) := by ac_rfl
        _ = u₁ ^ b₀ * u₂ ^ c₀ := by rw [mul_inv_cancel, hbu, hcu, one_mul]
    have ⟨hb0, hc0⟩ := h_odd ℓ hℓ hℓ2 hℓ47 y b₀ c₀ hb₀ hc₀ hyl
    rw [hb0, hc0, pow_zero, pow_zero, mul_one] at hyl
    have hy_mem := h_tors_mem_G y (h_fin_order y ℓ hℓ.ne_zero hyl)
    apply hx_not_mem
    rw [show x = y * (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b₁ * u₂ ^ c₁ from by
      calc x = x * (((-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a)⁻¹ *
              (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a) *
            (u₁ ^ (-b₁) * u₁ ^ b₁) * (u₂ ^ (-c₁) * u₂ ^ c₁) := by
            rw [inv_mul_cancel, hbu_inv, hcu_inv]; simp
        _ = y * (-1 : (NumberField.RingOfIntegers K45)ˣ) ^ a * u₁ ^ b₁ * u₂ ^ c₁ := by
            simp only [y]; ac_rfl]
    exact Subgroup.mul_mem G (Subgroup.mul_mem G (Subgroup.mul_mem G hy_mem
      (Subgroup.zpow_mem G h_neg1_mem a)) (Subgroup.zpow_mem G hu₁_mem b₁))
      (Subgroup.zpow_mem G hu₂_mem c₁)

end SingmastersConjecture
