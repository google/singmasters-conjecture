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
# Principal Ideal Domain Property of `𝒪_{K45}`

Proves that the ring of integers of `K45` is a PID (class number 1).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Proves that the ring of integers of `K45` is a PID (class number 1). -/
theorem quintic_ring_is_pid [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_discr : NumberField.discr K45 = 848569)
    (h_cplx : NumberField.InfinitePlace.nrComplexPlaces K45 = 2) :
    IsPrincipalIdealRing (NumberField.RingOfIntegers K45) :=
by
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
  let pb := AdjoinRoot.powerBasis hfQ_ne
  have hdim : pb.dim = 5 := by
    rw [AdjoinRoot.powerBasis_dim, hdegQ]
  have h_finrank : Module.finrank ℚ K45 = 5 := by
    rw [pb.finrank, hdim]
  let b : Module.Basis (Fin 5) ℚ K45 := pb.basis.reindex (finCongr hdim)
  have hb_apply : ∀ i : Fin 5, b i = theta45 ^ (i : ℕ) := by
    intro i
    simp only [b, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
      PowerBasis.basis_eq_pow, pb, AdjoinRoot.powerBasis_gen, theta45, Fin.val_cast]
  have hθ5 : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
    have h0 : Polynomial.eval₂ (AdjoinRoot.of (polyF45 ℚ)) theta45
        (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) = 0 :=
      AdjoinRoot.eval₂_root (polyF45 ℚ)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h0
    exact h0
  have htheta_mem : theta45 ∈ integralClosure ℤ K45 := by
    rw [h_ok]
    exact Algebra.subset_adjoin (Set.mem_singleton theta45)
  let thetaO : NumberField.RingOfIntegers K45 := ⟨theta45, htheta_mem⟩
  have hmap_f_eq : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R),
      f (x ^ 5 - 5 * x ^ 3 + 4 * x + 5) = f x ^ 5 - 5 * f x ^ 3 + 4 * f x + 5 := by
    intro R S _ _ f x
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hmap_f : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R),
      x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 → f x ^ 5 - 5 * f x ^ 3 + 4 * f x + 5 = 0 := by
    intro R S _ _ f x hx
    rw [← hmap_f_eq f x, hx, map_zero]
  have hmap_two : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      f 2 = 2 := fun f => map_ofNat f 2
  have hmap_sub_int : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℤ) (x : R),
      f ((r : R) - x) = (r : S) - f x := by
    intro R S _ _ f r x
    simp only [map_sub, map_intCast]
  have hmap_deg3 : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (a₀ a₁ a₂ a₃ : ℤ),
      f ((a₀ : R) + (a₁ : R) * x + (a₂ : R) * x ^ 2 + (a₃ : R) * x ^ 3) =
        (a₀ : S) + (a₁ : S) * f x + (a₂ : S) * (f x) ^ 2 + (a₃ : S) * (f x) ^ 3 := by
    intro R S _ _ f x a₀ a₁ a₂ a₃
    simp only [map_add, map_mul, map_pow, map_intCast]
  have hθO5 : thetaO ^ 5 - 5 * thetaO ^ 3 + 4 * thetaO + 5 = 0 := by
    apply Subtype.val_injective
    exact (hmap_f_eq (algebraMap (NumberField.RingOfIntegers K45) K45) thetaO).trans hθ5
  have hdeg1_root_abs : ∀ {R F : Type} [CommRing R] [Field F] [Fintype F]
      (mk : R →+* F) (θ : R) (q : ℕ) (hq : q.Prime) [CharP F q],
      Fintype.card F = q →
      mk θ ^ 5 - 5 * mk θ ^ 3 + 4 * mk θ + 5 = 0 →
      ∃ r : ZMod q, r ^ 5 - 5 * r ^ 3 + 4 * r + 5 = 0 ∧
        ∀ (a₀ a₁ a₂ a₃ : ℤ),
          (a₀ : ZMod q) + (a₁ : ZMod q) * r + (a₂ : ZMod q) * r ^ 2 + (a₃ : ZMod q) * r ^ 3 = 0 →
          mk ((a₀ : R) + (a₁ : R) * θ + (a₂ : R) * θ ^ 2 + (a₃ : R) * θ ^ 3) = 0 := by
    intro R F _ _ _ mk θ q hq _ hcardq hf
    have : Fact q.Prime := ⟨hq⟩
    let φ : ZMod q →+* F := ZMod.castHom dvd_rfl F
    have hφ_inj : Function.Injective φ := RingHom.injective φ
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [ZMod.card, hcardq]⟩
    obtain ⟨r, hr⟩ := hφ_bij.2 (mk θ)
    refine ⟨r, ?_, ?_⟩
    · apply hφ_inj
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hr]
      exact hf
    · intro a₀ a₁ a₂ a₃ hpoly
      have h1 : mk ((a₀ : R) + (a₁ : R) * θ + (a₂ : R) * θ ^ 2 + (a₃ : R) * θ ^ 3) =
          φ ((a₀ : ZMod q) + (a₁ : ZMod q) * r + (a₂ : ZMod q) * r ^ 2 + (a₃ : ZMod q) * r ^ 3) :=
            by
        simp only [map_add, map_mul, map_pow, map_intCast, hr]
      rw [h1, hpoly, map_zero]
  have hp2_kill : ∀ {R : Type} [CommRing R] [Nontrivial R] (t : R),
      t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 → (2 : R) = 0 → (t ^ 8 = t ∨ t ^ 16 = t) → False := by
    intro R _ _ t hf h2 hpow
    have ht8 : t ^ 8 = t ^ 4 + t ^ 3 + t := by
      linear_combination (t ^ 3 + t) * hf + (2 * t ^ 6 - 3 * t ^ 3 - 2 * t ^ 2 - 3 * t) * h2
    rcases hpow with ht8_eq | ht16
    · have hr8 : t ^ 4 + t ^ 3 = 0 := by linear_combination -ht8 + ht8_eq
      have h10 : (1 : R) = 0 := by
        linear_combination hf + (t + 1) * hr8 - (t ^ 5 + t ^ 4 - 2 * t ^ 3 + 2 * t + 2) * h2
      exact one_ne_zero h10
    · have ht16_val : t ^ 16 = t ^ 3 + t ^ 2 := by
        have hsq : t ^ 16 = (t ^ 4 + t ^ 3 + t) ^ 2 := by
          rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mul, ht8]
        rw [hsq]
        linear_combination t ^ 3 * hf + (t ^ 7 + 3 * t ^ 6 + t ^ 5 - t ^ 4 - 3 * t ^ 3) * h2
      have hr16 : t ^ 3 + t ^ 2 + t = 0 := by linear_combination -ht16_val + ht16 + t * h2
      have h10 : (1 : R) = 0 := by
        linear_combination (t ^ 2 + 1) * hf + (t ^ 4 + t ^ 3 + t) * hr16 -
          (t ^ 7 + t ^ 6 - t ^ 5 + t ^ 4 + 3 * t ^ 2 + 2 * t + 2) * h2
      exact one_ne_zero h10
  have hp3_kill : ∀ {R : Type} [CommRing R] [Nontrivial R] (t : R),
      t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 → (3 : R) = 0 → (t ^ 9 = t ∨ t ^ 27 = t) → False := by
    intro R _ _ t hf h3 hpow
    have ht9 : t ^ 9 = t ^ 4 + t ^ 3 - t ^ 2 := by
      linear_combination (t ^ 4 - t ^ 2) * hf +
        (2 * t ^ 7 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 3 + 2 * t ^ 2) * h3
    rcases hpow with ht9_eq | ht27
    · have hr9 : t ^ 4 + t ^ 3 - t ^ 2 - t = 0 := by linear_combination -ht9 + ht9_eq
      have h10 : (1 : R) = 0 := by
        linear_combination -hf + (t - 1) * hr9 - (t ^ 3 - t - 2) * h3
      exact one_ne_zero h10
    · have ht27_step1 : t ^ 27 = t ^ 7 - t ^ 5 + t ^ 4 + t ^ 3 - t ^ 2 := by
        have hcub : t ^ 27 = (t ^ 4 + t ^ 3 - t ^ 2) ^ 3 := by
          rw [show (27 : ℕ) = 9 * 3 from rfl, pow_mul, ht9]
        have hfrob3 : (t ^ 4 + t ^ 3 - t ^ 2) ^ 3 = t ^ 3 * t ^ 9 + t ^ 9 - t ^ 6 := by
          linear_combination (t ^ 11 - 2 * t ^ 9 + t ^ 7) * h3
        rw [hcub, hfrob3, ht9]; ring
      have ht27_val : t ^ 27 = t ^ 4 - t ^ 3 - t + 1 := by
        rw [ht27_step1]
        linear_combination (t ^ 2 + 1) * hf + (t ^ 5 + t ^ 3 - 2 * t ^ 2 - t - 2) * h3
      have hr27 : t ^ 4 - t ^ 3 + t + 1 = 0 := by linear_combination -ht27_val + ht27 + t * h3
      have h10 : (1 : R) = 0 := by
        linear_combination (t ^ 3 + t ^ 2 - 1) * hf + (-t ^ 4 + t ^ 3 + t) * hr27 -
          (t ^ 7 - 2 * t ^ 6 - 2 * t ^ 5 + t ^ 4 + 5 * t ^ 3 + 2 * t ^ 2 - t - 2) * h3
      exact one_ne_zero h10
  have hp5_split : ∀ {R : Type} [CommRing R] [IsDomain R] (t : R),
      t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 → (5 : R) = 0 →
      ∃ r : ℤ, (r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2) ∧ (r : R) - t = 0 := by
    intro R _ _ t hf h5
    have hprod5 : (t + 2) * (t + 1) * t * (t - 1) * (t - 2) = 0 := by
      linear_combination hf - h5
    rcases mul_eq_zero.mp hprod5 with h1234 | h5'
    · rcases mul_eq_zero.mp h1234 with h123 | h4'
      · rcases mul_eq_zero.mp h123 with h12 | h3'
        · rcases mul_eq_zero.mp h12 with h1' | h2'
          · exact ⟨-2, Or.inl rfl, by push_cast; linear_combination -h1'⟩
          · exact ⟨-1, Or.inr (Or.inl rfl), by push_cast; linear_combination -h2'⟩
        · exact ⟨0, Or.inr (Or.inr (Or.inl rfl)), by push_cast; linear_combination -h3'⟩
      · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by push_cast; linear_combination -h4'⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by push_cast; linear_combination -h5'⟩
  have hp7_kill : ∀ {R : Type} [CommRing R] [IsDomain R] [CharP R 7] (t : R),
      t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 → t ^ 49 = t → False := by
    intro R _ _ _ t hf ht49
    have h7 : (7 : R) = 0 := CharP.cast_eq_zero R 7
    have ht7 : t ^ 7 = 2 * t ^ 2 + t + 3 := by
      linear_combination (t ^ 2 + 5) * hf + (3 * t ^ 3 - t ^ 2 - 3 * t - 4) * h7
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have ht49_val : t ^ 49 = 2 * (2 * t ^ 2 + t + 3) ^ 2 + (2 * t ^ 2 + t + 3) + 3 := by
      have hstep : t ^ 49 = ((2 * t ^ 2 + t) + 3) ^ 7 := by
        rw [show (49 : ℕ) = 7 * 7 from rfl, pow_mul, ht7]
      rw [hstep, add_pow_char, add_pow_char, mul_pow]
      have h2_7 : (2 : R) ^ 7 = 2 := by linear_combination 18 * h7
      have h3_7 : (3 : R) ^ 7 = 3 := by linear_combination 312 * h7
      have ht2_7 : (t ^ 2) ^ 7 = (t ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [h2_7, h3_7, ht2_7, ht7]
    have hfac7 : (t + 3) * (t - 3) ^ 3 = 0 := by
      linear_combination -ht49_val + ht49 - (t ^ 4 + 2 * t ^ 3 + 4 * t ^ 2 - 6 * t + 15) * h7
    rcases mul_eq_zero.mp hfac7 with htm3 | ht3_pow
    · have ht_eq : t = -3 := by linear_combination htm3
      have h4 : ((4 : ℕ) : R) = 0 := by
        push_cast; rw [ht_eq] at hf; linear_combination hf + 17 * h7
      have h7dvd4 : 7 ∣ 4 := (CharP.cast_eq_zero_iff R 7 4).mp h4
      exact absurd h7dvd4 (by decide)
    · have ht_eq : t = 3 := by
        have h0 := eq_zero_of_pow_eq_zero ht3_pow; linear_combination h0
      have h6 : ((6 : ℕ) : R) = 0 := by
        push_cast; rw [ht_eq] at hf; linear_combination hf - 17 * h7
      have h7dvd6 : 7 ∣ 6 := (CharP.cast_eq_zero_iff R 7 6).mp h6
      exact absurd h7dvd6 (by decide)
  have hprincipal_of_norm_eq : ∀ (P : Ideal (NumberField.RingOfIntegers K45)),
      P ≠ ⊥ → ∀ (π : NumberField.RingOfIntegers K45),
      π ∈ P → Ideal.absNorm (Ideal.span {π}) = Ideal.absNorm P → Submodule.IsPrincipal P := by
    intro P hPne π hπ hnorm_eq
    have hle : Ideal.span {π} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hπ
    rcases Ideal.dvd_iff_le.mpr hle with ⟨L, hL⟩
    have hmul : Ideal.absNorm (Ideal.span {π}) = Ideal.absNorm P * Ideal.absNorm L := by
      rw [hL, map_mul]
    have hPnorm_ne0 : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr hPne
    have hLnorm : Ideal.absNorm L = 1 := by
      have h1 : Ideal.absNorm P * 1 = Ideal.absNorm P * Ideal.absNorm L := by omega
      exact (Nat.mul_left_cancel (Nat.pos_of_ne_zero hPnorm_ne0) h1).symm
    have hLtop : L = ⊤ := Ideal.absNorm_eq_one_iff.mp hLnorm
    rw [Submodule.isPrincipal_iff]
    refine ⟨π, ?_⟩
    change P = Ideal.span {π}
    rw [hL, hLtop, Ideal.mul_top]
  have habsNorm_of_rat_norm : ∀ (π : NumberField.RingOfIntegers K45) (d : ℤ),
      Algebra.norm ℚ (π : K45) = (d : ℚ) → Ideal.absNorm (Ideal.span {π}) = d.natAbs := by
    intro π d hd
    have hint : Algebra.norm ℤ π = d := by
      apply Int.cast_injective (α := ℚ)
      rw [Algebra.coe_norm_int, hd]
    rw [Ideal.absNorm_span_singleton, hint]
  let M : ℚ → ℚ → ℚ → ℚ → Matrix (Fin 5) (Fin 5) ℚ := fun a₀ a₁ a₂ a₃ i j =>
    match i.1, j.1 with
    | 0, 0 => a₀
    | 0, 2 => -5 * a₃
    | 0, 3 => -5 * a₂
    | 0, 4 => -5 * a₁ - 25 * a₃
    | 1, 0 => a₁
    | 1, 1 => a₀
    | 1, 2 => -4 * a₃
    | 1, 3 => -4 * a₂ - 5 * a₃
    | 1, 4 => -4 * a₁ - 5 * a₂ - 20 * a₃
    | 2, 0 => a₂
    | 2, 1 => a₁
    | 2, 2 => a₀
    | 2, 3 => -4 * a₃
    | 2, 4 => -4 * a₂ - 5 * a₃
    | 3, 0 => a₃
    | 3, 1 => a₂
    | 3, 2 => a₁ + 5 * a₃
    | 3, 3 => a₀ + 5 * a₂
    | 3, 4 => 5 * a₁ + 21 * a₃
    | 4, 1 => a₃
    | 4, 2 => a₂
    | 4, 3 => a₁ + 5 * a₃
    | 4, 4 => a₀ + 5 * a₂
    | _, _ => 0
  have hnorm_mat : ∀ a₀ a₁ a₂ a₃ : ℚ,
      Algebra.norm ℚ (algebraMap ℚ K45 a₀ + algebraMap ℚ K45 a₁ * theta45 +
        algebraMap ℚ K45 a₂ * theta45 ^ 2 + algebraMap ℚ K45 a₃ * theta45 ^ 3) =
      (M a₀ a₁ a₂ a₃).det := by
    intro a₀ a₁ a₂ a₃
    set x : K45 := algebraMap ℚ K45 a₀ + algebraMap ℚ K45 a₁ * theta45 +
      algebraMap ℚ K45 a₂ * theta45 ^ 2 + algebraMap ℚ K45 a₃ * theta45 ^ 3
    rw [Algebra.norm_eq_matrix_det b x]
    congr 1
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hcol : x * b j = ∑ k : Fin 5, (M a₀ a₁ a₂ a₃ k j) • b k := by
      fin_cases j
      · simp only [Fin.sum_univ_five, hb_apply, Algebra.smul_def,
          Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
          pow_zero, pow_one, mul_one, x]
        dsimp only [M]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
        simp only [map_zero, zero_mul, add_zero]
      · simp only [Fin.sum_univ_five, hb_apply, Algebra.smul_def,
          Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
          pow_zero, pow_one, mul_one, x]
        dsimp only [M]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
        simp only [map_zero, zero_add]
        ring
      · simp only [Fin.sum_univ_five, hb_apply, Algebra.smul_def,
          Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
          pow_zero, pow_one, mul_one, x]
        dsimp only [M]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
        simp only [map_add, map_mul, map_neg, map_ofNat]
        linear_combination (algebraMap ℚ K45 a₃) * hθ5
      · simp only [Fin.sum_univ_five, hb_apply, Algebra.smul_def,
          Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
          pow_zero, pow_one, mul_one, x]
        dsimp only [M]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
        linear_combination (algebraMap ℚ K45 a₂ + algebraMap ℚ K45 a₃ * theta45) * hθ5
      · simp only [Fin.sum_univ_five, hb_apply, Algebra.smul_def,
          Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
          pow_zero, pow_one, mul_one, x]
        dsimp only [M]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
        linear_combination (algebraMap ℚ K45 a₁ + algebraMap ℚ K45 a₂ * theta45 +
          algebraMap ℚ K45 a₃ * theta45 ^ 2 + 5 * algebraMap ℚ K45 a₃) * hθ5
    rw [hcol, map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let det3_fn : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun a b c d e f g h k =>
    a * e * k - a * f * h - b * d * k + b * f * g + c * d * h - c * e * g
  let det4_fn : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ :=
    fun a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 =>
      a00 * det3_fn a11 a12 a13 a21 a22 a23 a31 a32 a33 -
      a01 * det3_fn a10 a12 a13 a20 a22 a23 a30 a32 a33 +
      a02 * det3_fn a10 a11 a13 a20 a21 a23 a30 a31 a33 -
      a03 * det3_fn a10 a11 a12 a20 a21 a22 a30 a31 a32
  have hdet4 : ∀ B : Matrix (Fin 4) (Fin 4) ℚ,
      B.det = det4_fn (B 0 0) (B 0 1) (B 0 2) (B 0 3)
                      (B 1 0) (B 1 1) (B 1 2) (B 1 3)
                      (B 2 0) (B 2 1) (B 2 2) (B 2 3)
                      (B 3 0) (B 3 1) (B 3 2) (B 3 3) := by
    intro B
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
    change (-1 : ℚ) ^ (0 : ℕ) * B 0 0 *
        (B 1 1 * B 2 2 * B 3 3 - B 1 1 * B 2 3 * B 3 2 - B 1 2 * B 2 1 * B 3 3 +
         B 1 2 * B 2 3 * B 3 1 + B 1 3 * B 2 1 * B 3 2 - B 1 3 * B 2 2 * B 3 1) +
      (-1 : ℚ) ^ (1 : ℕ) * B 0 1 *
        (B 1 0 * B 2 2 * B 3 3 - B 1 0 * B 2 3 * B 3 2 - B 1 2 * B 2 0 * B 3 3 +
         B 1 2 * B 2 3 * B 3 0 + B 1 3 * B 2 0 * B 3 2 - B 1 3 * B 2 2 * B 3 0) +
      (-1 : ℚ) ^ (2 : ℕ) * B 0 2 *
        (B 1 0 * B 2 1 * B 3 3 - B 1 0 * B 2 3 * B 3 1 - B 1 1 * B 2 0 * B 3 3 +
         B 1 1 * B 2 3 * B 3 0 + B 1 3 * B 2 0 * B 3 1 - B 1 3 * B 2 1 * B 3 0) +
      (-1 : ℚ) ^ (3 : ℕ) * B 0 3 *
        (B 1 0 * B 2 1 * B 3 2 - B 1 0 * B 2 2 * B 3 1 - B 1 1 * B 2 0 * B 3 2 +
         B 1 1 * B 2 2 * B 3 0 + B 1 2 * B 2 0 * B 3 1 - B 1 2 * B 2 1 * B 3 0) = _
    dsimp only [det4_fn, det3_fn]
    ring
  have hdet5 : ∀ A : Matrix (Fin 5) (Fin 5) ℚ,
      A.det =
        A 0 0 * det4_fn (A 1 1) (A 1 2) (A 1 3) (A 1 4) (A 2 1) (A 2 2) (A 2 3) (A 2 4)
                        (A 3 1) (A 3 2) (A 3 3) (A 3 4) (A 4 1) (A 4 2) (A 4 3) (A 4 4) -
        A 0 1 * det4_fn (A 1 0) (A 1 2) (A 1 3) (A 1 4) (A 2 0) (A 2 2) (A 2 3) (A 2 4)
                        (A 3 0) (A 3 2) (A 3 3) (A 3 4) (A 4 0) (A 4 2) (A 4 3) (A 4 4) +
        A 0 2 * det4_fn (A 1 0) (A 1 1) (A 1 3) (A 1 4) (A 2 0) (A 2 1) (A 2 3) (A 2 4)
                        (A 3 0) (A 3 1) (A 3 3) (A 3 4) (A 4 0) (A 4 1) (A 4 3) (A 4 4) -
        A 0 3 * det4_fn (A 1 0) (A 1 1) (A 1 2) (A 1 4) (A 2 0) (A 2 1) (A 2 2) (A 2 4)
                        (A 3 0) (A 3 1) (A 3 2) (A 3 4) (A 4 0) (A 4 1) (A 4 2) (A 4 4) +
        A 0 4 * det4_fn (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 2 0) (A 2 1) (A 2 2) (A 2 3)
                        (A 3 0) (A 3 1) (A 3 2) (A 3 3) (A 4 0) (A 4 1) (A 4 2) (A 4 3) := by
    intro A
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [hdet4, Matrix.submatrix_apply]
    change (-1 : ℚ) ^ (0 : ℕ) * A 0 0 *
        det4_fn (A 1 1) (A 1 2) (A 1 3) (A 1 4) (A 2 1) (A 2 2) (A 2 3) (A 2 4)
                (A 3 1) (A 3 2) (A 3 3) (A 3 4) (A 4 1) (A 4 2) (A 4 3) (A 4 4) +
      (-1 : ℚ) ^ (1 : ℕ) * A 0 1 *
        det4_fn (A 1 0) (A 1 2) (A 1 3) (A 1 4) (A 2 0) (A 2 2) (A 2 3) (A 2 4)
                (A 3 0) (A 3 2) (A 3 3) (A 3 4) (A 4 0) (A 4 2) (A 4 3) (A 4 4) +
      (-1 : ℚ) ^ (2 : ℕ) * A 0 2 *
        det4_fn (A 1 0) (A 1 1) (A 1 3) (A 1 4) (A 2 0) (A 2 1) (A 2 3) (A 2 4)
                (A 3 0) (A 3 1) (A 3 3) (A 3 4) (A 4 0) (A 4 1) (A 4 3) (A 4 4) +
      (-1 : ℚ) ^ (3 : ℕ) * A 0 3 *
        det4_fn (A 1 0) (A 1 1) (A 1 2) (A 1 4) (A 2 0) (A 2 1) (A 2 2) (A 2 4)
                (A 3 0) (A 3 1) (A 3 2) (A 3 4) (A 4 0) (A 4 1) (A 4 2) (A 4 4) +
      (-1 : ℚ) ^ (4 : ℕ) * A 0 4 *
        det4_fn (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 2 0) (A 2 1) (A 2 2) (A 2 3)
                (A 3 0) (A 3 1) (A 3 2) (A 3 3) (A 4 0) (A 4 1) (A 4 2) (A 4 3) = _
    ring
  have hnorm_int_deg3 : ∀ (a₀ a₁ a₂ a₃ : ℤ),
      Algebra.norm ℚ ((a₀ : K45) + (a₁ : K45) * theta45 +
        (a₂ : K45) * theta45 ^ 2 + (a₃ : K45) * theta45 ^ 3) =
      (M a₀ a₁ a₂ a₃).det := by
    intro a₀ a₁ a₂ a₃
    simpa only [map_intCast] using hnorm_mat a₀ a₁ a₂ a₃
  have hnorm_lin : ∀ r : ℤ,
      Algebra.norm ℚ ((r : K45) - theta45) =
        (r : ℚ) ^ 5 - 5 * (r : ℚ) ^ 3 + 4 * (r : ℚ) + 5 := by
    intro r
    have heq : (r : K45) - theta45 =
        (r : K45) + ((-1 : ℤ) : K45) * theta45 +
          ((0 : ℤ) : K45) * theta45 ^ 2 + ((0 : ℤ) : K45) * theta45 ^ 3 := by
      push_cast; ring
    rw [heq, hnorm_int_deg3, hdet5]
    dsimp only [det4_fn, det3_fn, M]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
    push_cast
    ring
  have hnorm11 : Algebra.norm ℚ ((1 : ℤ) + (1 : ℤ) * theta45 + (1 : ℤ) * theta45 ^ 2 +
      (-1 : ℤ) * theta45 ^ 3 : K45) = (11 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  have hnorm13 : Algebra.norm ℚ ((1 : ℤ) + (1 : ℤ) * theta45 + (1 : ℤ) * theta45 ^ 2 +
      (0 : ℤ) * theta45 ^ 3 : K45) = (13 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  have hnorm17 : Algebra.norm ℚ ((2 : ℤ) + (0 : ℤ) * theta45 + (-1 : ℤ) * theta45 ^ 2 +
      (0 : ℤ) * theta45 ^ 3 : K45) = (-17 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  have hnorm23a : Algebra.norm ℚ ((-3 : ℤ) + (1 : ℤ) * theta45 + (1 : ℤ) * theta45 ^ 2 +
      (0 : ℤ) * theta45 ^ 3 : K45) = (-23 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  have hnorm23b : Algebra.norm ℚ ((1 : ℤ) + (-4 : ℤ) * theta45 + (0 : ℤ) * theta45 ^ 2 +
      (1 : ℤ) * theta45 ^ 3 : K45) = (-23 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  have hnorm23c : Algebra.norm ℚ ((1 : ℤ) + (0 : ℤ) * theta45 + (-1 : ℤ) * theta45 ^ 2 +
      (-2 : ℤ) * theta45 ^ 3 : K45) = (23 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  have hnorm29 : Algebra.norm ℚ ((2 : ℤ) + (1 : ℤ) * theta45 + (0 : ℤ) * theta45 ^ 2 +
      (-1 : ℤ) * theta45 ^ 3 : K45) = (29 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  have hnorm41 : Algebra.norm ℚ ((2 : ℤ) + (4 : ℤ) * theta45 + (4 : ℤ) * theta45 ^ 2 +
      (1 : ℤ) * theta45 ^ 3 : K45) = (41 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  have hnorm47 : Algebra.norm ℚ ((4 : ℤ) + (-1 : ℤ) * theta45 + (-1 : ℤ) * theta45 ^ 2 +
      (0 : ℤ) * theta45 ^ 3 : K45) = (47 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  have hnorm53 : Algebra.norm ℚ ((1 : ℤ) + (0 : ℤ) * theta45 + (1 : ℤ) * theta45 ^ 2 +
      (-1 : ℤ) * theta45 ^ 3 : K45) = (53 : ℤ) := by
    rw [hnorm_int_deg3, hdet5]; dsimp only [det4_fn, det3_fn, M]; norm_num
  clear M det3_fn det4_fn hdet4 hdet5 hnorm_mat hnorm_int_deg3 b hb_apply pb hdim hθ5 hfQ_ne hdegQ
    hlowQ
  have h_max : ∀ P : Ideal (NumberField.RingOfIntegers K45),
      P.IsMaximal → P ≠ ⊥ → Ideal.absNorm P ≤ 57 → Submodule.IsPrincipal P := by
    intro P hPmax hPne hPnorm
    let : P.IsMaximal := hPmax
    let F := NumberField.RingOfIntegers K45 ⧸ P
    let : Field F := Ideal.Quotient.field P
    have hPnorm_ne0 : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr hPne
    have hPnorm_ne1 : Ideal.absNorm P ≠ 1 := (Ideal.absNorm_eq_one_iff).not.mpr hPmax.ne_top
    have hNatCard : Nat.card F = Ideal.absNorm P := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have : Finite F := Nat.finite_of_card_ne_zero (hNatCard.symm ▸ hPnorm_ne0)
    let : Fintype F := Fintype.ofFinite F
    have hFcard : Fintype.card F = Ideal.absNorm P := by
      rw [← Nat.card_eq_fintype_card, hNatCard]
    let t : F := Ideal.Quotient.mk P thetaO
    have hf : t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 := hmap_f (Ideal.Quotient.mk P) thetaO hθO5
    set p : ℕ := ringChar F
    have hCharP : CharP F p := ringChar.charP F
    have hp_dvd : p ∣ Ideal.absNorm P := by
      rw [← hFcard, ← ringChar.spec]
      exact FiniteField.cast_card_eq_zero F
    have hp_ne0 : p ≠ 0 := fun h0 => hPnorm_ne0 (zero_dvd_iff.mp (h0 ▸ hp_dvd))
    have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
    have hp_le57 : p ≤ 57 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hPnorm_ne0) hp_dvd).trans hPnorm
    have : Fact p.Prime := ⟨hp_prime⟩
    let : Algebra (ZMod p) F := ZMod.algebra F p
    set d : ℕ := Module.finrank (ZMod p) F
    have hpd : p ^ d = Ideal.absNorm P := by
      rw [← hFcard]
      exact FiniteField.pow_finrank_eq_card p F
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, pow_zero] at hpd
      exact hPnorm_ne1 hpd.symm
    have hpow_card : t ^ (p ^ d) = t := by
      rw [hpd, ← hFcard]
      exact FiniteField.pow_card t
    have hp_cast : (p : F) = 0 := CharP.cast_eq_zero F p
    by_cases h11 : 11 ≤ p
    · have hd1 : d = 1 := by
        by_contra hne1
        have hd2 : 2 ≤ d := by omega
        have h121 : 121 ≤ p ^ d := by
          calc 121 = 11 ^ 2 := by norm_num
            _ ≤ p ^ 2 := Nat.pow_le_pow_left h11 2
            _ ≤ p ^ d := Nat.pow_le_pow_right (by omega) hd2
        omega
      have hPnorm_eq_p : Ideal.absNorm P = p := by
        rw [← hpd, hd1, pow_one]
      have hdeg1_root : ∀ (q : ℕ) (_hq : q.Prime), CharP F q → Fintype.card F = q →
          ∃ r : ZMod q, r ^ 5 - 5 * r ^ 3 + 4 * r + 5 = 0 ∧
            ∀ (a₀ a₁ a₂ a₃ : ℤ),
              (a₀ : ZMod q) + (a₁ : ZMod q) * r + (a₂ : ZMod q) * r ^ 2 + (a₃ : ZMod q) * r ^ 3 =
                0 →
              (a₀ : NumberField.RingOfIntegers K45) +
                (a₁ : NumberField.RingOfIntegers K45) * thetaO +
                (a₂ : NumberField.RingOfIntegers K45) * thetaO ^ 2 +
                (a₃ : NumberField.RingOfIntegers K45) * thetaO ^ 3 ∈ P := by
        intro q hq hcharq hcardq
        let : CharP F q := hcharq
        obtain ⟨r, hr, hmk0⟩ := hdeg1_root_abs (Ideal.Quotient.mk P) thetaO q hq hcardq hf
        exact ⟨r, hr, fun a₀ a₁ a₂ a₃ hpoly =>
          (Ideal.Quotient.eq_zero_iff_mem).mp (hmk0 a₀ a₁ a₂ a₃ hpoly)⟩
      have hdeg3_principal : ∀ (a₀ a₁ a₂ a₃ n : ℤ),
          (a₀ : NumberField.RingOfIntegers K45) +
            (a₁ : NumberField.RingOfIntegers K45) * thetaO +
            (a₂ : NumberField.RingOfIntegers K45) * thetaO ^ 2 +
            (a₃ : NumberField.RingOfIntegers K45) * thetaO ^ 3 ∈ P →
          Algebra.norm ℚ ((a₀ : K45) + (a₁ : K45) * theta45 +
            (a₂ : K45) * theta45 ^ 2 + (a₃ : K45) * theta45 ^ 3) = (n : ℚ) →
          n.natAbs = Ideal.absNorm P →
          Submodule.IsPrincipal P := by
        intro a₀ a₁ a₂ a₃ n hmem hnorm hn_eq
        let π : NumberField.RingOfIntegers K45 :=
          (a₀ : NumberField.RingOfIntegers K45) +
            (a₁ : NumberField.RingOfIntegers K45) * thetaO +
            (a₂ : NumberField.RingOfIntegers K45) * thetaO ^ 2 +
            (a₃ : NumberField.RingOfIntegers K45) * thetaO ^ 3
        have hπ_coe : (π : K45) = (a₀ : K45) + (a₁ : K45) * theta45 +
            (a₂ : K45) * theta45 ^ 2 + (a₃ : K45) * theta45 ^ 3 :=
          hmap_deg3 (algebraMap (NumberField.RingOfIntegers K45) K45) thetaO a₀ a₁ a₂ a₃
        apply hprincipal_of_norm_eq P hPne π hmem
        rw [habsNorm_of_rat_norm π n (by rw [hπ_coe]; exact hnorm), hn_eq]
      have hp_cases : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨
          p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 := by
        have hp_ndvd : ∀ q : ℕ, 2 ≤ q → q < 11 → p % q ≠ 0 := fun q hq2 hqlt hmod => by
          have h := hp_prime.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod)
          omega
        exact (by decide : ∀ n : Fin 58, 11 ≤ n.1 → n.1 % 2 ≠ 0 → n.1 % 3 ≠ 0 →
          n.1 % 5 ≠ 0 → n.1 % 7 ≠ 0 →
          n.1 = 11 ∨ n.1 = 13 ∨ n.1 = 17 ∨ n.1 = 19 ∨ n.1 = 23 ∨ n.1 = 29 ∨
          n.1 = 31 ∨ n.1 = 37 ∨ n.1 = 41 ∨ n.1 = 43 ∨ n.1 = 47 ∨ n.1 = 53)
          ⟨p, Nat.lt_succ_of_le hp_le57⟩ h11
          (hp_ndvd 2 (by omega) (by omega)) (hp_ndvd 3 (by omega) (by omega))
          (hp_ndvd 5 (by omega) (by omega)) (hp_ndvd 7 (by omega) (by omega))
      rcases hp_cases with hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq |
          hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq
      · obtain ⟨r, hr, hmem⟩ :=
            hdeg1_root 11 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        have hr_eq : r = 7 := (by decide : ∀ x : ZMod 11, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 →
            x = 7) r hr
        rw [hr_eq] at hmem
        exact hdeg3_principal 1 1 1 (-1) 11 (hmem 1 1 1 (-1) (by decide)) hnorm11 (hPnorm_eq_p.trans
            hp_eq).symm
      · obtain ⟨r, hr, hmem⟩ :=
            hdeg1_root 13 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        have hr_eq : r = 9 := (by decide : ∀ x : ZMod 13, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 →
            x = 9) r hr
        rw [hr_eq] at hmem
        exact hdeg3_principal 1 1 1 0 13 (hmem 1 1 1 0 (by decide)) hnorm13 (hPnorm_eq_p.trans
            hp_eq).symm
      · obtain ⟨r, hr, hmem⟩ :=
            hdeg1_root 17 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        have hr_eq : r = 11 := (by decide : ∀ x : ZMod 17, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 →
            x = 11) r hr
        rw [hr_eq] at hmem
        exact hdeg3_principal 2 0 (-1) 0 (-17) (hmem 2 0 (-1) 0 (by decide)) hnorm17
            (hPnorm_eq_p.trans hp_eq).symm
      · obtain ⟨r, hr, _⟩ :=
            hdeg1_root 19 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        exact absurd hr ((by decide : ∀ x : ZMod 19, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 ≠ 0) r)
      · obtain ⟨r, hr, hmem⟩ :=
            hdeg1_root 23 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        have hr_eq : r = 8 ∨ r = 11 ∨ r = 20 :=
          (by decide : ∀ x : ZMod 23, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 →
            x = 8 ∨ x = 11 ∨ x = 20) r hr
        rcases hr_eq with rfl | rfl | rfl
        · exact hdeg3_principal (-3) 1 1 0 (-23) (hmem (-3) 1 1 0 (by decide)) hnorm23a
            (hPnorm_eq_p.trans hp_eq).symm
        · exact hdeg3_principal 1 (-4) 0 1 (-23) (hmem 1 (-4) 0 1 (by decide)) hnorm23b
            (hPnorm_eq_p.trans hp_eq).symm
        · exact hdeg3_principal 1 0 (-1) (-2) 23 (hmem 1 0 (-1) (-2) (by decide)) hnorm23c
            (hPnorm_eq_p.trans hp_eq).symm
      · obtain ⟨r, hr, hmem⟩ :=
            hdeg1_root 29 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        have hr_eq : r = 4 := (by decide : ∀ x : ZMod 29, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 →
            x = 4) r hr
        rw [hr_eq] at hmem
        exact hdeg3_principal 2 1 0 (-1) 29 (hmem 2 1 0 (-1) (by decide)) hnorm29 (hPnorm_eq_p.trans
            hp_eq).symm
      · obtain ⟨r, hr, _⟩ :=
            hdeg1_root 31 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        exact absurd hr ((by decide : ∀ x : ZMod 31, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 ≠ 0) r)
      · obtain ⟨r, hr, _⟩ :=
            hdeg1_root 37 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        exact absurd hr ((by decide : ∀ x : ZMod 37, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 ≠ 0) r)
      · obtain ⟨r, hr, hmem⟩ :=
            hdeg1_root 41 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        have hr_eq : r = 21 := (by decide : ∀ x : ZMod 41, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 →
            x = 21) r hr
        rw [hr_eq] at hmem
        exact hdeg3_principal 2 4 4 1 41 (hmem 2 4 4 1 (by decide)) hnorm41 (hPnorm_eq_p.trans
            hp_eq).symm
      · obtain ⟨r, hr, _⟩ :=
            hdeg1_root 43 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        exact absurd hr ((by decide : ∀ x : ZMod 43, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 ≠ 0) r)
      · obtain ⟨r, hr, hmem⟩ :=
            hdeg1_root 47 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        have hr_eq : r = 19 := (by decide : ∀ x : ZMod 47, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 →
            x = 19) r hr
        rw [hr_eq] at hmem
        exact hdeg3_principal 4 (-1) (-1) 0 47 (hmem 4 (-1) (-1) 0 (by decide)) hnorm47
            (hPnorm_eq_p.trans hp_eq).symm
      · obtain ⟨r, hr, hmem⟩ :=
            hdeg1_root 53 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        have hr_eq : r = 25 := (by decide : ∀ x : ZMod 53, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 →
            x = 25) r hr
        rw [hr_eq] at hmem
        exact hdeg3_principal 1 0 1 (-1) 53 (hmem 1 0 1 (-1) (by decide)) hnorm53 (hPnorm_eq_p.trans
            hp_eq).symm
    · have hp_small : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        have hge2 : 2 ≤ p := hp_prime.two_le
        have h2 : p = 2 ∨ p % 2 ≠ 0 := by
          by_cases hmod : p % 2 = 0
          · left
            have h := hp_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hmod)
            omega
          · exact Or.inr hmod
        have h3 : p = 3 ∨ p % 3 ≠ 0 := by
          by_cases hmod : p % 3 = 0
          · left
            have h := hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hmod)
            omega
          · exact Or.inr hmod
        omega
      rcases hp_small with hp2 | hp3 | hp5 | hp7
      · have h2 : (2 : F) = 0 := by rw [hp2, Nat.cast_ofNat] at hp_cast; exact hp_cast
        have h2d : 2 ^ d = Ideal.absNorm P := hp2 ▸ hpd
        have hd_le5 : d ≤ 5 := by
          by_contra hgt
          have hd6 : 6 ≤ d := by omega
          have h64 : 64 ≤ 2 ^ d := by
            calc 64 = 2 ^ 6 := by norm_num
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd6
          omega
        have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
        rcases hd_cases with hd1 | hd2 | hd3 | hd4 | hd5
        · have ht2 : t ^ 2 = t := by rw [hp2, hd1] at hpow_card; exact hpow_card
          have ht4 : t ^ 4 = t := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ht2, ht2]
          have ht16 : t ^ 16 = t := by rw [show (16 : ℕ) = 4 * 4 from rfl, pow_mul, ht4, ht4]
          exact False.elim (hp2_kill t hf h2 (Or.inr ht16))
        · have ht4 : t ^ 4 = t := by rw [hp2, hd2] at hpow_card; exact hpow_card
          have ht16 : t ^ 16 = t := by rw [show (16 : ℕ) = 4 * 4 from rfl, pow_mul, ht4, ht4]
          exact False.elim (hp2_kill t hf h2 (Or.inr ht16))
        · have ht8_eq : t ^ 8 = t := by rw [hp2, hd3] at hpow_card; exact hpow_card
          exact False.elim (hp2_kill t hf h2 (Or.inl ht8_eq))
        · have ht16 : t ^ 16 = t := by rw [hp2, hd4] at hpow_card; exact hpow_card
          exact False.elim (hp2_kill t hf h2 (Or.inr ht16))
        · have hP32 : Ideal.absNorm P = 32 := by rw [← h2d, hd5]; norm_num
          have h2_mem : (2 : NumberField.RingOfIntegers K45) ∈ P :=
            (Ideal.Quotient.eq_zero_iff_mem).mp ((hmap_two (Ideal.Quotient.mk P)).trans h2)
          have hnorm2 : Algebra.norm ℚ (((2 : NumberField.RingOfIntegers K45) : K45)) = (32 : ℤ) :=
              by
            have h2alg : ((2 : NumberField.RingOfIntegers K45) : K45) = algebraMap ℚ K45 2 :=
              (hmap_two (algebraMap (NumberField.RingOfIntegers K45) K45)).trans
                (hmap_two (algebraMap ℚ K45)).symm
            rw [h2alg, Algebra.norm_algebraMap, h_finrank]
            norm_num
          exact hprincipal_of_norm_eq P hPne 2 h2_mem
            (by rw [habsNorm_of_rat_norm 2 32 hnorm2, hP32]; decide)
      · have h3 : (3 : F) = 0 := by rw [hp3, Nat.cast_ofNat] at hp_cast; exact hp_cast
        have h3d : 3 ^ d = Ideal.absNorm P := hp3 ▸ hpd
        have hd_le3 : d ≤ 3 := by
          by_contra hgt
          have hd4 : 4 ≤ d := by omega
          have h81 : 81 ≤ 3 ^ d := by
            calc 81 = 3 ^ 4 := by norm_num
              _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd4
          omega
        have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
        rcases hd_cases with hd1 | hd2 | hd3
        · have ht3 : t ^ 3 = t := by rw [hp3, hd1] at hpow_card; exact hpow_card
          have ht9_eq : t ^ 9 = t := by rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul, ht3, ht3]
          exact False.elim (hp3_kill t hf h3 (Or.inl ht9_eq))
        · have ht9_eq : t ^ 9 = t := by rw [hp3, hd2] at hpow_card; exact hpow_card
          exact False.elim (hp3_kill t hf h3 (Or.inl ht9_eq))
        · have ht27 : t ^ 27 = t := by rw [hp3, hd3] at hpow_card; exact hpow_card
          exact False.elim (hp3_kill t hf h3 (Or.inr ht27))
      · have h5 : (5 : F) = 0 := by rw [hp5, Nat.cast_ofNat] at hp_cast; exact hp_cast
        rcases hp5_split t hf h5 with ⟨r, hr_cases, hr_zero⟩
        let π : NumberField.RingOfIntegers K45 := (r : NumberField.RingOfIntegers K45) - thetaO
        have hπ_mem : π ∈ P := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          rw [hmap_sub_int (Ideal.Quotient.mk P) r thetaO]
          exact hr_zero
        have hπ_norm : Algebra.norm ℚ (π : K45) = (5 : ℤ) := by
          have hcoe : (π : K45) = (r : K45) - theta45 :=
            hmap_sub_int (algebraMap (NumberField.RingOfIntegers K45) K45) r thetaO
          rw [hcoe, hnorm_lin r]
          rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num
        have hspan5 : Ideal.absNorm (Ideal.span {π}) = 5 := by
          rw [habsNorm_of_rat_norm π 5 hπ_norm]; decide
        have hP_dvd5 : Ideal.absNorm P ∣ 5 := by
          rw [← hspan5]
          exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hπ_mem)
        have hP5 : Ideal.absNorm P = 5 :=
          (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hP_dvd5).resolve_left hPnorm_ne1
        exact hprincipal_of_norm_eq P hPne π hπ_mem (hspan5.trans hP5.symm)
      · have h7d : 7 ^ d = Ideal.absNorm P := hp7 ▸ hpd
        have hd_le2 : d ≤ 2 := by
          by_contra hgt
          have hd3 : 3 ≤ d := by omega
          have h343 : 343 ≤ 7 ^ d := by
            calc 343 = 7 ^ 3 := by norm_num
              _ ≤ 7 ^ d := Nat.pow_le_pow_right (by norm_num) hd3
          omega
        have ht49 : t ^ 49 = t := by
          have hd_cases : d = 1 ∨ d = 2 := by omega
          rcases hd_cases with hd1 | hd2
          · have ht7_eq : t ^ 7 = t := by rw [hp7, hd1] at hpow_card; exact hpow_card
            rw [show (49 : ℕ) = 7 * 7 from rfl, pow_mul, ht7_eq, ht7_eq]
          · rw [hp7, hd2] at hpow_card; exact hpow_card
        have hChar7 : CharP F 7 := hp7 ▸ hCharP
        exact False.elim (hp7_kill t hf ht49)
  clear hnorm_lin hnorm11 hnorm13 hnorm17 hnorm23a hnorm23b hnorm23c hnorm29 hnorm41 hnorm47 hnorm53
    hprincipal_of_norm_eq habsNorm_of_rat_norm hp2_kill hp3_kill hp5_split hp7_kill
    hmap_f_eq hmap_f hmap_two hmap_sub_int hmap_deg3 hdeg1_root_abs hθO5 thetaO htheta_mem
  have h_mink_lt :
      (4 / Real.pi) ^ (2 : ℕ) *
        (((5 : ℕ).factorial : ℝ) / (5 : ℝ) ^ (5 : ℕ) * Real.sqrt |(848569 : ℝ)|) < 58 := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hdiv : 4 / Real.pi < 4 / (3.1415 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
    have hsq : (4 / Real.pi) ^ (2 : ℕ) < (4 / (3.1415 : ℝ)) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ hdiv (by positivity) (by norm_num)
    have hsqrt : Real.sqrt |(848569 : ℝ)| < 922 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 848569), Real.sqrt_lt' (by norm_num)]
      norm_num
    have hfac : ((5 : ℕ).factorial : ℝ) / (5 : ℝ) ^ (5 : ℕ) = 120 / 3125 := by
      norm_num [Nat.factorial]
    rw [hfac]
    have h1 : (120 / 3125 : ℝ) * Real.sqrt |(848569 : ℝ)| < (120 / 3125 : ℝ) * 922 :=
      mul_lt_mul_of_pos_left hsqrt (by norm_num)
    have h2 : (4 / Real.pi) ^ (2 : ℕ) * ((120 / 3125 : ℝ) * Real.sqrt |(848569 : ℝ)|) <
        (4 / (3.1415 : ℝ)) ^ (2 : ℕ) * ((120 / 3125 : ℝ) * 922) := by
      calc (4 / Real.pi) ^ (2 : ℕ) * ((120 / 3125 : ℝ) * Real.sqrt |(848569 : ℝ)|)
          < (4 / Real.pi) ^ (2 : ℕ) * ((120 / 3125 : ℝ) * 922) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ < (4 / (3.1415 : ℝ)) ^ (2 : ℕ) * ((120 / 3125 : ℝ) * 922) :=
            mul_lt_mul_of_pos_right hsq (by norm_num)
    linarith [h2, (by norm_num : (4 / (3.1415 : ℝ)) ^ (2 : ℕ) * ((120 / 3125 : ℝ) * 922) < 58)]
  have h_ind : ∀ n : ℕ, n ≤ 57 →
      ∀ I : Ideal (NumberField.RingOfIntegers K45),
        I ≠ ⊥ → Ideal.absNorm I = n → Submodule.IsPrincipal I := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn I hIne hInorm
      by_cases hn0 : n = 0
      · exfalso
        exact hIne (Ideal.absNorm_eq_zero_iff.mp (hInorm.trans hn0))
      by_cases hn1 : n = 1
      · have htop : I = ⊤ := Ideal.absNorm_eq_one_iff.mp (hInorm.trans hn1)
        rw [Submodule.isPrincipal_iff]
        refine ⟨1, ?_⟩
        change I = Ideal.span {1}
        rw [htop, Ideal.span_singleton_one]
      have hIne_top : I ≠ ⊤ := fun htop =>
        hn1 (hInorm.symm.trans (Ideal.absNorm_eq_one_iff.mpr htop))
      obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hIne_top
      have hPne : P ≠ ⊥ := fun hbot => hIne (le_bot_iff.mp (hbot ▸ hIP))
      rcases Ideal.dvd_iff_le.mpr hIP with ⟨J, hJ⟩
      have hJne : J ≠ ⊥ := fun hbot => hIne (by rw [hJ, hbot, Ideal.mul_bot])
      have hmul : Ideal.absNorm P * Ideal.absNorm J = n := by
        rw [← map_mul, ← hJ, hInorm]
      have hPnorm_ne0 : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr hPne
      have hPnorm_ne1 : Ideal.absNorm P ≠ 1 := (Ideal.absNorm_eq_one_iff).not.mpr hPmax.ne_top
      have hJnorm_ne0 : Ideal.absNorm J ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr hJne
      have hP_ge2 : 2 ≤ Ideal.absNorm P := by omega
      have hJ_ge1 : 1 ≤ Ideal.absNorm J := by omega
      have hP_le57 : Ideal.absNorm P ≤ 57 := by nlinarith
      have hJ_lt : Ideal.absNorm J < n := by nlinarith
      have hP_prin : Submodule.IsPrincipal P := h_max P hPmax hPne hP_le57
      have hJ_prin : Submodule.IsPrincipal J := ih (Ideal.absNorm J) hJ_lt (by omega) J hJne rfl
      rcases hP_prin.principal with ⟨a, ha⟩
      rcases hJ_prin.principal with ⟨b, hb⟩
      change P = Ideal.span {a} at ha
      change J = Ideal.span {b} at hb
      rw [Submodule.isPrincipal_iff]
      refine ⟨a * b, ?_⟩
      change I = Ideal.span {a * b}
      rw [hJ, ha, hb, Ideal.span_singleton_mul_span_singleton]
  refine IsPrincipalIdealRing.mk fun I => ?_
  by_cases hIbot : I = ⊥
  · rw [Submodule.isPrincipal_iff]
    refine ⟨0, ?_⟩
    change I = Ideal.span {0}
    rw [hIbot, Ideal.span_singleton_zero]
  · have hIne0 : I ≠ 0 := by rwa [Ideal.zero_eq_bot]
    have hImem : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers K45)) :=
      mem_nonZeroDivisors_of_ne_zero hIne0
    obtain ⟨I', hI'_cls, hI'_norm⟩ :=
      NumberField.exists_ideal_in_class_of_norm_le (ClassGroup.mk0 ⟨I, hImem⟩)
    rw [h_cplx, h_finrank, h_discr] at hI'_norm
    have hI'_lt58 : (Ideal.absNorm I'.val : ℝ) < 58 := lt_of_le_of_lt hI'_norm h_mink_lt
    have hI'_le57 : Ideal.absNorm I'.val ≤ 57 := by
      have hlt : Ideal.absNorm I'.val < 58 := by exact_mod_cast hI'_lt58
      omega
    have hI'_ne_bot : I'.val ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot]
      exact nonZeroDivisors.coe_ne_zero I'
    have hI'_prin : Submodule.IsPrincipal I'.val :=
      h_ind (Ideal.absNorm I'.val) hI'_le57 I'.val hI'_ne_bot rfl
    have hI'_one : ClassGroup.mk0 I' = 1 :=
      (ClassGroup.mk0_eq_one_iff I'.property).mpr hI'_prin
    have hI_one : ClassGroup.mk0 ⟨I, hImem⟩ = 1 := hI'_cls.symm.trans hI'_one
    exact (ClassGroup.mk0_eq_one_iff hImem).mp hI_one

end SingmastersConjecture
