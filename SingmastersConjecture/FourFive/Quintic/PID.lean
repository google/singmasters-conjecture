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
# Principal Ideal Domain Property of `𝒪_{K45}`

Proves that the ring of integers of `K45` is a PID (class number 1).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 400000 in
-- Minkowski bound, Frobenius prime eliminations, and 10 witness norm checks
/-- Proves that the ring of integers of `K45` is a PID (class number 1). -/
theorem quintic_ring_is_pid [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_discr : NumberField.discr K45 = 848569)
    (h_cplx : NumberField.InfinitePlace.nrComplexPlaces K45 = 2) :
    IsPrincipalIdealRing (NumberField.RingOfIntegers K45) :=
by
  have h_finrank := QuinticAux.finrank_K45
  have hθ5 := QuinticAux.theta45_rel
  let thetaO : NumberField.RingOfIntegers K45 :=
    ⟨theta45, h_ok ▸ Algebra.subset_adjoin (Set.mem_singleton theta45)⟩
  have hθO5 : thetaO ^ 5 - 5 * thetaO ^ 3 + 4 * thetaO + 5 = 0 := Subtype.ext hθ5
  have hdeg1_root_abs : ∀ {R F : Type} [CommRing R] [Field F] [Fintype F]
      (mk : R →+* F) (θ : R) (q : ℕ) (hq : q.Prime) [CharP F q], Fintype.card F = q →
      mk θ ^ 5 - 5 * mk θ ^ 3 + 4 * mk θ + 5 = 0 →
      ∃ r : ZMod q, r ^ 5 - 5 * r ^ 3 + 4 * r + 5 = 0 ∧
        ∀ (a₀ a₁ a₂ a₃ : ℤ),
          (a₀ : ZMod q) + a₁ * r + a₂ * r ^ 2 + a₃ * r ^ 3 = 0 →
          mk ((a₀ : R) + a₁ * θ + a₂ * θ ^ 2 + a₃ * θ ^ 3) = 0 := by
    intro R F _ _ _ mk θ q hq _ hcardq hf
    have : Fact q.Prime := ⟨hq⟩
    let φ : ZMod q →+* F := ZMod.castHom dvd_rfl F
    have hφ_inj := RingHom.injective φ
    obtain ⟨r, hr⟩ := ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [ZMod.card, hcardq]⟩).2 (mk θ)
    refine ⟨r, hφ_inj (by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hr]; exact hf),
      fun a₀ a₁ a₂ a₃ hp => ?_⟩
    rw [show mk ((a₀ : R) + a₁ * θ + a₂ * θ ^ 2 + a₃ * θ ^ 3) =
      φ ((a₀ : ZMod q) + a₁ * r + a₂ * r ^ 2 + a₃ * r ^ 3) by
        simp only [map_add, map_mul, map_pow, map_intCast, hr], hp, map_zero]
  have hp2_kill : ∀ {R : Type} [CommRing R] [Nontrivial R] (t : R),
      t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 → (2 : R) = 0 → (t ^ 8 = t ∨ t ^ 16 = t) → False := by
    intro R _ _ t hf h2 hpow
    have ht8 : t ^ 8 = t ^ 4 + t ^ 3 + t := by
      linear_combination (t ^ 3 + t) * hf + (2 * t ^ 6 - 3 * t ^ 3 - 2 * t ^ 2 - 3 * t) * h2
    rcases hpow with ht8_eq | ht16
    · have hr8 : t ^ 4 + t ^ 3 = 0 := by linear_combination -ht8 + ht8_eq
      exact one_ne_zero (by
        linear_combination hf + (t + 1) * hr8 - (t ^ 5 + t ^ 4 - 2 * t ^ 3 + 2 * t + 2) * h2)
    · have ht16_val : t ^ 16 = t ^ 3 + t ^ 2 := by
        rw [show (16 : ℕ) = 8 * 2 from rfl, pow_mul, ht8]
        linear_combination t ^ 3 * hf + (t ^ 7 + 3 * t ^ 6 + t ^ 5 - t ^ 4 - 3 * t ^ 3) * h2
      have hr16 : t ^ 3 + t ^ 2 + t = 0 := by linear_combination -ht16_val + ht16 + t * h2
      exact one_ne_zero (by
        linear_combination (t ^ 2 + 1) * hf + (t ^ 4 + t ^ 3 + t) * hr16 -
          (t ^ 7 + t ^ 6 - t ^ 5 + t ^ 4 + 3 * t ^ 2 + 2 * t + 2) * h2)
  have hp3_kill : ∀ {R : Type} [CommRing R] [Nontrivial R] (t : R),
      t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 → (3 : R) = 0 → (t ^ 9 = t ∨ t ^ 27 = t) → False := by
    intro R _ _ t hf h3 hpow
    have ht9 : t ^ 9 = t ^ 4 + t ^ 3 - t ^ 2 := by
      linear_combination (t ^ 4 - t ^ 2) * hf +
        (2 * t ^ 7 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 3 + 2 * t ^ 2) * h3
    rcases hpow with ht9_eq | ht27
    · have hr9 : t ^ 4 + t ^ 3 - t ^ 2 - t = 0 := by linear_combination -ht9 + ht9_eq
      exact one_ne_zero (by
        linear_combination -hf + (t - 1) * hr9 - (t ^ 3 - t - 2) * h3)
    · have ht27_step : t ^ 27 = t ^ 7 - t ^ 5 + t ^ 4 + t ^ 3 - t ^ 2 := by
        rw [show (27 : ℕ) = 9 * 3 from rfl, pow_mul, ht9]
        have hfrob : (t ^ 4 + t ^ 3 - t ^ 2) ^ 3 = t ^ 3 * t ^ 9 + t ^ 9 - t ^ 6 := by
          linear_combination (t ^ 11 - 2 * t ^ 9 + t ^ 7) * h3
        rw [hfrob, ht9]; ring
      have ht27_val : t ^ 27 = t ^ 4 - t ^ 3 - t + 1 := by
        rw [ht27_step]
        linear_combination (t ^ 2 + 1) * hf + (t ^ 5 + t ^ 3 - 2 * t ^ 2 - t - 2) * h3
      have hr27 : t ^ 4 - t ^ 3 + t + 1 = 0 := by linear_combination -ht27_val + ht27 + t * h3
      exact one_ne_zero (by
        linear_combination (t ^ 3 + t ^ 2 - 1) * hf + (-t ^ 4 + t ^ 3 + t) * hr27 -
          (t ^ 7 - 2 * t ^ 6 - 2 * t ^ 5 + t ^ 4 + 5 * t ^ 3 + 2 * t ^ 2 - t - 2) * h3)
  have hp5_split : ∀ {R : Type} [CommRing R] [IsDomain R] (t : R),
      t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 → (5 : R) = 0 →
      ∃ r : ℤ, (r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2) ∧ (r : R) - t = 0 := by
    intro R _ _ t hf h5
    have hprod5 : (t + 2) * (t + 1) * t * (t - 1) * (t - 2) = 0 := by linear_combination hf - h5
    simp only [mul_eq_zero] at hprod5
    rcases hprod5 with (((h1 | h2) | h3) | h4) | h5'
    · exact ⟨-2, Or.inl rfl, by push_cast; linear_combination -h1⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by push_cast; linear_combination -h2⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inl rfl)), by push_cast; linear_combination -h3⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by push_cast; linear_combination -h4⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by push_cast; linear_combination -h5'⟩
  have hp7_kill : ∀ {R : Type} [CommRing R] [IsDomain R] [CharP R 7] (t : R),
      t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 → t ^ 49 = t → False := by
    intro R _ _ _ t hf ht49
    have h7 : (7 : R) = 0 := CharP.cast_eq_zero R 7
    have ht7 : t ^ 7 = 2 * t ^ 2 + t + 3 := by
      linear_combination (t ^ 2 + 5) * hf + (3 * t ^ 3 - t ^ 2 - 3 * t - 4) * h7
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have ht49_val : t ^ 49 = 2 * (2 * t ^ 2 + t + 3) ^ 2 + (2 * t ^ 2 + t + 3) + 3 := by
      rw [show (49 : ℕ) = 7 * 7 from rfl, pow_mul, ht7, add_pow_char, add_pow_char, mul_pow]
      have h2_7 : (2 : R) ^ 7 = 2 := by linear_combination 18 * h7
      have h3_7 : (3 : R) ^ 7 = 3 := by linear_combination 312 * h7
      rw [h2_7, h3_7, ← pow_mul, mul_comm 2 7, pow_mul, ht7]
    have hfac7 : (t + 3) * (t - 3) ^ 3 = 0 := by
      linear_combination -ht49_val + ht49 - (t ^ 4 + 2 * t ^ 3 + 4 * t ^ 2 - 6 * t + 15) * h7
    rcases mul_eq_zero.mp hfac7 with htm3 | ht3_pow
    · have h4 : ((4 : ℕ) : R) = 0 := by
        push_cast; rw [show t = -3 by linear_combination htm3] at hf
        linear_combination hf + 17 * h7
      exact absurd ((CharP.cast_eq_zero_iff R 7 4).mp h4) (by decide)
    · have h6 : ((6 : ℕ) : R) = 0 := by
        push_cast
        rw [show t = 3 by linear_combination eq_zero_of_pow_eq_zero ht3_pow] at hf
        linear_combination hf - 17 * h7
      exact absurd ((CharP.cast_eq_zero_iff R 7 6).mp h6) (by decide)
  have hprincipal_of_norm_eq : ∀ (P : Ideal (NumberField.RingOfIntegers K45)),
      P ≠ ⊥ → ∀ (π : NumberField.RingOfIntegers K45),
      π ∈ P → Ideal.absNorm (Ideal.span {π}) = Ideal.absNorm P → Submodule.IsPrincipal P := by
    intro P hPne π hπ hnorm_eq
    rcases Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hπ) with ⟨L, hL⟩
    have hmul : Ideal.absNorm (Ideal.span {π}) = Ideal.absNorm P * Ideal.absNorm L := by
      rw [hL, map_mul]
    have hPnorm_ne0 : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr hPne
    have hLtop : L = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
      Nat.mul_left_cancel (Nat.pos_of_ne_zero hPnorm_ne0) (by omega)
    exact ⟨⟨π, show P = Ideal.span {π} by rw [hL, hLtop, Ideal.mul_top]⟩⟩
  have habsNorm_of_rat_norm : ∀ (π : NumberField.RingOfIntegers K45) (d : ℤ),
      Algebra.norm ℚ (π : K45) = (d : ℚ) → Ideal.absNorm (Ideal.span {π}) = d.natAbs := by
    intro π d hd
    have hint : Algebra.norm ℤ π = d := Int.cast_injective (α := ℚ) (by
      rw [Algebra.coe_norm_int, hd])
    rw [Ideal.absNorm_span_singleton, hint]
  let C := QuinticAux.companionMat45
  have hC2 : C ^ 2 = !![0, 0, 0, -5, 0; 0, 0, 0, -4, -5; 1, 0, 0, 0, -4;
      0, 1, 0, 5, 0; 0, 0, 1, 0, 5] := by decide
  have hC3 : C ^ 3 = !![0, 0, -5, 0, -25; 0, 0, -4, -5, -20; 0, 0, 0, -4, -5;
      1, 0, 5, 0, 21; 0, 1, 0, 5, 0] := by rw [pow_succ, hC2]; decide
  let matDeg3 : ℤ → ℤ → ℤ → ℤ → Matrix (Fin 5) (Fin 5) ℤ := fun a₀ a₁ a₂ a₃ =>
    a₀ • 1 + a₁ • C + a₂ • C ^ 2 + a₃ • C ^ 3
  have hdet_chk : ∀ {a₀ a₁ a₂ a₃ d : ℤ} (N : Matrix (Fin 5) (Fin 5) ℤ),
      matDeg3 a₀ a₁ a₂ a₃ = N →
      (∑ i : Fin 5, ∑ j : Fin 4, (-1 : ℤ) ^ (i : ℕ) * N 0 i *
        ((-1 : ℤ) ^ (j : ℕ) * N 1 (i.succAbove j) *
          (let M := (N.submatrix Fin.succ i.succAbove).submatrix Fin.succ j.succAbove
           M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 -
             M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 - M 0 2 * M 1 1 * M 2 0))) = d →
      (matDeg3 a₀ a₁ a₂ a₃).det = d := by
    intro a₀ a₁ a₂ a₃ d N h hd; rw [h, QuinticAux.det5_eq, ← hd]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; simp only [Matrix.det_fin_three, Matrix.submatrix_apply]; ring
  have hdet10 : (matDeg3 1 1 1 (-1)).det = 11 ∧ (matDeg3 1 1 1 0).det = 13 ∧
      (matDeg3 2 0 (-1) 0).det = -17 ∧ (matDeg3 (-3) 1 1 0).det = -23 ∧
      (matDeg3 1 (-4) 0 1).det = -23 ∧ (matDeg3 1 0 (-1) (-2)).det = 23 ∧
      (matDeg3 2 1 0 (-1)).det = 29 ∧ (matDeg3 2 4 4 1).det = 41 ∧
      (matDeg3 4 (-1) (-1) 0).det = 47 ∧ (matDeg3 1 0 1 (-1)).det = 53 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hdet_chk !![1, 0, 5, -5, 20; 1, 1, 4, 1, 11; 1, 1, 1, 4, 1;
        -1, 1, -4, 6, -16; 0, -1, 1, -4, 6]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
    · exact hdet_chk !![1, 0, 0, -5, -5; 1, 1, 0, -4, -9; 1, 1, 1, 0, -4;
        0, 1, 1, 6, 5; 0, 0, 1, 1, 6]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
    · exact hdet_chk !![2, 0, 0, 5, 0; 0, 2, 0, 4, 5; -1, 0, 2, 0, 4;
        0, -1, 0, -3, 0; 0, 0, -1, 0, -3]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
    · exact hdet_chk !![-3, 0, 0, -5, -5; 1, -3, 0, -4, -9; 1, 1, -3, 0, -4;
        0, 1, 1, 2, 5; 0, 0, 1, 1, 2]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
    · exact hdet_chk !![1, 0, -5, 0, -5; -4, 1, -4, -5, -4; 0, -4, 1, -4, -5;
        1, 0, 1, 1, 1; 0, 1, 0, 1, 1]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
    · exact hdet_chk !![1, 0, 10, 5, 50; 0, 1, 8, 14, 45; -1, 0, 1, 8, 14;
        -2, -1, -10, -4, -42; 0, -2, -1, -10, -4]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
    · exact hdet_chk !![2, 0, 5, 0, 20; 1, 2, 4, 5, 16; 0, 1, 2, 4, 5;
        -1, 0, -4, 2, -16; 0, -1, 0, -4, 2]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
    · exact hdet_chk !![2, 0, -5, -20, -45; 4, 2, -4, -21, -56; 4, 4, 2, -4, -21;
        1, 4, 9, 22, 41; 0, 1, 4, 9, 22]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
    · exact hdet_chk !![4, 0, 0, 5, 5; -1, 4, 0, 4, 9; -1, -1, 4, 0, 4;
        0, -1, -1, -1, -5; 0, 0, -1, -1, -1]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
    · exact hdet_chk !![1, 0, 5, -5, 25; 0, 1, 4, 1, 15; 1, 0, 1, 4, 1;
        -1, 1, -5, 6, -21; 0, -1, 1, -5, 6]
        (by dsimp only [matDeg3]; rw [hC2, hC3]; decide) (by decide)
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
    have hFcard : Fintype.card F = Ideal.absNorm P := by rw [← Nat.card_eq_fintype_card, hNatCard]
    let t : F := Ideal.Quotient.mk P thetaO
    have hf : t ^ 5 - 5 * t ^ 3 + 4 * t + 5 = 0 := by
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using
        congrArg (Ideal.Quotient.mk P) hθO5
    set p : ℕ := ringChar F
    have hCharP : CharP F p := ringChar.charP F
    have hp_dvd : p ∣ Ideal.absNorm P := by
      rw [← hFcard, ← ringChar.spec]; exact FiniteField.cast_card_eq_zero F
    have hp_ne0 : p ≠ 0 := fun h0 => hPnorm_ne0 (zero_dvd_iff.mp (h0 ▸ hp_dvd))
    have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
    have hp_le57 : p ≤ 57 := (Nat.le_of_dvd (Nat.pos_of_ne_zero hPnorm_ne0) hp_dvd).trans hPnorm
    have : Fact p.Prime := ⟨hp_prime⟩
    let : Algebra (ZMod p) F := ZMod.algebra F p
    set d : ℕ := Module.finrank (ZMod p) F
    have hpd : p ^ d = Ideal.absNorm P := hFcard ▸ FiniteField.pow_finrank_eq_card p F
    have hd_pos : 1 ≤ d := by
      by_contra h0; have hd0 : d = 0 := by omega
      rw [hd0, pow_zero] at hpd; exact hPnorm_ne1 hpd.symm
    have hpow_card : t ^ (p ^ d) = t := by rw [hpd, ← hFcard]; exact FiniteField.pow_card t
    have hp_cast : (p : F) = 0 := CharP.cast_eq_zero F p
    by_cases h11 : 11 ≤ p
    · have hd1 : d = 1 := by
        by_contra hne1
        have h121 : 121 ≤ p ^ d := (show 121 ≤ p ^ 2 by nlinarith).trans
          (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ d))
        omega
      have hPnorm_eq_p : Ideal.absNorm P = p := by rw [← hpd, hd1, pow_one]
      have hdeg1_root : ∀ (q : ℕ) (_hq : q.Prime), CharP F q → Fintype.card F = q →
          ∃ r : ZMod q, r ^ 5 - 5 * r ^ 3 + 4 * r + 5 = 0 ∧
            ∀ (a₀ a₁ a₂ a₃ : ℤ),
              (a₀ : ZMod q) + a₁ * r + a₂ * r ^ 2 + a₃ * r ^ 3 = 0 →
              (a₀ : NumberField.RingOfIntegers K45) + a₁ * thetaO + a₂ * thetaO ^ 2 +
                a₃ * thetaO ^ 3 ∈ P := by
        intro q hq hcharq hcardq; let : CharP F q := hcharq
        obtain ⟨r, hr, hmk0⟩ := hdeg1_root_abs (Ideal.Quotient.mk P) thetaO q hq hcardq hf
        exact ⟨r, hr, fun a₀ a₁ a₂ a₃ hp =>
          (Ideal.Quotient.eq_zero_iff_mem).mp (hmk0 a₀ a₁ a₂ a₃ hp)⟩
      have h_prin3 : ∀ (q : ℕ), p = q → ∀ (a₀ a₁ a₂ a₃ n : ℤ),
          (a₀ : NumberField.RingOfIntegers K45) + a₁ * thetaO + a₂ * thetaO ^ 2 +
            a₃ * thetaO ^ 3 ∈ P →
          (matDeg3 a₀ a₁ a₂ a₃).det = n → n.natAbs = q → Submodule.IsPrincipal P :=
        fun q hp_eq a₀ a₁ a₂ a₃ n hm hdet hna => by
          let π : NumberField.RingOfIntegers K45 :=
            a₀ + a₁ * thetaO + a₂ * thetaO ^ 2 + a₃ * thetaO ^ 3
          have hπ_coe : (π : K45) = a₀ + a₁ * theta45 + a₂ * theta45 ^ 2 + a₃ * theta45 ^ 3 := by
            simp only [π, map_add, map_mul, map_pow, map_intCast]; rfl
          refine hprincipal_of_norm_eq P hPne π hm ?_
          rw [habsNorm_of_rat_norm π n (by
            rw [hπ_coe]; erw [QuinticAux.norm_deg3_K45]; exact congrArg Int.cast hdet),
            hna, hPnorm_eq_p, hp_eq]
      have h_wit : ∀ (q : ℕ), p = q → q.Prime →
          ∀ (a₀ a₁ a₂ a₃ n : ℤ), (matDeg3 a₀ a₁ a₂ a₃).det = n → n.natAbs = q →
          (∀ r : ZMod q, r ^ 5 - 5 * r ^ 3 + 4 * r + 5 = 0 →
            (a₀ : ZMod q) + a₁ * r + a₂ * r ^ 2 + a₃ * r ^ 3 = 0) →
          Submodule.IsPrincipal P := fun q hp_eq hq a₀ a₁ a₂ a₃ n hdet hna hpoly => by
        obtain ⟨r, hr, hmem⟩ :=
          hdeg1_root q hq (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        exact h_prin3 q hp_eq a₀ a₁ a₂ a₃ n (hmem a₀ a₁ a₂ a₃ (hpoly r hr)) hdet hna
      have h_no_root : ∀ (q : ℕ), p = q → q.Prime →
          (∀ r : ZMod q, r ^ 5 - 5 * r ^ 3 + 4 * r + 5 ≠ 0) → False := by
        intro q hp_eq hq hnr
        obtain ⟨r, hr, _⟩ :=
          hdeg1_root q hq (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        exact hnr r hr
      have hp_cases : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨
          p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 := by
        have hp_ndvd : ∀ q : ℕ, 2 ≤ q → q < 11 → p % q ≠ 0 := fun q hq2 hqlt hmod => by
          have := hp_prime.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod); omega
        exact (by decide : ∀ n : Fin 58, 11 ≤ n.1 → n.1 % 2 ≠ 0 → n.1 % 3 ≠ 0 →
          n.1 % 5 ≠ 0 → n.1 % 7 ≠ 0 →
          n.1 = 11 ∨ n.1 = 13 ∨ n.1 = 17 ∨ n.1 = 19 ∨ n.1 = 23 ∨ n.1 = 29 ∨
          n.1 = 31 ∨ n.1 = 37 ∨ n.1 = 41 ∨ n.1 = 43 ∨ n.1 = 47 ∨ n.1 = 53)
          ⟨p, Nat.lt_succ_of_le hp_le57⟩ h11
          (hp_ndvd 2 (by omega) (by omega)) (hp_ndvd 3 (by omega) (by omega))
          (hp_ndvd 5 (by omega) (by omega)) (hp_ndvd 7 (by omega) (by omega))
      rcases hp_cases with hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq |
          hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq
      · exact h_wit 11 hp_eq (by decide) 1 1 1 (-1) 11 hdet10.1 rfl (by decide)
      · exact h_wit 13 hp_eq (by decide) 1 1 1 0 13 hdet10.2.1 rfl (by decide)
      · exact h_wit 17 hp_eq (by decide) 2 0 (-1) 0 (-17) hdet10.2.2.1 rfl (by decide)
      · exact False.elim (h_no_root 19 hp_eq (by decide) (by decide))
      · obtain ⟨r, hr, hmem⟩ :=
          hdeg1_root 23 (by decide) (hp_eq ▸ hCharP) (hFcard.trans (hPnorm_eq_p.trans hp_eq))
        have hr_eq : r = 8 ∨ r = 11 ∨ r = 20 := (by decide : ∀ x : ZMod 23,
          x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = 0 → x = 8 ∨ x = 11 ∨ x = 20) r hr
        rcases hr_eq with rfl | rfl | rfl
        · exact h_prin3 23 hp_eq (-3) 1 1 0 (-23) (hmem (-3) 1 1 0 (by decide)) hdet10.2.2.2.1 rfl
        · exact h_prin3 23 hp_eq 1 (-4) 0 1 (-23) (hmem 1 (-4) 0 1 (by decide))
            hdet10.2.2.2.2.1 rfl
        · exact h_prin3 23 hp_eq 1 0 (-1) (-2) 23 (hmem 1 0 (-1) (-2) (by decide))
            hdet10.2.2.2.2.2.1 rfl
      · exact h_wit 29 hp_eq (by decide) 2 1 0 (-1) 29 hdet10.2.2.2.2.2.2.1 rfl (by decide)
      · exact False.elim (h_no_root 31 hp_eq (by decide) (by decide))
      · exact False.elim (h_no_root 37 hp_eq (by decide) (by decide))
      · exact h_wit 41 hp_eq (by decide) 2 4 4 1 41 hdet10.2.2.2.2.2.2.2.1 rfl (by decide)
      · exact False.elim (h_no_root 43 hp_eq (by decide) (by decide))
      · exact h_wit 47 hp_eq (by decide) 4 (-1) (-1) 0 47 hdet10.2.2.2.2.2.2.2.2.1 rfl (by decide)
      · exact h_wit 53 hp_eq (by decide) 1 0 1 (-1) 53 hdet10.2.2.2.2.2.2.2.2.2 rfl (by decide)
    · have hp_small : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
        have hp2 := hp_prime.two_le
        have h2 : p = 2 ∨ p % 2 ≠ 0 :=
          if hm : p % 2 = 0 then Or.inl (by
            have := hp_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm); omega)
          else Or.inr hm
        have h3 : p = 3 ∨ p % 3 ≠ 0 :=
          if hm : p % 3 = 0 then Or.inl (by
            have := hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm); omega)
          else Or.inr hm
        omega
      rcases hp_small with hp2 | hp3 | hp5 | hp7
      · have h2 : (2 : F) = 0 := by rw [hp2, Nat.cast_ofNat] at hp_cast; exact hp_cast
        have h2d : 2 ^ d = Ideal.absNorm P := hp2 ▸ hpd
        have hd_le5 : d ≤ 5 := by
          by_contra hgt
          have : 64 ≤ 2 ^ d := (by norm_num : 64 ≤ 2 ^ 6).trans
            (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ d))
          omega
        rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with hd | hd | hd | hd | hd5
        · have h : t ^ 2 = t := by have h' := hpow_card; rwa [hp2, hd] at h'
          have h4 : t ^ 4 = t := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h, h]
          exact absurd (Or.inr (by rw [show (16 : ℕ) = 4 * 4 from rfl, pow_mul, h4, h4]))
            (hp2_kill t hf h2)
        · have h : t ^ 4 = t := by have h' := hpow_card; rwa [hp2, hd] at h'
          exact absurd (Or.inr (by rw [show (16 : ℕ) = 4 * 4 from rfl, pow_mul, h, h]))
            (hp2_kill t hf h2)
        · exact absurd (Or.inl (by have h' := hpow_card; rwa [hp2, hd] at h')) (hp2_kill t hf h2)
        · exact absurd (Or.inr (by have h' := hpow_card; rwa [hp2, hd] at h')) (hp2_kill t hf h2)
        · have hP32 : Ideal.absNorm P = 32 := by rw [← h2d, hd5]; norm_num
          have h2_mem : (2 : NumberField.RingOfIntegers K45) ∈ P :=
            (Ideal.Quotient.eq_zero_iff_mem).mp ((map_ofNat (Ideal.Quotient.mk P) 2).trans h2)
          have hnorm2 : Algebra.norm ℚ (((2 : NumberField.RingOfIntegers K45) : K45)) = 32 := by
            have h2alg : ((2 : NumberField.RingOfIntegers K45) : K45) = algebraMap ℚ K45 2 := by
              rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_ofNat, map_ofNat]
            rw [h2alg, Algebra.norm_algebraMap, h_finrank]; norm_num
          exact hprincipal_of_norm_eq P hPne 2 h2_mem
            (by rw [habsNorm_of_rat_norm 2 32 hnorm2, hP32]; decide)
      · have h3 : (3 : F) = 0 := by rw [hp3, Nat.cast_ofNat] at hp_cast; exact hp_cast
        have h3d : 3 ^ d = Ideal.absNorm P := hp3 ▸ hpd
        have hd_le3 : d ≤ 3 := by
          by_contra hgt
          have : 81 ≤ 3 ^ d := (by norm_num : 81 ≤ 3 ^ 4).trans
            (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ d))
          omega
        rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with hd | hd | hd
        · have h : t ^ 3 = t := by have h' := hpow_card; rwa [hp3, hd] at h'
          exact absurd (Or.inl (by rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul, h, h]))
            (hp3_kill t hf h3)
        · exact absurd (Or.inl (by have h' := hpow_card; rwa [hp3, hd] at h')) (hp3_kill t hf h3)
        · exact absurd (Or.inr (by have h' := hpow_card; rwa [hp3, hd] at h')) (hp3_kill t hf h3)
      · have h5 : (5 : F) = 0 := by rw [hp5, Nat.cast_ofNat] at hp_cast; exact hp_cast
        rcases hp5_split t hf h5 with ⟨r, hr_cases, hr_zero⟩
        let π : NumberField.RingOfIntegers K45 := (r : NumberField.RingOfIntegers K45) - thetaO
        have hπ_mem : π ∈ P := (Ideal.Quotient.eq_zero_iff_mem).mp <| by
          simpa only [π, map_sub, map_intCast] using hr_zero
        have hπ_norm : Algebra.norm ℚ (π : K45) = (5 : ℤ) := by
          have hcoe : (π : K45) = (r : K45) - theta45 := by
            simp only [π, map_sub, map_intCast]; rfl
          rw [hcoe]; erw [QuinticAux.norm_sub_K45]
          rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num
        have hspan5 : Ideal.absNorm (Ideal.span {π}) = 5 := by
          rw [habsNorm_of_rat_norm π 5 hπ_norm]; decide
        have hP_dvd5 : Ideal.absNorm P ∣ 5 := hspan5 ▸
          Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hπ_mem)
        have hP5 : Ideal.absNorm P = 5 :=
          (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hP_dvd5).resolve_left hPnorm_ne1
        exact hprincipal_of_norm_eq P hPne π hπ_mem (hspan5.trans hP5.symm)
      · have h7d : 7 ^ d = Ideal.absNorm P := hp7 ▸ hpd
        have hd_le2 : d ≤ 2 := by
          by_contra hgt
          have : 343 ≤ 7 ^ d := (by norm_num : 343 ≤ 7 ^ 3).trans
            (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ d))
          omega
        have ht49 : t ^ 49 = t := by
          rcases (by omega : d = 1 ∨ d = 2) with hd | hd
          · have h : t ^ 7 = t := by have h' := hpow_card; rwa [hp7, hd] at h'
            rw [show (49 : ℕ) = 7 * 7 from rfl, pow_mul, h, h]
          · have h' := hpow_card; rwa [hp7, hd] at h'
        have : CharP F 7 := hp7 ▸ hCharP
        exact False.elim (hp7_kill t hf ht49)
  have h_mink_lt : (4 / Real.pi) ^ (2 : ℕ) *
      (((5 : ℕ).factorial : ℝ) / (5 : ℝ) ^ (5 : ℕ) * Real.sqrt |(848569 : ℝ)|) < 58 := by
    have hsq : (4 / Real.pi) ^ (2 : ℕ) < (4 / (3.1415 : ℝ)) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d4)
        (by positivity) (by norm_num)
    have hsqrt : Real.sqrt |(848569 : ℝ)| < 922 := by
      rw [abs_of_pos (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
    rw [show ((5 : ℕ).factorial : ℝ) / (5 : ℝ) ^ (5 : ℕ) = 120 / 3125 by norm_num [Nat.factorial]]
    have h2 := mul_lt_mul' hsq.le (mul_lt_mul_of_pos_left hsqrt
      (by norm_num : (0 : ℝ) < 120 / 3125)) (by positivity) (by positivity)
    linarith [h2, (by norm_num : (4 / (3.1415 : ℝ)) ^ (2 : ℕ) * ((120 / 3125 : ℝ) * 922) < 58)]
  have h_ind : ∀ n : ℕ, n ≤ 57 →
      ∀ I : Ideal (NumberField.RingOfIntegers K45),
        I ≠ ⊥ → Ideal.absNorm I = n → Submodule.IsPrincipal I := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn I hIne hInorm
      by_cases hn0 : n = 0
      · exact False.elim (hIne (Ideal.absNorm_eq_zero_iff.mp (hInorm.trans hn0)))
      by_cases hn1 : n = 1
      · exact ⟨⟨1, by
          rw [Ideal.absNorm_eq_one_iff.mp (hInorm.trans hn1)]
          exact Ideal.span_singleton_one.symm⟩⟩
      have hIne_top : I ≠ ⊤ := fun htop =>
        hn1 (hInorm.symm.trans (Ideal.absNorm_eq_one_iff.mpr htop))
      obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hIne_top
      have hPne : P ≠ ⊥ := fun hbot => hIne (le_bot_iff.mp (hbot ▸ hIP))
      rcases Ideal.dvd_iff_le.mpr hIP with ⟨J, hJ⟩
      have hJne : J ≠ ⊥ := fun hbot => hIne (by rw [hJ, hbot, Ideal.mul_bot])
      have hmul : Ideal.absNorm P * Ideal.absNorm J = n := by rw [← map_mul, ← hJ, hInorm]
      have hPnorm_ne0 : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr hPne
      have hPnorm_ne1 : Ideal.absNorm P ≠ 1 := (Ideal.absNorm_eq_one_iff).not.mpr hPmax.ne_top
      have hJnorm_ne0 : Ideal.absNorm J ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr hJne
      have hP_ge2 : 2 ≤ Ideal.absNorm P := by omega
      have hJ_ge1 : 1 ≤ Ideal.absNorm J := by omega
      have hP_le : Ideal.absNorm P ≤ 57 := by nlinarith only [hmul, hn, hJ_ge1]
      have hJ_lt : Ideal.absNorm J < n := by nlinarith only [hmul, hP_ge2, hJ_ge1]
      obtain ⟨a, ha⟩ := (h_max P hPmax hPne hP_le).principal
      obtain ⟨b, hb⟩ := (ih (Ideal.absNorm J) hJ_lt (by omega) J hJne rfl).principal
      exact ⟨⟨a * b, by
        change I = Ideal.span {a * b}
        rw [hJ, show P = Ideal.span {a} from ha, show J = Ideal.span {b} from hb,
          Ideal.span_singleton_mul_span_singleton]⟩⟩
  refine IsPrincipalIdealRing.mk fun I => ?_
  by_cases hIbot : I = ⊥
  · exact ⟨⟨0, by rw [hIbot]; exact Ideal.span_singleton_zero.symm⟩⟩
  · have hImem : I ∈ nonZeroDivisors (Ideal (NumberField.RingOfIntegers K45)) :=
      mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
    obtain ⟨I', hI'_cls, hI'_norm⟩ :=
      NumberField.exists_ideal_in_class_of_norm_le (ClassGroup.mk0 ⟨I, hImem⟩)
    rw [h_cplx, h_finrank, h_discr] at hI'_norm
    have hI'_lt58 : Ideal.absNorm I'.val < 58 := by
      exact_mod_cast lt_of_le_of_lt hI'_norm h_mink_lt
    have hI'_prin := h_ind (Ideal.absNorm I'.val) (by omega) I'.val
      (by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.coe_ne_zero I') rfl
    exact (ClassGroup.mk0_eq_one_iff hImem).mp
      (hI'_cls.symm.trans ((ClassGroup.mk0_eq_one_iff I'.property).mpr hI'_prin))

end SingmastersConjecture
