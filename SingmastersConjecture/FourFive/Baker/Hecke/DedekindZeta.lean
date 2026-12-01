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

@[expose] public section

namespace SingmastersConjecture

section
open Real Finset
open ENNReal (ofReal ofReal_pow ofReal_prod_of_nonneg ofReal_sum_of_nonneg ofReal_le_ofReal)
open Ideal (absNorm absNorm_span_singleton inertiaDeg' under zero_eq_bot span_singleton_eq_bot
 isPrime_of_prime inertiaDeg'_pos primesOver ramificationIdx_pos inertiaDeg_pos
 sum_ramification_inertia_eq_finrank)
open UniqueFactorizationMonoid (normalizedFactors prod_normalizedFactors prime_of_normalized_factor)
theorem dedekind_zeta_tsum_le (N : Type) [Field N] [NumberField N]
    (s : ℝ) (hs : 1 < s) :
    ∑' I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)),
      ENNReal.ofReal (((Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers N)) : ℝ)) ^ (-s)) ≤
    ENNReal.ofReal ((s / (s - 1)) ^ (Module.finrank ℚ N)) :=
by
 classical
 let R := NumberField.RingOfIntegers N; let D := Module.finrank ℚ N
 let NZI := nonZeroDivisors (Ideal R); let pI (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}
 let pf (p) := IsDedekindDomain.primesOverFinset (pI p) R
 let p_of (P : Ideal R) := absNorm (under ℤ P); let f_of (P) := (pI (p_of P)).inertiaDeg' P
 have hpI {p : ℕ} (hp : Nat.Prime p) : (pI p).IsMaximal ∧ (pI p : Ideal ℤ) ≠ ⊥ :=
  ⟨PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible,
   by simpa [pI, span_singleton_eq_bot] using hp.ne_zero⟩
 have hpp {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
   Nat.Prime (p_of P) ∧ P ∈ pf (p_of P) ∧ absNorm P = (p_of P) ^ (f_of P) ∧ 0 < f_of P := by
  have : NeZero P := ⟨by simpa [zero_eq_bot] using hP0⟩; have hp := Nat.absNorm_under_prime P
  let g := Submodule.IsPrincipal.generator (under ℤ P)
  have : P.LiesOver (pI (p_of P)) := ⟨Eq.symm <| (by
    dsimp only [pI]; rw [← Submodule.IsPrincipal.span_singleton_generator (under ℤ P), show
      p_of P = g.natAbs by dsimp [p_of]; rw [← Submodule.IsPrincipal.span_singleton_generator
       (under ℤ P), absNorm_span_singleton (S := ℤ) g, Algebra.norm_self ℤ]; rfl,
     Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs g)⟩
  have : (pI (p_of P)).IsMaximal := (hpI hp).1; exact ⟨hp,
   (IsDedekindDomain.mem_primesOverFinset_iff (hpI hp).2 R).2 ⟨hP, inferInstance⟩,
   Ideal.absNorm_eq_pow_inertiaDeg' P hp, inertiaDeg'_pos _ P⟩
 have hcard (p : ℕ) (hp : Nat.Prime p) : (pf p).card ≤ D := by
  obtain ⟨_, hpI0⟩ := hpI hp; let : Fintype ((pI p).primesOver R) := Fintype.ofFinset _
   fun Q => IsDedekindDomain.mem_primesOverFinset_iff hpI0 R
  have hle := sum_le_sum (s := (univ : Finset ((pI p).primesOver R))) (f := fun _ => (1 : ℕ))
   fun Q _ => have := Q.2.1; Nat.mul_pos (ramificationIdx_pos Q.1 ℤ) (inertiaDeg_pos Q.1 ℤ)
  rw [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_ofFinset,
   sum_ramification_inertia_eq_finrank] at hle; exact show (pf p).card ≤ D from
   hle.trans_eq (NumberField.RingOfIntegers.rank N)
 let φ_at (p : ℕ) (P : Ideal R) : Fin D := if h : Nat.Prime p ∧ P ∈ pf p then
  Fin.castLE (hcard p h.1) ((pf p).equivFin ⟨P, h.2⟩) else ⟨0, Module.finrank_pos⟩
 let φ (P : Ideal R) := φ_at (p_of P) P
 have hφ_sep {P Q : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
   (hp : p_of P = p_of Q) (hφ : φ P = φ Q) : P = Q := by
  obtain ⟨h1, hPm, _⟩ := hpp hP hP0; obtain ⟨h2, hQm, _⟩ := hpp hQ hQ0
  have hφ' : φ_at (p_of P) P = φ_at (p_of P) Q := (by simpa only [φ, hp] using hφ)
  simp only [φ_at, dif_pos (⟨h1, hPm⟩ : Nat.Prime (p_of P) ∧ _), dif_pos (⟨hp ▸ h2, hp ▸ hQm⟩ :
   Nat.Prime (p_of P) ∧ _)] at hφ'; exact congrArg Subtype.val ((pf (p_of P)).equivFin.injective
   (Fin.castLE_injective (hcard _ h1) hφ'))
 let M (I : NZI) := normalizedFactors (I : Ideal R); have hMm (I) {P : Ideal R} (hP : P ∈ M I) :
   P.IsPrime ∧ P ≠ ⊥ := let r := prime_of_normalized_factor P hP; ⟨isPrime_of_prime r, by
    simpa [zero_eq_bot] using r.ne_zero⟩
 have hMp (I) : (M I).prod = (I : Ideal R) :=
  associated_iff_eq.1 <| prod_normalizedFactors (nonZeroDivisors.ne_zero I.2)
 have hMa {I} {Q : Ideal R} (hQ : Q ∈ (M I).toFinset) : Nat.Prime (p_of Q) ∧ absNorm Q = p_of Q ^
   f_of Q := let ⟨h1, h2⟩ := hMm I (Multiset.mem_toFinset.1 hQ); ⟨(hpp h1 h2).1, (hpp h1 h2).2.2.1⟩
 let Θn (I : NZI) (j : Fin D) : ℕ := ∏ P ∈ (M I).toFinset.filter (fun P => φ P = j), absNorm P ^
  (M I).count P
 let Θ (I) (j) : ℕ+ := ⟨Θn I j, prod_pos fun P hP => let ⟨hp, ha⟩ := hMa (mem_filter.1 hP).1;
  ha ▸ pow_pos (pow_pos hp.pos _) _⟩
 have hΘn (I : NZI) : absNorm (I : Ideal R) = ∏ j : Fin D, (Θ I j : ℕ) := by
  rw [← hMp I, prod_multiset_count (M I), map_prod]; simp_rw [map_pow]
  exact (prod_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
 have hΘv (I) {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
   (Θn I (φ P)).factorization (p_of P) = (M I).count P * f_of P := by
  let S := (M I).toFinset.filter (fun Q => φ Q = φ P)
  rw [show Θn I (φ P) = ∏ Q ∈ S, (absNorm Q) ^ ((M I).count Q) from rfl, Nat.factorization_prod
    fun Q hQ => let ⟨hq, ha⟩ := hMa (mem_filter.1 hQ).1; ha ▸ pow_ne_zero _ (pow_ne_zero _
     hq.ne_zero), Finsupp.finsetSum_apply, sum_congr rfl fun Q (hQ : Q ∈ S) => show ((absNorm Q) ^
     ((M I).count Q)).factorization (p_of P) = if Q = P then (M I).count P * f_of P else 0 by
    obtain ⟨hQM, hφQ⟩ := mem_filter.1 hQ; obtain ⟨hQr, hQ0⟩ := hMm I (Multiset.mem_toFinset.1 hQM)
    obtain ⟨hq, ha⟩ := hMa hQM; rw [ha, ← pow_mul, Nat.factorization_pow, Finsupp.smul_apply,
     smul_eq_mul, hq.factorization, Finsupp.single_apply]; by_cases hQP : Q = P
    · subst hQP; simp [mul_comm]
    · simp [hQP, show p_of Q ≠ p_of P from fun e => hQP (hφ_sep hQr hQ0 hP hP0 e hφQ)],
   sum_ite_eq']
  split_ifs with hPS; exacts [rfl, (by rw [Multiset.count_eq_zero.2 fun m => hPS (mem_filter.2
    ⟨Multiset.mem_toFinset.2 m, rfl⟩), zero_mul])]
 have hΘ_inj : Function.Injective Θ := fun I₁ I₂ hEq => Subtype.ext <| by
  rw [← hMp I₁, ← hMp I₂]; congr 1; ext P; by_cases hP : P.IsPrime ∧ P ≠ ⊥
  · exact Nat.mul_right_cancel (hpp hP.1 hP.2).2.2.2 <| (by
     rw [← hΘv I₁ hP.1 hP.2, ← hΘv I₂ hP.1 hP.2, show Θn I₁ (φ P) = Θn I₂ (φ P) from
      congrArg (fun f => (f (φ P) : ℕ)) hEq])
  · rw [Multiset.count_eq_zero.2 fun m => hP (hMm I₁ m), Multiset.count_eq_zero.2 fun m => hP
     (hMm I₂ m)]
 have htp (n : ℕ) (g : ℕ+ → ENNReal) : ∑' m : Fin n → ℕ+, ∏ j, g (m j) = (∑' k : ℕ+, g k) ^ n := by
  induction n with | zero => simp | succ n ih =>
   rw [← Equiv.tsum_eq (Fin.consEquiv fun _ => ℕ+)]; simp_rw [show ∀ p : ℕ+ × (Fin n → ℕ+),
     ∏ j, g (Fin.consEquiv (fun _ => ℕ+) p j) = g p.1 * ∏ j, g (p.2 j) from fun p => by
      rw [Fin.prod_univ_succ]; simp [Fin.consEquiv], ENNReal.tsum_prod',
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih, ← pow_succ']
 have h1d : ∑' n : ℕ+, ofReal (((n : ℕ) : ℝ) ^ (-s)) ≤ ofReal (s / (s - 1)) := by
  have hs1 : 0 < s - 1 := (by linarith); rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  simp_rw [show ∀ k : ℕ, (((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) : ℝ) = (k : ℝ) + 1 by
    intro k; simp [Equiv.pnatEquivNat_symm_apply]]
  refine ENNReal.tsum_le_of_sum_range_le fun M => ?_; rw [← ofReal_sum_of_nonneg fun _ _ =>
   rpow_nonneg (by positivity) _]; refine ofReal_le_ofReal ?_
  cases M with | zero => simp only [range_zero, sum_empty]; positivity | succ m =>
   have hstep (k : ℕ) : ((k : ℝ) + 2) ^ (-s) ≤
     (((k : ℝ) + 1) ^ (1 - s) - ((k : ℝ) + 2) ^ (1 - s)) / (s - 1) := by
    let a : ℝ := k + 1; let b : ℝ := k + 2; have ha : 0 < a := (by positivity); have hb : 0 < b :=
     (by positivity); have hexp : (s - 1) / b + 1 ≤ a ^ (1 - s) / b ^ (1 - s) := by
     rw [← div_rpow ha.le hb.le, rpow_def_of_pos (div_pos ha hb)]; refine (add_one_le_exp _).trans
      <| exp_le_exp.2 ?_; nlinarith [mul_le_mul_of_nonpos_right (log_le_sub_one_of_pos (div_pos ha
        hb)) (by linarith : 1 - s ≤ 0), show (a / b - 1) * (1 - s) = (s - 1) / b from (by
        dsimp [a, b]; field_simp [hb.ne']; ring)]
    rw [le_div_iff₀ hs1]; linarith [(le_div_iff₀ (rpow_pos_of_pos hb _)).1 hexp, show ((s - 1) / b +
     1) * b ^ (1 - s) = (s - 1) * b ^ (-s) + b ^ (1 - s) from (by
      rw [show (-s : ℝ) = 1 - s - 1 by ring, rpow_sub_one hb.ne']; ring)]
   rw [sum_range_succ', show ((0 : ℕ) : ℝ) + 1 = 1 by simp, one_rpow]; simp_rw [Nat.cast_add,
    Nat.cast_one, add_assoc, one_add_one_eq_two]; linarith [show ∑ k ∈ range m, ((k : ℝ) + 2) ^ (-s)
     ≤ (1 - ((m : ℝ) + 1) ^ (1 - s)) / (s - 1) from (sum_le_sum fun k _ => hstep k).trans_eq <| (by
      rw [← sum_div]; simp only [show ∀ i : ℕ, (i : ℝ) + 2 = ↑(i + 1) + 1 by intro; push_cast; ring,
       sum_range_sub' fun k : ℕ => ((k : ℝ) + 1) ^ (1 - s)]; simp), div_le_div_of_nonneg_right
     (show 1 - ((m : ℝ) + 1) ^ (1 - s) ≤ 1 by
       linarith [rpow_pos_of_pos (show (0 : ℝ) < m + 1 by positivity) (1 - s)]) hs1.le,
    show 1 / (s - 1) + 1 = s / (s - 1) by field_simp [hs1.ne']; ring]
 change ∑' I : NZI, ofReal (((absNorm (I : Ideal R) : ℝ)) ^ (-s)) ≤ _
 simp_rw [fun I : NZI => show ofReal (((absNorm (I : Ideal R) : ℝ)) ^ (-s)) = ∏ j : Fin D,
   ofReal ((((Θ I j : ℕ) : ℝ)) ^ (-s)) by rw [hΘn I, Nat.cast_prod, ← finsetProd_rpow _ _
    (fun _ _ => Nat.cast_nonneg _), ofReal_prod_of_nonneg (fun _ _ => rpow_nonneg
    (Nat.cast_nonneg _) _)]]
 exact ((ENNReal.tsum_comp_le_tsum_of_injective hΘ_inj _).trans_eq (htp D (fun n : ℕ+ =>
   ofReal (((n : ℕ) : ℝ) ^ (-s))))).trans ((pow_le_pow_left' h1d D).trans_eq
  (ofReal_pow (div_nonneg (by linarith) (by linarith)) D).symm)
end
end SingmastersConjecture
