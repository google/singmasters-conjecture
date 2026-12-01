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
# Integral Basis and Discriminant of `K45`

Proves `integralClosure ℤ K45 = ZTheta45` and `NumberField.discr K45 = 848569`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 400000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Proves `integralClosure ℤ K45 = ZTheta45` and `NumberField.discr K45 = 848569`. -/
theorem quintic_integral_basis_and_discr [Fact (Irreducible (polyF45 ℚ))] :
    integralClosure ℤ K45 = ZTheta45 ∧ NumberField.discr K45 = 848569 :=
by
  let b5 := QuinticAux.basisK45
  have hb5_apply := QuinticAux.basisK45_apply
  have hθ_root := QuinticAux.theta45_rel
  let C := QuinticAux.companionMat45
  have htr_pow : ∀ k : ℕ, Algebra.trace ℚ K45 (theta45 ^ k) = ((C ^ k).trace : ℚ) := fun k => by
    erw [Algebra.trace_eq_matrix_trace b5]
    rw [map_pow, QuinticAux.leftMulMatrix_theta45, ← RingHom.mapMatrix_apply, ← map_pow]
    simp only [RingHom.mapMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.map_apply,
      Int.coe_castRingHom, Int.cast_sum, C]
  let Tmat : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => (C ^ (i.1 + j.1)).trace
  have hTmat_det : Tmat.det = 848569 := by
    rw [QuinticAux.det5_eq]
    simp only [Matrix.det_fin_three, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.submatrix_apply]
    decide
  have h_discr_pb : Algebra.discr ℚ (fun i : Fin 5 => theta45 ^ (i : ℕ)) = 848569 := by
    have hTmat : Algebra.traceMatrix ℚ (fun i : Fin 5 => theta45 ^ (i : ℕ)) =
        (Int.castRingHom ℚ).mapMatrix Tmat := by
      ext i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← pow_add, htr_pow]; rfl
    rw [Algebra.discr_def, hTmat, ← RingHom.map_det, hTmat_det]; norm_num
  have hθ_int : IsIntegral ℤ theta45 := ⟨polyF45 ℤ, QuinticAux.polyF45_monic ℤ, by
    change Polynomial.aeval theta45 (polyF45 ℤ) = 0
    rw [← Polynomial.aeval_map_algebraMap ℚ theta45 (polyF45 ℤ)]
    simpa [polyF45, Polynomial.aeval_X, map_ofNat] using hθ_root⟩
  have hθ_mem : theta45 ∈ integralClosure ℤ K45 := hθ_int
  have hZTheta_le : ZTheta45 ≤ integralClosure ℤ K45 := by
    rw [ZTheta45, Algebra.adjoin_le_iff, Set.singleton_subset_iff]; exact hθ_mem
  have hS_shift : ∀ z : K45, (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr z i) →
      ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr (theta45 * z) i := by
    intro z hz i; choose m hm using hz
    refine ⟨∑ j : Fin 5, C i j * m j, ?_⟩
    have hvec := congrFun (Algebra.leftMulMatrix_mulVec_repr b5 theta45 z) i
    rw [QuinticAux.leftMulMatrix_theta45, Matrix.mulVec, dotProduct] at hvec
    rw [← hvec]; simp only [Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hm j]
  have hS_pow_shift : ∀ (n : ℕ) (z : K45), (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr z i) →
      ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr (theta45 ^ n * z) i := by
    intro n; induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih => intro z hz; rw [pow_succ', mul_assoc]; exact hS_shift _ (ih z hz)
  have hS_add : ∀ x y : K45, (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr x i) →
      (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr y i) →
      ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr (x + y) i := by
    intro x y hx hy i; obtain ⟨mx, hmx⟩ := hx i; obtain ⟨my, hmy⟩ := hy i
    exact ⟨mx + my, by rw [map_add, Finsupp.add_apply, ← hmx, ← hmy, Int.cast_add]⟩
  have hS_zsmul : ∀ (c : ℤ) (x : K45), (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr x i) →
      ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr ((c : ℚ) • x) i := by
    intro c x hx i; obtain ⟨mx, hmx⟩ := hx i
    exact ⟨c * mx, by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hmx, Int.cast_mul]⟩
  let S_alg : Subalgebra ℤ K45 :=
    { carrier := {x : K45 | ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr x i}
      add_mem' := fun hx hy => hS_add _ _ hx hy
      mul_mem' := fun {x y} hx hy => by
        choose m hm using hx
        have hxy : x * y = ∑ j : Fin 5, (m j : ℚ) • (theta45 ^ (j : ℕ) * y) := by
          have hx_eq : x = ∑ j : Fin 5, (m j : ℚ) • theta45 ^ (j : ℕ) := by
            rw [← b5.sum_repr x]
            exact Finset.sum_congr rfl fun j _ => by rw [← hm j, hb5_apply]
          rw [hx_eq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _
        rw [hxy, Fin.sum_univ_five]
        refine hS_add _ _ (hS_add _ _ (hS_add _ _ (hS_add _ _ ?_ ?_) ?_) ?_) ?_ <;>
          exact hS_zsmul _ _ (hS_pow_shift _ y hy)
      algebraMap_mem' := fun r i => by
        have h1 : algebraMap ℤ K45 r = (r : ℚ) • b5 0 := by
          rw [hb5_apply, Fin.val_zero, pow_zero, Algebra.smul_def, mul_one, eq_intCast, map_intCast]
        rw [h1, map_smul, b5.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hi : (0 : Fin 5) = i
        · exact ⟨r, by simp [hi]⟩
        · exact ⟨0, by simp [hi]⟩ }
  have hZTheta_iff : ∀ x : K45, x ∈ ZTheta45 ↔ ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr x i := by
    intro x; constructor
    · intro hx
      have hle : ZTheta45 ≤ S_alg := by
        rw [ZTheta45, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        intro i
        have h1 : theta45 = b5 1 := by rw [hb5_apply]; simp
        rw [h1, b5.repr_self, Finsupp.single_apply]
        by_cases hi : (1 : Fin 5) = i <;> [exact ⟨1, by simp [hi]⟩; exact ⟨0, by simp [hi]⟩]
      exact hle hx
    · intro hx; choose m hm using hx
      have hx_eq : x = ∑ i : Fin 5, m i • theta45 ^ (i : ℕ) := by
        rw [← b5.sum_repr x]
        exact Finset.sum_congr rfl fun i _ => by rw [← hm i, hb5_apply, Int.cast_smul_eq_zsmul ℚ]
      rw [hx_eq]
      exact sum_mem fun i _ => zsmul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _) _
  have h_prime_eq_29 : ∀ (p : ℕ), p.Prime → ∀ (a : Fin 5 → ℤ),
      (∃ k : Fin 5, ¬ ((p : ℤ) ∣ a k)) →
      (∑ i : Fin 5, ((a i : ℚ) / (p : ℚ)) • theta45 ^ (i : ℕ)) ∈ integralClosure ℤ K45 →
      p = 29 := by
    intro p hp a ⟨k, hk⟩ hy
    let c : Fin 5 → ℚ := fun j => (a j : ℚ) / (p : ℚ)
    let P : Matrix (Fin 5) (Fin 5) ℚ := (1 : Matrix (Fin 5) (Fin 5) ℚ).updateRow k c
    have hP_det : P.det = c k := by
      have hc : c = ∑ r : Fin 5, c r • (1 : Matrix (Fin 5) (Fin 5) ℚ) r := by
        ext j; simp [Matrix.one_apply]
      change ((1 : Matrix (Fin 5) (Fin 5) ℚ).updateRow k c).det = c k
      conv_lhs => rw [hc]
      rw [Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
    let b' : Fin 5 → K45 :=
      (P.map (algebraMap ℚ K45)).mulVec (fun i : Fin 5 => theta45 ^ (i : ℕ))
    have hb'_int : ∀ i : Fin 5, IsIntegral ℤ (b' i) := fun i => by
      have hbi : b' i = ∑ j : Fin 5, P i j • theta45 ^ (j : ℕ) := by
        simp [b', Matrix.mulVec, dotProduct, Algebra.smul_def]
      rw [hbi]
      by_cases hik : i = k
      · subst hik
        have hrow : (∑ j : Fin 5, P i j • theta45 ^ (j : ℕ)) =
            ∑ j : Fin 5, c j • theta45 ^ (j : ℕ) :=
          Finset.sum_congr rfl fun j _ => by simp [P]
        rw [hrow]; exact hy
      · have : (∑ j : Fin 5, P i j • theta45 ^ (j : ℕ)) = theta45 ^ (i : ℕ) := by
          simp [P, hik, Matrix.one_apply]
        rw [this]; exact hθ_int.pow (i : ℕ)
    have hM_ex : ∀ i j : Fin 5, ∃ m : ℤ, (m : ℚ) = Algebra.traceMatrix ℚ b' i j := fun i j => by
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
      simpa using (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp
        (Algebra.isIntegral_trace ((hb'_int i).mul (hb'_int j)))
    choose Mfun hM using hM_ex
    let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of Mfun
    have hdiscr_int : Algebra.discr ℚ b' = (M.det : ℚ) := by
      have hTM : Algebra.traceMatrix ℚ b' = (Int.castRingHom ℚ).mapMatrix M := by
        ext i j; exact (hM i j).symm
      rw [Algebra.discr_def, hTM, ← RingHom.map_det, Int.coe_castRingHom]
    have heqQ : (((p : ℤ) ^ 2 * M.det : ℤ) : ℚ) = (((a k) ^ 2 * 848569 : ℤ) : ℚ) := by
      have h1 : (M.det : ℚ) = ((a k : ℚ) / (p : ℚ)) ^ 2 * 848569 := by
        rw [← hdiscr_int, Algebra.discr_of_matrix_mulVec, hP_det, h_discr_pb]
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      rw [h1, div_pow]; field_simp
    have heqZ : (p : ℤ) ^ 2 * M.det = (a k) ^ 2 * 848569 := Int.cast_injective heqQ
    have hcop : IsCoprime ((p : ℤ) ^ 2) ((a k) ^ 2) := by
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hpz.coprime_iff_not_dvd.mpr hk).pow
    have hp2_dvd : p ^ 2 ∣ 848569 := by
      refine Int.natCast_dvd_natCast.mp ?_
      push_cast; exact hcop.dvd_of_dvd_mul_left ⟨M.det, heqZ.symm⟩
    have hp_dvd : p ∣ 29 * (29 * 1009) := (dvd_pow_self p (by norm_num)).trans hp2_dvd
    rcases hp.dvd_mul.mp hp_dvd with h29 | hrest
    · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h29
    · rcases hp.dvd_mul.mp hrest with h29 | h1009
      · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h29
      · have hp1009 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1009
        rw [hp1009] at hp2_dvd; have := Nat.le_of_dvd (by norm_num) hp2_dvd; omega
  have h_no_29 : ∀ (a : Fin 5 → ℤ),
      (∃ k : Fin 5, ¬ ((29 : ℤ) ∣ a k)) →
      (∑ i : Fin 5, ((a i : ℚ) / 29) • theta45 ^ (i : ℕ)) ∉ integralClosure ℤ K45 := by
    intro a ⟨k, hk⟩ hy
    let y : K45 := ∑ i : Fin 5, ((a i : ℚ) / 29) • theta45 ^ (i : ℕ)
    have htr_j : ∀ j : ℕ, ∃ t : ℤ,
        (∑ i : Fin 5, (a i : ℤ) * (C ^ ((i : ℕ) + j)).trace) = 29 * t := by
      intro j
      obtain ⟨t, ht⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp
        (Algebra.isIntegral_trace (IsIntegral.mul hy (hθ_int.pow j)))
      refine ⟨t, Int.cast_injective (α := ℚ) ?_⟩
      have htr : Algebra.trace ℚ K45 (y * theta45 ^ j) =
          (∑ i : Fin 5, (a i : ℚ) * ((C ^ ((i : ℕ) + j)).trace : ℚ)) / 29 := by
        simp only [y, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul, ← pow_add,
          htr_pow, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h29q : (∑ i : Fin 5, (a i : ℚ) * ((C ^ ((i : ℕ) + j)).trace : ℚ)) = 29 * (t : ℚ) := by
        calc (∑ i : Fin 5, (a i : ℚ) * ((C ^ ((i : ℕ) + j)).trace : ℚ))
            = 29 * ((∑ i : Fin 5, (a i : ℚ) * ((C ^ ((i : ℕ) + j)).trace : ℚ)) / 29) := by ring
          _ = 29 * Algebra.trace ℚ K45 (y * theta45 ^ j) := by rw [← htr]
          _ = 29 * (t : ℚ) := by rw [← ht, eq_intCast]
      have hz : ((∑ i : Fin 5, a i * (C ^ ((i : ℕ) + j)).trace : ℤ) : ℚ) =
          ((29 * t : ℤ) : ℚ) := by
        push_cast; exact h29q
      exact hz
    obtain ⟨t0, ht0⟩ := htr_j 0
    obtain ⟨t1, ht1⟩ := htr_j 1
    obtain ⟨t2, ht2⟩ := htr_j 2
    have htr_c : (C ^ 0).trace = 5 ∧ (C ^ 1).trace = 0 ∧ (C ^ 2).trace = 10 ∧
        (C ^ 3).trace = 0 ∧ (C ^ 4).trace = 34 ∧ (C ^ 5).trace = -25 ∧
        (C ^ 6).trace = 130 := by decide
    rw [Fin.sum_univ_five] at ht0 ht1 ht2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((4 : Fin 5) : ℕ) = 4 from rfl, Nat.zero_add, htr_c.1, htr_c.2.1, htr_c.2.2.1,
      htr_c.2.2.2.1, htr_c.2.2.2.2.1, htr_c.2.2.2.2.2.1, htr_c.2.2.2.2.2.2] at ht0 ht1 ht2
    let q0 : ℤ := -2 * t0 + 4 * t2 - a 0 - 4 * a 2 + 3 * a 3 - 16 * a 4
    let q1 : ℤ := 3 * t1 - a 1 - 4 * a 3 + 2 * a 4
    let q2 : ℤ := 4 * t0 - 2 * t2 + a 2 - 2 * a 3 + 4 * a 4
    have ha0 : a 0 = 13 * a 3 + 12 * a 4 + 29 * q0 := by
      simp only [q0]; linear_combination -2 * ht0 + 4 * ht2
    have ha1 : a 1 = 14 * a 3 + 17 * a 4 + 29 * q1 := by
      simp only [q1]; linear_combination 3 * ht1
    have ha2 : a 2 = 8 * a 3 + 8 * a 4 + 29 * q2 := by
      simp only [q2]; linear_combination 4 * ht0 - 2 * ht2
    have hnot_both : ¬ ((29 : ℤ) ∣ a 3 ∧ (29 : ℤ) ∣ a 4) := by
      rintro ⟨⟨u3, hu3⟩, ⟨u4, hu4⟩⟩; apply hk
      fin_cases k
      · change (29 : ℤ) ∣ a 0
        exact ⟨13 * u3 + 12 * u4 + q0, by linear_combination ha0 + 13 * hu3 + 12 * hu4⟩
      · change (29 : ℤ) ∣ a 1
        exact ⟨14 * u3 + 17 * u4 + q1, by linear_combination ha1 + 14 * hu3 + 17 * hu4⟩
      · change (29 : ℤ) ∣ a 2
        exact ⟨8 * u3 + 8 * u4 + q2, by linear_combination ha2 + 8 * hu3 + 8 * hu4⟩
      · exact ⟨u3, hu3⟩
      · exact ⟨u4, hu4⟩
    let c1 : ℤ := a 4; let c0 : ℤ := a 3 - 8 * a 4
    let zker : K45 := (q0 + a 3 - 4 * a 4) • (1 : K45) +
      (q1 + 2 * a 3 - 11 * a 4) • theta45 + (q2 + 4 * a 4) • theta45 ^ 2
    have hzker_mem : zker ∈ integralClosure ℤ K45 :=
      add_mem (add_mem (zsmul_mem (one_mem _) _) (zsmul_mem hθ_mem _))
        (zsmul_mem (pow_mem hθ_mem 2) _)
    let y1 : K45 := y - zker
    have hy1_mem : y1 ∈ integralClosure ℤ K45 := sub_mem hy hzker_mem
    have h29_cancel : ∀ x z : K45, (29 : ℚ) • x = z → x = ((1 : ℚ) / 29) • z := fun x z h => by
      rw [← h, smul_smul]; norm_num
    have hy1_eq : y1 = ((1 : ℚ) / 29) •
        (((c0 : K45) + (c1 : K45) * theta45) * (theta45 - 4) *
          (theta45 ^ 2 + 12 * theta45 + 4)) := by
      apply h29_cancel
      have h29y : (29 : ℚ) • y = ∑ i : Fin 5, (a i : K45) * theta45 ^ (i : ℕ) := by
        simp only [y, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ (by norm_num : (29 : ℚ) ≠ 0), Algebra.smul_def,
          map_intCast]
      have ha0K : (a 0 : K45) = 13 * (a 3 : K45) + 12 * (a 4 : K45) + 29 * (q0 : K45) := by
        exact_mod_cast ha0
      have ha1K : (a 1 : K45) = 14 * (a 3 : K45) + 17 * (a 4 : K45) + 29 * (q1 : K45) := by
        exact_mod_cast ha1
      have ha2K : (a 2 : K45) = 8 * (a 3 : K45) + 8 * (a 4 : K45) + 29 * (q2 : K45) := by
        exact_mod_cast ha2
      rw [show y1 = y - zker from rfl, smul_sub, h29y, Fin.sum_univ_five]
      simp only [zker, Algebra.smul_def, eq_intCast, map_ofNat, Fin.val_zero, Fin.val_one,
        Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
        pow_zero, pow_one, c0, c1, ha0K, ha1K, ha2K]
      push_cast; ring
    let W : K45 := (theta45 - 4) ^ 2 * (theta45 ^ 2 + 12 * theta45 + 4)
    let h29 : K45 := 3 * theta45 ^ 3 - 16 * theta45 ^ 2 + 20 * theta45 + 9
    have hq_mem : theta45 ^ 2 + 12 * theta45 + 4 ∈ integralClosure ℤ K45 :=
      add_mem (add_mem (pow_mem hθ_mem 2) (mul_mem (natCast_mem _ 12) hθ_mem)) (natCast_mem _ 4)
    have hW_mem : W ∈ integralClosure ℤ K45 :=
      mul_mem (pow_mem (sub_mem hθ_mem (natCast_mem _ 4)) 2) hq_mem
    have hh29_mem : h29 ∈ integralClosure ℤ K45 :=
      add_mem (add_mem (sub_mem (mul_mem (natCast_mem _ 3) (pow_mem hθ_mem 3))
        (mul_mem (natCast_mem _ 16) (pow_mem hθ_mem 2)))
        (mul_mem (natCast_mem _ 20) hθ_mem)) (natCast_mem _ 9)
    have h_pow3 : (theta45 - 4) ^ 3 * (theta45 ^ 2 + 12 * theta45 + 4) = -29 * h29 := by
      simp only [h29]; linear_combination hθ_root
    have hmul29 : ∀ (c : ℤ) (z : K45), (29 : ℚ) • z = (c : K45) * W →
        ((c : ℚ) / 29) • W = z := fun c z hz => by
      have h1 : (29 : ℚ) • (((c : ℚ) / 29) • W) = (c : K45) * W := by
        rw [smul_smul, mul_div_cancel₀ _ (by norm_num : (29 : ℚ) ≠ 0), Algebra.smul_def,
          map_intCast]
      rw [h29_cancel _ _ h1, h29_cancel _ _ hz]
    have hex_c : ∃ c : ℤ, ¬ ((29 : ℤ) ∣ c) ∧ ((c : ℚ) / 29) • W ∈ integralClosure ℤ K45 := by
      by_cases hdiv : (29 : ℤ) ∣ (c0 + 4 * c1)
      · rcases hdiv with ⟨r, hr⟩
        have hc1_ndvd : ¬ ((29 : ℤ) ∣ c1) := fun ⟨u4, hu4⟩ => hnot_both
          ⟨⟨r + 4 * u4, by linear_combination hr + 4 * hu4⟩, ⟨u4, hu4⟩⟩
        refine ⟨c1, hc1_ndvd, ?_⟩
        rw [hmul29 c1 (y1 - r • ((theta45 - 4) * (theta45 ^ 2 + 12 * theta45 + 4))) (by
          have hrK : (c0 : K45) + 4 * (c1 : K45) = 29 * (r : K45) := by exact_mod_cast hr
          rw [smul_sub, hy1_eq, smul_smul,
            show (29 : ℚ) * ((1 : ℚ) / 29) = 1 by norm_num, one_smul]
          simp only [W, Algebra.smul_def, eq_intCast, map_ofNat]
          linear_combination ((theta45 - 4) * (theta45 ^ 2 + 12 * theta45 + 4)) * hrK)]
        exact sub_mem hy1_mem (zsmul_mem (mul_mem (sub_mem hθ_mem (natCast_mem _ 4)) hq_mem) r)
      · refine ⟨c0 + 4 * c1, hdiv, ?_⟩
        rw [hmul29 (c0 + 4 * c1) ((theta45 - 4) * y1 + c1 • h29) (by
          rw [smul_add, ← mul_smul_comm, hy1_eq, smul_smul,
            show (29 : ℚ) * ((1 : ℚ) / 29) = 1 by norm_num, one_smul]
          simp only [W, Algebra.smul_def, eq_intCast, map_ofNat]
          push_cast; linear_combination (c1 : K45) * h_pow3)]
        exact add_mem (mul_mem (sub_mem hθ_mem (natCast_mem _ 4)) hy1_mem)
          (zsmul_mem hh29_mem c1)
    rcases hex_c with ⟨c, hc_ndvd, hcW⟩
    have hgcd1 : c.gcd 29 = 1 :=
      ((by norm_num : Nat.Prime 29).coprime_iff_not_dvd.mpr
        (fun h => hc_ndvd (Int.ofNat_dvd_left.mpr h))).symm.gcd_eq_one
    let u : ℤ := c.gcdA 29; let v : ℤ := c.gcdB 29
    have hbez : c * u + 29 * v = 1 := by
      have h := Int.gcd_eq_gcd_ab c 29; rw [hgcd1] at h; simpa [u, v] using h.symm
    let w : K45 := ((1 : ℚ) / 29) • W
    have hw_mem : w ∈ integralClosure ℤ K45 := by
      have hsc : ((1 : ℚ) / 29) = (u : ℚ) * ((c : ℚ) / 29) + (v : ℚ) := by
        have hbezQ : (c : ℚ) * (u : ℚ) + 29 * (v : ℚ) = 1 := by exact_mod_cast hbez
        linear_combination -(1 / 29 : ℚ) * hbezQ
      have hw_eq : w = u • (((c : ℚ) / 29) • W) + v • W := by
        dsimp only [w]
        rw [← Int.cast_smul_eq_zsmul ℚ u, ← Int.cast_smul_eq_zsmul ℚ v, smul_smul, ← add_smul,
          hsc]
      rw [hw_eq]; exact add_mem (zsmul_mem hcW u) (zsmul_mem hW_mem v)
    rcases (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp
        (Algebra.isIntegral_trace (IsIntegral.pow hw_mem 3)) with ⟨tw, htw⟩
    rw [eq_intCast] at htw
    have h29w3 : (29 : ℚ) • (w ^ 3) =
        (-8927 : ℚ) • theta45 ^ 4 + (17277 : ℚ) • theta45 ^ 3 +
        (7569 : ℚ) • theta45 ^ 2 + (-8521 : ℚ) • theta45 ^ 1 + (-17686 : ℚ) • theta45 ^ 0 := by
      have hstep1 : (29 : ℚ) • (w ^ 3) = h29 ^ 2 * (theta45 ^ 2 + 12 * theta45 + 4) := by
        have hW3 : W ^ 3 = ((theta45 - 4) ^ 3 * (theta45 ^ 2 + 12 * theta45 + 4)) ^ 2 *
            (theta45 ^ 2 + 12 * theta45 + 4) := by simp only [W]; ring
        simp only [w, smul_pow, smul_smul]; rw [hW3, h_pow3]
        have hsq : (-29 * h29) ^ 2 * (theta45 ^ 2 + 12 * theta45 + 4) =
            (29 ^ 2 : ℚ) • (h29 ^ 2 * (theta45 ^ 2 + 12 * theta45 + 4)) := by
          simp only [Algebra.smul_def, map_pow, map_ofNat]; ring
        rw [hsq, smul_smul]; norm_num
      rw [hstep1]; simp only [h29, Algebra.smul_def, map_neg, map_ofNat, pow_zero, pow_one]
      linear_combination (9 * theta45 ^ 3 + 12 * theta45 ^ 2 - 695 * theta45 + 3602) * hθ_root
    have htr_w3 := congrArg (Algebra.trace ℚ K45) h29w3
    simp only [map_add, map_smul, smul_eq_mul, htr_pow] at htr_w3
    rw [← htw] at htr_w3
    have hC04 : (C ^ 0).trace = 5 ∧ (C ^ 1).trace = 0 ∧ (C ^ 2).trace = 10 ∧
        (C ^ 3).trace = 0 ∧ (C ^ 4).trace = 34 := by decide
    rw [hC04.1, hC04.2.1, hC04.2.2.1, hC04.2.2.2.1, hC04.2.2.2.2] at htr_w3
    norm_num at htr_w3
    have hZ_eq : (29 : ℤ) * tw = -316258 := Int.cast_injective (α := ℚ) (by
      push_cast; linarith only [htr_w3])
    omega
  have h_ok : integralClosure ℤ K45 = ZTheta45 := by
    apply le_antisymm _ hZTheta_le
    intro x hx; by_contra hx_not
    let c : Fin 5 → ℚ := fun i => b5.repr x i
    let d : ℕ := Finset.univ.lcm (fun i : Fin 5 => (c i).den)
    have hd_ne0 : d ≠ 0 := fun h0 => by
      obtain ⟨i, _, hi⟩ := Finset.lcm_eq_zero_iff.mp h0
      exact (Rat.den_pos (c i)).ne' hi
    have hd_ne1 : d ≠ 1 := fun h1 => hx_not <| (hZTheta_iff x).mpr fun i => by
      have hdvd : (c i).den ∣ 1 := h1 ▸ Finset.dvd_lcm (Finset.mem_univ i)
      have hden1 := Nat.eq_one_of_dvd_one hdvd
      refine ⟨(c i).num, ?_⟩
      have hmul := Rat.mul_den_eq_num (c i); rwa [hden1, Nat.cast_one, mul_one, eq_comm] at hmul
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd_ne1
    let m : ℕ := d / p
    have hpm : p * m = d := Nat.mul_div_cancel' hpd
    have hm_pos : 0 < m :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hpm; exact hd_ne0 hpm.symm
    let q : Fin 5 → ℕ := fun i => d / (c i).den
    have hqd : ∀ i : Fin 5, (c i).den * q i = d :=
      fun i => Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
    let a : Fin 5 → ℤ := fun i => (c i).num * (q i : ℤ)
    have hpQ_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hy_eq : (m : ℤ) • x = ∑ i : Fin 5, ((a i : ℚ) / (p : ℚ)) • theta45 ^ (i : ℕ) := by
      have hx_sum : x = ∑ i : Fin 5, c i • theta45 ^ (i : ℕ) := by
        rw [← b5.sum_repr x]
        exact Finset.sum_congr rfl fun i _ => by rw [hb5_apply]
      calc (m : ℤ) • x = (m : ℚ) • ∑ i : Fin 5, c i • theta45 ^ (i : ℕ) := by
            rw [← Int.cast_smul_eq_zsmul ℚ (m : ℤ) x, Int.cast_natCast, hx_sum]
        _ = ∑ i : Fin 5, ((m : ℚ) * c i) • theta45 ^ (i : ℕ) := by
            simp only [Finset.smul_sum, smul_smul]
        _ = ∑ i : Fin 5, ((a i : ℚ) / (p : ℚ)) • theta45 ^ (i : ℕ) :=
            Finset.sum_congr rfl fun i _ =>
              congrArg (· • theta45 ^ (i : ℕ)) (eq_div_of_mul_eq hpQ_ne (by
                have hpmQ : (p : ℚ) * m = d := by exact_mod_cast hpm
                have hqdQ : ((c i).den : ℚ) * q i = d := by exact_mod_cast hqd i
                have hnum := Rat.mul_den_eq_num (c i)
                calc (m : ℚ) * c i * (p : ℚ) = ((p : ℚ) * m) * c i := by ring
                  _ = (((c i).den : ℚ) * q i) * c i := by rw [hpmQ, ← hqdQ]
                  _ = (c i * (c i).den) * q i := by ring
                  _ = (a i : ℚ) := by dsimp only [a]; push_cast; rw [hnum]))
    have ha_ndvd : ∃ k : Fin 5, ¬ ((p : ℤ) ∣ a k) := by
      by_contra hall; push Not at hall
      have hd_dvd_m : d ∣ m := Finset.lcm_dvd fun i _ => by
        rcases Int.Prime.dvd_mul' hp (hall i) with hnum | hqi
        · have hnot_den : ¬ (p ∣ (c i).den) := fun hp_den => hp.not_dvd_one <|
            (c i).reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.mp hnum) hp_den
          exact ((hp.coprime_iff_not_dvd.mpr hnot_den).symm).dvd_of_dvd_mul_left
            (hpm.symm ▸ Finset.dvd_lcm (Finset.mem_univ i))
        · obtain ⟨r, hr⟩ := Int.natCast_dvd_natCast.mp hqi
          refine ⟨r, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
          calc p * m = (c i).den * q i := hpm.trans (hqd i).symm
            _ = p * ((c i).den * r) := by rw [hr]; ring
      rw [← hpm] at hd_dvd_m
      have hle := Nat.le_of_dvd hm_pos hd_dvd_m; have := hp.two_le; nlinarith
    have hy_mem : (∑ i : Fin 5, ((a i : ℚ) / (p : ℚ)) • theta45 ^ (i : ℕ)) ∈
        integralClosure ℤ K45 := by
      rw [← hy_eq]; exact zsmul_mem hx (m : ℤ)
    have hp29 : p = 29 := h_prime_eq_29 p hp a ha_ndvd hy_mem
    subst hp29
    exact h_no_29 a ha_ndvd (by simpa only [Nat.cast_ofNat] using hy_mem)
  have h_discr : NumberField.discr K45 = 848569 := by
    let v : Fin 5 → NumberField.RingOfIntegers K45 :=
      fun i => ⟨theta45 ^ (i : ℕ), pow_mem hθ_mem (i : ℕ)⟩
    have hcomp : (integralClosure ℤ K45).val.toLinearMap ∘ v = ⇑b5 := by
      funext i; exact (hb5_apply i).symm
    have hli : LinearIndependent ℤ v :=
      LinearIndependent.of_comp (integralClosure ℤ K45).val.toLinearMap
        (hcomp ▸ b5.linearIndependent.restrict_scalars' ℤ)
    have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := fun x _ => by
      rw [Submodule.mem_span_range_iff_exists_fun ℤ]
      choose m hm using (hZTheta_iff (x : K45)).mp (h_ok ▸ x.2)
      refine ⟨m, NumberField.RingOfIntegers.ext ?_⟩
      change (algebraMap (NumberField.RingOfIntegers K45) K45) (∑ i : Fin 5, m i • v i) = (x : K45)
      rw [map_sum, ← b5.sum_repr (x : K45)]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, ← hm i, hb5_apply, Int.cast_smul_eq_zsmul ℚ]; rfl
    let b_int := Module.Basis.mk hli hsp
    have hb_coe : ∀ i : Fin 5, ((b_int i : NumberField.RingOfIntegers K45) : K45) =
        theta45 ^ (i : ℕ) := fun i => by dsimp only [b_int]; rw [Module.Basis.mk_apply]; rfl
    have hdiscr_Q : ((NumberField.discr K45 : ℤ) : ℚ) = 848569 := by
      rw [← NumberField.discr_eq_discr K45 b_int, Algebra.discr_def]
      change (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ b_int).det = 848569
      rw [RingHom.map_det]
      have hmat : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ b_int) =
          Algebra.traceMatrix ℚ (fun i : Fin 5 => theta45 ^ (i : ℕ)) := by
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
        dsimp only
        rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceMatrix_apply,
          Algebra.traceForm_apply, Algebra.coe_trace_int]
        change Algebra.trace ℚ K45 (((b_int i : NumberField.RingOfIntegers K45) : K45) *
          ((b_int j : NumberField.RingOfIntegers K45) : K45)) = _
        rw [hb_coe, hb_coe]
      rw [hmat, ← Algebra.discr_def, h_discr_pb]
    exact Int.cast_injective (by simpa using hdiscr_Q)
  exact ⟨h_ok, h_discr⟩

end SingmastersConjecture
