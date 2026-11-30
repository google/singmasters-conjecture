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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BasicProperties
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Duplication
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch
public import SingmastersConjecture.FourFive.Jacobian.Kummer.GcdDivides16
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BadPrimes

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_map_and_height_bounds (h_mum : J45MumfordRep ℚ) :
    ∃ κ : J45 ℚ → Fin 4 → ℤ,
      (∀ D : J45 ℚ, IsPrimTuple45 (κ D)) ∧
      (∀ D : J45 ℚ, rkummerQuartic45 (κ D) = 0) ∧
      (∀ D : J45 ℚ, (κ D = ![0, 0, 0, 1] ∨ κ D = -![0, 0, 0, 1]) ↔ D = 0) ∧
      (∀ D₁ D₂ : J45 ℚ, (κ D₁ = κ D₂ ∨ κ D₁ = -κ D₂) → (D₁ = D₂ ∨ D₁ = -D₂)) ∧
      (∀ D : J45 ℚ,
        κ ((2 : ℕ) • D) = rkummerPrimDouble45 (κ D) ∨
        κ ((2 : ℕ) • D) = -rkummerPrimDouble45 (κ D)) ∧
      (∀ i : Fin 4,
        κ (j45Basis i) = rkummerBasisTuple45 i ∨
        κ (j45Basis i) = -rkummerBasisTuple45 i) ∧
      (∀ i j : Fin 4, i < j →
        κ (j45Basis i + j45Basis j) = rkummerPairTuple45 i j ∨
        κ (j45Basis i + j45Basis j) = -rkummerPairTuple45 i j) ∧
      (∀ D : J45 ℚ,
        4 * rkummerTupleHeight45 (κ D) - Real.log 96 ≤
          rkummerTupleHeight45 (κ ((2 : ℕ) • D)) ∧
        rkummerTupleHeight45 (κ ((2 : ℕ) • D)) ≤
          4 * rkummerTupleHeight45 (κ D) + Real.log 9788) ∧
      (∀ D₁ D₂ : J45 ℚ,
        rkummerTupleHeight45 (κ (D₁ + D₂)) + rkummerTupleHeight45 (κ (D₁ - D₂)) ≤
          2 * rkummerTupleHeight45 (κ D₁) + 2 * rkummerTupleHeight45 (κ D₂) +
            Real.log 29364) := by
  have hirred : Irreducible (polyF45 ℚ) := by
    have hfZ_monic : (polyF45 ℤ).Monic := by
      have hX5 : (Polynomial.X ^ 5 : Polynomial ℤ).Monic := Polynomial.monic_X_pow 5
      have hlow : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).degree <
          (Polynomial.X ^ 5 : Polynomial ℤ).degree := by
        have hnat : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree <
            5 := by
          compute_degree!
        rw [Polynomial.degree_X_pow]
        exact (Polynomial.degree_lt_iff_coeff_zero _ 5).mpr (fun m hm =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      have hfeq : polyF45 ℤ =
          Polynomial.X ^ 5 + (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      rw [hfeq]
      exact hX5.add_of_left hlow
    have hmapQ : (polyF45 ℤ).map (algebraMap ℤ ℚ) = polyF45 ℚ := by
      simp [polyF45]
    rw [← hmapQ,
        ← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hfZ_monic.isPrimitive]
    have : (nilradical ℤ).IsPrime := by
      rw [nilradical_eq_zero]
      exact Ideal.isPrime_bot
    refine Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
      (Int.castRingHom (ZMod 2)) (polyF45 ℤ) hfZ_monic ?_
    have hmap2 : (polyF45 ℤ).map (Int.castRingHom (ZMod 2)) = polyF45 (ZMod 2) := by
      simp [polyF45]
    rw [hmap2]
    set f2 : Polynomial (ZMod 2) := polyF45 (ZMod 2)
    have hf2_eq : f2 = Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1 := by
      simp only [f2, polyF45]
      have h5 : (5 : Polynomial (ZMod 2)) = 1 := by
        rw [show (5 : Polynomial (ZMod 2)) = Polynomial.C (5 : ZMod 2) from rfl,
          show (5 : ZMod 2) = 1 from by decide, map_one]
      have h4 : (4 : Polynomial (ZMod 2)) = 0 := by
        rw [show (4 : Polynomial (ZMod 2)) = Polynomial.C (4 : ZMod 2) from rfl,
          show (4 : ZMod 2) = 0 from by decide, map_zero]
      rw [h5, h4, one_mul, zero_mul, add_zero, sub_eq_add_neg, CharTwo.neg_eq]
    have hf2_deg : f2.natDegree = 5 := by
      rw [hf2_eq]
      compute_degree!
    have hf2_ne : f2 ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hf2_deg; omega
    have hz2_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hno_deg12 : ∀ r : Polynomial (ZMod 2), r ∣ f2 → r.natDegree ≠ 1 ∧ r.natDegree ≠ 2 := by
      rintro r ⟨s, hs⟩
      have hr0 : r ≠ 0 := by
        intro h0; apply hf2_ne; rw [hs, h0, zero_mul]
      have hev0 : f2.eval 0 = 1 := by
        rw [hf2_eq]; simp
      have hev1 : f2.eval 1 = 1 := by
        rw [hf2_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
          Polynomial.eval_one, add_eq_right]
        decide
      have hr_ev0 : r.eval 0 = 1 := by
        apply hz2_one
        intro hz
        have h := congrArg (Polynomial.eval (0 : ZMod 2)) hs
        rw [hev0, Polynomial.eval_mul, hz, zero_mul] at h
        exact one_ne_zero h
      have hr_ev1 : r.eval 1 = 1 := by
        apply hz2_one
        intro hz
        have h := congrArg (Polynomial.eval (1 : ZMod 2)) hs
        rw [hev1, Polynomial.eval_mul, hz, zero_mul] at h
        exact one_ne_zero h
      constructor
      · intro hdeg1
        have hle : r.degree ≤ 1 := by
          rw [Polynomial.degree_eq_natDegree hr0, hdeg1]; rfl
        have hr_lin := Polynomial.eq_X_add_C_of_degree_le_one hle
        have hc1 : r.coeff 1 = 1 := by
          apply hz2_one
          intro h0
          apply hr0
          exact Polynomial.leadingCoeff_eq_zero.mp
              (by rw [Polynomial.leadingCoeff, hdeg1]; exact h0)
        have hc0 : r.coeff 0 = 1 := by
          have h := congrArg (Polynomial.eval (0 : ZMod 2)) hr_lin
          simp only [hr_ev0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, mul_zero, zero_add] at h
          exact h.symm
        have h1 := congrArg (Polynomial.eval (1 : ZMod 2)) hr_lin
        rw [hr_ev1, hc1, hc0] at h1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_one] at h1
        exact absurd h1 (by decide)
      · intro hdeg2
        have hle : r.natDegree ≤ 2 := by omega
        have hr_quad : r = Polynomial.C (r.coeff 2) * Polynomial.X ^ 2 +
            Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) := by
          ext n
          rcases lt_or_ge n 3 with hn | hn
          · interval_cases n <;> simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
              show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
        have hc2 : r.coeff 2 = 1 := by
          apply hz2_one
          intro h0
          exact hr0 (Polynomial.leadingCoeff_eq_zero.mp
              (by rw [Polynomial.leadingCoeff, hdeg2]; exact h0))
        have hc0 : r.coeff 0 = 1 := by
          have h := congrArg (Polynomial.eval (0 : ZMod 2)) hr_quad
          simp only [hr_ev0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, add_zero, zero_add] at h
          exact h.symm
        have hc1 : r.coeff 1 = 1 := by
          apply hz2_one
          intro h0
          have h := congrArg (Polynomial.eval (1 : ZMod 2)) hr_quad
          rw [hr_ev1, hc2, hc0, h0] at h
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, add_zero] at h
          exact absurd h (by decide)
        have hr_eq : r = Polynomial.X ^ 2 + Polynomial.X + 1 := by
          rw [hr_quad, hc2, hc1, hc0, map_one, one_mul, one_mul]
        have hdiv : Polynomial.X ^ 2 + Polynomial.X +
            1 ∣ (Polynomial.X ^ 2 : Polynomial (ZMod 2)) := by
          have hid : f2 = (Polynomial.X ^ 2 + Polynomial.X + 1) *
              (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) + Polynomial.X ^ 2 := by
            rw [hf2_eq]
            have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
              rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from rfl,
                show (2 : ZMod 2) = 0 from by decide, map_zero]
            have h3 : (3 : Polynomial (ZMod 2)) = 1 := by
              rw [show (3 : Polynomial (ZMod 2)) = Polynomial.C (3 : ZMod 2) from rfl,
                show (3 : ZMod 2) = 1 from by decide, map_one]
            have h4 : (4 : Polynomial (ZMod 2)) = 0 := by
              rw [show (4 : Polynomial (ZMod 2)) = Polynomial.C (4 : ZMod 2) from rfl,
                show (4 : ZMod 2) = 0 from by decide, map_zero]
            calc Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1
                = Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 +
                    4 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by rw [h2, h3, h4]; ring
              _ = (Polynomial.X ^ 2 + Polynomial.X + 1) *
                    (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) + Polynomial.X ^ 2 :=
                      by
                      ring
          have hdvd1 : Polynomial.X ^ 2 + Polynomial.X + 1 ∣ f2 := ⟨s, by rw [← hr_eq, hs]⟩
          have hdvd2 : Polynomial.X ^ 2 + Polynomial.X + 1 ∣
              ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) *
                (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)) := dvd_mul_right _ _
          have hsub := dvd_sub hdvd1 hdvd2
          rwa [hid, add_sub_cancel_left] at hsub
        rcases hdiv with ⟨t, ht⟩
        have hX2_ne : (Polynomial.X ^ 2 : Polynomial (ZMod 2)) ≠ 0 :=
            pow_ne_zero 2 Polynomial.X_ne_zero
        have ht_ne : t ≠ 0 := by intro h0; apply hX2_ne; rw [ht, h0, mul_zero]
        have hq_deg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 :=
            by
          compute_degree!
        have ht_deg : t.natDegree = 0 := by
          have hd := congrArg Polynomial.natDegree ht
          rw [Polynomial.natDegree_X_pow,
            Polynomial.natDegree_mul
              (by intro h0; rw [h0, Polynomial.natDegree_zero] at hq_deg; omega) ht_ne,
            hq_deg] at hd
          omega
        have ht_eq : t = 1 := by
          have htC := Polynomial.eq_C_of_natDegree_eq_zero ht_deg
          have htc : t.coeff 0 = 1 := hz2_one _ (fun h0 => ht_ne (by rw [htC, h0, map_zero]))
          rw [htC, htc, map_one]
        rw [ht_eq, mul_one] at ht
        have hev := congrArg (Polynomial.eval (0 : ZMod 2)) ht
        simp at hev
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro p q hpq
      have hp0 : p ≠ 0 := by intro h0; apply hf2_ne; rw [hpq, h0, zero_mul]
      have hq0 : q ≠ 0 := by intro h0; apply hf2_ne; rw [hpq, h0, mul_zero]
      have hsum : p.natDegree + q.natDegree = 5 := by
        have hd := congrArg Polynomial.natDegree hpq
        rw [hf2_deg, Polynomial.natDegree_mul hp0 hq0] at hd
        exact hd.symm
      have hp_dvd : p ∣ f2 := ⟨q, hpq⟩
      have hq_dvd : q ∣ f2 := ⟨p, by rw [hpq, mul_comm]⟩
      by_cases hp_deg0 : p.natDegree = 0
      · left
        have hpC := Polynomial.eq_C_of_natDegree_eq_zero hp_deg0
        have hpc : p.coeff 0 = 1 := hz2_one _ (fun h0 => hp0 (by rw [hpC, h0, map_zero]))
        rw [hpC, hpc, map_one]
        exact isUnit_one
      · have hp12 := hno_deg12 p hp_dvd
        have hq12 := hno_deg12 q hq_dvd
        have hq_deg0 : q.natDegree = 0 := by omega
        right
        have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
        have hqc : q.coeff 0 = 1 := hz2_one _ (fun h0 => hq0 (by rw [hqC, h0, map_zero]))
        rw [hqC, hqc, map_one]
        exact isUnit_one
  rcases j45_kummer_basic_properties h_mum with
    ⟨hκ_prim, hκ_quartic, hκ_zero, hκ_fiber, hκ_neg, hκ_basis, hκ_pair⟩
  have hκ_double := j45_kummer_duplication_compat h_mum hirred
  let κ := rkummerMap45 h_mum
  have hbound_gen : ∀ (u v : Fin 4 → ℤ),
      |rkummerB14_45 u v| ≤ 940 * ((rkummerInfNorm45 u : ℤ) ^ 2 * (rkummerInfNorm45 v : ℤ) ^ 2) ∧
      |rkummerB24_45 u v| ≤ 2337 * ((rkummerInfNorm45 u : ℤ) ^ 2 * (rkummerInfNorm45 v : ℤ) ^ 2) ∧
      |rkummerB34_45 u v| ≤ 3080 * ((rkummerInfNorm45 u : ℤ) ^ 2 * (rkummerInfNorm45 v : ℤ) ^ 2) ∧
      |rkummerB44_45 u v| ≤ 9788 * ((rkummerInfNorm45 u : ℤ) ^ 2 * (rkummerInfNorm45 v : ℤ) ^ 2) ∧
      ∀ i j : Fin 4, |rkummerBiquad45 i j u v| ≤
        9788 * ((rkummerInfNorm45 u : ℤ) ^ 2 * (rkummerInfNorm45 v : ℤ) ^ 2) := by
    intro u v
    set Nu : ℤ := (rkummerInfNorm45 u : ℤ)
    set Nv : ℤ := (rkummerInfNorm45 v : ℤ)
    set B : ℤ := Nu ^ 2 * Nv ^ 2
    have hB_nn : 0 ≤ B := by positivity
    have hu : ∀ i : Fin 4, |u i| ≤ Nu := fun i => by
      have hi : (u i).natAbs ≤ rkummerInfNorm45 u := by
        match i with
        | 0 => simp only [rkummerInfNorm45]; omega
        | 1 => simp only [rkummerInfNorm45]; omega
        | 2 => simp only [rkummerInfNorm45]; omega
        | 3 => simp only [rkummerInfNorm45]; omega
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr hi
    have hv : ∀ i : Fin 4, |v i| ≤ Nv := fun i => by
      have hi : (v i).natAbs ≤ rkummerInfNorm45 v := by
        match i with
        | 0 => simp only [rkummerInfNorm45]; omega
        | 1 => simp only [rkummerInfNorm45]; omega
        | 2 => simp only [rkummerInfNorm45]; omega
        | 3 => simp only [rkummerInfNorm45]; omega
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr hi
    have hD : ∀ a b : Fin 4, |rkummerDiagPair45 u v a b| ≤ B := fun a b => by
      calc |rkummerDiagPair45 u v a b|
          = |u a| * |u b| * (|v a| * |v b|) := by simp only [rkummerDiagPair45, abs_mul]
        _ ≤ Nu * Nu * (Nv * Nv) := by
          gcongr <;> [exact hu a; exact hu b; exact hv a; exact hv b]
        _ = B := by simp only [B]; ring
    have hS : ∀ a b c d : Fin 4, |rkummerSymPair45 u v a b c d| ≤ 2 * B := fun a b c d => by
      calc |rkummerSymPair45 u v a b c d|
          ≤ |(u a * u b) * (v c * v d)| + |(u c * u d) * (v a * v b)| := abs_add_le _ _
        _ = |u a| * |u b| * (|v c| * |v d|) + |u c| * |u d| * (|v a| * |v b|) := by
          simp only [abs_mul]
        _ ≤ Nu * Nu * (Nv * Nv) + Nu * Nu * (Nv * Nv) := by
            gcongr <;> [exact hu a; exact hu b; exact hv c; exact hv d;
              exact hu c; exact hu d; exact hv a; exact hv b]
        _ = 2 * B := by simp only [B]; ring
    let evalD : List (ℤ × Fin 4 × Fin 4) → ℤ :=
      List.foldr (fun p acc => p.1 * rkummerDiagPair45 u v p.2.1 p.2.2 + acc) 0
    let evalS : List (ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ :=
      List.foldr (fun p acc => p.1 * rkummerSymPair45 u v p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 + acc) 0
    let l1D : List (ℤ × Fin 4 × Fin 4) → ℕ := fun L => (L.map (fun p => p.1.natAbs)).sum
    let l1S : List (ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℕ :=
        fun L => (L.map (fun p => p.1.natAbs)).sum
    have hD_list : ∀ L : List (ℤ × Fin 4 × Fin 4), |evalD L| ≤ (l1D L : ℤ) * B := by
      intro L
      induction L with
      | nil => simp [evalD, l1D]
      | cons p ps ih =>
        simp only [evalD, l1D, List.foldr_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        calc |p.1 * rkummerDiagPair45 u v p.2.1 p.2.2 + evalD ps|
            ≤ |p.1 * rkummerDiagPair45 u v p.2.1 p.2.2| + |evalD ps| := abs_add_le _ _
          _ = (p.1.natAbs : ℤ) * |rkummerDiagPair45 u v p.2.1 p.2.2| + |evalD ps| := by
              rw [abs_mul, Int.abs_eq_natAbs]
          _ ≤ (p.1.natAbs : ℤ) * B + (l1D ps : ℤ) * B := by
              gcongr; exact hD p.2.1 p.2.2
          _ = ((p.1.natAbs : ℤ) + (l1D ps : ℤ)) * B := by ring
    have hS_list : ∀ L : List (ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4), |evalS L| ≤
        (2 * l1S L : ℤ) * B := by
      intro L
      induction L with
      | nil => simp [evalS, l1S]
      | cons p ps ih =>
        simp only [evalS, l1S, List.foldr_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        calc |p.1 * rkummerSymPair45 u v p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 + evalS ps|
            ≤ |p.1 * rkummerSymPair45 u v p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2| + |evalS ps| :=
              abs_add_le _ _
          _ = (p.1.natAbs : ℤ) * |rkummerSymPair45 u v p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2| +
            |evalS ps| := by
              rw [abs_mul, Int.abs_eq_natAbs]
          _ ≤ (p.1.natAbs : ℤ) * (2 * B) + 2 * (l1S ps : ℤ) * B := by
              gcongr; exact hS _ _ _ _
          _ = 2 * ((p.1.natAbs : ℤ) + (l1S ps : ℤ)) * B := by ring
    have hB_of_lists : ∀ (val : ℤ) (C : ℕ)
        (LD : List (ℤ × Fin 4 × Fin 4)) (LS : List (ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4)),
        val = evalD LD + evalS LS → l1D LD + 2 * l1S LS ≤ C → |val| ≤ (C : ℤ) * B := by
      intro val C LD LS heq hsum
      calc |val| = |evalD LD + evalS LS| := by rw [heq]
        _ ≤ |evalD LD| + |evalS LS| := abs_add_le _ _
        _ ≤ (l1D LD : ℤ) * B + (2 * l1S LS : ℤ) * B := add_le_add (hD_list LD) (hS_list LS)
        _ = ((l1D LD + 2 * l1S LS : ℕ) : ℤ) * B := by push_cast; ring
        _ ≤ (C : ℤ) * B := by gcongr
    have h11 : |rkummerB11_45 u v| ≤ 9788 * B := by
      refine hB_of_lists _ 9788
        [(-2, 0, 3), (-2, 1, 2)]
        [(1, 0, 0, 3, 3), (-2, 0, 1, 2, 3), (2, 0, 2, 1, 3), (1, 1, 1, 2, 2)]
        (by dsimp only [rkummerB11_45, evalD, evalS, List.foldr]; ring) (by decide)
    have h12 : |rkummerB12_45 u v| ≤ 9788 * B := by
      refine hB_of_lists _ 9788
        [(-20, 0, 1)]
        [(10, 0, 0, 1, 1), (8, 0, 0, 1, 2), (-5, 0, 0, 2, 3), (-8, 0, 1, 0, 2),
         (-5, 0, 1, 2, 2), (1, 0, 1, 3, 3), (5, 0, 2, 0, 3), (5, 0, 2, 1, 2),
         (-2, 0, 2, 2, 3), (-1, 0, 3, 1, 3), (2, 0, 3, 2, 2), (1, 1, 1, 2, 3),
         (-1, 1, 2, 1, 3)]
        (by dsimp only [rkummerB12_45, evalD, evalS, List.foldr]; ring) (by decide)
    have h13 : |rkummerB13_45 u v| ≤ 9788 * B := by
      refine hB_of_lists _ 9788
        [(-16, 0, 0), (-25, 0, 2), (-1, 1, 3), (-1, 2, 2)]
        [(-50, 0, 0, 0, 1), (-20, 0, 0, 0, 2), (10, 0, 0, 0, 3), (-10, 0, 0, 1, 2),
         (-4, 0, 0, 2, 2), (4, 0, 1, 0, 3), (10, 0, 1, 1, 1), (4, 0, 1, 1, 2),
         (4, 0, 2, 1, 1), (-5, 0, 2, 1, 3), (-5, 0, 2, 2, 2), (1, 0, 2, 3, 3),
         (1, 0, 3, 2, 3), (1, 1, 2, 2, 3)]
        (by dsimp only [rkummerB13_45, evalD, evalS, List.foldr]; ring) (by decide)
    have h14 : |rkummerB14_45 u v| ≤ 940 * B := by
      refine hB_of_lists _ 940
        [(250, 0, 0), (100, 0, 1), (20, 0, 2), (10, 1, 1)]
        [(32, 0, 0, 0, 1), (100, 0, 0, 0, 2), (-20, 0, 0, 0, 3), (-10, 0, 0, 1, 3),
         (10, 0, 0, 2, 2), (20, 0, 1, 0, 2), (-30, 0, 1, 0, 3), (-10, 0, 1, 1, 2),
         (-4, 0, 1, 1, 3), (-8, 0, 2, 0, 3), (-10, 0, 2, 1, 1), (-8, 0, 2, 1, 2),
         (5, 0, 2, 2, 3), (1, 0, 3, 3, 3), (4, 1, 1, 1, 2), (-5, 1, 2, 2, 2),
         (-1, 1, 3, 2, 3), (2, 2, 2, 2, 3)]
        (by dsimp only [rkummerB14_45, evalD, evalS, List.foldr]; ring) (by decide)
    have h22 : |rkummerB22_45 u v| ≤ 9788 * B := by
      refine hB_of_lists _ 9788
        [(32, 0, 0), (32, 0, 2), (2, 2, 2)]
        [(100, 0, 0, 0, 1), (40, 0, 0, 0, 2), (-20, 0, 0, 0, 3), (-20, 0, 0, 1, 2),
         (-8, 0, 0, 1, 3), (17, 0, 0, 2, 2), (40, 0, 1, 0, 2), (-20, 0, 1, 1, 1),
         (-16, 0, 1, 1, 2), (10, 0, 1, 2, 3), (-10, 0, 2, 1, 3), (10, 0, 2, 2, 2),
         (10, 0, 3, 1, 2), (-4, 0, 3, 2, 3), (1, 1, 1, 3, 3), (-2, 1, 3, 2, 2)]
        (by dsimp only [rkummerB22_45, evalD, evalS, List.foldr]; ring) (by decide)
    have h23 : |rkummerB23_45 u v| ≤ 9788 * B := by
      refine hB_of_lists _ 9788
        [(100, 0, 1), (-20, 0, 2)]
        [(-50, 0, 0, 1, 1), (-20, 0, 0, 1, 2), (10, 0, 0, 1, 3), (10, 0, 0, 2, 2),
         (8, 0, 0, 2, 3), (20, 0, 1, 0, 2), (-10, 0, 1, 0, 3), (10, 0, 1, 1, 2),
         (-4, 0, 1, 1, 3), (8, 0, 1, 2, 2), (-8, 0, 2, 0, 3), (-10, 0, 2, 1, 1),
         (-8, 0, 2, 1, 2), (5, 0, 2, 2, 3), (4, 0, 3, 1, 1), (-5, 0, 3, 2, 2),
         (1, 1, 2, 3, 3), (-1, 1, 3, 2, 3)]
        (by dsimp only [rkummerB23_45, evalD, evalS, List.foldr]; ring) (by decide)
    have h24 : |rkummerB24_45 u v| ≤ 2337 * B := by
      refine hB_of_lists _ 2337
        [(280, 0, 0), (32, 0, 1), (35, 0, 2), (8, 0, 3), (8, 1, 2), (-5, 1, 3), (5, 2, 2), (2, 2,
          3)]
        [(330, 0, 0, 0, 1), (64, 0, 0, 0, 2), (-100, 0, 0, 0, 3), (-20, 0, 0, 1, 3),
         (20, 0, 0, 2, 2), (200, 0, 1, 0, 2), (-20, 0, 1, 0, 3), (-50, 0, 1, 1, 1),
         (-20, 0, 1, 1, 2), (20, 0, 1, 2, 2), (8, 0, 1, 2, 3), (-20, 0, 2, 0, 3),
         (20, 0, 2, 1, 2), (-25, 0, 2, 1, 3), (16, 0, 2, 2, 2), (10, 0, 3, 1, 1),
         (8, 0, 3, 1, 2), (-5, 0, 3, 2, 3), (10, 1, 1, 1, 2), (4, 1, 1, 1, 3),
         (-5, 1, 2, 2, 3), (-5, 1, 3, 2, 2), (1, 1, 3, 3, 3)]
        (by dsimp only [rkummerB24_45, evalD, evalS, List.foldr]; ring) (by decide)
    have h33 : |rkummerB33_45 u v| ≤ 9788 * B := by
      refine hB_of_lists _ 9788
        [(-32, 0, 1), (-2, 2, 3)]
        [(16, 0, 0, 1, 1), (100, 0, 0, 1, 2), (-20, 0, 0, 2, 3), (-100, 0, 1, 0, 2),
         (20, 0, 1, 1, 3), (-20, 0, 1, 2, 2), (20, 0, 2, 0, 3), (20, 0, 2, 1, 2),
         (8, 0, 2, 1, 3), (-20, 0, 3, 1, 1), (-8, 0, 3, 1, 2), (1, 2, 2, 3, 3)]
        (by dsimp only [rkummerB33_45, evalD, evalS, List.foldr]; ring) (by decide)
    have h34 : |rkummerB34_45 u v| ≤ 3080 * B := by
      refine hB_of_lists _ 3080
        [(-400, 0, 0), (-80, 0, 1), (-200, 0, 2), (-30, 0, 3), (10, 1, 2)]
        [(-280, 0, 0, 0, 1), (-330, 0, 0, 0, 2), (32, 0, 0, 0, 3), (50, 0, 0, 1, 3),
         (-50, 0, 0, 2, 2), (-32, 0, 1, 0, 2), (100, 0, 1, 0, 3), (16, 0, 1, 1, 1),
         (100, 0, 1, 1, 2), (-20, 0, 1, 2, 3), (20, 0, 2, 0, 3), (50, 0, 2, 1, 1),
         (20, 0, 2, 1, 2), (-20, 0, 2, 2, 2), (-8, 0, 2, 2, 3), (-10, 0, 3, 1, 2),
         (-4, 0, 3, 1, 3), (-10, 1, 1, 1, 3), (10, 1, 1, 2, 2), (-4, 1, 2, 1, 3),
         (8, 1, 2, 2, 2), (-5, 2, 2, 2, 3), (1, 2, 3, 3, 3)]
        (by dsimp only [rkummerB34_45, evalD, evalS, List.foldr]; ring) (by decide)
    have h44 : |rkummerB44_45 u v| ≤ 9788 * B := by
      refine hB_of_lists _ 9788
        [(2272, 0, 0), (560, 0, 1), (128, 0, 2), (40, 0, 3), (16, 1, 1), (40, 1, 2),
         (17, 2, 2), (10, 2, 3), (1, 3, 3)]
        [(800, 0, 0, 0, 1), (560, 0, 0, 0, 2), (-500, 0, 0, 0, 3), (-32, 0, 0, 1, 3),
         (32, 0, 0, 2, 2), (660, 0, 1, 0, 2), (-64, 0, 1, 0, 3), (-100, 0, 1, 1, 3),
         (100, 0, 1, 2, 2), (-200, 0, 2, 0, 3), (-40, 0, 2, 1, 3), (40, 0, 2, 2, 2),
         (20, 0, 3, 1, 3), (-20, 0, 3, 2, 2), (100, 1, 1, 1, 2), (-20, 1, 1, 2, 3),
         (-20, 1, 2, 1, 3), (-20, 1, 2, 2, 2), (-16, 1, 2, 2, 3), (-8, 1, 3, 2, 2)]
        (by dsimp only [rkummerB44_45, evalD, evalS, List.foldr]; ring) (by decide)
    refine ⟨h14, h24, h34, h44, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp only [rkummerBiquad45]
    · exact h11
    · exact h12
    · exact h13
    · exact le_trans h14 (by nlinarith only [hB_nn])
    · exact h12
    · exact h22
    · exact h23
    · exact le_trans h24 (by nlinarith only [hB_nn])
    · exact h13
    · exact h23
    · exact h33
    · exact le_trans h34 (by nlinarith only [hB_nn])
    · exact le_trans h14 (by nlinarith only [hB_nn])
    · exact le_trans h24 (by nlinarith only [hB_nn])
    · exact le_trans h34 (by nlinarith only [hB_nn])
    · exact h44
  have hinf_pos : ∀ k : Fin 4 → ℤ, IsPrimTuple45 k → 1 ≤ rkummerInfNorm45 k := by
    intro k hk
    by_contra hlt
    have h0 : rkummerInfNorm45 k = 0 := by omega
    have hk0 : (k 0).natAbs = 0 ∧ (k 1).natAbs = 0 ∧ (k 2).natAbs = 0 ∧ (k 3).natAbs = 0 := by
      simp only [rkummerInfNorm45] at h0
      omega
    simp only [IsPrimTuple45, rkummerGcd45, hk0.1, hk0.2.1, hk0.2.2.1, hk0.2.2.2,
      Nat.gcd_zero_left] at hk
    exact absurd hk (by decide)
  refine ⟨κ, hκ_prim, hκ_quartic, hκ_zero, hκ_fiber, hκ_double, hκ_basis, hκ_pair, ?_, ?_⟩
  · have hpow2_of_no_odd : ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ n)) →
        ∃ a : ℕ, n = 2 ^ a := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn hno
        by_cases hn1 : n = 1
        · exact ⟨0, by rw [hn1, pow_zero]⟩
        · have hp_pr : n.minFac.Prime := Nat.minFac_prime hn1
          have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
          have hp2 : n.minFac = 2 := by
            by_contra hne
            exact hno n.minFac hp_pr hne hp_dvd
          have h2dvd : 2 ∣ n := hp2 ▸ hp_dvd
          have hm_pos : 1 ≤ n / 2 := Nat.div_pos (Nat.le_of_dvd hn h2dvd) (by norm_num)
          have hm_lt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
          have hm_no : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ n / 2) := fun p hp hne hd =>
            hno p hp hne (dvd_trans hd (Nat.div_dvd_of_dvd h2dvd))
          rcases ih (n / 2) hm_lt hm_pos hm_no with ⟨a, ha⟩
          exact ⟨a + 1, by rw [pow_succ', ← ha, Nat.mul_div_cancel' h2dvd]⟩
    intro D
    set k : Fin 4 → ℤ := κ D
    set d : Fin 4 → ℤ := rkummerDelta45 k
    set g : ℕ := rkummerGcd45 d
    set Nk : ℕ := rkummerInfNorm45 k
    set N2 : ℕ := rkummerInfNorm45 (κ ((2 : ℕ) • D))
    have hd0_val : d 0 = rkummerDelta1_45 k := by simp [d, rkummerDelta45]
    have hd1_val : d 1 = rkummerDelta2_45 k := by simp [d, rkummerDelta45]
    have hd2_val : d 2 = rkummerDelta3_45 k := by simp [d, rkummerDelta45]
    have hd3_val : d 3 = rkummerDelta4_45 k := by simp [d, rkummerDelta45]
    have hNk_pos : 1 ≤ Nk := hinf_pos k (hκ_prim D)
    have hN2_pos : 1 ≤ N2 := hinf_pos (κ ((2 : ℕ) • D)) (hκ_prim ((2 : ℕ) • D))
    have hquarticR : rkummerQuarticR45 (fun i => (k i : ℝ)) = 0 := by
      have heq : rkummerQuarticR45 (fun i => (k i : ℝ)) = ((rkummerQuartic45 k : ℤ) : ℝ) := by
        simp only [rkummerQuarticR45, rkummerQuartic45]
        push_cast
        rfl
      rw [heq, hκ_quartic D, Int.cast_zero]
    have harch := j45_kummer_archimedean_lower_bound (fun i => (k i : ℝ)) hquarticR
    have hcast_abs_real : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hmax_k : max (max |(k 0 : ℝ)| |(k 1 : ℝ)|) (max |(k 2 : ℝ)| |(k 3 : ℝ)|) = (Nk : ℝ) := by
      simp only [Nk, rkummerInfNorm45, hcast_abs_real, Nat.cast_max]
    have hmax_d : max (max |rkummerDelta1R45 (fun i => (k i : ℝ))| |rkummerDelta2R45 (fun i => (k i
        : ℝ))|)
        (max |rkummerDelta3R45 (fun i => (k i : ℝ))| |rkummerDelta4R45 (fun i => (k i : ℝ))|) =
        (rkummerInfNorm45 d : ℝ) := by
      have hd1 : rkummerDelta1R45 (fun i => (k i : ℝ)) = ((d 0 : ℤ) : ℝ) := by
        rw [hd0_val]; dsimp only [rkummerDelta1R45, rkummerDelta1_45]; push_cast; rfl
      have hd2 : rkummerDelta2R45 (fun i => (k i : ℝ)) = ((d 1 : ℤ) : ℝ) := by
        rw [hd1_val]; dsimp only [rkummerDelta2R45, rkummerDelta2_45]; push_cast; rfl
      have hd3 : rkummerDelta3R45 (fun i => (k i : ℝ)) = ((d 2 : ℤ) : ℝ) := by
        rw [hd2_val]; dsimp only [rkummerDelta3R45, rkummerDelta3_45]; push_cast; rfl
      have hd4 : rkummerDelta4R45 (fun i => (k i : ℝ)) = ((d 3 : ℤ) : ℝ) := by
        rw [hd3_val]; dsimp only [rkummerDelta4R45, rkummerDelta4_45]; push_cast; rfl
      rw [hd1, hd2, hd3, hd4]
      simp only [rkummerInfNorm45, hcast_abs_real, Nat.cast_max]
    rw [hmax_k, hmax_d] at harch
    have hNd_pos : 1 ≤ rkummerInfNorm45 d := by
      have h1 : (1 : ℝ) ≤ (Nk : ℝ) := by exact_mod_cast hNk_pos
      have hgt0 : (0 : ℝ) < (rkummerInfNorm45 d : ℝ) := by
        have hpow : (1 : ℝ) ≤ (Nk : ℝ) ^ 4 := one_le_pow₀ h1
        linarith only [harch, hpow]
      have hpos_nat : 0 < rkummerInfNorm45 d := by exact_mod_cast hgt0
      omega
    have hg_pos : 1 ≤ g := by
      by_contra hlt
      have hg0 : g = 0 := by omega
      have hd0 : (d 0).natAbs = 0 ∧ (d 1).natAbs = 0 ∧ (d 2).natAbs = 0 ∧ (d 3).natAbs = 0 := by
        simp only [g, rkummerGcd45] at hg0
        have h12 : Nat.gcd (d 0).natAbs (d 1).natAbs = 0 :=
          Nat.eq_zero_of_gcd_eq_zero_left hg0
        have h34 : Nat.gcd (d 2).natAbs (d 3).natAbs = 0 :=
          Nat.eq_zero_of_gcd_eq_zero_right hg0
        exact ⟨Nat.eq_zero_of_gcd_eq_zero_left h12, Nat.eq_zero_of_gcd_eq_zero_right h12,
          Nat.eq_zero_of_gcd_eq_zero_left h34, Nat.eq_zero_of_gcd_eq_zero_right h34⟩
      simp only [rkummerInfNorm45, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2, max_self] at hNd_pos
      omega
    have hs7 := j45_kummer_gcd_divides_16_away_from_29_1009 k (hκ_prim D) (hκ_quartic D)
    have hp_red : IsReducedMumford45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 :=
      (Classical.choose_spec (h_mum.2.2.2 D).exists).1
    have hs8 := j45_kummer_bad_primes_29_1009
      (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 hp_red
    have hodd_g : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ g) := by
      intro p hp hne2
      by_cases hp29 : p = 29
      · rw [hp29]; exact hs8.1
      · by_cases hp1009 : p = 1009
        · rw [hp1009]; exact hs8.2
        · exact hs7.2 p hp hne2 hp29 hp1009
    have hg_le16 : g ≤ 16 := by
      rcases hpow2_of_no_odd g hg_pos hodd_g with ⟨a, ha⟩
      have ha_le4 : a ≤ 4 := by
        by_contra hgt
        have ha5 : 5 ≤ a := by omega
        have hdvd32 : 32 ∣ g := by
          rw [ha, show (32 : ℕ) = 2 ^ 5 by norm_num]
          exact Nat.pow_dvd_pow 2 ha5
        exact hs7.1 hdvd32
      calc g = 2 ^ a := ha
        _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) ha_le4
        _ = 16 := by norm_num
    have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ d i := by
      intro i
      apply Int.ofNat_dvd_left.mpr
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hmul_N2 : g * N2 = rkummerInfNorm45 d := by
      have hN2_eq : N2 = rkummerInfNorm45 (rkummerPrimDouble45 k) := by
        rcases hκ_double D with h | h
        · dsimp only [N2, κ]; rw [h]
        · dsimp only [N2, κ]; rw [h]
          simp only [rkummerInfNorm45, Pi.neg_apply, Int.natAbs_neg]; rfl
      have hprim_eq : rkummerPrimDouble45 k = fun i => d i / (g : ℤ) := by
        simp only [rkummerPrimDouble45, d, g, show g ≠ 0 by omega, ↓reduceIte]
      rw [hN2_eq, hprim_eq]
      have hg_mul : ∀ i : Fin 4, g * (d i / (g : ℤ)).natAbs = (d i).natAbs := by
        intro i
        have heq : (g : ℤ) * (d i / (g : ℤ)) = d i := Int.mul_ediv_cancel' (hg_dvd i)
        calc g * (d i / (g : ℤ)).natAbs = ((g : ℤ).natAbs) * (d i / (g : ℤ)).natAbs := by simp
          _ = ((g : ℤ) * (d i / (g : ℤ))).natAbs := (Int.natAbs_mul _ _).symm
          _ = (d i).natAbs := by rw [heq]
      dsimp only [rkummerInfNorm45]
      rw [← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left,
        hg_mul 0, hg_mul 1, hg_mul 2, hg_mul 3]
    have hNk_real_pos : (0 : ℝ) < (Nk : ℝ) := by exact_mod_cast hNk_pos
    have hN2_real_pos : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast hN2_pos
    constructor
    · have hle : (Nk : ℝ) ^ 4 ≤ 96 * (N2 : ℝ) := by
        have hg_real : (g : ℝ) ≤ 16 := by exact_mod_cast hg_le16
        have hNd_eq : (rkummerInfNorm45 d : ℝ) = (g : ℝ) * (N2 : ℝ) := by
          exact_mod_cast hmul_N2.symm
        calc (Nk : ℝ) ^ 4 ≤ 6 * (rkummerInfNorm45 d : ℝ) := by linarith only [harch]
          _ = 6 * ((g : ℝ) * (N2 : ℝ)) := by rw [hNd_eq]
          _ ≤ 6 * (16 * (N2 : ℝ)) := by nlinarith only [hg_real, hN2_real_pos]
          _ = 96 * (N2 : ℝ) := by ring
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_pow, Real.log_mul (by norm_num) hN2_real_pos.ne'] at hlog
      simp only [Nat.cast_ofNat] at hlog
      simp only [rkummerTupleHeight45]
      change (4 : ℝ) * Real.log (Nk : ℝ) - Real.log 96 ≤ Real.log (N2 : ℝ)
      linarith only [hlog]
    · have hNd_le : rkummerInfNorm45 d ≤ 9788 * Nk ^ 4 := by
        rcases hbound_gen k k with ⟨h14, h24, h34, h44, _⟩
        have hNx_nn : (0 : ℤ) ≤ (Nk : ℤ) ^ 4 := by positivity
        have hpow4 : (Nk : ℤ) ^ 2 * (Nk : ℤ) ^ 2 = (Nk : ℤ) ^ 4 := by ring
        change |rkummerB14_45 k k| ≤ 940 * ((Nk : ℤ) ^ 2 * (Nk : ℤ) ^ 2) at h14
        change |rkummerB24_45 k k| ≤ 2337 * ((Nk : ℤ) ^ 2 * (Nk : ℤ) ^ 2) at h24
        change |rkummerB34_45 k k| ≤ 3080 * ((Nk : ℤ) ^ 2 * (Nk : ℤ) ^ 2) at h34
        change |rkummerB44_45 k k| ≤ 9788 * ((Nk : ℤ) ^ 2 * (Nk : ℤ) ^ 2) at h44
        rw [hpow4] at h14 h24 h34 h44
        have hd1 : d 0 = 2 * rkummerB14_45 k k := by
          rw [hd0_val]; dsimp only [rkummerDelta1_45, rkummerB14_45,
            rkummerSymPair45, rkummerDiagPair45]; ring
        have hd2 : d 1 = 2 * rkummerB24_45 k k + 10 * rkummerQuartic45 k := by
          rw [hd1_val]; dsimp only [rkummerDelta2_45, rkummerB24_45,
            rkummerQuartic45, rkummerSymPair45, rkummerDiagPair45]; ring
        have hd3 : d 2 = 2 * rkummerB34_45 k k := by
          rw [hd2_val]; dsimp only [rkummerDelta3_45, rkummerB34_45,
            rkummerSymPair45, rkummerDiagPair45]; ring
        have hd4 : d 3 = rkummerB44_45 k k := by
          rw [hd3_val]; dsimp only [rkummerDelta4_45, rkummerB44_45,
            rkummerSymPair45, rkummerDiagPair45]; ring
        have hd0_abs : |d 0| ≤ 9788 * (Nk : ℤ) ^ 4 := by
          rw [hd1, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; linarith only [h14, hNx_nn]
        have hd1_abs : |d 1| ≤ 9788 * (Nk : ℤ) ^ 4 := by
          rw [hd2, hκ_quartic D, mul_zero, add_zero, abs_mul, abs_of_pos
              (by norm_num : (0 : ℤ) < 2)]
          linarith only [h24, hNx_nn]
        have hd2_abs : |d 2| ≤ 9788 * (Nk : ℤ) ^ 4 := by
          rw [hd3, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; linarith only [h34, hNx_nn]
        have hd3_abs : |d 3| ≤ 9788 * (Nk : ℤ) ^ 4 := by
          rw [hd4]; exact h44
        have hof : ∀ (t : ℤ) (C : ℕ), |t| ≤ (C : ℤ) → t.natAbs ≤ C := fun t C ht => by
          rw [Int.abs_eq_natAbs] at ht
          exact Int.ofNat_le.mp ht
        have h0 : (d 0).natAbs ≤ 9788 * Nk ^ 4 := hof (d 0) (9788 * Nk ^ 4)
            (by push_cast; exact hd0_abs)
        have h1 : (d 1).natAbs ≤ 9788 * Nk ^ 4 := hof (d 1) (9788 * Nk ^ 4)
            (by push_cast; exact hd1_abs)
        have h2 : (d 2).natAbs ≤ 9788 * Nk ^ 4 := hof (d 2) (9788 * Nk ^ 4)
            (by push_cast; exact hd2_abs)
        have h3 : (d 3).natAbs ≤ 9788 * Nk ^ 4 := hof (d 3) (9788 * Nk ^ 4)
            (by push_cast; exact hd3_abs)
        simp only [rkummerInfNorm45]
        omega
      have hN2_le : N2 ≤ 9788 * Nk ^ 4 := by
        calc N2 = 1 * N2 := (one_mul N2).symm
          _ ≤ g * N2 := Nat.mul_le_mul_right N2 hg_pos
          _ = rkummerInfNorm45 d := hmul_N2
          _ ≤ 9788 * Nk ^ 4 := hNd_le
      have hle : (N2 : ℝ) ≤ 9788 * (Nk : ℝ) ^ 4 := by exact_mod_cast hN2_le
      have hlog := Real.log_le_log hN2_real_pos hle
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hNk_real_pos.ne'), Real.log_pow] at hlog
      simp only [Nat.cast_ofNat] at hlog
      simp only [rkummerTupleHeight45]
      change Real.log (N2 : ℝ) ≤ 4 * Real.log (Nk : ℝ) + Real.log 9788
      linarith only [hlog]
  · intro D₁ D₂
    set x : Fin 4 → ℤ := κ D₁
    set y : Fin 4 → ℤ := κ D₂
    set z : Fin 4 → ℤ := κ (D₁ + D₂)
    set w : Fin 4 → ℤ := κ (D₁ - D₂)
    set Nx : ℕ := rkummerInfNorm45 x
    set Ny : ℕ := rkummerInfNorm45 y
    set Nz : ℕ := rkummerInfNorm45 z
    set Nw : ℕ := rkummerInfNorm45 w
    have hNx_pos : 1 ≤ Nx := hinf_pos x (hκ_prim D₁)
    have hNy_pos : 1 ≤ Ny := hinf_pos y (hκ_prim D₂)
    have hNz_pos : 1 ≤ Nz := hinf_pos z (hκ_prim (D₁ + D₂))
    have hNw_pos : 1 ≤ Nw := hinf_pos w (hκ_prim (D₁ - D₂))
    have hlam : ∃ lam : ℚ, ∀ i j : Fin 4,
        ((z i : ℚ) * (w j : ℚ) + (z j : ℚ) * (w i : ℚ)) =
          2 * lam * ((rkummerBiquad45 i j x y : ℤ) : ℚ) := by
      have hSym_cast : ∀ a b c d : Fin 4,
          rkummerSymPair45 (fun t => (x t : ℚ)) (fun t => (y t : ℚ)) a b c d =
            ((rkummerSymPair45 x y a b c d : ℤ) : ℚ) := fun _ _ _ _ => by
        simp only [rkummerSymPair45]; push_cast; rfl
      have hDiag_cast : ∀ a b : Fin 4,
          rkummerDiagPair45 (fun t => (x t : ℚ)) (fun t => (y t : ℚ)) a b =
            ((rkummerDiagPair45 x y a b : ℤ) : ℚ) := fun _ _ => by
        simp only [rkummerDiagPair45]; push_cast; rfl
      have hcast : ∀ i j : Fin 4,
          rkummerBiquad45 i j (fun t => (x t : ℚ)) (fun t => (y t : ℚ)) =
            ((rkummerBiquad45 i j x y : ℤ) : ℚ) := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
            rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45,
              rkummerB44_45,
            hSym_cast, hDiag_cast] <;>
          push_cast <;> rfl
      have hred1 : IsReducedMumford45 (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2 :=
        (Classical.choose_spec (h_mum.2.2.2 D₁).exists).1
      have hred2 : IsReducedMumford45 (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum D₂).2 :=
        (Classical.choose_spec (h_mum.2.2.2 D₂).exists).1
      by_cases hcase : (j45MumfordPair45 h_mum D₁).1.natDegree ≤ 1 ∨
          (j45MumfordPair45 h_mum D₂).1.natDegree ≤ 1 ∨ D₁ = D₂ ∨ D₁ = -D₂
      · rcases j45_kummer_biquadratic_deg_le_one h_mum hirred hκ_quartic hκ_zero hκ_neg hκ_double
            D₁ D₂ hcase with ⟨lam, hlam_eq⟩
        refine ⟨lam, fun i j => ?_⟩
        rw [← hcast i j]
        exact hlam_eq i j
      · push Not at hcase
        have hdeg1 : (j45MumfordPair45 h_mum D₁).1.natDegree = 2 := by
          have := hred1.2.1; omega
        have hdeg2 : (j45MumfordPair45 h_mum D₂).1.natDegree = 2 := by
          have := hred2.2.1; omega
        by_cases hcop : IsCoprime (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₂).1
        · rcases j45_kummer_biquadratic_coprime_deg2 h_mum D₁ D₂ hdeg1 hdeg2 hcop with ⟨lam,
            hlam_eq⟩
          refine ⟨lam, fun i j => ?_⟩
          rw [← hcast i j]
          exact hlam_eq i j
        · rcases j45_kummer_biquadratic_shared_root_deg2 h_mum hirred hκ_quartic hκ_neg hκ_double
              D₁ D₂ hdeg1 hdeg2 hcop hcase.2.2.1 hcase.2.2.2 with ⟨lam, hlam_eq⟩
          refine ⟨lam, fun i j => ?_⟩
          rw [← hcast i j]
          exact hlam_eq i j
    rcases hlam with ⟨lam, hlam_eq⟩
    have hlam_abs : |lam| ≤ 1 := by
      by_cases hlam0 : lam = 0
      · rw [hlam0, abs_zero]; norm_num
      · set r : ℕ := lam.num.natAbs
        set s : ℕ := lam.den
        have hr_pos : 0 < r := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hlam0)
        have hs_pos : 0 < s := Rat.den_pos lam
        have hcop : Nat.Coprime r s := lam.reduced
        have hlam_mul : lam * (s : ℚ) = (lam.num : ℚ) := Rat.mul_den_eq_num lam
        have hr_eq1 : r = 1 := by
          by_contra hr_ne1
          set p : ℕ := r.minFac
          have hp_pr : p.Prime := Nat.minFac_prime hr_ne1
          have hp_dvd_r : p ∣ r := Nat.minFac_dvd r
          have hp_ndvd_s : ¬ (p ∣ s) := fun hd =>
            hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_r hd)
          have hp_dvd_num : (p : ℤ) ∣ lam.num := Int.ofNat_dvd_left.mpr hp_dvd_r
          have hdiag : ∀ i : Fin 4, (p : ℤ) ∣ z i * w i := by
            intro i
            have hq := hlam_eq i i
            have hq1 : (z i : ℚ) * (w i : ℚ) = lam * ((rkummerBiquad45 i i x y : ℤ) : ℚ) := by
              linarith only [hq]
            have hq2 : (s : ℚ) * ((z i : ℚ) * (w i : ℚ)) =
                (lam.num : ℚ) * ((rkummerBiquad45 i i x y : ℤ) : ℚ) := by
              calc (s : ℚ) * ((z i : ℚ) * (w i : ℚ))
                  = (s : ℚ) * (lam * ((rkummerBiquad45 i i x y : ℤ) : ℚ)) := by rw [hq1]
                _ = (lam * (s : ℚ)) * ((rkummerBiquad45 i i x y : ℤ) : ℚ) := by ring
                _ = (lam.num : ℚ) * ((rkummerBiquad45 i i x y : ℤ) : ℚ) := by rw [hlam_mul]
            have hz_eq : (s : ℤ) * (z i * w i) = lam.num * rkummerBiquad45 i i x y := by
              exact_mod_cast hq2
            have hdvd_lhs : p ∣ s * (z i * w i).natAbs := by
              have h1 : (p : ℤ) ∣ (s : ℤ) * (z i * w i) := by
                rw [hz_eq]; exact dvd_mul_of_dvd_left hp_dvd_num _
              simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h1
            exact Int.ofNat_dvd_left.mpr ((hp_pr.dvd_mul.mp hdvd_lhs).resolve_left hp_ndvd_s)
          have hsum_dvd : ∀ i j : Fin 4, (p : ℤ) ∣ z i * w j + z j * w i := by
            intro i j
            have hq := hlam_eq i j
            have hq2 : (s : ℚ) * ((z i : ℚ) * (w j : ℚ) + (z j : ℚ) * (w i : ℚ)) =
                2 * (lam.num : ℚ) * ((rkummerBiquad45 i j x y : ℤ) : ℚ) := by
              calc (s : ℚ) * ((z i : ℚ) * (w j : ℚ) + (z j : ℚ) * (w i : ℚ))
                  = (s : ℚ) * (2 * lam * ((rkummerBiquad45 i j x y : ℤ) : ℚ)) := by rw [hq]
                _ = 2 * (lam * (s : ℚ)) * ((rkummerBiquad45 i j x y : ℤ) : ℚ) := by ring
                _ = 2 * (lam.num : ℚ) * ((rkummerBiquad45 i j x y : ℤ) : ℚ) := by rw [hlam_mul]
            have hz_eq : (s : ℤ) * (z i * w j + z j * w i) =
                2 * lam.num * rkummerBiquad45 i j x y := by
              exact_mod_cast hq2
            have hdvd_lhs : p ∣ s * (z i * w j + z j * w i).natAbs := by
              have h1 : (p : ℤ) ∣ (s : ℤ) * (z i * w j + z j * w i) := by
                rw [hz_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_dvd_num 2) _
              simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h1
            exact Int.ofNat_dvd_left.mpr ((hp_pr.dvd_mul.mp hdvd_lhs).resolve_left hp_ndvd_s)
          have hprod_dvd : ∀ i j : Fin 4, p ∣ (z i).natAbs ∨ p ∣ (w j).natAbs := by
            intro i j
            have hid : (z i * w j) ^ 2 =
                (z i * w j + z j * w i) * (z i * w j) - (z i * w i) * (z j * w j) := by ring
            have hsq_dvd : (p : ℤ) ∣ (z i * w j) ^ 2 := by
              rw [hid]
              exact dvd_sub (dvd_mul_of_dvd_left (hsum_dvd i j) _)
                (dvd_mul_of_dvd_left (hdiag i) _)
            have hnat_sq : p ∣ ((z i).natAbs * (w j).natAbs) ^ 2 := by
              have h1 := Int.ofNat_dvd_left.mp hsq_dvd
              simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
            exact hp_pr.dvd_mul.mp (hp_pr.dvd_of_dvd_pow hnat_sq)
          have hz_all : ∀ i : Fin 4, ¬ (p ∣ (z i).natAbs) → False := by
            intro i hi
            have hw_all : ∀ j : Fin 4, p ∣ (w j).natAbs := fun j =>
              (hprod_dvd i j).resolve_left hi
            have hp_gcd_w : p ∣ rkummerGcd45 w := by
              simp only [rkummerGcd45]
              exact Nat.dvd_gcd (Nat.dvd_gcd (hw_all 0) (hw_all 1))
                (Nat.dvd_gcd (hw_all 2) (hw_all 3))
            rw [hκ_prim (D₁ - D₂)] at hp_gcd_w
            exact hp_pr.not_dvd_one hp_gcd_w
          have hz_dvd : ∀ i : Fin 4, p ∣ (z i).natAbs := fun i =>
            by_contra (hz_all i)
          have hp_gcd_z : p ∣ rkummerGcd45 z := by
            simp only [rkummerGcd45]
            exact Nat.dvd_gcd (Nat.dvd_gcd (hz_dvd 0) (hz_dvd 1))
              (Nat.dvd_gcd (hz_dvd 2) (hz_dvd 3))
          rw [hκ_prim (D₁ + D₂)] at hp_gcd_z
          exact hp_pr.not_dvd_one hp_gcd_z
        have hlam_abs_eq : |lam| = (1 : ℚ) / (s : ℚ) := by
          rw [← Rat.num_div_den lam, abs_div, show |(lam.num : ℚ)| = (r : ℚ) from by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast], hr_eq1, Nat.cast_one,
            abs_of_pos (by exact_mod_cast hs_pos : (0 : ℚ) < (s : ℚ))]
        rw [hlam_abs_eq]
        have hs_ge1 : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs_pos
        exact div_le_one_of_le₀ hs_ge1 (by positivity)
    have hB_bound : ∀ i j : Fin 4,
        |rkummerBiquad45 i j x y| ≤ 9788 * ((Nx : ℤ) ^ 2 * (Ny : ℤ) ^ 2) :=
      (hbound_gen x y).2.2.2.2
    set M : ℝ := 9788 * (Nx : ℝ) ^ 2 * (Ny : ℝ) ^ 2
    have hM_nn : 0 ≤ M := by positivity
    have hlamR : |(lam : ℝ)| ≤ 1 := by exact_mod_cast hlam_abs
    have hB_real : ∀ i j : Fin 4, |((rkummerBiquad45 i j x y : ℤ) : ℝ)| ≤ M := by
      intro i j
      have hb : ((|rkummerBiquad45 i j x y| : ℤ) : ℝ) ≤
          ((9788 * ((Nx : ℤ) ^ 2 * (Ny : ℤ) ^ 2) : ℤ) : ℝ) :=
        Int.cast_le.mpr (hB_bound i j)
      rw [Int.cast_abs] at hb
      push_cast at hb
      simpa only [M, mul_assoc] using hb
    have hzw_bound : ∀ i j : Fin 4, |(z i : ℝ) * (w j : ℝ)| ≤ 3 * M := by
      intro i j
      set t : ℝ := (z i : ℝ) * (w j : ℝ)
      have hquad : t ^ 2 = ((z i : ℝ) * (w j : ℝ) + (z j : ℝ) * (w i : ℝ)) * t -
          ((z i : ℝ) * (w i : ℝ)) * ((z j : ℝ) * (w j : ℝ)) := by
        dsimp only [t]; ring
      have hsumR : (z i : ℝ) * (w j : ℝ) + (z j : ℝ) * (w i : ℝ) =
          2 * (lam : ℝ) * ((rkummerBiquad45 i j x y : ℤ) : ℝ) := by
        exact_mod_cast hlam_eq i j
      have hdiag_i : (z i : ℝ) * (w i : ℝ) =
          (lam : ℝ) * ((rkummerBiquad45 i i x y : ℤ) : ℝ) := by
        have hq : (z i : ℚ) * (w i : ℚ) = lam * ((rkummerBiquad45 i i x y : ℤ) : ℚ) := by
          linarith only [hlam_eq i i]
        exact_mod_cast hq
      have hdiag_j : (z j : ℝ) * (w j : ℝ) =
          (lam : ℝ) * ((rkummerBiquad45 j j x y : ℤ) : ℝ) := by
        have hq : (z j : ℚ) * (w j : ℚ) = lam * ((rkummerBiquad45 j j x y : ℤ) : ℚ) := by
          linarith only [hlam_eq j j]
        exact_mod_cast hq
      have htsq : |t| ^ 2 ≤ 2 * M * |t| + M ^ 2 := by
        calc |t| ^ 2 = t ^ 2 := sq_abs t
          _ = |t ^ 2| := (abs_of_nonneg (sq_nonneg t)).symm
          _ = |2 * (lam : ℝ) * ((rkummerBiquad45 i j x y : ℤ) : ℝ) * t -
              ((lam : ℝ) * ((rkummerBiquad45 i i x y : ℤ) : ℝ)) *
                ((lam : ℝ) * ((rkummerBiquad45 j j x y : ℤ) : ℝ))| := by
              rw [hquad, hsumR, hdiag_i, hdiag_j]
          _ ≤ |2 * (lam : ℝ) * ((rkummerBiquad45 i j x y : ℤ) : ℝ) * t| +
              |((lam : ℝ) * ((rkummerBiquad45 i i x y : ℤ) : ℝ)) *
                ((lam : ℝ) * ((rkummerBiquad45 j j x y : ℤ) : ℝ))| := abs_sub _ _
          _ = 2 * |(lam : ℝ)| * |((rkummerBiquad45 i j x y : ℤ) : ℝ)| * |t| +
              (|(lam : ℝ)| * |((rkummerBiquad45 i i x y : ℤ) : ℝ)|) *
                (|(lam : ℝ)| * |((rkummerBiquad45 j j x y : ℤ) : ℝ)|) := by
              simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * 1 * M * |t| + (1 * M) * (1 * M) := by
              gcongr <;> first | exact hlamR | exact hB_real _ _
          _ = 2 * M * |t| + M ^ 2 := by ring
      have hfac : (|t| - 3 * M) * (|t| + M) + 2 * M ^ 2 = |t| ^ 2 - 2 * M * |t| - M ^ 2 := by
        ring
      have hle0 : (|t| - 3 * M) * (|t| + M) ≤ -2 * M ^ 2 := by linarith only [hfac, htsq]
      nlinarith only [hle0, hM_nn, abs_nonneg t]
    have hinf_att : ∀ v : Fin 4 → ℤ, ∃ i : Fin 4, (v i).natAbs = rkummerInfNorm45 v := by
      intro v
      simp only [rkummerInfNorm45]
      rcases le_total (v 0).natAbs (v 1).natAbs with h01 | h01 <;>
        rcases le_total (v 2).natAbs (v 3).natAbs with h23 | h23
      · rcases le_total (v 1).natAbs (v 3).natAbs with h13 | h13
        · refine ⟨3, ?_⟩; omega
        · refine ⟨1, ?_⟩; omega
      · rcases le_total (v 1).natAbs (v 2).natAbs with h12 | h12
        · refine ⟨2, ?_⟩; omega
        · refine ⟨1, ?_⟩; omega
      · rcases le_total (v 0).natAbs (v 3).natAbs with h03 | h03
        · refine ⟨3, ?_⟩; omega
        · refine ⟨0, ?_⟩; omega
      · rcases le_total (v 0).natAbs (v 2).natAbs with h02 | h02
        · refine ⟨2, ?_⟩; omega
        · refine ⟨0, ?_⟩; omega
    rcases hinf_att z with ⟨iz, hiz⟩
    rcases hinf_att w with ⟨jw, hjw⟩
    have hNzNw : (Nz : ℝ) * (Nw : ℝ) ≤ 29364 * (Nx : ℝ) ^ 2 * (Ny : ℝ) ^ 2 := by
      have hz_eq : |(z iz : ℝ)| = (Nz : ℝ) := by
        rw [← Int.cast_abs, show |z iz| = ((z iz).natAbs : ℤ) from Int.abs_eq_natAbs _, hiz]
        rfl
      have hw_eq : |(w jw : ℝ)| = (Nw : ℝ) := by
        rw [← Int.cast_abs, show |w jw| = ((w jw).natAbs : ℤ) from Int.abs_eq_natAbs _, hjw]
        rfl
      calc (Nz : ℝ) * (Nw : ℝ) = |(z iz : ℝ)| * |(w jw : ℝ)| := by rw [hz_eq, hw_eq]
        _ = |(z iz : ℝ) * (w jw : ℝ)| := (abs_mul _ _).symm
        _ ≤ 3 * M := hzw_bound iz jw
        _ = 29364 * (Nx : ℝ) ^ 2 * (Ny : ℝ) ^ 2 := by simp only [M]; ring
    have hNx_real_pos : (0 : ℝ) < (Nx : ℝ) := by exact_mod_cast hNx_pos
    have hNy_real_pos : (0 : ℝ) < (Ny : ℝ) := by exact_mod_cast hNy_pos
    have hNz_real_pos : (0 : ℝ) < (Nz : ℝ) := by exact_mod_cast hNz_pos
    have hNw_real_pos : (0 : ℝ) < (Nw : ℝ) := by exact_mod_cast hNw_pos
    have hlog := Real.log_le_log (mul_pos hNz_real_pos hNw_real_pos) hNzNw
    rw [Real.log_mul hNz_real_pos.ne' hNw_real_pos.ne',
      Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hNx_real_pos.ne'))
        (pow_ne_zero 2 hNy_real_pos.ne'),
      Real.log_mul (by norm_num) (pow_ne_zero 2 hNx_real_pos.ne'),
      Real.log_pow, Real.log_pow] at hlog
    simp only [Nat.cast_ofNat] at hlog
    simp only [rkummerTupleHeight45]
    change Real.log (Nz : ℝ) + Real.log (Nw : ℝ) ≤
      2 * Real.log (Nx : ℝ) + 2 * Real.log (Ny : ℝ) + Real.log 29364
    linarith only [hlog]

end SingmastersConjecture
