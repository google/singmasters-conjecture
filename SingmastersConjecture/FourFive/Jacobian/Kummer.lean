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
-- Assemble Kummer map properties, duplication height bounds, and parallelogram law.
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
      have hlow : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).degree <
          (Polynomial.X ^ 5 : Polynomial ℤ).degree := by
        have : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
          compute_degree!
        rw [Polynomial.degree_X_pow]
        exact (Polynomial.degree_lt_iff_coeff_zero _ 5).mpr fun m hm =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [show polyF45 ℤ = Polynomial.X ^ 5 +
        (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) by
          simp only [polyF45]; ring]
      exact (Polynomial.monic_X_pow 5).add_of_left hlow
    have hmapQ : (polyF45 ℤ).map (algebraMap ℤ ℚ) = polyF45 ℚ := by simp [polyF45]
    rw [← hmapQ,
      ← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hfZ_monic.isPrimitive]
    have : (nilradical ℤ).IsPrime := by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot
    refine Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
      (Int.castRingHom (ZMod 2)) (polyF45 ℤ) hfZ_monic ?_
    rw [show (polyF45 ℤ).map (Int.castRingHom (ZMod 2)) = polyF45 (ZMod 2) by simp [polyF45]]
    set f2 : Polynomial (ZMod 2) := polyF45 (ZMod 2)
    have hf2_eq : f2 = Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1 := by
      simp only [f2, polyF45]
      rw [← map_ofNat Polynomial.C 5, show (5 : ZMod 2) = 1 by decide, map_one,
        ← map_ofNat Polynomial.C 4, show (4 : ZMod 2) = 0 by decide, map_zero,
        sub_eq_add_neg, CharTwo.neg_eq, one_mul, zero_mul, add_zero]
    have hf2_deg : f2.natDegree = 5 := by rw [hf2_eq]; compute_degree!
    have hf2_ne : f2 ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hf2_deg; omega
    have hz2_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hdeg0_unit : ∀ p : Polynomial (ZMod 2), p ≠ 0 → p.natDegree = 0 → IsUnit p := by
      intro p hp hd
      have hpC := Polynomial.eq_C_of_natDegree_eq_zero hd
      rw [hpC, hz2_one (p.coeff 0) fun h0 => hp (by rw [hpC, h0, map_zero]), map_one]
      exact isUnit_one
    have hno_deg12 : ∀ r : Polynomial (ZMod 2), r ∣ f2 → r.natDegree ≠ 1 ∧ r.natDegree ≠ 2 := by
      rintro r ⟨s, hs⟩
      have hr0 : r ≠ 0 := fun h0 => hf2_ne (by rw [hs, h0, zero_mul])
      have hrev : ∀ x : ZMod 2, r.eval x = 1 := fun x => hz2_one _ fun hz => by
        have hf : f2.eval x = 1 := by
          rw [hf2_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one]
          fin_cases x <;> decide
        have h := congrArg (Polynomial.eval x) hs
        rw [hf, Polynomial.eval_mul, hz, zero_mul] at h; exact one_ne_zero h
      refine ⟨fun hdeg1 => ?_, fun hdeg2 => ?_⟩
      · have hr_lin := Polynomial.eq_X_add_C_of_degree_le_one
          (by rw [Polynomial.degree_eq_natDegree hr0, hdeg1]; rfl)
        have hc1 : r.coeff 1 = 1 := hz2_one _ fun h0 => hr0
          (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, hdeg1]; exact h0))
        have hc0 : r.coeff 0 = 1 := by
          have := congrArg (Polynomial.eval (0 : ZMod 2)) hr_lin; simpa [hrev 0] using this.symm
        have h1 := congrArg (Polynomial.eval (1 : ZMod 2)) hr_lin
        rw [hrev 1, hc1, hc0] at h1; simp at h1
      · have hr_quad : r = Polynomial.C (r.coeff 2) * Polynomial.X ^ 2 +
            Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) := by
          ext n; rcases lt_or_ge n 3 with hn | hn
          · interval_cases n <;> simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
              show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
        have hc2 : r.coeff 2 = 1 := hz2_one _ fun h0 => hr0
          (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, hdeg2]; exact h0))
        have hc0 : r.coeff 0 = 1 := by
          have := congrArg (Polynomial.eval (0 : ZMod 2)) hr_quad; simpa [hrev 0] using this.symm
        have hc1 : r.coeff 1 = 1 := hz2_one _ fun h0 => by
          have h := congrArg (Polynomial.eval (1 : ZMod 2)) hr_quad
          rw [hrev 1, hc2, hc0, h0] at h; simp at h
        have hr_eq : r = Polynomial.X ^ 2 + Polynomial.X + 1 := by
          rw [hr_quad, hc2, hc1, hc0, map_one, one_mul, one_mul]
        have hid : f2 = r * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) +
            Polynomial.X ^ 2 := by
          rw [hf2_eq, hr_eq]
          have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
            rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
          have h3 : (3 : Polynomial (ZMod 2)) = 1 := by
            rw [← map_ofNat Polynomial.C 3, show (3 : ZMod 2) = 1 by decide, map_one]
          have h4 : (4 : Polynomial (ZMod 2)) = 0 := by
            rw [← map_ofNat Polynomial.C 4, show (4 : ZMod 2) = 0 by decide, map_zero]
          calc Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1
              = Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 +
                  4 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by rw [h2, h3, h4]; ring
            _ = _ := by ring
        have hdiv : r ∣ (Polynomial.X ^ 2 : Polynomial (ZMod 2)) := by
          have hsub := dvd_sub ⟨s, hs⟩ (dvd_mul_right r (Polynomial.X ^ 3 + Polynomial.X ^ 2 +
            Polynomial.X + 1))
          rwa [hid, add_sub_cancel_left] at hsub
        rcases hdiv with ⟨t, ht⟩
        have ht_ne : t ≠ 0 := fun h0 =>
          pow_ne_zero 2 Polynomial.X_ne_zero (by rw [ht, h0, mul_zero])
        have ht_deg : t.natDegree = 0 := by
          have hd := congrArg Polynomial.natDegree ht
          rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_mul hr0 ht_ne, hdeg2] at hd; omega
        have htC := Polynomial.eq_C_of_natDegree_eq_zero ht_deg
        rw [htC, hz2_one (t.coeff 0) fun h0 => ht_ne (by rw [htC, h0, map_zero]),
          map_one, mul_one, hr_eq] at ht
        have := congrArg (Polynomial.eval (0 : ZMod 2)) ht; simp at this
    rw [irreducible_iff]
    refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro p q hpq
    have hp0 : p ≠ 0 := fun h0 => hf2_ne (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 => hf2_ne (by rw [hpq, h0, mul_zero])
    have hsum : p.natDegree + q.natDegree = 5 := by
      have hd := congrArg Polynomial.natDegree hpq
      rw [hf2_deg, Polynomial.natDegree_mul hp0 hq0] at hd; exact hd.symm
    by_cases hp_deg0 : p.natDegree = 0
    · exact Or.inl (hdeg0_unit p hp0 hp_deg0)
    · have hp12 := hno_deg12 p ⟨q, hpq⟩
      have hq12 := hno_deg12 q ⟨p, by rw [hpq, mul_comm]⟩
      exact Or.inr (hdeg0_unit q hq0 (by omega))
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
    intro u v; set Nu : ℤ := (rkummerInfNorm45 u : ℤ); set Nv : ℤ := (rkummerInfNorm45 v : ℤ)
    set B : ℤ := Nu ^ 2 * Nv ^ 2; have hB_nn : 0 ≤ B := by positivity
    have hnorm : ∀ (w : Fin 4 → ℤ) (i : Fin 4), |w i| ≤ (rkummerInfNorm45 w : ℤ) := fun w i => by
      rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr (by
        match i with | 0 | 1 | 2 | 3 => simp only [rkummerInfNorm45]; omega)
    have hD : ∀ a b : Fin 4, |rkummerDiagPair45 u v a b| ≤ B := fun a b =>
      calc |rkummerDiagPair45 u v a b| = |u a| * |u b| * (|v a| * |v b|) := by
            simp only [rkummerDiagPair45, abs_mul]
        _ ≤ Nu * Nu * (Nv * Nv) := by gcongr <;> exact hnorm _ _
        _ = B := by dsimp only [B]; ring
    have hS : ∀ a b c d : Fin 4, |rkummerSymPair45 u v a b c d| ≤ 2 * B := fun a b c d =>
      calc |rkummerSymPair45 u v a b c d|
          ≤ |u a * u b * (v c * v d)| + |u c * u d * (v a * v b)| := abs_add_le _ _
        _ = |u a| * |u b| * (|v c| * |v d|) + |u c| * |u d| * (|v a| * |v b|) := by
            simp only [abs_mul]
        _ ≤ Nu * Nu * (Nv * Nv) + Nu * Nu * (Nv * Nv) := by gcongr <;> exact hnorm _ _
        _ = 2 * B := by dsimp only [B]; ring
    let evalD := List.foldr (fun (p : ℤ × Fin 4 × Fin 4) acc =>
      p.1 * rkummerDiagPair45 u v p.2.1 p.2.2 + acc) 0
    let evalS := List.foldr (fun (p : ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4) acc =>
      p.1 * rkummerSymPair45 u v p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 + acc) 0
    let l1D (L : List (ℤ × Fin 4 × Fin 4)) : ℕ := (L.map (·.1.natAbs)).sum
    let l1S (L : List (ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4)) : ℕ := (L.map (·.1.natAbs)).sum
    have hD_list : ∀ L, |evalD L| ≤ (l1D L : ℤ) * B := fun L => by
      induction L with
      | nil => simp [evalD, l1D]
      | cons p ps ih =>
        simp only [evalD, l1D, List.foldr_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        calc _ ≤ |p.1 * rkummerDiagPair45 u v p.2.1 p.2.2| + |evalD ps| := abs_add_le _ _
          _ = (p.1.natAbs : ℤ) * |rkummerDiagPair45 u v p.2.1 p.2.2| + |evalD ps| := by
              rw [abs_mul, Int.abs_eq_natAbs]
          _ ≤ (p.1.natAbs : ℤ) * B + (l1D ps : ℤ) * B := by gcongr; exact hD ..
          _ = _ := by ring
    have hS_list : ∀ L, |evalS L| ≤ (2 * l1S L : ℤ) * B := fun L => by
      induction L with
      | nil => simp [evalS, l1S]
      | cons p ps ih =>
        simp only [evalS, l1S, List.foldr_cons, List.map_cons, List.sum_cons, Nat.cast_add]
        calc _ ≤ |p.1 * rkummerSymPair45 u v p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2| + |evalS ps| :=
              abs_add_le _ _
          _ = (p.1.natAbs : ℤ) * |rkummerSymPair45 u v p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2| +
              |evalS ps| := by rw [abs_mul, Int.abs_eq_natAbs]
          _ ≤ (p.1.natAbs : ℤ) * (2 * B) + 2 * (l1S ps : ℤ) * B := by gcongr; exact hS ..
          _ = _ := by ring
    have hBL : ∀ (val : ℤ) (C : ℕ) LD LS,
        val = evalD LD + evalS LS → l1D LD + 2 * l1S LS ≤ C → |val| ≤ (C : ℤ) * B :=
      fun val C LD LS heq hsum =>
        calc |val| ≤ |evalD LD| + |evalS LS| := heq ▸ abs_add_le _ _
          _ ≤ (l1D LD : ℤ) * B + (2 * l1S LS : ℤ) * B := add_le_add (hD_list LD) (hS_list LS)
          _ = ((l1D LD + 2 * l1S LS : ℕ) : ℤ) * B := by push_cast; ring
          _ ≤ (C : ℤ) * B := by gcongr
    have h11 : |rkummerB11_45 u v| ≤ 9788 * B := hBL _ 9788 [(-2, 0, 3), (-2, 1, 2)]
      [(1, 0, 0, 3, 3), (-2, 0, 1, 2, 3), (2, 0, 2, 1, 3), (1, 1, 1, 2, 2)]
      (by dsimp only [rkummerB11_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    have h12 : |rkummerB12_45 u v| ≤ 9788 * B := hBL _ 9788 [(-20, 0, 1)]
      [(10, 0, 0, 1, 1), (8, 0, 0, 1, 2), (-5, 0, 0, 2, 3), (-8, 0, 1, 0, 2), (-5, 0, 1, 2, 2),
       (1, 0, 1, 3, 3), (5, 0, 2, 0, 3), (5, 0, 2, 1, 2), (-2, 0, 2, 2, 3), (-1, 0, 3, 1, 3),
       (2, 0, 3, 2, 2), (1, 1, 1, 2, 3), (-1, 1, 2, 1, 3)]
      (by dsimp only [rkummerB12_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    have h13 : |rkummerB13_45 u v| ≤ 9788 * B := hBL _ 9788
      [(-16, 0, 0), (-25, 0, 2), (-1, 1, 3), (-1, 2, 2)]
      [(-50, 0, 0, 0, 1), (-20, 0, 0, 0, 2), (10, 0, 0, 0, 3), (-10, 0, 0, 1, 2), (-4, 0, 0, 2, 2),
       (4, 0, 1, 0, 3), (10, 0, 1, 1, 1), (4, 0, 1, 1, 2), (4, 0, 2, 1, 1), (-5, 0, 2, 1, 3),
       (-5, 0, 2, 2, 2), (1, 0, 2, 3, 3), (1, 0, 3, 2, 3), (1, 1, 2, 2, 3)]
      (by dsimp only [rkummerB13_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    have h14 : |rkummerB14_45 u v| ≤ 940 * B := hBL _ 940
      [(250, 0, 0), (100, 0, 1), (20, 0, 2), (10, 1, 1)]
      [(32, 0, 0, 0, 1), (100, 0, 0, 0, 2), (-20, 0, 0, 0, 3), (-10, 0, 0, 1, 3), (10, 0, 0, 2, 2),
       (20, 0, 1, 0, 2), (-30, 0, 1, 0, 3), (-10, 0, 1, 1, 2), (-4, 0, 1, 1, 3), (-8, 0, 2, 0, 3),
       (-10, 0, 2, 1, 1), (-8, 0, 2, 1, 2), (5, 0, 2, 2, 3), (1, 0, 3, 3, 3), (4, 1, 1, 1, 2),
       (-5, 1, 2, 2, 2), (-1, 1, 3, 2, 3), (2, 2, 2, 2, 3)]
      (by dsimp only [rkummerB14_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    have h22 : |rkummerB22_45 u v| ≤ 9788 * B := hBL _ 9788 [(32, 0, 0), (32, 0, 2), (2, 2, 2)]
      [(100, 0, 0, 0, 1), (40, 0, 0, 0, 2), (-20, 0, 0, 0, 3), (-20, 0, 0, 1, 2), (-8, 0, 0, 1, 3),
       (17, 0, 0, 2, 2), (40, 0, 1, 0, 2), (-20, 0, 1, 1, 1), (-16, 0, 1, 1, 2), (10, 0, 1, 2, 3),
       (-10, 0, 2, 1, 3), (10, 0, 2, 2, 2), (10, 0, 3, 1, 2), (-4, 0, 3, 2, 3), (1, 1, 1, 3, 3),
       (-2, 1, 3, 2, 2)]
      (by dsimp only [rkummerB22_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    have h23 : |rkummerB23_45 u v| ≤ 9788 * B := hBL _ 9788 [(100, 0, 1), (-20, 0, 2)]
      [(-50, 0, 0, 1, 1), (-20, 0, 0, 1, 2), (10, 0, 0, 1, 3), (10, 0, 0, 2, 2), (8, 0, 0, 2, 3),
       (20, 0, 1, 0, 2), (-10, 0, 1, 0, 3), (10, 0, 1, 1, 2), (-4, 0, 1, 1, 3), (8, 0, 1, 2, 2),
       (-8, 0, 2, 0, 3), (-10, 0, 2, 1, 1), (-8, 0, 2, 1, 2), (5, 0, 2, 2, 3), (4, 0, 3, 1, 1),
       (-5, 0, 3, 2, 2), (1, 1, 2, 3, 3), (-1, 1, 3, 2, 3)]
      (by dsimp only [rkummerB23_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    have h24 : |rkummerB24_45 u v| ≤ 2337 * B := hBL _ 2337
      [(280, 0, 0), (32, 0, 1), (35, 0, 2), (8, 0, 3), (8, 1, 2), (-5, 1, 3), (5, 2, 2), (2, 2, 3)]
      [(330, 0, 0, 0, 1), (64, 0, 0, 0, 2), (-100, 0, 0, 0, 3), (-20, 0, 0, 1, 3),
       (20, 0, 0, 2, 2), (200, 0, 1, 0, 2), (-20, 0, 1, 0, 3), (-50, 0, 1, 1, 1),
       (-20, 0, 1, 1, 2), (20, 0, 1, 2, 2), (8, 0, 1, 2, 3), (-20, 0, 2, 0, 3), (20, 0, 2, 1, 2),
       (-25, 0, 2, 1, 3), (16, 0, 2, 2, 2), (10, 0, 3, 1, 1), (8, 0, 3, 1, 2), (-5, 0, 3, 2, 3),
       (10, 1, 1, 1, 2), (4, 1, 1, 1, 3), (-5, 1, 2, 2, 3), (-5, 1, 3, 2, 2), (1, 1, 3, 3, 3)]
      (by dsimp only [rkummerB24_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    have h33 : |rkummerB33_45 u v| ≤ 9788 * B := hBL _ 9788 [(-32, 0, 1), (-2, 2, 3)]
      [(16, 0, 0, 1, 1), (100, 0, 0, 1, 2), (-20, 0, 0, 2, 3), (-100, 0, 1, 0, 2),
       (20, 0, 1, 1, 3), (-20, 0, 1, 2, 2), (20, 0, 2, 0, 3), (20, 0, 2, 1, 2), (8, 0, 2, 1, 3),
       (-20, 0, 3, 1, 1), (-8, 0, 3, 1, 2), (1, 2, 2, 3, 3)]
      (by dsimp only [rkummerB33_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    have h34 : |rkummerB34_45 u v| ≤ 3080 * B := hBL _ 3080
      [(-400, 0, 0), (-80, 0, 1), (-200, 0, 2), (-30, 0, 3), (10, 1, 2)]
      [(-280, 0, 0, 0, 1), (-330, 0, 0, 0, 2), (32, 0, 0, 0, 3), (50, 0, 0, 1, 3),
       (-50, 0, 0, 2, 2), (-32, 0, 1, 0, 2), (100, 0, 1, 0, 3), (16, 0, 1, 1, 1),
       (100, 0, 1, 1, 2), (-20, 0, 1, 2, 3), (20, 0, 2, 0, 3), (50, 0, 2, 1, 1), (20, 0, 2, 1, 2),
       (-20, 0, 2, 2, 2), (-8, 0, 2, 2, 3), (-10, 0, 3, 1, 2), (-4, 0, 3, 1, 3),
       (-10, 1, 1, 1, 3), (10, 1, 1, 2, 2), (-4, 1, 2, 1, 3), (8, 1, 2, 2, 2), (-5, 2, 2, 2, 3),
       (1, 2, 3, 3, 3)]
      (by dsimp only [rkummerB34_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    have h44 : |rkummerB44_45 u v| ≤ 9788 * B := hBL _ 9788
      [(2272, 0, 0), (560, 0, 1), (128, 0, 2), (40, 0, 3), (16, 1, 1), (40, 1, 2),
       (17, 2, 2), (10, 2, 3), (1, 3, 3)]
      [(800, 0, 0, 0, 1), (560, 0, 0, 0, 2), (-500, 0, 0, 0, 3), (-32, 0, 0, 1, 3),
       (32, 0, 0, 2, 2), (660, 0, 1, 0, 2), (-64, 0, 1, 0, 3), (-100, 0, 1, 1, 3),
       (100, 0, 1, 2, 2), (-200, 0, 2, 0, 3), (-40, 0, 2, 1, 3), (40, 0, 2, 2, 2),
       (20, 0, 3, 1, 3), (-20, 0, 3, 2, 2), (100, 1, 1, 1, 2), (-20, 1, 1, 2, 3),
       (-20, 1, 2, 1, 3), (-20, 1, 2, 2, 2), (-16, 1, 2, 2, 3), (-8, 1, 3, 2, 2)]
      (by dsimp only [rkummerB44_45, evalD, evalS, List.foldr_cons, List.foldr_nil]; ring)
      (by decide)
    refine ⟨h14, h24, h34, h44, fun i j => ?_⟩
    match i, j with
    | 0, 0 => exact h11 | 0, 1 | 1, 0 => exact h12 | 0, 2 | 2, 0 => exact h13
    | 0, 3 | 3, 0 => exact le_trans h14 (by nlinarith only [hB_nn])
    | 1, 1 => exact h22 | 1, 2 | 2, 1 => exact h23
    | 1, 3 | 3, 1 => exact le_trans h24 (by nlinarith only [hB_nn])
    | 2, 2 => exact h33
    | 2, 3 | 3, 2 => exact le_trans h34 (by nlinarith only [hB_nn])
    | 3, 3 => exact h44
  have hinf_pos : ∀ k : Fin 4 → ℤ, IsPrimTuple45 k → 1 ≤ rkummerInfNorm45 k := by
    intro k hk; by_contra hlt; have h0 : rkummerInfNorm45 k = 0 := by omega
    have hk0 : (k 0).natAbs = 0 ∧ (k 1).natAbs = 0 ∧ (k 2).natAbs = 0 ∧ (k 3).natAbs = 0 := by
      simp only [rkummerInfNorm45] at h0; omega
    simp only [IsPrimTuple45, rkummerGcd45, hk0.1, hk0.2.1, hk0.2.2.1, hk0.2.2.2,
      Nat.gcd_zero_left] at hk
    exact absurd hk (by decide)
  refine ⟨κ, hκ_prim, hκ_quartic, hκ_zero, hκ_fiber, hκ_double, hκ_basis, hκ_pair, ?_, ?_⟩
  · have hpow2 : ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ n)) → ∃ a, n = 2 ^ a := by
      intro n; induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn hno; by_cases hn1 : n = 1
        · exact ⟨0, by rw [hn1, pow_zero]⟩
        · have h2dvd : 2 ∣ n := by
            have := Nat.minFac_dvd n
            rwa [by_contra fun hne => hno _ (Nat.minFac_prime hn1) hne this] at this
          rcases ih (n / 2) (Nat.div_lt_self hn (by norm_num))
            (Nat.div_pos (Nat.le_of_dvd hn h2dvd) (by norm_num))
            (fun p hp hne hd => hno p hp hne (dvd_trans hd (Nat.div_dvd_of_dvd h2dvd))) with ⟨a, ha⟩
          exact ⟨a + 1, by rw [pow_succ', ← ha, Nat.mul_div_cancel' h2dvd]⟩
    intro D
    set k := κ D; set d := rkummerDelta45 k; set g := rkummerGcd45 d
    set Nk := rkummerInfNorm45 k; set N2 := rkummerInfNorm45 (κ ((2 : ℕ) • D))
    have hNk_pos : 1 ≤ Nk := hinf_pos k (hκ_prim D)
    have hN2_pos : 1 ≤ N2 := hinf_pos _ (hκ_prim _)
    have hquarticR : rkummerQuarticR45 (fun i => (k i : ℝ)) = 0 := by
      have : rkummerQuarticR45 (fun i => (k i : ℝ)) = ((rkummerQuartic45 k : ℤ) : ℝ) := by
        simp only [rkummerQuarticR45, rkummerQuartic45]; push_cast; rfl
      rw [this, hκ_quartic D, Int.cast_zero]
    have harch := j45_kummer_archimedean_lower_bound (fun i => (k i : ℝ)) hquarticR
    have hca : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hmax_k : max (max |(k 0 : ℝ)| |(k 1 : ℝ)|) (max |(k 2 : ℝ)| |(k 3 : ℝ)|) = (Nk : ℝ) := by
      simp only [Nk, rkummerInfNorm45, hca, Nat.cast_max]
    have hmax_d : max (max |rkummerDelta1R45 (fun i => (k i : ℝ))|
          |rkummerDelta2R45 (fun i => (k i : ℝ))|)
        (max |rkummerDelta3R45 (fun i => (k i : ℝ))| |rkummerDelta4R45 (fun i => (k i : ℝ))|) =
        (rkummerInfNorm45 d : ℝ) := by
      have h1 : rkummerDelta1R45 (fun t => (k t : ℝ)) = (d 0 : ℝ) := by
        change rkummerDelta1R45 _ = (rkummerDelta1_45 k : ℝ)
        dsimp only [rkummerDelta1R45, rkummerDelta1_45]; push_cast; rfl
      have h2 : rkummerDelta2R45 (fun t => (k t : ℝ)) = (d 1 : ℝ) := by
        change rkummerDelta2R45 _ = (rkummerDelta2_45 k : ℝ)
        dsimp only [rkummerDelta2R45, rkummerDelta2_45]; push_cast; rfl
      have h3 : rkummerDelta3R45 (fun t => (k t : ℝ)) = (d 2 : ℝ) := by
        change rkummerDelta3R45 _ = (rkummerDelta3_45 k : ℝ)
        dsimp only [rkummerDelta3R45, rkummerDelta3_45]; push_cast; rfl
      have h4 : rkummerDelta4R45 (fun t => (k t : ℝ)) = (d 3 : ℝ) := by
        change rkummerDelta4R45 _ = (rkummerDelta4_45 k : ℝ)
        dsimp only [rkummerDelta4R45, rkummerDelta4_45]; push_cast; rfl
      simp only [h1, h2, h3, h4, rkummerInfNorm45, hca, Nat.cast_max]
    rw [hmax_k, hmax_d] at harch
    have hNd_pos : 1 ≤ rkummerInfNorm45 d := by
      have h1 : (1 : ℝ) ≤ (Nk : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hNk_pos)
      have hgt : (0 : ℝ) < (rkummerInfNorm45 d : ℝ) := by linarith only [harch, h1]
      have : 0 < rkummerInfNorm45 d := by exact_mod_cast hgt
      omega
    have hg_pos : 1 ≤ g := by
      by_contra hlt; have hg0 : g = 0 := by omega
      simp only [g, rkummerGcd45] at hg0
      have h12 := Nat.eq_zero_of_gcd_eq_zero_left hg0
      have h34 := Nat.eq_zero_of_gcd_eq_zero_right hg0
      simp only [rkummerInfNorm45, Nat.eq_zero_of_gcd_eq_zero_left h12,
        Nat.eq_zero_of_gcd_eq_zero_right h12, Nat.eq_zero_of_gcd_eq_zero_left h34,
        Nat.eq_zero_of_gcd_eq_zero_right h34, max_self] at hNd_pos; omega
    have hs7 := j45_kummer_gcd_divides_16_away_from_29_1009 k (hκ_prim D) (hκ_quartic D)
    have hs8 := j45_kummer_bad_primes_29_1009 _ _ (Classical.choose_spec (h_mum.2.2.2 D).exists).1
    have hg_le16 : g ≤ 16 := by
      rcases hpow2 g hg_pos fun p hp hne2 => by
        by_cases h29 : p = 29
        · exact h29 ▸ hs8.1
        · by_cases h1009 : p = 1009
          · exact h1009 ▸ hs8.2
          · exact hs7.2 p hp hne2 h29 h1009 with ⟨a, ha⟩
      have ha4 : a ≤ 4 := by
        by_contra hgt
        exact hs7.1 (show 32 ∣ g by
          rw [ha, show (32 : ℕ) = 2 ^ 5 by norm_num]; exact Nat.pow_dvd_pow 2 (by omega))
      calc g = 2 ^ a := ha
        _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) ha4
    have hmul_N2 : g * N2 = rkummerInfNorm45 d := by
      have hN2_eq : N2 = rkummerInfNorm45 (rkummerPrimDouble45 k) := by
        rcases hκ_double D with h | h <;> dsimp only [N2, κ] <;> rw [h]
        simp only [rkummerInfNorm45, Pi.neg_apply, Int.natAbs_neg]; rfl
      have hg_mul : ∀ i : Fin 4, g * (d i / (g : ℤ)).natAbs = (d i).natAbs := fun i => by
        have hdvd : (g : ℤ) ∣ d i := Int.ofNat_dvd_left.mpr (by
          fin_cases i
          · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
          · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
          · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        rw [show g * (d i / (g : ℤ)).natAbs = ((g : ℤ) * (d i / (g : ℤ))).natAbs by
          rw [Int.natAbs_mul, Int.natAbs_natCast], Int.mul_ediv_cancel' hdvd]
      rw [hN2_eq, show rkummerPrimDouble45 k = fun i => d i / (g : ℤ) by
        simp only [rkummerPrimDouble45, d, g, show g ≠ 0 by omega, ↓reduceIte]]
      dsimp only [rkummerInfNorm45]
      rw [← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left,
        hg_mul 0, hg_mul 1, hg_mul 2, hg_mul 3]
    have hNkR : (0 : ℝ) < Nk := by exact_mod_cast hNk_pos
    have hN2R : (0 : ℝ) < N2 := by exact_mod_cast hN2_pos
    constructor
    · have hle : (Nk : ℝ) ^ 4 ≤ 96 * N2 := by
        have hgR : (g : ℝ) ≤ 16 := by exact_mod_cast hg_le16
        have hNd : (rkummerInfNorm45 d : ℝ) = (g : ℝ) * N2 := by exact_mod_cast hmul_N2.symm
        nlinarith only [harch, hgR, hNd, hN2R]
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_pow, Real.log_mul (by norm_num) hN2R.ne'] at hlog
      simp only [Nat.cast_ofNat] at hlog
      change 4 * Real.log (Nk : ℝ) - Real.log 96 ≤ Real.log (N2 : ℝ); linarith only [hlog]
    · have hNd_le : rkummerInfNorm45 d ≤ 9788 * Nk ^ 4 := by
        rcases hbound_gen k k with ⟨h14, h24, h34, h44, _⟩
        have hNx : (0 : ℤ) ≤ (Nk : ℤ) ^ 4 := by positivity
        have hp4 : (Nk : ℤ) ^ 2 * (Nk : ℤ) ^ 2 = (Nk : ℤ) ^ 4 := by ring
        rw [hp4] at h14 h24 h34 h44
        have hd_rel : d 0 = 2 * rkummerB14_45 k k ∧
            d 1 = 2 * rkummerB24_45 k k + 10 * rkummerQuartic45 k ∧
            d 2 = 2 * rkummerB34_45 k k ∧ d 3 = rkummerB44_45 k k := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · change rkummerDelta1_45 k = _
            dsimp only [rkummerDelta1_45, rkummerB14_45, rkummerSymPair45, rkummerDiagPair45]; ring
          · change rkummerDelta2_45 k = _
            dsimp only [rkummerDelta2_45, rkummerB24_45, rkummerQuartic45,
              rkummerSymPair45, rkummerDiagPair45]; ring
          · change rkummerDelta3_45 k = _
            dsimp only [rkummerDelta3_45, rkummerB34_45, rkummerSymPair45, rkummerDiagPair45]; ring
          · change rkummerDelta4_45 k = _
            dsimp only [rkummerDelta4_45, rkummerB44_45, rkummerSymPair45, rkummerDiagPair45]; ring
        have hof : ∀ t : ℤ, |t| ≤ 9788 * (Nk : ℤ) ^ 4 → t.natAbs ≤ 9788 * Nk ^ 4 := fun t ht =>
          Int.ofNat_le.mp (by rw [← Int.abs_eq_natAbs]; exact_mod_cast ht)
        have h0 := hof (d 0) (by
          rw [hd_rel.1, abs_mul, abs_of_pos (by norm_num)]; linarith only [h14, hNx])
        have h1 := hof (d 1) (by rw [hd_rel.2.1, hκ_quartic D, mul_zero, add_zero, abs_mul,
          abs_of_pos (by norm_num)]; linarith only [h24, hNx])
        have h2 := hof (d 2) (by
          rw [hd_rel.2.2.1, abs_mul, abs_of_pos (by norm_num)]; linarith only [h34, hNx])
        have h3 := hof (d 3) (hd_rel.2.2.2 ▸ h44)
        simp only [rkummerInfNorm45]; omega
      have hle : (N2 : ℝ) ≤ 9788 * (Nk : ℝ) ^ 4 := by
        exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_left N2 hg_pos) hmul_N2.le) hNd_le
      have hlog := Real.log_le_log hN2R hle
      rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hNkR.ne'), Real.log_pow] at hlog
      simp only [Nat.cast_ofNat] at hlog
      change Real.log (N2 : ℝ) ≤ 4 * Real.log (Nk : ℝ) + Real.log 9788; linarith only [hlog]
  · intro D₁ D₂
    set x := κ D₁; set y := κ D₂; set z := κ (D₁ + D₂); set w := κ (D₁ - D₂)
    set Nx := rkummerInfNorm45 x; set Ny := rkummerInfNorm45 y
    set Nz := rkummerInfNorm45 z; set Nw := rkummerInfNorm45 w
    have hlam : ∃ lam : ℚ, ∀ i j : Fin 4,
        (z i : ℚ) * (w j : ℚ) + (z j : ℚ) * (w i : ℚ) =
          2 * lam * ((rkummerBiquad45 i j x y : ℤ) : ℚ) := by
      have hSym_c : ∀ a b c d : Fin 4,
          rkummerSymPair45 (fun t => (x t : ℚ)) (fun t => (y t : ℚ)) a b c d =
            ((rkummerSymPair45 x y a b c d : ℤ) : ℚ) := fun _ _ _ _ => by
        simp only [rkummerSymPair45]; push_cast; rfl
      have hDiag_c : ∀ a b : Fin 4,
          rkummerDiagPair45 (fun t => (x t : ℚ)) (fun t => (y t : ℚ)) a b =
            ((rkummerDiagPair45 x y a b : ℤ) : ℚ) := fun _ _ => by
        simp only [rkummerDiagPair45]; push_cast; rfl
      have hcast : ∀ i j : Fin 4, rkummerBiquad45 i j (fun t => (x t : ℚ)) (fun t => (y t : ℚ)) =
          ((rkummerBiquad45 i j x y : ℤ) : ℚ) := fun i j => by
        fin_cases i <;> fin_cases j <;>
          dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
            rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45,
            rkummerB44_45] <;> simp only [hSym_c, hDiag_c] <;> push_cast <;> rfl
      have hwrap : (∃ lam : ℚ, ∀ i j : Fin 4,
            (z i : ℚ) * (w j : ℚ) + (z j : ℚ) * (w i : ℚ) =
              2 * lam * rkummerBiquad45 i j (fun t => (x t : ℚ)) (fun t => (y t : ℚ))) →
          ∃ lam : ℚ, ∀ i j : Fin 4, (z i : ℚ) * (w j : ℚ) + (z j : ℚ) * (w i : ℚ) =
            2 * lam * ((rkummerBiquad45 i j x y : ℤ) : ℚ) :=
        fun ⟨lam, h⟩ => ⟨lam, fun i j => by rw [← hcast i j]; exact h i j⟩
      by_cases hc : (j45MumfordPair45 h_mum D₁).1.natDegree ≤ 1 ∨
          (j45MumfordPair45 h_mum D₂).1.natDegree ≤ 1 ∨ D₁ = D₂ ∨ D₁ = -D₂
      · exact hwrap (j45_kummer_biquadratic_deg_le_one h_mum hirred hκ_quartic hκ_zero hκ_neg
          hκ_double D₁ D₂ hc)
      · rcases not_or.mp hc with ⟨hc1, hc⟩; rcases not_or.mp hc with ⟨hc2, hc⟩
        rcases not_or.mp hc with ⟨hne1, hne2⟩
        have hd1 : (j45MumfordPair45 h_mum D₁).1.natDegree = 2 := by
          have : (j45MumfordPair45 h_mum D₁).1.natDegree ≤ 2 :=
            (Classical.choose_spec (h_mum.2.2.2 D₁).exists).1.2.1
          omega
        have hd2 : (j45MumfordPair45 h_mum D₂).1.natDegree = 2 := by
          have : (j45MumfordPair45 h_mum D₂).1.natDegree ≤ 2 :=
            (Classical.choose_spec (h_mum.2.2.2 D₂).exists).1.2.1
          omega
        by_cases hcop : IsCoprime (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₂).1
        · exact hwrap (j45_kummer_biquadratic_coprime_deg2 h_mum D₁ D₂ hd1 hd2 hcop)
        · exact hwrap (j45_kummer_biquadratic_shared_root_deg2 h_mum hirred hκ_quartic hκ_neg
            hκ_double D₁ D₂ hd1 hd2 hcop hne1 hne2)
    rcases hlam with ⟨lam, hlam_eq⟩
    have hlam_abs : |lam| ≤ 1 := by
      by_cases h0 : lam = 0
      · rw [h0, abs_zero]; norm_num
      · set r := lam.num.natAbs; set s := lam.den
        have hs_pos : 0 < s := Rat.den_pos lam
        have hr_eq1 : r = 1 := by
          by_contra hr_ne1; set p := r.minFac
          have hp_pr : p.Prime := Nat.minFac_prime hr_ne1
          have hp_ndvd_s : ¬ (p ∣ s) := fun hd =>
            hp_pr.not_dvd_one (lam.reduced ▸ Nat.dvd_gcd (Nat.minFac_dvd r) hd)
          have hdiv_of : ∀ a b : ℤ, (a : ℚ) = lam * (b : ℚ) → (p : ℤ) ∣ a := fun a b hq => by
            have hq2 : (s : ℚ) * (a : ℚ) = (lam.num : ℚ) * (b : ℚ) := by
              rw [hq, ← Rat.mul_den_eq_num lam]; ring
            have hz : (s : ℤ) * a = lam.num * b := by exact_mod_cast hq2
            have h1 : p ∣ s * a.natAbs := by
              have : (p : ℤ) ∣ (s : ℤ) * a := hz ▸ dvd_mul_of_dvd_left
                (Int.ofNat_dvd_left.mpr (Nat.minFac_dvd r)) b
              simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp this
            exact Int.ofNat_dvd_left.mpr ((hp_pr.dvd_mul.mp h1).resolve_left hp_ndvd_s)
          have hprod : ∀ i j : Fin 4, p ∣ (z i).natAbs ∨ p ∣ (w j).natAbs := fun i j => by
            have hdi := hdiv_of (z i * w i) (rkummerBiquad45 i i x y)
              (by push_cast; linarith only [hlam_eq i i])
            have hsum := hdiv_of (z i * w j + z j * w i) (2 * rkummerBiquad45 i j x y)
              (by push_cast; linarith only [hlam_eq i j])
            have hsq : (p : ℤ) ∣ (z i * w j) ^ 2 := by
              rw [show (z i * w j) ^ 2 = (z i * w j + z j * w i) * (z i * w j) -
                (z i * w i) * (z j * w j) by ring]
              exact dvd_sub (dvd_mul_of_dvd_left hsum _) (dvd_mul_of_dvd_left hdi _)
            exact hp_pr.dvd_mul.mp (hp_pr.dvd_of_dvd_pow (by
              simpa [Int.natAbs_pow, Int.natAbs_mul] using Int.ofNat_dvd_left.mp hsq))
          have hg_dvd : ∀ v : Fin 4 → ℤ, (∀ i, p ∣ (v i).natAbs) → IsPrimTuple45 v → False :=
            fun v hv hpv => hp_pr.not_dvd_one (hpv ▸ Nat.dvd_gcd (Nat.dvd_gcd (hv 0) (hv 1))
              (Nat.dvd_gcd (hv 2) (hv 3)))
          exact hg_dvd z (fun i => by_contra fun hi => hg_dvd w (fun j =>
            (hprod i j).resolve_left hi) (hκ_prim (D₁ - D₂))) (hκ_prim (D₁ + D₂))
        rw [← Rat.num_div_den lam, abs_div, show |(lam.num : ℚ)| = (r : ℚ) by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast], hr_eq1, Nat.cast_one,
          abs_of_pos (by exact_mod_cast hs_pos : (0 : ℚ) < s)]
        exact div_le_one_of_le₀ (by exact_mod_cast hs_pos) (by positivity)
    set M : ℝ := 9788 * (Nx : ℝ) ^ 2 * (Ny : ℝ) ^ 2
    have hM_nn : 0 ≤ M := by positivity
    have hlamR : |(lam : ℝ)| ≤ 1 := by exact_mod_cast hlam_abs
    have hB_real : ∀ i j : Fin 4, |((rkummerBiquad45 i j x y : ℤ) : ℝ)| ≤ M := fun i j => by
      have hb : ((|rkummerBiquad45 i j x y| : ℤ) : ℝ) ≤
          ((9788 * ((Nx : ℤ) ^ 2 * (Ny : ℤ) ^ 2) : ℤ) : ℝ) :=
        Int.cast_le.mpr ((hbound_gen x y).2.2.2.2 i j)
      rw [Int.cast_abs] at hb; push_cast at hb; simpa only [M, mul_assoc] using hb
    have hzw : ∀ i j : Fin 4, |(z i : ℝ) * (w j : ℝ)| ≤ 3 * M := fun i j => by
      set t : ℝ := (z i : ℝ) * (w j : ℝ)
      have hsumR : (z i : ℝ) * (w j : ℝ) + (z j : ℝ) * (w i : ℝ) =
          2 * (lam : ℝ) * ((rkummerBiquad45 i j x y : ℤ) : ℝ) := by exact_mod_cast hlam_eq i j
      have hdiag : ∀ k : Fin 4, (z k : ℝ) * (w k : ℝ) =
          (lam : ℝ) * ((rkummerBiquad45 k k x y : ℤ) : ℝ) := fun k => by
        have hq : (z k : ℚ) * (w k : ℚ) = lam * ((rkummerBiquad45 k k x y : ℤ) : ℚ) := by
          linarith only [hlam_eq k k]
        exact_mod_cast hq
      have htsq : |t| ^ 2 ≤ 2 * M * |t| + M ^ 2 :=
        calc |t| ^ 2 = |t ^ 2| := by rw [sq_abs, abs_of_nonneg (sq_nonneg t)]
          _ = |2 * (lam : ℝ) * ((rkummerBiquad45 i j x y : ℤ) : ℝ) * t -
              ((lam : ℝ) * ((rkummerBiquad45 i i x y : ℤ) : ℝ)) *
                ((lam : ℝ) * ((rkummerBiquad45 j j x y : ℤ) : ℝ))| := by
              rw [show t ^ 2 = ((z i : ℝ) * (w j : ℝ) + (z j : ℝ) * (w i : ℝ)) * t -
                ((z i : ℝ) * (w i : ℝ)) * ((z j : ℝ) * (w j : ℝ)) by dsimp only [t]; ring,
                hsumR, hdiag i, hdiag j]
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
      have hle0 : (|t| - 3 * M) * (|t| + M) ≤ -2 * M ^ 2 := by nlinarith only [htsq]
      nlinarith only [hle0, hM_nn, abs_nonneg t]
    have hinf_att : ∀ v : Fin 4 → ℤ, ∃ i : Fin 4, |(v i : ℝ)| = (rkummerInfNorm45 v : ℝ) := by
      intro v; obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin 4 => (v i).natAbs) ⟨0, Finset.mem_univ 0⟩
      refine ⟨i, ?_⟩
      have h0 := hi 0 (Finset.mem_univ _); have h1 := hi 1 (Finset.mem_univ _)
      have h2 := hi 2 (Finset.mem_univ _); have h3 := hi 3 (Finset.mem_univ _)
      have heq : (v i).natAbs = rkummerInfNorm45 v := by
        match i with | 0 | 1 | 2 | 3 => simp only [rkummerInfNorm45]; omega
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, heq]
    obtain ⟨iz, hiz⟩ := hinf_att z; obtain ⟨jw, hjw⟩ := hinf_att w
    have hNzNw : (Nz : ℝ) * (Nw : ℝ) ≤ 29364 * (Nx : ℝ) ^ 2 * (Ny : ℝ) ^ 2 :=
      calc (Nz : ℝ) * (Nw : ℝ) = |(z iz : ℝ) * (w jw : ℝ)| := by rw [← hiz, ← hjw, abs_mul]
        _ ≤ 3 * M := hzw iz jw
        _ = 29364 * (Nx : ℝ) ^ 2 * (Ny : ℝ) ^ 2 := by dsimp only [M]; ring
    have hNxR : (0 : ℝ) < Nx := by exact_mod_cast hinf_pos x (hκ_prim D₁)
    have hNyR : (0 : ℝ) < Ny := by exact_mod_cast hinf_pos y (hκ_prim D₂)
    have hNzR : (0 : ℝ) < Nz := by exact_mod_cast hinf_pos z (hκ_prim (D₁ + D₂))
    have hNwR : (0 : ℝ) < Nw := by exact_mod_cast hinf_pos w (hκ_prim (D₁ - D₂))
    have hlog := Real.log_le_log (mul_pos hNzR hNwR) hNzNw
    rw [Real.log_mul hNzR.ne' hNwR.ne',
      Real.log_mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hNxR.ne')) (pow_ne_zero 2 hNyR.ne'),
      Real.log_mul (by norm_num) (pow_ne_zero 2 hNxR.ne'), Real.log_pow, Real.log_pow] at hlog
    simp only [Nat.cast_ofNat] at hlog
    change Real.log (Nz : ℝ) + Real.log (Nw : ℝ) ≤
      2 * Real.log (Nx : ℝ) + 2 * Real.log (Ny : ℝ) + Real.log 29364
    linarith only [hlog]

end SingmastersConjecture
