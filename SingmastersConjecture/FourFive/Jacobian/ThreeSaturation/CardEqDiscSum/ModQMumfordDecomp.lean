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

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_mod_q_mumford_card_decomp (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (h_mum : J45MumfordRep (ZMod q)) :
    ∃ inst : Fintype (J45 (ZMod q)),
      @Fintype.card (J45 (ZMod q)) inst =
        1 + (∑ u : ZMod q, mumfordN1_45 q u) +
        Fintype.card { t : ZMod q × ZMod q × ZMod q × ZMod q //
          t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
            5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
          t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
            -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 } :=
by
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro hq2
    apply h2
    exact (ZMod.natCast_eq_zero_iff 2 q).mpr (by rw [hq2])
  have hcard_sq : ∀ a : ZMod q,
      Fintype.card { y : ZMod q // y ^ 2 = a } =
        if a = 0 then 1 else if a ^ (q / 2) = 1 then 2 else 0 := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte]
      let e0 : { y : ZMod q // y ^ 2 = 0 } ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨0, by simp⟩
          left_inv := fun ⟨y, hy⟩ => Subtype.ext (eq_zero_of_pow_eq_zero hy).symm
          right_inv := fun () => rfl }
      exact (Fintype.card_congr e0).trans Fintype.card_unique
    · simp only [ha0, ↓reduceIte]
      have hsq_iff : IsSquare a ↔ a ^ (q / 2) = 1 := by
        simpa only [ZMod.card] using FiniteField.isSquare_iff hchar ha0
      by_cases hpow : a ^ (q / 2) = 1
      · simp only [hpow, ↓reduceIte]
        obtain ⟨r, hr⟩ := hsq_iff.mpr hpow
        have hr2 : r ^ 2 = a := by rw [sq, ← hr]
        have hr_ne : r ≠ 0 := fun h0 => ha0 (by rw [← hr2, h0, zero_pow (by norm_num)])
        have hr_neg : r ≠ -r := fun h => mul_ne_zero h2 hr_ne (by linear_combination h)
        let e2 : { y : ZMod q // y ^ 2 = a } ≃ Bool :=
          { toFun := fun y => decide (y.1 = r)
            invFun := fun b => if b then ⟨r, hr2⟩ else ⟨-r, by rw [neg_sq]; exact hr2⟩
            left_inv := by
              rintro ⟨y, hy⟩
              have hfac : (y - r) * (y + r) = 0 := by linear_combination hy - hr2
              rcases mul_eq_zero.mp hfac with h1 | h1
              · have hyr : y = r := sub_eq_zero.mp h1
                subst hyr; simp
              · have hyr : y = -r := eq_neg_of_add_eq_zero_left h1
                subst hyr; simp [hr_neg.symm]
            right_inv := by
              intro b
              cases b
              · simp [hr_neg.symm]
              · simp }
        exact (Fintype.card_congr e2).trans Fintype.card_bool
      · simp only [hpow, ↓reduceIte]
        have hnsq : ¬ IsSquare a := fun h => hpow (hsq_iff.mp h)
        have : IsEmpty { y : ZMod q // y ^ 2 = a } :=
          ⟨fun ⟨y, hy⟩ => hnsq ⟨y, by rw [← sq, hy]⟩⟩
        exact Fintype.card_eq_zero
  let S := nonZeroDivisors (CoordRing45 (ZMod q))
  let mkUnit : ∀ (a b : Polynomial (ZMod q)), a.Monic → a ∣ curvePoly45 (ZMod q) - b ^ 2 →
      (FractionalIdeal S (FractionRing (CoordRing45 (ZMod q))))ˣ := fun a b hm hdvd =>
    Units.mkOfMulEqOne
      (j45MumfordIdeal a b : FractionalIdeal S (FractionRing (CoordRing45 (ZMod q))))
      (FractionalIdeal.spanSingleton S
          (algebraMap (CoordRing45 (ZMod q)) (FractionRing (CoordRing45 (ZMod q))) ⟨a, 0⟩)⁻¹ *
        (j45MumfordIdeal a (-b) : FractionalIdeal S (FractionRing (CoordRing45 (ZMod q)))))
      (by
        have hane : (⟨a, 0⟩ : CoordRing45 (ZMod q)) ≠ 0 :=
          fun h0 => hm.ne_zero (congrArg QuadraticAlgebra.re h0)
        have hamap : algebraMap (CoordRing45 (ZMod q)) (FractionRing (CoordRing45 (ZMod q)))
            ⟨a, 0⟩ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hane
        rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, h_mum.2.2.1 a b hm hdvd,
          FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
          inv_mul_cancel₀ hamap, FractionalIdeal.spanSingleton_one])
  let e1 : J45 (ZMod q) ≃ { p : Polynomial (ZMod q) × Polynomial (ZMod q) // IsReducedMumford45 p.1
      p.2 } :=
    { toFun := fun D =>
        ⟨Classical.choose (h_mum.2.2.2 D).exists,
         (Classical.choose_spec (h_mum.2.2.2 D).exists).1⟩
      invFun := fun ⟨p, hred⟩ =>
        Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 (ZMod q))) (mkUnit p.1 p.2 hred.1
          hred.2.2.2))
      left_inv := fun D => by
        dsimp only
        have hspec := Classical.choose_spec (h_mum.2.2.2 D).exists
        rcases hspec.2 with ⟨U, hU_coe, hD_eq⟩
        have hU_eq : mkUnit (Classical.choose (h_mum.2.2.2 D).exists).1
            (Classical.choose (h_mum.2.2.2 D).exists).2 hspec.1.1 hspec.1.2.2.2 = U := by
          apply Units.ext
          exact hU_coe.symm
        rw [hU_eq, ← hD_eq]
      right_inv := fun ⟨p, hred⟩ => by
        dsimp only
        apply Subtype.ext
        let D :=
            Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 (ZMod q))) (mkUnit p.1 p.2
            hred.1 hred.2.2.2))
        exact (h_mum.2.2.2 D).unique
          (Classical.choose_spec (h_mum.2.2.2 D).exists)
          ⟨hred, ⟨mkUnit p.1 p.2 hred.1 hred.2.2.2, rfl, rfl⟩⟩ }
  have hF_eval : ∀ u : ZMod q, (curvePoly45 (ZMod q)).eval u = evalF45Mod q u := by
    intro u
    simp only [curvePoly45, polyF45, evalF45Mod, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have hdeg0_red : IsReducedMumford45 (1 : Polynomial (ZMod q)) 0 := by
    refine ⟨Polynomial.monic_one, by simp, ?_, one_dvd _⟩
    simp
  have hdeg1_red : ∀ (u y : ZMod q),
      IsReducedMumford45 (Polynomial.X - Polynomial.C u) (Polynomial.C y) ↔
        y ^ 2 = evalF45Mod q u := by
    intro u y
    constructor
    · intro hred
      have hdvd := hred.2.2.2
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, hF_eval] at hdvd
      exact (sub_eq_zero.mp hdvd).symm
    · intro hy
      refine ⟨Polynomial.monic_X_sub_C u, by rw [Polynomial.natDegree_X_sub_C]; norm_num, ?_, ?_⟩
      · rw [Polynomial.degree_X_sub_C]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C, hF_eval, hy, sub_self]
  have hdeg2_poly : ∀ s1 s2 : ZMod q,
      (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2).Monic ∧
      (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2).natDegree = 2 ∧
      (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2).coeff 1 = -s1 ∧
      (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2).coeff 0 = s2 := by
    intro s1 s2
    have hlow : (-Polynomial.C s1 * Polynomial.X + Polynomial.C s2).natDegree < 2 := by
      compute_degree!
    have hsplit : Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2 =
        Polynomial.X ^ 2 + (-Polynomial.C s1 * Polynomial.X + Polynomial.C s2) := by ring
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2).natDegree =
        2 := by
      rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlow), Polynomial.natDegree_X_pow]
    have hmon : (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      simp [Polynomial.coeff_X_pow]
    refine ⟨hmon, hdeg, ?_, ?_⟩
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
  have hdeg2_red : ∀ (s1 s2 b1 b0 : ZMod q),
      IsReducedMumford45
        (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2)
        (Polynomial.C b1 * Polynomial.X + Polynomial.C b0) ↔
      (b1 ^ 2 * s1 + 2 * b1 * b0 =
        5 * s1 ^ 4 - 15 * s1 ^ 2 * s2 - 25 * s1 ^ 2 + 5 * s2 ^ 2 + 25 * s2 + 20 ∧
       b0 ^ 2 - b1 ^ 2 * s2 =
        -5 * s1 ^ 3 * s2 + 10 * s1 * s2 ^ 2 + 25 * s1 * s2 + 25) := by
    intro s1 s2 b1 b0
    set a := Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2
    set b := Polynomial.C b1 * Polynomial.X + Polynomial.C b0
    have ha := hdeg2_poly s1 s2
    have ha_deg : a.degree = (2 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2.1]
    have hlin_lt : ∀ (r1 r0 : ZMod q),
        (Polynomial.C r1 * Polynomial.X + Polynomial.C r0).degree < a.degree := by
      intro r1 r0
      rw [ha_deg, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rcases m with _ | _ | m
      · omega
      · omega
      · simp
    set rem1 : ZMod q :=
      5 * s1 ^ 4 - 15 * s1 ^ 2 * s2 - 25 * s1 ^ 2 + 5 * s2 ^ 2 + 25 * s2 + 20 -
        (b1 ^ 2 * s1 + 2 * b1 * b0)
    set rem0 : ZMod q :=
      -5 * s1 ^ 3 * s2 + 10 * s1 * s2 ^ 2 + 25 * s1 * s2 + 25 -
        (b0 ^ 2 - b1 ^ 2 * s2)
    let Q : Polynomial (ZMod q) :=
      Polynomial.C 5 * Polynomial.X ^ 3 +
      Polynomial.C (5 * s1) * Polynomial.X ^ 2 +
      Polynomial.C (5 * s1 ^ 2 - 5 * s2 - 25) * Polynomial.X +
      Polynomial.C (5 * s1 ^ 3 - 10 * s1 * s2 - 25 * s1 - b1 ^ 2)
    have hdiv_id : curvePoly45 (ZMod q) - b ^ 2 =
        a * Q + (Polynomial.C rem1 * Polynomial.X + Polynomial.C rem0) := by
      simp only [curvePoly45, polyF45, a, b, Q, rem1, rem0, map_add, map_sub, map_mul, map_pow,
        map_neg, map_ofNat]
      ring
    constructor
    · intro hred
      have hdvd_rem : a ∣ Polynomial.C rem1 * Polynomial.X + Polynomial.C rem0 := by
        have hsub : Polynomial.C rem1 * Polynomial.X + Polynomial.C rem0 =
            (curvePoly45 (ZMod q) - b ^ 2) - a * Q := by linear_combination -hdiv_id
        rw [hsub]
        exact dvd_sub hred.2.2.2 (dvd_mul_right a Q)
      have hrem_zero : Polynomial.C rem1 * Polynomial.X + Polynomial.C rem0 = 0 :=
        Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_rem (hlin_lt rem1 rem0)
      have hr1 : rem1 = 0 := by
        have := congrArg (fun p : Polynomial (ZMod q) => p.coeff 1) hrem_zero
        simpa [Polynomial.coeff_X] using this
      have hr0 : rem0 = 0 := by
        have := congrArg (fun p : Polynomial (ZMod q) => p.coeff 0) hrem_zero
        simpa [Polynomial.coeff_X] using this
      exact ⟨(sub_eq_zero.mp hr1).symm, (sub_eq_zero.mp hr0).symm⟩
    · rintro ⟨heq1, heq2⟩
      have hr1 : rem1 = 0 := sub_eq_zero.mpr heq1.symm
      have hr0 : rem0 = 0 := sub_eq_zero.mpr heq2.symm
      refine ⟨ha.1, ha.2.1.le, hlin_lt b1 b0, ?_⟩
      refine ⟨Q, ?_⟩
      rw [hdiv_id, hr1, hr0]
      simp
  have hdeg0_form : ∀ (a b : Polynomial (ZMod q)), IsReducedMumford45 a b → a.natDegree = 0 →
      a = 1 ∧ b = 0 := by
    intro a b hred h0
    have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero hred.1 h0
    have hb0 : b = 0 := by
      have hlt : b.degree < (0 : ℕ) := by
        have := hred.2.2.1
        rwa [ha1, Polynomial.degree_one] at this
      rw [Polynomial.degree_lt_iff_coeff_zero] at hlt
      ext m; exact hlt m (Nat.zero_le m)
    exact ⟨ha1, hb0⟩
  have hdeg1_form : ∀ (a b : Polynomial (ZMod q)), IsReducedMumford45 a b → a.natDegree = 1 →
      a = Polynomial.X - Polynomial.C (-a.coeff 0) ∧ b = Polynomial.C (b.coeff 0) := by
    intro a b hred h1
    have ha_eq : a = Polynomial.X - Polynomial.C (-a.coeff 0) := by
      have hlc : a.coeff 1 = 1 := by rw [← h1]; exact hred.1.coeff_natDegree
      ext m
      rcases m with _ | _ | m
      · simp
      · simp [hlc, Polynomial.coeff_X]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < m + 2),
          Polynomial.coeff_X]
    have hb_eq : b = Polynomial.C (b.coeff 0) := by
      have hlt : b.degree < (1 : ℕ) := by
        have := hred.2.2.1
        rwa [Polynomial.degree_eq_natDegree hred.1.ne_zero, h1] at this
      rw [Polynomial.degree_lt_iff_coeff_zero] at hlt
      ext m
      rcases m with _ | m
      · simp
      · simp [hlt (m + 1) (by omega)]
    exact ⟨ha_eq, hb_eq⟩
  have hdeg2_form : ∀ (a b : Polynomial (ZMod q)), IsReducedMumford45 a b → a.natDegree = 2 →
      a = Polynomial.X ^ 2 - Polynomial.C (-a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) ∧
      b = Polynomial.C (b.coeff 1) * Polynomial.X + Polynomial.C (b.coeff 0) := by
    intro a b hred h2'
    have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C (-a.coeff 1) * Polynomial.X +
        Polynomial.C (a.coeff 0) := by
      have hlc : a.coeff 2 = 1 := by
        have := hred.1.coeff_natDegree
        rwa [h2'] at this
      ext m
      rcases m with _ | _ | _ | m
      · simp [Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_X_pow]
      · simp [hlc, Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < m + 3),
          Polynomial.coeff_X_pow]
    have hb_eq : b = Polynomial.C (b.coeff 1) * Polynomial.X + Polynomial.C (b.coeff 0) := by
      have hlt : b.degree < (2 : ℕ) := by
        have := hred.2.2.1
        rwa [Polynomial.degree_eq_natDegree hred.1.ne_zero, h2'] at this
      rw [Polynomial.degree_lt_iff_coeff_zero] at hlt
      ext m
      rcases m with _ | _ | m
      · simp
      · simp
      · simp [hlt (m + 2) (by omega)]
    exact ⟨ha_eq, hb_eq⟩
  let e2 : { p : Polynomial (ZMod q) × Polynomial (ZMod q) // IsReducedMumford45 p.1 p.2 } ≃
      (Unit ⊕ (Σ u : ZMod q, { y : ZMod q // y ^ 2 = evalF45Mod q u })) ⊕
      { t : ZMod q × ZMod q × ZMod q × ZMod q //
        t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
          5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
        t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
          -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 } :=
    { toFun := fun ⟨(a, b), hred⟩ =>
        if h0 : a.natDegree = 0 then
          Sum.inl (Sum.inl ())
        else if h1 : a.natDegree = 1 then
          Sum.inl (Sum.inr ⟨-a.coeff 0, ⟨b.coeff 0, by
            have hf := hdeg1_form a b hred h1
            have hred' : IsReducedMumford45 (Polynomial.X - Polynomial.C (-a.coeff 0))
                (Polynomial.C (b.coeff 0)) := by
              rw [← hf.1, ← hf.2]; exact hred
            exact (hdeg1_red (-a.coeff 0) (b.coeff 0)).mp hred'⟩⟩)
        else
          Sum.inr ⟨(-a.coeff 1, a.coeff 0, b.coeff 1, b.coeff 0), by
            have hle : a.natDegree ≤ 2 := hred.2.1
            have h2' : a.natDegree = 2 := by omega
            have hf := hdeg2_form a b hred h2'
            have hred' : IsReducedMumford45
                (Polynomial.X ^ 2 - Polynomial.C (-a.coeff 1) * Polynomial.X +
                  Polynomial.C (a.coeff 0))
                (Polynomial.C (b.coeff 1) * Polynomial.X + Polynomial.C (b.coeff 0)) := by
              rw [← hf.1, ← hf.2]; exact hred
            exact (hdeg2_red (-a.coeff 1) (a.coeff 0) (b.coeff 1) (b.coeff 0)).mp hred'⟩
      invFun := fun s =>
        match s with
        | Sum.inl (Sum.inl ()) => ⟨(1, 0), hdeg0_red⟩
        | Sum.inl (Sum.inr ⟨u, ⟨y, hy⟩⟩) =>
            ⟨(Polynomial.X - Polynomial.C u, Polynomial.C y), (hdeg1_red u y).mpr hy⟩
        | Sum.inr ⟨(s1, s2, b1, b0), h⟩ =>
            ⟨(Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2,
              Polynomial.C b1 * Polynomial.X + Polynomial.C b0),
             (hdeg2_red s1 s2 b1 b0).mpr h⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, hred⟩
        dsimp only
        split_ifs with h0 h1
        · apply Subtype.ext
          have hf := hdeg0_form a b hred h0
          exact Prod.ext hf.1.symm hf.2.symm
        · apply Subtype.ext
          have hf := hdeg1_form a b hred h1
          exact Prod.ext hf.1.symm hf.2.symm
        · apply Subtype.ext
          have hle : a.natDegree ≤ 2 := hred.2.1
          have h2' : a.natDegree = 2 := by omega
          have hf := hdeg2_form a b hred h2'
          exact Prod.ext hf.1.symm hf.2.symm
      right_inv := by
        rintro ((⟨⟩ | ⟨u, ⟨y, hy⟩⟩) | ⟨⟨s1, s2, b1, b0⟩, h⟩)
        · simp
        · dsimp only
          have hd1 : (Polynomial.X - Polynomial.C u).natDegree = 1 := Polynomial.natDegree_X_sub_C u
          simp only [hd1, one_ne_zero, ↓reduceDIte]
          apply congrArg Sum.inl
          apply congrArg Sum.inr
          have hu : -(Polynomial.X - Polynomial.C u).coeff 0 = u := by simp
          refine Sigma.ext hu ?_
          exact (Subtype.heq_iff_coe_eq (fun z => by
            change z ^ 2 = evalF45Mod q (-(Polynomial.X - Polynomial.C u).coeff 0) ↔
              z ^ 2 = evalF45Mod q u
            rw [hu])).mpr (by simp)
        · dsimp only
          have ha := hdeg2_poly s1 s2
          have hd2 : (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X +
              Polynomial.C s2).natDegree = 2 :=
            ha.2.1
          simp only [hd2, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceDIte]
          apply congrArg Sum.inr
          apply Subtype.ext
          have hb1 : (Polynomial.C b1 * Polynomial.X + Polynomial.C b0).coeff 1 = b1 := by
            simp
          have hb0 : (Polynomial.C b1 * Polynomial.X + Polynomial.C b0).coeff 0 = b0 := by
            simp
          simp only [ha.2.2.1, ha.2.2.2, hb1, hb0, neg_neg] }
  let e := e1.trans e2
  let inst : Fintype (J45 (ZMod q)) := Fintype.ofEquiv _ e.symm
  refine ⟨inst, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_unique,
    Fintype.card_sigma]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hcard_sq (evalF45Mod q u)]
  rfl

end SingmastersConjecture
