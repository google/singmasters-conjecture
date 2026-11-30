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
theorem j45_deg2_disc_zero_card (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (hsf : Squarefree (polyF45 (ZMod q))) :
    Fintype.card { t : ZMod q × ZMod q × ZMod q × ZMod q //
      t.1 ^ 2 - 4 * t.2.1 = 0 ∧
      t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
        5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
      t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
        -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 } =
      ∑ u : ZMod q, mumfordN1Nz_45 q u :=
by
  have h5 : (5 : ZMod q) ≠ 0 := Fact.out
  have h4 : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hrc2 : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro hq2
    apply h2
    have hq2' : ((q : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) :=
      congrArg (fun n : ℕ => (n : ZMod q)) hq2
    rw [ZMod.natCast_self, Nat.cast_ofNat] at hq2'
    exact hq2'.symm
  have hno_double : ∀ u : ZMod q,
      evalF45Mod q u = 0 → 5 * (5 * u ^ 4 - 15 * u ^ 2 + 4) ≠ 0 := by
    intro u hfu hfp
    have hf0 : u ^ 5 - 5 * u ^ 3 + 4 * u + 5 = 0 := by
      dsimp only [evalF45Mod] at hfu
      exact (mul_eq_zero.mp hfu).resolve_left h5
    have hfp0 : 5 * u ^ 4 - 15 * u ^ 2 + 4 = 0 :=
      (mul_eq_zero.mp hfp).resolve_left h5
    let Q : Polynomial (ZMod q) :=
      Polynomial.X ^ 3 + Polynomial.C (2 * u) * Polynomial.X ^ 2 +
      Polynomial.C (3 * u ^ 2 - 5) * Polynomial.X + Polynomial.C (4 * u ^ 3 - 10 * u)
    have htay : polyF45 (ZMod q) =
        (Polynomial.X - Polynomial.C u) ^ 2 * Q +
        Polynomial.C (5 * u ^ 4 - 15 * u ^ 2 + 4) * (Polynomial.X - Polynomial.C u) +
        Polynomial.C (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) := by
      dsimp only [polyF45, Q]
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
      ring
    have hdvd : (Polynomial.X - Polynomial.C u) * (Polynomial.X -
        Polynomial.C u) ∣ polyF45 (ZMod q) := by
      refine ⟨Q, ?_⟩
      rw [htay, hf0, hfp0, map_zero, zero_mul, add_zero, add_zero, sq]
    have hunit : IsUnit (Polynomial.X - Polynomial.C u) := hsf _ hdvd
    rcases Polynomial.isUnit_iff.mp hunit with ⟨r, _, hr⟩
    have hdeg := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C] at hdeg
    exact absurd hdeg (by decide)
  let S := { t : ZMod q × ZMod q × ZMod q × ZMod q //
    t.1 ^ 2 - 4 * t.2.1 = 0 ∧
    t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
      5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
    t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
      -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 }
  let T := Σ u : ZMod q, { y : ZMod q // y ^ 2 = evalF45Mod q u ∧ y ≠ 0 }
  let e : S ≃ T :=
    { toFun := fun ⟨⟨s₁, s₂, b₁, b₀⟩, hΔ, heq1, heq2⟩ =>
        let u := s₁ / 2
        let y := b₁ * u + b₀
        have hs1 : s₁ = 2 * u := by dsimp only [u]; field_simp [h2]
        have hs2 : s₂ = u ^ 2 := by
          have h : 4 * (s₂ - u ^ 2) = 0 := by
            rw [hs1] at hΔ; linear_combination -hΔ
          exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h4)
        have hy_sq : y ^ 2 = evalF45Mod q u := by
          dsimp only [y, evalF45Mod]
          rw [hs1, hs2] at heq1 heq2
          linear_combination heq2 + u * heq1
        have hy_fp : 2 * y * b₁ = 5 * (5 * u ^ 4 - 15 * u ^ 2 + 4) := by
          dsimp only [y]
          rw [hs1, hs2] at heq1
          linear_combination heq1
        have hy_nz : y ≠ 0 := by
          intro hy0
          have hfu0 : evalF45Mod q u = 0 := by rw [← hy_sq, hy0]; ring
          have hfp0 : 5 * (5 * u ^ 4 - 15 * u ^ 2 + 4) = 0 := by rw [← hy_fp, hy0]; ring
          exact hno_double u hfu0 hfp0
        ⟨u, ⟨y, hy_sq, hy_nz⟩⟩
      invFun := fun ⟨u, ⟨y, hy_sq, hy_nz⟩⟩ =>
        let b₁ := 5 * (5 * u ^ 4 - 15 * u ^ 2 + 4) / (2 * y)
        let b₀ := y - b₁ * u
        have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy_nz
        have h2yb1 : 2 * y * b₁ = 5 * (5 * u ^ 4 - 15 * u ^ 2 + 4) := by
          dsimp only [b₁]; field_simp [h2y]
        ⟨⟨2 * u, u ^ 2, b₁, b₀⟩, by ring,
          by dsimp only [b₀]; linear_combination h2yb1,
          by dsimp only [b₀, evalF45Mod] at hy_sq ⊢; linear_combination hy_sq - u * h2yb1⟩
      left_inv := fun ⟨⟨s₁, s₂, b₁, b₀⟩, hΔ, heq1, heq2⟩ => by
        dsimp only
        have hs1 : 2 * (s₁ / 2) = s₁ := by field_simp [h2]
        have hs2 : (s₁ / 2) ^ 2 = s₂ := by
          have h : 4 * ((s₁ / 2) ^ 2 - s₂) = 0 := by
            have : 4 * (s₁ / 2) ^ 2 = s₁ ^ 2 := by field_simp [h2]; ring
            linear_combination this + hΔ
          exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h4)
        have h2yb1 : 2 * (b₁ * (s₁ / 2) + b₀) * b₁ = 5 * (5 * (s₁ / 2) ^ 4 - 15 * (s₁ / 2) ^ 2 +
            4) := by
          have h1 := heq1
          rw [← hs1, ← hs2] at h1
          linear_combination h1
        have hy_nz : b₁ * (s₁ / 2) + b₀ ≠ 0 := by
          intro hy0
          have hy_sq : (b₁ * (s₁ / 2) + b₀) ^ 2 = evalF45Mod q (s₁ / 2) := by
            dsimp only [evalF45Mod]
            have h1 := heq1; have h2' := heq2
            rw [← hs1, ← hs2] at h1 h2'
            linear_combination h2' + (s₁ / 2) * h1
          have hfu0 : evalF45Mod q (s₁ / 2) = 0 := by rw [← hy_sq, hy0]; ring
          have hfp0 : 5 * (5 * (s₁ / 2) ^ 4 - 15 * (s₁ / 2) ^ 2 + 4) = 0 := by
            rw [← h2yb1, hy0]; ring
          exact hno_double (s₁ / 2) hfu0 hfp0
        have h2y : 2 * (b₁ * (s₁ / 2) + b₀) ≠ 0 := mul_ne_zero h2 hy_nz
        have hb1_eq : 5 * (5 * (s₁ / 2) ^ 4 - 15 * (s₁ / 2) ^ 2 + 4) / (2 * (b₁ * (s₁ / 2) + b₀)) =
            b₁ := by
          rw [← h2yb1]; exact mul_div_cancel_left₀ b₁ h2y
        apply Subtype.ext
        dsimp only
        refine Prod.ext hs1 (Prod.ext hs2 (Prod.ext hb1_eq ?_))
        dsimp only
        rw [hb1_eq]; ring
      right_inv := fun ⟨u, ⟨y, hy_sq, hy_nz⟩⟩ => by
        dsimp only
        have hu : 2 * u / 2 = u := by field_simp [h2]
        have hy : 5 * (5 * u ^ 4 - 15 * u ^ 2 + 4) / (2 * y) * (2 * u / 2) +
            (y - 5 * (5 * u ^ 4 - 15 * u ^ 2 + 4) / (2 * y) * u) = y := by
          rw [hu]; ring
        refine Sigma.ext hu ?_
        have hsub : ∀ (u₁ u₂ : ZMod q) (hu' : u₁ = u₂)
            (y₁ : { y : ZMod q // y ^ 2 = evalF45Mod q u₁ ∧ y ≠ 0 })
            (y₂ : { y : ZMod q // y ^ 2 = evalF45Mod q u₂ ∧ y ≠ 0 }),
            y₁.1 = y₂.1 → HEq y₁ y₂ := by
          rintro u₁ _ rfl ⟨y₁, _⟩ ⟨y₂, _⟩ h
          simp only [heq_eq_eq, Subtype.mk.injEq]
          exact h
        exact hsub _ _ hu _ _ hy }
  change Fintype.card S = ∑ u : ZMod q, mumfordN1Nz_45 q u
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only [mumfordN1Nz_45]
  set fu : ZMod q := evalF45Mod q u
  by_cases hfu : fu = 0
  · simp only [hfu, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    have : IsEmpty { y : ZMod q // y ^ 2 = 0 ∧ y ≠ 0 } :=
      ⟨fun ⟨y, hy2, hynz⟩ => hynz (eq_zero_of_pow_eq_zero hy2)⟩
    exact Fintype.card_eq_zero
  · by_cases hpow : fu ^ (q / 2) = 1
    · simp only [hfu, ne_eq, not_false_eq_true, hpow, and_self, ↓reduceIte]
      have hsq : IsSquare fu := by
        rw [FiniteField.isSquare_iff hrc2 hfu, ZMod.card]
        exact hpow
      rcases hsq with ⟨r, hr⟩
      have hr2 : r ^ 2 = fu := by rw [sq, ← hr]
      have hr_ne : r ≠ 0 := fun h0 => hfu (by rw [← hr2, h0]; ring)
      have hr_neg : r ≠ -r := by
        intro heq
        have : 2 * r = 0 := by linear_combination heq
        exact (mul_ne_zero h2 hr_ne) this
      let eb : { y : ZMod q // y ^ 2 = fu ∧ y ≠ 0 } ≃ Bool :=
        { toFun := fun y => decide (y.1 = r)
          invFun := fun b => if b then ⟨r, hr2, hr_ne⟩ else ⟨-r, by rw [neg_sq]; exact hr2,
            neg_ne_zero.mpr hr_ne⟩
          left_inv := fun ⟨y, hy2, _⟩ => by
            have hfac : (y - r) * (y + r) = 0 := by linear_combination hy2 - hr2
            rcases mul_eq_zero.mp hfac with hsub | hadd
            · have hyr : y = r := sub_eq_zero.mp hsub
              subst hyr; simp
            · have hyr : y = -r := eq_neg_of_add_eq_zero_left hadd
              subst hyr
              have hne : -r ≠ r := hr_neg.symm
              simp [hne]
          right_inv := fun b => by
            cases b <;> simp [hr_neg.symm] }
      rw [Fintype.card_congr eb, Fintype.card_bool]
    · simp only [hfu, ne_eq, not_false_eq_true, hpow, and_false, ↓reduceIte]
      have hnsq : ¬ IsSquare fu := by
        rw [FiniteField.isSquare_iff hrc2 hfu, ZMod.card]
        exact hpow
      have : IsEmpty { y : ZMod q // y ^ 2 = fu ∧ y ≠ 0 } :=
        ⟨fun ⟨y, hy2, _⟩ => hnsq ⟨y, by rw [← sq, hy2]⟩⟩
      exact Fintype.card_eq_zero

end SingmastersConjecture
