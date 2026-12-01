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
public import SingmastersConjecture.FourFive.Sieve.Defs
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.Common
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.Mumford
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.Poly
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.Harley

/-! # Mordell–Weil Sieve Cantor Arithmetic Soundness Modulo a Good Prime (Pillar 6) -/

@[expose] public section

namespace SingmastersConjecture

private theorem deg1_valid (p : ℕ) (x y : ZMod p) (xn yn : ℕ) (hx : (xn : ZMod p) = x)
    (hy_c : (yn : ZMod p) = y) (hxn : xn < p) (hyn : yn < p)
    (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x) : s45Valid p (s45Deg1 xn yn) :=
  ⟨hxn, hyn, by
    dsimp only [s45DivA, s45DivB]
    rw [hx, hy_c, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp [hy]⟩

private theorem deg1_point_sound (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (x y : ZMod p) (xn yn : ℕ) (hx : (xn : ZMod p) = x) (hy_c : (yn : ZMod p) = y)
    (hxn : xn < p) (hyn : yn < p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0) :
    s45Valid p (s45Deg1 xn yn) ∧ s45ToJ p hp h2 (s45Deg1 xn yn) = j45Point x y hy hs := by
  have hv := deg1_valid p x y xn yn hx hy_c hxn hyn hy; refine ⟨hv, ?_⟩
  rw [s45_toJ_eq p hp h2 _ hv]
  have hI : j45MumfordIdeal (s45DivA p (s45Deg1 xn yn)) (s45DivB p (s45Deg1 xn yn)) =
      j45PointIdeal x y := by
    dsimp only [j45MumfordIdeal, j45PointIdeal, s45DivA, s45DivB]; rw [hx, hy_c]
  rcases hI ▸ s45_mumClass_classOf p hp h2 _ _ (s45_divA_ne p _) (s45_valid_dvd p _ hv) with
    ⟨U, hU, hD⟩
  rw [hD]; dsimp only [j45Point]; congr 2; exact Units.ext hU

private theorem s45_valid_inj (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (d1 d2 : Sieve45Div) (hv1 : s45Valid p d1) (hv2 : s45Valid p d2)
    (heq : s45ToJ p hp h2 d1 = s45ToJ p hp h2 d2) : d1 = d2 := by
  rw [s45_toJ_eq p hp h2 d1 hv1, s45_toJ_eq p hp h2 d2 hv2] at heq
  rcases s45_mum_inj p hp h2 (s45DivA p d1) (s45DivB p d1) (s45DivA p d2) (s45DivB p d2)
    (s45_divA_ne p d1) (s45_valid_dvd p d1 hv1) (s45_divA_ne p d2) (s45_valid_dvd p d2 hv2)
    (s45_divA_monic p d1) (s45_divA_monic p d2) (s45_divA_deg p d1) (s45_divA_deg p d2)
    (s45_divB_lt p d1) (s45_divB_lt p d2) heq with ⟨hA, hB⟩
  have hc {a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b := by
    have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  have hdeg := congrArg Polynomial.natDegree hA
  rcases d1 with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩)) <;>
    rcases d2 with _ | (_ | (⟨u0', v0'⟩ | ⟨u1', u0', v1', v0'⟩)) <;>
    try (first | exact False.elim hv1 | exact False.elim hv2 |
      (dsimp only [s45DivA] at hdeg; simp only [s45_deg2_natDeg, Polynomial.natDegree_one,
        Polynomial.natDegree_X_sub_C] at hdeg; contradiction))
  · rfl
  · rw [hc hv1.1 hv2.1 (by simpa [s45DivA] using congrArg (Polynomial.coeff · 0) hA),
      hc hv1.2.1 hv2.2.1 (by simpa [s45DivB] using congrArg (Polynomial.coeff · 0) hB)]
  · rw [hc hv1.1 hv2.1 (by simpa [s45DivA] using congrArg (Polynomial.coeff · 1) hA),
      hc hv1.2.1 hv2.2.1 (by simpa [s45DivA] using congrArg (Polynomial.coeff · 0) hA),
      hc hv1.2.2.1 hv2.2.2.1 (by simpa [s45DivB] using congrArg (Polynomial.coeff · 1) hB),
      hc hv1.2.2.2.1 hv2.2.2.2.1 (by simpa [s45DivB] using congrArg (Polynomial.coeff · 0) hB)]

private theorem s45_valid_neg (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (d : Sieve45Div) (hv : s45Valid p d) :
    s45Valid p (sieve45DivNeg p d) ∧ s45ToJ p hp h2 (sieve45DivNeg p d) = -s45ToJ p hp h2 d := by
  have hp_pos : 0 < p := hp.1.pos
  have finish : ∀ d' (hv' : s45Valid p d'), s45DivA p d' = s45DivA p d →
      s45DivB p d' = -s45DivB p d → s45Valid p d' ∧ s45ToJ p hp h2 d' = -s45ToJ p hp h2 d := by
    intro d' hv' hA hB; refine ⟨hv', ?_⟩
    rw [s45_toJ_eq p hp h2 d' hv', s45_toJ_eq p hp h2 d hv, ← s45_mumClass_neg p hp h2 (s45DivA p d)
      (s45DivB p d) (s45_divA_ne p d) (s45_valid_dvd p d hv)
      (by simpa [neg_sq] using s45_valid_dvd p d hv)]
    apply s45_mumClass_eq_of_ideal; rw [hA, hB]
  rcases d with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩))
  · exact False.elim hv
  · exact ⟨trivial, by rw [sieve45DivNeg, s45_toJ_zero p hp h2, neg_zero]⟩
  · have hB : s45DivB p (s45Deg1 u0 ((p - v0 % p) % p)) = -s45DivB p (s45Deg1 u0 v0) := by
      simp [s45DivB, s45_natCast_neg_mod p hp_pos]
    exact finish _ ⟨hv.1, Nat.mod_lt _ hp_pos, by rw [hB, neg_sq]; exact hv.2.2⟩ rfl hB
  · have hB : s45DivB p (s45Deg2 u1 u0 ((p - v1 % p) % p) ((p - v0 % p) % p)) =
        -s45DivB p (s45Deg2 u1 u0 v1 v0) := by
      simp [s45DivB, s45_natCast_neg_mod p hp_pos]; ring
    exact finish _ ⟨hv.1, hv.2.1, Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, by
      rw [hB, neg_sq]; exact hv.2.2.2.2⟩ rfl hB

private theorem s45_valid_add (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (d1 d2 : Sieve45Div) (hv1 : s45Valid p d1) (hv2 : s45Valid p d2)
    (hne : sieve45Add p d1 d2 ≠ s45Invalid) :
    s45Valid p (sieve45Add p d1 d2) ∧
    s45ToJ p hp h2 (sieve45Add p d1 d2) = s45ToJ p hp h2 d1 + s45ToJ p hp h2 d2 := by
  rcases d1 with _ | (_ | (⟨u0, v0⟩ | ⟨u11, u10, v11, v10⟩))
  · exact False.elim hv1
  · rcases d2 with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩)) <;>
      first | exact False.elim hv2 |
        exact ⟨hv2, by simp only [sieve45Add, s45_toJ_zero p hp h2, zero_add]⟩
  · rcases d2 with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
    · exact False.elim hv2
    · exact ⟨hv1, by simp only [sieve45Add, s45_toJ_zero p hp h2, add_zero]⟩
    all_goals dsimp only [sieve45Add] at hne ⊢; exact s45_polyAdd_sound p hp h2 _ _ hv1 hv2 hne
  · rcases d2 with _ | (_ | (⟨_, _⟩ | ⟨u21, u20, v21, v20⟩))
    · exact False.elim hv2
    · exact ⟨hv1, by simp only [sieve45Add, s45_toJ_zero p hp h2, add_zero]⟩
    · dsimp only [sieve45Add] at hne ⊢; exact s45_polyAdd_sound p hp h2 _ _ hv1 hv2 hne
    · revert hne; unfold sieve45Add; dsimp -zeta only
      cases heq_b : sieve45Div2Eq (u11, u10, v11, v10) (u21, u20, v21, v20) with
      | true =>
        dsimp only [sieve45Div2Eq] at heq_b
        (cases h1 : Nat.beq u11 u21 <;> rw [h1] at heq_b); cases heq_b
        (cases h2' : Nat.beq u10 u20 <;> rw [h2'] at heq_b); cases heq_b
        (cases h3 : Nat.beq v11 v21 <;> rw [h3] at heq_b); cases heq_b
        rcases Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2', Nat.eq_of_beq_eq_true h3,
          Nat.eq_of_beq_eq_true heq_b with ⟨rfl, rfl, rfl, rfl⟩
        simp only [s45_fNat_eq]; set winv := sieve45Inv p _
        cases hres_p : (sieve45HarleyDblWit p (u11, u10, v11, v10) winv).1.beq p
        · exact fun _ => s45_harleyDblWit_sound p hp h2 _ winv hv1 (s45_ne_of_beq_false hres_p)
        · exact fun hne => s45_polyAdd_sound p hp h2 _ _ hv1 hv2 hne
      | false =>
        simp only [s45_fNat_eq]; set winv := sieve45Inv p _
        cases hres_p : (sieve45HarleyWit p (u11, u10, v11, v10) (u21, u20, v21, v20) winv).1.beq p
        · exact fun _ => s45_harleyWit_sound p hp h2 _ _ winv hv1 hv2 (s45_ne_of_beq_false hres_p)
        · exact fun hne => s45_polyAdd_sound p hp h2 _ _ hv1 hv2 hne

/-- Mordell–Weil sieve Cantor arithmetic soundness modulo a good prime (Pillar 6). -/
theorem sieve45_cantor_soundness_mod_p (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0) :
    Sieve45ArithSound p h2 := by
  have hp_pos : 0 < p := hp.1.pos
  refine ⟨s45Valid p, s45ToJ p hp h2, trivial, s45_toJ_zero p hp h2,
    fun x y hy => deg1_valid p x y x.val y.val (ZMod.natCast_zmod_val x)
      (ZMod.natCast_zmod_val y) x.val_lt y.val_lt hy,
    fun x y hy hs => (deg1_point_sound p hp h2 x y x.val y.val (ZMod.natCast_zmod_val x)
      (ZMod.natCast_zmod_val y) x.val_lt y.val_lt hy hs).2,
    fun i => by
      have h5m : (((5 % p : ℕ) : ZMod p)) = 5 := by simp [ZMod.natCast_mod]
      have h5l := Nat.mod_lt 5 hp_pos
      have pt (x : ZMod p) (xn : ℕ) (hx : (xn : ZMod p) = x) (hxn : xn < p) hy hs :=
        deg1_point_sound p hp h2 x 5 xn (5 % p) hx h5m hxn h5l hy hs
      fin_cases i
      · exact pt (-2) _ (s45_natCast_neg_mod p hp_pos 2) (Nat.mod_lt _ hp_pos) _ _
      · exact pt (-1) _ (by simpa using s45_natCast_neg_mod p hp_pos 1) (Nat.mod_lt _ hp_pos) _ _
      · exact pt 0 0 (by simp) hp_pos _ _
      · exact pt 1 _ (by simp [ZMod.natCast_mod]) (Nat.mod_lt _ hp_pos) _ _,
    s45_valid_inj p hp h2,
    fun d hv => by
      rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩)) <;> [exact False.elim hv; rfl;
        simp [sieve45DivCanonical, Nat.blt_eq, hv.1, hv.2.1];
        simp [sieve45DivCanonical, Nat.blt_eq, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1]],
    s45_valid_neg p hp h2, s45_valid_add p hp h2, s45_harleyWit_sound p hp h2, s45_not_sq p hp,
    s45_evalF_eq p hp_pos⟩

end SingmastersConjecture
