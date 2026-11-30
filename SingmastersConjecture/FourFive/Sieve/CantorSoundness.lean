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
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.MumfordCore
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.MumfordInj
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.MumfordCompRed
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.PolyEvalLaws
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.PolyAddSound
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.HarleyPart2
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.HarleyWit
public import SingmastersConjecture.FourFive.Sieve.CantorSoundness.HarleyDbl

/-!
# Mordell–Weil sieve Cantor arithmetic soundness modulo a good prime (Pillar 6)

Proves `sieve45_cantor_soundness_mod_p` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Mordell–Weil sieve Cantor arithmetic soundness modulo a good prime (Pillar 6). -/
theorem sieve45_cantor_soundness_mod_p (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0) :
    Sieve45ArithSound p h2 :=
  by
  have hU_eq : ∀ {α : Type} {inst : Monoid α} {a b : @Units α inst},
      a.val = b.val → a = b := fun {α} {inst} {a} {b} h => @Units.ext α inst a b h
  have hClassOf_pt : ∀ (D : J45 (ZMod p)) (u y : ZMod p) (hy : y ^ 2 =
      (curvePoly45 (ZMod p)).eval u)
      (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval u ≠ 0),
      j45ClassOfIdeal D (j45PointIdeal u y) → D = j45Point u y hy hs := by
    intro D u y hy hs ⟨U, hU, hD⟩
    rw [hD]; dsimp only [j45Point]; congr 2; exact hU_eq hU
  have hp_pos : 0 < p := hp.1.pos
  rcases sieve45_cantor_mumford_core p hp h2 with
    ⟨toClass, hClassOf, hMulConj, hEq, hZero, hNeg, hScale, hMul2, hMul3, hAddIdeal⟩
  have hInj := sieve45_cantor_mumford_inj p hp h2 toClass hMulConj hNeg hMul2
  rcases sieve45_cantor_mumford_comp_red p hp h2 toClass hMulConj hNeg hMul2 hMul3 with ⟨hComp,
      hRed⟩
  have s45_deg2_monic {q : ℕ} [Fact q.Prime] (u1 u0 : ZMod q) :
      (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).Monic := by
    rw [add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have s45_deg2_natDeg {q : ℕ} [Fact q.Prime] (u1 u0 : ZMod q) :
      (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).natDegree = 2 := by
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by compute_degree!)]; simp
  have s45_deg1_lt2 {q : ℕ} [Fact q.Prime] (v1 v0 : ZMod q) :
      (Polynomial.C v1 * Polynomial.X + Polynomial.C v0).natDegree < 2 := by compute_degree!
  have s45_deg3_lt4 {q : ℕ} [Fact q.Prime] (c3 c2 c1 c0 : ZMod q) :
      (Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree < 4 := by compute_degree!
  have s45_fNat_eq {α : Type} (n : Nat) (k : Nat → α) : sieve45FNat n k = k n := by cases n <;> rfl
  have s45_ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
    intro heq; subst heq; rw [Nat.beq_refl] at h; cases h
  have s45_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
    cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  let s45DivA (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
    | some none => 1
    | some (some (Sum.inl (u0, _))) => Polynomial.X - Polynomial.C (u0 : ZMod q)
    | some (some (Sum.inr (u1, u0, _, _))) =>
      Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod q) * Polynomial.X + Polynomial.C (u0 : ZMod q)
    | none => 1
  let s45DivB (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
    | some none => 0
    | some (some (Sum.inl (_, v0))) => Polynomial.C (v0 : ZMod q)
    | some (some (Sum.inr (_, _, v1, v0))) =>
      Polynomial.C (v1 : ZMod q) * Polynomial.X + Polynomial.C (v0 : ZMod q)
    | none => 0
  let s45Valid (q : ℕ) (d : Sieve45Div) : Prop := match d with
    | some none => True
    | some (some (Sum.inl (u0, v0))) =>
      u0 < q ∧ v0 < q ∧ s45DivA q (s45Deg1 u0 v0) ∣ curvePoly45 (ZMod q) -
        (s45DivB q (s45Deg1 u0 v0)) ^ 2
    | some (some (Sum.inr (u1, u0, v1, v0))) => u1 < q ∧ u0 < q ∧ v1 < q ∧ v0 < q ∧
        s45DivA q (s45Deg2 u1 u0 v1 v0) ∣ curvePoly45 (ZMod q) -
          (s45DivB q (s45Deg2 u1 u0 v1 v0)) ^ 2
    | none => False
  have s45_divA_monic (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : (s45DivA q d).Monic := by
    rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
    · exact Polynomial.monic_one
    · exact Polynomial.monic_one
    · exact Polynomial.monic_X_sub_C _
    · exact s45_deg2_monic _ _
  have s45_divA_ne (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : s45DivA q d ≠ 0 :=
      (s45_divA_monic q d).ne_zero
  have s45_valid_dvd (q : ℕ) (d : Sieve45Div) (hd : s45Valid q d) :
      s45DivA q d ∣ curvePoly45 (ZMod q) - (s45DivB q d) ^ 2 := by
    rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
    · exact False.elim hd
    · exact one_dvd _
    · exact hd.2.2
    · exact hd.2.2.2.2
  have s45_divA_deg (q : ℕ) [Fact q.Prime] (d : Sieve45Div) : (s45DivA q d).natDegree ≤ 2 := by
    rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
    · simp [s45DivA]
    · simp [s45DivA]
    · dsimp only [s45DivA]; rw [Polynomial.natDegree_X_sub_C]; omega
    · exact le_of_eq (s45_deg2_natDeg _ _)
  have s45_divB_lt (q : ℕ) [Fact q.Prime] (d : Sieve45Div) :
      (s45DivA q d = 1 ∧ s45DivB q d = 0) ∨ (s45DivB q d).natDegree < (s45DivA q d).natDegree := by
    rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
    · left; exact ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl⟩
    · right; dsimp only [s45DivA, s45DivB]; rw [Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_C]; omega
    · right; dsimp only [s45DivA, s45DivB]; rw [s45_deg2_natDeg]; exact s45_deg1_lt2 _ _
  let s45MumClass (a b : Polynomial (ZMod p)) (ha : a ≠ 0) (hd : a ∣ curvePoly45 (ZMod p) -
      b ^ 2) : J45 (ZMod p) :=
    toClass a b ha hd
  let s45ToJ (d : Sieve45Div) : J45 (ZMod p) :=
    @dite _ (s45Valid p d) (Classical.propDecidable _)
      (fun h => toClass (s45DivA p d) (s45DivB p d) (s45_divA_ne p d) (s45_valid_dvd p d h))
      (fun _ => 0)
  have s45_toJ_eq (d : Sieve45Div) (h : s45Valid p d) :
      s45ToJ d = s45MumClass (s45DivA p d) (s45DivB p d) (s45_divA_ne p d) (s45_valid_dvd p d h) :=
        dif_pos h
  have htoJ0 : ∀ h1 hd, s45ToJ s45Zero = toClass 1 0 h1 hd := fun _ _ => s45_toJ_eq s45Zero trivial
  have htoJ1 : ∀ u0 v0 (_ : u0 < p) (_ : v0 < p) ha hd,
      s45ToJ (s45Deg1 u0 v0) = toClass (Polynomial.X -
        Polynomial.C (u0 : ZMod p)) (Polynomial.C (v0 : ZMod p)) ha hd :=
    fun u0 v0 hu hv _ hd => s45_toJ_eq (s45Deg1 u0 v0) ⟨hu, hv, hd⟩
  have htoJ2 : ∀ u1 u0 v1 v0 (_ : u1 < p) (_ : u0 < p) (_ : v1 < p) (_ : v0 < p) ha hd,
      s45ToJ (s45Deg2 u1 u0 v1 v0) =
        toClass (Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod p) * Polynomial.X +
          Polynomial.C (u0 : ZMod p))
          (Polynomial.C (v1 : ZMod p) * Polynomial.X + Polynomial.C (v0 : ZMod p)) ha hd :=
    fun u1 u0 v1 v0 h1 h0 h3 h4 _ hd => s45_toJ_eq (s45Deg2 u1 u0 v1 v0) ⟨h1, h0, h3, h4, hd⟩
  let pEval : List Nat → Polynomial (ZMod p) :=
    List.foldr (fun (c : Nat) acc => Polynomial.C (c : ZMod p) + Polynomial.X * acc) 0
  rcases sieve45_cantor_poly_eval_laws p hp h2 pEval (fun _ => rfl) with
    ⟨hpAdd, hpScale, hpNeg, hpSub, hpMul, hpEq, hpF, hpConsNe, hpModIdem, hDivToPoly, hPolyToDiv,
      hNotSq, hEvalF⟩
  have s45_polyAdd_sound := sieve45_cantor_poly_add_sound p hp h2 (s45Valid p) s45ToJ toClass
    (fun _ => Iff.rfl) htoJ0 htoJ1 htoJ2 pEval (fun _ => rfl)
    hpAdd hpScale hpNeg hpSub hpMul hpEq hpF hpConsNe hpModIdem hDivToPoly hPolyToDiv
    hEq hScale hComp hRed
  have hPart2 := sieve45_cantor_harley_part2 p hp h2 (s45Valid p) s45ToJ toClass
    (fun _ => Iff.rfl) htoJ0 htoJ1 htoJ2 hEq hRed hAddIdeal
  have s45_harleyWit_sound := sieve45_cantor_harley_wit p hp h2 (s45Valid p) s45ToJ toClass
    (fun _ => Iff.rfl) htoJ0 htoJ1 htoJ2 hMulConj hPart2
  have s45_harleyDblWit_sound := sieve45_cantor_harley_dbl p hp h2 (s45Valid p) s45ToJ toClass
    (fun _ => Iff.rfl) htoJ0 htoJ1 htoJ2 hMulConj hPart2
  have s45_mumClass_zero : s45MumClass 1 0 one_ne_zero (one_dvd _) = 0 := hZero
  have s45_mumClass_neg := hNeg
  have s45_mumClass_eq_of_ideal := hEq
  have s45_mum_inj := hInj
  have s45_valid_inj
      (d1 d2 : Sieve45Div) (hv1 : s45Valid p d1) (hv2 : s45Valid p d2)
      (heq : s45ToJ d1 = s45ToJ d2) : d1 = d2 := by
    rw [s45_toJ_eq d1 hv1, s45_toJ_eq d2 hv2] at heq
    rcases s45_mum_inj (s45DivA p d1) (s45DivB p d1) (s45DivA p d2) (s45DivB p d2)
      (s45_divA_ne p d1) (s45_valid_dvd p d1 hv1) (s45_divA_ne p d2) (s45_valid_dvd p d2 hv2)
      (s45_divA_monic p d1) (s45_divA_monic p d2) (s45_divA_deg p d1) (s45_divA_deg p d2)
      (s45_divB_lt p d1) (s45_divB_lt p d2) heq with ⟨hA, hB⟩
    have hcast_inj : ∀ a b : Nat, a < p → b < p → (a : ZMod p) = (b : ZMod p) → a = b := by
      intro a b ha hb h; have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
    rcases d1 with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩))
    · exact False.elim hv1
    · rcases d2 with _ | (_ | (⟨_, _⟩ | ⟨u1', u0', v1', v0'⟩))
      · exact False.elim hv2
      · rfl
      · have := congrArg Polynomial.natDegree hA
        dsimp only [s45DivA] at this; rw [Polynomial.natDegree_X_sub_C] at this; simp at this
      · have h2d : (s45DivA p (s45Deg2 u1' u0' v1' v0')).natDegree = 2 := s45_deg2_natDeg _ _
        have := congrArg Polynomial.natDegree hA; rw [h2d] at this; simp [s45DivA] at this
    · rcases d2 with _ | (_ | (⟨u0', v0'⟩ | ⟨u1', u0', v1', v0'⟩))
      · exact False.elim hv2
      · have := congrArg Polynomial.natDegree hA
        dsimp only [s45DivA] at this; rw [Polynomial.natDegree_X_sub_C] at this; simp at this
      · have hu : (u0 : ZMod p) = u0' := by
          have := congrArg (fun f => f.coeff 0) hA; simpa [s45DivA] using this
        have hv' : (v0 : ZMod p) = v0' := by
          have := congrArg (fun f => f.coeff 0) hB; simpa [s45DivB] using this
        rw [hcast_inj u0 u0' hv1.1 hv2.1 hu, hcast_inj v0 v0' hv1.2.1 hv2.2.1 hv']
      · have h2d : (s45DivA p (s45Deg2 u1' u0' v1' v0')).natDegree = 2 := s45_deg2_natDeg _ _
        have := congrArg Polynomial.natDegree hA; rw [h2d] at this; dsimp only [s45DivA] at this
        rw [Polynomial.natDegree_X_sub_C] at this; simp at this
    · rcases d2 with _ | (_ | (⟨_, _⟩ | ⟨u1', u0', v1', v0'⟩))
      · exact False.elim hv2
      · have h2d : (s45DivA p (s45Deg2 u1 u0 v1 v0)).natDegree = 2 := s45_deg2_natDeg _ _
        have := congrArg Polynomial.natDegree hA; rw [h2d] at this; simp [s45DivA] at this
      · have h2d : (s45DivA p (s45Deg2 u1 u0 v1 v0)).natDegree = 2 := s45_deg2_natDeg _ _
        have := congrArg Polynomial.natDegree hA; rw [h2d] at this; dsimp only [s45DivA] at this
        rw [Polynomial.natDegree_X_sub_C] at this; simp at this
      · have hu0 : (u0 : ZMod p) = u0' := by
          have := congrArg (fun f => f.coeff 0) hA; simpa [s45DivA] using this
        have hu1 : (u1 : ZMod p) = u1' := by
          have := congrArg (fun f => f.coeff 1) hA; simpa [s45DivA] using this
        have hv0 : (v0 : ZMod p) = v0' := by
          have := congrArg (fun f => f.coeff 0) hB; simpa [s45DivB] using this
        have hv1' : (v1 : ZMod p) = v1' := by
          have := congrArg (fun f => f.coeff 1) hB; simpa [s45DivB] using this
        rw [hcast_inj u1 u1' hv1.1 hv2.1 hu1, hcast_inj u0 u0' hv1.2.1 hv2.2.1 hu0,
          hcast_inj v1 v1' hv1.2.2.1 hv2.2.2.1 hv1', hcast_inj v0 v0' hv1.2.2.2.1 hv2.2.2.2.1 hv0]
  have s45_valid_neg
      (d : Sieve45Div) (hv : s45Valid p d) :
      s45Valid p (sieve45DivNeg p d) ∧ s45ToJ (sieve45DivNeg p d) = -s45ToJ d := by
    have hp_pos : 0 < p := hp.1.pos
    have hneg_cast : ∀ n : Nat, (((p - n % p) % p : Nat) : ZMod p) = -(n : ZMod p) := fun n => by
      rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt n hp_pos)), ZMod.natCast_self,
        ZMod.natCast_mod, zero_sub]
    rcases d with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩))
    · exact False.elim hv
    · refine ⟨trivial, ?_⟩
      rw [sieve45DivNeg, s45_toJ_eq s45Zero trivial]; dsimp only [s45DivA,
          s45DivB]; rw [s45_mumClass_zero, neg_zero]
    · have hB : s45DivB p (s45Deg1 u0 ((p - v0 % p) % p)) = -s45DivB p (s45Deg1 u0 v0) := by
        dsimp only [s45DivB]; rw [hneg_cast, map_neg]
      have hv' : s45Valid p (s45Deg1 u0 ((p - v0 % p) % p)) := ⟨hv.1, Nat.mod_lt _ hp_pos, by
          rw [hB, neg_sq]; exact hv.2.2⟩
      refine ⟨hv', ?_⟩
      rw [sieve45DivNeg, s45_toJ_eq (s45Deg1 u0 ((p - v0 % p) % p)) hv',
          s45_toJ_eq (s45Deg1 u0 v0) hv]
      have h1 := s45_mumClass_neg (s45DivA p (s45Deg1 u0 v0)) (s45DivB p (s45Deg1 u0 v0))
        (s45_divA_ne p (s45Deg1 u0 v0)) hv.2.2 (by simpa [neg_sq] using hv.2.2)
      rw [← h1]; apply s45_mumClass_eq_of_ideal; rw [hB]
    · have hB : s45DivB p (s45Deg2 u1 u0 ((p - v1 % p) % p) ((p - v0 % p) % p)) =
        -s45DivB p (s45Deg2 u1 u0 v1 v0) := by
        dsimp only [s45DivB]; rw [hneg_cast, hneg_cast]; simp only [map_neg]; ring
      have hv' : s45Valid p (s45Deg2 u1 u0 ((p - v1 % p) % p) ((p - v0 % p) % p)) :=
        ⟨hv.1, hv.2.1, Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, by
            rw [hB, neg_sq]; exact hv.2.2.2.2⟩
      refine ⟨hv', ?_⟩
      rw [sieve45DivNeg, s45_toJ_eq (s45Deg2 u1 u0 ((p - v1 % p) % p) ((p - v0 % p) % p)) hv',
          s45_toJ_eq (s45Deg2 u1 u0 v1 v0) hv]
      have h1 :=
          s45_mumClass_neg (s45DivA p (s45Deg2 u1 u0 v1 v0)) (s45DivB p (s45Deg2 u1 u0 v1 v0))
        (s45_divA_ne p (s45Deg2 u1 u0 v1 v0)) hv.2.2.2.2 (by simpa [neg_sq] using hv.2.2.2.2)
      rw [← h1]; apply s45_mumClass_eq_of_ideal; rw [hB]
  have s45_valid_add
      (d1 d2 : Sieve45Div) (hv1 : s45Valid p d1) (hv2 : s45Valid p d2)
      (hne : sieve45Add p d1 d2 ≠ s45Invalid) :
      s45Valid p (sieve45Add p d1 d2) ∧ s45ToJ (sieve45Add p d1 d2) = s45ToJ d1 + s45ToJ d2 := by
    rcases d1 with _ | (_ | (⟨u0, v0⟩ | ⟨u11, u10, v11, v10⟩))
    · exact False.elim hv1
    · rcases d2 with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
      · exact False.elim hv2
      · exact ⟨hv2, by
          simp only [sieve45Add]; rw [s45_toJ_eq s45Zero trivial]; dsimp only [s45DivA,
              s45DivB]; rw [s45_mumClass_zero, zero_add]⟩
      · exact ⟨hv2, by
          simp only [sieve45Add]; rw [s45_toJ_eq s45Zero trivial]; dsimp only [s45DivA,
              s45DivB]; rw [s45_mumClass_zero, zero_add]⟩
      · exact ⟨hv2, by
          simp only [sieve45Add]; rw [s45_toJ_eq s45Zero trivial]; dsimp only [s45DivA,
              s45DivB]; rw [s45_mumClass_zero, zero_add]⟩
    · rcases d2 with _ | (_ | (⟨u0', v0'⟩ | ⟨u1', u0', v1', v0'⟩))
      · exact False.elim hv2
      · exact ⟨hv1, by
          simp only [sieve45Add]; rw [s45_toJ_eq s45Zero trivial]; dsimp only [s45DivA,
              s45DivB]; rw [s45_mumClass_zero, add_zero]⟩
      · exact s45_polyAdd_sound (s45Deg1 u0 v0) (s45Deg1 u0' v0') hv1 hv2 hne
      · exact s45_polyAdd_sound (s45Deg1 u0 v0) (s45Deg2 u1' u0' v1' v0') hv1 hv2 hne
    · rcases d2 with _ | (_ | (⟨u0', v0'⟩ | ⟨u21, u20, v21, v20⟩))
      · exact False.elim hv2
      · exact ⟨hv1, by
          simp only [sieve45Add]; rw [s45_toJ_eq s45Zero trivial]; dsimp only [s45DivA,
              s45DivB]; rw [s45_mumClass_zero, add_zero]⟩
      · exact s45_polyAdd_sound (s45Deg2 u11 u10 v11 v10) (s45Deg1 u0' v0') hv1 hv2 hne
      · revert hne
        unfold sieve45Add; dsimp -zeta only
        cases heq_b : sieve45Div2Eq (u11, u10, v11, v10) (u21, u20, v21, v20) with
        | true =>
          have hd_eq : ((u11, u10, v11, v10) : Sieve45Div2) = (u21, u20, v21, v20) := by
            simp only [sieve45Div2Eq] at heq_b
            cases h1 : Nat.beq u11 u21 <;> rw [h1] at heq_b
            · cases heq_b
            · cases h2' : Nat.beq u10 u20 <;> rw [h2'] at heq_b
              · cases heq_b
              · cases h3 : Nat.beq v11 v21 <;> rw [h3] at heq_b
                · cases heq_b
                · rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2',
                    Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true heq_b]
          dsimp -zeta only
          set _x1 := (u11 * u11) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _x2 := (15 * _x1 + p - (10 * u10) % p + p -
              25 % p) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _x3 := (20 * u11 * u10 + 25 * u11 + 2 * p - (v11 * v11) % p -
              (5 * _x1 % p * u11) % p) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _x4 := (2 * (v10 + p - (u11 * v11) % p)) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _x5 := (p - (2 * v11) % p) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _x6 := (4 * (v10 * v10 + u10 * (v11 * v11 % p) + p -
              (u11 * v10 % p * v11) % p)) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _x7 := (_x2 * _x5) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _x8 := (_x2 * _x4 + _x3 * _x5 + p - (_x7 *
              u11) % p) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set winv := sieve45Inv p ((_x6 * _x8) % p); rw [s45_fNat_eq]; try dsimp -zeta only
          set res := sieve45HarleyDblWit p (u11, u10, v11, v10) winv with hres_def
          change (match res.1.beq p with
              | true => sieve45PolyAdd p (s45Deg2 u11 u10 v11 v10) (s45Deg2 u21 u20 v21 v20)
              | false => s45Div2ToDiv res) ≠ s45Invalid →
            s45Valid p (match res.1.beq p with
              | true => sieve45PolyAdd p (s45Deg2 u11 u10 v11 v10) (s45Deg2 u21 u20 v21 v20)
              | false => s45Div2ToDiv res) ∧
            s45ToJ (match res.1.beq p with
              | true => sieve45PolyAdd p (s45Deg2 u11 u10 v11 v10) (s45Deg2 u21 u20 v21 v20)
              | false => s45Div2ToDiv res) =
              s45ToJ (s45Deg2 u11 u10 v11 v10) + s45ToJ (s45Deg2 u21 u20 v21 v20)
          cases hres_p : res.1.beq p with
          | true =>
            intro hne; exact s45_polyAdd_sound (s45Deg2 u11 u10 v11 v10) (s45Deg2 u21 u20 v21 v20)
              hv1 hv2 hne
          | false =>
            intro _
            have hu1_ne : (sieve45HarleyDblWit p (u11, u10, v11, v10) winv).1 ≠ p :=
                hres_def ▸ s45_ne_of_beq_false hres_p
            have hd2_eq : s45Deg2 u21 u20 v21 v20 = s45Deg2 u11 u10 v11 v10 :=
                congrArg s45Div2ToDiv hd_eq.symm
            rw [hd2_eq, hres_def]
            exact s45_harleyDblWit_sound (u11, u10, v11, v10) winv hv1 hu1_ne
        | false =>
          dsimp -zeta only
          set _z1 := (u11 + p - u21) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _z2 := (u20 + p - u10) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _z3 := (u11 * _z1 + _z2) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _r := (_z2 * _z3 + (_z1 * _z1 % p) * u10) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _w1 := (v11 + p - v21) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _w0 := (v10 + p - v20) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _t := (_w1 * _z1) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set _s1p := (_w1 * _z3 + _w0 * _z1 + p - (_t *
              u11) % p) % p; rw [s45_fNat_eq]; try dsimp -zeta only
          set winv := sieve45Inv p ((_r * _s1p) % p); rw [s45_fNat_eq]; try dsimp -zeta only
          set res := sieve45HarleyWit p (u11, u10, v11, v10) (u21, u20, v21, v20) winv with hres_def
          change (match res.1.beq p with
              | true => sieve45PolyAdd p (s45Deg2 u11 u10 v11 v10) (s45Deg2 u21 u20 v21 v20)
              | false => s45Div2ToDiv res) ≠ s45Invalid →
            s45Valid p (match res.1.beq p with
              | true => sieve45PolyAdd p (s45Deg2 u11 u10 v11 v10) (s45Deg2 u21 u20 v21 v20)
              | false => s45Div2ToDiv res) ∧
            s45ToJ (match res.1.beq p with
              | true => sieve45PolyAdd p (s45Deg2 u11 u10 v11 v10) (s45Deg2 u21 u20 v21 v20)
              | false => s45Div2ToDiv res) =
              s45ToJ (s45Deg2 u11 u10 v11 v10) + s45ToJ (s45Deg2 u21 u20 v21 v20)
          cases hres_p : res.1.beq p with
          | true =>
            intro hne; exact s45_polyAdd_sound (s45Deg2 u11 u10 v11 v10) (s45Deg2 u21 u20 v21 v20)
              hv1 hv2 hne
          | false =>
            intro _
            have hu1_ne : (sieve45HarleyWit p (u11, u10, v11, v10) (u21, u20, v21,
                v20) winv).1 ≠ p := hres_def ▸ s45_ne_of_beq_false hres_p
            rw [hres_def]
            exact s45_harleyWit_sound (u11, u10, v11, v10) (u21, u20, v21, v20) winv hv1 hv2 hu1_ne
  refine ⟨s45Valid p, s45ToJ,
    trivial,
    by rw [s45_toJ_eq s45Zero trivial]; dsimp only [s45DivA, s45DivB]; exact hZero,
    fun x y hy => by
      refine ⟨x.val_lt, y.val_lt, ?_⟩
      dsimp only [s45DivA, s45DivB]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Polynomial.dvd_iff_isRoot,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, hy,
          sub_self],
    fun x y hy hs => by
      have hv : s45Valid p (s45Deg1 x.val y.val) := by
        refine ⟨x.val_lt, y.val_lt, ?_⟩
        dsimp only [s45DivA, s45DivB]
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Polynomial.dvd_iff_isRoot,
          Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, hy,
            sub_self]
      rw [s45_toJ_eq (s45Deg1 x.val y.val) hv]
      apply hClassOf_pt _ x y hy hs
      have hI : j45MumfordIdeal (s45DivA p (s45Deg1 x.val y.val)) (s45DivB p (s45Deg1 x.val y.val))
          = j45PointIdeal x y := by
        dsimp only [j45MumfordIdeal, j45PointIdeal, s45DivA, s45DivB]
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hI]; exact hClassOf _ _ (s45_divA_ne p (s45Deg1 x.val y.val)) (s45_valid_dvd p (s45Deg1
          x.val y.val) hv),
    fun i => by
      have h5m : (((5 % p : Nat) : ZMod p)) = 5 := by simp [ZMod.natCast_mod]
      have hmk : ∀ (x : ZMod p) (xn : Nat) (hx : (xn : ZMod p) = x) (hxn : xn < p)
          (hy : (5 : ZMod p) ^ 2 = (curvePoly45 (ZMod p)).eval x)
          (hs : 2 * (5 : ZMod p) ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
          s45Valid p (s45Deg1 xn (5 % p)) ∧ s45ToJ (s45Deg1 xn (5 % p)) = j45Point x 5 hy hs := by
        intro x xn hx hxn hy hs
        have hv : s45Valid p (s45Deg1 xn (5 % p)) := by
          refine ⟨hxn, Nat.mod_lt 5 hp_pos, ?_⟩
          dsimp only [s45DivA, s45DivB]; rw [hx, h5m, Polynomial.dvd_iff_isRoot,
            Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, hy,
              sub_self]
        refine ⟨hv, ?_⟩
        rw [s45_toJ_eq (s45Deg1 xn (5 % p)) hv]
        apply hClassOf_pt _ x 5 hy hs
        have hI : j45MumfordIdeal (s45DivA p (s45Deg1 xn (5 % p))) (s45DivB p (s45Deg1 xn (5 % p)))
            = j45PointIdeal x 5 := by
          dsimp only [j45MumfordIdeal, j45PointIdeal, s45DivA, s45DivB]; rw [hx, h5m]
        rw [← hI]; exact hClassOf _ _ (s45_divA_ne p (s45Deg1 xn (5 % p))) (s45_valid_dvd p (s45Deg1
            xn (5 % p)) hv)
      fin_cases i
      · exact hmk (-2) ((p - 2 % p) % p) (by
          rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt 2 hp_pos)), ZMod.natCast_self,
            ZMod.natCast_mod, zero_sub]; rfl) (Nat.mod_lt _ hp_pos) _ _
      · exact hmk (-1) ((p - 1 % p) % p) (by
          rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt 1 hp_pos)), ZMod.natCast_self,
            ZMod.natCast_mod, zero_sub, Nat.cast_one]) (Nat.mod_lt _ hp_pos) _ _
      · exact hmk 0 0 (by simp) hp_pos _ _
      · exact hmk 1 (1 % p) (by simp [ZMod.natCast_mod]) (Nat.mod_lt _ hp_pos) _ _,
    s45_valid_inj,
    fun d hv => by
      rcases d with _ | (_ | (⟨_, _⟩ | ⟨_, _, _, _⟩))
      · exact False.elim hv
      · rfl
      · simp [sieve45DivCanonical, Nat.blt_eq, hv.1, hv.2.1]
      · simp [sieve45DivCanonical, Nat.blt_eq, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1],
    s45_valid_neg,
    s45_valid_add,
    s45_harleyWit_sound,
    hNotSq,
    hEvalF⟩

end SingmastersConjecture
