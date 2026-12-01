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

/-!
# Mordell–Weil Sieve Cantor Soundness: List Polynomial Operations and PolyAdd
-/

@[expose] public section

namespace SingmastersConjecture

theorem s45_pEval_trim (p : ℕ) (l : List ℕ) : s45PEval p (sieve45PTrim l) = s45PEval p l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [sieve45PTrim]
    cases htr : sieve45PTrim cs with
    | nil =>
      rw [htr] at ih
      cases h0 : Nat.beq c 0
      · change Polynomial.C (c : ZMod p) + Polynomial.X * 0 =
          Polynomial.C (c : ZMod p) + Polynomial.X * s45PEval p cs; rw [← ih]; simp [s45PEval]
      · change 0 = Polynomial.C (c : ZMod p) + Polynomial.X * s45PEval p cs
        rw [← ih, Nat.eq_of_beq_eq_true h0]; simp [s45PEval]
    | cons _ _ => rw [htr] at ih; simp only [s45PEval, List.foldr_cons] at ih ⊢; rw [ih]

theorem s45_pEval_mod (p : ℕ) (l : List ℕ) : s45PEval p (sieve45PMod p l) = s45PEval p l := by
  simp only [sieve45PMod, s45_pEval_trim]
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, s45PEval, List.foldr_cons] at ih ⊢; rw [ih, ZMod.natCast_mod]

theorem s45_pEval_add (p : ℕ) (a b : List ℕ) :
    s45PEval p (sieve45PAdd p a b) = s45PEval p a + s45PEval p b := by
  induction a generalizing b with
  | nil => simp only [sieve45PAdd]; rw [s45_pEval_mod]; simp [s45PEval]
  | cons x xs ih =>
    cases b with
    | nil => simp only [sieve45PAdd]; rw [s45_pEval_mod]; simp [s45PEval]
    | cons y ys =>
      rw [sieve45PAdd, s45_pEval_trim]
      change Polynomial.C (((x + y) % p : ℕ) : ZMod p) +
          Polynomial.X * s45PEval p (sieve45PAdd p xs ys) =
        (Polynomial.C (x : ZMod p) + Polynomial.X * s45PEval p xs) +
          (Polynomial.C (y : ZMod p) + Polynomial.X * s45PEval p ys)
      rw [ih ys, ZMod.natCast_mod, Nat.cast_add, map_add]; ring

theorem s45_pEval_scale (p s : ℕ) (a : List ℕ) :
    s45PEval p (sieve45PScale p s a) = Polynomial.C (s : ZMod p) * s45PEval p a := by
  simp only [sieve45PScale, s45_pEval_trim]
  induction a with
  | nil => simp [s45PEval]
  | cons c cs ih =>
    simp only [List.map_cons, s45PEval, List.foldr_cons, ZMod.natCast_mod, Nat.cast_mul,
      map_mul] at ih ⊢; rw [ih]; ring

theorem s45_pEval_neg (p : ℕ) (hp : 0 < p) (a : List ℕ) :
    s45PEval p (sieve45PNeg p a) = -s45PEval p a := by
  simp only [sieve45PNeg, s45_pEval_trim]
  induction a with
  | nil => simp [s45PEval]
  | cons c cs ih =>
    simp only [List.map_cons, s45PEval, List.foldr_cons] at ih ⊢
    rw [ih, s45_natCast_neg_mod p hp, map_neg]; ring

theorem s45_pEval_sub (p : ℕ) (hp : 0 < p) (a b : List ℕ) :
    s45PEval p (sieve45PSub p a b) = s45PEval p a - s45PEval p b := by
  simp [sieve45PSub, s45_pEval_add, s45_pEval_neg p hp, sub_eq_add_neg]

theorem s45_pEval_mul (p : ℕ) (a b : List ℕ) :
    s45PEval p (sieve45PMul p a b) = s45PEval p a * s45PEval p b := by
  induction a with
  | nil => simp [sieve45PMul, s45PEval]
  | cons x xs ih =>
    rw [sieve45PMul, s45_pEval_add, s45_pEval_scale]
    change Polynomial.C (x : ZMod p) * s45PEval p b +
        (Polynomial.C ((0 : ℕ) : ZMod p) + Polynomial.X * s45PEval p (sieve45PMul p xs b)) =
      (Polynomial.C (x : ZMod p) + Polynomial.X * s45PEval p xs) * s45PEval p b
    rw [ih, Nat.cast_zero, map_zero, zero_add]; ring

theorem s45_pEval_eq (p : ℕ) (hp : 0 < p) (a b : List ℕ) (h : sieve45PEq p a b = true) :
    s45PEval p a = s45PEval p b := by
  simp only [sieve45PEq] at h
  cases hsub : sieve45PSub p a b with
  | nil => exact sub_eq_zero.mp (by rw [← s45_pEval_sub p hp, hsub]; rfl)
  | cons _ _ => rw [hsub] at h; cases h

theorem s45_pEval_F (p : ℕ) (hp : 0 < p) :
    s45PEval p (sieve45FPoly p) = curvePoly45 (ZMod p) := by
  simp only [sieve45FPoly, s45PEval, List.foldr_cons, List.foldr_nil, curvePoly45, polyF45,
    ZMod.natCast_mod, s45_natCast_neg_mod p hp, Nat.cast_ofNat, Nat.cast_zero, map_zero,
    map_neg, map_ofNat]; ring

private theorem trim_idem (l : List ℕ) : sieve45PTrim (sieve45PTrim l) = sieve45PTrim l := by
  induction l with
  | nil => rfl
  | cons a as iha =>
    simp only [sieve45PTrim]
    cases h : sieve45PTrim as with
    | nil => cases ha0 : Nat.beq a 0 <;> simp [sieve45PTrim, ha0]
    | cons _ _ => rw [h] at iha; simp only [sieve45PTrim] at iha ⊢; rw [iha]

private theorem lt_trim (p : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < p) :
    ∀ x ∈ sieve45PTrim l, x < p := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a as iha =>
    intro x hx; simp only [sieve45PTrim] at hx
    cases h : sieve45PTrim as with
    | nil =>
      rw [h] at hx; cases ha0 : Nat.beq a 0 <;> rw [ha0] at hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hl x List.mem_cons_self
      · cases hx
    | cons _ _ =>
      rw [h] at hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hl x List.mem_cons_self
      · exact iha (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x (h ▸ hx')

private theorem lt_mod (p : ℕ) (hp : 0 < p) (l : List ℕ) : ∀ x ∈ sieve45PMod p l, x < p :=
  lt_trim p _ (fun _ hy => by rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; exact Nat.mod_lt z hp)

theorem s45_mod_idem (p : ℕ) (hp : 0 < p) (l : List ℕ) :
    sieve45PMod p (sieve45PMod p l) = sieve45PMod p l := by
  have hmap : ∀ l', (∀ x ∈ l', x < p) → List.map (· % p) l' = l' := by
    intro l' hl'; induction l' with
    | nil => rfl
    | cons _ _ ih =>
      simp [Nat.mod_eq_of_lt (hl' _ List.mem_cons_self),
        ih (fun y hy => hl' y (List.mem_cons_of_mem _ hy))]
  change sieve45PTrim ((sieve45PMod p l).map (· % p)) = sieve45PMod p l
  rw [hmap _ (lt_mod p hp l)]; exact trim_idem _

theorem s45_pEval_ne_zero_of_mod_cons (p : ℕ) [Fact p.Prime] (c : ℕ) (cs : List ℕ)
    (hmod : sieve45PMod p (c :: cs) = c :: cs) : s45PEval p (c :: cs) ≠ 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have htrim_ne : ∀ l, sieve45PTrim l = l → l ≠ [] → (∀ x ∈ l, x < p) → s45PEval p l ≠ 0 := by
    intro l; induction l with
    | nil => exact fun _ hne => absurd rfl hne
    | cons a as iha =>
      intro htr _ hlt; simp only [sieve45PTrim] at htr
      cases has : sieve45PTrim as with
      | nil =>
        rw [has] at htr
        cases ha0 : Nat.beq a 0 with
        | true => rw [ha0] at htr; cases htr
        | false =>
          rw [ha0] at htr
          have has_nil : as = [] := (List.cons.inj htr).2.symm; subst has_nil
          have ha_ne : a ≠ 0 := fun h0 => by rw [h0] at ha0; cases ha0
          have ha_z : (a : ZMod p) ≠ 0 := fun hz => ha_ne (Nat.eq_zero_of_dvd_of_lt
            ((ZMod.natCast_eq_zero_iff a p).mp hz) (hlt a List.mem_cons_self))
          intro h0; exact ha_z (by simpa [s45PEval] using congrArg (fun f => f.coeff 0) h0)
      | cons b bs =>
        rw [has] at htr; have has_eq : as = b :: bs := (List.cons.inj htr).2.symm
        have hne_as : s45PEval p as ≠ 0 := iha (has_eq ▸ has) (by rw [has_eq]; simp)
          (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        intro h0
        have h0' : Polynomial.C (a : ZMod p) + Polynomial.X * s45PEval p as = 0 := h0
        have hdeg := congrArg Polynomial.natDegree
          (show Polynomial.X * s45PEval p as = -Polynomial.C (a : ZMod p) by
            linear_combination h0')
        rw [Polynomial.natDegree_X_mul hne_as, Polynomial.natDegree_neg, Polynomial.natDegree_C]
          at hdeg; omega
  exact htrim_ne (c :: cs) (by rw [← hmod]; exact trim_idem _) (by simp)
    (by rw [← hmod]; exact lt_mod p hp_pos _)

theorem s45_div_toPoly (p : ℕ) (hp_pos : 0 < p) (d : Sieve45Div) (hd : s45Valid p d) :
    s45PEval p (sieve45DivToPoly p d).1 = s45DivA p d ∧
    s45PEval p (sieve45DivToPoly p d).2 = s45DivB p d := by
  rcases d with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩))
  · exact False.elim hd
  · simp [sieve45DivToPoly, s45PEval, s45DivA, s45DivB]
  · simp only [sieve45DivToPoly]; constructor
    · simp only [s45DivA, s45PEval, List.foldr_cons, List.foldr_nil]
      rw [s45_natCast_neg_mod p hp_pos]; simp [sub_eq_add_neg]; ring
    · rw [s45_pEval_trim]; dsimp only [s45DivB, s45PEval, List.foldr_cons, List.foldr_nil]
      simp only [ZMod.natCast_mod]; ring
  · simp only [sieve45DivToPoly]; constructor
    · dsimp only [s45DivA, s45PEval, List.foldr_cons, List.foldr_nil]
      simp only [ZMod.natCast_mod, Nat.cast_one, map_one]; ring
    · rw [s45_pEval_trim]; dsimp only [s45DivB, s45PEval, List.foldr_cons, List.foldr_nil]
      simp only [ZMod.natCast_mod]; ring

private theorem polyToDiv_len2 (p x : ℕ) (bs : List ℕ) :
    (match ([x, 1] : List ℕ) with
     | [1] => (match bs with | [] => s45Zero | _ => s45Invalid)
     | [a0, 1] => (match bs with
       | [] => s45Deg1 ((p - a0) % p) 0 | [v0] => s45Deg1 ((p - a0) % p) v0 | _ => s45Invalid)
     | [a0, a1, 1] => (match bs with
       | [] => s45Deg2 a1 a0 0 0 | [v0] => s45Deg2 a1 a0 0 v0
       | [v0, v1] => s45Deg2 a1 a0 v1 v0 | _ => s45Invalid)
     | _ => s45Invalid) = (match bs with
       | [] => s45Deg1 ((p - x) % p) 0 | [v0] => s45Deg1 ((p - x) % p) v0 | _ => s45Invalid) := by
  rcases x with _ | (_ | _) <;> rfl

private theorem polyToDiv_len3 (p x y : ℕ) (bs : List ℕ) :
    (match ([x, y, 1] : List ℕ) with
     | [1] => (match bs with | [] => s45Zero | _ => s45Invalid)
     | [a0, 1] => (match bs with
       | [] => s45Deg1 ((p - a0) % p) 0 | [v0] => s45Deg1 ((p - a0) % p) v0 | _ => s45Invalid)
     | [a0, a1, 1] => (match bs with
       | [] => s45Deg2 a1 a0 0 0 | [v0] => s45Deg2 a1 a0 0 v0
       | [v0, v1] => s45Deg2 a1 a0 v1 v0 | _ => s45Invalid)
     | _ => s45Invalid) = (match bs with
       | [] => s45Deg2 y x 0 0 | [v0] => s45Deg2 y x 0 v0
       | [v0, v1] => s45Deg2 y x v1 v0 | _ => s45Invalid) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

theorem s45_polyToDiv_sound (p : ℕ) (hp_pos : 0 < p) (a b : List ℕ)
    (hdvd : s45PEval p a ∣ curvePoly45 (ZMod p) - (s45PEval p b) ^ 2)
    (hne : sieve45PolyToDiv p a b ≠ s45Invalid) :
    s45Valid p (sieve45PolyToDiv p a b) ∧
    s45DivA p (sieve45PolyToDiv p a b) = s45PEval p a ∧
    s45DivB p (sieve45PolyToDiv p a b) = s45PEval p b := by
  unfold sieve45PolyToDiv at hne ⊢; dsimp only at hne ⊢
  generalize ha' : sieve45PMod p a = a' at hne ⊢
  generalize hb' : sieve45PMod p b = b' at hne ⊢
  rw [← (ha' ▸ s45_pEval_mod p a : s45PEval p a' = s45PEval p a),
    ← (hb' ▸ s45_pEval_mod p b : s45PEval p b' = s45PEval p b)] at hdvd ⊢
  have hlt_a : ∀ x ∈ a', x < p := ha' ▸ lt_mod p hp_pos a
  have hlt_b : ∀ x ∈ b', x < p := hb' ▸ lt_mod p hp_pos b
  rcases a' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _⟩⟩⟩⟩
  · exact absurd rfl hne
  · rcases a0 with _ | (_ | a0) <;> try exact absurd rfl hne
    rcases b' with _ | ⟨_, _⟩ <;> [exact ⟨trivial, by simp [s45DivA, s45PEval], by
      simp [s45DivB, s45PEval]⟩; exact absurd rfl hne]
  · rcases a1 with _ | (_ | a1)
    · rcases a0 with _ | (_ | a0) <;> exact absurd rfl hne
    · simp only [zero_add] at hne hdvd ⊢
      try rw [polyToDiv_len2 p a0 b'] at hne ⊢
      have hA : ∀ v0, s45DivA p (s45Deg1 ((p - a0) % p) v0) = s45PEval p [a0, 1] := fun _ => by
        dsimp only [s45DivA, s45PEval, List.foldr_cons, List.foldr_nil]
        rw [s45_natCast_sub (le_of_lt (hlt_a a0 List.mem_cons_self)), ZMod.natCast_self, zero_sub]
        simp [sub_eq_add_neg]; ring
      rcases b' with _ | ⟨v0, _ | ⟨_, _⟩⟩
      · exact ⟨⟨Nat.mod_lt _ hp_pos, hp_pos, by rw [hA 0]; simpa [s45DivB, s45PEval] using hdvd⟩,
          hA 0, by simp [s45DivB, s45PEval]⟩
      · have hB : s45DivB p (s45Deg1 ((p - a0) % p) v0) = s45PEval p [v0] := by
          simp [s45DivB, s45PEval]
        exact ⟨⟨Nat.mod_lt _ hp_pos, hlt_b v0 List.mem_cons_self, by simpa [hA v0, hB] using hdvd⟩,
          hA v0, hB⟩
      · exact absurd rfl hne
    · rcases a0 with _ | (_ | a0) <;> exact absurd rfl hne
  · rcases a2 with _ | (_ | a2)
    · rcases a0 with _ | (_ | a0) <;> rcases a1 with _ | (_ | a1) <;> exact absurd rfl hne
    · simp only [zero_add] at hne hdvd ⊢
      try rw [polyToDiv_len3 p a0 a1 b'] at hne ⊢
      have ha0 := hlt_a a0 List.mem_cons_self
      have ha1 := hlt_a a1 (List.mem_cons_of_mem _ List.mem_cons_self)
      have hA : ∀ v1 v0, s45DivA p (s45Deg2 a1 a0 v1 v0) = s45PEval p [a0, a1, 1] :=
        fun _ _ => by simp [s45DivA, s45PEval]; ring
      rcases b' with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩
      · exact ⟨⟨ha1, ha0, hp_pos, hp_pos, by rw [hA 0 0]; simpa [s45DivB, s45PEval] using hdvd⟩,
          hA 0 0, by simp [s45DivB, s45PEval]⟩
      · have hB : s45DivB p (s45Deg2 a1 a0 0 v0) = s45PEval p [v0] := by simp [s45DivB, s45PEval]
        exact ⟨⟨ha1, ha0, hp_pos, hlt_b v0 List.mem_cons_self, by simpa [hA 0 v0, hB] using hdvd⟩,
          hA 0 v0, hB⟩
      · have hB : s45DivB p (s45Deg2 a1 a0 v1 v0) = s45PEval p [v0, v1] := by
          simp [s45DivB, s45PEval]; ring
        exact ⟨⟨ha1, ha0, hlt_b v1 (List.mem_cons_of_mem _ List.mem_cons_self),
          hlt_b v0 List.mem_cons_self, by simpa [hA v1 v0, hB] using hdvd⟩, hA v1 v0, hB⟩
      · exact absurd rfl hne
    · rcases a0 with _ | (_ | a0) <;> rcases a1 with _ | (_ | a1) <;> exact absurd rfl hne
  · rcases a0 with _ | (_ | a0) <;> rcases a1 with _ | (_ | a1) <;>
      rcases a2 with _ | (_ | a2) <;> exact absurd rfl hne

theorem s45_not_sq (p : ℕ) (hp : Sieve45GoodPrime p) [Fact p.Prime]
    (a : ℕ) (ha : sieve45IsSq p a = false) (W : ZMod p) : W ^ 2 ≠ (a : ZMod p) := by
  have hp_prime : p.Prime := hp.1
  have hp_pos : 0 < p := hp_prime.pos
  have hpowAux : ∀ fuel b e acc, e < 2 ^ fuel →
      ((sieve45PowModAux p fuel b e acc : ℕ) : ZMod p) = (acc : ZMod p) * (b : ZMod p) ^ e := by
    intro fuel; induction fuel with
    | zero => intro b e acc he; obtain rfl : e = 0 := (by omega); simp [sieve45PowModAux]
    | succ f ih =>
      intro b e acc he; simp only [sieve45PowModAux, s45_fNat_eq]
      cases he0 : Nat.beq e 0 with
      | true => obtain rfl : e = 0 := Nat.eq_of_beq_eq_true he0; simp
      | false =>
        have hhalf : e / 2 < 2 ^ f := by rw [pow_succ'] at he; omega
        cases hm : Nat.beq (e % 2) 1 with
        | true =>
          rw [ih ((b * b) % p) (e / 2) ((acc * b) % p) hhalf]
          have hmod := Nat.eq_of_beq_eq_true hm
          conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_add, pow_one, pow_mul]
          simp [ZMod.natCast_mod, sq]; ring
        | false =>
          rw [ih ((b * b) % p) (e / 2) acc hhalf]
          have hmod : e % 2 = 0 := by have := s45_ne_of_beq_false hm; omega
          conv_rhs => rw [show e = 2 * (e / 2) by omega, pow_mul]
          simp [ZMod.natCast_mod, sq]
  intro hW; simp only [sieve45IsSq, s45_fNat_eq] at ha
  cases ha0 : Nat.beq (a % p) 0 with
  | true => rw [ha0] at ha; cases ha
  | false =>
    rw [ha0] at ha
    have hW_ne : W ≠ 0 := fun h0 => by
      have : a % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp (by
        rw [← hW, h0, zero_pow (by norm_num)]))
      rw [this] at ha0; cases ha0
    have heven : 2 * ((p - 1) / 2) = p - 1 := by
      have hodd := hp_prime.eq_two_or_odd.resolve_left hp.2.1; omega
    have hlt_log : (p - 1) / 2 < 2 ^ (Nat.log2 ((p - 1) / 2) + 1) :=
      (Nat.log2_lt (by have := hp_prime.two_le; have := hp.2.1; omega)).mp (Nat.lt_succ_self _)
    have hpm : ((sieve45PowMod p (a % p) ((p - 1) / 2) : ℕ) : ZMod p) = 1 := by
      simp only [sieve45PowMod, s45_fNat_eq]; rw [hpowAux _ _ _ _ hlt_log]
      simp only [ZMod.natCast_mod, Nat.cast_one, one_mul, ← hW, ← pow_mul, heven]
      exact ZMod.pow_card_sub_one_eq_one hW_ne
    have hpm_lt : sieve45PowMod p (a % p) ((p - 1) / 2) < p := by
      have haux_lt : ∀ fuel b e acc, acc < p → sieve45PowModAux p fuel b e acc < p := by
        intro fuel; induction fuel with
        | zero => exact fun _ _ _ h => h
        | succ f ih =>
          intro b e acc hacc; simp only [sieve45PowModAux, s45_fNat_eq]
          cases Nat.beq e 0 with
          | true => exact hacc
          | false =>
            cases Nat.beq (e % 2) 1
            · exact ih _ _ _ hacc
            · exact ih _ _ _ (Nat.mod_lt _ hp_pos)
      simp only [sieve45PowMod, s45_fNat_eq]; exact haux_lt _ _ _ _ (Nat.mod_lt 1 hp_pos)
    have hval := congrArg ZMod.val hpm
    rw [ZMod.val_natCast_of_lt hpm_lt, ZMod.val_one] at hval; rw [hval] at ha; cases ha

theorem s45_evalF_eq (p : ℕ) (hp_pos : 0 < p) (x : ℕ) :
    ((sieve45EvalF p x : ℕ) : ZMod p) = (curvePoly45 (ZMod p)).eval (x : ZMod p) := by
  simp only [sieve45EvalF, s45_fNat_eq, curvePoly45, polyF45, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  have hle : (5 * (x * x % p * x % p)) % p ≤ x * x % p * (x * x % p * x % p) + 4 * x + 5 + p := by
    have := Nat.mod_lt (5 * (x * x % p * x % p)) hp_pos; omega
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
    Nat.cast_ofNat]; ring

/-- Soundness of polynomial Cantor addition `sieve45PolyAdd` over `J45 (ZMod p)`. -/
theorem s45_polyAdd_sound (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (d1 d2 : Sieve45Div) (hv1 : s45Valid p d1) (hv2 : s45Valid p d2)
    (hne : sieve45PolyAdd p d1 d2 ≠ s45Invalid) :
    s45Valid p (sieve45PolyAdd p d1 d2) ∧
    s45ToJ p hp h2 (sieve45PolyAdd p d1 d2) = s45ToJ p hp h2 d1 + s45ToJ p hp h2 d2 := by
  have hp_pos : 0 < p := hp.1.pos
  rcases s45_div_toPoly p hp_pos d1 hv1 with ⟨ha1, hb1⟩
  rcases s45_div_toPoly p hp_pos d2 hv2 with ⟨ha2, hb2⟩
  rcases hp1 : sieve45DivToPoly p d1 with ⟨a1, b1⟩
  rcases hp2 : sieve45DivToPoly p d2 with ⟨a2, b2⟩
  rw [hp1] at ha1 hb1; rw [hp2] at ha2 hb2
  revert hne; unfold sieve45PolyAdd; rw [hp1, hp2]; dsimp -zeta only
  extract_lets F b12 d' s1 s2 s3 a0 num lc0 inv0 okComp am rhs lcr invr ap okRed
  have hd'_idem : sieve45PMod p d' = d' := s45_mod_idem p hp_pos _
  cases hd'_eq : d' with
  | nil => exact fun hne => absurd rfl hne
  | cons d0' ds =>
    rw [hd'_eq] at hd'_idem
    cases hokC : okComp with
    | false => exact fun hne => absurd rfl hne
    | true =>
      dsimp only [okComp] at hokC; rw [hd'_eq] at hokC; simp only [Bool.and_eq_true] at hokC
      clear okComp; clear_value s1 s2 s3
      rcases hokC with ⟨⟨⟨⟨⟨⟨hbez_b, ha1p_b⟩, ha2p_b⟩, hb12p_b⟩, hbraw_b⟩, hqb_b⟩, hinv0_b⟩
      let qnum := (sieve45PDivMod p num (d0' :: ds)).1
      let qr := sieve45PDivMod p qnum a0
      have hd_ne := s45_pEval_ne_zero_of_mod_cons p d0' ds hd'_idem
      have hbez := s45_pEval_eq p hp_pos _ _ hbez_b
      have ha1p := s45_pEval_eq p hp_pos _ _ ha1p_b
      have ha2p := s45_pEval_eq p hp_pos _ _ ha2p_b
      have hb12p := s45_pEval_eq p hp_pos _ _ hb12p_b
      have hbraw := s45_pEval_eq p hp_pos _ _ hbraw_b
      have hqb := s45_pEval_eq p hp_pos _ _ hqb_b
      dsimp only [b12, num, F] at hbez hb12p hbraw
      simp only [s45_pEval_add, s45_pEval_mul, s45_pEval_F p hp_pos, ha1, hb1, ha2, hb2]
        at hbez ha1p ha2p hb12p hbraw hqb
      have ha0_eq : s45PEval p a0 = s45PEval p (sieve45PDivMod p a1 (d0' :: ds)).1 *
          s45PEval p (sieve45PDivMod p a2 (d0' :: ds)).1 := by
        dsimp only [a0]; rw [hd'_eq, s45_pEval_mul]
      rcases s45_comp_sound p hp h2 (s45DivA p d1) (s45DivB p d1) (s45DivA p d2) (s45DivB p d2)
        (s45PEval p (d0' :: ds)) (s45PEval p (sieve45PDivMod p a1 (d0' :: ds)).1)
        (s45PEval p (sieve45PDivMod p a2 (d0' :: ds)).1)
        (s45PEval p (sieve45PDivMod p b12 (d0' :: ds)).1)
        (s45PEval p s1) (s45PEval p s2) (s45PEval p s3) (s45PEval p qnum) (s45PEval p qr.1)
        (s45PEval p a0) (s45PEval p qr.2) (s45_divA_ne p d1) (s45_divA_ne p d2) hd_ne
        (s45_valid_dvd p d1 hv1) (s45_valid_dvd p d2 hv2) hbez ha1p ha2p hb12p
        ha0_eq hbraw hqb with ⟨ha0_ne, ha0_dvd, hclass0⟩
      clear_value b12 d'
      have hinv0_ne : (inv0 : ZMod p) ≠ 0 := fun hz => by
        have h2' : ((lc0 * inv0 : ℕ) : ZMod p) = 1 := by
          rw [← ZMod.natCast_mod, Nat.eq_of_beq_eq_true hinv0_b]; simp
        rw [Nat.cast_mul, hz, mul_zero] at h2'; exact zero_ne_one h2'
      have ham_eq : s45PEval p am = Polynomial.C (inv0 : ZMod p) * s45PEval p a0 :=
        s45_pEval_scale p inv0 a0
      have ham_ne : s45PEval p am ≠ 0 :=
        ham_eq ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hinv0_ne) ha0_ne
      have ham_dvd : s45PEval p am ∣ curvePoly45 (ZMod p) - (s45PEval p qr.2) ^ 2 := by
        rcases ha0_dvd with ⟨q, hq⟩
        have hc : Polynomial.C (inv0 : ZMod p) * Polynomial.C (inv0 : ZMod p)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hinv0_ne, map_one]
        refine ⟨Polynomial.C (inv0 : ZMod p)⁻¹ * q, ?_⟩
        rw [ham_eq, hq]; linear_combination -q * s45PEval p a0 * hc
      have hclass_m : s45MumClass p hp h2 (s45PEval p am) (s45PEval p qr.2) ham_ne ham_dvd =
          s45ToJ p hp h2 d1 + s45ToJ p hp h2 d2 := by
        rw [s45_toJ_eq p hp h2 d1 hv1, s45_toJ_eq p hp h2 d2 hv2, ← hclass0]
        have h1 := s45_mumClass_scale p hp h2 (inv0 : ZMod p) (s45PEval p a0) (s45PEval p qr.2)
          hinv0_ne (ham_eq ▸ ham_ne) (ham_eq ▸ ham_dvd) ha0_ne ha0_dvd
        rw [← h1]; apply s45_mumClass_eq_of_ideal; rw [ham_eq]
      clear_value num lc0 inv0
      dsimp -zeta only; split_ifs with hlen
      · intro hne
        rcases s45_polyToDiv_sound p hp_pos am qr.2 ham_dvd hne with ⟨hv_res, hA_res, hB_res⟩
        refine ⟨hv_res, ?_⟩
        rw [s45_toJ_eq p hp h2 _ hv_res, ← hclass_m]
        apply s45_mumClass_eq_of_ideal; rw [hA_res, hB_res]
      · cases hokR : okRed with
        | false => exact fun hne => absurd rfl hne
        | true =>
          intro hne; dsimp -zeta only at hne ⊢
          dsimp only [okRed] at hokR; rw [hd'_eq] at hokR; simp only [Bool.and_eq_true] at hokR
          rcases hokR with ⟨⟨hinvr_b, hF_b⟩, hbp_b⟩
          have hlc_inv : ((lcr : ZMod p) * (invr : ZMod p)) = 1 := by
            have := congrArg (Nat.cast : ℕ → ZMod p) (Nat.eq_of_beq_eq_true hinvr_b)
            rwa [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at this
          have hlcr_ne : (lcr : ZMod p) ≠ 0 := fun hz => by
            rw [hz, zero_mul] at hlc_inv; exact zero_ne_one hlc_inv
          have hFeq := s45_pEval_eq p hp_pos _ _ hF_b
          have hbpeq := s45_pEval_eq p hp_pos _ _ hbp_b
          dsimp only [rhs, F] at hFeq; rw [hd'_eq] at hFeq
          simp only [s45_pEval_mul, s45_pEval_sub p hp_pos, s45_pEval_F p hp_pos, s45_pEval_add,
            s45_pEval_neg p hp_pos] at hFeq hbpeq
          have haraw_eq : s45PEval p (sieve45PDivMod p rhs am).1 =
              Polynomial.C (lcr : ZMod p) * s45PEval p ap := by
            dsimp only [ap]
            rw [s45_pEval_scale, ← mul_assoc, ← map_mul, hlc_inv, map_one, one_mul]
          dsimp only [rhs, F] at haraw_eq; rw [hd'_eq] at haraw_eq
          rw [haraw_eq, ← sq] at hFeq
          clear okRed; clear_value F lcr invr rhs
          set brem := (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1 a0).2
          have hclass_m' : s45MumClass p hp h2 (s45PEval p am) (s45PEval p brem) ham_ne ham_dvd =
              s45ToJ p hp h2 d1 + s45ToJ p hp h2 d2 := by rw [← hclass_m]
          clear_value qnum qr a0 am ap brem
          have hap_ne : s45PEval p ap ≠ 0 := fun h0 => by
            rw [h0, mul_zero, mul_zero] at hFeq
            have hF0 : curvePoly45 (ZMod p) = (s45PEval p brem) ^ 2 := sub_eq_zero.mp hFeq.symm
            by_cases hb0 : s45PEval p brem = 0
            · rw [hb0, zero_pow (by norm_num)] at hF0; exact s45_curvePoly_ne p hF0
            · have := congrArg Polynomial.natDegree hF0
              rw [s45_degF p, Polynomial.natDegree_pow] at this; omega
          rcases s45_red_sound p hp h2 (s45PEval p am) (s45PEval p brem) (s45PEval p ap)
            (s45PEval p (sieve45PDivMod p (sieve45PNeg p brem) ap).1)
            (s45PEval p (sieve45PDivMod p (sieve45PNeg p brem) ap).2)
            (lcr : ZMod p) hlcr_ne ham_ne hap_ne hFeq hbpeq with ⟨_, hd_p, hclass_p⟩
          rcases s45_polyToDiv_sound p hp_pos ap _ hd_p hne with ⟨hv_res, hA_res, hB_res⟩
          refine ⟨hv_res, ?_⟩
          rw [s45_toJ_eq p hp h2 _ hv_res, ← hclass_m', ← hclass_p]
          apply s45_mumClass_eq_of_ideal; rw [hA_res, hB_res]

end SingmastersConjecture
