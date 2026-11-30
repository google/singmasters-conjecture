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

/-!
# Mordell–Weil Sieve Cantor Soundness: PolyEvalLaws (Pillar 6)

Proves `sieve45_cantor_poly_eval_laws`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Cantor soundness component `sieve45_cantor_poly_eval_laws`. -/
theorem sieve45_cantor_poly_eval_laws (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (pEval : List Nat → Polynomial (ZMod p))
    (hpEval_def : ∀ l, pEval l = List.foldr (fun (c : Nat) acc => Polynomial.C (c : ZMod p) +
      Polynomial.X * acc) 0 l) :
    (∀ a b, pEval (sieve45PAdd p a b) = pEval a + pEval b) ∧
    (∀ s a, pEval (sieve45PScale p s a) = Polynomial.C (s : ZMod p) * pEval a) ∧
    (∀ a, pEval (sieve45PNeg p a) = -pEval a) ∧
    (∀ a b, pEval (sieve45PSub p a b) = pEval a - pEval b) ∧
    (∀ a b, pEval (sieve45PMul p a b) = pEval a * pEval b) ∧
    (∀ a b, sieve45PEq p a b = true → pEval a = pEval b) ∧
    (pEval (sieve45FPoly p) = curvePoly45 (ZMod p)) ∧
    (∀ c cs, sieve45PMod p (c :: cs) = c :: cs → pEval (c :: cs) ≠ 0) ∧
    (∀ l, sieve45PMod p (sieve45PMod p l) = sieve45PMod p l) ∧
    (∀ d : Sieve45Div, (match d with
      | some none => True
      | some (some (Sum.inl (u0, v0))) => u0 < p ∧ v0 < p ∧
          (Polynomial.X - Polynomial.C (u0 : ZMod p)) ∣ curvePoly45 (ZMod p) -
            (Polynomial.C (v0 : ZMod p)) ^ 2
      | some (some (Sum.inr (u1, u0, v1, v0))) => u1 < p ∧ u0 < p ∧ v1 < p ∧ v0 < p ∧
          (Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod p) * Polynomial.X +
            Polynomial.C (u0 : ZMod p)) ∣
            curvePoly45 (ZMod p) - (Polynomial.C (v1 : ZMod p) * Polynomial.X +
              Polynomial.C (v0 : ZMod p)) ^ 2
      | none => False) →
      pEval (sieve45DivToPoly p d).1 = (match d with
        | some none => 1 | some (some (Sum.inl (u0, _))) => Polynomial.X -
          Polynomial.C (u0 : ZMod p)
        | some (some (Sum.inr (u1, u0, _, _))) => Polynomial.X ^ 2 +
          Polynomial.C (u1 : ZMod p) * Polynomial.X + Polynomial.C (u0 : ZMod p)
        | none => 1) ∧
      pEval (sieve45DivToPoly p d).2 = (match d with
        | some none => 0 | some (some (Sum.inl (_, v0))) => Polynomial.C (v0 : ZMod p)
        | some (some (Sum.inr (_, _, v1, v0))) => Polynomial.C (v1 : ZMod p) * Polynomial.X +
          Polynomial.C (v0 : ZMod p)
        | none => 0)) ∧
    (∀ a b : List Nat, pEval a ∣ curvePoly45 (ZMod p) - (pEval b) ^ 2 →
      sieve45PolyToDiv p a b ≠ s45Invalid →
      (match sieve45PolyToDiv p a b with
      | some none => True
      | some (some (Sum.inl (u0, v0))) => u0 < p ∧ v0 < p ∧
          (Polynomial.X - Polynomial.C (u0 : ZMod p)) ∣ curvePoly45 (ZMod p) -
            (Polynomial.C (v0 : ZMod p)) ^ 2
      | some (some (Sum.inr (u1, u0, v1, v0))) => u1 < p ∧ u0 < p ∧ v1 < p ∧ v0 < p ∧
          (Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod p) * Polynomial.X +
            Polynomial.C (u0 : ZMod p)) ∣
            curvePoly45 (ZMod p) - (Polynomial.C (v1 : ZMod p) * Polynomial.X +
              Polynomial.C (v0 : ZMod p)) ^ 2
      | none => False) ∧
      (match sieve45PolyToDiv p a b with
        | some none => 1 | some (some (Sum.inl (u0, _))) => Polynomial.X -
          Polynomial.C (u0 : ZMod p)
        | some (some (Sum.inr (u1, u0, _, _))) => Polynomial.X ^ 2 +
          Polynomial.C (u1 : ZMod p) * Polynomial.X + Polynomial.C (u0 : ZMod p)
        | none => 1) = pEval a ∧
      (match sieve45PolyToDiv p a b with
        | some none => 0 | some (some (Sum.inl (_, v0))) => Polynomial.C (v0 : ZMod p)
        | some (some (Sum.inr (_, _, v1, v0))) => Polynomial.C (v1 : ZMod p) * Polynomial.X +
          Polynomial.C (v0 : ZMod p)
        | none => 0) = pEval b) ∧
    (∀ (a : ℕ), sieve45IsSq p a = false → ∀ W : ZMod p, W ^ 2 ≠ (a : ZMod p)) ∧
    (∀ x : ℕ, ((sieve45EvalF p x : ℕ) : ZMod p) = (curvePoly45 (ZMod p)).eval (x : ZMod p)) :=
  by
  have _ := h2
  have hp_pos : 0 < p := hp.1.pos
  let s45PEval (p : ℕ) : List Nat → Polynomial (ZMod p) :=
    List.foldr (fun c acc => Polynomial.C (c : ZMod p) + Polynomial.X * acc) 0
  have s45_pEval_trim (p : ℕ) (l : List Nat) : s45PEval p (sieve45PTrim l) = s45PEval p l := by
    induction l with
    | nil => rfl
    | cons c cs ih =>
      simp only [sieve45PTrim]
      cases htr : sieve45PTrim cs with
      | nil =>
        rw [htr] at ih
        cases h0 : Nat.beq c 0 with
        | true =>
          have hc0 : c = 0 := Nat.eq_of_beq_eq_true h0
          change 0 = Polynomial.C (c : ZMod p) + Polynomial.X * s45PEval p cs
          rw [← ih, hc0]; simp [s45PEval]
        | false =>
          change Polynomial.C (c : ZMod p) + Polynomial.X * 0 = Polynomial.C (c : ZMod p) +
              Polynomial.X * s45PEval p cs
          rw [← ih]; simp [s45PEval]
      | cons x xs => rw [htr] at ih; simp only [s45PEval, List.foldr_cons] at ih ⊢; rw [ih]
  have s45_pEval_mod (p : ℕ) (l : List Nat) : s45PEval p (sieve45PMod p l) = s45PEval p l := by
    simp only [sieve45PMod, s45_pEval_trim]
    induction l with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, s45PEval, List.foldr_cons] at ih ⊢; rw [ih,
      ZMod.natCast_mod]
  have s45_pEval_add (p : ℕ) (a b : List Nat) :
      s45PEval p (sieve45PAdd p a b) = s45PEval p a + s45PEval p b := by
    induction a generalizing b with
    | nil => simp only [sieve45PAdd]; rw [s45_pEval_mod]; simp [s45PEval]
    | cons x xs ih =>
      cases b with
      | nil => simp only [sieve45PAdd]; rw [s45_pEval_mod]; simp [s45PEval]
      | cons y ys =>
        rw [sieve45PAdd, s45_pEval_trim]
        change Polynomial.C (((x + y) % p : Nat) : ZMod p) + Polynomial.X *
            s45PEval p (sieve45PAdd p xs ys) =
          (Polynomial.C (x : ZMod p) + Polynomial.X * s45PEval p xs) + (Polynomial.C (y : ZMod p) +
            Polynomial.X * s45PEval p ys)
        rw [ih ys, ZMod.natCast_mod, Nat.cast_add, map_add]; ring
  have s45_pEval_scale (p s : ℕ) (a : List Nat) :
      s45PEval p (sieve45PScale p s a) = Polynomial.C (s : ZMod p) * s45PEval p a := by
    simp only [sieve45PScale, s45_pEval_trim]
    induction a with
    | nil => simp [s45PEval]
    | cons c cs ih =>
      simp only [List.map_cons, s45PEval, List.foldr_cons, ZMod.natCast_mod, Nat.cast_mul,
          map_mul] at ih ⊢
      rw [ih]; ring
  have s45_pEval_neg (p : ℕ) (hp : 0 < p) (a : List Nat) :
      s45PEval p (sieve45PNeg p a) = -s45PEval p a := by
    simp only [sieve45PNeg, s45_pEval_trim]
    induction a with
    | nil => simp [s45PEval]
    | cons c cs ih =>
      simp only [List.map_cons, s45PEval, List.foldr_cons] at ih ⊢
      have hsub : (((p - c % p) % p : Nat) : ZMod p) = -(c : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt c hp)), ZMod.natCast_self,
            ZMod.natCast_mod, zero_sub]
      rw [ih, hsub, map_neg]; ring
  have s45_pEval_sub (p : ℕ) (hp : 0 < p) (a b : List Nat) :
      s45PEval p (sieve45PSub p a b) = s45PEval p a - s45PEval p b := by
    simp [sieve45PSub, s45_pEval_add, s45_pEval_neg p hp, sub_eq_add_neg]
  have s45_pEval_mul (p : ℕ) (a b : List Nat) :
      s45PEval p (sieve45PMul p a b) = s45PEval p a * s45PEval p b := by
    induction a with
    | nil => simp [sieve45PMul, s45PEval]
    | cons x xs ih =>
      rw [sieve45PMul, s45_pEval_add, s45_pEval_scale]
      change Polynomial.C (x : ZMod p) * s45PEval p b +
        (Polynomial.C ((0 : Nat) : ZMod p) + Polynomial.X * s45PEval p (sieve45PMul p xs b)) =
        (Polynomial.C (x : ZMod p) + Polynomial.X * s45PEval p xs) * s45PEval p b
      rw [ih, Nat.cast_zero, map_zero, zero_add]; ring
  have s45_pEval_eq (p : ℕ) (hp : 0 < p) (a b : List Nat) (h : sieve45PEq p a b = true) :
      s45PEval p a = s45PEval p b := by
    simp only [sieve45PEq] at h
    cases hsub : sieve45PSub p a b with
    | nil => exact sub_eq_zero.mp (by rw [← s45_pEval_sub p hp, hsub]; rfl)
    | cons _ _ => rw [hsub] at h; cases h
  have s45_pEval_F (p : ℕ) (hp : 0 < p) :
      s45PEval p (sieve45FPoly p) = curvePoly45 (ZMod p) := by
    simp only [sieve45FPoly, s45PEval, List.foldr_cons, List.foldr_nil, curvePoly45, polyF45]
    have hsub : (((p - 25 % p) % p : Nat) : ZMod p) = -(25 : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt 25 hp)), ZMod.natCast_self,
          ZMod.natCast_mod, Nat.cast_ofNat, zero_sub]
    simp only [ZMod.natCast_mod, hsub, Nat.cast_ofNat, Nat.cast_zero, map_zero, map_neg,
        map_ofNat]; ring
  have s45_deg2_monic {p : ℕ} [Fact p.Prime] (u1 u0 : ZMod p) :
      (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).Monic := by
    rw [add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have s45_deg2_natDeg {p : ℕ} [Fact p.Prime] (u1 u0 : ZMod p) :
      (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0).natDegree = 2 := by
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by compute_degree!)]; simp
  have s45_deg1_lt2 {p : ℕ} [Fact p.Prime] (v1 v0 : ZMod p) :
      (Polynomial.C v1 * Polynomial.X + Polynomial.C v0).natDegree < 2 := by
    compute_degree!
  have s45_deg3_lt4 {p : ℕ} [Fact p.Prime] (c3 c2 c1 c0 : ZMod p) :
      (Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree < 4 := by
    compute_degree!
  have s45_fNat_eq {α : Type} (n : Nat) (k : Nat → α) : sieve45FNat n k = k n := by
    cases n <;> rfl
  have s45_trim_idem (l : List Nat) : sieve45PTrim (sieve45PTrim l) = sieve45PTrim l := by
    induction l with
    | nil => rfl
    | cons a as iha =>
      simp only [sieve45PTrim]
      cases h : sieve45PTrim as with
      | nil => cases ha0 : Nat.beq a 0 <;> simp [sieve45PTrim, ha0]
      | cons b bs =>
        rw [h] at iha
        simp only [sieve45PTrim] at iha ⊢
        rw [iha]
  have s45_lt_trim (p : ℕ) (l : List Nat) (hl : ∀ x ∈ l, x < p) :
      ∀ x ∈ sieve45PTrim l, x < p := by
    induction l with
    | nil => intro x hx; cases hx
    | cons a as iha =>
      intro x hx; simp only [sieve45PTrim] at hx
      cases h : sieve45PTrim as with
      | nil =>
        rw [h] at hx; cases ha0 : Nat.beq a 0 <;> rw [ha0] at hx
        · simp only [List.mem_singleton] at hx; subst hx; exact hl x List.mem_cons_self
        · cases hx
      | cons b bs =>
        rw [h] at hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl x List.mem_cons_self
        · exact iha (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x (h ▸ hx')
  have s45_pEval_ne_zero_of_mod_cons (p : ℕ) [Fact p.Prime] (c : Nat) (cs : List Nat)
      (hmod : sieve45PMod p (c :: cs) = c :: cs) : s45PEval p (c :: cs) ≠ 0 := by
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have htrim_ne : ∀ l, sieve45PTrim l = l → l ≠ [] → (∀ x ∈ l, x < p) → s45PEval p l ≠ 0 := by
      intro l; induction l with
      | nil => intro _ hne; exact absurd rfl hne
      | cons a as iha =>
        intro htr _ hlt
        simp only [sieve45PTrim] at htr
        cases has : sieve45PTrim as with
        | nil =>
          rw [has] at htr
          cases ha0 : Nat.beq a 0 with
          | true => rw [ha0] at htr; cases htr
          | false =>
            rw [ha0] at htr
            have has_nil : as = [] := (List.cons.inj htr).2.symm
            subst has_nil
            have ha_ne : a ≠ 0 := fun h0 => by rw [h0] at ha0; cases ha0
            have ha_z : (a : ZMod p) ≠ 0 := by
              intro hz; have hd := (ZMod.natCast_eq_zero_iff a p).mp hz
              exact ha_ne (Nat.eq_zero_of_dvd_of_lt hd (hlt a List.mem_cons_self))
            intro h0; have hc0 := congrArg (fun f => f.coeff 0) h0
            exact ha_z (by simpa [s45PEval] using hc0)
        | cons b bs =>
          rw [has] at htr
          have has_eq : as = b :: bs := (List.cons.inj htr).2.symm
          have hne_as : s45PEval p as ≠ 0 := iha (has_eq ▸ has) (by rw [has_eq]; simp)
            (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
          intro h0
          have : Polynomial.X * s45PEval p as = -Polynomial.C (a : ZMod p) := by
            have h1 : Polynomial.C (a : ZMod p) + Polynomial.X * s45PEval p as = 0 := h0
            linear_combination h1
          have hdeg := congrArg Polynomial.natDegree this
          rw [Polynomial.natDegree_X_mul hne_as, Polynomial.natDegree_neg,
              Polynomial.natDegree_C] at hdeg
          omega
    have htr_eq : sieve45PTrim (c :: cs) = c :: cs := by rw [← hmod]; exact s45_trim_idem _
    have hlt_eq : ∀ x ∈ c :: cs, x < p := by
      rw [← hmod]
      exact s45_lt_trim p _ (fun y hy => by
        rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
        exact Nat.mod_lt z hp_pos)
    exact htrim_ne (c :: cs) htr_eq (by simp) hlt_eq
  have s45_ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
    intro heq; subst heq; rw [Nat.beq_refl] at h; cases h
  have s45_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
    cases hb : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  have s45_fNat_apply {α : Type} {P : α → Prop} (n : Nat) (k : Nat → α)
      (h : ∀ x, x = n → P (k x)) : P (sieve45FNat n k) := by
    rw [s45_fNat_eq]; exact h n rfl
  have s45_lt_mod (p : ℕ) (hp : 0 < p) (l : List Nat) :
      ∀ x ∈ sieve45PMod p l, x < p :=
    s45_lt_trim p _ (fun y hy => by
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      exact Nat.mod_lt z hp)
  have s45_mod_idem (p : ℕ) (hp : 0 < p) (l : List Nat) :
      sieve45PMod p (sieve45PMod p l) = sieve45PMod p l := by
    have hmap : ∀ l', (∀ x ∈ l', x < p) → List.map (· % p) l' = l' := by
      intro l' hl'; induction l' with
      | nil => rfl
      | cons a as ih =>
        simp [Nat.mod_eq_of_lt (hl' a List.mem_cons_self),
          ih (fun y hy => hl' y (List.mem_cons_of_mem _ hy))]
    change sieve45PTrim ((sieve45PMod p l).map (· % p)) = sieve45PMod p l
    rw [hmap _ (s45_lt_mod p hp l)]
    exact s45_trim_idem _
  let s45DivA (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
    | some none => 1
    | some (some (Sum.inl (u0, _))) => Polynomial.X - Polynomial.C (u0 : ZMod q)
    | some (some (Sum.inr (u1, u0, _, _))) => Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod q) *
      Polynomial.X + Polynomial.C (u0 : ZMod q)
    | none => 1
  let s45DivB (q : ℕ) (d : Sieve45Div) : Polynomial (ZMod q) := match d with
    | some none => 0
    | some (some (Sum.inl (_, v0))) => Polynomial.C (v0 : ZMod q)
    | some (some (Sum.inr (_, _, v1, v0))) => Polynomial.C (v1 : ZMod q) * Polynomial.X +
      Polynomial.C (v0 : ZMod q)
    | none => 0
  let s45Valid (q : ℕ) (d : Sieve45Div) : Prop := match d with
    | some none => True
    | some (some (Sum.inl (u0, v0))) => u0 < q ∧ v0 <
      q ∧ s45DivA q (s45Deg1 u0 v0) ∣ curvePoly45 (ZMod q) - (s45DivB q (s45Deg1 u0 v0)) ^ 2
    | some (some (Sum.inr (u1, u0, v1, v0))) => u1 < q ∧ u0 < q ∧ v1 < q ∧ v0 < q ∧
        s45DivA q (s45Deg2 u1 u0 v1 v0) ∣ curvePoly45 (ZMod q) -
          (s45DivB q (s45Deg2 u1 u0 v1 v0)) ^ 2
    | none => False
  have s45_div_toPoly (p : ℕ) (hp_pos : 0 < p) (d : Sieve45Div) (hd : s45Valid p d) :
      s45PEval p (sieve45DivToPoly p d).1 = s45DivA p d ∧
      s45PEval p (sieve45DivToPoly p d).2 = s45DivB p d := by
    rcases d with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩))
    · exact False.elim hd
    · simp [sieve45DivToPoly, s45PEval, s45DivA, s45DivB]
    · simp only [sieve45DivToPoly, s45_pEval_trim]
      simp only [s45DivA, s45DivB, s45PEval, List.foldr_cons, List.foldr_nil]
      constructor
      · have hsub : (((p - u0 % p) % p : Nat) : ZMod p) = -(u0 : ZMod p) := by
          rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt u0 hp_pos)), ZMod.natCast_self,
            ZMod.natCast_mod, zero_sub]
        rw [hsub]; simp [sub_eq_add_neg]; ring
      · simp [ZMod.natCast_mod]
    · simp only [sieve45DivToPoly, s45_pEval_trim]
      simp only [s45DivA, s45DivB, s45PEval, List.foldr_cons, List.foldr_nil]
      constructor <;> simp [ZMod.natCast_mod] <;> ring
  have s45_polyToDiv_sound (p : ℕ) (hp_pos : 0 < p) (a b : List Nat)
      (hdvd : s45PEval p a ∣ curvePoly45 (ZMod p) - (s45PEval p b) ^ 2)
      (hne : sieve45PolyToDiv p a b ≠ s45Invalid) :
      s45Valid p (sieve45PolyToDiv p a b) ∧
      s45DivA p (sieve45PolyToDiv p a b) = s45PEval p a ∧
      s45DivB p (sieve45PolyToDiv p a b) = s45PEval p b := by
    unfold sieve45PolyToDiv at hne ⊢
    dsimp only at hne ⊢
    generalize ha' : sieve45PMod p a = a' at hne ⊢
    generalize hb' : sieve45PMod p b = b' at hne ⊢
    have hpa : s45PEval p a' = s45PEval p a := by rw [← ha', s45_pEval_mod]
    have hpb : s45PEval p b' = s45PEval p b := by rw [← hb', s45_pEval_mod]
    rw [← hpa, ← hpb] at hdvd ⊢
    have hlt_a : ∀ x ∈ a', x < p := ha' ▸ s45_lt_mod p hp_pos a
    have hlt_b : ∀ x ∈ b', x < p := hb' ▸ s45_lt_mod p hp_pos b
    rcases a' with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
    · exact absurd rfl hne
    · rcases a0 with _ | (_ | a0)
      · exact absurd rfl hne
      · rcases b' with _ | ⟨_, _⟩
        · refine ⟨trivial, ?_, ?_⟩ <;> simp [s45DivA, s45DivB, s45PEval]
        · exact absurd rfl hne
      · exact absurd rfl hne
    · rcases a1 with _ | (_ | a1)
      · rcases a0 with _ | (_ | a0) <;> exact absurd rfl hne
      · have hred1 : ∀ (x : Nat) (bs : List Nat),
            (match ([x, 1] : List Nat) with
             | [1] => match bs with | [] => s45Zero | _ => s45Invalid
             | [a0, 1] => match bs with
               | [] => s45Deg1 ((p - a0) % p) 0
               | [v0] => s45Deg1 ((p - a0) % p) v0
               | _ => s45Invalid
             | [a0, a1, 1] => match bs with
               | [] => s45Deg2 a1 a0 0 0
               | [v0] => s45Deg2 a1 a0 0 v0
               | [v0, v1] => s45Deg2 a1 a0 v1 v0
               | _ => s45Invalid
             | _ => s45Invalid) =
            (match bs with
             | [] => s45Deg1 ((p - x) % p) 0
             | [v0] => s45Deg1 ((p - x) % p) v0
             | _ => s45Invalid) := fun x bs => by rcases x with _ | (_ | _) <;> rfl
        simp only [zero_add] at hne hdvd ⊢
        try rw [hred1 a0 b'] at hne ⊢
        have ha0 : a0 < p := hlt_a a0 List.mem_cons_self
        have hsub : ((((p - a0) % p : Nat) : ZMod p)) = -(a0 : ZMod p) := by
          rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt ha0), ZMod.natCast_self, zero_sub]
        have hA : ∀ v0, s45DivA p (s45Deg1 ((p - a0) % p) v0) = s45PEval p [a0, 1] := fun _ => by
          dsimp only [s45DivA, s45PEval, List.foldr_cons, List.foldr_nil]
          rw [hsub]; simp [sub_eq_add_neg]; ring
        rcases b' with _ | ⟨v0, _ | ⟨_, _⟩⟩
        · dsimp only [s45Valid]
          refine ⟨⟨Nat.mod_lt _ hp_pos, hp_pos, ?_⟩, hA 0, ?_⟩
          · rw [hA 0]; simpa [s45DivB, s45PEval] using hdvd
          · simp [s45DivB, s45PEval]
        · have hv0 : v0 < p := hlt_b v0 List.mem_cons_self
          have hB : s45DivB p (s45Deg1 ((p - a0) % p) v0) = s45PEval p [v0] := by
            simp [s45DivB, s45PEval]
          dsimp only [s45Valid]
          refine ⟨⟨Nat.mod_lt _ hp_pos, hv0, ?_⟩, hA v0, hB⟩
          simpa [hA v0, hB] using hdvd
        · exact absurd rfl hne
      · rcases a0 with _ | (_ | a0) <;> exact absurd rfl hne
    · rcases a2 with _ | (_ | a2)
      · rcases a0 with _ | (_ | a0) <;> rcases a1 with _ | (_ | a1) <;> exact absurd rfl hne
      · have hred2 : ∀ (x y : Nat) (bs : List Nat),
            (match ([x, y, 1] : List Nat) with
             | [1] => match bs with | [] => s45Zero | _ => s45Invalid
             | [a0, 1] => match bs with
               | [] => s45Deg1 ((p - a0) % p) 0
               | [v0] => s45Deg1 ((p - a0) % p) v0
               | _ => s45Invalid
             | [a0, a1, 1] => match bs with
               | [] => s45Deg2 a1 a0 0 0
               | [v0] => s45Deg2 a1 a0 0 v0
               | [v0, v1] => s45Deg2 a1 a0 v1 v0
               | _ => s45Invalid
             | _ => s45Invalid) =
            (match bs with
             | [] => s45Deg2 y x 0 0
             | [v0] => s45Deg2 y x 0 v0
             | [v0, v1] => s45Deg2 y x v1 v0
             | _ => s45Invalid) := fun x y bs => by rcases x with _ | (_ | _) <;> rcases y with _
               | (_ | _) <;> rfl
        simp only [zero_add] at hne hdvd ⊢
        try rw [hred2 a0 a1 b'] at hne ⊢
        have ha0 : a0 < p := hlt_a a0 List.mem_cons_self
        have ha1 : a1 < p := hlt_a a1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hA : ∀ v1 v0, s45DivA p (s45Deg2 a1 a0 v1 v0) = s45PEval p [a0, a1, 1] :=
            fun _ _ => by simp [s45DivA, s45PEval]; ring
        rcases b' with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩
        · dsimp only [s45Valid]
          refine ⟨⟨ha1, ha0, hp_pos, hp_pos, ?_⟩, hA 0 0, ?_⟩
          · rw [hA 0 0]; simpa [s45DivB, s45PEval] using hdvd
          · simp [s45DivB, s45PEval]
        · have hv0 : v0 < p := hlt_b v0 List.mem_cons_self
          have hB : s45DivB p (s45Deg2 a1 a0 0 v0) = s45PEval p [v0] := by simp [s45DivB, s45PEval]
          dsimp only [s45Valid]
          refine ⟨⟨ha1, ha0, hp_pos, hv0, ?_⟩, hA 0 v0, hB⟩
          simpa [hA 0 v0, hB] using hdvd
        · have hv0 : v0 < p := hlt_b v0 List.mem_cons_self
          have hv1 : v1 < p := hlt_b v1 (List.mem_cons_of_mem _ List.mem_cons_self)
          have hB : s45DivB p (s45Deg2 a1 a0 v1 v0) = s45PEval p [v0, v1] := by
            simp [s45DivB, s45PEval]; ring
          dsimp only [s45Valid]
          refine ⟨⟨ha1, ha0, hv1, hv0, ?_⟩, hA v1 v0, hB⟩
          simpa [hA v1 v0, hB] using hdvd
        · exact absurd rfl hne
      · rcases a0 with _ | (_ | a0) <;> rcases a1 with _ | (_ | a1) <;> exact absurd rfl hne
    · rcases a0 with _ | (_ | a0) <;> rcases a1 with _ | (_ | a1) <;> rcases a2 with _ | (_
        | a2) <;> exact absurd rfl hne
  have s45_not_sq (p : ℕ) (hp : Sieve45GoodPrime p) [Fact p.Prime]
      (a : ℕ) (ha : sieve45IsSq p a = false) (W : ZMod p) : W ^ 2 ≠ (a : ZMod p) := by
    have hp_prime : p.Prime := hp.1
    have hp2 : p ≠ 2 := hp.2.1
    have hp_pos : 0 < p := hp_prime.pos
    have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hpowAux : ∀ fuel b e acc, e < 2 ^ fuel →
        ((sieve45PowModAux p fuel b e acc : Nat) : ZMod p) = (acc : ZMod p) * (b : ZMod p) ^ e := by
      intro fuel; induction fuel with
      | zero => intro b e acc he; have he0 : e = 0 := (by omega); subst he0; simp [sieve45PowModAux]
      | succ f ih =>
        intro b e acc he
        simp only [sieve45PowModAux, s45_fNat_eq]
        cases he0 : Nat.beq e 0 with
        | true => have : e = 0 := Nat.eq_of_beq_eq_true he0; subst this; simp
        | false =>
          have hhalf : e / 2 < 2 ^ f := by rw [pow_succ'] at he; omega
          cases hm : Nat.beq (e % 2) 1 with
          | true =>
            rw [ih ((b * b) % p) (e / 2) ((acc * b) % p) hhalf]
            have hmod : e % 2 = 1 := Nat.eq_of_beq_eq_true hm
            have hdiv : e = 2 * (e / 2) + 1 := by omega
            conv_rhs => rw [hdiv, pow_add, pow_one, pow_mul]
            simp [ZMod.natCast_mod, sq]; ring
          | false =>
            rw [ih ((b * b) % p) (e / 2) acc hhalf]
            have hmod : e % 2 = 0 := by have := s45_ne_of_beq_false hm; omega
            have hdiv : e = 2 * (e / 2) := by omega
            conv_rhs => rw [hdiv, pow_mul]
            simp [ZMod.natCast_mod, sq]
    intro hW
    simp only [sieve45IsSq, s45_fNat_eq] at ha
    cases ha0 : Nat.beq (a % p) 0 with
    | true => rw [ha0] at ha; cases ha
    | false =>
      rw [ha0] at ha
      have ha_ne_z : (a : ZMod p) ≠ 0 := by
        intro hz
        have : a % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp hz)
        rw [this] at ha0; cases ha0
      have hW_ne : W ≠ 0 := fun h0 => ha_ne_z (by rw [← hW, h0, zero_pow (by norm_num)])
      have heven : 2 * ((p - 1) / 2) = p - 1 := by
        have hodd := hp_prime.eq_two_or_odd.resolve_left hp2; omega
      have hflt : (a : ZMod p) ^ ((p - 1) / 2) = 1 := by
        rw [← hW, ← pow_mul, heven]; exact ZMod.pow_card_sub_one_eq_one hW_ne
      have hlt_log : (p - 1) / 2 < 2 ^ (Nat.log2 ((p - 1) / 2) + 1) :=
        (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have hpm : ((sieve45PowMod p (a % p) ((p - 1) / 2) : Nat) : ZMod p) = 1 := by
        simp only [sieve45PowMod, s45_fNat_eq]
        rw [hpowAux _ _ _ _ hlt_log]
        simp only [ZMod.natCast_mod, Nat.cast_one, one_mul]; exact hflt
      have hpm_lt : sieve45PowMod p (a % p) ((p - 1) / 2) < p := by
        have haux_lt : ∀ fuel b e acc, acc < p → sieve45PowModAux p fuel b e acc < p := by
          intro fuel; induction fuel with
          | zero => intro _ _ _ hacc; exact hacc
          | succ f ih =>
            intro b e acc hacc; simp only [sieve45PowModAux, s45_fNat_eq]
            cases Nat.beq e 0
            · cases Nat.beq (e % 2) 1
              · exact ih _ _ _ hacc
              · exact ih _ _ _ (Nat.mod_lt _ hp_pos)
            · exact hacc
        simp only [sieve45PowMod, s45_fNat_eq]
        exact haux_lt _ _ _ _ (Nat.mod_lt 1 hp_pos)
      have hval := congrArg ZMod.val hpm
      rw [ZMod.val_natCast_of_lt hpm_lt, ZMod.val_one] at hval
      rw [hval] at ha; cases ha
  have s45_evalF_eq (p : ℕ) (hp_pos : 0 < p) (x : ℕ) :
      ((sieve45EvalF p x : ℕ) : ZMod p) = (curvePoly45 (ZMod p)).eval (x : ZMod p) := by
    simp only [sieve45EvalF, s45_fNat_eq, curvePoly45, polyF45, Polynomial.eval_mul,
        Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    have hle : (5 * (x * x % p * x % p)) % p ≤ x * x % p * (x * x % p * x % p) + 4 * x + 5 + p := by
      have := Nat.mod_lt (5 * (x * x % p * x % p)) hp_pos; omega
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
        Nat.cast_ofNat]
    ring
  have hpE : ∀ l, pEval l = s45PEval p l := hpEval_def
  refine ⟨fun a b => by rw [hpE, hpE, hpE]; exact s45_pEval_add p a b,
    fun s a => by rw [hpE, hpE]; exact s45_pEval_scale p s a,
    fun a => by rw [hpE, hpE]; exact s45_pEval_neg p hp_pos a,
    fun a b => by rw [hpE, hpE, hpE]; exact s45_pEval_sub p hp_pos a b,
    fun a b => by rw [hpE, hpE, hpE]; exact s45_pEval_mul p a b,
    fun a b h => by rw [hpE, hpE]; exact s45_pEval_eq p hp_pos a b h,
    by rw [hpE]; exact s45_pEval_F p hp_pos,
    fun c cs h => by rw [hpE]; exact s45_pEval_ne_zero_of_mod_cons p c cs h,
    fun l => s45_mod_idem p hp_pos l,
    fun d hd => by rw [hpE, hpE]; exact s45_div_toPoly p hp_pos d hd,
    fun a b hdvd hne => by
      rw [hpE, hpE] at hdvd ⊢
      exact s45_polyToDiv_sound p hp_pos a b hdvd hne,
    s45_not_sq p hp,
    s45_evalF_eq p hp_pos⟩

end SingmastersConjecture
