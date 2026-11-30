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
# Mordell–Weil Sieve Cantor Soundness: PolyAddSound (Pillar 6)

Proves `sieve45_cantor_poly_add_sound`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Cantor soundness component `sieve45_cantor_poly_add_sound`. -/
theorem sieve45_cantor_poly_add_sound (p : ℕ) (hp : Sieve45GoodPrime p)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (toClass : ∀ (a b : Polynomial (ZMod p)), a ≠ 0 →
      a ∣ curvePoly45 (ZMod p) - b ^ 2 → J45 (ZMod p))
    (hv_iff : ∀ d, valid d ↔ match d with
      | some none => True
      | some (some (Sum.inl (u0, v0))) => u0 < p ∧ v0 < p ∧
          (Polynomial.X - Polynomial.C (u0 : ZMod p)) ∣ curvePoly45 (ZMod p) -
            (Polynomial.C (v0 : ZMod p)) ^ 2
      | some (some (Sum.inr (u1, u0, v1, v0))) => u1 < p ∧ u0 < p ∧ v1 < p ∧ v0 < p ∧
          (Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod p) * Polynomial.X +
            Polynomial.C (u0 : ZMod p)) ∣
            curvePoly45 (ZMod p) - (Polynomial.C (v1 : ZMod p) * Polynomial.X +
              Polynomial.C (v0 : ZMod p)) ^ 2
      | none => False)
    (htoJ0 : ∀ h1 hd, toJ s45Zero = toClass 1 0 h1 hd)
    (htoJ1 : ∀ u0 v0 (_ : u0 < p) (_ : v0 < p) ha hd,
      toJ (s45Deg1 u0 v0) = toClass (Polynomial.X -
        Polynomial.C (u0 : ZMod p)) (Polynomial.C (v0 : ZMod p)) ha hd)
    (htoJ2 : ∀ u1 u0 v1 v0 (_ : u1 < p) (_ : u0 < p) (_ : v1 < p) (_ : v0 < p) ha hd,
      toJ (s45Deg2 u1 u0 v1 v0) =
        toClass (Polynomial.X ^ 2 + Polynomial.C (u1 : ZMod p) * Polynomial.X +
          Polynomial.C (u0 : ZMod p))
          (Polynomial.C (v1 : ZMod p) * Polynomial.X + Polynomial.C (v0 : ZMod p)) ha hd)
    (pEval : List Nat → Polynomial (ZMod p))
    (hpEval_def : ∀ l, pEval l = List.foldr (fun (c : Nat) acc => Polynomial.C (c : ZMod p) +
      Polynomial.X * acc) 0 l)
    (hpAdd : ∀ a b, pEval (sieve45PAdd p a b) = pEval a + pEval b)
    (hpScale : ∀ s a, pEval (sieve45PScale p s a) = Polynomial.C (s : ZMod p) * pEval a)
    (hpNeg : ∀ a, pEval (sieve45PNeg p a) = -pEval a)
    (hpSub : ∀ a b, pEval (sieve45PSub p a b) = pEval a - pEval b)
    (hpMul : ∀ a b, pEval (sieve45PMul p a b) = pEval a * pEval b)
    (hpEq : ∀ a b, sieve45PEq p a b = true → pEval a = pEval b)
    (hpF : pEval (sieve45FPoly p) = curvePoly45 (ZMod p))
    (hpConsNe : ∀ c cs, sieve45PMod p (c :: cs) = c :: cs → pEval (c :: cs) ≠ 0)
    (hpModIdem : ∀ l, sieve45PMod p (sieve45PMod p l) = sieve45PMod p l)
    (hDivToPoly : ∀ d : Sieve45Div, valid d →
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
        | none => 0))
    (hPolyToDiv : ∀ a b : List Nat, pEval a ∣ curvePoly45 (ZMod p) - (pEval b) ^ 2 →
      sieve45PolyToDiv p a b ≠ s45Invalid →
      valid (sieve45PolyToDiv p a b) ∧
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
        | none => 0) = pEval b)
    (hEq : ∀ a1 b1 a2 b2 ha1 hd1 ha2 hd2,
      j45MumfordIdeal a1 b1 = j45MumfordIdeal a2 b2 →
      toClass a1 b1 ha1 hd1 = toClass a2 b2 ha2 hd2)
    (hScale : ∀ (c : ZMod p) (a b : Polynomial (ZMod p)), c ≠ 0 →
        ∀ (ha1 : Polynomial.C c * a ≠ 0) (hd1 : Polynomial.C c * a ∣ curvePoly45 (ZMod p) - b ^ 2)
          (ha2 : a ≠ 0) (hd2 : a ∣ curvePoly45 (ZMod p) - b ^ 2),
        toClass (Polynomial.C c * a) b ha1 hd1 = toClass a b ha2 hd2)
    (hComp : ∀ (a1 b1 a2 b2 d a1' a2' b12' s1 s2 s3 braw qb a b : Polynomial (ZMod p)),
        ∀ (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (_ : d ≠ 0)
          (hd1 : a1 ∣ curvePoly45 (ZMod p) - b1 ^ 2)
          (hd2 : a2 ∣ curvePoly45 (ZMod p) - b2 ^ 2),
        s1 * a1 + s2 * a2 + s3 * (b1 + b2) = d →
        d * a1' = a1 → d * a2' = a2 → d * b12' = b1 + b2 → a = a1' * a2' →
        d * braw = s1 * a1 * b2 + s2 * a2 * b1 + s3 * (b1 * b2 + curvePoly45 (ZMod p)) →
        qb * a + b = braw →
        ∃ (ha : a ≠ 0) (hdvd : a ∣ curvePoly45 (ZMod p) - b ^ 2),
          toClass a b ha hdvd = toClass a1 b1 ha1 hd1 + toClass a2 b2 ha2 hd2)
    (hRed : ∀ (a b ap qb2 bp : Polynomial (ZMod p)) (c : ZMod p),
        ∀ (_ : c ≠ 0) (ha : a ≠ 0) (hap : ap ≠ 0),
        a * (Polynomial.C c * ap) = curvePoly45 (ZMod p) - b ^ 2 →
        qb2 * ap + bp = -b →
        ∃ (hd1 : a ∣ curvePoly45 (ZMod p) - b ^ 2)
          (hd2 : ap ∣ curvePoly45 (ZMod p) - bp ^ 2),
          toClass ap bp hap hd2 = toClass a b ha hd1) :
    ∀ d1 d2, valid d1 → valid d2 → sieve45PolyAdd p d1 d2 ≠ s45Invalid →
      valid (sieve45PolyAdd p d1 d2) ∧ toJ (sieve45PolyAdd p d1 d2) = toJ d1 + toJ d2 :=
  by
  have _ := hp
  have _ := h2
  have _ := hpEval_def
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
  have s45_degF (p : ℕ) [Fact p.Prime] [h5 : Fact ((5 : ZMod p) ≠ 0)] :
      (curvePoly45 (ZMod p)).natDegree = 5 := by
    have hX5 : ((5 : Polynomial (ZMod p)) * Polynomial.X ^ 5).natDegree = 5 := by
      rw [show (5 : Polynomial (ZMod p)) = Polynomial.C (5 : ZMod p) from rfl,
        Polynomial.natDegree_C_mul h5.out, Polynomial.natDegree_X_pow]
    have hlow : (-(25 : Polynomial (ZMod p)) * Polynomial.X ^ 3 + 20 * Polynomial.X +
        25).natDegree < 5 := by
      compute_degree!
    have heq : curvePoly45 (ZMod p) =
        (5 : Polynomial (ZMod p)) * Polynomial.X ^ 5 +
        (-(25 : Polynomial (ZMod p)) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
      simp only [curvePoly45, polyF45]; ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]; exact hX5
  have hFne : curvePoly45 (ZMod p) ≠ 0 := fun h0 => by
    have := s45_degF p; rw [h0, Polynomial.natDegree_zero] at this; omega
  have hs45Valid_iff : ∀ d, valid d ↔ s45Valid p d := hv_iff
  have s45_toJ_eq (d : Sieve45Div) (h : valid d) :
      toJ d =
        toClass (s45DivA p d) (s45DivB p d) (s45_divA_ne p d) (s45_valid_dvd p d ((hs45Valid_iff
        d).mp h)) := by
    rcases d with _ | (_ | (⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩))
    · exact False.elim ((hs45Valid_iff _).mp h)
    · exact htoJ0 _ _
    · have hv' := (hs45Valid_iff _).mp h; exact htoJ1 u0 v0 hv'.1 hv'.2.1 _ _
    · have hv' :=
        (hs45Valid_iff _).mp h; exact htoJ2 u1 u0 v1 v0 hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2.1 _ _
  have hstep_comp : ∀ (d1 d2 : Sieve45Div) (hv1 : valid d1) (hv2 : valid d2)
      (a1 b1 a2 b2 b12 : List Nat) (d0 : Nat) (ds s1 s2 s3 a1p a2p b12p a0 num braw qb b0 : List
        Nat) (lc0 inv0 : Nat),
      pEval a1 = s45DivA p d1 → pEval b1 = s45DivB p d1 →
      pEval a2 = s45DivA p d2 → pEval b2 = s45DivB p d2 →
      b12 = sieve45PAdd p b1 b2 →
      sieve45PMod p (d0 :: ds) = d0 :: ds →
      a0 = sieve45PMul p a1p a2p →
      num = sieve45PAdd p
        (sieve45PAdd p (sieve45PMul p (sieve45PMul p s1 a1) b2)
          (sieve45PMul p (sieve45PMul p s2 a2) b1))
        (sieve45PMul p s3 (sieve45PAdd p (sieve45PMul p b1 b2) (sieve45FPoly p))) →
      (sieve45PEq p (sieve45PAdd p (sieve45PAdd p (sieve45PMul p s1 a1) (sieve45PMul p s2 a2))
          (sieve45PMul p s3 b12)) (d0 :: ds) &&
        sieve45PEq p (sieve45PMul p (d0 :: ds) a1p) a1 &&
        sieve45PEq p (sieve45PMul p (d0 :: ds) a2p) a2 &&
        sieve45PEq p (sieve45PMul p (d0 :: ds) b12p) b12 &&
        sieve45PEq p (sieve45PMul p (d0 :: ds) braw) num &&
        sieve45PEq p (sieve45PAdd p (sieve45PMul p qb a0) b0) braw &&
        Nat.beq ((lc0 * inv0) % p) 1) = true →
      ∃ (ham_ne : pEval (sieve45PScale p inv0 a0) ≠ 0)
        (ham_dvd : pEval (sieve45PScale p inv0 a0) ∣ curvePoly45 (ZMod p) - (pEval b0) ^ 2),
        toClass (pEval (sieve45PScale p inv0 a0)) (pEval b0) ham_ne ham_dvd = toJ d1 + toJ d2 := by
    intro d1 d2 hv1 hv2 a1 b1 a2 b2 b12 d0 ds s1 s2 s3 a1p a2p b12p a0 num braw qb b0 lc0 inv0
      ha1 hb1 ha2 hb2 hb12 hd'_mod ha0_def hnum_def hokC
    have hd_ne : pEval (d0 :: ds) ≠ 0 := hpConsNe d0 ds hd'_mod
    simp only [Bool.and_eq_true] at hokC
    rcases hokC with ⟨⟨⟨⟨⟨⟨hbez_b, ha1p_b⟩, ha2p_b⟩, hb12p_b⟩, hbraw_b⟩, hqb_b⟩, hinv0_b⟩
    have hbez := hpEq _ _ hbez_b
    have ha1p := hpEq _ _ ha1p_b
    have ha2p := hpEq _ _ ha2p_b
    have hb12p := hpEq _ _ hb12p_b
    have hbraw := hpEq _ _ hbraw_b
    have hqb := hpEq _ _ hqb_b
    rw [hb12] at hbez hb12p; rw [hnum_def] at hbraw
    simp only [hpAdd, hpMul, hpF, ha1, hb1, ha2, hb2] at hbez ha1p ha2p hb12p hbraw hqb
    have ha0_eq : pEval a0 = pEval a1p * pEval a2p := by rw [ha0_def, hpMul]
    rcases hComp (s45DivA p d1) (s45DivB p d1) (s45DivA p d2) (s45DivB p d2)
      (pEval (d0 :: ds)) (pEval a1p) (pEval a2p) (pEval b12p)
      (pEval s1) (pEval s2) (pEval s3) (pEval braw) (pEval qb) (pEval a0) (pEval b0)
      (s45_divA_ne p d1) (s45_divA_ne p d2) hd_ne
      (s45_valid_dvd p d1 ((hs45Valid_iff d1).mp hv1)) (s45_valid_dvd p d2 ((hs45Valid_iff d2).mp
        hv2))
      hbez ha1p ha2p hb12p ha0_eq hbraw hqb with ⟨ha0_ne, ha0_dvd, hclass0⟩
    have hinv0_ne : (inv0 : ZMod p) ≠ 0 := by
      have h1 := Nat.eq_of_beq_eq_true hinv0_b
      have h2' : ((lc0 * inv0 : Nat) : ZMod p) = 1 := by rw [← ZMod.natCast_mod, h1]; simp
      intro hz; rw [Nat.cast_mul, hz, mul_zero] at h2'; exact zero_ne_one h2'
    have ham_eq : pEval (sieve45PScale p inv0 a0) = Polynomial.C (inv0 : ZMod p) * pEval a0 :=
        hpScale inv0 a0
    have ham_ne : pEval (sieve45PScale p inv0 a0) ≠ 0 := by
      rw [ham_eq]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hinv0_ne) ha0_ne
    have ham_dvd : pEval (sieve45PScale p inv0 a0) ∣ curvePoly45 (ZMod p) - (pEval b0) ^ 2 := by
      rw [ham_eq]; rcases ha0_dvd with ⟨q, hq⟩
      refine ⟨Polynomial.C (inv0 : ZMod p)⁻¹ * q, ?_⟩
      calc curvePoly45 (ZMod p) - (pEval b0) ^ 2 = pEval a0 * q := hq
        _ = (Polynomial.C (inv0 : ZMod p) * Polynomial.C (inv0 : ZMod p)⁻¹) * (pEval a0 * q) := by
              rw [← map_mul, mul_inv_cancel₀ hinv0_ne, map_one, one_mul]
        _ = _ := by ring
    refine ⟨ham_ne, ham_dvd, ?_⟩
    rw [s45_toJ_eq d1 hv1, s45_toJ_eq d2 hv2, ← hclass0]
    have h1 := hScale (inv0 : ZMod p) (pEval a0) (pEval b0) hinv0_ne
      (by simpa [ham_eq] using ham_ne) (by simpa [ham_eq] using ham_dvd) ha0_ne ha0_dvd
    rw [← h1]; apply hEq; rw [ham_eq]
  have hstep_red : ∀ (d1 d2 : Sieve45Div) (am b0 rhs araw : List Nat) (lcr invr : Nat) (ap qb2 bp :
      List Nat)
      (ham_ne : pEval am ≠ 0) (ham_dvd : pEval am ∣ curvePoly45 (ZMod p) - (pEval b0) ^ 2),
      toClass (pEval am) (pEval b0) ham_ne ham_dvd = toJ d1 + toJ d2 →
      rhs = sieve45PSub p (sieve45FPoly p) (sieve45PMul p b0 b0) →
      ap = sieve45PScale p invr araw →
      (Nat.beq ((lcr * invr) % p) 1 &&
        sieve45PEq p (sieve45PMul p am araw) rhs &&
        sieve45PEq p (sieve45PAdd p (sieve45PMul p qb2 ap) bp) (sieve45PNeg p b0)) = true →
      sieve45PolyToDiv p ap bp ≠ s45Invalid →
      valid (sieve45PolyToDiv p ap bp) ∧ toJ (sieve45PolyToDiv p ap bp) = toJ d1 + toJ d2 := by
    intro d1 d2 am b0 rhs araw lcr invr ap qb2 bp ham_ne ham_dvd hclass_m hrhs_def hap_def hokR hne
    simp only [Bool.and_eq_true] at hokR
    rcases hokR with ⟨⟨hinvr_b, hF_b⟩, hbp_b⟩
    have hlc_inv : ((lcr : ZMod p) * (invr : ZMod p)) = 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) (Nat.eq_of_beq_eq_true hinvr_b)
      rwa [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] at this
    have hlcr_ne : (lcr : ZMod p) ≠ 0 := fun hz => by
      rw [hz, zero_mul] at hlc_inv; exact zero_ne_one hlc_inv
    have hFeq := hpEq _ _ hF_b
    have hbpeq := hpEq _ _ hbp_b
    rw [hrhs_def] at hFeq
    simp only [hpMul, hpSub, hpF, hpAdd, hpNeg] at hFeq hbpeq
    have haraw_eq : pEval araw = Polynomial.C (lcr : ZMod p) * pEval ap := by
      rw [hap_def, hpScale, ← mul_assoc, ← map_mul, hlc_inv, map_one, one_mul]
    rw [haraw_eq, ← sq] at hFeq
    have hap_ne : pEval ap ≠ 0 := by
      intro h0; rw [h0, mul_zero, mul_zero] at hFeq
      have hF0 : curvePoly45 (ZMod p) = (pEval b0) ^ 2 := sub_eq_zero.mp hFeq.symm
      by_cases hb0 : pEval b0 = 0
      · rw [hb0, zero_pow (by norm_num)] at hF0; exact hFne hF0
      · have := congrArg Polynomial.natDegree hF0; rw [s45_degF p,
          Polynomial.natDegree_pow] at this; omega
    rcases hRed (pEval am) (pEval b0) (pEval ap) (pEval qb2) (pEval bp) (lcr : ZMod p)
      hlcr_ne ham_ne hap_ne hFeq hbpeq with ⟨hd_m, hd_p, hclass_p⟩
    rcases hPolyToDiv ap bp hd_p hne with ⟨hv_res, hA_res, hB_res⟩
    refine ⟨hv_res, ?_⟩
    rw [s45_toJ_eq _ hv_res, ← hclass_m, ← hclass_p]
    apply hEq; dsimp only [s45DivA, s45DivB]; rw [hA_res, hB_res]
  intro d1 d2 hv1 hv2 hne
  rcases hDivToPoly d1 hv1 with ⟨ha1, hb1⟩
  rcases hDivToPoly d2 hv2 with ⟨ha2, hb2⟩
  rcases hp1 : sieve45DivToPoly p d1 with ⟨a1, b1⟩
  rcases hp2 : sieve45DivToPoly p d2 with ⟨a2, b2⟩
  rw [hp1] at ha1 hb1; rw [hp2] at ha2 hb2
  revert hne
  unfold sieve45PolyAdd
  rw [hp1, hp2]; dsimp -zeta only
  extract_lets F b12 d' s1 s2 s3 a0 num lc0 inv0 okComp am rhs lcr invr ap okRed
  have hd'_idem : sieve45PMod p d' = d' := hpModIdem _
  cases hd'_eq : d' with
  | nil => intro hne; exact absurd rfl hne
  | cons d0' ds =>
    rw [hd'_eq] at hd'_idem
    cases hokC : okComp with
    | false => intro hne; exact absurd rfl hne
    | true =>
      have ha0_eq : a0 =
          sieve45PMul p (sieve45PDivMod p a1 (d0' :: ds)).1 (sieve45PDivMod p a2 (d0' :: ds)).1 :=
          by
        dsimp only [a0]; rw [hd'_eq]
      have hokC' : (sieve45PEq p (sieve45PAdd p (sieve45PAdd p (sieve45PMul p s1 a1) (sieve45PMul p
          s2 a2))
            (sieve45PMul p s3 b12)) (d0' :: ds) &&
          sieve45PEq p (sieve45PMul p (d0' :: ds) (sieve45PDivMod p a1 (d0' :: ds)).1) a1 &&
          sieve45PEq p (sieve45PMul p (d0' :: ds) (sieve45PDivMod p a2 (d0' :: ds)).1) a2 &&
          sieve45PEq p (sieve45PMul p (d0' :: ds) (sieve45PDivMod p b12 (d0' :: ds)).1) b12 &&
          sieve45PEq p (sieve45PMul p (d0' :: ds) (sieve45PDivMod p num (d0' :: ds)).1) num &&
          sieve45PEq p (sieve45PAdd p (sieve45PMul p (sieve45PDivMod p (sieve45PDivMod p num (d0' ::
            ds)).1 a0).1 a0)
            (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1 a0).2) (sieve45PDivMod p num (d0'
              :: ds)).1 &&
          Nat.beq ((lc0 * inv0) % p) 1) = true := by
        dsimp only [okComp] at hokC; rw [hd'_eq] at hokC; exact hokC
      rcases hstep_comp d1 d2 hv1 hv2 a1 b1 a2 b2 b12 d0' ds s1 s2 s3
        (sieve45PDivMod p a1 (d0' :: ds)).1 (sieve45PDivMod p a2 (d0' :: ds)).1
        (sieve45PDivMod p b12 (d0' :: ds)).1 a0 num (sieve45PDivMod p num (d0' :: ds)).1
        (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1 a0).1
        (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1 a0).2
        lc0 inv0 ha1 hb1 ha2 hb2 rfl hd'_idem ha0_eq rfl hokC' with ⟨ham_ne, ham_dvd, hclass_m⟩
      dsimp -zeta only
      split_ifs with hlen
      · intro hne
        rcases hPolyToDiv am (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1 a0).2 ham_dvd
            hne with ⟨hv_res, hA_res, hB_res⟩
        refine ⟨hv_res, ?_⟩
        rw [s45_toJ_eq _ hv_res, ← hclass_m]
        apply hEq; dsimp only [s45DivA, s45DivB]; rw [hA_res, hB_res]
      · cases hokR : okRed with
        | false => intro hne; exact absurd rfl hne
        | true =>
          intro hne
          dsimp -zeta only at hne ⊢
          have hrhs_eq : rhs = sieve45PSub p (sieve45FPoly p)
              (sieve45PMul p (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1 a0).2
                (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1 a0).2) := by
            dsimp only [rhs, F]; rw [hd'_eq]
          have hokR' : (Nat.beq ((lcr * invr) % p) 1 &&
              sieve45PEq p (sieve45PMul p am (sieve45PDivMod p rhs am).1) rhs &&
              sieve45PEq p (sieve45PAdd p (sieve45PMul p
                (sieve45PDivMod p (sieve45PNeg p (sieve45PDivMod p (sieve45PDivMod p num (d0' ::
                  ds)).1 a0).2) ap).1 ap)
                (sieve45PDivMod p (sieve45PNeg p (sieve45PDivMod p (sieve45PDivMod p num (d0' ::
                  ds)).1 a0).2) ap).2)
                (sieve45PNeg p (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1 a0).2)) =
                  true := by
            dsimp only [okRed] at hokR; rw [hd'_eq] at hokR; exact hokR
          exact hstep_red d1 d2 am (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1 a0).2
            rhs (sieve45PDivMod p rhs am).1 lcr invr ap
            (sieve45PDivMod p (sieve45PNeg p (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1
              a0).2) ap).1
            (sieve45PDivMod p (sieve45PNeg p (sieve45PDivMod p (sieve45PDivMod p num (d0' :: ds)).1
              a0).2) ap).2
            ham_ne ham_dvd hclass_m hrhs_eq rfl hokR' hne

end SingmastersConjecture
