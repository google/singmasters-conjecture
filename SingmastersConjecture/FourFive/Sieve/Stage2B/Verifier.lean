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
public import SingmastersConjecture.FourFive.Sieve.Defs

/-!
# Mordell–Weil Sieve Stage 2B Compact Verifier (Pillar 6)

Provides computable boolean checkers and soundness theorems for Stage 2B deep prime congruences
over `knownVectors45`, eliminating per-vector proof boilerplate and walk-witness tables.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Base scalar `sieve45BBase` as a `ℕ` literal for kernel-fast reduction. -/
abbrev sieve45BBaseNat : ℕ := 392586525373068316813723200

/-- The 12 known Mordell–Weil vectors in `knownVectors45` as 4-tuples. -/
def knownVecTuples45 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0),
   (0, 0, 1, 0), (0, 0, -1, 0), (0, 0, 0, 1), (0, 0, 0, -1),
   (1, 1, 1, 1), (-1, -1, -1, -1), (1, 0, 2, 2), (-1, 1, 1, -1)]

/-- Compact Stage 2B prime certificate record `(q, t1, t2, t3, p, inv5, q_tot, c1, c2, c3, g2)`. -/
structure Sieve45Stage2BCert where
  q : ℕ
  t1 : ℕ
  t2 : ℕ
  t3 : ℕ
  p : ℕ
  inv5 : ℕ
  q_tot : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  g2 : Sieve45Div2

/-- Converts a `Sieve45Stage2BCert` into its congruence tuple in `sieve45Congs`. -/
def Sieve45Stage2BCert.toTuple (c : Sieve45Stage2BCert) : ℕ × ℕ × ℕ × ℕ :=
  (c.q, c.t1, c.t2, c.t3)

/-- Fast trial-division divisor check for `p` starting at `d` with step `1`. -/
def sieve45HasDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt p (d * d) then false
    else if Nat.beq (p % d) 0 then true
    else sieve45HasDiv p fuel (d + 1)

/-- Fast computable primality check for small/medium `ℕ` (`p ≤ 50000`). -/
def sieve45IsPrime (p : ℕ) : Bool :=
  Nat.blt 1 p && !(sieve45HasDiv p p 2)

/-- Checks prime goodness, modular inverse `5 * inv5 ≡ 1 (mod p)`, bounds, and congruence match. -/
def sieve45PrimeParamsOK (p inv5 q q_tot c1 c2 c3 t1 t2 t3 : ℕ) : Bool :=
  sieve45IsPrime p && !Nat.beq p 2 && !Nat.beq p 5 && !Nat.beq p 29 && !Nat.beq p 1009 &&
  Nat.beq ((5 * inv5) % p) 1 && Nat.blt 0 q && Nat.blt 0 q_tot && Nat.beq (q_tot % q) 0 &&
  Nat.blt q_tot (2 ^ 128) && Nat.blt c1 (2 ^ 128) && Nat.blt c2 (2 ^ 128) &&
  Nat.blt c3 (2 ^ 128) &&
  Nat.beq (c1 % q) (t1 % q) && Nat.beq (c2 % q) (t2 % q) && Nat.beq (c3 % q) (t3 % q)

/-- Checks the 4-basis setup (`B • basis 0 = g2`, `q_tot • g2 = 0`, `B • basis i = c_i • g2`). -/
def sieve45Setup4Check (p q_tot c1 c2 c3 : ℕ) (g2 : Sieve45Div2) : Bool :=
  sieve45DivCanonical p (s45Div2ToDiv g2) &&
  sieve45DivEq (sieve45Nsmul p sieve45BBaseNat (sieve45BasisDiv p 0)) (s45Div2ToDiv g2) &&
  sieve45DivEq (sieve45Nsmul p q_tot (s45Div2ToDiv g2)) s45Zero &&
  sieve45M2BasisEq p sieve45BBaseNat c1 1 g2 &&
  sieve45M2BasisEq p sieve45BBaseNat c2 2 g2 &&
  sieve45M2BasisEq p sieve45BBaseNat c3 3 g2

/-- Fast witness-free walk verifier checking every step `k ≢ 0 (mod q)` avoids `V_p`. -/
def sieve45WalkFastAux (p inv5 q : ℕ) (g : Sieve45Div) : ℕ → ℕ → Sieve45Div → Bool
  | 0, _, _ => true
  | rem + 1, tq, cur =>
    match sieve45Add p cur g with
    | none => false
    | some none =>
      let tq' := if Nat.beq tq 1 then q else tq - 1
      sieve45WalkFastAux p inv5 q g rem tq' s45Zero
    | some (some (Sum.inl (u0, v0))) =>
      match Nat.beq tq 1 || !(sieve45IsSq p ((4 * inv5 % p * v0 + 5) % p)) with
      | false => false
      | true =>
        let tq' := if Nat.beq tq 1 then q else tq - 1
        sieve45FNat u0 fun u0' =>
        sieve45FNat v0 fun v0' =>
        sieve45WalkFastAux p inv5 q g rem tq' (s45Deg1 u0' v0')
    | some (some (Sum.inr d2)) =>
      let tq' := if Nat.beq tq 1 then q else tq - 1
      sieve45FDiv2 d2 fun d2' =>
      sieve45WalkFastAux p inv5 q g rem tq' (s45Div2ToDiv d2')

/-- Verifies the walk for a single vector `(v0, v1, v2, v3)` from `sieve45LinComb`. -/
def sieve45WalkFastVec (p inv5 q q_tot : ℕ) (g2 : Sieve45Div2)
    (v : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let d0 := sieve45LinComb p v.1 v.2.1 v.2.2.1 v.2.2.2
  match d0 with
  | none => false
  | _ => sieve45WalkFastAux p inv5 q (s45Div2ToDiv g2) (q_tot - 1) q d0

/-- Verifies a slice of vectors for a prime certificate. -/
def sieve45WalkFastSlice (p inv5 q q_tot : ℕ) (g2 : Sieve45Div2)
    (vs : List (ℤ × ℤ × ℤ × ℤ)) : Bool :=
  vs.all (sieve45WalkFastVec p inv5 q q_tot g2)

/-- Verifies a full `Sieve45Stage2BCert` (parameters, 4-basis setup, and all 12 walks). -/
def sieve45VerifyStage2BCert (c : Sieve45Stage2BCert) : Bool :=
  sieve45PrimeParamsOK c.p c.inv5 c.q c.q_tot c.c1 c.c2 c.c3 c.t1 c.t2 c.t3 &&
  sieve45Setup4Check c.p c.q_tot c.c1 c.c2 c.c3 c.g2 &&
  sieve45WalkFastSlice c.p c.inv5 c.q c.q_tot c.g2 knownVecTuples45

/-- Verifies a list of `Sieve45Stage2BCert` certificates. -/
def sieve45VerifyStage2BBatch (cs : List Sieve45Stage2BCert) : Bool :=
  cs.all sieve45VerifyStage2BCert

/-- Semantic proposition capturing verified 4-basis setup at prime `p`. -/
def Sieve45SetupOK (p q_tot c1 c2 c3 : ℕ) (g2 : Sieve45Div2)
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)) : Prop :=
  valid (s45Div2ToDiv g2) ∧
  (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 ∧
  sieve45BBase • sieve45BasisModP p h2 0 = (1 : ℤ) • toJ (s45Div2ToDiv g2) ∧
  sieve45BBase • sieve45BasisModP p h2 1 = (c1 : ℤ) • toJ (s45Div2ToDiv g2) ∧
  sieve45BBase • sieve45BasisModP p h2 2 = (c2 : ℤ) • toJ (s45Div2ToDiv g2) ∧
  sieve45BBase • sieve45BasisModP p h2 3 = (c3 : ℤ) • toJ (s45Div2ToDiv g2)

/-- Semantic proposition capturing validated prime parameters. -/
def Sieve45ParamsOK (p inv5 q q_tot c1 c2 c3 t1 t2 t3 : ℕ) : Prop :=
  Sieve45GoodPrime p ∧ (5 * inv5) % p = 1 ∧ 0 < q ∧ 0 < q_tot ∧ q ∣ q_tot ∧
  q_tot < 2 ^ 128 ∧ c1 < 2 ^ 128 ∧ c2 < 2 ^ 128 ∧ c3 < 2 ^ 128 ∧
  c1 % q = t1 % q ∧ c2 % q = t2 % q ∧ c3 % q = t3 % q

private theorem fNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : sieve45FNat n k = k n := by
  cases n <;> rfl

private theorem fDiv2_eq {α : Type} (d : Sieve45Div2) (k : Sieve45Div2 → α) :
    sieve45FDiv2 d k = k d := by
  rcases d with ⟨_, _, _, _⟩; simp [sieve45FDiv2, fNat_eq]

/-- Every member of `knownVectors45` appears in `knownVecTuples45`. -/
theorem mem_knownVecTuples45 {v : Fin 4 → ℤ} (hv : v ∈ knownVectors45) :
    (v 0, v 1, v 2, v 3) ∈ knownVecTuples45 := by
  simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [knownVecTuples45]

private theorem knownVecTuples45_small {v : ℤ × ℤ × ℤ × ℤ} (hv : v ∈ knownVecTuples45) :
    v.1.natAbs < 2 ^ 128 ∧ v.2.1.natAbs < 2 ^ 128 ∧
    v.2.2.1.natAbs < 2 ^ 128 ∧ v.2.2.2.natAbs < 2 ^ 128 := by
  have h : knownVecTuples45.all (fun w =>
      decide (w.1.natAbs < 2 ^ 128 ∧ w.2.1.natAbs < 2 ^ 128 ∧
        w.2.2.1.natAbs < 2 ^ 128 ∧ w.2.2.2.natAbs < 2 ^ 128)) = true := by decide
  simpa only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] using
    List.all_eq_true.mp h v hv

private theorem isPrime_sound {p : ℕ} (hp : sieve45IsPrime p = true) : Nat.Prime p := by
  simp only [sieve45IsPrime, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hp
  have hno : ∀ fuel d, p < fuel + d → sieve45HasDiv p fuel d = false →
      ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
    intro fuel
    induction fuel with
    | zero => intro d hlt _ k hdk hsq; nlinarith
    | succ f ih =>
      intro d hlt hdiv k hdk hsq hdvd
      simp only [sieve45HasDiv] at hdiv
      split_ifs at hdiv with h1 h2
      · have : p < d * d := Nat.blt_eq.mp h1
        have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
      · have hne : k ≠ d := fun h => by
          subst h; simp [Nat.mod_eq_zero_of_dvd hdvd] at h2
        exact ih (d + 1) (by omega) hdiv k (by omega) hsq hdvd
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hm := Nat.minFac_prime hp1
  have h2le : 2 ≤ p.minFac := hm.two_le
  have hsq : p.minFac * p.minFac ≤ p := by
    rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp
  exact hno p 2 (by omega) hp.2 p.minFac h2le hsq (Nat.minFac_dvd p)

/-- Soundness of `sieve45PrimeParamsOK`. -/
theorem sieve45_params_sound {p inv5 q q_tot c1 c2 c3 t1 t2 t3 : ℕ}
    (h : sieve45PrimeParamsOK p inv5 q q_tot c1 c2 c3 t1 t2 t3 = true) :
    Sieve45ParamsOK p inv5 q q_tot c1 c2 c3 t1 t2 t3 := by
  simp only [sieve45PrimeParamsOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, h2⟩, h5⟩, h29⟩, h1009⟩, hinv⟩, hq⟩, hqt⟩, hdvd⟩,
    hqtB⟩, hc1B⟩, hc2B⟩, hc3B⟩, hc1m⟩, hc2m⟩, hc3m⟩
  have ne_of_beq : ∀ {a b : ℕ}, Nat.beq a b = false → a ≠ b := fun hf he => by
    subst he; rw [Nat.beq_refl] at hf; cases hf
  refine ⟨⟨isPrime_sound hp, ne_of_beq h2, ne_of_beq h5, ne_of_beq h29, ne_of_beq h1009⟩,
    Nat.eq_of_beq_eq_true hinv, Nat.blt_eq.mp hq, Nat.blt_eq.mp hqt,
    Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hdvd),
    Nat.blt_eq.mp hqtB, Nat.blt_eq.mp hc1B, Nat.blt_eq.mp hc2B, Nat.blt_eq.mp hc3B,
    Nat.eq_of_beq_eq_true hc1m, Nat.eq_of_beq_eq_true hc2m, Nat.eq_of_beq_eq_true hc3m⟩

/-- Soundness of `sieve45Setup4Check`. -/
theorem sieve45_setup4_sound (hComb : Sieve45CombSound) {p q_tot c1 c2 c3 : ℕ}
    {g2 : Sieve45Div2} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ)
    (hqt : q_tot < 2 ^ 128) (hc1 : c1 < 2 ^ 128) (hc2 : c2 < 2 ^ 128) (hc3 : c3 < 2 ^ 128)
    (hchk : sieve45Setup4Check p q_tot c1 c2 c3 g2 = true) :
    Sieve45SetupOK p q_tot c1 c2 c3 g2 h2 valid toJ := by
  have hB : sieve45BBaseNat < 2 ^ 128 := by decide
  have hB_eq : (sieve45BBaseNat : ℤ) = sieve45BBase := rfl
  simp only [sieve45Setup4Check, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hcan, hgen⟩, hord⟩, hb1⟩, hb2⟩, hb3⟩
  have hgen_eq := hComb.1 _ _ hgen
  have hgen_ne : sieve45Nsmul p sieve45BBaseNat (sieve45BasisDiv p 0) ≠ s45Invalid := by
    rw [hgen_eq]; exact hComb.2.1 p _ hcan
  have hg_pair := hComb.2.2.1 p h2 valid toJ hM sieve45BBaseNat hB _ (hM.2.2.2.2.1 0).1 hgen_ne
  have hvg : valid (s45Div2ToDiv g2) := hgen_eq ▸ hg_pair.1
  have hb0 : sieve45BBase • sieve45BasisModP p h2 0 = (1 : ℤ) • toJ (s45Div2ToDiv g2) := by
    have hj := hg_pair.2
    rw [hgen_eq, (hM.2.2.2.2.1 0).2] at hj
    rw [← hB_eq, natCast_zsmul, hj, one_zsmul]
  have hord_eq := hComb.1 _ _ hord
  have hord_ne : sieve45Nsmul p q_tot (s45Div2ToDiv g2) ≠ s45Invalid := by
    rw [hord_eq]; intro hz; cases hz
  have hord_j : (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 := by
    have hj := (hComb.2.2.1 p h2 valid toJ hM q_tot hqt _ hvg hord_ne).2
    rw [hord_eq, hM.2.1] at hj; rw [natCast_zsmul, ← hj]
  have hbi : ∀ (i : Fin 4) (ci : ℕ), ci < 2 ^ 128 →
      sieve45M2BasisEq p sieve45BBaseNat ci i g2 = true →
      sieve45BBase • sieve45BasisModP p h2 i = (ci : ℤ) • toJ (s45Div2ToDiv g2) := by
    intro i ci hci hchk_i
    simp only [sieve45M2BasisEq, Bool.and_eq_true] at hchk_i
    have heq := hComb.1 _ _ hchk_i.2
    have hrhs_ne := hComb.2.1 p _ hchk_i.1
    have hlhs_ne : sieve45Nsmul p sieve45BBaseNat (sieve45BasisDiv p i) ≠ s45Invalid := by
      rw [heq]; exact hrhs_ne
    have hjl := (hComb.2.2.1 p h2 valid toJ hM sieve45BBaseNat hB _
      (hM.2.2.2.2.1 i).1 hlhs_ne).2
    have hjr := (hComb.2.2.1 p h2 valid toJ hM ci hci _ hvg hrhs_ne).2
    rw [heq, hjr, (hM.2.2.2.2.1 i).2] at hjl
    rw [← hB_eq, natCast_zsmul, natCast_zsmul, hjl]
  exact ⟨hvg, hord_j, hb0, hbi 1 c1 hc1 hb1, hbi 2 c2 hc2 hb2, hbi 3 c3 hc3 hb3⟩

private theorem walkFastAux_sound {p inv5 q : ℕ} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (h2 : (2 : ZMod p) ≠ 0) (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ) (hinv5 : (5 * inv5) % p = 1) (hq : 0 < q)
    {g : Sieve45Div} (hg : valid g) :
    ∀ (rem t0 tq : ℕ) (cur : Sieve45Div),
      0 < tq → tq ≤ q → (t0 + tq) % q = 0 → valid cur →
      sieve45WalkFastAux p inv5 q g rem tq cur = true →
      ∀ k : ℕ, 1 ≤ k → k ≤ rem → (t0 + k) % q ≠ 0 →
        ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
          (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
          j45Point x y hy hs = toJ cur + (k : ℤ) • toJ g →
          W ^ 2 ≠ 4 * (5 : ZMod p)⁻¹ * y + 5 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ k hk1 hk2; omega
  | succ rem ih =>
    intro t0 tq cur htq_pos htq_le htmod hcur hwalk k hk1 hk2 hknz x y W hy hs hpt
    have hstep_mod : ∀ (tq' : ℕ), tq' = (if Nat.beq tq 1 then q else tq - 1) →
        0 < tq' ∧ tq' ≤ q ∧ (t0 + 1 + tq') % q = 0 := by
      intro tq' htq'
      by_cases h1 : Nat.beq tq 1 = true
      · rw [htq', if_pos h1]
        have htq1 : tq = 1 := Nat.eq_of_beq_eq_true h1
        refine ⟨hq, le_refl q, ?_⟩
        rw [Nat.add_mod_right, ← htq1, htmod]
      · rw [htq', if_neg h1]
        have hne1 : tq ≠ 1 := fun h => by subst h; simp at h1
        refine ⟨by omega, by omega, ?_⟩
        rwa [show t0 + 1 + (tq - 1) = t0 + tq by omega]
    have hnot1 : k = 1 → Nat.beq tq 1 = false := by
      intro hk; subst hk
      cases h : Nat.beq tq 1 with
      | false => rfl
      | true =>
        have htq1 : tq = 1 := Nat.eq_of_beq_eq_true h
        rw [htq1] at htmod; exact absurd htmod hknz
    simp only [sieve45WalkFastAux] at hwalk
    cases hcur' : sieve45Add p cur g with
    | none => rw [hcur'] at hwalk; cases hwalk
    | some x0 =>
      rcases x0 with _ | (⟨u0, v0⟩ | d2)
      · rw [hcur'] at hwalk; dsimp only at hwalk
        rcases hM.2.2.2.2.2.2.2.2.1 cur g hcur hg (hcur'.symm ▸ by simp) with ⟨hv', hj'⟩
        rw [hcur'] at hv' hj'
        by_cases hk1' : k = 1
        · subst hk1'; rw [Nat.cast_one, one_zsmul, ← hj', ← hM.2.2.2.1 x y hy hs] at hpt
          have hbad := hM.2.2.2.2.2.1 (s45Deg1 x.val y.val) s45Zero (hM.2.2.1 x y hy) hv' hpt
          cases hbad
        · rcases hstep_mod _ rfl with ⟨htq'_pos, htq'_le, htmod'⟩
          have hrest := ih (t0 + 1) _ s45Zero htq'_pos htq'_le htmod' hv' hwalk
            (k - 1) (by omega) (by omega)
            (by rwa [show t0 + 1 + (k - 1) = t0 + k by omega]) x y W hy hs
          apply hrest
          have hkeq : (k : ℤ) = 1 + ((k - 1 : ℕ) : ℤ) := by omega
          rw [hpt, hkeq, add_zsmul, one_zsmul, ← add_assoc, ← hj']
      · rw [hcur'] at hwalk; dsimp only at hwalk
        rcases hM.2.2.2.2.2.2.2.2.1 cur g hcur hg (hcur'.symm ▸ by simp) with ⟨hv', hj'⟩
        rw [hcur'] at hv' hj'
        cases hchk : (Nat.beq tq 1 || !(sieve45IsSq p ((4 * inv5 % p * v0 + 5) % p))) with
        | false => rw [hchk] at hwalk; cases hwalk
        | true =>
          rw [hchk] at hwalk
          simp only [fNat_eq] at hwalk
          by_cases hk1' : k = 1
          · subst hk1'
            rw [hnot1 rfl, Bool.false_or, Bool.not_eq_true'] at hchk
            rw [Nat.cast_one, one_zsmul, ← hj', ← hM.2.2.2.1 x y hy hs] at hpt
            have heq := hM.2.2.2.2.2.1 (s45Deg1 x.val y.val) (s45Deg1 u0 v0)
              (hM.2.2.1 x y hy) hv' hpt
            have hv0_eq : y.val = v0 := by
              cases heq; rfl
            have h5inv : (inv5 : ZMod p) = (5 : ZMod p)⁻¹ := by
              have hc : (5 : ZMod p) * (inv5 : ZMod p) = 1 := by
                have := congrArg (Nat.cast : ℕ → ZMod p) hinv5
                simpa [ZMod.natCast_mod, Nat.cast_mul] using this
              exact eq_inv_of_mul_eq_one_right hc
            have hcast : (((4 * inv5 % p * v0 + 5) % p : ℕ) : ZMod p) =
                4 * (5 : ZMod p)⁻¹ * y + 5 := by
              rw [← hv0_eq]; simp [ZMod.natCast_mod, h5inv]
            rw [← hcast]
            exact hM.2.2.2.2.2.2.2.2.2.2.1 _ hchk W
          · rcases hstep_mod _ rfl with ⟨htq'_pos, htq'_le, htmod'⟩
            have hrest := ih (t0 + 1) _ (s45Deg1 u0 v0) htq'_pos htq'_le htmod' hv' hwalk
              (k - 1) (by omega) (by omega)
              (by rwa [show t0 + 1 + (k - 1) = t0 + k by omega]) x y W hy hs
            apply hrest
            have hkeq : (k : ℤ) = 1 + ((k - 1 : ℕ) : ℤ) := by omega
            rw [hpt, hkeq, add_zsmul, one_zsmul, ← add_assoc, ← hj']
      · rw [hcur'] at hwalk; dsimp only at hwalk
        rcases hM.2.2.2.2.2.2.2.2.1 cur g hcur hg (hcur'.symm ▸ by simp) with ⟨hv', hj'⟩
        rw [hcur'] at hv' hj'
        simp only [fDiv2_eq] at hwalk
        by_cases hk1' : k = 1
        · subst hk1'; rw [Nat.cast_one, one_zsmul, ← hj', ← hM.2.2.2.1 x y hy hs] at hpt
          have hbad := hM.2.2.2.2.2.1 (s45Deg1 x.val y.val) (s45Div2ToDiv d2)
            (hM.2.2.1 x y hy) hv' hpt
          cases hbad
        · rcases hstep_mod _ rfl with ⟨htq'_pos, htq'_le, htmod'⟩
          have hrest := ih (t0 + 1) _ (s45Div2ToDiv d2) htq'_pos htq'_le htmod' hv' hwalk
            (k - 1) (by omega) (by omega)
            (by rwa [show t0 + 1 + (k - 1) = t0 + k by omega]) x y W hy hs
          apply hrest
          have hkeq : (k : ℤ) = 1 + ((k - 1 : ℕ) : ℤ) := by omega
          rw [hpt, hkeq, add_zsmul, one_zsmul, ← add_assoc, ← hj']

private theorem walkFastVec_sound (hComb : Sieve45CombSound)
    {p inv5 q q_tot c1 c2 c3 t1 t2 t3 : ℕ} {g2 : Sieve45Div2}
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
    (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p))
    (hM : Sieve45ArithModel p h2 valid toJ)
    (hP : Sieve45ParamsOK p inv5 q q_tot c1 c2 c3 t1 t2 t3)
    (hS : Sieve45SetupOK p q_tot c1 c2 c3 g2 h2 valid toJ)
    (m v u : Fin 4 → ℤ) (hv : (v 0, v 1, v 2, v 3) ∈ knownVecTuples45)
    (hmu : m - v = sieve45BBase • u)
    (hpt_ex : ∃ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
      (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
      j45Point x y hy hs =
        m 0 • sieve45BasisModP p h2 0 + m 1 • sieve45BasisModP p h2 1 +
        m 2 • sieve45BasisModP p h2 2 + m 3 • sieve45BasisModP p h2 3 ∧
      W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5)
    (hchk : sieve45WalkFastVec p inv5 q q_tot g2 (v 0, v 1, v 2, v 3) = true) :
    (q : ℤ) ∣ (u 0 + (t1 : ℤ) * u 1 + (t2 : ℤ) * u 2 + (t3 : ℤ) * u 3) := by
  rcases hP with ⟨_, hinv5, hq, hqt, hq_dvd, _, _, _, _, hc1m, hc2m, hc3m⟩
  rcases hS with ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
  have hvs := knownVecTuples45_small hv
  simp only [sieve45WalkFastVec] at hchk
  have hd0_ne : sieve45LinComb p (v 0) (v 1) (v 2) (v 3) ≠ s45Invalid := by
    intro h0; rw [h0] at hchk; cases hchk
  rcases hComb.2.2.2.2.1 p h2 valid toJ hM (v 0) (v 1) (v 2) (v 3)
    hvs.1 hvs.2.1 hvs.2.2.1 hvs.2.2.2 hd0_ne with ⟨hvs_d, hjs⟩
  have hwalk : sieve45WalkFastAux p inv5 q (s45Div2ToDiv g2) (q_tot - 1) q
      (sieve45LinComb p (v 0) (v 1) (v 2) (v 3)) = true := by
    cases hd : sieve45LinComb p (v 0) (v 1) (v 2) (v 3) with
    | none => exact absurd hd hd0_ne
    | some x => rw [hd] at hchk; exact hchk
  rcases hpt_ex with ⟨x, y, W, hy, hs, hpt, hW⟩
  set L : ℤ := u 0 + (c1 : ℤ) * u 1 + (c2 : ℤ) * u 2 + (c3 : ℤ) * u 3
  set k : ℕ := (L % (q_tot : ℤ)).toNat
  have hk_lt : k < q_tot := by
    have h1 := Int.emod_nonneg L (by omega : (q_tot : ℤ) ≠ 0)
    have h2' := Int.emod_lt_of_pos L (by omega : (0 : ℤ) < q_tot)
    omega
  have hk_cast : (k : ℤ) = L % (q_tot : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg L (by omega : (q_tot : ℤ) ≠ 0))
  have hL_smul : L • toJ (s45Div2ToDiv g2) = (k : ℤ) • toJ (s45Div2ToDiv g2) := by
    have hdiv : L = (q_tot : ℤ) * (L / (q_tot : ℤ)) + (k : ℤ) := by
      rw [hk_cast]; exact (Int.mul_ediv_add_emod L (q_tot : ℤ)).symm
    conv_lhs => rw [hdiv, add_zsmul, mul_comm (q_tot : ℤ), mul_zsmul, hord, smul_zero, zero_add]
  have hm_eq : ∀ i : Fin 4, m i = v i + sieve45BBase * u i := fun i => by
    have hi := congrFun hmu i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    omega
  have hpt_k : j45Point x y hy hs =
      toJ (sieve45LinComb p (v 0) (v 1) (v 2) (v 3)) + (k : ℤ) • toJ (s45Div2ToDiv g2) := by
    rw [hpt, hjs, ← hL_smul, hm_eq 0, hm_eq 1, hm_eq 2, hm_eq 3]
    simp only [add_zsmul, mul_comm sieve45BBase, mul_zsmul, hb0, hb1, hb2, hb3]
    dsimp only [L]
    simp only [one_zsmul, add_zsmul, mul_comm (c1 : ℤ), mul_comm (c2 : ℤ),
      mul_comm (c3 : ℤ), mul_zsmul]
    abel
  have hk_dvd : (q : ℤ) ∣ L := by
    by_contra hndvd
    have hmod_ne0 : k % q ≠ 0 := by
      intro hmq
      have hqz : (q : ℤ) ∣ (q_tot : ℤ) := Int.natCast_dvd_natCast.mpr hq_dvd
      have hmod : L % (q : ℤ) = ((k % q : ℕ) : ℤ) := by
        rw [Int.natCast_emod, hk_cast, Int.emod_emod_of_dvd L hqz]
      rw [hmq, Nat.cast_zero] at hmod
      exact hndvd (Int.dvd_of_emod_eq_zero hmod)
    have hk_ne0 : k ≠ 0 := fun hk0 => hmod_ne0 (by simp [hk0])
    have hno := walkFastAux_sound h2 valid toJ hM hinv5 hq hvg (q_tot - 1) 0 q _ hq (le_refl q)
      (by simp) hvs_d hwalk k (by omega) (by omega) (by simpa using hmod_ne0)
      x y W hy hs hpt_k
    exact hno hW
  have hmod_congr : ∀ a b : ℕ, a % q = b % q → (q : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
    intro a b hab
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hab, sub_self, Int.zero_emod]
  have hdiff : (q : ℤ) ∣
      ((u 0 + (t1 : ℤ) * u 1 + (t2 : ℤ) * u 2 + (t3 : ℤ) * u 3) - L) := by
    have heq : (u 0 + (t1 : ℤ) * u 1 + (t2 : ℤ) * u 2 + (t3 : ℤ) * u 3) - L =
        ((t1 : ℤ) - c1) * u 1 + ((t2 : ℤ) - c2) * u 2 + ((t3 : ℤ) - c3) * u 3 := by
      dsimp only [L]; ring
    rw [heq]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (hmod_congr t1 c1 hc1m.symm) _)
      (dvd_mul_of_dvd_left (hmod_congr t2 c2 hc2m.symm) _))
      (dvd_mul_of_dvd_left (hmod_congr t3 c3 hc3m.symm) _)
  have hsum := dvd_add hdiff hk_dvd
  simpa using hsum

/-- Soundness for a verified slice of vectors given pre-checked setup and parameters. -/
theorem sieve45_walk_slice_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    {p inv5 q q_tot c1 c2 c3 t1 t2 t3 : ℕ} {g2 : Sieve45Div2}
    (hP : Sieve45ParamsOK p inv5 q q_tot c1 c2 c3 t1 t2 t3)
    (hS_chk : sieve45Setup4Check p q_tot c1 c2 c3 g2 = true)
    (vs : List (ℤ × ℤ × ℤ × ℤ)) (hvs_sub : ∀ w ∈ vs, w ∈ knownVecTuples45)
    (hwalk : sieve45WalkFastSlice p inv5 q q_tot g2 vs = true)
    (m v u : Fin 4 → ℤ) (hv : (v 0, v 1, v 2, v 3) ∈ vs)
    (hmu : m - v = sieve45BBase • u) (hgp : Sieve45ValidAtGoodPrimes m) :
    (q : ℤ) ∣ (u 0 + (t1 : ℤ) * u 1 + (t2 : ℤ) * u 2 + (t3 : ℤ) * u 3) := by
  have hp_good := hP.1
  have : Fact p.Prime := ⟨hp_good.1⟩
  have h5p : (5 : ZMod p) ≠ 0 := fun h0 =>
    hp_good.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp_good.1 (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)))
  have : Fact ((5 : ZMod p) ≠ 0) := ⟨h5p⟩
  have h2p : (2 : ZMod p) ≠ 0 := fun h0 =>
    hp_good.2.1 ((Nat.prime_dvd_prime_iff_eq hp_good.1 (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  rcases hArith p hp_good h2p with ⟨valid, toJ, hM⟩
  have hS := sieve45_setup4_sound hComb h2p valid toJ hM hP.2.2.2.2.2.1
    hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.1 hS_chk
  have hvec := List.all_eq_true.mp hwalk _ hv
  exact walkFastVec_sound hComb h2p valid toJ hM hP hS m v u (hvs_sub _ hv) hmu
    (hgp p hp_good h2p) hvec

/-- Soundness for a verified slice of vectors using an explicit `Sieve45SetupOK` witness. -/
theorem sieve45_slice_with_setup_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    {p inv5 q q_tot c1 c2 c3 t1 t2 t3 : ℕ} {g2 : Sieve45Div2}
    (hP : Sieve45ParamsOK p inv5 q q_tot c1 c2 c3 t1 t2 t3)
    (hSetup : ∀ [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
      (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
      Sieve45ArithModel p h2 valid toJ → Sieve45SetupOK p q_tot c1 c2 c3 g2 h2 valid toJ)
    (vs : List (ℤ × ℤ × ℤ × ℤ)) (hvs_sub : ∀ w ∈ vs, w ∈ knownVecTuples45)
    (hwalk : sieve45WalkFastSlice p inv5 q q_tot g2 vs = true)
    (m v u : Fin 4 → ℤ) (hv : (v 0, v 1, v 2, v 3) ∈ vs)
    (hmu : m - v = sieve45BBase • u) (hgp : Sieve45ValidAtGoodPrimes m) :
    (q : ℤ) ∣ (u 0 + (t1 : ℤ) * u 1 + (t2 : ℤ) * u 2 + (t3 : ℤ) * u 3) := by
  have hp_good := hP.1
  have : Fact p.Prime := ⟨hp_good.1⟩
  have h5p : (5 : ZMod p) ≠ 0 := fun h0 =>
    hp_good.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp_good.1 (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)))
  have : Fact ((5 : ZMod p) ≠ 0) := ⟨h5p⟩
  have h2p : (2 : ZMod p) ≠ 0 := fun h0 =>
    hp_good.2.1 ((Nat.prime_dvd_prime_iff_eq hp_good.1 (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  rcases hArith p hp_good h2p with ⟨valid, toJ, hM⟩
  have hS := hSetup h2p valid toJ hM
  have hvec := List.all_eq_true.mp hwalk _ hv
  exact walkFastVec_sound hComb h2p valid toJ hM hP hS m v u (hvs_sub _ hv) hmu
    (hgp p hp_good h2p) hvec

/-- Soundness for a verified batch of `Sieve45Stage2BCert` certificates. -/
theorem sieve45_stage2b_batch_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (cs : List Sieve45Stage2BCert) (hchk : sieve45VerifyStage2BBatch cs = true)
    (m v u : Fin 4 → ℤ) (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ cs.map Sieve45Stage2BCert.toTuple,
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨c, hc, rfl⟩
  have hc_ok := List.all_eq_true.mp hchk c hc
  simp only [sieve45VerifyStage2BCert, Bool.and_eq_true] at hc_ok
  rcases hc_ok with ⟨⟨hP_b, hS_b⟩, hW_b⟩
  exact sieve45_walk_slice_sound hArith hComb (sieve45_params_sound hP_b) hS_b
    knownVecTuples45 (fun _ hw => hw) hW_b m v u (mem_knownVecTuples45 hv) hmu hgp

/-- Verifies setup + parameters for a `Sieve45Stage2BCert`. -/
def sieve45CertSetup (c : Sieve45Stage2BCert) : Bool :=
  sieve45PrimeParamsOK c.p c.inv5 c.q c.q_tot c.c1 c.c2 c.c3 c.t1 c.t2 c.t3 &&
  sieve45Setup4Check c.p c.q_tot c.c1 c.c2 c.c3 c.g2

/-- Verifies a vector slice for a `Sieve45Stage2BCert`. -/
def sieve45CertSlice (c : Sieve45Stage2BCert) (vs : List (ℤ × ℤ × ℤ × ℤ)) : Bool :=
  sieve45WalkFastSlice c.p c.inv5 c.q c.q_tot c.g2 vs

/-- Two-vector slices partitioning `knownVecTuples45` (6 slices). -/
def vecS2_0 : List (ℤ × ℤ × ℤ × ℤ) := [(1, 0, 0, 0), (-1, 0, 0, 0)]
def vecS2_1 : List (ℤ × ℤ × ℤ × ℤ) := [(0, 1, 0, 0), (0, -1, 0, 0)]
def vecS2_2 : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 1, 0), (0, 0, -1, 0)]
def vecS2_3 : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 1), (0, 0, 0, -1)]
def vecS2_4 : List (ℤ × ℤ × ℤ × ℤ) := [(1, 1, 1, 1), (-1, -1, -1, -1)]
def vecS2_5 : List (ℤ × ℤ × ℤ × ℤ) := [(1, 0, 2, 2), (-1, 1, 1, -1)]

/-- Three-vector slices partitioning `knownVecTuples45` (4 slices). -/
def vecS3_0 : List (ℤ × ℤ × ℤ × ℤ) := [(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0)]
def vecS3_1 : List (ℤ × ℤ × ℤ × ℤ) := [(0, -1, 0, 0), (0, 0, 1, 0), (0, 0, -1, 0)]
def vecS3_2 : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 1), (0, 0, 0, -1), (1, 1, 1, 1)]
def vecS3_3 : List (ℤ × ℤ × ℤ × ℤ) := [(-1, -1, -1, -1), (1, 0, 2, 2), (-1, 1, 1, -1)]

/-- Four-vector slices partitioning `knownVecTuples45` (3 slices). -/
def vecS4_0 : List (ℤ × ℤ × ℤ × ℤ) := [(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0)]
def vecS4_1 : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 1, 0), (0, 0, -1, 0), (0, 0, 0, 1), (0, 0, 0, -1)]
def vecS4_2 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 1, 1, 1), (-1, -1, -1, -1), (1, 0, 2, 2), (-1, 1, 1, -1)]

/-- Soundness for a `Sieve45Stage2BCert` verified via split setup and covering slices. -/
theorem sieve45_cert_slices_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (c : Sieve45Stage2BCert) (hsetup : sieve45CertSetup c = true)
    (slices : List (List (ℤ × ℤ × ℤ × ℤ)))
    (hcover :
      knownVecTuples45.all (fun w => slices.any (fun s => s.any (fun x => decide (x = w)))) = true)
    (hsub :
      slices.all (fun s => s.all (fun w => knownVecTuples45.any (fun x => decide (x = w)))) = true)
    (hslices : ∀ s ∈ slices, sieve45CertSlice c s = true)
    (m v u : Fin 4 → ℤ) (hv : v ∈ knownVectors45)
    (hmu : m - v = sieve45BBase • u) (hgp : Sieve45ValidAtGoodPrimes m) :
    (c.q : ℤ) ∣ (u 0 + (c.t1 : ℤ) * u 1 + (c.t2 : ℤ) * u 2 + (c.t3 : ℤ) * u 3) := by
  have hcov := List.all_eq_true.mp hcover _ (mem_knownVecTuples45 hv)
  rcases List.any_eq_true.mp hcov with ⟨s, hs_mem, hw_any⟩
  rcases List.any_eq_true.mp hw_any with ⟨x, hx_s, hx_eq⟩
  have hw_s : (v 0, v 1, v 2, v 3) ∈ s := (of_decide_eq_true hx_eq) ▸ hx_s
  have hsub_s : ∀ w ∈ s, w ∈ knownVecTuples45 := fun w hw => by
    have ha := List.all_eq_true.mp (List.all_eq_true.mp hsub s hs_mem) w hw
    rcases List.any_eq_true.mp ha with ⟨y, hy_k, hy_eq⟩
    exact (of_decide_eq_true hy_eq) ▸ hy_k
  simp only [sieve45CertSetup, Bool.and_eq_true] at hsetup
  exact sieve45_walk_slice_sound hArith hComb (sieve45_params_sound hsetup.1) hsetup.2
    s hsub_s (hslices s hs_mem) m v u hw_s hmu hgp

/-- Soundness for a 6-slice (2-vector each) certificate verification. -/
theorem sieve45_cert_split6_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (c : Sieve45Stage2BCert) (hsetup : sieve45CertSetup c = true)
    (h0 : sieve45CertSlice c vecS2_0 = true) (h1 : sieve45CertSlice c vecS2_1 = true)
    (h2 : sieve45CertSlice c vecS2_2 = true) (h3 : sieve45CertSlice c vecS2_3 = true)
    (h4 : sieve45CertSlice c vecS2_4 = true) (h5 : sieve45CertSlice c vecS2_5 = true)
    (m v u : Fin 4 → ℤ) (hv : v ∈ knownVectors45)
    (hmu : m - v = sieve45BBase • u) (hgp : Sieve45ValidAtGoodPrimes m) :
    (c.q : ℤ) ∣ (u 0 + (c.t1 : ℤ) * u 1 + (c.t2 : ℤ) * u 2 + (c.t3 : ℤ) * u 3) :=
  sieve45_cert_slices_sound hArith hComb c hsetup
    [vecS2_0, vecS2_1, vecS2_2, vecS2_3, vecS2_4, vecS2_5] (by decide) (by decide)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    m v u hv hmu hgp

/-- Soundness for a 4-slice (3-vector each) certificate verification. -/
theorem sieve45_cert_split4_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (c : Sieve45Stage2BCert) (hsetup : sieve45CertSetup c = true)
    (h0 : sieve45CertSlice c vecS3_0 = true) (h1 : sieve45CertSlice c vecS3_1 = true)
    (h2 : sieve45CertSlice c vecS3_2 = true) (h3 : sieve45CertSlice c vecS3_3 = true)
    (m v u : Fin 4 → ℤ) (hv : v ∈ knownVectors45)
    (hmu : m - v = sieve45BBase • u) (hgp : Sieve45ValidAtGoodPrimes m) :
    (c.q : ℤ) ∣ (u 0 + (c.t1 : ℤ) * u 1 + (c.t2 : ℤ) * u 2 + (c.t3 : ℤ) * u 3) :=
  sieve45_cert_slices_sound hArith hComb c hsetup
    [vecS3_0, vecS3_1, vecS3_2, vecS3_3] (by decide) (by decide)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> assumption)
    m v u hv hmu hgp

/-- Soundness for a 3-slice (4-vector each) certificate verification. -/
theorem sieve45_cert_split3_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (c : Sieve45Stage2BCert) (hsetup : sieve45CertSetup c = true)
    (h0 : sieve45CertSlice c vecS4_0 = true) (h1 : sieve45CertSlice c vecS4_1 = true)
    (h2 : sieve45CertSlice c vecS4_2 = true)
    (m v u : Fin 4 → ℤ) (hv : v ∈ knownVectors45)
    (hmu : m - v = sieve45BBase • u) (hgp : Sieve45ValidAtGoodPrimes m) :
    (c.q : ℤ) ∣ (u 0 + (c.t1 : ℤ) * u 1 + (c.t2 : ℤ) * u 2 + (c.t3 : ℤ) * u 3) :=
  sieve45_cert_slices_sound hArith hComb c hsetup
    [vecS4_0, vecS4_1, vecS4_2] (by decide) (by decide)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> assumption)
    m v u hv hmu hgp

end SingmastersConjecture
