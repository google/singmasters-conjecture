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
# Shared Verifiers for Mordell–Weil Sieve Stage 2A (Pillar 6)

Provides compact kernel-verified checkers and soundness proofs for:
1. Base-`p` packed `±`-coset Method 2 walks (`s2a_m2_setup_sound`, `s2a_m2_walks_sound`).
2. Shared Method 1 walk-vs-BST exclusion (`s2a_m1_sound`), replacing 59 duplicated chunk proofs.
3. Matrix-inversion stage elimination (`s2a_vec_elim_sound`, `s2a_stage_known_step`).
-/

@[expose] public section

namespace SingmastersConjecture

/-- Four-tuple of natural-number coefficients for a linear congruence mod `q`. -/
abbrev S2ARow := ℕ × ℕ × ℕ × ℕ

/-- Four-tuple representing a candidate vector `v : Fin 4 → ℤ`. -/
abbrev S2AVec := ℤ × ℤ × ℤ × ℤ

/-- Four-by-four matrix of `ℕ` entries (row-major). -/
abbrev S2AMat := S2ARow × S2ARow × S2ARow × S2ARow

/-- Coset member `(v, sign, shift, allowed)`: `sign = true` means `v = +rep + shift • g`,
`sign = false` means `v = -(rep + shift • g)`. -/
abbrev S2ACosetMem := S2AVec × Bool × ℕ × List ℕ

/-- Compact `±`-coset walk: `(repVec, members, runs)` where each run `(k, chunks)` performs `k`
`sieve45Add` steps when `chunks = []` and `k` base-`p` Harley steps otherwise. -/
abbrev S2ACosetWalk := S2AVec × List S2ACosetMem × List (ℕ × List ℕ)

/-- Local membership test on `List ℕ` (avoids cross-module specialized `List.any` IR issues). -/
def s2aMemNat : List ℕ → ℕ → Bool
  | [], _ => false
  | h :: t, x => match Nat.beq x h with | true => true | false => s2aMemNat t x

/-- Local `all` combinator. -/
def s2aAll {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => match f x with | true => s2aAll f xs | false => false

/-- Local `any` combinator. -/
def s2aAny {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => match f x with | true => true | false => s2aAny f xs

/-- Decidable equality on `S2ARow`. -/
def s2aRowEq (a b : S2ARow) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2

/-- Decidable equality on `S2AVec`. -/
def s2aVecEq (a b : S2AVec) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 == b.2.2.2

/-- Checks whether `v` has all coordinates `< 2 ^ 128` in absolute value. -/
def s2aVecSmall (v : S2AVec) : Bool :=
  Nat.blt v.1.natAbs (2 ^ 128) && Nat.blt v.2.1.natAbs (2 ^ 128) &&
  Nat.blt v.2.2.1.natAbs (2 ^ 128) && Nat.blt v.2.2.2.natAbs (2 ^ 128)

/-- Linear congruence `r · u mod q ∈ a`. -/
def S2ACongr (q : ℕ) (u : Fin 4 → ℤ) (r : S2ARow) (a : List ℕ) : Prop :=
  s2aMemNat a (((r.1 : ℤ) * u 0 + (r.2.1 : ℤ) * u 1 +
    (r.2.2.1 : ℤ) * u 2 + (r.2.2.2 : ℤ) * u 3) % (q : ℤ)).toNat = true

/-- Prime certificate asserting `S2ACongr q u r a` for every `(v, a)` in `tbl`. -/
def S2APrimeCert (B q : ℕ) (m : Fin 4 → ℤ) (r : S2ARow) (tbl : List (S2AVec × List ℕ)) : Prop :=
  ∀ (v u : Fin 4 → ℤ), (∀ i : Fin 4, m i - v i = (B : ℤ) * u i) →
    ∀ a, ((v 0, v 1, v 2, v 3), a) ∈ tbl → S2ACongr q u r a

/-- Builds a balanced `Sieve45NatBST` from a sorted list of natural numbers. -/
def s2aBuildBSTAux : ℕ → List ℕ → Sieve45NatBST
  | 0, _ => .nil
  | _, [] => .nil
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => .nil
    | v :: right => .node v (s2aBuildBSTAux fuel (xs.take mid)) (s2aBuildBSTAux fuel right)

/-- Builds a balanced `Sieve45NatBST` from a sorted list `xs`. -/
def s2aBuildBST (xs : List ℕ) : Sieve45NatBST :=
  s2aBuildBSTAux (xs.length + 1) xs

/-- List of the 12 vectors in `knownVectors45`. -/
def s2aKnownVecs : List S2AVec :=
  [(1, 0, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0),
   (0, 0, 1, 0), (0, 0, -1, 0), (0, 0, 0, 1), (0, 0, 0, -1),
   (1, 1, 1, 1), (-1, -1, -1, -1), (1, 0, 2, 2), (-1, 1, 1, -1)]

theorem s2aMemNat_iff {L : List ℕ} {x : ℕ} : s2aMemNat L x = true ↔ x ∈ L := by
  induction L with
  | nil => simp [s2aMemNat]
  | cons h t ih =>
    simp only [s2aMemNat, List.mem_cons]
    cases hx : Nat.beq x h
    · rw [ih]
      exact ⟨Or.inr, fun h' => h'.elim (fun he => by rw [he, Nat.beq_refl] at hx; cases hx) id⟩
    · simp [Nat.eq_of_beq_eq_true hx]

theorem s2aAll_iff {α : Type} {f : α → Bool} {L : List α} :
    s2aAll f L = true ↔ ∀ x ∈ L, f x = true := by
  induction L with
  | nil => simp [s2aAll]
  | cons h t ih =>
    simp only [s2aAll, List.mem_cons]
    cases fh : f h
    · simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨h, Or.inl rfl, by simp [fh]⟩
    · simp [ih, fh]

theorem s2aAny_iff {α : Type} {f : α → Bool} {L : List α} :
    s2aAny f L = true ↔ ∃ x ∈ L, f x = true := by
  induction L with
  | nil => simp [s2aAny]
  | cons h t ih =>
    simp only [s2aAny, List.mem_cons]
    cases fh : f h
    · simp [ih, fh]
    · simp [fh]

theorem s2aRowEq_iff {a b : S2ARow} : s2aRowEq a b = true ↔ a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp [s2aRowEq, Bool.and_eq_true, Nat.beq_eq, and_assoc]

theorem s2aVecEq_iff {a b : S2AVec} : s2aVecEq a b = true ↔ a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp [s2aVecEq, Bool.and_eq_true, and_assoc]

theorem s2aVecSmall_spec {v : S2AVec} (h : s2aVecSmall v = true) :
    v.1.natAbs < 2 ^ 128 ∧ v.2.1.natAbs < 2 ^ 128 ∧
    v.2.2.1.natAbs < 2 ^ 128 ∧ v.2.2.2.natAbs < 2 ^ 128 := by
  simp only [s2aVecSmall, Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem s2a_good_prime_zmod {p : ℕ} (hp : Sieve45GoodPrime p) :
    (5 : ZMod p) ≠ 0 ∧ (2 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp.1⟩
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hd
    have h2le := hp.1.two_le
    interval_cases p <;> simp_all [Sieve45GoodPrime, Nat.Prime]
  · have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hd
    have h2le := hp.1.two_le
    have := hp.2.1
    omega

/-! ### Part 1: Base-`p` Packed `±`-Coset Method 2 Verifier -/

/-- Executes `n` Harley addition steps unpacking witnesses in base `p` from `b`. -/
def s2aStepBase (p : ℕ) (g2 : Sieve45Div2) : ℕ → ℕ → Sieve45Div2 → Sieve45Div2
  | 0, _, d => d
  | n + 1, b, d =>
    sieve45FNat (b % p) fun w =>
    sieve45FNat (b / p) fun b' =>
    sieve45FDiv2 (sieve45HarleyWit p d g2 w) fun d' =>
      s2aStepBase p g2 n b' d'

/-- Forces a `Sieve45Div` value to WHNF before passing it to continuation `k`. -/
def s2aFDiv {α : Type} (d : Sieve45Div) (k : Sieve45Div → α) : α :=
  match d with
  | none => k none
  | some none => k (some none)
  | some (some (Sum.inl (a, b))) =>
    sieve45FNat a fun a' => sieve45FNat b fun b' => k (some (some (Sum.inl (a', b'))))
  | some (some (Sum.inr d2)) =>
    sieve45FDiv2 d2 fun d2' => k (some (some (Sum.inr d2')))

/-- Executes `rem` Harley steps across a list of base-`p` packed `ℕ` chunks of length `chunkLen`. -/
def s2aStepChunks (p chunkLen : ℕ) (g2 : Sieve45Div2) :
    ℕ → List ℕ → Sieve45Div2 → Sieve45Div2
  | 0, [], d => d
  | _, [], _ => (p, 0, 0, 0)
  | rem, b :: rest, d =>
    let k := min rem chunkLen
    sieve45FNat (rem - k) fun rem' =>
    sieve45FDiv2 (s2aStepBase p g2 k b d) fun d' =>
      s2aStepChunks p chunkLen g2 rem' rest d'

/-- Checks the `allowed`/non-`Vp` exclusion condition at walk index `j` for all coset members. -/
def s2aCheckMemAt (p inv5 q q_tot j : ℕ) (d : Sieve45Div) : List S2ACosetMem → Bool
  | [] => true
  | (_, sign, shift, allowed) :: rest =>
    let ok :=
      if sign then
        s2aMemNat allowed ((j + q_tot - shift) % q) || sieve45NotVp p inv5 d
      else
        s2aMemNat allowed ((shift + q_tot - j) % q) || sieve45NotVp p inv5 (sieve45DivNeg p d)
    match ok with
    | true => s2aCheckMemAt p inv5 q q_tot j d rest
    | false => false

/-- Executes `k` general `sieve45Add` steps, checking canonicity and `s2aCheckMemAt` per step. -/
def s2aCheckSlow (p inv5 q q_tot : ℕ) (g : Sieve45Div) (mems : List S2ACosetMem) :
    ℕ → ℕ → Sieve45Div → Option Sieve45Div
  | 0, _, cur => some cur
  | k + 1, j, cur =>
    s2aFDiv (sieve45Add p cur g) fun nxt =>
    sieve45FNat (j + 1) fun j' =>
    match sieve45DivCanonical p nxt with
    | false => none
    | true =>
      let ok := match nxt with
        | some (some (Sum.inl _)) => s2aCheckMemAt p inv5 q q_tot j' nxt mems
        | _ => true
      match ok with
      | false => none
      | true => s2aCheckSlow p inv5 q q_tot g mems k j' nxt

/-- Verifies a sequence of slow/fast runs covering indices `0 .. q_tot - 1`. -/
def s2aCheckRuns (p inv5 q q_tot chunkLen : ℕ) (g2 : Sieve45Div2) (mems : List S2ACosetMem) :
    ℕ → Sieve45Div → List (ℕ × List ℕ) → Bool
  | j, _, [] => Nat.beq (j + 1) q_tot
  | j, cur, (k, []) :: rest =>
    match s2aCheckSlow p inv5 q q_tot (s45Div2ToDiv g2) mems k j cur with
    | none => false
    | some nxt =>
      sieve45FNat (j + k) fun j' =>
        s2aCheckRuns p inv5 q q_tot chunkLen g2 mems j' nxt rest
  | j, cur, (k, b :: bs) :: rest =>
    match cur with
    | some (some (Sum.inr d2)) =>
      sieve45FDiv2 (s2aStepChunks p chunkLen g2 k (b :: bs) d2) fun d2' =>
      match Nat.blt d2'.1 p with
      | false => false
      | true =>
        sieve45FNat (j + k) fun j' =>
          s2aCheckRuns p inv5 q q_tot chunkLen g2 mems j' (s45Div2ToDiv d2') rest
    | _ => false

/-- Verifies that a coset member links cleanly to `repV` via `±(startD + shift • g)`. -/
def s2aCheckMemberLink (p q_tot : ℕ) (g startD : Sieve45Div) (repV : S2AVec)
    (mem : S2ACosetMem) : Bool :=
  let (v, sign, shift, _) := mem
  Nat.blt shift q_tot && s2aVecSmall v &&
  if sign && s2aVecEq v repV && Nat.beq shift 0 then
    true
  else if !sign && s2aVecEq v (-repV.1, -repV.2.1, -repV.2.2.1, -repV.2.2.2) &&
      Nat.beq shift 0 then
    true
  else
    s2aFDiv (sieve45Nsmul p shift g) fun sg =>
    s2aFDiv (if Nat.beq shift 0 then startD else sieve45Add p startD sg) fun dShift =>
    s2aFDiv (sieve45LinComb p v.1 v.2.1 v.2.2.1 v.2.2.2) fun lv =>
    let target := if sign then dShift else sieve45DivNeg p dShift
    (Nat.beq shift 0 || sieve45DivCanonical p sg) &&
    sieve45DivCanonical p dShift && sieve45DivCanonical p lv && sieve45DivEq lv target

/-- Verifies a single `±`-coset walk certificate. -/
def s2aCheckCosetWalk (p inv5 q q_tot chunkLen : ℕ) (g2 : Sieve45Div2)
    (w : S2ACosetWalk) : Bool :=
  let (repV, mems, runs) := w
  let g := s45Div2ToDiv g2
  s2aFDiv (sieve45LinComb p repV.1 repV.2.1 repV.2.2.1 repV.2.2.2) fun startD =>
  s2aVecSmall repV &&
  sieve45DivCanonical p startD &&
  s2aCheckMemAt p inv5 q q_tot 0 startD mems &&
  s2aAll (s2aCheckMemberLink p q_tot g startD repV) mems &&
  s2aCheckRuns p inv5 q q_tot chunkLen g2 mems 0 startD runs

/-- Extracts the flat `(vec, allowed)` table covered by a list of `±`-coset walks. -/
def s2aWalksTable : List S2ACosetWalk → List (S2AVec × List ℕ)
  | [] => []
  | (_, mems, _) :: rest => mems.map (fun m => (m.1, m.2.2.2)) ++ s2aWalksTable rest

private theorem sieve45FNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : sieve45FNat n k = k n := by
  cases n <;> rfl

private theorem sieve45FDiv2_eq {α : Type} (d : Sieve45Div2) (k : Sieve45Div2 → α) :
    sieve45FDiv2 d k = k d := by
  rcases d with ⟨u1, u0, v1, v0⟩
  simp only [sieve45FDiv2, sieve45FNat_eq]

private theorem s2aFDiv_eq {α : Type} (d : Sieve45Div) (k : Sieve45Div → α) :
    s2aFDiv d k = k d := by
  rcases d with _ | _ | ⟨⟨a, b⟩ | d2⟩
  · rfl
  · rfl
  · simp only [s2aFDiv, sieve45FNat_eq]
  · simp only [s2aFDiv, sieve45FDiv2_eq]

private theorem s2aStepBase_sticky (p : ℕ) (g2 : Sieve45Div2) :
    ∀ (n b : ℕ) (d : Sieve45Div2), d.1 = p → (s2aStepBase p g2 n b d).1 = p
  | 0, _, _, hd => hd
  | n + 1, b, d, hd => by
    simp only [s2aStepBase, sieve45FNat_eq, sieve45FDiv2_eq]
    apply s2aStepBase_sticky
    simp [sieve45HarleyWit, hd]

private theorem s2aStepChunks_sticky (p chunkLen : ℕ) (g2 : Sieve45Div2) :
    ∀ (chunks : List ℕ) (rem : ℕ) (d : Sieve45Div2),
      d.1 = p → (s2aStepChunks p chunkLen g2 rem chunks d).1 = p
  | [], 0, _, hd => hd
  | [], _ + 1, _, _ => rfl
  | b :: rest, rem, d, hd => by
    simp only [s2aStepChunks, sieve45FNat_eq, sieve45FDiv2_eq]
    exact s2aStepChunks_sticky p chunkLen g2 rest _ _ (s2aStepBase_sticky p g2 _ b d hd)

private theorem s2aStepBase_sound {p : ℕ} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) {g2 : Sieve45Div2}
    (hvg : valid (s45Div2ToDiv g2)) :
    ∀ (n b : ℕ) (d : Sieve45Div2),
      valid (s45Div2ToDiv d) →
      (s2aStepBase p g2 n b d).1 ≠ p →
      valid (s45Div2ToDiv (s2aStepBase p g2 n b d)) ∧
      toJ (s45Div2ToDiv (s2aStepBase p g2 n b d)) =
        toJ (s45Div2ToDiv d) + (n : ℕ) • toJ (s45Div2ToDiv g2) ∧
      ∀ k, 1 ≤ k → k ≤ n →
        ∃ d2 : Sieve45Div2, valid (s45Div2ToDiv d2) ∧
          toJ (s45Div2ToDiv d2) = toJ (s45Div2ToDiv d) + (k : ℕ) • toJ (s45Div2ToDiv g2)
  | 0, _, d, hvd, _ => ⟨hvd, by simp [s2aStepBase], fun _ h1 h0 => by omega⟩
  | n + 1, b, d, hvd, hne => by
    simp only [s2aStepBase, sieve45FNat_eq, sieve45FDiv2_eq] at hne ⊢
    set d1 := sieve45HarleyWit p d g2 (b % p)
    have hd1_ne : d1.1 ≠ p := fun h => hne (s2aStepBase_sticky p g2 n (b / p) d1 h)
    obtain ⟨hvd1, hJ1⟩ := hM.2.2.2.2.2.2.2.2.2.1 d g2 (b % p) hvd hvg hd1_ne
    obtain ⟨hvf, hJf, hmid⟩ := s2aStepBase_sound hM hvg n (b / p) d1 hvd1 hne
    refine ⟨hvf, ?_, ?_⟩
    · rw [hJf, hJ1, add_assoc, succ_nsmul']
    · intro k hk1 hkn
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => exact ⟨d1, hvd1, by simpa [one_nsmul] using hJ1⟩
        | succ k'' =>
          obtain ⟨d2, hvd2, hJd2⟩ := hmid (k'' + 1) (by omega) (by omega)
          exact ⟨d2, hvd2, by rw [hJd2, hJ1, add_assoc, ← succ_nsmul']⟩

private theorem s2aStepChunks_sound {p chunkLen : ℕ} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) {g2 : Sieve45Div2}
    (hvg : valid (s45Div2ToDiv g2)) :
    ∀ (chunks : List ℕ) (rem : ℕ) (d : Sieve45Div2),
      valid (s45Div2ToDiv d) →
      (s2aStepChunks p chunkLen g2 rem chunks d).1 ≠ p →
      valid (s45Div2ToDiv (s2aStepChunks p chunkLen g2 rem chunks d)) ∧
      toJ (s45Div2ToDiv (s2aStepChunks p chunkLen g2 rem chunks d)) =
        toJ (s45Div2ToDiv d) + (rem : ℕ) • toJ (s45Div2ToDiv g2) ∧
      ∀ k, 1 ≤ k → k ≤ rem →
        ∃ d2 : Sieve45Div2, valid (s45Div2ToDiv d2) ∧
          toJ (s45Div2ToDiv d2) = toJ (s45Div2ToDiv d) + (k : ℕ) • toJ (s45Div2ToDiv g2)
  | [], 0, d, hvd, _ => ⟨hvd, by simp [s2aStepChunks], fun _ h1 h0 => by omega⟩
  | [], _ + 1, _, _, hne => absurd rfl hne
  | b :: rest, rem, d, hvd, hne => by
    simp only [s2aStepChunks, sieve45FNat_eq, sieve45FDiv2_eq] at hne ⊢
    set k := min rem chunkLen
    set d1 := s2aStepBase p g2 k b d
    have hd1_ne : d1.1 ≠ p := fun h => hne (s2aStepChunks_sticky p chunkLen g2 rest (rem - k) d1 h)
    obtain ⟨hvd1, hJ1, hmid1⟩ := s2aStepBase_sound hM hvg k b d hvd hd1_ne
    obtain ⟨hvf, hJf, hmid2⟩ := s2aStepChunks_sound hM hvg rest (rem - k) d1 hvd1 hne
    have hsum : k + (rem - k) = rem := Nat.add_sub_of_le (Nat.min_le_left rem chunkLen)
    refine ⟨hvf, ?_, ?_⟩
    · rw [hJf, hJ1, add_assoc, ← add_nsmul, hsum]
    · intro j hj1 hjr
      by_cases hjk : j ≤ k
      · exact hmid1 j hj1 hjk
      · obtain ⟨d2, hvd2, hJd2⟩ := hmid2 (j - k) (by omega) (by omega)
        refine ⟨d2, hvd2, ?_⟩
        rw [hJd2, hJ1, add_assoc, ← add_nsmul, Nat.add_sub_of_le (by omega)]

private theorem not_vp_contradiction {p inv5 : ℕ} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hinv5 : (5 * inv5) % p = 1)
    {x y W : ZMod p} (hW : W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5)
    (hnot : sieve45NotVp p inv5 (s45Deg1 x.val y.val) = true) : False := by
  have his : sieve45IsSq p ((4 * inv5 % p * y.val + 5) % p) = false := by
    simpa [sieve45NotVp] using hnot
  have hne := hM.2.2.2.2.2.2.2.2.2.2.1 _ his W
  apply hne
  rw [hW]
  have h5inv : (inv5 : ZMod p) = (5 : ZMod p)⁻¹ := by
    have h1 : ((5 * inv5 : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, hinv5]; simp
    push_cast at h1
    exact eq_inv_of_mul_eq_one_right h1
  rw [← h5inv, ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_mod, ZMod.natCast_zmod_val]
  push_cast
  ring

private theorem s2aCheckMemAt_sound {p inv5 q q_tot j : ℕ}
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] {h2 : (2 : ZMod p) ≠ 0}
    {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hinv5 : (5 * inv5) % p = 1)
    {d : Sieve45Div} (hvd : valid d) :
    ∀ (mems : List S2ACosetMem), s2aCheckMemAt p inv5 q q_tot j d mems = true →
      ∀ mem ∈ mems,
        ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
          (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
          W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5 →
          (if mem.2.1 then toJ d = j45Point x y hy hs else -(toJ d) = j45Point x y hy hs) →
          s2aMemNat mem.2.2.2
            (if mem.2.1 then (j + q_tot - mem.2.2.1) % q else (mem.2.2.1 + q_tot - j) % q) = true
  | [], _, _, hmem => by cases hmem
  | (v, sign, shift, allowed) :: rest, hchk, mem, hmem => by
    simp only [s2aCheckMemAt] at hchk
    split at hchk
    · rename_i hok
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · intro x y W hy hs hW hJ
        have hvpt := hM.2.2.1 x y hy
        have hJpt := hM.2.2.2.1 x y hy hs
        cases sign
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hok hJ ⊢
          rcases hok with hok | hnot
          · exact hok
          · obtain ⟨hvneg, hJneg⟩ := hM.2.2.2.2.2.2.2.1 d hvd
            have hdeq : sieve45DivNeg p d = s45Deg1 x.val y.val :=
              hM.2.2.2.2.2.1 _ _ hvneg hvpt (by rw [hJneg, hJ, hJpt])
            rw [hdeq] at hnot
            exact (not_vp_contradiction hM hinv5 hW hnot).elim
        · simp only [↓reduceIte, Bool.or_eq_true] at hok hJ ⊢
          rcases hok with hok | hnot
          · exact hok
          · have hdeq : d = s45Deg1 x.val y.val :=
              hM.2.2.2.2.2.1 _ _ hvd hvpt (by rw [hJ, hJpt])
            rw [hdeq] at hnot
            exact (not_vp_contradiction hM hinv5 hW hnot).elim
      · exact s2aCheckMemAt_sound hM hinv5 hvd rest hchk mem hrest
    · exact Bool.noConfusion hchk

private theorem s2aCheckMemAt_of_not_deg1 {p : ℕ}
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] {h2 : (2 : ZMod p) ≠ 0}
    {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) {d : Sieve45Div} (hvd : valid d)
    (hnd1 : ∀ a b, d ≠ s45Deg1 a b) :
    ∀ (mem : S2ACosetMem) (x y : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
      (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
      (if mem.2.1 then toJ d = j45Point x y hy hs else -(toJ d) = j45Point x y hy hs) →
      False := by
  intro mem x y hy hs hJ
  have hvpt := hM.2.2.1 x y hy
  have hJpt := hM.2.2.2.1 x y hy hs
  cases hsign : mem.2.1
  · simp only [hsign, Bool.false_eq_true, ↓reduceIte] at hJ
    obtain ⟨hvneg, hJneg⟩ := hM.2.2.2.2.2.2.2.1 d hvd
    have hdeq : sieve45DivNeg p d = s45Deg1 x.val y.val :=
      hM.2.2.2.2.2.1 _ _ hvneg hvpt (by rw [hJneg, hJ, hJpt])
    cases d with
    | none => simp [sieve45DivNeg] at hdeq
    | some o =>
      cases o with
      | none => simp [sieve45DivNeg] at hdeq
      | some s =>
        cases s with
        | inl ab => exact hnd1 ab.1 ab.2 rfl
        | inr _ => simp [sieve45DivNeg] at hdeq
  · simp only [hsign, ↓reduceIte] at hJ
    have hdeq : d = s45Deg1 x.val y.val := hM.2.2.2.2.2.1 _ _ hvd hvpt (by rw [hJ, hJpt])
    exact hnd1 x.val y.val hdeq

/-- Pointwise exclusion invariant at walk index `t` relative to `startD` and `g`. -/
def S2AWalkSafeAt (p q q_tot : ℕ) [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    (toJ : Sieve45Div → J45 (ZMod p)) (startD g : Sieve45Div)
    (mems : List S2ACosetMem) (t : ℕ) : Prop :=
  ∀ mem ∈ mems,
    ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
      (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
      W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5 →
      (if mem.2.1 then toJ startD + (t : ℕ) • toJ g = j45Point x y hy hs
       else -(toJ startD + (t : ℕ) • toJ g) = j45Point x y hy hs) →
      s2aMemNat mem.2.2.2
        (if mem.2.1 then (t + q_tot - mem.2.2.1) % q else (mem.2.2.1 + q_tot - t) % q) = true

private theorem s2aCheckSlow_sound {p inv5 q q_tot : ℕ}
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] {h2 : (2 : ZMod p) ≠ 0}
    {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hComb : Sieve45CombSound) (hM : Sieve45ArithModel p h2 valid toJ)
    (hinv5 : (5 * inv5) % p = 1) {startD g : Sieve45Div} (hvg : valid g)
    (mems : List S2ACosetMem) :
    ∀ (k j : ℕ) (cur nxt : Sieve45Div),
      valid cur → toJ cur = toJ startD + (j : ℕ) • toJ g →
      s2aCheckSlow p inv5 q q_tot g mems k j cur = some nxt →
      valid nxt ∧ toJ nxt = toJ startD + (j + k : ℕ) • toJ g ∧
      ∀ t, j < t → t ≤ j + k → S2AWalkSafeAt p q q_tot toJ startD g mems t
  | 0, j, cur, nxt, hvc, hJc, hchk => by
    simp only [s2aCheckSlow, Option.some.injEq] at hchk
    subst hchk
    exact ⟨hvc, by simpa using hJc, fun _ h1 h2 => by omega⟩
  | k + 1, j, cur, nxt, hvc, hJc, hchk => by
    simp only [s2aCheckSlow, s2aFDiv_eq, sieve45FNat_eq] at hchk
    generalize hcur1_def : sieve45Add p cur g = cur1 at hchk
    cases hcan : sieve45DivCanonical p cur1
    · rw [hcan] at hchk; cases hchk
    · rw [hcan] at hchk
      have hne : sieve45Add p cur g ≠ s45Invalid := by
        rw [hcur1_def]; exact hComb.2.1 p cur1 hcan
      obtain ⟨hv1, hJ1⟩ := hM.2.2.2.2.2.2.2.2.1 cur g hvc hvg hne
      rw [hcur1_def] at hv1 hJ1
      have hJ1' : toJ cur1 = toJ startD + (j + 1 : ℕ) • toJ g := by
        rw [hJ1, hJc, add_assoc, succ_nsmul]
      have hstep : S2AWalkSafeAt p q q_tot toJ startD g mems (j + 1) ∧
          s2aCheckSlow p inv5 q q_tot g mems k (j + 1) cur1 = some nxt := by
        cases cur1 with
        | none => exact absurd hcur1_def hne
        | some o =>
          cases o with
          | none =>
            refine ⟨fun mem _ x y _ hy hs _ hJ => ?_, hchk⟩
            rw [← hJ1'] at hJ
            exact (s2aCheckMemAt_of_not_deg1 hM hv1 (fun _ _ h => by cases h)
              mem x y hy hs hJ).elim
          | some s =>
            cases s with
            | inl ab =>
              simp only at hchk
              cases hm : s2aCheckMemAt p inv5 q q_tot (j + 1) (some (some (Sum.inl ab))) mems
              · rw [hm] at hchk; cases hchk
              · rw [hm] at hchk
                refine ⟨fun mem hmem x y W hy hs hW hJ => ?_, hchk⟩
                rw [← hJ1'] at hJ
                exact s2aCheckMemAt_sound hM hinv5 hv1 mems hm mem hmem x y W hy hs hW hJ
            | inr d2 =>
              refine ⟨fun mem _ x y _ hy hs _ hJ => ?_, hchk⟩
              rw [← hJ1'] at hJ
              exact (s2aCheckMemAt_of_not_deg1 hM hv1 (fun _ _ h => by cases h)
                mem x y hy hs hJ).elim
      obtain ⟨hvn, hJn, hmid⟩ := s2aCheckSlow_sound hComb hM hinv5 hvg mems k (j + 1) cur1 nxt
        hv1 hJ1' hstep.2
      refine ⟨hvn, by rwa [show j + 1 + k = j + (k + 1) by omega] at hJn, ?_⟩
      intro t ht1 ht2
      by_cases hteq : t = j + 1
      · rw [hteq]; exact hstep.1
      · exact hmid t (by omega) (by omega)

private theorem s2aCheckRuns_sound {p inv5 q q_tot chunkLen : ℕ}
    [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] {h2 : (2 : ZMod p) ≠ 0}
    {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hComb : Sieve45CombSound) (hM : Sieve45ArithModel p h2 valid toJ)
    (hinv5 : (5 * inv5) % p = 1) {startD : Sieve45Div} {g2 : Sieve45Div2}
    (hvg : valid (s45Div2ToDiv g2)) (mems : List S2ACosetMem) :
    ∀ (runs : List (ℕ × List ℕ)) (j : ℕ) (cur : Sieve45Div),
      valid cur → toJ cur = toJ startD + (j : ℕ) • toJ (s45Div2ToDiv g2) →
      s2aCheckRuns p inv5 q q_tot chunkLen g2 mems j cur runs = true →
      ∀ t, j < t → t < q_tot → S2AWalkSafeAt p q q_tot toJ startD (s45Div2ToDiv g2) mems t
  | [], j, _, _, _, hchk => by
    simp only [s2aCheckRuns] at hchk
    have hq : j + 1 = q_tot := Nat.eq_of_beq_eq_true hchk
    intro t h1 h2; omega
  | (k, []) :: rest, j, cur, hvc, hJc, hchk => by
    simp only [s2aCheckRuns] at hchk
    cases hs : s2aCheckSlow p inv5 q q_tot (s45Div2ToDiv g2) mems k j cur with
    | none => simp [hs] at hchk
    | some nxt =>
      simp only [hs, sieve45FNat_eq] at hchk
      obtain ⟨hvn, hJn, hmid⟩ :=
        s2aCheckSlow_sound hComb hM hinv5 hvg mems k j cur nxt hvc hJc hs
      have hrest := s2aCheckRuns_sound hComb hM hinv5 hvg mems rest (j + k) nxt hvn hJn hchk
      intro t ht1 ht2
      by_cases htk : t ≤ j + k
      · exact hmid t ht1 htk
      · exact hrest t (by omega) ht2
  | (k, b :: bs) :: rest, j, cur, hvc, hJc, hchk => by
    simp only [s2aCheckRuns] at hchk
    cases cur with
    | none => simp at hchk
    | some o =>
      cases o with
      | none => simp at hchk
      | some s =>
        cases s with
        | inl _ => simp at hchk
        | inr d2 =>
          simp only [sieve45FDiv2_eq] at hchk
          set d2' := s2aStepChunks p chunkLen g2 k (b :: bs) d2
          cases hlt : Nat.blt d2'.1 p
          · simp [d2', hlt] at hchk
          · simp only [d2', hlt, sieve45FNat_eq] at hchk
            have hne : d2'.1 ≠ p := Nat.ne_of_lt (Nat.blt_eq.mp hlt)
            obtain ⟨hvd', hJd', hmid⟩ :=
              s2aStepChunks_sound hM hvg (b :: bs) k d2 hvc hne
            have hJd'' : toJ (s45Div2ToDiv d2') =
                toJ startD + (j + k : ℕ) • toJ (s45Div2ToDiv g2) := by
              rw [hJd', hJc, add_assoc, ← add_nsmul]
            have hrest := s2aCheckRuns_sound hComb hM hinv5 hvg mems rest (j + k)
              (s45Div2ToDiv d2') hvd' hJd'' hchk
            intro t ht1 ht2
            by_cases htk : t ≤ j + k
            · obtain ⟨dm, hvdm, hJdm⟩ := hmid (t - j) (by omega) (by omega)
              have hJdm' : toJ (s45Div2ToDiv dm) =
                  toJ startD + (t : ℕ) • toJ (s45Div2ToDiv g2) := by
                rw [hJdm, hJc, add_assoc, ← add_nsmul, Nat.add_sub_of_le (by omega)]
              intro mem _ x y _ hy hs _ hJ
              rw [← hJdm'] at hJ
              exact (s2aCheckMemAt_of_not_deg1 hM hvdm (fun _ _ h => by cases h)
                mem x y hy hs hJ).elim
            · exact hrest t (by omega) ht2

/-- Verified prime-level M2 group setup (proved once per `(stage, prime)`). -/
def S2AM2Setup (B q : ℕ) (m : Fin 4 → ℤ) (p inv5 q_tot : ℕ)
    (c : S2ARow) (g2 : Sieve45Div2) (r : S2ARow) : Prop :=
  Sieve45GoodPrime p ∧ (5 * inv5) % p = 1 ∧ 0 < q ∧ 0 < q_tot ∧ q_tot < 2 ^ 128 ∧ q ∣ q_tot ∧
  (c.1 % q = r.1 ∧ c.2.1 % q = r.2.1 ∧ c.2.2.1 % q = r.2.2.1 ∧ c.2.2.2 % q = r.2.2.2) ∧
  ∀ [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0),
    ∃ (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
      Sieve45ArithModel p h2 valid toJ ∧
      valid (s45Div2ToDiv g2) ∧
      (q_tot : ℤ) • toJ (s45Div2ToDiv g2) = 0 ∧
      (B : ℤ) • sieve45BasisModP p h2 0 = (c.1 : ℤ) • toJ (s45Div2ToDiv g2) ∧
      (B : ℤ) • sieve45BasisModP p h2 1 = (c.2.1 : ℤ) • toJ (s45Div2ToDiv g2) ∧
      (B : ℤ) • sieve45BasisModP p h2 2 = (c.2.2.1 : ℤ) • toJ (s45Div2ToDiv g2) ∧
      (B : ℤ) • sieve45BasisModP p h2 3 = (c.2.2.2 : ℤ) • toJ (s45Div2ToDiv g2) ∧
      ∃ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        j45Point x y hy hs =
          m 0 • sieve45BasisModP p h2 0 + m 1 • sieve45BasisModP p h2 1 +
          m 2 • sieve45BasisModP p h2 2 + m 3 • sieve45BasisModP p h2 3 ∧
        W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5

/-- Verifies a prime-level M2 setup once from `sieve45M2SetupCheck`. -/
theorem s2a_m2_setup_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m)
    (p inv5 B q q_tot : ℕ) (c : S2ARow) (i_gen : Fin 4) (g2 : Sieve45Div2) (r : S2ARow)
    (hPrime : Nat.Prime p)
    (hchk : (p != 2 && p != 5 && p != 29 && p != 1009 &&
      Nat.beq ((5 * inv5) % p) 1 && Nat.blt 0 q && Nat.blt 0 q_tot &&
      Nat.beq (q_tot % q) 0 &&
      Nat.blt B (2 ^ 128) && Nat.blt q_tot (2 ^ 128) &&
      Nat.blt c.1 (2 ^ 128) && Nat.blt c.2.1 (2 ^ 128) &&
      Nat.blt c.2.2.1 (2 ^ 128) && Nat.blt c.2.2.2 (2 ^ 128) &&
      Nat.beq (c.1 % q) r.1 && Nat.beq (c.2.1 % q) r.2.1 &&
      Nat.beq (c.2.2.1 % q) r.2.2.1 && Nat.beq (c.2.2.2 % q) r.2.2.2 &&
      sieve45M2SetupCheck p B q_tot c.1 c.2.1 c.2.2.1 c.2.2.2 i_gen g2) = true) :
    S2AM2Setup B q m p inv5 q_tot c g2 r := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.beq_eq, Nat.blt_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp2, hp5⟩, hp29⟩, hp1009⟩, hinv5⟩, hq⟩, hqt⟩, hqd⟩,
    hB⟩, hqt128⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hsetup⟩
  have hp : Sieve45GoodPrime p := ⟨hPrime, hp2, hp5, hp29, hp1009⟩
  refine ⟨hp, hinv5, hq, hqt, hqt128, Nat.dvd_of_mod_eq_zero hqd, ⟨hr0, hr1, hr2, hr3⟩, ?_⟩
  intro _ _ h2_ne
  rcases hArith p hp h2_ne with ⟨valid, toJ, hM⟩
  rcases hComb.2.2.2.2.2.1 p B q_tot c.1 c.2.1 c.2.2.1 c.2.2.2 i_gen g2 h2_ne valid toJ hM
    hB hqt128 hc0 hc1 hc2 hc3 hsetup with ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
  exact ⟨valid, toJ, hM, hvg, hord, hb0, hb1, hb2, hb3, hgp p hp h2_ne⟩

private theorem s2a_mod_row_eq {q : ℕ} {c r : S2ARow}
    (hrow : c.1 % q = r.1 ∧ c.2.1 % q = r.2.1 ∧ c.2.2.1 % q = r.2.2.1 ∧ c.2.2.2 % q = r.2.2.2)
    (u : Fin 4 → ℤ) :
    ((c.1 : ℤ) * u 0 + (c.2.1 : ℤ) * u 1 + (c.2.2.1 : ℤ) * u 2 + (c.2.2.2 : ℤ) * u 3) % (q : ℤ) =
    ((r.1 : ℤ) * u 0 + (r.2.1 : ℤ) * u 1 +
      (r.2.2.1 : ℤ) * u 2 + (r.2.2.2 : ℤ) * u 3) % (q : ℤ) := by
  have h0 : (c.1 : ℤ) = (r.1 : ℤ) + (q : ℤ) * (c.1 / q : ℕ) := by
    have := Nat.div_add_mod c.1 q; omega
  have h1 : (c.2.1 : ℤ) = (r.2.1 : ℤ) + (q : ℤ) * (c.2.1 / q : ℕ) := by
    have := Nat.div_add_mod c.2.1 q; omega
  have h2 : (c.2.2.1 : ℤ) = (r.2.2.1 : ℤ) + (q : ℤ) * (c.2.2.1 / q : ℕ) := by
    have := Nat.div_add_mod c.2.2.1 q; omega
  have h3 : (c.2.2.2 : ℤ) = (r.2.2.2 : ℤ) + (q : ℤ) * (c.2.2.2 / q : ℕ) := by
    have := Nat.div_add_mod c.2.2.2 q; omega
  rw [show (c.1 : ℤ) * u 0 + (c.2.1 : ℤ) * u 1 + (c.2.2.1 : ℤ) * u 2 + (c.2.2.2 : ℤ) * u 3 =
    ((r.1 : ℤ) * u 0 + (r.2.1 : ℤ) * u 1 + (r.2.2.1 : ℤ) * u 2 + (r.2.2.2 : ℤ) * u 3) +
    (q : ℤ) * ((c.1 / q : ℕ) * u 0 + (c.2.1 / q : ℕ) * u 1 +
      (c.2.2.1 / q : ℕ) * u 2 + (c.2.2.2 / q : ℕ) * u 3) by
    linear_combination u 0 * h0 + u 1 * h1 + u 2 * h2 + u 3 * h3,
    Int.add_mul_emod_self_left]

private theorem s2a_coset_walk_sound (hComb : Sieve45CombSound)
    {B q : ℕ} {m : Fin 4 → ℤ} {p inv5 q_tot chunkLen : ℕ}
    {c : S2ARow} {g2 : Sieve45Div2} {r : S2ARow}
    (hs : S2AM2Setup B q m p inv5 q_tot c g2 r) (w : S2ACosetWalk)
    (hchk : s2aCheckCosetWalk p inv5 q q_tot chunkLen g2 w = true) :
    S2APrimeCert B q m r (w.2.1.map fun mem => (mem.1, mem.2.2.2)) := by
  rcases hs with ⟨hp, hinv5, hq, hqt, hqt128, hqd, hrow, hmodel⟩
  obtain ⟨h5_ne, h2_ne⟩ := s2a_good_prime_zmod hp
  have : Fact p.Prime := ⟨hp.1⟩
  have : Fact ((5 : ZMod p) ≠ 0) := ⟨h5_ne⟩
  rcases hmodel h2_ne with ⟨valid, toJ, hM, hvg, hord, hb0, hb1, hb2, hb3, hpt_ex⟩
  rcases w with ⟨repV, mems, runs⟩
  simp only [s2aCheckCosetWalk, s2aFDiv_eq, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hrepS, hstartCan⟩, hmem0⟩, hlinks⟩, hruns⟩
  set g := s45Div2ToDiv g2
  set startD := sieve45LinComb p repV.1 repV.2.1 repV.2.2.1 repV.2.2.2
  obtain ⟨hr0, hr1, hr2, hr3⟩ := s2aVecSmall_spec hrepS
  obtain ⟨hvStart, hJStart⟩ := hComb.2.2.2.2.1 p h2_ne valid toJ hM
    repV.1 repV.2.1 repV.2.2.1 repV.2.2.2 hr0 hr1 hr2 hr3 (hComb.2.1 p startD hstartCan)
  change valid startD at hvStart
  change toJ startD = repV.1 • sieve45BasisModP p h2_ne 0 + repV.2.1 • sieve45BasisModP p h2_ne 1 +
    repV.2.2.1 • sieve45BasisModP p h2_ne 2 + repV.2.2.2 • sieve45BasisModP p h2_ne 3 at hJStart
  have hsafe_all : ∀ t < q_tot, S2AWalkSafeAt p q q_tot toJ startD g mems t := by
    intro t ht
    cases t with
    | zero =>
      intro mem hmem x y W hy hs' hW hJ
      simp only [zero_nsmul, add_zero] at hJ
      exact s2aCheckMemAt_sound hM hinv5 hvStart mems hmem0 mem hmem x y W hy hs' hW hJ
    | succ t' =>
      exact s2aCheckRuns_sound hComb hM hinv5 hvg mems runs 0 startD hvStart
        (by simp) hruns (t' + 1) (by omega) ht
  intro v u hmu a hva
  rw [List.mem_map] at hva
  rcases hva with ⟨mem, hmem_in, hpair⟩
  rcases mem with ⟨mv, sign, shift, allowed⟩
  simp only [Prod.mk.injEq] at hpair
  rcases hpair with ⟨hvEq, rfl⟩
  have hlink := s2aAll_iff.mp hlinks (mv, sign, shift, allowed) hmem_in
  simp only [s2aCheckMemberLink, s2aFDiv_eq, Bool.and_eq_true, Nat.blt_eq] at hlink
  rcases hlink with ⟨⟨hshift_lt, hmvS⟩, hlink_body⟩
  have hJv : (v 0 • sieve45BasisModP p h2_ne 0 + v 1 • sieve45BasisModP p h2_ne 1 +
      v 2 • sieve45BasisModP p h2_ne 2 + v 3 • sieve45BasisModP p h2_ne 3) =
      if sign then toJ startD + (shift : ℕ) • toJ g
      else -(toJ startD + (shift : ℕ) • toJ g) := by
    have hv0 : v 0 = mv.1 := (congrArg Prod.fst hvEq).symm
    have hv1 : v 1 = mv.2.1 := (congrArg (fun z => z.2.1) hvEq).symm
    have hv2 : v 2 = mv.2.2.1 := (congrArg (fun z => z.2.2.1) hvEq).symm
    have hv3 : v 3 = mv.2.2.2 := (congrArg (fun z => z.2.2.2) hvEq).symm
    rw [hv0, hv1, hv2, hv3]
    by_cases hpos : (sign = true ∧ s2aVecEq mv repV = true) ∧ Nat.beq shift 0 = true
    · simp only [s2aVecEq_iff, Nat.beq_eq] at hpos
      rcases hpos with ⟨⟨hsign, hveq⟩, hsh0⟩
      rw [hsign, hveq, hsh0]
      simp only [↓reduceIte, zero_nsmul, add_zero, hJStart]
    · simp only [hpos, ↓reduceIte] at hlink_body
      by_cases hneg : ((!sign) = true ∧
          s2aVecEq mv (-repV.1, -repV.2.1, -repV.2.2.1, -repV.2.2.2) = true) ∧
          Nat.beq shift 0 = true
      · simp only [Bool.not_eq_true', s2aVecEq_iff, Nat.beq_eq] at hneg
        rcases hneg with ⟨⟨hsign, hveq⟩, hsh0⟩
        rw [hsign, hveq, hsh0]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_nsmul, add_zero, hJStart]
        simp only [neg_smul]; abel
      · simp only [hneg, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hlink_body
        rcases hlink_body with ⟨⟨⟨hsgCan, hdCan⟩, hlvCan⟩, hlvEq⟩
        obtain ⟨hm0, hm1, hm2, hm3⟩ := s2aVecSmall_spec hmvS
        obtain ⟨_, hJlv⟩ := hComb.2.2.2.2.1 p h2_ne valid toJ hM
          mv.1 mv.2.1 mv.2.2.1 mv.2.2.2 hm0 hm1 hm2 hm3 (hComb.2.1 p _ hlvCan)
        have hlv_eq := hComb.1 _ _ hlvEq
        have hJdShift : valid (if Nat.beq shift 0 then startD else
              sieve45Add p startD (sieve45Nsmul p shift g)) ∧
            toJ (if Nat.beq shift 0 then startD else
              sieve45Add p startD (sieve45Nsmul p shift g)) =
            toJ startD + (shift : ℕ) • toJ g := by
          by_cases hsh0 : shift = 0
          · subst hsh0; simp [hvStart]
          · have hshb : Nat.beq shift 0 = false := by
              cases hb : Nat.beq shift 0
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true hb) hsh0
            simp only [hshb, Bool.false_eq_true, ↓reduceIte] at hdCan ⊢
            have hsgCan' : sieve45DivCanonical p (sieve45Nsmul p shift g) = true :=
              hsgCan.resolve_left (fun hb => hsh0 (Nat.eq_of_beq_eq_true hb))
            obtain ⟨hvsg, hJsg⟩ := hComb.2.2.1 p h2_ne valid toJ hM shift
              (lt_trans hshift_lt hqt128) g hvg (hComb.2.1 p _ hsgCan')
            obtain ⟨hva', hJa'⟩ := hM.2.2.2.2.2.2.2.2.1 startD _ hvStart hvsg
              (hComb.2.1 p _ hdCan)
            exact ⟨hva', by rw [hJa', hJsg]⟩
        rw [← hJlv, hlv_eq]
        cases sign
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(hM.2.2.2.2.2.2.2.1 _ hJdShift.1).2, hJdShift.2]
        · simp only [↓reduceIte]; exact hJdShift.2
  rcases hpt_ex with ⟨x, y, W, hy, hsm, hpt, hW⟩
  set S : ℤ := (c.1 : ℤ) * u 0 + (c.2.1 : ℤ) * u 1 + (c.2.2.1 : ℤ) * u 2 + (c.2.2.2 : ℤ) * u 3
  have hqt_pos : (0 : ℤ) < (q_tot : ℤ) := Nat.cast_pos.mpr hqt
  set k : ℕ := (S % (q_tot : ℤ)).toNat
  have hk_lt : k < q_tot := by
    have h0 := Int.emod_nonneg S (ne_of_gt hqt_pos)
    have h1 := Int.emod_lt_of_pos S hqt_pos
    omega
  have hk_eq : (k : ℤ) = S % (q_tot : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg S (ne_of_gt hqt_pos))
  have hpt_decomp : j45Point x y hy hsm =
      (v 0 • sieve45BasisModP p h2_ne 0 + v 1 • sieve45BasisModP p h2_ne 1 +
       v 2 • sieve45BasisModP p h2_ne 2 + v 3 • sieve45BasisModP p h2_ne 3) +
      (k : ℕ) • toJ g := by
    have hm_eq : ∀ i : Fin 4, m i = v i + (B : ℤ) * u i := fun i => by linarith [hmu i]
    rw [hpt, hm_eq 0, hm_eq 1, hm_eq 2, hm_eq 3]
    have hsplit : (v 0 + (B : ℤ) * u 0) • sieve45BasisModP p h2_ne 0 +
        (v 1 + (B : ℤ) * u 1) • sieve45BasisModP p h2_ne 1 +
        (v 2 + (B : ℤ) * u 2) • sieve45BasisModP p h2_ne 2 +
        (v 3 + (B : ℤ) * u 3) • sieve45BasisModP p h2_ne 3 =
      (v 0 • sieve45BasisModP p h2_ne 0 + v 1 • sieve45BasisModP p h2_ne 1 +
       v 2 • sieve45BasisModP p h2_ne 2 + v 3 • sieve45BasisModP p h2_ne 3) +
      (u 0 • ((B : ℤ) • sieve45BasisModP p h2_ne 0) +
       u 1 • ((B : ℤ) • sieve45BasisModP p h2_ne 1) +
       u 2 • ((B : ℤ) • sieve45BasisModP p h2_ne 2) +
       u 3 • ((B : ℤ) • sieve45BasisModP p h2_ne 3)) := by
      simp only [add_smul, mul_comm (B : ℤ), mul_smul]; abel
    rw [hsplit, hb0, hb1, hb2, hb3]; congr 1
    have hS : u 0 • (c.1 : ℤ) • toJ g + u 1 • (c.2.1 : ℤ) • toJ g +
        u 2 • (c.2.2.1 : ℤ) • toJ g + u 3 • (c.2.2.2 : ℤ) • toJ g = S • toJ g := by
      simp only [← mul_smul, ← add_smul]; congr 1; dsimp only [S]; ring
    rw [hS, ← natCast_zsmul]
    have hdiv : S = (k : ℤ) + (q_tot : ℤ) * (S / (q_tot : ℤ)) := by
      rw [hk_eq]; linarith [Int.emod_add_mul_ediv S (q_tot : ℤ)]
    rw [hdiv, add_smul, mul_comm (q_tot : ℤ), mul_smul, hord, smul_zero, add_zero]
  have hk_mod_q : k % q = (((r.1 : ℤ) * u 0 + (r.2.1 : ℤ) * u 1 +
      (r.2.2.1 : ℤ) * u 2 + (r.2.2.2 : ℤ) * u 3) % (q : ℤ)).toNat := by
    rw [← s2a_mod_row_eq hrow u]
    have hq_dvd_z : (q : ℤ) ∣ (q_tot : ℤ) := Int.natCast_dvd_natCast.mpr hqd
    have heq_z : ((k % q : ℕ) : ℤ) = S % (q : ℤ) := by
      rw [Int.natCast_emod, hk_eq, Int.emod_emod_of_dvd S hq_dvd_z]
    rw [← heq_z, Int.toNat_natCast]
  rw [S2ACongr, ← hk_mod_q]
  have hord_nat : (q_tot : ℕ) • toJ g = 0 := by rw [← natCast_zsmul]; exact hord
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte] at hJv
    set tw := (shift + q_tot - k) % q_tot
    have htw_lt : tw < q_tot := Nat.mod_lt _ hqt
    have hJtw : -(toJ startD + (tw : ℕ) • toJ g) = j45Point x y hy hsm := by
      rw [hpt_decomp, hJv]
      have hcong : ((tw + k : ℕ) : ℤ) - (shift : ℤ) =
          (q_tot : ℤ) * ((((tw + k : ℕ) : ℤ) - (shift : ℤ)) / (q_tot : ℤ)) := by
        have hd : (q_tot : ℤ) ∣ ((tw + k : ℕ) : ℤ) - (shift : ℤ) := by
          have : (tw + k) % q_tot = shift % q_tot := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              Nat.sub_add_cancel (by omega : k ≤ shift + q_tot), Nat.add_mod_right]
          have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
            (by exact_mod_cast this :
              ((tw + k : ℕ) : ℤ) % (q_tot : ℤ) = (shift : ℤ) % (q_tot : ℤ))
          exact Int.dvd_of_emod_eq_zero h1
        exact (Int.mul_ediv_cancel' hd).symm
      have hdiff : ((tw : ℕ) : ℤ) • toJ g + ((k : ℕ) : ℤ) • toJ g = ((shift : ℕ) : ℤ) • toJ g := by
        have h0 : (((tw + k : ℕ) : ℤ) - (shift : ℤ)) • toJ g = 0 := by
          rw [hcong, mul_comm (q_tot : ℤ), mul_smul, hord, smul_zero]
        rw [Nat.cast_add, add_sub_assoc, add_smul, sub_smul] at h0
        abel_nf at h0 ⊢
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_assoc] using h0)
      rw [← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul] at *
      have hsub : -((shift : ℤ) • toJ g) + (k : ℤ) • toJ g = -((tw : ℤ) • toJ g) := by
        rw [← hdiff]; abel
      rw [neg_add, neg_add, add_assoc, hsub]
    have hsafe := hsafe_all tw htw_lt (mv, false, shift, allowed) hmem_in x y W hy hsm hW hJtw
    simp only [Bool.false_eq_true, ↓reduceIte] at hsafe
    have hidx : (shift + q_tot - tw) % q = k % q := by
      have h1 : (shift + q_tot - tw) % q_tot = k % q_tot := by
        by_cases hle : shift ≥ k
        · have htw_eq : tw = shift - k := by
            have : shift + q_tot - k = (shift - k) + q_tot := by omega
            rw [show tw = (shift + q_tot - k) % q_tot from rfl, this, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [htw_eq, show shift + q_tot - (shift - k) = k + q_tot by omega, Nat.add_mod_right]
        · have htw_eq : tw = shift + q_tot - k := Nat.mod_eq_of_lt (by omega)
          rw [htw_eq, show shift + q_tot - (shift + q_tot - k) = k by omega]
      rw [← Nat.mod_mod_of_dvd (shift + q_tot - tw) hqd, h1, Nat.mod_mod_of_dvd k hqd]
    rwa [← hidx]
  · simp only [↓reduceIte] at hJv
    set tw := (shift + k) % q_tot
    have htw_lt : tw < q_tot := Nat.mod_lt _ hqt
    have hJtw : toJ startD + (tw : ℕ) • toJ g = j45Point x y hy hsm := by
      rw [hpt_decomp, hJv, add_assoc, ← add_nsmul]
      congr 1
      have h1 : (shift + k) • toJ g = tw • toJ g := by
        calc (shift + k) • toJ g
            = (q_tot * ((shift + k) / q_tot) + tw) • toJ g := by rw [Nat.div_add_mod]
          _ = ((shift + k) / q_tot) • (q_tot • toJ g) + tw • toJ g := by
              rw [add_nsmul, Nat.mul_comm q_tot, mul_nsmul']
          _ = tw • toJ g := by rw [hord_nat, smul_zero, zero_add]
      exact h1.symm
    have hsafe := hsafe_all tw htw_lt (mv, true, shift, allowed) hmem_in x y W hy hsm hW hJtw
    simp only [↓reduceIte] at hsafe
    have hidx : (tw + q_tot - shift) % q = k % q := by
      have h1 : (tw + q_tot - shift) % q_tot = k % q_tot := by
        by_cases hlt : shift + k < q_tot
        · have htw_eq : tw = shift + k := Nat.mod_eq_of_lt hlt
          rw [htw_eq, show shift + k + q_tot - shift = k + q_tot by omega, Nat.add_mod_right]
        · have htw_eq : tw = shift + k - q_tot := by
            have h1' : shift + k = (shift + k - q_tot) + q_tot := by omega
            have h2' : shift + k - q_tot < q_tot := by omega
            calc tw = ((shift + k - q_tot) + q_tot) % q_tot := by rw [← h1']
              _ = shift + k - q_tot := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2']
          rw [htw_eq, show shift + k - q_tot + q_tot - shift = k by omega]
      rw [← Nat.mod_mod_of_dvd (tw + q_tot - shift) hqd, h1, Nat.mod_mod_of_dvd k hqd]
    rwa [← hidx]

/-- Proves `S2APrimeCert` for a list of `±`-coset walks from a verified `S2AM2Setup`. -/
theorem s2a_m2_walks_sound (hComb : Sieve45CombSound)
    {B q : ℕ} {m : Fin 4 → ℤ} {p inv5 q_tot chunkLen : ℕ}
    {c : S2ARow} {g2 : Sieve45Div2} {r : S2ARow}
    (hs : S2AM2Setup B q m p inv5 q_tot c g2 r) (walks : List S2ACosetWalk)
    (hchk : s2aAll (s2aCheckCosetWalk p inv5 q q_tot chunkLen g2) walks = true) :
    S2APrimeCert B q m r (s2aWalksTable walks) := by
  induction walks with
  | nil => intro v u _ a h; cases h
  | cons w rest ih =>
    simp only [s2aAll] at hchk
    cases hw : s2aCheckCosetWalk p inv5 q q_tot chunkLen g2 w
    · simp [hw] at hchk
    · simp only [hw] at hchk
      intro v u hmu a hva
      simp only [s2aWalksTable, List.mem_append] at hva
      rcases hva with h1 | h2
      · exact s2a_coset_walk_sound hComb hs w hw v u hmu a h1
      · exact ih hchk v u hmu a h2

/-! ### Part 2: Shared Method 1 Verifier (`S17M1`) -/

/-- Walks `t = 0 .. q - 1` from `r • (v · basis)` by `g` and checks every `t ∉ allowed` is
present in `forbBST`. -/
def s2aCheckM1WalkSteps (p q : ℕ) (g : Sieve45Div) (forbBST : Sieve45NatBST)
    (allowed : List ℕ) : ℕ → ℕ → Sieve45Div → Bool
  | 0, _, _ => true
  | fuel + 1, t, cur =>
    match sieve45DivCanonical p cur with
    | false => false
    | true =>
      let ok := s2aMemNat allowed t || sieve45BSTMem forbBST (sieve45DivPack p cur)
      match ok with
      | false => false
      | true =>
        match fuel with
        | 0 => true
        | _ => s2aCheckM1WalkSteps p q g forbBST allowed fuel (t + 1) (sieve45Add p cur g)

/-- Verifies all Method 1 walks `(v, allowed)` against `forbBST`. -/
def s2aCheckM1Vecs (p rMult q : ℕ) (g2 : Sieve45Div2) (forbBST : Sieve45NatBST) :
    List (S2AVec × List ℕ) → Bool
  | [] => true
  | (v, allowed) :: rest =>
    let lv := sieve45LinComb p v.1 v.2.1 v.2.2.1 v.2.2.2
    let d0 := sieve45Nsmul p rMult lv
    s2aVecSmall v && sieve45DivCanonical p lv &&
    s2aCheckM1WalkSteps p q (s45Div2ToDiv g2) forbBST allowed q 0 d0 &&
    s2aCheckM1Vecs p rMult q g2 forbBST rest

private theorem s2aCheckM1WalkSteps_sound {p q : ℕ} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hComb : Sieve45CombSound) (hM : Sieve45ArithModel p h2 valid toJ)
    {base g : Sieve45Div} (hvg : valid g) (forbBST : Sieve45NatBST) (allowed : List ℕ) :
    ∀ (fuel t : ℕ) (cur : Sieve45Div),
      valid cur → toJ cur = toJ base + (t : ℕ) • toJ g →
      s2aCheckM1WalkSteps p q g forbBST allowed fuel t cur = true →
      ∀ k, t ≤ k → k < t + fuel →
        ∃ dk : Sieve45Div, valid dk ∧ toJ dk = toJ base + (k : ℕ) • toJ g ∧
          (s2aMemNat allowed k = true ∨ sieve45BSTMem forbBST (sieve45DivPack p dk) = true)
  | 0, _, _, _, _, _ => fun _ h1 h2 => by omega
  | fuel + 1, t, cur, hvc, hJc, hchk => by
    simp only [s2aCheckM1WalkSteps] at hchk
    cases hcan : sieve45DivCanonical p cur
    · simp [hcan] at hchk
    · simp only [hcan] at hchk
      cases hok : (s2aMemNat allowed t || sieve45BSTMem forbBST (sieve45DivPack p cur))
      · simp [hok] at hchk
      · simp only [hok] at hchk
        intro k hk1 hk2
        by_cases hkt : k = t
        · subst hkt
          exact ⟨cur, hvc, hJc, Bool.or_eq_true _ _ |>.mp hok⟩
        · cases fuel with
          | zero => omega
          | succ fuel' =>
            set nxt := sieve45Add p cur g
            have hcan_n : sieve45DivCanonical p nxt = true := by
              simp only [s2aCheckM1WalkSteps] at hchk
              cases hcn : sieve45DivCanonical p nxt
              · simp [nxt, hcn] at hchk
              · rfl
            obtain ⟨hvn, hJn⟩ := hM.2.2.2.2.2.2.2.2.1 cur g hvc hvg (hComb.2.1 p nxt hcan_n)
            have hJn' : toJ nxt = toJ base + (t + 1 : ℕ) • toJ g := by
              rw [hJn, hJc, add_assoc, succ_nsmul]
            exact s2aCheckM1WalkSteps_sound hComb hM hvg forbBST allowed (fuel' + 1) (t + 1) nxt
              hvn hJn' hchk k (by omega) (by omega)

/-- Proves `S2APrimeCert` from Method 1 (`wantIn = false` against a shared `forbBST`). -/
theorem s2a_m1_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m)
    (p rMult inv5 B q : ℕ) (r : S2ARow) (i_gen : Fin 4) (g2 : Sieve45Div2)
    (forbBST : Sieve45NatBST) (tbl : List (S2AVec × List ℕ))
    (hPrime : Nat.Prime p)
    (hchk : (p != 2 && p != 5 && p != 29 && p != 1009 &&
      Nat.beq ((5 * inv5) % p) 1 && Nat.blt 0 q && Nat.blt rMult (2 ^ 128) &&
      Nat.blt (rMult * B) (2 ^ 128) && Nat.blt q (2 ^ 128) &&
      Nat.blt r.1 (2 ^ 128) && Nat.blt r.2.1 (2 ^ 128) &&
      Nat.blt r.2.2.1 (2 ^ 128) && Nat.blt r.2.2.2 (2 ^ 128) &&
      sieve45M2SetupCheck p (rMult * B) q r.1 r.2.1 r.2.2.1 r.2.2.2 i_gen g2 &&
      s2aCheckM1Vecs p rMult q g2 forbBST tbl) = true)
    (hallX : ∀ [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)] (h2 : (2 : ZMod p) ≠ 0)
      (valid : Sieve45Div → Prop) (toJ : Sieve45Div → J45 (ZMod p)),
      Sieve45ArithModel p h2 valid toJ →
      ∀ (x y W : ZMod p) (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
        (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0),
        W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5 →
        ∃ d : Sieve45Div, valid d ∧ toJ d = (rMult : ℕ) • j45Point x y hy hs ∧
          sieve45BSTMem forbBST (sieve45DivPack p d) = false) :
    S2APrimeCert B q m r tbl := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.beq_eq, Nat.blt_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp2, hp5⟩, hp29⟩, hp1009⟩, _⟩, hq⟩, hr128⟩, hrB128⟩, hq128⟩,
    hr0⟩, hr1⟩, hr2⟩, hr3⟩, hsetup⟩, hvecs⟩
  have hp : Sieve45GoodPrime p := ⟨hPrime, hp2, hp5, hp29, hp1009⟩
  obtain ⟨h5_ne, h2_ne⟩ := s2a_good_prime_zmod hp
  have : Fact p.Prime := ⟨hPrime⟩
  have : Fact ((5 : ZMod p) ≠ 0) := ⟨h5_ne⟩
  rcases hArith p hp h2_ne with ⟨valid, toJ, hM⟩
  rcases hComb.2.2.2.2.2.1 p (rMult * B) q r.1 r.2.1 r.2.2.1 r.2.2.2 i_gen g2 h2_ne valid toJ hM
    hrB128 hq128 hr0 hr1 hr2 hr3 hsetup with ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
  rcases hgp p hp h2_ne with ⟨x, y, W, hy, hsm, hpt, hW⟩
  rcases hallX h2_ne valid toJ hM x y W hy hsm hW with ⟨d_pt, hvd_pt, htoJ_pt, hmem_pt⟩
  intro v u hmu a hva
  have hmem_chk : ∀ L, s2aCheckM1Vecs p rMult q g2 forbBST L = true →
      ((v 0, v 1, v 2, v 3), a) ∈ L →
      s2aVecSmall (v 0, v 1, v 2, v 3) = true ∧
      sieve45DivCanonical p (sieve45LinComb p (v 0) (v 1) (v 2) (v 3)) = true ∧
      s2aCheckM1WalkSteps p q (s45Div2ToDiv g2) forbBST a q 0
        (sieve45Nsmul p rMult (sieve45LinComb p (v 0) (v 1) (v 2) (v 3))) = true := by
    intro L hL hIn
    induction L with
    | nil => cases hIn
    | cons hd tl ih =>
      rcases hd with ⟨hv', ha'⟩
      simp only [s2aCheckM1Vecs, Bool.and_eq_true] at hL
      simp only [List.mem_cons] at hIn
      rcases hIn with hEq | hTl
      · rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        rw [← h1, ← h2] at hL
        exact ⟨hL.1.1.1, hL.1.1.2, hL.1.2⟩
      · exact ih hL.2 hTl
  obtain ⟨hvS, hlvCan, hwalk⟩ := hmem_chk tbl hvecs hva
  obtain ⟨hv0, hv1, hv2, hv3⟩ := s2aVecSmall_spec hvS
  obtain ⟨hvlv, hJlv⟩ := hComb.2.2.2.2.1 p h2_ne valid toJ hM
    (v 0) (v 1) (v 2) (v 3) hv0 hv1 hv2 hv3 (hComb.2.1 p _ hlvCan)
  set d0 := sieve45Nsmul p rMult (sieve45LinComb p (v 0) (v 1) (v 2) (v 3))
  have hd0Can : sieve45DivCanonical p d0 = true := by
    cases hq0 : q with
    | zero => omega
    | succ q' =>
      rw [hq0] at hwalk
      simp only [s2aCheckM1WalkSteps] at hwalk
      cases hc : sieve45DivCanonical p d0
      · simp [d0, hc] at hwalk
      · rfl
  obtain ⟨hvd0, hJd0⟩ := hComb.2.2.1 p h2_ne valid toJ hM rMult hr128 _ hvlv (hComb.2.1 p _ hd0Can)
  set S : ℤ := (r.1 : ℤ) * u 0 + (r.2.1 : ℤ) * u 1 + (r.2.2.1 : ℤ) * u 2 + (r.2.2.2 : ℤ) * u 3
  set t : ℕ := (S % (q : ℤ)).toNat
  have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  have ht_lt : t < q := by
    have h0 := Int.emod_nonneg S (ne_of_gt hq_pos)
    have h1 := Int.emod_lt_of_pos S hq_pos
    omega
  have ht_eq : (t : ℤ) = S % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg S (ne_of_gt hq_pos))
  obtain ⟨dt, hvdt, hJdt, hdisj⟩ :=
    s2aCheckM1WalkSteps_sound hComb hM (base := d0) hvg forbBST a q 0 d0
      hvd0 (by simp) hwalk t (Nat.zero_le _) (by omega)
  have htoJ_eq : toJ d_pt = toJ dt := by
    rw [hJdt, hJd0, hJlv, htoJ_pt, hpt]
    have hm_eq : ∀ i : Fin 4, m i = v i + (B : ℤ) * u i := fun i => by linarith [hmu i]
    rw [hm_eq 0, hm_eq 1, hm_eq 2, hm_eq 3]
    rw [← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul]
    have hmul_B : ∀ c : ℤ, ((rMult : ℕ) : ℤ) * ((B : ℤ) * c) = c * ((rMult * B : ℕ) : ℤ) :=
      fun c => by push_cast; ring
    have hsplit : ((rMult : ℕ) : ℤ) • ((v 0 + (B : ℤ) * u 0) • sieve45BasisModP p h2_ne 0 +
        (v 1 + (B : ℤ) * u 1) • sieve45BasisModP p h2_ne 1 +
        (v 2 + (B : ℤ) * u 2) • sieve45BasisModP p h2_ne 2 +
        (v 3 + (B : ℤ) * u 3) • sieve45BasisModP p h2_ne 3) =
      ((rMult : ℕ) : ℤ) • (v 0 • sieve45BasisModP p h2_ne 0 + v 1 • sieve45BasisModP p h2_ne 1 +
        v 2 • sieve45BasisModP p h2_ne 2 + v 3 • sieve45BasisModP p h2_ne 3) +
      (u 0 • (((rMult * B : ℕ) : ℤ) • sieve45BasisModP p h2_ne 0) +
       u 1 • (((rMult * B : ℕ) : ℤ) • sieve45BasisModP p h2_ne 1) +
       u 2 • (((rMult * B : ℕ) : ℤ) • sieve45BasisModP p h2_ne 2) +
       u 3 • (((rMult * B : ℕ) : ℤ) • sieve45BasisModP p h2_ne 3)) := by
      simp only [add_smul, smul_add, ← mul_smul, hmul_B]; abel
    rw [hsplit, hb0, hb1, hb2, hb3]; congr 1
    have hS : u 0 • (r.1 : ℤ) • toJ (s45Div2ToDiv g2) +
        u 1 • (r.2.1 : ℤ) • toJ (s45Div2ToDiv g2) +
        u 2 • (r.2.2.1 : ℤ) • toJ (s45Div2ToDiv g2) +
        u 3 • (r.2.2.2 : ℤ) • toJ (s45Div2ToDiv g2) = S • toJ (s45Div2ToDiv g2) := by
      simp only [← mul_smul, ← add_smul]; congr 1; dsimp only [S]; ring
    rw [hS]
    have hdiv : S = (t : ℤ) + (q : ℤ) * (S / (q : ℤ)) := by
      rw [ht_eq]; linarith [Int.emod_add_mul_ediv S (q : ℤ)]
    rw [hdiv, add_smul, mul_comm (q : ℤ), mul_smul, hord, smul_zero, add_zero]
  have hdeq : d_pt = dt := hM.2.2.2.2.2.1 d_pt dt hvd_pt hvdt htoJ_eq
  rcases hdisj with hok | hin
  · exact hok
  · rw [← hdeq, hmem_pt] at hin; exact Bool.noConfusion hin

/-! ### Part 3: Matrix-Inversion Stage Elimination -/

/-- Dot product of two 4-tuples of `ℕ` modulo `q`. -/
def s2aDotMod (q : ℕ) (a b : S2ARow) : ℕ :=
  (a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2) % q

/-- Checks `A * B ≡ I (mod q)` for two `4 × 4` matrices. -/
def s2aMatInvCheck (q : ℕ) (A B : S2AMat) : Bool :=
  let c0 : S2ARow := (B.1.1, B.2.1.1, B.2.2.1.1, B.2.2.2.1)
  let c1 : S2ARow := (B.1.2.1, B.2.1.2.1, B.2.2.1.2.1, B.2.2.2.2.1)
  let c2 : S2ARow := (B.1.2.2.1, B.2.1.2.2.1, B.2.2.1.2.2.1, B.2.2.2.2.2.1)
  let c3 : S2ARow := (B.1.2.2.2, B.2.1.2.2.2, B.2.2.1.2.2.2, B.2.2.2.2.2.2)
  Nat.beq (s2aDotMod q A.1 c0) 1 && Nat.beq (s2aDotMod q A.1 c1) 0 &&
  Nat.beq (s2aDotMod q A.1 c2) 0 && Nat.beq (s2aDotMod q A.1 c3) 0 &&
  Nat.beq (s2aDotMod q A.2.1 c0) 0 && Nat.beq (s2aDotMod q A.2.1 c1) 1 &&
  Nat.beq (s2aDotMod q A.2.1 c2) 0 && Nat.beq (s2aDotMod q A.2.1 c3) 0 &&
  Nat.beq (s2aDotMod q A.2.2.1 c0) 0 && Nat.beq (s2aDotMod q A.2.2.1 c1) 0 &&
  Nat.beq (s2aDotMod q A.2.2.1 c2) 1 && Nat.beq (s2aDotMod q A.2.2.1 c3) 0 &&
  Nat.beq (s2aDotMod q A.2.2.2 c0) 0 && Nat.beq (s2aDotMod q A.2.2.2 c1) 0 &&
  Nat.beq (s2aDotMod q A.2.2.2 c2) 0 && Nat.beq (s2aDotMod q A.2.2.2 c3) 1

/-- Looks up the first allowed list for vector `v` inside a prime table. -/
def s2aLookupVec (v : S2AVec) : List (S2AVec × List ℕ) → Option (List ℕ)
  | [] => none
  | (w, a) :: rest => if s2aVecEq v w then some a else s2aLookupVec v rest

/-- Collects all `(row, allowed)` constraints for vector `v` from a list of prime certs. -/
def s2aCollectConstraints (v : S2AVec) :
    List (S2ARow × List (S2AVec × List ℕ)) → List (S2ARow × List ℕ)
  | [] => []
  | (r, tbl) :: rest =>
    match s2aLookupVec v tbl with
    | none => s2aCollectConstraints v rest
    | some a => (r, a) :: s2aCollectConstraints v rest

/-- Finds the allowed list for a specific primary row `r` among collected constraints. -/
def s2aFindRow (r : S2ARow) : List (S2ARow × List ℕ) → Option (List ℕ)
  | [] => none
  | (r', a) :: rest => if s2aRowEq r r' then some a else s2aFindRow r rest

/-- Checks that every `(a0, a1, a2, a3)` passing all constraints maps under `Minv` into `tgts`. -/
def s2aCheckVecElim (q : ℕ) (M Minv : S2AMat)
    (certs : List (S2ARow × List (S2AVec × List ℕ))) (v : S2AVec) (tgts : List S2ARow) : Bool :=
  let cs := s2aCollectConstraints v certs
  match s2aFindRow M.1 cs, s2aFindRow M.2.1 cs, s2aFindRow M.2.2.1 cs, s2aFindRow M.2.2.2 cs with
  | some A0, some A1, some A2, some A3 =>
    s2aAll (fun a0 => s2aAll (fun a1 => s2aAll (fun a2 => s2aAll (fun a3 =>
      let av : S2ARow := (a0, a1, a2, a3)
      let x0 := s2aDotMod q Minv.1 av
      let x1 := s2aDotMod q Minv.2.1 av
      let x2 := s2aDotMod q Minv.2.2.1 av
      let x3 := s2aDotMod q Minv.2.2.2 av
      let xv : S2ARow := (x0, x1, x2, x3)
      !(s2aAll (fun c => s2aMemNat c.2 (s2aDotMod q c.1 xv)) cs) ||
      s2aAny (s2aRowEq xv) tgts) A3) A2) A1) A0
  | _, _, _, _ => false

/-- Conjunction of `S2APrimeCert` over a list of `(row, table)` certificates. -/
def S2ACerts (B q : ℕ) (m : Fin 4 → ℤ)
    (certs : List (S2ARow × List (S2AVec × List ℕ))) : Prop :=
  ∀ c ∈ certs, S2APrimeCert B q m c.1 c.2

private theorem s2a_lin_inv_mod {q : ℕ} (hq : 0 < q) (u : Fin 4 → ℤ) (M : S2AMat)
    (ai : S2ARow) (idx : Fin 4)
    (h0 : s2aDotMod q ai (M.1.1, M.2.1.1, M.2.2.1.1, M.2.2.2.1) = if idx = 0 then 1 else 0)
    (h1 : s2aDotMod q ai (M.1.2.1, M.2.1.2.1, M.2.2.1.2.1, M.2.2.2.2.1) = if idx = 1 then 1 else 0)
    (h2 : s2aDotMod q ai (M.1.2.2.1, M.2.1.2.2.1, M.2.2.1.2.2.1, M.2.2.2.2.2.1) =
      if idx = 2 then 1 else 0)
    (h3 : s2aDotMod q ai (M.1.2.2.2, M.2.1.2.2.2, M.2.2.1.2.2.2, M.2.2.2.2.2.2) =
      if idx = 3 then 1 else 0) :
    let evalRow (r : S2ARow) : ℕ :=
      (((r.1 : ℤ) * u 0 + (r.2.1 : ℤ) * u 1 +
        (r.2.2.1 : ℤ) * u 2 + (r.2.2.2 : ℤ) * u 3) % (q : ℤ)).toNat
    (u idx % (q : ℤ)).toNat =
      s2aDotMod q ai (evalRow M.1, evalRow M.2.1, evalRow M.2.2.1, evalRow M.2.2.2) := by
  intro evalRow
  have hqne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  set s0 : ℤ := (M.1.1 : ℤ) * u 0 + (M.1.2.1 : ℤ) * u 1 +
    (M.1.2.2.1 : ℤ) * u 2 + (M.1.2.2.2 : ℤ) * u 3
  set s1 : ℤ := (M.2.1.1 : ℤ) * u 0 + (M.2.1.2.1 : ℤ) * u 1 +
    (M.2.1.2.2.1 : ℤ) * u 2 + (M.2.1.2.2.2 : ℤ) * u 3
  set s2 : ℤ := (M.2.2.1.1 : ℤ) * u 0 + (M.2.2.1.2.1 : ℤ) * u 1 +
    (M.2.2.1.2.2.1 : ℤ) * u 2 + (M.2.2.1.2.2.2 : ℤ) * u 3
  set s3 : ℤ := (M.2.2.2.1 : ℤ) * u 0 + (M.2.2.2.2.1 : ℤ) * u 1 +
    (M.2.2.2.2.2.1 : ℤ) * u 2 + (M.2.2.2.2.2.2 : ℤ) * u 3
  have hdot : ∀ (c0 c1 c2 c3 k : ℕ),
      (ai.1 * c0 + ai.2.1 * c1 + ai.2.2.1 * c2 + ai.2.2.2 * c3) % q = k →
      ((ai.1 : ℤ) * c0 + (ai.2.1 : ℤ) * c1 + (ai.2.2.1 : ℤ) * c2 + (ai.2.2.2 : ℤ) * c3) =
        (k : ℤ) + (q : ℤ) * ((ai.1 * c0 + ai.2.1 * c1 + ai.2.2.1 * c2 + ai.2.2.2 * c3) / q : ℕ) :=
    fun c0 c1 c2 c3 k hk => by
      have hd := Nat.div_add_mod (ai.1 * c0 + ai.2.1 * c1 + ai.2.2.1 * c2 + ai.2.2.2 * c3) q
      omega
  have hd0 := hdot _ _ _ _ _ h0
  have hd1 := hdot _ _ _ _ _ h1
  have hd2 := hdot _ _ _ _ _ h2
  have hd3 := hdot _ _ _ _ _ h3
  have hsum_mod : ((ai.1 : ℤ) * s0 + (ai.2.1 : ℤ) * s1 +
      (ai.2.2.1 : ℤ) * s2 + (ai.2.2.2 : ℤ) * s3) % (q : ℤ) = u idx % (q : ℤ) := by
    have hlin : (ai.1 : ℤ) * s0 + (ai.2.1 : ℤ) * s1 +
        (ai.2.2.1 : ℤ) * s2 + (ai.2.2.2 : ℤ) * s3 =
        ((((if idx = 0 then (1 : ℕ) else 0) : ℕ) : ℤ) * u 0 +
         (((if idx = 1 then (1 : ℕ) else 0) : ℕ) : ℤ) * u 1 +
         (((if idx = 2 then (1 : ℕ) else 0) : ℕ) : ℤ) * u 2 +
         (((if idx = 3 then (1 : ℕ) else 0) : ℕ) : ℤ) * u 3) +
        (q : ℤ) * ((((ai.1 * M.1.1 + ai.2.1 * M.2.1.1 +
          ai.2.2.1 * M.2.2.1.1 + ai.2.2.2 * M.2.2.2.1) / q : ℕ) : ℤ) * u 0 +
         (((ai.1 * M.1.2.1 + ai.2.1 * M.2.1.2.1 +
          ai.2.2.1 * M.2.2.1.2.1 + ai.2.2.2 * M.2.2.2.2.1) / q : ℕ) : ℤ) * u 1 +
         (((ai.1 * M.1.2.2.1 + ai.2.1 * M.2.1.2.2.1 +
          ai.2.2.1 * M.2.2.1.2.2.1 + ai.2.2.2 * M.2.2.2.2.2.1) / q : ℕ) : ℤ) * u 2 +
         (((ai.1 * M.1.2.2.2 + ai.2.1 * M.2.1.2.2.2 +
          ai.2.2.1 * M.2.2.1.2.2.2 + ai.2.2.2 * M.2.2.2.2.2.2) / q : ℕ) : ℤ) * u 3) := by
      dsimp only [s0, s1, s2, s3]
      linear_combination u 0 * hd0 + u 1 * hd1 + u 2 * hd2 + u 3 * hd3
    rw [hlin, Int.add_mul_emod_self_left]
    fin_cases idx <;> simp
  have hz : u idx % (q : ℤ) =
      ((s2aDotMod q ai (evalRow M.1, evalRow M.2.1, evalRow M.2.2.1, evalRow M.2.2.2) : ℕ) : ℤ) :=
    by
    rw [← hsum_mod]
    dsimp only [s2aDotMod, evalRow]
    rw [Int.natCast_emod]
    simp only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ hqne)]
    have he0 := (Int.emod_add_mul_ediv s0 (q : ℤ)).symm
    have he1 := (Int.emod_add_mul_ediv s1 (q : ℤ)).symm
    have he2 := (Int.emod_add_mul_ediv s2 (q : ℤ)).symm
    have he3 := (Int.emod_add_mul_ediv s3 (q : ℤ)).symm
    conv_lhs => rw [he0, he1, he2, he3]
    rw [show (ai.1 : ℤ) * (s0 % q + q * (s0 / q)) + (ai.2.1 : ℤ) * (s1 % q + q * (s1 / q)) +
        (ai.2.2.1 : ℤ) * (s2 % q + q * (s2 / q)) + (ai.2.2.2 : ℤ) * (s3 % q + q * (s3 / q)) =
        ((ai.1 : ℤ) * (s0 % q) + (ai.2.1 : ℤ) * (s1 % q) +
         (ai.2.2.1 : ℤ) * (s2 % q) + (ai.2.2.2 : ℤ) * (s3 % q)) +
        (q : ℤ) * ((ai.1 : ℤ) * (s0 / q) + (ai.2.1 : ℤ) * (s1 / q) +
         (ai.2.2.1 : ℤ) * (s2 / q) + (ai.2.2.2 : ℤ) * (s3 / q)) by ring,
      Int.add_mul_emod_self_left]
  rw [hz, Int.toNat_natCast]

private theorem s2aLookupVec_mem {v : S2AVec} {a : List ℕ} :
    ∀ {tbl : List (S2AVec × List ℕ)}, s2aLookupVec v tbl = some a → (v, a) ∈ tbl
  | [], h => by cases h
  | (w, a') :: rest, h => by
    simp only [s2aLookupVec] at h
    split_ifs at h with hEq
    · rw [s2aVecEq_iff] at hEq; cases h; rw [hEq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (s2aLookupVec_mem h)

private theorem s2aCollectConstraints_sound {B q : ℕ} {m v u : Fin 4 → ℤ}
    (hu : ∀ i : Fin 4, m i - v i = (B : ℤ) * u i) :
    ∀ {certs : List (S2ARow × List (S2AVec × List ℕ))},
      S2ACerts B q m certs →
      ∀ c ∈ s2aCollectConstraints (v 0, v 1, v 2, v 3) certs, S2ACongr q u c.1 c.2
  | [], _, _, h => by cases h
  | (r, tbl) :: rest, hc, c, hcIn => by
    simp only [s2aCollectConstraints] at hcIn
    have hrest : S2ACerts B q m rest := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    cases hl : s2aLookupVec (v 0, v 1, v 2, v 3) tbl with
    | none =>
      simp only [hl] at hcIn
      exact s2aCollectConstraints_sound hu hrest c hcIn
    | some a =>
      simp only [hl, List.mem_cons] at hcIn
      rcases hcIn with rfl | htl
      · exact hc (r, tbl) List.mem_cons_self v u hu a (s2aLookupVec_mem hl)
      · exact s2aCollectConstraints_sound hu hrest c htl

private theorem s2aFindRow_mem {r : S2ARow} {a : List ℕ} :
    ∀ {cs : List (S2ARow × List ℕ)}, s2aFindRow r cs = some a → (r, a) ∈ cs
  | [], h => by cases h
  | (r', a') :: rest, h => by
    simp only [s2aFindRow] at h
    split_ifs at h with hEq
    · rw [s2aRowEq_iff] at hEq; cases h; rw [hEq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (s2aFindRow_mem h)

/-- Eliminates a single candidate vector `v` mod `q` into `tgts`. -/
theorem s2a_vec_elim_sound {B q : ℕ} {m v u : Fin 4 → ℤ}
    {M Minv : S2AMat} {certs : List (S2ARow × List (S2AVec × List ℕ))} {tgts : List S2ARow}
    (hq : 0 < q) (hinv : s2aMatInvCheck q Minv M = true)
    (hcerts : S2ACerts B q m certs) (hu : ∀ i : Fin 4, m i - v i = (B : ℤ) * u i)
    (hchk : s2aCheckVecElim q M Minv certs (v 0, v 1, v 2, v 3) tgts = true) :
    ((u 0 % (q : ℤ)).toNat, (u 1 % (q : ℤ)).toNat,
      (u 2 % (q : ℤ)).toNat, (u 3 % (q : ℤ)).toNat) ∈ tgts := by
  have hcs := s2aCollectConstraints_sound hu hcerts
  set cs := s2aCollectConstraints (v 0, v 1, v 2, v 3) certs
  simp only [s2aCheckVecElim] at hchk
  cases hf0 : s2aFindRow M.1 cs with
  | none => simp [cs, hf0] at hchk
  | some A0 =>
    cases hf1 : s2aFindRow M.2.1 cs with
    | none => simp [cs, hf0, hf1] at hchk
    | some A1 =>
      cases hf2 : s2aFindRow M.2.2.1 cs with
      | none => simp [cs, hf0, hf1, hf2] at hchk
      | some A2 =>
        cases hf3 : s2aFindRow M.2.2.2 cs with
        | none => simp [cs, hf0, hf1, hf2, hf3] at hchk
        | some A3 =>
          simp only [cs, hf0, hf1, hf2, hf3] at hchk
          let evalRow (r : S2ARow) : ℕ :=
            (((r.1 : ℤ) * u 0 + (r.2.1 : ℤ) * u 1 +
              (r.2.2.1 : ℤ) * u 2 + (r.2.2.2 : ℤ) * u 3) % (q : ℤ)).toNat
          have ha0 : evalRow M.1 ∈ A0 :=
            s2aMemNat_iff.mp (hcs (M.1, A0) (s2aFindRow_mem hf0))
          have ha1 : evalRow M.2.1 ∈ A1 :=
            s2aMemNat_iff.mp (hcs (M.2.1, A1) (s2aFindRow_mem hf1))
          have ha2 : evalRow M.2.2.1 ∈ A2 :=
            s2aMemNat_iff.mp (hcs (M.2.2.1, A2) (s2aFindRow_mem hf2))
          have ha3 : evalRow M.2.2.2 ∈ A3 :=
            s2aMemNat_iff.mp (hcs (M.2.2.2, A3) (s2aFindRow_mem hf3))
          have hspec := s2aAll_iff.mp (s2aAll_iff.mp (s2aAll_iff.mp (s2aAll_iff.mp hchk
            _ ha0) _ ha1) _ ha2) _ ha3
          simp only [s2aMatInvCheck, Bool.and_eq_true, Nat.beq_eq] at hinv
          rcases hinv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h10⟩, h11⟩, h12⟩, h13⟩,
            h20⟩, h21⟩, h22⟩, h23⟩, h30⟩, h31⟩, h32⟩, h33⟩
          have hu0 := s2a_lin_inv_mod hq u M Minv.1 0 h00 h01 h02 h03
          have hu1 := s2a_lin_inv_mod hq u M Minv.2.1 1 h10 h11 h12 h13
          have hu2 := s2a_lin_inv_mod hq u M Minv.2.2.1 2 h20 h21 h22 h23
          have hu3 := s2a_lin_inv_mod hq u M Minv.2.2.2 3 h30 h31 h32 h33
          dsimp only at hspec hu0 hu1 hu2 hu3
          rw [← hu0, ← hu1, ← hu2, ← hu3] at hspec
          have hall_cs : s2aAll (fun c => s2aMemNat c.2 (s2aDotMod q c.1
              ((u 0 % (q : ℤ)).toNat, (u 1 % (q : ℤ)).toNat,
               (u 2 % (q : ℤ)).toNat, (u 3 % (q : ℤ)).toNat))) cs = true := by
            rw [s2aAll_iff]
            intro c hcIn
            have hcongr := hcs c hcIn
            have hqne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
            have hmod : evalRow c.1 = s2aDotMod q c.1
                ((u 0 % (q : ℤ)).toNat, (u 1 % (q : ℤ)).toNat,
                 (u 2 % (q : ℤ)).toNat, (u 3 % (q : ℤ)).toNat) := by
              dsimp only [evalRow, s2aDotMod]
              have hz : ((c.1.1 : ℤ) * u 0 + (c.1.2.1 : ℤ) * u 1 +
                  (c.1.2.2.1 : ℤ) * u 2 + (c.1.2.2.2 : ℤ) * u 3) % (q : ℤ) =
                  (((c.1.1 * (u 0 % (q : ℤ)).toNat + c.1.2.1 * (u 1 % (q : ℤ)).toNat +
                    c.1.2.2.1 * (u 2 % (q : ℤ)).toNat + c.1.2.2.2 * (u 3 % (q : ℤ)).toNat) % q : ℕ)
                    : ℤ) := by
                rw [Int.natCast_emod]
                simp only [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ hqne)]
                have he0 := (Int.emod_add_mul_ediv (u 0) (q : ℤ)).symm
                have he1 := (Int.emod_add_mul_ediv (u 1) (q : ℤ)).symm
                have he2 := (Int.emod_add_mul_ediv (u 2) (q : ℤ)).symm
                have he3 := (Int.emod_add_mul_ediv (u 3) (q : ℤ)).symm
                conv_lhs => rw [he0, he1, he2, he3]
                rw [show (c.1.1 : ℤ) * (u 0 % q + q * (u 0 / q)) +
                    (c.1.2.1 : ℤ) * (u 1 % q + q * (u 1 / q)) +
                    (c.1.2.2.1 : ℤ) * (u 2 % q + q * (u 2 / q)) +
                    (c.1.2.2.2 : ℤ) * (u 3 % q + q * (u 3 / q)) =
                    ((c.1.1 : ℤ) * (u 0 % q) + (c.1.2.1 : ℤ) * (u 1 % q) +
                     (c.1.2.2.1 : ℤ) * (u 2 % q) + (c.1.2.2.2 : ℤ) * (u 3 % q)) +
                    (q : ℤ) * ((c.1.1 : ℤ) * (u 0 / q) + (c.1.2.1 : ℤ) * (u 1 / q) +
                     (c.1.2.2.1 : ℤ) * (u 2 / q) + (c.1.2.2.2 : ℤ) * (u 3 / q)) by ring,
                  Int.add_mul_emod_self_left]
              rw [hz, Int.toNat_natCast]
            rwa [← hmod]
          rw [hall_cs] at hspec
          simp only [Bool.not_true, Bool.false_or] at hspec
          rcases s2aAny_iff.mp hspec with ⟨t, htIn, htEq⟩
          rwa [s2aRowEq_iff.mp htEq]

/-- Converts `(u mod q) = (0, 0, 0, 0)` into divisibility by `B_out = B_in * q`. -/
theorem s2a_dvd_lift {q : ℕ} (hq : 0 < q) {B_in B_out : ℤ} (hB : B_out = B_in * (q : ℤ))
    {m v u : Fin 4 → ℤ} (hu : ∀ i, m i - v i = B_in * u i)
    (h0 : ((u 0 % (q : ℤ)).toNat, (u 1 % (q : ℤ)).toNat,
      (u 2 % (q : ℤ)).toNat, (u 3 % (q : ℤ)).toNat) ∈ ([(0, 0, 0, 0)] : List S2ARow)) :
    ∀ i : Fin 4, B_out ∣ (m i - v i) := by
  simp only [List.mem_singleton, Prod.mk.injEq] at h0
  rcases h0 with ⟨h0z, h1z, h2z, h3z⟩
  have hqne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hzd : ∀ x : ℤ, (x % (q : ℤ)).toNat = 0 → (q : ℤ) ∣ x := fun x hx =>
    Int.dvd_of_emod_eq_zero (by have := Int.emod_nonneg x hqne; omega)
  intro i
  have hqi : (q : ℤ) ∣ u i := by
    fin_cases i
    · exact hzd _ h0z
    · exact hzd _ h1z
    · exact hzd _ h2z
    · exact hzd _ h3z
  rcases hqi with ⟨w, hw⟩
  exact ⟨w, by rw [hu i, hw, hB]; ring⟩

/-- Converts `(u mod q) = t` into divisibility of `m - (v + B_in * t)` by `B_out`. -/
theorem s2a_dvd_shift {q : ℕ} (hq : 0 < q) {B_in B_out : ℤ} (hB : B_out = B_in * (q : ℤ))
    {m v u : Fin 4 → ℤ} (hu : ∀ i, m i - v i = B_in * u i)
    {t : S2ARow} (ht : ((u 0 % (q : ℤ)).toNat, (u 1 % (q : ℤ)).toNat,
      (u 2 % (q : ℤ)).toNat, (u 3 % (q : ℤ)).toNat) ∈ ([t] : List S2ARow))
    (w : Fin 4 → ℤ) (hw0 : w 0 = v 0 + B_in * t.1) (hw1 : w 1 = v 1 + B_in * t.2.1)
    (hw2 : w 2 = v 2 + B_in * t.2.2.1) (hw3 : w 3 = v 3 + B_in * t.2.2.2) :
    ∀ i : Fin 4, B_out ∣ (m i - w i) := by
  rcases t with ⟨t0, t1, t2, t3⟩
  simp only [List.mem_singleton, Prod.mk.injEq] at ht
  rcases ht with ⟨h0, h1, h2, h3⟩
  have hqne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hstep : ∀ (j : Fin 4) (tj : ℕ), w j = v j + B_in * tj →
      (u j % (q : ℤ)).toNat = tj → B_out ∣ (m j - w j) := by
    intro j tj hwj htz
    have hujm : u j % (q : ℤ) = (tj : ℤ) := by
      have := Int.emod_nonneg (u j) hqne; omega
    have hm := Int.emod_add_mul_ediv (u j) (q : ℤ)
    rw [hujm] at hm
    refine ⟨u j / (q : ℤ), ?_⟩
    rw [hwj, hB]; linear_combination hu j - B_in * hm
  intro i
  fin_cases i
  · exact hstep 0 t0 hw0 h0
  · exact hstep 1 t1 hw1 h1
  · exact hstep 2 t2 hw2 h2
  · exact hstep 3 t3 hw3 h3

/-- Membership helper linking `knownVectors45` to `s2aKnownVecs`. -/
theorem mem_s2aKnownVecs_of_mem {v : Fin 4 → ℤ} (hv : v ∈ knownVectors45) :
    (v 0, v 1, v 2, v 3) ∈ s2aKnownVecs := by
  simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- One-shot stage step lifting `B_in` to `B_out = B_in * q` on `knownVectors45`. -/
theorem s2a_stage_known_step {B_in q : ℕ} {B_out : ℤ} {m : Fin 4 → ℤ}
    {M Minv : S2AMat} {certs : List (S2ARow × List (S2AVec × List ℕ))}
    (hB : B_out = (B_in : ℤ) * (q : ℤ))
    (hchk : (Nat.blt 0 q && s2aMatInvCheck q Minv M &&
      s2aAll (fun v => s2aCheckVecElim q M Minv certs v [(0, 0, 0, 0)]) s2aKnownVecs) = true)
    (hcerts : S2ACerts B_in q m certs)
    (hin : ∃ v ∈ knownVectors45, ∀ i : Fin 4, (B_in : ℤ) ∣ (m i - v i)) :
    ∃ v ∈ knownVectors45, ∀ i : Fin 4, B_out ∣ (m i - v i) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at hchk
  rcases hchk with ⟨⟨hq, hinv⟩, hall⟩
  rcases hin with ⟨v, hv, hdvd⟩
  choose u hu using hdvd
  have hmem := mem_s2aKnownVecs_of_mem hv
  have helim := s2aAll_iff.mp hall _ hmem
  have hres := s2a_vec_elim_sound hq hinv hcerts hu helim
  exact ⟨v, hv, s2a_dvd_lift hq hB hu hres⟩

/-- Helper to add a single `S2APrimeCert` to `S2ACerts`. -/
theorem s2aCerts_cons {B q : ℕ} {m : Fin 4 → ℤ} {r : S2ARow} {tbl : List (S2AVec × List ℕ)}
    {rest : List (S2ARow × List (S2AVec × List ℕ))}
    (h1 : S2APrimeCert B q m r tbl) (h2 : S2ACerts B q m rest) :
    S2ACerts B q m ((r, tbl) :: rest) := by
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl | htl
  · exact h1
  · exact h2 c htl

/-- One-shot prime certificate combining M2 setup and `±`-coset walks. -/
theorem s2a_m2_prime_sound (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m)
    (p inv5 B q q_tot chunkLen : ℕ) (c : S2ARow) (i_gen : Fin 4) (g2 : Sieve45Div2) (r : S2ARow)
    (walks : List S2ACosetWalk) (hPrime : Nat.Prime p)
    (hsetup : (p != 2 && p != 5 && p != 29 && p != 1009 &&
      Nat.beq ((5 * inv5) % p) 1 && Nat.blt 0 q && Nat.blt 0 q_tot &&
      Nat.beq (q_tot % q) 0 &&
      Nat.blt B (2 ^ 128) && Nat.blt q_tot (2 ^ 128) &&
      Nat.blt c.1 (2 ^ 128) && Nat.blt c.2.1 (2 ^ 128) &&
      Nat.blt c.2.2.1 (2 ^ 128) && Nat.blt c.2.2.2 (2 ^ 128) &&
      Nat.beq (c.1 % q) r.1 && Nat.beq (c.2.1 % q) r.2.1 &&
      Nat.beq (c.2.2.1 % q) r.2.2.1 && Nat.beq (c.2.2.2 % q) r.2.2.2 &&
      sieve45M2SetupCheck p B q_tot c.1 c.2.1 c.2.2.1 c.2.2.2 i_gen g2) = true)
    (hwalks : s2aAll (s2aCheckCosetWalk p inv5 q q_tot chunkLen g2) walks = true) :
    S2APrimeCert B q m r (s2aWalksTable walks) :=
  s2a_m2_walks_sound hComb
    (s2a_m2_setup_sound hArith hComb m hgp p inv5 B q q_tot c i_gen g2 r hPrime hsetup)
    walks hwalks

theorem s2aCerts_nil {B q : ℕ} {m : Fin 4 → ℤ} : S2ACerts B q m [] :=
  fun _ h => by cases h

/-- Concatenates two lists of verified prime certificates. -/
theorem s2aCerts_append {B q : ℕ} {m : Fin 4 → ℤ}
    {c1 c2 : List (S2ARow × List (S2AVec × List ℕ))}
    (h1 : S2ACerts B q m c1) (h2 : S2ACerts B q m c2) :
    S2ACerts B q m (c1 ++ c2) := by
  intro c hc
  rw [List.mem_append] at hc
  exact hc.elim (h1 c) (h2 c)

end SingmastersConjecture
