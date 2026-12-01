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
# Compact Stage 1 Prime Certificate Verifier (Pillar 6)

Provides a single unified computable `Bool` certificate checker (`s1CheckCert`) and soundness
theorem (`s1CheckCert_sound`) covering all rank-1, rank-2, and rank-3 Mordell–Weil sieve prime
certificates (both Batch and P2 modes).
-/

@[expose] public section

namespace SingmastersConjecture

/-! ### Strict evaluation and arithmetic helpers -/

lemma sieve45FNat_eq {α : Type} (n : Nat) (k : Nat → α) : sieve45FNat n k = k n := by
  cases n <;> rfl

def s1ForceDiv {α : Type} (d : Sieve45Div) (k : Sieve45Div → α) : α :=
  match d with
  | none => k none
  | some none => k (some none)
  | some (some (Sum.inl (u0, v0))) =>
    sieve45FNat u0 fun u0' => sieve45FNat v0 fun v0' => k (s45Deg1 u0' v0')
  | some (some (Sum.inr d2)) =>
    sieve45FDiv2 d2 fun d2' => k (s45Div2ToDiv d2')

lemma s1ForceDiv_eq {α : Type} (d : Sieve45Div) (k : Sieve45Div → α) : s1ForceDiv d k = k d := by
  rcases d with _ | _ | ⟨⟨u0, v0⟩ | ⟨u1, u0, v1, v0⟩⟩
  · rfl
  · rfl
  · simp [s1ForceDiv, sieve45FNat_eq]
  · simp [s1ForceDiv, sieve45FDiv2, sieve45FNat_eq]

lemma s1_zsmul_mod_eq {G : Type*} [AddCommGroup G] {g : G} {q : Nat}
    (hq : 0 < q) (hord : (q : ℤ) • g = 0) (k : ℤ) :
    ((k % (q : ℤ)).toNat : ℤ) • g = k • g := by
  have hnn : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k (by omega)
  have hca : ((k % (q : ℤ)).toNat : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg hnn
  have hdiv := Int.mul_ediv_add_emod k (q : ℤ)
  conv_rhs => rw [← hdiv]
  rw [add_zsmul, mul_comm (q : ℤ), mul_zsmul, hord, smul_zero, zero_add, hca]

lemma s1_nat_zsmul_mod_eq {G : Type*} [AddCommGroup G] {g : G} {q : Nat}
    (hord : (q : ℤ) • g = 0) (k : Nat) :
    ((k % q : Nat) : ℤ) • g = (k : ℤ) • g := by
  have hdiv : q * (k / q) + k % q = k := Nat.div_add_mod k q
  have hcast : (k : ℤ) = (k / q : ℕ) * (q : ℤ) + ((k % q : Nat) : ℤ) := by
    have : k = (k / q) * q + k % q := by linarith
    exact_mod_cast this
  rw [hcast, add_zsmul, mul_zsmul, hord, smul_zero, zero_add]

lemma s1_exists_mod_inv {c q : Nat} (hqp : q.Prime) (hc_pos : 0 < c) (hc_lt : c < q) :
    ∃ inv : Nat, (inv * c) % q = 1 := by
  have : Fact q.Prime := ⟨hqp⟩
  have hne : (c : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ c := (ZMod.natCast_eq_zero_iff c q).mp h0
    have := Nat.le_of_dvd hc_pos hdvd
    omega
  refine ⟨((c : ZMod q)⁻¹).val, ?_⟩
  have hmul : ((((c : ZMod q)⁻¹).val * c : Nat) : ZMod q) = (1 : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hne]
  have h1 : (((((c : ZMod q)⁻¹).val * c) % q : Nat) : ZMod q) = ((1 : Nat) : ZMod q) := by
    rw [ZMod.natCast_mod, hmul, Nat.cast_one]
  have hqgt1 : 1 < q := hqp.one_lt
  have hlt1 : (((c : ZMod q)⁻¹).val * c) % q < q := Nat.mod_lt _ (by omega)
  have heq := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hqgt1] at heq
  exact heq

lemma s1_testBit_congr {mask : Nat} {e1 e2 : ℤ}
    (h : Nat.testBit mask e1.toNat = true) (heq : e1 = e2) :
    Nat.testBit mask e2.toNat = true := heq ▸ h

lemma list_getD_mem {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d ∈ l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ i' =>
      have : i' < tl.length := by simpa using hi
      exact List.mem_cons_of_mem a (ih i' this)

lemma list_getD_eq_getElem {α : Type} (l : List α) {i : Nat} (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Primality and 7-smoothness checks -/

def s1NoDivFrom (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match Nat.beq (p % d) 0 with
      | true => false
      | false => s1NoDivFrom p fuel (d + 1)

def s1IsPrime (p : Nat) : Bool :=
  Nat.ble 2 p && s1NoDivFrom p p 2

lemma s1NoDivFrom_sound (p : Nat) :
    ∀ fuel d, s1NoDivFrom p fuel d = true → ∀ k, d ≤ k → k * k ≤ p → ¬ (k ∣ p) := by
  intro fuel
  induction fuel with
  | zero => intro d h; cases h
  | succ fuel ih =>
    intro d h k hdk hkk hdvd
    simp only [s1NoDivFrom] at h
    cases hlt : Nat.blt p (d * d) with
    | true =>
      have h1 : p < d * d := Nat.blt_eq.mp hlt
      have h2 : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    | false =>
      rw [hlt] at h
      cases hmod : Nat.beq (p % d) 0 with
      | true => rw [hmod] at h; cases h
      | false =>
        rw [hmod] at h
        by_cases heq : k = d
        · subst heq
          have h0 : p % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [h0] at hmod; cases hmod
        · exact ih (d + 1) h k (by omega) hkk hdvd

lemma s1IsPrime_sound {p : Nat} (h : s1IsPrime p = true) : p.Prime := by
  simp only [s1IsPrime, Bool.and_eq_true] at h
  have h2 : 2 ≤ p := Nat.ble_eq.mp h.1
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm _ hdvd => ?_⟩
  by_cases hsq : m * m ≤ p
  · exact s1NoDivFrom_sound p p 2 h.2 m hm hsq hdvd
  · rcases hdvd with ⟨k, hk⟩
    have hk_ge2 : 2 ≤ k := by nlinarith
    have hk_sq : k * k ≤ p := by nlinarith
    exact s1NoDivFrom_sound p p 2 h.2 k hk_ge2 hk_sq ⟨m, by linarith⟩

def s1IsGoodPrime (p : Nat) : Bool :=
  s1IsPrime p && !(Nat.beq p 2) && !(Nat.beq p 5) && !(Nat.beq p 29) && !(Nat.beq p 1009)

lemma s1IsGoodPrime_sound {p : Nat} (h : s1IsGoodPrime p = true) : Sieve45GoodPrime p := by
  simp only [s1IsGoodPrime, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨s1IsPrime_sound h.1.1.1.1, ?_, ?_, ?_, ?_⟩ <;>
    exact fun heq => by subst heq; simp_all

lemma s1_zmod_ne_zero_of_prime {p a : Nat} [Fact p.Prime] (ha : a.Prime) (hne : p ≠ a) :
    (a : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
  exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out ha).mp hdvd)

def s1StripPrime (q : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
    match Nat.beq (n % q) 0 with
    | true => s1StripPrime q fuel (n / q)
    | false => n

def s1Is7Smooth (n : Nat) : Bool :=
  Nat.blt 0 n &&
    Nat.beq (s1StripPrime 7 12 (s1StripPrime 5 12 (s1StripPrime 3 12 (s1StripPrime 2 12 n)))) 1

lemma s1StripPrime_dvd {q r : Nat} (hq : q.Prime) (hr : r.Prime) (hne : r ≠ q) :
    ∀ fuel n, r ∣ n → r ∣ s1StripPrime q fuel n := by
  intro fuel
  induction fuel with
  | zero => intro n h; exact h
  | succ fuel ih =>
    intro n h
    simp only [s1StripPrime]
    cases hmod : Nat.beq (n % q) 0 with
    | false => exact h
    | true =>
      have hqn : q ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqn
      rcases hr.dvd_mul.mp (hmul.symm ▸ h) with hrq | hrdiv
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq) hne
      · exact ih (n / q) hrdiv

lemma s1Is7Smooth_sound {n : Nat} (h : s1Is7Smooth n = true) :
    0 < n ∧ ∀ q : Nat, q.Prime → q ∣ n → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  simp only [s1Is7Smooth, Bool.and_eq_true, Nat.beq_eq] at h
  refine ⟨Nat.blt_eq.mp h.1, fun q hqp hqd => ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h2, h3, h5, h7⟩
  have d2 := s1StripPrime_dvd (by norm_num) hqp h2 12 n hqd
  have d3 := s1StripPrime_dvd (by norm_num) hqp h3 12 _ d2
  have d5 := s1StripPrime_dvd (by norm_num) hqp h5 12 _ d3
  have d7 := s1StripPrime_dvd (by norm_num) hqp h7 12 _ d5
  rw [h.2] at d7
  exact hqp.not_dvd_one d7

/-! ### Packed integer decoders -/

def s1Unpack12_2 (b : Nat) (acc : List Nat) : List Nat :=
  (b % 0x1000) :: (b / 0x1000) :: acc

def s1Unpack12_4 (b : Nat) (acc : List Nat) : List Nat :=
  s1Unpack12_2 (b % 0x1000000) (s1Unpack12_2 (b / 0x1000000) acc)

def s1Unpack12_8 (b : Nat) (acc : List Nat) : List Nat :=
  s1Unpack12_4 (b % 0x1000000000000) (s1Unpack12_4 (b / 0x1000000000000) acc)

def s1Unpack12_16 (b : Nat) (acc : List Nat) : List Nat :=
  s1Unpack12_8 (b % 0x1000000000000000000000000)
    (s1Unpack12_8 (b / 0x1000000000000000000000000) acc)

def s1Unpack12_30 (b : Nat) (acc : List Nat) : List Nat :=
  let lo16 := b % 0x1000000000000000000000000000000000000000000000000
  let hi14 := b / 0x1000000000000000000000000000000000000000000000000
  let lo8 := hi14 % 0x1000000000000000000000000
  let hi6 := hi14 / 0x1000000000000000000000000
  s1Unpack12_16 lo16 (s1Unpack12_8 lo8
    (s1Unpack12_4 (hi6 % 0x1000000000000) (s1Unpack12_2 (hi6 / 0x1000000000000) acc)))

def s1Unpack12Chunks : List Nat → List Nat
  | [] => []
  | b :: rest => s1Unpack12_30 b (s1Unpack12Chunks rest)

def s1Unpack12 (n : Nat) (chunks : List Nat) : List Nat :=
  (s1Unpack12Chunks chunks).take n

/-- Unpack 48-bit packed `sieve45DivPack` values (4 per 192-bit chunk). -/
def s1Unpack48_1 (b : Nat) (acc : List Nat) : List Nat :=
  (b % 0x1000000000000) :: acc

def s1Unpack48_2 (b : Nat) (acc : List Nat) : List Nat :=
  s1Unpack48_1 (b % 0x1000000000000) (s1Unpack48_1 (b / 0x1000000000000) acc)

def s1Unpack48_4 (b : Nat) (acc : List Nat) : List Nat :=
  let m2 := 0x1000000000000000000000000
  s1Unpack48_2 (b % m2) (s1Unpack48_2 (b / m2) acc)

def s1Unpack48 (n : Nat) (chunks : List Nat) : List Nat :=
  (chunks.foldr s1Unpack48_4 []).take n

/-- Unpack 12 rank-1 BST entries of 28 bits each: `(c0 : 14 bits, w0 : 14 bits)`. -/
def s1Unpack28_1 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  ([b % 0x4000], [b / 0x4000]) :: acc

def s1Unpack28_2 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  s1Unpack28_1 (b % 0x10000000) (s1Unpack28_1 (b / 0x10000000) acc)

def s1Unpack28_4 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  s1Unpack28_2 (b % 0x100000000000000) (s1Unpack28_2 (b / 0x100000000000000) acc)

def s1Unpack28_12 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  let m4 := 0x10000000000000000000000000000
  let hi8 := b / m4
  s1Unpack28_4 (b % m4) (s1Unpack28_4 (hi8 % m4) (s1Unpack28_4 (hi8 / m4) acc))

/-- Unpack 8 rank-2 BST entries of 44 bits each: `(c0:4, c1:16, w0:12, w1:12)`. -/
def s1Unpack44_1 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  let c0 := b % 0x10
  let r1 := b / 0x10
  let c1 := r1 % 0x10000
  let r2 := r1 / 0x10000
  let w0 := r2 % 0x1000
  let w1 := r2 / 0x1000
  ([c0, c1], [w0, w1]) :: acc

def s1Unpack44_2 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  s1Unpack44_1 (b % 0x100000000000) (s1Unpack44_1 (b / 0x100000000000) acc)

def s1Unpack44_4 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  s1Unpack44_2 (b % 0x10000000000000000000000) (s1Unpack44_2 (b / 0x10000000000000000000000) acc)

def s1Unpack44_8 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  let m4 := 0x100000000000000000000000000000000000000000000
  s1Unpack44_4 (b % m4) (s1Unpack44_4 (b / m4) acc)

/-- Unpack 6 rank-3 BST entries of 56 bits each: `(c0:4, c1:4, c2:12, w0:12, w1:12, w2:12)`. -/
def s1Unpack56_1 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  let c0 := b % 0x10
  let r1 := b / 0x10
  let c1 := r1 % 0x10
  let r2 := r1 / 0x10
  let c2 := r2 % 0x1000
  let r3 := r2 / 0x1000
  let w0 := r3 % 0x1000
  let r4 := r3 / 0x1000
  let w1 := r4 % 0x1000
  let w2 := r4 / 0x1000
  ([c0, c1, c2], [w0, w1, w2]) :: acc

def s1Unpack56_2 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  s1Unpack56_1 (b % 0x100000000000000) (s1Unpack56_1 (b / 0x100000000000000) acc)

def s1Unpack56_6 (b : Nat) (acc : List (List Nat × List Nat)) :
    List (List Nat × List Nat) :=
  let m2 := 0x10000000000000000000000000000
  let hi4 := b / m2
  s1Unpack56_2 (b % m2) (s1Unpack56_2 (hi4 % m2) (s1Unpack56_2 (hi4 / m2) acc))

def s1UnpackBst (rank n : Nat) (chunks : List Nat) : List (List Nat × List Nat) :=
  let raw := match rank with
    | 1 => chunks.foldr s1Unpack28_12 []
    | 2 => chunks.foldr s1Unpack44_8 []
    | _ => chunks.foldr s1Unpack56_6 []
  raw.take n

def s1UnpackBits64Aux (b : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => Nat.beq (b % 2) 1 :: s1UnpackBits64Aux (b / 2) k

def s1UnpackBits : List Nat → List Bool
  | [] => []
  | b :: rest => s1UnpackBits64Aux b 64 ++ s1UnpackBits rest

/-! ### Divisor stepping, chains, balanced BST, and mergesort -/

def s1StepAdd (p : Nat) (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
  match sieve45DivEq a s45Zero with
  | true => b
  | false =>
    match sieve45DivEq b s45Zero with
    | true => a
    | false =>
      match Nat.beq w 0 with
      | true => sieve45Add p a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit p a2 b2 w
          match Nat.beq r.1 p with
          | true => s45Invalid
          | false => s45Div2ToDiv r
        | _, _ => s45Invalid

lemma s1StepAdd_sound {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    {a b : Sieve45Div} {w : Nat} (hva : valid a) (hvb : valid b)
    (hne : s1StepAdd p a b w ≠ s45Invalid) :
    valid (s1StepAdd p a b w) ∧ toJ (s1StepAdd p a b w) = toJ a + toJ b := by
  dsimp only [s1StepAdd] at hne ⊢
  cases ha0 : sieve45DivEq a s45Zero with
  | true =>
    simp only [ha0] at hne ⊢
    have ha := hComb.1 _ _ ha0
    exact ⟨hvb, by rw [ha, hM.2.1, zero_add]⟩
  | false =>
    simp only [ha0] at hne ⊢
    cases hb0 : sieve45DivEq b s45Zero with
    | true =>
      simp only [hb0] at hne ⊢
      have hb := hComb.1 _ _ hb0
      exact ⟨hva, by rw [hb, hM.2.1, add_zero]⟩
    | false =>
      simp only [hb0] at hne ⊢
      cases hw0 : Nat.beq w 0 with
      | true =>
        simp only [hw0] at hne ⊢
        exact hM.2.2.2.2.2.2.2.2.1 a b hva hvb hne
      | false =>
        simp only [hw0] at hne ⊢
        cases a with | none => cases hne rfl | some a1 =>
        cases a1 with | none => cases hne rfl | some a2 =>
        cases a2 with | inl _ => cases hne rfl | inr a2 =>
        cases b with | none => cases hne rfl | some b1 =>
        cases b1 with | none => cases hne rfl | some b2 =>
        cases b2 with | inl _ => cases hne rfl | inr b2 =>
        dsimp only at hne ⊢
        cases hrp : Nat.beq (sieve45HarleyWit p a2 b2 w).1 p with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit p a2 b2 w).1 ≠ p := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep

def s1BuildChainTail (p : Nat) (step : Sieve45Div) :
    Sieve45Div → List Nat → Option (List Sieve45Div)
  | _, [] => some []
  | cur, w :: ws =>
    s1ForceDiv (s1StepAdd p cur step w) fun nxt =>
    match sieve45DivCanonical p nxt with
    | false => none
    | true =>
      match s1BuildChainTail p step nxt ws with
      | none => none
      | some tl => some (nxt :: tl)

def s1BuildChain (p : Nat) (step start : Sieve45Div) (ws : List Nat) :
    Option (List Sieve45Div) :=
  match sieve45DivCanonical p start with
  | false => none
  | true =>
    match s1BuildChainTail p step start ws with
    | none => none
    | some tl => some (start :: tl)

lemma s1BuildChainTail_sound {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    {step : Sieve45Div} {g : J45 (ZMod p)} (hvs : valid step) (hjs : toJ step = g)
    (base : J45 (ZMod p)) :
    ∀ (ws : List Nat) (cur : Sieve45Div) (k : Nat) (ds : List Sieve45Div),
      s1BuildChainTail p step cur ws = some ds →
      valid cur → toJ cur = base + (k : ℤ) • g →
      ds.length = ws.length ∧
      ∀ i < ds.length, valid (ds.getD i s45Zero) ∧
        toJ (ds.getD i s45Zero) = base + ((k + i + 1 : Nat) : ℤ) • g := by
  intro ws
  induction ws with
  | nil =>
    intro cur k ds h _ _
    simp only [s1BuildChainTail, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons w ws ih =>
    intro cur k ds h hvc hjc
    simp only [s1BuildChainTail, s1ForceDiv_eq] at h
    cases hc : sieve45DivCanonical p (s1StepAdd p cur step w) with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      cases htl : s1BuildChainTail p step (s1StepAdd p cur step w) ws with
      | none => rw [htl] at h; cases h
      | some tl =>
        rw [htl] at h
        injection h with hds
        subst hds
        have hne := hComb.2.1 p _ hc
        rcases s1StepAdd_sound hM hComb hvc hvs hne with ⟨hvn, hjn⟩
        have hjn' : toJ (s1StepAdd p cur step w) = base + ((k + 1 : Nat) : ℤ) • g := by
          rw [hjn, hjc, hjs, add_assoc]
          exact congrArg (base + ·) (by push_cast; rw [add_zsmul, one_zsmul])
        rcases ih _ (k + 1) tl htl hvn hjn' with ⟨hlen, hspec⟩
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hi' : i' < tl.length := by simpa using hi
          have hrec := hspec i' hi'
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec

lemma s1BuildChain_sound {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    {step start : Sieve45Div} {g base : J45 (ZMod p)}
    (hvs : valid step) (hjs : toJ step = g)
    (hv0 : valid start) (hj0 : toJ start = base)
    {ws : List Nat} {ds : List Sieve45Div}
    (h : s1BuildChain p step start ws = some ds) :
    ds.length = ws.length + 1 ∧
    ∀ i < ds.length, valid (ds.getD i s45Zero) ∧
      toJ (ds.getD i s45Zero) = base + (i : ℤ) • g := by
  simp only [s1BuildChain] at h
  cases hc : sieve45DivCanonical p start with
  | false => rw [hc] at h; cases h
  | true =>
    rw [hc] at h
    cases htl : s1BuildChainTail p step start ws with
    | none => rw [htl] at h; cases h
    | some tl =>
      rw [htl] at h
      injection h with hds
      subst hds
      have hj0' : toJ start = base + ((0 : Nat) : ℤ) • g := by simp [hj0]
      rcases s1BuildChainTail_sound hM hComb hvs hjs base ws start 0 tl htl hv0 hj0' with
        ⟨hlen, hspec⟩
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => simpa using And.intro hv0 hj0'
      | succ i' =>
        have hi' : i' < tl.length := by simpa using hi
        simpa [Nat.zero_add] using hspec i' hi'

def s1BuildBSTAux : Nat → Nat → List Nat → Sieve45NatBST × List Nat
  | 0, _, xs => (.nil, xs)
  | _, 0, xs => (.nil, xs)
  | fuel + 1, n + 1, xs =>
    let half := n / 2
    let (l, rest) := s1BuildBSTAux fuel half xs
    match rest with
    | [] => (l, [])
    | v :: rest' =>
      let (r, tail) := s1BuildBSTAux fuel (n - half) rest'
      (.node v l r, tail)

def s1BuildBST (xs : List Nat) : Sieve45NatBST :=
  (s1BuildBSTAux 20 xs.length xs).1

lemma s1BuildBSTAux_mem :
    ∀ fuel n xs t rest, s1BuildBSTAux fuel n xs = (t, rest) →
      (∀ x, sieve45BSTMem t x = true → x ∈ xs) ∧ (∀ x, x ∈ rest → x ∈ xs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n xs t rest h
    simp only [s1BuildBSTAux, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun x hx => by simp [sieve45BSTMem] at hx, fun _ hx => hx⟩
  | succ fuel ih =>
    intro n xs t rest h
    cases n with
    | zero =>
      simp only [s1BuildBSTAux, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨fun x hx => by simp [sieve45BSTMem] at hx, fun _ hx => hx⟩
    | succ m =>
      simp only [s1BuildBSTAux] at h
      rcases hl : s1BuildBSTAux fuel (m / 2) xs with ⟨l, r0⟩
      rw [hl] at h
      dsimp only at h
      rcases ih (m / 2) xs l r0 hl with ⟨hl_mem, hr0_mem⟩
      cases r0 with
      | nil =>
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hl_mem, fun _ hx => by cases hx⟩
      | cons v rest' =>
        dsimp only at h
        rcases hr : s1BuildBSTAux fuel (m - m / 2) rest' with ⟨r, tail⟩
        rw [hr] at h
        dsimp only at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases ih (m - m / 2) rest' r tail hr with ⟨hr_mem, htail_mem⟩
        have hv_in : v ∈ xs := hr0_mem v (by simp)
        have hrest'_in : ∀ x ∈ rest', x ∈ xs := fun x hx => hr0_mem x (by simp [hx])
        refine ⟨fun x hx => ?_, fun x hx => hrest'_in x (htail_mem x hx)⟩
        simp only [sieve45BSTMem] at hx
        cases hbeq : Nat.beq x v with
        | true =>
          have : x = v := Nat.eq_of_beq_eq_true hbeq
          exact this ▸ hv_in
        | false =>
          rw [hbeq] at hx
          cases hblt : Nat.blt x v with
          | true => rw [hblt] at hx; exact hl_mem x hx
          | false => rw [hblt] at hx; exact hrest'_in x (hr_mem x hx)

lemma s1BuildBST_mem {xs : List Nat} {x : Nat} (h : sieve45BSTMem (s1BuildBST xs) x = true) :
    x ∈ xs := by
  unfold s1BuildBST at h
  rcases hEq : s1BuildBSTAux 20 xs.length xs with ⟨t, rest⟩
  rw [hEq] at h
  exact (s1BuildBSTAux_mem 20 xs.length xs t rest hEq).1 x h

def s1MergeAux : Nat → List Nat → List Nat → List Nat
  | 0, xs, _ => xs
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs', y :: ys' =>
    if Nat.blt x y then x :: s1MergeAux fuel xs' (y :: ys')
    else y :: s1MergeAux fuel (x :: xs') ys'

def s1Merge (xs ys : List Nat) : List Nat :=
  s1MergeAux (xs.length + ys.length + 1) xs ys

def s1MergePairs : List (List Nat) → List (List Nat)
  | a :: b :: rest => s1Merge a b :: s1MergePairs rest
  | xs => xs

def s1SortAux : Nat → List (List Nat) → List Nat
  | _, [] => []
  | _, [xs] => xs
  | 0, xs :: _ => xs
  | fuel + 1, xss => s1SortAux fuel (s1MergePairs xss)

def s1Sort (xs : List Nat) : List Nat :=
  s1SortAux 16 (xs.map fun x => [x])

lemma s1MergeAux_mem : ∀ fuel xs ys x, x ∈ s1MergeAux fuel xs ys → x ∈ xs ∨ x ∈ ys := by
  intro fuel
  induction fuel with
  | zero => intro xs ys x hx; left; exact hx
  | succ fuel ih =>
    intro xs ys x hx
    cases xs with
    | nil => right; exact hx
    | cons a xs' =>
      cases ys with
      | nil => left; exact hx
      | cons b ys' =>
        simp only [s1MergeAux] at hx
        split_ifs at hx with hlt
        · rcases List.mem_cons.mp hx with rfl | hx'
          · left; simp
          · rcases ih xs' (b :: ys') x hx' with h1 | h2
            · left; exact List.mem_cons_of_mem a h1
            · right; exact h2
        · rcases List.mem_cons.mp hx with rfl | hx'
          · right; simp
          · rcases ih (a :: xs') ys' x hx' with h1 | h2
            · left; exact h1
            · right; exact List.mem_cons_of_mem b h2

lemma s1Merge_mem : ∀ xs ys x, x ∈ s1Merge xs ys → x ∈ xs ∨ x ∈ ys :=
  fun xs ys x hx => s1MergeAux_mem (xs.length + ys.length + 1) xs ys x hx

lemma s1MergePairs_mem' : ∀ n xss, xss.length ≤ n →
    ∀ x, (∃ xs ∈ s1MergePairs xss, x ∈ xs) → ∃ xs ∈ xss, x ∈ xs := by
  intro n
  induction n with
  | zero =>
    intro xss hlen x ⟨xs, h1, h2⟩
    have : xss = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases h1
  | succ n ih =>
    intro xss hlen x ⟨xs, hmem, hx⟩
    cases xss with
    | nil => cases hmem
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [s1MergePairs, List.mem_singleton] at hmem
        exact ⟨a, by simp, hmem ▸ hx⟩
      | cons b rest =>
        simp only [s1MergePairs, List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · rcases s1Merge_mem a b x hx with ha | hb
          · exact ⟨a, by simp, ha⟩
          · exact ⟨b, by simp, hb⟩
        · rcases ih rest (by simp at hlen; omega) x ⟨xs, hrest, hx⟩ with ⟨ys, hys, hyx⟩
          exact ⟨ys, by simp [hys], hyx⟩

lemma s1Sort_mem {xs : List Nat} {x : Nat} (h : x ∈ s1Sort xs) : x ∈ xs := by
  have haux : ∀ fuel xss, (∃ ys ∈ s1SortAux fuel xss, True) → True := fun _ _ _ => trivial
  have hmem : ∀ fuel xss, x ∈ s1SortAux fuel xss → ∃ ys ∈ xss, x ∈ ys := by
    intro fuel
    induction fuel with
    | zero =>
      intro xss hx
      cases xss with
      | nil => cases hx
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, by simp, by simpa [s1SortAux] using hx⟩
        | cons _ _ => exact ⟨a, by simp, by simpa [s1SortAux] using hx⟩
    | succ fuel ih =>
      intro xss hx
      cases xss with
      | nil => cases hx
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, by simp, by simpa [s1SortAux] using hx⟩
        | cons b rest =>
          simp only [s1SortAux] at hx
          rcases ih (s1MergePairs (a :: b :: rest)) hx with ⟨ys, hys, hyx⟩
          exact s1MergePairs_mem' (a :: b :: rest).length (a :: b :: rest)
            (le_refl _) x ⟨ys, hys, hyx⟩
  rcases hmem 16 (xs.map fun y => [y]) h with ⟨ys, hys, hyx⟩
  rcases List.mem_map.mp hys with ⟨y, hy, rfl⟩
  have : x = y := by simpa using hyx
  exact this ▸ hy

/-! ### Linear combinations and general q-torsion injectivity -/

def s1NsmulAdd (p : Nat) (k : Nat) (g acc : Sieve45Div) : Sieve45Div :=
  match Nat.beq k 0 with
  | true => acc
  | false =>
    match sieve45DivEq acc s45Zero with
    | true => sieve45Nsmul p k g
    | false => sieve45Add p acc (sieve45Nsmul p k g)

lemma s1NsmulAdd_sound {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    {k : Nat} (hk : k < 2 ^ 128) {g acc : Sieve45Div}
    (hvg : valid g) (hva : valid acc)
    (hc : sieve45DivCanonical p (s1NsmulAdd p k g acc) = true) :
    valid (s1NsmulAdd p k g acc) ∧
    toJ (s1NsmulAdd p k g acc) = toJ acc + (k : ℤ) • toJ g := by
  dsimp only [s1NsmulAdd] at hc ⊢
  cases hk0 : Nat.beq k 0 with
  | true =>
    simp only [hk0] at hc ⊢
    have : k = 0 := Nat.eq_of_beq_eq_true hk0
    subst this; exact ⟨hva, by simp⟩
  | false =>
    simp only [hk0] at hc ⊢
    cases ha0 : sieve45DivEq acc s45Zero with
    | true =>
      simp only [ha0] at hc ⊢
      have ha := hComb.1 _ _ ha0
      have hne := hComb.2.1 p _ hc
      rcases hComb.2.2.1 p h2 valid toJ hM k hk g hvg hne with ⟨hv, hj⟩
      exact ⟨hv, by rw [hj, ha, hM.2.1, zero_add, natCast_zsmul]⟩
    | false =>
      simp only [ha0] at hc ⊢
      have hne_add := hComb.2.1 p _ hc
      have hne_mul : sieve45Nsmul p k g ≠ s45Invalid := by
        intro hinv; rw [hinv] at hne_add
        cases acc <;> exact hne_add rfl
      rcases hComb.2.2.1 p h2 valid toJ hM k hk g hvg hne_mul with ⟨hvm, hjm⟩
      rcases hM.2.2.2.2.2.2.2.2.1 acc _ hva hvm hne_add with ⟨hv, hj⟩
      exact ⟨hv, by rw [hj, hjm, natCast_zsmul]⟩

def s1NsmulAddOpt (p k : Nat) (g acc : Sieve45Div) : Option Sieve45Div :=
  s1ForceDiv (s1NsmulAdd p k g acc) fun nxt =>
  match sieve45DivCanonical p nxt with
  | true => some nxt
  | false => none

lemma s1NsmulAddOpt_sound {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    {k : Nat} (hk : k < 2 ^ 128) {g acc res : Sieve45Div}
    (hvg : valid g) (hva : valid acc)
    (h : s1NsmulAddOpt p k g acc = some res) :
    valid res ∧ toJ res = toJ acc + (k : ℤ) • toJ g := by
  simp only [s1NsmulAddOpt, s1ForceDiv_eq] at h
  cases hc : sieve45DivCanonical p (s1NsmulAdd p k g acc) with
  | false => rw [hc] at h; cases h
  | true =>
    rw [hc] at h
    injection h with hres
    subst hres
    exact s1NsmulAdd_sound hM hComb hk hvg hva hc

def s1CombListOpt (p : Nat) : List (Nat × Sieve45Div) → Sieve45Div → Option Sieve45Div
  | [], acc => some acc
  | (c, d) :: rest, acc =>
    match s1NsmulAddOpt p c d acc with
    | none => none
    | some acc' => s1CombListOpt p rest acc'

lemma s1CombListOpt_sound {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound) :
    ∀ (xs : List (Nat × Sieve45Div)) (acc res : Sieve45Div),
      (∀ x ∈ xs, x.1 < 2 ^ 128 ∧ valid x.2) → valid acc →
      s1CombListOpt p xs acc = some res →
      valid res ∧ toJ res = toJ acc + (xs.map fun x => (x.1 : ℤ) • toJ x.2).sum := by
  intro xs
  induction xs with
  | nil =>
    intro acc res _ hva h
    simp only [s1CombListOpt, Option.some.injEq] at h
    subst h
    exact ⟨hva, by simp⟩
  | cons hd tl ih =>
    intro acc res hxs hva h
    simp only [s1CombListOpt] at h
    cases h0 : s1NsmulAddOpt p hd.1 hd.2 acc with
    | none => rw [h0] at h; cases h
    | some acc' =>
      rw [h0] at h
      have hhd := hxs hd (by simp)
      rcases s1NsmulAddOpt_sound hM hComb hhd.1 hhd.2 hva h0 with ⟨hva', hja'⟩
      rcases ih acc' res (fun x hx => hxs x (by simp [hx])) hva' h with ⟨hvr, hjr⟩
      refine ⟨hvr, ?_⟩
      rw [hjr, hja', add_assoc]
      simp

def s1CheckAllCombosLoop (p : Nat) (h : Sieve45Div)
    (sub : Sieve45Div → Bool) (acc : Sieve45Div) : Nat → Bool
  | 0 => true
  | k + 1 =>
    s1ForceDiv (s1NsmulAdd p k h acc) (fun acc' =>
      sieve45DivCanonical p acc' && sub acc') &&
    s1CheckAllCombosLoop p h sub acc k

def s1CheckAllCombos (p q : Nat) : List Sieve45Div → Sieve45Div → Bool
  | [], acc => sieve45DivCanonical p acc && !(sieve45DivEq acc s45Zero)
  | h :: hs, acc => s1CheckAllCombosLoop p h (s1CheckAllCombos p q hs) acc q

def s1CheckProjNonzero (p q : Nat) : List Sieve45Div → Bool
  | [] => true
  | h :: hs => s1CheckAllCombos p q hs h && s1CheckProjNonzero p q hs

lemma s1CheckAllCombosLoop_sound (p : Nat) (h : Sieve45Div) (sub : Sieve45Div → Bool)
    (acc : Sieve45Div) :
    ∀ m, s1CheckAllCombosLoop p h sub acc m = true →
      ∀ k < m, sieve45DivCanonical p (s1NsmulAdd p k h acc) = true ∧
        sub (s1NsmulAdd p k h acc) = true := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m' ih =>
    intro hm k hk
    simp only [s1CheckAllCombosLoop, s1ForceDiv_eq, Bool.and_eq_true] at hm
    by_cases hkm : k = m'
    · subst hkm; exact hm.1
    · exact ih hm.2 k (by omega)

lemma s1CheckAllCombos_sound {p q : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    (hq : q < 2 ^ 128) :
    ∀ (hs : List Sieve45Div) (acc : Sieve45Div),
      (∀ d ∈ hs, valid d) → valid acc →
      s1CheckAllCombos p q hs acc = true →
      ∀ (cs : List Nat), cs.length = hs.length → (∀ c ∈ cs, c < q) →
        toJ acc + (List.zipWith (fun (c : Nat) d => (c : ℤ) • toJ d) cs hs).sum ≠ 0 := by
  intro hs
  induction hs with
  | nil =>
    intro acc _ hva hchk cs hlen _
    cases cs with
    | nil =>
      simp only [s1CheckAllCombos, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      simp only [List.zipWith_nil_left, List.sum_nil, add_zero]
      intro h0
      have heq := hM.2.2.2.2.2.1 acc s45Zero hva hM.1 (by rw [h0, hM.2.1])
      have h1 : sieve45DivEq acc s45Zero = true := by rw [heq]; rfl
      rw [h1] at hchk; cases hchk.2
    | cons _ _ => cases hlen
  | cons h tl ih =>
    intro acc hvs hva hchk cs hlen hlt
    cases cs with
    | nil => cases hlen
    | cons c cs' =>
      simp only [s1CheckAllCombos] at hchk
      have hc_lt : c < q := hlt c (by simp)
      have hvh : valid h := hvs h (by simp)
      have hvtl : ∀ d ∈ tl, valid d := fun d hd => hvs d (by simp [hd])
      rcases s1CheckAllCombosLoop_sound p h (s1CheckAllCombos p q tl) acc q hchk c hc_lt with
        ⟨hcan, hsub⟩
      rcases s1NsmulAdd_sound hM hComb (lt_trans hc_lt hq) hvh hva hcan with ⟨hva', hja'⟩
      have hne := ih _ hvtl hva' hsub cs' (by simpa using hlen)
        (fun x hx => hlt x (by simp [hx]))
      rw [hja', add_assoc] at hne
      simpa [List.zipWith_cons_cons, List.sum_cons] using hne

lemma s1CheckProjNonzero_sound {p q : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    (hqp : q.Prime) (hq : q < 2 ^ 128) :
    ∀ (hs : List Sieve45Div),
      (∀ d ∈ hs, valid d ∧ (q : ℤ) • toJ d = 0) →
      s1CheckProjNonzero p q hs = true →
      ∀ (cs : List Nat), cs.length = hs.length → (∀ c ∈ cs, c < q) →
        (List.zipWith (fun (c : Nat) d => (c : ℤ) • toJ d) cs hs).sum = 0 →
        ∀ c ∈ cs, c = 0 := by
  intro hs
  induction hs with
  | nil =>
    intro _ _ cs hlen _ _ c hc
    cases cs with
    | nil => cases hc
    | cons _ _ => cases hlen
  | cons h tl ih =>
    intro hvs hchk cs hlen hlt hsum
    cases cs with
    | nil => cases hlen
    | cons c cs' =>
      simp only [s1CheckProjNonzero, Bool.and_eq_true] at hchk
      have hvh := hvs h (by simp)
      have hvtl : ∀ d ∈ tl, valid d ∧ (q : ℤ) • toJ d = 0 := fun d hd => hvs d (by simp [hd])
      by_cases hc0 : c = 0
      · subst hc0
        simp only [List.zipWith_cons_cons, List.sum_cons, Nat.cast_zero, zero_zsmul,
          zero_add] at hsum
        have htl0 := ih hvtl hchk.2 cs' (by simpa using hlen)
          (fun x hx => hlt x (by simp [hx])) hsum
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rfl
        · exact htl0 x hx'
      · exfalso
        have hc_lt : c < q := hlt c (by simp)
        rcases s1_exists_mod_inv hqp (by omega) hc_lt with ⟨inv, hinv⟩
        have hsum_scaled : (inv : ℤ) • (List.zipWith (fun (x : Nat) d => (x : ℤ) • toJ d)
            (c :: cs') (h :: tl)).sum = 0 := by
          rw [hsum, smul_zero]
        have hscale_head : (inv : ℤ) • ((c : ℤ) • toJ h) = toJ h := by
          rw [← mul_zsmul]
          have h1 : (inv : ℤ) * (c : ℤ) = ((inv * c : Nat) : ℤ) := by push_cast; ring
          rw [h1, ← s1_nat_zsmul_mod_eq hvh.2 (inv * c), hinv, Nat.cast_one, one_zsmul]
        have htl_len : cs'.length = tl.length := by simpa using hlen
        let cs_mod := cs'.map (fun x => (inv * x) % q)
        have hcs_mod_len : cs_mod.length = tl.length := by simp [cs_mod, htl_len]
        have hcs_mod_lt : ∀ x ∈ cs_mod, x < q := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
          exact Nat.mod_lt _ hqp.pos
        have hscale_tail : ∀ (l1 : List Nat) (l2 : List Sieve45Div),
            (∀ d ∈ l2, (q : ℤ) • toJ d = 0) →
            (inv : ℤ) • (List.zipWith (fun (x : Nat) d => (x : ℤ) • toJ d) l1 l2).sum =
              (List.zipWith (fun (x : Nat) d => (x : ℤ) • toJ d)
                (l1.map fun x => (inv * x) % q) l2).sum := by
          intro l1
          induction l1 with
          | nil => intro l2 _; simp
          | cons y ys ihl =>
            intro l2 hl2
            cases l2 with
            | nil => simp
            | cons d ds =>
              simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, smul_add]
              have hd_ord := hl2 d (by simp)
              have hleft : (inv : ℤ) • ((y : ℤ) • toJ d) =
                  (((inv * y) % q : Nat) : ℤ) • toJ d := by
                rw [← mul_zsmul]
                have hcast : (inv : ℤ) * (y : ℤ) = ((inv * y : Nat) : ℤ) := by push_cast; ring
                rw [hcast, ← s1_nat_zsmul_mod_eq hd_ord (inv * y)]
              rw [hleft, ihl ds (fun z hz => hl2 z (by simp [hz]))]
        rw [List.zipWith_cons_cons, List.sum_cons, smul_add, hscale_head,
          hscale_tail cs' tl (fun d hd => (hvtl d hd).2)] at hsum_scaled
        exact s1CheckAllCombos_sound hM hComb hq tl h (fun d hd => (hvtl d hd).1) hvh.1
          hchk.1 cs_mod hcs_mod_len hcs_mod_lt hsum_scaled

/-- Check `q`-torsion linear independence for `q ∈ {2, 3, 5, 7}` dividing `L = lcm(orders)`. -/
def s1CheckQTorsions (p : Nat) (orders : List Nat) (gs : List Sieve45Div) : Bool :=
  let L := orders.foldl Nat.lcm 1
  s1Is7Smooth L &&
  ([2, 3, 5, 7].all fun q =>
    if Nat.beq (L % q) 0 then
      let sub := (List.zip orders gs).filterMap fun (s, g) =>
        if Nat.beq (s % q) 0 then some (sieve45Nsmul p (s / q) g) else none
      (sub.all (sieve45DivCanonical p)) && s1CheckProjNonzero p q sub
    else true)

lemma s1_list_foldl_lcm_pos : ∀ (xs : List Nat) (acc : Nat), 0 < acc → (∀ x ∈ xs, 0 < x) →
    0 < xs.foldl Nat.lcm acc := by
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons x xs ih =>
    intro acc hacc hxs
    simp only [List.foldl_cons]
    exact ih _ (Nat.lcm_pos hacc (hxs x (by simp))) (fun y hy => hxs y (by simp [hy]))

lemma s1_mem_dvd_foldl_lcm : ∀ (xs : List Nat) (acc x : Nat),
    x ∈ xs → x ∣ xs.foldl Nat.lcm acc := by
  intro xs
  induction xs with
  | nil => intro _ _ hx; cases hx
  | cons a tl ih =>
    intro acc x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have h1 : x ∣ Nat.lcm acc x := Nat.dvd_lcm_right acc x
      have hfold : ∀ (l : List Nat) (a0 : Nat), a0 ∣ l.foldl Nat.lcm a0 := by
        intro l
        induction l with
        | nil => intro a0; exact dvd_refl a0
        | cons b bs ihb =>
          intro a0
          simp only [List.foldl_cons]
          exact dvd_trans (Nat.dvd_lcm_left a0 b) (ihb _)
      exact dvd_trans h1 (hfold tl (Nat.lcm acc x))
    · exact ih (Nat.lcm acc a) x hx'

/-- General kernel-triviality theorem for `r` generators `(g_0, ..., g_{r-1})`. -/
lemma s1CheckQTorsions_ker {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    (orders : List Nat) (gs : List Sieve45Div)
    (hlen : orders.length = gs.length)
    (horders_pos : ∀ s ∈ orders, 0 < s)
    (horders_lt : ∀ s ∈ orders, s < 2 ^ 128)
    (hgs : ∀ i < orders.length, valid (gs.getD i s45Zero) ∧
      ((orders.getD i 1 : ℤ) • toJ (gs.getD i s45Zero) = 0))
    (hchk : s1CheckQTorsions p orders gs = true) :
    ∀ (ds : List Nat), ds.length = orders.length →
      (∀ i < orders.length, ds.getD i 0 < orders.getD i 1) →
      (List.zipWith (fun (d : Nat) g => (d : ℤ) • toJ g) ds gs).sum = 0 →
      ∀ i < orders.length, ds.getD i 0 = 0 := by
  intro ds hds_len hds_lt hsum
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨i0, hi0_lt, hi0_ne⟩
  set L0 := orders.foldl Nat.lcm 1
  simp only [s1CheckQTorsions, Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨hsmooth, hq_all⟩
  rcases s1Is7Smooth_sound hsmooth with ⟨hL0_pos, hL0_fac⟩
  let os := List.zipWith (fun d s => s / Nat.gcd d s) ds orders
  let L := os.foldl Nat.lcm 1
  have hos_len : os.length = orders.length := by simp [os, hds_len]
  have hos_get : ∀ i (hi : i < orders.length),
      os[i]'(by rw [hos_len]; exact hi) =
        orders.getD i 1 / Nat.gcd (ds.getD i 0) (orders.getD i 1) := by
    intro i hi
    simp only [os, List.getElem_zipWith]
    rw [list_getD_eq_getElem ds 0 (by omega), list_getD_eq_getElem orders 1 hi]
  have hord_dvd_L0 : ∀ s ∈ orders, s ∣ L0 := fun s hs => s1_mem_dvd_foldl_lcm orders 1 s hs
  have hos_pos : ∀ o ∈ os, 0 < o := by
    intro o ho
    rcases List.mem_iff_get.mp ho with ⟨⟨idx, hidx⟩, rfl⟩
    simp only [os, List.get_eq_getElem, List.getElem_zipWith]
    have hidx' : idx < orders.length := by simpa [hos_len] using hidx
    have hs_pos := horders_pos orders[idx] (List.getElem_mem hidx')
    have hg_le : Nat.gcd ds[idx] orders[idx] ≤ orders[idx] := Nat.gcd_le_right _ hs_pos
    exact Nat.div_pos hg_le (Nat.gcd_pos_of_pos_right _ hs_pos)
  have hL_pos : 0 < L := s1_list_foldl_lcm_pos os 1 (by omega) hos_pos
  have ho_dvd_s : ∀ i < orders.length,
      (orders.getD i 1 / Nat.gcd (ds.getD i 0) (orders.getD i 1)) ∣ orders.getD i 1 := by
    intro i hi
    have hg_dvd : Nat.gcd (ds.getD i 0) (orders.getD i 1) ∣ orders.getD i 1 :=
      Nat.gcd_dvd_right _ _
    exact ⟨Nat.gcd (ds.getD i 0) (orders.getD i 1), (Nat.div_mul_cancel hg_dvd).symm⟩
  have hL_dvd_L0 : L ∣ L0 := by
    have hfold_dvd : ∀ (xs : List Nat) (acc : Nat),
        acc ∣ L0 → (∀ x ∈ xs, x ∣ L0) → xs.foldl Nat.lcm acc ∣ L0 := by
      intro xs
      induction xs with
      | nil => intro acc hacc _; exact hacc
      | cons a tl ih =>
        intro acc hacc hxs
        simp only [List.foldl_cons]
        exact ih _ (Nat.lcm_dvd hacc (hxs a (by simp))) (fun y hy => hxs y (by simp [hy]))
    apply hfold_dvd os 1 (one_dvd _)
    intro o ho
    rcases List.mem_iff_get.mp ho with ⟨⟨idx, hidx⟩, rfl⟩
    have hidx' : idx < orders.length := by simpa [hos_len] using hidx
    have hs_mem : orders.getD idx 1 ∈ orders := list_getD_mem orders idx 1 hidx'
    have h1 := ho_dvd_s idx hidx'
    have h2 := hord_dvd_L0 _ hs_mem
    simp only [List.get_eq_getElem]
    rw [hos_get idx hidx']
    exact dvd_trans h1 h2
  have ho_i0_gt1 : 1 < orders.getD i0 1 / Nat.gcd (ds.getD i0 0) (orders.getD i0 1) := by
    have hg_dvd : Nat.gcd (ds.getD i0 0) (orders.getD i0 1) ∣ orders.getD i0 1 :=
      Nat.gcd_dvd_right _ _
    have hlt_d := hds_lt i0 hi0_lt
    have hg_lt : Nat.gcd (ds.getD i0 0) (orders.getD i0 1) < orders.getD i0 1 := by
      apply lt_of_le_of_ne
      · exact Nat.le_of_dvd (horders_pos _ (list_getD_mem orders i0 1 hi0_lt)) hg_dvd
      · intro heq
        exact hi0_ne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left _ _) hlt_d)
    have hmul : (orders.getD i0 1 / Nat.gcd (ds.getD i0 0) (orders.getD i0 1)) *
        Nat.gcd (ds.getD i0 0) (orders.getD i0 1) = orders.getD i0 1 := Nat.div_mul_cancel hg_dvd
    nlinarith
  have ho_i0_mem : orders.getD i0 1 / Nat.gcd (ds.getD i0 0) (orders.getD i0 1) ∈ os := by
    rw [← hos_get i0 hi0_lt]
    exact List.getElem_mem (by rw [hos_len]; exact hi0_lt)
  have hL_ne1 : L ≠ 1 := by
    intro hL1
    have hdvd1 : orders.getD i0 1 / Nat.gcd (ds.getD i0 0) (orders.getD i0 1) ∣ L :=
      s1_mem_dvd_foldl_lcm os 1 _ ho_i0_mem
    rw [hL1] at hdvd1
    have := Nat.le_of_dvd (by omega) hdvd1
    omega
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
  have hq_L0 : q ∣ L0 := dvd_trans hqd hL_dvd_L0
  have hq_mem : q ∈ [2, 3, 5, 7] := by
    rcases hL0_fac q hqp hq_L0 with rfl | rfl | rfl | rfl <;> simp
  have hq_chk := hq_all q hq_mem
  have hL0_mod : Nat.beq (L0 % q) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hq_L0)
  simp only [L0] at hL0_mod
  rw [if_pos hL0_mod] at hq_chk
  simp only [Bool.and_eq_true, List.all_eq_true] at hq_chk
  rcases hq_chk with ⟨hsub_can, hproj⟩
  set t := L / q
  have hqt : q * t = L := Nat.mul_div_cancel' hqd
  have hr_prop : ∀ i < orders.length,
      let s := orders.getD i 1
      let d := ds.getD i 0
      let r := (t * d) % s
      r < s ∧ s ∣ q * r ∧ (r = 0 → s / Nat.gcd d s ∣ t) := by
    intro i hi s d r
    have hs_pos : 0 < s := horders_pos s (list_getD_mem orders i 1 hi)
    have hr_lt : r < s := Nat.mod_lt _ hs_pos
    have ho_mem : s / Nat.gcd d s ∈ os := by
      rw [← hos_get i hi]
      exact List.getElem_mem (by rw [hos_len]; exact hi)
    have ho_L : s / Nat.gcd d s ∣ L := s1_mem_dvd_foldl_lcm os 1 _ ho_mem
    have hsdvd : s ∣ q * (t * d) := by
      rcases ho_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d s with ⟨k, hk⟩
      set g0 := Nat.gcd d s
      have ho_mul : (s / g0) * g0 = s := Nat.div_mul_cancel (Nat.gcd_dvd_right d s)
      exact ⟨u * k, by
        calc q * (t * d) = L * d := by rw [← mul_assoc, hqt]
          _ = L * (g0 * k) := by rw [hk]
          _ = ((s / g0) * g0) * (u * k) := by rw [hu]; ring
          _ = s * (u * k) := by rw [ho_mul]⟩
    have hqr : s ∣ q * r := by
      have hdiv := Nat.div_add_mod (t * d) s
      have h1 : q * (t * d) = s * (q * ((t * d) / s)) + q * r := by
        calc q * (t * d) = q * (s * ((t * d) / s) + r) := by conv_lhs => rw [← hdiv]
          _ = s * (q * ((t * d) / s)) + q * r := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d) / s), rfl⟩).mp (h1 ▸ hsdvd)
    refine ⟨hr_lt, hqr, fun hr0 => ?_⟩
    rcases Nat.dvd_of_mod_eq_zero hr0 with ⟨k, hk⟩
    have hpos : 0 < Nat.gcd d s := Nat.gcd_pos_of_pos_right d hs_pos
    have hcop : Nat.Coprime (d / Nat.gcd d s) (s / Nat.gcd d s) :=
      Nat.coprime_div_gcd_div_gcd hpos
    have ho_mul : (s / Nat.gcd d s) * Nat.gcd d s = s :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right d s)
    have hm : (s / Nat.gcd d s) ∣ t * (d / Nat.gcd d s) := by
      refine ⟨k, Nat.eq_of_mul_eq_mul_left hpos ?_⟩
      calc Nat.gcd d s * (t * (d / Nat.gcd d s))
          = t * (Nat.gcd d s * (d / Nat.gcd d s)) := by ring
        _ = t * d := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d s)]
        _ = s * k := hk
        _ = ((s / Nat.gcd d s) * Nat.gcd d s) * k := by rw [ho_mul]
        _ = Nat.gcd d s * ((s / Nat.gcd d s) * k) := by ring
    exact hcop.symm.dvd_of_dvd_mul_right hm
  have hr_not_all0 : ∃ i < orders.length, (t * ds.getD i 0) % orders.getD i 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have ho_t : ∀ o ∈ os, o ∣ t := by
      intro o ho
      rcases List.mem_iff_get.mp ho with ⟨⟨idx, hidx⟩, rfl⟩
      have hidx' : idx < orders.length := by simpa [hos_len] using hidx
      simp only [List.get_eq_getElem]
      rw [hos_get idx hidx']
      exact (hr_prop idx hidx').2.2 (hall idx hidx')
    have hLt : L ∣ t := by
      have hfold_dvd : ∀ (xs : List Nat) (acc : Nat),
          acc ∣ t → (∀ x ∈ xs, x ∣ t) → xs.foldl Nat.lcm acc ∣ t := by
        intro xs
        induction xs with
        | nil => intro acc hacc _; exact hacc
        | cons a tl ih =>
          intro acc hacc hxs
          simp only [List.foldl_cons]
          exact ih _ (Nat.lcm_dvd hacc (hxs a (by simp))) (fun y hy => hxs y (by simp [hy]))
      exact hfold_dvd os 1 (one_dvd _) ho_t
    have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
    have := hqp.two_le
    nlinarith
  have hsum_t : (t : ℤ) • (List.zipWith (fun (d : Nat) g => (d : ℤ) • toJ g) ds gs).sum = 0 := by
    rw [hsum, smul_zero]
  let pairs := List.zip orders (List.zip ds gs)
  have hpairs_len : pairs.length = orders.length := by simp [pairs, hds_len, ← hlen]
  have hpairs_get : ∀ i (hi : i < orders.length),
      pairs[i]'(by rw [hpairs_len]; exact hi) =
        (orders.getD i 1, ds.getD i 0, gs.getD i s45Zero) := by
    intro i hi
    simp only [pairs, List.getElem_zip]
    rw [list_getD_eq_getElem orders 1 hi, list_getD_eq_getElem ds 0 (by omega),
      list_getD_eq_getElem gs s45Zero (by omega)]
  have hpairs_prop : ∀ x ∈ pairs,
      let s := x.1; let d := x.2.1; let g := x.2.2
      valid g ∧ (s : ℤ) • toJ g = 0 ∧ 0 < s ∧ s < 2 ^ 128 ∧
      (t * d) % s < s ∧ s ∣ q * ((t * d) % s) := by
    intro x hx
    rcases List.mem_iff_get.mp hx with ⟨⟨idx, hidx⟩, rfl⟩
    have hidx_o : idx < orders.length := by rw [← hpairs_len]; exact hidx
    have hgd := hgs idx hidx_o
    have hrp := hr_prop idx hidx_o
    have hs_mem := list_getD_mem orders idx 1 hidx_o
    have hs_pos := horders_pos _ hs_mem
    have hs_lt := horders_lt _ hs_mem
    simp only [List.get_eq_getElem]
    rw [hpairs_get idx hidx_o]
    exact ⟨hgd.1, hgd.2, hs_pos, hs_lt, hrp.1, hrp.2.1⟩
  have hsub_eq :
      (List.zip orders gs).filterMap (fun (s, g) =>
        if Nat.beq (s % q) 0 then some (sieve45Nsmul p (s / q) g) else none) =
      pairs.filterMap (fun (s, _, g) =>
        if Nat.beq (s % q) 0 then some (sieve45Nsmul p (s / q) g) else none) := by
    have hzip : ∀ (l1 : List Nat) (l2 : List Nat) (l3 : List Sieve45Div),
        l2.length = l3.length →
        (List.zip l1 l3).filterMap (fun x =>
          if Nat.beq (x.1 % q) 0 then some (sieve45Nsmul p (x.1 / q) x.2) else none) =
        (List.zip l1 (List.zip l2 l3)).filterMap (fun x =>
          if Nat.beq (x.1 % q) 0 then some (sieve45Nsmul p (x.1 / q) x.2.2) else none) := by
      intro l1
      induction l1 with
      | nil => intro l2 l3 _; simp
      | cons a l1' ih1 =>
        intro l2 l3 hl23
        cases l2 with
        | nil =>
          cases l3 with
          | nil => simp
          | cons _ _ => simp at hl23
        | cons b l2' =>
          cases l3 with
          | nil => simp at hl23
          | cons c l3' =>
            simp only [List.zip_cons_cons, List.filterMap_cons]
            rw [ih1 l2' l3' (by simpa using hl23)]
    exact hzip orders ds gs (by rw [hds_len, hlen])
  have hsum_zip : (List.zipWith (fun (d : Nat) g => (d : ℤ) • toJ g) ds gs).sum =
      (pairs.map fun (_, (d : Nat), g) => (d : ℤ) • toJ g).sum := by
    have hz : ∀ (l1 : List Nat) (l2 : List Nat) (l3 : List Sieve45Div),
        l1.length = l2.length → l2.length = l3.length →
        (List.zipWith (fun (d : Nat) g => (d : ℤ) • toJ g) l2 l3).sum =
        ((List.zip l1 (List.zip l2 l3)).map fun (_, (d : Nat), g) => (d : ℤ) • toJ g).sum := by
      intro l1
      induction l1 with
      | nil =>
        intro l2 l3 h12 h23
        cases l2 with
        | nil => cases l3 <;> simp at h23 ⊢
        | cons _ _ => cases h12
      | cons a l1' ih1 =>
        intro l2 l3 h12 h23
        cases l2 with
        | nil => cases h12
        | cons b l2' =>
          cases l3 with
          | nil => cases h23
          | cons c l3' =>
            simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.map_cons, List.sum_cons]
            rw [ih1 l2' l3' (by simpa using h12) (by simpa using h23)]
    exact hz orders ds gs hds_len.symm (by rw [hds_len, hlen])
  let mkSub (ps : List (Nat × Nat × Sieve45Div)) : List Sieve45Div :=
    ps.filterMap fun (s, _, g) =>
      if Nat.beq (s % q) 0 then some (sieve45Nsmul p (s / q) g) else none
  let mkCs (ps : List (Nat × Nat × Sieve45Div)) : List Nat :=
    ps.filterMap fun (s, d, _) =>
      if Nat.beq (s % q) 0 then some (((t * d) % s) / (s / q)) else none
  have hreduce : ∀ (ps : List (Nat × Nat × Sieve45Div)),
      (∀ x ∈ ps, x ∈ pairs) →
      (∀ x ∈ ps, valid x.2.2 ∧ (x.1 : ℤ) • toJ x.2.2 = 0 ∧ 0 < x.1 ∧ x.1 < 2 ^ 128 ∧
        (t * x.2.1) % x.1 < x.1 ∧ x.1 ∣ q * ((t * x.2.1) % x.1)) →
      (mkCs ps).length = (mkSub ps).length ∧
      (∀ c ∈ mkCs ps, c < q) ∧
      (t : ℤ) • (ps.map fun (_, (d : Nat), g) => (d : ℤ) • toJ g).sum =
        (List.zipWith (fun (c : Nat) h => (c : ℤ) • toJ h) (mkCs ps) (mkSub ps)).sum ∧
      ((∃ x ∈ ps, (t * x.2.1) % x.1 ≠ 0) → ∃ c ∈ mkCs ps, c ≠ 0) := by
    intro ps
    induction ps with
    | nil =>
      intro _ _
      refine ⟨rfl, (fun _ hc => by cases hc), (by simp [mkCs, mkSub]),
        (fun ⟨x, hx, _⟩ => by cases hx)⟩
    | cons hd tl ih =>
      intro hmem_p hps
      rcases hd with ⟨s, d, g⟩
      have hhd := hps (s, d, g) (by simp)
      rcases hhd with ⟨hvg, hord, hs_pos, hs_lt, hr_lt, hqr⟩
      rcases ih (fun x hx => hmem_p x (by simp [hx])) (fun x hx => hps x (by simp [hx])) with
        ⟨ih_len, ih_lt, ih_sum, ih_nz⟩
      have htd_term : (t : ℤ) • ((d : ℤ) • toJ g) = (((t * d) % s : Nat) : ℤ) • toJ g := by
        rw [← mul_zsmul]
        have hcast : (t : ℤ) * (d : ℤ) = ((t * d : Nat) : ℤ) := by push_cast; ring
        rw [hcast, s1_nat_zsmul_mod_eq hord]
      by_cases hqs : Nat.beq (s % q) 0 = true
      · have hq_dvd_s : q ∣ s := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hqs)
        have hsq_mul : q * (s / q) = s := Nat.mul_div_cancel' hq_dvd_s
        have hdvd_sq : s / q ∣ (t * d) % s :=
          Nat.dvd_of_mul_dvd_mul_left hqp.pos (hsq_mul.symm ▸ hqr)
        have hcmul : (s / q) * (((t * d) % s) / (s / q)) = (t * d) % s :=
          Nat.mul_div_cancel' hdvd_sq
        have hc_lt : ((t * d) % s) / (s / q) < q := by
          have hlt_mul : (s / q) * (((t * d) % s) / (s / q)) < (s / q) * q := by
            rw [hcmul, mul_comm (s / q) q, hsq_mul]; exact hr_lt
          exact Nat.lt_of_mul_lt_mul_left hlt_mul
        have hcan_sq : sieve45DivCanonical p (sieve45Nsmul p (s / q) g) = true := by
          apply hsub_can
          rw [hsub_eq]
          simp only [List.mem_filterMap]
          exact ⟨(s, d, g), hmem_p (s, d, g) (by simp), by simp [hqs]⟩
        have hne_sq := hComb.2.1 p _ hcan_sq
        have hsq_lt128 : s / q < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hs_lt
        rcases hComb.2.2.1 p h2 valid toJ hM (s / q) hsq_lt128 g hvg hne_sq with ⟨_, hjsq⟩
        have hterm_eq : (((t * d) % s : Nat) : ℤ) • toJ g =
            ((((t * d) % s) / (s / q) : Nat) : ℤ) • toJ (sieve45Nsmul p (s / q) g) := by
          rw [hjsq, ← natCast_zsmul, ← mul_zsmul]
          have hcast : ((((t * d) % s) / (s / q) : Nat) : ℤ) * ((s / q : Nat) : ℤ) =
              (((t * d) % s : Nat) : ℤ) := by
            exact_mod_cast (by rw [mul_comm, hcmul])
          rw [hcast]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [mkCs, mkSub, List.filterMap_cons, hqs, ↓reduceIte, List.length_cons]
          rw [ih_len]
        · intro c hc
          simp only [mkCs, List.filterMap_cons, hqs, ↓reduceIte, List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact hc_lt
          · exact ih_lt c hc'
        · simp only [mkCs, mkSub, List.filterMap_cons, hqs, ↓reduceIte,
            List.map_cons, List.sum_cons, smul_add, List.zipWith_cons_cons]
          dsimp only [mkCs, mkSub] at ih_sum
          rw [htd_term, hterm_eq, ih_sum]
        · rintro ⟨x, hx, hnx⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · refine ⟨((t * d) % s) / (s / q), ?_, fun hc0 => ?_⟩
            · simp only [mkCs, List.filterMap_cons, hqs, ↓reduceIte, List.mem_cons]
              left; trivial
            · have : (t * d) % s = 0 := by rw [← hcmul, hc0, mul_zero]
              exact hnx this
          · rcases ih_nz ⟨x, hx', hnx⟩ with ⟨c, hc_mem, hc_ne⟩
            refine ⟨c, ?_, hc_ne⟩
            simp only [mkCs, List.filterMap_cons, hqs, ↓reduceIte, List.mem_cons]
            right; exact hc_mem
      · have hq_ndvd : ¬ (q ∣ s) := fun hdvd =>
          hqs (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        have hcop : Nat.Coprime s q := (hqp.coprime_iff_not_dvd).mpr hq_ndvd |>.symm
        have hs_dvd_r : s ∣ (t * d) % s := hcop.dvd_of_dvd_mul_left hqr
        have hr0 : (t * d) % s = 0 := Nat.eq_zero_of_dvd_of_lt hs_dvd_r hr_lt
        simp only [mkCs, mkSub, List.filterMap_cons, hqs, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ih_len, ih_lt, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons, smul_add]
          rw [htd_term, hr0, Nat.cast_zero, zero_zsmul, zero_add, ih_sum]
        · rintro ⟨x, hx, hnx⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hr0 hnx
          · exact ih_nz ⟨x, hx', hnx⟩
  rcases hreduce pairs (fun _ h => h) hpairs_prop with ⟨hcs_len, hcs_lt, hcs_sum, hcs_nz⟩
  have hsub_val_ord : ∀ h ∈ mkSub pairs, valid h ∧ (q : ℤ) • toJ h = 0 := by
    intro h hh
    simp only [mkSub, List.mem_filterMap] at hh
    rcases hh with ⟨⟨s, d, g⟩, hmem, hif⟩
    rcases hpairs_prop (s, d, g) hmem with ⟨hvg, hord, _, hs_lt, _⟩
    split_ifs at hif with hqs
    injection hif with hh_eq
    subst hh_eq
    have hq_dvd : q ∣ s := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hqs)
    have hcan : sieve45DivCanonical p (sieve45Nsmul p (s / q) g) = true := by
      apply hsub_can
      rw [hsub_eq]
      simp only [List.mem_filterMap]
      exact ⟨(s, d, g), hmem, by simp [hqs]⟩
    have hne := hComb.2.1 p _ hcan
    have hsq_lt : s / q < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hs_lt
    rcases hComb.2.2.1 p h2 valid toJ hM (s / q) hsq_lt g hvg hne with ⟨hv, hj⟩
    refine ⟨hv, ?_⟩
    rw [hj, ← natCast_zsmul, ← mul_zsmul]
    have hmul : (q : ℤ) * ((s / q : Nat) : ℤ) = (s : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hq_dvd
    rw [hmul, hord]
  have hsub_sum0 :
      (List.zipWith (fun (c : Nat) h => (c : ℤ) • toJ h) (mkCs pairs) (mkSub pairs)).sum = 0 := by
    rw [← hcs_sum, ← hsum_zip, hsum_t]
  have hq_lt128 : q < 2 ^ 128 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
    rcases hq_mem with rfl | rfl | rfl | rfl <;> norm_num
  have hproj' : s1CheckProjNonzero p q (mkSub pairs) = true := by
    dsimp only [mkSub]
    rw [← hsub_eq]
    exact hproj
  have hall0 := s1CheckProjNonzero_sound hM hComb hqp hq_lt128 (mkSub pairs) hsub_val_ord
    hproj' (mkCs pairs) hcs_len hcs_lt hsub_sum0
  rcases hr_not_all0 with ⟨i1, hi1_lt, hi1_nz⟩
  have hi1_pairs : (orders.getD i1 1, ds.getD i1 0, gs.getD i1 s45Zero) ∈ pairs := by
    rw [← hpairs_get i1 hi1_lt]
    exact List.getElem_mem (by rw [hpairs_len]; exact hi1_lt)
  rcases hcs_nz ⟨_, hi1_pairs, hi1_nz⟩ with ⟨c, hc_mem, hc_ne⟩
  exact hc_ne (hall0 c hc_mem)

lemma s1CheckQTorsions_inj {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    (orders : List Nat) (gs : List Sieve45Div)
    (hlen : orders.length = gs.length)
    (horders_pos : ∀ s ∈ orders, 0 < s)
    (horders_lt : ∀ s ∈ orders, s < 2 ^ 128)
    (hgs : ∀ i < orders.length, valid (gs.getD i s45Zero) ∧
      ((orders.getD i 1 : ℤ) • toJ (gs.getD i s45Zero) = 0))
    (hchk : s1CheckQTorsions p orders gs = true) :
    ∀ (us vs : List Nat), us.length = orders.length → vs.length = orders.length →
      (∀ i < orders.length, us.getD i 0 < orders.getD i 1) →
      (∀ i < orders.length, vs.getD i 0 < orders.getD i 1) →
      (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) us gs).sum =
      (List.zipWith (fun (v : Nat) g => (v : ℤ) • toJ g) vs gs).sum →
      ∀ i < orders.length, us.getD i 0 = vs.getD i 0 := by
  intro us vs hu_len hv_len hu_lt hv_lt heq
  let ds := List.zipWith (fun (s : Nat) (uv : Nat × Nat) =>
    (((uv.1 : ℤ) - (uv.2 : ℤ)) % (s : ℤ)).toNat) orders (List.zip us vs)
  have hds_len : ds.length = orders.length := by simp [ds, hu_len, hv_len]
  have hds_get : ∀ i (hi : i < orders.length),
      ds.getD i 0 = (((us.getD i 0 : ℤ) - (vs.getD i 0 : ℤ)) % (orders.getD i 1 : ℤ)).toNat := by
    intro i hi
    rw [list_getD_eq_getElem ds 0 (by rw [hds_len]; exact hi)]
    simp only [ds, List.getElem_zipWith, List.getElem_zip]
    rw [list_getD_eq_getElem orders 1 hi, list_getD_eq_getElem us 0 (by omega),
      list_getD_eq_getElem vs 0 (by omega)]
  have hds_lt : ∀ i < orders.length, ds.getD i 0 < orders.getD i 1 := by
    intro i hi
    have hs_pos : 0 < orders.getD i 1 := horders_pos _ (list_getD_mem orders i 1 hi)
    have hnn : 0 ≤ (((us.getD i 0 : ℤ) - (vs.getD i 0 : ℤ)) % (orders.getD i 1 : ℤ)) :=
      Int.emod_nonneg _ (by omega)
    have hlt : (((us.getD i 0 : ℤ) - (vs.getD i 0 : ℤ)) % (orders.getD i 1 : ℤ)) <
        (orders.getD i 1 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    rw [hds_get i hi]
    omega
  have hds_sum : (List.zipWith (fun (d : Nat) g => (d : ℤ) • toJ g) ds gs).sum = 0 := by
    have hsub : (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) us gs).sum -
        (List.zipWith (fun (v : Nat) g => (v : ℤ) • toJ g) vs gs).sum = 0 := sub_eq_zero.mpr heq
    have hzw : ∀ (l_o l_u l_v : List Nat) (l_g : List Sieve45Div),
        l_o.length = l_g.length → l_u.length = l_o.length → l_v.length = l_o.length →
        (∀ i < l_o.length, 0 < l_o.getD i 1) →
        (∀ i < l_o.length, (l_o.getD i 1 : ℤ) • toJ (l_g.getD i s45Zero) = 0) →
        (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) l_u l_g).sum -
        (List.zipWith (fun (v : Nat) g => (v : ℤ) • toJ g) l_v l_g).sum =
        (List.zipWith (fun (d : Nat) g => (d : ℤ) • toJ g)
          (List.zipWith (fun (s : Nat) (uv : Nat × Nat) =>
            (((uv.1 : ℤ) - (uv.2 : ℤ)) % (s : ℤ)).toNat) l_o (List.zip l_u l_v)) l_g).sum := by
      intro l_o
      induction l_o with
      | nil =>
        intro l_u l_v l_g hog huo hvo _ _
        cases l_u <;> cases l_v <;> cases l_g <;> simp at hog huo hvo ⊢
      | cons s os ih =>
        intro l_u l_v l_g hog huo hvo hpos hord
        cases l_u with
        | nil => cases huo
        | cons u us' =>
          cases l_v with
          | nil => cases hvo
          | cons v vs' =>
            cases l_g with
            | nil => cases hog
            | cons g gs' =>
              simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.sum_cons]
              have hs_pos0 : 0 < s := hpos 0 (by simp)
              have hord0 : (s : ℤ) • toJ g = 0 := hord 0 (by simp)
              have hterm := s1_zsmul_mod_eq hs_pos0 hord0 ((u : ℤ) - (v : ℤ))
              rw [sub_zsmul] at hterm
              have hih := ih us' vs' gs' (by simpa using hog) (by simpa using huo)
                (by simpa using hvo)
                (fun i hi => by simpa using hpos (i + 1) (by simpa using hi))
                (fun i hi => by simpa using hord (i + 1) (by simpa using hi))
              calc (u : ℤ) • toJ g +
                    (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) us' gs').sum -
                    ((v : ℤ) • toJ g +
                      (List.zipWith (fun (v : Nat) g => (v : ℤ) • toJ g) vs' gs').sum)
                  = ((u : ℤ) • toJ g + -((v : ℤ) • toJ g)) +
                    ((List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) us' gs').sum -
                      (List.zipWith (fun (v : Nat) g => (v : ℤ) • toJ g) vs' gs').sum) := by abel
                _ = (((((u : ℤ) - (v : ℤ)) % (s : ℤ)).toNat : ℤ) • toJ g) +
                    (List.zipWith (fun (d : Nat) g => (d : ℤ) • toJ g)
                      (List.zipWith (fun (s : Nat) (uv : Nat × Nat) =>
                        (((uv.1 : ℤ) - (uv.2 : ℤ)) % (s : ℤ)).toNat)
                        os (List.zip us' vs')) gs').sum := by
                    rw [hterm, hih]
    rw [← hzw orders us vs gs hlen hu_len hv_len
      (fun i hi => horders_pos _ (list_getD_mem orders i 1 hi)) (fun i hi => (hgs i hi).2)]
    exact hsub
  have hall0 := s1CheckQTorsions_ker hM hComb orders gs hlen horders_pos horders_lt hgs hchk
    ds hds_len hds_lt hds_sum
  intro i hi
  have hdi0 := hall0 i hi
  rw [hds_get i hi] at hdi0
  have hs_pos : 0 < orders.getD i 1 := horders_pos _ (list_getD_mem orders i 1 hi)
  have hnn : 0 ≤ (((us.getD i 0 : ℤ) - (vs.getD i 0 : ℤ)) % (orders.getD i 1 : ℤ)) :=
    Int.emod_nonneg _ (by omega)
  have hmod0 : ((us.getD i 0 : ℤ) - (vs.getD i 0 : ℤ)) % (orders.getD i 1 : ℤ) = 0 := by omega
  rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩
  have hu_i : (us.getD i 0 : ℤ) < (orders.getD i 1 : ℤ) := by exact_mod_cast hu_lt i hi
  have hv_i : (vs.getD i 0 : ℤ) < (orders.getD i 1 : ℤ) := by exact_mod_cast hv_lt i hi
  by_cases hk0 : k = 0
  · subst hk0; omega
  · have hcases : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hcases with hk_le | hk_ge
    · nlinarith
    · nlinarith

/-! ### Unified Stage 1 Prime Certificate Verifier (Rank 1, 2, 3; Batch & P2) -/

structure S1PrimeCert where
  p : Nat
  inv5 : Nat
  r : Nat
  orders : List Nat
  gLins : List (Nat × Nat × Nat × Nat)
  linRows : List (Nat × Nat × Nat × Nat)
  mask : Nat
  B : Nat
  babyWs : List Nat
  stepBW : Nat
  giantWs : List Nat
  extWs : List (List Nat)
  bstChunks : List Nat
  nBst : Nat
  ysChunks : List Nat
  isP2 : Bool
  wantChunks : List Nat
  fullChains : List (List Nat × List Nat)

def s1EvalLin4 (c : Nat × Nat × Nat × Nat) (m : Fin 4 → ℤ) : ℤ :=
  (c.1 : ℤ) * m 0 + (c.2.1 : ℤ) * m 1 + (c.2.2.1 : ℤ) * m 2 + (c.2.2.2 : ℤ) * m 3

def s1EncodeCode (cs orders : List Nat) : Nat :=
  (List.zip cs orders).foldl (fun acc (c, s) => acc * s + c) 0

def s1EvalCodeZ (linRows : List (Nat × Nat × Nat × Nat)) (orders : List Nat) (m : Fin 4 → ℤ) : ℤ :=
  (List.zip linRows orders).foldl
    (fun acc (row, s) => acc * (s : ℤ) + (s1EvalLin4 row m % (s : ℤ))) 0

def s1BuildRP (p r : Nat) : Option (List Sieve45Div) :=
  s1ForceDiv (sieve45Nsmul p r (sieve45BasisDiv p 0)) fun d0 =>
  s1ForceDiv (sieve45Nsmul p r (sieve45BasisDiv p 1)) fun d1 =>
  s1ForceDiv (sieve45Nsmul p r (sieve45BasisDiv p 2)) fun d2 =>
  s1ForceDiv (sieve45Nsmul p r (sieve45BasisDiv p 3)) fun d3 =>
  if sieve45DivCanonical p d0 && sieve45DivCanonical p d1 &&
     sieve45DivCanonical p d2 && sieve45DivCanonical p d3 then
    some [d0, d1, d2, d3]
  else none

lemma s1BuildRP_sound {p r : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    (hr : r < 2 ^ 128) {rps : List Sieve45Div} (h : s1BuildRP p r = some rps) :
    rps.length = 4 ∧ ∀ j : Fin 4,
      valid (rps.getD j.1 s45Zero) ∧
      toJ (rps.getD j.1 s45Zero) = (r : ℤ) • sieve45BasisModP p h2 j := by
  simp only [s1BuildRP, s1ForceDiv_eq] at h
  split_ifs at h with hcan
  simp only [Bool.and_eq_true] at hcan
  rcases hcan with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩
  injection h with hrps
  subst hrps
  refine ⟨rfl, fun j => ?_⟩
  fin_cases j
  · have h0 := hComb.2.2.1 p h2 valid toJ hM r hr _ (hM.2.2.2.2.1 0).1 (hComb.2.1 p _ hc0)
    rw [(hM.2.2.2.2.1 0).2, ← natCast_zsmul] at h0; exact h0
  · have h1 := hComb.2.2.1 p h2 valid toJ hM r hr _ (hM.2.2.2.2.1 1).1 (hComb.2.1 p _ hc1)
    rw [(hM.2.2.2.2.1 1).2, ← natCast_zsmul] at h1; exact h1
  · have h2' := hComb.2.2.1 p h2 valid toJ hM r hr _ (hM.2.2.2.2.1 2).1 (hComb.2.1 p _ hc2)
    rw [(hM.2.2.2.2.1 2).2, ← natCast_zsmul] at h2'; exact h2'
  · have h3 := hComb.2.2.1 p h2 valid toJ hM r hr _ (hM.2.2.2.2.1 3).1 (hComb.2.1 p _ hc3)
    rw [(hM.2.2.2.2.1 3).2, ← natCast_zsmul] at h3; exact h3

def s1BuildGens (p : Nat) (rps : List Sieve45Div) :
    List (Nat × Nat × Nat × Nat) → Option (List Sieve45Div)
  | [] => some []
  | c :: cs =>
    let pairs := [(c.1, rps.getD 0 s45Zero), (c.2.1, rps.getD 1 s45Zero),
      (c.2.2.1, rps.getD 2 s45Zero), (c.2.2.2, rps.getD 3 s45Zero)]
    match s1CombListOpt p pairs s45Zero with
    | none => none
    | some g =>
      match s1BuildGens p rps cs with
      | none => none
      | some tl => some (g :: tl)

lemma s1BuildGens_sound {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    {rps : List Sieve45Div} (hrps : ∀ j : Fin 4, valid (rps.getD j.1 s45Zero)) :
    ∀ (gLins : List (Nat × Nat × Nat × Nat)) (gs : List Sieve45Div),
      (∀ c ∈ gLins, c.1 < 2 ^ 128 ∧ c.2.1 < 2 ^ 128 ∧ c.2.2.1 < 2 ^ 128 ∧ c.2.2.2 < 2 ^ 128) →
      s1BuildGens p rps gLins = some gs →
      gs.length = gLins.length ∧ ∀ d ∈ gs, valid d := by
  intro gLins
  induction gLins with
  | nil =>
    intro gs _ h
    simp only [s1BuildGens, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hd => by cases hd⟩
  | cons c cs ih =>
    intro gs hlt h
    simp only [s1BuildGens] at h
    cases hg : s1CombListOpt p [(c.1, rps.getD 0 s45Zero), (c.2.1, rps.getD 1 s45Zero),
        (c.2.2.1, rps.getD 2 s45Zero), (c.2.2.2, rps.getD 3 s45Zero)] s45Zero with
    | none => rw [hg] at h; cases h
    | some g =>
      rw [hg] at h
      cases htl : s1BuildGens p rps cs with
      | none => rw [htl] at h; cases h
      | some tl =>
        rw [htl] at h
        injection h with hgs
        subst hgs
        have hc := hlt c (by simp)
        have hpairs : ∀ x ∈ [(c.1, rps.getD 0 s45Zero), (c.2.1, rps.getD 1 s45Zero),
            (c.2.2.1, rps.getD 2 s45Zero), (c.2.2.2, rps.getD 3 s45Zero)],
            x.1 < 2 ^ 128 ∧ valid x.2 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hc.1, hrps 0⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hc.2.1, hrps 1⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨hc.2.2.1, hrps 2⟩
              · have : x = (c.2.2.2, rps.getD 3 s45Zero) := by simpa using hx
                subst this; exact ⟨hc.2.2.2, hrps 3⟩
        have hvg := (s1CombListOpt_sound hM hComb _ s45Zero g hpairs hM.1 hg).1
        rcases ih tl (fun x hx => hlt x (by simp [hx])) htl with ⟨hlen, hvtl⟩
        refine ⟨by simp [hlen], fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hvg
        · exact hvtl d hd'

def s1GetLinCol (linRows : List (Nat × Nat × Nat × Nat)) (j : Fin 4) : List Nat :=
  linRows.map fun c => match j with
    | ⟨0, _⟩ => c.1
    | ⟨1, _⟩ => c.2.1
    | ⟨2, _⟩ => c.2.2.1
    | ⟨3, _⟩ => c.2.2.2

def s1CheckBasisMatch (p : Nat) (gs rps : List Sieve45Div)
    (linRows : List (Nat × Nat × Nat × Nat)) : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all fun j =>
    let col := s1GetLinCol linRows j
    match s1CombListOpt p (List.zip col gs) s45Zero with
    | none => false
    | some lhs => sieve45DivEq lhs (rps.getD j.1 s45Zero)

lemma s1CheckBasisMatch_sound {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    {gs rps : List Sieve45Div} {linRows : List (Nat × Nat × Nat × Nat)}
    (hgs : ∀ d ∈ gs, valid d)
    (hlin_lt : ∀ c ∈ linRows,
      c.1 < 2 ^ 128 ∧ c.2.1 < 2 ^ 128 ∧ c.2.2.1 < 2 ^ 128 ∧ c.2.2.2 < 2 ^ 128)
    (hchk : s1CheckBasisMatch p gs rps linRows = true) :
    ∀ j : Fin 4, toJ (rps.getD j.1 s45Zero) =
      ((List.zip (s1GetLinCol linRows j) gs).map fun x => (x.1 : ℤ) • toJ x.2).sum := by
  intro j
  simp only [s1CheckBasisMatch, List.all_eq_true] at hchk
  have hj_mem : j ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases j <;> simp
  have hj_chk := hchk j hj_mem
  cases hcomb : s1CombListOpt p (List.zip (s1GetLinCol linRows j) gs) s45Zero with
  | none => rw [hcomb] at hj_chk; cases hj_chk
  | some lhs =>
    rw [hcomb] at hj_chk
    have heq := hComb.1 lhs (rps.getD j.1 s45Zero) hj_chk
    have hpairs : ∀ x ∈ List.zip (s1GetLinCol linRows j) gs, x.1 < 2 ^ 128 ∧ valid x.2 := by
      intro x hx
      rcases List.of_mem_zip hx with ⟨hx1, hx2⟩
      refine ⟨?_, hgs x.2 hx2⟩
      rcases List.mem_map.mp hx1 with ⟨c, hc, hce⟩
      have hcl := hlin_lt c hc
      fin_cases j <;> simp only at hce <;> rw [← hce] <;> omega
    have hsnd := s1CombListOpt_sound hM hComb _ s45Zero lhs hpairs hM.1 hcomb
    rw [← heq, hsnd.2, hM.2.1, zero_add]

def s1BuildExtChains (p : Nat) :
    List Sieve45Div → List (List Nat) → Option (List (List Sieve45Div))
  | [], [] => some []
  | g :: gs, ws :: wss =>
    match s1BuildChain p g s45Zero ws with
    | none => none
    | some ch =>
      match s1BuildExtChains p gs wss with
      | none => none
      | some tl => some (ch :: tl)
  | _, _ => none

lemma s1BuildExtChains_sound {p : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound) :
    ∀ (gs : List Sieve45Div) (wss : List (List Nat)) (chs : List (List Sieve45Div)),
      (∀ d ∈ gs, valid d) →
      s1BuildExtChains p gs wss = some chs →
      chs.length = gs.length ∧
      ∀ a < gs.length,
        (chs.getD a []).length = (wss.getD a []).length + 1 ∧
        ∀ i < (chs.getD a []).length,
          valid ((chs.getD a []).getD i s45Zero) ∧
          toJ ((chs.getD a []).getD i s45Zero) = (i : ℤ) • toJ (gs.getD a s45Zero) := by
  intro gs
  induction gs with
  | nil =>
    intro wss chs _ h
    cases wss with
    | nil =>
      simp only [s1BuildExtChains, Option.some.injEq] at h
      subst h; exact ⟨rfl, fun a ha => by simp at ha⟩
    | cons _ _ => simp [s1BuildExtChains] at h
  | cons g gs ih =>
    intro wss chs hgs h
    cases wss with
    | nil => simp [s1BuildExtChains] at h
    | cons ws wss' =>
      simp only [s1BuildExtChains] at h
      cases hch : s1BuildChain p g s45Zero ws with
      | none => rw [hch] at h; cases h
      | some ch =>
        rw [hch] at h
        cases htl : s1BuildExtChains p gs wss' with
        | none => rw [htl] at h; cases h
        | some tl =>
          rw [htl] at h
          injection h with hchs
          subst hchs
          have hch_snd := s1BuildChain_sound hM hComb (hgs g (by simp)) rfl hM.1 hM.2.1 hch
          rcases ih wss' tl (fun d hd => hgs d (by simp [hd])) htl with ⟨ih_len, ih_spec⟩
          refine ⟨by simp [ih_len], fun a ha => ?_⟩
          cases a with
          | zero =>
            simpa using hch_snd
          | succ a' =>
            have ha' : a' < gs.length := by simpa using ha
            simpa using ih_spec a' ha'

def s1StepFromLast (p B : Nat) (baby giant : List Sieve45Div)
    (cs ws : List Nat) (extChs : List (List Sieve45Div)) : Option Sieve45Div :=
  match cs.reverse, ws.reverse with
  | cLast :: csRev, wLast :: wsRev =>
    let g := giant.getD (cLast / B) s45Zero
    let b := baby.getD (cLast % B) s45Zero
    s1ForceDiv (s1StepAdd p g b wLast) fun dLast =>
    match sieve45DivCanonical p dLast with
    | false => none
    | true =>
      let rec foldExt :
          List Nat → List Nat → List (List Sieve45Div) → Sieve45Div → Option Sieve45Div
        | [], [], [], acc => some acc
        | c :: cs', w :: ws', ch :: chs', acc =>
          s1ForceDiv (s1StepAdd p (ch.getD c s45Zero) acc w) fun acc' =>
          match sieve45DivCanonical p acc' with
          | false => none
          | true => foldExt cs' ws' chs' acc'
        | _, _, _, _ => none
      foldExt csRev wsRev extChs.reverse dLast
  | _, _ => none

lemma s1StepFromLast_sound {p B : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    (hB_pos : 0 < B)
    {gs : List Sieve45Div} {baby giant : List Sieve45Div} {extChs : List (List Sieve45Div)}
    (hgs_ne : gs ≠ [])
    (hb_len : baby.length = B)
    (hb : ∀ i < baby.length, valid (baby.getD i s45Zero) ∧
      toJ (baby.getD i s45Zero) = (i : ℤ) • toJ (gs.getD (gs.length - 1) s45Zero))
    (hg : ∀ j < giant.length, valid (giant.getD j s45Zero) ∧
      toJ (giant.getD j s45Zero) = ((B * j : Nat) : ℤ) • toJ (gs.getD (gs.length - 1) s45Zero))
    (hext_len : extChs.length + 1 = gs.length)
    (hext : ∀ a < extChs.length, ∀ i < (extChs.getD a []).length,
      valid ((extChs.getD a []).getD i s45Zero) ∧
      toJ ((extChs.getD a []).getD i s45Zero) = (i : ℤ) • toJ (gs.getD a s45Zero))
    {cs ws : List Nat} {dc : Sieve45Div}
    (hcs_len : cs.length = gs.length) (hws_len : ws.length = gs.length)
    (hlast_g : cs.getD (cs.length - 1) 0 / B < giant.length)
    (hext_bounds : ∀ a < extChs.length, cs.getD a 0 < (extChs.getD a []).length)
    (h : s1StepFromLast p B baby giant cs ws extChs = some dc) :
    valid dc ∧ toJ dc = (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) cs gs).sum := by
  have hcs_ne : cs ≠ [] := by
    intro heq; rw [heq] at hcs_len
    exact hgs_ne (List.eq_nil_of_length_eq_zero (by simpa using hcs_len.symm))
  have hws_ne : ws ≠ [] := by
    intro heq; rw [heq] at hws_len
    exact hgs_ne (List.eq_nil_of_length_eq_zero (by simpa using hws_len.symm))
  -- Decompose cs = cs_init ++ [cLast], ws = ws_init ++ [wLast], gs = gs_init ++ [gLast]
  obtain ⟨cs_init, cLast, hcs_eq⟩ := List.eq_nil_or_concat cs |>.resolve_left hcs_ne
  obtain ⟨ws_init, wLast, hws_eq⟩ := List.eq_nil_or_concat ws |>.resolve_left hws_ne
  obtain ⟨gs_init, gLast, hgs_eq⟩ := List.eq_nil_or_concat gs |>.resolve_left hgs_ne
  simp only [List.concat_eq_append] at hcs_eq hws_eq hgs_eq
  have hlen_init : cs_init.length = gs_init.length := by
    have : cs_init.length + 1 = gs_init.length + 1 := by simpa [hcs_eq, hgs_eq] using hcs_len
    omega
  have hlen_winit : ws_init.length = gs_init.length := by
    have : ws_init.length + 1 = gs_init.length + 1 := by simpa [hws_eq, hgs_eq] using hws_len
    omega
  have hext_len' : extChs.length = gs_init.length := by
    have : extChs.length + 1 = gs_init.length + 1 := by simpa [hgs_eq] using hext_len
    omega
  have hcs_rev : cs.reverse = cLast :: cs_init.reverse := by simp [hcs_eq]
  have hws_rev : ws.reverse = wLast :: ws_init.reverse := by simp [hws_eq]
  simp only [s1StepFromLast, hcs_rev, hws_rev, s1ForceDiv_eq] at h
  have hcLast_eq : cs.getD (cs.length - 1) 0 = cLast := by
    simp [hcs_eq, List.getD_eq_getElem?_getD]
  have hgLast_eq : gs.getD (gs.length - 1) s45Zero = gLast := by
    simp [hgs_eq, List.getD_eq_getElem?_getD]
  have hgi : cLast / B < giant.length := by rw [← hcLast_eq]; exact hlast_g
  have hbi : cLast % B < baby.length := by rw [hb_len]; exact Nat.mod_lt _ hB_pos
  cases hcan_last : sieve45DivCanonical p (s1StepAdd p (giant.getD (cLast / B) s45Zero)
      (baby.getD (cLast % B) s45Zero) wLast) with
  | false => rw [hcan_last] at h; cases h
  | true =>
    rw [hcan_last] at h
    rcases hg (cLast / B) hgi with ⟨hvg, hjg⟩
    rcases hb (cLast % B) hbi with ⟨hvb, hjb⟩
    rcases s1StepAdd_sound hM hComb hvg hvb (hComb.2.1 p _ hcan_last) with ⟨hv_last, hj_last⟩
    have hj_last' : toJ (s1StepAdd p (giant.getD (cLast / B) s45Zero)
        (baby.getD (cLast % B) s45Zero) wLast) = (cLast : ℤ) • toJ gLast := by
      rw [hj_last, hjg, hjb, hgLast_eq, ← add_zsmul]
      have hcast : ((B * (cLast / B) : Nat) : ℤ) + ((cLast % B : Nat) : ℤ) = (cLast : ℤ) := by
        exact_mod_cast Nat.div_add_mod cLast B
      rw [hcast]
    -- Prove `foldExt` on reversed lists
    have hfold : ∀ (l_c l_w : List Nat) (l_ch : List (List Sieve45Div)) (l_g : List Sieve45Div)
        (acc res : Sieve45Div),
        l_c.length = l_g.length → l_w.length = l_g.length → l_ch.length = l_g.length →
        valid acc →
        (∀ a < l_g.length, ∀ i < (l_ch.getD a []).length,
          valid ((l_ch.getD a []).getD i s45Zero) ∧
          toJ ((l_ch.getD a []).getD i s45Zero) = (i : ℤ) • toJ (l_g.getD a s45Zero)) →
        (∀ a < l_g.length, l_c.getD a 0 < (l_ch.getD a []).length) →
        s1StepFromLast.foldExt p l_c.reverse l_w.reverse l_ch.reverse acc = some res →
        valid res ∧
          toJ res = (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) l_c l_g).sum + toJ acc := by
      intro l_c
      induction l_c using List.reverseRecOn with
      | nil =>
        intro l_w l_ch l_g acc res hlc hlw hlch hva _ _ hres
        have : l_g = [] := List.eq_nil_of_length_eq_zero (by simpa using hlc.symm)
        subst this
        have : l_w = [] := List.eq_nil_of_length_eq_zero (by simpa using hlw)
        subst this
        have : l_ch = [] := List.eq_nil_of_length_eq_zero (by simpa using hlch)
        subst this
        simp only [s1StepFromLast.foldExt, List.reverse_nil, Option.some.injEq] at hres
        subst hres
        exact ⟨hva, by simp⟩
      | append_singleton l_c' c ih =>
        intro l_w l_ch l_g acc res hlc hlw hlch hva hlch_spec hcb hres
        have hlg_ne : l_g ≠ [] := by intro heq; rw [heq] at hlc; simp at hlc
        have hlw_ne : l_w ≠ [] := by
          intro heq; rw [heq] at hlw; simp only [List.length_nil] at hlw
          exact hlg_ne (List.eq_nil_of_length_eq_zero hlw.symm)
        have hlch_ne : l_ch ≠ [] := by
          intro heq; rw [heq] at hlch; simp only [List.length_nil] at hlch
          exact hlg_ne (List.eq_nil_of_length_eq_zero hlch.symm)
        obtain ⟨l_w', w, hlw_eq⟩ := List.eq_nil_or_concat l_w |>.resolve_left hlw_ne
        obtain ⟨l_ch', ch, hlch_eq⟩ := List.eq_nil_or_concat l_ch |>.resolve_left hlch_ne
        obtain ⟨l_g', g, hlg_eq⟩ := List.eq_nil_or_concat l_g |>.resolve_left hlg_ne
        simp only [List.concat_eq_append] at hlw_eq hlch_eq hlg_eq
        subst hlw_eq hlch_eq hlg_eq
        have hlc' : l_c'.length = l_g'.length := by simp at hlc; omega
        have hlw' : l_w'.length = l_g'.length := by simp at hlw; omega
        have hlch' : l_ch'.length = l_g'.length := by simp at hlch; omega
        have hrev_c : (l_c' ++ [c]).reverse = c :: l_c'.reverse := by simp
        have hrev_w : (l_w' ++ [w]).reverse = w :: l_w'.reverse := by simp
        have hrev_ch : (l_ch' ++ [ch]).reverse = ch :: l_ch'.reverse := by simp
        rw [hrev_c, hrev_w, hrev_ch] at hres
        simp only [s1StepFromLast.foldExt, s1ForceDiv_eq] at hres
        have hcb_last : c < ch.length := by
          have := hcb l_g'.length (by simp)
          simpa [hlc', hlch', List.getD_eq_getElem?_getD] using this
        have hch_last := hlch_spec l_g'.length (by simp) c (by
          simpa [hlch', List.getD_eq_getElem?_getD] using hcb_last)
        have hch_last' : valid (ch.getD c s45Zero) ∧ toJ (ch.getD c s45Zero) = (c : ℤ) • toJ g := by
          simpa [hlch', List.getD_eq_getElem?_getD] using hch_last
        cases hc_acc : sieve45DivCanonical p (s1StepAdd p (ch.getD c s45Zero) acc w) with
        | false => rw [hc_acc] at hres; cases hres
        | true =>
          rw [hc_acc] at hres
          dsimp only at hres
          rcases s1StepAdd_sound hM hComb hch_last'.1 hva (hComb.2.1 p _ hc_acc) with ⟨hva', hja'⟩
          have hlch_spec' : ∀ a < l_g'.length, ∀ i < (l_ch'.getD a []).length,
              valid ((l_ch'.getD a []).getD i s45Zero) ∧
              toJ ((l_ch'.getD a []).getD i s45Zero) = (i : ℤ) • toJ (l_g'.getD a s45Zero) := by
            intro a ha i hi
            have ha_ch : a < l_ch'.length := by omega
            have hch_eq : (l_ch' ++ [ch]).getD a [] = l_ch'.getD a [] := by
              rw [list_getD_eq_getElem _ _ (by simp; omega), list_getD_eq_getElem l_ch' [] ha_ch,
                List.getElem_append_left ha_ch]
            have hg_eq : (l_g' ++ [g]).getD a s45Zero = l_g'.getD a s45Zero := by
              rw [list_getD_eq_getElem _ _ (by simp; omega),
                list_getD_eq_getElem l_g' s45Zero ha, List.getElem_append_left ha]
            have h := hlch_spec a (by simp; omega) i (by rw [hch_eq]; exact hi)
            rwa [hch_eq, hg_eq] at h
          have hcb' : ∀ a < l_g'.length, l_c'.getD a 0 < (l_ch'.getD a []).length := by
            intro a ha
            have ha_c : a < l_c'.length := by omega
            have ha_ch : a < l_ch'.length := by omega
            have hc_eq : (l_c' ++ [c]).getD a 0 = l_c'.getD a 0 := by
              rw [list_getD_eq_getElem _ _ (by simp; omega), list_getD_eq_getElem l_c' 0 ha_c,
                List.getElem_append_left ha_c]
            have hch_eq : (l_ch' ++ [ch]).getD a [] = l_ch'.getD a [] := by
              rw [list_getD_eq_getElem _ _ (by simp; omega), list_getD_eq_getElem l_ch' [] ha_ch,
                List.getElem_append_left ha_ch]
            have h := hcb a (by simp; omega)
            rwa [hc_eq, hch_eq] at h
          rcases ih l_w' l_ch' l_g' _ res hlc' hlw' hlch' hva' hlch_spec' hcb' hres with ⟨hvr, hjr⟩
          refine ⟨hvr, ?_⟩
          rw [hjr, hja', hch_last'.2]
          have hzw_app : (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g)
              (l_c' ++ [c]) (l_g' ++ [g])).sum =
              (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) l_c' l_g').sum +
              (c : ℤ) • toJ g := by
            rw [List.zipWith_append (by rw [hlc']), List.zipWith_cons_cons, List.zipWith_nil_left,
              List.sum_append, List.sum_cons, List.sum_nil, add_zero]
          rw [hzw_app]
          abel
    have hext' : ∀ a < gs_init.length, ∀ i < (extChs.getD a []).length,
        valid ((extChs.getD a []).getD i s45Zero) ∧
        toJ ((extChs.getD a []).getD i s45Zero) = (i : ℤ) • toJ (gs_init.getD a s45Zero) := by
      intro a ha i hi
      have h1 := hext a (by omega) i hi
      have hga : gs.getD a s45Zero = gs_init.getD a s45Zero := by
        rw [hgs_eq, list_getD_eq_getElem (gs_init ++ [gLast]) s45Zero (by simp; omega),
          list_getD_eq_getElem gs_init s45Zero ha]
        simp [ha]
      rwa [hga] at h1
    have hcb' : ∀ a < gs_init.length, cs_init.getD a 0 < (extChs.getD a []).length := by
      intro a ha
      have h1 := hext_bounds a (by omega)
      have hca : cs.getD a 0 = cs_init.getD a 0 := by
        rw [hcs_eq, list_getD_eq_getElem (cs_init ++ [cLast]) 0 (by simp; omega),
          list_getD_eq_getElem cs_init 0 (by omega)]
        simp [show a < cs_init.length by omega]
      rwa [hca] at h1
    rcases hfold cs_init ws_init extChs gs_init _ dc hlen_init hlen_winit hext_len'
      hv_last hext' hcb' h with ⟨hvr, hjr⟩
    refine ⟨hvr, ?_⟩
    rw [hjr, hj_last']
    have hzw_app : (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) (cs_init ++ [cLast])
        (gs_init ++ [gLast])).sum =
        (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) cs_init gs_init).sum +
        (cLast : ℤ) • toJ gLast := by
      rw [List.zipWith_append (by rw [hlen_init]), List.zipWith_cons_cons, List.zipWith_nil_left,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [hcs_eq, hgs_eq, hzw_app]

def s1BuildBstEntries (p B : Nat) (orders : List Nat) (mask : Nat)
    (baby giant : List Sieve45Div) (extChs : List (List Sieve45Div)) :
    List (List Nat × List Nat) → Option (List Nat)
  | [] => some []
  | (cs, ws) :: rest =>
    if cs.length == orders.length && ws.length == orders.length &&
       (List.zip cs orders).all (fun (c, s) => Nat.blt c s) &&
       Nat.testBit mask (s1EncodeCode cs orders) then
      match s1StepFromLast p B baby giant cs ws extChs with
      | none => none
      | some dc =>
        match s1BuildBstEntries p B orders mask baby giant extChs rest with
        | none => none
        | some tl => some (sieve45DivPack p dc :: tl)
    else none

lemma s1BuildBstEntries_sound {p B : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    (hB_pos : 0 < B)
    {orders : List Nat} {mask : Nat}
    {gs baby giant : List Sieve45Div} {extChs : List (List Sieve45Div)}
    (hgs_ne : gs ≠ []) (hgs_len : orders.length = gs.length)
    (hb_len : baby.length = B)
    (hb : ∀ i < baby.length, valid (baby.getD i s45Zero) ∧
      toJ (baby.getD i s45Zero) = (i : ℤ) • toJ (gs.getD (gs.length - 1) s45Zero))
    (hg : ∀ j < giant.length, valid (giant.getD j s45Zero) ∧
      toJ (giant.getD j s45Zero) = ((B * j : Nat) : ℤ) • toJ (gs.getD (gs.length - 1) s45Zero))
    (hext_len : extChs.length + 1 = gs.length)
    (hext : ∀ a < extChs.length, ∀ i < (extChs.getD a []).length,
      valid ((extChs.getD a []).getD i s45Zero) ∧
      toJ ((extChs.getD a []).getD i s45Zero) = (i : ℤ) • toJ (gs.getD a s45Zero))
    (hext_s : ∀ a < extChs.length, orders.getD a 1 ≤ (extChs.getD a []).length)
    : ∀ (entries : List (List Nat × List Nat)) (pks : List Nat),
      (∀ e ∈ entries, e.1.getD (e.1.length - 1) 0 / B < giant.length) →
      s1BuildBstEntries p B orders mask baby giant extChs entries = some pks →
      ∀ pk ∈ pks, ∃ cs : List Nat, cs.length = orders.length ∧
        (∀ i < orders.length, cs.getD i 0 < orders.getD i 1) ∧
        Nat.testBit mask (s1EncodeCode cs orders) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧
          toJ dc = (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) cs gs).sum ∧
          sieve45DivPack p dc = pk := by
  intro entries
  induction entries with
  | nil =>
    intro pks _ h pk hpk
    simp only [s1BuildBstEntries, Option.some.injEq] at h
    subst h; cases hpk
  | cons hd tl ih =>
    intro pks hglen h pk hpk
    rcases hd with ⟨cs, ws⟩
    simp only [s1BuildBstEntries] at h
    split_ifs at h with hcond
    cases hdc : s1StepFromLast p B baby giant cs ws extChs with
    | none => rw [hdc] at h; cases h
    | some dc =>
      rw [hdc] at h
      cases htl : s1BuildBstEntries p B orders mask baby giant extChs tl with
      | none => rw [htl] at h; cases h
      | some tl_pks =>
        rw [htl] at h
        injection h with hpks
        subst hpks
        rcases List.mem_cons.mp hpk with rfl | hpk'
        · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
          rcases hcond with ⟨⟨⟨hcs_len, hws_len⟩, hcs_lt_all⟩, hbit⟩
          have hcs_lt : ∀ i < orders.length, cs.getD i 0 < orders.getD i 1 := by
            intro i hi
            have hi_cs : i < cs.length := by omega
            have hmem : (cs[i], orders[i]) ∈ List.zip cs orders :=
              List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
            have := hcs_lt_all _ hmem
            simpa [List.getD_eq_getElem?_getD, hi, hi_cs] using Nat.blt_eq.mp this
          have hext_b : ∀ a < extChs.length, cs.getD a 0 < (extChs.getD a []).length := by
            intro a ha
            exact lt_of_lt_of_le (hcs_lt a (by omega)) (hext_s a ha)
          rcases s1StepFromLast_sound hM hComb hB_pos hgs_ne hb_len hb hg hext_len hext
            (hcs_len.trans hgs_len) (hws_len.trans hgs_len)
            (hglen (cs, ws) (by simp)) hext_b hdc with ⟨hvdc, hjdc⟩
          exact ⟨cs, hcs_len, hcs_lt, hbit, dc, hvdc, hjdc, rfl⟩
        · exact ih tl_pks (fun e he => hglen e (by simp [he])) htl pk hpk'

def s1CheckAllX (p r inv5 : Nat) (bst bstDgs : Sieve45NatBST) :
    Nat → List Nat → List Bool → Bool
  | _, [], _ => true
  | x, y :: ys, [] =>
    sieve45CheckM1One p r inv5 true bst x y && s1CheckAllX p r inv5 bst bstDgs (x + 1) ys []
  | x, y :: ys, want :: wants =>
    sieve45CheckM1One p r inv5 want (if want then bst else bstDgs) x y &&
      s1CheckAllX p r inv5 bst bstDgs (x + 1) ys wants

lemma s1CheckAllX_sound (p r inv5 : Nat) (bst bstDgs : Sieve45NatBST) :
    ∀ (x0 : Nat) (ys : List Nat) (wants : List Bool) (x : Nat),
      s1CheckAllX p r inv5 bst bstDgs x0 ys wants = true →
      x0 ≤ x → x < x0 + ys.length →
      ∃ y : Nat,
        let want := wants.getD (x - x0) true
        sieve45CheckM1One p r inv5 want (if want then bst else bstDgs) x y = true := by
  intro x0 ys
  induction ys generalizing x0 with
  | nil => intro _ _ _ hlo hlt; simp only [List.length_nil, Nat.add_zero] at hlt; omega
  | cons y ys ih =>
    intro wants x hchk hlo hhi
    by_cases heq : x = x0
    · subst heq
      cases wants with
      | nil =>
        simp only [s1CheckAllX, Bool.and_eq_true] at hchk
        exact ⟨y, by simpa using hchk.1⟩
      | cons w ws =>
        simp only [s1CheckAllX, Bool.and_eq_true] at hchk
        exact ⟨y, by simpa using hchk.1⟩
    · have hlo' : x0 + 1 ≤ x := by omega
      have hhi' : x < (x0 + 1) + ys.length := by simp only [List.length_cons] at hhi; omega
      cases wants with
      | nil =>
        simp only [s1CheckAllX, Bool.and_eq_true] at hchk
        simpa using ih (x0 + 1) [] x hchk.2 hlo' hhi'
      | cons w ws =>
        simp only [s1CheckAllX, Bool.and_eq_true] at hchk
        have hrec := ih (x0 + 1) ws x hchk.2 hlo' hhi'
        have hsub : x - x0 = (x - (x0 + 1)) + 1 := by omega
        simpa [hsub] using hrec

lemma s1CheckM1One_apply {p r inv5 : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    (hr : r < 2 ^ 128) (hinv : (5 * inv5) % p = 1)
    {want : Bool} {bst : Sieve45NatBST} {x y W : ZMod p}
    (hy : y ^ 2 = (curvePoly45 (ZMod p)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod p)).derivative.eval x ≠ 0)
    (hW : W ^ 2 = 4 * (5 : ZMod p)⁻¹ * y + 5)
    {y0 : Nat} (hm1 : sieve45CheckM1One p r inv5 want bst x.val y0 = true) :
    ∃ d : Sieve45Div, valid d ∧ toJ d = (r : ℕ) • j45Point x y hy hs ∧
      sieve45BSTMem bst (sieve45DivPack p d) = want := by
  have htree : sieve45CheckM1Tree p r inv5 want bst x.val [(false, y0)] = true := by
    simp [sieve45CheckM1Tree, hm1]
  have hlen : sieve45YTreeLen [(false, y0)] = 1 := rfl
  exact hComb.2.2.2.2.2.2.2.2.2 p r inv5 h2 valid toJ hM hr hinv want bst x.val [(false, y0)]
    htree x y W hy hs (le_refl _) (by rw [hlen]; omega) hW

/-- Build all coset full chains for P2 mode: given `prefixes` (matching `∏_{i<r-1} [0, s_i)`),
builds `s1BuildChain p gLast start ws` and checks `dgs.length = sLast`. -/
def s1BuildAllFullChains (p sLast : Nat) (gLast : Sieve45Div) (gsInit : List Sieve45Div) :
    List (List Nat × List Nat) → Option (List (List Nat × List Sieve45Div))
  | [] => some []
  | (pfx, ws) :: rest =>
    match s1CombListOpt p (List.zip pfx gsInit) s45Zero with
    | none => none
    | some start =>
      match s1BuildChain p gLast start ws with
      | none => none
      | some dgs =>
        if Nat.beq dgs.length sLast then
          match s1BuildAllFullChains p sLast gLast gsInit rest with
          | none => none
          | some tl => some ((pfx, dgs) :: tl)
        else none

lemma s1BuildAllFullChains_sound {p sLast : Nat} [Fact p.Prime] [Fact ((5 : ZMod p) ≠ 0)]
    {h2 : (2 : ZMod p) ≠ 0} {valid : Sieve45Div → Prop} {toJ : Sieve45Div → J45 (ZMod p)}
    (hM : Sieve45ArithModel p h2 valid toJ) (hComb : Sieve45CombSound)
    {gLast : Sieve45Div} {gsInit : List Sieve45Div}
    (hvgLast : valid gLast) (hgsInit : ∀ d ∈ gsInit, valid d) :
    ∀ (chains : List (List Nat × List Nat)) (built : List (List Nat × List Sieve45Div)),
      (∀ ch ∈ chains, ch.1.length = gsInit.length ∧ ∀ c ∈ ch.1, c < 2 ^ 128) →
      s1BuildAllFullChains p sLast gLast gsInit chains = some built →
      built.map Prod.fst = chains.map Prod.fst ∧
      ∀ b ∈ built, b.2.length = sLast ∧
        ∀ k < sLast, valid (b.2.getD k s45Zero) ∧
          toJ (b.2.getD k s45Zero) =
            (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) b.1 gsInit).sum +
            (k : ℤ) • toJ gLast := by
  intro chains
  induction chains with
  | nil =>
    intro built _ h
    simp only [s1BuildAllFullChains, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hb => by cases hb⟩
  | cons hd tl ih =>
    intro built hchs h
    rcases hd with ⟨pfx, ws⟩
    simp only [s1BuildAllFullChains] at h
    cases hst : s1CombListOpt p (List.zip pfx gsInit) s45Zero with
    | none => rw [hst] at h; cases h
    | some start =>
      rw [hst] at h
      dsimp only at h
      cases hch : s1BuildChain p gLast start ws with
      | none => rw [hch] at h; cases h
      | some dgs =>
        rw [hch] at h
        dsimp only at h
        split_ifs at h with hlen
        cases htl : s1BuildAllFullChains p sLast gLast gsInit tl with
        | none => rw [htl] at h; cases h
        | some built_tl =>
          rw [htl] at h
          injection h with hbuilt
          subst hbuilt
          have hhd := hchs (pfx, ws) (by simp)
          have hpairs : ∀ x ∈ List.zip pfx gsInit, x.1 < 2 ^ 128 ∧ valid x.2 := by
            intro x hx
            rcases List.of_mem_zip hx with ⟨hx1, hx2⟩
            exact ⟨hhd.2 x.1 hx1, hgsInit x.2 hx2⟩
          rcases s1CombListOpt_sound hM hComb _ s45Zero start hpairs hM.1 hst with ⟨hvst, hjst⟩
          have hzw_eq : (List.map (fun x => (x.1 : ℤ) • toJ x.2) (List.zip pfx gsInit)).sum =
              (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) pfx gsInit).sum := by
            have hz : ∀ (l1 : List Nat) (l2 : List Sieve45Div),
                (List.map (fun x => (x.1 : ℤ) • toJ x.2) (List.zip l1 l2)).sum =
                (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) l1 l2).sum := by
              intro l1
              induction l1 with
              | nil => intro l2; simp
              | cons a l1' ihl =>
                intro l2
                cases l2 with
                | nil => simp
                | cons b l2' =>
                  simp only [List.zip_cons_cons, List.map_cons, List.sum_cons,
                    List.zipWith_cons_cons]
                  rw [ihl l2']
            exact hz pfx gsInit
          rw [hM.2.1, zero_add, hzw_eq] at hjst
          rcases s1BuildChain_sound hM hComb hvgLast rfl hvst hjst hch with ⟨_, hchain_spec⟩
          have hdgs_len : dgs.length = sLast := Nat.beq_eq.mp hlen
          rcases ih built_tl (fun ch hchm => hchs ch (by simp [hchm])) htl with ⟨ih_fst, ih_spec⟩
          refine ⟨by simp [ih_fst], fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨hdgs_len, fun k hk => hchain_spec k (by rw [hdgs_len]; exact hk)⟩
          · exact ih_spec b hb'

def s1AllTuples : List Nat → List (List Nat)
  | [] => [[]]
  | s :: ss =>
    let rest := s1AllTuples ss
    (List.range s).flatMap fun c => rest.map (c :: ·)

lemma s1AllTuples_mem : ∀ (ss cs : List Nat),
    cs.length = ss.length → (∀ i < ss.length, cs.getD i 0 < ss.getD i 1) →
    cs ∈ s1AllTuples ss := by
  intro ss
  induction ss with
  | nil =>
    intro cs hlen _
    have : cs = [] := List.eq_nil_of_length_eq_zero hlen
    subst this; simp [s1AllTuples]
  | cons s ss ih =>
    intro cs hlen hlt
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      have hc : c < s := by simpa using hlt 0 (by simp)
      have hcs' : cs' ∈ s1AllTuples ss := ih cs' (by simpa using hlen)
        (fun i hi => by simpa using hlt (i + 1) (by simpa using hi))
      simp only [s1AllTuples, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨c, hc, cs', hcs', rfl⟩

/-- Parameterized Stage 1 certificate checker sharing all setup checks. -/
def s1CheckWith (c : S1PrimeCert)
    (kNonP2 : List Nat → List Nat → Bool)
    (kP2 : List Nat → List Nat → List Nat → List Bool → Bool) : Bool :=
  s1IsGoodPrime c.p &&
  Nat.beq ((5 * c.inv5) % c.p) 1 &&
  Nat.blt c.r (2 ^ 128) &&
  Nat.blt 0 c.B &&
  Nat.blt 0 c.orders.length &&
  Nat.beq c.gLins.length c.orders.length &&
  Nat.beq c.linRows.length c.orders.length &&
  Nat.beq (c.extWs.length + 1) c.orders.length &&
  c.orders.all (fun s => Nat.blt 0 s && Nat.blt s (2 ^ 128)) &&
  c.gLins.all (fun g => Nat.blt g.1 (2 ^ 128) && Nat.blt g.2.1 (2 ^ 128) &&
    Nat.blt g.2.2.1 (2 ^ 128) && Nat.blt g.2.2.2 (2 ^ 128)) &&
  c.linRows.all (fun g => Nat.blt g.1 (2 ^ 128) && Nat.blt g.2.1 (2 ^ 128) &&
    Nat.blt g.2.2.1 (2 ^ 128) && Nat.blt g.2.2.2 (2 ^ 128)) &&
  match s1BuildRP c.p c.r with
  | none => false
  | some rps =>
    match s1BuildGens c.p rps c.gLins with
    | none => false
    | some gs =>
      (List.zip c.orders gs).all (fun (s, g) =>
        sieve45DivCanonical c.p g && sieve45DivEq (sieve45Nsmul c.p s g) s45Zero) &&
      s1CheckBasisMatch c.p gs rps c.linRows &&
      s1CheckQTorsions c.p c.orders gs &&
      let gLast := gs.getD (gs.length - 1) s45Zero
      let sLast := c.orders.getD (c.orders.length - 1) 1
      match s1BuildChain c.p gLast s45Zero c.babyWs with
      | none => false
      | some baby =>
        Nat.beq baby.length c.B &&
        let stepB := s1StepAdd c.p (baby.getD (c.B - 1) s45Zero) gLast c.stepBW
        sieve45DivCanonical c.p stepB &&
        match s1BuildChain c.p stepB s45Zero c.giantWs with
        | none => false
        | some giant =>
          match s1BuildExtChains c.p gs.dropLast c.extWs with
          | none => false
          | some extChs =>
            (List.zip extChs c.orders.dropLast).all (fun (ch, s) => Nat.ble s ch.length) &&
            let entries := s1UnpackBst c.orders.length c.nBst c.bstChunks
            (entries.all fun (cs, _) =>
              Nat.blt (cs.getD (cs.length - 1) 0 / c.B) giant.length) &&
            match s1BuildBstEntries c.p c.B c.orders c.mask baby giant extChs entries with
            | none => false
            | some pks =>
              let ys := s1Unpack12 c.p c.ysChunks
              Nat.beq ys.length c.p &&
              if c.isP2 then
                let wants := (s1UnpackBits c.wantChunks).take c.p
                Nat.beq wants.length c.p &&
                (c.fullChains.map Prod.fst == s1AllTuples c.orders.dropLast) &&
                match s1BuildAllFullChains c.p sLast gLast gs.dropLast c.fullChains with
                | none => false
                | some built =>
                  let dgsPks := built.flatMap fun b => b.2.map (sieve45DivPack c.p)
                  kP2 pks dgsPks ys wants
              else
                kNonP2 pks ys

/-- Main unified Stage 1 certificate checker. -/
def s1CheckCert (c : S1PrimeCert) : Bool :=
  s1CheckWith c
    (fun pks ys => s1CheckAllX c.p c.r c.inv5 (s1BuildBST (s1Sort pks)) .nil 0 ys [])
    (fun pks dgsPks ys wants =>
      let bst := s1BuildBST (s1Sort pks)
      let bstDgs := s1BuildBST (s1Sort dgsPks)
      dgsPks.all (sieve45BSTMem bstDgs) && s1CheckAllX c.p c.r c.inv5 bst bstDgs 0 ys wants)

/-- Setup-only checker for sliced heavy primes: verifies lattice/BST/coset certificates against
pre-sorted packed `pksChunks` and `dgsChunks`. -/
def s1CheckCertSetup (c : S1PrimeCert) (pksChunks dgsChunks : List Nat) (nDgs : Nat) : Bool :=
  s1CheckWith c
    (fun pks _ => s1Unpack48 c.nBst pksChunks == s1Sort pks)
    (fun pks dgsPks _ _ =>
      let dgsSorted := s1Unpack48 nDgs dgsChunks
      (s1Unpack48 c.nBst pksChunks == s1Sort pks) &&
      (dgsSorted == s1Sort dgsPks) &&
      dgsPks.all (sieve45BSTMem (s1BuildBST dgsSorted)))

/-- Single `x`-range slice checker for heavy primes using pre-packed `pksChunks`/`dgsChunks`. -/
def s1CheckXSlice (c : S1PrimeCert) (pksChunks dgsChunks : List Nat)
    (nDgs x0 len : Nat) : Bool :=
  let bst := s1BuildBST (s1Unpack48 c.nBst pksChunks)
  let bstDgs := if c.isP2 then s1BuildBST (s1Unpack48 nDgs dgsChunks) else .nil
  let ys := ((s1Unpack12 c.p c.ysChunks).drop x0).take len
  let wants :=
    if c.isP2 then (((s1UnpackBits c.wantChunks).take c.p).drop x0).take len else []
  Nat.beq ys.length len &&
  (!c.isP2 || Nat.beq wants.length len) &&
  s1CheckAllX c.p c.r c.inv5 bst bstDgs x0 ys wants

lemma s1CheckXSlice_sound (c : S1PrimeCert) (pksChunks dgsChunks : List Nat)
    (nDgs x0 len : Nat) (hslice : s1CheckXSlice c pksChunks dgsChunks nDgs x0 len = true) :
    ∀ x, x0 ≤ x → x < x0 + len →
      ∃ y : Nat,
        let want := if c.isP2 then ((s1UnpackBits c.wantChunks).take c.p).getD x true else true
        let bst := s1BuildBST (s1Unpack48 c.nBst pksChunks)
        let bstDgs := if c.isP2 then s1BuildBST (s1Unpack48 nDgs dgsChunks) else .nil
        sieve45CheckM1One c.p c.r c.inv5 want (if want then bst else bstDgs) x y = true := by
  simp only [s1CheckXSlice, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hslice
  rcases hslice with ⟨⟨hys_len_b, hwn_b⟩, hm1⟩
  have hys_len : (((s1Unpack12 c.p c.ysChunks).drop x0).take len).length = len :=
    Nat.beq_eq.mp hys_len_b
  intro x hx0 hx1
  cases hp2 : c.isP2 with
  | false =>
    rw [hp2] at hm1
    simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
    exact s1CheckAllX_sound c.p c.r c.inv5 _ .nil x0 _ [] x hm1 hx0
      (by rw [hys_len]; exact hx1)
  | true =>
    rw [hp2] at hwn_b hm1
    simp only [↓reduceIte] at hwn_b hm1 ⊢
    rcases hwn_b with hfalse | hw_len_b
    · cases hfalse
    · have hw_len : ((((s1UnpackBits c.wantChunks).take c.p).drop x0).take len).length = len :=
        Nat.beq_eq.mp hw_len_b
      rcases s1CheckAllX_sound c.p c.r c.inv5 _ _ x0 _ _ x hm1 hx0
          (by rw [hys_len]; exact hx1) with ⟨y0, hy0⟩
      refine ⟨y0, ?_⟩
      set wfull := (s1UnpackBits c.wantChunks).take c.p
      have hi_lt : x - x0 < ((wfull.drop x0).take len).length := by rw [hw_len]; omega
      rw [List.length_take, List.length_drop] at hw_len
      have hx_lt : x < wfull.length := by omega
      have hsum : x0 + (x - x0) = x := by omega
      have hw_eq : ((wfull.drop x0).take len).getD (x - x0) true = wfull.getD x true := by
        rw [list_getD_eq_getElem _ true hi_lt, list_getD_eq_getElem wfull true hx_lt,
          List.getElem_take, List.getElem_drop]
        simp only [hsum]
      dsimp only at hy0 ⊢
      rw [← hw_eq]
      exact hy0

lemma s1_evalCodeZ_eq_encode {linRows : List (Nat × Nat × Nat × Nat)} {orders : List Nat}
    {m : Fin 4 → ℤ} {us : List Nat}
    (hlen : linRows.length = orders.length)
    (hpos : ∀ s ∈ orders, 0 < s)
    (hus : us = List.zipWith (fun row (s : Nat) => (s1EvalLin4 row m % (s : ℤ)).toNat)
      linRows orders) :
    (s1EvalCodeZ linRows orders m).toNat = s1EncodeCode us orders ∧
    s1EvalCodeZ linRows orders m = (s1EncodeCode us orders : ℤ) := by
  have hgen : ∀ (accN : Nat) (l1 : List (Nat × Nat × Nat × Nat)) (l2 : List Nat),
      l1.length = l2.length → (∀ s ∈ l2, 0 < s) →
      (List.zip l1 l2).foldl
        (fun acc (row, (s : Nat)) => acc * (s : ℤ) + (s1EvalLin4 row m % (s : ℤ)))
        (Int.ofNat accN) =
      Int.ofNat ((List.zip
        (List.zipWith (fun row (s : Nat) => (s1EvalLin4 row m % (s : ℤ)).toNat) l1 l2) l2).foldl
        (fun acc (c, s) => acc * s + c) accN) := by
    intro accN l1
    induction l1 generalizing accN with
    | nil => intro l2 _; simp
    | cons r1 l1' ih =>
      intro l2 h12 hl2
      cases l2 with
      | nil => cases h12
      | cons s l2' =>
        simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.foldl_cons]
        have hs_pos : 0 < s := hl2 s (by simp)
        have hnn : 0 ≤ s1EvalLin4 r1 m % (s : ℤ) := Int.emod_nonneg _ (by omega)
        have hca : (s1EvalLin4 r1 m % (s : ℤ)) = Int.ofNat (s1EvalLin4 r1 m % (s : ℤ)).toNat :=
          (Int.toNat_of_nonneg hnn).symm
        have hacc' : Int.ofNat accN * (s : ℤ) + s1EvalLin4 r1 m % (s : ℤ) =
            Int.ofNat (accN * s + (s1EvalLin4 r1 m % (s : ℤ)).toNat) := by
          nth_rw 1 [hca]; simp [Int.ofNat_eq_natCast]
        rw [hacc']
        exact ih (accN * s + (s1EvalLin4 r1 m % (s : ℤ)).toNat) l2'
          (by simpa using h12) (fun x hx => hl2 x (by simp [hx]))
  have h0 := hgen 0 linRows orders hlen hpos
  simp only [Int.ofNat_eq_natCast, Nat.cast_zero] at h0
  have heq : s1EvalCodeZ linRows orders m = (s1EncodeCode us orders : ℤ) := by
    simpa [s1EvalCodeZ, s1EncodeCode, hus] using h0
  refine ⟨?_, heq⟩
  rw [heq]
  exact Int.toNat_natCast _

/-- Unified parameterized soundness theorem for `s1CheckWith`. -/
theorem s1CheckWith_sound (c : S1PrimeCert)
    (kNonP2 : List Nat → List Nat → Bool)
    (kP2 : List Nat → List Nat → List Nat → List Bool → Bool)
    (hchk : s1CheckWith c kNonP2 kP2 = true)
    (hK_nonP2 : ∀ (pks ys : List Nat), c.isP2 = false →
      kNonP2 pks ys = true → ys.length = c.p →
      ∀ x < c.p, ∃ y, sieve45CheckM1One c.p c.r c.inv5 true (s1BuildBST (s1Sort pks)) x y = true)
    (hK_P2 : ∀ (pks dgsPks ys : List Nat) (wants : List Bool), c.isP2 = true →
      wants = (s1UnpackBits c.wantChunks).take c.p →
      kP2 pks dgsPks ys wants = true → ys.length = c.p → wants.length = c.p →
      dgsPks.all (sieve45BSTMem (s1BuildBST (s1Sort dgsPks))) = true ∧
      ∀ x < c.p, ∃ y,
        let w := wants.getD x true
        sieve45CheckM1One c.p c.r c.inv5 w
          (if w then s1BuildBST (s1Sort pks) else s1BuildBST (s1Sort dgsPks)) x y = true)
    (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit c.mask (s1EvalCodeZ c.linRows c.orders m).toNat = true := by
  simp only [s1CheckWith, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgp_b, hinv_b⟩, hr_b⟩, hB_b⟩, hord_ne_b⟩, hglin_len_b⟩,
    hlin_len_b⟩, hext_len_b⟩, hord_all_b⟩, hglin_all_b⟩, hlin_all_b⟩, hrest⟩
  have hgp_c : Sieve45GoodPrime c.p := s1IsGoodPrime_sound hgp_b
  have hinv_c : (5 * c.inv5) % c.p = 1 := Nat.beq_eq.mp hinv_b
  have hr_c : c.r < 2 ^ 128 := Nat.blt_eq.mp hr_b
  have hB_pos : 0 < c.B := Nat.blt_eq.mp hB_b
  have hord_ne : 0 < c.orders.length := Nat.blt_eq.mp hord_ne_b
  have hglin_len : c.gLins.length = c.orders.length := Nat.beq_eq.mp hglin_len_b
  have hlin_len : c.linRows.length = c.orders.length := Nat.beq_eq.mp hlin_len_b
  have hext_len : c.extWs.length + 1 = c.orders.length := Nat.beq_eq.mp hext_len_b
  simp only [List.all_eq_true, Bool.and_eq_true] at hord_all_b hglin_all_b hlin_all_b
  have hord_pos : ∀ s ∈ c.orders, 0 < s := fun s hs => Nat.blt_eq.mp (hord_all_b s hs).1
  have hord_lt : ∀ s ∈ c.orders, s < 2 ^ 128 := fun s hs => Nat.blt_eq.mp (hord_all_b s hs).2
  have hglin_lt : ∀ g ∈ c.gLins,
      g.1 < 2 ^ 128 ∧ g.2.1 < 2 ^ 128 ∧ g.2.2.1 < 2 ^ 128 ∧ g.2.2.2 < 2 ^ 128 := by
    intro g hg; rcases hglin_all_b g hg with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨Nat.blt_eq.mp h1, Nat.blt_eq.mp h2, Nat.blt_eq.mp h3, Nat.blt_eq.mp h4⟩
  have hlin_lt : ∀ g ∈ c.linRows,
      g.1 < 2 ^ 128 ∧ g.2.1 < 2 ^ 128 ∧ g.2.2.1 < 2 ^ 128 ∧ g.2.2.2 < 2 ^ 128 := by
    intro g hg; rcases hlin_all_b g hg with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨Nat.blt_eq.mp h1, Nat.blt_eq.mp h2, Nat.blt_eq.mp h3, Nat.blt_eq.mp h4⟩
  have : Fact c.p.Prime := ⟨hgp_c.1⟩
  have h5 : (5 : ZMod c.p) ≠ 0 := s1_zmod_ne_zero_of_prime (by norm_num) hgp_c.2.2.1
  have : Fact ((5 : ZMod c.p) ≠ 0) := ⟨h5⟩
  have h2 : (2 : ZMod c.p) ≠ 0 := s1_zmod_ne_zero_of_prime (by norm_num) hgp_c.2.1
  rcases hgp c.p hgp_c h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  rcases hArith c.p hgp_c h2 with ⟨valid, toJ, hM⟩
  cases hrp : s1BuildRP c.p c.r with
  | none => rw [hrp] at hrest; cases hrest
  | some rps =>
    rw [hrp] at hrest
    dsimp only at hrest
    rcases s1BuildRP_sound hM hComb hr_c hrp with ⟨hrps_len, hrps_spec⟩
    cases hgs_eq : s1BuildGens c.p rps c.gLins with
    | none => rw [hgs_eq] at hrest; cases hrest
    | some gs =>
      rw [hgs_eq] at hrest
      dsimp only at hrest
      rcases s1BuildGens_sound hM hComb (fun j => (hrps_spec j).1) c.gLins gs hglin_lt hgs_eq with
        ⟨hgs_glin_len, hgs_val⟩
      have hgs_len : c.orders.length = gs.length := by omega
      have hgs_ne : gs ≠ [] := by
        intro heq; rw [heq] at hgs_len; simp only [List.length_nil] at hgs_len; omega
      simp only [Bool.and_eq_true] at hrest
      rcases hrest with ⟨⟨⟨hord_zero_b, hbasis_b⟩, hqtor_b⟩, hrest2⟩
      simp only [List.all_eq_true, Bool.and_eq_true] at hord_zero_b
      have hgs_spec : ∀ i < c.orders.length, valid (gs.getD i s45Zero) ∧
          (c.orders.getD i 1 : ℤ) • toJ (gs.getD i s45Zero) = 0 := by
        intro i hi
        have hi_gs : i < gs.length := by omega
        have hmem_zip : (c.orders[i], gs[i]) ∈ List.zip c.orders gs :=
          List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
        have hchk_i := hord_zero_b _ hmem_zip
        have hv_i : valid (gs.getD i s45Zero) := hgs_val _ (list_getD_mem gs i s45Zero hi_gs)
        have hv_i' : valid gs[i] := by
          rw [← list_getD_eq_getElem gs s45Zero hi_gs]; exact hv_i
        have hord_i_lt : c.orders[i] < 2 ^ 128 := hord_lt _ (List.getElem_mem hi)
        have hne_i : sieve45Nsmul c.p c.orders[i] gs[i] ≠ s45Invalid := by
          have heq := hComb.1 _ _ hchk_i.2
          rw [heq]; exact hM.2.2.2.2.2.2.1 _ hM.1 |> fun hcan => hComb.2.1 c.p _ hcan
        have hns := hComb.2.2.1 c.p h2 valid toJ hM c.orders[i] hord_i_lt gs[i] hv_i' hne_i
        have hheq := hComb.1 _ _ hchk_i.2
        have hj0 : toJ (sieve45Nsmul c.p c.orders[i] gs[i]) = 0 := by
          rw [hheq, hM.2.1]
        rw [hns.2, ← natCast_zsmul] at hj0
        rw [list_getD_eq_getElem c.orders 1 hi, list_getD_eq_getElem gs s45Zero hi_gs]
        exact ⟨hv_i', hj0⟩
      have hbasis_match := s1CheckBasisMatch_sound hM hComb hgs_val hlin_lt hbasis_b
      -- Prove `(c.r : ℕ) • j45Point x y hy hs = ∑ (us[a] : ℤ) • toJ gs[a]`
      let us := List.zipWith (fun row (s : Nat) => (s1EvalLin4 row m % (s : ℤ)).toNat)
        c.linRows c.orders
      have hus_len : us.length = c.orders.length := by simp [us, hlin_len]
      have hus_lt : ∀ i < c.orders.length, us.getD i 0 < c.orders.getD i 1 := by
        intro i hi
        have hs_pos : 0 < c.orders.getD i 1 := hord_pos _ (list_getD_mem c.orders i 1 hi)
        have hnn : 0 ≤ s1EvalLin4 (c.linRows.getD i (0, 0, 0, 0)) m % (c.orders.getD i 1 : ℤ) :=
          Int.emod_nonneg _ (by omega)
        have hlt : s1EvalLin4 (c.linRows.getD i (0, 0, 0, 0)) m % (c.orders.getD i 1 : ℤ) <
            (c.orders.getD i 1 : ℤ) := Int.emod_lt_of_pos _ (by omega)
        have hget : us.getD i 0 =
            (s1EvalLin4 (c.linRows.getD i (0, 0, 0, 0)) m % (c.orders.getD i 1 : ℤ)).toNat := by
          rw [list_getD_eq_getElem us 0 (by omega)]
          simp only [us, List.getElem_zipWith]
          rw [list_getD_eq_getElem c.linRows (0, 0, 0, 0) (by omega),
            list_getD_eq_getElem c.orders 1 hi]
        rw [hget]; omega
      have hphi_m : (c.r : ℕ) • j45Point x y hy hs =
          (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) us gs).sum := by
        have h1 : (c.r : ℕ) • j45Point x y hy hs =
            m 0 • toJ (rps.getD 0 s45Zero) + m 1 • toJ (rps.getD 1 s45Zero) +
            m 2 • toJ (rps.getD 2 s45Zero) + m 3 • toJ (rps.getD 3 s45Zero) := by
          rw [hpt, ← natCast_zsmul]
          have hj0 := (hrps_spec 0).2; have hj1 := (hrps_spec 1).2
          have hj2 := (hrps_spec 2).2; have hj3 := (hrps_spec 3).2
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hj0 hj1 hj2
          have hj3' : toJ (rps.getD 3 s45Zero) = (c.r : ℤ) • sieve45BasisModP c.p h2 3 := hj3
          rw [hj0, hj1, hj2, hj3']
          simp only [smul_add, smul_comm (c.r : ℤ), natCast_zsmul]
        have hb0 := hbasis_match 0; have hb1 := hbasis_match 1
        have hb2 := hbasis_match 2; have hb3 := hbasis_match 3
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hb0 hb1 hb2
        have hb3' : toJ (rps.getD 3 s45Zero) =
            ((List.zip (s1GetLinCol c.linRows 3) gs).map fun x => (x.1 : ℤ) • toJ x.2).sum := hb3
        rw [h1, hb0, hb1, hb2, hb3']
        -- Now prove `∑_{j=0..3} m j • (∑_a C[a][j] • g_a) = ∑_a ((s1EvalLin4 row_a m) • g_a)`
        have hcol_sum : ∀ (l_r : List (Nat × Nat × Nat × Nat)) (l_g : List Sieve45Div),
            l_r.length = l_g.length →
            m 0 • (List.map (fun x => (x.1 : ℤ) • toJ x.2) (List.zip (s1GetLinCol l_r 0) l_g)).sum +
            m 1 • (List.map (fun x => (x.1 : ℤ) • toJ x.2) (List.zip (s1GetLinCol l_r 1) l_g)).sum +
            m 2 • (List.map (fun x => (x.1 : ℤ) • toJ x.2) (List.zip (s1GetLinCol l_r 2) l_g)).sum +
            m 3 • (List.map (fun x => (x.1 : ℤ) • toJ x.2) (List.zip (s1GetLinCol l_r 3) l_g)).sum =
            (List.zipWith (fun row g => s1EvalLin4 row m • toJ g) l_r l_g).sum := by
          intro l_r
          induction l_r with
          | nil => intro l_g hl; cases l_g <;> simp at hl ⊢
          | cons r0 lr' ih =>
            intro l_g hl
            cases l_g with
            | nil => simp at hl
            | cons g0 lg' =>
              have hc0 : s1GetLinCol (r0 :: lr') 0 = r0.1 :: s1GetLinCol lr' 0 := rfl
              have hc1 : s1GetLinCol (r0 :: lr') 1 = r0.2.1 :: s1GetLinCol lr' 1 := rfl
              have hc2 : s1GetLinCol (r0 :: lr') 2 = r0.2.2.1 :: s1GetLinCol lr' 2 := rfl
              have hc3 : s1GetLinCol (r0 :: lr') 3 = r0.2.2.2 :: s1GetLinCol lr' 3 := rfl
              simp only [hc0, hc1, hc2, hc3, List.map_cons, List.zip_cons_cons, List.sum_cons,
                List.zipWith_cons_cons, smul_add]
              have hih := ih lg' (by simpa using hl)
              have hrow : m 0 • ((r0.1 : ℤ) • toJ g0) + m 1 • ((r0.2.1 : ℤ) • toJ g0) +
                  m 2 • ((r0.2.2.1 : ℤ) • toJ g0) + m 3 • ((r0.2.2.2 : ℤ) • toJ g0) =
                  s1EvalLin4 r0 m • toJ g0 := by
                simp only [s1EvalLin4, add_zsmul, ← mul_zsmul]
                ring_nf
              rw [← hih, ← hrow]
              abel
        have hcol_eq := hcol_sum c.linRows gs (by omega)
        rw [hcol_eq]
        -- Reduce each term using `s_a • g_a = 0`
        have hmod_sum :
            ∀ (l_r : List (Nat × Nat × Nat × Nat)) (l_o : List Nat) (l_g : List Sieve45Div),
            l_r.length = l_o.length → l_o.length = l_g.length →
            (∀ i < l_o.length, 0 < l_o.getD i 1) →
            (∀ i < l_o.length, (l_o.getD i 1 : ℤ) • toJ (l_g.getD i s45Zero) = 0) →
            (List.zipWith (fun row g => s1EvalLin4 row m • toJ g) l_r l_g).sum =
            (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g)
              (List.zipWith (fun row (s : Nat) => (s1EvalLin4 row m % (s : ℤ)).toNat)
                l_r l_o) l_g).sum := by
          intro l_r
          induction l_r with
          | nil =>
            intro l_o l_g h1 h2 _ _
            cases l_o <;> cases l_g <;> simp at h1 h2 ⊢
          | cons r0 lr' ih =>
            intro l_o l_g h1 h2 hpos hord
            cases l_o with
            | nil => cases h1
            | cons s0 lo' =>
              cases l_g with
              | nil => cases h2
              | cons g0 lg' =>
                simp only [List.zipWith_cons_cons, List.sum_cons]
                have hpos0 : 0 < s0 := hpos 0 (by simp)
                have hord0 : (s0 : ℤ) • toJ g0 = 0 := hord 0 (by simp)
                have hterm := s1_zsmul_mod_eq hpos0 hord0 (s1EvalLin4 r0 m)
                rw [← hterm, ih lo' lg' (by simpa using h1) (by simpa using h2)
                  (fun i hi => by simpa using hpos (i + 1) (by simpa using hi))
                  (fun i hi => by simpa using hord (i + 1) (by simpa using hi))]
        exact hmod_sum c.linRows c.orders gs hlin_len hgs_len
          (fun i hi => hord_pos _ (list_getD_mem c.orders i 1 hi))
          (fun i hi => (hgs_spec i hi).2)
      -- Now unpack baby, giant, ext, bst, ys, and finish both P2 and non-P2 cases!
      set gLast := gs.getD (gs.length - 1) s45Zero
      set sLast := c.orders.getD (c.orders.length - 1) 1
      have hgLast_spec := hgs_spec (c.orders.length - 1) (by omega)
      have hgLast_val : valid gLast := by
        simpa [gLast, hgs_len] using hgLast_spec.1
      cases hbaby_eq : s1BuildChain c.p gLast s45Zero c.babyWs with
      | none => rw [hbaby_eq] at hrest2; cases hrest2
      | some baby =>
        rw [hbaby_eq] at hrest2
        dsimp only at hrest2
        simp only [Bool.and_eq_true] at hrest2
        rcases hrest2 with ⟨hbaby_len_b, hstepB_can_b, hrest3⟩
        have hbaby_len : baby.length = c.B := Nat.beq_eq.mp hbaby_len_b
        rcases s1BuildChain_sound hM hComb hgLast_val rfl hM.1 hM.2.1 hbaby_eq with
          ⟨_, hbaby_spec⟩
        have hbaby_spec' : ∀ i < baby.length, valid (baby.getD i s45Zero) ∧
            toJ (baby.getD i s45Zero) = (i : ℤ) • toJ gLast := by
          intro i hi
          simpa using hbaby_spec i hi
        set stepB := s1StepAdd c.p (baby.getD (c.B - 1) s45Zero) gLast c.stepBW
        have hstepB_sne : stepB ≠ s45Invalid := hComb.2.1 c.p _ hstepB_can_b
        have hbm1 := hbaby_spec' (c.B - 1) (by omega)
        rcases s1StepAdd_sound hM hComb hbm1.1 hgLast_val hstepB_sne with ⟨hv_stepB, hj_stepB⟩
        have hj_stepB' : toJ stepB = (c.B : ℤ) • toJ gLast := by
          rw [hj_stepB, hbm1.2]
          have hcast : ((c.B - 1 : Nat) : ℤ) + 1 = (c.B : ℤ) := by omega
          have h1z : toJ gLast = (1 : ℤ) • toJ gLast := (one_zsmul _).symm
          conv_lhs => rhs; rw [h1z]
          rw [← add_zsmul, hcast]
        cases hgiant_eq : s1BuildChain c.p stepB s45Zero c.giantWs with
        | none => rw [hgiant_eq] at hrest3; cases hrest3
        | some giant =>
          rw [hgiant_eq] at hrest3
          dsimp only at hrest3
          rcases s1BuildChain_sound hM hComb hv_stepB hj_stepB' hM.1 hM.2.1 hgiant_eq with
            ⟨_, hgiant_spec⟩
          have hgiant_spec' : ∀ j < giant.length, valid (giant.getD j s45Zero) ∧
              toJ (giant.getD j s45Zero) = ((c.B * j : Nat) : ℤ) • toJ gLast := by
            intro j hj
            rcases hgiant_spec j hj with ⟨hvg, hjg⟩
            refine ⟨hvg, ?_⟩
            rw [hjg, zero_add, ← mul_zsmul]
            have hcast : ((c.B * j : Nat) : ℤ) = (j : ℤ) * (c.B : ℤ) := by push_cast; ring
            rw [hcast]
          cases hext_eq : s1BuildExtChains c.p gs.dropLast c.extWs with
          | none => rw [hext_eq] at hrest3; cases hrest3
          | some extChs =>
            rw [hext_eq] at hrest3
            dsimp only at hrest3
            simp only [Bool.and_eq_true] at hrest3
            rcases hrest3 with ⟨hext_s_b, hent_g_b, hrest4⟩
            have hgs_dl : ∀ d ∈ gs.dropLast, valid d := fun d hd =>
              hgs_val d (List.dropLast_subset gs hd)
            rcases s1BuildExtChains_sound hM hComb gs.dropLast c.extWs extChs hgs_dl hext_eq with
              ⟨hextChs_len, hextChs_spec⟩
            have hextChs_len' : extChs.length + 1 = gs.length := by
              rw [hextChs_len, List.length_dropLast, ← hgs_len]; omega
            have hext_spec' : ∀ a < extChs.length, ∀ i < (extChs.getD a []).length,
                valid ((extChs.getD a []).getD i s45Zero) ∧
                toJ ((extChs.getD a []).getD i s45Zero) = (i : ℤ) • toJ (gs.getD a s45Zero) := by
              intro a ha i hi
              have ha_dl : a < gs.dropLast.length := by omega
              have h1 := (hextChs_spec a ha_dl).2 i hi
              have hga : gs.dropLast.getD a s45Zero = gs.getD a s45Zero := by
                have ha_gs : a < gs.length := by omega
                rw [list_getD_eq_getElem gs.dropLast s45Zero ha_dl,
                  list_getD_eq_getElem gs s45Zero ha_gs, List.getElem_dropLast]
              rwa [hga] at h1
            have hext_s : ∀ a < extChs.length, c.orders.getD a 1 ≤ (extChs.getD a []).length := by
              intro a ha
              simp only [List.all_eq_true] at hext_s_b
              have ha_odl : a < c.orders.dropLast.length := by
                rw [List.length_dropLast]; omega
              have hmem : (extChs[a], c.orders.dropLast[a]) ∈ List.zip extChs c.orders.dropLast :=
                List.mem_iff_getElem.mpr ⟨a, by simp; omega, by simp⟩
              have hble := hext_s_b _ hmem
              have ho_eq : c.orders.dropLast[a] = c.orders.getD a 1 := by
                simp [List.getD_eq_getElem?_getD, show a < c.orders.length by omega]
              simpa [List.getD_eq_getElem?_getD, ha, ho_eq] using Nat.ble_eq.mp hble
            set entries := s1UnpackBst c.orders.length c.nBst c.bstChunks
            simp only [List.all_eq_true] at hent_g_b
            have hent_g : ∀ e ∈ entries, e.1.getD (e.1.length - 1) 0 / c.B < giant.length :=
              fun e he => Nat.blt_eq.mp (hent_g_b e he)
            cases hbst_eq : s1BuildBstEntries c.p c.B c.orders c.mask baby giant extChs entries with
            | none => rw [hbst_eq] at hrest4; cases hrest4
            | some pks =>
              rw [hbst_eq] at hrest4
              dsimp only at hrest4
              simp only [Bool.and_eq_true] at hrest4
              rcases hrest4 with ⟨hys_len_b, hm1_b⟩
              have hys_len : (s1Unpack12 c.p c.ysChunks).length = c.p := Nat.beq_eq.mp hys_len_b
              have hgLast_eq2 : gs.getD (gs.length - 1) s45Zero = gLast := rfl
              have hbst_map : ∀ pk, sieve45BSTMem (s1BuildBST (s1Sort pks)) pk = true →
                  ∃ cs : List Nat, cs.length = c.orders.length ∧
                    (∀ i < c.orders.length, cs.getD i 0 < c.orders.getD i 1) ∧
                    Nat.testBit c.mask (s1EncodeCode cs c.orders) = true ∧
                    ∃ dc : Sieve45Div, valid dc ∧
                      toJ dc = (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) cs gs).sum ∧
                      sieve45DivPack c.p dc = pk := by
                intro pk hmem
                have hmem_pks : pk ∈ pks := s1Sort_mem (s1BuildBST_mem hmem)
                exact s1BuildBstEntries_sound hM hComb hB_pos hgs_ne hgs_len hbaby_len
                  (by rw [hgLast_eq2]; exact hbaby_spec')
                  (by rw [hgLast_eq2]; exact hgiant_spec')
                  hextChs_len' hext_spec' hext_s
                  entries pks hent_g hbst_eq pk hmem_pks
              have hinj : ∀ vs : List Nat, vs.length = c.orders.length →
                  (∀ i < c.orders.length, vs.getD i 0 < c.orders.getD i 1) →
                  (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) us gs).sum =
                  (List.zipWith (fun (v : Nat) g => (v : ℤ) • toJ g) vs gs).sum →
                  us = vs := by
                intro vs hvs_len hvs_lt heq
                have hall := s1CheckQTorsions_inj hM hComb c.orders gs hgs_len hord_pos hord_lt
                  hgs_spec hqtor_b us vs hus_len hvs_len hus_lt hvs_lt heq
                apply List.ext_getElem (by omega)
                intro i hi1 hi2
                simpa [List.getD_eq_getElem?_getD, hi1, hi2] using hall i (by omega)
              have hcode_eq := s1_evalCodeZ_eq_encode hlin_len hord_pos (rfl : us = us)
              -- Split on `c.isP2`
              cases hp2 : c.isP2 with
              | false =>
                rw [hp2] at hm1_b
                simp only [Bool.false_eq_true, ↓reduceIte] at hm1_b
                rcases hK_nonP2 pks (s1Unpack12 c.p c.ysChunks) hp2 hm1_b hys_len
                  x.val x.val_lt with ⟨y0, hy0⟩
                rcases s1CheckM1One_apply hM hComb hr_c hinv_c hy hs hW hy0 with ⟨d, hvd, hjd, hmem⟩
                rcases hbst_map (sieve45DivPack c.p d) hmem with
                  ⟨cs, hcs_len, hcs_lt, hbit, dc, hvdc, hjdc, hpk⟩
                have hd_eq : dc = d := hComb.2.2.2.2.2.2.2.2.1 c.p dc d
                  (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
                have hj_eq : (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) us gs).sum =
                    (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) cs gs).sum := by
                  rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
                have hus_cs : us = cs := hinj cs hcs_len hcs_lt hj_eq
                rw [hcode_eq.1, hus_cs]
                exact hbit
              | true =>
                rw [hp2] at hm1_b
                simp only [↓reduceIte, Bool.and_eq_true] at hm1_b
                rcases hm1_b with ⟨⟨hwants_len_b, hcov_b⟩, hm1_p2⟩
                have hwants_len : ((s1UnpackBits c.wantChunks).take c.p).length = c.p :=
                  Nat.beq_eq.mp hwants_len_b
                have hcov : c.fullChains.map Prod.fst = s1AllTuples c.orders.dropLast :=
                  beq_iff_eq.mp hcov_b
                cases hbuilt_eq : s1BuildAllFullChains c.p sLast gLast gs.dropLast c.fullChains with
                | none => rw [hbuilt_eq] at hm1_p2; cases hm1_p2
                | some built =>
                  rw [hbuilt_eq] at hm1_p2
                  dsimp only at hm1_p2
                  set wants := (s1UnpackBits c.wantChunks).take c.p
                  set bst := s1BuildBST (s1Sort pks)
                  set dgsPks := built.flatMap fun b => b.2.map (sieve45DivPack c.p)
                  set bstDgs := s1BuildBST (s1Sort dgsPks)
                  rcases hK_P2 pks dgsPks (s1Unpack12 c.p c.ysChunks) wants hp2 rfl hm1_p2 hys_len
                    hwants_len with ⟨hdgs_all_in, hx_cov⟩
                  rw [List.all_eq_true] at hdgs_all_in
                  have hchs_prop : ∀ ch ∈ c.fullChains,
                      ch.1.length = gs.dropLast.length ∧ ∀ v ∈ ch.1, v < 2 ^ 128 := by
                    intro ch hch
                    have hfst : ch.1 ∈ c.fullChains.map Prod.fst := List.mem_map_of_mem hch
                    rw [hcov] at hfst
                    have hmem_all : ∀ (ss xs : List Nat), (∀ s ∈ ss, s < 2 ^ 128) →
                        xs ∈ s1AllTuples ss → xs.length = ss.length ∧ ∀ v ∈ xs, v < 2 ^ 128 := by
                      intro ss
                      induction ss with
                      | nil =>
                        intro xs _ hx
                        simp only [s1AllTuples, List.mem_singleton] at hx
                        subst hx; simp
                      | cons s0 ss' ih =>
                        intro xs hss hx
                        simp only [s1AllTuples, List.mem_flatMap, List.mem_range,
                          List.mem_map] at hx
                        rcases hx with ⟨v0, hv0, xs', hxs', rfl⟩
                        have ih' := ih xs' (fun z hz => hss z (by simp [hz])) hxs'
                        refine ⟨by simp [ih'.1], fun z hz => ?_⟩
                        rcases List.mem_cons.mp hz with rfl | hz'
                        · exact lt_trans hv0 (hss s0 (by simp))
                        · exact ih'.2 z hz'
                    have h1 := hmem_all c.orders.dropLast ch.1
                      (fun s hs => hord_lt s (List.dropLast_subset c.orders hs)) hfst
                    rw [List.length_dropLast] at h1
                    rw [List.length_dropLast, ← hgs_len]
                    exact h1
                  rcases s1BuildAllFullChains_sound hM hComb hgLast_val hgs_dl c.fullChains built
                    hchs_prop hbuilt_eq with ⟨hbuilt_fst, hbuilt_spec⟩
                  rcases hx_cov x.val x.val_lt with ⟨y0, hy0⟩
                  set w_x := wants.getD x.val true
                  rcases s1CheckM1One_apply hM hComb hr_c hinv_c hy hs hW hy0 with
                    ⟨d, hvd, hjd, hmem⟩
                  change sieve45BSTMem (if w_x = true then bst else bstDgs)
                    (sieve45DivPack c.p d) = w_x at hmem
                  cases hw : w_x with
                  | true =>
                    rw [hw, if_pos rfl] at hmem
                    rcases hbst_map (sieve45DivPack c.p d) hmem with
                      ⟨cs, hcs_len, hcs_lt, hbit, dc, hvdc, hjdc, hpk⟩
                    have hd_eq : dc = d := hComb.2.2.2.2.2.2.2.2.1 c.p dc d
                      (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
                    have hj_eq : (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) us gs).sum =
                        (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) cs gs).sum := by
                      rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
                    have hus_cs : us = cs := hinj cs hcs_len hcs_lt hj_eq
                    rw [hcode_eq.1, hus_cs]
                    exact hbit
                  | false =>
                    exfalso
                    rw [hw, if_neg Bool.false_ne_true] at hmem
                    have hus_dl_mem : us.dropLast ∈ s1AllTuples c.orders.dropLast := by
                      apply s1AllTuples_mem
                      · simp [hus_len]
                      · intro i hi
                        have hi' : i < c.orders.length := by
                          rw [List.length_dropLast] at hi; omega
                        have hi_us_dl : i < us.dropLast.length := by
                          rw [List.length_dropLast, hus_len, ← List.length_dropLast]; exact hi
                        have hi_us : i < us.length := by rw [hus_len]; exact hi'
                        have hget1 : us.dropLast.getD i 0 = us.getD i 0 := by
                          rw [list_getD_eq_getElem us.dropLast 0 hi_us_dl,
                            list_getD_eq_getElem us 0 hi_us, List.getElem_dropLast]
                        have hget2 : c.orders.dropLast.getD i 1 = c.orders.getD i 1 := by
                          rw [list_getD_eq_getElem c.orders.dropLast 1 hi,
                            list_getD_eq_getElem c.orders 1 hi', List.getElem_dropLast]
                        rw [hget1, hget2]
                        exact hus_lt i hi'
                    have hmem_built_fst : us.dropLast ∈ built.map Prod.fst := by
                      rw [hbuilt_fst, hcov]; exact hus_dl_mem
                    rcases List.mem_map.mp hmem_built_fst with ⟨b, hb_mem, hb_fst⟩
                    rcases hbuilt_spec b hb_mem with ⟨hb_len, hb_spec⟩
                    set kLast := us.getD (c.orders.length - 1) 0
                    have hkLast_lt : kLast < sLast := hus_lt (c.orders.length - 1) (by omega)
                    rcases hb_spec kLast hkLast_lt with ⟨hv_dc, hj_dc⟩
                    set dc := b.2.getD kLast s45Zero
                    have hj_us : (List.zipWith (fun (u : Nat) g => (u : ℤ) • toJ g) us gs).sum =
                        (List.zipWith (fun (c : Nat) g => (c : ℤ) • toJ g) b.1 gs.dropLast).sum +
                        (kLast : ℤ) • toJ gLast := by
                      obtain ⟨us_init, uLast, hus_eq⟩ := List.eq_nil_or_concat us |>.resolve_left
                        (by intro heq; rw [heq] at hus_len; simp at hus_len; omega)
                      obtain ⟨gs_init, gL, hgs_eq⟩ :=
                        List.eq_nil_or_concat gs |>.resolve_left hgs_ne
                      simp only [List.concat_eq_append] at hus_eq hgs_eq
                      have hu_eq_init : b.1 = us_init := by rw [hb_fst, hus_eq]; simp
                      have hg_eq_init : gs.dropLast = gs_init := by rw [hgs_eq]; simp
                      have hus_init_len : us_init.length = c.orders.length - 1 := by
                        have h1 := congrArg List.length hus_eq; simp [hus_len] at h1; omega
                      have hgs_init_len : gs_init.length = gs.length - 1 := by
                        have h2 := congrArg List.length hgs_eq; simp at h2; omega
                      have hk_eq : kLast = uLast := by
                        simp only [kLast, List.getD_eq_getElem?_getD, hus_eq]
                        rw [← hus_init_len, List.getElem?_append_right (le_refl _)]
                        simp
                      have hg_eq_last : gLast = gL := by
                        simp only [gLast, List.getD_eq_getElem?_getD, hgs_eq, List.length_append,
                          List.length_singleton, Nat.add_sub_cancel]
                        rw [List.getElem?_append_right (le_refl _)]
                        simp
                      have hlen_ig : us_init.length = gs_init.length := by omega
                      rw [hu_eq_init, hg_eq_init, hk_eq, hg_eq_last, hus_eq, hgs_eq,
                        List.zipWith_append hlen_ig, List.zipWith_cons_cons, List.zipWith_nil_left,
                        List.sum_append, List.sum_cons, List.sum_nil, add_zero]
                    have hd_eq : dc = d := hM.2.2.2.2.2.1 dc d hv_dc hvd
                      (by rw [hj_dc, ← hj_us, ← hphi_m, hjd])
                    have hdc_mem_pks : sieve45DivPack c.p dc ∈ dgsPks := by
                      simp only [dgsPks, List.mem_flatMap, List.mem_map]
                      exact ⟨b, hb_mem, dc,
                        list_getD_mem b.2 kLast s45Zero (by rw [hb_len]; exact hkLast_lt), rfl⟩
                    have hmem_true : sieve45BSTMem bstDgs (sieve45DivPack c.p dc) = true :=
                      hdgs_all_in _ hdc_mem_pks
                    rw [← hd_eq, hmem_true] at hmem
                    cases hmem

/-- Unified soundness theorem for `s1CheckCert`. -/
theorem s1CheckCert_sound (c : S1PrimeCert) (hchk : s1CheckCert c = true)
    (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit c.mask (s1EvalCodeZ c.linRows c.orders m).toNat = true := by
  apply s1CheckWith_sound c _ _ hchk
  · intro pks ys _ hk hys x hx
    rcases s1CheckAllX_sound c.p c.r c.inv5 (s1BuildBST (s1Sort pks)) .nil 0 ys [] x hk
      (Nat.zero_le _) (by rw [zero_add, hys]; exact hx) with ⟨y0, hy0⟩
    simp only [List.getD_nil, ↓reduceIte] at hy0
    exact ⟨y0, hy0⟩
  · intro pks dgsPks ys wants _ _ hk hys hw
    dsimp only at hk
    rw [Bool.and_eq_true] at hk
    refine ⟨hk.1, fun x hx => ?_⟩
    rcases s1CheckAllX_sound c.p c.r c.inv5 (s1BuildBST (s1Sort pks))
      (s1BuildBST (s1Sort dgsPks)) 0 ys wants x hk.2 (Nat.zero_le _)
      (by rw [zero_add, hys]; exact hx) with ⟨y0, hy0⟩
    exact ⟨y0, by simpa using hy0⟩
  · exact hArith
  · exact hComb
  · exact hgp

/-- Soundness theorem combining `s1CheckCertSetup` with sliced `s1CheckXSlice` coverage. -/
theorem s1CheckCertSetup_sound (c : S1PrimeCert) (pksChunks dgsChunks : List Nat) (nDgs : Nat)
    (hsetup : s1CheckCertSetup c pksChunks dgsChunks nDgs = true)
    (hx_cov : ∀ x < c.p, ∃ y : Nat,
      let want := if c.isP2 then ((s1UnpackBits c.wantChunks).take c.p).getD x true else true
      let bst := s1BuildBST (s1Unpack48 c.nBst pksChunks)
      let bstDgs := if c.isP2 then s1BuildBST (s1Unpack48 nDgs dgsChunks) else .nil
      sieve45CheckM1One c.p c.r c.inv5 want (if want then bst else bstDgs) x y = true)
    (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit c.mask (s1EvalCodeZ c.linRows c.orders m).toNat = true := by
  apply s1CheckWith_sound c _ _ hsetup
  · intro pks _ hp2 hk _ x hx
    have hpk_eq : s1Unpack48 c.nBst pksChunks = s1Sort pks := beq_iff_eq.mp hk
    have h1 := hx_cov x hx
    simp only [hp2, Bool.false_eq_true, ↓reduceIte, hpk_eq] at h1
    exact h1
  · intro pks dgsPks ys wants hp2 hw_def hk _ _
    dsimp only at hk
    simp only [Bool.and_eq_true] at hk
    have hpk_eq : s1Unpack48 c.nBst pksChunks = s1Sort pks := beq_iff_eq.mp hk.1.1
    have hdgs_eq : s1Unpack48 nDgs dgsChunks = s1Sort dgsPks := beq_iff_eq.mp hk.1.2
    refine ⟨by simpa [hdgs_eq] using hk.2, fun x hx => ?_⟩
    have h1 := hx_cov x hx
    simpa [hp2, hpk_eq, hdgs_eq, hw_def] using h1
  · exact hArith
  · exact hComb
  · exact hgp

end SingmastersConjecture

