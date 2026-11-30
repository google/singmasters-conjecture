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

public import SingmastersConjecture.Outer.Basic
public import SingmastersConjecture.Outer.Families

/-!
# Pure-Kernel Finite-Range Certification of Singmaster's Conjecture (H7)

This module proves unconditionally in the **pure Lean 4 kernel** (with ZERO `native_decide`,
ZERO `set_option`, and ZERO custom axioms — only `{propext, Classical.choice, Quot.sound}`):
```lean
theorem small_range_singmaster_cert :
    ∀ t : ℕ, 2 ≤ t → t < 10 ^ 15 → N t ≤ 8 ∧ (N t = 8 ↔ t = 3003)
```
together with the corollaries `small_range_singmaster_cert_10_pow_12` and
`small_range_singmaster_cert_10_pow_9`.

## Pure-Kernel Architecture (Depth `≤ 30`, Zero External Witness Tables)
1. **Pigeonhole Reduction**: For `t ≠ 3003` (`2 ≤ t < 10^15`), proving `N t ≤ 6` reduces via
   `multiplicity_le_two_mul_leftHalf` to `(leftHalfSet t).ncard ≤ 3`. Partitioning `leftHalfSet t`
   into columns `m = 1, 2, 3, 4` (each of cardinality `≤ 1` by column injectivity) and `m ≥ 5`
   (`S₅`), any `t` with `(leftHalfSet t).ncard ≥ 4` must satisfy one of:
   - **Case 1 (`S₅ = ∅`)**: `t` lies in all four columns `1, 2, 3, 4` (`8 ≤ n < 12449` in col 4).
   - **Case 2 (`S₅.ncard = 1`)**: `t` lies in some column `5 ≤ m ≤ 26` and in at least two of
     columns `{2, 3, 4}`.
   - **Case 3 (`S₅.ncard ≥ 2`)**: `t` is a collision between two columns `5 ≤ m₁ < m₂ ≤ 26`.
2. **GMP-Only Kernel Arithmetic**: Never reduces Pascal-recursive `Nat.choose` in the kernel.
   All binomial evaluations use `fastChoose n m = n.descFactorial m / m.factorial` (kernel-native
   GMP `mul`/`div`), range checks use binary divide-and-conquer trees (recursion depth `≤ 15`,
   far below Lean's default `maxRecDepth = 512`), columns `2, 3, 4` are eliminated in `O(1)` GMP
   operations via untrusted Newton hints verified by strict bracketing, and column collisions for
   `5 ≤ m₁ < m₂ ≤ 26` are ruled out by binary-search bracketing `a.choose m₁ < t < (a+1).choose m₁`.
-/

@[expose] public section

namespace SingmastersConjecture

/-! ## Section 1: Pure-Kernel GMP Root Hints and Sound Column `2, 3, 4` Elimination -/

/-- Fast kernel-native binomial evaluation `n.descFactorial m / m.factorial` (GMP `mul`/`div`). -/
def fastChoose (n m : ℕ) : ℕ :=
  n.descFactorial m / m.factorial

private lemma fastChoose_eq_choose (n m : ℕ) : fastChoose n m = n.choose m :=
  (Nat.choose_eq_descFactorial_div_factorial n m).symm

/-- Piecewise power-of-two initial approximation for `⌊√a⌋` covering `a < 2^58`. -/
def initSqrt (a : ℕ) : ℕ :=
  if a < 4096 then 64
  else if a < 1048576 then 1024
  else if a < 268435456 then 16384
  else if a < 68719476736 then 262144
  else if a < 17592186044416 then 4194304
  else if a < 4503599627370496 then 67108864
  else 536870912

/-- Unrolled Newton step `x ↦ (x + a / x) >>> 1` using only kernel-native GMP ops. -/
def newtonSqrtIter (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => newtonSqrtIter a k ((x + a / x) >>> 1)

/-- Fast untrusted hint for `⌊√a⌋` (used solely as a certificate witness). -/
def fastSqrt (a : ℕ) : ℕ :=
  let x := newtonSqrtIter a 8 (initSqrt a)
  let x := if a < x * x then x - 1 else x
  if (x + 1) * (x + 1) ≤ a then x + 1 else x

/-- Specialized 4-step Newton hint for `⌊√(8 * C(n, 4) + 1)⌋ ≈ 0.57735 * n^2`. -/
def fastSqrtCol4 (n a : ℕ) : ℕ :=
  let x0 := (577 * n * n) / 1000 + 1
  let x := newtonSqrtIter a 4 x0
  let x := if a < x * x then x - 1 else x
  if (x + 1) * (x + 1) ≤ a then x + 1 else x

/-- Piecewise power-of-two initial approximation for `⌊a^(1/3)⌋` covering `a < 2^57`. -/
def initCbrt (a : ℕ) : ℕ :=
  if a < 262144 then 64
  else if a < 68719476736 then 4096
  else 524288

/-- Unrolled cubic Newton step `x ↦ (2 * x + a / (x * x)) / 3`. -/
def newtonCbrtIter (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => newtonCbrtIter a k ((2 * x + a / (x * x)) / 3)

/-- Fast untrusted hint for `⌊a^(1/3)⌋`. -/
def fastCbrt (a : ℕ) : ℕ :=
  let x := newtonCbrtIter a 12 (initCbrt a)
  let x := if a < x * x * x then x - 1 else x
  let x := if a < x * x * x then x - 1 else x
  if (x + 1) * (x + 1) * (x + 1) ≤ a then x + 1 else x

/-- Verified non-square certificate using witness `s`: `s^2 < a < (s + 1)^2`. -/
def notSqWithHint (a s : ℕ) : Bool :=
  decide (s * s < a ∧ a < (s + 1) * (s + 1))

private lemma notSqWithHint_sound {a s : ℕ} (h : notSqWithHint a s = true) :
    ∀ y : ℕ, y ^ 2 ≠ a := by
  simp only [notSqWithHint, decide_eq_true_eq] at h
  intro y hy
  have hsq : y * y = a := by rw [← sq]; exact hy
  have h1 : s < y := by nlinarith
  have h2 : y < s + 1 := by nlinarith
  omega

/-- Certificate that `t` does NOT occur in column `m = 2` (`8 * t + 1` is not a square). -/
def notCol2 (t : ℕ) : Bool :=
  notSqWithHint (8 * t + 1) (fastSqrt (8 * t + 1))

/-- Specialized column-2 non-membership certificate for `t = C(n, 4)`. -/
def notCol2FromCol4 (n t : ℕ) : Bool :=
  notSqWithHint (8 * t + 1) (fastSqrtCol4 n (8 * t + 1))

private lemma notCol2_of_notSq {t s : ℕ} (ht : 1 ≤ t)
    (h : notSqWithHint (8 * t + 1) s = true) :
    ∀ n : ℕ, 2 ≤ n → n.choose 2 ≠ t := by
  intro n hn hch
  obtain ⟨y, hy⟩ := (triangular_iff_eight_mul_add_one_sq t ht).mp ⟨n, hn, hch⟩
  exact notSqWithHint_sound h y hy.symm

private lemma notCol2_sound {t : ℕ} (ht : 1 ≤ t) (h : notCol2 t = true) :
    ∀ n : ℕ, 2 ≤ n → n.choose 2 ≠ t :=
  notCol2_of_notSq ht h

private lemma notCol2FromCol4_sound {n t : ℕ} (ht : 1 ≤ t) (h : notCol2FromCol4 n t = true) :
    ∀ a : ℕ, 2 ≤ a → a.choose 2 ≠ t :=
  notCol2_of_notSq ht h

/-- Verified column-3 non-membership certificate with witness `r`:
`r * (r - 1) * (r - 2) < 6 * t < (r + 1) * r * (r - 1)`. -/
def notCol3WithHint (t r : ℕ) : Bool :=
  decide (2 ≤ r ∧ r * (r - 1) * (r - 2) < 6 * t ∧ 6 * t < (r + 1) * r * (r - 1))

/-- Certificate that `t` does NOT occur in column `m = 3`. -/
def notCol3 (t : ℕ) : Bool :=
  let r := fastCbrt (6 * t) + 1
  notCol3WithHint t r || notCol3WithHint t (r - 1) || notCol3WithHint t (r + 1)

private lemma desc3_eq_six_mul_choose {n : ℕ} :
    n * (n - 1) * (n - 2) = 6 * n.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.mul_one, Nat.factorial_succ, Nat.factorial_zero] at h
  have hring : (n - 2) * ((n - 1) * n) = n * (n - 1) * (n - 2) := by ring
  linarith

private lemma desc3_mono {a b : ℕ} (hab : a ≤ b) :
    a * (a - 1) * (a - 2) ≤ b * (b - 1) * (b - 2) :=
  Nat.mul_le_mul (Nat.mul_le_mul hab (by omega)) (by omega)

private lemma notCol3WithHint_sound {t r : ℕ} (h : notCol3WithHint t r = true) :
    ∀ n : ℕ, 3 ≤ n → n.choose 3 ≠ t := by
  simp only [notCol3WithHint, decide_eq_true_eq] at h
  rcases h with ⟨hr2, hlo, hhi⟩
  intro n _ hch
  have heq : n * (n - 1) * (n - 2) = 6 * t := by rw [desc3_eq_six_mul_choose, hch]
  rcases le_or_gt n r with hle | hgt
  · have hm := desc3_mono hle
    omega
  · have hm := desc3_mono (by omega : r + 1 ≤ n)
    have hsub1 : r + 1 - 1 = r := by omega
    have hsub2 : r + 1 - 2 = r - 1 := by omega
    rw [hsub1, hsub2] at hm
    omega

private lemma notCol3_sound {t : ℕ} (h : notCol3 t = true) :
    ∀ n : ℕ, 3 ≤ n → n.choose 3 ≠ t := by
  simp only [notCol3, Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · exact notCol3WithHint_sound h1
  · exact notCol3WithHint_sound h2
  · exact notCol3WithHint_sound h3

/-- Certificate that `t` does NOT occur in column `m = 4`. -/
def notCol4 (t : ℕ) : Bool :=
  let a := 24 * t + 1
  let z := fastSqrt a
  notSqWithHint a z || (decide (z * z = a) && notSqWithHint (4 * z + 5) (fastSqrt (4 * z + 5)))

private lemma choose_four_sq_nat {n : ℕ} (hn : 4 ≤ n) :
    let z := n * n + 1 - 3 * n
    z ^ 2 = 24 * n.choose 4 + 1 ∧ (2 * n - 3) ^ 2 = 4 * z + 5 := by
  intro z
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.mul_one, Nat.factorial_succ, Nat.factorial_zero] at hdesc
  have hz_eq : (z : ℤ) = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 1 := by
    have hge : 3 * n ≤ n * n + 1 := by nlinarith
    simp only [z, Nat.cast_sub hge, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hdescZ : ((n : ℤ) - 3) * (((n : ℤ) - 2) * (((n : ℤ) - 1) * (n : ℤ))) =
      24 * (n.choose 4 : ℤ) := by
    have h1 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := Nat.cast_sub (by omega)
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := Nat.cast_sub (by omega)
    have h3 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
    have hZ : (((n - 3) * ((n - 2) * ((n - 1) * n)) : ℕ) : ℤ) =
        (((4 * (3 * (2 * (1 * 1))) * n.choose 4 : ℕ) : ℤ)) := congr_arg Nat.cast hdesc
    push_cast [h1, h2, h3] at hZ
    linarith
  have hsq1Z : (z : ℤ) ^ 2 = 24 * (n.choose 4 : ℤ) + 1 := by
    rw [hz_eq]; linarith [show ((n : ℤ) ^ 2 - 3 * n + 1) ^ 2 =
      ((n : ℤ) - 3) * (((n : ℤ) - 2) * (((n : ℤ) - 1) * (n : ℤ))) + 1 by ring]
  have hsq2Z : ((2 * n - 3 : ℕ) : ℤ) ^ 2 = 4 * (z : ℤ) + 5 := by
    have h2n3 : ((2 * n - 3 : ℕ) : ℤ) = 2 * (n : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2n3, hz_eq]
    ring
  exact ⟨by exact_mod_cast hsq1Z, by exact_mod_cast hsq2Z⟩

private lemma notCol4_sound {t : ℕ} (h : notCol4 t = true) :
    ∀ n : ℕ, 4 ≤ n → n.choose 4 ≠ t := by
  simp only [notCol4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro n hn hch
  obtain ⟨h1, h2⟩ := choose_four_sq_nat hn
  rw [hch] at h1
  rcases h with hnsq | ⟨hzeq, hnsq2⟩
  · exact notSqWithHint_sound hnsq (n * n + 1 - 3 * n) h1
  · have hzz : fastSqrt (24 * t + 1) = n * n + 1 - 3 * n := by
      have heq : fastSqrt (24 * t + 1) * fastSqrt (24 * t + 1) =
          (n * n + 1 - 3 * n) * (n * n + 1 - 3 * n) := by
        rw [hzeq, ← sq, h1]
      nlinarith
    rw [hzz] at hnsq2
    exact notSqWithHint_sound hnsq2 (2 * n - 3) h2

/-- Certificate that `t` appears in at most ONE of columns `m ∈ {2, 3, 4}`. -/
def atMostOneOf234 (t : ℕ) : Bool :=
  if notCol2 t then notCol3 t || notCol4 t
  else notCol3 t && notCol4 t

private lemma atMostOneOf234_sound {t : ℕ} (ht : 2 ≤ t) (h : atMostOneOf234 t = true) :
    {p ∈ leftHalfSet t | p.2 = 2}.ncard +
      {p ∈ leftHalfSet t | p.2 = 3}.ncard +
      {p ∈ leftHalfSet t | p.2 = 4}.ncard ≤ 1 := by
  have hcol_le1 : ∀ k : ℕ, {p ∈ leftHalfSet t | p.2 = k}.ncard ≤ 1 := fun k => by
    have hfin : {p ∈ leftHalfSet t | p.2 = k}.Finite :=
      (leftHalfSet_finite ht).subset fun _ hp => hp.1
    rw [Set.ncard_le_one hfin]
    rintro ⟨n₁, m₁⟩ ⟨⟨hc₁, _⟩, hm₁⟩ ⟨n₂, m₂⟩ ⟨⟨hc₂, _⟩, hm₂⟩
    change m₁ = k at hm₁
    change m₂ = k at hm₂
    subst hm₁; subst hm₂
    exact Prod.ext (choose_eq_imp_left_eq ht hc₁ hc₂) rfl
  have hcol_zero : ∀ {k : ℕ}, (∀ n, 2 * k ≤ n → n.choose k ≠ t) →
      {p ∈ leftHalfSet t | p.2 = k}.ncard = 0 := by
    intro k hno
    have hempty : {p ∈ leftHalfSet t | p.2 = k} = ∅ := by
      ext ⟨n, m⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hch, h2m⟩, hm⟩
      subst hm
      exact hno n h2m hch
    rw [hempty, Set.ncard_empty]
  have h2le := hcol_le1 2
  have h3le := hcol_le1 3
  have h4le := hcol_le1 4
  unfold atMostOneOf234 at h
  split_ifs at h with h2
  · have h2z : {p ∈ leftHalfSet t | p.2 = 2}.ncard = 0 :=
      hcol_zero fun n hn => notCol2_sound (by omega) h2 n (by omega)
    rw [Bool.or_eq_true] at h
    rcases h with h3 | h4
    · have h3z : {p ∈ leftHalfSet t | p.2 = 3}.ncard = 0 :=
        hcol_zero fun n hn => notCol3_sound h3 n (by omega)
      omega
    · have h4z : {p ∈ leftHalfSet t | p.2 = 4}.ncard = 0 :=
        hcol_zero fun n hn => notCol4_sound h4 n (by omega)
      omega
  · rw [Bool.and_eq_true] at h
    have h3z : {p ∈ leftHalfSet t | p.2 = 3}.ncard = 0 :=
      hcol_zero fun n hn => notCol3_sound h.1 n (by omega)
    have h4z : {p ∈ leftHalfSet t | p.2 = 4}.ncard = 0 :=
      hcol_zero fun n hn => notCol4_sound h.2 n (by omega)
    omega

/-! ## Section 2: Binary Divide-and-Conquer Range Checkers & Binary-Search Column Exclusion -/

/-- Generic binary divide-and-conquer range checker on `[n₀, n₀ + steps)` with depth `d`. -/
def checkRangeTree (pred : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, _, 0 => true
  | _ + 1, n, 1 => pred n
  | d + 1, n, steps =>
    let half := steps / 2
    checkRangeTree pred d n half && checkRangeTree pred d (n + half) (steps - half)

private lemma checkRangeTree_sound (pred : ℕ → Bool) :
    ∀ (d n₀ steps : ℕ), checkRangeTree pred d n₀ steps = true →
      ∀ n : ℕ, n₀ ≤ n → n < n₀ + steps → pred n = true
  | 0, _, _, h, _, _, _ => by simp [checkRangeTree] at h
  | d + 1, n₀, 0, _, n, hlo, hhi => by omega
  | d + 1, n₀, 1, h, n, hlo, hhi => by
    simp only [checkRangeTree] at h
    have : n = n₀ := by omega
    subst this
    exact h
  | d + 1, n₀, steps + 2, h, n, hlo, hhi => by
    simp only [checkRangeTree, Bool.and_eq_true] at h
    set half : ℕ := (steps + 2) / 2
    by_cases hlt : n < n₀ + half
    · exact checkRangeTree_sound pred d n₀ half h.1 n hlo hlt
    · exact checkRangeTree_sound pred d (n₀ + half) (steps + 2 - half) h.2 n
        (by omega) (by omega)

/-- Binary-search bracketing certificate proving `∀ n, n.choose m ≠ t` via an explicit bracket
`a.choose m < t < (a + 1).choose m`. -/
def bsearchNotInCol (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | d + 1, lo, hi, t =>
    if hi ≤ lo + 1 then
      decide (fastChoose lo m < t ∧ t < fastChoose (lo + 1) m)
    else
      let mid := (lo + hi) >>> 1
      let v := fastChoose mid m
      if v < t then bsearchNotInCol m d mid hi t
      else if t < v then bsearchNotInCol m d lo mid t
      else false

private lemma bsearchNotInCol_sound (m : ℕ) :
    ∀ (d lo hi t : ℕ), bsearchNotInCol m d lo hi t = true → ∀ n : ℕ, n.choose m ≠ t
  | 0, _, _, _, h => by simp [bsearchNotInCol] at h
  | d + 1, lo, hi, t, h => by
    simp only [bsearchNotInCol] at h
    split_ifs at h with hbase hlt hgt
    · simp only [decide_eq_true_eq, fastChoose_eq_choose] at h
      intro n hn
      rcases le_or_gt n lo with hle | hgt'
      · have := Nat.choose_le_choose m hle
        omega
      · have := Nat.choose_le_choose m (by omega : lo + 1 ≤ n)
        omega
    · exact bsearchNotInCol_sound m d ((lo + hi) >>> 1) hi t h
    · exact bsearchNotInCol_sound m d lo ((lo + hi) >>> 1) t h

/-- Complete column-`m` left-half exclusion certificate: either `t < (2*m).choose m` or
`bsearchNotInCol` brackets `t` between consecutive rows. -/
def notInCol (m nEnd t : ℕ) : Bool :=
  decide (t < fastChoose (2 * m) m) || bsearchNotInCol m 14 (2 * m) nEnd t

private lemma notInCol_sound {m nEnd t : ℕ} (h : notInCol m nEnd t = true) :
    ∀ n : ℕ, 2 * m ≤ n → n.choose m ≠ t := by
  simp only [notInCol, Bool.or_eq_true, decide_eq_true_eq, fastChoose_eq_choose] at h
  rcases h with hlt | hbs
  · intro n hn hch
    have := Nat.choose_le_choose m hn
    omega
  · intro n _
    exact bsearchNotInCol_sound m 14 (2 * m) nEnd t hbs n

/-- Upper row cutoff `nEnd(m)` satisfying `10^15 ≤ (nEnd m).choose m` for `5 ≤ m ≤ 26`. -/
def colEnd15 (m : ℕ) : ℕ :=
  match m with
  | 5 => 2608
  | 6 => 950
  | 7 => 473
  | 8 => 286
  | 9 => 197
  | 10 => 148
  | 11 => 119
  | 12 => 100
  | 13 => 87
  | 14 => 78
  | 15 => 72
  | 16 => 67
  | 17 => 63
  | 18 => 61
  | 19 => 59
  | 20 => 57
  | 21 => 56
  | 22 => 55
  | 23 => 54
  | 24 => 54
  | 25 => 54
  | 26 => 54
  | _ => 54

/-- Checks `notInCol m₁ (colEnd15 m₁) t` for all `5 ≤ m₁ < m₂`. -/
def notInCols5To (t : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    if m < 5 then true
    else notInCol m (colEnd15 m) t && notInCols5To t m

private lemma notInCols5To_sound {t : ℕ} :
    ∀ (m₂ : ℕ), notInCols5To t m₂ = true →
      ∀ m₁ n₁ : ℕ, 5 ≤ m₁ → m₁ < m₂ → 2 * m₁ ≤ n₁ → n₁.choose m₁ ≠ t
  | 0, _, _, _, _, hlt, _ => by omega
  | m + 1, h, m₁, n₁, hm5, hlt, h2m₁ => by
    simp only [notInCols5To] at h
    split_ifs at h with hmlt
    · omega
    · rw [Bool.and_eq_true] at h
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · exact notInCol_sound h.1 n₁ h2m₁
      · exact notInCols5To_sound m h.2 m₁ n₁ hm5 hlt' h2m₁

/-- Combined per-row check for column `m` (`5 ≤ m ≤ 26`): checks `atMostOneOf234 t` and,
when `t ≠ 3003`, that `t` does not occur in any column `5 ≤ m₁ < m`. -/
def checkColGe5Row (m n : ℕ) : Bool :=
  let t := fastChoose n m
  atMostOneOf234 t && (decide (t = 3003) || notInCols5To t m)

/-- Per-row check for column `m = 4`: `C(n, 4)` is not in both column `2` and column `3`. -/
def checkCol4Row (n : ℕ) : Bool :=
  let c := n * (n - 1) * (n - 2) * (n - 3) / 24
  notCol2FromCol4 n c || notCol3 c

private lemma fastChoose_four (n : ℕ) :
    n * (n - 1) * (n - 2) * (n - 3) / 24 = n.choose 4 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.mul_one, Nat.factorial_succ, Nat.factorial_zero]
  congr 1
  ring

/-! ## Section 3: Pure-Kernel Verification for `t < 10 ^ 15` -/

private lemma choose_ge_of_desc {n k v : ℕ} (h : v ≤ n.descFactorial k / k.factorial) :
    v ≤ n.choose k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact h

private lemma col4_chk_0 : checkRangeTree checkCol4Row 12 8 1242 = true := by decide
private lemma col4_chk_1 : checkRangeTree checkCol4Row 12 1250 1250 = true := by decide
private lemma col4_chk_2 : checkRangeTree checkCol4Row 12 2500 1250 = true := by decide
private lemma col4_chk_3 : checkRangeTree checkCol4Row 12 3750 1250 = true := by decide
private lemma col4_chk_4 : checkRangeTree checkCol4Row 12 5000 1250 = true := by decide
private lemma col4_chk_5 : checkRangeTree checkCol4Row 12 6250 1250 = true := by decide
private lemma col4_chk_6 : checkRangeTree checkCol4Row 12 7500 1250 = true := by decide
private lemma col4_chk_7 : checkRangeTree checkCol4Row 12 8750 1250 = true := by decide
private lemma col4_chk_8 : checkRangeTree checkCol4Row 12 10000 1250 = true := by decide
private lemma col4_chk_9 : checkRangeTree checkCol4Row 12 11250 1199 = true := by decide

/-- Column-4 certification for all `8 ≤ n` with `C(n, 4) < 10^15`: no such value appears in
both column `2` and column `3`. Sharded into 10 divide-and-conquer chunks (depth `11`). -/
private lemma col4_not_both_col2_col3 {n : ℕ} (hn : 8 ≤ n) (hlt : n.choose 4 < 10 ^ 15) :
    (∀ a : ℕ, 2 ≤ a → a.choose 2 ≠ n.choose 4) ∨
    (∀ b : ℕ, 3 ≤ b → b.choose 3 ≠ n.choose 4) := by
  have hlt_end : n < 12449 := by
    by_contra hge
    have h1 : 10 ^ 15 ≤ (12449 : ℕ).choose 4 := choose_ge_of_desc (by decide)
    have h2 : (12449 : ℕ).choose 4 ≤ n.choose 4 := Nat.choose_le_choose 4 (by omega)
    omega
  have hrow : checkCol4Row n = true := by
    by_cases h0 : n < 1250
    · exact checkRangeTree_sound checkCol4Row 12 8 1242 col4_chk_0 n hn (by omega)
    by_cases h1 : n < 2500
    · exact checkRangeTree_sound checkCol4Row 12 1250 1250 col4_chk_1 n (by omega) (by omega)
    by_cases h2 : n < 3750
    · exact checkRangeTree_sound checkCol4Row 12 2500 1250 col4_chk_2 n (by omega) (by omega)
    by_cases h3 : n < 5000
    · exact checkRangeTree_sound checkCol4Row 12 3750 1250 col4_chk_3 n (by omega) (by omega)
    by_cases h4 : n < 6250
    · exact checkRangeTree_sound checkCol4Row 12 5000 1250 col4_chk_4 n (by omega) (by omega)
    by_cases h5 : n < 7500
    · exact checkRangeTree_sound checkCol4Row 12 6250 1250 col4_chk_5 n (by omega) (by omega)
    by_cases h6 : n < 8750
    · exact checkRangeTree_sound checkCol4Row 12 7500 1250 col4_chk_6 n (by omega) (by omega)
    by_cases h7 : n < 10000
    · exact checkRangeTree_sound checkCol4Row 12 8750 1250 col4_chk_7 n (by omega) (by omega)
    by_cases h8 : n < 11250
    · exact checkRangeTree_sound checkCol4Row 12 10000 1250 col4_chk_8 n (by omega) (by omega)
    · exact checkRangeTree_sound checkCol4Row 12 11250 1199 col4_chk_9 n (by omega) (by omega)
  simp only [checkCol4Row, fastChoose_four, Bool.or_eq_true] at hrow
  have hcpos : 1 ≤ n.choose 4 := Nat.choose_pos (by omega)
  rcases hrow with h2 | h3
  · exact Or.inl (notCol2FromCol4_sound hcpos h2)
  · exact Or.inr (notCol3_sound h3)

/-- Every left-half binomial value `C(n, m) < 10^15` with `m ≥ 5` satisfies `m ≤ 26`. -/
private lemma col_le_26_of_lt {n m : ℕ} (h2m : 2 * m ≤ n) (hlt : n.choose m < 10 ^ 15) :
    m ≤ 26 := by
  by_contra hgt
  have hm27 : 27 ≤ m := by omega
  have h1 : 10 ^ 15 ≤ (54 : ℕ).choose 27 := choose_ge_of_desc (by decide)
  have h2 : (54 : ℕ).choose 27 ≤ (2 * m).choose 27 := Nat.choose_le_choose 27 (by omega)
  have h3 : (2 * m).choose 27 ≤ (2 * m).choose m := by
    rcases eq_or_lt_of_le hm27 with rfl | hlt'
    · exact le_rfl
    · exact (choose_strictMono_right_half hlt' le_rfl).le
  have h4 : (2 * m).choose m ≤ n.choose m := Nat.choose_le_choose m h2m
  omega

private lemma col_ge5_chk_5a : checkRangeTree (checkColGe5Row 5) 11 10 890 = true := by decide
private lemma col_ge5_chk_5b : checkRangeTree (checkColGe5Row 5) 11 900 850 = true := by decide
private lemma col_ge5_chk_5c : checkRangeTree (checkColGe5Row 5) 11 1750 858 = true := by decide
private lemma col_ge5_chk_6a : checkRangeTree (checkColGe5Row 6) 10 12 468 = true := by decide
private lemma col_ge5_chk_6b : checkRangeTree (checkColGe5Row 6) 10 480 470 = true := by decide
private lemma col_ge5_chk_7a : checkRangeTree (checkColGe5Row 7) 9 14 230 = true := by decide
private lemma col_ge5_chk_7b : checkRangeTree (checkColGe5Row 7) 9 244 229 = true := by decide
private lemma col_ge5_chk_8 : checkRangeTree (checkColGe5Row 8) 10 16 270 = true := by decide
private lemma col_ge5_chk_9 : checkRangeTree (checkColGe5Row 9) 9 18 179 = true := by decide
private lemma col_ge5_chk_10 : checkRangeTree (checkColGe5Row 10) 9 20 128 = true := by decide
private lemma col_ge5_chk_11 : checkRangeTree (checkColGe5Row 11) 8 22 97 = true := by decide
private lemma col_ge5_chk_12 : checkRangeTree (checkColGe5Row 12) 8 24 76 = true := by decide
private lemma col_ge5_chk_13 : checkRangeTree (checkColGe5Row 13) 7 26 61 = true := by decide
private lemma col_ge5_chk_14 : checkRangeTree (checkColGe5Row 14) 7 28 50 = true := by decide
private lemma col_ge5_chk_15 : checkRangeTree (checkColGe5Row 15) 7 30 42 = true := by decide
private lemma col_ge5_chk_16 : checkRangeTree (checkColGe5Row 16) 7 32 35 = true := by decide
private lemma col_ge5_chk_17 : checkRangeTree (checkColGe5Row 17) 6 34 29 = true := by decide
private lemma col_ge5_chk_18 : checkRangeTree (checkColGe5Row 18) 6 36 25 = true := by decide
private lemma col_ge5_chk_19 : checkRangeTree (checkColGe5Row 19) 6 38 21 = true := by decide
private lemma col_ge5_chk_20 : checkRangeTree (checkColGe5Row 20) 6 40 17 = true := by decide
private lemma col_ge5_chk_21 : checkRangeTree (checkColGe5Row 21) 5 42 14 = true := by decide
private lemma col_ge5_chk_22 : checkRangeTree (checkColGe5Row 22) 5 44 11 = true := by decide
private lemma col_ge5_chk_23 : checkRangeTree (checkColGe5Row 23) 5 46 8 = true := by decide
private lemma col_ge5_chk_24 : checkRangeTree (checkColGe5Row 24) 4 48 6 = true := by decide
private lemma col_ge5_chk_25 : checkRangeTree (checkColGe5Row 25) 4 50 4 = true := by decide
private lemma col_ge5_chk_26 : checkRangeTree (checkColGe5Row 26) 3 52 2 = true := by decide

/-- Combined pure-kernel verification for every left-half entry `C(n, m) < 10^15` with
`5 ≤ m ≤ 26`: satisfies `atMostOneOf234` and (for `C(n, m) ≠ 3003`) has no match in any smaller
column `5 ≤ m₁ < m`. -/
private lemma col_ge5_row_ok {n m : ℕ} (hm5 : 5 ≤ m) (hm26 : m ≤ 26)
    (h2m : 2 * m ≤ n) (hlt : n.choose m < 10 ^ 15) :
    checkColGe5Row m n = true := by
  have check_col : ∀ (d steps : ℕ), 10 ^ 15 ≤ (2 * m + steps).choose m →
      checkRangeTree (checkColGe5Row m) d (2 * m) steps = true → checkColGe5Row m n = true := by
    intro d steps hend hchk
    have hn_lt : n < 2 * m + steps := by
      by_contra hge
      have := Nat.choose_le_choose m (by omega : 2 * m + steps ≤ n)
      omega
    exact checkRangeTree_sound (checkColGe5Row m) d (2 * m) steps hchk n h2m hn_lt
  interval_cases m
  · have hn_lt : n < 2608 := by
      by_contra hge
      have h1 : 10 ^ 15 ≤ (2608 : ℕ).choose 5 := choose_ge_of_desc (by decide)
      have h2 := Nat.choose_le_choose 5 (by omega : 2608 ≤ n)
      omega
    by_cases h1 : n < 900
    · exact checkRangeTree_sound (checkColGe5Row 5) 11 10 890 col_ge5_chk_5a n h2m h1
    by_cases h2 : n < 1750
    · exact checkRangeTree_sound (checkColGe5Row 5) 11 900 850 col_ge5_chk_5b n
        (by omega) (by omega)
    · exact checkRangeTree_sound (checkColGe5Row 5) 11 1750 858 col_ge5_chk_5c n
        (by omega) (by omega)
  · have hn_lt : n < 950 := by
      by_contra hge
      have h1 : 10 ^ 15 ≤ (950 : ℕ).choose 6 := choose_ge_of_desc (by decide)
      have h2 := Nat.choose_le_choose 6 (by omega : 950 ≤ n)
      omega
    by_cases h1 : n < 480
    · exact checkRangeTree_sound (checkColGe5Row 6) 10 12 468 col_ge5_chk_6a n h2m h1
    · exact checkRangeTree_sound (checkColGe5Row 6) 10 480 470 col_ge5_chk_6b n
        (by omega) (by omega)
  · have hn_lt : n < 473 := by
      by_contra hge
      have h1 : 10 ^ 15 ≤ (473 : ℕ).choose 7 := choose_ge_of_desc (by decide)
      have h2 := Nat.choose_le_choose 7 (by omega : 473 ≤ n)
      omega
    by_cases h1 : n < 244
    · exact checkRangeTree_sound (checkColGe5Row 7) 9 14 230 col_ge5_chk_7a n h2m h1
    · exact checkRangeTree_sound (checkColGe5Row 7) 9 244 229 col_ge5_chk_7b n
        (by omega) (by omega)
  · exact check_col 10 270 (choose_ge_of_desc (by decide)) col_ge5_chk_8
  · exact check_col 9 179 (choose_ge_of_desc (by decide)) col_ge5_chk_9
  · exact check_col 9 128 (choose_ge_of_desc (by decide)) col_ge5_chk_10
  · exact check_col 8 97 (choose_ge_of_desc (by decide)) col_ge5_chk_11
  · exact check_col 8 76 (choose_ge_of_desc (by decide)) col_ge5_chk_12
  · exact check_col 7 61 (choose_ge_of_desc (by decide)) col_ge5_chk_13
  · exact check_col 7 50 (choose_ge_of_desc (by decide)) col_ge5_chk_14
  · exact check_col 7 42 (choose_ge_of_desc (by decide)) col_ge5_chk_15
  · exact check_col 7 35 (choose_ge_of_desc (by decide)) col_ge5_chk_16
  · exact check_col 6 29 (choose_ge_of_desc (by decide)) col_ge5_chk_17
  · exact check_col 6 25 (choose_ge_of_desc (by decide)) col_ge5_chk_18
  · exact check_col 6 21 (choose_ge_of_desc (by decide)) col_ge5_chk_19
  · exact check_col 6 17 (choose_ge_of_desc (by decide)) col_ge5_chk_20
  · exact check_col 5 14 (choose_ge_of_desc (by decide)) col_ge5_chk_21
  · exact check_col 5 11 (choose_ge_of_desc (by decide)) col_ge5_chk_22
  · exact check_col 5 8 (choose_ge_of_desc (by decide)) col_ge5_chk_23
  · exact check_col 4 6 (choose_ge_of_desc (by decide)) col_ge5_chk_24
  · exact check_col 4 4 (choose_ge_of_desc (by decide)) col_ge5_chk_25
  · exact check_col 3 2 (choose_ge_of_desc (by decide)) col_ge5_chk_26

/-- Unique collision theorem for columns `m ≥ 5` below `10^15`: if `C(n₁, m₁) = C(n₂, m₂) = t`
with `5 ≤ m₁ < m₂`, `2 * m₁ ≤ n₁`, `2 * m₂ ≤ n₂`, and `t < 10^15`, then `t = 3003`. -/
theorem col_ge5_unique_collision_lt_10_pow_15 {t n₁ m₁ n₂ m₂ : ℕ}
    (h1 : n₁.choose m₁ = t) (h2 : n₂.choose m₂ = t)
    (hm1 : 5 ≤ m₁) (hmlt : m₁ < m₂) (h2m1 : 2 * m₁ ≤ n₁) (h2m2 : 2 * m₂ ≤ n₂)
    (hlt : t < 10 ^ 15) : t = 3003 := by
  have hm2_le : m₂ ≤ 26 := col_le_26_of_lt h2m2 (by omega)
  have hrow := col_ge5_row_ok (by omega) hm2_le h2m2 (by omega)
  simp only [checkColGe5Row, fastChoose_eq_choose, h2, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hrow
  rcases hrow.2 with rfl | hnot
  · rfl
  · exact absurd h1 (notInCols5To_sound m₂ hnot m₁ n₁ hm1 hmlt h2m1)

/-! ## Section 4: Main Pure-Kernel Finite-Range Certification Theorems -/

/-- For every `2 ≤ t < 10^15` with `t ≠ 3003`, `N t ≤ 6` (pure Lean kernel proof). -/
theorem multiplicity_le_six_of_lt_10_pow_15_of_ne_3003 {t : ℕ}
    (ht2 : 2 ≤ t) (hlt : t < 10 ^ 15) (hne : t ≠ 3003) : N t ≤ 6 := by
  have hLfin : (leftHalfSet t).Finite := leftHalfSet_finite ht2
  set S₁ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 = 1}
  set S₂ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 = 2}
  set S₃ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 = 3}
  set S₄ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 = 4}
  set S₅ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | 5 ≤ p.2}
  have hfin : ∀ S : Set (ℕ × ℕ), S ⊆ leftHalfSet t → S.Finite := fun S hS => hLfin.subset hS
  have hS₁_fin := hfin S₁ (fun _ h => h.1)
  have hS₂_fin := hfin S₂ (fun _ h => h.1)
  have hS₃_fin := hfin S₃ (fun _ h => h.1)
  have hS₄_fin := hfin S₄ (fun _ h => h.1)
  have hS₅_fin := hfin S₅ (fun _ h => h.1)
  have hcol_le1 : ∀ k : ℕ, {p ∈ leftHalfSet t | p.2 = k}.ncard ≤ 1 := fun k => by
    rw [Set.ncard_le_one (hfin _ (fun _ h => h.1))]
    rintro ⟨n₁, m₁⟩ ⟨⟨hc₁, _⟩, hm₁⟩ ⟨n₂, m₂⟩ ⟨⟨hc₂, _⟩, hm₂⟩
    change m₁ = k at hm₁
    change m₂ = k at hm₂
    subst hm₁; subst hm₂
    exact Prod.ext (choose_eq_imp_left_eq ht2 hc₁ hc₂) rfl
  have hS₁_le : S₁.ncard ≤ 1 := hcol_le1 1
  have hS₂_le : S₂.ncard ≤ 1 := hcol_le1 2
  have hS₃_le : S₃.ncard ≤ 1 := hcol_le1 3
  have hS₄_le : S₄.ncard ≤ 1 := hcol_le1 4
  have hS₅_le : S₅.ncard ≤ 1 := by
    rw [Set.ncard_le_one hS₅_fin]
    rintro ⟨n₁, m₁⟩ ⟨⟨hc₁, h2m₁⟩, hm₁⟩ ⟨n₂, m₂⟩ ⟨⟨hc₂, h2m₂⟩, hm₂⟩
    change n₁.choose m₁ = t at hc₁
    change 2 * m₁ ≤ n₁ at h2m₁
    change 5 ≤ m₁ at hm₁
    change n₂.choose m₂ = t at hc₂
    change 2 * m₂ ≤ n₂ at h2m₂
    change 5 ≤ m₂ at hm₂
    rcases lt_trichotomy m₁ m₂ with hlt' | rfl | hgt'
    · exact absurd (col_ge5_unique_collision_lt_10_pow_15 hc₁ hc₂ hm₁ hlt' h2m₁ h2m₂ hlt) hne
    · exact Prod.ext (choose_eq_imp_left_eq ht2 hc₁ hc₂) rfl
    · exact absurd (col_ge5_unique_collision_lt_10_pow_15 hc₂ hc₁ hm₂ hgt' h2m₂ h2m₁ hlt) hne
  have hsub : leftHalfSet t ⊆ (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) ∪ S₅ := by
    rintro ⟨n, m⟩ hp
    have hm1 : 1 ≤ m := (solution_bounds ht2 hp.1).1
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m) with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, h1⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h2⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h3⟩))
    · exact Or.inl (Or.inr ⟨hp, h4⟩)
    · exact Or.inr ⟨hp, h5⟩
  have hL_sum : (leftHalfSet t).ncard ≤ S₁.ncard + S₂.ncard + S₃.ncard + S₄.ncard + S₅.ncard := by
    have hf1 := (((hS₁_fin.union hS₂_fin).union hS₃_fin).union hS₄_fin).union hS₅_fin
    have h0 := Set.ncard_le_ncard hsub hf1
    have h1 := Set.ncard_union_le (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) S₅
    have h2 := Set.ncard_union_le ((S₁ ∪ S₂) ∪ S₃) S₄
    have h3 := Set.ncard_union_le (S₁ ∪ S₂) S₃
    have h4 := Set.ncard_union_le S₁ S₂
    omega
  have hL_le3 : (leftHalfSet t).ncard ≤ 3 := by
    rcases Nat.eq_zero_or_pos S₅.ncard with h5z | h5pos
    · rcases Nat.eq_zero_or_pos S₄.ncard with h4z | h4pos
      · omega
      · obtain ⟨⟨n, m⟩, ⟨⟨hch, h2m⟩, hm4⟩⟩ := (Set.ncard_pos hS₄_fin).mp h4pos
        change m = 4 at hm4
        subst hm4
        change n.choose 4 = t at hch
        change 2 * 4 ≤ n at h2m
        have h23 := col4_not_both_col2_col3 (by omega) (by omega)
        rcases h23 with hno2 | hno3
        · have hS₂_z : S₂.ncard = 0 := by
            have hempty : S₂ = ∅ := by
              ext ⟨a, b⟩
              simp only [S₂, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨hc, h2b⟩, rfl⟩
              exact hno2 a (by omega) (hc.trans hch.symm)
            rw [hempty, Set.ncard_empty]
          omega
        · have hS₃_z : S₃.ncard = 0 := by
            have hempty : S₃ = ∅ := by
              ext ⟨a, b⟩
              simp only [S₃, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨hc, h2b⟩, rfl⟩
              exact hno3 a (by omega) (hc.trans hch.symm)
            rw [hempty, Set.ncard_empty]
          omega
    · obtain ⟨⟨n, m⟩, ⟨⟨hch, h2m⟩, hm5⟩⟩ := (Set.ncard_pos hS₅_fin).mp h5pos
      change n.choose m = t at hch
      change 2 * m ≤ n at h2m
      change 5 ≤ m at hm5
      have hm26 : m ≤ 26 := col_le_26_of_lt h2m (by omega)
      have hrow := col_ge5_row_ok hm5 hm26 h2m (by omega)
      simp only [checkColGe5Row, fastChoose_eq_choose, hch, Bool.and_eq_true] at hrow
      have hsum234 : S₂.ncard + S₃.ncard + S₄.ncard ≤ 1 := atMostOneOf234_sound ht2 hrow.1
      omega
  have hmult : N t ≤ 2 * (leftHalfSet t).ncard := multiplicity_le_two_mul_leftHalf t ht2
  omega

/-- **Pure-kernel H7 certification (`K = 15`)**: for every `2 ≤ t < 10^15`,
`N(t) ≤ 8` and `N(t) = 8 ↔ t = 3003`, verified with ZERO `native_decide` and ZERO custom axioms. -/
theorem small_range_singmaster_cert :
    ∀ t : ℕ, 2 ≤ t → t < 10 ^ 15 → N t ≤ 8 ∧ (N t = 8 ↔ t = 3003) := by
  intro t ht2 hlt
  by_cases h3003 : t = 3003
  · subst h3003
    have h8 : N 3003 = 8 := multiplicity_3003
    exact ⟨by omega, by simp [h8]⟩
  · have h6 : N t ≤ 6 := multiplicity_le_six_of_lt_10_pow_15_of_ne_3003 ht2 hlt h3003
    exact ⟨by omega, ⟨fun h => by omega, fun h => absurd h h3003⟩⟩

/-- Corollary at `K = 12`: for every `2 ≤ t < 10^12`, `N(t) ≤ 8` and `N(t) = 8 ↔ t = 3003`. -/
theorem small_range_singmaster_cert_10_pow_12 :
    ∀ t : ℕ, 2 ≤ t → t < 10 ^ 12 → N t ≤ 8 ∧ (N t = 8 ↔ t = 3003) :=
  fun t ht2 hlt => small_range_singmaster_cert t ht2 (lt_trans hlt (by decide))

/-- Corollary at `K = 9`: for every `2 ≤ t < 10^9`, `N(t) ≤ 8` and `N(t) = 8 ↔ t = 3003`. -/
theorem small_range_singmaster_cert_10_pow_9 :
    ∀ t : ℕ, 2 ≤ t → t < 10 ^ 9 → N t ≤ 8 ∧ (N t = 8 ↔ t = 3003) :=
  fun t ht2 hlt => small_range_singmaster_cert t ht2 (lt_trans hlt (by decide))

end SingmastersConjecture
