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
@[expose] public section
namespace SingmastersConjecture
def fastChoose (n m : ℕ) : ℕ := n.descFactorial m / m.factorial
private lemma fastChoose_eq_choose (n m : ℕ) : fastChoose n m = n.choose m :=
  (Nat.choose_eq_descFactorial_div_factorial n m).symm
def initSqrt (a : ℕ) : ℕ :=
  if a < 4096 then 64
  else if a < 1048576 then 1024
  else if a < 268435456 then 16384
  else if a < 68719476736 then 262144
  else if a < 17592186044416 then 4194304
  else if a < 4503599627370496 then 67108864
  else 536870912
def newtonSqrtIter (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => newtonSqrtIter a k ((x + a / x) >>> 1)
def fastSqrt (a : ℕ) : ℕ :=
  let x := newtonSqrtIter a 8 (initSqrt a)
  let x := if a < x * x then x - 1 else x
  if (x + 1) * (x + 1) ≤ a then x + 1 else x
def fastSqrtCol4 (n a : ℕ) : ℕ :=
  let x0 := (577 * n * n) / 1000 + 1
  let x := newtonSqrtIter a 4 x0
  let x := if a < x * x then x - 1 else x
  if (x + 1) * (x + 1) ≤ a then x + 1 else x
def initCbrt (a : ℕ) : ℕ :=
  if a < 262144 then 64 else if a < 68719476736 then 4096 else 524288
def newtonCbrtIter (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => newtonCbrtIter a k ((2 * x + a / (x * x)) / 3)
def fastCbrt (a : ℕ) : ℕ :=
  let x := newtonCbrtIter a 12 (initCbrt a)
  let x := if a < x * x * x then x - 1 else x
  let x := if a < x * x * x then x - 1 else x
  if (x + 1) * (x + 1) * (x + 1) ≤ a then x + 1 else x
def notSqWithHint (a s : ℕ) : Bool :=
  decide (s * s < a ∧ a < (s + 1) * (s + 1))
private lemma notSqWithHint_sound {a s : ℕ} (h : notSqWithHint a s = true) (y : ℕ) : y ^ 2 ≠ a := by
  simp only [notSqWithHint, decide_eq_true_eq] at h
  intro hy; have : y * y = a := by rwa [← sq]
  have : s < y := by nlinarith
  have : y < s + 1 := by nlinarith
  omega
def notCol2 (t : ℕ) : Bool := notSqWithHint (8 * t + 1) (fastSqrt (8 * t + 1))
def notCol2FromCol4 (n t : ℕ) : Bool := notSqWithHint (8 * t + 1) (fastSqrtCol4 n (8 * t + 1))
private lemma notCol2_of_notSq {t s : ℕ} (ht : 1 ≤ t)
    (h : notSqWithHint (8 * t + 1) s = true) (n : ℕ) (hn : 2 ≤ n) : n.choose 2 ≠ t := fun hch => by
  obtain ⟨y, hy⟩ := (triangular_iff_eight_mul_add_one_sq t ht).mp ⟨n, hn, hch⟩
  exact notSqWithHint_sound h y hy.symm
def notCol3WithHint (t r : ℕ) : Bool :=
  decide (2 ≤ r ∧ r * (r - 1) * (r - 2) < 6 * t ∧ 6 * t < (r + 1) * r * (r - 1))
def notCol3 (t : ℕ) : Bool :=
  let r := fastCbrt (6 * t) + 1
  notCol3WithHint t r || notCol3WithHint t (r - 1) || notCol3WithHint t (r + 1)
private lemma notCol3WithHint_sound {t r : ℕ} (h : notCol3WithHint t r = true)
    (n : ℕ) (_ : 3 ≤ n) : n.choose 3 ≠ t := by
  simp only [notCol3WithHint, decide_eq_true_eq] at h
  rcases h with ⟨hr2, hlo, hhi⟩
  intro hch
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.mul_one, Nat.factorial_succ, Nat.factorial_zero, hch] at hdesc
  have heq : n * (n - 1) * (n - 2) = 6 * t := by
    linarith [show (n - 2) * ((n - 1) * n) = n * (n - 1) * (n - 2) by ring]
  have mono {a b : ℕ} (hab : a ≤ b) : a * (a - 1) * (a - 2) ≤ b * (b - 1) * (b - 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hab (by omega)) (by omega)
  rcases le_or_gt n r with hle | hgt
  · have := mono hle; omega
  · have hm := mono (by omega : r + 1 ≤ n)
    rw [show r + 1 - 1 = r by omega, show r + 1 - 2 = r - 1 by omega] at hm; omega
private lemma notCol3_sound {t : ℕ} (h : notCol3 t = true) : ∀ n : ℕ, 3 ≤ n → n.choose 3 ≠ t := by
  simp only [notCol3, Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  exacts [notCol3WithHint_sound h1, notCol3WithHint_sound h2, notCol3WithHint_sound h3]
def notCol4 (t : ℕ) : Bool :=
  let a := 24 * t + 1
  let z := fastSqrt a
  notSqWithHint a z || (decide (z * z = a) && notSqWithHint (4 * z + 5) (fastSqrt (4 * z + 5)))
private lemma notCol4_sound {t : ℕ} (h : notCol4 t = true) (n : ℕ) (hn : 4 ≤ n) :
    n.choose 4 ≠ t := by
  simp only [notCol4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hch
  set z := n * n + 1 - 3 * n
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.mul_one, Nat.factorial_succ, Nat.factorial_zero, hch] at hdesc
  have hzZ : (z : ℤ) = (n : ℤ) ^ 2 - 3 * n + 1 := by
    simp only [z, Nat.cast_sub (by nlinarith : 3 * n ≤ n * n + 1)]; push_cast; ring
  have hZ : (((n - 3) * ((n - 2) * ((n - 1) * n)) : ℕ) : ℤ) = 24 * t := by exact_mod_cast hdesc
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hZ
  push_cast at hZ
  have h1 : z ^ 2 = 24 * t + 1 := by
    exact_mod_cast (show (z : ℤ) ^ 2 = 24 * t + 1 by
      rw [hzZ]; linarith [show ((n : ℤ) ^ 2 - 3 * n + 1) ^ 2 =
        (n - 3) * ((n - 2) * ((n - 1) * n)) + 1 by ring])
  have h2 : (2 * n - 3) ^ 2 = 4 * z + 5 := by
    exact_mod_cast (show ((2 * n - 3 : ℕ) : ℤ) ^ 2 = 4 * z + 5 by
      rw [Nat.cast_sub (by omega), hzZ]; push_cast; ring)
  rcases h with hnsq | ⟨hzeq, hnsq2⟩
  · exact notSqWithHint_sound hnsq z h1
  · have hzz : fastSqrt (24 * t + 1) = z := by
      have : fastSqrt (24 * t + 1) * fastSqrt (24 * t + 1) = z * z := by rw [hzeq, ← sq, h1]
      nlinarith
    exact notSqWithHint_sound (hzz ▸ hnsq2) (2 * n - 3) h2
def atMostOneOf234 (t : ℕ) : Bool :=
  if notCol2 t then notCol3 t || notCol4 t else notCol3 t && notCol4 t
private lemma col_ncard_le_one {t : ℕ} (ht : 2 ≤ t) (k : ℕ) :
    {p ∈ leftHalfSet t | p.2 = k}.ncard ≤ 1 := by
  rw [Set.ncard_le_one ((leftHalfSet_finite ht).subset fun _ hp => hp.1)]
  rintro ⟨n₁, m₁⟩ ⟨⟨hc₁, _⟩, rfl⟩ ⟨n₂, m₂⟩ ⟨⟨hc₂, _⟩, hm₂⟩
  exact Prod.ext (choose_eq_imp_left_eq ht hc₁ (hm₂ ▸ hc₂)) hm₂.symm
private lemma col_ncard_eq_zero {t k : ℕ} (hno : ∀ n, 2 * k ≤ n → n.choose k ≠ t) :
    {p ∈ leftHalfSet t | p.2 = k}.ncard = 0 := by
  suffices {p ∈ leftHalfSet t | p.2 = k} = ∅ by rw [this, Set.ncard_empty]
  ext ⟨n, m⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hch, h2m⟩, rfl⟩; exact hno n h2m hch
private lemma atMostOneOf234_sound {t : ℕ} (ht : 2 ≤ t) (h : atMostOneOf234 t = true) :
    {p ∈ leftHalfSet t | p.2 = 2}.ncard + {p ∈ leftHalfSet t | p.2 = 3}.ncard +
      {p ∈ leftHalfSet t | p.2 = 4}.ncard ≤ 1 := by
  have h2le := col_ncard_le_one ht 2
  have h3le := col_ncard_le_one ht 3
  have h4le := col_ncard_le_one ht 4
  unfold atMostOneOf234 at h
  split_ifs at h with h2
  · have h2z := col_ncard_eq_zero (t := t) (k := 2) fun n hn =>
      notCol2_of_notSq (by omega) h2 n (by omega)
    rcases Bool.or_eq_true_iff.mp h with h3 | h4
    · have := col_ncard_eq_zero (t := t) (k := 3) fun n hn => notCol3_sound h3 n (by omega); omega
    · have := col_ncard_eq_zero (t := t) (k := 4) fun n hn => notCol4_sound h4 n (by omega); omega
  · obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h
    have := col_ncard_eq_zero (t := t) (k := 3) fun n hn => notCol3_sound h3 n (by omega)
    have := col_ncard_eq_zero (t := t) (k := 4) fun n hn => notCol4_sound h4 n (by omega)
    omega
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
  | _ + 1, _, 0, _, _, _, _ => by omega
  | _ + 1, n₀, 1, h, n, _, _ => by rwa [show n = n₀ by omega]
  | d + 1, n₀, steps + 2, h, n, hlo, hhi => by
    simp only [checkRangeTree, Bool.and_eq_true] at h
    by_cases hlt : n < n₀ + (steps + 2) / 2
    · exact checkRangeTree_sound pred d n₀ _ h.1 n hlo hlt
    · exact checkRangeTree_sound pred d _ _ h.2 n (by omega) (by omega)
def bsearchNotInCol (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | d + 1, lo, hi, t =>
    if hi ≤ lo + 1 then decide (fastChoose lo m < t ∧ t < fastChoose (lo + 1) m)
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
      · have := Nat.choose_le_choose m hle; omega
      · have := Nat.choose_le_choose m (by omega : lo + 1 ≤ n); omega
    · exact bsearchNotInCol_sound m d ((lo + hi) >>> 1) hi t h
    · exact bsearchNotInCol_sound m d lo ((lo + hi) >>> 1) t h
def notInCol (m nEnd t : ℕ) : Bool :=
  decide (t < fastChoose (2 * m) m) || bsearchNotInCol m 14 (2 * m) nEnd t
private lemma notInCol_sound {m nEnd t : ℕ} (h : notInCol m nEnd t = true)
    (n : ℕ) (hn : 2 * m ≤ n) : n.choose m ≠ t := by
  simp only [notInCol, Bool.or_eq_true, decide_eq_true_eq, fastChoose_eq_choose] at h
  rcases h with hlt | hbs
  · have := Nat.choose_le_choose m hn; omega
  · exact bsearchNotInCol_sound m 14 (2 * m) nEnd t hbs n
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
def notInCols5To (t : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => if m < 5 then true else notInCol m (colEnd15 m) t && notInCols5To t m
private lemma notInCols5To_sound {t : ℕ} :
    ∀ (m₂ : ℕ), notInCols5To t m₂ = true →
      ∀ m₁ n₁ : ℕ, 5 ≤ m₁ → m₁ < m₂ → 2 * m₁ ≤ n₁ → n₁.choose m₁ ≠ t
  | 0, _, _, _, _, hlt, _ => by omega
  | m + 1, h, m₁, n₁, hm5, hlt, h2m₁ => by
    simp only [notInCols5To] at h; split_ifs at h with hmlt
    · omega
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · exact notInCol_sound h1 n₁ h2m₁
      · exact notInCols5To_sound m h2 m₁ n₁ hm5 hlt' h2m₁
def checkColGe5Row (m n : ℕ) : Bool :=
  let t := fastChoose n m
  atMostOneOf234 t && (decide (t = 3003) || notInCols5To t m)
def checkCol4Row (n : ℕ) : Bool :=
  let c := n * (n - 1) * (n - 2) * (n - 3) / 24
  notCol2FromCol4 n c || notCol3 c
private def chkSpan (f : ℕ → Bool) (a b : ℕ) : Bool := checkRangeTree f 12 a (b - a)
private lemma chkSpan_sound {f : ℕ → Bool} {a b n : ℕ} (h : chkSpan f a b = true)
    (ha : a ≤ n) (hb : n < b) : f n = true :=
  checkRangeTree_sound f 12 a (b - a) h n ha (by omega)
private lemma col4_s0 : chkSpan checkCol4Row 8 1560 = true := by decide
private lemma col4_s1 : chkSpan checkCol4Row 1560 3120 = true := by decide
private lemma col4_s2 : chkSpan checkCol4Row 3120 4680 = true := by decide
private lemma col4_s3 : chkSpan checkCol4Row 4680 6240 = true := by decide
private lemma col4_s4 : chkSpan checkCol4Row 6240 7800 = true := by decide
private lemma col4_s5 : chkSpan checkCol4Row 7800 9360 = true := by decide
private lemma col4_s6 : chkSpan checkCol4Row 9360 10920 = true := by decide
private lemma col4_s7 : chkSpan checkCol4Row 10920 12449 = true := by decide
private lemma col4_not_both_col2_col3 {n : ℕ} (hn : 8 ≤ n) (hlt : n.choose 4 < 10 ^ 15) :
    (∀ a : ℕ, 2 ≤ a → a.choose 2 ≠ n.choose 4) ∨
    (∀ b : ℕ, 3 ≤ b → b.choose 3 ≠ n.choose 4) := by
  have hlt_end : n < 12449 := by
    by_contra hge
    have h1 : 10 ^ 15 ≤ (12449 : ℕ).choose 4 := by rw [← fastChoose_eq_choose]; decide
    have := Nat.choose_le_choose 4 (by omega : 12449 ≤ n); omega
  have hrow : checkCol4Row n = true := by
    by_cases h0 : n < 1560; · exact chkSpan_sound col4_s0 hn h0
    by_cases h1 : n < 3120; · exact chkSpan_sound col4_s1 (by omega) h1
    by_cases h2 : n < 4680; · exact chkSpan_sound col4_s2 (by omega) h2
    by_cases h3 : n < 6240; · exact chkSpan_sound col4_s3 (by omega) h3
    by_cases h4 : n < 7800; · exact chkSpan_sound col4_s4 (by omega) h4
    by_cases h5 : n < 9360; · exact chkSpan_sound col4_s5 (by omega) h5
    by_cases h6 : n < 10920; · exact chkSpan_sound col4_s6 (by omega) h6
    exact chkSpan_sound col4_s7 (by omega) hlt_end
  have hc4 : n * (n - 1) * (n - 2) * (n - 3) / 24 = n.choose 4 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      Nat.mul_one, Nat.factorial_succ, Nat.factorial_zero]
    congr 1; ring
  simp only [checkCol4Row, hc4, Bool.or_eq_true] at hrow
  exact hrow.imp (notCol2_of_notSq (Nat.choose_pos (by omega))) notCol3_sound
private lemma col_le_26_of_lt {n m : ℕ} (h2m : 2 * m ≤ n) (hlt : n.choose m < 10 ^ 15) :
    m ≤ 26 := by
  by_contra hgt
  have hm27 : 27 ≤ m := by omega
  have h1 : 10 ^ 15 ≤ (54 : ℕ).choose 27 := by rw [← fastChoose_eq_choose]; decide
  have h2 : (54 : ℕ).choose 27 ≤ (2 * m).choose 27 := Nat.choose_le_choose 27 (by omega)
  have h3 : (2 * m).choose 27 ≤ (2 * m).choose m := by
    rcases eq_or_lt_of_le hm27 with rfl | hlt'
    · exact le_rfl
    · exact (choose_strictMono_right_half hlt' le_rfl).le
  have := Nat.choose_le_choose m h2m; omega
private def chkCols (a b : ℕ) : Bool :=
  (List.range b).all fun m => decide (m < a) || chkSpan (checkColGe5Row m) (2 * m) (colEnd15 m)
private lemma chkCols_sound {a b m n : ℕ} (h : chkCols a b = true)
    (ha : a ≤ m) (hb : m < b) (hlo : 2 * m ≤ n) (hhi : n < colEnd15 m) :
    checkColGe5Row m n = true := by
  have hm := List.all_eq_true.mp h m (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
  exact chkSpan_sound (hm.resolve_left (by omega)) hlo hhi
private lemma colEnd15_ok :
    (List.range 27).all (fun m =>
      decide (m < 5 ∨ 10 ^ 15 ≤ fastChoose (colEnd15 m) m)) = true := by decide
private lemma col5_s0 : chkSpan (checkColGe5Row 5) 10 900 = true := by decide
private lemma col5_s1 : chkSpan (checkColGe5Row 5) 900 1750 = true := by decide
private lemma col5_s2 : chkSpan (checkColGe5Row 5) 1750 2608 = true := by decide
private lemma col6_s0 : chkSpan (checkColGe5Row 6) 12 480 = true := by decide
private lemma col6_s1 : chkSpan (checkColGe5Row 6) 480 950 = true := by decide
private lemma col7_s : chkCols 7 8 = true := by decide
private lemma col8_9 : chkCols 8 10 = true := by decide
private lemma col10_13 : chkCols 10 14 = true := by decide
private lemma col14_26 : chkCols 14 27 = true := by decide
private lemma col_ge5_row_ok {n m : ℕ} (hm5 : 5 ≤ m) (hm26 : m ≤ 26)
    (h2m : 2 * m ≤ n) (hlt : n.choose m < 10 ^ 15) : checkColGe5Row m n = true := by
  have hn_lt : n < colEnd15 m := by
    have hge := (of_decide_eq_true
      (List.all_eq_true.mp colEnd15_ok m (List.mem_range.mpr (by omega)))).resolve_left (by omega)
    rw [fastChoose_eq_choose] at hge
    by_contra hc; have := Nat.choose_le_choose m (Nat.le_of_not_lt hc); omega
  rcases (by omega : m = 5 ∨ m = 6 ∨ m = 7 ∨ (8 ≤ m ∧ m < 10) ∨ (10 ≤ m ∧ m < 14) ∨ 14 ≤ m) with
    rfl | rfl | rfl | ⟨h8, h10⟩ | ⟨h10, h14⟩ | h14
  · by_cases h0 : n < 900; · exact chkSpan_sound col5_s0 h2m h0
    by_cases h1 : n < 1750; · exact chkSpan_sound col5_s1 (by omega) h1
    exact chkSpan_sound col5_s2 (by omega) hn_lt
  · by_cases h0 : n < 480; · exact chkSpan_sound col6_s0 h2m h0
    exact chkSpan_sound col6_s1 (by omega) hn_lt
  · exact chkCols_sound col7_s le_rfl (by omega) h2m hn_lt
  · exact chkCols_sound col8_9 h8 h10 h2m hn_lt
  · exact chkCols_sound col10_13 h10 h14 h2m hn_lt
  · exact chkCols_sound col14_26 h14 (by omega) h2m hn_lt
theorem col_ge5_unique_collision_lt_10_pow_15 {t n₁ m₁ n₂ m₂ : ℕ}
    (h1 : n₁.choose m₁ = t) (h2 : n₂.choose m₂ = t)
    (hm1 : 5 ≤ m₁) (hmlt : m₁ < m₂) (h2m1 : 2 * m₁ ≤ n₁) (h2m2 : 2 * m₂ ≤ n₂)
    (hlt : t < 10 ^ 15) : t = 3003 := by
  have hrow := col_ge5_row_ok (by omega) (col_le_26_of_lt h2m2 (by omega)) h2m2 (by omega)
  simp only [checkColGe5Row, fastChoose_eq_choose, h2, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hrow
  exact hrow.2.resolve_right fun hnot => notInCols5To_sound m₂ hnot m₁ n₁ hm1 hmlt h2m1 h1
theorem multiplicity_le_six_of_lt_10_pow_15_of_ne_3003 {t : ℕ}
    (ht2 : 2 ≤ t) (hlt : t < 10 ^ 15) (hne : t ≠ 3003) : N t ≤ 6 := by
  have hLfin := leftHalfSet_finite ht2
  let C (k : ℕ) : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 = k}
  set S₅ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | 5 ≤ p.2}
  have hcF (k : ℕ) : (C k).Finite := hLfin.subset fun _ h => h.1
  have hS₅_fin : S₅.Finite := hLfin.subset fun _ h => h.1
  have h1le : (C 1).ncard ≤ 1 := col_ncard_le_one ht2 1
  have h2le : (C 2).ncard ≤ 1 := col_ncard_le_one ht2 2
  have h3le : (C 3).ncard ≤ 1 := col_ncard_le_one ht2 3
  have h4le : (C 4).ncard ≤ 1 := col_ncard_le_one ht2 4
  have hS₅_le : S₅.ncard ≤ 1 := by
    rw [Set.ncard_le_one hS₅_fin]
    rintro ⟨n₁, m₁⟩ ⟨⟨hc₁, h2m₁⟩, hm₁⟩ ⟨n₂, m₂⟩ ⟨⟨hc₂, h2m₂⟩, hm₂⟩
    dsimp only at hc₁ h2m₁ hm₁ hc₂ h2m₂ hm₂
    rcases lt_trichotomy m₁ m₂ with hlt' | rfl | hgt'
    · exact absurd (col_ge5_unique_collision_lt_10_pow_15 hc₁ hc₂ hm₁ hlt' h2m₁ h2m₂ hlt) hne
    · exact Prod.ext (choose_eq_imp_left_eq ht2 hc₁ hc₂) rfl
    · exact absurd (col_ge5_unique_collision_lt_10_pow_15 hc₂ hc₁ hm₂ hgt' h2m₂ h2m₁ hlt) hne
  have hsub : leftHalfSet t ⊆ (((C 1 ∪ C 2) ∪ C 3) ∪ C 4) ∪ S₅ := fun ⟨_, m⟩ hp => by
    have := (solution_bounds ht2 hp.1).1
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m) with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, h1⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h2⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h3⟩))
    · exact Or.inl (Or.inr ⟨hp, h4⟩)
    · exact Or.inr ⟨hp, h5⟩
  have hL_sum : (leftHalfSet t).ncard ≤
      (C 1).ncard + (C 2).ncard + (C 3).ncard + (C 4).ncard + S₅.ncard := by
    have := Set.ncard_le_ncard hsub
      ((((hcF 1).union (hcF 2)).union (hcF 3)).union (hcF 4) |>.union hS₅_fin)
    have := Set.ncard_union_le (((C 1 ∪ C 2) ∪ C 3) ∪ C 4) S₅
    have := Set.ncard_union_le ((C 1 ∪ C 2) ∪ C 3) (C 4)
    have := Set.ncard_union_le (C 1 ∪ C 2) (C 3)
    have := Set.ncard_union_le (C 1) (C 2)
    omega
  have hL_le3 : (leftHalfSet t).ncard ≤ 3 := by
    rcases Nat.eq_zero_or_pos S₅.ncard with h5z | h5pos
    · rcases Nat.eq_zero_or_pos (C 4).ncard with h4z | h4pos
      · omega
      · obtain ⟨⟨n, m⟩, ⟨⟨hch, h2m⟩, rfl⟩⟩ := (Set.ncard_pos (hcF 4)).mp h4pos
        dsimp only at hch h2m
        rcases col4_not_both_col2_col3 (by omega) (by omega) with hno2 | hno3
        · have : (C 2).ncard = 0 := col_ncard_eq_zero fun a ha => by
            have := hno2 a (by omega); rwa [hch] at this
          omega
        · have : (C 3).ncard = 0 := col_ncard_eq_zero fun a ha => by
            have := hno3 a (by omega); rwa [hch] at this
          omega
    · obtain ⟨⟨n, m⟩, ⟨⟨hch, h2m⟩, hm5⟩⟩ := (Set.ncard_pos hS₅_fin).mp h5pos
      dsimp only at hch h2m hm5
      have hrow := col_ge5_row_ok hm5 (col_le_26_of_lt h2m (by omega)) h2m (by omega)
      simp only [checkColGe5Row, fastChoose_eq_choose, hch, Bool.and_eq_true] at hrow
      have : (C 2).ncard + (C 3).ncard + (C 4).ncard ≤ 1 := atMostOneOf234_sound ht2 hrow.1
      omega
  have := multiplicity_le_two_mul_leftHalf t ht2; omega
theorem small_range_singmaster_cert :
    ∀ t : ℕ, 2 ≤ t → t < 10 ^ 15 → N t ≤ 8 ∧ (N t = 8 ↔ t = 3003) := by
  intro t ht2 hlt
  by_cases h3 : t = 3003
  · subst h3; have h8 := multiplicity_3003; exact ⟨by omega, by simp [h8]⟩
  · have h6 := multiplicity_le_six_of_lt_10_pow_15_of_ne_3003 ht2 hlt h3
    exact ⟨by omega, ⟨fun _ => by omega, fun h => absurd h h3⟩⟩
theorem small_range_singmaster_cert_10_pow_12 :
    ∀ t : ℕ, 2 ≤ t → t < 10 ^ 12 → N t ≤ 8 ∧ (N t = 8 ↔ t = 3003) :=
  fun t ht2 hlt => small_range_singmaster_cert t ht2 (lt_trans hlt (by decide))
theorem small_range_singmaster_cert_10_pow_9 :
    ∀ t : ℕ, 2 ≤ t → t < 10 ^ 9 → N t ≤ 8 ∧ (N t = 8 ↔ t = 3003) :=
  fun t ht2 hlt => small_range_singmaster_cert t ht2 (lt_trans hlt (by decide))
end SingmastersConjecture
