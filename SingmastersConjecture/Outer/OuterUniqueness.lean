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
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Outer Uniqueness (H1), Conditional Strong Singmaster (H2), and Uniform Height Bounds (H8)

This module formalizes three conditional reductions to Singmaster's conjecture on top of the
unconditional MRSTT interior bound exported by `SingmastersConjecture.Outer.Basic`:

1. **H1 (`OuterUniquenessAt`, `SharpOuterUniquenessAt`)**: asymptotic or sharp outer uniqueness at
   any `ε ∈ (0, 1)` implies `N(t) ≤ 8` for all sufficiently large `t`.
2. **H2 (`H2a`, `H2b`)**: if the only triangular binomial coefficients in columns `m ≥ 3` are the
   eight known sporadic points and the only collisions among columns `3 ≤ m < m'` belong to the
   Lind–Singmaster infinite family, then `N(t) ≤ 8` for all `t ≥ 2` with equality iff `t = 3003`.
3. **H8 (`UniformCollisionHeightBound`, `PairwiseFiniteness`)**: a uniform collision height bound
   `log n' ≤ (log m')^(3/2 - δ)` (`0 < δ < 1/2`) together with pairwise finiteness of fixed-column
   collisions implies `OuterUniquenessAt ((3/2 - δ)⁻¹ - 2/3)` and hence `N(t) ≤ 8` eventually.
-/

@[expose] public section

namespace SingmastersConjecture

/-! ## Section 1: Outer Uniqueness (H1) -/

/-- Asymptotic outer uniqueness (H1) at exponent parameter `ε`: for all sufficiently large `t`,
there is at most one left-half outer representation `(n, m)` of `t`. -/
def OuterUniquenessAt (ε : ℝ) : Prop :=
  ∃ T₀ : ℕ, ∀ t ≥ T₀, outerLeftCount ε t ≤ 1

/-- Sharp outer uniqueness (H1) at exponent parameter `ε`: for every `t > 24310`, there is at most
one left-half outer representation `(n, m)` of `t`. -/
def SharpOuterUniquenessAt (ε : ℝ) : Prop :=
  ∀ t > 24310, outerLeftCount ε t ≤ 1

/-- Sharp outer uniqueness implies asymptotic outer uniqueness (with threshold `T₀ = 24311`). -/
theorem outerUniquenessAt_of_sharpOuterUniquenessAt {ε : ℝ} (h : SharpOuterUniquenessAt ε) :
    OuterUniquenessAt ε :=
  ⟨24311, fun t ht => h t (by omega)⟩

/-- Conditional Singmaster bound from H1 at a fixed `ε ∈ (0, 1)`:
`OuterUniquenessAt ε` implies `N(t) ≤ 8` for all sufficiently large `t`. -/
theorem singmaster_eventually_le_eight_of_outerUniquenessAt
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (h : OuterUniquenessAt ε) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 8 := by
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outer ε hε0 hε1
  obtain ⟨T₀, hT₀⟩ := h
  refine ⟨max T₁ T₀, fun t ht => ?_⟩
  have h1 : N t ≤ 6 + 2 * outerLeftCount ε t := hT₁ t (le_trans (le_max_left _ _) ht)
  have h2 : outerLeftCount ε t ≤ 1 := hT₀ t (le_trans (le_max_right _ _) ht)
  omega

/-- Conditional Singmaster bound from H1 (existential form): if `OuterUniquenessAt ε` holds for
some `ε ∈ (0, 1)`, then `N(t) ≤ 8` for all sufficiently large `t`. -/
theorem singmaster_eventually_le_eight_of_outerUniqueness :
    (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ OuterUniquenessAt ε) → ∃ T : ℕ, ∀ t ≥ T, N t ≤ 8 := by
  rintro ⟨ε, hε0, hε1, h⟩
  exact singmaster_eventually_le_eight_of_outerUniquenessAt ε hε0 hε1 h

/-- Conditional Singmaster bound from sharp H1 at a fixed `ε ∈ (0, 1)`. -/
theorem singmaster_eventually_le_eight_of_sharpOuterUniquenessAt
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (h : SharpOuterUniquenessAt ε) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 8 :=
  singmaster_eventually_le_eight_of_outerUniquenessAt ε hε0 hε1
    (outerUniquenessAt_of_sharpOuterUniquenessAt h)

/-! ## Section 2: Conditional Strong Singmaster from H2 -/

/-- Row coordinate `n_i = F_{2i+2} · F_{2i+3}` of the `i`-th Lind–Singmaster collision. -/
def lindSingmasterN (i : ℕ) : ℕ :=
  Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3)

/-- Column coordinate `m_i = F_{2i} · F_{2i+3}` of the `i`-th Lind–Singmaster collision. -/
def lindSingmasterM (i : ℕ) : ℕ :=
  Nat.fib (2 * i) * Nat.fib (2 * i + 3)

/-- Value of `lindSingmasterN` at `i = 1`. -/
theorem lindSingmasterN_one : lindSingmasterN 1 = 15 := by decide

/-- Value of `lindSingmasterM` at `i = 1`. -/
theorem lindSingmasterM_one : lindSingmasterM 1 = 5 := by decide

/-- Value of `lindSingmasterN` at `i = 2`. -/
theorem lindSingmasterN_two : lindSingmasterN 2 = 104 := by decide

/-- Value of `lindSingmasterM` at `i = 2`. -/
theorem lindSingmasterM_two : lindSingmasterM 2 = 39 := by decide

/-- `lindSingmasterN` is strictly increasing on `ℕ`. -/
theorem lindSingmasterN_strictMono : StrictMono lindSingmasterN := by
  intro i j hij
  have h1 : Nat.fib (2 * i + 2) < Nat.fib (2 * j + 2) :=
    (Nat.fib_lt_fib (by omega)).mpr (by omega)
  have h2 : Nat.fib (2 * i + 3) < Nat.fib (2 * j + 3) :=
    (Nat.fib_lt_fib (by omega)).mpr (by omega)
  calc lindSingmasterN i
      ≤ Nat.fib (2 * i + 2) * Nat.fib (2 * j + 3) := Nat.mul_le_mul_left _ h2.le
    _ < lindSingmasterN j := Nat.mul_lt_mul_of_pos_right h1 (Nat.zero_lt_of_lt h2)

/-- `lindSingmasterN` is injective. -/
theorem lindSingmasterN_injective : Function.Injective lindSingmasterN :=
  lindSingmasterN_strictMono.injective

/-- `lindSingmasterM` is strictly increasing on `ℕ`. -/
theorem lindSingmasterM_strictMono : StrictMono lindSingmasterM := by
  intro i j hij
  have h2 : Nat.fib (2 * i + 3) < Nat.fib (2 * j + 3) :=
    (Nat.fib_lt_fib (by omega)).mpr (by omega)
  have h1 : Nat.fib (2 * i) < Nat.fib (2 * j) := by
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.mul_zero, Nat.fib_zero]
      exact Nat.fib_pos.mpr (by omega)
    · exact (Nat.fib_lt_fib (by omega)).mpr (by omega)
  calc lindSingmasterM i
      ≤ Nat.fib (2 * i) * Nat.fib (2 * j + 3) := Nat.mul_le_mul_left _ h2.le
    _ < lindSingmasterM j := Nat.mul_lt_mul_of_pos_right h1 (Nat.zero_lt_of_lt h2)

/-- `lindSingmasterM` is injective. -/
theorem lindSingmasterM_injective : Function.Injective lindSingmasterM :=
  lindSingmasterM_strictMono.injective

/-- Hypothesis H2(a): for `3 ≤ m ≤ n / 2`, `8 * C(n, m) + 1` is a perfect square only at
the eight known sporadic left-half points. -/
def H2a : Prop :=
  ∀ n m : ℕ, 3 ≤ m → 2 * m ≤ n →
    (∃ y : ℕ, 8 * n.choose m + 1 = y ^ 2) →
    (n, m) ∈ ({(10, 3), (22, 3), (36, 3), (10, 4),
      (15, 5), (19, 5), (14, 6), (17, 8)} : Set (ℕ × ℕ))

/-- Hypothesis H2(b): every left-half collision `C(n, m) = C(n', m')` with `3 ≤ m < m'`
belongs to the Lind–Singmaster infinite family. -/
def H2b : Prop :=
  ∀ n m n' m' : ℕ, 3 ≤ m → m < m' → 2 * m ≤ n → 2 * m' ≤ n' →
    n.choose m = n'.choose m' →
    ∃ i : ℕ, 1 ≤ i ∧
      (n, m) = (lindSingmasterN i, lindSingmasterM i) ∧
      (n', m') = (lindSingmasterN i - 1, lindSingmasterM i + 1)

/-- Unconditional lower bound `8 ≤ N 3003` witnessed by its 4 strict left-half representations
`(3003, 1), (78, 2), (15, 5), (14, 6)` and their reflections. -/
theorem eight_le_multiplicity_3003 : 8 ≤ N 3003 := by
  let S : Finset (ℕ × ℕ) := {(3003, 1), (78, 2), (15, 5), (14, 6)}
  have hS_card : S.card = 4 := by decide
  have hS : ∀ p ∈ (S : Set (ℕ × ℕ)), p.1.choose p.2 = 3003 ∧ 2 * p.2 < p.1 := by
    intro p hp
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨Nat.choose_one_right 3003, by decide⟩
    · exact ⟨by rw [Nat.choose_two_right]; decide, by decide⟩
    · exact ⟨by rw [Nat.choose_eq_descFactorial_div_factorial]; decide, by decide⟩
    · exact ⟨by rw [Nat.choose_eq_descFactorial_div_factorial]; decide, by decide⟩
  have hle := two_mul_ncard_le_multiplicity_of_strictLeft (by decide : 2 ≤ 3003) hS
  rw [Set.ncard_coe_finset, hS_card] at hle
  exact hle

private lemma ncard_leftHalf_col_le_one {t : ℕ} (ht : 2 ≤ t) (k : ℕ) :
    {p ∈ leftHalfSet t | p.2 = k}.ncard ≤ 1 := by
  have hfin : {p ∈ leftHalfSet t | p.2 = k}.Finite :=
    (leftHalfSet_finite ht).subset fun _ hp => hp.1
  rw [Set.ncard_le_one hfin]
  rintro ⟨n₁, m₁⟩ ⟨⟨h₁, _⟩, hm₁⟩ ⟨n₂, m₂⟩ ⟨⟨h₂, _⟩, hm₂⟩
  dsimp only at hm₁ hm₂
  subst hm₁
  subst hm₂
  exact Prod.ext (choose_eq_imp_left_eq ht h₁ h₂) rfl

private lemma no_two_larger_in_S3 (hb : H2b) {t n₀ m₀ n₁ m₁ n₂ m₂ : ℕ}
    (hm₀ : 3 ≤ m₀) (h2m₀ : 2 * m₀ ≤ n₀) (h2m₁ : 2 * m₁ ≤ n₁) (h2m₂ : 2 * m₂ ≤ n₂)
    (h0 : n₀.choose m₀ = t) (h1 : n₁.choose m₁ = t) (h2 : n₂.choose m₂ = t)
    (h01 : m₀ < m₁) (h02 : m₀ < m₂) (h12 : m₁ ≠ m₂) : False := by
  obtain ⟨i, _, hi0, hi1⟩ := hb n₀ m₀ n₁ m₁ hm₀ h01 h2m₀ h2m₁ (h0.trans h1.symm)
  obtain ⟨j, _, hj0, hj2⟩ := hb n₀ m₀ n₂ m₂ hm₀ h02 h2m₀ h2m₂ (h0.trans h2.symm)
  have hni : lindSingmasterN i = lindSingmasterN j := by
    have h1' : n₀ = lindSingmasterN i := congr_arg Prod.fst hi0
    have h2' : n₀ = lindSingmasterN j := congr_arg Prod.fst hj0
    omega
  have hij : i = j := lindSingmasterN_injective hni
  subst hij
  have hm1' : m₁ = lindSingmasterM i + 1 := congr_arg Prod.snd hi1
  have hm2' : m₂ = lindSingmasterM i + 1 := congr_arg Prod.snd hj2
  omega

private lemma exists_sq_of_choose_two {k t : ℕ} (hk : 1 ≤ k) (h : k.choose 2 = t) :
    ∃ y : ℕ, 8 * t + 1 = y ^ 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (k' + 1) 2
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.mul_one, Nat.factorial_two, h] at hdesc
  refine ⟨2 * k' + 1, ?_⟩
  calc 8 * t + 1 = 4 * (2 * t) + 1 := by ring
    _ = 4 * (k' * (k' + 1)) + 1 := by rw [← hdesc]
    _ = (2 * k' + 1) ^ 2 := by ring

private def h2aPointOfVal (t : ℕ) : ℕ × ℕ :=
  if t = 120 then (10, 3)
  else if t = 1540 then (22, 3)
  else if t = 7140 then (36, 3)
  else if t = 210 then (10, 4)
  else if t = 11628 then (19, 5)
  else (17, 8)

private lemma h2a_eq_pointOfVal_of_ne_3003 {n m : ℕ}
    (h : (n, m) ∈ ({(10, 3), (22, 3), (36, 3), (10, 4),
      (15, 5), (19, 5), (14, 6), (17, 8)} : Set (ℕ × ℕ)))
    (hne : n.choose m ≠ 3003) :
    (n, m) = h2aPointOfVal (n.choose m) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hc : (10 : ℕ).choose 3 = 120 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    rw [hc]; decide
  · have hc : (22 : ℕ).choose 3 = 1540 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    rw [hc]; decide
  · have hc : (36 : ℕ).choose 3 = 7140 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    rw [hc]; decide
  · have hc : (10 : ℕ).choose 4 = 210 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    rw [hc]; decide
  · have hc : (15 : ℕ).choose 5 = 3003 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    exact absurd hc hne
  · have hc : (19 : ℕ).choose 5 = 11628 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    rw [hc]; decide
  · have hc : (14 : ℕ).choose 6 = 3003 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    exact absurd hc hne
  · have hc : (17 : ℕ).choose 8 = 24310 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    rw [hc]; decide

/-- Conditional strong Singmaster conjecture from H2: `H2a` and `H2b` together imply
`N(t) ≤ 8` for all `t ≥ 2`, with equality if and only if `t = 3003`. -/
theorem singmaster_strong_of_H2 (ha : H2a) (hb : H2b) :
    ∀ t ≥ 2, N t ≤ 8 ∧ (N t = 8 ↔ t = 3003) := by
  intro t ht
  set S₁ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 = 1}
  set S₂ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 = 2}
  set S₃ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | 3 ≤ p.2}
  have hLfin : (leftHalfSet t).Finite := leftHalfSet_finite ht
  have hS₁_fin : S₁.Finite := hLfin.subset fun _ hp => hp.1
  have hS₂_fin : S₂.Finite := hLfin.subset fun _ hp => hp.1
  have hS₃_fin : S₃.Finite := hLfin.subset fun _ hp => hp.1
  have hS₁_card : S₁.ncard ≤ 1 := ncard_leftHalf_col_le_one ht 1
  have hS₂_card : S₂.ncard ≤ 1 := ncard_leftHalf_col_le_one ht 2
  have hS₃_card : S₃.ncard ≤ 2 := by
    by_contra hgt
    have h2lt : 2 < S₃.ncard := Nat.lt_of_not_ge hgt
    obtain ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩, ⟨n₃, m₃⟩, h1, h2, h3, h12, h13, h23⟩ :=
      (Set.two_lt_ncard_iff hS₃_fin).mp h2lt
    rcases h1 with ⟨⟨hc1, h2m1⟩, hm1⟩
    rcases h2 with ⟨⟨hc2, h2m2⟩, hm2⟩
    rcases h3 with ⟨⟨hc3, h2m3⟩, hm3⟩
    dsimp only at hc1 h2m1 hm1 hc2 h2m2 hm2 hc3 h2m3 hm3
    have hm12 : m₁ ≠ m₂ := by
      rintro rfl
      exact h12 (Prod.ext (choose_eq_imp_left_eq ht hc1 hc2) rfl)
    have hm13 : m₁ ≠ m₃ := by
      rintro rfl
      exact h13 (Prod.ext (choose_eq_imp_left_eq ht hc1 hc3) rfl)
    have hm23 : m₂ ≠ m₃ := by
      rintro rfl
      exact h23 (Prod.ext (choose_eq_imp_left_eq ht hc2 hc3) rfl)
    have htri : (m₁ < m₂ ∧ m₁ < m₃) ∨ (m₂ < m₁ ∧ m₂ < m₃) ∨ (m₃ < m₁ ∧ m₃ < m₂) := by omega
    rcases htri with ⟨h12', h13'⟩ | ⟨h21', h23'⟩ | ⟨h31', h32'⟩
    · exact no_two_larger_in_S3 hb hm1 h2m1 h2m2 h2m3 hc1 hc2 hc3 h12' h13' hm23
    · exact no_two_larger_in_S3 hb hm2 h2m2 h2m1 h2m3 hc2 hc1 hc3 h21' h23' hm13
    · exact no_two_larger_in_S3 hb hm3 h2m3 h2m1 h2m2 hc3 hc1 hc2 h31' h32' hm12
  have hsub : leftHalfSet t ⊆ (S₁ ∪ S₂) ∪ S₃ := by
    rintro ⟨n, m⟩ hp
    have hm1 : 1 ≤ m := (solution_bounds ht hp.1).1
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · exact Or.inl (Or.inr ⟨hp, h2⟩)
    · exact Or.inr ⟨hp, h3⟩
  have hL_le : (leftHalfSet t).ncard ≤ S₁.ncard + S₂.ncard + S₃.ncard := by
    have h1 := Set.ncard_le_ncard hsub ((hS₁_fin.union hS₂_fin).union hS₃_fin)
    have h2 := Set.ncard_union_le (S₁ ∪ S₂) S₃
    have h3 := Set.ncard_union_le S₁ S₂
    omega
  have hmult : N t ≤ 2 * (leftHalfSet t).ncard := multiplicity_le_two_mul_leftHalf t ht
  have hN_le : N t ≤ 8 := by omega
  refine ⟨hN_le, ?_⟩
  constructor
  · intro hN
    have hS₂_pos : 0 < S₂.ncard := by omega
    have hS₃_gt1 : 1 < S₃.ncard := by omega
    obtain ⟨⟨k, m⟩, ⟨⟨hkc, h2mk⟩, rfl⟩⟩ := (Set.ncard_pos hS₂_fin).mp hS₂_pos
    have hsq : ∃ y : ℕ, 8 * t + 1 = y ^ 2 := exists_sq_of_choose_two (by omega) hkc
    obtain ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩, h1, h2, hne⟩ := (Set.one_lt_ncard_iff hS₃_fin).mp hS₃_gt1
    rcases h1 with ⟨⟨hc1, h2m1⟩, hm1⟩
    rcases h2 with ⟨⟨hc2, h2m2⟩, hm2⟩
    dsimp only at hc1 h2m1 hm1 hc2 h2m2 hm2
    have hsq1 : ∃ y : ℕ, 8 * n₁.choose m₁ + 1 = y ^ 2 := by rw [hc1]; exact hsq
    have hsq2 : ∃ y : ℕ, 8 * n₂.choose m₂ + 1 = y ^ 2 := by rw [hc2]; exact hsq
    have hmem1 := ha n₁ m₁ hm1 h2m1 hsq1
    have hmem2 := ha n₂ m₂ hm2 h2m2 hsq2
    by_contra htne
    have hne1 : n₁.choose m₁ ≠ 3003 := by rw [hc1]; exact htne
    have hne2 : n₂.choose m₂ ≠ 3003 := by rw [hc2]; exact htne
    have hp1 := h2a_eq_pointOfVal_of_ne_3003 hmem1 hne1
    have hp2 := h2a_eq_pointOfVal_of_ne_3003 hmem2 hne2
    rw [hc1] at hp1
    rw [hc2] at hp2
    exact hne (hp1.trans hp2.symm)
  · rintro rfl
    have h8 := eight_le_multiplicity_3003
    omega

/-! ## Section 3: Uniform Collision Height Bound Reduction (H8) -/

/-- Uniform collision height bound (H8) with exponent saving `δ`: there exists a column
threshold `M₀` such that every left-half collision `C(n, m) = C(n', m')` with `2 ≤ m < m'`
and `M₀ ≤ m'` satisfies `log n' ≤ (log m') ^ (3 / 2 - δ)`. -/
def UniformCollisionHeightBound (δ : ℝ) : Prop :=
  ∃ M₀ : ℕ, ∀ n m n' m' : ℕ,
    2 ≤ m → m < m' → 2 * m ≤ n → 2 * m' ≤ n' → M₀ ≤ m' →
    n.choose m = n'.choose m' →
    Real.log (n' : ℝ) ≤ (Real.log (m' : ℝ)) ^ ((3 : ℝ) / 2 - δ)

/-- Pairwise finiteness of fixed-column binomial collisions (proved unconditionally by
Beukers–Shorey–Tijdeman 1999; stated as a hypothesis for conditional H8 and H6 reductions):
for every fixed pair of columns `2 ≤ m < m'`, only finitely many `t` have left-half
representations in both columns `m` and `m'`. -/
def PairwiseFiniteness : Prop :=
  ∀ m m' : ℕ, 2 ≤ m → m < m' →
    {t : ℕ | ∃ n n' : ℕ, 2 * m ≤ n ∧ 2 * m' ≤ n' ∧
      n.choose m = t ∧ n'.choose m' = t}.Finite

private lemma not_outer_collision_lt {δ : ℝ} (hδ1 : δ < (1 : ℝ) / 2)
    {M₀ B t n m n' m' : ℕ}
    (hU : ∀ n m n' m' : ℕ, 2 ≤ m → m < m' → 2 * m ≤ n → 2 * m' ≤ n' → M₀ ≤ m' →
      n.choose m = n'.choose m' →
      Real.log (n' : ℝ) ≤ (Real.log (m' : ℝ)) ^ ((3 : ℝ) / 2 - δ))
    (hB : B ∈ upperBounds
      (⋃ q ∈ {q : ℕ × ℕ | 2 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < M₀},
        {s : ℕ | ∃ a b : ℕ, 2 * q.1 ≤ a ∧ 2 * q.2 ≤ b ∧
          a.choose q.1 = s ∧ b.choose q.2 = s}))
    (htB : B + 1 ≤ t)
    (hn : n.choose m = t) (hn' : n'.choose m' = t)
    (hm : 2 ≤ m) (hlt : m < m') (h2m : 2 * m ≤ n) (h2m' : 2 * m' ≤ n')
    (houter' : (m' : ℝ) < Real.exp (Real.log (n' : ℝ) ^ (((3 : ℝ) / 2 - δ)⁻¹))) :
    False := by
  by_cases hM : M₀ ≤ m'
  · set α : ℝ := (3 : ℝ) / 2 - δ with hα
    have hα_pos : 0 < α := by linarith
    have hlog := hU n m n' m' hm hlt h2m h2m' hM (hn.trans hn'.symm)
    have hm'_gt1 : (1 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 1 < m')
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := by linarith
    have hlogm'_nn : 0 ≤ Real.log (m' : ℝ) := (Real.log_pos hm'_gt1).le
    have hn'_ge1 : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (by omega : 1 ≤ n')
    have hlogn'_nn : 0 ≤ Real.log (n' : ℝ) := Real.log_nonneg hn'_ge1
    have hrpow : Real.log (n' : ℝ) ^ α⁻¹ ≤ Real.log (m' : ℝ) := by
      have h1 := Real.rpow_le_rpow hlogn'_nn hlog (inv_nonneg.mpr hα_pos.le)
      rwa [Real.rpow_rpow_inv hlogm'_nn hα_pos.ne'] at h1
    have hexp : Real.exp (Real.log (n' : ℝ) ^ α⁻¹) ≤ (m' : ℝ) := by
      calc Real.exp (Real.log (n' : ℝ) ^ α⁻¹)
          ≤ Real.exp (Real.log (m' : ℝ)) := Real.exp_le_exp.mpr hrpow
        _ = (m' : ℝ) := Real.exp_log hm'_pos
    exact not_lt_of_ge hexp houter'
  · have hm'_lt : m' < M₀ := by omega
    have hqmem : (m, m') ∈ {q : ℕ × ℕ | 2 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < M₀} :=
      ⟨hm, hlt, hm'_lt⟩
    have hmem : t ∈ ⋃ q ∈ {q : ℕ × ℕ | 2 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < M₀},
        {s : ℕ | ∃ a b : ℕ, 2 * q.1 ≤ a ∧ 2 * q.2 ≤ b ∧
          a.choose q.1 = s ∧ b.choose q.2 = s} :=
      Set.mem_biUnion hqmem ⟨n, n', h2m, h2m', hn, hn'⟩
    have ht_le : t ≤ B := hB hmem
    omega

/-- H8 reduction to H1: a uniform collision height bound with `δ < 1/2` and pairwise
finiteness imply `OuterUniquenessAt ((3 / 2 - δ)⁻¹ - 2 / 3)`. -/
theorem outerUniquenessAt_of_uniformHeightBound (δ : ℝ) (hδ1 : δ < (1 : ℝ) / 2)
    (hU : UniformCollisionHeightBound δ) (hPF : PairwiseFiniteness) :
    OuterUniquenessAt (((3 : ℝ) / 2 - δ)⁻¹ - (2 : ℝ) / 3) := by
  obtain ⟨M₀, hM₀⟩ := hU
  set pairs : Set (ℕ × ℕ) := {q : ℕ × ℕ | 2 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < M₀}
  set colSet : ℕ × ℕ → Set ℕ := fun q =>
    {s : ℕ | ∃ a b : ℕ, 2 * q.1 ≤ a ∧ 2 * q.2 ≤ b ∧
      a.choose q.1 = s ∧ b.choose q.2 = s}
  have hpairs_fin : pairs.Finite := by
    refine ((Finset.range M₀ ×ˢ Finset.range M₀).finite_toSet).subset ?_
    rintro ⟨m, m'⟩ ⟨_, hlt, hm'⟩
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    exact ⟨by omega, hm'⟩
  have hbad_fin : (⋃ q ∈ pairs, colSet q).Finite :=
    hpairs_fin.biUnion fun q hq => hPF q.1 q.2 hq.1 hq.2.1
  obtain ⟨B, hB⟩ := hbad_fin.bddAbove
  set ε : ℝ := ((3 : ℝ) / 2 - δ)⁻¹ - (2 : ℝ) / 3
  have hε_eq : (2 : ℝ) / 3 + ε = ((3 : ℝ) / 2 - δ)⁻¹ := by
    simp only [ε]
    ring
  refine ⟨max 2 (B + 1), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htB : B + 1 ≤ t := le_trans (le_max_right _ _) ht
  rw [outerLeftCount, Set.ncard_le_one (outerLeftSet_finite ε t)]
  rintro ⟨n₁, m₁⟩ ⟨h1, hm1, houter1, h2m1⟩ ⟨n₂, m₂⟩ ⟨h2, hm2, houter2, h2m2⟩
  by_contra hne
  have hm_ne : m₁ ≠ m₂ := by
    rintro rfl
    exact hne (Prod.ext (choose_eq_imp_left_eq ht2 h1 h2) rfl)
  dsimp only at h1 hm1 houter1 h2m1 h2 hm2 houter2 h2m2
  rw [hε_eq] at houter1 houter2
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · exact not_outer_collision_lt hδ1 hM₀ hB htB h1 h2 hm1 hlt h2m1 h2m2 houter2
  · exact not_outer_collision_lt hδ1 hM₀ hB htB h2 h1 hm2 hgt h2m2 h2m1 houter1

/-- H8 conditional Singmaster bound: a uniform collision height bound with `0 < δ < 1/2`
together with pairwise finiteness implies `N(t) ≤ 8` for all sufficiently large `t`. -/
theorem singmaster_eventually_le_eight_of_uniformHeightBound
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 2)
    (hU : UniformCollisionHeightBound δ) (hPF : PairwiseFiniteness) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 8 := by
  set α : ℝ := (3 : ℝ) / 2 - δ with hα
  set ε : ℝ := α⁻¹ - (2 : ℝ) / 3 with hε
  have hα_pos : 0 < α := by linarith
  have hα_gt1 : 1 < α := by linarith
  have hα_lt : α < (3 : ℝ) / 2 := by linarith
  have hε0 : 0 < ε := by
    have h1 : (2 : ℝ) / 3 < α⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hα_pos]
      linarith
    linarith
  have hε1 : ε < 1 := by
    have h1 : α⁻¹ < 1 := by
      rw [inv_eq_one_div, div_lt_one hα_pos]
      exact hα_gt1
    linarith
  exact singmaster_eventually_le_eight_of_outerUniquenessAt ε hε0 hε1
    (outerUniquenessAt_of_uniformHeightBound δ hδ1 hU hPF)

end SingmastersConjecture
