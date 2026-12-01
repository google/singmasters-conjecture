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
@[expose] public section
namespace SingmastersConjecture
def OuterUniquenessAt (ε : ℝ) : Prop := ∃ T₀ : ℕ, ∀ t ≥ T₀, outerLeftCount ε t ≤ 1
def SharpOuterUniquenessAt (ε : ℝ) : Prop := ∀ t > 24310, outerLeftCount ε t ≤ 1
theorem outerUniquenessAt_of_sharpOuterUniquenessAt {ε : ℝ} (h : SharpOuterUniquenessAt ε) :
    OuterUniquenessAt ε :=
  ⟨24311, fun t ht => h t (by omega)⟩
theorem singmaster_eventually_le_eight_of_outerUniquenessAt
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (h : OuterUniquenessAt ε) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 8 := by
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outer ε hε0 hε1
  obtain ⟨T₀, hT₀⟩ := h
  refine ⟨max T₁ T₀, fun t ht => ?_⟩
  have := hT₁ t ((le_max_left _ _).trans ht); have := hT₀ t ((le_max_right _ _).trans ht)
  omega
theorem singmaster_eventually_le_eight_of_outerUniqueness :
    (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ OuterUniquenessAt ε) → ∃ T : ℕ, ∀ t ≥ T, N t ≤ 8 :=
  fun ⟨ε, hε0, hε1, h⟩ => singmaster_eventually_le_eight_of_outerUniquenessAt ε hε0 hε1 h
theorem singmaster_eventually_le_eight_of_sharpOuterUniquenessAt
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (h : SharpOuterUniquenessAt ε) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 8 :=
  singmaster_eventually_le_eight_of_outerUniquenessAt ε hε0 hε1
    (outerUniquenessAt_of_sharpOuterUniquenessAt h)
def lindSingmasterN (i : ℕ) : ℕ := Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3)
def lindSingmasterM (i : ℕ) : ℕ := Nat.fib (2 * i) * Nat.fib (2 * i + 3)
theorem lindSingmasterN_one : lindSingmasterN 1 = 15 := by decide
theorem lindSingmasterM_one : lindSingmasterM 1 = 5 := by decide
theorem lindSingmasterN_two : lindSingmasterN 2 = 104 := by decide
theorem lindSingmasterM_two : lindSingmasterM 2 = 39 := by decide
theorem lindSingmasterN_strictMono : StrictMono lindSingmasterN := fun i j hij => by
  have h1 : Nat.fib (2 * i + 2) < Nat.fib (2 * j + 2) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
  have h2 : Nat.fib (2 * i + 3) < Nat.fib (2 * j + 3) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
  exact (Nat.mul_le_mul_left _ h2.le).trans_lt
    (Nat.mul_lt_mul_of_pos_right h1 (Nat.zero_lt_of_lt h2))
theorem lindSingmasterN_injective : Function.Injective lindSingmasterN :=
  lindSingmasterN_strictMono.injective
theorem lindSingmasterM_strictMono : StrictMono lindSingmasterM := fun i j hij => by
  have h2 : Nat.fib (2 * i + 3) < Nat.fib (2 * j + 3) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
  have h1 : Nat.fib (2 * i) < Nat.fib (2 * j) := by
    rcases eq_or_ne i 0 with rfl | hi
    · simpa using Nat.fib_pos.mpr (by omega)
    · exact (Nat.fib_lt_fib (by omega)).mpr (by omega)
  exact (Nat.mul_le_mul_left _ h2.le).trans_lt
    (Nat.mul_lt_mul_of_pos_right h1 (Nat.zero_lt_of_lt h2))
theorem lindSingmasterM_injective : Function.Injective lindSingmasterM :=
  lindSingmasterM_strictMono.injective
def H2a : Prop :=
  ∀ n m : ℕ, 3 ≤ m → 2 * m ≤ n →
    (∃ y : ℕ, 8 * n.choose m + 1 = y ^ 2) →
    (n, m) ∈ ({(10, 3), (22, 3), (36, 3), (10, 4),
      (15, 5), (19, 5), (14, 6), (17, 8)} : Set (ℕ × ℕ))
def H2b : Prop :=
  ∀ n m n' m' : ℕ, 3 ≤ m → m < m' → 2 * m ≤ n → 2 * m' ≤ n' →
    n.choose m = n'.choose m' →
    ∃ i : ℕ, 1 ≤ i ∧
      (n, m) = (lindSingmasterN i, lindSingmasterM i) ∧
      (n', m') = (lindSingmasterN i - 1, lindSingmasterM i + 1)
theorem eight_le_multiplicity_3003 : 8 ≤ N 3003 := by
  let S : Finset (ℕ × ℕ) := {(3003, 1), (78, 2), (15, 5), (14, 6)}
  have hS : ∀ p ∈ (S : Set (ℕ × ℕ)), p.1.choose p.2 = 3003 ∧ 2 * p.2 < p.1 := by
    intro p hp
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact ⟨by rw [Nat.choose_eq_descFactorial_div_factorial]; decide, by decide⟩
  have hle := two_mul_ncard_le_multiplicity_of_strictLeft (by decide : 2 ≤ 3003) hS
  rwa [Set.ncard_coe_finset, show S.card = 4 by decide] at hle
private lemma ncard_leftHalf_col_le_one {t : ℕ} (ht : 2 ≤ t) (k : ℕ) :
    {p ∈ leftHalfSet t | p.2 = k}.ncard ≤ 1 := by
  rw [Set.ncard_le_one ((leftHalfSet_finite ht).subset fun _ hp => hp.1)]
  rintro ⟨n₁, m₁⟩ ⟨⟨h₁, _⟩, rfl⟩ ⟨n₂, m₂⟩ ⟨⟨h₂, _⟩, hm₂⟩
  exact Prod.ext (choose_eq_imp_left_eq ht h₁ (hm₂ ▸ h₂)) hm₂.symm
private lemma no_two_larger_in_S3 (hb : H2b) {t n₀ m₀ n₁ m₁ n₂ m₂ : ℕ}
    (hm₀ : 3 ≤ m₀) (h2m₀ : 2 * m₀ ≤ n₀) (h2m₁ : 2 * m₁ ≤ n₁) (h2m₂ : 2 * m₂ ≤ n₂)
    (h0 : n₀.choose m₀ = t) (h1 : n₁.choose m₁ = t) (h2 : n₂.choose m₂ = t)
    (h01 : m₀ < m₁) (h02 : m₀ < m₂) (h12 : m₁ ≠ m₂) : False := by
  obtain ⟨i, _, hi0, hi1⟩ := hb n₀ m₀ n₁ m₁ hm₀ h01 h2m₀ h2m₁ (h0.trans h1.symm)
  obtain ⟨j, _, hj0, hj2⟩ := hb n₀ m₀ n₂ m₂ hm₀ h02 h2m₀ h2m₂ (h0.trans h2.symm)
  obtain rfl : i = j := lindSingmasterN_injective
    ((congr_arg Prod.fst hi0).symm.trans (congr_arg Prod.fst hj0))
  exact h12 ((congr_arg Prod.snd hi1).trans (congr_arg Prod.snd hj2).symm)
private def h2aPointOfVal (t : ℕ) : ℕ × ℕ :=
  if t = 120 then (10, 3) else if t = 1540 then (22, 3) else if t = 7140 then (36, 3)
  else if t = 210 then (10, 4) else if t = 11628 then (19, 5) else (17, 8)
private lemma h2a_eq_pointOfVal_of_ne_3003 {n m : ℕ}
    (h : (n, m) ∈ ({(10, 3), (22, 3), (36, 3), (10, 4),
      (15, 5), (19, 5), (14, 6), (17, 8)} : Set (ℕ × ℕ)))
    (hne : n.choose m ≠ 3003) : (n, m) = h2aPointOfVal (n.choose m) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rw [Nat.choose_eq_descFactorial_div_factorial] at hne ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | decide | exact absurd (by decide) hne
theorem singmaster_strong_of_H2 (ha : H2a) (hb : H2b) :
    ∀ t ≥ 2, N t ≤ 8 ∧ (N t = 8 ↔ t = 3003) := by
  intro t ht
  set S₁ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 = 1}
  set S₂ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 = 2}
  set S₃ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | 3 ≤ p.2}; have hLfin := leftHalfSet_finite ht
  have hS₁_fin : S₁.Finite := hLfin.subset fun _ hp => hp.1
  have hS₂_fin : S₂.Finite := hLfin.subset fun _ hp => hp.1
  have hS₃_fin : S₃.Finite := hLfin.subset fun _ hp => hp.1
  have hS₁_card : S₁.ncard ≤ 1 := ncard_leftHalf_col_le_one ht 1
  have hS₂_card : S₂.ncard ≤ 1 := ncard_leftHalf_col_le_one ht 2
  have col_ne {n₁ m₁ n₂ m₂ : ℕ} (h1 : n₁.choose m₁ = t) (h2 : n₂.choose m₂ = t)
      (hne : (n₁, m₁) ≠ (n₂, m₂)) : m₁ ≠ m₂ := by
    rintro rfl; exact hne (Prod.ext (choose_eq_imp_left_eq ht h1 h2) rfl)
  have hS₃_card : S₃.ncard ≤ 2 := by
    by_contra hgt
    obtain ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩, ⟨n₃, m₃⟩, ⟨⟨hc1, h2m1⟩, hm1⟩, ⟨⟨hc2, h2m2⟩, hm2⟩,
        ⟨⟨hc3, h2m3⟩, hm3⟩, h12, h13, h23⟩ :=
      (Set.two_lt_ncard_iff hS₃_fin).mp (Nat.lt_of_not_ge hgt)
    dsimp only at hc1 h2m1 hm1 hc2 h2m2 hm2 hc3 h2m3 hm3
    have hm12 := col_ne hc1 hc2 h12; have hm13 := col_ne hc1 hc3 h13
    have hm23 := col_ne hc2 hc3 h23
    rcases (by omega : (m₁ < m₂ ∧ m₁ < m₃) ∨ (m₂ < m₁ ∧ m₂ < m₃) ∨ (m₃ < m₁ ∧ m₃ < m₂)) with
      ⟨h12', h13'⟩ | ⟨h21', h23'⟩ | ⟨h31', h32'⟩
    · exact no_two_larger_in_S3 hb hm1 h2m1 h2m2 h2m3 hc1 hc2 hc3 h12' h13' hm23
    · exact no_two_larger_in_S3 hb hm2 h2m2 h2m1 h2m3 hc2 hc1 hc3 h21' h23' hm13
    · exact no_two_larger_in_S3 hb hm3 h2m3 h2m1 h2m2 hc3 hc1 hc2 h31' h32' hm12
  have hsub : leftHalfSet t ⊆ (S₁ ∪ S₂) ∪ S₃ := fun ⟨n, m⟩ hp => by
    have := (solution_bounds ht hp.1).1
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · exact Or.inl (Or.inr ⟨hp, h2⟩)
    · exact Or.inr ⟨hp, h3⟩
  have hL_le : (leftHalfSet t).ncard ≤ S₁.ncard + S₂.ncard + S₃.ncard := by
    have := Set.ncard_le_ncard hsub ((hS₁_fin.union hS₂_fin).union hS₃_fin)
    have := Set.ncard_union_le (S₁ ∪ S₂) S₃; have := Set.ncard_union_le S₁ S₂
    omega
  have hmult := multiplicity_le_two_mul_leftHalf t ht
  refine ⟨by omega, ⟨fun hN => ?_, ?_⟩⟩
  · obtain ⟨⟨k, m⟩, ⟨⟨hkc, h2mk⟩, rfl⟩⟩ := (Set.ncard_pos hS₂_fin).mp (by omega)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by dsimp only at h2mk; omega⟩
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (k' + 1) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.mul_one, Nat.factorial_two, hkc] at hdesc
    have hsq : ∃ y : ℕ, 8 * t + 1 = y ^ 2 :=
      ⟨2 * k' + 1, by linarith [show (2 * k' + 1) ^ 2 = 4 * (k' * (k' + 1)) + 1 by ring]⟩
    obtain ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩, ⟨⟨hc1, h2m1⟩, hm1⟩, ⟨⟨hc2, h2m2⟩, hm2⟩, hne⟩ :=
      (Set.one_lt_ncard_iff hS₃_fin).mp (by omega : 1 < S₃.ncard)
    dsimp only at hc1 h2m1 hm1 hc2 h2m2 hm2
    by_contra htne
    have hp1 := h2a_eq_pointOfVal_of_ne_3003 (ha n₁ m₁ hm1 h2m1 (hc1.symm ▸ hsq)) (hc1.symm ▸ htne)
    have hp2 := h2a_eq_pointOfVal_of_ne_3003 (ha n₂ m₂ hm2 h2m2 (hc2.symm ▸ hsq)) (hc2.symm ▸ htne)
    rw [hc1] at hp1; rw [hc2] at hp2; exact hne (hp1.trans hp2.symm)
  · rintro rfl; have := eight_le_multiplicity_3003; omega
def UniformCollisionHeightBound (δ : ℝ) : Prop :=
  ∃ M₀ : ℕ, ∀ n m n' m' : ℕ,
    2 ≤ m → m < m' → 2 * m ≤ n → 2 * m' ≤ n' → M₀ ≤ m' →
    n.choose m = n'.choose m' →
    Real.log (n' : ℝ) ≤ (Real.log (m' : ℝ)) ^ ((3 : ℝ) / 2 - δ)
def PairwiseFiniteness : Prop :=
  ∀ m m' : ℕ, 2 ≤ m → m < m' →
    {t : ℕ | ∃ n n' : ℕ, 2 * m ≤ n ∧ 2 * m' ≤ n' ∧
      n.choose m = t ∧ n'.choose m' = t}.Finite
private lemma not_outer_collision_lt {δ : ℝ} (hδ1 : δ < (1 : ℝ) / 2) {M₀ B t n m n' m' : ℕ}
    (hU : ∀ n m n' m' : ℕ, 2 ≤ m → m < m' → 2 * m ≤ n → 2 * m' ≤ n' → M₀ ≤ m' →
      n.choose m = n'.choose m' → Real.log (n' : ℝ) ≤ (Real.log (m' : ℝ)) ^ ((3 : ℝ) / 2 - δ))
    (hB : B ∈ upperBounds (⋃ q ∈ {q : ℕ × ℕ | 2 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < M₀},
      {s : ℕ | ∃ a b : ℕ, 2 * q.1 ≤ a ∧ 2 * q.2 ≤ b ∧ a.choose q.1 = s ∧ b.choose q.2 = s}))
    (htB : B + 1 ≤ t) (hn : n.choose m = t) (hn' : n'.choose m' = t)
    (hm : 2 ≤ m) (hlt : m < m') (h2m : 2 * m ≤ n) (h2m' : 2 * m' ≤ n')
    (houter' : (m' : ℝ) < Real.exp (Real.log (n' : ℝ) ^ (((3 : ℝ) / 2 - δ)⁻¹))) : False := by
  by_cases hM : M₀ ≤ m'
  · set α : ℝ := (3 : ℝ) / 2 - δ with hα
    have hα0 : 0 < α := by linarith
    have hm'1 : (1 : ℝ) < m' := by exact_mod_cast (by omega : 1 < m')
    have hlogm' : 0 ≤ Real.log (m' : ℝ) := (Real.log_pos hm'1).le
    have hlogn' : 0 ≤ Real.log (n' : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n'))
    have hrpow := Real.rpow_le_rpow hlogn' (hU n m n' m' hm hlt h2m h2m' hM (hn.trans hn'.symm))
      (inv_nonneg.mpr hα0.le)
    rw [Real.rpow_rpow_inv hlogm' hα0.ne'] at hrpow
    have hexp := (Real.exp_le_exp.mpr hrpow).trans_eq (Real.exp_log (by linarith))
    exact not_lt_of_ge hexp houter'
  · have ht_le : t ≤ B := hB (Set.mem_biUnion (x := (m, m')) ⟨hm, hlt, by omega⟩
      ⟨n, n', h2m, h2m', hn, hn'⟩)
    omega
theorem outerUniquenessAt_of_uniformHeightBound (δ : ℝ) (hδ1 : δ < (1 : ℝ) / 2)
    (hU : UniformCollisionHeightBound δ) (hPF : PairwiseFiniteness) :
    OuterUniquenessAt (((3 : ℝ) / 2 - δ)⁻¹ - (2 : ℝ) / 3) := by
  obtain ⟨M₀, hM₀⟩ := hU
  have hpairs_fin : {q : ℕ × ℕ | 2 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < M₀}.Finite :=
    ((Finset.range M₀ ×ˢ Finset.range M₀).finite_toSet).subset fun ⟨m, m'⟩ ⟨_, hlt, hm'⟩ => by
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨by omega, hm'⟩
  obtain ⟨B, hB⟩ := (hpairs_fin.biUnion fun q hq => hPF q.1 q.2 hq.1 hq.2.1).bddAbove
  refine ⟨max 2 (B + 1), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htB : B + 1 ≤ t := (le_max_right _ _).trans ht
  rw [outerLeftCount, Set.ncard_le_one (outerLeftSet_finite _ t)]
  rintro ⟨n₁, m₁⟩ ⟨h1, hm1, houter1, h2m1⟩ ⟨n₂, m₂⟩ ⟨h2, hm2, houter2, h2m2⟩
  by_contra hne
  have hm_ne : m₁ ≠ m₂ := fun h => hne (Prod.ext (choose_eq_imp_left_eq ht2 h1 (h ▸ h2)) h)
  dsimp only at h1 hm1 houter1 h2m1 h2 hm2 houter2 h2m2
  rw [show (2 : ℝ) / 3 + (((3 : ℝ) / 2 - δ)⁻¹ - 2 / 3) = ((3 : ℝ) / 2 - δ)⁻¹ by ring]
    at houter1 houter2
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · exact not_outer_collision_lt hδ1 hM₀ hB htB h1 h2 hm1 hlt h2m1 h2m2 houter2
  · exact not_outer_collision_lt hδ1 hM₀ hB htB h2 h1 hm2 hgt h2m2 h2m1 houter1
theorem singmaster_eventually_le_eight_of_uniformHeightBound
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < (1 : ℝ) / 2)
    (hU : UniformCollisionHeightBound δ) (hPF : PairwiseFiniteness) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 8 := by
  have hα : 0 < (3 : ℝ) / 2 - δ := by linarith
  have h0 : 0 < ((3 : ℝ) / 2 - δ)⁻¹ - (2 : ℝ) / 3 := by
    have : (2 : ℝ) / 3 < ((3 : ℝ) / 2 - δ)⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hα]; linarith
    linarith
  have h1 : ((3 : ℝ) / 2 - δ)⁻¹ - (2 : ℝ) / 3 < 1 := by
    have : ((3 : ℝ) / 2 - δ)⁻¹ < 1 := by rw [inv_eq_one_div, div_lt_one hα]; linarith
    linarith
  exact singmaster_eventually_le_eight_of_outerUniquenessAt _ h0 h1
    (outerUniquenessAt_of_uniformHeightBound δ hδ1 hU hPF)
end SingmastersConjecture
