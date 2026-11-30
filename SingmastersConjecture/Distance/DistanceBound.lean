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

public import SingmastersConjecture.Statements
public import SingmastersConjecture.MainTheorem
public import SingmastersConjecture.Distance.ScaleSelection
public import SingmastersConjecture.Distance.Covariance

/-!
# Section 3.4: Deduction of Proposition 1.9 (The Distance Bound)

This module carries out the three-case covariance contradiction argument of Section 3 of
Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335, `main.tex` lines 681–773) and deduces
**Proposition 1.9**:
`proposition1_9 : StrongPNT → Proposition1_12_i → Proposition1_12_ii → Proposition1_9`.
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Distance

/-! ## Approximate Equality `≈` and Linear-Combination Helpers -/

/-- The relation `x ≈ y` at scale `P`: `|x - y| ≤ P / (log P)^1000`. -/
noncomputable def approx (P x y : ℝ) : Prop :=
  |x - y| ≤ P / log P ^ (1000 : ℕ)

lemma approx_symm {P x y : ℝ} (h : approx P x y) : approx P y x := by
  unfold approx at *; rwa [abs_sub_comm]

lemma approx_self {P : ℝ} (hP : 0 ≤ P) (x : ℝ) : approx P x x := by
  unfold approx; rw [sub_self, abs_zero]; positivity

/-- Convenience alias for the covariance error tolerance `250 / (log P)^(1/1000)`. -/
noncomputable def covDelta (P : ℝ) : ℝ :=
  250 / log P ^ ((1 : ℝ) / 1000)

lemma covDelta_pos {P : ℝ} (hlogP : 0 < log P) : 0 < covDelta P := by
  unfold covDelta; positivity

/-- If `X = a*m + a'*m' + b*n + b'*n'` has coefficients `≤ (log P)^(1/100)` and
`|X| < P*(log P)^1000`, then `X ≈ 0`. -/
lemma GoodScale.approx_zero_of_lt {ε P : ℝ} {n m n' m' : ℕ} {a a' b b' : ℤ}
    (hgs : GoodScale ε n m n' m' P)
    (ha : |(a : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (ha' : |(a' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hb : |(b : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hb' : |(b' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hlt : |(a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'| <
      P * log P ^ (1000 : ℕ)) :
    approx P ((a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n') 0 := by
  have hd := hgs.dichotomy a a' b b' 1 ha ha' hb hb' le_rfl
  rw [pow_one] at hd
  rcases hd with hsm | hlg
  · unfold approx; simpa using hsm
  · linarith only [hlt, hlg]

/-- If `X = a*m + a'*m' + b*n + b'*n'` has coefficients `≤ (log P)^(1/100)` and `¬ (X ≈ 0)`,
then `P * (log P)^1000 ≤ |X|`. -/
lemma GoodScale.ge_of_not_approx_zero {ε P : ℝ} {n m n' m' : ℕ} {a a' b b' : ℤ}
    (hgs : GoodScale ε n m n' m' P)
    (ha : |(a : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (ha' : |(a' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hb : |(b : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hb' : |(b' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hnot : ¬ approx P ((a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n') 0) :
    P * log P ^ (1000 : ℕ) ≤ |(a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'| := by
  have hd := hgs.dichotomy a a' b b' 1 ha ha' hb hb' le_rfl
  rw [pow_one] at hd
  rcases hd with hsm | hlg
  · exfalso; apply hnot; unfold approx; simpa using hsm
  · exact hlg

/-- All six quantities `{m, n, n - m, m', n', n' - m'}` satisfy `IsTargetVal n m n' m'`. -/
lemma isTargetVal_six {n m n' m' : ℕ} (hmm' : m' < m) (hmn : m ≤ n) (hnn' : n < n') :
    IsTargetVal n m n' m' (m : ℝ) ∧
    IsTargetVal n m n' m' (n : ℝ) ∧
    IsTargetVal n m n' m' ((n - m : ℕ) : ℝ) ∧
    IsTargetVal n m n' m' (m' : ℝ) ∧
    IsTargetVal n m n' m' (n' : ℝ) ∧
    IsTargetVal n m n' m' ((n' - m' : ℕ) : ℝ) := by
  refine ⟨⟨Nat.cast_nonneg _, by exact_mod_cast (show m ≤ n' by omega),
      1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show n ≤ n' by omega),
      0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show n - m ≤ n' by omega),
      -1, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show m' ≤ n' by omega),
      0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨Nat.cast_nonneg _, le_rfl,
      0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨Nat.cast_nonneg _, by exact_mod_cast (show n' - m' ≤ n' by omega),
      0, -1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · rw [Nat.cast_sub hmn]; push_cast; ring
  · rw [Nat.cast_sub (show m' ≤ n' by omega)]; push_cast; ring

/-- Dichotomy for any single `IsTargetVal` quantity at any `1 ≤ j`. -/
lemma GoodScale.dichotomy_target {ε P X : ℝ} {n m n' m' j : ℕ}
    (hgs : GoodScale ε n m n' m' P) (hlogP : 1 ≤ log P)
    (hX : IsTargetVal n m n' m' X) (hj : 1 ≤ j) :
    X ≤ P ^ j / log P ^ (1000 : ℕ) ∨ P ^ j * log P ^ (1000 : ℕ) ≤ X := by
  obtain ⟨hX0, _, c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, hXeq⟩ := hX
  have h1 : (1 : ℝ) ≤ log P ^ ((1 : ℝ) / 100) := Real.one_le_rpow hlogP (by norm_num)
  have hd := hgs.dichotomy c₁ c₂ c₃ c₄ j
    (le_trans (by exact_mod_cast hc₁) h1) (le_trans (by exact_mod_cast hc₂) h1)
    (le_trans (by exact_mod_cast hc₃) h1) (le_trans (by exact_mod_cast hc₄) h1) hj
  rw [← hXeq, abs_of_nonneg hX0] at hd
  exact hd

/-! ## Covariance Comparison Corollaries from Proposition 3.2 -/

/-- Lower bound `c_1(N, M) ≥ -covDelta P` whenever `N, M ≥ P * (log P)^1000`. -/
lemma CovSetup.empCov_one_ge_neg_delta {ε C₁ C₂ P N M : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN : IsTargetVal n m n' m' N) (hM : IsTargetVal n m n' m' M)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) (hM_lo : P * log P ^ (1000 : ℕ) ≤ M) :
    -covDelta P ≤ empCov P 1 N M := by
  by_cases hres : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧ (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧
      approx P ((a : ℝ) * N) ((b : ℝ) * M)
  · obtain ⟨a, b, ha1, hb1, hcop, ha_le, hb_le, hrel⟩ := hres
    have h := hs.empCov_resonant hgs hN hM hN_lo hM_lo ha1 hb1 hcop ha_le hb_le hrel
    have hlo := (abs_le.mp h).1
    have hpos : 0 ≤ 1 / (12 * (a : ℝ) * (b : ℝ)) := by positivity
    unfold covDelta; linarith only [hlo, hpos]
  · push Not at hres
    have h := hs.empCov_nonresonant hgs hN hM hN_lo hM_lo fun a b ha1 hb1 hcop ha_le hb_le =>
      lt_of_not_ge (hres a b ha1 hb1 hcop ha_le hb_le)
    have hlo := (abs_le.mp h).1
    unfold covDelta; linarith only [hlo]

/-- Diagonal covariance `|c_1(N, N) - 1/12| ≤ covDelta P`. -/
lemma CovSetup.empCov_one_self {ε C₁ C₂ P N : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN : IsTargetVal n m n' m' N) (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) :
    |empCov P 1 N N - 1 / 12| ≤ covDelta P := by
  have h1 : (1 : ℝ) ≤ log P ^ ((1 : ℝ) / 100) :=
    Real.one_le_rpow (by linarith [hs.hlogP_ge]) (by norm_num)
  have h := hs.empCov_resonant hgs hN hN hN_lo hN_lo le_rfl le_rfl (Nat.coprime_one_left 1)
    (by simpa using h1) (by simpa using h1) (by
      have hP : 0 ≤ P := by linarith [hs.hP_ge2]
      rw [Nat.cast_one, one_mul]
      exact approx_self hP N)
  simpa [covDelta] using h

/-- Congruence: if `M₁` and `M₂` have the exact same resonant pairs with `N`, then
`|c_1(N, M₁) - c_1(N, M₂)| ≤ 2 * covDelta P`. -/
lemma CovSetup.empCov_one_congr_right {ε C₁ C₂ P N M₁ M₂ : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN : IsTargetVal n m n' m' N)
    (hM₁ : IsTargetVal n m n' m' M₁) (hM₂ : IsTargetVal n m n' m' M₂)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N)
    (hM₁_lo : P * log P ^ (1000 : ℕ) ≤ M₁) (hM₂_lo : P * log P ^ (1000 : ℕ) ≤ M₂)
    (hiff : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) → (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) →
      (approx P ((a : ℝ) * N) ((b : ℝ) * M₁) ↔ approx P ((a : ℝ) * N) ((b : ℝ) * M₂))) :
    |empCov P 1 N M₁ - empCov P 1 N M₂| ≤ 2 * covDelta P := by
  by_cases hres : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧ (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧
      approx P ((a : ℝ) * N) ((b : ℝ) * M₁)
  · obtain ⟨a, b, ha1, hb1, hcop, ha_le, hb_le, hrel1⟩ := hres
    have hrel2 := (hiff a b ha1 hb1 hcop ha_le hb_le).mp hrel1
    have h1 := hs.empCov_resonant hgs hN hM₁ hN_lo hM₁_lo ha1 hb1 hcop ha_le hb_le hrel1
    have h2 := hs.empCov_resonant hgs hN hM₂ hN_lo hM₂_lo ha1 hb1 hcop ha_le hb_le hrel2
    have htri : |empCov P 1 N M₁ - empCov P 1 N M₂| ≤
        |empCov P 1 N M₁ - 1 / (12 * (a : ℝ) * (b : ℝ))| +
        |empCov P 1 N M₂ - 1 / (12 * (a : ℝ) * (b : ℝ))| := by
      have : empCov P 1 N M₁ - empCov P 1 N M₂ =
          (empCov P 1 N M₁ - 1 / (12 * (a : ℝ) * (b : ℝ))) -
          (empCov P 1 N M₂ - 1 / (12 * (a : ℝ) * (b : ℝ))) := by ring
      rw [this]; exact abs_sub _ _
    unfold covDelta; linarith only [htri, h1, h2]
  · push Not at hres
    have h1 := hs.empCov_nonresonant hgs hN hM₁ hN_lo hM₁_lo fun a b ha1 hb1 hcop ha_le hb_le =>
      lt_of_not_ge (hres a b ha1 hb1 hcop ha_le hb_le)
    have h2 := hs.empCov_nonresonant hgs hN hM₂ hN_lo hM₂_lo fun a b ha1 hb1 hcop ha_le hb_le =>
      lt_of_not_ge fun h => hres a b ha1 hb1 hcop ha_le hb_le
        ((hiff a b ha1 hb1 hcop ha_le hb_le).mpr h)
    have htri := abs_sub (empCov P 1 N M₁) (empCov P 1 N M₂)
    unfold covDelta; linarith only [htri, h1, h2]

/-- Upper bound `c_1(N, M) ≤ 1/24 + covDelta P` when `¬ approx P N M`. -/
lemma CovSetup.empCov_one_le_half {ε C₁ C₂ P N M : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN : IsTargetVal n m n' m' N) (hM : IsTargetVal n m n' m' M)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) (hM_lo : P * log P ^ (1000 : ℕ) ≤ M)
    (hne : ¬ approx P N M) :
    empCov P 1 N M ≤ 1 / 24 + covDelta P := by
  by_cases hres : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧ (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧
      approx P ((a : ℝ) * N) ((b : ℝ) * M)
  · obtain ⟨a, b, ha1, hb1, hcop, ha_le, hb_le, hrel⟩ := hres
    have hab2 : 2 ≤ a * b := by
      by_contra hlt
      have ha_eq : a = 1 := by nlinarith only [ha1, hb1, hlt]
      have hb_eq : b = 1 := by nlinarith only [ha1, hb1, hlt]
      subst ha_eq hb_eq
      apply hne; simpa using hrel
    have h := hs.empCov_resonant hgs hN hM hN_lo hM_lo ha1 hb1 hcop ha_le hb_le hrel
    have hhi := (abs_le.mp h).2
    have hfrac : 1 / (12 * (a : ℝ) * (b : ℝ)) ≤ 1 / 24 := by
      have habR : (2 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hab2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [habR]
    unfold covDelta; linarith only [hhi, hfrac]
  · push Not at hres
    have h := hs.empCov_nonresonant hgs hN hM hN_lo hM_lo fun a b ha1 hb1 hcop ha_le hb_le =>
      lt_of_not_ge (hres a b ha1 hb1 hcop ha_le hb_le)
    have hhi := (abs_le.mp h).2
    unfold covDelta; linarith only [hhi]

/-- Upper bound `c_1(N, M) ≤ 1/36 + covDelta P` when `¬ approx P N M`, `¬ approx P (2*N) M`, and
`¬ approx P N (2*M)`. -/
lemma CovSetup.empCov_one_le_third {ε C₁ C₂ P N M : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN : IsTargetVal n m n' m' N) (hM : IsTargetVal n m n' m' M)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) (hM_lo : P * log P ^ (1000 : ℕ) ≤ M)
    (hne11 : ¬ approx P N M) (hne21 : ¬ approx P (2 * N) M) (hne12 : ¬ approx P N (2 * M)) :
    empCov P 1 N M ≤ 1 / 36 + covDelta P := by
  by_cases hres : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧ (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧
      approx P ((a : ℝ) * N) ((b : ℝ) * M)
  · obtain ⟨a, b, ha1, hb1, hcop, ha_le, hb_le, hrel⟩ := hres
    have hab3 : 3 ≤ a * b := by
      by_contra hlt
      have hcases : (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by
        have : a * b ≤ 2 := by omega
        have ha2 : a ≤ 2 := by nlinarith only [ha1, hb1, this]
        have hb2 : b ≤ 2 := by nlinarith only [ha1, hb1, this]
        interval_cases a <;> interval_cases b <;> simp_all
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne11 (by simpa using hrel)
      · exact hne21 (by simpa using hrel)
      · exact hne12 (by simpa using hrel)
    have h := hs.empCov_resonant hgs hN hM hN_lo hM_lo ha1 hb1 hcop ha_le hb_le hrel
    have hhi := (abs_le.mp h).2
    have hfrac : 1 / (12 * (a : ℝ) * (b : ℝ)) ≤ 1 / 36 := by
      have habR : (3 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hab3
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [habR]
    unfold covDelta; linarith only [hhi, hfrac]
  · push Not at hres
    have h := hs.empCov_nonresonant hgs hN hM hN_lo hM_lo fun a b ha1 hb1 hcop ha_le hb_le =>
      lt_of_not_ge (hres a b ha1 hb1 hcop ha_le hb_le)
    have hhi := (abs_le.mp h).2
    unfold covDelta; linarith only [hhi]

/-! ## Equation (3.15): Main `c_1` Identity -/

/-- **Equation (3.15)**: discarding `2 ≤ j ≤ ⌊√(log P)⌋` via Proposition 3.2(i) yields
`|(c_1(N, m) + c_1(N, n - m) - c_1(N, n)) - (c_1(N, m') + c_1(N, n' - m') - c_1(N, n'))| ≤ δ`. -/
lemma CovSetup.empCov_one_identity {ε C₁ C₂ P N : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hchoose : n.choose m = n'.choose m')
    (hmm' : m' < m) (hmn : m ≤ n) (hnn' : n < n')
    (hN : IsTargetVal n m n' m' N)
    (hJ_dom : log P ^ ((3 : ℝ) / 2 - ε / 10) + log P < log P ^ ((3 : ℝ) / 2)) :
    |(empCov P 1 N m + empCov P 1 N ((n - m : ℕ) : ℝ) - empCov P 1 N n) -
     (empCov P 1 N m' + empCov P 1 N ((n' - m' : ℕ) : ℝ) - empCov P 1 N n')| ≤ covDelta P := by
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  set J : ℕ := ⌊Real.sqrt (log P)⌋₊
  have hJ_le : (J : ℝ) ≤ Real.sqrt (log P) := Nat.floor_le (Real.sqrt_nonneg _)
  have hJ_ge1 : 1 ≤ J := by
    have hsqrt : 3 ≤ Real.sqrt (log P) := by
      rw [Real.le_sqrt (by norm_num) hlogP_pos.le]; linarith [hs.hlogP_ge]
    have hgt : Real.sqrt (log P) - 1 < (J : ℝ) := Nat.sub_one_lt_floor _
    exact_mod_cast (by linarith only [hsqrt, hgt] : (1 : ℝ) ≤ (J : ℝ))
  -- Verify `n' < P ^ J` (hence `n < P ^ J`).
  have hn'_lt : (n' : ℝ) < P ^ J := by
    have hgt : Real.sqrt (log P) - 1 < (J : ℝ) := Nat.sub_one_lt_floor _
    have hsqrt_mul : Real.sqrt (log P) * log P = log P ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one (log P)]
      rw [← Real.rpow_add hlogP_pos]; norm_num
    have hJlog : log P ^ ((3 : ℝ) / 2 - ε / 10) < (J : ℝ) * log P := by
      have h1 : (Real.sqrt (log P) - 1) * log P < (J : ℝ) * log P :=
        mul_lt_mul_of_pos_right hgt hlogP_pos
      linarith only [h1, hsqrt_mul, hJ_dom]
    have hexp := Real.exp_lt_exp.mpr hJlog
    have hPJ : exp ((J : ℝ) * log P) = P ^ J := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hP_pos J)]
    rw [hPJ] at hexp
    exact lt_of_le_of_lt hgs.upper hexp
  have hn_lt : (n : ℝ) < P ^ J := lt_of_lt_of_le (by exact_mod_cast hnn') hn'_lt.le
  have hsum_eq := sum_empCov_eq_of_choose_eq (P := P) (N := N) hP_pos.le hchoose
    hmn (show m' ≤ n' by omega) hn_lt hn'_lt
  -- Split off `j = 1` from `j ∈ Finset.Icc 2 J`.
  have hIcc : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_eq
  have hdiff_eq :
      (empCov P 1 N m + empCov P 1 N ((n - m : ℕ) : ℝ) - empCov P 1 N n) -
      (empCov P 1 N m' + empCov P 1 N ((n' - m' : ℕ) : ℝ) - empCov P 1 N n') =
      ∑ j ∈ Finset.Icc 2 J,
        ((empCov P j N m' + empCov P j N ((n' - m' : ℕ) : ℝ) - empCov P j N n') -
         (empCov P j N m + empCov P j N ((n - m : ℕ) : ℝ) - empCov P j N n)) := by
    rw [Finset.sum_sub_distrib]; linarith only [hsum_eq]
  rw [hdiff_eq]
  obtain ⟨hm_t, hn_t, hnm_t, hm'_t, hn'_t, hn'm'_t⟩ := isTargetVal_six hmm' hmn hnn'
  have hcov_j : ∀ (j : ℕ) (M : ℝ), j ∈ Finset.Icc 2 J → IsTargetVal n m n' m' M →
      |empCov P j N M| ≤ 300 / log P ^ (10 : ℕ) := by
    intro j M hj hM
    have hj_mem := Finset.mem_Icc.mp hj
    have hj_hi : (j : ℝ) ≤ Real.sqrt (log P) :=
      le_trans (by exact_mod_cast hj_mem.2) hJ_le
    exact hs.empCov_ge_two hj_mem.1 hj_hi hN.1 (le_trans hN.2.1 hgs.upper)
      hM.1 (le_trans hM.2.1 hgs.upper)
      (by simpa [pow_one] using hgs.dichotomy_target (by linarith [hs.hlogP_ge]) hN le_rfl)
      (hgs.dichotomy_target (by linarith [hs.hlogP_ge]) hM (by omega))
  have hterm : ∀ j ∈ Finset.Icc 2 J,
      |(empCov P j N m' + empCov P j N ((n' - m' : ℕ) : ℝ) - empCov P j N n') -
       (empCov P j N m + empCov P j N ((n - m : ℕ) : ℝ) - empCov P j N n)| ≤
        1800 / log P ^ (10 : ℕ) := by
    intro j hj
    have h1 := hcov_j j m' hj hm'_t
    have h2 := hcov_j j ((n' - m' : ℕ) : ℝ) hj hn'm'_t
    have h3 := hcov_j j n' hj hn'_t
    have h4 := hcov_j j m hj hm_t
    have h5 := hcov_j j ((n - m : ℕ) : ℝ) hj hnm_t
    have h6 := hcov_j j n hj hn_t
    have htri : ∀ a b c d e f : ℝ,
        |(a + b - c) - (d + e - f)| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
      intro a b c d e f
      have hsub1 := abs_sub (a + b - c) (d + e - f)
      have hsub2 := abs_sub (a + b) c
      have hsub3 := abs_sub (d + e) f
      have hadd1 := abs_add_le a b
      have hadd2 := abs_add_le d e
      linarith only [hsub1, hsub2, hsub3, hadd1, hadd2]
    have ht := htri (empCov P j N m') (empCov P j N ((n' - m' : ℕ) : ℝ)) (empCov P j N n')
      (empCov P j N m) (empCov P j N ((n - m : ℕ) : ℝ)) (empCov P j N n)
    have hsum6 : 300 / log P ^ (10 : ℕ) + 300 / log P ^ (10 : ℕ) + 300 / log P ^ (10 : ℕ) +
        300 / log P ^ (10 : ℕ) + 300 / log P ^ (10 : ℕ) + 300 / log P ^ (10 : ℕ) =
        1800 / log P ^ (10 : ℕ) := by ring
    linarith only [ht, h1, h2, h3, h4, h5, h6, hsum6]
  calc |∑ j ∈ Finset.Icc 2 J, _|
      ≤ ∑ j ∈ Finset.Icc 2 J, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Icc 2 J, (1800 / log P ^ (10 : ℕ)) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 J).card : ℝ) * (1800 / log P ^ (10 : ℕ)) := by simp
    _ ≤ (J : ℝ) * (1800 / log P ^ (10 : ℕ)) := by
        have hcard : (Finset.Icc 2 J).card ≤ J := by simp only [Nat.card_Icc]; omega
        gcongr
    _ ≤ log P * (1800 / log P ^ (10 : ℕ)) := by
        have hsqrt_le : Real.sqrt (log P) ≤ log P := by
          have : Real.sqrt (log P) ≤ Real.sqrt (log P ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith only [hs.hlogP_ge])
          rwa [Real.sqrt_sq hlogP_pos.le] at this
        exact mul_le_mul_of_nonneg_right (le_trans hJ_le hsqrt_le) (by positivity)
    _ ≤ covDelta P := by
        unfold covDelta
        rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hlogP_pos 10) (by positivity)]
        have hle1 : log P ^ ((1 : ℝ) / 1000) ≤ log P := by
          calc log P ^ ((1 : ℝ) / 1000) ≤ log P ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
            _ = log P := Real.rpow_one _
        have hpow8 : 1800 ≤ 250 * log P ^ (8 : ℕ) := by
          have h10 : (10 : ℝ) ≤ log P ^ (8 : ℕ) :=
            le_trans hs.hlogP_ge (le_self_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
          linarith only [h10]
        have hsplit : log P ^ (10 : ℕ) = log P ^ (8 : ℕ) * (log P * log P) := by
          have : log P * log P = log P ^ (2 : ℕ) := (sq _).symm
          rw [this, ← pow_add]
        rw [hsplit]
        have h1 : log P * 1800 * log P ^ ((1 : ℝ) / 1000) ≤ 1800 * (log P * log P) := by
          have hmul := mul_le_mul_of_nonneg_left hle1
            (mul_nonneg hlogP_pos.le (by norm_num : (0 : ℝ) ≤ 1800))
          linarith only [hmul]
        nlinarith only [h1, hpow8, mul_pos hlogP_pos hlogP_pos]

/-! ## The Three-Case Contradiction (`main.tex` lines 689–773) -/

/-- Core contradiction: if `P` satisfies `GoodScale`, `CovSetup`, and `covDelta P < 1 / 1000`,
then no two solutions `n.choose m = n'.choose m'` with `1 ≤ m' < m`, `2 * m ≤ n`, `2 * m' ≤ n'`
can exist! -/
theorem contradiction_of_goodScale {ε C₁ C₂ P : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hchoose : n.choose m = n'.choose m')
    (hm1 : 1 ≤ m) (h2m : 2 * m ≤ n) (_hm'1 : 1 ≤ m') (h2m' : 2 * m' ≤ n')
    (hmm' : m' < m) (hnn' : n < n')
    (hJ_dom : log P ^ ((3 : ℝ) / 2 - ε / 10) + log P < log P ^ ((3 : ℝ) / 2))
    (hdelta : covDelta P < 1 / 1000) :
    False := by
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hR_ge10 : (10 : ℝ) ≤ log P ^ ((1 : ℝ) / 100) := by
    have h1 : log P ^ ((1 : ℝ) / 1000) ≤ log P ^ ((1 : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
    linarith only [hs.hN0_ge, h1]
  have hmn : m ≤ n := by omega
  obtain ⟨hm_t, hn_t, hnm_t, hm'_t, hn'_t, hn'm'_t⟩ := isTargetVal_six hmm' hmn hnn'
  set δ := covDelta P
  -- Helper: `(2 * log P^(1/100) + 10) * P / log P^1000 < P * log P^1000`.
  have hsmall_mul : ∀ K : ℝ, K ≤ 2 * log P ^ ((1 : ℝ) / 100) + 10 →
      K * (P / log P ^ (1000 : ℕ)) < P * log P ^ (1000 : ℕ) := by
    intro K hK
    have hR_le : log P ^ ((1 : ℝ) / 100) ≤ log P := by
      calc log P ^ ((1 : ℝ) / 100) ≤ log P ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
        _ = log P := Real.rpow_one _
    have hK_le : K ≤ 3 * log P := by linarith only [hK, hR_le, hs.hlogP_ge]
    have h1 : K * (P / log P ^ (1000 : ℕ)) ≤ (3 * log P) * (P / log P ^ (1000 : ℕ)) :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    have h2 : (3 * log P) * (P / log P ^ (1000 : ℕ)) < P := by
      rw [mul_div_assoc', div_lt_iff₀ (pow_pos hlogP_pos 1000)]
      have hpow : 3 * log P < log P ^ (1000 : ℕ) := by
        have hsq : 3 * log P < log P ^ (2 : ℕ) := by nlinarith only [hs.hlogP_ge]
        exact lt_of_lt_of_le hsq (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega))
      nlinarith only [hpow, hP_pos]
    have h3 : P < P * log P ^ (1000 : ℕ) :=
      lt_mul_of_one_lt_right hP_pos (one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
    linarith only [h1, h2, h3]
  have hPlarge_gt_P100 : P / log P ^ (1000 : ℕ) < P * log P ^ (100 : ℕ) := by
    have hgt1 : 1 < log P ^ (1000 : ℕ) := one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega)
    have hgt2 : 1 < log P ^ (100 : ℕ) := one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega)
    have h1 : P / log P ^ (1000 : ℕ) < P := div_lt_self hP_pos hgt1
    have h2 : P < P * log P ^ (100 : ℕ) := lt_mul_of_one_lt_right hP_pos hgt2
    linarith only [h1, h2]
  have hPlarge_gt : P / log P ^ (1000 : ℕ) < P * log P ^ (1000 : ℕ) := by
    have hgt1 : 1 < log P ^ (1000 : ℕ) := one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega)
    have h1 : P / log P ^ (1000 : ℕ) < P := div_lt_self hP_pos hgt1
    have h2 : P < P * log P ^ (1000 : ℕ) := lt_mul_of_one_lt_right hP_pos hgt1
    linarith only [h1, h2]
  -- =========================================================================
  -- CASE 1: `m' ≈ 0`
  -- =========================================================================
  by_cases hm'0 : approx P (m' : ℝ) 0
  · have hm'_sm : (m' : ℝ) ≤ P / log P ^ (1000 : ℕ) := by
      unfold approx at hm'0; rwa [sub_zero, abs_of_nonneg (Nat.cast_nonneg m')] at hm'0
    -- From Lemma 3.1(iii), `m - m' ≥ P * (log P)^100`, hence `m ≥ P * (log P)^1000`.
    have hm_sep : P * log P ^ (100 : ℕ) ≤ (m : ℝ) - m' := by
      rcases hgs.separation with h1 | ⟨_, hm'_ge, _⟩
      · exact h1
      · linarith only [hm'_sm, hm'_ge, hPlarge_gt_P100]
    have hm_lo : P * log P ^ (1000 : ℕ) ≤ (m : ℝ) := by
      rcases hgs.dichotomy_target (by linarith [hs.hlogP_ge]) hm_t le_rfl with hsm | hlg
      · exfalso
        have hm'_nn : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
        rw [pow_one] at hsm
        linarith only [hm_sep, hsm, hm'_nn, hPlarge_gt_P100]
      · simpa [pow_one] using hlg
    have hnm_lo : P * log P ^ (1000 : ℕ) ≤ ((n - m : ℕ) : ℝ) :=
      le_trans hm_lo (by exact_mod_cast (show m ≤ n - m by omega))
    have hn_lo : P * log P ^ (1000 : ℕ) ≤ (n : ℝ) :=
      le_trans hm_lo (by exact_mod_cast (show m ≤ n by omega))
    have hn'm'_lo : P * log P ^ (1000 : ℕ) ≤ ((n' - m' : ℕ) : ℝ) :=
      le_trans hm_lo (by exact_mod_cast (show m ≤ n' - m' by omega))
    have hn'_lo : P * log P ^ (1000 : ℕ) ≤ (n' : ℝ) :=
      le_trans hm_lo (by exact_mod_cast (show m ≤ n' by omega))
    -- Apply (3.15) with `N = m`.
    have hid := hs.empCov_one_identity hgs hchoose hmm' hmn hnn' hm_t hJ_dom
    have hc_mm' : |empCov P 1 m m'| ≤ δ := by
      have h := empCov_small (j := 1) hs.hP_ge2 (by linarith [hs.hlogP_ge])
        hs.primeWindow_nonempty (Nat.cast_nonneg m) (Nat.cast_nonneg m')
        (Or.inr (by simpa [pow_one] using hm'_sm))
      have hle : 2 / log P ^ (1000 : ℕ) ≤ covDelta P := by
        unfold covDelta
        rw [div_le_div_iff₀ (pow_pos hlogP_pos 1000) (by positivity)]
        have h1 : log P ^ ((1 : ℝ) / 1000) ≤ log P := by
          calc log P ^ ((1 : ℝ) / 1000) ≤ log P ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
            _ = log P := Real.rpow_one _
        have hpow : log P ≤ log P ^ (1000 : ℕ) :=
          le_self_pow₀ (by linarith [hs.hlogP_ge]) (by omega)
        nlinarith only [h1, hpow, hs.hlogP_ge]
      exact le_trans h hle
    have hc_mm := hs.empCov_one_self hgs hm_t hm_lo
    have hc_congr : |empCov P 1 m ((n' - m' : ℕ) : ℝ) - empCov P 1 m n'| ≤ 2 * δ := by
      apply hs.empCov_one_congr_right hgs hm_t hn'm'_t hn'_t hm_lo hn'm'_lo hn'_lo
      intro a b _ _ _ ha_le hb_le
      have hsub_cast : ((n' - m' : ℕ) : ℝ) = (n' : ℝ) - (m' : ℝ) :=
        Nat.cast_sub (show m' ≤ n' by omega)
      constructor
      · intro h1
        have hlt : |(a : ℝ) * m + (0 : ℤ) * m' + (0 : ℤ) * n + (-(b : ℤ) : ℤ) * n'| <
            P * log P ^ (1000 : ℕ) := by
          have heq : (a : ℝ) * m + (0 : ℤ) * m' + (0 : ℤ) * n + (-(b : ℤ) : ℤ) * n' =
              ((a : ℝ) * m - (b : ℝ) * ((n' - m' : ℕ) : ℝ)) - (b : ℝ) * m' := by
            rw [hsub_cast]; push_cast; ring
          rw [heq]
          have htri := abs_sub ((a : ℝ) * m - (b : ℝ) * ((n' - m' : ℕ) : ℝ)) ((b : ℝ) * m')
          rw [abs_mul, Nat.abs_cast, Nat.abs_cast] at htri
          have hbm' : (b : ℝ) * m' ≤ log P ^ ((1 : ℝ) / 100) * (P / log P ^ (1000 : ℕ)) :=
            mul_le_mul hb_le hm'_sm (Nat.cast_nonneg m') (by positivity)
          have hsum : |(a : ℝ) * m - (b : ℝ) * ((n' - m' : ℕ) : ℝ)| + (b : ℝ) * m' ≤
              (log P ^ ((1 : ℝ) / 100) + 1) * (P / log P ^ (1000 : ℕ)) := by
            unfold approx at h1; linarith only [h1, hbm']
          exact lt_of_le_of_lt (le_trans htri hsum)
            (hsmall_mul (log P ^ ((1 : ℝ) / 100) + 1) (by linarith only [hR_ge10]))
        have hz := hgs.approx_zero_of_lt (a := (a : ℤ)) (a' := 0) (b := 0) (b' := -(b : ℤ))
          (by simpa using ha_le) (by simp only [Int.cast_zero, abs_zero]; positivity)
          (by simp only [Int.cast_zero, abs_zero]; positivity)
          (by simpa using hb_le) (by simpa using hlt)
        unfold approx at hz ⊢
        convert hz using 1
        congr 1; push_cast; ring
      · intro h2
        have hlt : |(a : ℝ) * m + (b : ℤ) * m' + (0 : ℤ) * n + (-(b : ℤ) : ℤ) * n'| <
            P * log P ^ (1000 : ℕ) := by
          have heq : (a : ℝ) * m + (b : ℤ) * m' + (0 : ℤ) * n + (-(b : ℤ) : ℤ) * n' =
              ((a : ℝ) * m - (b : ℝ) * n') + (b : ℝ) * m' := by push_cast; ring
          rw [heq]
          have htri := abs_add_le ((a : ℝ) * m - (b : ℝ) * n') ((b : ℝ) * m')
          rw [abs_mul, Nat.abs_cast, Nat.abs_cast] at htri
          have hbm' : (b : ℝ) * m' ≤ log P ^ ((1 : ℝ) / 100) * (P / log P ^ (1000 : ℕ)) :=
            mul_le_mul hb_le hm'_sm (Nat.cast_nonneg m') (by positivity)
          have hsum : |(a : ℝ) * m - (b : ℝ) * n'| + (b : ℝ) * m' ≤
              (log P ^ ((1 : ℝ) / 100) + 1) * (P / log P ^ (1000 : ℕ)) := by
            unfold approx at h2; linarith only [h2, hbm']
          exact lt_of_le_of_lt (le_trans htri hsum)
            (hsmall_mul (log P ^ ((1 : ℝ) / 100) + 1) (by linarith only [hR_ge10]))
        have hz := hgs.approx_zero_of_lt (a := (a : ℤ)) (a' := (b : ℤ)) (b := 0) (b' := -(b : ℤ))
          (by simpa using ha_le) (by simpa using hb_le)
          (by simp only [Int.cast_zero, abs_zero]; positivity)
          (by simpa using hb_le) (by simpa using hlt)
        unfold approx at hz ⊢
        convert hz using 1
        congr 1; rw [hsub_cast]; push_cast; ring
    have hc_nm_ge := hs.empCov_one_ge_neg_delta hgs hm_t hnm_t hm_lo hnm_lo
    have hc_mn_le : empCov P 1 m n ≤ 1 / 24 + δ := by
      apply hs.empCov_one_le_half hgs hm_t hn_t hm_lo hn_lo
      intro hap
      unfold approx at hap
      have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hmnR])] at hap
      have hge : (m : ℝ) ≤ (n : ℝ) - m := by
        have h2mR : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
        linarith only [h2mR]
      linarith only [hap, hge, hm_lo, hPlarge_gt]
    have h1 := (abs_le.mp hid).2
    have h2 := (abs_le.mp hc_mm).1
    have h3 := (abs_le.mp hc_mm').2
    have h4 := (abs_le.mp hc_congr).2
    linarith only [h1, h2, h3, h4, hc_nm_ge, hc_mn_le, hdelta]
  -- =========================================================================
  -- Now `m' ≉ 0`, so ALL SIX quantities are `≥ P * (log P)^1000`.
  -- =========================================================================
  have hm'_lo : P * log P ^ (1000 : ℕ) ≤ (m' : ℝ) := by
    rcases hgs.dichotomy_target (by linarith [hs.hlogP_ge]) hm'_t le_rfl with hsm | hlg
    · exfalso; apply hm'0; unfold approx
      rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg m')]
      simpa [pow_one] using hsm
    · simpa [pow_one] using hlg
  have hm_lo : P * log P ^ (1000 : ℕ) ≤ (m : ℝ) :=
    le_trans hm'_lo (by exact_mod_cast hmm'.le)
  have hnm_lo : P * log P ^ (1000 : ℕ) ≤ ((n - m : ℕ) : ℝ) :=
    le_trans hm_lo (by exact_mod_cast (show m ≤ n - m by omega))
  have hn_lo : P * log P ^ (1000 : ℕ) ≤ (n : ℝ) :=
    le_trans hm_lo (by exact_mod_cast hmn)
  have hn'm'_lo : P * log P ^ (1000 : ℕ) ≤ ((n' - m' : ℕ) : ℝ) :=
    le_trans hm'_lo (by exact_mod_cast (show m' ≤ n' - m' by omega))
  have hn'_lo : P * log P ^ (1000 : ℕ) ≤ (n' : ℝ) :=
    le_trans hn_lo (by exact_mod_cast hnn'.le)
  -- =========================================================================
  -- CASE 2: `m ≉ m'` and `m' ≉ 0`
  -- =========================================================================
  by_cases hmm'_ap : approx P (m : ℝ) (m' : ℝ)
  · -- =======================================================================
    -- CASE 3: `m ≈ m'` and `m' ≉ 0`
    -- =======================================================================
    have hn'_sep : P * log P ^ (100 : ℕ) ≤ (n' : ℝ) - n := by
      rcases hgs.separation with h1 | ⟨_, _, h3⟩
      · exfalso
        unfold approx at hmm'_ap
        have hm'mR : (m' : ℝ) ≤ m := by exact_mod_cast hmm'.le
        rw [abs_of_nonneg (by linarith only [hm'mR])] at hmm'_ap
        linarith only [h1, hmm'_ap, hPlarge_gt_P100]
      · exact h3
    have hnn'_not_ap : ¬ approx P (n : ℝ) (n' : ℝ) := by
      intro hap
      unfold approx at hap
      have hnn'R : (n : ℝ) ≤ n' := by exact_mod_cast hnn'.le
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hnn'R])] at hap
      linarith only [hap, hn'_sep, hPlarge_gt_P100]
    -- Apply (3.15) with `N = n`.
    have hid := hs.empCov_one_identity hgs hchoose hmm' hmn hnn' hn_t hJ_dom
    have hc_nn := hs.empCov_one_self hgs hn_t hn_lo
    have hc_congr : |empCov P 1 n m - empCov P 1 n m'| ≤ 2 * δ := by
      apply hs.empCov_one_congr_right hgs hn_t hm_t hm'_t hn_lo hm_lo hm'_lo
      intro a b _ _ _ ha_le hb_le
      constructor
      · intro h1
        have hlt : |((0 : ℤ) : ℝ) * m + ((-(b : ℤ) : ℤ) : ℝ) * m' +
            ((a : ℤ) : ℝ) * n + ((0 : ℤ) : ℝ) * n'| <
            P * log P ^ (1000 : ℕ) := by
          have heq : ((0 : ℤ) : ℝ) * m + ((-(b : ℤ) : ℤ) : ℝ) * m' +
              ((a : ℤ) : ℝ) * n + ((0 : ℤ) : ℝ) * n' =
              ((a : ℝ) * n - (b : ℝ) * m) + (b : ℝ) * ((m : ℝ) - m') := by push_cast; ring
          rw [heq]
          have htri := abs_add_le ((a : ℝ) * n - (b : ℝ) * m) ((b : ℝ) * ((m : ℝ) - m'))
          rw [abs_mul, Nat.abs_cast] at htri
          have hbm : (b : ℝ) * |(m : ℝ) - m'| ≤
              log P ^ ((1 : ℝ) / 100) * (P / log P ^ (1000 : ℕ)) :=
            mul_le_mul hb_le hmm'_ap (abs_nonneg _) (by positivity)
          have hsum : |(a : ℝ) * n - (b : ℝ) * m| + (b : ℝ) * |(m : ℝ) - m'| ≤
              (log P ^ ((1 : ℝ) / 100) + 1) * (P / log P ^ (1000 : ℕ)) := by
            unfold approx at h1; linarith only [h1, hbm]
          exact lt_of_le_of_lt (le_trans htri hsum)
            (hsmall_mul (log P ^ ((1 : ℝ) / 100) + 1) (by linarith only [hR_ge10]))
        have hz := hgs.approx_zero_of_lt (a := 0) (a' := -(b : ℤ)) (b := (a : ℤ)) (b' := 0)
          (by simp only [Int.cast_zero, abs_zero]; positivity) (by simpa using hb_le)
          (by simpa using ha_le) (by simp only [Int.cast_zero, abs_zero]; positivity) hlt
        unfold approx at hz ⊢
        convert hz using 1; congr 1; push_cast; ring
      · intro h2
        have hlt : |((-(b : ℤ) : ℤ) : ℝ) * m + ((0 : ℤ) : ℝ) * m' +
            ((a : ℤ) : ℝ) * n + ((0 : ℤ) : ℝ) * n'| <
            P * log P ^ (1000 : ℕ) := by
          have heq : ((-(b : ℤ) : ℤ) : ℝ) * m + ((0 : ℤ) : ℝ) * m' +
              ((a : ℤ) : ℝ) * n + ((0 : ℤ) : ℝ) * n' =
              ((a : ℝ) * n - (b : ℝ) * m') - (b : ℝ) * ((m : ℝ) - m') := by push_cast; ring
          rw [heq]
          have htri := abs_sub ((a : ℝ) * n - (b : ℝ) * m') ((b : ℝ) * ((m : ℝ) - m'))
          rw [abs_mul, Nat.abs_cast] at htri
          have hbm : (b : ℝ) * |(m : ℝ) - m'| ≤
              log P ^ ((1 : ℝ) / 100) * (P / log P ^ (1000 : ℕ)) :=
            mul_le_mul hb_le hmm'_ap (abs_nonneg _) (by positivity)
          have hsum : |(a : ℝ) * n - (b : ℝ) * m'| + (b : ℝ) * |(m : ℝ) - m'| ≤
              (log P ^ ((1 : ℝ) / 100) + 1) * (P / log P ^ (1000 : ℕ)) := by
            unfold approx at h2; linarith only [h2, hbm]
          exact lt_of_le_of_lt (le_trans htri hsum)
            (hsmall_mul (log P ^ ((1 : ℝ) / 100) + 1) (by linarith only [hR_ge10]))
        have hz := hgs.approx_zero_of_lt (a := -(b : ℤ)) (a' := 0) (b := (a : ℤ)) (b' := 0)
          (by simpa using hb_le) (by simp only [Int.cast_zero, abs_zero]; positivity)
          (by simpa using ha_le) (by simp only [Int.cast_zero, abs_zero]; positivity) hlt
        unfold approx at hz ⊢
        convert hz using 1; congr 1; push_cast; ring
    -- `c_1(n, n - m) + c_1(n, n') = 1/12 + c_1(n, n' - m') + O(δ)` (Eq. 3.22).
    have heq322 : 1 / 12 + empCov P 1 n ((n' - m' : ℕ) : ℝ) - 4 * δ ≤
        empCov P 1 n ((n - m : ℕ) : ℝ) + empCov P 1 n n' := by
      have h1 := (abs_le.mp hid).1
      have h2 := (abs_le.mp hc_nn).1
      have h3 := (abs_le.mp hc_congr).2
      linarith only [h1, h2, h3]
    -- Upper bounds on `c_1(n, n - m)` and `c_1(n, n')`.
    have hn_not_nm : ¬ approx P (n : ℝ) ((n - m : ℕ) : ℝ) := by
      intro hap; unfold approx at hap
      rw [Nat.cast_sub hmn, show (n : ℝ) - ((n : ℝ) - m) = m by ring,
        abs_of_nonneg (Nat.cast_nonneg m)] at hap
      linarith only [hap, hm_lo, hPlarge_gt]
    have h2n_not_nm : ¬ approx P (2 * (n : ℝ)) ((n - m : ℕ) : ℝ) := by
      intro hap; unfold approx at hap
      rw [Nat.cast_sub hmn, show 2 * (n : ℝ) - ((n : ℝ) - m) = n + m by ring,
        abs_of_nonneg (by positivity)] at hap
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith only [hap, hn_lo, hm_nn, hPlarge_gt]
    have hn_not_2n' : ¬ approx P (n : ℝ) (2 * (n' : ℝ)) := by
      intro hap; unfold approx at hap
      have hnn'R : (n : ℝ) ≤ n' := by exact_mod_cast hnn'.le
      have hn'_nn : (0 : ℝ) ≤ n' := Nat.cast_nonneg n'
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hnn'R, hn'_nn])] at hap
      have hge : (n' : ℝ) ≤ 2 * (n' : ℝ) - n := by linarith only [hnn'R]
      linarith only [hap, hge, hn'_lo, hPlarge_gt]
    have hc_nm_half := hs.empCov_one_le_half hgs hn_t hnm_t hn_lo hnm_lo hn_not_nm
    have hc_n'_half := hs.empCov_one_le_half hgs hn_t hn'_t hn_lo hn'_lo hnn'_not_ap
    by_cases hboth : approx P (n : ℝ) (2 * ((n - m : ℕ) : ℝ)) ∧ approx P (2 * (n : ℝ)) (n' : ℝ)
    · -- Both `n ≈ 2*(n - m)` and `2*n ≈ n'`, forcing `3*n ≈ 2*(n' - m')`!
      obtain ⟨h_nm, h_2n⟩ := hboth
      have h32 : approx P ((3 : ℕ) * (n : ℝ)) ((2 : ℕ) * ((n' - m' : ℕ) : ℝ)) := by
        have hlt : |((0 : ℤ) : ℝ) * m + ((2 : ℤ) : ℝ) * m' +
            ((3 : ℤ) : ℝ) * n + ((-2 : ℤ) : ℝ) * n'| <
            P * log P ^ (1000 : ℕ) := by
          have heq : ((0 : ℤ) : ℝ) * m + ((2 : ℤ) : ℝ) * m' +
              ((3 : ℤ) : ℝ) * n + ((-2 : ℤ) : ℝ) * n' =
              2 * (2 * (n : ℝ) - n') + ((n : ℝ) - 2 * ((n - m : ℕ) : ℝ)) -
              2 * ((m : ℝ) - m') := by
            rw [Nat.cast_sub hmn]; push_cast; ring
          rw [heq]
          have htri1 := abs_sub (2 * (2 * (n : ℝ) - n') + ((n : ℝ) - 2 * ((n - m : ℕ) : ℝ)))
            (2 * ((m : ℝ) - m'))
          have htri2 := abs_add_le (2 * (2 * (n : ℝ) - n')) ((n : ℝ) - 2 * ((n - m : ℕ) : ℝ))
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri1 htri2
          have hsum : 2 * |2 * (n : ℝ) - n'| + |(n : ℝ) - 2 * ((n - m : ℕ) : ℝ)| +
              2 * |(m : ℝ) - m'| ≤ 5 * (P / log P ^ (1000 : ℕ)) := by
            unfold approx at h_nm h_2n hmm'_ap
            linarith only [h_nm, h_2n, hmm'_ap]
          exact lt_of_le_of_lt (by linarith only [htri1, htri2, hsum])
            (hsmall_mul 5 (by linarith only [hR_ge10]))
        have hz := hgs.approx_zero_of_lt (a := 0) (a' := 2) (b := 3) (b' := -2)
          (by simp only [Int.cast_zero, abs_zero]; positivity)
          (by norm_num; linarith only [hR_ge10])
          (by norm_num; linarith only [hR_ge10]) (by norm_num; linarith only [hR_ge10]) hlt
        unfold approx at hz ⊢
        convert hz using 1
        congr 1; rw [Nat.cast_sub (show m' ≤ n' by omega)]; push_cast; ring
      have hc_32 := hs.empCov_resonant hgs hn_t hn'm'_t hn_lo hn'm'_lo
        (a := 3) (b := 2) (by norm_num) (by norm_num) (by decide)
        (by norm_num; linarith only [hR_ge10]) (by norm_num; linarith only [hR_ge10]) h32
      have hlo32 : 1 / 72 - δ ≤ empCov P 1 n ((n' - m' : ℕ) : ℝ) := by
        have hlo := (abs_le.mp hc_32).1
        change -δ ≤ empCov P 1 n ((n' - m' : ℕ) : ℝ) -
          1 / (12 * ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) at hlo
        norm_num at hlo
        linarith only [hlo]
      linarith only [heq322, hlo32, hc_nm_half, hc_n'_half, hdelta]
    · -- At least one of `n ≈ 2*(n - m)` or `2*n ≈ n'` fails!
      have hc_ge := hs.empCov_one_ge_neg_delta hgs hn_t hn'm'_t hn_lo hn'm'_lo
      rw [not_and_or] at hboth
      rcases hboth with hnot1 | hnot2
      · have hc_third := hs.empCov_one_le_third hgs hn_t hnm_t hn_lo hnm_lo
          hn_not_nm h2n_not_nm hnot1
        linarith only [heq322, hc_ge, hc_third, hc_n'_half, hdelta]
      · have hc_third := hs.empCov_one_le_third hgs hn_t hn'_t hn_lo hn'_lo
          hnn'_not_ap hnot2 hn_not_2n'
        linarith only [heq322, hc_ge, hc_nm_half, hc_third, hdelta]
  · -- =======================================================================
    -- CASE 2: `m ≉ m'` and `m' ≉ 0`
    -- =======================================================================
    have hid := hs.empCov_one_identity hgs hchoose hmm' hmn hnn' hm'_t hJ_dom
    have hc_m'm' := hs.empCov_one_self hgs hm'_t hm'_lo
    -- Show `c_1(m', n' - m') - c_1(m', n') ≥ -2 * δ`.
    have hdiff_rhs : -2 * δ ≤ empCov P 1 m' ((n' - m' : ℕ) : ℝ) - empCov P 1 m' n' := by
      by_cases hres : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
          (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧ (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧
          approx P ((a : ℝ) * m') ((b : ℝ) * n')
      · obtain ⟨a, b, ha1, hb1, hcop, ha_le, hb_le, hrel⟩ := hres
        -- Necessarily `a > b` (since `n' ≥ 2 * m'`).
        have hba : b < a := by
          by_contra hle
          have hbn'_ge : (a : ℝ) * m' + m' ≤ (b : ℝ) * n' := by
            have h1 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show a ≤ b by omega)
            have h2 : 2 * (m' : ℝ) ≤ (n' : ℝ) := by exact_mod_cast h2m'
            have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
            nlinarith only [h1, h2, hb_ge1, Nat.cast_nonneg (α := ℝ) m']
          unfold approx at hrel
          rw [abs_sub_comm, abs_of_nonneg (by linarith only [hbn'_ge, Nat.cast_nonneg (α := ℝ) m'])]
            at hrel
          linarith only [hrel, hbn'_ge, hm'_lo, hPlarge_gt]
        have hab_sub_ge1 : 1 ≤ a - b := by omega
        have hab_sub_le : ((a - b : ℕ) : ℝ) ≤ log P ^ ((1 : ℝ) / 100) := by
          have : ((a - b : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a b
          linarith only [this, ha_le]
        have hcop_sub : Nat.Coprime (a - b) b := by
          rw [← Nat.isCoprime_iff_coprime]
          obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
          refine ⟨u, u + v, ?_⟩
          rw [Nat.cast_sub hba.le]
          calc u * ((a : ℤ) - (b : ℤ)) + (u + v) * (b : ℤ) = u * (a : ℤ) + v * (b : ℤ) := by ring
            _ = 1 := huv
        have hrel_sub : approx P (((a - b : ℕ) : ℝ) * m') ((b : ℝ) * ((n' - m' : ℕ) : ℝ)) := by
          unfold approx at hrel ⊢
          have heq : ((a - b : ℕ) : ℝ) * m' - (b : ℝ) * ((n' - m' : ℕ) : ℝ) =
              (a : ℝ) * m' - (b : ℝ) * n' := by
            rw [Nat.cast_sub hba.le, Nat.cast_sub (show m' ≤ n' by omega)]; ring
          rwa [heq]
        have hc1 := hs.empCov_resonant hgs hm'_t hn'm'_t hm'_lo hn'm'_lo
          hab_sub_ge1 hb1 hcop_sub hab_sub_le hb_le hrel_sub
        have hc2 := hs.empCov_resonant hgs hm'_t hn'_t hm'_lo hn'_lo
          ha1 hb1 hcop ha_le hb_le hrel
        have hmono : 1 / (12 * (a : ℝ) * (b : ℝ)) ≤ 1 / (12 * ((a - b : ℕ) : ℝ) * (b : ℝ)) := by
          have hsub_pos : (0 : ℝ) < ((a - b : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - b by omega)
          have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
          have hle : ((a - b : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sub_le a b
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by nlinarith only [hle, hb_pos])
        have h1 : -δ ≤ empCov P 1 m' ((n' - m' : ℕ) : ℝ) -
            1 / (12 * ((a - b : ℕ) : ℝ) * (b : ℝ)) := (abs_le.mp hc1).1
        have h2 : empCov P 1 m' n' - 1 / (12 * (a : ℝ) * (b : ℝ)) ≤ δ := (abs_le.mp hc2).2
        linarith only [h1, h2, hmono]
      · push Not at hres
        have hc2 := hs.empCov_nonresonant hgs hm'_t hn'_t hm'_lo hn'_lo
          fun a b ha1 hb1 hcop ha_le hb_le => lt_of_not_ge (hres a b ha1 hb1 hcop ha_le hb_le)
        have hc1 := hs.empCov_one_ge_neg_delta hgs hm'_t hn'm'_t hm'_lo hn'm'_lo
        have h2 : empCov P 1 m' n' ≤ δ := (abs_le.mp hc2).2
        linarith only [hc1, h2]
    -- Eq. (3.19): `c_1(m', m) + c_1(m', n - m) - c_1(m', n) ≥ 1/12 - 4 * δ`.
    have heq319 : 1 / 12 - 4 * δ ≤
        empCov P 1 m' m + empCov P 1 m' ((n - m : ℕ) : ℝ) - empCov P 1 m' n := by
      have h1 := (abs_le.mp hid).1
      have h2 := (abs_le.mp hc_m'm').1
      linarith only [h1, h2, hdiff_rhs]
    -- Show `m' ≉ m`, `m' ≉ n - m`, `m' ≉ 2*m`, `m' ≉ 2*(n - m)`.
    have hm'_not_m : ¬ approx P (m' : ℝ) (m : ℝ) := fun h => hmm'_ap (approx_symm h)
    have hm_sub_m'_lo : P * log P ^ (1000 : ℕ) ≤ (m : ℝ) - m' := by
      have hge := hgs.ge_of_not_approx_zero (a := 1) (a' := -1) (b := 0) (b' := 0)
        (by norm_num; linarith only [hR_ge10]) (by norm_num; linarith only [hR_ge10])
        (by simp only [Int.cast_zero, abs_zero]; positivity)
        (by simp only [Int.cast_zero, abs_zero]; positivity) (by
          intro h; apply hmm'_ap; unfold approx at h ⊢; convert h using 1; congr 1; push_cast; ring)
      have heq : ((1 : ℤ) : ℝ) * m + ((-1 : ℤ) : ℝ) * m' + ((0 : ℤ) : ℝ) * n + ((0 : ℤ) : ℝ) * n' =
          (m : ℝ) - m' := by push_cast; ring
      have hm'mR : (m' : ℝ) ≤ m := by exact_mod_cast hmm'.le
      rw [heq, abs_of_nonneg (by linarith only [hm'mR])] at hge
      exact hge
    have hm'_not_nm : ¬ approx P (m' : ℝ) ((n - m : ℕ) : ℝ) := by
      intro hap; unfold approx at hap
      have hle : (m : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (show m ≤ n - m by omega)
      have hpos : (m : ℝ) - m' ≤ ((n - m : ℕ) : ℝ) - m' := by linarith only [hle]
      have hm'le : (m' : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (show m' ≤ n - m by omega)
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hm'le])] at hap
      linarith only [hap, hpos, hm_sub_m'_lo, hPlarge_gt]
    have hm'_not_2m : ¬ approx P (m' : ℝ) (2 * (m : ℝ)) := by
      intro hap; unfold approx at hap
      have hlt : (m' : ℝ) ≤ m := by exact_mod_cast hmm'.le
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hlt, Nat.cast_nonneg (α := ℝ) m])] at hap
      linarith only [hap, hlt, hm_lo, hPlarge_gt]
    have hm'_not_2nm : ¬ approx P (m' : ℝ) (2 * ((n - m : ℕ) : ℝ)) := by
      intro hap; unfold approx at hap
      have hlt : (m' : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (show m' ≤ n - m by omega)
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [hlt, Nat.cast_nonneg (α := ℝ) (n - m)])]
        at hap
      linarith only [hap, hlt, hnm_lo, hPlarge_gt]
    have hc_m_half := hs.empCov_one_le_half hgs hm'_t hm_t hm'_lo hm_lo hm'_not_m
    have hc_nm_half := hs.empCov_one_le_half hgs hm'_t hnm_t hm'_lo hnm_lo hm'_not_nm
    by_cases hboth : approx P (2 * (m' : ℝ)) (m : ℝ) ∧ approx P (2 * (m' : ℝ)) ((n - m : ℕ) : ℝ)
    · -- Both `2*m' ≈ m` and `2*m' ≈ n - m`, forcing `4*m' ≈ n`!
      obtain ⟨h_2m', h_2nm'⟩ := hboth
      have h41 : approx P ((4 : ℕ) * (m' : ℝ)) ((1 : ℕ) * (n : ℝ)) := by
        have hlt : |((0 : ℤ) : ℝ) * m + ((4 : ℤ) : ℝ) * m' +
            ((-1 : ℤ) : ℝ) * n + ((0 : ℤ) : ℝ) * n'| <
            P * log P ^ (1000 : ℕ) := by
          have heq : ((0 : ℤ) : ℝ) * m + ((4 : ℤ) : ℝ) * m' +
              ((-1 : ℤ) : ℝ) * n + ((0 : ℤ) : ℝ) * n' =
              (2 * (m' : ℝ) - m) + (2 * (m' : ℝ) - ((n - m : ℕ) : ℝ)) := by
            rw [Nat.cast_sub hmn]; push_cast; ring
          rw [heq]
          have htri := abs_add_le (2 * (m' : ℝ) - m) (2 * (m' : ℝ) - ((n - m : ℕ) : ℝ))
          have hsum : |2 * (m' : ℝ) - m| + |2 * (m' : ℝ) - ((n - m : ℕ) : ℝ)| ≤
              2 * (P / log P ^ (1000 : ℕ)) := by
            unfold approx at h_2m' h_2nm'; linarith only [h_2m', h_2nm']
          exact lt_of_le_of_lt (le_trans htri hsum) (hsmall_mul 2 (by linarith only [hR_ge10]))
        have hz := hgs.approx_zero_of_lt (a := 0) (a' := 4) (b := -1) (b' := 0)
          (by simp only [Int.cast_zero, abs_zero]; positivity)
          (by norm_num; linarith only [hR_ge10])
          (by norm_num; linarith only [hR_ge10])
          (by simp only [Int.cast_zero, abs_zero]; positivity) hlt
        unfold approx at hz ⊢
        convert hz using 1; congr 1; push_cast; ring
      have hc_41 := hs.empCov_resonant hgs hm'_t hn_t hm'_lo hn_lo
        (a := 4) (b := 1) (by norm_num) (by norm_num) (by decide)
        (by norm_num; linarith only [hR_ge10]) (by norm_num; linarith only [hR_ge10]) h41
      have hlo41 : 1 / 48 - δ ≤ empCov P 1 m' n := by
        have hlo := (abs_le.mp hc_41).1
        change -δ ≤ empCov P 1 m' n - 1 / (12 * ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) at hlo
        norm_num at hlo
        linarith only [hlo]
      linarith only [heq319, hlo41, hc_m_half, hc_nm_half, hdelta]
    · have hc_n_ge := hs.empCov_one_ge_neg_delta hgs hm'_t hn_t hm'_lo hn_lo
      rw [not_and_or] at hboth
      rcases hboth with hnot1 | hnot2
      · have hc_third := hs.empCov_one_le_third hgs hm'_t hm_t hm'_lo hm_lo
          hm'_not_m hnot1 hm'_not_2m
        linarith only [heq319, hc_n_ge, hc_third, hc_nm_half, hdelta]
      · have hc_third := hs.empCov_one_le_third hgs hm'_t hnm_t hm'_lo hnm_lo
          hm'_not_nm hnot2 hm'_not_2nm
        linarith only [heq319, hc_n_ge, hc_m_half, hc_third, hdelta]

/-! ## Deduction of Proposition 1.9 -/

/-- **Proposition 1.9** (Distance bound) of Matomäki–Radziwiłł–Shao–Tao–Teräväinen
(arXiv:2106.03335), deduced from `Proposition1_12_i` and `Proposition1_12_ii`. -/
theorem proposition1_9 (_hPNT : StrongPNT)
    (h12i : Proposition1_12_i) (h12ii : Proposition1_12_ii) :
    Proposition1_9 := by
  intro ε hε
  -- Reduce to `ε₀ = min ε (1/10) ∈ (0, 1/10]`.
  set ε₀ : ℝ := min ε ((1 : ℝ) / 10)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  -- Obtain `CovSetup` threshold `P₀`, enlarge to `P₁` so `covDelta P < 1/1000` and `hJ_dom` hold.
  obtain ⟨C₁, C₂, P₀, hCov⟩ := exists_covSetup hε₀_pos hε₀_lt1 h12i h12ii
  obtain ⟨L_delta, _, hL_delta⟩ := mul_rpow_le_rpow_eventually
    (a := (0 : ℝ)) (b := (1 : ℝ) / 1000) (C := 300000) (by norm_num)
  obtain ⟨L_J1, _, hL_J1⟩ := mul_rpow_le_rpow_eventually
    (a := (3 : ℝ) / 2 - ε₀ / 10) (b := (3 : ℝ) / 2) (C := 3) (by linarith)
  obtain ⟨L_J2, _, hL_J2⟩ := mul_rpow_le_rpow_eventually
    (a := (1 : ℝ)) (b := (3 : ℝ) / 2) (C := 3) (by norm_num)
  set L₁ : ℝ := max (max L_delta (max L_J1 L_J2)) 10
  set P₁ : ℝ := max P₀ (exp L₁)
  -- Obtain Lemma 3.1 threshold `N₀` for `(ε₀, P₁)`.
  obtain ⟨N₀, hScale⟩ := exists_good_scale (ε := ε₀) (P₀ := P₁) hε₀_pos hε₀_lt1
  set t₀ : ℕ := ⌈exp (N₀ : ℝ)⌉₊ + 2
  refine ⟨max 1 (t₀ : ℝ), by positivity, fun t n m n' m' ht hn hn' hm1 h2m hm'1 h2m' => ?_⟩
  have hnn'_ge4 : 4 ≤ n + n' := by omega
  have hlog_sum_ge1 : 1 ≤ log ((n + n' : ℕ) : ℝ) := by
    have h4 : exp 1 ≤ ((n + n' : ℕ) : ℝ) := by
      have hexp : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4R : (4 : ℝ) ≤ ((n + n' : ℕ) : ℝ) := by exact_mod_cast hnn'_ge4
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h4
  have hexp_ge1 : 1 ≤ exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
    Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  -- Small `t < t₀`: trivial from `m, m', n, n' ≤ t ≤ t₀ ≤ C`.
  by_cases ht_small : t < t₀
  · have hb1 := solution_bounds ht hn
    have hb2 := solution_bounds ht hn'
    have hm_le : (m : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast (show m ≤ t₀ by omega)
    have hm'_le : (m' : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast (show m' ≤ t₀ by omega)
    have hn_le : (n : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast (show n ≤ t₀ by omega)
    have hn'_le : (n' : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast (show n' ≤ t₀ by omega)
    have hC_ge : (t₀ : ℝ) ≤ max 1 (t₀ : ℝ) := le_max_right _ _
    have hC_pos : 0 ≤ max 1 (t₀ : ℝ) := by positivity
    have hC_exp : (t₀ : ℝ) ≤ max 1 (t₀ : ℝ) * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) := by
      calc (t₀ : ℝ) ≤ max 1 (t₀ : ℝ) * 1 := by linarith
        _ ≤ max 1 (t₀ : ℝ) * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hC_pos
    refine ⟨?_, fun _ _ => ?_⟩
    · rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) m']
    · rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) n']
  · -- Large `t ≥ t₀`.
    push Not at ht_small
    -- Helper for the ordered case `m' < m`.
    have hordered : ∀ (a b a' b' : ℕ),
        a.choose b = t → a'.choose b' = t →
        1 ≤ b → 2 * b ≤ a → 1 ≤ b' → 2 * b' ≤ a' → b' < b →
        (|(b' : ℝ) - b| ≤ max 1 (t₀ : ℝ) * exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε))) ∧
        (exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (b : ℝ) →
         exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (b' : ℝ) →
         |(a' : ℝ) - a| ≤ max 1 (t₀ : ℝ) * exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε))) := by
      intro a b a' b' ha ha' hb1 h2b hb'1 h2b' hbb'
      have haa' : a < a' := lt_of_choose_eq_of_lt ha ha' h2b hbb'
      have ha'_ge_N0 : N₀ ≤ a' := by
        have hlogt : log (t : ℝ) ≤ (a' : ℝ) := log_t_le_n ht ha'
        have hexp_le : exp (N₀ : ℝ) ≤ (t : ℝ) := by
          have : (⌈exp (N₀ : ℝ)⌉₊ : ℝ) ≤ (t : ℝ) := by
            exact_mod_cast (show ⌈exp (N₀ : ℝ)⌉₊ ≤ t by omega)
          exact le_trans (Nat.le_ceil _) this
        have hN0_le : (N₀ : ℝ) ≤ log (t : ℝ) := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
        exact_mod_cast (le_trans hN0_le hlogt)
      have haa'_ge4 : 4 ≤ a + a' := by omega
      have hlog_aa'_ge1 : 1 ≤ log ((a + a' : ℕ) : ℝ) := by
        have h4 : exp 1 ≤ ((a + a' : ℕ) : ℝ) := by
          have hexp : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h4R : (4 : ℝ) ≤ ((a + a' : ℕ) : ℝ) := by exact_mod_cast haa'_ge4
          linarith
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h4
      have hexp_mono : exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤
          exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) := by
        apply Real.exp_le_exp.mpr
        have ha'_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast (show 0 < a' by omega)
        have ha'_ge1 : (1 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast (show 1 ≤ a' by omega)
        have hlog_le : log (a' : ℝ) ≤ log ((a + a' : ℕ) : ℝ) :=
          Real.log_le_log ha'_pos (by exact_mod_cast (show a' ≤ a + a' by omega))
        calc log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)
            ≤ log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε₀) :=
              Real.rpow_le_rpow (Real.log_nonneg ha'_ge1) hlog_le (by linarith)
          _ ≤ log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε) :=
              Real.rpow_le_rpow_of_exponent_le hlog_aa'_ge1 (by linarith)
      have hno_sep : ¬ (exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤ (b : ℝ) - b' ∨
          (exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤ (b : ℝ) ∧
           exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤ (b' : ℝ) ∧
           exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤ (a' : ℝ) - a)) := by
        intro hsep
        obtain ⟨P, hP_ge, hgs⟩ := hScale a b a' b' ha'_ge_N0 hbb' (by omega) haa' hsep
        have hs := hCov P (le_trans (le_max_left _ _) hP_ge)
        have hlogP_ge_L1 : L₁ ≤ log P := by
          have hexp : exp L₁ ≤ P := le_trans (le_max_right _ _) hP_ge
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
        have hdelta : covDelta P < 1 / 1000 := by
          have hL := hL_delta (log P)
            (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogP_ge_L1)
          simp only [Real.rpow_zero, mul_one] at hL
          unfold covDelta
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hL]
        have hJ_dom : log P ^ ((3 : ℝ) / 2 - ε₀ / 10) + log P < log P ^ ((3 : ℝ) / 2) := by
          have h1 := hL_J1 (log P)
            (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
              hlogP_ge_L1)
          have h2 := hL_J2 (log P)
            (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
              hlogP_ge_L1)
          rw [Real.rpow_one] at h2
          have hpos32 : 0 < log P ^ ((3 : ℝ) / 2) :=
            Real.rpow_pos_of_pos (by linarith [hs.hlogP_ge]) _
          linarith only [h1, h2, hpos32]
        exact contradiction_of_goodScale hs hgs (ha.trans ha'.symm) hb1 h2b hb'1 h2b'
          hbb' haa' hJ_dom hdelta
      have hC_ge1 : (1 : ℝ) ≤ max 1 (t₀ : ℝ) := le_max_left _ _
      refine ⟨?_, fun hb_big hb'_big => ?_⟩
      · have hlt : (b : ℝ) - b' < exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) :=
          lt_of_not_ge fun h => hno_sep (Or.inl h)
        have hbb'R : (b' : ℝ) ≤ b := by exact_mod_cast hbb'.le
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hbb'R])]
        have h1 : (b : ℝ) - b' ≤ exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
          le_trans hlt.le hexp_mono
        calc (b : ℝ) - b' ≤ 1 * exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) := by linarith
          _ ≤ max 1 (t₀ : ℝ) * exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
            mul_le_mul_of_nonneg_right hC_ge1 (Real.exp_pos _).le
      · have hlt : (a' : ℝ) - a < exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) :=
          lt_of_not_ge fun h => hno_sep (Or.inr ⟨le_trans hexp_mono hb_big,
            le_trans hexp_mono hb'_big, h⟩)
        have haa'R : (a : ℝ) ≤ a' := by exact_mod_cast haa'.le
        rw [abs_of_nonneg (by linarith only [haa'R])]
        have h1 : (a' : ℝ) - a ≤ exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
          le_trans hlt.le hexp_mono
        calc (a' : ℝ) - a ≤ 1 * exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) := by linarith
          _ ≤ max 1 (t₀ : ℝ) * exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
            mul_le_mul_of_nonneg_right hC_ge1 (Real.exp_pos _).le
    -- Dispatch by trichotomy on `m'` vs `m`.
    rcases lt_trichotomy m' m with hlt | rfl | hgt
    · exact hordered n m n' m' hn hn' hm1 h2m hm'1 h2m' hlt
    · -- `m' = m` forces `n' = n`.
      have hne_eq : n' = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have := choose_strictMono_left hm'1 (by omega) h1; omega
        · have := choose_strictMono_left hm1 (by omega) h2; omega
      subst hne_eq
      refine ⟨by simp only [sub_self, abs_zero]; positivity,
        fun _ _ => by simp only [sub_self, abs_zero]; positivity⟩
    · have hswap := hordered n' m' n m hn' hn hm'1 h2m' hm1 h2m hgt
      have hadd : n' + n = n + n' := Nat.add_comm n' n
      rw [hadd] at hswap
      refine ⟨by rw [abs_sub_comm]; exact hswap.1, fun h1 h2 => ?_⟩
      rw [abs_sub_comm]
      exact hswap.2 h2 h1

end SingmastersConjecture.Distance
