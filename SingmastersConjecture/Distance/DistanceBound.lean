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

@[expose] public section
open Real
namespace SingmastersConjecture.Distance

noncomputable def approx (P x y : ℝ) : Prop := |x - y| ≤ P / log P ^ (1000 : ℕ)
lemma approx_symm {P x y : ℝ} (h : approx P x y) : approx P y x := by
  unfold approx at *; rwa [abs_sub_comm]
lemma approx_self {P : ℝ} (hP : 0 ≤ P) (x : ℝ) : approx P x x := by
  unfold approx; rw [sub_self, abs_zero]; positivity
noncomputable def covDelta (P : ℝ) : ℝ := 250 / log P ^ ((1 : ℝ) / 1000)
lemma covDelta_pos {P : ℝ} (hlogP : 0 < log P) : 0 < covDelta P := by unfold covDelta; positivity
lemma GoodScale.approx_zero_of_lt {ε P : ℝ} {n m n' m' : ℕ} {a a' b b' : ℤ}
    (hgs : GoodScale ε n m n' m' P)
    (ha : |(a : ℝ)| ≤ log P ^ ((1 : ℝ) / 100)) (ha' : |(a' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hb : |(b : ℝ)| ≤ log P ^ ((1 : ℝ) / 100)) (hb' : |(b' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hlt : |(a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'| < P * log P ^ (1000 : ℕ)) :
    approx P ((a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n') 0 := by
  rcases pow_one P ▸ hgs.dichotomy a a' b b' 1 ha ha' hb hb' le_rfl with hsm | hlg
  · unfold approx; simpa using hsm
  · linarith
lemma GoodScale.ge_of_not_approx_zero {ε P : ℝ} {n m n' m' : ℕ} {a a' b b' : ℤ}
    (hgs : GoodScale ε n m n' m' P)
    (ha : |(a : ℝ)| ≤ log P ^ ((1 : ℝ) / 100)) (ha' : |(a' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hb : |(b : ℝ)| ≤ log P ^ ((1 : ℝ) / 100)) (hb' : |(b' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hnot : ¬ approx P ((a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n') 0) :
    P * log P ^ (1000 : ℕ) ≤ |(a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n'| := by
  rcases pow_one P ▸ hgs.dichotomy a a' b b' 1 ha ha' hb hb' le_rfl with hsm | hlg
  · exact False.elim (hnot (by unfold approx; simpa using hsm))
  · exact hlg
lemma isTargetVal_six {n m n' m' : ℕ} (hmm' : m' < m) (hmn : m ≤ n) (hnn' : n < n') :
    IsTargetVal n m n' m' (m : ℝ) ∧ IsTargetVal n m n' m' (n : ℝ) ∧
    IsTargetVal n m n' m' ((n - m : ℕ) : ℝ) ∧ IsTargetVal n m n' m' (m' : ℝ) ∧
    IsTargetVal n m n' m' (n' : ℝ) ∧ IsTargetVal n m n' m' ((n' - m' : ℕ) : ℝ) := by
  refine ⟨⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by omega), 1, 0, 0, 0,
      by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by omega), 0, 0, 1, 0,
      by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by omega), -1, 0, 1, 0, by norm_num,
      by norm_num, by norm_num, by norm_num, by rw [Nat.cast_sub hmn]; push_cast; ring⟩,
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by omega), 0, 1, 0, 0,
      by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨Nat.cast_nonneg _, le_rfl, 0, 0, 0, 1,
      by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by omega), 0, -1, 0, 1, by norm_num, by norm_num,
      by norm_num, by norm_num, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩⟩
lemma GoodScale.dichotomy_target {ε P X : ℝ} {n m n' m' j : ℕ} (hgs : GoodScale ε n m n' m' P)
    (hlogP : 1 ≤ log P) (hX : IsTargetVal n m n' m' X) (hj : 1 ≤ j) :
    X ≤ P ^ j / log P ^ (1000 : ℕ) ∨ P ^ j * log P ^ (1000 : ℕ) ≤ X := by
  obtain ⟨hX0, _, c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, hXeq⟩ := hX
  have h1 : (1 : ℝ) ≤ log P ^ ((1 : ℝ) / 100) := Real.one_le_rpow hlogP (by norm_num)
  have hd := hgs.dichotomy c₁ c₂ c₃ c₄ j (le_trans (by exact_mod_cast hc₁) h1)
    (le_trans (by exact_mod_cast hc₂) h1) (le_trans (by exact_mod_cast hc₃) h1)
    (le_trans (by exact_mod_cast hc₄) h1) hj
  rwa [← hXeq, abs_of_nonneg hX0] at hd
private lemma CovSetup.empCov_one_cases {ε C₁ C₂ P N M : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P) (hN : IsTargetVal n m n' m' N)
    (hM : IsTargetVal n m n' m' M) (hN_lo : P * log P ^ (1000 : ℕ) ≤ N)
    (hM_lo : P * log P ^ (1000 : ℕ) ≤ M) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧ (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧
      approx P ((a : ℝ) * N) ((b : ℝ) * M) ∧
      |empCov P 1 N M - 1 / (12 * (a : ℝ) * (b : ℝ))| ≤ covDelta P) ∨
    ((∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) → (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) →
      ¬ approx P ((a : ℝ) * N) ((b : ℝ) * M)) ∧ |empCov P 1 N M| ≤ covDelta P) := by
  by_cases hres : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧ (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) ∧
      approx P ((a : ℝ) * N) ((b : ℝ) * M)
  · obtain ⟨a, b, ha1, hb1, hcop, ha_le, hb_le, hrel⟩ := hres
    exact Or.inl ⟨a, b, ha1, hb1, hcop, ha_le, hb_le, hrel,
      hs.empCov_resonant hgs hN hM hN_lo hM_lo ha1 hb1 hcop ha_le hb_le hrel⟩
  · push Not at hres
    exact Or.inr ⟨hres, hs.empCov_nonresonant hgs hN hM hN_lo hM_lo
      fun a b ha1 hb1 hcop ha_le hb_le => lt_of_not_ge (hres a b ha1 hb1 hcop ha_le hb_le)⟩
lemma CovSetup.empCov_one_ge_neg_delta {ε C₁ C₂ P N M : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P) (hN : IsTargetVal n m n' m' N)
    (hM : IsTargetVal n m n' m' M) (hN_lo : P * log P ^ (1000 : ℕ) ≤ N)
    (hM_lo : P * log P ^ (1000 : ℕ) ≤ M) : -covDelta P ≤ empCov P 1 N M := by
  rcases hs.empCov_one_cases hgs hN hM hN_lo hM_lo with ⟨a, b, _, _, _, _, _, _, h⟩ | ⟨_, h⟩
  · linarith [(abs_le.mp h).1, (by positivity : (0 : ℝ) ≤ 1 / (12 * (a : ℝ) * (b : ℝ)))]
  · exact (abs_le.mp h).1
lemma CovSetup.empCov_one_self {ε C₁ C₂ P N : ℝ} {n m n' m' : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hgs : GoodScale ε n m n' m' P) (hN : IsTargetVal n m n' m' N)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) : |empCov P 1 N N - 1 / 12| ≤ covDelta P := by
  have h1 : (1 : ℝ) ≤ log P ^ ((1 : ℝ) / 100) :=
    Real.one_le_rpow (by linarith [hs.hlogP_ge]) (by norm_num)
  simpa [covDelta] using hs.empCov_resonant hgs hN hN hN_lo hN_lo le_rfl le_rfl
    (Nat.coprime_one_left 1) (by simpa using h1) (by simpa using h1)
    (by simpa [approx] using approx_self (by linarith [hs.hP_ge2] : 0 ≤ P) N)
lemma CovSetup.empCov_one_congr_right {ε C₁ C₂ P N M₁ M₂ : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P) (hN : IsTargetVal n m n' m' N)
    (hM₁ : IsTargetVal n m n' m' M₁) (hM₂ : IsTargetVal n m n' m' M₂)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) (hM₁_lo : P * log P ^ (1000 : ℕ) ≤ M₁)
    (hM₂_lo : P * log P ^ (1000 : ℕ) ≤ M₂)
    (hiff : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) → (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) →
      (approx P ((a : ℝ) * N) ((b : ℝ) * M₁) ↔ approx P ((a : ℝ) * N) ((b : ℝ) * M₂))) :
    |empCov P 1 N M₁ - empCov P 1 N M₂| ≤ 2 * covDelta P := by
  rcases hs.empCov_one_cases hgs hN hM₁ hN_lo hM₁_lo with
    ⟨a, b, ha1, hb1, hcop, ha_le, hb_le, hr1, h1⟩ | ⟨hnr1, h1⟩
  · have h2 := hs.empCov_resonant hgs hN hM₂ hN_lo hM₂_lo ha1 hb1 hcop ha_le hb_le
      ((hiff a b ha1 hb1 hcop ha_le hb_le).mp hr1)
    unfold covDelta at h1 ⊢
    rw [show empCov P 1 N M₁ - empCov P 1 N M₂ =
      (empCov P 1 N M₁ - 1 / (12 * (a : ℝ) * (b : ℝ))) -
        (empCov P 1 N M₂ - 1 / (12 * (a : ℝ) * (b : ℝ))) by ring]
    linarith [abs_sub (empCov P 1 N M₁ - 1 / (12 * (a : ℝ) * (b : ℝ)))
      (empCov P 1 N M₂ - 1 / (12 * (a : ℝ) * (b : ℝ)))]
  · have h2 := hs.empCov_nonresonant hgs hN hM₂ hN_lo hM₂_lo fun a b ha1 hb1 hcop ha_le hb_le =>
      lt_of_not_ge fun h => hnr1 a b ha1 hb1 hcop ha_le hb_le
        ((hiff a b ha1 hb1 hcop ha_le hb_le).mpr h)
    unfold covDelta at h1 ⊢; linarith [abs_sub (empCov P 1 N M₁) (empCov P 1 N M₂)]
private lemma CovSetup.empCov_one_le_of_prod {ε C₁ C₂ P N M : ℝ} {n m n' m' k : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P) (hN : IsTargetVal n m n' m' N)
    (hM : IsTargetVal n m n' m' M) (hN_lo : P * log P ^ (1000 : ℕ) ≤ N)
    (hM_lo : P * log P ^ (1000 : ℕ) ≤ M) (hk : 1 ≤ k)
    (hprod : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → approx P ((a : ℝ) * N) ((b : ℝ) * M) → k ≤ a * b) :
    empCov P 1 N M ≤ 1 / (12 * (k : ℝ)) + covDelta P := by
  have hkpos : (0 : ℝ) < 12 * (k : ℝ) := by exact_mod_cast (show 0 < 12 * k by omega)
  rcases hs.empCov_one_cases hgs hN hM hN_lo hM_lo with
    ⟨a, b, ha1, hb1, _, _, _, hrel, h⟩ | ⟨_, h⟩
  · have hab : (k : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hprod a b ha1 hb1 hrel
    have hfrac : 1 / (12 * (a : ℝ) * (b : ℝ)) ≤ 1 / (12 * (k : ℝ)) :=
      (div_le_div_iff₀ (by positivity) hkpos).mpr (by linarith)
    linarith [(abs_le.mp h).2]
  · linarith [(abs_le.mp h).2, (by positivity : (0 : ℝ) ≤ 1 / (12 * (k : ℝ)))]
lemma CovSetup.empCov_one_le_half {ε C₁ C₂ P N M : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P) (hN : IsTargetVal n m n' m' N)
    (hM : IsTargetVal n m n' m' M) (hN_lo : P * log P ^ (1000 : ℕ) ≤ N)
    (hM_lo : P * log P ^ (1000 : ℕ) ≤ M) (hne : ¬ approx P N M) :
    empCov P 1 N M ≤ 1 / 24 + covDelta P := by
  refine (hs.empCov_one_le_of_prod hgs hN hM hN_lo hM_lo (k := 2) (by omega)
    fun a b ha1 hb1 hrel => ?_).trans_eq (by norm_num)
  by_contra hlt; obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := ⟨by nlinarith, by nlinarith⟩
  exact hne (by simpa using hrel)
lemma CovSetup.empCov_one_le_third {ε C₁ C₂ P N M : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P) (hN : IsTargetVal n m n' m' N)
    (hM : IsTargetVal n m n' m' M) (hN_lo : P * log P ^ (1000 : ℕ) ≤ N)
    (hM_lo : P * log P ^ (1000 : ℕ) ≤ M) (hne11 : ¬ approx P N M)
    (hne21 : ¬ approx P (2 * N) M) (hne12 : ¬ approx P N (2 * M)) :
    empCov P 1 N M ≤ 1 / 36 + covDelta P := by
  refine (hs.empCov_one_le_of_prod hgs hN hM hN_lo hM_lo (k := 3) (by omega)
    fun a b ha1 hb1 hrel => ?_).trans_eq (by norm_num)
  by_contra hlt; have ha2 : a ≤ 2 := (by nlinarith); have hb2 : b ≤ 2 := by nlinarith
  interval_cases a <;> interval_cases b
  · exact hne11 (by simpa using hrel)
  · exact hne12 (by simpa using hrel)
  · exact hne21 (by simpa using hrel)
  · omega
lemma CovSetup.empCov_one_identity {ε C₁ C₂ P N : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P) (hchoose : n.choose m = n'.choose m')
    (hmm' : m' < m) (hmn : m ≤ n) (hnn' : n < n') (hN : IsTargetVal n m n' m' N)
    (hJ_dom : log P ^ ((3 : ℝ) / 2 - ε / 10) + log P < log P ^ ((3 : ℝ) / 2)) :
    |(empCov P 1 N m + empCov P 1 N ((n - m : ℕ) : ℝ) - empCov P 1 N n) -
     (empCov P 1 N m' + empCov P 1 N ((n' - m' : ℕ) : ℝ) - empCov P 1 N n')| ≤ covDelta P := by
  have hP_pos : 0 < P := (by linarith [hs.hP_ge2]); set J : ℕ := ⌊Real.sqrt (log P)⌋₊
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hJ_le : (J : ℝ) ≤ Real.sqrt (log P) := Nat.floor_le (Real.sqrt_nonneg _)
  have hgt : Real.sqrt (log P) - 1 < (J : ℝ) := Nat.sub_one_lt_floor _
  have hn'_lt : (n' : ℝ) < P ^ J := by
    have hsm : Real.sqrt (log P) * log P = log P ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]; conv_lhs => rhs; rw [← Real.rpow_one (log P)]
      rw [← Real.rpow_add hlogP_pos]; norm_num
    have hJl : log P ^ ((3 : ℝ) / 2 - ε / 10) < (J : ℝ) * log P := by
      linarith [mul_lt_mul_of_pos_right hgt hlogP_pos]
    exact hgs.upper.trans_lt <| (Real.exp_lt_exp.mpr hJl).trans_eq
      (by rw [← Real.log_pow, Real.exp_log (pow_pos hP_pos J)])
  have hsum_eq := sum_empCov_eq_of_choose_eq (P := P) (N := N) hP_pos.le hchoose hmn
    (by omega) ((by exact_mod_cast hnn' : (n : ℝ) < n').trans_le hn'_lt.le) hn'_lt
  have hsq3 : 3 ≤ Real.sqrt (log P) :=
    (Real.le_sqrt (by norm_num) hlogP_pos.le).mpr (by linarith [hs.hlogP_ge])
  have hJ_ge1 : 1 ≤ J := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (J : ℝ))
  have hIcc : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_eq
  rw [show (empCov P 1 N m + empCov P 1 N ((n - m : ℕ) : ℝ) - empCov P 1 N n) -
      (empCov P 1 N m' + empCov P 1 N ((n' - m' : ℕ) : ℝ) - empCov P 1 N n') =
      ∑ j ∈ Finset.Icc 2 J,
        ((empCov P j N m' + empCov P j N ((n' - m' : ℕ) : ℝ) - empCov P j N n') -
         (empCov P j N m + empCov P j N ((n - m : ℕ) : ℝ) - empCov P j N n)) by
      rw [Finset.sum_sub_distrib]; linarith]
  obtain ⟨hm_t, hn_t, hnm_t, hm'_t, hn'_t, hn'm'_t⟩ := isTargetVal_six hmm' hmn hnn'
  have hcov_j : ∀ j ∈ Finset.Icc 2 J, ∀ {M : ℝ}, IsTargetVal n m n' m' M →
      |empCov P j N M| ≤ 300 / log P ^ (10 : ℕ) := fun j hj _ hM => by
    obtain ⟨hj2, hjJ⟩ := Finset.mem_Icc.mp hj
    exact hs.empCov_ge_two hj2 (le_trans (by exact_mod_cast hjJ) hJ_le)
      hN.1 (hN.2.1.trans hgs.upper) hM.1 (hM.2.1.trans hgs.upper)
      (by simpa [pow_one] using hgs.dichotomy_target (by linarith [hs.hlogP_ge]) hN le_rfl)
      (hgs.dichotomy_target (by linarith [hs.hlogP_ge]) hM (by omega))
  have hterm : ∀ j ∈ Finset.Icc 2 J,
      |(empCov P j N m' + empCov P j N ((n' - m' : ℕ) : ℝ) - empCov P j N n') -
       (empCov P j N m + empCov P j N ((n - m : ℕ) : ℝ) - empCov P j N n)| ≤
        1800 / log P ^ (10 : ℕ) := fun j hj => by
    have htri : ∀ a b c d e f : ℝ,
        |(a + b - c) - (d + e - f)| ≤ |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f => by
      linarith [abs_sub (a + b - c) (d + e - f), abs_sub (a + b) c, abs_sub (d + e) f,
        abs_add_le a b, abs_add_le d e]
    linarith [htri (empCov P j N m') (empCov P j N ((n' - m' : ℕ) : ℝ)) (empCov P j N n')
      (empCov P j N m) (empCov P j N ((n - m : ℕ) : ℝ)) (empCov P j N n),
      hcov_j j hj hm'_t, hcov_j j hj hn'm'_t, hcov_j j hj hn'_t,
      hcov_j j hj hm_t, hcov_j j hj hnm_t, hcov_j j hj hn_t,
      show 6 * (300 / log P ^ (10 : ℕ)) = 1800 / log P ^ (10 : ℕ) by ring]
  have hsqrt_le : Real.sqrt (log P) ≤ log P :=
    Real.sqrt_le_iff.mpr ⟨hlogP_pos.le, by nlinarith [hs.hlogP_ge]⟩
  have hcard : ((Finset.Icc 2 J).card : ℝ) ≤ log P :=
    le_trans (le_trans (by exact_mod_cast (by simp only [Nat.card_Icc]; omega :
      (Finset.Icc 2 J).card ≤ J)) hJ_le) hsqrt_le
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum hterm).trans <| ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_; unfold covDelta
  rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hlogP_pos 10) (by positivity),
    show log P ^ (10 : ℕ) = log P ^ (8 : ℕ) * (log P * log P) by ring]
  have hle1 : log P ^ ((1 : ℝ) / 1000) ≤ log P :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)).trans_eq
      (Real.rpow_one _)
  have hpow8 : 1800 ≤ 250 * log P ^ (8 : ℕ) := by
    linarith [hs.hlogP_ge.trans (le_self_pow₀ (by linarith [hs.hlogP_ge]) (by omega : 8 ≠ 0))]
  have h1 := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ log P * 1800)
  nlinarith [mul_pos hlogP_pos hlogP_pos]
private lemma approx_of_lin_comb {ε C₁ C₂ P x y : ℝ} {n m n' m' : ℕ} {a a' b b' : ℤ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (ha : |(a : ℝ)| ≤ log P ^ ((1 : ℝ) / 100)) (ha' : |(a' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (hb : |(b : ℝ)| ≤ log P ^ ((1 : ℝ) / 100)) (hb' : |(b' : ℝ)| ≤ log P ^ ((1 : ℝ) / 100))
    (heq : x - y = (a : ℝ) * m + (a' : ℝ) * m' + (b : ℝ) * n + (b' : ℝ) * n')
    (hbd : |x - y| ≤ (2 * log P ^ ((1 : ℝ) / 100) + 10) * (P / log P ^ (1000 : ℕ))) :
    approx P x y := by
  have hP_pos : 0 < P := (by linarith [hs.hP_ge2])
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hR_le : log P ^ ((1 : ℝ) / 100) ≤ log P :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)).trans_eq
      (Real.rpow_one _)
  have hpow : 3 * log P < log P ^ (1000 : ℕ) :=
    (by nlinarith [hs.hlogP_ge] : 3 * log P < log P ^ (2 : ℕ)).trans_le
      (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega))
  have hlt : |x - y| < P * log P ^ (1000 : ℕ) := by
    have h1 := hbd.trans (mul_le_mul_of_nonneg_right
      (by linarith [hs.hlogP_ge] : 2 * log P ^ ((1 : ℝ) / 100) + 10 ≤ 3 * log P) (by positivity))
    have h2 : (3 * log P) * (P / log P ^ (1000 : ℕ)) < P := by
      rw [mul_div_assoc', div_lt_iff₀ (pow_pos hlogP_pos 1000)]; nlinarith
    exact h1.trans_lt (h2.trans (lt_mul_of_one_lt_right hP_pos
      (one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega))))
  have hz := hgs.approx_zero_of_lt ha ha' hb hb' (heq ▸ hlt)
  unfold approx at hz ⊢; rwa [sub_zero, ← heq] at hz
theorem contradiction_of_goodScale {ε C₁ C₂ P : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P) (hchoose : n.choose m = n'.choose m')
    (hm1 : 1 ≤ m) (h2m : 2 * m ≤ n) (_hm'1 : 1 ≤ m') (h2m' : 2 * m' ≤ n')
    (hmm' : m' < m) (hnn' : n < n')
    (hJ_dom : log P ^ ((3 : ℝ) / 2 - ε / 10) + log P < log P ^ ((3 : ℝ) / 2))
    (hdelta : covDelta P < 1 / 1000) : False := by
  let _ := hm1; have hP_pos : 0 < P := (by linarith [hs.hP_ge2])
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hR_ge10 : (10 : ℝ) ≤ log P ^ ((1 : ℝ) / 100) := by
    linarith [hs.hN0_ge, Real.rpow_le_rpow_of_exponent_le (x := log P)
      (by linarith [hs.hlogP_ge]) (by norm_num : (1 : ℝ) / 1000 ≤ 1 / 100)]
  have hR_nn : 0 ≤ log P ^ ((1 : ℝ) / 100) := (by positivity); have hmn : m ≤ n := by omega
  have hcR {z : ℤ} (hz : |(z : ℝ)| ≤ 10) : |(z : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) := hz.trans hR_ge10
  have hcn {k : ℕ} (hk : (k : ℝ) ≤ log P ^ ((1 : ℝ) / 100)) :
      |((k : ℤ) : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) := by simpa using hk
  have hcneg {k : ℕ} (hk : (k : ℝ) ≤ log P ^ ((1 : ℝ) / 100)) :
      |(Int.cast (-(k : ℤ)) : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) := by simpa using hk
  obtain ⟨hm_t, hn_t, hnm_t, hm'_t, hn'_t, hn'm'_t⟩ := isTargetVal_six hmm' hmn hnn'
  set δ := covDelta P
  have hPlarge_gt_P100 : P / log P ^ (1000 : ℕ) < P * log P ^ (100 : ℕ) :=
    (div_lt_self hP_pos (one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega))).trans
      (lt_mul_of_one_lt_right hP_pos (one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega)))
  have hP100_le_1000 : P * log P ^ (100 : ℕ) ≤ P * log P ^ (1000 : ℕ) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)) hP_pos.le
  have hnot_lt {x y : ℝ} (h : P * log P ^ (100 : ℕ) ≤ y - x) (hap : approx P x y) : False := by
    unfold approx at hap; linarith only [h, (abs_le.mp hap).1, hPlarge_gt_P100]
  have hnot_gt {x y : ℝ} (h : P * log P ^ (100 : ℕ) ≤ x - y) : ¬ approx P x y :=
    mt approx_symm (hnot_lt h)
  have hpert {N M₁ M₂ : ℝ} {a b : ℕ} (hb : (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100))
      (hm12 : approx P M₁ M₂) (hrel : approx P ((a : ℝ) * N) ((b : ℝ) * M₁)) :
      |(a : ℝ) * N - (b : ℝ) * M₂| ≤
        (2 * log P ^ ((1 : ℝ) / 100) + 10) * (P / log P ^ (1000 : ℕ)) := by
    unfold approx at hm12 hrel
    have htri := abs_add_le ((a : ℝ) * N - (b : ℝ) * M₁) ((b : ℝ) * (M₁ - M₂))
    rw [show (a : ℝ) * N - (b : ℝ) * M₁ + (b : ℝ) * (M₁ - M₂) =
        (a : ℝ) * N - (b : ℝ) * M₂ by ring, abs_mul, Nat.abs_cast] at htri
    have hbm := mul_le_mul hb hm12 (abs_nonneg _) hR_nn
    nlinarith only [htri, hrel, hbm, hR_ge10, show 0 ≤ P / log P ^ (1000 : ℕ) by positivity]
  by_cases hm'0 : approx P (m' : ℝ) 0
  · have hm'_sm : (m' : ℝ) ≤ P / log P ^ (1000 : ℕ) := by
      unfold approx at hm'0; rwa [sub_zero, abs_of_nonneg (Nat.cast_nonneg m')] at hm'0
    have hm_sep : P * log P ^ (100 : ℕ) ≤ (m : ℝ) - m' := by
      rcases hgs.separation with h1 | ⟨_, hm'_ge, _⟩
      · exact h1
      · linarith only [hm'_sm, hm'_ge, hPlarge_gt_P100]
    have hm_lo : P * log P ^ (1000 : ℕ) ≤ (m : ℝ) := by
      rcases hgs.dichotomy_target (by linarith [hs.hlogP_ge]) hm_t le_rfl with hsm | hlg
      · rw [pow_one] at hsm
        linarith only [hsm, hm_sep, hPlarge_gt_P100, Nat.cast_nonneg (α := ℝ) m']
      · simpa [pow_one] using hlg
    have hnm_lo := hm_lo.trans (Nat.cast_le.mpr (by omega) : (m : ℝ) ≤ (n - m : ℕ))
    have hn_lo := hm_lo.trans (Nat.cast_le.mpr hmn)
    have hn'm'_lo := hm_lo.trans (Nat.cast_le.mpr (by omega) : (m : ℝ) ≤ (n' - m' : ℕ))
    have hn'_lo := hm_lo.trans (Nat.cast_le.mpr (show m ≤ n' by omega))
    have hid := hs.empCov_one_identity hgs hchoose hmm' hmn hnn' hm_t hJ_dom
    have hc_mm' : |empCov P 1 m m'| ≤ δ := by
      refine (empCov_small (j := 1) hs.hP_ge2 (by linarith [hs.hlogP_ge]) hs.primeWindow_nonempty
        (Nat.cast_nonneg m) (Nat.cast_nonneg m')
        (Or.inr (by simpa [pow_one] using hm'_sm))).trans ?_
      unfold δ covDelta; rw [div_le_div_iff₀ (pow_pos hlogP_pos 1000) (by positivity)]
      have h1 := (Real.rpow_le_rpow_of_exponent_le (x := log P) (by linarith [hs.hlogP_ge])
        (by norm_num : (1 : ℝ) / 1000 ≤ 1)).trans_eq (Real.rpow_one _)
      nlinarith only [h1, le_self_pow₀ (by linarith [hs.hlogP_ge] : 1 ≤ log P)
        (by omega : 1000 ≠ 0), hs.hlogP_ge]
    have hc_mm := hs.empCov_one_self hgs hm_t hm_lo
    have hsub_ap : approx P ((n' - m' : ℕ) : ℝ) (n' : ℝ) := by
      unfold approx; rw [Nat.cast_sub (by omega), show (n' : ℝ) - m' - n' = -(m' : ℝ) by ring,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg m')]; exact hm'_sm
    have hc_congr : |empCov P 1 m ((n' - m' : ℕ) : ℝ) - empCov P 1 m n'| ≤ 2 * δ :=
      hs.empCov_one_congr_right hgs hm_t hn'm'_t hn'_t hm_lo hn'm'_lo hn'_lo
        fun a b _ _ _ ha_le hb_le => ⟨fun h1 =>
          approx_of_lin_comb (a := a) (a' := 0) (b := 0) (b' := -b) hs hgs (hcn ha_le)
            (hcR (by norm_num)) (hcR (by norm_num)) (hcneg hb_le) (by push_cast; ring)
            (hpert hb_le hsub_ap h1),
          fun h2 => approx_of_lin_comb (a := a) (a' := b) (b := 0) (b' := -b) hs hgs
            (hcn ha_le) (hcn hb_le) (hcR (by norm_num)) (hcneg hb_le)
            (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
            (hpert hb_le (approx_symm hsub_ap) h2)⟩
    have hc_nm_ge := hs.empCov_one_ge_neg_delta hgs hm_t hnm_t hm_lo hnm_lo
    have hc_mn_le := hs.empCov_one_le_half hgs hm_t hn_t hm_lo hn_lo <| hnot_lt <| by
      have h2mR : 2 * (m : ℝ) ≤ n := by exact_mod_cast h2m
      linarith only [h2mR, hm_lo, hP100_le_1000]
    linarith only [(abs_le.mp hid).2, (abs_le.mp hc_mm).1, (abs_le.mp hc_mm').2,
      (abs_le.mp hc_congr).2, hc_nm_ge, hc_mn_le, hdelta]
  have hm'_lo : P * log P ^ (1000 : ℕ) ≤ (m' : ℝ) := by
    rcases hgs.dichotomy_target (by linarith [hs.hlogP_ge]) hm'_t le_rfl with hsm | hlg
    · exact False.elim <| hm'0 (by unfold approx; simpa [pow_one] using hsm)
    · simpa [pow_one] using hlg
  have hm_lo := hm'_lo.trans (Nat.cast_le.mpr hmm'.le)
  have hnm_lo := hm_lo.trans (Nat.cast_le.mpr (by omega) : (m : ℝ) ≤ (n - m : ℕ))
  have hn_lo := hm_lo.trans (Nat.cast_le.mpr hmn)
  have hn'm'_lo := hm'_lo.trans (Nat.cast_le.mpr (by omega) : (m' : ℝ) ≤ (n' - m' : ℕ))
  have hn'_lo := hn_lo.trans (Nat.cast_le.mpr hnn'.le)
  by_cases hmm'_ap : approx P (m : ℝ) (m' : ℝ)
  · have hn'_sep : P * log P ^ (100 : ℕ) ≤ (n' : ℝ) - n := by
      rcases hgs.separation with h1 | ⟨_, _, h3⟩
      · exact False.elim (hnot_gt h1 hmm'_ap)
      · exact h3
    have hnn'_not_ap : ¬ approx P (n : ℝ) (n' : ℝ) := hnot_lt hn'_sep
    have hid := hs.empCov_one_identity hgs hchoose hmm' hmn hnn' hn_t hJ_dom
    have hc_nn := hs.empCov_one_self hgs hn_t hn_lo
    have hc_congr : |empCov P 1 n m - empCov P 1 n m'| ≤ 2 * δ :=
      hs.empCov_one_congr_right hgs hn_t hm_t hm'_t hn_lo hm_lo hm'_lo
        fun a b _ _ _ ha_le hb_le => ⟨fun h1 =>
          approx_of_lin_comb (a := 0) (a' := -b) (b := a) (b' := 0) hs hgs (hcR (by norm_num))
            (hcneg hb_le) (hcn ha_le) (hcR (by norm_num)) (by push_cast; ring)
            (hpert hb_le hmm'_ap h1),
          fun h2 => approx_of_lin_comb (a := -b) (a' := 0) (b := a) (b' := 0) hs hgs (hcneg hb_le)
            (hcR (by norm_num)) (hcn ha_le) (hcR (by norm_num)) (by push_cast; ring)
            (hpert hb_le (approx_symm hmm'_ap) h2)⟩
    have heq322 : 1 / 12 + empCov P 1 n ((n' - m' : ℕ) : ℝ) - 4 * δ ≤
        empCov P 1 n ((n - m : ℕ) : ℝ) + empCov P 1 n n' := by
      linarith only [(abs_le.mp hid).1, (abs_le.mp hc_nn).1, (abs_le.mp hc_congr).2]
    have hn_not_nm : ¬ approx P (n : ℝ) ((n - m : ℕ) : ℝ) :=
      hnot_gt (by rw [Nat.cast_sub hmn]; linarith only [hm_lo, hP100_le_1000])
    have h2n_not_nm : ¬ approx P (2 * (n : ℝ)) ((n - m : ℕ) : ℝ) := hnot_gt <| by
      rw [Nat.cast_sub hmn]; linarith only [hn_lo, hP100_le_1000, Nat.cast_nonneg (α := ℝ) m]
    have hn_not_2n' : ¬ approx P (n : ℝ) (2 * (n' : ℝ)) := hnot_lt <| by
      have hnn'R : (n : ℝ) ≤ n' := by exact_mod_cast hnn'.le
      linarith only [hnn'R, hn'_lo, hP100_le_1000]
    have hc_nm_half := hs.empCov_one_le_half hgs hn_t hnm_t hn_lo hnm_lo hn_not_nm
    have hc_n'_half := hs.empCov_one_le_half hgs hn_t hn'_t hn_lo hn'_lo hnn'_not_ap
    by_cases hboth : approx P (n : ℝ) (2 * ((n - m : ℕ) : ℝ)) ∧ approx P (2 * (n : ℝ)) (n' : ℝ)
    · obtain ⟨h_nm, h_2n⟩ := hboth
      have h32 : approx P ((3 : ℕ) * (n : ℝ)) ((2 : ℕ) * ((n' - m' : ℕ) : ℝ)) := by
        refine approx_of_lin_comb (a := 0) (a' := 2) (b := 3) (b' := -2) hs hgs (hcR (by norm_num))
          (hcR (by norm_num)) (hcR (by norm_num)) (hcR (by norm_num))
          (by rw [Nat.cast_sub (by omega)]; push_cast; ring) ?_
        unfold approx at h_nm h_2n hmm'_ap
        have ht1 := abs_sub (2 * (2 * (n : ℝ) - n') + ((n : ℝ) - 2 * ((n - m : ℕ) : ℝ)))
          (2 * ((m : ℝ) - m'))
        have ht2 := abs_add_le (2 * (2 * (n : ℝ) - n')) ((n : ℝ) - 2 * ((n - m : ℕ) : ℝ))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht1 ht2
        rw [show ((3 : ℕ) : ℝ) * n - ((2 : ℕ) : ℝ) * ((n' - m' : ℕ) : ℝ) =
          2 * (2 * (n : ℝ) - n') + ((n : ℝ) - 2 * ((n - m : ℕ) : ℝ)) - 2 * ((m : ℝ) - m') by
          rw [Nat.cast_sub hmn, Nat.cast_sub (by omega)]; push_cast; ring]
        nlinarith only [ht1, ht2, h_nm, h_2n, hmm'_ap, hR_nn,
          show 0 ≤ P / log P ^ (1000 : ℕ) by positivity]
      have hc_32 : |empCov P 1 n ((n' - m' : ℕ) : ℝ) - 1 / (12 * (3 : ℕ) * (2 : ℕ))| ≤ δ :=
        hs.empCov_resonant hgs hn_t hn'm'_t hn_lo hn'm'_lo (a := 3) (b := 2) (by norm_num)
          (by norm_num) (by decide) (le_trans (by norm_num) hR_ge10)
          (le_trans (by norm_num) hR_ge10) h32
      have hlo := (abs_le.mp hc_32).1; norm_num at hlo
      linarith only [heq322, hlo, hc_nm_half, hc_n'_half, hdelta]
    · have hc_ge := hs.empCov_one_ge_neg_delta hgs hn_t hn'm'_t hn_lo hn'm'_lo
      rcases not_and_or.mp hboth with hnot1 | hnot2
      · linarith only [heq322, hc_ge, hc_n'_half, hdelta,
          hs.empCov_one_le_third hgs hn_t hnm_t hn_lo hnm_lo hn_not_nm h2n_not_nm hnot1]
      · linarith only [heq322, hc_ge, hc_nm_half, hdelta,
          hs.empCov_one_le_third hgs hn_t hn'_t hn_lo hn'_lo hnn'_not_ap hnot2 hn_not_2n']
  · have hid := hs.empCov_one_identity hgs hchoose hmm' hmn hnn' hm'_t hJ_dom
    have hc_m'm' := hs.empCov_one_self hgs hm'_t hm'_lo
    have hdiff_rhs : -2 * δ ≤ empCov P 1 m' ((n' - m' : ℕ) : ℝ) - empCov P 1 m' n' := by
      rcases hs.empCov_one_cases hgs hm'_t hn'_t hm'_lo hn'_lo with
        ⟨a, b, ha1, hb1, hcop, ha_le, hb_le, hrel, hc2⟩ | ⟨_, hc2⟩
      · have hba : b < a := by
          by_contra hle; refine hnot_lt ?_ hrel
          nlinarith only [show (a : ℝ) ≤ b from Nat.cast_le.mpr (by omega),
            show 2 * (m' : ℝ) ≤ n' by exact_mod_cast h2m',
            show (1 : ℝ) ≤ b by exact_mod_cast hb1, hm'_lo, hP100_le_1000,
            Nat.cast_nonneg (α := ℝ) m']
        have hcop_sub : Nat.Coprime (a - b) b := by
          rw [← Nat.isCoprime_iff_coprime]; obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
          exact ⟨u, u + v, by rw [Nat.cast_sub hba.le]; linear_combination huv⟩
        have hrel_sub : approx P (((a - b : ℕ) : ℝ) * m') ((b : ℝ) * ((n' - m' : ℕ) : ℝ)) := by
          unfold approx at hrel ⊢; rwa [Nat.cast_sub hba.le, Nat.cast_sub (by omega),
            show ((a : ℝ) - b) * m' - b * ((n' : ℝ) - m') = a * m' - b * n' by ring]
        have hc1 : |empCov P 1 m' ((n' - m' : ℕ) : ℝ) - 1 / (12 * ((a - b : ℕ) : ℝ) * b)| ≤ δ :=
          hs.empCov_resonant hgs hm'_t hn'm'_t hm'_lo hn'm'_lo (by omega) hb1 hcop_sub
            (le_trans (by exact_mod_cast Nat.sub_le a b) ha_le) hb_le hrel_sub
        have hsub_pos : (0 : ℝ) < ((a - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmono : 1 / (12 * (a : ℝ) * (b : ℝ)) ≤ 1 / (12 * ((a - b : ℕ) : ℝ) * (b : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by nlinarith only [show ((a - b : ℕ) : ℝ) ≤ a from Nat.cast_le.mpr (Nat.sub_le a b),
              hb_pos])
        linarith only [hmono, (abs_le.mp hc1).1, (abs_le.mp hc2).2]
      · linarith only [hs.empCov_one_ge_neg_delta hgs hm'_t hn'm'_t hm'_lo hn'm'_lo,
          (abs_le.mp hc2).2]
    have heq319 : 1 / 12 - 4 * δ ≤
        empCov P 1 m' m + empCov P 1 m' ((n - m : ℕ) : ℝ) - empCov P 1 m' n := by
      linarith only [(abs_le.mp hid).1, (abs_le.mp hc_m'm').1, hdiff_rhs]
    have hm'_not_m : ¬ approx P (m' : ℝ) (m : ℝ) := mt approx_symm hmm'_ap
    have hm'mR : (m' : ℝ) ≤ m := by exact_mod_cast hmm'.le
    have hm_sub_m'_lo : P * log P ^ (1000 : ℕ) ≤ (m : ℝ) - m' := by
      have hge := hgs.ge_of_not_approx_zero (a := 1) (a' := -1) (b := 0) (b' := 0)
        (hcR (by norm_num)) (hcR (by norm_num)) (hcR (by norm_num)) (hcR (by norm_num))
        fun h => hmm'_ap (by unfold approx at h ⊢; convert h using 1; congr 1; push_cast; ring)
      rw [show ((1 : ℤ) : ℝ) * m + ((-1 : ℤ) : ℝ) * m' + ((0 : ℤ) : ℝ) * n +
        ((0 : ℤ) : ℝ) * n' = (m : ℝ) - m' by push_cast; ring,
        abs_of_nonneg (by linarith only [hm'mR])] at hge; exact hge
    have hmnmR : (m : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (show m ≤ n - m by omega)
    have hm'_not_nm : ¬ approx P (m' : ℝ) ((n - m : ℕ) : ℝ) :=
      hnot_lt (by linarith only [hm_sub_m'_lo, hmnmR, hP100_le_1000])
    have hm'_not_2m : ¬ approx P (m' : ℝ) (2 * (m : ℝ)) :=
      hnot_lt (by linarith only [hm_sub_m'_lo, hm_lo, hP100_le_1000])
    have hm'_not_2nm : ¬ approx P (m' : ℝ) (2 * ((n - m : ℕ) : ℝ)) :=
      hnot_lt (by linarith only [hm_sub_m'_lo, hmnmR, hm_lo, hP100_le_1000])
    have hc_m_half := hs.empCov_one_le_half hgs hm'_t hm_t hm'_lo hm_lo hm'_not_m
    have hc_nm_half := hs.empCov_one_le_half hgs hm'_t hnm_t hm'_lo hnm_lo hm'_not_nm
    by_cases hboth : approx P (2 * (m' : ℝ)) (m : ℝ) ∧ approx P (2 * (m' : ℝ)) ((n - m : ℕ) : ℝ)
    · obtain ⟨h_2m', h_2nm'⟩ := hboth
      have h41 : approx P ((4 : ℕ) * (m' : ℝ)) ((1 : ℕ) * (n : ℝ)) := by
        refine approx_of_lin_comb (a := 0) (a' := 4) (b := -1) (b' := 0) hs hgs (hcR (by norm_num))
          (hcR (by norm_num)) (hcR (by norm_num)) (hcR (by norm_num)) (by push_cast; ring) ?_
        unfold approx at h_2m' h_2nm'
        have ht := abs_add_le (2 * (m' : ℝ) - m) (2 * (m' : ℝ) - ((n - m : ℕ) : ℝ))
        rw [show ((4 : ℕ) : ℝ) * m' - ((1 : ℕ) : ℝ) * n =
          (2 * (m' : ℝ) - m) + (2 * (m' : ℝ) - ((n - m : ℕ) : ℝ)) by
          rw [Nat.cast_sub hmn]; push_cast; ring]
        nlinarith only [ht, h_2m', h_2nm', hR_nn, show 0 ≤ P / log P ^ (1000 : ℕ) by positivity]
      have hc_41 : |empCov P 1 m' n - 1 / (12 * (4 : ℕ) * (1 : ℕ))| ≤ δ :=
        hs.empCov_resonant hgs hm'_t hn_t hm'_lo hn_lo (a := 4) (b := 1) (by norm_num)
          (by norm_num) (by decide) (le_trans (by norm_num) hR_ge10)
          (le_trans (by norm_num) hR_ge10) h41
      have hlo := (abs_le.mp hc_41).1; norm_num at hlo
      linarith only [heq319, hlo, hc_m_half, hc_nm_half, hdelta]
    · have hc_n_ge := hs.empCov_one_ge_neg_delta hgs hm'_t hn_t hm'_lo hn_lo
      rcases not_and_or.mp hboth with hnot1 | hnot2
      · linarith only [heq319, hc_n_ge, hc_nm_half, hdelta,
          hs.empCov_one_le_third hgs hm'_t hm_t hm'_lo hm_lo hm'_not_m hnot1 hm'_not_2m]
      · linarith only [heq319, hc_n_ge, hc_m_half, hdelta,
          hs.empCov_one_le_third hgs hm'_t hnm_t hm'_lo hnm_lo hm'_not_nm hnot2 hm'_not_2nm]
theorem proposition1_9 (_hPNT : StrongPNT)
    (h12i : Proposition1_12_i) (h12ii : Proposition1_12_ii) : Proposition1_9 := by
  intro ε hε; set ε₀ : ℝ := min ε ((1 : ℝ) / 10)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num); have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_lt1 : ε₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C₁, C₂, P₀, hCov⟩ := exists_covSetup hε₀_pos hε₀_lt1 h12i h12ii
  obtain ⟨L_delta, _, hL_delta⟩ :=
    mul_rpow_le_rpow_eventually (C := 300000) (by norm_num : (0 : ℝ) < (1 : ℝ) / 1000)
  obtain ⟨L_J1, _, hL_J1⟩ :=
    mul_rpow_le_rpow_eventually (C := 3) (by linarith : (3 : ℝ) / 2 - ε₀ / 10 < (3 : ℝ) / 2)
  obtain ⟨L_J2, _, hL_J2⟩ := mul_rpow_le_rpow_eventually (C := 3) (by norm_num : (1 : ℝ) < 3 / 2)
  let L₁ : ℝ := max L_delta (max L_J1 (max L_J2 10))
  obtain ⟨N₀, hScale⟩ := exists_good_scale (ε := ε₀) (P₀ := max P₀ (exp L₁)) hε₀_pos hε₀_lt1
  set t₀ : ℕ := ⌈exp (N₀ : ℝ)⌉₊ + 2
  have hlog_ge1 {k : ℕ} (hk : 4 ≤ k) : 1 ≤ log (k : ℝ) := by
    have h4 := (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 4)).trans
      (Nat.cast_le.mpr hk : (4 : ℝ) ≤ k)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h4
  refine ⟨max 1 (t₀ : ℝ), by positivity, fun t n m n' m' ht hn hn' hm1 h2m hm'1 h2m' => ?_⟩
  have hexp_ge1 : 1 ≤ exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
    Real.one_le_exp (Real.rpow_nonneg (by linarith [hlog_ge1 (show 4 ≤ n + n' by omega)]) _)
  by_cases ht_small : t < t₀
  · have hb1 := solution_bounds ht hn; have hb2 := solution_bounds ht hn'
    have hle (k : ℕ) (hk : k ≤ t₀) : (k : ℝ) ≤ t₀ := Nat.cast_le.mpr hk
    have hC_exp : (t₀ : ℝ) ≤ max 1 (t₀ : ℝ) * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
      ((le_max_right 1 (t₀ : ℝ)).trans_eq (mul_one _).symm).trans
        (mul_le_mul_of_nonneg_left hexp_ge1 (by positivity))
    exact ⟨abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) m', hle m (by omega)],
        by linarith [Nat.cast_nonneg (α := ℝ) m, hle m' (by omega)]⟩,
      fun _ _ => abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n', hle n (by omega)],
        by linarith [Nat.cast_nonneg (α := ℝ) n, hle n' (by omega)]⟩⟩
  · push Not at ht_small
    have hordered (a b a' b' : ℕ) (ha : a.choose b = t) (ha' : a'.choose b' = t)
        (hb1 : 1 ≤ b) (h2b : 2 * b ≤ a) (hb'1 : 1 ≤ b') (h2b' : 2 * b' ≤ a') (hbb' : b' < b) :
        (|(b' : ℝ) - b| ≤ max 1 (t₀ : ℝ) * exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε))) ∧
        (exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (b : ℝ) →
         exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (b' : ℝ) →
         |(a' : ℝ) - a| ≤ max 1 (t₀ : ℝ) * exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε))) := by
      have haa' : a < a' := lt_of_choose_eq_of_lt ha ha' h2b hbb'
      have ha'_ge_N0 : N₀ ≤ a' := by
        refine Nat.cast_le (α := ℝ).mp ((?_ : (N₀ : ℝ) ≤ log (t : ℝ)).trans (log_t_le_n ht ha'))
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈exp (N₀ : ℝ)⌉₊ ≤ t by omega)))
      have hexp_mono : exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤
          exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) := Real.exp_le_exp.mpr <|
        (Real.rpow_le_rpow (Real.log_nonneg (Nat.one_le_cast.mpr (show 1 ≤ a' by omega)))
          (Real.log_le_log (Nat.cast_pos.mpr (show 0 < a' by omega))
            (Nat.cast_le.mpr (show a' ≤ a + a' by omega)))
          (by linarith only [hε₀_pos] : (0 : ℝ) ≤ 2 / 3 + ε₀)).trans
          (Real.rpow_le_rpow_of_exponent_le (hlog_ge1 (show 4 ≤ a + a' by omega))
            (by linarith only [hε₀_le] : (2 : ℝ) / 3 + ε₀ ≤ 2 / 3 + ε))
      have hno_sep : ¬ (exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤ (b : ℝ) - b' ∨
          (exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤ (b : ℝ) ∧
           exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤ (b' : ℝ) ∧
           exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀)) ≤ (a' : ℝ) - a)) := fun hsep => by
        obtain ⟨P, hP_ge, hgs⟩ := hScale a b a' b' ha'_ge_N0 hbb' (by omega) haa' hsep
        have hs := hCov P ((le_max_left _ _).trans hP_ge)
        have hL_ge : L₁ ≤ log P := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
            ((le_max_right _ _).trans hP_ge)
        simp only [L₁, max_le_iff] at hL_ge; obtain ⟨hd, hj1, hj2, _⟩ := hL_ge
        have hdelta : covDelta P < 1 / 1000 := by
          have hL := hL_delta (log P) hd; simp only [Real.rpow_zero, mul_one] at hL
          unfold covDelta; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hJ_dom : log P ^ ((3 : ℝ) / 2 - ε₀ / 10) + log P < log P ^ ((3 : ℝ) / 2) := by
          have h1 := hL_J1 (log P) hj1; have h2 := hL_J2 (log P) hj2; rw [Real.rpow_one] at h2
          linarith [Real.rpow_pos_of_pos (by linarith [hs.hlogP_ge] : 0 < log P) ((3 : ℝ) / 2)]
        exact contradiction_of_goodScale hs hgs (ha.trans ha'.symm) hb1 h2b hb'1 h2b'
          hbb' haa' hJ_dom hdelta
      have hbd_C {x : ℝ} (hx : x < exp (log (a' : ℝ) ^ ((2 : ℝ) / 3 + ε₀))) :
          x ≤ max 1 (t₀ : ℝ) * exp (log ((a + a' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + ε)) :=
        (hx.le.trans hexp_mono).trans <|
          le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left 1 (t₀ : ℝ))
      refine ⟨?_, fun hb_big hb'_big => ?_⟩
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hbb'.le))]
        exact hbd_C (lt_of_not_ge fun h => hno_sep (Or.inl h))
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr haa'.le))]
        exact hbd_C (lt_of_not_ge fun h =>
          hno_sep (Or.inr ⟨hexp_mono.trans hb_big, hexp_mono.trans hb'_big, h⟩))
    rcases lt_trichotomy m' m with hlt | rfl | hgt
    · exact hordered n m n' m' hn hn' hm1 h2m hm'1 h2m' hlt
    · have hne_eq : n' = n := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
        · have := choose_strictMono_left hm'1 (by omega) h1; omega
        · have := choose_strictMono_left hm1 (by omega) h2; omega
      subst hne_eq; simp only [sub_self, abs_zero]; exact ⟨by positivity, fun _ _ => by positivity⟩
    · have hswap := Nat.add_comm n' n ▸ hordered n' m' n m hn' hn hm'1 h2m' hm1 h2m hgt
      exact ⟨abs_sub_comm (m' : ℝ) m ▸ hswap.1,
        fun h1 h2 => abs_sub_comm (n' : ℝ) n ▸ hswap.2 h2 h1⟩
end SingmastersConjecture.Distance
