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
public import SingmastersConjecture.Outer.OuterUniqueness
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# Explicit Collisions, the Lind–Singmaster Family, H1 Disproofs, and Genus-2 Reductions

This module proves unconditional concrete and parametric results on Pascal's triangle:
1. The Lind–Singmaster infinite family (`lindSingmaster_choose_eq`,
   `six_le_multiplicity_lindSingmaster`, `multiplicity_ge_six_infinitely_often`).
2. Sharp non-vacuity boundary disproofs for H1: `¬ OuterUniquenessAt ε` for `ε ≥ 1/3` and
   `¬ SharpOuterUniquenessAt ε` for `ε ≥ 19/100` (witnessed by `C(104, 39) = C(103, 40)`).
3. Triangular equivalence (`triangular_iff_eight_mul_add_one_sq`) and pure-kernel exact
   multiplicities for all seven known sporadic collisions (`N 3003 = 8` and
   `N 120 = N 210 = N 1540 = N 7140 = N 11628 = N 24310 = 6`), verified purely in the Lean kernel.
4. Precondition-free algebraic genus-2 hyperelliptic reductions for the pairs `(4, 5)`, `(2, 10)`,
   and `(4, 10)`.
-/

@[expose] public section

namespace SingmastersConjecture

/-! ## Section 1: The Lind–Singmaster Infinite Family -/

/-- The `i`-th value of the Lind–Singmaster infinite family of binomial collisions:
`C(F_{2i+2} · F_{2i+3}, F_{2i} · F_{2i+3})`. -/
def lindSingmaster (i : ℕ) : ℕ :=
  (lindSingmasterN i).choose (lindSingmasterM i)

/-- Cassini-type Fibonacci identity `F_{2i+1} · F_{2i+3} = F_{2i+2}^2 + 1`. -/
theorem fib_odd_mul_next_odd (i : ℕ) :
    Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) = Nat.fib (2 * i + 2) ^ 2 + 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h3 : Nat.fib (2 * i + 3) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) :=
      Nat.fib_add_two
    have h4 : Nat.fib (2 * i + 4) = Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3) :=
      Nat.fib_add_two
    have h5 : Nat.fib (2 * i + 5) = Nat.fib (2 * i + 3) + Nat.fib (2 * i + 4) :=
      Nat.fib_add_two
    have e1 : 2 * (i + 1) + 1 = 2 * i + 3 := by omega
    have e2 : 2 * (i + 1) + 2 = 2 * i + 4 := by omega
    have e3 : 2 * (i + 1) + 3 = 2 * i + 5 := by omega
    rw [e1, e2, e3]
    calc Nat.fib (2 * i + 3) * Nat.fib (2 * i + 5)
        = Nat.fib (2 * i + 3) *
            (Nat.fib (2 * i + 3) + (Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3))) := by
          rw [h5, h4]
      _ = (Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2)) * Nat.fib (2 * i + 3) +
            Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) + Nat.fib (2 * i + 3) ^ 2 := by
          rw [← h3]; ring
      _ = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) +
            2 * Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) + Nat.fib (2 * i + 3) ^ 2 := by
          ring
      _ = (Nat.fib (2 * i + 2) ^ 2 + 1) +
            2 * Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) + Nat.fib (2 * i + 3) ^ 2 := by
          rw [ih]
      _ = (Nat.fib (2 * i + 2) + Nat.fib (2 * i + 3)) ^ 2 + 1 := by ring
      _ = Nat.fib (2 * i + 4) ^ 2 + 1 := by rw [← h4]

/-- Companion Fibonacci identity `F_{2i} · F_{2i+3} + 1 = F_{2i+1} · F_{2i+2}`. -/
theorem fib_even_mul_add_three (i : ℕ) :
    Nat.fib (2 * i) * Nat.fib (2 * i + 3) + 1 = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2) := by
  have hc : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) := Nat.fib_add_two
  have hd : Nat.fib (2 * i + 3) = Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) := Nat.fib_add_two
  have hcas := fib_odd_mul_next_odd i
  have hkey : Nat.fib (2 * i) * Nat.fib (2 * i + 2) + 1 = Nat.fib (2 * i + 1) ^ 2 := by
    apply Nat.add_right_cancel (m := Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2))
    calc (Nat.fib (2 * i) * Nat.fib (2 * i + 2) + 1) +
            Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2)
        = (Nat.fib (2 * i) + Nat.fib (2 * i + 1)) * Nat.fib (2 * i + 2) + 1 := by ring
      _ = Nat.fib (2 * i + 2) ^ 2 + 1 := by rw [← hc]; ring
      _ = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) := hcas.symm
      _ = Nat.fib (2 * i + 1) * (Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2)) := by rw [hd]
      _ = Nat.fib (2 * i + 1) ^ 2 + Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2) := by ring
  calc Nat.fib (2 * i) * Nat.fib (2 * i + 3) + 1
      = Nat.fib (2 * i) * (Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2)) + 1 := by rw [hd]
    _ = Nat.fib (2 * i) * Nat.fib (2 * i + 1) +
          (Nat.fib (2 * i) * Nat.fib (2 * i + 2) + 1) := by ring
    _ = Nat.fib (2 * i) * Nat.fib (2 * i + 1) + Nat.fib (2 * i + 1) ^ 2 := by rw [hkey]
    _ = Nat.fib (2 * i + 1) * (Nat.fib (2 * i) + Nat.fib (2 * i + 1)) := by ring
    _ = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2) := by rw [← hc]

/-- Difference `n_i - m_i = F_{2i+1} · F_{2i+3}` along the Lind–Singmaster family. -/
theorem lindSingmasterN_sub_lindSingmasterM (i : ℕ) :
    lindSingmasterN i - lindSingmasterM i = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) := by
  have hc : Nat.fib (2 * i + 2) = Nat.fib (2 * i) + Nat.fib (2 * i + 1) := Nat.fib_add_two
  have hsum : lindSingmasterN i =
      lindSingmasterM i + Nat.fib (2 * i + 1) * Nat.fib (2 * i + 3) := by
    simp only [lindSingmasterN, lindSingmasterM]
    rw [hc, Nat.add_mul]
  rw [hsum, Nat.add_sub_cancel_left]

/-- Every Lind–Singmaster row coordinate satisfies `2 ≤ lindSingmasterN i`. -/
theorem two_le_lindSingmasterN (i : ℕ) : 2 ≤ lindSingmasterN i := by
  have h1 : 1 ≤ Nat.fib (2 * i + 2) := Nat.fib_mono (by omega : 2 ≤ 2 * i + 2)
  have h2 : 2 ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega : 3 ≤ 2 * i + 3)
  calc 2 = 1 * 2 := by norm_num
    _ ≤ Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) := Nat.mul_le_mul h1 h2

/-- The Lind–Singmaster binomial collision identity `C(n_i, m_i) = C(n_i - 1, m_i + 1)`
holds unconditionally for every `i : ℕ`. -/
theorem lindSingmaster_choose_eq (i : ℕ) :
    (lindSingmasterN i).choose (lindSingmasterM i) =
      (lindSingmasterN i - 1).choose (lindSingmasterM i + 1) := by
  set n' : ℕ := lindSingmasterN i - 1
  set m : ℕ := lindSingmasterM i
  have hn2 : 2 ≤ lindSingmasterN i := two_le_lindSingmasterN i
  have hn : n' + 1 = lindSingmasterN i := by omega
  have hsub1 : n' + 1 - m = Nat.fib (2 * i + 2) ^ 2 + 1 := by
    rw [hn, lindSingmasterN_sub_lindSingmasterM, fib_odd_mul_next_odd]
  have hsub2 : n' - m = Nat.fib (2 * i + 2) ^ 2 := by omega
  have hm1 : m + 1 = Nat.fib (2 * i + 1) * Nat.fib (2 * i + 2) :=
    fib_even_mul_add_three i
  have hprod : (n' + 1) * (m + 1) = (n' + 1 - m) * (n' - m) := by
    rw [hsub1, hsub2, hn, lindSingmasterN, hm1, ← fib_odd_mul_next_odd i]
    ring
  have h1 := Nat.choose_succ_right_eq n' m
  have h2 := Nat.choose_mul_succ_eq n' m
  rw [← hn]
  apply Nat.mul_right_cancel (m := (n' + 1) * (m + 1)) (by positivity)
  calc (n' + 1).choose m * ((n' + 1) * (m + 1))
      = (n' + 1).choose m * ((n' + 1 - m) * (n' - m)) := by rw [hprod]
    _ = ((n' + 1).choose m * (n' + 1 - m)) * (n' - m) := by ring
    _ = (n'.choose m * (n' + 1)) * (n' - m) := by rw [← h2]
    _ = (n'.choose m * (n' - m)) * (n' + 1) := by ring
    _ = (n'.choose (m + 1) * (m + 1)) * (n' + 1) := by rw [← h1]
    _ = n'.choose (m + 1) * ((n' + 1) * (m + 1)) := by ring

/-- For `1 ≤ i`, `5 ≤ lindSingmasterM i`. -/
theorem five_le_lindSingmasterM {i : ℕ} (hi : 1 ≤ i) : 5 ≤ lindSingmasterM i := by
  have h1 : 1 ≤ Nat.fib (2 * i) := Nat.fib_mono (by omega : 2 ≤ 2 * i)
  have h2 : 5 ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega : 5 ≤ 2 * i + 3)
  calc 5 = 1 * 5 := by norm_num
    _ ≤ Nat.fib (2 * i) * Nat.fib (2 * i + 3) := Nat.mul_le_mul h1 h2

/-- For `1 ≤ i`, `15 ≤ lindSingmasterN i`. -/
theorem fifteen_le_lindSingmasterN {i : ℕ} (hi : 1 ≤ i) : 15 ≤ lindSingmasterN i := by
  have h1 : 3 ≤ Nat.fib (2 * i + 2) := Nat.fib_mono (by omega : 4 ≤ 2 * i + 2)
  have h2 : 5 ≤ Nat.fib (2 * i + 3) := Nat.fib_mono (by omega : 5 ≤ 2 * i + 3)
  calc 15 = 3 * 5 := by norm_num
    _ ≤ Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) := Nat.mul_le_mul h1 h2

/-- Strict left-half margin: `2 * lindSingmasterM i + 5 ≤ lindSingmasterN i` for all `1 ≤ i`. -/
theorem two_mul_add_five_le_lindSingmasterN {i : ℕ} (hi : 1 ≤ i) :
    2 * lindSingmasterM i + 5 ≤ lindSingmasterN i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have e0 : 2 * (j + 1) = 2 * j + 2 := by omega
  have hf4 : Nat.fib (2 * j + 4) = Nat.fib (2 * j + 2) + Nat.fib (2 * j + 3) := Nat.fib_add_two
  have hf3 : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) := Nat.fib_add_two
  have hdecomp : lindSingmasterN (j + 1) =
      2 * lindSingmasterM (j + 1) + Nat.fib (2 * j + 1) * Nat.fib (2 * j + 5) := by
    simp only [lindSingmasterN, lindSingmasterM, e0]
    rw [hf4, hf3]
    ring
  have h1 : 1 ≤ Nat.fib (2 * j + 1) := Nat.fib_mono (by omega : 1 ≤ 2 * j + 1)
  have h2 : 5 ≤ Nat.fib (2 * j + 5) := Nat.fib_mono (by omega : 5 ≤ 2 * j + 5)
  have h5 : 5 ≤ Nat.fib (2 * j + 1) * Nat.fib (2 * j + 5) := by
    calc 5 = 1 * 5 := by norm_num
      _ ≤ Nat.fib (2 * j + 1) * Nat.fib (2 * j + 5) := Nat.mul_le_mul h1 h2
  omega

/-- For `1 ≤ i`, `lindSingmasterN i < lindSingmaster i`. -/
theorem lindSingmasterN_lt_lindSingmaster {i : ℕ} (hi : 1 ≤ i) :
    lindSingmasterN i < lindSingmaster i := by
  have hm5 := five_le_lindSingmasterM hi
  have hmargin := two_mul_add_five_le_lindSingmasterN hi
  calc lindSingmasterN i = (lindSingmasterN i).choose 1 := (Nat.choose_one_right _).symm
    _ < (lindSingmasterN i).choose (lindSingmasterM i) :=
      choose_strictMono_right_half (by omega) (by omega)

/-- Linear lower bound `2 * i + 3 ≤ lindSingmaster i` for all `1 ≤ i`. -/
theorem le_lindSingmaster {i : ℕ} (hi : 1 ≤ i) : 2 * i + 3 ≤ lindSingmaster i := by
  have h1 : 3 ≤ Nat.fib (2 * i + 2) := Nat.fib_mono (by omega : 4 ≤ 2 * i + 2)
  have h2 : 2 * i + 3 ≤ Nat.fib (2 * i + 3) := Nat.le_fib_self (by omega : 5 ≤ 2 * i + 3)
  have hlt := lindSingmasterN_lt_lindSingmaster hi
  have hmul : 2 * i + 3 ≤ lindSingmasterN i := by
    calc 2 * i + 3 = 1 * (2 * i + 3) := (Nat.one_mul _).symm
      _ ≤ Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) := Nat.mul_le_mul (by omega) h2
  omega

/-- Every Lind–Singmaster value (`i ≥ 1`) appears at least 6 times in Pascal's triangle. -/
theorem six_le_multiplicity_lindSingmaster (i : ℕ) (hi : 1 ≤ i) :
    6 ≤ N (lindSingmaster i) := by
  set n : ℕ := lindSingmasterN i
  set m : ℕ := lindSingmasterM i
  set t : ℕ := lindSingmaster i
  have hm5 : 5 ≤ m := five_le_lindSingmasterM hi
  have hn15 : 15 ≤ n := fifteen_le_lindSingmasterN hi
  have hmargin : 2 * m + 5 ≤ n := two_mul_add_five_le_lindSingmasterN hi
  have hnt : n < t := lindSingmasterN_lt_lindSingmaster hi
  let s : Finset (ℕ × ℕ) := {(t, 1), (n, m), (n - 1, m + 1)}
  have hs_card : s.card = 3 := by
    have h1 : (t, 1) ∉ ({(n, m), (n - 1, m + 1)} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    have h2 : (n, m) ∉ ({(n - 1, m + 1)} : Finset (ℕ × ℕ)) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      omega
    simp only [s, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_singleton]
  have hs_strict : ∀ p ∈ (s : Set (ℕ × ℕ)), p.1.choose p.2 = t ∧ 2 * p.2 < p.1 := by
    intro p hp
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨Nat.choose_one_right t, by omega⟩
    · exact ⟨rfl, by omega⟩
    · exact ⟨(lindSingmaster_choose_eq i).symm, by omega⟩
  have hle := two_mul_ncard_le_multiplicity_of_strictLeft (by omega : 2 ≤ t) hs_strict
  rw [Set.ncard_coe_finset, hs_card] at hle
  exact hle

/-- Singmaster's lower bound: `N(t) ≥ 6` holds for infinitely many `t`. -/
theorem multiplicity_ge_six_infinitely_often : ∀ T : ℕ, ∃ t ≥ T, 6 ≤ N t := by
  intro T
  refine ⟨lindSingmaster (T + 1), ?_, six_le_multiplicity_lindSingmaster (T + 1) (by omega)⟩
  have hle := le_lindSingmaster (i := T + 1) (by omega)
  omega

/-! ## Section 2: Sharp H1 Non-Vacuity Boundary Disproofs -/

private lemma lt_exp_log_rpow_of_ge_one_third {a b : ℕ} {ε : ℝ}
    (ha : 3 ≤ a) (hba : b < a) (hε : (1 : ℝ) / 3 ≤ ε) :
    (b : ℝ) < Real.exp (Real.log (a : ℝ) ^ ((2 : ℝ) / 3 + ε)) := by
  have hlog1 : 1 ≤ Real.log (a : ℝ) := (one_lt_log_of_three_le ha).le
  have hrpow : Real.log (a : ℝ) ≤ Real.log (a : ℝ) ^ ((2 : ℝ) / 3 + ε) := by
    calc Real.log (a : ℝ) = Real.log (a : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (a : ℝ) ^ ((2 : ℝ) / 3 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hba_r : (b : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hba
  calc (b : ℝ) < (a : ℝ) := hba_r
    _ = Real.exp (Real.log (a : ℝ)) := (Real.exp_log ha_pos).symm
    _ ≤ Real.exp (Real.log (a : ℝ) ^ ((2 : ℝ) / 3 + ε)) := Real.exp_le_exp.mpr hrpow

/-- H1 non-vacuity boundary (asymptotic): `OuterUniquenessAt ε` is **false** for every
`ε ≥ 1/3`, because infinitely many Lind–Singmaster pairs lie inside `outerLeftSet ε t`. -/
theorem not_outerUniquenessAt_of_ge_one_third (ε : ℝ) (hε : (1 : ℝ) / 3 ≤ ε) :
    ¬ OuterUniquenessAt ε := by
  rintro ⟨T₀, hT₀⟩
  set i : ℕ := T₀ + 1
  set n : ℕ := lindSingmasterN i
  set m : ℕ := lindSingmasterM i
  set t : ℕ := lindSingmaster i
  have hm5 : 5 ≤ m := five_le_lindSingmasterM (by omega : 1 ≤ i)
  have hn15 : 15 ≤ n := fifteen_le_lindSingmasterN (by omega : 1 ≤ i)
  have hmargin : 2 * m + 5 ≤ n := two_mul_add_five_le_lindSingmasterN (by omega : 1 ≤ i)
  have ht_ge : T₀ ≤ t := by
    have hle := le_lindSingmaster (i := i) (by omega)
    omega
  have hp1 : (n, m) ∈ outerLeftSet ε t :=
    ⟨rfl, by omega, lt_exp_log_rpow_of_ge_one_third (by omega) (by omega) hε, by omega⟩
  have hp2 : (n - 1, m + 1) ∈ outerLeftSet ε t :=
    ⟨(lindSingmaster_choose_eq i).symm, by omega,
      lt_exp_log_rpow_of_ge_one_third (by omega) (by omega) hε, by omega⟩
  have hne : (n, m) ≠ (n - 1, m + 1) := by
    intro heq
    have hm_eq := congr_arg Prod.snd heq
    omega
  have hsub : ({(n, m), (n - 1, m + 1)} : Set (ℕ × ℕ)) ⊆ outerLeftSet ε t := by
    rintro p (rfl | rfl)
    · exact hp1
    · exact hp2
  have hcard2 : 2 ≤ outerLeftCount ε t := by
    calc 2 = ({(n, m), (n - 1, m + 1)} : Set (ℕ × ℕ)).ncard := (Set.ncard_pair hne).symm
      _ ≤ outerLeftCount ε t := Set.ncard_le_ncard hsub (outerLeftSet_finite ε t)
  have hcard1 : outerLeftCount ε t ≤ 1 := hT₀ t ht_ge
  omega

private lemma forty_lt_exp_log_103_rpow :
    (40 : ℝ) < Real.exp (Real.log (103 : ℝ) ^ ((2 : ℝ) / 3 + (19 : ℝ) / 100)) := by
  have h2lo : (693147 : ℝ) / 1000000 < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have h2hi : Real.log 2 < (693148 : ℝ) / 1000000 :=
    lt_trans Real.log_two_lt_d9 (by norm_num)
  have h5lo : (1609437 : ℝ) / 1000000 < Real.log 5 :=
    lt_trans (by norm_num) Real.log_five_gt_d9
  have h5hi : Real.log 5 < (1609438 : ℝ) / 1000000 :=
    lt_trans Real.log_five_lt_d9 (by norm_num)
  have hlog40 : Real.log (40 : ℝ) < (3689 : ℝ) / 1000 := by
    have h40 : (40 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 5 := by norm_num
    rw [h40, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    linarith
  have hlog103 : (4628 : ℝ) / 1000 < Real.log (103 : ℝ) := by
    have hlt : Real.log ((512 : ℝ) / 5) < Real.log (103 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h512 : (512 : ℝ) / 5 = (2 : ℝ) ^ (9 : ℕ) / 5 := by norm_num
    rw [h512, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hlog40_pos : 0 < Real.log (40 : ℝ) := Real.log_pos (by norm_num)
  have hlog103_pos : 0 < Real.log (103 : ℝ) := by linarith
  have hloglog40 : Real.log (Real.log (40 : ℝ)) < (13086 : ℝ) / 10000 := by
    have hlt : Real.log (Real.log (40 : ℝ)) < Real.log ((3689 : ℝ) / 1000) :=
      Real.log_lt_log hlog40_pos hlog40
    have hsplit : (3689 : ℝ) / 1000 = 4 * ((3689 : ℝ) / 4000) := by norm_num
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_four_eq] at hlt
    have hub : Real.log ((3689 : ℝ) / 4000) ≤ (3689 : ℝ) / 4000 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hloglog103 : (1529 : ℝ) / 1000 < Real.log (Real.log (103 : ℝ)) := by
    have hlt : Real.log ((4628 : ℝ) / 1000) < Real.log (Real.log (103 : ℝ)) :=
      Real.log_lt_log (by norm_num) hlog103
    have hsplit : (4628 : ℝ) / 1000 = 5 / ((5000 : ℝ) / 4628) := by norm_num
    rw [hsplit, Real.log_div (by norm_num) (by norm_num)] at hlt
    have hub : Real.log ((5000 : ℝ) / 4628) ≤ (5000 : ℝ) / 4628 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hmain : Real.log (Real.log (40 : ℝ)) <
      Real.log (Real.log (103 : ℝ) ^ ((2 : ℝ) / 3 + (19 : ℝ) / 100)) := by
    rw [Real.log_rpow hlog103_pos]
    linarith
  have hstep : Real.log (40 : ℝ) < Real.log (103 : ℝ) ^ ((2 : ℝ) / 3 + (19 : ℝ) / 100) :=
    (Real.log_lt_log_iff hlog40_pos (Real.rpow_pos_of_pos hlog103_pos _)).mp hmain
  have hexp := Real.exp_lt_exp.mpr hstep
  rwa [Real.exp_log (by norm_num : (0 : ℝ) < 40)] at hexp

/-- H1 non-vacuity boundary (sharp): `SharpOuterUniquenessAt ε` is **false** for every
`ε ≥ 19/100`, witnessed by the second Lind–Singmaster collision
`C(104, 39) = C(103, 40) > 24310`. -/
theorem not_sharpOuterUniquenessAt_of_ge_nineteen_hundredths
    (ε : ℝ) (hε : (19 : ℝ) / 100 ≤ ε) : ¬ SharpOuterUniquenessAt ε := by
  intro hsharp
  set t : ℕ := lindSingmaster 2
  have hn2 : lindSingmasterN 2 = 104 := lindSingmasterN_two
  have hm2 : lindSingmasterM 2 = 39 := lindSingmasterM_two
  have ht_eq : (104 : ℕ).choose 39 = t := by
    simp only [t, lindSingmaster, hn2, hm2]
  have ht_eq' : (103 : ℕ).choose 40 = t := by
    have h := lindSingmaster_choose_eq 2
    rw [hn2, hm2] at h
    exact h.symm.trans ht_eq
  have ht_gt : 24310 < t := by
    have hpow : 2 ^ 39 ≤ t := two_pow_le_of_choose_eq ht_eq (by omega)
    have hnum : 24310 < 2 ^ 39 := by norm_num
    omega
  have h40 := forty_lt_exp_log_103_rpow
  have h39 : ((39 : ℕ) : ℝ) <
      Real.exp (Real.log ((104 : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + (19 : ℝ) / 100)) := by
    have hlog_le : Real.log (103 : ℝ) ≤ Real.log (104 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hrpow_le : Real.log (103 : ℝ) ^ ((2 : ℝ) / 3 + (19 : ℝ) / 100) ≤
        Real.log (104 : ℝ) ^ ((2 : ℝ) / 3 + (19 : ℝ) / 100) :=
      Real.rpow_le_rpow (Real.log_nonneg (by norm_num)) hlog_le (by norm_num)
    push_cast
    calc (39 : ℝ) < (40 : ℝ) := by norm_num
      _ < Real.exp (Real.log (103 : ℝ) ^ ((2 : ℝ) / 3 + (19 : ℝ) / 100)) := h40
      _ ≤ Real.exp (Real.log (104 : ℝ) ^ ((2 : ℝ) / 3 + (19 : ℝ) / 100)) :=
        Real.exp_le_exp.mpr hrpow_le
  have hp1 : (104, 39) ∈ outerLeftSet ((19 : ℝ) / 100) t :=
    ⟨ht_eq, by omega, h39, by omega⟩
  have hp2 : (103, 40) ∈ outerLeftSet ((19 : ℝ) / 100) t := by
    refine ⟨ht_eq', by omega, ?_, by omega⟩
    simpa only [Nat.cast_ofNat] using h40
  have hne : ((104, 39) : ℕ × ℕ) ≠ (103, 40) := by decide
  have hsub : ({(104, 39), (103, 40)} : Set (ℕ × ℕ)) ⊆ outerLeftSet ((19 : ℝ) / 100) t := by
    rintro p (rfl | rfl)
    · exact hp1
    · exact hp2
  have hcard19 : 2 ≤ outerLeftCount ((19 : ℝ) / 100) t := by
    calc 2 = ({(104, 39), (103, 40)} : Set (ℕ × ℕ)).ncard := (Set.ncard_pair hne).symm
      _ ≤ outerLeftCount ((19 : ℝ) / 100) t :=
        Set.ncard_le_ncard hsub (outerLeftSet_finite _ t)
  have hcard_eps : 2 ≤ outerLeftCount ε t :=
    le_trans hcard19 (outerLeftCount_mono hε t)
  have hle1 : outerLeftCount ε t ≤ 1 := hsharp t ht_gt
  omega

/-! ## Section 3: Triangular Equivalence and Exact Sporadic Multiplicities -/

/-- A positive integer `t ≥ 1` is a triangular number `C(n, 2)` (`n ≥ 2`) if and only if
`8 * t + 1` is a perfect square. -/
theorem triangular_iff_eight_mul_add_one_sq (t : ℕ) (ht : 1 ≤ t) :
    (∃ n : ℕ, 2 ≤ n ∧ n.choose 2 = t) ↔ ∃ y : ℕ, 8 * t + 1 = y ^ 2 := by
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
      Nat.mul_one, Nat.factorial_two, h] at hdesc
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub] at hdesc
    refine ⟨2 * k + 3, ?_⟩
    calc 8 * t + 1 = 4 * (2 * t) + 1 := by ring
      _ = 4 * ((k + 1) * (k + 2)) + 1 := by rw [← hdesc]
      _ = (2 * k + 3) ^ 2 := by ring
  · rintro ⟨y, hy⟩
    have hy3 : 3 ≤ y := by
      by_contra hlt
      have : y ^ 2 ≤ 4 := by nlinarith
      omega
    have hyodd : y % 2 = 1 := by
      by_contra hne
      have heven : y = 2 * (y / 2) := by omega
      have hsq : y ^ 2 = 4 * (y / 2) ^ 2 := by
        calc y ^ 2 = (2 * (y / 2)) ^ 2 := by rw [← heven]
          _ = 4 * (y / 2) ^ 2 := by ring
      omega
    set k : ℕ := y / 2
    have hy_eq : y = 2 * k + 1 := by omega
    have hk1 : 1 ≤ k := by omega
    refine ⟨k + 1, by omega, ?_⟩
    have hmul : 2 * t = (k + 1) * k := by
      rw [hy_eq] at hy
      nlinarith
    rw [Nat.choose_two_right, Nat.add_sub_cancel, ← hmul]
    exact Nat.mul_div_cancel_left t Nat.zero_lt_two

private lemma choose_eq_of_desc {n k v : ℕ} (h : n.descFactorial k / k.factorial = v) :
    n.choose k = v := by
  rw [Nat.choose_eq_descFactorial_div_factorial, h]

private lemma choose_lt_of_desc {n k v : ℕ} (h : n.descFactorial k / k.factorial < v) :
    n.choose k < v := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact h

private lemma lt_choose_of_desc {n k v : ℕ} (h : v < n.descFactorial k / k.factorial) :
    v < n.choose k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact h

private lemma lt_of_choose_eq_of_central_lt (M : ℕ) {n m t : ℕ}
    (h : n.choose m = t) (h2m : 2 * m ≤ n) (hM : t < (2 * M).choose M) : m < M := by
  by_contra hge
  push Not at hge
  have h1 : (2 * M).choose M ≤ (2 * m).choose M := Nat.choose_le_choose M (by omega)
  have h2 : (2 * m).choose M ≤ (2 * m).choose m := by
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact le_rfl
    · exact (choose_strictMono_right_half hlt le_rfl).le
  have h3 : (2 * m).choose m ≤ n.choose m := Nat.choose_le_choose m h2m
  omega

private lemma ne_of_choose_bracket (a : ℕ) {n m t : ℕ}
    (hlo : a.choose m < t) (hhi : t < (a + 1).choose m) (h : n.choose m = t) : False := by
  rcases le_or_gt n a with hle | hgt
  · have := Nat.choose_le_choose m hle
    omega
  · have := Nat.choose_le_choose m (by omega : a + 1 ≤ n)
    omega

private lemma multiplicity_eq_two_mul_of_leftHalf_eq {t : ℕ} (ht : 2 ≤ t)
    {s : Finset (ℕ × ℕ)} (hleft : leftHalfSet t = (s : Set (ℕ × ℕ)))
    (hstrict : ∀ p ∈ s, 2 * p.2 < p.1) : N t = 2 * s.card := by
  have hnc : ∀ m : ℕ, (2 * m).choose m ≠ t := by
    intro m hm
    have hmem : (2 * m, m) ∈ leftHalfSet t := ⟨hm, le_rfl⟩
    rw [hleft, Finset.mem_coe] at hmem
    have hlt := hstrict (2 * m, m) hmem
    omega
  rw [multiplicity_eq_two_mul_leftHalf_of_no_central t ht hnc, hleft, Set.ncard_coe_finset]

/-- Exact multiplicity `N(3003) = 8`, verified purely in the Lean kernel. -/
theorem multiplicity_3003 : N 3003 = 8 := by
  let s : Finset (ℕ × ℕ) := {(3003, 1), (78, 2), (15, 5), (14, 6)}
  have hleft : leftHalfSet 3003 = (s : Set (ℕ × ℕ)) := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, s, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hch, h2m⟩
      have hm1 : 1 ≤ m := (solution_bounds (by decide : 2 ≤ 3003) hch).1
      have hm7 : m < 7 :=
        lt_of_choose_eq_of_central_lt 7 hch h2m (lt_choose_of_desc (by decide))
      interval_cases m
      · left; exact ⟨by rw [Nat.choose_one_right] at hch; exact hch, rfl⟩
      · right; left
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 78) (by decide)), rfl⟩
      · exact (ne_of_choose_bracket 27
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 17
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · right; right; left
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 15) (by decide)), rfl⟩
      · right; right; right
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 14) (by decide)), rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Nat.choose_one_right 3003, by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
  have hstrict : ∀ p ∈ s, 2 * p.2 < p.1 := by decide
  have hcard : s.card = 4 := by decide
  rw [multiplicity_eq_two_mul_of_leftHalf_eq (by decide : 2 ≤ 3003) hleft hstrict, hcard]

/-- Exact multiplicity `N(120) = 6`, verified purely in the Lean kernel. -/
theorem multiplicity_120 : N 120 = 6 := by
  let s : Finset (ℕ × ℕ) := {(120, 1), (16, 2), (10, 3)}
  have hleft : leftHalfSet 120 = (s : Set (ℕ × ℕ)) := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, s, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hch, h2m⟩
      have hm1 : 1 ≤ m := (solution_bounds (by decide : 2 ≤ 120) hch).1
      have hm5 : m < 5 :=
        lt_of_choose_eq_of_central_lt 5 hch h2m (lt_choose_of_desc (by decide))
      interval_cases m
      · left; exact ⟨by rw [Nat.choose_one_right] at hch; exact hch, rfl⟩
      · right; left
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 16) (by decide)), rfl⟩
      · right; right
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 10) (by decide)), rfl⟩
      · exact (ne_of_choose_bracket 8
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Nat.choose_one_right 120, by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
  have hstrict : ∀ p ∈ s, 2 * p.2 < p.1 := by decide
  have hcard : s.card = 3 := by decide
  rw [multiplicity_eq_two_mul_of_leftHalf_eq (by decide : 2 ≤ 120) hleft hstrict, hcard]

/-- Exact multiplicity `N(210) = 6`, verified purely in the Lean kernel. -/
theorem multiplicity_210 : N 210 = 6 := by
  let s : Finset (ℕ × ℕ) := {(210, 1), (21, 2), (10, 4)}
  have hleft : leftHalfSet 210 = (s : Set (ℕ × ℕ)) := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, s, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hch, h2m⟩
      have hm1 : 1 ≤ m := (solution_bounds (by decide : 2 ≤ 210) hch).1
      have hm5 : m < 5 :=
        lt_of_choose_eq_of_central_lt 5 hch h2m (lt_choose_of_desc (by decide))
      interval_cases m
      · left; exact ⟨by rw [Nat.choose_one_right] at hch; exact hch, rfl⟩
      · right; left
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 21) (by decide)), rfl⟩
      · exact (ne_of_choose_bracket 11
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · right; right
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 10) (by decide)), rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Nat.choose_one_right 210, by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
  have hstrict : ∀ p ∈ s, 2 * p.2 < p.1 := by decide
  have hcard : s.card = 3 := by decide
  rw [multiplicity_eq_two_mul_of_leftHalf_eq (by decide : 2 ≤ 210) hleft hstrict, hcard]

/-- Exact multiplicity `N(1540) = 6`, verified purely in the Lean kernel. -/
theorem multiplicity_1540 : N 1540 = 6 := by
  let s : Finset (ℕ × ℕ) := {(1540, 1), (56, 2), (22, 3)}
  have hleft : leftHalfSet 1540 = (s : Set (ℕ × ℕ)) := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, s, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hch, h2m⟩
      have hm1 : 1 ≤ m := (solution_bounds (by decide : 2 ≤ 1540) hch).1
      have hm7 : m < 7 :=
        lt_of_choose_eq_of_central_lt 7 hch h2m (lt_choose_of_desc (by decide))
      interval_cases m
      · left; exact ⟨by rw [Nat.choose_one_right] at hch; exact hch, rfl⟩
      · right; left
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 56) (by decide)), rfl⟩
      · right; right
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 22) (by decide)), rfl⟩
      · exact (ne_of_choose_bracket 15
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 13
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 12
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Nat.choose_one_right 1540, by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
  have hstrict : ∀ p ∈ s, 2 * p.2 < p.1 := by decide
  have hcard : s.card = 3 := by decide
  rw [multiplicity_eq_two_mul_of_leftHalf_eq (by decide : 2 ≤ 1540) hleft hstrict, hcard]

/-- Exact multiplicity `N(7140) = 6`, verified purely in the Lean kernel. -/
theorem multiplicity_7140 : N 7140 = 6 := by
  let s : Finset (ℕ × ℕ) := {(7140, 1), (120, 2), (36, 3)}
  have hleft : leftHalfSet 7140 = (s : Set (ℕ × ℕ)) := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, s, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hch, h2m⟩
      have hm1 : 1 ≤ m := (solution_bounds (by decide : 2 ≤ 7140) hch).1
      have hm8 : m < 8 :=
        lt_of_choose_eq_of_central_lt 8 hch h2m (lt_choose_of_desc (by decide))
      interval_cases m
      · left; exact ⟨by rw [Nat.choose_one_right] at hch; exact hch, rfl⟩
      · right; left
        exact ⟨choose_eq_imp_left_eq (by decide) hch
          (choose_eq_of_desc (n := 120) (by decide)), rfl⟩
      · right; right
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 36) (by decide)), rfl⟩
      · exact (ne_of_choose_bracket 21
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 17
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 15
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 15
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Nat.choose_one_right 7140, by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
  have hstrict : ∀ p ∈ s, 2 * p.2 < p.1 := by decide
  have hcard : s.card = 3 := by decide
  rw [multiplicity_eq_two_mul_of_leftHalf_eq (by decide : 2 ≤ 7140) hleft hstrict, hcard]

/-- Exact multiplicity `N(11628) = 6`, verified purely in the Lean kernel. -/
theorem multiplicity_11628 : N 11628 = 6 := by
  let s : Finset (ℕ × ℕ) := {(11628, 1), (153, 2), (19, 5)}
  have hleft : leftHalfSet 11628 = (s : Set (ℕ × ℕ)) := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, s, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hch, h2m⟩
      have hm1 : 1 ≤ m := (solution_bounds (by decide : 2 ≤ 11628) hch).1
      have hm8 : m < 8 :=
        lt_of_choose_eq_of_central_lt 8 hch h2m (lt_choose_of_desc (by decide))
      interval_cases m
      · left; exact ⟨by rw [Nat.choose_one_right] at hch; exact hch, rfl⟩
      · right; left
        exact ⟨choose_eq_imp_left_eq (by decide) hch
          (choose_eq_of_desc (n := 153) (by decide)), rfl⟩
      · exact (ne_of_choose_bracket 42
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 24
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · right; right
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 19) (by decide)), rfl⟩
      · exact (ne_of_choose_bracket 16
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 16
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Nat.choose_one_right 11628, by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
  have hstrict : ∀ p ∈ s, 2 * p.2 < p.1 := by decide
  have hcard : s.card = 3 := by decide
  rw [multiplicity_eq_two_mul_of_leftHalf_eq (by decide : 2 ≤ 11628) hleft hstrict, hcard]

/-- Exact multiplicity `N(24310) = 6`, verified purely in the Lean kernel. -/
theorem multiplicity_24310 : N 24310 = 6 := by
  let s : Finset (ℕ × ℕ) := {(24310, 1), (221, 2), (17, 8)}
  have hleft : leftHalfSet 24310 = (s : Set (ℕ × ℕ)) := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, s, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hch, h2m⟩
      have hm1 : 1 ≤ m := (solution_bounds (by decide : 2 ≤ 24310) hch).1
      have hm9 : m < 9 :=
        lt_of_choose_eq_of_central_lt 9 hch h2m (lt_choose_of_desc (by decide))
      interval_cases m
      · left; exact ⟨by rw [Nat.choose_one_right] at hch; exact hch, rfl⟩
      · right; left
        exact ⟨choose_eq_imp_left_eq (by decide) hch
          (choose_eq_of_desc (n := 221) (by decide)), rfl⟩
      · exact (ne_of_choose_bracket 53
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 29
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 21
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 18
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · exact (ne_of_choose_bracket 17
          (choose_lt_of_desc (by decide)) (lt_choose_of_desc (by decide)) hch).elim
      · right; right
        exact ⟨choose_eq_imp_left_eq (by decide) hch (choose_eq_of_desc (n := 17) (by decide)), rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Nat.choose_one_right 24310, by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
      · exact ⟨choose_eq_of_desc (by decide), by decide⟩
  have hstrict : ∀ p ∈ s, 2 * p.2 < p.1 := by decide
  have hcard : s.card = 3 := by decide
  rw [multiplicity_eq_two_mul_of_leftHalf_eq (by decide : 2 ≤ 24310) hleft hstrict, hcard]

/-! ## Section 4: Genus-2 Hyperelliptic Quotient Reductions -/

private lemma int_cast_descFactorial (n k : ℕ) :
    (n.descFactorial k : ℤ) = ∏ i ∈ Finset.range k, ((n : ℤ) - (i : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
    rcases le_or_gt k n with hkn | hnk
    · rw [Nat.cast_sub hkn]
    · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hnk
      rw [← ih, h0, Nat.cast_zero, zero_mul, zero_mul]

private lemma int_cast_factorial_mul_choose (n k : ℕ) :
    (k.factorial : ℤ) * (n.choose k : ℤ) = ∏ i ∈ Finset.range k, ((n : ℤ) - (i : ℤ)) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact int_cast_descFactorial n k

private lemma int_choose_two_sq (n : ℕ) :
    8 * (n.choose 2 : ℤ) + 1 = (2 * (n : ℤ) - 1) ^ 2 := by
  have h := int_cast_factorial_mul_choose n 2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial_succ,
    Nat.factorial_zero] at h
  push_cast at h
  have hring : (2 * (n : ℤ) - 1) ^ 2 =
      4 * ((1 : ℤ) * ((n : ℤ) - 0) * ((n : ℤ) - 1)) + 1 := by ring
  linarith

private lemma int_choose_four_sq (n : ℕ) :
    24 * (n.choose 4 : ℤ) + 1 = ((n : ℤ) ^ 2 - 3 * n + 1) ^ 2 := by
  have h := int_cast_factorial_mul_choose n 4
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial_succ,
    Nat.factorial_zero] at h
  push_cast at h
  have hring : ((n : ℤ) ^ 2 - 3 * n + 1) ^ 2 =
      (1 : ℤ) * ((n : ℤ) - 0) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) + 1 := by ring
  linarith

private lemma int_choose_five_poly (k : ℕ) :
    120 * (k.choose 5 : ℤ) =
      ((k : ℤ) - 2) ^ 5 - 5 * ((k : ℤ) - 2) ^ 3 + 4 * ((k : ℤ) - 2) := by
  have h := int_cast_factorial_mul_choose k 5
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial_succ,
    Nat.factorial_zero] at h
  push_cast at h
  have hring : ((k : ℤ) - 2) ^ 5 - 5 * ((k : ℤ) - 2) ^ 3 + 4 * ((k : ℤ) - 2) =
      (1 : ℤ) * ((k : ℤ) - 0) * ((k : ℤ) - 1) * ((k : ℤ) - 2) * ((k : ℤ) - 3) *
        ((k : ℤ) - 4) := by ring
  linarith

private lemma int_choose_ten_poly (k : ℕ) :
    let v : ℤ := ((k : ℤ) - 4) * ((k : ℤ) - 5)
    3628800 * (k.choose 10 : ℤ) = v * (v - 2) * (v - 6) * (v - 12) * (v - 20) := by
  intro v
  have h := int_cast_factorial_mul_choose k 10
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial_succ,
    Nat.factorial_zero] at h
  push_cast at h
  have hp0 : ((k : ℤ) - 4) * ((k : ℤ) - 5) = v := rfl
  have hp1 : ((k : ℤ) - 3) * ((k : ℤ) - 6) = v - 2 := by simp only [v]; ring
  have hp2 : ((k : ℤ) - 2) * ((k : ℤ) - 7) = v - 6 := by simp only [v]; ring
  have hp3 : ((k : ℤ) - 1) * ((k : ℤ) - 8) = v - 12 := by simp only [v]; ring
  have hp4 : ((k : ℤ) - 0) * ((k : ℤ) - 9) = v - 20 := by simp only [v]; ring
  have hfac :
      (1 : ℤ) * ((k : ℤ) - 0) * ((k : ℤ) - 1) * ((k : ℤ) - 2) * ((k : ℤ) - 3) *
        ((k : ℤ) - 4) * ((k : ℤ) - 5) * ((k : ℤ) - 6) * ((k : ℤ) - 7) *
        ((k : ℤ) - 8) * ((k : ℤ) - 9) =
      (((k : ℤ) - 4) * ((k : ℤ) - 5)) * (((k : ℤ) - 3) * ((k : ℤ) - 6)) *
        (((k : ℤ) - 2) * ((k : ℤ) - 7)) * (((k : ℤ) - 1) * ((k : ℤ) - 8)) *
        (((k : ℤ) - 0) * ((k : ℤ) - 9)) := by ring
  rw [hfac, hp0, hp1, hp2, hp3, hp4] at h
  linarith

/-- Genus-2 hyperelliptic curve reduction for the unsolved pair `(4, 5)`:
any solution `C(n, 4) = C(k, 5)` yields an integral point on the genus-2 curve
`5 Z^2 = x^5 - 5 x^3 + 4 x + 5` with `Z = n^2 - 3n + 1` and `x = k - 2`. -/
theorem genus2_reduction_four_five {n k : ℕ} (h : n.choose 4 = k.choose 5) :
    5 * ((n : ℤ) ^ 2 - 3 * n + 1) ^ 2 =
      ((k : ℤ) - 2) ^ 5 - 5 * ((k : ℤ) - 2) ^ 3 + 4 * ((k : ℤ) - 2) + 5 := by
  have h4 := int_choose_four_sq n
  have h5 := int_choose_five_poly k
  have hcast : (n.choose 4 : ℤ) = (k.choose 5 : ℤ) := congr_arg Nat.cast h
  linarith

/-- Genus-2 hyperelliptic curve reduction for the unsolved pair `(2, 10)`:
any solution `C(n, 2) = C(k, 10)` yields an integral point on the genus-2 curve
`453600 (2n - 1)^2 = v(v - 2)(v - 6)(v - 12)(v - 20) + 453600` with `v = (k - 4)(k - 5)`. -/
theorem genus2_reduction_two_ten {n k : ℕ} (h : n.choose 2 = k.choose 10) :
    let v : ℤ := ((k : ℤ) - 4) * ((k : ℤ) - 5)
    453600 * (2 * (n : ℤ) - 1) ^ 2 =
      v * (v - 2) * (v - 6) * (v - 12) * (v - 20) + 453600 := by
  intro v
  have h2 := int_choose_two_sq n
  have h10 := int_choose_ten_poly k
  have hcast : (n.choose 2 : ℤ) = (k.choose 10 : ℤ) := congr_arg Nat.cast h
  dsimp only at h10
  linarith

/-- Genus-2 hyperelliptic curve reduction for the unsolved pair `(4, 10)`:
any solution `C(n, 4) = C(k, 10)` yields an integral point on the genus-2 curve
`151200 (n^2 - 3n + 1)^2 = v(v - 2)(v - 6)(v - 12)(v - 20) + 151200`
with `v = (k - 4)(k - 5)`. -/
theorem genus2_reduction_four_ten {n k : ℕ} (h : n.choose 4 = k.choose 10) :
    let v : ℤ := ((k : ℤ) - 4) * ((k : ℤ) - 5)
    151200 * ((n : ℤ) ^ 2 - 3 * n + 1) ^ 2 =
      v * (v - 2) * (v - 6) * (v - 12) * (v - 20) + 151200 := by
  intro v
  have h4 := int_choose_four_sq n
  have h10 := int_choose_ten_poly k
  have hcast : (n.choose 4 : ℤ) = (k.choose 10 : ℤ) := congr_arg Nat.cast h
  dsimp only at h10
  linarith

end SingmastersConjecture
