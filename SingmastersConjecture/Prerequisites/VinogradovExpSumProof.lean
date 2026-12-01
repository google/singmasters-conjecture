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

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SingmastersConjecture.Prerequisites.VinogradovMVT
public import SingmastersConjecture.Statements

/-! # Proof of Vinogradov's Exponential Sum Estimate (`VinogradovExpSum`) -/

@[expose] public section
noncomputable section
open Real Finset

namespace SingmastersConjecture.Prerequisites

def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|
lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _
lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x
lemma norm_eChar_sub_one (t : ℝ) : ‖eChar t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hexp : eChar t - 1 =
      ((Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ) + ↑(Real.sin (2 * Real.pi * t)) * Complex.I := by
    unfold eChar
    rw [show 2 * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hsq : ‖eChar t - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hexp, Complex.normSq_add_mul_I,
      show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul', Real.sin_two_mul]
    simp only [mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  nlinarith [norm_nonneg (eChar t - 1), abs_nonneg (Real.sin (Real.pi * t))]
lemma norm_eChar_sub_le (u v : ℝ) : ‖eChar u - eChar v‖ ≤ 2 * Real.pi * |u - v| := by
  rw [show eChar u - eChar v = eChar v * (eChar (u - v) - 1) by
      rw [mul_sub, mul_one, ← eChar_add, add_sub_cancel],
    norm_mul, norm_eChar, one_mul, norm_eChar_sub_one]
  have h := Real.abs_sin_le_abs (x := Real.pi * (u - v))
  rw [abs_mul, abs_of_pos Real.pi_pos] at h; linarith
lemma four_mul_distToInt_le_norm_eChar_sub_one (x : ℝ) :
    4 * distToInt x ≤ ‖eChar x - 1‖ := by
  have hper : eChar x = eChar (x - (round x : ℝ)) := by
    simpa [sub_add_cancel] using eChar_add_int (x - (round x : ℝ)) (round x)
  rw [hper, norm_eChar_sub_one]
  have habs : |Real.sin (Real.pi * (x - (round x : ℝ)))| =
      |Real.sin (Real.pi * distToInt x)| := by
    unfold distToInt
    rcases abs_choice (x - (round x : ℝ)) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, abs_neg]
  have hj := (Real.mul_le_sin (mul_nonneg Real.pi_pos.le (distToInt_nonneg x))
    (by nlinarith [distToInt_le_half x, Real.pi_pos])).trans (le_abs_self _)
  rw [habs]; field_simp [Real.pi_ne_zero] at hj; linarith
lemma norm_sum_eChar_Icc_le_card (H : ℕ) (x : ℝ) :
    ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (x * (h : ℝ))‖ ≤ 2 * (H : ℝ) + 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_eChar, sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : ((H : ℤ) + 1 + (H : ℤ)).toNat ≤ 2 * H + 1)
lemma norm_sum_eChar_Icc_le_inv (H : ℕ) {x : ℝ} (hx : 0 < distToInt x) :
    ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (x * (h : ℝ))‖ ≤ 1 / (2 * distToInt x) := by
  set S : ℂ := ∑ h ∈ Icc (-(H : ℤ)) H, eChar (x * h)
  have hpow (m : ℕ) : eChar x ^ m = eChar (x * m) := by
    unfold eChar; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hgeom : S = eChar (x * (-(H : ℤ) : ℝ)) * ∑ n ∈ range (2 * H + 1), eChar x ^ n := by
    rw [mul_sum]
    refine sum_bij (fun h _ => (h + H).toNat)
      (fun h hh => mem_range.mpr (by have := mem_Icc.mp hh; omega))
      (fun _ hh₁ _ hh₂ h => by have := mem_Icc.mp hh₁; have := mem_Icc.mp hh₂; omega)
      (fun n hn => ⟨n - H, mem_Icc.mpr (by have := mem_range.mp hn; omega),
        by have := mem_range.mp hn; omega⟩) fun h hh => ?_
    rw [hpow, ← eChar_add]; congr 1
    have hn : ((h + H).toNat : ℤ) = h + H := Int.toNat_of_nonneg (by have := mem_Icc.mp hh; omega)
    have hr : ((h + H).toNat : ℝ) = (h : ℝ) + H := by exact_mod_cast hn
    rw [hr]; push_cast; ring
  have htel : ‖(eChar x - 1) * S‖ ≤ 2 := by
    rw [hgeom, mul_left_comm, mul_comm (eChar x - 1), geom_sum_mul, norm_mul, norm_eChar, one_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, norm_eChar, one_pow, norm_one]; norm_num)
  have hmul := (mul_le_mul_of_nonneg_right (four_mul_distToInt_le_norm_eChar_sub_one x)
    (norm_nonneg S)).trans ((norm_mul _ _).symm.trans_le htel)
  rw [le_div_iff₀ (by positivity)]; linarith
lemma harmonic_sum_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext; simp; omega, sum_insert (by simp)]
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm' hm1)
      rw [Real.log_div hm'.ne' hm1.ne', div_sub_one hm1.ne'] at hlog
      have hsub : ((m : ℝ) - ((m : ℝ) + 1)) / ((m : ℝ) + 1) = -(1 / ((m : ℝ) + 1)) := by ring
      push_cast; linarith [ih hm]
private lemma sum_Icc_symm_natAbs (H : ℕ) (g : ℕ → ℝ) :
    ∑ u ∈ Icc (-(H : ℤ)) H, g u.natAbs = g 0 + 2 * ∑ u ∈ Icc 1 H, g u := by
  induction H with
  | zero => simp
  | succ m ih =>
    have h1 : Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Icc (-(m : ℤ)) m)) := by
      ext; simp only [mem_Icc, mem_insert]; omega
    have h2 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext; simp; omega
    rw [h1, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, h2, sum_insert (by simp)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]; ring
private lemma sum_harmonic_step_le {H : ℕ} {t : ℝ} (ht_pos : 0 < t) (ht_half : t ≤ 1 / 2)
    (A : Finset ℕ) (d : ℕ → ℕ) (hd_inj : Set.InjOn d (A : Set ℕ))
    (hd_dist : ∀ u ∈ A, t * (d u : ℝ) ≤ distToInt (t * (u : ℝ))) :
    ∑ u ∈ A, ‖∑ h ∈ Icc (-(H : ℤ)) H, eChar (t * (u : ℝ) * (h : ℝ))‖ ≤
      (2 * (H : ℝ) + 1) + 1 / (2 * t) * (1 + Real.log (1 / t)) := by
  set M_t := ⌊1 / (2 * t)⌋₊
  have hMt : 1 ≤ M_t := Nat.le_floor (by push_cast; rw [le_div_iff₀ (by positivity)]; linarith)
  let F : ℕ → ℝ := fun j => if j = 0 then 2 * (H : ℝ) + 1 else 1 / (2 * t * j)
  have hf_le (u : ℕ) (hu : u ∈ A) :
      ‖∑ h ∈ Icc (-(H : ℤ)) H, eChar (t * (u : ℝ) * (h : ℝ))‖ ≤ F (d u) := by
    dsimp only [F]; split_ifs with hj0
    · exact norm_sum_eChar_Icc_le_card H (t * u)
    · have hj_pos : (0 : ℝ) < d u := by exact_mod_cast Nat.pos_of_ne_zero hj0
      have hd_pos : 0 < distToInt (t * u) := (mul_pos ht_pos hj_pos).trans_le (hd_dist u hu)
      exact (norm_sum_eChar_Icc_le_inv H hd_pos).trans
        ((one_div_le_one_div (by positivity) (by positivity)).mpr (by linarith [hd_dist u hu]))
  have hg_mem (u : ℕ) (hu : u ∈ A) : d u ∈ Icc 0 M_t := mem_Icc.mpr ⟨Nat.zero_le _,
    Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
      (by linarith [(hd_dist u hu).trans (distToInt_le_half _)]))⟩
  calc
    ∑ u ∈ A, ‖∑ h ∈ Icc (-(H : ℤ)) H, eChar (t * (u : ℝ) * (h : ℝ))‖
        ≤ ∑ u ∈ A, F (d u) := sum_le_sum hf_le
    _ = ∑ j ∈ A.image d, F j := (sum_image fun _ h₁ _ h₂ h => hd_inj h₁ h₂ h).symm
    _ ≤ ∑ j ∈ Icc 0 M_t, F j := sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr hg_mem) fun j _ _ => by dsimp only [F]; split_ifs <;> positivity
    _ = (2 * (H : ℝ) + 1) + 1 / (2 * t) * ∑ j ∈ Icc 1 M_t, 1 / (j : ℝ) := by
          rw [show Icc 0 M_t = insert 0 (Icc 1 M_t) by ext; simp; omega, sum_insert (by simp),
            mul_sum]
          simp only [F, ↓reduceIte]; congr 1
          exact sum_congr rfl fun j hj => by rw [if_neg (by have := (mem_Icc.mp hj).1; omega)]; ring
    _ ≤ (2 * (H : ℝ) + 1) + 1 / (2 * t) * (1 + Real.log (1 / t)) := by
          gcongr
          have hle : (M_t : ℝ) ≤ 1 / t := (Nat.floor_le (by positivity)).trans
            (by rw [div_le_div_iff₀ (by positivity) ht_pos]; linarith)
          linarith [harmonic_sum_le hMt, Real.log_le_log (by exact_mod_cast hMt) hle]
lemma sum_norm_sum_eChar_le {H : ℕ} (hH : 1 ≤ H) {θ : ℝ} (hθ0 : 0 < |θ|) (hθ1 : |θ| ≤ 1 / 2) :
    ∑ u ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (θ * (u : ℝ) * (h : ℝ))‖ ≤
      30 * (1 + Real.log (1 / |θ|)) * (|θ| * (H : ℝ) ^ 2 + (H : ℝ) + 1 / |θ|) := by
  set t := |θ|
  set g : ℕ → ℝ := fun u => ‖∑ h ∈ Icc (-(H : ℤ)) H, eChar (t * (u : ℝ) * (h : ℝ))‖
  have hsym (u : ℤ) :
      ‖∑ h ∈ Icc (-(H : ℤ)) H, eChar (θ * (u : ℝ) * (h : ℝ))‖ = g u.natAbs := by
    have habs : |θ * (u : ℝ)| = t * (u.natAbs : ℝ) := by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
    dsimp only [g]; rw [← habs]
    rcases abs_choice (θ * (u : ℝ)) with h | h
    · rw [h]
    · simp_rw [h, neg_mul, eChar_neg, ← star_sum, norm_star]
  simp_rw [hsym, sum_Icc_symm_natAbs]
  set K : ℕ := ⌈t * (H : ℝ)⌉₊
  have hmaps : ∀ u ∈ Icc 1 H, round (t * (u : ℝ)) ∈ Icc (0 : ℤ) K := by
    intro u hu; rcases mem_Icc.mp hu with ⟨hu1, huH⟩
    have hpos : 0 < t * (u : ℝ) := mul_pos hθ0 (by exact_mod_cast hu1)
    have hle : t * (u : ℝ) ≤ K :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast huH) hθ0.le).trans (Nat.le_ceil _)
    have habs := abs_le.mp (abs_sub_round (t * (u : ℝ)))
    refine mem_Icc.mpr ⟨?_, ?_⟩ <;> by_contra! hc
    · have : (round (t * (u : ℝ)) : ℝ) ≤ -1 := by exact_mod_cast (by omega : round (t * u) ≤ -1)
      linarith
    · have : ((K : ℤ) + 1 : ℝ) ≤ round (t * (u : ℝ)) := by
        exact_mod_cast (by omega : (K : ℤ) + 1 ≤ round (t * u))
      push_cast at this; linarith
  have hblock (m : ℤ) (_ : m ∈ Icc (0 : ℤ) K) :
      ∑ u ∈ (Icc 1 H).filter (fun u : ℕ => round (t * (u : ℝ)) = m), g u ≤
        2 * (2 * (H : ℝ) + 1) + 1 / t * (1 + Real.log (1 / t)) := by
    set U := (Icc 1 H).filter fun u : ℕ => round (t * (u : ℝ)) = m
    rw [← sum_filter_add_sum_filter_not U (fun u : ℕ => (m : ℝ) ≤ t * (u : ℝ)) g]
    set Upos := U.filter fun u : ℕ => (m : ℝ) ≤ t * (u : ℝ)
    set Uneg := U.filter fun u : ℕ => ¬(m : ℝ) ≤ t * (u : ℝ)
    have h1_lt : 1 < 1 / t := by rw [lt_div_iff₀ hθ0]; linarith
    have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg h1_lt.le
    have hpos_le : ∑ u ∈ Upos, g u ≤ (2 * (H : ℝ) + 1) + 1 / (2 * t) * (1 + Real.log (1 / t)) := by
      rcases Upos.eq_empty_or_nonempty with he | hne
      · rw [he, sum_empty]; positivity
      · set u₀ := Upos.min' hne
        have hu₀ : (m : ℝ) ≤ t * (u₀ : ℝ) := (mem_filter.mp (min'_mem Upos hne)).2
        refine sum_harmonic_step_le hθ0 hθ1 Upos (· - u₀)
          (fun u₁ h₁ u₂ h₂ h => ?_) (fun u hu => ?_)
        · have := min'_le Upos u₁ h₁; have := min'_le Upos u₂ h₂; dsimp only at h; omega
        · have hmin := min'_le Upos u hu
          have hround := (mem_filter.mp (mem_filter.mp hu).1).2
          have hge := (mem_filter.mp hu).2
          unfold distToInt; rw [hround, abs_of_nonneg (by linarith), Nat.cast_sub hmin]; linarith
    have hneg_le : ∑ u ∈ Uneg, g u ≤ (2 * (H : ℝ) + 1) + 1 / (2 * t) * (1 + Real.log (1 / t)) := by
      rcases Uneg.eq_empty_or_nonempty with he | hne
      · rw [he, sum_empty]; positivity
      · set u₁ := Uneg.max' hne
        have hu₁ : t * (u₁ : ℝ) < (m : ℝ) := not_le.mp (mem_filter.mp (max'_mem Uneg hne)).2
        refine sum_harmonic_step_le hθ0 hθ1 Uneg (u₁ - ·)
          (fun u₁' h₁ u₂' h₂ h => ?_) (fun u hu => ?_)
        · have := le_max' Uneg u₁' h₁; have := le_max' Uneg u₂' h₂; dsimp only at h; omega
        · have hmax := le_max' Uneg u hu
          have hround := (mem_filter.mp (mem_filter.mp hu).1).2
          have hlt := not_le.mp (mem_filter.mp hu).2
          unfold distToInt; rw [hround, abs_of_neg (by linarith), Nat.cast_sub hmax]; linarith
    linarith [show 1 / (2 * t) * (1 + Real.log (1 / t)) + 1 / (2 * t) * (1 + Real.log (1 / t)) =
      1 / t * (1 + Real.log (1 / t)) by ring]
  set L := 1 + Real.log (1 / t)
  have h1_lt : 1 < 1 / t := by rw [lt_div_iff₀ hθ0]; linarith
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg h1_lt.le]
  have hpos_sum : ∑ u ∈ Icc 1 H, g u ≤ (t * H + 2) * (2 * (2 * (H : ℝ) + 1) + 1 / t * L) := by
    rw [← sum_fiberwise_of_maps_to hmaps g]
    refine (sum_le_sum hblock).trans ?_
    rw [sum_const, Int.card_Icc, sub_zero, show ((K : ℤ) + 1).toNat = K + 1 by omega, nsmul_eq_mul]
    have hK : (K : ℝ) < t * H + 1 := Nat.ceil_lt_add_one (by positivity)
    have hfac : 0 ≤ 2 * (2 * (H : ℝ) + 1) + 1 / t * L := by positivity
    push_cast; nlinarith
  have hg0 : g 0 ≤ 2 * (H : ℝ) + 1 := by simpa [g] using norm_sum_eChar_Icc_le_card H 0
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hcancel : t * (H : ℝ) * (1 / t * L) = (H : ℝ) * L := by field_simp [hθ0.ne']
  have hexp : (2 * (H : ℝ) + 1) + 2 * ((t * H + 2) * (2 * (2 * (H : ℝ) + 1) + 1 / t * L)) =
      (8 * (H : ℝ) ^ 2 + 4 * H) * t + (18 * (H : ℝ) + 9 + 2 * H * L) + 4 * (1 / t) * L := by
    linear_combination 2 * hcancel
  have hinv_pos : 0 < 1 / t := by positivity
  have h1 : (8 * (H : ℝ) ^ 2 + 4 * H) * t ≤ 30 * L * (t * (H : ℝ) ^ 2) := by
    have htH2 : 0 ≤ t * (H : ℝ) ^ 2 := by positivity
    have : (8 * (H : ℝ) ^ 2 + 4 * H) * t ≤ 12 * (t * (H : ℝ) ^ 2) := by nlinarith
    nlinarith
  nlinarith
def bilinearWeylSum (V k : ℕ) (β : Fin k → ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 V, ∑ y ∈ Finset.Icc 1 V,
    eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))
def box1 (s V : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) (V : ℤ))
def diffBox (s k V : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun r : Fin k =>
    Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ)
def diffCount1 (s k V : ℕ) (d : Fin k → ℤ) : ℕ :=
  ((box1 s V ×ˢ box1 s V).filter fun p => powTuple k p.1 - powTuple k p.2 = d).card
lemma box1_eq_image_boxSet (s V : ℕ) :
    box1 s V = (boxSet s V).image (fun x i => x i + 1) := by
  ext y; simp only [box1, Fintype.mem_piFinset, mem_Icc, mem_image, mem_boxSet]
  exact ⟨fun hy => ⟨fun i => y i - 1, fun i => by dsimp only; have := hy i; omega, by ext i; ring⟩,
    by rintro ⟨x, hx, rfl⟩ i; dsimp only; have := hx i; omega⟩
lemma diffCount1_le_J (s k V : ℕ) (d : Fin k → ℤ) : diffCount1 s k V d ≤ J s k V :=
  (diffCount_le_JSet (box1 s V) d).trans_eq <| by
    rw [box1_eq_image_boxSet]; exact JSet_image_shift (boxSet s V) 1
lemma powTuple_sub_mem_diffBox {s k V : ℕ} {x y : Fin s → ℤ}
    (hx : x ∈ box1 s V) (hy : y ∈ box1 s V) :
    powTuple k x - powTuple k y ∈ diffBox s k V := by
  have hbd (z : Fin s → ℤ) (hz : z ∈ box1 s V) (r : Fin k) :
      0 ≤ powTuple k z r ∧ powTuple k z r ≤ s * V ^ (r.val + 1) := by
    have hz' := fun i => mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
    refine ⟨sum_nonneg fun i _ => pow_nonneg (by have := hz' i; omega) _, ?_⟩
    exact (sum_le_sum fun i _ => pow_le_pow_left₀ (by have := hz' i; omega) (hz' i).2 _).trans_eq
      (by simp)
  refine Fintype.mem_piFinset.mpr fun r => mem_Icc.mpr ?_
  simp only [Pi.sub_apply]
  exact ⟨by linarith [(hbd x hx r).1, (hbd y hy r).2],
    by linarith [(hbd x hx r).2, (hbd y hy r).1]⟩
lemma sum_diffCount1 (s k V : ℕ) : ∑ d ∈ diffBox s k V, diffCount1 s k V d = V ^ (2 * s) := by
  have hmaps : ∀ p ∈ box1 s V ×ˢ box1 s V, powTuple k p.1 - powTuple k p.2 ∈ diffBox s k V :=
    fun p hp => powTuple_sub_mem_diffBox (mem_product.mp hp).1 (mem_product.mp hp).2
  simp only [diffCount1]
  rw [← card_eq_sum_card_fiberwise hmaps, card_product, box1, Fintype.card_piFinset]
  have hIcc : (Icc (1 : ℤ) V).card = V := by rw [Int.card_Icc]; omega
  simp [hIcc, ← pow_add, two_mul]
private lemma eChar_sum {ι : Type*} (T : Finset ι) (g : ι → ℝ) :
    eChar (∑ i ∈ T, g i) = ∏ i ∈ T, eChar (g i) := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ ih => rw [sum_cons, prod_cons, eChar_add, ih]
lemma norm_weyl_pow_two_mul (s k V : ℕ) (γ : Fin k → ℝ) :
    ((‖∑ y ∈ Finset.Icc 1 V, eChar (∑ r : Fin k, γ r * (y : ℝ) ^ (r.val + 1))‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ d ∈ diffBox s k V, (diffCount1 s k V d : ℂ) *
        eChar (∑ r : Fin k, γ r * (d r : ℝ)) := by
  set Z : ℂ := ∑ y ∈ Icc 1 V, eChar (∑ r : Fin k, γ r * (y : ℝ) ^ (r.val + 1))
  have hZs : Z ^ s = ∑ y ∈ box1 s V, eChar (∑ r : Fin k, γ r * (powTuple k y r : ℝ)) := by
    have hZ_int : Z = ∑ y ∈ Icc (1 : ℤ) V, eChar (∑ r : Fin k, γ r * (y : ℝ) ^ (r.val + 1)) :=
      sum_bij (fun y _ => (y : ℤ))
        (fun y hy => mem_Icc.mpr (by have := mem_Icc.mp hy; omega))
        (fun _ _ _ _ h => Int.ofNat.inj h)
        (fun y hy => ⟨y.toNat, mem_Icc.mpr (by have := mem_Icc.mp hy; omega),
          by have := mem_Icc.mp hy; omega⟩) (fun _ _ => by simp)
    rw [show Z ^ s = ∏ _i : Fin s, Z by simp, hZ_int, Finset.prod_univ_sum, ← box1]
    refine sum_congr rfl fun y _ => ?_
    rw [← eChar_sum]; congr 1
    simp_rw [powTuple, Int.cast_sum, Int.cast_pow, mul_sum]
    exact sum_comm
  have hmaps : ∀ p ∈ box1 s V ×ˢ box1 s V, powTuple k p.1 - powTuple k p.2 ∈ diffBox s k V :=
    fun p hp => powTuple_sub_mem_diffBox (mem_product.mp hp).1 (mem_product.mp hp).2
  rw [show ((‖Z‖ ^ (2 * s) : ℝ) : ℂ) = Z ^ s * starRingEnd ℂ (Z ^ s) by
      rw [Complex.mul_conj', norm_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm s 2],
    hZs, map_sum, sum_mul_sum, ← sum_product',
    ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun d _ => ?_
  have hconst : ∀ p ∈ (box1 s V ×ˢ box1 s V).filter (fun p => powTuple k p.1 - powTuple k p.2 = d),
      eChar (∑ r : Fin k, γ r * (powTuple k p.1 r : ℝ)) *
        starRingEnd ℂ (eChar (∑ r : Fin k, γ r * (powTuple k p.2 r : ℝ))) =
      eChar (∑ r : Fin k, γ r * (d r : ℝ)) := by
    intro p hp
    rw [← Complex.star_def, ← eChar_neg, ← eChar_add, ← sum_neg_distrib, ← sum_add_distrib]
    congr 1; refine sum_congr rfl fun r _ => ?_
    have hr := congr_fun (mem_filter.mp hp).2 r
    simp only [Pi.sub_apply] at hr; rw [← hr]; push_cast; ring
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, diffCount1]
private lemma sum_pow_two_mul_weyl_le {ι : Type*} (s k V : ℕ) (T : Finset ι)
    (γ : ι → Fin k → ℝ) :
    ∑ z ∈ T, ‖∑ y ∈ Icc 1 V, eChar (∑ r : Fin k, γ z r * (y : ℝ) ^ (r.val + 1))‖ ^ (2 * s) ≤
      ∑ u ∈ diffBox s k V, (diffCount1 s k V u : ℝ) *
        ‖∑ z ∈ T, eChar (∑ r : Fin k, γ z r * (u r : ℝ))‖ := by
  have hnn : 0 ≤ ∑ z ∈ T,
      ‖∑ y ∈ Icc 1 V, eChar (∑ r : Fin k, γ z r * (y : ℝ) ^ (r.val + 1))‖ ^ (2 * s) :=
    sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, Complex.ofReal_sum]
  simp_rw [norm_weyl_pow_two_mul s k V, sum_comm (s := T), ← mul_sum]
  exact (norm_sum_le _ _).trans_eq <|
    sum_congr rfl fun u _ => by rw [norm_mul, Complex.norm_natCast]
lemma bilinear_weyl_double_holder {V k s : ℕ} (hV : 1 ≤ V) (hs : 1 ≤ s) (β : Fin k → ℝ) :
    ‖bilinearWeylSum V k β‖ ^ (4 * s ^ 2) ≤
      (V : ℝ) ^ (8 * s ^ 2 - 4 * s) * (J s k V : ℝ) ^ 2 *
        ∏ r : Fin k,
          ∑ u ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
            ‖∑ h ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              eChar (β r * (u : ℝ) * (h : ℝ))‖ := by
  set A : (Fin k → ℤ) → ℝ := fun h =>
    ‖∑ x ∈ Icc 1 V, eChar (∑ r : Fin k, β r * (h r : ℝ) * (x : ℝ) ^ (r.val + 1))‖
  have hstep1 : ‖bilinearWeylSum V k β‖ ^ (2 * s) ≤
      (V : ℝ) ^ (2 * s - 1) * ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) * A h := by
    have hholder : ‖bilinearWeylSum V k β‖ ^ (2 * s) ≤ (V : ℝ) ^ (2 * s - 1) *
        ∑ x ∈ Icc 1 V, ‖∑ y ∈ Icc 1 V,
          eChar (∑ r : Fin k, (β r * (x : ℝ) ^ (r.val + 1)) *
            (y : ℝ) ^ (r.val + 1))‖ ^ (2 * s) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
      refine (pow_sum_le_card_mul_sum_pow _ _ (fun _ _ => norm_nonneg _) (by omega)).trans_eq ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]; congr 1; refine sum_congr rfl fun x _ => ?_
      congr 2; refine sum_congr rfl fun y _ => by congr 1; refine sum_congr rfl fun r _ => by ring
    refine hholder.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (sum_pow_two_mul_weyl_le s k V (Icc 1 V)
      (fun x r => β r * (x : ℝ) ^ (r.val + 1))).trans_eq (sum_congr rfl fun h _ => ?_)
    dsimp only [A]; congr 2; refine sum_congr rfl fun x _ => by
      congr 1; refine sum_congr rfl fun r _ => by ring
  have hstep2 : (∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) * A h) ^ (2 * s) ≤
      ((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (J s k V : ℝ) * ∑ h ∈ diffBox s k V, A h ^ (2 * s) := by
    refine (pow_sum_mul_le_sum_pow_mul_sum_pow (diffBox s k V) _ A
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => norm_nonneg _) (by omega)).trans ?_
    rw [show ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) = (V : ℝ) ^ (2 * s) by
      exact_mod_cast sum_diffCount1 s k V, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]; gcongr with h; exact_mod_cast diffCount1_le_J s k V h
  have hstep3 : ∑ h ∈ diffBox s k V, A h ^ (2 * s) ≤ (J s k V : ℝ) *
      ∏ r : Fin k, ∑ u ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
        ‖∑ h ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
          eChar (β r * (u : ℝ) * (h : ℝ))‖ := by
    refine (sum_pow_two_mul_weyl_le s k V (diffBox s k V)
      (fun h r => β r * (h r : ℝ))).trans ?_
    have hfac (u : Fin k → ℤ) :
        ‖∑ h ∈ diffBox s k V, eChar (∑ r : Fin k, β r * (h r : ℝ) * (u r : ℝ))‖ =
          ∏ r : Fin k, ‖∑ hr ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
            eChar (β r * (u r : ℝ) * (hr : ℝ))‖ := by
      rw [← norm_prod]; congr 1
      simp_rw [eChar_sum]
      rw [Finset.prod_univ_sum, ← diffBox]
      exact sum_congr rfl fun h _ => prod_congr rfl fun r _ => by congr 1; ring
    simp_rw [hfac]
    rw [Finset.prod_univ_sum, ← diffBox, mul_sum]
    gcongr with u; exact_mod_cast diffCount1_le_J s k V u
  have hexp_V : ((V : ℝ) ^ (2 * s - 1)) ^ (2 * s) * ((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) =
      (V : ℝ) ^ (8 * s ^ 2 - 4 * s) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
    zify [(by omega : 1 ≤ 2 * s), (by nlinarith : 4 * s ≤ 8 * s ^ 2)]; ring
  calc
    ‖bilinearWeylSum V k β‖ ^ (4 * s ^ 2)
        = (‖bilinearWeylSum V k β‖ ^ (2 * s)) ^ (2 * s) := by rw [← pow_mul]; ring_nf
    _ ≤ ((V : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) * A h) ^ (2 * s) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hstep1 _
    _ ≤ ((V : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (J s k V : ℝ) *
            ((J s k V : ℝ) * ∏ r : Fin k,
              ∑ u ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                ‖∑ h ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  eChar (β r * (u : ℝ) * (h : ℝ))‖)) := by
          gcongr; exact hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity))
    _ = (V : ℝ) ^ (8 * s ^ 2 - 4 * s) * (J s k V : ℝ) ^ 2 *
          ∏ r : Fin k, ∑ u ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
            ‖∑ h ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              eChar (β r * (u : ℝ) * (h : ℝ))‖ := by rw [← hexp_V]; ring
lemma two_mul_sum_Icc_sub {A B : ℕ} (hAB : A ≤ B) (c : ℝ) :
    2 * ∑ r ∈ Finset.Icc A B, ((r : ℝ) - c) =
      ((B : ℝ) + 1 / 2 - c) ^ 2 - ((A : ℝ) - 1 / 2 - c) ^ 2 := by
  induction B with
  | zero =>
    obtain rfl : A = 0 := by omega
    simp; ring
  | succ b ih =>
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp; ring
    · rw [show Icc A (b + 1) = insert (b + 1) (Icc A b) by ext; simp; omega,
        sum_insert (by simp), mul_add, ih (Nat.lt_succ_iff.mp hlt)]
      push_cast; ring
def phiSaving (L : ℝ) (r : ℕ) : ℝ :=
  min ((r : ℝ) - (101 : ℝ) / 100 * L) ((99 : ℝ) / 100 * L - (r : ℝ) / 2)
lemma phiSaving_le_quarter (L : ℝ) (hL : 0 ≤ L) (r : ℕ) : phiSaving L r ≤ (r : ℝ) / 4 := by
  unfold phiSaving; rw [min_le_iff]
  by_cases h : (3 : ℝ) / 4 * (r : ℝ) ≤ (101 : ℝ) / 100 * L
  · left; linarith
  · right; linarith
lemma sum_phiSaving_ge {L : ℝ} (hL : 4 ≤ L) :
    (14 : ℝ) / 100 * L ^ 2 ≤
      ∑ r ∈ Finset.Icc ⌈(102 : ℝ) / 100 * L⌉₊ ⌊(196 : ℝ) / 100 * L⌋₊, phiSaving L r := by
  set r₁ := ⌈(102 : ℝ) / 100 * L⌉₊
  set r_mid := ⌊(4 : ℝ) / 3 * L⌋₊
  set r₂ := ⌊(196 : ℝ) / 100 * L⌋₊
  have hr₁_ge : (102 : ℝ) / 100 * L ≤ (r₁ : ℝ) := Nat.le_ceil _
  have hr₁_lt : (r₁ : ℝ) < (102 : ℝ) / 100 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hrm_le : (r_mid : ℝ) ≤ (4 : ℝ) / 3 * L := Nat.floor_le (by linarith)
  have hrm_gt : (4 : ℝ) / 3 * L - 1 < (r_mid : ℝ) := by
    linarith [Nat.lt_floor_add_one ((4 : ℝ) / 3 * L)]
  have hr₂_le : (r₂ : ℝ) ≤ (196 : ℝ) / 100 * L := Nat.floor_le (by linarith)
  have hr₂_gt : (196 : ℝ) / 100 * L - 1 < (r₂ : ℝ) := by
    have : (196 : ℝ) / 100 * L < (r₂ : ℝ) + 1 := Nat.lt_floor_add_one _; linarith
  have hr₁_le_rm : r₁ ≤ r_mid := Nat.le_floor (by linarith)
  have hrm1_le_r₂ : r_mid + 1 ≤ r₂ := Nat.le_floor (by push_cast; linarith)
  rw [show Icc r₁ r₂ = Icc r₁ r_mid ∪ Icc (r_mid + 1) r₂ by
      ext; simp only [mem_Icc, mem_union]; omega,
    sum_union (disjoint_left.mpr fun _ h1 h2 => by
      have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega)]
  have hleft_eq : ∑ r ∈ Icc r₁ r_mid, phiSaving L r =
      ∑ r ∈ Icc r₁ r_mid, ((r : ℝ) - (101 : ℝ) / 100 * L) :=
    sum_congr rfl fun r hr => min_eq_left <| by
      have : (r : ℝ) ≤ (4 : ℝ) / 3 * L :=
        (by exact_mod_cast (mem_Icc.mp hr).2 : (r : ℝ) ≤ r_mid).trans hrm_le
      linarith
  have hright_eq : ∑ r ∈ Icc (r_mid + 1) r₂, phiSaving L r =
      (1 / 2) * ∑ r ∈ Icc (r_mid + 1) r₂, ((198 : ℝ) / 100 * L - (r : ℝ)) := by
    rw [mul_sum]; refine sum_congr rfl fun r hr => ?_
    have : ((r_mid + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
    unfold phiSaving; rw [min_eq_right (by push_cast at this; linarith)]; ring
  rw [hleft_eq, hright_eq]
  have hL_id := two_mul_sum_Icc_sub hr₁_le_rm ((101 : ℝ) / 100 * L)
  have hR_id : 2 * ∑ r ∈ Icc (r_mid + 1) r₂, ((198 : ℝ) / 100 * L - (r : ℝ)) =
      ((198 : ℝ) / 100 * L - ((r_mid : ℝ) + 1 / 2)) ^ 2 -
        ((198 : ℝ) / 100 * L - (r₂ : ℝ) - 1 / 2) ^ 2 := by
    have h := two_mul_sum_Icc_sub hrm1_le_r₂ ((198 : ℝ) / 100 * L)
    rw [show ∑ r ∈ Icc (r_mid + 1) r₂, ((198 : ℝ) / 100 * L - (r : ℝ)) =
        -∑ r ∈ Icc (r_mid + 1) r₂, ((r : ℝ) - (198 : ℝ) / 100 * L) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring]
    push_cast at h; linarith
  set M : ℝ := (r_mid : ℝ) + 1 / 2
  have hquad : (1 / 2) * (M - (101 : ℝ) / 100 * L) ^ 2 + (1 / 4) * ((198 : ℝ) / 100 * L - M) ^ 2 =
      (3 / 4) * (M - (4 : ℝ) / 3 * L) ^ 2 + (1 / 6) * ((97 : ℝ) / 100 * L) ^ 2 := by ring
  have hsq1 : ((r₁ : ℝ) - 1 / 2 - (101 : ℝ) / 100 * L) ^ 2 ≤ ((135 : ℝ) / 1000 * L) ^ 2 := by
    nlinarith [show -((135 : ℝ) / 1000 * L) ≤ (r₁ : ℝ) - 1 / 2 - (101 : ℝ) / 100 * L by linarith,
      show (r₁ : ℝ) - 1 / 2 - (101 : ℝ) / 100 * L ≤ (135 : ℝ) / 1000 * L by linarith]
  have hsq2 : ((198 : ℝ) / 100 * L - (r₂ : ℝ) - 1 / 2) ^ 2 ≤ ((145 : ℝ) / 1000 * L) ^ 2 := by
    nlinarith [show -((145 : ℝ) / 1000 * L) ≤ (198 : ℝ) / 100 * L - (r₂ : ℝ) - 1 / 2 by linarith,
      show (198 : ℝ) / 100 * L - (r₂ : ℝ) - 1 / 2 ≤ (145 : ℝ) / 1000 * L by linarith]
  nlinarith [sq_nonneg (M - (4 : ℝ) / 3 * L)]
lemma exp_neg_four_le : Real.exp (-4) ≤ 1 / 54 := by
  have he : (2718 : ℝ) / 1000 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 : (54 : ℝ) ≤ Real.exp 4 := by
    have hpow : ((2718 : ℝ) / 1000) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) he.le 4
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
lemma sum_fin_succ_eq (k : ℕ) :
    2 * ∑ r : Fin k, (r.val + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add, Fin.val_last]
    simp only [Fin.val_castSucc]; rw [ih]; ring
private lemma bilinear_weyl_good_beta_bounds {X F α L β_r : ℝ} {m : ℕ}
    (hX_pos : 0 < X) (hF_pos : 0 < F) (hα : 1 ≤ α) (hL_ge4 : 4 ≤ L) (hlogX_ge32 : 32 ≤ Real.log X)
    (hlogF_eq : Real.log F = L * Real.log X)
    (hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2))
    (hm_ge : (102 : ℝ) / 100 * L ≤ (m : ℝ)) (hm_le : (m : ℝ) ≤ (196 : ℝ) / 100 * L)
    (hβ_lo : α ^ (-(m ^ 3 : ℤ)) * F / (2 * X) ^ m ≤ |β_r|)
    (hβ_hi : |β_r| ≤ α ^ (m ^ 3 : ℕ) * F / X ^ m) :
    0 < |β_r| ∧ |β_r| ≤ X ^ ((101 : ℝ) / 100 * L - (m : ℝ)) ∧
      (2 : ℝ) ^ (-(m : ℤ)) * X ^ ((99 : ℝ) / 100 * L - (m : ℝ)) ≤ |β_r| ∧
      |β_r| ≤ 1 / 2 ∧ 1 / |β_r| ≤ (2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) ∧
      1 + Real.log (1 / |β_r|) ≤ 3 * Real.log F := by
  have hm3 : (m : ℝ) ^ 3 ≤ 10 * L ^ 3 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 3
    rw [mul_pow] at h1
    nlinarith [show ((196 : ℝ) / 100) ^ 3 ≤ 10 by norm_num, (by positivity : 0 ≤ L ^ 3)]
  have hα_m3 : (m : ℝ) ^ 3 * Real.log α ≤ (1 : ℝ) / 100 * L * Real.log X :=
    (mul_le_mul hm3 hlogα_lt.le (Real.log_nonneg hα) (by positivity)).trans_eq (by field_simp; ring)
  have hα_pow_le : α ^ (m ^ 3 : ℕ) ≤ X ^ ((1 : ℝ) / 100 * L) := by
    rw [← Real.exp_log (pow_pos (by linarith) _), Real.log_pow, Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hα_zpow_ge : X ^ (-((1 : ℝ) / 100 * L)) ≤ α ^ (-(m ^ 3 : ℤ)) := by
    rw [zpow_neg, ← Int.natCast_pow, zpow_natCast, Real.rpow_neg hX_pos.le]
    exact inv_anti₀ (by positivity) hα_pow_le
  have hF_eq : F = X ^ L := by
    rw [Real.rpow_def_of_pos hX_pos, mul_comm, ← hlogF_eq, Real.exp_log hF_pos]
  have hβ_pos : 0 < |β_r| :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < α ^ (-(m ^ 3 : ℤ)) * F / (2 * X) ^ m) hβ_lo
  have hβ_ub : |β_r| ≤ X ^ ((101 : ℝ) / 100 * L - (m : ℝ)) := by
    refine hβ_hi.trans ?_
    rw [hF_eq, ← Real.rpow_natCast X m]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα_pow_le (by positivity))
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]; congr 1; ring
  have hβ_lb : (2 : ℝ) ^ (-(m : ℤ)) * X ^ ((99 : ℝ) / 100 * L - (m : ℝ)) ≤ |β_r| := by
    refine (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hα_zpow_ge hF_pos.le) (by positivity))).trans hβ_lo
    rw [hF_eq, ← Real.rpow_add hX_pos, zpow_neg, zpow_natCast, mul_pow,
      ← Real.rpow_natCast X m, Real.rpow_sub hX_pos]
    field_simp; congr 2; ring
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hβ_half : |β_r| ≤ 1 / 2 := by
    refine hβ_ub.trans ?_
    rw [Real.rpow_def_of_pos hX_pos, show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hinv_β : 1 / |β_r| ≤ (2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) := by
    rw [div_le_iff₀ hβ_pos]
    have hmul := mul_le_mul_of_nonneg_left hβ_lb
      (by positivity : 0 ≤ (2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L))
    have hcancel : (2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) *
        ((2 : ℝ) ^ (-(m : ℤ)) * X ^ ((99 : ℝ) / 100 * L - (m : ℝ))) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, mul_inv_cancel₀ (by positivity),
        ← Real.rpow_add hX_pos, one_mul, sub_add_sub_cancel, sub_self, Real.rpow_zero]
    linarith
  have hlog_inv_β : 1 + Real.log (1 / |β_r|) ≤ 3 * Real.log F := by
    have hlog_le := (Real.log_le_log (by positivity) hinv_β).trans_eq <| by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hX_pos]
    rw [hlogF_eq]; nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  exact ⟨hβ_pos, hβ_ub, hβ_lb, hβ_half, hinv_β, hlog_inv_β⟩
private lemma bilinear_weyl_good_coord_bound {X F α L β_r : ℝ} {V s m : ℕ}
    (hX : 2 ≤ X) (hX_pos : 0 < X) (hF_pos : 0 < F) (hα : 1 ≤ α)
    (hL_ge4 : 4 ≤ L) (hlogX_ge32 : 32 ≤ Real.log X)
    (hlogF_eq : Real.log F = L * Real.log X)
    (hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2))
    (hV_ge1 : 1 ≤ V) (hV_ge : (1 / 2) * X ^ ((1 : ℝ) / 4) ≤ (V : ℝ)) (hs_ge1 : 1 ≤ s)
    (hm_ge : (102 : ℝ) / 100 * L ≤ (m : ℝ)) (hm_le : (m : ℝ) ≤ (196 : ℝ) / 100 * L)
    (hβ_lo : α ^ (-(m ^ 3 : ℤ)) * F / (2 * X) ^ m ≤ |β_r|)
    (hβ_hi : |β_r| ≤ α ^ (m ^ 3 : ℕ) * F / X ^ m) :
    ∑ u ∈ Finset.Icc (-(s * V ^ m : ℤ)) (s * V ^ m : ℤ),
      ‖∑ h ∈ Finset.Icc (-(s * V ^ m : ℤ)) (s * V ^ m : ℤ),
        eChar (β_r * (u : ℝ) * (h : ℝ))‖ ≤
      270 * Real.log F * (s : ℝ) ^ 2 * (8 : ℝ) ^ m *
        (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by
  obtain ⟨hβ_pos, hβ_ub, _, hβ_half, hinv_β, hlog_inv_β⟩ :=
    bilinear_weyl_good_beta_bounds hX_pos hF_pos hα hL_ge4 hlogX_ge32 hlogF_eq hlogα_lt
      hm_ge hm_le hβ_lo hβ_hi
  have hV_pos : (0 : ℝ) < V := by exact_mod_cast hV_ge1
  set H : ℕ := s * V ^ m
  have hH_ge1 : 1 ≤ H := Nat.mul_pos hs_ge1 (pow_pos hV_ge1 m)
  have h1d := sum_norm_sum_eChar_le hH_ge1 hβ_pos hβ_half
  have hV_inv : (1 : ℝ) / (V : ℝ) ^ m ≤ (2 : ℝ) ^ m * X ^ (-(m : ℝ) / 4) := by
    have hVm : (2 : ℝ) ^ (-(m : ℤ)) * X ^ ((m : ℝ) / 4) ≤ (V : ℝ) ^ m :=
      (le_of_eq (by
        rw [mul_pow, zpow_neg, zpow_natCast, one_div, inv_pow,
          ← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) m, ← Real.rpow_mul hX_pos.le]
        congr 2; ring)).trans (pow_le_pow_left₀ (by positivity) hV_ge m)
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hVm
      (by positivity : 0 ≤ (2 : ℝ) ^ m * X ^ (-(m : ℝ) / 4))
    have hcancel : (2 : ℝ) ^ m * X ^ (-(m : ℝ) / 4) *
        ((2 : ℝ) ^ (-(m : ℤ)) * X ^ ((m : ℝ) / 4)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, mul_inv_cancel₀ (by positivity),
        ← Real.rpow_add hX_pos, one_mul]; ring_nf; exact Real.rpow_zero X
    linarith
  have hV2_inv : (1 : ℝ) / (V : ℝ) ^ (2 * m) ≤ (4 : ℝ) ^ m * X ^ (-(m : ℝ) / 2) := by
    have hsq := pow_le_pow_left₀ (by positivity) hV_inv 2
    rw [div_pow, one_pow, ← pow_mul, mul_comm m 2, mul_pow, ← pow_mul,
      ← Real.rpow_natCast (X ^ (-(m : ℝ) / 4)) 2, ← Real.rpow_mul hX_pos.le,
      show (2 : ℝ) ^ (m * 2) = (4 : ℝ) ^ m by rw [mul_comm, pow_mul]; norm_num,
      show -(m : ℝ) / 4 * (2 : ℕ) = -(m : ℝ) / 2 by push_cast; ring] at hsq
    exact hsq
  have hX_ge1 : 1 ≤ X := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs_ge1
  set T : ℝ := (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m)
  have hterm1 : |β_r| * (H : ℝ) ^ 2 ≤ T := by
    have hH2 : (H : ℝ) ^ 2 = (s : ℝ) ^ 2 * (V : ℝ) ^ (2 * m) := by
      dsimp only [H]; push_cast; rw [mul_pow, ← pow_mul, mul_comm m 2]
    have hphi1 : (101 : ℝ) / 100 * L - (m : ℝ) ≤ -phiSaving L m := by
      have h : phiSaving L m ≤ (m : ℝ) - (101 : ℝ) / 100 * L := min_le_left _ _; linarith
    calc |β_r| * (H : ℝ) ^ 2
        ≤ X ^ (-phiSaving L m) * (H : ℝ) ^ 2 := by
          gcongr; exact hβ_ub.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 hphi1)
      _ = (s : ℝ) ^ 2 * 1 * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by rw [hH2]; ring
      _ ≤ T := by dsimp only [T]; gcongr; exact one_le_pow₀ (by norm_num)
  have hterm2 : (H : ℝ) ≤ T := by
    have hphi2 : -(m : ℝ) / 4 ≤ -phiSaving L m := by
      linarith [phiSaving_le_quarter L (by linarith) m]
    have hs_le : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
    have h2_8 : (2 : ℝ) ^ m ≤ (8 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    dsimp only [T]
    calc (H : ℝ) = (s : ℝ) * (V : ℝ) ^ (2 * m) * (1 / (V : ℝ) ^ m) := by
          dsimp only [H]; push_cast; rw [two_mul, pow_add]; field_simp [hV_pos.ne']
      _ ≤ (s : ℝ) ^ 2 * (V : ℝ) ^ (2 * m) * ((2 : ℝ) ^ m * X ^ (-(m : ℝ) / 4)) := by gcongr
      _ ≤ (s : ℝ) ^ 2 * (V : ℝ) ^ (2 * m) * ((8 : ℝ) ^ m * X ^ (-phiSaving L m)) := by gcongr
      _ = (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by ring
  have hterm3 : 1 / |β_r| ≤ T := by
    have hphi3 : (m : ℝ) / 2 - (99 : ℝ) / 100 * L ≤ -phiSaving L m := by
      have h : phiSaving L m ≤ (99 : ℝ) / 100 * L - (m : ℝ) / 2 := min_le_right _ _; linarith
    rw [show 1 / |β_r| = 1 * (V : ℝ) ^ (2 * m) * ((1 / |β_r|) * (1 / (V : ℝ) ^ (2 * m))) by
      field_simp [hV_pos.ne', hβ_pos.ne']]
    dsimp only [T]
    calc 1 * (V : ℝ) ^ (2 * m) * ((1 / |β_r|) * (1 / (V : ℝ) ^ (2 * m)))
        ≤ (s : ℝ) ^ 2 * (V : ℝ) ^ (2 * m) *
            (((2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L)) *
              ((4 : ℝ) ^ m * X ^ (-(m : ℝ) / 2))) := by
          gcongr; exact one_le_pow₀ hs1
      _ = (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) *
            X ^ ((m : ℝ) / 2 - (99 : ℝ) / 100 * L) := by
          rw [show ((2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L)) *
              ((4 : ℝ) ^ m * X ^ (-(m : ℝ) / 2)) =
            ((2 : ℝ) ^ m * (4 : ℝ) ^ m) *
              (X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) * X ^ (-(m : ℝ) / 2)) by ring,
            ← mul_pow, show (2 : ℝ) * 4 = 8 by norm_num, ← Real.rpow_add hX_pos]
          ring_nf
      _ ≤ (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by gcongr
  have hlogF_pos : 0 < Real.log F := by rw [hlogF_eq]; nlinarith
  exact h1d.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hlog_inv_β (by norm_num))
    (by linarith : |β_r| * (H : ℝ) ^ 2 + (H : ℝ) + 1 / |β_r| ≤ 3 * T)
    (by positivity) (by positivity)).trans_eq (by dsimp only [T]; ring)
private lemma bilinear_weyl_prod_E_bound {X F α L : ℝ} {k V s : ℕ}
    (hX : 2 ≤ X) (hX_pos : 0 < X) (hF_pos : 0 < F) (hα : 1 ≤ α)
    (hL_ge4 : 4 ≤ L) (hlogX_ge32 : 32 ≤ Real.log X)
    (hlogF_eq : Real.log F = L * Real.log X) (hlogF_ge128 : 128 ≤ Real.log F)
    (hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2))
    (hk_ge_L : (22 : ℝ) / 10 * L ≤ (k : ℝ))
    (hV_ge1 : 1 ≤ V) (hV_ge : (1 / 2) * X ^ ((1 : ℝ) / 4) ≤ (V : ℝ)) (hs_ge1 : 1 ≤ s)
    (β : Fin k → ℝ)
    (hβ : ∀ r : Fin k,
      α ^ (-((r.val + 1) ^ 3 : ℤ)) * F / (2 * X) ^ (r.val + 1) ≤ |β r| ∧
      |β r| ≤ α ^ ((r.val + 1) ^ 3 : ℕ) * F / X ^ (r.val + 1)) :
    ∏ r : Fin k,
        ∑ u ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
          ‖∑ h ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
            eChar (β r * (u : ℝ) * (h : ℝ))‖ ≤
      (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
        (V : ℝ) ^ (k * (k + 1)) * X ^ (-((14 : ℝ) / 100 * L ^ 2)) := by
  set r₁ := ⌈(102 : ℝ) / 100 * L⌉₊
  set r₂ := ⌊(196 : ℝ) / 100 * L⌋₊
  set E : Fin k → ℝ := fun r =>
    ∑ u ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
      ‖∑ h ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
        eChar (β r * (u : ℝ) * (h : ℝ))‖
  have hE_triv (r : Fin k) :
      E r ≤ 270 * Real.log F * (s : ℝ) ^ 2 * (8 : ℝ) ^ (r.val + 1) *
        (V : ℝ) ^ (2 * (r.val + 1)) := by
    set H : ℕ := s * V ^ (r.val + 1)
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast Nat.mul_pos hs_ge1 (pow_pos hV_ge1 _)
    have htriv : E r ≤ (2 * (H : ℝ) + 1) ^ 2 := by
      refine (sum_le_sum (s := Icc (-(H : ℤ)) H)
        fun u _ => norm_sum_eChar_Icc_le_card H (β r * (u : ℝ))).trans_eq ?_
      rw [sum_const, Int.card_Icc, show (H : ℤ) + 1 - -(H : ℤ) = ↑(2 * H + 1) by omega,
        Int.toNat_natCast, nsmul_eq_mul]; push_cast; ring
    have hHsq : (3 * (H : ℝ)) ^ 2 = 9 * ((s : ℝ) ^ 2 * (V : ℝ) ^ (2 * (r.val + 1))) := by
      dsimp only [H]; push_cast; rw [mul_pow, mul_pow, ← pow_mul, mul_comm (r.val + 1) 2]; ring
    have h8_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ (r.val + 1) := one_le_pow₀ (by norm_num)
    refine htriv.trans ((pow_le_pow_left₀ (by positivity)
      (by linarith : 2 * (H : ℝ) + 1 ≤ 3 * H) 2).trans ?_)
    rw [hHsq]
    exact (mul_le_mul_of_nonneg_right
      (by nlinarith : (9 : ℝ) ≤ 270 * Real.log F * (8 : ℝ) ^ (r.val + 1))
      (by positivity)).trans_eq (by ring)
  let sav : Fin k → ℝ := fun r => if r.val + 1 ∈ Icc r₁ r₂ then phiSaving L (r.val + 1) else 0
  have hE_all (r : Fin k) : E r ≤ 270 * Real.log F * (s : ℝ) ^ 2 * (8 : ℝ) ^ (r.val + 1) *
      (V : ℝ) ^ (2 * (r.val + 1)) * X ^ (-sav r) := by
    dsimp only [sav]; split_ifs with hr
    · exact bilinear_weyl_good_coord_bound hX hX_pos hF_pos hα hL_ge4 hlogX_ge32 hlogF_eq
        hlogα_lt hV_ge1 hV_ge hs_ge1
        ((Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hr).1))
        ((by exact_mod_cast (mem_Icc.mp hr).2 : ((r.val + 1 : ℕ) : ℝ) ≤ r₂).trans
          (Nat.floor_le (by linarith)))
        (hβ r).1 (hβ r).2
    · rw [neg_zero, Real.rpow_zero, mul_one]; exact hE_triv r
  have hsum_r : ∑ r : Fin k, (r.val + 1) = k * (k + 1) / 2 := by
    have := sum_fin_succ_eq k; omega
  have hsum_2r : ∑ r : Fin k, 2 * (r.val + 1) = k * (k + 1) := by
    rw [← mul_sum]; exact sum_fin_succ_eq k
  have hsum_sav : (14 : ℝ) / 100 * L ^ 2 ≤ ∑ r : Fin k, sav r := by
    have hsub : Icc r₁ r₂ ⊆ Icc 1 k := fun m hm => by
      rcases mem_Icc.mp hm with ⟨hm1, hm2⟩
      have h1 : (1 : ℝ) ≤ m := le_trans (by linarith)
        (le_trans (Nat.le_ceil ((102 : ℝ) / 100 * L)) (by exact_mod_cast hm1))
      have h2 : (m : ℝ) ≤ k := le_trans (le_trans (by exact_mod_cast hm2)
        (Nat.floor_le (by linarith))) (by linarith)
      exact mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [show ∑ r : Fin k, sav r = ∑ m ∈ Icc r₁ r₂, phiSaving L m by
      dsimp only [sav]; rw [← sum_filter]
      refine sum_bij (fun r _ => r.val + 1) (fun _ hr => (mem_filter.mp hr).2)
        (fun _ _ _ _ h => Fin.ext (by omega)) (fun m hm => ?_) (fun _ _ => rfl)
      have hmk := mem_Icc.mp (hsub hm)
      exact ⟨⟨m - 1, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, by simpa [show m - 1 + 1 = m by omega] using hm⟩,
        by dsimp only; omega⟩]
    exact sum_phiSaving_ge hL_ge4
  refine (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    fun r _ => hE_all r).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, prod_pow_eq_pow_sum, hsum_r, prod_pow_eq_pow_sum, hsum_2r,
    ← Real.rpow_sum_of_pos hX_pos, sum_neg_distrib]
  gcongr; linarith
private lemma bilinear_weyl_log_prefactor_le {X F L W : ℝ} {k l s : ℕ}
    (hX_pos : 0 < X) (hlogF_pos : 0 < Real.log F)
    (hL_ge4 : 4 ≤ L) (hW : 2 ≤ W)
    (hlogF_eq : Real.log F = L * Real.log X) (hlogX_eq : Real.log X = W * L ^ 2)
    (hk_ge_L : (22 : ℝ) / 10 * L ≤ (k : ℝ)) (hk_le_L : (k : ℝ) ≤ (245 : ℝ) / 100 * L)
    (hk_ge9 : 9 ≤ k) (hl_def : l = 4 * k) (hs_def : s = 5 * k ^ 2) :
    ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
      (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
      X ^ (-((109 : ℝ) / 1000 * L ^ 2)) ≤
      Real.exp ((4 * (s : ℝ) ^ 2) * (10 - (2 : ℝ) ^ (-18 : ℤ) * W)) := by
  have hk_ge2 : 2 ≤ k := by omega
  have hs_ge1 : 1 ≤ s := by rw [hs_def]; nlinarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge9
  have hs_pos' : (0 : ℝ) < s := by exact_mod_cast hs_ge1
  have hB_pos : 0 < vmvConst s k := lt_of_lt_of_le zero_lt_one (vmvConst_ge_one hk_ge2 hs_ge1)
  set P : ℝ := ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
    (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
    X ^ (-((109 : ℝ) / 1000 * L ^ 2))
  rw [← Real.exp_log (by dsimp only [P]; positivity : 0 < P)]
  apply Real.exp_le_exp.mpr
  have hlog_eq : Real.log P =
      2 * ((l : ℝ) * Real.log (vmvConst s k) + (k : ℝ) ^ 3 * Real.log (k : ℝ)) +
      (k : ℝ) * (Real.log 270 + Real.log (Real.log F) + 2 * Real.log (s : ℝ)) +
      ((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log 8 - (109 : ℝ) / 1000 * L ^ 2 * Real.log X := by
    dsimp only [P]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_rpow hX_pos]
    push_cast; ring
  rw [hlog_eq]
  have hlog_le (x : ℝ) (hx : 0 < x) : Real.log x ≤ x :=
    (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hlog8 : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have hlog128 : Real.log 128 ≤ 7 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; push_cast; linarith
  have hlog270 : Real.log 270 ≤ 9 := (Real.log_le_log (by norm_num)
    (by norm_num : (270 : ℝ) ≤ 2 ^ 9)).trans (by rw [Real.log_pow]; push_cast; linarith)
  have hk2_ge : 9 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk3_ge : 9 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hk4_ge : 9 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have hs_r : (s : ℝ) = 5 * (k : ℝ) ^ 2 := by rw [hs_def]; push_cast; ring
  have hlog_s : Real.log (s : ℝ) ≤ 3 + 2 * (k : ℝ) := by
    rw [hs_r, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog5 : Real.log 5 ≤ 3 := (Real.log_le_log (by norm_num)
      (by norm_num : (5 : ℝ) ≤ 2 ^ 3)).trans (by rw [Real.log_pow]; push_cast; linarith)
    push_cast; linarith [hlog_le k hk_pos]
  have hlog_B : Real.log (vmvConst s k) ≤
      2 + 2 * (s : ℝ) * (7 + (k : ℝ)) + 2 * (k : ℝ) * (3 + 2 * (k : ℝ)) := by
    unfold vmvConst
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_mul (by norm_num) hk_pos.ne', Real.log_pow]
    push_cast; nlinarith [hlog_le k hk_pos]
  have hterm_B : 2 * ((l : ℝ) * Real.log (vmvConst s k) + (k : ℝ) ^ 3 * Real.log (k : ℝ)) ≤
      400 * (k : ℝ) ^ 4 := by
    have hl_r : (l : ℝ) = 4 * (k : ℝ) := by rw [hl_def]; push_cast; ring
    rw [hs_r] at hlog_B
    have h1 := mul_le_mul_of_nonneg_left hlog_B (by positivity : 0 ≤ 4 * (k : ℝ))
    have h2 := mul_le_mul_of_nonneg_left (hlog_le k hk_pos) (by positivity : 0 ≤ (k : ℝ) ^ 3)
    rw [hl_r]; linarith [show 4 * (k : ℝ) *
        (2 + 2 * (5 * (k : ℝ) ^ 2) * (7 + (k : ℝ)) + 2 * (k : ℝ) * (3 + 2 * (k : ℝ))) =
      40 * (k : ℝ) ^ 4 + 296 * (k : ℝ) ^ 3 + 24 * (k : ℝ) ^ 2 + 8 * (k : ℝ) by ring,
      show (k : ℝ) ^ 3 * (k : ℝ) = (k : ℝ) ^ 4 by ring]
  have hterm_8 : ((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log 8 ≤ 10 * (k : ℝ) ^ 4 := by
    have hdiv : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.div_le_self (k * (k + 1)) 2
    have h1 := mul_le_mul hdiv hlog8 (Real.log_nonneg (by norm_num)) (by positivity)
    linarith [show (k : ℝ) * ((k : ℝ) + 1) * 3 = 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) by ring]
  have hterm_270 : (k : ℝ) * (Real.log 270 + Real.log (Real.log F) + 2 * Real.log (s : ℝ)) ≤
      100 * (k : ℝ) ^ 4 + (k : ℝ) * W := by
    have hlogF_le : (k : ℝ) * Real.log (Real.log F) ≤ 3 * (k : ℝ) ^ 2 + (k : ℝ) * W := by
      rw [show Real.log F = L ^ 3 * W by rw [hlogF_eq, hlogX_eq]; ring,
        Real.log_mul (by positivity) (by linarith), Real.log_pow]
      have hlogL := (hlog_le L (by linarith)).trans (by linarith : L ≤ (k : ℝ))
      have hlogW := hlog_le W (by linarith)
      push_cast; linarith [mul_le_mul_of_nonneg_left (by linarith : 3 * Real.log L + Real.log W ≤
        3 * (k : ℝ) + W) hk_pos.le]
    linarith [mul_le_mul_of_nonneg_left hlog270 hk_pos.le,
      mul_le_mul_of_nonneg_left hlog_s hk_pos.le]
  have h4s2 : 4 * (s : ℝ) ^ 2 = 100 * (k : ℝ) ^ 4 := by rw [hs_def]; push_cast; ring
  have h4s2_le_L4 : 4 * (s : ℝ) ^ 2 ≤ 3604 * L ^ 4 := by
    rw [h4s2]
    have hk4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_L 4
    rw [mul_pow] at hk4
    have hnum : 100 * ((245 : ℝ) / 100) ^ 4 ≤ 3604 := by norm_num
    have hL4 : 0 ≤ L ^ 4 := by positivity
    nlinarith only [hk4, hnum, hL4]
  have hkW_le : (k : ℝ) * W ≤ (1 : ℝ) / 72900 * (4 * (s : ℝ) ^ 2) * W := by
    rw [h4s2]
    have hk3 : 729 ≤ (k : ℝ) ^ 3 := by nlinarith only [hk9, hk2_ge, hk3_ge]
    have hk_le_4 : (k : ℝ) ≤ (1 : ℝ) / 72900 * (100 * (k : ℝ) ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_left hk3 hk_pos.le
      have hpow : (k : ℝ) * (k : ℝ) ^ 3 = (k : ℝ) ^ 4 := by ring
      linarith only [hmul, hpow]
    have hmul := mul_le_mul_of_nonneg_right hk_le_4 (by linarith only [hW] : 0 ≤ W)
    linarith only [hmul]
  have hsaving : ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * (4 * (s : ℝ) ^ 2) * W ≤
      (109 : ℝ) / 1000 * L ^ 2 * Real.log X := by
    have hcoeff : ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * 3604 ≤ (109 : ℝ) / 1000 := by norm_num
    have hL4 : 0 ≤ L ^ 4 := by positivity
    rw [hlogX_eq,
      show (109 : ℝ) / 1000 * L ^ 2 * (W * L ^ 2) = (109 : ℝ) / 1000 * L ^ 4 * W by ring]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h4s2_le_L4 (by positivity)).trans
      (by nlinarith only [hcoeff, hL4])) (by linarith only [hW])
  rw [h4s2] at hkW_le hsaving ⊢
  have hdist1 : ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * (100 * (k : ℝ) ^ 4) * W =
      (1 : ℝ) / 72900 * (100 * (k : ℝ) ^ 4) * W +
        100 * (k : ℝ) ^ 4 * ((2 : ℝ) ^ (-18 : ℤ) * W) := by ring
  have hdist2 : 100 * (k : ℝ) ^ 4 * (10 - (2 : ℝ) ^ (-18 : ℤ) * W) =
      1000 * (k : ℝ) ^ 4 - 100 * (k : ℝ) ^ 4 * ((2 : ℝ) ^ (-18 : ℤ) * W) := by ring
  have hk4_nn : 0 ≤ (k : ℝ) ^ 4 := by positivity
  linarith only [hterm_B, hterm_8, hterm_270, hkW_le, hsaving, hdist1, hdist2, hk4_nn]
lemma bilinear_weyl_sum_bound {X F α : ℝ}
    (hX : 2 ≤ X) (hF : X ^ (4 : ℕ) ≤ F) (hα : 1 ≤ α)
    (hW : 2 ≤ (Real.log X) ^ 3 / (Real.log F) ^ 2)
    (hα_small : Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 < (10 : ℝ) ^ (-3 : ℤ))
    (β : Fin ⌈(22 : ℝ) / 10 * (Real.log F / Real.log X)⌉₊ → ℝ)
    (hβ : ∀ r : Fin ⌈(22 : ℝ) / 10 * (Real.log F / Real.log X)⌉₊,
      α ^ (-((r.val + 1) ^ 3 : ℤ)) * F / (2 * X) ^ (r.val + 1) ≤ |β r| ∧
      |β r| ≤ α ^ ((r.val + 1) ^ 3 : ℕ) * F / X ^ (r.val + 1)) :
    let k := ⌈(22 : ℝ) / 10 * (Real.log F / Real.log X)⌉₊
    let V := ⌊X ^ ((1 : ℝ) / 4)⌋₊
    ‖bilinearWeylSum V k β‖ ≤
      Real.exp 10 * (V : ℝ) ^ 2 *
        Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * ((Real.log X) ^ 3 / (Real.log F) ^ 2)) := by
  intro k V
  have hX_pos : 0 < X := by linarith only [hX]
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX])
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF
  let L : ℝ := Real.log F / Real.log X
  let W : ℝ := (Real.log X) ^ 3 / (Real.log F) ^ 2
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlogX_pos]
    have hlogF := Real.log_le_log (by positivity) hF
    rw [Real.log_pow] at hlogF; push_cast at hlogF; linarith only [hlogF]
  have hlogF_eq : Real.log F = L * Real.log X := by dsimp only [L]; field_simp [hlogX_pos.ne']
  have hlogF_pos : 0 < Real.log F := by rw [hlogF_eq]; positivity
  have hlogX_eq : Real.log X = W * L ^ 2 := by
    dsimp only [W, L]; field_simp [hlogX_pos.ne', hlogF_pos.ne']
  have hlogX_ge32 : 32 ≤ Real.log X := by rw [hlogX_eq]; nlinarith only [hW, hL_ge4]
  have hlogF_ge128 : 128 ≤ Real.log F := by rw [hlogF_eq]; nlinarith only [hL_ge4, hlogX_ge32]
  have hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2) := by
    rw [show (10 : ℝ) ^ (-3 : ℤ) = 1 / 1000 by norm_num,
      show Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 =
        Real.log α / (Real.log X / L ^ 2) by rw [hlogF_eq]; field_simp [hlogX_pos.ne'],
      div_lt_iff₀ (by positivity)] at hα_small
    linarith only [hα_small]
  have hk_ge_L : (22 : ℝ) / 10 * L ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_L : (k : ℝ) < (22 : ℝ) / 10 * L + 1 :=
    Nat.ceil_lt_add_one (by linarith only [hL_ge4])
  have hk_le_L : (k : ℝ) ≤ (245 : ℝ) / 100 * L := by linarith only [hk_lt_L, hL_ge4]
  have hk_ge9 : 9 ≤ k := by
    have h8 : (8 : ℝ) < (k : ℝ) := by linarith only [hk_ge_L, hL_ge4]
    have : 8 < k := by exact_mod_cast h8
    omega
  have hk_ge2 : 2 ≤ k := by omega
  have hV_ge2 : 2 ≤ V := Nat.le_floor <| by
    push_cast; rw [Real.rpow_def_of_pos hX_pos]
    have hexp := Real.add_one_le_exp (Real.log X * (1 / 4))
    linarith only [hlogX_ge32, hexp]
  have hV_ge1 : 1 ≤ V := by omega
  have hV_pos : (0 : ℝ) < V := by exact_mod_cast hV_ge1
  have hV_le : (V : ℝ) ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hV_ge : (1 / 2) * X ^ ((1 : ℝ) / 4) ≤ (V : ℝ) := by
    have h2V : (2 : ℝ) ≤ V := by exact_mod_cast hV_ge2
    have hlt : X ^ ((1 : ℝ) / 4) < (V : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hlt, h2V]
  set l : ℕ := 4 * k
  set s : ℕ := 5 * k ^ 2
  have hs_eq : k * l + k ^ 2 = s := by dsimp only [l, s]; ring
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; nlinarith only [hk_ge2]
  have hprod_E := bilinear_weyl_prod_E_bound hX hX_pos hF_pos hα hL_ge4 hlogX_ge32
    hlogF_eq hlogF_ge128 hlogα_lt hk_ge_L hV_ge1 hV_ge hs_ge1 β hβ
  have hmvt := vinogradov_mvt k l s V hk_ge2 hs_eq.le hV_ge1
  have hdh := bilinear_weyl_double_holder hV_ge1 hs_ge1 β
  have hV_delta : (V : ℝ) ^ (8 * s ^ 2 - 4 * s) * ((V : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) ^ 2 *
      (V : ℝ) ^ (k * (k + 1)) =
      (V : ℝ) ^ (8 * s ^ 2) * (V : ℝ) ^ (((k * (k + 1) : ℝ)) * (1 - 1 / (k : ℝ)) ^ l) := by
    rw [← Real.rpow_natCast (V : ℝ) (8 * s ^ 2 - 4 * s),
      ← Real.rpow_natCast ((V : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) 2, ← Real.rpow_mul hV_pos.le,
      ← Real.rpow_natCast (V : ℝ) (k * (k + 1)), ← Real.rpow_natCast (V : ℝ) (8 * s ^ 2),
      ← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos]
    congr 1; rw [Nat.cast_sub (by nlinarith only [hs_ge1] : 4 * s ≤ 8 * s ^ 2)]
    unfold vmvDelta; push_cast; ring
  have hV_tail_le : (V : ℝ) ^ (((k * (k + 1) : ℝ)) * (1 - 1 / (k : ℝ)) ^ l) ≤
      X ^ ((31 : ℝ) / 1000 * L ^ 2) := by
    have h1_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
    have hpow_le : (1 - 1 / (k : ℝ)) ^ l ≤ 1 / 54 := by
      have h1_sub : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
        have h := Real.add_one_le_exp (-(1 / (k : ℝ))); linarith only [h]
      refine (pow_le_pow_left₀ h1_nn h1_sub l).trans ?_
      rw [← Real.exp_nat_mul, show (l : ℝ) * -(1 / (k : ℝ)) = -4 by
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        dsimp only [l]; push_cast; field_simp [hk_ne]]
      exact exp_neg_four_le
    have hkk_le : (k : ℝ) * ((k : ℝ) + 1) ≤ (667 : ℝ) / 100 * L ^ 2 := by
      have hk9 : (9 : ℝ) ≤ k := by exact_mod_cast hk_ge9
      have h1 : (k : ℝ) * ((k : ℝ) + 1) ≤ (10 : ℝ) / 9 * (k : ℝ) ^ 2 := by nlinarith only [hk9]
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_L 2
      have h3 : (10 : ℝ) / 9 * ((245 : ℝ) / 100) ^ 2 ≤ (667 : ℝ) / 100 := by norm_num
      have hL2 : 0 ≤ L ^ 2 := by positivity
      rw [mul_pow] at h2; nlinarith only [h1, h2, h3, hL2]
    have hexp_le : (1 / 4) * ((k : ℝ) * ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ l) ≤
        (31 : ℝ) / 1000 * L ^ 2 := by
      have h1 := mul_le_mul hkk_le hpow_le (pow_nonneg h1_nn l) (by positivity)
      have hL2 : 0 ≤ L ^ 2 := by positivity
      linarith only [h1, hL2]
    exact (Real.rpow_le_rpow hV_pos.le hV_le
      (mul_nonneg (by positivity) (pow_nonneg h1_nn l))).trans
      ((Real.rpow_mul hX_pos.le _ _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hX]) hexp_le))
  have hP_le_exp := bilinear_weyl_log_prefactor_le (W := W) (k := k) (l := l) (s := s)
    hX_pos hlogF_pos hL_ge4 hW hlogF_eq hlogX_eq hk_ge_L hk_le_L hk_ge9 rfl rfl
  let C_pre : ℝ := ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
    (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2)
  have hC_nn : 0 ≤ C_pre := mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)
  have h4s2 : ‖bilinearWeylSum V k β‖ ^ (4 * s ^ 2) ≤
      (Real.exp 10 * (V : ℝ) ^ 2 * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) ^ (4 * s ^ 2) := by
    have hJ2 : (J s k V : ℝ) ^ 2 ≤ ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
        ((V : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmvt 2
    rw [show (Real.exp 10 * (V : ℝ) ^ 2 * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) ^ (4 * s ^ 2) =
        (V : ℝ) ^ (8 * s ^ 2) * Real.exp ((4 * (s : ℝ) ^ 2) * (10 - (2 : ℝ) ^ (-18 : ℤ) * W)) by
      rw [mul_pow, mul_pow, ← pow_mul, show 2 * (4 * s ^ 2) = 8 * s ^ 2 by ring,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_right_comm _ ((V : ℝ) ^ (8 * s ^ 2)),
        ← Real.exp_add, mul_comm _ ((V : ℝ) ^ (8 * s ^ 2))]
      congr 2; push_cast; ring]
    have hprod_nn : 0 ≤ ∏ r : Fin k,
        ∑ u ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
          ‖∑ h ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
            eChar (β r * (u : ℝ) * (h : ℝ))‖ :=
      prod_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    calc ‖bilinearWeylSum V k β‖ ^ (4 * s ^ 2)
        ≤ (V : ℝ) ^ (8 * s ^ 2 - 4 * s) * (J s k V : ℝ) ^ 2 *
            ∏ r : Fin k,
              ∑ u ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                ‖∑ h ∈ Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  eChar (β r * (u : ℝ) * (h : ℝ))‖ := hdh
      _ ≤ (V : ℝ) ^ (8 * s ^ 2 - 4 * s) *
            (((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
              ((V : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) ^ 2) *
            ((270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
              (V : ℝ) ^ (k * (k + 1)) * X ^ (-((14 : ℝ) / 100 * L ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ2 (pow_nonneg hV_pos.le _)) hprod_E hprod_nn
            (mul_nonneg (pow_nonneg hV_pos.le _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      _ = (V : ℝ) ^ (8 * s ^ 2) * (V : ℝ) ^ (((k * (k + 1) : ℝ)) * (1 - 1 / (k : ℝ)) ^ l) *
            (C_pre * X ^ (-((14 : ℝ) / 100 * L ^ 2))) := by
          dsimp only [C_pre]; rw [← hV_delta]; ring
      _ ≤ (V : ℝ) ^ (8 * s ^ 2) * X ^ ((31 : ℝ) / 1000 * L ^ 2) *
            (C_pre * X ^ (-((14 : ℝ) / 100 * L ^ 2))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_tail_le (pow_nonneg hV_pos.le _))
            (mul_nonneg hC_nn (Real.rpow_nonneg hX_pos.le _))
      _ = (V : ℝ) ^ (8 * s ^ 2) * (C_pre * X ^ (-((109 : ℝ) / 1000 * L ^ 2))) := by
          rw [show (V : ℝ) ^ (8 * s ^ 2) * X ^ ((31 : ℝ) / 1000 * L ^ 2) *
              (C_pre * X ^ (-((14 : ℝ) / 100 * L ^ 2))) =
            (V : ℝ) ^ (8 * s ^ 2) *
              (C_pre * (X ^ ((31 : ℝ) / 1000 * L ^ 2) * X ^ (-((14 : ℝ) / 100 * L ^ 2)))) by ring,
            ← Real.rpow_add hX_pos]
          congr 3; ring
      _ ≤ (V : ℝ) ^ (8 * s ^ 2) *
            Real.exp ((4 * (s : ℝ) ^ 2) * (10 - (2 : ℝ) ^ (-18 : ℤ) * W)) :=
          mul_le_mul_of_nonneg_left hP_le_exp (pow_nonneg hV_pos.le _)
  exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) h4s2
lemma taylor_eChar_approx {X F α a b : ℝ} {f : ℝ → ℝ}
    (hX : 2 ≤ X) (hF : X ^ (4 : ℕ) ≤ F) (hα : 1 ≤ α)
    (hXa : X ≤ a)
    (hα_small : Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 < (10 : ℝ) ^ (-3 : ℤ))
    {k : ℕ} (hk_def : k = ⌈(22 : ℝ) / 10 * (Real.log F / Real.log X)⌉₊)
    (hderiv : ∀ r : ℕ, 1 ≤ r → r ≤ 10 * ⌈Real.log F / Real.log X⌉₊ + 1 →
      ∀ t ∈ Set.Icc a b,
        α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
        (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F)
    (hf : ContDiffOn ℝ (10 * ⌈Real.log F / Real.log X⌉₊ + 1) f (Set.Icc a b))
    {n q : ℕ} (hn_gt : a < (n : ℝ)) (hnq_lt : ((n + q : ℕ) : ℝ) < b)
    (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ X ^ ((1 : ℝ) / 2)) :
    ‖eChar (f ((n + q : ℕ) : ℝ)) -
        eChar (f (n : ℝ)) *
          eChar (∑ r : Fin k,
            (iteratedDeriv (r.val + 1) f (n : ℝ) / ((r.val + 1).factorial : ℝ)) *
              (q : ℝ) ^ (r.val + 1))‖ ≤
      2 * Real.pi * X ^ (-(1 : ℝ) / 2) := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF
  set L : ℝ := Real.log F / Real.log X
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlogX_pos]
    have hlogF := Real.log_le_log (by positivity) hF
    rw [Real.log_pow] at hlogF; push_cast at hlogF; linarith
  have hlogF_eq : Real.log F = L * Real.log X := by dsimp only [L]; field_simp [hlogX_pos.ne']
  have hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2) := by
    rw [show (10 : ℝ) ^ (-3 : ℤ) = 1 / 1000 by norm_num,
      show Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 =
        Real.log α / (Real.log X / L ^ 2) by rw [hlogF_eq]; field_simp [hlogX_pos.ne'],
      div_lt_iff₀ (by positivity)] at hα_small
    linarith
  have hk_ge : (22 : ℝ) / 10 * L ≤ (k : ℝ) := hk_def ▸ Nat.le_ceil _
  have hk_lt : (k : ℝ) < (22 : ℝ) / 10 * L + 1 := hk_def ▸ Nat.ceil_lt_add_one (by linarith)
  have hk_le_R : k + 1 ≤ 10 * ⌈L⌉₊ + 1 := by
    have : (k : ℝ) ≤ (10 * ⌈L⌉₊ : ℕ) := by push_cast; linarith [Nat.le_ceil L]
    have : k ≤ 10 * ⌈L⌉₊ := by exact_mod_cast this
    omega
  have hlt_nq : (n : ℝ) < ((n + q : ℕ) : ℝ) := by
    push_cast; linarith [(by exact_mod_cast hq1 : (1 : ℝ) ≤ q)]
  have huIcc_sub : Set.uIcc (n : ℝ) ((n + q : ℕ) : ℝ) ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le hlt_nq.le]; exact fun _ ht => ⟨hn_gt.le.trans ht.1, ht.2.trans hnq_lt.le⟩
  have hf_k1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc a b) :=
    (by simpa using hf : ContDiffOn ℝ ((10 * ⌈L⌉₊ + 1 : ℕ) : WithTop ℕ∞) f _).of_le
      (by exact_mod_cast hk_le_R)
  obtain ⟨ξ, hξ_uIoo, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := k)
    hlt_nq.ne (hf_k1.mono huIcc_sub)
  have hf_at : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (n : ℝ) :=
    hf_k1.contDiffAt (Icc_mem_nhds hn_gt (hlt_nq.trans hnq_lt))
  have htaylor_eq :
      taylorWithinEval f k (Set.uIcc (n : ℝ) ((n + q : ℕ) : ℝ)) (n : ℝ) ((n + q : ℕ) : ℝ) =
        f (n : ℝ) + ∑ r : Fin k,
          (iteratedDeriv (r.val + 1) f (n : ℝ) / ((r.val + 1).factorial : ℝ)) *
            (q : ℝ) ^ (r.val + 1) := by
    have hterm : ∀ j ∈ range (k + 1),
        (((j.factorial : ℝ)⁻¹ * (((n + q : ℕ) : ℝ) - (n : ℝ)) ^ j) •
          iteratedDerivWithin j f (Set.uIcc (n : ℝ) ((n + q : ℕ) : ℝ)) (n : ℝ)) =
        (iteratedDeriv j f (n : ℝ) / (j.factorial : ℝ)) * (q : ℝ) ^ j := fun j hj => by
      have hjk : j ≤ k + 1 := by have := mem_range.mp hj; omega
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hlt_nq.ne)
          (hf_at.of_le (by exact_mod_cast hjk)) Set.left_mem_uIcc,
        smul_eq_mul, show ((n + q : ℕ) : ℝ) - (n : ℝ) = (q : ℝ) by push_cast; ring]
      ring
    rw [taylor_within_apply, sum_congr rfl hterm, sum_range_succ']
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [add_comm]; congr 1
    exact (Fin.sum_univ_eq_sum_range (fun j =>
      iteratedDeriv (j + 1) f (n : ℝ) / ((j + 1).factorial : ℝ) * (q : ℝ) ^ (j + 1)) k).symm
  have hξ_Icc : ξ ∈ Set.Icc a b := by
    rw [Set.uIoo_of_le hlt_nq.le] at hξ_uIoo
    exact ⟨hn_gt.le.trans hξ_uIoo.1.le, hξ_uIoo.2.le.trans hnq_lt.le⟩
  have hξ_ge_X : X ≤ ξ := hXa.trans hξ_Icc.1
  have hderiv_k1 := (hderiv (k + 1) (Nat.succ_pos k) hk_le_R ξ hξ_Icc).2
  have hrem_abs : |f ((n + q : ℕ) : ℝ) -
      (f (n : ℝ) + ∑ r : Fin k,
        (iteratedDeriv (r.val + 1) f (n : ℝ) / ((r.val + 1).factorial : ℝ)) *
          (q : ℝ) ^ (r.val + 1))| ≤ X ^ (-(1 : ℝ) / 2) := by
    rw [← htaylor_eq, hrem, show ((n + q : ℕ) : ℝ) - (n : ℝ) = (q : ℝ) by push_cast; ring,
      abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (k + 1))]
    have hfk1 : |iteratedDeriv (k + 1) f ξ| / ((k + 1).factorial : ℝ) ≤
        α ^ ((k + 1) ^ 3 : ℕ) * F / X ^ (k + 1) := by
      have hξ_pos : 0 < ξ := hX_pos.trans_le hξ_ge_X
      have hfact_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      refine (show |iteratedDeriv (k + 1) f ξ| / ((k + 1).factorial : ℝ) ≤
          α ^ ((k + 1) ^ 3 : ℕ) * F / ξ ^ (k + 1) by
        rw [div_le_div_iff₀ hfact_pos (pow_pos hξ_pos _)]
        have := mul_le_mul_of_nonneg_right hderiv_k1 hfact_pos.le
        rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hfact_pos.ne', mul_comm (ξ ^ _)] at this
        ).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hX_pos.le hξ_ge_X _))
    have hq_pow : (q : ℝ) ^ (k + 1) ≤ X ^ (((k + 1 : ℕ) : ℝ) / 2) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le _).trans_eq <| by
        rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 2)) (k + 1), ← Real.rpow_mul hX_pos.le]; ring_nf
    have hα_k1 : α ^ ((k + 1) ^ 3 : ℕ) ≤ X ^ ((2 : ℝ) / 100 * L) := by
      have hk1_3 : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 20 * L ^ 3 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) ≤ (27 : ℝ) / 10 * L) 3
        rw [mul_pow] at h1
        nlinarith [show ((27 : ℝ) / 10) ^ 3 ≤ 20 by norm_num, (by positivity : 0 ≤ L ^ 3)]
      rw [← Real.exp_log (pow_pos (by linarith) _), Real.log_pow, Real.rpow_def_of_pos hX_pos]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul hk1_3 hlogα_lt.le (Real.log_nonneg hα) (by positivity)
      push_cast at hmul ⊢
      linarith [show (20 * L ^ 3) * ((1 : ℝ) / 1000 * (Real.log X / L ^ 2)) =
        Real.log X * ((2 : ℝ) / 100 * L) by field_simp; ring]
    have hF_eq : F = X ^ L := by
      rw [Real.rpow_def_of_pos hX_pos, mul_comm, ← hlogF_eq, Real.exp_log hF_pos]
    calc |iteratedDeriv (k + 1) f ξ| * (q : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)
        = (|iteratedDeriv (k + 1) f ξ| / ((k + 1).factorial : ℝ)) * (q : ℝ) ^ (k + 1) := by ring
      _ ≤ (α ^ ((k + 1) ^ 3 : ℕ) * F / X ^ (k + 1)) * X ^ (((k + 1 : ℕ) : ℝ) / 2) := by gcongr
      _ ≤ (X ^ ((2 : ℝ) / 100 * L) * X ^ L / X ^ ((k + 1 : ℕ) : ℝ)) *
            X ^ (((k + 1 : ℕ) : ℝ) / 2) := by rw [hF_eq, Real.rpow_natCast]; gcongr
      _ = X ^ ((2 : ℝ) / 100 * L + L - ((k + 1 : ℕ) : ℝ) / 2) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos]; ring_nf
      _ ≤ X ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  rw [← eChar_add]
  exact (norm_eChar_sub_le _ _).trans (mul_le_mul_of_nonneg_left hrem_abs (by positivity))
private lemma vinogradov_exp_sum_long_interval {X F α a b : ℝ} {f : ℝ → ℝ}
    (hX : 2 ≤ X) (hF : X ^ (4 : ℕ) ≤ F) (hα : 1 ≤ α)
    (hXa : X ≤ a) (hab : a ≤ b) (hb2X : b ≤ 2 * X)
    (hderiv : ∀ r : ℕ, 1 ≤ r → r ≤ 10 * ⌈Real.log F / Real.log X⌉₊ + 1 →
      ∀ t ∈ Set.Icc a b,
        α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
        (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F)
    (hf : ContDiffOn ℝ (10 * ⌈Real.log F / Real.log X⌉₊ + 1) f (Set.Icc a b))
    (hα_small : Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 < (10 : ℝ) ^ (-3 : ℤ))
    (hW_gt2 : 2 < (Real.log X) ^ 3 / (Real.log F) ^ 2)
    (hXhalf_le : X ^ ((1 : ℝ) / 2) ≤
      X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * ((Real.log X) ^ 3 / (Real.log F) ^ 2)))
    (hshort : ⌈a⌉₊ + (⌊X ^ ((1 : ℝ) / 4)⌋₊) ^ 2 + 2 < ⌊b⌋₊) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f (n : ℝ))‖ ≤
      (Real.exp 10 + 10) * α * X *
        Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * ((Real.log X) ^ 3 / (Real.log F) ^ 2)) := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF
  set L : ℝ := Real.log F / Real.log X
  set W : ℝ := (Real.log X) ^ 3 / (Real.log F) ^ 2
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlogX_pos]
    have hlogF := Real.log_le_log (by positivity) hF
    rw [Real.log_pow] at hlogF; push_cast at hlogF; linarith
  have hlogF_eq : Real.log F = L * Real.log X := by dsimp only [L]; field_simp [hlogX_pos.ne']
  have hlogX_ge32 : 32 ≤ Real.log X := by
    have : Real.log X = W * L ^ 2 := by dsimp only [W]; rw [hlogF_eq]; field_simp [hlogX_pos.ne']
    nlinarith
  set k := ⌈(22 : ℝ) / 10 * L⌉₊
  set V := ⌊X ^ ((1 : ℝ) / 4)⌋₊
  set Q := V ^ 2
  have hV_le : (V : ℝ) ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hQ_le : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
    dsimp only [Q]; push_cast
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hV_le 2).trans_eq ?_
    rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hX_pos.le]; norm_num
  have hV_ge1 : 1 ≤ V := Nat.le_floor <| by
    push_cast; rw [Real.rpow_def_of_pos hX_pos]
    linarith [Real.add_one_le_exp (Real.log X * (1 / 4))]
  have hQ_pos : (0 : ℝ) < Q := by dsimp only [Q]; positivity
  set I_full := Icc ⌈a⌉₊ ⌊b⌋₊
  set I_int := Icc (⌈a⌉₊ + 1) (⌊b⌋₊ - Q - 1)
  have hIint_card_le_X : (I_int.card : ℝ) ≤ X := by
    dsimp only [I_int]; rw [Nat.card_Icc]
    have h1 : ((⌊b⌋₊ - Q - 1 + 1 - (⌈a⌉₊ + 1) : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) :=
      (show ((⌊b⌋₊ - Q - 1 + 1 - (⌈a⌉₊ + 1) : ℕ) : ℝ) ≤ ((⌊b⌋₊ - ⌈a⌉₊ : ℕ) : ℝ) by
        exact_mod_cast (by omega : ⌊b⌋₊ - Q - 1 + 1 - (⌈a⌉₊ + 1) ≤ ⌊b⌋₊ - ⌈a⌉₊)).trans_eq
        (Nat.cast_sub (by omega))
    linarith [Nat.le_ceil a, Nat.floor_le (by linarith : 0 ≤ b)]
  have hshift_err (q : ℕ) (hq1 : 1 ≤ q) (hqQ : q ≤ Q) :
      ‖(∑ n ∈ I_full, eChar (f (n : ℝ))) -
          ∑ n ∈ I_int, eChar (f ((n + q : ℕ) : ℝ))‖ ≤ (Q : ℝ) + 2 := by
    let J_q := I_int.image (fun n => n + q)
    have hJq_sub : J_q ⊆ I_full := fun m hm => by
      rcases mem_image.mp hm with ⟨n, hn, rfl⟩
      rcases mem_Icc.mp hn with ⟨h1, h2⟩
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_Jq : ∑ n ∈ I_int, eChar (f ((n + q : ℕ) : ℝ)) = ∑ m ∈ J_q, eChar (f (m : ℝ)) := by
      rw [sum_image fun _ _ _ _ h => by omega]
    rw [hsum_Jq, ← sum_sdiff hJq_sub, add_sub_cancel_right]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_eChar, sum_const, nsmul_eq_mul, mul_one, card_sdiff, inter_eq_left.mpr hJq_sub]
    dsimp only [J_q]; rw [card_image_of_injective I_int fun _ _ h => by omega]
    have hdiff : I_full.card - I_int.card = Q + 2 := by
      simp only [I_full, I_int, Nat.card_Icc]; omega
    exact_mod_cast hdiff.le
  let β_of : ℕ → Fin k → ℝ := fun n r =>
    iteratedDeriv (r.val + 1) f (n : ℝ) / ((r.val + 1).factorial : ℝ)
  have hpair_err (x : ℕ) (hx : x ∈ Icc 1 V) (y : ℕ) (hy : y ∈ Icc 1 V) :
      ‖(∑ n ∈ I_full, eChar (f (n : ℝ))) - ∑ n ∈ I_int, eChar (f (n : ℝ)) *
          eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ≤
        (Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2) := by
    rcases mem_Icc.mp hx with ⟨hx1, hxV⟩; rcases mem_Icc.mp hy with ⟨hy1, hyV⟩
    set q : ℕ := x * y
    have hq1 : 1 ≤ q := Nat.mul_pos hx1 hy1
    have hqQ : q ≤ Q := by dsimp only [q, Q]; rw [sq]; exact Nat.mul_le_mul hxV hyV
    have h2 : ‖(∑ n ∈ I_int, eChar (f ((n + q : ℕ) : ℝ))) - ∑ n ∈ I_int, eChar (f (n : ℝ)) *
        eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ≤
        2 * Real.pi * X ^ ((1 : ℝ) / 2) := by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans
        ((sum_le_sum (g := fun _ => 2 * Real.pi * X ^ (-(1 : ℝ) / 2)) fun n hn => ?_).trans ?_)
      · rcases mem_Icc.mp hn with ⟨hn1, hn2⟩
        have hn_gt : a < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil a)
          (by exact_mod_cast (by omega : ⌈a⌉₊ < n))
        have hnq_lt : ((n + q : ℕ) : ℝ) < b := lt_of_lt_of_le
          (by exact_mod_cast (by omega : n + q < ⌊b⌋₊)) (Nat.floor_le (by linarith))
        simpa [β_of, show (q : ℝ) = (x : ℝ) * (y : ℝ) by dsimp only [q]; push_cast; rfl] using
          taylor_eChar_approx hX hF hα hXa hα_small rfl hderiv hf hn_gt hnq_lt hq1
            ((by exact_mod_cast hqQ : (q : ℝ) ≤ Q).trans hQ_le)
      · rw [sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right hIint_card_le_X (by positivity)).trans_eq ?_
        rw [mul_left_comm, show X * X ^ (-(1 : ℝ) / 2) = X ^ ((1 : ℝ) / 2) by
          conv_lhs => arg 1; rw [← Real.rpow_one X]
          rw [← Real.rpow_add hX_pos]; norm_num]
    linarith [hshift_err q hq1 hqQ, norm_sub_le_norm_sub_add_norm_sub
      (∑ n ∈ I_full, eChar (f (n : ℝ))) (∑ n ∈ I_int, eChar (f ((n + q : ℕ) : ℝ)))
      (∑ n ∈ I_int, eChar (f (n : ℝ)) *
        eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1)))]
  have havg : (Q : ℝ) * ‖∑ n ∈ I_full, eChar (f (n : ℝ))‖ ≤
      (Q : ℝ) * ((Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2)) +
        ∑ n ∈ I_int, ‖bilinearWeylSum V k (β_of n)‖ := by
    set S_full : ℂ := ∑ n ∈ I_full, eChar (f (n : ℝ))
    set B_sum : ℂ := ∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, ∑ n ∈ I_int,
      eChar (f (n : ℝ)) * eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))
    have hdiff_le : ‖((Q : ℝ) : ℂ) * S_full - B_sum‖ ≤
        (Q : ℝ) * ((Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2)) := by
      rw [show ((Q : ℝ) : ℂ) * S_full = ∑ _x ∈ Icc 1 V, ∑ _y ∈ Icc 1 V, S_full by
        simp [Q, sq, mul_assoc]]
      dsimp only [B_sum]; simp_rw [← sum_sub_distrib]
      refine ((norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)).trans
        ((sum_le_sum fun x hx => sum_le_sum fun y hy => hpair_err x hx y hy).trans_eq ?_)
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Q, sq]; push_cast; ring
    have hB_le : ‖B_sum‖ ≤ ∑ n ∈ I_int, ‖bilinearWeylSum V k (β_of n)‖ := by
      have hB_eq : B_sum = ∑ n ∈ I_int, eChar (f (n : ℝ)) * bilinearWeylSum V k (β_of n) := by
        dsimp only [B_sum, bilinearWeylSum]
        rw [sum_comm, sum_congr rfl fun _ _ => sum_comm, sum_comm]
        refine sum_congr rfl fun n _ => ?_
        rw [mul_sum, sum_comm]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
      rw [hB_eq]; refine (norm_sum_le _ _).trans_eq <|
        sum_congr rfl fun _ _ => by rw [norm_mul, norm_eChar, one_mul]
    have htri : ‖((Q : ℝ) : ℂ) * S_full‖ ≤ ‖((Q : ℝ) : ℂ) * S_full - B_sum‖ + ‖B_sum‖ := by
      simpa [sub_add_cancel] using norm_add_le (((Q : ℝ) : ℂ) * S_full - B_sum) B_sum
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ_pos.le] at htri; linarith
  have hbilin_each (n : ℕ) (hn : n ∈ I_int) :
      ‖bilinearWeylSum V k (β_of n)‖ ≤
        Real.exp 10 * (Q : ℝ) * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by
    rcases mem_Icc.mp hn with ⟨hn1, hn2⟩
    have hn_Icc : (n : ℝ) ∈ Set.Icc a b :=
      ⟨(Nat.le_ceil a).trans (by exact_mod_cast (by omega : ⌈a⌉₊ ≤ n)),
        (by exact_mod_cast (by omega : n ≤ ⌊b⌋₊) : (n : ℝ) ≤ ⌊b⌋₊).trans
          (Nat.floor_le (by linarith))⟩
    have hn_ge_X : X ≤ (n : ℝ) := hXa.trans hn_Icc.1
    have hn_le_2X : (n : ℝ) ≤ 2 * X := hn_Icc.2.trans hb2X
    have hβ_n (r : Fin k) :
        α ^ (-((r.val + 1) ^ 3 : ℤ)) * F / (2 * X) ^ (r.val + 1) ≤ |β_of n r| ∧
        |β_of n r| ≤ α ^ ((r.val + 1) ^ 3 : ℕ) * F / X ^ (r.val + 1) := by
      have hk_le_R : r.val + 1 ≤ 10 * ⌈L⌉₊ + 1 := by
        have h1 : (k : ℝ) < (22 : ℝ) / 10 * L + 1 := Nat.ceil_lt_add_one (by linarith)
        have h2 : (k : ℝ) ≤ (10 * ⌈L⌉₊ : ℕ) := by push_cast; linarith [Nat.le_ceil L]
        have : k ≤ 10 * ⌈L⌉₊ := by exact_mod_cast h2
        omega
      have hd := hderiv (r.val + 1) (Nat.succ_pos _) hk_le_R (n : ℝ) hn_Icc
      dsimp only [β_of]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((r.val + 1).factorial : ℝ))]
      rw [show ((n : ℝ) ^ (r.val + 1) / ((r.val + 1).factorial : ℝ)) *
          |iteratedDeriv (r.val + 1) f (n : ℝ)| =
          (|iteratedDeriv (r.val + 1) f (n : ℝ)| / ((r.val + 1).factorial : ℝ)) *
            (n : ℝ) ^ (r.val + 1) by ring] at hd
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ (r.val + 1) := pow_pos (by linarith) _
      exact ⟨(div_le_div_of_nonneg_left (by positivity) hn_pow_pos
          (pow_le_pow_left₀ (by linarith) hn_le_2X _)).trans
            ((div_le_iff₀ hn_pow_pos).mpr (by simpa [Int.natCast_pow] using hd.1)),
        ((le_div_iff₀ hn_pow_pos).mpr hd.2).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hX_pos.le hn_ge_X _))⟩
    dsimp only [Q]; push_cast
    exact bilinear_weyl_sum_bound hX hF hα hW_gt2.le hα_small (β_of n) hβ_n
  have hsum_bilin : ∑ n ∈ I_int, ‖bilinearWeylSum V k (β_of n)‖ ≤
      (Q : ℝ) * (Real.exp 10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) :=
    (sum_le_sum hbilin_each).trans <| by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hIint_card_le_X (by positivity)).trans_eq (by ring)
  have herr_le : (Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2) ≤
      10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by
    have hX12_ge1 : 1 ≤ X ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2pi : 2 * Real.pi * X ^ ((1 : ℝ) / 2) ≤ (630 : ℝ) / 100 * X ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity)
    linarith
  refine le_of_mul_le_mul_left ?_ hQ_pos
  calc (Q : ℝ) * ‖∑ n ∈ I_full, eChar (f (n : ℝ))‖
      ≤ (Q : ℝ) * (10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) +
          (Q : ℝ) * (Real.exp 10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) :=
        (havg.trans (add_le_add le_rfl hsum_bilin)).trans (by gcongr)
    _ = (Q : ℝ) * ((Real.exp 10 + 10) * 1 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by ring
    _ ≤ (Q : ℝ) * ((Real.exp 10 + 10) * α * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by gcongr
theorem vinogradov_exp_sum : SingmastersConjecture.VinogradovExpSum := by
  refine ⟨Real.exp 10 + 10, by positivity, ?_⟩
  intro X F α a b f hX hF hα hXa hab hb2X hderiv hf hα_small
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  set L : ℝ := Real.log F / Real.log X
  set W : ℝ := (Real.log X) ^ 3 / (Real.log F) ^ 2
  rw [show -(2 : ℝ) ^ (-18 : ℤ) * (Real.log X) ^ 3 / (Real.log F) ^ 2 =
    -(2 : ℝ) ^ (-18 : ℤ) * W by dsimp only [W]; ring]
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlogX_pos]
    have hlogF := Real.log_le_log (by positivity) hF
    rw [Real.log_pow] at hlogF; push_cast at hlogF; linarith
  have hlogF_eq : Real.log F = L * Real.log X := by dsimp only [L]; field_simp [hlogX_pos.ne']
  have hW_eq : W = Real.log X / L ^ 2 := by
    dsimp only [W]; rw [hlogF_eq]; field_simp [hlogX_pos.ne']
  have hW_pos : 0 < W := by rw [hW_eq]; positivity
  have hXhalf_le : X ^ ((1 : ℝ) / 2) ≤ X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by
    have h1 : (2 : ℝ) ^ (-18 : ℤ) * W ≤ (1 / 2) * Real.log X := by
      rw [hW_eq]
      have hdiv := div_le_div_of_nonneg_left hlogX_pos.le (by norm_num) (by nlinarith : 16 ≤ L ^ 2)
      nlinarith [show (2 : ℝ) ^ (-18 : ℤ) ≤ 1 by norm_num]
    rw [Real.rpow_def_of_pos hX_pos, show Real.exp (Real.log X * (1 / 2)) =
      X * Real.exp (-(1 / 2) * Real.log X) by
        conv_rhs => arg 1; rw [← Real.exp_log hX_pos]
        rw [← Real.exp_add]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hX_pos.le
  by_cases hW_small : W ≤ 2
  · have htriv : ‖∑ n ∈ Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f (n : ℝ))‖ ≤ 2 * X := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_eChar, sum_const, nsmul_eq_mul, mul_one]
      by_cases hle : ⌈a⌉₊ ≤ ⌊b⌋₊
      · rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast
        linarith [Nat.le_ceil a, Nat.floor_le (by linarith : 0 ≤ b)]
      · rw [Icc_eq_empty (by omega), card_empty, Nat.cast_zero]; linarith
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) :=
      Real.exp_le_exp.mpr <| by
        have h1 : (2 : ℝ) ^ (-18 : ℤ) * W ≤ 1 :=
          (mul_le_mul (by norm_num : (2 : ℝ) ^ (-18 : ℤ) ≤ 1 / 2) hW_small
            hW_pos.le (by norm_num)).trans_eq (by norm_num)
        rw [neg_mul]; exact neg_le_neg h1
    have h2e : 2 ≤ (Real.exp 10 + 10) * Real.exp (-1) := by
      have h1 : Real.exp 10 * Real.exp (-1) = Real.exp 9 := by rw [← Real.exp_add]; norm_num
      linarith [Real.add_one_le_exp (9 : ℝ), (by positivity : 0 ≤ 10 * Real.exp (-1))]
    exact htriv.trans <| (mul_le_mul_of_nonneg_right h2e hX_pos.le).trans <| by
      rw [show (Real.exp 10 + 10) * Real.exp (-1) * X =
        (Real.exp 10 + 10) * 1 * X * Real.exp (-1) by ring]
      gcongr
  · push Not at hW_small
    set V := ⌊X ^ ((1 : ℝ) / 4)⌋₊
    set Q := V ^ 2
    have hQ_le : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
      dsimp only [Q]; push_cast
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le (by positivity : 0 ≤ X ^ ((1 : ℝ) / 4))) 2).trans_eq ?_
      rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hX_pos.le]; norm_num
    by_cases hshort : ⌊b⌋₊ ≤ ⌈a⌉₊ + Q + 2
    · refine (norm_sum_le _ _).trans ?_
      simp only [norm_eChar, sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ (Q : ℝ) + 3 := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : ⌊b⌋₊ + 1 - ⌈a⌉₊ ≤ Q + 3)
      have hX12_ge1 : 1 ≤ X ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
      have h4_le : (4 : ℝ) ≤ (Real.exp 10 + 10) * α :=
        (by linarith [Real.exp_pos (10 : ℝ)] : (4 : ℝ) ≤ (Real.exp 10 + 10) * 1).trans (by gcongr)
      have h1 : ((Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ 4 * X ^ ((1 : ℝ) / 2) := by
        linarith only [hcard, hQ_le, hX12_ge1]
      exact (h1.trans (mul_le_mul_of_nonneg_left hXhalf_le (by norm_num))).trans
        ((mul_le_mul_of_nonneg_right h4_le (by positivity)).trans_eq (by ring))
    · exact vinogradov_exp_sum_long_interval hX hF hα hXa hab hb2X hderiv hf hα_small
        hW_small hXhalf_le (not_le.mp hshort)
end SingmastersConjecture.Prerequisites
