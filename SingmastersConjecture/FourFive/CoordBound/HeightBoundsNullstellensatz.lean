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
public import SingmastersConjecture.FourFive.CoordBound.Defs
public import SingmastersConjecture.FourFive.HPolyDefs

/-!
# Kummer Height Bounds and Degree-8 Nullstellensatz Certificates (Pillar 5)

Proves `kummer_height_bounds_and_nullstellensatz`: scale invariance, biquadratic parallelogram
upper bound, duplication upper/lower height bounds,
  and coordinate lower bound on `naiveKummerHeight45`.
-/

@[expose] public section

namespace SingmastersConjecture

def hEval1Z : ℕ → List ℤ → ℤ → ℤ → ℤ
  | _, [], _, _ => 0
  | 0, c :: _, _, _ => c
  | d + 1, c :: cs, x, y => c * y ^ (d + 1) + x * hEval1Z d cs x y

def layerEvalZ {α : Type*} (evalSub : ℕ → α → ℤ) (x : ℤ) : ℕ → List α → ℤ
  | _, [] => 0
  | 0, p :: _ => evalSub 0 p
  | d + 1, p :: ps => evalSub (d + 1) p + x * layerEvalZ evalSub x d ps

def hEval2Z (d : ℕ) (p : HPoly2) (x1 x2 x3 : ℤ) : ℤ :=
  layerEvalZ (fun d1 cs => hEval1Z d1 cs x2 x3) x1 d p

def hEval3Z (d : ℕ) (p : HPoly3) (k : Fin 4 → ℤ) : ℤ :=
  layerEvalZ (fun d2 q => hEval2Z d2 q (k 1) (k 2) (k 3)) (k 0) d p

def hL1Norm1 : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + hL1Norm1 cs

def hL1Norm2 : HPoly2 → ℕ
  | [] => 0
  | p :: ps => hL1Norm1 p + hL1Norm2 ps

def hL1Norm3 : HPoly3 → ℕ
  | [] => 0
  | p :: ps => hL1Norm2 p + hL1Norm3 ps

def hIsZero1 : List ℤ → Bool
  | [] => true
  | c :: cs => decide (c = 0) && hIsZero1 cs

def hIsZero2 : HPoly2 → Bool
  | [] => true
  | p :: ps => hIsZero1 p && hIsZero2 ps

def hIsZero3 : HPoly3 → Bool
  | [] => true
  | p :: ps => hIsZero2 p && hIsZero3 ps

set_option maxHeartbeats 4000000 in
-- Ported proof with 4 degree-8 HPoly3 Nullstellensatz rfl certificates requires >200k heartbeats
/-- Scale invariance, parallelogram, duplication,
  and coordinate bounds for `naiveKummerHeight45`. -/
theorem kummer_height_bounds_and_nullstellensatz :
    (∀ (c : ℚ) (k : Fin 4 → ℚ), c ≠ 0 →
      naiveKummerHeight45 (fun i => c * k i) = naiveKummerHeight45 k) ∧
    (∀ (k l u v : Fin 4 → ℚ), k ≠ 0 → l ≠ 0 → u ≠ 0 → v ≠ 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j k l =
            lam * (if i = j then u i * v i else u i * v j + u j * v i)) →
      naiveKummerHeight45 u + naiveKummerHeight45 v ≤
        2 * naiveKummerHeight45 k + 2 * naiveKummerHeight45 l + 24 * Real.log 2) ∧
    (∀ (k w : Fin 4 → ℚ), k ≠ 0 → w ≠ 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧ kummerDup45 k = fun i => lam * w i) →
      naiveKummerHeight45 w ≤ 4 * naiveKummerHeight45 k + 23 * Real.log 2) ∧
    (∀ (k w : Fin 4 → ℚ), k ≠ 0 → w ≠ 0 →
      kummerQuartic45 k = 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧ kummerDup45 k = fun i => lam * w i) →
      4 * naiveKummerHeight45 k - naiveKummerHeight45 w ≤ 68 * Real.log 2) :=
by
  have hmax_mul : ∀ (m : ℤ) (z : Fin 4 → ℤ),
      vec4MaxNatAbs45 (fun i => m * z i) = m.natAbs * vec4MaxNatAbs45 z := by
    intro m z
    simp only [vec4MaxNatAbs45, Int.natAbs_mul, Nat.mul_max_mul_left]
  have hgcd_mul : ∀ (m : ℤ) (z : Fin 4 → ℤ),
      vec4Gcd45 (fun i => m * z i) = m.natAbs * vec4Gcd45 z := by
    intro m z
    simp only [vec4Gcd45, Int.natAbs_mul, Nat.gcd_mul_left]
  have hdiv_scale : ∀ (m : ℤ) (z : Fin 4 → ℤ), m ≠ 0 →
      vec4MaxNatAbs45 (fun i => m * z i) / vec4Gcd45 (fun i => m * z i) =
      vec4MaxNatAbs45 z / vec4Gcd45 z := by
    intro m z hm
    rw [hmax_mul, hgcd_mul]
    exact Nat.mul_div_mul_left _ _ (Int.natAbs_pos.mpr hm)
  have hclear_eq : ∀ k : Fin 4 → ℚ,
      let L : ℕ := Nat.lcm (Nat.lcm (k 0).den (k 1).den) (Nat.lcm (k 2).den (k 3).den)
      0 < L ∧ ∀ i : Fin 4, ((kummerClearDen45 k i : ℤ) : ℚ) = (L : ℚ) * k i := by
    intro k
    dsimp only
    set L : ℕ := Nat.lcm (Nat.lcm (k 0).den (k 1).den) (Nat.lcm (k 2).den (k 3).den)
    have hL_pos : 0 < L :=
      Nat.lcm_pos (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _))
        (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _))
    refine ⟨hL_pos, fun i => ?_⟩
    have hdvd : (k i).den ∣ L := by
      fin_cases i
      · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
      · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)
      · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
      · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
    have hmul : ((L / (k i).den : ℕ) : ℚ) * ((k i).den : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((k i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Rat.den_pos _))
    simp only [kummerClearDen45, Int.cast_mul, Int.cast_natCast]
    have hrat := Rat.mul_den_eq_num (k i)
    apply mul_right_cancel₀ hden_ne
    calc
      ((k i).num : ℚ) * ((L / (k i).den : ℕ) : ℚ) * ((k i).den : ℚ)
          = ((k i).num : ℚ) * (((L / (k i).den : ℕ) : ℚ) * ((k i).den : ℚ)) := by ring
      _ = ((k i).num : ℚ) * (L : ℚ) := by rw [hmul]
      _ = (k i * ((k i).den : ℚ)) * (L : ℚ) := by rw [hrat]
      _ = (L : ℚ) * k i * ((k i).den : ℚ) := by ring
  have hconj1 : ∀ (c : ℚ) (k : Fin 4 → ℚ), c ≠ 0 →
      naiveKummerHeight45 (fun i => c * k i) = naiveKummerHeight45 k := by
    intro c k hc
    set k' : Fin 4 → ℚ := fun i => c * k i
    obtain ⟨hL_pos, hL_eq⟩ := hclear_eq k
    obtain ⟨hL'_pos, hL'_eq⟩ := hclear_eq k'
    set L : ℕ := Nat.lcm (Nat.lcm (k 0).den (k 1).den) (Nat.lcm (k 2).den (k 3).den)
    set L' : ℕ := Nat.lcm (Nat.lcm (k' 0).den (k' 1).den) (Nat.lcm (k' 2).den (k' 3).den)
    have hprop_z : ∀ i : Fin 4,
        ((L * c.den : ℕ) : ℤ) * kummerClearDen45 k' i =
        ((L' : ℤ) * c.num) * kummerClearDen45 k i := by
      intro i
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [hL'_eq i, hL_eq i]
      simp only [k']
      have hcd := Rat.mul_den_eq_num c
      calc
        (L : ℚ) * (c.den : ℚ) * ((L' : ℚ) * (c * k i))
            = (L : ℚ) * (L' : ℚ) * (c * (c.den : ℚ)) * k i := by ring
        _ = (L : ℚ) * (L' : ℚ) * (c.num : ℚ) * k i := by rw [hcd]
        _ = (L' : ℚ) * (c.num : ℚ) * ((L : ℚ) * k i) := by ring
    have hm1 : ((L * c.den : ℕ) : ℤ) ≠ 0 :=
      Int.ofNat_ne_zero.mpr (Nat.mul_ne_zero (ne_of_gt hL_pos) (ne_of_gt (Rat.den_pos c)))
    have hm2 : (L' : ℤ) * c.num ≠ 0 :=
      mul_ne_zero (Int.ofNat_ne_zero.mpr (ne_of_gt hL'_pos)) (Rat.num_ne_zero.mpr hc)
    have hfun : (fun i => ((L * c.den : ℕ) : ℤ) * kummerClearDen45 k' i) =
        (fun i => ((L' : ℤ) * c.num) * kummerClearDen45 k i) := funext hprop_z
    have hquot :
        vec4MaxNatAbs45 (kummerClearDen45 k') / vec4Gcd45 (kummerClearDen45 k') =
        vec4MaxNatAbs45 (kummerClearDen45 k) / vec4Gcd45 (kummerClearDen45 k) := by
      rw [← hdiv_scale _ _ hm1, hfun, hdiv_scale _ _ hm2]
    simp only [naiveKummerHeight45, hquot]
  have hprim_rep : ∀ k : Fin 4 → ℚ, k ≠ 0 →
      ∃ (p : Fin 4 → ℤ) (α : ℚ),
        α ≠ 0 ∧ vec4Gcd45 p = 1 ∧ 1 ≤ vec4MaxNatAbs45 p ∧
        (∀ i : Fin 4, k i = α * (p i : ℚ)) ∧
        naiveKummerHeight45 k = Real.log ((vec4MaxNatAbs45 p : ℕ) : ℝ) := by
    intro k hk
    obtain ⟨hL_pos, hL_eq⟩ := hclear_eq k
    set L : ℕ := Nat.lcm (Nat.lcm (k 0).den (k 1).den) (Nat.lcm (k 2).den (k 3).den)
    set z : Fin 4 → ℤ := kummerClearDen45 k
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hk
      funext i
      have h1 := hL_eq i
      have hzi : z i = 0 := congrFun hz0 i
      rw [hzi, Int.cast_zero] at h1
      have hLne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL_pos)
      exact (mul_eq_zero.mp h1.symm).resolve_left hLne
    set g : ℕ := vec4Gcd45 z
    have hg_pos : 0 < g := by
      apply Nat.pos_of_ne_zero
      intro hg0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
      have hi₀_abs : (z i₀).natAbs ≠ 0 := Int.natAbs_eq_zero.not.mpr hi₀
      have h12 : Nat.gcd (z 0).natAbs (z 1).natAbs = 0 :=
        Nat.eq_zero_of_gcd_eq_zero_left hg0
      have h34 : Nat.gcd (z 2).natAbs (z 3).natAbs = 0 :=
        Nat.eq_zero_of_gcd_eq_zero_right hg0
      have h0 : (z 0).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left h12
      have h1 : (z 1).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right h12
      have h2 : (z 2).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left h34
      have h3 : (z 3).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right h34
      fin_cases i₀
      · exact hi₀_abs h0
      · exact hi₀_abs h1
      · exact hi₀_abs h2
      · exact hi₀_abs h3
    have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ z i := by
      intro i
      apply Int.ofNat_dvd_left.mpr
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    set p : Fin 4 → ℤ := fun i => z i / (g : ℤ)
    have hzp : ∀ i : Fin 4, (g : ℤ) * p i = z i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
    have hzp_fun : (fun i => (g : ℤ) * p i) = z := funext hzp
    have hpgcd : vec4Gcd45 p = 1 := by
      have h1 : g * vec4Gcd45 p = g * 1 := by
        calc g * vec4Gcd45 p = ((g : ℤ).natAbs) * vec4Gcd45 p := by simp
          _ = vec4Gcd45 (fun i => (g : ℤ) * p i) := (hgcd_mul (g : ℤ) p).symm
          _ = vec4Gcd45 z := by rw [hzp_fun]
          _ = g * 1 := by simp [g]
      exact Nat.mul_left_cancel hg_pos h1
    have hpmax_pos : 1 ≤ vec4MaxNatAbs45 p := by
      by_contra hlt
      have h0 : vec4MaxNatAbs45 p = 0 := by omega
      have ha0 : (p 0).natAbs = 0 := by simp only [vec4MaxNatAbs45] at h0; omega
      have ha1 : (p 1).natAbs = 0 := by simp only [vec4MaxNatAbs45] at h0; omega
      have ha2 : (p 2).natAbs = 0 := by simp only [vec4MaxNatAbs45] at h0; omega
      have ha3 : (p 3).natAbs = 0 := by simp only [vec4MaxNatAbs45] at h0; omega
      have hgcd0 : vec4Gcd45 p = 0 := by simp [vec4Gcd45, ha0, ha1, ha2, ha3]
      omega
    have hht : naiveKummerHeight45 k = Real.log ((vec4MaxNatAbs45 p : ℕ) : ℝ) := by
      simp only [naiveKummerHeight45]
      change Real.log (((vec4MaxNatAbs45 z / vec4Gcd45 z : ℕ) : ℝ)) = _
      have hgne : (g : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (ne_of_gt hg_pos)
      rw [← hzp_fun, hdiv_scale (g : ℤ) p hgne, hpgcd, Nat.div_one]
    refine ⟨p, (g : ℚ) / (L : ℚ), div_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hg_pos))
      (Nat.cast_ne_zero.mpr (ne_of_gt hL_pos)), hpgcd, hpmax_pos, ?_, hht⟩
    intro i
    have hLne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL_pos)
    have h1 := hL_eq i
    have h2 : (z i : ℚ) = (g : ℚ) * (p i : ℚ) := by exact_mod_cast (hzp i).symm
    change (z i : ℚ) = (L : ℚ) * k i at h1
    rw [h2] at h1
    field_simp [hLne]
    linarith only [h1]
  have hcoord_le_max : ∀ (z : Fin 4 → ℤ) (i : Fin 4), |z i| ≤ (vec4MaxNatAbs45 z : ℤ) := by
    intro z i
    have hle : (z i).natAbs ≤ vec4MaxNatAbs45 z := by
      match i with
      | 0 => simp only [vec4MaxNatAbs45]; omega
      | 1 => simp only [vec4MaxNatAbs45]; omega
      | 2 => simp only [vec4MaxNatAbs45]; omega
      | 3 => simp only [vec4MaxNatAbs45]; omega
    have habs : |z i| = ((z i).natAbs : ℤ) := Int.abs_eq_natAbs (z i)
    rw [habs]
    exact_mod_cast hle
  have hex_max_coord : ∀ (z : Fin 4 → ℤ), ∃ i : Fin 4, |z i| = (vec4MaxNatAbs45 z : ℤ) := by
    intro z
    have habs : ∀ i : Fin 4, |z i| = ((z i).natAbs : ℤ) := fun i => Int.abs_eq_natAbs (z i)
    have hcas : vec4MaxNatAbs45 z = (z 0).natAbs ∨ vec4MaxNatAbs45 z = (z 1).natAbs ∨
        vec4MaxNatAbs45 z = (z 2).natAbs ∨ vec4MaxNatAbs45 z = (z 3).natAbs := by
      simp only [vec4MaxNatAbs45]
      omega
    rcases hcas with h | h | h | h
    · exact ⟨0, by rw [habs, h]⟩
    · exact ⟨1, by rw [habs, h]⟩
    · exact ⟨2, by rw [habs, h]⟩
    · exact ⟨3, by rw [habs, h]⟩
  have hprime_not_dvd_all : ∀ (z : Fin 4 → ℤ) (q : ℕ), q.Prime → vec4Gcd45 z = 1 →
      ∃ i : Fin 4, ¬ ((q : ℤ) ∣ z i) := by
    intro z q hq hgcd
    by_contra hall
    push Not at hall
    have hd : ∀ i : Fin 4, q ∣ (z i).natAbs := fun i => Int.ofNat_dvd_left.mp (hall i)
    have hg : q ∣ vec4Gcd45 z :=
      Nat.dvd_gcd (Nat.dvd_gcd (hd 0) (hd 1)) (Nat.dvd_gcd (hd 2) (hd 3))
    rw [hgcd] at hg
    exact hq.not_dvd_one hg
  have hK_homog : ∀ (a : ℚ) (k : Fin 4 → ℚ),
      kummerQuartic45 (fun r => a * k r) = a ^ 4 * kummerQuartic45 k := by
    intro a k; simp only [kummerQuartic45]; ring
  have hK_cast : ∀ k : Fin 4 → ℤ,
      kummerQuartic45 (fun r => (k r : ℚ)) = ((kummerQuartic45 k : ℤ) : ℚ) := by
    intro k; simp only [kummerQuartic45]; push_cast; rfl
  have hhom_kummerM11_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM11_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM11_45 k l := by
    intro a b k l; simp only [kummerM11_45]; ring
  have hhom_kummerM12_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM12_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM12_45 k l := by
    intro a b k l
    have hs1 : ∀ (c x y : ℚ), c * (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (c * x ^ 2 *
        y ^ 2) := by intros; ring
    have hs2 : ∀ (c x y z : ℚ), c * (a * x) ^ 2 * (b * y) * (b * z) =
        a ^ 2 * b ^ 2 * (c * x ^ 2 * y * z) := by intros; ring
    have hs3 : ∀ (c x y z : ℚ), c * (a * x) * (a * y) * (b * z) ^ 2 =
        a ^ 2 * b ^ 2 * (c * x * y * z ^ 2) := by intros; ring
    have hs4 : ∀ (c x y z w : ℚ), c * (a * x) * (a * y) * (b * z) * (b * w) =
        a ^ 2 * b ^ 2 * (c * x * y * z * w) := by intros; ring
    have hs5 : ∀ (x y : ℚ), (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (x ^ 2 * y ^ 2) := by
      intros; ring
    simp only [kummerM12_45, hs1, hs2, hs3, hs4, ← mul_add, ← mul_sub]
  have hhom_kummerM13_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM13_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM13_45 k l := by
    intro a b k l
    have hs1 : ∀ (c x y : ℚ), c * (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (c * x ^ 2 *
        y ^ 2) := by intros; ring
    have hs2 : ∀ (c x y z : ℚ), c * (a * x) ^ 2 * (b * y) * (b * z) =
        a ^ 2 * b ^ 2 * (c * x ^ 2 * y * z) := by intros; ring
    have hs3 : ∀ (c x y z : ℚ), c * (a * x) * (a * y) * (b * z) ^ 2 =
        a ^ 2 * b ^ 2 * (c * x * y * z ^ 2) := by intros; ring
    have hs4 : ∀ (c x y z w : ℚ), c * (a * x) * (a * y) * (b * z) * (b * w) =
        a ^ 2 * b ^ 2 * (c * x * y * z * w) := by intros; ring
    have hs5 : ∀ (x y : ℚ), (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (x ^ 2 * y ^ 2) := by
      intros; ring
    simp only [kummerM13_45, hs1, hs2, hs3, hs4, ← mul_add, ← mul_sub]
  have hhom_kummerM14_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM14_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM14_45 k l := by
    intro a b k l
    have hs1 : ∀ (c x y : ℚ), c * (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (c * x ^ 2 *
        y ^ 2) := by intros; ring
    have hs2 : ∀ (c x y z : ℚ), c * (a * x) ^ 2 * (b * y) * (b * z) =
        a ^ 2 * b ^ 2 * (c * x ^ 2 * y * z) := by intros; ring
    have hs3 : ∀ (c x y z : ℚ), c * (a * x) * (a * y) * (b * z) ^ 2 =
        a ^ 2 * b ^ 2 * (c * x * y * z ^ 2) := by intros; ring
    have hs4 : ∀ (c x y z w : ℚ), c * (a * x) * (a * y) * (b * z) * (b * w) =
        a ^ 2 * b ^ 2 * (c * x * y * z * w) := by intros; ring
    have hs5 : ∀ (x y : ℚ), (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (x ^ 2 * y ^ 2) := by
      intros; ring
    simp only [kummerM14_45, hs1, hs2, hs3, hs4, ← mul_add, ← mul_sub]
  have hhom_kummerM22_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM22_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM22_45 k l := by
    intro a b k l
    have hs1 : ∀ (c x y : ℚ), c * (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (c * x ^ 2 *
        y ^ 2) := by intros; ring
    have hs2 : ∀ (c x y z : ℚ), c * (a * x) ^ 2 * (b * y) * (b * z) =
        a ^ 2 * b ^ 2 * (c * x ^ 2 * y * z) := by intros; ring
    have hs3 : ∀ (c x y z : ℚ), c * (a * x) * (a * y) * (b * z) ^ 2 =
        a ^ 2 * b ^ 2 * (c * x * y * z ^ 2) := by intros; ring
    have hs4 : ∀ (c x y z w : ℚ), c * (a * x) * (a * y) * (b * z) * (b * w) =
        a ^ 2 * b ^ 2 * (c * x * y * z * w) := by intros; ring
    have hs5 : ∀ (x y : ℚ), (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (x ^ 2 * y ^ 2) := by
      intros; ring
    simp only [kummerM22_45, hs1, hs2, hs3, hs4, hs5, ← mul_add, ← mul_sub]
  have hhom_kummerM23_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM23_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM23_45 k l := by
    intro a b k l
    have hs1 : ∀ (c x y : ℚ), c * (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (c * x ^ 2 *
        y ^ 2) := by intros; ring
    have hs2 : ∀ (c x y z : ℚ), c * (a * x) ^ 2 * (b * y) * (b * z) =
        a ^ 2 * b ^ 2 * (c * x ^ 2 * y * z) := by intros; ring
    have hs3 : ∀ (c x y z : ℚ), c * (a * x) * (a * y) * (b * z) ^ 2 =
        a ^ 2 * b ^ 2 * (c * x * y * z ^ 2) := by intros; ring
    have hs4 : ∀ (c x y z w : ℚ), c * (a * x) * (a * y) * (b * z) * (b * w) =
        a ^ 2 * b ^ 2 * (c * x * y * z * w) := by intros; ring
    have hs5 : ∀ (x y : ℚ), (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (x ^ 2 * y ^ 2) := by
      intros; ring
    simp only [kummerM23_45, hs1, hs2, hs3, hs4, ← mul_add, ← mul_sub]
  have hhom_kummerM24_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM24_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM24_45 k l := by
    intro a b k l
    have hs1 : ∀ (c x y : ℚ), c * (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (c * x ^ 2 *
        y ^ 2) := by intros; ring
    have hs2 : ∀ (c x y z : ℚ), c * (a * x) ^ 2 * (b * y) * (b * z) =
        a ^ 2 * b ^ 2 * (c * x ^ 2 * y * z) := by intros; ring
    have hs3 : ∀ (c x y z : ℚ), c * (a * x) * (a * y) * (b * z) ^ 2 =
        a ^ 2 * b ^ 2 * (c * x * y * z ^ 2) := by intros; ring
    have hs4 : ∀ (c x y z w : ℚ), c * (a * x) * (a * y) * (b * z) * (b * w) =
        a ^ 2 * b ^ 2 * (c * x * y * z * w) := by intros; ring
    have hs5 : ∀ (x y : ℚ), (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (x ^ 2 * y ^ 2) := by
      intros; ring
    simp only [kummerM24_45, hs1, hs2, hs3, hs4, ← mul_add, ← mul_sub]
  have hhom_kummerM33_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM33_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM33_45 k l := by
    intro a b k l
    have hs1 : ∀ (c x y : ℚ), c * (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (c * x ^ 2 *
        y ^ 2) := by intros; ring
    have hs2 : ∀ (c x y z : ℚ), c * (a * x) ^ 2 * (b * y) * (b * z) =
        a ^ 2 * b ^ 2 * (c * x ^ 2 * y * z) := by intros; ring
    have hs3 : ∀ (c x y z : ℚ), c * (a * x) * (a * y) * (b * z) ^ 2 =
        a ^ 2 * b ^ 2 * (c * x * y * z ^ 2) := by intros; ring
    have hs4 : ∀ (c x y z w : ℚ), c * (a * x) * (a * y) * (b * z) * (b * w) =
        a ^ 2 * b ^ 2 * (c * x * y * z * w) := by intros; ring
    have hs5 : ∀ (x y : ℚ), (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (x ^ 2 * y ^ 2) := by
      intros; ring
    simp only [kummerM33_45, hs1, hs2, hs3, hs4, hs5, ← mul_add, ← mul_sub]
  have hhom_kummerM34_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM34_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM34_45 k l := by
    intro a b k l
    have hs1 : ∀ (c x y : ℚ), c * (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (c * x ^ 2 *
        y ^ 2) := by intros; ring
    have hs2 : ∀ (c x y z : ℚ), c * (a * x) ^ 2 * (b * y) * (b * z) =
        a ^ 2 * b ^ 2 * (c * x ^ 2 * y * z) := by intros; ring
    have hs3 : ∀ (c x y z : ℚ), c * (a * x) * (a * y) * (b * z) ^ 2 =
        a ^ 2 * b ^ 2 * (c * x * y * z ^ 2) := by intros; ring
    have hs4 : ∀ (c x y z w : ℚ), c * (a * x) * (a * y) * (b * z) * (b * w) =
        a ^ 2 * b ^ 2 * (c * x * y * z * w) := by intros; ring
    have hs5 : ∀ (x y : ℚ), (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (x ^ 2 * y ^ 2) := by
      intros; ring
    simp only [kummerM34_45, hs1, hs2, hs3, hs4, ← mul_add, ← mul_sub]
  have hhom_kummerM44_45 : ∀ (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerM44_45 (fun r => a * k r) (fun r => b * l r) = a ^ 2 * b ^ 2 * kummerM44_45 k l := by
    intro a b k l
    have hs1 : ∀ (c x y : ℚ), c * (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (c * x ^ 2 *
        y ^ 2) := by intros; ring
    have hs2 : ∀ (c x y z : ℚ), c * (a * x) ^ 2 * (b * y) * (b * z) =
        a ^ 2 * b ^ 2 * (c * x ^ 2 * y * z) := by intros; ring
    have hs3 : ∀ (c x y z : ℚ), c * (a * x) * (a * y) * (b * z) ^ 2 =
        a ^ 2 * b ^ 2 * (c * x * y * z ^ 2) := by intros; ring
    have hs4 : ∀ (c x y z w : ℚ), c * (a * x) * (a * y) * (b * z) * (b * w) =
        a ^ 2 * b ^ 2 * (c * x * y * z * w) := by intros; ring
    have hs5 : ∀ (x y : ℚ), (a * x) ^ 2 * (b * y) ^ 2 = a ^ 2 * b ^ 2 * (x ^ 2 * y ^ 2) := by
      intros; ring
    simp only [kummerM44_45, hs1, hs2, hs3, hs4, hs5, ← mul_add, ← mul_sub]
  have hbi_homog : ∀ (i j : Fin 4) (a b : ℚ) (k l : Fin 4 → ℚ),
      kummerBiquad45 i j (fun r => a * k r) (fun r => b * l r) =
      a ^ 2 * b ^ 2 * kummerBiquad45 i j k l := by
    intro i j a b k l
    fin_cases i <;> fin_cases j <;> simp only [kummerBiquad45]
    · exact hhom_kummerM11_45 a b k l
    · exact hhom_kummerM12_45 a b k l
    · exact hhom_kummerM13_45 a b k l
    · exact hhom_kummerM14_45 a b k l
    · exact hhom_kummerM12_45 a b k l
    · exact hhom_kummerM22_45 a b k l
    · exact hhom_kummerM23_45 a b k l
    · exact hhom_kummerM24_45 a b k l
    · exact hhom_kummerM13_45 a b k l
    · exact hhom_kummerM23_45 a b k l
    · exact hhom_kummerM33_45 a b k l
    · exact hhom_kummerM34_45 a b k l
    · exact hhom_kummerM14_45 a b k l
    · exact hhom_kummerM24_45 a b k l
    · exact hhom_kummerM34_45 a b k l
    · exact hhom_kummerM44_45 a b k l
  clear hhom_kummerM11_45 hhom_kummerM12_45 hhom_kummerM13_45 hhom_kummerM14_45 hhom_kummerM22_45
    hhom_kummerM23_45 hhom_kummerM24_45 hhom_kummerM33_45 hhom_kummerM34_45 hhom_kummerM44_45
  have hbi_cast : ∀ (i j : Fin 4) (k l : Fin 4 → ℤ),
      kummerBiquad45 i j (fun r => (k r : ℚ)) (fun r => (l r : ℚ)) =
      ((kummerBiquad45 i j k l : ℤ) : ℚ) := by
    intro i j k l
    fin_cases i <;> fin_cases j <;>
      simp only [kummerBiquad45, kummerM11_45, kummerM12_45, kummerM13_45, kummerM14_45,
        kummerM22_45, kummerM23_45, kummerM24_45, kummerM33_45, kummerM34_45, kummerM44_45] <;>
      push_cast <;> rfl
  have hadd_bd : ∀ {x y A B C : ℤ}, |x| ≤ A * C → |y| ≤ B * C → |x + y| ≤ (A + B) * C := by
    intro x y A B C hx hy
    have := abs_add_le x y
    linarith only [this, hx, hy]
  have hsub_bd : ∀ {x y A B C : ℤ}, |x| ≤ A * C → |y| ≤ B * C → |x - y| ≤ (A + B) * C := by
    intro x y A B C hx hy
    have := abs_sub x y
    linarith only [this, hx, hy]
  have hterm_t5 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    rw [one_mul, abs_mul, abs_pow, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hMk a) 2)
      (pow_le_pow_left₀ (abs_nonneg _) (hMl b) 2) (by positivity) (by positivity)
  have hterm_t1 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    rw [mul_assoc, abs_mul]
    have h1 := hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  have hterm_t2 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have hassoc : c * k a ^ 2 * l b * l d = c * (k a ^ 2 * (l b * l d)) := by ring
    rw [hassoc, abs_mul, abs_mul, abs_pow, abs_mul]
    have hl2 : |l b| * |l d| ≤ Ml ^ 2 := by
      rw [sq]; exact mul_le_mul (hMl b) (hMl d) (abs_nonneg _) hMl_nn
    have hprod : |k a| ^ 2 * (|l b| * |l d|) ≤ Mk ^ 2 * Ml ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hMk a) 2) hl2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hprod (abs_nonneg c)
  have hterm_t3 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have hassoc : c * k a * k b * l d ^ 2 = c * ((k a * k b) * l d ^ 2) := by ring
    rw [hassoc, abs_mul, abs_mul, abs_mul, abs_pow]
    have hk2 : |k a| * |k b| ≤ Mk ^ 2 := by
      rw [sq]; exact mul_le_mul (hMk a) (hMk b) (abs_nonneg _) hMk_nn
    have hprod : (|k a| * |k b|) * |l d| ^ 2 ≤ Mk ^ 2 * Ml ^ 2 :=
      mul_le_mul hk2 (pow_le_pow_left₀ (abs_nonneg _) (hMl d) 2) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hprod (abs_nonneg c)
  have hterm_t4 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have hassoc : c * k a * k b * l d * l e = c * ((k a * k b) * (l d * l e)) := by ring
    rw [hassoc, abs_mul, abs_mul, abs_mul, abs_mul]
    have hk2 : |k a| * |k b| ≤ Mk ^ 2 := by
      rw [sq]; exact mul_le_mul (hMk a) (hMk b) (abs_nonneg _) hMk_nn
    have hl2 : |l d| * |l e| ≤ Ml ^ 2 := by
      rw [sq]; exact mul_le_mul (hMl d) (hMl e) (abs_nonneg _) hMl_nn
    exact mul_le_mul_of_nonneg_left (mul_le_mul hk2 hl2 (by positivity) (by positivity)) (abs_nonneg
        c)
  have hbd_M11 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM11_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    simp only [kummerM11_45]
    have hprod : ∀ a b : Fin 4, |k a * l b| ≤ Mk * Ml := fun a b => by
      rw [abs_mul]; exact mul_le_mul (hMk a) (hMl b) (abs_nonneg _) hMk_nn
    have hbase : |k 0 * l 3 - k 3 * l 0 - 5 * (k 1 * l 2 - k 2 * l 1)| ≤ 12 * (Mk * Ml) := by
      have h1 : |k 0 * l 3 - k 3 * l 0| ≤ 2 * (Mk * Ml) := by
        have := abs_sub (k 0 * l 3) (k 3 * l 0)
        linarith only [this, hprod 0 3, hprod 3 0]
      have h2 : |k 1 * l 2 - k 2 * l 1| ≤ 2 * (Mk * Ml) := by
        have := abs_sub (k 1 * l 2) (k 2 * l 1)
        linarith only [this, hprod 1 2, hprod 2 1]
      have h3 : |5 * (k 1 * l 2 - k 2 * l 1)| ≤ 10 * (Mk * Ml) := by
        rw [abs_mul, show |(5 : ℤ)| = 5 from by norm_num]
        linarith only [h2]
      have h4 := abs_sub (k 0 * l 3 - k 3 * l 0) (5 * (k 1 * l 2 - k 2 * l 1))
      linarith only [h4, h1, h3]
    rw [abs_pow]
    have hsq : |k 0 * l 3 - k 3 * l 0 - 5 * (k 1 * l 2 - k 2 * l 1)| ^ 2 ≤ (12 * (Mk * Ml)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbase 2
    have hnn : 0 ≤ Mk ^ 2 * Ml ^ 2 := by positivity
    nlinarith only [hsq, hnn]
  have hbd_kummerM12_45 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM12_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    have ht1 : ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b => hterm_t1 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    have ht2 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t2 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht3 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t3 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht4 : ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d e => hterm_t4 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have ht5 : ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) :=
      fun a b => hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    have htree :=
        (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd
        (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd
        (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (ht1 (500 : ℤ) 0 1) (ht2 (400 : ℤ) 0 1
        2)) (ht2 (50 : ℤ) 0 2 3)) (ht4 (1000 : ℤ) 0 1 0 1)) (ht4 (400 : ℤ) 0 1 0 2)) (ht3 (250 : ℤ)
        0 1 2)) (ht3 (2 : ℤ) 0 1 3)) (ht4 (400 : ℤ) 0 2 0 1)) (ht4 (50 : ℤ) 0 2 0 3)) (ht4 (250 : ℤ)
        0 2 1 2)) (ht4 (20 : ℤ) 0 2 2 3)) (ht4 (50 : ℤ) 0 3 0 2)) (ht4 (2 : ℤ) 0 3 1 3)) (ht3 (20 :
        ℤ) 0 3 2)) (ht1 (500 : ℤ) 1 0)) (ht2 (10 : ℤ) 1 2 3)) (ht3 (400 : ℤ) 1 2 0)) (ht4 (250 : ℤ)
        1 2 0 2)) (ht4 (10 : ℤ) 1 2 1 3)) (ht4 (2 : ℤ) 1 3 0 3)) (ht4 (10 : ℤ) 1 3 1 2)) (ht2 (250 :
        ℤ) 2 0 1)) (ht2 (20 : ℤ) 2 0 3)) (ht3 (50 : ℤ) 2 3 0)) (ht4 (20 : ℤ) 2 3 0 2)) (ht3 (10 : ℤ)
        2 3 1)) (ht2 (2 : ℤ) 3 0 1))
    refine le_trans htree (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hbd_kummerM13_45 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM13_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    have ht1 : ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b => hterm_t1 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    have ht2 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t2 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht3 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t3 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht4 : ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d e => hterm_t4 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have ht5 : ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) :=
      fun a b => hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    have htree :=
        (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd
        (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd
        (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd
        (hsub_bd (ht1 (-800 : ℤ) 0 0) (ht2 (2500 : ℤ) 0 0 1)) (ht2 (1000 : ℤ) 0 0 2)) (ht2 (100 : ℤ)
        0 0 3)) (ht2 (500 : ℤ) 0 1 2)) (ht1 (200 : ℤ) 0 2)) (ht3 (2500 : ℤ) 0 1 0)) (ht4 (40 : ℤ) 0
        1 0 3)) (ht3 (500 : ℤ) 0 1 1)) (ht4 (200 : ℤ) 0 1 1 2)) (ht3 (1000 : ℤ) 0 2 0)) (ht4 (1250 :
        ℤ) 0 2 0 2)) (ht3 (200 : ℤ) 0 2 1)) (ht4 (50 : ℤ) 0 2 1 3)) (ht3 (250 : ℤ) 0 2 2)) (ht3 (2 :
        ℤ) 0 2 3)) (ht3 (100 : ℤ) 0 3 0)) (ht4 (40 : ℤ) 0 3 0 1)) (ht4 (2 : ℤ) 0 3 2 3)) (ht2 (500 :
        ℤ) 1 0 1)) (ht2 (200 : ℤ) 1 0 2)) (ht3 (500 : ℤ) 1 2 0)) (ht4 (200 : ℤ) 1 2 0 1)) (ht4 (10 :
        ℤ) 1 2 2 3)) (ht4 (50 : ℤ) 1 3 0 2)) (ht4 (2 : ℤ) 1 3 1 3)) (ht1 (200 : ℤ) 2 0)) (ht2 (250 :
        ℤ) 2 0 2)) (ht1 (50 : ℤ) 2 2)) (ht4 (2 : ℤ) 2 3 0 3)) (ht4 (10 : ℤ) 2 3 1 2)) (ht2 (2 : ℤ) 3
        0 2))
    refine le_trans htree (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hbd_kummerM14_45 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM14_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    have ht1 : ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b => hterm_t1 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    have ht2 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t2 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht3 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t3 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht4 : ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d e => hterm_t4 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have ht5 : ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) :=
      fun a b => hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    have htree :=
        (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd
        (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hsub_bd (hsub_bd
        (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd
        (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (ht1 (62500
        : ℤ) 0 0) (ht2 (8000 : ℤ) 0 0 1)) (ht2 (25000 : ℤ) 0 0 2)) (ht2 (1000 : ℤ) 0 0 3)) (ht2 (500
        : ℤ) 0 1 3)) (ht1 (2500 : ℤ) 0 2)) (ht3 (8000 : ℤ) 0 1 0)) (ht4 (25000 : ℤ) 0 1 0 1)) (ht4
        (5000 : ℤ) 0 1 0 2)) (ht4 (1500 : ℤ) 0 1 0 3)) (ht4 (2500 : ℤ) 0 1 1 2)) (ht4 (200 : ℤ) 0 1
        1 3)) (ht3 (25000 : ℤ) 0 2 0)) (ht4 (5000 : ℤ) 0 2 0 1)) (ht4 (5000 : ℤ) 0 2 0 2)) (ht4 (400
        : ℤ) 0 2 0 3)) (ht3 (2500 : ℤ) 0 2 1)) (ht4 (2000 : ℤ) 0 2 1 2)) (ht4 (250 : ℤ) 0 2 2 3))
        (ht3 (1000 : ℤ) 0 3 0)) (ht4 (1500 : ℤ) 0 3 0 1)) (ht4 (400 : ℤ) 0 3 0 2)) (ht3 (2 : ℤ) 0 3
        3)) (ht2 (2500 : ℤ) 1 0 2)) (ht1 (2500 : ℤ) 1 1)) (ht2 (1000 : ℤ) 1 1 2)) (ht4 (2500 : ℤ) 1
        2 0 1)) (ht4 (2000 : ℤ) 1 2 0 2)) (ht3 (1000 : ℤ) 1 2 1)) (ht3 (1250 : ℤ) 1 2 2)) (ht3 (500
        : ℤ) 1 3 0)) (ht4 (200 : ℤ) 1 3 0 1)) (ht4 (10 : ℤ) 1 3 2 3)) (ht1 (2500 : ℤ) 2 0)) (ht2
        (1250 : ℤ) 2 1 2)) (ht2 (100 : ℤ) 2 2 3)) (ht4 (250 : ℤ) 2 3 0 2)) (ht4 (10 : ℤ) 2 3 1 3))
        (ht3 (100 : ℤ) 2 3 2)) (ht2 (2 : ℤ) 3 0 3))
    refine le_trans htree (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hbd_kummerM22_45 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM22_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    have ht1 : ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b => hterm_t1 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    have ht2 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t2 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht3 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t3 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht4 : ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d e => hterm_t4 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have ht5 : ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) :=
      fun a b => hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    have htree :=
        (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd
        (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd (hadd_bd (hsub_bd
        (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd
        (hsub_bd (hsub_bd (hadd_bd (hadd_bd (ht1 (800 : ℤ) 0 0) (ht2 (2500 : ℤ) 0 0 1)) (ht2 (1000 :
        ℤ) 0 0 2)) (ht2 (100 : ℤ) 0 0 3)) (ht2 (500 : ℤ) 0 1 2)) (ht2 (40 : ℤ) 0 1 3)) (ht1 (425 :
        ℤ) 0 2)) (ht3 (2500 : ℤ) 0 1 0)) (ht4 (1000 : ℤ) 0 1 0 2)) (ht3 (500 : ℤ) 0 1 1)) (ht4 (400
        : ℤ) 0 1 1 2)) (ht4 (50 : ℤ) 0 1 2 3)) (ht3 (1000 : ℤ) 0 2 0)) (ht4 (1000 : ℤ) 0 2 0 1))
        (ht4 (800 : ℤ) 0 2 0 2)) (ht4 (50 : ℤ) 0 2 1 3)) (ht3 (250 : ℤ) 0 2 2)) (ht3 (100 : ℤ) 0 3
        0)) (ht4 (50 : ℤ) 0 3 1 2)) (ht4 (4 : ℤ) 0 3 2 3)) (ht2 (500 : ℤ) 1 0 1)) (ht5 1 3)) (ht3
        (500 : ℤ) 1 2 0)) (ht4 (400 : ℤ) 1 2 0 1)) (ht4 (50 : ℤ) 1 2 0 3)) (ht3 (40 : ℤ) 1 3 0))
        (ht4 (50 : ℤ) 1 3 0 2)) (ht3 (10 : ℤ) 1 3 2)) (ht1 (425 : ℤ) 2 0)) (ht2 (250 : ℤ) 2 0 2))
        (ht2 (10 : ℤ) 2 1 3)) (ht1 (50 : ℤ) 2 2)) (ht4 (50 : ℤ) 2 3 0 1)) (ht4 (4 : ℤ) 2 3 0 3))
        (ht5 3 1))
    refine le_trans htree (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hbd_kummerM23_45 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM23_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    have ht1 : ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b => hterm_t1 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    have ht2 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t2 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht3 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t3 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht4 : ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d e => hterm_t4 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have ht5 : ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) :=
      fun a b => hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    have htree :=
        (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd
        (hadd_bd (hsub_bd (hadd_bd (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd
        (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd
        (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (ht1 (-2500 : ℤ) 0 1) (ht2
        (1000 : ℤ) 0 1 2)) (ht2 (100 : ℤ) 0 1 3)) (ht1 (500 : ℤ) 0 2)) (ht2 (80 : ℤ) 0 2 3)) (ht4
        (5000 : ℤ) 0 1 0 1)) (ht4 (1000 : ℤ) 0 1 0 2)) (ht4 (100 : ℤ) 0 1 0 3)) (ht4 (500 : ℤ) 0 1 1
        2)) (ht4 (40 : ℤ) 0 1 1 3)) (ht3 (400 : ℤ) 0 1 2)) (ht4 (1000 : ℤ) 0 2 0 1)) (ht4 (1000 : ℤ)
        0 2 0 2)) (ht4 (80 : ℤ) 0 2 0 3)) (ht3 (500 : ℤ) 0 2 1)) (ht4 (400 : ℤ) 0 2 1 2)) (ht4 (50 :
        ℤ) 0 2 2 3)) (ht4 (100 : ℤ) 0 3 0 1)) (ht4 (80 : ℤ) 0 3 0 2)) (ht3 (40 : ℤ) 0 3 1)) (ht3 (50
        : ℤ) 0 3 2)) (ht1 (2500 : ℤ) 1 0)) (ht2 (500 : ℤ) 1 0 2)) (ht2 (40 : ℤ) 1 0 3)) (ht3 (1000 :
        ℤ) 1 2 0)) (ht4 (500 : ℤ) 1 2 0 1)) (ht4 (400 : ℤ) 1 2 0 2)) (ht3 (2 : ℤ) 1 2 3)) (ht3 (100
        : ℤ) 1 3 0)) (ht4 (40 : ℤ) 1 3 0 1)) (ht4 (2 : ℤ) 1 3 2 3)) (ht1 (500 : ℤ) 2 0)) (ht2 (400 :
        ℤ) 2 0 1)) (ht2 (50 : ℤ) 2 0 3)) (ht3 (80 : ℤ) 2 3 0)) (ht4 (50 : ℤ) 2 3 0 2)) (ht4 (2 : ℤ)
        2 3 1 3)) (ht2 (2 : ℤ) 3 1 2))
    refine le_trans htree (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hbd_kummerM24_45 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM24_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    have ht1 : ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b => hterm_t1 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    have ht2 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t2 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht3 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t3 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht4 : ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d e => hterm_t4 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have ht5 : ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) :=
      fun a b => hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    have htree :=
        (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd
        (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd
        (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd
        (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd
        (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd
        (hsub_bd (hadd_bd (hadd_bd (ht1 (70000 : ℤ) 0 0) (ht2 (82500 : ℤ) 0 0 1)) (ht2 (16000 : ℤ) 0
        0 2)) (ht2 (5000 : ℤ) 0 0 3)) (ht2 (1000 : ℤ) 0 1 3)) (ht1 (5000 : ℤ) 0 2)) (ht3 (82500 : ℤ)
        0 1 0)) (ht4 (8000 : ℤ) 0 1 0 1)) (ht4 (50000 : ℤ) 0 1 0 2)) (ht4 (1000 : ℤ) 0 1 0 3)) (ht3
        (12500 : ℤ) 0 1 1)) (ht4 (5000 : ℤ) 0 1 1 2)) (ht3 (5000 : ℤ) 0 1 2)) (ht4 (400 : ℤ) 0 1 2
        3)) (ht3 (16000 : ℤ) 0 2 0)) (ht4 (50000 : ℤ) 0 2 0 1)) (ht4 (8750 : ℤ) 0 2 0 2)) (ht4 (1000
        : ℤ) 0 2 0 3)) (ht4 (5000 : ℤ) 0 2 1 2)) (ht4 (1250 : ℤ) 0 2 1 3)) (ht3 (4000 : ℤ) 0 2 2))
        (ht3 (5000 : ℤ) 0 3 0)) (ht4 (1000 : ℤ) 0 3 0 1)) (ht4 (1000 : ℤ) 0 3 0 2)) (ht4 (80 : ℤ) 0
        3 0 3)) (ht3 (500 : ℤ) 0 3 1)) (ht4 (400 : ℤ) 0 3 1 2)) (ht4 (50 : ℤ) 0 3 2 3)) (ht2 (12500
        : ℤ) 1 0 1)) (ht2 (500 : ℤ) 1 0 3)) (ht2 (2500 : ℤ) 1 1 2)) (ht2 (200 : ℤ) 1 1 3)) (ht4
        (5000 : ℤ) 1 2 0 1)) (ht4 (5000 : ℤ) 1 2 0 2)) (ht4 (400 : ℤ) 1 2 0 3)) (ht3 (2500 : ℤ) 1 2
        1)) (ht4 (2000 : ℤ) 1 2 1 2)) (ht4 (250 : ℤ) 1 2 2 3)) (ht3 (1000 : ℤ) 1 3 0)) (ht4 (1250 :
        ℤ) 1 3 0 2)) (ht3 (200 : ℤ) 1 3 1)) (ht4 (50 : ℤ) 1 3 1 3)) (ht3 (250 : ℤ) 1 3 2)) (ht3 (2 :
        ℤ) 1 3 3)) (ht1 (5000 : ℤ) 2 0)) (ht2 (5000 : ℤ) 2 0 1)) (ht2 (4000 : ℤ) 2 0 2)) (ht2 (250 :
        ℤ) 2 1 3)) (ht1 (1250 : ℤ) 2 2)) (ht4 (400 : ℤ) 2 3 0 1)) (ht4 (50 : ℤ) 2 3 0 3)) (ht4 (250
        : ℤ) 2 3 1 2)) (ht4 (20 : ℤ) 2 3 2 3)) (ht2 (2 : ℤ) 3 1 3))
    refine le_trans htree (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hbd_kummerM33_45 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM33_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    have ht1 : ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b => hterm_t1 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    have ht2 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t2 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht3 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t3 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht4 : ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d e => hterm_t4 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have ht5 : ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) :=
      fun a b => hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    have htree :=
        (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd
        (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd
        (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (ht1 (400 : ℤ) 0 1) (ht2 (2500 : ℤ) 0 1 2))
        (ht2 (100 : ℤ) 0 2 3)) (ht4 (800 : ℤ) 0 1 0 1)) (ht4 (2500 : ℤ) 0 1 0 2)) (ht4 (100 : ℤ) 0 1
        1 3)) (ht3 (500 : ℤ) 0 1 2)) (ht4 (2500 : ℤ) 0 2 0 1)) (ht4 (100 : ℤ) 0 2 0 3)) (ht4 (500 :
        ℤ) 0 2 1 2)) (ht4 (40 : ℤ) 0 2 1 3)) (ht4 (100 : ℤ) 0 3 0 2)) (ht3 (100 : ℤ) 0 3 1)) (ht4
        (40 : ℤ) 0 3 1 2)) (ht1 (400 : ℤ) 1 0)) (ht2 (100 : ℤ) 1 0 3)) (ht3 (2500 : ℤ) 1 2 0)) (ht4
        (500 : ℤ) 1 2 0 2)) (ht4 (40 : ℤ) 1 2 0 3)) (ht4 (100 : ℤ) 1 3 0 1)) (ht4 (40 : ℤ) 1 3 0 2))
        (ht2 (500 : ℤ) 2 0 1)) (ht5 2 3)) (ht3 (100 : ℤ) 2 3 0)) (ht4 (2 : ℤ) 2 3 2 3)) (ht5 3 2))
    refine le_trans htree (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hbd_kummerM34_45 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM34_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    have ht1 : ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b => hterm_t1 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    have ht2 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t2 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht3 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t3 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht4 : ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d e => hterm_t4 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have ht5 : ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) :=
      fun a b => hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    have htree :=
        (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd
        (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd
        (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd
        (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd
        (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd
        (ht1 (-100000 : ℤ) 0 0) (ht2 (70000 : ℤ) 0 0 1)) (ht2 (82500 : ℤ) 0 0 2)) (ht2 (1600 : ℤ) 0
        0 3)) (ht2 (2500 : ℤ) 0 1 3)) (ht1 (12500 : ℤ) 0 2)) (ht3 (70000 : ℤ) 0 1 0)) (ht4 (20000 :
        ℤ) 0 1 0 1)) (ht4 (8000 : ℤ) 0 1 0 2)) (ht4 (5000 : ℤ) 0 1 0 3)) (ht3 (4000 : ℤ) 0 1 1))
        (ht4 (25000 : ℤ) 0 1 1 2)) (ht4 (1000 : ℤ) 0 1 2 3)) (ht3 (82500 : ℤ) 0 2 0)) (ht4 (8000 :
        ℤ) 0 2 0 1)) (ht4 (50000 : ℤ) 0 2 0 2)) (ht4 (1000 : ℤ) 0 2 0 3)) (ht3 (12500 : ℤ) 0 2 1))
        (ht4 (5000 : ℤ) 0 2 1 2)) (ht3 (5000 : ℤ) 0 2 2)) (ht4 (400 : ℤ) 0 2 2 3)) (ht3 (1600 : ℤ) 0
        3 0)) (ht4 (5000 : ℤ) 0 3 0 1)) (ht4 (1000 : ℤ) 0 3 0 2)) (ht4 (300 : ℤ) 0 3 0 3)) (ht4 (500
        : ℤ) 0 3 1 2)) (ht4 (40 : ℤ) 0 3 1 3)) (ht2 (4000 : ℤ) 1 0 1)) (ht2 (12500 : ℤ) 1 0 2)) (ht2
        (500 : ℤ) 1 1 3)) (ht1 (2500 : ℤ) 1 2)) (ht4 (25000 : ℤ) 1 2 0 1)) (ht4 (5000 : ℤ) 1 2 0 2))
        (ht4 (500 : ℤ) 1 2 0 3)) (ht4 (2500 : ℤ) 1 2 1 2)) (ht4 (200 : ℤ) 1 2 1 3)) (ht3 (2000 : ℤ)
        1 2 2)) (ht3 (2500 : ℤ) 1 3 0)) (ht4 (40 : ℤ) 1 3 0 3)) (ht3 (500 : ℤ) 1 3 1)) (ht4 (200 :
        ℤ) 1 3 1 2)) (ht1 (12500 : ℤ) 2 0)) (ht2 (5000 : ℤ) 2 0 2)) (ht1 (2500 : ℤ) 2 1)) (ht2 (2000
        : ℤ) 2 1 2)) (ht2 (250 : ℤ) 2 2 3)) (ht4 (1000 : ℤ) 2 3 0 1)) (ht4 (400 : ℤ) 2 3 0 2)) (ht3
        (250 : ℤ) 2 3 2)) (ht3 (2 : ℤ) 2 3 3)) (ht2 (2 : ℤ) 3 2 3))
    refine le_trans htree (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hbd_kummerM44_45 : ∀ (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerM44_45 k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro k l Mk Ml hMk_nn hMl_nn hMk hMl
    have ht1 : ∀ (c : ℤ) (a b : Fin 4), |c * k a ^ 2 * l b ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b => hterm_t1 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b
    have ht2 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a ^ 2 * l b * l d| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t2 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht3 : ∀ (c : ℤ) (a b d : Fin 4), |c * k a * k b * l d ^ 2| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d => hterm_t3 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d
    have ht4 : ∀ (c : ℤ) (a b d e : Fin 4), |c * k a * k b * l d * l e| ≤ |c| * (Mk ^ 2 * Ml ^ 2) :=
      fun c a b d e => hterm_t4 k l Mk Ml hMk_nn hMl_nn hMk hMl c a b d e
    have ht5 : ∀ (a b : Fin 4), |k a ^ 2 * l b ^ 2| ≤ (1 : ℤ) * (Mk ^ 2 * Ml ^ 2) :=
      fun a b => hterm_t5 k l Mk Ml hMk_nn hMl_nn hMk hMl a b
    have htree :=
        (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd
        (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd (hsub_bd
        (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd
        (hsub_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd
        (hadd_bd (hadd_bd (hadd_bd (hadd_bd (hsub_bd (hsub_bd (hadd_bd (hadd_bd (ht1 (1420000 : ℤ) 0
        0) (ht2 (500000 : ℤ) 0 0 1)) (ht2 (350000 : ℤ) 0 0 2)) (ht2 (62500 : ℤ) 0 0 3)) (ht2 (4000 :
        ℤ) 0 1 3)) (ht1 (20000 : ℤ) 0 2)) (ht3 (500000 : ℤ) 0 1 0)) (ht4 (350000 : ℤ) 0 1 0 1)) (ht4
        (412500 : ℤ) 0 1 0 2)) (ht4 (8000 : ℤ) 0 1 0 3)) (ht4 (12500 : ℤ) 0 1 1 3)) (ht3 (62500 : ℤ)
        0 1 2)) (ht3 (350000 : ℤ) 0 2 0)) (ht4 (412500 : ℤ) 0 2 0 1)) (ht4 (80000 : ℤ) 0 2 0 2))
        (ht4 (25000 : ℤ) 0 2 0 3)) (ht4 (5000 : ℤ) 0 2 1 3)) (ht3 (25000 : ℤ) 0 2 2)) (ht3 (62500 :
        ℤ) 0 3 0)) (ht4 (8000 : ℤ) 0 3 0 1)) (ht4 (25000 : ℤ) 0 3 0 2)) (ht4 (1000 : ℤ) 0 3 0 3))
        (ht4 (500 : ℤ) 0 3 1 3)) (ht3 (2500 : ℤ) 0 3 2)) (ht1 (10000 : ℤ) 1 1)) (ht2 (62500 : ℤ) 1 1
        2)) (ht2 (2500 : ℤ) 1 2 3)) (ht3 (62500 : ℤ) 1 2 1)) (ht4 (25000 : ℤ) 1 2 1 2)) (ht4 (2500 :
        ℤ) 1 2 1 3)) (ht3 (12500 : ℤ) 1 2 2)) (ht4 (2000 : ℤ) 1 2 2 3)) (ht3 (4000 : ℤ) 1 3 0)) (ht4
        (12500 : ℤ) 1 3 0 1)) (ht4 (5000 : ℤ) 1 3 0 2)) (ht4 (500 : ℤ) 1 3 0 3)) (ht4 (2500 : ℤ) 1 3
        1 2)) (ht3 (1000 : ℤ) 1 3 2)) (ht1 (20000 : ℤ) 2 0)) (ht2 (62500 : ℤ) 2 0 1)) (ht2 (25000 :
        ℤ) 2 0 2)) (ht2 (2500 : ℤ) 2 0 3)) (ht2 (12500 : ℤ) 2 1 2)) (ht2 (1000 : ℤ) 2 1 3)) (ht1
        (10625 : ℤ) 2 2)) (ht3 (2500 : ℤ) 2 3 1)) (ht4 (2000 : ℤ) 2 3 1 2)) (ht4 (250 : ℤ) 2 3 2 3))
        (ht5 3 3))
    refine le_trans htree (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hbi_abs_le : ∀ (i j : Fin 4) (k l : Fin 4 → ℤ) (Mk Ml : ℤ), 0 ≤ Mk → 0 ≤ Ml →
      (∀ r, |k r| ≤ Mk) → (∀ r, |l r| ≤ Ml) →
      |kummerBiquad45 i j k l| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) := by
    intro i j k l Mk Ml hMk_nn hMl_nn hMk hMl
    fin_cases i <;> fin_cases j <;> simp only [kummerBiquad45]
    · exact hbd_M11 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM12_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM13_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM14_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM12_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM22_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM23_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM24_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM13_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM23_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM33_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM34_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM14_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM24_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM34_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
    · exact hbd_kummerM44_45 k l Mk Ml hMk_nn hMl_nn hMk hMl
  clear hbd_M11 hbd_kummerM12_45 hbd_kummerM13_45 hbd_kummerM14_45 hbd_kummerM22_45
    hbd_kummerM23_45 hbd_kummerM24_45 hbd_kummerM33_45 hbd_kummerM34_45 hbd_kummerM44_45
    hadd_bd hsub_bd hterm_t1 hterm_t2 hterm_t3 hterm_t4 hterm_t5
  have hconj2 : ∀ (k l u v : Fin 4 → ℚ), k ≠ 0 → l ≠ 0 → u ≠ 0 → v ≠ 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧
        ∀ i j : Fin 4,
          kummerBiquad45 i j k l =
            lam * (if i = j then u i * v i else u i * v j + u j * v i)) →
      naiveKummerHeight45 u + naiveKummerHeight45 v ≤
        2 * naiveKummerHeight45 k + 2 * naiveKummerHeight45 l + 24 * Real.log 2 := by
    intro k l u v hk hl hu hv ⟨lam, hlam, hbi⟩
    obtain ⟨kp, αk, hαk, hkgcd, hkmax_pos, hkeq, hkht⟩ := hprim_rep k hk
    obtain ⟨lp, αl, hαl, hlgcd, hlmax_pos, hleq, hlht⟩ := hprim_rep l hl
    obtain ⟨up, αu, hαu, hugcd, humax_pos, hueq, huht⟩ := hprim_rep u hu
    obtain ⟨vp, αv, hαv, hvgcd, hvmax_pos, hveq, hvht⟩ := hprim_rep v hv
    set μ : ℚ := lam * αu * αv / (αk ^ 2 * αl ^ 2)
    have hμ_ne : μ ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero hlam hαu) hαv)
        (mul_ne_zero (pow_ne_zero 2 hαk) (pow_ne_zero 2 hαl))
    let symZ : Fin 4 → Fin 4 → ℤ := fun i j =>
      if i = j then up i * vp i else up i * vp j + up j * vp i
    have hbi_int : ∀ i j : Fin 4,
        (μ.den : ℤ) * kummerBiquad45 i j kp lp = μ.num * symZ i j := by
      intro i j
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [← hbi_cast i j kp lp]
      have h1 := hbi i j
      have hkfun : k = fun r => αk * (kp r : ℚ) := funext hkeq
      have hlfun : l = fun r => αl * (lp r : ℚ) := funext hleq
      rw [hkfun, hlfun, hbi_homog] at h1
      have hsym : (if i = j then u i * v i else u i * v j + u j * v i) =
          αu * αv * (symZ i j : ℚ) := by
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, symZ, hueq, hveq, Int.cast_mul]; ring
        · simp only [hij, ↓reduceIte, symZ, hueq, hveq, Int.cast_add, Int.cast_mul]; ring
      rw [hsym] at h1
      have hden_ne : αk ^ 2 * αl ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hαk) (pow_ne_zero 2 hαl)
      have hrat := Rat.mul_den_eq_num μ
      have hq : kummerBiquad45 i j (fun r => (kp r : ℚ)) (fun r => (lp r : ℚ)) =
          μ * (symZ i j : ℚ) := by
        simp only [μ]
        field_simp [hden_ne]
        linarith only [h1]
      rw [hq]
      calc (μ.den : ℚ) * (μ * (symZ i j : ℚ))
          = (μ * (μ.den : ℚ)) * (symZ i j : ℚ) := by ring
        _ = (μ.num : ℚ) * (symZ i j : ℚ) := by rw [hrat]
    have hμ_den1 : μ.den = 1 := by
      by_contra hne1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
      have hq_not_num : ¬ (q ∣ μ.num.natAbs) := by
        intro hqn
        have hg := Nat.dvd_gcd hqn hqd
        rw [Nat.Coprime.gcd_eq_one (Rat.reduced μ)] at hg
        exact hq.not_dvd_one hg
      have hq_sym : ∀ i j : Fin 4, (q : ℤ) ∣ symZ i j := by
        intro i j
        have h1 : q ∣ (μ.num * symZ i j).natAbs := by
          rw [← hbi_int i j, Int.natAbs_mul, Int.natAbs_natCast]
          exact dvd_mul_of_dvd_left hqd _
        rw [Int.natAbs_mul] at h1
        exact Int.ofNat_dvd_left.mpr ((hq.dvd_mul.mp h1).resolve_left hq_not_num)
      obtain ⟨i₀, hi₀⟩ := hprime_not_dvd_all up q hq hugcd
      obtain ⟨j₀, hj₀⟩ := hprime_not_dvd_all vp q hq hvgcd
      by_cases hij : i₀ = j₀
      · have hdiag := hq_sym i₀ i₀
        simp only [symZ, ↓reduceIte] at hdiag
        have hnat : q ∣ (up i₀).natAbs * (vp i₀).natAbs := by
          rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdiag
        rcases hq.dvd_mul.mp hnat with h1 | h2
        · exact hi₀ (Int.ofNat_dvd_left.mpr h1)
        · rw [hij] at h2; exact hj₀ (Int.ofNat_dvd_left.mpr h2)
      · have hdiag := hq_sym i₀ i₀
        simp only [symZ, ↓reduceIte] at hdiag
        have hnat : q ∣ (up i₀).natAbs * (vp i₀).natAbs := by
          rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdiag
        have hqvi0 : (q : ℤ) ∣ vp i₀ :=
          Int.ofNat_dvd_left.mpr ((hq.dvd_mul.mp hnat).resolve_left (fun h => hi₀
            (Int.ofNat_dvd_left.mpr h)))
        have hoff := hq_sym i₀ j₀
        simp only [symZ, hij, ↓reduceIte] at hoff
        have hq_prod2 : (q : ℤ) ∣ up j₀ * vp i₀ := dvd_mul_of_dvd_right hqvi0 _
        have hq_prod1 : (q : ℤ) ∣ up i₀ * vp j₀ := by
          have := dvd_sub hoff hq_prod2
          simpa using this
        have hnat2 : q ∣ (up i₀).natAbs * (vp j₀).natAbs := by
          rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hq_prod1
        rcases hq.dvd_mul.mp hnat2 with h1 | h2
        · exact hi₀ (Int.ofNat_dvd_left.mpr h1)
        · exact hj₀ (Int.ofNat_dvd_left.mpr h2)
    have hμ_num_abs : 1 ≤ |μ.num| := by
      have hne : μ.num ≠ 0 := Rat.num_ne_zero.mpr hμ_ne
      have hpos : 0 < μ.num.natAbs := Int.natAbs_pos.mpr hne
      rw [Int.abs_eq_natAbs]; exact_mod_cast hpos
    set Mu : ℤ := (vec4MaxNatAbs45 up : ℤ)
    set Mv : ℤ := (vec4MaxNatAbs45 vp : ℤ)
    set Mk : ℤ := (vec4MaxNatAbs45 kp : ℤ)
    set Ml : ℤ := (vec4MaxNatAbs45 lp : ℤ)
    obtain ⟨i₀, hi₀⟩ := hex_max_coord up
    obtain ⟨j₀, hj₀⟩ := hex_max_coord vp
    have harch : ∃ i j : Fin 4, Mu * Mv ≤ 2 * |symZ i j| := by
      by_cases hij : i₀ = j₀
      · refine ⟨i₀, i₀, ?_⟩
        simp only [symZ, ↓reduceIte, abs_mul]
        rw [hi₀, hij, hj₀]
        have hnn : 0 ≤ Mu * Mv := by positivity
        linarith only [hnn]
      · by_cases hsmall : 2 * |up j₀ * vp i₀| ≤ Mu * Mv
        · refine ⟨i₀, j₀, ?_⟩
          simp only [symZ, hij, ↓reduceIte]
          have htri : |up i₀ * vp j₀| - |up j₀ * vp i₀| ≤ |up i₀ * vp j₀ + up j₀ * vp i₀| := by
            have := abs_sub_abs_le_abs_sub (up i₀ * vp j₀) (-(up j₀ * vp i₀))
            simpa [sub_neg_eq_add, abs_neg] using this
          have hprod : |up i₀ * vp j₀| = Mu * Mv := by rw [abs_mul, hi₀, hj₀]
          linarith only [htri, hprod, hsmall]
        · push Not at hsmall
          by_cases hc1 : Mu * Mv ≤ 2 * (|up j₀| * Mv)
          · refine ⟨j₀, j₀, ?_⟩
            simp only [symZ, ↓reduceIte, abs_mul, hj₀]
            exact hc1
          · push Not at hc1
            refine ⟨i₀, i₀, ?_⟩
            simp only [symZ, ↓reduceIte, abs_mul, hi₀]
            by_contra hc2
            push Not at hc2
            have h1 : 0 ≤ 2 * (|up j₀| * Mv) := by positivity
            have h2 : 0 ≤ 2 * (Mu * |vp i₀|) := by positivity
            have h3 : (2 * (|up j₀| * Mv)) * (2 * (Mu * |vp i₀|)) < (Mu * Mv) * (Mu * Mv) :=
              mul_lt_mul'' hc1 hc2 h1 h2
            have h4 : (2 * (|up j₀| * Mv)) * (2 * (Mu * |vp i₀|)) =
                2 * (2 * |up j₀ * vp i₀|) * (Mu * Mv) := by rw [abs_mul]; ring
            have hMuMv_pos : 0 < Mu * Mv := by
              have hu1 : (1 : ℤ) ≤ Mu := by dsimp only [Mu]; exact_mod_cast humax_pos
              have hv1 : (1 : ℤ) ≤ Mv := by dsimp only [Mv]; exact_mod_cast hvmax_pos
              nlinarith only [hu1, hv1]
            nlinarith only [h3, h4, hsmall, hMuMv_pos]
    obtain ⟨ib, jb, hib⟩ := harch
    have hbi_eq : kummerBiquad45 ib jb kp lp = μ.num * symZ ib jb := by
      have := hbi_int ib jb; rw [hμ_den1] at this; simpa using this
    have hbi_lo : Mu * Mv ≤ 2 * |kummerBiquad45 ib jb kp lp| := by
      rw [hbi_eq, abs_mul]
      have h1 : |symZ ib jb| ≤ |μ.num| * |symZ ib jb| :=
        le_mul_of_one_le_left (abs_nonneg _) hμ_num_abs
      linarith only [hib, h1]
    have hbi_hi : |kummerBiquad45 ib jb kp lp| ≤ 5042876 * (Mk ^ 2 * Ml ^ 2) :=
      hbi_abs_le ib jb kp lp Mk Ml (by positivity) (by positivity)
        (hcoord_le_max kp) (hcoord_le_max lp)
    have hmain_int : Mu * Mv ≤ (2 : ℤ) ^ 24 * Mk ^ 2 * Ml ^ 2 := by
      have hnn : 0 ≤ Mk ^ 2 * Ml ^ 2 := by positivity
      nlinarith only [hbi_lo, hbi_hi, hnn]
    have hmain_real : ((vec4MaxNatAbs45 up : ℝ) * (vec4MaxNatAbs45 vp : ℝ)) ≤
        (2 : ℝ) ^ 24 * (vec4MaxNatAbs45 kp : ℝ) ^ 2 * (vec4MaxNatAbs45 lp : ℝ) ^ 2 := by
      dsimp only [Mu, Mv, Mk, Ml] at hmain_int
      exact_mod_cast hmain_int
    have hu_pos : (0 : ℝ) < (vec4MaxNatAbs45 up : ℝ) := by exact_mod_cast humax_pos
    have hv_pos : (0 : ℝ) < (vec4MaxNatAbs45 vp : ℝ) := by exact_mod_cast hvmax_pos
    have hk_pos : (0 : ℝ) < (vec4MaxNatAbs45 kp : ℝ) := by exact_mod_cast hkmax_pos
    have hl_pos : (0 : ℝ) < (vec4MaxNatAbs45 lp : ℝ) := by exact_mod_cast hlmax_pos
    have hlog := Real.log_le_log (mul_pos hu_pos hv_pos) hmain_real
    rw [Real.log_mul (ne_of_gt hu_pos) (ne_of_gt hv_pos),
        Real.log_mul (mul_ne_zero (pow_ne_zero 24 (by norm_num)) (pow_ne_zero 2 (ne_of_gt hk_pos)))
          (pow_ne_zero 2 (ne_of_gt hl_pos)),
        Real.log_mul (pow_ne_zero 24 (by norm_num)) (pow_ne_zero 2 (ne_of_gt hk_pos)),
        Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    rw [huht, hvht, hkht, hlht]
    push_cast at hlog
    linarith only [hlog]
  have hdup_prim_int : ∀ (k w : Fin 4 → ℚ), k ≠ 0 → w ≠ 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧ kummerDup45 k = fun i => lam * w i) →
      ∃ (kp wp : Fin 4 → ℤ) (g : ℤ),
        g ≠ 0 ∧ vec4Gcd45 kp = 1 ∧ vec4Gcd45 wp = 1 ∧
        1 ≤ vec4MaxNatAbs45 kp ∧ 1 ≤ vec4MaxNatAbs45 wp ∧
        (∀ i : Fin 4, kummerDup45 kp i = g * wp i) ∧
        (kummerQuartic45 k = 0 → kummerQuartic45 kp = 0) ∧
        naiveKummerHeight45 k = Real.log ((vec4MaxNatAbs45 kp : ℕ) : ℝ) ∧
        naiveKummerHeight45 w = Real.log ((vec4MaxNatAbs45 wp : ℕ) : ℝ) := by
    intro k w hk hw ⟨lam, hlam, hdup⟩
    obtain ⟨kp, αk, hαk, hkgcd, hkmax_pos, hkeq, hkht⟩ := hprim_rep k hk
    obtain ⟨wp, αw, hαw, hwgcd, hwmax_pos, hweq, hwht⟩ := hprim_rep w hw
    set μ : ℚ := lam * αw / αk ^ 4
    have hμ_ne : μ ≠ 0 := div_ne_zero (mul_ne_zero hlam hαw) (pow_ne_zero 4 hαk)
    have hdup_int : ∀ i : Fin 4, (μ.den : ℤ) * kummerDup45 kp i = μ.num * wp i := by
      intro i
      apply Int.cast_injective (α := ℚ)
      push_cast
      have hkfun : k = fun r => αk * (kp r : ℚ) := funext hkeq
      have h1 := congrFun hdup i
      simp only [kummerDup45] at h1 ⊢
      rw [← hbi_cast i 3 kp kp]
      rw [hkfun, hbi_homog, hweq i] at h1
      have hα4 : αk ^ 4 ≠ 0 := pow_ne_zero 4 hαk
      have hrat := Rat.mul_den_eq_num μ
      have hq : kummerBiquad45 i 3 (fun r => (kp r : ℚ)) (fun r => (kp r : ℚ)) = μ * (wp i : ℚ) :=
          by
        simp only [μ]
        field_simp [hα4]
        linarith only [h1]
      rw [hq]
      calc (μ.den : ℚ) * (μ * (wp i : ℚ))
          = (μ * (μ.den : ℚ)) * (wp i : ℚ) := by ring
        _ = (μ.num : ℚ) * (wp i : ℚ) := by rw [hrat]
    have hμ_den1 : μ.den = 1 := by
      by_contra hne1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
      have hq_not_num : ¬ (q ∣ μ.num.natAbs) := by
        intro hqn
        have hg := Nat.dvd_gcd hqn hqd
        rw [Nat.Coprime.gcd_eq_one (Rat.reduced μ)] at hg
        exact hq.not_dvd_one hg
      obtain ⟨i₀, hi₀⟩ := hprime_not_dvd_all wp q hq hwgcd
      have h1 : q ∣ (μ.num * wp i₀).natAbs := by
        rw [← hdup_int i₀, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_of_dvd_left hqd _
      rw [Int.natAbs_mul] at h1
      exact hi₀ (Int.ofNat_dvd_left.mpr ((hq.dvd_mul.mp h1).resolve_left hq_not_num))
    refine ⟨kp, wp, μ.num, Rat.num_ne_zero.mpr hμ_ne, hkgcd, hwgcd, hkmax_pos, hwmax_pos, ?_, ?_,
        hkht, hwht⟩
    · intro i
      have := hdup_int i; rw [hμ_den1] at this; simpa using this
    · intro hK0
      have hkfun : k = fun r => αk * (kp r : ℚ) := funext hkeq
      rw [hkfun, hK_homog, hK_cast] at hK0
      have hK_q : ((kummerQuartic45 kp : ℤ) : ℚ) = 0 :=
        (mul_eq_zero.mp hK0).resolve_left (pow_ne_zero 4 hαk)
      exact Int.cast_injective (α := ℚ) (by simpa using hK_q)
  have hconj3 : ∀ (k w : Fin 4 → ℚ), k ≠ 0 → w ≠ 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧ kummerDup45 k = fun i => lam * w i) →
      naiveKummerHeight45 w ≤ 4 * naiveKummerHeight45 k + 23 * Real.log 2 := by
    intro k w hk hw hdup
    obtain ⟨kp, wp, g, hg_ne, _, _, hkmax_pos, hwmax_pos, hgw, _, hkht, hwht⟩ :=
      hdup_prim_int k w hk hw hdup
    set Mk : ℤ := (vec4MaxNatAbs45 kp : ℤ)
    set Mw : ℤ := (vec4MaxNatAbs45 wp : ℤ)
    obtain ⟨iw, hiw⟩ := hex_max_coord wp
    have hg_abs : 1 ≤ |g| := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Int.natAbs_pos.mpr hg_ne
    have hlo : Mw ≤ |kummerDup45 kp iw| := by
      rw [hgw iw, abs_mul, hiw]
      exact le_mul_of_one_le_left (by positivity) hg_abs
    have hhi : |kummerDup45 kp iw| ≤ 5042876 * (Mk ^ 2 * Mk ^ 2) :=
      hbi_abs_le iw 3 kp kp Mk Mk (by positivity) (by positivity)
        (hcoord_le_max kp) (hcoord_le_max kp)
    have hmain_int : Mw ≤ (2 : ℤ) ^ 23 * Mk ^ 4 := by
      have hnn : 0 ≤ Mk ^ 4 := by positivity
      have h4 : Mk ^ 2 * Mk ^ 2 = Mk ^ 4 := by ring
      rw [h4] at hhi
      nlinarith only [hlo, hhi, hnn]
    have hmain_real : (vec4MaxNatAbs45 wp : ℝ) ≤ (2 : ℝ) ^ 23 * (vec4MaxNatAbs45 kp : ℝ) ^ 4 := by
      dsimp only [Mw, Mk] at hmain_int
      exact_mod_cast hmain_int
    have hw_pos : (0 : ℝ) < (vec4MaxNatAbs45 wp : ℝ) := by exact_mod_cast hwmax_pos
    have hk_pos : (0 : ℝ) < (vec4MaxNatAbs45 kp : ℝ) := by exact_mod_cast hkmax_pos
    have hlog := Real.log_le_log hw_pos hmain_real
    rw [Real.log_mul (pow_ne_zero 23 (by norm_num)) (pow_ne_zero 4 (ne_of_gt hk_pos)),
        Real.log_pow, Real.log_pow] at hlog
    rw [hwht, hkht]
    push_cast at hlog
    linarith only [hlog]
  clear hbi_abs_le hbi_homog hbi_cast hK_homog hK_cast hprim_rep hclear_eq hdiv_scale hmax_mul
    hgcd_mul hprime_not_dvd_all
  have hEval1Z_of_isZero : ∀ d p x y, hIsZero1 p = true → hEval1Z d p x y = 0 := by
    intro d
    induction d with
    | zero =>
      intro p x y hz
      cases p with
      | nil => rfl
      | cons c cs => simp [hIsZero1] at hz; simp [hEval1Z, hz.1]
    | succ d ih =>
      intro p x y hz
      cases p with
      | nil => rfl
      | cons c cs =>
        simp [hIsZero1] at hz
        simp [hEval1Z, hz.1, ih cs x y hz.2]
  have hEval2Z_of_isZero : ∀ d p x1 x2 x3, hIsZero2 p = true → hEval2Z d p x1 x2 x3 = 0 := by
    intro d
    induction d with
    | zero =>
      intro p x1 x2 x3 hz
      cases p with
      | nil => rfl
      | cons q qs =>
        simp [hIsZero2] at hz
        simp [hEval2Z, layerEvalZ, hEval1Z_of_isZero 0 q x2 x3 hz.1]
    | succ d ih =>
      intro p x1 x2 x3 hz
      cases p with
      | nil => rfl
      | cons q qs =>
        simp only [hIsZero2, Bool.and_eq_true] at hz
        simp only [hEval2Z, layerEvalZ]
        rw [hEval1Z_of_isZero (d + 1) q x2 x3 hz.1]
        change 0 + x1 * hEval2Z d qs x1 x2 x3 = 0
        rw [ih qs x1 x2 x3 hz.2]
        ring
  have hEval3Z_of_isZero : ∀ d p k, hIsZero3 p = true → hEval3Z d p k = 0 := by
    intro d
    induction d with
    | zero =>
      intro p k hz
      cases p with
      | nil => rfl
      | cons q qs =>
        simp [hIsZero3] at hz
        simp [hEval3Z, layerEvalZ, hEval2Z_of_isZero 0 q (k 1) (k 2) (k 3) hz.1]
    | succ d ih =>
      intro p k hz
      cases p with
      | nil => rfl
      | cons q qs =>
        simp only [hIsZero3, Bool.and_eq_true] at hz
        simp only [hEval3Z, layerEvalZ]
        rw [hEval2Z_of_isZero (d + 1) q (k 1) (k 2) (k 3) hz.1]
        change 0 + k 0 * hEval3Z d qs k = 0
        rw [ih qs k hz.2]
        ring
  have hEval1Z_add : ∀ d p q x y, hEval1Z d (hAdd1 p q) x y = hEval1Z d p x y + hEval1Z d q x y :=
      by
    intro d
    induction d with
    | zero =>
      intro p q x y
      cases p <;> cases q <;> simp [hAdd1, hEval1Z]
    | succ d ih =>
      intro p q x y
      cases p <;> cases q <;> (simp [hAdd1, hEval1Z, ih]; try ring)
  have hEval1Z_scale : ∀ d c p x y, hEval1Z d (hScale1 c p) x y = c * hEval1Z d p x y := by
    intro d
    induction d with
    | zero =>
      intro c p x y
      cases p <;> simp [hScale1, hEval1Z]
    | succ d ih =>
      intro c p x y
      cases p with
      | nil => simp [hScale1, hEval1Z]
      | cons a as =>
        simp only [hScale1, List.map_cons, hEval1Z]
        change c * a * y ^ (d + 1) + x * hEval1Z d (hScale1 c as) x y = _
        rw [ih]; ring
  have hEval1Z_shift : ∀ k d q x y, hShape1b d q = true →
      hEval1Z (k + d) q x y = y ^ k * hEval1Z d q x y := by
    intro k d
    induction d with
    | zero =>
      intro q x y hsh
      cases q with
      | nil => simp [hEval1Z]
      | cons c cs =>
        cases cs with
        | nil =>
          cases k with
          | zero => simp [hEval1Z]
          | succ k => simp [hEval1Z]; ring
        | cons _ _ => simp [hShape1b] at hsh
    | succ d ih =>
      intro q x y hsh
      cases q with
      | nil => simp [hEval1Z]
      | cons c cs =>
        simp only [hShape1b] at hsh
        have heq_idx : k + (d + 1) = (k + d) + 1 := by omega
        rw [heq_idx]
        simp only [hEval1Z]
        rw [ih cs x y hsh]
        ring
  have hEval1Z_mul : ∀ d₁ d₂ p q x y, hShape1b d₁ p = true → hShape1b d₂ q = true →
      hEval1Z (d₁ + d₂) (hMul1 p q) x y = hEval1Z d₁ p x y * hEval1Z d₂ q x y := by
    intro d₁
    induction d₁ with
    | zero =>
      intro d₂ p q x y hp hq
      cases p with
      | nil => simp [hMul1, hEval1Z]
      | cons a as =>
        cases as with
        | nil =>
          cases q with
          | nil => simp [hMul1, hEval1Z]
          | cons b bs =>
            simp only [Nat.zero_add, hMul1, hEval1Z, hEval1Z_scale]
        | cons _ _ => simp [hShape1b] at hp
    | succ d₁ ih =>
      intro d₂ p q x y hp hq
      cases p with
      | nil => simp [hMul1, hEval1Z]
      | cons a as =>
        cases as with
        | nil =>
          cases q with
          | nil => simp [hMul1, hEval1Z]
          | cons b bs =>
            simp only [hMul1, hEval1Z_scale, hEval1Z_shift (d₁ + 1) d₂ (b :: bs) x y hq, hEval1Z]
            ring
        | cons a' as' =>
          cases q with
          | nil => simp [hMul1, hEval1Z]
          | cons b bs =>
            simp only [hShape1b] at hp
            have hidx : (d₁ + 1) + d₂ = (d₁ + d₂) + 1 := by omega
            simp only [hMul1, hEval1Z_add, hEval1Z_scale]
            rw [hEval1Z_shift (d₁ + 1) d₂ (b :: bs) x y hq, hidx]
            simp only [hEval1Z]
            rw [ih d₂ (a' :: as') (b :: bs) x y hp hq]
            ring
  have hLayerEvalZ_add : ∀ {α : Type} (evalSub : ℕ → α → ℤ) (addSub : α → α → α)
      (_ : ∀ d a b, evalSub d (addSub a b) = evalSub d a + evalSub d b)
      (x : ℤ) (d : ℕ) (p q : List α),
      layerEvalZ evalSub x d (layerAdd addSub p q) =
      layerEvalZ evalSub x d p + layerEvalZ evalSub x d q := by
    intro α evalSub addSub hadd x d
    induction d with
    | zero =>
      intro p q
      cases p <;> cases q <;> simp [layerAdd, layerEvalZ, hadd]
    | succ d ih =>
      intro p q
      cases p <;> cases q <;> (simp [layerAdd, layerEvalZ, hadd, ih]; try ring)
  have hLayerEvalZ_map : ∀ {α : Type} (evalSub : ℕ → α → ℤ) (shapeSub : ℕ → α → Bool)
      (mulSub : α → α → α)
      (_ : ∀ d₁ d₂ a b, shapeSub d₁ a = true → shapeSub d₂ b = true →
        evalSub (d₁ + d₂) (mulSub a b) = evalSub d₁ a * evalSub d₂ b)
      (x : ℤ) (k d₂ : ℕ) (a : α) (q : List α),
      shapeSub k a = true → layerShapeb shapeSub d₂ q = true →
      layerEvalZ evalSub x (k + d₂) (q.map (mulSub a)) =
      evalSub k a * layerEvalZ evalSub x d₂ q := by
    intro α evalSub shapeSub mulSub hmul x k d₂
    induction d₂ with
    | zero =>
      intro a q ha hq
      cases q with
      | nil => simp [layerEvalZ]
      | cons b bs =>
        cases bs with
        | nil =>
          simp only [layerShapeb] at hq
          have hsingle : ∀ m (r : α), layerEvalZ evalSub x m [r] = evalSub m r := by
            intro m r; cases m <;> simp [layerEvalZ]
          simp only [Nat.add_zero, List.map_cons, List.map_nil, hsingle, layerEvalZ]
          exact hmul k 0 a b ha hq
        | cons _ _ => simp [layerShapeb] at hq
    | succ d₂ ih =>
      intro a q ha hq
      cases q with
      | nil => simp [layerEvalZ]
      | cons b bs =>
        simp only [layerShapeb, Bool.and_eq_true] at hq
        have hidx : k + (d₂ + 1) = (k + d₂) + 1 := by omega
        rw [hidx]
        simp only [List.map_cons, layerEvalZ]
        rw [← hidx, hmul k (d₂ + 1) a b ha hq.1, ih a bs ha hq.2]
        ring
  have hLayerEvalZ_mul : ∀ {α : Type} (evalSub : ℕ → α → ℤ) (shapeSub : ℕ → α → Bool)
      (zSub : α) (addSub : α → α → α) (mulSub : α → α → α)
      (_ : ∀ d, evalSub d zSub = 0)
      (_ : ∀ d a b, evalSub d (addSub a b) = evalSub d a + evalSub d b)
      (_ : ∀ d₁ d₂ a b, shapeSub d₁ a = true → shapeSub d₂ b = true →
        evalSub (d₁ + d₂) (mulSub a b) = evalSub d₁ a * evalSub d₂ b)
      (x : ℤ) (d₁ d₂ : ℕ) (p q : List α),
      layerShapeb shapeSub d₁ p = true → layerShapeb shapeSub d₂ q = true →
      layerEvalZ evalSub x (d₁ + d₂) (layerMul zSub addSub mulSub p q) =
      layerEvalZ evalSub x d₁ p * layerEvalZ evalSub x d₂ q := by
    intro α evalSub shapeSub zSub addSub mulSub hz hadd hmul x d₁
    induction d₁ with
    | zero =>
      intro d₂ p q hp hq
      cases p with
      | nil => simp [layerMul, layerEvalZ]
      | cons a as =>
        cases as with
        | nil =>
          cases q with
          | nil => simp [layerMul, layerEvalZ]
          | cons b bs =>
            simp only [layerShapeb] at hp
            simp only [layerMul, layerEvalZ]
            exact hLayerEvalZ_map evalSub shapeSub mulSub hmul x 0 d₂ a (b :: bs) hp hq
        | cons _ _ => simp [layerShapeb] at hp
    | succ d₁ ih =>
      intro d₂ p q hp hq
      cases p with
      | nil => simp [layerMul, layerEvalZ]
      | cons a as =>
        cases as with
        | nil =>
          cases q with
          | nil => simp [layerMul, layerEvalZ]
          | cons b bs =>
            simp only [layerShapeb, Bool.and_eq_true] at hp
            simp only [layerMul, layerEvalZ, mul_zero, add_zero]
            exact hLayerEvalZ_map evalSub shapeSub mulSub hmul x (d₁ + 1) d₂ a (b :: bs) hp.1 hq
        | cons a' as' =>
          cases q with
          | nil => simp [layerMul, layerEvalZ]
          | cons b bs =>
            simp only [layerShapeb, Bool.and_eq_true] at hp
            have hidx : (d₁ + 1) + d₂ = (d₁ + d₂) + 1 := by omega
            simp only [layerMul]
            rw [hLayerEvalZ_add evalSub addSub hadd x ((d₁ + 1) + d₂)]
            rw [hLayerEvalZ_map evalSub shapeSub mulSub hmul x (d₁ + 1) d₂ a (b :: bs) hp.1 hq]
            rw [hidx]
            simp only [layerEvalZ, hz, zero_add]
            rw [ih d₂ (a' :: as') (b :: bs) hp.2 hq]
            ring
  have hEval2Z_add : ∀ d p q x1 x2 x3,
      hEval2Z d (hAdd2 p q) x1 x2 x3 = hEval2Z d p x1 x2 x3 + hEval2Z d q x1 x2 x3 :=
    fun d p q x1 x2 x3 => hLayerEvalZ_add _ hAdd1 (fun d a b => hEval1Z_add d a b x2 x3) x1 d p q
  have hEval2Z_mul : ∀ d₁ d₂ p q x1 x2 x3, hShape2b d₁ p = true → hShape2b d₂ q = true →
      hEval2Z (d₁ + d₂) (hMul2 p q) x1 x2 x3 = hEval2Z d₁ p x1 x2 x3 * hEval2Z d₂ q x1 x2 x3 :=
    fun d₁ d₂ p q x1 x2 x3 hp hq =>
      hLayerEvalZ_mul _ hShape1b [] hAdd1 hMul1 (fun d => by cases d <;> rfl)
        (fun d a b => hEval1Z_add d a b x2 x3)
        (fun d₁ d₂ a b ha hb => hEval1Z_mul d₁ d₂ a b x2 x3 ha hb)
        x1 d₁ d₂ p q hp hq
  have hEval3Z_add : ∀ d p q k,
      hEval3Z d (hAdd3 p q) k = hEval3Z d p k + hEval3Z d q k :=
    fun d p q k => hLayerEvalZ_add _ hAdd2 (fun d a b => hEval2Z_add d a b (k 1) (k 2) (k 3)) (k 0)
      d p q
  have hEval3Z_mul : ∀ d₁ d₂ p q k, hShape3b d₁ p = true → hShape3b d₂ q = true →
      hEval3Z (d₁ + d₂) (hMul3 p q) k = hEval3Z d₁ p k * hEval3Z d₂ q k :=
    fun d₁ d₂ p q k hp hq =>
      hLayerEvalZ_mul _ hShape2b [] hAdd2 hMul2 (fun d => by cases d <;> rfl)
        (fun d a b => hEval2Z_add d a b (k 1) (k 2) (k 3))
        (fun d₁ d₂ a b ha hb => hEval2Z_mul d₁ d₂ a b (k 1) (k 2) (k 3) ha hb)
        (k 0) d₁ d₂ p q hp hq
  have hEval1Z_abs_le : ∀ d p x y M, 0 ≤ M → |x| ≤ M → |y| ≤ M → hShape1b d p = true →
      |hEval1Z d p x y| ≤ (hL1Norm1 p : ℤ) * M ^ d := by
    intro d
    induction d with
    | zero =>
      intro p x y M hM hx hy hp
      cases p with
      | nil => simp [hEval1Z, hL1Norm1]
      | cons c cs =>
        cases cs with
        | nil =>
          simp only [hEval1Z, hL1Norm1, add_zero, pow_zero, mul_one, Int.abs_eq_natAbs]
          exact le_refl _
        | cons _ _ => simp [hShape1b] at hp
    | succ d ih =>
      intro p x y M hM hx hy hp
      cases p with
      | nil => simp [hEval1Z, hL1Norm1]
      | cons c cs =>
        simp only [hShape1b] at hp
        simp only [hEval1Z, hL1Norm1, Nat.cast_add]
        have h1 : |c * y ^ (d + 1)| ≤ (c.natAbs : ℤ) * M ^ (d + 1) := by
          rw [abs_mul, abs_pow, Int.abs_eq_natAbs]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity)
        have h2 : |x * hEval1Z d cs x y| ≤ (hL1Norm1 cs : ℤ) * M ^ (d + 1) := by
          rw [abs_mul]
          have hih := ih cs x y M hM hx hy hp
          have hmul := mul_le_mul hx hih (abs_nonneg _) hM
          calc |x| * |hEval1Z d cs x y| ≤ M * ((hL1Norm1 cs : ℤ) * M ^ d) := hmul
            _ = (hL1Norm1 cs : ℤ) * M ^ (d + 1) := by ring
        calc |c * y ^ (d + 1) + x * hEval1Z d cs x y|
            ≤ |c * y ^ (d + 1)| + |x * hEval1Z d cs x y| := abs_add_le _ _
          _ ≤ (c.natAbs : ℤ) * M ^ (d + 1) + (hL1Norm1 cs : ℤ) * M ^ (d + 1) := add_le_add h1 h2
          _ = ((c.natAbs : ℤ) + (hL1Norm1 cs : ℤ)) * M ^ (d + 1) := by ring
  have hEval2Z_abs_le : ∀ d p x1 x2 x3 M, 0 ≤ M → |x1| ≤ M → |x2| ≤ M → |x3| ≤ M →
      hShape2b d p = true → |hEval2Z d p x1 x2 x3| ≤ (hL1Norm2 p : ℤ) * M ^ d := by
    intro d
    induction d with
    | zero =>
      intro p x1 x2 x3 M hM h1 h2 h3 hp
      cases p with
      | nil => simp [hEval2Z, layerEvalZ, hL1Norm2]
      | cons q qs =>
        cases qs with
        | nil =>
          simp only [hShape2b, layerShapeb] at hp
          simp only [hEval2Z, layerEvalZ, hL1Norm2, add_zero]
          exact hEval1Z_abs_le 0 q x2 x3 M hM h2 h3 hp
        | cons _ _ => simp [hShape2b, layerShapeb] at hp
    | succ d ih =>
      intro p x1 x2 x3 M hM h1 h2 h3 hp
      cases p with
      | nil => simp [hEval2Z, layerEvalZ, hL1Norm2]
      | cons q qs =>
        simp only [hShape2b, layerShapeb, Bool.and_eq_true] at hp
        simp only [hEval2Z, layerEvalZ, hL1Norm2, Nat.cast_add]
        have ha : |hEval1Z (d + 1) q x2 x3| ≤ (hL1Norm1 q : ℤ) * M ^ (d + 1) :=
          hEval1Z_abs_le (d + 1) q x2 x3 M hM h2 h3 hp.1
        have hb : |x1 * layerEvalZ (fun d1 cs => hEval1Z d1 cs x2 x3) x1 d qs| ≤
            (hL1Norm2 qs : ℤ) * M ^ (d + 1) := by
          rw [abs_mul]
          have hih := ih qs x1 x2 x3 M hM h1 h2 h3 hp.2
          have hmul := mul_le_mul h1 hih (abs_nonneg _) hM
          calc |x1| * |layerEvalZ (fun d1 cs => hEval1Z d1 cs x2 x3) x1 d qs|
              ≤ M * ((hL1Norm2 qs : ℤ) * M ^ d) := hmul
            _ = (hL1Norm2 qs : ℤ) * M ^ (d + 1) := by ring
        calc |hEval1Z (d + 1) q x2 x3 + x1 * layerEvalZ (fun d1 cs => hEval1Z d1 cs x2 x3) x1 d qs|
            ≤ |hEval1Z (d + 1) q x2 x3| + |x1 *
              layerEvalZ (fun d1 cs => hEval1Z d1 cs x2 x3) x1 d qs| :=
              abs_add_le _ _
          _ ≤ (hL1Norm1 q : ℤ) * M ^ (d + 1) + (hL1Norm2 qs : ℤ) * M ^ (d + 1) := add_le_add ha hb
          _ = ((hL1Norm1 q : ℤ) + (hL1Norm2 qs : ℤ)) * M ^ (d + 1) := by ring
  have hEval3Z_abs_le : ∀ d p (k : Fin 4 → ℤ) M, 0 ≤ M → (∀ r, |k r| ≤ M) →
      hShape3b d p = true → |hEval3Z d p k| ≤ (hL1Norm3 p : ℤ) * M ^ d := by
    intro d
    induction d with
    | zero =>
      intro p k M hM hk hp
      cases p with
      | nil => simp [hEval3Z, layerEvalZ, hL1Norm3]
      | cons q qs =>
        cases qs with
        | nil =>
          simp only [hShape3b, layerShapeb] at hp
          simp only [hEval3Z, layerEvalZ, hL1Norm3, add_zero]
          exact hEval2Z_abs_le 0 q (k 1) (k 2) (k 3) M hM (hk 1) (hk 2) (hk 3) hp
        | cons _ _ => simp [hShape3b, layerShapeb] at hp
    | succ d ih =>
      intro p k M hM hk hp
      cases p with
      | nil => simp [hEval3Z, layerEvalZ, hL1Norm3]
      | cons q qs =>
        simp only [hShape3b, layerShapeb, Bool.and_eq_true] at hp
        simp only [hEval3Z, layerEvalZ, hL1Norm3, Nat.cast_add]
        have ha : |hEval2Z (d + 1) q (k 1) (k 2) (k 3)| ≤ (hL1Norm2 q : ℤ) * M ^ (d + 1) :=
          hEval2Z_abs_le (d + 1) q (k 1) (k 2) (k 3) M hM (hk 1) (hk 2) (hk 3) hp.1
        have hb : |k 0 * layerEvalZ (fun d2 q => hEval2Z d2 q (k 1) (k 2) (k 3)) (k 0) d qs| ≤
            (hL1Norm3 qs : ℤ) * M ^ (d + 1) := by
          rw [abs_mul]
          have hih := ih qs k M hM hk hp.2
          have hmul := mul_le_mul (hk 0) hih (abs_nonneg _) hM
          calc |k 0| * |layerEvalZ (fun d2 q => hEval2Z d2 q (k 1) (k 2) (k 3)) (k 0) d qs|
              ≤ M * ((hL1Norm3 qs : ℤ) * M ^ d) := hmul
            _ = (hL1Norm3 qs : ℤ) * M ^ (d + 1) := by ring
        calc |hEval2Z (d + 1) q (k 1) (k 2) (k 3) +
              k 0 * layerEvalZ (fun d2 q => hEval2Z d2 q (k 1) (k 2) (k 3)) (k 0) d qs|
            ≤ |hEval2Z (d + 1) q (k 1) (k 2) (k 3)| +
              |k 0 * layerEvalZ (fun d2 q => hEval2Z d2 q (k 1) (k 2) (k 3)) (k 0) d qs| :=
              abs_add_le _ _
          _ ≤ (hL1Norm2 q : ℤ) * M ^ (d + 1) + (hL1Norm3 qs : ℤ) * M ^ (d + 1) := add_le_add ha hb
          _ = ((hL1Norm2 q : ℤ) + (hL1Norm3 qs : ℤ)) * M ^ (d + 1) := by ring
  clear hEval1Z_of_isZero hEval2Z_of_isZero hEval1Z_add hEval1Z_scale hEval1Z_shift hEval1Z_mul
    hLayerEvalZ_add hLayerEvalZ_map hLayerEvalZ_mul hEval2Z_add hEval2Z_mul hEval1Z_abs_le
      hEval2Z_abs_le
  let hpK : HPoly3 := [[[0, 0, 0, 0, 25], [0, 0, -10], [1]], [[0, -4, 0, 250], [0, 50], [0, -400],
      [-500]], [[0, 0, 825], [-40, 500]], [[-100, 1000], [2500]], [[400]]]
  let hpD0 : HPoly3 := [[[0, 0, 0, 200], [0, -20, 0, -2500], [], [0, 2000], [2500]], [[4, 0, 500],
      [0, 0, -4000], [-400, -10000]], [[0, -800, 10000], [-4000, 10000], [25000]], [[-2000, 50000],
      [16000]], [[62500]]]
  let hpD1 : HPoly3 := [[[0, 0, 20, 0, 1250], [4, 0, -1000], [-50, 0, 2000], [400, 5000]], [[0,
      -100, 0, 8000], [0, -900, 20000], [1000, -10000], [-25000]], [[80, -2000, 18750], [-4000,
      100000], [8000]], [[-10000, 32000], [165000]], [[70000]]]
  let hpD2 : HPoly3 := [[[0, 4, 0, -500], [0, 0, 0, 4000], [0, -400, 7500], [-1000]], [[0, 0, -800,
      -10000], [-80, -3000, 10000], [0, 75000], [8000]], [[-300, 2000, -75000], [15000, -16000],
      [-20000]], [[3200, -165000], [-140000]], [[-100000]]]
  let hpD3 : HPoly3 := [[[1, 0, 250, 0, 10625], [0, 0, -6000, -25000], [0, -10000, 25000], [0,
      125000], [10000]], [[0, 0, -5000, 50000], [1000, -10000, 125000], [-25000]], [[1000, -50000,
      120000], [-24000, 825000], [350000]], [[-125000, 700000], [1000000]], [[1420000]]]
  have hbridge_K : ∀ k : Fin 4 → ℤ, hEval3Z 4 hpK k = kummerQuartic45 k := by
    intro k; simp only [hpK, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerQuartic45]; ring
  have hbridge_D0 : ∀ k : Fin 4 → ℤ, hEval3Z 4 hpD0 k = kummerDup45 k 0 := by
    intro k; simp only [hpD0, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerDup45, kummerBiquad45,
      kummerM14_45]; ring
  have hbridge_D1 : ∀ k : Fin 4 → ℤ, hEval3Z 4 hpD1 k = kummerDup45 k 1 := by
    intro k; simp only [hpD1, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerDup45, kummerBiquad45,
      kummerM24_45]; ring
  have hbridge_D2 : ∀ k : Fin 4 → ℤ, hEval3Z 4 hpD2 k = kummerDup45 k 2 := by
    intro k; simp only [hpD2, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerDup45, kummerBiquad45,
      kummerM34_45]; ring
  have hbridge_D3 : ∀ k : Fin 4 → ℤ, hEval3Z 4 hpD3 k = kummerDup45 k 3 := by
    intro k; simp only [hpD3, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, kummerDup45, kummerBiquad45,
      kummerM44_45]; ring
  have hnullst_0 : ∀ (k : Fin 4 → ℤ) (M : ℤ), 0 ≤ M → (∀ r, |k r| ≤ M) →
      ∃ C A0 A1 A2 A3 : ℤ,
        (339427600000 : ℤ) * (k 0) ^ 8 =
          C * kummerQuartic45 k + A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 +
          A2 * kummerDup45 k 2 + A3 * kummerDup45 k 3 ∧
        |A0| + |A1| + |A2| + |A3| ≤ (118451901 : ℤ) * M ^ 4 := by
    intro k M hM hk
    let hpC : HPoly3 := [[[0, 0, 0, 0, 3333750], [-3360, 0, -493500, 4200000], [49350, -840000],
        [-336000, -2100000]], [[0, 166440, -600000, 13237500], [552000, -2908500, 89400000],
        [-8820000, 16644000], [33405000]], [[230400, -13040000, 24297750], [-4610800, 185815000],
        [89040000]], [[-9827000, 23990000], [212575000]], [[-1063304000]]]
    let hpA0 : HPoly3 := [[[0, 0, 0, -25200], [0, 5040, 0, 336000], [0, -67200, 630000],
        [-126000]], [[384, 0, 26640, -240000], [-10368, -288000, 1464000], [-72000, 7110000],
        [768000]], [[-18400, 286400, -270000], [1062000, 539200], [6636000]], [[435200, -4022000],
        [-6008000]], [[-39080000]]]
    let hpA1 : HPoly3 := [[[0, 0, 1470, 0, -102375], [-42, 0, -12600], [315, 0, 147000], [-4200,
        157500]], [[0, -1710, 0, -311700], [0, 2790, -690000], [-88500, -171000], [247500]],
        [[5368, 209000, 557875], [-37600, 2115000], [536800]], [[-36000, 622000], [4686500]],
        [[11939000]]]
    let hpA2 : HPoly3 := [[[0, 0, 0, -8400], [0, -840, 0, 189000], [0, 25200], [0, -252000],
        [-315000]], [[-120, 0, 10200], [-3600, 0, 637200], [-1440, 1020000], [192000]], [[0,
        127760, -80000], [356000, 172000], [150000]], [[221600, -2960000], [160000]], [[-16363000]]]
    let hpA3 : HPoly3 := [[[0, 0, 0, 0, 4200], [0, 0, -1680], [168]], [[0, 480, 0, -15600], [0,
        -8880], [0, 48000], [60000]], [[-1536, 0, -251800], [13760, -444000], [-153600]], [[37600,
        -369600], [-1068000]], [[517760]]]
    let hpNegT : HPoly3 := [[], [], [], [], [], [], [], [], [[-339427600000]]]
    have hz : hIsZero3 (hAdd3 hpNegT
        (hAdd3 (hMul3 hpC hpK)
          (hAdd3 (hMul3 hpA0 hpD0)
            (hAdd3 (hMul3 hpA1 hpD1)
              (hAdd3 (hMul3 hpA2 hpD2) (hMul3 hpA3 hpD3)))))) = true := rfl
    have hev := hEval3Z_of_isZero 8 _ k hz
    have ht : hEval3Z 8 hpNegT k = -(339427600000 : ℤ) * (k 0) ^ 8 := by
      simp only [hpNegT, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, 
          zero_add]
      try ring
    rw [hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, ht] at hev
    rw [hEval3Z_mul 4 4 hpC hpK k rfl rfl,
        hEval3Z_mul 4 4 hpA0 hpD0 k rfl rfl,
        hEval3Z_mul 4 4 hpA1 hpD1 k rfl rfl,
        hEval3Z_mul 4 4 hpA2 hpD2 k rfl rfl,
        hEval3Z_mul 4 4 hpA3 hpD3 k rfl rfl] at hev
    rw [hbridge_K k, hbridge_D0 k, hbridge_D1 k, hbridge_D2 k, hbridge_D3 k] at hev
    have hL0 : hL1Norm3 hpA0 = 69526032 := rfl
    have hL1 : hL1Norm3 hpA1 = 22683845 := rfl
    have hL2 : hL1Norm3 hpA2 = 23245360 := rfl
    have hL3 : hL1Norm3 hpA3 = 2996664 := rfl
    have hB0 := hEval3Z_abs_le 4 hpA0 k M hM hk rfl
    have hB1 := hEval3Z_abs_le 4 hpA1 k M hM hk rfl
    have hB2 := hEval3Z_abs_le 4 hpA2 k M hM hk rfl
    have hB3 := hEval3Z_abs_le 4 hpA3 k M hM hk rfl
    rw [hL0] at hB0; rw [hL1] at hB1; rw [hL2] at hB2; rw [hL3] at hB3
    refine ⟨hEval3Z 4 hpC k, hEval3Z 4 hpA0 k, hEval3Z 4 hpA1 k, hEval3Z 4 hpA2 k,
        hEval3Z 4 hpA3 k, ?_, ?_⟩
    · linarith only [hev]
    · push_cast at hB0 hB1 hB2 hB3
      linarith only [hB0, hB1, hB2, hB3]
  have hnullst_1 : ∀ (k : Fin 4 → ℤ) (M : ℤ), 0 ≤ M → (∀ r, |k r| ≤ M) →
      ∃ C A0 A1 A2 A3 : ℤ,
        (1697138000000 : ℤ) * (k 1) ^ 8 =
          C * kummerQuartic45 k + A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 +
          A2 * kummerDup45 k 2 + A3 * kummerDup45 k 3 ∧
        |A0| + |A1| + |A2| + |A3| ≤ (46447553125 : ℤ) * M ^ 4 := by
    intro k M hM hk
    let hpC : HPoly3 := [[[0, 0, 0, 0, -655331250], [-3463200, -3840000, 2104060500, -782400000],
        [29157150, 194720000, 1536000000], [-720240000, -23411500000], [-8726820000]], [[3360000,
        204813000, -114240000, -17803012500], [1296000, 2326657500, -10632000000], [-5019100000,
        39493140000], [6698625000]], [[302400000, -3481800000, -38583431250], [4084242000,
        -68875125000], [34094000000]], [[-12000135000, 44539950000], [-196711125000]],
        [[187124700000]]]
    let hpA0 : HPoly3 := [[[0, 0, 0, -17430000, -27825000], [113280, 3075600, -5070000, 504540000],
        [-271000, -2537600, 120870000], [-34262000, -459920000], [714900000]], [[191520, -84000,
        54894000, -278250000], [-7236480, -181470000, 1609320000], [24040000, 2678750000],
        [304780000]], [[4082400, 340872000, -109725000], [20550000, 487812000], [-2426700000]],
        [[49476000, -2723910000], [2007420000]], [[-1064700000]]]
    let hpA1 : HPoly3 := [[[0, 0, -160650, -8820000, -1351875], [2862, 550800, -37575000,
        159150000], [1880775, 10660000, -649000], [19387000, -44072500], [153520000]], [[-129360,
        -2586150, -14910000, 757417500], [-3372000, -41530050, -249990000], [35009500, -168175000],
        [395837500]], [[1877400, 93849000, 3154449375], [-82620000, -1382925000], [-1416096000]],
        [[252840000, 1622670000], [4643152500]], [[-3883005000]]]
    let hpA2 : HPoly3 := [[[0, -15120, -168000, -5292000, -18900000], [4800, 508680, 5280000,
        188895000], [-40000, 26630000, -25350000], [-9440000, -367460000], [-63415000]], [[-7560,
        369600, 25053000, -113400000], [-2384400, -30300000, 366138000], [48618400, 251340000],
        [162480000]], [[462000, 167706000, -238140000], [13236000, -673980000], [-1790450000]],
        [[175980000, -2074800000], [-382080000]], [[-2546775000]]]
    let hpA3 : HPoly3 := [[[0, 0, 60480, 672000, 1701000], [0, -19200, -1449360, -12312000],
        [-11448, 222400, 24688000], [-3916800, 7880000], [-9011200]], [[0, 30240, 1108800,
        -56574000], [64320, -3366000, 22680000], [5128000, 54659200], [-78004000]], [[-766080,
        -5544000, -345387000], [22042560, 180684000], [79712000]], [[-8248800, -424536000],
        [-410460000]], [[6216000]]]
    let hpNegT : HPoly3 := [[[], [], [], [], [], [], [], [], [-1697138000000]]]
    have hz : hIsZero3 (hAdd3 hpNegT
        (hAdd3 (hMul3 hpC hpK)
          (hAdd3 (hMul3 hpA0 hpD0)
            (hAdd3 (hMul3 hpA1 hpD1)
              (hAdd3 (hMul3 hpA2 hpD2) (hMul3 hpA3 hpD3)))))) = true := rfl
    have hev := hEval3Z_of_isZero 8 _ k hz
    have ht : hEval3Z 8 hpNegT k = -(1697138000000 : ℤ) * (k 1) ^ 8 := by
      simp only [hpNegT, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, mul_zero, add_zero,
          zero_add]
      try ring
    rw [hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, ht] at hev
    rw [hEval3Z_mul 4 4 hpC hpK k rfl rfl,
        hEval3Z_mul 4 4 hpA0 hpD0 k rfl rfl,
        hEval3Z_mul 4 4 hpA1 hpD1 k rfl rfl,
        hEval3Z_mul 4 4 hpA2 hpD2 k rfl rfl,
        hEval3Z_mul 4 4 hpA3 hpD3 k rfl rfl] at hev
    rw [hbridge_K k, hbridge_D0 k, hbridge_D1 k, hbridge_D2 k, hbridge_D3 k] at hev
    have hL0 : hL1Norm3 hpA0 = 16265077880 := rfl
    have hL1 : hL1Norm3 hpA1 = 18640221797 := rfl
    have hL2 : hL1Norm3 hpA2 = 9775098560 := rfl
    have hL3 : hL1Norm3 hpA3 = 1767154888 := rfl
    have hB0 := hEval3Z_abs_le 4 hpA0 k M hM hk rfl
    have hB1 := hEval3Z_abs_le 4 hpA1 k M hM hk rfl
    have hB2 := hEval3Z_abs_le 4 hpA2 k M hM hk rfl
    have hB3 := hEval3Z_abs_le 4 hpA3 k M hM hk rfl
    rw [hL0] at hB0; rw [hL1] at hB1; rw [hL2] at hB2; rw [hL3] at hB3
    refine ⟨hEval3Z 4 hpC k, hEval3Z 4 hpA0 k, hEval3Z 4 hpA1 k, hEval3Z 4 hpA2 k,
        hEval3Z 4 hpA3 k, ?_, ?_⟩
    · linarith only [hev]
    · push_cast at hB0 hB1 hB2 hB3
      linarith only [hB0, hB1, hB2, hB3]
  have hnullst_2 : ∀ (k : Fin 4 → ℤ) (M : ℤ), 0 ≤ M → (∀ r, |k r| ≤ M) →
      ∃ C A0 A1 A2 A3 : ℤ,
        (10607112500 : ℤ) * (k 2) ^ 8 =
          C * kummerQuartic45 k + A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 +
          A2 * kummerDup45 k 2 + A3 * kummerDup45 k 3 ∧
        |A0| + |A1| + |A2| + |A3| ≤ (26617236122 : ℤ) * M ^ 4 := by
    intro k M hM hk
    let hpC : HPoly3 := [[[0, 0, 0, 0, 993485500], [1576960, -27791000, -81506600, -1740135000],
        [-12250700, 586290000, -2273600000], [201016000, -227900000], [518500000]], [[1657000,
        -32014480, 436297000, 2011885000], [-111874800, 211833000, -4025050000], [1330620000,
        -11411948000], [-9004930000]], [[-35945200, 424790000, 10644194500], [1325668000,
        8663510000], [-29103720000]], [[-3383790000, 63123520000], [11127250000]], [[103118420000]]]
    let hpA0 : HPoly3 := [[[0, 0, 0, -4132800, 102221250], [83552, 345600, -21944500, 28380000],
        [-654350, 9432480, -113664000], [14912000, 81016000], [-5250000]], [[0, -891400, 4130080,
        25792500], [529920, -104143100, 928976000], [11110400, 28220000], [-638169000]], [[3658240,
        -52093600, -201278750], [-186922000, 3288575400], [444988000]], [[-244352200, 381066000],
        [4904477000]], [[1717570000]]]
    let hpA1 : HPoly3 := [[[0, 0, -126264, -6666200, 13360500], [3864, 544120, 4192400, 92585000],
        [-350140, 4641000, -28376400], [-993600, -109138000], [-82932500]], [[-83552, 1405960,
        -23446000, -78446000], [-1332600, -3810680, 209407000], [24844400, 417696000],
        [178550000]], [[494040, 1324600, -628756500], [121903200, -763360000], [-310421000]],
        [[131564000, -2775634400], [-1123122000]], [[-4203400500]]]
    let hpA2 : HPoly3 := [[[0, -9237, -19800, -2104775, 25906000], [4140, 200064, 1157600,
        -1949000], [-12210, 1738500, -51609375], [2477250, -12519000], [4275000]], [[11040, 475860,
        -6046200, 1817500], [-486780, -9828750, 54375900], [1703400, -3531750], [-45855000]],
        [[-327225, -14377380, 4032500], [9468450, 37602000], [-135345000]], [[-10802400,
        307436250], [-20388000]], [[454470000]]]
    let hpA3 : HPoly3 := [[[0, 0, 36948, 79200, -2911120], [0, -16560, -372480, 651600], [-15456,
        -456600, 3680800], [16800, 5856000], [1312500]], [[0, -44160, -232400, 9140800], [0,
        896160, 1260000], [2444400, -26376000], [-25284000]], [[0, 376200, 38165600], [-2279760,
        61002000], [-36351000]], [[-4636800, 72022800], [72492000]], [[134570100]]]
    let hpNegT : HPoly3 := [[[0, 0, 0, 0, 0, 0, 0, 0, -10607112500]]]
    have hz : hIsZero3 (hAdd3 hpNegT
        (hAdd3 (hMul3 hpC hpK)
          (hAdd3 (hMul3 hpA0 hpD0)
            (hAdd3 (hMul3 hpA1 hpD1)
              (hAdd3 (hMul3 hpA2 hpD2) (hMul3 hpA3 hpD3)))))) = true := rfl
    have hev := hEval3Z_of_isZero 8 _ k hz
    have ht : hEval3Z 8 hpNegT k = -(10607112500 : ℤ) * (k 2) ^ 8 := by
      simp only [hpNegT, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, zero_mul, mul_zero, add_zero,
          zero_add]
      try ring
    rw [hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, ht] at hev
    rw [hEval3Z_mul 4 4 hpC hpK k rfl rfl,
        hEval3Z_mul 4 4 hpA0 hpD0 k rfl rfl,
        hEval3Z_mul 4 4 hpA1 hpD1 k rfl rfl,
        hEval3Z_mul 4 4 hpA2 hpD2 k rfl rfl,
        hEval3Z_mul 4 4 hpA3 hpD3 k rfl rfl] at hev
    rw [hbridge_K k, hbridge_D0 k, hbridge_D1 k, hbridge_D2 k, hbridge_D3 k] at hev
    have hL0 : hL1Norm3 hpA0 = 13548980122 := rfl
    have hL1 : hL1Norm3 hpA1 = 11342912420 := rfl
    have hL2 : hL1Norm3 hpA2 = 1222363336 := rfl
    have hL3 : hL1Norm3 hpA3 = 502980244 := rfl
    have hB0 := hEval3Z_abs_le 4 hpA0 k M hM hk rfl
    have hB1 := hEval3Z_abs_le 4 hpA1 k M hM hk rfl
    have hB2 := hEval3Z_abs_le 4 hpA2 k M hM hk rfl
    have hB3 := hEval3Z_abs_le 4 hpA3 k M hM hk rfl
    rw [hL0] at hB0; rw [hL1] at hB1; rw [hL2] at hB2; rw [hL3] at hB3
    refine ⟨hEval3Z 4 hpC k, hEval3Z 4 hpA0 k, hEval3Z 4 hpA1 k, hEval3Z 4 hpA2 k,
        hEval3Z 4 hpA3 k, ?_, ?_⟩
    · linarith only [hev]
    · push_cast at hB0 hB1 hB2 hB3
      linarith only [hB0, hB1, hB2, hB3]
  have hnullst_3 : ∀ (k : Fin 4 → ℤ) (M : ℤ), 0 ≤ M → (∀ r, |k r| ≤ M) →
      ∃ C A0 A1 A2 A3 : ℤ,
        (3394276 : ℤ) * (k 3) ^ 8 =
          C * kummerQuartic45 k + A0 * kummerDup45 k 0 + A1 * kummerDup45 k 1 +
          A2 * kummerDup45 k 2 + A3 * kummerDup45 k 3 ∧
        |A0| + |A1| + |A2| + |A3| ≤ (405384872543526 : ℤ) * M ^ 4 := by
    intro k M hM hk
    let hpC : HPoly3 := [[[0, 0, 0, 0, -16303709187500], [-99762250000, -717690375000,
        15483720575000, -49417729375000], [794566367500, -14487600750000, -8139168750000],
        [-7976153500000, 113789150000000], [-1764448500000]], [[-12181775000, 1977719280000,
        7197342625000, -187959844375000], [518542650000, 29927013875000, -411147106250000],
        [-57586655000000, 361690560000000], [659137166250000]], [[-2988540000000, -13210551250000,
        -742404013562500], [158359969800000, -1123109281250000], [27707075000000]],
        [[35382311250000, -171341577500000], [-1667083056250000]], [[672149340500000]]]
    let hpA0 : HPoly3 := [[[0, 0, 0, -88825700000, -343814218750], [-1541186000, 2252800000,
        127167937500, 77678500000], [15196631250, -57061180000, 1765541500000], [-344609600000,
        -817920500000], [-165776250000]], [[-2186268000, 23062325000, -227416280000,
        -5168518437500], [792556000, -1167682037500, -1383215500000], [543383900000,
        24976147500000], [-7968196625000]], [[-57040960000, -1848049700000, -21700856718750],
        [3697536750000, 20561191125000], [-7243634500000]], [[-1182291625000, -14331916750000],
        [15121293125000]], [[-16867708750000]]]
    let hpA1 : HPoly3 := [[[0, 0, -3998273000, 40417525000, 431244875000], [603949000, 8882755000,
        -111401525000, 190493125000], [28318885000, 79947625000, -877369875000], [66160990000,
        -2127429250000], [-817231812500]], [[968436000, -100884495000, -311431250000,
        5818661625000], [13736425000, 1027475740000, 1557314875000], [-99882850000,
        -14422076250000], [-13624927500000]], [[-12627092000, -722262925000, 27495346000000],
        [-2419709850000, 17106086250000], [-272395125000]], [[-1351914750000, 36675652750000],
        [54926324000000]], [[-3999927312500]]]
    let hpA2 : HPoly3 := [[[0, -259997625, 360012500, -30394971875, -67082937500], [-39767500,
        6291044000, -3748175000, 392991875000], [-7078541250, -65908587500, -94063671875],
        [79395156250, 686692375000], [-1021575125000]], [[-1509956000, -6265542500, -10985175000,
        -1006667187500], [19705512500, -170618343750, 1577957687500], [39566295000, 3899547031250],
        [-2643852375000]], [[-13272503125, -276412892500, -5833413812500], [856313656250,
        10841942000000], [-3318510625000]], [[-494934550000, -6627157968750], [17771090000000]],
        [[-3377295750000]]]
    let hpA3 : HPoly3 := [[[3394276, 0, 191421500, -1440050000, -12373022500], [0, 159070000,
        -884408000, 9110350000], [-2415796000, -4097815000, 9424650000], [16684160000,
        128200500000], [41444062500]], [[0, 6039824000, 22664830000, -188286200000], [-1103276000,
        -53531780000, 117877000000], [26546850000, 116732860000], [678007300000]], [[5350796000,
        100671725000, -1013117430000], [-52241882000, -976941450000], [395063725000]],
        [[121986660000, -2029890550000], [-2874454500000]], [[512420702500]]]
    let hpNegT : HPoly3 := [[[-3394276]]]
    have hz : hIsZero3 (hAdd3 hpNegT
        (hAdd3 (hMul3 hpC hpK)
          (hAdd3 (hMul3 hpA0 hpD0)
            (hAdd3 (hMul3 hpA1 hpD1)
              (hAdd3 (hMul3 hpA2 hpD2) (hMul3 hpA3 hpD3)))))) = true := rfl
    have hev := hEval3Z_of_isZero 8 _ k hz
    have ht : hEval3Z 8 hpNegT k = -(3394276 : ℤ) * (k 3) ^ 8 := by
      simp only [hpNegT, hEval3Z, hEval2Z, hEval1Z, layerEvalZ, mul_zero, add_zero]
      try ring
    rw [hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, hEval3Z_add, ht] at hev
    rw [hEval3Z_mul 4 4 hpC hpK k rfl rfl,
        hEval3Z_mul 4 4 hpA0 hpD0 k rfl rfl,
        hEval3Z_mul 4 4 hpA1 hpD1 k rfl rfl,
        hEval3Z_mul 4 4 hpA2 hpD2 k rfl rfl,
        hEval3Z_mul 4 4 hpA3 hpD3 k rfl rfl] at hev
    rw [hbridge_K k, hbridge_D0 k, hbridge_D1 k, hbridge_D2 k, hbridge_D3 k] at hev
    have hL0 : hL1Norm3 hpA0 = 147879507436250 := rfl
    have hL1 : hL1Norm3 hpA1 = 186743105965000 := rfl
    have hL2 : hL1Norm3 hpA2 = 61242901102000 := rfl
    have hL3 : hL1Norm3 hpA3 = 9519358040276 := rfl
    have hB0 := hEval3Z_abs_le 4 hpA0 k M hM hk rfl
    have hB1 := hEval3Z_abs_le 4 hpA1 k M hM hk rfl
    have hB2 := hEval3Z_abs_le 4 hpA2 k M hM hk rfl
    have hB3 := hEval3Z_abs_le 4 hpA3 k M hM hk rfl
    rw [hL0] at hB0; rw [hL1] at hB1; rw [hL2] at hB2; rw [hL3] at hB3
    refine ⟨hEval3Z 4 hpC k, hEval3Z 4 hpA0 k, hEval3Z 4 hpA1 k, hEval3Z 4 hpA2 k,
        hEval3Z 4 hpA3 k, ?_, ?_⟩
    · linarith only [hev]
    · push_cast at hB0 hB1 hB2 hB3
      linarith only [hB0, hB1, hB2, hB3]
  clear hpK hpD0 hpD1 hpD2 hpD3 hbridge_K hbridge_D0 hbridge_D1 hbridge_D2 hbridge_D3
    hEval3Z_of_isZero hEval3Z_add hEval3Z_mul hEval3Z_abs_le
  have hconj4 : ∀ (k w : Fin 4 → ℚ), k ≠ 0 → w ≠ 0 →
      kummerQuartic45 k = 0 →
      (∃ lam : ℚ, lam ≠ 0 ∧ kummerDup45 k = fun i => lam * w i) →
      4 * naiveKummerHeight45 k - naiveKummerHeight45 w ≤ 68 * Real.log 2 := by
    intro k w hk hw hK0 hdup
    obtain ⟨kp, wp, g, hg_ne, hkgcd, _, hkmax_pos, hwmax_pos, hgw, hK_imp, hkht, hwht⟩ :=
      hdup_prim_int k w hk hw hdup
    have hKp0 : kummerQuartic45 kp = 0 := hK_imp hK0
    set N1 : ℕ := 1697138000000
    set Mk : ℤ := (vec4MaxNatAbs45 kp : ℤ)
    set Mw : ℤ := (vec4MaxNatAbs45 wp : ℤ)
    have hMk_nn : 0 ≤ Mk := by positivity
    have hg_dvd_coord : ∀ i : Fin 4, g.natAbs ∣ N1 * (kp i).natAbs ^ 8 := by
      intro i
      have hdiv_of : ∀ (N_i : ℕ) (hN : N_i ∣ N1) (A0 A1 A2 A3 : ℤ),
          (N_i : ℤ) * (kp i) ^ 8 =
            A0 * kummerDup45 kp 0 + A1 * kummerDup45 kp 1 +
            A2 * kummerDup45 kp 2 + A3 * kummerDup45 kp 3 →
          g.natAbs ∣ N1 * (kp i).natAbs ^ 8 := by
        intro N_i hN A0 A1 A2 A3 heq
        have hgd : g ∣ (N_i : ℤ) * (kp i) ^ 8 := by
          refine ⟨A0 * wp 0 + A1 * wp 1 + A2 * wp 2 + A3 * wp 3, ?_⟩
          rw [heq, hgw 0, hgw 1, hgw 2, hgw 3]; ring
        have hgnat : g.natAbs ∣ N_i * (kp i).natAbs ^ 8 := by
          have := Int.natAbs_dvd_natAbs.mpr hgd
          simpa [Int.natAbs_mul, Int.natAbs_pow] using this
        exact dvd_trans hgnat (Nat.mul_dvd_mul_right hN _)
      fin_cases i
      · obtain ⟨C, A0, A1, A2, A3, hid, _⟩ := hnullst_0 kp Mk hMk_nn (hcoord_le_max kp)
        rw [hKp0, mul_zero, zero_add] at hid
        exact hdiv_of 339427600000 ⟨5, by norm_num⟩ A0 A1 A2 A3 hid
      · obtain ⟨C, A0, A1, A2, A3, hid, _⟩ := hnullst_1 kp Mk hMk_nn (hcoord_le_max kp)
        rw [hKp0, mul_zero, zero_add] at hid
        exact hdiv_of 1697138000000 ⟨1, by norm_num⟩ A0 A1 A2 A3 hid
      · obtain ⟨C, A0, A1, A2, A3, hid, _⟩ := hnullst_2 kp Mk hMk_nn (hcoord_le_max kp)
        rw [hKp0, mul_zero, zero_add] at hid
        exact hdiv_of 10607112500 ⟨160, by norm_num⟩ A0 A1 A2 A3 hid
      · obtain ⟨C, A0, A1, A2, A3, hid, _⟩ := hnullst_3 kp Mk hMk_nn (hcoord_le_max kp)
        rw [hKp0, mul_zero, zero_add] at hid
        exact hdiv_of 3394276 ⟨500000, by norm_num⟩ A0 A1 A2 A3 hid
    have hgcd_pow8 : vec4Gcd45 (fun i => (kp i) ^ 8) = 1 := by
      by_contra hne1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
      have hq_i : ∀ i : Fin 4, q ∣ (kp i).natAbs := by
        intro i
        have hq8 : q ∣ ((kp i) ^ 8).natAbs := by
          fin_cases i
          · exact dvd_trans hqd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          · exact dvd_trans hqd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          · exact dvd_trans hqd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
          · exact dvd_trans hqd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        rw [Int.natAbs_pow] at hq8
        exact hq.dvd_of_dvd_pow hq8
      have hqg : q ∣ vec4Gcd45 kp :=
        Nat.dvd_gcd (Nat.dvd_gcd (hq_i 0) (hq_i 1)) (Nat.dvd_gcd (hq_i 2) (hq_i 3))
      rw [hkgcd] at hqg
      exact hq.not_dvd_one hqg
    have hg_le_N1 : |g| ≤ (N1 : ℤ) := by
      have hdvd_gcd : g.natAbs ∣ Nat.gcd (Nat.gcd (N1 * (kp 0).natAbs ^ 8) (N1 * (kp 1).natAbs ^ 8))
          (Nat.gcd (N1 * (kp 2).natAbs ^ 8) (N1 * (kp 3).natAbs ^ 8)) :=
        Nat.dvd_gcd (Nat.dvd_gcd (hg_dvd_coord 0) (hg_dvd_coord 1))
          (Nat.dvd_gcd (hg_dvd_coord 2) (hg_dvd_coord 3))
      have heq_gcd : Nat.gcd (Nat.gcd (N1 * (kp 0).natAbs ^ 8) (N1 * (kp 1).natAbs ^ 8))
          (Nat.gcd (N1 * (kp 2).natAbs ^ 8) (N1 * (kp 3).natAbs ^ 8)) = N1 := by
        simp only [Nat.gcd_mul_left]
        have : Nat.gcd (Nat.gcd ((kp 0).natAbs ^ 8) ((kp 1).natAbs ^ 8))
            (Nat.gcd ((kp 2).natAbs ^ 8) ((kp 3).natAbs ^ 8)) = 1 := by
          simpa [vec4Gcd45, Int.natAbs_pow] using hgcd_pow8
        rw [this, mul_one]
      rw [heq_gcd] at hdvd_gcd
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Nat.le_of_dvd (by norm_num) hdvd_gcd
    have hMk_pos : (1 : ℤ) ≤ Mk := by dsimp only [Mk]; exact_mod_cast hkmax_pos
    have hMw_pos : (1 : ℤ) ≤ Mw := by dsimp only [Mw]; exact_mod_cast hwmax_pos
    have hdup_le : ∀ j : Fin 4, |kummerDup45 kp j| ≤ (N1 : ℤ) * Mw := by
      intro j
      rw [hgw j, abs_mul]
      exact mul_le_mul hg_le_N1 (hcoord_le_max wp j) (abs_nonneg _) (by positivity)
    have hstep_arch : ∀ (i : Fin 4) (Ni Lsum : ℤ) (A0 A1 A2 A3 : ℤ)
        (_ : |kp i| = Mk)
        (_ : 0 < Ni)
        (_ : Lsum * (N1 : ℤ) ≤ Ni * (2 : ℤ) ^ 68)
        (_ : |A0| + |A1| + |A2| + |A3| ≤ Lsum * Mk ^ 4)
        (_ : Ni * (kp i) ^ 8 =
          A0 * kummerDup45 kp 0 + A1 * kummerDup45 kp 1 +
          A2 * kummerDup45 kp 2 + A3 * kummerDup45 kp 3),
        Mk ^ 4 ≤ (2 : ℤ) ^ 68 * Mw := by
      intro i Ni Lsum A0 A1 A2 A3 hki hNi_pos hconst hAsum hid
      have h0 : |A0 * kummerDup45 kp 0| ≤ |A0| * ((N1 : ℤ) * Mw) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdup_le 0) (abs_nonneg _)
      have h1 : |A1 * kummerDup45 kp 1| ≤ |A1| * ((N1 : ℤ) * Mw) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdup_le 1) (abs_nonneg _)
      have h2 : |A2 * kummerDup45 kp 2| ≤ |A2| * ((N1 : ℤ) * Mw) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdup_le 2) (abs_nonneg _)
      have h3 : |A3 * kummerDup45 kp 3| ≤ |A3| * ((N1 : ℤ) * Mw) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdup_le 3) (abs_nonneg _)
      have hlhs : Ni * Mk ^ 8 = |Ni * (kp i) ^ 8| := by
        rw [abs_mul, abs_pow, hki, abs_of_pos hNi_pos]
      have hsum_le1 : Ni * Mk ^ 8 ≤ (|A0| + |A1| + |A2| + |A3|) * ((N1 : ℤ) * Mw) := by
        rw [hlhs, hid]
        have ht1 := abs_add_le
          (A0 * kummerDup45 kp 0 + A1 * kummerDup45 kp 1 + A2 * kummerDup45 kp 2)
          (A3 * kummerDup45 kp 3)
        have ht2 := abs_add_le
          (A0 * kummerDup45 kp 0 + A1 * kummerDup45 kp 1)
          (A2 * kummerDup45 kp 2)
        have ht3 := abs_add_le
          (A0 * kummerDup45 kp 0)
          (A1 * kummerDup45 kp 1)
        linarith only [ht1, ht2, ht3, h0, h1, h2, h3]
      have hsum_le2 : Ni * Mk ^ 8 ≤ Lsum * (N1 : ℤ) * (Mk ^ 4 * Mw) := by
        have hmul := mul_le_mul_of_nonneg_right hAsum (show (0 : ℤ) ≤ (N1 : ℤ) * Mw by positivity)
        linarith only [hsum_le1, hmul]
      have hMk4_pos : 0 < Mk ^ 4 := by positivity
      have hstep1 : Ni * Mk ^ 8 ≤ Ni * (2 : ℤ) ^ 68 * (Mk ^ 4 * Mw) :=
        le_trans hsum_le2 (mul_le_mul_of_nonneg_right hconst (by positivity))
      have hstep2 : (Ni * Mk ^ 4) * Mk ^ 4 ≤ (Ni * Mk ^ 4) * ((2 : ℤ) ^ 68 * Mw) := by
        linarith only [hstep1]
      exact le_of_mul_le_mul_left hstep2 (mul_pos hNi_pos hMk4_pos)
    obtain ⟨ik, hik⟩ := hex_max_coord kp
    have hmain_int : Mk ^ 4 ≤ (2 : ℤ) ^ 68 * Mw := by
      fin_cases ik
      · obtain ⟨C, A0, A1, A2, A3, hid, hAsum⟩ := hnullst_0 kp Mk hMk_nn (hcoord_le_max kp)
        rw [hKp0, mul_zero, zero_add] at hid
        exact hstep_arch 0 339427600000 118451901 A0 A1 A2 A3 hik (by norm_num) (by norm_num) hAsum
            hid
      · obtain ⟨C, A0, A1, A2, A3, hid, hAsum⟩ := hnullst_1 kp Mk hMk_nn (hcoord_le_max kp)
        rw [hKp0, mul_zero, zero_add] at hid
        exact hstep_arch 1 1697138000000 46447553125 A0 A1 A2 A3 hik (by norm_num) (by norm_num)
            hAsum hid
      · obtain ⟨C, A0, A1, A2, A3, hid, hAsum⟩ := hnullst_2 kp Mk hMk_nn (hcoord_le_max kp)
        rw [hKp0, mul_zero, zero_add] at hid
        exact hstep_arch 2 10607112500 26617236122 A0 A1 A2 A3 hik (by norm_num) (by norm_num) hAsum
            hid
      · obtain ⟨C, A0, A1, A2, A3, hid, hAsum⟩ := hnullst_3 kp Mk hMk_nn (hcoord_le_max kp)
        rw [hKp0, mul_zero, zero_add] at hid
        exact hstep_arch 3 3394276 405384872543526 A0 A1 A2 A3 hik (by norm_num) (by norm_num) hAsum
            hid
    have hmain_real : (vec4MaxNatAbs45 kp : ℝ) ^ 4 ≤ (2 : ℝ) ^ 68 * (vec4MaxNatAbs45 wp : ℝ) := by
      dsimp only [Mk, Mw] at hmain_int
      exact_mod_cast hmain_int
    have hk_pos : (0 : ℝ) < (vec4MaxNatAbs45 kp : ℝ) := by exact_mod_cast hkmax_pos
    have hw_pos : (0 : ℝ) < (vec4MaxNatAbs45 wp : ℝ) := by exact_mod_cast hwmax_pos
    have hlog := Real.log_le_log (pow_pos hk_pos 4) hmain_real
    rw [Real.log_pow, Real.log_mul (pow_ne_zero 68 (by norm_num)) (ne_of_gt hw_pos),
        Real.log_pow] at hlog
    rw [hkht, hwht]
    push_cast at hlog
    linarith only [hlog]
  exact ⟨hconj1, hconj2, hconj3, hconj4⟩

end SingmastersConjecture
