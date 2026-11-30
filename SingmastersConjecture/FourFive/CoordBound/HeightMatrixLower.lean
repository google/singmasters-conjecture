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
public import SingmastersConjecture.FourFive.KummerFastDefs

/-!
# Kummer Height Matrix Lower Bound (Pillar 5)

Proves `kummer_height_matrix_lower_bound`: certifies the 16 four-step Kummer duplication bit-length
bounds and deduces the quadratic form lower bound `∑ m_i m_j M_ij ≥ (1/40) ‖m‖₂²`.
-/

@[expose] public section

namespace SingmastersConjecture

def p5KummerDupFast45 (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let k1 := t.1; let k2 := t.2.1; let k3 := t.2.2.1; let k4 := t.2.2.2
  let k1_2 := k1 * k1; let k1_3 := k1_2 * k1
  let k2_2 := k2 * k2; let k2_3 := k2_2 * k2
  let k3_2 := k3 * k3
  let k4_2 := k4 * k4; let k4_3 := k4_2 * k4; let k4_4 := k4_2 * k4_2
  let d1 :=
    k1_3 * (62500 * k1 + 16000 * k2 + 50000 * k3 - 2000 * k4) +
    k1_2 * (k2 * (25000 * k2 + 10000 * k3 - 4000 * k4) + k3 * (10000 * k3 - 800 * k4)) +
    k1 * (k2_2 * (-10000 * k3 - 400 * k4) + k3_2 * (-4000 * k2 + 500 * k4) + 4 * k4_3) +
    k2_3 * (2500 * k2 + 2000 * k3) +
    k3 * (k3_2 * (-2500 * k2 + 200 * k4) - 20 * k2 * k4_2)
  let d2 :=
    k1_3 * (70000 * k1 + 165000 * k2 + 32000 * k3 - 10000 * k4) +
    k1_2 * (k2 * (8000 * k2 + 100000 * k3 - 4000 * k4) + k3 * (18750 * k3 - 2000 * k4) +
      80 * k4_2) +
    k1 * (k2_2 * (-25000 * k2 - 10000 * k3 + 1000 * k4) +
      k3 * (k2 * (20000 * k3 - 900 * k4) + 8000 * k3_2 - 100 * k4_2)) +
    k2_2 * (k2 * (5000 * k3 + 400 * k4) + 2000 * k3_2 - 50 * k4_2) +
    k3_2 * (-1000 * k2 * k4 + 1250 * k3_2 + 20 * k4_2) +
    4 * k2 * k4_3
  let d3 :=
    k1_3 * (-100000 * k1 - 140000 * k2 - 165000 * k3 + 3200 * k4) +
    k1_2 * (k2 * (-20000 * k2 - 16000 * k3 + 15000 * k4) + k3 * (-75000 * k3 +
      2000 * k4) - 300 * k4_2) +
    k1 * (k2_2 * (8000 * k2 + 75000 * k3) + k2 * (10000 * k3_2 - 3000 * k3 * k4 - 80 * k4_2) +
      k3_2 * (-10000 * k3 - 800 * k4)) +
    k2_2 * (-1000 * k2 * k4 + k3 * (7500 * k3 - 400 * k4)) +
    k3 * (k3_2 * (4000 * k2 - 500 * k4) + 4 * k4_3)
  let d4 :=
    k1_3 * (1420000 * k1 + 1000000 * k2 + 700000 * k3 - 125000 * k4) +
    k1_2 * (k2 * (350000 * k2 + 825000 * k3 - 24000 * k4) + k3 * (120000 * k3 - 50000 * k4) +
      1000 * k4_2) +
    k1 * (k2 * (-25000 * k2 * k4 + 125000 * k3_2 - 10000 * k3 * k4 + 1000 * k4_2) +
      k3_2 * (50000 * k3 - 5000 * k4)) +
    k2_2 * (10000 * k2_2 + 125000 * k2 * k3 + 25000 * k3_2 - 10000 * k3 * k4) +
    k3_2 * (-25000 * k2 * k3 - 6000 * k2 * k4 + 10625 * k3_2 + 250 * k4_2) +
    k4_4
  (d1, d2, d3, d4)

def p5KummerCheckStep45 (t t' : ℤ × ℤ × ℤ × ℤ) (g : ℕ) : Bool :=
  let (d1, d2, d3, d4) := p5KummerDupFast45 t
  let (t1, t2, t3, t4) := t'
  let G : ℤ := (g : ℤ)
  Nat.ble 1 g &&
  (d1 == G * t1) && (d2 == G * t2) && (d3 == G * t3) && (d4 == G * t4)

def p5KummerCheck4Step45
    (t0 t1 t2 t3 t4 : ℤ × ℤ × ℤ × ℤ) (g1 g2 g3 g4 : ℕ)
    (p q : ℕ × ℕ × ℕ × ℕ) (b : ℕ) : Bool :=
  let a0 := t4.1.natAbs
  let a1 := t4.2.1.natAbs
  let a2 := t4.2.2.1.natAbs
  let a3 := t4.2.2.2.natAbs
  let N := kummerNormTup4_45 t4
  p5KummerCheckStep45 t0 t1 g1 &&
  p5KummerCheckStep45 t1 t2 g2 &&
  p5KummerCheckStep45 t2 t3 g3 &&
  p5KummerCheckStep45 t3 t4 g4 &&
  Nat.beq (p.1 * a0 + p.2.1 * a1 + p.2.2.1 * a2 + p.2.2.2 * a3)
          (q.1 * a0 + q.2.1 * a1 + q.2.2.1 * a2 + q.2.2.2 * a3 + 1) &&
  Nat.ble (kummerPow2Fast45 b) N &&
  Nat.ble N (kummerPow2Fast45 (b + 1))

set_option maxHeartbeats 4000000 in
-- Ported proof with 16 four-step Kummer duplication certificates requires >200k heartbeats
/-- Four-step Kummer duplication bounds and positive-definite lower bound for the height matrix. -/
theorem kummer_height_matrix_lower_bound :
    (∀ i : Fin 4,
      (kummerDiagBits45 i : ℝ) * Real.log 2 ≤
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 i r : ℚ))) ∧
      naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 i r : ℚ))) ≤
        ((kummerDiagBits45 i : ℝ) + 1) * Real.log 2) ∧
    (∀ i j : Fin 4, i < j →
      (kummerPlusBits45 i j : ℝ) * Real.log 2 ≤
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 i j r : ℚ))) ∧
      naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 i j r : ℚ))) ≤
        ((kummerPlusBits45 i j : ℝ) + 1) * Real.log 2) ∧
    (∀ i j : Fin 4, i < j →
      (kummerMinusBits45 i j : ℝ) * Real.log 2 ≤
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 i j r : ℚ))) ∧
      naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 i j r : ℚ))) ≤
        ((kummerMinusBits45 i j : ℝ) + 1) * Real.log 2) ∧
    (∀ (M : Fin 4 → Fin 4 → ℝ),
      (∀ i j : Fin 4, M i j = M j i) →
      (∀ i : Fin 4,
        |M i i - ((kummerDiagBits45 i : ℝ) - 7) / 256 * Real.log 2| ≤
          47 / 768 * Real.log 2) →
      (∀ i j : Fin 4, i < j →
        |M i j - ((kummerPlusBits45 i j : ℝ) - (kummerMinusBits45 i j : ℝ)) / 1024 * Real.log 2| ≤
          47 / 1536 * Real.log 2) →
      ∀ m : Fin 4 → ℤ,
        (1 / 40 : ℝ) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 + (m 3 : ℝ) ^ 2) ≤
          ∑ i : Fin 4, ∑ j : Fin 4, (m i : ℝ) * (m j : ℝ) * M i j) :=
by
  have h_pow2Fast : ∀ b : ℕ, kummerPow2Fast45 b = 2 ^ b := by
    intro b
    dsimp only [kummerPow2Fast45]
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  have h_natMax : ∀ a b : ℕ, kummerNatMax45 a b = max a b := by
    intro a b
    dsimp only [kummerNatMax45]
    cases h : Nat.ble a b
    · have hle : b ≤ a := by
        have hnot : ¬ (a ≤ b) := by
          intro hle'
          have : Nat.ble a b = true := Nat.ble_eq.mpr hle'
          rw [this] at h
          cases h
        omega
      dsimp
      exact le_antisymm (le_max_left a b) (max_le le_rfl hle)
    · have hle : a ≤ b := Nat.ble_eq.mp h
      dsimp
      exact le_antisymm (le_max_right a b) (max_le hle le_rfl)
  have h_norm : ∀ t : ℤ × ℤ × ℤ × ℤ,
      kummerNormTup4_45 t = vec4MaxNatAbs45 (kummerToVec4_45 t) := by
    rintro ⟨k1, k2, k3, k4⟩
    have hv0 : (![k1, k2, k3, k4] : Fin 4 → ℤ) 0 = k1 := rfl
    have hv1 : (![k1, k2, k3, k4] : Fin 4 → ℤ) 1 = k2 := rfl
    have hv2 : (![k1, k2, k3, k4] : Fin 4 → ℤ) 2 = k3 := rfl
    have hv3 : (![k1, k2, k3, k4] : Fin 4 → ℤ) 3 = k4 := rfl
    dsimp only [kummerNormTup4_45, vec4MaxNatAbs45, kummerToVec4_45]
    rw [h_natMax, h_natMax, h_natMax, hv0, hv1, hv2, hv3]
  have h_bezout : ∀ a0 a1 a2 a3 p0 p1 p2 p3 q0 q1 q2 q3 : ℕ,
      p0 * a0 + p1 * a1 + p2 * a2 + p3 * a3 =
      q0 * a0 + q1 * a1 + q2 * a2 + q3 * a3 + 1 →
      Nat.gcd (Nat.gcd a0 a1) (Nat.gcd a2 a3) = 1 := by
    intro a0 a1 a2 a3 p0 p1 p2 p3 q0 q1 q2 q3 heq
    set D := Nat.gcd (Nat.gcd a0 a1) (Nat.gcd a2 a3)
    have hd01 : D ∣ Nat.gcd a0 a1 := Nat.gcd_dvd_left _ _
    have hd23 : D ∣ Nat.gcd a2 a3 := Nat.gcd_dvd_right _ _
    have ha0 : D ∣ a0 := Nat.dvd_trans hd01 (Nat.gcd_dvd_left _ _)
    have ha1 : D ∣ a1 := Nat.dvd_trans hd01 (Nat.gcd_dvd_right _ _)
    have ha2 : D ∣ a2 := Nat.dvd_trans hd23 (Nat.gcd_dvd_left _ _)
    have ha3 : D ∣ a3 := Nat.dvd_trans hd23 (Nat.gcd_dvd_right _ _)
    have hL : D ∣ p0 * a0 + p1 * a1 + p2 * a2 + p3 * a3 :=
      Nat.dvd_add
        (Nat.dvd_add
          (Nat.dvd_add (Nat.dvd_mul_left_of_dvd ha0 p0) (Nat.dvd_mul_left_of_dvd ha1 p1))
          (Nat.dvd_mul_left_of_dvd ha2 p2))
        (Nat.dvd_mul_left_of_dvd ha3 p3)
    have hR : D ∣ q0 * a0 + q1 * a1 + q2 * a2 + q3 * a3 :=
      Nat.dvd_add
        (Nat.dvd_add
          (Nat.dvd_add (Nat.dvd_mul_left_of_dvd ha0 q0) (Nat.dvd_mul_left_of_dvd ha1 q1))
          (Nat.dvd_mul_left_of_dvd ha2 q2))
        (Nat.dvd_mul_left_of_dvd ha3 q3)
    rw [heq] at hL
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hR).mp hL)
  have h_dup_int : ∀ t : ℤ × ℤ × ℤ × ℤ,
      kummerDup45 (kummerToVec4_45 t) = kummerToVec4_45 (p5KummerDupFast45 t) := by
    have hv0 : ∀ a b c d : ℤ, (![a, b, c, d] : Fin 4 → ℤ) 0 = a := fun _ _ _ _ => rfl
    have hv1 : ∀ a b c d : ℤ, (![a, b, c, d] : Fin 4 → ℤ) 1 = b := fun _ _ _ _ => rfl
    have hv2 : ∀ a b c d : ℤ, (![a, b, c, d] : Fin 4 → ℤ) 2 = c := fun _ _ _ _ => rfl
    have hv3 : ∀ a b c d : ℤ, (![a, b, c, d] : Fin 4 → ℤ) 3 = d := fun _ _ _ _ => rfl
    rintro ⟨k1, k2, k3, k4⟩
    funext i
    match i with
    | 0 =>
      dsimp only [kummerDup45, kummerBiquad45, kummerM14_45, kummerToVec4_45, p5KummerDupFast45]
      rw [hv0, hv1, hv2, hv3]
      dsimp
      ring
    | 1 =>
      dsimp only [kummerDup45, kummerBiquad45, kummerM24_45, kummerToVec4_45, p5KummerDupFast45]
      rw [hv0, hv1, hv2, hv3]
      dsimp
      ring
    | 2 =>
      dsimp only [kummerDup45, kummerBiquad45, kummerM34_45, kummerToVec4_45, p5KummerDupFast45]
      rw [hv0, hv1, hv2, hv3]
      dsimp
      ring
    | 3 =>
      dsimp only [kummerDup45, kummerBiquad45, kummerM44_45, kummerToVec4_45, p5KummerDupFast45]
      rw [hv0, hv1, hv2, hv3]
      dsimp
      ring
  have h_dup_cast : ∀ v : Fin 4 → ℤ,
      kummerDup45 (fun r => (v r : ℚ)) = fun r => ((kummerDup45 (R := ℤ) v r : ℤ) : ℚ) := by
    intro v
    funext i
    match i with
    | 0 =>
      change kummerM14_45 (fun r => (v r : ℚ)) (fun r => (v r : ℚ)) = ((kummerM14_45 (R :=
          ℤ) v v : ℤ) : ℚ)
      simp only [kummerM14_45, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
          Int.cast_ofNat]
    | 1 =>
      change kummerM24_45 (fun r => (v r : ℚ)) (fun r => (v r : ℚ)) = ((kummerM24_45 (R :=
          ℤ) v v : ℤ) : ℚ)
      simp only [kummerM24_45, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
          Int.cast_ofNat]
    | 2 =>
      change kummerM34_45 (fun r => (v r : ℚ)) (fun r => (v r : ℚ)) = ((kummerM34_45 (R :=
          ℤ) v v : ℤ) : ℚ)
      simp only [kummerM34_45, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
          Int.cast_neg, Int.cast_ofNat]
    | 3 =>
      change kummerM44_45 (fun r => (v r : ℚ)) (fun r => (v r : ℚ)) = ((kummerM44_45 (R :=
          ℤ) v v : ℤ) : ℚ)
      simp only [kummerM44_45, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
          Int.cast_ofNat]
  have h_dup_fast : ∀ t : ℤ × ℤ × ℤ × ℤ,
      kummerDup45 (fun r => (kummerToVec4_45 t r : ℚ)) =
        fun r => (kummerToVec4_45 (p5KummerDupFast45 t) r : ℚ) := by
    intro t
    rw [h_dup_cast, h_dup_int]
  have h_dup_homog : ∀ (c : ℚ) (v : Fin 4 → ℚ),
      kummerDup45 (fun r => c * v r) = fun r => c ^ 4 * kummerDup45 v r := by
    intro c v
    funext i
    match i with
    | 0 => dsimp only [kummerDup45, kummerBiquad45, kummerM14_45]; ring
    | 1 => dsimp only [kummerDup45, kummerBiquad45, kummerM24_45]; ring
    | 2 => dsimp only [kummerDup45, kummerBiquad45, kummerM34_45]; ring
    | 3 => dsimp only [kummerDup45, kummerBiquad45, kummerM44_45]; ring
  have h_step : ∀ (t t' : ℤ × ℤ × ℤ × ℤ) (g : ℕ),
      p5KummerCheckStep45 t t' g = true →
      0 < g ∧ kummerDup45 (fun r => (kummerToVec4_45 t r : ℚ)) =
        fun r => (g : ℚ) * (kummerToVec4_45 t' r : ℚ) := by
    rintro t ⟨t1, t2, t3, t4⟩ g hchk
    dsimp only [p5KummerCheckStep45] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨hg1, hd1⟩, hd2⟩, hd3⟩, hd4⟩
    have hg_pos : 0 < g := lt_of_lt_of_le Nat.zero_lt_one (Nat.ble_eq.mp hg1)
    refine ⟨hg_pos, ?_⟩
    rw [h_dup_fast t]
    funext i
    match i with
    | 0 =>
      change ((p5KummerDupFast45 t).1 : ℚ) = (g : ℚ) * (t1 : ℚ)
      rw [beq_iff_eq.mp hd1, Int.cast_mul, Int.cast_natCast]
    | 1 =>
      change ((p5KummerDupFast45 t).2.1 : ℚ) = (g : ℚ) * (t2 : ℚ)
      rw [beq_iff_eq.mp hd2, Int.cast_mul, Int.cast_natCast]
    | 2 =>
      change ((p5KummerDupFast45 t).2.2.1 : ℚ) = (g : ℚ) * (t3 : ℚ)
      rw [beq_iff_eq.mp hd3, Int.cast_mul, Int.cast_natCast]
    | 3 =>
      change ((p5KummerDupFast45 t).2.2.2 : ℚ) = (g : ℚ) * (t4 : ℚ)
      rw [beq_iff_eq.mp hd4, Int.cast_mul, Int.cast_natCast]
  have h_height_int_scale : ∀ (G : ℕ) (z : Fin 4 → ℤ), 0 < G → vec4Gcd45 z = 1 →
      naiveKummerHeight45 (fun r => (((G : ℤ) * z r : ℤ) : ℚ)) =
        Real.log (vec4MaxNatAbs45 z : ℝ) := by
    intro G z hG hgcd
    have hclear : kummerClearDen45 (fun r => (((G : ℤ) * z r : ℤ) : ℚ)) =
        fun r => (G : ℤ) * z r := by
      funext r
      unfold kummerClearDen45
      simp only [Rat.den_intCast, Rat.num_intCast, Nat.lcm_self, Nat.div_one, Nat.cast_one, mul_one]
    have hgcd_G : vec4Gcd45 (fun r => (G : ℤ) * z r) = G := by
      dsimp only [vec4Gcd45]
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
      have h1 : Nat.gcd (Nat.gcd (z 0).natAbs (z 1).natAbs)
          (Nat.gcd (z 2).natAbs (z 3).natAbs) = 1 := hgcd
      rw [h1, Nat.mul_one]
    have hmul_max : ∀ a b : ℕ, max (G * a) (G * b) = G * max a b := by
      intro a b
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left G h)]
      · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left G h)]
    have hmax_G : vec4MaxNatAbs45 (fun r => (G : ℤ) * z r) = G * vec4MaxNatAbs45 z := by
      dsimp only [vec4MaxNatAbs45]
      simp only [Int.natAbs_mul, Int.natAbs_natCast, hmul_max]
    dsimp only [naiveKummerHeight45]
    rw [hclear, hgcd_G, hmax_G, Nat.mul_div_right _ hG]
  have h_cert_sound : ∀ {t0 t1 t2 t3 t4 : ℤ × ℤ × ℤ × ℤ} {g1 g2 g3 g4 : ℕ}
      {p q : ℕ × ℕ × ℕ × ℕ} {b : ℕ},
      p5KummerCheck4Step45 t0 t1 t2 t3 t4 g1 g2 g3 g4 p q b = true →
      (b : ℝ) * Real.log 2 ≤
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerToVec4_45 t0 r : ℚ))) ∧
      naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerToVec4_45 t0 r : ℚ))) ≤
        ((b : ℝ) + 1) * Real.log 2 := by
    intro t0 t1 t2 t3 t4 g1 g2 g3 g4 p q b hchk
    dsimp only [p5KummerCheck4Step45] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩, hbez⟩, hlo⟩, hhi⟩
    obtain ⟨hg1, hd1⟩ := h_step t0 t1 g1 hs1
    obtain ⟨hg2, hd2⟩ := h_step t1 t2 g2 hs2
    obtain ⟨hg3, hd3⟩ := h_step t2 t3 g3 hs3
    obtain ⟨hg4, hd4⟩ := h_step t3 t4 g4 hs4
    have hgcd4 : vec4Gcd45 (kummerToVec4_45 t4) = 1 := by
      rcases t4 with ⟨z1, z2, z3, z4⟩
      rcases p with ⟨p0, p1, p2, p3⟩
      rcases q with ⟨q0, q1, q2, q3⟩
      have hv0 : (![z1, z2, z3, z4] : Fin 4 → ℤ) 0 = z1 := rfl
      have hv1 : (![z1, z2, z3, z4] : Fin 4 → ℤ) 1 = z2 := rfl
      have hv2 : (![z1, z2, z3, z4] : Fin 4 → ℤ) 2 = z3 := rfl
      have hv3 : (![z1, z2, z3, z4] : Fin 4 → ℤ) 3 = z4 := rfl
      dsimp only [vec4Gcd45, kummerToVec4_45]
      rw [hv0, hv1, hv2, hv3]
      exact h_bezout z1.natAbs z2.natAbs z3.natAbs z4.natAbs p0 p1 p2 p3 q0 q1 q2 q3 (Nat.beq_eq.mp
          hbez)
    set G : ℕ := ((g1 ^ 4 * g2) ^ 4 * g3) ^ 4 * g4
    have hG_pos : 0 < G := by positivity
    have hiter : kummerDup45^[4] (fun r => (kummerToVec4_45 t0 r : ℚ)) =
        fun r => (((G : ℤ) * kummerToVec4_45 t4 r : ℤ) : ℚ) := by
      change kummerDup45 (kummerDup45 (kummerDup45 (kummerDup45 (fun r => (kummerToVec4_45 t0 r :
          ℚ))))) = _
      rw [hd1, h_dup_homog, hd2]
      have hs12 : (fun r => (g1 : ℚ) ^ 4 * ((g2 : ℚ) * (kummerToVec4_45 t2 r : ℚ))) =
          fun r => ((g1 : ℚ) ^ 4 * (g2 : ℚ)) * (kummerToVec4_45 t2 r : ℚ) := by
        funext r; ring
      rw [hs12, h_dup_homog, hd3]
      have hs123 : (fun r => ((g1 : ℚ) ^ 4 * (g2 : ℚ)) ^ 4 * ((g3 : ℚ) *
          (kummerToVec4_45 t3 r : ℚ))) =
          fun r => (((g1 : ℚ) ^ 4 * (g2 : ℚ)) ^ 4 * (g3 : ℚ)) * (kummerToVec4_45 t3 r : ℚ) := by
        funext r; ring
      rw [hs123, h_dup_homog, hd4]
      funext r
      simp only [G]
      push_cast
      ring
    rw [hiter, h_height_int_scale G (kummerToVec4_45 t4) hG_pos hgcd4]
    have hlo_nat : 2 ^ b ≤ vec4MaxNatAbs45 (kummerToVec4_45 t4) := by
      rw [← h_norm t4, ← h_pow2Fast b]; exact Nat.ble_eq.mp hlo
    have hhi_nat : vec4MaxNatAbs45 (kummerToVec4_45 t4) ≤ 2 ^ (b + 1) := by
      rw [← h_norm t4, ← h_pow2Fast (b + 1)]; exact Nat.ble_eq.mp hhi
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hloR : (2 : ℝ) ^ b ≤ (vec4MaxNatAbs45 (kummerToVec4_45 t4) : ℝ) := by
      exact_mod_cast hlo_nat
    have hhiR : (vec4MaxNatAbs45 (kummerToVec4_45 t4) : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by
      exact_mod_cast hhi_nat
    have hN_pos : (0 : ℝ) < (vec4MaxNatAbs45 (kummerToVec4_45 t4) : ℝ) :=
        lt_of_lt_of_le h2b_pos hloR
    constructor
    · calc (b : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ b) := by rw [Real.log_pow]
        _ ≤ Real.log (vec4MaxNatAbs45 (kummerToVec4_45 t4) : ℝ) := Real.log_le_log h2b_pos hloR
    · calc Real.log (vec4MaxNatAbs45 (kummerToVec4_45 t4) : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (b + 1)) := Real.log_le_log hN_pos hhiR
        _ = ((b : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · have hchk : p5KummerCheck4Step45
          (0, 1, -2, 20)
          (1, -4, 4, 284)
          (31393609, -103486116, 92127296, 1583311584)
          (536483393858389122695925912571175241, -668055514723214275506411309322747564,
            516069398518944294271333979077124664, -8279343454089754936220197121452878216)
          (((1616039062748627238567195598
            * 10 ^ 60 + 272342321520725140285303085187410876139331986309190950400788)
            * 10 ^ 60 + 887111881110163239600862865565216843694824082672099400496969),
            -((2516609076115158861320395398
              * 10 ^ 60 + 290708066092036893160376875552740169248402965563613317629284)
              * 10 ^ 60 + 84530917665909379672727672949147597538400077460462496359356),
            ((129596994516531624819033723
              * 10 ^ 60 + 22193938828461625286153628990813979321780908983597611711205)
              * 10 ^ 60 + 130692353125375922143863585177477766252694449165091442547336),
            ((65244603056593766682670237294
              * 10 ^ 60 + 290558889565135577684417879228281489434203996280416763101927)
              * 10 ^ 60 + 797552878037089711731117151535893564756436807122122113792584))
          2500 4 4 4
          (0,
            ((569436552301602314265248379
              * 10 ^ 60 + 813439529944281182559453146240491792799357369549314738286227)
              * 10 ^ 60 + 734970998738950803989580080710434082671621187593928634378818),
            0, 0)
          (((886766433328997855710633694
            * 10 ^ 60 + 5386809982839982972409156546330775299825842071850198274004)
            * 10 ^ 60 + 720569526353911339959827439970903115502762998084450424608703),
            0, 0, 0)
          494 = true := rfl
      change (494 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 0 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 0 r : ℚ))) ≤
          ((494 : ℝ) + 1) * Real.log 2
      rw [show kummerDiagInit45 0 = kummerToVec4_45 (0, 1, -2, 20) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (0, 1, -1, 5)
          (1, -2, 1, -11)
          (29929, -75038, 62109, 418629)
          (83605329008030953154641, -114748167570195182367382, 29410745887864004805741,
            -1898817257563817707377811)
          ((44523942626355187302395048800172032
            * 10 ^ 60 + 158284832825900145623826551948415128114446614123796845587489),
            (3882716377994633610964614305199990
              * 10 ^ 60 + 479016316143860722059424184005188717994240098749535540854042),
            (2500785257741236784777108295401083520
              * 10 ^ 60 + 833201498225258203638053917247762938268426227870861788887469),
            (50828792866624359175032015061369583646
              * 10 ^ 60 + 466294330990239262049245507328397900500625242854813640290429))
          2500 4 4 4
          ((542884075006435306960653903658253
            * 10 ^ 60 + 966913229963064705101013519520493602139854324685332946348343),
            0, 0, 0)
          (0,
            (6225368287351592763217303776617652
              * 10 ^ 60 + 748580813783968262123998446699881616705182354689780066093303),
            0, 0)
          324 = true := rfl
      change (324 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 1 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 1 r : ℚ))) ≤
          ((324 : ℝ) + 1) * Real.log 2
      rw [show kummerDiagInit45 1 = kummerToVec4_45 (0, 1, -1, 5) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (0, 1, 0, 0)
          (1, 0, 0, 4)
          (13689, 7820, -23000, 234064)
          (7665468344710884841, 110109665209482562900, -217748506273298927000,
            926118771991196289304)
          (334998090645908596704412793278422327153009222384629074975616803293864932450298595849,
            -193173535498959915882043417929841727955726918158136554826232408326187185403626513980,
            848634608010355629393391794071146510922126331752036674206543016102482739176841449000,
            9411083594726609538306328508623687699254357908065946176271002966306380359126291904264)
          2500 4 4 4
          (35378317391683501625035251412305961675972530385450601960607813751496646140854136149, 0,
            0, 0)
          (0, 61352445332982612274614355922365947044116075347889285536293512138278514189688670225,
            0, 0)
          282 = true := rfl
      change (282 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 2 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 2 r : ℚ))) ≤
          ((282 : ℝ) + 1) * Real.log 2
      rw [show kummerDiagInit45 2 = kummerToVec4_45 (0, 1, 0, 0) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (0, 1, 1, 5)
          (1, 2, 1, 29)
          (529, 21378, -19651, 162789)
          (139793523473031316641, -274330286773334203318, -55919537911866549459,
            -549231295488754977171)
          (15023650452914743054080886173834705455935765789920539117733468649856055553781676569089,
            5979777888579032764465493935298409734929158954814099324981322470983513830494543348698,
            4527154815897623328225878391372262823469192149801899662358760523242692546081917656109,
            214466863358470170878574615742207973209204264608628642188668770986542532153468938756989)
          2500 4 4 4
          (735766728637926589014302137553113477776053035948626954970124878353529856741435611381, 0,
            0, 0)
          (0, 1848547279164495817897695292361392905301570651095954078340135841789957780469073754146,
            0, 0)
          286 = true := rfl
      change (286 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 3 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerDiagInit45 3 r : ℚ))) ≤
          ((286 : ℝ) + 1) * Real.log 2
      rw [show kummerDiagInit45 3 = kummerToVec4_45 (0, 1, 1, 5) from rfl]
      exact h_cert_sound hchk
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · have hchk : p5KummerCheck4Step45
          (1, -3, 2, 30)
          (81, -103, 66, -2034)
          (22838161129, -94806567447, 98407778274, 13627140105646)
          (16933591218506068081204403667615521965306751662521,
            -64296733063423242340425717115339466666670063135223,
            62399035912830040142166235112779995478460280017506,
            2155029422182681564444161501651654240520463923000366)
          ((((83724824603079861330118
            * 10 ^ 60 + 744133496884904856629234525236135476293282168620560949998839)
            * 10 ^ 60 + 121990163351853924065566796179050466928282369568203216178338)
            * 10 ^ 60 + 582935946579843384072811968810164526010712313801957350539289),
            -(((195113656005005214532273
              * 10 ^ 60 + 207898171484446397296404176269437257021413343111452563348551)
              * 10 ^ 60 + 479697651927468045753240308928881489939830520992593988076457)
              * 10 ^ 60 + 876136095982704754163031150162061730113777836029306903548727),
            (((162165472047816860947465
              * 10 ^ 60 + 98928804620796898414358684456222569650478081559664747940254)
              * 10 ^ 60 + 946559010821712269664269068535496813619979344034472303189501)
              * 10 ^ 60 + 986976837363901187708041693320083269597790404142417303796834),
            (((817846007558256109859524
              * 10 ^ 60 + 347871509037531029247718124259638457173042905835992454870124)
              * 10 ^ 60 + 852274470115578720007340475546701666954112946847460361377466)
              * 10 ^ 60 + 20334540472569520063948523262375171028403349590820089843246))
          10000 16 16 16
          (0,
            (((31836863987121295538204
              * 10 ^ 60 + 990814015355315462788033236107917502602944052243240418453113)
              * 10 ^ 60 + 921528547903050268123790097227499696515196738088874297752481)
              * 10 ^ 60 + 614832231766370465045186494373788493845102157455883794795033),
            0, 0)
          ((((74193131579672711136302
            * 10 ^ 60 + 131959699911191265055069762790141243857327415685950887921977)
            * 10 ^ 60 + 32911730610584456924744660105639453149460594883867912360920)
            * 10 ^ 60 + 670053143559429448249498817400650050940337810954874352880910),
            0, 0, 0)
          677 = true := rfl
      change (677 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 0 1 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 0 1 r : ℚ))) ≤
          ((677 : ℝ) + 1) * Real.log 2
      rw [show kummerPlusInit45 0 1 = kummerToVec4_45 (1, -3, 2, 30) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (1, -2, 0, -10)
          (49, -8, 84, 1064)
          (309112648441, -168870682652, -998894601264, -1231133824696)
          (9337049919444869083295122512862632778253226656809,
            54064292192016971160464437193169727185848312347972,
            53677165513137997189375112743530150457428535840344,
            -337979333256039611875414994416543406632471369083736)
          ((((133628601861410146979
            * 10 ^ 60 + 266139714743113045478896516291414427990009129304502455734179)
            * 10 ^ 60 + 265933879737884558894506782066995555838741584213048193845912)
            * 10 ^ 60 + 463198824005560655754681569161483350218923229721035487251081),
            (((29793943304968940827648
              * 10 ^ 60 + 960703851625756688176039724613825249256796651638832399903621)
              * 10 ^ 60 + 724530941431160840566483248797855687058783819242993857093726)
              * 10 ^ 60 + 460978872578377316466546203446247665876338680568885802093668),
            (((66987066242777292788135
              * 10 ^ 60 + 351924442785469797392751464129724051708242987158919293947586)
              * 10 ^ 60 + 675664021031185146546646105838591654482639957079926727838135)
              * 10 ^ 60 + 919054894391597908405519721970469805437891584833671614376776),
            (((857840527260172821484072
              * 10 ^ 60 + 745974401019899616222749436137266454662273527353863450821583)
              * 10 ^ 60 + 288886136003566617843332416373791963057814036442328003326099)
              * 10 ^ 60 + 913348207804844386346933283377875622321689734926997305584104))
          2500 4 4 4
          ((((2603784427669804224572
            * 10 ^ 60 + 428738378241981286934584964948306628790876489388553995203179)
            * 10 ^ 60 + 617361139939997741096075020527692574691791769132506242243661)
            * 10 ^ 60 + 432302193484942609161350382473763165803364046470087185045205),
            0, 0, 0)
          (0,
            (((11678214899469168158
              * 10 ^ 60 + 309650292083350187990432991466648423145888045918307696000571)
              * 10 ^ 60 + 573819716370625576663389977876702221617365058226148785399498)
              * 10 ^ 60 + 732814703636903127120541802692615305743285700304237415951703),
            0, 0)
          677 = true := rfl
      change (677 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 0 2 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 0 2 r : ℚ))) ≤
          ((677 : ℝ) + 1) * Real.log 2
      rw [show kummerPlusInit45 0 2 = kummerToVec4_45 (1, -2, 0, -10) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (1, -1, -2, -10)
          (1, 9, 14, 126)
          (127449, 1716221, 277146, -11217414)
          (1605144702168910833159962041, -3690541549634153237830833531,
            4157268263083853745780980274, 35645407582967519540376373426)
          ((268632556848914327076351475124279733825830103106719840
            * 10 ^ 60 + 964914627503509015292046140051588282357208528782810999377209),
            -(249670935625856595662359829161099787888221940993363628
              * 10 ^ 60 + 378600456702119690599209783999627439830385472855897184360139),
            -(125214824759143374488271174477963867899933221162934161
              * 10 ^ 60 + 653181031861537917873719379739509747943951840175816256407614),
            -(4569917310838618074899653450730400435271597388173614758
              * 10 ^ 60 + 659375857036395716101964642389672036932475632622164946217214))
          10000 16 16 16
          ((94178026120776846171356480741418578722717499188737339
            * 10 ^ 60 + 454151640750756287630967132808502610343186773120266811145509),
            0, 0, 0)
          (0,
            (101330512870429850957703466010873881412305021969862446
              * 10 ^ 60 + 468991857795152215459064995352787206760809647657100261914420),
            0, 0)
          380 = true := rfl
      change (380 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 0 3 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 0 3 r : ℚ))) ≤
          ((380 : ℝ) + 1) * Real.log 2
      rw [show kummerPlusInit45 0 3 = kummerToVec4_45 (1, -1, -2, -10) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (1, -1, 0, -20)
          (1, 9, 14, 346)
          (1399489, 59295281, 91438106, 877272166)
          (388351047043142683440440132604841, 2075721603281167316392620576382169,
            1032317013612070345470776530215474, -24713108007800250899234294499831554)
          (((3701242520313381
            * 10 ^ 60 + 630688471986458014930436416825758041897047874531702165344197)
            * 10 ^ 60 + 245536379138195734994183088903429705941457757621831165950649),
            -((14192533253359966
              * 10 ^ 60 + 330715177742148237176264958148467823760841038836759690999707)
              * 10 ^ 60 + 295137133372895271491544084944988887448446664643077070875479),
            ((14779797275691860
              * 10 ^ 60 + 491434033666440400593487967374583580422541600871341213649144)
              * 10 ^ 60 + 380472187325827973105241523157580280836238312143567582058946),
            ((415291370032298391
              * 10 ^ 60 + 306357196144169845164886936080832368326720249878568622263484)
              * 10 ^ 60 + 605697438239742597738837865008607882198735270430187702407566))
          10000 16 16 16
          (0,
            ((123939256571294
              * 10 ^ 60 + 259584754815588263498543971975883050098186446511555103485110)
              * 10 ^ 60 + 806693979322642613302936238812821522236601864636488287774539),
            0, 0)
          (((475249057750442
            * 10 ^ 60 + 189106589291653483783100387142145826828873866521602109633991)
            * 10 ^ 60 + 481348006557121819637596083954623459140042185868751813353820),
            0, 0, 0)
          457 = true := rfl
      change (457 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 1 2 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 1 2 r : ℚ))) ≤
          ((457 : ℝ) + 1) * Real.log 2
      rw [show kummerPlusInit45 1 2 = kummerToVec4_45 (1, -1, 0, -20) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (1, 0, -1, 0)
          (36, 80, 0, 1281)
          (8307957904, 85249089600, -197432376000, 938690939521)
          (555262715337519877526688970511909475084904243776,
            -87045052786920491089234183059283277081607397120,
            2438453793838271461067320967824779660854692768000,
            28252688308480809127440021196351263252831700308481)
          ((((206875537122701921
            * 10 ^ 60 + 182857348373679842987597512885907752814589796152808690779133)
            * 10 ^ 60 + 400928862614340258880302352629010141892136928542508805869712)
            * 10 ^ 60 + 573458470786923050416575699201716426893478443514049778321664),
            (((76540569929403049
              * 10 ^ 60 + 358868848945531302061182018768511387387746926828747104482740)
              * 10 ^ 60 + 256118318304170178858796953645487585566376325311842905025100)
              * 10 ^ 60 + 567599477327526275222015317045096526688542496846310976947200),
            -(((373959523435009049
              * 10 ^ 60 + 390831975960278426514098680595390986442269848210802962751316)
              * 10 ^ 60 + 623739407745098960681805931608733836768904551114057668230059)
              * 10 ^ 60 + 738135730745216256040166686554113313132091734823250299264000),
            (((1383102842020753577
              * 10 ^ 60 + 337283589961176401432264921138996586943762741648673299347001)
              * 10 ^ 60 + 541513916698577875829965103474857483392090766059137962080473)
              * 10 ^ 60 + 419707780868925544403111086060433160176793065292432346040321))
          625 1 1 1
          ((((178014258022189601
            * 10 ^ 60 + 259743360175172878212292231485444896946818267282540868090960)
            * 10 ^ 60 + 182183751897520534231047575118304286513140208971156754882091)
            * 10 ^ 60 + 775750217240365660290103704679152152934482537697634422559588),
            0, 0, 0)
          (0, 0, 0,
            (((26626216160495123
              * 10 ^ 60 + 830714215486822158293046425045621692095125086787651497952139)
              * 10 ^ 60 + 154924855697001999948942424884237926461383778858479008776424)
              * 10 ^ 60 + 61372917422781463433125004014836793322485721598402943142911))
          658 = true := rfl
      change (658 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 1 3 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 1 3 r : ℚ))) ≤
          ((658 : ℝ) + 1) * Real.log 2
      rw [show kummerPlusInit45 1 3 = kummerToVec4_45 (1, 0, -1, 0) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (1, 1, 0, 20)
          (1, 1, -6, 26)
          (289, 61669, 103506, 935186)
          (598778757457656600841, 2468775426255155801941, 1979507947585252250754,
            -35959507930468722538174)
          (816260645351374689966528832516321668499147247705661712810584103241353742313468629159449,
            -(7320268278046168133425591021
              * 10 ^ 60 + 577895584016832071081812884532352447380529944925880219515371),
              (35667387959336540495826165061
                * 10 ^ 60 + 976274757501352512719583712488412283730437624391084636262946),
              (1763799503472151447253548186064
                * 10 ^ 60 + 993998550885700350774656021572996201875244503163177997404386))
          10000 16 16 16
          (0,
            389911499339613219074397599553025772322940111567395385756712463482553540979277942452831,
            0, 0)
          (3496746775820022253137343355020270564182487585812222934335230674829113707781563545199700,
            0, 0, 0)
          299 = true := rfl
      change (299 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 2 3 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerPlusInit45 2 3 r : ℚ))) ≤
          ((299 : ℝ) + 1) * Real.log 2
      rw [show kummerPlusInit45 2 3 = kummerToVec4_45 (1, 1, 0, 20) from rfl]
      exact h_cert_sound hchk
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · have hchk : p5KummerCheck4Step45
          (1, -3, 2, 130)
          (1225, -3355, 1634, 20386)
          (58888032439159225, -62823437244992875, 36086709743365026, -1351207531491657374)
          (16235717523847428406469692986283933157162904168670442964896570043991225,
            27261082443632915826094737701943500049277653494589316807074263395741845,
            9297449769846028271995548415746379911980722729842739665568535395668194,
            3391132753792361373663125407081604543526239285002018047000762250914567586)
          (((((146383133328934786573041056655314459740551641197
            * 10 ^ 60 + 793673469571358506814071319527559873637749652152542462963428)
            * 10 ^ 60 + 434360958991917934443021009055783493423086976179159262582266)
            * 10 ^ 60 + 376116368123710244044342923986000444036302513099893699180970)
            * 10 ^ 60 + 182290492626648984297947334356180243141205043164355203655225),
            ((((233075327468428220770065935477049292414798416634
              * 10 ^ 60 + 819147769167478843124849963196713910206320981570758171100417)
              * 10 ^ 60 + 648683125637388411688437749640500844920431433762642336894757)
              * 10 ^ 60 + 218277729216417107139114661288211303560709239940973911940681)
              * 10 ^ 60 + 234949690201618555104221841521470620717912367704480584277525),
            ((((25782670187885653133450562631276878004355184812
              * 10 ^ 60 + 599591775843396378413528062043399846650199902983717742924176)
              * 10 ^ 60 + 670969934634429926156215152356696091298932054948851521820575)
              * 10 ^ 60 + 142114714890041157611573296049638795428399910244823265071333)
              * 10 ^ 60 + 675282985872570537969474336867394586955628965148629434842466),
            ((((8546053050496610596682345078305781395477349283586
              * 10 ^ 60 + 317146300351109043101631113751380743522381503955994491976)
              * 10 ^ 60 + 760368146108415154830127913990669976133533026370078476511100)
              * 10 ^ 60 + 328389196177233747966371019264534078398773084977343125334373)
              * 10 ^ 60 + 98594599967212327966230511469714620809560784109999793083426))
          10000 16 16 16
          (((((5614802767672614069882988534341487301187048071
            * 10 ^ 60 + 732865899861456122274355024056569967843844333232517579303240)
            * 10 ^ 60 + 231314557592143585178490342812187267891882904061025249281731)
            * 10 ^ 60 + 637593843533376172910678621962911018068558328191150930087474)
            * 10 ^ 60 + 82849863869424342052368434702358109478934241453840725190915),
            0, 0, 0)
          (0, 0,
            ((((31878483344292218448954104399112240716310112217
              * 10 ^ 60 + 729059017716011476252978362560916359719927875314330853120141)
              * 10 ^ 60 + 321249830891894598181158927872937543749156363172195593360908)
              * 10 ^ 60 + 125356352318894077832838591363629305071480463458726572990980)
              * 10 ^ 60 + 582510332813535672861684194227517154556447918763280690277989),
              0)
          959 = true := rfl
      change (959 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 0 1 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 0 1 r : ℚ))) ≤
          ((959 : ℝ) + 1) * Real.log 2
      rw [show kummerMinusInit45 0 1 = kummerToVec4_45 (1, -3, 2, 130) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (1, -2, 0, 15)
          (400, -160, -444, -2959)
          (413984131560000, 2010372251602880, 1801619195692304, 32472890588657761)
          (367107092672719238852256881120575180982041511357045639709702400,
            62321801275369696422936984190376970735811003996171230537535619840,
            -25056930891784751766199802538422265931519770166824159836625773504,
            -38173713300522885839227603438542452934614789055581740642778975359)
          (((((28530139962035325391871
            * 10 ^ 60 + 451001745766505309380504447013900856414438086848221279839364)
            * 10 ^ 60 + 414793095970153265290497553612561298962760807310895828290158)
            * 10 ^ 60 + 102615899593632419778544503311961175657730817590841269784235)
            * 10 ^ 60 + 306473771677676429612815223271381934752547615696723072640000),
            -((((29146982230034915542953
              * 10 ^ 60 + 794873566397157184554859782411372081605265836874503940559405)
              * 10 ^ 60 + 573094851737501226427724044233908688904150009989158885018364)
              * 10 ^ 60 + 929123683678034176541487629059735928522166379973107633124371)
              * 10 ^ 60 + 119375302811951618858377615526824070730228969508699351659520),
            ((((19980197835655622896460
              * 10 ^ 60 + 409209686636164796240585216769566437076979516338483262530720)
              * 10 ^ 60 + 679107189683355060362255540451168428185804255911951349103250)
              * 10 ^ 60 + 609873892305221819334809170133417204165364135531760430688851)
              * 10 ^ 60 + 718790083557066902111851097028209446094990988817592569950464),
            -((((542844370083445347102417
              * 10 ^ 60 + 437539028122592577777443668462732600922297818823957289100428)
              * 10 ^ 60 + 697854584050231414226001344954184413579194401927485877021279)
              * 10 ^ 60 + 123415898949329222406240074989074471338345349306364671674127)
              * 10 ^ 60 + 361615207547155421624556909476217345625713705736821338083839))
          625 1 1 1
          (0, 0, 0,
            ((((12874638000726120622067
              * 10 ^ 60 + 448322704384028611967116439578481429670908945974802044770338)
              * 10 ^ 60 + 780071541894581537730499361483020343684687989034563340437243)
              * 10 ^ 60 + 315716772681720723887122311656915692055577609450035439490953)
              * 10 ^ 60 + 250221376632754938395115517123632195371868151621416884866559))
          (((((244966367667898845461877
            * 10 ^ 60 + 809186495847342585786434819607375830898777639952696159597339)
            * 10 ^ 60 + 697222671033546248584695999750699707964994851293657590613219)
            * 10 ^ 60 + 865120670256318130088035486726456319957837982255692189715256)
            * 10 ^ 60 + 306849585779014502109959713495490977089485865588209731641496),
            0, 0, 0)
          876 = true := rfl
      change (876 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 0 2 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 0 2 r : ℚ))) ≤
          ((876 : ℝ) + 1) * Real.log 2
      rw [show kummerMinusInit45 0 2 = kummerToVec4_45 (1, -2, 0, 15) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (9, -9, -18, 10)
          (38025, 42165, -39114, 594946)
          (122571613919202575625, 1262041943599526899905, -3269614627024370177526,
            27145044595409004068566)
          (634324936055002192756313405874062791734669375659403395425412296399345809345143300025,
            (2743174110417333975452085451
              * 10 ^ 60 + 400389084446010193836430614442826760166076119272975800544665),
              (10883856589098431369266035874
                * 10 ^ 60 + 519805126526702730528751034337997624829724778472531550291026),
              (227662804693903978850914950080
                * 10 ^ 60 + 115155494296586113243923879343708736113068683806709736502046))
          ((((((1221306726653171562855663941725333059991338582680622134
            * 10 ^ 60 + 803117370542019216561433151310011538533202750565925319920996)
            * 10 ^ 60 + 850594423557227175361234675055375131251430552764397575568937)
            * 10 ^ 60 + 864190763430327620272086326841677808260969812399278557373242)
            * 10 ^ 60 + 624129420769999223279268283991212227522433954673055641657485)
            * 10 ^ 60 + 909285454416137344454757710935871937289844342870869499705625),
            (((((11317992290136665977963525727030653910402737266114889028
              * 10 ^ 60 + 207591176624914784193956239769129323760070462838027313574372)
              * 10 ^ 60 + 77598306665496493577017186920546914271136602424215051980320)
              * 10 ^ 60 + 222868540590853376691409386946266744769176177598169651905094)
              * 10 ^ 60 + 589384931226291173880805401385831342517364430878607802806414)
              * 10 ^ 60 + 275972565162250990154613589479157107513263363671078339790505),
            (((((23474305304049441292731393746498463441027088263041818873
              * 10 ^ 60 + 583586639478048633006734258371882447588171495111956436458747)
              * 10 ^ 60 + 651683270307399265042812316995098386880607218419664111240308)
              * 10 ^ 60 + 829068603227268626697840156517061687726801797208720007015658)
              * 10 ^ 60 + 372307207587499805481730917843725720711044700601687038016307)
              * 10 ^ 60 + 75134342684797433802645391036014137458836127544359907586434),
            (((((231412278743673988034894266629296878653775510486301801003
              * 10 ^ 60 + 984721109491585199756117948205245458938148131467674857224916)
              * 10 ^ 60 + 870610809457701306360356166884906088139280220065175241106984)
              * 10 ^ 60 + 689742012137631961958434967045242893195140942763793843618965)
              * 10 ^ 60 + 279862259804835553462521763582361923918475689061470450746517)
              * 10 ^ 60 + 392806374908576959491357063529807074445615644266316817349966))
          10000 16 16 16
          ((((((35236078447094412210739605524303752500808679284750382300
            * 10 ^ 60 + 3467137348564110438330283847079367481654435459099889221714)
            * 10 ^ 60 + 717345577411171999207082380943395731088903111783139657958494)
            * 10 ^ 60 + 353856704268477224048999851770780892859804140527469585655495)
            * 10 ^ 60 + 965348141880482388413411661512411519745619868629600649172058)
            * 10 ^ 60 + 375455377720573623095143033324927329900422976401869123785265),
            0, 0, 0)
          (0, 0, 0,
            (((((185962732236789953339413844504501814634608499743407494
              * 10 ^ 60 + 239504098701611090537368164201815369895262268258431943362029)
              * 10 ^ 60 + 889730478371456125524913592685459235319634467617362206064453)
              * 10 ^ 60 + 225065449982240920814514112933637987817035031288580923006659)
              * 10 ^ 60 + 395632038063627167860106837656445264928319779730552737888914)
              * 10 ^ 60 + 997401187263821167802761104353088371126341447598674841258364))
          1183 = true := rfl
      change (1183 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 0 3 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 0 3 r : ℚ))) ≤
          ((1183 : ℝ) + 1) * Real.log 2
      rw [show kummerMinusInit45 0 3 = kummerToVec4_45 (9, -9, -18, 10) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (1, -1, 0, 80)
          (225, -235, -226, 3166)
          (17340353430625, -1339760260195, -42539769111974, 7512055429946)
          (722910208968662800654717533663155117223468124081273225,
            151619219558844822383036940649863255175238170882185249765,
            41635003961892169804787925348812185360369281679087229234,
            309430340549223257223913280054411541597016039715321526066)
          ((((97950370835915046763414602600570809876576472009
            * 10 ^ 60 + 287364864373694900247794755971090869338184487732025252470109)
            * 10 ^ 60 + 668937214687357464437228305694117520540208428756169923362406)
            * 10 ^ 60 + 93293516601706343371133396051553268658769152696688869305625),
            (((63036996465301443244507421294063327515040566698
              * 10 ^ 60 + 273020398942768421506965623886902750425597642015205062153243)
              * 10 ^ 60 + 76648385642354792702225232889919753235402700399392759722960)
              * 10 ^ 60 + 608487249587824167359940104755565357061407452915115434460405),
            -(((49533006743560294221509723344885571072279270888
              * 10 ^ 60 + 744420715094776756507390315140695373576334635276603991109917)
              * 10 ^ 60 + 608682254421916597012719403809156010188741225746120516270483)
              * 10 ^ 60 + 335966632497193872012199861235105813325920167304136735260734),
            (((1292408762285955855163915998657246778837090755755
              * 10 ^ 60 + 83917857016069591366708226202091087817060339448215172105317)
              * 10 ^ 60 + 4480476916424210348609952913759259177557468602334119952376)
              * 10 ^ 60 + 634078423346190282434030163113290749730292740563053964204546))
          10000 16 16 16
          (0, 0,
            (((17362255520578191362972623172819229364572598675
              * 10 ^ 60 + 225501210753406269482083200792414757244696406461823495610009)
              * 10 ^ 60 + 529223922682585712891201390565628086805444806204019100388016)
              * 10 ^ 60 + 763111734462522128989969659692005464259346370163458406441064),
              0)
          (0,
            (((13642856861963655622668028678213316712058202496
              * 10 ^ 60 + 20205647022879704027263895910775923236977642103775476773938)
              * 10 ^ 60 + 479963647780067109214535504047059405990237378898985138839630)
              * 10 ^ 60 + 75777991836372672588685555550701304904363600616311312248595),
            0, 0)
          757 = true := rfl
      change (757 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 1 2 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 1 2 r : ℚ))) ≤
          ((757 : ℝ) + 1) * Real.log 2
      rw [show kummerMinusInit45 1 2 = kummerToVec4_45 (1, -1, 0, 80) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (1, 0, -1, 25)
          (25, -10, -91, -11)
          (461605225, 2156987690, 1442736621, -29024652371)
          (9742297643642088517164236076237066723025, -49166270925636701712268095804640279370310,
            81134137775177622521811785232524046549869, 2984629299506154106414560353991265253032189)
          (((557808190078401996912612352716823465315311778474
            * 10 ^ 60 + 593350774520302702409035831462133599566893031609119401440835)
            * 10 ^ 60 + 708969116061255826898425050041304870420939508595909794472225),
            -((1197705320857826874130978990100752877126798113031
              * 10 ^ 60 + 18645239049346056708556415204298802876146629073133233687856)
              * 10 ^ 60 + 433732090422537085017760520869618644335620637782464392111110),
            ((2023240326451123395620360624135464688298521592831
              * 10 ^ 60 + 219146699558801689887107719837286027281374656215274023002586)
              * 10 ^ 60 + 978683468791913871239397221911042385499556118408700915913261),
            ((21978896038454693471694817704050485355369511854576
              * 10 ^ 60 + 860070799192338518105762902895406698522689316395696566571825)
              * 10 ^ 60 + 920969355045684958856592446826856961932386089803526525854429))
          2500 4 4 4
          (((109376011904028367564862626225764221206007017260
            * 10 ^ 60 + 610163157267076853001668792602895968601298418989571834639063)
            * 10 ^ 60 + 10070552997609706373706646666815535428636872423376989772001),
            0, 0, 0)
          (0, 0,
            ((30155011463811731084040563773294340735459766728
              * 10 ^ 60 + 464955951258537023646468811304767744088050632086560782671467)
              * 10 ^ 60 + 826593563794156620478560316456509702965115791524552809680384),
              0)
          562 = true := rfl
      change (562 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 1 3 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 1 3 r : ℚ))) ≤
          ((562 : ℝ) + 1) * Real.log 2
      rw [show kummerMinusInit45 1 3 = kummerToVec4_45 (1, 0, -1, 25) from rfl]
      exact h_cert_sound hchk
    · have hchk : p5KummerCheck4Step45
          (1, 1, 0, 120)
          (625, 605, -366, 21806)
          (594449984009025, 448913584305065, -1463907686375614, 10887885809379406)
          (64017189692665180952127350730113722868925167800092100414755625,
            330272447852074087126626861673911532501046588671550387519465705,
            -115957781328414590855937238525515687081658544527196564782640606,
            3292309910893311415358931406526590556606665084384111440848109806)
          (((((1940310717832
            * 10 ^ 60 + 893273277589236918586735811272570543402071722153546406815427)
            * 10 ^ 60 + 450226785046695134939748048950379144996824942467458800182283)
            * 10 ^ 60 + 667062666398519221445094911394328208946395358516128484565373)
            * 10 ^ 60 + 845058941845757319697921068188913404452819799231356133956025),
            -((((1043780310201
              * 10 ^ 60 + 775123638037975245394316926426047924970910578059490957909699)
              * 10 ^ 60 + 670184696924920685514578136769885963431728250415246755422542)
              * 10 ^ 60 + 119370978758730270488907783987424155890963159979502475335355)
              * 10 ^ 60 + 332617793623127207850984922046800794928321801353413229186935),
            -((((6751422936439
              * 10 ^ 60 + 384437337152942862990375095422002963548187892026242999019795)
              * 10 ^ 60 + 140062099017534287819413596819279875863442741352816710610719)
              * 10 ^ 60 + 350270629082444738497425074839057550788333740144745827795872)
              * 10 ^ 60 + 926428466883674091835409124949143386600869885194788912908574),
            -((((5441662760126
              * 10 ^ 60 + 684801243781587294710083055104456304309833468267251446806458)
              * 10 ^ 60 + 964210180054945495568289741692323472649165726935801722813216)
              * 10 ^ 60 + 953645972805252761261027234579895801403161137601732332196474)
              * 10 ^ 60 + 870957257879433639014167268511818332097790024638480415648594))
          10000 16 16 16
          (0, 0,
            ((((814851211747
              * 10 ^ 60 + 539113657968452745613355341012740604726701666233825769373187)
              * 10 ^ 60 + 377326926470111277582599847323950070214300240968988459541128)
              * 10 ^ 60 + 328267193880873696961961054729993496887215886694996797256580)
              * 10 ^ 60 + 252690357163627637878331613155167669408095461811294626900849),
              0)
          (((((2835321740077
            * 10 ^ 60 + 901528080935367897301734476730811633070899186697378296104732)
            * 10 ^ 60 + 962647418063424797240247963797355594177179990247044600342498)
            * 10 ^ 60 + 240090574940944335086307248636536363715696423814603740237554)
            * 10 ^ 60 + 661114244290979211266135923356569793256036366730246894476453),
            0, 0, 0)
          839 = true := rfl
      change (839 : ℝ) * Real.log 2 ≤
          naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 2 3 r : ℚ))) ∧
        naiveKummerHeight45 (kummerDup45^[4] (fun r => (kummerMinusInit45 2 3 r : ℚ))) ≤
          ((839 : ℝ) + 1) * Real.log 2
      rw [show kummerMinusInit45 2 3 = kummerToVec4_45 (1, 1, 0, 120) from rfl]
      exact h_cert_sound hchk
  · intro M hsymm hdiag hoff m
    set x0 : ℝ := (m 0 : ℝ)
    set x1 : ℝ := (m 1 : ℝ)
    set x2 : ℝ := (m 2 : ℝ)
    set x3 : ℝ := (m 3 : ℝ)
    set L : ℝ := Real.log 2
    have hL_gt : (0.6931471803 : ℝ) < L := Real.log_two_gt_d9
    have hL_pos : (0 : ℝ) < L := by linarith only [hL_gt]
    have hd0 : ((487 / 256 : ℝ) - 47 / 768) * L ≤ M 0 0 := by
      have h := (abs_le.mp (hdiag 0)).1
      simp only [kummerDiagBits45, Matrix.cons_val_zero] at h
      norm_num at h
      linarith only [h]
    have hd1 : ((317 / 256 : ℝ) - 47 / 768) * L ≤ M 1 1 := by
      have h := (abs_le.mp (hdiag 1)).1
      simp only [kummerDiagBits45, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      norm_num at h
      linarith only [h]
    have hd2 : ((275 / 256 : ℝ) - 47 / 768) * L ≤ M 2 2 := by
      have h := (abs_le.mp (hdiag 2)).1
      simp only [kummerDiagBits45, Matrix.cons_val] at h
      norm_num at h
      linarith only [h]
    have hd3 : ((279 / 256 : ℝ) - 47 / 768) * L ≤ M 3 3 := by
      have h := (abs_le.mp (hdiag 3)).1
      simp only [kummerDiagBits45, Matrix.cons_val] at h
      norm_num at h
      linarith only [h]
    have hoff_bound : ∀ (e a b : ℝ), |e| ≤ (47 / 1536 : ℝ) * L →
        -(47 / 1536 : ℝ) * L * (a ^ 2 + b ^ 2) ≤ 2 * e * a * b := by
      intro e a b he
      have hab : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
        rcases le_or_gt 0 (a * b) with h | h
        · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (a - b)]
        · rw [abs_of_neg h]; nlinarith [sq_nonneg (a + b)]
      have h1 : |2 * e * a * b| ≤ (47 / 1536 : ℝ) * L * (a ^ 2 + b ^ 2) := by
        calc |2 * e * a * b| = |e| * (2 * |a * b|) := by
              rw [show 2 * e * a * b = e * (2 * (a * b)) by ring, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ ((47 / 1536 : ℝ) * L) * (a ^ 2 + b ^ 2) :=
              mul_le_mul he hab (by positivity) (by positivity)
      linarith only [(abs_le.mp h1).1]
    have he01 : |M 0 1 - (-(141 / 512 : ℝ)) * L| ≤ (47 / 1536 : ℝ) * L := by
      have h := hoff 0 1 (by decide)
      simp only [kummerPlusBits45, kummerMinusBits45] at h
      convert h using 2; norm_num
    have he02 : |M 0 2 - (-(199 / 1024 : ℝ)) * L| ≤ (47 / 1536 : ℝ) * L := by
      have h := hoff 0 2 (by decide)
      simp only [kummerPlusBits45, kummerMinusBits45] at h
      convert h using 2; norm_num
    have he03 : |M 0 3 - (-(803 / 1024 : ℝ)) * L| ≤ (47 / 1536 : ℝ) * L := by
      have h := hoff 0 3 (by decide)
      simp only [kummerPlusBits45, kummerMinusBits45] at h
      convert h using 2; norm_num
    have he12 : |M 1 2 - (-(75 / 256 : ℝ)) * L| ≤ (47 / 1536 : ℝ) * L := by
      have h := hoff 1 2 (by decide)
      simp only [kummerPlusBits45, kummerMinusBits45] at h
      convert h using 2; norm_num
    have he13 : |M 1 3 - (3 / 32 : ℝ) * L| ≤ (47 / 1536 : ℝ) * L := by
      have h := hoff 1 3 (by decide)
      simp only [kummerPlusBits45, kummerMinusBits45] at h
      convert h using 2; norm_num
    have he23 : |M 2 3 - (-(135 / 256 : ℝ)) * L| ≤ (47 / 1536 : ℝ) * L := by
      have h := hoff 2 3 (by decide)
      simp only [kummerPlusBits45, kummerMinusBits45] at h
      convert h using 2; norm_num
    have hb01 := hoff_bound (M 0 1 - (-(141 / 512 : ℝ)) * L) x0 x1 he01
    have hb02 := hoff_bound (M 0 2 - (-(199 / 1024 : ℝ)) * L) x0 x2 he02
    have hb03 := hoff_bound (M 0 3 - (-(803 / 1024 : ℝ)) * L) x0 x3 he03
    have hb12 := hoff_bound (M 1 2 - (-(75 / 256 : ℝ)) * L) x1 x2 he12
    have hb13 := hoff_bound (M 1 3 - (3 / 32 : ℝ) * L) x1 x3 he13
    have hb23 := hoff_bound (M 2 3 - (-(135 / 256 : ℝ)) * L) x2 x3 he23
    have hd0x : ((487 / 256 : ℝ) - 47 / 768) * L * x0 ^ 2 ≤ M 0 0 * x0 ^ 2 :=
      mul_le_mul_of_nonneg_right hd0 (sq_nonneg x0)
    have hd1x : ((317 / 256 : ℝ) - 47 / 768) * L * x1 ^ 2 ≤ M 1 1 * x1 ^ 2 :=
      mul_le_mul_of_nonneg_right hd1 (sq_nonneg x1)
    have hd2x : ((275 / 256 : ℝ) - 47 / 768) * L * x2 ^ 2 ≤ M 2 2 * x2 ^ 2 :=
      mul_le_mul_of_nonneg_right hd2 (sq_nonneg x2)
    have hd3x : ((279 / 256 : ℝ) - 47 / 768) * L * x3 ^ 2 ≤ M 3 3 * x3 ^ 2 :=
      mul_le_mul_of_nonneg_right hd3 (sq_nonneg x3)
    have hQ_sos :
        (487 / 256 : ℝ) * x0 ^ 2 + (317 / 256 : ℝ) * x1 ^ 2 +
        (275 / 256 : ℝ) * x2 ^ 2 + (279 / 256 : ℝ) * x3 ^ 2 +
        2 * (-(141 / 512 : ℝ)) * x0 * x1 + 2 * (-(199 / 1024 : ℝ)) * x0 * x2 +
        2 * (-(803 / 1024 : ℝ)) * x0 * x3 + 2 * (-(75 / 256 : ℝ)) * x1 * x2 +
        2 * (3 / 32 : ℝ) * x1 * x3 + 2 * (-(135 / 256 : ℝ)) * x2 * x3 -
        (19 / 100 : ℝ) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) =
        (10959 / 6400 : ℝ) * (x0 - (1175 / 7306 : ℝ) * x1 - (4975 / 43836 : ℝ) * x2 -
          (20075 / 43836 : ℝ) * x3) ^ 2 +
        (93890033 / 93516800 : ℝ) * (x1 - (60640625 / 187780066 : ℝ) * x2 -
          (6053725 / 187780066 : ℝ) * x3) ^ 2 +
        (5461862105339 / 7210754534400 : ℝ) * (x2 - (4519655288375 / 5461862105339 : ℝ) * x3) ^ 2 +
        (734496932334801 / 34955917474169600 : ℝ) * x3 ^ 2 := by ring
    have hQ_nn : (0 : ℝ) ≤
        (487 / 256 : ℝ) * x0 ^ 2 + (317 / 256 : ℝ) * x1 ^ 2 +
        (275 / 256 : ℝ) * x2 ^ 2 + (279 / 256 : ℝ) * x3 ^ 2 +
        2 * (-(141 / 512 : ℝ)) * x0 * x1 + 2 * (-(199 / 1024 : ℝ)) * x0 * x2 +
        2 * (-(803 / 1024 : ℝ)) * x0 * x3 + 2 * (-(75 / 256 : ℝ)) * x1 * x2 +
        2 * (3 / 32 : ℝ) * x1 * x3 + 2 * (-(135 / 256 : ℝ)) * x2 * x3 -
        (19 / 100 : ℝ) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
      rw [hQ_sos]; positivity
    have hQL : (0 : ℝ) ≤ L * (
        (487 / 256 : ℝ) * x0 ^ 2 + (317 / 256 : ℝ) * x1 ^ 2 +
        (275 / 256 : ℝ) * x2 ^ 2 + (279 / 256 : ℝ) * x3 ^ 2 +
        2 * (-(141 / 512 : ℝ)) * x0 * x1 + 2 * (-(199 / 1024 : ℝ)) * x0 * x2 +
        2 * (-(803 / 1024 : ℝ)) * x0 * x3 + 2 * (-(75 / 256 : ℝ)) * x1 * x2 +
        2 * (3 / 32 : ℝ) * x1 * x3 + 2 * (-(135 / 256 : ℝ)) * x2 * x3 -
        (19 / 100 : ℝ) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)) :=
      mul_nonneg (le_of_lt hL_pos) hQ_nn
    have hsum_exp : ∑ i : Fin 4, ∑ j : Fin 4, (m i : ℝ) * (m j : ℝ) * M i j =
        M 0 0 * x0 ^ 2 + M 1 1 * x1 ^ 2 + M 2 2 * x2 ^ 2 + M 3 3 * x3 ^ 2 +
        2 * M 0 1 * x0 * x1 + 2 * M 0 2 * x0 * x2 + 2 * M 0 3 * x0 * x3 +
        2 * M 1 2 * x1 * x2 + 2 * M 1 3 * x1 * x3 + 2 * M 2 3 * x2 * x3 := by
      simp only [Fin.sum_univ_four, hsymm 1 0, hsymm 2 0, hsymm 3 0,
        hsymm 2 1, hsymm 3 1, hsymm 3 2]
      change x0 * x0 * M 0 0 + x0 * x1 * M 0 1 + x0 * x2 * M 0 2 + x0 * x3 * M 0 3 +
        (x1 * x0 * M 0 1 + x1 * x1 * M 1 1 + x1 * x2 * M 1 2 + x1 * x3 * M 1 3) +
        (x2 * x0 * M 0 2 + x2 * x1 * M 1 2 + x2 * x2 * M 2 2 + x2 * x3 * M 2 3) +
        (x3 * x0 * M 0 3 + x3 * x1 * M 1 3 + x3 * x2 * M 2 3 + x3 * x3 * M 3 3) = _
      ring
    rw [hsum_exp]
    have hnorm_nn : (0 : ℝ) ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by positivity
    have hcomb : (1421 / 38400 : ℝ) * L * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
        M 0 0 * x0 ^ 2 + M 1 1 * x1 ^ 2 + M 2 2 * x2 ^ 2 + M 3 3 * x3 ^ 2 +
        2 * M 0 1 * x0 * x1 + 2 * M 0 2 * x0 * x2 + 2 * M 0 3 * x0 * x3 +
        2 * M 1 2 * x1 * x2 + 2 * M 1 3 * x1 * x3 + 2 * M 2 3 * x2 * x3 := by
      linarith only [hQL, hd0x, hd1x, hd2x, hd3x, hb01, hb02, hb03, hb12, hb13, hb23]
    have hcoeff : (1 / 40 : ℝ) ≤ (1421 / 38400 : ℝ) * L := by linarith only [hL_gt]
    calc (1 / 40 : ℝ) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)
        ≤ ((1421 / 38400 : ℝ) * L) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff hnorm_nn
      _ ≤ _ := hcomb

end SingmastersConjecture
