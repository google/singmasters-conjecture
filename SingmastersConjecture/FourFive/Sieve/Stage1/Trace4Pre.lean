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
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Sieve.Defs

/-!
# Mordell–Weil Sieve Stage 1 Trace4Pre (Pillar 6)

Proves `sieve45_stage1_trace_4_pre` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Trace4Pre`). -/
theorem sieve45_stage1_trace_4_pre (m : Fin 4 → ℤ)
    (hmod2 : (fun i => (m i : ZMod 2)) = ![1, 1, 1, 1])
    (hfilt_0 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (2 : ℤ) + qd2 * (0 : ℤ) + qd3 * (6 : ℤ) →
    (Nat.testBit 0x5368f6 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 6 + ((2 * n0 +
      5 * n1 + 1 * n3) % 6))) = true))
    (hfilt_1 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (8 : ℤ) + qd2 * (12 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x8a20848900c1824502 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 +
      1 * n2) % 2)) * 18 + ((17 * n0 + 14 * n1 + 12 * n2 + 1 * n3) % 18))) = true))
    (hfilt_2 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (4 : ℤ) + qd1 * (4 : ℤ) + qd2 * (6 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x6 (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3))) = true))
    (hfilt_3 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (4 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x132 (((1 * n0 + 4 * n1 + 8 * n2 + 1 * n3) % 9))) = true))
    (hfilt_4 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (6 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (12 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (6 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x790fb6d5f (((1 * n0 + 1 * n2) % 2) * 18 + ((2 * n0 + 14 * n1 + 15 * n2 +
      1 * n3) % 18)) && Nat.testBit 0x3e (((3 * n0 + 2 * n1 + 4 * n2 + 4 * n3) % 6))) = true))
    : ∃ r0 r1 r2 r3 : ℕ, r0 < 16384 ∧ r1 < 16384 ∧ r2 < 16384 ∧
    (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) ∈ [30787667836929, 48378780106753,
      65974724214785, 30789278449665, 48380390719489, 65971502989313, 57175410032641,
      74771354140673, 13197629210625, 57178631258113, 74769743527937, 13196018597889,
      21992111685633, 39583223955457, 57179168063489, 21993722298369, 39584834568193,
      57175946838017, 74767596077057, 13198702985217, 30789815255041, 74770817302529,
      13197092372481, 30788204642305, 74768669818881, 13194944888833, 30790888996865,
      74767059206145, 13198166114305, 30789278384129, 48382538235905, 65973650505729,
      4399925575681, 48380927623169, 65972039892993, 4398314962945] ∧
    ∃ q0 q1 q2 q3 : ℤ,
      m 0 = (r0 : ℤ) + q0 * (2 : ℤ) ∧
      m 1 = (r1 : ℤ) + q0 * (0 : ℤ) + q1 * (6 : ℤ) ∧
      m 2 = (r2 : ℤ) + q0 * (10 : ℤ) + q1 * (12 : ℤ) + q2 * (18 : ℤ) ∧
      m 3 = (r3 : ℤ) + q0 * (8 : ℤ) + q1 * (6 : ℤ) + q2 * (0 : ℤ) + q3 * (18 : ℤ) :=
  by
  have hdiv_lt : ∀ (z : ℤ) (s : ℕ), 0 < s →
      (z % (s : ℤ)).toNat < s ∧ ((z % (s : ℤ)).toNat : ℤ) = z % (s : ℤ) ∧ z =
        (s : ℤ) * (z / (s : ℤ)) + ((z % (s : ℤ)).toNat : ℤ) := by
    clear * -; intro z s hs
    have hnn := Int.emod_nonneg z (by omega : (s : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < s)
    have hca := Int.toNat_of_nonneg hnn
    exact ⟨by omega, hca, by linarith only [Int.mul_ediv_add_emod z (s : ℤ), hca]⟩
  have htonat2 : ∀ a b s : ℕ, a * s + b = ((a : ℤ) * (s : ℤ) + (b : ℤ)).toNat := by
    clear * -; intro a b s
    have h : (a : ℤ) * (s : ℤ) + (b : ℤ) = ((a * s + b : ℕ) : ℤ) := by push_cast; rfl
    rw [h, Int.toNat_natCast]
  have htonat3 : ∀ a b c s1 s2 : ℕ, (a * s1 + b) * s2 + c = (((a : ℤ) * (s1 : ℤ) +
      (b : ℤ)) * (s2 : ℤ) + (c : ℤ)).toNat := by
    clear * -; intro a b c s1 s2
    have h : ((a : ℤ) * (s1 : ℤ) + (b : ℤ)) * (s2 : ℤ) + (c : ℤ) =
        (((a * s1 + b) * s2 + c : ℕ) : ℤ) := by push_cast; rfl
    rw [h, Int.toNat_natCast]
  have hunpack : ∀ a b c d : ℕ, a < 16384 → b < 16384 → c < 16384 →
      let pk := a + 16384 * (b + 16384 * (c + 16384 * d))
      pk % 16384 = a ∧ (pk / 16384) % 16384 = b ∧ ((pk / 16384) / 16384) % 16384 =
        c ∧ ((pk / 16384) / 16384) / 16384 = d := by
    clear * -; intro a b c d ha hb hc
    have hq1 : (a + 16384 * (b + 16384 * (c + 16384 * d))) / 16384 = b + 16384 * (c + 16384 * d) :=
        by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hq2 : (b + 16384 * (c + 16384 * d)) / 16384 = c + 16384 * d := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hq3 : (c + 16384 * d) / 16384 = d := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc, Nat.zero_add]
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
           by rw [hq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb],
           by rw [hq1, hq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc],
           by rw [hq1, hq2, hq3]⟩
  have hnat_sub_div : ∀ a b d : ℕ, b ≤ a → (a : ℤ) = (((a - b) % d : ℕ) : ℤ) + (b : ℤ) +
      (((a - b) / d : ℕ) : ℤ) * (d : ℤ) := by
    clear * -; intro a b d hle
    have h1 : a = (a - b) % d + b + ((a - b) / d) * d := by
      calc a = (a - b) + b := (Nat.sub_add_cancel hle).symm
        _ = (d * ((a - b) / d) + (a - b) % d) + b := by rw [Nat.div_add_mod]
        _ = (a - b) % d + b + ((a - b) / d) * d := by ring
    exact_mod_cast h1
  have hnat_div_z : ∀ a d : ℕ, (a : ℤ) = ((a % d : ℕ) : ℤ) + ((a / d : ℕ) : ℤ) * (d : ℤ) := by
    clear * -; intro a d
    have h1 : a = a % d + (a / d) * d := by
      calc a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
        _ = a % d + (a / d) * d := by ring
    exact_mod_cast h1
  have hstep_mem : ∀ (f : Nat → List Nat → List Nat),
      (∀ x acc y, y ∈ acc → y ∈ f x acc) →
      ∀ (xs : List Nat) (x y : Nat), x ∈ xs → (∀ acc, y ∈ f x acc) →
      y ∈ @List.rec Nat (fun _ => List Nat) ([] : List Nat) (fun hd _ ih => f hd ih) xs := by
    clear * -; intro f hmono xs x y hmem hf; induction xs with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hf _
      · exact hmono hd _ y (ih htl)
  have hnat_rec_mem : ∀ (g : ℕ → List ℕ → List ℕ),
      (∀ ti a y, y ∈ a → y ∈ g ti a) →
      ∀ (n : ℕ) (acc : List ℕ) (t y : ℕ), t < n → (∀ a, y ∈ g t a) →
        y ∈ @Nat.rec (fun _ => List ℕ) acc g n := by
    clear * -; intro g hmono n; induction n with
    | zero => intro _ t _ ht; exact absurd ht (Nat.not_lt_zero _)
    | succ k ih =>
      intro acc t y ht hg
      by_cases heq : t = k
      · subst heq; exact hg _
      · exact hmono k _ y (ih acc t y (lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) heq) hg)
  have hall_mem : ∀ (p : Nat → Bool) (xs : List Nat),
      @List.rec Nat (fun _ => Bool) true (fun hd _ ih => p hd && ih) xs = true →
      ∀ x, x ∈ xs → p x = true := by
    clear * -; intro p xs; induction xs with
    | nil => intro _ x hx; cases hx
    | cons hd tl ih =>
      intro h x hx; simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · exact h.1
      · exact ih h.2 x htl
  let HNF (h00 h01 h02 h03 h11 h12 h13 h22 h23 h33 : ℕ) (xs : List ℕ) : Prop :=
    ∃ r0 r1 r2 r3 : ℕ, r0 < 16384 ∧ r1 < 16384 ∧ r2 < 16384 ∧
      (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) ∈ xs ∧
      ∃ q0 q1 q2 q3 : ℤ,
        m 0 = (r0 : ℤ) + q0 * (h00 : ℤ) ∧
        m 1 = (r1 : ℤ) + q0 * (h01 : ℤ) + q1 * (h11 : ℤ) ∧
        m 2 = (r2 : ℤ) + q0 * (h02 : ℤ) + q1 * (h12 : ℤ) + q2 * (h22 : ℤ) ∧
        m 3 = (r3 : ℤ) + q0 * (h03 : ℤ) + q1 * (h13 : ℤ) + q2 * (h23 : ℤ) + q3 * (h33 : ℤ)
  let pushH (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 : ℕ)
      (filt : ℕ → ℕ → ℕ → ℕ → Bool) (pk ti : ℕ) (acc : List ℕ) : List ℕ :=
    let u0 := pk % 16384; let q1 := pk / 16384; let u1 := q1 % 16384; let q2 :=
        q1 / 16384; let u2 := q2 % 16384; let u3 := q2 / 16384
    let c0 := u0 + ti * hk0; let d0 := c0 / hn00; let n0 := c0 % hn00
    let s1 := u1 + ti * hk1 + pad1 - d0 * hn01; let d1 := s1 / hn11; let n1 := s1 % hn11
    let s2 := u2 + ti * hk2 + pad2 - (d0 * hn02 + d1 * hn12); let d2 := s2 / hn22; let n2 :=
        s2 % hn22
    let s3 := u3 + ti * hk3 + pad3 - (d0 * hn03 + d1 * hn13 + d2 * hn23); let n3 := s3 % hn33
    match filt n0 n1 n2 n3 with
    | true => (n0 + 16384 * (n1 + 16384 * (n2 + 16384 * n3))) :: acc | false => acc
  let stepH (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx
      : ℕ) (filt : ℕ → ℕ → ℕ → ℕ → Bool) (xs : List ℕ) : List ℕ :=
    @List.rec ℕ (fun _ => List ℕ) ([] : List ℕ) (fun pk _ acc => @Nat.rec (fun _ => List ℕ) acc (fun
      ti a => pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3
      filt pk ti a) s_idx) xs
  have htrans_gen : ∀ (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2
      pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 : ℕ),
      (0 < s_idx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
       hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧
       pad1 = P1 * hn11 ∧ pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
       (16383 + (s_idx - 1) * hk0) / hn00 ≤ max_d0 ∧ max_d0 * hn01 ≤ pad1 ∧
       (16383 + (s_idx - 1) * hk1 + pad1) / hn11 ≤ max_d1 ∧ max_d0 * hn02 + max_d1 * hn12 ≤ pad2 ∧
       (16383 + (s_idx - 1) * hk2 + pad2) / hn22 ≤ max_d2 ∧ max_d0 * hn03 + max_d1 * hn13 +
         max_d2 * hn23 ≤ pad3) →
      ∀ (filt : ℕ → ℕ → ℕ → ℕ → Bool) (r0 r1 r2 r3 : ℕ), r0 < 16384 → r1 < 16384 → r2 < 16384 →
      ∀ (t : ℕ), t < s_idx → ∀ (xs : List ℕ), (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) ∈ xs →
      ∀ (qp0 qp1 qp2 qp3 : ℤ),
        m 0 = ((r0 + t * hk0 : ℕ) : ℤ) + qp0 * (hn00 : ℤ) →
        m 1 = ((r1 + t * hk1 : ℕ) : ℤ) + qp0 * (hn01 : ℤ) + qp1 * (hn11 : ℤ) →
        m 2 = ((r2 + t * hk2 : ℕ) : ℤ) + qp0 * (hn02 : ℤ) + qp1 * (hn12 : ℤ) + qp2 * (hn22 : ℤ) →
        m 3 = ((r3 + t * hk3 : ℕ) : ℤ) + qp0 * (hn03 : ℤ) + qp1 * (hn13 : ℤ) + qp2 * (hn23 : ℤ) +
          qp3 * (hn33 : ℤ) →
        (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
          m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) → m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) →
          m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) →
          m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) +
            qd3 * (hn33 : ℤ) →
          filt n0 n1 n2 n3 = true) →
        HNF hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 (stepH hk0 hk1 hk2 hk3 hn00 hn01 hn02
          hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx filt xs) := by
    clear * - hnat_sub_div hnat_div_z hstep_mem hnat_rec_mem hunpack
    intro hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 P1 P2 P3
      s_idx max_d0 max_d1 max_d2 hconds
    rcases hconds with ⟨hs_pos, hp0, hp1, hp2, hp3, hle0, hle1, hle2, hpad1, hpad2, hpad3, hd0b,
        hb1, hd1b, hb2, hd2b, hb3⟩
    intro filt r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t ht_lt xs hrmem qp0 qp1 qp2 qp3 hm0 hm1 hm2 hm3
      hfilt
    set c0 : ℕ := r0 + t * hk0; set c1 : ℕ := r1 + t * hk1; set c2 : ℕ :=
        r2 + t * hk2; set c3 : ℕ := r3 + t * hk3
    set d0 : ℕ := c0 / hn00; set n0 : ℕ := c0 % hn00
    set s1 : ℕ := c1 + pad1 - d0 * hn01; set d1 : ℕ := s1 / hn11; set n1 : ℕ := s1 % hn11
    set s2 : ℕ := c2 + pad2 - (d0 * hn02 + d1 * hn12); set d2 : ℕ := s2 / hn22; set n2 : ℕ :=
        s2 % hn22
    set s3 : ℕ := c3 + pad3 - (d0 * hn03 + d1 * hn13 + d2 * hn23); set n3 : ℕ := s3 % hn33
    have hr0_le : r0 ≤ 16383 := Nat.le_pred_of_lt hr0_lt
    have hr1_le : r1 ≤ 16383 := Nat.le_pred_of_lt hr1_lt
    have hr2_le : r2 ≤ 16383 := Nat.le_pred_of_lt hr2_lt
    have ht_le : t ≤ s_idx - 1 := Nat.le_pred_of_lt ht_lt
    have hc0_le : c0 ≤ 16383 + (s_idx - 1) * hk0 :=
        Nat.add_le_add hr0_le (Nat.mul_le_mul_right _ ht_le)
    have hd0_le : d0 ≤ max_d0 := Nat.le_trans (Nat.div_le_div_right hc0_le) hd0b
    have hge1 : d0 * hn01 ≤ c1 + pad1 :=
        Nat.le_trans (Nat.mul_le_mul_right _ hd0_le) (Nat.le_trans hb1 (Nat.le_add_left _ _))
    have hc1_le : c1 + pad1 ≤ 16383 + (s_idx - 1) * hk1 + pad1 :=
        Nat.add_le_add_right (Nat.add_le_add hr1_le (Nat.mul_le_mul_right _ ht_le)) _
    have hd1_le : d1 ≤ max_d1 :=
        Nat.le_trans (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) hc1_le)) hd1b
    have hge2 : d0 * hn02 + d1 * hn12 ≤ c2 + pad2 :=
        Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hd0_le) (Nat.mul_le_mul_right _
        hd1_le)) (Nat.le_trans hb2 (Nat.le_add_left _ _))
    have hc2_le : c2 + pad2 ≤ 16383 + (s_idx - 1) * hk2 + pad2 :=
        Nat.add_le_add_right (Nat.add_le_add hr2_le (Nat.mul_le_mul_right _ ht_le)) _
    have hd2_le : d2 ≤ max_d2 :=
        Nat.le_trans (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) hc2_le)) hd2b
    have hge3 : d0 * hn03 + d1 * hn13 + d2 * hn23 ≤ c3 + pad3 :=
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hd0_le)
        (Nat.mul_le_mul_right _ hd1_le)) (Nat.mul_le_mul_right _ hd2_le)) (Nat.le_trans hb3
        (Nat.le_add_left _ _))
    have hc0_z : (c0 : ℤ) = (n0 : ℤ) + (d0 : ℤ) * (hn00 : ℤ) := hnat_div_z c0 hn00
    have hc1_z : (c1 : ℤ) + (pad1 : ℤ) = (n1 : ℤ) + (d0 : ℤ) * (hn01 : ℤ) +
        (d1 : ℤ) * (hn11 : ℤ) := by
      have h := hnat_sub_div (c1 + pad1) (d0 * hn01) hn11 hge1
      simp only [Nat.cast_add, Nat.cast_mul] at h; exact h
    have hc2_z : (c2 : ℤ) + (pad2 : ℤ) = (n2 : ℤ) + ((d0 : ℤ) * (hn02 : ℤ) +
        (d1 : ℤ) * (hn12 : ℤ)) + (d2 : ℤ) * (hn22 : ℤ) := by
      have h := hnat_sub_div (c2 + pad2) (d0 * hn02 + d1 * hn12) hn22 hge2
      simp only [Nat.cast_add, Nat.cast_mul] at h; exact h
    have hc3_z : (c3 : ℤ) + (pad3 : ℤ) = (n3 : ℤ) + ((d0 : ℤ) * (hn03 : ℤ) +
        (d1 : ℤ) * (hn13 : ℤ) + (d2 : ℤ) * (hn23 : ℤ)) + ((s3 / hn33 : ℕ) : ℤ) * (hn33 : ℤ) := by
      have h := hnat_sub_div (c3 + pad3) (d0 * hn03 + d1 * hn13 + d2 * hn23) hn33 hge3
      simp only [Nat.cast_add, Nat.cast_mul] at h; exact h
    have hpad1z : (pad1 : ℤ) = (P1 : ℤ) * (hn11 : ℤ) := by exact_mod_cast hpad1
    have hpad2z : (pad2 : ℤ) = (P1 : ℤ) * (hn12 : ℤ) + (P2 : ℤ) * (hn22 : ℤ) := by
      exact_mod_cast hpad2
    have hpad3z : (pad3 : ℤ) = (P1 : ℤ) * (hn13 : ℤ) + (P2 : ℤ) * (hn23 : ℤ) +
        (P3 : ℤ) * (hn33 : ℤ) := by exact_mod_cast hpad3
    set qd0 : ℤ := qp0 + (d0 : ℤ)
    set qd1 : ℤ := qp1 + (d1 : ℤ) - (P1 : ℤ)
    set qd2 : ℤ := qp2 + (d2 : ℤ) - (P2 : ℤ)
    set qd3 : ℤ := qp3 + ((s3 / hn33 : ℕ) : ℤ) - (P3 : ℤ)
    have hm0' : m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) := by rw [hm0]; linear_combination hc0_z
    have hm1' : m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) := by
      rw [hm1]; linear_combination hc1_z - hpad1z
    have hm2' : m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) := by
      rw [hm2]; linear_combination hc2_z - hpad2z
    have hm3' : m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) +
        qd3 * (hn33 : ℤ) := by rw [hm3]; linear_combination hc3_z - hpad3z
    have hok_f := hfilt n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    rcases hunpack r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt with ⟨hpk_u0, hpk_u1, hpk_u2, hpk_u3⟩
    have hpush_mono : ∀ pk ti acc y, y ∈ acc →
        y ∈ pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3
        filt pk ti acc := by
      intro pk ti acc y hy; dsimp only [pushH]; split
      · exact List.mem_cons_of_mem _ hy
      · exact hy
    have hhit_t : ∀ acc, (n0 + 16384 * (n1 + 16384 * (n2 + 16384 *
        n3))) ∈ pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2
        pad3 filt (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) t acc := by
      intro acc; dsimp only [pushH]; rw [hpk_u0, hpk_u1, hpk_u2, hpk_u3,
        hok_f]; exact List.mem_cons_self
    have hhit_all : ∀ acc, (n0 + 16384 * (n1 + 16384 * (n2 + 16384 *
        n3))) ∈ @Nat.rec (fun _ => List ℕ) acc (fun ti a => pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02
        hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 filt (r0 + 16384 * (r1 + 16384 * (r2 +
        16384 * r3))) ti a) s_idx :=
      fun acc => hnat_rec_mem (fun ti a => pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13
        hn22 hn23 hn33 pad1 pad2 pad3 filt _ ti a) (hpush_mono _) s_idx acc t _ ht_lt hhit_t
    have hmono_all : ∀ pk steps acc y, y ∈ acc →
        y ∈ @Nat.rec (fun _ => List ℕ) acc (fun ti a => pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03
        hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 filt pk ti a) steps := by
      intro pk steps; induction steps with
      | zero => intro acc y hy; exact hy
      | succ k ih => intro acc y hy; exact hpush_mono pk k _ y (ih acc y hy)
    have hmem' :=
        hstep_mem (fun pk acc => @Nat.rec (fun _ => List ℕ) acc (fun ti a => pushH hk0 hk1 hk2 hk3
        hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 filt pk ti a) s_idx) (fun
        pk acc y hy => hmono_all pk s_idx acc y hy) xs _ _ hrmem hhit_all
    exact ⟨n0, n1, n2, n3, lt_of_lt_of_le (Nat.mod_lt _ hp0) hle0,
        lt_of_lt_of_le (Nat.mod_lt _ hp1) hle1, lt_of_lt_of_le (Nat.mod_lt _ hp2) hle2, hmem', qd0,
        qd1, qd2, qd3, hm0', hm1', hm2', hm3'⟩
  let filt_0 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x5368f6 ((((1 * n0 + 1 * n1) % 2) * 2 +
      ((1 * n0 + 1 * n2) % 2)) * 6 + ((2 * n0 + 5 * n1 + 1 * n3) % 6))
  let filt_1 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x8a20848900c1824502 ((((1 * n0 +
      1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 18 + ((17 * n0 + 14 * n1 + 12 * n2 +
      1 * n3) % 18))
  let filt_2 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x6 (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3))
  let filt_3 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x132 (((1 * n0 + 4 * n1 + 8 * n2 +
      1 * n3) % 9))
  let filt_4 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x790fb6d5f (((1 * n0 + 1 * n2) % 2) * 18 +
      ((2 * n0 + 14 * n1 + 15 * n2 + 1 * n3) % 18)) && Nat.testBit 0x3e (((3 * n0 + 2 * n1 +
      4 * n2 + 4 * n3) % 6))
  have step1 : ∀ (hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12
      hn13 hn22 hn23 hn33 : ℕ)
      (c01 c02 c03 c12 c13 c23 : ℤ) (pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 : ℕ),
      (0 < s_idx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
       hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧
       pad1 = P1 * hn11 ∧ pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
       (16383 + (s_idx - 1) * 0) / hn00 ≤ max_d0 ∧ max_d0 * hn01 ≤ pad1 ∧
       (16383 + (s_idx - 1) * hp11 + pad1) / hn11 ≤ max_d1 ∧ max_d0 * hn02 + max_d1 * hn12 ≤ pad2 ∧
       (16383 + (s_idx - 1) * hp12 + pad2) / hn22 ≤ max_d2 ∧ max_d0 * hn03 + max_d1 * hn13 +
         max_d2 * hn23 ≤ pad3) →
      ((hn00 : ℤ) = (hp00 : ℤ) ∧ (hn01 : ℤ) = (hp01 : ℤ) + c01 * (hp11 : ℤ) ∧ (hn02 : ℤ) =
        (hp02 : ℤ) + c01 * (hp12 : ℤ) + c02 * (hp22 : ℤ) ∧ (hn03 : ℤ) =
        (hp03 : ℤ) + c01 * (hp13 : ℤ) + c02 * (hp23 : ℤ) + c03 * (hp33 : ℤ) ∧ (hn11 : ℤ) =
        (s_idx : ℤ) * (hp11 : ℤ) ∧ (hn12 : ℤ) = (s_idx : ℤ) * (hp12 : ℤ) +
        c12 * (hp22 : ℤ) ∧ (hn13 : ℤ) = (s_idx : ℤ) * (hp13 : ℤ) + c12 * (hp23 : ℤ) +
        c13 * (hp33 : ℤ) ∧ (hn22 : ℤ) = (hp22 : ℤ) ∧ (hn23 : ℤ) =
        (hp23 : ℤ) + c23 * (hp33 : ℤ) ∧ (hn33 : ℤ) = (hp33 : ℤ)) →
      ∀ (filt : ℕ → ℕ → ℕ → ℕ → Bool) (xs : List ℕ),
      HNF hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 xs →
      (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
        m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) → m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) →
        m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) →
        m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) + qd3 * (hn33 : ℤ) →
        filt n0 n1 n2 n3 = true) →
      HNF hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 (stepH 0 hp11 hp12 hp13 hn00 hn01 hn02
        hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx filt xs) := by
    clear * - htrans_gen hdiv_lt
    intro hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22
      hn23 hn33 c01 c02 c03 c12 c13 c23 pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds
      hmat filt xs hs hfilt
    rcases hmat with ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩
    rcases hs with ⟨r0, r1, r2, r3, hr0_lt, hr1_lt, hr2_lt, hrmem, q0, q1, q2, q3, hm0, hm1, hm2,
        hm3⟩
    let num : ℤ := q1 - q0 * c01; have hnum_d : num = q1 - q0 * c01 := rfl
    let qp1 : ℤ := num / (s_idx : ℤ); let t : ℕ := (num % (s_idx : ℤ)).toNat
    rcases hdiv_lt num s_idx hbnds.1 with ⟨ht_lt, _, hnum_eq⟩
    have hnum_eq' : num = (s_idx : ℤ) * qp1 + (t : ℤ) := hnum_eq
    have hq1_eq : q1 = (s_idx : ℤ) * qp1 + (t : ℤ) + (q0 * c01) := by
      linear_combination hnum_eq' - hnum_d
    let qp2 : ℤ := q2 - q0 * c02 - qp1 * c12; have hqp2_d : qp2 = q2 - q0 * c02 - qp1 * c12 := rfl
    have hq2_eq : q2 = qp2 + (q0 * c02 + qp1 * c12) := by linear_combination -hqp2_d
    let qp3 : ℤ := q3 - q0 * c03 - qp1 * c13 - qp2 * c23; have hqp3_d : qp3 =
        q3 - q0 * c03 - qp1 * c13 - qp2 * c23 := rfl
    have hq3_eq : q3 = qp3 + (q0 * c03 + qp1 * c13 + qp2 * c23) := by linear_combination -hqp3_d
    have hcm0 : m 0 = ((r0 + t * 0 : ℕ) : ℤ) + q0 * (hn00 : ℤ) := by rw [hm0, e00]; push_cast; ring
    have hcm1 : m 1 = ((r1 + t * hp11 : ℕ) : ℤ) + q0 * (hn01 : ℤ) + qp1 * (hn11 : ℤ) := by
      rw [hm1, hq1_eq, e01, e11]; push_cast; ring
    have hcm2 : m 2 = ((r2 + t * hp12 : ℕ) : ℤ) + q0 * (hn02 : ℤ) + qp1 * (hn12 : ℤ) +
        qp2 * (hn22 : ℤ) := by rw [hm2, hq1_eq, hq2_eq, e02, e12, e22]; push_cast; ring
    have hcm3 : m 3 = ((r3 + t * hp13 : ℕ) : ℤ) + q0 * (hn03 : ℤ) + qp1 * (hn13 : ℤ) +
        qp2 * (hn23 : ℤ) + qp3 * (hn33 : ℤ) := by
          rw [hm3, hq1_eq, hq2_eq, hq3_eq, e03, e13, e23, e33]; push_cast; ring
    exact htrans_gen 0 hp11 hp12 hp13 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2
        pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds filt r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t ht_lt
        xs hrmem q0 qp1 qp2 qp3 hcm0 hcm1 hcm2 hcm3 hfilt
  have step2 : ∀ (hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12
      hn13 hn22 hn23 hn33 : ℕ)
      (c01 c02 c03 c12 c13 c23 : ℤ) (pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 : ℕ),
      (0 < s_idx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
       hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧
       pad1 = P1 * hn11 ∧ pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
       (16383 + (s_idx - 1) * 0) / hn00 ≤ max_d0 ∧ max_d0 * hn01 ≤ pad1 ∧
       (16383 + (s_idx - 1) * 0 + pad1) / hn11 ≤ max_d1 ∧ max_d0 * hn02 + max_d1 * hn12 ≤ pad2 ∧
       (16383 + (s_idx - 1) * hp22 + pad2) / hn22 ≤ max_d2 ∧ max_d0 * hn03 + max_d1 * hn13 +
         max_d2 * hn23 ≤ pad3) →
      ((hn00 : ℤ) = (hp00 : ℤ) ∧ (hn01 : ℤ) = (hp01 : ℤ) ∧ (hn02 : ℤ) =
        (hp02 : ℤ) + c02 * (hp22 : ℤ) ∧ (hn03 : ℤ) = (hp03 : ℤ) + c02 * (hp23 : ℤ) +
        c03 * (hp33 : ℤ) ∧ (hn11 : ℤ) = (hp11 : ℤ) ∧ (hn12 : ℤ) =
        (hp12 : ℤ) + c12 * (hp22 : ℤ) ∧ (hn13 : ℤ) = (hp13 : ℤ) + c12 * (hp23 : ℤ) +
        c13 * (hp33 : ℤ) ∧ (hn22 : ℤ) = (s_idx : ℤ) * (hp22 : ℤ) ∧ (hn23 : ℤ) =
        (s_idx : ℤ) * (hp23 : ℤ) + c23 * (hp33 : ℤ) ∧ (hn33 : ℤ) = (hp33 : ℤ)) →
      ∀ (filt : ℕ → ℕ → ℕ → ℕ → Bool) (xs : List ℕ),
      HNF hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 xs →
      (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
        m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) → m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) →
        m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) →
        m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) + qd3 * (hn33 : ℤ) →
        filt n0 n1 n2 n3 = true) →
      HNF hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 (stepH 0 0 hp22 hp23 hn00 hn01 hn02 hn03
        hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx filt xs) := by
    clear * - htrans_gen hdiv_lt
    intro hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22
      hn23 hn33 c01 c02 c03 c12 c13 c23 pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds
      hmat filt xs hs hfilt
    rcases hmat with ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩
    rcases hs with ⟨r0, r1, r2, r3, hr0_lt, hr1_lt, hr2_lt, hrmem, q0, q1, q2, q3, hm0, hm1, hm2,
        hm3⟩
    let num : ℤ := q2 - q0 * c02 - q1 * c12; have hnum_d : num = q2 - q0 * c02 - q1 * c12 := rfl
    let qp2 : ℤ := num / (s_idx : ℤ); let t : ℕ := (num % (s_idx : ℤ)).toNat
    rcases hdiv_lt num s_idx hbnds.1 with ⟨ht_lt, _, hnum_eq⟩
    have hnum_eq' : num = (s_idx : ℤ) * qp2 + (t : ℤ) := hnum_eq
    have hq2_eq : q2 = (s_idx : ℤ) * qp2 + (t : ℤ) + (q0 * c02 + q1 * c12) := by
      linear_combination hnum_eq' - hnum_d
    let qp3 : ℤ := q3 - q0 * c03 - q1 * c13 - qp2 * c23; have hqp3_d : qp3 =
        q3 - q0 * c03 - q1 * c13 - qp2 * c23 := rfl
    have hq3_eq : q3 = qp3 + (q0 * c03 + q1 * c13 + qp2 * c23) := by linear_combination -hqp3_d
    have hcm0 : m 0 = ((r0 + t * 0 : ℕ) : ℤ) + q0 * (hn00 : ℤ) := by rw [hm0, e00]; push_cast; ring
    have hcm1 : m 1 = ((r1 + t * 0 : ℕ) : ℤ) + q0 * (hn01 : ℤ) + q1 * (hn11 : ℤ) := by
      rw [hm1, e01, e11]; push_cast; ring
    have hcm2 : m 2 = ((r2 + t * hp22 : ℕ) : ℤ) + q0 * (hn02 : ℤ) + q1 * (hn12 : ℤ) +
        qp2 * (hn22 : ℤ) := by rw [hm2, hq2_eq, e02, e12, e22]; push_cast; ring
    have hcm3 : m 3 = ((r3 + t * hp23 : ℕ) : ℤ) + q0 * (hn03 : ℤ) + q1 * (hn13 : ℤ) +
        qp2 * (hn23 : ℤ) + qp3 * (hn33 : ℤ) := by
          rw [hm3, hq2_eq, hq3_eq, e03, e13, e23, e33]; push_cast; ring
    exact htrans_gen 0 0 hp22 hp23 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3
        P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds filt r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t ht_lt xs
        hrmem q0 q1 qp2 qp3 hcm0 hcm1 hcm2 hcm3 hfilt
  have step3 : ∀ (hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12
      hn13 hn22 hn23 hn33 : ℕ)
      (c01 c02 c03 c12 c13 c23 : ℤ) (pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 : ℕ),
      (0 < s_idx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
       hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧
       pad1 = P1 * hn11 ∧ pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
       (16383 + (s_idx - 1) * 0) / hn00 ≤ max_d0 ∧ max_d0 * hn01 ≤ pad1 ∧
       (16383 + (s_idx - 1) * 0 + pad1) / hn11 ≤ max_d1 ∧ max_d0 * hn02 + max_d1 * hn12 ≤ pad2 ∧
       (16383 + (s_idx - 1) * 0 + pad2) / hn22 ≤ max_d2 ∧ max_d0 * hn03 + max_d1 * hn13 +
         max_d2 * hn23 ≤ pad3) →
      ((hn00 : ℤ) = (hp00 : ℤ) ∧ (hn01 : ℤ) = (hp01 : ℤ) ∧ (hn02 : ℤ) = (hp02 : ℤ) ∧ (hn03 : ℤ) =
        (hp03 : ℤ) + c03 * (hp33 : ℤ) ∧ (hn11 : ℤ) = (hp11 : ℤ) ∧ (hn12 : ℤ) =
        (hp12 : ℤ) ∧ (hn13 : ℤ) = (hp13 : ℤ) + c13 * (hp33 : ℤ) ∧ (hn22 : ℤ) =
        (hp22 : ℤ) ∧ (hn23 : ℤ) = (hp23 : ℤ) + c23 * (hp33 : ℤ) ∧ (hn33 : ℤ) =
        (s_idx : ℤ) * (hp33 : ℤ)) →
      ∀ (filt : ℕ → ℕ → ℕ → ℕ → Bool) (xs : List ℕ),
      HNF hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 xs →
      (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
        m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) → m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) →
        m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) →
        m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) + qd3 * (hn33 : ℤ) →
        filt n0 n1 n2 n3 = true) →
      HNF hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 (stepH 0 0 0 hp33 hn00 hn01 hn02 hn03
        hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx filt xs) := by
    clear * - htrans_gen hdiv_lt
    intro hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22
      hn23 hn33 c01 c02 c03 c12 c13 c23 pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds
      hmat filt xs hs hfilt
    rcases hmat with ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩
    rcases hs with ⟨r0, r1, r2, r3, hr0_lt, hr1_lt, hr2_lt, hrmem, q0, q1, q2, q3, hm0, hm1, hm2,
        hm3⟩
    let num : ℤ := q3 - q0 * c03 - q1 * c13 - q2 * c23; have hnum_d : num =
        q3 - q0 * c03 - q1 * c13 - q2 * c23 := rfl
    let qp3 : ℤ := num / (s_idx : ℤ); let t : ℕ := (num % (s_idx : ℤ)).toNat
    rcases hdiv_lt num s_idx hbnds.1 with ⟨ht_lt, _, hnum_eq⟩
    have hnum_eq' : num = (s_idx : ℤ) * qp3 + (t : ℤ) := hnum_eq
    have hq3_eq : q3 = (s_idx : ℤ) * qp3 + (t : ℤ) + (q0 * c03 + q1 * c13 + q2 * c23) := by
      linear_combination hnum_eq' - hnum_d
    have hcm0 : m 0 = ((r0 + t * 0 : ℕ) : ℤ) + q0 * (hn00 : ℤ) := by rw [hm0, e00]; push_cast; ring
    have hcm1 : m 1 = ((r1 + t * 0 : ℕ) : ℤ) + q0 * (hn01 : ℤ) + q1 * (hn11 : ℤ) := by
      rw [hm1, e01, e11]; push_cast; ring
    have hcm2 : m 2 = ((r2 + t * 0 : ℕ) : ℤ) + q0 * (hn02 : ℤ) + q1 * (hn12 : ℤ) +
        q2 * (hn22 : ℤ) := by rw [hm2, e02, e12, e22]; push_cast; ring
    have hcm3 : m 3 = ((r3 + t * hp33 : ℕ) : ℤ) + q0 * (hn03 : ℤ) + q1 * (hn13 : ℤ) +
        q2 * (hn23 : ℤ) + qp3 * (hn33 : ℤ) := by
          rw [hm3, hq3_eq, e03, e13, e23, e33]; push_cast; ring
    exact htrans_gen 0 0 0 hp33 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 P1
        P2 P3 s_idx max_d0 max_d1 max_d2 hbnds filt r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t ht_lt xs
        hrmem q0 q1 q2 qp3 hcm0 hcm1 hcm2 hcm3 hfilt
  let xs_0 : List Nat := [4398314962945]
  have hst_0 : HNF 2 0 0 0 2 0 0 2 0 2 xs_0 := by
    have hzm : ∀ (z : ℤ) (b : ZMod 2), (z : ZMod 2) = b → (z % 2).toNat = b.val := by
      clear * -; intro z b hzb
      have hnn := Int.emod_nonneg z (by decide : (2 : ℤ) ≠ 0)
      have hca := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod z 2
      have hcast : (((z % 2).toNat : ℕ) : ZMod 2) = b := by
        rw [← hzb]
        have hz' : z = 2 * (z / 2) + ((z % 2).toNat : ℤ) := by linarith only [hdiv, hca]
        have h20 : (2 : ZMod 2) = 0 := by decide
        have htmp : (((z % 2).toNat : ℕ) : ZMod 2) = ((2 * (z / 2) +
            ((z % 2).toNat : ℤ) : ℤ) : ZMod 2) := by push_cast; rw [h20, zero_mul, zero_add]
        rw [← hz'] at htmp; exact htmp
      have hlt2 : (z % 2).toNat < 2 := by
        have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 2); omega
      rw [← hcast, ZMod.val_natCast_of_lt hlt2]
    rcases hdiv_lt (m 0) 2 (by decide) with ⟨_, _, hq0⟩
    have e0 : (m 0 % 2).toNat = 1 := hzm (m 0) (1 : ZMod 2) (congrFun hmod2 0)
    push_cast at hq0; rw [e0] at hq0; push_cast at hq0
    rcases hdiv_lt (m 1) 2 (by decide) with ⟨_, _, hq1⟩
    have e1 : (m 1 % 2).toNat = 1 := hzm (m 1) (1 : ZMod 2) (congrFun hmod2 1)
    push_cast at hq1; rw [e1] at hq1; push_cast at hq1
    rcases hdiv_lt (m 2) 2 (by decide) with ⟨_, _, hq2⟩
    have e2 : (m 2 % 2).toNat = 1 := hzm (m 2) (1 : ZMod 2) (congrFun hmod2 2)
    push_cast at hq2; rw [e2] at hq2; push_cast at hq2
    rcases hdiv_lt (m 3) 2 (by decide) with ⟨_, _, hq3⟩
    have e3 : (m 3 % 2).toNat = 1 := hzm (m 3) (1 : ZMod 2) (congrFun hmod2 3)
    push_cast at hq3; rw [e3] at hq3; push_cast at hq3
    refine ⟨1, 1, 1, 1, by
        decide, by
            decide, by
                decide, List.mem_cons_self, m 0 / 2, m 1 / 2, m 2 / 2, m 3 / 2, by
                    push_cast; linarith only [hq0], by
                        push_cast; linarith only [hq1], by
                            push_cast; linarith only [hq2], by push_cast; linarith only [hq3]⟩
  let xs_1 : List ℕ := stepH 0 0 0 2 2 0 0 2 2 0 2 2 0 6 0 0 32766 3 filt_0 xs_0
  have hst_1 : HNF 2 0 0 2 2 0 2 2 0 6 xs_1 :=
      step3 2 0 0 0 2 0 0 2 0 2 2 0 0 2 2 0 2 2 0 6 (0) (0) (1) (0) (1) (0) 0 0 32766 0 0 5461 3
      8191 8191 8191 (by decide) (by decide) filt_0 xs_0 hst_0 hfilt_0
  let xs_2 : List ℕ := stepH 0 0 0 6 2 0 0 2 2 0 8 2 12 18 0 0 180216 3 filt_1 xs_1
  have hst_2 : HNF 2 0 0 2 2 0 8 2 12 18 xs_2 :=
      step3 2 0 0 2 2 0 2 2 0 6 2 0 0 2 2 0 8 2 12 18 (0) (0) (0) (0) (1) (2) 0 0 180216 0 0 10012 3
      8191 8191 8191 (by decide) (by decide) filt_1 xs_1 hst_1 hfilt_1
  let xs_3 : List ℕ := stepH 0 0 2 12 2 0 4 8 2 4 14 6 0 18 0 65532 180216 3 filt_2 xs_2
  have hst_3 : HNF 2 0 4 8 2 4 14 6 0 18 xs_3 :=
      step2 2 0 0 2 2 0 8 2 12 18 2 0 4 8 2 4 14 6 0 18 (0) (2) (-1) (2) (-1) (-2) 0 65532 180216 0
      10922 10012 3 8191 8191 13653 (by decide) (by decide) filt_2 xs_2 hst_2 hfilt_2
  let xs_4 : List ℕ := stepH 0 0 6 0 2 0 10 8 2 4 14 18 0 18 0 114678 180216 3 filt_3 xs_3
  have hst_4 : HNF 2 0 10 8 2 4 14 18 0 18 xs_4 :=
      step2 2 0 4 8 2 4 14 6 0 18 2 0 10 8 2 4 14 18 0 18 (0) (1) (0) (0) (0) (0) 0 114678 180216 0
      6371 10012 3 8191 8191 7281 (by decide) (by decide) filt_3 xs_3 hst_3 hfilt_3
  let xs_5 : List ℕ := stepH 0 2 4 14 2 0 10 8 6 12 6 18 0 18 0 114696 81918 3 filt_4 xs_4
  have hst_5 : HNF 2 0 10 8 6 12 6 18 0 18 xs_5 :=
      step1 2 0 10 8 2 4 14 18 0 18 2 0 10 8 6 12 6 18 0 18 (0) (0) (0) (0) (-2) (0) 0 114696 81918
      0 6372 4551 3 8191 2731 7282 (by decide) (by decide) filt_4 xs_4 hst_4 hfilt_4
  have hsplit : xs_5 = [30787667836929, 48378780106753, 65974724214785, 30789278449665,
      48380390719489, 65971502989313, 57175410032641, 74771354140673, 13197629210625,
      57178631258113, 74769743527937, 13196018597889, 21992111685633, 39583223955457,
      57179168063489, 21993722298369, 39584834568193, 57175946838017, 74767596077057,
      13198702985217, 30789815255041, 74770817302529, 13197092372481, 30788204642305,
      74768669818881, 13194944888833, 30790888996865, 74767059206145, 13198166114305,
      30789278384129, 48382538235905, 65973650505729, 4399925575681, 48380927623169,
      65972039892993, 4398314962945] := by decide +kernel
  rw [← hsplit]; exact hst_5

end SingmastersConjecture
