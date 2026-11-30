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
# Mordell–Weil Sieve Stage 2A S17M1C3 (Pillar 6)

Proves `sieve45_stage2a_s17_m1_c3` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S17M1C3`). -/
theorem sieve45_stage2a_s17_m1_c3 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (a : List ℕ)
    (hva : ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 12]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 9]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0,
      7, 9]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 4, 8]), (((1 : ℤ), (1 : ℤ), (1 : ℤ),
      (1 : ℤ)), [0, 5, 12]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 3, 8]), (((1 : ℤ),
      (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 7])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)))
    (hmu : ∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) * u i)
    (hp : Sieve45GoodPrime 3767) [Fact (Nat.Prime 3767)] [Fact ((5 : ZMod 3767) ≠ 0)] (h2 : (2 :
      ZMod 3767) ≠ 0)
    (x y W : ZMod 3767) (hy : y ^ 2 = (curvePoly45 (ZMod 3767)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 3767)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 3767 h2 0 + m 1 • sieve45BasisModP 3767 h2 1 +
      m 2 • sieve45BasisModP 3767 h2 2 + m 3 • sieve45BasisModP 3767 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 3767)⁻¹ * y + 5)
    (hlo : 192 ≤ x.val) (hhi : x.val < 256) :
    a.any (Nat.beq (((1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (6 : ℤ) * u 2 +
      (6 : ℤ) * u 3) % (13 : ℤ)).toNat) = true :=
  by
  as_aux_lemma =>
    rcases hArith 3767 hp h2 with ⟨valid, toJ, hM⟩
    let bst : Sieve45NatBST :=
        BinaryTree.node 101428565417341 (BinaryTree.node 49099614406191 (BinaryTree.node
        13982807387685 (BinaryTree.node 3568583726477 (BinaryTree.node 2721428801219
        (BinaryTree.node 288761478332 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 7106089897765 (BinaryTree.node 5961441033710 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 43816597837751 (BinaryTree.node
        43137022877205 (BinaryTree.node 41097143075885 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 47788973617893 (BinaryTree.node 45714642455988
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 68204410884863
        (BinaryTree.node 54297777385912 (BinaryTree.node 51032412560323 (BinaryTree.node
        50777717728359 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
        66425653613291 (BinaryTree.node 61603478798859 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil))) (BinaryTree.node 80320162967294 (BinaryTree.node 78701599864558
        (BinaryTree.node 75829637497671 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 101009072904545 (BinaryTree.node 94610847858190 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 179990392761992 (BinaryTree.node
        141698113912227 (BinaryTree.node 133213388560333 (BinaryTree.node 122716186867418
        (BinaryTree.node 121097632862896 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 139814306703745 (BinaryTree.node 134992136741061 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 155703146786318 (BinaryTree.node
        153628833436761 (BinaryTree.node 150385380426887 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 158280774059501 (BinaryTree.node 157601203139627
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 190793665352905
        (BinaryTree.node 184675537573690 (BinaryTree.node 183360987874314 (BinaryTree.node
        180540576857205 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
        188439795495115 (BinaryTree.node 187434995301963 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil))) (BinaryTree.node 197849221073799 (BinaryTree.node 195456346654626
        (BinaryTree.node 194311704574889 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 198696358274563 (BinaryTree.nil) (BinaryTree.nil)))))
    have hlen_y : 192 + sieve45YTreeLen ([(true,
        0x68d0545000000000c8c0e8a022f0c51000009a5000000000000), (true,
        0x552040300000bbb09600a3007440e3b00000171038a0000000003ed00000000), (true,
        0xe5b0c8f0000088103ae00000569071a09c90e5c026f0000000002820000), (true,
        0x9b10000096d0000000000000c530a470da70c260a4708bf048d00000000)]) = 256 := rfl
    rcases hComb.2.2.2.2.2.2.2.2.2 3767 2230 1507 h2 valid toJ hM (by decide) (by rfl)
      true bst 192 ([(true, 0x68d0545000000000c8c0e8a022f0c51000009a5000000000000), (true,
        0x552040300000bbb09600a3007440e3b00000171038a0000000003ed00000000), (true,
        0xe5b0c8f0000088103ae00000569071a09c90e5c026f0000000002820000), (true,
        0x9b10000096d0000000000000c530a470da70c260a4708bf048d00000000)]) (by rfl) x y W hy hs hlo
        (by rw [hlen_y]; exact hhi) hW with
      ⟨d_pt, hvd_pt, htoJ_pt, hmem_pt⟩
    rcases hComb.2.2.2.2.2.1 3767 1141418450563158209249808000 13 1 5 6 6 0 ((2347, 2838, 1994,
        2295))
      h2 valid toJ hM
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
      ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
    let S : ℤ := (1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (6 : ℤ) * u 2 + (6 : ℤ) * u 3
    change a.any (Nat.beq (S % (13 : ℤ)).toNat) = true
    generalize ht_def : (S % (13 : ℤ)).toNat = t
    have ht_lt : t < 13 := by
      rw [← ht_def]
      have h0 : 0 ≤ S % (13 : ℤ) := Int.emod_nonneg S (by norm_num)
      have h1 : S % (13 : ℤ) < (13 : ℤ) := Int.emod_lt_of_pos S (by norm_num)
      omega
    have ht_eq : (t : ℤ) = S % (13 : ℤ) := by
      rw [← ht_def]; exact Int.toNat_of_nonneg (Int.emod_nonneg S (by norm_num))
    have hm_eq : ∀ i : Fin 4, m i = v i + (511846838817559735089600 : ℤ) * u i := fun i => by
        linarith [hmu i]
    have htoJ_decomp : toJ d_pt =
        (2230 : ℕ) • (v 0 • sieve45BasisModP 3767 h2 0 + v 1 • sieve45BasisModP 3767 h2 1 +
          v 2 • sieve45BasisModP 3767 h2 2 + v 3 • sieve45BasisModP 3767 h2 3) +
        (t : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
      rw [htoJ_pt, hpt, hm_eq 0, hm_eq 1, hm_eq 2, hm_eq 3]
      rw [← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul]
      have hmul_B : ∀ c : ℤ, ((2230 : ℕ) : ℤ) * ((511846838817559735089600 : ℤ) * c) =
          c * ((1141418450563158209249808000 : ℕ) : ℤ) := fun c => by push_cast; ring
      have hsplit : ((2230 : ℕ) : ℤ) • ((v 0 + 511846838817559735089600 *
          u 0) • sieve45BasisModP 3767 h2 0 +
          (v 1 + 511846838817559735089600 * u 1) • sieve45BasisModP 3767 h2 1 +
          (v 2 + 511846838817559735089600 * u 2) • sieve45BasisModP 3767 h2 2 +
          (v 3 + 511846838817559735089600 * u 3) • sieve45BasisModP 3767 h2 3) =
        ((2230 : ℕ) : ℤ) • (v 0 • sieve45BasisModP 3767 h2 0 + v 1 • sieve45BasisModP 3767 h2 1 +
          v 2 • sieve45BasisModP 3767 h2 2 + v 3 • sieve45BasisModP 3767 h2 3) +
        (u 0 • (((1141418450563158209249808000 : ℕ) : ℤ) • sieve45BasisModP 3767 h2 0) +
         u 1 • (((1141418450563158209249808000 : ℕ) : ℤ) • sieve45BasisModP 3767 h2 1) +
         u 2 • (((1141418450563158209249808000 : ℕ) : ℤ) • sieve45BasisModP 3767 h2 2) +
         u 3 • (((1141418450563158209249808000 : ℕ) : ℤ) • sieve45BasisModP 3767 h2 3)) := by
        simp only [add_smul, smul_add, ← mul_smul, hmul_B]; abel
      rw [hsplit, hb0, hb1, hb2, hb3]; congr 1
      have hS_smul : u 0 • ((1 : ℕ) : ℤ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) +
          u 1 • ((5 : ℕ) : ℤ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) +
          u 2 • ((6 : ℕ) : ℤ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) +
          u 3 • ((6 : ℕ) : ℤ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) =
        S • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        simp only [← mul_smul, ← add_smul]; congr 1; dsimp only [S]; push_cast; ring
      rw [hS_smul]
      have hdiv : S = (t : ℤ) + ((13 : ℕ) : ℤ) * (S / (13 : ℤ)) := by
        rw [ht_eq]; have := Int.emod_add_mul_ediv S (13 : ℤ); push_cast; linarith
      rw [hdiv, add_smul, mul_comm ((13 : ℕ) : ℤ), mul_smul, hord, smul_zero, add_zero]
    have hstep_walk : ∀ (cur nxt : Sieve45Div) (hvc : valid cur),
        sieve45DivCanonical 3767 nxt = true →
        sieve45DivEq (sieve45Add 3767 cur (s45Div2ToDiv ((2347, 2838, 1994, 2295)))) nxt = true →
        valid nxt ∧ toJ nxt = toJ cur + toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
      intro cur nxt hvc hcan heq
      have hne : sieve45Add 3767 cur (s45Div2ToDiv ((2347, 2838, 1994, 2295))) ≠ s45Invalid := by
        rw [hComb.1 _ _ heq]; exact hComb.2.1 3767 nxt hcan
      rw [← hComb.1 _ _ heq]; exact hM.2.2.2.2.2.2.2.2.1 cur _ hvc hvg hne
    by_contra hfalse
    change a.any (Nat.beq t) = true → False at hfalse
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
    rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
    · rw [hv0, hv1, hv2, hv3] at htoJ_decomp
      have hlin_eq : sieve45DivEq (sieve45LinComb 3767 (0 : ℤ) (0 : ℤ) (1 : ℤ) (0 : ℤ)) (s45Deg1 0
          5) = true := rfl
      have hlin := hComb.2.2.2.2.1 3767 h2 valid toJ hM (0 : ℤ) (0 : ℤ) (1 : ℤ) (0 : ℤ)
          (by
              decide)
                (by
                    decide)
                      (by
                          decide)
                            (by
                                decide)
                                  (by rw [hComb.1 _ _ hlin_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hlin_eq] at hlin
      have hd0_eq : sieve45DivEq (sieve45Nsmul 3767 2230 (s45Deg1 0 5)) (s45Deg2 780 384 2397 12) =
          true := rfl
      have hd0 := hComb.2.2.1 3767 h2 valid toJ hM 2230
          (by decide) _ hlin.1 (by rw [hComb.1 _ _ hd0_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hd0_eq, hlin.2] at hd0
      have hd1 := hstep_walk (s45Deg2 780 384 2397 12) (s45Deg2 1397 2183 113 2387) hd0.1
          (by rfl) (by rfl)
      have hJ1 : toJ (s45Deg2 1397 2183 113 2387) = toJ (s45Deg2 780 384 2397 12) +
          (1 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd1.2, one_nsmul]
      have hd2 := hstep_walk (s45Deg2 1397 2183 113 2387) (s45Deg2 2448 1510 3358 3026) hd1.1
          (by rfl) (by rfl)
      have hJ2 : toJ (s45Deg2 2448 1510 3358 3026) = toJ (s45Deg2 780 384 2397 12) +
          (2 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd2.2, hJ1, add_assoc]; exact congrArg _ (succ_nsmul _ 1).symm
      have hd3 := hstep_walk (s45Deg2 2448 1510 3358 3026) (s45Deg2 1237 444 2757 2960) hd2.1
          (by rfl) (by rfl)
      have hJ3 : toJ (s45Deg2 1237 444 2757 2960) = toJ (s45Deg2 780 384 2397 12) +
          (3 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd3.2, hJ2, add_assoc]; exact congrArg _ (succ_nsmul _ 2).symm
      have hd4 := hstep_walk (s45Deg2 1237 444 2757 2960) (s45Deg2 1143 1207 2497 3360) hd3.1
          (by rfl) (by rfl)
      have hJ4 : toJ (s45Deg2 1143 1207 2497 3360) = toJ (s45Deg2 780 384 2397 12) +
          (4 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd4.2, hJ3, add_assoc]; exact congrArg _ (succ_nsmul _ 3).symm
      have hd5 := hstep_walk (s45Deg2 1143 1207 2497 3360) (s45Deg2 21 3703 2448 1339) hd4.1
          (by rfl) (by rfl)
      have hJ5 : toJ (s45Deg2 21 3703 2448 1339) = toJ (s45Deg2 780 384 2397 12) +
          (5 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd5.2, hJ4, add_assoc]; exact congrArg _ (succ_nsmul _ 4).symm
      have hd6 := hstep_walk (s45Deg2 21 3703 2448 1339) (s45Deg2 48 2506 3142 2383) hd5.1
          (by rfl) (by rfl)
      have hJ6 : toJ (s45Deg2 48 2506 3142 2383) = toJ (s45Deg2 780 384 2397 12) +
          (6 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd6.2, hJ5, add_assoc]; exact congrArg _ (succ_nsmul _ 5).symm
      have hd7 := hstep_walk (s45Deg2 48 2506 3142 2383) (s45Deg2 1023 605 1543 382) hd6.1
          (by rfl) (by rfl)
      have hJ7 : toJ (s45Deg2 1023 605 1543 382) = toJ (s45Deg2 780 384 2397 12) +
          (7 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd7.2, hJ6, add_assoc]; exact congrArg _ (succ_nsmul _ 6).symm
      have hd8 := hstep_walk (s45Deg2 1023 605 1543 382) (s45Deg2 203 2695 2836 1296) hd7.1
          (by rfl) (by rfl)
      have hJ8 : toJ (s45Deg2 203 2695 2836 1296) = toJ (s45Deg2 780 384 2397 12) +
          (8 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd8.2, hJ7, add_assoc]; exact congrArg _ (succ_nsmul _ 7).symm
      have hd9 := hstep_walk (s45Deg2 203 2695 2836 1296) (s45Deg2 1199 2195 1505 57) hd8.1
          (by rfl) (by rfl)
      have hJ9 : toJ (s45Deg2 1199 2195 1505 57) = toJ (s45Deg2 780 384 2397 12) +
          (9 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd9.2, hJ8, add_assoc]; exact congrArg _ (succ_nsmul _ 8).symm
      have hd10 := hstep_walk (s45Deg2 1199 2195 1505 57) (s45Deg2 2030 2445 3030 2636) hd9.1
          (by rfl) (by rfl)
      have hJ10 : toJ (s45Deg2 2030 2445 3030 2636) = toJ (s45Deg2 780 384 2397 12) +
          (10 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd10.2, hJ9, add_assoc]; exact congrArg _ (succ_nsmul _ 9).symm
      have hd11 := hstep_walk (s45Deg2 2030 2445 3030 2636) (s45Deg2 3029 2155 2516 1749) hd10.1
          (by rfl) (by rfl)
      have hJ11 : toJ (s45Deg2 3029 2155 2516 1749) = toJ (s45Deg2 780 384 2397 12) +
          (11 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd11.2, hJ10, add_assoc]; exact congrArg _ (succ_nsmul _ 10).symm
      have hd12 := hstep_walk (s45Deg2 3029 2155 2516 1749) (s45Deg2 3073 3581 1495 798) hd11.1
          (by rfl) (by rfl)
      have hJ12 : toJ (s45Deg2 3073 3581 1495 798) = toJ (s45Deg2 780 384 2397 12) +
          (12 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd12.2, hJ11, add_assoc]; exact congrArg _ (succ_nsmul _ 11).symm
      have hts : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t =
          9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
      rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1397 2183 113 2387) := by
          rw [htoJ_decomp, hJ1, hd0.2]
        have hdeq : d_pt = (s45Deg2 1397 2183 113 2387) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd1.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1397 2183 113 2387)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2448 1510 3358 3026) := by
          rw [htoJ_decomp, hJ2, hd0.2]
        have hdeq : d_pt = (s45Deg2 2448 1510 3358 3026) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd2.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2448 1510 3358 3026)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1237 444 2757 2960) := by
          rw [htoJ_decomp, hJ3, hd0.2]
        have hdeq : d_pt = (s45Deg2 1237 444 2757 2960) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd3.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1237 444 2757 2960)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1143 1207 2497 3360) := by
          rw [htoJ_decomp, hJ4, hd0.2]
        have hdeq : d_pt = (s45Deg2 1143 1207 2497 3360) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd4.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1143 1207 2497 3360)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 21 3703 2448 1339) := by
          rw [htoJ_decomp, hJ5, hd0.2]
        have hdeq : d_pt = (s45Deg2 21 3703 2448 1339) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd5.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 21 3703 2448 1339)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 48 2506 3142 2383) := by
          rw [htoJ_decomp, hJ6, hd0.2]
        have hdeq : d_pt = (s45Deg2 48 2506 3142 2383) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd6.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 48 2506 3142 2383)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1023 605 1543 382) := by
          rw [htoJ_decomp, hJ7, hd0.2]
        have hdeq : d_pt = (s45Deg2 1023 605 1543 382) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd7.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1023 605 1543 382)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 203 2695 2836 1296) := by
          rw [htoJ_decomp, hJ8, hd0.2]
        have hdeq : d_pt = (s45Deg2 203 2695 2836 1296) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd8.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 203 2695 2836 1296)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1199 2195 1505 57) := by
          rw [htoJ_decomp, hJ9, hd0.2]
        have hdeq : d_pt = (s45Deg2 1199 2195 1505 57) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd9.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1199 2195 1505 57)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2030 2445 3030 2636) := by
          rw [htoJ_decomp, hJ10, hd0.2]
        have hdeq : d_pt = (s45Deg2 2030 2445 3030 2636) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd10.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2030 2445 3030 2636)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3029 2155 2516 1749) := by
          rw [htoJ_decomp, hJ11, hd0.2]
        have hdeq : d_pt = (s45Deg2 3029 2155 2516 1749) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd11.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3029 2155 2516 1749)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
    · rw [hv0, hv1, hv2, hv3] at htoJ_decomp
      have hlin_eq : sieve45DivEq (sieve45LinComb 3767 (0 : ℤ) (0 : ℤ) (-1 : ℤ) (0 : ℤ)) (s45Deg1 0
          3762) = true := rfl
      have hlin := hComb.2.2.2.2.1 3767 h2 valid toJ hM (0 : ℤ) (0 : ℤ) (-1 : ℤ) (0 : ℤ)
          (by
              decide)
                (by
                    decide)
                      (by
                          decide)
                            (by
                                decide)
                                  (by rw [hComb.1 _ _ hlin_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hlin_eq] at hlin
      have hd0_eq : sieve45DivEq (sieve45Nsmul 3767 2230 (s45Deg1 0 3762)) (s45Deg2 780 384 1370
          3755) = true := rfl
      have hd0 := hComb.2.2.1 3767 h2 valid toJ hM 2230
          (by decide) _ hlin.1 (by rw [hComb.1 _ _ hd0_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hd0_eq, hlin.2] at hd0
      have hd1 := hstep_walk (s45Deg2 780 384 1370 3755) (s45Deg2 3073 3581 2272 2969) hd0.1
          (by rfl) (by rfl)
      have hJ1 : toJ (s45Deg2 3073 3581 2272 2969) = toJ (s45Deg2 780 384 1370 3755) +
          (1 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd1.2, one_nsmul]
      have hd2 := hstep_walk (s45Deg2 3073 3581 2272 2969) (s45Deg2 3029 2155 1251 2018) hd1.1
          (by rfl) (by rfl)
      have hJ2 : toJ (s45Deg2 3029 2155 1251 2018) = toJ (s45Deg2 780 384 1370 3755) +
          (2 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd2.2, hJ1, add_assoc]; exact congrArg _ (succ_nsmul _ 1).symm
      have hd3 := hstep_walk (s45Deg2 3029 2155 1251 2018) (s45Deg2 2030 2445 737 1131) hd2.1
          (by rfl) (by rfl)
      have hJ3 : toJ (s45Deg2 2030 2445 737 1131) = toJ (s45Deg2 780 384 1370 3755) +
          (3 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd3.2, hJ2, add_assoc]; exact congrArg _ (succ_nsmul _ 2).symm
      have hd4 := hstep_walk (s45Deg2 2030 2445 737 1131) (s45Deg2 1199 2195 2262 3710) hd3.1
          (by rfl) (by rfl)
      have hJ4 : toJ (s45Deg2 1199 2195 2262 3710) = toJ (s45Deg2 780 384 1370 3755) +
          (4 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd4.2, hJ3, add_assoc]; exact congrArg _ (succ_nsmul _ 3).symm
      have hd5 := hstep_walk (s45Deg2 1199 2195 2262 3710) (s45Deg2 203 2695 931 2471) hd4.1
          (by rfl) (by rfl)
      have hJ5 : toJ (s45Deg2 203 2695 931 2471) = toJ (s45Deg2 780 384 1370 3755) +
          (5 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd5.2, hJ4, add_assoc]; exact congrArg _ (succ_nsmul _ 4).symm
      have hd6 := hstep_walk (s45Deg2 203 2695 931 2471) (s45Deg2 1023 605 2224 3385) hd5.1
          (by rfl) (by rfl)
      have hJ6 : toJ (s45Deg2 1023 605 2224 3385) = toJ (s45Deg2 780 384 1370 3755) +
          (6 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd6.2, hJ5, add_assoc]; exact congrArg _ (succ_nsmul _ 5).symm
      have hd7 := hstep_walk (s45Deg2 1023 605 2224 3385) (s45Deg2 48 2506 625 1384) hd6.1
          (by rfl) (by rfl)
      have hJ7 : toJ (s45Deg2 48 2506 625 1384) = toJ (s45Deg2 780 384 1370 3755) +
          (7 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd7.2, hJ6, add_assoc]; exact congrArg _ (succ_nsmul _ 6).symm
      have hd8 := hstep_walk (s45Deg2 48 2506 625 1384) (s45Deg2 21 3703 1319 2428) hd7.1
          (by rfl) (by rfl)
      have hJ8 : toJ (s45Deg2 21 3703 1319 2428) = toJ (s45Deg2 780 384 1370 3755) +
          (8 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd8.2, hJ7, add_assoc]; exact congrArg _ (succ_nsmul _ 7).symm
      have hd9 := hstep_walk (s45Deg2 21 3703 1319 2428) (s45Deg2 1143 1207 1270 407) hd8.1
          (by rfl) (by rfl)
      have hJ9 : toJ (s45Deg2 1143 1207 1270 407) = toJ (s45Deg2 780 384 1370 3755) +
          (9 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd9.2, hJ8, add_assoc]; exact congrArg _ (succ_nsmul _ 8).symm
      have hd10 := hstep_walk (s45Deg2 1143 1207 1270 407) (s45Deg2 1237 444 1010 807) hd9.1
          (by rfl) (by rfl)
      have hJ10 : toJ (s45Deg2 1237 444 1010 807) = toJ (s45Deg2 780 384 1370 3755) +
          (10 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd10.2, hJ9, add_assoc]; exact congrArg _ (succ_nsmul _ 9).symm
      have hd11 := hstep_walk (s45Deg2 1237 444 1010 807) (s45Deg2 2448 1510 409 741) hd10.1
          (by rfl) (by rfl)
      have hJ11 : toJ (s45Deg2 2448 1510 409 741) = toJ (s45Deg2 780 384 1370 3755) +
          (11 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd11.2, hJ10, add_assoc]; exact congrArg _ (succ_nsmul _ 10).symm
      have hd12 := hstep_walk (s45Deg2 2448 1510 409 741) (s45Deg2 1397 2183 3654 1380) hd11.1
          (by rfl) (by rfl)
      have hJ12 : toJ (s45Deg2 1397 2183 3654 1380) = toJ (s45Deg2 780 384 1370 3755) +
          (12 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd12.2, hJ11, add_assoc]; exact congrArg _ (succ_nsmul _ 11).symm
      have hts : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t =
          9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
      rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3073 3581 2272 2969) := by
          rw [htoJ_decomp, hJ1, hd0.2]
        have hdeq : d_pt = (s45Deg2 3073 3581 2272 2969) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd1.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3073 3581 2272 2969)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3029 2155 1251 2018) := by
          rw [htoJ_decomp, hJ2, hd0.2]
        have hdeq : d_pt = (s45Deg2 3029 2155 1251 2018) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd2.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3029 2155 1251 2018)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2030 2445 737 1131) := by
          rw [htoJ_decomp, hJ3, hd0.2]
        have hdeq : d_pt = (s45Deg2 2030 2445 737 1131) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd3.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2030 2445 737 1131)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1199 2195 2262 3710) := by
          rw [htoJ_decomp, hJ4, hd0.2]
        have hdeq : d_pt = (s45Deg2 1199 2195 2262 3710) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd4.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1199 2195 2262 3710)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 203 2695 931 2471) := by
          rw [htoJ_decomp, hJ5, hd0.2]
        have hdeq : d_pt = (s45Deg2 203 2695 931 2471) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd5.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 203 2695 931 2471)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1023 605 2224 3385) := by
          rw [htoJ_decomp, hJ6, hd0.2]
        have hdeq : d_pt = (s45Deg2 1023 605 2224 3385) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd6.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1023 605 2224 3385)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 48 2506 625 1384) := by
          rw [htoJ_decomp, hJ7, hd0.2]
        have hdeq : d_pt = (s45Deg2 48 2506 625 1384) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd7.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 48 2506 625 1384)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 21 3703 1319 2428) := by
          rw [htoJ_decomp, hJ8, hd0.2]
        have hdeq : d_pt = (s45Deg2 21 3703 1319 2428) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd8.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 21 3703 1319 2428)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1237 444 1010 807) := by
          rw [htoJ_decomp, hJ10, hd0.2]
        have hdeq : d_pt = (s45Deg2 1237 444 1010 807) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd10.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1237 444 1010 807)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2448 1510 409 741) := by
          rw [htoJ_decomp, hJ11, hd0.2]
        have hdeq : d_pt = (s45Deg2 2448 1510 409 741) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd11.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2448 1510 409 741)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1397 2183 3654 1380) := by
          rw [htoJ_decomp, hJ12, hd0.2]
        have hdeq : d_pt = (s45Deg2 1397 2183 3654 1380) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd12.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1397 2183 3654 1380)) = false).symm hmem_pt)
    · rw [hv0, hv1, hv2, hv3] at htoJ_decomp
      have hlin_eq : sieve45DivEq (sieve45LinComb 3767 (0 : ℤ) (0 : ℤ) (0 : ℤ) (1 : ℤ)) (s45Deg1 1
          5) = true := rfl
      have hlin := hComb.2.2.2.2.1 3767 h2 valid toJ hM (0 : ℤ) (0 : ℤ) (0 : ℤ) (1 : ℤ)
          (by
              decide)
                (by
                    decide)
                      (by
                          decide)
                            (by
                                decide)
                                  (by rw [hComb.1 _ _ hlin_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hlin_eq] at hlin
      have hd0_eq : sieve45DivEq (sieve45Nsmul 3767 2230 (s45Deg1 1 5)) (s45Deg2 1908 600 1498 3468)
          = true := rfl
      have hd0 := hComb.2.2.1 3767 h2 valid toJ hM 2230
          (by decide) _ hlin.1 (by rw [hComb.1 _ _ hd0_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hd0_eq, hlin.2] at hd0
      have hd1 := hstep_walk (s45Deg2 1908 600 1498 3468) (s45Deg2 3173 3400 3570 413) hd0.1
          (by rfl) (by rfl)
      have hJ1 : toJ (s45Deg2 3173 3400 3570 413) = toJ (s45Deg2 1908 600 1498 3468) +
          (1 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd1.2, one_nsmul]
      have hd2 := hstep_walk (s45Deg2 3173 3400 3570 413) (s45Deg2 1924 605 779 2776) hd1.1
          (by rfl) (by rfl)
      have hJ2 : toJ (s45Deg2 1924 605 779 2776) = toJ (s45Deg2 1908 600 1498 3468) +
          (2 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd2.2, hJ1, add_assoc]; exact congrArg _ (succ_nsmul _ 1).symm
      have hd3 := hstep_walk (s45Deg2 1924 605 779 2776) (s45Deg2 2255 1952 1802 61) hd2.1
          (by rfl) (by rfl)
      have hJ3 : toJ (s45Deg2 2255 1952 1802 61) = toJ (s45Deg2 1908 600 1498 3468) +
          (3 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd3.2, hJ2, add_assoc]; exact congrArg _ (succ_nsmul _ 2).symm
      have hd4 := hstep_walk (s45Deg2 2255 1952 1802 61) (s45Deg2 649 27 1952 2008) hd3.1
          (by rfl) (by rfl)
      have hJ4 : toJ (s45Deg2 649 27 1952 2008) = toJ (s45Deg2 1908 600 1498 3468) +
          (4 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd4.2, hJ3, add_assoc]; exact congrArg _ (succ_nsmul _ 3).symm
      have hd5 := hstep_walk (s45Deg2 649 27 1952 2008) (s45Deg2 3765 3166 396 503) hd4.1
          (by rfl) (by rfl)
      have hJ5 : toJ (s45Deg2 3765 3166 396 503) = toJ (s45Deg2 1908 600 1498 3468) +
          (5 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd5.2, hJ4, add_assoc]; exact congrArg _ (succ_nsmul _ 4).symm
      have hd6 := hstep_walk (s45Deg2 3765 3166 396 503) (s45Deg2 2401 1703 3150 2667) hd5.1
          (by rfl) (by rfl)
      have hJ6 : toJ (s45Deg2 2401 1703 3150 2667) = toJ (s45Deg2 1908 600 1498 3468) +
          (6 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd6.2, hJ5, add_assoc]; exact congrArg _ (succ_nsmul _ 5).symm
      have hd7 := hstep_walk (s45Deg2 2401 1703 3150 2667) (s45Deg2 1066 3251 3041 580) hd6.1
          (by rfl) (by rfl)
      have hJ7 : toJ (s45Deg2 1066 3251 3041 580) = toJ (s45Deg2 1908 600 1498 3468) +
          (7 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd7.2, hJ6, add_assoc]; exact congrArg _ (succ_nsmul _ 6).symm
      have hd8 := hstep_walk (s45Deg2 1066 3251 3041 580) (s45Deg2 106 3543 3052 2717) hd7.1
          (by rfl) (by rfl)
      have hJ8 : toJ (s45Deg2 106 3543 3052 2717) = toJ (s45Deg2 1908 600 1498 3468) +
          (8 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd8.2, hJ7, add_assoc]; exact congrArg _ (succ_nsmul _ 7).symm
      have hd9 := hstep_walk (s45Deg2 106 3543 3052 2717) (s45Deg2 2533 2195 1890 3064) hd8.1
          (by rfl) (by rfl)
      have hJ9 : toJ (s45Deg2 2533 2195 1890 3064) = toJ (s45Deg2 1908 600 1498 3468) +
          (9 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd9.2, hJ8, add_assoc]; exact congrArg _ (succ_nsmul _ 8).symm
      have hd10 := hstep_walk (s45Deg2 2533 2195 1890 3064) (s45Deg2 2131 480 3130 130) hd9.1
          (by rfl) (by rfl)
      have hJ10 : toJ (s45Deg2 2131 480 3130 130) = toJ (s45Deg2 1908 600 1498 3468) +
          (10 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd10.2, hJ9, add_assoc]; exact congrArg _ (succ_nsmul _ 9).symm
      have hd11 := hstep_walk (s45Deg2 2131 480 3130 130) (s45Deg2 2736 355 3621 1731) hd10.1
          (by rfl) (by rfl)
      have hJ11 : toJ (s45Deg2 2736 355 3621 1731) = toJ (s45Deg2 1908 600 1498 3468) +
          (11 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd11.2, hJ10, add_assoc]; exact congrArg _ (succ_nsmul _ 10).symm
      have hd12 := hstep_walk (s45Deg2 2736 355 3621 1731) (s45Deg2 1467 61 3316 2806) hd11.1
          (by rfl) (by rfl)
      have hJ12 : toJ (s45Deg2 1467 61 3316 2806) = toJ (s45Deg2 1908 600 1498 3468) +
          (12 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd12.2, hJ11, add_assoc]; exact congrArg _ (succ_nsmul _ 11).symm
      have hts : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t =
          9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
      rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3173 3400 3570 413) := by
          rw [htoJ_decomp, hJ1, hd0.2]
        have hdeq : d_pt = (s45Deg2 3173 3400 3570 413) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd1.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3173 3400 3570 413)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1924 605 779 2776) := by
          rw [htoJ_decomp, hJ2, hd0.2]
        have hdeq : d_pt = (s45Deg2 1924 605 779 2776) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd2.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1924 605 779 2776)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2255 1952 1802 61) := by
          rw [htoJ_decomp, hJ3, hd0.2]
        have hdeq : d_pt = (s45Deg2 2255 1952 1802 61) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd3.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2255 1952 1802 61)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 649 27 1952 2008) := by
          rw [htoJ_decomp, hJ4, hd0.2]
        have hdeq : d_pt = (s45Deg2 649 27 1952 2008) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd4.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 649 27 1952 2008)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3765 3166 396 503) := by
          rw [htoJ_decomp, hJ5, hd0.2]
        have hdeq : d_pt = (s45Deg2 3765 3166 396 503) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd5.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3765 3166 396 503)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2401 1703 3150 2667) := by
          rw [htoJ_decomp, hJ6, hd0.2]
        have hdeq : d_pt = (s45Deg2 2401 1703 3150 2667) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd6.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2401 1703 3150 2667)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 106 3543 3052 2717) := by
          rw [htoJ_decomp, hJ8, hd0.2]
        have hdeq : d_pt = (s45Deg2 106 3543 3052 2717) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd8.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 106 3543 3052 2717)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2131 480 3130 130) := by
          rw [htoJ_decomp, hJ10, hd0.2]
        have hdeq : d_pt = (s45Deg2 2131 480 3130 130) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd10.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2131 480 3130 130)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2736 355 3621 1731) := by
          rw [htoJ_decomp, hJ11, hd0.2]
        have hdeq : d_pt = (s45Deg2 2736 355 3621 1731) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd11.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2736 355 3621 1731)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1467 61 3316 2806) := by
          rw [htoJ_decomp, hJ12, hd0.2]
        have hdeq : d_pt = (s45Deg2 1467 61 3316 2806) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd12.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1467 61 3316 2806)) = false).symm hmem_pt)
    · rw [hv0, hv1, hv2, hv3] at htoJ_decomp
      have hlin_eq : sieve45DivEq (sieve45LinComb 3767 (0 : ℤ) (0 : ℤ) (0 : ℤ) (-1 : ℤ)) (s45Deg1 1
          3762) = true := rfl
      have hlin := hComb.2.2.2.2.1 3767 h2 valid toJ hM (0 : ℤ) (0 : ℤ) (0 : ℤ) (-1 : ℤ)
          (by
              decide)
                (by
                    decide)
                      (by
                          decide)
                            (by
                                decide)
                                  (by rw [hComb.1 _ _ hlin_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hlin_eq] at hlin
      have hd0_eq : sieve45DivEq (sieve45Nsmul 3767 2230 (s45Deg1 1 3762)) (s45Deg2 1908 600 2269
          299) = true := rfl
      have hd0 := hComb.2.2.1 3767 h2 valid toJ hM 2230
          (by decide) _ hlin.1 (by rw [hComb.1 _ _ hd0_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hd0_eq, hlin.2] at hd0
      have hd1 := hstep_walk (s45Deg2 1908 600 2269 299) (s45Deg2 1467 61 451 961) hd0.1
          (by rfl) (by rfl)
      have hJ1 : toJ (s45Deg2 1467 61 451 961) = toJ (s45Deg2 1908 600 2269 299) +
          (1 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd1.2, one_nsmul]
      have hd2 := hstep_walk (s45Deg2 1467 61 451 961) (s45Deg2 2736 355 146 2036) hd1.1
          (by rfl) (by rfl)
      have hJ2 : toJ (s45Deg2 2736 355 146 2036) = toJ (s45Deg2 1908 600 2269 299) +
          (2 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd2.2, hJ1, add_assoc]; exact congrArg _ (succ_nsmul _ 1).symm
      have hd3 := hstep_walk (s45Deg2 2736 355 146 2036) (s45Deg2 2131 480 637 3637) hd2.1
          (by rfl) (by rfl)
      have hJ3 : toJ (s45Deg2 2131 480 637 3637) = toJ (s45Deg2 1908 600 2269 299) +
          (3 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd3.2, hJ2, add_assoc]; exact congrArg _ (succ_nsmul _ 2).symm
      have hd4 := hstep_walk (s45Deg2 2131 480 637 3637) (s45Deg2 2533 2195 1877 703) hd3.1
          (by rfl) (by rfl)
      have hJ4 : toJ (s45Deg2 2533 2195 1877 703) = toJ (s45Deg2 1908 600 2269 299) +
          (4 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd4.2, hJ3, add_assoc]; exact congrArg _ (succ_nsmul _ 3).symm
      have hd5 := hstep_walk (s45Deg2 2533 2195 1877 703) (s45Deg2 106 3543 715 1050) hd4.1
          (by rfl) (by rfl)
      have hJ5 : toJ (s45Deg2 106 3543 715 1050) = toJ (s45Deg2 1908 600 2269 299) +
          (5 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd5.2, hJ4, add_assoc]; exact congrArg _ (succ_nsmul _ 4).symm
      have hd6 := hstep_walk (s45Deg2 106 3543 715 1050) (s45Deg2 1066 3251 726 3187) hd5.1
          (by rfl) (by rfl)
      have hJ6 : toJ (s45Deg2 1066 3251 726 3187) = toJ (s45Deg2 1908 600 2269 299) +
          (6 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd6.2, hJ5, add_assoc]; exact congrArg _ (succ_nsmul _ 5).symm
      have hd7 := hstep_walk (s45Deg2 1066 3251 726 3187) (s45Deg2 2401 1703 617 1100) hd6.1
          (by rfl) (by rfl)
      have hJ7 : toJ (s45Deg2 2401 1703 617 1100) = toJ (s45Deg2 1908 600 2269 299) +
          (7 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd7.2, hJ6, add_assoc]; exact congrArg _ (succ_nsmul _ 6).symm
      have hd8 := hstep_walk (s45Deg2 2401 1703 617 1100) (s45Deg2 3765 3166 3371 3264) hd7.1
          (by rfl) (by rfl)
      have hJ8 : toJ (s45Deg2 3765 3166 3371 3264) = toJ (s45Deg2 1908 600 2269 299) +
          (8 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd8.2, hJ7, add_assoc]; exact congrArg _ (succ_nsmul _ 7).symm
      have hd9 := hstep_walk (s45Deg2 3765 3166 3371 3264) (s45Deg2 649 27 1815 1759) hd8.1
          (by rfl) (by rfl)
      have hJ9 : toJ (s45Deg2 649 27 1815 1759) = toJ (s45Deg2 1908 600 2269 299) +
          (9 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd9.2, hJ8, add_assoc]; exact congrArg _ (succ_nsmul _ 8).symm
      have hd10 := hstep_walk (s45Deg2 649 27 1815 1759) (s45Deg2 2255 1952 1965 3706) hd9.1
          (by rfl) (by rfl)
      have hJ10 : toJ (s45Deg2 2255 1952 1965 3706) = toJ (s45Deg2 1908 600 2269 299) +
          (10 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd10.2, hJ9, add_assoc]; exact congrArg _ (succ_nsmul _ 9).symm
      have hd11 := hstep_walk (s45Deg2 2255 1952 1965 3706) (s45Deg2 1924 605 2988 991) hd10.1
          (by rfl) (by rfl)
      have hJ11 : toJ (s45Deg2 1924 605 2988 991) = toJ (s45Deg2 1908 600 2269 299) +
          (11 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd11.2, hJ10, add_assoc]; exact congrArg _ (succ_nsmul _ 10).symm
      have hd12 := hstep_walk (s45Deg2 1924 605 2988 991) (s45Deg2 3173 3400 197 3354) hd11.1
          (by rfl) (by rfl)
      have hJ12 : toJ (s45Deg2 3173 3400 197 3354) = toJ (s45Deg2 1908 600 2269 299) +
          (12 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd12.2, hJ11, add_assoc]; exact congrArg _ (succ_nsmul _ 11).symm
      have hts : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t =
          9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
      rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1467 61 451 961) := by
          rw [htoJ_decomp, hJ1, hd0.2]
        have hdeq : d_pt = (s45Deg2 1467 61 451 961) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd1.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1467 61 451 961)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2736 355 146 2036) := by
          rw [htoJ_decomp, hJ2, hd0.2]
        have hdeq : d_pt = (s45Deg2 2736 355 146 2036) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd2.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2736 355 146 2036)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2131 480 637 3637) := by
          rw [htoJ_decomp, hJ3, hd0.2]
        have hdeq : d_pt = (s45Deg2 2131 480 637 3637) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd3.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2131 480 637 3637)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 106 3543 715 1050) := by
          rw [htoJ_decomp, hJ5, hd0.2]
        have hdeq : d_pt = (s45Deg2 106 3543 715 1050) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd5.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 106 3543 715 1050)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1066 3251 726 3187) := by
          rw [htoJ_decomp, hJ6, hd0.2]
        have hdeq : d_pt = (s45Deg2 1066 3251 726 3187) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd6.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1066 3251 726 3187)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2401 1703 617 1100) := by
          rw [htoJ_decomp, hJ7, hd0.2]
        have hdeq : d_pt = (s45Deg2 2401 1703 617 1100) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd7.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2401 1703 617 1100)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 649 27 1815 1759) := by
          rw [htoJ_decomp, hJ9, hd0.2]
        have hdeq : d_pt = (s45Deg2 649 27 1815 1759) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd9.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 649 27 1815 1759)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2255 1952 1965 3706) := by
          rw [htoJ_decomp, hJ10, hd0.2]
        have hdeq : d_pt = (s45Deg2 2255 1952 1965 3706) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd10.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2255 1952 1965 3706)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 1924 605 2988 991) := by
          rw [htoJ_decomp, hJ11, hd0.2]
        have hdeq : d_pt = (s45Deg2 1924 605 2988 991) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd11.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 1924 605 2988 991)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3173 3400 197 3354) := by
          rw [htoJ_decomp, hJ12, hd0.2]
        have hdeq : d_pt = (s45Deg2 3173 3400 197 3354) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd12.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3173 3400 197 3354)) = false).symm hmem_pt)
    · rw [hv0, hv1, hv2, hv3] at htoJ_decomp
      have hlin_eq : sieve45DivEq (sieve45LinComb 3767 (1 : ℤ) (1 : ℤ) (1 : ℤ) (1 : ℤ)) (s45Deg1 2
          3762) = true := rfl
      have hlin := hComb.2.2.2.2.1 3767 h2 valid toJ hM (1 : ℤ) (1 : ℤ) (1 : ℤ) (1 : ℤ)
          (by
              decide)
                (by
                    decide)
                      (by
                          decide)
                            (by
                                decide)
                                  (by rw [hComb.1 _ _ hlin_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hlin_eq] at hlin
      have hd0_eq : sieve45DivEq (sieve45Nsmul 3767 2230 (s45Deg1 2 3762)) (s45Deg2 1981 3087 1106
          626) = true := rfl
      have hd0 := hComb.2.2.1 3767 h2 valid toJ hM 2230
          (by decide) _ hlin.1 (by rw [hComb.1 _ _ hd0_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hd0_eq, hlin.2] at hd0
      have hd1 := hstep_walk (s45Deg2 1981 3087 1106 626) (s45Deg2 2126 3620 3325 3062) hd0.1
          (by rfl) (by rfl)
      have hJ1 : toJ (s45Deg2 2126 3620 3325 3062) = toJ (s45Deg2 1981 3087 1106 626) +
          (1 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd1.2, one_nsmul]
      have hd2 := hstep_walk (s45Deg2 2126 3620 3325 3062) (s45Deg2 432 3490 432 3383) hd1.1
          (by rfl) (by rfl)
      have hJ2 : toJ (s45Deg2 432 3490 432 3383) = toJ (s45Deg2 1981 3087 1106 626) +
          (2 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd2.2, hJ1, add_assoc]; exact congrArg _ (succ_nsmul _ 1).symm
      have hd3 := hstep_walk (s45Deg2 432 3490 432 3383) (s45Deg2 3335 2586 1049 2909) hd2.1
          (by rfl) (by rfl)
      have hJ3 : toJ (s45Deg2 3335 2586 1049 2909) = toJ (s45Deg2 1981 3087 1106 626) +
          (3 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd3.2, hJ2, add_assoc]; exact congrArg _ (succ_nsmul _ 2).symm
      have hd4 := hstep_walk (s45Deg2 3335 2586 1049 2909) (s45Deg2 2356 1817 2683 3006) hd3.1
          (by rfl) (by rfl)
      have hJ4 : toJ (s45Deg2 2356 1817 2683 3006) = toJ (s45Deg2 1981 3087 1106 626) +
          (4 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd4.2, hJ3, add_assoc]; exact congrArg _ (succ_nsmul _ 3).symm
      have hd5 := hstep_walk (s45Deg2 2356 1817 2683 3006) (s45Deg2 2890 2197 1795 2288) hd4.1
          (by rfl) (by rfl)
      have hJ5 : toJ (s45Deg2 2890 2197 1795 2288) = toJ (s45Deg2 1981 3087 1106 626) +
          (5 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd5.2, hJ4, add_assoc]; exact congrArg _ (succ_nsmul _ 4).symm
      have hd6 := hstep_walk (s45Deg2 2890 2197 1795 2288) (s45Deg2 2143 949 3342 2345) hd5.1
          (by rfl) (by rfl)
      have hJ6 : toJ (s45Deg2 2143 949 3342 2345) = toJ (s45Deg2 1981 3087 1106 626) +
          (6 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd6.2, hJ5, add_assoc]; exact congrArg _ (succ_nsmul _ 5).symm
      have hd7 := hstep_walk (s45Deg2 2143 949 3342 2345) (s45Deg2 340 514 1765 1016) hd6.1
          (by rfl) (by rfl)
      have hJ7 : toJ (s45Deg2 340 514 1765 1016) = toJ (s45Deg2 1981 3087 1106 626) +
          (7 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd7.2, hJ6, add_assoc]; exact congrArg _ (succ_nsmul _ 6).symm
      have hd8 := hstep_walk (s45Deg2 340 514 1765 1016) (s45Deg2 2556 1301 3516 3436) hd7.1
          (by rfl) (by rfl)
      have hJ8 : toJ (s45Deg2 2556 1301 3516 3436) = toJ (s45Deg2 1981 3087 1106 626) +
          (8 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd8.2, hJ7, add_assoc]; exact congrArg _ (succ_nsmul _ 7).symm
      have hd9 := hstep_walk (s45Deg2 2556 1301 3516 3436) (s45Deg2 2156 178 1681 2734) hd8.1
          (by rfl) (by rfl)
      have hJ9 : toJ (s45Deg2 2156 178 1681 2734) = toJ (s45Deg2 1981 3087 1106 626) +
          (9 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd9.2, hJ8, add_assoc]; exact congrArg _ (succ_nsmul _ 8).symm
      have hd10 := hstep_walk (s45Deg2 2156 178 1681 2734) (s45Deg2 3597 1565 698 2490) hd9.1
          (by rfl) (by rfl)
      have hJ10 : toJ (s45Deg2 3597 1565 698 2490) = toJ (s45Deg2 1981 3087 1106 626) +
          (10 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd10.2, hJ9, add_assoc]; exact congrArg _ (succ_nsmul _ 9).symm
      have hd11 := hstep_walk (s45Deg2 3597 1565 698 2490) (s45Deg2 3643 1064 2698 2999) hd10.1
          (by rfl) (by rfl)
      have hJ11 : toJ (s45Deg2 3643 1064 2698 2999) = toJ (s45Deg2 1981 3087 1106 626) +
          (11 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd11.2, hJ10, add_assoc]; exact congrArg _ (succ_nsmul _ 10).symm
      have hd12 := hstep_walk (s45Deg2 3643 1064 2698 2999) (s45Deg2 2024 222 3605 2363) hd11.1
          (by rfl) (by rfl)
      have hJ12 : toJ (s45Deg2 2024 222 3605 2363) = toJ (s45Deg2 1981 3087 1106 626) +
          (12 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd12.2, hJ11, add_assoc]; exact congrArg _ (succ_nsmul _ 11).symm
      have hts : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t =
          9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
      rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2126 3620 3325 3062) := by
          rw [htoJ_decomp, hJ1, hd0.2]
        have hdeq : d_pt = (s45Deg2 2126 3620 3325 3062) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd1.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2126 3620 3325 3062)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 432 3490 432 3383) := by
          rw [htoJ_decomp, hJ2, hd0.2]
        have hdeq : d_pt = (s45Deg2 432 3490 432 3383) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd2.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 432 3490 432 3383)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3335 2586 1049 2909) := by
          rw [htoJ_decomp, hJ3, hd0.2]
        have hdeq : d_pt = (s45Deg2 3335 2586 1049 2909) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd3.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3335 2586 1049 2909)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2356 1817 2683 3006) := by
          rw [htoJ_decomp, hJ4, hd0.2]
        have hdeq : d_pt = (s45Deg2 2356 1817 2683 3006) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd4.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2356 1817 2683 3006)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2143 949 3342 2345) := by
          rw [htoJ_decomp, hJ6, hd0.2]
        have hdeq : d_pt = (s45Deg2 2143 949 3342 2345) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd6.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2143 949 3342 2345)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 340 514 1765 1016) := by
          rw [htoJ_decomp, hJ7, hd0.2]
        have hdeq : d_pt = (s45Deg2 340 514 1765 1016) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd7.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 340 514 1765 1016)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2556 1301 3516 3436) := by
          rw [htoJ_decomp, hJ8, hd0.2]
        have hdeq : d_pt = (s45Deg2 2556 1301 3516 3436) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd8.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2556 1301 3516 3436)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2156 178 1681 2734) := by
          rw [htoJ_decomp, hJ9, hd0.2]
        have hdeq : d_pt = (s45Deg2 2156 178 1681 2734) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd9.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2156 178 1681 2734)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3597 1565 698 2490) := by
          rw [htoJ_decomp, hJ10, hd0.2]
        have hdeq : d_pt = (s45Deg2 3597 1565 698 2490) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd10.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3597 1565 698 2490)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3643 1064 2698 2999) := by
          rw [htoJ_decomp, hJ11, hd0.2]
        have hdeq : d_pt = (s45Deg2 3643 1064 2698 2999) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd11.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3643 1064 2698 2999)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
    · rw [hv0, hv1, hv2, hv3] at htoJ_decomp
      have hlin_eq : sieve45DivEq (sieve45LinComb 3767 (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) (-1 : ℤ)) (s45Deg1
          2 5) = true := rfl
      have hlin := hComb.2.2.2.2.1 3767 h2 valid toJ hM (-1 : ℤ) (-1 : ℤ) (-1 : ℤ) (-1 : ℤ)
          (by
              decide)
                (by
                    decide)
                      (by
                          decide)
                            (by
                                decide)
                                  (by rw [hComb.1 _ _ hlin_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hlin_eq] at hlin
      have hd0_eq : sieve45DivEq (sieve45Nsmul 3767 2230 (s45Deg1 2 5)) (s45Deg2 1981 3087 2661
          3141) = true := rfl
      have hd0 := hComb.2.2.1 3767 h2 valid toJ hM 2230
          (by decide) _ hlin.1 (by rw [hComb.1 _ _ hd0_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hd0_eq, hlin.2] at hd0
      have hd1 := hstep_walk (s45Deg2 1981 3087 2661 3141) (s45Deg2 2024 222 162 1404) hd0.1
          (by rfl) (by rfl)
      have hJ1 : toJ (s45Deg2 2024 222 162 1404) = toJ (s45Deg2 1981 3087 2661 3141) +
          (1 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd1.2, one_nsmul]
      have hd2 := hstep_walk (s45Deg2 2024 222 162 1404) (s45Deg2 3643 1064 1069 768) hd1.1
          (by rfl) (by rfl)
      have hJ2 : toJ (s45Deg2 3643 1064 1069 768) = toJ (s45Deg2 1981 3087 2661 3141) +
          (2 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd2.2, hJ1, add_assoc]; exact congrArg _ (succ_nsmul _ 1).symm
      have hd3 := hstep_walk (s45Deg2 3643 1064 1069 768) (s45Deg2 3597 1565 3069 1277) hd2.1
          (by rfl) (by rfl)
      have hJ3 : toJ (s45Deg2 3597 1565 3069 1277) = toJ (s45Deg2 1981 3087 2661 3141) +
          (3 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd3.2, hJ2, add_assoc]; exact congrArg _ (succ_nsmul _ 2).symm
      have hd4 := hstep_walk (s45Deg2 3597 1565 3069 1277) (s45Deg2 2156 178 2086 1033) hd3.1
          (by rfl) (by rfl)
      have hJ4 : toJ (s45Deg2 2156 178 2086 1033) = toJ (s45Deg2 1981 3087 2661 3141) +
          (4 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd4.2, hJ3, add_assoc]; exact congrArg _ (succ_nsmul _ 3).symm
      have hd5 := hstep_walk (s45Deg2 2156 178 2086 1033) (s45Deg2 2556 1301 251 331) hd4.1
          (by rfl) (by rfl)
      have hJ5 : toJ (s45Deg2 2556 1301 251 331) = toJ (s45Deg2 1981 3087 2661 3141) +
          (5 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd5.2, hJ4, add_assoc]; exact congrArg _ (succ_nsmul _ 4).symm
      have hd6 := hstep_walk (s45Deg2 2556 1301 251 331) (s45Deg2 340 514 2002 2751) hd5.1
          (by rfl) (by rfl)
      have hJ6 : toJ (s45Deg2 340 514 2002 2751) = toJ (s45Deg2 1981 3087 2661 3141) +
          (6 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd6.2, hJ5, add_assoc]; exact congrArg _ (succ_nsmul _ 5).symm
      have hd7 := hstep_walk (s45Deg2 340 514 2002 2751) (s45Deg2 2143 949 425 1422) hd6.1
          (by rfl) (by rfl)
      have hJ7 : toJ (s45Deg2 2143 949 425 1422) = toJ (s45Deg2 1981 3087 2661 3141) +
          (7 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd7.2, hJ6, add_assoc]; exact congrArg _ (succ_nsmul _ 6).symm
      have hd8 := hstep_walk (s45Deg2 2143 949 425 1422) (s45Deg2 2890 2197 1972 1479) hd7.1
          (by rfl) (by rfl)
      have hJ8 : toJ (s45Deg2 2890 2197 1972 1479) = toJ (s45Deg2 1981 3087 2661 3141) +
          (8 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd8.2, hJ7, add_assoc]; exact congrArg _ (succ_nsmul _ 7).symm
      have hd9 := hstep_walk (s45Deg2 2890 2197 1972 1479) (s45Deg2 2356 1817 1084 761) hd8.1
          (by rfl) (by rfl)
      have hJ9 : toJ (s45Deg2 2356 1817 1084 761) = toJ (s45Deg2 1981 3087 2661 3141) +
          (9 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd9.2, hJ8, add_assoc]; exact congrArg _ (succ_nsmul _ 8).symm
      have hd10 := hstep_walk (s45Deg2 2356 1817 1084 761) (s45Deg2 3335 2586 2718 858) hd9.1
          (by rfl) (by rfl)
      have hJ10 : toJ (s45Deg2 3335 2586 2718 858) = toJ (s45Deg2 1981 3087 2661 3141) +
          (10 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd10.2, hJ9, add_assoc]; exact congrArg _ (succ_nsmul _ 9).symm
      have hd11 := hstep_walk (s45Deg2 3335 2586 2718 858) (s45Deg2 432 3490 3335 384) hd10.1
          (by rfl) (by rfl)
      have hJ11 : toJ (s45Deg2 432 3490 3335 384) = toJ (s45Deg2 1981 3087 2661 3141) +
          (11 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd11.2, hJ10, add_assoc]; exact congrArg _ (succ_nsmul _ 10).symm
      have hd12 := hstep_walk (s45Deg2 432 3490 3335 384) (s45Deg2 2126 3620 442 705) hd11.1
          (by rfl) (by rfl)
      have hJ12 : toJ (s45Deg2 2126 3620 442 705) = toJ (s45Deg2 1981 3087 2661 3141) +
          (12 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd12.2, hJ11, add_assoc]; exact congrArg _ (succ_nsmul _ 11).symm
      have hts : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t =
          9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
      rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2024 222 162 1404) := by
          rw [htoJ_decomp, hJ1, hd0.2]
        have hdeq : d_pt = (s45Deg2 2024 222 162 1404) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd1.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2024 222 162 1404)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3643 1064 1069 768) := by
          rw [htoJ_decomp, hJ2, hd0.2]
        have hdeq : d_pt = (s45Deg2 3643 1064 1069 768) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd2.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3643 1064 1069 768)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2156 178 2086 1033) := by
          rw [htoJ_decomp, hJ4, hd0.2]
        have hdeq : d_pt = (s45Deg2 2156 178 2086 1033) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd4.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2156 178 2086 1033)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2556 1301 251 331) := by
          rw [htoJ_decomp, hJ5, hd0.2]
        have hdeq : d_pt = (s45Deg2 2556 1301 251 331) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd5.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2556 1301 251 331)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 340 514 2002 2751) := by
          rw [htoJ_decomp, hJ6, hd0.2]
        have hdeq : d_pt = (s45Deg2 340 514 2002 2751) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd6.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 340 514 2002 2751)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2143 949 425 1422) := by
          rw [htoJ_decomp, hJ7, hd0.2]
        have hdeq : d_pt = (s45Deg2 2143 949 425 1422) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd7.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2143 949 425 1422)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2356 1817 1084 761) := by
          rw [htoJ_decomp, hJ9, hd0.2]
        have hdeq : d_pt = (s45Deg2 2356 1817 1084 761) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd9.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2356 1817 1084 761)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3335 2586 2718 858) := by
          rw [htoJ_decomp, hJ10, hd0.2]
        have hdeq : d_pt = (s45Deg2 3335 2586 2718 858) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd10.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3335 2586 2718 858)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 432 3490 3335 384) := by
          rw [htoJ_decomp, hJ11, hd0.2]
        have hdeq : d_pt = (s45Deg2 432 3490 3335 384) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd11.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 432 3490 3335 384)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2126 3620 442 705) := by
          rw [htoJ_decomp, hJ12, hd0.2]
        have hdeq : d_pt = (s45Deg2 2126 3620 442 705) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd12.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2126 3620 442 705)) = false).symm hmem_pt)
    · rw [hv0, hv1, hv2, hv3] at htoJ_decomp
      have hlin_eq : sieve45DivEq (sieve45LinComb 3767 (1 : ℤ) (0 : ℤ) (2 : ℤ) (2 : ℤ)) (s45Deg1 3
          25) = true := rfl
      have hlin := hComb.2.2.2.2.1 3767 h2 valid toJ hM (1 : ℤ) (0 : ℤ) (2 : ℤ) (2 : ℤ)
          (by
              decide)
                (by
                    decide)
                      (by
                          decide)
                            (by
                                decide)
                                  (by rw [hComb.1 _ _ hlin_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hlin_eq] at hlin
      have hd0_eq : sieve45DivEq (sieve45Nsmul 3767 2230 (s45Deg1 3 25)) (s45Deg2 128 2067 1235 990)
          = true := rfl
      have hd0 := hComb.2.2.1 3767 h2 valid toJ hM 2230
          (by decide) _ hlin.1 (by rw [hComb.1 _ _ hd0_eq]; exact hComb.2.1 3767 _ (by rfl))
      rw [hComb.1 _ _ hd0_eq, hlin.2] at hd0
      have hd1 := hstep_walk (s45Deg2 128 2067 1235 990) (s45Deg2 3149 2411 8 51) hd0.1
          (by rfl) (by rfl)
      have hJ1 : toJ (s45Deg2 3149 2411 8 51) = toJ (s45Deg2 128 2067 1235 990) +
          (1 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd1.2, one_nsmul]
      have hd2 := hstep_walk (s45Deg2 3149 2411 8 51) (s45Deg2 2702 629 2221 1232) hd1.1
          (by rfl) (by rfl)
      have hJ2 : toJ (s45Deg2 2702 629 2221 1232) = toJ (s45Deg2 128 2067 1235 990) +
          (2 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd2.2, hJ1, add_assoc]; exact congrArg _ (succ_nsmul _ 1).symm
      have hd3 := hstep_walk (s45Deg2 2702 629 2221 1232) (s45Deg2 3383 1337 441 822) hd2.1
          (by rfl) (by rfl)
      have hJ3 : toJ (s45Deg2 3383 1337 441 822) = toJ (s45Deg2 128 2067 1235 990) +
          (3 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd3.2, hJ2, add_assoc]; exact congrArg _ (succ_nsmul _ 2).symm
      have hd4 := hstep_walk (s45Deg2 3383 1337 441 822) (s45Deg2 2507 3282 24 2364) hd3.1
          (by rfl) (by rfl)
      have hJ4 : toJ (s45Deg2 2507 3282 24 2364) = toJ (s45Deg2 128 2067 1235 990) +
          (4 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd4.2, hJ3, add_assoc]; exact congrArg _ (succ_nsmul _ 3).symm
      have hd5 := hstep_walk (s45Deg2 2507 3282 24 2364) (s45Deg2 2479 2491 3662 2930) hd4.1
          (by rfl) (by rfl)
      have hJ5 : toJ (s45Deg2 2479 2491 3662 2930) = toJ (s45Deg2 128 2067 1235 990) +
          (5 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd5.2, hJ4, add_assoc]; exact congrArg _ (succ_nsmul _ 4).symm
      have hd6 := hstep_walk (s45Deg2 2479 2491 3662 2930) (s45Deg2 307 1161 2458 3493) hd5.1
          (by rfl) (by rfl)
      have hJ6 : toJ (s45Deg2 307 1161 2458 3493) = toJ (s45Deg2 128 2067 1235 990) +
          (6 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd6.2, hJ5, add_assoc]; exact congrArg _ (succ_nsmul _ 5).symm
      have hd7 := hstep_walk (s45Deg2 307 1161 2458 3493) (s45Deg2 3550 1252 551 2499) hd6.1
          (by rfl) (by rfl)
      have hJ7 : toJ (s45Deg2 3550 1252 551 2499) = toJ (s45Deg2 128 2067 1235 990) +
          (7 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd7.2, hJ6, add_assoc]; exact congrArg _ (succ_nsmul _ 6).symm
      have hd8 := hstep_walk (s45Deg2 3550 1252 551 2499) (s45Deg2 3669 2241 3149 1558) hd7.1
          (by rfl) (by rfl)
      have hJ8 : toJ (s45Deg2 3669 2241 3149 1558) = toJ (s45Deg2 128 2067 1235 990) +
          (8 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd8.2, hJ7, add_assoc]; exact congrArg _ (succ_nsmul _ 7).symm
      have hd9 := hstep_walk (s45Deg2 3669 2241 3149 1558) (s45Deg2 2688 1671 3471 1279) hd8.1
          (by rfl) (by rfl)
      have hJ9 : toJ (s45Deg2 2688 1671 3471 1279) = toJ (s45Deg2 128 2067 1235 990) +
          (9 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd9.2, hJ8, add_assoc]; exact congrArg _ (succ_nsmul _ 8).symm
      have hd10 := hstep_walk (s45Deg2 2688 1671 3471 1279) (s45Deg2 2993 2531 3072 1578) hd9.1
          (by rfl) (by rfl)
      have hJ10 : toJ (s45Deg2 2993 2531 3072 1578) = toJ (s45Deg2 128 2067 1235 990) +
          (10 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd10.2, hJ9, add_assoc]; exact congrArg _ (succ_nsmul _ 9).symm
      have hd11 := hstep_walk (s45Deg2 2993 2531 3072 1578) (s45Deg2 2472 137 57 2345) hd10.1
          (by rfl) (by rfl)
      have hJ11 : toJ (s45Deg2 2472 137 57 2345) = toJ (s45Deg2 128 2067 1235 990) +
          (11 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd11.2, hJ10, add_assoc]; exact congrArg _ (succ_nsmul _ 10).symm
      have hd12 := hstep_walk (s45Deg2 2472 137 57 2345) (s45Deg2 2223 462 1242 2196) hd11.1
          (by rfl) (by rfl)
      have hJ12 : toJ (s45Deg2 2223 462 1242 2196) = toJ (s45Deg2 128 2067 1235 990) +
          (12 : ℕ) • toJ (s45Div2ToDiv ((2347, 2838, 1994, 2295))) := by
        rw [hd12.2, hJ11, add_assoc]; exact congrArg _ (succ_nsmul _ 11).symm
      have hts : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t =
          9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
      rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3149 2411 8 51) := by
          rw [htoJ_decomp, hJ1, hd0.2]
        have hdeq : d_pt = (s45Deg2 3149 2411 8 51) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd1.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3149 2411 8 51)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2702 629 2221 1232) := by
          rw [htoJ_decomp, hJ2, hd0.2]
        have hdeq : d_pt = (s45Deg2 2702 629 2221 1232) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd2.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2702 629 2221 1232)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3383 1337 441 822) := by
          rw [htoJ_decomp, hJ3, hd0.2]
        have hdeq : d_pt = (s45Deg2 3383 1337 441 822) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd3.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3383 1337 441 822)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2507 3282 24 2364) := by
          rw [htoJ_decomp, hJ4, hd0.2]
        have hdeq : d_pt = (s45Deg2 2507 3282 24 2364) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd4.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2507 3282 24 2364)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2479 2491 3662 2930) := by
          rw [htoJ_decomp, hJ5, hd0.2]
        have hdeq : d_pt = (s45Deg2 2479 2491 3662 2930) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd5.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2479 2491 3662 2930)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 307 1161 2458 3493) := by
          rw [htoJ_decomp, hJ6, hd0.2]
        have hdeq : d_pt = (s45Deg2 307 1161 2458 3493) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd6.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 307 1161 2458 3493)) = false).symm hmem_pt)
      · exact hfalse (by rfl)
      · have heqJ : toJ d_pt = toJ (s45Deg2 3669 2241 3149 1558) := by
          rw [htoJ_decomp, hJ8, hd0.2]
        have hdeq : d_pt = (s45Deg2 3669 2241 3149 1558) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd8.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 3669 2241 3149 1558)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2688 1671 3471 1279) := by
          rw [htoJ_decomp, hJ9, hd0.2]
        have hdeq : d_pt = (s45Deg2 2688 1671 3471 1279) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd9.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2688 1671 3471 1279)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2993 2531 3072 1578) := by
          rw [htoJ_decomp, hJ10, hd0.2]
        have hdeq : d_pt = (s45Deg2 2993 2531 3072 1578) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd10.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2993 2531 3072 1578)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2472 137 57 2345) := by
          rw [htoJ_decomp, hJ11, hd0.2]
        have hdeq : d_pt = (s45Deg2 2472 137 57 2345) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd11.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2472 137 57 2345)) = false).symm hmem_pt)
      · have heqJ : toJ d_pt = toJ (s45Deg2 2223 462 1242 2196) := by
          rw [htoJ_decomp, hJ12, hd0.2]
        have hdeq : d_pt = (s45Deg2 2223 462 1242 2196) := hM.2.2.2.2.2.1 d_pt _ hvd_pt hd12.1 heqJ
        rw [hdeq] at hmem_pt; exact Bool.false_ne_true (Eq.trans (rfl : sieve45BSTMem bst
            (sieve45DivPack 3767 (s45Deg2 2223 462 1242 2196)) = false).symm hmem_pt)

end SingmastersConjecture
