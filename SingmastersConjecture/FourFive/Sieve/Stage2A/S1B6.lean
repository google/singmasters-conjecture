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
# Mordell–Weil Sieve Stage 2A S1B6 (Pillar 6)

Proves `sieve45_stage2a_s1_b6` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S1B6`). -/
theorem sieve45_stage2a_s1_b6 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (163800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((81900 : ℤ), (81900 : ℤ), (0 : ℤ), (81901 : ℤ)),
      [3])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 +
      (3 : ℤ) * u 2 + (1 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0]), (((81900 : ℤ), (81900 : ℤ), (0 : ℤ),
      (81901 : ℤ)), [8])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (7 : ℤ) * u 1 + (8 : ℤ) * u 2 + (10 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((81900 : ℤ), (81900 : ℤ), (0 : ℤ),
      (81901 : ℤ)), [3])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (9 : ℤ) * u 1 + (3 : ℤ) * u 2 + (1 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 41 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 41) ≠ 0 := by decide
      have h2 : (2 : ZMod 41) ≠ 0 := by decide
      have : Fact (Nat.Prime 41) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 41) ≠ 0) := ⟨h5⟩
      rcases hArith 41 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 41 hp h2
      rcases hComb.2.2.2.2.2.1 41 163800 17 1 9 3 1 0 ((37, 13, 29, 37))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((9 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
          ((1 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 + (3 : ℤ) * u 2 + (1 : ℤ) * u 3) % (17 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [3] (s45Deg2 27 1 1 11)
        ([Sum.inl ([(3, 0x260019)], (36, 35, 26, 21)),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 37 4 12 22),
            Sum.inl ([(3, 0x12001a)], (3, 38, 3, 32)),
            Sum.inr (false, s45Deg1 20 38),
            Sum.inr (false, s45Deg2 32 19 17 39),
            Sum.inl ([(1, 0x110023001200120006000500200010)], (26, 20, 36, 10))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0]), (((81900 : ℤ), (81900 : ℤ), (0 : ℤ),
      (81901 : ℤ)), [8])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (7 : ℤ) * u 1 + (8 : ℤ) * u 2 + (10 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 1187 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 1187) ≠ 0 := by decide
      have h2 : (2 : ZMod 1187) ≠ 0 := by decide
      have : Fact (Nat.Prime 1187) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 1187) ≠ 0) := ⟨h5⟩
      rcases hArith 1187 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 1187 hp h2
      rcases hComb.2.2.2.2.2.1 1187 163800 17 1 7 8 10 0 ((1097, 148, 687, 986))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((7 : ℕ) : ℤ) * u 1 + ((8 : ℕ) : ℤ) * u 2 +
          ((10 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (7 : ℤ) * u 1 + (8 : ℤ) * u 2 + (10 : ℤ) * u 3) % (17 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1185 5)
          ([Sum.inr (false, s45Deg2 64 162 146 1140),
            Sum.inl ([(1, 0x2530063037a00b2042b026d047d03c3), (2, 0x80046f0012032c), (3,
              0x41401b1), (4, 55)], (140, 572, 200, 883))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1185 1182)
          ([Sum.inr (false, s45Deg2 140 572 987 304),
            Sum.inl ([(1, 0x35902ce045a0327047700f40447029b), (2, 0x488021001060362), (3,
              0x35002d9), (4, 974)], (64, 162, 1041, 47))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1186 5)
          ([Sum.inr (false, s45Deg2 384 52 647 36),
            Sum.inl ([(1, 0x2cf00460194041c030b02080340017e), (2, 0x16e044302ea03a2), (3,
              0x42c03d5), (4, 218)], (1178, 142, 646, 1033))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1186 1182)
          ([Sum.inr (false, s45Deg2 1178 142 541 154),
            Sum.inl ([(1, 0x3b2010a006201d20268010902e20289), (2, 0x10a02510295042e), (3,
              0x46101cd), (4, 848)], (384, 52, 540, 1151))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 722 654 1149 392),
            Sum.inl ([(1, 0x2690246002503db04a2044504710306), (2, 0x44e03400484008f), (3,
              0x18001ff), (4, 635)], (900, 1046, 595, 1080))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 1182)
          ([Sum.inr (false, s45Deg2 900 1046 592 107),
            Sum.inl ([(1, 0x41c027d00c2000c01f40344020b03d2), (2, 0x312035703dd03a0), (3,
              0x1ee029f), (4, 1033)], (722, 654, 38, 795))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 67 999 568 184),
            Sum.inl ([(1, 0x219013d03a002c7044903a6038901c5), (2, 0xc30277006a041f), (3,
              0x34004a0), (4, 856)], (210, 430, 367, 1160))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 1182)
          ([Sum.inr (false, s45Deg2 210 430 820 27),
            Sum.inl ([(1, 0x21a0231027b028802f50297000d0464), (2, 0x469025d02ed0131), (3,
              0x700332), (4, 688)], (67, 999, 619, 1003))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 1182)
          ([Sum.inr (false, s45Deg2 105 479 1158 137),
            Sum.inl ([(1, 0x3a8001803d5001b035503200075020f), (2, 0x1f30240039f0176), (3,
              0x2270129), (4, 837)], (868, 753, 574, 1015))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 868 753 613 172),
            Sum.inl ([(1, 0xd2004901ba043303f30404046403fb), (2, 0x7f00f803d60389), (3, 0x12f0417),
              (4, 314)], (105, 479, 29, 1050))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 622 378 1085 480),
            Sum.inl ([(1, 0x36200fb005e01bd01dd00af0455019a), (2, 0x163032e00490487), (3,
              0x4710284), (4, 941)], (949, 516, 1139, 215))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 618 1059 1066 1107),
            Sum.inl ([(1, 0x2580259042603f60044049d029701ef), (2, 0x2e5006701cd0141), (3,
              0x3270222), (4, 419)], (36, 253, 83, 87))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1187 475 163800 17 17 1 7 8 10 ((1097, 148, 687,
            986)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [8] (s45Deg2 216 37 86 1167)
          ([Sum.inl ([(2, 0xc30277006a041f), (3, 0x34004a0), (4, 856)], (210, 430, 367, 1160)),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 67 999 568 184),
            Sum.inl ([(2, 0x44903a6038901c5), (3, 0x3a002c7), (4, 317)], (473, 713, 1107, 75))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
