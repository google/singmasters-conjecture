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
# Mordell–Weil Sieve Stage 2A S5B9 (Pillar 6)

Proves `sieve45_stage2a_s5_b9` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S5B9`). -/
theorem sieve45_stage2a_s5_b9 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (a : List ℕ)
    (hva : ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((-1 : ℤ),
      (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
      (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
      (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ),
      (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ),
      (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ),
      (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)))
    (hmu : ∀ i : Fin 4, m i - v i = (183783600 : ℤ) * u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    a.any (Nat.beq (((1 : ℤ) * u 0 + (32 : ℤ) * u 1 + (10 : ℤ) * u 2 +
      (22 : ℤ) * u 3) % (47 : ℤ)).toNat) = true :=
  by
  as_aux_lemma =>
    have hp : Sieve45GoodPrime 577 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 577) ≠ 0 := by decide
    have h2 : (2 : ZMod 577) ≠ 0 := by decide
    have : Fact (Nat.Prime 577) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 577) ≠ 0) := ⟨h5⟩
    rcases hArith 577 hp h2 with ⟨valid, toJ, hM⟩
    have hpt_ex := hgp 577 hp h2
    rcases hComb.2.2.2.2.2.1 577 183783600 47 1 32 10 22 0 ((215, 7, 200, 191))
      h2 valid toJ hM
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
      ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
    have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((32 : ℕ) : ℤ) * u 1 + ((10 : ℕ) : ℤ) * u 2 +
        ((22 : ℕ) : ℤ) * u 3) % (47 : ℤ)) =
        (((1 : ℤ) * u 0 + (32 : ℤ) * u 1 + (10 : ℤ) * u 2 + (22 : ℤ) * u 3) % (47 : ℤ)) := by
      push_cast; rfl
    have hmu' : m - v = ((183783600 : ℕ) : ℤ) • u := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
    rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 575 5)
        ([Sum.inr (false, s45Deg2 276 286 36 406),
          Sum.inl ([(0, 0xdd00d7005201ae022b0235002a020901b4012c00c6013701fe004001530111), (0,
            0xb3006d0180020d00360166021500b70222023801a001d2001800bd00510117), (1,
            0x22e00fa011c003c013b01a100b301bf), (2, 0x1f5016100a00092), (4, 41)], (421, 281, 270,
            553))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 575 572)
        ([Sum.inr (false, s45Deg2 421 281 307 24),
          Sum.inl ([(0, 0x1e101010185020f0077005600ba001a005b002f018200c700ee00a100a70068), (0,
            0x1c7000c00ed01ff0129014b0221018d004f01de00df01cd005d002800460138), (1,
            0x20c022a00b7019d00dc022a02310047), (2, 0x14a001301ce01ce), (4, 391)], (276, 286, 541,
            171))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 576 5)
        ([Sum.inr (false, s45Deg2 321 283 66 175),
          Sum.inl ([(0, 0x2050096014d011900c601b802090025022b012300ae016b011d01f2000e0081), (0,
            0x67002b01930188008201e6015d00df01bd0199007600a20022000e012a011a), (1,
            0x620182005c022b016b013701570088), (2, 0x1b70134014400f2), (4, 378)], (134, 548, 73,
            391))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 576 572)
        ([Sum.inr (false, s45Deg2 134 548 504 186),
          Sum.inl ([(0, 0x10e01e700ac00b5008b01e800cf009301b9014e011b001702060168011101ec), (0,
            0x5015d00c5007801d70073004401080122020201b101410011011801f0005d), (1,
            0x21c01ed009100e20049020401ac000a), (2, 0x59010b01ec0170), (4, 278)], (321, 283, 511,
            402))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
        ([Sum.inr (false, s45Deg2 63 457 212 381),
          Sum.inl ([(0, 0x20c01dd023001b6016f002b018601d000d6020a001700f9009f01bd00310059), (0,
            0x3e0156001e012c0147018401b1011e022300b4015c00d301cc01700212023a), (1,
            0xa300f6005b01bb019b01390121012b), (2, 0x1f0010b020f00fe), (4, 389)], (436, 316, 41,
            188))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 572)
        ([Sum.inr (false, s45Deg2 436 316 536 389),
          Sum.inl ([(0, 0x94010401c201c601870240009a021c0176017800170098004c01f701b9015a), (0,
            0x1550031003000f1015100a9006e0178010a01e3021901cc01b5022c014d01b5), (1,
            0x7901a301e101d4021e01ba0121022d), (2, 0x18c01220160000e), (4, 221)], (63, 457, 365,
            196))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
        ([Sum.inr (false, s45Deg2 476 167 466 78),
          Sum.inl ([(0, 0x20b01f0024000dd008f017e01ba018601fa019501b30149013801f5001801ab), (0,
            0x6f000e0177013e01ce01fd00e3003b0075021801b50064021d006701a4014e), (1,
            0x1bb00bb0103019d01ea017601d201e0), (2, 0x7e003d00f80168), (4, 296)], (305, 160, 158,
            235))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 572)
        ([Sum.inr (false, s45Deg2 305 160 419 342),
          Sum.inl ([(0, 0x15002d0101008900d0000b01a00183023d0016007d010e0091000e014200ff), (0,
            0x141023e00a300660080020901fa0229013b0183000701ff01d3004501510031), (1,
            0x1fb01e0004b017e008b0221012401af), (2, 0xfb0026021900fe), (4, 131)], (476, 167, 111,
            499))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 572)
        ([Sum.inr (false, s45Deg2 48 182 307 525),
          Sum.inl ([(0, 0x49017201ce0040015601eb00cd0177012b00a000830007005100890173001e), (0,
            0xe0017a020f003a00ed00aa01cf0029016c002e0172016101f40077007e0122), (1,
            0x10801840079017901a6015701fa0157), (2, 0x1800a0001d009f), (4, 485)], (194, 67, 282,
            204))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
        ([Sum.inr (false, s45Deg2 194 67 295 373),
          Sum.inl ([(0, 0x7f005601e70102009f014c020400e1021d00ee0016006301f1018a00660064), (0,
            0x1670062009c010f01c9012f01190193004600220188011d00c601d20168015c), (1,
            0x1b302270142015a018c020900bb0228), (2, 0xf6004a00d501e8), (4, 247)], (48, 182, 270,
            52))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
        ([Sum.inr (false, s45Deg2 25 487 516 460),
          Sum.inl ([(0, 0x23201b401d401b801c1009b015e00620091022e007f011e02040053005300d3), (0,
            0x6901f9021b015f00e5017d01e601880062004201cf00950235008a00cf0013), (1,
            0x18001fa0222003701070164009d018a), (2, 0x37005f01ad0026), (4, 293)], (80, 545, 125,
            554))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 577 231 183783600 47 47 1 32 10 22 ((215, 7, 200,
          191)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
        ([Sum.inr (false, s45Deg2 84 316 1 22),
          Sum.inl ([(0, 0x96008c00a9009a020e01e60119019c00c801810106004000e100890226017b), (0,
            0x15f00230042021f0094020700f4019a00f60211017f004b022001d401ed0108), (1,
            0x1b0014701ed00f30227003d00df000d), (2, 0x176002401b301c5), (4, 557)], (123, 162, 307,
            17))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)

end SingmastersConjecture
