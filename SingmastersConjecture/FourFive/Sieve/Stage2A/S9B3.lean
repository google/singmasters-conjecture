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
# Mordell–Weil Sieve Stage 2A S9B3 (Pillar 6)

Proves `sieve45_stage2a_s9_b3` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S9B3`). -/
theorem sieve45_stage2a_s9_b3 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (1416603988800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 2, 3,
      9, 12, 16])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0, 2, 4,
      6])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 +
      (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (0 : ℤ),
      (-1 : ℤ)), [0, 2, 3, 9, 12, 16])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 +
      (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 89 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 89) ≠ 0 := by decide
      have h2 : (2 : ZMod 89) ≠ 0 := by decide
      have : Fact (Nat.Prime 89) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 89) ≠ 0) := ⟨h5⟩
      rcases hArith 89 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 89 hp h2
      rcases hComb.2.2.2.2.2.1 89 1416603988800 703 1 584 3 481 0 ((12, 36, 6, 80))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((584 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
          ((481 : ℕ) : ℤ) * u 3) % (19 : ℤ)) =
          (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((584 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
            ((481 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) +
            (19 : ℤ) * ((0 : ℤ) * u 0 + (30 : ℤ) * u 1 + (0 : ℤ) * u 2 + (25 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((1416603988800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 89 18 1416603988800 19 703 1 584 3 481 ((12, 36, 6,
          80)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 2, 3, 9, 12, 16] (s45Deg1 1 84)
        ([Sum.inr (false, s45Deg2 25 33 8 40),
            Sum.inl ([(1, 0x34000c0022000e0037002200030037), (2, 0x30039004a0046), (3, 0xb004c)],
              (21, 44, 4, 9)),
            Sum.inr (true, s45Deg1 24 21),
            Sum.inr (false, s45Deg2 33 85 75 20),
            Sum.inl ([(0, 0x2b0013003900350046004f0010000600280010003b0030000e00520047003b), (1,
              0x50002300210050003a005000160039), (3, 0x240008)], (74, 18, 26, 34)),
            Sum.inr (false, s45Deg1 75 39),
            Sum.inr (false, s45Deg2 65 62 31 7),
            Sum.inl ([(0, 0x41001d00550011000b001c001c001300430031003a0033000e0040000c0045), (0,
              0x25001b0033002300350014002f00010041000900320054003a000700440012), (0,
              0x2c00060040004400560049004c001b003400460032002e004b001500170056), (1,
              0x5400310047001c0056002d003f0035), (2, 0x33001f00380020), (4, 27)], (49, 80, 0, 45)),
            Sum.inr (false, s45Deg2 49 80 12 27),
            Sum.inr (false, s45Deg2 4 81 41 18),
            Sum.inl ([(1, 0x2f003f00230042001c0033003f002d), (2, 0xc002700140044)], (16, 50, 42,
              28)),
            Sum.inr (false, s45Deg1 62 46),
            Sum.inr (false, s45Deg2 41 15 45 58),
            Sum.inl ([(0, 0x45004c004a001b005000330028002a00350009004f0034001b00420001003a), (1,
              0x11001a004d00500023003c003a001b), (2, 0x30002100530024), (4, 71)], (52, 9, 53, 7)),
            Sum.inr (false, s45Deg2 52 9 73 37),
            Sum.inr (false, s45Deg2 15 52 82 70),
            Sum.inr (true, s45Deg1 9 48),
            Sum.inr (false, s45Deg2 85 45 46 2),
            Sum.inl ([(1, 0xc0037000b0035002a0013003a0055)], (4, 26, 46, 41)),
            Sum.inr (true, s45Deg1 21 65),
            Sum.inr (false, s45Deg2 54 19 54 61),
            Sum.inl ([(0, 0x300025003c0047004800050035005600130008004b004b0042002e00580044), (0,
              0x130022002f0030000c00120023003c004a0013004e0057004c00030044004e), (0,
              0x56000e0004003c00020024002e004100040018002b001a00270049002b004b), (0,
              0x47005200420014001f003b00580049000d003f00360018004a004500190049), (0,
              0x560057004000560014000e0040003c003d002400530038004600230024004e), (0,
              0x26002700040001003b00500011000c001f002f0042001d0007003300390015), (0,
              0x27001f004e0046003d002a0022002400020010000d004a00430043001c0014), (0,
              0x3d003b0011004e0044001d0034004b002a0045000e004f000d002e00240051), (3, 0x3d0022)],
              (64, 46, 60, 63)),
            Sum.inr (false, s45Deg1 23 70),
            Sum.inr (false, s45Deg2 12 51 83 87),
            Sum.inl ([(0, 0x2b002e0040001e003100120012004b0012003e000f00280034003900200012), (3,
              0x230016), (4, 62)], (7, 6, 81, 86)),
            Sum.inr (false, s45Deg2 7 6 10 15),
            Sum.inr (false, s45Deg2 11 6 60 26),
            Sum.inl ([(4, 44)], (62, 69, 67, 2)),
            Sum.inr (false, s45Deg2 62 69 83 8),
            Sum.inr (false, s45Deg2 22 67 37 49),
            Sum.inl ([(0, 0x200031001a003200270026001e004500410043001b005100450014001a0048), (1,
              0x3000260020003c0055005800210018), (2, 0x1001000230054), (3, 0xf0037)], (5, 83, 31,
              53)),
            Sum.inr (false, s45Deg2 5 83 82 2),
            Sum.inr (false, s45Deg2 54 71 47 29),
            Sum.inl ([(1, 0x410037000600210008001f00300035), (2, 0x3a003d0015000a), (3, 0xe0016)],
              (71, 34, 17, 58)),
            Sum.inr (false, s45Deg2 71 34 20 75),
            Sum.inr (false, s45Deg2 45 2 43 39),
            Sum.inl ([(0, 0x550030005300280043001d00410050002f0026005700260007000a0003004d), (1,
              0xc002c00580010002d005100520055), (3, 0x49001e)], (20, 84, 23, 5)),
            Sum.inr (false, s45Deg2 20 84 34 70),
            Sum.inr (false, s45Deg2 38 12 71 83),
            Sum.inl ([(0, 0x26001f00570058002c001a000a0024001c002d003e002f001b000b00230022), (0,
              0xa00400051002200460008003e00400019001d0007000f0053005000240036), (0,
              0x1d004700400048000a00570021000900290019003400020020001500420015), (1,
              0x180004002a003e001a0055004f003e), (2, 0x37004800350050)], (83, 36, 45, 80)),
            Sum.inr (false, s45Deg1 46 45),
            Sum.inr (false, s45Deg2 83 82 33 28),
            Sum.inl ([(1, 0x440030002e0022004a0043002e002a), (2, 0x3e003500440055), (4, 64)], (33,
              73, 72, 32)),
            Sum.inr (false, s45Deg2 33 73 55 18),
            Sum.inr (false, s45Deg2 32 16 12 84),
            Sum.inl ([(0, 0x130030003000560035003a0016002a00080050005800270020000600230047), (1,
              0x4800050011002b0012003f003c0044), (2, 0x3b005100470001)], (32, 51, 21, 69)),
            Sum.inr (true, s45Deg1 43 61),
            Sum.inr (false, s45Deg2 26 81 64 56),
            Sum.inl ([(4, 21)], (86, 35, 18, 64)),
            Sum.inr (false, s45Deg2 86 35 24 10),
            Sum.inr (false, s45Deg2 55 48 3 2),
            Sum.inl ([(1, 0x4600210040004b0032000200080051)], (74, 52, 37, 0)),
            Sum.inr (false, s45Deg2 74 52 70 19),
            Sum.inr (false, s45Deg2 38 22 88 57),
            Sum.inl ([(0, 0x1c0006000a00460055003c00300026001a004d001500140056003c004d0002), (0,
              0x40002b0042002400210023003c003f00350007000800280042002d003b0001), (0,
              0x23001a0015004b004e00100056000e002d0049002a002b003100050025001e), (0,
              0x4a001300270038003d0002002b00380028001a00390004000f0055002a002c), (0,
              0x4c0045002200080005002300030033004000400028004e00510017004c0052), (0,
              0x3d002c0023004100240058003400290054001d002e002f003c003d000e0040), (0,
              0x3e004500040019004b000a003e00010046002d000100210029004a002f002d), (0,
              0x210019003d003e004200060025003d004e000b001800580009003600480010), (3, 0x460026)],
              (72, 40, 7, 87)),
            Sum.inr (false, s45Deg2 72 40 50 77),
            Sum.inr (false, s45Deg2 63 25 40 44),
            Sum.inl ([(0, 0x420050001400020009004100500042000d000500210028002c00150057000c), (3,
              0x230015)], (66, 62, 20, 34)),
            Sum.inr (true, s45Deg1 88 5),
            Sum.inr (false, s45Deg2 36 55 31 42),
            Sum.inl ([(4, 14)], (68, 36, 88, 80)),
            Sum.inr (false, s45Deg1 33 77),
            Sum.inr (false, s45Deg2 53 9 43 31),
            Sum.inl ([(0, 0x35003100290040003c000c00200037003e00480026000b001800050017004c), (1,
              0x25001f002a001f00190022002d0016), (2, 0x14004800170006), (3, 0x49003e)], (31, 76,
              81, 88))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0, 2, 4, 6])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 +
      (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 89 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 89) ≠ 0 := by decide
      have h2 : (2 : ZMod 89) ≠ 0 := by decide
      have : Fact (Nat.Prime 89) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 89) ≠ 0) := ⟨h5⟩
      rcases hArith 89 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 89 hp h2
      rcases hComb.2.2.2.2.2.1 89 1416603988800 703 1 584 3 481 0 ((12, 36, 6, 80))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((584 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
          ((481 : ℕ) : ℤ) * u 3) % (19 : ℤ)) =
          (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((584 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
            ((481 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) +
            (19 : ℤ) * ((0 : ℤ) * u 0 + (30 : ℤ) * u 1 + (0 : ℤ) * u 2 + (25 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((1416603988800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 89 18 1416603988800 19 703 1 584 3 481 ((12, 36, 6,
          80)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 2, 4, 6] (s45Deg1 7 8)
        ([Sum.inr (false, s45Deg2 44 43 73 68),
            Sum.inl ([(0, 0x4a0011004b002c003c00440048001000330016002a0040001a0046000b001b), (0,
              0x330058003e001d0021000b000d0058005200100040002d003400040011001c), (0,
              0x3b002500020017001e000c000400390058001f003c000f000c003c0005003e), (0,
              0x40057001d0030000900330033004000350042002c003e0009000e0014001c), (0,
              0x2800310034002d004d00360009001b002d003a0052002b0058000f00400052), (0,
              0x4b002500330013004b00560021000f003a0024000e00100049000300170021), (0,
              0x8001800480023004d004a0031005700180007002a00120044005700410046), (0,
              0x1f002b00170045002100060034000c00360007002e002f003c003400530017), (0,
              0x56000400240043001b00320006003d00240019003d00370020003a003e0030), (1,
              0x240047003a000e001f000900020046), (2, 0x52003100230020)], (29, 49, 15, 46)),
            Sum.inr (false, s45Deg2 29 49 83 8),
            Sum.inr (false, s45Deg2 25 14 58 76),
            Sum.inl ([(0, 0xa0053003600230018001d00580036000f00030046003900360057000e003e), (4,
              81)], (74, 80, 7, 52)),
            Sum.inr (true, s45Deg1 19 7),
            Sum.inr (false, s45Deg2 43 10 77 37),
            Sum.inl ([(2, 0x2f003f00560011), (3, 0x570030)], (4, 77, 16, 52)),
            Sum.inr (false, s45Deg2 4 77 5 74),
            Sum.inr (false, s45Deg2 2 61 37 7),
            Sum.inl ([(0, 0x1f00240027003700230056000e000a002c0011002400480021003d002c000b), (0,
              0x41001e000a002a0045004a003d0039004b000c0039001c0024003100110022), (3, 0x210056)],
              (14, 48, 64, 73)),
            Sum.inr (false, s45Deg2 14 48 19 69),
            Sum.inr (false, s45Deg2 58 25 87 43),
            Sum.inl ([(0, 0x22005800050055003600340038003e00270040003a0010000c001700170012), (0,
              0x4f00450041000e00130031005600230035002a003900080046001200240036), (0,
              0x5200340017004f001200580037001c005700530050001a00160042002d0009), (0,
              0x44000b0024002c00060058001f004e0034003800330046003b004a00020003), (0,
              0x55000b002e0025005100550021001f0018000700330048003f003400100051), (0,
              0x90044004e000a00080058004f003f0044004c000a003e00350040001f0007), (0,
              0x47005700060027002b00150039004e0004002500050039003a000300340022), (0,
              0x1e0003001f00450052001b002e002b004e00250029002300080004001d0007), (4, 74)], (88, 47,
              4, 69)),
            Sum.inr (false, s45Deg2 88 47 52 0),
            Sum.inr (false, s45Deg2 22 37 33 58),
            Sum.inl ([(0, 0x11003a00070056004d00260031002900550004004d00320048001a00410055), (0,
              0x3b0033001c00360053001f000d0048000500520020001f001d001c00050027), (0,
              0xa001f001600290031000b00320052001a0053004d002200470011002d004c), (0,
              0x30001300570044000e00160050001000440004001200160035004700020043), (0,
              0x30021003a0015001c00100035000c0052002b004e0010003b00170050000a), (0,
              0x2e00390015000b003200490056002400250053002e00040013003a001d0018), (0,
              0x5800430052004a003a004b001b00490036003d003e0047001a00310031001b), (0,
              0x350011003000210047004e0046004e002800440037001c004c0032004d0049), (0,
              0x1e003f000f00310008005500060008002d003f0015000f0032000500050031), (1,
              0x3f0012004e0008004d001300380023), (3, 0xe0026), (4, 43)], (33, 45, 1, 27)),
            Sum.inr (false, s45Deg1 66 57),
            Sum.inr (false, s45Deg2 9 15 39 57),
            Sum.inl ([(0, 0x2c0003005200440007004a0014004900070001002e001c004e0048001f0012), (3,
              0x52004d)], (76, 64, 59, 43)),
            Sum.inr (false, s45Deg2 76 64 27 28),
            Sum.inr (false, s45Deg2 84 1 4 6),
            Sum.inl ([(2, 0x120010004e000c), (4, 59)], (43, 84, 69, 34)),
            Sum.inr (true, s45Deg1 2 84),
            Sum.inr (false, s45Deg2 37 56 2 51),
            Sum.inl ([(0, 0x25000c000300550018000e004800040002001f003f0011002a001800290035), (0,
              0x1f001a004400400027002000200008004b0043004b001e001d003c0019000b), (3, 0x120041)],
              (2, 0, 0, 5)),
            Sum.inr (true, s45Deg1 81 6),
            Sum.inr (false, s45Deg2 65 49 50 58),
            Sum.inl ([(0, 0x39001a00340040003e00520034001700060024004b00330054002300060010), (0,
              0x4c005100260024001f000b005000540036002c005800090036004d00230034), (0,
              0x22002000120052002c003d000f002a002500450008003800220057001e0010), (0,
              0xf0026005200450034000c0047001e002f00450048002e0032003700390024), (0,
              0x3d000d0032005600560043000700010018003c00250042001c004b00180020), (0,
              0xd004d0054002e0042001d005300280047003d0032003b0017000f003b003c), (0,
              0x1d002d00090017004a00060013001200410017001d000f004d002d003d0007), (0,
              0x50024001a000700100058000b0056004c0024003a0012003200370051004d), (4, 36)], (17, 36,
              3, 80))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
