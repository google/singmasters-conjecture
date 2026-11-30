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
# Mordell–Weil Sieve Stage 2A S9B4 (Pillar 6)

Proves `sieve45_stage2a_s9_b4` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S9B4`). -/
theorem sieve45_stage2a_s9_b4 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (1416603988800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 11,
      14])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 +
      (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 2, 6,
      13, 16, 17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0, 11, 14])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) := by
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
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 11, 14] (s45Deg1 0 5)
        ([Sum.inr (false, s45Deg2 10 16 13 21),
            Sum.inl ([(0, 0x3400500009002f004000570008005700180023001d001e0056001b00060024), (0,
              0xa001c0016000e00140010000a002e0002000d0056001a00150018000e0026), (1,
              0xb0052001600120029004200490022), (2, 0x60039004a003a), (3, 0x540053), (4, 34)], (8,
              65, 13, 7)),
            Sum.inr (false, s45Deg1 64 39),
            Sum.inr (false, s45Deg2 31 81 70 11),
            Sum.inl ([(0, 0x3d00250057004a0040003500240021004c0034001b0057004c004c00100043), (1,
              0x2f003d003a002d002b001b00140042), (3, 0x12003e)], (3, 71, 12, 28)),
            Sum.inr (false, s45Deg2 3 71 22 87),
            Sum.inr (false, s45Deg2 51 88 86 24),
            Sum.inl ([(0, 0x12000e00410024001d0026003500040031003e003d003e0017005300430002), (3,
              0x29000b), (4, 4)], (41, 32, 3, 63)),
            Sum.inr (false, s45Deg2 41 32 49 71),
            Sum.inr (false, s45Deg2 79 12 68 39),
            Sum.inl ([(3, 0x1001a)], (55, 40, 17, 21)),
            Sum.inr (false, s45Deg1 56 23),
            Sum.inr (false, s45Deg2 0 87 62 76),
            Sum.inl ([(0, 0x3b004d000a000700270028002a0032001b001500200049002d004b004f0014), (0,
              0x4c0037002d0023001c001d002a00520008002c0027003000510053002f0037), (3, 0x290013)],
              (67, 10, 76, 56)),
            Sum.inr (false, s45Deg2 67 10 42 29),
            Sum.inr (false, s45Deg2 36 28 14 25),
            Sum.inl ([(0, 0x20004b002d0004001a0026001a00470052002c0057002e0049003800150043), (0,
              0x2c002900410042001d00330030003e00450007001300380045001300270019), (0,
              0x4002e0015001e003700580005002a003b002a00200019004e0037002e0014), (0,
              0x28001100020042000d001d000a00160042003e003400420054001c001d0049), (0,
              0x55005400460052004600010040002200480058000400480016000b00320048), (0,
              0x3400110047002a00020039001f003500250018000a000b00450044002a0002), (0,
              0x1300400051003a0042003400440025002c004f000b000d0030003800530016), (1,
              0x2a00100031002400110006004e0056), (2, 0x340014002d0020)], (47, 68, 43, 36)),
            Sum.inr (false, s45Deg2 47 68 15 45),
            Sum.inr (false, s45Deg2 21 12 13 16),
            Sum.inl ([(1, 0x2600300039003f0004004d002d0021), (2, 0x11001300480037)], (27, 37, 36,
              83)),
            Sum.inr (false, s45Deg2 27 37 30 46),
            Sum.inr (false, s45Deg2 78 45 74 1),
            Sum.inl ([(3, 0x580018)], (73, 46, 43, 36)),
            Sum.inr (false, s45Deg2 73 46 78 67),
            Sum.inr (false, s45Deg2 78 78 28 65),
            Sum.inl ([(0, 0x530037001e0013001a0007002a0053000200190009003a001a000b0004002c), (0,
              0x11001b002f0057003f0031004400450011004a00210055004300540032002c), (0,
              0x3d0037005800440042003200370052001a005100550030001900550037000d), (3, 0x57004e)],
              (72, 78, 77, 14)),
            Sum.inr (true, s45Deg1 34 37),
            Sum.inr (false, s45Deg2 2 44 5 18),
            Sum.inl ([(0, 0x24001b0045003a001900130020005100580029003a0043001f002500030028)], (6,
              0, 23, 5)),
            Sum.inr (false, s45Deg2 6 0 38 5),
            Sum.inr (false, s45Deg2 77 3 20 43),
            Sum.inl ([(0, 0x1100030039004e001c0046002f002b002f00480051003a003e001000080007), (0,
              0x4d003a0023001200320034004d0020000100060050002400570006000d0041), (1,
              0x22004a004500100021004d004c0021), (2, 0x1b002300530022), (3, 0x1d004a), (4, 1)],
              (31, 61, 5, 75)),
            Sum.inr (false, s45Deg2 31 61 19 69),
            Sum.inr (false, s45Deg2 42 17 59 88),
            Sum.inl ([(0, 0x5003e00250012002500400058003000460004004f000d0054002200580016), (1,
              0x140019002200290038001400360018), (4, 14)], (8, 51, 87, 21)),
            Sum.inr (false, s45Deg1 3 64),
            Sum.inr (false, s45Deg2 33 55 61 23),
            Sum.inl ([(0, 0x570013001c00560007004a003e004700580007004100200003003f00570009), (3,
              0x3a0055), (4, 41)], (10, 60, 68, 48)),
            Sum.inr (false, s45Deg1 54 47),
            Sum.inr (false, s45Deg2 51 69 62 46),
            Sum.inl ([(3, 0x250023), (4, 30)], (39, 20, 14, 40)),
            Sum.inr (false, s45Deg2 39 20 70 19),
            Sum.inr (false, s45Deg2 63 83 34 62),
            Sum.inl ([(0, 0xc003c000c00060057002f000a0039001500170035002400210016003c0024), (0,
              0xf0056000d004c000a002e0032002a005700330028001d001100020039002c), (4, 2)], (8, 19,
              33, 39)),
            Sum.inr (true, s45Deg1 28 48),
            Sum.inr (false, s45Deg2 26 26 35 56),
            Sum.inl ([(0, 0x3f00290010002f0028002600070027001c00120050003e0054005200520033), (0,
              0x1c0055004d0004000e002e000900360025004700530053001a000200040021), (0,
              0x1005700470057002f004e004b0045002b003f000d003f000b0055002f0025), (0,
              0x10005600570006004a004d0012002700150026004400360021005300150015), (0,
              0x2e003e004600380001003c004d000a003a0058004d0034004e000d00410031), (0,
              0x22002b001f000a004d0026004b004e00280041002300580016005000230053), (0,
              0x5700110044005000240010003c0036002a003000320046004f0029000e0001), (1,
              0x4e003600370038002a004e0011004c), (2, 0x420020001f0041)], (47, 17, 46, 71)),
            Sum.inr (false, s45Deg1 48 53),
            Sum.inr (false, s45Deg2 80 74 35 45),
            Sum.inl ([(1, 0x520023002d0009004b001d000a0028), (2, 0x3e000900260002)], (11, 80, 80,
              28)),
            Sum.inr (false, s45Deg1 68 39),
            Sum.inr (false, s45Deg2 74 54 55 87),
            Sum.inl ([(3, 0x410025)], (55, 6, 59, 72)),
            Sum.inr (false, s45Deg1 22 3),
            Sum.inr (false, s45Deg2 49 51 51 73),
            Sum.inl ([(0, 0xb00360049001600470055001a0037004f000900160033004e0031004c0031), (0,
              0x41004900430045002e00150019000200440047001b00010035005200350013), (0,
              0x3005300190046005400080007000900080051001b0019003b003700070018), (3, 0x250052), (4,
              37)], (61, 63, 71, 26)),
            Sum.inr (false, s45Deg2 61 63 51 83),
            Sum.inr (false, s45Deg2 42 16 7 27),
            Sum.inl ([(1, 0x3c0040001d0049005700480050002d), (2, 0x2f0052000e0044), (3, 0x380016),
              (4, 58)], (57, 17, 1, 3))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 2, 6, 13, 16, 17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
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
                                (by rw [hv3]; decide) hpt_ex [0, 2, 6, 13, 16, 17] (s45Deg1 87 5)
        ([Sum.inr (false, s45Deg2 8 0 32 84),
            Sum.inl ([(1, 0x35001000280013005200330006000d), (3, 0x330006), (4, 12)], (44, 38, 41,
              21)),
            Sum.inr (true, s45Deg1 12 80),
            Sum.inr (false, s45Deg2 9 11 54 64),
            Sum.inl ([(0, 0x1f0002004d003f0033004a0042000800240051000d00510035004c004a000a), (0,
              0x3f004c00100001003a00280005004f0010002e00340020004d002c001f001a), (0,
              0x37002b0047004b00490030003d001a0028003a004e003e00400048001d0003), (0,
              0x5800340052003b0031004700400022003c001c002b003a000c001b0056004f), (0,
              0x7000c004a001f000c00230005003300510055003e00390028003a00470020), (0,
              0x29005300380013003c0040001700200056004b00530042004600400002000c), (0,
              0xb0021003000280023003c003c0009002b00470047003c000d002300500011), (0,
              0x5000490019002c003a003500500007000500480054000c0052004100160019), (0,
              0x6001d0048002e000f003b004000290041003c0057000c004b004e00520046), (0,
              0x110056002c0003000c0058001300420031001d002e00080036002e00080010), (0,
              0x4a0051001800300029003e003f004c00030008004100560052000b00290021), (0,
              0x1a002a005000120001001000400031001f004f000e0045001e00400020000a), (0,
              0x2a002a004b0046002100180016004a002d0005003f00430048004a002a002b), (3, 0x7004b)],
              (85, 3, 74, 20)),
            Sum.inr (true, s45Deg1 55 85),
            Sum.inr (false, s45Deg2 82 4 81 15),
            Sum.inl ([(3, 0x4e0018), (4, 15)], (11, 50, 26, 67)),
            Sum.inr (true, s45Deg1 14 24),
            Sum.inr (false, s45Deg2 75 22 12 5),
            Sum.inl ([(0, 0x31003f000b002d000500340021003a00090017004300140011002d00550038), (0,
              0x4400260043000c0021001c003500470020004e0054003d00360015002f0041)], (81, 10, 23, 22)),
            Sum.inr (true, s45Deg1 13 38),
            Sum.inr (false, s45Deg2 46 17 68 20),
            Sum.inl ([(2, 0x4d004600030033), (3, 0x4b0049)], (12, 78, 6, 76)),
            Sum.inr (true, s45Deg1 6 61),
            Sum.inr (false, s45Deg2 65 48 30 86),
            Sum.inl ([(0, 0x6001c003c0003002b00080001001f004500380021000f0054001200280038), (0,
              0x20003c0058004300270023000d00360044003d0007004500450033004e0034), (0,
              0x350054003200290006002b003c005200160016003d0027003a0045004c004a), (0,
              0x32003e0043004b000f0016003e0047002e0007005500060053002f00500004), (1,
              0x19001f002f004c000c005100180055), (2, 0x2e001e00410050), (3, 0x3f0037)], (8, 12, 79,
              74)),
            Sum.inr (false, s45Deg2 8 12 57 30),
            Sum.inr (false, s45Deg2 35 59 71 29),
            Sum.inl ([(1, 0x54001d00430049002e001a004a0015), (3, 0x1a003b), (4, 82)], (83, 17, 86,
              27)),
            Sum.inr (false, s45Deg2 83 17 2 56),
            Sum.inr (false, s45Deg2 27 29 67 57),
            Sum.inl ([(0, 0x58002000070036002b0034004f001c004800220024004800440014003a003b), (0,
              0x15001c001a001a004300220021001d00050026004f00420008000e00010050), (0,
              0x51001a000e0042001b00200007001200230033000100080001002a00040055), (0,
              0x1c0044004b003f000e001900520006000e0005002e001c001b004b00420012), (0,
              0x26001700390057004900360043002c00510015003c00270019000800010057), (0,
              0xb00480011000e0026004a003800440047002d0039000c0007000a00320004), (0,
              0x2c00340053004e0024003000380014000900120037000b0029001c0019004e), (0,
              0x30038002c001f001d002e004e00060025004f00500056003f00550013002a), (0,
              0x2700230014000b000d0036002f0050004a004c001400320053002a004d0032), (0,
              0x180035001200110016005500260057000e00280011003a002c000a00290052), (0,
              0x4d002b001a0029000e0020000200080017004800320039000e0030003d0010), (0,
              0x2d003a004500480005003b004d002b0023003e001f00480023001c0052004c), (0,
              0x3004100270013004f00540035004e001c0045004200570051001a002b003c), (3, 0x1f003e)],
              (40, 26, 24, 11)),
            Sum.inr (false, s45Deg2 40 26 78 67),
            Sum.inr (false, s45Deg2 70 84 39 75),
            Sum.inl ([(3, 0x550032), (4, 85)], (81, 5, 39, 12)),
            Sum.inr (false, s45Deg2 81 5 88 38),
            Sum.inr (false, s45Deg2 26 25 13 8),
            Sum.inl ([(0, 0x43000300500006000b001700080043001a002d004700390022004e0014004d), (0,
              0x4000120020001e0054003000160051003f0038003600270010002d0056002f)], (82, 11, 9, 10)),
            Sum.inr (false, s45Deg2 82 11 84 14),
            Sum.inr (false, s45Deg2 62 11 81 2),
            Sum.inl ([(2, 0x41005800270014), (3, 0x100033)], (0, 53, 31, 53)),
            Sum.inr (false, s45Deg2 0 53 83 8),
            Sum.inr (false, s45Deg2 67 76 4 34),
            Sum.inl ([(0, 0x42001f002f001f00360030001e0047003100210022003a0046004e00500019), (0,
              0x16001700340004003c003a004100230034001b001200130027001700520003), (0,
              0xb00120028004e004900030052002000090034002300150021001f00310042), (0,
              0xe002600240039004200120028002200530002002c00310048003d00380008), (1,
              0x3500330048002e0058004b0010000d), (2, 0x27003100340038), (4, 83)], (57, 2, 50, 25))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
