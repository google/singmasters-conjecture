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
# Mordell–Weil Sieve Stage 2A S0B29 (Pillar 6)

Proves `sieve45_stage2a_s0_b29` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B29`). -/
theorem sieve45_stage2a_s0_b29 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 2,
      10])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 +
      (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0,
      11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 +
      (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 2, 10])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 97 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 97) ≠ 0 := by decide
      have h2 : (2 : ZMod 97) ≠ 0 := by decide
      have : Fact (Nat.Prime 97) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 97) ≠ 0) := ⟨h5⟩
      rcases hArith 97 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 97 hp h2
      rcases hComb.2.2.2.2.2.1 97 12600 611 1 110 307 575 0 ((55, 37, 68, 18))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
          ((575 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
            ((575 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (13 : ℤ) * ((0 : ℤ) * u 0 + (8 : ℤ) * u 1 + (23 : ℤ) * u 2 + (44 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 97 39 12600 13 611 1 110 307 575 ((55, 37, 68, 18)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 2, 10] (s45Deg1 96 5)
        ([Sum.inr (false, s45Deg2 4 62 0 78),
            Sum.inl ([(0, 0x5f0044005d0047001c002f003c00430054000a004c0008003e003200540020), (0,
              0x4b00470036001a0029005c004b003a0027002b005500570034004200550005), (1,
              0x45004b003e002000070019000a0055), (2, 0x4b0026003b0059)], (74, 47, 26, 57)),
            Sum.inr (false, s45Deg2 82 63 36 77),
            Sum.inr (false, s45Deg2 36 71 17 7),
            Sum.inl ([(4, 79)], (81, 80, 59, 54)),
            Sum.inr (false, s45Deg2 73 72 70 65),
            Sum.inr (false, s45Deg2 69 75 95 78),
            Sum.inr (false, s45Deg2 77 51 51 16),
            Sum.inr (false, s45Deg2 30 84 87 66),
            Sum.inl ([(4, 43)], (35, 92, 90, 6)),
            Sum.inr (false, s45Deg1 14 51),
            Sum.inr (false, s45Deg2 35 82 51 78),
            Sum.inl ([(0, 0x370036003f001b000b00340019003700470003000a00260031004400180007), (0,
              0x2b001b004a006000430022005e005c0042002c002700510005005d0059003c), (0,
              0x10060001f002100100049001800350028001b005200420025002e004f003c), (1,
              0xd00150014003400590042005f0053)], (82, 63, 86, 80)),
            Sum.inr (false, s45Deg2 74 47 85 78),
            Sum.inr (false, s45Deg2 77 42 85 62),
            Sum.inl ([(3, 0x5f0027), (4, 30)], (77, 51, 8, 48)),
            Sum.inr (false, s45Deg2 69 75 66 68),
            Sum.inr (false, s45Deg2 87 22 72 8),
            Sum.inl ([(0, 0xc005a002c001a002f001c0013004500310026000d00600039004000180009), (0,
              0x4002b002500170045002f00230034003f0007002c0053000200480058005c), (0,
              0x25001e0055005b003c001500470044003b001e001d004b00140045004f0053), (0,
              0x3002a00250018005c0057002100600011000d005d00140039005200280049), (0,
              0x14002400110030003e001000370059005f001f0021005f00020027005c005a), (0,
              0x4200550010000700550041005b004300530020004f001e0016003000040003), (0,
              0x6000510032003e001a0058002d003d0031004a001f000a002800100058000f), (0,
              0x490001001e0037001400220044003c002a0040005600200044002200240007), (0,
              0x2c0046004f0021000e003600550032003d0028004800080041003a00310039), (1,
              0x19002a0034002000010010003d0018), (2, 0x1b00590013000e)], (77, 69, 28, 7)),
            Sum.inr (false, s45Deg2 85 12 55 45),
            Sum.inr (false, s45Deg2 10 32 45 16),
            Sum.inl ([(0, 0x2c00500010004b0059000e0018004d00050001004e002f0001002800150047), (0,
              0x2f001b004a000900500023000e0054000200280035004a005f004800350045), (1,
              0x1b005f0011005f0015003d0031005d), (3, 0x2e0038)], (30, 72, 95, 19)),
            Sum.inr (false, s45Deg1 92 36),
            Sum.inr (false, s45Deg2 76 95 6 94),
            Sum.inl ([(0, 0x540058004e0005000f00240056004e003d003c00530031005100500017002e), (2,
              0x40004b00600014)], (85, 12, 10, 14)),
            Sum.inr (false, s45Deg2 77 69 52 30),
            Sum.inr (false, s45Deg2 79 45 32 26),
            Sum.inl ([(0, 0x3d002d005b005d001800010004004d00110044005100100023005500320013), (0,
              0xd001700020010001900080017003e00240015004100220042002b00570038), (0,
              0x21003700400004001b0056005a003e00180004000400590019004c0008002d), (0,
              0x4d00320029005c000c00200004003d002100060049000c004b0060004a0055), (0,
              0x200040003f000b0026000d003c00330006002f0018002a002f005f00560042), (0,
              0x2f00370005004a0035003b002a003a00230002002f00190060004d0019005f), (0,
              0x4f003d002d002d00350034003b005400270057000e0044003f000300500010), (0,
              0x5d003d001c004a0006005c0056005e000c001a003c00550011005d00540041), (0,
              0x510004005c00180001000f00580009004d002a00360056005b000b0050002a), (0,
              0x4e000b0014005a005c0025000e004a004e005300330047005d000a00170030), (0,
              0xd0022002a00340033003600500058004e003b002300250047001e000f0035), (0,
              0xc005200560025005f00320004000c001b00010040001e0009005d003e001f), (2,
              0x6000400570019), (4, 26)], (58, 59, 16, 16)),
            Sum.inr (false, s45Deg2 66 44 85 20),
            Sum.inr (false, s45Deg2 40 19 85 79),
            Sum.inl ([(4, 39)], (64, 95, 39, 79)),
            Sum.inr (true, s45Deg1 3 25),
            Sum.inr (false, s45Deg2 75 71 54 73),
            Sum.inl ([(3, 0x5c0038), (4, 42)], (91, 85, 90, 15)),
            Sum.inr (true, s45Deg1 95 92),
            Sum.inr (false, s45Deg2 53 90 14 40),
            Sum.inl ([(0, 0x2d0018002e00220002004f00430018004b00250010004e0016005500050010), (0,
              0x1700470028004c002a00230022006000570026005200470055004400460059), (1,
              0x40043000c001a005400280040002c), (2, 0x1001a00470045)], (73, 72, 5, 0)),
            Sum.inr (false, s45Deg2 81 80 17 12),
            Sum.inr (false, s45Deg2 79 56 4 87),
            Sum.inl ([(1, 0x270055002b004400520021000b000a), (3, 0x190042)], (66, 44, 46, 81)),
            Sum.inr (false, s45Deg2 58 59 55 52),
            Sum.inr (false, s45Deg2 13 34 48 54),
            Sum.inl ([(3, 0x3d002a), (4, 13)], (1, 78, 62, 1))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (-1 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 97 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 97) ≠ 0 := by decide
      have h2 : (2 : ZMod 97) ≠ 0 := by decide
      have : Fact (Nat.Prime 97) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 97) ≠ 0) := ⟨h5⟩
      rcases hArith 97 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 97 hp h2
      rcases hComb.2.2.2.2.2.1 97 12600 611 1 110 307 575 0 ((55, 37, 68, 18))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
          ((575 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
            ((575 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (13 : ℤ) * ((0 : ℤ) * u 0 + (8 : ℤ) * u 1 + (23 : ℤ) * u 2 + (44 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 97 39 12600 13 611 1 110 307 575 ((55, 37, 68, 18)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 11] (s45Deg1 96 92)
        ([Sum.inr (false, s45Deg2 1 78 35 96),
            Sum.inl ([(2, 0x15001c005f003a)], (58, 59, 42, 45)),
            Sum.inr (false, s45Deg2 66 44 51 16),
            Sum.inr (false, s45Deg2 94 93 39 44),
            Sum.inl ([(1, 0x1f0009005a0053005f0049000f0010), (3, 0x210057)], (81, 80, 80, 85)),
            Sum.inr (false, s45Deg2 73 72 92 0),
            Sum.inr (false, s45Deg2 47 64 53 35),
            Sum.inl ([(0, 0x150037002a0025001d0036001f0029004e003a003d003a0008004d0052000d), (0,
              0x18000e004c0002003c0021005f002600160029004e0043003a004800260010), (1,
              0x8004c002c001c0003005d00450002), (3, 0x570048), (4, 70)], (53, 90, 83, 57)),
            Sum.inr (true, s45Deg1 95 5),
            Sum.inr (false, s45Deg2 91 85 7 82),
            Sum.inl ([(3, 0xa0007), (4, 40)], (75, 71, 43, 24)),
            Sum.inr (false, s45Deg1 3 72),
            Sum.inr (false, s45Deg2 64 95 58 18),
            Sum.inl ([(3, 0x420033)], (66, 44, 12, 77)),
            Sum.inr (false, s45Deg2 58 59 81 81),
            Sum.inr (false, s45Deg2 45 21 6 69),
            Sum.inl ([(0, 0x4c005b00120056004100310041004b0017005d004d004f0018004d00480036), (0,
              0x3b004f000f000f005b004300350057003700280047005c0021005f00160058), (0,
              0x2e001e002d0029003f0039002700070045002600190039003d002e001a002a), (0,
              0x10058000f004e004f0008003f0049005f001700350059000b00110017005d), (0,
              0x320015002d00120049005f0053004f0047001300320019005c001300360001), (0,
              0x27003a0033002800050014001c000600440057005900420001004e0006003b), (0,
              0x490019003d00490005003300390055004a004e0026002b0049000a0016001d), (0,
              0x52002400120055003a003f00220017001900150049005d0001000c001d0058), (0,
              0x4f003d000800020051002400490021004500130036002e002f003600240018), (0,
              0x48004f0023002b005500260041005f00210056002a002400080053002f0060), (0,
              0x52001b002200560030003f0049000100240023003c0005001c003500250060), (0,
              0x3d005e0039001c0037000600010008005600590034004f0027001a00030024), (2,
              0x33004800510055), (4, 25)], (77, 69, 45, 67)),
            Sum.inr (false, s45Deg2 85 12 87 83),
            Sum.inr (false, s45Deg2 23 3 25 44),
            Sum.inl ([(0, 0x2100240026004e0042000f00030020004a001100530020000f002600580019), (3,
              0x13004c), (4, 87)], (76, 95, 91, 3)),
            Sum.inr (false, s45Deg1 92 61),
            Sum.inr (false, s45Deg2 30 72 2 78),
            Sum.inl ([(0, 0x35000d0042002600400055005f002c00100011004100520004003e003a004a), (0,
              0x500035005e0051003b001b0037005d004f000c00380020000e0018001e0014), (1,
              0x22003d005100130060001300140056), (3, 0x3c0029), (4, 64)], (85, 12, 42, 52)),
            Sum.inr (false, s45Deg2 77 69 69 90),
            Sum.inr (false, s45Deg2 32 12 31 75),
            Sum.inl ([(0, 0x5a000b00230002004f005f004b004f0009004b0050003900360028004a0031), (0,
              0x2e001c0027002100460044000b002600240019004f001d003e000100240055), (0,
              0xa005f003d002100020007005f0022002600580001004f0022003800390043), (0,
              0x3d0037005b00490018003c0060005f0014001d0035005700030048004a0003), (0,
              0x4006000370031001a002c003200080001003300080001000f002e0042003d), (0,
              0x150056003700570006004e004a000f005f00160012003d002f0008001d0056), (0,
              0x4c0016005e0054000a0002003a0037005c002d0055003c00370056005e001d), (0,
              0x5a000d005000200048001d001b002d000a0004002d0015001c00330047000e), (0,
              0x46002500560026000c00050010005f005f0028000900330025003a00510031), (1,
              0x4500040005004d005f002900140039), (2, 0x1b0032005d0056)], (69, 75, 31, 29)),
            Sum.inr (false, s45Deg2 77 51 89 49),
            Sum.inr (false, s45Deg2 56 60 35 50),
            Sum.inl ([(3, 0x33002b), (4, 62)], (74, 47, 12, 19)),
            Sum.inr (false, s45Deg2 82 63 11 17),
            Sum.inr (false, s45Deg2 6 29 21 24),
            Sum.inl ([(0, 0x5000b0004002b000b001800060006002400450006005f00040053004c000f), (0,
              0x1b0043005b003b0039000300470008004b00570049004e00220020002e0001), (0,
              0x520028002000130059002100530024005c000f004f0030003b0035003a0055), (2,
              0x55003f003a000c), (3, 0x2c001c), (4, 82)], (35, 82, 46, 19)),
            Sum.inr (true, s45Deg1 14 46),
            Sum.inr (false, s45Deg2 35 92 7 91),
            Sum.inl ([(3, 0x44002f)], (77, 51, 46, 81)),
            Sum.inr (false, s45Deg2 69 75 2 19),
            Sum.inr (false, s45Deg2 73 72 27 32),
            Sum.inr (false, s45Deg2 81 80 38 43),
            Sum.inr (false, s45Deg2 36 71 80 90),
            Sum.inl ([(4, 60)], (82, 63, 61, 20)),
            Sum.inr (false, s45Deg2 74 47 71 40),
            Sum.inr (false, s45Deg2 49 25 26 28),
            Sum.inl ([(0, 0x2600450009002700060042003a0032001c005d002c00010005004200280027), (0,
              0x1300130031000e0030002d003000210052002e00310059003f004e00420028), (1,
              0x5d00590029000d0037002d000e001b), (3, 0x15004b), (4, 62)], (4, 62, 0, 19))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
