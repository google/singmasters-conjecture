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
# Mordell–Weil Sieve Stage 2A S0B26 (Pillar 6)

Proves `sieve45_stage2a_s0_b26` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B26`). -/
theorem sieve45_stage2a_s0_b26 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6301 : ℤ), (6300 : ℤ), (2 : ℤ), (6302 : ℤ)),
      [0, 8, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0,
      8]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 4]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 +
      (4 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6301 : ℤ), (6300 : ℤ), (2 : ℤ),
      (6302 : ℤ)), [0, 8, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 +
      (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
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
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 8, 11] (s45Deg2 85 12 55 45)
        ([Sum.inr (false, s45Deg2 10 32 45 16),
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
            Sum.inl ([(3, 0x3d002a), (4, 13)], (1, 78, 62, 1)),
            Sum.inr (true, s45Deg1 96 5),
            Sum.inr (false, s45Deg2 4 62 0 78),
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
              0x19002a0034002000010010003d0018), (2, 0x1b00590013000e)], (77, 69, 28, 7))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ)), [0, 8]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 4]), (((-1 : ℤ), (1 : ℤ),
      (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 +
      (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 131 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 131) ≠ 0 := by decide
      have h2 : (2 : ZMod 131) ≠ 0 := by decide
      have : Fact (Nat.Prime 131) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 131) ≠ 0) := ⟨h5⟩
      rcases hArith 131 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 131 hp h2
      rcases hComb.2.2.2.2.2.1 131 12600 169 1 125 121 146 0 ((102, 15, 112, 89))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((125 : ℕ) : ℤ) * u 1 + ((121 : ℕ) : ℤ) * u 2 +
          ((146 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((125 : ℕ) : ℤ) * u 1 + ((121 : ℕ) : ℤ) * u 2 +
            ((146 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (13 : ℤ) * ((0 : ℤ) * u 0 + (9 : ℤ) * u 1 + (9 : ℤ) * u 2 + (11 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 131 105 12600 13 169 1 125 121 146 ((102, 15, 112,
            89)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 8] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 103 88 84 71),
            Sum.inl ([(0, 0x2e001a005f0076002a00690050004d0044003b005300550035002a00490022), (1,
              0x40002b0032005000820073006d0069)], (25, 112, 104, 128)),
            Sum.inr (true, s45Deg1 1 126),
            Sum.inr (false, s45Deg2 59 103 43 66),
            Sum.inl ([(0, 0x480026003200100021001a00310035002a006f0052005e005b0034004d0042), (0,
              0x370068007d0071005a007a007b007700530035002a00670025006700350058), (0,
              0x34001700240068001500640034000b00750017005a0047001c006600090008), (0,
              0x68007a00740070002f00160078007c000900440021006b001f006f00150015), (0,
              0x70000e006e00040025006f005d004a0042000c0030007b00660050004e0060), (0,
              0x700620074004b0037001c0012001b0052002b0068002b0051005300750071), (0,
              0x1f00380052006600100081006f0058000800010035006b005b008000760072), (1,
              0x1f005b0050004b007b003d0038004c), (3, 0x670038), (4, 101)], (121, 124, 113, 12)),
            Sum.inr (true, s45Deg1 101 21),
            Sum.inr (false, s45Deg2 125 5 3 123),
            Sum.inl ([(0, 0x660047005f004e0065005f0069003000230023005900690080004b006b0073)], (107,
              76, 41, 35))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 131 105 12600 13 169 1 125 121 146 ((102, 15, 112,
            89)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 4] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 21 118 10 68),
            Sum.inl ([(0, 0xc008200410012006700060029000a007b005b001c00690004000800570024), (0,
              0x80002000d00040082002d001300340043004a002b004f003f003b00710014), (0,
              0x41005300500079001300550072004f007d005f00690001006100090024005b), (0,
              0xf0020007d00670062007a001900560063001600590039004f00800065006c), (0,
              0x4f0053007d00410030002200580055005e0052007900570031003500320005), (1,
              0x12000100560071004c005c003a0008), (2, 0x3b002e00010075), (4, 79)], (74, 68, 64,
              105)),
            Sum.inr (true, s45Deg1 129 5),
            Sum.inr (false, s45Deg2 35 116 52 47),
            Sum.inl ([(0, 0x1000570051004d00280035001f004a00620053003600140031002800730014), (0,
              0x63003a002c003c007e004b0054006800740057007d0006007d00620036000d), (1,
              0x460010006a00690018007300300001), (2, 0x44002c000b000b)], (68, 49, 43, 27)),
            Sum.inr (false, s45Deg1 50 44),
            Sum.inr (false, s45Deg2 43 112 130 66),
            Sum.inl ([(0, 0xc0007006e002a004b0018003b001e0012001d0029002d006e002b0059006d), (1,
              0x4800280041003600190076007e0072), (3, 0x500072)], (102, 87, 112, 80))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 131 105 12600 13 169 1 125 121 146 ((102, 15, 112,
            89)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 13)
          ([Sum.inr (false, s45Deg2 50 10 62 94),
            Sum.inl ([(0, 0x2b00450008001d007200750021002200450011002800290017007400540036), (0,
              0x4a006c004b004800450051000900820047005a00010005004b00800044002f), (0,
              0x100190029005c00580005001f000c0025001a005400390017004000410039), (0,
              0xa00710071004c007f00130068003c006d001800690069006a007d00100073), (0,
              0x6a000d0052000a0020003e002f006c0021003c0034002f0076002e00230035), (0,
              0x2200360073001c00070039004f000d000e006300770074007a004d0070000c), (2,
              0xd006e0005003b), (3, 0x4b0033), (4, 130)], (84, 113, 40, 88)),
            Sum.inr (false, s45Deg1 32 46),
            Sum.inr (false, s45Deg2 129 103 75 45),
            Sum.inl ([(0, 0x690018000a004e0025008000600010000f0035006b003500110019005b0062), (0,
              0x5b0055000300150067000200350074005700150073006000810021006a0041), (0,
              0x82005f007e00090035000d005b00360081006600720071006b001500620020), (1,
              0x4002c0060006f00610033004b005c), (2, 0x2b00760027003a), (3, 0x1d0021)], (103, 87,
              34, 106))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
