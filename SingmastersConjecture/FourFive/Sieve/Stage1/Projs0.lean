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
# Mordell–Weil Sieve Stage 1 Projs0 (Pillar 6)

Proves `sieve45_stage1_projs_0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Projs0`). -/
theorem sieve45_stage1_projs_0 (m : Fin 4 → ℤ)
    (hp_3 : Nat.testBit 0x132 (((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat) =
      true)
    (hp_17 : Nat.testBit 0x12f34 ((((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
      (10 : ℤ) * m 3) % (18 : ℤ)).toNat) = true)
    (hp_23 : Nat.testBit
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((((m 1 + m 2) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 1 + m 2 + m 3) % (2 : ℤ))) * (180 : ℤ) + (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) % (180 : ℤ)))).toNat) = true)
    (hp_71 : Nat.testBit 0x80801c114404c18710b82008c810c0107 (((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 +
      m 2) % (4 : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 +
      m 3) % (36 : ℤ))).toNat) = true)
    (hp_193 : Nat.testBit
      0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 ((((3 : ℤ) *
      m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) % (300 : ℤ)).toNat) = true)
    (hp_263 : Nat.testBit
      0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (360 : ℤ) + (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) % (360 : ℤ)))).toNat) = true)
    (hp_337 : Nat.testBit
      0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004 (((((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ)) * (200 : ℤ) + (((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) % (200 : ℤ))).toNat) = true)
    (hp_977 : Nat.testBit
      0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e ((((m 2) % (6 : ℤ)) * (252 : ℤ) + (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) % (252 : ℤ))).toNat) = true)
    (hp_1747 : Nat.testBit
      0xd7f35ffed2ffdeafffebb35f9eeeb6fefa765ddefffec377fddfd4f436fbb3bf2377d1a5daeef1efb9fdfc5f77
      ((((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ)).toNat) = true)
    (hp_2467 : Nat.testBit
      0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e ((((m 0) % (2 : ℤ)) * (2520 : ℤ) + (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ))).toNat) = true)
    : Nat.testBit
      0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e ((((m 0) % (2 : ℤ)) * (1260 : ℤ) + (((1095 : ℤ) * m 0 + (454 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) % (1260 : ℤ))).toNat) = true ∧
    Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff ((((m 2) % (6 : ℤ)) *
      (36 : ℤ) + (((32 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (33 : ℤ) * m 3) % (36 : ℤ))).toNat) =
      true ∧
    Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff ((((84 : ℤ) * m 0 +
      (61 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (180 : ℤ)).toNat) = true ∧
    Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 +
      m 3) % (2 : ℤ))) * (36 : ℤ) + (((11 : ℤ) * m 0 + (7 : ℤ) * m 1 + (5 : ℤ) * m 2 +
      (34 : ℤ) * m 3) % (36 : ℤ)))).toNat) = true ∧
    Nat.testBit 0xfeffbff3fefbefffffff ((((m 0 + (2 : ℤ) * m 2 + (3 : ℤ) * m 3) % (4 : ℤ)) *
      (20 : ℤ) + (((19 : ℤ) * m 1 + (2 : ℤ) * m 2 + (15 : ℤ) * m 3) % (20 : ℤ))).toNat) = true ∧
    Nat.testBit 0x70882994285f9c529 ((((m 0 + m 3) % (2 : ℤ)) * (36 : ℤ) + (((29 : ℤ) * m 0 +
      (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + (28 : ℤ) * m 3) % (36 : ℤ))).toNat) = true ∧
    Nat.testBit 0xfff7fdfbf7bdfff ((((57 : ℤ) * m 0 + (2 : ℤ) * m 1 + (25 : ℤ) * m 2 +
      (10 : ℤ) * m 3) % (60 : ℤ)).toNat) = true ∧
    Nat.testBit 0x790fb6d5f ((((m 0 + m 2) % (2 : ℤ)) * (18 : ℤ) + (((2 : ℤ) * m 0 +
      (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (18 : ℤ))).toNat) = true ∧
    Nat.testBit 0x5368f6 ((((((m 0 + m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 +
      m 2) % (2 : ℤ))) * (6 : ℤ) + (((2 : ℤ) * m 0 + (5 : ℤ) * m 1 + m 3) % (6 : ℤ)))).toNat) =
      true ∧
    Nat.testBit 0x3e ((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + (4 : ℤ) * m 2 +
      (4 : ℤ) * m 3) % (6 : ℤ)).toNat) = true ∧
    Nat.testBit 0x6 (((m 0 + m 1 + (2 : ℤ) * m 2 + m 3) % (3 : ℤ)).toNat) = true :=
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
  have hpow_lem : ∀ (f : Nat → Bool) (d k : Nat),
      Nat.rec f (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) d k = true →
      ∀ j, k * 2 ^ d ≤ j → j < (k + 1) * 2 ^ d → f j = true := by
    clear * -; intro f d; induction d with
    | zero =>
      intro k h j h1 h2
      have hj : j = k := by omega
      subst hj; exact h
    | succ d' ih =>
      intro k h j h1 h2; simp only [Bool.and_eq_true] at h
      by_cases hmid : j < (2 * k + 1) * 2 ^ d'
      · exact ih (2 * k) h.1 j (by ring_nf at h1 ⊢; omega) hmid
      · exact ih (2 * k + 1) h.2 j (by omega) (by ring_nf at h2 ⊢; omega)
  have hcode2_lem : ∀ a0 a1 s0 s1 : ℕ, a0 < s0 → a1 < s1 →
      a0 * s1 + a1 < s0 * s1 ∧ (a0 * s1 + a1) / s1 = a0 ∧ (a0 * s1 + a1) % s1 = a1 := by
    clear * -; intro a0 a1 s0 s1 h0 h1
    have hpos : 0 < s1 := lt_of_le_of_lt (Nat.zero_le _) h1
    refine ⟨by nlinarith only [h0, h1], ?_, ?_⟩
    · rw [Nat.mul_comm a0 s1, Nat.mul_add_div hpos, Nat.div_eq_of_lt h1, Nat.add_zero]
    · rw [Nat.mul_comm a0 s1, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  have hcode3_lem : ∀ a0 a1 a2 s0 s1 s2 : ℕ, a0 < s0 → a1 < s1 → a2 < s2 →
      (a0 * s1 + a1) * s2 + a2 < s0 * s1 * s2 ∧ ((a0 * s1 + a1) * s2 + a2) / (s1 * s2) = a0 ∧
      (((a0 * s1 + a1) * s2 + a2) / s2) % s1 = a1 ∧ ((a0 * s1 + a1) * s2 + a2) % s2 = a2 := by
    clear * -; intro a0 a1 a2 s0 s1 s2 h0 h1 h2
    have hp1 : 0 < s1 := lt_of_le_of_lt (Nat.zero_le _) h1
    have hp2 : 0 < s2 := lt_of_le_of_lt (Nat.zero_le _) h2
    have hq : ((a0 * s1 + a1) * s2 + a2) / s2 = a0 * s1 + a1 := by
      rw [Nat.mul_comm (a0 * s1 + a1) s2, Nat.mul_add_div hp2, Nat.div_eq_of_lt h2, Nat.add_zero]
    have hm : ((a0 * s1 + a1) * s2 + a2) % s2 = a2 := by
      rw [Nat.mul_comm (a0 * s1 + a1) s2, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    have hq0 : ((a0 * s1 + a1) * s2 + a2) / (s1 * s2) = a0 := by
      rw [Nat.mul_comm s1 s2, ← Nat.div_div_eq_div_mul, hq, Nat.mul_comm a0 s1,
          Nat.mul_add_div hp1, Nat.div_eq_of_lt h1, Nat.add_zero]
    have hm1 : (((a0 * s1 + a1) * s2 + a2) / s2) % s1 = a1 := by
      rw [hq, Nat.mul_comm a0 s1, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have hlt1 : a0 * s1 + a1 < s0 * s1 := by nlinarith only [h0, h1]
    exact ⟨by nlinarith only [hlt1, h2], hq0, hm1, hm⟩
  have hpr_51 : Nat.testBit
      0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e ((((m 0) % (2 : ℤ)) * (1260 : ℤ) + (((1095 : ℤ) * m 0 + (454 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) % (1260 : ℤ))).toNat) = true := by
    let projFn (c : Nat) : Nat := let a0 := c / 2520; let a1 := c % 2520; ((1 * a0 +
        0 * a1) % 2) * 1260 + ((630 * a0 + 1 * a1) % 1260)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 5040) || !(Nat.testBit
        0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e c) || Nat.testBit 0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 13 0 = true := by
      decide +kernel
    let cm := (((m 0) % (2 : ℤ)) * (2520 : ℤ) + (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 +
        (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ))).toNat
    let am0 : ℕ := ((m 0) % (2 : ℤ)).toNat
    rcases hdiv_lt (m 0) 2 (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : (m 0) = (2 : ℤ) * ((m 0) / (2 : ℤ)) + (am0 : ℤ) := ham0_eq
    let am1 : ℕ := (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 +
        m 3) % (2520 : ℤ)).toNat
    rcases hdiv_lt ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) 2520
        (by decide) with ⟨ham1_lt, ham1_z, ham1_eq⟩
    push_cast at ham1_z
    have ham1_eq' : ((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) =
        (2520 : ℤ) * (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 +
        m 3) / (2520 : ℤ)) + (am1 : ℤ) := ham1_eq
    have hcm_def : cm = am0 * 2520 + am1 := by
      simp only [cm]; rw [← ham0_z, ← ham1_z]; exact (htonat2 am0 am1 2520).symm
    rcases hcode2_lem am0 am1 2 2520 ham0_lt ham1_lt with ⟨hcm_lt', hu0', hu1'⟩
    have hcm_lt : cm < 5040 := by rw [hcm_def]; exact hcm_lt'
    have hu0 : cm / 2520 = am0 := by rw [hcm_def]; exact hu0'
    have hu1 : cm % 2520 = am1 := by rw [hcm_def]; exact hu1'
    have h1 := hpow_lem chkOne 13 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit
        0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e (projFn cm) = true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_2467] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((m 0) % (2 : ℤ)) * (1260 : ℤ) + (((1095 : ℤ) * m 0 +
        (454 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) % (1260 : ℤ))).toNat := by
      have hmod_l0 : ((m 0) % (2 : ℤ)) = (((1 * am0 + 0 * am1) % 2 : ℕ) : ℤ) := by
        have heq_m : (m 0) = ((1 : ℤ) * (am0 : ℤ) + (0 : ℤ) * (am1 : ℤ)) +
            (2 : ℤ) * ((1 : ℤ) * ((m 0) / (2 : ℤ))) := by linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      have hmod_l1 : (((1095 : ℤ) * m 0 + (454 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) % (1260 : ℤ)) =
          (((630 * am0 + 1 * am1) % 1260 : ℕ) : ℤ) := by
        have heq_m : ((1095 : ℤ) * m 0 + (454 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) =
            ((630 : ℤ) * (am0 : ℤ) + (1 : ℤ) * (am1 : ℤ)) + (1260 : ℤ) * ((-1 : ℤ) * m 0 +
            (-1 : ℤ) * m 1 + (-1 : ℤ) * m 2 + (1 : ℤ) * ((m 0) / (2 : ℤ)) +
            (2 : ℤ) * (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 +
            m 3) / (2520 : ℤ))) := by linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hu1, hmod_l0, hmod_l1]
      exact htonat2 _ _ _
    rw [← hpeq]; exact hbit_p
  have hpr_21 : Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff ((((m 2) % (6 :
      ℤ)) * (36 : ℤ) + (((32 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (33 : ℤ) *
      m 3) % (36 : ℤ))).toNat) = true := by
    let projFn (c : Nat) : Nat := let a0 := c / 252; let a1 := c % 252; ((1 * a0 +
        0 * a1) % 6) * 36 + ((24 * a0 + 25 * a1) % 36)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 1512) || !(Nat.testBit
        0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e c) || Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 11 0 = true := by
      decide +kernel
    let cm := (((m 2) % (6 : ℤ)) * (252 : ℤ) + (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 +
        (25 : ℤ) * m 2 + (249 : ℤ) * m 3) % (252 : ℤ))).toNat
    let am0 : ℕ := ((m 2) % (6 : ℤ)).toNat
    rcases hdiv_lt (m 2) 6 (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : (m 2) = (6 : ℤ) * ((m 2) / (6 : ℤ)) + (am0 : ℤ) := ham0_eq
    let am1 : ℕ := (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
        (249 : ℤ) * m 3) % (252 : ℤ)).toNat
    rcases hdiv_lt ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) 252
        (by decide) with ⟨ham1_lt, ham1_z, ham1_eq⟩
    push_cast at ham1_z
    have ham1_eq' : ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) =
        (252 : ℤ) * (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
        (249 : ℤ) * m 3) / (252 : ℤ)) + (am1 : ℤ) := ham1_eq
    have hcm_def : cm = am0 * 252 + am1 := by
      simp only [cm]; rw [← ham0_z, ← ham1_z]; exact (htonat2 am0 am1 252).symm
    rcases hcode2_lem am0 am1 6 252 ham0_lt ham1_lt with ⟨hcm_lt', hu0', hu1'⟩
    have hcm_lt : cm < 1512 := by rw [hcm_def]; exact hcm_lt'
    have hu0 : cm / 252 = am0 := by rw [hcm_def]; exact hu0'
    have hu1 : cm % 252 = am1 := by rw [hcm_def]; exact hu1'
    have h1 := hpow_lem chkOne 11 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff (projFn cm) =
        true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_977] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((m 2) % (6 : ℤ)) * (36 : ℤ) + (((32 : ℤ) * m 0 + (7 : ℤ) * m 1 +
        m 2 + (33 : ℤ) * m 3) % (36 : ℤ))).toNat := by
      have hmod_l0 : ((m 2) % (6 : ℤ)) = (((1 * am0 + 0 * am1) % 6 : ℕ) : ℤ) := by
        have heq_m : (m 2) = ((1 : ℤ) * (am0 : ℤ) + (0 : ℤ) * (am1 : ℤ)) +
            (6 : ℤ) * ((1 : ℤ) * ((m 2) / (6 : ℤ))) := by linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      have hmod_l1 : (((32 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (33 : ℤ) * m 3) % (36 : ℤ)) =
          (((24 * am0 + 25 * am1) % 36 : ℕ) : ℤ) := by
        have heq_m : ((32 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (33 : ℤ) * m 3) =
            ((24 : ℤ) * (am0 : ℤ) + (25 : ℤ) * (am1 : ℤ)) + (36 : ℤ) * ((-113 : ℤ) * m 0 +
            (-38 : ℤ) * m 1 + (-18 : ℤ) * m 2 + (-172 : ℤ) * m 3 + (4 : ℤ) * ((m 2) / (6 : ℤ)) +
            (175 : ℤ) * (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
            (249 : ℤ) * m 3) / (252 : ℤ))) := by linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hu1, hmod_l0, hmod_l1]
      exact htonat2 _ _ _
    rw [← hpeq]; exact hbit_p
  have hpr_35 : Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff ((((84 : ℤ) * m 0 +
      (61 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (180 : ℤ)).toNat) = true := by
    let projFn (c : Nat) : Nat := let a0 := c; ((1 * a0) % 180)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 360) || !(Nat.testBit
        0xd7f35ffed2ffdeafffebb35f9eeeb6fefa765ddefffec377fddfd4f436fbb3bf2377d1a5daeef1efb9fdfc5f77
        c) || Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 9 0 = true := by
      decide +kernel
    let cm := (((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ)).toNat
    let am0 : ℕ := (((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ)).toNat
    rcases hdiv_lt ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) 360
        (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) =
        (360 : ℤ) * (((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) / (360 : ℤ)) +
        (am0 : ℤ) := ham0_eq
    have hu0 : cm = am0 := rfl
    have hcm_lt : cm < 360 := ham0_lt
    have h1 := hpow_lem chkOne 9 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff (projFn cm) = true :=
        by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_1747] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (13 : ℤ) * m 2 +
        m 3) % (180 : ℤ)).toNat := by
      have hmod_l0 : (((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (180 : ℤ)) =
          (((1 * am0) % 180 : ℕ) : ℤ) := by
        have heq_m : ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) =
            ((1 : ℤ) * (am0 : ℤ)) + (180 : ℤ) * ((-1 : ℤ) * m 2 + (2 : ℤ) * (((84 : ℤ) * m 0 +
            (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) / (360 : ℤ))) := by linarith only [ham0_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hmod_l0]
      exact (Int.toNat_natCast _).symm
    rw [← hpeq]; exact hbit_p
  have hpr_19 : Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a ((((((m 1) % (2 : ℤ)) *
      (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (36 : ℤ) + (((11 : ℤ) * m 0 + (7 : ℤ) * m 1 +
      (5 : ℤ) * m 2 + (34 : ℤ) * m 3) % (36 : ℤ)))).toNat) = true := by
    let projFn (c : Nat) : Nat := let a0 := c / 720; let a1 := (c / 360) % 2; let a2 :=
        c % 360; (((1 * a0 + 0 * a1 + 0 * a2) % 2) * 2 + ((0 * a0 + 1 * a1 + 0 * a2) % 2)) * 36 +
        ((0 * a0 + 0 * a1 + 1 * a2) % 36)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 1440) || !(Nat.testBit
        0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 c) || Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 11 0 = true := by
      decide +kernel
    let cm := (((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (360 : ℤ) +
        (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) % (360 : ℤ)))).toNat
    let am0 : ℕ := ((m 1) % (2 : ℤ)).toNat
    rcases hdiv_lt (m 1) 2 (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : (m 1) = (2 : ℤ) * ((m 1) / (2 : ℤ)) + (am0 : ℤ) := ham0_eq
    let am1 : ℕ := ((m 0 + m 3) % (2 : ℤ)).toNat
    rcases hdiv_lt (m 0 + m 3) 2 (by decide) with ⟨ham1_lt, ham1_z, ham1_eq⟩
    push_cast at ham1_z
    have ham1_eq' : (m 0 + m 3) = (2 : ℤ) * ((m 0 + m 3) / (2 : ℤ)) + (am1 : ℤ) := ham1_eq
    let am2 : ℕ := (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
        (358 : ℤ) * m 3) % (360 : ℤ)).toNat
    rcases hdiv_lt ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) 360
        (by decide) with ⟨ham2_lt, ham2_z, ham2_eq⟩
    push_cast at ham2_z
    have ham2_eq' : ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) =
        (360 : ℤ) * (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
        (358 : ℤ) * m 3) / (360 : ℤ)) + (am2 : ℤ) := ham2_eq
    have hcm_def : cm = (am0 * 2 + am1) * 360 + am2 := by
      simp only [cm]; rw [← ham0_z, ← ham1_z, ← ham2_z]; exact (htonat3 am0 am1 am2 2 360).symm
    rcases hcode3_lem am0 am1 am2 2 2 360 ham0_lt ham1_lt ham2_lt with ⟨hcm_lt', hu0', hu1', hu2'⟩
    have hcm_lt : cm < 1440 := by rw [hcm_def]; exact hcm_lt'
    have hu0 : cm / 720 = am0 := by rw [hcm_def]; exact hu0'
    have hu1 : (cm / 360) % 2 = am1 := by rw [hcm_def]; exact hu1'
    have hu2 : cm % 360 = am2 := by rw [hcm_def]; exact hu2'
    have h1 := hpow_lem chkOne 11 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a (projFn cm) = true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_263] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (36 : ℤ) +
        (((11 : ℤ) * m 0 + (7 : ℤ) * m 1 + (5 : ℤ) * m 2 + (34 : ℤ) * m 3) % (36 : ℤ)))).toNat := by
      have hmod_l0 : ((m 1) % (2 : ℤ)) = (((1 * am0 + 0 * am1 + 0 * am2) % 2 : ℕ) : ℤ) := by
        have heq_m : (m 1) = ((1 : ℤ) * (am0 : ℤ) + (0 : ℤ) * (am1 : ℤ) + (0 : ℤ) * (am2 : ℤ)) +
            (2 : ℤ) * ((1 : ℤ) * ((m 1) / (2 : ℤ))) := by
              linarith only [ham0_eq', ham1_eq', ham2_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      have hmod_l1 : ((m 0 + m 3) % (2 : ℤ)) = (((0 * am0 + 1 * am1 + 0 * am2) % 2 : ℕ) : ℤ) := by
        have heq_m : (m 0 + m 3) = ((0 : ℤ) * (am0 : ℤ) + (1 : ℤ) * (am1 : ℤ) +
            (0 : ℤ) * (am2 : ℤ)) + (2 : ℤ) * ((1 : ℤ) * ((m 0 + m 3) / (2 : ℤ))) := by
              linarith only [ham0_eq', ham1_eq', ham2_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      have hmod_l2 : (((11 : ℤ) * m 0 + (7 : ℤ) * m 1 + (5 : ℤ) * m 2 +
          (34 : ℤ) * m 3) % (36 : ℤ)) = (((0 * am0 + 0 * am1 + 1 * am2) % 36 : ℕ) : ℤ) := by
        have heq_m : ((11 : ℤ) * m 0 + (7 : ℤ) * m 1 + (5 : ℤ) * m 2 + (34 : ℤ) * m 3) =
            ((0 : ℤ) * (am0 : ℤ) + (0 : ℤ) * (am1 : ℤ) + (1 : ℤ) * (am2 : ℤ)) +
            (36 : ℤ) * ((-8 : ℤ) * m 0 + (-2 : ℤ) * m 1 + (-1 : ℤ) * m 2 + (-9 : ℤ) * m 3 +
            (10 : ℤ) * (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
            (358 : ℤ) * m 3) / (360 : ℤ))) := by linarith only [ham0_eq', ham1_eq', ham2_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hu1, hu2, hmod_l0, hmod_l1, hmod_l2]
      exact htonat3 _ _ _ _ _
    rw [← hpeq]; exact hbit_p
  have hpr_36 : Nat.testBit 0xfeffbff3fefbefffffff ((((m 0 + (2 : ℤ) * m 2 +
      (3 : ℤ) * m 3) % (4 : ℤ)) * (20 : ℤ) + (((19 : ℤ) * m 1 + (2 : ℤ) * m 2 +
      (15 : ℤ) * m 3) % (20 : ℤ))).toNat) = true := by
    let projFn (c : Nat) : Nat := let a0 := c / 200; let a1 := c % 200; ((0 * a0 +
        3 * a1) % 4) * 20 + ((15 * a0 + 9 * a1) % 20)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 1600) || !(Nat.testBit
        0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004 c) || Nat.testBit 0xfeffbff3fefbefffffff (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 11 0 = true := by
      decide +kernel
    let cm := ((((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ)) * (200 : ℤ) +
        (((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) % (200 : ℤ))).toNat
    let am0 : ℕ := (((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ)).toNat
    rcases hdiv_lt ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) 8
        (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) =
        (8 : ℤ) * (((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) / (8 : ℤ)) + (am0 : ℤ) := ham0_eq
    let am1 : ℕ := (((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 +
        (5 : ℤ) * m 3) % (200 : ℤ)).toNat
    rcases hdiv_lt ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) 200
        (by decide) with ⟨ham1_lt, ham1_z, ham1_eq⟩
    push_cast at ham1_z
    have ham1_eq' : ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) =
        (200 : ℤ) * (((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 +
        (5 : ℤ) * m 3) / (200 : ℤ)) + (am1 : ℤ) := ham1_eq
    have hcm_def : cm = am0 * 200 + am1 := by
      simp only [cm]; rw [← ham0_z, ← ham1_z]; exact (htonat2 am0 am1 200).symm
    rcases hcode2_lem am0 am1 8 200 ham0_lt ham1_lt with ⟨hcm_lt', hu0', hu1'⟩
    have hcm_lt : cm < 1600 := by rw [hcm_def]; exact hcm_lt'
    have hu0 : cm / 200 = am0 := by rw [hcm_def]; exact hu0'
    have hu1 : cm % 200 = am1 := by rw [hcm_def]; exact hu1'
    have h1 := hpow_lem chkOne 11 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0xfeffbff3fefbefffffff (projFn cm) = true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_337] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((m 0 + (2 : ℤ) * m 2 + (3 : ℤ) * m 3) % (4 : ℤ)) * (20 : ℤ) +
        (((19 : ℤ) * m 1 + (2 : ℤ) * m 2 + (15 : ℤ) * m 3) % (20 : ℤ))).toNat := by
      have hmod_l0 : ((m 0 + (2 : ℤ) * m 2 + (3 : ℤ) * m 3) % (4 : ℤ)) =
          (((0 * am0 + 3 * am1) % 4 : ℕ) : ℤ) := by
        have heq_m : (m 0 + (2 : ℤ) * m 2 + (3 : ℤ) * m 3) = ((0 : ℤ) * (am0 : ℤ) +
            (3 : ℤ) * (am1 : ℤ)) + (4 : ℤ) * ((-86 : ℤ) * m 0 + (-117 : ℤ) * m 1 +
            (-148 : ℤ) * m 2 + (-3 : ℤ) * m 3 + (150 : ℤ) * (((115 : ℤ) * m 0 + (156 : ℤ) * m 1 +
            (198 : ℤ) * m 2 + (5 : ℤ) * m 3) / (200 : ℤ))) := by linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      have hmod_l1 : (((19 : ℤ) * m 1 + (2 : ℤ) * m 2 + (15 : ℤ) * m 3) % (20 : ℤ)) =
          (((15 * am0 + 9 * am1) % 20 : ℕ) : ℤ) := by
        have heq_m : ((19 : ℤ) * m 1 + (2 : ℤ) * m 2 + (15 : ℤ) * m 3) =
            ((15 : ℤ) * (am0 : ℤ) + (9 : ℤ) * (am1 : ℤ)) + (20 : ℤ) * ((-57 : ℤ) * m 0 +
            (-73 : ℤ) * m 1 + (-89 : ℤ) * m 2 + (-3 : ℤ) * m 3 + (6 : ℤ) * (((7 : ℤ) * m 0 +
            (5 : ℤ) * m 1 + (2 : ℤ) * m 3) / (8 : ℤ)) + (90 : ℤ) * (((115 : ℤ) * m 0 +
            (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) / (200 : ℤ))) := by
              linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hu1, hmod_l0, hmod_l1]
      exact htonat2 _ _ _
    rw [← hpeq]; exact hbit_p
  have hpr_11 : Nat.testBit 0x70882994285f9c529 ((((m 0 + m 3) % (2 : ℤ)) * (36 : ℤ) +
      (((29 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + (28 : ℤ) * m 3) % (36 : ℤ))).toNat) =
      true := by
    let projFn (c : Nat) : Nat := let a0 := c / 36; let a1 := c % 36; ((1 * a0 +
        1 * a1) % 2) * 36 + ((27 * a0 + 28 * a1) % 36)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 144) || !(Nat.testBit 0x80801c114404c18710b82008c810c0107 c) || Nat.testBit
        0x70882994285f9c529 (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 8 0 = true := by
      decide +kernel
    let cm := ((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 +
        (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ))).toNat
    let am0 : ℕ := (((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ)).toNat
    rcases hdiv_lt ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) 4
        (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) = (4 : ℤ) * (((3 : ℤ) * m 0 +
        (2 : ℤ) * m 1 + m 2) / (4 : ℤ)) + (am0 : ℤ) := ham0_eq
    let am1 : ℕ := (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ)).toNat
    rcases hdiv_lt ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) 36
        (by decide) with ⟨ham1_lt, ham1_z, ham1_eq⟩
    push_cast at ham1_z
    have ham1_eq' : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) =
        (36 : ℤ) * (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) / (36 : ℤ)) +
        (am1 : ℤ) := ham1_eq
    have hcm_def : cm = am0 * 36 + am1 := by
      simp only [cm]; rw [← ham0_z, ← ham1_z]; exact (htonat2 am0 am1 36).symm
    rcases hcode2_lem am0 am1 4 36 ham0_lt ham1_lt with ⟨hcm_lt', hu0', hu1'⟩
    have hcm_lt : cm < 144 := by rw [hcm_def]; exact hcm_lt'
    have hu0 : cm / 36 = am0 := by rw [hcm_def]; exact hu0'
    have hu1 : cm % 36 = am1 := by rw [hcm_def]; exact hu1'
    have h1 := hpow_lem chkOne 8 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0x70882994285f9c529 (projFn cm) = true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_71] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((m 0 + m 3) % (2 : ℤ)) * (36 : ℤ) + (((29 : ℤ) * m 0 +
        (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + (28 : ℤ) * m 3) % (36 : ℤ))).toNat := by
      have hmod_l0 : ((m 0 + m 3) % (2 : ℤ)) = (((1 * am0 + 1 * am1) % 2 : ℕ) : ℤ) := by
        have heq_m : (m 0 + m 3) = ((1 : ℤ) * (am0 : ℤ) + (1 : ℤ) * (am1 : ℤ)) +
            (2 : ℤ) * ((-2 : ℤ) * m 0 + (-8 : ℤ) * m 1 + (-17 : ℤ) * m 2 +
            (2 : ℤ) * (((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) / (4 : ℤ)) +
            (18 : ℤ) * (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) / (36 : ℤ))) := by
              linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      have hmod_l1 : (((29 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 +
          (28 : ℤ) * m 3) % (36 : ℤ)) = (((27 * am0 + 28 * am1) % 36 : ℕ) : ℤ) := by
        have heq_m : ((29 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + (28 : ℤ) * m 3) =
            ((27 : ℤ) * (am0 : ℤ) + (28 : ℤ) * (am1 : ℤ)) + (36 : ℤ) * ((-3 : ℤ) * m 0 +
            (-12 : ℤ) * m 1 + (-26 : ℤ) * m 2 + (3 : ℤ) * (((3 : ℤ) * m 0 + (2 : ℤ) * m 1 +
            m 2) / (4 : ℤ)) + (28 : ℤ) * (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 +
            m 3) / (36 : ℤ))) := by linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hu1, hmod_l0, hmod_l1]
      exact htonat2 _ _ _
    rw [← hpeq]; exact hbit_p
  have hpr_33 : Nat.testBit 0xfff7fdfbf7bdfff ((((57 : ℤ) * m 0 + (2 : ℤ) * m 1 + (25 : ℤ) * m 2 +
      (10 : ℤ) * m 3) % (60 : ℤ)).toNat) = true := by
    let projFn (c : Nat) : Nat := let a0 := c; ((19 * a0) % 60)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 300) || !(Nat.testBit
        0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 c) ||
        Nat.testBit 0xfff7fdfbf7bdfff (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 9 0 = true := by
      decide +kernel
    let cm := (((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
        (10 : ℤ) * m 3) % (300 : ℤ)).toNat
    let am0 : ℕ := (((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
        (10 : ℤ) * m 3) % (300 : ℤ)).toNat
    rcases hdiv_lt ((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) 300
        (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : ((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) =
        (300 : ℤ) * (((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
        (10 : ℤ) * m 3) / (300 : ℤ)) + (am0 : ℤ) := ham0_eq
    have hu0 : cm = am0 := rfl
    have hcm_lt : cm < 300 := ham0_lt
    have h1 := hpow_lem chkOne 9 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0xfff7fdfbf7bdfff (projFn cm) = true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_193] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((57 : ℤ) * m 0 + (2 : ℤ) * m 1 + (25 : ℤ) * m 2 +
        (10 : ℤ) * m 3) % (60 : ℤ)).toNat := by
      have hmod_l0 : (((57 : ℤ) * m 0 + (2 : ℤ) * m 1 + (25 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (60 : ℤ)) = (((19 * am0) % 60 : ℕ) : ℤ) := by
        have heq_m : ((57 : ℤ) * m 0 + (2 : ℤ) * m 1 + (25 : ℤ) * m 2 + (10 : ℤ) * m 3) =
            ((19 : ℤ) * (am0 : ℤ)) + (60 : ℤ) * ((-88 : ℤ) * m 1 + (-93 : ℤ) * m 2 +
            (-3 : ℤ) * m 3 + (95 : ℤ) * (((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
            (10 : ℤ) * m 3) / (300 : ℤ))) := by linarith only [ham0_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hmod_l0]
      exact (Int.toNat_natCast _).symm
    rw [← hpeq]; exact hbit_p
  have hpr_5 : Nat.testBit 0x790fb6d5f ((((m 0 + m 2) % (2 : ℤ)) * (18 : ℤ) + (((2 : ℤ) * m 0 +
      (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (18 : ℤ))).toNat) = true := by
    let projFn (c : Nat) : Nat := let a0 := c / 36; let a1 := c % 36; ((1 * a0 +
        0 * a1) % 2) * 18 + ((0 * a0 + 1 * a1) % 18)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 144) || !(Nat.testBit 0x80801c114404c18710b82008c810c0107 c) || Nat.testBit
        0x790fb6d5f (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 8 0 = true := by
      decide +kernel
    let cm := ((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 +
        (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ))).toNat
    let am0 : ℕ := (((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ)).toNat
    rcases hdiv_lt ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) 4
        (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) = (4 : ℤ) * (((3 : ℤ) * m 0 +
        (2 : ℤ) * m 1 + m 2) / (4 : ℤ)) + (am0 : ℤ) := ham0_eq
    let am1 : ℕ := (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ)).toNat
    rcases hdiv_lt ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) 36
        (by decide) with ⟨ham1_lt, ham1_z, ham1_eq⟩
    push_cast at ham1_z
    have ham1_eq' : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) =
        (36 : ℤ) * (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) / (36 : ℤ)) +
        (am1 : ℤ) := ham1_eq
    have hcm_def : cm = am0 * 36 + am1 := by
      simp only [cm]; rw [← ham0_z, ← ham1_z]; exact (htonat2 am0 am1 36).symm
    rcases hcode2_lem am0 am1 4 36 ham0_lt ham1_lt with ⟨hcm_lt', hu0', hu1'⟩
    have hcm_lt : cm < 144 := by rw [hcm_def]; exact hcm_lt'
    have hu0 : cm / 36 = am0 := by rw [hcm_def]; exact hu0'
    have hu1 : cm % 36 = am1 := by rw [hcm_def]; exact hu1'
    have h1 := hpow_lem chkOne 8 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0x790fb6d5f (projFn cm) = true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_71] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((m 0 + m 2) % (2 : ℤ)) * (18 : ℤ) + (((2 : ℤ) * m 0 +
        (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (18 : ℤ))).toNat := by
      have hmod_l0 : ((m 0 + m 2) % (2 : ℤ)) = (((1 * am0 + 0 * am1) % 2 : ℕ) : ℤ) := by
        have heq_m : (m 0 + m 2) = ((1 : ℤ) * (am0 : ℤ) + (0 : ℤ) * (am1 : ℤ)) +
            (2 : ℤ) * ((-1 : ℤ) * m 0 + (-1 : ℤ) * m 1 + (2 : ℤ) * (((3 : ℤ) * m 0 +
            (2 : ℤ) * m 1 + m 2) / (4 : ℤ))) := by linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      have hmod_l1 : (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (18 : ℤ)) =
          (((0 * am0 + 1 * am1) % 18 : ℕ) : ℤ) := by
        have heq_m : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) =
            ((0 : ℤ) * (am0 : ℤ) + (1 : ℤ) * (am1 : ℤ)) + (18 : ℤ) * ((-1 : ℤ) * m 2 +
            (2 : ℤ) * (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) / (36 : ℤ))) := by
              linarith only [ham0_eq', ham1_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hu1, hmod_l0, hmod_l1]
      exact htonat2 _ _ _
    rw [← hpeq]; exact hbit_p
  have hpr_0 : Nat.testBit 0x5368f6 ((((((m 0 + m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 +
      m 2) % (2 : ℤ))) * (6 : ℤ) + (((2 : ℤ) * m 0 + (5 : ℤ) * m 1 + m 3) % (6 : ℤ)))).toNat) =
      true := by
    let projFn (c : Nat) : Nat := let a0 := c / 360; let a1 := (c / 180) % 2; let a2 :=
        c % 180; (((0 * a0 + 0 * a1 + 1 * a2) % 2) * 2 + ((1 * a0 + 0 * a1 + 1 * a2) % 2)) * 6 +
        ((3 * a0 + 3 * a1 + 1 * a2) % 6)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 720) || !(Nat.testBit
        0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 c) || Nat.testBit 0x5368f6 (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 10 0 = true := by
      decide +kernel
    let cm := (((((m 1 + m 2) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 1 + m 2 +
        m 3) % (2 : ℤ))) * (180 : ℤ) + (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
        (136 : ℤ) * m 3) % (180 : ℤ)))).toNat
    let am0 : ℕ := ((m 1 + m 2) % (2 : ℤ)).toNat
    rcases hdiv_lt (m 1 + m 2) 2 (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : (m 1 + m 2) = (2 : ℤ) * ((m 1 + m 2) / (2 : ℤ)) + (am0 : ℤ) := ham0_eq
    let am1 : ℕ := ((m 0 + m 1 + m 2 + m 3) % (2 : ℤ)).toNat
    rcases hdiv_lt (m 0 + m 1 + m 2 + m 3) 2 (by decide) with ⟨ham1_lt, ham1_z, ham1_eq⟩
    push_cast at ham1_z
    have ham1_eq' : (m 0 + m 1 + m 2 + m 3) = (2 : ℤ) * ((m 0 + m 1 + m 2 + m 3) / (2 : ℤ)) +
        (am1 : ℤ) := ham1_eq
    let am2 : ℕ := (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
        (136 : ℤ) * m 3) % (180 : ℤ)).toNat
    rcases hdiv_lt ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) 180
        (by decide) with ⟨ham2_lt, ham2_z, ham2_eq⟩
    push_cast at ham2_z
    have ham2_eq' : ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) =
        (180 : ℤ) * (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
        (136 : ℤ) * m 3) / (180 : ℤ)) + (am2 : ℤ) := ham2_eq
    have hcm_def : cm = (am0 * 2 + am1) * 180 + am2 := by
      simp only [cm]; rw [← ham0_z, ← ham1_z, ← ham2_z]; exact (htonat3 am0 am1 am2 2 180).symm
    rcases hcode3_lem am0 am1 am2 2 2 180 ham0_lt ham1_lt ham2_lt with ⟨hcm_lt', hu0', hu1', hu2'⟩
    have hcm_lt : cm < 720 := by rw [hcm_def]; exact hcm_lt'
    have hu0 : cm / 360 = am0 := by rw [hcm_def]; exact hu0'
    have hu1 : (cm / 180) % 2 = am1 := by rw [hcm_def]; exact hu1'
    have hu2 : cm % 180 = am2 := by rw [hcm_def]; exact hu2'
    have h1 := hpow_lem chkOne 10 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0x5368f6 (projFn cm) = true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_23] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((((m 0 + m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 +
        m 2) % (2 : ℤ))) * (6 : ℤ) + (((2 : ℤ) * m 0 + (5 : ℤ) * m 1 + m 3) % (6 : ℤ)))).toNat := by
      have hmod_l0 : ((m 0 + m 1) % (2 : ℤ)) = (((0 * am0 + 0 * am1 + 1 * am2) % 2 : ℕ) : ℤ) := by
        have heq_m : (m 0 + m 1) = ((0 : ℤ) * (am0 : ℤ) + (0 : ℤ) * (am1 : ℤ) +
            (1 : ℤ) * (am2 : ℤ)) + (2 : ℤ) * ((-62 : ℤ) * m 0 + (-20 : ℤ) * m 1 + (-60 : ℤ) * m 2 +
            (-68 : ℤ) * m 3 + (90 : ℤ) * (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
            (136 : ℤ) * m 3) / (180 : ℤ))) := by linarith only [ham0_eq', ham1_eq', ham2_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      have hmod_l1 : ((m 0 + m 2) % (2 : ℤ)) = (((1 * am0 + 0 * am1 + 1 * am2) % 2 : ℕ) : ℤ) := by
        have heq_m : (m 0 + m 2) = ((1 : ℤ) * (am0 : ℤ) + (0 : ℤ) * (am1 : ℤ) +
            (1 : ℤ) * (am2 : ℤ)) + (2 : ℤ) * ((-62 : ℤ) * m 0 + (-21 : ℤ) * m 1 + (-60 : ℤ) * m 2 +
            (-68 : ℤ) * m 3 + (1 : ℤ) * ((m 1 + m 2) / (2 : ℤ)) + (90 : ℤ) * (((125 : ℤ) * m 0 +
            (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) / (180 : ℤ))) := by
              linarith only [ham0_eq', ham1_eq', ham2_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      have hmod_l2 : (((2 : ℤ) * m 0 + (5 : ℤ) * m 1 + m 3) % (6 : ℤ)) =
          (((3 * am0 + 3 * am1 + 1 * am2) % 6 : ℕ) : ℤ) := by
        have heq_m : ((2 : ℤ) * m 0 + (5 : ℤ) * m 1 + m 3) = ((3 : ℤ) * (am0 : ℤ) +
            (3 : ℤ) * (am1 : ℤ) + (1 : ℤ) * (am2 : ℤ)) + (6 : ℤ) * ((-21 : ℤ) * m 0 +
            (-7 : ℤ) * m 1 + (-21 : ℤ) * m 2 + (-23 : ℤ) * m 3 + (1 : ℤ) * ((m 1 +
            m 2) / (2 : ℤ)) + (1 : ℤ) * ((m 0 + m 1 + m 2 + m 3) / (2 : ℤ)) +
            (30 : ℤ) * (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
            (136 : ℤ) * m 3) / (180 : ℤ))) := by linarith only [ham0_eq', ham1_eq', ham2_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hu1, hu2, hmod_l0, hmod_l1, hmod_l2]
      exact htonat3 _ _ _ _ _
    rw [← hpeq]; exact hbit_p
  have hpr_4 : Nat.testBit 0x3e ((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + (4 : ℤ) * m 2 +
      (4 : ℤ) * m 3) % (6 : ℤ)).toNat) = true := by
    let projFn (c : Nat) : Nat := let a0 := c; ((1 * a0) % 6)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 18) || !(Nat.testBit 0x12f34 c) || Nat.testBit 0x3e (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 5 0 = true := by
      decide +kernel
    let cm := (((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) % (18 : ℤ)).toNat
    let am0 : ℕ := (((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
        (10 : ℤ) * m 3) % (18 : ℤ)).toNat
    rcases hdiv_lt ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) 18
        (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) =
        (18 : ℤ) * (((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) / (18 : ℤ)) +
        (am0 : ℤ) := ham0_eq
    have hu0 : cm = am0 := rfl
    have hcm_lt : cm < 18 := ham0_lt
    have h1 := hpow_lem chkOne 5 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0x3e (projFn cm) = true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_17] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = (((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + (4 : ℤ) * m 2 +
        (4 : ℤ) * m 3) % (6 : ℤ)).toNat := by
      have hmod_l0 : (((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + (4 : ℤ) * m 2 + (4 : ℤ) * m 3) % (6 : ℤ)) =
          (((1 * am0) % 6 : ℕ) : ℤ) := by
        have heq_m : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + (4 : ℤ) * m 2 + (4 : ℤ) * m 3) =
            ((1 : ℤ) * (am0 : ℤ)) + (6 : ℤ) * ((-1 : ℤ) * m 0 + (-1 : ℤ) * m 2 + (-1 : ℤ) * m 3 +
            (3 : ℤ) * (((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
            (10 : ℤ) * m 3) / (18 : ℤ))) := by linarith only [ham0_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hmod_l0]
      exact (Int.toNat_natCast _).symm
    rw [← hpeq]; exact hbit_p
  have hpr_2 : Nat.testBit 0x6 (((m 0 + m 1 + (2 : ℤ) * m 2 + m 3) % (3 : ℤ)).toNat) = true := by
    let projFn (c : Nat) : Nat := let a0 := c; ((1 * a0) % 3)
    let chkOne (c : Nat) : Bool :=
        !(Nat.blt c 9) || !(Nat.testBit 0x132 c) || Nat.testBit 0x6 (projFn c)
    have hall_ok : Nat.rec chkOne (fun _ ih j => ih (2 * j) && ih (2 * j + 1)) 4 0 = true := by
      decide +kernel
    let cm := ((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat
    let am0 : ℕ := ((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat
    rcases hdiv_lt (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) 9
        (by decide) with ⟨ham0_lt, ham0_z, ham0_eq⟩
    push_cast at ham0_z
    have ham0_eq' : (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) =
        (9 : ℤ) * ((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) / (9 : ℤ)) + (am0 : ℤ) := ham0_eq
    have hu0 : cm = am0 := rfl
    have hcm_lt : cm < 9 := ham0_lt
    have h1 := hpow_lem chkOne 4 0 hall_ok cm (Nat.zero_le _) (lt_of_lt_of_le hcm_lt (by decide))
    simp only [chkOne, Nat.blt_eq.mpr hcm_lt, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
    have hbit_p : Nat.testBit 0x6 (projFn cm) = true := by
      rcases h1 with hf | ht
      · dsimp only [cm] at hf; rw [hp_3] at hf; cases hf
      · exact ht
    have hpeq : projFn cm = ((m 0 + m 1 + (2 : ℤ) * m 2 + m 3) % (3 : ℤ)).toNat := by
      have hmod_l0 : ((m 0 + m 1 + (2 : ℤ) * m 2 + m 3) % (3 : ℤ)) = (((1 * am0) % 3 : ℕ) : ℤ) := by
        have heq_m : (m 0 + m 1 + (2 : ℤ) * m 2 + m 3) = ((1 : ℤ) * (am0 : ℤ)) +
            (3 : ℤ) * ((-1 : ℤ) * m 1 + (-2 : ℤ) * m 2 + (3 : ℤ) * ((m 0 + (4 : ℤ) * m 1 +
            (8 : ℤ) * m 2 + m 3) / (9 : ℤ))) := by linarith only [ham0_eq']
        rw [heq_m, Int.add_mul_emod_self_left]; push_cast; rfl
      dsimp only [projFn]; rw [hu0, hmod_l0]
      exact (Int.toNat_natCast _).symm
    rw [← hpeq]; exact hbit_p
  exact ⟨hpr_51, hpr_21, hpr_35, hpr_19, hpr_36, hpr_11, hpr_33, hpr_5, hpr_0, hpr_4, hpr_2⟩

end SingmastersConjecture
