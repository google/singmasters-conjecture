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
# Mordell–Weil Sieve Stage 2A S14B5 (Pillar 6)

Proves `sieve45_stage2a_s14_b5` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S14B5`). -/
theorem sieve45_stage2a_s14_b5 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (109626652134838238400 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 +
      (16 : ℤ) * u 2 + (17 : ℤ) * u 3) % (23 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (6 : ℤ) * u 2 +
      (10 : ℤ) * u 3) % (23 : ℤ)).toNat) = true) :=
  by
  have hblk_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (14 : ℤ) * u 1 + (16 : ℤ) * u 2 + (17 : ℤ) * u 3) % (23 : ℤ)).toNat) =
      true) ∧ (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (6 : ℤ) * u 2 +
      (10 : ℤ) * u 3) % (23 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hl_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ),
          (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
          (14 : ℤ) * u 1 + (16 : ℤ) * u 2 + (17 : ℤ) * u 3) % (23 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 4993 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 4993) ≠ 0 := by decide
        have h2 : (2 : ZMod 4993) ≠ 0 := by decide
        have : Fact (Nat.Prime 4993) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 4993) ≠ 0) := ⟨h5⟩
        rcases hArith 4993 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 4993 hp h2
        rcases hComb.2.2.2.2.2.1 4993 109626652134838238400 1817 1 1072 16 293 0 ((2890, 821, 796,
            608))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((1072 : ℕ) : ℤ) * u 1 + ((16 : ℕ) : ℤ) * u 2 +
            ((293 : ℕ) : ℤ) * u 3) % (23 : ℤ)) =
            (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (16 : ℤ) * u 2 + (17 : ℤ) * u 3) % (23 : ℤ)) := by
          rw [show (((1 : ℕ) : ℤ) * u 0 + ((1072 : ℕ) : ℤ) * u 1 + ((16 : ℕ) : ℤ) * u 2 +
              ((293 : ℕ) : ℤ) * u 3) =
            ((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (16 : ℤ) * u 2 + (17 : ℤ) * u 3) +
              (23 : ℤ) * ((0 : ℤ) * u 0 + (46 : ℤ) * u 1 + (0 : ℤ) * u 2 + (12 : ℤ) * u 3) from by
              push_cast; ring, Int.add_mul_emod_self_left]
        have hmu' : m - v = ((109626652134838238400 : ℕ) : ℤ) • u := by
          ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
        intro a hva
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
        rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4993 2996 109626652134838238400 23 1817 1 1072 16 293 ((2890,
            821, 796, 608)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 4037 2904 2526 1851),
              Sum.inl ([(0, 0xf3d0fed059012110aad1054105006f80f0609510c1c0eac04f00a3d12251083), (0,
                0x5c70db5004102c505d00bc20f000c1e06cf02b2020902c100a0024b0ea50121), (0,
                0x13a0d8d07740f060e52041e04900aa3064704380900117b028b11a902f70e63), (0,
                0xf831261059e0c52036003140ce309cd10a4039e00ee0c1606120c1507d10ff9), (0,
                0xc2b0bf6121a0f370bf202eb0ced0f8703250601130400a909ea0cfe0d48136b), (0,
                0x920a11019e024c0fbf136e12511099097a0b220031124000fe0683133412c6), (0,
                0x8ce0198115812a304a5064e0ca104641226090107910e8c0a6307d10acf05e9), (0,
                0x40803c00c050066110204f908cf10bf01bd129d113103670b6505880b090bbb), (2,
                0x259001a0f580899), (3, 0x117a1279)], (2089, 4321, 2489, 1264)),
              Sum.inr (false, s45Deg1 2090 1340),
              Sum.inr (false, s45Deg2 187 4814 3907 3029),
              Sum.inl ([(0, 0xf68095f049710ea115805c70e07128c069c06ba0569129d12270efe07960b70), (0,
                0xede0e760d0b11fc0044011b06cf08410b280f38014b01e901620c3401b307e2), (0,
                0x71206b00d52068208b10d880e960dc30026051200b402ca11cd098a0785129b), (0,
                0xb0a027205370feb08f2019e062a123e0a4c12ab0faa0a760c8e01710f0f0eff), (0,
                0xd8c123d0ab9075112bd129e10901088136a125d0da608970b4404ae035c0c6f), (0,
                0x127d0f610e4d04ef01a304f40acc08640c52056f0ae608470d4009d00b2c0463), (0,
                0x12ee015701e80e1a008f0953106d10a107a60776126903d001530f690b7102e1), (0,
                0xd8211880a190e52127a0103010e03e206e50e720272040c12e6067c017c0023), (0,
                0x81103c3012a10af0f790962121806950d1f077e02e911b40d4c114703ac098e), (0,
                0x3ed0ae2032402bf08b00da90af5134405a701a607fc0a750bc30a820c300d7d), (0,
                0x6a70c9412940e780b420ac6066509b409ae0c5e098904b6113600e80d260dfc), (0,
                0xcd5089701570c4112940d3211830e910a9001400456012a0f7304e911970f0c), (0,
                0xe33048f0e6b0ec204a20a730b490049052307f008ff0bcb0fa30676120a11bf), (0,
                0x9c1038f00c7057c0fe40e6900f407000d21122e0a110f170839084f01100629), (0,
                0xb5b0c170c11064e07480f010a3902f50d7004200cc50ff4002b0e6004f90f94), (0,
                0xe30fc7130911eb118305ba0bce04de0f97117102fa0eb50c8c03f10b611255)], (1830, 1613,
                1245, 521)),
              Sum.inl ([(0, 0x10620a6a0842116e0b62024806ec085311a0023d11bb0e2d05b310ec0ebb07eb),
                (0, 0x11a50a6e031c12190f580b61111a05820c8e125e0f140196008c129f0dfc0f4b), (0,
                0x10630fb103c00ad20aa1112400c70fb7005a10df0771048012110676115e0362), (0,
                0x1341019d05cc03fb11630155129c00f404a609e8044a022813110cf90fca128d), (0,
                0x80b025a0aa00b050ac208a50897033b016e04540d3204d10fde113703380d10), (0,
                0x42a0ba90945077704110cd40719074e0daa0b05005f03dc0514120710380dd8), (0,
                0xe0f100b12c3135209b6077c04f112a010eb029000780b160b0503bb00ab04f5), (2,
                0x1a07a402a400f4), (4, 852)], (2429, 4089, 1407, 1952)),
              Sum.inr (false, s45Deg1 4779 2023),
              Sum.inr (false, s45Deg2 3903 975 4036 28),
              Sum.inl ([(0, 0x6d107290bd7009110090ff80d3502da101a12b01211099f0b920ef00bd40c31), (0,
                0x5b0065d0ffb12f106220b0c0cac0bb30955115e05e80528071108ea126e0858), (0,
                0xb4e033211c5088b11310f5b09a5087e0cb5114807390b1b03e704e5049905c8), (0,
                0x36911f207970a5e0f670abb0c5607690f680cbe04a50c07007900320eab0739), (0,
                0xc3506fd0104099509810232019d0eb302b5006c036d0f6e0b09133a07d80c7e), (0,
                0x5480fc212040a8512ad12bc04c907f305d00555017200ca06d80b07020f012c), (0,
                0xfb7025609d20ca805950c670d3d0aec086911ac0d0111e503190e7c11730633), (0,
                0xfd310a208b10c1f076e016003b40aec0ca4061a011402c80ca5131b111b09f7), (0,
                0x42b008e06f7007a04a80edd09550e6603090d22003503040f5208c50b1b12eb), (0,
                0x129601fb05f60cfd0f1f09d006dc00bb03ef081904f60a46026a1269065f00d4), (0,
                0xbec04c40e6012840331014f06e400f010bd0b010d7e0490109e0bef0898135a), (0,
                0x1890ffc0bc71296112d049b00f40137021a098c0c170b55046f0ade04e40fc3), (0,
                0x13700da7059012a50ea0130309b912f20d910d9b08b70a3902df074f03c101ff), (0,
                0x1590c0d0cb60e8e12ba0f390ccb0390114b0f1b07a1088402c011b50be21279), (0,
                0x293104b0b510a4f12db12210e430bc60ad9025307fe0e5d082911fe05a10590), (0,
                0x360fda0a0b10380e2400c60ccc0bb0082601020c0102c00c76003c0f690567)], (2531, 2015,
                3441, 2892)),
              Sum.inl ([(0, 0x102d0c9b0e4f0a1e12c801b7046302240c9d0849001a003300ec02050fbb06f8),
                (0, 0x35613090bdd026b076500170fde0be20226016c106a00c8100f0c9c11d10c86), (0,
                0x42a0fe6039d0e0200f901280d570377037d112c0a370875064d0cb00bfe12fe), (0,
                0x11b303cb02c7104607bd0b8e0cf905300f07124513210d3b0a3907fe06950b7e), (0,
                0x10b5006512981379130e046812a20b0a09e9112008250be1019303490bf810aa), (0,
                0xb9a04b80fbb117007fd0fe507cf0c1601530d0f05fc072c1088110905630f56), (0,
                0x104b013f0ca50ffb12c40fcc132a066700e702a807420e12136609bc08a40ee8), (0,
                0xf4c0f080678081d0fd307e4084f097500be08eb08ff0d6608ac0e5b06d81194), (0,
                0x10070d1f09e9022c08a1041807980c10072f0b2d01ec0b5901880d810d6b12e7), (0,
                0x11a512290e8601ae038a114d0c7c0abb0e17122f0edb016501620c1e082c0c9c), (0,
                0x123001d1122510a0050e137103ca0d21003903e9135c008b000710ab07810a48), (0,
                0x963106002dd12de02d602a508c5123e06640d380d3600fa051e09230b050a9e), (0,
                0xd8e09fe003006d4109809ab04d60f4101ea11110a5e07b4004901e20999045b), (0,
                0xebd02f10979080f02bd11e4021108ce070007cf0cf0123908740765112e0646), (0,
                0x125e003e0a8009070800026c0863015d0a980b720d0803ff03d803be0f41010d), (0,
                0xa480ebd02030ec107a411d70b3007bd04880a2b07d50aff0e9e085013631202)], (1042, 2866,
                4980, 4166)),
              Sum.inl ([(0, 0x193012705a6068512f10710018e074510550691133700df012a094c02c90233), (0,
                0xe7a0cc00bfb01a405b4015b008905fe07fa0d3100b813690bb210f90c780c7c), (0,
                0x12dd09c00012044409bb00200f550049111d09f5049309d505fe00f405d911df), (0,
                0x93f1095067804b603d601840003119f113412ef01d607ed0bd8096403c80921), (0,
                0x421003080d0984125309e90024027410c401be063600430b0a095f015e0a87), (0,
                0x99601741033012000660fd50acd0ed709ca00d20178138010ca0a5a06fe082e), (0,
                0x4c211c611190c5b0d9b114c11840ec20f700d260c9c1082126706de0471032a), (0,
                0xf2b08000c8200e4007d0e93036202340e240a7c077b0513076e08fd09530015), (0,
                0x608108002b4018513000901015e04990fab06a1123d1302121c0cbc01d91165), (0,
                0xc9d0bd809cd10b101920d2c0d3c0c18060a0a6b0526051c114e0f51018910fd), (0,
                0x9210fbc0f0301fe0c100f301175041c0173036e13170275079e08f205d60a51), (0,
                0xe9a0f5404670e53118f0c830b32043904cc0d65072e051f0cd90dfa0a330449), (0,
                0x7b40e070040034b0fc412f812d90f3713260fb11208110b0a910d04075b0315), (0,
                0xeef0072111f021209bc0e910b210883002b08680afa08570dae0d3c0bbc0df5), (0,
                0x9a308950f720e2907d205760ea710f70c190ade043f0fb20bad078208e70744), (0,
                0x133b10760c730c69022b112301540c0e020a0899047e103206ca02c601c7064f)], (4464, 1717,
                4911, 464)),
              Sum.inl ([(0, 0x110c0ee60ff7090f080a0b7302210092108c0f9110a006c0053f01c6123b1285),
                (0, 0x100809b5118c0eba0dc80e640df20ee40894052d0bcc12e111b6007a00091116), (0,
                0x3dc0bc209ab135f0a1f0d201089110512d10a0212d507870061080b045f109d), (0,
                0x11c10fd30935049b07e8109a02320f6b0d3b07da0e1e034d12db014311d507aa), (0,
                0x127107020f130b6e09190c0a05ae0daf02eb0dca0f3712c212960f5510dd014d), (0,
                0x12002540c0e10a8137a101e0110125003e003a112710ab90a6a08c507f00d7d), (0,
                0xfac06920dfc03080fe408030afa08f203580e520e1a045602f0079701331110), (0,
                0x16e076c0e8a0e1505a1057e125400ce0ddb115f0ef00d8110d304f0047a06cd), (0,
                0x1920b4707630941108300b107680bad0b85044d0a6e0d9e0024019d024c07a4), (0,
                0x8770880016f0ab8004011f7118806e40764028911e105130f50136f0fb900aa), (0,
                0x12e05fb013706200c7d01f60cf0044404960a4807b80146001e02d706550810), (0,
                0x2c703bd076200750eca0f940a7a02790111084b125c067a0c3303690de109ab), (0,
                0x3e005fc04fb0c6a0cc909fe09a4128c11b90ff80920100808010cd70569052d), (0,
                0x4ce137800680c4504c70798021509a20ea811f9108f07a90a95080a044809b2), (0,
                0xb520f990e17036610a40d4103fa12880ddf04d50e090a410c310242007d0df5), (0,
                0x11406fe0d9d0d5203d904de135c10260d08128f02eb0f3f12950be600970036)], (4184, 156,
                2374, 4991)),
              Sum.inl ([(0, 0x5530a4300ca0abe038203bd11f7124203d410040019060004810daf01a10851), (0,
                0x5870e3e117e0c6d061105b40f84116d071e0c8a02150cf21219118e00470b5a), (0,
                0x5aa13360e230bff0f9d08fc001604e60afe01b7096505ee0ef905cf092a09be), (0,
                0x111b04a900450be504a107470ce80e4209f50f0f103707d2051c0a1006480cee), (0,
                0xcd40d18042e0cce0d0505050fba07ef0273068509ab09b206a90fb5071705ef), (0,
                0x216130e0918038f01fe08510f9c137206240800120b095011ba129b051e0dfe), (0,
                0x47e09af11ca0b1410b5099708fd0dd40ca4107013090e54018e07d3070c0c37), (0,
                0x12ca048108560ebb08e50fc201c501fa11520d4810f110b70e4811ee0ea50e30), (0,
                0x6b3110812d10fef0962012502020f1e124008550e0012fa0054089c0df90925), (0,
                0x2ab036b047e05c408d0058b0c150d2f0fbf131f06cd03cd12da015c09be0c10), (0,
                0x150070b01bb13370de10d3c08b006f20ff20de709010d4e02df0d1f03d20388), (0,
                0x35004df0bcb053d036810651228135c073d0721121f06b801f002860836042e), (0,
                0x4620403108f05e005e606ea0a26130807b80d50087f059b0347076205390fc2), (0,
                0x199070b034c1118036b11371205046b05460230135d0e9606c90c0708c60f03), (0,
                0xa2200f00e2808e706960745129e018e04f500b307a102aa0b770c81085d071e), (0,
                0x330057e095c088c013905db057d008409c50f2000f113660039067a05660a62)], (976, 3149,
                3337, 4581)),
              Sum.inl ([(0, 0xc9b13650db103cc0ce9072212c009770a06119c12ad0e230afe00b9109209cb), (1,
                0xc55075e023c01a00f770a7f11b2089e)], (608, 1421, 3451, 2448))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      have hl_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (6 : ℤ) * u 2 +
          (10 : ℤ) * u 3) % (23 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 479 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 479) ≠ 0 := by decide
        have h2 : (2 : ZMod 479) ≠ 0 := by decide
        have : Fact (Nat.Prime 479) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 479) ≠ 0) := ⟨h5⟩
        rcases hArith 479 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 479 hp h2
        rcases hComb.2.2.2.2.2.1 479 109626652134838238400 23 0 1 6 10 1 ((275, 273, 211, 273))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((0 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((6 : ℕ) : ℤ) * u 2 +
            ((10 : ℕ) : ℤ) * u 3) % (23 : ℤ)) =
            (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (6 : ℤ) * u 2 + (10 : ℤ) * u 3) % (23 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((109626652134838238400 : ℕ) : ℤ) • u := by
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
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 477 5)
            ([Sum.inr (false, s45Deg2 470 178 158 321),
              Sum.inl ([(4, 173)], (334, 99, 118, 7)),
              Sum.inr (false, s45Deg2 6 456 282 68),
              Sum.inr (false, s45Deg2 117 331 420 136),
              Sum.inl ([(0, 0xd501d0000f01c3013e0082012700ea009f010a0068015001d301c70092003f), (3,
                0xbd016f)], (182, 142, 183, 146))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 477 474)
            ([Sum.inr (false, s45Deg2 182 142 296 333),
              Sum.inl ([(0, 0x12d00e400a20137009901280075009b00d4010500d7019b00f90047003e0048), (3,
                0x12e0059), (4, 186)], (6, 456, 197, 411)),
              Sum.inr (false, s45Deg2 334 99 361 472),
              Sum.inr (false, s45Deg2 470 178 321 158)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 478 5)
            ([Sum.inr (false, s45Deg2 128 63 32 211),
              Sum.inl ([(0, 0x17c002301be00390122010f00f10073013300f6001000930081000d018501c9), (2,
                0xb2017800d20184), (4, 286)], (359, 243, 331, 367))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 478 474)
            ([Sum.inr (false, s45Deg2 359 243 148 112),
              Sum.inl ([(0, 0x1c200d90062003200e100d300ec0137012a00fa0109019000e6001101330194), (2,
                0x15300ed008d00f4), (4, 444)], (128, 63, 447, 268))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 287 269 172 238),
              Sum.inl ([(0, 0xc6002800d3006b01b7016c00c90073018300d9001900fe001a007f008e0067), (2,
                0xb500f200800179), (4, 247)], (101, 340, 297, 350))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 474)
            ([Sum.inr (false, s45Deg2 101 340 182 129),
              Sum.inl ([(0, 0x15a0095002b00c0019400f901730030006000480169007d0040009001b4019e), (2,
                0x9006a0176017f), (4, 96)], (287, 269, 307, 241))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 205 349 268 206),
              Sum.inl ([(0, 0x18e00e00129006700df016f01bf018600df0042009700990143006401d300a6), (2,
                0x1a601a9013b00ce), (4, 7)], (379, 444, 89, 229))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 474)
            ([Sum.inr (false, s45Deg2 379 444 390 250),
              Sum.inl ([(0, 0x141008a019900fe0043013c01a7012901ce01130149006c009000e800ce0059), (2,
                0xfe0150005901de), (4, 337)], (205, 349, 211, 273))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 474)
            ([Sum.inr (false, s45Deg2 94 99 76 77),
              Sum.inl ([(0, 0xd100f4014d01da018b00080140004b01a3009701c40021017e000601c70001), (2,
                0xca006f010f01cb), (4, 239)], (401, 281, 147, 421))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 401 281 332 58),
              Sum.inl ([(0, 0xe80049017f012900160024015301ad01b20083019d00a6016b013600f60167), (2,
                0x1610045012b0010), (4, 414)], (94, 99, 403, 402))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 189 328 320 273),
              Sum.inl ([(0, 0x6900d900b300b6014a013900fc001b017b00fb0186013400e500e5010201be), (2,
                0xb000e201180192), (4, 318)], (26, 303, 404, 319))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 479 96 109626652134838238400 23 23 0 1 6 10 ((275, 273, 211,
              273)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 113 52 84 91),
              Sum.inl ([(0, 0x15f002f00a20050013b01000006003300e300d601a6004400e701ae019401dc), (2,
                0x1f00cf004701d0), (4, 429)], (90, 282, 467, 56))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
      exact ⟨hl_0, hl_1⟩
  have hsub_0 := hblk_0.1
  have hsub_1 := hblk_0.2
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
