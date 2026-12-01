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
public import SingmastersConjecture.FourFive.Sieve.Stage1.TraceVerifier

/-!
# Stage 1 Consolidated HNF Filters
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
theorem sieve45_stage1_filters (m : Fin 4 → ℤ)
    (p0 : ModPred m [((1, 1, 0, 0), 2), ((1, 0, 1, 0), 2), ((2, 5, 0, 1), 6)] 0x5368f6)
    (p1 : ModPred m [((1, 1, 0, 0), 2), ((1, 0, 1, 0), 2), ((17, 14, 12, 1), 18)]
      0x8a20848900c1824502)
    (p2 : ModPred m [((1, 1, 2, 1), 3)] 0x6) (p3 : ModPred m [((1, 4, 8, 1), 9)] 0x132)
    (p4 : ModPred m [((3, 2, 4, 4), 6)] 0x3e)
    (p5 : ModPred m [((1, 0, 1, 0), 2), ((2, 14, 15, 1), 18)] 0x790fb6d5f)
    (p6 : ModPred m [((9, 2, 10, 10), 18)] 0x12f34) (p7 : ModPred m [((2, 1, 1, 4), 6)] 0x37)
    (p8 : ModPred m [((0, 1, 1, 0), 2), ((0, 1, 0, 1), 2), ((17, 5, 12, 28), 36)]
      0x1800000300430018400100001001060a2d00)
    (p9 : ModPred m [((9, 3, 8, 10), 12)] 0xf5e) (p10 : ModPred m [((8, 7, 1, 4), 12)] 0x9f2)
    (p11 : ModPred m [((1, 0, 0, 1), 2), ((29, 14, 15, 28), 36)] 0x70882994285f9c529)
    (p12 : ModPred m [((3, 2, 1, 0), 4), ((2, 14, 33, 1), 36)]
      0x80801c114404c18710b82008c810c0107)
    (p13 : ModPred m [((7, 23, 15, 1), 24)] 0xceffff)
    (p14 : ModPred m [((1, 0, 1, 0), 4), ((2, 1, 0, 2), 4)] 0xdffe)
    (p15 : ModPred m [((0, 1, 0, 0), 2), ((1, 0, 0, 1), 2), ((5, 1, 11, 10), 12)] 0x7fcb1afbffbf)
    (p16 : ModPred m [((0, 1, 0, 0), 2), ((4, 9, 7, 1), 12)] 0xfbfff3)
    (p17 : ModPred m [((0, 1, 1, 0), 2), ((6, 7, 11, 1), 12)] 0xeffb7f)
    (p18 : ModPred m [((4, 4, 4, 1), 9)] 0x1fb)
    (p19 : ModPred m [((0, 1, 0, 0), 2), ((1, 0, 0, 1), 2), ((11, 7, 5, 34), 36)]
      0x84cc167483b82080a872e8a3e9cb855b9a3a)
    (p20 : ModPred m [((0, 1, 0, 0), 2), ((18, 35, 35, 18), 36)] 0xe79fffbc7fdfdff76f)
    (p21 : ModPred m [((0, 0, 1, 0), 6), ((32, 7, 1, 33), 36)]
      0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff)
    (p22 : ModPred m [((0, 1, 1, 0), 3), ((35, 4, 34, 18), 36)] 0xffebbfffefefdbfbfedfbffbfff)
    (p23 : ModPred m [((0, 1, 1, 0), 2), ((19, 7, 33, 1), 36)] 0xfbfbffffffffffff77)
    (p24 : ModPred m [((0, 1, 1, 0), 2), ((1, 1, 1, 1), 2), ((125, 41, 120, 136), 180)]
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000)
    (p25 : ModPred m [((0, 1, 0, 0), 2), ((1, 1, 0, 1), 2), ((119, 169, 41, 178), 180)]
      0x20200000800080000000020c000000202000200200e0800100030010022000048400012000c000010018001000420080c10200002a8000c001600002800008100020484205100a001800080020000a8000000400030800011008)
    (p26 : ModPred m [((0, 0, 1, 0), 2), ((90, 175, 175, 18), 180)]
      0x9d009a68501802cd94050407811d6862090062241b25fc9040141aa460331602d055682d6d8040280510c526b)
    (p27 : ModPred m [((1, 0, 0, 0), 2), ((105, 94, 110, 1), 180)]
      0xf7bfff7ffffff3ffffbf7defffbffffbfffbffffffe7fffffffefffffefffffffffffffffffffffeffeffffffe)
    (p28 : ModPred m [((24, 4, 26, 1), 30)] 0x3fffffff)
    (p29 : ModPred m [((0, 1, 0, 0), 2), ((450, 775, 865, 18), 900)]
      0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125)
    (p30 : ModPred m [((57, 15, 56, 58), 60)] 0x740a4080241855c)
    (p31 : ModPred m [((3, 0, 1, 2), 4), ((54, 28, 179, 0), 180)]
      0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5)
    (p32 : ModPred m [((75, 64, 82, 18), 90)] 0x3ef6b7dfdbfadbcf6d7bf3f)
    (p33 : ModPred m [((57, 2, 25, 10), 60)] 0xfff7fdfbf7bdfff)
    (p34 : ModPred m [((1, 2, 0, 0), 3), ((11, 11, 2, 1), 15)] 0x1f7dffeff7ff)
    (p35 : ModPred m [((84, 61, 13, 1), 180)] 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff)
    (p36 : ModPred m [((1, 0, 2, 3), 4), ((0, 19, 2, 15), 20)] 0xfeffbff3fefbefffffff)
    (p37 : ModPred m [((129, 166, 87, 120), 180)] 0xfd7fffffbfffbfffff7feffefffeefffffff7fbffff7b)
    (p38 : ModPred m [((0, 1, 1, 0), 2), ((44, 23, 50, 1), 60)] 0xffffffddffffffbfffffff3fffffff)
    (p39 : ModPred m [((48, 23, 13, 1), 60)] 0xeffffffffffffff)
    (p40 : ModPred m [((1, 0, 1, 0), 4), ((20, 5, 6, 26), 28)] 0x400121800401285110604a800ec)
    (p41 : ModPred m [((0, 1, 1, 0), 2), ((164, 23, 230, 1), 420)]
      0xf0423ac019c088108386e413700f6a194ce1d870806a0934bb295b83a7d2ca81298851265302c26bc105e8742925203381cb8f111c001ccc05c25d2328ef09f202ab2555085dd4132952400b42159079181a9844523a04785f1454102001a27ea298d709232e77191f)
    (p42 : ModPred m [((129, 1246, 627, 660), 1260)]
      0xe464012baa34ae0a8d5a014283040383914f54800813a39156f9f101701502e4c0ba0994286f7d17427350d642003aa008120ca4bc720a6a0874602c45b361380fd0b6a296a02610b2138985b606f5e817843a9901a00014a9020c72be831881bc070055c20a8f98c7a246090204a293194761594919033010942247a044008501c212dbfc5138b8362b241c583891203c2254096068aee18e53922644a)
    (p43 : ModPred m [((2, 18, 14, 1), 28)] 0xff75ff7)
    (p44 : ModPred m [((0, 0, 1, 0), 6), ((164, 55, 25, 249), 252)]
      0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e)
    (p45 : ModPred m [((4, 175, 187, 1), 315)]
      0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7)
    (p46 : ModPred m [((1, 0, 0, 1), 2), ((0, 7, 1, 26), 28)] 0x7ade3f5c64efcf)
    (p47 : ModPred m [((0, 5, 0, 18), 21)] 0x1fffff)
    (p48 : ModPred m [((1, 2, 28, 15), 42)] 0x35418d5e51e)
    (p49 : ModPred m [((1, 2, 0, 0), 3), ((11, 101, 17, 1), 105)]
      0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a)
    (p50 : ModPred m [((0, 1, 1, 0), 2), ((199, 223, 141, 1), 252)]
      0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113)
    (p51 : ModPred m [((1, 0, 0, 0), 2), ((1095, 454, 110, 1), 1260)]
      0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e)
    (p52 : ModPred m [((147, 44, 226, 14), 252)]
      0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069)
    (p53 : ModPred m [((88, 91, 72, 1), 105)] 0x1fdfffbeffffffff7ffffffffff)
    (p54 : ModPred m [((265, 134, 267, 1), 630)]
      0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee)
    (p55 : ModPred m [((41, 23, 17, 119), 126)] 0x3ffffeffffffffffffffffffffffffff)
    (p56 : ModPred m [((0, 0, 1, 0), 2), ((22, 4, 34, 1), 42)] 0xf72af7acfffeefc7bf733)
    (p57 : ModPred m [((5, 30, 38, 1), 42)] 0x3ffffffffff)
    (p58 : ModPred m [((40, 3, 36, 7), 42)] 0x3ffffffffff)
    (p59 : ModPred m [((95, 105, 35, 250), 252)]
      0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff)
    (p60 : ModPred m [((2, 18, 14, 1), 56)] 0xe735ed67e759b7)
    (p61 : ModPred m [((0, 1, 0, 0), 2), ((1, 0, 0, 1), 2), ((299, 79, 41, 358), 360)]
      0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008)
    (p62 : ModPred m [((0, 1, 1, 0), 2), ((18, 7, 23, 1), 24)] 0x87aec7968a5f)
    (p63 : ModPred m [((1, 0, 0, 0), 2), ((1725, 1714, 1370, 1), 2520)]
      0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e)
    (p64 : ModPred m [((0, 1, 1, 0), 3), ((71, 40, 70, 54), 72)]
      0xbdeab7b9affebaece6dcfcbfbf67ecd9f36ed992fbcf7d73f69bbb)
    (p65 : ModPred m [((0, 1, 1, 0), 2), ((26, 33, 33, 1), 40)] 0xfffffffffff7fffefff7)
    (p66 : ModPred m [((7, 5, 0, 2), 8), ((35, 36, 38, 5), 40)]
      0x8807308c445f95c7426afd73c6126a2693c7934da870079f5fb8874642f1347a11c0206c2c68486c)
    (p67 : ModPred m [((0, 1, 1, 0), 2), ((164, 233, 440, 1), 840)]
      0x6a0a8f420800a0204091040b00a3000601d00490004a030e38405c000080067022042060b104040388805200741c000a824526404440c95092a04060104094c02090c0413a000a00480cc0420240460108e300240000400e10800d8005a061138420020100008088a5c000048058058222042094200232450005cc4130902000002100038101a8040500204784e14101020012216a210160923243609110001c8401420d0108ad08b0028b0105080954012150400b42059049080018041238040051104410000082680088c300000e61110e)
    (p68 : ModPred m [((166, 1, 152, 272), 280)]
      0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff)
    (p69 : ModPred m [((285, 404, 422, 18), 450)]
      0xc4150789216224087064008047439c043420002e34802da0780433226040042ea0014aa480011110c40a0229402c74812a242d95014d000)
    (p70 : ModPred m [((7, 5, 0, 2), 8), ((115, 156, 198, 5), 200)]
      0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004)
    (p71 : ModPred m [((0, 1, 1, 0), 2), ((1844, 1493, 2540, 1), 4200)]
      0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002)
    (p72 : ModPred m [((3, 278, 295, 10), 300)]
      0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69)
    (p73 : ModPred m [((3909, 3766, 5667, 5700), 6300)]
      0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400)
    : Stage1AllFiltersHold m := by
  refine stage1AllFiltersHold_of_28 m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p0 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p1 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p2 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p3 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p5 (by decide); have c1 := flift hm p4 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1
    simp only [filt_4, Bool.and_eq_true, c0, c1, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p6 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p7 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p8 (by decide); have c1 := flift hm p9 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1
    simp only [filt_7, Bool.and_eq_true, c0, c1, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p11 (by decide); have c1 := flift hm p10 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1
    simp only [filt_8, Bool.and_eq_true, c0, c1, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p12 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p13 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p15 (by decide); have c1 := flift hm p14 (by decide)
    have c2 := flift hm p16 (by decide); have c3 := flift hm p17 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1 c2 c3
    simp only [filt_11, Bool.and_eq_true, c0, c1, c2, c3, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p19 (by decide); have c1 := flift hm p20 (by decide)
    have c2 := flift hm p21 (by decide); have c3 := flift hm p18 (by decide)
    have c4 := flift hm p22 (by decide); have c5 := flift hm p23 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1 c2 c3 c4 c5
    simp only [filt_12, Bool.and_eq_true, c0, c1, c2, c3, c4, c5, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p24 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p25 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p26 (by decide); have c1 := flift hm p27 (by decide)
    have c2 := flift hm p28 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1 c2
    simp only [filt_15, Bool.and_eq_true, c0, c1, c2, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p29 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p30 (by decide); have c1 := flift hm p31 (by decide)
    have c2 := flift hm p32 (by decide); have c3 := flift hm p33 (by decide)
    have c4 := flift hm p34 (by decide); have c5 := flift hm p35 (by decide)
    have c6 := flift hm p36 (by decide); have c7 := flift hm p37 (by decide)
    have c8 := flift hm p38 (by decide); have c9 := flift hm p39 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1 c2 c3 c4 c5
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c6 c7 c8 c9
    simp only [filt_17, Bool.and_eq_true, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p40 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p42 (by decide); have c1 := flift hm p41 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1
    simp only [filt_19, Bool.and_eq_true, c0, c1, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p44 (by decide); have c1 := flift hm p45 (by decide)
    have c2 := flift hm p46 (by decide); have c3 := flift hm p43 (by decide)
    have c4 := flift hm p47 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1 c2 c3 c4
    simp only [filt_20, Bool.and_eq_true, c0, c1, c2, c3, c4, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p49 (by decide); have c1 := flift hm p50 (by decide)
    have c2 := flift hm p51 (by decide); have c3 := flift hm p52 (by decide)
    have c4 := flift hm p48 (by decide); have c5 := flift hm p54 (by decide)
    have c6 := flift hm p56 (by decide); have c7 := flift hm p59 (by decide)
    have c8 := flift hm p53 (by decide); have c9 := flift hm p55 (by decide)
    have c10 := flift hm p57 (by decide); have c11 := flift hm p58 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1 c2 c3 c4 c5
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c6 c7 c8 c9 c10 c11
    simp only [filt_21, Bool.and_eq_true, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
      and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p61 (by decide); have c1 := flift hm p60 (by decide)
    have c2 := flift hm p59 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1 c2
    simp only [filt_22, Bool.and_eq_true, c0, c1, c2, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p63 (by decide); have c1 := flift hm p62 (by decide)
    have c2 := flift hm p64 (by decide); have c3 := flift hm p65 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1 c2 c3
    simp only [filt_23, Bool.and_eq_true, c0, c1, c2, c3, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p67 (by decide); have c1 := flift hm p66 (by decide)
    have c2 := flift hm p68 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1 c2
    simp only [filt_24, Bool.and_eq_true, c0, c1, c2, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p70 (by decide); have c1 := flift hm p69 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0 c1
    simp only [filt_25, Bool.and_eq_true, c0, c1, and_self]
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm; have c0 := flift hm p71 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at c0; exact c0
  · intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm
    have c0 := flift hm p73 (by decide); have c1 := flift hm p72 (by decide)
    simp only [evalHornerN, linN, Nat.zero_mul, Nat.zero_add] at c0 c1
    simp only [filt_27, Bool.and_eq_true, c0, c1, and_self]

end SingmastersConjecture
