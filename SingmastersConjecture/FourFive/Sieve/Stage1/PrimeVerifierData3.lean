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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifier

/-!
# Stage 1 Unsliced Prime Certificates Shard 3

Primes: [71, 103, 193, 331, 461].
-/

@[expose] public section

namespace SingmastersConjecture

def cert_71 : S1PrimeCert where
  p := 71
  inv5 := 57
  r := 37
  orders := [4, 36]
  gLins := [(0, 0, 1, 3), (0, 0, 0, 1)]
  linRows := [(3, 2, 1, 0), (2, 14, 33, 1)]
  mask := 0x80801c114404c18710b82008c810c0107
  B := 7
  babyWs :=
    [0, 0, 31, 15, 48, 50]
  stepBW := 46
  giantWs :=
    [0, 0, 36, 46, 18]
  extWs := [
    [0, 0, 69]
  ]
  bstChunks :=
    [0x250004302b0260021102b00a00162000007001c101200000080043000001410000000012000000000000,
      0x1034000a2002013001a2000000000100000000002000004600151037042000d100002a0004200003f00023,
      0x1301d002020180050017301802700171013000001f0005001000f302e000002200000000023002900000180,
      0x3d000e200002100033000016001c20130220020104400b000b202e0080022100001a0003203e00000130,
      0x210003103e02800131]
  nBst := 34
  ysChunks :=
    [0xa00001200b01e01b01300000000001100900000000c01600000a000000000009000016002019005005005,
      0x1c00001e00000001201400000601000000000c000009000000000021001000021000000000000000006007000,
      0x5005008000000018012000003000000]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

theorem chk_71 : s1CheckCert cert_71 = true := by decide +kernel

theorem hp_71 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x80801c114404c18710b82008c810c0107 (((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4
    : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 :
    ℤ))).toNat) = true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_71 chk_71 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (3, 2, 1, 0) m = (3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2 := by
    simp only [s1EvalLin4]; ring
  have hr1 : s1EvalLin4 (2, 14, 33, 1) m = (2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3
    := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_71.linRows = [(3, 2, 1, 0), (2, 14, 33, 1)] := rfl
  have hord : cert_71.orders = [4, 36] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0, hr1]

def cert_103 : S1PrimeCert where
  p := 103
  inv5 := 62
  r := 401
  orders := [2, 12]
  gLins := [(0, 1, 0, 3), (0, 0, 0, 1)]
  linRows := [(0, 1, 0, 0), (4, 9, 7, 1)]
  mask := 0xfbfff3
  B := 4
  babyWs :=
    [0, 0, 46]
  stepBW := 47
  giantWs :=
    [0, 0]
  extWs := [
    [0]
  ]
  bstChunks :=
    [0x40039000000900000000003101d000000710590000005105c000000600000000000100000000000,
      0x4101d000000700590000005000000000081041000000a000000000010014000000b100000000021,
      0x390000009100000000080041000000a1014000000b000000000011]
  nBst := 21
  ysChunks :=
    [0x1502000000300000000000000f00001101d00000000e02f00001f000013000022000021000019005005005,
      0x1003300000000002400001802300000e013000000000000000000000000010000000022019012000000000029,
      0x2400d01a02900000000000002a00000000c00002e00000001d00001300000000000000a000000000033000000,
      0x5005000025000000000015000000004000002]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

theorem chk_103 : s1CheckCert cert_103 = true := by decide +kernel

theorem hp_103 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0xfbfff3 ((((m 1) % (2 : ℤ)) * (12 : ℤ) + (((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 :
    ℤ) * m 2 + m 3) % (12 : ℤ))).toNat) = true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_103 chk_103 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (0, 1, 0, 0) m = m 1 := by simp only [s1EvalLin4]; ring
  have hr1 : s1EvalLin4 (4, 9, 7, 1) m = (4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_103.linRows = [(0, 1, 0, 0), (4, 9, 7, 1)] := rfl
  have hord : cert_103.orders = [2, 12] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0, hr1]

def cert_193 : S1PrimeCert where
  p := 193
  inv5 := 116
  r := 137
  orders := [300]
  gLins := [(0, 2, 1, 5)]
  linRows := [(3, 278, 295, 10)]
  mask := 0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69
  B := 18
  babyWs :=
    [0, 0, 146, 188, 24, 97, 156, 131, 191, 101, 62, 104, 11, 121, 169, 4, 133]
  stepBW := 55
  giantWs :=
    [0, 0, 153, 111, 167, 132, 0, 0, 178, 74, 4, 4, 136, 87, 48, 138]
  extWs := []
  bstChunks :=
    [0xc40f101ec05f00e80e701a401b01e411e01300160120107025403a02e4019009c11d02241030000000,
      0x1780e401440d4013408c0238108004001502880a1027010600c40f902bc0170254099004c0f00000006,
      0x19c12900e004901bc06d001c0650240105008c0ba02dc059011411902340bc023004c00980380100056,
      0xa00000050128127024412200ac05b00c006900a802d008406402400ac000000d023810f02bc10d,
      0x1e007d02580e30000003021c01f01881040000036008001d001808002900c800e00ff022009102500d1,
      0x80f400a00e000d8070017001301a80d3003c07402f002700200c701740ca028404e01600bf011403e,
      0x500c9016411501e8037006406b00981170000024023003f005805802a40b50000048028c0400000009,
      0x1a80fe012811300380f200f40250268116000000e01e0045000000b029803b001012601e80220080093,
      0x13c04702240290104044000000f]
  nBst := 100
  ysChunks :=
    [0x5c02e00000004000000003e00900000002500000005500002702e00f02000000005204000005e019005005005,
      0x2100003a04f00001b00f05500004e00805e03e00000000000000000004800005c00002b04f01805e000007016,
      0x3900004d04101a03600000000000000f00000000002700000002203600f046000037000018009000032000,
      0x1c04e00002500004a04b05c00000000000000000004203e000000010019000000058000002000000042000,
      0x4300003304c00004900002502601500000002300000002000e05200002e00000c01302500000001c000,
      0x5c00004805b00f02200005200004b04d03b000000000000060001042033000000012051000000000000000000,
      0x500500203300003b009029048032025000000]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

theorem chk_193 : s1CheckCert cert_193 = true := by decide +kernel

theorem hp_193 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69
    ((((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) % (300 : ℤ)).toNat) =
    true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_193 chk_193 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (3, 278, 295, 10) m = (3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
    (10 : ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_193.linRows = [(3, 278, 295, 10)] := rfl
  have hord : cert_193.orders = [300] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

def cert_331 : S1PrimeCert where
  p := 331
  inv5 := 265
  r := 2546
  orders := [21]
  gLins := [(0, 2, 0, 3)]
  linRows := [(0, 5, 0, 18)]
  mask := 0x1fffff
  B := 5
  babyWs :=
    [0, 0, 74, 91]
  stepBW := 304
  giantWs :=
    [0, 0, 246, 327]
  extWs := []
  bstChunks :=
    [0x44400e045000700800060454012042000904a800d000000a00000020000014033c01100000050000000,
      0xec010000000400000010508013031800b04bc00804d800c0000003000000f]
  nBst := 21
  ysChunks :=
    [0x8300600000000000007900003d00000000100000804b00000002900000000001103802b000000019005005005,
      0xa005506200005400003100000003908800000005800000000000000004c07c05100007f05e000011000000049,
      0x3101f00003600000000004500008401800002b00009d00309200d00000000007207e09f09a043099000016076,
      0x7600000000000004903000001b08c00000000004e00000002304902a0470990000230000000000080650510a2,
      0x300000003000000000907800000000000006200000000000e0a205900005407a00000000000000f036,
      0x3c004000000000000000050000000032009001007000017000000039011061021000061000081000000000,
      0x9200002800000000000000000004002500000000004809000001b07b00001402100000007f026000,
      0x1500009c04100304c00000000005106704c07e0000000340a30000000000000000670120000110000000a005a,
      0x6b00001000001905c00008a08400000000000000000000000d0000000110000000a000008607000002a,
      0x8a00000000000000002a0000230850000080000000000410000000500000000700a1028000025000036000000,
      0x507200000000006800003e06100009505c0a500000005d00700007f00000008e00007b05b08c01a000067000,
      0x5]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

theorem chk_331 : s1CheckCert cert_331 = true := by decide +kernel

theorem hp_331 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x1fffff ((((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_331 chk_331 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (0, 5, 0, 18) m = (5 : ℤ) * m 1 + (18 : ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_331.linRows = [(0, 5, 0, 18)] := rfl
  have hord : cert_331.orders = [21] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

def cert_461 : S1PrimeCert where
  p := 461
  inv5 := 369
  r := 2663
  orders := [2, 40]
  gLins := [(0, 0, 1, 7), (0, 0, 0, 1)]
  linRows := [(0, 1, 1, 0), (26, 33, 33, 1)]
  mask := 0xfffffffffff7fffefff7
  B := 7
  babyWs :=
    [0, 0, 265, 178, 330, 105]
  stepBW := 44
  giantWs :=
    [0, 0, 385, 161, 302]
  extWs := [
    [0]
  ]
  bstChunks :=
    [0x137192001f117a041000d11cb130001711110000024000000000001000000001410000000014000000000000,
      0x15b1bc0008100000000150163148001a101707f000f10001c5001c1000000000500000000002009417c00131,
      0x16a000001601cb00000170137000001f01170000021000019900051173140000a111f013000b10001c600021,
      0x25000000c00001120006115b00000080000000000600000c0000110c30ba00101156000001e017a000000d0,
      0x163000001a0173000002700be0000019000002e00031181000002500000d40007111916d00121003000001d0,
      0x16a060001611170f90021118119f00251017000000f000000000010000000000e0000105000411110c800241,
      0x173000000a01101130018117310d00271108000002200e9000002001080bb00221000000001c011f000000b0,
      0x15608d001e10000340023111000000180000000000700c5000000900600000011011900000120064000001b0,
      0xe800000260025008000c10be14e00191000085000e1094000001300e9011002010e8007002610031ba001d1,
      0x4006009d0011106418c001b10c503b0009100005100151]
  nBst := 77
  ysChunks :=
    [0x7c0b900007a0c90000b20e20d00b90000840000000000000940750000000190db0ba000000000019005005005,
      0x940000020c90000000d501506308e0b40dd0820000000000000000000000000db035000000000000,
      0x1c0000000a10b900000009c0860000260000000d30150850000120000000000000d0000011000000000028,
      0x4b0210000340000a700000006d03e00004d0de09f00008300000005400000006f01200000d00003d0bf050,
      0x8d0a800009c00000005e0720000000000000000000620000000000000da0c40000e30000160840290be0cc,
      0xe20bf0000000560000d30000dc0740000000000450000df0320000c60420da00000006603a0e307b000072,
      0xc90000c80000000a40d602d00000004000000000007b00000004000008104b0a9000082000000018000,
      0x4f0000c90690c30350160000000000000000b002800005a0000000000000000780e20aa000000023000000,
      0xba0000000a80a10000000c80000000740d600002800000e00000000007b0000570000df000030076000,
      0x780a30000bf0000a10000000940870390b50af04c00000000000000006a0c00420970000de02b0000a802f,
      0x760000000170000000000000000000000000000000260400000220000000000c40240800000000030820000a2,
      0x5000000004b06e00000000002e05d0000260000000000de02e06b0c106800c0000000c40a30e3003000000,
      0x6404309e08700000000009a09500000004a0140000a70000000000830000db00000003b00000003f000038052,
      0x7404200002a0000d009e07509b00002800002d00000d0bd0000c901f00000000000006305e009000049000,
      0xd50000000000b703000c0000140630000000000280000510140e500009308e00000003d07a01200008e000002,
      0x50050d104800000000003d0d1000000]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

set_option maxHeartbeats 4000000 in
-- Kernel decide for Stage 1 prime p=461 requires >200k heartbeats
theorem chk_461 : s1CheckCert cert_461 = true := by decide +kernel

theorem hp_461 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0xfffffffffff7fffefff7 ((((m 1 + m 2) % (2 : ℤ)) * (40 : ℤ) + (((26 : ℤ) * m 0 +
    (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (40 : ℤ))).toNat) = true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_461 chk_461 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (0, 1, 1, 0) m = m 1 + m 2 := by simp only [s1EvalLin4]; ring
  have hr1 : s1EvalLin4 (26, 33, 33, 1) m = (26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3
    := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_461.linRows = [(0, 1, 1, 0), (26, 33, 33, 1)] := rfl
  have hord : cert_461.orders = [2, 40] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0, hr1]

end SingmastersConjecture
