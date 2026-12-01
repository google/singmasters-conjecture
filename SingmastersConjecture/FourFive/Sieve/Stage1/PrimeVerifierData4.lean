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
# Stage 1 Unsliced Prime Certificates Shard 4

Primes: [13, 41, 83, 131, 397, 563].
-/

@[expose] public section

namespace SingmastersConjecture

def cert_13 : S1PrimeCert where
  p := 13
  inv5 := 8
  r := 23
  orders := [12]
  gLins := [(0, 0, 1, 0)]
  linRows := [(8, 7, 1, 4)]
  mask := 0x9f2
  B := 4
  babyWs :=
    [0, 0, 0]
  stepBW := 6
  giantWs :=
    [0, 0]
  extWs := []
  bstChunks :=
    [0x100000080000004001800b000000500000070000006]
  nBst := 7
  ysChunks :=
    [0x5005006000003002000000000001005005005]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

theorem chk_13 : s1CheckCert cert_13 = true := by decide +kernel

theorem hp_13 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x9f2 ((((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) % (12 : ℤ)).toNat) =
    true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_13 chk_13 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (8, 7, 1, 4) m = (8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_13.linRows = [(8, 7, 1, 4)] := rfl
  have hord : cert_13.orders = [12] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

def cert_41 : S1PrimeCert where
  p := 41
  inv5 := 33
  r := 17
  orders := [4, 28]
  gLins := [(0, 0, 1, 3), (0, 1, 0, 2)]
  linRows := [(1, 0, 1, 0), (20, 5, 6, 26)]
  mask := 0x400121800401285110604a800ec
  B := 6
  babyWs :=
    [0, 0, 25, 14, 15]
  stepBW := 30
  giantWs :=
    [0, 0, 2, 25]
  extWs := [
    [0, 0, 31]
  ]
  bstChunks :=
    [0x3000400000070027016001410000080001200001500042000001000c10000000005000d000000e2,
      0x1c000001a0000000000600000280006101700100163017014001610200000013000c007001b100000000020,
      0x1c0000017000000a000510000260005300c021001b200f0130008301d0000015000a0050010100000000003]
  nBst := 24
  ysChunks :=
    [0x1100000000c01001401300000000300000000000900000800b00001400000000000c00d000000010005005005,
      0x5005009013000002000013000000000]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

theorem chk_41 : s1CheckCert cert_41 = true := by decide +kernel

theorem hp_41 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x400121800401285110604a800ec ((((m 0 + m 2) % (4 : ℤ)) * (28 : ℤ) + (((20 : ℤ) *
    m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_41 chk_41 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (1, 0, 1, 0) m = m 0 + m 2 := by simp only [s1EvalLin4]; ring
  have hr1 : s1EvalLin4 (20, 5, 6, 26) m = (20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 :
    ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_41.linRows = [(1, 0, 1, 0), (20, 5, 6, 26)] := rfl
  have hord : cert_41.orders = [4, 28] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0, hr1]

def cert_83 : S1PrimeCert where
  p := 83
  inv5 := 50
  r := 754
  orders := [9]
  gLins := [(0, 0, 0, 1)]
  linRows := [(4, 4, 4, 1)]
  mask := 0x1fb
  B := 4
  babyWs :=
    [0, 0, 61]
  stepBW := 35
  giantWs :=
    [0, 0]
  extWs := []
  bstChunks :=
    [0x10c00600ac007000000801300050000004000000100000030000000]
  nBst := 8
  ysChunks :=
    [0x700000001d00001700701d01000000000001d00001600a00c00700000000000001a021003000019005005005,
      0x1800000001c00100001701a00002200000000000000e00000000001900000000000000000000000b000000,
      0x500500002202501100b02400000000000100002600800000000400000d000000001]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

theorem chk_83 : s1CheckCert cert_83 = true := by decide +kernel

theorem hp_83 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x1fb ((((4 : ℤ) * m 0 + (4 : ℤ) * m 1 + (4 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat) =
    true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_83 chk_83 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (4, 4, 4, 1) m = (4 : ℤ) * m 0 + (4 : ℤ) * m 1 + (4 : ℤ) * m 2 + m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_83.linRows = [(4, 4, 4, 1)] := rfl
  have hord : cert_83.orders = [9] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

def cert_131 : S1PrimeCert where
  p := 131
  inv5 := 105
  r := 169
  orders := [2, 24]
  gLins := [(0, 0, 1, 1), (0, 0, 0, 1)]
  linRows := [(0, 1, 1, 0), (18, 7, 23, 1)]
  mask := 0x87aec7968a5f
  B := 5
  babyWs :=
    [0, 0, 90, 103]
  stepBW := 18
  giantWs :=
    [0, 0, 59, 17]
  extWs := [
    [0]
  ]
  bstChunks :=
    [0x77000110000000014002f029001210000000003000705b000b1030000001100000000000100000000000,
      0x100000220002106f000001700280630009103c003000710280000009002f00000120000069000a1,
      0x4006f00c00171007000000b00470600010103700000060000000000f003008000111000020000f1,
      0x20068028000d103705a00061]
  nBst := 27
  ysChunks :=
    [0xf00001103800003f00000000000000000000d03a007000019005005005,
      0xf00003d00200b00003a02002702c00002a01700000000003800000000003500d02e00000000002102e000000,
      0x3500000002503e00001300001901b00000002d02300000000003702200000c00000003c00000000000000d,
      0x3201103500000000002500000003a00002a00001a01001e015000000003006000000000037038000000,
      0x500502700000100003700001a000000]
  isP2 := true
  wantChunks :=
    [0xf1670780003f3fbf, 0xc3e0007fffff8841, 0x7]
  fullChains := [
    ([0],
    [0, 0, 90, 103, 18, 55, 113, 73, 26, 58, 7, 114, 74, 100, 125, 71, 6, 44, 4, 40, 67, 72, 34]),
    ([1],
    [119, 86, 21, 76, 83, 63, 61, 80, 10, 65, 69, 119, 130, 19, 45, 66, 9, 43, 123, 98, 50, 3,
      111])
  ]

set_option maxHeartbeats 4000000 in
-- Kernel decide for Stage 1 prime p=131 requires >200k heartbeats
theorem chk_131 : s1CheckCert cert_131 = true := by decide +kernel

theorem hp_131 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x87aec7968a5f ((((m 1 + m 2) % (2 : ℤ)) * (24 : ℤ) + (((18 : ℤ) * m 0 + (7 : ℤ) *
    m 1 + (23 : ℤ) * m 2 + m 3) % (24 : ℤ))).toNat) = true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_131 chk_131 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (0, 1, 1, 0) m = m 1 + m 2 := by simp only [s1EvalLin4]; ring
  have hr1 : s1EvalLin4 (18, 7, 23, 1) m = (18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3
    := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_131.linRows = [(0, 1, 1, 0), (18, 7, 23, 1)] := rfl
  have hord : cert_131.orders = [2, 24] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0, hr1]

def cert_397 : S1PrimeCert where
  p := 397
  inv5 := 159
  r := 5906
  orders := [30]
  gLins := [(0, 0, 0, 1)]
  linRows := [(24, 4, 26, 1)]
  mask := 0x3fffffff
  B := 6
  babyWs :=
    [0, 0, 210, 21, 41]
  stepBW := 212
  giantWs :=
    [0, 0, 188, 65]
  extWs := []
  bstChunks :=
    [0x3cc00e023c01b023801401c8013000000603c40170394009031c019048801c01f401d000000f0000000,
      0x39800b041c00a000000300e40100228016000000c02980110000004055401a02b400d00000120328008,
      0x100000020000005033c01500dc0070000018]
  nBst := 30
  ysChunks :=
    [0x5808c00003c00009f0a100001c0000160c20000000090190000c500000409c00007a0470c2000019005005005,
      0x1608c00000000000000c00006e0430630290000000c30a50000bd007000000000000000000078069000080000,
      0x9f0820b300002b0000000000430000000000200000100000000a209a0000000790a700000000003f001000059,
      0x3700005301b0000000000000c208d0000580000a503f04b0000000000620000000c200008500003502a000000,
      0xc100007401008a0ad00005d00002b00001900000000001f08200005500008100000000004d02c0ac01f06f055,
      0x590000a300008800000003602700004300004c0c20c000001200000000009c00004b0000ab0b500007608108e,
      0x5c00000005a0470280000000000000a30000760420570000000000670af08f0000ab0b20000560c00a00a7000,
      0x110c103d0000780000ba08004e0a50a60000840000c30ab00000000000007a09400002c041080000000040000,
      0x5e0b900006d00008500000007f05c03300000000000002f09a00007509007809c0000b900005d000000000000,
      0x3500004d0250000a300000004c00003700003104e00004509808600005400005806d0060000000a7062000000,
      0x7c0720ad0000000ac0750000000000000b600003d00007a00001f00008500004700003e0000bc08202f04e,
      0x7f07c00100001304c03603508f0bf00000004404200000007104f0000c508709400e00700000000000002c,
      0x660c102301c08c00003309500000004e08700f0000b800000000004803a0c50370000c00bc0b7000000000000,
      0x500503300004e000000]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

theorem chk_397 : s1CheckCert cert_397 = true := by decide +kernel

theorem hp_397 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x3fffffff ((((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) % (30 :
    ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_397 chk_397 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (24, 4, 26, 1) m = (24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3
    := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_397.linRows = [(24, 4, 26, 1)] := rfl
  have hord : cert_397.orders = [30] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

def cert_563 : S1PrimeCert where
  p := 563
  inv5 := 338
  r := 5122
  orders := [60]
  gLins := [(0, 0, 0, 1)]
  linRows := [(48, 23, 13, 1)]
  mask := 0xeffffffffffffff
  B := 8
  babyWs :=
    [0, 0, 94, 425, 369, 396, 56]
  stepBW := 451
  giantWs :=
    [0, 0, 252, 309, 294, 204, 131]
  extWs := []
  bstChunks :=
    [0x37402a043801f002000c000002800000030160037032c03205f0023034400f06c4024000001e0000000,
      0xd003102cc02507f002704b003b086c03a021000904fc01c011c029008002e069c01a0428011067002c,
      0x30400d04b4035007c0160544036053003400000040000008000000602d4026000000703bc02f08a8021,
      0x8a402b0374022077000e03080130000020054003300000020000001011401504c8017006c00b058801b,
      0x18000402d05a4019001800a0000005005c0390734014000003007cc01d04440120000010]
  nBst := 59
  ysChunks :=
    [0xbd0ac05200000600000000000005006a00000000000000f0a200000000000011300000002c019005005005,
      0xbe04d0bc04300000003600005c00002d0000000000be0310fc06000000100000000000006c0000000a2000,
      0xb60000000b00d60ed0cb0000000000000650000fa0000650000b90600000000c51040000000e80000ce000,
      0x480e102808d0000000000000e400b00003d07c0000000a200000000008900006c0e40e805410f09f07f04d000,
      0x7b0690000000000c50000d108502f00002e0e80fa08100000000000d00002007110902c0a00510000be,
      0x7f0ef00005500004900002600001a07307e0000000e60dd06c08c10c0c800000001e0e90b10000000bd,
      0xbf00c07d0070fe0000640cb0680000000000000000000000000e90000000c102200000001a000028000000,
      0x5000004100010c1070000eb01a0a70000000000ae0a10170910c20270000df11508a0f600000002a0000b8086,
      0x900000000000000000000ed0000000e700010909507408c00000000000010b0000000000000bd000000000,
      0xd70e80000000ea0000bf04c0430000000000ed0000180000000440000d700000005608f0250000240000d4000,
      0x1020000000d50060e20250f70000130000000ff07a0490a90000000000400db0000000480f00000f908f0fe000,
      0x106b05500009f0cb0470000000000000000000340c900e05a0000001030c808d0040e908a000000000000,
      0xc0000000320000030000fc0000850000000200000ec0000000000000000000430001160b9000000086000000,
      0x130000000000000730380000a100004008708900003f00000001e00000000001610b000,
      0xae0000000000dc0000000000000000630000650000000fc0ca04d0000000d211400000000000b000110,
      0x5909b0001180000000810320000000000000580870000dd00f05c02a0000060000bc066000000058000000,
      0x3600007c0810dc00000000004b0000000fe0820000460000000000ce00003700005b0000260000000d708608f,
      0xe50000130e800000000007a0870000420000360070000000000000dc00000000006e000000000000000,
      0x50050000000000f70000b70000000000000000000370e60160a80e200005105b0ce]
  isP2 := false
  wantChunks :=
[]
  fullChains := []

set_option maxHeartbeats 4000000 in
-- Kernel decide for Stage 1 prime p=563 requires >200k heartbeats
theorem chk_563 : s1CheckCert cert_563 = true := by decide +kernel

theorem hp_563 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0xeffffffffffffff ((((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (60
    : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCert_sound cert_563 chk_563 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (48, 23, 13, 1) m = (48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3
    := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_563.linRows = [(48, 23, 13, 1)] := rfl
  have hord : cert_563.orders = [60] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

end SingmastersConjecture
