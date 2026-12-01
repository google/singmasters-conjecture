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

public import SingmastersConjecture.FourFive.Sieve.Stage2B.Certs
@[expose] public section
namespace SingmastersConjecture.Stage2B
private def chk : Bool := [cert43, cert44, cert45, cert46].all sieve45CertSetup
private theorem hchk : chk = true := by decide +kernel
theorem setup43_ok : sieve45CertSetup cert43 = true :=
  List.all_eq_true.mp hchk cert43 (by simp)
theorem setup44_ok : sieve45CertSetup cert44 = true :=
  List.all_eq_true.mp hchk cert44 (by simp)
theorem setup45_ok : sieve45CertSetup cert45 = true :=
  List.all_eq_true.mp hchk cert45 (by simp)
theorem setup46_ok : sieve45CertSetup cert46 = true :=
  List.all_eq_true.mp hchk cert46 (by simp)
end SingmastersConjecture.Stage2B
