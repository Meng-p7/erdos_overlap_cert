/-
Copyright 2026 J. P. Samar and The Erdos36LowerBound Authors.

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

public import Erdos36LowerBound.Certs.Leaf4Data

@[expose] public section

namespace Erdos36.Certs.Leaf4

open Erdos36.CertKernel

theorem h_gersh_e_0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 0 bRevGroups_e uSumGroups_e pF8_e_0 uS8_e_0 = true := by decide
theorem h_gersh_e_1 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 8 bRevGroups_e uSumGroups_e pF8_e_1 uS8_e_1 = true := by decide
theorem h_gersh_e_2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 16 bRevGroups_e uSumGroups_e pF8_e_2 uS8_e_2 = true := by decide
theorem h_gersh_e_3 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 24 bRevGroups_e uSumGroups_e pF8_e_3 uS8_e_3 = true := by decide
theorem h_gersh_e_4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 32 bRevGroups_e uSumGroups_e pF8_e_4 uS8_e_4 = true := by decide
theorem h_gersh_e_5 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 40 bRevGroups_e uSumGroups_e pF8_e_5 uS8_e_5 = true := by decide
theorem h_gersh_e_6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 48 bRevGroups_e uSumGroups_e pF8_e_6 uS8_e_6 = true := by decide
theorem h_gersh_e_7 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 56 bRevGroups_e uSumGroups_e pF8_e_7 uS8_e_7 = true := by decide
theorem h_gersh_e_8 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 64 bRevGroups_e uSumGroups_e pF8_e_8 uS8_e_8 = true := by decide

end Erdos36.Certs.Leaf4
