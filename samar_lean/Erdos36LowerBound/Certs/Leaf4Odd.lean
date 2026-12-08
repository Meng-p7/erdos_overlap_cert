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

theorem h_gersh_o_0 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 0 bRevGroups_o uSumGroups_o pF8_o_0 uS8_o_0 = true := by decide
theorem h_gersh_o_1 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 8 bRevGroups_o uSumGroups_o pF8_o_1 uS8_o_1 = true := by decide
theorem h_gersh_o_2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 16 bRevGroups_o uSumGroups_o pF8_o_2 uS8_o_2 = true := by decide
theorem h_gersh_o_3 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 24 bRevGroups_o uSumGroups_o pF8_o_3 uS8_o_3 = true := by decide
theorem h_gersh_o_4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 32 bRevGroups_o uSumGroups_o pF8_o_4 uS8_o_4 = true := by decide
theorem h_gersh_o_5 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 40 bRevGroups_o uSumGroups_o pF8_o_5 uS8_o_5 = true := by decide
theorem h_gersh_o_6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 48 bRevGroups_o uSumGroups_o pF8_o_6 uS8_o_6 = true := by decide
theorem h_gersh_o_7 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 56 bRevGroups_o uSumGroups_o pF8_o_7 uS8_o_7 = true := by decide
theorem h_gersh_o_8 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 64 bRevGroups_o uSumGroups_o pF8_o_8 uS8_o_8 = true := by decide

end Erdos36.Certs.Leaf4
