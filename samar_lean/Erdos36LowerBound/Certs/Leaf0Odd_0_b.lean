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

import Erdos36LowerBound.Certs.Leaf0Odd_0_a

public import Erdos36LowerBound.Certs.Leaf0Data
public import Erdos36LowerBound.Row1Helper

@[expose] public section

namespace Erdos36.Certs.Leaf0

open Erdos36.CertKernel

theorem h_gersh_o_0_r2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 2 bRevGroups_o uSumGroups_o ((pF8_o_0.drop 2).take 2) ((uS8_o_0.drop 2).take 2) = true := by decide
theorem h_gersh_o_0_r4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 4 bRevGroups_o uSumGroups_o ((pF8_o_0.drop 4).take 2) ((uS8_o_0.drop 4).take 2) = true := by decide
theorem h_gersh_o_0_r6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 6 bRevGroups_o uSumGroups_o ((pF8_o_0.drop 6).take 2) ((uS8_o_0.drop 6).take 2) = true := by decide
theorem h_gersh_o_1_k0 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 8 bRevGroups_o uSumGroups_o ((pF8_o_1.drop 0).take 2) ((uS8_o_1.drop 0).take 2) = true := by decide
theorem h_gersh_o_1_k2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 10 bRevGroups_o uSumGroups_o ((pF8_o_1.drop 2).take 2) ((uS8_o_1.drop 2).take 2) = true := by decide
theorem h_gersh_o_1_k4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 12 bRevGroups_o uSumGroups_o ((pF8_o_1.drop 4).take 2) ((uS8_o_1.drop 4).take 2) = true := by decide
theorem h_gersh_o_1_k6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 14 bRevGroups_o uSumGroups_o ((pF8_o_1.drop 6).take 2) ((uS8_o_1.drop 6).take 2) = true := by decide
theorem h_gersh_o_2_k0 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 16 bRevGroups_o uSumGroups_o ((pF8_o_2.drop 0).take 2) ((uS8_o_2.drop 0).take 2) = true := by decide
theorem h_gersh_o_2_k2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 18 bRevGroups_o uSumGroups_o ((pF8_o_2.drop 2).take 2) ((uS8_o_2.drop 2).take 2) = true := by decide
theorem h_gersh_o_2_k4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 20 bRevGroups_o uSumGroups_o ((pF8_o_2.drop 4).take 2) ((uS8_o_2.drop 4).take 2) = true := by decide
theorem h_gersh_o_2_k6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 22 bRevGroups_o uSumGroups_o ((pF8_o_2.drop 6).take 2) ((uS8_o_2.drop 6).take 2) = true := by decide

end Erdos36.Certs.Leaf0
