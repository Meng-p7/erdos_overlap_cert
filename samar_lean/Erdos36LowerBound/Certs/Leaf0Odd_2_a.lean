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

import Erdos36LowerBound.Certs.Leaf0Odd_1_d

public import Erdos36LowerBound.Certs.Leaf0Data

@[expose] public section

namespace Erdos36.Certs.Leaf0

open Erdos36.CertKernel

theorem h_gersh_o_16_k0 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 128 bRevGroups_o uSumGroups_o ((pF8_o_16.drop 0).take 2) ((uS8_o_16.drop 0).take 2) = true := by decide
theorem h_gersh_o_16_k2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 130 bRevGroups_o uSumGroups_o ((pF8_o_16.drop 2).take 2) ((uS8_o_16.drop 2).take 2) = true := by decide
theorem h_gersh_o_16_k4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 132 bRevGroups_o uSumGroups_o ((pF8_o_16.drop 4).take 2) ((uS8_o_16.drop 4).take 2) = true := by decide
theorem h_gersh_o_16_k6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 134 bRevGroups_o uSumGroups_o ((pF8_o_16.drop 6).take 2) ((uS8_o_16.drop 6).take 2) = true := by decide
theorem h_gersh_o_17_k0 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 136 bRevGroups_o uSumGroups_o ((pF8_o_17.drop 0).take 2) ((uS8_o_17.drop 0).take 2) = true := by decide
theorem h_gersh_o_17_k2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 138 bRevGroups_o uSumGroups_o ((pF8_o_17.drop 2).take 2) ((uS8_o_17.drop 2).take 2) = true := by decide
theorem h_gersh_o_17_k4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 140 bRevGroups_o uSumGroups_o ((pF8_o_17.drop 4).take 2) ((uS8_o_17.drop 4).take 2) = true := by decide
theorem h_gersh_o_17_k6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 142 bRevGroups_o uSumGroups_o ((pF8_o_17.drop 6).take 2) ((uS8_o_17.drop 6).take 2) = true := by decide

end Erdos36.Certs.Leaf0
