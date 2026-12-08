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

import Erdos36LowerBound.Certs.Leaf2Odd_2_d

public import Erdos36LowerBound.Certs.Leaf2Data

@[expose] public section

namespace Erdos36.Certs.Leaf2

open Erdos36.CertKernel

theorem h_gersh_o_24_k0 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 192 bRevGroups_o uSumGroups_o ((pF8_o_24.drop 0).take 2) ((uS8_o_24.drop 0).take 2) = true := by decide
theorem h_gersh_o_24_k2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 194 bRevGroups_o uSumGroups_o ((pF8_o_24.drop 2).take 2) ((uS8_o_24.drop 2).take 2) = true := by decide
theorem h_gersh_o_24_k4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 196 bRevGroups_o uSumGroups_o ((pF8_o_24.drop 4).take 2) ((uS8_o_24.drop 4).take 2) = true := by decide
theorem h_gersh_o_24_k6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 198 bRevGroups_o uSumGroups_o ((pF8_o_24.drop 6).take 2) ((uS8_o_24.drop 6).take 2) = true := by decide
theorem h_gersh_o_25_k0 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 200 bRevGroups_o uSumGroups_o ((pF8_o_25.drop 0).take 2) ((uS8_o_25.drop 0).take 2) = true := by decide
theorem h_gersh_o_25_k2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 202 bRevGroups_o uSumGroups_o ((pF8_o_25.drop 2).take 2) ((uS8_o_25.drop 2).take 2) = true := by decide
theorem h_gersh_o_25_k4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 204 bRevGroups_o uSumGroups_o ((pF8_o_25.drop 4).take 2) ((uS8_o_25.drop 4).take 2) = true := by decide
theorem h_gersh_o_25_k6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 206 bRevGroups_o uSumGroups_o ((pF8_o_25.drop 6).take 2) ((uS8_o_25.drop 6).take 2) = true := by decide

end Erdos36.Certs.Leaf2
