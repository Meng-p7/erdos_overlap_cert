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

public import Erdos36LowerBound.KroneckerPSD

/-!
# Even-Odd Block Congruence & Kronecker Metadata Soundness

1. `eo_quad_nonneg`: for any even `n = 2 * h` and any $J$-symmetric `(n + 3) × (n + 3)` real
   matrix `M`, if the projected Odd (`(h + 1) × (h + 1)`) and Even (`(h + 2) × (h + 2)`) blocks
   are positive semidefinite, then `v^T M v ≥ 0` for all `v : Fin (n + 3) → ℝ`.
2. `revSubWord_sound`: proves that `CertKernel.revSubWord` extracts `k` limbs `< limbCap` whose
   base-`baseSlot` forward word, reversed word, and limb sum match exactly.
-/

@[expose] public section

namespace Erdos36

open CertKernel

/-! ### 1. Exact Integer Even-Odd Block Congruence (Zero `√2`) -/

/-- For even `n = 2 * h` and any `J`-symmetric matrix `M` on `Fin (n + 3)`:
`M 0 1 = M 1 0 = 0`, `M 0 (2 + a) = -M 0 (2 + n - a)`, `M 1 (2 + a) = M 1 (2 + n - a)`,
and `M (2 + a) (2 + b) = M (2 + n - a) (2 + n - b)`,
the quadratic form `v^T M v` splits identically into `y_o^T Mo y_o + y_e^T Me y_e`. -/
theorem eo_quad_decomp {n h : ℕ} (hn : n = 2 * h)
    (M : ℕ → ℕ → ℝ)
    (hM01 : M 0 1 = 0) (hM10 : M 1 0 = 0)
    (hM0z : ∀ a ≤ n, M 0 (2 + (n - a)) = -M 0 (2 + a))
    (hMz0 : ∀ a ≤ n, M (2 + (n - a)) 0 = -M (2 + a) 0)
    (hM1z : ∀ a ≤ n, M 1 (2 + (n - a)) = M 1 (2 + a))
    (hMz1 : ∀ a ≤ n, M (2 + (n - a)) 1 = M (2 + a) 1)
    (hMzz : ∀ a ≤ n, ∀ b ≤ n, M (2 + (n - a)) (2 + (n - b)) = M (2 + a) (2 + b))
    (v : ℕ → ℝ) :
    let Mo : ℕ → ℕ → ℝ := fun r c =>
      if r = 0 ∧ c = 0 then M 0 0
      else if r = 0 then M 0 (2 + (c - 1)) - M 0 (2 + (n - (c - 1)))
      else if c = 0 then M (2 + (r - 1)) 0 - M (2 + (n - (r - 1))) 0
      else M (2 + (r - 1)) (2 + (c - 1)) - M (2 + (r - 1)) (2 + (n - (c - 1)))
         - M (2 + (n - (r - 1))) (2 + (c - 1)) + M (2 + (n - (r - 1))) (2 + (n - (c - 1)))
    let Me : ℕ → ℕ → ℝ := fun r c =>
      if r = 0 ∧ c = 0 then M 1 1
      else if r = 0 then
        if c - 1 = h then M 1 (2 + h)
        else M 1 (2 + (c - 1)) + M 1 (2 + (n - (c - 1)))
      else if c = 0 then
        if r - 1 = h then M (2 + h) 1
        else M (2 + (r - 1)) 1 + M (2 + (n - (r - 1))) 1
      else if r - 1 = h ∧ c - 1 = h then M (2 + h) (2 + h)
      else if r - 1 = h then M (2 + h) (2 + (c - 1)) + M (2 + h) (2 + (n - (c - 1)))
      else if c - 1 = h then M (2 + (r - 1)) (2 + h) + M (2 + (n - (r - 1))) (2 + h)
      else M (2 + (r - 1)) (2 + (c - 1)) + M (2 + (r - 1)) (2 + (n - (c - 1)))
         + M (2 + (n - (r - 1))) (2 + (c - 1)) + M (2 + (n - (r - 1))) (2 + (n - (c - 1)))
    let yo : ℕ → ℝ := fun r =>
      if r = 0 then v 0 else (v (2 + (r - 1)) - v (2 + (n - (r - 1)))) / 2
    let ye : ℕ → ℝ := fun r =>
      if r = 0 then v 1
      else if r - 1 = h then v (2 + h)
      else (v (2 + (r - 1)) + v (2 + (n - (r - 1)))) / 2
    (∑ a ∈ Finset.range (n + 3), ∑ b ∈ Finset.range (n + 3), M a b * v a * v b) =
      (∑ r ∈ Finset.range (h + 1), ∑ c ∈ Finset.range (h + 1), Mo r c * yo r * yo c) +
      (∑ r ∈ Finset.range (h + 2), ∑ c ∈ Finset.range (h + 2), Me r c * ye r * ye c) := by
  intro Mo Me yo ye
  -- Helper: split ∑_{k < n + 1} f k = (∑_{i < h} (f i + f (n - i))) + f h
  have hsplit_n1 : ∀ f : ℕ → ℝ,
      ∑ k ∈ Finset.range (n + 1), f k = (∑ i ∈ Finset.range h, (f i + f (n - i))) + f h := by
    intro f
    have h1 : Finset.range (n + 1) = (Finset.range h ∪ {h}) ∪ Finset.Icc (h + 1) n := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
    have hd1 : Disjoint (Finset.range h) {h} := by
      rw [Finset.disjoint_singleton_right]; simp
    have hd2 : Disjoint (Finset.range h ∪ {h}) (Finset.Icc (h + 1) n) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2
      omega
    rw [h1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hbij : ∑ k ∈ Finset.Icc (h + 1) n, f k = ∑ i ∈ Finset.range h, f (n - i) := by
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        exact ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk; congr 1; omega
    rw [hbij, Finset.sum_add_distrib]
    ring
  -- Helper: split ∑_{a < n + 3} f a = f 0 + f 1 + ∑_{k < n + 1} f (2 + k)
  have hsplit_n3 : ∀ f : ℕ → ℝ,
      ∑ a ∈ Finset.range (n + 3), f a = f 0 + f 1 + ∑ k ∈ Finset.range (n + 1), f (2 + k) := by
    intro f
    rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ',
        show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ']
    have hsh : ∑ k ∈ Finset.range (n + 1), f (k + 1 + 1) = ∑ k ∈ Finset.range (n + 1), f (2 + k) :=
      Finset.sum_congr rfl fun k _ => by congr 1; omega
    rw [hsh]; ring
  -- Helper: split range (h + 1) = 0 + (1 + i for i < h) and range (h + 2) = 0 + (1 + i for i < h) + (1 + h)
  have hsplit_o : ∀ f : ℕ → ℝ,
      ∑ r ∈ Finset.range (h + 1), f r = f 0 + ∑ i ∈ Finset.range h, f (i + 1) := by
    intro f; rw [Finset.sum_range_succ']; ring
  have hsplit_e : ∀ f : ℕ → ℝ,
      ∑ r ∈ Finset.range (h + 2), f r = f 0 + (∑ i ∈ Finset.range h, f (i + 1)) + f (h + 1) := by
    intro f; rw [Finset.sum_range_succ, Finset.sum_range_succ']; ring
  -- Expand LHS using hsplit_n3 and hsplit_n1
  rw [hsplit_n3]
  simp_rw [hsplit_n3, hsplit_n1]
  -- Expand RHS using hsplit_o and hsplit_e
  rw [hsplit_o, hsplit_e]
  simp_rw [hsplit_o, hsplit_e]
  -- Simplify Mo, Me, yo, ye at every block!
  have hM0h : M 0 (2 + h) = 0 := by
    have h1 := hM0z h (by omega)
    have heq : n - h = h := by omega
    rw [heq] at h1; linarith
  have hMh0 : M (2 + h) 0 = 0 := by
    have h1 := hMz0 h (by omega)
    have heq : n - h = h := by omega
    rw [heq] at h1; linarith
  -- Match each of the finite block sums by direct congruence + ring!
  have h_0_i : ∑ i ∈ Finset.range h, Mo 0 (i + 1) * yo 0 * yo (i + 1) =
      ∑ i ∈ Finset.range h, (M 0 (2 + i) * v 0 * v (2 + i) + M 0 (2 + (n - i)) * v 0 * v (2 + (n - i))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    dsimp [Mo, yo]
    rw [hM0z i (by omega)]; ring
  have h_i_0 : ∑ i ∈ Finset.range h, Mo (i + 1) 0 * yo (i + 1) * yo 0 =
      ∑ i ∈ Finset.range h, (M (2 + i) 0 * v (2 + i) * v 0 + M (2 + (n - i)) 0 * v (2 + (n - i)) * v 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    dsimp [Mo, yo]
    rw [hMz0 i (by omega)]; ring
  have h_1_i : ∑ i ∈ Finset.range h, Me 0 (i + 1) * ye 0 * ye (i + 1) =
      ∑ i ∈ Finset.range h, (M 1 (2 + i) * v 1 * v (2 + i) + M 1 (2 + (n - i)) * v 1 * v (2 + (n - i))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hne : i ≠ h := by omega
    dsimp [Me, ye]
    simp only [↓reduceIte, hne]
    rw [hM1z i (by omega)]; ring
  have h_i_1 : ∑ i ∈ Finset.range h, Me (i + 1) 0 * ye (i + 1) * ye 0 =
      ∑ i ∈ Finset.range h, (M (2 + i) 1 * v (2 + i) * v 1 + M (2 + (n - i)) 1 * v (2 + (n - i)) * v 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hne : i ≠ h := by omega
    dsimp [Me, ye]
    simp only [↓reduceIte, hne]
    rw [hMz1 i (by omega)]; ring
  have h_h_i : ∑ i ∈ Finset.range h, Me (h + 1) (i + 1) * ye (h + 1) * ye (i + 1) =
      ∑ i ∈ Finset.range h, (M (2 + h) (2 + i) * v (2 + h) * v (2 + i) + M (2 + h) (2 + (n - i)) * v (2 + h) * v (2 + (n - i))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hne : i ≠ h := by omega
    dsimp [Me, ye]
    simp only [↓reduceIte, hne, and_false]
    have hsym := hMzz h (by omega) i (by omega)
    have hnh : n - h = h := by omega
    rw [hnh] at hsym
    rw [hsym]; ring
  have h_i_h : ∑ i ∈ Finset.range h, Me (i + 1) (h + 1) * ye (i + 1) * ye (h + 1) =
      ∑ i ∈ Finset.range h, (M (2 + i) (2 + h) * v (2 + i) * v (2 + h) + M (2 + (n - i)) (2 + h) * v (2 + (n - i)) * v (2 + h)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hne : i ≠ h := by omega
    dsimp [Me, ye]
    simp only [↓reduceIte, hne, false_and]
    have hsym := hMzz i (by omega) h (by omega)
    have hnh : n - h = h := by omega
    rw [hnh] at hsym
    rw [hsym]; ring
  have h_ij :
      (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, Mo (i + 1) (j + 1) * yo (i + 1) * yo (j + 1)) +
      (∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h, Me (i + 1) (j + 1) * ye (i + 1) * ye (j + 1)) =
      ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range h,
        ((M (2 + i) (2 + j) * v (2 + i) * v (2 + j) + M (2 + i) (2 + (n - j)) * v (2 + i) * v (2 + (n - j))) +
         (M (2 + (n - i)) (2 + j) * v (2 + (n - i)) * v (2 + j) + M (2 + (n - i)) (2 + (n - j)) * v (2 + (n - i)) * v (2 + (n - j)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    have hni : i ≠ h := by omega
    have hnj : j ≠ h := by omega
    dsimp [Mo, Me, yo, ye]
    simp only [↓reduceIte, hni, hnj, and_false]
    have h1 := hMzz i (by omega) j (by omega)
    have h2 := hMzz i (by omega) (n - j) (by omega)
    have hnnj : n - (n - j) = j := by omega
    rw [hnnj] at h2
    rw [h1, h2]; ring
  -- Evaluate the remaining scalar corners (0,0), (1,1), (0,h), (h,0), (1,h), (h,1), (h,h)
  have h00 : Mo 0 0 * yo 0 * yo 0 = M 0 0 * v 0 * v 0 := by simp [Mo, yo]
  have h11 : Me 0 0 * ye 0 * ye 0 = M 1 1 * v 1 * v 1 := by simp [Me, ye]
  have h1h : Me 0 (h + 1) * ye 0 * ye (h + 1) = M 1 (2 + h) * v 1 * v (2 + h) := by
    dsimp [Me, ye]; simp
  have hh1 : Me (h + 1) 0 * ye (h + 1) * ye 0 = M (2 + h) 1 * v (2 + h) * v 1 := by
    dsimp [Me, ye]; simp
  have hhh : Me (h + 1) (h + 1) * ye (h + 1) * ye (h + 1) = M (2 + h) (2 + h) * v (2 + h) * v (2 + h) := by
    dsimp [Me, ye]; simp
  simp only [Finset.sum_add_distrib] at h_ij ⊢
  rw [hM01, hM10, hM0h, hMh0, h_0_i, h_i_0, h_1_i, h_i_1, h_h_i, h_i_h, h00, h11, h1h, hh1, hhh]
  simp only [Finset.sum_add_distrib] at h_ij ⊢
  linarith

/-! ### 2. Soundness of `revSubWord` -/

lemma revSubWord_sound : ∀ (k w rAcc sAcc : ℕ),
    (revSubWord k w rAcc sAcc).1 = true →
    ∃ u : Fin k → ℕ,
      (∀ p, u p < limbCap) ∧
      w = ∑ p : Fin k, u p * baseSlot ^ p.val ∧
      (revSubWord k w rAcc sAcc).2.1 = rAcc * baseSlot ^ k + ∑ p : Fin k, u p * baseSlot ^ (k - 1 - p.val) ∧
      (revSubWord k w rAcc sAcc).2.2 = sAcc + ∑ p : Fin k, u p
  | 0, w, rAcc, sAcc, h => by
    simp only [revSubWord, beq_iff_eq] at h ⊢
    exact ⟨Fin.elim0, fun p => Fin.elim0 p, by simp [h], by simp, by simp⟩
  | k + 1, w, rAcc, sAcc, h => by
    unfold revSubWord at h ⊢
    dsimp only [] at h ⊢
    set limb := w % baseSlot
    by_cases hcap : limb < limbCap
    · have hcond : (!(decide (limb < limbCap))) = false := by simp [hcap]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨u', hu', hw', hr', hs'⟩ := revSubWord_sound k (w / baseSlot) (rAcc * baseSlot + limb) (sAcc + limb) h
      refine ⟨Fin.cons limb u', ?_, ?_, ?_, ?_⟩
      · intro p; refine Fin.cases ?_ ?_ p
        · simpa using hcap
        · intro q; simpa using hu' q
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
        have hpow : ∑ q : Fin k, u' q * baseSlot ^ (q.val + 1) =
            baseSlot * ∑ q : Fin k, u' q * baseSlot ^ q.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [pow_succ']; ring
        rw [hpow, ← hw']
        have hdiv := Nat.div_add_mod w baseSlot
        dsimp [limb]; linarith
      · rw [hr', Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
          Fin.cons_succ, Fin.val_succ]
        have hsub : ∀ q : Fin k, k - (q.val + 1) = k - 1 - q.val := fun q => by omega
        simp_rw [hsub]
        rw [pow_succ]; ring
      · rw [hs', Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
    · have hcond : (!(decide (limb < limbCap))) = true := by simp [hcap]
      simp only [hcond, ↓reduceIte] at h
      simp at h

end Erdos36
