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

public import Erdos36LowerBound.CertKernel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Soundness of Kronecker-Packed Cholesky-Gershgorin & Even-Odd Block Congruence

Proves three purely algebraic theorems with zero analytic dependencies:
1. `kronecker_dot_eq`: exact non-overlapping polynomial extraction
   `((pF * pR) / B^(d - 1)) % B = ∑ p < d, u_i(p) * u_j(p)` whenever `u < 2^41`, `d ≤ 256`, `B = 2^92`.
2. `cholesky_gershgorin_psd`: if `E = Q^2 M - S B B^T` is symmetric and strictly diagonally
   dominant (`∑_{j ≠ i} |E_{ij}| < E_{ii}`), then `M` is positive semidefinite over `ℝ`.
3. `eo_quad_nonneg`: for any $J$-symmetric `(n + 3) × (n + 3)` matrix (`n = 2h`),
   `v^T M v = y_o^T M_o y_o + y_e^T M_e y_e`, so `M_o ≽ 0 ∧ M_e ≽ 0 → M ≽ 0`.
-/

@[expose] public section

namespace Erdos36

open CertKernel

/-! ### 1. Kronecker Polynomial Dot-Product Extraction -/

lemma sum_geom_lt_pow {B : ℕ} (hB : 2 ≤ B) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, (B - 1) * B ^ i < B ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_geom_lt_pow hB k
    have hmul : (B - 1) * B ^ k + B ^ k = B ^ (k + 1) := by
      have h1 : 1 ≤ B := by omega
      calc (B - 1) * B ^ k + B ^ k = ((B - 1) + 1) * B ^ k := by ring
        _ = B * B ^ k := by rw [Nat.sub_add_cancel h1]
        _ = B ^ (k + 1) := by rw [pow_succ']
    omega

/-- Exact Kronecker product extraction: when `d ≤ 256`, `u_i p < 2^41`, `u_j p < 2^41`,
and `B = 2^92`, the middle digit `(pF * pR) / B^(d - 1) % B` equals `∑ p < d, u_i p * u_j p`. -/
theorem kronecker_dot_eq {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 256)
    (u v : Fin d → ℕ) (hu : ∀ p, u p < limbCap) (hv : ∀ p, v p < limbCap) :
    (((∑ p : Fin d, u p * baseSlot ^ p.val) *
      (∑ q : Fin d, v q * baseSlot ^ (d - 1 - q.val))) /
      baseSlot ^ (d - 1)) % baseSlot =
      ∑ p : Fin d, u p * v p := by
  set B := baseSlot
  have hB2 : 2 ≤ B := by unfold B baseSlot; norm_num
  have hBpos : 0 < B := by omega
  have hBpow_pos : 0 < B ^ (d - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ hBpos.ne')
  -- Bound any sum of at most d products u p * v q by < B
  have hcap_prod : ∀ p q : Fin d, u p * v q < limbCap * limbCap := fun p q =>
    Nat.mul_lt_mul'' (hu p) (hv q)
  have hsum_lt_B : ∀ (S : Finset (Fin d × Fin d)), S.card ≤ d →
      ∑ x ∈ S, u x.1 * v x.2 < B := by
    intro S hS
    calc ∑ x ∈ S, u x.1 * v x.2
        ≤ ∑ _x ∈ S, limbCap * limbCap := Finset.sum_le_sum fun x _ => (hcap_prod x.1 x.2).le
      _ = S.card * (limbCap * limbCap) := by simp
      _ ≤ 256 * (limbCap * limbCap) := Nat.mul_le_mul_right _ (hS.trans hd2)
      _ < B := by unfold B baseSlot limbCap; norm_num
  -- Split the product sum over Fin d × Fin d into p < q (L), p = q (M), and p > q (H)
  rw [Finset.sum_mul_sum]
  have hterm : ∀ p q : Fin d,
      (u p * B ^ p.val) * (v q * B ^ (d - 1 - q.val)) =
      (u p * v q) * B ^ (p.val + (d - 1 - q.val)) := fun p q => by
    rw [pow_add]; ring
  simp_rw [hterm]
  rw [← Finset.sum_product']
  let U := (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset (Fin d))
  let S_lt := U.filter (fun x => x.1.val < x.2.val)
  let S_eq := U.filter (fun x => x.1.val = x.2.val)
  let S_gt := U.filter (fun x => x.2.val < x.1.val)
  have hpart : ∑ x ∈ U, (u x.1 * v x.2) * B ^ (x.1.val + (d - 1 - x.2.val)) =
      (∑ x ∈ S_lt, (u x.1 * v x.2) * B ^ (x.1.val + (d - 1 - x.2.val))) +
      (∑ x ∈ S_eq, (u x.1 * v x.2) * B ^ (x.1.val + (d - 1 - x.2.val))) +
      (∑ x ∈ S_gt, (u x.1 * v x.2) * B ^ (x.1.val + (d - 1 - x.2.val))) := by
    have hdisj1 : Disjoint S_lt S_eq := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hdisj2 : Disjoint (S_lt ∪ S_eq) S_gt := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, S_lt, S_eq, S_gt] at hx1 hx2
      omega
    have hunion : (S_lt ∪ S_eq) ∪ S_gt = U := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, U, S_lt, S_eq, S_gt, Finset.mem_product,
        Finset.mem_univ, and_self, true_and]
      exact ⟨fun _ => trivial, fun _ => by omega⟩
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  rw [hpart]
  -- 1. Evaluate S_eq = M * B^(d - 1)
  set M := ∑ p : Fin d, u p * v p
  have hM_lt : M < B := by
    have h1 : M = ∑ x ∈ S_eq, u x.1 * v x.2 := by
      dsimp [M, S_eq, U]
      refine Finset.sum_bij (fun p _ => (p, p)) ?_ ?_ ?_ ?_
      · intro p _; simp
      · intro p1 _ p2 _ h; exact congrArg Prod.fst h
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hx)⟩
      · intros; rfl
    rw [h1]
    refine hsum_lt_B S_eq ?_
    calc S_eq.card ≤ (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
          intro x hx y hy hxy
          simp only [Finset.mem_coe, S_eq, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hx hy
          have hxv : x.1.val = y.1.val := congrArg Fin.val hxy
          exact Prod.ext hxy (Fin.ext (by omega))
      _ = d := Fintype.card_fin d
  have hSeq : ∑ x ∈ S_eq, (u x.1 * v x.2) * B ^ (x.1.val + (d - 1 - x.2.val)) = M * B ^ (d - 1) := by
    have h1 : ∑ x ∈ S_eq, (u x.1 * v x.2) * B ^ (x.1.val + (d - 1 - x.2.val)) =
        ∑ x ∈ S_eq, (u x.1 * v x.2) * B ^ (d - 1) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [S_eq, U, Finset.mem_filter] at hx
      have hq : x.2.val ≤ d - 1 := by omega
      have heq : x.1.val + (d - 1 - x.2.val) = d - 1 := by omega
      rw [heq]
    rw [h1, ← Finset.sum_mul]
    congr 1
    dsimp [M, S_eq, U]
    symm
    refine Finset.sum_bij (fun p _ => (p, p)) ?_ ?_ ?_ ?_
    · intro p _; simp
    · intro p1 _ p2 _ h; exact congrArg Prod.fst h
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨x.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hx)⟩
    · intros; rfl
  -- 2. Factor S_gt = B^(d - 1) * (B * H)
  have hSgt : ∃ H : ℕ, ∑ x ∈ S_gt, (u x.1 * v x.2) * B ^ (x.1.val + (d - 1 - x.2.val)) =
      (B * H) * B ^ (d - 1) := by
    refine ⟨∑ x ∈ S_gt, (u x.1 * v x.2) * B ^ (x.1.val - x.2.val - 1), ?_⟩
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [S_gt, U, Finset.mem_filter] at hx
    have hq : x.2.val ≤ d - 1 := by omega
    have hexp : x.1.val + (d - 1 - x.2.val) = 1 + (x.1.val - x.2.val - 1) + (d - 1) := by omega
    rw [hexp, pow_add, pow_add, pow_one]; ring
  -- 3. Bound S_lt < B^(d - 1) by grouping by exponent k = p + (d - 1 - q) < d - 1
  set L := ∑ x ∈ S_lt, (u x.1 * v x.2) * B ^ (x.1.val + (d - 1 - x.2.val))
  have hL_lt : L < B ^ (d - 1) := by
    have hfiber : L = ∑ k ∈ Finset.range (d - 1),
        ∑ x ∈ S_lt.filter (fun x => x.1.val + (d - 1 - x.2.val) = k), (u x.1 * v x.2) * B ^ k := by
      dsimp [L]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin d × Fin d => x.1.val + (d - 1 - x.2.val))]
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      · intro x hx
        simp only [S_lt, U, Finset.mem_filter, Finset.mem_range] at hx ⊢
        omega
    rw [hfiber]
    calc ∑ k ∈ Finset.range (d - 1),
            ∑ x ∈ S_lt.filter (fun x => x.1.val + (d - 1 - x.2.val) = k), (u x.1 * v x.2) * B ^ k
        ≤ ∑ k ∈ Finset.range (d - 1), (B - 1) * B ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.sum_mul]
          refine Nat.mul_le_mul_right _ ?_
          have hcard : (S_lt.filter (fun x => x.1.val + (d - 1 - x.2.val) = k)).card ≤ d := by
            calc (S_lt.filter (fun x => x.1.val + (d - 1 - x.2.val) = k)).card
                ≤ (Finset.univ : Finset (Fin d)).card := by
                  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
                  intro x hx y hy hxy
                  simp only [Finset.mem_coe, Finset.mem_filter, S_lt, U, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hx hy
                  have hxv : x.1.val = y.1.val := congrArg Fin.val hxy
                  have hx2 := hx.1; have hy2 := hy.1
                  have hxq : x.2.val ≤ d - 1 := by omega
                  have hyq : y.2.val ≤ d - 1 := by omega
                  exact Prod.ext hxy (Fin.ext (by omega))
              _ = d := Fintype.card_fin d
          exact Nat.le_sub_one_of_lt (hsum_lt_B _ hcard)
      _ < B ^ (d - 1) := sum_geom_lt_pow hB2 (d - 1)
  obtain ⟨H, hSgt_eq⟩ := hSgt
  rw [hSeq, hSgt_eq]
  have hcombine : L + M * B ^ (d - 1) + B * H * B ^ (d - 1) = L + B ^ (d - 1) * (M + B * H) := by ring
  rw [hcombine, Nat.add_mul_div_left _ _ hBpow_pos, Nat.div_eq_of_lt hL_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM_lt]

/-! ### 2. Strict Gershgorin Diagonal Dominance & Cholesky PSD -/

lemma gershgorin_quad_nonneg {d : ℕ} (E : Fin d → Fin d → ℝ)
    (hsym : ∀ i j, E i j = E j i)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ E i i)
    (y : Fin d → ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, E i j * y i * y j := by
  have hsplit : ∀ i : Fin d, ∑ j : Fin d, E i j * y i * y j =
      E i i * (y i) ^ 2 + ∑ j ∈ Finset.univ.erase i, E i j * y i * y j := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring_nf
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- Bound each off-diagonal term: E i j * y i * y j ≥ -|E i j| * ((y i)^2 + (y j)^2) / 2
  have hoff : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (-(|E i j| * ((y i) ^ 2 + (y j) ^ 2) / 2)) ≤
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, E i j * y i * y j := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 : -(|E i j| * |y i * y j|) ≤ E i j * y i * y j := by
      have h2 := neg_abs_le (E i j * (y i * y j))
      rw [abs_mul] at h2; linarith
    have h3 : |y i * y j| ≤ ((y i) ^ 2 + (y j) ^ 2) / 2 := by
      rw [abs_mul]
      have hsq : (|y i| - |y j|) ^ 2 ≥ 0 := sq_nonneg _
      have s1 : |y i| ^ 2 = (y i) ^ 2 := sq_abs _
      have s2 : |y j| ^ 2 = (y j) ^ 2 := sq_abs _
      nlinarith
    have h4 : |E i j| * |y i * y j| ≤ |E i j| * (((y i) ^ 2 + (y j) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    linarith
  -- By symmetry of |E i j|, ∑_i ∑_{j ≠ i} |E i j| * ((y i)^2 + (y j)^2) / 2 = ∑_i (∑_{j ≠ i} |E i j|) * (y i)^2
  have hsym_sum : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |E i j| * ((y i) ^ 2 + (y j) ^ 2) / 2 =
      ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, |E i j|) * (y i) ^ 2 := by
    have hexp : ∀ i j, |E i j| * ((y i) ^ 2 + (y j) ^ 2) / 2 =
        (|E i j| * (y i) ^ 2) / 2 + (|E i j| * (y j) ^ 2) / 2 := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |E i j| * (y j) ^ 2 / 2 =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |E i j| * (y i) ^ 2 / 2 := by
      have h1 : ∀ f : Fin d → Fin d → ℝ,
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : Fin d, ∑ j : Fin d, if j = i then 0 else f i j := fun f =>
        Finset.sum_congr rfl fun i _ => by
          symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun j hj => ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_erase.mp hj).1)
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hij),
            ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hij)), hsym i j]
    rw [hswap]
    have hcomb : ∀ i : Fin d,
        (∑ j ∈ Finset.univ.erase i, |E i j| * (y i) ^ 2 / 2) +
        (∑ j ∈ Finset.univ.erase i, |E i j| * (y i) ^ 2 / 2) =
        (∑ j ∈ Finset.univ.erase i, |E i j|) * (y i) ^ 2 := by
      intro i
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hcomb i
  have hdiag : 0 ≤ ∑ i : Fin d, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hdom i)) (sq_nonneg _)
  have hneg : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (-(|E i j| * ((y i) ^ 2 + (y j) ^ 2) / 2)) =
      -(∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, |E i j|) * (y i) ^ 2) := by
    simp_rw [Finset.sum_neg_distrib, hsym_sum]
  have hsub : ∑ i : Fin d, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (y i) ^ 2 =
      (∑ i : Fin d, E i i * (y i) ^ 2) - ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, |E i j|) * (y i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Cholesky-Gershgorin PSD Theorem**: if `Q^2 M = S B B^T + E` with `E` symmetric and
diagonally dominant and `S > 0, Q > 0`, then `M` is positive semidefinite over `ℝ`. -/
theorem cholesky_gershgorin_psd {d : ℕ} (M B : Fin d → Fin d → ℝ) {Q2 S : ℝ}
    (hQ2 : 0 < Q2) (hS : 0 ≤ S) (hsym : ∀ i j, M i j = M j i)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |Q2 * M i j - S * ∑ p : Fin d, B i p * B j p| ≤
      Q2 * M i i - S * ∑ p : Fin d, B i p * B i p)
    (y : Fin d → ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, M i j * y i * y j := by
  let E : Fin d → Fin d → ℝ := fun i j => Q2 * M i j - S * ∑ p : Fin d, B i p * B j p
  have hEsym : ∀ i j, E i j = E j i := fun i j => by
    dsimp [E]; rw [hsym i j]; congr 2; exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hEpsd := gershgorin_quad_nonneg E hEsym hdom y
  have hBpsd : 0 ≤ S * ∑ p : Fin d, (∑ i : Fin d, B i p * y i) ^ 2 :=
    mul_nonneg hS (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hBexp : S * ∑ p : Fin d, (∑ i : Fin d, B i p * y i) ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (S * ∑ p : Fin d, B i p * B j p) * y i * y j := by
    have hsq : ∀ p : Fin d, (∑ i : Fin d, B i p * y i) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (B i p * B j p) * y i * y j := fun p => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have htot : Q2 * (∑ i : Fin d, ∑ j : Fin d, M i j * y i * y j) =
      (∑ i : Fin d, ∑ j : Fin d, E i j * y i * y j) +
      S * ∑ p : Fin d, (∑ i : Fin d, B i p * y i) ^ 2 := by
    rw [hBexp, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [E]; ring
  have hnn : 0 ≤ Q2 * (∑ i : Fin d, ∑ j : Fin d, M i j * y i * y j) := by linarith
  exact nonneg_of_mul_nonneg_right hnn hQ2

end Erdos36
