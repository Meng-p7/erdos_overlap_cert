/-
Copyright 2026 The Erdos36LowerBound Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos36LowerBound.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Discrete-to-Continuous Embedding for Erdős Problem #36

For any $N \ge 1$ and balanced partition $A \sqcup B = \{1, \dots, 2N\}$ with $|A| = |B| = N$,
we embed $(A, B)$ into step functions $f, g, h$ on $(-1, 1]$ and the continuous piecewise-linear
cross-correlation $\Lambda = f \star g$ on $[-2, 2]$.

All integral identities (moments, even bilinear forms, and Fourier inner products) are derived
purely via the 1D Fundamental Theorem of Calculus with zero Fubini or asymptotic error.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos36

/-! ### Partition Combinatorics & Reflection Symmetry -/

lemma overlap_le_card_left (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ A.card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · obtain ⟨-, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
    exact Prod.ext h (by omega)

lemma bddAbove_range_overlap (A B : Finset ℤ) : BddAbove (Set.range (Overlap A B)) := by
  refine ⟨A.card, ?_⟩
  rintro x ⟨k, rfl⟩
  exact overlap_le_card_left A B k

lemma overlap_le_maxOverlap (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ MaxOverlap A B :=
  le_ciSup (bddAbove_range_overlap A B) k

lemma maxOverlap_le_card_left (A B : Finset ℤ) : MaxOverlap A B ≤ A.card :=
  ciSup_le fun k => overlap_le_card_left A B k

lemma card_Icc_one_two_mul (N : ℕ) : (Finset.Icc (1 : ℤ) (2 * N)).card = 2 * N := by
  rw [Int.card_Icc]
  omega

lemma card_eq_of_partition {N : ℕ} {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) : A.card = N ∧ B.card = N := by
  have hsum : A.card + B.card = 2 * N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_Icc_one_two_mul]
  omega

lemma exists_partition_achieving_M (N : ℕ) :
    ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Finset.Icc (1 : ℤ) (2 * N) ∧
      A.card = B.card ∧ MaxOverlap A B = M N := by
  let S : Set ℕ := {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (_same_card : A.card = B.card)}
  have hne : S.Nonempty := by
    refine ⟨MaxOverlap (Finset.Icc (1 : ℤ) N) (Finset.Icc ((N : ℤ) + 1) (2 * N)),
      Finset.Icc 1 N, Finset.Icc ((N : ℤ) + 1) (2 * N), ?_, ?_, ?_, rfl⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    · ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    · simp only [Int.card_Icc]
      omega
  obtain ⟨A, B, hdisj, hunion, hcard, hEq⟩ := Nat.sInf_mem hne
  exact ⟨A, B, hdisj, hunion, hcard, hEq⟩

lemma M_le_self (N : ℕ) : M N ≤ N := by
  obtain ⟨A, B, hdisj, hunion, hcard, hEq⟩ := exists_partition_achieving_M N
  rw [← hEq]
  exact (maxOverlap_le_card_left A B).trans (card_eq_of_partition hdisj hunion hcard).1.le

/-- Discrete reflection $x \mapsto 2N + 1 - x$ on $\{1, \dots, 2N\}$. -/
def reflectSet (N : ℕ) (S : Finset ℤ) : Finset ℤ :=
  S.image (fun x => (2 * (N : ℤ) + 1) - x)

lemma reflect_involution (N : ℕ) : Function.Involutive (fun x : ℤ => (2 * (N : ℤ) + 1) - x) := by
  intro x; dsimp only; omega

lemma reflect_injective (N : ℕ) : Function.Injective (fun x : ℤ => (2 * (N : ℤ) + 1) - x) :=
  (reflect_involution N).injective

lemma reflect_partition {N : ℕ} {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    Disjoint (reflectSet N A) (reflectSet N B) ∧
      reflectSet N A ∪ reflectSet N B = Finset.Icc (1 : ℤ) (2 * N) ∧
      (reflectSet N A).card = (reflectSet N B).card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro y hyA hyB
    simp only [reflectSet, Finset.mem_image] at hyA hyB
    rcases hyA with ⟨x1, hx1, rfl⟩
    rcases hyB with ⟨x2, hx2, hxEq⟩
    have : x1 = x2 := by omega
    subst this
    exact Finset.disjoint_left.mp hdisj hx1 hx2
  · rw [reflectSet, reflectSet, ← Finset.image_union, hunion]
    ext y
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; omega
    · intro ⟨hy1, hy2⟩
      exact ⟨(2 * (N : ℤ) + 1) - y, ⟨by omega, by omega⟩, by omega⟩
  · rw [reflectSet, reflectSet, Finset.card_image_of_injective _ (reflect_injective N),
      Finset.card_image_of_injective _ (reflect_injective N), hcard]

lemma overlap_reflect (N : ℕ) (A B : Finset ℤ) (k : ℤ) :
    Overlap (reflectSet N A) (reflectSet N B) k = Overlap A B (-k) := by
  unfold Overlap
  refine Finset.card_bij (fun p _ => ((2 * (N : ℤ) + 1) - p.1, (2 * (N : ℤ) + 1) - p.2))
    ?_ ?_ ?_
  · rintro ⟨a', b'⟩ hp
    obtain ⟨hprod, hsub⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hprod
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · convert ha using 1; omega
    · convert hb using 1; omega
    · dsimp only at hsub ⊢; omega
  · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨a, b⟩ hp
    obtain ⟨hprod, hsub⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
    refine ⟨((2 * (N : ℤ) + 1) - a, (2 * (N : ℤ) + 1) - b), ?_, Prod.ext (by omega) (by omega)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
    · dsimp only at hsub ⊢; omega

lemma maxOverlap_reflect (N : ℕ) (A B : Finset ℤ) :
    MaxOverlap (reflectSet N A) (reflectSet N B) = MaxOverlap A B := by
  unfold MaxOverlap
  apply le_antisymm
  · refine ciSup_le fun k => ?_
    rw [overlap_reflect]
    exact le_ciSup (bddAbove_range_overlap A B) (-k)
  · refine ciSup_le fun k => ?_
    have h := overlap_reflect N A B (-k)
    rw [neg_neg] at h
    rw [← h]
    exact le_ciSup (bddAbove_range_overlap (reflectSet N A) (reflectSet N B)) (-k)

/-! ### Step Function & Tent Cross-Correlation Definitions -/

/-- Left endpoint $-1 + (j - 1)/N$ of cell $j \in \{1, \dots, 2N\}$. -/
noncomputable def cellLeft (N : ℕ) (j : ℤ) : ℝ := -1 + ((j - 1 : ℤ) : ℝ) / (N : ℝ)

/-- Right endpoint $-1 + j/N$ of cell $j \in \{1, \dots, 2N\}$. -/
noncomputable def cellRight (N : ℕ) (j : ℤ) : ℝ := -1 + (j : ℝ) / (N : ℝ)

/-- Half-open cell interval $I_j = (-1 + (j-1)/N, -1 + j/N]$. -/
noncomputable def cellInterval (N : ℕ) (j : ℤ) : Set ℝ := Set.Ioc (cellLeft N j) (cellRight N j)

lemma cellRight_eq_cellLeft_add (N : ℕ) (j : ℤ) :
    cellRight N j = cellLeft N j + 1 / (N : ℝ) := by
  unfold cellLeft cellRight
  push_cast
  ring

lemma cellLeft_sub_cellLeft (N : ℕ) (a b : ℤ) :
    cellLeft N a - cellLeft N b = ((a - b : ℤ) : ℝ) / (N : ℝ) := by
  unfold cellLeft
  push_cast
  ring

/-- Step function $f = \sum_{j \in A} \mathbf{1}_{I_j}$. -/
noncomputable def stepF (N : ℕ) (A : Finset ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ A, (cellInterval N j).indicator (fun _ => (1 : ℝ)) x

/-- Signed step function $h = \sum_{j \in A} \mathbf{1}_{I_j} - \sum_{j \in B} \mathbf{1}_{I_j}$. -/
noncomputable def stepH (N : ℕ) (A B : Finset ℤ) (x : ℝ) : ℝ :=
  stepF N A x - stepF N B x

/-- Triangular tent function $\Delta_N(u) = \max(0, 1/N - |u|)$. -/
noncomputable def tent (N : ℕ) (u : ℝ) : ℝ := max (0 : ℝ) (1 / (N : ℝ) - |u|)

/-- Cross-correlation $\Lambda(t) = \sum_{a \in A, b \in B} \Delta_N(t - (a-b)/N)$. -/
noncomputable def Lambda (N : ℕ) (A B : Finset ℤ) (t : ℝ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, tent N (t - ((a - b : ℤ) : ℝ) / (N : ℝ))

/-- Mean $\mu_f = \int_{-1}^1 x f(x)\,dx$. -/
noncomputable def muF (N : ℕ) (A : Finset ℤ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x * stepF N A x

/-! ### Elementary Properties of `Lambda` -/

lemma continuous_tent (N : ℕ) : Continuous (tent N) := by
  unfold tent
  fun_prop

lemma continuous_Lambda (N : ℕ) (A B : Finset ℤ) : Continuous (Lambda N A B) := by
  unfold Lambda
  have ht := continuous_tent N
  fun_prop

lemma Lambda_nonneg (N : ℕ) (A B : Finset ℤ) (t : ℝ) : 0 ≤ Lambda N A B t := by
  unfold Lambda tent
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _

lemma Lambda_eq_sum_overlap (N : ℕ) (A B : Finset ℤ) (t : ℝ) :
    Lambda N A B t =
      ∑ k ∈ (A.product B).image (fun p => p.1 - p.2),
        (Overlap A B k : ℝ) * tent N (t - (k : ℝ) / (N : ℝ)) := by
  unfold Lambda Overlap
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 - p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcongr : ∑ p ∈ (A ×ˢ B).filter (fun p => p.1 - p.2 = k),
      tent N (t - ((p.1 - p.2 : ℤ) : ℝ) / (N : ℝ)) =
      ∑ _p ∈ (A ×ˢ B).filter (fun p => p.1 - p.2 = k), tent N (t - (k : ℝ) / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma Lambda_le_maxOverlap_div {N : ℕ} (hN : 1 ≤ N) (A B : Finset ℤ) (t : ℝ) :
    Lambda N A B t ≤ (MaxOverlap A B : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by positivity
  rw [Lambda_eq_sum_overlap]
  let S := (A.product B).image (fun p => p.1 - p.2)
  let k0 : ℤ := ⌊(N : ℝ) * t⌋
  have hk0_le : (k0 : ℝ) ≤ (N : ℝ) * t := Int.floor_le _
  have hk0_lt : (N : ℝ) * t < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
  have hterm : ∀ k ∈ S,
      (Overlap A B k : ℝ) * tent N (t - (k : ℝ) / (N : ℝ)) ≤
        (MaxOverlap A B : ℝ) * tent N (t - (k : ℝ) / (N : ℝ)) := by
    intro k _
    gcongr
    · exact le_max_left _ _
    · exact Nat.cast_le.mpr (overlap_le_maxOverlap A B k)
  calc ∑ k ∈ S, (Overlap A B k : ℝ) * tent N (t - (k : ℝ) / (N : ℝ))
      ≤ ∑ k ∈ S, (MaxOverlap A B : ℝ) * tent N (t - (k : ℝ) / (N : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (MaxOverlap A B : ℝ) * ∑ k ∈ S, tent N (t - (k : ℝ) / (N : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (MaxOverlap A B : ℝ) * (1 / (N : ℝ)) := by
        gcongr
        have hzero : ∀ k ∈ S, k ≠ k0 → k ≠ k0 + 1 → tent N (t - (k : ℝ) / (N : ℝ)) = 0 := by
          intro k _ hne0 hne1
          unfold tent
          rw [max_eq_left_iff]
          have hge1 : (1 : ℝ) ≤ |(N : ℝ) * t - (k : ℝ)| := by
            rcases lt_or_gt_of_ne hne0 with hlt | hgt
            · have hk_le : (k : ℝ) ≤ (k0 : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
              rw [abs_of_nonneg (by linarith)]
              linarith
            · have hk_ge : (k0 : ℝ) + 2 ≤ (k : ℝ) := by
                have : k0 + 2 ≤ k := by omega
                exact_mod_cast this
              rw [abs_of_nonpos (by linarith)]
              linarith
          have habs : |t - (k : ℝ) / (N : ℝ)| = |(N : ℝ) * t - (k : ℝ)| / (N : ℝ) := by
            have : t - (k : ℝ) / (N : ℝ) = ((N : ℝ) * t - (k : ℝ)) / (N : ℝ) := by
              field_simp
            rw [this, abs_div, abs_of_pos hNpos]
          rw [habs]
          have : (1 : ℝ) / (N : ℝ) ≤ |(N : ℝ) * t - (k : ℝ)| / (N : ℝ) := by
            gcongr
          linarith
        have hsub : ∑ k ∈ S, tent N (t - (k : ℝ) / (N : ℝ)) ≤
            tent N (t - (k0 : ℝ) / (N : ℝ)) + tent N (t - ((k0 + 1 : ℤ) : ℝ) / (N : ℝ)) := by
          have hSsub : ∑ k ∈ S, tent N (t - (k : ℝ) / (N : ℝ)) ≤
              ∑ k ∈ S ∪ {k0, k0 + 1}, tent N (t - (k : ℝ) / (N : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun _ _ _ => le_max_left _ _)
          have hEq : ∑ k ∈ S ∪ {k0, k0 + 1}, tent N (t - (k : ℝ) / (N : ℝ)) =
              ∑ k ∈ ({k0, k0 + 1} : Finset ℤ), tent N (t - (k : ℝ) / (N : ℝ)) := by
            symm
            refine Finset.sum_subset Finset.subset_union_right ?_
            intro k hk hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with hkS | rfl | rfl
            · exact hzero k hkS hnot.1 hnot.2
            · exact absurd rfl hnot.1
            · exact absurd rfl hnot.2
          rw [hEq, Finset.sum_pair (by omega : k0 ≠ k0 + 1)] at hSsub
          exact hSsub
        have ht0 : tent N (t - (k0 : ℝ) / (N : ℝ)) = (1 - ((N : ℝ) * t - (k0 : ℝ))) / (N : ℝ) := by
          unfold tent
          have h1 : 0 ≤ t - (k0 : ℝ) / (N : ℝ) := by
            rw [sub_nonneg, div_le_iff₀ hNpos]; linarith
          rw [abs_of_nonneg h1]
          have h2 : 1 / (N : ℝ) - (t - (k0 : ℝ) / (N : ℝ)) =
              (1 - ((N : ℝ) * t - (k0 : ℝ))) / (N : ℝ) := by field_simp
          rw [h2, max_eq_right]
          exact div_nonneg (by linarith) hNpos.le
        have ht1 : tent N (t - ((k0 + 1 : ℤ) : ℝ) / (N : ℝ)) =
            ((N : ℝ) * t - (k0 : ℝ)) / (N : ℝ) := by
          unfold tent
          have h1 : t - ((k0 + 1 : ℤ) : ℝ) / (N : ℝ) ≤ 0 := by
            push_cast
            rw [sub_nonpos, le_div_iff₀ hNpos]; linarith
          rw [abs_of_nonpos h1]
          have h2 : 1 / (N : ℝ) - -(t - ((k0 + 1 : ℤ) : ℝ) / (N : ℝ)) =
              ((N : ℝ) * t - (k0 : ℝ)) / (N : ℝ) := by push_cast; field_simp; ring
          rw [h2, max_eq_right]
          exact div_nonneg (by linarith) hNpos.le
        have hsum_eq : (1 - ((N : ℝ) * t - (k0 : ℝ))) / (N : ℝ) +
            ((N : ℝ) * t - (k0 : ℝ)) / (N : ℝ) = 1 / (N : ℝ) := by ring
        linarith
    _ = (MaxOverlap A B : ℝ) / (N : ℝ) := by ring

lemma Lambda_eq_zero_of_abs_ge_two {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) {t : ℝ} (ht : 2 ≤ |t|) :
    Lambda N A B t = 0 := by
  have hNpos : (0 : ℝ) < N := by positivity
  unfold Lambda
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have ha' : a ∈ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.mem_union_left B ha
  have hb' : b ∈ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.mem_union_right A hb
  simp only [Finset.mem_Icc] at ha' hb'
  have hab : |((a - b : ℤ) : ℝ)| ≤ 2 * (N : ℝ) - 1 := by
    have h1 : -(2 * (N : ℤ) - 1) ≤ a - b := by omega
    have h2 : a - b ≤ 2 * (N : ℤ) - 1 := by omega
    rw [abs_le]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  unfold tent
  rw [max_eq_left_iff]
  have htri : |t| - |((a - b : ℤ) : ℝ) / (N : ℝ)| ≤ |t - ((a - b : ℤ) : ℝ) / (N : ℝ)| :=
    abs_sub_abs_le_abs_sub _ _
  have hdiv : |((a - b : ℤ) : ℝ) / (N : ℝ)| ≤ 2 - 1 / (N : ℝ) := by
    rw [abs_div, abs_of_pos hNpos]
    have : (2 * (N : ℝ) - 1) / (N : ℝ) = 2 - 1 / (N : ℝ) := by field_simp
    rw [← this]
    gcongr
  linarith

/-! ### 1D FTC Square-to-Tent Identity (Zero Fubini!) -/

/-- Exact 1D FTC proof of $\int_a^{a+h}\int_b^{b+h} \varphi(x - y)\,dy\,dx =
\int_{-2}^2 \varphi(t)\max(0, h - |t - (a-b)|)\,dt$. -/
lemma integral_square_sub_eq_tent (φ : ℝ → ℝ) (hφ : Continuous φ)
    {a b h : ℝ} (hh : 0 < h) (hlo : -2 ≤ a - b - h) (hhi : a - b + h ≤ 2) :
    ∫ x in a..(a + h), (∫ y in b..(b + h), φ (x - y)) =
      ∫ t in (-2 : ℝ)..2, φ t * max (0 : ℝ) (h - |t - (a - b)|) := by
  let Φ1 : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, φ t
  let Φ2 : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, Φ1 t
  have hΦ1_deriv : ∀ u, HasDerivAt Φ1 (φ u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 u)
      (hφ.stronglyMeasurableAtFilter volume (nhds u)) hφ.continuousAt
  have hΦ1_cont : Continuous Φ1 := continuous_iff_continuousAt.mpr fun u => (hΦ1_deriv u).continuousAt
  have hΦ2_deriv : ∀ u, HasDerivAt Φ2 (Φ1 u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hΦ1_cont.intervalIntegrable 0 u)
      (hΦ1_cont.stronglyMeasurableAtFilter volume (nhds u)) hΦ1_cont.continuousAt
  have hinner : ∀ x, ∫ y in b..(b + h), φ (x - y) = Φ1 (x - b) - Φ1 (x - b - h) := by
    intro x
    have hd : ∀ y ∈ Set.uIcc b (b + h), HasDerivAt (fun y => -Φ1 (x - y)) (φ (x - y)) y := by
      intro y _
      have h1 : HasDerivAt (fun y => x - y) (-1) y := by
        simpa using (hasDerivAt_const y x).fun_sub (hasDerivAt_id' y)
      have h2 := ((hΦ1_deriv (x - y)).comp y h1).fun_neg
      simpa [Function.comp_def] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hφ.comp (continuous_const.sub continuous_id)).intervalIntegrable b (b + h))]
    have : x - (b + h) = x - b - h := by ring
    rw [this]
    ring
  have hlhs : ∫ x in a..(a + h), (∫ y in b..(b + h), φ (x - y)) =
      Φ2 (a - b + h) - 2 * Φ2 (a - b) + Φ2 (a - b - h) := by
    simp_rw [hinner]
    have hd : ∀ x ∈ Set.uIcc a (a + h),
        HasDerivAt (fun x => Φ2 (x - b) - Φ2 (x - b - h)) (Φ1 (x - b) - Φ1 (x - b - h)) x := by
      intro x _
      have h1 : HasDerivAt (fun x => Φ2 (x - b)) (Φ1 (x - b)) x := by
        have := (hΦ2_deriv (x - b)).comp x ((hasDerivAt_id' x).sub_const b)
        simpa [Function.comp_def] using this
      have h2 : HasDerivAt (fun x => Φ2 (x - b - h)) (Φ1 (x - b - h)) x := by
        have := (hΦ2_deriv (x - b - h)).comp x (((hasDerivAt_id' x).sub_const b).sub_const h)
        simpa [Function.comp_def] using this
      exact h1.fun_sub h2
    have hint : IntervalIntegrable (fun x => Φ1 (x - b) - Φ1 (x - b - h)) volume a (a + h) :=
      ((hΦ1_cont.comp (continuous_id.sub continuous_const)).sub
        (hΦ1_cont.comp ((continuous_id.sub continuous_const).sub continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have e1 : a + h - b = a - b + h := by ring
    have e2 : a + h - b - h = a - b := by ring
    rw [e2, e1]
    ring
  let c := a - b
  let g : ℝ → ℝ := fun t => φ t * max (0 : ℝ) (h - |t - c|)
  have hg_cont : Continuous g := by
    refine hφ.mul (continuous_const.max (continuous_const.sub ?_))
    exact continuous_abs.comp (continuous_id.sub continuous_const)
  have hsplit1 : ∫ t in (-2 : ℝ)..2, g t =
      (∫ t in (-2 : ℝ)..(c - h), g t) + ∫ t in (c - h)..2, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ t in (c - h)..2, g t =
      (∫ t in (c - h)..c, g t) + ∫ t in c..2, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hsplit3 : ∫ t in c..2, g t =
      (∫ t in c..(c + h), g t) + ∫ t in (c + h)..2, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hzeroL : ∫ t in (-2 : ℝ)..(c - h), g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hlo] at ht
      change φ t * max 0 (h - |t - c|) = 0
      have : |t - c| = c - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
      rw [this, max_eq_left (by linarith [ht.2]), mul_zero]
  have hzeroR : ∫ t in (c + h)..2, g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hhi] at ht
      change φ t * max 0 (h - |t - c|) = 0
      have : |t - c| = t - c := abs_of_nonneg (by linarith [ht.1])
      rw [this, max_eq_left (by linarith [ht.1]), mul_zero]
  have hmidL : ∫ t in (c - h)..c, g t = h * Φ1 c - Φ2 c + Φ2 (c - h) := by
    have hcongr : ∫ t in (c - h)..c, g t = ∫ t in (c - h)..c, (t - (c - h)) * φ t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      change φ t * max 0 (h - |t - c|) = (t - (c - h)) * φ t
      have : |t - c| = c - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
      rw [this, max_eq_right (by linarith [ht.1])]; ring
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (c - h) c,
        HasDerivAt (fun t => (t - (c - h)) * Φ1 t - Φ2 t) ((t - (c - h)) * φ t) t := by
      intro t _
      have h1 := ((hasDerivAt_id' t).sub_const (c - h)).fun_mul (hΦ1_deriv t)
      have h2 := h1.fun_sub (hΦ2_deriv t)
      have hval : 1 * Φ1 t + (t - (c - h)) * φ t - Φ1 t = (t - (c - h)) * φ t := by ring
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_id.sub continuous_const).mul hφ).intervalIntegrable _ _)]
    ring
  have hmidR : ∫ t in c..(c + h), g t = Φ2 (c + h) - h * Φ1 c - Φ2 c := by
    have hcongr : ∫ t in c..(c + h), g t = ∫ t in c..(c + h), (c + h - t) * φ t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      change φ t * max 0 (h - |t - c|) = (c + h - t) * φ t
      have : |t - c| = t - c := abs_of_nonneg (by linarith [ht.1])
      rw [this, max_eq_right (by linarith [ht.2])]; ring
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc c (c + h),
        HasDerivAt (fun t => (c + h - t) * Φ1 t + Φ2 t) ((c + h - t) * φ t) t := by
      intro t _
      have h1 := ((hasDerivAt_const t (c + h)).fun_sub (hasDerivAt_id' t)).fun_mul (hΦ1_deriv t)
      have h2 := h1.fun_add (hΦ2_deriv t)
      have hval : (0 - 1) * Φ1 t + (c + h - t) * φ t + Φ1 t = (c + h - t) * φ t := by ring
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub continuous_id).mul hφ).intervalIntegrable _ _)]
    ring
  rw [hlhs, hsplit1, hsplit2, hsplit3, hzeroL, hzeroR, hmidL, hmidR]
  ring

/-! ### Step Function Integrals & Master Cross-Correlation Identity -/

lemma cell_subset_Icc {N : ℕ} (hN : 1 ≤ N) {j : ℤ} (hj : j ∈ Finset.Icc (1 : ℤ) (2 * N)) :
    (-1 : ℝ) ≤ cellLeft N j ∧ cellLeft N j ≤ cellRight N j ∧ cellRight N j ≤ 1 := by
  simp only [Finset.mem_Icc] at hj
  have hNpos : (0 : ℝ) < N := by positivity
  unfold cellLeft cellRight
  have h1 : (0 : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ j - 1 by omega)
  have h2 : ((j - 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show j - 1 ≤ j by omega)
  have h3 : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hj.2
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ ((j - 1 : ℤ) : ℝ) / (N : ℝ) := div_nonneg h1 hNpos.le
    linarith
  · gcongr
  · have : (j : ℝ) / (N : ℝ) ≤ 2 := (div_le_iff₀ hNpos).mpr (by linarith)
    linarith

lemma cellInterval_subset_Ioc {N : ℕ} (hN : 1 ≤ N) {j : ℤ}
    (hj : j ∈ Finset.Icc (1 : ℤ) (2 * N)) :
    cellInterval N j ⊆ Set.Ioc (-1 : ℝ) 1 := by
  obtain ⟨h1, _, h3⟩ := cell_subset_Icc hN hj
  intro x hx
  exact ⟨lt_of_le_of_lt h1 hx.1, hx.2.trans h3⟩

lemma pairwise_disjoint_cellInterval {N : ℕ} (hN : 1 ≤ N) {i j : ℤ} (hij : i ≠ j) :
    Disjoint (cellInterval N i) (cellInterval N j) := by
  have hNpos : (0 : ℝ) < N := by positivity
  rw [Set.disjoint_left]
  intro x hxi hxj
  unfold cellInterval cellLeft cellRight at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (i : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by exact_mod_cast (show i ≤ j - 1 by omega)
    have : -1 + (i : ℝ) / (N : ℝ) ≤ -1 + ((j - 1 : ℤ) : ℝ) / (N : ℝ) := by gcongr
    linarith [hxi.2, hxj.1]
  · have hle : (j : ℝ) ≤ ((i - 1 : ℤ) : ℝ) := by exact_mod_cast (show j ≤ i - 1 by omega)
    have : -1 + (j : ℝ) / (N : ℝ) ≤ -1 + ((i - 1 : ℤ) : ℝ) / (N : ℝ) := by gcongr
    linarith [hxj.2, hxi.1]

lemma sum_indicator_cells_eq_one {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Ioc (-1 : ℝ) 1) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (2 * N), (cellInterval N j).indicator (fun _ => (1 : ℝ)) x = 1 := by
  have hNpos : (0 : ℝ) < N := by positivity
  let j0 : ℤ := ⌈(N : ℝ) * (x + 1)⌉
  have hj0_ge : (1 : ℤ) ≤ j0 := by
    have hpos : (0 : ℝ) < (N : ℝ) * (x + 1) := mul_pos hNpos (by linarith [hx.1])
    have : (0 : ℤ) < j0 := Int.ceil_pos.mpr hpos
    omega
  have hj0_le : j0 ≤ 2 * (N : ℤ) := by
    refine Int.ceil_le.mpr ?_
    push_cast
    nlinarith [hx.2]
  have hj0_mem : j0 ∈ Finset.Icc (1 : ℤ) (2 * N) := Finset.mem_Icc.mpr ⟨hj0_ge, hj0_le⟩
  have hx_mem : x ∈ cellInterval N j0 := by
    unfold cellInterval cellLeft cellRight
    constructor
    · have hlt : (j0 : ℝ) < (N : ℝ) * (x + 1) + 1 := Int.ceil_lt_add_one _
      have hdiv : ((j0 - 1 : ℤ) : ℝ) / (N : ℝ) < x + 1 := by
        rw [div_lt_iff₀ hNpos]; push_cast; linarith
      linarith
    · have hle : (N : ℝ) * (x + 1) ≤ (j0 : ℝ) := Int.le_ceil _
      have hdiv : x + 1 ≤ (j0 : ℝ) / (N : ℝ) := (le_div_iff₀ hNpos).mpr (by linarith)
      linarith
  rw [Finset.sum_eq_single j0]
  · simp [hx_mem]
  · intro j _ hjne
    have hnot : x ∉ cellInterval N j :=
      Set.disjoint_left.mp (pairwise_disjoint_cellInterval hN hjne.symm) hx_mem
    simp [hnot]
  · intro hnot; exact absurd hj0_mem hnot

lemma stepF_add_stepF_eq_one {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    {x : ℝ} (hx : x ∈ Set.Ioc (-1 : ℝ) 1) :
    stepF N A x + stepF N B x = 1 := by
  unfold stepF
  rw [← Finset.sum_union hdisj, hunion]
  exact sum_indicator_cells_eq_one hN hx

lemma stepF_mem_zero_one {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ} (x : ℝ) :
    stepF N S x = 0 ∨ stepF N S x = 1 := by
  unfold stepF
  by_cases h : ∃ j ∈ S, x ∈ cellInterval N j
  · rcases h with ⟨j0, hj0, hxj0⟩
    right
    rw [Finset.sum_eq_single j0]
    · simp [hxj0]
    · intro j _ hjne
      have hnot : x ∉ cellInterval N j :=
        Set.disjoint_left.mp (pairwise_disjoint_cellInterval hN hjne.symm) hxj0
      simp [hnot]
    · intro hnot; exact absurd hj0 hnot
  · left
    push Not at h
    exact Finset.sum_eq_zero fun j hj => by simp [h j hj]

lemma stepH_sq_le_one {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) (x : ℝ) :
    (stepH N A B x) ^ 2 ≤ 1 := by
  unfold stepH
  by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
  · have hsum := stepF_add_stepF_eq_one hN hdisj hunion hx
    rcases stepF_mem_zero_one hN (S := A) x with h0 | h1
    · have : stepF N B x = 1 := by linarith
      rw [h0, this]; norm_num
    · have : stepF N B x = 0 := by linarith
      rw [h1, this]; norm_num
  · have hzero : ∀ S ⊆ Finset.Icc (1 : ℤ) (2 * N), stepF N S x = 0 := by
      intro S hS
      unfold stepF
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnot : x ∉ cellInterval N j := fun hxj => hx (cellInterval_subset_Ioc hN (hS hj) hxj)
      simp [hnot]
    have hA : stepF N A x = 0 := hzero A (hunion ▸ Finset.subset_union_left)
    have hB : stepF N B x = 0 := hzero B (hunion ▸ Finset.subset_union_right)
    rw [hA, hB]; norm_num

lemma intervalIntegrable_mul_indicator_cell (N : ℕ) (j : ℤ)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    IntervalIntegrable (fun x => ψ x * (cellInterval N j).indicator (fun _ => (1 : ℝ)) x)
      volume (-1) 1 := by
  have heq : (fun x => ψ x * (cellInterval N j).indicator (fun _ => (1 : ℝ)) x) =
      (cellInterval N j).indicator ψ := by
    ext x; by_cases hx : x ∈ cellInterval N j <;> simp [hx]
  rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (hψ.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc

lemma integral_mul_indicator_cell {N : ℕ} (hN : 1 ≤ N) {j : ℤ}
    (hj : j ∈ Finset.Icc (1 : ℤ) (2 * N)) (ψ : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, ψ x * (cellInterval N j).indicator (fun _ => (1 : ℝ)) x =
      ∫ x in (cellLeft N j)..(cellRight N j), ψ x := by
  obtain ⟨_, h2, _⟩ := cell_subset_Icc hN hj
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_of_le h2]
  have heq : (fun x => ψ x * (cellInterval N j).indicator (fun _ => (1 : ℝ)) x) =
      fun x => (cellInterval N j).indicator ψ x := by
    ext x; by_cases hx : x ∈ cellInterval N j <;> simp [hx]
  have hsub := cellInterval_subset_Ioc hN hj
  rw [heq]
  unfold cellInterval at hsub ⊢
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]

lemma intervalIntegrable_mul_stepF (N : ℕ) (S : Finset ℤ)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    IntervalIntegrable (fun x => ψ x * stepF N S x) volume (-1) 1 := by
  have hsum := IntervalIntegrable.sum S fun j _ => intervalIntegrable_mul_indicator_cell N j ψ hψ
  have heq : (∑ j ∈ S, fun x => ψ x * (cellInterval N j).indicator (fun _ => (1 : ℝ)) x) =
      fun x => ψ x * stepF N S x := by
    ext x; simp only [Finset.sum_apply]; unfold stepF; rw [Finset.mul_sum]
  rwa [heq] at hsum

lemma integral_mul_stepF {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc (1 : ℤ) (2 * N)) (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    ∫ x in (-1 : ℝ)..1, ψ x * stepF N S x =
      ∑ j ∈ S, ∫ x in (cellLeft N j)..(cellRight N j), ψ x := by
  have heq : (fun x => ψ x * stepF N S x) =
      fun x => ∑ j ∈ S, ψ x * (cellInterval N j).indicator (fun _ => (1 : ℝ)) x := by
    ext x; unfold stepF; rw [Finset.mul_sum]
  rw [heq, intervalIntegral.integral_finsetSum fun j _ =>
    intervalIntegrable_mul_indicator_cell N j ψ hψ]
  exact Finset.sum_congr rfl fun j hj => integral_mul_indicator_cell hN (hS hj) ψ

lemma intervalIntegrable_mul_stepH (N : ℕ) (A B : Finset ℤ)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    IntervalIntegrable (fun x => ψ x * stepH N A B x) volume (-1) 1 := by
  have heq : (fun x => ψ x * stepH N A B x) = fun x => ψ x * stepF N A x - ψ x * stepF N B x := by
    ext x; unfold stepH; ring
  rw [heq]
  exact (intervalIntegrable_mul_stepF N A ψ hψ).sub (intervalIntegrable_mul_stepF N B ψ hψ)

lemma measurable_stepF (N : ℕ) (S : Finset ℤ) : Measurable (stepF N S) := by
  unfold stepF
  exact Finset.measurable_sum S fun j _ => measurable_const.indicator measurableSet_Ioc

lemma measurable_stepH (N : ℕ) (A B : Finset ℤ) : Measurable (stepH N A B) :=
  (measurable_stepF N A).sub (measurable_stepF N B)

lemma integral_stepF_eq_one {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc (1 : ℤ) (2 * N)) (hcard : S.card = N) :
    ∫ x in (-1 : ℝ)..1, stepF N S x = 1 := by
  have h1 : (fun x => stepF N S x) = fun x => (1 : ℝ) * stepF N S x := by ext x; ring
  rw [h1, integral_mul_stepF hN hS (fun _ => (1 : ℝ)) continuous_const]
  simp_rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, cellRight_eq_cellLeft_add,
    add_sub_cancel_left]
  rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hNne : (N : ℝ) ≠ 0 := by positivity
  field_simp

lemma integral_stepH_eq_zero {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    ∫ x in (-1 : ℝ)..1, stepH N A B x = 0 := by
  obtain ⟨hA, hB⟩ := card_eq_of_partition hdisj hunion hcard
  have h1A := intervalIntegrable_mul_stepF N A (fun _ => (1 : ℝ)) continuous_const
  have h1B := intervalIntegrable_mul_stepF N B (fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul] at h1A h1B
  unfold stepH
  rw [intervalIntegral.integral_sub h1A h1B,
    integral_stepF_eq_one hN (hunion ▸ Finset.subset_union_left) hA,
    integral_stepF_eq_one hN (hunion ▸ Finset.subset_union_right) hB, sub_self]

lemma integral_x_mul_stepH {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) :
    ∫ x in (-1 : ℝ)..1, x * stepH N A B x = 2 * muF N A := by
  have hA := intervalIntegrable_mul_stepF N A (fun x => x) continuous_id
  have hB := intervalIntegrable_mul_stepF N B (fun x => x) continuous_id
  have hsum_zero : ∫ x in (-1 : ℝ)..1, (x * stepF N A x + x * stepF N B x) = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcongr : Set.EqOn (fun x => x * stepF N A x + x * stepF N B x) (fun x => x) (Set.Ioc (-1) 1) := by
      intro x hx; dsimp only; rw [← mul_add, stepF_add_stepF_eq_one hN hdisj hunion hx, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
    norm_num
  have hadd := intervalIntegral.integral_add hA hB
  have hsub := intervalIntegral.integral_sub hA hB
  have heq : (fun x => x * stepH N A B x) = fun x => x * stepF N A x - x * stepF N B x := by
    ext x; unfold stepH; ring
  rw [heq, hsub]
  unfold muF
  linarith

lemma muF_eq_sum {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc (1 : ℤ) (2 * N)) :
    muF N S = ∑ j ∈ S, (2 * (j : ℝ) - 1 - 2 * (N : ℝ)) / (2 * (N : ℝ) ^ 2) := by
  unfold muF
  rw [integral_mul_stepF hN hS (fun x => x) continuous_id]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hNne : (N : ℝ) ≠ 0 := by positivity
  rw [integral_id]
  unfold cellLeft cellRight
  push_cast
  field_simp
  ring

lemma muF_reflect {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) :
    muF N (reflectSet N A) = -muF N A := by
  have hA : A ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.subset_union_left
  have hAr : reflectSet N A ⊆ Finset.Icc (1 : ℤ) (2 * N) := by
    intro y hy
    simp only [reflectSet, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hx' := Finset.mem_Icc.mp (hA hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [muF_eq_sum hN hAr, muF_eq_sum hN hA, reflectSet,
    Finset.sum_image (fun x _ y _ h => reflect_injective N h), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **Master Cross-Correlation Identity**: for every continuous $\varphi : \mathbb{R} \to \mathbb{R}$,
$\int_{-2}^2 \varphi(t)\Lambda(t)\,dt = \sum_{a \in A}\sum_{b \in B}\int_{I_a}\int_{I_b}\varphi(x-y)\,dy\,dx$. -/
lemma integral_mul_Lambda_eq_sum {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ t in (-2 : ℝ)..2, φ t * Lambda N A B t =
      ∑ a ∈ A, ∑ b ∈ B, ∫ x in (cellLeft N a)..(cellRight N a),
        (∫ y in (cellLeft N b)..(cellRight N b), φ (x - y)) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hA : A ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.subset_union_left
  have hB : B ⊆ Finset.Icc (1 : ℤ) (2 * N) := hunion ▸ Finset.subset_union_right
  have ht := continuous_tent N
  have heq : (fun t => φ t * Lambda N A B t) =
      fun t => ∑ a ∈ A, ∑ b ∈ B, φ t * tent N (t - ((a - b : ℤ) : ℝ) / (N : ℝ)) := by
    ext t; unfold Lambda; simp_rw [Finset.mul_sum]
  rw [heq, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have ha' := Finset.mem_Icc.mp (hA ha)
      have hb' := Finset.mem_Icc.mp (hB hb)
      have hlo : -2 ≤ cellLeft N a - cellLeft N b - 1 / (N : ℝ) := by
        rw [cellLeft_sub_cellLeft]
        have h1 : (-(2 * (N : ℤ) - 1) : ℤ) ≤ a - b := by omega
        have h1r : -(2 * (N : ℝ) - 1) ≤ ((a - b : ℤ) : ℝ) := by exact_mod_cast h1
        have hdiv : (-2 * (N : ℝ) + 1) / (N : ℝ) ≤ ((a - b : ℤ) : ℝ) / (N : ℝ) := by gcongr; linarith
        have : (-2 * (N : ℝ) + 1) / (N : ℝ) = -2 + 1 / (N : ℝ) := by field_simp
        linarith
      have hhi : cellLeft N a - cellLeft N b + 1 / (N : ℝ) ≤ 2 := by
        rw [cellLeft_sub_cellLeft]
        have h2 : a - b ≤ 2 * (N : ℤ) - 1 := by omega
        have h2r : ((a - b : ℤ) : ℝ) ≤ 2 * (N : ℝ) - 1 := by exact_mod_cast h2
        have hdiv : ((a - b : ℤ) : ℝ) / (N : ℝ) ≤ (2 * (N : ℝ) - 1) / (N : ℝ) := by gcongr
        have : (2 * (N : ℝ) - 1) / (N : ℝ) = 2 - 1 / (N : ℝ) := by field_simp
        linarith
      rw [cellRight_eq_cellLeft_add, cellRight_eq_cellLeft_add,
        integral_square_sub_eq_tent φ hφ (by positivity : (0 : ℝ) < 1 / (N : ℝ)) hlo hhi,
        cellLeft_sub_cellLeft]
      rfl
    · intro b _
      have hc : Continuous (fun t => φ t * tent N (t - ((a - b : ℤ) : ℝ) / (N : ℝ))) := by fun_prop
      exact hc.intervalIntegrable _ _
  · intro a _
    have hc : Continuous (fun t => ∑ b ∈ B, φ t * tent N (t - ((a - b : ℤ) : ℝ) / (N : ℝ))) := by
      fun_prop
    exact hc.intervalIntegrable _ _

/-- Product-kernel specialization: when $\varphi(x - y) = u(x) v(y)$, the double sum factors. -/
lemma integral_mul_Lambda_of_prod {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (φ u v : ℝ → ℝ) (hφ : Continuous φ) (hu : Continuous u) (hv : Continuous v)
    (hsplit : ∀ x y, φ (x - y) = u x * v y) :
    ∫ t in (-2 : ℝ)..2, φ t * Lambda N A B t =
      (∫ x in (-1 : ℝ)..1, u x * stepF N A x) * (∫ y in (-1 : ℝ)..1, v y * stepF N B y) := by
  rw [integral_mul_Lambda_eq_sum hN hunion φ hφ,
    integral_mul_stepF hN (hunion ▸ Finset.subset_union_left) u hu,
    integral_mul_stepF hN (hunion ▸ Finset.subset_union_right) v hv,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp_rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-! ### Exact Moment Identities for `Lambda` -/

lemma integral_Lambda_eq_one {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    ∫ t in (-2 : ℝ)..2, Lambda N A B t = 1 := by
  obtain ⟨hA, hB⟩ := card_eq_of_partition hdisj hunion hcard
  have h := integral_mul_Lambda_of_prod hN hunion (fun _ => 1) (fun _ => 1) (fun _ => 1)
    continuous_const continuous_const continuous_const (fun _ _ => by ring)
  simp only [one_mul] at h
  rw [h, integral_stepF_eq_one hN (hunion ▸ Finset.subset_union_left) hA,
    integral_stepF_eq_one hN (hunion ▸ Finset.subset_union_right) hB, mul_one]

lemma integral_t_mul_Lambda {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    ∫ t in (-2 : ℝ)..2, t * Lambda N A B t = 2 * muF N A := by
  obtain ⟨hA, hB⟩ := card_eq_of_partition hdisj hunion hcard
  rw [integral_mul_Lambda_eq_sum hN hunion (fun t => t) continuous_id]
  have hfactor : ∀ a b,
      ∫ x in (cellLeft N a)..(cellRight N a), (∫ y in (cellLeft N b)..(cellRight N b), (x - y)) =
        (∫ x in (cellLeft N a)..(cellRight N a), x) * (∫ y in (cellLeft N b)..(cellRight N b), (1 : ℝ)) -
        (∫ x in (cellLeft N a)..(cellRight N a), (1 : ℝ)) * (∫ y in (cellLeft N b)..(cellRight N b), y) := by
    intro a b
    have hinner : ∀ x, ∫ y in (cellLeft N b)..(cellRight N b), (x - y) =
        x * (∫ y in (cellLeft N b)..(cellRight N b), (1 : ℝ)) -
        (∫ y in (cellLeft N b)..(cellRight N b), y) := by
      intro x
      have hcy : Continuous (fun y : ℝ => y) := continuous_id
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hcy.intervalIntegrable _ _)]
      simp [intervalIntegral.integral_const]; ring
    simp_rw [hinner]
    have hi1 : IntervalIntegrable (fun x => x * ∫ y in (cellLeft N b)..(cellRight N b), (1 : ℝ))
        volume (cellLeft N a) (cellRight N a) := by
      have hc : Continuous (fun x => x * ∫ y in (cellLeft N b)..(cellRight N b), (1 : ℝ)) := by fun_prop
      exact hc.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const]
    simp [intervalIntegral.integral_const, mul_comm]; ring
  simp_rw [hfactor, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
  rw [← integral_mul_stepF hN (hunion ▸ Finset.subset_union_left) (fun x => x) continuous_id,
    ← integral_mul_stepF hN (hunion ▸ Finset.subset_union_right) (fun _ => 1) continuous_const,
    ← integral_mul_stepF hN (hunion ▸ Finset.subset_union_left) (fun _ => 1) continuous_const,
    ← integral_mul_stepF hN (hunion ▸ Finset.subset_union_right) (fun x => x) continuous_id]
  simp only [one_mul]
  rw [integral_stepF_eq_one hN (hunion ▸ Finset.subset_union_left) hA,
    integral_stepF_eq_one hN (hunion ▸ Finset.subset_union_right) hB, mul_one, one_mul]
  have hsum_zero : (∫ x in (-1 : ℝ)..1, x * stepF N A x) + (∫ x in (-1 : ℝ)..1, x * stepF N B x) = 0 := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_mul_stepF N A (fun x => x) continuous_id)
      (intervalIntegrable_mul_stepF N B (fun x => x) continuous_id),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcongr : Set.EqOn (fun x => x * stepF N A x + x * stepF N B x) (fun x => x) (Set.Ioc (-1) 1) := by
      intro x hx; dsimp only; rw [← mul_add, stepF_add_stepF_eq_one hN hdisj hunion hx, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
    norm_num
  unfold muF
  linarith

lemma integral_t_sq_mul_Lambda {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    ∫ t in (-2 : ℝ)..2, t ^ 2 * Lambda N A B t = 2 / 3 + 2 * (muF N A) ^ 2 := by
  obtain ⟨hA, hB⟩ := card_eq_of_partition hdisj hunion hcard
  rw [integral_mul_Lambda_eq_sum hN hunion (fun t => t ^ 2) (continuous_pow 2)]
  have hfactor : ∀ a b,
      ∫ x in (cellLeft N a)..(cellRight N a), (∫ y in (cellLeft N b)..(cellRight N b), (x - y) ^ 2) =
        (∫ x in (cellLeft N a)..(cellRight N a), x ^ 2) * (∫ y in (cellLeft N b)..(cellRight N b), (1 : ℝ)) -
        2 * ((∫ x in (cellLeft N a)..(cellRight N a), x) * (∫ y in (cellLeft N b)..(cellRight N b), y)) +
        (∫ x in (cellLeft N a)..(cellRight N a), (1 : ℝ)) * (∫ y in (cellLeft N b)..(cellRight N b), y ^ 2) := by
    intro a b
    have hinner : ∀ x, ∫ y in (cellLeft N b)..(cellRight N b), (x - y) ^ 2 =
        x ^ 2 * (∫ y in (cellLeft N b)..(cellRight N b), (1 : ℝ)) -
        2 * x * (∫ y in (cellLeft N b)..(cellRight N b), y) +
        (∫ y in (cellLeft N b)..(cellRight N b), y ^ 2) := by
      intro x
      have hexp : (fun y => (x - y) ^ 2) = fun y => (x ^ 2 - 2 * x * y) + y ^ 2 := by
        ext y; ring
      have hc1 : Continuous (fun y : ℝ => x ^ 2 - 2 * x * y) := by fun_prop
      have hc2 : Continuous (fun y : ℝ => 2 * x * y) := by fun_prop
      rw [hexp, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        ((continuous_pow 2).intervalIntegrable _ _),
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      simp [intervalIntegral.integral_const]; ring
    simp_rw [hinner]
    set c1 := ∫ y in (cellLeft N b)..(cellRight N b), (1 : ℝ)
    set cy := ∫ y in (cellLeft N b)..(cellRight N b), y
    set cy2 := ∫ y in (cellLeft N b)..(cellRight N b), y ^ 2
    have hc1 : Continuous (fun x : ℝ => x ^ 2 * c1 - 2 * x * cy) := by fun_prop
    have hc2 : Continuous (fun x : ℝ => x ^ 2 * c1) := by fun_prop
    have hc3 : Continuous (fun x : ℝ => 2 * x * cy) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hc2.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  simp_rw [hfactor, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [← integral_mul_stepF hN (hunion ▸ Finset.subset_union_left) (fun x => x ^ 2) (continuous_pow 2),
    ← integral_mul_stepF hN (hunion ▸ Finset.subset_union_right) (fun _ => 1) continuous_const,
    ← integral_mul_stepF hN (hunion ▸ Finset.subset_union_left) (fun x => x) continuous_id,
    ← integral_mul_stepF hN (hunion ▸ Finset.subset_union_right) (fun x => x) continuous_id,
    ← integral_mul_stepF hN (hunion ▸ Finset.subset_union_left) (fun _ => 1) continuous_const,
    ← integral_mul_stepF hN (hunion ▸ Finset.subset_union_right) (fun x => x ^ 2) (continuous_pow 2)]
  simp only [one_mul]
  rw [integral_stepF_eq_one hN (hunion ▸ Finset.subset_union_left) hA,
    integral_stepF_eq_one hN (hunion ▸ Finset.subset_union_right) hB, mul_one, one_mul]
  have hsum_x : (∫ x in (-1 : ℝ)..1, x * stepF N A x) + (∫ x in (-1 : ℝ)..1, x * stepF N B x) = 0 := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_mul_stepF N A (fun x => x) continuous_id)
      (intervalIntegrable_mul_stepF N B (fun x => x) continuous_id),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcongr : Set.EqOn (fun x => x * stepF N A x + x * stepF N B x) (fun x => x) (Set.Ioc (-1) 1) := by
      intro x hx; dsimp only; rw [← mul_add, stepF_add_stepF_eq_one hN hdisj hunion hx, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
    norm_num
  have hsum_x2 : (∫ x in (-1 : ℝ)..1, x ^ 2 * stepF N A x) + (∫ x in (-1 : ℝ)..1, x ^ 2 * stepF N B x) = 2 / 3 := by
    rw [← intervalIntegral.integral_add
      (intervalIntegrable_mul_stepF N A (fun x => x ^ 2) (continuous_pow 2))
      (intervalIntegrable_mul_stepF N B (fun x => x ^ 2) (continuous_pow 2)),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcongr : Set.EqOn (fun x => x ^ 2 * stepF N A x + x ^ 2 * stepF N B x) (fun x => x ^ 2) (Set.Ioc (-1) 1) := by
      intro x hx; dsimp only; rw [← mul_add, stepF_add_stepF_eq_one hN hdisj hunion hx, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
    norm_num
  have hBmu : ∫ x in (-1 : ℝ)..1, x * stepF N B x = -muF N A := by
    unfold muF; linarith
  have hAmu : ∫ x in (-1 : ℝ)..1, x * stepF N A x = muF N A := rfl
  rw [hAmu, hBmu]
  linarith


end Erdos36
