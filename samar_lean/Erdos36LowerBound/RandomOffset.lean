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

public import Erdos36LowerBound.Embedding
public import Erdos36LowerBound.CutsAndSubadd
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Finite-$N$ Random-Offset Cell-Average Embedding & Rational Variance Bound

For any integer $N \ge 1$, balanced partition $A \sqcup B = \{1, \dots, 2N\}$, and grid size
$n \ge 2$ ($\Delta = 2/n$), we define the shifted bin averages $f_i(u), g_i(u), z_i(u)$ ($0 \le i \le n$)
for $u \in [0, 1]$ and establish with zero Fubini and zero $\pi$:

1. Pointwise & sum identities: $f_i(u) + g_i(u) = c_i(u)$, $|z_i(u)| \le c_i(u)$,
   $|z_0(u) \pm z_n(u)| \le 1$, and $\sum_{i=0}^n z_i(u) = 0$.
2. Exact tent-overlap identity for every lag $d \in \{-n, \dots, n\}$:
   $\frac{2}{n} \sum_{k - i = d} \int_0^1 4 f_i(u) g_k(u)\,du = 4 \int_{-2}^2 T_d(t) \Lambda(t)\,dt$.
3. Exact Bernoulli subadditivity on `overlapLag`:
   `overlapLag N n A B j + overlapLag N n A B (-j) ≤ 6 * j * overlapLag N n A B 0`.
4. Pure-rational periodic variance bound ($C = 2/3$, zero $\pi$):
   $\int_0^1 (\hat{h}(u) - h_{\mathrm{lin}})^2\,du \le \frac{2}{3 n^2}\left(1 - \frac{1}{n}\int_0^1 \big((z_0 + z_n)^2 + \sum_{i=1}^{n-1} z_i^2\big)\,du\right)$.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos36

/-! ### 1. Cell Ramp Antiderivative & Piecewise-Linear Identities -/

/-- Continuous ramp antiderivative of $\mathbf{1}_{(\alpha, \alpha + h]}$:
$\mathrm{ramp}(h, \alpha, x) = \max(0, x - \alpha) - \max(0, x - \alpha - h)$. -/
def ramp (h α x : ℝ) : ℝ := max 0 (x - α) - max 0 (x - α - h)

lemma continuous_ramp (h α : ℝ) : Continuous (ramp h α) := by
  unfold ramp
  fun_prop

lemma ramp_eq_zero_of_le {h α x : ℝ} (hh : 0 ≤ h) (hx : x ≤ α) : ramp h α x = 0 := by
  unfold ramp
  rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self]

lemma ramp_eq_h_of_ge {h α x : ℝ} (hh : 0 ≤ h) (hx : α + h ≤ x) : ramp h α x = h := by
  unfold ramp
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

lemma integral_indicator_Ioc_eq_ramp_sub {α h a b : ℝ} (hh : 0 ≤ h) (hab : a ≤ b) :
    ∫ x in a..b, (Set.Ioc α (α + h)).indicator (fun _ => (1 : ℝ)) x =
      ramp h α b - ramp h α a := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioc,
    Set.inter_comm, Set.Ioc_inter_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc]
  unfold ramp
  rcases le_total b α with hbα | hαb
  · have h1 : min (α + h) b = b := min_eq_right (by linarith)
    have h2 : max α a = α := max_eq_left (by linarith)
    rw [h1, h2, max_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rcases le_total a α with haα | hαa
    · have h2 : max α a = α := max_eq_left haα
      rw [h2, max_eq_left (by linarith : a - α ≤ 0), max_eq_left (by linarith : a - α - h ≤ 0)]
      rcases le_total b (α + h) with hbh | hhb
      · rw [min_eq_right hbh, max_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_left (by linarith)]
        ring
      · rw [min_eq_left hhb, max_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
    · have h2 : max α a = a := max_eq_right hαa
      rw [h2]
      rcases le_total (α + h) a with hha | hah
      · rw [min_eq_left (hha.trans hab), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rcases le_total b (α + h) with hbh | hhb
        · rw [min_eq_right hbh, max_eq_left (by linarith),
            max_eq_right (by linarith), max_eq_left (by linarith),
            max_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        · rw [min_eq_left hhb, max_eq_left (by linarith),
            max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_left (by linarith)]
          ring

/-! ### 2. Shifted Bin Definitions & Pointwise Bounds -/

noncomputable def binLeft (n : ℕ) (i : ℕ) (u : ℝ) : ℝ :=
  -1 + ((i : ℝ) - 1 + u) * (2 / (n : ℝ))

noncomputable def binRight (n : ℕ) (i : ℕ) (u : ℝ) : ℝ :=
  -1 + ((i : ℝ) + u) * (2 / (n : ℝ))

lemma binRight_eq_binLeft_add (n : ℕ) (i : ℕ) (u : ℝ) :
    binRight n i u = binLeft n i u + 2 / (n : ℝ) := by
  unfold binLeft binRight; ring

lemma binLeft_succ (n : ℕ) (i : ℕ) (u : ℝ) :
    binLeft n (i + 1) u = binRight n i u := by
  unfold binLeft binRight; push_cast; ring

lemma binLeft_le_binRight {n : ℕ} (hn : 1 ≤ n) (i : ℕ) (u : ℝ) :
    binLeft n i u ≤ binRight n i u := by
  rw [binRight_eq_binLeft_add]
  have : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
  linarith

noncomputable def binF (N n : ℕ) (A : Finset ℤ) (i : ℕ) (u : ℝ) : ℝ :=
  ((n : ℝ) / 2) * ∫ x in (binLeft n i u)..(binRight n i u), stepF N A x

noncomputable def binG (N n : ℕ) (B : Finset ℤ) (i : ℕ) (u : ℝ) : ℝ :=
  ((n : ℝ) / 2) * ∫ x in (binLeft n i u)..(binRight n i u), stepF N B x

lemma binG_eq_binF (N n : ℕ) (B : Finset ℤ) (i : ℕ) (u : ℝ) :
    binG N n B i u = binF N n B i u := rfl

noncomputable def binZ (N n : ℕ) (A B : Finset ℤ) (i : ℕ) (u : ℝ) : ℝ :=
  binF N n A i u - binG N n B i u

noncomputable def deltaU (u : ℝ) : ℝ := 1 / 2 - u

noncomputable def binC (n : ℕ) (i : ℕ) (u : ℝ) : ℝ :=
  if i = 0 then u else if i = n then 1 - u else 1

/-- Continuous antiderivative of `stepF N S` via `ramp`. -/
noncomputable def stepFAntideriv (N : ℕ) (S : Finset ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ S, ramp (1 / (N : ℝ)) (cellLeft N j) x

lemma continuous_stepFAntideriv (N : ℕ) (S : Finset ℤ) : Continuous (stepFAntideriv N S) := by
  unfold stepFAntideriv
  have hc : ∀ j, Continuous (ramp (1 / (N : ℝ)) (cellLeft N j)) := fun j => continuous_ramp _ _
  fun_prop

lemma integral_stepF_eq_antideriv_sub {N : ℕ} (hN : 1 ≤ N) (S : Finset ℤ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, stepF N S x = stepFAntideriv N S b - stepFAntideriv N S a := by
  unfold stepF stepFAntideriv
  have hint : ∀ j ∈ S, IntervalIntegrable ((cellInterval N j).indicator (fun _ => (1 : ℝ))) volume a b := by
    intro j _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrableOn_const (by simp)).indicator measurableSet_Ioc
  rw [intervalIntegral.integral_finsetSum hint, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cellInterval
  rw [cellRight_eq_cellLeft_add]
  exact integral_indicator_Ioc_eq_ramp_sub (by positivity) hab

lemma continuous_binF {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (S : Finset ℤ) (i : ℕ) :
    Continuous (binF N n S i) := by
  have heq : binF N n S i = fun u => ((n : ℝ) / 2) *
      (stepFAntideriv N S (binRight n i u) - stepFAntideriv N S (binLeft n i u)) := by
    ext u; unfold binF; rw [integral_stepF_eq_antideriv_sub hN S (binLeft_le_binRight hn i u)]
  rw [heq]
  have hc := continuous_stepFAntideriv N S
  unfold binLeft binRight
  fun_prop

lemma continuous_binZ {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (A B : Finset ℤ) (i : ℕ) :
    Continuous (binZ N n A B i) :=
  (continuous_binF hN hn A i).sub (continuous_binF hN hn B i)

lemma binF_nonneg {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (S : Finset ℤ) (i : ℕ) (u : ℝ) :
    0 ≤ binF N n S i u := by
  unfold binF
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (binLeft_le_binRight hn i u) fun x _ => ?_
  rcases stepF_mem_zero_one hN (S := S) x with h0 | h1 <;> linarith

lemma stepF_add_stepF_eq_indicator {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) (x : ℝ) :
    stepF N A x + stepF N B x = (Set.Ioc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    exact stepF_add_stepF_eq_one hN hdisj hunion hx
  · rw [Set.indicator_of_notMem hx]
    have hz : ∀ S ⊆ Finset.Icc (1 : ℤ) (2 * N), stepF N S x = 0 := by
      intro S hS; unfold stepF
      exact Finset.sum_eq_zero fun j hj => by
        have hnot : x ∉ cellInterval N j := fun hxj => hx (cellInterval_subset_Ioc hN (hS hj) hxj)
        simp [hnot]
    rw [hz A (hunion ▸ Finset.subset_union_left), hz B (hunion ▸ Finset.subset_union_right), add_zero]

lemma binF_add_binG_eq_binC {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    {i : ℕ} (hi : i ≤ n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    binF N n A i u + binG N n B i u = binC n i u := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hab := binLeft_le_binRight hn1 i u
  have hintS : ∀ S : Finset ℤ, IntervalIntegrable (stepF N S) volume (binLeft n i u) (binRight n i u) := by
    intro S
    have hsum := IntervalIntegrable.sum (μ := volume) (f := fun j => (cellInterval N j).indicator (fun _ => (1 : ℝ))) S
      fun j _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        ((integrableOn_const (by simp)).indicator measurableSet_Ioc)
    convert hsum using 1
    ext x; simp [stepF]
  have hintA := hintS A
  have hintB := hintS B
  unfold binF binG
  rw [← mul_add, ← intervalIntegral.integral_add hintA hintB]
  have hcongr : (fun x => stepF N A x + stepF N B x) =
      (Set.Ioc (-1 : ℝ) (1 : ℝ)).indicator (fun _ => (1 : ℝ)) := by
    ext x; exact stepF_add_stepF_eq_indicator hN hdisj hunion x
  have hIoc : Set.Ioc (-1 : ℝ) (1 : ℝ) = Set.Ioc (-1 : ℝ) (-1 + 2) := by norm_num
  rw [hcongr, hIoc, integral_indicator_Ioc_eq_ramp_sub (by norm_num : (0 : ℝ) ≤ 2) hab]
  unfold ramp binC binLeft binRight
  have hΔ_pos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  have hΔ_le1 : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  have hsub1 : ∀ y : ℝ, -1 + y - -1 = y := fun y => by ring
  simp_rw [hsub1]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, Nat.cast_zero, zero_sub, zero_add]
    have hL : (-1 + u) * (2 / (n : ℝ)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hΔ_pos.le
    have hR0 : 0 ≤ u * (2 / (n : ℝ)) := mul_nonneg hu0 hΔ_pos.le
    have hR2 : u * (2 / (n : ℝ)) - 2 ≤ 0 := by nlinarith
    rw [max_eq_right hR0, max_eq_left hR2, max_eq_left hL, max_eq_left (by linarith)]
    field_simp; ring
  · by_cases hin : i = n
    · subst hin
      simp only [hi0, ↓reduceIte]
      have hn_ge2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hn
      have hL0 : 0 ≤ ((i : ℝ) - 1 + u) * (2 / (i : ℝ)) := mul_nonneg (by linarith) hΔ_pos.le
      have hL2 : ((i : ℝ) - 1 + u) * (2 / (i : ℝ)) - 2 ≤ 0 := by
        have : ((i : ℝ) - 1 + u) * (2 / (i : ℝ)) = 2 - (1 - u) * (2 / (i : ℝ)) := by field_simp; ring
        have hnn : 0 ≤ (1 - u) * (2 / (i : ℝ)) := mul_nonneg (by linarith) hΔ_pos.le
        linarith
      have hR2 : 0 ≤ ((i : ℝ) + u) * (2 / (i : ℝ)) - 2 := by
        have : ((i : ℝ) + u) * (2 / (i : ℝ)) = 2 + u * (2 / (i : ℝ)) := by field_simp
        have hnn : 0 ≤ u * (2 / (i : ℝ)) := mul_nonneg hu0 hΔ_pos.le
        linarith
      rw [max_eq_right (by linarith), max_eq_right hR2, max_eq_right hL0, max_eq_left hL2]
      field_simp; ring
    · simp only [hi0, hin, ↓reduceIte]
      have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi0)
      have hi_le : (i : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (show i ≤ n - 1 by omega)
      have hL0 : 0 ≤ ((i : ℝ) - 1 + u) * (2 / (n : ℝ)) := mul_nonneg (by linarith) hΔ_pos.le
      have hR0 : 0 ≤ ((i : ℝ) + u) * (2 / (n : ℝ)) := mul_nonneg (by linarith) hΔ_pos.le
      have hR2 : ((i : ℝ) + u) * (2 / (n : ℝ)) - 2 ≤ 0 := by
        have h1 : (i : ℝ) + u ≤ (n : ℝ) := by linarith
        have h2 : ((i : ℝ) + u) * (2 / (n : ℝ)) ≤ (n : ℝ) * (2 / (n : ℝ)) := by gcongr
        have h3 : (n : ℝ) * (2 / (n : ℝ)) = 2 := by field_simp
        linarith
      have hL2 : ((i : ℝ) - 1 + u) * (2 / (n : ℝ)) - 2 ≤ 0 := by
        have : ((i : ℝ) - 1 + u) * (2 / (n : ℝ)) ≤ ((i : ℝ) + u) * (2 / (n : ℝ)) := by gcongr; linarith
        linarith
      rw [max_eq_right hR0, max_eq_left hR2, max_eq_right hL0, max_eq_left hL2]
      field_simp; ring

lemma abs_binZ_le_binC {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    {i : ℕ} (hi : i ≤ n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |binZ N n A B i u| ≤ binC n i u := by
  have hf := binF_nonneg hN (show 1 ≤ n by omega) A i u
  have hg := binF_nonneg hN (show 1 ≤ n by omega) B i u
  have hsum := binF_add_binG_eq_binC hN hn hdisj hunion hi hu0 hu1
  unfold binZ
  rw [binG_eq_binF] at hsum ⊢
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

lemma abs_binZ_wrap_le_one {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    {sb : ℝ} (hsb : sb = 1 ∨ sb = -1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |binZ N n A B 0 u + sb * binZ N n A B n u| ≤ 1 := by
  have h0 := abs_binZ_le_binC hN hn hdisj hunion (Nat.zero_le n) hu0 hu1
  have hn' := abs_binZ_le_binC hN hn hdisj hunion (le_refl n) hu0 hu1
  have htri := abs_add_le (binZ N n A B 0 u) (sb * binZ N n A B n u)
  rw [abs_mul] at htri
  have habs : |sb| = 1 := by rcases hsb with rfl | rfl <;> norm_num
  rw [habs, one_mul] at htri
  have hc0 : binC n 0 u = u := by unfold binC; simp
  have hcn : binC n n u = 1 - u := by unfold binC; simp [show n ≠ 0 by omega]
  linarith

lemma stepFAntideriv_eq_zero_of_le_neg_one {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc (1 : ℤ) (2 * N)) {x : ℝ} (hx : x ≤ -1) :
    stepFAntideriv N S x = 0 := by
  unfold stepFAntideriv
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨h1, _, _⟩ := cell_subset_Icc hN (hS hj)
  exact ramp_eq_zero_of_le (by positivity) (hx.trans h1)

lemma stepFAntideriv_eq_one_of_ge_one {N : ℕ} (hN : 1 ≤ N) {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc (1 : ℤ) (2 * N)) (hcard : S.card = N) {x : ℝ} (hx : 1 ≤ x) :
    stepFAntideriv N S x = 1 := by
  unfold stepFAntideriv
  have hterm : ∀ j ∈ S, ramp (1 / (N : ℝ)) (cellLeft N j) x = 1 / (N : ℝ) := by
    intro j hj
    obtain ⟨_, _, h3⟩ := cell_subset_Icc hN (hS hj)
    rw [cellRight_eq_cellLeft_add] at h3
    exact ramp_eq_h_of_ge (by positivity) (h3.trans hx)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

lemma sum_binZ_eq_zero {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑ i ∈ Finset.range (n + 1), binZ N n A B i u = 0 := by
  obtain ⟨hA, hB⟩ := card_eq_of_partition hdisj hunion hcard
  have htel : ∀ S, ∑ i ∈ Finset.range (n + 1), binF N n S i u =
      ((n : ℝ) / 2) * (stepFAntideriv N S (binRight n n u) - stepFAntideriv N S (binLeft n 0 u)) := by
    intro S
    unfold binF
    rw [← Finset.mul_sum]
    congr 1
    have hterm : ∀ i, ∫ x in (binLeft n i u)..(binRight n i u), stepF N S x =
        stepFAntideriv N S (binLeft n (i + 1) u) - stepFAntideriv N S (binLeft n i u) := by
      intro i
      rw [binLeft_succ]
      exact integral_stepF_eq_antideriv_sub hN S (binLeft_le_binRight (by omega) i u)
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun i => stepFAntideriv N S (binLeft n i u)) (n + 1), binLeft_succ]
  unfold binZ
  simp_rw [binG_eq_binF]
  rw [Finset.sum_sub_distrib, htel A, htel B]
  have hL : binLeft n 0 u ≤ -1 := by
    unfold binLeft
    have : ((-1 : ℝ) + u) * (2 / (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hR : 1 ≤ binRight n n u := by
    unfold binRight
    have hn_pos : (0 : ℝ) < n := by positivity
    have : ((n : ℝ) + u) * (2 / (n : ℝ)) = 2 + u * (2 / (n : ℝ)) := by field_simp
    have hnn : 0 ≤ u * (2 / (n : ℝ)) := by positivity
    linarith
  rw [stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_left) hL,
    stepFAntideriv_eq_zero_of_le_neg_one hN (hunion ▸ Finset.subset_union_right) hL,
    stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_left) hA hR,
    stepFAntideriv_eq_one_of_ge_one hN (hunion ▸ Finset.subset_union_right) hB hR]
  ring

end Erdos36
