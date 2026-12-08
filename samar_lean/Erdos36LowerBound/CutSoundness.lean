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
public import Erdos36LowerBound.RandomOffset

/-!
# Soundness of Unified `CutOrbit` Quadratic Forms

Proves that for any valid `orb : CertKernel.CutOrbit` (`(checkSingleOrbit n orb).1 = true`),
integrating its exact `S = 48 n^4 Q_W`-scaled symmetric matrix update against
`v(u) = (1, deltaU u, binZ 0 u, ..., binZ n u)` over `u ∈ [0, 1]` is bounded above by
`8 * n^4 * cost6(orb)`.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos36

open CertKernel

/-- Quadratic evaluation of a single symmetric hypermetric instance `(sb, bw, terms, hw)` on `z : ℕ → ℝ`:
computes `-2 * hw * evalPairSum(L)` (matching the `-delta` updates in `evalOrbitBand`). -/
def hypInstanceQuad (n : ℕ) (sb bw hw : ℤ) (terms : List (ℕ × ℤ)) (z : ℕ → ℝ) : ℝ :=
  let pairs := evalPairSum (terms.map fun (v, c) => (z v, c))
  let wb := if sb = 0 then 0 else (bw : ℝ) * (z 0 + (sb : ℝ) * z n) * evalLin (terms.map fun (v, c) => (z v, c))
  (-2 * (hw : ℝ)) * (wb + pairs)

/-- Quadratic evaluation of one `CutOrbit` on `v = (1, δ, z 0, ..., z n)` in `S = 48 n^4 Q_W` units. -/
def orbitQuad (n : ℕ) (orb : CutOrbit) (δ : ℝ) (z : ℕ → ℝ) : ℝ :=
  let n4 : ℤ := Int.ofNat (n ^ 4)
  match orb with
  | .hyp isSelf sb bw terms wq =>
    let hw : ℤ := 24 * n4 * Int.ofNat wq
    let q1 := hypInstanceQuad n sb bw hw terms z
    if isSelf then q1
    else
      let termsR := terms.reverse.map (fun (v, c) => (n - v, c))
      let bwR := if sb != 0 then sb * bw else 0
      q1 + hypInstanceQuad n sb bwR hw termsR z
  | .bnd isSelf a b sgn wq =>
    let hw : ℤ := 24 * n4 * Int.ofNat wq
    if a == 0 && b == n && isSelf then
      -(2 * (hw : ℝ)) * ((sgn : ℝ) * z 0 * z n)
    else
      -(2 * (hw : ℝ)) * ((sgn : ℝ) * z 0 * z b + (sgn : ℝ) * z (n - b) * z n)
  | .dbnd isSelf typ i sa sb wq =>
    let hw : ℤ := 24 * n4 * Int.ofNat wq
    let qw : ℤ := 12 * n4 * Int.ofNat wq
    if typ == 1 then
      let q1 := -(2 * (hw : ℝ)) * ((sa : ℝ) * z 0 - (sb : ℝ) * δ * z i + (sa : ℝ) * (sb : ℝ) * z 0 * z i)
                - (2 * (qw : ℝ)) * ((sb : ℝ) * z i)
      let sa2 : ℤ := -sa; let sb2 : ℤ := -sb; let i2 := n - i
      let q2 := -(2 * (hw : ℝ)) * ((sa2 : ℝ) * z n + (sb2 : ℝ) * δ * z i2 + (sa2 : ℝ) * (sb2 : ℝ) * z n * z i2)
                - (2 * (qw : ℝ)) * ((sb2 : ℝ) * z i2)
      q1 + q2
    else if typ == 3 && isSelf then
      -(2 * (qw : ℝ)) * ((sa : ℝ) * z 0 + (sb : ℝ) * z n)
      - (2 * (hw : ℝ)) * ((sa : ℝ) * δ * z 0 - (sb : ℝ) * δ * z n + (sa : ℝ) * (sb : ℝ) * z 0 * z n)
    else
      -(4 * (hw : ℝ)) * (z 0 * z n)

lemma checkStrictlyInc_bounds : ∀ (prev n : ℕ) (terms : List (ℕ × ℤ)),
    checkStrictlyInc prev n terms = true →
    ∀ p ∈ terms, prev < p.1 ∧ p.1 < n
  | _, _, [], _, _, hp => nomatch hp
  | prev, n, (v, c) :: rest, h, p, hp => by
    unfold checkStrictlyInc at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, _⟩, hrest⟩ := h
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨h1, h2⟩
    · have ⟨hr1, hr2⟩ := checkStrictlyInc_bounds v n rest hrest p hmem
      exact ⟨lt_trans h1 hr1, hr2⟩

lemma sumCoeff_map_eq : ∀ (terms : List (ℕ × ℤ)) (z : ℕ → ℝ),
    sumCoeff (terms.map fun (v, c) => (z v, c)) = sumTermsC terms
  | [], _ => rfl
  | (_, c) :: rest, z => by
    simp only [List.map_cons, sumCoeff, sumTermsC, sumCoeff_map_eq rest z]

lemma sumCoeffSq_map_eq : ∀ (terms : List (ℕ × ℤ)) (z : ℕ → ℝ),
    sumCoeffSq (terms.map fun (v, c) => (z v, c)) = sumTermsCSq terms
  | [], _ => rfl
  | (_, c) :: rest, z => by
    simp only [List.map_cons, sumCoeffSq, sumTermsCSq, sumCoeffSq_map_eq rest z]

lemma sumTermsC_reverse_map (n : ℕ) : ∀ (terms : List (ℕ × ℤ)),
    sumTermsC (terms.reverse.map fun (v, c) => (n - v, c)) = sumTermsC terms
  | [] => rfl
  | (v, c) :: rest => by
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    have happ : ∀ (l1 l2 : List (ℕ × ℤ)), sumTermsC (l1 ++ l2) = sumTermsC l1 + sumTermsC l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [sumTermsC]
      | cons a l1 ih => simp [sumTermsC, ih, add_assoc]
    rw [happ, sumTermsC_reverse_map n rest]
    simp [sumTermsC]; ring

lemma sumTermsCSq_reverse_map (n : ℕ) : ∀ (terms : List (ℕ × ℤ)),
    sumTermsCSq (terms.reverse.map fun (v, c) => (n - v, c)) = sumTermsCSq terms
  | [] => rfl
  | (v, c) :: rest => by
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    have happ : ∀ (l1 l2 : List (ℕ × ℤ)), sumTermsCSq (l1 ++ l2) = sumTermsCSq l1 + sumTermsCSq l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [sumTermsCSq]
      | cons a l1 ih => simp [sumTermsCSq, ih, add_assoc]
    rw [happ, sumTermsCSq_reverse_map n rest]
    simp [sumTermsCSq]; ring

lemma integral_quarter_sub_deltaU_sq :
    ∫ u in (0 : ℝ)..1, (1 / 4 - (deltaU u) ^ 2) = 1 / 6 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => u ^ 2 / 2 - u ^ 3 / 3) (1 / 4 - (deltaU u) ^ 2) u := by
    intro u _
    have h := ((hasDerivAt_pow 2 u).div_const 2).fun_sub ((hasDerivAt_pow 3 u).div_const 3)
    have hval : ((2 : ℕ) * u ^ (2 - 1)) / 2 - ((3 : ℕ) * u ^ (3 - 1)) / 3 = 1 / 4 - (deltaU u) ^ 2 := by
      unfold deltaU; push_cast; ring
    exact h.congr_deriv hval
  have hc : Continuous (fun u : ℝ => 1 / 4 - (deltaU u) ^ 2) := by unfold deltaU; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  norm_num

lemma hypInstanceQuad_le {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    {sb bw hw : ℤ} {terms : List (ℕ × ℤ)}
    (hhw : 0 ≤ hw)
    (hsb : sb = 0 ∨ sb = 1 ∨ sb = -1)
    (hbw0 : sb = 0 → bw = 0)
    (hbw1 : sb ≠ 0 → bw = 1 ∨ bw = -1)
    (hbnd : ∀ p ∈ terms, 0 < p.1 ∧ p.1 < n)
    (hodd : ((if sb ≠ 0 then bw else 0) + sumTermsC terms) % 2 ≠ 0)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    hypInstanceQuad n sb bw hw terms (fun i => binZ N n A B i u) ≤
      (hw : ℝ) * (((if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms : ℤ) - 1 : ℝ) := by
  let z := fun i => binZ N n A B i u
  have hz_int : ∀ p ∈ terms.map (fun (v, c) => (z v, c)), -1 ≤ p.1 ∧ p.1 ≤ 1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨⟨v, c⟩, hmem, rfl⟩
    have ⟨hv1, hv2⟩ := hbnd (v, c) hmem
    have habs := abs_binZ_le_binC hN hn hdisj hunion (le_of_lt hv2) hu0 hu1
    have hcv : binC n v u = 1 := by unfold binC; simp [show v ≠ 0 by omega, show v ≠ n by omega]
    rw [hcv] at habs
    exact abs_le.mp habs
  have hhw_r : (0 : ℝ) ≤ (hw : ℝ) := by exact_mod_cast hhw
  rcases hsb with rfl | hsb_pm
  · -- sb = 0: interior hypermetric
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hodd ⊢
    let L := terms.map (fun (v, c) => (z v, c))
    have hhyp := hypermetric_odd_nonneg L hz_int (by rwa [sumCoeff_map_eq])
    rw [sumCoeffSq_map_eq] at hhyp
    unfold hypInstanceQuad
    simp only [↓reduceIte, zero_add]
    nlinarith
  · -- sb = ±1: wrapped boundary hypermetric
    have hsb_ne : sb ≠ 0 := by rcases hsb_pm with rfl | rfl <;> omega
    have hsb_r : (sb : ℝ) = 1 ∨ (sb : ℝ) = -1 := by
      rcases hsb_pm with rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
    let w := z 0 + (sb : ℝ) * z n
    have hw_bd : -1 ≤ w ∧ w ≤ 1 := abs_le.mp (abs_binZ_wrap_le_one hN hn hdisj hunion hsb_r hu0 hu1)
    let L := (w, bw) :: terms.map (fun (v, c) => (z v, c))
    have hL_bd : ∀ p ∈ L, -1 ≤ p.1 ∧ p.1 ≤ 1 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact hw_bd
      · exact hz_int p hm
    have hL_odd : sumCoeff L % 2 ≠ 0 := by
      dsimp [L]; simp only [sumCoeff, sumCoeff_map_eq]
      simpa [hsb_ne] using hodd
    have hhyp := hypermetric_odd_nonneg L hL_bd hL_odd
    have hsq : sumCoeffSq L = bw * bw + sumTermsCSq terms := by
      dsimp [L]; simp only [sumCoeffSq, sumCoeffSq_map_eq]
    rw [hsq] at hhyp
    dsimp [L, w, z] at hhyp
    simp only [evalPairSum] at hhyp
    have hif : (if sb ≠ 0 then bw * bw else 0) = bw * bw :=
      ite_eq_left_iff.mpr fun h => absurd hsb_ne h
    unfold hypInstanceQuad
    rw [hif]
    simp only [hsb_ne, ↓reduceIte, Int.cast_add, Int.cast_mul] at hhyp ⊢
    nlinarith

/-- **Master Cut-Orbit Soundness**: for every valid `orb : CutOrbit` (`(checkSingleOrbit n orb).1 = true`),
$\int_0^1 \mathrm{orbitQuad}(n, \mathrm{orb}, \delta(u), z(u))\,du \le 8 n^4 \cdot \mathrm{cost6}(\mathrm{orb})$. -/
theorem integral_orbitQuad_le {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (orb : CutOrbit) (hok : (checkSingleOrbit n orb).1 = true) :
    ∫ u in (0 : ℝ)..1, orbitQuad n orb (deltaU u) (fun i => binZ N n A B i u) ≤
      8 * (n : ℝ) ^ 4 * ((checkSingleOrbit n orb).2 : ℝ) := by
  have hz_cont : ∀ i, Continuous (binZ N n A B i) := fun i => continuous_binZ hN (by omega) A B i
  have hδ_cont : Continuous deltaU := by unfold deltaU; fun_prop
  have h_evalLin_cont : ∀ terms : List (ℕ × ℤ),
      Continuous (fun u => evalLin (terms.map fun (v, c) => (binZ N n A B v u, c))) := by
    intro terms; induction terms with
    | nil => simp [evalLin]; exact continuous_const
    | cons p rest ih => simp only [List.map_cons, evalLin]; fun_prop
  have h_evalPair_cont : ∀ terms : List (ℕ × ℤ),
      Continuous (fun u => evalPairSum (terms.map fun (v, c) => (binZ N n A B v u, c))) := by
    intro terms; induction terms with
    | nil => simp [evalPairSum]; exact continuous_const
    | cons p rest ih =>
      simp only [List.map_cons, evalPairSum]
      have h1 := h_evalLin_cont rest
      fun_prop
  have h_hyp_cont : ∀ sb bw hw terms,
      Continuous (fun u => hypInstanceQuad n sb bw hw terms (fun i => binZ N n A B i u)) := by
    intro sb bw hw terms; unfold hypInstanceQuad
    have h1 := h_evalLin_cont terms
    have h2 := h_evalPair_cont terms
    by_cases hsb0 : sb = 0
    · simp only [hsb0, ↓reduceIte]; fun_prop
    · simp only [hsb0, ↓reduceIte]; fun_prop
  have h_orb_cont : Continuous (fun u => orbitQuad n orb (deltaU u) (fun i => binZ N n A B i u)) := by
    cases orb with
    | hyp isSelf sb bw terms wq =>
      unfold orbitQuad
      dsimp only []
      by_cases hs : isSelf <;> simp only [hs, ↓reduceIte]
      · exact h_hyp_cont _ _ _ _
      · exact (h_hyp_cont _ _ _ _).add (h_hyp_cont _ _ _ _)
    | bnd isSelf a b sgn wq =>
      unfold orbitQuad; dsimp only []
      by_cases hc : (a == 0 && b == n && isSelf) = true <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    | dbnd isSelf typ i sa sb wq =>
      unfold orbitQuad; dsimp only []
      by_cases hc1 : (typ == 1) = true
      · simp only [hc1, ↓reduceIte]; fun_prop
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        by_cases hc2 : (typ == 3 && isSelf) = true <;> simp only [hc2, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hz0_bd : ∀ {u}, 0 ≤ u → u ≤ 1 → |binZ N n A B 0 u| ≤ 1 / 2 - deltaU u := by
    intro u hu0 hu1
    have h := abs_binZ_le_binC hN hn hdisj hunion (Nat.zero_le n) hu0 hu1
    unfold binC at h; unfold deltaU; simp at h ⊢; linarith
  have hzn_bd : ∀ {u}, 0 ≤ u → u ≤ 1 → |binZ N n A B n u| ≤ 1 / 2 + deltaU u := by
    intro u hu0 hu1
    have h := abs_binZ_le_binC hN hn hdisj hunion (le_refl n) hu0 hu1
    unfold binC at h; unfold deltaU; simp [show n ≠ 0 by omega] at h ⊢; linarith
  have hzi_bd : ∀ {i u}, 1 ≤ i → i < n → 0 ≤ u → u ≤ 1 → |binZ N n A B i u| ≤ 1 := by
    intro i u hi1 hi2 hu0 hu1
    have h := abs_binZ_le_binC hN hn hdisj hunion (le_of_lt hi2) hu0 hu1
    unfold binC at h; simp [show i ≠ 0 by omega, show i ≠ n by omega] at h; exact h
  cases orb with
  | hyp isSelf sb bw terms wq =>
    dsimp only [checkSingleOrbit] at hok ⊢
    by_cases h1 : (wq == 0 || terms.isEmpty) = true
    · simp [h1] at hok
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h2 : (!(sb == 0 || isPmOne sb)) = true
    · simp [h2] at hok
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h3 : (sb == 0 && bw != 0) = true
    · simp [h3] at hok
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h4 : (sb != 0 && !isPmOne bw) = true
    · simp [h4] at hok
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h5 : (!checkStrictlyInc 0 n terms) = true
    · simp [h5] at hok
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h6 : (((if sb != 0 then bw else 0) + sumTermsC terms) % 2 == 0) = true
    · simp only [h6, ↓reduceIte] at hok; simp at hok
    simp only [h6, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    -- Valid hyp orbit!
    have hsb : sb = 0 ∨ sb = 1 ∨ sb = -1 := by
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, isPmOne] at h2
      by_cases h0 : sb = 0
      · exact Or.inl h0
      · by_cases h1' : sb = 1
        · exact Or.inr (Or.inl h1')
        · by_cases hm1 : sb = -1
          · exact Or.inr (Or.inr hm1)
          · exact absurd ⟨h0, h1', hm1⟩ h2
    have hbw0 : sb = 0 → bw = 0 := fun h => by
      by_contra hc; apply h3; simp [h, hc]
    have hbw1 : sb ≠ 0 → bw = 1 ∨ bw = -1 := fun h => by
      by_contra hc; push Not at hc; apply h4; simp [isPmOne, h, hc.1, hc.2]
    have hinc : checkStrictlyInc 0 n terms = true := by
      cases hc : checkStrictlyInc 0 n terms
      · exact absurd (by simp [hc]) h5
      · rfl
    have hbnd : ∀ p ∈ terms, 0 < p.1 ∧ p.1 < n := checkStrictlyInc_bounds 0 n terms hinc
    have hodd : ((if sb ≠ 0 then bw else 0) + sumTermsC terms) % 2 ≠ 0 := by
      intro hz; apply h6
      simp only [beq_iff_eq]
      have heq : (if (sb != 0) = true then bw else 0) = (if sb ≠ 0 then bw else 0) := by
        by_cases h : sb = 0 <;> simp [h]
      rw [heq]; exact hz
    have hsq_ge1 : (1 : ℤ) ≤ (if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms := by
      have hpos_sq : ∀ l : List (ℕ × ℤ), 0 ≤ sumTermsCSq l := by
        intro l; induction l with
        | nil => simp [sumTermsCSq]
        | cons p r ih => simp only [sumTermsCSq]; nlinarith
      have hnn : 0 ≤ (if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms := by
        split_ifs <;> nlinarith [hpos_sq terms]
      have hne0 : (if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms ≠ 0 := by
        intro hz
        have hpar : ∀ l : List (ℕ × ℤ), (sumTermsCSq l) % 2 = (sumTermsC l) % 2 := by
          intro l; induction l with
          | nil => simp [sumTermsCSq, sumTermsC]
          | cons p r ih =>
            simp only [sumTermsCSq, sumTermsC]
            have hp2 : (p.2 * p.2) % 2 = p.2 % 2 := by
              have hmod := Int.mul_emod p.2 p.2 2
              have h2 : p.2 % 2 = 0 ∨ p.2 % 2 = 1 := by omega
              rcases h2 with h | h
              · rw [h] at hmod; omega
              · rw [h] at hmod; omega
            omega
        have hpar_tot : ((if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms) % 2 =
            ((if sb ≠ 0 then bw else 0) + sumTermsC terms) % 2 := by
          have := hpar terms
          by_cases hs0 : sb = 0
          · simp [hs0, this]
          · simp only [ne_eq, hs0, not_false_eq_true, ↓reduceIte]
            rcases hbw1 hs0 with rfl | rfl <;> omega
        omega
      omega
    have htoNat : (((if sb != 0 then bw * bw else 0) + sumTermsCSq terms - 1).toNat : ℝ) =
        (((if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms : ℤ) - 1 : ℝ) := by
      have h1' : (if sb != 0 then bw * bw else 0) = (if sb ≠ 0 then bw * bw else 0) := by
        by_cases h : sb = 0 <;> simp [h]
      rw [h1']
      have hnn : 0 ≤ (if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms - 1 := by omega
      have hc : ((((if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms - 1).toNat : ℤ) : ℝ) =
          (((if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms - 1 : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hnn]
      push_cast at hc ⊢; exact hc
    have hhw : (0 : ℤ) ≤ 24 * Int.ofNat (n ^ 4) * Int.ofNat wq := by
      have h1' : (0 : ℤ) ≤ Int.ofNat (n ^ 4) := Int.natCast_nonneg _
      have h2' : (0 : ℤ) ≤ Int.ofNat wq := Int.natCast_nonneg _
      nlinarith
    -- Pointwise bound on [0, 1]!
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        orbitQuad n (.hyp isSelf sb bw terms wq) (deltaU u) (fun i => binZ N n A B i u) ≤
          8 * (n : ℝ) ^ 4 * (((if isSelf then 1 else 2) * 3 *
            ((if sb != 0 then bw * bw else 0) + sumTermsCSq terms - 1).toNat * wq : ℕ) : ℝ) := by
      intro u hu
      have hq1 := hypInstanceQuad_le hN hn hdisj hunion hhw hsb hbw0 hbw1 hbnd hodd hu.1 hu.2
      unfold orbitQuad
      by_cases hs : isSelf
      · simp only [hs, ↓reduceIte]
        simp only [Int.ofNat_eq_natCast] at hq1 ⊢
        push_cast; rw [htoNat]
        push_cast at hq1 ⊢
        linarith
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        let termsR := terms.reverse.map (fun (v, c) => (n - v, c))
        let bwR := if sb != 0 then sb * bw else 0
        have hbndR : ∀ p ∈ termsR, 0 < p.1 ∧ p.1 < n := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨⟨v, c⟩, hmem, rfl⟩
          have ⟨hv1, hv2⟩ := hbnd (v, c) (List.mem_reverse.mp hmem)
          dsimp only at hv1 hv2 ⊢
          exact ⟨by omega, by omega⟩
        have hbwR0 : sb = 0 → bwR = 0 := fun h => by dsimp [bwR]; simp [h]
        have hbwR1 : sb ≠ 0 → bwR = 1 ∨ bwR = -1 := fun h => by
          dsimp [bwR]
          have hbne : (sb != 0) = true := bne_iff_ne.mpr h
          rw [hbne]; simp only [↓reduceIte]
          rcases hsb with rfl | rfl | rfl
          · exact absurd rfl h
          · simpa using hbw1 h
          · rcases hbw1 h with h1' | h1' <;> simp [h1']
        have hoddR : ((if sb ≠ 0 then bwR else 0) + sumTermsC termsR) % 2 ≠ 0 := by
          rw [sumTermsC_reverse_map]
          dsimp [bwR]
          rcases hsb with rfl | rfl | rfl
          · simpa using hodd
          · simpa using hodd
          · simp only [ne_eq, Int.reduceNeg, neg_eq_zero, one_ne_zero, not_false_eq_true,
              ↓reduceIte, bne_iff_ne] at hodd ⊢
            omega
        have hq2 := hypInstanceQuad_le hN hn hdisj hunion hhw hsb hbwR0 hbwR1 hbndR hoddR hu.1 hu.2
        have hsqR : (if sb ≠ 0 then bwR * bwR else 0) + sumTermsCSq termsR =
            (if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms := by
          rw [sumTermsCSq_reverse_map]
          dsimp [bwR]
          rcases hsb with rfl | rfl | rfl
          · simp
          · simp
          · simp
        rw [hsqR] at hq2
        simp only [Int.ofNat_eq_natCast] at hq1 hq2 ⊢
        push_cast; rw [htoNat]
        push_cast at hq1 hq2 ⊢
        linarith
    have hint := intervalIntegral.integral_mono_on (by norm_num)
      (h_orb_cont.intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using hint
  | bnd isSelf a b sgn wq =>
    dsimp only [checkSingleOrbit] at hok ⊢
    by_cases h1 : (wq == 0 || !isPmOne sgn) = true
    · simp [h1] at hok
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hsgn : (sgn : ℝ) = 1 ∨ (sgn : ℝ) = -1 := by
      by_cases hp : sgn = 1
      · exact Or.inl (by simp [hp])
      · by_cases hm : sgn = -1
        · exact Or.inr (by simp [hm])
        · exfalso; apply h1; simp [isPmOne, hp, hm]
    by_cases h2 : (a == 0 && b == n && isSelf) = true
    · simp only [h2, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨rfl, hbn⟩, rfl⟩ := h2
      subst b
      have hle : ∫ u in (0 : ℝ)..1, orbitQuad n (.bnd true 0 n sgn wq) (deltaU u) (fun i => binZ N n A B i u) ≤
          ∫ u in (0 : ℝ)..1, (48 * (n : ℝ) ^ 4 * (wq : ℝ)) * (1 / 4 - (deltaU u) ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (h_orb_cont.intervalIntegrable _ _)
          ((show Continuous (fun u => (48 * (n : ℝ) ^ 4 * (wq : ℝ)) * (1 / 4 - (deltaU u) ^ 2)) by
            unfold deltaU; fun_prop).intervalIntegrable _ _) fun u hu => ?_
        have h0n := bnd_rlt_0n (hz0_bd hu.1 hu.2) (hzn_bd hu.1 hu.2) hsgn
        unfold orbitQuad
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        have hnn : 0 ≤ (48 * (n : ℝ) ^ 4 * (wq : ℝ)) := by positivity
        simp only [Int.ofNat_eq_natCast]; push_cast; nlinarith
      rw [intervalIntegral.integral_const_mul, integral_quarter_sub_deltaU_sq] at hle
      linarith
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h3 : (a == 0 && decide (1 ≤ b) && decide (b < n) && !isSelf) = true
    · simp only [h3, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h3
      obtain ⟨⟨⟨rfl, hb1⟩, hb2⟩, rfl⟩ := h3
      have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          orbitQuad n (.bnd false 0 b sgn wq) (deltaU u) (fun i => binZ N n A B i u) ≤
            8 * (n : ℝ) ^ 4 * ((6 * wq : ℕ) : ℝ) := by
        intro u hu
        have h0i := bnd_rlt_0i (hz0_bd hu.1 hu.2) (hzi_bd hb1 hb2 hu.1 hu.2) hsgn
        have hin := bnd_rlt_in (hzi_bd (i := n - b) (by omega) (by omega) hu.1 hu.2) (hzn_bd hu.1 hu.2) hsgn
        unfold orbitQuad
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ (48 * (n : ℝ) ^ 4 * (wq : ℝ)) := by positivity
        simp only [Int.ofNat_eq_natCast]; push_cast; nlinarith
      have hint := intervalIntegral.integral_mono_on (by norm_num)
        (h_orb_cont.intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
      simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using hint
    · simp [h3] at hok
  | dbnd isSelf typ i sa sb wq =>
    dsimp only [checkSingleOrbit] at hok ⊢
    by_cases h1 : (wq == 0 || !isPmOne sa || !isPmOne sb) = true
    · simp [h1] at hok
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hsa : (sa : ℝ) = 1 ∨ (sa : ℝ) = -1 := by
      by_cases hp : sa = 1
      · exact Or.inl (by simp [hp])
      · by_cases hm : sa = -1
        · exact Or.inr (by simp [hm])
        · exfalso; apply h1; simp [isPmOne, hp, hm]
    have hsb : (sb : ℝ) = 1 ∨ (sb : ℝ) = -1 := by
      by_cases hp : sb = 1
      · exact Or.inl (by simp [hp])
      · by_cases hm : sb = -1
        · exact Or.inr (by simp [hm])
        · exfalso; apply h1; simp [isPmOne, hp, hm]
    by_cases h2 : (typ == 1 && decide (1 ≤ i) && decide (i < n) && !isSelf) = true
    · simp only [h2, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h2
      obtain ⟨⟨⟨rfl, hi1⟩, hi2⟩, rfl⟩ := h2
      have hsa2 : ((-sa : ℤ) : ℝ) = 1 ∨ ((-sa : ℤ) : ℝ) = -1 := by
        push_cast; rcases hsa with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      have hsb2 : ((-sb : ℤ) : ℝ) = 1 ∨ ((-sb : ℤ) : ℝ) = -1 := by
        push_cast; rcases hsb with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          orbitQuad n (.dbnd false 1 i sa sb wq) (deltaU u) (fun j => binZ N n A B j u) ≤
            8 * (n : ℝ) ^ 4 * ((6 * wq : ℕ) : ℝ) := by
        intro u hu
        have hd1 := delta_bnd_typ1 (hz0_bd hu.1 hu.2) (hzi_bd hi1 hi2 hu.1 hu.2) hsa hsb
        have hd2 := delta_bnd_typ2 (hzn_bd hu.1 hu.2) (hzi_bd (i := n - i) (by omega) (by omega) hu.1 hu.2) hsa2 hsb2
        unfold orbitQuad
        simp only [beq_self_eq_true, ↓reduceIte]
        have hnn : 0 ≤ (48 * (n : ℝ) ^ 4 * (wq : ℝ)) := by positivity
        simp only [Int.ofNat_eq_natCast] at hd2 ⊢; push_cast at hd2 ⊢
        nlinarith [mul_nonneg hnn hd1, mul_nonneg hnn hd2]
      have hint := intervalIntegral.integral_mono_on (by norm_num)
        (h_orb_cont.intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
      simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using hint
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h3 : (typ == 3 && i == 0 && isSelf && sb == -sa) = true
    · simp only [h3, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hsb_eq⟩ := h3
      have hle : ∫ u in (0 : ℝ)..1, orbitQuad n (.dbnd true 3 0 sa sb wq) (deltaU u) (fun j => binZ N n A B j u) ≤
          ∫ u in (0 : ℝ)..1, (48 * (n : ℝ) ^ 4 * (wq : ℝ)) * (1 / 4 - (deltaU u) ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (h_orb_cont.intervalIntegrable _ _)
          ((show Continuous (fun u => (48 * (n : ℝ) ^ 4 * (wq : ℝ)) * (1 / 4 - (deltaU u) ^ 2)) by
            unfold deltaU; fun_prop).intervalIntegrable _ _) fun u hu => ?_
        have hd3 := delta_bnd_typ3 (hz0_bd hu.1 hu.2) (hzn_bd hu.1 hu.2) hsa hsb
        unfold orbitQuad
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
        have hnn : 0 ≤ (48 * (n : ℝ) ^ 4 * (wq : ℝ)) := by positivity
        simp only [Int.ofNat_eq_natCast]; push_cast; nlinarith
      rw [intervalIntegral.integral_const_mul, integral_quarter_sub_deltaU_sq] at hle
      linarith
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h4 : (typ == 3 && i == 0 && !isSelf && sa == 1 && sb == 1) = true
    · simp only [h4, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h4
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h4
      have hle : ∫ u in (0 : ℝ)..1, orbitQuad n (.dbnd false 3 0 1 1 wq) (deltaU u) (fun j => binZ N n A B j u) ≤
          ∫ u in (0 : ℝ)..1, (96 * (n : ℝ) ^ 4 * (wq : ℝ)) * (1 / 4 - (deltaU u) ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (h_orb_cont.intervalIntegrable _ _)
          ((show Continuous (fun u => (96 * (n : ℝ) ^ 4 * (wq : ℝ)) * (1 / 4 - (deltaU u) ^ 2)) by
            unfold deltaU; fun_prop).intervalIntegrable _ _) fun u hu => ?_
        have hd3p := delta_bnd_typ3 (hz0_bd hu.1 hu.2) (hzn_bd hu.1 hu.2) (Or.inl rfl) (Or.inl rfl)
        have hd3m := delta_bnd_typ3 (hz0_bd hu.1 hu.2) (hzn_bd hu.1 hu.2) (Or.inr rfl) (Or.inr rfl)
        unfold orbitQuad
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        have hnn : 0 ≤ (48 * (n : ℝ) ^ 4 * (wq : ℝ)) := by positivity
        simp only [Int.ofNat_eq_natCast]; push_cast; nlinarith
      rw [intervalIntegral.integral_const_mul, integral_quarter_sub_deltaU_sq] at hle
      push_cast; linarith
    · simp [h4] at hok

end Erdos36
