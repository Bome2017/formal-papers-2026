module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zamina E. Guliyeva, Narmin N. Aliyeva,
   Yagub N. Aliyev, "Optimal bounds for the ratio of differences of quadratic, arithmetic, and
   harmonic means", arXiv:2607.24123, https://arxiv.org/abs/2607.24123. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24123.MeansAndLimit
public import Papers.arxiv_2607_24123.ThreeVarOptimization

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic

/-!
# Unit Simplex Continuity, Boundary Case, and Interior Two-Value Reduction

This module establishes the unit-simplex continuity framework, the boundary analysis when at least
one coordinate vanishes, and the interior two-value reduction for the mean difference ratio
`(A_n - H_n) / (Q_n - H_n)` on `Fin n → ℝ`. All results are proved under standard Lean axioms.

## Main declarations

* `unitSimplex`, `isCompact_unitSimplex`: the standard `(n - 1)`-simplex in `Fin n → ℝ` and its
  compactness.
* `paperAuxF`, `repairedAuxF`: the auxiliary function `(Q_n - 1 / n) / (H_n - 1 / n)` on the
  unit simplex with the source's stated value `2 / 3` at the center `(1 / n, …, 1 / n)` and its
  continuous extension `-(1 / 2)` at the center.
* `meanDiffRatio_eq_inv_one_sub_repairedAuxF`, `continuousOn_repairedAuxF`, `repairedAuxF_neg`:
  representation `meanDiffRatio x = 1 / (1 - repairedAuxF x)`, continuity of `repairedAuxF` on
  `unitSimplex n` for `n ≥ 2`, and strict negativity `repairedAuxF x < 0`.
* `boundary_case_bounds`, `boundary_case_left_eq_iff`, `boundary_case_right_eq_iff`: sharp lower
  and upper bounds `1 / √n ≤ meanDiffRatio x ≤ √((n - 1) / n)` when `x_i = 0` for at least one
  index, together with exact characterizations of both equality cases.
* `twoValueSimplexTuple`, `exists_twoValue_sandwich`: two-value simplex tuples
  `(t, …, t, 1 - (n - 1) t)` and existence of two-value tuples with the same harmonic mean that
  sandwich `quadraticMean x` from below and above for any interior non-constant simplex point
  when `n ≥ 3`.

## Source correspondence

* `sn-article.tex`, Section 3:
  * Lines 304–321: `unitSimplex`, `isCompact_unitSimplex`, `paperAuxF`, `repairedAuxF`,
    `meanDiffRatio_eq_inv_one_sub_repairedAuxF`, `continuousOn_repairedAuxF`, `repairedAuxF_neg`.
  * Line 323: `twoValueSimplexTuple`, `exists_twoValue_sandwich`.
  * Lines 378–390: `boundary_case_bounds`, `boundary_case_left_eq_iff`,
    `boundary_case_right_eq_iff`.

## Formalization Notes

* In `sn-article.tex` (Section 3, eq. on lines 306–312 and line
  313), the piecewise auxiliary function `f(x_1, …, x_n)` is defined to take the value `2 / 3` at
  the center `(1 / n, …, 1 / n)` and `(Q_n - 1 / n) / (H_n - 1 / n)` elsewhere on the unit
  simplex, and is stated to be continuous at `(1 / n, …, 1 / n)` by Eq. (2.1). Since Eq. (2.1)
  gives `(A_n - H_n) / (Q_n - H_n) = 1 / (1 - f(x)) → 2 / 3` as `x → (1 / n, …, 1 / n)` along
  non-constant tuples, the limit of `(Q_n - 1 / n) / (H_n - 1 / n)` at `(1 / n, …, 1 / n)` is
  `-1 / 2` rather than `2 / 3`. Accordingly, `paperAuxF` records the literal formula and
  `repairedAuxF` provides the continuous extension taking `-1 / 2` at the center.
-/

@[expose] public section

namespace Papers.arxiv_2607_24123

/-! ### Topological Sum Helpers -/

private lemma continuous_sum_fin {n : ℕ} (s : Finset (Fin n)) (f : Fin n → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_sum_fin {n : ℕ} (s : Finset (Fin n)) (f : Fin n → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_fin {n : ℕ} (s : Finset (Fin n)) (f : Fin n → (Fin n → ℝ) → ℝ)
    (S : Set (Fin n → ℝ)) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, f i y) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isOpen_forall_fin {n : ℕ} (s : Finset (Fin n)) (P : Fin n → (Fin n → ℝ) → Prop)
    (hP : ∀ i ∈ s, IsOpen {x : Fin n → ℝ | P i x}) :
    IsOpen {x : Fin n → ℝ | ∀ i ∈ s, P i x} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : {x : Fin n → ℝ | ∀ i ∈ (∅ : Finset (Fin n)), P i x} = Set.univ := by
      ext x; simp
    rw [heq]; exact isOpen_univ
  | insert a s ha ih =>
    have heq : {x : Fin n → ℝ | ∀ i ∈ insert a s, P i x} =
        {x : Fin n → ℝ | P a x} ∩ {x : Fin n → ℝ | ∀ i ∈ s, P i x} := by
      ext x
      simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]
    exact (hP a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))

/-! ### Unit Simplex and Auxiliary Function -/

/-- The standard unit simplex `{x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def unitSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1}

/-- Unfolding lemma for `unitSimplex`. -/
theorem unitSimplex_def (n : ℕ) :
    unitSimplex n = {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1} :=
  rfl

/-- Membership characterization for `unitSimplex`. -/
@[simp]
theorem mem_unitSimplex {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1 :=
  Iff.rfl

/-- The unit simplex `unitSimplex n` is closed in `Fin n → ℝ`. -/
theorem isClosed_unitSimplex (n : ℕ) : IsClosed (unitSimplex n) := by
  have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    have heq : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} := by
      ext x
      simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : Fin n → ℝ | ∑ i : Fin n, x i = 1} :=
    isClosed_eq (continuous_sum_fin Finset.univ (fun i x ↦ x i) fun i _ ↦ continuous_apply i)
      continuous_const
  exact h1.inter h2

/-- The unit simplex `unitSimplex n` is compact in `Fin n → ℝ`. -/
theorem isCompact_unitSimplex (n : ℕ) : IsCompact (unitSimplex n) := by
  have hsub : unitSimplex n ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc
      x i ≤ ∑ j : Fin n, x j := Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
      _ = 1 := hx.2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_unitSimplex n) hsub

/-- The piecewise auxiliary function `f` as written in Section 3 of the source paper, taking `2 / 3`
at the simplex center `(1 / n, …, 1 / n)` and `(Q_n - 1 / n) / (H_n - 1 / n)` elsewhere. -/
noncomputable def paperAuxF {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if ∀ i, x i = 1 / (n : ℝ) then 2 / 3
  else (quadraticMean x - 1 / (n : ℝ)) / (harmonicMean x - 1 / (n : ℝ))

/-- Unfolding lemma for `paperAuxF`. -/
theorem paperAuxF_def {n : ℕ} (x : Fin n → ℝ) :
    paperAuxF x =
      if ∀ i, x i = 1 / (n : ℝ) then 2 / 3
      else (quadraticMean x - 1 / (n : ℝ)) / (harmonicMean x - 1 / (n : ℝ)) :=
  rfl

/-- The continuous extension `repairedAuxF` of `(Q_n - 1 / n) / (H_n - 1 / n)` to the unit
simplex, taking `-(1 / 2)` at the simplex center `(1 / n, …, 1 / n)`. -/
noncomputable def repairedAuxF {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if ∀ i, x i = 1 / (n : ℝ) then -(1 / 2 : ℝ)
  else (quadraticMean x - 1 / (n : ℝ)) / (harmonicMean x - 1 / (n : ℝ))

/-- Unfolding lemma for `repairedAuxF`. -/
theorem repairedAuxF_def {n : ℕ} (x : Fin n → ℝ) :
    repairedAuxF x =
      if ∀ i, x i = 1 / (n : ℝ) then -(1 / 2 : ℝ)
      else (quadraticMean x - 1 / (n : ℝ)) / (harmonicMean x - 1 / (n : ℝ)) :=
  rfl

/-- A point of `unitSimplex n` that is not the center `fun _ ↦ 1 / n` has at least two distinct
coordinates. -/
private lemma exists_ne_of_mem_unitSimplex_ne_center {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ unitSimplex n) (hne : ¬ ∀ i, x i = 1 / (n : ℝ)) :
    ∃ i j, x i ≠ x j := by
  by_contra hconst
  push Not at hconst
  apply hne
  intro i
  have hsum : ∑ j : Fin n, x j = (n : ℝ) * x i := by
    simp [Finset.sum_congr rfl fun j _ ↦ hconst j i]
  have hmul : (n : ℝ) * x i = 1 := hsum.symm.trans hx.2
  exact eq_one_div_of_mul_eq_one_right hmul

/-- Away from the simplex center `(1 / n, …, 1 / n)`, `meanDiffRatio x` equals
`1 / (1 - repairedAuxF x)` on `unitSimplex n` for `n ≥ 2`. -/
theorem meanDiffRatio_eq_inv_one_sub_repairedAuxF {n : ℕ} (_hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ unitSimplex n) (hne : ¬ ∀ i, x i = 1 / (n : ℝ)) :
    meanDiffRatio x = 1 / (1 - repairedAuxF x) := by
  have hne_pair : ∃ i j, x i ≠ x j := exists_ne_of_mem_unitSimplex_ne_center hx hne
  have hA : arithmeticMean x = 1 / (n : ℝ) := by
    rw [arithmeticMean_def, hx.2]
  have hHA : harmonicMean x < 1 / (n : ℝ) :=
    hA ▸ harmonicMean_lt_arithmeticMean_of_ne hx.1 hne_pair
  have hHQ : harmonicMean x < quadraticMean x :=
    harmonicMean_lt_quadraticMean_of_ne hx.1 hne_pair
  set c : ℝ := 1 / (n : ℝ)
  set q : ℝ := quadraticMean x
  set h : ℝ := harmonicMean x
  have hden1 : h - c ≠ 0 := sub_ne_zero.mpr hHA.ne
  have hden2 : h - q ≠ 0 := sub_ne_zero.mpr hHQ.ne
  rw [repairedAuxF_def, meanDiffRatio_def, hA]
  split_ifs with hall
  · exact absurd hall hne
  · change (c - h) / (q - h) = 1 / (1 - (q - c) / (h - c))
    field_simp [hden1, hden2]
    ring

/-- For `n ≥ 1`, `harmonicMean` is continuous on the nonnegative orthant `{y | ∀ i, 0 ≤ y i}`. -/
private theorem continuousOn_harmonicMean_nonneg {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (harmonicMean (n := n)) {y : Fin n → ℝ | ∀ i, 0 ≤ y i} := by
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  intro y hy
  by_cases hpos : ∀ i, 0 < y i
  · have hopen : IsOpen {z : Fin n → ℝ | ∀ i, 0 < z i} := by
      have heq : {z : Fin n → ℝ | ∀ i, 0 < z i} =
          {z : Fin n → ℝ | ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < z i} := by
        ext z; simp
      rw [heq]
      exact isOpen_forall_fin Finset.univ (fun i z ↦ 0 < z i)
        fun i _ ↦ isOpen_lt continuous_const (continuous_apply i)
    have hcont_at : ContinuousAt (harmonicMean (n := n)) y := by
      have hcongr : harmonicMean (n := n) =ᶠ[nhds y] fun z ↦ (n : ℝ) / ∑ i : Fin n, (z i)⁻¹ := by
        filter_upwards [hopen.mem_nhds hpos] with z hz
        exact harmonicMean_of_forall_pos hz
      refine ContinuousAt.congr ?_ hcongr.symm
      have hsum_ne : ∑ i : Fin n, (y i)⁻¹ ≠ 0 :=
        (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hpos i))
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn_pos))).ne'
      have hsum_cont : ContinuousAt (fun z : Fin n → ℝ ↦ ∑ i : Fin n, (z i)⁻¹) y :=
        continuousAt_sum_fin Finset.univ (fun i z ↦ (z i)⁻¹) y fun i _ ↦
          ((continuous_apply i).continuousAt).inv₀ (hpos i).ne'
      exact continuousAt_const.div hsum_cont hsum_ne
    exact hcont_at.continuousWithinAt
  · push Not at hpos
    obtain ⟨i₀, hi₀_le⟩ := hpos
    have hi₀0 : y i₀ = 0 := le_antisymm hi₀_le (hy i₀)
    have hHy : harmonicMean y = 0 := harmonicMean_of_exists_zero ⟨i₀, hi₀0⟩
    rw [ContinuousWithinAt, hHy]
    have hlow : (fun _ : Fin n → ℝ ↦ (0 : ℝ)) ≤ᶠ[nhdsWithin y {z | ∀ i, 0 ≤ z i}]
        harmonicMean (n := n) :=
      Filter.Eventually.of_forall fun z ↦ harmonicMean_nonneg z
    have hhigh : harmonicMean (n := n) ≤ᶠ[nhdsWithin y {z | ∀ i, 0 ≤ z i}]
        fun z ↦ (n : ℝ) * z i₀ := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      by_cases hz_pos : ∀ i, 0 < z i
      · rw [harmonicMean_of_forall_pos hz_pos]
        have hle_sum : (z i₀)⁻¹ ≤ ∑ i : Fin n, (z i)⁻¹ :=
          Finset.single_le_sum (fun i _ ↦ inv_nonneg.mpr (hz i)) (Finset.mem_univ i₀)
        have hinv_pos : 0 < (z i₀)⁻¹ := inv_pos.mpr (hz_pos i₀)
        calc
          (n : ℝ) / ∑ i : Fin n, (z i)⁻¹ ≤ (n : ℝ) / (z i₀)⁻¹ :=
            div_le_div_of_nonneg_left hn_real_pos.le hinv_pos hle_sum
          _ = (n : ℝ) * z i₀ := div_inv_eq_mul _ _
      · rw [harmonicMean_def]
        split_ifs
        exact mul_nonneg hn_real_pos.le (hz i₀)
    have ht_high :
        Filter.Tendsto (fun z : Fin n → ℝ ↦ (n : ℝ) * z i₀)
          (nhdsWithin y {z | ∀ i, 0 ≤ z i}) (nhds 0) := by
      have h0 : (n : ℝ) * y i₀ = 0 := by simp [hi₀0]
      rw [← h0]
      exact (tendsto_const_nhds.mul ((continuous_apply i₀).continuousAt.tendsto)).mono_left
        nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_high hlow hhigh

/-- For `n ≥ 2`, `repairedAuxF` is continuous on `unitSimplex n`. -/
theorem continuousOn_repairedAuxF {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (repairedAuxF (n := n)) (unitSimplex n) := by
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  set c : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  have hc_mem : c ∈ unitSimplex n := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [c, mul_inv_cancel₀ hn_real_pos.ne']
  intro x hx
  by_cases hxc : ∀ i, x i = 1 / (n : ℝ)
  · have hx_eq : x = c := funext hxc
    subst hx_eq
    have hins : insert c (unitSimplex n \ {c}) = unitSimplex n :=
      Set.insert_sdiff_self_of_mem hc_mem
    rw [← hins, continuousWithinAt_insert_self, ContinuousWithinAt]
    have hfc : repairedAuxF c = -(1 / 2 : ℝ) := by
      rw [repairedAuxF_def]
      split_ifs
      rfl
    rw [hfc]
    have hsub : unitSimplex n \ {c} ⊆ {y : Fin n → ℝ | ∃ i j, y i ≠ y j} := by
      intro y hy
      have hy_ne : ¬ ∀ i, y i = 1 / (n : ℝ) :=
        fun hall ↦ hy.2 (Set.mem_singleton_iff.mpr (funext hall))
      exact exists_ne_of_mem_unitSimplex_ne_center hy.1 hy_ne
    have hlim_ratio :
        Filter.Tendsto (meanDiffRatio (n := n))
          (nhdsWithin c (unitSimplex n \ {c})) (nhds (2 / 3)) :=
      (tendsto_meanDiffRatio_const hn (by positivity : (0 : ℝ) < 1 / (n : ℝ))).mono_left
        (nhdsWithin_mono c hsub)
    have hlim_expr :
        Filter.Tendsto (fun y : Fin n → ℝ ↦ 1 - 1 / meanDiffRatio y)
          (nhdsWithin c (unitSimplex n \ {c})) (nhds (-(1 / 2 : ℝ))) := by
      have h23 : (2 : ℝ) / 3 ≠ 0 := by norm_num
      have hval : (1 : ℝ) - 1 / (2 / 3) = -(1 / 2 : ℝ) := by norm_num
      rw [← hval]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.div hlim_ratio h23)
    refine hlim_expr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy_ne : ¬ ∀ i, y i = 1 / (n : ℝ) :=
      fun hall ↦ hy.2 (Set.mem_singleton_iff.mpr (funext hall))
    have hy_pair : ∃ i j, y i ≠ y j :=
      exists_ne_of_mem_unitSimplex_ne_center hy.1 hy_ne
    have hy_ratio_pos : meanDiffRatio y ≠ 0 :=
      (meanDiffRatio_mem_Ioo_of_ne hy.1.1 hy_pair).1.ne'
    rw [meanDiffRatio_eq_inv_one_sub_repairedAuxF hn hy.1 hy_ne]
    field_simp [hy_ratio_pos]
    ring
  · have hx_ne : x ≠ c := fun h ↦ hxc (fun i ↦ congrFun h i)
    have hcont_H : ContinuousWithinAt (harmonicMean (n := n)) (unitSimplex n) x :=
      (continuousOn_harmonicMean_nonneg (by omega) x hx.1).mono fun _ hz ↦ hz.1
    have hcont_Q : ContinuousWithinAt (quadraticMean (n := n)) (unitSimplex n) x :=
      (continuous_quadraticMean n).continuousAt.continuousWithinAt
    have hpair : ∃ i j, x i ≠ x j := exists_ne_of_mem_unitSimplex_ne_center hx hxc
    have hA : arithmeticMean x = 1 / (n : ℝ) := by rw [arithmeticMean_def, hx.2]
    have hden : harmonicMean x - 1 / (n : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (hA ▸ harmonicMean_lt_arithmeticMean_of_ne hx.1 hpair).ne
    have hquot :
        ContinuousWithinAt
          (fun y : Fin n → ℝ ↦ (quadraticMean y - 1 / (n : ℝ)) / (harmonicMean y - 1 / (n : ℝ)))
          (unitSimplex n) x :=
      (hcont_Q.sub continuousWithinAt_const).div (hcont_H.sub continuousWithinAt_const) hden
    have hfx :
        repairedAuxF x = (quadraticMean x - 1 / (n : ℝ)) / (harmonicMean x - 1 / (n : ℝ)) := by
      rw [repairedAuxF_def]
      split_ifs
      rfl
    refine hquot.congr_of_eventuallyEq ?_ hfx
    have hev : ∀ᶠ y in nhdsWithin x (unitSimplex n), y ≠ c :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx_ne)
    filter_upwards [hev] with y hy
    have hyc : ¬ ∀ i, y i = 1 / (n : ℝ) := fun hall ↦ hy (funext hall)
    rw [repairedAuxF_def]
    split_ifs
    rfl

/-- For `n ≥ 2` and every `x ∈ unitSimplex n`, `repairedAuxF x < 0`. -/
theorem repairedAuxF_neg {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ unitSimplex n) :
    repairedAuxF x < 0 := by
  by_cases hxc : ∀ i, x i = 1 / (n : ℝ)
  · rw [repairedAuxF_def]
    split_ifs
    norm_num
  · have hpair : ∃ i j, x i ≠ x j := exists_ne_of_mem_unitSimplex_ne_center hx hxc
    have hmem := meanDiffRatio_mem_Ioo_of_ne hx.1 hpair
    rw [meanDiffRatio_eq_inv_one_sub_repairedAuxF hn hx hxc] at hmem
    have hden_pos : 0 < 1 - repairedAuxF x := by
      by_contra hle
      push Not at hle
      have : 1 / (1 - repairedAuxF x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
      linarith [hmem.1]
    have hlt1 : 1 < 1 - repairedAuxF x := (div_lt_one hden_pos).mp hmem.2
    linarith

/-! ### Boundary Case `x_i = 0` -/

/-- Sum of squares is bounded above by the square of the sum for nonnegative entries. -/
private lemma sum_sq_le_sq_sum_nonneg {n : ℕ} (s : Finset (Fin n)) {x : Fin n → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 2 ≤ (∑ i ∈ s, x i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Lagrange-type variance identity on a finset `s`:
`∑ i ∈ s, (s.card * x i - ∑ j ∈ s, x j) ^ 2 =
  s.card * (s.card * ∑ i ∈ s, x i ^ 2 - (∑ i ∈ s, x i) ^ 2)`. -/
private lemma sum_card_mul_sub_sum_sq {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) :
    ∑ i ∈ s, ((s.card : ℝ) * x i - ∑ j ∈ s, x j) ^ 2 =
      (s.card : ℝ) * ((s.card : ℝ) * ∑ i ∈ s, x i ^ 2 - (∑ i ∈ s, x i) ^ 2) := by
  set S₁ := ∑ j ∈ s, x j
  have hexp : ∀ i ∈ s, ((s.card : ℝ) * x i - S₁) ^ 2 =
      (s.card : ℝ) ^ 2 * x i ^ 2 - 2 * (s.card : ℝ) * S₁ * x i + S₁ ^ 2 := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  change (s.card : ℝ) ^ 2 * ∑ i ∈ s, x i ^ 2 - 2 * (s.card : ℝ) * S₁ * S₁ + (s.card : ℝ) * S₁ ^ 2 =
    (s.card : ℝ) * ((s.card : ℝ) * ∑ i ∈ s, x i ^ 2 - S₁ ^ 2)
  ring

/-- Positivity of `∑ i, x i ^ 2` for a non-constant nonnegative tuple. -/
private lemma sum_sq_pos_of_nonneg_of_ne {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) : 0 < ∑ i : Fin n, x i ^ 2 := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  by_cases hi₀ : x i₀ = 0
  · have hj₀ : 0 < x j₀ := lt_of_le_of_ne (hx j₀) fun h ↦ hij (hi₀.trans h)
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos hj₀⟩
  · have hi₀_pos : 0 < x i₀ := lt_of_le_of_ne (hx i₀) (Ne.symm hi₀)
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hi₀_pos⟩

/-- Expression for `meanDiffRatio x` when at least one coordinate vanishes and not all coordinates
are equal. -/
private lemma meanDiffRatio_of_exists_zero_eq {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hne : ∃ i j, x i ≠ x j) (h0 : ∃ i, x i = 0) :
    meanDiffRatio x =
      (∑ i : Fin n, x i) / (Real.sqrt n * Real.sqrt (∑ i : Fin n, x i ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS2_pos : 0 < ∑ i : Fin n, x i ^ 2 := sum_sq_pos_of_nonneg_of_ne hx hne
  rw [meanDiffRatio_def, harmonicMean_of_exists_zero h0, sub_zero, sub_zero,
    arithmeticMean_def, quadraticMean_def, Real.sqrt_div (by positivity)]
  have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqS2_ne : Real.sqrt (∑ i : Fin n, x i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hS2_pos).ne'
  field_simp [hn_pos.ne', hsqn_ne, hsqS2_ne]
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Boundary bounds (`x_i = 0`)**: for `n ≥ 3` and any non-constant nonnegative tuple with at
least one zero entry, `1 / √n ≤ meanDiffRatio x ≤ √((n - 1) / n)`. -/
theorem boundary_case_bounds {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) (h0 : ∃ i, x i = 0) :
    1 / Real.sqrt n ≤ meanDiffRatio x ∧ meanDiffRatio x ≤ Real.sqrt ((n - 1 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  set S₁ := ∑ i : Fin n, x i
  set S₂ := ∑ i : Fin n, x i ^ 2
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ hx i
  have hS₂_pos : 0 < S₂ := sum_sq_pos_of_nonneg_of_ne hx hne
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqS₂_pos : 0 < Real.sqrt S₂ := Real.sqrt_pos.mpr hS₂_pos
  rw [meanDiffRatio_of_exists_zero_eq (by omega) hx hne h0]
  constructor
  · have hle_sq : S₂ ≤ S₁ ^ 2 := sum_sq_le_sq_sum_nonneg Finset.univ fun i _ ↦ hx i
    have hle_sqrt : Real.sqrt S₂ ≤ S₁ := Real.sqrt_le_iff.mpr ⟨hS₁_nonneg, hle_sq⟩
    rw [div_le_div_iff₀ hsqn_pos (mul_pos hsqn_pos hsqS₂_pos)]
    nlinarith
  · obtain ⟨k₀, hk₀⟩ := h0
    set s := Finset.univ.erase k₀
    have hs_card : (s.card : ℝ) = (n - 1 : ℝ) := by
      have hc : s.card = n - 1 := by simp [s]
      rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
    have hS₁_eq : S₁ = ∑ i ∈ s, x i := by
      dsimp [S₁, s]
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ k₀), hk₀, zero_add]
    have hS₂_eq : S₂ = ∑ i ∈ s, x i ^ 2 := by
      dsimp [S₂, s]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ k₀), hk₀]
      ring
    have hvar_nonneg : 0 ≤ (s.card : ℝ) * ((s.card : ℝ) * S₂ - S₁ ^ 2) := by
      rw [hS₁_eq, hS₂_eq, ← sum_card_mul_sub_sum_sq s x]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [hs_card] at hvar_nonneg
    have hS₁_sq_le : S₁ ^ 2 ≤ (n - 1 : ℝ) * S₂ := by
      nlinarith
    have hS₁_le : S₁ ≤ Real.sqrt (n - 1 : ℝ) * Real.sqrt S₂ := by
      rw [← Real.sqrt_mul hn1_pos.le]
      exact Real.le_sqrt_of_sq_le hS₁_sq_le
    rw [Real.sqrt_div hn1_pos.le, div_le_div_iff₀ (mul_pos hsqn_pos hsqS₂_pos) hsqn_pos]
    nlinarith

/-- **Boundary lower equality case (`x_i = 0`)**: equality `meanDiffRatio x = 1 / √n` holds if
and only if `x` has exactly one positive coordinate and all other coordinates vanish. -/
theorem boundary_case_left_eq_iff {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) (h0 : ∃ i, x i = 0) :
    meanDiffRatio x = 1 / Real.sqrt n ↔ ∃ k, 0 < x k ∧ ∀ i, i ≠ k → x i = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set S₁ := ∑ i : Fin n, x i
  set S₂ := ∑ i : Fin n, x i ^ 2
  have hS₂_pos : 0 < S₂ := sum_sq_pos_of_nonneg_of_ne hx hne
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqS₂_pos : 0 < Real.sqrt S₂ := Real.sqrt_pos.mpr hS₂_pos
  rw [meanDiffRatio_of_exists_zero_eq (by omega) hx hne h0]
  change S₁ / (Real.sqrt n * Real.sqrt S₂) = 1 / Real.sqrt n ↔ _
  constructor
  · intro heq
    rw [div_eq_div_iff (mul_pos hsqn_pos hsqS₂_pos).ne' hsqn_pos.ne'] at heq
    have hsqrt_eq : Real.sqrt S₂ = S₁ := mul_left_cancel₀ hsqn_pos.ne' (by linarith)
    have hS₂_eq_S₁ : S₂ = S₁ ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt hS₂_pos.le]
    have hno_two : ∀ i j, i ≠ j → ¬ (0 < x i ∧ 0 < x j) := by
      intro i j hij ⟨hi_pos, hj_pos⟩
      set s := (Finset.univ.erase i).erase j
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hS₁_split : S₁ = x i + x j + ∑ m ∈ s, x m := by
        dsimp [S₁, s]
        rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) x hj_mem]
        ring
      have hS₂_split : S₂ = x i ^ 2 + x j ^ 2 + ∑ m ∈ s, x m ^ 2 := by
        dsimp [S₂, s]
        rw [← Finset.add_sum_erase Finset.univ (fun m ↦ x m ^ 2) (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) (fun m ↦ x m ^ 2) hj_mem]
        ring
      have hs_nonneg : 0 ≤ ∑ m ∈ s, x m := Finset.sum_nonneg fun m _ ↦ hx m
      have hs_sq_le : ∑ m ∈ s, x m ^ 2 ≤ (∑ m ∈ s, x m) ^ 2 :=
        sum_sq_le_sq_sum_nonneg s fun m _ ↦ hx m
      nlinarith
    have hS₁_pos : 0 < S₁ := by
      rw [← hsqrt_eq]; exact hsqS₂_pos
    obtain ⟨k, _, hxk_pos⟩ : ∃ k ∈ Finset.univ, 0 < x k := by
      by_contra hall
      push Not at hall
      have hzero : S₁ = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hx i)
      linarith
    refine ⟨k, hxk_pos, fun i hik ↦ ?_⟩
    by_contra hi0
    have hxi_pos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi0)
    exact hno_two i k hik ⟨hxi_pos, hxk_pos⟩
  · rintro ⟨k, hxk_pos, hother⟩
    have hS₁_eq : S₁ = x k := by
      dsimp [S₁]
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ k),
        Finset.sum_eq_zero (fun i hi ↦ hother i (Finset.mem_erase.mp hi).1), add_zero]
    have hS₂_eq : S₂ = x k ^ 2 := by
      dsimp [S₂]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ k),
        Finset.sum_eq_zero (fun i hi ↦ by simp [hother i (Finset.mem_erase.mp hi).1]), add_zero]
    rw [hS₁_eq, hS₂_eq, Real.sqrt_sq hxk_pos.le]
    field_simp [hsqn_pos.ne', hxk_pos.ne']

/-- **Boundary upper equality case (`x_i = 0`)**: equality
`meanDiffRatio x = √((n - 1) / n)` holds if and only if `x` vanishes at a single index and
takes a common positive value on all remaining `n - 1` indices. -/
theorem boundary_case_right_eq_iff {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hne : ∃ i j, x i ≠ x j) (h0 : ∃ i, x i = 0) :
    meanDiffRatio x = Real.sqrt ((n - 1 : ℝ) / n) ↔
      ∃ k c, 0 < c ∧ x k = 0 ∧ ∀ i, i ≠ k → x i = c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  set S₁ := ∑ i : Fin n, x i
  set S₂ := ∑ i : Fin n, x i ^ 2
  have hS₂_pos : 0 < S₂ := sum_sq_pos_of_nonneg_of_ne hx hne
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqS₂_pos : 0 < Real.sqrt S₂ := Real.sqrt_pos.mpr hS₂_pos
  rw [meanDiffRatio_of_exists_zero_eq (by omega) hx hne h0, Real.sqrt_div hn1_pos.le]
  change S₁ / (Real.sqrt n * Real.sqrt S₂) = Real.sqrt (n - 1 : ℝ) / Real.sqrt n ↔ _
  constructor
  · intro heq
    rw [div_eq_div_iff (mul_pos hsqn_pos hsqS₂_pos).ne' hsqn_pos.ne'] at heq
    have hS₁_eq_mul : S₁ = Real.sqrt (n - 1 : ℝ) * Real.sqrt S₂ :=
      mul_right_cancel₀ hsqn_pos.ne' (by linarith)
    have hS₁_sq : S₁ ^ 2 = (n - 1 : ℝ) * S₂ := by
      rw [hS₁_eq_mul, mul_pow, Real.sq_sqrt hn1_pos.le, Real.sq_sqrt hS₂_pos.le]
    obtain ⟨k₀, hk₀⟩ := h0
    set s := Finset.univ.erase k₀
    have hs_card : (s.card : ℝ) = (n - 1 : ℝ) := by
      have hc : s.card = n - 1 := by simp [s]
      rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
    have hS₁_eq : S₁ = ∑ i ∈ s, x i := by
      dsimp [S₁, s]
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ k₀), hk₀, zero_add]
    have hS₂_eq : S₂ = ∑ i ∈ s, x i ^ 2 := by
      dsimp [S₂, s]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ k₀), hk₀]
      ring
    have hsum_zero : ∑ i ∈ s, ((s.card : ℝ) * x i - ∑ j ∈ s, x j) ^ 2 = 0 := by
      rw [sum_card_mul_sub_sum_sq s x, hs_card, ← hS₁_eq, ← hS₂_eq, hS₁_sq, sub_self, mul_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hsum_zero
    have hS₁_pos : 0 < S₁ := by
      rw [hS₁_eq_mul]; exact mul_pos (Real.sqrt_pos.mpr hn1_pos) hsqS₂_pos
    refine ⟨k₀, S₁ / (n - 1 : ℝ), div_pos hS₁_pos hn1_pos, hk₀, fun i hik ↦ ?_⟩
    have hi_mem : i ∈ s := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
    have hlin : (n - 1 : ℝ) * x i - S₁ = 0 := by
      have h0i := sq_eq_zero_iff.mp (hsum_zero i hi_mem)
      rwa [hs_card, ← hS₁_eq] at h0i
    exact (eq_div_iff hn1_pos.ne').mpr (by linarith)
  · rintro ⟨k, c, hc_pos, hxk0, hother⟩
    set s := Finset.univ.erase k
    have hs_card : (s.card : ℝ) = (n - 1 : ℝ) := by
      have hc : s.card = n - 1 := by simp [s]
      rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
    have hS₁_eq : S₁ = (n - 1 : ℝ) * c := by
      dsimp [S₁]
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ k), hxk0, zero_add,
        Finset.sum_congr rfl fun i hi ↦ hother i (Finset.mem_erase.mp hi).1,
        Finset.sum_const, nsmul_eq_mul, hs_card]
    have hS₂_eq : S₂ = (n - 1 : ℝ) * c ^ 2 := by
      dsimp [S₂]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ k), hxk0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hother i (Finset.mem_erase.mp hi).1],
        Finset.sum_const, nsmul_eq_mul, hs_card]
    rw [hS₁_eq, hS₂_eq, Real.sqrt_mul hn1_pos.le, Real.sqrt_sq hc_pos.le]
    field_simp [hsqn_pos.ne', (Real.sqrt_pos.mpr hn1_pos).ne', hc_pos.ne']
    rw [Real.sq_sqrt hn1_pos.le]

/-! ### Interior Two-Value Reduction -/

/-- The canonical two-value simplex tuple `(t, …, t, 1 - (n - 1) t)` with `n - 1` coordinates equal
to `t` and final coordinate `1 - (n - 1) t`. -/
def twoValueSimplexTuple (n : ℕ) (t : ℝ) (i : Fin n) : ℝ :=
  if i.val + 1 < n then t else 1 - (n - 1 : ℝ) * t

/-- Unfolding lemma for `twoValueSimplexTuple`. -/
theorem twoValueSimplexTuple_def (n : ℕ) (t : ℝ) (i : Fin n) :
    twoValueSimplexTuple n t i = if i.val + 1 < n then t else 1 - (n - 1 : ℝ) * t :=
  rfl

/-- Strict perturbation of a positive triple `(a, b, b)` with `a < b` to `(a', a', c')` with
`a' < c'`, preserving sum and reciprocal sum while strictly increasing sum of squares. -/
private lemma exists_three_var_abb_to_aac_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ a' c',
      0 < a' ∧ a' < c' ∧
      a' + a' + c' = a + b + b ∧
      a'⁻¹ + a'⁻¹ + c'⁻¹ = a⁻¹ + b⁻¹ + b⁻¹ ∧
      a ^ 2 + b ^ 2 + b ^ 2 < a' ^ 2 + a' ^ 2 + c' ^ 2 := by
  set β := a + b + b
  set α := a⁻¹ + b⁻¹ + b⁻¹
  obtain ⟨hα, _, hαβ⟩ := threeVar_params_pos_and_gt_nine ha hab.le le_rfl hab
  set y' := threeVarMinRoot α β
  set x' := threeVarParamX α β y'
  set z' := threeVarParamZ α β y'
  have hy'_mem : y' ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β) :=
    Set.left_mem_Icc.mpr (threeVarMinRoot_lt_threeVarMaxRoot hα hαβ).le
  obtain ⟨hx'_pos, _, _, hx'z', hsum', hrecip', hprof'⟩ := threeVarParam_props hα hαβ hy'_mem
  have hx'y' : x' = y' := (threeVarParamX_eq_iff hα hαβ hy'_mem).mpr rfl
  have hy'z' : y' < z' := hx'y' ▸ hx'z'
  obtain ⟨_, ⟨hle, heq_iff⟩⟩ := three_var_sum_sq_max_min ha hab.le le_rfl hab
  have hne_sq : a ^ 2 + b ^ 2 + b ^ 2 ≠ threeVarProfile α β y' := by
    intro h
    obtain ⟨hab_eq, _⟩ := heq_iff.mp h
    linarith
  have hlt_sq : a ^ 2 + b ^ 2 + b ^ 2 < x' ^ 2 + y' ^ 2 + z' ^ 2 := by
    rw [hprof']
    exact lt_of_le_of_ne hle hne_sq
  have hsum_eq : y' + y' + z' = β := by
    change x' + y' + z' = β at hsum'
    rw [hx'y'] at hsum'
    exact hsum'
  have hrecip_eq : y'⁻¹ + y'⁻¹ + z'⁻¹ = α := by
    change x'⁻¹ + y'⁻¹ + z'⁻¹ = α at hrecip'
    rw [hx'y'] at hrecip'
    exact hrecip'
  have hsq_lt : a ^ 2 + b ^ 2 + b ^ 2 < y' ^ 2 + y' ^ 2 + z' ^ 2 := by
    rw [hx'y'] at hlt_sq
    exact hlt_sq
  exact ⟨y', z', hx'y' ▸ hx'_pos, hy'z', hsum_eq, hrecip_eq, hsq_lt⟩

/-- Strict perturbation of a positive triple `(a, a, b)` with `a < b` to `(a', c', c')` with
`a' < c'`, preserving sum and reciprocal sum while strictly decreasing sum of squares. -/
private lemma exists_three_var_aab_to_acc_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ a' c',
      0 < a' ∧ a' < c' ∧
      a' + c' + c' = a + a + b ∧
      a'⁻¹ + c'⁻¹ + c'⁻¹ = a⁻¹ + a⁻¹ + b⁻¹ ∧
      a' ^ 2 + c' ^ 2 + c' ^ 2 < a ^ 2 + a ^ 2 + b ^ 2 := by
  set β := a + a + b
  set α := a⁻¹ + a⁻¹ + b⁻¹
  obtain ⟨hα, _, hαβ⟩ := threeVar_params_pos_and_gt_nine ha le_rfl hab.le hab
  set y' := threeVarMaxRoot α β
  set x' := threeVarParamX α β y'
  set z' := threeVarParamZ α β y'
  have hy'_mem : y' ∈ Set.Icc (threeVarMinRoot α β) (threeVarMaxRoot α β) :=
    Set.right_mem_Icc.mpr (threeVarMinRoot_lt_threeVarMaxRoot hα hαβ).le
  obtain ⟨hx'_pos, _, _, hx'z', hsum', hrecip', hprof'⟩ := threeVarParam_props hα hαβ hy'_mem
  have hy'z' : y' = z' := (threeVarParamZ_eq_iff hα hαβ hy'_mem).mpr rfl
  have hx'y' : x' < y' := hy'z' ▸ hx'z'
  obtain ⟨⟨hle, heq_iff⟩, _⟩ := three_var_sum_sq_max_min ha le_rfl hab.le hab
  have hne_sq : threeVarProfile α β y' ≠ a ^ 2 + a ^ 2 + b ^ 2 := by
    intro h
    obtain ⟨haa_lt, _⟩ := heq_iff.mp h
    linarith
  have hlt_sq : x' ^ 2 + y' ^ 2 + z' ^ 2 < a ^ 2 + a ^ 2 + b ^ 2 := by
    rw [hprof']
    exact lt_of_le_of_ne hle hne_sq
  have hsum_eq : x' + y' + y' = β := by
    change x' + y' + z' = β at hsum'
    rw [← hy'z'] at hsum'
    exact hsum'
  have hrecip_eq : x'⁻¹ + y'⁻¹ + y'⁻¹ = α := by
    change x'⁻¹ + y'⁻¹ + z'⁻¹ = α at hrecip'
    rw [← hy'z'] at hrecip'
    exact hrecip'
  have hsq_lt : x' ^ 2 + y' ^ 2 + y' ^ 2 < a ^ 2 + a ^ 2 + b ^ 2 := by
    rw [← hy'z'] at hlt_sq
    exact hlt_sq
  exact ⟨x', y', hx'_pos, hx'y', hsum_eq, hrecip_eq, hsq_lt⟩

/-- Splitting a finite sum over `Fin n` at three pairwise distinct indices `i, j, k`. -/
private lemma sum_fin_split3 {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (g : Fin n → ℝ) :
    ∑ m : Fin n, g m =
      g i + g j + g k + ∑ m ∈ ((Finset.univ.erase i).erase j).erase k, g m := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hk_mem : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) g hj_mem,
    ← Finset.add_sum_erase ((Finset.univ.erase i).erase j) g hk_mem]
  ring

/-- Updating a tuple `y` at three pairwise distinct indices `i, j, k` with positive reals
`(a', b', c')` preserving `y i + y j + y k` and `(y i)⁻¹ + (y j)⁻¹ + (y k)⁻¹` stays in the
iso-harmonic slice `{y | (∀ m, α⁻¹ ≤ y m) ∧ ∑ m, y m = 1 ∧ ∑ m, (y m)⁻¹ = α}` and shifts the
sum of squares by `(a' ^ 2 + b' ^ 2 + c' ^ 2) - (y i ^ 2 + y j ^ 2 + y k ^ 2)`. -/
private lemma update3_mem_slice {n : ℕ} {α : ℝ} (hα : 0 < α) {y : Fin n → ℝ}
    (hy_pos : ∀ m, 0 < y m) (hy_sum : ∑ m : Fin n, y m = 1) (hy_recip : ∑ m : Fin n, (y m)⁻¹ = α)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a' b' c' : ℝ} (ha' : 0 < a') (hb' : 0 < b') (hc' : 0 < c')
    (hsum3 : a' + b' + c' = y i + y j + y k)
    (hrecip3 : a'⁻¹ + b'⁻¹ + c'⁻¹ = (y i)⁻¹ + (y j)⁻¹ + (y k)⁻¹) :
    let y' : Fin n → ℝ := Function.update (Function.update (Function.update y i a') j b') k c'
    ((∀ m, α⁻¹ ≤ y' m) ∧ ∑ m : Fin n, y' m = 1 ∧ ∑ m : Fin n, (y' m)⁻¹ = α) ∧
      ∑ m : Fin n, y' m ^ 2 - ∑ m : Fin n, y m ^ 2 =
        (a' ^ 2 + b' ^ 2 + c' ^ 2) - (y i ^ 2 + y j ^ 2 + y k ^ 2) := by
  dsimp only
  set y' : Fin n → ℝ := Function.update (Function.update (Function.update y i a') j b') k c'
  have hy'i : y' i = a' := by simp [y', hij, hik]
  have hy'j : y' j = b' := by simp [y', hjk]
  have hy'k : y' k = c' := by simp [y']
  have hy'_rem : ∀ m ∈ ((Finset.univ.erase i).erase j).erase k, y' m = y m := by
    intro m hm
    obtain ⟨hmk, hm'⟩ := Finset.mem_erase.mp hm
    obtain ⟨hmj, hm''⟩ := Finset.mem_erase.mp hm'
    obtain ⟨hmi, _⟩ := Finset.mem_erase.mp hm''
    simp [y', hmi, hmj, hmk]
  have hy'_sum : ∑ m : Fin n, y' m = 1 := by
    rw [sum_fin_split3 hij hjk hik y', hy'i, hy'j, hy'k,
      Finset.sum_congr rfl hy'_rem, hsum3, ← sum_fin_split3 hij hjk hik y, hy_sum]
  have hy'_recip : ∑ m : Fin n, (y' m)⁻¹ = α := by
    rw [sum_fin_split3 hij hjk hik (fun m ↦ (y' m)⁻¹), hy'i, hy'j, hy'k,
      Finset.sum_congr rfl fun m hm ↦ by rw [hy'_rem m hm], hrecip3,
      ← sum_fin_split3 hij hjk hik (fun m ↦ (y m)⁻¹), hy_recip]
  have hy'_pos : ∀ m, 0 < y' m := by
    intro m
    by_cases hmk : m = k
    · subst hmk; rwa [hy'k]
    · by_cases hmj : m = j
      · subst hmj; rwa [hy'j]
      · by_cases hmi : m = i
        · subst hmi; rwa [hy'i]
        · have hm_mem : m ∈ ((Finset.univ.erase i).erase j).erase k :=
            Finset.mem_erase.mpr ⟨hmk, Finset.mem_erase.mpr ⟨hmj,
              Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩⟩⟩
          rw [hy'_rem m hm_mem]
          exact hy_pos m
  have hy'_lower : ∀ m, α⁻¹ ≤ y' m := by
    intro m
    have hinv_le : (y' m)⁻¹ ≤ α := by
      rw [← hy'_recip]
      exact Finset.single_le_sum (fun r _ ↦ inv_nonneg.mpr (hy'_pos r).le) (Finset.mem_univ m)
    exact (inv_le_comm₀ hα (hy'_pos m)).mpr hinv_le
  have hy'_sq_diff :
      ∑ m : Fin n, y' m ^ 2 - ∑ m : Fin n, y m ^ 2 =
        (a' ^ 2 + b' ^ 2 + c' ^ 2) - (y i ^ 2 + y j ^ 2 + y k ^ 2) := by
    rw [sum_fin_split3 hij hjk hik (fun m ↦ y' m ^ 2),
      sum_fin_split3 hij hjk hik (fun m ↦ y m ^ 2),
      hy'i, hy'j, hy'k, Finset.sum_congr rfl fun m hm ↦ by rw [hy'_rem m hm]]
    ring
  exact ⟨⟨hy'_lower, hy'_sum, hy'_recip⟩, hy'_sq_diff⟩

/-- Every element of the iso-harmonic simplex slice for a non-constant positive tuple `x` is
itself non-constant. -/
private lemma exists_ne_of_slice {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hsum : ∑ i : Fin n, x i = 1) (hne : ∃ i j, x i ≠ x j) {y : Fin n → ℝ}
    (hy_sum : ∑ i : Fin n, y i = 1) (hy_recip : ∑ i : Fin n, (y i)⁻¹ = ∑ i : Fin n, (x i)⁻¹) :
    ∃ i j, y i ≠ y j := by
  by_contra hconst
  push Not at hconst
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp (by omega : 0 < n)
  have hsum_y : ∑ j : Fin n, y j = (n : ℝ) * y i₀ := by
    simp [Finset.sum_congr rfl fun j _ ↦ hconst j i₀]
  have hyi₀ : y i₀ = 1 / (n : ℝ) := eq_one_div_of_mul_eq_one_right (hsum_y.symm.trans hy_sum)
  have hy_all : ∀ i, y i = 1 / (n : ℝ) := fun i ↦ (hconst i i₀).trans hyi₀
  have hα_eq : ∑ i : Fin n, (x i)⁻¹ = (n : ℝ) ^ 2 := by
    rw [← hy_recip]
    simp only [hy_all, one_div, inv_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hlt := harmonicMean_lt_arithmeticMean_of_ne (fun i ↦ (hx i).le) hne
  rw [harmonicMean_of_forall_pos hx, hα_eq, arithmeticMean_def, hsum] at hlt
  rw [div_lt_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos] at hlt
  nlinarith

/-- **Interior two-value reduction**: for `n ≥ 3` and any interior non-constant simplex tuple
`x`, there exist parameters `t_min, t_max ∈ (0, 1 / (n - 1))` such that both
`twoValueSimplexTuple n t_min` and `twoValueSimplexTuple n t_max` have the same harmonic mean as
`x`, while `quadraticMean (twoValueSimplexTuple n t_max) ≤ quadraticMean x` and
`quadraticMean x ≤ quadraticMean (twoValueSimplexTuple n t_min)`. -/
theorem exists_twoValue_sandwich {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) (hne : ∃ i j, x i ≠ x j) :
    ∃ t_min ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)),
    ∃ t_max ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)),
      harmonicMean (twoValueSimplexTuple n t_min) = harmonicMean x ∧
      harmonicMean (twoValueSimplexTuple n t_max) = harmonicMean x ∧
      quadraticMean (twoValueSimplexTuple n t_max) ≤ quadraticMean x ∧
      quadraticMean x ≤ quadraticMean (twoValueSimplexTuple n t_min) := by
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1_pos : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  set α : ℝ := ∑ i : Fin n, (x i)⁻¹
  have hα_pos : 0 < α :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hx i))
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn_pos))
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
  set C : Set (Fin n → ℝ) := {y | ∀ i, α⁻¹ ≤ y i}
  set S : Set (Fin n → ℝ) := {y | (∀ i, α⁻¹ ≤ y i) ∧ ∑ i, y i = 1 ∧ ∑ i, (y i)⁻¹ = α}
  have hx_mem : x ∈ S := by
    refine ⟨fun i ↦ ?_, hsum, rfl⟩
    have hle : (x i)⁻¹ ≤ α :=
      Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hx j).le) (Finset.mem_univ i)
    exact (inv_le_comm₀ hα_pos (hx i)).mpr hle
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ i : Fin n, {y : Fin n → ℝ | α⁻¹ ≤ y i} := by
      ext y; simp [C]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hS_closed : IsClosed S := by
    have hcont_inv : ContinuousOn (fun y : Fin n → ℝ ↦ ∑ i : Fin n, (y i)⁻¹) C :=
      continuousOn_sum_fin Finset.univ (fun i y ↦ (y i)⁻¹) C fun i _ ↦
        ((continuous_apply i).continuousOn).inv₀ fun y hy ↦
          (lt_of_lt_of_le hα_inv_pos (hy i)).ne'
    have hinv_closed : IsClosed (C ∩ ((fun y : Fin n → ℝ ↦ ∑ i : Fin n, (y i)⁻¹) ⁻¹' {α})) :=
      hcont_inv.preimage_isClosed_of_isClosed hC_closed isClosed_singleton
    have hsum_closed : IsClosed {y : Fin n → ℝ | ∑ i : Fin n, y i = 1} :=
      isClosed_eq (continuous_sum_fin Finset.univ (fun i y ↦ y i) fun i _ ↦ continuous_apply i)
        continuous_const
    have heq : S = (C ∩ ((fun y : Fin n → ℝ ↦ ∑ i : Fin n, (y i)⁻¹) ⁻¹' {α})) ∩
        {y : Fin n → ℝ | ∑ i : Fin n, y i = 1} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        S, C]
      tauto
    rw [heq]
    exact hinv_closed.inter hsum_closed
  have hS_compact : IsCompact S := by
    have hsub : S ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
      intro y hy i _
      refine ⟨le_trans hα_inv_pos.le (hy.1 i), ?_⟩
      calc
        y i ≤ ∑ j : Fin n, y j :=
          Finset.single_le_sum (fun j _ ↦ le_trans hα_inv_pos.le (hy.1 j)) (Finset.mem_univ i)
        _ = 1 := hy.2.1
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hsub
  set sqSum : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, y i ^ 2
  have hcont_sq : Continuous sqSum :=
    continuous_sum_fin Finset.univ (fun i y ↦ y i ^ 2) fun i _ ↦ (continuous_apply i).pow 2
  obtain ⟨y_hi, hy_hi_mem, hy_hi_max⟩ :=
    hS_compact.exists_isMaxOn ⟨x, hx_mem⟩ hcont_sq.continuousOn
  obtain ⟨y_lo, hy_lo_mem, hy_lo_min⟩ :=
    hS_compact.exists_isMinOn ⟨x, hx_mem⟩ hcont_sq.continuousOn
  have hy_hi_pos : ∀ i, 0 < y_hi i := fun i ↦ lt_of_lt_of_le hα_inv_pos (hy_hi_mem.1 i)
  have hy_lo_pos : ∀ i, 0 < y_lo i := fun i ↦ lt_of_lt_of_le hα_inv_pos (hy_lo_mem.1 i)
  have hy_hi_no3 : ¬ ∃ i j k, y_hi i < y_hi j ∧ y_hi j < y_hi k := by
    rintro ⟨i, j, k, hij_lt, hjk_lt⟩
    have hij : i ≠ j := fun h ↦ hij_lt.ne (congrArg y_hi h)
    have hjk : j ≠ k := fun h ↦ hjk_lt.ne (congrArg y_hi h)
    have hik : i ≠ k := fun h ↦ (hij_lt.trans hjk_lt).ne (congrArg y_hi h)
    obtain ⟨a', b', c', ha', hab', hbc', hsum3, hrecip3, hsq3⟩ :=
      exists_three_var_eq_pair_gt_strict (hy_hi_pos i) hij_lt hjk_lt
    have hb' : 0 < b' := hab' ▸ ha'
    have hc' : 0 < c' := hb'.trans hbc'
    obtain ⟨hy'_mem, hsq_diff⟩ :=
      update3_mem_slice hα_pos hy_hi_pos hy_hi_mem.2.1 hy_hi_mem.2.2 hij hjk hik
        ha' hb' hc' hsum3 hrecip3
    have hle := hy_hi_max hy'_mem
    dsimp [sqSum] at hle
    linarith
  have hy_lo_no3 : ¬ ∃ i j k, y_lo i < y_lo j ∧ y_lo j < y_lo k := by
    rintro ⟨i, j, k, hij_lt, hjk_lt⟩
    have hij : i ≠ j := fun h ↦ hij_lt.ne (congrArg y_lo h)
    have hjk : j ≠ k := fun h ↦ hjk_lt.ne (congrArg y_lo h)
    have hik : i ≠ k := fun h ↦ (hij_lt.trans hjk_lt).ne (congrArg y_lo h)
    obtain ⟨a', b', c', ha', hab', hbc', hsum3, hrecip3, hsq3⟩ :=
      exists_three_var_eq_pair_lt_strict (hy_lo_pos i) hij_lt hjk_lt
    have hb' : 0 < b' := ha'.trans hab'
    have hc' : 0 < c' := hbc' ▸ hb'
    obtain ⟨hy'_mem, hsq_diff⟩ :=
      update3_mem_slice hα_pos hy_lo_pos hy_lo_mem.2.1 hy_lo_mem.2.2 hij hjk hik
        ha' hb' hc' hsum3 hrecip3
    have hle := hy_lo_min hy'_mem
    dsimp [sqSum] at hle
    linarith
  have two_val_of_no3 :
      ∀ {y : Fin n → ℝ}, (∃ i j, y i ≠ y j) → (¬ ∃ i j k, y i < y j ∧ y j < y k) →
        ∃ a b i₀ j₀, a < b ∧ y i₀ = a ∧ y j₀ = b ∧ ∀ m, y m = a ∨ y m = b := by
    intro y hne_y hno3
    obtain ⟨i₁, j₁, hij₁⟩ := hne_y
    rcases lt_or_gt_of_ne hij₁ with hlt | hgt
    · refine ⟨y i₁, y j₁, i₁, j₁, hlt, rfl, rfl, fun m ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      rcases lt_trichotomy (y m) (y i₁) with hm1 | hm1 | hm1
      · exact hno3 ⟨m, i₁, j₁, hm1, hlt⟩
      · exact hnot.1 hm1
      · rcases lt_trichotomy (y m) (y j₁) with hm2 | hm2 | hm2
        · exact hno3 ⟨i₁, m, j₁, hm1, hm2⟩
        · exact hnot.2 hm2
        · exact hno3 ⟨i₁, j₁, m, hlt, hm2⟩
    · refine ⟨y j₁, y i₁, j₁, i₁, hgt, rfl, rfl, fun m ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      rcases lt_trichotomy (y m) (y j₁) with hm1 | hm1 | hm1
      · exact hno3 ⟨m, j₁, i₁, hm1, hgt⟩
      · exact hnot.1 hm1
      · rcases lt_trichotomy (y m) (y i₁) with hm2 | hm2 | hm2
        · exact hno3 ⟨j₁, m, i₁, hm1, hm2⟩
        · exact hnot.2 hm2
        · exact hno3 ⟨j₁, i₁, m, hgt, hm2⟩
  -- Analyze maximizer `y_hi`
  obtain ⟨t_min, b_hi, i_hi, j_hi, ht_min_lt_b, hy_hi_i, hy_hi_j, hy_hi_vals⟩ :=
    two_val_of_no3 (exists_ne_of_slice (by omega) hx hsum hne hy_hi_mem.2.1 hy_hi_mem.2.2)
      hy_hi_no3
  set B : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ y_hi m = b_hi
  have hB_card_le : B.card ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    obtain ⟨j, hjB, k, hkB, hjk⟩ := Finset.one_lt_card.mp hgt1
    have hyj : y_hi j = b_hi := (Finset.mem_filter.mp hjB).2
    have hyk : y_hi k = b_hi := (Finset.mem_filter.mp hkB).2
    have hij : i_hi ≠ j := fun h ↦ ht_min_lt_b.ne (hy_hi_i.symm.trans ((congrArg y_hi h).trans hyj))
    have hik : i_hi ≠ k := fun h ↦ ht_min_lt_b.ne (hy_hi_i.symm.trans ((congrArg y_hi h).trans hyk))
    have ht_min_pos : 0 < t_min := hy_hi_i ▸ hy_hi_pos i_hi
    obtain ⟨a', c', ha', hc', hsum3, hrecip3, hsq3⟩ :=
      exists_three_var_abb_to_aac_strict ht_min_pos ht_min_lt_b
    have hsum3' : a' + a' + c' = y_hi i_hi + y_hi j + y_hi k := by
      rw [hsum3, hy_hi_i, hyj, hyk]
    have hrecip3' : a'⁻¹ + a'⁻¹ + c'⁻¹ = (y_hi i_hi)⁻¹ + (y_hi j)⁻¹ + (y_hi k)⁻¹ := by
      rw [hrecip3, hy_hi_i, hyj, hyk]
    have hsq3' : y_hi i_hi ^ 2 + y_hi j ^ 2 + y_hi k ^ 2 < a' ^ 2 + a' ^ 2 + c' ^ 2 := by
      rw [hy_hi_i, hyj, hyk]; exact hsq3
    obtain ⟨hy'_mem, hsq_diff⟩ :=
      update3_mem_slice hα_pos hy_hi_pos hy_hi_mem.2.1 hy_hi_mem.2.2 hij hjk hik
        ha' ha' (ha'.trans hc') hsum3' hrecip3'
    have hle := hy_hi_max hy'_mem
    dsimp [sqSum] at hle
    linarith
  have hB_pos : 0 < B.card :=
    Finset.card_pos.mpr ⟨j_hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j_hi, hy_hi_j⟩⟩
  have hB_eq1 : B.card = 1 := le_antisymm hB_card_le hB_pos
  obtain ⟨k_hi, hk_hi_B⟩ := Finset.card_eq_one.mp hB_eq1
  have hy_hi_k : y_hi k_hi = b_hi := by
    have hk_mem : k_hi ∈ B := hk_hi_B ▸ Finset.mem_singleton_self k_hi
    exact (Finset.mem_filter.mp hk_mem).2
  have hy_hi_other : ∀ m, m ≠ k_hi → y_hi m = t_min := by
    intro m hmk
    have hm_not_B : m ∉ B := by rw [hk_hi_B]; exact Finset.notMem_singleton.mpr hmk
    have hm_ne_b : y_hi m ≠ b_hi :=
      fun h ↦ hm_not_B (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
    exact (hy_hi_vals m).resolve_right hm_ne_b
  have hb_hi_eq : b_hi = 1 - (n - 1 : ℝ) * t_min := by
    have hsum_hi : ∑ m : Fin n, y_hi m = 1 := hy_hi_mem.2.1
    rw [← Finset.add_sum_erase Finset.univ y_hi (Finset.mem_univ k_hi), hy_hi_k,
      Finset.sum_congr rfl fun m hm ↦ hy_hi_other m (Finset.mem_erase.mp hm).1,
      Finset.sum_const, nsmul_eq_mul] at hsum_hi
    have hcard : ((Finset.univ.erase k_hi).card : ℝ) = (n - 1 : ℝ) := by
      simp [Nat.cast_sub (by omega : 1 ≤ n)]
    rw [hcard] at hsum_hi
    linarith
  have ht_min_mem : t_min ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := by
    have ht_min_pos : 0 < t_min := hy_hi_i ▸ hy_hi_pos i_hi
    have hlt_n : (n : ℝ) * t_min < 1 := by linarith [hb_hi_eq, ht_min_lt_b]
    have hlt_n1 : (n - 1 : ℝ) * t_min < 1 := by nlinarith
    exact ⟨ht_min_pos, (lt_div_iff₀ hn1_pos).mpr (by linarith)⟩
  -- Analyze minimizer `y_lo`
  obtain ⟨a_lo, t_max, i_lo, j_lo, ha_lt_t_max, hy_lo_i, hy_lo_j, hy_lo_vals⟩ :=
    two_val_of_no3 (exists_ne_of_slice (by omega) hx hsum hne hy_lo_mem.2.1 hy_lo_mem.2.2)
      hy_lo_no3
  set A : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ y_lo m = a_lo
  have hA_card_le : A.card ≤ 1 := by
    by_contra hgt1
    push Not at hgt1
    obtain ⟨i, hiA, j, hjA, hij⟩ := Finset.one_lt_card.mp hgt1
    have hyi : y_lo i = a_lo := (Finset.mem_filter.mp hiA).2
    have hyj : y_lo j = a_lo := (Finset.mem_filter.mp hjA).2
    have hjk : j ≠ j_lo := fun h ↦ ha_lt_t_max.ne (hyj.symm.trans ((congrArg y_lo h).trans hy_lo_j))
    have hik : i ≠ j_lo := fun h ↦ ha_lt_t_max.ne (hyi.symm.trans ((congrArg y_lo h).trans hy_lo_j))
    have ha_lo_pos : 0 < a_lo := hy_lo_i ▸ hy_lo_pos i_lo
    obtain ⟨a', c', ha', hc', hsum3, hrecip3, hsq3⟩ :=
      exists_three_var_aab_to_acc_strict ha_lo_pos ha_lt_t_max
    have hsum3' : a' + c' + c' = y_lo i + y_lo j + y_lo j_lo := by
      rw [hsum3, hyi, hyj, hy_lo_j]
    have hrecip3' : a'⁻¹ + c'⁻¹ + c'⁻¹ = (y_lo i)⁻¹ + (y_lo j)⁻¹ + (y_lo j_lo)⁻¹ := by
      rw [hrecip3, hyi, hyj, hy_lo_j]
    have hsq3' : a' ^ 2 + c' ^ 2 + c' ^ 2 < y_lo i ^ 2 + y_lo j ^ 2 + y_lo j_lo ^ 2 := by
      rw [hyi, hyj, hy_lo_j]; exact hsq3
    have hc'_pos : 0 < c' := ha'.trans hc'
    obtain ⟨hy'_mem, hsq_diff⟩ :=
      update3_mem_slice hα_pos hy_lo_pos hy_lo_mem.2.1 hy_lo_mem.2.2 hij hjk hik
        ha' hc'_pos hc'_pos hsum3' hrecip3'
    have hle := hy_lo_min hy'_mem
    dsimp [sqSum] at hle
    linarith
  have hA_pos : 0 < A.card :=
    Finset.card_pos.mpr ⟨i_lo, Finset.mem_filter.mpr ⟨Finset.mem_univ i_lo, hy_lo_i⟩⟩
  have hA_eq1 : A.card = 1 := le_antisymm hA_card_le hA_pos
  obtain ⟨k_lo, hk_lo_A⟩ := Finset.card_eq_one.mp hA_eq1
  have hy_lo_k : y_lo k_lo = a_lo := by
    have hk_mem : k_lo ∈ A := hk_lo_A ▸ Finset.mem_singleton_self k_lo
    exact (Finset.mem_filter.mp hk_mem).2
  have hy_lo_other : ∀ m, m ≠ k_lo → y_lo m = t_max := by
    intro m hmk
    have hm_not_A : m ∉ A := by rw [hk_lo_A]; exact Finset.notMem_singleton.mpr hmk
    have hm_ne_a : y_lo m ≠ a_lo :=
      fun h ↦ hm_not_A (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
    exact (hy_lo_vals m).resolve_left hm_ne_a
  have ha_lo_eq : a_lo = 1 - (n - 1 : ℝ) * t_max := by
    have hsum_lo : ∑ m : Fin n, y_lo m = 1 := hy_lo_mem.2.1
    rw [← Finset.add_sum_erase Finset.univ y_lo (Finset.mem_univ k_lo), hy_lo_k,
      Finset.sum_congr rfl fun m hm ↦ hy_lo_other m (Finset.mem_erase.mp hm).1,
      Finset.sum_const, nsmul_eq_mul] at hsum_lo
    have hcard : ((Finset.univ.erase k_lo).card : ℝ) = (n - 1 : ℝ) := by
      simp [Nat.cast_sub (by omega : 1 ≤ n)]
    rw [hcard] at hsum_lo
    linarith
  have ht_max_mem : t_max ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := by
    have ha_lo_pos : 0 < a_lo := hy_lo_i ▸ hy_lo_pos i_lo
    have ht_max_pos : 0 < t_max := lt_trans ha_lo_pos ha_lt_t_max
    have hlt_n1 : (n - 1 : ℝ) * t_max < 1 := by linarith [ha_lo_eq, ha_lo_pos]
    exact ⟨ht_max_pos, (lt_div_iff₀ hn1_pos).mpr (by linarith)⟩
  -- Relate `y_hi` and `y_lo` to `twoValueSimplexTuple` via `Equiv.swap`
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
  have hlast_iff : ∀ m : Fin n, m.val + 1 < n ↔ m ≠ lastIdx := by
    intro m
    constructor
    · intro hlt heq
      rw [heq] at hlt
      dsimp [lastIdx] at hlt
      omega
    · intro hne_last
      have hval_ne : m.val ≠ n - 1 := fun hv ↦ hne_last (Fin.ext hv)
      have hm_lt : m.val < n := m.isLt
      omega
  have hy_hi_perm : y_hi ∘ Equiv.swap k_hi lastIdx = twoValueSimplexTuple n t_min := by
    ext m
    simp only [Function.comp_apply, twoValueSimplexTuple_def]
    split_ifs with hlt
    · have hm_ne : m ≠ lastIdx := (hlast_iff m).mp hlt
      have hswap_ne : Equiv.swap k_hi lastIdx m ≠ k_hi := by
        intro h
        apply hm_ne
        exact (Equiv.swap k_hi lastIdx).injective
          (h.trans (Equiv.swap_apply_right k_hi lastIdx).symm)
      exact hy_hi_other _ hswap_ne
    · have hm_eq : m = lastIdx := by
        by_contra hne_last
        exact hlt ((hlast_iff m).mpr hne_last)
      subst hm_eq
      rw [Equiv.swap_apply_right, hy_hi_k, hb_hi_eq]
  have hy_lo_perm : y_lo ∘ Equiv.swap k_lo lastIdx = twoValueSimplexTuple n t_max := by
    ext m
    simp only [Function.comp_apply, twoValueSimplexTuple_def]
    split_ifs with hlt
    · have hm_ne : m ≠ lastIdx := (hlast_iff m).mp hlt
      have hswap_ne : Equiv.swap k_lo lastIdx m ≠ k_lo := by
        intro h
        apply hm_ne
        exact (Equiv.swap k_lo lastIdx).injective
          (h.trans (Equiv.swap_apply_right k_lo lastIdx).symm)
      exact hy_lo_other _ hswap_ne
    · have hm_eq : m = lastIdx := by
        by_contra hne_last
        exact hlt ((hlast_iff m).mpr hne_last)
      subst hm_eq
      rw [Equiv.swap_apply_right, hy_lo_k, ha_lo_eq]
  have hHx : harmonicMean x = (n : ℝ) / α := harmonicMean_of_forall_pos hx
  have hH_min : harmonicMean (twoValueSimplexTuple n t_min) = harmonicMean x := by
    rw [← hy_hi_perm, harmonicMean_comp_equiv, harmonicMean_of_forall_pos hy_hi_pos,
      hy_hi_mem.2.2, hHx]
  have hH_max : harmonicMean (twoValueSimplexTuple n t_max) = harmonicMean x := by
    rw [← hy_lo_perm, harmonicMean_comp_equiv, harmonicMean_of_forall_pos hy_lo_pos,
      hy_lo_mem.2.2, hHx]
  have hQ_max : quadraticMean (twoValueSimplexTuple n t_max) ≤ quadraticMean x := by
    rw [← hy_lo_perm, quadraticMean_comp_equiv, quadraticMean_def, quadraticMean_def]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hy_lo_min hx_mem) hn_real_pos.le)
  have hQ_min : quadraticMean x ≤ quadraticMean (twoValueSimplexTuple n t_min) := by
    rw [← hy_hi_perm, quadraticMean_comp_equiv, quadraticMean_def, quadraticMean_def]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hy_hi_max hx_mem) hn_real_pos.le)
  exact ⟨t_min, ht_min_mem, t_max, ht_max_mem, hH_min, hH_max, hQ_max, hQ_min⟩

end Papers.arxiv_2607_24123
