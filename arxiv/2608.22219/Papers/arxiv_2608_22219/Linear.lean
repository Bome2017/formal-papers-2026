module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Honorato-Droguett, "Linear-Time
   Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic
   Domains", arXiv:2608.22219, https://arxiv.org/abs/2608.22219. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22219.Cyclic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Domain Transformations (Sections 4 and 5)

This module formalizes the linear-domain bounded-gap lemma and linear-time reductions of
`arXiv:2608.22219` for both the uniform threshold setting (Section 4) and the adapted
order-preserving individual-threshold setting (Section 5):

## Main definitions

* `indLineScaleM`, `lineScaleM`: the scale factor
  `M = 1 + max { 1, max_{i < n-1} g_i(P) / r_{i,i+1} }` (and uniform specialization).
* `indPrefixR`, `indLineTransform`, `indLineRecover`, `lineTransform`, `lineRecover`:
  coordinate transformations and inverse recoveries for Sections 4 and 5.
* `indLineTransformM`, `indLineRecoverM`, `lineTransformM`, `lineRecoverM`: linear-time
  `Cslib.FreeM RealRAMOp` implementations with explicit `O(n)` operation counts.

## Main results

* `indLineSpread_gap_le_of_minCostOne`: any order-preserving optimal spreading solution with
  minimum `cost₁` has every gap bounded by `K * r_{i,i+1}` whenever `g_i(P) ≤ K * r_{i,i+1}`
  and `1 ≤ K`.
* `lem_bounded_gap_line_individual` (Eq. (1)) and
  `lem_bounded_gap_line` (**Lemma 1**).
* `thm_conn_edg_line_individual` (**Theorem 3**).
* `thm_conn_edg_line` (**Theorem 2**).
-/

public section

namespace Papers.arxiv_2608_22219

open Cslib (FreeM)

/-! ### Helper Monotonicity and Scale Factor Definitions -/

/-- A tuple on `ℝ` whose consecutive gaps are all nonnegative is monotone. -/
theorem monotone_of_lineGap_nonneg {n : ℕ} {X : Fin n → ℝ}
    (hX : ∀ i : Fin (n - 1), 0 ≤ lineGap X i) : Monotone X := by
  intro a b hab
  suffices h : ∀ d : ℕ, ∀ (ha : a.1 + d < n), X a ≤ X ⟨a.1 + d, ha⟩ by
    have hbd : a.1 + (b.1 - a.1) = b.1 := by omega
    have hlt : a.1 + (b.1 - a.1) < n := by omega
    have hstep := h (b.1 - a.1) hlt
    have hfin : (⟨a.1 + (b.1 - a.1), hlt⟩ : Fin n) = b := Fin.ext hbd
    rwa [hfin] at hstep
  intro d
  induction d with
  | zero =>
    intro ha
    have hfin : (⟨a.1 + 0, ha⟩ : Fin n) = a := Fin.ext (Nat.add_zero a.1)
    rw [hfin]
  | succ d ih =>
    intro ha
    have hprev : a.1 + d < n := by omega
    have hgap := hX ⟨a.1 + d, by omega⟩
    rw [lineGap_eq] at hgap
    dsimp only at hgap
    have hfin : (⟨a.1 + d + 1, by omega⟩ : Fin n) = ⟨a.1 + (d + 1), ha⟩ :=
      Fin.ext (Nat.add_assoc a.1 d 1)
    rw [hfin] at hgap
    have h1 := ih hprev
    linarith

/-- Scale factor `M = 1 + max { 1, max_{i < n-1} g_i(P) / r_{i,i+1} }` for individual thresholds
(`2` when `n ≤ 1`). -/
noncomputable def indLineScaleM {n : ℕ} (P r : Fin n → ℝ) : ℝ :=
  if h : 0 < n - 1 then
    1 + max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      (fun i : Fin (n - 1) ↦ lineGap P i / consecThreshold r i))
  else 2

/-- Scale factor `M = 1 + max { 1, max_{i < n-1} g_i(P) / r }` for uniform threshold `r`
(`2` when `n ≤ 1`). -/
noncomputable def lineScaleM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) : ℝ :=
  indLineScaleM P (fun _ ↦ r)

/-- Equation lemma for `indLineScaleM`. -/
theorem indLineScaleM_eq {n : ℕ} (P r : Fin n → ℝ) :
    indLineScaleM P r =
      if h : 0 < n - 1 then
        1 + max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
          (fun i : Fin (n - 1) ↦ lineGap P i / consecThreshold r i))
      else 2 := by rfl

/-- Equation lemma for `lineScaleM`. -/
theorem lineScaleM_eq {n : ℕ} (P : Fin n → ℝ) (r : ℝ) :
    lineScaleM P r =
      if h : 0 < n - 1 then
        1 + max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
          (fun i : Fin (n - 1) ↦ lineGap P i / r))
      else 2 := by
  unfold lineScaleM indLineScaleM
  split_ifs with h
  · congr 2
    apply Finset.sup'_congr
    · rfl
    · intro i _
      rw [consecThreshold_const]
  · rfl

/-- `indLineScaleM` is always at least `2`. -/
theorem two_le_indLineScaleM {n : ℕ} (P r : Fin n → ℝ) : 2 ≤ indLineScaleM P r := by
  rw [indLineScaleM_eq]
  split_ifs with h
  · linarith [le_max_left (1 : ℝ) (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      (fun i : Fin (n - 1) ↦ lineGap P i / consecThreshold r i))]
  · norm_num

/-- `indLineScaleM P r - 1` is at least `1`. -/
theorem one_le_indLineScaleM_sub_one {n : ℕ} (P r : Fin n → ℝ) :
    1 ≤ indLineScaleM P r - 1 := by
  linarith [two_le_indLineScaleM P r]

/-- `indLineScaleM P r - 1` is strictly positive. -/
theorem indLineScaleM_sub_one_pos {n : ℕ} (P r : Fin n → ℝ) :
    0 < indLineScaleM P r - 1 := by
  linarith [two_le_indLineScaleM P r]

/-- `lineScaleM` is always at least `2`. -/
theorem two_le_lineScaleM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) : 2 ≤ lineScaleM P r :=
  two_le_indLineScaleM P (fun _ ↦ r)

/-- `lineScaleM P r - 1` is strictly positive. -/
theorem lineScaleM_sub_one_pos {n : ℕ} (P : Fin n → ℝ) (r : ℝ) : 0 < lineScaleM P r - 1 :=
  indLineScaleM_sub_one_pos P (fun _ ↦ r)

/-- Every normalized initial gap `g_i(P) / r_{i,i+1}` is at most `M - 1`. -/
theorem lineGap_div_le_indLineScaleM_sub_one {n : ℕ} (P r : Fin n → ℝ) (i : Fin (n - 1)) :
    lineGap P i / consecThreshold r i ≤ indLineScaleM P r - 1 := by
  have h : 0 < n - 1 := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  rw [indLineScaleM_eq]
  simp only [h, ↓reduceDIte]
  have hle : lineGap P i / consecThreshold r i ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
        (fun j : Fin (n - 1) ↦ lineGap P j / consecThreshold r j) :=
    Finset.le_sup' (f := fun j : Fin (n - 1) ↦ lineGap P j / consecThreshold r j)
      (Finset.mem_univ i)
  linarith [le_max_right (1 : ℝ) (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
    (fun j : Fin (n - 1) ↦ lineGap P j / consecThreshold r j))]

/-- Every initial gap satisfies `g_i(P) ≤ (M - 1) * r_{i,i+1}`. -/
theorem lineGap_le_indLineScaleM_sub_one_mul {n : ℕ} (P : Fin n → ℝ) {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) (i : Fin (n - 1)) :
    lineGap P i ≤ (indLineScaleM P r - 1) * consecThreshold r i := by
  have hpos := consecThreshold_pos hr i
  exact (div_le_iff₀ hpos).mp (lineGap_div_le_indLineScaleM_sub_one P r i)

/-- Every initial gap in the uniform setting satisfies `g_i(P) ≤ (M - 1) * r`. -/
theorem lineGap_le_lineScaleM_sub_one_mul {n : ℕ} (P : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (i : Fin (n - 1)) : lineGap P i ≤ (lineScaleM P r - 1) * r := by
  have h := lineGap_le_indLineScaleM_sub_one_mul P (r := fun _ ↦ r) (fun _ ↦ hr) i
  rwa [consecThreshold_const] at h

/-! ### Prefix Threshold Sums and Linear Coordinate Transformations -/

/-- Prefix sum of consecutive thresholds `R_i = ∑_{j < i} r_{j, j+1}` (Section 5). -/
noncomputable def indPrefixR {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin (n - 1), if j.1 < i.1 then consecThreshold r j else 0

/-- Equation lemma for `indPrefixR`. -/
theorem indPrefixR_eq {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    indPrefixR r i = ∑ j : Fin (n - 1), if j.1 < i.1 then consecThreshold r j else 0 := by rfl

/-- `indPrefixR` vanishes at index `0`. -/
theorem indPrefixR_zero {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) :
    indPrefixR r ⟨0, hn⟩ = 0 := by
  rw [indPrefixR_eq]
  simp

/-- Consecutive difference of `indPrefixR` equals `consecThreshold r i`. -/
theorem indPrefixR_step {n : ℕ} (r : Fin n → ℝ) (i : Fin (n - 1)) :
    indPrefixR r ⟨i.1 + 1, by omega⟩ - indPrefixR r ⟨i.1, by omega⟩ = consecThreshold r i := by
  simp only [indPrefixR_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
    by_cases hlt : j.1 < i.1
    · have hlt2 : j.1 < i.1 + 1 := by omega
      simp [hlt, hlt2]
    · have hlt2 : ¬ j.1 < i.1 + 1 := by omega
      simp [hlt, hlt2]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- For uniform threshold `r`, `indPrefixR` evaluates to `i * r`. -/
theorem indPrefixR_const {n : ℕ} (r : ℝ) (i : Fin n) :
    indPrefixR (fun _ : Fin n ↦ r) i = (i.1 : ℝ) * r := by
  rw [indPrefixR_eq]
  have h1 : ∀ j : Fin (n - 1),
      (if j.1 < i.1 then consecThreshold (fun _ : Fin n ↦ r) j else 0) =
        if j.1 < i.1 then r else 0 := by
    intro j
    rw [consecThreshold_const]
  simp only [h1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  congr 1
  have hcard : (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1)).card = i.1 := by
    have hbij : Finset.card (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1)) =
        Finset.card (Finset.univ : Finset (Fin i.1)) := by
      refine Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro a _ b _ hab
        exact Fin.ext (congrArg (Fin.val (n := i.1)) hab)
      · intro k _
        have hk : k.1 < n - 1 := by omega
        exact ⟨⟨k.1, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

/-- Individual-threshold linear transformation `p'_i = (M * R_i - p_i) / (M - 1)` (Section 5). -/
noncomputable def indLineTransform {n : ℕ} (M : ℝ) (r P : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (M * indPrefixR r i - P i) / (M - 1)

/-- Individual-threshold inverse recovery `q_i = M * R_i - (M - 1) * q''_i` (Section 5). -/
noncomputable def indLineRecover {n : ℕ} (M : ℝ) (r Q'' : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ M * indPrefixR r i - (M - 1) * Q'' i

/-- Uniform linear transformation `p'_i = (i * M * r - p_i) / (M - 1)` (Section 4). -/
noncomputable def lineTransform {n : ℕ} (M r : ℝ) (P : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ((i.1 : ℝ) * M * r - P i) / (M - 1)

/-- Uniform inverse recovery `q_i = i * M * r - (M - 1) * q''_i` (Section 4). -/
noncomputable def lineRecover {n : ℕ} (M r : ℝ) (Q'' : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (i.1 : ℝ) * M * r - (M - 1) * Q'' i

/-- Equation lemma for `indLineTransform`. -/
theorem indLineTransform_eq {n : ℕ} (M : ℝ) (r P : Fin n → ℝ) (i : Fin n) :
    indLineTransform M r P i = (M * indPrefixR r i - P i) / (M - 1) := by rfl

/-- Equation lemma for `indLineRecover`. -/
theorem indLineRecover_eq {n : ℕ} (M : ℝ) (r Q'' : Fin n → ℝ) (i : Fin n) :
    indLineRecover M r Q'' i = M * indPrefixR r i - (M - 1) * Q'' i := by rfl

/-- Equation lemma for `lineTransform`. -/
theorem lineTransform_eq {n : ℕ} (M r : ℝ) (P : Fin n → ℝ) (i : Fin n) :
    lineTransform M r P i = ((i.1 : ℝ) * M * r - P i) / (M - 1) := by rfl

/-- Equation lemma for `lineRecover`. -/
theorem lineRecover_eq {n : ℕ} (M r : ℝ) (Q'' : Fin n → ℝ) (i : Fin n) :
    lineRecover M r Q'' i = (i.1 : ℝ) * M * r - (M - 1) * Q'' i := by rfl

/-- `lineTransform` coincides with `indLineTransform` for constant thresholds. -/
theorem lineTransform_eq_indLineTransform {n : ℕ} (M r : ℝ) (P : Fin n → ℝ) :
    lineTransform M r P = indLineTransform M (fun _ ↦ r) P := by
  ext i
  rw [lineTransform_eq, indLineTransform_eq, indPrefixR_const]
  ring

/-- `lineRecover` coincides with `indLineRecover` for constant thresholds. -/
theorem lineRecover_eq_indLineRecover {n : ℕ} (M r : ℝ) (Q'' : Fin n → ℝ) :
    lineRecover M r Q'' = indLineRecover M (fun _ ↦ r) Q'' := by
  ext i
  rw [lineRecover_eq, indLineRecover_eq, indPrefixR_const]
  ring

/-- Gap formula for `indLineTransform`. -/
theorem lineGap_indLineTransform {n : ℕ} (M : ℝ) (r X : Fin n → ℝ) (i : Fin (n - 1)) :
    lineGap (indLineTransform M r X) i =
      (M * consecThreshold r i - lineGap X i) / (M - 1) := by
  rw [lineGap_eq, lineGap_eq, indLineTransform_eq, indLineTransform_eq, ← sub_div]
  congr 1
  rw [← indPrefixR_step r i]
  ring

/-- Gap formula for `indLineRecover`. -/
theorem lineGap_indLineRecover {n : ℕ} (M : ℝ) (r Y : Fin n → ℝ) (i : Fin (n - 1)) :
    lineGap (indLineRecover M r Y) i =
      M * consecThreshold r i - (M - 1) * lineGap Y i := by
  rw [lineGap_eq, lineGap_eq, indLineRecover_eq, indLineRecover_eq, ← indPrefixR_step r i]
  ring

/-- Pointwise distance scaling under `indLineTransform`. -/
theorem dist_indLineTransform {n : ℕ} {M : ℝ} (hM : 1 < M) (r P Q : Fin n → ℝ) (i : Fin n) :
    dist (indLineTransform M r P i) (indLineTransform M r Q i) =
      dist (P i) (Q i) / (M - 1) := by
  have hM1 : 0 < M - 1 := by linarith
  simp only [Real.dist_eq, indLineTransform_eq, ← sub_div]
  have hsub : M * indPrefixR r i - P i - (M * indPrefixR r i - Q i) = -(P i - Q i) := by ring
  rw [hsub, abs_div, abs_neg, abs_of_pos hM1]

/-- Pointwise distance scaling under `indLineRecover`. -/
theorem dist_indLineRecover {n : ℕ} {M : ℝ} (hM : 1 < M) (r P Q'' : Fin n → ℝ) (i : Fin n) :
    dist (P i) (indLineRecover M r Q'' i) =
      (M - 1) * dist (indLineTransform M r P i) (Q'' i) := by
  have hM1 : 0 < M - 1 := by linarith
  simp only [Real.dist_eq, indLineRecover_eq, indLineTransform_eq]
  have hsub : P i - (M * indPrefixR r i - (M - 1) * Q'' i) =
      (M - 1) * (Q'' i - (M * indPrefixR r i - P i) / (M - 1)) := by
    field_simp [hM1.ne']
    ring
  rw [hsub, abs_mul, abs_of_pos hM1, abs_sub_comm]

/-- Left-inverse identity `indLineRecover M r (indLineTransform M r P) = P`. -/
theorem indLineRecover_indLineTransform {n : ℕ} {M : ℝ} (hM : M ≠ 1) (r P : Fin n → ℝ) :
    indLineRecover M r (indLineTransform M r P) = P := by
  have hM1 : M - 1 ≠ 0 := sub_ne_zero.mpr hM
  ext i
  rw [indLineRecover_eq, indLineTransform_eq]
  field_simp [hM1]
  ring

/-- Monotonicity and upper gap bound of `indLineTransform (indLineScaleM P r) r P`. -/
theorem indLineTransform_monotone_and_gaps {n : ℕ} {P r : Fin n → ℝ}
    (hP : Monotone P) (hr : ∀ j, 0 < r j) :
    let M := indLineScaleM P r
    let P' := indLineTransform M r P
    Monotone P' ∧
      ∀ i : Fin (n - 1),
        consecThreshold r i / (M - 1) ≤ lineGap P' i ∧
        lineGap P' i ≤ (M / (M - 1)) * consecThreshold r i := by
  intro M P'
  have hM1 : 0 < M - 1 := indLineScaleM_sub_one_pos P r
  have hbounds : ∀ i : Fin (n - 1),
      consecThreshold r i / (M - 1) ≤ lineGap P' i ∧
      lineGap P' i ≤ (M / (M - 1)) * consecThreshold r i := by
    intro i
    rw [show lineGap P' i = (M * consecThreshold r i - lineGap P i) / (M - 1) from
      lineGap_indLineTransform M r P i]
    have hgap_nonneg : 0 ≤ lineGap P i := lineGap_nonneg_of_monotone hP i
    have hgap_le : lineGap P i ≤ (M - 1) * consecThreshold r i :=
      lineGap_le_indLineScaleM_sub_one_mul P hr i
    constructor
    · rw [div_le_div_iff_of_pos_right hM1]
      linarith
    · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hM1]
      linarith
  refine ⟨monotone_of_lineGap_nonneg fun i ↦ ?_, hbounds⟩
  exact le_trans (div_nonneg (consecThreshold_pos hr i).le hM1.le) (hbounds i).1

/-! ### Bounded-Gap Lemma (Lemma 1 and Equation (1)) -/

/-- Unified bounded-gap property (covering both **Lemma 1** and **Equation (1)**):
if `g_i(P) ≤ K * r_{i,i+1}` for all `i` with `1 ≤ K`, then ANY order-preserving optimal
Points-Spreading solution `Q` that minimizes `cost₁` among optimal solutions (in particular,
*every* order-preserving `minSum`-optimal solution) satisfies `g_i(Q) ≤ K * r_{i,i+1}` for
every `i : Fin (n - 1)`. -/
theorem indLineSpread_gap_le_of_minCostOne {n : ℕ} (obj : Objective)
    {P Q r : Fin n → ℝ} {K : ℝ} (hK : 1 ≤ K) (hr : ∀ j, 0 < r j)
    (hP_gap : ∀ i : Fin (n - 1), lineGap P i ≤ K * consecThreshold r i)
    (hQ_feas : IsIndLineSpreadFeasible r Q)
    (hQ_opt : ∀ Q' : Fin n → ℝ, IsIndLineSpreadFeasible r Q' →
      lineCost obj P Q ≤ lineCost obj P Q')
    (hQ_min1 : ∀ Q' : Fin n → ℝ, IsIndLineSpreadFeasible r Q' →
      lineCost obj P Q' = lineCost obj P Q → lineCostOne P Q ≤ lineCostOne P Q')
    (i : Fin (n - 1)) :
    lineGap Q i ≤ K * consecThreshold r i := by
  by_contra hgt
  push Not at hgt
  set u := K * consecThreshold r i
  set lam := lineGap Q i - u
  have hri : 0 < consecThreshold r i := consecThreshold_pos hr i
  have hu_ge : consecThreshold r i ≤ u := by
    have := mul_le_mul_of_nonneg_right hK hri.le
    simpa only [one_mul] using this
  have hlam : 0 < lam := by linarith
  let i0 : Fin n := ⟨i.1, by omega⟩
  let i1 : Fin n := ⟨i.1 + 1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    dsimp only [i0, i1] at this
    omega
  have hQ_gaps : ∀ j : Fin (n - 1), consecThreshold r j ≤ lineGap Q j :=
    (isIndLineSpreadFeasible_iff.mp hQ_feas).2
  have hPi_le : P i1 - P i0 ≤ u := by
    simpa only [lineGap_eq, i0, i1] using hP_gap i
  have hQi_eq : Q i1 - Q i0 = u + lam := by
    have : lineGap Q i = Q i1 - Q i0 := lineGap_eq Q i
    linarith
  -- Construct a strictly better feasible perturbation `Q'` in each of the 3 cases.
  have hexists : ∃ Q' : Fin n → ℝ, IsIndLineSpreadFeasible r Q' ∧
      (∀ k : Fin n, dist (P k) (Q' k) ≤ dist (P k) (Q k)) ∧
      lineCostOne P Q' < lineCostOne P Q := by
    by_cases h1 : P i0 < Q i0
    · -- Case 1: `p_i < q_i`; shift point `i + 1` left by `lam`.
      let Q' : Fin n → ℝ := Function.update Q i1 (Q i1 - lam)
      have hQ'_gaps : ∀ j : Fin (n - 1), consecThreshold r j ≤ lineGap Q' j := by
        intro j
        rw [lineGap_eq]
        by_cases hji : j = i
        · subst hji
          change consecThreshold r j ≤ Q' i1 - Q' i0
          simp only [Q', Function.update_self, Function.update_of_ne hi01]
          linarith
        · by_cases hj1 : j.1 = i.1 + 1
          · have hleft : (⟨j.1, by omega⟩ : Fin n) = i1 := Fin.ext hj1
            have hright : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i1 := by
              intro h; have := congrArg Fin.val h; dsimp only [i1] at this; omega
            rw [hleft]
            simp only [Q', Function.update_self, Function.update_of_ne hright]
            have := hQ_gaps j
            rw [lineGap_eq, hleft] at this
            linarith
          · have hleft : (⟨j.1, by omega⟩ : Fin n) ≠ i1 := by
              intro h; have := congrArg Fin.val h; dsimp only [i1] at this; exact hj1 this
            have hright : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i1 := by
              intro h
              have := congrArg Fin.val h
              dsimp only [i1] at this
              exact hji (Fin.ext (by omega))
            simp only [Q', Function.update_of_ne hleft, Function.update_of_ne hright]
            rw [← lineGap_eq]
            exact hQ_gaps j
      have hQ'_feas : IsIndLineSpreadFeasible r Q' :=
        isIndLineSpreadFeasible_iff.mpr
          ⟨monotone_of_lineGap_nonneg fun j ↦ le_trans (consecThreshold_pos hr j).le (hQ'_gaps j),
           hQ'_gaps⟩
      have hdist_i1 : dist (P i1) (Q' i1) < dist (P i1) (Q i1) := by
        simp only [Q', Function.update_self, Real.dist_eq]
        have hpos1 : 0 < (Q i1 - lam) - P i1 := by linarith
        have hpos2 : 0 < Q i1 - P i1 := by linarith
        rw [abs_sub_comm (P i1), abs_sub_comm (P i1), abs_of_pos hpos1, abs_of_pos hpos2]
        linarith
      have hdist_le : ∀ k : Fin n, dist (P k) (Q' k) ≤ dist (P k) (Q k) := by
        intro k
        by_cases hk : k = i1
        · subst hk; exact hdist_i1.le
        · simp only [Q', Function.update_of_ne hk, le_rfl]
      refine ⟨Q', hQ'_feas, hdist_le, ?_⟩
      rw [lineCostOne_eq_sum_dist, lineCostOne_eq_sum_dist]
      exact Finset.sum_lt_sum (fun k _ ↦ hdist_le k) ⟨i1, Finset.mem_univ _, hdist_i1⟩
    · by_cases h2 : Q i1 < P i1
      · -- Case 2: `q_{i+1} < p_{i+1}`; shift point `i` right by `lam`.
        let Q' : Fin n → ℝ := Function.update Q i0 (Q i0 + lam)
        have hQ'_gaps : ∀ j : Fin (n - 1), consecThreshold r j ≤ lineGap Q' j := by
          intro j
          rw [lineGap_eq]
          by_cases hji : j = i
          · subst hji
            change consecThreshold r j ≤ Q' i1 - Q' i0
            simp only [Q', Function.update_self, Function.update_of_ne hi01.symm]
            linarith
          · by_cases hj0 : j.1 + 1 = i.1
            · have hright : (⟨j.1 + 1, by omega⟩ : Fin n) = i0 := Fin.ext hj0
              have hleft : (⟨j.1, by omega⟩ : Fin n) ≠ i0 := by
                intro h; have := congrArg Fin.val h; dsimp only [i0] at this; omega
              rw [hright]
              simp only [Q', Function.update_self, Function.update_of_ne hleft]
              have := hQ_gaps j
              rw [lineGap_eq, hright] at this
              linarith
            · have hleft : (⟨j.1, by omega⟩ : Fin n) ≠ i0 := by
                intro h
                have := congrArg Fin.val h
                dsimp only [i0] at this
                exact hji (Fin.ext this)
              have hright : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i0 := by
                intro h; have := congrArg Fin.val h; dsimp only [i0] at this; exact hj0 this
              simp only [Q', Function.update_of_ne hleft, Function.update_of_ne hright]
              rw [← lineGap_eq]
              exact hQ_gaps j
        have hQ'_feas : IsIndLineSpreadFeasible r Q' :=
          isIndLineSpreadFeasible_iff.mpr
            ⟨monotone_of_lineGap_nonneg fun j ↦
              le_trans (consecThreshold_pos hr j).le (hQ'_gaps j),
             hQ'_gaps⟩
        have hdist_i0 : dist (P i0) (Q' i0) < dist (P i0) (Q i0) := by
          simp only [Q', Function.update_self, Real.dist_eq]
          have hpos1 : 0 < P i0 - (Q i0 + lam) := by linarith
          have hpos2 : 0 < P i0 - Q i0 := by linarith
          rw [abs_of_pos hpos1, abs_of_pos hpos2]
          linarith
        have hdist_le : ∀ k : Fin n, dist (P k) (Q' k) ≤ dist (P k) (Q k) := by
          intro k
          by_cases hk : k = i0
          · subst hk; exact hdist_i0.le
          · simp only [Q', Function.update_of_ne hk, le_rfl]
        refine ⟨Q', hQ'_feas, hdist_le, ?_⟩
        rw [lineCostOne_eq_sum_dist, lineCostOne_eq_sum_dist]
        exact Finset.sum_lt_sum (fun k _ ↦ hdist_le k) ⟨i0, Finset.mem_univ _, hdist_i0⟩
      · -- Case 3: `q_i ≤ p_i` and `p_{i+1} ≤ q_{i+1}`; place `[x, x + u]` around `[p_i, p_{i+1}]`.
        push Not at h1 h2
        let x : ℝ := max (Q i0) (P i1 - u)
        have hQi0_le_x : Q i0 ≤ x := le_max_left _ _
        have hx_le_Pi0 : x ≤ P i0 := max_le h1 (by linarith)
        have hPi1_le_xu : P i1 ≤ x + u := by linarith [le_max_right (Q i0) (P i1 - u)]
        have hxu_le_Qi1 : x + u ≤ Q i1 := by
          have : x ≤ Q i1 - u := max_le (by linarith) (by linarith)
          linarith
        let Q' : Fin n → ℝ := Function.update (Function.update Q i0 x) i1 (x + u)
        have hQ'_i0 : Q' i0 = x := by
          simp only [Q', Function.update_of_ne hi01, Function.update_self]
        have hQ'_i1 : Q' i1 = x + u := by
          simp only [Q', Function.update_self]
        have hQ'_other : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → Q' k = Q k := by
          intro k hk0 hk1
          simp only [Q', Function.update_of_ne hk1, Function.update_of_ne hk0]
        have hQ'_gaps : ∀ j : Fin (n - 1), consecThreshold r j ≤ lineGap Q' j := by
          intro j
          rw [lineGap_eq]
          by_cases hji : j = i
          · subst hji
            change consecThreshold r j ≤ Q' i1 - Q' i0
            rw [hQ'_i1, hQ'_i0]
            linarith
          · by_cases hj0 : j.1 + 1 = i.1
            · have hright : (⟨j.1 + 1, by omega⟩ : Fin n) = i0 := Fin.ext hj0
              have hleft0 : (⟨j.1, by omega⟩ : Fin n) ≠ i0 := by
                intro h; have := congrArg Fin.val h; dsimp only [i0] at this; omega
              have hleft1 : (⟨j.1, by omega⟩ : Fin n) ≠ i1 := by
                intro h; have := congrArg Fin.val h; dsimp only [i1] at this; omega
              rw [hright, hQ'_i0, hQ'_other _ hleft0 hleft1]
              have := hQ_gaps j
              rw [lineGap_eq, hright] at this
              linarith
            · by_cases hj1 : j.1 = i.1 + 1
              · have hleft : (⟨j.1, by omega⟩ : Fin n) = i1 := Fin.ext hj1
                have hright0 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i0 := by
                  intro h; have := congrArg Fin.val h; dsimp only [i0] at this; omega
                have hright1 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i1 := by
                  intro h; have := congrArg Fin.val h; dsimp only [i1] at this; omega
                rw [hleft, hQ'_i1, hQ'_other _ hright0 hright1]
                have := hQ_gaps j
                rw [lineGap_eq, hleft] at this
                linarith
              · have hl0 : (⟨j.1, by omega⟩ : Fin n) ≠ i0 := by
                  intro h; have := congrArg Fin.val h; dsimp only [i0] at this
                  exact hji (Fin.ext this)
                have hl1 : (⟨j.1, by omega⟩ : Fin n) ≠ i1 := by
                  intro h; have := congrArg Fin.val h; dsimp only [i1] at this; exact hj1 this
                have hr0 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i0 := by
                  intro h; have := congrArg Fin.val h; dsimp only [i0] at this; exact hj0 this
                have hr1 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i1 := by
                  intro h; have := congrArg Fin.val h; dsimp only [i1] at this
                  exact hji (Fin.ext (by omega))
                rw [hQ'_other _ hl0 hl1, hQ'_other _ hr0 hr1, ← lineGap_eq]
                exact hQ_gaps j
        have hQ'_feas : IsIndLineSpreadFeasible r Q' :=
          isIndLineSpreadFeasible_iff.mpr
            ⟨monotone_of_lineGap_nonneg fun j ↦ le_trans (consecThreshold_pos hr j).le (hQ'_gaps j),
             hQ'_gaps⟩
        have hdi0 : dist (P i0) (Q' i0) = P i0 - x := by
          rw [hQ'_i0, Real.dist_eq, abs_of_nonneg (by linarith)]
        have hdi0_0 : dist (P i0) (Q i0) = P i0 - Q i0 := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        have hdi1 : dist (P i1) (Q' i1) = (x + u) - P i1 := by
          rw [hQ'_i1, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        have hdi1_0 : dist (P i1) (Q i1) = Q i1 - P i1 := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        have hdist_le : ∀ k : Fin n, dist (P k) (Q' k) ≤ dist (P k) (Q k) := by
          intro k
          by_cases hk0 : k = i0
          · subst hk0; rw [hdi0, hdi0_0]; linarith
          · by_cases hk1 : k = i1
            · subst hk1; rw [hdi1, hdi1_0]; linarith
            · rw [hQ'_other k hk0 hk1]
        have hlt_one : dist (P i0) (Q' i0) < dist (P i0) (Q i0) ∨
            dist (P i1) (Q' i1) < dist (P i1) (Q i1) := by
          by_contra hnot
          push Not at hnot
          linarith [hdi0, hdi0_0, hdi1, hdi1_0, hnot.1, hnot.2]
        refine ⟨Q', hQ'_feas, hdist_le, ?_⟩
        rw [lineCostOne_eq_sum_dist, lineCostOne_eq_sum_dist]
        rcases hlt_one with hlt0 | hlt1
        · exact Finset.sum_lt_sum (fun k _ ↦ hdist_le k) ⟨i0, Finset.mem_univ _, hlt0⟩
        · exact Finset.sum_lt_sum (fun k _ ↦ hdist_le k) ⟨i1, Finset.mem_univ _, hlt1⟩
  obtain ⟨Q', hQ'_feas, hdist_le, hlt1⟩ := hexists
  have hcost_le : lineCost obj P Q' ≤ lineCost obj P Q := by
    have h := lineCost_le_mul_of_dist_le obj zero_le_one (P := P) (Q := Q') (P' := P) (Q' := Q)
      fun k ↦ by simpa only [one_mul] using hdist_le k
    simpa only [one_mul] using h
  have hcost_eq : lineCost obj P Q' = lineCost obj P Q :=
    le_antisymm hcost_le (hQ_opt Q' hQ'_feas)
  linarith [hQ_min1 Q' hQ'_feas hcost_eq]

/-- **Equation (1)**:
for either objective on the individual-threshold linear domain (`r_i > 0`), there exists an
order-preserving optimal Points-Spreading solution `Q` satisfying
`r_{i,i+1} ≤ g_i(Q) ≤ (M - 1) * r_{i,i+1}` for every `i : Fin (n - 1)`. -/
theorem lem_bounded_gap_line_individual {n : ℕ} (obj : Objective) {P r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) :
    ∃ Q : Fin n → ℝ, IsIndLineSpreadFeasible r Q ∧
      lineCost obj P Q = optIndLineSpread obj P r ∧
      ∀ i : Fin (n - 1),
        consecThreshold r i ≤ lineGap Q i ∧
        lineGap Q i ≤ (indLineScaleM P r - 1) * consecThreshold r i := by
  obtain ⟨Q, hQ_feas, hQ_opt, hQ_min1⟩ := exists_optimal_indLineSpread obj P hr
  refine ⟨Q, hQ_feas, hQ_opt, fun i ↦ ⟨(isIndLineSpreadFeasible_iff.mp hQ_feas).2 i, ?_⟩⟩
  exact indLineSpread_gap_le_of_minCostOne obj (one_le_indLineScaleM_sub_one P r) hr
    (lineGap_le_indLineScaleM_sub_one_mul P hr) hQ_feas
    (fun Q' hQ' ↦ hQ_opt.symm ▸ optIndLineSpread_le obj hQ') hQ_min1 i

/-- **Lemma 1**:
for either objective on the line (`r > 0`, monotone `P`), there is an order-preserving optimal
Points-Spreading solution `Q` for `(P, r)` such that `r ≤ g_i(Q) ≤ (M - 1) * r` for every
`i : Fin (n - 1)`, where `M = lineScaleM P r`. -/
theorem lem_bounded_gap_line {n : ℕ} (obj : Objective) {P : Fin n → ℝ} (hP : Monotone P)
    {r : ℝ} (hr : 0 < r) :
    ∃ Q : Fin n → ℝ, IsOrderedLineSpreadFeasible r Q ∧
      lineCost obj P Q = optLineSpread obj P r ∧
      ∀ i : Fin (n - 1), r ≤ lineGap Q i ∧ lineGap Q i ≤ (lineScaleM P r - 1) * r := by
  obtain ⟨Q, hQ_feas, hQ_opt, hQ_gaps⟩ :=
    lem_bounded_gap_line_individual obj (P := P) (r := fun _ ↦ r) (fun _ ↦ hr)
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [isOrderedLineSpreadFeasible_iff]
    obtain ⟨hmono, hgap⟩ := isIndLineSpreadFeasible_iff.mp hQ_feas
    exact ⟨hmono, fun i ↦ by simpa only [consecThreshold_const] using hgap i⟩
  · rw [hQ_opt, optLineSpread_eq_optIndLineSpread_const obj hP r]
  · intro i
    simpa only [consecThreshold_const, lineScaleM] using hQ_gaps i

/-! ### Theorem 3: Individual Thresholds on a Line (Section 5) -/

/-- **Theorem 3 (Connectivity → Spreading direction)**:
for monotone `P` and positive individual thresholds `r`, transforming `P` to
`P' = indLineTransform (indLineScaleM P r) r P` satisfies
`OPT_conn(P) = (M - 1) * OPT_spread(P')` for both objectives. -/
theorem thm_conn_edg_line_individual_conn_to_spread {n : ℕ} (obj : Objective)
    {P r : Fin n → ℝ} (hP : Monotone P) (hr : ∀ j, 0 < r j) :
    optIndLineConn obj P r =
      (indLineScaleM P r - 1) *
        optIndLineSpread obj (indLineTransform (indLineScaleM P r) r P) r := by
  set M := indLineScaleM P r
  set P' := indLineTransform M r P
  have hM2 : 2 ≤ M := two_le_indLineScaleM P r
  have hM1 : 0 < M - 1 := indLineScaleM_sub_one_pos P r
  have hMgt1 : 1 < M := by linarith
  obtain ⟨_, hP'_gaps⟩ := indLineTransform_monotone_and_gaps hP hr
  apply le_antisymm
  · -- Backward: optimal spreading solution `Q''` for `P'` recovers feasible conn `Q` for `P`.
    obtain ⟨Q'', hQ''_feas, hQ''_opt, hQ''_min1⟩ := exists_optimal_indLineSpread obj P' hr
    have hK_ge : 1 ≤ M / (M - 1) := by
      rw [one_le_div hM1]
      linarith
    have hQ''_upper : ∀ i : Fin (n - 1),
        lineGap Q'' i ≤ (M / (M - 1)) * consecThreshold r i :=
      indLineSpread_gap_le_of_minCostOne obj hK_ge hr (fun i ↦ (hP'_gaps i).2) hQ''_feas
        (fun R hR ↦ hQ''_opt.symm ▸ optIndLineSpread_le obj hR) hQ''_min1
    let Q := indLineRecover M r Q''
    have hQ_gap_bounds : ∀ i : Fin (n - 1),
        0 ≤ lineGap Q i ∧ lineGap Q i ≤ consecThreshold r i := by
      intro i
      rw [show lineGap Q i = M * consecThreshold r i - (M - 1) * lineGap Q'' i from
        lineGap_indLineRecover M r Q'' i]
      have hlo := (isIndLineSpreadFeasible_iff.mp hQ''_feas).2 i
      have hhi := hQ''_upper i
      have hmul_hi : (M - 1) * lineGap Q'' i ≤ M * consecThreshold r i := by
        have := mul_le_mul_of_nonneg_left hhi hM1.le
        have heq : (M - 1) * (M / (M - 1) * consecThreshold r i) = M * consecThreshold r i := by
          field_simp [hM1.ne']
        linarith
      have hmul_lo : (M - 1) * consecThreshold r i ≤ (M - 1) * lineGap Q'' i :=
        mul_le_mul_of_nonneg_left hlo hM1.le
      constructor <;> linarith
    have hQ_feas : IsIndLineConnFeasible r Q :=
      isIndLineConnFeasible_iff.mpr
        ⟨monotone_of_lineGap_nonneg fun i ↦ (hQ_gap_bounds i).1, fun i ↦ (hQ_gap_bounds i).2⟩
    have hcost_eq : lineCost obj P Q = (M - 1) * lineCost obj P' Q'' :=
      lineCost_scale obj hM1.le fun i ↦ dist_indLineRecover hMgt1 r P Q'' i
    calc optIndLineConn obj P r
        ≤ lineCost obj P Q := optIndLineConn_le obj hQ_feas
      _ = (M - 1) * lineCost obj P' Q'' := hcost_eq
      _ = (M - 1) * optIndLineSpread obj P' r := by rw [hQ''_opt]
  · -- Forward: optimal conn solution `Q` for `P` transforms to feasible spreading `Q'` for `P'`.
    obtain ⟨Q, hQ_feas, hQ_opt, _⟩ := exists_optimal_indLineConn obj P hr
    let Q' := indLineTransform M r Q
    have hQ'_gaps : ∀ i : Fin (n - 1), consecThreshold r i ≤ lineGap Q' i := by
      intro i
      rw [show lineGap Q' i = (M * consecThreshold r i - lineGap Q i) / (M - 1) from
        lineGap_indLineTransform M r Q i, le_div_iff₀ hM1]
      linarith [(isIndLineConnFeasible_iff.mp hQ_feas).2 i]
    have hQ'_feas : IsIndLineSpreadFeasible r Q' :=
      isIndLineSpreadFeasible_iff.mpr
        ⟨monotone_of_lineGap_nonneg fun i ↦ le_trans (consecThreshold_pos hr i).le (hQ'_gaps i),
         hQ'_gaps⟩
    have hcost_eq : lineCost obj P Q = (M - 1) * lineCost obj P' Q' := by
      apply lineCost_scale obj hM1.le
      intro i
      rw [dist_indLineTransform hMgt1 r P Q i]
      field_simp [hM1.ne']
    calc (M - 1) * optIndLineSpread obj P' r
        ≤ (M - 1) * lineCost obj P' Q' :=
          mul_le_mul_of_nonneg_left (optIndLineSpread_le obj hQ'_feas) hM1.le
      _ = lineCost obj P Q := hcost_eq.symm
      _ = optIndLineConn obj P r := hQ_opt

/-- **Theorem 3 (Spreading → Connectivity direction)**:
for monotone `P` and positive individual thresholds `r`, transforming `P` to
`P' = indLineTransform (indLineScaleM P r) r P` satisfies
`OPT_spread(P) = (M - 1) * OPT_conn(P')` for both objectives. -/
theorem thm_conn_edg_line_individual_spread_to_conn {n : ℕ} (obj : Objective)
    {P r : Fin n → ℝ} (hr : ∀ j, 0 < r j) :
    optIndLineSpread obj P r =
      (indLineScaleM P r - 1) *
        optIndLineConn obj (indLineTransform (indLineScaleM P r) r P) r := by
  set M := indLineScaleM P r
  set P' := indLineTransform M r P
  have hM2 : 2 ≤ M := two_le_indLineScaleM P r
  have hM1 : 0 < M - 1 := indLineScaleM_sub_one_pos P r
  have hMgt1 : 1 < M := by linarith
  apply le_antisymm
  · -- Backward: optimal conn `Q''` for `P'` recovers feasible spreading `Q` for `P`.
    obtain ⟨Q'', hQ''_feas, hQ''_opt, _⟩ := exists_optimal_indLineConn obj P' hr
    let Q := indLineRecover M r Q''
    have hQ_gaps : ∀ i : Fin (n - 1), consecThreshold r i ≤ lineGap Q i := by
      intro i
      rw [show lineGap Q i = M * consecThreshold r i - (M - 1) * lineGap Q'' i from
        lineGap_indLineRecover M r Q'' i]
      have hmul := mul_le_mul_of_nonneg_left ((isIndLineConnFeasible_iff.mp hQ''_feas).2 i) hM1.le
      linarith
    have hQ_feas : IsIndLineSpreadFeasible r Q :=
      isIndLineSpreadFeasible_iff.mpr
        ⟨monotone_of_lineGap_nonneg fun i ↦ le_trans (consecThreshold_pos hr i).le (hQ_gaps i),
         hQ_gaps⟩
    have hcost_eq : lineCost obj P Q = (M - 1) * lineCost obj P' Q'' :=
      lineCost_scale obj hM1.le fun i ↦ dist_indLineRecover hMgt1 r P Q'' i
    calc optIndLineSpread obj P r
        ≤ lineCost obj P Q := optIndLineSpread_le obj hQ_feas
      _ = (M - 1) * lineCost obj P' Q'' := hcost_eq
      _ = (M - 1) * optIndLineConn obj P' r := by rw [hQ''_opt]
  · -- Forward: bounded-gap optimal spreading `Q` for `P` transforms to feasible conn `Q'` for `P'`.
    obtain ⟨Q, _, hQ_opt, hQ_gaps⟩ := lem_bounded_gap_line_individual obj (P := P) hr
    let Q' := indLineTransform M r Q
    have hQ'_bounds : ∀ i : Fin (n - 1),
        0 ≤ lineGap Q' i ∧ lineGap Q' i ≤ consecThreshold r i := by
      intro i
      rw [show lineGap Q' i = (M * consecThreshold r i - lineGap Q i) / (M - 1) from
        lineGap_indLineTransform M r Q i]
      have hlo := (hQ_gaps i).1
      have hhi := (hQ_gaps i).2
      constructor
      · exact div_nonneg (by linarith [consecThreshold_pos hr i]) hM1.le
      · rw [div_le_iff₀ hM1]
        linarith
    have hQ'_feas : IsIndLineConnFeasible r Q' :=
      isIndLineConnFeasible_iff.mpr
        ⟨monotone_of_lineGap_nonneg fun i ↦ (hQ'_bounds i).1, fun i ↦ (hQ'_bounds i).2⟩
    have hcost_eq : lineCost obj P Q = (M - 1) * lineCost obj P' Q' := by
      apply lineCost_scale obj hM1.le
      intro i
      rw [dist_indLineTransform hMgt1 r P Q i]
      field_simp [hM1.ne']
    calc (M - 1) * optIndLineConn obj P' r
        ≤ (M - 1) * lineCost obj P' Q' :=
          mul_le_mul_of_nonneg_left (optIndLineConn_le obj hQ'_feas) hM1.le
      _ = lineCost obj P Q := hcost_eq.symm
      _ = optIndLineSpread obj P r := hQ_opt

/-- **Theorem 3 (Combined bidirectional statement)**:
for monotone `P` and positive individual thresholds `r`, the transformation
`P' = indLineTransform (indLineScaleM P r) r P` satisfies both
`OPT_conn(P) = (M - 1) * OPT_spread(P')` and `OPT_spread(P) = (M - 1) * OPT_conn(P')`
for both objectives, preserving the initial point order. -/
theorem thm_conn_edg_line_individual {n : ℕ} (obj : Objective)
    {P r : Fin n → ℝ} (hP : Monotone P) (hr : ∀ j, 0 < r j) :
    Monotone (indLineTransform (indLineScaleM P r) r P) ∧
    optIndLineConn obj P r =
      (indLineScaleM P r - 1) *
        optIndLineSpread obj (indLineTransform (indLineScaleM P r) r P) r ∧
    optIndLineSpread obj P r =
      (indLineScaleM P r - 1) *
        optIndLineConn obj (indLineTransform (indLineScaleM P r) r P) r :=
  ⟨(indLineTransform_monotone_and_gaps hP hr).1,
   thm_conn_edg_line_individual_conn_to_spread obj hP hr,
   thm_conn_edg_line_individual_spread_to_conn obj hr⟩

/-! ### Theorem 2: Uniform Linear Transformations (Section 4) -/

/-- **Theorem 2**:
for `r > 0` and monotone `P`, transforming `P` into `P' = lineTransform (lineScaleM P r) r P`
satisfies `OPT_conn(P) = (M - 1) * OPT_spread(P')` and `OPT_spread(P) = (M - 1) * OPT_conn(P')`
for the unrestricted linear problems and both `minSum` and `minMax` objectives. -/
theorem thm_conn_edg_line {n : ℕ} (obj : Objective) {P : Fin n → ℝ} (hP : Monotone P)
    {r : ℝ} (hr : 0 < r) :
    Monotone (lineTransform (lineScaleM P r) r P) ∧
    optLineConn obj P r =
      (lineScaleM P r - 1) * optLineSpread obj (lineTransform (lineScaleM P r) r P) r ∧
    optLineSpread obj P r =
      (lineScaleM P r - 1) * optLineConn obj (lineTransform (lineScaleM P r) r P) r := by
  have htr : lineTransform (lineScaleM P r) r P =
      indLineTransform (indLineScaleM P (fun _ ↦ r)) (fun _ ↦ r) P :=
    lineTransform_eq_indLineTransform (lineScaleM P r) r P
  obtain ⟨hP'_mono, h1, h2⟩ :=
    thm_conn_edg_line_individual obj hP (r := fun _ ↦ r) (fun _ ↦ hr)
  rw [← htr] at hP'_mono h1 h2
  refine ⟨hP'_mono, ?_, ?_⟩
  · rw [optLineConn_eq_optIndLineConn_const obj hP r,
      optLineSpread_eq_optIndLineSpread_const obj hP'_mono r]
    exact h1
  · rw [optLineSpread_eq_optIndLineSpread_const obj hP r,
      optLineConn_eq_optIndLineConn_const obj hP'_mono r]
    exact h2

/-! ### Linear-Time Real-RAM Implementations for Sections 4 and 5 -/

/-- Compute `max 1 (max_{i < k} g_i(P) / r_{i,i+1})` in `5 * k` Real-RAM operations. -/
def indMaxRatioM {n : ℕ} (P r : Fin n → ℝ) : (k : ℕ) → k ≤ n - 1 → FreeM RealRAMOp ℝ
  | 0, _ => pure 1
  | k + 1, hk => do
    let acc ← indMaxRatioM P r k (by omega)
    let gap ← RealRAMOp.doSub (P ⟨k + 1, by omega⟩) (P ⟨k, by omega⟩)
    let rsum ← RealRAMOp.doAdd (r ⟨k, by omega⟩) (r ⟨k + 1, by omega⟩)
    let thresh ← RealRAMOp.doDiv rsum 2
    let ratio ← RealRAMOp.doDiv gap thresh
    RealRAMOp.doMax acc ratio

/-- Evaluation of `indMaxRatioM`. -/
theorem eval_indMaxRatioM {n : ℕ} (P r : Fin n → ℝ) (k : ℕ) (hk : k ≤ n - 1) :
    (indMaxRatioM P r k hk).eval RealRAMOp.honest =
      if h : 0 < k then
        max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
          (fun i : Fin k ↦ lineGap P ⟨i.1, by omega⟩ / consecThreshold r ⟨i.1, by omega⟩))
      else 1 := by
  induction k with
  | zero =>
    simp [indMaxRatioM]
  | succ m ih =>
    unfold indMaxRatioM
    rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind,
      RealRAMOp.eval_doMax, ih (by omega), RealRAMOp.eval_doSub, RealRAMOp.eval_doAdd,
      RealRAMOp.eval_doDiv, RealRAMOp.eval_doDiv]
    have hpos : 0 < m + 1 := Nat.succ_pos m
    simp only [hpos, ↓reduceDIte]
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte]
      rw [max_assoc]
      congr 1
      have hsup :
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩)
            (fun i : Fin (m + 1) ↦
              lineGap P ⟨i.1, by omega⟩ / consecThreshold r ⟨i.1, by omega⟩) =
          max
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
              (fun i : Fin m ↦
                lineGap P ⟨i.1, by omega⟩ / consecThreshold r ⟨i.1, by omega⟩))
            (lineGap P ⟨m, by omega⟩ / consecThreshold r ⟨m, by omega⟩) := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro i _
          by_cases hlt : i.1 < m
          · exact le_trans (Finset.le_sup' (f := fun j : Fin m ↦
              lineGap P ⟨j.1, by omega⟩ / consecThreshold r ⟨j.1, by omega⟩)
              (Finset.mem_univ ⟨i.1, hlt⟩)) (le_max_left _ _)
          · have hmeq : i.1 = m := by omega
            have hval : lineGap P ⟨i.1, by omega⟩ / consecThreshold r ⟨i.1, by omega⟩ =
                lineGap P ⟨m, by omega⟩ / consecThreshold r ⟨m, by omega⟩ := by
              congr 2 <;> exact Fin.ext hmeq
            rw [hval]
            exact le_max_right _ _
        · rw [max_le_iff]
          constructor
          · rw [Finset.sup'_le_iff]
            intro j _
            exact Finset.le_sup' (f := fun i : Fin (m + 1) ↦
              lineGap P ⟨i.1, by omega⟩ / consecThreshold r ⟨i.1, by omega⟩)
              (Finset.mem_univ ⟨j.1, by omega⟩)
          · exact Finset.le_sup' (f := fun i : Fin (m + 1) ↦
              lineGap P ⟨i.1, by omega⟩ / consecThreshold r ⟨i.1, by omega⟩)
              (Finset.mem_univ ⟨m, Nat.lt_succ_self m⟩)
      rw [hsup, lineGap_eq, consecThreshold_eq]
    · have hm0 : m = 0 := by omega
      subst hm0
      simp only [lt_irrefl, ↓reduceDIte]
      congr 1
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext x
        simp [Fin.eq_zero x]
      have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩)
          (fun i : Fin 1 ↦ lineGap P ⟨i.1, by omega⟩ / consecThreshold r ⟨i.1, by omega⟩) =
          lineGap P ⟨0, by omega⟩ / consecThreshold r ⟨0, by omega⟩ := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro i _
          have hi0 : i.1 = 0 := by omega
          have hval : lineGap P ⟨i.1, by omega⟩ / consecThreshold r ⟨i.1, by omega⟩ =
              lineGap P ⟨0, by omega⟩ / consecThreshold r ⟨0, by omega⟩ := by
            congr 2 <;> exact Fin.ext hi0
          rw [hval]
        · exact Finset.le_sup' (f := fun i : Fin 1 ↦
            lineGap P ⟨i.1, by omega⟩ / consecThreshold r ⟨i.1, by omega⟩)
            (Finset.mem_univ ⟨0, hpos⟩)
      rw [hsup, lineGap_eq, consecThreshold_eq]

/-- Operation count of `indMaxRatioM`: exactly `5 * k` Real-RAM ops. -/
theorem count_indMaxRatioM {n : ℕ} (P r : Fin n → ℝ) (k : ℕ) (hk : k ≤ n - 1) :
    (indMaxRatioM P r k hk).countQueries RealRAMOp.honest = 5 * k := by
  induction k with
  | zero =>
    simp [indMaxRatioM]
  | succ m ih =>
    unfold indMaxRatioM
    rw [FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_bind,
      FreeM.countQueries_bind, FreeM.countQueries_bind, RealRAMOp.count_doMax, ih (by omega),
      RealRAMOp.count_doSub, RealRAMOp.count_doAdd, RealRAMOp.count_doDiv, RealRAMOp.count_doDiv]
    omega

/-- Linear-time Real-RAM computation of `indLineScaleM P r`. -/
def indLineScaleMM {n : ℕ} (P r : Fin n → ℝ) : FreeM RealRAMOp ℝ := do
  let mx ← indMaxRatioM P r (n - 1) le_rfl
  RealRAMOp.doAdd 1 mx

/-- `indLineScaleMM` evaluates to `indLineScaleM P r`. -/
theorem eval_indLineScaleMM {n : ℕ} (P r : Fin n → ℝ) :
    (indLineScaleMM P r).eval RealRAMOp.honest = indLineScaleM P r := by
  unfold indLineScaleMM
  rw [FreeM.eval_bind, eval_indMaxRatioM, RealRAMOp.eval_doAdd, indLineScaleM_eq]
  split_ifs with h
  · rfl
  · norm_num

/-- `indLineScaleMM` uses `5 * (n - 1) + 1` Real-RAM operations. -/
theorem count_indLineScaleMM {n : ℕ} (P r : Fin n → ℝ) :
    (indLineScaleMM P r).countQueries RealRAMOp.honest = 5 * (n - 1) + 1 := by
  unfold indLineScaleMM
  rw [FreeM.countQueries_bind, count_indMaxRatioM, RealRAMOp.count_doAdd]

/-- Compute all prefix sums `R_0, ..., R_{k-1}` in a single linear pass (`≤ 3 * k` ops). -/
def indPrefixRPrefixM {n : ℕ} (r : Fin n → ℝ) :
    (k : ℕ) → k ≤ n → FreeM RealRAMOp (Fin k → ℝ)
  | 0, _ => pure Fin.elim0
  | 1, _ => pure (fun _ ↦ 0)
  | k + 2, hk => do
    let prev ← indPrefixRPrefixM r (k + 1) (by omega)
    let rsum ← RealRAMOp.doAdd (r ⟨k, by omega⟩) (r ⟨k + 1, by omega⟩)
    let thresh ← RealRAMOp.doDiv rsum 2
    let next ← RealRAMOp.doAdd (prev ⟨k, Nat.lt_succ_self k⟩) thresh
    pure (Fin.snoc prev next)

/-- Evaluation of `indPrefixRPrefixM`. -/
theorem eval_indPrefixRPrefixM {n : ℕ} (r : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (indPrefixRPrefixM r k hk).eval RealRAMOp.honest =
      fun i : Fin k ↦ indPrefixR r ⟨i.1, by omega⟩ := by
  induction k with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      ext i
      have hi : i.1 = 0 := by omega
      simp only [indPrefixRPrefixM, FreeM.eval_pure]
      have hfin : (⟨i.1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hi
      rw [hfin, indPrefixR_zero]
    | succ m' =>
      unfold indPrefixRPrefixM
      rw [FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_pure,
        ih (by omega), RealRAMOp.eval_doAdd, RealRAMOp.eval_doDiv, RealRAMOp.eval_doAdd]
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, Fin.val_last]
        have hstep := indPrefixR_step r ⟨m', by omega⟩
        rw [consecThreshold_eq] at hstep
        linarith
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]

/-- Operation count of `indPrefixRPrefixM`. -/
theorem count_indPrefixRPrefixM {n : ℕ} (r : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (indPrefixRPrefixM r k hk).countQueries RealRAMOp.honest = 3 * (k - 1) := by
  induction k with
  | zero =>
    simp [indPrefixRPrefixM]
  | succ m ih =>
    cases m with
    | zero =>
      simp [indPrefixRPrefixM]
    | succ m' =>
      unfold indPrefixRPrefixM
      rw [FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_bind,
        FreeM.countQueries_bind, FreeM.countQueries_pure, ih (by omega),
        RealRAMOp.count_doAdd, RealRAMOp.count_doDiv, RealRAMOp.count_doAdd]
      omega

/-- Linear-time Real-RAM transformation for individual thresholds (Theorem 3):
computes `(M, P')` in `O(n)` operations. -/
def indLineTransformM {n : ℕ} (P r : Fin n → ℝ) : FreeM RealRAMOp (ℝ × (Fin n → ℝ)) := do
  let M ← indLineScaleMM P r
  let R ← indPrefixRPrefixM r n le_rfl
  let Mm1 ← RealRAMOp.doSub M 1
  let P' ← mapFinM n fun i ↦ do
    let mR ← RealRAMOp.doMul M (R i)
    let num ← RealRAMOp.doSub mR (P i)
    RealRAMOp.doDiv num Mm1
  pure (M, P')

/-- `indLineTransformM` computes `(indLineScaleM P r, indLineTransform M r P)`. -/
theorem eval_indLineTransformM {n : ℕ} (P r : Fin n → ℝ) :
    (indLineTransformM P r).eval RealRAMOp.honest =
      (indLineScaleM P r, indLineTransform (indLineScaleM P r) r P) := by
  unfold indLineTransformM
  rw [FreeM.eval_bind, eval_indLineScaleMM, FreeM.eval_bind, eval_indPrefixRPrefixM,
    FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_pure, eval_mapFinM]
  refine Prod.ext rfl ?_
  ext i
  dsimp only
  rw [FreeM.eval_bind, FreeM.eval_bind, RealRAMOp.eval_doSub, RealRAMOp.eval_doMul,
    RealRAMOp.eval_doSub, RealRAMOp.eval_doDiv, indLineTransform_eq]

/-- `indLineTransformM` runs in `O(n)` Real-RAM operations (`≤ 11 * n + 2`). -/
theorem count_indLineTransformM {n : ℕ} (P r : Fin n → ℝ) :
    (indLineTransformM P r).countQueries RealRAMOp.honest ≤ 11 * n + 2 := by
  unfold indLineTransformM
  rw [FreeM.countQueries_bind, count_indLineScaleMM, FreeM.countQueries_bind,
    count_indPrefixRPrefixM, FreeM.countQueries_bind, FreeM.countQueries_bind,
    FreeM.countQueries_pure, count_mapFinM]
  have hmap :
      (∑ i : Fin n,
        (do
          let mR ← RealRAMOp.doMul ((indLineScaleMM P r).eval RealRAMOp.honest)
            (((indPrefixRPrefixM r n le_rfl).eval RealRAMOp.honest) i)
          let num ← RealRAMOp.doSub mR (P i)
          RealRAMOp.doDiv num
            ((RealRAMOp.doSub ((indLineScaleMM P r).eval RealRAMOp.honest) 1).eval
              RealRAMOp.honest)).countQueries RealRAMOp.honest) = 3 * n := by
    have hterm : ∀ i : Fin n,
        (do
          let mR ← RealRAMOp.doMul ((indLineScaleMM P r).eval RealRAMOp.honest)
            (((indPrefixRPrefixM r n le_rfl).eval RealRAMOp.honest) i)
          let num ← RealRAMOp.doSub mR (P i)
          RealRAMOp.doDiv num
            ((RealRAMOp.doSub ((indLineScaleMM P r).eval RealRAMOp.honest) 1).eval
              RealRAMOp.honest)).countQueries RealRAMOp.honest = 3 := by
      intro i
      rw [FreeM.countQueries_bind, FreeM.countQueries_bind,
        RealRAMOp.count_doMul, RealRAMOp.count_doSub, RealRAMOp.count_doDiv]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hmap, RealRAMOp.count_doSub]
  omega

/-- Linear-time Real-RAM recovery for individual thresholds (Theorem 3). -/
def indLineRecoverM {n : ℕ} (M : ℝ) (r Q'' : Fin n → ℝ) : FreeM RealRAMOp (Fin n → ℝ) := do
  let R ← indPrefixRPrefixM r n le_rfl
  let Mm1 ← RealRAMOp.doSub M 1
  mapFinM n fun i ↦ do
    let mR ← RealRAMOp.doMul M (R i)
    let scaled ← RealRAMOp.doMul Mm1 (Q'' i)
    RealRAMOp.doSub mR scaled

/-- `indLineRecoverM` evaluates to `indLineRecover M r Q''`. -/
theorem eval_indLineRecoverM {n : ℕ} (M : ℝ) (r Q'' : Fin n → ℝ) :
    (indLineRecoverM M r Q'').eval RealRAMOp.honest = indLineRecover M r Q'' := by
  unfold indLineRecoverM
  rw [FreeM.eval_bind, eval_indPrefixRPrefixM, FreeM.eval_bind, eval_mapFinM]
  ext i
  rw [FreeM.eval_bind, FreeM.eval_bind, RealRAMOp.eval_doSub, RealRAMOp.eval_doMul,
    RealRAMOp.eval_doMul, RealRAMOp.eval_doSub, indLineRecover_eq]

/-- `indLineRecoverM` runs in `O(n)` Real-RAM operations (`≤ 6 * n + 1`). -/
theorem count_indLineRecoverM {n : ℕ} (M : ℝ) (r Q'' : Fin n → ℝ) :
    (indLineRecoverM M r Q'').countQueries RealRAMOp.honest ≤ 6 * n + 1 := by
  unfold indLineRecoverM
  rw [FreeM.countQueries_bind, count_indPrefixRPrefixM, FreeM.countQueries_bind, count_mapFinM]
  have hterm : ∀ i : Fin n,
      (do
        let mR ← RealRAMOp.doMul M (((indPrefixRPrefixM r n le_rfl).eval RealRAMOp.honest) i)
        let scaled ← RealRAMOp.doMul ((RealRAMOp.doSub M 1).eval RealRAMOp.honest) (Q'' i)
        RealRAMOp.doSub mR scaled).countQueries RealRAMOp.honest = 3 := by
    intro i
    rw [FreeM.countQueries_bind, FreeM.countQueries_bind,
      RealRAMOp.count_doMul, RealRAMOp.count_doMul, RealRAMOp.count_doSub]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [RealRAMOp.count_doSub]
  omega

/-- Linear-time Real-RAM transformation for the uniform linear setting (Theorem 2). -/
def lineTransformM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) : FreeM RealRAMOp (ℝ × (Fin n → ℝ)) := do
  let M ← indLineScaleMM P (fun _ ↦ r)
  let Mr ← RealRAMOp.doMul M r
  let Mm1 ← RealRAMOp.doSub M 1
  let P' ← mapFinM n fun i ↦ do
    let iMr ← RealRAMOp.doMul (i.1 : ℝ) Mr
    let num ← RealRAMOp.doSub iMr (P i)
    RealRAMOp.doDiv num Mm1
  pure (M, P')

/-- `lineTransformM` computes `(lineScaleM P r, lineTransform (lineScaleM P r) r P)`. -/
theorem eval_lineTransformM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) :
    (lineTransformM P r).eval RealRAMOp.honest =
      (lineScaleM P r, lineTransform (lineScaleM P r) r P) := by
  unfold lineTransformM
  rw [FreeM.eval_bind, eval_indLineScaleMM, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind,
    FreeM.eval_pure, eval_mapFinM]
  refine Prod.ext (by rfl) ?_
  ext i
  dsimp only
  rw [FreeM.eval_bind, FreeM.eval_bind, RealRAMOp.eval_doMul, RealRAMOp.eval_doSub,
    RealRAMOp.eval_doMul, RealRAMOp.eval_doSub, RealRAMOp.eval_doDiv, lineTransform_eq]
  change ((i.1 : ℝ) * (indLineScaleM P (fun _ ↦ r) * r) - P i) /
      (indLineScaleM P (fun _ ↦ r) - 1) =
    ((i.1 : ℝ) * indLineScaleM P (fun _ ↦ r) * r - P i) / (indLineScaleM P (fun _ ↦ r) - 1)
  ring

/-- `lineTransformM` runs in `O(n)` Real-RAM operations (`≤ 8 * n + 3`). -/
theorem count_lineTransformM {n : ℕ} (P : Fin n → ℝ) (r : ℝ) :
    (lineTransformM P r).countQueries RealRAMOp.honest ≤ 8 * n + 3 := by
  unfold lineTransformM
  rw [FreeM.countQueries_bind, count_indLineScaleMM, FreeM.countQueries_bind,
    FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_pure, count_mapFinM]
  have hterm : ∀ i : Fin n,
      (do
        let iMr ← RealRAMOp.doMul (i.1 : ℝ)
          ((RealRAMOp.doMul ((indLineScaleMM P (fun _ ↦ r)).eval RealRAMOp.honest) r).eval
            RealRAMOp.honest)
        let num ← RealRAMOp.doSub iMr (P i)
        RealRAMOp.doDiv num
          ((RealRAMOp.doSub ((indLineScaleMM P (fun _ ↦ r)).eval RealRAMOp.honest) 1).eval
            RealRAMOp.honest)).countQueries RealRAMOp.honest = 3 := by
    intro i
    rw [FreeM.countQueries_bind, FreeM.countQueries_bind,
      RealRAMOp.count_doMul, RealRAMOp.count_doSub, RealRAMOp.count_doDiv]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [RealRAMOp.count_doMul, RealRAMOp.count_doSub]
  omega

/-- Linear-time Real-RAM recovery for the uniform linear setting (Theorem 2). -/
def lineRecoverM {n : ℕ} (M r : ℝ) (Q'' : Fin n → ℝ) : FreeM RealRAMOp (Fin n → ℝ) := do
  let Mr ← RealRAMOp.doMul M r
  let Mm1 ← RealRAMOp.doSub M 1
  mapFinM n fun i ↦ do
    let iMr ← RealRAMOp.doMul (i.1 : ℝ) Mr
    let scaled ← RealRAMOp.doMul Mm1 (Q'' i)
    RealRAMOp.doSub iMr scaled

/-- `lineRecoverM` evaluates to `lineRecover M r Q''`. -/
theorem eval_lineRecoverM {n : ℕ} (M r : ℝ) (Q'' : Fin n → ℝ) :
    (lineRecoverM M r Q'').eval RealRAMOp.honest = lineRecover M r Q'' := by
  unfold lineRecoverM
  rw [FreeM.eval_bind, FreeM.eval_bind, eval_mapFinM]
  ext i
  rw [FreeM.eval_bind, FreeM.eval_bind, RealRAMOp.eval_doMul, RealRAMOp.eval_doSub,
    RealRAMOp.eval_doMul, RealRAMOp.eval_doMul, RealRAMOp.eval_doSub, lineRecover_eq]
  ring

/-- `lineRecoverM` runs in `3 * n + 2` Real-RAM operations. -/
theorem count_lineRecoverM {n : ℕ} (M r : ℝ) (Q'' : Fin n → ℝ) :
    (lineRecoverM M r Q'').countQueries RealRAMOp.honest = 3 * n + 2 := by
  unfold lineRecoverM
  rw [FreeM.countQueries_bind, FreeM.countQueries_bind, count_mapFinM]
  have hterm : ∀ i : Fin n,
      (do
        let iMr ← RealRAMOp.doMul (i.1 : ℝ) ((RealRAMOp.doMul M r).eval RealRAMOp.honest)
        let scaled ← RealRAMOp.doMul ((RealRAMOp.doSub M 1).eval RealRAMOp.honest) (Q'' i)
        RealRAMOp.doSub iMr scaled).countQueries RealRAMOp.honest = 3 := by
    intro i
    rw [FreeM.countQueries_bind, FreeM.countQueries_bind,
      RealRAMOp.count_doMul, RealRAMOp.count_doMul, RealRAMOp.count_doSub]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [RealRAMOp.count_doMul, RealRAMOp.count_doSub]
  omega

end Papers.arxiv_2608_22219
