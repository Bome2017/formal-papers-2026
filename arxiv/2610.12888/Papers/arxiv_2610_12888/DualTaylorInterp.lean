module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Sun, "Numerical Smoothness and Error
   Analysis for Evolution Equations", arXiv:2610.12888v1, https://arxiv.org/abs/2610.12888v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalTaylor
public import Papers.arxiv_2610_12888.QuadraticForms

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dual Midpoint Partition and Piecewise Taylor Interpolation Bounds

Formalization of the dual midpoint partition, piecewise degree-`≤ p` Taylor interpolant `u^I`, and
`L²`, `L¹`, and `L^∞` interpolation bounds `(\ref{uI})` from Chapter 2, Section 2.3 of Tong Sun,
*Numerical Smoothness and Error Analysis for Evolution Equations* (`arXiv:2610.12888`).

## Main declarations

- `dualLeft`, `dualRight`, `dualNodeIcc`, `dualNodeIcc_val`: dual midpoint cell endpoints and
  bundled uniform grid nodes on `[a, b]`.
- `piecewiseTaylorInterp`, `piecewiseTaylorInterp_eq_on_dualIco`,
  `piecewiseTaylorInterp_eq_on_dualIoo`, `piecewiseTaylorInterp_eq_left`,
  `piecewiseTaylorInterp_eq_central`, `piecewiseTaylorInterp_eq_right`,
  `piecewiseTaylorInterpLp`, `evalPiecewisePolyLp`: piecewise Taylor interpolant `u^I` and `L^q`
  embeddings of `u^I` and `u^R`.
- `setIntegral_sq_intervalRepr_sub_piecewiseTaylorInterp_le`,
  `exists_norm_sub_piecewiseTaylorInterpLp_le_two`,
  `setIntegral_abs_intervalRepr_sub_piecewiseTaylorInterp_le`,
  `exists_norm_sub_piecewiseTaylorInterpLp_le_one`,
  `abs_intervalRepr_sub_piecewiseTaylorInterp_le`,
  `exists_norm_sub_piecewiseTaylorInterpLp_le_top`: optimal `O(h^{p+1})` interpolation estimates
  in `L²`, `L¹`, and `L^∞` on `[a, b]`.

## Source correspondence

- `chapter02.tex`, lines 213–284.

-/

namespace Papers.arxiv_2610_12888

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Polynomial

/-! ### Dual Midpoint Partition and Piecewise Taylor Interpolant -/

/-- Left endpoint of the `m`-th dual midpoint cell (`0 ≤ m ≤ N`): `a` for `m = 0` and
`x_{m - 1/2}` for `1 ≤ m ≤ N`. -/
def dualLeft (a b : ℝ) (N : ℕ) (m : Fin (N + 1)) : ℝ :=
  if m.1 = 0 then a else midNode a b N (m.1 - 1)

/-- Definitional unfolding of `dualLeft`. -/
theorem dualLeft_def (a b : ℝ) (N : ℕ) (m : Fin (N + 1)) :
    dualLeft a b N m = if m.1 = 0 then a else midNode a b N (m.1 - 1) := by
  unfold dualLeft; rfl

/-- Right endpoint of the `m`-th dual midpoint cell (`0 ≤ m ≤ N`): `x_{m + 1/2}` for `m < N` and
`b` for `m = N`. -/
def dualRight (a b : ℝ) (N : ℕ) (m : Fin (N + 1)) : ℝ :=
  if m.1 = N then b else midNode a b N m.1

/-- Definitional unfolding of `dualRight`. -/
theorem dualRight_def (a b : ℝ) (N : ℕ) (m : Fin (N + 1)) :
    dualRight a b N m = if m.1 = N then b else midNode a b N m.1 := by
  unfold dualRight; rfl

/-- The `m`-th uniform grid node `x_m` (`0 ≤ m ≤ N`) bundled as an element of `Icc a b`. -/
def dualNodeIcc {a b : ℝ} (hab : a < b) (N : ℕ) (m : Fin (N + 1)) : Icc a b :=
  ⟨Real.uniformMeshNode a b N m.1,
    ⟨by simpa [Real.uniformMeshNode_zero] using
      Real.uniformMeshNode_mono hab.le N (Nat.zero_le m.1),
     by by_cases hN : N = 0
        · subst hN; simp [Real.uniformMeshNode_zero, hab.le]
        · simpa [Real.uniformMeshNode_self a b hN] using
            Real.uniformMeshNode_mono hab.le N (Nat.lt_succ_iff.mp m.2)⟩⟩

/-- Coordinate value of `dualNodeIcc`. -/
@[simp]
theorem dualNodeIcc_val {a b : ℝ} (hab : a < b) (N : ℕ) (m : Fin (N + 1)) :
    (dualNodeIcc hab N m).1 = Real.uniformMeshNode a b N m.1 := by
  unfold dualNodeIcc; rfl

private lemma poly_continuous (P : ℝ[X]) : Continuous fun x : ℝ ↦ P.eval x := by
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact continuous_const.mul (continuous_pow (n + 1))

private lemma continuous_memLp_Ioo {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) (q : ℝ≥0∞) :
    MemLp f q (volume.restrict (Ioo a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ hx ↦
      hC _ (Ioo_subset_Icc_self hx)))

private lemma dualLeft_ge_a {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (m : Fin (N + 1)) :
    a ≤ dualLeft a b N m := by
  rw [dualLeft_def]; split_ifs
  · exact le_rfl
  · exact (a_lt_midNode_zero hab hN).le.trans (midNode_mono hab hN (Nat.zero_le _))

private lemma dualRight_le_b {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (m : Fin (N + 1)) :
    dualRight a b N m ≤ b := by
  rw [dualRight_def]; split_ifs
  · exact le_rfl
  · exact (midNode_mono hab hN (by omega)).trans (midNode_pred_lt_b hab hN).le

private lemma dualLeft_lt_dualRight {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (m : Fin (N + 1)) : dualLeft a b N m < dualRight a b N m := by
  by_cases hm0 : m.1 = 0 <;> by_cases hmN : m.1 = N <;> simp only [dualLeft_def, dualRight_def,
    hm0, hmN, show (0 : ℕ) ≠ N by omega, show N ≠ 0 by omega, ↓reduceIte]
  · omega
  · exact a_lt_midNode_zero hab hN
  · exact midNode_pred_lt_b hab hN
  · exact midNode_strictMono hab hN (by omega)

private lemma dualLeft_mem_Icc {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (m : Fin (N + 1)) :
    dualLeft a b N m ∈ Icc a b :=
  ⟨dualLeft_ge_a hab hN m, (dualLeft_lt_dualRight hab hN m).le.trans (dualRight_le_b hab hN m)⟩

private lemma dualRight_mem_Icc {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (m : Fin (N + 1)) :
    dualRight a b N m ∈ Icc a b :=
  ⟨(dualLeft_ge_a hab hN m).trans (dualLeft_lt_dualRight hab hN m).le, dualRight_le_b hab hN m⟩

private lemma dualRight_sub_dualLeft_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (m : Fin (N + 1)) : dualRight a b N m - dualLeft a b N m ≤ Real.uniformMeshStep a b N := by
  have hh := Real.uniformMeshStep_pos hab hN
  by_cases hm0 : m.1 = 0 <;> by_cases hmN : m.1 = N <;> simp only [dualLeft_def, dualRight_def,
    hm0, hmN, show (0 : ℕ) ≠ N by omega, show N ≠ 0 by omega, ↓reduceIte]
  · omega
  · rw [midNode_eq_add_half_step, Real.uniformMeshNode_zero]; linarith
  · rw [midNode_pred_eq_sub_half_step a b N hN, Real.uniformMeshNode_self a b (by omega)]; linarith
  · rw [midNode_sub_midNode_pred a b N (by omega)]

private lemma dualNode_mem_Icc {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (m : Fin (N + 1)) :
    (dualNodeIcc hab N m).1 ∈ Icc (dualLeft a b N m) (dualRight a b N m) := by
  by_cases hm0 : m.1 = 0 <;> by_cases hmN : m.1 = N <;> simp only [dualNodeIcc_val, dualLeft_def,
    dualRight_def, hm0, hmN, show (0 : ℕ) ≠ N by omega, show N ≠ 0 by omega, ↓reduceIte]
  · omega
  · rw [Real.uniformMeshNode_zero]; exact ⟨le_rfl, (a_lt_midNode_zero hab hN).le⟩
  · rw [Real.uniformMeshNode_self a b (by omega)]; exact ⟨(midNode_pred_lt_b hab hN).le, le_rfl⟩
  · exact ⟨(midNode_pred_lt_uniformMeshNode hab hN (by omega)).le,
      (uniformMeshNode_lt_midNode hab hN m.1).le⟩

private lemma dual_Ico_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {m₁ m₂ : Fin (N + 1)} {x : ℝ}
    (h₁ : dualLeft a b N m₁ ≤ x ∧ x < dualRight a b N m₁)
    (h₂ : dualLeft a b N m₂ ≤ x ∧ x < dualRight a b N m₂) : m₁ = m₂ := by
  have hord : ∀ {u v : Fin (N + 1)}, u.1 < v.1 →
      (dualLeft a b N u ≤ x ∧ x < dualRight a b N u) →
      (dualLeft a b N v ≤ x ∧ x < dualRight a b N v) → False := by
    intro u v huv hu hv
    have hle : dualRight a b N u ≤ dualLeft a b N v := by
      rw [dualRight_def, dualLeft_def]; split_ifs with huN hv0 hv0' <;> try omega
      exact midNode_mono hab hN (by omega)
    linarith [hu.2, hv.1]
  rcases Nat.lt_trichotomy m₁.1 m₂.1 with hlt | heq | hgt
  · exact (hord hlt h₁ h₂).elim
  · exact Fin.ext heq
  · exact (hord hgt h₂ h₁).elim

private lemma exists_dual_Ico_of_mem_Ico {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : x ∈ Ico a b) :
    ∃ m : Fin (N + 1), dualLeft a b N m ≤ x ∧ x < dualRight a b N m := by
  rw [Ico_eq_Ico_midNode_biUnion hab hN] at hx
  rcases hx with (⟨hax, hx0⟩ | hxmid) | ⟨hxN, hxb⟩
  · exact ⟨⟨0, Nat.succ_pos N⟩, by simp [dualLeft_def, hax],
      by simp [dualRight_def, show (0 : ℕ) ≠ N by omega, hx0]⟩
  · obtain ⟨i, hi, hxi1, hxi2⟩ := mem_iUnion₂.mp hxmid; rw [Finset.mem_Ico] at hi
    exact ⟨⟨i, Nat.lt_succ_of_lt hi.2⟩, by simp [dualLeft_def, show i ≠ 0 by omega, hxi1],
      by simp [dualRight_def, show i ≠ N by omega, hxi2]⟩
  · exact ⟨⟨N, Nat.lt_succ_self N⟩, by simp [dualLeft_def, show N ≠ 0 by omega, hxN],
      by simp [dualRight_def, hxb]⟩

private lemma pairwiseDisjoint_dual_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    ((Finset.univ : Finset (Fin (N + 1))) : Set (Fin (N + 1))).PairwiseDisjoint
      fun m ↦ Ioo (dualLeft a b N m) (dualRight a b N m) :=
  fun _ _ _ _ hm ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hm (dual_Ico_eq hab hN ⟨hx₁.1.le, hx₁.2⟩ ⟨hx₂.1.le, hx₂.2⟩)

private lemma biUnion_dual_Ioo_ae_eq_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    (⋃ m : Fin (N + 1), Ioo (dualLeft a b N m) (dualRight a b N m)) =ᵐ[volume] Ioo a b := by
  have hsub : (⋃ m : Fin (N + 1), Ioo (dualLeft a b N m) (dualRight a b N m)) ⊆ Ioo a b :=
    iUnion_subset fun m _ hx ↦ ⟨lt_of_le_of_lt (dualLeft_ge_a hab hN m) hx.1,
      lt_of_lt_of_le hx.2 (dualRight_le_b hab hN m)⟩
  have hdiff : Ioo a b \ (⋃ m : Fin (N + 1), Ioo (dualLeft a b N m) (dualRight a b N m)) ⊆
      (Finset.univ.image fun m : Fin (N + 1) ↦ dualLeft a b N m : Set ℝ) := by
    intro x ⟨hxab, hxnot⟩
    obtain ⟨m, hmL, hmR⟩ := exists_dual_Ico_of_mem_Ico hab hN ⟨hxab.1.le, hxab.2⟩
    rcases eq_or_lt_of_le hmL with rfl | hlt
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)
    · exact (hxnot (mem_iUnion.mpr ⟨m, hlt, hmR⟩)).elim
  rw [ae_eq_set]; exact ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null hdiff (Finset.measure_zero _ volume)⟩

/-- Piecewise degree-`≤ p` Taylor interpolant `u^I` of `u ∈ W^{p+1, q}(a, b)` on the dual
midpoint partition `a = x_0 < x_{1/2} < x_{3/2} < ... < x_{N-1/2} < x_N = b` (`1 ≤ N`). -/
def piecewiseTaylorInterp {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (_hN : 1 ≤ N)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1)) (x : ℝ) : ℝ := by
  classical
  exact
    if h : ∃ m : Fin (N + 1), dualLeft a b N m ≤ x ∧ x < dualRight a b N m then
      (Sobolev.taylorPoly hab p u (dualNodeIcc hab N (Classical.choose h))).eval x
    else if x = b then
      (Sobolev.taylorPoly hab p u ⟨b, right_mem_Icc.2 hab.le⟩).eval x
    else 0

/-- On each half-open dual cell `[dualLeft a b N m, dualRight a b N m)`, `piecewiseTaylorInterp`
equals `(Sobolev.taylorPoly hab p u (dualNodeIcc hab N m)).eval x`. -/
theorem piecewiseTaylorInterp_eq_on_dualIco {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1))
    (m : Fin (N + 1)) {x : ℝ} (hx : x ∈ Ico (dualLeft a b N m) (dualRight a b N m)) :
    piecewiseTaylorInterp hab p hN u x =
      (Sobolev.taylorPoly hab p u (dualNodeIcc hab N m)).eval x := by
  classical
  unfold piecewiseTaylorInterp
  have hex : ∃ k : Fin (N + 1), dualLeft a b N k ≤ x ∧ x < dualRight a b N k := ⟨m, hx.1, hx.2⟩
  rw [dite_eq_left_of_eq_true (eq_true hex),
    dual_Ico_eq hab hN (Classical.choose_spec hex) ⟨hx.1, hx.2⟩]

/-- On each open dual cell `(dualLeft a b N m, dualRight a b N m)`, `piecewiseTaylorInterp`
equals `(Sobolev.taylorPoly hab p u (dualNodeIcc hab N m)).eval x`. -/
theorem piecewiseTaylorInterp_eq_on_dualIoo {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1))
    (m : Fin (N + 1)) {x : ℝ} (hx : x ∈ Ioo (dualLeft a b N m) (dualRight a b N m)) :
    piecewiseTaylorInterp hab p hN u x =
      (Sobolev.taylorPoly hab p u (dualNodeIcc hab N m)).eval x :=
  piecewiseTaylorInterp_eq_on_dualIco hab p hN u m ⟨hx.1.le, hx.2⟩

/-- On the left boundary half-cell `[a, x_{1/2})`, `piecewiseTaylorInterp` equals the Taylor
polynomial centered at `x_0 = a`. -/
theorem piecewiseTaylorInterp_eq_left {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1))
    {x : ℝ} (hx : x ∈ Ico a (midNode a b N 0)) :
    piecewiseTaylorInterp hab p hN u x =
      (Sobolev.taylorPoly hab p u ⟨a, left_mem_Icc.2 hab.le⟩).eval x := by
  have hx' : x ∈ Ico (dualLeft a b N ⟨0, Nat.succ_pos N⟩)
      (dualRight a b N ⟨0, Nat.succ_pos N⟩) := by
    simpa [dualLeft_def, dualRight_def, show (0 : ℕ) ≠ N by omega] using hx
  rw [piecewiseTaylorInterp_eq_on_dualIco hab p hN u ⟨0, Nat.succ_pos N⟩ hx']
  congr 2; ext; simp [Real.uniformMeshNode_zero]

/-- On each interior central cell `[x_{i - 1/2}, x_{i + 1/2})` (`1 ≤ i < N`),
`piecewiseTaylorInterp` equals the Taylor polynomial centered at `x_i`. -/
theorem piecewiseTaylorInterp_eq_central {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1))
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i < N)
    {x : ℝ} (hx : x ∈ Ico (midNode a b N (i - 1)) (midNode a b N i)) :
    piecewiseTaylorInterp hab p hN u x =
      (Sobolev.taylorPoly hab p u (dualNodeIcc hab N ⟨i, Nat.lt_succ_of_lt hiN⟩)).eval x :=
  piecewiseTaylorInterp_eq_on_dualIco hab p hN u ⟨i, Nat.lt_succ_of_lt hiN⟩
    (by simpa [dualLeft_def, dualRight_def, show i ≠ 0 by omega, show i ≠ N by omega] using hx)

/-- On the right boundary half-cell `[x_{N - 1/2}, b]`, `piecewiseTaylorInterp` equals the Taylor
polynomial centered at `x_N = b`. -/
theorem piecewiseTaylorInterp_eq_right {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1))
    {x : ℝ} (hx : x ∈ Icc (midNode a b N (N - 1)) b) :
    piecewiseTaylorInterp hab p hN u x =
      (Sobolev.taylorPoly hab p u ⟨b, right_mem_Icc.2 hab.le⟩).eval x := by
  classical
  rcases eq_or_lt_of_le hx.2 with heq | hlt
  · rw [heq]; unfold piecewiseTaylorInterp; split_ifs with h hb
    · obtain ⟨m, _, hmR⟩ := h; linarith [dualRight_le_b hab hN m]
    · rfl
    · exact (hb rfl).elim
  · have hx' : x ∈ Ico (dualLeft a b N ⟨N, Nat.lt_succ_self N⟩)
        (dualRight a b N ⟨N, Nat.lt_succ_self N⟩) := by
      simpa [dualLeft_def, dualRight_def, show N ≠ 0 by omega] using ⟨hx.1, hlt⟩
    rw [piecewiseTaylorInterp_eq_on_dualIco hab p hN u ⟨N, Nat.lt_succ_self N⟩ hx']
    congr 2; ext; simp [Real.uniformMeshNode_self a b (by omega : N ≠ 0)]

private lemma memLp_finset_sum_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} {ι : Type*} [Fintype ι] {f : ι → α → ℝ}
    (hf : ∀ i : ι, MemLp (f i) q μ) : MemLp (∑ i : ι, f i) q μ := by
  classical
  refine Finset.univ.induction_on (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha]; exact (hf a).add ih

/-- `L^{q'}(a, b)` membership of the piecewise Taylor interpolant `piecewiseTaylorInterp`. -/
theorem memLp_piecewiseTaylorInterp {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (q' : ℝ≥0∞)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1)) :
    MemLp (piecewiseTaylorInterp hab p hN u) q' (volume.restrict (Ioo a b)) := by
  refine (memLp_finset_sum_univ fun m : Fin (N + 1) ↦
    (continuous_memLp_Ioo (poly_continuous (Sobolev.taylorPoly hab p u (dualNodeIcc hab N m)))
      a b q').indicator
      (s := Ioo (dualLeft a b N m) (dualRight a b N m))
      measurableSet_Ioo.nullMeasurableSet).ae_eq ?_
  have hae_union : ∀ᵐ x ∂volume.restrict (Ioo a b),
      x ∈ ⋃ m : Fin (N + 1), Ioo (dualLeft a b N m) (dualRight a b N m) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [biUnion_dual_Ioo_ae_eq_Ioo hab hN] with x hx hxI; exact hx.mpr hxI
  filter_upwards [hae_union] with x hx
  obtain ⟨m, hxm⟩ := mem_iUnion.mp hx
  simp only [Finset.sum_apply]; rw [Finset.sum_eq_single m]
  · rw [indicator_of_mem hxm, piecewiseTaylorInterp_eq_on_dualIoo hab p hN u m hxm]
  · exact fun k _ hk ↦ indicator_of_notMem
      (fun (hxk : x ∈ Ioo (dualLeft a b N k) (dualRight a b N k)) ↦
        hk (dual_Ico_eq hab hN ⟨hxk.1.le, hxk.2⟩ ⟨hxm.1.le, hxm.2⟩)) _
  · exact fun hm ↦ (hm (Finset.mem_univ m)).elim

/-- `piecewiseTaylorInterp` viewed as an element of `L^q(a, b)`. -/
def piecewiseTaylorInterpLp {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1)) :
    Lp ℝ q (volume.restrict (Ioo a b)) :=
  (memLp_piecewiseTaylorInterp hab p hN q u).toLp (piecewiseTaylorInterp hab p hN u)

/-- Almost-everywhere representative of `piecewiseTaylorInterpLp` on `(a, b)`. -/
theorem piecewiseTaylorInterpLp_coeFn_ae {a b : ℝ} (hab : a < b) (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q (p + 1)) :
    (piecewiseTaylorInterpLp hab p hN q u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      piecewiseTaylorInterp hab p hN u :=
  (memLp_piecewiseTaylorInterp hab p hN q u).coeFn_toLp

/-- `L^q(a, b)` membership of the piecewise polynomial evaluation `evalPiecewisePoly`. -/
theorem memLp_evalPiecewisePoly {a b : ℝ} (hab : a < b) {p N : ℕ} (hN : 1 ≤ N)
    (q : ℝ≥0∞) (uR : PiecewisePoly p N) :
    MemLp (evalPiecewisePoly a b hN uR) q (volume.restrict (Ioo a b)) := by
  let μ := volume.restrict (Ioo a b)
  refine (memLp_finset_sum_univ fun i : Fin N ↦
    (continuous_memLp_Ioo (poly_continuous (uR i).1) a b q).indicator
      (s := Ioo (Real.uniformMeshNode a b N i.1) (Real.uniformMeshNode a b N (i.1 + 1)))
      measurableSet_Ioo.nullMeasurableSet).ae_eq ?_
  have hnull : (Finset.univ.image fun k : Fin (N + 1) ↦ Real.uniformMeshNode a b N k.1 : Set ℝ)ᶜ
      ∈ ae μ := by
    rw [mem_ae_iff, compl_compl, Measure.restrict_apply' measurableSet_Ioo]
    exact measure_mono_null inter_subset_left (Finset.measure_zero _ volume)
  have hae_Ioo : ∀ᵐ x ∂μ, x ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Ioo]; exact Filter.Eventually.of_forall fun _ hx ↦ hx
  filter_upwards [hae_Ioo, hnull] with x hx hnotnode
  have hex : ∃ i : Fin N, x ∈ Ioo (Real.uniformMeshNode a b N i.1)
      (Real.uniformMeshNode a b N (i.1 + 1)) := by
    have hex_le : ∃ k : ℕ, k ≤ N ∧ x < Real.uniformMeshNode a b N k :=
      ⟨N, le_rfl, by rw [Real.uniformMeshNode_self a b (by omega)]; exact hx.2⟩
    classical
    let k := Nat.find hex_le; have hkspec := Nat.find_spec hex_le
    have hk0 : k ≠ 0 := fun hk ↦ by
      have h2 := hkspec.2; dsimp [k] at hk; rw [hk, Real.uniformMeshNode_zero] at h2
      linarith [hx.1]
    have hk_prev : Real.uniformMeshNode a b N (k - 1) ≤ x := by
      by_contra! hlt
      exact Nat.find_min hex_le (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one) ⟨by omega, hlt⟩
    have hne_prev : x ≠ Real.uniformMeshNode a b N (k - 1) := fun heq ↦
      hnotnode (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, heq.symm⟩))
    refine ⟨⟨k - 1, by omega⟩, lt_of_le_of_ne hk_prev hne_prev.symm, ?_⟩
    have hk_lt := hkspec.2; rwa [show k - 1 + 1 = k by omega]
  obtain ⟨i, hxi⟩ := hex
  simp only [Finset.sum_apply]; rw [Finset.sum_eq_single i]
  · rw [indicator_of_mem hxi, evalPiecewisePoly_eq_on_Ioo hN uR i hxi]
  · intro j _ hj; refine indicator_of_notMem (fun hxj ↦ hj ?_) _
    rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · linarith [Real.uniformMeshNode_mono hab.le N (Nat.succ_le_of_lt hlt), hxi.2, hxj.1]
    · exact Fin.ext heq.symm
    · linarith [Real.uniformMeshNode_mono hab.le N (Nat.succ_le_of_lt hgt), hxj.2, hxi.1]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- `evalPiecewisePoly a b hN uR` viewed as an element of `L^q(a, b)`. -/
def evalPiecewisePolyLp {a b : ℝ} (hab : a < b) {p N : ℕ} (hN : 1 ≤ N)
    (q : ℝ≥0∞) (uR : PiecewisePoly p N) :
    Lp ℝ q (volume.restrict (Ioo a b)) :=
  (memLp_evalPiecewisePoly hab hN q uR).toLp (evalPiecewisePoly a b hN uR)

/-- Almost-everywhere representative of `evalPiecewisePolyLp` on `(a, b)`. -/
theorem evalPiecewisePolyLp_coeFn_ae {a b : ℝ} (hab : a < b) {p N : ℕ} (hN : 1 ≤ N)
    (q : ℝ≥0∞) (uR : PiecewisePoly p N) :
    (evalPiecewisePolyLp hab hN q uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      evalPiecewisePoly a b hN uR :=
  (memLp_evalPiecewisePoly hab hN q uR).coeFn_toLp

/-! ### `L²`, `L¹`, and `L^∞` Piecewise Taylor Interpolation Bounds (`\ref{uI}`) -/

private lemma integral_Ioo_eq_sum_dual_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b)) :
    ∫ x in Ioo a b, f x =
      ∑ m : Fin (N + 1), ∫ x in Ioo (dualLeft a b N m) (dualRight a b N m), f x := by
  have hunion : (⋃ m ∈ (Finset.univ : Finset (Fin (N + 1))),
      Ioo (dualLeft a b N m) (dualRight a b N m)) =ᵐ[volume] Ioo a b := by
    simpa only [Finset.mem_univ, iUnion_true] using biUnion_dual_Ioo_ae_eq_Ioo hab hN
  rw [← setIntegral_congr_set hunion]
  exact integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioo)
    (pairwiseDisjoint_dual_Ioo hab hN) fun m _ ↦
      hf.mono_set fun x hx ↦ ⟨lt_of_le_of_lt (dualLeft_ge_a hab hN m) hx.1,
        lt_of_lt_of_le hx.2 (dualRight_le_b hab hN m)⟩

/-- Squared `L²(a, b)` norm expressed as an integral over `Ioo a b`. -/
theorem lp2_norm_sq_eq_integral {a b : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖f‖ ^ 2 = ∫ x in Ioo a b, (f x) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- `L¹(a, b)` norm expressed as an integral of `|f x|` over `Ioo a b`. -/
theorem lp1_norm_eq_integral {a b : ℝ} (f : Lp ℝ 1 (volume.restrict (Ioo a b))) :
    ‖f‖ = ∫ x in Ioo a b, |f x| := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

/-- Squared `L²(a, b)` distance between `u` and an a.e.-represented `L²` function `gLp`. -/
theorem norm_sub_weakDeriv0_sq {a b : ℝ} (hab : a < b) (p : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (p + 1))
    {gLp : Lp ℝ 2 (volume.restrict (Ioo a b))} {g : ℝ → ℝ}
    (hg : (gLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g) :
    ‖Sobolev.weakDerivLpL a b 2 (p + 1) 0 u - gLp‖ ^ 2 =
      ∫ x in Ioo a b, (Sobolev.intervalRepr hab p u x - g x) ^ 2 := by
  rw [lp2_norm_sq_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Sobolev.weakDerivLpL a b 2 (p + 1) 0 u) gLp,
    Sobolev.weakDerivLpL_ae_eq_nthDerivReprL hab (Nat.zero_le p) u, hg] with x hx1 hx2 hx3
  simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, hx3, ← Sobolev.intervalRepr_def]

/-- `L¹(a, b)` distance between `u` and an a.e.-represented `L¹` function `gLp`. -/
theorem norm_sub_weakDeriv0_one {a b : ℝ} (hab : a < b) (p : ℕ)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 1 (p + 1))
    {gLp : Lp ℝ 1 (volume.restrict (Ioo a b))} {g : ℝ → ℝ}
    (hg : (gLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g) :
    ‖Sobolev.weakDerivLpL a b 1 (p + 1) 0 u - gLp‖ =
      ∫ x in Ioo a b, |Sobolev.intervalRepr hab p u x - g x| := by
  rw [lp1_norm_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Sobolev.weakDerivLpL a b 1 (p + 1) 0 u) gLp,
    Sobolev.weakDerivLpL_ae_eq_nthDerivReprL hab (Nat.zero_le p) u, hg] with x hx1 hx2 hx3
  simp only [Pi.sub_apply] at hx1; rw [hx1, hx2, hx3, ← Sobolev.intervalRepr_def]

/-- Squared `L²(a, b)` piecewise Taylor interpolation bound on the midpoint partition:
`∫_a^b (u - u^I)^2 dx ≤ (h^{p+1} / p!)^2 ∫_a^b (u^{(p+1)})^2 dx`. -/
theorem setIntegral_sq_intervalRepr_sub_piecewiseTaylorInterp_le {a b : ℝ} (hab : a < b)
    (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (p + 1)) :
    ∫ x in Ioo a b, (Sobolev.intervalRepr hab p u x - piecewiseTaylorInterp hab p hN u x) ^ 2 ≤
      ((1 / (p.factorial : ℝ)) * (Real.uniformMeshStep a b N) ^ (p + 1)) ^ 2 *
        ∫ t in Ioo a b, (Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u t) ^ 2 := by
  let h := Real.uniformMeshStep a b N
  let g : ℝ → ℝ := ⇑(Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u)
  have hg2 : MemLp g 2 (volume.restrict (Ioo a b)) := Lp.memLp _
  have hgsq_int : IntegrableOn (fun t ↦ (g t) ^ 2) (Ioo a b) := by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      hg2.integrable_norm_rpow (by norm_num) (by norm_num)
  have herr_int : IntegrableOn
      (fun x ↦ (Sobolev.intervalRepr hab p u x - piecewiseTaylorInterp hab p hN u x) ^ 2)
      (Ioo a b) := by
    have hm := (continuous_memLp_Ioo (Sobolev.continuous_intervalRepr hab p u) a b 2).sub
      (memLp_piecewiseTaylorInterp hab p hN 2 u)
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      hm.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [integral_Ioo_eq_sum_dual_Ioo hab hN herr_int,
    integral_Ioo_eq_sum_dual_Ioo hab hN hgsq_int, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hc := dualLeft_mem_Icc hab hN m; have hd := dualRight_mem_Icc hab hN m
  have hcd := dualLeft_lt_dualRight hab hN m
  rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    rw [piecewiseTaylorInterp_eq_on_dualIoo hab p hN u m hx]]
  have hcell := Sobolev.setIntegral_sq_intervalRepr_sub_taylorPoly_le_two hab p u hc hd hcd
    (dualNode_mem_Icc hab hN m)
    (hg2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hc.1 hd.2) le_rfl))
  have hpow : (dualRight a b N m - dualLeft a b N m) ^ (2 * (p + 1)) ≤ h ^ (2 * (p + 1)) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hcd.le) (dualRight_sub_dualLeft_le hab hN m) _
  have hcoeff : (dualRight a b N m - dualLeft a b N m) ^ (2 * (p + 1)) / (p.factorial : ℝ) ^ 2 ≤
      ((1 / (p.factorial : ℝ)) * h ^ (p + 1)) ^ 2 :=
    (div_le_div_of_nonneg_right hpow (by positivity)).trans_eq
      (by rw [mul_pow, div_pow, one_pow, ← pow_mul, mul_comm (p + 1) 2]; ring)
  exact hcell.trans (mul_le_mul_of_nonneg_right hcoeff
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))

/-- `L²(a, b)` piecewise Taylor interpolation bound `(\ref{uI})`: there exists `C₂ > 0`,
independent of `a, b, N, u`, such that
`‖u - u^I‖_{L²(a, b)} ≤ C₂ h^{p+1} |u|_{H^{p+1}(a, b)}`. -/
theorem exists_norm_sub_piecewiseTaylorInterpLp_le_two (p : ℕ) :
    ∃ C₂ > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 (p + 1)),
      ‖Sobolev.weakDerivLpL a b 2 (p + 1) 0 u - piecewiseTaylorInterpLp hab p hN 2 u‖ ≤
        C₂ * (Real.uniformMeshStep a b N) ^ (p + 1) *
          ‖Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u‖ := by
  refine ⟨1 / (p.factorial : ℝ), by positivity, fun {a b} hab {N} hN u ↦ ?_⟩
  have hh := Real.uniformMeshStep_pos hab hN
  have hsq_le :
      ‖Sobolev.weakDerivLpL a b 2 (p + 1) 0 u - piecewiseTaylorInterpLp hab p hN 2 u‖ ^ 2 ≤
        ((1 / (p.factorial : ℝ)) * (Real.uniformMeshStep a b N) ^ (p + 1) *
          ‖Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u‖) ^ 2 := by
    rw [norm_sub_weakDeriv0_sq hab p u (piecewiseTaylorInterpLp_coeFn_ae hab p hN 2 u),
      mul_pow, lp2_norm_sq_eq_integral]
    exact setIntegral_sq_intervalRepr_sub_piecewiseTaylorInterp_le hab p hN u
  have hrhs_nn : 0 ≤ (1 / (p.factorial : ℝ)) * (Real.uniformMeshStep a b N) ^ (p + 1) *
      ‖Sobolev.weakDerivLpL a b 2 (p + 1) (p + 1) u‖ := by positivity
  nlinarith [norm_nonneg
    (Sobolev.weakDerivLpL a b 2 (p + 1) 0 u - piecewiseTaylorInterpLp hab p hN 2 u)]

/-- `L¹(a, b)` piecewise Taylor interpolation bound on the midpoint partition:
`∫_a^b |u - u^I| dx ≤ (h^{p+1} / p!) ∫_a^b |u^{(p+1)}| dx`. -/
theorem setIntegral_abs_intervalRepr_sub_piecewiseTaylorInterp_le {a b : ℝ} (hab : a < b)
    (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 1 (p + 1)) :
    ∫ x in Ioo a b, |Sobolev.intervalRepr hab p u x - piecewiseTaylorInterp hab p hN u x| ≤
      (1 / (p.factorial : ℝ)) * (Real.uniformMeshStep a b N) ^ (p + 1) *
        ∫ t in Ioo a b, |Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u t| := by
  let h := Real.uniformMeshStep a b N
  have hg_int : IntegrableOn (fun t ↦ |Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u t|) (Ioo a b) :=
    ((Lp.memLp (Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u)).integrable Fact.out).abs
  have herr_memLp : MemLp
      (fun x ↦ Sobolev.intervalRepr hab p u x - piecewiseTaylorInterp hab p hN u x) 1
      (volume.restrict (Ioo a b)) :=
    (continuous_memLp_Ioo (Sobolev.continuous_intervalRepr hab p u) a b 1).sub
      (memLp_piecewiseTaylorInterp hab p hN 1 u)
  rw [integral_Ioo_eq_sum_dual_Ioo hab hN (herr_memLp.integrable le_rfl).abs,
    integral_Ioo_eq_sum_dual_Ioo hab hN hg_int, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hc := dualLeft_mem_Icc hab hN m; have hd := dualRight_mem_Icc hab hN m
  have hcd := dualLeft_lt_dualRight hab hN m
  rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    rw [piecewiseTaylorInterp_eq_on_dualIoo hab p hN u m hx]]
  have hcell := Sobolev.setIntegral_abs_intervalRepr_sub_taylorPoly_le_one hab p u hc hd hcd
    (dualNode_mem_Icc hab hN m)
  have hpow : (dualRight a b N m - dualLeft a b N m) ^ (p + 1) ≤ h ^ (p + 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hcd.le) (dualRight_sub_dualLeft_le hab hN m) _
  exact hcell.trans (mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right hpow (by positivity)).trans_eq (by ring))
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _))

/-- `L¹(a, b)` piecewise Taylor interpolation bound: there exists `C₁ > 0`, independent of
`a, b, N, u`, such that `‖u - u^I‖_{L¹(a, b)} ≤ C₁ h^{p+1} |u|_{W^{p+1}_1(a, b)}`. -/
theorem exists_norm_sub_piecewiseTaylorInterpLp_le_one (p : ℕ) :
    ∃ C₁ > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 1 (p + 1)),
      ‖Sobolev.weakDerivLpL a b 1 (p + 1) 0 u - piecewiseTaylorInterpLp hab p hN 1 u‖ ≤
        C₁ * (Real.uniformMeshStep a b N) ^ (p + 1) *
          ‖Sobolev.weakDerivLpL a b 1 (p + 1) (p + 1) u‖ := by
  refine ⟨1 / (p.factorial : ℝ), by positivity, fun {a b} hab {N} hN u ↦ ?_⟩
  rw [norm_sub_weakDeriv0_one hab p u (piecewiseTaylorInterpLp_coeFn_ae hab p hN 1 u),
    lp1_norm_eq_integral]
  exact setIntegral_abs_intervalRepr_sub_piecewiseTaylorInterp_le hab p hN u

/-- Pointwise `L^∞` piecewise Taylor interpolation bound on `[a, b]`: for every `x ∈ [a, b]`,
`|u(x) - u^I(x)| ≤ (h^{p+1} / p!) ‖u^{(p+1)}‖_{L^∞(a, b)}`. -/
theorem abs_intervalRepr_sub_piecewiseTaylorInterp_le {a b : ℝ} (hab : a < b)
    (p : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ (p + 1))
    {x : ℝ} (hx : x ∈ Icc a b) :
    |Sobolev.intervalRepr hab p u x - piecewiseTaylorInterp hab p hN u x| ≤
      (1 / (p.factorial : ℝ)) * (Real.uniformMeshStep a b N) ^ (p + 1) *
        ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖ := by
  let h := Real.uniformMeshStep a b N
  have hcell_ex : ∃ m : Fin (N + 1), x ∈ Icc (dualLeft a b N m) (dualRight a b N m) ∧
      piecewiseTaylorInterp hab p hN u x =
        (Sobolev.taylorPoly hab p u (dualNodeIcc hab N m)).eval x := by
    rcases eq_or_lt_of_le hx.2 with hxb | hlt
    · let mN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      refine ⟨mN, by simpa [hxb, mN, dualNodeIcc_val,
        Real.uniformMeshNode_self a b (by omega : N ≠ 0)] using dualNode_mem_Icc hab hN mN, ?_⟩
      rw [hxb, piecewiseTaylorInterp_eq_right hab p hN u ⟨(midNode_pred_lt_b hab hN).le, le_rfl⟩]
      congr 2; ext; simp [mN, Real.uniformMeshNode_self a b (by omega : N ≠ 0)]
    · obtain ⟨m, hmL, hmR⟩ := exists_dual_Ico_of_mem_Ico hab hN ⟨hx.1, hlt⟩
      exact ⟨m, ⟨hmL, hmR.le⟩, piecewiseTaylorInterp_eq_on_dualIco hab p hN u m ⟨hmL, hmR⟩⟩
  obtain ⟨m, hxm, hval⟩ := hcell_ex; rw [hval]
  have hpt := Sobolev.abs_intervalRepr_sub_taylorPoly_le_top hab p u (dualLeft_mem_Icc hab hN m)
    (dualRight_mem_Icc hab hN m) (dualLeft_lt_dualRight hab hN m) (dualNode_mem_Icc hab hN m) hxm
  have hpow : (dualRight a b N m - dualLeft a b N m) ^ (p + 1) ≤ h ^ (p + 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr (dualLeft_lt_dualRight hab hN m).le)
      (dualRight_sub_dualLeft_le hab hN m) _
  exact hpt.trans ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hpow (by positivity)) (norm_nonneg _)).trans_eq (by ring))

/-- `L^∞(a, b)` piecewise Taylor interpolation bound: there exists `C_∞ > 0`, independent of
`a, b, N, u`, such that `‖u - u^I‖_{L^∞(a, b)} ≤ C_∞ h^{p+1} |u|_{W^{p+1}_∞[a, b]}`. -/
theorem exists_norm_sub_piecewiseTaylorInterpLp_le_top (p : ℕ) :
    ∃ C_infty > 0, ∀ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
      (u : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ (p + 1)),
      ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u - piecewiseTaylorInterpLp hab p hN ⊤ u‖ ≤
        C_infty * (Real.uniformMeshStep a b N) ^ (p + 1) *
          ‖Sobolev.weakDerivLpL a b ⊤ (p + 1) (p + 1) u‖ := by
  refine ⟨1 / (p.factorial : ℝ), by positivity, fun {a b} hab {N} hN u ↦ ?_⟩
  have hh := Real.uniformMeshStep_pos hab hN
  refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
  have hae_Ioo : ∀ᵐ x ∂volume.restrict (Ioo a b), x ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Ioo]; exact Filter.Eventually.of_forall fun _ hx ↦ hx
  filter_upwards [Lp.coeFn_sub
    (Sobolev.weakDerivLpL a b ⊤ (p + 1) 0 u) (piecewiseTaylorInterpLp hab p hN ⊤ u),
    Sobolev.weakDerivLpL_ae_eq_nthDerivReprL hab (Nat.zero_le p) u,
    piecewiseTaylorInterpLp_coeFn_ae hab p hN ⊤ u, hae_Ioo] with x hx1 hx2 hx3 hxIoo
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hx1 ⊢
  rw [hx1, hx2, hx3, ← Sobolev.intervalRepr_def]
  exact abs_intervalRepr_sub_piecewiseTaylorInterp_le hab p hN u (Ioo_subset_Icc_self hxIoo)

end
end
end Papers.arxiv_2610_12888
