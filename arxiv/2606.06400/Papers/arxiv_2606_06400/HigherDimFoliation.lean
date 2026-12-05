module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk Mulder, "Analytic patch trees: branch
   interface inheritance and fractal dimension fields", arXiv:2606.06400 (v1),
   https://arxiv.org/abs/2606.06400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06400.Foliation
public import Papers.arxiv_2606_06400.HigherDimRealisation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real

/-!
# Higher-Dimensional Foliation and Slice Dimension Fields

Formalization of the slice-foliation and $(n - 1)$-dimensional slice Hausdorff dimension field
properties of Section 5.1 of Henk Mulder, *Analytic patch trees:
branch interface inheritance and fractal dimension fields* (`arXiv:2606.06400v1`), together with
concrete non-degenerate 3-dimensional (`example3DAnalyticPatchTree`) and 2-dimensional
(`example2DRho₀`) analytic witnesses, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `higherDimSliceContraction`, `higherDimSliceDim`, `contDiffOn_higherDimSliceDim`,
  `analyticOnNhd_higherDimSliceDim`: transverse $n$-dimensional slice contraction profile
  $r(c) = \rho_0(c)\,A^L$ and slice Hausdorff dimension field
  $d_{\mathrm{slice}}(c) = \log N / \log(1 / r(c))$, with $C^k$/$C^\infty$ smoothness and
  real-analyticity over arbitrary transverse domains.
- `higherDimSliceBranchCurve`, `higherDimSliceCurveTree`, `contDiffOn_higherDimSliceBranchCurve`,
  `isHyperbolicIFSWith_higherDimSlice`, `higherDimSliceAttractor`,
  `dimH_higherDimSliceAttractor_le`, `thm_higherDim_foliation`,
  `thm_higherDim_foliation_attractor`: foliation of higher-dimensional patch trees along
  longitudinal slices indexed by $c \in \prod_{i} [0, W_i]$, unconditional Moran upper bound, and
  exact conformal-IFS slice Hausdorff dimension $\dim_{\mathrm{H}}(\Lambda(c)) =
  d_{\mathrm{slice}}(c)$ over an $n$-dimensional base interface domain.
- `example3DGeneratorSystem`, `example3DBranchTransport`, `example3DState`,
  `example3DAnalyticPatchTree`, `example3DAnalyticPatchTree_nondegenerate`: concrete
  3-dimensional ($d_p = 3$) binary analytic patch tree with 2-dimensional interfaces on
  $[0, 1]^2$, state-dependent generator vector fields, and distinct branch transports.
- `example2DRho₀`, `analyticOnNhd_example2DRho₀`, `regular_sliceDim_example2D`,
  `sliceDim_example2D_nonconstant`: concrete real-analytic non-constant 2-dimensional base
  progression profile on $[0, 1]^2$ producing a smooth and real-analytic non-constant slice
  Hausdorff dimension field.

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Section 5.1 (`\label{sec:agn_realization}`, foliation by slices and $(n - 1)$-D slice
    Hausdorff dimension field): `higherDimSliceContraction` through
    `sliceDim_example2D_nonconstant`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06400

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

/-! ### Section 1: Higher-Dimensional Foliation and $(n - 1)$-D Slice Dimension Fields -/

section HigherDimFoliation

/-- Slice contraction factor $r(c) = \rho_0(c)\,A^L$ across an $n$-dimensional transverse
interface coordinate $c \in \mathbb{R}^n$. -/
def higherDimSliceContraction {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ) (c : Fin n → ℝ) : ℝ :=
  ρ₀ c * A ^ L

/-- Explicit unfolding of `higherDimSliceContraction`. -/
lemma higherDimSliceContraction_def {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ) (c : Fin n → ℝ) :
    higherDimSliceContraction ρ₀ A L c = ρ₀ c * A ^ L := by rfl

/-- Pointwise evaluation of `higherDimSliceContraction`. -/
@[simp, grind =]
lemma higherDimSliceContraction_apply {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ) (c : Fin n → ℝ) :
    higherDimSliceContraction ρ₀ A L c = ρ₀ c * A ^ L := by rfl

/-- Transverse $n$-dimensional slice Hausdorff dimension field
$d_{\mathrm{slice}}(c) = \log N / \log(1 / r(c))$ associated with branching multiplicity $N$ and
slice contraction factor $r(c) = \rho_0(c)\,A^L$. -/
def higherDimSliceDim {n : ℕ} (N : ℕ) (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ) (c : Fin n → ℝ) : ℝ :=
  Real.log N / Real.log (1 / higherDimSliceContraction ρ₀ A L c)

/-- Explicit unfolding of `higherDimSliceDim`. -/
lemma higherDimSliceDim_def {n : ℕ} (N : ℕ) (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ) (c : Fin n → ℝ) :
    higherDimSliceDim N ρ₀ A L c =
      Real.log N / Real.log (1 / higherDimSliceContraction ρ₀ A L c) := by rfl

/-- Pointwise evaluation of `higherDimSliceDim`. -/
@[simp, grind =]
lemma higherDimSliceDim_apply {n : ℕ} (N : ℕ) (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ) (c : Fin n → ℝ) :
    higherDimSliceDim N ρ₀ A L c =
      Real.log N / Real.log (1 / higherDimSliceContraction ρ₀ A L c) := by rfl

/-- Pointwise reduction of `higherDimSliceContraction` to one-dimensional `sliceContraction`. -/
lemma higherDimSliceContraction_eq_sliceContraction {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ)
    (A L : ℝ) (c : Fin n → ℝ) :
    higherDimSliceContraction ρ₀ A L c = sliceContraction (fun _ : ℝ ↦ ρ₀ c) A L 0 := by
  rw [higherDimSliceContraction_apply, sliceContraction_apply]

/-- Pointwise reduction of `higherDimSliceDim` to one-dimensional `sliceDim`. -/
lemma higherDimSliceDim_eq_sliceDim {n : ℕ} (N : ℕ) (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ)
    (c : Fin n → ℝ) :
    higherDimSliceDim N ρ₀ A L c = sliceDim N (fun _ : ℝ ↦ ρ₀ c) A L 0 := by
  rw [higherDimSliceDim_apply, sliceDim_apply, higherDimSliceContraction_eq_sliceContraction]

/-- Positivity of `higherDimSliceContraction` when $\rho_0(c) > 0$ and $A > 0$. -/
theorem higherDimSliceContraction_pos {n : ℕ} {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ} {c : Fin n → ℝ}
    (hρ : 0 < ρ₀ c) (hA : 0 < A) : 0 < higherDimSliceContraction ρ₀ A L c := by
  rw [higherDimSliceContraction_eq_sliceContraction]; exact sliceContraction_pos hρ hA

/-- Sub-unit bound `higherDimSliceContraction ρ₀ A L c < 1` when $\rho_0(c) \le 1$,
$A \in (0, 1)$, and $L > 0$. -/
theorem higherDimSliceContraction_lt_one {n : ℕ} {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ}
    {c : Fin n → ℝ} (hρ₁ : ρ₀ c ≤ 1) (hA : A ∈ Set.Ioo 0 1) (hL : 0 < L) :
    higherDimSliceContraction ρ₀ A L c < 1 := by
  rw [higherDimSliceContraction_eq_sliceContraction]; exact sliceContraction_lt_one hρ₁ hA hL

/-- Degenerate single-branch ($N = 1$) slice dimension vanishes identically. -/
theorem higherDimSliceDim_eq_zero_of_one {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ)
    (c : Fin n → ℝ) :
    higherDimSliceDim 1 ρ₀ A L c = 0 := by
  rw [higherDimSliceDim_eq_sliceDim]; exact sliceDim_eq_zero_of_one _ A L 0

/-- Nonnegativity of `higherDimSliceDim` when $r(c) \in (0, 1)$. -/
theorem higherDimSliceDim_nonneg {n N : ℕ} {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ} {c : Fin n → ℝ}
    (hr₀ : 0 < higherDimSliceContraction ρ₀ A L c)
    (hr₁ : higherDimSliceContraction ρ₀ A L c < 1) : 0 ≤ higherDimSliceDim N ρ₀ A L c := by
  rw [higherDimSliceDim_eq_sliceDim]; rw [higherDimSliceContraction_eq_sliceContraction] at hr₀ hr₁
  exact sliceDim_nonneg hr₀ hr₁

/-- Strict positivity of `higherDimSliceDim` when $N \ge 2$ and $r(c) \in (0, 1)$. -/
theorem higherDimSliceDim_pos {n N : ℕ} {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ} {c : Fin n → ℝ}
    (hN : 2 ≤ N) (hr₀ : 0 < higherDimSliceContraction ρ₀ A L c)
    (hr₁ : higherDimSliceContraction ρ₀ A L c < 1) : 0 < higherDimSliceDim N ρ₀ A L c := by
  rw [higherDimSliceDim_eq_sliceDim]; rw [higherDimSliceContraction_eq_sliceContraction] at hr₀ hr₁
  exact sliceDim_pos hN hr₀ hr₁

/-- Moran similarity identity $\sum_{k=0}^{N-1} r(c)^{d_{\mathrm{slice}}(c)} = 1$ for $N \ge 1$
and $r(c) \in (0, 1)$. -/
theorem sum_rpow_higherDimSliceDim_eq_one {n N : ℕ} {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ}
    {c : Fin n → ℝ} (hN : 1 ≤ N) (hr₀ : 0 < higherDimSliceContraction ρ₀ A L c)
    (hr₁ : higherDimSliceContraction ρ₀ A L c < 1) :
    ∑' _ : Fin N, (higherDimSliceContraction ρ₀ A L c) ^ (higherDimSliceDim N ρ₀ A L c) = 1 := by
  rw [higherDimSliceContraction_eq_sliceContraction, higherDimSliceDim_eq_sliceDim]
  exact sum_rpow_sliceDim_eq_one hN hr₀ hr₁

/-- $C^k$-smoothness of `higherDimSliceContraction` on $s$ from $C^k$-smoothness of $\rho_0$. -/
theorem contDiffOn_higherDimSliceContraction {n : ℕ} {k : WithTop ℕ∞} {ρ₀ : (Fin n → ℝ) → ℝ}
    {A L : ℝ} {s : Set (Fin n → ℝ)} (hρ₀ : ContDiffOn ℝ k ρ₀ s) :
    ContDiffOn ℝ k (higherDimSliceContraction ρ₀ A L) s := by
  have heq : higherDimSliceContraction ρ₀ A L = fun c ↦ ρ₀ c * A ^ L := by
    ext c; exact higherDimSliceContraction_apply ρ₀ A L c
  rw [heq]; exact hρ₀.mul contDiffOn_const

/-- Real-analyticity of `higherDimSliceContraction` on $s$ from real-analyticity of $\rho_0$. -/
theorem analyticOnNhd_higherDimSliceContraction {n : ℕ} {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ}
    {s : Set (Fin n → ℝ)} (hρ₀ : AnalyticOnNhd ℝ ρ₀ s) :
    AnalyticOnNhd ℝ (higherDimSliceContraction ρ₀ A L) s := by
  have heq : higherDimSliceContraction ρ₀ A L = fun c ↦ ρ₀ c * A ^ L := by
    ext c; exact higherDimSliceContraction_apply ρ₀ A L c
  rw [heq]; exact hρ₀.mul analyticOnNhd_const

/-- $C^k$-smoothness of the $n$-dimensional slice dimension field `higherDimSliceDim` whenever
$\rho_0$ is $C^k$ on $s$ and $r(c) \in (0, 1)$ for all $c \in s$. -/
theorem contDiffOn_higherDimSliceDim {n N : ℕ} {k : WithTop ℕ∞} {ρ₀ : (Fin n → ℝ) → ℝ}
    {A L : ℝ} {s : Set (Fin n → ℝ)} (hρ₀ : ContDiffOn ℝ k ρ₀ s)
    (hr : ∀ c ∈ s, higherDimSliceContraction ρ₀ A L c ∈ Set.Ioo 0 1) :
    ContDiffOn ℝ k (higherDimSliceDim N ρ₀ A L) s := by
  have hinv : ContDiffOn ℝ k (fun c ↦ 1 / higherDimSliceContraction ρ₀ A L c) s :=
    contDiffOn_const.div (contDiffOn_higherDimSliceContraction hρ₀) fun c hc ↦ (hr c hc).1.ne'
  have hlog : ContDiffOn ℝ k (fun c ↦ Real.log (1 / higherDimSliceContraction ρ₀ A L c)) s :=
    hinv.log fun c hc ↦ by
      have h := hr c hc; rw [higherDimSliceContraction_eq_sliceContraction] at h
      exact (zero_lt_one.trans (one_lt_inv_sliceContraction h.1 h.2)).ne'
  have heq : higherDimSliceDim N ρ₀ A L =
      fun c ↦ Real.log N / Real.log (1 / higherDimSliceContraction ρ₀ A L c) := by
    ext c; exact higherDimSliceDim_apply N ρ₀ A L c
  rw [heq]; refine contDiffOn_const.div hlog fun c hc ↦ ?_
  have h := hr c hc; rw [higherDimSliceContraction_eq_sliceContraction] at h
  exact (log_inv_sliceContraction_pos h.1 h.2).ne'

/-- Real-analyticity of the $n$-dimensional slice dimension field `higherDimSliceDim` whenever
$\rho_0$ is real-analytic on $s$ and $r(c) \in (0, 1)$ for all $c \in s$. -/
theorem analyticOnNhd_higherDimSliceDim {n N : ℕ} {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ}
    {s : Set (Fin n → ℝ)} (hρ₀ : AnalyticOnNhd ℝ ρ₀ s)
    (hr : ∀ c ∈ s, higherDimSliceContraction ρ₀ A L c ∈ Set.Ioo 0 1) :
    AnalyticOnNhd ℝ (higherDimSliceDim N ρ₀ A L) s := by
  have hinv : AnalyticOnNhd ℝ (fun c ↦ 1 / higherDimSliceContraction ρ₀ A L c) s :=
    analyticOnNhd_const.div (analyticOnNhd_higherDimSliceContraction hρ₀)
      fun c hc ↦ (hr c hc).1.ne'
  have hlog : AnalyticOnNhd ℝ (fun c ↦ Real.log (1 / higherDimSliceContraction ρ₀ A L c)) s := by
    refine analyticOnNhd_log.comp hinv fun c hc ↦ ?_
    have h := hr c hc; rw [higherDimSliceContraction_eq_sliceContraction] at h ⊢
    exact zero_lt_one.trans (one_lt_inv_sliceContraction h.1 h.2)
  have heq : higherDimSliceDim N ρ₀ A L =
      fun c ↦ Real.log N / Real.log (1 / higherDimSliceContraction ρ₀ A L c) := by
    ext c; exact higherDimSliceDim_apply N ρ₀ A L c
  rw [heq]; refine analyticOnNhd_const.div hlog fun c hc ↦ ?_
  have h := hr c hc; rw [higherDimSliceContraction_eq_sliceContraction] at h
  exact (log_inv_sliceContraction_pos h.1 h.2).ne'

/-- Branch curve along longitudinal coordinate $s_{\mathrm{last}}$ at transverse interface slice
$c \in \mathbb{R}^n$ and word $w$. -/
def higherDimSliceBranchCurve {N n : ℕ} {E : Type*}
    (branchMap : (Fin n → ℝ) → Fin N → E → E) (rootCurve : (Fin n → ℝ) → ℝ → E)
    (c : Fin n → ℝ) (w : Dynamics.Word (Fin N)) (s_last : ℝ) : E :=
  Dynamics.wordMap (branchMap c) w (rootCurve c s_last)

/-- Explicit unfolding of `higherDimSliceBranchCurve`. -/
lemma higherDimSliceBranchCurve_def {N n : ℕ} {E : Type*}
    (branchMap : (Fin n → ℝ) → Fin N → E → E) (rootCurve : (Fin n → ℝ) → ℝ → E)
    (c : Fin n → ℝ) (w : Dynamics.Word (Fin N)) (s_last : ℝ) :
    higherDimSliceBranchCurve branchMap rootCurve c w s_last =
      Dynamics.wordMap (branchMap c) w (rootCurve c s_last) := by rfl

/-- Pointwise evaluation of `higherDimSliceBranchCurve`. -/
@[simp, grind =]
lemma higherDimSliceBranchCurve_apply {N n : ℕ} {E : Type*}
    (branchMap : (Fin n → ℝ) → Fin N → E → E) (rootCurve : (Fin n → ℝ) → ℝ → E)
    (c : Fin n → ℝ) (w : Dynamics.Word (Fin N)) (s_last : ℝ) :
    higherDimSliceBranchCurve branchMap rootCurve c w s_last =
      Dynamics.wordMap (branchMap c) w (rootCurve c s_last) := by rfl

/-- Full curve tree $\bigcup_w \gamma_{w, c}([0, L])$ along longitudinal slice
$c \in \mathbb{R}^n$. -/
def higherDimSliceCurveTree {N n : ℕ} {E : Type*}
    (branchMap : (Fin n → ℝ) → Fin N → E → E) (rootCurve : (Fin n → ℝ) → ℝ → E)
    (c : Fin n → ℝ) (L : ℝ) : Set E :=
  ⋃ w : Dynamics.Word (Fin N), higherDimSliceBranchCurve branchMap rootCurve c w '' Set.Icc 0 L

/-- Explicit union formula for `higherDimSliceCurveTree`. -/
lemma higherDimSliceCurveTree_def {N n : ℕ} {E : Type*}
    (branchMap : (Fin n → ℝ) → Fin N → E → E) (rootCurve : (Fin n → ℝ) → ℝ → E)
    (c : Fin n → ℝ) (L : ℝ) :
    higherDimSliceCurveTree branchMap rootCurve c L =
      ⋃ w : Dynamics.Word (Fin N),
        higherDimSliceBranchCurve branchMap rootCurve c w '' Set.Icc 0 L := by rfl

/-- Simp evaluation formula for `higherDimSliceCurveTree`. -/
@[simp, grind =]
lemma higherDimSliceCurveTree_apply {N n : ℕ} {E : Type*}
    (branchMap : (Fin n → ℝ) → Fin N → E → E) (rootCurve : (Fin n → ℝ) → ℝ → E)
    (c : Fin n → ℝ) (L : ℝ) :
    higherDimSliceCurveTree branchMap rootCurve c L =
      ⋃ w : Dynamics.Word (Fin N),
        higherDimSliceBranchCurve branchMap rootCurve c w '' Set.Icc 0 L := by rfl

/-- Smoothness ($C^\infty$) of every branch curve along $[0, L]$ at transverse slice $c$. -/
theorem contDiffOn_higherDimSliceBranchCurve {N n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {branchMap : (Fin n → ℝ) → Fin N → E → E} {rootCurve : (Fin n → ℝ) → ℝ → E}
    {c : Fin n → ℝ} {L : ℝ} (hbranch : ∀ k : Fin N, ContDiff ℝ ⊤ (branchMap c k))
    (hroot : ContDiffOn ℝ ⊤ (rootCurve c) (Set.Icc 0 L)) (w : Dynamics.Word (Fin N)) :
    ContDiffOn ℝ ⊤ (higherDimSliceBranchCurve branchMap rootCurve c w) (Set.Icc 0 L) := by
  have heq : higherDimSliceBranchCurve branchMap rootCurve c w =
      Dynamics.wordMap (branchMap c) w ∘ rootCurve c := by
    ext t; exact higherDimSliceBranchCurve_apply branchMap rootCurve c w t
  rw [heq]
  exact (contDiff_wordMap_branch (branchMap := fun _ ↦ branchMap c)
    (c := (0 : ℝ)) hbranch w).comp_contDiffOn hroot

/-- Hyperbolicity of the slice iterated function system `branchMap c` with contraction ratio
`higherDimSliceContraction ρ₀ A L c ∈ (0, 1)`. -/
theorem isHyperbolicIFSWith_higherDimSlice {n N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ} {c : Fin n → ℝ} {branchMap : (Fin n → ℝ) → Fin N → E → E}
    (hr₀ : 0 < higherDimSliceContraction ρ₀ A L c)
    (hr₁ : higherDimSliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ higherDimSliceContraction ρ₀ A L c * dist x y) :
    Dynamics.IsHyperbolicIFSWith ⟨higherDimSliceContraction ρ₀ A L c, hr₀.le⟩ (branchMap c) :=
  Dynamics.isHyperbolicIFSWith_of_dist_le hr₀.le hr₁ hlip

/-- Unique nonempty compact Hutchinson attractor $\Lambda(c)$ of the slice IFS at transverse
coordinate $c \in \mathbb{R}^n$. -/
def higherDimSliceAttractor {n N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ} {c : Fin n → ℝ} {branchMap : (Fin n → ℝ) → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < higherDimSliceContraction ρ₀ A L c)
    (hr₁ : higherDimSliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ higherDimSliceContraction ρ₀ A L c * dist x y) :
    TopologicalSpace.NonemptyCompacts E :=
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  (isHyperbolicIFSWith_higherDimSlice hr₀ hr₁ hlip).attractor

/-- Explicit unfolding of `higherDimSliceAttractor`. -/
lemma higherDimSliceAttractor_def {n N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ} {c : Fin n → ℝ} {branchMap : (Fin n → ℝ) → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < higherDimSliceContraction ρ₀ A L c)
    (hr₁ : higherDimSliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ higherDimSliceContraction ρ₀ A L c * dist x y) :
    higherDimSliceAttractor hN hr₀ hr₁ hlip =
      let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      (isHyperbolicIFSWith_higherDimSlice hr₀ hr₁ hlip).attractor := by rfl

/-- Unconditional Moran upper bound $\dim_{\mathrm{H}}(\Lambda(c)) \le d_{\mathrm{slice}}(c)$ at
every transverse interface coordinate $c$. -/
theorem dimH_higherDimSliceAttractor_le {n N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ₀ : (Fin n → ℝ) → ℝ} {A L : ℝ} {c : Fin n → ℝ} {branchMap : (Fin n → ℝ) → Fin N → E → E}
    (hN : 1 ≤ N) (hr₀ : 0 < higherDimSliceContraction ρ₀ A L c)
    (hr₁ : higherDimSliceContraction ρ₀ A L c < 1)
    (hlip : ∀ k : Fin N, ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ higherDimSliceContraction ρ₀ A L c * dist x y) :
    dimH (higherDimSliceAttractor hN hr₀ hr₁ hlip : Set E) ≤
      ENNReal.ofReal (higherDimSliceDim N ρ₀ A L c) := by
  simpa [higherDimSliceAttractor_def, higherDimSliceDim_apply] using
    dimH_hyperbolicAttractor_le hN hr₀ hr₁ hlip

section MainHigherDimFoliation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Higher-Dimensional Foliation by Fractal Curve Trees** over `hyperrectDomain W`: the
transverse domain has Hausdorff dimension $n$, each slice limit set is compact, nonempty,
self-similar, and has exact Hausdorff dimension `higherDimSliceDim N ρ₀ A L c > 0`, and the
slice dimension field is smooth ($C^\infty$) over `hyperrectDomain W`. -/
theorem thm_higherDim_foliation {n N : ℕ} (hN : 2 ≤ N)
    {W : Fin n → ℝ} (hW : ∀ i : Fin n, 0 < W i) {L A : ℝ} (hL : 0 < L) (hA : A ∈ Set.Ioo 0 1)
    {ρ₀ : (Fin n → ℝ) → ℝ} (hρ₀ : ContDiffOn ℝ ⊤ ρ₀ (hyperrectDomain W))
    (hr : ∀ c ∈ hyperrectDomain W, higherDimSliceContraction ρ₀ A L c ∈ Set.Ioo 0 1)
    {branchMap : (Fin n → ℝ) → Fin N → E → E} {X V : (Fin n → ℝ) → Set E}
    (hcifs : ∀ c ∈ hyperrectDomain W, Dynamics.IsConformalIFS (branchMap c) (X c) (V c))
    (hsim : ∀ c ∈ hyperrectDomain W, ∀ (k : Fin N), ∀ x ∈ V c,
      ‖fderiv ℝ (branchMap c k) x‖ = higherDimSliceContraction ρ₀ A L c) :
    (hyperrectDomain W).Nonempty ∧ dimH (hyperrectDomain W) = (n : ℝ≥0∞) ∧
    A ^ L ∈ Set.Ioo 0 1 ∧ (∀ c ∈ hyperrectDomain W, 0 < ρ₀ c) ∧
    (∀ (c : Fin n → ℝ) (hc : c ∈ hyperrectDomain W),
      IsCompact (hcifs c hc).limitSet ∧ (hcifs c hc).limitSet.Nonempty ∧
      (⋃ k : Fin N, branchMap c k '' (hcifs c hc).limitSet) = (hcifs c hc).limitSet ∧
      dimH (hcifs c hc).limitSet = ENNReal.ofReal (higherDimSliceDim N ρ₀ A L c) ∧
      0 < higherDimSliceDim N ρ₀ A L c) ∧
    ContDiffOn ℝ ⊤ (higherDimSliceDim N ρ₀ A L) (hyperrectDomain W) := by
  classical
  let _ : TopologicalSpace (Fin N) := ⊥; have _ : DiscreteTopology (Fin N) := ⟨rfl⟩
  have hAL_pos : 0 < A ^ L := Real.rpow_pos_of_pos hA.1 L
  refine ⟨nonempty_hyperrectDomain fun i ↦ (hW i).le, (dimH_hyperrectDomain hW).2,
    ⟨hAL_pos, Real.rpow_lt_one hA.1.le hA.2 hL⟩,
    fun c hc ↦ pos_of_mul_pos_left (by simpa [higherDimSliceContraction_apply] using (hr c hc).1)
      hAL_pos.le,
    fun c hc ↦ ?_, contDiffOn_higherDimSliceDim hρ₀ hr⟩
  have hrc := hr c hc; have h := hcifs c hc
  refine ⟨isCompact_range h.continuous_codingMap, h.limitSet_nonempty,
    h.limitSet_eq_iUnion.symm, ?_, higherDimSliceDim_pos hN hrc.1 hrc.2⟩
  exact h.dimH_limitSet_eq_of_similarity_tsum_eq_one
    (c := fun _ : Fin N ↦ higherDimSliceContraction ρ₀ A L c) (hsim c hc)
    (higherDimSliceDim_nonneg hrc.1 hrc.2)
    (sum_rpow_higherDimSliceDim_eq_one (by omega) hrc.1 hrc.2)

/-- Combined curve-tree smoothness and Hutchinson-attractor Hausdorff dimension theorem over an
$n$-dimensional transverse interface domain `hyperrectDomain W`. -/
theorem thm_higherDim_foliation_attractor {n N : ℕ} (hN : 2 ≤ N)
    {W : Fin n → ℝ} (hW : ∀ i : Fin n, 0 < W i) {L A : ℝ} (hL : 0 < L) (hA : A ∈ Set.Ioo 0 1)
    {ρ₀ : (Fin n → ℝ) → ℝ} (hρ₀ : ContDiffOn ℝ ⊤ ρ₀ (hyperrectDomain W))
    (hr : ∀ c ∈ hyperrectDomain W, higherDimSliceContraction ρ₀ A L c ∈ Set.Ioo 0 1)
    {branchMap : (Fin n → ℝ) → Fin N → E → E} {rootCurve : (Fin n → ℝ) → ℝ → E}
    {X V : (Fin n → ℝ) → Set E}
    (hbranch_smooth : ∀ c ∈ hyperrectDomain W, ∀ k : Fin N, ContDiff ℝ ⊤ (branchMap c k))
    (hroot_smooth : ∀ c ∈ hyperrectDomain W, ContDiffOn ℝ ⊤ (rootCurve c) (Set.Icc 0 L))
    (hlip : ∀ c ∈ hyperrectDomain W, ∀ (k : Fin N), ∀ x y : E,
      dist (branchMap c k x) (branchMap c k y) ≤ higherDimSliceContraction ρ₀ A L c * dist x y)
    (hcifs : ∀ c ∈ hyperrectDomain W, Dynamics.IsConformalIFS (branchMap c) (X c) (V c))
    (hsim : ∀ c ∈ hyperrectDomain W, ∀ (k : Fin N), ∀ x ∈ V c,
      ‖fderiv ℝ (branchMap c k) x‖ = higherDimSliceContraction ρ₀ A L c) :
    dimH (hyperrectDomain W) = (n : ℝ≥0∞) ∧
    (∀ (c : Fin n → ℝ) (hc : c ∈ hyperrectDomain W),
      (∀ w : Dynamics.Word (Fin N),
        ContDiffOn ℝ ⊤ (higherDimSliceBranchCurve branchMap rootCurve c w) (Set.Icc 0 L)) ∧
      (hcifs c hc).limitSet =
        (higherDimSliceAttractor (by omega : 1 ≤ N)
          (hr c hc).1 (hr c hc).2 (hlip c hc) : Set E) ∧
      dimH (higherDimSliceAttractor (by omega : 1 ≤ N)
        (hr c hc).1 (hr c hc).2 (hlip c hc) : Set E) =
        ENNReal.ofReal (higherDimSliceDim N ρ₀ A L c) ∧
      0 < higherDimSliceDim N ρ₀ A L c) ∧
    ContDiffOn ℝ ⊤ (higherDimSliceDim N ρ₀ A L) (hyperrectDomain W) := by
  have hmain := thm_higherDim_foliation hN hW hL hA hρ₀ hr hcifs hsim
  refine ⟨hmain.2.1, fun c hc ↦ ?_, hmain.2.2.2.2.2⟩
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩; have hrc := hr c hc
  have hlim_eq : (hcifs c hc).limitSet =
      (higherDimSliceAttractor (by omega : 1 ≤ N) hrc.1 hrc.2 (hlip c hc) : Set E) := by
    rw [higherDimSliceAttractor_def]
    exact limitSet_eq_hyperbolicAttractor (hcifs c hc)
      (isHyperbolicIFSWith_higherDimSlice hrc.1 hrc.2 (hlip c hc))
  rcases hmain.2.2.2.2.1 c hc with ⟨_, _, _, hdim, hpos⟩
  exact ⟨contDiffOn_higherDimSliceBranchCurve (hbranch_smooth c hc) (hroot_smooth c hc),
    hlim_eq, hlim_eq ▸ hdim, hpos⟩

end MainHigherDimFoliation

end HigherDimFoliation

/-! ### Section 2: Concrete 3-D Analytic Patch Tree and 2-D Slice Dimension Field Witnesses -/

section ThreeDimWitness

/-- Standard $i$-th orthonormal basis vector in $\mathbb{R}^3$. -/
abbrev e3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)

private lemma wordOffset_append_singleton (w : Dynamics.Word (Fin 2)) (k : Fin 2) :
    exampleWordOffset (w ++ [k]) = exampleWordOffset w + (if k = 0 then 1 else -1) := by
  induction w with
  | nil => fin_cases k <;> simp [exampleWordOffset_cons, exampleWordOffset_nil]
  | cons a u ih =>
    rw [List.cons_append, exampleWordOffset_cons, ih, exampleWordOffset_cons]; ring

/-- State-dependent 3-D generator system on $\mathbb{R}^3 \times \mathbb{R}^3$:
$V_0 = e_0 - x_2 e_2$, $V_1 = e_1 - x_2 e_2$, $V_2 = -x_2 e_2$. -/
def example3DGeneratorSystem : HigherDimGeneratorSystem 3 3 where
  V i _ x := (if i = 0 then e3 0 else if i = 1 then e3 1 else 0) - x 2 • e3 2

private def coord2CLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

private def coord2ScaleCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  coord2CLM.smulRight (e3 2)

/-- Joint real-analyticity of each vector field in `example3DGeneratorSystem`. -/
theorem analytic_example3DGeneratorSystem (i : Fin 3) :
    AnalyticOnNhd ℝ (Function.uncurry (example3DGeneratorSystem.V i)) Set.univ := by
  let c : EuclideanSpace ℝ (Fin 3) := if i = 0 then e3 0 else if i = 1 then e3 1 else 0
  have hEq : Function.uncurry (example3DGeneratorSystem.V i) =
      fun p : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 3) ↦
        c - (coord2ScaleCLM.comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)) p :=
    funext fun ⟨s, x⟩ ↦ rfl
  rw [hEq]
  exact analyticOnNhd_const.sub
    ((coord2ScaleCLM.comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)).analyticOnNhd Set.univ)

/-- Global Frobenius commutator compatibility of `example3DGeneratorSystem` on
$\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem compatible_example3DGeneratorSystem :
    IsHigherDimFrobeniusCompatibleOn example3DGeneratorSystem Set.univ := by
  rw [isHigherDimFrobeniusCompatibleOn_iff]
  intro p _ i j
  have hdt : ∀ a b : Fin 3,
      fderiv ℝ (fun t : ℝ ↦ example3DGeneratorSystem.V a (Function.update p.1 b t) p.2)
        (p.1 b) 1 = 0 := fun a b ↦ by
    have hc : HasFDerivAt (𝕜 := ℝ)
        (fun t : ℝ ↦ example3DGeneratorSystem.V a (Function.update p.1 b t) p.2)
        0 (p.1 b) := hasFDerivAt_const _ _
    rw [hc.fderiv]; simp
  have hdx : ∀ a : Fin 3, ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y ↦ example3DGeneratorSystem.V a p.1 y) p.2 v = - coord2ScaleCLM v :=
    fun a v ↦ by
    let c : EuclideanSpace ℝ (Fin 3) := if a = 0 then e3 0 else if a = 1 then e3 1 else 0
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ c - coord2ScaleCLM y)
        (0 - coord2ScaleCLM) p.2 := (hasFDerivAt_const c p.2).sub coord2ScaleCLM.hasFDerivAt
    have heq : (fun y ↦ example3DGeneratorSystem.V a p.1 y) = fun y ↦ c - coord2ScaleCLM y :=
      funext fun _ ↦ rfl
    rw [heq, hfd.fderiv]; simp
  rw [hdt i j, hdt j i, zero_add, zero_add, hdx i, hdx j]
  have hval : ∀ b : Fin 3,
      coord2ScaleCLM (example3DGeneratorSystem.V b p.1 p.2) = (- p.2 2) • e3 2 := fun b ↦ by
    change coord2CLM (example3DGeneratorSystem.V b p.1 p.2) • e3 2 = _
    congr 1; fin_cases b <;> simp [coord2CLM, example3DGeneratorSystem, e3]
  rw [hval j, hval i]

/-- Distinct binary branch interface transport maps $T^{(k)}(x) = x \pm e_0$ on $\mathbb{R}^3$. -/
def example3DBranchTransport (k : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if k = 0 then x + e3 0 else x - e3 0

/-- Global real-analyticity of `example3DBranchTransport k` on $\mathbb{R}^3$. -/
theorem analytic_example3DBranchTransport (k : Fin 2) :
    AnalyticOnNhd ℝ (example3DBranchTransport k) Set.univ := by
  have hk : example3DBranchTransport k =
      if k = 0 then (fun x ↦ x + e3 0) else (fun x ↦ x - e3 0) :=
    funext fun x ↦ by split_ifs <;> simp [example3DBranchTransport, *]
  rw [hk]; split_ifs
  · exact analyticOnNhd_id.add analyticOnNhd_const
  · exact analyticOnNhd_id.sub analyticOnNhd_const

/-- Exact 3-D analytic state $X_w(s) = (s_0 + \mathrm{offset}(w)) e_0 + s_1 e_1 +
e^{-(s_0 + s_1 + s_2 + |w|)} e_2$. -/
def example3DState (w : Dynamics.Word (Fin 2)) (s : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (s 0 + exampleWordOffset w) • e3 0 + s 1 • e3 1 +
    Real.exp (-(s 0 + s 1 + s 2 + (w.length : ℝ))) • e3 2

/-- Global real-analyticity of `example3DState w` on $\mathbb{R}^3$. -/
theorem analytic_example3DState (w : Dynamics.Word (Fin 2)) :
    AnalyticOnNhd ℝ (example3DState w) Set.univ := by
  intro s _
  have hp : ∀ j : Fin 3, AnalyticAt ℝ (fun q : Fin 3 → ℝ ↦ q j) s := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).analyticAt s
  have hexp : AnalyticAt ℝ
      (fun q : Fin 3 → ℝ ↦ Real.exp (-(q 0 + q 1 + q 2 + (w.length : ℝ)))) s :=
    ((((hp 0).add (hp 1)).add (hp 2)).add analyticAt_const).neg.rexp'
  exact ((((hp 0).add analyticAt_const).smul analyticAt_const).add
    ((hp 1).smul analyticAt_const)).add (hexp.smul analyticAt_const)

/-- `example3DState w` solves `example3DGeneratorSystem` on all of $\mathbb{R}^3$. -/
theorem sol_example3DState (w : Dynamics.Word (Fin 2)) :
    IsHigherDimGeneratorSolOn example3DGeneratorSystem (example3DState w) Set.univ := by
  rw [isHigherDimGeneratorSolOn_iff]
  intro s _ i
  have h2 : example3DState w s 2 = Real.exp (-(s 0 + s 1 + s 2 + (w.length : ℝ))) := by
    simp [example3DState, e3]
  have hd_exp : ∀ (a t₀ : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.exp (-(t + a)) • e3 2)
        ((- Real.exp (-(t₀ + a))) • e3 2) t₀ := fun a t₀ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t + a))) (- Real.exp (-(t₀ + a))) t₀ := by
      simpa [Function.comp_def, neg_add, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-(t₀ + a))).comp t₀ ((hasDerivAt_id t₀).add_const a).neg
    exact hd.smul_const (e3 2)
  fin_cases i
  · dsimp
    have hd0 : HasDerivAt (fun t : ℝ ↦ (t + exampleWordOffset w) • e3 0) (e3 0) (s 0) := by
      simpa using ((hasDerivAt_id (s 0)).add_const (exampleWordOffset w)).smul_const (e3 0)
    have hsum := (hd0.add (hasDerivAt_const (s 0) (s 1 • e3 1))).add
      (hd_exp (s 1 + s 2 + (w.length : ℝ)) (s 0))
    convert hsum using 1
    · ext t; simp [example3DState, Function.update, add_assoc]
    · simp [example3DGeneratorSystem, h2, add_assoc, sub_eq_add_neg]
  · dsimp
    have hd1 : HasDerivAt (fun t : ℝ ↦ t • e3 1) (e3 1) (s 1) := by
      simpa using (hasDerivAt_id (s 1)).smul_const (e3 1)
    have hsum := ((hasDerivAt_const (s 1) ((s 0 + exampleWordOffset w) • e3 0)).add hd1).add
      (hd_exp (s 0 + s 2 + (w.length : ℝ)) (s 1))
    convert hsum using 1
    · ext t; simp [example3DState, Function.update]; ring_nf
    · simp only [example3DGeneratorSystem, h2, zero_add]
      rw [show s 1 + (s 0 + s 2 + (w.length : ℝ)) = s 0 + s 1 + s 2 + (w.length : ℝ) by ring]
      simp [sub_eq_add_neg]
  · dsimp
    have hsum := ((hasDerivAt_const (s 2) ((s 0 + exampleWordOffset w) • e3 0)).add
      (hasDerivAt_const (s 2) (s 1 • e3 1))).add
      (hd_exp (s 0 + s 1 + (w.length : ℝ)) (s 2))
    convert hsum using 1
    · ext t; simp [example3DState, Function.update]; ring_nf
    · simp only [example3DGeneratorSystem, h2, zero_add]
      rw [show s 2 + (s 0 + s 1 + (w.length : ℝ)) = s 0 + s 1 + s 2 + (w.length : ℝ) by ring]
      simp

/-- `example3DState` satisfies 2-dimensional interface boundary inheritance across $[0, 1]^2$
under `example3DBranchTransport k`. -/
theorem inherited_example3DState (w : Dynamics.Word (Fin 2)) (k : Fin 2) :
    IsHigherDimInheritedBoundaryData (example3DBranchTransport k) 1 (fun _ ↦ 1)
      (example3DState w) (example3DState (w ++ [k])) := by
  rw [isHigherDimInheritedBoundaryData_iff]
  intro c _
  have h0 : ∀ t, Fin.snoc (α := fun _ ↦ ℝ) c t 0 = c 0 := fun t ↦
    Fin.snoc_castSucc (n := 2) (α := fun _ ↦ ℝ) t c 0
  have h1 : ∀ t, Fin.snoc (α := fun _ ↦ ℝ) c t 1 = c 1 := fun t ↦
    Fin.snoc_castSucc (n := 2) (α := fun _ ↦ ℝ) t c 1
  have h2 : ∀ t, Fin.snoc (α := fun _ ↦ ℝ) c t 2 = t := fun t ↦
    Fin.snoc_last (n := 2) (α := fun _ ↦ ℝ) t c
  simp only [example3DState, example3DBranchTransport, h0, h1, h2, wordOffset_append_singleton,
    List.length_append, List.length_cons, List.length_nil, zero_add, Nat.cast_add, Nat.cast_one]
  rw [show c 0 + c 1 + 0 + ((w.length : ℝ) + 1) = c 0 + c 1 + 1 + (w.length : ℝ) by ring]
  fin_cases k <;> simp [add_smul, sub_eq_add_neg] <;> abel

/-- Non-degenerate 3-dimensional ($d_p = 3$) `HigherDimAnalyticPatchTree` witness with 2-D
interfaces on $[0, 1]^2$, depth $s_2 \in [0, 1]$, state-dependent $V$, and distinct transports. -/
def example3DAnalyticPatchTree : HigherDimAnalyticPatchTree 2 2 3 3 where
  W := fun _ ↦ 1
  L := 1
  hW _ := zero_le_one
  hL := zero_le_one
  sys _ := example3DGeneratorSystem
  transport _ k := example3DBranchTransport k
  proj := id
  state := example3DState
  sol_state w := (sol_example3DState w).mono (Set.subset_univ _)
  inherited_state := inherited_example3DState
  domNbhd _ := Set.univ
  stateNbhd _ := Set.univ
  isOpen_domNbhd _ := isOpen_univ
  patchDomain_subset _ := Set.subset_univ _
  isOpen_stateNbhd _ := isOpen_univ
  analytic_V _ i := (analytic_example3DGeneratorSystem i).mono (Set.subset_univ _)
  compatible _ := compatible_example3DGeneratorSystem.mono (Set.subset_univ _)
  analytic_transport _ k := analytic_example3DBranchTransport k
  analytic_state := analytic_example3DState
  sol_state_nbhd := sol_example3DState
  analytic_proj := analyticOnNhd_id

/-- Non-degeneracy of `example3DAnalyticPatchTree`: child branches `[0]` and `[1]` are distinct
and the root base and tip interfaces are distinct. -/
theorem example3DAnalyticPatchTree_nondegenerate :
    example3DAnalyticPatchTree.realised [0] 0 ≠ example3DAnalyticPatchTree.realised [1] 0 ∧
      higherDimBaseInterface (example3DAnalyticPatchTree.realised []) 0 ≠
        higherDimTipInterface (example3DAnalyticPatchTree.realised []) 1 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [example3DAnalyticPatchTree, example3DState, exampleWordOffset_cons,
      exampleWordOffset_nil, e3] at h0
    norm_num at h0
  · intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp only [higherDimBaseInterface_apply, higherDimTipInterface_apply,
      HigherDimPatchTree.realised_apply, example3DAnalyticPatchTree, id_eq, example3DState,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3, PiLp.single_apply] at h2
    have he0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (0 : ℝ) 2 = 0 :=
      Fin.snoc_last (n := 2) (α := fun _ ↦ ℝ) 0 0
    have he1 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (1 : ℝ) 2 = 1 :=
      Fin.snoc_last (n := 2) (α := fun _ ↦ ℝ) 1 0
    have ha0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (0 : ℝ) 0 = 0 :=
      Fin.snoc_castSucc (n := 2) (α := fun _ ↦ ℝ) 0 0 0
    have ha1 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (0 : ℝ) 1 = 0 :=
      Fin.snoc_castSucc (n := 2) (α := fun _ ↦ ℝ) 0 0 1
    have hb0 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (1 : ℝ) 0 = 0 :=
      Fin.snoc_castSucc (n := 2) (α := fun _ ↦ ℝ) 1 0 0
    have hb1 : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (1 : ℝ) 1 = 0 :=
      Fin.snoc_castSucc (n := 2) (α := fun _ ↦ ℝ) 1 0 1
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one,
      List.length_nil, CharP.cast_eq_zero, ha0, ha1, hb0, hb1, he0, he1, neg_zero,
      Real.exp_zero] at h2
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

/-- Smooth non-constant 2-D base progression-rate profile on $[0, 1]^2$. -/
def example2DRho₀ (c : Fin 2 → ℝ) : ℝ :=
  1 / 4 + (1 / 8) * ((Real.sin (Real.pi * c 0)) ^ 2 + (Real.sin (Real.pi * c 1)) ^ 2)

/-- Uniform range bound $\mathrm{example2DRho}_0(c) \in [1 / 4, 1 / 2]$ for all
$c \in \mathbb{R}^2$. -/
theorem example2DRho₀_mem_Icc (c : Fin 2 → ℝ) :
    example2DRho₀ c ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
  have h00 := sq_nonneg (Real.sin (Real.pi * c 0))
  have h01 := Real.sin_sq_le_one (Real.pi * c 0)
  have h10 := sq_nonneg (Real.sin (Real.pi * c 1))
  have h11 := Real.sin_sq_le_one (Real.pi * c 1)
  rw [example2DRho₀, Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩

/-- Global real-analyticity of `example2DRho₀` on $\mathbb{R}^2$. -/
theorem analyticOnNhd_example2DRho₀ : AnalyticOnNhd ℝ example2DRho₀ Set.univ := by
  have hp : ∀ j : Fin 2, AnalyticOnNhd ℝ (fun c : Fin 2 → ℝ ↦ c j) Set.univ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).analyticOnNhd Set.univ
  have hsin : ∀ j : Fin 2,
      AnalyticOnNhd ℝ (fun c : Fin 2 → ℝ ↦ (Real.sin (Real.pi * c j)) ^ 2) Set.univ := fun j ↦
    (Real.analyticOnNhd_sin.comp (analyticOnNhd_const.mul (hp j)) (Set.mapsTo_univ _ _)).pow 2
  exact analyticOnNhd_const.add (analyticOnNhd_const.mul ((hsin 0).add (hsin 1)))

/-- Pointwise bounds $r(c) \in [1 / 8, 1 / 4] \subseteq (0, 1)$ for `example2DRho₀` with
$A = 1 / 2$ and $L = 1$. -/
theorem sliceContraction_example2D_bounds (c : Fin 2 → ℝ) :
    higherDimSliceContraction example2DRho₀ (1 / 2) 1 c ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) ∧
      higherDimSliceContraction example2DRho₀ (1 / 2) 1 c ∈ Set.Ioo 0 1 ∧
      higherDimSliceContraction example2DRho₀ (1 / 2) 1 c ≤ 1 / 2 := by
  have hmem := example2DRho₀_mem_Icc c
  rw [higherDimSliceContraction_apply, Real.rpow_one]
  exact ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩,
    ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, by linarith [hmem.2]⟩

/-- Both $C^\infty$-smoothness and real-analyticity hold for the 2-D slice dimension field of
`example2DRho₀` on $[0, 1]^2$. -/
theorem regular_sliceDim_example2D :
    ContDiffOn ℝ ⊤ (higherDimSliceDim 2 example2DRho₀ (1 / 2) 1)
        (hyperrectDomain (fun _ : Fin 2 ↦ 1)) ∧
      AnalyticOnNhd ℝ (higherDimSliceDim 2 example2DRho₀ (1 / 2) 1)
        (hyperrectDomain (fun _ : Fin 2 ↦ 1)) :=
  ⟨contDiffOn_higherDimSliceDim
      ((analyticOnNhd_example2DRho₀.contDiffOn_of_completeSpace.of_le le_top).mono
        (Set.subset_univ _))
      fun c _ ↦ (sliceContraction_example2D_bounds c).2.1,
    analyticOnNhd_higherDimSliceDim (analyticOnNhd_example2DRho₀.mono (Set.subset_univ _))
      fun c _ ↦ (sliceContraction_example2D_bounds c).2.1⟩

/-- Non-constancy of the 2-D slice dimension field on $[0, 1]^2$:
$d_{\mathrm{slice}}(0, 0) = 1 / 3 < 1 / 2 = d_{\mathrm{slice}}(1 / 2, 1 / 2)$. -/
theorem sliceDim_example2D_nonconstant :
    higherDimSliceDim 2 example2DRho₀ (1 / 2) 1 ![0, 0] = 1 / 3 ∧
      higherDimSliceDim 2 example2DRho₀ (1 / 2) 1 ![1 / 2, 1 / 2] = 1 / 2 ∧
      higherDimSliceDim 2 example2DRho₀ (1 / 2) 1 ![0, 0] <
        higherDimSliceDim 2 example2DRho₀ (1 / 2) 1 ![1 / 2, 1 / 2] := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h0 : higherDimSliceDim 2 example2DRho₀ (1 / 2) 1 ![0, 0] = 1 / 3 := by
    rw [higherDimSliceDim_apply, higherDimSliceContraction_apply]
    have hr0 : example2DRho₀ ![0, 0] * (1 / 2 : ℝ) ^ (1 : ℝ) = (8 : ℝ)⁻¹ := by
      simp [example2DRho₀]; norm_num
    rw [hr0, one_div, inv_inv, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num; field_simp [hlog2]
  have h1 : higherDimSliceDim 2 example2DRho₀ (1 / 2) 1 ![1 / 2, 1 / 2] = 1 / 2 := by
    rw [higherDimSliceDim_apply, higherDimSliceContraction_apply]
    have hsin : Real.sin (Real.pi * 2⁻¹) = 1 := by
      rw [← one_div, mul_one_div, Real.sin_pi_div_two]
    have hr1 : example2DRho₀ ![1 / 2, 1 / 2] * (1 / 2 : ℝ) ^ (1 : ℝ) = (4 : ℝ)⁻¹ := by
      simp [example2DRho₀, hsin]; norm_num
    rw [hr1, one_div, inv_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num; field_simp [hlog2]
  exact ⟨h0, h1, by rw [h0, h1]; norm_num⟩

end ThreeDimWitness

end Papers.arxiv_2606_06400
