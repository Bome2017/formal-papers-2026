module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Neumayer, Tino Ullrich, "A sharp
   bound for sampling widths in the uniform norm: kernel $D$-optimal designs and oversampling",
   arXiv:2609.15556, https://arxiv.org/abs/2609.15556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15556.KernelDictionary
public import Papers.arxiv_2609_15556.SharpnessDesign

import Papers.arxiv_2609_15556.HilbertSelection
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Sharp Bounds Between Linear Sampling Widths and Gelfand Widths in Bounded RKHSs

This module establishes the main theorem of Neumayer and Ullrich (`arXiv:2609.15556`,
Section 1 `\label{thm:main}` and Section 4 `\label{sec:dictionary}`) together with its same-index
and oversampling corollaries and an infinite-dimensional strictly positive-definite bounded RKHS
witness verifying joint intended-domain non-vacuity.

## Main declarations

* `KernelDesign.linearSamplingWidth_rkhs_le_gelfandWidth`: for every bounded scalar RKHS `H` on
  `D` and integers `1 ≤ n ≤ m`,
  `Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) m ≤`
  `((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n`.
* `KernelDesign.linearSamplingWidth_rkhs_self_le`,
  `KernelDesign.linearSamplingWidth_rkhs_le_of_ceil_le`,
  `KernelDesign.linearSamplingWidth_rkhs_ceil_le`,
  `KernelDesign.linearSamplingWidth_rkhs_two_mul_le_ratio`,
  `KernelDesign.linearSamplingWidth_rkhs_two_mul_le`: same-index ($m = n$), constant-oversampling
  ($m \ge \lceil b n \rceil$), and double-oversampling ($m = 2n$) corollaries.
* `KernelDesign.sharpDesignRKHS`, `KernelDesign.isBoundedKernel_sharpDesignRKHS`,
  `KernelDesign.isStrictlyPosDef_kernel_sharpDesignRKHS`,
  `KernelDesign.re_kernel_sharpDesignRKHS_diag`,
  `KernelDesign.re_kernel_sharpDesignRKHS_diag_le_one`,
  `KernelDesign.linearSamplingWidth_sharpDesignRKHS_eq`,
  `KernelDesign.gelfandWidth_sharpDesignRKHS_eq`,
  `KernelDesign.exists_rkhs_strictlyPosDef_linearSamplingWidth_gt`: realization of the lifted
  Fourier design kernel $K_\delta$ on `Fin (m + 1)` and sharpness of the leading factor
  `(m + 1) / (m - n + 1)`.
* `KernelDesign.natGeomDiagKernel`, `KernelDesign.NatGeomDiagSpace`,
  `KernelDesign.isBoundedKernel_natGeomDiagSpace`,
  `KernelDesign.isStrictlyPosDef_kernel_natGeomDiagSpace`,
  `KernelDesign.not_finiteDimensional_natGeomDiagSpace`,
  `KernelDesign.gelfandWidth_natGeomDiagSpace_pos`: infinite-dimensional strictly positive-definite
  bounded RKHS over `ℕ` with strictly positive widths.

## Source correspondence

* `main.tex` (Section 1 and Section 4 `\label{sec:dictionary}`):
  - `\label{thm:main}`, `\eqref{eq:main}` (Eq. (1.4)) and Eq. (1.5):
    `KernelDesign.linearSamplingWidth_rkhs_le_gelfandWidth`,
    `KernelDesign.exists_rkhs_strictlyPosDef_linearSamplingWidth_gt`
  - Eq. (1.6) ($m = n$): `KernelDesign.linearSamplingWidth_rkhs_self_le`
  - `\eqref{f21}` ($m = 2n$): `KernelDesign.linearSamplingWidth_rkhs_two_mul_le_ratio`,
    `KernelDesign.linearSamplingWidth_rkhs_two_mul_le`
  - `\eqref{eq:b}` ($m = \lceil bn \rceil$):
    `KernelDesign.linearSamplingWidth_rkhs_le_of_ceil_le`,
    `KernelDesign.linearSamplingWidth_rkhs_ceil_le`
  - Proof of `\label{thm:main}` (Section 4, kernel $K_\delta$ on `{1, ..., N}`):
    `KernelDesign.sharpDesignRKHS`, `KernelDesign.isBoundedKernel_sharpDesignRKHS`,
    `KernelDesign.isStrictlyPosDef_kernel_sharpDesignRKHS`,
    `KernelDesign.re_kernel_sharpDesignRKHS_diag`,
    `KernelDesign.re_kernel_sharpDesignRKHS_diag_le_one`,
    `KernelDesign.linearSamplingWidth_sharpDesignRKHS_eq`,
    `KernelDesign.gelfandWidth_sharpDesignRKHS_eq`

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace KernelDesign

/-! ### Main Upper Bound and Oversampling Corollaries -/

section MainUpperBound

/-- **Main sampling-vs-Gelfand width upper bound**: for every scalar reproducing kernel Hilbert
space `H` over `D` with bounded kernel `hK` and all integers `1 ≤ n ≤ m`,
`Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) m ≤`
`((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n`. -/
theorem linearSamplingWidth_rkhs_le_gelfandWidth {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) {m n : ℕ} (hn : 1 ≤ n) (hmn : n ≤ m) :
    Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) m ≤
      ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) *
        Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n := by
  rcases isEmpty_or_nonempty D with _ | _
  · rw [Metric.linearSamplingWidth_eq_zero_of_isEmpty]
    exact mul_nonneg (by positivity) (Metric.gelfandWidth_nonneg _ n)
  · rw [linearSamplingWidth_rkhs_eq_subsetWidth hK m,
      gelfandWidth_rkhs_eq_kolmogorovWidth hK n]
    exact subsetWidth_le_kolmogorovWidth RKHS.nonempty_kernelTranslateSet
      (RKHS.isBounded_kernelTranslateSet hK) hn hmn

/-- **Same-index sampling-vs-Gelfand bound** ($m = n$): for every scalar RKHS `H` over `D` with
bounded kernel `hK` and `1 ≤ n`,
`Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) n ≤`
`((n + 1 : ℕ) : ℝ) * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n`. -/
theorem linearSamplingWidth_rkhs_self_le {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) {n : ℕ} (hn : 1 ≤ n) :
    Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) n ≤
      ((n + 1 : ℕ) : ℝ) * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n := by
  have h := linearSamplingWidth_rkhs_le_gelfandWidth hK hn (le_rfl : n ≤ n)
  have hsub : n - n + 1 = 1 := by omega
  rw [hsub, Nat.cast_one, div_one] at h
  exact h

/-- **General oversampling sampling-vs-Gelfand bound**: for every bounded scalar RKHS `H`, `1 < b`,
`1 ≤ n`, and `Nat.ceil (b * n) ≤ m`,
`Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) m ≤`
`(b / (b - 1)) * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n`. -/
theorem linearSamplingWidth_rkhs_le_of_ceil_le {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) {b : ℝ} (hb : 1 < b) {m n : ℕ}
    (hn : 1 ≤ n) (hm : Nat.ceil (b * n) ≤ m) :
    Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) m ≤
      (b / (b - 1)) * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n := by
  have hmn : n ≤ m := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt : (n : ℝ) < (m : ℝ) :=
      (lt_mul_of_one_lt_left hn_pos hb).trans_le (Nat.ceil_le.mp hm)
    exact (Nat.cast_lt.mp hlt).le
  have hmain := linearSamplingWidth_rkhs_le_gelfandWidth hK hn hmn
  have hcoef := div_add_one_le_div_sub_one_of_ceil_le hb hm
  exact hmain.trans (mul_le_mul_of_nonneg_right hcoef (Metric.gelfandWidth_nonneg _ n))

/-- **Constant-oversampling bound** ($m = \lceil b n \rceil$): for every bounded scalar RKHS `H`,
`1 < b`, and `1 ≤ n`,
`Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) (Nat.ceil (b * n)) ≤`
`(b / (b - 1)) * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n`. -/
theorem linearSamplingWidth_rkhs_ceil_le {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) {b : ℝ} (hb : 1 < b) {n : ℕ} (hn : 1 ≤ n) :
    Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) (Nat.ceil (b * n)) ≤
      (b / (b - 1)) * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n :=
  linearSamplingWidth_rkhs_le_of_ceil_le hK hb hn le_rfl

/-- **Double-oversampling two-step bound** ($m = 2n$): for every bounded scalar RKHS `H` and
`1 ≤ n`, $g_{2n}^{\mathrm{lin}} \le \frac{2n+1}{n+1} c_n \le 2 c_n$. -/
theorem linearSamplingWidth_rkhs_two_mul_le_ratio {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) {n : ℕ} (hn : 1 ≤ n) :
    Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) (2 * n) ≤
        (((2 * n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n ∧
      (((2 * n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n ≤
        2 * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n := by
  have hmn : n ≤ 2 * n := by omega
  have hmain := linearSamplingWidth_rkhs_le_gelfandWidth hK hn hmn
  have hsub : 2 * n - n + 1 = n + 1 := by omega
  rw [hsub] at hmain
  refine ⟨hmain, ?_⟩
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hratio : ((2 * n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hden]
    push_cast
    linarith
  exact mul_le_mul_of_nonneg_right hratio (Metric.gelfandWidth_nonneg _ n)

/-- **Double-oversampling sampling-vs-Gelfand bound** ($m = 2n$): for every bounded scalar RKHS `H`
and `1 ≤ n`,
`Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) (2 * n) ≤`
`2 * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n`. -/
theorem linearSamplingWidth_rkhs_two_mul_le {𝕜 D H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    (hK : RKHS.IsBoundedKernel 𝕜 H) {n : ℕ} (hn : 1 ≤ n) :
    Metric.linearSamplingWidth (RKHS.toLpInftyCLM 𝕜 H hK) (2 * n) ≤
      2 * Metric.gelfandWidth (RKHS.toLpInftyCLM 𝕜 H hK) n :=
  let h := linearSamplingWidth_rkhs_two_mul_le_ratio hK hn
  h.1.trans h.2

end MainUpperBound

/-! ### Sharpness RKHS Construction and Sharpness of the Leading Factor -/

section SharpnessRKHS

/-- Minimal Kolmogorov RKHS on `Fin (m + 1)` generated by the Gram kernel of the lifted Fourier
design frame `KernelDesign.sharpDesignVec m n δ` for `δ ≠ 0`. -/
noncomputable abbrev sharpDesignRKHS {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :=
  kolmogorovSpaceOfFrame (linearIndependent_sharpDesignVec (m := m) (n := n) hδ)

private lemma span_closure_sharpDesignVec {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    (Submodule.span ℂ (Set.range (sharpDesignVec m n δ))).topologicalClosure = ⊤ := by
  have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range (sharpDesignVec m n δ))) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) := by
    rw [finrank_span_eq_card (linearIndependent_sharpDesignVec (m := m) (n := n) hδ),
      Fintype.card_fin, finrank_euclideanSpace_fin]
  rw [Submodule.eq_top_of_finrank_eq hfin]
  exact top_le_iff.mp (Submodule.le_topologicalClosure ⊤)

/-- The sharpness RKHS `KernelDesign.sharpDesignRKHS` has a bounded kernel. -/
theorem isBoundedKernel_sharpDesignRKHS {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    RKHS.IsBoundedKernel ℂ (sharpDesignRKHS (m := m) (n := n) hδ) :=
  isBoundedKernel_kolmogorovSpaceOfFrame (linearIndependent_sharpDesignVec hδ)

/-- The kernel of `KernelDesign.sharpDesignRKHS` is strictly positive definite on `Fin (m + 1)`. -/
theorem isStrictlyPosDef_kernel_sharpDesignRKHS {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    Matrix.IsStrictlyPosDef
      (fun i j : Fin (m + 1) ↦ RKHS.kernel (sharpDesignRKHS (m := m) (n := n) hδ) i j 1) :=
  isStrictlyPosDef_kernel_kolmogorovSpaceOfFrame (linearIndependent_sharpDesignVec hδ)

/-- Exact diagonal kernel formula for `KernelDesign.sharpDesignRKHS` when `n ≤ m`. -/
theorem re_kernel_sharpDesignRKHS_diag {m n : ℕ} (hnm : n ≤ m) {δ : ℝ} (hδ : δ ≠ 0)
    (j : Fin (m + 1)) :
    RCLike.re (RKHS.kernel (sharpDesignRKHS (m := m) (n := n) hδ) j j 1) =
      (n : ℝ) / ((m + 1 : ℕ) : ℝ) +
        δ ^ 2 * (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  let ha := linearIndependent_sharpDesignVec (m := m) (n := n) hδ
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (fun i k : Fin (m + 1) ↦ ⟪sharpDesignVec m n δ i, sharpDesignVec m n δ k⟫_ℂ)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
      (by
        change Matrix.PosSemidef (Matrix.gram ℂ (sharpDesignVec m n δ))
        exact (Matrix.posDef_gram_of_linearIndependent ha).posSemidef)⟩
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one,
    inner_self_eq_norm_sq]
  exact norm_sq_sharpDesignVec hnm δ j

/-- Normalized diagonal kernel bound `K_δ(j, j) ≤ 1` for `n ≤ m` and `0 < δ ≤ 1`. -/
theorem re_kernel_sharpDesignRKHS_diag_le_one {m n : ℕ} (hnm : n ≤ m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (j : Fin (m + 1)) :
    RCLike.re (RKHS.kernel (sharpDesignRKHS (m := m) (n := n) hδ0.ne') j j 1) ≤ 1 := by
  rw [re_kernel_sharpDesignRKHS_diag hnm hδ0.ne' j, ← norm_sq_sharpDesignVec hnm δ j]
  exact norm_sq_sharpDesignVec_le_one hnm hδ0.le hδ1 j

/-- Exact linear sampling $m$-width of `KernelDesign.sharpDesignRKHS` for `1 ≤ n ≤ m` and
`0 < δ`. -/
theorem linearSamplingWidth_sharpDesignRKHS_eq {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) :
    Metric.linearSamplingWidth
        (RKHS.toLpInftyCLM ℂ (sharpDesignRKHS (m := m) (n := n) hδ0.ne')
          (isBoundedKernel_sharpDesignRKHS hδ0.ne')) m =
      δ * Real.sqrt (((m + 1 : ℕ) : ℝ) / (((m - n + 1 : ℕ) : ℝ) + (n : ℝ) * δ ^ 2)) := by
  rw [linearSamplingWidth_kolmogorovSpaceOfFrame_eq (linearIndependent_sharpDesignVec hδ0.ne')
    (span_closure_sharpDesignVec hδ0.ne') m, ← sharpDesignSet_def]
  exact subsetWidth_sharpDesignSet hn hnm hδ0

/-- Exact Gelfand $n$-width of `KernelDesign.sharpDesignRKHS` for `1 ≤ n ≤ m` and `0 < δ ≤ 1`. -/
theorem gelfandWidth_sharpDesignRKHS_eq {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Metric.gelfandWidth
        (RKHS.toLpInftyCLM ℂ (sharpDesignRKHS (m := m) (n := n) hδ0.ne')
          (isBoundedKernel_sharpDesignRKHS hδ0.ne')) n =
      δ * Real.sqrt (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  rw [gelfandWidth_kolmogorovSpaceOfFrame_eq (linearIndependent_sharpDesignVec hδ0.ne')
    (span_closure_sharpDesignVec hδ0.ne') n, ← sharpDesignSet_def]
  exact kolmogorovWidth_sharpDesignSet hn hnm hδ0 hδ1

/-- **Sharpness of the leading factor**: for all integers `1 ≤ n ≤ m` and every real constant
`C < (m + 1) / (m - n + 1)`, there exists a nonempty domain `D` and a complex RKHS `H` on `D`
with a strictly positive-definite bounded kernel such that
`C * Metric.gelfandWidth (RKHS.toLpInftyCLM ℂ H hK) n <`
`Metric.linearSamplingWidth (RKHS.toLpInftyCLM ℂ H hK) m`. -/
theorem exists_rkhs_strictlyPosDef_linearSamplingWidth_gt {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {C : ℝ} (hC : C < ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ)) :
    ∃ (D H : Type)
      (instNorm : NormedAddCommGroup H) (instInner : InnerProductSpace ℂ H)
      (instComplete : CompleteSpace H) (instRKHS : RKHS ℂ H D ℂ)
      (hK : @RKHS.IsBoundedKernel ℂ H inferInstance instNorm instInner instComplete D instRKHS),
      Nonempty D ∧
      Matrix.IsStrictlyPosDef (fun x y : D ↦ RKHS.kernel H x y 1) ∧
      C * Metric.gelfandWidth (RKHS.toLpInftyCLM ℂ H hK) n <
        Metric.linearSamplingWidth (RKHS.toLpInftyCLM ℂ H hK) m := by
  obtain ⟨δ, hδ0, -, hratio⟩ := exists_sharpDesignSet_ratio_gt hn hnm hC
  refine ⟨Fin (m + 1), sharpDesignRKHS (m := m) (n := n) hδ0.ne', inferInstance, inferInstance,
    inferInstance, inferInstance, isBoundedKernel_sharpDesignRKHS hδ0.ne', inferInstance,
    isStrictlyPosDef_kernel_sharpDesignRKHS hδ0.ne', ?_⟩
  rw [linearSamplingWidth_kolmogorovSpaceOfFrame_eq (linearIndependent_sharpDesignVec hδ0.ne')
      (span_closure_sharpDesignVec hδ0.ne') m,
    gelfandWidth_kolmogorovSpaceOfFrame_eq (linearIndependent_sharpDesignVec hδ0.ne')
      (span_closure_sharpDesignVec hδ0.ne') n]
  simpa [sharpDesignSet_def] using hratio

end SharpnessRKHS

/-! ### Infinite-Dimensional Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Diagonal strictly positive-definite bounded kernel $K(i, j) = \delta_{ij} 2^{-i}$ on `ℕ`. -/
noncomputable def natGeomDiagKernel (i j : ℕ) : ℂ :=
  if i = j then (((2 : ℝ) ^ (-(i : ℤ)) : ℝ) : ℂ) else 0

/-- `KernelDesign.natGeomDiagKernel` is strictly positive definite on `ℕ`. -/
theorem isStrictlyPosDef_natGeomDiagKernel : Matrix.IsStrictlyPosDef natGeomDiagKernel := by
  rw [Matrix.isStrictlyPosDef_iff_re_sum_pos]
  refine ⟨fun i j ↦ ?_, fun n x hx c hc ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp only [natGeomDiagKernel, ↓reduceIte]
      exact RCLike.conj_ofReal _
    · have hji : j ≠ i := Ne.symm hij
      simp [natGeomDiagKernel, hij, hji]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    have hdiag : (∑ i : Fin n, ∑ j : Fin n,
        starRingEnd ℂ (c i) * natGeomDiagKernel (x i) (x j) * c j) =
        ∑ i : Fin n, (((2 : ℝ) ^ (-(x i : ℤ)) : ℝ) : ℂ) * (starRingEnd ℂ (c i) * c i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [natGeomDiagKernel, ↓reduceIte]
        ring
      · intro j _ hji
        have hxne : x i ≠ x j := fun h ↦ hji (hx h).symm
        simp [natGeomDiagKernel, hxne]
      · simp
    rw [hdiag, map_sum]
    have hterm_eq (i : Fin n) :
        RCLike.re ((((2 : ℝ) ^ (-(x i : ℤ)) : ℝ) : ℂ) * (starRingEnd ℂ (c i) * c i)) =
          (2 : ℝ) ^ (-(x i : ℤ)) * ‖c i‖ ^ 2 := by
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, mul_comm, RCLike.re_ofReal_mul,
        show RCLike.re (((2 : ℝ) ^ (-(x i : ℤ)) : ℝ) : ℂ) = (2 : ℝ) ^ (-(x i : ℤ)) from
          Complex.ofReal_re _,
        mul_comm]
    simp_rw [hterm_eq]
    refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hi₀) 2)

/-- `KernelDesign.natGeomDiagKernel` is positive semidefinite on `ℕ`. -/
theorem posSemidef_natGeomDiagKernel : Matrix.PosSemidef natGeomDiagKernel :=
  isStrictlyPosDef_natGeomDiagKernel.posSemidef

/-- Infinite-dimensional Kolmogorov RKHS on `ℕ` associated with `KernelDesign.natGeomDiagKernel`. -/
noncomputable abbrev NatGeomDiagSpace :=
  Matrix.PosSemidef.KolmogorovSpace posSemidef_natGeomDiagKernel

private lemma kernel_natGeomDiagSpace_apply (i j : ℕ) :
    RKHS.kernel NatGeomDiagSpace i j 1 = natGeomDiagKernel i j := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator natGeomDiagKernel).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_natGeomDiagKernel⟩
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

private lemma inner_kerFun_natGeomDiagSpace (i j : ℕ) :
    ⟪RKHS.kerFun NatGeomDiagSpace i 1, RKHS.kerFun NatGeomDiagSpace j 1⟫_ℂ =
      natGeomDiagKernel i j := by
  rw [← RKHS.kernel_inner NatGeomDiagSpace j i 1 1, RCLike.inner_apply, one_mul,
    kernel_natGeomDiagSpace_apply j i]
  exact isStrictlyPosDef_natGeomDiagKernel.isHermitian.apply i j

/-- `KernelDesign.NatGeomDiagSpace` has a bounded kernel (with kernel norms bounded by `1`). -/
theorem isBoundedKernel_natGeomDiagSpace : RKHS.IsBoundedKernel ℂ NatGeomDiagSpace := by
  rw [RKHS.isBoundedKernel_iff_exists_norm_le]
  refine ⟨1, fun i ↦ ?_⟩
  rw [RKHS.norm_kerFun_one_eq_sqrt_re, ← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  rw [kernel_natGeomDiagSpace_apply i i]
  simp only [natGeomDiagKernel, ↓reduceIte]
  rw [show RCLike.re (((2 : ℝ) ^ (-(i : ℤ)) : ℝ) : ℂ) = (2 : ℝ) ^ (-(i : ℤ)) from
    Complex.ofReal_re _]
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- The reproducing kernel of `KernelDesign.NatGeomDiagSpace` is strictly positive definite on
`ℕ`. -/
theorem isStrictlyPosDef_kernel_natGeomDiagSpace :
    Matrix.IsStrictlyPosDef (fun i j : ℕ ↦ RKHS.kernel NatGeomDiagSpace i j 1) := by
  have heq : (fun i j : ℕ ↦ RKHS.kernel NatGeomDiagSpace i j 1) = natGeomDiagKernel := by
    ext i j
    exact kernel_natGeomDiagSpace_apply i j
  rw [heq]
  exact isStrictlyPosDef_natGeomDiagKernel

/-- `KernelDesign.NatGeomDiagSpace` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_natGeomDiagSpace : ¬ FiniteDimensional ℂ NatGeomDiagSpace := by
  intro hfin
  let d : ℕ := Module.finrank ℂ NatGeomDiagSpace
  let f : Fin (d + 1) → NatGeomDiagSpace := fun i ↦ RKHS.kerFun NatGeomDiagSpace (i : ℕ) 1
  have hli : LinearIndependent ℂ f := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · intro h0
      have hsq : ‖f i‖ ^ 2 = 0 := by simp [h0]
      rw [RKHS.norm_kerFun_one_sq, kernel_natGeomDiagSpace_apply] at hsq
      simp only [natGeomDiagKernel, ↓reduceIte] at hsq
      rw [show RCLike.re (((2 : ℝ) ^ (-((i : ℕ) : ℤ)) : ℝ) : ℂ) =
        (2 : ℝ) ^ (-((i : ℕ) : ℤ)) from Complex.ofReal_re _] at hsq
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((i : ℕ) : ℤ)) := by positivity
      linarith
    · dsimp only [f]
      rw [inner_kerFun_natGeomDiagSpace]
      simp only [natGeomDiagKernel, Fin.val_ne_of_ne hij, ↓reduceIte]
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Every Gelfand $n$-width of the evaluation embedding of `KernelDesign.NatGeomDiagSpace` is
strictly positive. -/
theorem gelfandWidth_natGeomDiagSpace_pos (n : ℕ) :
    0 < Metric.gelfandWidth
      (RKHS.toLpInftyCLM ℂ NatGeomDiagSpace isBoundedKernel_natGeomDiagSpace) n := by
  rw [gelfandWidth_rkhs_eq_kolmogorovWidth isBoundedKernel_natGeomDiagSpace n]
  let c : ℝ := Real.sqrt ((2 : ℝ) ^ (-(n : ℤ)) / ((n + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := by positivity
  refine lt_of_lt_of_le hc_pos ?_
  rw [Metric.le_kolmogorovWidth_iff (RKHS.isBounded_kernelTranslateSet
    isBoundedKernel_natGeomDiagSpace)]
  intro W hW
  have hWfin_dim : FiniteDimensional ℂ W :=
    Module.rank_lt_aleph0_iff.mp (hW.trans_lt Cardinal.natCast_lt_aleph0)
  have hWfin : Module.finrank ℂ W ≤ n := by
    rwa [← Module.finrank_eq_rank, Nat.cast_le] at hW
  let E := EuclideanSpace ℂ (Fin (n + 1))
  let b : OrthonormalBasis (Fin (n + 1)) ℂ E := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  have hdim : Module.finrank ℂ E = n + 1 := finrank_euclideanSpace_fin
  let k : Fin (n + 1) → NatGeomDiagSpace := fun i ↦ RKHS.kerFun NatGeomDiagSpace (i : ℕ) 1
  let T : E →L[ℂ] NatGeomDiagSpace := (b.toBasis.constr ℂ k).toContinuousLinearMap
  have hTk : ∀ j : Fin (n + 1), T (b j) = k j := fun j ↦ b.toBasis.constr_basis ℂ k j
  let T₀ := T.toLinearMap.rangeRestrict
  let A : E →ₗ[ℂ] E := T₀.adjoint ∘ₗ T₀
  have hA : A.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T₀
  let μ : Fin (n + 1) → ℝ := fun i ↦ (2 : ℝ) ^ (-((i : ℕ) : ℤ))
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    dsimp [μ]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hAb : ∀ i : Fin (n + 1), A (b i) = (μ i : ℂ) • b i := by
    intro i
    refine ext_inner_left ℂ fun v ↦ ?_
    have hinner_eq : ⟪v, A (b i)⟫_ℂ = ⟪T v, T (b i)⟫_ℂ := by
      simp only [A, T₀, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      rfl
    have hTv : T v = ∑ j : Fin (n + 1), b.repr v j • k j := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, hTk]
    rw [hinner_eq, hTv, hTk i, sum_inner]
    have hsum : ∑ j : Fin (n + 1), ⟪b.repr v j • k j, k i⟫_ℂ =
        starRingEnd ℂ (b.repr v i) * (μ i : ℂ) := by
      rw [Finset.sum_eq_single i]
      · dsimp only [k, μ]
        rw [inner_smul_left, inner_kerFun_natGeomDiagSpace, natGeomDiagKernel]
        simp only [↓reduceIte]
      · intro j _ hji
        dsimp only [k]
        rw [inner_smul_left, inner_kerFun_natGeomDiagSpace]
        simp only [natGeomDiagKernel, Fin.val_ne_of_ne hji, ↓reduceIte, mul_zero]
      · simp
    rw [hsum, inner_smul_right, mul_comm, b.repr_apply_apply, inner_conj_symm]
  have heig : hA.eigenvalues hdim = μ :=
    LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hA hdim b hμ_anti hAb
  have htail := LinearMap.IsSymmetric.sum_eigenvalues_tail_le_sum_infDist_sq hdim b T W hWfin
  dsimp only at htail
  rw [heig] at htail
  simp_rw [hTk] at htail
  have hlast_le : (2 : ℝ) ^ (-(n : ℤ)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ n ≤ (i : ℕ)), μ i := by
    have hmem : Fin.last n ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ n ≤ (i : ℕ)) := by
      simp
    have hle := Finset.single_le_sum (fun i _ ↦ show 0 ≤ μ i by positivity) hmem
    simpa [μ] using hle
  have hsum_ge : (2 : ℝ) ^ (-(n : ℤ)) ≤
      ∑ j : Fin (n + 1), Metric.infDist (k j) (W : Set NatGeomDiagSpace) ^ 2 :=
    hlast_le.trans htail
  have hex : ∃ j : Fin (n + 1), c ≤ Metric.infDist (k j) (W : Set NatGeomDiagSpace) := by
    by_contra hnot
    push Not at hnot
    have hsq_lt (j : Fin (n + 1)) :
        Metric.infDist (k j) (W : Set NatGeomDiagSpace) ^ 2 <
          (2 : ℝ) ^ (-(n : ℤ)) / ((n + 1 : ℕ) : ℝ) := by
      have hcsq : (2 : ℝ) ^ (-(n : ℤ)) / ((n + 1 : ℕ) : ℝ) = c ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      rw [hcsq]
      exact pow_lt_pow_left₀ (hnot j) Metric.infDist_nonneg two_ne_zero
    have hlt : ∑ j : Fin (n + 1), Metric.infDist (k j) (W : Set NatGeomDiagSpace) ^ 2 <
        ∑ _j : Fin (n + 1), (2 : ℝ) ^ (-(n : ℤ)) / ((n + 1 : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hsq_lt j
    have hrhs : (∑ _j : Fin (n + 1), (2 : ℝ) ^ (-(n : ℤ)) / ((n + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hN]
    linarith
  obtain ⟨j, hj⟩ := hex
  exact hj.trans (Metric.infDist_le_worstApproxError
    (Metric.bddAbove_image_infDist_of_isBounded
      (RKHS.isBounded_kernelTranslateSet isBoundedKernel_natGeomDiagSpace) W)
    ⟨(j : ℕ), rfl⟩)

/-- Instantiation of `KernelDesign.linearSamplingWidth_rkhs_le_gelfandWidth` on the
infinite-dimensional strictly positive-definite bounded RKHS `KernelDesign.NatGeomDiagSpace`. -/
theorem natGeomDiagSpace_main_bound {m n : ℕ} (hn : 1 ≤ n) (hmn : n ≤ m) :
    0 < Metric.gelfandWidth
        (RKHS.toLpInftyCLM ℂ NatGeomDiagSpace isBoundedKernel_natGeomDiagSpace) n ∧
      Metric.linearSamplingWidth
          (RKHS.toLpInftyCLM ℂ NatGeomDiagSpace isBoundedKernel_natGeomDiagSpace) m ≤
        ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) *
          Metric.gelfandWidth
            (RKHS.toLpInftyCLM ℂ NatGeomDiagSpace isBoundedKernel_natGeomDiagSpace) n :=
  ⟨gelfandWidth_natGeomDiagSpace_pos n,
    linearSamplingWidth_rkhs_le_gelfandWidth isBoundedKernel_natGeomDiagSpace hn hmn⟩

end NonVacuityWitness

end KernelDesign

end
