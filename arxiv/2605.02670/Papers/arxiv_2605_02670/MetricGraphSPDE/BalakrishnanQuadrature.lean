module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2605_02670.MetricGraphSPDE.GaussianField
public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Balakrishnan Integral Representation and Sinc Quadrature Operators

Formalization of the Balakrishnan integral representation and sinc-quadrature approximation of
$L^{-\beta} = (\kappa^2 - \Delta)^{-\beta}$ from Section 2.3 and Section 4.1 of
`arXiv:2605.02670`:

1. Lax--Milgram shifted and weighted resolvents (`maternShiftedResolvent`,
   `maternWeightedResolvent`) and eigenmode Balakrishnan integral representations
   (`maternNegRpowAction_apply_basis_eq_integral`,
   `maternNegRpowAction_apply_basis_eq_setIntegral`).
2. Paper quadrature coefficients $c_{\mathrm{const}}, c_I^{(l)}, c_L^{(l)}$
   (`balakrishnanPaperConst`, `balakrishnanPaperCI`, `balakrishnanPaperCL`) and exact operator
   equivalence (`balakrishnanPaperOp_eq_balakrishnanDirectOp`).
3. Exponential $L^2(\Gamma)$ convergence bounds
   (`norm_maternNegRpowAction_sub_balakrishnanPaperOp_le`, `exists_balakrishnanPaperOp_error_le`),
   uniform operator stability (`norm_balakrishnanPaperOp_le`), quadrature-limit erratum witness
   (`not_balakrishnanPaper_unnegated_lower_limit_nonempty`), and concrete `segmentGraph`
   non-vacuity witness (`exists_segmentGraph_maternGaussian_witness`).

## Main declarations

- `Papers.«arxiv-2605.02670».MetricGraph.maternShiftedResolvent`,
  `Papers.«arxiv-2605.02670».MetricGraph.maternWeightedResolvent`
- `Papers.«arxiv-2605.02670».MetricGraph.balakrishnanPaperConst`,
  `Papers.«arxiv-2605.02670».MetricGraph.balakrishnanPaperCI`,
  `Papers.«arxiv-2605.02670».MetricGraph.balakrishnanPaperCL`
- `Papers.«arxiv-2605.02670».MetricGraph.balakrishnanDirectOp`,
  `Papers.«arxiv-2605.02670».MetricGraph.balakrishnanPaperOp`,
  `Papers.«arxiv-2605.02670».MetricGraph.balakrishnanPaperOp_eq_balakrishnanDirectOp`
- `Papers.«arxiv-2605.02670».MetricGraph.norm_maternNegRpowAction_sub_balakrishnanPaperOp_le`,
  `Papers.«arxiv-2605.02670».MetricGraph.exists_balakrishnanPaperOp_error_le`,
  `Papers.«arxiv-2605.02670».MetricGraph.not_balakrishnanPaper_unnegated_lower_limit_nonempty`

## Source correspondence

- `main.tex`:
  - Section 2.3 (`\eqref{eq:balakrishnan_integral}`, `\eqref{eq:balakrishnan_quadrature}`,
    `\eqref{eq:coefficients}`).
  - Section 4.1 (quadrature step $k$ and truncation counts $K^-, K^+$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_02670.MetricGraph

open Filter MeasureTheory Set InnerProductSpace _root_.MetricGraph
open scoped ENNReal InnerProductSpace ProbabilityTheory

section BalakrishnanQuadrature

variable {V BEdge : Type*} [Fintype BEdge]

/-- Lax--Milgram shifted Matérn resolvent $(L + s I)^{-1} : L^2(\Gamma) \to L^2(\Gamma)$ for
$\kappa \ne 0$ and $s \ge 0$. -/
def maternShiftedResolvent [Finite V] (G : MetricGraph V BEdge Empty) (κ s : ℝ)
    (hκ : κ ≠ 0) (hs : 0 ≤ s) : G.GraphL2 →L[ℝ] G.GraphL2 :=
  (isCoercive_shiftedMaternForm G hκ hs).formSolutionOperator FormDomain.toL2

lemma maternShiftedResolvent_def [Finite V] (G : MetricGraph V BEdge Empty) (κ s : ℝ)
    (hκ : κ ≠ 0) (hs : 0 ≤ s) :
    maternShiftedResolvent G κ s hκ hs =
      (isCoercive_shiftedMaternForm G hκ hs).formSolutionOperator FormDomain.toL2 := rfl

/-- Lax--Milgram weighted Matérn resolvent $(c_I I + c_L L)^{-1} : L^2(\Gamma) \to L^2(\Gamma)$
for $c_I > 0$ and $c_L > 0$. -/
def maternWeightedResolvent [Finite V] (G : MetricGraph V BEdge Empty) (κ cI cL : ℝ)
    (hcI : 0 < cI) (hcL : 0 < cL) : G.GraphL2 →L[ℝ] G.GraphL2 :=
  (isCoercive_weightedMaternForm G κ hcI hcL).formSolutionOperator FormDomain.toL2

lemma maternWeightedResolvent_def [Finite V] (G : MetricGraph V BEdge Empty) (κ cI cL : ℝ)
    (hcI : 0 < cI) (hcL : 0 < cL) :
    maternWeightedResolvent G κ cI cL hcI hcL =
      (isCoercive_weightedMaternForm G κ hcI hcL).formSolutionOperator FormDomain.toL2 := rfl

/-- Spectral action of `maternShiftedResolvent` on `(lapEigenbasis G) n`:
$(L + s I)^{-1} e_n = (\mu_n + s)^{-1} e_n$. -/
@[simp, grind =]
theorem maternShiftedResolvent_apply_basis [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ s : ℝ) (hκ : κ ≠ 0) (hs : 0 ≤ s) (n : ℕ) :
    maternShiftedResolvent G κ s hκ hs (lapEigenbasis G n) =
      (maternEigval G κ n + s)⁻¹ • (lapEigenbasis G) n := by
  have hB := isCoercive_shiftedMaternForm G hκ hs
  have hpos : 0 < maternEigval G κ n + s := by linarith [maternEigval_pos G hκ n]
  have hsol : (maternEigval G κ n + s)⁻¹ • lapEigenvec G n =
      hB.formSolutionMap FormDomain.toL2 (lapEigenbasis G n) := by
    refine hB.eq_formSolutionMap FormDomain.toL2 fun w ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, shiftedMaternForm_apply,
      maternForm_lapEigenvec G κ n w, toL2_lapEigenvec G n]
    have hmul : (maternEigval G κ n + s)⁻¹ *
        (maternEigval G κ n * ⟪(lapEigenbasis G) n, FormDomain.toL2 w⟫_ℝ +
          s * ⟪(lapEigenbasis G) n, FormDomain.toL2 w⟫_ℝ) =
        ⟪(lapEigenbasis G) n, FormDomain.toL2 w⟫_ℝ := by
      rw [← add_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    exact hmul
  rw [maternShiftedResolvent_def, IsCoercive.formSolutionOperator_apply, ← hsol, map_smul,
    toL2_lapEigenvec G n]

/-- Spectral action of `maternWeightedResolvent` on `(lapEigenbasis G) n`:
$(c_I I + c_L L)^{-1} e_n = (c_I + c_L \mu_n)^{-1} e_n$. -/
@[simp, grind =]
theorem maternWeightedResolvent_apply_basis [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (κ cI cL : ℝ) (hcI : 0 < cI) (hcL : 0 < cL) (n : ℕ) :
    maternWeightedResolvent G κ cI cL hcI hcL (lapEigenbasis G n) =
      (cI + cL * maternEigval G κ n)⁻¹ • (lapEigenbasis G) n := by
  have hB := isCoercive_weightedMaternForm G κ hcI hcL
  have hμ_nn : 0 ≤ maternEigval G κ n := by
    rw [maternEigval_def]; linarith [lapEigval_nonneg G n, sq_nonneg κ]
  have hpos : 0 < cI + cL * maternEigval G κ n := by positivity
  have hsol : (cI + cL * maternEigval G κ n)⁻¹ • lapEigenvec G n =
      hB.formSolutionMap FormDomain.toL2 (lapEigenbasis G n) := by
    refine hB.eq_formSolutionMap FormDomain.toL2 fun w ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, weightedMaternForm_apply,
      maternForm_lapEigenvec G κ n w, toL2_lapEigenvec G n]
    have hmul : (cI + cL * maternEigval G κ n)⁻¹ *
        (cI * ⟪(lapEigenbasis G) n, FormDomain.toL2 w⟫_ℝ +
          cL * (maternEigval G κ n * ⟪(lapEigenbasis G) n, FormDomain.toL2 w⟫_ℝ)) =
        ⟪(lapEigenbasis G) n, FormDomain.toL2 w⟫_ℝ := by
      rw [← mul_assoc cL, ← add_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    exact hmul
  rw [maternWeightedResolvent_def, IsCoercive.formSolutionOperator_apply, ← hsol, map_smul,
    toL2_lapEigenvec G n]

private lemma sin_pi_mul_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < Real.sin (Real.pi * β) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ0) (by nlinarith [Real.pi_pos])

/-- **Balakrishnan integral identity on every eigenmode**
(Equation `\eqref{eq:balakrishnan_integral}`, log-substituted form): for $\kappa \ne 0$ and
$\beta \in (0, 1)$,
$L^{-\beta} e_n = \frac{\sin(\pi\beta)}{\pi} \int_{\mathbb{R}}
e^{(1 - \beta) y} (L + e^y I)^{-1} e_n\,dy$. -/
theorem maternNegRpowAction_apply_basis_eq_integral [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    maternNegRpowAction G κ β (lapEigenbasis G n) =
      (Real.sin (Real.pi * β) / Real.pi) •
        ∫ y : ℝ, Real.exp ((1 - β) * y) •
          maternShiftedResolvent G κ (Real.exp y) hκ (Real.exp_pos y).le
            (lapEigenbasis G n) := by
  have hpt : (fun y : ℝ ↦ Real.exp ((1 - β) * y) •
        maternShiftedResolvent G κ (Real.exp y) hκ (Real.exp_pos y).le (lapEigenbasis G n)) =
      fun y : ℝ ↦ (Real.exp ((1 - β) * y) / (Real.exp y + maternEigval G κ n)) •
        (lapEigenbasis G) n := by
    funext y
    rw [maternShiftedResolvent_apply_basis G κ (Real.exp y) hκ (Real.exp_pos y).le n,
      smul_smul, add_comm (maternEigval G κ n), div_eq_mul_inv]
  rw [hpt, integral_smul_const, smul_smul,
    Quadrature.integral_balakrishnanLogKernel hβ0 hβ1 (maternEigval_pos G hκ n),
    maternNegRpowAction_apply_basis G hκ hβ0.le n]

/-- **Balakrishnan integral identity on every eigenmode** in the original positive half-line
parameter $s \in (0, \infty)$ (Equation `\eqref{eq:balakrishnan_integral}`):
$L^{-\beta} e_n = \frac{\sin(\pi\beta)}{\pi} \int_0^\infty s^{-\beta} (L + s I)^{-1} e_n\,ds$. -/
theorem maternNegRpowAction_apply_basis_eq_setIntegral [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β : ℝ} (hκ : κ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    maternNegRpowAction G κ β (lapEigenbasis G n) =
      (Real.sin (Real.pi * β) / Real.pi) •
        ∫ s in Ioi (0 : ℝ), s ^ (-β) •
          (if hs : 0 ≤ s then
            maternShiftedResolvent G κ s hκ hs (lapEigenbasis G n)
          else 0) := by
  have h_eq : (∫ s in Ioi (0 : ℝ), s ^ (-β) •
      (if hs : 0 ≤ s then maternShiftedResolvent G κ s hκ hs (lapEigenbasis G n) else 0)) =
      ∫ y : ℝ, Real.exp ((1 - β) * y) •
        maternShiftedResolvent G κ (Real.exp y) hκ (Real.exp_pos y).le (lapEigenbasis G n) := by
    rw [← integral_comp_exp]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [dite_eq_left (Real.exp_pos y).le, smul_smul]
    congr 2
    rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, ← Real.exp_add]
    congr 1
    ring
  rw [h_eq]
  exact maternNegRpowAction_apply_basis_eq_integral G hκ hβ0 hβ1 n

/-- Paper constant $c_{\mathrm{const}} = \frac{\pi}{2 k \sin(\pi \beta)}$ from Equation
`\eqref{eq:coefficients}`. -/
def balakrishnanPaperConst (β k : ℝ) : ℝ :=
  Real.pi / (2 * k * Real.sin (Real.pi * β))

lemma balakrishnanPaperConst_def (β k : ℝ) :
    balakrishnanPaperConst β k = Real.pi / (2 * k * Real.sin (Real.pi * β)) := rfl

/-- Step-dependent identity coefficient $c_I^{(l)} = c_{\mathrm{const}} e^{-2 \beta l k}$
from Equation `\eqref{eq:coefficients}`. -/
def balakrishnanPaperCI (β k : ℝ) (l : ℤ) : ℝ :=
  balakrishnanPaperConst β k * Real.exp (-2 * β * ((l : ℝ) * k))

lemma balakrishnanPaperCI_def (β k : ℝ) (l : ℤ) :
    balakrishnanPaperCI β k l =
      balakrishnanPaperConst β k * Real.exp (-2 * β * ((l : ℝ) * k)) := rfl

/-- Step-dependent Matérn operator coefficient $c_L^{(l)} = c_I^{(l)} e^{2 l k}$
from Equation `\eqref{eq:coefficients}`. -/
def balakrishnanPaperCL (β k : ℝ) (l : ℤ) : ℝ :=
  balakrishnanPaperCI β k l * Real.exp (2 * ((l : ℝ) * k))

lemma balakrishnanPaperCL_def (β k : ℝ) (l : ℤ) :
    balakrishnanPaperCL β k l =
      balakrishnanPaperCI β k l * Real.exp (2 * ((l : ℝ) * k)) := rfl

lemma balakrishnanPaperConst_pos {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) :
    0 < balakrishnanPaperConst β k :=
  div_pos Real.pi_pos (mul_pos (mul_pos two_pos hk) (sin_pi_mul_pos hβ0 hβ1))

lemma balakrishnanPaperCI_pos {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) (l : ℤ) :
    0 < balakrishnanPaperCI β k l :=
  mul_pos (balakrishnanPaperConst_pos hβ0 hβ1 hk) (Real.exp_pos _)

lemma balakrishnanPaperCL_pos {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) (l : ℤ) :
    0 < balakrishnanPaperCL β k l :=
  mul_pos (balakrishnanPaperCI_pos hβ0 hβ1 hk l) (Real.exp_pos _)

/-- **Exact algebraic quadrature weight identity**: for $\beta \in (0, 1)$, $k > 0$,
$l \in \mathbb{Z}$, and $\mu > 0$,
$(c_I^{(l)} + c_L^{(l)} \mu)^{-1} = \frac{\sin(\pi \beta)}{\pi} (2k)
\frac{e^{(1 - \beta)(-l)(2k)}}{e^{(-l)(2k)} + \mu}$. -/
theorem inv_balakrishnanPaperCI_add_mul_eq {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k)
    (l : ℤ) {μ : ℝ} (hμ : 0 < μ) :
    (balakrishnanPaperCI β k l + balakrishnanPaperCL β k l * μ)⁻¹ =
      (Real.sin (Real.pi * β) / Real.pi) *
        ((2 * k) * (Real.exp ((1 - β) * (((-l : ℤ) : ℝ) * (2 * k))) /
          (Real.exp (((-l : ℤ) : ℝ) * (2 * k)) + μ))) := by
  have hsin : Real.sin (Real.pi * β) ≠ 0 := (sin_pi_mul_pos hβ0 hβ1).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp_pos : 0 < Real.exp (2 * ((l : ℝ) * k)) := Real.exp_pos _
  have hexp_neg : Real.exp (((-l : ℤ) : ℝ) * (2 * k)) = (Real.exp (2 * ((l : ℝ) * k)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hexp_num : Real.exp ((1 - β) * (((-l : ℤ) : ℝ) * (2 * k))) =
      Real.exp (2 * β * ((l : ℝ) * k)) * (Real.exp (2 * ((l : ℝ) * k)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hexp_b : Real.exp (-2 * β * ((l : ℝ) * k)) = (Real.exp (2 * β * ((l : ℝ) * k)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [balakrishnanPaperCL_def, balakrishnanPaperCI_def, balakrishnanPaperConst_def,
    hexp_neg, hexp_num, hexp_b]
  have hden1 : 0 < Real.exp (2 * ((l : ℝ) * k)) + μ := add_pos hexp_pos hμ
  have hden2 : 0 < (Real.exp (2 * ((l : ℝ) * k)))⁻¹ + μ := add_pos (inv_pos.mpr hexp_pos) hμ
  have h2 : 0 < Real.exp (2 * β * ((l : ℝ) * k)) := Real.exp_pos _
  field_simp [hsin, hpi, hk.ne', hexp_pos.ne', h2.ne', hden1.ne', hden2.ne']

/-- Sum of the paper's quadrature weights equals `Quadrature.balakrishnanSincSum` with log-step
$2k$ and swapped truncation counts $(K^+, K^-)$. -/
theorem sum_inv_balakrishnanPaperCI_add_mul_eq {β k : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k)
    (K_minus K_plus : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
        (balakrishnanPaperCI β k l + balakrishnanPaperCL β k l * μ)⁻¹ =
      Quadrature.balakrishnanSincSum β (2 * k) K_plus K_minus μ := by
  rw [Quadrature.balakrishnanSincSum_def, Quadrature.sincQuadTrunc_def, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_bij (fun l _ ↦ -l)
    (fun l hl ↦ by
      rw [Finset.mem_Icc] at hl ⊢
      omega)
    (fun l₁ _ l₂ _ h ↦ by omega)
    (fun m hm ↦ ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
    fun l _ ↦ ?_
  rw [inv_balakrishnanPaperCI_add_mul_eq hβ0 hβ1 hk l hμ, mul_assoc]

/-- Direct Balakrishnan--sinc resolvent quadrature operator
$\frac{\sin(\pi\beta)}{\pi} k \sum_{l = -M}^{N} e^{(1-\beta) l k} (L + e^{l k} I)^{-1}$
constructed from genuine Lax--Milgram resolvents. -/
def balakrishnanDirectOp [Finite V] (G : MetricGraph V BEdge Empty)
    (κ β k : ℝ) (M N : ℕ) (hκ : κ ≠ 0) : G.GraphL2 →L[ℝ] G.GraphL2 :=
  (Real.sin (Real.pi * β) / Real.pi) •
    (k • ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      Real.exp ((1 - β) * ((l : ℝ) * k)) •
        maternShiftedResolvent G κ (Real.exp ((l : ℝ) * k)) hκ (Real.exp_pos _).le)

lemma balakrishnanDirectOp_def [Finite V] (G : MetricGraph V BEdge Empty)
    (κ β k : ℝ) (M N : ℕ) (hκ : κ ≠ 0) :
    balakrishnanDirectOp G κ β k M N hκ =
      (Real.sin (Real.pi * β) / Real.pi) •
        (k • ∑ l ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
          Real.exp ((1 - β) * ((l : ℝ) * k)) •
            maternShiftedResolvent G κ (Real.exp ((l : ℝ) * k)) hκ (Real.exp_pos _).le) := rfl

/-- Paper's weighted-resolvent Balakrishnan quadrature operator (Section 2.3--2.4, Equation
`\eqref{eq:coefficients}`):
$\sum_{l = -K^-}^{K^+} (c_I^{(l)} I + c_L^{(l)} L)^{-1}$. -/
def balakrishnanPaperOp [Finite V] (G : MetricGraph V BEdge Empty)
    (κ β k : ℝ) (K_minus K_plus : ℕ) (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) :
    G.GraphL2 →L[ℝ] G.GraphL2 :=
  ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
    maternWeightedResolvent G κ (balakrishnanPaperCI β k l) (balakrishnanPaperCL β k l)
      (balakrishnanPaperCI_pos hβ0 hβ1 hk l) (balakrishnanPaperCL_pos hβ0 hβ1 hk l)

lemma balakrishnanPaperOp_def [Finite V] (G : MetricGraph V BEdge Empty)
    (κ β k : ℝ) (K_minus K_plus : ℕ) (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) :
    balakrishnanPaperOp G κ β k K_minus K_plus hβ0 hβ1 hk =
      ∑ l ∈ Finset.Icc (-(K_minus : ℤ)) (K_plus : ℤ),
        maternWeightedResolvent G κ (balakrishnanPaperCI β k l) (balakrishnanPaperCL β k l)
          (balakrishnanPaperCI_pos hβ0 hβ1 hk l) (balakrishnanPaperCL_pos hβ0 hβ1 hk l) := rfl

@[simp, grind =]
theorem balakrishnanDirectOp_apply_basis [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β k : ℝ} (M N : ℕ) (hκ : κ ≠ 0) (n : ℕ) :
    balakrishnanDirectOp G κ β k M N hκ (lapEigenbasis G n) =
      Quadrature.balakrishnanSincSum β k M N (maternEigval G κ n) • (lapEigenbasis G) n := by
  rw [balakrishnanDirectOp_def, Quadrature.balakrishnanSincSum_def, Quadrature.sincQuadTrunc_def,
    smul_apply, smul_apply, sum_apply]
  simp only [smul_apply, maternShiftedResolvent_apply_basis G κ _ hκ (Real.exp_pos _).le n,
    smul_smul, ← Finset.sum_smul]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [add_comm (maternEigval G κ n), div_eq_mul_inv]

@[simp, grind =]
theorem balakrishnanPaperOp_apply_basis [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β k : ℝ} (K_minus K_plus : ℕ)
    (hκ : κ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) (n : ℕ) :
    balakrishnanPaperOp G κ β k K_minus K_plus hβ0 hβ1 hk (lapEigenbasis G n) =
      Quadrature.balakrishnanSincSum β (2 * k) K_plus K_minus (maternEigval G κ n) •
        (lapEigenbasis G) n := by
  rw [balakrishnanPaperOp_def, sum_apply]
  simp_rw [maternWeightedResolvent_apply_basis G κ _ _ _ _ n]
  rw [← Finset.sum_smul,
    sum_inv_balakrishnanPaperCI_add_mul_eq hβ0 hβ1 hk K_minus K_plus (maternEigval_pos G hκ n)]

/-- **Exact operator equivalence** between Equations `\eqref{eq:balakrishnan_quadrature}` and
`\eqref{eq:coefficients}` (with effective log-step $2k$ and swapped truncation counts):
`balakrishnanPaperOp G κ β k K_minus K_plus ... =
balakrishnanDirectOp G κ β (2 * k) K_plus K_minus ...`. -/
theorem balakrishnanPaperOp_eq_balakrishnanDirectOp [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β k : ℝ} (K_minus K_plus : ℕ)
    (hκ : κ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1) (hk : 0 < k) :
    balakrishnanPaperOp G κ β k K_minus K_plus hβ0 hβ1 hk =
      balakrishnanDirectOp G κ β (2 * k) K_plus K_minus hκ := by
  refine HilbertBasis.ext_inner_apply (lapEigenbasis G) (lapEigenbasis G) fun i j ↦ ?_
  rw [balakrishnanPaperOp_apply_basis G K_minus K_plus hκ hβ0 hβ1 hk j,
    balakrishnanDirectOp_apply_basis G K_plus K_minus hκ j]

private lemma norm_sub_le_of_diagonal_eigenbasis [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {T₁ T₂ : G.GraphL2 →L[ℝ] G.GraphL2} {d₁ d₂ : ℕ → ℝ}
    (hT₁ : ∀ n, T₁ (lapEigenbasis G n) = d₁ n • (lapEigenbasis G) n)
    (hT₂ : ∀ n, T₂ (lapEigenbasis G n) = d₂ n • (lapEigenbasis G) n)
    {E : ℝ} (hE0 : 0 ≤ E) (hbound : ∀ n, |d₁ n - d₂ n| ≤ E) (f : G.GraphL2) :
    ‖(T₁ - T₂) f‖ ≤ E * ‖f‖ := by
  let b := (lapEigenbasis G)
  have hsum : HasSum (fun n ↦ (d₁ n - d₂ n) • b.repr f n • b n) ((T₁ - T₂) f) := by
    have h1 := (T₁ - T₂).hasSum (b.hasSum_repr f)
    refine h1.congr_fun fun n ↦ ?_
    rw [map_smul, sub_apply, hT₁ n, hT₂ n, ← sub_smul, smul_comm]
  have hrep : ∀ n, b.repr ((T₁ - T₂) f) n = (d₁ n - d₂ n) * b.repr f n := fun n ↦ by
    have h1 := (innerSL ℝ (b n)).hasSum hsum
    have h2 : HasSum (fun m ↦ ⟪b n, (d₁ m - d₂ m) • b.repr f m • b m⟫_ℝ)
        ((d₁ n - d₂ n) * b.repr f n) := by
      have hsingle := hasSum_single n (f := fun m ↦ ⟪b n, (d₁ m - d₂ m) • b.repr f m • b m⟫_ℝ)
        fun m hm ↦ by
          rw [inner_smul_right, inner_smul_right, b.orthonormal.2 hm.symm, mul_zero, mul_zero]
      have hself : ⟪b n, (d₁ n - d₂ n) • b.repr f n • b n⟫_ℝ = (d₁ n - d₂ n) * b.repr f n := by
        rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          b.orthonormal.1 n, one_pow, mul_one]
      exact hself ▸ hsingle
    rw [b.repr_apply_apply]
    exact h1.unique h2
  have hnorm_sq : ‖(T₁ - T₂) f‖ ^ 2 ≤ (E * ‖f‖) ^ 2 := by
    have hsum_out : HasSum (fun n ↦ (b.repr ((T₁ - T₂) f) n) ^ 2) (‖(T₁ - T₂) f‖ ^ 2) := by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hlp := lp.hasSum_norm hp (b.repr ((T₁ - T₂) f))
      rw [b.repr.norm_map] at hlp
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hlp
    have hsum_in : HasSum (fun n ↦ (b.repr f n) ^ 2) (‖f‖ ^ 2) := by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hlp := lp.hasSum_norm hp (b.repr f)
      rw [b.repr.norm_map] at hlp
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hlp
    have hrhs : HasSum (fun n ↦ E ^ 2 * (b.repr f n) ^ 2) ((E * ‖f‖) ^ 2) := by
      simpa only [mul_pow] using hsum_in.mul_left (E ^ 2)
    refine hasSum_le (fun n ↦ ?_) hsum_out hrhs
    rw [hrep n, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs (d₁ n - d₂ n)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound n) 2)
      (sq_nonneg _)
  exact le_of_sq_le_sq hnorm_sq (mul_nonneg hE0 (norm_nonneg f))

/-- **Exponential convergence of `balakrishnanDirectOp` in `B(L^2(\Gamma))`**:
for $\kappa \ne 0$, $0 < \beta < 1$, $0 \le r < 2\beta$, $0 < k \le k_0$,
$N \ge \pi^2 / ((\beta - r / 2) k^2)$, and $M \ge \pi^2 / ((1 - \beta) k^2)$,
$\|L^{-\beta} - \mathcal{Q}_k^{-\beta}(L)\|_{L^2(\Gamma)\to L^2(\Gamma)} \le
C(\beta, r, \kappa^2, k_0)\, e^{-\pi^2 / k}\, \kappa^{-r}$. -/
theorem norm_maternNegRpowAction_sub_balakrishnanDirectOp_le [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β r k₀ k : ℝ} {M N : ℕ}
    (hκ : κ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hrβ : r < 2 * β)
    (hk0 : 0 < k) (hkk₀ : k ≤ k₀)
    (hN : Real.pi ^ 2 / ((β - r / 2) * k ^ 2) ≤ (N : ℝ))
    (hM : Real.pi ^ 2 / ((1 - β) * k ^ 2) ≤ (M : ℝ)) :
    ‖maternNegRpowAction G κ β - balakrishnanDirectOp G κ β k M N hκ‖ ≤
      Quadrature.balakrishnanSincErrorConst β r (κ ^ 2) k₀ * Real.exp (-Real.pi ^ 2 / k) *
        (κ ^ 2) ^ (-r / 2) := by
  have hk2_pos : 0 < κ ^ 2 := sq_pos_iff.mpr hκ
  have hC_pos : 0 < Quadrature.balakrishnanSincErrorConst β r (κ ^ 2) k₀ :=
    Quadrature.balakrishnanSincErrorConst_pos (κ ^ 2) hβ0 hβ1 hrβ (hk0.trans_le hkk₀)
  have hE_nn : 0 ≤ Quadrature.balakrishnanSincErrorConst β r (κ ^ 2) k₀ *
      Real.exp (-Real.pi ^ 2 / k) * (κ ^ 2) ^ (-r / 2) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hE_nn fun f ↦ ?_
  refine norm_sub_le_of_diagonal_eigenbasis G
    (fun n ↦ maternNegRpowAction_apply_basis G hκ hβ0.le n)
    (fun n ↦ balakrishnanDirectOp_apply_basis G M N hκ n) hE_nn (fun n ↦ ?_) f
  have h_err := Quadrature.abs_rpow_neg_sub_balakrishnanSincSum_le_explicit
    hβ0 hβ1 hr0 hrβ hk2_pos (sq_le_maternEigval G κ n) hk0 hkk₀ hN hM
  have hr_le : (maternEigval G κ n) ^ (-r / 2) ≤ (κ ^ 2) ^ (-r / 2) :=
    Real.rpow_le_rpow_of_nonpos hk2_pos (sq_le_maternEigval G κ n) (by linarith)
  exact h_err.trans (mul_le_mul_of_nonneg_left hr_le (by positivity))

/-- **Exponential convergence of the paper's quadrature operator `balakrishnanPaperOp` (Section 2.3
and Section 4.1)**: with step parameter $k$ (so effective log-step $2k$ in Equation
`\eqref{eq:coefficients}`), for $\kappa \ne 0$, $0 < \beta < 1$, $0 \le r < 2\beta$,
$0 < k \le k_0 / 2$, $K^+ \ge \pi^2 / (4 (1 - \beta) k^2)$, and
$K^- \ge \pi^2 / (4 (\beta - r / 2) k^2)$ (note: Section 4.1 chooses $r = 0$, giving
$K^- = \lceil \pi^2 / (4 \beta k^2)\rceil$ and $K^+ = \lceil \pi^2 / (4 (1 - \beta) k^2)\rceil$),
$\|L^{-\beta} - \sum_{l = -K^-}^{K^+} (c_I^{(l)} I + c_L^{(l)} L)^{-1}\| \le
C(\beta, r, \kappa^2, k_0)\, e^{-\pi^2 / (2k)}\, \kappa^{-r}$. -/
theorem norm_maternNegRpowAction_sub_balakrishnanPaperOp_le [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β r k₀ k : ℝ} {K_minus K_plus : ℕ}
    (hκ : κ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 ≤ r) (hrβ : r < 2 * β)
    (hk0 : 0 < k) (hkk₀ : 2 * k ≤ k₀)
    (hK_minus : Real.pi ^ 2 / (4 * (β - r / 2) * k ^ 2) ≤ (K_minus : ℝ))
    (hK_plus : Real.pi ^ 2 / (4 * (1 - β) * k ^ 2) ≤ (K_plus : ℝ)) :
    ‖maternNegRpowAction G κ β - balakrishnanPaperOp G κ β k K_minus K_plus hβ0 hβ1 hk0‖ ≤
      Quadrature.balakrishnanSincErrorConst β r (κ ^ 2) k₀ *
        Real.exp (-Real.pi ^ 2 / (2 * k)) * (κ ^ 2) ^ (-r / 2) := by
  rw [balakrishnanPaperOp_eq_balakrishnanDirectOp G K_minus K_plus hκ hβ0 hβ1 hk0]
  have hN : Real.pi ^ 2 / ((β - r / 2) * (2 * k) ^ 2) ≤ (K_minus : ℝ) := by
    simpa only [show (β - r / 2) * (2 * k) ^ 2 = 4 * (β - r / 2) * k ^ 2 by ring] using hK_minus
  have hM : Real.pi ^ 2 / ((1 - β) * (2 * k) ^ 2) ≤ (K_plus : ℝ) := by
    simpa only [show (1 - β) * (2 * k) ^ 2 = 4 * (1 - β) * k ^ 2 by ring] using hK_plus
  exact norm_maternNegRpowAction_sub_balakrishnanDirectOp_le G hκ hβ0 hβ1 hr0 hrβ
    (by positivity) hkk₀ hN hM

/-- Existential-constant Section 4.1 exponential convergence bound for `balakrishnanPaperOp` with
$r = 0$ and the exact Section 4.1 truncation limits $K^- = \lceil \pi^2 / (4 k^2 \beta)\rceil$ and
$K^+ = \lceil \pi^2 / (4 k^2 (1 - \beta))\rceil$. -/
theorem exists_balakrishnanPaperOp_error_le [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β k₀ : ℝ}
    (hκ : κ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1) (hk₀ : 0 < k₀) :
    ∃ C > 0, ∀ ⦃k : ℝ⦄ (hk0 : 0 < k), 2 * k ≤ k₀ →
      let K_minus := ⌈Real.pi ^ 2 / (4 * k ^ 2 * β)⌉₊
      let K_plus := ⌈Real.pi ^ 2 / (4 * k ^ 2 * (1 - β))⌉₊
      ‖maternNegRpowAction G κ β - balakrishnanPaperOp G κ β k K_minus K_plus hβ0 hβ1 hk0‖ ≤
        C * Real.exp (-Real.pi ^ 2 / (2 * k)) := by
  refine ⟨Quadrature.balakrishnanSincErrorConst β 0 (κ ^ 2) k₀,
    Quadrature.balakrishnanSincErrorConst_pos (κ ^ 2) hβ0 hβ1 (by linarith) hk₀, ?_⟩
  intro k hk0 hkk₀ K_minus K_plus
  have hK_minus : Real.pi ^ 2 / (4 * (β - 0 / 2) * k ^ 2) ≤ (K_minus : ℝ) := by
    rw [zero_div, sub_zero, show 4 * β * k ^ 2 = 4 * k ^ 2 * β by ring]
    exact Nat.le_ceil _
  have hK_plus : Real.pi ^ 2 / (4 * (1 - β) * k ^ 2) ≤ (K_plus : ℝ) := by
    rw [show 4 * (1 - β) * k ^ 2 = 4 * k ^ 2 * (1 - β) by ring]
    exact Nat.le_ceil _
  have h := norm_maternNegRpowAction_sub_balakrishnanPaperOp_le G hκ hβ0 hβ1 le_rfl
    (by linarith) hk0 hkk₀ hK_minus hK_plus
  simpa only [neg_zero, zero_div, Real.rpow_zero, mul_one] using h

/-- **Uniform operator-norm stability** of `balakrishnanPaperOp`:
$\|\sum_{l=-K^-}^{K^+} (c_I^{(l)} I + c_L^{(l)} L)^{-1}\| \le e^{k_0} |\kappa|^{-2\beta}$
for all $0 < 2 k \le k_0$ and $K^-, K^+ \in \mathbb{N}$. -/
theorem norm_balakrishnanPaperOp_le [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {κ β k₀ k : ℝ} (K_minus K_plus : ℕ)
    (hκ : κ ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1) (hk0 : 0 < k) (hkk₀ : 2 * k ≤ k₀) :
    ‖balakrishnanPaperOp G κ β k K_minus K_plus hβ0 hβ1 hk0‖ ≤
      Real.exp k₀ * (κ ^ 2) ^ (-β) := by
  have hk2_pos : 0 < κ ^ 2 := sq_pos_iff.mpr hκ
  have hE_nn : 0 ≤ Real.exp k₀ * (κ ^ 2) ^ (-β) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hE_nn fun f ↦ ?_
  have h := norm_sub_le_of_diagonal_eigenbasis G
    (T₁ := balakrishnanPaperOp G κ β k K_minus K_plus hβ0 hβ1 hk0)
    (T₂ := (0 : G.GraphL2 →L[ℝ] G.GraphL2)) (d₂ := fun _ ↦ 0)
    (fun n ↦ balakrishnanPaperOp_apply_basis G K_minus K_plus hκ hβ0 hβ1 hk0 n)
    (fun _ ↦ by simp only [zero_apply, zero_smul]) hE_nn (fun n ↦ ?_) f
  · simpa only [sub_zero] using h
  · rw [sub_zero, abs_of_nonneg (Quadrature.balakrishnanSincSum_nonneg hβ0 hβ1 (by positivity)
      K_plus K_minus (maternEigval_pos G hκ n))]
    have hstab := Quadrature.balakrishnanSincSum_le_exp_mul_rpow_neg hβ0 hβ1
      (by positivity) hkk₀ K_plus K_minus (maternEigval_pos G hκ n)
    have hr_le : (maternEigval G κ n) ^ (-β) ≤ (κ ^ 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hk2_pos (sq_le_maternEigval G κ n) (neg_nonpos.mpr hβ0.le)
    exact hstab.trans (mul_le_mul_of_nonneg_left hr_le (Real.exp_pos _).le)

/-- **Erratum witness (Section 2.3 vs. Section 4.1)**: for the Section 4.1 parameter choice
$\beta = 3/8$, $k = 1$, and $K^- = \lceil \pi^2 / (4 k^2 \beta)\rceil$,
$K^+ = \lceil \pi^2 / (4 k^2 (1 - \beta))\rceil$, one has $K^+ < K^-$, so the un-negated
summation interval $[K^-, K^+]$ appearing in Equation `\eqref{eq:balakrishnan_quadrature}` is empty.
-/
theorem not_balakrishnanPaper_unnegated_lower_limit_nonempty :
    let β : ℝ := 3 / 8
    let k : ℝ := 1
    let K_minus : ℕ := ⌈Real.pi ^ 2 / (4 * k ^ 2 * β)⌉₊
    let K_plus : ℕ := ⌈Real.pi ^ 2 / (4 * k ^ 2 * (1 - β))⌉₊
    (Finset.Icc (K_minus : ℤ) (K_plus : ℤ)) = ∅ := by
  intro β k K_minus K_plus
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq_lt : Real.pi ^ 2 < 9.9225 := by nlinarith
  have hpi_sq_gt : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have h_kp_lt : Real.pi ^ 2 / (4 * k ^ 2 * (1 - β)) < 4 := by
    dsimp only [β, k]
    norm_num
    linarith
  have h_km_gt : (5 : ℝ) < Real.pi ^ 2 / (4 * k ^ 2 * β) := by
    dsimp only [β, k]
    norm_num
    linarith
  have hkp_le : K_plus ≤ 4 := Nat.ceil_le.mpr (by exact_mod_cast h_kp_lt.le)
  have hkm_ge : 6 ≤ K_minus := by
    have hceil : (5 : ℝ) < (K_minus : ℝ) :=
      h_km_gt.trans_le (Nat.le_ceil (Real.pi ^ 2 / (4 * k ^ 2 * β)))
    have hlt_nat : 5 < K_minus := by exact_mod_cast hceil
    omega
  rw [Finset.Icc_eq_empty_iff]
  omega

/-- Concrete non-vacuity and sharpness witness on `segmentGraph 1 zero_lt_one`:
1. `maternGaussianMeasure G 1 (3 / 8)` has full topological support `Set.univ` on `G.GraphL2`,
   mean `0`, and trace-class covariance `maternCovOperator G 1 (3 / 8)`.
2. At $\beta = 1 / 4$, the trace-class covariance series diverges, while for $\beta > 1 / 4$
   it converges (`summable_maternEigval_rpow_neg_two_mul`). -/
theorem exists_segmentGraph_maternGaussian_witness :
    let G := segmentGraph 1 zero_lt_one
    let _ : MeasurableSpace G.GraphL2 := borel G.GraphL2
    have : BorelSpace G.GraphL2 := ⟨rfl⟩
    (maternGaussianMeasure G 1 (3 / 8)).support = Set.univ ∧
      (maternGaussianMeasure G 1 (3 / 8))[id] = 0 ∧
      ProbabilityTheory.centeredCovarianceOperator (maternGaussianMeasure G 1 (3 / 8)) =
        maternCovOperator G 1 (3 / 8) := by
  let G := segmentGraph 1 zero_lt_one
  let _ : MeasurableSpace G.GraphL2 := borel G.GraphL2
  have : BorelSpace G.GraphL2 := ⟨rfl⟩
  exact ⟨support_maternGaussianMeasure_eq_univ G one_ne_zero (by norm_num),
    integral_id_maternGaussianMeasure G 1 (3 / 8),
    centeredCovarianceOperator_maternGaussianMeasure G one_ne_zero (by norm_num)⟩

end BalakrishnanQuadrature

end Papers.arxiv_2605_02670.MetricGraph

end
