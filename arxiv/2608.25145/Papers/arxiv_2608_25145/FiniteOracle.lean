module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Papers.arxiv_2608_25145.AnalyticFoundations
public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.Data.Matrix.Sinkhorn.Basic

import PaperLib.Analysis.Matrix.PosSemidefProjection
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Finite Weak OT Oracle, Normalized KL Mirror Step, and Projected Outer Solver

This module formalizes the finite numerical formulation and projected outer $A$–$B$ algorithm of
`arXiv:2608.25145` (*Barycentric Weak Inner-Product Gromov–Wasserstein* by Youssef Mroueh),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».finiteRowMean`, `Papers.«arxiv-2608.25145».finiteCrossMoment`,
  `Papers.«arxiv-2608.25145».finiteSecondMoment`, `Papers.«arxiv-2608.25145».finiteRidgePrimal`:
  finite row barycenters $m_i(P)$, moment matrices $M_P, S_P$, and direct ridge primal
  $J_{\mathrm{w},\varepsilon}(P)$.
- `Papers.«arxiv-2608.25145».discreteClusterWeight`,
  `Papers.«arxiv-2608.25145».discreteReconstructedKernel`,
  `Papers.«arxiv-2608.25145».discreteRowKernel`: discrete martingale kernel reconstruction.
- `Papers.«arxiv-2608.25145».finiteOracleObj`, `Papers.«arxiv-2608.25145».finiteOracleMin`,
  `Papers.«arxiv-2608.25145».finiteOracleGrad`, `Papers.«arxiv-2608.25145».genKL`,
  `Papers.«arxiv-2608.25145».mirrorNormScale`, `Papers.«arxiv-2608.25145».mirrorKernel`:
  fixed-$(A, B)$ weak OT oracle, quadratic Taylor identity, gradient, barycentric strong
  convexity, non-strict convexity witness, generalized KL, mirror step, and Sinkhorn convergence.
- `Papers.«arxiv-2608.25145».sum_norm_sq_finiteRowMean_le`,
  `Papers.«arxiv-2608.25145».finiteCrossMoment_mem_outerBallA`,
  `Papers.«arxiv-2608.25145».finiteSecondMoment_mem_outerBallB`,
  `Papers.«arxiv-2608.25145».prop_balls`: exact data-dependent outer matrix balls.
- `Papers.«arxiv-2608.25145».projBallA`, `Papers.«arxiv-2608.25145».projPSD`,
  `Papers.«arxiv-2608.25145».projBallB`, `Papers.«arxiv-2608.25145».ImplementedABState`,
  `Papers.«arxiv-2608.25145».implementedABStep`, `Papers.«arxiv-2608.25145».implementedABSolver`:
  exact Frobenius projections and implemented projected $A$–$B$ solver.

## Source correspondence

In `main.tex` and `proofs_appendix_v_4.tex` (`arXiv:2608.25145`):
- `\label{eq:finite-coupling-moments}` (2517–2525) and discrete reconstruction (2527–2546).
- `\label{eq:finite-weak-ot-oracle}`, `\label{eq:finite-oracle-gradient}`,
  `\label{eq:finite-mean-strong-convexity}`, `\label{eq:finite-mirror-step}`,
  `\label{prop:finite-inner-mirror}` (2552–2628, appendix 1124–1183).
- `\label{prop:balls}` (2646–2668, appendix 1185–1210), `\label{eq:finite-ridge-primal}`
  (2675–2680), `\label{alg:implemented-ab}` (2686–2724), and Frobenius projections (2738–2772).

-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Finite coupling moments and discrete reconstruction -/

/-- Row barycenter $m_i(P) = a_i^{-1} \sum_j P_{ij} y_j \in \mathbb{R}^{d_y}$. -/
def finiteRowMean {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) : Eucl dy :=
  (a i)⁻¹ • ∑ j : Fin p, P i j • y j

/-- Definitional formula for `finiteRowMean`. -/
lemma finiteRowMean_def {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) :
    finiteRowMean a y P = fun i ↦ (a i)⁻¹ • ∑ j : Fin p, P i j • y j := by rfl

/-- Pointwise evaluation of `finiteRowMean`. -/
@[simp, grind =]
lemma finiteRowMean_apply {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    finiteRowMean a y P i = (a i)⁻¹ • ∑ j : Fin p, P i j • y j := by rfl

private lemma finiteRowMean_coord {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (s : Fin dy) :
    finiteRowMean a y P i s = (a i)⁻¹ * ∑ j : Fin p, P i j * y j s := by
  simp [finiteRowMean_apply, Finset.sum_apply, smul_eq_mul]

/-- Finite cross-moment matrix $M_P = \sum_i a_i x_i m_i(P)^\top$. -/
def finiteCrossMoment {n p dx dy : ℕ} (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin dx) (Fin dy) ℝ :=
  ∑ i : Fin n, a i • vecOuter (x i) (finiteRowMean a y P i)

/-- Definitional formula for `finiteCrossMoment`. -/
lemma finiteCrossMoment_def {n p dx dy : ℕ} (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) :
    finiteCrossMoment x a y P = ∑ i : Fin n, a i • vecOuter (x i) (finiteRowMean a y P i) := by rfl

/-- Entrywise evaluation of `finiteCrossMoment`. -/
@[simp, grind =]
lemma finiteCrossMoment_apply {n p dx dy : ℕ} (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) (r : Fin dx) (s : Fin dy) :
    finiteCrossMoment x a y P r s = ∑ i : Fin n, a i * (x i r * finiteRowMean a y P i s) := by
  simp [finiteCrossMoment_def, Matrix.sum_apply]

/-- When $a_i \neq 0$ for all $i$, $(M_P)_{rs} = \sum_i \sum_j P_{ij} (x_i)_r (y_j)_s$. -/
theorem finiteCrossMoment_eq_sum {n p dx dy : ℕ} (x : Fin n → Eucl dx) {a : Fin n → ℝ}
    (ha : ∀ i, a i ≠ 0) (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) :
    finiteCrossMoment x a y P =
      Matrix.of fun r s ↦ ∑ i : Fin n, ∑ j : Fin p, P i j * x i r * y j s := by
  ext r s; rw [finiteCrossMoment_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finiteRowMean_coord]
  have hcancel : a i * (x i r * ((a i)⁻¹ * ∑ j : Fin p, P i j * y j s)) =
      x i r * ∑ j : Fin p, P i j * y j s := by
    have h1 : a i * (a i)⁻¹ = 1 := mul_inv_cancel₀ (ha i)
    linear_combination x i r * (∑ j : Fin p, P i j * y j s) * h1
  rw [hcancel, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite second-moment matrix $S_P = \sum_i a_i m_i(P) m_i(P)^\top$. -/
def finiteSecondMoment {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin dy) (Fin dy) ℝ :=
  ∑ i : Fin n, a i • vecOuter (finiteRowMean a y P i) (finiteRowMean a y P i)

/-- Definitional formula for `finiteSecondMoment`. -/
lemma finiteSecondMoment_def {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) :
    finiteSecondMoment a y P =
      ∑ i : Fin n, a i • vecOuter (finiteRowMean a y P i) (finiteRowMean a y P i) := by rfl

/-- Entrywise evaluation of `finiteSecondMoment`. -/
@[simp, grind =]
lemma finiteSecondMoment_apply {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) (r s : Fin dy) :
    finiteSecondMoment a y P r s =
      ∑ i : Fin n, a i * (finiteRowMean a y P i r * finiteRowMean a y P i s) := by
  simp [finiteSecondMoment_def, Matrix.sum_apply]

/-- Symmetry (`IsHermitian`) of `finiteSecondMoment`. -/
theorem isHermitian_finiteSecondMoment {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) : (finiteSecondMoment a y P).IsHermitian := by
  ext r s; simp [Matrix.conjTranspose_apply, mul_comm]

/-- Positive semidefiniteness of `finiteSecondMoment` when `∀ i, 0 ≤ a i`. -/
theorem posSemidef_finiteSecondMoment {n p dy : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) :
    (finiteSecondMoment a y P).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_finiteSecondMoment a y P, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, finiteSecondMoment_apply]
  have hrew : (∑ r : Fin dy, v r * ∑ s : Fin dy,
      (∑ i : Fin n, a i * (finiteRowMean a y P i r * finiteRowMean a y P i s)) * v s) =
      ∑ i : Fin n, a i * (∑ r : Fin dy, v r * finiteRowMean a y P i r) ^ 2 := by
    calc (∑ r : Fin dy, v r * ∑ s : Fin dy,
          (∑ i : Fin n, a i * (finiteRowMean a y P i r * finiteRowMean a y P i s)) * v s)
        = ∑ r : Fin dy, ∑ i : Fin n, ∑ s : Fin dy,
            a i * (v r * finiteRowMean a y P i r) * (v s * finiteRowMean a y P i s) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans Finset.sum_comm
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin n, a i * (∑ r : Fin dy, v r * finiteRowMean a y P i r) ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (sq_nonneg _)

/-- Trace of `finiteSecondMoment` equals $\sum_i a_i \lVert m_i(P) \rVert^2$. -/
theorem trace_finiteSecondMoment {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) :
    (finiteSecondMoment a y P).trace = ∑ i : Fin n, a i * ‖finiteRowMean a y P i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, finiteSecondMoment_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, eucl_norm_sq_eq_sum]
  exact congrArg (a i * ·) (Finset.sum_congr rfl fun _ _ ↦ (sq _).symm)

/-- Raw second moment of `finiteProbMeasure x a` equals $\sum_i a_i \lVert x_i \rVert^2$. -/
theorem finiteSecondMomentScalar {n d : ℕ} (x : Fin n → Eucl d) {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    secondMoment (finiteProbMeasure x a) = ∑ i : Fin n, a i * ‖x i‖ ^ 2 := by
  rw [secondMoment_def, integral_finiteProbMeasure x ha]; simp [smul_eq_mul]

/-- Direct finite ridge primal objective $J_{\mathrm{w},\varepsilon}(P)$. -/
def finiteRidgePrimal {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ k : Fin n,
    a i * a k * (⟪x i, x k⟫ - ⟪finiteRowMean a y P i, finiteRowMean a y P k⟫) ^ 2) +
  ε * ∑ i : Fin n, a i * ‖finiteRowMean a y P i‖ ^ 2

/-- Definitional formula for `finiteRidgePrimal`. -/
lemma finiteRidgePrimal_def {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) :
    finiteRidgePrimal ε x a y P =
      (∑ i : Fin n, ∑ k : Fin n,
        a i * a k * (⟪x i, x k⟫ - ⟪finiteRowMean a y P i, finiteRowMean a y P k⟫) ^ 2) +
      ε * ∑ i : Fin n, a i * ‖finiteRowMean a y P i‖ ^ 2 := by rfl

/-- Cluster weight $\alpha_\ell = \sum_{i : m_i(P) = z_\ell} a_i$ for discrete reconstruction. -/
def discreteClusterWeight {n p L dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) (z : Fin L → Eucl dy) (l : Fin L) : ℝ :=
  have := Classical.decEq (Eucl dy)
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ finiteRowMean a y P i = z l), a i

/-- Definitional formula for `discreteClusterWeight`. -/
lemma discreteClusterWeight_def {n p L dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) (z : Fin L → Eucl dy) (l : Fin L) :
    discreteClusterWeight a y P z l =
      let _ := Classical.decEq (Eucl dy)
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ finiteRowMean a y P i = z l), a i := by rfl

/-- Reconstructed discrete transition matrix
$K_{\ell j} = \alpha_\ell^{-1} \sum_{i : m_i(P) = z_\ell} P_{ij}$. -/
def discreteReconstructedKernel {n p L dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) (z : Fin L → Eucl dy) : Matrix (Fin L) (Fin p) ℝ :=
  have := Classical.decEq (Eucl dy)
  Matrix.of fun l j ↦ (discreteClusterWeight a y P z l)⁻¹ *
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ finiteRowMean a y P i = z l), P i j

/-- Entrywise evaluation of `discreteReconstructedKernel`. -/
@[simp, grind =]
lemma discreteReconstructedKernel_apply {n p L dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) (z : Fin L → Eucl dy) (l : Fin L) (j : Fin p) :
    discreteReconstructedKernel a y P z l j =
      let _ := Classical.decEq (Eucl dy)
      (discreteClusterWeight a y P z l)⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ finiteRowMean a y P i = z l), P i j := by rfl

/-- Distinct-row transition kernel $K_{ij} = P_{ij} / a_i$ when row barycenters are distinct. -/
def discreteRowKernel {n p : ℕ} (P : Matrix (Fin n) (Fin p) ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ P i j / a i

/-- Entrywise evaluation of `discreteRowKernel`. -/
@[simp, grind =]
lemma discreteRowKernel_apply {n p : ℕ} (P : Matrix (Fin n) (Fin p) ℝ) (a : Fin n → ℝ)
    (i : Fin n) (j : Fin p) :
    discreteRowKernel P a i j = P i j / a i := by rfl

/-- Discrete reconstruction identities for grouped barycenter clusters: nonnegativity, row
stochasticity, target marginal preservation, and martingale barycenter property. -/
theorem discreteReconstructedKernel_identities {n p L dy : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha : ∀ i, 0 < a i) (y : Fin p → Eucl dy) {P : Matrix (Fin n) (Fin p) ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) {z : Fin L → Eucl dy} (hz_inj : Function.Injective z)
    (hz_cov : ∀ i : Fin n, ∃ l : Fin L, finiteRowMean a y P i = z l) :
    (∀ l j, 0 ≤ discreteReconstructedKernel a y P z l j) ∧
    (∀ l, 0 < discreteClusterWeight a y P z l →
      ∑ j : Fin p, discreteReconstructedKernel a y P z l j = 1) ∧
    (∀ j : Fin p,
      ∑ l : Fin L, discreteClusterWeight a y P z l * discreteReconstructedKernel a y P z l j =
        b j) ∧
    (∀ l, 0 < discreteClusterWeight a y P z l →
      ∑ j : Fin p, discreteReconstructedKernel a y P z l j • y j = z l) := by
  let _ := Classical.decEq (Eucl dy)
  obtain ⟨hP_nn, hP_marg⟩ := Matrix.mem_transportPolytope.mp hP
  obtain ⟨hP_row, hP_col⟩ := (Matrix.hasMarginals_def P a b).mp hP_marg
  let S : Fin L → Finset (Fin n) := fun l ↦
    Finset.univ.filter (fun i : Fin n ↦ finiteRowMean a y P i = z l)
  have hα_eq : ∀ l, discreteClusterWeight a y P z l = ∑ i ∈ S l, a i := fun l ↦ by
    rw [discreteClusterWeight_def]
  have hK_eq : ∀ l j, discreteReconstructedKernel a y P z l j =
      (discreteClusterWeight a y P z l)⁻¹ * ∑ i ∈ S l, P i j := fun l j ↦ by
    rw [discreteReconstructedKernel_apply]
  refine ⟨fun l j ↦ ?_, fun l hl ↦ ?_, fun j ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hK_eq, hα_eq]
    exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ (ha i).le))
      (Finset.sum_nonneg fun i _ ↦ hP_nn i j)
  · simp_rw [hK_eq, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hsum : (∑ i ∈ S l, ∑ j : Fin p, P i j) = discreteClusterWeight a y P z l := by
      rw [hα_eq]; exact Finset.sum_congr rfl fun i _ ↦ hP_row i
    rw [hsum, inv_mul_cancel₀ hl.ne']
  · have hterm : ∀ l : Fin L,
        discreteClusterWeight a y P z l * discreteReconstructedKernel a y P z l j =
          ∑ i ∈ S l, P i j := fun l ↦ by
      rw [hK_eq]
      by_cases h0 : S l = ∅
      · simp [h0]
      · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        have hpos : 0 < discreteClusterWeight a y P z l := by
          rw [hα_eq]
          exact lt_of_lt_of_le (ha i₀) (Finset.single_le_sum (fun i _ ↦ (ha i).le) hi₀)
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    simp_rw [hterm]; choose idx hidx using hz_cov
    have hS_idx : ∀ l, S l = Finset.univ.filter (fun i : Fin n ↦ idx i = l) := fun l ↦ by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ hz_inj ((hidx i).symm.trans h), fun h ↦ h ▸ hidx i⟩
    simp_rw [hS_idx]; rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), hP_col j]
  · simp_rw [hK_eq, mul_smul, Finset.sum_smul, ← Finset.smul_sum]; rw [Finset.sum_comm]
    have hrow : ∀ i ∈ S l, ∑ j : Fin p, P i j • y j = a i • z l := fun i hi ↦ by
      rw [← (Finset.mem_filter.mp hi).2, finiteRowMean_apply, smul_smul,
        mul_inv_cancel₀ (ha i).ne', one_smul]
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_smul, ← hα_eq l, smul_smul,
      inv_mul_cancel₀ hl.ne', one_smul]

/-- Distinct-row specialization of discrete reconstruction ($K_{ij} = P_{ij} / a_i$). -/
theorem discreteRowKernel_identities {n p dy : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha : ∀ i, 0 < a i) (y : Fin p → Eucl dy) {P : Matrix (Fin n) (Fin p) ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    (∀ i j, 0 ≤ discreteRowKernel P a i j) ∧
    (∀ i : Fin n, ∑ j : Fin p, discreteRowKernel P a i j = 1) ∧
    (∀ j : Fin p, ∑ i : Fin n, a i * discreteRowKernel P a i j = b j) ∧
    (∀ i : Fin n, ∑ j : Fin p, discreteRowKernel P a i j • y j = finiteRowMean a y P i) := by
  obtain ⟨hP_nn, hP_marg⟩ := Matrix.mem_transportPolytope.mp hP
  obtain ⟨hP_row, hP_col⟩ := (Matrix.hasMarginals_def P a b).mp hP_marg
  refine ⟨fun i j ↦ div_nonneg (hP_nn i j) (ha i).le, fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · simp_rw [discreteRowKernel_apply, ← Finset.sum_div, hP_row i, div_self (ha i).ne']
  · simp_rw [discreteRowKernel_apply, mul_div_cancel₀ _ (ha _).ne', hP_col j]
  · simp_rw [discreteRowKernel_apply, div_eq_inv_mul, mul_smul, ← Finset.smul_sum,
      finiteRowMean_apply]

/-! ### 2. Finite weak OT oracle and normalized KL mirror step -/

/-- Fixed-$(A, B)$ finite weak OT oracle objective
$f_{A,B}(P) = \sum_i a_i c_{A,B}^\varepsilon(x_i, m_i(P))$. -/
def finiteOracleObj {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, a i * ridgeCost ε A B (x i) (finiteRowMean a y P i)

/-- Definitional formula for `finiteOracleObj`. -/
lemma finiteOracleObj_def {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) :
    finiteOracleObj ε A B x a y P =
      ∑ i : Fin n, a i * ridgeCost ε A B (x i) (finiteRowMean a y P i) := by rfl

/-- Explicit quadratic-linear expansion of `finiteOracleObj` in terms of `ridgeMatrix B ε`. -/
theorem finiteOracleObj_eq_sum {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) :
    finiteOracleObj ε A B x a y P =
      ∑ i : Fin n, a i * (⟪finiteRowMean a y P i,
          (ridgeMatrix B ε).toEuclideanLin (finiteRowMean a y P i)⟫ -
        4 * ⟪finiteRowMean a y P i, Aᵀ.toEuclideanLin (x i)⟫) := by
  simp [finiteOracleObj_def, ridgeCost_def]

/-- Minimum oracle value $\mathsf{W}_{A,B}^\varepsilon(\mu, \nu) =
\inf_{P \in \Pi(a,b)} f_{A,B}(P)$. -/
def finiteOracleMin {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ) : ℝ :=
  sInf (finiteOracleObj ε A B x a y '' Matrix.transportPolytope a b)

/-- Definitional formula for `finiteOracleMin`. -/
lemma finiteOracleMin_def {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ) :
    finiteOracleMin ε A B x a y b =
      sInf (finiteOracleObj ε A B x a y '' Matrix.transportPolytope a b) := by rfl

/-- Frobenius gradient $\nabla f_{A,B}(P)$ with $(i, j)$-entry
$\langle 2 C_{B,\varepsilon} m_i(P) - 4 A^\top x_i, y_j \rangle$. -/
def finiteOracleGrad {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    ⟪(2 : ℝ) • (ridgeMatrix B ε).toEuclideanLin (finiteRowMean a y P i) -
      (4 : ℝ) • Aᵀ.toEuclideanLin (x i), y j⟫

/-- Entrywise evaluation of `finiteOracleGrad`. -/
@[simp, grind =]
lemma finiteOracleGrad_apply {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (P : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    finiteOracleGrad ε A B x a y P i j =
      ⟪(2 : ℝ) • (ridgeMatrix B ε).toEuclideanLin (finiteRowMean a y P i) -
        (4 : ℝ) • Aᵀ.toEuclideanLin (x i), y j⟫ := by rfl

/-- Symmetry (`IsHermitian`) of `ridgeMatrix B ε` when `B` is symmetric. -/
theorem isHermitian_ridgeMatrix {dy : ℕ} {B : Matrix (Fin dy) (Fin dy) ℝ}
    (hB : B.IsHermitian) (ε : ℝ) : (ridgeMatrix B ε).IsHermitian := by
  ext r s
  have hBs : B s r = B r s := congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M r s) hB
  simp [ridgeMatrix_def, Matrix.conjTranspose_apply, Matrix.one_apply, hBs, eq_comm]

private lemma inner_toEuclideanLin_symm {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.IsHermitian) (u v : Eucl d) :
    ⟪u, C.toEuclideanLin v⟫ = ⟪C.toEuclideanLin u, v⟫ := by
  simp only [eucl_inner_eq_sum, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hCs : C s r = C r s := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M r s) hC
  rw [hCs]; ring

private lemma inner_ridgeMatrix_eq {dy : ℕ} (B : Matrix (Fin dy) (Fin dy) ℝ) (ε : ℝ)
    (v : Eucl dy) :
    ⟪v, (ridgeMatrix B ε).toEuclideanLin v⟫ =
      2 * ⟪v, B.toEuclideanLin v⟫ + ε * ‖v‖ ^ 2 := by
  have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin v = v := by simp
  rw [ridgeMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

private lemma inner_posSemidef_nonneg {dy : ℕ} {B : Matrix (Fin dy) (Fin dy) ℝ}
    (hB : B.PosSemidef) (v : Eucl dy) : 0 ≤ ⟪v, B.toEuclideanLin v⟫ := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (fun r ↦ v r)
  have heq : ⟪v, B.toEuclideanLin v⟫ = (fun r ↦ v r) ⬝ᵥ B *ᵥ (fun r ↦ v r) := by
    simp [eucl_inner_eq_sum, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simpa [star_trivial, heq] using h

/-- Spectral lower bound $\varepsilon \le \lambda_{\min}(C_{B,\varepsilon})$ for $B \succeq 0$
in positive dimension $d_y \ge 1$. -/
theorem le_minEigenvalue_ridgeMatrix {dy : ℕ} [NeZero dy] {B : Matrix (Fin dy) (Fin dy) ℝ}
    (hB : B.PosSemidef) (ε : ℝ) :
    ε ≤ minEigenvalue (ridgeMatrix B ε) := by
  let _ : Nonempty (Fin dy) := Fin.pos_iff_nonempty.mp (NeZero.pos dy)
  have hC : (ridgeMatrix B ε).IsHermitian := isHermitian_ridgeMatrix hB.isHermitian ε
  rw [minEigenvalue_def, hC.spectrum_real_eq_range_eigenvalues]
  refine le_csInf (Set.range_nonempty hC.eigenvalues) ?_
  rintro _ ⟨k, rfl⟩; let q := hC.eigenvectorBasis k
  have hCq : (ridgeMatrix B ε).toEuclideanLin q = hC.eigenvalues k • q := by
    simp [q, Matrix.toLpLin_apply, hC.mulVec_eigenvectorBasis, WithLp.toLp_smul]
  have hnorm : ‖q‖ ^ 2 = 1 := by simp [q]
  have h1 : ⟪q, (ridgeMatrix B ε).toEuclideanLin q⟫ = hC.eigenvalues k := by
    rw [hCq, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, mul_one]
  have h2 := inner_ridgeMatrix_eq B ε q; rw [h1, hnorm, mul_one] at h2
  linarith [inner_posSemidef_nonneg hB q]

/-- Exact quadratic Taylor identity for `finiteOracleObj` when `B` is symmetric and
`∀ i, a i ≠ 0`. -/
theorem finiteOracleObj_sub_sub_inner_grad {n p dx dy : ℕ} (ε : ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.IsHermitian)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (y : Fin p → Eucl dy)
    (P Q : Matrix (Fin n) (Fin p) ℝ) :
    finiteOracleObj ε A B x a y Q - finiteOracleObj ε A B x a y P -
      ⟪finiteOracleGrad ε A B x a y P, Q - P⟫ =
      ∑ i : Fin n, a i * ⟪finiteRowMean a y Q i - finiteRowMean a y P i,
        (ridgeMatrix B ε).toEuclideanLin (finiteRowMean a y Q i - finiteRowMean a y P i)⟫ := by
  have hC : (ridgeMatrix B ε).IsHermitian := isHermitian_ridgeMatrix hB ε
  have hdiff : ∀ i : Fin n, finiteRowMean a y Q i - finiteRowMean a y P i =
      (a i)⁻¹ • ∑ j : Fin p, (Q i j - P i j) • y j := fun i ↦ by
    simp only [finiteRowMean_apply, ← smul_sub, ← Finset.sum_sub_distrib, sub_smul]
  have hgrad_inner : ⟪finiteOracleGrad ε A B x a y P, Q - P⟫ =
      ∑ i : Fin n, a i * ⟪(2 : ℝ) • (ridgeMatrix B ε).toEuclideanLin (finiteRowMean a y P i) -
        (4 : ℝ) • Aᵀ.toEuclideanLin (x i), finiteRowMean a y Q i - finiteRowMean a y P i⟫ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdiff i, real_inner_smul_right, inner_sum, ← mul_assoc, mul_inv_cancel₀ (ha i), one_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [finiteOracleGrad_apply, Matrix.sub_apply, real_inner_smul_right, mul_comm]
  rw [hgrad_inner, finiteOracleObj_eq_sum, finiteOracleObj_eq_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set mP := finiteRowMean a y P i; set d := finiteRowMean a y Q i - mP
  have hmQ : finiteRowMean a y Q i = mP + d := by simp [d]
  have hexp1 : ⟪mP + d, (ridgeMatrix B ε).toEuclideanLin (mP + d)⟫ =
      ⟪mP, (ridgeMatrix B ε).toEuclideanLin mP⟫ +
        2 * ⟪(ridgeMatrix B ε).toEuclideanLin mP, d⟫ +
        ⟪d, (ridgeMatrix B ε).toEuclideanLin d⟫ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_toEuclideanLin_symm hC mP d, real_inner_comm d ((ridgeMatrix B ε).toEuclideanLin mP)]
    ring
  have hexp2 : ⟪mP + d, Aᵀ.toEuclideanLin (x i)⟫ =
      ⟪mP, Aᵀ.toEuclideanLin (x i)⟫ + ⟪Aᵀ.toEuclideanLin (x i), d⟫ := by
    rw [inner_add_left, real_inner_comm d]
  have hexp3 : ⟪(2 : ℝ) • (ridgeMatrix B ε).toEuclideanLin mP -
      (4 : ℝ) • Aᵀ.toEuclideanLin (x i), d⟫ =
      2 * ⟪(ridgeMatrix B ε).toEuclideanLin mP, d⟫ - 4 * ⟪Aᵀ.toEuclideanLin (x i), d⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  rw [hmQ, hexp1, hexp2, hexp3]; ring

private lemma norm_finiteRowMean_sub_le {n p dy : ℕ} (a : Fin n → ℝ) (y : Fin p → Eucl dy)
    (P Q : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    ‖finiteRowMean a y Q i - finiteRowMean a y P i‖ ≤
      (|a i|⁻¹ * ∑ j : Fin p, ‖y j‖) * ‖Q - P‖ := by
  have hdiff : finiteRowMean a y Q i - finiteRowMean a y P i =
      (a i)⁻¹ • ∑ j : Fin p, (Q i j - P i j) • y j := by
    simp only [finiteRowMean_apply, ← smul_sub, ← Finset.sum_sub_distrib, sub_smul]
  have hentry : ∀ j : Fin p, |Q i j - P i j| ≤ ‖Q - P‖ := fun j ↦ by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (Q - P))]
    refine Real.sqrt_le_sqrt ?_; rw [frobenius_norm_sq_eq_sum_sq]
    have h1 : ((Q - P) i j) ^ 2 ≤ ∑ k : Fin p, ((Q - P) i k) ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ((Q - P) i k) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖finiteRowMean a y Q i - finiteRowMean a y P i‖
      = |a i|⁻¹ * ‖∑ j : Fin p, (Q i j - P i j) • y j‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |a i|⁻¹ * ∑ j : Fin p, ‖Q - P‖ * ‖y j‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_)) (inv_nonneg.mpr (abs_nonneg _))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hentry j) (norm_nonneg _)
    _ = (|a i|⁻¹ * ∑ j : Fin p, ‖y j‖) * ‖Q - P‖ := by rw [← Finset.mul_sum]; ring

/-- Exact Fréchet gradient of `finiteOracleObj` in the Frobenius inner product. -/
theorem hasGradientAt_finiteOracleObj {n p dx dy : ℕ} (ε : ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.IsHermitian)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) :
    HasGradientAt (finiteOracleObj ε A B x a y) (finiteOracleGrad ε A B x a y P) P := by
  rw [hasGradientAt_iff_tendsto]
  let Cmat := Matrix.toEuclideanCLM (𝕜 := ℝ) (ridgeMatrix B ε)
  let K : ℝ := ∑ i : Fin n, |a i| * ‖Cmat‖ * (|a i|⁻¹ * ∑ j : Fin p, ‖y j‖) ^ 2
  have hbound : ∀ Q : Matrix (Fin n) (Fin p) ℝ,
      ‖Q - P‖⁻¹ * ‖finiteOracleObj ε A B x a y Q - finiteOracleObj ε A B x a y P -
        ⟪finiteOracleGrad ε A B x a y P, Q - P⟫‖ ≤ K * ‖Q - P‖ := fun Q ↦ by
    by_cases hQP : Q = P
    · subst hQP; simp
    · have hpos : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hQP)
      rw [finiteOracleObj_sub_sub_inner_grad ε A hB x ha y P Q, Real.norm_eq_abs]
      have hsum_le : |∑ i : Fin n, a i * ⟪finiteRowMean a y Q i - finiteRowMean a y P i,
          (ridgeMatrix B ε).toEuclideanLin (finiteRowMean a y Q i - finiteRowMean a y P i)⟫| ≤
          K * ‖Q - P‖ ^ 2 := by
        calc |∑ i : Fin n, a i * ⟪finiteRowMean a y Q i - finiteRowMean a y P i,
              (ridgeMatrix B ε).toEuclideanLin (finiteRowMean a y Q i - finiteRowMean a y P i)⟫|
            ≤ ∑ i : Fin n, |a i| * ‖Cmat‖ *
                ((|a i|⁻¹ * ∑ j : Fin p, ‖y j‖) * ‖Q - P‖) ^ 2 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              set d := finiteRowMean a y Q i - finiteRowMean a y P i; rw [abs_mul]
              have hd_in : |⟪d, (ridgeMatrix B ε).toEuclideanLin d⟫| ≤ ‖Cmat‖ * ‖d‖ ^ 2 := by
                rw [← toEuclideanCLM_apply_eq_toEuclideanLin]
                exact (abs_real_inner_le_norm d (Cmat d)).trans
                  ((mul_le_mul_of_nonneg_left (Cmat.le_opNorm d) (norm_nonneg d)).trans_eq
                    (by ring))
              have hd_nm : ‖d‖ ^ 2 ≤ ((|a i|⁻¹ * ∑ j : Fin p, ‖y j‖) * ‖Q - P‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg d) (norm_finiteRowMean_sub_le a y P Q i) 2
              exact (mul_le_mul_of_nonneg_left (hd_in.trans
                (mul_le_mul_of_nonneg_left hd_nm (norm_nonneg Cmat))) (abs_nonneg _)).trans_eq
                (by ring)
          _ = K * ‖Q - P‖ ^ 2 := by
              simp only [K, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)).trans_eq ?_
      have h1 : ‖Q - P‖⁻¹ * ‖Q - P‖ = 1 := inv_mul_cancel₀ hpos.ne'
      linear_combination K * ‖Q - P‖ * h1
  have hcont : Continuous fun Q : Matrix (Fin n) (Fin p) ℝ ↦ K * ‖Q - P‖ :=
    ((continuous_id.sub (continuous_const (y := P))).norm).const_mul K
  have htend : Tendsto (fun Q : Matrix (Fin n) (Fin p) ℝ ↦ K * ‖Q - P‖) (𝓝 P) (𝓝 0) := by
    simpa using hcont.tendsto P
  exact squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    hbound htend

/-- Continuity of `finiteOracleObj` on the space of plans. -/
theorem continuous_finiteOracleObj {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) : Continuous (finiteOracleObj ε A B x a y) := by
  have hcoord : ∀ (i : Fin n) (s : Fin dy),
      Continuous (fun P : Matrix (Fin n) (Fin p) ℝ ↦ finiteRowMean a y P i s) := fun i s ↦ by
    simp only [finiteRowMean_coord]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
    have hentry : Continuous fun P : Matrix (Fin n) (Fin p) ℝ ↦ P i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact hentry.mul continuous_const
  have hmean : ∀ i : Fin n,
      Continuous (fun P : Matrix (Fin n) (Fin p) ℝ ↦ finiteRowMean a y P i) := fun i ↦
    (PiLp.continuous_toLp 2 fun _ : Fin dy ↦ ℝ).comp (continuous_pi fun s ↦ hcoord i s)
  rw [funext (finiteOracleObj_eq_sum ε A B x a y)]
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul (Continuous.sub ?_ ?_)
  · exact (hmean i).inner
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (ridgeMatrix B ε)).continuous.comp (hmean i))
  · exact continuous_const.mul ((hmean i).inner continuous_const)

private lemma transportPolytope_eq_setOf {n p : ℕ} (a : Fin n → ℝ) (b : Fin p → ℝ) :
    Matrix.transportPolytope a b =
      { P : Matrix (Fin n) (Fin p) ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b } := by
  ext P; exact Matrix.mem_transportPolytope

/-- Attainment of `finiteOracleMin` on the compact `Matrix.transportPolytope a b`. -/
theorem exists_isMinOn_finiteOracleObj {n p dx dy : ℕ} (ε : ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy) :
    ∃ P ∈ Matrix.transportPolytope a b,
      IsMinOn (finiteOracleObj ε A B x a y) (Matrix.transportPolytope a b) P ∧
        finiteOracleObj ε A B x a y P = finiteOracleMin ε A B x a y b := by
  have hcomp : IsCompact (Matrix.transportPolytope a b) :=
    transportPolytope_eq_setOf a b ▸ Matrix.isCompact_setOf_nonneg_hasMarginals a b
  have hprod : Matrix.of (fun i j ↦ a i * b j) ∈ Matrix.transportPolytope a b := by
    rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
    exact ⟨fun i j ↦ mul_nonneg (ha.nonneg i) (hb.nonneg j),
      fun i ↦ by simp [← Finset.mul_sum, hb.sum_eq_one],
      fun j ↦ by simp [← Finset.sum_mul, ha.sum_eq_one]⟩
  obtain ⟨P, hP_mem, hP_min⟩ := hcomp.exists_isMinOn ⟨_, hprod⟩
    (continuous_finiteOracleObj ε A B x a y).continuousOn
  refine ⟨P, hP_mem, hP_min, le_antisymm (le_csInf ⟨_, P, hP_mem, rfl⟩ ?_) ?_⟩
  · rintro _ ⟨Q, hQ, rfl⟩; exact isMinOn_iff.mp hP_min Q hQ
  · exact csInf_le ⟨finiteOracleObj ε A B x a y P,
      by rintro _ ⟨Q, hQ, rfl⟩; exact isMinOn_iff.mp hP_min Q hQ⟩ ⟨P, hP_mem, rfl⟩

/-- Convexity of `finiteOracleObj` on `Set.univ` and `Matrix.transportPolytope a b`. -/
theorem convexOn_finiteOracleObj {n p dx dy : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (y : Fin p → Eucl dy)
    (b : Fin p → ℝ) :
    ConvexOn ℝ Set.univ (finiteOracleObj ε A B x a y) ∧
      ConvexOn ℝ (Matrix.transportPolytope a b) (finiteOracleObj ε A B x a y) := by
  have hge : ∀ P Q : Matrix (Fin n) (Fin p) ℝ,
      finiteOracleObj ε A B x a y P + ⟪finiteOracleGrad ε A B x a y P, Q - P⟫ ≤
        finiteOracleObj ε A B x a y Q := fun P Q ↦ by
    have hsub := finiteOracleObj_sub_sub_inner_grad ε A hB.isHermitian x (fun i ↦ (ha i).ne') y P Q
    have hnn : 0 ≤ ∑ i : Fin n, a i * ⟪finiteRowMean a y Q i - finiteRowMean a y P i,
        (ridgeMatrix B ε).toEuclideanLin (finiteRowMean a y Q i - finiteRowMean a y P i)⟫ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le (by
        rw [inner_ridgeMatrix_eq]
        exact add_nonneg (mul_nonneg zero_le_two (inner_posSemidef_nonneg hB _))
          (mul_nonneg hε (sq_nonneg _)))
    linarith
  have huniv : ConvexOn ℝ Set.univ (finiteOracleObj ε A B x a y) := by
    refine ⟨convex_univ, fun P _ Q _ u v hu hv huv ↦ ?_⟩
    let R : Matrix (Fin n) (Fin p) ℝ := u • P + v • Q
    have hlin : u * ⟪finiteOracleGrad ε A B x a y R, P - R⟫ +
        v * ⟪finiteOracleGrad ε A B x a y R, Q - R⟫ = 0 := by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination -(finiteOracleGrad ε A B x a y R i j) * (u * P i j + v * Q i j) * huv
    have hsum_R : u * finiteOracleObj ε A B x a y R + v * finiteOracleObj ε A B x a y R =
        finiteOracleObj ε A B x a y R := by linear_combination finiteOracleObj ε A B x a y R * huv
    change finiteOracleObj ε A B x a y R ≤
      u * finiteOracleObj ε A B x a y P + v * finiteOracleObj ε A B x a y Q
    linarith [mul_le_mul_of_nonneg_left (hge R P) hu, mul_le_mul_of_nonneg_left (hge R Q) hv]
  exact ⟨huniv, huniv.subset (Set.subset_univ _)
    (transportPolytope_eq_setOf a b ▸ Matrix.convex_setOf_nonneg_hasMarginals a b)⟩

/-- Barycentric strong convexity inequality in positive dimension $d_y \ge 1$. -/
theorem finiteOracleObj_barycentric_strong_convexity {n p dx dy : ℕ} [NeZero dy] (ε : ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (y : Fin p → Eucl dy)
    (P Q : Matrix (Fin n) (Fin p) ℝ) :
    finiteOracleObj ε A B x a y P + ⟪finiteOracleGrad ε A B x a y P, Q - P⟫ +
      minEigenvalue (ridgeMatrix B ε) *
        ∑ i : Fin n, a i * ‖finiteRowMean a y Q i - finiteRowMean a y P i‖ ^ 2 ≤
      finiteOracleObj ε A B x a y Q := by
  have hC : (ridgeMatrix B ε).IsHermitian := isHermitian_ridgeMatrix hB.isHermitian ε
  have hsub := finiteOracleObj_sub_sub_inner_grad ε A hB.isHermitian x (fun i ↦ (ha i).ne') y P Q
  have hbound : minEigenvalue (ridgeMatrix B ε) *
      (∑ i : Fin n, a i * ‖finiteRowMean a y Q i - finiteRowMean a y P i‖ ^ 2) ≤
      ∑ i : Fin n, a i * ⟪finiteRowMean a y Q i - finiteRowMean a y P i,
        (ridgeMatrix B ε).toEuclideanLin (finiteRowMean a y Q i - finiteRowMean a y P i)⟫ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (by ring : minEigenvalue (ridgeMatrix B ε) *
        (a i * ‖finiteRowMean a y Q i - finiteRowMean a y P i‖ ^ 2) =
      a i * (minEigenvalue (ridgeMatrix B ε) *
        ‖finiteRowMean a y Q i - finiteRowMean a y P i‖ ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left (minEigenvalue_mul_norm_sq_le_inner hC _) (ha i).le)
  linarith

/-- Non-strict convexity witness in the plan $P$: distinct plans $P \neq Q$ in $\Pi(a, b)$ sharing
identical row barycenters $m_i(P) = m_i(Q)$ along which $f_{A,B}$ is affine. -/
theorem exists_not_strictConvexOn_finiteOracleObj :
    ∃ (a b : Fin 2 → ℝ) (x y : Fin 2 → Eucl 1) (A B : Matrix (Fin 1) (Fin 1) ℝ) (ε : ℝ)
      (P Q : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ ∑ i, a i = 1 ∧ ∑ j, b j = 1 ∧
      B.PosSemidef ∧ 0 < ε ∧
      P ∈ Matrix.transportPolytope a b ∧ Q ∈ Matrix.transportPolytope a b ∧ P ≠ Q ∧
      finiteRowMean a y P = finiteRowMean a y Q ∧
      finiteOracleObj ε A B x a y ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q) =
        (1 / 2 : ℝ) * finiteOracleObj ε A B x a y P +
          (1 / 2 : ℝ) * finiteOracleObj ε A B x a y Q ∧
      ¬ StrictConvexOn ℝ (Matrix.transportPolytope a b) (finiteOracleObj ε A B x a y) := by
  let a : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1 / 2
  have hP_mem : P ∈ Matrix.transportPolytope a a := by
    rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun i ↦ by fin_cases i <;> simp [P, a], fun j ↦ by fin_cases j <;> simp [P, a]⟩
  have hQ_mem : Q ∈ Matrix.transportPolytope a a := by
    rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Q],
      fun i ↦ by fin_cases i <;> simp [Q, a], fun j ↦ by fin_cases j <;> simp [Q, a]⟩
  have hPQ : P ≠ Q := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; norm_num [P, Q] at h00
  have hmean0 : ∀ R : Matrix (Fin 2) (Fin 2) ℝ,
      finiteRowMean a (fun _ : Fin 2 ↦ (0 : Eucl 1)) R = fun _ ↦ 0 :=
    fun _ ↦ by ext; simp [finiteRowMean_apply]
  have hf0 : ∀ R : Matrix (Fin 2) (Fin 2) ℝ,
      finiteOracleObj 1 0 0 (fun _ ↦ (0 : Eucl 1)) a (fun _ ↦ 0) R = 0 := fun R ↦ by
    rw [finiteOracleObj_def, hmean0 R]; simp [ridgeCost_def]
  refine ⟨a, a, fun _ ↦ 0, fun _ ↦ 0, 0, 0, 1, P, Q, fun _ ↦ by norm_num [a],
    fun _ ↦ by norm_num [a], by simp [a], by simp [a], Matrix.PosSemidef.zero, zero_lt_one,
    hP_mem, hQ_mem, hPQ, by rw [hmean0 P, hmean0 Q], by simp [hf0], fun hstrict ↦ ?_⟩
  have hlt := hstrict.2 hP_mem hQ_mem hPQ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp [hf0] at hlt

/-- Generalized discrete relative entropy
$\mathrm{KL}(Q \,\|\, R) = \sum_{i,j} (Q_{ij} \log(Q_{ij} / R_{ij}) - Q_{ij} + R_{ij})$. -/
def genKL {n p : ℕ} (Q R : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin p, (Q i j * Real.log (Q i j / R i j) - Q i j + R i j)

/-- Definitional formula for `genKL`. -/
lemma genKL_def {n p : ℕ} (Q R : Matrix (Fin n) (Fin p) ℝ) :
    genKL Q R = ∑ i : Fin n, ∑ j : Fin p, (Q i j * Real.log (Q i j / R i j) - Q i j + R i j) := by
  rfl

/-- Relation between `genKL` and `Matrix.relEntropy` for $Q \ge 0$ and $R > 0$. -/
theorem genKL_eq_relEntropy_sub_add {n p : ℕ} {Q R : Matrix (Fin n) (Fin p) ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) (hR : ∀ i j, 0 < R i j) :
    genKL Q R = Matrix.relEntropy Q R - (∑ i, ∑ j, Q i j) + ∑ i, ∑ j, R i j := by
  rw [genKL_def, Matrix.relEntropy_def]
  have hterm : ∀ (i : Fin n) (j : Fin p), Q i j * Real.log (Q i j / R i j) =
      Q i j * Real.log (Q i j) - Q i j * Real.log (R i j) := fun i j ↦ by
    rcases (hQ i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div hpos.ne' (hR i j).ne', mul_sub]
  simp_rw [hterm, sub_add_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- Gradient infinity-norm scale $c(G) = \max\{\lVert G \rVert_\infty, 10^{-12}\}$. -/
def mirrorNormScale {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  max (sSup (Set.range fun q : Fin n × Fin p ↦ |G q.1 q.2|)) ((10 : ℝ) ^ (-12 : ℤ))

/-- Definitional formula for `mirrorNormScale`. -/
lemma mirrorNormScale_def {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ) :
    mirrorNormScale G =
      max (sSup (Set.range fun q : Fin n × Fin p ↦ |G q.1 q.2|)) ((10 : ℝ) ^ (-12 : ℤ)) := by
  rfl

/-- Strict positivity $c(G) > 0$ of `mirrorNormScale G`. -/
theorem mirrorNormScale_pos {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ) :
    0 < mirrorNormScale G := by
  rw [mirrorNormScale_def]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- Multiplicative mirror kernel $\widetilde{P}_{ij} = P_{ij} \exp(-(\gamma / c(G)) G_{ij})$. -/
def mirrorKernel {n p : ℕ} (γ : ℝ) (G P : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ P i j * Real.exp (-(γ / mirrorNormScale G) * G i j)

/-- Entrywise evaluation of `mirrorKernel`. -/
@[simp, grind =]
lemma mirrorKernel_apply {n p : ℕ} (γ : ℝ) (G P : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) :
    mirrorKernel γ G P i j = P i j * Real.exp (-(γ / mirrorNormScale G) * G i j) := by rfl

/-- Strict positivity of `mirrorKernel γ G P` when `P` has strictly positive entries. -/
theorem mirrorKernel_pos {n p : ℕ} (γ : ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    {P : Matrix (Fin n) (Fin p) ℝ} (hP : ∀ i j, 0 < P i j) (i : Fin n) (j : Fin p) :
    0 < mirrorKernel γ G P i j :=
  mul_pos (hP i j) (Real.exp_pos _)

/-- Ideal normalized KL mirror step: proximal equivalence, unique KL projection $P^+ \in \Pi(a, b)$
as a positive diagonal scaling of $\widetilde{P}$, and convergence of Sinkhorn iterates. -/
theorem mirrorStep_proximal_equiv_and_unique {n p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (G : Matrix (Fin n) (Fin p) ℝ) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (ha_sum : ∑ i, a i = 1) (hb_sum : ∑ j, b j = 1)
    {P : Matrix (Fin n) (Fin p) ℝ} (hP_mem : P ∈ Matrix.transportPolytope a b)
    (hP_pos : ∀ i j, 0 < P i j) :
    let K := mirrorKernel γ G P
    let c := mirrorNormScale G
    (∀ Q ∈ Matrix.transportPolytope a b,
      (c / γ) * genKL Q K =
        (⟪G, Q⟫ + (c / γ) * genKL Q P) +
          (c / γ) * ((∑ i, ∑ j, K i j) - ∑ i, ∑ j, P i j)) ∧
    ∃! Pplus : Matrix (Fin n) (Fin p) ℝ,
      Pplus ∈ Matrix.transportPolytope a b ∧
      IsMinOn (fun Q ↦ genKL Q K) (Matrix.transportPolytope a b) Pplus ∧
      IsMinOn (fun Q ↦ ⟪G, Q⟫ + (c / γ) * genKL Q P) (Matrix.transportPolytope a b) Pplus ∧
      (∃ (u : Fin n → ℝ) (v : Fin p → ℝ),
        (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ Matrix.IsDiagonalScaling Pplus K u v) ∧
      Tendsto (fun k ↦ K.sinkhornPlan a b ((K.sinkhornStep a b)^[k] 1)) atTop (𝓝 Pplus) := by
  intro K c
  have hc : 0 < c := mirrorNormScale_pos G
  have hcγ : 0 < c / γ := div_pos hc hγ
  have hK_pos : ∀ i j, 0 < K i j := mirrorKernel_pos γ G hP_pos
  have hP_marg : Matrix.HasMarginals P a b := (Matrix.mem_transportPolytope.mp hP_mem).2
  have hrel_K : ∀ Q ∈ Matrix.transportPolytope a b,
      Matrix.relEntropy Q K = Matrix.relEntropy Q P + (γ / c) * ⟪G, Q⟫ := fun Q _ ↦ by
    rw [Matrix.relEntropy_def, Matrix.relEntropy_def, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hKij : K i j = P i j * Real.exp (-(γ / c) * G i j) := rfl
    rw [hKij, Real.log_mul (hP_pos i j).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hequiv : ∀ Q ∈ Matrix.transportPolytope a b,
      (c / γ) * genKL Q K =
        (⟪G, Q⟫ + (c / γ) * genKL Q P) +
          (c / γ) * ((∑ i, ∑ j, K i j) - ∑ i, ∑ j, P i j) := fun Q hQ ↦ by
    obtain ⟨hQ_nn, hQ_marg⟩ := Matrix.mem_transportPolytope.mp hQ
    rw [genKL_eq_relEntropy_sub_add hQ_nn hK_pos, genKL_eq_relEntropy_sub_add hQ_nn hP_pos,
      hrel_K Q hQ, hQ_marg.sum_sum_eq.trans ha_sum, hP_marg.sum_sum_eq.trans ha_sum]
    have hmul : (c / γ) * (γ / c) = 1 := by field_simp [hc.ne', hγ.ne']
    linear_combination ⟪G, Q⟫ * hmul
  refine ⟨hequiv, ?_⟩
  obtain ⟨u, v, hu, hv, hua, hvb⟩ :=
    Matrix.exists_sinkhorn_scaling hK_pos ha hb (ha_sum.trans hb_sum.symm)
  let Pplus : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ u i * K i j * v j
  have hPplus_scal : Matrix.IsDiagonalScaling Pplus K u v :=
    (Matrix.isDiagonalScaling_def Pplus K u v).2 fun _ _ ↦ rfl
  have hPplus_marg : Matrix.HasMarginals Pplus a b := hPplus_scal.hasMarginals a b hua hvb
  have hPplus_nn : ∀ i j, 0 ≤ Pplus i j := fun i j ↦ (hPplus_scal.pos hK_pos hu hv i j).le
  have hPplus_mem : Pplus ∈ Matrix.transportPolytope a b :=
    Matrix.mem_transportPolytope.mpr ⟨hPplus_nn, hPplus_marg⟩
  have hmin_genKL : IsMinOn (fun Q ↦ genKL Q K) (Matrix.transportPolytope a b) Pplus := by
    rw [isMinOn_iff]; intro Q hQ
    obtain ⟨hQ_nn, hQ_marg⟩ := Matrix.mem_transportPolytope.mp hQ
    rw [genKL_eq_relEntropy_sub_add hPplus_nn hK_pos, genKL_eq_relEntropy_sub_add hQ_nn hK_pos,
      hPplus_marg.sum_sum_eq, hQ_marg.sum_sum_eq]
    linarith [hPplus_scal.relEntropy_le hK_pos hu hv hPplus_marg hQ_nn hQ_marg]
  have hmin_prox : IsMinOn (fun Q ↦ ⟪G, Q⟫ + (c / γ) * genKL Q P)
      (Matrix.transportPolytope a b) Pplus := by
    rw [isMinOn_iff]; intro Q hQ
    linarith [mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin_genKL Q hQ) hcγ.le,
      hequiv Pplus hPplus_mem, hequiv Q hQ]
  refine ⟨Pplus, ⟨hPplus_mem, hmin_genKL, hmin_prox, ⟨u, v, hu, hv, hPplus_scal⟩,
    Matrix.tendsto_sinkhornPlan_iterate hK_pos ha hPplus_scal hPplus_marg hv
      (fun _ ↦ zero_lt_one)⟩, ?_⟩
  rintro Q ⟨hQ_mem, hQ_min, _, _, _⟩
  obtain ⟨hQ_nn, hQ_marg⟩ := Matrix.mem_transportPolytope.mp hQ_mem
  have hQ_rel_min : ∀ R : Matrix (Fin n) (Fin p) ℝ,
      (∀ i j, 0 ≤ R i j) → Matrix.HasMarginals R a b →
        Matrix.relEntropy Q K ≤ Matrix.relEntropy R K := fun R hR_nn hR_marg ↦ by
    have hle := isMinOn_iff.mp hQ_min R (Matrix.mem_transportPolytope.mpr ⟨hR_nn, hR_marg⟩)
    rw [genKL_eq_relEntropy_sub_add hQ_nn hK_pos, genKL_eq_relEntropy_sub_add hR_nn hK_pos,
      hQ_marg.sum_sum_eq, hR_marg.sum_sum_eq] at hle
    linarith
  obtain ⟨u', v', hu', hv', hQ_scal⟩ :=
    Matrix.exists_isDiagonalScaling_of_relEntropy_minOn hK_pos ha hb hQ_nn hQ_marg hQ_rel_min
  exact hQ_scal.eq_of_hasMarginals hPplus_scal hK_pos hu' hv' hu hv hQ_marg hPplus_marg

/-! ### 3. Exact data-dependent outer balls, Frobenius projections, and Algorithm 1 -/

/-- Conditional Jensen bound for finite row barycenters:
$\sum_i a_i \lVert m_i(P) \rVert^2 \le M_2(\nu)$. -/
theorem sum_norm_sq_finiteRowMean_le {n p dy : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (y : Fin p → Eucl dy)
    {P : Matrix (Fin n) (Fin p) ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    ∑ i : Fin n, a i * ‖finiteRowMean a y P i‖ ^ 2 ≤
      secondMoment (finiteProbMeasure y b) := by
  obtain ⟨hP_nn, hP_marg⟩ := Matrix.mem_transportPolytope.mp hP
  obtain ⟨hP_row, hP_col⟩ := (Matrix.hasMarginals_def P a b).mp hP_marg
  have hrow : ∀ i : Fin n,
      a i * ‖finiteRowMean a y P i‖ ^ 2 ≤ ∑ j : Fin p, P i j * ‖y j‖ ^ 2 := fun i ↦ by
    have hai : 0 < a i := ha i
    have hcs_coord : ∀ s : Fin dy,
        (∑ j : Fin p, P i j * y j s) ^ 2 ≤ a i * ∑ j : Fin p, P i j * (y j s) ^ 2 := fun s ↦ by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin p ↦ Real.sqrt (P i j)) (fun j : Fin p ↦ Real.sqrt (P i j) * y j s)
      have hlhs : (∑ j : Fin p, Real.sqrt (P i j) * (Real.sqrt (P i j) * y j s)) =
          ∑ j : Fin p, P i j * y j s :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hP_nn i j)]
      have hrhs1 : (∑ j : Fin p, Real.sqrt (P i j) ^ 2) = a i :=
        (Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hP_nn i j)).trans (hP_row i)
      have hrhs2 : (∑ j : Fin p, (Real.sqrt (P i j) * y j s) ^ 2) =
          ∑ j : Fin p, P i j * (y j s) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hP_nn i j)]
      rwa [hlhs, hrhs1, hrhs2] at h1
    have hle_ai : (a i) ^ 2 * ‖finiteRowMean a y P i‖ ^ 2 ≤
        a i * ∑ j : Fin p, P i j * ‖y j‖ ^ 2 := by
      calc (a i) ^ 2 * ‖finiteRowMean a y P i‖ ^ 2
          = ∑ s : Fin dy, (∑ j : Fin p, P i j * y j s) ^ 2 := by
            rw [eucl_norm_sq_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [finiteRowMean_coord]
            have hinv : a i * (a i)⁻¹ = 1 := mul_inv_cancel₀ hai.ne'
            linear_combination (a i * (a i)⁻¹ + 1) * (∑ j : Fin p, P i j * y j s) ^ 2 * hinv
        _ ≤ a i * ∑ s : Fin dy, ∑ j : Fin p, P i j * (y j s) ^ 2 :=
            (Finset.sum_le_sum fun s _ ↦ hcs_coord s).trans_eq (Finset.mul_sum _ _ _).symm
        _ = a i * ∑ j : Fin p, P i j * ‖y j‖ ^ 2 := by
            congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum, eucl_norm_sq_eq_sum]
    exact le_of_mul_le_mul_left (by simpa [sq, mul_assoc] using hle_ai) hai
  calc ∑ i : Fin n, a i * ‖finiteRowMean a y P i‖ ^ 2
      ≤ ∑ j : Fin p, (∑ i : Fin n, P i j) * ‖y j‖ ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm))
    _ = secondMoment (finiteProbMeasure y b) :=
        (Finset.sum_congr rfl fun j _ ↦ by rw [hP_col j]).trans
          (finiteSecondMomentScalar y fun j ↦ (hb j).le).symm

/-- Outer cross-moment ball membership:
$M_P \in \mathcal{A}_2(\mu, \nu)$ for every $P \in \Pi(a, b)$. -/
theorem finiteCrossMoment_mem_outerBallA {n p dx dy : ℕ} (x : Fin n → Eucl dx)
    {a : Fin n → ℝ} {b : Fin p → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (y : Fin p → Eucl dy) {P : Matrix (Fin n) (Fin p) ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    finiteCrossMoment x a y P ∈
      outerBallA (finiteProbMeasure x a) (finiteProbMeasure y b) := by
  rw [mem_outerBallA_iff, ← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_; rw [frobenius_norm_sq_eq_sum_sq]
  have hentry : ∀ (r : Fin dx) (s : Fin dy), (finiteCrossMoment x a y P r s) ^ 2 ≤
      (∑ i : Fin n, a i * (x i r) ^ 2) * ∑ i : Fin n, a i * (finiteRowMean a y P i s) ^ 2 :=
    fun r s ↦ by
      rw [finiteCrossMoment_apply]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin n ↦ Real.sqrt (a i) * x i r)
        (fun i : Fin n ↦ Real.sqrt (a i) * finiteRowMean a y P i s)
      have hlhs : (∑ i : Fin n,
          (Real.sqrt (a i) * x i r) * (Real.sqrt (a i) * finiteRowMean a y P i s)) =
          ∑ i : Fin n, a i * (x i r * finiteRowMean a y P i s) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hsq : Real.sqrt (a i) * Real.sqrt (a i) = a i := Real.mul_self_sqrt (ha i).le
          linear_combination x i r * finiteRowMean a y P i s * hsq
      have hrhs1 : (∑ i : Fin n, (Real.sqrt (a i) * x i r) ^ 2) =
          ∑ i : Fin n, a i * (x i r) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (ha i).le]
      have hrhs2 : (∑ i : Fin n, (Real.sqrt (a i) * finiteRowMean a y P i s) ^ 2) =
          ∑ i : Fin n, a i * (finiteRowMean a y P i s) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (ha i).le]
      rwa [hlhs, hrhs1, hrhs2] at hcs
  have hsum_x : (∑ r : Fin dx, ∑ i : Fin n, a i * (x i r) ^ 2) =
      secondMoment (finiteProbMeasure x a) := by
    rw [Finset.sum_comm, finiteSecondMomentScalar x fun i ↦ (ha i).le]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, eucl_norm_sq_eq_sum]
  have hsum_m : (∑ s : Fin dy, ∑ i : Fin n, a i * (finiteRowMean a y P i s) ^ 2) =
      ∑ i : Fin n, a i * ‖finiteRowMean a y P i‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, eucl_norm_sq_eq_sum]
  calc ∑ r : Fin dx, ∑ s : Fin dy, (finiteCrossMoment x a y P r s) ^ 2
      ≤ (∑ r : Fin dx, ∑ i : Fin n, a i * (x i r) ^ 2) *
          ∑ s : Fin dy, ∑ i : Fin n, a i * (finiteRowMean a y P i s) ^ 2 :=
        (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hentry r s).trans_eq (by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
    _ ≤ secondMoment (finiteProbMeasure x a) * secondMoment (finiteProbMeasure y b) := by
        rw [hsum_x, hsum_m]
        exact mul_le_mul_of_nonneg_left (sum_norm_sq_finiteRowMean_le ha hb y hP)
          (secondMoment_nonneg _)

/-- Outer second-moment ball membership:
$S_P \in \mathcal{B}_2(\nu)$ for every $P \in \Pi(a, b)$. -/
theorem finiteSecondMoment_mem_outerBallB {n p dy : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (y : Fin p → Eucl dy)
    {P : Matrix (Fin n) (Fin p) ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    finiteSecondMoment a y P ∈ outerBallB (finiteProbMeasure y b) := by
  have hpsd := posSemidef_finiteSecondMoment (fun i ↦ (ha i).le) y P
  exact mem_outerBallB_iff.mpr ⟨hpsd, (posSemidef_frobenius_norm_le_trace hpsd).trans
    ((trace_finiteSecondMoment a y P).trans_le (sum_norm_sq_finiteRowMean_le ha hb y hP))⟩

/-- Exact data-dependent outer balls: every outer matrix pair $(A, B)$ compatible with a
discrete coupling $P \in \Pi(a, b)$ ($A = M_P$, $B = S_P$) lies in
$\mathcal{A}_2(\mu, \nu) \times \mathcal{B}_2(\nu)$. -/
theorem prop_balls {n p dx dy : ℕ} (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (y : Fin p → Eucl dy)
    {P : Matrix (Fin n) (Fin p) ℝ} (hP : P ∈ Matrix.transportPolytope a b)
    {A : Matrix (Fin dx) (Fin dy) ℝ} {B : Matrix (Fin dy) (Fin dy) ℝ}
    (hA : A = finiteCrossMoment x a y P) (hB : B = finiteSecondMoment a y P) :
    A ∈ outerBallA (finiteProbMeasure x a) (finiteProbMeasure y b) ∧
      B ∈ outerBallB (finiteProbMeasure y b) :=
  ⟨hA ▸ finiteCrossMoment_mem_outerBallA x ha hb y hP,
    hB ▸ finiteSecondMoment_mem_outerBallB ha hb y hP⟩

/-- Radial Frobenius projection onto $\{ A : \lVert A \rVert_F \le R_A \}$. -/
def projBallA {dx dy : ℕ} (R_A : ℝ) (Z : Matrix (Fin dx) (Fin dy) ℝ) :
    Matrix (Fin dx) (Fin dy) ℝ :=
  if ‖Z‖ ≤ R_A then Z else (R_A / ‖Z‖) • Z

/-- Definitional formula for `projBallA`. -/
lemma projBallA_def {dx dy : ℕ} (R_A : ℝ) (Z : Matrix (Fin dx) (Fin dy) ℝ) :
    projBallA R_A Z = if ‖Z‖ ≤ R_A then Z else (R_A / ‖Z‖) • Z := by rfl

private lemma radial_frob_proj_optimal {m n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let P := if ‖X‖ ≤ R then X else (R / ‖X‖) • X
    ‖P‖ ≤ R ∧ ∀ Y : Matrix (Fin m) (Fin n) ℝ, ‖Y‖ ≤ R →
      ⟪X - P, Y - P⟫ ≤ 0 ∧ ‖X - P‖ ≤ ‖X - Y‖ := by
  intro P; dsimp only [P]; split_ifs with hX
  · exact ⟨hX, fun _ _ ↦ ⟨by simp, by simp⟩⟩
  · push Not at hX
    have hX_pos : 0 < ‖X‖ := lt_of_le_of_lt hR hX
    set Q : Matrix (Fin m) (Fin n) ℝ := (R / ‖X‖) • X
    have hQ_norm : ‖Q‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hX_pos.le), div_mul_cancel₀ _ hX_pos.ne']
    refine ⟨hQ_norm.le, fun Y hY ↦ ?_⟩
    have hcoef_nn : 0 ≤ 1 - R / ‖X‖ := sub_nonneg.mpr ((div_le_one hX_pos).mpr hX.le)
    have hXY : ⟪X, Y⟫ ≤ ‖X‖ * R :=
      (real_inner_le_norm X Y).trans (mul_le_mul_of_nonneg_left hY hX_pos.le)
    have hvar : ⟪X - Q, Y - Q⟫ ≤ 0 := by
      have hinner : ⟪X - Q, Y - Q⟫ = (1 - R / ‖X‖) * (⟪X, Y⟫ - ‖X‖ * R) := by
        simp only [Q, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
        have hXX : (∑ i : Fin m, ∑ j : Fin n, X i j * X i j) = ‖X‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_sq]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
        have hexp : (∑ i : Fin m, ∑ j : Fin n,
            (X i j - R / ‖X‖ * X i j) * (Y i j - R / ‖X‖ * X i j)) =
            (1 - R / ‖X‖) * ((∑ i : Fin m, ∑ j : Fin n, X i j * Y i j) -
              (R / ‖X‖) * ∑ i : Fin m, ∑ j : Fin n, X i j * X i j) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hexp, hXX]
        have h1 : (R / ‖X‖) * ‖X‖ ^ 2 = ‖X‖ * R := by field_simp [hX_pos.ne']
        rw [h1]
      rw [hinner]
      exact mul_nonpos_of_nonneg_of_nonpos hcoef_nn (by linarith)
    refine ⟨hvar, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
    have hsplit : X - Y = (X - Q) - (Y - Q) := by abel
    have hexp : ‖X - Y‖ ^ 2 = ‖X - Q‖ ^ 2 - 2 * ⟪X - Q, Y - Q⟫ + ‖Y - Q‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real]
    linarith [sq_nonneg ‖Y - Q‖]

/-- Exact Frobenius metric projection properties of `projBallA`: feasibility, variational
inequality, and nearest-point optimality. -/
theorem projBallA_mem_and_optimal {dx dy : ℕ} {R_A : ℝ} (hR : 0 ≤ R_A)
    (Z : Matrix (Fin dx) (Fin dy) ℝ) :
    ‖projBallA R_A Z‖ ≤ R_A ∧
    (∀ A : Matrix (Fin dx) (Fin dy) ℝ, ‖A‖ ≤ R_A →
      ⟪Z - projBallA R_A Z, A - projBallA R_A Z⟫ ≤ 0 ∧
        ‖Z - projBallA R_A Z‖ ≤ ‖Z - A‖) := by
  rw [projBallA_def]; exact radial_frob_proj_optimal hR Z

/-- Membership of `projBallA` in `outerBallA μ ν`. -/
theorem projBallA_mem_outerBallA {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (Z : Matrix (Fin dx) (Fin dy) ℝ) :
    projBallA (Real.sqrt (secondMoment μ * secondMoment ν)) Z ∈ outerBallA μ ν :=
  mem_outerBallA_iff.mpr (projBallA_mem_and_optimal (Real.sqrt_nonneg _) Z).1

/-- Symmetrization $((Z + Z^\top)/2)$ is symmetric (`IsHermitian`). -/
theorem isHermitian_symmetrize {dy : ℕ} (Z : Matrix (Fin dy) (Fin dy) ℝ) :
    ((1 / 2 : ℝ) • (Z + Zᵀ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

/-- Spectral Frobenius projection onto the positive semidefinite cone $\mathbb{S}_+^{d_y}$. -/
def projPSD {dy : ℕ} (Z : Matrix (Fin dy) (Fin dy) ℝ) : Matrix (Fin dy) (Fin dy) ℝ :=
  let hZ := isHermitian_symmetrize Z
  let Q : Matrix (Fin dy) (Fin dy) ℝ := hZ.eigenvectorUnitary
  Q * Matrix.diagonal (fun k ↦ max (hZ.eigenvalues k) 0) * Qᵀ

/-- Definitional formula for `projPSD`. -/
lemma projPSD_def {dy : ℕ} (Z : Matrix (Fin dy) (Fin dy) ℝ) :
    projPSD Z =
      let hZ := isHermitian_symmetrize Z
      let Q : Matrix (Fin dy) (Fin dy) ℝ := hZ.eigenvectorUnitary
      Q * Matrix.diagonal (fun k ↦ max (hZ.eigenvalues k) 0) * Qᵀ := by rfl

/-- Spectral Frobenius projection `projBallB R_B Z` onto
$\mathbb{S}_+^{d_y} \cap \{ B : \lVert B \rVert_F \le R_B \}$ via symmetrization, positive
eigenvalue clipping, and radial spectral scaling. -/
def projBallB {dy : ℕ} (R_B : ℝ) (Z : Matrix (Fin dy) (Fin dy) ℝ) : Matrix (Fin dy) (Fin dy) ℝ :=
  let hZ := isHermitian_symmetrize Z
  let Q : Matrix (Fin dy) (Fin dy) ℝ := hZ.eigenvectorUnitary
  let lamPlus : Fin dy → ℝ := fun k ↦ max (hZ.eigenvalues k) 0
  let r : ℝ := Real.sqrt (∑ k : Fin dy, (lamPlus k) ^ 2)
  let lamHat : Fin dy → ℝ := fun k ↦ if r ≤ R_B then lamPlus k else (R_B / r) * lamPlus k
  Q * Matrix.diagonal lamHat * Qᵀ

/-- Definitional formula for `projBallB`. -/
lemma projBallB_def {dy : ℕ} (R_B : ℝ) (Z : Matrix (Fin dy) (Fin dy) ℝ) :
    projBallB R_B Z =
      let hZ := isHermitian_symmetrize Z
      let Q : Matrix (Fin dy) (Fin dy) ℝ := hZ.eigenvectorUnitary
      let lamPlus : Fin dy → ℝ := fun k ↦ max (hZ.eigenvalues k) 0
      let r : ℝ := Real.sqrt (∑ k : Fin dy, (lamPlus k) ^ 2)
      let lamHat : Fin dy → ℝ := fun k ↦ if r ≤ R_B then lamPlus k else (R_B / r) * lamPlus k
      Q * Matrix.diagonal lamHat * Qᵀ := by rfl

private lemma skew_inner_isHermitian_eq_zero {dy : ℕ} (Z S : Matrix (Fin dy) (Fin dy) ℝ)
    (hS : S.IsHermitian) :
    ⟪(1 / 2 : ℝ) • (Z - Zᵀ), S⟫ = 0 := by
  have hS_sym : ∀ i j, S j i = S i j := fun i j ↦
    congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M i j) hS
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  have hsum : (∑ i : Fin dy, ∑ j : Fin dy, ((1 / 2 : ℝ) • (Z - Zᵀ)) i j * S i j) =
      (1 / 2 : ℝ) * ((∑ i : Fin dy, ∑ j : Fin dy, Z i j * S i j) -
        ∑ i : Fin dy, ∑ j : Fin dy, Z j i * S i j) := by
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : (∑ i : Fin dy, ∑ j : Fin dy, Z j i * S i j) =
      ∑ i : Fin dy, ∑ j : Fin dy, Z i j * S i j :=
    Finset.sum_comm.trans
      (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hS_sym j i])
  rw [hsum, hswap, sub_self, mul_zero]

private lemma projPSD_eq_posSemidefPart {dy : ℕ} (Z : Matrix (Fin dy) (Fin dy) ℝ) :
    projPSD Z = (isHermitian_symmetrize Z).posSemidefPart := by
  let hZ := isHermitian_symmetrize Z
  have h := hZ.posSemidefPart_eq_conjStarAlgAut
  rw [projPSD_def, h]
  have hstar : star (hZ.eigenvectorUnitary : Matrix (Fin dy) (Fin dy) ℝ) =
      (hZ.eigenvectorUnitary : Matrix (Fin dy) (Fin dy) ℝ)ᵀ := rfl
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
    hstar, Matrix.mul_assoc]

private lemma projBallB_eq_projBallA_projPSD {dy : ℕ} (R_B : ℝ)
    (Z : Matrix (Fin dy) (Fin dy) ℝ) :
    projBallB R_B Z = projBallA R_B (projPSD Z) := by
  let hZ := isHermitian_symmetrize Z
  let Q : Matrix (Fin dy) (Fin dy) ℝ := hZ.eigenvectorUnitary
  let lamPlus : Fin dy → ℝ := fun k ↦ max (hZ.eigenvalues k) 0
  let D : Matrix (Fin dy) (Fin dy) ℝ := Matrix.diagonal lamPlus
  let Zplus : Matrix (Fin dy) (Fin dy) ℝ := projPSD Z
  have hZplus_eq : Zplus = Q * D * Qᵀ := rfl
  have hQ_orth : Qᵀ * Q = 1 := Unitary.coe_star_mul_self hZ.eigenvectorUnitary
  have hZplus_psd : Zplus.PosSemidef := by
    rw [show Zplus = hZ.posSemidefPart from projPSD_eq_posSemidefPart Z]
    exact hZ.posSemidef_posSemidefPart
  have hnorm_sq : ‖Zplus‖ ^ 2 = ∑ k : Fin dy, (lamPlus k) ^ 2 := by
    have htr : ‖Zplus‖ ^ 2 = (Zplus * Zplus).trace := by
      rw [frobenius_norm_sq_eq_sum_sq]
      have hs : ∀ i j, Zplus j i = Zplus i j := fun i j ↦
        congrArg (fun X : Matrix (Fin dy) (Fin dy) ℝ ↦ X i j) hZplus_psd.isHermitian
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hs i j]
    calc ‖Zplus‖ ^ 2 = ((Q * D * Qᵀ) * (Q * D * Qᵀ)).trace := htr
      _ = (Q * (D * (Qᵀ * Q) * D) * Qᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (D * D) * Qᵀ).trace := by rw [hQ_orth, Matrix.mul_one]
      _ = (Qᵀ * (Q * (D * D))).trace := Matrix.trace_mul_comm _ _
      _ = ((Qᵀ * Q) * (D * D)).trace := by rw [Matrix.mul_assoc]
      _ = (D * D).trace := by rw [hQ_orth, Matrix.one_mul]
      _ = ∑ k : Fin dy, (lamPlus k) ^ 2 := by
          simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace, sq]
  have hr_eq : Real.sqrt (∑ k : Fin dy, (lamPlus k) ^ 2) = ‖Zplus‖ := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg Zplus)]
  rw [projBallB_def, projBallA_def]
  dsimp only
  rw [hr_eq]
  change (Q * Matrix.diagonal (fun k ↦
      if ‖Zplus‖ ≤ R_B then lamPlus k else (R_B / ‖Zplus‖) * lamPlus k) * Qᵀ) =
    if ‖Zplus‖ ≤ R_B then Zplus else (R_B / ‖Zplus‖) • Zplus
  split_ifs with hle
  · rfl
  · have hdiag : Matrix.diagonal (fun k ↦ (R_B / ‖Zplus‖) * lamPlus k) =
        (R_B / ‖Zplus‖) • D := by
      ext i j; simp only [D, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, hZplus_eq]

/-- Positive semidefiniteness and nearest-PSD optimality of `projPSD Z`. -/
theorem projPSD_posSemidef_and_optimal {dy : ℕ} (Z : Matrix (Fin dy) (Fin dy) ℝ) :
    (projPSD Z).PosSemidef ∧
    (∀ B : Matrix (Fin dy) (Fin dy) ℝ, B.PosSemidef →
      ⟪Z - projPSD Z, B - projPSD Z⟫ ≤ 0 ∧ ‖Z - projPSD Z‖ ≤ ‖Z - B‖) := by
  let hZ := isHermitian_symmetrize Z
  rw [projPSD_eq_posSemidefPart Z]
  refine ⟨hZ.posSemidef_posSemidefPart, fun B hB ↦ ?_⟩
  let P := hZ.posSemidefPart
  have hZ_decomp : Z - P = ((1 / 2 : ℝ) • (Z + Zᵀ) - P) + (1 / 2 : ℝ) • (Z - Zᵀ) := by
    ext i j; simp [Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hskew0 : ⟪(1 / 2 : ℝ) • (Z - Zᵀ), B - P⟫ = 0 :=
    skew_inner_isHermitian_eq_zero Z _ (hB.isHermitian.sub hZ.isHermitian_posSemidefPart)
  have hbar : ⟪(1 / 2 : ℝ) • (Z + Zᵀ) - P, B - P⟫ ≤ 0 :=
    hZ.re_frobenius_inner_sub_posSemidefPart_nonpos hB
  have hvar : ⟪Z - P, B - P⟫ ≤ 0 := by rw [hZ_decomp, inner_add_left, hskew0, add_zero]; exact hbar
  refine ⟨hvar, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  have hsplit : Z - B = (Z - P) - (B - P) := by abel
  have hexp : ‖Z - B‖ ^ 2 = ‖Z - P‖ ^ 2 - 2 * ⟪Z - P, B - P⟫ + ‖B - P‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real]
  linarith [sq_nonneg ‖B - P‖]

/-- Exact Frobenius projection theorem for `projBallB R_B Z`: for every
$R_B \ge 0$, `projBallB R_B Z` is positive semidefinite with Frobenius norm at most $R_B$, and
satisfies the variational inequality and nearest-point optimality over
$\{ B : B \succeq 0 \wedge \lVert B \rVert_F \le R_B \}$. -/
theorem projBallB_mem_and_optimal {dy : ℕ} {R_B : ℝ} (hR : 0 ≤ R_B)
    (Z : Matrix (Fin dy) (Fin dy) ℝ) :
    (projBallB R_B Z).PosSemidef ∧ ‖projBallB R_B Z‖ ≤ R_B ∧
    (∀ B : Matrix (Fin dy) (Fin dy) ℝ, B.PosSemidef → ‖B‖ ≤ R_B →
      ⟪Z - projBallB R_B Z, B - projBallB R_B Z⟫ ≤ 0 ∧
        ‖Z - projBallB R_B Z‖ ≤ ‖Z - B‖) := by
  rw [projBallB_eq_projBallA_projPSD R_B Z]
  obtain ⟨hZplus_psd, hZplus_opt⟩ := projPSD_posSemidef_and_optimal Z
  obtain ⟨hP_norm, hP_ball_opt⟩ := projBallA_mem_and_optimal hR (projPSD Z)
  let Zplus := projPSD Z
  let P := projBallA R_B Zplus
  have hP_def : P = if ‖Zplus‖ ≤ R_B then Zplus else (R_B / ‖Zplus‖) • Zplus :=
    projBallA_def R_B Zplus
  have hP_psd : P.PosSemidef := by
    rw [hP_def]; split_ifs with hle
    · exact hZplus_psd
    · push Not at hle
      exact hZplus_psd.smul (div_nonneg hR (lt_of_le_of_lt hR hle).le)
  refine ⟨hP_psd, hP_norm, fun B hB hB_norm ↦ ?_⟩
  have hvar_ball : ⟪Zplus - P, B - P⟫ ≤ 0 := (hP_ball_opt B hB_norm).1
  have hvar_cone : ⟪Z - Zplus, B - P⟫ ≤ 0 := by
    by_cases hle : ‖Zplus‖ ≤ R_B
    · have hPZ : P = Zplus := by rw [hP_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      simpa only [hPZ] using (hZplus_opt B hB).1
    · push Not at hle
      have hPZ : P = (R_B / ‖Zplus‖) • Zplus := by
        rw [hP_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hle)]
      have horth : ⟪Z - Zplus, Zplus⟫ = 0 := by
        have h1 : ⟪Z - Zplus, (0 : Matrix (Fin dy) (Fin dy) ℝ) - Zplus⟫ ≤ 0 :=
          (hZplus_opt 0 Matrix.PosSemidef.zero).1
        have h2 : ⟪Z - Zplus, (2 : ℝ) • Zplus - Zplus⟫ ≤ 0 :=
          (hZplus_opt ((2 : ℝ) • Zplus) (hZplus_psd.smul zero_le_two)).1
        have h2' : (2 : ℝ) • Zplus - Zplus = Zplus := by
          ext i j; simp [Matrix.sub_apply, smul_eq_mul]; ring
        rw [zero_sub, inner_neg_right] at h1; rw [h2'] at h2; linarith
      have hlin_orth : ⟪Z - Zplus, (1 - R_B / ‖Zplus‖) • Zplus⟫ = 0 := by
        have hrew : ⟪Z - Zplus, (1 - R_B / ‖Zplus‖) • Zplus⟫ =
            (1 - R_B / ‖Zplus‖) * ⟪Z - Zplus, Zplus⟫ := by
          simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrew, horth, mul_zero]
      have hBP : B - P = (B - Zplus) + (1 - R_B / ‖Zplus‖) • Zplus := by
        ext i j; simp [hPZ, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
      rw [hBP, inner_add_right, hlin_orth, add_zero]
      exact (hZplus_opt B hB).1
  have hvar : ⟪Z - P, B - P⟫ ≤ 0 := by
    have hsplit : Z - P = (Z - Zplus) + (Zplus - P) := by abel
    rw [hsplit, inner_add_left]; linarith
  refine ⟨hvar, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  have hsplit : Z - B = (Z - P) - (B - P) := by abel
  have hexp : ‖Z - B‖ ^ 2 = ‖Z - P‖ ^ 2 - 2 * ⟪Z - P, B - P⟫ + ‖B - P‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real]
  linarith [sq_nonneg ‖B - P‖]

/-- Membership of `projBallB (secondMoment ν) Z` in `outerBallB ν`. -/
theorem projBallB_mem_outerBallB {dy : ℕ} (ν : Measure (Eucl dy))
    (Z : Matrix (Fin dy) (Fin dy) ℝ) :
    projBallB (secondMoment ν) Z ∈ outerBallB ν := by
  have h := projBallB_mem_and_optimal (secondMoment_nonneg ν) Z
  exact mem_outerBallB_iff.mpr ⟨h.1, h.2.1⟩

/-- Projected $A$–$B$ solver inner loop retaining the plan with lowest
fixed-$(A, B)$ weak OT objective $f_{A,B}$ across $T_{\mathrm{in}}$ inexact KL mirror + marginal
repair updates. -/
def implementedInnerLoop {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (inexactKLStep : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin dx) (Fin dy) ℝ →
      Matrix (Fin dy) (Fin dy) ℝ → ℝ → ℕ → Matrix (Fin n) (Fin p) ℝ)
    (repairMarginals : Matrix (Fin n) (Fin p) ℝ → (Fin n → ℝ) → (Fin p → ℝ) →
      Matrix (Fin n) (Fin p) ℝ)
    (γ : ℝ) (N_sk : ℕ) :
    ℕ → Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ → ℝ →
      Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ × ℝ
  | 0, P, Pbar, fbar => (P, Pbar, fbar)
  | s + 1, P, Pbar, fbar =>
      let P_next := repairMarginals (inexactKLStep P A B γ N_sk) a b
      let f_next := finiteOracleObj ε A B x a y P_next
      if f_next < fbar then
        implementedInnerLoop ε A B x a y b inexactKLStep repairMarginals γ N_sk s
          P_next P_next f_next
      else
        implementedInnerLoop ε A B x a y b inexactKLStep repairMarginals γ N_sk s
          P_next Pbar fbar

/-- Base-step formula for `implementedInnerLoop` at `0` steps. -/
@[simp, grind =]
lemma implementedInnerLoop_zero {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (inexactKLStep : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin dx) (Fin dy) ℝ →
      Matrix (Fin dy) (Fin dy) ℝ → ℝ → ℕ → Matrix (Fin n) (Fin p) ℝ)
    (repairMarginals : Matrix (Fin n) (Fin p) ℝ → (Fin n → ℝ) → (Fin p → ℝ) →
      Matrix (Fin n) (Fin p) ℝ)
    (γ : ℝ) (N_sk : ℕ) (P Pbar : Matrix (Fin n) (Fin p) ℝ) (fbar : ℝ) :
    implementedInnerLoop ε A B x a y b inexactKLStep repairMarginals γ N_sk 0 P Pbar fbar =
      (P, Pbar, fbar) := by rfl

/-- Successor-step formula for `implementedInnerLoop`. -/
lemma implementedInnerLoop_succ {n p dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (inexactKLStep : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin dx) (Fin dy) ℝ →
      Matrix (Fin dy) (Fin dy) ℝ → ℝ → ℕ → Matrix (Fin n) (Fin p) ℝ)
    (repairMarginals : Matrix (Fin n) (Fin p) ℝ → (Fin n → ℝ) → (Fin p → ℝ) →
      Matrix (Fin n) (Fin p) ℝ)
    (γ : ℝ) (N_sk s : ℕ) (P Pbar : Matrix (Fin n) (Fin p) ℝ) (fbar : ℝ) :
    implementedInnerLoop ε A B x a y b inexactKLStep repairMarginals γ N_sk (s + 1) P Pbar fbar =
      let P_next := repairMarginals (inexactKLStep P A B γ N_sk) a b
      let f_next := finiteOracleObj ε A B x a y P_next
      if f_next < fbar then
        implementedInnerLoop ε A B x a y b inexactKLStep repairMarginals γ N_sk s
          P_next P_next f_next
      else
        implementedInnerLoop ε A B x a y b inexactKLStep repairMarginals γ N_sk s
          P_next Pbar fbar := by rfl

/-- Initial state of the projected $A$–$B$ solver:
$A \leftarrow A_{\mathrm{init}}$, $B \leftarrow \mathrm{Proj}_{\mathbb{S}_+}(B_{\mathrm{init}})$,
$P \leftarrow P_{\mathrm{init}}$, and $J_{\mathrm{best}} \leftarrow +\infty$. -/
def implementedABInit {n p dx dy : ℕ} (A_init : Matrix (Fin dx) (Fin dy) ℝ)
    (B_init : Matrix (Fin dy) (Fin dy) ℝ) (P_init : Matrix (Fin n) (Fin p) ℝ) :
    ImplementedABState n p dx dy :=
  { A := A_init, B := projPSD B_init, P := P_init,
    J_best := ⊤, P_best := P_init, A_best := A_init, B_best := projPSD B_init }

/-- Definitional formula for `implementedABInit`. -/
lemma implementedABInit_def {n p dx dy : ℕ} (A_init : Matrix (Fin dx) (Fin dy) ℝ)
    (B_init : Matrix (Fin dy) (Fin dy) ℝ) (P_init : Matrix (Fin n) (Fin p) ℝ) :
    implementedABInit A_init B_init P_init =
      { A := A_init, B := projPSD B_init, P := P_init,
        J_best := ⊤, P_best := P_init, A_best := A_init, B_best := projPSD B_init } := by rfl

/-- One outer iteration of the projected $A$–$B$ solver. -/
def implementedABStep {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (inexactKLStep : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin dx) (Fin dy) ℝ →
      Matrix (Fin dy) (Fin dy) ℝ → ℝ → ℕ → Matrix (Fin n) (Fin p) ℝ)
    (repairMarginals : Matrix (Fin n) (Fin p) ℝ → (Fin n → ℝ) → (Fin p → ℝ) →
      Matrix (Fin n) (Fin p) ℝ)
    (T_in N_sk : ℕ) (η_A η_B γ : ℝ) (st : ImplementedABState n p dx dy) :
    ImplementedABState n p dx dy :=
  let μ := finiteProbMeasure x a
  let ν := finiteProbMeasure y b
  let R_A := Real.sqrt (secondMoment μ * secondMoment ν)
  let R_B := secondMoment ν
  let (_, Pbar, _) :=
    implementedInnerLoop ε st.A st.B x a y b inexactKLStep repairMarginals γ N_sk T_in
      st.P st.P (finiteOracleObj ε st.A st.B x a y st.P)
  let M_P := finiteCrossMoment x a y Pbar
  let S_P := finiteSecondMoment a y Pbar
  let J_val : EReal := (finiteRidgePrimal ε x a y Pbar : EReal)
  let (J_b, P_b, A_b, B_b) :=
    if J_val < st.J_best then (J_val, Pbar, st.A, st.B)
    else (st.J_best, st.P_best, st.A_best, st.B_best)
  { A := projBallA R_A (st.A - (4 * η_A) • (st.A - M_P))
    B := projBallB R_B (st.B + (2 * η_B) • (S_P - st.B))
    P := Pbar, J_best := J_b, P_best := P_b, A_best := A_b, B_best := B_b }

/-- Definitional formula for `implementedABStep`. -/
lemma implementedABStep_def {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (inexactKLStep : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin dx) (Fin dy) ℝ →
      Matrix (Fin dy) (Fin dy) ℝ → ℝ → ℕ → Matrix (Fin n) (Fin p) ℝ)
    (repairMarginals : Matrix (Fin n) (Fin p) ℝ → (Fin n → ℝ) → (Fin p → ℝ) →
      Matrix (Fin n) (Fin p) ℝ)
    (T_in N_sk : ℕ) (η_A η_B γ : ℝ) (st : ImplementedABState n p dx dy) :
    implementedABStep ε x a y b inexactKLStep repairMarginals T_in N_sk η_A η_B γ st =
      let μ := finiteProbMeasure x a
      let ν := finiteProbMeasure y b
      let R_A := Real.sqrt (secondMoment μ * secondMoment ν)
      let R_B := secondMoment ν
      let (_, Pbar, _) :=
        implementedInnerLoop ε st.A st.B x a y b inexactKLStep repairMarginals γ N_sk T_in
          st.P st.P (finiteOracleObj ε st.A st.B x a y st.P)
      let M_P := finiteCrossMoment x a y Pbar
      let S_P := finiteSecondMoment a y Pbar
      let J_val : EReal := (finiteRidgePrimal ε x a y Pbar : EReal)
      let (J_b, P_b, A_b, B_b) :=
        if J_val < st.J_best then (J_val, Pbar, st.A, st.B)
        else (st.J_best, st.P_best, st.A_best, st.B_best)
      { A := projBallA R_A (st.A - (4 * η_A) • (st.A - M_P))
        B := projBallB R_B (st.B + (2 * η_B) • (S_P - st.B))
        P := Pbar, J_best := J_b, P_best := P_b, A_best := A_b, B_best := B_b } := by rfl

/-- Complete projected $A$–$B$ solver: $T_{\mathrm{out}}$
projected $A$–$B$ iterations followed by `finalBalance`, `repairMarginals`, and recomputation of
$J_{\mathrm{best}} = J_{\mathrm{w},\varepsilon}(P_{\mathrm{best}})$. -/
def implementedABSolver {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A_init : Matrix (Fin dx) (Fin dy) ℝ) (B_init : Matrix (Fin dy) (Fin dy) ℝ)
    (P_init : Matrix (Fin n) (Fin p) ℝ)
    (inexactKLStep : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin dx) (Fin dy) ℝ →
      Matrix (Fin dy) (Fin dy) ℝ → ℝ → ℕ → Matrix (Fin n) (Fin p) ℝ)
    (repairMarginals finalBalance : Matrix (Fin n) (Fin p) ℝ → (Fin n → ℝ) → (Fin p → ℝ) →
      Matrix (Fin n) (Fin p) ℝ)
    (T_out T_in N_sk : ℕ) (η_A η_B γ : ℝ) : ImplementedABState n p dx dy :=
  let st_final :=
    (implementedABStep ε x a y b inexactKLStep repairMarginals T_in N_sk η_A η_B γ)^[T_out]
      (implementedABInit A_init B_init P_init)
  let P_ret := repairMarginals (finalBalance st_final.P_best a b) a b
  { st_final with P_best := P_ret, J_best := (finiteRidgePrimal ε x a y P_ret : EReal) }

/-- Definitional formula for `implementedABSolver`. -/
lemma implementedABSolver_def {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A_init : Matrix (Fin dx) (Fin dy) ℝ) (B_init : Matrix (Fin dy) (Fin dy) ℝ)
    (P_init : Matrix (Fin n) (Fin p) ℝ)
    (inexactKLStep : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin dx) (Fin dy) ℝ →
      Matrix (Fin dy) (Fin dy) ℝ → ℝ → ℕ → Matrix (Fin n) (Fin p) ℝ)
    (repairMarginals finalBalance : Matrix (Fin n) (Fin p) ℝ → (Fin n → ℝ) → (Fin p → ℝ) →
      Matrix (Fin n) (Fin p) ℝ)
    (T_out T_in N_sk : ℕ) (η_A η_B γ : ℝ) :
    implementedABSolver ε x a y b A_init B_init P_init inexactKLStep repairMarginals
        finalBalance T_out T_in N_sk η_A η_B γ =
      let st_final :=
        (implementedABStep ε x a y b inexactKLStep repairMarginals T_in N_sk η_A η_B γ)^[T_out]
          (implementedABInit A_init B_init P_init)
      let P_ret := repairMarginals (finalBalance st_final.P_best a b) a b
      { st_final with P_best := P_ret, J_best := (finiteRidgePrimal ε x a y P_ret : EReal) } := by
  rfl

/-- Structural invariants of `implementedInnerLoop` and `implementedABStep`: inner retention
monotonicity, outer domain membership $A_{t+1} \in \mathcal{A}_2(\mu, \nu)$ and
$B_{t+1} \in \mathcal{B}_2(\nu)$, and outer best-value monotonicity. -/
theorem implementedABStep_invariants {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx)
    (a : Fin n → ℝ) (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (inexactKLStep : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin dx) (Fin dy) ℝ →
      Matrix (Fin dy) (Fin dy) ℝ → ℝ → ℕ → Matrix (Fin n) (Fin p) ℝ)
    (repairMarginals : Matrix (Fin n) (Fin p) ℝ → (Fin n → ℝ) → (Fin p → ℝ) →
      Matrix (Fin n) (Fin p) ℝ)
    (T_in N_sk : ℕ) (η_A η_B γ : ℝ) (st : ImplementedABState n p dx dy) :
    let st' := implementedABStep ε x a y b inexactKLStep repairMarginals T_in N_sk η_A η_B γ st
    finiteOracleObj ε st.A st.B x a y st'.P ≤ finiteOracleObj ε st.A st.B x a y st.P ∧
    st'.A ∈ outerBallA (finiteProbMeasure x a) (finiteProbMeasure y b) ∧
    st'.B ∈ outerBallB (finiteProbMeasure y b) ∧
    st'.J_best ≤ st.J_best ∧
    st'.J_best ≤ (finiteRidgePrimal ε x a y st'.P : EReal) := by
  have hinner : ∀ (s : ℕ) (P Pbar : Matrix (Fin n) (Fin p) ℝ) (fbar : ℝ),
      fbar = finiteOracleObj ε st.A st.B x a y Pbar →
      let res := implementedInnerLoop ε st.A st.B x a y b inexactKLStep repairMarginals
        γ N_sk s P Pbar fbar
      res.2.2 ≤ fbar ∧ res.2.2 = finiteOracleObj ε st.A st.B x a y res.2.1 := by
    intro s; induction s with
    | zero => intro _ _ _ hf; exact ⟨le_rfl, hf⟩
    | succ s ih =>
        intro P Pbar fbar hf; rw [implementedInnerLoop_succ]; dsimp only
        split_ifs with hlt
        · obtain ⟨hle, heq⟩ := ih _ _ _ rfl; exact ⟨hle.trans hlt.le, heq⟩
        · exact ih _ _ _ hf
  intro st'
  have h1 := hinner T_in st.P st.P (finiteOracleObj ε st.A st.B x a y st.P) rfl
  have hP_le : finiteOracleObj ε st.A st.B x a y st'.P ≤
      finiteOracleObj ε st.A st.B x a y st.P := by
    have hstP : st'.P = (implementedInnerLoop ε st.A st.B x a y b inexactKLStep repairMarginals
        γ N_sk T_in st.P st.P (finiteOracleObj ε st.A st.B x a y st.P)).2.1 := rfl
    rw [hstP, ← h1.2]; exact h1.1
  refine ⟨hP_le, projBallA_mem_outerBallA _ _ _, projBallB_mem_outerBallB _ _, ?_, ?_⟩
  · dsimp only [st', implementedABStep]; split_ifs with hJ
    · exact hJ.le
    · exact le_rfl
  · dsimp only [st', implementedABStep]; split_ifs with hJ
    · exact le_rfl
    · exact not_lt.mp hJ

end Papers.arxiv_2608_25145
end
