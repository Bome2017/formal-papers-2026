module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Shenghao Sun, Xinrong Li,
   Jiyuan Tao, "Heaviside Low-Rank Support Matrix Machine", arXiv:2603.00491 (v1),
   https://arxiv.org/abs/2603.00491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2603_00491.Formulation
public import Papers.arxiv_2603_00491.HeavisideProx

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Proximal Alternating Minimization (PAM) Algorithm and Convergence (`arXiv:2603.00491v1`)

This module formalizes Subsections 3.3 (`\subsection{Optimization Algorithm}`, lines 611–700) and
3.4 (`\subsection{Convergence Analysis}`, lines 705–738) of Xianchao Xiu, Shenghao Sun, Xinrong Li,
and Jiyuan Tao, *Heaviside Low-Rank Support Matrix Machine* (`arXiv:2603.00491v1`).

## Main declarations

- `Papers.«arxiv-2603.00491».pamPenaltyObj`, `Papers.«arxiv-2603.00491».pamExtendedObj`,
  `Papers.«arxiv-2603.00491».pamExtendedObj_of_mem_rankConstraintSet`,
  `Papers.«arxiv-2603.00491».pamExtendedObj_of_notMem_rankConstraintSet`.
- `Papers.«arxiv-2603.00491».IsWSubproblemUpdate`, `Papers.«arxiv-2603.00491».IsZSubproblemUpdate`,
  `Papers.«arxiv-2603.00491».IsBSubproblemUpdate`, `Papers.«arxiv-2603.00491».IsPAMSequence`.
- `Papers.«arxiv-2603.00491».isWSubproblemUpdate_iff`,
  `Papers.«arxiv-2603.00491».wSubproblemSmoothObj`, `Papers.«arxiv-2603.00491».wSubproblemGrad`,
  `Papers.«arxiv-2603.00491».hasDerivAt_wSubproblemSmoothObj`,
  `Papers.«arxiv-2603.00491».hasGradientAt_wSubproblemSmoothObj`,
  `Papers.«arxiv-2603.00491».hasGradientAt_wSubproblemSmoothObj_self`,
  `Papers.«arxiv-2603.00491».pam_w_descent_of_mem_rankConstraintProjSet`,
  `Papers.«arxiv-2603.00491».exists_isWSubproblemUpdate`,
  `Papers.«arxiv-2603.00491».exists_isPAMSequence`.
- `Papers.«arxiv-2603.00491».isZSubproblemUpdate_iff_mem_heavisideProxSet`,
  `Papers.«arxiv-2603.00491».heavisideProx_isZSubproblemUpdate`,
  `Papers.«arxiv-2603.00491».isBSubproblemUpdate_iff_eq`,
  `Papers.«arxiv-2603.00491».bSubproblemUpdate_eq`.
- `Papers.«arxiv-2603.00491».pam_w_descent`, `Papers.«arxiv-2603.00491».pam_z_descent`,
  `Papers.«arxiv-2603.00491».pam_b_descent`,
  `Papers.«arxiv-2603.00491».pam_sufficient_decrease_min`,
  `Papers.«arxiv-2603.00491».pam_sufficient_decrease`,
  `Papers.«arxiv-2603.00491».pamExtendedObj_sufficient_decrease_min`,
  `Papers.«arxiv-2603.00491».pamExtendedObj_sufficient_decrease`,
  `Papers.«arxiv-2603.00491».pamPenaltyObj_antitone`,
  `Papers.«arxiv-2603.00491».sum_pam_step_sq_le`,
  `Papers.«arxiv-2603.00491».summable_pam_step_sq`,
  `Papers.«arxiv-2603.00491».tendsto_pam_step_sq_zero`.

## Source correspondence

- `\label{Alg}`, `\eqref{P}`, `\eqref{sub-W}`, `\eqref{sub-z}`
  (`manuscript.tex`, lines 611–700): PAM alternating scheme and
  closed-form subproblem reductions.
- `\label{C2}`, `\eqref{ccc}` (`manuscript.tex`, lines 705–738):
  Theorem 3 (sufficient decrease of the PAM objective sequence).

## Formalization notes

Two minor typographical slips in `manuscript.tex` are resolved
directly: (1) lines 674–684 write $\sigma + \tau_2$ in place of $2\sigma + \tau_2$ in the
$\mathbf{z}$-subproblem rescaling, and (2) line 737 writes $\max\{\tau_1, \tau_2, \tau_3\}$ in
place of $\min\{\tau_1, \tau_2, \tau_3\}$ in the proof of Theorem 3 (`\label{C2}`).
-/

@[expose] public section

namespace Papers.arxiv_2603_00491

open Filter Set Topology
open scoped InnerProductSpace Matrix

/-! ### 1. Penalty and Extended-Real Objectives (`\eqref{P}`) -/

section PenaltyObjectives

/-- Penalty objective $f(\mathbf{W}, \mathbf{z}, b) = \frac{1}{2}\|\mathbf{W}\|_{\mathrm{F}}^2 +
\beta \|\mathbf{z}_+\|_0 + \sigma \|\mathbf{z} - \mathbf{1} + \mathscr{A}(\mathbf{W}) +
b\mathbf{y}\|^2$ of problem `\eqref{P}`. -/
noncomputable def pamPenaltyObj {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β σ : ℝ) (W : Matrix (Fin p) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (b : ℝ) : ℝ :=
  (1 / 2) * Matrix.matrixFrobNorm W ^ 2 + β * heavisideLoss z +
    σ * ‖z - allOnesVec m + sampleMeasurementOp X y W + b • y‖ ^ 2

/-- Nonnegativity of `pamPenaltyObj` when $\beta \ge 0$ and $\sigma \ge 0$. -/
theorem pamPenaltyObj_nonneg {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {β σ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ)
    (W : Matrix (Fin p) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    0 ≤ pamPenaltyObj X y β σ W z b := by
  rw [pamPenaltyObj]
  have h1 : 0 ≤ (1 / 2) * Matrix.matrixFrobNorm W ^ 2 := by positivity
  have h2 : 0 ≤ β * heavisideLoss z := mul_nonneg hβ (heavisideLoss_nonneg z)
  have h3 : 0 ≤ σ * ‖z - allOnesVec m + sampleMeasurementOp X y W + b • y‖ ^ 2 := by positivity
  linarith

/-- On $\mathbf{z} = \mathbf{1} - \mathscr{A}(\mathbf{W}) - b\mathbf{y}$, `pamPenaltyObj`
coincides with `hlSmmObj2`. -/
theorem pamPenaltyObj_eq_hlSmmObj2_of_eq {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β σ : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) (b : ℝ) :
    pamPenaltyObj X y β σ W (allOnesVec m - sampleMeasurementOp X y W - b • y) b =
      hlSmmObj2 β W (allOnesVec m - sampleMeasurementOp X y W - b • y) := by
  have hres : allOnesVec m - sampleMeasurementOp X y W - b • y - allOnesVec m +
      sampleMeasurementOp X y W + b • y = 0 := by abel
  rw [pamPenaltyObj, hres, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, hlSmmObj2_def]

/-- Extended-real objective $g(\mathbf{W}, \mathbf{z}, b) = f(\mathbf{W}, \mathbf{z}, b) +
\Phi(\mathbf{W})$ incorporating the indicator $\Phi$ of $\mathcal{R}$. -/
noncomputable def pamExtendedObj {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β σ : ℝ) (W : Matrix (Fin p) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (b : ℝ) : EReal :=
  (pamPenaltyObj X y β σ W z b : EReal) +
    VariationalAnalysis.charIndicator (rankConstraintSet p q r) W

/-- On $\mathbf{W} \in \mathcal{R}$, `pamExtendedObj` reduces to `(pamPenaltyObj ... : EReal)`. -/
theorem pamExtendedObj_of_mem_rankConstraintSet {p q m r : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m)) (β σ : ℝ)
    {W : Matrix (Fin p) (Fin q) ℝ} (hW : W ∈ rankConstraintSet p q r)
    (z : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    pamExtendedObj X y r β σ W z b = (pamPenaltyObj X y β σ W z b : EReal) := by
  simp [pamExtendedObj, hW]

/-- Outside $\mathcal{R}$, `pamExtendedObj` equals $+\infty$. -/
theorem pamExtendedObj_of_notMem_rankConstraintSet {p q m r : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m)) (β σ : ℝ)
    {W : Matrix (Fin p) (Fin q) ℝ} (hW : W ∉ rankConstraintSet p q r)
    (z : EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    pamExtendedObj X y r β σ W z b = ⊤ := by
  simp [pamExtendedObj, hW]

end PenaltyObjectives

/-! ### 2. PAM Algorithm Subproblem Predicates (`\label{Alg}`) -/

section PAMUpdates

/-- Step 1 of Algorithm `\label{Alg}`: `Wnext` minimizes
$f(\mathbf{W}, \mathbf{z}^k, b^k) + \frac{\tau_1}{2}\|\mathbf{W} - \mathbf{W}^k\|_{\mathrm{F}}^2$
over $\mathbf{W} \in \mathcal{R}$. -/
def IsWSubproblemUpdate {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β σ τ₁ : ℝ) (Wk : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) (Wnext : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  Wnext ∈ rankConstraintSet p q r ∧
    ∀ W ∈ rankConstraintSet p q r,
      pamPenaltyObj X y β σ Wnext zk bk + (τ₁ / 2) * Matrix.matrixFrobNorm (Wnext - Wk) ^ 2 ≤
        pamPenaltyObj X y β σ W zk bk + (τ₁ / 2) * Matrix.matrixFrobNorm (W - Wk) ^ 2

/-- Step 2 of Algorithm `\label{Alg}`: `znext` minimizes
$f(\mathbf{W}^{k+1}, \mathbf{z}, b^k) + \frac{\tau_2}{2}\|\mathbf{z} - \mathbf{z}^k\|^2$ over
$\mathbf{z} \in \mathbb{R}^m$. -/
def IsZSubproblemUpdate {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β σ τ₂ : ℝ) (Wnext : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) (znext : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin m),
    pamPenaltyObj X y β σ Wnext znext bk + (τ₂ / 2) * ‖znext - zk‖ ^ 2 ≤
      pamPenaltyObj X y β σ Wnext z bk + (τ₂ / 2) * ‖z - zk‖ ^ 2

/-- Step 3 of Algorithm `\label{Alg}`: `bnext` minimizes
$f(\mathbf{W}^{k+1}, \mathbf{z}^{k+1}, b) + \frac{\tau_3}{2}(b - b^k)^2$ over $b \in \mathbb{R}$. -/
def IsBSubproblemUpdate {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β σ τ₃ : ℝ) (Wnext : Matrix (Fin p) (Fin q) ℝ)
    (znext : EuclideanSpace ℝ (Fin m)) (bk bnext : ℝ) : Prop :=
  ∀ b : ℝ,
    pamPenaltyObj X y β σ Wnext znext bnext + (τ₃ / 2) * (bnext - bk) ^ 2 ≤
      pamPenaltyObj X y β σ Wnext znext b + (τ₃ / 2) * (b - bk) ^ 2

/-- Predicate that `(W k, z k, b k)` is generated by Algorithm `\label{Alg}`. -/
def IsPAMSequence {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β σ τ₁ τ₂ τ₃ : ℝ)
    (W : ℕ → Matrix (Fin p) (Fin q) ℝ) (z : ℕ → EuclideanSpace ℝ (Fin m)) (b : ℕ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsWSubproblemUpdate X y r β σ τ₁ (W k) (z k) (b k) (W (k + 1)) ∧
    IsZSubproblemUpdate X y β σ τ₂ (W (k + 1)) (z k) (b k) (z (k + 1)) ∧
    IsBSubproblemUpdate X y β σ τ₃ (W (k + 1)) (z (k + 1)) (b k) (b (k + 1))

end PAMUpdates

/-! ### 3. Closed-Form Subproblem Reductions (`\eqref{sub-W}`, `\eqref{sub-z}`) -/

section SubproblemReductions

/-- Smooth objective $h(\mathbf{W}) = \frac{1}{2}\|\mathbf{W}\|_{\mathrm{F}}^2 + \sigma
\|\mathbf{z}^k - \mathbf{1} + \mathscr{A}(\mathbf{W}) + b^k\mathbf{y}\|^2 + \frac{\tau_1}{2}
\|\mathbf{W} - \mathbf{W}^k\|_{\mathrm{F}}^2$ of `\eqref{sub-W}`. -/
noncomputable def wSubproblemSmoothObj {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (σ τ₁ : ℝ) (Wk : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  (1 / 2) * Matrix.matrixFrobNorm W ^ 2 +
    σ * ‖zk - allOnesVec m + sampleMeasurementOp X y W + bk • y‖ ^ 2 +
    (τ₁ / 2) * Matrix.matrixFrobNorm (W - Wk) ^ 2

/-- Reduction of the $\mathbf{W}$-subproblem to `\eqref{sub-W}` after canceling
$\beta \|\mathbf{z}^k_+\|_0$. -/
theorem isWSubproblemUpdate_iff {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (r : ℕ) (β σ τ₁ : ℝ) (Wk : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) (Wnext : Matrix (Fin p) (Fin q) ℝ) :
    IsWSubproblemUpdate X y r β σ τ₁ Wk zk bk Wnext ↔
      Wnext ∈ rankConstraintSet p q r ∧
        ∀ W ∈ rankConstraintSet p q r,
          wSubproblemSmoothObj X y σ τ₁ Wk zk bk Wnext ≤
            wSubproblemSmoothObj X y σ τ₁ Wk zk bk W := by
  simp only [IsWSubproblemUpdate, wSubproblemSmoothObj, pamPenaltyObj]
  exact and_congr_right fun _ ↦ forall₂_congr fun W _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Frobenius gradient $\nabla h(\mathbf{W}) = \mathbf{W} + 2\sigma \sum_{i=1}^m y_i (z^k_i - 1 +
y_i \langle \mathbf{W}, \mathbf{X}_i \rangle + b^k y_i)\mathbf{X}_i + \tau_1(\mathbf{W} -
\mathbf{W}^k)$ of `wSubproblemSmoothObj`. -/
def wSubproblemGrad {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (σ τ₁ : ℝ) (Wk : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  W + (2 * σ) • ∑ i : Fin m,
    (y i * (zk i - 1 + y i * Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) + bk * y i)) • X i +
    τ₁ • (W - Wk)

/-- At $\mathbf{W} = \mathbf{W}^k$, `wSubproblemGrad` reduces to the exact expression in line 665
of the manuscript. -/
theorem wSubproblemGrad_self {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (σ τ₁ : ℝ) (Wk : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) :
    wSubproblemGrad X y σ τ₁ Wk zk bk Wk = Wk + (2 * σ) • ∑ i : Fin m,
      (y i * (zk i - 1 + y i * Matrix.frobeniusBilin (Fin p) (Fin q) Wk (X i) + bk * y i)) •
        X i := by
  simp [wSubproblemGrad]

private noncomputable def wSubproblemQuad {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (σ τ₁ : ℝ) (H : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ((1 + τ₁) / 2) * Matrix.matrixFrobNorm H ^ 2 + σ * ‖sampleMeasurementOp X y H‖ ^ 2

private lemma wSubproblemSmoothObj_add {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (σ τ₁ : ℝ) (Wk : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) (W H : Matrix (Fin p) (Fin q) ℝ) :
    wSubproblemSmoothObj X y σ τ₁ Wk zk bk (W + H) =
      wSubproblemSmoothObj X y σ τ₁ Wk zk bk W +
        Matrix.frobeniusBilin (Fin p) (Fin q) (wSubproblemGrad X y σ τ₁ Wk zk bk W) H +
        wSubproblemQuad X y σ τ₁ H := by
  open scoped Matrix.Norms.Frobenius in
  let r : EuclideanSpace ℝ (Fin m) := zk - allOnesVec m + sampleMeasurementOp X y W + bk • y
  have h1 : Matrix.matrixFrobNorm (W + H) ^ 2 = Matrix.matrixFrobNorm W ^ 2 +
      2 * Matrix.frobeniusBilin (Fin p) (Fin q) W H + Matrix.matrixFrobNorm H ^ 2 := by
    rw [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm,
      Matrix.matrixFrobNorm_eq_frobenius_norm, norm_add_sq_real,
      Matrix.frobenius_real_inner_eq_sum_mul]; rfl
  have h2_vec : zk - allOnesVec m + sampleMeasurementOp X y (W + H) + bk • y =
      r + sampleMeasurementOp X y H := by rw [map_add]; dsimp [r]; abel
  have h2_inner : ⟪r, sampleMeasurementOp X y H⟫_ℝ = Matrix.frobeniusBilin (Fin p) (Fin q)
      (∑ i : Fin m, (y i * (zk i - 1 + y i * Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) +
        bk * y i)) • X i) H := by
    rw [PiLp.inner_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, sampleMeasurementOp_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, Matrix.frobeniusBilin_symm]
    have hri : r i = zk i - 1 + y i * Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) + bk * y i := by
      simp [r]
    rw [hri]; ring
  have h3 : Matrix.matrixFrobNorm (W + H - Wk) ^ 2 = Matrix.matrixFrobNorm (W - Wk) ^ 2 +
      2 * Matrix.frobeniusBilin (Fin p) (Fin q) (W - Wk) H + Matrix.matrixFrobNorm H ^ 2 := by
    rw [show W + H - Wk = (W - Wk) + H by abel, Matrix.matrixFrobNorm_eq_frobenius_norm,
      Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm,
      norm_add_sq_real, Matrix.frobenius_real_inner_eq_sum_mul]; rfl
  have hgrad : Matrix.frobeniusBilin (Fin p) (Fin q) (wSubproblemGrad X y σ τ₁ Wk zk bk W) H =
      Matrix.frobeniusBilin (Fin p) (Fin q) W H + (2 * σ) * Matrix.frobeniusBilin (Fin p) (Fin q)
        (∑ i : Fin m, (y i * (zk i - 1 + y i * Matrix.frobeniusBilin (Fin p) (Fin q) W (X i) +
          bk * y i)) • X i) H + τ₁ * Matrix.frobeniusBilin (Fin p) (Fin q) (W - Wk) H := by
    simp [wSubproblemGrad, map_add, map_smul, smul_eq_mul]
  rw [wSubproblemSmoothObj, wSubproblemSmoothObj, wSubproblemQuad, h1, h2_vec,
    norm_add_sq_real, h2_inner, h3, hgrad]
  dsimp [r]; ring

/-- Directional derivative of `wSubproblemSmoothObj`:
$\left.\frac{d}{dt}\right|_{t=0} h(\mathbf{W} + t\mathbf{H}) = \langle \nabla h(\mathbf{W}),
\mathbf{H} \rangle_{\mathrm{F}}$. -/
theorem hasDerivAt_wSubproblemSmoothObj {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (σ τ₁ : ℝ) (Wk : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) (W H : Matrix (Fin p) (Fin q) ℝ) :
    HasDerivAt (fun t : ℝ ↦ wSubproblemSmoothObj X y σ τ₁ Wk zk bk (W + t • H))
      (Matrix.frobeniusBilin (Fin p) (Fin q) (wSubproblemGrad X y σ τ₁ Wk zk bk W) H) 0 := by
  have hpoly : (fun t : ℝ ↦ wSubproblemSmoothObj X y σ τ₁ Wk zk bk (W + t • H)) =
      fun t : ℝ ↦ wSubproblemSmoothObj X y σ τ₁ Wk zk bk W +
        t * Matrix.frobeniusBilin (Fin p) (Fin q) (wSubproblemGrad X y σ τ₁ Wk zk bk W) H +
        t ^ 2 * wSubproblemQuad X y σ τ₁ H := by
    ext t; rw [wSubproblemSmoothObj_add, map_smul, smul_eq_mul]
    simp only [wSubproblemQuad, Matrix.matrixFrobNorm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      map_smul, norm_smul]; ring
  rw [hpoly]
  have hd1 : HasDerivAt (fun t : ℝ ↦ wSubproblemSmoothObj X y σ τ₁ Wk zk bk W +
      t * Matrix.frobeniusBilin (Fin p) (Fin q) (wSubproblemGrad X y σ τ₁ Wk zk bk W) H)
      (0 + 1 * Matrix.frobeniusBilin (Fin p) (Fin q) (wSubproblemGrad X y σ τ₁ Wk zk bk W) H) 0 :=
    (hasDerivAt_const 0 _).add ((hasDerivAt_id 0).mul_const _)
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * wSubproblemQuad X y σ τ₁ H)
      (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * wSubproblemQuad X y σ τ₁ H) 0 :=
    (hasDerivAt_pow 2 0).mul_const _
  convert hd1.add hd2 using 1; ring

private lemma hasGradientAt_of_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g x : E} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y : E, |f y - f x - ⟪g, y - x⟫_ℝ| ≤ C * ‖y - x‖ ^ 2) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε (by positivity : 0 < C + 1))] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
  calc |f y - f x - ⟪g, y - x⟫_ℝ| ≤ C * ‖y - x‖ ^ 2 := hbound y
    _ = (C * ‖y - x‖) * ‖y - x‖ := by ring
    _ ≤ ((C + 1) * (ε / (C + 1))) * ‖y - x‖ := by gcongr; linarith [norm_nonneg (y - x)]
    _ = ε * ‖y - x‖ := by field_simp

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius gradient of `wSubproblemSmoothObj` at any $\mathbf{W} \in \mathbb{R}^{p \times
q}$ with respect to the Frobenius inner product (`Matrix.Norms.Frobenius`). -/
theorem hasGradientAt_wSubproblemSmoothObj {p q m : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (σ τ₁ : ℝ) (Wk : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) (W : Matrix (Fin p) (Fin q) ℝ) :
    HasGradientAt (wSubproblemSmoothObj X y σ τ₁ Wk zk bk)
      (wSubproblemGrad X y σ τ₁ Wk zk bk W) W := by
  let M : ℝ := ∑ i : Fin m, y i ^ 2 * ‖X i‖ ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ by positivity
  refine hasGradientAt_of_bound (C := |1 + τ₁| / 2 + |σ| * M) (by positivity) fun W' ↦ ?_
  let H : Matrix (Fin p) (Fin q) ℝ := W' - W
  have hrem : wSubproblemSmoothObj X y σ τ₁ Wk zk bk W' -
      wSubproblemSmoothObj X y σ τ₁ Wk zk bk W -
      ⟪wSubproblemGrad X y σ τ₁ Wk zk bk W, W' - W⟫_ℝ = wSubproblemQuad X y σ τ₁ H := by
    rw [show W' = W + H from (add_sub_cancel W W').symm, add_sub_cancel_left,
      wSubproblemSmoothObj_add, Matrix.frobenius_real_inner_eq_sum_mul]
    change _ + Matrix.frobeniusBilin (Fin p) (Fin q) _ H + _ - _ -
      Matrix.frobeniusBilin (Fin p) (Fin q) _ H = _; ring
  have hA_sq : ‖sampleMeasurementOp X y H‖ ^ 2 ≤ M * ‖H‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sampleMeasurementOp_apply, mul_pow]
    have hcs : Matrix.frobeniusBilin (Fin p) (Fin q) H (X i) ^ 2 ≤ ‖H‖ ^ 2 * ‖X i‖ ^ 2 := by
      rw [show Matrix.frobeniusBilin (Fin p) (Fin q) H (X i) = ⟪H, X i⟫_ℝ by
        rw [Matrix.frobenius_real_inner_eq_sum_mul]; rfl, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm H (X i)) 2).trans_eq
        (mul_pow _ _ 2)
    calc y i ^ 2 * Matrix.frobeniusBilin (Fin p) (Fin q) H (X i) ^ 2
        ≤ y i ^ 2 * (‖H‖ ^ 2 * ‖X i‖ ^ 2) := by gcongr
      _ = y i ^ 2 * ‖X i‖ ^ 2 * ‖H‖ ^ 2 := by ring
  rw [hrem]; dsimp [wSubproblemQuad, M]
  calc |((1 + τ₁) / 2) * Matrix.matrixFrobNorm H ^ 2 + σ * ‖sampleMeasurementOp X y H‖ ^ 2|
      ≤ |((1 + τ₁) / 2) * Matrix.matrixFrobNorm H ^ 2| +
          |σ * ‖sampleMeasurementOp X y H‖ ^ 2| := abs_add_le _ _
    _ = (|1 + τ₁| / 2) * ‖H‖ ^ 2 + |σ| * ‖sampleMeasurementOp X y H‖ ^ 2 := by
          rw [abs_mul, abs_div, abs_two, abs_mul,
            abs_of_nonneg (sq_nonneg (Matrix.matrixFrobNorm H)),
            abs_of_nonneg (sq_nonneg ‖sampleMeasurementOp X y H‖),
            Matrix.matrixFrobNorm_eq_frobenius_norm]
    _ ≤ (|1 + τ₁| / 2) * ‖H‖ ^ 2 + |σ| * (M * ‖H‖ ^ 2) := by gcongr
    _ = (|1 + τ₁| / 2 + |σ| * M) * ‖H‖ ^ 2 := by ring

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius gradient of `wSubproblemSmoothObj` evaluated at $\mathbf{W} = \mathbf{W}^k$
(line 665 of the manuscript). -/
theorem hasGradientAt_wSubproblemSmoothObj_self {p q m : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m)) (σ τ₁ : ℝ)
    (Wk : Matrix (Fin p) (Fin q) ℝ) (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) :
    HasGradientAt (wSubproblemSmoothObj X y σ τ₁ Wk zk bk)
      (Wk + (2 * σ) • ∑ i : Fin m,
        (y i * (zk i - 1 + y i * Matrix.frobeniusBilin (Fin p) (Fin q) Wk (X i) + bk * y i)) •
          X i) Wk :=
  wSubproblemGrad_self X y σ τ₁ Wk zk bk ▸
    hasGradientAt_wSubproblemSmoothObj X y σ τ₁ Wk zk bk Wk

/-- **Projected-gradient $\mathbf{W}$-block descent (line 663)**: for $\sigma \ge 0$, $\tau_1 > 0$,
$\mathbf{W}^k \in \mathcal{R}$, and stepsize
$0 < \alpha \le (1 + \tau_1 + 2\sigma \sum_{i=1}^m y_i^2 \|\mathbf{X}_i\|_{\mathrm{F}}^2)^{-1}$,
any rank-$r$ projection $\mathbf{W}^{k+1} \in \Pi_{\mathcal{R}}(\mathbf{W}^k - \alpha \nabla
h(\mathbf{W}^k))$ achieves the exact $\mathbf{W}$-block descent inequality
$f(\mathbf{W}^{k+1}, \mathbf{z}^k, b^k) + \frac{\tau_1}{2}\|\mathbf{W}^{k+1} -
\mathbf{W}^k\|_{\mathrm{F}}^2 \le f(\mathbf{W}^k, \mathbf{z}^k, b^k)$. -/
theorem pam_w_descent_of_mem_rankConstraintProjSet {p q m r : ℕ}
    {X : Fin m → Matrix (Fin p) (Fin q) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {β σ τ₁ α : ℝ} (hσ : 0 ≤ σ) (hτ₁ : 0 < τ₁) (hα : 0 < α)
    (hα_le : α ≤ (1 + τ₁ + 2 * σ * ∑ i : Fin m, y i ^ 2 * Matrix.matrixFrobNorm (X i) ^ 2)⁻¹)
    {Wk Wnext : Matrix (Fin p) (Fin q) ℝ} {zk : EuclideanSpace ℝ (Fin m)} {bk : ℝ}
    (hWk : Wk ∈ rankConstraintSet p q r)
    (hproj : Wnext ∈ rankConstraintProjSet r
      (Wk - α • wSubproblemGrad X y σ τ₁ Wk zk bk Wk)) :
    pamPenaltyObj X y β σ Wnext zk bk + (τ₁ / 2) * Matrix.matrixFrobNorm (Wnext - Wk) ^ 2 ≤
      pamPenaltyObj X y β σ Wk zk bk := by
  open scoped Matrix.Norms.Frobenius in
  let g := wSubproblemGrad X y σ τ₁ Wk zk bk Wk
  let H := Wnext - Wk
  let M : ℝ := ∑ i : Fin m, y i ^ 2 * Matrix.matrixFrobNorm (X i) ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ by positivity
  have hL_pos : 0 < 1 + τ₁ + 2 * σ * M := by positivity
  have hL_le : 1 + τ₁ + 2 * σ * M ≤ α⁻¹ :=
    (le_inv_comm₀ hα hL_pos).mp hα_le
  have hproj_sq : Matrix.matrixFrobNorm (H + α • g) ^ 2 ≤
      Matrix.matrixFrobNorm (α • g) ^ 2 := by
    have hle := (mem_rankConstraintProjSet_iff.mp hproj).2 Wk hWk
    have h1 : Wnext - (Wk - α • g) = H + α • g := by dsimp [H]; abel
    have h2 : Wk - (Wk - α • g) = α • g := by abel
    rw [h1, h2] at hle
    exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) hle 2
  have hinner_le : Matrix.frobeniusBilin (Fin p) (Fin q) g H +
      (1 / (2 * α)) * Matrix.matrixFrobNorm H ^ 2 ≤ 0 := by
    have hexp : Matrix.matrixFrobNorm (H + α • g) ^ 2 =
        Matrix.matrixFrobNorm H ^ 2 + 2 * α * Matrix.frobeniusBilin (Fin p) (Fin q) g H +
          Matrix.matrixFrobNorm (α • g) ^ 2 := by
      rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq,
        Matrix.frobeniusBilin_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    have h2α : 0 < 2 * α := by positivity
    rw [hexp] at hproj_sq
    have hmul : (2 * α) * (Matrix.frobeniusBilin (Fin p) (Fin q) g H +
        (1 / (2 * α)) * Matrix.matrixFrobNorm H ^ 2) ≤ 0 := by
      have hcancel : (2 * α) * ((1 / (2 * α)) * Matrix.matrixFrobNorm H ^ 2) =
          Matrix.matrixFrobNorm H ^ 2 := by field_simp [h2α.ne']
      linarith
    exact nonpos_of_mul_nonpos_right hmul h2α
  have hA_sq : ‖sampleMeasurementOp X y H‖ ^ 2 ≤ M * Matrix.matrixFrobNorm H ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sampleMeasurementOp_apply, mul_pow, Matrix.matrixFrobNorm_eq_frobenius_norm,
      Matrix.matrixFrobNorm_eq_frobenius_norm]
    have hcs : Matrix.frobeniusBilin (Fin p) (Fin q) H (X i) ^ 2 ≤ ‖H‖ ^ 2 * ‖X i‖ ^ 2 := by
      rw [show Matrix.frobeniusBilin (Fin p) (Fin q) H (X i) = ⟪H, X i⟫_ℝ by
        rw [Matrix.frobenius_real_inner_eq_sum_mul]; rfl, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm H (X i)) 2).trans_eq
        (mul_pow _ _ 2)
    calc y i ^ 2 * Matrix.frobeniusBilin (Fin p) (Fin q) H (X i) ^ 2
        ≤ y i ^ 2 * (‖H‖ ^ 2 * ‖X i‖ ^ 2) := by gcongr
      _ = y i ^ 2 * ‖X i‖ ^ 2 * ‖H‖ ^ 2 := by ring
  have hsmooth : wSubproblemSmoothObj X y σ τ₁ Wk zk bk Wnext ≤
      wSubproblemSmoothObj X y σ τ₁ Wk zk bk Wk := by
    have hadd := wSubproblemSmoothObj_add X y σ τ₁ Wk zk bk Wk H
    rw [show Wk + H = Wnext by dsimp [H]; abel] at hadd
    rw [hadd]; dsimp only [wSubproblemQuad]
    have hquad_le : ((1 + τ₁) / 2) * Matrix.matrixFrobNorm H ^ 2 +
        σ * ‖sampleMeasurementOp X y H‖ ^ 2 ≤ (1 / (2 * α)) * Matrix.matrixFrobNorm H ^ 2 := by
      have h1 : σ * ‖sampleMeasurementOp X y H‖ ^ 2 ≤
          σ * (M * Matrix.matrixFrobNorm H ^ 2) := mul_le_mul_of_nonneg_left hA_sq hσ
      have h2 : (1 + τ₁ + 2 * σ * M) / 2 ≤ 1 / (2 * α) := by
        have : 1 / (2 * α) = α⁻¹ / 2 := by field_simp [hα.ne']
        rw [this]; exact div_le_div_of_nonneg_right hL_le two_pos.le
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Matrix.matrixFrobNorm H))
      linarith
    have hlin : Matrix.frobeniusBilin (Fin p) (Fin q)
        (wSubproblemGrad X y σ τ₁ Wk zk bk Wk) H +
        (1 / (2 * α)) * Matrix.matrixFrobNorm H ^ 2 ≤ 0 := hinner_le
    linarith
  simp only [wSubproblemSmoothObj, pamPenaltyObj, sub_self, Matrix.matrixFrobNorm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero] at hsmooth ⊢
  linarith

/-- Non-vacuity of the $\mathbf{W}$-subproblem in Algorithm 1 (`\label{Alg}`): for $\sigma \ge 0$
and $\tau_1 \ge 0$, the rank-constrained quadratic subproblem admits a global minimizer
$\mathbf{W}^{k+1} \in \mathcal{R}$. -/
theorem exists_isWSubproblemUpdate {p q m r : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (β : ℝ) {σ τ₁ : ℝ} (hσ : 0 ≤ σ) (hτ₁ : 0 ≤ τ₁)
    (Wk : Matrix (Fin p) (Fin q) ℝ) (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) :
    ∃ Wnext : Matrix (Fin p) (Fin q) ℝ,
      IsWSubproblemUpdate X y r β σ τ₁ Wk zk bk Wnext := by
  open scoped Matrix.Norms.Frobenius in
  let h := wSubproblemSmoothObj X y σ τ₁ Wk zk bk
  let M₀ : ℝ := h 0
  let R : ℝ := Real.sqrt (2 * max M₀ 0) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let K : Set (Matrix (Fin p) (Fin q) ℝ) := rankConstraintSet p q r ∩ Metric.closedBall 0 R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : Matrix (Fin p) (Fin q) ℝ) R).inter_left
      (isClosed_rankConstraintSet p q r)
  have h0K : (0 : Matrix (Fin p) (Fin q) ℝ) ∈ K :=
    ⟨zero_mem_rankConstraintSet p q r, Metric.mem_closedBall_self hR_pos.le⟩
  have hh_cont : Continuous h := by
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact continuous_const.mul (Matrix.continuous_matrixFrobNorm.pow 2)
    · have hlin : Continuous (sampleMeasurementOp X y) :=
        LinearMap.continuous_of_finiteDimensional _
      exact continuous_const.mul
        ((continuous_norm.comp ((continuous_const.add hlin).add continuous_const)).pow 2)
    · exact continuous_const.mul
        ((Matrix.continuous_matrixFrobNorm.comp (continuous_id.sub continuous_const)).pow 2)
  obtain ⟨Wstar, hWstarK, hWstar_min⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩ hh_cont.continuousOn
  refine ⟨Wstar, (isWSubproblemUpdate_iff X y r β σ τ₁ Wk zk bk Wstar).mpr
    ⟨hWstarK.1, fun W hW ↦ ?_⟩⟩
  by_cases hball : W ∈ Metric.closedBall (0 : Matrix (Fin p) (Fin q) ℝ) R
  · exact hWstar_min ⟨hW, hball⟩
  · have hnorm_gt : R < ‖W‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hR_sq : 2 * max M₀ 0 < R ^ 2 := by
      have hsq : Real.sqrt (2 * max M₀ 0) ^ 2 = 2 * max M₀ 0 := Real.sq_sqrt (by positivity)
      dsimp [R]; nlinarith [Real.sqrt_nonneg (2 * max M₀ 0)]
    have hW_sq : 2 * max M₀ 0 < Matrix.matrixFrobNorm W ^ 2 := by
      rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
      exact hR_sq.trans (pow_lt_pow_left₀ hnorm_gt hR_pos.le two_ne_zero)
    have hW_ge : (1 / 2) * Matrix.matrixFrobNorm W ^ 2 ≤ h W := by
      dsimp [h, wSubproblemSmoothObj]
      have h1 : 0 ≤ σ * ‖zk - allOnesVec m + sampleMeasurementOp X y W + bk • y‖ ^ 2 := by
        positivity
      have h2 : 0 ≤ (τ₁ / 2) * Matrix.matrixFrobNorm (W - Wk) ^ 2 := by positivity
      linarith
    have hstar_le0 : h Wstar ≤ M₀ := hWstar_min h0K
    have hM₀_lt : M₀ < h W := by linarith [le_max_left M₀ 0]
    exact hstar_le0.trans hM₀_lt.le

private lemma sq_norm_sub_add_half_sq_norm_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ τ₂ : ℝ} (hs : 2 * σ + τ₂ ≠ 0) (v zk z : E) :
    σ * ‖z - v‖ ^ 2 + (τ₂ / 2) * ‖z - zk‖ ^ 2 = ((2 * σ + τ₂) / 2) *
      ‖z - ((2 * σ / (2 * σ + τ₂)) • v + (τ₂ / (2 * σ + τ₂)) • zk)‖ ^ 2 +
      (σ * τ₂ / (2 * σ + τ₂)) * ‖v - zk‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
    norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_left, inner_smul_right, real_inner_comm zk v]
  simp only [conj_trivial]
  generalize hs_def : 2 * σ + τ₂ = s at hs ⊢
  field_simp [hs]; rw [← hs_def]; ring

/-- Exact equivalence between the $\mathbf{z}$-subproblem `\eqref{sub-z}` and membership in
$\mathrm{Prox}_{\frac{\beta}{2\sigma+\tau_2}\|(\cdot)_+\|_0}
\bigl(\frac{2\sigma}{2\sigma+\tau_2}\mathbf{v} + \frac{\tau_2}{2\sigma+\tau_2}\mathbf{z}^k\bigr)$
with $\mathbf{v} = \mathbf{1} - \mathscr{A}(\mathbf{W}^{k+1}) - b^k\mathbf{y}$. -/
theorem isZSubproblemUpdate_iff_mem_heavisideProxSet {p q m : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {β σ τ₂ : ℝ} (hσ : 0 ≤ σ) (hτ₂ : 0 < τ₂) (Wnext : Matrix (Fin p) (Fin q) ℝ)
    (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) (znext : EuclideanSpace ℝ (Fin m)) :
    IsZSubproblemUpdate X y β σ τ₂ Wnext zk bk znext ↔
      znext ∈ heavisideProxSet (β / (2 * σ + τ₂))
        ((2 * σ / (2 * σ + τ₂)) • (allOnesVec m - sampleMeasurementOp X y Wnext - bk • y) +
          (τ₂ / (2 * σ + τ₂)) • zk) := by
  let v := allOnesVec m - sampleMeasurementOp X y Wnext - bk • y
  have hs : 0 < 2 * σ + τ₂ := by linarith
  let x := (2 * σ / (2 * σ + τ₂)) • v + (τ₂ / (2 * σ + τ₂)) • zk
  have hobj (z : EuclideanSpace ℝ (Fin m)) :
      pamPenaltyObj X y β σ Wnext z bk + (τ₂ / 2) * ‖z - zk‖ ^ 2 =
        (1 / 2) * Matrix.matrixFrobNorm Wnext ^ 2 + (σ * τ₂ / (2 * σ + τ₂)) * ‖v - zk‖ ^ 2 +
          (2 * σ + τ₂) * heavisideProxObj (β / (2 * σ + τ₂)) x z := by
    have hzv : z - allOnesVec m + sampleMeasurementOp X y Wnext + bk • y = z - v := by
      dsimp [v]; abel
    have hquad := sq_norm_sub_add_half_sq_norm_sub hs.ne' v zk z
    rw [pamPenaltyObj, hzv, heavisideProxObj_def]; dsimp [x] at hquad ⊢
    rw [show (1 / 2) * Matrix.matrixFrobNorm Wnext ^ 2 + β * heavisideLoss z + σ * ‖z - v‖ ^ 2 +
        (τ₂ / 2) * ‖z - zk‖ ^ 2 =
      (1 / 2) * Matrix.matrixFrobNorm Wnext ^ 2 +
        (σ * ‖z - v‖ ^ 2 + (τ₂ / 2) * ‖z - zk‖ ^ 2) + β * heavisideLoss z by ring, hquad]
    field_simp [hs.ne']; ring
  rw [IsZSubproblemUpdate, mem_heavisideProxSet_iff]
  refine forall_congr' fun z ↦ ?_
  rw [hobj znext, hobj z]
  exact ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hs, fun h ↦ by nlinarith⟩

/-- For $\beta > 0$, $\sigma \ge 0$, and $\tau_2 > 0$, `heavisideProx` solves `\eqref{sub-z}`. -/
theorem heavisideProx_isZSubproblemUpdate {p q m : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {β σ τ₂ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) (hτ₂ : 0 < τ₂)
    (Wnext : Matrix (Fin p) (Fin q) ℝ) (zk : EuclideanSpace ℝ (Fin m)) (bk : ℝ) :
    IsZSubproblemUpdate X y β σ τ₂ Wnext zk bk
      (heavisideProx (β / (2 * σ + τ₂))
        ((2 * σ / (2 * σ + τ₂)) • (allOnesVec m - sampleMeasurementOp X y Wnext - bk • y) +
          (τ₂ / (2 * σ + τ₂)) • zk)) := by
  rw [isZSubproblemUpdate_iff_mem_heavisideProxSet X y hσ hτ₂]
  exact heavisideProx_mem_heavisideProxSet (div_pos hβ (by linarith)) _

private lemma quad_b_subproblem_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ τ₃ : ℝ} (r y : E) (hD : 2 * σ * ‖y‖ ^ 2 + τ₃ ≠ 0) (bk b : ℝ) :
    let bStar := (τ₃ * bk - 2 * σ * ⟪y, r⟫_ℝ) / (2 * σ * ‖y‖ ^ 2 + τ₃)
    σ * ‖r + b • y‖ ^ 2 + (τ₃ / 2) * (b - bk) ^ 2 =
      ((2 * σ * ‖y‖ ^ 2 + τ₃) / 2) * (b - bStar) ^ 2 +
        (σ * ‖r + bStar • y‖ ^ 2 + (τ₃ / 2) * (bStar - bk) ^ 2) := by
  intro bStar
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_right, inner_smul_right,
    real_inner_comm y r]
  dsimp [bStar]; generalize hD_def : 2 * σ * ‖y‖ ^ 2 + τ₃ = D at hD ⊢
  field_simp [hD]; rw [← hD_def]; ring

/-- Closed-form characterization of the $b$-subproblem update (lines 687–699) for $\sigma \ge 0$
and $\tau_3 > 0$. -/
theorem isBSubproblemUpdate_iff_eq {p q m : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    {σ τ₃ : ℝ} (hσ : 0 ≤ σ) (hτ₃ : 0 < τ₃) (Wnext : Matrix (Fin p) (Fin q) ℝ)
    (znext : EuclideanSpace ℝ (Fin m)) (bk bnext : ℝ) :
    IsBSubproblemUpdate X y β σ τ₃ Wnext znext bk bnext ↔
      bnext = (τ₃ * bk - 2 * σ * ⟪y, znext - allOnesVec m + sampleMeasurementOp X y Wnext⟫_ℝ) /
        (2 * σ * ‖y‖ ^ 2 + τ₃) := by
  let r := znext - allOnesVec m + sampleMeasurementOp X y Wnext
  have hD : 0 < 2 * σ * ‖y‖ ^ 2 + τ₃ := by positivity
  let bStar := (τ₃ * bk - 2 * σ * ⟪y, r⟫_ℝ) / (2 * σ * ‖y‖ ^ 2 + τ₃)
  have hobj (b : ℝ) : pamPenaltyObj X y β σ Wnext znext b + (τ₃ / 2) * (b - bk) ^ 2 =
      (1 / 2) * Matrix.matrixFrobNorm Wnext ^ 2 + β * heavisideLoss znext +
        ((2 * σ * ‖y‖ ^ 2 + τ₃) / 2) * (b - bStar) ^ 2 +
        (σ * ‖r + bStar • y‖ ^ 2 + (τ₃ / 2) * (bStar - bk) ^ 2) := by
    rw [pamPenaltyObj, add_assoc ((1 / 2) * Matrix.matrixFrobNorm Wnext ^ 2 + _),
      quad_b_subproblem_eq r y hD.ne' bk b]
    dsimp [r, bStar]; ring
  rw [IsBSubproblemUpdate]
  refine ⟨fun hb ↦ ?_, fun h b ↦ ?_⟩
  · have hle := hb bStar
    rw [hobj bnext, hobj bStar, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hle
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith) (half_pos hD)) (sq_nonneg _)))
  · rw [h, hobj bStar, hobj b, sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
    have hnonneg : 0 ≤ ((2 * σ * ‖y‖ ^ 2 + τ₃) / 2) * (b - bStar) ^ 2 := by positivity
    linarith

/-- Closed-form formula for any $b$-subproblem minimizer when $\sigma \ge 0$ and $\tau_3 > 0$. -/
theorem bSubproblemUpdate_eq {p q m : ℕ}
    (X : Fin m → Matrix (Fin p) (Fin q) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {β σ τ₃ : ℝ} (hσ : 0 ≤ σ) (hτ₃ : 0 < τ₃) {Wnext : Matrix (Fin p) (Fin q) ℝ}
    {znext : EuclideanSpace ℝ (Fin m)} {bk bnext : ℝ}
    (hb : IsBSubproblemUpdate X y β σ τ₃ Wnext znext bk bnext) :
    bnext = (τ₃ * bk - 2 * σ * ⟪y, znext - allOnesVec m + sampleMeasurementOp X y Wnext⟫_ℝ) /
      (2 * σ * ‖y‖ ^ 2 + τ₃) :=
  (isBSubproblemUpdate_iff_eq X y β hσ hτ₃ Wnext znext bk bnext).mp hb

end SubproblemReductions

/-! ### 4. Sufficient Decrease and Convergence Consequences — Theorem 3 (`\label{C2}`) -/

section ConvergenceAnalysis

/-- Block-descent inequality for the $\mathbf{W}$-subproblem when
$\mathbf{W}^k \in \mathcal{R}$. -/
theorem pam_w_descent {p q m r : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₁ : ℝ} {Wk : Matrix (Fin p) (Fin q) ℝ}
    {zk : EuclideanSpace ℝ (Fin m)} {bk : ℝ} {Wnext : Matrix (Fin p) (Fin q) ℝ}
    (hW : IsWSubproblemUpdate X y r β σ τ₁ Wk zk bk Wnext) (hWk : Wk ∈ rankConstraintSet p q r) :
    pamPenaltyObj X y β σ Wnext zk bk + (τ₁ / 2) * Matrix.matrixFrobNorm (Wnext - Wk) ^ 2 ≤
      pamPenaltyObj X y β σ Wk zk bk := by
  simpa [sub_self] using hW.2 Wk hWk

/-- Block-descent inequality for the $\mathbf{z}$-subproblem (line 733). -/
theorem pam_z_descent {p q m : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₂ : ℝ} {Wnext : Matrix (Fin p) (Fin q) ℝ}
    {zk : EuclideanSpace ℝ (Fin m)} {bk : ℝ} {znext : EuclideanSpace ℝ (Fin m)}
    (hz : IsZSubproblemUpdate X y β σ τ₂ Wnext zk bk znext) :
    pamPenaltyObj X y β σ Wnext znext bk + (τ₂ / 2) * ‖znext - zk‖ ^ 2 ≤
      pamPenaltyObj X y β σ Wnext zk bk := by
  simpa [sub_self] using hz zk

/-- Block-descent inequality for the $b$-subproblem (line 734). -/
theorem pam_b_descent {p q m : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₃ : ℝ} {Wnext : Matrix (Fin p) (Fin q) ℝ}
    {znext : EuclideanSpace ℝ (Fin m)} {bk bnext : ℝ}
    (hb : IsBSubproblemUpdate X y β σ τ₃ Wnext znext bk bnext) :
    pamPenaltyObj X y β σ Wnext znext bnext + (τ₃ / 2) * (bnext - bk) ^ 2 ≤
      pamPenaltyObj X y β σ Wnext znext bk := by
  simpa [sub_self] using hb bk

/-- Rank feasibility invariance along any PAM sequence starting from
$\mathbf{W}^0 \in \mathcal{R}$. -/
theorem pam_mem_rankConstraintSet {p q m r : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₁ τ₂ τ₃ : ℝ} {W : ℕ → Matrix (Fin p) (Fin q) ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin m)} {b : ℕ → ℝ}
    (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b) (hW0 : W 0 ∈ rankConstraintSet p q r)
    (k : ℕ) : W k ∈ rankConstraintSet p q r := by
  cases k with | zero => exact hW0 | succ n => exact (hseq n).1.1

/-- Along any PAM sequence with $\mathbf{W}^0 \in \mathcal{R}$, `pamExtendedObj` equals
`(pamPenaltyObj ... : EReal)` at every iteration $k$. -/
theorem pamExtendedObj_eq_coe_of_isPAMSequence {p q m r : ℕ}
    {X : Fin m → Matrix (Fin p) (Fin q) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {β σ τ₁ τ₂ τ₃ : ℝ} {W : ℕ → Matrix (Fin p) (Fin q) ℝ} {z : ℕ → EuclideanSpace ℝ (Fin m)}
    {b : ℕ → ℝ} (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b)
    (hW0 : W 0 ∈ rankConstraintSet p q r) (k : ℕ) :
    pamExtendedObj X y r β σ (W k) (z k) (b k) =
      (pamPenaltyObj X y β σ (W k) (z k) (b k) : EReal) :=
  pamExtendedObj_of_mem_rankConstraintSet X y β σ (pam_mem_rankConstraintSet hseq hW0 k) _ _

/-- Quantitative sufficient decrease of `pamPenaltyObj` with rate
$\tau = \min\{\tau_1, \tau_2, \tau_3\}$. -/
theorem pam_sufficient_decrease_min {p q m r : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₁ τ₂ τ₃ : ℝ} {W : ℕ → Matrix (Fin p) (Fin q) ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin m)} {b : ℕ → ℝ}
    (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b) (hW0 : W 0 ∈ rankConstraintSet p q r)
    (k : ℕ) :
    (min τ₁ (min τ₂ τ₃) / 2) * (Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 +
      ‖z (k + 1) - z k‖ ^ 2 + (b (k + 1) - b k) ^ 2) ≤
    pamPenaltyObj X y β σ (W k) (z k) (b k) -
      pamPenaltyObj X y β σ (W (k + 1)) (z (k + 1)) (b (k + 1)) := by
  rcases hseq k with ⟨hWk, hzk, hbk⟩
  have h1 := pam_w_descent hWk (pam_mem_rankConstraintSet hseq hW0 k)
  have h2 := pam_z_descent hzk
  have h3 := pam_b_descent hbk
  let τ := min τ₁ (min τ₂ τ₃)
  have hm1 : (τ / 2) * Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 ≤
      (τ₁ / 2) * Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
      (sq_nonneg _)
  have hm2 : (τ / 2) * ‖z (k + 1) - z k‖ ^ 2 ≤ (τ₂ / 2) * ‖z (k + 1) - z k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) two_pos.le)
      (sq_nonneg _)
  have hm3 : (τ / 2) * (b (k + 1) - b k) ^ 2 ≤ (τ₃ / 2) * (b (k + 1) - b k) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) two_pos.le)
      (sq_nonneg _)
  linarith

/-- **Theorem 3 (`\label{C2}`)**: for any sequence $\{(\mathbf{W}^k, \mathbf{z}^k, b^k)\}$
generated by Algorithm `\label{Alg}` with $\tau_1, \tau_2, \tau_3 > 0$ and
$\mathbf{W}^0 \in \mathcal{R}$, there exists $\tau > 0$ satisfying `\eqref{ccc}`. -/
theorem pam_sufficient_decrease {p q m r : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₁ τ₂ τ₃ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hτ₃ : 0 < τ₃) {W : ℕ → Matrix (Fin p) (Fin q) ℝ} {z : ℕ → EuclideanSpace ℝ (Fin m)}
    {b : ℕ → ℝ} (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b)
    (hW0 : W 0 ∈ rankConstraintSet p q r) :
    ∃ τ > (0 : ℝ), ∀ k : ℕ, (τ / 2) * (Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 +
      ‖z (k + 1) - z k‖ ^ 2 + (b (k + 1) - b k) ^ 2) ≤
    pamPenaltyObj X y β σ (W k) (z k) (b k) -
      pamPenaltyObj X y β σ (W (k + 1)) (z (k + 1)) (b (k + 1)) :=
  ⟨min τ₁ (min τ₂ τ₃), lt_min hτ₁ (lt_min hτ₂ hτ₃),
    fun k ↦ pam_sufficient_decrease_min hseq hW0 k⟩

/-- **Extended-real quantitative sufficient decrease (Theorem 3, `\label{C2}`, `\eqref{ccc}`)**:
directly for $g(\mathbf{W}, \mathbf{z}, b) = f(\mathbf{W}, \mathbf{z}, b) + \Phi(\mathbf{W})$
(`pamExtendedObj`) with rate $\tau = \min\{\tau_1, \tau_2, \tau_3\}$ and **no** assumption on
$\mathbf{W}^0 \in \mathcal{R}$ (for $k = 0$ with $\mathbf{W}^0 \notin \mathcal{R}$, the right-hand
side is $\top - c = \top$). -/
theorem pamExtendedObj_sufficient_decrease_min {p q m r : ℕ}
    {X : Fin m → Matrix (Fin p) (Fin q) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {β σ τ₁ τ₂ τ₃ : ℝ} {W : ℕ → Matrix (Fin p) (Fin q) ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin m)} {b : ℕ → ℝ}
    (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b) (k : ℕ) :
    (((min τ₁ (min τ₂ τ₃) / 2) * (Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 +
        ‖z (k + 1) - z k‖ ^ 2 + (b (k + 1) - b k) ^ 2) : ℝ) : EReal) ≤
      pamExtendedObj X y r β σ (W k) (z k) (b k) -
        pamExtendedObj X y r β σ (W (k + 1)) (z (k + 1)) (b (k + 1)) := by
  have hWnext : W (k + 1) ∈ rankConstraintSet p q r := (hseq k).1.1
  rw [pamExtendedObj_of_mem_rankConstraintSet X y β σ hWnext]
  by_cases hWk : W k ∈ rankConstraintSet p q r
  · rw [pamExtendedObj_of_mem_rankConstraintSet X y β σ hWk, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    rcases hseq k with ⟨hWupd, hzupd, hbupd⟩
    have h1 := pam_w_descent hWupd hWk
    have h2 := pam_z_descent hzupd
    have h3 := pam_b_descent hbupd
    let τ := min τ₁ (min τ₂ τ₃)
    have hm1 : (τ / 2) * Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 ≤
        (τ₁ / 2) * Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
        (sq_nonneg _)
    have hm2 : (τ / 2) * ‖z (k + 1) - z k‖ ^ 2 ≤ (τ₂ / 2) * ‖z (k + 1) - z k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) two_pos.le)
        (sq_nonneg _)
    have hm3 : (τ / 2) * (b (k + 1) - b k) ^ 2 ≤ (τ₃ / 2) * (b (k + 1) - b k) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) two_pos.le)
        (sq_nonneg _)
    linarith
  · rw [pamExtendedObj_of_notMem_rankConstraintSet X y β σ hWk,
      EReal.top_sub_coe]
    exact le_top

/-- **Theorem 3 (`\label{C2}`, `\eqref{ccc}`) in exact extended-real form**: for every sequence
$\{(\mathbf{W}^k, \mathbf{z}^k, b^k)\}$ generated by Algorithm 1 (`\label{Alg}`) with
$\tau_1, \tau_2, \tau_3 > 0$, there exists $\tau > 0$ such that
$g(\mathbf{W}^k, \mathbf{z}^k, b^k) - g(\mathbf{W}^{k+1}, \mathbf{z}^{k+1}, b^{k+1}) \ge
\frac{\tau}{2}(\|\mathbf{W}^{k+1} - \mathbf{W}^k\|_{\mathrm{F}}^2 +
\|\mathbf{z}^{k+1} - \mathbf{z}^k\|^2 + |b^{k+1} - b^k|^2)$ for all $k \in \mathbb{N}$. -/
theorem pamExtendedObj_sufficient_decrease {p q m r : ℕ}
    {X : Fin m → Matrix (Fin p) (Fin q) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {β σ τ₁ τ₂ τ₃ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃)
    {W : ℕ → Matrix (Fin p) (Fin q) ℝ} {z : ℕ → EuclideanSpace ℝ (Fin m)} {b : ℕ → ℝ}
    (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b) :
    ∃ τ > (0 : ℝ), ∀ k : ℕ,
      (((τ / 2) * (Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 +
          ‖z (k + 1) - z k‖ ^ 2 + (b (k + 1) - b k) ^ 2) : ℝ) : EReal) ≤
        pamExtendedObj X y r β σ (W k) (z k) (b k) -
          pamExtendedObj X y r β σ (W (k + 1)) (z (k + 1)) (b (k + 1)) :=
  ⟨min τ₁ (min τ₂ τ₃), lt_min hτ₁ (lt_min hτ₂ hτ₃),
    fun k ↦ pamExtendedObj_sufficient_decrease_min hseq k⟩

/-- Non-vacuity of Algorithm 1 (`\label{Alg}`): for every dataset `(X, y)`, rank bound `r`,
parameters $\beta > 0$, $\sigma \ge 0$, $\tau_1, \tau_2, \tau_3 > 0$, and initial iterate
$(\mathbf{W}^0, \mathbf{z}^0, b^0)$, there exists an infinite PAM iterate sequence satisfying
`IsPAMSequence`. -/
theorem exists_isPAMSequence {p q m r : ℕ} (X : Fin m → Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {β σ τ₁ τ₂ τ₃ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃)
    (W₀ : Matrix (Fin p) (Fin q) ℝ) (z₀ : EuclideanSpace ℝ (Fin m)) (b₀ : ℝ) :
    ∃ (W : ℕ → Matrix (Fin p) (Fin q) ℝ) (z : ℕ → EuclideanSpace ℝ (Fin m)) (b : ℕ → ℝ),
      W 0 = W₀ ∧ z 0 = z₀ ∧ b 0 = b₀ ∧ IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b := by
  let step : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ →
      Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ := fun s ↦
    let Wnext := Classical.choose
      (exists_isWSubproblemUpdate (r := r) X y β hσ hτ₁.le s.1 s.2.1 s.2.2)
    let znext := heavisideProx (β / (2 * σ + τ₂))
      ((2 * σ / (2 * σ + τ₂)) • (allOnesVec m - sampleMeasurementOp X y Wnext - s.2.2 • y) +
        (τ₂ / (2 * σ + τ₂)) • s.2.1)
    let bnext := (τ₃ * s.2.2 - 2 * σ *
      ⟪y, znext - allOnesVec m + sampleMeasurementOp X y Wnext⟫_ℝ) / (2 * σ * ‖y‖ ^ 2 + τ₃)
    (Wnext, znext, bnext)
  let seq : ℕ → Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin m) × ℝ :=
    Nat.rec (W₀, z₀, b₀) fun _ s ↦ step s
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2, rfl, rfl, rfl, fun k ↦ ?_⟩
  refine ⟨Classical.choose_spec
      (exists_isWSubproblemUpdate (r := r) X y β hσ hτ₁.le (seq k).1 (seq k).2.1 (seq k).2.2),
    heavisideProx_isZSubproblemUpdate X y hβ hσ hτ₂ _ _ _,
    (isBSubproblemUpdate_iff_eq X y β hσ hτ₃ _ _ _ _).mpr rfl⟩

/-- Monotonic nonincrease of $k \mapsto f(\mathbf{W}^k, \mathbf{z}^k, b^k)$ along Algorithm
`\label{Alg}`. -/
theorem pamPenaltyObj_antitone {p q m r : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₁ τ₂ τ₃ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hτ₃ : 0 < τ₃) {W : ℕ → Matrix (Fin p) (Fin q) ℝ} {z : ℕ → EuclideanSpace ℝ (Fin m)}
    {b : ℕ → ℝ} (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b)
    (hW0 : W 0 ∈ rankConstraintSet p q r) :
    Antitone (fun k : ℕ ↦ pamPenaltyObj X y β σ (W k) (z k) (b k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := pam_sufficient_decrease_min hseq hW0 k
  have hτ : 0 < min τ₁ (min τ₂ τ₃) := lt_min hτ₁ (lt_min hτ₂ hτ₃)
  have hnonneg : 0 ≤ (min τ₁ (min τ₂ τ₃) / 2) * (Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 +
      ‖z (k + 1) - z k‖ ^ 2 + (b (k + 1) - b k) ^ 2) := by positivity
  linarith

/-- Telescoping partial-sum bound on squared step sizes when $\beta \ge 0$ and $\sigma \ge 0$. -/
theorem sum_pam_step_sq_le {p q m r : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₁ τ₂ τ₃ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ)
    {W : ℕ → Matrix (Fin p) (Fin q) ℝ} {z : ℕ → EuclideanSpace ℝ (Fin m)} {b : ℕ → ℝ}
    (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b) (hW0 : W 0 ∈ rankConstraintSet p q r)
    (N : ℕ) :
    (min τ₁ (min τ₂ τ₃) / 2) * ∑ k ∈ Finset.range N,
      (Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 + ‖z (k + 1) - z k‖ ^ 2 +
        (b (k + 1) - b k) ^ 2) ≤ pamPenaltyObj X y β σ (W 0) (z 0) (b 0) := by
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range N, (min τ₁ (min τ₂ τ₃) / 2) *
        (Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 + ‖z (k + 1) - z k‖ ^ 2 +
          (b (k + 1) - b k) ^ 2)
      ≤ ∑ k ∈ Finset.range N, (pamPenaltyObj X y β σ (W k) (z k) (b k) -
          pamPenaltyObj X y β σ (W (k + 1)) (z (k + 1)) (b (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ pam_sufficient_decrease_min hseq hW0 k
    _ = pamPenaltyObj X y β σ (W 0) (z 0) (b 0) - pamPenaltyObj X y β σ (W N) (z N) (b N) :=
        Finset.sum_range_sub' (fun k ↦ pamPenaltyObj X y β σ (W k) (z k) (b k)) N
    _ ≤ pamPenaltyObj X y β σ (W 0) (z 0) (b 0) := by
        linarith [pamPenaltyObj_nonneg X y hβ hσ (W N) (z N) (b N)]

/-- Square-summability of consecutive PAM step differences when $\beta \ge 0$, $\sigma \ge 0$, and
$\tau_1, \tau_2, \tau_3 > 0$. -/
theorem summable_pam_step_sq {p q m r : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₁ τ₂ τ₃ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) {W : ℕ → Matrix (Fin p) (Fin q) ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin m)} {b : ℕ → ℝ}
    (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b) (hW0 : W 0 ∈ rankConstraintSet p q r) :
    Summable (fun k : ℕ ↦ Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 +
      ‖z (k + 1) - z k‖ ^ 2 + (b (k + 1) - b k) ^ 2) := by
  have hc : 0 < min τ₁ (min τ₂ τ₃) / 2 := half_pos (lt_min hτ₁ (lt_min hτ₂ hτ₃))
  refine summable_of_sum_range_le
    (c := pamPenaltyObj X y β σ (W 0) (z 0) (b 0) / (min τ₁ (min τ₂ τ₃) / 2))
    (fun k ↦ by positivity) (fun N ↦ ?_)
  rw [le_div_iff₀' hc]; exact sum_pam_step_sq_le hβ hσ hseq hW0 N

/-- Vanishing of consecutive squared step sizes along Algorithm `\label{Alg}` as $k \to \infty$. -/
theorem tendsto_pam_step_sq_zero {p q m r : ℕ} {X : Fin m → Matrix (Fin p) (Fin q) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {β σ τ₁ τ₂ τ₃ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hτ₃ : 0 < τ₃) {W : ℕ → Matrix (Fin p) (Fin q) ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin m)} {b : ℕ → ℝ}
    (hseq : IsPAMSequence X y r β σ τ₁ τ₂ τ₃ W z b) (hW0 : W 0 ∈ rankConstraintSet p q r) :
    Tendsto (fun k : ℕ ↦ Matrix.matrixFrobNorm (W (k + 1) - W k) ^ 2 +
      ‖z (k + 1) - z k‖ ^ 2 + (b (k + 1) - b k) ^ 2) atTop (𝓝 0) :=
  (summable_pam_step_sq hβ hσ hτ₁ hτ₂ hτ₃ hseq hW0).tendsto_atTop_zero

end ConvergenceAnalysis

end Papers.arxiv_2603_00491
