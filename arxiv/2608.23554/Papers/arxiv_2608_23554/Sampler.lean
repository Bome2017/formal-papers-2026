module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Dmitriev, Zhihan Huang, Yuting Wei,
   "Provably adaptive sampling with uniform and remasking discrete diffusion models",
   arXiv:2608.23554 (v1), https://arxiv.org/abs/2608.23554. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23554.CTMCFlow

import PaperLib.Analysis.ODE.Caratheodory

/-!
# Leave-One-Out Discrete Diffusion Sampler and Algorithm 1

This module formalizes Section 3.1 (`setting.tex`, lines 139–249) and Appendix C.1
(`appendix/proofs_main.tex`, lines 69–145) of `arXiv:2608.23554v1`:

1. **Product forward transition kernels, marginals, and two-time leave-one-out distributions**:
   `productTransition`, `forwardMarginal`, `twoTimeJoint`, `twoTimeLooJoint`, and
   `twoTimeLooCondProb`, together with Chapman–Kolmogorov composition and the leave-one-out
   forward evolution identity $\Pr(X_t^i = b \mid X_\ell^{-i} = x_\ell^{-i}) =
   \sum_{c \in \mathcal{V}} \Pr(X_0^i = c \mid X_\ell^{-i} = x_\ell^{-i}) P_t^i(c, b)$.
2. **Leave-one-out denoiser extension, score estimator, and reverse CTMC product decomposition**:
   `estTimeCondProb`, `estCoordScore` and `estScore`, `reverseCoordRateMatrix`,
   `indepRateMatrix`, and the decomposition of
   the $d$-dimensional approximate reverse generator $\widehat{Q}_t$ into $d$ independent
   single-coordinate CTMCs (`reverseRateMatrix_indepRateMatrix_eq`,
   `reverseRateMatrix_productRateMatrix_eq`).
3. **Algorithm 1 and Proposition 1**:
   `coordBayesKernel`, 1D reverse Kolmogorov forward dynamics
   (`hasDerivAt_coordBayesKernel`), $d$-dimensional parallel sampling kernel
   `samplerParallelKernel`, `samplerStepDist`, `samplerMultiStepDist`, and the $d$-dimensional
   product Kolmogorov forward equation (`hasDerivAt_product_kolmogorov`, `prop_sampler`).

## Main declarations

- `Papers.arxiv_2608_23554.productTransition`, `Papers.arxiv_2608_23554.forwardMarginal`,
  `Papers.arxiv_2608_23554.twoTimeJoint`, `Papers.arxiv_2608_23554.twoTimeLooJoint`,
  `Papers.arxiv_2608_23554.twoTimeLooCondProb`,
  `Papers.arxiv_2608_23554.twoTimeLooCondProb_eq_div_looMarginal`.
- `Papers.arxiv_2608_23554.estTimeCondProb`, `Papers.arxiv_2608_23554.estCoordScore`,
  `Papers.arxiv_2608_23554.estScore`, `Papers.arxiv_2608_23554.reverseCoordRateMatrix`,
  `Papers.arxiv_2608_23554.indepRateMatrix`,
  `Papers.arxiv_2608_23554.reverseRateMatrix_productRateMatrix_eq`.
- `Papers.arxiv_2608_23554.coordBayesKernel`,
  `Papers.arxiv_2608_23554.hasDerivAt_coordBayesKernel`,
  `Papers.arxiv_2608_23554.samplerParallelKernel`, `Papers.arxiv_2608_23554.samplerStepDist`,
  `Papers.arxiv_2608_23554.samplerMultiStepDist`,
  `Papers.arxiv_2608_23554.hasDerivAt_product_kolmogorov`,
  `Papers.arxiv_2608_23554.prop_sampler`.

## Source correspondence

- `setting.tex`:
  - `\label{eq:whpt-remask}` (line 154): `estTimeCondProb`, `sum_estTimeCondProb`,
    `estTimeCondProb_uniform_eq`, `estTimeCondProb_remask_eq`.
  - `\label{eq:our-shat}` (line 159–161): `estCoordScore`, `estScore`,
    `reverseCoordRateMatrix`, `reverseRateMatrix_productRateMatrix_eq`.
  - `\label{eq:sampling-alg}`, `\label{prop:sampler}` (lines 176–246):
    `coordBayesKernel`, `samplerParallelKernel`, `samplerStepDist`, `samplerMultiStepDist`,
    `hasDerivAt_coordBayesKernel`, `hasDerivAt_product_kolmogorov`, `prop_sampler`.
- `appendix/proofs_main.tex`:
  - Section C.1 (lines 69–145): `hasDerivAt_coordBayesKernel`, `hasDerivAt_product_kolmogorov`,
    `prop_sampler`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_23554

/-! ### 1. Product Forward Transition Kernel, Marginals, and Two-Time Joint Distribution -/

section ProductForward

variable {I V : Type*} {d : ℕ}

/-- The product transition probability matrix
$P(x, y) = \prod_{i} P_i(x^i, y^i)$ of independent single-coordinate transition matrices $P_i$. -/
def productTransition [Fintype I] (P : I → Matrix V V ℝ) :
    Matrix (I → V) (I → V) ℝ :=
  Matrix.of fun x y ↦ ∏ i : I, P i (x i) (y i)

/-- Definitional unfolding of `productTransition`. -/
lemma productTransition_def [Fintype I] (P : I → Matrix V V ℝ) :
    productTransition P = Matrix.of fun x y ↦ ∏ i : I, P i (x i) (y i) := rfl

@[simp, grind =]
lemma productTransition_apply [Fintype I] (P : I → Matrix V V ℝ) (x y : I → V) :
    productTransition P x y = ∏ i : I, P i (x i) (y i) := rfl

@[simp, grind =]
theorem productTransition_one [Fintype I] [DecidableEq V] :
    productTransition (fun _ : I ↦ (1 : Matrix V V ℝ)) = 1 := by
  classical
  ext x y
  simp only [productTransition_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem productTransition_nonneg [Fintype I] {P : I → Matrix V V ℝ}
    (hP : ∀ i a b, 0 ≤ P i a b) (x y : I → V) :
    0 ≤ productTransition P x y :=
  prod_nonneg fun i _ ↦ hP i (x i) (y i)

theorem sum_productTransition_row [Fintype I] [DecidableEq I] [Fintype V]
    {P : I → Matrix V V ℝ} (hP : ∀ i a, ∑ b : V, P i a b = 1) (x : I → V) :
    ∑ y : I → V, productTransition P x y = 1 := by
  simp only [productTransition_apply]
  rw [← Fintype.prod_sum (fun i b ↦ P i (x i) b)]
  exact prod_eq_one fun i _ ↦ hP i (x i)

/-- Chapman–Kolmogorov equation for product transition matrices:
$\mathrm{productTransition}(P) \cdot \mathrm{productTransition}(R) =
\mathrm{productTransition}(i \mapsto P_i R_i)$. -/
theorem productTransition_mul [Fintype I] [DecidableEq I] [Fintype V]
    (P R : I → Matrix V V ℝ) :
    productTransition P * productTransition R = productTransition (fun i ↦ P i * R i) := by
  ext x z
  simp only [Matrix.mul_apply, productTransition_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b ↦ P i (x i) b * R i b (z i))).symm

/-- Decomposition of `productTransition` into coordinate $i$ and the remaining $d - 1$
coordinates $\{j : \mathrm{Fin}\, d // j \neq i\}$. -/
theorem productTransition_eq_mul_erase (P : Fin d → Matrix V V ℝ)
    (x y : Fin d → V) (i : Fin d) :
    productTransition P x y =
      P i (x i) (y i) * ∏ j : {j : Fin d // j ≠ i}, P j.1 (x j.1) (y j.1) := by
  rw [productTransition_apply, ← mul_prod_erase univ (fun j : Fin d ↦ P j (x j) (y j)) (mem_univ i)]
  congr 1
  rw [← Finset.prod_subtype (univ.erase i) (fun j ↦ by simp [mem_erase])
    (fun j : Fin d ↦ P j (x j) (y j))]

@[grind =]
theorem productTransition_insertCoord (P : Fin d → Matrix V V ℝ)
    (i : Fin d) (xMinus yMinus : {j : Fin d // j ≠ i} → V) (a b : V) :
    productTransition P (insertCoord i xMinus a) (insertCoord i yMinus b) =
      P i a b * ∏ j : {j : Fin d // j ≠ i}, P j.1 (xMinus j) (yMinus j) := by
  rw [productTransition_eq_mul_erase P _ _ i, insertCoord_same, insertCoord_same]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  rw [insertCoord_other i xMinus a j.2, insertCoord_other i yMinus b j.2]

/-- Single-coordinate update of `productTransition` in the target state $y \odot_i b$. -/
theorem productTransition_updateCoord (P : Fin d → Matrix V V ℝ)
    (x y : Fin d → V) (i : Fin d) (b : V) :
    productTransition P x (updateCoord y i b) =
      P i (x i) b * ∏ j : {j : Fin d // j ≠ i}, P j.1 (x j.1) (y j.1) := by
  rw [productTransition_eq_mul_erase P x (updateCoord y i b) i, updateCoord_same]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  rw [updateCoord_other y b j.2]

/-- Forward time-$t$ marginal distribution
$q_t(x) = \sum_{x_0 \in \mathcal{V}^d} q_0(x_0) \prod_{i} P_t^i(x_0^i, x^i)$. -/
def forwardMarginal [Fintype I] [DecidableEq I] [Fintype V]
    (q0 : (I → V) → ℝ) (P : I → Matrix V V ℝ) (x : I → V) : ℝ :=
  ∑ x0 : I → V, q0 x0 * productTransition P x0 x

/-- Definitional unfolding of `forwardMarginal`. -/
lemma forwardMarginal_def [Fintype I] [DecidableEq I] [Fintype V]
    (q0 : (I → V) → ℝ) (P : I → Matrix V V ℝ) (x : I → V) :
    forwardMarginal q0 P x = ∑ x0 : I → V, q0 x0 * productTransition P x0 x := rfl

theorem forwardMarginal_nonneg [Fintype I] [DecidableEq I] [Fintype V]
    {q0 : (I → V) → ℝ} {P : I → Matrix V V ℝ}
    (hq0 : ∀ x0, 0 ≤ q0 x0) (hP : ∀ i a b, 0 ≤ P i a b) (x : I → V) :
    0 ≤ forwardMarginal q0 P x :=
  sum_nonneg fun x0 _ ↦ mul_nonneg (hq0 x0) (productTransition_nonneg hP x0 x)

theorem sum_forwardMarginal [Fintype I] [DecidableEq I] [Fintype V]
    {q0 : (I → V) → ℝ} {P : I → Matrix V V ℝ}
    (hq0 : ∑ x0 : I → V, q0 x0 = 1) (hP : ∀ i a, ∑ b : V, P i a b = 1) :
    ∑ x : I → V, forwardMarginal q0 P x = 1 := by
  simp only [forwardMarginal]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_productTransition_row hP, mul_one, hq0]

/-- Chapman–Kolmogorov evolution of `forwardMarginal`: evolving `forwardMarginal q0 P` by `R`
yields `forwardMarginal q0 (fun i ↦ P i * R i)`. -/
theorem forwardMarginal_step [Fintype I] [DecidableEq I] [Fintype V]
    (q0 : (I → V) → ℝ) (P R : I → Matrix V V ℝ) (x : I → V) :
    forwardMarginal (forwardMarginal q0 P) R x =
      forwardMarginal q0 (fun i ↦ P i * R i) x := by
  simp only [forwardMarginal, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x0 _ ↦ ?_
  simp_rw [mul_assoc, ← mul_sum, ← Matrix.mul_apply, productTransition_mul]

/-- Two-time joint distribution
$q_{t, \ell}(x_t, x_\ell) = q_t(x_t) \prod_{i} P_{\ell - t}^i(x_t^i, x_\ell^i)$. -/
def twoTimeJoint [Fintype I]
    (qt : (I → V) → ℝ) (PΔ : I → Matrix V V ℝ) (xt xEll : I → V) : ℝ :=
  qt xt * productTransition PΔ xt xEll

/-- Definitional unfolding of `twoTimeJoint`. -/
lemma twoTimeJoint_def [Fintype I]
    (qt : (I → V) → ℝ) (PΔ : I → Matrix V V ℝ) (xt xEll : I → V) :
    twoTimeJoint qt PΔ xt xEll = qt xt * productTransition PΔ xt xEll := rfl

theorem twoTimeJoint_nonneg [Fintype I] {qt : (I → V) → ℝ} {PΔ : I → Matrix V V ℝ}
    (hqt : ∀ xt, 0 ≤ qt xt) (hPΔ : ∀ i a b, 0 ≤ PΔ i a b) (xt xEll : I → V) :
    0 ≤ twoTimeJoint qt PΔ xt xEll :=
  mul_nonneg (hqt xt) (productTransition_nonneg hPΔ xt xEll)

/-- Summing `twoTimeJoint` over the later state $x_\ell$ recovers the time-$t$ marginal
$q_t(x_t)$. -/
theorem sum_twoTimeJoint_right [Fintype I] [DecidableEq I] [Fintype V]
    (qt : (I → V) → ℝ) {PΔ : I → Matrix V V ℝ}
    (hPΔ : ∀ i a, ∑ b : V, PΔ i a b = 1) (xt : I → V) :
    ∑ xEll : I → V, twoTimeJoint qt PΔ xt xEll = qt xt := by
  simp only [twoTimeJoint, ← mul_sum, sum_productTransition_row hPΔ, mul_one]

/-- Summing `twoTimeJoint` over the earlier state $x_t$ yields the evolved marginal
`forwardMarginal qt PΔ xEll`. -/
theorem sum_twoTimeJoint_left [Fintype I] [DecidableEq I] [Fintype V]
    (qt : (I → V) → ℝ) (PΔ : I → Matrix V V ℝ) (xEll : I → V) :
    ∑ xt : I → V, twoTimeJoint qt PΔ xt xEll = forwardMarginal qt PΔ xEll := rfl

/-- Joint probability $\Pr(X_t^i = b, X_\ell^{-i} = x_\ell^{-i})$ of the $i$-th coordinate at time
$t$ and the remaining $d - 1$ coordinates at time $\ell \ge t$ under the forward product chain with
initial law $q_0$, time-$t$ transition $P_t$, and interval-$(t, \ell)$ transition $P_\Delta$. -/
def twoTimeLooJoint [Fintype V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (b : V) : ℝ :=
  ∑ x0 : Fin d → V,
    q0 x0 * Pt i (x0 i) b *
      ∏ j : {j : Fin d // j ≠ i}, (Pt j.1 * PΔ j.1) (x0 j.1) (xEllMinus j)

/-- Definitional unfolding of `twoTimeLooJoint`. -/
lemma twoTimeLooJoint_def [Fintype V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (b : V) :
    twoTimeLooJoint q0 Pt PΔ i xEllMinus b =
      ∑ x0 : Fin d → V,
        q0 x0 * Pt i (x0 i) b *
          ∏ j : {j : Fin d // j ≠ i}, (Pt j.1 * PΔ j.1) (x0 j.1) (xEllMinus j) := rfl

/-- The two-time leave-one-out joint distribution `twoTimeLooJoint` coincides with the full
marginal of `forwardMarginal q0 (Function.update (fun j ↦ Pt j * PΔ j) i (Pt i))` at
`insertCoord i xEllMinus b`. -/
theorem twoTimeLooJoint_eq_forwardMarginal [Fintype V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (b : V) :
    twoTimeLooJoint q0 Pt PΔ i xEllMinus b =
      forwardMarginal q0 (Function.update (fun j ↦ Pt j * PΔ j) i (Pt i))
        (insertCoord i xEllMinus b) := by
  simp only [twoTimeLooJoint, forwardMarginal]
  refine sum_congr rfl fun x0 _ ↦ ?_
  rw [productTransition_eq_mul_erase _ x0 (insertCoord i xEllMinus b) i,
    Function.update_self, insertCoord_same, mul_assoc]
  congr 2
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Function.update_of_ne j.2, insertCoord_other i xEllMinus b j.2]

/-- Summing `twoTimeLooJoint q0 Pt PΔ i xEllMinus b` over $b \in \mathcal{V}$ yields the
leave-one-out marginal $\Pr(X_\ell^{-i} = x_\ell^{-i}) =
\mathrm{looMarginal}(\mathrm{forwardMarginal}\, q_0\, (j \mapsto P_t^j P_\Delta^j), i, x_\ell^{-i})$
whenever $P_t^i$ and $P_\Delta^i$ are row-stochastic. -/
theorem sum_twoTimeLooJoint [Fintype V]
    (q0 : (Fin d → V) → ℝ) {Pt PΔ : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPt : ∀ a, ∑ b : V, Pt i a b = 1) (hPΔ : ∀ a, ∑ b : V, PΔ i a b = 1)
    (xEllMinus : {j : Fin d // j ≠ i} → V) :
    ∑ b : V, twoTimeLooJoint q0 Pt PΔ i xEllMinus b =
      looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xEllMinus := by
  have hPtPΔ : ∀ a, ∑ c : V, (Pt i * PΔ i) a c = 1 := fun a ↦ by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, hPΔ, mul_one, hPt]
  have hlhs : ∑ b : V, twoTimeLooJoint q0 Pt PΔ i xEllMinus b =
      ∑ x0 : Fin d → V,
        q0 x0 * ∏ j : {j : Fin d // j ≠ i}, (Pt j.1 * PΔ j.1) (x0 j.1) (xEllMinus j) := by
    simp only [twoTimeLooJoint]
    rw [sum_comm]
    refine sum_congr rfl fun x0 _ ↦ ?_
    simp_rw [mul_right_comm (q0 x0) (Pt i (x0 i) _), ← mul_sum, hPt (x0 i), mul_one]
  have hrhs : looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xEllMinus =
      ∑ x0 : Fin d → V,
        q0 x0 * ∏ j : {j : Fin d // j ≠ i}, (Pt j.1 * PΔ j.1) (x0 j.1) (xEllMinus j) := by
    simp only [looMarginal_def, forwardMarginal]
    rw [sum_comm]
    refine sum_congr rfl fun x0 _ ↦ ?_
    have hprod : ∀ c : V,
        productTransition (fun j ↦ Pt j * PΔ j) x0 (insertCoord i xEllMinus c) =
          (Pt i * PΔ i) (x0 i) c *
            ∏ j : {j : Fin d // j ≠ i}, (Pt j.1 * PΔ j.1) (x0 j.1) (xEllMinus j) := fun c ↦ by
      rw [productTransition_eq_mul_erase _ x0 (insertCoord i xEllMinus c) i, insertCoord_same]
      congr 1
      refine prod_congr rfl fun j _ ↦ ?_
      rw [insertCoord_other i xEllMinus c j.2]
    simp_rw [hprod, ← mul_assoc,
      mul_right_comm (q0 x0) ((Pt i * PΔ i) (x0 i) _), ← mul_sum, hPtPΔ (x0 i), mul_one]
  rw [hlhs, hrhs]

/-- Forward evolution of the leave-one-out conditional probability
(`\label{eq:pr-t-from-pr-0}`, `setting.tex`, line 123):
$\Pr(X_t^i = b \mid X_\ell^{-i} = x_\ell^{-i}) =
\sum_{c \in \mathcal{V}} \Pr(X_0^i = c \mid X_\ell^{-i} = x_\ell^{-i}) P_t^i(c, b)$. -/
def twoTimeLooCondProb [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (b : V) : ℝ :=
  ∑ c : V,
    looCondProb
      (forwardMarginal q0 (Function.update (fun j ↦ Pt j * PΔ j) i 1))
      i xEllMinus c * Pt i c b

/-- Definitional unfolding of `twoTimeLooCondProb`. -/
lemma twoTimeLooCondProb_def [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) (Pt PΔ : Fin d → Matrix V V ℝ)
    (i : Fin d) (xEllMinus : {j : Fin d // j ≠ i} → V) (b : V) :
    twoTimeLooCondProb q0 Pt PΔ i xEllMinus b =
      ∑ c : V,
        looCondProb
          (forwardMarginal q0 (Function.update (fun j ↦ Pt j * PΔ j) i 1))
          i xEllMinus c * Pt i c b := rfl

/-- For every coordinate $i$, evolving the initial leave-one-out conditional probability
$\Pr(X_0^i = c \mid X_\ell^{-i} = x_\ell^{-i})$ by the coordinate-$i$ transition
matrix $P_t^i(c, b)$ yields the time-$t$ conditional probability
$\Pr(X_t^i = b \mid X_\ell^{-i} = x_\ell^{-i}) =
\frac{\mathrm{twoTimeLooJoint}(q_0, P_t, P_\Delta, i, x_\ell^{-i}, b)}
{\mathrm{looMarginal}(\mathrm{forwardMarginal}(q_0, P_t P_\Delta), i, x_\ell^{-i})}$. -/
theorem twoTimeLooCondProb_eq_div_looMarginal [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) {Pt PΔ : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPt : ∀ a, ∑ b : V, Pt i a b = 1) (hPΔ : ∀ a, ∑ b : V, PΔ i a b = 1)
    (xEllMinus : {j : Fin d // j ≠ i} → V) (b : V) :
    twoTimeLooCondProb q0 Pt PΔ i xEllMinus b =
      twoTimeLooJoint q0 Pt PΔ i xEllMinus b /
        looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xEllMinus := by
  have h1_row : ∀ a : V, ∑ c : V, (1 : Matrix V V ℝ) a c = 1 := fun a ↦ by
    simp [Matrix.one_apply]
  have hPℓ_row : ∀ a : V, ∑ c : V, (Pt i * PΔ i) a c = 1 := fun a ↦ by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, hPΔ, mul_one, hPt]
  have hfm_eq : ∀ c : V,
      forwardMarginal q0 (Function.update (fun j ↦ Pt j * PΔ j) i 1)
        (insertCoord i xEllMinus c) =
      twoTimeLooJoint q0 (fun _ ↦ 1) (fun j ↦ Pt j * PΔ j) i xEllMinus c := fun c ↦ by
    rw [twoTimeLooJoint_eq_forwardMarginal]
    simp only [one_mul]
  have hmarg_eq :
      looMarginal (forwardMarginal q0 (Function.update (fun j ↦ Pt j * PΔ j) i 1)) i xEllMinus =
        looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xEllMinus := by
    rw [looMarginal_def]
    simp_rw [hfm_eq]
    have hsum1 := sum_twoTimeLooJoint q0 (Pt := fun _ ↦ (1 : Matrix V V ℝ))
      (PΔ := fun j ↦ Pt j * PΔ j) i h1_row hPℓ_row xEllMinus
    simp_rw [one_mul] at hsum1
    exact hsum1
  simp only [twoTimeLooCondProb, looCondProb_def, hmarg_eq, div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp_rw [hfm_eq, twoTimeLooJoint, one_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x0 _ ↦ ?_
  rw [sum_eq_single (x0 i)]
  · simp only [Matrix.one_apply_eq]
    ring
  · intro c _ hc
    simp [Matrix.one_apply_ne hc.symm]
  · simp

/-- The time-$t$ leave-one-out conditional probabilities `twoTimeLooCondProb` sum to $1$ over
$b \in \mathcal{V}$ whenever the leave-one-out marginal at time $\ell$ is nonzero. -/
theorem sum_twoTimeLooCondProb [Fintype V] [DecidableEq V]
    (q0 : (Fin d → V) → ℝ) {Pt PΔ : Fin d → Matrix V V ℝ}
    (i : Fin d) (hPt : ∀ a, ∑ b : V, Pt i a b = 1) (hPΔ : ∀ a, ∑ b : V, PΔ i a b = 1)
    (xEllMinus : {j : Fin d // j ≠ i} → V)
    (hm : looMarginal (forwardMarginal q0 (fun j ↦ Pt j * PΔ j)) i xEllMinus ≠ 0) :
    ∑ b : V, twoTimeLooCondProb q0 Pt PΔ i xEllMinus b = 1 := by
  simp_rw [twoTimeLooCondProb_eq_div_looMarginal q0 i hPt hPΔ xEllMinus, ← sum_div,
    sum_twoTimeLooJoint q0 i hPt hPΔ xEllMinus]
  exact div_self hm

end ProductForward

/-! ### 2. Leave-One-Out Denoiser Extension, Score Estimator, and Reverse CTMC Decomposition -/

section ScoreEstimator

variable {V : Type*} {d : ℕ}

/-- Leave-one-out denoiser time extension (`\label{eq:whpt-remask}`, `setting.tex`, line 154):
$\widehat{\Pr}(X_t^i = b \mid X_\ell^{-i} = x_\ell^{-i}) =
\widehat{\Pr}(X_0^i = b \mid X_\ell^{-i} = x_\ell^{-i}) e^{-t} + \nu(t, b)(1 - e^{-t})$. -/
def estTimeCondProb (p0Hat : V → ℝ) (nu : V → ℝ) (t : ℝ) (b : V) : ℝ :=
  p0Hat b * Real.exp (-t) + nu b * (1 - Real.exp (-t))

/-- Definitional unfolding of `estTimeCondProb`. -/
lemma estTimeCondProb_def (p0Hat : V → ℝ) (nu : V → ℝ) (t : ℝ) (b : V) :
    estTimeCondProb p0Hat nu t b = p0Hat b * Real.exp (-t) + nu b * (1 - Real.exp (-t)) := rfl

@[simp, grind =]
lemma estTimeCondProb_apply (p0Hat : V → ℝ) (nu : V → ℝ) (t : ℝ) (b : V) :
    estTimeCondProb p0Hat nu t b = p0Hat b * Real.exp (-t) + nu b * (1 - Real.exp (-t)) := rfl

@[grind =]
lemma estTimeCondProb_zero (p0Hat : V → ℝ) (nu : V → ℝ) (b : V) :
    estTimeCondProb p0Hat nu 0 b = p0Hat b := by
  simp [estTimeCondProb]

theorem estTimeCondProb_nonneg {p0Hat nu : V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hp0 : ∀ b, 0 ≤ p0Hat b) (hnu : ∀ b, 0 ≤ nu b) (b : V) :
    0 ≤ estTimeCondProb p0Hat nu t b := by
  rw [estTimeCondProb_apply]
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact add_nonneg (mul_nonneg (hp0 b) (Real.exp_pos _).le) (mul_nonneg (hnu b) (by linarith))

theorem sum_estTimeCondProb [Fintype V] {p0Hat nu : V → ℝ}
    (hp0 : ∑ b : V, p0Hat b = 1) (hnu : ∑ b : V, nu b = 1) (t : ℝ) :
    ∑ b : V, estTimeCondProb p0Hat nu t b = 1 := by
  simp only [estTimeCondProb_apply, sum_add_distrib, ← sum_mul, hp0, hnu, one_mul]
  ring

/-- For the uniform process, `estTimeCondProb` coincides with the forward evolution of `p0Hat`
under `uniformTransition S t` (`\label{eq:pt-unif}`, `setting.tex`, line 131). -/
theorem estTimeCondProb_uniform_eq (S : ℕ) (t : ℝ) {p0Hat : Fin S → ℝ}
    (hp0 : ∑ c : Fin S, p0Hat c = 1) (b : Fin S) :
    estTimeCondProb p0Hat (uniformNu S t) t b =
      ∑ c : Fin S, p0Hat c * uniformTransition S t c b :=
  (uniformCondProb_eq_from_zero S t hp0 b).symm

/-- For the remasking process, `estTimeCondProb` coincides with the forward evolution of `p0Hat`
under `remaskTransition S pM t` (`\label{eq:pr-t-from-pr-0}`, `setting.tex`, line 123). -/
theorem estTimeCondProb_remask_eq (S : ℕ) (pM : ℝ) {t : ℝ} (ht : t ≠ 0)
    {p0Hat : Fin S → ℝ} (hp0 : ∑ c : Fin S, p0Hat c = 1) (b : RemaskState S) :
    estTimeCondProb (fun x : RemaskState S ↦ match x with | .token c => p0Hat c | _ => 0)
      (remaskNu S pM t) t b =
      ∑ c : Fin S, p0Hat c * remaskTransition S pM t (.token c) b :=
  (remaskCondProb_eq_from_zero S pM ht hp0 b).symm

/-- Single-coordinate estimated score ratio
$\widehat{s}_t^i(a, b) = \frac{\widehat{p}_t(a)}{\widehat{p}_t(b)}$
(`\label{eq:our-shat}`, `setting.tex`, line 159). -/
def estCoordScore (pHat_t : V → ℝ) (a b : V) : ℝ :=
  pHat_t a / pHat_t b

/-- Definitional unfolding of `estCoordScore`. -/
lemma estCoordScore_def (pHat_t : V → ℝ) (a b : V) :
    estCoordScore pHat_t a b = pHat_t a / pHat_t b := rfl

@[simp, grind =]
lemma estCoordScore_apply (pHat_t : V → ℝ) (a b : V) :
    estCoordScore pHat_t a b = pHat_t a / pHat_t b := rfl

lemma estCoordScore_eq_concreteScore (pHat_t : V → ℝ) :
    estCoordScore pHat_t = concreteScore pHat_t := rfl

@[grind =]
lemma estCoordScore_self {pHat_t : V → ℝ} {a : V} (ha : pHat_t a ≠ 0) :
    estCoordScore pHat_t a a = 1 :=
  div_self ha

/-- The $d$-dimensional leave-one-out score estimator $\widehat{s}_t(y, x)$
(`\label{eq:our-shat}`, `setting.tex`, line 159): equals $1$ when $y = x$, and equals
$\frac{\widehat{p}_t^i(x^{-i}, a)}{\widehat{p}_t^i(x^{-i}, x^i)}$ when $y = x \odot_i a$ with
$a \neq x^i$. -/
def estScore [DecidableEq V]
    (pHat_t : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (y x : Fin d → V) : ℝ :=
  if y = x then 1
  else ∑ i : Fin d,
    if eraseCoord x i = eraseCoord y i then
      estCoordScore (pHat_t i (eraseCoord x i)) (y i) (x i)
    else 0

/-- Definitional unfolding of `estScore`. -/
lemma estScore_def [DecidableEq V]
    (pHat_t : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (y x : Fin d → V) :
    estScore pHat_t y x =
      if y = x then 1
      else ∑ i : Fin d,
        if eraseCoord x i = eraseCoord y i then
          estCoordScore (pHat_t i (eraseCoord x i)) (y i) (x i)
        else 0 := rfl

@[simp, grind =]
lemma estScore_self [DecidableEq V]
    (pHat_t : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (x : Fin d → V) :
    estScore pHat_t x x = 1 := by
  simp [estScore]

@[simp, grind =]
theorem estScore_updateCoord [DecidableEq V]
    (pHat_t : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (x : Fin d → V) (i : Fin d) {a : V} (ha : a ≠ x i) :
    estScore pHat_t (updateCoord x i a) x =
      pHat_t i (eraseCoord x i) a / pHat_t i (eraseCoord x i) (x i) := by
  have hne : updateCoord x i a ≠ x := by
    intro h
    have hi := congrFun h i
    rw [updateCoord_same] at hi
    exact ha hi
  rw [estScore, ite_eq_right hne, sum_eq_single i]
  · simp
  · intro j _ hji
    have herase : eraseCoord x j ≠ eraseCoord (updateCoord x i a) j := by
      intro heq
      have hval := congrFun heq ⟨i, hji.symm⟩
      simp [eraseCoord_apply] at hval
      exact ha hval.symm
    simp [herase]
  · simp

/-- Single-coordinate reverse CTMC rate matrix
$\widehat{Q}_t^i(a, b) = Q_i(b, a) \frac{p_t(b)}{p_t(a)}$ for $a \neq b$, with diagonal
$-\sum_{b \neq a} \widehat{Q}_t^i(a, b)$ (`setting.tex`, line 161). -/
def reverseCoordRateMatrix [Fintype V] [DecidableEq V]
    (Q_i : Matrix V V ℝ) (p_t : V → ℝ) : Matrix V V ℝ :=
  reverseRateMatrix Q_i (estCoordScore p_t)

/-- Definitional unfolding of `reverseCoordRateMatrix`. -/
lemma reverseCoordRateMatrix_def [Fintype V] [DecidableEq V]
    (Q_i : Matrix V V ℝ) (p_t : V → ℝ) :
    reverseCoordRateMatrix Q_i p_t = reverseRateMatrix Q_i (estCoordScore p_t) := rfl

@[simp, grind =]
lemma reverseCoordRateMatrix_offDiag [Fintype V] [DecidableEq V]
    (Q_i : Matrix V V ℝ) (p_t : V → ℝ) {a b : V} (hab : a ≠ b) :
    reverseCoordRateMatrix Q_i p_t a b = Q_i b a * (p_t b / p_t a) := by
  simp [reverseCoordRateMatrix, hab]

@[simp, grind =]
lemma reverseCoordRateMatrix_diag [Fintype V] [DecidableEq V]
    (Q_i : Matrix V V ℝ) (p_t : V → ℝ) (a : V) :
    reverseCoordRateMatrix Q_i p_t a a =
      -∑ b ∈ univ.erase a, Q_i b a * (p_t b / p_t a) := by
  simp [reverseCoordRateMatrix]

theorem isRateMatrix_reverseCoordRateMatrix [Fintype V] [DecidableEq V]
    {Q_i : Matrix V V ℝ} {p_t : V → ℝ}
    (hQ : ∀ a b : V, a ≠ b → 0 ≤ Q_i a b) (hp : ∀ a : V, 0 ≤ p_t a) :
    IsRateMatrix (reverseCoordRateMatrix Q_i p_t) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rw [reverseCoordRateMatrix_offDiag Q_i p_t hab]
    exact mul_nonneg (hQ b a hab.symm) (div_nonneg (hp b) (hp a))
  · rw [reverseCoordRateMatrix_diag]
    congr 1
    refine sum_congr rfl fun b hb ↦ ?_
    exact (reverseCoordRateMatrix_offDiag Q_i p_t (ne_of_mem_erase hb).symm).symm

/-- The $d$-dimensional independent-coordinate CTMC rate matrix on $\mathcal{V}^d$ with
coordinate rate matrices $Q : \mathrm{Fin}\, d \to \mathrm{Matrix}\, V\, V\, \mathbb{R}$. -/
def indepRateMatrix [DecidableEq V] (Q : Fin d → Matrix V V ℝ) :
    Matrix (Fin d → V) (Fin d → V) ℝ :=
  Matrix.of fun x y ↦ ∑ i : Fin d,
    if eraseCoord x i = eraseCoord y i then Q i (x i) (y i) else 0

/-- Definitional unfolding of `indepRateMatrix`. -/
lemma indepRateMatrix_def [DecidableEq V] (Q : Fin d → Matrix V V ℝ) :
    indepRateMatrix Q = Matrix.of fun x y ↦ ∑ i : Fin d,
      if eraseCoord x i = eraseCoord y i then Q i (x i) (y i) else 0 := rfl

@[simp, grind =]
lemma indepRateMatrix_diag [DecidableEq V]
    (Q : Fin d → Matrix V V ℝ) (x : Fin d → V) :
    indepRateMatrix Q x x = ∑ i : Fin d, Q i (x i) (x i) := by
  simp [indepRateMatrix]

lemma indepRateMatrix_const [Fintype V] [DecidableEq V] (qtok : Matrix V V ℝ) :
    indepRateMatrix (fun _ : Fin d ↦ coordRateMatrix qtok) = productRateMatrix d qtok := rfl

@[simp, grind =]
theorem indepRateMatrix_updateCoord [DecidableEq V]
    (Q : Fin d → Matrix V V ℝ) (x : Fin d → V) (i : Fin d) {b : V} (hb : b ≠ x i) :
    indepRateMatrix Q x (updateCoord x i b) = Q i (x i) b := by
  rw [indepRateMatrix, Matrix.of_apply, sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : eraseCoord x j ≠ eraseCoord (updateCoord x i b) j := by
      intro heq
      have hval := congrFun heq ⟨i, hji.symm⟩
      simp [eraseCoord_apply] at hval
      exact hb hval.symm
    simp [hne]
  · simp

/-- Sum of $f(y)$ over all $y \neq x$ weighted by `indepRateMatrix Q x y`. -/
theorem sum_ne_indepRateMatrix_mul [Fintype V] [DecidableEq V]
    (Q : Fin d → Matrix V V ℝ) (x : Fin d → V) (f : (Fin d → V) → ℝ) :
    ∑ y ∈ univ.erase x, indepRateMatrix Q x y * f y =
      ∑ i : Fin d, ∑ b ∈ univ.erase (x i), Q i (x i) b * f (updateCoord x i b) := by
  have hlhs : ∑ y ∈ univ.erase x, indepRateMatrix Q x y * f y =
      ∑ i : Fin d, ∑ y ∈ univ.erase x,
        (if eraseCoord x i = eraseCoord y i then Q i (x i) (y i) else 0) * f y := by
    simp_rw [indepRateMatrix, Matrix.of_apply, sum_mul]
    rw [sum_comm]
  rw [hlhs]
  refine sum_congr rfl fun i _ ↦ ?_
  have hbij : ∑ b ∈ univ.erase (x i), Q i (x i) b * f (updateCoord x i b) =
      ∑ y ∈ (univ.erase (x i)).image (updateCoord x i),
        (if eraseCoord x i = eraseCoord y i then Q i (x i) (y i) else 0) * f y := by
    rw [sum_image]
    · refine sum_congr rfl fun b _ ↦ ?_
      simp
    · intro b₁ _ b₂ _ heq
      have h := congrFun heq i
      simpa using h
  rw [hbij]
  refine (sum_subset (fun y hy ↦ ?_) (fun y hy hnot ↦ ?_)).symm
  · rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rw [mem_erase]
    refine ⟨fun heq ↦ ne_of_mem_erase hb ?_, mem_univ _⟩
    have h := congrFun heq i
    simpa using h
  · split_ifs with herase
    · exfalso
      apply hnot
      rw [Finset.mem_image]
      refine ⟨y i, ?_, ?_⟩
      · rw [mem_erase]
        refine ⟨fun hyi ↦ (ne_of_mem_erase hy) ?_, mem_univ _⟩
        ext j
        by_cases hji : j = i
        · subst hji; exact hyi
        · exact (congrFun herase ⟨j, hji⟩).symm
      · ext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [updateCoord_other _ _ hji]
          exact congrFun herase ⟨j, hji⟩
    · simp

/-- When the coordinate score estimator $\widehat{s}_t$ depends only on the frozen context
$x_\ell^{-i}$ (and not on the evolving coordinates $x^{-i}$), the $d$-dimensional reverse rate
matrix decomposes into the independent sum of single-coordinate reverse rate matrices
(`setting.tex`, line 161, and `appendix/proofs_main.tex`, lines 74–84). -/
theorem reverseRateMatrix_indepRateMatrix_eq [Fintype V] [DecidableEq V]
    (Q : Fin d → Matrix V V ℝ) (p_t : Fin d → V → ℝ) :
    reverseRateMatrix (indepRateMatrix Q) (estScore (fun i _ ↦ p_t i)) =
      indepRateMatrix (fun i ↦ reverseCoordRateMatrix (Q i) (p_t i)) := by
  have hoff : ∀ x y : Fin d → V, x ≠ y →
      reverseRateMatrix (indepRateMatrix Q) (estScore (fun i _ ↦ p_t i)) x y =
        indepRateMatrix (fun i ↦ reverseCoordRateMatrix (Q i) (p_t i)) x y := by
    intro x y hxy
    rw [reverseRateMatrix_offDiag _ _ hxy]
    simp only [indepRateMatrix, Matrix.of_apply, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases herase : eraseCoord x i = eraseCoord y i
    · rw [ite_eq_left herase.symm, ite_eq_left herase]
      have hne : y i ≠ x i := by
        intro hyi
        apply hxy
        ext j
        by_cases hji : j = i
        · subst hji; exact hyi.symm
        · exact congrFun herase ⟨j, hji⟩
      have hy_eq : y = updateCoord x i (y i) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · rw [updateCoord_other _ _ hji]
          exact (congrFun herase ⟨j, hji⟩).symm
      rw [reverseCoordRateMatrix_offDiag _ _ hne.symm]
      conv_lhs => rw [hy_eq, updateCoord_same, estScore_updateCoord _ x i hne]
    · have hsymm : eraseCoord y i ≠ eraseCoord x i := fun h ↦ herase h.symm
      rw [ite_eq_right hsymm, ite_eq_right herase, zero_mul]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [reverseRateMatrix_diag]
    have h1 : -∑ z ∈ univ.erase x,
        indepRateMatrix Q z x * estScore (fun i _ ↦ p_t i) z x =
      -∑ z ∈ univ.erase x,
        indepRateMatrix (fun i ↦ reverseCoordRateMatrix (Q i) (p_t i)) x z := by
      congr 1
      refine sum_congr rfl fun z hz ↦ ?_
      have hxz : x ≠ z := (ne_of_mem_erase hz).symm
      rw [← reverseRateMatrix_offDiag _ _ hxz, hoff x z hxz]
    rw [h1]
    have h2 := sum_ne_indepRateMatrix_mul
      (fun i ↦ reverseCoordRateMatrix (Q i) (p_t i)) x (fun _ ↦ 1)
    simp only [mul_one] at h2
    rw [h2, indepRateMatrix_diag, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [reverseCoordRateMatrix_diag, neg_inj]
    refine sum_congr rfl fun b hb ↦ ?_
    exact reverseCoordRateMatrix_offDiag (Q i) (p_t i) (ne_of_mem_erase hb).symm
  · exact hoff x y hxy

/-- Specialization of `reverseRateMatrix_indepRateMatrix_eq` to `productRateMatrix d qtok`. -/
theorem reverseRateMatrix_productRateMatrix_eq [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ) (p_t : Fin d → V → ℝ) :
    reverseRateMatrix (productRateMatrix d qtok) (estScore (fun i _ ↦ p_t i)) =
      indepRateMatrix (fun i ↦ reverseCoordRateMatrix (coordRateMatrix qtok) (p_t i)) :=
  reverseRateMatrix_indepRateMatrix_eq (fun _ ↦ coordRateMatrix qtok) p_t

end ScoreEstimator

/-! ### 3. Algorithm 1 and Proposition 1 -/

section SamplerAndProp1

variable {I V : Type*} {d : ℕ}

/-- Single-coordinate Bayes sampling kernel of Algorithm 1
(`\label{eq:sampling-alg}`, `setting.tex`, line 176, and `appendix/proofs_main.tex`,
lines 116–135):
$\widehat{\mu}_i(b) =
\frac{P_\Delta^i(b, x_\ell^i) \widehat{p}_u^i(b)}{\widehat{p}_\ell^i(x_\ell^i)}$. -/
def coordBayesKernel (P_Δ : Matrix V V ℝ) (p_u p_ℓ : V → ℝ) (xEll_i b : V) : ℝ :=
  P_Δ b xEll_i * p_u b / p_ℓ xEll_i

/-- Definitional unfolding of `coordBayesKernel`. -/
lemma coordBayesKernel_def (P_Δ : Matrix V V ℝ) (p_u p_ℓ : V → ℝ) (xEll_i b : V) :
    coordBayesKernel P_Δ p_u p_ℓ xEll_i b = P_Δ b xEll_i * p_u b / p_ℓ xEll_i := rfl

@[simp, grind =]
lemma coordBayesKernel_apply (P_Δ : Matrix V V ℝ) (p_u p_ℓ : V → ℝ) (xEll_i b : V) :
    coordBayesKernel P_Δ p_u p_ℓ xEll_i b = P_Δ b xEll_i * p_u b / p_ℓ xEll_i := rfl

/-- At the interval start $\Delta = 0$ (where $P_0 = I$ and $p_u = p_\ell$),
`coordBayesKernel` reduces to the point mass $\mathbf{1}\{b = x_\ell^i\}$. -/
@[grind =]
theorem coordBayesKernel_one [DecidableEq V] {p_ℓ : V → ℝ} {xEll_i : V}
    (hp : p_ℓ xEll_i ≠ 0) (b : V) :
    coordBayesKernel (1 : Matrix V V ℝ) p_ℓ p_ℓ xEll_i b = if b = xEll_i then 1 else 0 := by
  by_cases hb : b = xEll_i
  · subst hb
    simp [coordBayesKernel, hp]
  · simp [coordBayesKernel, Matrix.one_apply_ne hb, hb]

theorem coordBayesKernel_nonneg {P_Δ : Matrix V V ℝ} {p_u p_ℓ : V → ℝ} {xEll_i b : V}
    (hP : 0 ≤ P_Δ b xEll_i) (hpu : 0 ≤ p_u b) (hpℓ : 0 ≤ p_ℓ xEll_i) :
    0 ≤ coordBayesKernel P_Δ p_u p_ℓ xEll_i b :=
  div_nonneg (mul_nonneg hP hpu) hpℓ

/-- Normalization of `coordBayesKernel`: when
$p_\ell(x_\ell^i) = \sum_{b} p_u(b) P_\Delta(b, x_\ell^i)$ is nonzero,
$\sum_{b \in \mathcal{V}} \mathrm{coordBayesKernel}(P_\Delta, p_u, p_\ell, x_\ell^i, b) = 1$. -/
theorem sum_coordBayesKernel [Fintype V] {P_Δ : Matrix V V ℝ} {p_u p_ℓ : V → ℝ} {xEll_i : V}
    (hck : p_ℓ xEll_i = ∑ b : V, p_u b * P_Δ b xEll_i) (hne : p_ℓ xEll_i ≠ 0) :
    ∑ b : V, coordBayesKernel P_Δ p_u p_ℓ xEll_i b = 1 := by
  simp only [coordBayesKernel_apply, ← sum_div]
  have hnum : (∑ b : V, P_Δ b xEll_i * p_u b) = p_ℓ xEll_i := by
    rw [hck]
    exact sum_congr rfl fun b _ ↦ mul_comm (P_Δ b xEll_i) (p_u b)
  rw [hnum, div_self hne]

/-- **Proposition 1, Part A (1D reverse CTMC dynamics, `appendix/proofs_main.tex`,
lines 86–138)**:
if the time-reversed 1D marginal $t \mapsto p_t(b)$ satisfies the time-reversed forward Kolmogorov
ODE $\frac{\mathrm{d}}{\mathrm{d}t} p_t(b) = -\sum_{a} p_t(a) Q_i(a, b)$ and the transition
matrix $t \mapsto P_t(b, x_\ell^i)$ satisfies the backward Kolmogorov ODE
$\frac{\mathrm{d}}{\mathrm{d}t} P_t(b, x_\ell^i) = \sum_{a} Q_i(b, a) P_t(a, x_\ell^i)$, then
the 1D reverse marginal $\mu_t^i(b) = \mathrm{coordBayesKernel}(P_t, p_t, p_\ell, x_\ell^i, b)$
satisfies the reverse Kolmogorov forward ODE
$\frac{\mathrm{d}}{\mathrm{d}t} \mu_t^i(b) =
\sum_{a \in \mathcal{V}} \mu_t^i(a) \, \mathrm{reverseCoordRateMatrix}(Q_i, p_t)(a, b)$. -/
theorem hasDerivAt_coordBayesKernel [Fintype V] [DecidableEq V]
    (Q_i : Matrix V V ℝ) (P : ℝ → Matrix V V ℝ) (p : ℝ → V → ℝ) (p_ℓ : V → ℝ)
    (xEll_i : V) (t : ℝ)
    (hP : ∀ b : V, HasDerivAt (fun s ↦ P s b xEll_i)
      (∑ a : V, Q_i b a * P t a xEll_i) t)
    (hp : ∀ b : V, HasDerivAt (fun s ↦ p s b)
      (-∑ a : V, p t a * Q_i a b) t)
    (hpos : ∀ a : V, p t a ≠ 0) (b : V) :
    HasDerivAt (fun s ↦ coordBayesKernel (P s) (p s) p_ℓ xEll_i b)
      (∑ a : V, coordBayesKernel (P t) (p t) p_ℓ xEll_i a *
        reverseCoordRateMatrix Q_i (p t) a b) t := by
  have hprod : HasDerivAt (fun s ↦ coordBayesKernel (P s) (p s) p_ℓ xEll_i b)
      (((∑ a : V, Q_i b a * P t a xEll_i) * p t b +
        P t b xEll_i * (-∑ a : V, p t a * Q_i a b)) / p_ℓ xEll_i) t :=
    ((hP b).mul (hp b)).div_const (p_ℓ xEll_i)
  convert hprod using 1
  rw [← add_sum_erase univ
    (fun a : V ↦ coordBayesKernel (P t) (p t) p_ℓ xEll_i a *
      reverseCoordRateMatrix Q_i (p t) a b) (mem_univ b)]
  rw [reverseCoordRateMatrix_diag]
  have hdiag :
      coordBayesKernel (P t) (p t) p_ℓ xEll_i b *
        (-∑ a ∈ univ.erase b, Q_i a b * (p t a / p t b)) =
      -(P t b xEll_i * ∑ a ∈ univ.erase b, p t a * Q_i a b) / p_ℓ xEll_i := by
    simp only [coordBayesKernel_apply, mul_neg, neg_div]
    congr 1
    rw [div_mul_eq_mul_div]
    congr 1
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    have hpb : p t b ≠ 0 := hpos b
    calc P t b xEll_i * p t b * (Q_i a b * (p t a / p t b))
        = P t b xEll_i * Q_i a b * (p t b * (p t a / p t b)) := by ring
      _ = P t b xEll_i * Q_i a b * p t a := by rw [mul_div_cancel₀ _ hpb]
      _ = P t b xEll_i * (p t a * Q_i a b) := by ring
  have hoff :
      (∑ a ∈ univ.erase b,
        coordBayesKernel (P t) (p t) p_ℓ xEll_i a *
          reverseCoordRateMatrix Q_i (p t) a b) =
      ((∑ a ∈ univ.erase b, Q_i b a * P t a xEll_i) * p t b) / p_ℓ xEll_i := by
    rw [sum_mul, sum_div]
    refine sum_congr rfl fun a ha ↦ ?_
    have hab : a ≠ b := ne_of_mem_erase ha
    rw [reverseCoordRateMatrix_offDiag Q_i (p t) hab, coordBayesKernel_apply,
      div_mul_eq_mul_div]
    congr 1
    have hpa : p t a ≠ 0 := hpos a
    calc P t a xEll_i * p t a * (Q_i b a * (p t b / p t a))
        = Q_i b a * P t a xEll_i * (p t a * (p t b / p t a)) := by ring
      _ = Q_i b a * P t a xEll_i * p t b := by rw [mul_div_cancel₀ _ hpa]
  rw [hdiag, hoff, ← add_div]
  congr 1
  rw [← add_sum_erase univ (fun a : V ↦ Q_i b a * P t a xEll_i) (mem_univ b),
    ← add_sum_erase univ (fun a : V ↦ p t a * Q_i a b) (mem_univ b)]
  ring

/-- Parallel transition kernel of a single step of Algorithm 1 (`\label{alg:sampler}`,
`setting.tex`, lines 208–239): given $x_\ell \in \mathcal{V}^d$, samples each coordinate $x_u^i$
independently from $\widehat{\mu}_i(x_\ell, \cdot)$. -/
def samplerParallelKernel [Fintype I]
    (μ : I → (I → V) → V → ℝ) (xEll xU : I → V) : ℝ :=
  ∏ i : I, μ i xEll (xU i)

/-- Definitional unfolding of `samplerParallelKernel`. -/
lemma samplerParallelKernel_def [Fintype I]
    (μ : I → (I → V) → V → ℝ) (xEll xU : I → V) :
    samplerParallelKernel μ xEll xU = ∏ i : I, μ i xEll (xU i) := rfl

@[simp, grind =]
lemma samplerParallelKernel_apply [Fintype I]
    (μ : I → (I → V) → V → ℝ) (xEll xU : I → V) :
    samplerParallelKernel μ xEll xU = ∏ i : I, μ i xEll (xU i) := rfl

theorem samplerParallelKernel_nonneg [Fintype I]
    {μ : I → (I → V) → V → ℝ} (hμ : ∀ i xEll b, 0 ≤ μ i xEll b) (xEll xU : I → V) :
    0 ≤ samplerParallelKernel μ xEll xU :=
  prod_nonneg fun i _ ↦ hμ i xEll (xU i)

/-- The parallel sampling kernel `samplerParallelKernel` sums to $1$ over $x_u \in \mathcal{V}^d$
whenever each coordinate distribution $\mu_i(x_\ell, \cdot)$ sums to $1$. -/
theorem sum_samplerParallelKernel [Fintype I] [DecidableEq I] [Fintype V]
    {μ : I → (I → V) → V → ℝ} {xEll : I → V}
    (hμ : ∀ i : I, ∑ b : V, μ i xEll b = 1) :
    ∑ xU : I → V, samplerParallelKernel μ xEll xU = 1 := by
  simp only [samplerParallelKernel_apply]
  rw [← Fintype.prod_sum (fun i b ↦ μ i xEll b)]
  exact prod_eq_one fun i _ ↦ hμ i

/-- One-step distribution update of Algorithm 1: evolves a distribution
$p_\ell$ at time $\ell = T - t_k$ to time $u = T - t_{k+1}$ via `samplerParallelKernel`. -/
def samplerStepDist [Fintype I] [DecidableEq I] [Fintype V]
    (pEll : (I → V) → ℝ) (μ : I → (I → V) → V → ℝ) (xU : I → V) : ℝ :=
  ∑ xEll : I → V, pEll xEll * samplerParallelKernel μ xEll xU

/-- Definitional unfolding of `samplerStepDist`. -/
lemma samplerStepDist_def [Fintype I] [DecidableEq I] [Fintype V]
    (pEll : (I → V) → ℝ) (μ : I → (I → V) → V → ℝ) (xU : I → V) :
    samplerStepDist pEll μ xU = ∑ xEll : I → V, pEll xEll * samplerParallelKernel μ xEll xU := rfl

theorem sum_samplerStepDist [Fintype I] [DecidableEq I] [Fintype V]
    {pEll : (I → V) → ℝ} {μ : I → (I → V) → V → ℝ}
    (hp : ∑ xEll : I → V, pEll xEll = 1)
    (hμ : ∀ xEll i, ∑ b : V, μ i xEll b = 1) :
    ∑ xU : I → V, samplerStepDist pEll μ xU = 1 := by
  simp only [samplerStepDist]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h1 : ∀ xEll : I → V,
      pEll xEll * (∑ xU : I → V, samplerParallelKernel μ xEll xU) = pEll xEll := fun xEll ↦ by
    rw [sum_samplerParallelKernel (hμ xEll), mul_one]
  simp_rw [h1, hp]

/-- Multi-step distribution produced by Algorithm 1 after $k$ discretization
intervals starting from initial noise distribution $p_0$. -/
def samplerMultiStepDist [Fintype I] [DecidableEq I] [Fintype V]
    (p0 : (I → V) → ℝ) (μ : ℕ → I → (I → V) → V → ℝ) : ℕ → (I → V) → ℝ
  | 0 => p0
  | k + 1 => samplerStepDist (samplerMultiStepDist p0 μ k) (μ k)

@[simp, grind =]
lemma samplerMultiStepDist_zero [Fintype I] [DecidableEq I] [Fintype V]
    (p0 : (I → V) → ℝ) (μ : ℕ → I → (I → V) → V → ℝ) :
    samplerMultiStepDist p0 μ 0 = p0 := rfl

@[simp, grind =]
lemma samplerMultiStepDist_succ [Fintype I] [DecidableEq I] [Fintype V]
    (p0 : (I → V) → ℝ) (μ : ℕ → I → (I → V) → V → ℝ) (k : ℕ) :
    samplerMultiStepDist p0 μ (k + 1) =
      samplerStepDist (samplerMultiStepDist p0 μ k) (μ k) := rfl

theorem sum_samplerMultiStepDist [Fintype I] [DecidableEq I] [Fintype V]
    {p0 : (I → V) → ℝ} {μ : ℕ → I → (I → V) → V → ℝ}
    (hp0 : ∑ x : I → V, p0 x = 1)
    (hμ : ∀ k xEll i, ∑ b : V, μ k i xEll b = 1) (k : ℕ) :
    ∑ x : I → V, samplerMultiStepDist p0 μ k x = 1 := by
  induction k with
  | zero => exact hp0
  | succ k ih => exact sum_samplerStepDist ih (hμ k)

private lemma hasDerivAt_prod_finset [DecidableEq I] (s : Finset I)
    (f : ℝ → I → ℝ) (f' : I → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (fun r ↦ f r i) (f' i) t) :
    HasDerivAt (fun r ↦ ∏ i ∈ s, f r i)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f t j) * f' i) t := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | @insert a s ha ih =>
    have hfa := hf a (mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hmul : HasDerivAt (fun r ↦ f r a * ∏ i ∈ s, f r i)
        (f' a * (∏ i ∈ s, f t i) +
          f t a * ∑ i ∈ s, (∏ j ∈ s.erase i, f t j) * f' i) t :=
      hfa.mul hfs
    have hfun : (fun r ↦ ∏ i ∈ insert a s, f r i) =
        fun r ↦ f r a * ∏ i ∈ s, f r i := by
      ext r
      exact prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [sum_insert ha, erase_insert ha, mul_comm (∏ j ∈ s, f t j) (f' a), mul_sum]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [erase_insert_of_ne hai, prod_insert (fun h ↦ ha (mem_of_mem_erase h)), mul_assoc]

/-- **Proposition 1, Part B ($d$-dimensional product Kolmogorov forward equation, `setting.tex`,
lines 241–246, and `appendix/proofs_main.tex`,
lines 139–145)**:
if each coordinate marginal $t \mapsto \mu_t^i(b)$ satisfies the 1D Kolmogorov forward ODE
$\frac{\mathrm{d}}{\mathrm{d}t} \mu_t^i(b) =
\sum_{a \in \mathcal{V}} \mu_t^i(a) \widehat{Q}_t^i(a, b)$,
then the product distribution $p_t(x) = \prod_{i \in [d]} \mu_t^i(x^i)$ satisfies the
$d$-dimensional Kolmogorov forward ODE
$\frac{\mathrm{d}}{\mathrm{d}t} p_t(x) =
\sum_{y \in \mathcal{V}^d} p_t(y) \, \mathrm{indepRateMatrix}(\widehat{Q}_t)(y, x)$. -/
theorem hasDerivAt_product_kolmogorov [Fintype V] [DecidableEq V]
    (μ : ℝ → Fin d → V → ℝ) (QHat : ℝ → Fin d → Matrix V V ℝ) (t : ℝ)
    (hμ : ∀ (i : Fin d) (b : V),
      HasDerivAt (fun s ↦ μ s i b) (∑ a : V, μ t i a * QHat t i a b) t)
    (x : Fin d → V) :
    HasDerivAt (fun s ↦ ∏ i : Fin d, μ s i (x i))
      (∑ y : Fin d → V, (∏ i : Fin d, μ t i (y i)) *
        indepRateMatrix (QHat t) y x) t := by
  have hprod :
      HasDerivAt (fun s ↦ ∏ i : Fin d, μ s i (x i))
        (∑ i : Fin d,
          (∏ j ∈ univ.erase i, μ t j (x j)) *
            (∑ a : V, μ t i a * QHat t i a (x i))) t :=
    hasDerivAt_prod_finset univ (fun s i ↦ μ s i (x i))
      (fun i ↦ ∑ a : V, μ t i a * QHat t i a (x i)) t (fun i _ ↦ hμ i (x i))
  convert hprod using 1
  simp only [indepRateMatrix, Matrix.of_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_equivCoordSplit i]
  simp only [eraseCoord_insertCoord, insertCoord_same]
  have hcollapse :
      (∑ yMinus : {j : Fin d // j ≠ i} → V, ∑ a : V,
        (∏ k : Fin d, μ t k (insertCoord i yMinus a k)) *
          if yMinus = eraseCoord x i then QHat t i a (x i) else 0) =
      ∑ a : V,
        (∏ k : Fin d, μ t k (updateCoord x i a k)) * QHat t i a (x i) := by
    rw [sum_eq_single (eraseCoord x i)]
    · simp only [↓reduceIte, insertCoord_eraseCoord]
    · intro yMinus _ hne
      refine sum_eq_zero fun a _ ↦ ?_
      rw [ite_eq_right hne, mul_zero]
    · simp
  rw [hcollapse]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← mul_prod_erase univ (fun k : Fin d ↦ μ t k (updateCoord x i a k)) (mem_univ i),
    updateCoord_same]
  have herase_prod :
      ∏ k ∈ univ.erase i, μ t k (updateCoord x i a k) =
        ∏ k ∈ univ.erase i, μ t k (x k) := by
    refine prod_congr rfl fun k hk ↦ ?_
    rw [updateCoord_other x a (ne_of_mem_erase hk)]
  rw [herase_prod]
  ring

/-- **Product semigroup exponential identity**:
for independent 1D generators $Q_i$, the product transition matrix
$P_t(x, y) = \prod_{i \in [d]} \exp(t Q_i)(x^i, y^i)$ satisfies $P_0 = I$ and
$\frac{\mathrm{d}}{\mathrm{d}t} P_t(x, y) = (P_t \cdot \mathrm{indepRateMatrix}(Q))(x, y)$, hence
equals $\exp(t \cdot \mathrm{indepRateMatrix}(Q))$. -/
theorem productTransition_exp_eq_exp [Fintype V] [DecidableEq V]
    (Q : Fin d → Matrix V V ℝ) (t : ℝ) :
    productTransition (fun i ↦ NormedSpace.exp (t • Q i)) =
      NormedSpace.exp (t • indepRateMatrix Q) := by
  refine eq_exp_smul_of_hasDerivAt (indepRateMatrix Q)
    (fun s ↦ productTransition (fun i ↦ NormedSpace.exp (s • Q i))) ?_ ?_ t
  · simp [NormedSpace.exp_zero, productTransition_one]
  · intro s x y
    have hprod := hasDerivAt_prod_finset univ
      (fun r (i : Fin d) ↦ NormedSpace.exp (r • Q i) (x i) (y i))
      (fun i : Fin d ↦ (NormedSpace.exp (s • Q i) * Q i) (x i) (y i)) s
      (fun i _ ↦ hasDerivAt_exp_smul_apply (Q i) s (x i) (y i))
    convert hprod using 1
    · ext r; rfl
    · rw [Matrix.mul_apply]
      simp only [productTransition_apply, indepRateMatrix, Matrix.of_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_equivCoordSplit i]
      simp only [eraseCoord_insertCoord, insertCoord_same]
      have hcollapse :
          (∑ zMinus : {j : Fin d // j ≠ i} → V, ∑ a : V,
            (∏ k : Fin d, NormedSpace.exp (s • Q k) (x k) (insertCoord i zMinus a k)) *
              if zMinus = eraseCoord y i then Q i a (y i) else 0) =
          ∑ a : V,
            (∏ k : Fin d, NormedSpace.exp (s • Q k) (x k)
              (insertCoord i (eraseCoord y i) a k)) * Q i a (y i) := by
        refine (Finset.sum_eq_single (M := ℝ) (eraseCoord y i) ?_ ?_).trans ?_
        · intro zMinus _ hne
          refine sum_eq_zero fun a _ ↦ ?_
          rw [ite_eq_right hne, mul_zero]
        · intro h; exact (h (mem_univ (eraseCoord y i))).elim
        · simp only [↓reduceIte]
      refine hcollapse.trans ?_
      rw [Matrix.mul_apply, mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun a _ ↦ ?_
      simp_rw [insertCoord_eraseCoord]
      rw [← mul_prod_erase univ
        (fun k : Fin d ↦ NormedSpace.exp (s • Q k) (x k) (updateCoord y i a k)) (mem_univ i),
        updateCoord_same]
      have herase :
          (∏ k ∈ univ.erase i, NormedSpace.exp (s • Q k) (x k) (updateCoord y i a k)) =
            ∏ k ∈ univ.erase i, NormedSpace.exp (s • Q k) (x k) (y k) :=
        prod_congr rfl fun k hk ↦ by rw [updateCoord_other y a (ne_of_mem_erase hk)]
      rw [herase]
      ring

/-- Forward marginal $q_t = q_0 P_t$ under a constant-in-time product forward generator
`productRateMatrix d qtok` coincides with `Matrix.markovFlow`. -/
theorem forwardMarginal_eq_markovFlow [Fintype V] [DecidableEq V]
    {qtok : Matrix V V ℝ} (hqtok : ∀ a b : V, a ≠ b → 0 ≤ qtok a b)
    (q0 : (Fin d → V) → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Fin d → V) :
    forwardMarginal q0 (fun _ : Fin d ↦ NormedSpace.exp (t • coordRateMatrix qtok)) x =
      Matrix.markovFlow (fun _ ↦ productRateMatrix d qtok) (WithLp.toLp 2 q0) t x := by
  have hgen : (productRateMatrix d qtok).IsMarkovGenerator :=
    (isRateMatrix_iff_isMarkovGenerator).mp (isRateMatrix_productRateMatrix d hqtok)
  rw [forwardMarginal_def, Matrix.markovFlow_apply,
    Matrix.markovEvolution_const hgen le_rfl ht, sub_zero, ← indepRateMatrix_const,
    ← productTransition_exp_eq_exp]

/-- Forward marginal $q_t(x) = \sum_{x_0} q_0(x_0) \prod_i \exp(t Q_i)(x_0^i, x^i)$ satisfies the
$d$-dimensional Kolmogorov forward ODE everywhere on $\mathbb{R}$ (`setting.tex`, line 27). -/
theorem hasDerivAt_forwardMarginal [Fintype V] [DecidableEq V]
    (Q : Fin d → Matrix V V ℝ) (q0 : (Fin d → V) → ℝ) (t : ℝ) (x : Fin d → V) :
    HasDerivAt
      (fun s ↦ forwardMarginal q0 (fun i ↦ NormedSpace.exp (s • Q i)) x)
      (∑ y : Fin d → V,
        forwardMarginal q0 (fun i ↦ NormedSpace.exp (t • Q i)) y *
          indepRateMatrix Q y x) t := by
  have hterm : ∀ x0 ∈ (univ : Finset (Fin d → V)),
      HasDerivAt
        (fun s ↦ q0 x0 * productTransition (fun i ↦ NormedSpace.exp (s • Q i)) x0 x)
        (q0 x0 *
          ((productTransition (fun i ↦ NormedSpace.exp (t • Q i)) *
            indepRateMatrix Q) x0 x)) t := by
    intro x0 _
    have hd := (hasDerivAt_exp_smul_apply (indepRateMatrix Q) t x0 x).const_mul (q0 x0)
    convert hd using 1
    · ext s; rw [productTransition_exp_eq_exp]
    · rw [productTransition_exp_eq_exp]
  convert HasDerivAt.fun_sum hterm using 1
  · ext s; exact forwardMarginal_def _ _ _
  · simp_rw [Matrix.mul_apply, forwardMarginal_def]
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x0 _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- **1D reverse-time Kolmogorov ODE for `coordBayesKernel` (`appendix/proofs_main.tex`,
lines 86–138)**:
when $P_s = \exp(s Q_i)$ and $p_s(b) = \sum_{c} p_0(c) \exp(s Q_i)(c, b)$ (the auxiliary forward
process $(Z_s^i)_{s \in [0, \ell]}$ of Appendix C.1), the reverse-time marginal
$\mu_t^i(b) = \mathrm{coordBayesKernel}(P_{\ell - (T - t)}, p_{T - t}, p_\ell, x_\ell^i, b)$
satisfies the 1D reverse Kolmogorov forward ODE for all $t$ with $p_{T - t} > 0$. -/
theorem hasDerivAt_coordBayesKernel_exp [Fintype V] [DecidableEq V]
    (Q_i : Matrix V V ℝ) (p0 : V → ℝ) (T ℓ t : ℝ) (xEll_i : V)
    (hpos : ∀ a : V, ∑ c : V, p0 c * NormedSpace.exp ((T - t) • Q_i) c a ≠ 0)
    (b : V) :
    let P : ℝ → Matrix V V ℝ := fun s ↦ NormedSpace.exp (s • Q_i)
    let p : ℝ → V → ℝ := fun s a ↦ ∑ c : V, p0 c * P s c a
    HasDerivAt
      (fun s ↦ coordBayesKernel (P (ℓ - (T - s))) (p (T - s)) (p ℓ) xEll_i b)
      (∑ a : V,
        coordBayesKernel (P (ℓ - (T - t))) (p (T - t)) (p ℓ) xEll_i a *
          reverseCoordRateMatrix Q_i (p (T - t)) a b) t := by
  intro P p
  have hlin_sub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub T
  have hlin_delta : HasDerivAt (fun s : ℝ ↦ ℓ - (T - s)) 1 t := by
    simpa using hlin_sub.const_sub ℓ
  have hP_deriv : ∀ a : V,
      HasDerivAt (fun s ↦ P (ℓ - (T - s)) a xEll_i)
        (∑ c : V, Q_i a c * P (ℓ - (T - t)) c xEll_i) t := by
    intro a
    have hd := (hasDerivAt_exp_smul_left_apply Q_i (ℓ - (T - t)) a xEll_i).comp t hlin_delta
    convert hd using 1
    · ext s; rfl
    · rw [Matrix.mul_apply]; simp [P]
  have hp_deriv : ∀ a : V,
      HasDerivAt (fun s ↦ p (T - s) a) (-∑ c : V, p (T - t) c * Q_i c a) t := by
    intro a
    have hsum : HasDerivAt (fun r : ℝ ↦ p r a)
        (∑ c : V, p0 c * ((NormedSpace.exp ((T - t) • Q_i) * Q_i) c a)) (T - t) :=
      HasDerivAt.fun_sum fun c _ ↦ (hasDerivAt_exp_smul_apply Q_i (T - t) c a).const_mul (p0 c)
    have hcomp : HasDerivAt (fun s ↦ p (T - s) a)
        ((∑ c : V, p0 c * ((NormedSpace.exp ((T - t) • Q_i) * Q_i) c a)) * (-1)) t :=
      hsum.comp t hlin_sub
    convert hcomp using 1
    simp_rw [Matrix.mul_apply]
    simp only [p, P, mul_sum, sum_mul, mul_assoc, mul_neg, mul_one, ← sum_neg_distrib]
    exact sum_comm
  exact hasDerivAt_coordBayesKernel Q_i (fun s ↦ P (ℓ - (T - s))) (fun s ↦ p (T - s)) (p ℓ)
    xEll_i t hP_deriv hp_deriv hpos b

/-- **Proposition 1 (`\label{prop:sampler}`, `setting.tex`, lines 241–246, proved in
`appendix/proofs_main.tex`, lines 69–145)**:
for any discretization interval $[u, \ell]$ and conditioning endpoint $x_\ell \in \mathcal{V}^d$,
let $Z_s^i$ be the auxiliary 1D forward process with generator
$Q_i = \mathrm{coordRateMatrix}(\mathcal{Q})$ and initial distribution
$\widehat{p}_0^i(x_\ell^{-i})$, so its time-$s$ marginal is
$\widehat{p}_s^i(x_\ell^{-i}, b) = \sum_{c \in \mathcal{V}} \widehat{p}_0^i(x_\ell^{-i}, c)
\exp(s Q_i)(c, b)$ (which equals `estTimeCondProb` for both the uniform and remasking processes
by `estTimeCondProb_uniform_eq` and `estTimeCondProb_remask_eq`).
Then the product distribution
$y_t(x) = \prod_{i \in [d]} \mathrm{coordBayesKernel}(\exp((\ell - (T - t)) Q_i),
\widehat{p}_{T - t}^i(x_\ell^{-i}), \widehat{p}_\ell^i(x_\ell^{-i}), x_\ell^i, x^i)$ satisfies:
1. the $d$-dimensional Kolmogorov forward ODE with rate matrix
   $\widehat{Q}_t = \mathrm{reverseRateMatrix}(\mathrm{productRateMatrix}\, d\, \mathcal{Q},
   \mathrm{estScore}(i, \_ \mapsto \widehat{p}_{T-t}^i(x_\ell^{-i})))$ for every $t$ with
   $\widehat{p}_{T-t}^i(x_\ell^{-i}, b) \neq 0$;
2. at the initial reverse time $t = T - \ell$, $y_{T-\ell}(x) = \mathbf{1}\{x = x_\ell\}$;
3. at the final reverse time $t = T - u$, $y_{T-u}$ coincides identically with the one-step
   parallel transition kernel `samplerParallelKernel` of Algorithm 1. -/
theorem prop_sampler [Fintype V] [DecidableEq V]
    (qtok : Matrix V V ℝ)
    (p0Hat : (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ)
    (T u ℓ : ℝ) (xEll : Fin d → V)
    (hpℓ_ne : ∀ i : Fin d,
      (∑ c : V, p0Hat i (eraseCoord xEll i) c *
        NormedSpace.exp (ℓ • coordRateMatrix qtok) c (xEll i)) ≠ 0) :
    let P : ℝ → Fin d → Matrix V V ℝ := fun s _ ↦ NormedSpace.exp (s • coordRateMatrix qtok)
    let pHat : ℝ → (i : Fin d) → ({j : Fin d // j ≠ i} → V) → V → ℝ :=
      fun s i zMinus b ↦ ∑ c : V, p0Hat i zMinus c * P s i c b
    let μ : ℝ → Fin d → (Fin d → V) → V → ℝ := fun t i z b ↦
      coordBayesKernel (P (ℓ - (T - t)) i)
        (pHat (T - t) i (eraseCoord z i)) (pHat ℓ i (eraseCoord z i)) (z i) b
    (∀ (t : ℝ) (x : Fin d → V),
      (∀ (i : Fin d) (b : V), pHat (T - t) i (eraseCoord xEll i) b ≠ 0) →
      HasDerivAt (fun s ↦ samplerParallelKernel (μ s) xEll x)
        (∑ y : Fin d → V, samplerParallelKernel (μ t) xEll y *
          reverseRateMatrix (productRateMatrix d qtok)
            (estScore (fun i _ ↦ pHat (T - t) i (eraseCoord xEll i))) y x) t) ∧
    (∀ x : Fin d → V,
      samplerParallelKernel (μ (T - ℓ)) xEll x = if x = xEll then 1 else 0) ∧
    (∀ xU : Fin d → V,
      samplerParallelKernel (μ (T - u)) xEll xU =
        ∏ i : Fin d,
          coordBayesKernel (P (ℓ - u) i)
            (pHat u i (eraseCoord xEll i)) (pHat ℓ i (eraseCoord xEll i)) (xEll i) (xU i)) := by
  intro P pHat μ
  refine ⟨fun t x hpos ↦ ?_, fun x ↦ ?_, fun xU ↦ ?_⟩
  · have hkol : HasDerivAt (fun s ↦ samplerParallelKernel (μ s) xEll x)
        (∑ y : Fin d → V, samplerParallelKernel (μ t) xEll y *
          indepRateMatrix
            (fun i ↦ reverseCoordRateMatrix (coordRateMatrix qtok)
              (pHat (T - t) i (eraseCoord xEll i))) y x) t :=
      hasDerivAt_product_kolmogorov
        (fun s i b ↦ μ s i xEll b)
        (fun s i ↦ reverseCoordRateMatrix (coordRateMatrix qtok)
          (pHat (T - s) i (eraseCoord xEll i)))
        t
        (fun i b ↦ hasDerivAt_coordBayesKernel_exp (coordRateMatrix qtok)
          (p0Hat i (eraseCoord xEll i)) T ℓ t (xEll i) (hpos i) b)
        x
    rwa [← reverseRateMatrix_productRateMatrix_eq qtok
      (fun i ↦ pHat (T - t) i (eraseCoord xEll i))] at hkol
  · have hP0 : ∀ i : Fin d, P 0 i = 1 := fun _ ↦ by simp [P, NormedSpace.exp_zero]
    simp only [samplerParallelKernel_apply, μ, sub_sub_cancel, sub_self, hP0]
    have hcoord_one : ∀ i : Fin d,
        coordBayesKernel (1 : Matrix V V ℝ) (pHat ℓ i (eraseCoord xEll i))
          (pHat ℓ i (eraseCoord xEll i)) (xEll i) (x i) = if x i = xEll i then 1 else 0 :=
      fun i ↦ @coordBayesKernel_one V _ (pHat ℓ i (eraseCoord xEll i)) (xEll i) (hpℓ_ne i) (x i)
    simp_rw [hcoord_one]
    by_cases hx : x = xEll
    · subst hx
      simp
    · rw [ite_eq_right hx]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  · simp only [samplerParallelKernel_apply, μ, sub_sub_cancel]

end SamplerAndProp1

end Papers.arxiv_2608_23554
