module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, Frederik Fabricius-Bjerre,
   "How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate
   Descent", arXiv:2610.18043 (v1), https://arxiv.org/abs/2610.18043v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2610_18043.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Vector Intercepts and Multinomial Logistic Regression

Formalizes the reference-class multinomial GLM link/inverse-link structure, intercept Hessian
positive definiteness and Böhning global majorant, and matrix Schur-coupling spectral eigenmode
attenuation ($q = K - 1$ free classes with $\eta_K = 0$), from Table 1, Section 3.3.6, and
Supplement S2 of Johan Larsson and Frederik Fabricius-Bjerre, *"How to Train Your Intercept: A
Comparison of Intercept Update Strategies in Coordinate Descent"* (`arXiv:2610.18043v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_18043.multinomialProb`, `Papers.arxiv_2610_18043.multinomialRefProb`,
  `Papers.arxiv_2610_18043.obsRefProb`: reference-class softmax probabilities
  $p_k(\eta) = e^{\eta_k} / (1 + \sum_{l=1}^q e^{\eta_l})$ and
  $p_K(\eta) = 1 / (1 + \sum_{l=1}^q e^{\eta_l})$, canonical log-odds link and inverse-link
  identities (`log_multinomialProb_div_refProb`, `multinomialProb_log_div_obsRefProb`), first and
  second partial derivatives of `multinomialLoss`, and class-by-class marginal logistic reduction
  to `binomialLoss`.
- `Papers.arxiv_2610_18043.multinomialObsHessian`,
  `Papers.arxiv_2610_18043.multinomialInterceptHessian`: per-observation covariance block
  $\mathrm{diag}(p) - p p^\top$ and empirical $(K-1) \times (K-1)$ intercept Hessian $H_{00}$,
  strict positive definiteness `Matrix.PosDef`, and Böhning global majorant
  $H_{00} \preceq \frac{1}{2} I_q$.
- `Papers.arxiv_2610_18043.curvatureRatioMatrix`,
  `Papers.arxiv_2610_18043.profiledBlockGrad`,
  `Papers.arxiv_2610_18043.gradientBlockGrad`,
  `Papers.arxiv_2610_18043.eigenvalues_curvatureRatioMatrix_mem_Icc`,
  `Papers.arxiv_2610_18043.eigenvaluesInc_curvatureRatioMatrix_mem_Icc`,
  `Papers.arxiv_2610_18043.eigenvalues_curvatureRatioMatrix_multinomialInterceptHessian_mem_Icc`:
  matrix Schur-coupling residual identities with $Q = L_0^{-1} H_{00}$ and spectral-theorem
  eigenmode retention fraction $\lambda_r / L_0 \in [0, 1]$ across orthonormal eigenmodes $u_r$
  and ascending eigenvalues.

## Source correspondence

- `main.tex`, Table `tbl-glm` (lines 647–651), Section
  `sec-multinomial-main` (lines 1354–1370), and Supplement `sec-s-multinomial` /
  `sec-vector-intercepts` (lines 2684–2741 and 2989–3008) including Equation
  `eq-grad-residual-matrix` (lines 2721–2731), spectral eigenmode attenuation (lines 2733–2740),
  and class-by-class marginal logistic reduction (lines 2995–3007) of `arXiv:2610.18043v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_18043

open scoped BigOperators Matrix ComplexOrder
open Real Set Finset

/-! ### Reference-class multinomial softmax and canonical-link derivatives -/

section SoftmaxAndDerivatives

variable {q : ℕ}

/-- Free-class softmax probability
$p_k(\eta) = e^{\eta_k} / \bigl(1 + \sum_{l=1}^q e^{\eta_l}\bigr)$ under the reference-class
parameterization $\eta_K = 0$. -/
noncomputable def multinomialProb (η : Fin q → ℝ) (k : Fin q) : ℝ :=
  Real.exp (η k) / (1 + ∑ l : Fin q, Real.exp (η l))

theorem multinomialProb_def :
    multinomialProb (q := q) =
      fun η k ↦ Real.exp (η k) / (1 + ∑ l : Fin q, Real.exp (η l)) :=
  (rfl)

@[simp]
theorem multinomialProb_apply (η : Fin q → ℝ) (k : Fin q) :
    multinomialProb η k = Real.exp (η k) / (1 + ∑ l : Fin q, Real.exp (η l)) :=
  (rfl)

/-- Reference-class softmax probability
$p_K(\eta) = 1 / \bigl(1 + \sum_{l=1}^q e^{\eta_l}\bigr)$ under $\eta_K = 0$. -/
noncomputable def multinomialRefProb (η : Fin q → ℝ) : ℝ :=
  1 / (1 + ∑ l : Fin q, Real.exp (η l))

theorem multinomialRefProb_def :
    multinomialRefProb (q := q) = fun η ↦ 1 / (1 + ∑ l : Fin q, Real.exp (η l)) :=
  (rfl)

@[simp]
theorem multinomialRefProb_apply (η : Fin q → ℝ) :
    multinomialRefProb η = 1 / (1 + ∑ l : Fin q, Real.exp (η l)) :=
  (rfl)

/-- Reference-class probability $p_K = 1 - \sum_{k=1}^q p_k$ associated with a free-class
weight vector $p \in \mathbb{R}^q$. -/
def obsRefProb (p : Fin q → ℝ) : ℝ :=
  1 - ∑ k : Fin q, p k

theorem obsRefProb_def : obsRefProb (q := q) = fun p ↦ 1 - ∑ k : Fin q, p k := (rfl)

@[simp]
theorem obsRefProb_apply (p : Fin q → ℝ) : obsRefProb p = 1 - ∑ k : Fin q, p k := (rfl)

/-- When the free-class probabilities sum to strictly less than one, `obsRefProb μ` is strictly
positive. -/
theorem obsRefProb_pos_of_sum_lt_one {μ : Fin q → ℝ} (hsum : ∑ k : Fin q, μ k < 1) :
    0 < obsRefProb μ := by
  rw [obsRefProb_apply]
  exact sub_pos.mpr hsum

private lemma one_add_sum_exp_pos (η : Fin q → ℝ) :
    0 < 1 + ∑ l : Fin q, Real.exp (η l) := by
  have hsum : 0 ≤ ∑ l : Fin q, Real.exp (η l) :=
    Finset.sum_nonneg fun l _ ↦ (Real.exp_pos (η l)).le
  linarith

/-- Every free-class softmax probability is strictly positive. -/
theorem multinomialProb_pos (η : Fin q → ℝ) (k : Fin q) : 0 < multinomialProb η k := by
  rw [multinomialProb_apply]
  exact div_pos (Real.exp_pos (η k)) (one_add_sum_exp_pos η)

/-- The reference-class softmax probability is strictly positive. -/
theorem multinomialRefProb_pos (η : Fin q → ℝ) : 0 < multinomialRefProb η := by
  rw [multinomialRefProb_apply]
  exact div_pos one_pos (one_add_sum_exp_pos η)

/-- The free-class and reference-class softmax probabilities sum to one. -/
theorem sum_multinomialProb_add_refProb (η : Fin q → ℝ) :
    (∑ k : Fin q, multinomialProb η k) + multinomialRefProb η = 1 := by
  have hpos : 1 + ∑ l : Fin q, Real.exp (η l) ≠ 0 := (one_add_sum_exp_pos η).ne'
  simp only [multinomialProb_apply, multinomialRefProb_apply, ← Finset.sum_div]
  rw [← add_div, add_comm _ 1, div_self hpos]

/-- The reference-class softmax probability equals $1 - \sum_{k=1}^q p_k(\eta)$. -/
theorem multinomialRefProb_eq_one_sub_sum (η : Fin q → ℝ) :
    multinomialRefProb η = 1 - ∑ k : Fin q, multinomialProb η k := by
  linarith [sum_multinomialProb_add_refProb η]

/-- The reference-class softmax probability agrees with `obsRefProb` applied to
`multinomialProb η`. -/
theorem multinomialRefProb_eq_obsRefProb_multinomialProb (η : Fin q → ℝ) :
    multinomialRefProb η = obsRefProb (multinomialProb η) := by
  rw [obsRefProb_apply, multinomialRefProb_eq_one_sub_sum]

/-- The sum of all free-class softmax probabilities is strictly less than one. -/
theorem sum_multinomialProb_lt_one (η : Fin q → ℝ) :
    ∑ k : Fin q, multinomialProb η k < 1 := by
  linarith [sum_multinomialProb_add_refProb η, multinomialRefProb_pos η]

/-- Every free-class softmax probability is strictly less than one. -/
theorem multinomialProb_lt_one (η : Fin q → ℝ) (k : Fin q) : multinomialProb η k < 1 := by
  have hle : multinomialProb η k ≤ ∑ l : Fin q, multinomialProb η l :=
    Finset.single_le_sum (fun l _ ↦ (multinomialProb_pos η l).le) (Finset.mem_univ k)
  exact lt_of_le_of_lt hle (sum_multinomialProb_lt_one η)

/-- The reference-class softmax probability never exceeds one. -/
theorem multinomialRefProb_le_one (η : Fin q → ℝ) : multinomialRefProb η ≤ 1 := by
  have hnonneg : 0 ≤ ∑ k : Fin q, multinomialProb η k :=
    Finset.sum_nonneg fun k _ ↦ (multinomialProb_pos η k).le
  linarith [sum_multinomialProb_add_refProb η]

/-- Canonical log-odds link identity $\log\bigl(p_k(\eta) / p_K(\eta)\bigr) = \eta_k$ inverting the
reference-class softmax map. -/
theorem log_multinomialProb_div_refProb (η : Fin q → ℝ) (k : Fin q) :
    Real.log (multinomialProb η k / multinomialRefProb η) = η k := by
  have hden : 1 + ∑ l : Fin q, Real.exp (η l) ≠ 0 := (one_add_sum_exp_pos η).ne'
  have hdiv : multinomialProb η k / multinomialRefProb η = Real.exp (η k) := by
    rw [multinomialProb_apply, multinomialRefProb_apply]
    field_simp [hden]
  rw [hdiv, Real.log_exp]

/-- Canonical link applied to `multinomialProb η` via `obsRefProb` recovers $\eta_k$:
$\log\bigl(p_k(\eta) / (1 - \sum_{j=1}^q p_j(\eta))\bigr) = \eta_k$. -/
theorem log_multinomialProb_div_obsRefProb (η : Fin q → ℝ) (k : Fin q) :
    Real.log (multinomialProb η k / obsRefProb (multinomialProb η)) = η k := by
  rw [← multinomialRefProb_eq_obsRefProb_multinomialProb, log_multinomialProb_div_refProb]

/-- Inverse-link right-inverse identity on the open simplex ($\mu_k > 0$, $\sum_{k=1}^q \mu_k < 1$):
applying `multinomialProb` to the canonical log-odds vector
$l \mapsto \log\bigl(\mu_l / (1 - \sum_{j=1}^q \mu_j)\bigr)$ recovers $\mu_k$. -/
theorem multinomialProb_log_div_obsRefProb {μ : Fin q → ℝ} (hμ : ∀ k : Fin q, 0 < μ k)
    (hsum : ∑ k : Fin q, μ k < 1) (k : Fin q) :
    multinomialProb (fun l ↦ Real.log (μ l / obsRefProb μ)) k = μ k := by
  have href_pos : 0 < obsRefProb μ := obsRefProb_pos_of_sum_lt_one hsum
  have href_ne : obsRefProb μ ≠ 0 := href_pos.ne'
  have hexp : ∀ l : Fin q, Real.exp (Real.log (μ l / obsRefProb μ)) = μ l / obsRefProb μ :=
    fun l ↦ Real.exp_log (div_pos (hμ l) href_pos)
  rw [multinomialProb_apply]
  simp only [hexp, ← Finset.sum_div]
  have hden : 1 + (∑ l : Fin q, μ l) / obsRefProb μ = 1 / obsRefProb μ := by
    have h1 : obsRefProb μ + ∑ l : Fin q, μ l = 1 := by
      rw [obsRefProb_apply]; ring
    field_simp [href_ne]
    exact h1
  rw [hden]
  field_simp [href_ne]

private lemma sum_exp_update (η : Fin q → ℝ) (k : Fin q) (t : ℝ) :
    ∑ j : Fin q, Real.exp (Function.update η k t j) =
      Real.exp t + ∑ j ∈ Finset.univ.erase k, Real.exp (η j) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma sum_mul_update (η y : Fin q → ℝ) (k : Fin q) (t : ℝ) :
    ∑ m : Fin q, y m * Function.update η k t m =
      y k * t + ∑ m ∈ Finset.univ.erase k, y m * η m := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

/-- Canonical-link derivative of `multinomialLoss` with respect to coordinate $\eta_k$:
$\partial_{\eta_k} f(\eta; y) = p_k(\eta) - y_k$. -/
theorem hasDerivAt_multinomialLoss_update (η y : Fin q → ℝ) (k : Fin q) :
    HasDerivAt (fun t ↦ multinomialLoss (Function.update η k t) y)
      (multinomialProb η k - y k) (η k) := by
  set C : ℝ := 1 + ∑ j ∈ Finset.univ.erase k, Real.exp (η j)
  set L : ℝ := ∑ m ∈ Finset.univ.erase k, y m * η m
  have hfun : (fun t ↦ multinomialLoss (Function.update η k t) y) =
      fun t ↦ Real.log (C + Real.exp t) - (y k * t + L) := by
    ext t; rw [multinomialLoss_apply, sum_exp_update, sum_mul_update]; congr 2; ring
  have hCexp : C + Real.exp (η k) = 1 + ∑ j : Fin q, Real.exp (η j) := by
    have h := sum_exp_update η k (η k); rw [Function.update_eq_self] at h; linarith
  have hpos : C + Real.exp (η k) ≠ 0 := by rw [hCexp]; exact (one_add_sum_exp_pos η).ne'
  have hexp : HasDerivAt (fun t ↦ C + Real.exp t) (Real.exp (η k)) (η k) := by
    simpa using (Real.hasDerivAt_exp (η k)).const_add C
  have hlog : HasDerivAt (fun t ↦ Real.log (C + Real.exp t))
      (Real.exp (η k) / (C + Real.exp (η k))) (η k) :=
    hexp.log hpos
  have hlin : HasDerivAt (fun t ↦ y k * t + L) (y k) (η k) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ y k * t) (y k * 1) (η k) :=
      (hasDerivAt_id (η k)).const_mul (y k)
    simpa [mul_one] using h1.add_const L
  rw [hfun, multinomialProb_apply, ← hCexp]
  exact hlog.sub hlin

/-- Partial derivative identity $\partial_{\eta_k} f(\eta; y) = p_k(\eta) - y_k$ for the
reference-class multinomial negative log-likelihood. -/
theorem deriv_multinomialLoss_update (η y : Fin q → ℝ) (k : Fin q) :
    deriv (fun t ↦ multinomialLoss (Function.update η k t) y) (η k) =
      multinomialProb η k - y k :=
  (hasDerivAt_multinomialLoss_update η y k).deriv

/-- Derivative of free-class softmax probability $p_k(\eta)$ with respect to $\eta_l$:
$\partial_{\eta_l} p_k(\eta) = \mathbf{1}_{k=l} p_k(\eta) - p_k(\eta) p_l(\eta)$. -/
theorem hasDerivAt_multinomialProb_update (η : Fin q → ℝ) (k l : Fin q) :
    HasDerivAt (fun s ↦ multinomialProb (Function.update η l s) k)
      ((if k = l then multinomialProb η k else 0) -
        multinomialProb η k * multinomialProb η l) (η l) := by
  set C : ℝ := 1 + ∑ j ∈ Finset.univ.erase l, Real.exp (η j)
  set D : ℝ := 1 + ∑ j : Fin q, Real.exp (η j)
  have hCD : C + Real.exp (η l) = D := by
    have h := sum_exp_update η l (η l)
    rw [Function.update_eq_self] at h
    linarith
  have hDne : D ≠ 0 := (one_add_sum_exp_pos η).ne'
  have hCDne : C + Real.exp (η l) ≠ 0 := by rwa [hCD]
  have hden : HasDerivAt (fun s ↦ C + Real.exp s) (Real.exp (η l)) (η l) := by
    simpa using (Real.hasDerivAt_exp (η l)).const_add C
  by_cases hkl : k = l
  · subst hkl
    have hfn : (fun s ↦ multinomialProb (Function.update η k s) k) =
        fun s ↦ Real.exp s / (C + Real.exp s) := by
      ext s
      rw [multinomialProb_apply, Function.update_self, sum_exp_update]
      congr 1; ring
    have hdiv : HasDerivAt (fun s ↦ Real.exp s / (C + Real.exp s))
        ((Real.exp (η k) * (C + Real.exp (η k)) - Real.exp (η k) * Real.exp (η k)) /
          (C + Real.exp (η k)) ^ 2) (η k) :=
      (Real.hasDerivAt_exp (η k)).div hden hCDne
    have hval : (Real.exp (η k) * (C + Real.exp (η k)) - Real.exp (η k) * Real.exp (η k)) /
        (C + Real.exp (η k)) ^ 2 =
        (if k = k then multinomialProb η k else 0) -
          multinomialProb η k * multinomialProb η k := by
      simp only [↓reduceIte, multinomialProb_apply]
      change (Real.exp (η k) * (C + Real.exp (η k)) - Real.exp (η k) * Real.exp (η k)) /
          (C + Real.exp (η k)) ^ 2 =
        Real.exp (η k) / D - Real.exp (η k) / D * (Real.exp (η k) / D)
      rw [hCD]
      field_simp [hDne]
    rw [hval] at hdiv
    rwa [hfn]
  · have hfn : (fun s ↦ multinomialProb (Function.update η l s) k) =
        fun s ↦ Real.exp (η k) / (C + Real.exp s) := by
      ext s
      rw [multinomialProb_apply, Function.update_of_ne hkl, sum_exp_update]
      congr 1; ring
    have hdiv : HasDerivAt (fun s ↦ Real.exp (η k) / (C + Real.exp s))
        ((0 * (C + Real.exp (η l)) - Real.exp (η k) * Real.exp (η l)) /
          (C + Real.exp (η l)) ^ 2) (η l) :=
      (hasDerivAt_const (η l) (Real.exp (η k))).div hden hCDne
    have hval : (0 * (C + Real.exp (η l)) - Real.exp (η k) * Real.exp (η l)) /
        (C + Real.exp (η l)) ^ 2 =
        (if k = l then multinomialProb η k else 0) -
          multinomialProb η k * multinomialProb η l := by
      simp only [hkl, ↓reduceIte, multinomialProb_apply]
      change (0 * (C + Real.exp (η l)) - Real.exp (η k) * Real.exp (η l)) /
          (C + Real.exp (η l)) ^ 2 =
        0 - Real.exp (η k) / D * (Real.exp (η l) / D)
      rw [hCD]
      field_simp [hDne]
      ring
    rw [hval] at hdiv
    rwa [hfn]

/-- Second partial derivative of `multinomialLoss` with respect to $\eta_k$ and $\eta_l$:
$\partial_{\eta_l} \partial_{\eta_k} f(\eta; y) =
\mathbf{1}_{k=l} p_k(\eta) - p_k(\eta) p_l(\eta)$. -/
theorem deriv_deriv_multinomialLoss_update (η y : Fin q → ℝ) (k l : Fin q) :
    deriv (fun s ↦ deriv
        (fun t ↦ multinomialLoss (Function.update (Function.update η l s) k t) y)
        (Function.update η l s k)) (η l) =
      (if k = l then multinomialProb η k else 0) -
        multinomialProb η k * multinomialProb η l := by
  have hinner : (fun s ↦ deriv
      (fun t ↦ multinomialLoss (Function.update (Function.update η l s) k t) y)
      (Function.update η l s k)) =
      fun s ↦ multinomialProb (Function.update η l s) k - y k := by
    ext s
    exact deriv_multinomialLoss_update (Function.update η l s) y k
  rw [hinner]
  exact ((hasDerivAt_multinomialProb_update η k l).sub_const (y k)).deriv

/-- Holding $\eta_l$ fixed for all $l \neq k$, the univariate slice
$t \mapsto f(\eta_{k \leftarrow t}; y)$ of `multinomialLoss` equals the scalar `binomialLoss`
evaluated at the offset-shifted predictor $t - \log\bigl(1 + \sum_{l \neq k} e^{\eta_l}\bigr)$
plus an additive constant independent of $t$. -/
theorem multinomialLoss_update_eq_binomialLoss_add_offset (η y : Fin q → ℝ) (k : Fin q) (t : ℝ) :
    multinomialLoss (Function.update η k t) y =
      binomialLoss (t - Real.log (1 + ∑ l ∈ Finset.univ.erase k, Real.exp (η l))) (y k) +
        ((1 - y k) * Real.log (1 + ∑ l ∈ Finset.univ.erase k, Real.exp (η l)) -
          ∑ l ∈ Finset.univ.erase k, y l * η l) := by
  set C : ℝ := 1 + ∑ l ∈ Finset.univ.erase k, Real.exp (η l)
  have hCpos : 0 < C := by
    have hsum : 0 ≤ ∑ l ∈ Finset.univ.erase k, Real.exp (η l) :=
      Finset.sum_nonneg fun l _ ↦ (Real.exp_pos (η l)).le
    linarith
  have hexp_sub : Real.exp (t - Real.log C) = Real.exp t / C := by
    rw [Real.exp_sub, Real.exp_log hCpos]
  have h1pos : 0 < 1 + Real.exp t / C := by positivity
  have hlog : Real.log (C + Real.exp t) =
      Real.log C + Real.log (1 + Real.exp (t - Real.log C)) := by
    rw [hexp_sub, ← Real.log_mul hCpos.ne' h1pos.ne']
    congr 1
    field_simp [hCpos.ne']
  rw [multinomialLoss_apply, binomialLoss_apply, sum_exp_update, sum_mul_update]
  have harg : 1 + (Real.exp t + ∑ l ∈ Finset.univ.erase k, Real.exp (η l)) = C + Real.exp t := by
    dsimp [C]; ring
  rw [harg, hlog]
  ring

end SoftmaxAndDerivatives

/-! ### Per-observation and empirical intercept Hessians, positive definiteness, and Böhning -/

section InterceptHessian

variable {n q : ℕ}

/-- Per-observation multinomial intercept covariance block
$\mathrm{diag}(p) - p p^\top \in \mathbb{R}^{q \times q}$. -/
def multinomialObsHessian (p : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

theorem multinomialObsHessian_def (p : Fin q → ℝ) :
    multinomialObsHessian p = Matrix.diagonal p - Matrix.vecMulVec p p :=
  (rfl)

@[simp]
theorem multinomialObsHessian_apply (p : Fin q → ℝ) (k l : Fin q) :
    multinomialObsHessian p k l = (if k = l then p k else 0) - p k * p l := by
  simp [multinomialObsHessian_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Diagonal entry $p_k(1 - p_k)$ of `multinomialObsHessian`. -/
theorem multinomialObsHessian_diag (p : Fin q → ℝ) (k : Fin q) :
    multinomialObsHessian p k k = p k * (1 - p k) := by
  simp only [multinomialObsHessian_apply, ↓reduceIte]
  ring

/-- Off-diagonal entry $-p_k p_l$ ($k \neq l$) of `multinomialObsHessian`. -/
theorem multinomialObsHessian_offDiag (p : Fin q → ℝ) {k l : Fin q} (hkl : k ≠ l) :
    multinomialObsHessian p k l = -(p k * p l) := by
  simp [hkl]

/-- The second partial derivatives of `multinomialLoss` form the matrix
`multinomialObsHessian (multinomialProb η)`. -/
theorem deriv_deriv_multinomialLoss_eq_obsHessian (η y : Fin q → ℝ) (k l : Fin q) :
    deriv (fun s ↦ deriv
        (fun t ↦ multinomialLoss (Function.update (Function.update η l s) k t) y)
        (Function.update η l s k)) (η l) =
      multinomialObsHessian (multinomialProb η) k l := by
  rw [deriv_deriv_multinomialLoss_update, multinomialObsHessian_apply]

/-- Empirical $(K - 1) \times (K - 1)$ multinomial intercept Hessian
$H_{00} = \frac{1}{n} \sum_{i=1}^n \bigl(\mathrm{diag}(P_i) - P_i P_i^\top\bigr)$. -/
noncomputable def multinomialInterceptHessian (P : Fin n → Fin q → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, multinomialObsHessian (P i)

theorem multinomialInterceptHessian_def (P : Fin n → Fin q → ℝ) :
    multinomialInterceptHessian P = (n : ℝ)⁻¹ • ∑ i : Fin n, multinomialObsHessian (P i) :=
  (rfl)

@[simp]
theorem multinomialInterceptHessian_apply (P : Fin n → Fin q → ℝ) (k l : Fin q) :
    multinomialInterceptHessian P k l =
      (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialObsHessian (P i) k l := by
  simp [multinomialInterceptHessian_def, Matrix.sum_apply]

/-- Symmetry (`Matrix.IsHermitian`) of `multinomialObsHessian p`. -/
theorem isHermitian_multinomialObsHessian (p : Fin q → ℝ) :
    (multinomialObsHessian p).IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, star_trivial, multinomialObsHessian_apply]
  by_cases hkl : k = l
  · subst hkl; simp
  · have hlk : l ≠ k := Ne.symm hkl
    simp [hkl, hlk, mul_comm]

/-- Symmetry (`Matrix.IsHermitian`) of `multinomialInterceptHessian P`. -/
theorem isHermitian_multinomialInterceptHessian (P : Fin n → Fin q → ℝ) :
    (multinomialInterceptHessian P).IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, star_trivial, multinomialInterceptHessian_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congrFun (congrFun (isHermitian_multinomialObsHessian (P i)) k) l
  simpa [Matrix.conjTranspose_apply] using h

/-- Quadratic form identity
$v^\top (\mathrm{diag}(p) - p p^\top) v =
\sum_{k=1}^q p_k v_k^2 - \bigl(\sum_{k=1}^q p_k v_k\bigr)^2$. -/
theorem dotProduct_multinomialObsHessian_mulVec (p v : Fin q → ℝ) :
    v ⬝ᵥ (multinomialObsHessian p *ᵥ v) =
      (∑ k : Fin q, p k * v k ^ 2) - (∑ k : Fin q, p k * v k) ^ 2 := by
  rw [multinomialObsHessian_def, Matrix.sub_mulVec, dotProduct_sub]
  have hdiag : v ⬝ᵥ (Matrix.diagonal p *ᵥ v) = ∑ k : Fin q, p k * v k ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hrank1 : v ⬝ᵥ (Matrix.vecMulVec p p *ᵥ v) = (∑ k : Fin q, p k * v k) ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiag, hrank1]

/-- Variance decomposition on the $(q + 1)$-simplex (with $v_K = 0$ and
$p_K = 1 - \sum_{k=1}^q p_k$):
$v^\top (\mathrm{diag}(p) - p p^\top) v =
\sum_{k=1}^q p_k (v_k - \bar v)^2 + (1 - \sum_{k=1}^q p_k) \bar v^2$
where $\bar v = \sum_{l=1}^q p_l v_l$. -/
theorem dotProduct_multinomialObsHessian_mulVec_eq_variance (p v : Fin q → ℝ) :
    v ⬝ᵥ (multinomialObsHessian p *ᵥ v) =
      (∑ k : Fin q, p k * (v k - ∑ l : Fin q, p l * v l) ^ 2) +
        (1 - ∑ k : Fin q, p k) * (∑ l : Fin q, p l * v l) ^ 2 := by
  set μ : ℝ := ∑ l : Fin q, p l * v l
  rw [dotProduct_multinomialObsHessian_mulVec]
  have hexp : (∑ k : Fin q, p k * (v k - μ) ^ 2) =
      (∑ k : Fin q, p k * v k ^ 2) - 2 * μ * (∑ k : Fin q, p k * v k) +
        (∑ k : Fin q, p k) * μ ^ 2 := by
    have hterm : ∀ k : Fin q,
        p k * (v k - μ) ^ 2 = p k * v k ^ 2 - 2 * μ * (p k * v k) + p k * μ ^ 2 := fun k ↦ by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  rw [hexp]
  change (∑ k : Fin q, p k * v k ^ 2) - μ ^ 2 =
    (∑ k : Fin q, p k * v k ^ 2 - 2 * μ * μ + (∑ k : Fin q, p k) * μ ^ 2) +
      (1 - ∑ k : Fin q, p k) * μ ^ 2
  ring

/-- Positive semidefiniteness of `multinomialObsHessian p` for nonnegative sub-simplex weights
($p_k \ge 0$ and $\sum_{k=1}^q p_k \le 1$). -/
theorem posSemidef_multinomialObsHessian {p : Fin q → ℝ} (hp : ∀ k : Fin q, 0 ≤ p k)
    (hsum : ∑ k : Fin q, p k ≤ 1) :
    (multinomialObsHessian p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_multinomialObsHessian p)
    fun v ↦ ?_
  change 0 ≤ v ⬝ᵥ (multinomialObsHessian p *ᵥ v)
  rw [dotProduct_multinomialObsHessian_mulVec_eq_variance]
  have h1 : 0 ≤ ∑ k : Fin q, p k * (v k - ∑ l : Fin q, p l * v l) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)
  have h2 : 0 ≤ (1 - ∑ k : Fin q, p k) * (∑ l : Fin q, p l * v l) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hsum) (sq_nonneg _)
  linarith

/-- Positive semidefiniteness of `multinomialInterceptHessian P` when every observation's weight
vector lies in the probability simplex ($P_{ik} \ge 0$ and $\sum_k P_{ik} \le 1$). -/
theorem posSemidef_multinomialInterceptHessian {P : Fin n → Fin q → ℝ}
    (hP : ∀ i : Fin n, ∀ k : Fin q, 0 ≤ P i k)
    (hsum : ∀ i : Fin n, ∑ k : Fin q, P i k ≤ 1) :
    (multinomialInterceptHessian P).PosSemidef := by
  rw [multinomialInterceptHessian_def]
  exact (Matrix.posSemidef_sum Finset.univ
    fun i _ ↦ posSemidef_multinomialObsHessian (hP i) (hsum i)).smul (by positivity)

/-- Strict positive definiteness of `multinomialObsHessian p` for strictly positive simplex weights
($p_k > 0$ for all $k$ and $p_K = 1 - \sum_{k=1}^q p_k > 0$). -/
theorem posDef_multinomialObsHessian {p : Fin q → ℝ} (hp : ∀ k : Fin q, 0 < p k)
    (hsum : ∑ k : Fin q, p k < 1) :
    (multinomialObsHessian p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_multinomialObsHessian p)
    fun v hv ↦ ?_
  change 0 < v ⬝ᵥ (multinomialObsHessian p *ᵥ v)
  rw [dotProduct_multinomialObsHessian_mulVec_eq_variance]
  set μ : ℝ := ∑ l : Fin q, p l * v l
  have h1 : 0 ≤ ∑ k : Fin q, p k * (v k - μ) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k).le (sq_nonneg _)
  have hpK : 0 < 1 - ∑ k : Fin q, p k := sub_pos.mpr hsum
  have h2 : 0 ≤ (1 - ∑ k : Fin q, p k) * μ ^ 2 := mul_nonneg hpK.le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hμ0 : μ = 0 := by
    have hmul0 : (1 - ∑ k : Fin q, p k) * μ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hbad | hsq
    · linarith
    · exact sq_eq_zero_iff.mp hsq
  have hsum0 : ∑ k : Fin q, p k * (v k - μ) ^ 2 = 0 := by linarith
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
    fun k _ ↦ mul_nonneg (hp k).le (sq_nonneg (v k - μ))).mp hsum0
  apply hv
  ext k
  have hk := hall0 k (Finset.mem_univ k)
  rw [hμ0, sub_zero] at hk
  rcases mul_eq_zero.mp hk with hpk | hvk
  · exact absurd hpk (hp k).ne'
  · exact sq_eq_zero_iff.mp hvk

/-- Strict positive definiteness of `multinomialInterceptHessian P` on nonempty data ($n > 0$) with
strictly positive simplex probabilities ($P_{ik} > 0$ and $\sum_k P_{ik} < 1$). -/
theorem posDef_multinomialInterceptHessian (hn : 0 < n) {P : Fin n → Fin q → ℝ}
    (hP : ∀ i : Fin n, ∀ k : Fin q, 0 < P i k)
    (hsum : ∀ i : Fin n, ∑ k : Fin q, P i k < 1) :
    (multinomialInterceptHessian P).PosDef := by
  rw [multinomialInterceptHessian_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  exact (Matrix.posDef_sum hne
    fun i _ ↦ posDef_multinomialObsHessian (hP i) (hsum i)).smul hpos

/-- Quadratic upper bound $v^\top (\mathrm{diag}(p) - p p^\top) v \le \frac{1}{2} \|v\|_2^2$
establishing the Böhning curvature constant $L_0 = 1/2$ for every probability vector on the
$(q + 1)$-simplex. -/
theorem dotProduct_multinomialObsHessian_mulVec_le_half {p : Fin q → ℝ}
    (hp : ∀ k : Fin q, 0 ≤ p k) (hsum : ∑ k : Fin q, p k ≤ 1) (v : Fin q → ℝ) :
    v ⬝ᵥ (multinomialObsHessian p *ᵥ v) ≤ (1 / 2 : ℝ) * (v ⬝ᵥ v) := by
  by_cases hq : q = 0
  · subst hq
    simp [dotProduct]
  · have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hq⟩, Finset.mem_univ _⟩
    obtain ⟨kMax, _, hkMax⟩ := Finset.exists_max_image Finset.univ v hne
    obtain ⟨kMin, _, hkMin⟩ := Finset.exists_min_image Finset.univ v hne
    set M : ℝ := max (v kMax) 0
    set m : ℝ := min (v kMin) 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hm0 : m ≤ 0 := min_le_right _ _
    have hv_bounds : ∀ k : Fin q, m ≤ v k ∧ v k ≤ M := fun k ↦
      ⟨(min_le_left _ _).trans (hkMin k (Finset.mem_univ k)),
        (hkMax k (Finset.mem_univ k)).trans (le_max_left _ _)⟩
    have hv_sq : ∀ k : Fin q, p k * v k ^ 2 ≤ p k * ((M + m) * v k - M * m) := by
      intro k
      obtain ⟨hlo, hhi⟩ := hv_bounds k
      have hprod : 0 ≤ (M - v k) * (v k - m) := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)
      exact mul_le_mul_of_nonneg_left (by nlinarith) (hp k)
    have hsum_sq : ∑ k : Fin q, p k * v k ^ 2 ≤
        (M + m) * (∑ k : Fin q, p k * v k) - M * m * (∑ k : Fin q, p k) := by
      calc
        ∑ k : Fin q, p k * v k ^ 2
            ≤ ∑ k : Fin q, p k * ((M + m) * v k - M * m) :=
              Finset.sum_le_sum fun k _ ↦ hv_sq k
        _ = (M + m) * (∑ k : Fin q, p k * v k) - M * m * (∑ k : Fin q, p k) := by
              have hlin : ∀ k : Fin q,
                  p k * ((M + m) * v k - M * m) =
                    (M + m) * (p k * v k) - M * m * p k := fun k ↦ by ring
              simp only [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hMm_nonneg : 0 ≤ -(M * m) := by nlinarith
    have hpop : (∑ k : Fin q, p k * v k ^ 2) - (∑ k : Fin q, p k * v k) ^ 2 ≤
        (M - m) ^ 2 / 4 := by
      set μ : ℝ := ∑ k : Fin q, p k * v k
      have h1 : -(M * m) * (∑ k : Fin q, p k) ≤ -(M * m) * 1 :=
        mul_le_mul_of_nonneg_left hsum hMm_nonneg
      have hsq_mid : 0 ≤ (μ - (M + m) / 2) ^ 2 := sq_nonneg _
      nlinarith
    have hrange_le : (M - m) ^ 2 / 4 ≤ (1 / 2 : ℝ) * ∑ k : Fin q, v k ^ 2 := by
      have hkMax_le : v kMax ^ 2 ≤ ∑ k : Fin q, v k ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ kMax)
      have hkMin_le : v kMin ^ 2 ≤ ∑ k : Fin q, v k ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ kMin)
      by_cases hposM : v kMax ≤ 0
      · have hMeq : M = 0 := max_eq_right hposM
        have hmeq : m = v kMin := min_eq_left ((hkMin kMax (Finset.mem_univ kMax)).trans hposM)
        rw [hMeq, hmeq]
        nlinarith
      · push Not at hposM
        by_cases hnegm : 0 ≤ v kMin
        · have hmeq : m = 0 := min_eq_right hnegm
          have hMeq : M = v kMax := max_eq_left hposM.le
          rw [hMeq, hmeq]
          nlinarith
        · push Not at hnegm
          have hMeq : M = v kMax := max_eq_left hposM.le
          have hmeq : m = v kMin := min_eq_left hnegm.le
          have hne_idx : kMax ≠ kMin := fun heq ↦ by linarith [heq ▸ hposM]
          have hpair : v kMax ^ 2 + v kMin ^ 2 ≤ ∑ k : Fin q, v k ^ 2 := by
            have hsub : ({kMax, kMin} : Finset (Fin q)) ⊆ Finset.univ := Finset.subset_univ _
            calc
              v kMax ^ 2 + v kMin ^ 2
                  = ∑ k ∈ ({kMax, kMin} : Finset (Fin q)), v k ^ 2 := by
                    rw [Finset.sum_pair hne_idx]
              _ ≤ ∑ k : Fin q, v k ^ 2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ sq_nonneg (v k)
          rw [hMeq, hmeq]
          have hsum_sq_nonneg : 0 ≤ (v kMax + v kMin) ^ 2 := sq_nonneg _
          nlinarith
    rw [dotProduct_multinomialObsHessian_mulVec]
    have hvv : v ⬝ᵥ v = ∑ k : Fin q, v k ^ 2 := by
      simp only [dotProduct, sq]
    rw [hvv]
    exact hpop.trans hrange_le

/-- Per-observation Böhning majorant: $\frac{1}{2} I_q - (\mathrm{diag}(p) - p p^\top)$ is positive
semidefinite whenever $p_k \ge 0$ and $\sum_{k=1}^q p_k \le 1$. -/
theorem posSemidef_half_one_sub_multinomialObsHessian {p : Fin q → ℝ}
    (hp : ∀ k : Fin q, 0 ≤ p k) (hsum : ∑ k : Fin q, p k ≤ 1) :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) - multinomialObsHessian p).PosSemidef := by
  have hsymm :
      ((1 / 2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) - multinomialObsHessian p).IsHermitian :=
    ((Matrix.isHermitian_one (α := ℝ) (n := Fin q)).smul (IsSelfAdjoint.all (1 / 2 : ℝ))).sub
      (isHermitian_multinomialObsHessian p)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  change 0 ≤ v ⬝ᵥ (((1 / 2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) - multinomialObsHessian p) *ᵥ v)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  exact dotProduct_multinomialObsHessian_mulVec_le_half hp hsum v

/-- Empirical Böhning global majorant $H_{00} \preceq \frac{1}{2} I_q$:
$\frac{1}{2} I_q - \mathrm{multinomialInterceptHessian}\,P$ is positive semidefinite whenever
every observation's weights satisfy $P_{ik} \ge 0$ and $\sum_{k=1}^q P_{ik} \le 1$. -/
theorem posSemidef_half_one_sub_multinomialInterceptHessian {P : Fin n → Fin q → ℝ}
    (hP : ∀ i : Fin n, ∀ k : Fin q, 0 ≤ P i k)
    (hsum : ∀ i : Fin n, ∑ k : Fin q, P i k ≤ 1) :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) -
      multinomialInterceptHessian P).PosSemidef := by
  by_cases hn : n = 0
  · subst hn
    have hzero : multinomialInterceptHessian P = 0 := by
      simp [multinomialInterceptHessian_def]
    rw [hzero, sub_zero]
    exact Matrix.PosSemidef.one.smul (by positivity)
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hrewrite :
        (1 / 2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) - multinomialInterceptHessian P =
          (n : ℝ)⁻¹ • ∑ i : Fin n,
            ((1 / 2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) - multinomialObsHessian (P i)) := by
      ext k l
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        multinomialInterceptHessian_apply, smul_eq_mul]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hnR]
    rw [hrewrite]
    exact (Matrix.posSemidef_sum Finset.univ
      fun i _ ↦ posSemidef_half_one_sub_multinomialObsHessian (hP i) (hsum i)).smul (by positivity)

end InterceptHessian

/-! ### Matrix Schur-coupling residual and eigenmode attenuation -/

section MatrixSchurResidual

variable {m q : ℕ}

/-- Matrix curvature ratio $Q = L_0^{-1} H_{00}$ comparing the intercept Hessian block $H_{00}$
against a scalar global majorant $L_0 I_q$. -/
noncomputable def curvatureRatioMatrix (L0 : ℝ) (H00 : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  L0⁻¹ • H00

theorem curvatureRatioMatrix_def (L0 : ℝ) (H00 : Matrix (Fin q) (Fin q) ℝ) :
    curvatureRatioMatrix L0 H00 = L0⁻¹ • H00 :=
  (rfl)

@[simp]
theorem curvatureRatioMatrix_apply (L0 : ℝ) (H00 : Matrix (Fin q) (Fin q) ℝ) (k l : Fin q) :
    curvatureRatioMatrix L0 H00 k l = L0⁻¹ * H00 k l :=
  (rfl)

/-- Symmetry (`Matrix.IsHermitian`) of `curvatureRatioMatrix L0 H00` when `H00` is symmetric. -/
theorem isHermitian_curvatureRatioMatrix (L0 : ℝ) {H00 : Matrix (Fin q) (Fin q) ℝ}
    (hH00 : H00.IsHermitian) : (curvatureRatioMatrix L0 H00).IsHermitian := by
  rw [curvatureRatioMatrix_def]
  exact hH00.smul (IsSelfAdjoint.all L0⁻¹)

/-- Leading-order profiled coefficient gradient
$g_\beta^{\mathrm{prof}} = g_\beta - H_{\beta 0} H_{00}^{-1} g_0$
obtained after a full Newton block step $\delta = -H_{00}^{-1} g_0$ on the intercept. -/
noncomputable def profiledBlockGrad (gβ : Fin m → ℝ) (Hβ0 : Matrix (Fin m) (Fin q) ℝ)
    (H00 : Matrix (Fin q) (Fin q) ℝ) (g0 : Fin q → ℝ) : Fin m → ℝ :=
  gβ - Hβ0 *ᵥ (H00⁻¹ *ᵥ g0)

theorem profiledBlockGrad_def (gβ : Fin m → ℝ) (Hβ0 : Matrix (Fin m) (Fin q) ℝ)
    (H00 : Matrix (Fin q) (Fin q) ℝ) (g0 : Fin q → ℝ) :
    profiledBlockGrad gβ Hβ0 H00 g0 = gβ - Hβ0 *ᵥ (H00⁻¹ *ᵥ g0) :=
  (rfl)

@[simp]
theorem profiledBlockGrad_apply (gβ : Fin m → ℝ) (Hβ0 : Matrix (Fin m) (Fin q) ℝ)
    (H00 : Matrix (Fin q) (Fin q) ℝ) (g0 : Fin q → ℝ) (j : Fin m) :
    profiledBlockGrad gβ Hβ0 H00 g0 j = gβ j - (Hβ0 *ᵥ (H00⁻¹ *ᵥ g0)) j :=
  (rfl)

/-- Leading-order gradient-strategy coefficient gradient
$g_\beta^{\mathrm{grad}} = g_\beta - L_0^{-1} H_{\beta 0} g_0$ obtained after a majorized gradient
intercept step $\delta = -L_0^{-1} g_0$. -/
noncomputable def gradientBlockGrad (gβ : Fin m → ℝ) (Hβ0 : Matrix (Fin m) (Fin q) ℝ)
    (L0 : ℝ) (g0 : Fin q → ℝ) : Fin m → ℝ :=
  gβ - L0⁻¹ • (Hβ0 *ᵥ g0)

theorem gradientBlockGrad_def (gβ : Fin m → ℝ) (Hβ0 : Matrix (Fin m) (Fin q) ℝ)
    (L0 : ℝ) (g0 : Fin q → ℝ) :
    gradientBlockGrad gβ Hβ0 L0 g0 = gβ - L0⁻¹ • (Hβ0 *ᵥ g0) :=
  (rfl)

@[simp]
theorem gradientBlockGrad_apply (gβ : Fin m → ℝ) (Hβ0 : Matrix (Fin m) (Fin q) ℝ)
    (L0 : ℝ) (g0 : Fin q → ℝ) (j : Fin m) :
    gradientBlockGrad gβ Hβ0 L0 g0 j = gβ j - L0⁻¹ * (Hβ0 *ᵥ g0) j :=
  (rfl)

/-- Matrix gradient-strategy factorization
$g_\beta^{\mathrm{grad}} = g_\beta - H_{\beta 0} H_{00}^{-1} Q g_0$ where $Q = L_0^{-1} H_{00}$,
valid whenever $H_{00}$ is invertible. -/
theorem gradientBlockGrad_eq_sub_curvatureRatioMatrix (gβ : Fin m → ℝ)
    (Hβ0 : Matrix (Fin m) (Fin q) ℝ) {H00 : Matrix (Fin q) (Fin q) ℝ} (hH00 : IsUnit H00)
    (L0 : ℝ) (g0 : Fin q → ℝ) :
    gradientBlockGrad gβ Hβ0 L0 g0 =
      gβ - Hβ0 *ᵥ (H00⁻¹ *ᵥ (curvatureRatioMatrix L0 H00 *ᵥ g0)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det H00).mp hH00
  rw [gradientBlockGrad_def, curvatureRatioMatrix_def, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H00 hdet, Matrix.one_mulVec, Matrix.mulVec_smul]

/-- Matrix Schur-coupling residual identity
$g_\beta^{\mathrm{grad}} - g_\beta^{\mathrm{prof}} = H_{\beta 0} H_{00}^{-1} (I_q - Q) g_0$
showing that the gradient strategy leaves behind the unattenuated $(I_q - L_0^{-1} H_{00})$ fraction
of Newton's intercept correction mapped through $H_{\beta 0} H_{00}^{-1}$. -/
theorem gradientBlockGrad_sub_profiledBlockGrad (gβ : Fin m → ℝ)
    (Hβ0 : Matrix (Fin m) (Fin q) ℝ) {H00 : Matrix (Fin q) (Fin q) ℝ} (hH00 : IsUnit H00)
    (L0 : ℝ) (g0 : Fin q → ℝ) :
    gradientBlockGrad gβ Hβ0 L0 g0 - profiledBlockGrad gβ Hβ0 H00 g0 =
      Hβ0 *ᵥ (H00⁻¹ *ᵥ (((1 : Matrix (Fin q) (Fin q) ℝ) - curvatureRatioMatrix L0 H00) *ᵥ g0)) := by
  rw [gradientBlockGrad_eq_sub_curvatureRatioMatrix gβ Hβ0 hH00 L0 g0, profiledBlockGrad_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
  abel

/-- For any nonzero eigenvector $u$ of $H_{00}$ with eigenvalue $\lambda_r$
($H_{00} u = \lambda_r u$) under $0 \preceq H_{00} \preceq L_0 I_q$ ($L_0 > 0$),
$Q u = (\lambda_r / L_0) u$ and the eigenmode retention fraction satisfies
$\lambda_r / L_0 \in [0, 1]$. -/
theorem eigenmode_curvatureRatioMatrix_mem_Icc {H00 : Matrix (Fin q) (Fin q) ℝ} {L0 lam : ℝ}
    {u : Fin q → ℝ} (hpsd : H00.PosSemidef)
    (hmaj : (L0 • (1 : Matrix (Fin q) (Fin q) ℝ) - H00).PosSemidef) (hL0 : 0 < L0)
    (hu : u ≠ 0) (heig : H00 *ᵥ u = lam • u) :
    curvatureRatioMatrix L0 H00 *ᵥ u = (lam / L0) • u ∧ lam / L0 ∈ Set.Icc 0 1 := by
  have hQu : curvatureRatioMatrix L0 H00 *ᵥ u = (lam / L0) • u := by
    rw [curvatureRatioMatrix_def, Matrix.smul_mulVec, heig, smul_smul, inv_mul_eq_div]
  have hu_pos : 0 < u ⬝ᵥ u := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (u k)) fun h ↦
      hu (funext fun k ↦ mul_self_eq_zero.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_self_nonneg (u l)).mp h.symm k
      (Finset.mem_univ k)
  have hlam_nonneg : 0 ≤ lam := by
    have h0 : 0 ≤ u ⬝ᵥ (H00 *ᵥ u) := by
      simpa using hpsd.dotProduct_mulVec_nonneg u
    rw [heig, dotProduct_smul, smul_eq_mul] at h0
    exact nonneg_of_mul_nonneg_left h0 hu_pos
  have hlam_le : lam ≤ L0 := by
    have h1 : 0 ≤ u ⬝ᵥ ((L0 • (1 : Matrix (Fin q) (Fin q) ℝ) - H00) *ᵥ u) := by
      simpa using hmaj.dotProduct_mulVec_nonneg u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have hsub : 0 ≤ (L0 - lam) * (u ⬝ᵥ u) := by linarith
    linarith [nonneg_of_mul_nonneg_left hsub hu_pos]
  exact ⟨hQu, div_nonneg hlam_nonneg hL0.le, (div_le_one hL0).mpr hlam_le⟩

/-- Positive semidefiniteness of $Q = L_0^{-1} H_{00}$ for $H_{00} \succeq 0$ and $L_0 \ge 0$. -/
theorem posSemidef_curvatureRatioMatrix {H00 : Matrix (Fin q) (Fin q) ℝ} (hpsd : H00.PosSemidef)
    {L0 : ℝ} (hL0 : 0 ≤ L0) :
    (curvatureRatioMatrix L0 H00).PosSemidef := by
  rw [curvatureRatioMatrix_def]
  exact hpsd.smul (inv_nonneg.mpr hL0)

/-- Positive semidefiniteness of $I_q - Q = I_q - L_0^{-1} H_{00}$ under the scalar majorant
$H_{00} \preceq L_0 I_q$ ($L_0 > 0$). -/
theorem posSemidef_one_sub_curvatureRatioMatrix {H00 : Matrix (Fin q) (Fin q) ℝ} {L0 : ℝ}
    (hmaj : (L0 • (1 : Matrix (Fin q) (Fin q) ℝ) - H00).PosSemidef) (hL0 : 0 < L0) :
    ((1 : Matrix (Fin q) (Fin q) ℝ) - curvatureRatioMatrix L0 H00).PosSemidef := by
  have heq : (1 : Matrix (Fin q) (Fin q) ℝ) - curvatureRatioMatrix L0 H00 =
      L0⁻¹ • (L0 • (1 : Matrix (Fin q) (Fin q) ℝ) - H00) := by
    rw [curvatureRatioMatrix_def, smul_sub, inv_smul_smul₀ hL0.ne']
  rw [heq]
  exact hmaj.smul (inv_nonneg.mpr hL0.le)

/-- Spectral-theorem eigenmode decomposition of $Q = L_0^{-1} H_{00}$ and $I_q - Q$ under
$0 \preceq H_{00} \preceq L_0 I_q$ ($L_0 > 0$): in every orthonormal eigenvector mode
$u_r = \mathrm{eigenvectorBasis}_r(H_{00})$ with eigenvalue $\lambda_r$, the gradient strategy
retains $Q u_r = (\lambda_r / L_0) u_r$, leaves $(I_q - Q) u_r = (1 - \lambda_r / L_0) u_r$,
and satisfies $\lambda_r / L_0 \in [0, 1]$. -/
theorem eigenvalues_curvatureRatioMatrix_mem_Icc {H00 : Matrix (Fin q) (Fin q) ℝ} {L0 : ℝ}
    (hpsd : H00.PosSemidef)
    (hmaj : (L0 • (1 : Matrix (Fin q) (Fin q) ℝ) - H00).PosSemidef) (hL0 : 0 < L0)
    (r : Fin q) :
    let u : Fin q → ℝ := ⇑(hpsd.isHermitian.eigenvectorBasis r)
    curvatureRatioMatrix L0 H00 *ᵥ u = (hpsd.isHermitian.eigenvalues r / L0) • u ∧
      ((1 : Matrix (Fin q) (Fin q) ℝ) - curvatureRatioMatrix L0 H00) *ᵥ u =
        (1 - hpsd.isHermitian.eigenvalues r / L0) • u ∧
      hpsd.isHermitian.eigenvalues r / L0 ∈ Set.Icc 0 1 := by
  dsimp only
  set u : Fin q → ℝ := ⇑(hpsd.isHermitian.eigenvectorBasis r)
  have hu : u ≠ 0 := by
    intro h0
    apply hpsd.isHermitian.eigenvectorBasis.orthonormal.ne_zero r
    ext k
    exact congrFun h0 k
  have heig : H00 *ᵥ u = (hpsd.isHermitian.eigenvalues r) • u :=
    hpsd.isHermitian.mulVec_eigenvectorBasis r
  obtain ⟨hQu, hmem⟩ := eigenmode_curvatureRatioMatrix_mem_Icc hpsd hmaj hL0 hu heig
  have hsub : ((1 : Matrix (Fin q) (Fin q) ℝ) - curvatureRatioMatrix L0 H00) *ᵥ u =
      (1 - hpsd.isHermitian.eigenvalues r / L0) • u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hQu, sub_smul, one_smul]
  exact ⟨hQu, hsub, hmem⟩

/-- Along the $r$-th orthonormal eigenvector $u_r$ of an invertible positive semidefinite
intercept Hessian $H_{00}$, the gradient-vs-profiled coefficient gradient residual scales
Newton's mapped correction $H_{\beta 0} H_{00}^{-1} u_r$ by $1 - \lambda_r / L_0$. -/
theorem gradientBlockGrad_sub_profiledBlockGrad_eigenvectorBasis (gβ : Fin m → ℝ)
    (Hβ0 : Matrix (Fin m) (Fin q) ℝ) {H00 : Matrix (Fin q) (Fin q) ℝ} (hpsd : H00.PosSemidef)
    (hunit : IsUnit H00) (L0 : ℝ) (r : Fin q) :
    let u : Fin q → ℝ := ⇑(hpsd.isHermitian.eigenvectorBasis r)
    gradientBlockGrad gβ Hβ0 L0 u - profiledBlockGrad gβ Hβ0 H00 u =
      (1 - hpsd.isHermitian.eigenvalues r / L0) • (Hβ0 *ᵥ (H00⁻¹ *ᵥ u)) := by
  dsimp only
  set u : Fin q → ℝ := ⇑(hpsd.isHermitian.eigenvectorBasis r)
  have hQu : curvatureRatioMatrix L0 H00 *ᵥ u = (hpsd.isHermitian.eigenvalues r / L0) • u := by
    rw [curvatureRatioMatrix_def, Matrix.smul_mulVec, hpsd.isHermitian.mulVec_eigenvectorBasis r,
      smul_smul, inv_mul_eq_div]
  have hsub : ((1 : Matrix (Fin q) (Fin q) ℝ) - curvatureRatioMatrix L0 H00) *ᵥ u =
      (1 - hpsd.isHermitian.eigenvalues r / L0) • u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hQu, sub_smul, one_smul]
  rw [gradientBlockGrad_sub_profiledBlockGrad gβ Hβ0 hunit L0 u, hsub, Matrix.mulVec_smul,
    Matrix.mulVec_smul]

/-- For any symmetric $H_{00}$ and positive scalar $L_0 > 0$, the ascending eigenvalues of
$Q = L_0^{-1} H_{00}$ equal the ascending eigenvalues of $H_{00}$ divided by $L_0$. -/
theorem eigenvaluesInc_curvatureRatioMatrix {H00 : Matrix (Fin q) (Fin q) ℝ}
    (hH00 : H00.IsHermitian) {L0 : ℝ} (hL0 : 0 < L0) (i : Fin (Fintype.card (Fin q))) :
    (isHermitian_curvatureRatioMatrix L0 hH00).eigenvaluesInc i =
      hH00.eigenvaluesInc i / L0 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH00
  set w := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin q))
  set μ : Fin (Fintype.card (Fin q)) → ℝ := fun r ↦ L0⁻¹ * hH00.eigenvalues₀ r
  have hw : ∀ r, (curvatureRatioMatrix L0 H00).toEuclideanLin (w r) = (μ r) • w r := fun r ↦ by
    rw [curvatureRatioMatrix_def, Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply]
    change L0⁻¹ • H00.toEuclideanLin (w r) = (μ r) • w r
    rw [hT.apply_eigenvectorBasis _ r, smul_smul]
    rfl
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_curvatureRatioMatrix L0 hH00))
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin q)) w
    (fun _ _ hrs ↦ mul_le_mul_of_nonneg_left (hH00.eigenvalues₀_antitone hrs)
      (inv_nonneg.mpr hL0.le)) hw
  have hi := congrFun heq i.rev
  simpa only [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀, μ,
    inv_mul_eq_div] using hi

/-- Under $0 \preceq H_{00} \preceq L_0 I_q$ ($L_0 > 0$), every ascending eigenvalue of
$Q = L_0^{-1} H_{00}$ equals $\lambda_{(i)}(H_{00}) / L_0$ and lies in $[0, 1]$. -/
theorem eigenvaluesInc_curvatureRatioMatrix_mem_Icc {H00 : Matrix (Fin q) (Fin q) ℝ} {L0 : ℝ}
    (hpsd : H00.PosSemidef)
    (hmaj : (L0 • (1 : Matrix (Fin q) (Fin q) ℝ) - H00).PosSemidef) (hL0 : 0 < L0)
    (i : Fin (Fintype.card (Fin q))) :
    (isHermitian_curvatureRatioMatrix L0 hpsd.isHermitian).eigenvaluesInc i =
        hpsd.isHermitian.eigenvaluesInc i / L0 ∧
      hpsd.isHermitian.eigenvaluesInc i / L0 ∈ Set.Icc 0 1 ∧
      (isHermitian_curvatureRatioMatrix L0 hpsd.isHermitian).eigenvaluesInc i ∈ Set.Icc 0 1 := by
  have hscale := eigenvaluesInc_curvatureRatioMatrix hpsd.isHermitian hL0 i
  let r : Fin q := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q))) i.rev
  have heval : hpsd.isHermitian.eigenvalues r = hpsd.isHermitian.eigenvaluesInc i := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    exact hpsd.isHermitian.eigenvalues_apply_equivOfCardEq i.rev
  have hmem : hpsd.isHermitian.eigenvaluesInc i / L0 ∈ Set.Icc 0 1 := by
    rw [← heval]
    exact (eigenvalues_curvatureRatioMatrix_mem_Icc hpsd hmaj hL0 r).2.2
  exact ⟨hscale, hmem, hscale.symm ▸ hmem⟩

/-- Specialization of the spectral eigenmode attenuation bound to `multinomialInterceptHessian P`
with Böhning majorant $L_0 = 1/2$: for probability-simplex rows ($P_{ik} \ge 0$,
$\sum_{k=1}^q P_{ik} \le 1$), every eigenmode $u_r$ of $H_{00}$ satisfies
$Q u_r = 2 \lambda_r u_r$, $(I_q - Q) u_r = (1 - 2 \lambda_r) u_r$, and
$\lambda_r / (1 / 2) \in [0, 1]$. -/
theorem eigenvalues_curvatureRatioMatrix_multinomialInterceptHessian_mem_Icc {n : ℕ}
    {P : Fin n → Fin q → ℝ} (hP : ∀ i : Fin n, ∀ k : Fin q, 0 ≤ P i k)
    (hsum : ∀ i : Fin n, ∑ k : Fin q, P i k ≤ 1) (r : Fin q) :
    let hH := isHermitian_multinomialInterceptHessian P
    let u : Fin q → ℝ := ⇑(hH.eigenvectorBasis r)
    curvatureRatioMatrix (1 / 2) (multinomialInterceptHessian P) *ᵥ u =
        (hH.eigenvalues r / (1 / 2)) • u ∧
      ((1 : Matrix (Fin q) (Fin q) ℝ) -
          curvatureRatioMatrix (1 / 2) (multinomialInterceptHessian P)) *ᵥ u =
        (1 - hH.eigenvalues r / (1 / 2)) • u ∧
      hH.eigenvalues r / (1 / 2) ∈ Set.Icc 0 1 :=
  eigenvalues_curvatureRatioMatrix_mem_Icc (posSemidef_multinomialInterceptHessian hP hsum)
    (posSemidef_half_one_sub_multinomialInterceptHessian hP hsum) (by norm_num) r

end MatrixSchurResidual

end Papers.arxiv_2610_18043
