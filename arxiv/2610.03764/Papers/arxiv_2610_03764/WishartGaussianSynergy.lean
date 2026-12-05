module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Liardi, Fernando E. Rosas, Daniele
   Marinazzo, Thomas F. Varley, Michael Gastpar, Pedro A. M. Mediano, "Statistical Dark Matter:
   Synergy is everywhere but is hard to capture", arXiv:2610.03764 (v1),
   https://arxiv.org/abs/2610.03764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2610_03764.DirichletSynergy
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Determinant
import TauCeti.Probability.Distributions.Wishart.Diagonal
import TauCeti.Probability.Distributions.Wishart.Marginal

/-!
# Expected O-Information of Multivariate Gaussian Systems under a Wishart Prior

This module formalizes the continuous Gaussian ensemble analysis of Liardi et al.
(`arXiv:2610.03764v1`, Section "Results: Synergy is prevalent in large systems" and Methods
`\label{sec:wishart}`):

1. **Log-expectation of chi-squared variables** (Methods, unnumbered display after Eq. 22):
   $\mathbb{E}_{Y \sim \chi^2_k}[\log Y] = \log 2 + \psi(k/2)$ for $k > 0$.
2. **Multivariate Gaussian differential entropy and scalar Schur complement** (Methods Eq. 21
   and unnumbered displays after Eqs. 21 and 23):
   $H(\Sigma) = \frac{n}{2}\log(2\pi e) + \frac{1}{2}\log \det \Sigma$,
   $\det \Sigma = \det(\Sigma_{\delta, \delta}) \cdot \rho_i(\Sigma)$, and
   $\Omega(\Sigma) = -2 H(\Sigma) + \sum_{i=1}^n (H(X_i) + R_i(\Sigma))$.
3. **Wishart ensemble expectations** (Methods Eqs. 22–24): for $\Sigma \sim \mathcal{W}(I_n, \nu)$
   with $\nu > n - 1$,
   - $\mathbb{E}[H(\Sigma)] = \frac{n}{2}\log(4\pi e) +
     \frac{1}{2}\sum_{i=1}^n \psi(\frac{\nu - n + i}{2})$ (Methods Eq. 22),
   - $\mathbb{E}[H(X_i)] = \frac{1}{2}\log(4\pi e) + \frac{1}{2}\psi(\frac{\nu}{2})$
     (Methods Eq. 23),
   - $\mathbb{E}[R_i] = \frac{1}{2}\log(4\pi e) + \frac{1}{2}\psi(\frac{\nu - n + 1}{2})$
     (Methods Eq. 24).
4. **Closed-form expected O-information** (Methods Eq. 25 / `\label{eq:o_wish}`):
   $$\mathbb{E}_{\Sigma \sim \mathcal{W}(I_n, \nu)}[\Omega(\Sigma)] =
   \frac{n}{2}\left[\psi\left(\frac{\nu}{2}\right) + \psi\left(\frac{\nu - n + 1}{2}\right)\right]
   - \sum_{i=1}^n \psi\left(\frac{\nu - n + i}{2}\right).$$
5. **Specialization $\nu = n$, digamma sum reduction, and divergence to $-\infty$** (Results,
   unnumbered display after Eq. 5; Methods, unnumbered displays after Eq. 25):
   $\lim_{n \to \infty} \mathbb{E}_{\Sigma \sim \mathcal{W}(I_n, n)}[\Omega(\Sigma)] = -\infty$.

## Main declarations

- `Papers.arxiv_2610_03764.integral_log_chiSquaredMeasure`:
  $\mathbb{E}_{Y \sim \chi^2_k}[\log Y] = \log 2 + \psi(k/2)$.
- `Papers.arxiv_2610_03764.gaussianDiffEntropy`,
  `Papers.arxiv_2610_03764.scalarSchurComplement`,
  `Papers.arxiv_2610_03764.gaussianResidualDiffEntropy`,
  `Papers.arxiv_2610_03764.gaussianOInfo`,
  `Papers.arxiv_2610_03764.gaussianOInfo_eq_residual_form`: Gaussian differential entropy, Schur
  complement determinant factorization, and residual decomposition of $\Omega$.
- `Papers.arxiv_2610_03764.expectedOInfoWishart`,
  `Papers.arxiv_2610_03764.integral_gaussianOInfo_nonsingularWishartMeasure`,
  `Papers.arxiv_2610_03764.integral_gaussianOInfo_wishartGramMeasure`: exact expected
  O-information under nonsingular and Gaussian-Gram Wishart laws (Methods Eq. 25).
- `Papers.arxiv_2610_03764.expectedOInfoWishart_self`,
  `Papers.arxiv_2610_03764.expectedOInfoWishart_self_even`,
  `Papers.arxiv_2610_03764.expectedOInfoWishart_self_odd`,
  `Papers.arxiv_2610_03764.tendsto_expectedOInfoWishart_self_atBot`: specialization $\nu = n$ and
  $\mathcal{O}(n \log n)$ divergence to $-\infty$.

## Source correspondence

- `main.tex` (`arXiv:2610.03764v1`):
  - Results (unnumbered display after Eq. 5) & Methods Eq. 25 (`\label{eq:o_wish}`):
    `expectedOInfoWishart`, `integral_gaussianOInfo_nonsingularWishartMeasure`,
    `expectedOInfoWishart_self`, `tendsto_expectedOInfoWishart_self_atBot`.
  - Methods Eqs. 21–24 and unnumbered displays after Eqs. 21–23: `gaussianDiffEntropy`,
    `gaussianOInfo_eq_residual_form`, `integral_log_chiSquaredMeasure`,
    `expectedGaussianDiffEntropy_wishart`, `expectedMarginalDiffEntropy_wishart`,
    `expectedResidualDiffEntropy_wishart`.
  - Methods (unnumbered displays after Eq. 25): `expectedOInfoWishart_self_even`,
    `expectedOInfoWishart_self_odd`, `expectedOInfoWishart_self_closed`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology TauCeti.Probability

namespace Papers.arxiv_2610_03764

section ChiSquaredLogMoment

/-- Integrability of `Real.log` under `chiSquaredMeasure k` for positive degrees `k > 0`. -/
theorem integrable_log_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    Integrable Real.log (chiSquaredMeasure k) := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk]
  exact integrable_log_gammaMeasure (half_pos hk) (by norm_num)

/-- Expected logarithm of a $\chi^2_k$ random variable (Methods, unnumbered display after Eq. 22):
$\mathbb{E}_{Y \sim \chi^2_k}[\log Y] = \log 2 + \psi(k / 2)$ for $k > 0$. -/
theorem integral_log_chiSquaredMeasure {k : ℝ} (hk : 0 < k) :
    ∫ y, Real.log y ∂chiSquaredMeasure k = Real.log 2 + Real.digamma (k / 2) := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk,
    integral_log_gammaMeasure (half_pos hk) (by norm_num : (0 : ℝ) < 1 / 2),
    one_div, Real.log_inv]
  ring

end ChiSquaredLogMoment

section GaussianDifferentialOInfo

/-- Differential entropy $H(\Sigma) = \frac{n}{2}\log(2\pi e) + \frac{1}{2}\log \det \Sigma$
of a nondegenerate $n$-dimensional Gaussian covariance matrix (Methods Eq. 21). -/
def gaussianDiffEntropy {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log S.det

/-- Definitional unfolding of `gaussianDiffEntropy`. -/
lemma gaussianDiffEntropy_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    gaussianDiffEntropy S =
      (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log S.det := rfl

/-- Agreement of `gaussianDiffEntropy` with `InformationTheory.multivariateDiffEntropy` on
`multivariateGaussian 0 S` when `S.PosDef`. -/
theorem multivariateDiffEntropy_multivariateGaussian_eq_coe {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    multivariateDiffEntropy (multivariateGaussian 0 S) = (gaussianDiffEntropy S : EReal) := by
  rw [multivariateDiffEntropy_multivariateGaussian 0 hS, gaussianDiffEntropy_def, Fintype.card_fin]

/-- Marginal differential entropy $H(X_i) = \frac{1}{2}\log(2\pi e) + \frac{1}{2}\log \Sigma_{ii}$
of the `i`-th coordinate of a Gaussian vector (Methods Eq. 23). -/
def gaussianMarginalDiffEntropy {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (S i i)

/-- Principal $(n-1) \times (n-1)$ leave-one-out submatrix $\Sigma_{\delta, \delta}$ with
$\delta = \{j \mid j \ne i\}$. -/
def leaveOneOutCov {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℝ :=
  S.submatrix Subtype.val Subtype.val

/-- Leave-one-out joint differential entropy $H(\mathbf{X}_{-i})$. -/
def gaussianLeaveOneOutDiffEntropy {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ((n - 1 : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
    2⁻¹ * Real.log (leaveOneOutCov S i).det

/-- Scalar Schur complement
$\rho_i = \Sigma_{ii} - \Sigma_{i, \delta}\Sigma_{\delta, \delta}^{-1}\Sigma_{\delta, i}$
(Methods, unnumbered display after Eq. 23). -/
def scalarSchurComplement {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  S i i -
    (fun j : {j : Fin n // j ≠ i} ↦ S i j.1) ⬝ᵥ
      ((leaveOneOutCov S i)⁻¹ *ᵥ fun j : {j : Fin n // j ≠ i} ↦ S j.1 i)

/-- Conditional (residual) differential entropy $R_i = H(X_i \mid \mathbf{X}_{-i}) =
\frac{1}{2}\log(2\pi e \rho_i)$ (Methods Eq. 24). -/
def gaussianResidualDiffEntropy {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (scalarSchurComplement S i)

/-- O-information $\Omega(\Sigma) = (n - 2) H(\Sigma) + \sum_{i=1}^n (H(X_i) - H(\mathbf{X}_{-i}))$
of a multivariate Gaussian system (Eq. 1). -/
def gaussianOInfo {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((n : ℝ) - 2) * gaussianDiffEntropy S +
    ∑ i : Fin n, (gaussianMarginalDiffEntropy S i - gaussianLeaveOneOutDiffEntropy S i)

/-- Schur determinant factorization $\det \Sigma = \det(\Sigma_{\delta, \delta}) \cdot \rho_i$
and positivity $\rho_i > 0$ for every positive-definite matrix `S`. -/
theorem det_eq_det_leaveOneOutCov_mul_scalarSchurComplement {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (i : Fin n) :
    S.det = (leaveOneOutCov S i).det * scalarSchurComplement S i ∧
      0 < scalarSchurComplement S i := by
  classical
  let e : {j : Fin n // j = i} ⊕ {j : Fin n // j ≠ i} ≃ Fin n := Equiv.sumCompl (· = i)
  have hdet_eq : S.det = (S.submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e S).symm
  let A : Matrix {j : Fin n // j = i} {j : Fin n // j = i} ℝ :=
    (S.submatrix e e).toBlocks₁₁
  let B : Matrix {j : Fin n // j = i} {j : Fin n // j ≠ i} ℝ :=
    (S.submatrix e e).toBlocks₁₂
  let C : Matrix {j : Fin n // j ≠ i} {j : Fin n // j = i} ℝ :=
    (S.submatrix e e).toBlocks₂₁
  let D : Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℝ :=
    (S.submatrix e e).toBlocks₂₂
  have hD_eq : D = leaveOneOutCov S i := rfl
  have hD_posDef : D.PosDef := hD_eq ▸ hS.submatrix Subtype.val_injective
  have hD_unit : IsUnit D.det := isUnit_iff_ne_zero.2 hD_posDef.det_pos.ne'
  let _ : Invertible D := Matrix.invertibleOfIsUnitDet D hD_unit
  have hblock : S.submatrix e e = Matrix.fromBlocks A B C D :=
    (Matrix.fromBlocks_toBlocks (S.submatrix e e)).symm
  have hdet_blocks := Matrix.det_fromBlocks₂₂ A B C D
  have hinv_eq : (⅟D) = D⁻¹ := Matrix.invOf_eq_nonsing_inv D
  have h1x1 : (A - B * ⅟D * C).det = scalarSchurComplement S i := by
    have huniv : (Finset.univ : Finset {j : Fin n // j = i}) = {⟨i, rfl⟩} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun ⟨j, hj⟩ _ ↦ by subst hj; rfl⟩
    rw [Matrix.det_eq_elem_of_subsingleton (A - B * ⅟D * C) ⟨i, rfl⟩,
      Matrix.sub_apply, hinv_eq, scalarSchurComplement, hD_eq]
    simp only [A, B, C, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
      Matrix.submatrix_apply, Matrix.of_apply, e, Equiv.sumCompl_apply_inl,
      Equiv.sumCompl_apply_inr, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hdet_prod : S.det = (leaveOneOutCov S i).det * scalarSchurComplement S i := by
    rw [hdet_eq, hblock, hdet_blocks, h1x1, hD_eq]
  refine ⟨hdet_prod, ?_⟩
  have hS_pos : 0 < S.det := hS.det_pos
  have hD_pos : 0 < (leaveOneOutCov S i).det := (hD_eq ▸ hD_posDef).det_pos
  rw [hdet_prod] at hS_pos
  exact pos_of_mul_pos_right hS_pos hD_pos.le

/-- Residual decomposition of Gaussian O-information (Methods, unnumbered display after Eq. 21):
$\Omega(\Sigma) = -2 H(\Sigma) + \sum_{i=1}^n (H(X_i) + R_i(\Sigma))$. -/
theorem gaussianOInfo_eq_residual_form {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    gaussianOInfo S = -2 * gaussianDiffEntropy S +
      ∑ i : Fin n, (gaussianMarginalDiffEntropy S i + gaussianResidualDiffEntropy S i) := by
  have hres : ∀ i : Fin n,
      gaussianDiffEntropy S - gaussianLeaveOneOutDiffEntropy S i =
        gaussianResidualDiffEntropy S i := by
    intro i
    obtain ⟨hdet_prod, hrho_pos⟩ := det_eq_det_leaveOneOutCov_mul_scalarSchurComplement hS i
    have hD_pos : 0 < (leaveOneOutCov S i).det :=
      (hS.submatrix Subtype.val_injective).det_pos
    rw [gaussianDiffEntropy, gaussianLeaveOneOutDiffEntropy, gaussianResidualDiffEntropy,
      hdet_prod, Real.log_mul hD_pos.ne' hrho_pos.ne', Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [gaussianOInfo]
  have hsum : ∑ i : Fin n,
        (gaussianMarginalDiffEntropy S i - gaussianLeaveOneOutDiffEntropy S i) =
      ∑ i : Fin n, (gaussianMarginalDiffEntropy S i + gaussianResidualDiffEntropy S i -
        gaussianDiffEntropy S) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linarith [hres i]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end GaussianDifferentialOInfo

section WishartExpectations

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Closed-form expected O-information of an $n$-dimensional Gaussian system under
$\Sigma \sim \mathcal{W}(I_n, \nu)$ (Methods Eq. 25 / `\label{eq:o_wish}`):
$$\mathbb{E}[\Omega] = \frac{n}{2}\left[\psi\left(\frac{\nu}{2}\right) +
\psi\left(\frac{\nu - n + 1}{2}\right)\right] -
\sum_{i=1}^n \psi\left(\frac{\nu - n + i}{2}\right).$$ -/
def expectedOInfoWishart (n : ℕ) (ν : ℝ) : ℝ :=
  (n : ℝ) / 2 * (Real.digamma (ν / 2) + Real.digamma ((ν - (n : ℝ) + 1) / 2)) -
    ∑ i ∈ Finset.Icc 1 n, Real.digamma ((ν - (n : ℝ) + (i : ℝ)) / 2)

/-- Equivalent 0-indexed form of `expectedOInfoWishart`. -/
theorem expectedOInfoWishart_eq_sum_fin (n : ℕ) (ν : ℝ) :
    expectedOInfoWishart n ν =
      (n : ℝ) / 2 * (Real.digamma (ν / 2) + Real.digamma ((ν - (n : ℝ) + 1) / 2)) -
        ∑ k : Fin n, Real.digamma ((ν - (k.1 : ℝ)) / 2) := by
  rw [expectedOInfoWishart]
  congr 1
  have hbij : ∑ i ∈ Finset.Icc 1 n, Real.digamma ((ν - (n : ℝ) + (i : ℝ)) / 2) =
      ∑ k : Fin n, Real.digamma ((ν - ((n - 1 - k.1 : ℕ) : ℝ)) / 2) := by
    refine Finset.sum_bij (fun (i : ℕ) (hi : i ∈ Finset.Icc 1 n) ↦
      (⟨i - 1, by rw [Finset.mem_Icc] at hi; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      have hval := congrArg Fin.val hab
      dsimp at hval
      omega
    · intro k _
      refine ⟨k.1 + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      exact Fin.ext (by dsimp)
    · intro i hi
      rw [Finset.mem_Icc] at hi
      dsimp only
      have h1 : n - 1 - (i - 1) = n - i := by omega
      rw [h1, Nat.cast_sub hi.2]
      congr 1; ring
  rw [hbij]
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ Fin.rev k) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun k _ ↦ ⟨Fin.rev k, Finset.mem_univ _, Fin.rev_rev k⟩) ?_
  intro k _
  rw [Fin.val_rev]
  have h1 : n - 1 - k.1 = n - (k.1 + 1) := by omega
  rw [h1]

/-- Expected log-determinant of a standard Wishart matrix $\Sigma \sim \mathcal{W}(I_n, \nu)$:
$\mathbb{E}[\log \det \Sigma] = n \log 2 + \sum_{k : \mathrm{Fin}\,n} \psi((\nu - k) / 2)$. -/
theorem integral_log_det_nonsingularWishartMeasure_one {n : ℕ} {ν : ℝ} (hn : (n : ℝ) - 1 < ν) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        Real.log (A : Matrix (Fin n) (Fin n) ℝ).det
      ∂nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ) =
      (n : ℝ) * Real.log 2 + ∑ k : Fin n, Real.digamma ((ν - (k.1 : ℝ)) / 2) := by
  have hk_pos : ∀ k : Fin n, 0 < ν - (k.1 : ℝ) := fun k ↦ by
    have hi : (k.1 : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    linarith
  let _ (k : Fin n) : IsProbabilityMeasure (chiSquaredMeasure (ν - (k.1 : ℝ))) :=
    isProbabilityMeasure_chiSquaredMeasure (hk_pos k).le
  have hdet_meas : Measurable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        (A : Matrix (Fin n) (Fin n) ℝ).det) := by fun_prop
  rw [← integral_map hdet_meas.aemeasurable Real.measurable_log.aestronglyMeasurable,
    map_det_nonsingularWishartMeasure_one hn,
    integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable]
  have hpos : ∀ᵐ x ∂Measure.pi (fun k : Fin n ↦ chiSquaredMeasure (ν - (k.1 : ℝ))),
      ∀ k, 0 < x k := Filter.eventually_all.2 fun k ↦
    Measure.tendsto_eval_ae_ae.eventually (ae_pos_chiSquaredMeasure (hk_pos k))
  have hae : (fun x : Fin n → ℝ ↦ Real.log (∏ k : Fin n, x k)) =ᵐ[
      Measure.pi (fun k : Fin n ↦ chiSquaredMeasure (ν - (k.1 : ℝ)))]
      fun x ↦ ∑ k : Fin n, Real.log (x k) := by
    filter_upwards [hpos] with x hx
    exact Real.log_prod fun k _ ↦ (hx k).ne'
  have hint_each : ∀ k : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ Real.log (x k))
        (Measure.pi fun j : Fin n ↦ chiSquaredMeasure (ν - (j.1 : ℝ))) := fun k ↦
    ((measurePreserving_eval
      (fun j : Fin n ↦ chiSquaredMeasure (ν - (j.1 : ℝ))) k).integrable_comp
        Real.measurable_log.aestronglyMeasurable).2 (integrable_log_chiSquaredMeasure (hk_pos k))
  rw [integral_congr_ae hae, integral_finset_sum_aux Finset.univ fun k _ ↦ hint_each k]
  have heval : ∀ k : Fin n,
      ∫ x : Fin n → ℝ, Real.log (x k)
        ∂Measure.pi (fun j : Fin n ↦ chiSquaredMeasure (ν - (j.1 : ℝ))) =
      Real.log 2 + Real.digamma ((ν - (k.1 : ℝ)) / 2) := by
    intro k
    rw [← integral_map (measurable_pi_apply k).aemeasurable
      Real.measurable_log.aestronglyMeasurable,
      (measurePreserving_eval
        (fun j : Fin n ↦ chiSquaredMeasure (ν - (j.1 : ℝ))) k).map_eq,
      integral_log_chiSquaredMeasure (hk_pos k)]
  simp_rw [heval, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Expected joint Gaussian differential entropy under $\Sigma \sim \mathcal{W}(I_n, \nu)$
(Methods Eq. 22):
$$\mathbb{E}[H(\Sigma)] = \frac{n}{2}\log(4\pi e) +
\frac{1}{2}\sum_{k : \mathrm{Fin}\,n} \psi((\nu - k)/2).$$ -/
theorem expectedGaussianDiffEntropy_wishart {n : ℕ} {ν : ℝ} (hn : (n : ℝ) - 1 < ν) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        gaussianDiffEntropy (A : Matrix (Fin n) (Fin n) ℝ)
      ∂nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ) =
      (n : ℝ) / 2 * Real.log (4 * Real.pi * Real.exp 1) +
        2⁻¹ * ∑ k : Fin n, Real.digamma ((ν - (k.1 : ℝ)) / 2) := by
  have _ : IsProbabilityMeasure (nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn
  have hk_pos : ∀ k : Fin n, 0 < ν - (k.1 : ℝ) := fun k ↦ by
    have hi : (k.1 : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    linarith
  let _ (k : Fin n) : IsProbabilityMeasure (chiSquaredMeasure (ν - (k.1 : ℝ))) :=
    isProbabilityMeasure_chiSquaredMeasure (hk_pos k).le
  have hdet_meas : Measurable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        (A : Matrix (Fin n) (Fin n) ℝ).det) := by fun_prop
  have hint_log_det : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        Real.log (A : Matrix (Fin n) (Fin n) ℝ).det)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    change Integrable
      (Real.log ∘ fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        (A : Matrix (Fin n) (Fin n) ℝ).det)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ))
    rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable hdet_meas.aemeasurable,
      map_det_nonsingularWishartMeasure_one hn]
    change Integrable Real.log
      ((Measure.pi fun k : Fin n ↦ chiSquaredMeasure (ν - (k.1 : ℝ))).map
        (fun x : Fin n → ℝ ↦ ∏ k : Fin n, x k))
    rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
    have hpos : ∀ᵐ x ∂Measure.pi (fun k : Fin n ↦ chiSquaredMeasure (ν - (k.1 : ℝ))),
        ∀ k, 0 < x k := Filter.eventually_all.2 fun k ↦
      Measure.tendsto_eval_ae_ae.eventually (ae_pos_chiSquaredMeasure (hk_pos k))
    have hae : (Real.log ∘ fun x : Fin n → ℝ ↦ ∏ k : Fin n, x k) =ᵐ[
        Measure.pi (fun k : Fin n ↦ chiSquaredMeasure (ν - (k.1 : ℝ)))]
        fun x ↦ ∑ k : Fin n, Real.log (x k) := by
      filter_upwards [hpos] with x hx
      exact Real.log_prod fun k _ ↦ (hx k).ne'
    rw [integrable_congr hae]
    exact integrable_finset_sum_aux Finset.univ fun k _ ↦
      ((measurePreserving_eval
        (fun j : Fin n ↦ chiSquaredMeasure (ν - (j.1 : ℝ))) k).integrable_comp
          Real.measurable_log.aestronglyMeasurable).2 (integrable_log_chiSquaredMeasure (hk_pos k))
  simp_rw [gaussianDiffEntropy_def]
  rw [integral_add (integrable_const _) (hint_log_det.const_mul 2⁻¹),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_log_det_nonsingularWishartMeasure_one hn]
  have hlog4 : Real.log (4 * Real.pi * Real.exp 1) =
      Real.log (2 * Real.pi * Real.exp 1) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) two_pos.ne']
    congr 1; ring
  rw [hlog4]
  ring

/-- Expected marginal Gaussian differential entropy under $\Sigma \sim \mathcal{W}(I_n, \nu)$
(Methods Eq. 23):
$\mathbb{E}[H(X_i)] = \frac{1}{2}\log(4\pi e) + \frac{1}{2}\psi(\nu / 2)$. -/
theorem expectedMarginalDiffEntropy_wishart {n : ℕ} {ν : ℝ} (hn : (n : ℝ) - 1 < ν) (i : Fin n) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        gaussianMarginalDiffEntropy (A : Matrix (Fin n) (Fin n) ℝ) i
      ∂nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ) =
      2⁻¹ * Real.log (4 * Real.pi * Real.exp 1) + 2⁻¹ * Real.digamma (ν / 2) := by
  have _ : IsProbabilityMeasure (nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn
  have hν_pos : 0 < ν := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 i.pos
    linarith
  have hdiag : (nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)).map
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        (A : Matrix (Fin n) (Fin n) ℝ) i i) = chiSquaredMeasure ν := by
    simpa [one_mul] using map_coe_apply_nonsingularWishartMeasure Matrix.PosDef.one hn i
  have hmeas : Measurable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        (A : Matrix (Fin n) (Fin n) ℝ) i i) := by fun_prop
  have hint : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        Real.log ((A : Matrix (Fin n) (Fin n) ℝ) i i))
      (nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    change Integrable
      (Real.log ∘ fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        (A : Matrix (Fin n) (Fin n) ℝ) i i)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ))
    rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable hmeas.aemeasurable, hdiag]
    exact integrable_log_chiSquaredMeasure hν_pos
  have hlog : ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        Real.log ((A : Matrix (Fin n) (Fin n) ℝ) i i)
      ∂nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ) =
      Real.log 2 + Real.digamma (ν / 2) := by
    rw [← integral_map hmeas.aemeasurable Real.measurable_log.aestronglyMeasurable, hdiag,
      integral_log_chiSquaredMeasure hν_pos]
  simp_rw [gaussianMarginalDiffEntropy]
  rw [integral_add (integrable_const _) (hint.const_mul 2⁻¹),
    integral_const, probReal_univ, one_smul, integral_const_mul, hlog]
  have hlog4 : Real.log (4 * Real.pi * Real.exp 1) =
      Real.log (2 * Real.pi * Real.exp 1) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) two_pos.ne']
    congr 1; ring
  rw [hlog4]
  ring

/-- Expected conditional (residual) differential entropy under $\Sigma \sim \mathcal{W}(I_n, \nu)$
(Methods Eq. 24):
$\mathbb{E}[R_i] = \frac{1}{2}\log(4\pi e) + \frac{1}{2}\psi((\nu - n + 1) / 2)$. -/
theorem expectedResidualDiffEntropy_wishart {n : ℕ} {ν : ℝ} (hn : (n : ℝ) - 1 < ν) (i : Fin n) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        gaussianResidualDiffEntropy (A : Matrix (Fin n) (Fin n) ℝ) i
      ∂nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ) =
      2⁻¹ * Real.log (4 * Real.pi * Real.exp 1) +
        2⁻¹ * Real.digamma ((ν - (n : ℝ) + 1) / 2) := by
  have _ : IsProbabilityMeasure (nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel i.pos).symm⟩
  have hnm : (m : ℝ) - 1 < ν := by
    have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    linarith
  let f : Fin m → Fin (m + 1) := Fin.succAbove i
  have hf_inj : Function.Injective f := Fin.succAbove_right_injective
  have hsub_law := map_symmetricCongruenceLinearMap_submatrix_one_nonsingularWishartMeasure
    f hf_inj Matrix.PosDef.one hn
  have hsub_one : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix f f =
      (1 : Matrix (Fin m) (Fin m) ℝ) := Matrix.submatrix_one _ hf_inj
  rw [hsub_one] at hsub_law
  let eDel : Fin m ≃ {j : Fin (m + 1) // j ≠ i} :=
    Equiv.ofBijective (fun k ↦ ⟨f k, Fin.succAbove_ne i k⟩)
      ⟨fun _ _ h ↦ hf_inj (Subtype.mk.inj h),
       fun ⟨_, hj⟩ ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq hj; ⟨k, Subtype.ext hk⟩⟩
  have hdet_sub_eq : ∀ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      (leaveOneOutCov A i).det = (A.submatrix f f).det := fun A ↦ by
    have h1 : A.submatrix f f = (leaveOneOutCov A i).submatrix eDel eDel := by
      ext a b; rfl
    rw [h1, Matrix.det_submatrix_equiv_self]
  have hcong_det : ∀ A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
      ((Matrix.symmetricCongruenceLinearMap
        ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix f id) A :
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :
            Matrix (Fin m) (Fin m) ℝ).det =
      ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix f f).det := fun A ↦ by
    rw [Matrix.coe_symmetricCongruenceLinearMap_apply, Matrix.transpose_submatrix,
      Matrix.transpose_one, Matrix.submatrix_one_mul_mul_submatrix_one]
  have hmeas_sub : Measurable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det) := by
    simp_rw [hdet_sub_eq]
    fun_prop
  have hsub_det_law :
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det) =
      (nonsingularWishartMeasure ν (1 : Matrix (Fin m) (Fin m) ℝ)).map
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
          (B : Matrix (Fin m) (Fin m) ℝ).det) := by
    have hfun : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det) =
        (fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
          (B : Matrix (Fin m) (Fin m) ℝ).det) ∘
          Matrix.symmetricCongruenceLinearMap
            ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix f id) := by
      funext A
      rw [Function.comp_apply, hcong_det, hdet_sub_eq]
    rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), hsub_law]
  have hint_log_sub : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        Real.log (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
    change Integrable
      (Real.log ∘ fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable hmeas_sub.aemeasurable,
      hsub_det_law,
      integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
    have hk_pos : ∀ k : Fin m, 0 < ν - (k.1 : ℝ) := fun k ↦ by
      have hi : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast k.2
      linarith
    let _ (k : Fin m) : IsProbabilityMeasure (chiSquaredMeasure (ν - (k.1 : ℝ))) :=
      isProbabilityMeasure_chiSquaredMeasure (hk_pos k).le
    change Integrable
      (Real.log ∘ fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (B : Matrix (Fin m) (Fin m) ℝ).det)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin m) (Fin m) ℝ))
    rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop),
      map_det_nonsingularWishartMeasure_one hnm]
    change Integrable Real.log
      ((Measure.pi fun k : Fin m ↦ chiSquaredMeasure (ν - (k.1 : ℝ))).map
        (fun x : Fin m → ℝ ↦ ∏ k : Fin m, x k))
    rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
    have hpos : ∀ᵐ x ∂Measure.pi (fun k : Fin m ↦ chiSquaredMeasure (ν - (k.1 : ℝ))),
        ∀ k, 0 < x k := Filter.eventually_all.2 fun k ↦
      Measure.tendsto_eval_ae_ae.eventually (ae_pos_chiSquaredMeasure (hk_pos k))
    have hae : (Real.log ∘ fun x : Fin m → ℝ ↦ ∏ k : Fin m, x k) =ᵐ[
        Measure.pi (fun k : Fin m ↦ chiSquaredMeasure (ν - (k.1 : ℝ)))]
        fun x ↦ ∑ k : Fin m, Real.log (x k) := by
      filter_upwards [hpos] with x hx
      exact Real.log_prod fun k _ ↦ (hx k).ne'
    rw [integrable_congr hae]
    exact integrable_finset_sum_aux Finset.univ fun k _ ↦
      ((measurePreserving_eval
        (fun j : Fin m ↦ chiSquaredMeasure (ν - (j.1 : ℝ))) k).integrable_comp
          Real.measurable_log.aestronglyMeasurable).2 (integrable_log_chiSquaredMeasure (hk_pos k))
  have hlog_sub_val :
      ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
          Real.log (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det
        ∂nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      (m : ℝ) * Real.log 2 + ∑ k : Fin m, Real.digamma ((ν - (k.1 : ℝ)) / 2) := by
    rw [← integral_map hmeas_sub.aemeasurable Real.measurable_log.aestronglyMeasurable,
      hsub_det_law,
      integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable,
      integral_log_det_nonsingularWishartMeasure_one hnm]
  have hint_log_full : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        Real.log (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
    have hk_pos : ∀ k : Fin (m + 1), 0 < ν - (k.1 : ℝ) := fun k ↦ by
      have hi : (k.1 : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast k.2
      linarith
    let _ (k : Fin (m + 1)) : IsProbabilityMeasure (chiSquaredMeasure (ν - (k.1 : ℝ))) :=
      isProbabilityMeasure_chiSquaredMeasure (hk_pos k).le
    change Integrable
      (Real.log ∘ fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
    rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop),
      map_det_nonsingularWishartMeasure_one hn]
    change Integrable Real.log
      ((Measure.pi fun k : Fin (m + 1) ↦ chiSquaredMeasure (ν - (k.1 : ℝ))).map
        (fun x : Fin (m + 1) → ℝ ↦ ∏ k : Fin (m + 1), x k))
    rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
    have hpos : ∀ᵐ x ∂Measure.pi (fun k : Fin (m + 1) ↦ chiSquaredMeasure (ν - (k.1 : ℝ))),
        ∀ k, 0 < x k := Filter.eventually_all.2 fun k ↦
      Measure.tendsto_eval_ae_ae.eventually (ae_pos_chiSquaredMeasure (hk_pos k))
    have hae : (Real.log ∘ fun x : Fin (m + 1) → ℝ ↦ ∏ k : Fin (m + 1), x k) =ᵐ[
        Measure.pi (fun k : Fin (m + 1) ↦ chiSquaredMeasure (ν - (k.1 : ℝ)))]
        fun x ↦ ∑ k : Fin (m + 1), Real.log (x k) := by
      filter_upwards [hpos] with x hx
      exact Real.log_prod fun k _ ↦ (hx k).ne'
    rw [integrable_congr hae]
    exact integrable_finset_sum_aux Finset.univ fun k _ ↦
      ((measurePreserving_eval
        (fun j : Fin (m + 1) ↦ chiSquaredMeasure (ν - (j.1 : ℝ))) k).integrable_comp
          Real.measurable_log.aestronglyMeasurable).2 (integrable_log_chiSquaredMeasure (hk_pos k))
  have hae_rho :
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        Real.log (scalarSchurComplement (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i)) =ᵐ[
          nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)]
      fun A ↦ Real.log (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det -
        Real.log (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det := by
    filter_upwards
      [ae_posDef_nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)]
      with A hA
    obtain ⟨hprod, hrho_pos⟩ := det_eq_det_leaveOneOutCov_mul_scalarSchurComplement hA i
    have hD_pos : 0 < (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det :=
      (hA.submatrix Subtype.val_injective).det_pos
    rw [hprod, Real.log_mul hD_pos.ne' hrho_pos.ne']
    ring
  have hlog_rho :
      ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
          Real.log (scalarSchurComplement (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i)
        ∂nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      Real.log 2 + Real.digamma ((ν - ((m + 1 : ℕ) : ℝ) + 1) / 2) := by
    rw [integral_congr_ae hae_rho, integral_sub hint_log_full hint_log_sub,
      integral_log_det_nonsingularWishartMeasure_one hn, hlog_sub_val, Fin.sum_univ_castSucc,
      Fin.val_last]
    simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hint_rho : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        Real.log (scalarSchurComplement (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i))
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :=
    (hint_log_full.sub hint_log_sub).congr hae_rho.symm
  simp_rw [gaussianResidualDiffEntropy]
  rw [integral_add (integrable_const _) (hint_rho.const_mul 2⁻¹),
    integral_const, probReal_univ, one_smul, integral_const_mul, hlog_rho]
  have hlog4 : Real.log (4 * Real.pi * Real.exp 1) =
      Real.log (2 * Real.pi * Real.exp 1) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) two_pos.ne']
    congr 1; ring
  rw [hlog4]
  ring

/-- **Exact expected O-information of a multivariate Gaussian system under a Wishart prior**
(Methods Eq. 25 / `\label{eq:o_wish}`): for $n \ge 1$ and $\nu > n - 1$,
$$\mathbb{E}_{\Sigma \sim \mathcal{W}(I_n, \nu)}[\Omega(\Sigma)] =
\mathrm{expectedOInfoWishart}\,n\,\nu.$$ -/
theorem integral_gaussianOInfo_nonsingularWishartMeasure {n : ℕ} (hn1 : 1 ≤ n) {ν : ℝ}
    (hn : (n : ℝ) - 1 < ν) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        gaussianOInfo (A : Matrix (Fin n) (Fin n) ℝ)
      ∂nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ) =
      expectedOInfoWishart n ν := by
  have _ : IsProbabilityMeasure (nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn
  have hae : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        gaussianOInfo (A : Matrix (Fin n) (Fin n) ℝ)) =ᵐ[
          nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)]
      fun A ↦ -2 * gaussianDiffEntropy (A : Matrix (Fin n) (Fin n) ℝ) +
        ∑ i : Fin n, (gaussianMarginalDiffEntropy (A : Matrix (Fin n) (Fin n) ℝ) i +
          gaussianResidualDiffEntropy (A : Matrix (Fin n) (Fin n) ℝ) i) := by
    filter_upwards [ae_posDef_nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)]
      with A hA
    exact gaussianOInfo_eq_residual_form hn1 hA
  have h_each : ∀ i : Fin n,
      (∫ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
          gaussianMarginalDiffEntropy (A : Matrix (Fin n) (Fin n) ℝ) i
        ∂nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)) +
      (∫ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
          gaussianResidualDiffEntropy (A : Matrix (Fin n) (Fin n) ℝ) i
        ∂nonsingularWishartMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.log (4 * Real.pi * Real.exp 1) +
        2⁻¹ * (Real.digamma (ν / 2) + Real.digamma ((ν - (n : ℝ) + 1) / 2)) := by
    intro i
    rw [expectedMarginalDiffEntropy_wishart hn i, expectedResidualDiffEntropy_wishart hn i]
    ring
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn1).symm⟩
  have hnm : (m : ℝ) - 1 < ν := by
    have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    linarith
  have hint_joint : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        gaussianDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
    have hk_pos : ∀ k : Fin (m + 1), 0 < ν - (k.1 : ℝ) := fun k ↦ by
      have hi : (k.1 : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast k.2
      linarith
    let _ (k : Fin (m + 1)) : IsProbabilityMeasure (chiSquaredMeasure (ν - (k.1 : ℝ))) :=
      isProbabilityMeasure_chiSquaredMeasure (hk_pos k).le
    have hint_ld : Integrable
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          Real.log (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det)
        (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
      change Integrable
        (Real.log ∘ fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det)
        (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
      rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop),
        map_det_nonsingularWishartMeasure_one hn]
      change Integrable Real.log
        ((Measure.pi fun k : Fin (m + 1) ↦ chiSquaredMeasure (ν - (k.1 : ℝ))).map
          (fun x : Fin (m + 1) → ℝ ↦ ∏ k : Fin (m + 1), x k))
      rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
      have hpos : ∀ᵐ x ∂Measure.pi (fun k : Fin (m + 1) ↦ chiSquaredMeasure (ν - (k.1 : ℝ))),
          ∀ k, 0 < x k := Filter.eventually_all.2 fun k ↦
        Measure.tendsto_eval_ae_ae.eventually (ae_pos_chiSquaredMeasure (hk_pos k))
      have hae' : (Real.log ∘ fun x : Fin (m + 1) → ℝ ↦ ∏ k : Fin (m + 1), x k) =ᵐ[
          Measure.pi (fun k : Fin (m + 1) ↦ chiSquaredMeasure (ν - (k.1 : ℝ)))]
          fun x ↦ ∑ k : Fin (m + 1), Real.log (x k) := by
        filter_upwards [hpos] with x hx
        exact Real.log_prod fun k _ ↦ (hx k).ne'
      rw [integrable_congr hae']
      exact integrable_finset_sum_aux Finset.univ fun k _ ↦
        ((measurePreserving_eval
          (fun j : Fin (m + 1) ↦ chiSquaredMeasure (ν - (j.1 : ℝ))) k).integrable_comp
            Real.measurable_log.aestronglyMeasurable).2
          (integrable_log_chiSquaredMeasure (hk_pos k))
    exact (integrable_const _).add (hint_ld.const_mul 2⁻¹)
  have hint_marg : ∀ i : Fin (m + 1), Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        gaussianMarginalDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
    intro i
    have hν_pos : 0 < ν := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 i.pos
      linarith
    have hdiag : (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i i) = chiSquaredMeasure ν := by
      simpa [one_mul] using map_coe_apply_nonsingularWishartMeasure Matrix.PosDef.one hn i
    have hmeas_diag : Measurable
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i i) := by fun_prop
    have hint_l : Integrable
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          Real.log ((A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i i))
        (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
      change Integrable
        (Real.log ∘ fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i i)
        (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
      rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable
        hmeas_diag.aemeasurable, hdiag]
      exact integrable_log_chiSquaredMeasure hν_pos
    exact (integrable_const _).add (hint_l.const_mul 2⁻¹)
  have hint_loo : ∀ i : Fin (m + 1), Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        gaussianLeaveOneOutDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
    intro i
    let f : Fin m → Fin (m + 1) := Fin.succAbove i
    have hf_inj : Function.Injective f := Fin.succAbove_right_injective
    have hsub_law := map_symmetricCongruenceLinearMap_submatrix_one_nonsingularWishartMeasure
      f hf_inj Matrix.PosDef.one hn
    have hsub_one : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix f f =
        (1 : Matrix (Fin m) (Fin m) ℝ) := Matrix.submatrix_one _ hf_inj
    rw [hsub_one] at hsub_law
    let eDel : Fin m ≃ {j : Fin (m + 1) // j ≠ i} :=
      Equiv.ofBijective (fun k ↦ ⟨f k, Fin.succAbove_ne i k⟩)
        ⟨fun _ _ h ↦ hf_inj (Subtype.mk.inj h),
         fun ⟨_, hj⟩ ↦ let ⟨k, hk⟩ := Fin.exists_succAbove_eq hj; ⟨k, Subtype.ext hk⟩⟩
    have hdet_sub_eq : ∀ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        (leaveOneOutCov A i).det = (A.submatrix f f).det := fun A ↦ by
      have h1 : A.submatrix f f = (leaveOneOutCov A i).submatrix eDel eDel := by
        ext a b; rfl
      rw [h1, Matrix.det_submatrix_equiv_self]
    have hmeas_sub_i : Measurable
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det) := by
      simp_rw [hdet_sub_eq]
      fun_prop
    have hsub_det_law :
        (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).map
          (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
            (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det) =
        (nonsingularWishartMeasure ν (1 : Matrix (Fin m) (Fin m) ℝ)).map
          (fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
            (B : Matrix (Fin m) (Fin m) ℝ).det) := by
      have hfun : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
            (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det) =
          (fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
            (B : Matrix (Fin m) (Fin m) ℝ).det) ∘
            Matrix.symmetricCongruenceLinearMap
              ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix f id) := by
        funext A
        rw [Function.comp_apply, Matrix.coe_symmetricCongruenceLinearMap_apply,
          Matrix.transpose_submatrix, Matrix.transpose_one,
          Matrix.submatrix_one_mul_mul_submatrix_one, hdet_sub_eq]
      rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), hsub_law]
    have hint_l : Integrable
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          Real.log (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det)
        (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
      change Integrable
        (Real.log ∘ fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det)
        (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
      rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable
        hmeas_sub_i.aemeasurable, hsub_det_law,
        integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
      have hk_pos : ∀ k : Fin m, 0 < ν - (k.1 : ℝ) := fun k ↦ by
        have hi : (k.1 : ℝ) + 1 ≤ m := by exact_mod_cast k.2
        linarith
      let _ (k : Fin m) : IsProbabilityMeasure (chiSquaredMeasure (ν - (k.1 : ℝ))) :=
        isProbabilityMeasure_chiSquaredMeasure (hk_pos k).le
      change Integrable
        (Real.log ∘ fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
          (B : Matrix (Fin m) (Fin m) ℝ).det)
        (nonsingularWishartMeasure ν (1 : Matrix (Fin m) (Fin m) ℝ))
      rw [← integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop),
        map_det_nonsingularWishartMeasure_one hnm]
      change Integrable Real.log
        ((Measure.pi fun k : Fin m ↦ chiSquaredMeasure (ν - (k.1 : ℝ))).map
          (fun x : Fin m → ℝ ↦ ∏ k : Fin m, x k))
      rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable (by fun_prop)]
      have hpos : ∀ᵐ x ∂Measure.pi (fun k : Fin m ↦ chiSquaredMeasure (ν - (k.1 : ℝ))),
          ∀ k, 0 < x k := Filter.eventually_all.2 fun k ↦
        Measure.tendsto_eval_ae_ae.eventually (ae_pos_chiSquaredMeasure (hk_pos k))
      have hae' : (Real.log ∘ fun x : Fin m → ℝ ↦ ∏ k : Fin m, x k) =ᵐ[
          Measure.pi (fun k : Fin m ↦ chiSquaredMeasure (ν - (k.1 : ℝ)))]
          fun x ↦ ∑ k : Fin m, Real.log (x k) := by
        filter_upwards [hpos] with x hx
        exact Real.log_prod fun k _ ↦ (hx k).ne'
      rw [integrable_congr hae']
      exact integrable_finset_sum_aux Finset.univ fun k _ ↦
        ((measurePreserving_eval
          (fun j : Fin m ↦ chiSquaredMeasure (ν - (j.1 : ℝ))) k).integrable_comp
            Real.measurable_log.aestronglyMeasurable).2
          (integrable_log_chiSquaredMeasure (hk_pos k))
    exact (integrable_const _).add (hint_l.const_mul 2⁻¹)
  have hint_res : ∀ i : Fin (m + 1), Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        gaussianResidualDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) := by
    intro i
    have hrel : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          gaussianResidualDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i) =ᵐ[
            nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)]
        fun A ↦ gaussianDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
          gaussianLeaveOneOutDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i := by
      filter_upwards
        [ae_posDef_nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)]
        with A hA
      obtain ⟨hprod, hrho_pos⟩ := det_eq_det_leaveOneOutCov_mul_scalarSchurComplement hA i
      have hD_pos : 0 < (leaveOneOutCov (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i).det :=
        (hA.submatrix Subtype.val_injective).det_pos
      rw [gaussianResidualDiffEntropy, gaussianDiffEntropy, gaussianLeaveOneOutDiffEntropy,
        hprod, Real.log_mul hD_pos.ne' hrho_pos.ne', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    exact (hint_joint.sub (hint_loo i)).congr hrel.symm
  have hint_mr : ∀ i : Fin (m + 1), Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        gaussianMarginalDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i +
          gaussianResidualDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i)
      (nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :=
    fun i ↦ (hint_marg i).add (hint_res i)
  rw [integral_congr_ae hae,
    integral_add (hint_joint.const_mul (-2))
      (integrable_finset_sum_aux Finset.univ fun i _ ↦ hint_mr i),
    integral_const_mul,
    integral_finset_sum_aux Finset.univ fun i _ ↦ hint_mr i,
    expectedGaussianDiffEntropy_wishart hn, expectedOInfoWishart_eq_sum_fin]
  have hsum_mr : ∑ i : Fin (m + 1),
      ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
          (gaussianMarginalDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i +
            gaussianResidualDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i)
        ∂nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      ((m + 1 : ℕ) : ℝ) * (Real.log (4 * Real.pi * Real.exp 1) +
        2⁻¹ * (Real.digamma (ν / 2) + Real.digamma ((ν - ((m + 1 : ℕ) : ℝ) + 1) / 2))) := by
    have h1 : ∀ i : Fin (m + 1),
        ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
            (gaussianMarginalDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i +
              gaussianResidualDiffEntropy (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i)
          ∂nonsingularWishartMeasure ν (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
        Real.log (4 * Real.pi * Real.exp 1) +
          2⁻¹ * (Real.digamma (ν / 2) + Real.digamma ((ν - ((m + 1 : ℕ) : ℝ) + 1) / 2)) := by
      intro i
      rw [integral_add (hint_marg i) (hint_res i)]
      exact h_each i
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_mr]
  ring

/-- Gaussian-Gram Wishart ensemble version of `integral_gaussianOInfo_nonsingularWishartMeasure`
for natural degrees of freedom `ν ≥ n ≥ 1`. -/
theorem integral_gaussianOInfo_wishartGramMeasure {n ν : ℕ} (hn1 : 1 ≤ n) (hν : n ≤ ν) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        gaussianOInfo (A : Matrix (Fin n) (Fin n) ℝ)
      ∂wishartGramMeasure ν (1 : Matrix (Fin n) (Fin n) ℝ) =
      expectedOInfoWishart n (ν : ℝ) := by
  rw [wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hν]
  have hn : (n : ℝ) - 1 < (ν : ℝ) := by
    have : (n : ℝ) ≤ (ν : ℝ) := Nat.cast_le.2 hν
    linarith
  exact integral_gaussianOInfo_nonsingularWishartMeasure hn1 hn

end WishartExpectations

section WishartSpecializationAndAsymptotics

/-- Specialization $\nu = n$ (Results, unnumbered display after Eq. 5; Methods, unnumbered
display after Eq. 25):
$\mathbb{E}_{\Sigma \sim \mathcal{W}(I_n, n)}[\Omega(\Sigma)] =
\frac{n}{2}[\psi(n/2) + \psi(1/2)] - \sum_{i=1}^n \psi(i/2)$. -/
theorem expectedOInfoWishart_self (n : ℕ) :
    expectedOInfoWishart n (n : ℝ) =
      (n : ℝ) / 2 * (Real.digamma ((n : ℝ) / 2) + Real.digamma (1 / 2)) -
        ∑ i ∈ Finset.Icc 1 n, Real.digamma ((i : ℝ) / 2) := by
  rw [expectedOInfoWishart]
  simp only [sub_self, zero_add]

/-- Digamma sum over natural numbers:
$\sum_{j=1}^m \psi(j) = m (\psi(m + 1) - 1)$ (Methods, unnumbered display after Eq. 25). -/
theorem sum_digamma_nat (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, Real.digamma (j : ℝ) =
      (m : ℝ) * (Real.digamma ((m : ℝ) + 1) - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k) (fun j : ℕ ↦ Real.digamma (j : ℝ)), ih]
    push_cast
    rw [Real.digamma_apply_add_one (x := (k : ℝ) + 1)
      fun r ↦ by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    ring

/-- Digamma sum over half-integers:
$\sum_{j=1}^m \psi(j - 1/2) = \frac{1}{2}[(2m - 1)\psi(m + 1/2) + \psi(1/2) - 2m]$
(Methods, unnumbered display after Eq. 25). -/
theorem sum_digamma_half (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, Real.digamma ((j : ℝ) - 1 / 2) =
      2⁻¹ * ((2 * (m : ℝ) - 1) * Real.digamma ((m : ℝ) + 1 / 2) +
        Real.digamma (1 / 2) - 2 * (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k) (fun j : ℕ ↦ Real.digamma ((j : ℝ) - 1 / 2)), ih]
    push_cast
    rw [show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
      Real.digamma_apply_add_one (x := (k : ℝ) + 1 / 2)
        fun r ↦ by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]]
    have hk : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    simp only [one_div]
    field_simp [hk]
    ring_nf

/-- Split of $\sum_{i=1}^{2m} \psi(i/2)$ into even and odd indices
(Methods, unnumbered display after Eq. 25). -/
theorem sum_digamma_half_even (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * m), Real.digamma ((i : ℝ) / 2) =
      (∑ j ∈ Finset.Icc 1 m, Real.digamma (j : ℝ)) +
        ∑ j ∈ Finset.Icc 1 m, Real.digamma ((j : ℝ) - 1 / 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 1) (insert (2 * k + 2) (Finset.Icc 1 (2 * k))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (2 * k + 1) ∉ insert (2 * k + 2) (Finset.Icc 1 (2 * k)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : (2 * k + 2) ∉ Finset.Icc 1 (2 * k) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos k) (fun j : ℕ ↦ Real.digamma (j : ℝ)),
      Finset.sum_Icc_succ_top (Nat.succ_pos k) (fun j : ℕ ↦ Real.digamma ((j : ℝ) - 1 / 2))]
    push_cast
    have h1 : ((2 * (k : ℝ) + 1) / 2) = (k : ℝ) + 1 - 1 / 2 := by ring
    have h2 : ((2 * (k : ℝ) + 2) / 2) = (k : ℝ) + 1 := by ring
    rw [h1, h2]
    ring

/-- Closed-form Wishart expected O-information for even dimension $n = 2m \ge 2$
(Methods, unnumbered display after Eq. 25):
$$\mathbb{E}[\Omega] = -1 - \frac{1}{2}\psi\left(\frac{1}{2}\right) +
n\left[1 + \frac{1}{2}\psi\left(\frac{1}{2}\right)\right] -
\frac{n - 1}{2}\psi\left(\frac{n + 1}{2}\right).$$ -/
theorem expectedOInfoWishart_self_even {m : ℕ} (hm : 1 ≤ m) :
    expectedOInfoWishart (2 * m) ((2 * m : ℕ) : ℝ) =
      -1 - 2⁻¹ * Real.digamma (1 / 2) +
        ((2 * m : ℕ) : ℝ) * (1 + 2⁻¹ * Real.digamma (1 / 2)) -
        (((2 * m : ℕ) : ℝ) - 1) / 2 * Real.digamma ((((2 * m : ℕ) : ℝ) + 1) / 2) := by
  rw [expectedOInfoWishart_self, sum_digamma_half_even, sum_digamma_nat, sum_digamma_half]
  simp only [Nat.cast_mul, Nat.cast_ofNat, one_div]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h1 : (2 * (m : ℝ)) / 2 = (m : ℝ) := by ring
  have h2 : (2 * (m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by ring
  rw [h1, h2, Real.digamma_apply_add_one (x := (m : ℝ))
    fun r ↦ by linarith [Nat.cast_nonneg (α := ℝ) r]]
  field_simp [hm_pos.ne']
  ring_nf

/-- Closed-form Wishart expected O-information for odd dimension $n = 2m + 1$. -/
theorem expectedOInfoWishart_self_odd (m : ℕ) :
    expectedOInfoWishart (2 * m + 1) ((2 * m + 1 : ℕ) : ℝ) =
      -1 - 2⁻¹ * Real.digamma (1 / 2) +
        ((2 * m + 1 : ℕ) : ℝ) * (1 + 2⁻¹ * Real.digamma (1 / 2)) -
        (((2 * m + 1 : ℕ) : ℝ) - 1) / 2 * Real.digamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) := by
  have hodd_sum : ∑ i ∈ Finset.Icc 1 (2 * m + 1), Real.digamma ((i : ℝ) / 2) =
      (∑ i ∈ Finset.Icc 1 (2 * m), Real.digamma ((i : ℝ) / 2)) +
        Real.digamma (((2 * m + 1 : ℕ) : ℝ) / 2) :=
    Finset.sum_Icc_succ_top (Nat.succ_pos (2 * m)) (fun i : ℕ ↦ Real.digamma ((i : ℝ) / 2))
  rw [expectedOInfoWishart_self, hodd_sum, sum_digamma_half_even, sum_digamma_nat, sum_digamma_half]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_div]
  have h1 : (2 * (m : ℝ) + 1 + 1) / 2 = (m : ℝ) + 1 := by ring
  rw [h1]
  ring_nf

/-- Unified closed-form Wishart expected O-information for every dimension $n \ge 1$. -/
theorem expectedOInfoWishart_self_closed {n : ℕ} (hn : 1 ≤ n) :
    expectedOInfoWishart n (n : ℝ) =
      -1 - 2⁻¹ * Real.digamma (1 / 2) +
        (n : ℝ) * (1 + 2⁻¹ * Real.digamma (1 / 2)) -
        ((n : ℝ) - 1) / 2 * Real.digamma (((n : ℝ) + 1) / 2) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    simpa [two_mul] using expectedOInfoWishart_self_even hm
  · exact expectedOInfoWishart_self_odd m

/-- **Dominance of synergy in large Gaussian ensembles** (Results & Methods `\label{sec:wishart}`):
under $\Sigma \sim \mathcal{W}(I_n, n)$, $\lim_{n \to \infty} \mathbb{E}[\Omega(\Sigma)] = -\infty$.
-/
theorem tendsto_expectedOInfoWishart_self_atBot :
    Tendsto (fun n : ℕ ↦ expectedOInfoWishart n (n : ℝ)) atTop atBot := by
  let c₀ : ℝ := -1 - 2⁻¹ * Real.digamma (1 / 2)
  let c₁ : ℝ := 1 + 2⁻¹ * Real.digamma (1 / 2)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  have hbound : ∀ᶠ n : ℕ in atTop, expectedOInfoWishart n (n : ℝ) ≤ c₀ - (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (4 * (c₁ + 1))]
      with n hn hlog_ge
    have hn1 : 1 ≤ n := by omega
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.2 hn
    rw [expectedOInfoWishart_self_closed hn1]
    have harg : (((n : ℝ) + 1) / 2) - 1 / 2 = (n : ℝ) / 2 := by ring
    have hdig : Real.log ((n : ℝ) / 2) < Real.digamma (((n : ℝ) + 1) / 2) := by
      rw [← harg]
      exact (log_sub_half_lt_digamma_lt_log
        (show (1 : ℝ) / 2 < ((n : ℝ) + 1) / 2 by linarith)).1
    have hhalf_n : (n : ℝ) / 2 ≤ ((n : ℝ) - 1) := by linarith
    have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / 2) := Real.log_nonneg (by linarith)
    have hprod1 : ((n : ℝ) / 2) * Real.log ((n : ℝ) / 2) ≤
        ((n : ℝ) - 1) * Real.digamma (((n : ℝ) + 1) / 2) :=
      mul_le_mul hhalf_n hdig.le hlog_nonneg (by linarith)
    have hlin : (n : ℝ) * (c₁ - (1 / 4) * Real.log ((n : ℝ) / 2)) ≤ -(n : ℝ) := by
      have h1 : c₁ - (1 / 4) * Real.log ((n : ℝ) / 2) ≤ -1 := by linarith
      nlinarith
    dsimp only [c₀, c₁] at *
    linarith
  refine tendsto_atBot_mono' atTop hbound ?_
  have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun n : ℕ ↦ c₀ + -((n : ℝ))) atTop atBot :=
    tendsto_const_nhds.add_atBot hneg
  simpa [sub_eq_add_neg] using hshift

end WishartSpecializationAndAsymptotics

end Papers.arxiv_2610_03764
