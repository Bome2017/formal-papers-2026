module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Depen Morwani, Alexandru Meterez, Pranav
   Nair, Sham Kakade, "Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum
   Methods", arXiv:2606.19179 (v1), https://arxiv.org/abs/2606.19179. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Population Risk and Gaussian Fourth-Moment Identities

This module establishes the population quadratic risk identity $\mathcal{R}(w)$ under Gaussian
covariates $x \sim \mathcal{N}(0, H)$ and proves the single-sample and minibatch Gaussian
fourth-moment identities and Loewner upper bounds from Section 3 and Appendix A.1 of
`arXiv:2606.19179v1`.

## Main declarations

- `Papers.«arxiv-2606.19179».populationRisk`, `Papers.«arxiv-2606.19179».populationRisk_eq`:
  population quadratic risk $\mathcal{R}(w)$ under $x \sim \mathcal{N}(0, H)$ and
  $y = \langle w^*, x\rangle$.
- `Papers.«arxiv-2606.19179».gaussianFourthMomentMatrix`,
  `Papers.«arxiv-2606.19179».prop_gaussian_fourth_general`,
  `Papers.«arxiv-2606.19179».prop_gaussian_fourth_symm`,
  `Papers.«arxiv-2606.19179».posSemidef_mul_mul_le_trace_mul`,
  `Papers.«arxiv-2606.19179».prop_gaussian_fourth_loewner`: Gaussian fourth-moment identity
  and Loewner upper bound.
- `Papers.«arxiv-2606.19179».minibatchCovMatrix`,
  `Papers.«arxiv-2606.19179».integrable_minibatchCovMatrix`,
  `Papers.«arxiv-2606.19179».integral_minibatchCovMatrix`,
  `Papers.«arxiv-2606.19179».minibatchFourthMomentMatrix`,
  `Papers.«arxiv-2606.19179».eq_gaussian_fourth_batch_general`,
  `Papers.«arxiv-2606.19179».eq_gaussian_fourth_batch_symm`,
  `Papers.«arxiv-2606.19179».eq_gaussian_fourth_batch_loewner`,
  `Papers.«arxiv-2606.19179».minibatchCenteredFourthMoment`,
  `Papers.«arxiv-2606.19179».integrable_minibatchCenteredFourthMoment_entry`,
  `Papers.«arxiv-2606.19179».minibatch_centered_fourth_eq`,
  `Papers.«arxiv-2606.19179».minibatch_centered_fourth_loewner`: minibatch fourth-moment
  generalization and centered variance domination.

## Source correspondence

Compiled source `main.tex` (`arXiv:2606.19179v1`):
- Section 3 (`\label{sec:main_results}`, lines 360–385): population risk,
  `\label{prop:gaussian_forth}`, `\label{eq:gaussian-fourth-b}`.
- Appendix A.1 (lines 655–685): proof of Proposition `\ref{prop:gaussian_forth}`.

## Formalization notes

- Proposition `\ref{prop:gaussian_forth}` and Equation `\eqref{eq:gaussian-fourth-b}` omit the
  hypotheses `S.IsSymm` (needed to collapse `H * S * H + H * Sᵀ * H` to `2 • (H * S * H)`) and
  `S.PosSemidef` (needed for `H * S * H ≤ (H * S).trace • H`). We prove the unrestricted general
  identities and state the `2 H S H` / `(1 + 1/B) H S H` and Loewner `≤` conclusions under
  `S.IsSymm` and `S.PosSemidef`, respectively; counterexamples appear in `WitnessesAndErrata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2606_19179

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder BigOperators

section PopulationRisk

variable {d : ℕ}

/-- Population excess quadratic risk $\mathcal{R}(w) = \frac12 \mathbb{E}[(\langle w, x\rangle -
\langle w^*, x\rangle)^2]$ for $x \sim \mathcal{N}(0, H)$. -/
noncomputable def populationRisk (H : Matrix (Fin d) (Fin d) ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ x : EuclideanSpace ℝ (Fin d), (inner ℝ (w - wStar) x) ^ 2 ∂(multivariateGaussian 0 H)

lemma populationRisk_def (H : Matrix (Fin d) (Fin d) ℝ)
    (wStar w : EuclideanSpace ℝ (Fin d)) :
    populationRisk H wStar w =
      (1 / 2 : ℝ) *
        ∫ x : EuclideanSpace ℝ (Fin d),
          (inner ℝ (w - wStar) x) ^ 2 ∂(multivariateGaussian 0 H) := rfl

/-- Exact quadratic-form expression for the population risk:
$\mathcal{R}(w) = \frac12 (w - w^*)^\top H (w - w^*)$ when $H \succeq 0$. -/
theorem populationRisk_eq {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (wStar w : EuclideanSpace ℝ (Fin d)) :
    populationRisk H wStar w =
      (1 / 2 : ℝ) * ((w - wStar).ofLp ⬝ᵥ (H *ᵥ (w - wStar).ofLp)) := by
  let u : EuclideanSpace ℝ (Fin d) := w - wStar
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ u
  have h4 := IsGaussian.integral_pow_two_mul_sub_dual (multivariateGaussian 0 H) L 1
  simp only [pow_one, mul_one, integral_id_multivariateGaussian', sub_zero] at h4
  have hcov : covarianceBilinDual (multivariateGaussian 0 H) L L =
      u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) := by
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    change cov[fun x ↦ inner ℝ u x, fun x ↦ inner ℝ u x; multivariateGaussian 0 H] =
      u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hH u u]
  rw [populationRisk_def]
  change (1 / 2 : ℝ) * ∫ x, (L x) ^ 2 ∂(multivariateGaussian 0 H) = _
  have hdf : ((2 - 1 : ℕ).doubleFactorial : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
  rw [show (fun x ↦ (L x) ^ 2) = fun x ↦ L x ^ (2 * 1) from by ext x; simp, h4, hcov, hdf,
    mul_one]

end PopulationRisk

section GaussianFourthMoment

variable {d : ℕ}

/-- Entrywise expectation matrix $\mathbb{E}_{x \sim \mathcal{N}(0, H)}[x x^\top S x x^\top]$. -/
noncomputable def gaussianFourthMomentMatrix (H S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ x : EuclideanSpace ℝ (Fin d),
      (Matrix.vecMulVec x.ofLp x.ofLp * S * Matrix.vecMulVec x.ofLp x.ofLp) i j
        ∂(multivariateGaussian 0 H)

lemma gaussianFourthMomentMatrix_apply (H S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    gaussianFourthMomentMatrix H S i j =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (Matrix.vecMulVec x.ofLp x.ofLp * S * Matrix.vecMulVec x.ofLp x.ofLp) i j
          ∂(multivariateGaussian 0 H) := rfl

private lemma gaussian_integrable_quad_coord (H : Matrix (Fin d) (Fin d) ℝ) (i k l j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x k * x l * x j)
      (multivariateGaussian 0 H) := by
  have hint := IsGaussian.integrable_prod_clm (multivariateGaussian 0 H)
    (Finset.univ : Finset (Fin 4))
    (fun m ↦ match m with
      | 0 => EuclideanSpace.proj i
      | 1 => EuclideanSpace.proj k
      | 2 => EuclideanSpace.proj l
      | 3 => EuclideanSpace.proj j)
    (fun _ ↦ 0)
  simpa [Fin.prod_univ_four, mul_assoc] using hint

/-- General Gaussian fourth-moment identity valid for **every** square matrix $S$:
$\mathbb{E}[x x^\top S x x^\top] = H S H + H S^\top H + \mathrm{Tr}(H S) H$. -/
theorem prop_gaussian_fourth_general {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianFourthMomentMatrix H S = H * S * H + H * Sᵀ * H + (H * S).trace • H := by
  ext i j
  rw [gaussianFourthMomentMatrix_apply]
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
      (Matrix.vecMulVec x.ofLp x.ofLp * S * Matrix.vecMulVec x.ofLp x.ofLp) i j =
        ∑ k : Fin d, ∑ l : Fin d, S k l * (x i * x k * x l * x j) := fun x ↦ by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    change x.ofLp i * x.ofLp k * S k l * (x.ofLp l * x.ofLp j) = S k l * (x i * x k * x l * x j)
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ]; swap
  · intro k _
    exact integrable_finsetSum Finset.univ fun l _ ↦
      (gaussian_integrable_quad_coord H i k l j).const_mul (S k l)
  have hinner : ∀ k : Fin d,
      (∫ x : EuclideanSpace ℝ (Fin d), ∑ l : Fin d, S k l * (x i * x k * x l * x j)
          ∂(multivariateGaussian 0 H)) =
        ∑ l : Fin d, S k l * (H i k * H l j + H i l * H k j + H i j * H k l) := fun k ↦ by
    rw [integral_finsetSum Finset.univ]; swap
    · intro l _
      exact (gaussian_integrable_quad_coord H i k l j).const_mul (S k l)
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul,
      TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hH i k l j]
  simp_rw [hinner]
  have hHsym : ∀ a b, H a b = H b a := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.isHermitian.eq a) b).symm
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply, Finset.sum_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hHsym l k]; ring

/-- Symmetric Gaussian fourth-moment identity: for `H ⪰ 0` and symmetric `S`,
$\mathbb{E}[x x^\top S x x^\top] = 2 H S H + \mathrm{Tr}(H S) H$. -/
theorem prop_gaussian_fourth_symm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    gaussianFourthMomentMatrix H S = 2 • (H * S * H) + (H * S).trace • H := by
  rw [prop_gaussian_fourth_general hH S, hS.eq, two_smul, add_assoc]

private lemma posSemidef_loewner_le_trace_one {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    A ≤ A.trace • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUtU : U * Uᵀ = 1 := by
    have hu := hA.isHermitian.eigenvectorUnitary.2
    simpa [U, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hu.2
  have hUtU' : Uᵀ * U = 1 := by
    have hu := hA.isHermitian.eigenvectorUnitary.2
    simpa [U, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hu.1
  have hspec : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ := by
    have hs := hA.isHermitian.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have htr : A.trace = ∑ i : Fin d, hA.isHermitian.eigenvalues i := by
    have ht : (U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ).trace =
        (Matrix.diagonal hA.isHermitian.eigenvalues).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU', Matrix.one_mul]
    rw [← hspec] at ht
    simpa [Matrix.trace_diagonal] using ht
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isSymm_one.smul A.trace).sub (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
  · have hdiag : (A.trace • (1 : Matrix (Fin d) (Fin d) ℝ) - A) =
        U * Matrix.diagonal (fun i ↦ A.trace - hA.isHermitian.eigenvalues i) * Uᵀ := by
      have hdiag_const : A.trace • (1 : Matrix (Fin d) (Fin d) ℝ) =
          Matrix.diagonal (fun _ ↦ A.trace) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      have h1 : A.trace • (1 : Matrix (Fin d) (Fin d) ℝ) =
          U * Matrix.diagonal (fun _ ↦ A.trace) * Uᵀ := by
        rw [← hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUtU]
      calc
        A.trace • (1 : Matrix (Fin d) (Fin d) ℝ) - A
            = U * Matrix.diagonal (fun _ ↦ A.trace) * Uᵀ -
                U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ := by
              rw [h1]; nth_rw 2 [hspec]
        _ = U * (Matrix.diagonal (fun _ ↦ A.trace) -
                Matrix.diagonal hA.isHermitian.eigenvalues) * Uᵀ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * Matrix.diagonal (fun i ↦ A.trace - hA.isHermitian.eigenvalues i) * Uᵀ := by
              congr 1; ext i j; simp
    rw [hdiag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      star_trivial, ← Matrix.mulVec_transpose]
    let w := Uᵀ *ᵥ v
    change 0 ≤ w ⬝ᵥ ((Matrix.diagonal fun i ↦ A.trace - hA.isHermitian.eigenvalues i) *ᵥ w)
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hle : hA.isHermitian.eigenvalues i ≤ A.trace := by
      rw [htr]
      exact Finset.single_le_sum (f := hA.isHermitian.eigenvalues)
        (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)
    calc
      0 ≤ (A.trace - hA.isHermitian.eigenvalues i) * (w i * w i) :=
          mul_nonneg (sub_nonneg.mpr hle) (mul_self_nonneg (w i))
      _ = w i * ((A.trace - hA.isHermitian.eigenvalues i) * w i) := by ring

/-- Auxiliary Loewner bound: for `H, S ⪰ 0`, `H * S * H ≤ (H * S).trace • H`. -/
theorem posSemidef_mul_mul_le_trace_mul {H S : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (hS : S.PosSemidef) :
    H * S * H ≤ (H * S).trace • H := by
  classical
  let R := CFC.sqrt H
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg H)
  have hRR : R * R = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hRs : Rᵀ = R := Matrix.isHermitian_iff_isSymm.mp hR_psd.isHermitian
  have hB : (R * S * R).PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same R
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hRs] using h
  have hBle := posSemidef_loewner_le_trace_one hB
  have hconj : R * ((R * S * R).trace • (1 : Matrix (Fin d) (Fin d) ℝ) - R * S * R) * Rᵀ =
      (H * S).trace • H - H * S * H := by
    have htr : (R * S * R).trace = (H * S).trace := by
      rw [Matrix.trace_mul_cycle, hRR]
    rw [htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRs,
      hRR]
    congr 1
    calc
      R * (R * S * R) * R = (R * R) * S * (R * R) := by simp only [Matrix.mul_assoc]
      _ = H * S * H := by rw [hRR]
  rw [Matrix.le_iff] at hBle ⊢
  rw [← hconj]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hBle.mul_mul_conjTranspose_same R

/-- Gaussian fourth-moment Loewner upper bound: for $H, S \succeq 0$,
$\mathbb{E}[x x^\top S x x^\top] = 2 H S H + \mathrm{Tr}(H S) H \preceq
3 \mathrm{Tr}(H S) H$. -/
theorem prop_gaussian_fourth_loewner {H S : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (hS : S.PosSemidef) :
    gaussianFourthMomentMatrix H S ≤ (3 * (H * S).trace) • H := by
  have hsym : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  rw [prop_gaussian_fourth_symm hH hsym]
  have hle := posSemidef_mul_mul_le_trace_mul hH hS
  rw [Matrix.le_iff] at hle ⊢
  have htwo : ((2 : ℝ) • ((H * S).trace • H - H * S * H)).PosSemidef :=
    hle.smul (by norm_num : (0 : ℝ) ≤ 2)
  have hrew : (3 * (H * S).trace) • H - (2 • (H * S * H) + (H * S).trace • H) =
      (2 : ℝ) • ((H * S).trace • H - H * S * H) := by
    rw [two_smul ℕ (H * S * H)]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hrew]
  exact htwo

/-- Empirical second moment matrix $\bar{X}(\omega) = \frac{1}{B} \sum_{m=1}^B x_m x_m^\top$ for a
minibatch $\omega : \mathrm{Fin}\,B \to \mathbb{R}^d$. -/
noncomputable def minibatchCovMatrix (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / (B : ℝ)) • ∑ m : Fin B, Matrix.vecMulVec (ω m).ofLp (ω m).ofLp

lemma minibatchCovMatrix_apply (B : ℕ) (ω : Fin B → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    minibatchCovMatrix B ω i j = (1 / (B : ℝ)) * ∑ m : Fin B, (ω m i) * (ω m j) := by
  simp only [minibatchCovMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.vecMulVec_apply]

/-- Entrywise minibatch fourth-moment expectation $\mathbb{E}[\bar{X} S \bar{X}]$ over i.i.d.
samples $x_1, \dots, x_B \sim \mathcal{N}(0, H)$. -/
noncomputable def minibatchFourthMomentMatrix (B : ℕ) (H S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω : Fin B → EuclideanSpace ℝ (Fin d),
      (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j
        ∂(Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H)

lemma minibatchFourthMomentMatrix_apply (B : ℕ) (H S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    minibatchFourthMomentMatrix B H S i j =
      ∫ ω : Fin B → EuclideanSpace ℝ (Fin d),
        (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j
          ∂(Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H) := rfl

private lemma gaussian_integrable_pair_coord (H : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x a * x b) (multivariateGaussian 0 H) := by
  have hint := IsGaussian.integrable_prod_clm (multivariateGaussian 0 H)
    (Finset.univ : Finset (Fin 2))
    (fun m ↦ match m with
      | 0 => EuclideanSpace.proj a
      | 1 => EuclideanSpace.proj b)
    (fun _ ↦ 0)
  simpa [Fin.prod_univ_two] using hint

private lemma integral_gaussian_pair {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (a b : Fin d) :
    (∫ x : EuclideanSpace ℝ (Fin d), x a * x b ∂(multivariateGaussian 0 H)) = H a b := by
  have h1 : (∫ x : EuclideanSpace ℝ (Fin d), x a ∂(multivariateGaussian 0 H)) = 0 := by
    have := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) H a
    simp
  have h2 : (∫ x : EuclideanSpace ℝ (Fin d), x b ∂(multivariateGaussian 0 H)) = 0 := by
    have := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) H b
    simp
  have ha : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x a) 2 (multivariateGaussian 0 H) := by
    have := IsGaussian.memLp_dual (multivariateGaussian 0 H) (EuclideanSpace.proj (𝕜 := ℝ) a)
      2 (by simp)
    simpa using this
  have hb : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x b) 2 (multivariateGaussian 0 H) := by
    have := IsGaussian.memLp_dual (multivariateGaussian 0 H) (EuclideanSpace.proj (𝕜 := ℝ) b)
      2 (by simp)
    simpa using this
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hH a b
  rw [covariance_eq_sub ha hb] at hcov
  simpa [h1, h2] using hcov

private lemma finset_prod_ite_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ : ι} (hm : m₁ ≠ m₂) (f g : ι → ℝ) :
    (∏ r : ι, if r = m₁ then f r else if r = m₂ then g r else 1) = f m₁ * g m₂ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁)]
  simp only [↓reduceIte]
  have hm2 : m₂ ∈ Finset.univ.erase m₁ := Finset.mem_erase.mpr ⟨hm.symm, Finset.mem_univ m₂⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase m₁) _ hm2]
  simp only [hm.symm, ↓reduceIte]
  have hrest : (∏ r ∈ (Finset.univ.erase m₁).erase m₂,
      if r = m₁ then f r else if r = m₂ then g r else 1) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hr2 : r ≠ m₂ := (Finset.mem_erase.mp hr).1
    have hr1 : r ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [hr1, hr2]
  rw [hrest, mul_one]

private lemma pi_gaussian_integrable_batch_term (B : ℕ) (H : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : Fin B) (i k l j : Fin d) :
    Integrable (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
        (ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j))
      (Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H) := by
  classical
  by_cases hm : m₁ = m₂
  · subst hm
    have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
          (ω m₁ i * ω m₁ k) * (ω m₁ l * ω m₁ j)) =
        fun ω ↦ ∏ r : Fin B,
          if r = m₁ then (ω r i * ω r k * ω r l * ω r j) else (1 : ℝ) := by
      ext ω
      rw [Finset.prod_ite_eq']
      simp [mul_assoc]
    rw [heq]
    refine Integrable.fintype_prod
      (f := fun r (x : EuclideanSpace ℝ (Fin d)) ↦
        if r = m₁ then (x i * x k * x l * x j) else 1) fun r ↦ ?_
    split_ifs
    · exact gaussian_integrable_quad_coord H i k l j
    · exact integrable_const 1
  · have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
          (ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) =
        fun ω ↦ ∏ r : Fin B,
          if r = m₁ then (ω r i * ω r k) else if r = m₂ then (ω r l * ω r j) else (1 : ℝ) := by
      ext ω
      exact (finset_prod_ite_two hm (fun r ↦ ω r i * ω r k) (fun r ↦ ω r l * ω r j)).symm
    rw [heq]
    refine Integrable.fintype_prod
      (f := fun r (x : EuclideanSpace ℝ (Fin d)) ↦
        if r = m₁ then (x i * x k) else if r = m₂ then (x l * x j) else 1) fun r ↦ ?_
    split_ifs
    · exact gaussian_integrable_pair_coord H i k
    · exact gaussian_integrable_pair_coord H l j
    · exact integrable_const 1

private lemma pi_gaussian_integral_batch_term {B : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (m₁ m₂ : Fin B) (i k l j : Fin d) :
    (∫ ω : Fin B → EuclideanSpace ℝ (Fin d),
        (ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)
        ∂(Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H)) =
      if m₁ = m₂ then H i k * H l j + H i l * H k j + H i j * H k l
      else H i k * H l j := by
  classical
  by_cases hm : m₁ = m₂
  · subst hm
    have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
          (ω m₁ i * ω m₁ k) * (ω m₁ l * ω m₁ j)) =
        fun ω ↦ ∏ r : Fin B,
          if r = m₁ then (ω r i * ω r k * ω r l * ω r j) else (1 : ℝ) := by
      ext ω; rw [Finset.prod_ite_eq']; simp [mul_assoc]
    simp only [↓reduceIte]
    rw [heq]
    have hpi := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin B ↦ multivariateGaussian 0 H)
      (fun r (x : EuclideanSpace ℝ (Fin d)) ↦
        if r = m₁ then x i * x k * x l * x j else 1)
    rw [hpi]
    have hprod : (∏ r : Fin B, ∫ x : EuclideanSpace ℝ (Fin d),
        (if r = m₁ then x i * x k * x l * x j else 1) ∂(multivariateGaussian 0 H)) =
        ∫ x : EuclideanSpace ℝ (Fin d), x i * x k * x l * x j ∂(multivariateGaussian 0 H) := by
      rw [Finset.prod_eq_single m₁]
      · simp
      · intro r _ hr; simp [hr]
      · simp
    rw [hprod, TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hH i k l j]
  · have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
          (ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) =
        fun ω ↦ ∏ r : Fin B,
          if r = m₁ then (ω r i * ω r k) else if r = m₂ then (ω r l * ω r j) else (1 : ℝ) := by
      ext ω
      exact (finset_prod_ite_two hm (fun r ↦ ω r i * ω r k) (fun r ↦ ω r l * ω r j)).symm
    simp only [hm, ↓reduceIte]
    rw [heq]
    have hpi := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin B ↦ multivariateGaussian 0 H)
      (fun r (x : EuclideanSpace ℝ (Fin d)) ↦
        if r = m₁ then x i * x k else if r = m₂ then x l * x j else 1)
    rw [hpi]
    have hprod_eval : (∏ r : Fin B, ∫ x : EuclideanSpace ℝ (Fin d),
        (if r = m₁ then x i * x k else if r = m₂ then x l * x j else 1)
          ∂(multivariateGaussian 0 H)) =
        ∏ r : Fin B,
          (if r = m₁ then ∫ x : EuclideanSpace ℝ (Fin d), x i * x k ∂(multivariateGaussian 0 H)
           else if r = m₂ then ∫ x : EuclideanSpace ℝ (Fin d), x l * x j ∂(multivariateGaussian 0 H)
           else 1) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      split_ifs <;> simp
    rw [hprod_eval, finset_prod_ite_two hm _ _, integral_gaussian_pair hH i k,
      integral_gaussian_pair hH l j]

/-- General minibatch fourth-moment identity for any batch size `B ≥ 1` and any matrix `S`:
$\mathbb{E}[\bar{X} S \bar{X}] = H S H + \frac{1}{B} H S^\top H +
\frac{1}{B} \mathrm{Tr}(H S) H$. -/
theorem eq_gaussian_fourth_batch_general {B : ℕ} (hB : 0 < B) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (S : Matrix (Fin d) (Fin d) ℝ) :
    minibatchFourthMomentMatrix B H S =
      H * S * H + (1 / (B : ℝ)) • (H * Sᵀ * H) + ((1 / (B : ℝ)) * (H * S).trace) • H := by
  classical
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hHsym : ∀ a b, H a b = H b a := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.isHermitian.eq a) b).symm
  ext i j
  rw [minibatchFourthMomentMatrix_apply]
  have hpoint : ∀ ω : Fin B → EuclideanSpace ℝ (Fin d),
      (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j =
        (1 / (B : ℝ)) ^ 2 *
          ∑ m₁ : Fin B, ∑ m₂ : Fin B, ∑ k : Fin d, ∑ l : Fin d,
            S k l * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) := fun ω ↦ by
    calc
      (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j
          = ∑ l : Fin d, (∑ k : Fin d, (1 / (B : ℝ) * ∑ m₁ : Fin B, ω m₁ i * ω m₁ k) * S k l) *
              (1 / (B : ℝ) * ∑ m₂ : Fin B, ω m₂ l * ω m₂ j) := by
            simp [Matrix.mul_apply, minibatchCovMatrix_apply]
      _ = ∑ l : Fin d, ∑ k : Fin d, ∑ m₁ : Fin B, ∑ m₂ : Fin B,
            (1 / (B : ℝ)) ^ 2 * (S k l * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j))) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ ↦ by ring
      _ = ∑ k : Fin d, ∑ m₁ : Fin B, ∑ m₂ : Fin B, ∑ l : Fin d,
            (1 / (B : ℝ)) ^ 2 * (S k l * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.sum_comm]
      _ = (1 / (B : ℝ)) ^ 2 *
            ∑ m₁ : Fin B, ∑ m₂ : Fin B, ∑ k : Fin d, ∑ l : Fin d,
              S k l * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.sum_comm]
  simp_rw [hpoint, integral_const_mul]
  let ν : Measure (Fin B → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H
  have hint_m2 : ∀ m₁ m₂ : Fin B,
      Integrable (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
        ∑ k : Fin d, ∑ l : Fin d, S k l * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j))) ν :=
    fun m₁ m₂ ↦ integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (pi_gaussian_integrable_batch_term B H m₁ m₂ i k l j).const_mul _
  have hinner : ∀ m₁ m₂ : Fin B,
      (∫ ω : Fin B → EuclideanSpace ℝ (Fin d),
        ∑ k : Fin d, ∑ l : Fin d, S k l * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) ∂ν) =
        ∑ k : Fin d, ∑ l : Fin d, S k l *
          (if m₁ = m₂ then H i k * H l j + H i l * H k j + H i j * H k l
           else H i k * H l j) := fun m₁ m₂ ↦ by
    rw [integral_finsetSum Finset.univ _]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum Finset.univ _]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_const_mul, pi_gaussian_integral_batch_term hH m₁ m₂ i k l j]
      · intro l _
        exact (pi_gaussian_integrable_batch_term B H m₁ m₂ i k l j).const_mul (S k l)
    · intro k _
      exact integrable_finsetSum Finset.univ fun l _ ↦
        (pi_gaussian_integrable_batch_term B H m₁ m₂ i k l j).const_mul (S k l)
  have hm_sum :
      (∫ ω : Fin B → EuclideanSpace ℝ (Fin d),
        ∑ m₁ : Fin B, ∑ m₂ : Fin B, ∑ k : Fin d, ∑ l : Fin d,
          S k l * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) ∂ν) =
        ∑ m₁ : Fin B, ∑ m₂ : Fin B, ∑ k : Fin d, ∑ l : Fin d, S k l *
          (if m₁ = m₂ then H i k * H l j + H i l * H k j + H i j * H k l
           else H i k * H l j) := by
    rw [integral_finsetSum Finset.univ _]
    · refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [integral_finsetSum Finset.univ _]
      · refine Finset.sum_congr rfl fun m₂ _ ↦ hinner m₁ m₂
      · intro m₂ _
        exact hint_m2 m₁ m₂
    · intro m₁ _
      exact integrable_finsetSum Finset.univ fun m₂ _ ↦ hint_m2 m₁ m₂
  change (1 / (B : ℝ)) ^ 2 *
      (∫ ω : Fin B → EuclideanSpace ℝ (Fin d),
        ∑ m₁ : Fin B, ∑ m₂ : Fin B, ∑ k : Fin d, ∑ l : Fin d,
          S k l * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) ∂ν) = _
  rw [hm_sum]
  have hsplit : ∀ m₁ : Fin B,
      (∑ m₂ : Fin B, ∑ k : Fin d, ∑ l : Fin d, S k l *
        (if m₁ = m₂ then H i k * H l j + H i l * H k j + H i j * H k l else H i k * H l j)) =
      (B : ℝ) * (∑ k : Fin d, ∑ l : Fin d, S k l * (H i k * H l j)) +
        ∑ k : Fin d, ∑ l : Fin d, S k l * (H i l * H k j + H i j * H k l) := fun m₁ ↦ by
    have hsplit2 : ∀ m₂ : Fin B,
        (∑ k : Fin d, ∑ l : Fin d, S k l *
          (if m₁ = m₂ then H i k * H l j + H i l * H k j + H i j * H k l else H i k * H l j)) =
        (∑ k : Fin d, ∑ l : Fin d, S k l * (H i k * H l j)) +
          if m₁ = m₂ then ∑ k : Fin d, ∑ l : Fin d, S k l * (H i l * H k j + H i j * H k l)
          else 0 := fun m₂ ↦ by
      by_cases hm : m₁ = m₂
      · simp [hm, mul_add, Finset.sum_add_distrib, add_assoc]
      · simp [hm]
    simp_rw [hsplit2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    congr 1
    simp
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have h1 : (∑ k : Fin d, ∑ l : Fin d, S k l * (H i k * H l j)) = (H * S * H) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : (∑ k : Fin d, ∑ l : Fin d, S k l * (H i l * H k j + H i j * H k l)) =
      (H * Sᵀ * H) i j + (H * S).trace * H i j := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [hHsym l k]; ring
  rw [h1, h2]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hBne]
  ring

/-- Symmetric minibatch Gaussian fourth-moment identity: for minibatch size `B ≥ 1`, `H ⪰ 0`, and
symmetric $S$, $\mathbb{E}[\bar{X} S \bar{X}] = \left(1 + \frac{1}{B}\right) H S H +
\frac{1}{B} \mathrm{Tr}(H S) H$. -/
theorem eq_gaussian_fourth_batch_symm {B : ℕ} (hB : 0 < B) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    minibatchFourthMomentMatrix B H S =
      (1 + 1 / (B : ℝ)) • (H * S * H) + ((1 / (B : ℝ)) * (H * S).trace) • H := by
  rw [eq_gaussian_fourth_batch_general hB hH S, hS.eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Minibatch Gaussian fourth-moment Loewner upper bound: for `B ≥ 1` and $H, S \succeq 0$,
$\mathbb{E}[\bar{X} S \bar{X}] \preceq \left(1 + \frac{2}{B}\right) \mathrm{Tr}(H S) H$. -/
theorem eq_gaussian_fourth_batch_loewner {B : ℕ} (hB : 0 < B) {H S : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (hS : S.PosSemidef) :
    minibatchFourthMomentMatrix B H S ≤ ((1 + 2 / (B : ℝ)) * (H * S).trace) • H := by
  have hsym : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  rw [eq_gaussian_fourth_batch_symm hB hH hsym]
  have hle := posSemidef_mul_mul_le_trace_mul hH hS
  have hcoeff : 0 ≤ 1 + 1 / (B : ℝ) := by positivity
  rw [Matrix.le_iff] at hle ⊢
  have hsm := hle.smul hcoeff
  have hrew : ((1 + 2 / (B : ℝ)) * (H * S).trace) • H -
      ((1 + 1 / (B : ℝ)) • (H * S * H) + ((1 / (B : ℝ)) * (H * S).trace) • H) =
      (1 + 1 / (B : ℝ)) • ((H * S).trace • H - H * S * H) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hrew]
  simpa [smul_sub] using hsm

/-- Centered minibatch fourth-moment expectation $\mathbb{E}[(\bar{X} - H) S (\bar{X} - H)]$,
whose identity is $\frac{1}{B}(H S^\top H + \mathrm{Tr}(H S) H)$ and which satisfies the
Loewner bound $\preceq \frac{2}{B} \mathrm{Tr}(H S) H$ for $H, S \succeq 0$. -/
noncomputable def minibatchCenteredFourthMoment (B : ℕ) (H S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω : Fin B → EuclideanSpace ℝ (Fin d),
      ((minibatchCovMatrix B ω - H) * S * (minibatchCovMatrix B ω - H)) i j
        ∂(Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H)

/-- Entrywise integrability of the empirical minibatch covariance matrix `minibatchCovMatrix`
under i.i.d. Gaussian covariates `x_1, ..., x_B ~ N(0, H)`. -/
theorem integrable_minibatchCovMatrix (B : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Integrable (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦ minibatchCovMatrix B ω i j)
      (Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H) := by
  classical
  simp_rw [minibatchCovMatrix_apply]
  refine (integrable_finsetSum _ fun m _ ↦ ?_).const_mul _
  have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦ ω m i * ω m j) =
      fun ω ↦ ∏ r : Fin B, if r = m then (ω r i * ω r j) else 1 := by
    ext ω; rw [Finset.prod_ite_eq']; simp
  rw [heq]
  refine Integrable.fintype_prod
    (f := fun r (x : EuclideanSpace ℝ (Fin d)) ↦ if r = m then x i * x j else 1) fun r ↦ ?_
  split_ifs
  · exact gaussian_integrable_pair_coord H i j
  · exact integrable_const 1

/-- Unbiasedness of the empirical minibatch covariance matrix:
`E[minibatchCovMatrix B ω i j] = H i j` for `B ≥ 1` and `H.PosSemidef`. -/
theorem integral_minibatchCovMatrix {B : ℕ} (hB : 0 < B) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (i j : Fin d) :
    (∫ ω : Fin B → EuclideanSpace ℝ (Fin d), minibatchCovMatrix B ω i j
        ∂(Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H)) = H i j := by
  classical
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  let ν : Measure (Fin B → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H
  simp_rw [minibatchCovMatrix_apply, integral_const_mul]
  have hint_m : ∀ m : Fin B,
      Integrable (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦ ω m i * ω m j) ν := fun m ↦ by
    have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦ ω m i * ω m j) =
        fun ω ↦ ∏ r : Fin B, if r = m then (ω r i * ω r j) else 1 := by
      ext ω; rw [Finset.prod_ite_eq']; simp
    rw [heq]
    refine Integrable.fintype_prod
      (f := fun r (x : EuclideanSpace ℝ (Fin d)) ↦ if r = m then x i * x j else 1) fun r ↦ ?_
    split_ifs
    · exact gaussian_integrable_pair_coord H i j
    · exact integrable_const 1
  rw [integral_finsetSum _ fun m _ ↦ hint_m m]
  have hm_val : ∀ m : Fin B,
      (∫ ω : Fin B → EuclideanSpace ℝ (Fin d), ω m i * ω m j ∂ν) = H i j := fun m ↦ by
    have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦ ω m i * ω m j) =
        fun ω ↦ ∏ r : Fin B, if r = m then (ω r i * ω r j) else 1 := by
      ext ω; rw [Finset.prod_ite_eq']; simp
    rw [heq, MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin B ↦ multivariateGaussian 0 H)
      (fun r (x : EuclideanSpace ℝ (Fin d)) ↦ if r = m then x i * x j else 1)]
    have hprod : (∏ r : Fin B, ∫ x : EuclideanSpace ℝ (Fin d),
        (if r = m then x i * x j else 1) ∂(multivariateGaussian 0 H)) =
        ∫ x : EuclideanSpace ℝ (Fin d), x i * x j ∂(multivariateGaussian 0 H) := by
      rw [Finset.prod_eq_single m]
      · simp
      · intro r _ hr; simp [hr]
      · simp
    rw [hprod, integral_gaussian_pair hH i j]
  simp_rw [hm_val, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hBne]

private lemma integrable_minibatch_quad_prod (B : ℕ) (H S : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    Integrable (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
        (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j)
      (Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H) := by
  classical
  have hpt : ∀ ω : Fin B → EuclideanSpace ℝ (Fin d),
      (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j =
        ∑ m₁ : Fin B, ∑ m₂ : Fin B, ∑ k : Fin d, ∑ l : Fin d,
          ((1 / (B : ℝ)) ^ 2 * S k l) * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) := fun ω ↦ by
    simp only [Matrix.mul_apply, minibatchCovMatrix_apply]
    calc
      ∑ l : Fin d, (∑ k : Fin d, (1 / (B : ℝ) * ∑ m₁ : Fin B, ω m₁ i * ω m₁ k) * S k l) *
          (1 / (B : ℝ) * ∑ m₂ : Fin B, ω m₂ l * ω m₂ j)
          = ∑ l : Fin d, ∑ k : Fin d, ∑ m₁ : Fin B, ∑ m₂ : Fin B,
              ((1 / (B : ℝ)) ^ 2 * S k l) * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ ↦ by ring
      _ = ∑ l : Fin d, ∑ m₁ : Fin B, ∑ k : Fin d, ∑ m₂ : Fin B,
              ((1 / (B : ℝ)) ^ 2 * S k l) * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      _ = ∑ m₁ : Fin B, ∑ l : Fin d, ∑ m₂ : Fin B, ∑ k : Fin d,
              ((1 / (B : ℝ)) ^ 2 * S k l) * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_comm
      _ = ∑ m₁ : Fin B, ∑ m₂ : Fin B, ∑ k : Fin d, ∑ l : Fin d,
              ((1 / (B : ℝ)) ^ 2 * S k l) * ((ω m₁ i * ω m₁ k) * (ω m₂ l * ω m₂ j)) := by
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_comm
  simp_rw [hpt]
  exact integrable_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      (pi_gaussian_integrable_batch_term B H m₁ m₂ i k l j).const_mul _

/-- Entrywise integrability of
`((minibatchCovMatrix B ω - H) * S * (minibatchCovMatrix B ω - H)) i j`
under i.i.d. Gaussian covariates `x_1, ..., x_B ~ N(0, H)`. -/
theorem integrable_minibatchCenteredFourthMoment_entry (B : ℕ)
    (H S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Integrable (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
        ((minibatchCovMatrix B ω - H) * S * (minibatchCovMatrix B ω - H)) i j)
      (Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H) := by
  classical
  let ν : Measure (Fin B → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H
  have hdecomp : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
        ((minibatchCovMatrix B ω - H) * S * (minibatchCovMatrix B ω - H)) i j) =
      fun ω ↦ (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j -
        (H * S * minibatchCovMatrix B ω) i j -
        (minibatchCovMatrix B ω * S * H) i j +
        (H * S * H) i j := by
    ext ω
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
    ring
  rw [hdecomp]
  have hint_cov := integrable_minibatchCovMatrix B H
  have hint_prod := integrable_minibatch_quad_prod B H S i j
  have hint1 : Integrable (fun ω ↦ (H * S * minibatchCovMatrix B ω) i j) ν := by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun l _ ↦ (hint_cov l j).const_mul ((H * S) i l)
  have hint2 : Integrable (fun ω ↦ (minibatchCovMatrix B ω * S * H) i j) ν := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ by
      have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
          minibatchCovMatrix B ω i k * S k l * H l j) =
          fun ω ↦ (S k l * H l j) * minibatchCovMatrix B ω i k := by ext ω; ring
      rw [heq]
      exact (hint_cov i k).const_mul _
  exact ((hint_prod.sub hint1).sub hint2).add (integrable_const _)

/-- Exact variance-covariance identity for centered Gaussian minibatch second moments. -/
theorem minibatch_centered_fourth_eq {B : ℕ} (hB : 0 < B) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (S : Matrix (Fin d) (Fin d) ℝ) :
    minibatchCenteredFourthMoment B H S =
      (1 / (B : ℝ)) • (H * Sᵀ * H) + ((1 / (B : ℝ)) * (H * S).trace) • H := by
  classical
  let ν : Measure (Fin B → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin B ↦ multivariateGaussian 0 H
  have hmean_entry := fun i j ↦ integral_minibatchCovMatrix hB hH i j
  have hint_cov := integrable_minibatchCovMatrix B H
  have hgen := eq_gaussian_fourth_batch_general hB hH S
  ext i j
  have hint_prod := integrable_minibatch_quad_prod B H S i j
  have hdecomp : ∀ ω : Fin B → EuclideanSpace ℝ (Fin d),
      ((minibatchCovMatrix B ω - H) * S * (minibatchCovMatrix B ω - H)) i j =
        (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j -
        (H * S * minibatchCovMatrix B ω) i j -
        (minibatchCovMatrix B ω * S * H) i j +
        (H * S * H) i j := fun ω ↦ by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
    ring
  change (∫ ω, ((minibatchCovMatrix B ω - H) * S * (minibatchCovMatrix B ω - H)) i j ∂ν) = _
  simp_rw [hdecomp]
  have hint1 : Integrable (fun ω ↦ (H * S * minibatchCovMatrix B ω) i j) ν := by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun l _ ↦ (hint_cov l j).const_mul ((H * S) i l)
  have hint2 : Integrable (fun ω ↦ (minibatchCovMatrix B ω * S * H) i j) ν := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ by
      have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
          minibatchCovMatrix B ω i k * S k l * H l j) =
          fun ω ↦ (S k l * H l j) * minibatchCovMatrix B ω i k := by ext ω; ring
      rw [heq]
      exact (hint_cov i k).const_mul _
  have hint_sub1 : Integrable (fun ω ↦
      (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j -
      (H * S * minibatchCovMatrix B ω) i j) ν := hint_prod.sub hint1
  have hint_sub2 : Integrable (fun ω ↦
      ((minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j -
      (H * S * minibatchCovMatrix B ω) i j) -
      (minibatchCovMatrix B ω * S * H) i j) ν := hint_sub1.sub hint2
  have hsplit_int :
      (∫ ω, ((minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j -
          (H * S * minibatchCovMatrix B ω) i j -
          (minibatchCovMatrix B ω * S * H) i j + (H * S * H) i j) ∂ν) =
      (∫ ω, (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j ∂ν) -
      (∫ ω, (H * S * minibatchCovMatrix B ω) i j ∂ν) -
      (∫ ω, (minibatchCovMatrix B ω * S * H) i j ∂ν) +
      (∫ _, (H * S * H) i j ∂ν) := by
    rw [integral_add hint_sub2 (integrable_const _),
      integral_sub hint_sub1 hint2, integral_sub hint_prod hint1]
  have h1val : (∫ ω, (H * S * minibatchCovMatrix B ω) i j ∂ν) = (H * S * H) i j := by
    simp only [Matrix.mul_apply]
    rw [integral_finsetSum _ fun l _ ↦ (hint_cov l j).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, hmean_entry l j]
  have h2val : (∫ ω, (minibatchCovMatrix B ω * S * H) i j ∂ν) = (H * S * H) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ by
      have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
          minibatchCovMatrix B ω i k * S k l * H l j) =
          fun ω ↦ (S k l * H l j) * minibatchCovMatrix B ω i k := by ext ω; ring
      rw [heq]; exact (hint_cov i k).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ by
      have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
          minibatchCovMatrix B ω i k * S k l * H l j) =
          fun ω ↦ (S k l * H l j) * minibatchCovMatrix B ω i k := by ext ω; ring
      rw [heq]; exact (hint_cov i k).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : (fun ω : Fin B → EuclideanSpace ℝ (Fin d) ↦
        minibatchCovMatrix B ω i k * S k l * H l j) =
        fun ω ↦ (S k l * H l j) * minibatchCovMatrix B ω i k := by ext ω; ring
    rw [heq, integral_const_mul, hmean_entry i k]
    ring
  have h0val : (∫ ω, (minibatchCovMatrix B ω * S * minibatchCovMatrix B ω) i j ∂ν) =
      (H * S * H + (1 / (B : ℝ)) • (H * Sᵀ * H) + ((1 / (B : ℝ)) * (H * S).trace) • H) i j := by
    rw [← hgen]; rfl
  have hcval : (∫ _, (H * S * H) i j ∂ν) = (H * S * H) i j := by
    rw [integral_const]
    have hprob : ν.real Set.univ = 1 := by simp [ν]
    simp [hprob]
  rw [hsplit_int, h0val, h1val, h2val, hcval]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Centered minibatch fourth-moment Loewner bound:
$\mathbb{E}[(\bar{X} - H)S(\bar{X} - H)] \preceq \frac{2}{B} \mathrm{Tr}(H S) H$ for
$H, S \succeq 0$. -/
theorem minibatch_centered_fourth_loewner {B : ℕ} (hB : 0 < B) {H S : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) (hS : S.PosSemidef) :
    minibatchCenteredFourthMoment B H S ≤ ((2 / (B : ℝ)) * (H * S).trace) • H := by
  have hsym : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  rw [minibatch_centered_fourth_eq hB hH S, hsym.eq]
  have hle := posSemidef_mul_mul_le_trace_mul hH hS
  have hcoeff : 0 ≤ 1 / (B : ℝ) := by positivity
  rw [Matrix.le_iff] at hle ⊢
  have hsm := hle.smul hcoeff
  have hrew : ((2 / (B : ℝ)) * (H * S).trace) • H -
      ((1 / (B : ℝ)) • (H * S * H) + ((1 / (B : ℝ)) * (H * S).trace) • H) =
      (1 / (B : ℝ)) • ((H * S).trace • H - H * S * H) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hrew]
  simpa [smul_sub] using hsm

end GaussianFourthMoment

end Papers.arxiv_2606_19179
