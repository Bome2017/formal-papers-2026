module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilhan Kim, "Information-Geometric
   Decomposition of Generalization Error in Unsupervised Learning", arXiv:2604.12340 (v1),
   https://arxiv.org/abs/2604.12340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2604_12340.InfoGeomDecomposition

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# $\epsilon$-PCA Model Class, Rotational Equivalence, and Diagonal $\diamond$-Reformulation

This module formalizes Sections 4.1, 4.3, and 5.2 of Gilhan Kim, *Information-Geometric
Decomposition of Generalization Error in Unsupervised Learning* (`arXiv:2604.12340v1`):

1. **Per-direction Gaussian KL cost function**: $f(x) = 1/x + \log x$ attains its unique global
   minimum $f(1) = 1$ on $(0, \infty)$, is strictly decreasing on $(0, 1]$ and strictly increasing
   on $[1, \infty)$, and for every $\epsilon \in (0, 1)$ admits a unique partner root
   $\widetilde{\lambda} > 1$ with $f(\widetilde{\lambda}) = f(\epsilon)$.
2. **$\epsilon$-PCA and $\diamond$-model Gaussian families**: rank-$N_K$ $\epsilon$-PCA models
   $\mathcal{N}(0, U \mathrm{diag}(d_1, \dots, d_{N_K}, \epsilon, \dots, \epsilon) U^\top)$ and
   coordinate-aligned $\diamond$-models
   $\mathcal{N}(0, \mathrm{diag}(d_1, \dots, d_{N_K}, \epsilon, \dots, \epsilon))$ on
   `EuclideanSpace ℝ (Fin n)`.
3. **Non-e-flatness of eigen-$\epsilon$-PCA vs.\ e-flatness of the $\diamond$-family**: the
   curved rank-constrained $\epsilon$-PCA family fails e-flatness even in dimension $n = 2,
   N_K = 1$, whereas the diagonal $\diamond$-family is an affine slice in precision parameters and
   hence e-flat.
4. **Rotational equivalence on isotropic data**: for $P = \mathcal{N}(0, I_n)$,
   $D_{\mathrm{KL}}(P \Vert Q^m) = D_{\mathrm{KL}}(P \Vert \widetilde{Q}^m)$ realization by
   realization, with exact closed-form value
   $\frac{1}{2}\bigl(\sum_{i=1}^{N_K} f(\lambda_i^{(m)}) + (n - N_K) f(\epsilon) - n\bigr)$.
5. **m-projection, model error, and rate-distortion distortion**: the m-projection onto
   $\mathcal{M}_\diamond^{N_K}$ sets $d_1 = \cdots = d_{N_K} = 1$, yielding model error
   $\mathrm{ME} = \frac{1}{2}(n - N_K)(f(\epsilon) - 1)$ and per-direction rate-distortion
   distortion $D_{\mathrm{KL}}(\mathcal{N}(0, 1) \Vert \mathcal{N}(0, \epsilon)) =
   \frac{1}{2}(f(\epsilon) - 1)$.

## Main declarations

* `Papers.arxiv_2604_12340.gaussianCost`,
  `Papers.arxiv_2604_12340.one_le_gaussianCost`,
  `Papers.arxiv_2604_12340.gaussianCost_two_roots`: per-direction Gaussian KL cost function.
* `Papers.arxiv_2604_12340.epcaCov`, `Papers.arxiv_2604_12340.epcaGaussian`,
  `Papers.arxiv_2604_12340.diamondCov`, `Papers.arxiv_2604_12340.diamondGaussian`,
  `Papers.arxiv_2604_12340.epcaModelClass`, `Papers.arxiv_2604_12340.diamondModelClass`:
  $\epsilon$-PCA and $\diamond$-model Gaussian families.
* `Papers.arxiv_2604_12340.epcaModelClass_not_isEFlat`,
  `Papers.arxiv_2604_12340.diamondParamSubspace`: non-e-flatness of eigen-$\epsilon$-PCA vs.\
  affine precision structure of the $\diamond$-family.
* `Papers.arxiv_2604_12340.rotational_equivalence_isotropic`,
  `Papers.arxiv_2604_12340.two_mul_toReal_klDiv_isotropic_epcaGaussian`: rotational
  equivalence and single-realization KL formula on isotropic Gaussian data.
* `Papers.arxiv_2604_12340.diamondMProjection`,
  `Papers.arxiv_2604_12340.klDiv_isotropic_diamondMProjection_le`,
  `Papers.arxiv_2604_12340.two_mul_toReal_klDiv_isotropic_diamondMProjection`,
  `Papers.arxiv_2604_12340.toReal_klDiv_oneDim_standard_normal_eq`: m-projection, model error,
  and rate-distortion per-direction distortion.

## Source correspondence

* `\label{eq:trueGaussian}`, `\label{eq:epca-class}`, `\label{eq:QVm-block}`,
  `\label{eq:GEepca-realisation}` in `main_arxiv.tex`.
* `\label{rem:not-only-hidden}`: `epcaModelClass_not_isEFlat`.
* `\label{eq:Mfam-diamond}`, `\label{eq:Qtildem}`: `diamondCov`, `diamondGaussian`,
  `diamondModelClass`, `diamondParamSubspace`.
* `\label{lem:rot-equiv}` (`\label{eq:rot-equiv}`): `rotational_equivalence_isotropic`,
  `toReal_rotational_equivalence_isotropic`.
* `\label{eq:gausKL}`, `\label{eq:Q0diamond}`, `\label{eq:ME-r}`:
  `diamondMProjection`, `klDiv_isotropic_diamondMProjection_le`,
  `two_mul_toReal_klDiv_isotropic_diamondMProjection`.
* Section 5.2 rate-distortion identity: `toReal_klDiv_oneDim_standard_normal_eq`.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_12340

/-! ### 1. Per-direction Gaussian KL cost function $f(x) = 1/x + \log x$ -/

/-- Per-direction Gaussian KL cost function $f(x) = 1/x + \log x$. -/
noncomputable def gaussianCost (x : ℝ) : ℝ :=
  1 / x + Real.log x

/-- Definitional unfolding of `gaussianCost`. -/
lemma gaussianCost_def (x : ℝ) : gaussianCost x = 1 / x + Real.log x := rfl

/-- Value at $x = 1$: $f(1) = 1$. -/
@[simp]
lemma gaussianCost_one : gaussianCost 1 = 1 := by
  simp [gaussianCost]

/-- Derivative of $f(x) = 1/x + \log x$ for $x \neq 0$: $f'(x) = (x - 1) / x^2$. -/
theorem hasDerivAt_gaussianCost {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt gaussianCost ((x - 1) / x ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  have hsum : HasDerivAt gaussianCost (-(x ^ 2)⁻¹ + x⁻¹) x := h1.add h2
  convert hsum using 1
  field_simp [hx]
  ring

/-- Continuity of `gaussianCost` on $(0, \infty)$. -/
theorem continuousOn_gaussianCost : ContinuousOn gaussianCost (Ioi (0 : ℝ)) := by
  refine ContinuousOn.add ?_ (Real.continuousOn_log.mono fun x hx ↦ hx.ne')
  exact continuousOn_const.div continuousOn_id fun x hx ↦ hx.ne'

/-- `gaussianCost` is strictly decreasing on $(0, 1]$. -/
theorem strictAntiOn_gaussianCost_Ioc : StrictAntiOn gaussianCost (Ioc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (continuousOn_gaussianCost.mono Ioc_subset_Ioi_self) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_gaussianCost hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hx.2) (sq_pos_of_pos hx.1)

/-- `gaussianCost` is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_gaussianCost_Ici : StrictMonoOn gaussianCost (Ici (1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_gaussianCost.mono (Ici_subset_Ioi.mpr zero_lt_one)) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [(hasDerivAt_gaussianCost hx0.ne').deriv]
  exact div_pos (sub_pos.mpr hx) (sq_pos_of_pos hx0)

/-- Global lower bound $1 \le f(x)$ for all $x > 0$. -/
theorem one_le_gaussianCost {x : ℝ} (hx : 0 < x) : 1 ≤ gaussianCost x := by
  rcases le_total x 1 with hx1 | hx1
  · rw [← gaussianCost_one]
    exact strictAntiOn_gaussianCost_Ioc.antitoneOn ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  · rw [← gaussianCost_one]
    exact strictMonoOn_gaussianCost_Ici.monotoneOn (le_rfl : (1 : ℝ) ∈ Ici 1) hx1 hx1

/-- Strict lower bound $1 < f(x)$ for $x > 0$ with $x \neq 1$. -/
theorem one_lt_gaussianCost_of_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    1 < gaussianCost x := by
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · rw [← gaussianCost_one]
    exact strictAntiOn_gaussianCost_Ioc ⟨hx, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · rw [← gaussianCost_one]
    exact strictMonoOn_gaussianCost_Ici (le_rfl : (1 : ℝ) ∈ Ici 1) (hgt.le : x ∈ Ici 1) hgt

/-- For $\epsilon \in (0, 1)$, the equation $f(\lambda) = f(\epsilon)$ admits a unique root
$\widetilde{\lambda} > 1$. -/
theorem gaussianCost_two_roots {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃! l_tilde : ℝ, 1 < l_tilde ∧ gaussianCost l_tilde = gaussianCost ε := by
  have hf_gt1 : 1 < gaussianCost ε := one_lt_gaussianCost_of_ne_one hε0 hε1.ne
  let b : ℝ := Real.exp (gaussianCost ε)
  have hb_gt1 : 1 < b := Real.one_lt_exp_iff.mpr (zero_lt_one.trans hf_gt1)
  have hb_val : gaussianCost ε < gaussianCost b := by
    have hlogb : Real.log b = gaussianCost ε := Real.log_exp _
    rw [show gaussianCost b = 1 / b + Real.log b from rfl, hlogb]
    have hinv : 0 < 1 / b := one_div_pos.mpr (zero_lt_one.trans hb_gt1)
    linarith
  have hivt := intermediate_value_Icc hb_gt1.le
    (continuousOn_gaussianCost.mono fun x hx ↦ zero_lt_one.trans_le hx.1)
  rw [gaussianCost_one] at hivt
  obtain ⟨l_tilde, hl_mem, hl_eq⟩ := hivt ⟨hf_gt1.le, hb_val.le⟩
  have hl_gt1 : 1 < l_tilde := by
    refine lt_of_le_of_ne hl_mem.1 fun h1 ↦ ?_
    rw [← h1, gaussianCost_one] at hl_eq
    linarith
  refine ⟨l_tilde, ⟨hl_gt1, hl_eq⟩, fun y hy ↦ ?_⟩
  exact strictMonoOn_gaussianCost_Ici.injOn (hy.1.le : y ∈ Ici 1)
    (hl_gt1.le : l_tilde ∈ Ici 1) (hy.2.trans hl_eq.symm)

/-! ### 2. $\epsilon$-PCA and $\diamond$-model Gaussian families -/

/-- Eigenvalue profile placing $d_1, \dots, d_k$ on the first $k$ coordinates and the noise
floor $\epsilon$ on the remaining $n - k$ coordinates. -/
def epcaEigs {n k : ℕ} (d : Fin k → ℝ) (ε : ℝ) (i : Fin n) : ℝ :=
  if h : i.1 < k then d ⟨i.1, h⟩ else ε

/-- Positivity of `epcaEigs` when all kept eigenvalues and $\epsilon$ are positive. -/
lemma epcaEigs_pos {n k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) {ε : ℝ} (hε : 0 < ε)
    (i : Fin n) : 0 < epcaEigs d ε i := by
  unfold epcaEigs
  split_ifs with h
  · exact hd _
  · exact hε

/-- Diagonal covariance matrix $\mathrm{diag}(d_1, \dots, d_k, \epsilon, \dots, \epsilon)$ of
the $\diamond$-model family. -/
def diamondCov {n k : ℕ} (d : Fin k → ℝ) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (epcaEigs d ε)

/-- Positive definiteness of `diamondCov d ε`. -/
theorem posDef_diamondCov (n : ℕ) {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, 0 < d i)
    {ε : ℝ} (hε : 0 < ε) :
    (diamondCov (n := n) d ε).PosDef :=
  Matrix.PosDef.diagonal (epcaEigs_pos hd hε)

/-- Rotated covariance matrix $U\,\mathrm{diag}(d_1, \dots, d_k, \epsilon, \dots, \epsilon)\,U^\top$
of an $\epsilon$-PCA model with eigenbasis $U \in O(n)$. -/
def epcaCov {n k : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (d : Fin k → ℝ) (ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U.1 * diamondCov d ε * U.1.transpose

/-- Positive definiteness of `epcaCov U d ε`. -/
theorem posDef_epcaCov {n k : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) {ε : ℝ} (hε : 0 < ε) :
    (epcaCov U d ε).PosDef := by
  have hU_mul : U.1 * U.1.transpose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using U.2.2
  have hU : IsUnit U.1 := (Matrix.isUnit_iff_isUnit_det U.1).mpr
    (isUnit_iff_ne_zero.mpr (by
      have hdet : U.1.det * U.1.transpose.det = 1 := by
        rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
      intro h0
      rw [h0, zero_mul] at hdet
      exact zero_ne_one hdet))
  have hstar : star U.1 = U.1.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U.1
  have hconj := Matrix.IsUnit.posDef_star_right_conjugate_iff (x := diamondCov (n := n) d ε) hU
  rw [hstar] at hconj
  exact hconj.mpr (posDef_diamondCov n hd hε)

/-- Coordinate-aligned $\diamond$-model Gaussian distribution
$\widetilde{Q} = \mathcal{N}(0, \mathrm{diag}(d_1, \dots, d_k, \epsilon, \dots, \epsilon))$
(`\label{eq:Qtildem}`). -/
noncomputable def diamondGaussian {n k : ℕ} (d : Fin k → ℝ) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian 0 (diamondCov d ε)

/-- Eigen-$\epsilon$-PCA Gaussian distribution
$Q = \mathcal{N}(0, U\,\mathrm{diag}(d_1, \dots, d_k, \epsilon, \dots, \epsilon)\,U^\top)$
(`\label{eq:QVm-block}`). -/
noncomputable def epcaGaussian {n k : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin k → ℝ) (ε : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian 0 (epcaCov U d ε)

/-- Rank-$k$ $\epsilon$-PCA model class $\mathcal{M}_{\epsilon\text{-PCA}}^k$
(`\label{eq:epca-class}`). -/
def epcaModelClass (n k : ℕ) (ε : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  { Q | ∃ (U : Matrix.orthogonalGroup (Fin n) ℝ) (d : Fin k → ℝ),
    (∀ i, 0 < d i) ∧ Q = epcaGaussian U d ε }

/-- Coordinate-aligned $\diamond$-model family $\mathcal{M}_{\diamond}^k$
(`\label{eq:Mfam-diamond}`). -/
def diamondModelClass (n k : ℕ) (ε : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  { Q | ∃ (d : Fin k → ℝ), (∀ i, 0 < d i) ∧ Q = diamondGaussian d ε }

/-- Every $\diamond$-model belongs to the rank-$k$ $\epsilon$-PCA model class (taking $U = I_n$). -/
theorem diamondModelClass_subset_epcaModelClass (n k : ℕ) (ε : ℝ) :
    diamondModelClass n k ε ⊆ epcaModelClass n k ε := by
  rintro Q ⟨d, hd, rfl⟩
  refine ⟨1, d, hd, ?_⟩
  simp [epcaGaussian, diamondGaussian, epcaCov]

/-! ### 3. Affine precision structure of $\mathcal{M}_\diamond^k$ vs.\ non-e-flatness of
$\mathcal{M}_{\epsilon\text{-PCA}}^k$ -/

/-- Affine subspace of natural precision parameters $\theta_i = -(2 \Sigma_{ii})^{-1}$
characterizing the e-flat diagonal $\diamond$-family $\mathcal{M}_\diamond^k$ inside the
diagonal Gaussian exponential family on $\mathbb{R}^n$: the last $n - k$ natural parameters are
pinned at $-(2\epsilon)^{-1}$. -/
noncomputable def diamondParamSubspace (n k : ℕ) (ε : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := { θ | ∀ i : Fin n, k ≤ i.1 → θ i = -(2 * ε)⁻¹ }
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ i hi := by
    simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, hp₁ i hi, hp₂ i hi, hp₃ i hi, sub_self, mul_zero, zero_add]

/-- Every $\diamond$-model precision vector $\theta_i = -(2\,\mathrm{epcaEigs}(d, \epsilon)_i)^{-1}$
lies in the affine subspace `diamondParamSubspace n k ε`. -/
lemma precisionVec_mem_diamondParamSubspace {n k : ℕ} (d : Fin k → ℝ) (ε : ℝ) :
    (WithLp.toLp 2 fun i : Fin n ↦ -(2 * epcaEigs d ε i)⁻¹) ∈ diamondParamSubspace n k ε := by
  intro i hi
  have hnot : ¬ i.1 < k := Nat.not_lt.mpr hi
  simp [epcaEigs, hnot]

/-- **Non-e-flatness of the rank-constrained $\epsilon$-PCA class**
(`\label{rem:not-only-hidden}`): for $n = 2, k = 1, \epsilon = 1/2$, the geometric/e-mixture
midpoint of two orthogonal rank-$1$ $\epsilon$-PCA models with kept eigenvalue $2$ is the
isotropic Gaussian $\mathcal{N}(0, (4/5) I_2)$, which does not belong to
$\mathcal{M}_{\epsilon\text{-PCA}}^1$. -/
theorem epcaModelClass_not_isEFlat :
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((4 / 5 : ℝ) • 1) ∉
      epcaModelClass 2 1 (1 / 2) := by
  rintro ⟨U, d, hd, hmeas⟩
  have hcov_eq : ((4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = epcaCov U d (1 / 2) := by
    have h1 := congrArg TauCeti.covMatrix hmeas
    have hpos1 : ((4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by norm_num)
    have hpos2 : (epcaCov U d (1 / 2)).PosSemidef :=
      (posDef_epcaCov U hd (by norm_num)).posSemidef
    rw [TauCeti.Probability.covMatrix_multivariateGaussian _ hpos1, epcaGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hpos2] at h1
    exact h1
  have hU_inv : U.1.transpose * U.1 = 1 := by
    have h := U.2.1
    simpa [Matrix.star_eq_conjTranspose] using h
  have hU_mul : U.1 * U.1.transpose = 1 := by
    have h := U.2.2
    simpa [Matrix.star_eq_conjTranspose] using h
  have htrace : (((4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace =
      (epcaCov U d (1 / 2)).trace := congrArg Matrix.trace hcov_eq
  have hdet : (((4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).det =
      (epcaCov U d (1 / 2)).det := congrArg Matrix.det hcov_eq
  have hdiag_trace : (epcaCov U d (1 / 2)).trace = d 0 + 1 / 2 := by
    rw [epcaCov, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_inv, Matrix.one_mul,
      diamondCov, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp [epcaEigs]
  have hdiag_det : (epcaCov U d (1 / 2)).det = d 0 * (1 / 2) := by
    rw [epcaCov, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
      Matrix.det_one, one_mul, diamondCov, Matrix.det_diagonal, Fin.prod_univ_two]
    simp [epcaEigs]
  have hlhs_trace : (((4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace = 8 / 5 := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hlhs_det : (((4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).det = 16 / 25 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  rw [hlhs_trace, hdiag_trace] at htrace
  rw [hlhs_det, hdiag_det] at hdet
  linarith

/-! ### 4. Single-realization KL formula and rotational equivalence on isotropic data -/

/-- Exact single-realization KL divergence from the isotropic Gaussian $\mathcal{N}(0, I_n)$
to the $\diamond$-model $\widetilde{Q} = \mathcal{N}(0, \mathrm{diag}(d_1, \dots, d_k,
\epsilon, \dots, \epsilon))$ (`\label{eq:GEepca-realisation}`). -/
theorem two_mul_toReal_klDiv_isotropic_diamondGaussian {n k : ℕ} (hk : k ≤ n)
    {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) {ε : ℝ} (hε : 0 < ε) :
    2 * (klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondGaussian d ε)).toReal =
      (∑ i : Fin k, gaussianCost (d i)) + ((n - k : ℕ) : ℝ) * gaussianCost ε - (n : ℝ) := by
  have hS : (diamondCov (n := n) d ε).PosDef := posDef_diamondCov n hd hε
  have heig_pos : ∀ i : Fin n, 0 < epcaEigs d ε i := epcaEigs_pos hd hε
  rw [diamondGaussian, toReal_klDiv_multivariateGaussian_same_mean 0 Matrix.PosDef.one hS,
    Matrix.det_one, div_one, Matrix.mul_one]
  have hdet : (diamondCov (n := n) d ε).det = ∏ i : Fin n, epcaEigs d ε i :=
    Matrix.det_diagonal
  have hinv : (diamondCov (n := n) d ε)⁻¹ =
      Matrix.diagonal (fun i : Fin n ↦ (epcaEigs d ε i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diamondCov, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (heig_pos i).ne']
    · simp [hij]
  have htrace : (diamondCov (n := n) d ε)⁻¹.trace = ∑ i : Fin n, (epcaEigs d ε i)⁻¹ := by
    rw [hinv, Matrix.trace_diagonal]
  have hlog_det : Real.log (diamondCov (n := n) d ε).det =
      ∑ i : Fin n, Real.log (epcaEigs d ε i) := by
    rw [hdet, Real.log_prod fun i _ ↦ (heig_pos i).ne']
  rw [hlog_det, htrace, Fintype.card_fin]
  have hsum_split : (∑ i : Fin n, (Real.log (epcaEigs d ε i) + (epcaEigs d ε i)⁻¹)) =
      (∑ i : Fin k, gaussianCost (d i)) + ((n - k : ℕ) : ℝ) * gaussianCost ε := by
    have hsplit := Fin.sum_univ_add (a := k) (b := n - k)
      (f := fun i : Fin (k + (n - k)) ↦
        let j : Fin n := Fin.cast (Nat.add_sub_of_le hk) i
        Real.log (epcaEigs d ε j) + (epcaEigs d ε j)⁻¹)
    have hreindex : (∑ i : Fin n, (Real.log (epcaEigs d ε i) + (epcaEigs d ε i)⁻¹)) =
        ∑ i : Fin (k + (n - k)),
          (let j : Fin n := Fin.cast (Nat.add_sub_of_le hk) i
          Real.log (epcaEigs d ε j) + (epcaEigs d ε j)⁻¹) :=
      Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hk)).symm _ _ fun i ↦ by simp
    rw [hreindex, hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [epcaEigs, i.2, gaussianCost]
      ring
    · have hconst : ∀ i : Fin (n - k),
          Real.log (epcaEigs d ε (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k i))) +
            (epcaEigs d ε (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k i)))⁻¹ =
            gaussianCost ε := fun i ↦ by
        have hnot : ¬ (k + i.1) < k := Nat.not_lt.mpr (Nat.le_add_right k i.1)
        simp [epcaEigs, hnot, gaussianCost]
        ring
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc 2 * (2⁻¹ * ((∑ i : Fin n, Real.log (epcaEigs d ε i)) - (n : ℝ) +
        ∑ i : Fin n, (epcaEigs d ε i)⁻¹))
      = (∑ i : Fin n, Real.log (epcaEigs d ε i) + ∑ i : Fin n, (epcaEigs d ε i)⁻¹) - (n : ℝ) := by
          ring
    _ = (∑ i : Fin n, (Real.log (epcaEigs d ε i) + (epcaEigs d ε i)⁻¹)) - (n : ℝ) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin k, gaussianCost (d i)) + ((n - k : ℕ) : ℝ) * gaussianCost ε - (n : ℝ) := by
          rw [hsum_split]

/-- **Rotational equivalence on isotropic data** (`\label{lem:rot-equiv}`): for
$P = \mathcal{N}(0, I_n)$ and any eigenbasis $U \in O(n)$, the eigen-$\epsilon$-PCA model $Q$
and the coordinate-aligned $\diamond$-model $\widetilde{Q}$ have identical KL divergence from
$P$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem rotational_equivalence_isotropic {n k : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) {ε : ℝ} (hε : 0 < ε) :
    klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (epcaGaussian U d ε) =
    klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondGaussian d ε) := by
  have hD : (diamondCov (n := n) d ε).PosDef := posDef_diamondCov n hd hε
  have hS : (epcaCov U d ε).PosDef := posDef_epcaCov U hd hε
  have hU_inv : U.1.transpose * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using U.2.1
  have hU_mul : U.1 * U.1.transpose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using U.2.2
  have hdet_U : U.1.det * U.1.transpose.det = 1 := by
    rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
  have hdet_eq : (epcaCov U d ε).det = (diamondCov (n := n) d ε).det := by
    rw [epcaCov, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
      Matrix.det_one, one_mul]
  have hinv_eq : (epcaCov U d ε)⁻¹ = U.1 * (diamondCov (n := n) d ε)⁻¹ * U.1.transpose := by
    refine Matrix.inv_eq_right_inv ?_
    rw [epcaCov]
    calc (U.1 * diamondCov d ε * U.1.transpose) * (U.1 * (diamondCov d ε)⁻¹ * U.1.transpose)
        = U.1 * (diamondCov d ε * ((U.1.transpose * U.1) * (diamondCov d ε)⁻¹)) *
            U.1.transpose := by simp only [Matrix.mul_assoc]
      _ = U.1 * (diamondCov d ε * (diamondCov d ε)⁻¹) * U.1.transpose := by
            rw [hU_inv, Matrix.one_mul]
      _ = U.1 * U.1.transpose := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne'), Matrix.mul_one]
      _ = 1 := hU_mul
  have htrace_eq : (epcaCov U d ε)⁻¹.trace = (diamondCov (n := n) d ε)⁻¹.trace := by
    rw [hinv_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_inv, Matrix.one_mul]
  rw [epcaGaussian, diamondGaussian,
    klDiv_multivariateGaussian_same_mean 0 Matrix.PosDef.one hS,
    klDiv_multivariateGaussian_same_mean 0 Matrix.PosDef.one hD,
    Matrix.det_one, div_one, div_one, Matrix.mul_one, Matrix.mul_one, hdet_eq, htrace_eq]

/-- Real-valued rotational equivalence (`\label{lem:rot-equiv}`). -/
theorem toReal_rotational_equivalence_isotropic {n k : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin k → ℝ} (hd : ∀ i, 0 < d i)
    {ε : ℝ} (hε : 0 < ε) :
    (klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (epcaGaussian U d ε)).toReal =
    (klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondGaussian d ε)).toReal := by
  rw [rotational_equivalence_isotropic U hd hε]

/-- Exact single-realization KL divergence for the eigen-$\epsilon$-PCA model
(`\label{eq:GEepca-realisation}`). -/
theorem two_mul_toReal_klDiv_isotropic_epcaGaussian {n k : ℕ} (hk : k ≤ n)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin k → ℝ} (hd : ∀ i, 0 < d i)
    {ε : ℝ} (hε : 0 < ε) :
    2 * (klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (epcaGaussian U d ε)).toReal =
      (∑ i : Fin k, gaussianCost (d i)) + ((n - k : ℕ) : ℝ) * gaussianCost ε - (n : ℝ) := by
  rw [toReal_rotational_equivalence_isotropic U hd hε,
    two_mul_toReal_klDiv_isotropic_diamondGaussian hk hd hε]

/-! ### 5. m-projection onto $\mathcal{M}_\diamond^k$, Model Error, and Rate–Distortion -/

/-- m-projection $\widetilde{Q}^0 = \mathcal{N}(0, \mathrm{diag}(1, \dots, 1,
\epsilon, \dots, \epsilon))$ of $\mathcal{N}(0, I_n)$ onto $\mathcal{M}_\diamond^k$
(`\label{eq:Q0diamond}`). -/
noncomputable def diamondMProjection (n k : ℕ) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  diamondGaussian (fun _ : Fin k ↦ (1 : ℝ)) ε

/-- Closed-form model error (`\label{eq:ME-r}`):
$2\,\mathrm{ME} = 2\,D_{\mathrm{KL}}(\mathcal{N}(0, I_n) \Vert \widetilde{Q}^0) =
(n - k)(f(\epsilon) - 1)$. -/
theorem two_mul_toReal_klDiv_isotropic_diamondMProjection {n k : ℕ} (hk : k ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    2 * (klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondMProjection n k ε)).toReal =
      ((n - k : ℕ) : ℝ) * (gaussianCost ε - 1) := by
  rw [diamondMProjection,
    two_mul_toReal_klDiv_isotropic_diamondGaussian hk (fun _ ↦ zero_lt_one) hε]
  simp only [gaussianCost_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  rw [hnk]
  ring

/-- Optimality of $\widetilde{Q}^0$ (`\label{eq:Q0diamond}`): $\widetilde{Q}^0$ minimizes
$D_{\mathrm{KL}}(\mathcal{N}(0, I_n) \Vert Q)$ over all $Q \in \mathcal{M}_\diamond^k$. -/
theorem klDiv_isotropic_diamondMProjection_le {n k : ℕ} (hk : k ≤ n)
    {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) {ε : ℝ} (hε : 0 < ε) :
    klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondMProjection n k ε) ≤
    klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondGaussian d ε) := by
  have hne1 : klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondMProjection n k ε) ≠ ∞ :=
    klDiv_multivariateGaussian_ne_top Matrix.PosDef.one
      (posDef_diamondCov n (fun _ ↦ zero_lt_one) hε)
  have hne2 : klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondGaussian d ε) ≠ ∞ :=
    klDiv_multivariateGaussian_ne_top Matrix.PosDef.one (posDef_diamondCov n hd hε)
  rw [← ENNReal.toReal_le_toReal hne1 hne2]
  have hle2 : 2 * (klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondMProjection n k ε)).toReal ≤
    2 * (klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (diamondGaussian d ε)).toReal := by
    rw [two_mul_toReal_klDiv_isotropic_diamondMProjection hk hε,
      two_mul_toReal_klDiv_isotropic_diamondGaussian hk hd hε]
    have hsum_ge : (k : ℝ) ≤ ∑ i : Fin k, gaussianCost (d i) := by
      calc (k : ℝ) = ∑ _ : Fin k, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin k, gaussianCost (d i) :=
            Finset.sum_le_sum fun i _ ↦ one_le_gaussianCost (hd i)
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
    rw [hnk]
    linarith
  linarith

/-- Rate–distortion per-discarded-direction distortion identity (Section 5.2):
$D_{\mathrm{KL}}(\mathcal{N}(0, 1) \Vert \mathcal{N}(0, \epsilon)) =
\frac{1}{2}(f(\epsilon) - 1)$. -/
theorem toReal_klDiv_oneDim_standard_normal_eq {ε : ℝ} (hε : 0 < ε) :
    (klDiv (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (ε • 1))).toReal =
      2⁻¹ * (gaussianCost ε - 1) := by
  have hS : (ε • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hε
  have hinv : (ε • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = ε⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hε.ne', one_smul, Matrix.one_mul]
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 Matrix.PosDef.one hS,
    Matrix.det_one, div_one, Matrix.mul_one, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, pow_one, mul_one, hinv, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one, gaussianCost, one_div]
  ring

end Papers.arxiv_2604_12340
