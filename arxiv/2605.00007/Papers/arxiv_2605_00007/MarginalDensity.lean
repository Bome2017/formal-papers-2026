module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00007.Defs
public import Papers.arxiv_2605_00007.PWCProtocol
public import Papers.arxiv_2605_00007.GaussianMixtureScore
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Closed-Form Time-Marginal Density for Gaussian-Mixture Targets

Formalizes Proposition `prop:marginal` (`SI:eq:derived-Kt`--`SI:eq:p-star-gm`) in both unnormalized
and normalized Gaussian-mixture forms, together with terminal convergence $p_t^* \to
p^{(\mathrm{tar})}$
as $t \to 1^-$ (`SI:theory:sot`).

## Main declarations

* `Papers.arxiv_2605_00007.marginalK`, `Papers.arxiv_2605_00007.marginalAlpha`,
  `Papers.arxiv_2605_00007.marginalDBar`, `Papers.arxiv_2605_00007.marginalSk`,
  `Papers.arxiv_2605_00007.marginalMk`, `Papers.arxiv_2605_00007.marginalHk`:
  derived precision, shift, and component parameters for `prop:marginal`.
* `Papers.arxiv_2605_00007.marginalPrefactor`, `Papers.arxiv_2605_00007.marginalCompWeight`,
  `Papers.arxiv_2605_00007.marginalNormSimplex`: positive prefactor and normalized simplex
  weights.
* `Papers.arxiv_2605_00007.prop_marginal_unnormalized`,
  `Papers.arxiv_2605_00007.prop_marginal_normalized_mixture`, and
  `Papers.arxiv_2605_00007.prop_marginal_tendsto_target`: closed-form optimal marginal density
  identities and $t \to 1^-$ convergence to the target Gaussian mixture.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 1006-1025 and 1587-1625 (`\label{SI:theory:sot}`,
  `\label{prop:marginal}`, `\label{SI:eq:derived-Kt}`, `\label{SI:eq:Mk}`, `\label{SI:eq:hk}`,
  `\label{SI:eq:p-star-gm}`) in `arXiv:2605.00007` (v1).

## Formalization notes

None (see `Papers.arxiv_2605_00007.GaussianMixtureScore` for the probe-mean shift repair in
`SI:eq:Kt-mut`, already incorporated into `marginalDBar`).
-/

public section

namespace Papers.arxiv_2605_00007

open Convexity Filter MeasureTheory InnerProductSpace TauCeti.Probability
open scoped RealInnerProductSpace NNReal Matrix Topology

section MarginalDensity

private theorem toEuclideanLin_mul_aux' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private theorem toEuclideanLin_one_aux' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin]

private theorem inv_det_rpow_neg_half_aux' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (M⁻¹).det ^ (-(1 : ℝ) / 2) = M.det ^ ((1 : ℝ) / 2) := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hM.det_pos.le,
    ← Real.rpow_neg hM.det_pos.le]; ring_nf

private theorem rpow_neg_half_nonneg_aux' (r : ℝ) : 0 ≤ r ^ (-(1 : ℝ) / 2) := by
  rcases le_or_gt 0 r with h | h
  · exact Real.rpow_nonneg h _
  · rw [Real.rpow_def_of_neg h, show -(1 : ℝ) / 2 * Real.pi = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero]

private theorem rpow_card_cancel_aux' (n : ℕ) :
    (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
  rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]

private theorem integral_mixturePDFReal_aux' {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) :
    ∫ y, multivariateGaussianMixturePDFReal π m S y = 1 := by
  have hint : ∀ k, Integrable (multivariateGaussianPDFReal (m k) (S k)) volume := fun k ↦ by
    have hd := multivariateGaussian_eq_withDensity (hS k) (m k)
    simp_rw [multivariateGaussianPDF_def] at hd
    exact integrable_of_eq_withDensity hd
      (measurable_multivariateGaussianPDFReal (m k) (S k)).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg (m k) (S k)))
  have h1 : ∀ k, ∫ y, multivariateGaussianPDFReal (m k) (S k) y = 1 := fun k ↦ by
    have ha : ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂(ProbabilityTheory.multivariateGaussian
        (m k) (S k)) = 1 := by simp
    rw [multivariateGaussian_eq_withDensity (hS k) (m k)] at ha
    have hb := integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (measurable_multivariateGaussianPDFReal (m k) (S k)).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg (m k) (S k))) (fun _ ↦ (1 : ℝ))
    simp only [multivariateGaussianPDF_def, smul_eq_mul, mul_one] at ha hb; rw [← hb, ha]
  simp_rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hS k)]
  rw [integral_finsetSum _ fun k _ ↦ (hint k).const_mul _]
  simp only [integral_const_mul, h1, mul_one]
  exact StdSimplex.sum_coe_weights π

private theorem simplex_weighted_sum_pos_aux' {κ : Type*} [Fintype κ] (π : StdSimplex ℝ≥0 κ)
    (f : κ → ℝ) (hf_nn : ∀ k, 0 ≤ f k) (hf_pos : ∀ k, π.weights k ≠ 0 → 0 < f k) :
    0 < ∑ k, (π.weights k : ℝ) * f k := by
  have hk : ∃ k, π.weights k ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero (π.total_of_fintype ▸ Finset.sum_eq_zero fun k _ ↦ h k)
  rcases hk with ⟨k₀, hk₀⟩
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hf_nn k))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk₀)) (hf_pos k₀ hk₀)⟩

/-- Derived precision $K_t = c_t^{(-)} - a_1^{(+)}$ (`SI:eq:derived-Kt`). -/
def marginalK (cMinus aPlus1 : ℝ) : ℝ := cMinus - aPlus1

@[simp] theorem marginalK_apply (cMinus aPlus1 : ℝ) :
    marginalK cMinus aPlus1 = cMinus - aPlus1 := by rfl

/-- Derived coupling ratio $\alpha_t = b_t^{(-)} / K_t$ (`SI:eq:derived-Kt`). -/
noncomputable def marginalAlpha (bMinus cMinus aPlus1 : ℝ) : ℝ :=
  bMinus / marginalK cMinus aPlus1

theorem marginalAlpha_apply (bMinus cMinus aPlus1 : ℝ) :
    marginalAlpha bMinus cMinus aPlus1 = bMinus / marginalK cMinus aPlus1 := by rfl

/-- Derived mean-shift vector $\bar d_t$ (`SI:eq:derived-Kt`). -/
noncomputable def marginalDBar {E : Type*} [AddCommGroup E] [Module ℝ E]
    (bMinus cMinus : ℝ) (sMinus : E) (aPlus1 : ℝ) (sPlus1 νt ν1 : E) : E :=
  (1 / marginalK cMinus aPlus1) • (thetaYMinus sMinus cMinus bMinus νt - thetaPlus sPlus1 aPlus1 ν1)

theorem marginalDBar_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (bMinus cMinus : ℝ)
    (sMinus : E) (aPlus1 : ℝ) (sPlus1 νt ν1 : E) :
    marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1 = (1 / marginalK cMinus aPlus1) •
      (thetaYMinus sMinus cMinus bMinus νt - thetaPlus sPlus1 aPlus1 ν1) := by rfl

/-- Derived component covariance $S_k(t) = \Sigma_k + K_t^{-1} I$ (`SI:eq:derived-Kt`). -/
noncomputable def marginalSk {ι : Type*} [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) (K : ℝ) : Matrix ι ι ℝ := Sig + K⁻¹ • (1 : Matrix ι ι ℝ)

@[simp] theorem marginalSk_apply {ι : Type*} [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) (K : ℝ) : marginalSk Sig K = Sig + K⁻¹ • (1 : Matrix ι ι ℝ) := by rfl

/-- Component precision matrix $M_k(t)$ (`SI:eq:Mk`). -/
noncomputable def marginalMk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (aPlus aMinus bMinus K : ℝ) (Sig : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (aPlus + aMinus - bMinus ^ 2 / K) • (1 : Matrix ι ι ℝ) + (bMinus / K) ^ 2 • (marginalSk Sig K)⁻¹

theorem marginalMk_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (aPlus aMinus bMinus K : ℝ) (Sig : Matrix ι ι ℝ) : marginalMk aPlus aMinus bMinus K Sig =
      (aPlus + aMinus - bMinus ^ 2 / K) • (1 : Matrix ι ι ℝ) +
        (bMinus / K) ^ 2 • (marginalSk Sig K)⁻¹ := by rfl

/-- Component linear canonical parameter $h_k(t)$ (`SI:eq:hk`). -/
noncomputable def marginalHk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (aPlus aMinus bMinus K : ℝ) (sPlus rMinus dBar νt m : EuclideanSpace ℝ ι)
    (Sig : Matrix ι ι ℝ) : EuclideanSpace ℝ ι :=
  thetaPlus sPlus aPlus νt + thetaXMinus rMinus aMinus bMinus νt + bMinus • dBar +
    (bMinus / K) • (marginalSk Sig K)⁻¹.toEuclideanLin (m - dBar)

theorem marginalHk_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (aPlus aMinus bMinus K : ℝ)
    (sPlus rMinus dBar νt m : EuclideanSpace ℝ ι) (Sig : Matrix ι ι ℝ) :
    marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt m Sig =
      thetaPlus sPlus aPlus νt + thetaXMinus rMinus aMinus bMinus νt + bMinus • dBar +
        (bMinus / K) • (marginalSk Sig K)⁻¹.toEuclideanLin (m - dBar) := by rfl

/-- Explicit unnormalized prefactor $C > 0$ in `prop:marginal` (`SI:eq:p-star-gm`). -/
noncomputable def marginalPrefactor {ι : Type*} [Fintype ι]
    (aPlus aMinus bMinus cMinus ZPlus ZMinus aPlus1 ZPlus1 : ℝ)
    (sPlus rMinus sMinus sPlus1 νt ν1 : EuclideanSpace ℝ ι) : ℝ :=
  let K := marginalK cMinus aPlus1
  let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
  ZPlus * (ZMinus / ZPlus1) * K ^ (-(Fintype.card ι : ℝ) / 2) *
    Real.exp (-(aPlus / 2) * ‖νt‖ ^ 2 - ⟪sPlus, νt⟫ -
      ((aMinus - 2 * bMinus + cMinus) / 2) * ‖νt‖ ^ 2 - ⟪rMinus + sMinus, νt⟫ +
      ((aPlus1 / 2) * ‖ν1‖ ^ 2 + ⟪sPlus1, ν1⟫) + (K / 2) * ‖dBar‖ ^ 2)

/-- Strict positivity of the unnormalized `prop:marginal` prefactor `marginalPrefactor`. -/
theorem marginalPrefactor_pos {ι : Type*} [Fintype ι]
    {aPlus aMinus bMinus cMinus ZPlus ZMinus aPlus1 ZPlus1 : ℝ}
    (hZPlus : 0 < ZPlus) (hZMinus : 0 < ZMinus) (hZPlus1 : 0 < ZPlus1)
    (hK : 0 < marginalK cMinus aPlus1) (sPlus rMinus sMinus sPlus1 νt ν1 : EuclideanSpace ℝ ι) :
    0 < marginalPrefactor aPlus aMinus bMinus cMinus ZPlus ZMinus aPlus1 ZPlus1
      sPlus rMinus sMinus sPlus1 νt ν1 := by rw [marginalPrefactor]; positivity

private theorem marginalPrefactor_eq_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (aPlus aMinus bMinus cMinus ZPlus ZMinus aPlus1 ZPlus1 : ℝ)
    (hK : 0 < marginalK cMinus aPlus1) (π_k : ℝ) (sPlus rMinus sMinus sPlus1 νt ν1 m_k x :
    EuclideanSpace ℝ ι) {Sig_k : Matrix ι ι ℝ} (hSig_k : Sig_k.PosDef) :
    let K := marginalK cMinus aPlus1
    let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
    let μ := gmProbeMeanTrue bMinus cMinus sMinus aPlus1 sPlus1 νt ν1 x
    let cConst := -((aMinus - 2 * bMinus + cMinus) / 2) * ‖νt‖ ^ 2 - ⟪rMinus + sMinus, νt⟫ +
      ((aPlus1 / 2) * ‖ν1‖ ^ 2 + ⟪sPlus1, ν1⟫) + (K / 2) * ‖dBar‖ ^ 2
    greenPlusGaussian aPlus sPlus ZPlus νt x *
      ((ZMinus / ZPlus1) * (2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp (-(aMinus / 2 - bMinus ^ 2 / (2 * K)) * ‖x‖ ^ 2 +
          ⟪thetaXMinus rMinus aMinus bMinus νt + bMinus • dBar, x⟫ + cConst) *
        (π_k * multivariateGaussianPDFReal m_k (gmCompPostCovariance Sig_k K) μ)) =
      marginalPrefactor aPlus aMinus bMinus cMinus ZPlus ZMinus aPlus1 ZPlus1
          sPlus rMinus sMinus sPlus1 νt ν1 *
        (π_k * (marginalSk Sig_k K).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ⟪x, (marginalMk aPlus aMinus bMinus K Sig_k).toEuclideanLin x⟫ +
            ⟪marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt m_k Sig_k, x⟫ -
            (1 / 2 : ℝ) * ⟪m_k - dBar, (marginalSk Sig_k K)⁻¹.toEuclideanLin (m_k - dBar)⟫)) := by
  intro K dBar μ cConst
  have hKg : 0 < gmProbePrecision cMinus aPlus1 := by
    rw [gmProbePrecision_apply, ← marginalK_apply]; exact hK
  have hSk : (marginalSk Sig_k K).PosDef := hSig_k.add (Matrix.PosDef.one.smul (inv_pos.mpr hK))
  have hμ : μ = (bMinus / K) • x + dBar := by
    dsimp only [μ, dBar, K]; rw [gmProbeMeanTrue_eq_theta hKg.ne', gmProbePrecision_apply]
    simp only [marginalK_apply, marginalDBar_apply, smul_add, smul_smul, div_eq_inv_mul, mul_one]
  have hgp : greenPlusGaussian aPlus sPlus ZPlus νt x =
      ZPlus * Real.exp (-(aPlus / 2) * ‖x‖ ^ 2 + ⟪thetaPlus sPlus aPlus νt, x⟫ +
        (-(aPlus / 2) * ‖νt‖ ^ 2 - ⟪sPlus, νt⟫)) := by
    rw [greenPlusGaussian_apply, thetaPlus_apply, norm_sub_sq_real]
    simp only [inner_sub_right, inner_add_left, real_inner_smul_left]; rw [real_inner_comm x νt]
    ring_nf
  have h2pi : (2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) = K ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_pos.mpr hK).le, Real.inv_rpow hK.le,
      ← Real.rpow_neg hK.le, mul_right_comm, rpow_card_cancel_aux' (Fintype.card ι), one_mul]
    dsimp only [K]; ring_nf
  have hquad_S : -⟪μ - m_k, (marginalSk Sig_k K)⁻¹.toEuclideanLin (μ - m_k)⟫ / 2 =
      -(1 / 2 : ℝ) * (bMinus / K) ^ 2 * ⟪x, (marginalSk Sig_k K)⁻¹.toEuclideanLin x⟫ +
        (bMinus / K) * ⟪(marginalSk Sig_k K)⁻¹.toEuclideanLin (m_k - dBar), x⟫ -
        (1 / 2 : ℝ) * ⟪m_k - dBar, (marginalSk Sig_k K)⁻¹.toEuclideanLin (m_k - dBar)⟫ := by
    rw [show μ - m_k = (bMinus / K) • x - (m_k - dBar) by rw [hμ]; abel]
    have hsym : ⟪m_k - dBar, (marginalSk Sig_k K)⁻¹.toEuclideanLin x⟫ =
        ⟪(marginalSk Sig_k K)⁻¹.toEuclideanLin (m_k - dBar), x⟫ := by
      rw [inner_toEuclideanLin_symm hSk.inv.isHermitian.isSymm, real_inner_comm]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsym, real_inner_comm x ((marginalSk Sig_k K)⁻¹.toEuclideanLin _)]; ring
  let e1 := -(aPlus / 2) * ‖x‖ ^ 2 + ⟪thetaPlus sPlus aPlus νt, x⟫ +
    (-(aPlus / 2) * ‖νt‖ ^ 2 - ⟪sPlus, νt⟫)
  let e2 := -(aMinus / 2 - bMinus ^ 2 / (2 * K)) * ‖x‖ ^ 2 +
    ⟪thetaXMinus rMinus aMinus bMinus νt + bMinus • dBar, x⟫ + cConst
  let e3 := -⟪μ - m_k, (marginalSk Sig_k K)⁻¹.toEuclideanLin (μ - m_k)⟫ / 2
  have hexp_eq : e1 + e2 + e3 = (-(aPlus / 2) * ‖νt‖ ^ 2 - ⟪sPlus, νt⟫ -
      ((aMinus - 2 * bMinus + cMinus) / 2) * ‖νt‖ ^ 2 - ⟪rMinus + sMinus, νt⟫ +
      ((aPlus1 / 2) * ‖ν1‖ ^ 2 + ⟪sPlus1, ν1⟫) + (K / 2) * ‖dBar‖ ^ 2) +
      (-(1 / 2 : ℝ) * ⟪x, (marginalMk aPlus aMinus bMinus K Sig_k).toEuclideanLin x⟫ +
        ⟪marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt m_k Sig_k, x⟫ -
        (1 / 2 : ℝ) * ⟪m_k - dBar, (marginalSk Sig_k K)⁻¹.toEuclideanLin (m_k - dBar)⟫) := by
    dsimp only [e1, e2, e3, cConst]; rw [hquad_S, marginalMk_apply, marginalHk_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_one_aux', inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  rw [hgp, multivariateGaussianPDFReal_def,
    show gmCompPostCovariance Sig_k K = marginalSk Sig_k K by
      rw [gmCompPostCovariance_apply, marginalSk_apply],
    marginalPrefactor]
  change ZPlus * Real.exp e1 * ((ZMinus / ZPlus1) * (2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2) *
      Real.exp e2 * (π_k * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (marginalSk Sig_k K).det ^ (-(1 : ℝ) / 2) * Real.exp e3))) = _
  calc _ = ZPlus * (ZMinus / ZPlus1) * ((2 * Real.pi / K) ^ ((Fintype.card ι : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (π_k * (marginalSk Sig_k K).det ^ (-(1 : ℝ) / 2)) *
          (Real.exp e1 * Real.exp e2 * Real.exp e3) := by ring
    _ = _ := by rw [h2pi, ← Real.exp_add, ← Real.exp_add, hexp_eq, Real.exp_add]; ring

/-- **Repaired Proposition `prop:marginal` (unnormalized density)** (`SI:eq:p-star-gm`). -/
theorem prop_marginal_unnormalized {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (hSig : ∀ k, (Sig k).PosDef) (aPlus : ℝ) (sPlus : EuclideanSpace ℝ ι) (ZPlus : ℝ)
    (aMinus bMinus cMinus : ℝ) (rMinus sMinus : EuclideanSpace ℝ ι) (ZMinus aPlus1 : ℝ)
    (sPlus1 : EuclideanSpace ℝ ι) (ZPlus1 : ℝ) (hZPlus : 0 < ZPlus) (hZMinus : 0 < ZMinus)
    (hZPlus1 : 0 < ZPlus1) (hK : 0 < marginalK cMinus aPlus1) (νt ν1 : EuclideanSpace ℝ ι) :
    let K := marginalK cMinus aPlus1
    let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
    ∃ C : ℝ, 0 < C ∧ ∀ x,
      greenPlusGaussian aPlus sPlus ZPlus νt x *
          sotPsi (multivariateGaussianMixturePDFReal π m Sig)
            (greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus νt)
            (greenPlusGaussian aPlus1 sPlus1 ZPlus1 ν1) x =
        C * ∑ k, (π.weights k : ℝ) * (marginalSk (Sig k) K).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) *
              ⟪x, (marginalMk aPlus aMinus bMinus K (Sig k)).toEuclideanLin x⟫ +
            ⟪marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt (m k) (Sig k), x⟫ -
            (1 / 2 : ℝ) *
              ⟪m k - dBar, (marginalSk (Sig k) K)⁻¹.toEuclideanLin (m k - dBar)⟫) := by
  intro K dBar
  have hKg : 0 < gmProbePrecision cMinus aPlus1 := by
    rw [gmProbePrecision_apply, ← marginalK_apply]; exact hK
  refine ⟨marginalPrefactor aPlus aMinus bMinus cMinus ZPlus ZMinus aPlus1 ZPlus1
      sPlus rMinus sMinus sPlus1 νt ν1,
    marginalPrefactor_pos hZPlus hZMinus hZPlus1 hK sPlus rMinus sMinus sPlus1 νt ν1, fun x ↦ ?_⟩
  rw [sotPsi_gaussianMixture_eq π m Sig hSig aMinus bMinus cMinus rMinus sMinus ZMinus
    aPlus1 sPlus1 ZPlus1 hKg νt ν1 x]
  simp only [gmProbePrecision_apply, ← marginalK_apply]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ marginalPrefactor_eq_aux aPlus aMinus bMinus cMinus ZPlus
    ZMinus aPlus1 ZPlus1 hK (π.weights k : ℝ) sPlus rMinus sMinus sPlus1 νt ν1 (m k) x (hSig k)

/-- Unnormalized component weight appearing in the normalized `prop:marginal` mixture. -/
noncomputable def marginalCompWeight {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (aPlus aMinus bMinus K : ℝ) (sPlus rMinus dBar νt : EuclideanSpace ℝ ι) (k : κ) : ℝ :=
  let M_k := marginalMk aPlus aMinus bMinus K (Sig k)
  let h_k := marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt (m k) (Sig k)
  let S_k := marginalSk (Sig k) K
  (π.weights k : ℝ) * S_k.det ^ (-(1 : ℝ) / 2) * M_k.det ^ (-(1 : ℝ) / 2) *
    Real.exp ((1 / 2 : ℝ) * ⟪h_k, M_k⁻¹.toEuclideanLin h_k⟫ -
      (1 / 2 : ℝ) * ⟪m k - dBar, S_k⁻¹.toEuclideanLin (m k - dBar)⟫)

theorem marginalCompWeight_apply {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (aPlus aMinus bMinus K : ℝ) (sPlus rMinus dBar νt : EuclideanSpace ℝ ι) (k : κ) :
    marginalCompWeight π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt k =
      (π.weights k : ℝ) * (marginalSk (Sig k) K).det ^ (-(1 : ℝ) / 2) *
        (marginalMk aPlus aMinus bMinus K (Sig k)).det ^ (-(1 : ℝ) / 2) *
        Real.exp ((1 / 2 : ℝ) *
            ⟪marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt (m k) (Sig k),
              (marginalMk aPlus aMinus bMinus K (Sig k))⁻¹.toEuclideanLin
                (marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt (m k) (Sig k))⟫ -
          (1 / 2 : ℝ) * ⟪m k - dBar, (marginalSk (Sig k) K)⁻¹.toEuclideanLin (m k - dBar)⟫) := by
  rfl

private theorem marginalCompWeight_nonneg {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (aPlus aMinus bMinus K : ℝ) (sPlus rMinus dBar νt : EuclideanSpace ℝ ι) (k : κ) :
    0 ≤ marginalCompWeight π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt k := by
  rw [marginalCompWeight]
  exact mul_nonneg (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (rpow_neg_half_nonneg_aux' _))
    (rpow_neg_half_nonneg_aux' _)) (Real.exp_pos _).le

/-- Strict positivity of the sum of `marginalCompWeight` across components. -/
theorem marginalCompWeight_sum_pos {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (hSig : ∀ k, (Sig k).PosDef) (aPlus aMinus bMinus K : ℝ) (hK : 0 < K)
    (hM : ∀ k, (marginalMk aPlus aMinus bMinus K (Sig k)).PosDef)
    (sPlus rMinus dBar νt : EuclideanSpace ℝ ι) :
    0 < ∑ k, marginalCompWeight π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt k :=
  (simplex_weighted_sum_pos_aux' π _
    (fun _ ↦ mul_nonneg (mul_nonneg (rpow_neg_half_nonneg_aux' _) (rpow_neg_half_nonneg_aux' _))
      (Real.exp_pos _).le)
    (fun k _ ↦ mul_pos (mul_pos (Real.rpow_pos_of_pos
        ((hSig k).add (Matrix.PosDef.one.smul (inv_pos.mpr hK))).det_pos _)
      (Real.rpow_pos_of_pos (hM k).det_pos _)) (Real.exp_pos _))).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ by rw [marginalCompWeight, ← marginalSk_apply]; ring)

/-- Normalized simplex weights $\tilde\pi$ for the closed-form Gaussian mixture in
`prop:marginal`. -/
noncomputable def marginalNormSimplex {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (hSig : ∀ k, (Sig k).PosDef) (aPlus aMinus bMinus K : ℝ) (hK : 0 < K)
    (hM : ∀ k, (marginalMk aPlus aMinus bMinus K (Sig k)).PosDef)
    (sPlus rMinus dBar νt : EuclideanSpace ℝ ι) : StdSimplex ℝ≥0 κ where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦
    (⟨marginalCompWeight π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt k /
        ∑ ℓ, marginalCompWeight π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt ℓ,
      div_nonneg (marginalCompWeight_nonneg π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt k)
        (marginalCompWeight_sum_pos π m Sig hSig aPlus aMinus bMinus K hK hM sPlus rMinus
          dBar νt).le⟩ : ℝ≥0)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective; rw [NNReal.coe_sum, NNReal.coe_one]
    change (∑ k, _ / ∑ ℓ, _) = 1; rw [← Finset.sum_div]
    exact div_self (marginalCompWeight_sum_pos π m Sig hSig aPlus aMinus bMinus K hK hM
      sPlus rMinus dBar νt).ne'

@[simp] theorem marginalNormSimplex_weights {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (hSig : ∀ k, (Sig k).PosDef) (aPlus aMinus bMinus K : ℝ) (hK : 0 < K)
    (hM : ∀ k, (marginalMk aPlus aMinus bMinus K (Sig k)).PosDef)
    (sPlus rMinus dBar νt : EuclideanSpace ℝ ι) (k : κ) :
    ((marginalNormSimplex π m Sig hSig aPlus aMinus bMinus K hK hM sPlus rMinus dBar νt).weights k :
        ℝ) =
      marginalCompWeight π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt k /
        ∑ ℓ, marginalCompWeight π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt ℓ := by rfl

private theorem marginal_term_complete_square_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (S : Matrix ι ι ℝ) (h m_k dBar x : EuclideanSpace ℝ ι)
    (π_k : ℝ) :
    π_k * S.det ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫ + ⟪h, x⟫ -
        (1 / 2 : ℝ) * ⟪m_k - dBar, S⁻¹.toEuclideanLin (m_k - dBar)⟫) =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
        (π_k * S.det ^ (-(1 : ℝ) / 2) * M.det ^ (-(1 : ℝ) / 2) *
          Real.exp ((1 / 2 : ℝ) * ⟪h, M⁻¹.toEuclideanLin h⟫ -
            (1 / 2 : ℝ) * ⟪m_k - dBar, S⁻¹.toEuclideanLin (m_k - dBar)⟫)) *
        multivariateGaussianPDFReal (M⁻¹.toEuclideanLin h) M⁻¹ x := by
  have hq : -(1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫ + ⟪h, x⟫ =
      (1 / 2 : ℝ) * ⟪h, M⁻¹.toEuclideanLin h⟫ +
        -⟪x - M⁻¹.toEuclideanLin h, (M⁻¹)⁻¹.toEuclideanLin (x - M⁻¹.toEuclideanLin h)⟫ / 2 := by
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')]
    have hMM : M.toEuclideanLin (M⁻¹.toEuclideanLin h) = h := by
      rw [← toEuclideanLin_mul_aux',
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), toEuclideanLin_one_aux']
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [inner_toEuclideanLin_symm hM.isHermitian.isSymm (M⁻¹.toEuclideanLin h) x, hMM,
      real_inner_comm x h, real_inner_comm (M⁻¹.toEuclideanLin h) h]; ring
  let a := (1 / 2 : ℝ) * ⟪h, M⁻¹.toEuclideanLin h⟫ -
    (1 / 2 : ℝ) * ⟪m_k - dBar, S⁻¹.toEuclideanLin (m_k - dBar)⟫
  let b := -⟪x - M⁻¹.toEuclideanLin h, (M⁻¹)⁻¹.toEuclideanLin (x - M⁻¹.toEuclideanLin h)⟫ / 2
  have hexp : Real.exp (-(1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫ + ⟪h, x⟫ -
      (1 / 2 : ℝ) * ⟪m_k - dBar, S⁻¹.toEuclideanLin (m_k - dBar)⟫) = Real.exp a * Real.exp b := by
    rw [← Real.exp_add]; congr 1; dsimp only [a, b]; rw [hq]; ring
  have hMc : M.det ^ (-(1 : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hM.det_pos, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
  rw [multivariateGaussianPDFReal_def, inv_det_rpow_neg_half_aux' hM, hexp]
  change π_k * S.det ^ (-(1 : ℝ) / 2) * (Real.exp a * Real.exp b) = _
  calc π_k * S.det ^ (-(1 : ℝ) / 2) * (Real.exp a * Real.exp b)
      = ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (M.det ^ (-(1 : ℝ) / 2) * M.det ^ ((1 : ℝ) / 2)) *
          (π_k * S.det ^ (-(1 : ℝ) / 2)) * (Real.exp a * Real.exp b) := by
        rw [rpow_card_cancel_aux' (Fintype.card ι), hMc, one_mul, one_mul]
    _ = _ := by ring

/-- **Repaired Proposition `prop:marginal` (normalized Gaussian mixture)** (`SI:eq:p-star-gm`). -/
theorem prop_marginal_normalized_mixture {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (hSig : ∀ k, (Sig k).PosDef) (aPlus : ℝ) (sPlus : EuclideanSpace ℝ ι) (ZPlus : ℝ)
    (aMinus bMinus cMinus : ℝ) (rMinus sMinus : EuclideanSpace ℝ ι) (ZMinus aPlus1 : ℝ)
    (sPlus1 : EuclideanSpace ℝ ι) (ZPlus1 : ℝ) (hZPlus : 0 < ZPlus) (hZMinus : 0 < ZMinus)
    (hZPlus1 : 0 < ZPlus1) (hK : 0 < marginalK cMinus aPlus1)
    (hM : ∀ k, (marginalMk aPlus aMinus bMinus (marginalK cMinus aPlus1) (Sig k)).PosDef)
    (νt ν1 : EuclideanSpace ℝ ι) :
    let K := marginalK cMinus aPlus1
    let dBar := marginalDBar bMinus cMinus sMinus aPlus1 sPlus1 νt ν1
    let πTilde := marginalNormSimplex π m Sig hSig aPlus aMinus bMinus K hK hM sPlus rMinus dBar νt
    let pUnnorm := fun x ↦ greenPlusGaussian aPlus sPlus ZPlus νt x *
      sotPsi (multivariateGaussianMixturePDFReal π m Sig)
        (greenMinusGaussian aMinus bMinus cMinus rMinus sMinus ZMinus νt)
        (greenPlusGaussian aPlus1 sPlus1 ZPlus1 ν1) x
    0 < ∫ y, pUnnorm y ∧ ∀ x,
      pUnnorm x / ∫ y, pUnnorm y =
        multivariateGaussianMixturePDFReal πTilde
          (fun k ↦ (marginalMk aPlus aMinus bMinus K (Sig k))⁻¹.toEuclideanLin
            (marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt (m k) (Sig k)))
          (fun k ↦ (marginalMk aPlus aMinus bMinus K (Sig k))⁻¹) x := by
  intro K dBar πTilde pUnnorm
  rcases prop_marginal_unnormalized π m Sig hSig aPlus sPlus ZPlus aMinus bMinus cMinus rMinus
    sMinus ZMinus aPlus1 sPlus1 ZPlus1 hZPlus hZMinus hZPlus1 hK νt ν1 with ⟨C, hC_pos, hC_eq⟩
  let Wsum : ℝ := ∑ ℓ, marginalCompWeight π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt ℓ
  have hW_pos : 0 < Wsum :=
    marginalCompWeight_sum_pos π m Sig hSig aPlus aMinus bMinus K hK hM sPlus rMinus dBar νt
  let Ztot : ℝ := C * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Wsum
  have hZtot_pos : 0 < Ztot := by positivity
  have hp_eq : ∀ x, pUnnorm x = Ztot * multivariateGaussianMixturePDFReal πTilde
      (fun k ↦ (marginalMk aPlus aMinus bMinus K (Sig k))⁻¹.toEuclideanLin
        (marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt (m k) (Sig k)))
      (fun k ↦ (marginalMk aPlus aMinus bMinus K (Sig k))⁻¹) x := fun x ↦ by
    dsimp only [pUnnorm]
    rw [hC_eq x, multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ (hM k).inv)]
    have hsum : ∑ k, (π.weights k : ℝ) * (marginalSk (Sig k) K).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) *
            ⟪x, (marginalMk aPlus aMinus bMinus K (Sig k)).toEuclideanLin x⟫ +
          ⟪marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt (m k) (Sig k), x⟫ -
          (1 / 2 : ℝ) * ⟪m k - dBar, (marginalSk (Sig k) K)⁻¹.toEuclideanLin (m k - dBar)⟫) =
        (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * Wsum *
          ∑ k, (πTilde.weights k : ℝ) * multivariateGaussianPDFReal
            ((marginalMk aPlus aMinus bMinus K (Sig k))⁻¹.toEuclideanLin
              (marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt (m k) (Sig k)))
            (marginalMk aPlus aMinus bMinus K (Sig k))⁻¹ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [marginal_term_complete_square_aux (hM k) (marginalSk (Sig k) K)
        (marginalHk aPlus aMinus bMinus K sPlus rMinus dBar νt (m k) (Sig k)) (m k) dBar x]
      change (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
          marginalCompWeight π m Sig aPlus aMinus bMinus K sPlus rMinus dBar νt k * _ = _
      rw [marginalNormSimplex_weights π m Sig hSig aPlus aMinus bMinus K hK hM
        sPlus rMinus dBar νt k]
      have hWne := hW_pos.ne'; dsimp only [Wsum, K, dBar] at hWne ⊢; field_simp
    dsimp only [K, dBar] at hsum ⊢; rw [hsum]; dsimp only [Ztot]; ring
  have hint : ∫ y, pUnnorm y = Ztot := by
    rw [funext hp_eq, integral_const_mul,
      integral_mixturePDFReal_aux' πTilde _ (fun k ↦ (hM k).inv), mul_one]
  exact ⟨by rw [hint]; exact hZtot_pos, fun x ↦ by
    rw [hp_eq x, hint, mul_div_cancel_left₀ _ hZtot_pos.ne']⟩

private theorem tendsto_finset_prod_aux {ι α β : Type*} [CommMonoid β] [TopologicalSpace β]
    [ContinuousMul β] {l : Filter α} (s : Finset ι) (f : ι → α → β) (g : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun t ↦ ∏ i ∈ s, f i t) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_matrix_det_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} {l : Filter α} {M : α → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    (hM : Tendsto M l (𝓝 M₀)) :
    Tendsto (fun t ↦ (M t).det) l (𝓝 M₀.det) := by
  simp_rw [Matrix.det_apply]
  refine tendsto_finsetSum Finset.univ fun σ _ ↦ Tendsto.zsmul
    (tendsto_finset_prod_aux Finset.univ (fun i t ↦ M t (σ i) i) (fun i ↦ M₀ (σ i) i)
      fun i _ ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM (σ i)) i) (Equiv.Perm.sign σ)

private theorem tendsto_toEuclideanLin_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} {l : Filter α} {M : α → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    {v : α → EuclideanSpace ℝ ι} {v₀ : EuclideanSpace ℝ ι}
    (hM : Tendsto M l (𝓝 M₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun t ↦ (M t).toEuclideanLin (v t)) l (𝓝 (M₀.toEuclideanLin v₀)) := by
  have hcoord : Tendsto (fun t (i : ι) ↦ ∑ j : ι, M t i j * v t j) l
      (𝓝 fun i : ι ↦ ∑ j : ι, M₀ i j * v₀ j) := by
    rw [tendsto_pi_nhds]; intro i
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) j).mul
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).continuousAt.tendsto.comp hv))
  have hcont : Continuous (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous
  refine (hcont.continuousAt.tendsto.comp hcoord).congr' (.of_forall fun t ↦ ?_)
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem tendsto_matrix_inv_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} {l : Filter α} {M : α → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hdet : M₀.det ≠ 0) :
    Tendsto (fun t ↦ (M t)⁻¹) l (𝓝 M₀⁻¹) := by
  have hadj : Tendsto (fun t ↦ (M t).adjugate) l (𝓝 M₀.adjugate) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa only [Matrix.adjugate_apply] using tendsto_matrix_det_aux <|
        tendsto_pi_nhds.mpr fun r ↦ by
          by_cases hr : r = j
          · subst hr; simp only [Matrix.updateRow_self, tendsto_const_nhds]
          · simp only [Matrix.updateRow_ne hr]; exact tendsto_pi_nhds.mp hM r
  rw [Matrix.inv_def M₀, Ring.inverse_eq_inv']
  exact (((tendsto_matrix_det_aux hM).inv₀ hdet).smul hadj).congr fun t ↦
    (Matrix.inv_def (M t)).symm ▸ by rw [Ring.inverse_eq_inv']

private theorem isSymm_marginalMk_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (aPlus aMinus bMinus K : ℝ) (hK : 0 < K) {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) :
    (marginalMk aPlus aMinus bMinus K Sig).IsSymm := by
  have hSk_inv : (marginalSk Sig K)⁻¹.IsSymm :=
    (hSig.add (Matrix.PosDef.one.smul (inv_pos.mpr hK))).inv.isHermitian.isSymm
  rw [marginalMk_apply]
  exact Matrix.IsSymm.add (Matrix.isSymm_one.smul _) (hSk_inv.smul _)

private theorem eventually_posDef_of_tendsto_isSymm_aux {ι : Type*} [Finite ι]
    {α : Type*} {l : Filter α} {M : α → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hM_symm : ∀ᶠ t in l, (M t).IsSymm) (hM₀ : M₀.PosDef) :
    ∀ᶠ t in l, (M t).PosDef := by
  have := Fintype.ofFinite ι; classical
  have hmem : M₀ ∈ {A : Matrix ι ι ℝ | ∀ x : ι → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ A *ᵥ x)} :=
    fun x hx ↦ by simpa using hM₀.re_dotProduct_pos hx
  filter_upwards [hM.eventually (TauCeti.isOpen_setOfPred_re_dotProduct_pos.mem_nhds hmem),
    hM_symm] with t ht hsymm
  exact Matrix.PosDef.of_dotProduct_mulVec_pos (by simpa [Matrix.IsHermitian] using hsymm.eq)
    fun x hx ↦ by simpa using ht x hx

private theorem tendsto_multivariateGaussianPDFReal_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} {l : Filter α} {m : α → EuclideanSpace ℝ ι} {m₀ : EuclideanSpace ℝ ι}
    {S : α → Matrix ι ι ℝ} {S₀ : Matrix ι ι ℝ}
    (hm : Tendsto m l (𝓝 m₀)) (hS : Tendsto S l (𝓝 S₀)) (hS₀ : S₀.PosDef)
    (x : EuclideanSpace ℝ ι) :
    Tendsto (fun t ↦ multivariateGaussianPDFReal (m t) (S t) x) l
      (𝓝 (multivariateGaussianPDFReal m₀ S₀ x)) := by
  simp_rw [multivariateGaussianPDFReal_def]
  have hrpow := (tendsto_matrix_det_aux hS).rpow_const (p := -(1 : ℝ) / 2) (Or.inl hS₀.det_pos.ne')
  have hsub := (tendsto_const_nhds (x := x)).sub hm
  have hlin := tendsto_toEuclideanLin_aux (tendsto_matrix_inv_aux hS hS₀.det_pos.ne') hsub
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp ((hsub.inner hlin).neg.div_const 2)
  exact (tendsto_const_nhds.mul hrpow).mul hexp

/-- **Terminal convergence of `prop:marginal` (`SI:eq:p-star-gm`, `SI:theory:sot`)**: along the
terminal PWC interval $[t_1, 1)$ with $\beta > 0$, $t_1 < 1$, and $\varphi_1 > 0$, as $t \to 1^-$
all terminal PWC parameters, precision $K_t \to +\infty$, mean shift $\bar d_t \to 0$, component
precisions $M_k(t) \to \Sigma_k^{-1}$ (hence $M_k(t) \succ 0$ eventually on $\mathcal{N}_<(1)$ by
openness of positive definiteness on symmetric matrices), linear parameters $h_k(t) \to
\Sigma_k^{-1} m_k$, and unnormalized mixture weights converge to their target limits, and the
normalized optimal marginal density $p_t^*(x)$ converges pointwise to $p^{(\mathrm{tar})}(x)$. -/
theorem prop_marginal_tendsto_target {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {β t₁ φ₁ : ℝ} (hβ : 0 < β) (ht₁ : t₁ < 1) (hφ₁ : 0 < φ₁)
    (π : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (Sig : κ → Matrix ι ι ℝ)
    (hSig : ∀ k, (Sig k).PosDef) (ν₁ ν θP₁ : EuclideanSpace ℝ ι) :
    let aP : ℝ → ℝ := pwcAPlus β t₁ φ₁
    let aPlus1 : ℝ := pwcAPlus β t₁ φ₁ 1
    let θP : ℝ → EuclideanSpace ℝ ι := pwcThetaPlus β t₁ φ₁ θP₁ ν₁
    let θPlus1 : EuclideanSpace ℝ ι := pwcThetaPlus β t₁ φ₁ θP₁ ν₁ 1
    let aM : ℝ → ℝ := pwcAMinusTerminal β
    let bM : ℝ → ℝ := pwcBMinusTerminal β
    let cM : ℝ → ℝ := pwcCMinusTerminal β
    let K : ℝ → ℝ := fun t ↦ marginalK (cM t) aPlus1
    let sP : ℝ → EuclideanSpace ℝ ι := fun t ↦ θP t - aP t • ν
    let sPlus1 : EuclideanSpace ℝ ι := θPlus1 - aPlus1 • ν₁
    let dBar : ℝ → EuclideanSpace ℝ ι :=
      fun t ↦ marginalDBar (bM t) (cM t) 0 aPlus1 sPlus1 ν ν₁
    let Mk : ℝ → κ → Matrix ι ι ℝ :=
      fun t k ↦ marginalMk (aP t) (aM t) (bM t) (K t) (Sig k)
    let hk : ℝ → κ → EuclideanSpace ℝ ι :=
      fun t k ↦ marginalHk (aP t) (aM t) (bM t) (K t) (sP t) 0 (dBar t) ν (m k) (Sig k)
    let w : ℝ → κ → ℝ :=
      fun t k ↦ marginalCompWeight π m Sig (aP t) (aM t) (bM t) (K t) (sP t) 0 (dBar t) ν k
    let pUnnorm : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦
      greenPlusGaussian (aP t) (sP t) 1 ν x *
        sotPsi (multivariateGaussianMixturePDFReal π m Sig)
          (greenMinusGaussian (aM t) (bM t) (cM t) 0 0 1 ν)
          (greenPlusGaussian aPlus1 sPlus1 1 ν₁) x
    Tendsto aP (𝓝[<] 1) (𝓝 aPlus1) ∧
      Tendsto θP (𝓝[<] 1) (𝓝 θPlus1) ∧
      Tendsto (fun t ↦ aM t - bM t) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun t ↦ cM t - bM t) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto K (𝓝[<] 1) atTop ∧
      Tendsto (fun t ↦ bM t / K t) (𝓝[<] 1) (𝓝 1) ∧
      Tendsto dBar (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun t ↦ aP t + aM t - bM t ^ 2 / K t) (𝓝[<] 1) (𝓝 0) ∧
      (∀ k, Tendsto (fun t ↦ Mk t k) (𝓝[<] 1) (𝓝 (Sig k)⁻¹)) ∧
      (∀ k, ∀ᶠ t in 𝓝[<] 1, (Mk t k).PosDef) ∧
      (∀ k, Tendsto (fun t ↦ hk t k) (𝓝[<] 1) (𝓝 ((Sig k)⁻¹.toEuclideanLin (m k)))) ∧
      (∀ k, Tendsto (fun t ↦ w t k) (𝓝[<] 1) (𝓝 (π.weights k : ℝ))) ∧
      ∀ x, Tendsto (fun t ↦ pUnnorm t x / ∫ y, pUnnorm t y) (𝓝[<] 1)
        (𝓝 (multivariateGaussianMixturePDFReal π m Sig x)) := by
  intro aP aPlus1 θP θPlus1 aM bM cM K sP sPlus1 dBar Mk hk w pUnnorm
  have hω : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have harg1 : 0 < Real.sqrt β * (1 - t₁) + φ₁ := by nlinarith
  have hsh1 : Real.sinh (Real.sqrt β * (1 - t₁) + φ₁) ≠ 0 := Real.sinh_ne_zero.mpr harg1.ne'
  have haP : Tendsto aP (𝓝[<] 1) (𝓝 aPlus1) := by
    have hcont : ContinuousAt (fun t ↦ pwcAPlus β t₁ φ₁ t) 1 := by
      simp_rw [pwcAPlus_apply]; fun_prop (disch := exact hsh1)
    exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1) (a := 1))
  have hθP : Tendsto θP (𝓝[<] 1) (𝓝 θPlus1) := by
    have hcont : ContinuousAt (fun t ↦ pwcThetaPlus β t₁ φ₁ θP₁ ν₁ t) 1 := by
      simp_rw [pwcThetaPlus_apply]; fun_prop (disch := exact hsh1)
    exact hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1) (a := 1))
  have haMbM : Tendsto (fun t ↦ aM t - bM t) (𝓝[<] 1) (𝓝 0) :=
    tendsto_lambdaXMinusTerminal_one β
  have hcMbM : Tendsto (fun t ↦ cM t - bM t) (𝓝[<] 1) (𝓝 0) :=
    tendsto_lambdaYMinusTerminal_one β
  have haM_top : Tendsto aM (𝓝[<] 1) atTop := by
    let v : ℝ → ℝ := fun t ↦ Real.sqrt β * (1 - t)
    have hv_gt : Tendsto v (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio 1) (a := 1))).trans_eq
          (congrArg 𝓝 (by simp)))
        (eventually_nhdsWithin_of_forall fun t (ht : t < 1) ↦ mul_pos hω (sub_pos.mpr ht))
    have hsinh_gt : Tendsto Real.sinh (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Real.continuous_sinh.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))).trans_eq
          (congrArg 𝓝 Real.sinh_zero))
        (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ Real.sinh_pos_iff.mpr hy)
    have hnum : Tendsto (fun t ↦ Real.sqrt β * Real.cosh (v t)) (𝓝[<] 1) (𝓝 (Real.sqrt β)) :=
      (((continuous_const.mul (Real.continuous_cosh.comp
        (continuous_const.mul (continuous_const.sub
          continuous_id)))).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1) (a := 1))).trans_eq
        (congrArg 𝓝 (by simp)))
    refine (hnum.pos_mul_atTop hω (tendsto_inv_nhdsGT_zero.comp
      (hsinh_gt.comp hv_gt))).congr fun t ↦ ?_
    dsimp only [aM, v, Function.comp_apply]; rw [pwcAMinusTerminal_apply, div_eq_mul_inv]
  have hK_top : Tendsto K (𝓝[<] 1) atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      (Filter.tendsto_atTop.mp haM_top (b + aPlus1)).mono fun t ht ↦ by
        dsimp only [K, cM, aM]
        rw [marginalK_apply, pwcCMinusTerminal_eq_pwcAMinusTerminal]; linarith
  have hK_inv : Tendsto (fun t ↦ (K t)⁻¹) (𝓝[<] 1) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hK_top
  have hK_pos : ∀ᶠ t in 𝓝[<] 1, 0 < K t := hK_top.eventually_gt_atTop 0
  have hbMK : Tendsto (fun t ↦ bM t / K t) (𝓝[<] 1) (𝓝 1) := by
    have hlim : Tendsto (fun t ↦ 1 - ((aM t - bM t) - aPlus1) * (K t)⁻¹) (𝓝[<] 1) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ((haMbM.sub_const aPlus1).mul hK_inv)
    refine hlim.congr' (hK_pos.mono fun t ht ↦ ?_)
    dsimp only
    have hKa : K t = aM t - aPlus1 := by
      dsimp only [K, cM, aM]; rw [marginalK_apply, pwcCMinusTerminal_eq_pwcAMinusTerminal]
    have h1 : (1 : ℝ) = (aM t - aPlus1) * (aM t - aPlus1)⁻¹ :=
      (mul_inv_cancel₀ (hKa ▸ ht.ne')).symm
    rw [div_eq_mul_inv, hKa]
    conv_lhs => rw [h1, ← sub_mul]
    congr 1; ring
  have hdBar : Tendsto dBar (𝓝[<] 1) (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ (K t)⁻¹ • ((cM t - bM t) • ν - θPlus1)) (𝓝[<] 1) (𝓝 0) := by
      simpa using hK_inv.smul ((hcMbM.smul_const ν).sub_const θPlus1)
    refine hlim.congr fun t ↦ ?_
    dsimp only [dBar, sPlus1]
    rw [marginalDBar_apply, thetaYMinus_apply, thetaPlus_apply, zero_add, sub_add_cancel, one_div]
  have hquad : Tendsto (fun t ↦ aP t + aM t - bM t ^ 2 / K t) (𝓝[<] 1) (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ (aP t - aPlus1) + (β - aPlus1 ^ 2) * (K t)⁻¹) (𝓝[<] 1)
        (𝓝 0) := by
      simpa using (haP.sub_const aPlus1).add (tendsto_const_nhds.mul hK_inv)
    refine hlim.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_forall fun _ (ht : _ < 1) ↦ ht, hK_pos] with t ht hKt
    have hsq : aM t ^ 2 - β = bM t ^ 2 := pwcAMinusTerminal_sq_sub_beta hβ ht
    have hKa : K t = aM t - aPlus1 := by
      dsimp only [K, cM, aM]; rw [marginalK_apply, pwcCMinusTerminal_eq_pwcAMinusTerminal]
    have hne : aM t - aPlus1 ≠ 0 := hKa ▸ hKt.ne'
    rw [div_eq_mul_inv, hKa, ← hsq]
    calc (aP t - aPlus1) + (β - aPlus1 ^ 2) * (aM t - aPlus1)⁻¹
        = ((aP t - aPlus1) * (aM t - aPlus1) + (β - aPlus1 ^ 2)) * (aM t - aPlus1)⁻¹ := by
          rw [add_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ = ((aP t + aM t) * (aM t - aPlus1) - (aM t ^ 2 - β)) * (aM t - aPlus1)⁻¹ := by
          congr 1; ring
      _ = aP t + aM t - (aM t ^ 2 - β) * (aM t - aPlus1)⁻¹ := by
          rw [sub_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hSk : ∀ k, Tendsto (fun t ↦ marginalSk (Sig k) (K t)) (𝓝[<] 1) (𝓝 (Sig k)) := fun k ↦ by
    have hlim : Tendsto (fun t ↦ Sig k + (K t)⁻¹ • (1 : Matrix ι ι ℝ)) (𝓝[<] 1) (𝓝 (Sig k)) := by
      simpa using (tendsto_const_nhds (x := Sig k)).add (hK_inv.smul tendsto_const_nhds)
    exact hlim.congr fun t ↦ (marginalSk_apply (Sig k) (K t)).symm
  have hSk_inv : ∀ k, Tendsto (fun t ↦ (marginalSk (Sig k) (K t))⁻¹) (𝓝[<] 1) (𝓝 (Sig k)⁻¹) :=
    fun k ↦ tendsto_matrix_inv_aux (hSk k) (hSig k).det_pos.ne'
  have hMk : ∀ k, Tendsto (fun t ↦ Mk t k) (𝓝[<] 1) (𝓝 (Sig k)⁻¹) := fun k ↦ by
    have hlim : Tendsto (fun t ↦ (aP t + aM t - bM t ^ 2 / K t) • (1 : Matrix ι ι ℝ) +
        (bM t / K t) ^ 2 • (marginalSk (Sig k) (K t))⁻¹) (𝓝[<] 1) (𝓝 (Sig k)⁻¹) := by
      simpa using (hquad.smul tendsto_const_nhds).add ((hbMK.pow 2).smul (hSk_inv k))
    exact hlim.congr fun t ↦ (marginalMk_apply (aP t) (aM t) (bM t) (K t) (Sig k)).symm
  have hMk_pos : ∀ k, ∀ᶠ t in 𝓝[<] 1, (Mk t k).PosDef := fun k ↦
    eventually_posDef_of_tendsto_isSymm_aux (hMk k)
      (hK_pos.mono fun t ht ↦ isSymm_marginalMk_aux (aP t) (aM t) (bM t) (K t) ht (hSig k))
      (hSig k).inv
  have hhk : ∀ k, Tendsto (fun t ↦ hk t k) (𝓝[<] 1) (𝓝 ((Sig k)⁻¹.toEuclideanLin (m k))) :=
    fun k ↦ by
      have hbMdBar : Tendsto (fun t ↦ bM t • dBar t) (𝓝[<] 1) (𝓝 (-θPlus1)) := by
        have hlim : Tendsto (fun t ↦ (bM t / K t) • ((cM t - bM t) • ν - θPlus1)) (𝓝[<] 1)
            (𝓝 (-θPlus1)) := by
          simpa using hbMK.smul ((hcMbM.smul_const ν).sub_const θPlus1)
        refine hlim.congr' (hK_pos.mono fun t _ ↦ ?_)
        dsimp only [dBar, sPlus1]
        rw [marginalDBar_apply, thetaYMinus_apply, thetaPlus_apply, zero_add, sub_add_cancel,
          smul_smul, mul_one_div]
      have hterm4 : Tendsto (fun t ↦
          (bM t / K t) • (marginalSk (Sig k) (K t))⁻¹.toEuclideanLin (m k - dBar t))
          (𝓝[<] 1) (𝓝 ((Sig k)⁻¹.toEuclideanLin (m k))) := by
        simpa using hbMK.smul
          (tendsto_toEuclideanLin_aux (hSk_inv k) ((tendsto_const_nhds (x := m k)).sub hdBar))
      have hlim := ((hθP.add (haMbM.smul_const ν)).add hbMdBar).add hterm4
      have hzero_vec : θPlus1 + (0 : ℝ) • ν + -θPlus1 + (Sig k)⁻¹.toEuclideanLin (m k) =
          (Sig k)⁻¹.toEuclideanLin (m k) := by rw [zero_smul, add_zero, add_neg_cancel, zero_add]
      rw [hzero_vec] at hlim
      refine hlim.congr fun t ↦ ?_
      dsimp only [hk, sP]
      rw [marginalHk_apply, thetaPlus_apply, thetaXMinus_apply, sub_add_cancel, zero_add]
  have hMk_inv : ∀ k, Tendsto (fun t ↦ (Mk t k)⁻¹) (𝓝[<] 1) (𝓝 (Sig k)) := fun k ↦ by
    simpa [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hSig k).det_pos.ne')] using
      tendsto_matrix_inv_aux (hMk k) (hSig k).inv.det_pos.ne'
  have hmean : ∀ k, Tendsto (fun t ↦ (Mk t k)⁻¹.toEuclideanLin (hk t k)) (𝓝[<] 1) (𝓝 (m k)) :=
    fun k ↦ by
      have hSS : (Sig k).toEuclideanLin ((Sig k)⁻¹.toEuclideanLin (m k)) = m k := by
        rw [← toEuclideanLin_mul_aux',
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hSig k).det_pos.ne'),
          toEuclideanLin_one_aux']
      simpa [hSS] using tendsto_toEuclideanLin_aux (hMk_inv k) (hhk k)
  have hw : ∀ k, Tendsto (fun t ↦ w t k) (𝓝[<] 1) (𝓝 (π.weights k : ℝ)) := fun k ↦ by
    have hSk_det := (tendsto_matrix_det_aux (hSk k)).rpow_const (p := -(1 : ℝ) / 2)
      (Or.inl (hSig k).det_pos.ne')
    have hMk_det := (tendsto_matrix_det_aux (hMk k)).rpow_const (p := -(1 : ℝ) / 2)
      (Or.inl (hSig k).inv.det_pos.ne')
    have hq1 : Tendsto (fun t ↦ ⟪hk t k, (Mk t k)⁻¹.toEuclideanLin (hk t k)⟫) (𝓝[<] 1)
        (𝓝 ⟪(Sig k)⁻¹.toEuclideanLin (m k), m k⟫) := by simpa using (hhk k).inner (hmean k)
    have hq2 : Tendsto (fun t ↦ ⟪m k - dBar t, (marginalSk (Sig k) (K t))⁻¹.toEuclideanLin
        (m k - dBar t)⟫) (𝓝[<] 1) (𝓝 ⟪m k, (Sig k)⁻¹.toEuclideanLin (m k)⟫) := by
      have hsub := (tendsto_const_nhds (x := m k)).sub hdBar
      simpa using hsub.inner (tendsto_toEuclideanLin_aux (hSk_inv k) hsub)
    have hexp : Tendsto (fun t ↦ Real.exp ((1 / 2 : ℝ) * ⟪hk t k, (Mk t k)⁻¹.toEuclideanLin
        (hk t k)⟫ - (1 / 2 : ℝ) * ⟪m k - dBar t, (marginalSk (Sig k) (K t))⁻¹.toEuclideanLin
        (m k - dBar t)⟫)) (𝓝[<] 1) (𝓝 1) := by
      have h0 : (1 / 2 : ℝ) * ⟪(Sig k)⁻¹.toEuclideanLin (m k), m k⟫ -
          (1 / 2 : ℝ) * ⟪m k, (Sig k)⁻¹.toEuclideanLin (m k)⟫ = 0 := by
        rw [real_inner_comm (m k) ((Sig k)⁻¹.toEuclideanLin (m k))]; ring
      have harg : Tendsto (fun t ↦ (1 / 2 : ℝ) * ⟪hk t k, (Mk t k)⁻¹.toEuclideanLin (hk t k)⟫ -
          (1 / 2 : ℝ) * ⟪m k - dBar t, (marginalSk (Sig k) (K t))⁻¹.toEuclideanLin
          (m k - dBar t)⟫) (𝓝[<] 1) (𝓝 0) := by
        rw [← h0]
        exact ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hq1).sub
          ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hq2)
      exact (Real.continuous_exp.continuousAt.tendsto.comp harg).trans_eq
        (congrArg 𝓝 Real.exp_zero)
    have hdet_prod : (Sig k).det ^ (-(1 : ℝ) / 2) * ((Sig k)⁻¹).det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [inv_det_rpow_neg_half_aux' (hSig k), ← Real.rpow_add (hSig k).det_pos,
        show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
    have hlim :=
      ((((tendsto_const_nhds (x := (π.weights k : ℝ))).mul hSk_det).mul hMk_det).mul hexp)
    rw [mul_one, mul_assoc (π.weights k : ℝ), hdet_prod, mul_one] at hlim
    refine hlim.congr fun t ↦ ?_
    dsimp only [w]; rw [marginalCompWeight_apply]
  refine ⟨haP, hθP, haMbM, hcMbM, hK_top, hbMK, hdBar, hquad, hMk, hMk_pos, hhk, hw, fun x ↦ ?_⟩
  have hMk_all : ∀ᶠ t in 𝓝[<] 1, ∀ k, (Mk t k).PosDef := eventually_all.mpr hMk_pos
  have hw_sum : Tendsto (fun t ↦ ∑ ℓ, w t ℓ) (𝓝[<] 1) (𝓝 1) := by
    simpa [StdSimplex.sum_coe_weights π] using tendsto_finsetSum Finset.univ fun ℓ _ ↦ hw ℓ
  have hp_mix : Tendsto (fun t ↦ ∑ k, (w t k / ∑ ℓ, w t ℓ) *
      multivariateGaussianPDFReal ((Mk t k)⁻¹.toEuclideanLin (hk t k)) (Mk t k)⁻¹ x)
      (𝓝[<] 1) (𝓝 (multivariateGaussianMixturePDFReal π m Sig x)) := by
    rw [multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ hSig k)]
    exact tendsto_finsetSum Finset.univ fun k _ ↦
      Tendsto.mul (((hw k).div hw_sum one_ne_zero).trans_eq (congrArg 𝓝 (div_one _)))
        (tendsto_multivariateGaussianPDFReal_aux (hmean k) (hMk_inv k) (hSig k) x)
  refine hp_mix.congr' ?_
  filter_upwards [hK_pos, hMk_all] with t hKt hMkt
  have hnorm := (prop_marginal_normalized_mixture π m Sig hSig (aP t) (sP t) 1 (aM t) (bM t)
    (cM t) 0 0 1 aPlus1 sPlus1 1 one_pos one_pos one_pos hKt hMkt ν ν₁).2 x
  dsimp only [pUnnorm]
  rw [hnorm, multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun k _ ↦ (hMkt k).inv)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [marginalNormSimplex_weights]

end MarginalDensity
end Papers.arxiv_2605_00007
