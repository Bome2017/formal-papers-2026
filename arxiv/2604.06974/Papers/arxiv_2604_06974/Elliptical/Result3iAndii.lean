module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2604_06974.Elliptical.ModelAndSlepianBangs
public import Papers.arxiv_2604_06974.LocationScale.Model

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Elliptically Symmetric Score Derivatives, Result 3(i), and Result 3(ii)

Formalizes the multivariate log-likelihood Fréchet derivatives matching `ellipticalLocScore` and
`ellipticalCovScore` (Eqs. (13)–(14)), radial integration by parts and `RegularEllipticalGenerator`,
the location Slepian–Bangs bound $a_{0,n}(g) \ge 1$ with Gaussian equality characterization,
Result 3(i) (Cauchy–Schwarz lower bounds, non-attainability, generalized Gaussian asymptotic
attainment, infimum FIM, strict dominance over the Gaussian CRB, and matrix convergence as
$s \to 0^+$), and Result 3(ii) / Fig. 1 solid curve (i.i.d. univariate generalized Gaussian CRB and
trichotomy) from Jean-Pierre Delmas and Habti Abeida, *The Gaussian data assumption does not always
lead to the largest CRB* (`arXiv:2604.06974v2`, `paper4.tex`, lines 458–534 and 558–586).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_06974

open MeasureTheory Real Set Filter
open scoped Topology Matrix Kronecker MatrixOrder InnerProductSpace

/-! ### 1. Multivariate Fréchet derivative verification of elliptical scores (Eqs. (13)–(14)) -/

section FrechetScore
open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_mul_covSqrt_eq {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    S⁻¹ * Matrix.covSqrt S = Matrix.posDefInvSqrt S := by
  rw [← hS.posDefInvSqrt_mul_self, Matrix.mul_assoc, hS.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]
private lemma mahalanobis_locationScaleVec (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ ι) :
    (locationScaleVec m S y.ofLp - m) ⬝ᵥ (S⁻¹ *ᵥ (locationScaleVec m S y.ofLp - m)) = ‖y‖ ^ 2 := by
  rw [locationScaleVec_def, add_sub_cancel_left, Matrix.mulVec_mulVec, inv_mul_covSqrt_eq hS,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    show (Matrix.posDefInvSqrt S)ᵀ * Matrix.covSqrt S = 1 by
      rw [hS.isSymm_posDefInvSqrt.eq, hS.posDefInvSqrt_mul_covSqrt],
    Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
private lemma hasFDerivAt_matrix_inv_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    HasFDerivAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) A⁻¹ A⁻¹) A := by
  obtain ⟨u, hu⟩ := hA.isUnit
  have hring : HasFDerivAt (Ring.inverse : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) A⁻¹ A⁻¹) A := by
    simpa only [hu, show ((u⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = A⁻¹ from
      by rw [← hu, Matrix.inv_eq_right_inv u.mul_inv]] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  refine hring.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage continuous_id.matrix_det).mem_nhds hA.det_pos.ne'] with M hM
  obtain ⟨v, hv⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM)
  rw [← hv, Ring.inverse_unit, Matrix.inv_eq_right_inv v.mul_inv]
private lemma hasFDerivAt_log_comp_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → ℝ} {L : E →L[ℝ] ℝ} {θ : E} {q₀ : ℝ} {g : ℝ → ℝ} (hQ : HasFDerivAt Q L θ)
    (hQ0 : Q θ = q₀) (hg_pos : 0 < g q₀) (hg_diff : DifferentiableAt ℝ g q₀) :
    HasFDerivAt (fun η ↦ Real.log (g (Q η)))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g q₀ / g q₀)).comp L) θ ∧
      ∀ᶠ η in 𝓝 θ, 0 < g (Q η) :=
  ⟨(by rw [hQ0]; exact (hg_diff.hasDerivAt.log hg_pos.ne').hasFDerivAt :
      HasFDerivAt (fun t ↦ Real.log (g t)) _ (Q θ)).comp θ hQ,
    ((by rw [hQ0]; exact hg_diff.continuousAt : ContinuousAt g (Q θ)).comp
      hQ.continuousAt).eventually (Ioi_mem_nhds (by change 0 < g (Q θ); rw [hQ0]; exact hg_pos))⟩

/-- **Multivariate location score Fréchet derivative (Eq. (13))** matching `ellipticalLocScore`. -/
theorem hasFDerivAt_log_ellipticalPDF_theta1 {q₁ : Type*} [Fintype q₁]
    {m : (q₁ → ℝ) → (ι → ℝ)} {dm : Matrix ι q₁ ℝ} {θ₁ : q₁ → ℝ}
    (hm : HasFDerivAt m dm.mulVecLin.toContinuousLinearMap θ₁) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {g : ℝ → ℝ} {y : EuclideanSpace ℝ ι} (hg_pos : 0 < g (‖y‖ ^ 2))
    (hg_diff : DifferentiableAt ℝ g (‖y‖ ^ 2)) :
    let x := locationScaleVec (m θ₁) S y.ofLp
    HasFDerivAt (fun η₁ : q₁ → ℝ ↦ Real.log (ellipticalPDF (m η₁) S g x))
      (∑ k : q₁, ellipticalLocScore dm S g y k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : q₁ ↦ ℝ) k) θ₁ := by
  intro x; let u : (q₁ → ℝ) → (ι → ℝ) := fun η₁ ↦ x - m η₁
  let pr := fun i : ι ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hu : HasFDerivAt u (-dm.mulVecLin.toContinuousLinearMap) θ₁ := by
    simpa [u] using (hasFDerivAt_const x θ₁).sub hm
  let Q : (q₁ → ℝ) → ℝ := fun η₁ ↦ u η₁ ⬝ᵥ (S⁻¹ *ᵥ u η₁)
  have hQ : HasFDerivAt Q (∑ i : ι, (u θ₁ i •
      ((pr i).comp S⁻¹.mulVecLin.toContinuousLinearMap).comp (-dm.mulVecLin.toContinuousLinearMap) +
      (S⁻¹ *ᵥ u θ₁) i • (pr i).comp (-dm.mulVecLin.toContinuousLinearMap))) θ₁ :=
    HasFDerivAt.fun_sum fun i _ ↦ ((pr i).hasFDerivAt.comp θ₁ hu).mul
      (((pr i).comp S⁻¹.mulVecLin.toContinuousLinearMap).hasFDerivAt.comp θ₁ hu)
  obtain ⟨hgQ, hpos⟩ :=
    hasFDerivAt_log_comp_pos hQ (mahalanobis_locationScaleVec (m θ₁) hS y) hg_pos hg_diff
  refine (((hasFDerivAt_const (Real.log (S.det ^ (-(2⁻¹ : ℝ)))) θ₁).add
    hgQ).congr_of_eventuallyEq (by filter_upwards [hpos] with η₁ hη₁; rw [ellipticalPDF_apply,
      Real.log_mul (Real.rpow_pos_of_pos hS.det_pos _).ne' hη₁.ne']; rfl)).congr_fderiv ?_
  ext h
  simp only [pr, zero_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, sum_apply, add_apply, neg_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Matrix.mulVec_neg, smul_eq_mul, Pi.neg_apply, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  have h2 : (∑ i : ι, (S⁻¹ *ᵥ u θ₁) i * (dm *ᵥ h) i) =
      h ⬝ᵥ (dmᵀ *ᵥ (Matrix.posDefInvSqrt S *ᵥ y.ofLp)) := by
    change (S⁻¹ *ᵥ u θ₁) ⬝ᵥ (dm *ᵥ h) = _
    rw [show S⁻¹ *ᵥ u θ₁ = Matrix.posDefInvSqrt S *ᵥ y.ofLp by
      simp only [u, x, locationScaleVec_def, add_sub_cancel_left]
      rw [Matrix.mulVec_mulVec, inv_mul_covSqrt_eq hS], Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  have h1 : (∑ i : ι, u θ₁ i * (S⁻¹ *ᵥ (dm *ᵥ h)) i) =
      h ⬝ᵥ (dmᵀ *ᵥ (Matrix.posDefInvSqrt S *ᵥ y.ofLp)) := by
    change u θ₁ ⬝ᵥ (S⁻¹ *ᵥ (dm *ᵥ h)) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hS.inv.isHermitian.eq]; exact h2
  have hloc : ∑ k : q₁, ellipticalLocScore dm S g y k * h k =
      ellipticalPhi g (‖y‖ ^ 2) * (h ⬝ᵥ (dmᵀ *ᵥ (Matrix.posDefInvSqrt S *ᵥ y.ofLp))) := by
    change ellipticalLocScore dm S g y ⬝ᵥ h = _
    rw [ellipticalLocScore_def, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_comm, smul_eq_mul]
  rw [h1, h2, hloc, ellipticalPhi_def]; ring

/-- **Multivariate covariance score Fréchet derivative (Eq. (14))** for `ellipticalCovScore`. -/
theorem hasFDerivAt_log_ellipticalPDF_theta2 {q₂ : Type*} [Fintype q₂] (m : ι → ℝ)
    {S : (q₂ → ℝ) → Matrix ι ι ℝ} {dS : q₂ → Matrix ι ι ℝ} {θ₂ : q₂ → ℝ}
    (hS_deriv : HasFDerivAt S (∑ k : q₂,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : q₂ ↦ ℝ) k).smulRight (dS k)) θ₂)
    (hS : (S θ₂).PosDef) {g : ℝ → ℝ} {y : EuclideanSpace ℝ ι} (hg_pos : 0 < g (‖y‖ ^ 2))
    (hg_diff : DifferentiableAt ℝ g (‖y‖ ^ 2)) :
    let x := locationScaleVec m (S θ₂) y.ofLp
    HasFDerivAt (fun η₂ : q₂ → ℝ ↦ Real.log (ellipticalPDF m (S η₂) g x))
      (∑ k : q₂, ellipticalCovScore dS (S θ₂) g y k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : q₂ ↦ ℝ) k) θ₂ := by
  intro x
  let dSL : (q₂ → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    ∑ k : q₂, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : q₂ ↦ ℝ) k).smulRight (dS k)
  let v₀ : ι → ℝ := x - m
  let L₁ : (q₂ → ℝ) →L[ℝ] ℝ := -(2⁻¹ : ℝ) • (((⟨Matrix.traceLinearMap ι ℝ ℝ,
    continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) (S θ₂)⁻¹)).comp dSL)
  have hlogdet : HasFDerivAt (fun η₂ ↦ -(2⁻¹ : ℝ) * Real.log (S η₂).det) L₁ θ₂ := by
    convert ((Matrix.hasFDerivAt_log_det_of_posDef hS).comp θ₂ hS_deriv).const_mul (-(2⁻¹ : ℝ))
      using 1; ext h; simp only [neg_mul]; rfl
  let quadCLM : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v₀ ⬝ᵥ (M *ᵥ v₀)
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  obtain ⟨hgQ, hg_ev⟩ := hasFDerivAt_log_comp_pos (quadCLM.hasFDerivAt.comp θ₂
    ((hasFDerivAt_matrix_inv_of_posDef hS).comp θ₂ hS_deriv))
    (mahalanobis_locationScaleVec m hS y) hg_pos hg_diff
  refine ((hlogdet.add hgQ).congr_of_eventuallyEq (by
    filter_upwards [(continuous_id.matrix_det.continuousAt.comp hS_deriv.continuousAt).eventually
      (Ioi_mem_nhds hS.det_pos), hg_ev] with η₂ (hdet : 0 < (S η₂).det) hη₂
    have hη₂' : 0 < g ((x - m) ⬝ᵥ (S η₂)⁻¹ *ᵥ (x - m)) := hη₂
    rw [ellipticalPDF_apply, Real.log_mul (Real.rpow_pos_of_pos hdet _).ne' hη₂'.ne',
      Real.log_rpow hdet]; rfl)).congr_fderiv ?_
  ext h
  have htr : ((S θ₂)⁻¹ * dSL h).trace = ∑ k : q₂, h k * ((S θ₂)⁻¹ * dS k).trace := by
    simp only [dSL, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have hquad : v₀ ⬝ᵥ (-((S θ₂)⁻¹ * dSL h * (S θ₂)⁻¹) *ᵥ v₀) = -(∑ k : q₂, h k *
      ⟪y, (Matrix.posDefInvSqrt (S θ₂) * dS k * Matrix.posDefInvSqrt (S θ₂)).toEuclideanLin
        y⟫_ℝ) := by
    rw [show v₀ = Matrix.covSqrt (S θ₂) *ᵥ y.ofLp by simp [v₀, x, locationScaleVec_def],
      Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [show (Matrix.covSqrt (S θ₂))ᵀ * ((S θ₂)⁻¹ * dSL h * (S θ₂)⁻¹) * Matrix.covSqrt (S θ₂) =
        Matrix.posDefInvSqrt (S θ₂) * dSL h * Matrix.posDefInvSqrt (S θ₂) by
      simp only [Matrix.mul_assoc, inv_mul_covSqrt_eq hS]
      rw [← Matrix.mul_assoc (Matrix.covSqrt (S θ₂))ᵀ, (Matrix.isSymm_covSqrt (S θ₂)).eq,
        ← hS.posDefInvSqrt_mul_self, ← Matrix.mul_assoc (Matrix.covSqrt (S θ₂)),
        hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mul]]
    simp only [dSL, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_mulVec,
      Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (h k * ·) ?_
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  change -(2⁻¹ : ℝ) * ((S θ₂)⁻¹ * dSL h).trace +
    (v₀ ⬝ᵥ (-((S θ₂)⁻¹ * dSL h * (S θ₂)⁻¹) *ᵥ v₀)) * (deriv g (‖y‖ ^ 2) / g (‖y‖ ^ 2)) = _
  rw [show (∑ k : q₂, ellipticalCovScore dS (S θ₂) g y k •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : q₂ ↦ ℝ) k) h =
      ∑ k : q₂, ellipticalCovScore dS (S θ₂) g y k * h k by simp [smul_eq_mul],
    htr, hquad, neg_mul, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [ellipticalCovScore_def, ellipticalPhi_def]; ring

end FrechetScore

/-! ### 2. Radial integration by parts and `RegularEllipticalGenerator` (Result 3(i)) -/

/-- Product derivative identity for $q^{n/2} g(q)$ on $(0, \infty)$. -/
theorem hasDerivAt_rpow_half_mul (n : ℕ) {g : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hg : DifferentiableAt ℝ g q) : HasDerivAt (fun t : ℝ ↦ t ^ ((n : ℝ) / 2) * g t)
      (((n : ℝ) / 2) * q ^ ((n : ℝ) / 2 - 1) * g q + q ^ ((n : ℝ) / 2) * deriv g q) q :=
  (((by simpa using Real.hasDerivAt_rpow_const (p := (n : ℝ) / 2) (Or.inl hq.ne') :
    HasDerivAt (fun t : ℝ ↦ t ^ ((n : ℝ) / 2)) _ q).mul hg.hasDerivAt).congr_deriv (by ring))
/-- Pointwise integration-by-parts decomposition of $(q\varphi(q)) p(q)$. -/
theorem mul_ellipticalPhi_mul_radialPDF_eq_sub_deriv {n : ℕ} {g : ℝ → ℝ} {q : ℝ}
    (hq : 0 < q) (hg0 : g q ≠ 0) (hgd : DifferentiableAt ℝ g q) :
    (q * ellipticalPhi g q) * radialPDF n g q = (n : ℝ) * radialPDF n g q -
      2 * (ellipticalDelta n)⁻¹ * deriv (fun t : ℝ ↦ t ^ ((n : ℝ) / 2) * g t) q := by
  rw [mul_ellipticalPhi_mul_radialPDF hq hg0, radialPDF_of_pos hq,
    (hasDerivAt_rpow_half_mul n hq hgd).deriv]; ring
/-- **Integration-by-parts identity** $\mathrm{E}[\mathcal{Q}\varphi(\mathcal{Q})] = n$. -/
theorem integral_mul_ellipticalPhi_mul_radialPDF_of_ibp {n : ℕ} {g : ℝ → ℝ}
    (hg0 : ∀ q > 0, g q ≠ 0) (hgd : ∀ q ∈ Set.Ioi (0 : ℝ), HasDerivAt g (deriv g q) q)
    (hint_deriv : IntegrableOn (fun q : ℝ ↦ q ^ ((n : ℝ) / 2) * deriv g q) (Set.Ioi (0 : ℝ)))
    (hint_g : IntegrableOn (fun q : ℝ ↦ ((n : ℝ) / 2 * q ^ ((n : ℝ) / 2 - 1)) * g q)
      (Set.Ioi (0 : ℝ)))
    (h_zero : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2) * g q) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (h_infty : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2) * g q) atTop (𝓝 0))
    (hnorm : ∫ q in Set.Ioi (0 : ℝ), radialPDF n g q = 1) :
    ∫ q in Set.Ioi (0 : ℝ), (q * ellipticalPhi g q) * radialPDF n g q = (n : ℝ) := by
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun q hq ↦ by simpa using Real.hasDerivAt_rpow_const (p := (n : ℝ) / 2) (Or.inl hq.ne'))
    hgd hint_deriv hint_g h_zero h_infty
  rw [sub_self, zero_sub] at hibp
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦ (-2 * (ellipticalDelta n)⁻¹) *
      (q ^ ((n : ℝ) / 2) * deriv g q)) (fun q hq ↦ by
        dsimp only; rw [mul_ellipticalPhi_mul_radialPDF hq (hg0 q hq)]; ring),
    integral_const_mul, hibp, mul_neg, ← neg_mul, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦ (n : ℝ) * radialPDF n g q)
      (fun q hq ↦ by dsimp only; rw [radialPDF_of_pos hq]; ring), integral_const_mul, hnorm,
    mul_one]

/-- A regular elliptically symmetric density generator in dimension $n > 0$; the IBP identity
$\mathrm{E}[\mathcal{Q}\varphi(\mathcal{Q})] = n$ is derived via `integral_score`. -/
structure RegularEllipticalGenerator (n : ℕ) where
  /-- Density generator $g : \mathbb{R} \to \mathbb{R}$. -/
  g : ℝ → ℝ
  /-- Ambient dimension $n > 0$. -/
  n_pos : 0 < n
  /-- Strict positivity of $g$ on $(0, \infty)$. -/
  g_pos : ∀ q > 0, 0 < g q
  /-- Differentiability of $g$ on $(0, \infty)$. -/
  differentiableOn_g : DifferentiableOn ℝ g (Set.Ioi (0 : ℝ))
  /-- Integrability of the radial density $p(q)$ on $(0, \infty)$. -/
  integrable_radialPDF : IntegrableOn (radialPDF n g) (Set.Ioi (0 : ℝ))
  /-- Normalizing constraint $\int_0^\infty p(q)\,dq = 1$. -/
  integral_radialPDF : ∫ q in Set.Ioi (0 : ℝ), radialPDF n g q = 1
  /-- Integrability of $q \, p(q)$ on $(0, \infty)$. -/
  integrable_mul_radialPDF : IntegrableOn (fun q : ℝ ↦ q * radialPDF n g q) (Set.Ioi (0 : ℝ))
  /-- Unit-covariance constraint $\mathrm{E}[\mathcal{Q}] = n$. -/
  integral_mul_radialPDF : ∫ q in Set.Ioi (0 : ℝ), q * radialPDF n g q = (n : ℝ)
  /-- Integrability of $q^{n/2} g'(q)$ on $(0, \infty)$. -/
  integrable_deriv_rpow : IntegrableOn (fun q : ℝ ↦ q ^ ((n : ℝ) / 2) * deriv g q) (Set.Ioi (0 : ℝ))
  /-- Boundary decay $q^{n/2} g(q) \to 0$ as $q \to 0^+$. -/
  tendsto_rpow_half_mul_zero : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2) * g q) (𝓝[>] (0 : ℝ)) (𝓝 0)
  /-- Boundary decay $q^{n/2} g(q) \to 0$ as $q \to \infty$. -/
  tendsto_rpow_half_mul_atTop : Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2) * g q) atTop (𝓝 0)
  /-- Integrability of $q^2\varphi^2(q)p(q)$ on $(0, \infty)$. -/
  integrable_sq_score :
    IntegrableOn (fun q : ℝ ↦ q ^ 2 * (ellipticalPhi g q) ^ 2 * radialPDF n g q) (Set.Ioi (0 : ℝ))

/-- Derived integrability of $(q\varphi(q))p(q)$ on $(0, \infty)$. -/
theorem RegularEllipticalGenerator.integrable_score {n : ℕ} (G : RegularEllipticalGenerator n) :
    IntegrableOn (fun q : ℝ ↦ (q * ellipticalPhi G.g q) * radialPDF n G.g q) (Set.Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun (G.integrable_deriv_rpow.const_mul (-2 * (ellipticalDelta n)⁻¹))
    (fun q hq ↦ by rw [mul_ellipticalPhi_mul_radialPDF hq (G.g_pos q hq).ne']; ring)
    measurableSet_Ioi
/-- Derived radial IBP identity $\mathrm{E}[\mathcal{Q}\varphi(\mathcal{Q})] = n$. -/
theorem RegularEllipticalGenerator.integral_score {n : ℕ} (G : RegularEllipticalGenerator n) :
    ∫ q in Set.Ioi (0 : ℝ), (q * ellipticalPhi G.g q) * radialPDF n G.g q = (n : ℝ) :=
  integral_mul_ellipticalPhi_mul_radialPDF_of_ibp (fun q hq ↦ (G.g_pos q hq).ne')
    (fun q hq ↦ (G.differentiableOn_g.differentiableAt (isOpen_Ioi.mem_nhds hq)).hasDerivAt)
    G.integrable_deriv_rpow
    (IntegrableOn.congr_fun (G.integrable_radialPDF.const_mul ((n : ℝ) / 2 * ellipticalDelta n))
      (fun q hq ↦ by rw [radialPDF_of_pos hq]; field_simp [ellipticalDelta_ne_zero G.n_pos])
      measurableSet_Ioi)
    G.tendsto_rpow_half_mul_zero G.tendsto_rpow_half_mul_atTop G.integral_radialPDF
/-- Derived covariance Slepian–Bangs FIM identity for a measurable `RegularEllipticalGenerator`. -/
theorem RegularEllipticalGenerator.ellipticalFIM22_eq_integral_score {ι q₂ : Type*} [Fintype ι]
    [DecidableEq ι] (G : RegularEllipticalGenerator (Fintype.card ι)) (hg_meas : Measurable G.g)
    (dS : q₂ → Matrix ι ι ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ)
    (hdvec : ∀ ij k, dvecS ij k = (dS k).vec ij) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hdS : ∀ k, (dS k).IsSymm) :
    Matrix.of (fun k l ↦ ∫ y : EuclideanSpace ℝ ι, ellipticalCovScore dS S G.g y k *
      ellipticalCovScore dS S G.g y l ∂(stdRadialMeasure ι G.g)) =
        ellipticalFIM22 (Fintype.card ι) G.g dvecS S := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp G.n_pos
  have _ : IsProbabilityMeasure (stdRadialMeasure ι G.g) := isProbabilityMeasure_stdRadialMeasure
    hg_meas (fun q hq ↦ (G.g_pos q hq).le) G.integrable_radialPDF G.integral_radialPDF
  exact _root_.Papers.arxiv_2604_06974.ellipticalFIM22_eq_integral_score dS dvecS hdvec hS hdS
    hg_meas (fun q hq ↦ (G.g_pos q hq).le) G.integrable_radialPDF G.integral_radialPDF
    G.integrable_score G.integral_score G.integrable_sq_score

private lemma tendsto_rpow_half_nhdsGT_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (fun q : ℝ ↦ q ^ ((n : ℝ) / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow (by positivity : (n : ℝ) / 2 ≠ 0)] using
    (Real.continuousAt_rpow_const (0 : ℝ) ((n : ℝ) / 2) (Or.inr (by positivity))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
private lemma integrable_deriv_rpow_of_score {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ}
    (hg0 : ∀ q > 0, g q ≠ 0) (hscore : IntegrableOn
      (fun q : ℝ ↦ (q * ellipticalPhi g q) * radialPDF n g q) (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun q : ℝ ↦ q ^ ((n : ℝ) / 2) * deriv g q) (Set.Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun (hscore.const_mul (-(2⁻¹ : ℝ) * ellipticalDelta n)) (fun q hq ↦ by
    rw [mul_ellipticalPhi_mul_radialPDF hq (hg0 q hq)]; field_simp [ellipticalDelta_ne_zero hn])
    measurableSet_Ioi

/-- The Gaussian density generator is a valid `RegularEllipticalGenerator n` for every $n > 0$. -/
def gaussianRegularGenerator {n : ℕ} (hn : 0 < n) : RegularEllipticalGenerator n where
  g := gaussianGenerator n; n_pos := hn; g_pos := fun q _ ↦ gaussianGenerator_pos n q
  differentiableOn_g := fun q _ ↦
    (hasDerivAt_gaussianGenerator n q).differentiableAt.differentiableWithinAt
  integrable_radialPDF :=
    .of_integral_ne_zero (by rw [integral_radialPDF_gaussianGenerator hn]; exact one_ne_zero)
  integral_radialPDF := integral_radialPDF_gaussianGenerator hn
  integrable_mul_radialPDF := .of_integral_ne_zero
    (by rw [integral_mul_radialPDF_gaussianGenerator hn]; exact Nat.cast_ne_zero.mpr hn.ne')
  integral_mul_radialPDF := integral_mul_radialPDF_gaussianGenerator hn
  integrable_deriv_rpow := integrable_deriv_rpow_of_score hn
    (fun q _ ↦ (gaussianGenerator_pos n q).ne') (.of_integral_ne_zero (by
      simpa [ellipticalPhi_gaussianGenerator] using
        (by rw [integral_mul_radialPDF_gaussianGenerator hn]; exact Nat.cast_ne_zero.mpr hn.ne' :
          ∫ q in Set.Ioi (0 : ℝ), q * radialPDF n (gaussianGenerator n) q ≠ 0)))
  tendsto_rpow_half_mul_zero := by
    simpa [gaussianGenerator_def] using (tendsto_rpow_half_nhdsGT_zero hn).mul
      ((hasDerivAt_gaussianGenerator n 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  tendsto_rpow_half_mul_atTop := by
    have hsmul := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / 2) (1 / 2)
      (by norm_num)).const_mul ((2 * Real.pi) ^ (-((n : ℝ) / 2)))
    rw [mul_zero] at hsmul; exact hsmul.congr fun q ↦ by
      rw [gaussianGenerator_def]; ring_nf
  integrable_sq_score := by
    have hsq : IntegrableOn (fun q : ℝ ↦ q ^ 2 * radialPDF n (gaussianGenerator n) q)
        (Set.Ioi (0 : ℝ)) := .of_integral_ne_zero
      (by rw [integral_sq_mul_radialPDF_gaussianGenerator hn]; positivity)
    simpa [ellipticalPhi_gaussianGenerator] using hsq

/-! ### 2b. Location coefficient bound $a_{0,n}(g) \ge 1$ and Gaussian characterization -/

/-- **Location score variance identity (`paper4.tex`, lines 491–492)**:
$\mathrm{E}[\mathcal{Q}(\varphi(\mathcal{Q}) - 1)^2] = n (a_{0,n}(g) - 1)$. -/
theorem integral_mul_sub_ellipticalPhi_one_sq {n : ℕ} (G : RegularEllipticalGenerator n)
    (hint_a0 : IntegrableOn (fun q : ℝ ↦ q * (ellipticalPhi G.g q) ^ 2 * radialPDF n G.g q)
      (Set.Ioi (0 : ℝ))) :
    ∫ q in Set.Ioi (0 : ℝ), q * (ellipticalPhi G.g q - 1) ^ 2 * radialPDF n G.g q =
      (n : ℝ) * (ellipticalA0 n G.g - 1) := by
  have hn := G.n_pos; have h2 := G.integrable_score.const_mul 2
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦ (q * (ellipticalPhi G.g q) ^ 2 *
        radialPDF n G.g q - 2 * ((q * ellipticalPhi G.g q) * radialPDF n G.g q)) +
      q * radialPDF n G.g q) (fun _ _ ↦ by ring), integral_add (hint_a0.sub' h2)
      G.integrable_mul_radialPDF, integral_sub hint_a0 h2, integral_const_mul, G.integral_score,
    G.integral_mul_radialPDF, show (∫ q in Set.Ioi (0 : ℝ), q * (ellipticalPhi G.g q) ^ 2 *
      radialPDF n G.g q) = (n : ℝ) * ellipticalA0 n G.g by
      rw [ellipticalA0_def]; field_simp [Nat.cast_ne_zero.mpr hn.ne']]
  ring

/-- **Location Slepian–Bangs lower bound (`[Abeida2019]`, `paper4.tex`, lines 491–492)**:
$a_{0,n}(g) \ge 1$ for every `RegularEllipticalGenerator n` with finite location score moment. -/
theorem one_le_ellipticalA0 {n : ℕ} (G : RegularEllipticalGenerator n)
    (hint_a0 : IntegrableOn (fun q : ℝ ↦ q * (ellipticalPhi G.g q) ^ 2 * radialPDF n G.g q)
      (Set.Ioi (0 : ℝ))) : 1 ≤ ellipticalA0 n G.g := by
  have hnn : 0 ≤ ∫ q in Set.Ioi (0 : ℝ), q * (ellipticalPhi G.g q - 1) ^ 2 * radialPDF n G.g q :=
    setIntegral_nonneg measurableSet_Ioi fun q (hq : 0 < q) ↦ mul_nonneg (mul_nonneg hq.le
      (sq_nonneg _)) (radialPDF_nonneg G.n_pos (fun t ht ↦ (G.g_pos t ht).le) q)
  rw [integral_mul_sub_ellipticalPhi_one_sq G hint_a0] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn (Nat.cast_pos.mpr G.n_pos : (0 : ℝ) < n)]

/-- **Gaussian characterization of $a_{0,n}(g) = 1$ (`[Abeida2019]`, `paper4.tex`, lines 491–492)**:
$a_{0,n}(g) = 1$ if and only if $g(q) = (2\pi)^{-n/2} e^{-q/2}$ on $(0, \infty)$. -/
theorem ellipticalA0_eq_one_iff {n : ℕ} (G : RegularEllipticalGenerator n)
    (hint_a0 : IntegrableOn (fun q : ℝ ↦ q * (ellipticalPhi G.g q) ^ 2 * radialPDF n G.g q)
      (Set.Ioi (0 : ℝ))) :
    ellipticalA0 n G.g = 1 ↔ ∀ q > 0, G.g q = gaussianGenerator n q := by
  constructor
  · intro ha0
    have hint_sub : IntegrableOn (fun q : ℝ ↦ q * (ellipticalPhi G.g q - 1) ^ 2 * radialPDF n G.g q)
        (Set.Ioi (0 : ℝ)) := IntegrableOn.congr_fun ((hint_a0.sub' (G.integrable_score.const_mul
      2)).add G.integrable_mul_radialPDF) (fun _ _ ↦ by rw [Pi.add_apply]; ring) measurableSet_Ioi
    have h_ae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq : 0 < q)
      exact mul_nonneg (mul_nonneg hq.le (sq_nonneg _))
        (radialPDF_nonneg G.n_pos (fun t ht ↦ (G.g_pos t ht).le) q)) hint_sub).mp (by
      rw [integral_mul_sub_ellipticalPhi_one_sq G hint_a0, ha0, sub_self, mul_zero])
    let F : ℝ → ℝ := fun t ↦ Real.exp (t / 2) * G.g t
    have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F
        (-(2⁻¹ : ℝ) * Real.exp (t / 2) * G.g t * (ellipticalPhi G.g t - 1)) t := fun t ht ↦ by
      refine (((hasDerivAt_id t).div_const 2).exp.mul (G.differentiableOn_g.differentiableAt
        (isOpen_Ioi.mem_nhds ht)).hasDerivAt).congr_deriv ?_
      dsimp only [id_eq]; rw [ellipticalPhi_def]; field_simp [(G.g_pos t ht).ne']; ring
    have h_deriv_ae : deriv F =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, h_ae_zero] with q hq hq0
      have hsq : (ellipticalPhi G.g q - 1) ^ 2 = 0 := by
        rcases mul_eq_zero.mp (hq0 : q * (ellipticalPhi G.g q - 1) ^ 2 * radialPDF n G.g q = 0)
          with h1 | h2'
        · exact (mul_eq_zero.mp h1).resolve_left hq.ne'
        · exact absurd h2' (radialPDF_pos G.n_pos hq (G.g_pos q hq)).ne'
      rw [(hF_deriv q hq).deriv, sub_eq_zero.mp (sq_eq_zero_iff.mp hsq), sub_self, mul_zero]; rfl
    have hF_const : ∀ q > 0, F q = F 1 := fun q hq ↦ by
      have h_uIoc : deriv F =ᵐ[volume.restrict (Set.uIoc (1 : ℝ) q)] 0 :=
        ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ lt_trans (lt_min one_pos hq) hx.1)
          h_deriv_ae
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦
        (hF_deriv x (lt_of_lt_of_le (lt_min one_pos hq) hx.1)).differentiableAt.hasDerivAt)
        ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae h_uIoc.symm)
      rw [intervalIntegral.integral_congr_ae_restrict h_uIoc] at hsub
      simp only [Pi.zero_apply, intervalIntegral.integral_zero] at hsub; linarith
    let c : ℝ := Real.exp (1 / 2) * G.g 1; let d : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2))
    have hd_pos : 0 < d := Real.rpow_pos_of_pos (by positivity) _
    have hg_eq : ∀ q > 0, G.g q = (c * d⁻¹) * gaussianGenerator n q := fun q hq ↦ by
      have hFq : Real.exp (-q / 2) * F q = c * Real.exp (-q / 2) := by rw [hF_const q hq, mul_comm]
      simp only [F, ← mul_assoc, ← Real.exp_add, show -q / 2 + q / 2 = 0 by ring, Real.exp_zero,
        one_mul] at hFq
      rw [hFq, gaussianGenerator_def]; dsimp only [d]; field_simp [hd_pos.ne']
    have hcd : c * d⁻¹ = 1 := by
      have hcongr : ∫ q in Set.Ioi (0 : ℝ), radialPDF n G.g q =
          (c * d⁻¹) * ∫ q in Set.Ioi (0 : ℝ), radialPDF n (gaussianGenerator n) q := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
        rw [radialPDF_of_pos hq, radialPDF_of_pos hq, hg_eq q hq]; ring
      rw [G.integral_radialPDF, integral_radialPDF_gaussianGenerator G.n_pos, mul_one] at hcongr
      exact hcongr.symm
    intro q hq; rw [hg_eq q hq, hcd, one_mul]
  · intro h_eq
    have hphi : ∀ q ∈ Set.Ioi (0 : ℝ), ellipticalPhi G.g q = 1 := fun q hq ↦ by
      have hev : G.g =ᶠ[𝓝 q] gaussianGenerator n := by
        filter_upwards [isOpen_Ioi.mem_nhds hq] with t ht; exact h_eq t ht
      rw [ellipticalPhi_def, hev.deriv_eq, h_eq q hq, ← ellipticalPhi_def,
        ellipticalPhi_gaussianGenerator]
    rw [ellipticalA0_def, show ∫ q in Set.Ioi (0 : ℝ), q * (ellipticalPhi G.g q) ^ 2 *
        radialPDF n G.g q = ∫ q in Set.Ioi (0 : ℝ), q * radialPDF n G.g q from
      setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ by rw [hphi q hq, one_pow, mul_one],
      G.integral_mul_radialPDF, div_self (Nat.cast_ne_zero.mpr G.n_pos.ne')]

/-- Integrability of $q\varphi_{\mathrm{Gaus}}(q)^2 p(q)$ on $(0, \infty)$ for $n > 0$. -/
theorem integrableOn_a0_gaussianGenerator {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun q : ℝ ↦ q * (ellipticalPhi (gaussianGenerator n) q) ^ 2 *
      radialPDF n (gaussianGenerator n) q) (Set.Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun (gaussianRegularGenerator hn).integrable_mul_radialPDF (fun q _ ↦ by
    change q * radialPDF n (gaussianGenerator n) q = _; simp [ellipticalPhi_gaussianGenerator])
    measurableSet_Ioi

/-- Verification of $a_{0,n}(g_{\mathrm{Gaus},n}) = 1$ for `gaussianRegularGenerator hn` via
`ellipticalA0_eq_one_iff`. -/
theorem ellipticalA0_gaussianRegularGenerator_eq_one {n : ℕ} (hn : 0 < n) :
    ellipticalA0 n (gaussianRegularGenerator hn).g = 1 :=
  (ellipticalA0_eq_one_iff (gaussianRegularGenerator hn)
    (integrableOn_a0_gaussianGenerator hn)).mpr fun _ _ ↦ rfl

/-! ### 3. Result 3(i): Cauchy–Schwarz lower bounds and generalized Gaussian attainment -/

/-- **Variance-defect identity for Result 3(i)**. -/
theorem integral_sq_sub_score_mul_radialPDF {n : ℕ} (G : RegularEllipticalGenerator n) :
    ∫ q in Set.Ioi (0 : ℝ), (q * ellipticalPhi G.g q - (n : ℝ)) ^ 2 * radialPDF n G.g q =
      2 * (n : ℝ) * ((n : ℝ) + 2) * (ellipticalA1 n G.g - (n : ℝ) / (2 * ((n : ℝ) + 2))) := by
  have hn := G.n_pos; have h1 := G.integrable_sq_score
  have h2 := G.integrable_score.const_mul (2 * (n : ℝ))
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦ (q ^ 2 * (ellipticalPhi G.g q) ^ 2 *
        radialPDF n G.g q - (2 * (n : ℝ)) * ((q * ellipticalPhi G.g q) * radialPDF n G.g q)) +
      (n : ℝ) ^ 2 * radialPDF n G.g q) (fun _ _ ↦ by ring), integral_add (h1.sub' h2)
      (G.integrable_radialPDF.const_mul _), integral_sub h1 h2, integral_const_mul,
    integral_const_mul, G.integral_score, G.integral_radialPDF, show (∫ q in Set.Ioi (0 : ℝ),
      q ^ 2 * (ellipticalPhi G.g q) ^ 2 * radialPDF n G.g q) = 2 * n * (n + 2) * ellipticalA1 n G.g
      by rw [ellipticalA1_def]; field_simp [show (n : ℝ) * (n + 2) ≠ 0 by positivity]]
  field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
/-- Nonnegativity of $\mathrm{E}[(\mathcal{Q}\varphi(\mathcal{Q}) - n)^2] \ge 0$. -/
theorem integral_sq_sub_score_mul_radialPDF_nonneg {n : ℕ} (G : RegularEllipticalGenerator n) :
    0 ≤ ∫ q in Set.Ioi (0 : ℝ), (q * ellipticalPhi G.g q - (n : ℝ)) ^ 2 * radialPDF n G.g q :=
  setIntegral_nonneg measurableSet_Ioi fun q _ ↦
    mul_nonneg (sq_nonneg _) (radialPDF_nonneg G.n_pos (fun t ht ↦ (G.g_pos t ht).le) q)
/-- **Cauchy–Schwarz inequality for Result 3(i)**. -/
theorem sq_natCast_le_two_mul_ellipticalA1 {n : ℕ} (G : RegularEllipticalGenerator n) :
    (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) * ((n : ℝ) + 2) * ellipticalA1 n G.g := by
  have hn := G.n_pos; have hnn := integral_sq_sub_score_mul_radialPDF_nonneg G
  rw [integral_sq_sub_score_mul_radialPDF G] at hnn
  linarith [show 2 * (n : ℝ) * (n + 2) * (n / (2 * (n + 2))) = (n : ℝ) ^ 2 by
    field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]]
/-- **Result 3(i) lower bound on $a_{1,n}(g)$**. -/
theorem le_ellipticalA1 {n : ℕ} (G : RegularEllipticalGenerator n) :
    (n : ℝ) / (2 * ((n : ℝ) + 2)) ≤ ellipticalA1 n G.g := by
  have hn := G.n_pos; have hnn := integral_sq_sub_score_mul_radialPDF_nonneg G
  rw [integral_sq_sub_score_mul_radialPDF G] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn (by positivity : 0 < 2 * (n : ℝ) * ((n : ℝ) + 2))]
/-- **Result 3(i) lower bound on $a_{2,n}(g)$**. -/
theorem le_ellipticalA2 {n : ℕ} (G : RegularEllipticalGenerator n) :
    -1 / (2 * ((n : ℝ) + 2)) ≤ ellipticalA2 n G.g := by
  have hn := G.n_pos; have := le_ellipticalA1 G; rw [ellipticalA2_def]
  linarith [show (4⁻¹ : ℝ) * (2 * ((n : ℝ) / (2 * (n + 2))) - 1) = -1 / (2 * (n + 2))
    by field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring]
/-- The lower bound $\frac{n}{2(n+2)}$ is strictly smaller than the Gaussian $a_{1,n}$. -/
theorem ellipticalA1_lowerBound_lt_gaussian {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (2 * ((n : ℝ) + 2)) < ellipticalA1 n (gaussianGenerator n) := by
  rw [ellipticalA1_gaussianGenerator hn, div_lt_iff₀ (by positivity)]; linarith
/-- The lower bound $-\frac{1}{2(n+2)}$ is strictly smaller than the Gaussian $a_{2,n}$. -/
theorem ellipticalA2_lowerBound_lt_gaussian {n : ℕ} (hn : 0 < n) :
    -1 / (2 * ((n : ℝ) + 2)) < ellipticalA2 n (gaussianGenerator n) := by
  rw [ellipticalA2_gaussianGenerator hn]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
/-- Under $q \varphi(q) = n$, $\frac{d}{dq}(q^{n/2} g(q)) = 0$ at $q > 0$. -/
theorem hasDerivAt_rpow_half_mul_zero_of_mul_ellipticalPhi_eq {n : ℕ} {g : ℝ → ℝ} {q : ℝ}
    (hq : 0 < q) (hg0 : g q ≠ 0) (hgd : DifferentiableAt ℝ g q)
    (hphi : q * ellipticalPhi g q = (n : ℝ)) :
    HasDerivAt (fun t : ℝ ↦ t ^ ((n : ℝ) / 2) * g t) 0 q := by
  refine (hasDerivAt_rpow_half_mul n hq hgd).congr_deriv ?_; rw [ellipticalPhi_def] at hphi
  rw [show deriv g q = -((n : ℝ) / (2 * q)) * g q by rw [← hphi]; field_simp [hq.ne', hg0],
    Real.rpow_sub_one hq.ne']; field_simp [hq.ne']; ring
/-- Any differentiable nonvanishing $g$ with $q \varphi(q) = n$ satisfies $g(q) = g(1) q^{-n/2}$. -/
theorem eq_mul_rpow_neg_half_of_mul_ellipticalPhi_eq {n : ℕ} {g : ℝ → ℝ}
    (hg0 : ∀ q > 0, g q ≠ 0) (hgd : DifferentiableOn ℝ g (Set.Ioi (0 : ℝ)))
    (hphi : ∀ q > 0, q * ellipticalPhi g q = (n : ℝ)) {q : ℝ} (hq : 0 < q) :
    g q = g 1 * q ^ (-((n : ℝ) / 2)) := by
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ ((n : ℝ) / 2) * g x) 0 t :=
    fun t ht ↦ hasDerivAt_rpow_half_mul_zero_of_mul_ellipticalPhi_eq ht (hg0 t ht)
      (hgd.differentiableAt (isOpen_Ioi.mem_nhds ht)) (hphi t ht)
  have hconst : q ^ ((n : ℝ) / 2) * g q = g 1 := by
    simpa [Real.one_rpow] using isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hF t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hF t ht).deriv) hq one_pos
  rw [← hconst, mul_assoc, mul_comm (g q), ← mul_assoc, ← Real.rpow_add hq, add_neg_cancel,
    Real.rpow_zero, one_mul]
/-- **Non-attainability of the Result 3(i) lower bound**. -/
theorem not_integrableOn_rpow_of_mul_ellipticalPhi_eq {n : ℕ} {g : ℝ → ℝ}
    (hg_pos : ∀ q > 0, 0 < g q) (hgd : DifferentiableOn ℝ g (Set.Ioi (0 : ℝ)))
    (hphi : ∀ q > 0, q * ellipticalPhi g q = (n : ℝ)) :
    ¬ IntegrableOn (fun q : ℝ ↦ q ^ ((n : ℝ) / 2 - 1) * g q) (Set.Ioi (0 : ℝ)) := fun hint ↦
  not_integrableOn_Ioi_rpow (-1 : ℝ) <| IntegrableOn.congr_fun (hint.const_mul (g 1)⁻¹)
    (fun q hq ↦ by rw [eq_mul_rpow_neg_half_of_mul_ellipticalPhi_eq (fun t ht ↦ (hg_pos t ht).ne')
        hgd hphi hq, show (g 1)⁻¹ * (q ^ ((n : ℝ) / 2 - 1) * (g 1 * q ^ (-((n : ℝ) / 2)))) =
        ((g 1)⁻¹ * g 1) * (q ^ ((n : ℝ) / 2 - 1) * q ^ (-((n : ℝ) / 2))) by ring,
      inv_mul_cancel₀ (hg_pos 1 one_pos).ne', one_mul, ← Real.rpow_add hq,
      show (n : ℝ) / 2 - 1 + -((n : ℝ) / 2) = -1 by ring]) measurableSet_Ioi

/-- Scale parameter $c_{n,s}$ of the generalized Gaussian density generator. -/
def genGaussianC (n : ℕ) (s : ℝ) : ℝ :=
  (Real.Gamma (((n : ℝ) + 2) / (2 * s)) / ((n : ℝ) * Real.Gamma ((n : ℝ) / (2 * s)))) ^ s
/-- Definitional expansion of `genGaussianC`. -/
theorem genGaussianC_def (n : ℕ) (s : ℝ) : genGaussianC n s = (Real.Gamma (((n : ℝ) + 2) /
    (2 * s)) / ((n : ℝ) * Real.Gamma ((n : ℝ) / (2 * s)))) ^ s := by rfl
/-- Normalizing amplitude $b_{n,s}$ of the generalized Gaussian density generator. -/
def genGaussianB (n : ℕ) (s : ℝ) : ℝ :=
  s * ellipticalDelta n * (genGaussianC n s) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s))
/-- Definitional expansion of `genGaussianB`. -/
theorem genGaussianB_def (n : ℕ) (s : ℝ) : genGaussianB n s = s * ellipticalDelta n *
    (genGaussianC n s) ^ ((n : ℝ) / (2 * s)) / Real.Gamma ((n : ℝ) / (2 * s)) := by rfl
/-- Generalized Gaussian density generator $g_{n,s}(t) = b_{n,s} e^{-c_{n,s} t^s}$. -/
def genGaussianGenerator (n : ℕ) (s : ℝ) (t : ℝ) : ℝ :=
  genGaussianB n s * Real.exp (-genGaussianC n s * t ^ s)
/-- Definitional expansion of `genGaussianGenerator`. -/
theorem genGaussianGenerator_def (n : ℕ) (s : ℝ) (t : ℝ) :
    genGaussianGenerator n s t = genGaussianB n s * Real.exp (-genGaussianC n s * t ^ s) := by rfl
/-- Closed-form first Slepian–Bangs coefficient $a_{1,n} = \frac{n + 2s}{2(n + 2)}$. -/
def genGaussianA1 (n : ℕ) (s : ℝ) : ℝ := ((n : ℝ) + 2 * s) / (2 * ((n : ℝ) + 2))
/-- Definitional expansion of `genGaussianA1`. -/
theorem genGaussianA1_def (n : ℕ) (s : ℝ) :
    genGaussianA1 n s = ((n : ℝ) + 2 * s) / (2 * ((n : ℝ) + 2)) := by rfl
/-- Closed-form second Slepian–Bangs coefficient $a_{2,n} = -\frac{1 - s}{2(n + 2)}$. -/
def genGaussianA2 (n : ℕ) (s : ℝ) : ℝ := -(1 - s) / (2 * ((n : ℝ) + 2))
/-- Definitional expansion of `genGaussianA2`. -/
theorem genGaussianA2_def (n : ℕ) (s : ℝ) :
    genGaussianA2 n s = -(1 - s) / (2 * ((n : ℝ) + 2)) := by rfl

section GenGaussian
variable {n : ℕ} {s : ℝ}
/-- Positivity of $c_{n,s}$ for $n > 0$ and $s > 0$. -/
theorem genGaussianC_pos (hn : 0 < n) (hs : 0 < s) : 0 < genGaussianC n s := by
  rw [genGaussianC_def]; exact Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Nat.cast_pos.mpr hn) (Real.Gamma_pos_of_pos (by positivity)))) s
/-- Positivity of $b_{n,s}$ for $n > 0$ and $s > 0$. -/
theorem genGaussianB_pos (hn : 0 < n) (hs : 0 < s) : 0 < genGaussianB n s := by
  have := ellipticalDelta_pos hn; have := genGaussianC_pos hn hs
  have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / (2 * s))
  rw [genGaussianB_def]; positivity
/-- Positivity of $g_{n,s}(t)$ for $n > 0$ and $s > 0$. -/
theorem genGaussianGenerator_pos (hn : 0 < n) (hs : 0 < s) (t : ℝ) :
    0 < genGaussianGenerator n s t := mul_pos (genGaussianB_pos hn hs) (Real.exp_pos _)
/-- Derivative of `genGaussianGenerator n s` at $t > 0$. -/
theorem hasDerivAt_genGaussianGenerator {t : ℝ} (ht : 0 < t) :
    HasDerivAt (genGaussianGenerator n s)
      (-s * genGaussianC n s * t ^ (s - 1) * genGaussianGenerator n s t) t := by
  rw [show genGaussianGenerator n s = fun x ↦ genGaussianB n s * Real.exp (-genGaussianC n s *
      x ^ s) from funext (genGaussianGenerator_def n s)]
  exact (((Real.hasDerivAt_rpow_const (p := s) (Or.inl ht.ne')).const_mul
    (-genGaussianC n s)).exp.const_mul (genGaussianB n s)).congr_deriv (by ring)
/-- `deriv (genGaussianGenerator n s) t` for $t > 0$. -/
theorem deriv_genGaussianGenerator {t : ℝ} (ht : 0 < t) :
    deriv (genGaussianGenerator n s) t =
      -s * genGaussianC n s * t ^ (s - 1) * genGaussianGenerator n s t :=
  (hasDerivAt_genGaussianGenerator ht).deriv
/-- Score generator $\varphi(t) = 2 s c_{n,s} t^{s - 1}$ of $g_{n,s}$ for $n, s, t > 0$. -/
theorem ellipticalPhi_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    ellipticalPhi (genGaussianGenerator n s) t = 2 * s * genGaussianC n s * t ^ (s - 1) := by
  rw [ellipticalPhi_def, deriv_genGaussianGenerator ht, ← mul_assoc,
    mul_div_cancel_right₀ _ (genGaussianGenerator_pos hn hs t).ne']; ring
/-- For $n, s, t > 0$, $t \varphi(t) = 2 s c_{n,s} t^s$ for $g_{n,s}$. -/
theorem mul_ellipticalPhi_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    t * ellipticalPhi (genGaussianGenerator n s) t = 2 * s * genGaussianC n s * t ^ s := by
  rw [ellipticalPhi_genGaussianGenerator hn hs ht, Real.rpow_sub_one ht.ne']; field_simp [ht.ne']
/-- Gamma recurrence identity deriving the second radial score moment $n(n + 2s)$. -/
theorem genGaussian_gamma_moment_identity (hn : 0 < n) (hs : 0 < s) :
    4 * s ^ 2 * (genGaussianC n s) ^ 2 * ((genGaussianC n s) ^ (-2 : ℝ) *
        (Real.Gamma ((n : ℝ) / (2 * s) + 2) / Real.Gamma ((n : ℝ) / (2 * s)))) =
      (n : ℝ) * ((n : ℝ) + 2 * s) := by
  have hc := genGaussianC_pos hn hs; have harg : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
  have hG : Real.Gamma ((n : ℝ) / (2 * s) + 2) =
      ((n : ℝ) / (2 * s) + 1) * ((n : ℝ) / (2 * s)) * Real.Gamma ((n : ℝ) / (2 * s)) := by
    rw [show (n : ℝ) / (2 * s) + 2 = ((n : ℝ) / (2 * s) + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one harg.ne', ← mul_assoc]
  rw [hG, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos harg).ne',
    Real.rpow_neg hc.le 2, Real.rpow_two]; field_simp [hs.ne', hc.ne']; ring
/-- Algebraic relation $\frac{1}{2}\frac{n(n + 2s)}{n(n + 2)} = \mathrm{genGaussianA1}\ n\ s$. -/
theorem genGaussianA1_eq_of_moment (hn : 0 < n) (s : ℝ) :
    (2⁻¹ : ℝ) * ((n : ℝ) * ((n : ℝ) + 2 * s)) / ((n : ℝ) * ((n : ℝ) + 2)) = genGaussianA1 n s := by
  rw [genGaussianA1_def]
  field_simp [Nat.cast_ne_zero.mpr hn.ne', show (n : ℝ) + 2 ≠ 0 by positivity]
/-- Relation $\frac{1}{4}(2\,\mathrm{genGaussianA1}\ n\ s - 1) = \mathrm{genGaussianA2}\ n\ s$. -/
theorem genGaussianA2_eq_of_genGaussianA1 (n : ℕ) (s : ℝ) :
    (4⁻¹ : ℝ) * (2 * genGaussianA1 n s - 1) = genGaussianA2 n s := by
  rw [genGaussianA1_def, genGaussianA2_def]; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
/-- General radial moment formula for the generalized Gaussian density generator. -/
theorem integral_rpow_add_mul_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) {k : ℝ} (hk : 0 ≤ k) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ ((n : ℝ) / 2 + k * s - 1) * genGaussianGenerator n s q =
      ellipticalDelta n * (genGaussianC n s) ^ (-k) *
        (Real.Gamma ((n : ℝ) / (2 * s) + k) / Real.Gamma ((n : ℝ) / (2 * s))) := by
  have hc := genGaussianC_pos hn hs; have hpos : (0 : ℝ) < (n : ℝ) / 2 + k * s := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦ genGaussianB n s *
        (q ^ ((n : ℝ) / 2 + k * s - 1) * Real.exp (-genGaussianC n s * q ^ s)))
        (fun _ _ ↦ by dsimp only; rw [genGaussianGenerator_def]; ring), integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow hs (by linarith) hc, genGaussianB_def,
    show ((n : ℝ) / 2 + k * s - 1 + 1) / s = (n : ℝ) / (2 * s) + k by field_simp [hs.ne']; ring,
    show -((n : ℝ) / 2 + k * s - 1 + 1) / s = -((n : ℝ) / (2 * s)) + -k by
      field_simp [hs.ne']; ring, Real.rpow_add hc, Real.rpow_neg hc.le ((n : ℝ) / (2 * s))]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hc ((n : ℝ) / (2 * s))).ne']
/-- Radial moment $\int_0^\infty q^{k s} p_{\mathcal{Q}}(q)\,dq$ for $g_{n,s}$. -/
theorem integral_rpow_mul_radialPDF_genGaussianGenerator (hn : 0 < n) (hs : 0 < s)
    {k : ℝ} (hk : 0 ≤ k) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ (k * s) * radialPDF n (genGaussianGenerator n s) q =
      (genGaussianC n s) ^ (-k) *
        (Real.Gamma ((n : ℝ) / (2 * s) + k) / Real.Gamma ((n : ℝ) / (2 * s))) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦ (ellipticalDelta n)⁻¹ *
      (q ^ ((n : ℝ) / 2 + k * s - 1) * genGaussianGenerator n s q)) (fun q hq ↦ by
      dsimp only; rw [radialPDF_of_pos hq, show (n : ℝ) / 2 + k * s - 1 = k * s +
        ((n : ℝ) / 2 - 1) by ring, Real.rpow_add hq]; ring), integral_const_mul,
    integral_rpow_add_mul_genGaussianGenerator hn hs hk, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (ellipticalDelta_ne_zero hn), one_mul]
/-- Normalizing constraint $\int_0^\infty t^{n/2 - 1} g_{n,s}(t)\,dt = \delta_n$. -/
theorem integral_rpow_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) / 2 - 1) * genGaussianGenerator n s t =
      ellipticalDelta n := by
  simpa [div_self (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / (2 * s))).ne'] using
    integral_rpow_add_mul_genGaussianGenerator hn hs (le_refl (0 : ℝ))
/-- The radial density of $g_{n,s}$ integrates to $1$ on $(0, \infty)$ for $n, s > 0$. -/
theorem integral_radialPDF_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) :
    ∫ q in Set.Ioi (0 : ℝ), radialPDF n (genGaussianGenerator n s) q = 1 :=
  (integral_radialPDF_eq_one_iff hn _).mpr (integral_rpow_genGaussianGenerator hn hs)
/-- Unit-covariance radial moment $\mathrm{E}[\mathcal{Q}] = n$ for $g_{n,s}$. -/
theorem integral_mul_radialPDF_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) :
    ∫ q in Set.Ioi (0 : ℝ), q * radialPDF n (genGaussianGenerator n s) q = (n : ℝ) := by
  have h := integral_rpow_mul_radialPDF_genGaussianGenerator hn hs (k := 1 / s) (by positivity)
  rw [one_div_mul_cancel hs.ne'] at h
  have h1 : 0 < Real.Gamma (((n : ℝ) + 2) / (2 * s)) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((n : ℝ) / (2 * s)) := Real.Gamma_pos_of_pos (by positivity)
  have hb : 0 < Real.Gamma (((n : ℝ) + 2) / (2 * s)) / ((n : ℝ) * Real.Gamma ((n : ℝ) / (2 * s)))
    := div_pos h1 (mul_pos (Nat.cast_pos.mpr hn) h2)
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦ q ^ (1 : ℝ) *
      radialPDF n (genGaussianGenerator n s) q) (fun _ _ ↦ by dsimp only; rw [Real.rpow_one]),
    h, genGaussianC_def, ← Real.rpow_mul hb.le, mul_neg, mul_one_div_cancel hs.ne',
    Real.rpow_neg_one, inv_div, show (n : ℝ) / (2 * s) + 1 / s = ((n : ℝ) + 2) / (2 * s) by
      field_simp [hs.ne']]; field_simp [h1.ne', h2.ne']
/-- Score moment identity $\mathrm{E}[\mathcal{Q}\varphi(\mathcal{Q})] = n$ for $g_{n,s}$. -/
theorem integral_score_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) :
    ∫ q in Set.Ioi (0 : ℝ), (q * ellipticalPhi (genGaussianGenerator n s) q) *
      radialPDF n (genGaussianGenerator n s) q = (n : ℝ) := by
  have h := integral_rpow_mul_radialPDF_genGaussianGenerator hn hs (k := 1) zero_le_one
  rw [one_mul] at h; have harg : (0 : ℝ) < (n : ℝ) / (2 * s) := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦ (2 * s * genGaussianC n s) *
      (q ^ s * radialPDF n (genGaussianGenerator n s) q)) (fun q hq ↦ by
      dsimp only; rw [mul_ellipticalPhi_genGaussianGenerator hn hs hq]; ring), integral_const_mul,
    h, Real.rpow_neg_one, Real.Gamma_add_one harg.ne', mul_div_cancel_right₀ _
      (Real.Gamma_pos_of_pos harg).ne']; field_simp [(genGaussianC_pos hn hs).ne', hs.ne']
/-- Second score moment $\mathrm{E}[\mathcal{Q}^2\varphi^2(\mathcal{Q})] = n(n + 2s)$. -/
theorem integral_sq_score_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) :
    ∫ q in Set.Ioi (0 : ℝ), q ^ 2 * (ellipticalPhi (genGaussianGenerator n s) q) ^ 2 *
      radialPDF n (genGaussianGenerator n s) q = (n : ℝ) * ((n : ℝ) + 2 * s) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun q : ℝ ↦ (4 * s ^ 2 * (genGaussianC n s) ^ 2)
      * (q ^ (2 * s) * radialPDF n (genGaussianGenerator n s) q)) (fun q hq ↦ by
      dsimp only; rw [show q ^ 2 * (ellipticalPhi (genGaussianGenerator n s) q) ^ 2 = (q *
        ellipticalPhi (genGaussianGenerator n s) q) ^ 2 by ring,
        mul_ellipticalPhi_genGaussianGenerator hn hs hq, mul_pow, ← Real.rpow_two (q ^ s),
        ← Real.rpow_mul hq.le, mul_comm s 2]; ring), integral_const_mul,
    integral_rpow_mul_radialPDF_genGaussianGenerator hn hs zero_le_two,
    genGaussian_gamma_moment_identity hn hs]
/-- For $n, s > 0$, `ellipticalA1 n (genGaussianGenerator n s) = genGaussianA1 n s`. -/
@[simp, grind =] theorem ellipticalA1_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) :
    ellipticalA1 n (genGaussianGenerator n s) = genGaussianA1 n s := by
  rw [ellipticalA1_def, integral_sq_score_genGaussianGenerator hn hs, genGaussianA1_eq_of_moment hn]
/-- For $n, s > 0$, `ellipticalA2 n (genGaussianGenerator n s) = genGaussianA2 n s`. -/
@[simp, grind =] theorem ellipticalA2_genGaussianGenerator (hn : 0 < n) (hs : 0 < s) :
    ellipticalA2 n (genGaussianGenerator n s) = genGaussianA2 n s := by
  rw [ellipticalA2_def, ellipticalA1_genGaussianGenerator hn hs, genGaussianA2_eq_of_genGaussianA1]

/-- The generalized Gaussian generator $g_{n,s}$ is a valid `RegularEllipticalGenerator n`. -/
def genGaussianRegularGenerator (hn : 0 < n) (hs : 0 < s) : RegularEllipticalGenerator n where
  g := genGaussianGenerator n s; n_pos := hn; g_pos := fun q _ ↦ genGaussianGenerator_pos hn hs q
  differentiableOn_g := fun _ hq ↦
    (hasDerivAt_genGaussianGenerator hq).differentiableAt.differentiableWithinAt
  integrable_radialPDF :=
    .of_integral_ne_zero (by rw [integral_radialPDF_genGaussianGenerator hn hs]; exact one_ne_zero)
  integral_radialPDF := integral_radialPDF_genGaussianGenerator hn hs
  integrable_mul_radialPDF := .of_integral_ne_zero
    (by rw [integral_mul_radialPDF_genGaussianGenerator hn hs]; exact Nat.cast_ne_zero.mpr hn.ne')
  integral_mul_radialPDF := integral_mul_radialPDF_genGaussianGenerator hn hs
  integrable_deriv_rpow := integrable_deriv_rpow_of_score hn
    (fun q _ ↦ (genGaussianGenerator_pos hn hs q).ne') (.of_integral_ne_zero
      (by rw [integral_score_genGaussianGenerator hn hs]; exact Nat.cast_ne_zero.mpr hn.ne'))
  tendsto_rpow_half_mul_zero := by
    have hqs : Tendsto (fun q : ℝ ↦ q ^ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow hs.ne'] using (Real.continuousAt_rpow_const (0 : ℝ) s
        (Or.inr hs.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [genGaussianGenerator_def] using (tendsto_rpow_half_nhdsGT_zero hn).mul
      ((Real.continuous_exp.continuousAt.tendsto.comp
        (hqs.const_mul (-genGaussianC n s))).const_mul (genGaussianB n s))
  tendsto_rpow_half_mul_atTop := by
    have hsmul := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / (2 * s))
      (genGaussianC n s) (genGaussianC_pos hn hs)).comp (tendsto_rpow_atTop hs)).const_mul
      (genGaussianB n s)
    rw [mul_zero] at hsmul; refine hsmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    simp only [Function.comp_apply, genGaussianGenerator_def]
    rw [← Real.rpow_mul hq.le, show s * ((n : ℝ) / (2 * s)) = (n : ℝ) / 2 by field_simp [hs.ne']]
    ring
  integrable_sq_score :=
    .of_integral_ne_zero (by rw [integral_sq_score_genGaussianGenerator hn hs]; positivity)

/-- Underlying generator function of `genGaussianRegularGenerator`. -/
@[simp] theorem genGaussianRegularGenerator_g (hn : 0 < n) (hs : 0 < s) :
    (genGaussianRegularGenerator hn hs).g = genGaussianGenerator n s := by rfl

/-- At $s = 1$, $c_{n,1} = 1/2$ for $n > 0$. -/
@[simp, grind =] theorem genGaussianC_one (hn : 0 < n) : genGaussianC n 1 = 1 / 2 := by
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  rw [genGaussianC_def, mul_one, Real.rpow_one, show ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 by ring,
    Real.Gamma_add_one hn2.ne']
  field_simp [Nat.cast_ne_zero.mpr hn.ne', (Real.Gamma_pos_of_pos hn2).ne']
/-- At $s = 1$, $b_{n,1} = (2\pi)^{-n/2}$ for $n > 0$. -/
@[simp, grind =] theorem genGaussianB_one (hn : 0 < n) :
    genGaussianB n 1 = (2 * Real.pi) ^ (-((n : ℝ) / 2)) := by
  have hΓ0 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [genGaussianB_def, genGaussianC_one hn, one_mul, mul_one, ellipticalDelta_def,
    one_div, Real.inv_rpow zero_le_two, Real.rpow_neg (by positivity),
    Real.mul_rpow zero_le_two Real.pi_pos.le, mul_inv]
  field_simp [hΓ0, (Real.rpow_pos_of_pos Real.pi_pos _).ne',
    (Real.rpow_pos_of_pos zero_lt_two _).ne']
/-- At $s = 1$, $g_{n,1}(t) = g_{\mathrm{Gaus},n}(t)$ for $n > 0$. -/
theorem genGaussianGenerator_one (hn : 0 < n) (t : ℝ) :
    genGaussianGenerator n 1 t = gaussianGenerator n t := by
  rw [genGaussianGenerator_def, gaussianGenerator_def, genGaussianB_one hn, genGaussianC_one hn,
    Real.rpow_one]; ring_nf
end GenGaussian

/-- At $s = 1$, `genGaussianA1 n 1 = 1 / 2` (Gaussian case). -/
@[simp, grind =] theorem genGaussianA1_one (n : ℕ) : genGaussianA1 n 1 = 1 / 2 := by
  rw [genGaussianA1_def, mul_one]; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
/-- At $s = 1$, `genGaussianA2 n 1 = 0` (Gaussian case). -/
@[simp, grind =] theorem genGaussianA2_one (n : ℕ) : genGaussianA2 n 1 = 0 := by
  rw [genGaussianA2_def, sub_self, neg_zero, zero_div]
/-- **Result 3(i) asymptotic attainment for $a_{1,n}$** as $s \to 0$. -/
theorem tendsto_genGaussianA1_zero (n : ℕ) :
    Tendsto (genGaussianA1 n) (𝓝 0) (𝓝 ((n : ℝ) / (2 * ((n : ℝ) + 2)))) := by
  simpa [genGaussianA1_def] using (show Continuous (genGaussianA1 n) by
    rw [show genGaussianA1 n = fun s ↦ ((n : ℝ) + 2 * s) / (2 * ((n : ℝ) + 2)) from
      funext (genGaussianA1_def n)]; fun_prop).tendsto 0
/-- **Result 3(i) asymptotic attainment for $a_{2,n}$** as $s \to 0$. -/
theorem tendsto_genGaussianA2_zero (n : ℕ) :
    Tendsto (genGaussianA2 n) (𝓝 0) (𝓝 (-1 / (2 * ((n : ℝ) + 2)))) := by
  simpa [genGaussianA2_def] using (show Continuous (genGaussianA2 n) by
    rw [show genGaussianA2 n = fun s ↦ -(1 - s) / (2 * ((n : ℝ) + 2)) from
      funext (genGaussianA2_def n)]; fun_prop).tendsto 0

section InfFIM
variable {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
/-- Limiting infimum covariance FIM block as $s \to 0^+$. -/
def ellipticalFIM22Inf (n : ℕ) (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ) : Matrix q₂ q₂ ℝ :=
  ellipticalFIM22OfCoeffs ((n : ℝ) / (2 * ((n : ℝ) + 2))) (-1 / (2 * ((n : ℝ) + 2))) dvecS S
/-- Algebraic decomposition of $[\mathbf{I}(\boldsymbol{\theta})]_{(2,2)} - \mathbf{I}_{\inf}$. -/
theorem ellipticalFIM22OfCoeffs_sub_inf (n : ℕ) (a₁ : ℝ) (dvecS : Matrix (ι × ι) q₂ ℝ)
    (S : Matrix ι ι ℝ) : ellipticalFIM22OfCoeffs a₁ ((4⁻¹ : ℝ) * (2 * a₁ - 1)) dvecS S -
      ellipticalFIM22Inf n dvecS S = (a₁ - (n : ℝ) / (2 * ((n : ℝ) + 2))) •
        (covBasisM1 dvecS S + (2⁻¹ : ℝ) • covBasisM2 dvecS S) := by
  ext i j; simp only [ellipticalFIM22Inf, ellipticalFIM22OfCoeffs_def, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
/-- **Result 3(i) FIM Loewner lower bound**. -/
theorem posSemidef_ellipticalFIM22_sub_inf {n : ℕ} (G : RegularEllipticalGenerator n)
    (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (ellipticalFIM22 n G.g dvecS S - ellipticalFIM22Inf n dvecS S).PosSemidef := by
  rw [ellipticalFIM22_eq_ofCoeffs, ellipticalA2_def,
    ellipticalFIM22OfCoeffs_sub_inf n (ellipticalA1 n G.g) dvecS S]
  exact ((posSemidef_covBasisM1 dvecS hS).add ((posSemidef_covBasisM2 dvecS S).smul
    (by norm_num : (0 : ℝ) ≤ 2⁻¹))).smul (sub_nonneg.mpr (le_ellipticalA1 G))
/-- **Loewner order reversal under matrix inversion** for positive-definite matrices. -/
theorem posSemidef_inv_sub_inv [Fintype q₂] [DecidableEq q₂]
    {A B : Matrix q₂ q₂ ℝ} (hA : A.PosDef) (hBA : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef :=
  posSemidef_inv_sub_inv_of_posDef hA hBA
/-- **Strict Loewner order reversal under matrix inversion**. -/
theorem posDef_inv_sub_inv [Fintype q₂] [DecidableEq q₂]
    {A B : Matrix q₂ q₂ ℝ} (hA : A.PosDef) (hBA : (B - A).PosDef) : (A⁻¹ - B⁻¹).PosDef := by
  have hB := posDef_of_posDef_of_posSemidef_sub hA hBA.posSemidef
  have hAu := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hBu := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  rw [show A⁻¹ - B⁻¹ = B⁻¹ᴴ * ((B - A) + (B - A)ᴴ * A⁻¹ * (B - A)) * B⁻¹ by
    rw [hB.inv.isHermitian.eq, hBA.isHermitian.eq]
    calc A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul,
          Matrix.nonsing_inv_mul B hBu, Matrix.one_mul, Matrix.mul_assoc B⁻¹ A A⁻¹,
          Matrix.mul_nonsing_inv A hAu, Matrix.mul_one]
      _ = B⁻¹ * (B - A) * (A⁻¹ * B) * B⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBu, Matrix.mul_one]
      _ = B⁻¹ * ((B - A) + (B - A) * A⁻¹ * (B - A)) * B⁻¹ := by
          rw [show A⁻¹ * B = 1 + A⁻¹ * (B - A) by
            rw [Matrix.mul_sub, Matrix.nonsing_inv_mul A hAu]; abel]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]]
  exact (hBA.add_posSemidef (hA.inv.posSemidef.conjTranspose_mul_mul_same
    (B - A))).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hB.inv.isUnit)
/-- **Result 3(i) CRB Loewner upper bound**. -/
theorem posSemidef_inv_ellipticalFIM22Inf_sub_inv [Fintype q₂] [DecidableEq q₂] {n : ℕ}
    (G : RegularEllipticalGenerator n) (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hInf : (ellipticalFIM22Inf n dvecS S).PosDef) :
    ((ellipticalFIM22Inf n dvecS S)⁻¹ - (ellipticalFIM22 n G.g dvecS S)⁻¹).PosSemidef :=
  posSemidef_inv_sub_inv hInf (posSemidef_ellipticalFIM22_sub_inf G dvecS hS)
/-- **Result 3(i) strict FIM gap** between the Gaussian FIM and `ellipticalFIM22Inf`. -/
theorem posDef_gaussianFIM22_sub_inf [Fintype q₂] {n : ℕ} (hn : 0 < n) (dvecS : Matrix (ι × ι) q₂ ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hd : Function.Injective dvecS.mulVec) :
    (ellipticalFIM22 n (gaussianGenerator n) dvecS S - ellipticalFIM22Inf n dvecS S).PosDef := by
  rw [ellipticalFIM22_eq_ofCoeffs, ellipticalA2_def,
    ellipticalFIM22OfCoeffs_sub_inf n (ellipticalA1 n (gaussianGenerator n)) dvecS S]
  exact ((posDef_covBasisM1 dvecS hS hd).add_posSemidef ((posSemidef_covBasisM2 dvecS S).smul
    (by norm_num : (0 : ℝ) ≤ 2⁻¹))).smul (sub_pos.mpr (ellipticalA1_lowerBound_lt_gaussian hn))
/-- **Result 3(i) strict CRB dominance over the Gaussian covariance CRB**. -/
theorem posDef_inv_ellipticalFIM22Inf_sub_gaussian [Fintype q₂] [DecidableEq q₂] {n : ℕ}
    (hn : 0 < n) (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hd : Function.Injective dvecS.mulVec) (hInf : (ellipticalFIM22Inf n dvecS S).PosDef) :
    ((ellipticalFIM22Inf n dvecS S)⁻¹ - (ellipticalFIM22 n (gaussianGenerator n) dvecS S)⁻¹).PosDef
      := posDef_inv_sub_inv hInf (posDef_gaussianFIM22_sub_inf hn dvecS hS hd)
/-- **Result 3(i) matrix FIM convergence as $s \to 0^+$**. -/
theorem tendsto_ellipticalFIM22_genGaussian_zero {n : ℕ} (hn : 0 < n) (dvecS : Matrix (ι × ι) q₂ ℝ)
    (S : Matrix ι ι ℝ) : Tendsto (fun s : ℝ ↦ ellipticalFIM22 n (genGaussianGenerator n s) dvecS S)
      (𝓝[>] (0 : ℝ)) (𝓝 (ellipticalFIM22Inf n dvecS S)) := by
  have h1 := (tendsto_genGaussianA1_zero n).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h2 := (tendsto_genGaussianA2_zero n).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine (by simpa [ellipticalFIM22Inf, ellipticalFIM22OfCoeffs_def] using
    (h1.smul_const (covBasisM1 dvecS S)).add (h2.smul_const (covBasisM2 dvecS S)) :
    Tendsto (fun s : ℝ ↦ genGaussianA1 n s • covBasisM1 dvecS S + genGaussianA2 n s •
      covBasisM2 dvecS S) (𝓝[>] (0 : ℝ)) (𝓝 (ellipticalFIM22Inf n dvecS S))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [ellipticalFIM22_def, ellipticalA1_genGaussianGenerator hn hs,
    ellipticalA2_genGaussianGenerator hn hs]
/-- **Result 3(i) matrix CRB convergence as $s \to 0^+$**. -/
theorem tendsto_inv_ellipticalFIM22_genGaussian_zero [Fintype q₂] [DecidableEq q₂] {n : ℕ}
    (hn : 0 < n) (dvecS : Matrix (ι × ι) q₂ ℝ) (S : Matrix ι ι ℝ)
    (hInf : (ellipticalFIM22Inf n dvecS S).PosDef) :
    Tendsto (fun s : ℝ ↦ (ellipticalFIM22 n (genGaussianGenerator n s) dvecS S)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (ellipticalFIM22Inf n dvecS S)⁻¹) :=
  (show ContinuousAt (Inv.inv : Matrix q₂ q₂ ℝ → Matrix q₂ q₂ ℝ) (ellipticalFIM22Inf n dvecS S) by
    rw [show (Inv.inv : Matrix q₂ q₂ ℝ → Matrix q₂ q₂ ℝ) = fun M ↦ M.det⁻¹ • M.adjugate from
      funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact ((continuousAt_inv₀ hInf.det_pos.ne').comp continuous_id.matrix_det.continuousAt).smul
      continuous_id.matrix_adjugate.continuousAt).tendsto.comp
    (tendsto_ellipticalFIM22_genGaussian_zero hn dvecS S)
end InfFIM

/-- Non-degenerate intended-domain witness for Result 3(i) on `ι = Fin 2`, `q₂ = Fin 1`,
$\mathbf{\Sigma} = \mathbf{I}_2$, and $d\mathbf{\Sigma}/d\theta_2 = \mathrm{diag}(1, 0)$, verifying
`S.PosDef`, `Function.Injective dvecS.mulVec`, positive definiteness of `ellipticalFIM22Inf` and
Gaussian `ellipticalFIM22`, the strict Loewner gap over the Gaussian CRB, and Loewner dominance
for the $s = 1/2$ generalized Gaussian generator. -/
theorem exists_result3i_witness :
    ∃ (dS : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (dvecS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ)
      (S : Matrix (Fin 2) (Fin 2) ℝ)
      (G : RegularEllipticalGenerator 2),
      (∀ ij k, dvecS ij k = (dS k).vec ij) ∧
      (∀ k, (dS k).IsSymm) ∧
      S.PosDef ∧
      Function.Injective dvecS.mulVec ∧
      (ellipticalFIM22Inf 2 dvecS S).PosDef ∧
      (ellipticalFIM22 2 (gaussianGenerator 2) dvecS S).PosDef ∧
      (ellipticalFIM22 2 G.g dvecS S).PosDef ∧
      ((ellipticalFIM22Inf 2 dvecS S)⁻¹ -
        (ellipticalFIM22 2 (gaussianGenerator 2) dvecS S)⁻¹).PosDef ∧
      (ellipticalFIM22 2 G.g dvecS S - ellipticalFIM22Inf 2 dvecS S).PosSemidef ∧
      ((ellipticalFIM22Inf 2 dvecS S)⁻¹ - (ellipticalFIM22 2 G.g dvecS S)⁻¹).PosSemidef ∧
      (ellipticalFIM22 2 G.g dvecS S)⁻¹ ≤ (ellipticalFIM22Inf 2 dvecS S)⁻¹ ∧
      ((ellipticalFIM22 2 G.g dvecS S)⁻¹ -
        (ellipticalFIM22 2 (gaussianGenerator 2) dvecS S)⁻¹).PosDef := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let dS : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, (0 : ℝ)]
  let dvecS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun ij _ ↦ (Matrix.diagonal ![1, (0 : ℝ)]).vec ij
  let G : RegularEllipticalGenerator 2 :=
    genGaussianRegularGenerator (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hS : S.PosDef := Matrix.PosDef.one
  have hd : Function.Injective dvecS.mulVec := fun u v huv ↦ by
    ext k; fin_cases k
    simpa [dvecS, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.vec] using
      congrFun huv (0, 0)
  have hSinv : S⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one _)
  have hM1 : covBasisM1 dvecS S = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covBasisM1_def, hSinv, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, dvecS, Matrix.of_apply, Matrix.vec,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]; norm_num
  have hM2 : covBasisM2 dvecS S = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covBasisM2_def, hSinv, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, dvecS, Matrix.of_apply, Matrix.vec, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply]; norm_num
  have hInf : (ellipticalFIM22Inf 2 dvecS S).PosDef := (show ellipticalFIM22Inf 2 dvecS S =
      (1 / 8 : ℝ) • 1 from by
    rw [ellipticalFIM22Inf, ellipticalFIM22OfCoeffs_def, hM1, hM2, ← add_smul]
    norm_num) ▸ Matrix.PosDef.one.smul (by norm_num)
  have hGaus_eq : ellipticalFIM22 2 (gaussianGenerator 2) dvecS S = (2⁻¹ : ℝ) • 1 := by
    rw [ellipticalFIM22_gaussianGenerator (by decide : 0 < 2) dvecS S, hM1]
  have hG_fim_semidef := posSemidef_ellipticalFIM22_sub_inf G dvecS hS
  have hG_fim := posDef_of_posDef_of_posSemidef_sub hInf hG_fim_semidef
  have hG_crb_semidef := posSemidef_inv_ellipticalFIM22Inf_sub_inv G dvecS hS hInf
  have hG_eq : ellipticalFIM22 2 G.g dvecS S = (5 / 16 : ℝ) • 1 := by
    change ellipticalFIM22 2 (genGaussianGenerator 2 (1 / 2)) dvecS S = (5 / 16 : ℝ) • 1
    rw [ellipticalFIM22_def, ellipticalA1_genGaussianGenerator (by decide : 0 < 2) (by norm_num),
      ellipticalA2_genGaussianGenerator (by decide : 0 < 2) (by norm_num), hM1, hM2, ← add_smul,
      genGaussianA1_def, genGaussianA2_def]; norm_num
  refine ⟨dS, dvecS, S, G, fun _ _ ↦ rfl, fun _ ↦ Matrix.isSymm_diagonal _, hS, hd, hInf,
    hGaus_eq ▸ Matrix.PosDef.one.smul (by norm_num), hG_fim,
    posDef_inv_ellipticalFIM22Inf_sub_gaussian (by decide : 0 < 2) dvecS hS hd hInf,
    hG_fim_semidef, hG_crb_semidef, (Matrix.le_iff).mpr hG_crb_semidef, posDef_inv_sub_inv hG_fim
      (by rw [hGaus_eq, hG_eq, ← sub_smul]; exact Matrix.PosDef.one.smul (by norm_num))⟩

/-! ### 4. Result 3(ii) and Fig. 1: univariate i.i.d. generalized Gaussian CRB and trichotomy -/

/-- For $n = 1$, $a_{1,1}(g_{1,s}) = \frac{1 + 2s}{6}$. -/
theorem genGaussianA1_one_dim (s : ℝ) : genGaussianA1 1 s = (1 + 2 * s) / 6 := by
  rw [genGaussianA1_def]; ring
/-- For $n = 1$, $a_{2,1}(g_{1,s}) = -\frac{1 - s}{6}$. -/
theorem genGaussianA2_one_dim (s : ℝ) : genGaussianA2 1 s = -(1 - s) / 6 := by
  rw [genGaussianA2_def]; ring
/-- For $n = 1$, $a_{1,1}(g_{1,s}) + a_{2,1}(g_{1,s}) = s / 2$. -/
@[grind =] theorem genGaussianA1_add_genGaussianA2_one_dim (s : ℝ) :
    genGaussianA1 1 s + genGaussianA2 1 s = s / 2 := by
  rw [genGaussianA1_one_dim, genGaussianA2_one_dim]; ring
/-- Fisher information $I(\sigma^2) = n \frac{s}{2\sigma^4}$ for $n$ i.i.d. observations. -/
def genGaussianIIDFI (n : ℕ) (σSq s : ℝ) : ℝ := (n : ℝ) * (s / (2 * σSq ^ 2))
/-- Definitional expansion of `genGaussianIIDFI`. -/
theorem genGaussianIIDFI_def (n : ℕ) (σSq s : ℝ) :
    genGaussianIIDFI n σSq s = (n : ℝ) * (s / (2 * σSq ^ 2)) := by rfl
/-- Cramér–Rao bound $\mathrm{CRB}(\sigma^2) = \frac{1}{n}\frac{2\sigma^4}{s}$ (Result 3(ii)). -/
def genGaussianIIDCRB (n : ℕ) (σSq s : ℝ) : ℝ := (1 / (n : ℝ)) * (2 * σSq ^ 2 / s)
/-- Definitional expansion of `genGaussianIIDCRB`. -/
theorem genGaussianIIDCRB_def (n : ℕ) (σSq s : ℝ) :
    genGaussianIIDCRB n σSq s = (1 / (n : ℝ)) * (2 * σSq ^ 2 / s) := by rfl
/-- The CRB is the reciprocal of the Fisher information `genGaussianIIDFI n σSq s`. -/
@[simp, grind =] theorem inv_genGaussianIIDFI (n : ℕ) (σSq s : ℝ) :
    (genGaussianIIDFI n σSq s)⁻¹ = genGaussianIIDCRB n σSq s := by
  rw [genGaussianIIDFI_def, genGaussianIIDCRB_def, mul_inv, one_div, inv_div]
/-- **Result 3(ii) exact Slepian–Bangs derivation for $n$ i.i.d. univariate observations**. -/
theorem ellipticalFIM22_iid_univariate_genGaussian (n : ℕ) {σSq s : ℝ} (hσ : σSq ≠ 0)
    (hs : 0 < s) : let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σSq
    let dvecS : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    (n • ellipticalFIM22 1 (genGaussianGenerator 1 s) dvecS S) 0 0 = genGaussianIIDFI n σSq s := by
  intro S dvecS
  have hSinv : S⁻¹ = Matrix.of fun _ _ ↦ σSq⁻¹ := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i; fin_cases j; simp [S, Matrix.mul_apply, mul_inv_cancel₀ hσ])
  rw [Matrix.smul_apply, nsmul_eq_mul, ellipticalFIM22_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ellipticalA1_genGaussianGenerator one_pos hs,
    ellipticalA2_genGaussianGenerator one_pos hs,
    show covBasisM1 dvecS S 0 0 = (σSq ^ 2)⁻¹ by
      simp [covBasisM1_def, dvecS, hSinv, Matrix.mul_apply, Matrix.kroneckerMap_apply, sq],
    show covBasisM2 dvecS S 0 0 = (σSq ^ 2)⁻¹ by simp [covBasisM2_def, dvecS, hSinv,
      Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type, flip, sq], ← add_mul,
    genGaussianA1_add_genGaussianA2_one_dim, genGaussianIIDFI_def]; field_simp [hσ]
/-- **Result 3(ii) unboundedness as $s \to 0^+$**. -/
theorem tendsto_genGaussianIIDCRB_zero {n : ℕ} (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq) :
    Tendsto (genGaussianIIDCRB n σSq) (𝓝[>] 0) Filter.atTop := by
  rw [show genGaussianIIDCRB n σSq = fun s : ℝ ↦ ((1 / (n : ℝ)) * (2 * σSq ^ 2)) * s⁻¹ from
    funext fun s ↦ by rw [genGaussianIIDCRB_def]; ring]
  exact Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
/-- **Result 3(ii) unboundedness witness**: for every $n > 0$, $\sigma^2 > 0$, and $M \in
\mathbb{R}$, there exists $s > 0$ such that $M < \mathrm{CRB}(\sigma^2)$. -/
theorem exists_genGaussianIIDCRB_gt {n : ℕ} (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq) (M : ℝ) :
    ∃ s > 0, M < genGaussianIIDCRB n σSq s := by
  have h_ev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), M < genGaussianIIDCRB n σSq s :=
    (tendsto_genGaussianIIDCRB_zero hn hσ).eventually (eventually_gt_atTop M)
  rcases (h_ev.and self_mem_nhdsWithin).exists with ⟨s, hs_gt, hs_pos⟩
  exact ⟨s, hs_pos, hs_gt⟩
/-- Normalized Fig. 1 curve: $n\,\mathrm{CRB}(\sigma^2)/\sigma^4 = 2/s$. -/
theorem mul_genGaussianIIDCRB_div_sq {n : ℕ} (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq) (s : ℝ) :
    (n : ℝ) * genGaussianIIDCRB n σSq s / σSq ^ 2 = 2 / s := by
  rw [genGaussianIIDCRB_def]; field_simp [Nat.cast_ne_zero.mpr hn.ne', hσ.ne']
/-- **Fig. 1 trichotomy ($0 < s < 1$)**: heavy-tailed CRB strictly exceeds $2\sigma^4 / n$. -/
theorem lt_genGaussianIIDCRB_of_lt_one {n : ℕ} (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 2 * σSq ^ 2 / (n : ℝ) < genGaussianIIDCRB n σSq s :=
  (lt_mul_of_one_lt_right (by positivity) (one_lt_inv₀ hs0 |>.mpr hs1)).trans_eq
    (by rw [genGaussianIIDCRB_def]; ring)
/-- **Fig. 1 trichotomy ($s = 1$, Gaussian case)**. -/
@[simp, grind =] theorem genGaussianIIDCRB_one (n : ℕ) (σSq : ℝ) :
    genGaussianIIDCRB n σSq 1 = 2 * σSq ^ 2 / (n : ℝ) := by rw [genGaussianIIDCRB_def]; ring
/-- **Fig. 1 trichotomy ($s > 1$)**: light-tailed CRB is strictly smaller than $2\sigma^4 / n$. -/
theorem genGaussianIIDCRB_lt_of_one_lt {n : ℕ} (hn : 0 < n) {σSq : ℝ} (hσ : 0 < σSq)
    {s : ℝ} (hs1 : 1 < s) : genGaussianIIDCRB n σSq s < 2 * σSq ^ 2 / (n : ℝ) :=
  (mul_lt_of_lt_one_right (by positivity) (inv_lt_one_of_one_lt₀ hs1)).trans_eq'
    (by rw [genGaussianIIDCRB_def]; ring)

private lemma ellipticalFIM22Inf_quad_eq {ι q₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype q₂] (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : q₂ → ℝ) :
    let V : Matrix ι ι ℝ := Matrix.of fun i j ↦ (dvecS *ᵥ x) (j, i)
    let W : Matrix ι ι ℝ := Matrix.posDefInvSqrt S * V * Matrix.posDefInvSqrt S
    let n : ℝ := (Fintype.card ι : ℝ)
    2 * (n + 2) * (x ⬝ᵥ (ellipticalFIM22Inf (Fintype.card ι) dvecS S *ᵥ x)) =
      n * (∑ i : ι, ∑ j : ι, if i = j then 0 else (W i j) ^ 2) +
        (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι, (W i i - W j j) ^ 2 := by
  intro V W n; have hn2 : n + 2 ≠ 0 := by positivity
  let R : Matrix ι ι ℝ := Matrix.posDefInvSqrt S
  have hV : V.vec = dvecS *ᵥ x := rfl
  have hSinvT : S⁻¹ᵀ = S⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.inv.isHermitian.eq]
  have hM1 : x ⬝ᵥ (covBasisM1 dvecS S *ᵥ x) = ∑ i : ι, ∑ j : ι, (W i j) ^ 2 := by
    have hWT : Wᵀ = R * Vᵀ * R := by
      simp only [W, R, Matrix.transpose_mul, hS.isSymm_posDefInvSqrt.eq, Matrix.mul_assoc]
    rw [covBasisM1_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← hV, Matrix.kronecker_mulVec_vec, hSinvT, Matrix.vec_dotProduct_vec,
      ← hS.posDefInvSqrt_mul_self]
    have htr : (Vᵀ * (R * R * V * (R * R))).trace = (Wᵀ * W).trace := by
      rw [show Vᵀ * (R * R * V * (R * R)) =
        (Vᵀ * R * R * V * R) * R by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; rw [hWT]; congr 1; simp only [W, R, Matrix.mul_assoc]
    rw [htr, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      sq]; exact Finset.sum_comm
  have hM2 : x ⬝ᵥ (covBasisM2 dvecS S *ᵥ x) = (∑ i : ι, W i i) ^ 2 := by
    have hsq : V.vec ⬝ᵥ (Matrix.vecMulVec S⁻¹.vec S⁻¹.vec *ᵥ V.vec) =
        (S⁻¹.vec ⬝ᵥ V.vec) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [covBasisM2_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← hV, hsq, Matrix.vec_dotProduct_vec, hSinvT,
      ← hS.posDefInvSqrt_mul_self, Matrix.mul_assoc, Matrix.trace_mul_comm R (R * V)]; rfl
  have hbase : 2 * (n + 2) * (x ⬝ᵥ (ellipticalFIM22Inf (Fintype.card ι) dvecS S *ᵥ x)) =
      n * (∑ i : ι, ∑ j : ι, (W i j) ^ 2) - (∑ i : ι, W i i) ^ 2 := by
    rw [ellipticalFIM22Inf, ellipticalFIM22OfCoeffs_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hM1, hM2]
    change 2 * (n + 2) * (n / (2 * (n + 2)) * (∑ i : ι, ∑ j : ι, (W i j) ^ 2) +
      -1 / (2 * (n + 2)) * (∑ i : ι, W i i) ^ 2) = _; field_simp [hn2]; ring
  have hsplit : ∑ i : ι, ∑ j : ι, (W i j) ^ 2 =
      (∑ i : ι, (W i i) ^ 2) + ∑ i : ι, ∑ j : ι, if i = j then 0 else (W i j) ^ 2 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ∑ j : ι, (W i j) ^ 2 = ∑ j : ι, ((if i = j then (W i j) ^ 2 else 0) +
        if i = j then 0 else (W i j) ^ 2) from Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i (fun j ↦ (W i j) ^ 2)]; simp
  have hdiff : ∑ i : ι, ∑ j : ι, (W i i - W j j) ^ 2 =
      2 * (n * (∑ i : ι, (W i i) ^ 2) - (∑ i : ι, W i i) ^ 2) := by
    have hpt : ∑ i : ι, ∑ j : ι, (W i i - W j j) ^ 2 =
        ∑ i : ι, ∑ j : ι, ((W i i) ^ 2 + (W j j) ^ 2 - 2 * (W i i * W j j)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ i : ι, ∑ j : ι, 2 * (W i i * W j j)) = 2 * (∑ i : ι, W i i) ^ 2 := by
      simp only [← Finset.mul_sum, sq, Finset.sum_mul_sum]
    rw [hpt]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, h3, n]; rw [← Finset.mul_sum]; ring
  rw [hbase, hsplit, hdiff]; ring

/-- Exact positive-definiteness characterization of the infimum covariance FIM
`ellipticalFIM22Inf (Fintype.card ι) dvecS S`: it is positive definite iff `dvecS.mulVec` is
injective and `S.vec` does not lie in the range of `dvecS.mulVec` on nonzero vectors. -/
theorem posDef_ellipticalFIM22Inf_iff {ι q₂ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype q₂] (dvecS : Matrix (ι × ι) q₂ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (ellipticalFIM22Inf (Fintype.card ι) dvecS S).PosDef ↔
      Function.Injective dvecS.mulVec ∧
        ∀ (x : q₂ → ℝ) (c : ℝ), dvecS *ᵥ x = c • S.vec → x = 0 := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h2n_pos : 0 < 2 * (n + 2) := by positivity
  constructor
  · intro hInf
    have hnoS : ∀ (x : q₂ → ℝ) (c : ℝ), dvecS *ᵥ x = c • S.vec → x = 0 := fun x c hxc ↦ by
      let V : Matrix ι ι ℝ := Matrix.of fun i j ↦ (dvecS *ᵥ x) (j, i)
      let W : Matrix ι ι ℝ := Matrix.posDefInvSqrt S * V * Matrix.posDefInvSqrt S
      have hV : V = c • S := Matrix.vec_inj.mp (by rw [Matrix.vec_smul, ← hxc]; rfl)
      have hRS : S * Matrix.posDefInvSqrt S = Matrix.covSqrt S := by
        rw [← inv_mul_covSqrt_eq hS, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), Matrix.one_mul]
      have hW : W = c • (1 : Matrix ι ι ℝ) := by dsimp only [W]; rw [hV, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, hRS, hS.posDefInvSqrt_mul_covSqrt]
      have hq : 2 * (n + 2) * (x ⬝ᵥ (ellipticalFIM22Inf (Fintype.card ι) dvecS S *ᵥ x)) = 0 := by
        rw [ellipticalFIM22Inf_quad_eq dvecS hS x]
        have h1 (i j : ι) : (if i = j then 0 else (W i j) ^ 2) = 0 := by
          by_cases hij : i = j <;> simp [hij, hW]
        have h2 (i j : ι) : (W i i - W j j) ^ 2 = 0 := by simp [hW]
        change n * (∑ i : ι, ∑ j : ι, if i = j then 0 else (W i j) ^ 2) +
          (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι, (W i i - W j j) ^ 2 = 0; simp [h1, h2]
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hInf).2 hne
      rw [star_trivial, (mul_eq_zero.mp hq).resolve_left h2n_pos.ne'] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨fun x y hxy ↦ sub_eq_zero.mp (hnoS (x - y) 0 (by
      rw [Matrix.mulVec_sub, hxy, sub_self, zero_smul])), hnoS⟩
  · rintro ⟨_, hnoS⟩
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · simp only [ellipticalFIM22Inf, ellipticalFIM22OfCoeffs_def, Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, Matrix.transpose_smul,
        (isSymm_covBasisM1 dvecS hS).eq, (isSymm_covBasisM2 dvecS S).eq]
    · rw [star_trivial]
      let V : Matrix ι ι ℝ := Matrix.of fun i j ↦ (dvecS *ᵥ x) (j, i)
      let W : Matrix ι ι ℝ := Matrix.posDefInvSqrt S * V * Matrix.posDefInvSqrt S
      have hquad := ellipticalFIM22Inf_quad_eq dvecS hS x; dsimp only at hquad
      have ht1_nn : 0 ≤ n * (∑ i : ι, ∑ j : ι, if i = j then 0 else (W i j) ^ 2) := mul_nonneg
        hn_pos.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> positivity)
      have ht2_nn : 0 ≤ (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι, (W i i - W j j) ^ 2 := mul_nonneg
        (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right (hquad ▸ add_nonneg ht1_nn ht2_nn) h2n_pos)
        fun heq0 ↦ hx ?_
      have hsum0 : n * (∑ i : ι, ∑ j : ι, if i = j then 0 else (W i j) ^ 2) +
          (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι, (W i i - W j j) ^ 2 = 0 := by rw [← hquad, ← heq0, mul_zero]
      obtain ⟨h1_eq, h2_eq⟩ := (add_eq_zero_iff_of_nonneg ht1_nn ht2_nn).mp hsum0
      have hoff0 : ∀ i j : ι, i ≠ j → W i j = 0 := fun i j hij ↦ by
        simpa [hij] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by
          split_ifs <;> positivity).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity).mp ((mul_eq_zero.mp
              h1_eq).resolve_left hn_pos.ne') i (Finset.mem_univ i)) j (Finset.mem_univ j)
      have hdiag_eq : ∀ i j : ι, W i i = W j j := fun i j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
            ((mul_eq_zero.mp h2_eq).resolve_left (by norm_num)) i (Finset.mem_univ i)) j
          (Finset.mem_univ j)))
      obtain ⟨i₀⟩ := ‹Nonempty ι›; let c : ℝ := W i₀ i₀
      have hW : W = c • (1 : Matrix ι ι ℝ) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [c, hdiag_eq i i₀]
        · simp [hij, hoff0 i j hij]
      have hV : V = c • S := by
        rw [show V = Matrix.covSqrt S * W * Matrix.covSqrt S by
          simp only [W, Matrix.mul_assoc, hS.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mul], hW,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS.posSemidef.covSqrt_mul_self]
      exact hnoS x c (by rw [show dvecS *ᵥ x = V.vec from rfl, hV, Matrix.vec_smul])

/-- **Case-1 counterexample (`paper4.tex:501–503, 527`)**: when $\mathrm{vec}(\mathbf{\Sigma})$
lies in the range of $d\,\mathrm{vec}(\mathbf{\Sigma})/d\boldsymbol{\theta}_2$, every generalized
Gaussian FIM with $s > 0$ is positive definite with $\mathrm{CRB}(s) \to +\infty$ as $s \to 0^+$,
yet $\mathbf{I}_{\inf} = 0$ is singular. -/
theorem ellipticalFIM22Inf_fin_two_scale_counterexample :
    let dS : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let dvecS : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
      Matrix.of fun ij _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).vec ij
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ ij k, dvecS ij k = (dS k).vec ij) ∧ (∀ k, (dS k).IsSymm) ∧ S.PosDef ∧
      Function.Injective dvecS.mulVec ∧
      (∀ s > 0, (ellipticalFIM22 2 (genGaussianGenerator 2 s) dvecS S).PosDef) ∧
      Tendsto (fun s : ℝ ↦ (ellipticalFIM22 2 (genGaussianGenerator 2 s) dvecS S)⁻¹ 0 0)
        (𝓝[>] 0) Filter.atTop ∧
      ellipticalFIM22Inf 2 dvecS S = 0 ∧ ¬ (ellipticalFIM22Inf 2 dvecS S).PosDef := by
  intro dS dvecS S
  have hd : Function.Injective dvecS.mulVec := fun u v huv ↦ by
    ext k; fin_cases k
    simpa [dvecS, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.vec] using congrFun huv (0, 0)
  have hSinv : S⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one _)
  have hM1 : covBasisM1 dvecS S = (2 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covBasisM1_def, hSinv, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, dvecS, Matrix.of_apply, Matrix.vec,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]; norm_num
  have hM2 : covBasisM2 dvecS S = (4 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covBasisM2_def, hSinv, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, dvecS, Matrix.of_apply, Matrix.vec, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]; norm_num
  have hFIM : ∀ s > 0, ellipticalFIM22 2 (genGaussianGenerator 2 s) dvecS S = s • 1 := fun s hs ↦ by
    rw [ellipticalFIM22_def, ellipticalA1_genGaussianGenerator (by decide : 0 < 2) hs,
      ellipticalA2_genGaussianGenerator (by decide : 0 < 2) hs, hM1, hM2, smul_smul, smul_smul,
      ← add_smul, genGaussianA1_def, genGaussianA2_def]; congr 1; norm_num; ring
  have hInf0 : ellipticalFIM22Inf 2 dvecS S = 0 := by rw [ellipticalFIM22Inf,
    ellipticalFIM22OfCoeffs_def, hM1, hM2, smul_smul, smul_smul, ← add_smul]; norm_num
  refine ⟨fun _ _ ↦ rfl, fun _ ↦ Matrix.isSymm_one, Matrix.PosDef.one, hd,
    fun s hs ↦ (hFIM s hs) ▸ Matrix.PosDef.one.smul hs, ?_, hInf0, fun h ↦ by
      simpa [hInf0] using h.det_pos⟩
  refine tendsto_inv_nhdsGT_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hinv : (s • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = s⁻¹ • 1 := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hs.ne',
      one_smul])
  rw [hFIM s hs, hinv]; simp

/-- Univariate generalized Gaussian probability density (`paper4.tex`, lines 560–564) expressed
via `ellipticalPDF` and `genGaussianGenerator 1 s` for $\sigma > 0$ and $s > 0$. -/
theorem ellipticalPDF_iid_univariate_genGaussian_eq {m σ s x : ℝ} (hσ : 0 < σ) (_hs : 0 < s) :
    ellipticalPDF (fun _ : Fin 1 ↦ m) (Matrix.of fun _ _ ↦ σ ^ 2) (genGaussianGenerator 1 s)
        (fun _ ↦ x) =
      (genGaussianB 1 s / σ) * Real.exp (-genGaussianC 1 s * (((x - m) / σ) ^ 2) ^ s) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σ ^ 2
  have hSdet_rpow : S.det ^ (-(2⁻¹ : ℝ)) = σ⁻¹ := by
    rw [show S.det = σ ^ 2 by simp [S], ← Real.rpow_two σ, ← Real.rpow_mul hσ.le,
      show (2 : ℝ) * -(2⁻¹ : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hSinv : S⁻¹ = Matrix.of fun _ _ ↦ (σ ^ 2)⁻¹ := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i; fin_cases j; simp [S, Matrix.mul_apply, mul_inv_cancel₀ (pow_ne_zero 2
      hσ.ne')])
  have hquad : ((fun _ : Fin 1 ↦ x) - fun _ : Fin 1 ↦ m) ⬝ᵥ
      (S⁻¹ *ᵥ ((fun _ : Fin 1 ↦ x) - fun _ : Fin 1 ↦ m)) = ((x - m) / σ) ^ 2 := by
    simp [hSinv, Matrix.mulVec, dotProduct, div_pow]; ring
  rw [ellipticalPDF_apply, hSdet_rpow, hquad, genGaussianGenerator_def, div_eq_mul_inv]; ring

/-- When $m \le x$, the univariate generalized Gaussian density exponent simplifies to
$((x - m) / \sigma)^{2s}$ (`paper4.tex`, lines 560–564). -/
theorem ellipticalPDF_iid_univariate_genGaussian_eq_of_le {m σ s x : ℝ} (hσ : 0 < σ)
    (hs : 0 < s) (hmx : m ≤ x) :
    ellipticalPDF (fun _ : Fin 1 ↦ m) (Matrix.of fun _ _ ↦ σ ^ 2) (genGaussianGenerator 1 s)
        (fun _ ↦ x) =
      (genGaussianB 1 s / σ) * Real.exp (-genGaussianC 1 s * ((x - m) / σ) ^ (2 * s)) := by
  rw [ellipticalPDF_iid_univariate_genGaussian_eq hσ hs, ← Real.rpow_two ((x - m) / σ),
    ← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hmx) hσ.le)]

/-- Joint density of $n$ i.i.d. univariate generalized Gaussian observations (`paper4.tex:560`). -/
def genGaussianIIDPDF (n : ℕ) (m σ s : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, (genGaussianB 1 s / σ) * Real.exp (-genGaussianC 1 s * (((x k - m) / σ) ^ 2) ^ s)
/-- Product factorization of `genGaussianIIDPDF` into univariate `ellipticalPDF` factors. -/
theorem genGaussianIIDPDF_eq_prod_ellipticalPDF {n : ℕ} {m σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (x : Fin n → ℝ) :
    genGaussianIIDPDF n m σ s x = ∏ k : Fin n,
      ellipticalPDF (fun _ : Fin 1 ↦ m) (Matrix.of fun _ _ ↦ σ ^ 2)
        (genGaussianGenerator 1 s) (fun _ ↦ x k) :=
  Finset.prod_congr rfl fun _ _ ↦ (ellipticalPDF_iid_univariate_genGaussian_eq hσ hs).symm
/-- Product probability measure of $n$ i.i.d. univariate generalized Gaussian observations. -/
def genGaussianIIDMeasure (n : ℕ) (m σ s : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ volume.withDensity fun x : ℝ ↦ ENNReal.ofReal
    ((genGaussianB 1 s / σ) * Real.exp (-genGaussianC 1 s * (((x - m) / σ) ^ 2) ^ s))

private lemma measurable_genGaussianGen (n : ℕ) (s : ℝ) : Measurable (genGaussianGenerator n s) :=
  (show (fun t ↦ genGaussianB n s * Real.exp (-genGaussianC n s * t ^ s)) =
    genGaussianGenerator n s from (funext (genGaussianGenerator_def n s)).symm) ▸ by fun_prop
private lemma isProb_stdRadial_genGaussian {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (stdRadialMeasure (Fin 1) (genGaussianGenerator 1 s)) :=
  isProbabilityMeasure_stdRadialMeasure (measurable_genGaussianGen 1 s)
    (fun q _ ↦ (genGaussianGenerator_pos one_pos hs q).le) (by
      simpa only [Fintype.card_fin, genGaussianRegularGenerator_g] using
        (genGaussianRegularGenerator one_pos hs).integrable_radialPDF)
    (by simpa only [Fintype.card_fin, genGaussianRegularGenerator_g] using
      (genGaussianRegularGenerator one_pos hs).integral_radialPDF)
private lemma genGaussian1DMeasure_eq_map (m : ℝ) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((genGaussianB 1 s / σ) *
        Real.exp (-genGaussianC 1 s * (((x - m) / σ) ^ 2) ^ s))) =
      (stdRadialMeasure (Fin 1) (genGaussianGenerator 1 s)).map
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ m + σ * y.ofLp 0) := by
  let e₁ : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he₁ : MeasurePreserving e₁ volume volume := (MeasureTheory.volume_preserving_funUnique
    (Fin 1) ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σ ^ 2
  have hSdiag : S = Matrix.diagonal fun _ : Fin 1 ↦ σ ^ 2 := by
    ext i j; fin_cases i; fin_cases j; simp [S]
  have hS : S.PosDef := hSdiag ▸ Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos hσ
  have hsqrt : Matrix.covSqrt S = Matrix.diagonal fun _ : Fin 1 ↦ σ := by
    rw [hSdiag, covSqrt_diagonal_of_pos fun _ ↦ sq_pos_of_pos hσ]; simp [Real.sqrt_sq hσ.le]
  have hcomp : (⇑e₁ ∘ ProbabilityTheory.ellipticalTransform (WithLp.toLp 2 fun _ : Fin 1 ↦ m)
      (Matrix.covSqrt S)) = fun y ↦ m + σ * y.ofLp 0 := by
    ext y; simp [e₁, MeasurableEquiv.funUnique, MeasurableEquiv.toLp_symm_apply,
      ProbabilityTheory.ellipticalTransform_apply, hsqrt, Matrix.toLpLin_apply, add_comm]
  rw [← hcomp, ← Measure.map_map e₁.measurable
      (ProbabilityTheory.measurable_ellipticalTransform _ _), ← ellipticalRadialLawMeasure_def,
    ellipticalRadialLawMeasure_eq_withDensity (fun _ : Fin 1 ↦ m) hS (genGaussianGenerator 1 s),
    e₁.map_withDensity, he₁.map_eq]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [show (e₁.symm x).ofLp = fun _ : Fin 1 ↦ x by ext i; fin_cases i; rfl,
    ellipticalPDF_iid_univariate_genGaussian_eq hσ hs]

/-- For $\sigma > 0$ and $s > 0$, `genGaussianIIDMeasure n m σ s` is a probability measure. -/
theorem isProbabilityMeasure_genGaussianIIDMeasure (n : ℕ) {m σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    IsProbabilityMeasure (genGaussianIIDMeasure n m σ s) := by
  have _ := isProb_stdRadial_genGaussian hs
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin 1) ↦ m + σ * y.ofLp 0 := by fun_prop
  have _ : IsProbabilityMeasure (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal
      ((genGaussianB 1 s / σ) * Real.exp (-genGaussianC 1 s * (((x - m) / σ) ^ 2) ^ s))) :=
    (genGaussian1DMeasure_eq_map m hσ hs) ▸
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [genGaussianIIDMeasure]; infer_instance

/-- Variance score function $\partial_{\sigma^2} \ln p_{\mathbf{x}}(\mathbf{x})$ for $n$ i.i.d.
univariate generalized Gaussian observations (`paper4.tex:504–507, 559–566`). -/
def genGaussianIIDVarScore (n : ℕ) (m σSq s : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (-(2 * σSq)⁻¹ + s * genGaussianC 1 s * (((x k - m) ^ 2 / σSq) ^ s) / σSq)

/-- Log-likelihood derivative with respect to $\sigma^2$ for `genGaussianIIDPDF` at
$\sigma = \sqrt{\sigma^2}$. -/
theorem hasDerivAt_log_genGaussianIIDPDF_var {n : ℕ} (m : ℝ) {σSq s : ℝ} (hσ : 0 < σSq)
    (hs : 0 < s) (x : Fin n → ℝ) :
    HasDerivAt (fun v : ℝ ↦ Real.log (genGaussianIIDPDF n m (Real.sqrt v) s x))
      (genGaussianIIDVarScore n m σSq s x) σSq := by
  let f : Fin n → ℝ → ℝ := fun k v ↦ (genGaussianB 1 s / Real.sqrt v) *
    Real.exp (-genGaussianC 1 s * (((x k - m) / Real.sqrt v) ^ 2) ^ s)
  have hb : 0 < genGaussianB 1 s := genGaussianB_pos one_pos hs
  have hk_deriv : ∀ k ∈ Finset.univ, HasDerivAt (fun v ↦ Real.log (f k v))
      (-(2 * σSq)⁻¹ + s * genGaussianC 1 s * (((x k - m) ^ 2 / σSq) ^ s) / σSq) σSq := fun k _ ↦ by
    have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (genGaussianB 1 s) - (2⁻¹ : ℝ) * Real.log v)
        (-(2 * σSq)⁻¹) σSq := by simpa [mul_comm, mul_assoc] using (hasDerivAt_const σSq
      (Real.log (genGaussianB 1 s))).fun_sub ((Real.hasDerivAt_log hσ.ne').const_mul (2⁻¹ : ℝ))
    have hev (v : ℝ) (hv : 0 < v) : Real.log (f k v) = Real.log (genGaussianB 1 s) -
        (2⁻¹ : ℝ) * Real.log v - genGaussianC 1 s * (((x k - m) ^ 2 / v) ^ s) := by
      rw [show f k v = _ from rfl, Real.log_mul (div_pos hb (Real.sqrt_pos.mpr hv)).ne'
          (Real.exp_pos _).ne', Real.log_div hb.ne' (Real.sqrt_pos.mpr hv).ne', Real.log_exp,
        div_pow, Real.sq_sqrt hv.le, Real.sqrt_eq_rpow, Real.log_rpow hv]; ring
    by_cases hxk : x k = m
    · rw [show s * genGaussianC 1 s * (((x k - m) ^ 2 / σSq) ^ s) / σSq = 0 by
        simp [hxk, Real.zero_rpow hs.ne'], add_zero]
      refine hlog.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.mem_nhds hσ] with v hv
        rw [hev v hv]; simp [hxk, Real.zero_rpow hs.ne'])
    · have ha : 0 < (x k - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxk)
      refine ((hlog.fun_sub ((Real.hasDerivAt_rpow_const (p := -s) (Or.inl hσ.ne')).const_mul
          (genGaussianC 1 s * ((x k - m) ^ 2) ^ s))).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.mem_nhds hσ] with v (hv : 0 < v)
        rw [hev v hv, Real.div_rpow ha.le hv.le, div_eq_mul_inv, ← Real.rpow_neg hv.le]; ring)
        ).congr_deriv (by rw [Real.div_rpow ha.le hσ.le, Real.rpow_sub hσ, Real.rpow_neg hσ.le,
          Real.rpow_one, div_eq_mul_inv]; ring)
  refine ((HasDerivAt.fun_sum hk_deriv).congr_of_eventuallyEq ?_).congr_deriv rfl
  filter_upwards [isOpen_Ioi.mem_nhds hσ] with v (hv : 0 < v)
  rw [genGaussianIIDPDF]
  exact Real.log_prod fun k _ ↦
    (mul_pos (div_pos hb (Real.sqrt_pos.mpr hv)) (Real.exp_pos _)).ne'

private lemma covScore1D_genGaussian_eq {σSq s : ℝ} (hσ : 0 < σSq)
    (y : EuclideanSpace ℝ (Fin 1)) :
    ellipticalCovScore (fun _ : Fin 1 ↦ 1) (Matrix.of fun _ _ ↦ σSq) (genGaussianGenerator 1 s) y 0
      = (2 * σSq)⁻¹ * (‖y‖ ^ 2 * ellipticalPhi (genGaussianGenerator 1 s) (‖y‖ ^ 2) - 1) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σSq
  have hS : S.PosDef := (show S = Matrix.diagonal fun _ : Fin 1 ↦ σSq by
    ext i j; fin_cases i; fin_cases j; simp [S]) ▸ Matrix.PosDef.diagonal fun _ ↦ hσ
  have hSinv : S⁻¹ = Matrix.of fun _ _ ↦ σSq⁻¹ := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i; fin_cases j; simp [S, Matrix.mul_apply, mul_inv_cancel₀ hσ.ne'])
  have hq : ⟪y, (Matrix.posDefInvSqrt S * 1 * Matrix.posDefInvSqrt S).toEuclideanLin y⟫_ℝ =
      σSq⁻¹ * ‖y‖ ^ 2 := by
    rw [Matrix.mul_one, hS.posDefInvSqrt_mul_self, hSinv, PiLp.inner_apply,
      EuclideanSpace.norm_sq_eq]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]; ring
  rw [ellipticalCovScore_def, show (S⁻¹ * (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace = σSq⁻¹ by
    simp [hSinv, Matrix.trace], hq]; ring
private lemma integrable_and_integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have ha := hf _ (Finset.mem_insert_self _ _); simp_rw [Finset.sum_insert hi]
    exact ⟨ha.add h1, (integral_add ha h1).trans (by rw [h2])⟩

/-- **Result 3(ii) exact $n$-sample Fisher information derivation (`paper4.tex:504–507, 531–534`)**:
the expected squared variance score under `genGaussianIIDMeasure n m (√σSq) s` equals
`genGaussianIIDFI n σSq s`. -/
theorem integral_genGaussianIIDVarScore_sq_eq_genGaussianIIDFI (n : ℕ) (m : ℝ) {σSq s : ℝ}
    (hσ : 0 < σSq) (hs : 0 < s) :
    ∫ x : Fin n → ℝ, (genGaussianIIDVarScore n m σSq s x) ^ 2
        ∂genGaussianIIDMeasure n m (Real.sqrt σSq) s = genGaussianIIDFI n σSq s := by
  let ν : Measure ℝ := volume.withDensity fun x : ℝ ↦ ENNReal.ofReal ((genGaussianB 1 s /
    Real.sqrt σSq) * Real.exp (-genGaussianC 1 s * (((x - m) / Real.sqrt σSq) ^ 2) ^ s))
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ m + Real.sqrt σSq * y.ofLp 0
  let μ₁ := stdRadialMeasure (Fin 1) (genGaussianGenerator 1 s)
  have _ := isProb_stdRadial_genGaussian hs; have hφ_meas : Measurable φ := by fun_prop
  have hν_eq : ν = μ₁.map φ := genGaussian1DMeasure_eq_map m (Real.sqrt_pos.mpr hσ) hs
  have _ : IsProbabilityMeasure ν :=
    hν_eq ▸ (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  let f₁ : ℝ → ℝ := fun x ↦ -(2 * σSq)⁻¹ + s * genGaussianC 1 s * (((x - m) ^ 2 / σSq) ^ s) / σSq
  have hf₁_meas : Measurable f₁ := by fun_prop
  let sc : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
    ellipticalCovScore (fun _ : Fin 1 ↦ 1) (Matrix.of fun _ _ ↦ σSq) (genGaussianGenerator 1 s) y 0
  have hcomp_sc : ∀ y, f₁ (φ y) = sc y := fun y ↦ by
    have hnorm : (y.ofLp 0) ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    dsimp only [sc, f₁, φ]; rw [covScore1D_genGaussian_eq hσ y, add_sub_cancel_left, mul_pow,
      Real.sq_sqrt hσ.le, mul_div_cancel_left₀ _ hσ.ne', hnorm]
    by_cases hy : ‖y‖ ^ 2 = 0
    · simp [hy, Real.zero_rpow hs.ne']
    · rw [mul_ellipticalPhi_genGaussianGenerator one_pos hs
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hy))]; ring
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp [PiLp.norm_single])⟩
  let qf : ℝ → ℝ := fun q ↦ (2 * σSq)⁻¹ * (q * ellipticalPhi (genGaussianGenerator 1 s) q - 1)
  have hqf_meas : Measurable qf := ((measurable_id.mul (measurable_ellipticalPhi
    (measurable_genGaussianGen 1 s))).sub measurable_const).const_mul _
  have h1 := (genGaussianRegularGenerator one_pos hs).integrable_score
  have h2 := (genGaussianRegularGenerator one_pos hs).integrable_radialPDF
  rw [genGaussianRegularGenerator_g] at h1 h2
  have hqf_int : IntegrableOn (fun q ↦ qf q * radialPDF (Fintype.card (Fin 1))
      (genGaussianGenerator 1 s) q) (Set.Ioi (0 : ℝ)) := IntegrableOn.congr_fun
    ((h1.sub h2).const_mul (2 * σSq)⁻¹) (fun q _ ↦ by
      dsimp [qf]; rw [Fintype.card_fin]; ring) measurableSet_Ioi
  have hsc_eq_prod : sc = fun y ↦ qf (‖y‖ ^ 2) * (fun _ ↦ (1 : ℝ)) (TauCeti.sphereDirection e y) :=
    funext fun y ↦ by dsimp only [sc]; rw [covScore1D_genGaussian_eq hσ y, mul_one]
  have hint_sc : Integrable sc μ₁ := hsc_eq_prod ▸ integrable_mul_sphereDirection_norm_sq e
    (measurable_genGaussianGen 1 s) (fun q _ ↦ (genGaussianGenerator_pos one_pos hs q).le)
    hqf_meas hqf_int continuous_const
  have hf₁_int : Integrable f₁ ν := (hν_eq ▸ integrable_map_measure
    hf₁_meas.aestronglyMeasurable hφ_meas.aemeasurable).mpr
    (hint_sc.congr (Filter.Eventually.of_forall fun y ↦ (hcomp_sc y).symm))
  have hmean1 : ∫ x, f₁ x ∂ν = 0 := by
    rw [hν_eq, integral_map hφ_meas.aemeasurable hf₁_meas.aestronglyMeasurable]
    simp_rw [hcomp_sc, hsc_eq_prod]
    rw [integral_mul_sphereDirection_norm_sq e (measurable_genGaussianGen 1 s)
      (fun q _ ↦ (genGaussianGenerator_pos one_pos hs q).le) hqf_meas continuous_const,
      Fintype.card_fin, show (fun q ↦ qf q * radialPDF 1 (genGaussianGenerator 1 s) q) = fun q ↦
        (2 * σSq)⁻¹ * ((q * ellipticalPhi (genGaussianGenerator 1 s) q) * radialPDF 1
          (genGaussianGenerator 1 s) q - radialPDF 1 (genGaussianGenerator 1 s) q) from
        funext fun q ↦ by dsimp [qf]; ring, integral_const_mul, integral_sub h1 h2,
      integral_score_genGaussianGenerator one_pos hs,
      integral_radialPDF_genGaussianGenerator one_pos hs]; simp [sub_self]
  have hsq1 : ∫ x, f₁ x ^ 2 ∂ν = s / (2 * σSq ^ 2) := by
    have hS : (Matrix.of fun _ _ : Fin 1 ↦ σSq).PosDef := (show (Matrix.of fun _ _ : Fin 1 ↦ σSq)
      = Matrix.diagonal fun _ : Fin 1 ↦ σSq by ext i j; fin_cases i; fin_cases j; simp) ▸
      Matrix.PosDef.diagonal fun _ ↦ hσ
    have hG := (genGaussianRegularGenerator (by decide : 0 < Fintype.card (Fin 1))
      hs).ellipticalFIM22_eq_integral_score (measurable_genGaussianGen 1 s) (fun _ : Fin 1 ↦ 1)
      (Matrix.of fun _ _ ↦ 1) (fun ij _ ↦ by rcases ij with ⟨i, j⟩; fin_cases i; fin_cases j; rfl)
      hS (fun _ ↦ Matrix.isSymm_one)
    have hval := ellipticalFIM22_iid_univariate_genGaussian 1 hσ.ne' hs
    simp only [one_smul, genGaussianIIDFI_def, Nat.cast_one, one_mul] at hval
    rw [hν_eq, integral_map hφ_meas.aemeasurable (hf₁_meas.pow_const 2).aestronglyMeasurable]
    simp_rw [hcomp_sc]
    simpa [sc, sq, Fintype.card_fin] using (congrFun (congrFun hG 0) 0).trans hval
  have hf₁_sq_int : Integrable (fun x ↦ f₁ x ^ 2) ν :=
    .of_integral_ne_zero (by rw [hsq1]; positivity)
  have hpair_int : ∀ k l : Fin n, Integrable (fun x : Fin n → ℝ ↦ f₁ (x k) * f₁ (x l))
      (Measure.pi fun _ : Fin n ↦ ν) := fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl; simpa only [sq] using integrable_comp_eval (μ := fun _ ↦ ν) (i := k) hf₁_sq_int
    · exact (TauCeti.measurePreserving_eval_pair (fun _ ↦ ν) hkl).integrable_comp_of_integrable
        (hf₁_int.mul_prod hf₁_int)
  have hpair_eq : ∀ k l : Fin n, ∫ x : Fin n → ℝ, f₁ (x k) * f₁ (x l)
      ∂(Measure.pi fun _ : Fin n ↦ ν) = if k = l then s / (2 * σSq ^ 2) else 0 := fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]; rw [show (fun x : Fin n → ℝ ↦ f₁ (x k) * f₁ (x k)) =
        fun x ↦ f₁ (x k) ^ 2 from funext fun x ↦ (sq _).symm, integral_comp_eval (μ := fun _ ↦ ν)
        (i := k) (hf₁_meas.pow_const 2).aestronglyMeasurable, hsq1]
    · have hmp := TauCeti.measurePreserving_eval_pair (fun _ ↦ ν) hkl; simp only [hkl, ↓reduceIte]
      rw [show (∫ x : Fin n → ℝ, f₁ (x k) * f₁ (x l) ∂Measure.pi fun _ : Fin n ↦ ν) =
          ∫ p : ℝ × ℝ, f₁ p.1 * f₁ p.2 ∂(ν.prod ν) from by
        rw [← hmp.map_eq]; exact (integral_map hmp.measurable.aemeasurable ((hf₁_meas.comp
          measurable_fst).mul (hf₁_meas.comp measurable_snd)).aestronglyMeasurable).symm,
        integral_prod_mul, hmean1, mul_zero]
  rw [show genGaussianIIDMeasure n m (Real.sqrt σSq) s = Measure.pi fun _ : Fin n ↦ ν from rfl,
    show (fun x : Fin n → ℝ ↦ (genGaussianIIDVarScore n m σSq s x) ^ 2) = fun x ↦ ∑ k : Fin n,
      ∑ l : Fin n, f₁ (x k) * f₁ (x l) from funext fun x ↦ by
        rw [genGaussianIIDVarScore, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _,
    (integrable_and_integral_finset_sum_eq _ fun k _ ↦
      (integrable_and_integral_finset_sum_eq _ fun l _ ↦ hpair_int k l).1).2,
    Finset.sum_congr rfl fun k _ ↦
      (integrable_and_integral_finset_sum_eq _ fun l _ ↦ hpair_int k l).2]
  simp [hpair_eq, genGaussianIIDFI_def]

end Papers.arxiv_2604_06974
