module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The $L^2$-Norm of the Cauchy
   transform on circular annuli", arXiv:2602.13734, https://arxiv.org/abs/2602.13734, DOI:
   https://doi.org/10.1112/mtk.70114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13734.Defs
public import Papers.arxiv_2602_13734.CauchyLowerBound
public import Papers.arxiv_2602_13734.BesselPrufer
public import Papers.arxiv_2602_13734.HardySturmLiouville

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# 2D Annulus Eigenvalues (Mixed Neumann–Dirichlet and Dirichlet) and Sharp Norms

Radial (`laplacian_radial_complex`, `laplacian_radial_euclidean`) and polar (`laplacian_polar_eq`)
2D Laplacian formulas, exact first classical and weak Sobolev mixed Neumann–Dirichlet eigenvalue
$\mu_1^{ND}(r, R) = \kappa_{1,1}(r, R)^2$ (`thm:intro-main`), exact first Dirichlet eigenvalue
$\lambda_1(A(r, R)) = k_1(r, R)^2$ (`eq:k1def`), annular Dirichlet–Cauchy norms (`thm:KalajNorm`,
`rem:Normalization`), and $\kappa_{1,1}(r, R) \le k_1(r, R)$ from David Kalaj,
*"The $L^2$-Norm of the Cauchy transform on circular annuli"* (`arXiv:2602.13734`).

## Formalization notes

* On $A(r, R)$, `dirichletCauchyOp` has norm `1 / (2 * dirichletBesselRoot r R)` (disproving
  `2 / k_1` under literal $-\Delta u = g$, $\partial_z = \frac{1}{2}(\partial_x - i\partial_y)$);
  `2 / k_1` holds for `normalizedDirichletCauchyOp = (-4) • dirichletCauchyOp`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Bornology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian NNReal Real Topology

namespace Papers.arxiv_2602_13734

/-! ### Shared Polar Integration, Fubini, and Radial Calculus Helpers -/

private abbrev annEuc (r R : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R

private lemma lp_norm_sq_eq_integral {E' : Type*} [NormedAddCommGroup E']
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} {u : Lp E' 2 μ}
    {g : EuclideanSpace ℝ (Fin 2) → E'} (h : ∀ᵐ p ∂μ, u p = g p) :
    ‖u‖ ^ 2 = ∫ p, ‖g p‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (h.mono fun p hp ↦ by dsimp only; rw [hp])

private lemma lp_norm_sq_real_eq_integral {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {u : Lp ℝ 2 μ} {g : EuclideanSpace ℝ (Fin 2) → ℝ} (h : ∀ᵐ p ∂μ, u p = g p) :
    ‖u‖ ^ 2 = ∫ p, g p ^ 2 ∂μ := by
  rw [lp_norm_sq_eq_integral h]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma contDiff_circleMap_prod : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
  simp only [circleMap, zero_add]
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

private lemma contDiff_circleMap_radial (θ : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ complexToEuclidean (circleMap 0 t θ)) :=
  complexToEuclidean.contDiff.comp (by
    simp only [circleMap, zero_add]; exact Complex.ofRealCLM.contDiff.mul contDiff_const)

private lemma integrable_prod_Ioc {a b c d : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  have h := (hF.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ)))
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h

private lemma fubini_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_integral_swap (integrable_prod_Ioc hF)

private lemma intervalIntegrable_right {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun x ↦ ∫ y in c..d, F (x, y)) volume a b := by
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (integrable_prod_Ioc hF).integral_prod_left

private lemma intervalIntegrable_left {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun y ↦ ∫ x in a..b, F (x, y)) volume c d := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
    (integrable_prod_Ioc hF).integral_prod_right

private lemma integral_annEuc_eq_polar {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f {p : EuclideanSpace ℝ (Fin 2) | r ≤ ‖p‖ ∧ ‖p‖ ≤ R}) :
    ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))), f p =
      ∫ θ in (-Real.pi)..Real.pi,
        ∫ ρ in Ioo r R, f (complexToEuclidean (circleMap 0 ρ θ)) * ρ := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hmp : MeasurePreserving complexToEuclidean (volume.restrict (Complex.openAnnulus r R))
      (volume.restrict (annEuc r R : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hpre : complexToEuclidean ⁻¹' (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))) =
        Complex.openAnnulus r R := by
      ext z; rw [Set.mem_preimage, SetLike.mem_coe, TauCeti.mem_openAnnulus,
        Complex.mem_openAnnulus, complexToEuclidean.norm_map]
    simpa only [hpre] using complexToEuclidean.measurePreserving.restrict_preimage
      (annEuc r R).isOpen.measurableSet
  have hcc : ContinuousOn (fun z : ℂ ↦ f (complexToEuclidean z)) (Complex.closedAnnulus r R) :=
    hf.comp complexToEuclidean.continuous.continuousOn fun z hz ↦ by
      rw [Complex.mem_closedAnnulus] at hz
      simpa only [Set.mem_ofPred_eq, complexToEuclidean.norm_map] using hz
  rw [(hmp.integral_comp complexToEuclidean.toMeasurableEquiv.measurableEmbedding f).symm,
    integral_openAnnulus_eq_polar hr.le hR ((hcc.integrableOn_compact
      (Complex.isCompact_closedAnnulus r R)).mono_set (openAnnulus_subset_closedAnnulus r R))]
  have hpc : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * f (complexToEuclidean (circleMap 0 p.1 p.2)))
      (Icc r R ×ˢ Icc (-Real.pi) Real.pi) :=
    continuousOn_fst.mul (hcc.comp contDiff_circleMap_prod.continuous.continuousOn fun p hp ↦ by
      rw [Complex.mem_closedAnnulus, norm_circleMap_zero, abs_of_pos (hr.trans_le hp.1.1)]
      exact hp.1)
  simp_rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
    fubini_rect hR.le hpi hpc]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [intervalIntegral.integral_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _

private lemma integral_annEuc_radial_sq_pos {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc r R)) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo r R) (hfn : f ρ₀ ≠ 0) :
    0 < ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))), f ‖p‖ ^ 2 := by
  rw [integral_annEuc_eq_polar hr hR (f := fun p ↦ f ‖p‖ ^ 2)
    ((hf.comp continuous_norm.continuousOn fun _ hp ↦ hp).pow 2)]
  have hpos : 0 < ∫ ρ in r..R, f ρ ^ 2 * ρ := intervalIntegral.integral_pos hR
    ((hf.pow 2).mul continuousOn_id) (fun ρ hρ ↦ mul_nonneg (sq_nonneg _) (hr.trans hρ.1).le)
    ⟨ρ₀, Ioo_subset_Icc_self hρ₀, mul_pos (sq_pos_of_ne_zero hfn) (hr.trans hρ₀.1)⟩
  have hconst : ∀ θ : ℝ, ∫ ρ in Ioo r R, f ‖complexToEuclidean (circleMap 0 ρ θ)‖ ^ 2 * ρ =
      ∫ ρ in r..R, f ρ ^ 2 * ρ := fun θ ↦ by
    rw [intervalIntegral.integral_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
      rw [complexToEuclidean.norm_map, norm_circleMap_zero, abs_of_pos (hr.trans hρ.1)]
  simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
  rw [show (Real.pi - -Real.pi) * ∫ ρ in r..R, f ρ ^ 2 * ρ =
    (2 * Real.pi) * ∫ ρ in r..R, f ρ ^ 2 * ρ by ring]; positivity

private lemma hasDerivAt_comp_circleMap_euc {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ρ θ : ℝ}
    (hf : DifferentiableAt ℝ f (complexToEuclidean (circleMap 0 ρ θ))) :
    HasDerivAt (fun t : ℝ ↦ f (complexToEuclidean (circleMap 0 t θ)))
      ⟪∇ f (complexToEuclidean (circleMap 0 ρ θ)),
        complexToEuclidean (Complex.exp (θ * Complex.I))⟫_ℝ ρ := by
  have hcm : HasDerivAt (fun t : ℝ ↦ circleMap 0 t θ) (Complex.exp (θ * Complex.I)) ρ := by
    simpa [circleMap] using
      (Complex.ofRealCLM.hasDerivAt (x := ρ)).mul_const (Complex.exp (θ * Complex.I))
  rw [← InnerProductSpace.toDual_apply_apply, _root_.toDual_gradient]
  exact hf.hasFDerivAt.comp_hasDerivAt ρ (complexToEuclidean.hasFDerivAt.comp_hasDerivAt ρ hcm)

private lemma integral_annEuc_le_of_radial_slice {r R C : ℝ} (hr : 0 < r) (hR : r < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hslice : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      C * ∫ ρ in Ioo r R, f (complexToEuclidean (circleMap 0 ρ θ)) ^ 2 * ρ ≤
        ∫ ρ in Ioo r R, deriv (fun t ↦ f (complexToEuclidean (circleMap 0 t θ))) ρ ^ 2 * ρ) :
    C * ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))), f p ^ 2 ≤
      ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ f p‖ ^ 2 := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hgf : Continuous (∇ f) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
    |>.continuous.comp (hf.continuous_fderiv one_ne_zero)
  rw [integral_annEuc_eq_polar hr hR (f := fun p ↦ f p ^ 2) (hf.continuous.pow 2).continuousOn,
    integral_annEuc_eq_polar hr hR (f := fun p ↦ ‖∇ f p‖ ^ 2) (hgf.norm.pow 2).continuousOn,
    ← intervalIntegral.integral_const_mul]
  have hcm : Continuous (fun p : ℝ × ℝ ↦ complexToEuclidean (circleMap 0 p.1 p.2)) :=
    complexToEuclidean.continuous.comp contDiff_circleMap_prod.continuous
  have hi : ∀ {h : EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous h →
      IntervalIntegrable (fun θ ↦ ∫ ρ in Ioo r R, h (complexToEuclidean (circleMap 0 ρ θ)) * ρ)
        volume (-Real.pi) Real.pi := fun {h} hh ↦ by
    refine (intervalIntegrable_left hR.le hpi (((hh.comp hcm).mul continuous_fst).continuousOn
      (s := Icc r R ×ˢ Icc (-Real.pi) Real.pi))).congr fun θ _ ↦ ?_
    rw [intervalIntegral.integral_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; rfl
  refine intervalIntegral.integral_mono_on hpi
    ((hi (h := fun p ↦ f p ^ 2) (hf.continuous.pow 2)).const_mul C)
    (hi (h := fun p ↦ ‖∇ f p‖ ^ 2) (hgf.norm.pow 2)) fun θ hθ ↦ ?_
  have hsc := hf.comp ((contDiff_circleMap_radial θ).of_le (by simp))
  refine (hslice θ hθ).trans (setIntegral_mono_on
    ((((hsc.continuous_deriv le_rfl).pow 2).mul
      continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((((hgf.norm.pow 2).comp (hcm.comp (continuous_id.prodMk continuous_const))).mul
      continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo fun ρ hρ ↦ mul_le_mul_of_nonneg_right ?_ (hr.trans hρ.1).le)
  rw [(hasDerivAt_comp_circleMap_euc (hf.differentiable one_ne_zero _)).deriv]
  have hcs := abs_real_inner_le_norm (∇ f (complexToEuclidean (circleMap 0 ρ θ)))
    (complexToEuclidean (Complex.exp (θ * Complex.I)))
  rw [complexToEuclidean.norm_map, Complex.norm_exp_ofReal_mul_I, mul_one] at hcs
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-! ### Part 1: Radial and Polar Laplacian Formulas in 2D -/

/-- Radial Laplacian formula on `ℂ`: $\Delta(w \mapsto F(|w|))(z) = F''(|z|) + |z|^{-1} F'(|z|)$. -/
theorem laplacian_radial_complex {F : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hF : ContDiffAt ℝ 2 F ‖z‖) :
    Δ (fun w : ℂ ↦ F ‖w‖) z = deriv (deriv F) ‖z‖ + ‖z‖⁻¹ * deriv F ‖z‖ := by
  rw [hF.laplacian_comp_norm hz, Complex.finrank_real_complex]; norm_num; ring

/-- Radial Laplacian formula on `EuclideanSpace ℝ (Fin 2)`:
$\Delta(x \mapsto F(\|x\|))(p) = F''(\|p\|) + \|p\|^{-1} F'(\|p\|)$. -/
theorem laplacian_radial_euclidean {F : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0)
    (hF : ContDiffAt ℝ 2 F ‖p‖) :
    Δ (fun x : EuclideanSpace ℝ (Fin 2) ↦ F ‖x‖) p =
      deriv (deriv F) ‖p‖ + ‖p‖⁻¹ * deriv F ‖p‖ := by
  rw [hF.laplacian_comp_norm hp, finrank_euclideanSpace_fin]; norm_num; ring

private def rotIsometry (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := w * Complex.exp (θ * Complex.I)
  invFun w := w * Complex.exp (-(θ * Complex.I))
  map_add' _ _ := add_mul _ _ _
  map_smul' c w := by simp [Complex.real_smul]; ring
  left_inv w := by
    dsimp only; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  right_inv w := by
    dsimp only; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  norm_map' w := by rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Polar Laplacian formula on `ℂ`:
$\Delta U(\rho e^{i\theta}) = \rho^{-1}\partial_\rho(\rho\,\partial_\rho U) +
\rho^{-2}\partial_\theta^2 U$. -/
theorem laplacian_polar_eq {U : ℂ → ℝ} {ρ θ : ℝ} (hρ : 0 < ρ)
    (hU : ContDiffAt ℝ 2 U (circleMap 0 ρ θ)) :
    Δ U (circleMap 0 ρ θ) =
      ρ⁻¹ * deriv (fun s ↦ s * deriv (fun t ↦ U (circleMap 0 t θ)) s) ρ +
        ρ⁻¹ ^ 2 * deriv (deriv (fun φ ↦ U (circleMap 0 ρ φ))) θ := by
  let e := rotIsometry θ; let V : ℂ → ℝ := U ∘ e
  have heρ : e (ρ : ℂ) = circleMap 0 ρ θ := by simp [e, rotIsometry, circleMap]
  have hV_c2 : ContDiffAt ℝ 2 V (ρ : ℂ) := (heρ.symm ▸ hU).comp (ρ : ℂ) e.contDiff.contDiffAt
  have hV_ev : ∀ᶠ w in 𝓝 (ρ : ℂ), DifferentiableAt ℝ V w :=
    (hV_c2.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by simp)
  have hV'_diff : DifferentiableAt ℝ (fderiv ℝ V) (ρ : ℂ) :=
    (hV_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlap : Δ U (circleMap 0 ρ θ) =
      fderiv ℝ (fderiv ℝ V) (ρ : ℂ) 1 1 + fderiv ℝ (fderiv ℝ V) (ρ : ℂ) Complex.I Complex.I := by
    have h1 := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e U) (ρ : ℂ)
    rw [Function.comp_apply, heρ] at h1
    rw [← h1, TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hV'_diff,
      fderiv_clm_apply hV'_diff (differentiableAt_const _),
      fderiv_clm_apply hV'_diff (differentiableAt_const _)]; simp
  have hrad : deriv (fun s ↦ s * deriv (fun t ↦ U (circleMap 0 t θ)) s) ρ =
      fderiv ℝ V (ρ : ℂ) 1 + ρ * fderiv ℝ (fderiv ℝ V) (ρ : ℂ) 1 1 := by
    rw [show (fun t : ℝ ↦ U (circleMap 0 t θ)) = fun t : ℝ ↦ V (t : ℂ) by
      ext t; simp [V, e, rotIsometry, circleMap]]
    have hrad_ev : ∀ᶠ s in 𝓝 ρ, deriv (fun t : ℝ ↦ V (t : ℂ)) s = fderiv ℝ V (s : ℂ) 1 := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hV_ev] with s hs
      exact (hs.hasFDerivAt.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt).deriv
    have hrad_d : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ V (s : ℂ) 1)
        (1 * fderiv ℝ V (ρ : ℂ) 1 + ρ * fderiv ℝ (fderiv ℝ V) (ρ : ℂ) 1 1) ρ :=
      (hasDerivAt_id' ρ).mul (by
        simpa using (hV'_diff.hasFDerivAt.comp_hasDerivAt ρ Complex.ofRealCLM.hasDerivAt).clm_apply
          (hasDerivAt_const ρ (1 : ℂ)))
    simpa using (hrad_d.congr_of_eventuallyEq (hrad_ev.mono fun s hs ↦ by rw [hs])).deriv
  let γ : ℝ → ℂ := fun φ ↦ circleMap 0 ρ (φ - θ)
  have hγθ : γ θ = (ρ : ℂ) := by simp [γ, circleMap]
  have hγ_d : ∀ φ : ℝ, HasDerivAt γ (γ φ * Complex.I) φ := fun φ ↦ by
    have h2 : HasDerivAt (circleMap 0 ρ ∘ fun x : ℝ ↦ x - θ)
        ((1 : ℝ) • (circleMap 0 ρ (φ - θ) * Complex.I)) φ :=
      (hasDerivAt_circleMap 0 ρ (φ - θ)).scomp φ ((hasDerivAt_id' φ).sub_const θ)
    simpa only [Function.comp_def, one_smul] using h2
  have hγ'_d : HasDerivAt (fun φ ↦ γ φ * Complex.I) (-(ρ : ℂ)) θ := by
    have h := (hγ_d θ).mul_const Complex.I
    rwa [hγθ, mul_assoc, Complex.I_mul_I, mul_neg_one] at h
  have hang : deriv (deriv (fun φ ↦ U (circleMap 0 ρ φ))) θ =
      ρ ^ 2 * fderiv ℝ (fderiv ℝ V) (ρ : ℂ) Complex.I Complex.I - ρ * fderiv ℝ V (ρ : ℂ) 1 := by
    have hang_eq : (fun φ : ℝ ↦ U (circleMap 0 ρ φ)) = V ∘ γ := by
      ext φ; simp only [Function.comp_apply, V, e, rotIsometry, γ, circleMap, zero_add]
      change U ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
        U ((ρ : ℂ) * Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I))
      rw [mul_assoc, ← Complex.exp_add]; congr 3; push_cast; ring
    have hang_ev : ∀ᶠ φ in 𝓝 θ, deriv (V ∘ γ) φ = fderiv ℝ V (γ φ) (γ φ * Complex.I) := by
      rw [← hγθ] at hV_ev
      filter_upwards [(hγ_d θ).continuousAt.eventually hV_ev] with φ hφ
      exact (hφ.hasFDerivAt.comp_hasDerivAt φ (hγ_d φ)).deriv
    have h1 : HasDerivAt (fun φ ↦ fderiv ℝ V (γ φ))
        (fderiv ℝ (fderiv ℝ V) (ρ : ℂ) ((ρ : ℂ) * Complex.I)) θ := by
      have hc := (hγθ ▸ hV'_diff.hasFDerivAt).comp_hasDerivAt θ (hγ_d θ)
      rw [hγθ] at hc; exact hc
    have hang_d : HasDerivAt (fun φ ↦ fderiv ℝ V (γ φ) (γ φ * Complex.I))
        (fderiv ℝ (fderiv ℝ V) (ρ : ℂ) ((ρ : ℂ) * Complex.I) ((ρ : ℂ) * Complex.I) +
          fderiv ℝ V (ρ : ℂ) (-(ρ : ℂ))) θ := by simpa only [hγθ] using h1.clm_apply hγ'_d
    rw [hang_eq, (hang_d.congr_of_eventuallyEq hang_ev).deriv,
      show (ρ : ℂ) * Complex.I = ρ • Complex.I by simp [Complex.real_smul],
      show -(ρ : ℂ) = (-ρ) • (1 : ℂ) by simp [Complex.real_smul],
      map_smul, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  rw [hlap, hrad, hang]; field_simp [hρ.ne']; ring

/-! ### Part 2: Classical Mixed Neumann–Dirichlet Eigenvalue on $A(r, R)$ (`thm:intro-main`) -/

private lemma contDiffAt_bessel0_comb (c₁ c₂ : ℝ) {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    ContDiffAt ℝ ∞
      (fun t : ℝ ↦ c₁ * Real.besselYInt 0 (k * t) - c₂ * Real.besselJ 0 (k * t)) ρ := by
  have hlin : ContDiffAt ℝ ∞ (fun t : ℝ ↦ k * t) ρ := contDiffAt_const.mul contDiffAt_id
  have hJ : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.besselJ 0 (k * t)) ρ := by
    simpa only [Function.comp_def, Nat.cast_zero] using
      (Real.contDiff_besselJ_natCast 0).contDiffAt.comp ρ hlin
  exact (contDiffAt_const.mul ((Real.contDiffAt_besselYInt 0 (mul_pos hk hρ)).comp ρ hlin)).sub
    (contDiffAt_const.mul hJ)

private lemma contDiffAt_mixedBesselProfile_one {r κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    ContDiffAt ℝ ∞ (mixedBesselProfile 1 r κ) ρ := by
  rw [show mixedBesselProfile 1 r κ = fun t : ℝ ↦
      Real.besselJ 1 (κ * r) * Real.besselYInt 0 (κ * t) -
        Real.besselYInt 1 (κ * r) * Real.besselJ 0 (κ * t) from by
    ext t; simp [mixedBesselProfile_def]]
  exact contDiffAt_bessel0_comb _ _ hκ hρ

private lemma laplacian_radial_sl_eq {F : ℝ → ℝ} {lam ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContDiffAt ℝ 2 F ρ) (hode : deriv (fun t ↦ t * deriv F t) ρ = -(lam * ρ * F ρ)) :
    deriv (deriv F) ρ + ρ⁻¹ * deriv F ρ = -lam * F ρ := by
  have hF'_d : DifferentiableAt ℝ (deriv F) ρ :=
    (hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hprod : deriv (fun t ↦ t * deriv F t) ρ = deriv F ρ + ρ * deriv (deriv F) ρ :=
    (((hasDerivAt_id' ρ).mul hF'_d.hasDerivAt).deriv).trans (by simp)
  exact mul_left_cancel₀ hρ.ne' <| by
    have h1 : ρ * (deriv (deriv F) ρ + ρ⁻¹ * deriv F ρ) = deriv (fun t ↦ t * deriv F t) ρ := by
      rw [hprod]; field_simp [hρ.ne']; ring
    linarith

/-- The radial mode-$1$ Bessel profile $z \mapsto F_{1,\kappa_{1,1}}(|z|)$ is a classical mixed
Neumann–Dirichlet eigenfunction on $A(r, R)$ for eigenvalue $\kappa_{1,1}(r, R)^2$. -/
theorem isMixedNDEigenfunction_radial {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    IsMixedNDEigenfunction r R (kappaFirst 1 r R ^ 2)
      (fun z : ℂ ↦ mixedBesselProfile 1 r (kappaFirst 1 r R) ‖z‖) := by
  set κ := kappaFirst 1 r R; set F := mixedBesselProfile 1 r κ
  have hκ : 0 < κ := kappaFirst_pos le_rfl hr hR
  have hF_ef := isSLEigenfunction_mixedBesselProfile_kappaFirst (m := 1) le_rfl hr hR
  have hU_sm : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ (fun w : ℂ ↦ F ‖w‖) z := fun z hz ↦
    (contDiffAt_mixedBesselProfile_one hκ (norm_pos_iff.mpr hz)).comp z (contDiffAt_id.norm ℝ hz)
  refine isMixedNDEigenfunction_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz ↦ ((hU_sm z (Complex.ne_zero_of_mem_openAnnulus hr.le hz)).of_le
      (by simp)).contDiffWithinAt
  · exact fun z hz ↦ ((hU_sm z (norm_pos_iff.mp (hr.trans_le
      (Complex.mem_closedAnnulus.mp hz).1))).of_le (by simp)).contDiffWithinAt
  · refine ⟨(((r + R) / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Complex.mem_openAnnulus, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact (mixedBesselProfile_kappaFirst_pos le_rfl hr hR ⟨by linarith, by linarith⟩).ne'
  · intro z hz
    have hzn : z ≠ 0 := Complex.ne_zero_of_mem_openAnnulus hr.le hz
    have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hzn
    have hF_c2 : ContDiffAt ℝ 2 F ‖z‖ := (contDiffAt_mixedBesselProfile_one hκ hρ).of_le (by simp)
    have hode := (isSLEigenfunction_iff.mp hF_ef).2.2.2.2 ‖z‖ hz
    simp only [Nat.mul_one, Nat.reduceSub, pow_one] at hode
    rw [laplacian_radial_complex hzn hF_c2,
      laplacian_radial_sl_eq (lam := κ ^ 2) hρ hF_c2 (by linarith)]; ring
  · intro z hzr
    have heq : EqOn (fun t : ℝ ↦ F ‖(t : ℂ) * (z / (‖z‖ : ℂ))‖) F (Icc r R) := fun t ht ↦ by
      dsimp only
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hr.trans_le ht.1).le, Real.norm_of_nonneg (norm_nonneg z),
        div_self (by rw [hzr]; exact hr.ne'), mul_one]
    exact (hasDerivWithinAt_mixedBesselProfile_left le_rfl hr hκ).congr heq
      (heq (left_mem_Icc.mpr hR.le))
  · intro z hzR; rw [hzR]; exact (isSLEigenfunction_iff.mp hF_ef).2.2.2.1

/-- `kappaFirst 1 r R ^ 2` is a classical mixed Neumann–Dirichlet eigenvalue on $A(r, R)$. -/
theorem isMixedNDEigenvalue_kappaFirst_sq {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    IsMixedNDEigenvalue r R (kappaFirst 1 r R ^ 2) :=
  isMixedNDEigenvalue_iff.mpr ⟨_, isMixedNDEigenfunction_radial hr hR⟩

private def polarPullback (U : ℂ → ℝ) (p : ℝ × ℝ) : ℝ := U (circleMap 0 p.1 p.2)

private lemma hasDerivAt_fderiv_dir {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (hF : ContDiffOn ℝ 2 F s) {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t₀ : ℝ}
    (hf : HasDerivAt f v t₀) (hmem : f t₀ ∈ s) :
    HasDerivAt (fun t ↦ fderiv ℝ F (f t) v) (fderiv ℝ (fderiv ℝ F) (f t₀) v v) t₀ := by
  have hfd' := (((hF.fderiv_of_isOpen hs (m := 1) (by norm_num)).differentiableOn one_ne_zero
    (f t₀) hmem).differentiableAt (hs.mem_nhds hmem)).hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.map_zero, add_zero] using
    (hfd'.comp_hasDerivAt t₀ hf).clm_apply (hasDerivAt_const t₀ v)

private lemma periodic_ibp_nonneg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : ∀ φ, f (φ + 2 * Real.pi) = f φ) :
    0 ≤ ∫ θ in (-Real.pi)..Real.pi, -(deriv (deriv f) θ * f θ) := by
  have hstep : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hper_d : deriv f Real.pi = deriv f (-Real.pi) := by
    have hd := (hstep ▸ (hf.differentiable (by norm_num) Real.pi).hasDerivAt).comp (-Real.pi)
      ((hasDerivAt_id' (-Real.pi)).add_const (2 * Real.pi))
    rw [mul_one, hstep] at hd
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ (hper φ).symm)).deriv.symm
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Real.pi) (b := Real.pi)
    (u := deriv f) (u' := deriv (deriv f)) (v := f) (v' := deriv f)
    (fun φ _ ↦ (hf'.differentiable one_ne_zero φ).hasDerivAt)
    (fun φ _ ↦ (hf.differentiable (by norm_num) φ).hasDerivAt)
    ((hf'.continuous_deriv le_rfl).intervalIntegrable (-Real.pi) Real.pi)
    ((hf.continuous_deriv (by norm_num)).intervalIntegrable (-Real.pi) Real.pi)
  rw [hper_d, show f Real.pi = f (-Real.pi) by simpa [hstep] using hper (-Real.pi),
    sub_self, zero_sub] at h1
  rw [intervalIntegral.integral_neg, ← h1]
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ mul_self_nonneg _

private lemma polar_ibp_subannulus {r R μ a b : ℝ} (hr : 0 < r) (ha : r < a) (hab : a < b)
    (hb : b < R) {U : ℂ → ℝ} (hU2 : ContDiffOn ℝ 2 U (Complex.openAnnulus r R))
    (hpde : ∀ z ∈ Complex.openAnnulus r R, -(Δ U z) = μ * U z) :
    (∫ θ in (-Real.pi)..Real.pi,
        (a * deriv (fun t ↦ polarPullback U (t, θ)) a * polarPullback U (a, θ) -
          b * deriv (fun t ↦ polarPullback U (t, θ)) b * polarPullback U (b, θ))) +
      (∫ θ in (-Real.pi)..Real.pi,
        ∫ ρ in a..b, ρ * deriv (fun t ↦ polarPullback U (t, θ)) ρ ^ 2) ≤
      μ * ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..b, ρ * polarPullback U (ρ, θ) ^ 2 := by
  let G := polarPullback U; let Gr : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ G p (1, 0)
  let Grr : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (fderiv ℝ G) p (1, 0) (1, 0)
  let Gtt : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (fderiv ℝ G) p (0, 1) (0, 1)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hopen : IsOpen (Ioo r R ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hG_c2 : ContDiffOn ℝ 2 G (Ioo r R ×ˢ univ) :=
    hU2.comp (contDiff_circleMap_prod.of_le (by simp)).contDiffOn fun p hp ↦ by
      rw [Complex.mem_openAnnulus, norm_circleMap_zero, abs_of_pos (hr.trans hp.1.1)]; exact hp.1
  have hsub : Icc a b ×ˢ Icc (-Real.pi) Real.pi ⊆ Ioo r R ×ˢ univ := fun p hp ↦
    ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hb⟩, trivial⟩
  have hG_c : ContinuousOn G (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := hG_c2.continuousOn.mono hsub
  have hD2_c := (hG_c2.fderiv_of_isOpen hopen (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
    hopen le_rfl
  have hGr_c : ContinuousOn Gr (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    ((hG_c2.continuousOn_fderiv_of_isOpen hopen (by norm_num)).mono hsub).clm_apply
      continuousOn_const
  have hGrr_c : ContinuousOn Grr (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    ((hD2_c.mono hsub).clm_apply continuousOn_const).clm_apply continuousOn_const
  have hGtt_c : ContinuousOn Gtt (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    ((hD2_c.mono hsub).clm_apply continuousOn_const).clm_apply continuousOn_const
  have hrad_d1 : ∀ ρ ∈ Ioo r R, ∀ θ : ℝ, HasDerivAt (fun t ↦ G (t, θ)) (Gr (ρ, θ)) ρ :=
    fun ρ hρ θ ↦ by
      have hfd := ((hG_c2.differentiableOn (by norm_num) (ρ, θ) ⟨hρ, trivial⟩).differentiableAt
        (hopen.mem_nhds ⟨hρ, trivial⟩)).hasFDerivAt
      exact hfd.comp_hasDerivAt ρ (HasDerivAt.prodMk (hasDerivAt_id' ρ) (hasDerivAt_const ρ θ))
  have hrad_d2 : ∀ ρ ∈ Ioo r R, ∀ θ : ℝ,
      HasDerivAt (fun s ↦ s * Gr (s, θ)) (Gr (ρ, θ) + ρ * Grr (ρ, θ)) ρ := fun ρ hρ θ ↦
    ((hasDerivAt_id' ρ).mul (hasDerivAt_fderiv_dir hopen hG_c2
      (HasDerivAt.prodMk (hasDerivAt_id' ρ) (hasDerivAt_const ρ θ)) ⟨hρ, trivial⟩)).congr_deriv
      (by ring)
  have hang_d2 : ∀ ρ ∈ Ioo r R, ∀ θ : ℝ,
      deriv (deriv (fun φ ↦ G (ρ, φ))) θ = Gtt (ρ, θ) := fun ρ hρ θ ↦ by
    have hev : deriv (fun φ ↦ G (ρ, φ)) =ᶠ[𝓝 θ] fun φ ↦ fderiv ℝ G (ρ, φ) (0, 1) :=
      Filter.eventually_of_mem Filter.univ_mem fun φ _ ↦ by
        have hfd := ((hG_c2.differentiableOn (by norm_num) (ρ, φ) ⟨hρ, trivial⟩).differentiableAt
          (hopen.mem_nhds ⟨hρ, trivial⟩)).hasFDerivAt
        exact (hfd.comp_hasDerivAt φ
          (HasDerivAt.prodMk (hasDerivAt_const φ ρ) (hasDerivAt_id' φ))).deriv
    exact ((hasDerivAt_fderiv_dir hopen hG_c2
      (HasDerivAt.prodMk (hasDerivAt_const θ ρ) (hasDerivAt_id' θ))
      ⟨hρ, trivial⟩).congr_of_eventuallyEq hev).deriv
  have hpt : ∀ p ∈ Icc a b ×ˢ Icc (-Real.pi) Real.pi,
      -(Gr p + p.1 * Grr p) * G p + -(p.1⁻¹ * Gtt p) * G p = μ * (p.1 * G p ^ 2) := by
    rintro ⟨ρ, θ⟩ hp
    have hρ : ρ ∈ Ioo r R := (hsub hp).1; have hρp : 0 < ρ := hr.trans hρ.1
    have hcm : circleMap 0 ρ θ ∈ Complex.openAnnulus r R := by
      rw [Complex.mem_openAnnulus, norm_circleMap_zero, abs_of_pos hρp]; exact hρ
    have hpe := hpde (circleMap 0 ρ θ) hcm
    rw [laplacian_polar_eq hρp (hU2.contDiffAt ((Complex.isOpen_openAnnulus r R).mem_nhds hcm))]
      at hpe
    have hr2 : deriv (fun s ↦ s * deriv (fun t ↦ U (circleMap 0 t θ)) s) ρ =
        Gr (ρ, θ) + ρ * Grr (ρ, θ) := by
      have hev : (fun s ↦ s * deriv (fun t ↦ G (t, θ)) s) =ᶠ[𝓝 ρ] fun s ↦ s * Gr (s, θ) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun s hs ↦ by
          dsimp only; rw [(hrad_d1 s hs θ).deriv]
      exact ((hrad_d2 ρ hρ θ).congr_of_eventuallyEq hev).deriv
    rw [hr2, show deriv (deriv (fun φ ↦ U (circleMap 0 ρ φ))) θ = Gtt (ρ, θ) from
      hang_d2 ρ hρ θ] at hpe
    have hmul := congrArg (fun x ↦ ρ * x * G (ρ, θ)) hpe
    have hs : ρ * -(ρ⁻¹ * (Gr (ρ, θ) + ρ * Grr (ρ, θ)) + ρ⁻¹ ^ 2 * Gtt (ρ, θ)) * G (ρ, θ) =
        -(Gr (ρ, θ) + ρ * Grr (ρ, θ)) * G (ρ, θ) + -(ρ⁻¹ * Gtt (ρ, θ)) * G (ρ, θ) := by
      field_simp [hρp.ne']; ring
    have hUg : U (circleMap 0 ρ θ) = G (ρ, θ) := rfl
    dsimp only at hmul ⊢; rw [hUg] at hmul; linarith
  have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ -(Gr p + p.1 * Grr p) * G p)
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    (hGr_c.add (continuousOn_fst.mul hGrr_c)).neg.mul hG_c
  have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ -(p.1⁻¹ * Gtt p) * G p)
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    ((continuousOn_fst.inv₀ fun p hp ↦ (hr.trans (hsub hp).1.1).ne').mul hGtt_c).neg.mul hG_c
  have hsum : (∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..b, -(Gr (ρ, θ) + ρ * Grr (ρ, θ)) * G (ρ, θ)) +
      (∫ ρ in a..b, ∫ θ in (-Real.pi)..Real.pi, -(ρ⁻¹ * Gtt (ρ, θ)) * G (ρ, θ)) =
      μ * ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..b, ρ * G (ρ, θ) ^ 2 := by
    rw [← fubini_rect hab.le hpi hc1, ← intervalIntegral.integral_add
      (intervalIntegrable_right hab.le hpi hc1) (intervalIntegrable_right hab.le hpi hc2)]
    have heq : (∫ ρ in a..b,
        (∫ θ in (-Real.pi)..Real.pi, -(Gr (ρ, θ) + ρ * Grr (ρ, θ)) * G (ρ, θ)) +
          ∫ θ in (-Real.pi)..Real.pi, -(ρ⁻¹ * Gtt (ρ, θ)) * G (ρ, θ)) =
        ∫ ρ in a..b, ∫ θ in (-Real.pi)..Real.pi, μ * (ρ * G (ρ, θ) ^ 2) :=
      intervalIntegral.integral_congr fun ρ hρ ↦ by
        rw [uIcc_of_le hab.le] at hρ
        have hi1 : IntervalIntegrable (fun θ ↦ -(Gr (ρ, θ) + ρ * Grr (ρ, θ)) * G (ρ, θ))
            volume (-Real.pi) Real.pi := (hc1.comp (continuousOn_const.prodMk continuousOn_id)
              fun _ hθ ↦ ⟨hρ, hθ⟩).intervalIntegrable_of_Icc hpi
        have hi2 : IntervalIntegrable (fun θ ↦ -(ρ⁻¹ * Gtt (ρ, θ)) * G (ρ, θ))
            volume (-Real.pi) Real.pi := (hc2.comp (continuousOn_const.prodMk continuousOn_id)
              fun _ hθ ↦ ⟨hρ, hθ⟩).intervalIntegrable_of_Icc hpi
        rw [← intervalIntegral.integral_add hi1 hi2]
        exact intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [uIcc_of_le hpi] at hθ; exact hpt (ρ, θ) ⟨hρ, hθ⟩
    rw [heq, fubini_rect hab.le hpi (F := fun p ↦ μ * (p.1 * G p ^ 2))
      (continuousOn_const.mul (continuousOn_fst.mul (hG_c.pow 2)))]
    simp_rw [intervalIntegral.integral_const_mul]
  have hang_nn : 0 ≤ ∫ ρ in a..b, ∫ θ in (-Real.pi)..Real.pi, -(ρ⁻¹ * Gtt (ρ, θ)) * G (ρ, θ) := by
    refine intervalIntegral.integral_nonneg hab.le fun ρ hρ ↦ ?_
    have hρm : ρ ∈ Ioo r R := ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
    have hsc : ContDiff ℝ 2 (fun φ ↦ G (ρ, φ)) := contDiffOn_univ.mp <|
      hG_c2.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ ↦ ⟨hρm, trivial⟩
    rw [show ∫ θ in (-Real.pi)..Real.pi, -(ρ⁻¹ * Gtt (ρ, θ)) * G (ρ, θ) =
        ρ⁻¹ * ∫ θ in (-Real.pi)..Real.pi, -(deriv (deriv (fun φ ↦ G (ρ, φ))) θ * G (ρ, θ)) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hang_d2 ρ hρm θ]; ring]
    exact mul_nonneg (inv_nonneg.mpr (hr.trans hρm.1).le) (periodic_ibp_nonneg hsc fun φ ↦ by
      simp [G, polarPullback, circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I])
  have hrad_eq : (∫ θ in (-Real.pi)..Real.pi,
        ∫ ρ in a..b, -(Gr (ρ, θ) + ρ * Grr (ρ, θ)) * G (ρ, θ)) =
      (∫ θ in (-Real.pi)..Real.pi, (a * Gr (a, θ) * G (a, θ) - b * Gr (b, θ) * G (b, θ))) +
        ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..b, ρ * Gr (ρ, θ) ^ 2 := by
    have hcat : ∀ c ∈ Icc a b, ContinuousOn (fun θ ↦ c * Gr (c, θ) * G (c, θ))
        (Icc (-Real.pi) Real.pi) := fun c hc ↦
      (continuousOn_const.mul (hGr_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hθ ↦ ⟨hc, hθ⟩)).mul
        (hG_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hθ ↦ ⟨hc, hθ⟩)
    have hbi : IntervalIntegrable (fun θ ↦ a * Gr (a, θ) * G (a, θ) - b * Gr (b, θ) * G (b, θ))
        volume (-Real.pi) Real.pi := ((hcat a (left_mem_Icc.mpr hab.le)).sub
          (hcat b (right_mem_Icc.mpr hab.le))).intervalIntegrable_of_Icc hpi
    have hgi : IntervalIntegrable (fun θ ↦ ∫ ρ in a..b, ρ * Gr (ρ, θ) ^ 2)
        volume (-Real.pi) Real.pi := intervalIntegrable_left hab.le hpi
          (F := fun p ↦ p.1 * Gr p ^ 2) (continuousOn_fst.mul (hGr_c.pow 2))
    rw [← intervalIntegral.integral_add hbi hgi]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hpi] at hθ
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun s ↦ s * Gr (s, θ)) (u' := fun s ↦ Gr (s, θ) + s * Grr (s, θ))
      (v := fun s ↦ G (s, θ)) (v' := fun s ↦ Gr (s, θ))
      (fun ρ hρ ↦ by
        rw [uIcc_of_le hab.le] at hρ; exact hrad_d2 ρ ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩ θ)
      (fun ρ hρ ↦ by
        rw [uIcc_of_le hab.le] at hρ; exact hrad_d1 ρ ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩ θ)
      (((hGr_c.add (continuousOn_fst.mul hGrr_c)).comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hρ ↦ ⟨hρ, hθ⟩).intervalIntegrable_of_Icc hab.le)
      ((hGr_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hρ ↦ ⟨hρ, hθ⟩).intervalIntegrable_of_Icc hab.le)
    have hneg : ∫ ρ in a..b, -(Gr (ρ, θ) + ρ * Grr (ρ, θ)) * G (ρ, θ) =
        -(∫ ρ in a..b, (Gr (ρ, θ) + ρ * Grr (ρ, θ)) * G (ρ, θ)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hsq : ∫ ρ in a..b, ρ * Gr (ρ, θ) * Gr (ρ, θ) = ∫ ρ in a..b, ρ * Gr (ρ, θ) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hneg]; rw [hsq] at hibp; linarith
  have hder1 : (∫ θ in (-Real.pi)..Real.pi,
      (a * deriv (fun t ↦ G (t, θ)) a * G (a, θ) - b * deriv (fun t ↦ G (t, θ)) b * G (b, θ))) =
      ∫ θ in (-Real.pi)..Real.pi, (a * Gr (a, θ) * G (a, θ) - b * Gr (b, θ) * G (b, θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [(hrad_d1 a ⟨ha, hab.trans hb⟩ θ).deriv, (hrad_d1 b ⟨ha.trans hab, hb⟩ θ).deriv]
  have hder2 : (∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..b, ρ * deriv (fun t ↦ G (t, θ)) ρ ^ 2) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..b, ρ * Gr (ρ, θ) ^ 2 :=
    intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [uIcc_of_le hab.le] at hρ
      rw [(hrad_d1 ρ ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩ θ).deriv]
  change (∫ θ in (-Real.pi)..Real.pi,
      (a * deriv (fun t ↦ G (t, θ)) a * G (a, θ) - b * deriv (fun t ↦ G (t, θ)) b * G (b, θ))) +
    (∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..b, ρ * deriv (fun t ↦ G (t, θ)) ρ ^ 2) ≤
    μ * ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a..b, ρ * G (ρ, θ) ^ 2
  rw [hder1, hder2]; linarith

private lemma tendsto_bdy_circle {r R c₀ : ℝ} (hc₀ : c₀ ∈ Icc r R)
    {c : ℕ → ℝ} (hc_mem : ∀ n, c n ∈ Icc r R) (hc_lim : Tendsto c atTop (𝓝 c₀))
    {H : ℝ × ℝ → ℝ} (hHc : ContinuousOn H (Icc r R ×ˢ Icc (-Real.pi) Real.pi))
    (hH0 : ∀ θ ∈ Icc (-Real.pi) Real.pi, H (c₀, θ) = 0) :
    Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, H (c n, θ)) atTop (𝓝 0) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hHc
  simp_rw [intervalIntegral.integral_of_le hpi]
  rw [show (0 : ℝ) = ∫ _ in Ioc (-Real.pi) Real.pi, (0 : ℝ) by simp]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ max M 0)
    (fun n ↦ ((hHc.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hθ ↦ ⟨hc_mem n, hθ⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦
      (hM (c n, θ) ⟨hc_mem n, Ioc_subset_Icc_self hθ⟩).trans (le_max_left M 0))
    ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_)
  have hθc := Ioc_subset_Icc_self hθ
  have hin : Tendsto (fun n ↦ (c n, θ)) atTop (𝓝[Icc r R ×ˢ Icc (-Real.pi) Real.pi] (c₀, θ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hc_lim.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall fun n ↦ ⟨hc_mem n, hθc⟩)
  have ht := (hHc (c₀, θ) ⟨hc₀, hθc⟩).tendsto.comp hin
  rw [hH0 θ hθc] at ht; exact ht

private lemma tendsto_double_integral_subannulus {r R : ℝ} (hR : r < R)
    {a b : ℕ → ℝ} (hab : ∀ n, r < a n ∧ a n < b n ∧ b n < R)
    (ha_lim : Tendsto a atTop (𝓝 r)) (hb_lim : Tendsto b atTop (𝓝 R))
    {F : ℝ × ℝ → ℝ} (hFc : ContinuousOn F (Icc r R ×ˢ Icc (-Real.pi) Real.pi)) :
    Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a n..b n, F (ρ, θ))
      atTop (𝓝 (∫ θ in (-Real.pi)..Real.pi, ∫ ρ in r..R, F (ρ, θ))) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFc
  simp_rw [intervalIntegral.integral_of_le hpi]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ max C 0 * (R - r))
    (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi |>.mp
      (intervalIntegrable_left (hab n).2.1.le hpi
        (hFc.mono (prod_mono (Icc_subset_Icc (hab n).1.le (hab n).2.2.le)
          Subset.rfl)))).aestronglyMeasurable)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0)
      (a := a n) (b := b n) (f := fun ρ ↦ F (ρ, θ)) fun ρ hρ ↦ by
        rw [uIoc_of_le (hab n).2.1.le] at hρ
        exact (hC (ρ, θ) ⟨⟨(hab n).1.le.trans hρ.1.le, hρ.2.trans (hab n).2.2.le⟩,
          Ioc_subset_Icc_self hθ⟩).trans (le_max_left C 0)
    calc ‖∫ ρ in a n..b n, F (ρ, θ)‖ ≤ max C 0 * |b n - a n| := hbd
      _ = max C 0 * (b n - a n) := by rw [abs_of_pos (sub_pos.mpr (hab n).2.1)]
      _ ≤ max C 0 * (R - r) :=
          mul_le_mul_of_nonneg_left (by linarith [(hab n).1, (hab n).2.2]) (le_max_right C 0)
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_
    have hFθ : ContinuousOn (fun ρ ↦ F (ρ, θ)) (Icc r R) :=
      hFc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hρ ↦ ⟨hρ, Ioc_subset_Icc_self hθ⟩
    have hprim := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (hFθ.intervalIntegrable_of_Icc hR.le) left_mem_uIcc
    rw [uIcc_of_le hR.le] at hprim
    have hta : Tendsto (fun n ↦ ∫ ρ in r..a n, F (ρ, θ)) atTop (𝓝 0) := by
      have h := (hprim r (left_mem_Icc.mpr hR.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
          (Eventually.of_forall fun n ↦ ⟨(hab n).1.le, ((hab n).2.1.trans (hab n).2.2).le⟩))
      rwa [intervalIntegral.integral_same] at h
    have htb : Tendsto (fun n ↦ ∫ ρ in r..b n, F (ρ, θ)) atTop (𝓝 (∫ ρ in r..R, F (ρ, θ))) :=
      (hprim R (right_mem_Icc.mpr hR.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
          (Eventually.of_forall fun n ↦ ⟨((hab n).1.trans (hab n).2.1).le, (hab n).2.2.le⟩))
    have hsub := htb.sub hta; rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hi1 : IntervalIntegrable (fun ρ ↦ F (ρ, θ)) volume r (a n) :=
      (hFθ.mono (Icc_subset_Icc_right ((hab n).2.1.trans (hab n).2.2).le)).intervalIntegrable_of_Icc
        (hab n).1.le
    have hi2 : IntervalIntegrable (fun ρ ↦ F (ρ, θ)) volume (a n) (b n) :=
      (hFθ.mono (Icc_subset_Icc (hab n).1.le (hab n).2.2.le)).intervalIntegrable_of_Icc
        (hab n).2.1.le
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]

/-- Lower bound $\kappa_{1,1}(r, R)^2 \le \mu$ for every classical mixed Neumann–Dirichlet
eigenvalue `μ` on $A(r, R)$, proved via polar integration by parts and the 1D Picone inequality. -/
theorem kappaFirst_sq_le_of_isMixedNDEigenvalue {r R μ : ℝ} (hr : 0 < r) (hR : r < R)
    (hμ : IsMixedNDEigenvalue r R μ) : kappaFirst 1 r R ^ 2 ≤ μ := by
  obtain ⟨U, hU⟩ := isMixedNDEigenvalue_iff.mp hμ
  rcases isMixedNDEigenfunction_iff.mp hU with ⟨hU2, hU1, ⟨z₀, hz₀, hUz₀⟩, hpde, hNeu, hDir⟩
  let rect := Icc r R ×ˢ Icc (-Real.pi) Real.pi
  let g := polarPullback U; let g_ρ : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ g rect p (1, 0)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hg_c1 : ContDiffOn ℝ 1 g rect :=
    hU1.comp (contDiff_circleMap_prod.of_le (by simp)).contDiffOn fun p hp ↦ by
      rw [Complex.mem_closedAnnulus, norm_circleMap_zero, abs_of_pos (hr.trans_le hp.1.1)]
      exact hp.1
  have hg_c : ContinuousOn g rect := hg_c1.continuousOn
  have hgρ_c : ContinuousOn g_ρ rect :=
    (hg_c1.continuousOn_fderivWithin ((uniqueDiffOn_Icc hR).prod
      (uniqueDiffOn_Icc (by linarith [Real.pi_pos]))) le_rfl).clm_apply continuousOn_const
  have hg_hd : ∀ ρ ∈ Icc r R, ∀ θ ∈ Icc (-Real.pi) Real.pi,
      HasDerivWithinAt (fun t ↦ g (t, θ)) (g_ρ (ρ, θ)) (Icc r R) ρ := fun ρ hρ θ hθ ↦ by
    have hfd := (hg_c1.differentiableOn one_ne_zero (ρ, θ) ⟨hρ, hθ⟩).hasFDerivWithinAt
    exact hfd.comp_hasDerivWithinAt ρ
      ((hasDerivWithinAt_id ρ (Icc r R)).prodMk (hasDerivWithinAt_const ρ (Icc r R) θ))
      (fun _ ht ↦ show (_, θ) ∈ rect from ⟨ht, hθ⟩)
  have hg_der : ∀ ρ ∈ Ioo r R, ∀ θ ∈ Icc (-Real.pi) Real.pi,
      deriv (fun t ↦ g (t, θ)) ρ = g_ρ (ρ, θ) := fun ρ hρ θ hθ ↦
    ((hg_hd ρ (Ioo_subset_Icc_self hρ) θ hθ).hasDerivAt (Icc_mem_nhds hρ.1 hρ.2)).deriv
  have hgρ_left : ∀ θ ∈ Icc (-Real.pi) Real.pi, g_ρ (r, θ) = 0 := fun θ hθ ↦ by
    have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
    have hrad : EqOn (fun t : ℝ ↦ U ((t : ℂ) * (circleMap 0 r θ / (‖circleMap 0 r θ‖ : ℂ))))
        (fun t : ℝ ↦ g (t, θ)) (Icc r R) := fun t _ ↦ by
      dsimp only [g, polarPullback]; rw [hnorm]; simp only [circleMap, zero_add]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    have h0 := (hNeu (circleMap 0 r θ) hnorm).congr hrad.symm (hrad.symm (left_mem_Icc.mpr hR.le))
    exact ((hg_hd r (left_mem_Icc.mpr hR.le) θ hθ).derivWithin
      (uniqueDiffOn_Icc hR r (left_mem_Icc.mpr hR.le))).symm.trans
      (h0.derivWithin (uniqueDiffOn_Icc hR r (left_mem_Icc.mpr hR.le)))
  have hg_right : ∀ θ ∈ Icc (-Real.pi) Real.pi, g (R, θ) = 0 := fun θ _ ↦
    hDir (circleMap 0 R θ) (by rw [norm_circleMap_zero, abs_of_pos (hr.trans hR)])
  let a : ℕ → ℝ := fun n ↦ r + (R - r) / (n + 3 : ℝ)
  let b : ℕ → ℝ := fun n ↦ R - (R - r) / (n + 3 : ℝ)
  have hab : ∀ n : ℕ, r < a n ∧ a n < b n ∧ b n < R := fun n ↦ by
    have hn : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have h2 : 2 * ((R - r) / (n + 3 : ℝ)) < R - r := by
      rw [mul_div_assoc', div_lt_iff₀ hn]; nlinarith [sub_pos.mpr hR]
    exact ⟨by dsimp only [a]; linarith [div_pos (sub_pos.mpr hR) hn],
      by dsimp only [a, b]; linarith, by dsimp only [b]; linarith [div_pos (sub_pos.mpr hR) hn]⟩
  have hstep_lim : Tendsto (fun n : ℕ ↦ (R - r) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have ha_lim : Tendsto a atTop (𝓝 r) := by simpa [a] using tendsto_const_nhds.add hstep_lim
  have hb_lim : Tendsto b atTop (𝓝 R) := by simpa [b] using tendsto_const_nhds.sub hstep_lim
  have hHc : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * g_ρ p * g p) rect :=
    (continuousOn_fst.mul hgρ_c).mul hg_c
  have hbdy_lim : Tendsto (fun n : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi,
      (a n * g_ρ (a n, θ) * g (a n, θ) - b n * g_ρ (b n, θ) * g (b n, θ))) atTop (𝓝 0) := by
    have hta := tendsto_bdy_circle (left_mem_Icc.mpr hR.le)
      (fun n ↦ ⟨(hab n).1.le, ((hab n).2.1.trans (hab n).2.2).le⟩) ha_lim hHc
      fun θ hθ ↦ by simp [hgρ_left θ hθ]
    have htb := tendsto_bdy_circle (right_mem_Icc.mpr hR.le)
      (fun n ↦ ⟨((hab n).1.trans (hab n).2.1).le, (hab n).2.2.le⟩) hb_lim hHc
      fun θ hθ ↦ by simp [hg_right θ hθ]
    have hsub := hta.sub htb; rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hi1 : IntervalIntegrable (fun θ ↦ a n * g_ρ (a n, θ) * g (a n, θ))
        volume (-Real.pi) Real.pi := (hHc.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hθ ↦ ⟨⟨(hab n).1.le, ((hab n).2.1.trans (hab n).2.2).le⟩, hθ⟩
        ).intervalIntegrable_of_Icc hpi
    have hi2 : IntervalIntegrable (fun θ ↦ b n * g_ρ (b n, θ) * g (b n, θ))
        volume (-Real.pi) Real.pi := (hHc.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hθ ↦ ⟨⟨((hab n).1.trans (hab n).2.1).le, (hab n).2.2.le⟩, hθ⟩
        ).intervalIntegrable_of_Icc hpi
    exact (intervalIntegral.integral_sub hi1 hi2).symm
  have hstep : ∀ n : ℕ,
      (∫ θ in (-Real.pi)..Real.pi,
        (a n * g_ρ (a n, θ) * g (a n, θ) - b n * g_ρ (b n, θ) * g (b n, θ))) +
      (∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a n..b n, ρ * g_ρ (ρ, θ) ^ 2) ≤
      μ * ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a n..b n, ρ * g (ρ, θ) ^ 2 := fun n ↦ by
    have hraw := polar_ibp_subannulus hr (hab n).1 (hab n).2.1 (hab n).2.2 hU2 hpde
    have h1 : (∫ θ in (-Real.pi)..Real.pi,
        (a n * deriv (fun t ↦ g (t, θ)) (a n) * g (a n, θ) -
          b n * deriv (fun t ↦ g (t, θ)) (b n) * g (b n, θ))) =
        ∫ θ in (-Real.pi)..Real.pi,
          (a n * g_ρ (a n, θ) * g (a n, θ) - b n * g_ρ (b n, θ) * g (b n, θ)) :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le hpi] at hθ
        rw [hg_der (a n) ⟨(hab n).1, (hab n).2.1.trans (hab n).2.2⟩ θ hθ,
          hg_der (b n) ⟨(hab n).1.trans (hab n).2.1, (hab n).2.2⟩ θ hθ]
    have h2 : (∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a n..b n, ρ * deriv (fun t ↦ g (t, θ)) ρ ^ 2) =
        ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a n..b n, ρ * g_ρ (ρ, θ) ^ 2 :=
      intervalIntegral.integral_congr fun θ hθ ↦ intervalIntegral.integral_congr fun ρ hρ ↦ by
        rw [uIcc_of_le hpi] at hθ; rw [uIcc_of_le (hab n).2.1.le] at hρ
        rw [hg_der ρ ⟨(hab n).1.trans_le hρ.1, hρ.2.trans_lt (hab n).2.2⟩ θ hθ]
    change (∫ θ in (-Real.pi)..Real.pi,
        (a n * deriv (fun t ↦ g (t, θ)) (a n) * g (a n, θ) -
          b n * deriv (fun t ↦ g (t, θ)) (b n) * g (b n, θ))) +
      (∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a n..b n, ρ * deriv (fun t ↦ g (t, θ)) ρ ^ 2) ≤
      μ * ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in a n..b n, ρ * g (ρ, θ) ^ 2 at hraw
    rwa [h1, h2] at hraw
  have henergy : (∫ θ in (-Real.pi)..Real.pi, ∫ ρ in r..R, ρ * g_ρ (ρ, θ) ^ 2) ≤
      μ * ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in r..R, ρ * g (ρ, θ) ^ 2 := by
    have hL := hbdy_lim.add
      (tendsto_double_integral_subannulus hR hab ha_lim hb_lim (continuousOn_fst.mul (hgρ_c.pow 2)))
    rw [zero_add] at hL
    exact le_of_tendsto_of_tendsto hL
      ((tendsto_double_integral_subannulus hR hab ha_lim hb_lim
        (continuousOn_fst.mul (hg_c.pow 2))).const_mul μ) (Eventually.of_forall hstep)
  have hpic_all : kappaFirst 1 r R ^ 2 *
        (∫ θ in (-Real.pi)..Real.pi, ∫ ρ in r..R, ρ * g (ρ, θ) ^ 2) ≤
      ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in r..R, ρ * g_ρ (ρ, θ) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hpi
      ((intervalIntegrable_left hR.le hpi (continuousOn_fst.mul (hg_c.pow 2))).const_mul _)
      (intervalIntegrable_left hR.le hpi (continuousOn_fst.mul (hgρ_c.pow 2))) fun θ hθ ↦ ?_
    have hpic := picone_ineq_real hr hR (m := 1) le_rfl (u := fun t ↦ g (t, θ))
      (hg_c1.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ ht ↦ ⟨ht, hθ⟩) (hg_right θ hθ)
    simp only [Nat.mul_one, Nat.reduceSub, pow_one] at hpic
    rw [show ∫ ρ in Ioo r R, g (ρ, θ) ^ 2 * ρ = ∫ ρ in r..R, ρ * g (ρ, θ) ^ 2 by
        rw [intervalIntegral.integral_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _,
      show ∫ ρ in Ioo r R, deriv (fun t ↦ g (t, θ)) ρ ^ 2 * ρ = ∫ ρ in r..R, ρ * g_ρ (ρ, θ) ^ 2 by
        rw [intervalIntegral.integral_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
          rw [hg_der ρ hρ θ hθ, mul_comm]] at hpic
    exact hpic
  have hpos : 0 < ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in r..R, ρ * g (ρ, θ) ^ 2 := by
    have hint_U : IntegrableOn (fun z : ℂ ↦ U z ^ 2) (Complex.openAnnulus r R) :=
      ((hU1.continuousOn.pow 2).integrableOn_compact
        (Complex.isCompact_closedAnnulus r R)).mono_set (openAnnulus_subset_closedAnnulus r R)
    have hpol := integral_openAnnulus_eq_polar hr.le hR hint_U
    have hswap := fubini_rect hR.le hpi (F := fun p : ℝ × ℝ ↦ p.1 * g p ^ 2)
      (continuousOn_fst.mul (hg_c.pow 2))
    simp_rw [smul_eq_mul, ← intervalIntegral.integral_const_mul] at hpol
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le] at hpol
    rw [← hswap]
    change 0 < ∫ x in r..R, ∫ y in (-Real.pi)..Real.pi, x * U (circleMap 0 x y) ^ 2
    rw [← hpol]
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_U).2 ?_
    have hopen_nz := (hU1.continuousOn.mono (openAnnulus_subset_closedAnnulus r R)
      ).isOpen_inter_preimage (Complex.isOpen_openAnnulus r R) (isOpen_ne (x := (0 : ℝ)))
    exact lt_of_lt_of_le (hopen_nz.measure_pos volume ⟨z₀, hz₀, hUz₀⟩)
      (measure_mono fun z hz ↦ ⟨pow_ne_zero 2 hz.2, hz.1⟩)
  exact le_of_mul_le_mul_right (hpic_all.trans henergy) hpos

/-- Exact identification of the first classical mixed Neumann–Dirichlet Laplacian eigenvalue on
$A(r, R)$: $\mu_1^{ND}(r, R) = \kappa_{1,1}(r, R)^2$ (`thm:intro-main`). -/
theorem firstMixedNDEigenvalue_eq_kappaFirst_sq {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    firstMixedNDEigenvalue r R = kappaFirst 1 r R ^ 2 := by
  rw [firstMixedNDEigenvalue_def]
  exact le_antisymm
    (csInf_le ⟨kappaFirst 1 r R ^ 2, fun _ hμ ↦ kappaFirst_sq_le_of_isMixedNDEigenvalue hr hR hμ⟩
      (isMixedNDEigenvalue_kappaFirst_sq hr hR))
    (le_csInf ⟨_, isMixedNDEigenvalue_kappaFirst_sq hr hR⟩ fun _ hμ ↦
      kappaFirst_sq_le_of_isMixedNDEigenvalue hr hR hμ)

/-! ### Part 3: Weak Sobolev Mixed Neumann–Dirichlet Eigenvalue on `TauCeti.mixedSubmodule` -/

private lemma mixedCoreSet_eq_span {r R : ℝ} {u : TauCeti.W12Complex volume (annEuc r R)}
    (hu : u ∈ Submodule.span ℂ (TauCeti.mixedCoreSet volume (annEuc r R) (Metric.sphere 0 R))) :
    u ∈ TauCeti.mixedCoreSet volume (annEuc r R) (Metric.sphere 0 R) := by
  induction hu using Submodule.span_induction with
  | mem _ hx => exact hx
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp,
      TauCeti.W12Complex.ext_value (Lp.ext ?_)⟩
    filter_upwards [TauCeti.W12Complex.value_ofSmoothCompactSupport_ae (mu := volume)
        (Omega := annEuc r R) (contDiff_const (c := (0 : ℂ))) HasCompactSupport.zero,
      Lp.coeFn_zero ℂ 2 (volume.restrict (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))))]
      with _ h1 h0
    rw [show TauCeti.W12Complex.value (0 : TauCeti.W12Complex volume (annEuc r R)) = 0 by
      rw [← TauCeti.W12Complex.valueL_apply, map_zero], h0, h1]; rfl
  | add _ _ _ _ hx hy =>
    rcases hx with ⟨φ₁, hφ₁, hc₁, hd₁, rfl⟩; rcases hy with ⟨φ₂, hφ₂, hc₂, hd₂, rfl⟩
    let u₁ := TauCeti.W12Complex.ofSmoothCompactSupport (mu := volume) (Omega := annEuc r R) hφ₁ hc₁
    let u₂ := TauCeti.W12Complex.ofSmoothCompactSupport (mu := volume) (Omega := annEuc r R) hφ₂ hc₂
    refine ⟨φ₁ + φ₂, hφ₁.add hφ₂, hc₁.add hc₂,
      (hd₁.union_left hd₂).mono_left (tsupport_add (f := φ₁) (g := φ₂)),
      TauCeti.W12Complex.ext_value (Lp.ext ?_)⟩
    rw [show TauCeti.W12Complex.value (u₁ + u₂) =
        TauCeti.W12Complex.value u₁ + TauCeti.W12Complex.value u₂ by
      rw [← TauCeti.W12Complex.valueL_apply, map_add]; rfl]
    filter_upwards [Lp.coeFn_add (TauCeti.W12Complex.value u₁) (TauCeti.W12Complex.value u₂),
      TauCeti.W12Complex.value_ofSmoothCompactSupport_ae (mu := volume) (Omega := annEuc r R)
        hφ₁ hc₁,
      TauCeti.W12Complex.value_ofSmoothCompactSupport_ae (mu := volume) (Omega := annEuc r R)
        hφ₂ hc₂,
      TauCeti.W12Complex.value_ofSmoothCompactSupport_ae (mu := volume) (Omega := annEuc r R)
        (hφ₁.add hφ₂) (hc₁.add hc₂)] with p ha h1 h2 h12
    rw [ha, Pi.add_apply, h1, h2, h12]
  | smul c _ _ hx =>
    rcases hx with ⟨φ, hφ, hc, hd, rfl⟩
    let u₁ := TauCeti.W12Complex.ofSmoothCompactSupport (mu := volume) (Omega := annEuc r R) hφ hc
    have hsm : HasCompactSupport (c • φ) := hc.smul_left (f := fun _ ↦ c)
    refine ⟨c • φ, contDiff_const.smul hφ, hsm,
      hd.mono_left (tsupport_smul_subset_right (fun _ ↦ c) φ),
      TauCeti.W12Complex.ext_value (Lp.ext ?_)⟩
    rw [show TauCeti.W12Complex.value (c • u₁) = c • TauCeti.W12Complex.value u₁ by
      rw [← TauCeti.W12Complex.valueL_apply, map_smul]; rfl]
    filter_upwards [Lp.coeFn_smul c (TauCeti.W12Complex.value u₁),
      TauCeti.W12Complex.value_ofSmoothCompactSupport_ae (mu := volume) (Omega := annEuc r R) hφ hc,
      TauCeti.W12Complex.value_ofSmoothCompactSupport_ae (mu := volume) (Omega := annEuc r R)
        (contDiff_const.smul hφ) hsm] with p hs h1 h2
    rw [hs, Pi.smul_apply, h1, h2]; rfl

private lemma mixedSubmodule_subset_of_isClosed {r R : ℝ}
    {s : Set (TauCeti.W12Complex volume (annEuc r R))} (hs : IsClosed s)
    (h : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : ContDiff ℝ ∞ φ)
      (hcpt : HasCompactSupport φ), Disjoint (tsupport φ) (Metric.sphere 0 R) →
      TauCeti.W12Complex.ofSmoothCompactSupport (mu := volume) (Omega := annEuc r R) hφ hcpt ∈ s) :
    (TauCeti.mixedSubmodule volume (annEuc r R) (Metric.sphere 0 R) :
      Set (TauCeti.W12Complex volume (annEuc r R))) ⊆ s := by
  rw [TauCeti.mixedSubmodule_def, Submodule.topologicalClosure_coe]
  refine closure_minimal (fun v hv ↦ ?_) hs
  obtain ⟨φ, hφ, hcpt, hdisj, rfl⟩ := mixedCoreSet_eq_span hv
  exact h φ hφ hcpt hdisj

private lemma ofSmoothCompactSupport_ae {r R : ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ) :
    let u := TauCeti.W12Complex.ofSmoothCompactSupport (mu := volume) (Omega := annEuc r R) hφ hcpt
    (∀ᵐ p ∂volume.restrict (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value u.re p = (φ p).re) ∧
      (∀ᵐ p ∂volume.restrict (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value u.im p = (φ p).im) ∧
      (∀ᵐ p ∂volume.restrict (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))),
        u.gradRe p = ∇ (fun x ↦ (φ x).re) p) ∧
      (∀ᵐ p ∂volume.restrict (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))),
        u.gradIm p = ∇ (fun x ↦ (φ x).im) p) := by
  have hmono : ae (volume.restrict (annEuc r R : Set (EuclideanSpace ℝ (Fin 2)))) ≤ ae volume :=
    ae_mono Measure.restrict_le_self
  have hsRe := (TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2)
    ((Complex.reCLM.contDiff.comp hφ).of_le (by simp)) (hcpt.comp_left Complex.zero_re)).choose_spec
  have hsIm := (TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := volume) (p := 2)
    ((Complex.imCLM.contDiff.comp hφ).of_le (by simp)) (hcpt.comp_left Complex.zero_im)).choose_spec
  refine ⟨(TauCeti.W1p.value_restrictL_ae (le_top : annEuc r R ≤ ⊤) _).trans
      (hsRe.1.filter_mono hmono),
    (TauCeti.W1p.value_restrictL_ae (le_top : annEuc r R ≤ ⊤) _).trans
      (hsIm.1.filter_mono hmono), ?_, ?_⟩
  · rw [TauCeti.W12Complex.gradRe_def]
    exact (TauCeti.W1p.gradient_restrictL_ae (le_top : annEuc r R ≤ ⊤) _).trans
      (hsRe.2.1.filter_mono hmono)
  · rw [TauCeti.W12Complex.gradIm_def]
    exact (TauCeti.W1p.gradient_restrictL_ae (le_top : annEuc r R ≤ ⊤) _).trans
      (hsIm.2.1.filter_mono hmono)

private lemma real_picone_annulus {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfR : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = R → f p = 0) :
    kappaFirst 1 r R ^ 2 * ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))), f p ^ 2 ≤
      ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ f p‖ ^ 2 := by
  refine integral_annEuc_le_of_radial_slice hr hR hf fun θ _ ↦ ?_
  have hpic := picone_ineq_real hr hR (m := 1) le_rfl
    (u := fun t ↦ f (complexToEuclidean (circleMap 0 t θ)))
    (hf.comp ((contDiff_circleMap_radial θ).of_le (by simp))).contDiffOn
    (hfR _ (by rw [complexToEuclidean.norm_map, norm_circleMap_zero, abs_of_pos (hr.trans hR)]))
  simpa only [Nat.mul_one, Nat.reduceSub, pow_one] using hpic

/-- Weak Sobolev Poincaré inequality on `TauCeti.mixedSubmodule` over $A(r, R)$:
$\kappa_{1,1}(r, R)^2 \|u\|_{L^2(A)}^2 \le \|\nabla u\|_{L^2(A)}^2$ for every
$u \in H^1_{\{|x|=R\}}(A(r, R); \mathbb{C})$. -/
theorem kappaFirst_sq_mul_norm_sq_le_mixedSubmodule {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {u : TauCeti.W12Complex volume (TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R)}
    (hu : u ∈ TauCeti.mixedSubmodule volume
      (TauCeti.openAnnulus (E := EuclideanSpace ℝ (Fin 2)) r R) (Metric.sphere 0 R)) :
    kappaFirst 1 r R ^ 2 * (‖TauCeti.W1p.value u.re‖ ^ 2 + ‖TauCeti.W1p.value u.im‖ ^ 2) ≤
      ‖u.gradRe‖ ^ 2 + ‖u.gradIm‖ ^ 2 := by
  let reL := TauCeti.W12Complex.reL (mu := volume) (Omega := annEuc r R)
  let imL := TauCeti.W12Complex.imL (mu := volume) (Omega := annEuc r R)
  let valL := TauCeti.W1p.valueL (mu := volume) (Omega := annEuc r R) (p := 2)
  let gReL := TauCeti.W12Complex.gradReL (mu := volume) (Omega := annEuc r R)
  let gImL := TauCeti.W12Complex.gradImL (mu := volume) (Omega := annEuc r R)
  have hS_closed : IsClosed {v : TauCeti.W12Complex volume (annEuc r R) |
      kappaFirst 1 r R ^ 2 * (‖valL (reL v)‖ ^ 2 + ‖valL (imL v)‖ ^ 2) ≤
        ‖gReL v‖ ^ 2 + ‖gImL v‖ ^ 2} :=
    isClosed_le (continuous_const.mul
        (((continuous_pow 2).comp (continuous_norm.comp (valL.continuous.comp reL.continuous))).add
        ((continuous_pow 2).comp (continuous_norm.comp (valL.continuous.comp imL.continuous)))))
      (((continuous_pow 2).comp (continuous_norm.comp gReL.continuous)).add
        ((continuous_pow 2).comp (continuous_norm.comp gImL.continuous)))
  have hmem : u ∈ {v : TauCeti.W12Complex volume (annEuc r R) |
      kappaFirst 1 r R ^ 2 * (‖valL (reL v)‖ ^ 2 + ‖valL (imL v)‖ ^ 2) ≤
        ‖gReL v‖ ^ 2 + ‖gImL v‖ ^ 2} := by
    refine mixedSubmodule_subset_of_isClosed hS_closed (fun φ hφ hcpt hdisj ↦ ?_) hu
    obtain ⟨hvre, hvim, hgre, hgim⟩ := ofSmoothCompactSupport_ae (r := r) (R := R) hφ hcpt
    have hφR : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = R → φ p = 0 := fun p hp ↦
      image_eq_zero_of_notMem_tsupport fun hts ↦
        Set.disjoint_left.mp hdisj hts (by simpa [Metric.mem_sphere] using hp)
    have h1 := real_picone_annulus hr hR (f := fun x ↦ (φ x).re)
      ((Complex.reCLM.contDiff.comp hφ).of_le (by simp)) fun p hp ↦ by simp [hφR p hp]
    have h2 := real_picone_annulus hr hR (f := fun x ↦ (φ x).im)
      ((Complex.imCLM.contDiff.comp hφ).of_le (by simp)) fun p hp ↦ by simp [hφR p hp]
    simp only [Set.mem_ofPred_eq, valL, reL, imL, gReL, gImL, TauCeti.W1p.valueL_apply,
      TauCeti.W12Complex.reL_apply, TauCeti.W12Complex.imL_apply, TauCeti.W12Complex.gradReL_apply,
      TauCeti.W12Complex.gradImL_apply]
    rw [lp_norm_sq_real_eq_integral hvre, lp_norm_sq_real_eq_integral hvim,
      lp_norm_sq_eq_integral hgre, lp_norm_sq_eq_integral hgim]; linarith
  simpa only [Set.mem_ofPred_eq, valL, reL, imL, gReL, gImL, TauCeti.W1p.valueL_apply,
    TauCeti.W12Complex.reL_apply, TauCeti.W12Complex.imL_apply, TauCeti.W12Complex.gradReL_apply,
    TauCeti.W12Complex.gradImL_apply] using hmem

/-- Lower bound $\kappa_{1,1}(r, R)^2 \le \mu$ for every weak Sobolev mixed Neumann–Dirichlet
eigenvalue `μ` on $A(r, R)$. -/
theorem kappaFirst_sq_le_of_isWeakMixedNDEigenvalue {r R μ : ℝ} (hr : 0 < r) (hR : r < R)
    (hμ : IsWeakMixedNDEigenvalue r R μ) : kappaFirst 1 r R ^ 2 ≤ μ := by
  rw [isWeakMixedNDEigenvalue_def] at hμ
  obtain ⟨u, hu_mem, hu_ne, hu_eq⟩ := hμ
  have hdiag := hu_eq u hu_mem; simp only [real_inner_self_eq_norm_sq] at hdiag
  have hpos : 0 < ‖TauCeti.W1p.value u.re‖ ^ 2 + ‖TauCeti.W1p.value u.im‖ ^ 2 := by
    by_contra hle; push Not at hle
    have hre0 : ‖TauCeti.W1p.value u.re‖ = 0 := by
      nlinarith [sq_nonneg (‖TauCeti.W1p.value u.re‖), sq_nonneg (‖TauCeti.W1p.value u.im‖),
        norm_nonneg (TauCeti.W1p.value u.re)]
    have him0 : ‖TauCeti.W1p.value u.im‖ = 0 := by
      nlinarith [sq_nonneg (‖TauCeti.W1p.value u.re‖), sq_nonneg (‖TauCeti.W1p.value u.im‖),
        norm_nonneg (TauCeti.W1p.value u.im)]
    exact hu_ne <| TauCeti.W12Complex.ext
      (TauCeti.W1p.ext_value ((norm_eq_zero.mp hre0).trans (by simp [← TauCeti.W1p.valueL_apply])))
      (TauCeti.W1p.ext_value ((norm_eq_zero.mp him0).trans (by simp [← TauCeti.W1p.valueL_apply])))
  exact le_of_mul_le_mul_right (hdiag ▸ kappaFirst_sq_mul_norm_sq_le_mixedSubmodule hr hR hu_mem)
    hpos

private lemma restrictL_real_mem_mixedSubmodule {r R : ℝ}
    {B : Opens (EuclideanSpace ℝ (Fin 2))} (hΩB : annEuc r R ≤ B)
    (hBΓ : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R, x ∉ (B : Set _))
    {w : TauCeti.W1p volume B 2} (hw : w ∈ TauCeti.w1p0Submodule volume B 2) :
    TauCeti.W12Complex.mk (TauCeti.W1p.restrictL hΩB w) 0 ∈
      TauCeti.mixedSubmodule volume (annEuc r R) (Metric.sphere 0 R) := by
  have hcont : Continuous (fun z : TauCeti.W1p volume B 2 ↦
      TauCeti.W12Complex.mk (TauCeti.W1p.restrictL hΩB z) 0) :=
    continuous_iff_continuousAt.mpr fun _ ↦ TauCeti.W12Complex.tendsto_iff_re_im.mpr
      ⟨(TauCeti.W1p.restrictL hΩB).continuous.continuousAt, tendsto_const_nhds⟩
  refine TauCeti.w1p0Submodule_subset_of_isClosed
    ((TauCeti.mixedSubmodule_isClosed (mu := volume) (Omega := annEuc r R) _).preimage hcont)
    (fun φ ↦ ?_) hw
  let ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ((φ x : ℝ) : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hdisj : Disjoint (tsupport ψ) (Metric.sphere 0 R) := Set.disjoint_left.mpr fun x hx hxΓ ↦
    hBΓ x hxΓ (φ.tsupport_subset (tsupport_comp_subset Complex.ofReal_zero (φ : _ → ℝ) hx))
  have heq : TauCeti.W12Complex.mk (TauCeti.W1p.restrictL hΩB
        (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ)) 0 =
      TauCeti.W12Complex.ofSmoothCompactSupport (mu := volume) (Omega := annEuc r R) hψ hψc := by
    refine TauCeti.W12Complex.ext_value (Lp.ext ?_)
    have h0 : TauCeti.W1p.value (0 : TauCeti.W1p volume (annEuc r R) 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    filter_upwards [TauCeti.W12Complex.value_apply_ae _,
      TauCeti.W12Complex.value_ofSmoothCompactSupport_ae
        (mu := volume) (Omega := annEuc r R) hψ hψc,
      TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) hΩB φ,
      Lp.coeFn_zero ℝ 2 (volume.restrict (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))))]
      with x h1 h2 h3 hz
    rw [h1, h2, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h3, h0, hz, Pi.zero_apply]
    simp [ψ]
  change TauCeti.W12Complex.mk _ 0 ∈ TauCeti.mixedSubmodule volume (annEuc r R) (Metric.sphere 0 R)
  rw [heq]; exact TauCeti.ofSmoothCompactSupport_mem_mixedSubmodule hψ hψc hdisj

/-- `kappaFirst 1 r R ^ 2` is a weak Sobolev mixed Neumann–Dirichlet eigenvalue on
`TauCeti.mixedSubmodule volume (TauCeti.openAnnulus r R) (Metric.sphere 0 R)`. -/
theorem isWeakMixedNDEigenvalue_kappaFirst_sq {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    IsWeakMixedNDEigenvalue r R (kappaFirst 1 r R ^ 2) := by
  rw [isWeakMixedNDEigenvalue_def]
  let Ω := annEuc r R
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hΩB : Ω ≤ B := fun p hp ↦ by
    change p ∈ Metric.ball 0 R
    simpa [Metric.mem_ball, dist_zero_right] using (TauCeti.mem_openAnnulus.mp hp).2
  let κ := kappaFirst 1 r R; let F₀ := mixedBesselProfile 1 r κ
  have hκ : 0 < κ := kappaFirst_pos le_rfl hr hR
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ TauCeti.positiveCutoff r F₀ ‖p‖
  have hg_c1 : ContDiff ℝ 1 (TauCeti.positiveCutoff r F₀) := TauCeti.contDiff_positiveCutoff hr
    fun t ht ↦ (contDiffAt_mixedBesselProfile_one hκ ht).of_le (by simp)
  have hG_c1 : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.mpr fun p ↦ by
    by_cases hp : p = 0
    · subst hp; exact contDiffAt_const.congr_of_eventuallyEq <| by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
          (by positivity : 0 < r / 4)] with q hq
        exact TauCeti.positiveCutoff_of_le hr F₀ (mem_ball_zero_iff.mp hq).le
    · exact hg_c1.contDiffAt.comp p (contDiffAt_id.norm ℝ hp)
  have hG_bdy : ∀ p ∈ frontier (B : Set (EuclideanSpace ℝ (Fin 2))), G p = 0 := fun p hp ↦ by
    have hnorm : ‖p‖ = R := by
      simpa [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hp
    have hFR : F₀ R = 0 := (isSLEigenfunction_iff.mp
      (isSLEigenfunction_mixedBesselProfile_kappaFirst (m := 1) le_rfl hr hR)).2.2.2.1
    dsimp only [G]; rw [hnorm, TauCeti.positiveCutoff_of_ge hr F₀ (by linarith : r / 2 ≤ R), hFR]
  obtain ⟨U_B, hUB_val, hUB_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := B) (p := 2) isOpen_univ hG_c1.contDiffOn
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) Metric.ball_subset_closedBall
      (subset_univ _)
  let u₀ : TauCeti.W12Complex volume Ω := TauCeti.W12Complex.mk (TauCeti.W1p.restrictL hΩB U_B) 0
  have hu₀_mem : u₀ ∈ TauCeti.mixedSubmodule volume Ω (Metric.sphere 0 R) :=
    restrictL_real_mem_mixedSubmodule hΩB (fun x hx hxB ↦ by
      have hxs : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have hxb : ‖x‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hxB
      linarith)
      (TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
        Metric.isBounded_ball hG_c1.continuous.continuousOn hG_bdy hUB_val)
  have hG_grad_F₀ : ∀ p : EuclideanSpace ℝ (Fin 2), r / 2 < ‖p‖ →
      ∇ G p = (deriv F₀ ‖p‖ * ‖p‖⁻¹) • p := fun p hp ↦ by
    have hev : G =ᶠ[𝓝 p] fun x ↦ F₀ ‖x‖ :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hp)
        fun x hx ↦ TauCeti.positiveCutoff_of_ge hr F₀ hx.le
    have hF₀_d : HasDerivAt F₀ (deriv F₀ ‖p‖) ‖p‖ :=
      ((contDiffAt_mixedBesselProfile_one (r := r) hκ (by linarith)).differentiableAt
        (by simp)).hasDerivAt
    have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ F₀ ‖x‖)
        ((deriv F₀ ‖p‖ * ‖p‖⁻¹) • innerSL ℝ p) p :=
      (hF₀_d.comp_hasFDerivAt p (TauCeti.hasFDerivAt_norm_of_ne (norm_pos_iff.mp (by linarith)))
        ).congr_fderiv (by ext v; simp [mul_smul, smul_eq_mul])
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [_root_.toDual_gradient, hev.fderiv_eq, hfd.fderiv, map_smul]; rfl
  have hmono : ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      ae (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hΩB) le_rfl)
  have hu₀_val : ∀ᵐ p ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.W1p.value u₀.re p = F₀ ‖p‖ := by
    filter_upwards [TauCeti.W1p.value_restrictL_ae hΩB U_B, hUB_val.filter_mono hmono,
      ae_restrict_mem Ω.isOpen.measurableSet] with p h1 h2 hp
    exact h1.trans (h2.trans (TauCeti.positiveCutoff_of_ge hr F₀
      (by linarith [(TauCeti.mem_openAnnulus.mp hp).1])))
  have hu₀_grad : ∀ᵐ p ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      u₀.gradRe p = (deriv F₀ ‖p‖ * ‖p‖⁻¹) • p := by
    rw [TauCeti.W12Complex.gradRe_def]
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae hΩB U_B, hUB_grad.filter_mono hmono,
      ae_restrict_mem Ω.isOpen.measurableSet] with p h1 h2 hp
    exact h1.trans (h2.trans (hG_grad_F₀ p (by linarith [(TauCeti.mem_openAnnulus.mp hp).1])))
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hnorm0 : ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))), F₀ ‖p‖ ^ 2 = 0 := by
      rw [← lp_norm_sq_real_eq_integral hu₀_val, h0, TauCeti.W12Complex.re_zero,
        ← TauCeti.W1p.valueL_apply, map_zero, norm_zero, zero_pow two_ne_zero]
    linarith [integral_annEuc_radial_sq_pos hr hR (contDiffOn_mixedBesselProfile hr hκ).continuousOn
      (ρ₀ := (r + R) / 2) ⟨by linarith, by linarith⟩
      (mixedBesselProfile_kappaFirst_pos le_rfl hr hR ⟨by linarith, by linarith⟩).ne']
  refine ⟨u₀, hu₀_mem, hu₀_ne, fun v hv ↦ ?_⟩
  have him0 : u₀.gradIm = 0 ∧ TauCeti.W1p.value u₀.im = 0 := by
    rw [TauCeti.W12Complex.gradIm_def]
    exact ⟨by rw [← TauCeti.W1p.gradientL_apply]; exact map_zero _,
      by rw [← TauCeti.W1p.valueL_apply]; exact map_zero _⟩
  rw [him0.1, him0.2, inner_zero_left, inner_zero_left, add_zero, add_zero]
  let reL := TauCeti.W12Complex.reL (mu := volume) (Omega := Ω)
  let valL := TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
  let gReL := TauCeti.W12Complex.gradReL (mu := volume) (Omega := Ω)
  have hE_closed : IsClosed {w : TauCeti.W12Complex volume Ω |
      ⟪u₀.gradRe, gReL w⟫_ℝ = κ ^ 2 * ⟪TauCeti.W1p.value u₀.re, valL (reL w)⟫_ℝ} :=
    isClosed_eq (continuous_const.inner gReL.continuous)
      (continuous_const.mul (continuous_const.inner (valL.continuous.comp reL.continuous)))
  have hmem : v ∈ {w : TauCeti.W12Complex volume Ω |
      ⟪u₀.gradRe, gReL w⟫_ℝ = κ ^ 2 * ⟪TauCeti.W1p.value u₀.re, valL (reL w)⟫_ℝ} := by
    refine mixedSubmodule_subset_of_isClosed hE_closed (fun φ hφ hcpt hdisj ↦ ?_) hv
    obtain ⟨hvre, _, hgre, _⟩ := ofSmoothCompactSupport_ae (r := r) (R := R) hφ hcpt
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (φ p).re
    have hψ_c1 : ContDiff ℝ 1 ψ := (Complex.reCLM.contDiff.comp hφ).of_le (by simp)
    have hψR : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = R → ψ p = 0 := fun p hp ↦ by
      simp [ψ, image_eq_zero_of_notMem_tsupport fun hts ↦
        Set.disjoint_left.mp hdisj hts (by simpa [Metric.mem_sphere] using hp)]
    change ⟪u₀.gradRe, gReL (TauCeti.W12Complex.ofSmoothCompactSupport hφ hcpt)⟫_ℝ =
      κ ^ 2 * ⟪TauCeti.W1p.value u₀.re,
        valL (reL (TauCeti.W12Complex.ofSmoothCompactSupport hφ hcpt))⟫_ℝ
    simp only [gReL, valL, reL, TauCeti.W12Complex.gradReL_apply, TauCeti.W1p.valueL_apply,
      TauCeti.W12Complex.reL_apply]
    have hLHS_ae : ⟪u₀.gradRe, (TauCeti.W12Complex.ofSmoothCompactSupport
        (mu := volume) (Omega := annEuc r R) hφ hcpt).gradRe⟫_ℝ =
        ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪(deriv F₀ ‖p‖ * ‖p‖⁻¹) • p, ∇ ψ p⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hu₀_grad, hgre] with p h1 h2; rw [h1, h2]
    have hRHS_ae : κ ^ 2 * ⟪TauCeti.W1p.value u₀.re, TauCeti.W1p.value
        (TauCeti.W12Complex.ofSmoothCompactSupport
          (mu := volume) (Omega := annEuc r R) hφ hcpt).re⟫_ℝ =
        ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))), κ ^ 2 * (F₀ ‖p‖ * ψ p) := by
      rw [L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hu₀_val, hvre] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
    rw [hLHS_ae, hRHS_ae]
    have hsl := isSturmLiouvilleSolOn_mixedBesselProfile (m := 1) le_rfl hr hκ (R := R)
    have hF₀'_c : ContinuousOn (deriv F₀) (Icc r R) :=
      (hsl.continuousOn_right.div (continuousOn_id.pow _) fun t ht ↦
        (pow_pos (hr.trans_le ht.1) _).ne').congr fun t ht ↦
        (mul_div_cancel_left₀ _ (pow_pos (hr.trans_le ht.1) _).ne').symm
    have hgrad_ψ_c : Continuous (∇ ψ) := (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hψ_c1.continuous_fderiv one_ne_zero)
    rw [integral_annEuc_eq_polar hr hR (f := fun p ↦ ⟪(deriv F₀ ‖p‖ * ‖p‖⁻¹) • p, ∇ ψ p⟫_ℝ)
        ((((hF₀'_c.comp continuous_norm.continuousOn fun _ hp ↦ hp).mul
          ((continuous_norm.continuousOn (s := {p : EuclideanSpace ℝ (Fin 2) | r ≤ ‖p‖ ∧ ‖p‖ ≤ R})
            ).inv₀ fun _ hp ↦ (hr.trans_le hp.1).ne')).smul
          continuousOn_id).inner hgrad_ψ_c.continuousOn),
      integral_annEuc_eq_polar hr hR (f := fun p ↦ κ ^ 2 * (F₀ ‖p‖ * ψ p))
        (continuousOn_const.mul (((contDiffOn_mixedBesselProfile hr hκ).continuousOn.comp
          continuous_norm.continuousOn fun _ hp ↦ hp).mul hψ_c1.continuous.continuousOn))]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hF₀'_r : deriv F₀ r = 0 :=
      (((contDiffAt_mixedBesselProfile_one hκ hr).differentiableAt (by simp)).hasDerivAt
        |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hR r (left_mem_Icc.mpr hR.le))).symm.trans
        ((hasDerivWithinAt_mixedBesselProfile_left (m := 1) le_rfl hr hκ).derivWithin
          (uniqueDiffOn_Icc hR r (left_mem_Icc.mpr hR.le)))
    let v_θ : ℝ → ℝ := fun t ↦ ψ (complexToEuclidean (circleMap 0 t θ))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := fun ρ ↦ ρ * deriv F₀ ρ) (u' := fun ρ ↦ -(κ ^ 2 * ρ * F₀ ρ))
      (v := v_θ) (v' := fun ρ ↦ ⟪∇ ψ (complexToEuclidean (circleMap 0 ρ θ)),
        complexToEuclidean (Complex.exp (θ * Complex.I))⟫_ℝ)
      (fun ρ hρ ↦ by
        rw [uIcc_of_le hR.le] at hρ ⊢
        simpa only [Nat.mul_one, Nat.reduceSub, pow_one] using hsl.hasDerivWithinAt_right hρ)
      (fun ρ _ ↦
        (hasDerivAt_comp_circleMap_euc (hψ_c1.differentiable one_ne_zero _)).hasDerivWithinAt)
      (((continuousOn_const.mul continuousOn_id).mul
        (contDiffOn_mixedBesselProfile hr hκ).continuousOn).neg.intervalIntegrable_of_Icc hR.le)
      (((hgrad_ψ_c.comp (contDiff_circleMap_radial θ).continuous).inner
        continuous_const).intervalIntegrable r R)
    rw [show v_θ R = 0 from hψR _ (by
      rw [complexToEuclidean.norm_map, norm_circleMap_zero, abs_of_pos (hr.trans hR)]),
      mul_zero, hF₀'_r, mul_zero, zero_mul, sub_self, zero_sub] at hibp
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
      ← intervalIntegral.integral_of_le hR.le,
      show ∫ ρ in r..R, ⟪(deriv F₀ ‖complexToEuclidean (circleMap 0 ρ θ)‖ *
          ‖complexToEuclidean (circleMap 0 ρ θ)‖⁻¹) • complexToEuclidean (circleMap 0 ρ θ),
          ∇ ψ (complexToEuclidean (circleMap 0 ρ θ))⟫_ℝ * ρ =
        ∫ ρ in r..R, (ρ * deriv F₀ ρ) * ⟪∇ ψ (complexToEuclidean (circleMap 0 ρ θ)),
          complexToEuclidean (Complex.exp (θ * Complex.I))⟫_ℝ from
        intervalIntegral.integral_congr fun ρ hρ ↦ by
          rw [uIcc_of_le hR.le] at hρ; have hρp : 0 < ρ := hr.trans_le hρ.1
          rw [show ‖complexToEuclidean (circleMap 0 ρ θ)‖ = ρ by
              rw [complexToEuclidean.norm_map, norm_circleMap_zero, abs_of_pos hρp],
            show complexToEuclidean (circleMap 0 ρ θ) =
              ρ • complexToEuclidean (Complex.exp (θ * Complex.I)) by
              rw [← map_smul, circleMap, zero_add, Complex.real_smul],
            smul_smul, inner_smul_left, real_inner_comm]
          simp only [conj_trivial]; field_simp [hρp.ne'],
      hibp, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [uIcc_of_le hR.le] at hρ
      rw [complexToEuclidean.norm_map, norm_circleMap_zero, abs_of_pos (hr.trans_le hρ.1)]; ring
  have hmem' : ⟪u₀.gradRe, gReL v⟫_ℝ = κ ^ 2 * ⟪TauCeti.W1p.value u₀.re, valL (reL v)⟫_ℝ := hmem
  simpa only [gReL, valL, reL, TauCeti.W12Complex.gradReL_apply, TauCeti.W1p.valueL_apply,
    TauCeti.W12Complex.reL_apply] using hmem'

/-! ### Part 4: 2D Dirichlet Eigenvalue of $A(r, R)$ & Section 3 `thm:KalajNorm` -/

/-- The open circular annulus $A(r, R)$ bundled as an `Opens ℂ`. -/
abbrev openAnnulusOpens (r R : ℝ) : Opens ℂ :=
  ⟨Complex.openAnnulus r R, Complex.isOpen_openAnnulus r R⟩

private lemma contDiffAt_dirichletBesselProfile {r k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    ContDiffAt ℝ ∞ (dirichletBesselProfile r k) ρ := by
  rw [funext (dirichletBesselProfile_def r k)]; exact contDiffAt_bessel0_comb _ _ hk hρ

private lemma dirichlet_picone_Icc {r R a b : ℝ} (hr : 0 < r) (ha : r < a) (hab : a ≤ b)
    (hb : b < R) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hua : u a = 0) (hub : u b = 0) :
    dirichletBesselRoot r R ^ 2 * ∫ ρ in a..b, u ρ ^ 2 * ρ ≤
      ∫ ρ in a..b, deriv u ρ ^ 2 * ρ := by
  let k₁ := dirichletBesselRoot r R; let w₀ := dirichletBesselProfile r k₁
  have hR : r < R := ha.trans (hab.trans_lt hb); have hk₁ : 0 < k₁ := dirichletBesselRoot_pos hr hR
  have hsl := isSturmLiouvilleSolOn_dirichletBesselProfile hr hk₁ (R := R)
  have hw_pos : ∀ ρ ∈ Icc a b, 0 < w₀ ρ := fun ρ hρ ↦
    dirichletBesselProfile_root_pos hr hR ⟨ha.trans_le hρ.1, hρ.2.trans_lt hb⟩
  have hsub : Icc a b ⊆ Icc r R := Icc_subset_Icc ha.le hb.le
  have hw'_c : ContinuousOn (deriv w₀) (Icc a b) :=
    ((hsl.continuousOn_right.div continuousOn_id fun t ht ↦ (hr.trans_le ht.1).ne').congr
      fun t ht ↦ (mul_div_cancel_left₀ _ (hr.trans_le ht.1).ne').symm).mono hsub
  let G : ℝ → ℝ := fun t ↦ (t * deriv w₀ t / w₀ t) * u t ^ 2
  let G' : ℝ → ℝ := fun t ↦
    (deriv u t ^ 2 - k₁ ^ 2 * u t ^ 2 - (deriv u t - (deriv w₀ t / w₀ t) * u t) ^ 2) * t
  have hG_d : ∀ t ∈ Icc a b, HasDerivWithinAt G (G' t) (Icc a b) t := fun t ht ↦ by
    have hne := (hw_pos t ht).ne'
    have hw_d : HasDerivWithinAt w₀ (deriv w₀ t) (Icc a b) t :=
      (((contDiffAt_dirichletBesselProfile hk₁ (hr.trans (ha.trans_le ht.1))).differentiableAt
        (by simp)).hasDerivAt).hasDerivWithinAt
    refine ((((hsl.hasDerivWithinAt_right (hsub ht)).mono hsub).div hw_d hne).mul
      (((hu.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt).pow 2)).congr_deriv ?_
    change (-(k₁ ^ 2 * t * w₀ t) * w₀ t - t * deriv w₀ t * deriv w₀ t) / w₀ t ^ 2 * u t ^ 2 +
        t * deriv w₀ t / w₀ t * (2 * u t ^ (2 - 1) * deriv u t) = G' t
    dsimp only [G']; field_simp [hne]; ring
  have hG'_c : ContinuousOn G' (Icc a b) :=
    ((((hu.continuous_deriv le_rfl).continuousOn.pow 2).sub
      ((continuousOn_const (c := k₁ ^ 2)).mul (hu.continuous.continuousOn.pow 2))).sub
      (((hu.continuous_deriv le_rfl).continuousOn.sub
        ((hw'_c.div ((contDiffOn_dirichletBesselProfile hr hk₁).continuousOn.mono hsub)
          fun t ht ↦ (hw_pos t ht).ne').mul hu.continuous.continuousOn)).pow 2)).mul continuousOn_id
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht ↦ (hG_d t ht).continuousWithinAt)
    (fun t ht ↦ (hG_d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hG'_c.intervalIntegrable_of_Icc hab)
  rw [show G b = 0 by simp [G, hub], show G a = 0 by simp [G, hua], sub_self] at hftc
  have hi_u' : IntervalIntegrable (fun t ↦ deriv u t ^ 2 * t) volume a b :=
    (((hu.continuous_deriv le_rfl).pow 2).mul continuous_id).intervalIntegrable a b
  have hi_u : IntervalIntegrable (fun t ↦ k₁ ^ 2 * (u t ^ 2 * t)) volume a b :=
    (continuous_const.mul ((hu.continuous.pow 2).mul continuous_id)).intervalIntegrable a b
  have hmono : (∫ t in a..b, G' t) ≤ ∫ t in a..b, (deriv u t ^ 2 * t - k₁ ^ 2 * (u t ^ 2 * t)) :=
    intervalIntegral.integral_mono_on hab (hG'_c.intervalIntegrable_of_Icc hab) (hi_u'.sub hi_u)
      fun t ht ↦ by
        dsimp only [G']
        nlinarith [sq_nonneg (deriv u t - deriv w₀ t / w₀ t * u t),
          (hr.trans (ha.trans_le ht.1)).le]
  rw [hftc, intervalIntegral.integral_sub hi_u' hi_u, intervalIntegral.integral_const_mul] at hmono
  change k₁ ^ 2 * ∫ ρ in a..b, u ρ ^ 2 * ρ ≤ ∫ ρ in a..b, deriv u ρ ^ 2 * ρ; linarith

private lemma annulusFirstDirichletEigenvalue_le {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hcoeff : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (0 : EuclideanSpace ℝ (Fin 2)) 0) ⊤
      (volume.restrict (opensToEuclidean (openAnnulusOpens r R) : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff)) :
    TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive ≤ dirichletBesselRoot r R ^ 2 := by
  let Ω := opensToEuclidean (openAnnulusOpens r R)
  have hΩ_eq : Ω = annEuc r R := opensToEuclidean_openAnnulus r R
  let k₁ := dirichletBesselRoot r R; let w₀ := dirichletBesselProfile r k₁
  let W₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ w₀ ‖p‖
  have hk₁ : 0 < k₁ := dirichletBesselRoot_pos hr hR
  have hcl_sub : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | r ≤ ‖p‖ ∧ ‖p‖ ≤ R} :=
    closure_minimal (fun p hp ↦ by
      rw [hΩ_eq] at hp
      exact ⟨(TauCeti.mem_openAnnulus.mp hp).1.le, (TauCeti.mem_openAnnulus.mp hp).2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hW₀_c2 : ContDiffOn ℝ 2 W₀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := fun p hp ↦ by
    rw [hΩ_eq] at hp; have hp1 := (TauCeti.mem_openAnnulus.mp hp).1
    exact (((contDiffAt_dirichletBesselProfile hk₁ (hr.trans hp1)).comp p
      (contDiffAt_id.norm ℝ (norm_pos_iff.mp (hr.trans hp1)))).of_le (by simp)).contDiffWithinAt
  have hW₀_cl : ContinuousOn W₀ (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := fun p hp ↦
    ((contDiffAt_dirichletBesselProfile hk₁ (hr.trans_le (hcl_sub hp).1)).continuousAt.comp
      continuous_norm.continuousAt).continuousWithinAt
  have hW₀_fr : ∀ p ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), W₀ p = 0 := fun p hp ↦ by
    have hcl := hcl_sub hp.1
    have hnot : ¬ (r < ‖p‖ ∧ ‖p‖ < R) := fun hlt ↦
      hp.2 (Ω.isOpen.interior_eq.symm ▸ (hΩ_eq.symm ▸ TauCeti.mem_openAnnulus.mpr hlt))
    rcases hcl.1.eq_or_lt with hpr | hpr
    · dsimp only [W₀, w₀, k₁]; rw [← hpr]; exact dirichletBesselProfile_root_left
    · have hpR : ‖p‖ = R := le_antisymm hcl.2 (not_lt.mp fun hlt ↦ hnot ⟨hpr, hlt⟩)
      dsimp only [W₀, w₀, k₁]; rw [hpR]; exact dirichletBesselProfile_root_right hr hR
  have hW₀_Δ : ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), Δ W₀ p = -(k₁ ^ 2) * W₀ p := by
    intro p hp; rw [hΩ_eq] at hp; have hpm := TauCeti.mem_openAnnulus.mp hp
    have hρ : 0 < ‖p‖ := hr.trans hpm.1
    have hw_c2 : ContDiffAt ℝ 2 w₀ ‖p‖ := (contDiffAt_dirichletBesselProfile hk₁ hρ).of_le (by simp)
    have hode : deriv (fun t ↦ t * deriv w₀ t) ‖p‖ = -(k₁ ^ 2 * ‖p‖ * w₀ ‖p‖) :=
      (((isSturmLiouvilleSolOn_dirichletBesselProfile hr hk₁ (R := R)).hasDerivWithinAt_right
        (Ioo_subset_Icc_self hpm)).hasDerivAt (Icc_mem_nhds hpm.1 hpm.2)).deriv
    exact (laplacian_radial_euclidean (norm_pos_iff.mp hρ) hw_c2).trans
      (laplacian_radial_sl_eq hρ hw_c2 hode)
  obtain ⟨u, hu_ae, hu_eig⟩ := TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := volume)
    (isBounded_opensToEuclidean (Ω := openAnnulusOpens r R) (Complex.isBounded_openAnnulus r R))
    hW₀_c2 hW₀_cl hW₀_fr hW₀_Δ
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hint0 : ∫ p in (annEuc r R : Set (EuclideanSpace ℝ (Fin 2))), W₀ p ^ 2 = 0 := by
      rw [← congrArg SetLike.coe hΩ_eq, ← lp_norm_sq_real_eq_integral hu_ae, h0,
        ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero,
        zero_pow two_ne_zero]
    linarith [integral_annEuc_radial_sq_pos hr hR
      (contDiffOn_dirichletBesselProfile hr hk₁).continuousOn (ρ₀ := (r + R) / 2)
      ⟨by linarith, by linarith⟩
      (dirichletBesselProfile_root_pos hr hR ⟨by linarith, by linarith⟩).ne']
  exact TauCeti.PDE.firstDirichletEigenvalue_le hcoeff hcoercive
    ((TauCeti.PDE.isDirichletEigenvalue_iff _).mpr ⟨u, hu_ne, hu_eig⟩)

private lemma le_annulusFirstDirichletEigenvalue {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hcoeff : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (0 : EuclideanSpace ℝ (Fin 2)) 0) ⊤
      (volume.restrict (opensToEuclidean (openAnnulusOpens r R) : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff)) :
    dirichletBesselRoot r R ^ 2 ≤ TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive := by
  let Ω := opensToEuclidean (openAnnulusOpens r R)
  have hΩ_eq : Ω = annEuc r R := opensToEuclidean_openAnnulus r R
  have hsymm : ∀ u v : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u : TauCeti.W1p volume Ω 2)
        (v : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (v : TauCeti.W1p volume Ω 2)
        (u : TauCeti.W1p volume Ω 2) := fun _ _ ↦ by
    simp only [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_comm]
  refine (TauCeti.PDE.isGreatest_firstDirichletEigenvalue hcoeff hcoercive
    hsymm (nonempty_opensToEuclidean (Complex.openAnnulus_nonempty hr.le hR))).2 fun u ↦ ?_
  change dirichletBesselRoot r R ^ 2 * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u : TauCeti.W1p volume Ω 2)
      (u : TauCeti.W1p volume Ω 2)
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
  have hclosed : IsClosed {w : TauCeti.W1p volume Ω 2 |
      dirichletBesselRoot r R ^ 2 * ‖TauCeti.W1p.valueL w‖ ^ 2 ≤
        ‖TauCeti.W1p.gradientL w‖ ^ 2} :=
    isClosed_le (continuous_const.mul ((continuous_pow 2).comp
        (continuous_norm.comp TauCeti.W1p.valueL.continuous)))
      ((continuous_pow 2).comp (continuous_norm.comp TauCeti.W1p.gradientL.continuous))
  have hmem : (u : TauCeti.W1p volume Ω 2) ∈ {w : TauCeti.W1p volume Ω 2 |
      dirichletBesselRoot r R ^ 2 * ‖TauCeti.W1p.valueL w‖ ^ 2 ≤
        ‖TauCeti.W1p.gradientL w‖ ^ 2} := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.2
    change dirichletBesselRoot r R ^ 2 *
        ‖TauCeti.W1p.valueL (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradientL (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2
    rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
      lp_norm_sq_real_eq_integral (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ),
      TauCeti.W1p.gradient_ofTestFunctionₗ,
      lp_norm_sq_eq_integral (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ),
      congrArg SetLike.coe hΩ_eq]
    rcases (tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)).eq_empty_or_nonempty with hKe | hKne
    · have hφ0 : ∀ p, φ p = 0 := fun p ↦ image_eq_zero_of_notMem_tsupport (by rw [hKe]; simp)
      simp [hφ0, setIntegral_nonneg (annEuc r R).isOpen.measurableSet fun _ _ ↦ sq_nonneg _]
    · obtain ⟨p_min, hp_min, hmin⟩ :=
        φ.hasCompactSupport.exists_isMinOn hKne continuous_norm.continuousOn
      obtain ⟨p_max, hp_max, hmax⟩ :=
        φ.hasCompactSupport.exists_isMaxOn hKne continuous_norm.continuousOn
      have hmin_gt : r < ‖p_min‖ :=
        (TauCeti.mem_openAnnulus.mp (hΩ_eq ▸ φ.tsupport_subset hp_min)).1
      have hmax_lt : ‖p_max‖ < R :=
        (TauCeti.mem_openAnnulus.mp (hΩ_eq ▸ φ.tsupport_subset hp_max)).2
      have hle_mm : ‖p_min‖ ≤ ‖p_max‖ := hmin hp_max
      let a := (r + ‖p_min‖) / 2; let b := (‖p_max‖ + R) / 2
      have ha : r < a := by dsimp only [a]; linarith
      have hab : a ≤ b := by dsimp only [a, b]; linarith
      have hb : b < R := by dsimp only [b]; linarith
      have hφ_out : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ∉ Ioo a b → φ p = 0 := fun p hp ↦
        image_eq_zero_of_notMem_tsupport fun hpK ↦ by
          have h1 : ‖p_min‖ ≤ ‖p‖ := hmin hpK; have h2 : ‖p‖ ≤ ‖p_max‖ := hmax hpK
          exact hp ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
      refine integral_annEuc_le_of_radial_slice hr hR (φ.contDiff.of_le (by simp)) fun θ _ ↦ ?_
      let u_θ : ℝ → ℝ := fun t ↦ φ (complexToEuclidean (circleMap 0 t θ))
      have hu_c1 : ContDiff ℝ 1 u_θ :=
        (φ.contDiff.of_le (by simp)).comp ((contDiff_circleMap_radial θ).of_le (by simp))
      have hu_out : ∀ ρ : ℝ, 0 < ρ → ρ ∉ Ioo a b → u_θ ρ = 0 := fun ρ hρ hnot ↦
        hφ_out _ (by rwa [complexToEuclidean.norm_map, norm_circleMap_zero, abs_of_pos hρ])
      have hpic := dirichlet_picone_Icc hr ha hab hb hu_c1
        (hu_out a (hr.trans ha) fun h ↦ h.1.ne rfl)
        (hu_out b (hr.trans (ha.trans_le hab)) fun h ↦ h.2.ne rfl)
      have hL_eq : ∫ ρ in Ioo r R, u_θ ρ ^ 2 * ρ = ∫ ρ in a..b, u_θ ρ ^ 2 * ρ := by
        rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun ρ ↦ ?_)
        by_cases hρab : ρ ∈ Ioo a b
        · have hρrR : ρ ∈ Ioo r R := ⟨ha.trans hρab.1, hρab.2.trans hb⟩
          rw [indicator_of_mem hρrR, indicator_of_mem hρab]
        · rw [indicator_of_notMem hρab]
          by_cases hρrR : ρ ∈ Ioo r R
          · rw [indicator_of_mem hρrR, hu_out ρ (hr.trans hρrR.1) hρab]; simp
          · rw [indicator_of_notMem hρrR]
      have hR_le : ∫ ρ in a..b, deriv u_θ ρ ^ 2 * ρ ≤ ∫ ρ in Ioo r R, deriv u_θ ρ ^ 2 * ρ := by
        rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_mono_set
          ((((hu_c1.continuous_deriv le_rfl).pow 2).mul
            continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦
            mul_nonneg (sq_nonneg _) (hr.trans hρ.1).le)
          (Eventually.of_forall (Ioo_subset_Ioo ha.le hb.le))
      change dirichletBesselRoot r R ^ 2 * ∫ ρ in Ioo r R, u_θ ρ ^ 2 * ρ ≤
        ∫ ρ in Ioo r R, deriv u_θ ρ ^ 2 * ρ
      rw [hL_eq]; exact hpic.trans hR_le
  have hmem' : dirichletBesselRoot r R ^ 2 * ‖TauCeti.W1p.valueL (u : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradientL (u : TauCeti.W1p volume Ω 2)‖ ^ 2 := hmem
  simpa only [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply] using hmem'

/-- **First Dirichlet Laplacian eigenvalue of the circular annulus $A(r, R)$**:
$\lambda_1(A(r, R)) = k_1(r, R)^2$, where $k_1(r, R)$ is the smallest positive root of
$J_0(k r) Y_0(k R) - J_0(k R) Y_0(k r) = 0$ (`eq:k1def`). -/
theorem annulusFirstDirichletEigenvalue_eq_dirichletBesselRoot_sq {r R : ℝ}
    (hr : 0 < r) (hR : r < R) :
    domainFirstDirichletEigenvalue (openAnnulusOpens r R) (Complex.isBounded_openAnnulus r R) =
      dirichletBesselRoot r R ^ 2 := by
  have h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded
    (isBounded_opensToEuclidean (Ω := openAnnulusOpens r R) (Complex.isBounded_openAnnulus r R))
  rw [domainFirstDirichletEigenvalue_eq (openAnnulusOpens r R) _ h.choose h.choose_spec]
  exact le_antisymm
    (annulusFirstDirichletEigenvalue_le hr hR h.choose h.choose_spec)
    (le_annulusFirstDirichletEigenvalue hr hR h.choose h.choose_spec)

/-- $\sqrt{\lambda_1(A(r, R))} = k_1(r, R)$ for every circular annulus $0 < r < R$. -/
theorem sqrt_annulusFirstDirichletEigenvalue {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    Real.sqrt (domainFirstDirichletEigenvalue (openAnnulusOpens r R)
      (Complex.isBounded_openAnnulus r R)) = dirichletBesselRoot r R := by
  rw [annulusFirstDirichletEigenvalue_eq_dirichletBesselRoot_sq hr hR,
    Real.sqrt_sq (dirichletBesselRoot_pos hr hR).le]

/-- Sharp $L^2$ norm of the literal Dirichlet–Cauchy operator on a circular annulus $A(r, R)$:
$\|\mathcal{C}_{A(r, R)}\| = 1 / (2 k_1(r, R))$. -/
theorem norm_dirichletCauchyOp_annulus {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖dirichletCauchyOp (openAnnulusOpens r R) (Complex.isBounded_openAnnulus r R)‖ =
      1 / (2 * dirichletBesselRoot r R) := by
  rw [norm_dirichletCauchyOp _ _ (Complex.openAnnulus_nonempty hr.le hR),
    sqrt_annulusFirstDirichletEigenvalue hr hR]

/-- Sharp $L^2$ norm of the rescaled Dirichlet–Cauchy operator $(-4)\mathcal{C}_{A(r, R)}$ on a
circular annulus $A(r, R)$ (`thm:KalajNorm`, `rem:Normalization`):
$\|(-4)\mathcal{C}_{A(r, R)}\| = 2 / k_1(r, R)$. -/
theorem norm_normalizedDirichletCauchyOp_annulus {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖normalizedDirichletCauchyOp (openAnnulusOpens r R) (Complex.isBounded_openAnnulus r R)‖ =
      2 / dirichletBesselRoot r R := by
  rw [norm_normalizedDirichletCauchyOp _ _ (Complex.openAnnulus_nonempty hr.le hR),
    sqrt_annulusFirstDirichletEigenvalue hr hR]

/-- Disproof of the literal `2 / k_1` formula for `dirichletCauchyOp` on $A(r, R)$ under
$-\Delta u = g$ and $\partial_z = \frac{1}{2}(\partial_x - i\partial_y)$. -/
theorem norm_dirichletCauchyOp_annulus_ne_two_div {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖dirichletCauchyOp (openAnnulusOpens r R) (Complex.isBounded_openAnnulus r R)‖ ≠
      2 / dirichletBesselRoot r R := by
  rw [← sqrt_annulusFirstDirichletEigenvalue hr hR]
  exact norm_dirichletCauchyOp_ne_two_div_sqrt _ _ (Complex.openAnnulus_nonempty hr.le hR)

/-- Sharp comparison $\kappa_{1,1}(r, R) \le k_1(r, R)$ between the first mixed Neumann–Dirichlet
and first Dirichlet radial Bessel roots on every circular annulus $0 < r < R$. -/
theorem kappaFirst_one_le_dirichletBesselRoot {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    kappaFirst 1 r R ≤ dirichletBesselRoot r R := by
  have hge := cauchyTransformL2_norm_ge_two_div_sqrt (openAnnulusOpens r R)
    (Complex.isBounded_openAnnulus r R) (Complex.openAnnulus_nonempty hr.le hR)
  have hnorm : ‖cauchyTransformL2 (openAnnulusOpens r R : Set ℂ)
      (openAnnulusOpens r R).isOpen.measurableSet (Complex.isBounded_openAnnulus r R)‖ =
      2 / kappaFirst 1 r R := by
    rw [show cauchyTransformL2 (openAnnulusOpens r R : Set ℂ)
        (openAnnulusOpens r R).isOpen.measurableSet (Complex.isBounded_openAnnulus r R) =
        annulusCauchyOp r R from (annulusCauchyOp_def r R).symm,
      norm_annulusCauchyOp_eq_two_div_kappaFirst_one hr hR]
  rw [sqrt_annulusFirstDirichletEigenvalue hr hR, hnorm] at hge
  have hk := dirichletBesselRoot_pos hr hR
  have hκ := kappaFirst_pos le_rfl hr hR
  rw [div_le_div_iff₀ hk hκ] at hge; linarith

end Papers.arxiv_2602_13734

end
