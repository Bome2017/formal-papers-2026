module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Palaisti, "Local Nonconvexity
   Indices for \(C^{1,1}\) Functions via Generalized Hessians", arXiv:2605.08491,
   https://arxiv.org/abs/2605.08491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2605_08491.GeneralizedHessian

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Topology.MetricSpace.Holder

/-!
# Mollification Consistency and Generalized Hessian Sum Rule

Formalization of Section 8 (Proposition 8.1, `\label{prop:mollification}`) and the supporting
Clarke avoidance and sum-rule machinery (used in Proposition 5.5, `\label{prop:sum}`) of
Marina Palaisti, *Local Nonconvexity Indices for \(C^{1,1}\) Functions via Generalized Hessians*
(`arXiv:2605.08491`).

## Main declarations

* `IsMollifier`, `isMollifier_def`, `isMollifier_iff`, `exists_isMollifier`: smooth compactly
  supported nonnegative unit-mass mollifier kernels on `EuclideanSpace ℝ (Fin d)`.
* `scaledMollifier`, `mollify`, `scaledMollifier_def`, `mollify_def`, `scaledMollifier_nonneg`,
  `tsupport_scaledMollifier_subset`, `hasCompactSupport_scaledMollifier`,
  `contDiff_scaledMollifier`, `integral_scaledMollifier_eq_one`: rescaled mollifier kernels
  `\varphi_\varepsilon` and mollifications `h_\varepsilon = h * \varphi_\varepsilon`.
* `exists_ball_contDiffOn_mollify`, `hessianMatrix_mollify_apply`,
  `trace_transpose_mul_hessianMatrix_mollify`, `dotProduct_hessianMatrix_mollify_mulVec`: local
  smoothness of `mollify φ ε h` and integral representations of its Hessian entries, matrix inner
  products, and quadratic forms.
* `mem_generalizedHessian_of_tendsto_mollify`,
  `spectralNonconvexity_mem_locInterval_of_tendsto_mollify`,
  `mem_generalizedHessian_of_tendsto_mollify_nhdsWithin`: one-sided mollification consistency
  showing that cluster points of `D^2 h_\varepsilon(x_\varepsilon)` belong to `\Hess(h; x)` and
  their spectral nonconvexity values lie in `\mathcal{I}_h(x)`.
* `clarkeJacobian_eq_convexHull_bouligandJacobianAvoid`, `generalizedHessian_add_subset`:
  null-set avoidance for vector-valued Clarke generalized Jacobians and Minkowski sum inclusion
  `\Hess(h_1 + h_2; x) \subseteq \Hess(h_1; x) + \Hess(h_2; x)`.

## Source correspondence

Corresponds to Section 8 and the sum rule in Section 5.4 of `arXiv:2605.08491`:
* `\label{prop:mollification}`: `mem_generalizedHessian_of_tendsto_mollify`,
  `spectralNonconvexity_mem_locInterval_of_tendsto_mollify`,
  `mem_generalizedHessian_of_tendsto_mollify_nhdsWithin`.
* `\label{prop:sum}` (Clarke sum inclusion): `clarkeJacobian_eq_convexHull_bouligandJacobianAvoid`,
  `generalizedHessian_add_subset`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Convolution Topology Matrix InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2605_08491

/-! ### Mollifiers and Scaled Convolution -/

/-- A function `φ : EuclideanSpace ℝ (Fin d) → ℝ` is a standard mollifier when it is smooth
(`C^∞`), compactly supported, everywhere nonnegative, and has unit Lebesgue integral. -/
def IsMollifier {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧ ∫ z, φ z = 1

/-- Definitional unfolding of `IsMollifier`. -/
theorem isMollifier_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMollifier φ ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧ ∫ z, φ z = 1 :=
  Iff.rfl

/-- Logical characterization of `IsMollifier`. -/
@[simp, grind =]
theorem isMollifier_iff {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMollifier φ ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧ ∫ z, φ z = 1 :=
  Iff.rfl

/-- Existence of a standard mollifier on `EuclideanSpace ℝ (Fin d)` for every dimension `d`. -/
theorem exists_isMollifier (d : ℕ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsMollifier φ := by
  obtain ⟨f, -, hf_supp, hf_smooth, hf_range, hf_zero⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one)
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦ (hf_range (Set.mem_range_self z)).1
  have hf_int : Integrable f := hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp
  have hc_pos : 0 < ∫ z, f z :=
    integral_pos_of_integrable_nonneg_ne_zero hf_smooth.continuous hf_int hf_nonneg
      (by rw [hf_zero]; exact one_ne_zero)
  refine ⟨fun z ↦ (∫ w, f w)⁻¹ * f z, contDiff_const.mul hf_smooth, hf_supp.mul_left,
    fun z ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (hf_nonneg z), ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hc_pos.ne']

/-- Rescaled mollifier kernel
`\varphi_\varepsilon(z) = \varepsilon^{-d} \varphi(\varepsilon^{-1} z)`. -/
noncomputable def scaledMollifier {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ε ^ (-(d : ℤ)) * φ (ε⁻¹ • z)

/-- Mollification `(h * \varphi_\varepsilon)(y) = \int h(y - z) \varphi_\varepsilon(z) \, dz`. -/
noncomputable def mollify {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, h (y - z) * scaledMollifier φ ε z

/-- Definitional unfolding of `scaledMollifier`. -/
theorem scaledMollifier_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    scaledMollifier φ ε z = ε ^ (-(d : ℤ)) * φ (ε⁻¹ • z) := rfl

/-- Definitional unfolding of `mollify`. -/
theorem mollify_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    mollify φ ε h y = ∫ z, h (y - z) * scaledMollifier φ ε z := rfl

/-- Nonnegativity of `scaledMollifier φ ε z` for nonnegative scale `ε ≥ 0`. -/
theorem scaledMollifier_nonneg {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {ε : ℝ} (hε : 0 ≤ ε) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ scaledMollifier φ ε z :=
  mul_nonneg (zpow_nonneg hε _) (hφ.2.2.1 _)

/-- Topological support of `scaledMollifier φ ε` is contained in `(ε • ·) '' tsupport φ`
for `ε > 0`. -/
theorem tsupport_scaledMollifier_subset {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (scaledMollifier φ ε) ⊆ (fun w ↦ ε • w) '' tsupport φ := by
  let e := Homeomorph.smul (Units.mk0 ε hε.ne') (α := EuclideanSpace ℝ (Fin d))
  have himg : (fun w : EuclideanSpace ℝ (Fin d) ↦ ε • w) '' tsupport φ = e.symm ⁻¹' tsupport φ :=
    Homeomorph.image_eq_preimage_symm e (tsupport φ)
  rw [himg]
  refine closure_minimal (fun z hz ↦ ?_) ((isClosed_tsupport φ).preimage e.symm.continuous)
  rw [Function.mem_support, scaledMollifier_def] at hz
  exact subset_tsupport φ (right_ne_zero_of_mul hz)

/-- Compact support of `scaledMollifier φ ε` for `ε > 0`. -/
theorem hasCompactSupport_scaledMollifier {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsMollifier φ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (scaledMollifier φ ε) :=
  HasCompactSupport.of_support_subset_isCompact
    (hφ.2.1.isCompact.image (continuous_const_smul ε))
    ((subset_tsupport _).trans (tsupport_scaledMollifier_subset φ hε))

/-- Smoothness (`C^∞`) of `scaledMollifier φ ε` for any `ε : ℝ`. -/
theorem contDiff_scaledMollifier {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsMollifier φ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledMollifier φ ε) :=
  contDiff_const.mul (hφ.1.comp (contDiff_id.const_smul ε⁻¹))

/-- Unit integral `\int \varphi_\varepsilon = 1` for `ε > 0`. -/
theorem integral_scaledMollifier_eq_one {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsMollifier φ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, scaledMollifier φ ε z = 1 := by
  simp_rw [scaledMollifier_def]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume φ hε.le,
    finrank_euclideanSpace_fin, smul_eq_mul, zpow_neg, zpow_natCast,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hε.ne'), one_mul, hφ.2.2.2]

/-! ### Local Smoothness and Hessian Integral Representation -/

private lemma scaledMollifier_eq_zero_of_notMem_tsupport {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∉ tsupport (scaledMollifier φ ε)) :
    scaledMollifier φ ε z = 0 :=
  Function.notMem_support.mp fun h ↦ hz (subset_tsupport _ h)

private lemma fderiv_eq_zero_of_notMem_tsupport {d : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : EuclideanSpace ℝ (Fin d) → V) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∉ tsupport (fderiv ℝ g)) :
    fderiv ℝ g z = 0 :=
  Function.notMem_support.mp fun h ↦ hz (subset_tsupport _ h)

private lemma fderiv_phi_eq_zero_of_notMem_tsupport {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ tsupport φ) :
    fderiv ℝ φ y = 0 :=
  fderiv_eq_zero_of_notMem_tsupport φ fun h ↦ hy (tsupport_fderiv_subset ℝ h)

private lemma sub_smul_mem_closedBall {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hR : tsupport φ ⊆ Metric.closedBall 0 R)
    {u₀ y : EuclideanSpace ℝ (Fin d)} {ε r : ℝ} (hε : 0 ≤ ε) (hy : y ∈ tsupport φ)
    (hεR : ε * R ≤ r) :
    u₀ - ε • y ∈ Metric.closedBall u₀ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hε]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hy)) hε).trans hεR

private lemma sub_mem_ball_of_mem_tsupport_scaledMollifier {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hR : tsupport φ ⊆ Metric.closedBall 0 R)
    {x w z : EuclideanSpace ℝ (Fin d)} {ε r₁ r₂ : ℝ} (hε : 0 < ε)
    (hw : w ∈ Metric.ball x r₁) (hz : z ∈ tsupport (scaledMollifier φ ε))
    (hεR : ε * R < r₂) :
    w - z ∈ Metric.ball x (r₁ + r₂) := by
  obtain ⟨v, hv, rfl⟩ := tsupport_scaledMollifier_subset φ hε hz
  have hnorm : ‖ε • v‖ < r₂ := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hv)) hε.le).trans_lt hεR
  rw [Metric.mem_ball, dist_eq_norm, sub_right_comm]
  exact (norm_sub_le (w - x) (ε • v)).trans_lt (add_lt_add (Metric.mem_ball.mp hw) hnorm)

private lemma hasFDerivAt_comp_sub_const {d : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : EuclideanSpace ℝ (Fin d) → V} {g' : EuclideanSpace ℝ (Fin d) →L[ℝ] V}
    {w z : EuclideanSpace ℝ (Fin d)} (hg : HasFDerivAt g g' (w - z)) :
    HasFDerivAt (fun u ↦ g (u - z)) g' w := by
  convert hg.comp w ((hasFDerivAt_id w).sub_const z) using 1
  · ext x; rfl
  · ext v; simp

private lemma continuous_smul_scaledMollifier_comp_sub {d : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) {ε : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → V} (hg : ContinuousOn g U)
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ z ∈ tsupport (scaledMollifier φ ε), w - z ∈ U) :
    Continuous fun z ↦ scaledMollifier φ ε z • g (w - z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport (scaledMollifier φ ε)
  · exact (contDiff_scaledMollifier hφ ε).continuous.continuousAt.smul
      ((hg.continuousAt (hU.mem_nhds (hw z hz))).comp
        (continuous_const.sub continuous_id).continuousAt)
  · have hev : (fun z' ↦ scaledMollifier φ ε z' • g (w - z')) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport (scaledMollifier φ ε)).isOpen_compl.mem_nhds hz]
        with z' hz'
      simp [scaledMollifier_eq_zero_of_notMem_tsupport φ ε hz']
    exact hev.continuousAt

private lemma integrable_smul_scaledMollifier_comp_sub {d : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → V} (hg : ContinuousOn g U)
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ z ∈ tsupport (scaledMollifier φ ε), w - z ∈ U) :
    Integrable (fun z ↦ scaledMollifier φ ε z • g (w - z)) := by
  refine (continuous_smul_scaledMollifier_comp_sub hφ hU hg hw).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (hasCompactSupport_scaledMollifier hφ hε).isCompact fun z hz ↦ ?_)
  by_contra hnot
  simp [scaledMollifier_eq_zero_of_notMem_tsupport φ ε hnot] at hz

private lemma exists_lipschitzOnWith_thickening {d : ℕ}
    {V : Type*} [NormedAddCommGroup V]
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {F : EuclideanSpace ℝ (Fin d) → V} (hF : LocallyLipschitzOn G F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKG : K ⊆ G) :
    ∃ η > 0, ∃ L : ℝ≥0, LipschitzOnWith L F (Metric.thickening η K) := by
  have hloc : ∀ z ∈ K, ∃ r > 0, ∃ L : ℝ≥0, HolderOnWith L 1 F (Metric.ball z r) := by
    intro z hz
    obtain ⟨Kz, Uz, hUz, hlip⟩ := hF (hKG hz)
    rw [hG.nhdsWithin_eq (hKG hz)] at hUz
    obtain ⟨rz, hrz, hball⟩ := Metric.mem_nhds_iff.mp hUz
    refine ⟨rz, hrz, Kz, fun a ha b hb ↦ ?_⟩
    rw [NNReal.coe_one, ENNReal.rpow_one]
    exact hlip (hball ha) (hball hb)
  obtain ⟨η, hη, L, -, hholder, -⟩ := hK.exists_holderOnWith_thickening_and_norm_le hloc
  refine ⟨η, hη, L, fun a ha b hb ↦ ?_⟩
  simpa only [NNReal.coe_one, ENNReal.rpow_one] using hholder a ha b hb

private lemma exists_closure_thickening_subset_of_closedBall {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hsub : Metric.closedBall x (2 * r) ⊆ G) :
    ∃ δ > 0, ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ K ⊆ G ∧
      ∀ y y' : EuclideanSpace ℝ (Fin d), y' ∈ Metric.ball y δ →
        ∀ z, y - z ∈ Metric.ball x (2 * r) → y' - z ∈ K := by
  let B₂ := Metric.closedBall x (2 * r)
  obtain ⟨δ₀, hδ₀, hthick⟩ := (isCompact_closedBall x (2 * r)).exists_thickening_subset_open hG hsub
  let δ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  let K := closure (Metric.thickening δ B₂)
  have hK_sub_thick : K ⊆ Metric.thickening δ₀ B₂ := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := Metric.mem_closure_iff.mp hw δ hδ
    obtain ⟨b, hb, hub⟩ := Metric.mem_thickening_iff.mp hu
    refine Metric.mem_thickening_iff.mpr ⟨b, hb, ?_⟩
    calc dist w b ≤ dist w u + dist u b := dist_triangle _ _ _
      _ < δ + δ := add_lt_add hwu hub
      _ = δ₀ := add_halves δ₀
  have hK_compact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Metric.isBounded_closedBall.thickening.subset hK_sub_thick)
  refine ⟨δ, hδ, K, hK_compact, hK_sub_thick.trans hthick, fun y y' hy' z hz ↦ ?_⟩
  refine subset_closure
    (Metric.mem_thickening_iff.mpr ⟨y - z, Metric.ball_subset_closedBall hz, ?_⟩)
  rw [dist_sub_right]
  exact Metric.mem_ball.mp hy'

private lemma hasFDerivAt_integral_smul_scaledMollifier_comp_sub {d : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V]
    {G : EuclideanSpace ℝ (Fin d) → V}
    {U K : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hKU : K ⊆ U) (hG_cont : ContinuousOn G U)
    {L : ℝ≥0} (hG_lip : LipschitzOnWith L G K)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin d)}
    (hK_mem : ∀ w ∈ Metric.ball y δ, ∀ z ∈ tsupport (scaledMollifier φ ε), w - z ∈ K)
    (hae_diff : ∀ᵐ z ∂volume, z ∈ U → DifferentiableAt ℝ G z) :
    Integrable (fun z ↦ scaledMollifier φ ε z • fderiv ℝ G (y - z)) ∧
      fderiv ℝ (fun w ↦ ∫ z, scaledMollifier φ ε z • G (w - z)) y =
        ∫ z, scaledMollifier φ ε z • fderiv ℝ G (y - z) := by
  let F₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → V :=
    fun w z ↦ scaledMollifier φ ε z • G (w - z)
  let F₁' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] V) :=
    fun z ↦ scaledMollifier φ ε z • fderiv ℝ G (y - z)
  let bound₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ scaledMollifier φ ε z * (L : ℝ)
  have hF₁_meas : ∀ᶠ w in 𝓝 y, AEStronglyMeasurable (F₁ w) volume := by
    filter_upwards [Metric.ball_mem_nhds y hδ] with w hw
    exact (continuous_smul_scaledMollifier_comp_sub hφ hU hG_cont
      fun z hz ↦ hKU (hK_mem w hw z hz)).aestronglyMeasurable
  have hF₁_int : Integrable (F₁ y) volume :=
    integrable_smul_scaledMollifier_comp_sub hφ hε hU hG_cont
      fun z hz ↦ hKU (hK_mem y (Metric.mem_ball_self hδ) z hz)
  have hF₁'_meas : AEStronglyMeasurable F₁' volume :=
    ((contDiff_scaledMollifier hφ ε).continuous.measurable.smul
      ((measurable_fderiv ℝ G).comp
        (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
  have hlip₁ : ∀ᵐ z ∂volume, LipschitzOnWith (Real.nnabs (bound₁ z)) (F₁ · z)
      (Metric.ball y δ) := by
    refine .of_forall fun z w₁ hw₁ w₂ hw₂ ↦ ?_
    rw [edist_dist, edist_dist]
    have hnn : 0 ≤ bound₁ z := mul_nonneg (scaledMollifier_nonneg hφ hε.le z) L.coe_nonneg
    have hcoe : ((Real.nnabs (bound₁ z) : ℝ≥0) : ℝ) = bound₁ z := by
      rw [Real.coe_nnabs, abs_of_nonneg hnn]
    rw [← ENNReal.ofReal_coe_nnreal, hcoe, ← ENNReal.ofReal_mul hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hz : z ∈ tsupport (scaledMollifier φ ε)
    · rw [dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (scaledMollifier_nonneg hφ hε.le z), ← dist_eq_norm]
      have hdist := hG_lip.dist_le_mul (x := w₁ - z) (y := w₂ - z)
        (hK_mem w₁ hw₁ z hz) (hK_mem w₂ hw₂ z hz)
      rw [dist_sub_right] at hdist
      calc scaledMollifier φ ε z * dist (G (w₁ - z)) (G (w₂ - z))
          ≤ scaledMollifier φ ε z * ((L : ℝ) * dist w₁ w₂) :=
            mul_le_mul_of_nonneg_left hdist (scaledMollifier_nonneg hφ hε.le z)
        _ = bound₁ z * dist w₁ w₂ := by ring
    · simp [F₁, bound₁, scaledMollifier_eq_zero_of_notMem_tsupport φ ε hz]
  have hbound₁_int : Integrable bound₁ volume :=
    ((contDiff_scaledMollifier hφ ε).continuous.mul
      continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledMollifier hφ hε).mul_right
  have hdiff₁ : ∀ᵐ z ∂volume, HasFDerivAt (F₁ · z) (F₁' z) y := by
    have hae_sub := (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae hae_diff
    filter_upwards [hae_sub] with z hz_diff
    by_cases hz : z ∈ tsupport (scaledMollifier φ ε)
    · have hd : DifferentiableAt ℝ G (y - z) :=
        hz_diff (hKU (hK_mem y (Metric.mem_ball_self hδ) z hz))
      exact (hasFDerivAt_comp_sub_const hd.hasFDerivAt).const_smul (scaledMollifier φ ε z)
    · simp only [F₁, F₁', scaledMollifier_eq_zero_of_notMem_tsupport φ ε hz, zero_smul]
      exact hasFDerivAt_const 0 y
  obtain ⟨hF₁'_int, hfd⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds y hδ) hF₁_meas hF₁_int hF₁'_meas hlip₁ hbound₁_int hdiff₁
  exact ⟨hF₁'_int, hfd.fderiv⟩

/-- Local smoothness of `mollify φ ε h` on a ball around `x ∈ G` for sufficiently small `ε > 0`.
-/
theorem exists_ball_contDiffOn_mollify {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) :
    ∃ r > 0, ∃ ε₀ > 0, Metric.closedBall x (2 * r) ⊆ G ∧
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ y ∈ Metric.ball x r,
        ∀ z ∈ tsupport (scaledMollifier φ ε), y - z ∈ Metric.ball x (2 * r)) ∧
      (∀ ε ∈ Set.Ioo 0 ε₀, ContDiffOn ℝ (⊤ : ℕ∞) (mollify φ ε h) (Metric.ball x r)) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hG x hx
  let r := r₀ / 3
  have hr : 0 < r := by positivity
  have hsub : Metric.closedBall x (2 * r) ⊆ G := fun w hw ↦
    hball₀ (Metric.mem_ball.mpr (by
      have hle : dist w x ≤ 2 * (r₀ / 3) := Metric.mem_closedBall.mp hw
      linarith))
  obtain ⟨R, hR_pos, hR⟩ := hφ.2.1.isBounded.subset_closedBall_lt 0 0
  let ε₀ := r / R
  have hε₀ : 0 < ε₀ := div_pos hr hR_pos
  have hball : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ y ∈ Metric.ball x r,
      ∀ z ∈ tsupport (scaledMollifier φ ε), y - z ∈ Metric.ball x (2 * r) := by
    intro ε hε y hy z hz
    rw [two_mul]
    exact sub_mem_ball_of_mem_tsupport_scaledMollifier hR hε.1 hy hz
      ((lt_div_iff₀ hR_pos).mp hε.2)
  refine ⟨r, hr, ε₀, hε₀, hsub, hball, fun ε hε ↦ ?_⟩
  let htilde : EuclideanSpace ℝ (Fin d) → ℝ := Set.indicator (Metric.closedBall x (2 * r)) h
  have hhtilde_int : Integrable htilde :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((hC11.contDiffOn.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall x _))
  have hconv := (hasCompactSupport_scaledMollifier hφ hε.1).contDiff_convolution_left
    (n := (⊤ : ℕ∞)) (ContinuousLinearMap.mul ℝ ℝ) (contDiff_scaledMollifier hφ ε)
    hhtilde_int.locallyIntegrable
  refine hconv.contDiffOn.congr fun y hy ↦ ?_
  rw [mollify_def, convolution_def]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [ContinuousLinearMap.mul_apply']
  by_cases hz : z ∈ tsupport (scaledMollifier φ ε)
  · dsimp only [htilde]
    rw [Set.indicator_of_mem (Metric.ball_subset_closedBall (hball ε hε y hy z hz)), mul_comm]
  · simp [scaledMollifier_eq_zero_of_notMem_tsupport φ ε hz]

private lemma gradient_mollify_eq_on_ball {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) {ε δ : ℝ} (hε : 0 < ε)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_cpt : IsCompact K) (hKG : K ⊆ G)
    {y : EuclideanSpace ℝ (Fin d)}
    (hK_mem : ∀ y' ∈ Metric.ball y δ, ∀ z ∈ tsupport (scaledMollifier φ ε), y' - z ∈ K)
    {y' : EuclideanSpace ℝ (Fin d)} (hy' : y' ∈ Metric.ball y δ) :
    gradient (mollify φ ε h) y' = ∫ z, scaledMollifier φ ε z • gradient h (y' - z) := by
  have hfderiv_cont : ContinuousOn (fderiv ℝ h) G :=
    hC11.contDiffOn.continuousOn_fderiv_of_isOpen hG le_rfl
  obtain ⟨C₀, hC₀⟩ := hK_cpt.exists_bound_of_continuousOn (hfderiv_cont.mono hKG)
  let F₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w z ↦ h (w - z) * scaledMollifier φ ε z
  let F₀' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun w z ↦ scaledMollifier φ ε z • fderiv ℝ h (w - z)
  let bound₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ scaledMollifier φ ε z * C₀
  have hF₀_meas : ∀ w ∈ Metric.ball y δ, AEStronglyMeasurable (F₀ w) volume := fun w hw ↦
    ((continuous_smul_scaledMollifier_comp_sub hφ hG hC11.contDiffOn.continuousOn
      fun z hz ↦ hKG (hK_mem w hw z hz)).congr fun z ↦ by
        simp [F₀, smul_eq_mul, mul_comm]).aestronglyMeasurable
  have hF₀_int : Integrable (F₀ y') volume :=
    (integrable_smul_scaledMollifier_comp_sub hφ hε hG hC11.contDiffOn.continuousOn
      fun z hz ↦ hKG (hK_mem y' hy' z hz)).congr (.of_forall fun z ↦ by
        simp [F₀, smul_eq_mul, mul_comm])
  have hF₀'_meas : AEStronglyMeasurable (F₀' y') volume :=
    (continuous_smul_scaledMollifier_comp_sub hφ hG hfderiv_cont
      fun z hz ↦ hKG (hK_mem y' hy' z hz)).aestronglyMeasurable
  have hbound₀ : ∀ᵐ z ∂volume, ∀ w ∈ Metric.ball y δ, ‖F₀' w z‖ ≤ bound₀ z := by
    refine .of_forall fun z w hw ↦ ?_
    by_cases hz : z ∈ tsupport (scaledMollifier φ ε)
    · rw [norm_smul, Real.norm_of_nonneg (scaledMollifier_nonneg hφ hε.le z)]
      exact mul_le_mul_of_nonneg_left (hC₀ _ (hK_mem w hw z hz)) (scaledMollifier_nonneg hφ hε.le z)
    · simp [F₀', bound₀, scaledMollifier_eq_zero_of_notMem_tsupport φ ε hz]
  have hbound₀_int : Integrable bound₀ volume :=
    ((contDiff_scaledMollifier hφ ε).continuous.mul
      continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledMollifier hφ hε).mul_right
  have hdiff₀ : ∀ᵐ z ∂volume, ∀ w ∈ Metric.ball y δ, HasFDerivAt (F₀ · z) (F₀' w z) w := by
    refine .of_forall fun z w hw ↦ ?_
    by_cases hz : z ∈ tsupport (scaledMollifier φ ε)
    · have hmem : w - z ∈ G := hKG (hK_mem w hw z hz)
      have hdiff_h : DifferentiableAt ℝ h (w - z) :=
        ((hC11.contDiffOn _ hmem).differentiableWithinAt one_ne_zero).differentiableAt
          (hG.mem_nhds hmem)
      simpa [F₀, F₀', mul_comm, smul_eq_mul] using
        (hasFDerivAt_comp_sub_const hdiff_h.hasFDerivAt).const_mul (scaledMollifier φ ε z)
    · simp only [F₀, F₀', scaledMollifier_eq_zero_of_notMem_tsupport φ ε hz, mul_zero, zero_smul]
      exact hasFDerivAt_const 0 w
  have hfd : HasFDerivAt (mollify φ ε h) (∫ z, F₀' y' z) y' :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.isOpen_ball.mem_nhds hy')
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds hy') hF₀_meas)
      hF₀_int hF₀'_meas hbound₀ hbound₀_int hdiff₀
  have hF₀'_int : Integrable (F₀' y') volume :=
    integrable_smul_scaledMollifier_comp_sub hφ hε hG hfderiv_cont
      fun z hz ↦ hKG (hK_mem y' hy' z hz)
  rw [gradient, hfd.fderiv]
  let toDualSymm : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  change toDualSymm (∫ z, F₀' y' z) = _
  rw [← toDualSymm.integral_comp_comm hF₀'_int]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [F₀', toDualSymm, gradient]

private lemma fderiv_gradient_mollify {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) {r : ℝ}
    (hsub : Metric.closedBall x (2 * r) ⊆ G) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ (Fin d))
    (hsupp : ∀ z ∈ tsupport (scaledMollifier φ ε), y - z ∈ Metric.ball x (2 * r)) :
    Integrable (fun z ↦ scaledMollifier φ ε z • fderiv ℝ (gradient h) (y - z)) ∧
      fderiv ℝ (gradient (mollify φ ε h)) y =
        ∫ z, scaledMollifier φ ε z • fderiv ℝ (gradient h) (y - z) := by
  obtain ⟨δ, hδ, K, hK_cpt, hKG, hK_mem⟩ := exists_closure_thickening_subset_of_closedBall hG hsub
  obtain ⟨η, hη, L_K, hlip_K⟩ :=
    exists_lipschitzOnWith_thickening hG hC11.locallyLipschitzOn_gradient hK_cpt hKG
  have hlip_K' : LipschitzOnWith L_K (gradient h) K :=
    hlip_K.mono (Metric.self_subset_thickening hη K)
  obtain ⟨hint, hfd⟩ := hasFDerivAt_integral_smul_scaledMollifier_comp_sub
    hG hKG hC11.locallyLipschitzOn_gradient.continuousOn hlip_K' hφ hε hδ
    (fun w hw z hz ↦ hK_mem y w hw z (hsupp z hz))
    (hC11.locallyLipschitzOn_gradient.ae_differentiableAt_of_mem hG (μ := volume))
  refine ⟨hint, ?_⟩
  have hev : gradient (mollify φ ε h) =ᶠ[𝓝 y]
      fun w ↦ ∫ z, scaledMollifier φ ε z • gradient h (w - z) := by
    filter_upwards [Metric.ball_mem_nhds y hδ] with w hw
    exact gradient_mollify_eq_on_ball hG hC11 hφ hε hK_cpt hKG
      (fun w' hw' z hz ↦ hK_mem y w' hw' z (hsupp z hz)) hw
  rw [hev.fderiv_eq, hfd]

private lemma integrable_scaledMollifier_mul_hessian {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    {y : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun z ↦ scaledMollifier φ ε z • fderiv ℝ (gradient h) (y - z)))
    (i j : Fin d) :
    Integrable (fun z ↦ scaledMollifier φ ε z * hessianMatrix h (y - z) i j) := by
  let Lij : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single j (1 : ℝ)))
  refine (Lij.integrable_comp hint).congr (.of_forall fun z ↦ ?_)
  dsimp only
  have hR : hessianMatrix h (y - z) i j = Lij (fderiv ℝ (gradient h) (y - z)) := by
    rw [hessianMatrix_def]; simp [Lij, VariationalAnalysis.euclideanCLMToMatrix_apply]
  rw [hR, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- Entrywise integral representation of the Hessian matrix of a mollified `C^{1,1}` function. -/
theorem hessianMatrix_mollify_apply {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) {r : ℝ}
    (hsub : Metric.closedBall x (2 * r) ⊆ G) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ (Fin d))
    (hsupp : ∀ z ∈ tsupport (scaledMollifier φ ε), y - z ∈ Metric.ball x (2 * r))
    (i j : Fin d) :
    hessianMatrix (mollify φ ε h) y i j =
      ∫ z, scaledMollifier φ ε z * hessianMatrix h (y - z) i j := by
  obtain ⟨hF₁'_int, hfd⟩ := fderiv_gradient_mollify hG hC11 hφ hsub hε y hsupp
  let Lij : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single j (1 : ℝ)))
  have hL : hessianMatrix (mollify φ ε h) y i j =
      Lij (fderiv ℝ (gradient (mollify φ ε h)) y) := by
    rw [hessianMatrix_def]; simp [Lij, VariationalAnalysis.euclideanCLMToMatrix_apply]
  rw [hL, hfd, ← Lij.integral_comp_comm hF₁'_int]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hR : hessianMatrix h (y - z) i j = Lij (fderiv ℝ (gradient h) (y - z)) := by
    rw [hessianMatrix_def]; simp [Lij, VariationalAnalysis.euclideanCLMToMatrix_apply]
  rw [hR, ContinuousLinearMap.map_smul, smul_eq_mul]

private lemma integral_scaledMollifier_mul_sum {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {r : ℝ} (hsub : Metric.closedBall x (2 * r) ⊆ G) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ (Fin d))
    (hsupp : ∀ z ∈ tsupport (scaledMollifier φ ε), y - z ∈ Metric.ball x (2 * r))
    (c : Fin d → Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, c i j * hessianMatrix (mollify φ ε h) y i j =
      ∫ z, scaledMollifier φ ε z *
        ∑ i : Fin d, ∑ j : Fin d, c i j * hessianMatrix h (y - z) i j := by
  obtain ⟨hF₁'_int, -⟩ := fderiv_gradient_mollify hG hC11 hφ hsub hε y hsupp
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun z ↦ c i j * (scaledMollifier φ ε z * hessianMatrix h (y - z) i j)) :=
    fun i j ↦ (integrable_scaledMollifier_mul_hessian hF₁'_int i j).const_mul (c i j)
  have hint_i : ∀ i : Fin d,
      Integrable (fun z ↦
        ∑ j : Fin d, c i j * (scaledMollifier φ ε z * hessianMatrix h (y - z) i j)) :=
    fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  simp_rw [hessianMatrix_mollify_apply hG hC11 hφ hsub hε y hsupp, ← integral_const_mul,
    ← integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Trace-inner-product integral representation
`(Mᵀ * D² h_ε(y)).trace = ∫ φ_ε(z) (Mᵀ * D² h(y - z)).trace`. -/
theorem trace_transpose_mul_hessianMatrix_mollify {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) {r : ℝ}
    (hsub : Metric.closedBall x (2 * r) ⊆ G) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ (Fin d))
    (hsupp : ∀ z ∈ tsupport (scaledMollifier φ ε), y - z ∈ Metric.ball x (2 * r))
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (Mᵀ * hessianMatrix (mollify φ ε h) y).trace =
      ∫ z, scaledMollifier φ ε z * (Mᵀ * hessianMatrix h (y - z)).trace := by
  have htr : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      (Mᵀ * A).trace = ∑ i : Fin d, ∑ j : Fin d, M i j * A i j := fun A ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [htr]; simp_rw [htr]
  exact integral_scaledMollifier_mul_sum hG hC11 hφ hsub hε y hsupp (fun i j ↦ M i j)

/-- Quadratic-form integral representation
`v ⬝ᵥ (D² h_ε(y) *ᵥ v) = ∫ φ_ε(z) (v ⬝ᵥ (D² h(y - z) *ᵥ v))`. -/
theorem dotProduct_hessianMatrix_mollify_mulVec {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) {r : ℝ}
    (hsub : Metric.closedBall x (2 * r) ⊆ G) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ (Fin d))
    (hsupp : ∀ z ∈ tsupport (scaledMollifier φ ε), y - z ∈ Metric.ball x (2 * r))
    (v : Fin d → ℝ) :
    dotProduct v (hessianMatrix (mollify φ ε h) y *ᵥ v) =
      ∫ z, scaledMollifier φ ε z * dotProduct v (hessianMatrix h (y - z) *ᵥ v) := by
  have hquad : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      dotProduct v (A *ᵥ v) = ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * A i j := fun A ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hquad]; simp_rw [hquad]
  exact integral_scaledMollifier_mul_sum hG hC11 hφ hsub hε y hsupp (fun i j ↦ v i * v j)

/-! ### Proposition 8.1: One-Sided Mollification Consistency -/

private lemma frobeniusInner_eq_trace_transpose_mul {d : ℕ}
    (M_clm A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    VariationalAnalysis.frobeniusInner M_clm A =
      ((VariationalAnalysis.euclideanCLMToMatrix d d M_clm)ᵀ *
        VariationalAnalysis.euclideanCLMToMatrix d d A).trace := by
  rw [VariationalAnalysis.frobeniusInner_eq_sum_orthonormalBasis
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, VariationalAnalysis.euclideanCLMToMatrix_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma continuous_trace_transpose_mul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Mᵀ * A).trace := by
  let f : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ (Mᵀ * A).trace
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c A ↦ by simp [Matrix.trace_smul] }
  exact f.continuous_of_finiteDimensional

private lemma continuous_trace_transpose_mul_clm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      (Mᵀ * VariationalAnalysis.euclideanCLMToMatrix d d A).trace := by
  let e := VariationalAnalysis.euclideanCLMToMatrix d d
  let f : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ (Mᵀ * e A).trace
      map_add' := fun A B ↦ by rw [map_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c A ↦ by simp [map_smul, Matrix.trace_smul] }
  exact f.continuous_of_finiteDimensional

private lemma tendsto_subseq_of_ball_inv_add {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {w : ℕ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ n : ℕ, w n ∈ Metric.ball x (c * ((n : ℝ) + 1)⁻¹))
    {φ_sub : ℕ → ℕ} (hφ_sub : StrictMono φ_sub) :
    Tendsto (w ∘ φ_sub) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · refine ⟨0, fun k _ ↦ ?_⟩
    have h1 := Metric.mem_ball.mp (hw (φ_sub k)); rw [zero_mul] at h1; exact h1.trans hη
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (η / c) (div_pos hη hc_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hle : φ_sub k ≥ k := hφ_sub.id_le k
    have hinv : ((φ_sub k : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by gcongr
    have hN' := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), one_div] at hN'
    calc dist (w (φ_sub k)) x < c * ((φ_sub k : ℝ) + 1)⁻¹ := Metric.mem_ball.mp (hw (φ_sub k))
      _ ≤ c * ((k : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv hc
      _ < c * (η / c) := mul_lt_mul_of_pos_left hN' hc_pos
      _ = η := mul_div_cancel₀ η hc_pos.ne'

private lemma integral_scaledMollifier_mul_le_of_ae {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_int : Integrable (fun z ↦ scaledMollifier φ ε z * g z))
    {α : ℝ} (hg_le : ∀ᵐ z ∂volume, z ∈ tsupport (scaledMollifier φ ε) → g z ≤ α) :
    (∫ z, scaledMollifier φ ε z * g z) ≤ α := by
  have hrhs_int : Integrable (fun z ↦ scaledMollifier φ ε z * α) :=
    ((contDiff_scaledMollifier hφ ε).continuous.mul
      continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledMollifier hφ hε).mul_right
  have hmono : (∫ z, scaledMollifier φ ε z * g z) ≤ ∫ z, scaledMollifier φ ε z * α := by
    refine integral_mono_ae hg_int hrhs_int ?_
    filter_upwards [hg_le] with z hz
    by_cases hzt : z ∈ tsupport (scaledMollifier φ ε)
    · exact mul_le_mul_of_nonneg_left (hz hzt) (scaledMollifier_nonneg hφ hε.le z)
    · simp [scaledMollifier_eq_zero_of_notMem_tsupport φ ε hzt]
  rw [integral_mul_const, integral_scaledMollifier_eq_one hφ hε, one_mul] at hmono
  exact hmono

/-- One-sided mollification consistency: if `h \in C^{1,1}_{\mathrm{loc}}(G)` and
`D^2 h_{\varepsilon_k}(x_k) \to Q` along `\varepsilon_k \downarrow 0` and `x_k \to x \in G`,
then `Q \in \Hess(h; x)`. -/
theorem mem_generalizedHessian_of_tendsto_mollify {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin d)} (hx_lim : Tendsto xSeq atTop (𝓝 x))
    {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Tendsto (fun k ↦ hessianMatrix (mollify φ (ε k) h) (xSeq k)) atTop (𝓝 Q)) :
    Q ∈ generalizedHessian h x := by
  by_contra hnot
  let e := VariationalAnalysis.euclideanCLMToMatrix d d
  have himg := generalizedHessian_eq_image_clarkeJacobian hG hC11 hx
  have hB_not : e.symm Q ∉ VariationalAnalysis.clarkeJacobian (gradient h) x := fun hmem ↦
    hnot (himg ▸ ⟨e.symm Q, hmem, e.apply_symm_apply Q⟩)
  obtain ⟨K_grad, U_grad, hU_grad, hlip_grad⟩ := hC11.locallyLipschitzOn_gradient hx
  rw [hG.nhdsWithin_eq hx] at hU_grad
  obtain ⟨M_clm, α, hα_lt, hα_gt⟩ :=
    VariationalAnalysis.exists_frobenius_strict_sep_of_not_mem_closed_convex
      (VariationalAnalysis.convex_clarkeJacobian (gradient h) x)
      (VariationalAnalysis.isClosed_clarkeJacobian hU_grad hlip_grad) hB_not
  let M := e M_clm
  have hMQ : α < (Mᵀ * Q).trace := by
    have h1 := frobeniusInner_eq_trace_transpose_mul M_clm (e.symm Q)
    rw [e.apply_symm_apply Q] at h1; exact h1 ▸ hα_lt
  have hM_clarke : ∀ A ∈ VariationalAnalysis.clarkeJacobian (gradient h) x, (Mᵀ * e A).trace < α :=
    fun A hA ↦ (frobeniusInner_eq_trace_transpose_mul M_clm A) ▸ hα_gt A hA
  have hball_le : ∃ δ₁ > 0, Metric.ball x δ₁ ⊆ G ∧
      ∀ w ∈ Metric.ball x δ₁, DifferentiableAt ℝ (gradient h) w →
        (Mᵀ * hessianMatrix h w).trace ≤ α := by
    by_contra hno; push Not at hno
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (hG.inter isOpen_interior) x
      ⟨hx, mem_interior_iff_mem_nhds.mpr hU_grad⟩
    let ρ : ℕ → ℝ := fun n ↦ (r₁ / 2) * ((n : ℝ) + 1)⁻¹
    have hρ_le_r₁ : ∀ n : ℕ, ρ n < r₁ := fun n ↦ by
      have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc (r₁ / 2) * ((n : ℝ) + 1)⁻¹ ≤ (r₁ / 2) * 1 :=
            mul_le_mul_of_nonneg_left hle (half_pos hr₁).le
        _ < r₁ := by linarith
    choose w hw_ball hw_diff hw_gt using fun n : ℕ ↦
      hno (ρ n) (by positivity) fun z hz ↦
        (hball₁ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (hρ_le_r₁ n)))).1
    have hw_bd : ∀ n, fderiv ℝ (gradient h) (w n) ∈ Metric.closedBall 0 (K_grad : ℝ) := fun n ↦ by
      rw [mem_closedBall_zero_iff]
      have hw_int : w n ∈ interior U_grad :=
        (hball₁ (Metric.mem_ball.mpr ((Metric.mem_ball.mp (hw_ball n)).trans (hρ_le_r₁ n)))).2
      exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hw_int) hlip_grad
    obtain ⟨L, -, φ_sub, hφ_sub, hL_lim⟩ :=
      (isCompact_closedBall 0 (K_grad : ℝ)).tendsto_subseq hw_bd
    have hw_lim := tendsto_subseq_of_ball_inv_add (c := r₁ / 2) (half_pos hr₁).le hw_ball hφ_sub
    have hL_mem : L ∈ VariationalAnalysis.clarkeJacobian (gradient h) x :=
      VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian (gradient h) x
        (VariationalAnalysis.mem_bouligandJacobian_iff.mpr
          ⟨w ∘ φ_sub, hw_lim, fun k ↦ hw_diff (φ_sub k), hL_lim⟩)
    have hlim_tr : Tendsto (fun k ↦ (Mᵀ * hessianMatrix h (w (φ_sub k))).trace) atTop
        (𝓝 (Mᵀ * e L).trace) := by
      simp only [hessianMatrix_def, e]
      exact ((continuous_trace_transpose_mul_clm M).tendsto L).comp hL_lim
    exact absurd (ge_of_tendsto hlim_tr (.of_forall fun k ↦ (hw_gt (φ_sub k)).le))
      (not_le.mpr (hM_clarke L hL_mem))
  obtain ⟨δ₁, hδ₁, -, hball_le⟩ := hball_le
  obtain ⟨r, hr, ε₀, hε₀, hsub, hball, -⟩ := exists_ball_contDiffOn_mollify hG hC11 hx hφ
  obtain ⟨R, hR_pos, hR⟩ := hφ.2.1.isBounded.subset_closedBall_lt 0 0
  have htr_lim : Tendsto (fun k ↦ (Mᵀ * hessianMatrix (mollify φ (ε k) h) (xSeq k)).trace)
      atTop (𝓝 (Mᵀ * Q).trace) := ((continuous_trace_transpose_mul M).tendsto Q).comp hQ
  have hev_εR : ∀ᶠ k in atTop, ε k * R < δ₁ / 2 := by
    have hmul : Tendsto (fun k ↦ ε k * R) atTop (𝓝 (0 * R)) := hε_lim.mul tendsto_const_nhds
    rw [zero_mul] at hmul; exact hmul.eventually (eventually_lt_nhds (half_pos hδ₁))
  obtain ⟨k, hk_ε0, hk_εR, hk_xr, hk_xδ, hk_tr⟩ :=
    ((hε_lim.eventually (eventually_lt_nhds hε₀)).and (hev_εR.and
      ((hx_lim.eventually (Metric.ball_mem_nhds x hr)).and
      ((hx_lim.eventually (Metric.ball_mem_nhds x (half_pos hδ₁))).and
      (htr_lim.eventually (eventually_gt_nhds hMQ)))))).exists
  have hsupp_k : ∀ z ∈ tsupport (scaledMollifier φ (ε k)),
      xSeq k - z ∈ Metric.ball x (2 * r) := hball (ε k) ⟨hε_pos k, hk_ε0⟩ (xSeq k) hk_xr
  have hsupp_δ₁ : ∀ z ∈ tsupport (scaledMollifier φ (ε k)), xSeq k - z ∈ Metric.ball x δ₁ :=
    fun z hz ↦ add_halves δ₁ ▸
      sub_mem_ball_of_mem_tsupport_scaledMollifier hR (hε_pos k) hk_xδ hz hk_εR
  have hint_tr : Integrable
      (fun z ↦ scaledMollifier φ (ε k) z * (Mᵀ * hessianMatrix h (xSeq k - z)).trace) := by
    have htr_eq : (fun z ↦ scaledMollifier φ (ε k) z * (Mᵀ * hessianMatrix h (xSeq k - z)).trace) =
        fun z ↦ ∑ i : Fin d, ∑ j : Fin d,
          M i j * (scaledMollifier φ (ε k) z * hessianMatrix h (xSeq k - z) i j) := by
      ext z
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [htr_eq]
    obtain ⟨hF₁'_int, -⟩ := fderiv_gradient_mollify hG hC11 hφ hsub (hε_pos k) (xSeq k) hsupp_k
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_scaledMollifier_mul_hessian hF₁'_int i j).const_mul (M i j)
  have hae_sub := (Measure.measurePreserving_sub_left volume (xSeq k)).quasiMeasurePreserving.ae
    (hC11.locallyLipschitzOn_gradient.ae_differentiableAt_of_mem hG (μ := volume))
  have hle_int : (Mᵀ * hessianMatrix (mollify φ (ε k) h) (xSeq k)).trace ≤ α := by
    rw [trace_transpose_mul_hessianMatrix_mollify hG hC11 hφ hsub (hε_pos k) (xSeq k) hsupp_k M]
    refine integral_scaledMollifier_mul_le_of_ae hφ (hε_pos k) hint_tr ?_
    filter_upwards [hae_sub] with z hz_diff hzt
    exact hball_le (xSeq k - z) (hsupp_δ₁ z hzt)
      (hz_diff (hsub (Metric.ball_subset_closedBall (hsupp_k z hzt))))
  exact absurd hle_int (not_le.mpr hk_tr)

/-- Spectral nonconvexity consequence of mollification consistency: under the same convergence
assumptions, `\ell(Q) \in \mathcal{I}_h(x)`. -/
theorem spectralNonconvexity_mem_locInterval_of_tendsto_mollify {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin d)} (hx_lim : Tendsto xSeq atTop (𝓝 x))
    {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Tendsto (fun k ↦ hessianMatrix (mollify φ (ε k) h) (xSeq k)) atTop (𝓝 Q)) :
    spectralNonconvexity Q ∈ locInterval h x :=
  mem_locInterval_iff.mpr
    ⟨Q, mem_generalizedHessian_of_tendsto_mollify hG hC11 hx hφ hε_pos hε_lim hx_lim hQ, rfl⟩

/-- Filter version of mollification consistency along `\varepsilon \to 0^+` (`𝓝[>] (0 : ℝ)`). -/
theorem mem_generalizedHessian_of_tendsto_mollify_nhdsWithin {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hC11 : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {xSeq : ℝ → EuclideanSpace ℝ (Fin d)} (hx_lim : Tendsto xSeq (𝓝[>] (0 : ℝ)) (𝓝 x))
    {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Tendsto (fun ε ↦ hessianMatrix (mollify φ ε h) (xSeq ε)) (𝓝[>] (0 : ℝ)) (𝓝 Q)) :
    Q ∈ generalizedHessian h x := by
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hε_nhds : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, .of_forall hε_pos⟩
  exact mem_generalizedHessian_of_tendsto_mollify hG hC11 hx hφ hε_pos hε_lim
    (hx_lim.comp hε_nhds) (hQ.comp hε_nhds)

/-! ### Clarke's Avoidance Theorem and Generalized Hessian Sum Rule -/

private lemma opNorm_smulRight_le' {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖f.smulRight y‖ ≤ ‖f‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul]
  calc ‖f v‖ * ‖y‖ ≤ (‖f‖ * ‖v‖) * ‖y‖ := mul_le_mul_of_nonneg_right (f.le_opNorm v) (norm_nonneg y)
    _ = ‖f‖ * ‖y‖ * ‖v‖ := by ring

private lemma quasiMeasurePreserving_sub_smul {d : ℕ}
    (u₀ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : ε ≠ 0) :
    QuasiMeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ u₀ - ε • y) volume volume := by
  have hsmul : QuasiMeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ ε • y) volume volume := by
    refine ⟨(continuous_const_smul ε).measurable.aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume hε]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  exact (Measure.measurePreserving_sub_left volume u₀).quasiMeasurePreserving.comp hsmul

private lemma mollify_vec_fderiv_eq {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    {u₀ : EuclideanSpace ℝ (Fin d)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hF : LipschitzOnWith K F (Metric.closedBall u₀ (2 * δ₀)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {R : ℝ} (hR : tsupport φ ⊆ Metric.closedBall 0 R)
    {ε : ℝ} (hε : 0 < ε) (hεR : ε * R < δ₀) :
    Integrable (fun y ↦ scaledMollifier φ ε y • fderiv ℝ F (u₀ - y)) ∧
      fderiv ℝ (fun w ↦ ∫ y, scaledMollifier φ ε y • F (w - y)) u₀ =
        ∫ y, scaledMollifier φ ε y • fderiv ℝ F (u₀ - y) := by
  have hsub_ball : ∀ w ∈ Metric.ball u₀ δ₀, ∀ y ∈ tsupport (scaledMollifier φ ε),
      w - y ∈ Metric.ball u₀ (2 * δ₀) := fun w hw y hy ↦
    two_mul δ₀ ▸ sub_mem_ball_of_mem_tsupport_scaledMollifier hR hε hw hy hεR
  have hae_ball : ∀ᵐ z ∂volume, z ∈ Metric.ball u₀ (2 * δ₀) → DifferentiableAt ℝ F z := by
    filter_upwards [(hF.mono Metric.ball_subset_closedBall).ae_differentiableWithinAt_of_mem
      (μ := volume)] with z hz_dw hz_mem
    exact (hz_dw hz_mem).differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)
  exact hasFDerivAt_integral_smul_scaledMollifier_comp_sub
    Metric.isOpen_ball Subset.rfl (hF.continuousOn.mono Metric.ball_subset_closedBall)
    (hF.mono Metric.ball_subset_closedBall) hφ hε hδ₀ hsub_ball hae_ball

private lemma norm_bound_of_hasCompactSupport {d : ℕ} {V : Type*} [NormedAddCommGroup V]
    {g : EuclideanSpace ℝ (Fin d) → V} (hg_cs : HasCompactSupport g)
    (hg_cont : ContinuousOn g (tsupport g)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v, ‖g v‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hg_cs.isCompact.exists_bound_of_continuousOn hg_cont
  refine ⟨max M₀ 0, le_max_right _ _, fun v ↦ ?_⟩
  by_cases hv : v ∈ tsupport g
  · exact (hM₀ v hv).trans (le_max_left _ _)
  · rw [Function.notMem_support.mp fun h ↦ hv (subset_tsupport _ h), norm_zero]
    exact le_max_right _ _

private lemma integral_fderiv_mollifier_eq_zero {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ) :
    ∫ y, fderiv ℝ φ y = 0 := by
  ext v
  have hconst : (fun t : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d), φ (y + t • v)) = fun _ ↦ (1 : ℝ) := by
    ext t; rw [integral_add_right_eq_self φ (t • v), hφ.2.2.2]
  have hderiv0 : deriv (fun t : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d), φ (y + t • v)) 0 = 0 := by
    rw [hconst, deriv_const]
  obtain ⟨Mφ, hMφ0, hMφ⟩ := norm_bound_of_hasCompactSupport (hφ.2.1.fderiv ℝ)
    (hφ.1.continuous_fderiv (by simp)).continuousOn
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ φ (y + t • v)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ fderiv ℝ φ (y + t • v) v
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    Set.indicator (tsupport φ + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖v‖)
      (fun _ ↦ Mφ * ‖v‖)
  have hK_cpt : IsCompact (tsupport φ + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖v‖) :=
    hφ.2.1.isCompact.add (isCompact_closedBall 0 ‖v‖)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume := by
    filter_upwards with t
    exact (hφ.1.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    simpa [F] using hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have hF'0_eq : F' 0 = fun y ↦ fderiv ℝ φ y v := by ext y; simp [F']
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    rw [hF'0_eq]
    exact ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hbound_ae : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t y‖ ≤ bound y := by
    refine .of_forall fun y t ht ↦ ?_
    by_cases hy : y + t • v ∈ tsupport φ
    · have hy_sum : y ∈ tsupport φ + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖v‖ := by
        refine ⟨y + t • v, hy, -(t • v), ?_, by abel_nf⟩
        rw [mem_closedBall_zero_iff, norm_neg, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg v) (by simpa using (Metric.mem_ball.mp ht).le)
      dsimp only [bound]
      rw [Set.indicator_of_mem hy_sum]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hMφ _) (norm_nonneg v))
    · simp only [F']
      rw [fderiv_phi_eq_zero_of_notMem_tsupport φ hy, zero_apply, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hMφ0 (norm_nonneg v)) y
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff hK_cpt.measurableSet]
    exact integrableOn_const hK_cpt.measure_lt_top.ne
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · y) (F' t y) t := by
    refine .of_forall fun y t _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    exact (hφ.1.differentiable (by simp) (y + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  obtain ⟨-, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 zero_lt_one) hF_meas hF_int hF'_meas hbound_ae hbound_int hdiff
  have hint_fderiv : Integrable (fderiv ℝ φ) volume :=
    (hφ.1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hφ.2.1.fderiv ℝ)
  have heval : (∫ y : EuclideanSpace ℝ (Fin d), fderiv ℝ φ y) v =
      ∫ y : EuclideanSpace ℝ (Fin d), fderiv ℝ φ y v :=
    ContinuousLinearMap.integral_apply hint_fderiv v
  rw [zero_apply, heval, ← hF'0_eq, ← hderiv_int.deriv, hderiv0]

private lemma fderiv_mollify_vec_eq_integral_fderiv_phi {d m : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {KG : ℝ≥0}
    {u₀ : EuclideanSpace ℝ (Fin d)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hG : LipschitzOnWith KG G (Metric.closedBall u₀ (2 * δ₀)))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {R : ℝ} (hR : tsupport φ ⊆ Metric.closedBall 0 R)
    {ε : ℝ} (hε : 0 < ε) (hεR : ε * R < δ₀) :
    fderiv ℝ (fun w ↦ ∫ y, scaledMollifier φ ε y • G (w - y)) u₀ =
      ∫ y, (fderiv ℝ φ y).smulRight (ε⁻¹ • (G (u₀ - ε • y) - G u₀)) := by
  let Gtilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
    Set.indicator (Metric.closedBall u₀ (2 * δ₀)) G
  have hGtilde_int : Integrable Gtilde volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hG.continuousOn.integrableOn_compact (isCompact_closedBall u₀ _))
  have heq_conv : ∀ w ∈ Metric.ball u₀ δ₀,
      (∫ y, scaledMollifier φ ε y • G (w - y)) =
        ∫ z, scaledMollifier φ ε (w - z) • Gtilde z := by
    intro w hw
    have h1 : (∫ y, scaledMollifier φ ε y • G (w - y)) =
        ∫ y, scaledMollifier φ ε y • Gtilde (w - y) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ tsupport (scaledMollifier φ ε)
      · have hmem : w - y ∈ Metric.closedBall u₀ (2 * δ₀) :=
          Metric.ball_subset_closedBall (two_mul δ₀ ▸
            sub_mem_ball_of_mem_tsupport_scaledMollifier hR hε hw hy hεR)
        simp [Gtilde, hmem]
      · simp [scaledMollifier_eq_zero_of_notMem_tsupport φ ε hy]
    rw [h1]
    simpa using integral_sub_left_eq_self (fun z ↦ scaledMollifier φ ε (w - z) • Gtilde z) volume w
  obtain ⟨M₀, -, hM₀⟩ := norm_bound_of_hasCompactSupport
    (hasCompactSupport_scaledMollifier hφ hε)
    (contDiff_scaledMollifier hφ ε).continuous.continuousOn
  obtain ⟨Mφ, _, hMφ⟩ := norm_bound_of_hasCompactSupport
    ((hasCompactSupport_scaledMollifier hφ hε).fderiv ℝ)
    ((contDiff_scaledMollifier hφ ε).continuous_fderiv (by simp)).continuousOn
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
    fun w z ↦ scaledMollifier φ ε (w - z) • Gtilde z
  let H' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun w z ↦ (fderiv ℝ (scaledMollifier φ ε) (w - z)).smulRight (Gtilde z)
  have hH_meas : ∀ w ∈ Metric.ball u₀ δ₀, AEStronglyMeasurable (H w) volume := fun w _ ↦
    ((contDiff_scaledMollifier hφ ε).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      hGtilde_int.aestronglyMeasurable
  have hH_int : Integrable (H u₀) volume :=
    (hGtilde_int.norm.const_mul M₀).mono' (hH_meas u₀ (Metric.mem_ball_self hδ₀))
      (.of_forall fun z ↦ (norm_smul _ _).trans_le
        (mul_le_mul_of_nonneg_right (hM₀ (u₀ - z)) (norm_nonneg _)))
  have hH'_meas : AEStronglyMeasurable (H' u₀) volume :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).aestronglyMeasurable_comp₂
      (((contDiff_scaledMollifier hφ ε).continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable hGtilde_int.aestronglyMeasurable
  have hbound_H : ∀ᵐ z ∂volume, ∀ w ∈ Metric.ball u₀ δ₀, ‖H' w z‖ ≤ Mφ * ‖Gtilde z‖ :=
    .of_forall fun z w _ ↦ (opNorm_smulRight_le' _ _).trans
      (mul_le_mul_of_nonneg_right (hMφ (w - z)) (norm_nonneg _))
  have hdiff_H : ∀ᵐ z ∂volume, ∀ w ∈ Metric.ball u₀ δ₀, HasFDerivAt (H · z) (H' w z) w :=
    .of_forall fun z w _ ↦
      (hasFDerivAt_comp_sub_const
        ((contDiff_scaledMollifier hφ ε).differentiable (by simp) (w - z)).hasFDerivAt).smul_const
        (Gtilde z)
  have hfd_H := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds u₀ hδ₀) (eventually_of_mem (Metric.ball_mem_nhds u₀ hδ₀) hH_meas)
    hH_int hH'_meas hbound_H (hGtilde_int.norm.const_mul Mφ) hdiff_H
  have hev_eq : (fun w ↦ ∫ y, scaledMollifier φ ε y • G (w - y)) =ᶠ[𝓝 u₀]
      fun w ↦ ∫ z, H w z :=
    eventually_of_mem (Metric.ball_mem_nhds u₀ hδ₀) heq_conv
  have hfd_eq : fderiv ℝ (fun w ↦ ∫ y, scaledMollifier φ ε y • G (w - y)) u₀ =
      ∫ z, (fderiv ℝ (scaledMollifier φ ε) (u₀ - z)).smulRight (Gtilde z) :=
    (hfd_H.congr_of_eventuallyEq hev_eq).fderiv
  have hgtilde_drop :
      (∫ z, (fderiv ℝ (scaledMollifier φ ε) (u₀ - z)).smulRight (Gtilde z)) =
        ∫ z, (fderiv ℝ (scaledMollifier φ ε) (u₀ - z)).smulRight (G z) := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : u₀ - z ∈ tsupport (scaledMollifier φ ε)
    · obtain ⟨v, hv, hv_eq⟩ := tsupport_scaledMollifier_subset φ hε hz
      dsimp only at hv_eq
      have hz_eq : z = u₀ - ε • v := by rw [hv_eq]; abel
      have hz_mem : z ∈ Metric.closedBall u₀ (2 * δ₀) :=
        hz_eq ▸ sub_smul_mem_closedBall (r := 2 * δ₀) hR hε.le hv (by linarith)
      simp [Gtilde, hz_mem]
    · simp [fderiv_eq_zero_of_notMem_tsupport (scaledMollifier φ ε) fun h ↦
        hz (tsupport_fderiv_subset ℝ h)]
  have hsub_var :
      (∫ z, (fderiv ℝ (scaledMollifier φ ε) (u₀ - z)).smulRight (G z)) =
        ∫ v, (fderiv ℝ (scaledMollifier φ ε) v).smulRight (G (u₀ - v)) := by
    simpa [sub_sub_cancel] using integral_sub_left_eq_self
      (fun v ↦ (fderiv ℝ (scaledMollifier φ ε) v).smulRight (G (u₀ - v))) volume u₀
  have hsmul_var :
      (∫ v, (fderiv ℝ (scaledMollifier φ ε) v).smulRight (G (u₀ - v))) =
        ε ^ d • ∫ y, (fderiv ℝ (scaledMollifier φ ε) (ε • y)).smulRight (G (u₀ - ε • y)) := by
    have h1 := Measure.integral_comp_smul_of_nonneg volume
      (fun v ↦ (fderiv ℝ (scaledMollifier φ ε) v).smulRight (G (u₀ - v))) ε (hR := hε.le)
    rw [finrank_euclideanSpace_fin] at h1
    have h2 := congr_arg (ε ^ d • ·) h1
    rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (pow_ne_zero d hε.ne'), one_smul] at h2
    exact h2.symm
  have hfd_scaled : ∀ y, fderiv ℝ (scaledMollifier φ ε) (ε • y) =
      (ε ^ (-(d : ℤ)) * ε⁻¹) • fderiv ℝ φ y := by
    intro y
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ε⁻¹ • w)
        (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (ε • y) :=
      (hasFDerivAt_id (ε • y)).const_smul ε⁻¹
    have hcomp := (hφ.1.differentiable (by simp) (ε⁻¹ • (ε • y))).hasFDerivAt.comp (ε • y) hlin
    have hmul := hcomp.const_mul (ε ^ (-(d : ℤ)))
    have heq_fn : (fun y_1 ↦ ε ^ (-(d : ℤ)) * (φ ∘ HSMul.hSMul ε⁻¹) y_1) =
        scaledMollifier φ ε := rfl
    rw [heq_fn] at hmul
    rw [hmul.fderiv, inv_smul_smul₀ hε.ne']
    ext v; simp [mul_smul]
  rw [hfd_eq, hgtilde_drop, hsub_var, hsmul_var, ← integral_smul]
  have hsimp_int :
      (∫ y, ε ^ d • ((fderiv ℝ (scaledMollifier φ ε) (ε • y)).smulRight (G (u₀ - ε • y)))) =
        ∫ y, (fderiv ℝ φ y).smulRight (ε⁻¹ • G (u₀ - ε • y)) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [hfd_scaled y]; ext v
    have hcoef : ε ^ d * (ε ^ (-(d : ℤ)) * ε⁻¹ * fderiv ℝ φ y v) = fderiv ℝ φ y v * ε⁻¹ := by
      rw [zpow_neg, zpow_natCast]; have hne : ε ^ d ≠ 0 := pow_ne_zero d hε.ne'; field_simp
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
    rw [smul_eq_mul, hcoef]
  rw [hsimp_int]
  have hint_φ : Integrable (fderiv ℝ φ) volume :=
    (hφ.1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hφ.2.1.fderiv ℝ)
  let smulR : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).flip (ε⁻¹ • G u₀)
  have hsmulR_eq : (fun y ↦ (fderiv ℝ φ y).smulRight (ε⁻¹ • G u₀)) =
      fun y ↦ smulR (fderiv ℝ φ y) := by ext y v; rfl
  have hzero_int : (∫ y, (fderiv ℝ φ y).smulRight (ε⁻¹ • G u₀)) = 0 := by
    rw [hsmulR_eq, smulR.integral_comp_comm hint_φ, integral_fderiv_mollifier_eq_zero hφ, map_zero]
  have hint_sub : Integrable (fun y ↦ (fderiv ℝ φ y).smulRight (ε⁻¹ • G (u₀ - ε • y))) volume := by
    have heq_gt : (fun y ↦ (fderiv ℝ φ y).smulRight (ε⁻¹ • G (u₀ - ε • y))) =
        fun y ↦ (fderiv ℝ φ y).smulRight (ε⁻¹ • Gtilde (u₀ - ε • y)) := by
      ext y v
      by_cases hy : y ∈ tsupport φ
      · simp [Gtilde, sub_smul_mem_closedBall (r := 2 * δ₀) hR hε.le hy (by linarith)]
      · simp [fderiv_phi_eq_zero_of_notMem_tsupport φ hy]
    rw [heq_gt]
    have hmeas_g : AEStronglyMeasurable
        (fun y ↦ (fderiv ℝ φ y).smulRight (ε⁻¹ • Gtilde (u₀ - ε • y))) volume :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin m))).aestronglyMeasurable_comp₂
        (hφ.1.continuous_fderiv (by simp)).aestronglyMeasurable
        ((hGtilde_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_smul u₀ hε.ne')).const_smul ε⁻¹)
    obtain ⟨MG, hMG⟩ := (isCompact_closedBall u₀ (2 * δ₀)).exists_bound_of_continuousOn
      hG.continuousOn
    refine (hint_φ.norm.const_mul (ε⁻¹ * max MG 0)).mono' hmeas_g (.of_forall fun y ↦ ?_)
    refine (opNorm_smulRight_le' _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_comm ‖fderiv ℝ φ y‖]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le))
      (norm_nonneg _)
    dsimp only [Gtilde]
    by_cases hy : u₀ - ε • y ∈ Metric.closedBall u₀ (2 * δ₀)
    · rw [Set.indicator_of_mem hy]; exact (hMG _ hy).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
  have hint_c : Integrable (fun y ↦ (fderiv ℝ φ y).smulRight (ε⁻¹ • G u₀)) volume :=
    hsmulR_eq ▸ smulR.integrable_comp hint_φ
  rw [← sub_zero (∫ y, (fderiv ℝ φ y).smulRight (ε⁻¹ • G (u₀ - ε • y))), ← hzero_int,
    ← integral_sub hint_sub hint_c]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ext v; simp [smul_sub]

private lemma tendsto_fderiv_mollify_of_differentiableAt {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    {u₀ : EuclideanSpace ℝ (Fin d)} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hF : LipschitzOnWith K F (Metric.closedBall u₀ (2 * δ₀)))
    (hu₀ : DifferentiableAt ℝ F u₀)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsMollifier φ)
    {R : ℝ} (hR_pos : 0 < R) (hR : tsupport φ ⊆ Metric.closedBall 0 R) :
    Tendsto (fun ε ↦ fderiv ℝ (fun w ↦ ∫ y, scaledMollifier φ ε y • F (w - y)) u₀)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ F u₀)) := by
  let L := fderiv ℝ F u₀
  let ε₁ := δ₀ / (2 * R)
  have hε₁ : 0 < ε₁ := div_pos hδ₀ (by positivity)
  have hε₁R : ε₁ * R < δ₀ := by
    have hhalf : ε₁ * R = δ₀ / 2 := by dsimp only [ε₁]; field_simp
    rw [hhalf]; exact half_lt_self hδ₀
  have hL_lip : LipschitzOnWith ‖L‖₊ L (Metric.closedBall u₀ (2 * δ₀)) :=
    L.lipschitzWith.lipschitzOnWith
  have hL_rep1 := fderiv_mollify_vec_eq_integral_fderiv_phi hδ₀ hL_lip hφ hR hε₁ hε₁R
  have hL_rep2 := (mollify_vec_fderiv_eq hδ₀ hL_lip hφ hR hε₁ hε₁R).2
  have hL_int_eq : (∫ y, scaledMollifier φ ε₁ y • fderiv ℝ (fun x ↦ L x) (u₀ - y)) = L := by
    have hfdL : ∀ z, fderiv ℝ (fun x ↦ L x) z = L := fun z ↦ L.fderiv
    simp_rw [hfdL]; rw [integral_smul_const, integral_scaledMollifier_eq_one hφ hε₁, one_smul]
  have hL_fderiv : L = ∫ y, (fderiv ℝ φ y).smulRight (- L y) :=
    calc L = ∫ y, scaledMollifier φ ε₁ y • fderiv ℝ (fun x ↦ L x) (u₀ - y) := hL_int_eq.symm
      _ = fderiv ℝ (fun w ↦ ∫ y, scaledMollifier φ ε₁ y • L (w - y)) u₀ := hL_rep2.symm
      _ = ∫ y, (fderiv ℝ φ y).smulRight (ε₁⁻¹ • (L (u₀ - ε₁ • y) - L u₀)) := hL_rep1
      _ = ∫ y, (fderiv ℝ φ y).smulRight (- L y) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [map_sub, map_smul, sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hε₁.ne']
  let F_dom : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun ε y ↦ (fderiv ℝ φ y).smulRight (ε⁻¹ • (F (u₀ - ε • y) - F u₀))
  let bound_dom : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖fderiv ℝ φ y‖ * ((K : ℝ) * R)
  have hint_φ : Integrable (fderiv ℝ φ) volume :=
    (hφ.1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hφ.2.1.fderiv ℝ)
  have hFtilde_int : Integrable (Set.indicator (Metric.closedBall u₀ (2 * δ₀)) F) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hF.continuousOn.integrableOn_compact (isCompact_closedBall u₀ _))
  have hmeas_dom : ∀ ε ∈ Set.Ioo (0 : ℝ) (δ₀ / R), AEStronglyMeasurable (F_dom ε) volume := by
    rintro ε ⟨hε_pos, hε_lt⟩
    have hεR : ε * R < δ₀ := (lt_div_iff₀ hR_pos).mp hε_lt
    let Ftilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
      Set.indicator (Metric.closedBall u₀ (2 * δ₀)) F
    have heq_ft : F_dom ε =
        fun y ↦ (fderiv ℝ φ y).smulRight (ε⁻¹ • (Ftilde (u₀ - ε • y) - F u₀)) := by
      ext y v
      by_cases hy : y ∈ tsupport φ
      · simp [F_dom, Ftilde, sub_smul_mem_closedBall (r := 2 * δ₀) hR hε_pos.le hy (by linarith)]
      · simp [F_dom, fderiv_phi_eq_zero_of_notMem_tsupport φ hy]
    rw [heq_ft]
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))).aestronglyMeasurable_comp₂
      (hφ.1.continuous_fderiv (by simp)).aestronglyMeasurable
      (((hFtilde_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_smul u₀ hε_pos.ne')).sub
        aestronglyMeasurable_const).const_smul ε⁻¹)
  have hbound_dom : ∀ ε ∈ Set.Ioo (0 : ℝ) (δ₀ / R), ∀ᵐ y ∂volume, ‖F_dom ε y‖ ≤ bound_dom y := by
    rintro ε ⟨hε_pos, hε_lt⟩
    have hεR : ε * R < δ₀ := (lt_div_iff₀ hR_pos).mp hε_lt
    refine .of_forall fun y ↦ (opNorm_smulRight_le' _ _).trans ?_
    by_cases hy : y ∈ tsupport φ
    · have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR hy)
      have hmem := sub_smul_mem_closedBall (u₀ := u₀) (r := 2 * δ₀) hR hε_pos.le hy (by linarith)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      have hdist := hF.dist_le_mul (x := u₀ - ε • y) (y := u₀)
        hmem (Metric.mem_closedBall_self (by positivity))
      rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hε_pos.le] at hdist
      have hle_KR : ε⁻¹ * ‖F (u₀ - ε • y) - F u₀‖ ≤ (K : ℝ) * R := by
        calc ε⁻¹ * ‖F (u₀ - ε • y) - F u₀‖
            ≤ ε⁻¹ * ((K : ℝ) * (ε * ‖y‖)) :=
              mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hε_pos.le)
          _ = (K : ℝ) * ‖y‖ := by field_simp [hε_pos.ne']
          _ ≤ (K : ℝ) * R := mul_le_mul_of_nonneg_left hyR K.coe_nonneg
      exact mul_le_mul_of_nonneg_left hle_KR (norm_nonneg _)
    · rw [fderiv_phi_eq_zero_of_notMem_tsupport φ hy, norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg K.coe_nonneg hR_pos.le)
  have hlim_dom : ∀ᵐ y ∂volume,
      Tendsto (fun ε ↦ F_dom ε y) (𝓝[>] (0 : ℝ)) (𝓝 ((fderiv ℝ φ y).smulRight (- L y))) := by
    refine .of_forall fun y ↦ ?_
    have hd_line : HasDerivAt (fun t : ℝ ↦ F (u₀ + t • y)) (L y) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ u₀ + t • y) y 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add u₀
      have h2 : HasFDerivAt F L (u₀ + (0 : ℝ) • y) := by simpa using hu₀.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd_line
    have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun ε : ℝ ↦ -ε) (𝓝 (0 : ℝ)) (𝓝 (- (0 : ℝ))) :=
          continuous_neg.continuousAt.tendsto
        rw [neg_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact neg_ne_zero.mpr hε.ne'
    have hvec : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (F (u₀ - ε • y) - F u₀)) (𝓝[>] (0 : ℝ)) (𝓝 (- L y)) := by
      refine ((hslope.comp hneg).neg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp only [Function.comp_apply, zero_add, zero_smul, add_zero, inv_neg, neg_smul, neg_neg,
        sub_eq_add_neg]
    exact (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin m))) (fderiv ℝ φ y)).continuous.tendsto (- L y)).comp hvec
  have htend_int : Tendsto (fun ε ↦ ∫ y, F_dom ε y) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [hL_fderiv]
    exact tendsto_integral_filter_of_dominated_convergence bound_dom
      (eventually_of_mem (Ioo_mem_nhdsGT (div_pos hδ₀ hR_pos)) hmeas_dom)
      (eventually_of_mem (Ioo_mem_nhdsGT (div_pos hδ₀ hR_pos)) hbound_dom)
      (hint_φ.norm.mul_const ((K : ℝ) * R)) hlim_dom
  refine htend_int.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ₀ hR_pos)] with ε ⟨hε_pos, hε_lt⟩
  exact (fderiv_mollify_vec_eq_integral_fderiv_phi hδ₀ hF hφ hR hε_pos
    ((lt_div_iff₀ hR_pos).mp hε_lt)).symm

/-- Clarke's null-set avoidance theorem for vector-valued locally Lipschitz maps on
`EuclideanSpace ℝ (Fin d)`: removing a Lebesgue-null set `S` from the differentiability points
defining the Bouligand limiting Jacobian does not shrink its closed convex hull
`clarkeJacobian F x`. -/
theorem clarkeJacobian_eq_convexHull_bouligandJacobianAvoid {d m : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    {U : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hU : U ∈ 𝓝 x) (hF : LipschitzOnWith K F U)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasureTheory.volume S = 0) :
    VariationalAnalysis.clarkeJacobian F x =
      convexHull ℝ {M | ∃ u : ℕ → EuclideanSpace ℝ (Fin d), Tendsto u atTop (𝓝 x) ∧
        (∀ k, u k ∉ S ∧ DifferentiableAt ℝ F (u k)) ∧
        Tendsto (fun k ↦ fderiv ℝ F (u k)) atTop (𝓝 M)} := by
  let B_S : Set (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    {M | ∃ u : ℕ → EuclideanSpace ℝ (Fin d), Tendsto u atTop (𝓝 x) ∧
      (∀ k, u k ∉ S ∧ DifferentiableAt ℝ F (u k)) ∧
      Tendsto (fun k ↦ fderiv ℝ F (u k)) atTop (𝓝 M)}
  change VariationalAnalysis.clarkeJacobian F x = convexHull ℝ B_S
  refine Subset.antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos d with rfl | _
    · have hxS : x ∉ S := fun hx_mem ↦ by
        have huniv : ({x} : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ :=
          Set.eq_univ_of_forall fun z ↦ Subsingleton.elim z x
        have hpos :
            (0 : ENNReal) < MeasureTheory.volume ({x} : Set (EuclideanSpace ℝ (Fin 0))) := by
          rw [huniv]
          exact Measure.measure_univ_pos.mpr
            (NeZero.ne (volume : Measure (EuclideanSpace ℝ (Fin 0))))
        exact absurd (hpos.trans_le (hS ▸ measure_mono (Set.singleton_subset_iff.mpr hx_mem)))
          (lt_irrefl 0)
      have hdF : DifferentiableAt ℝ F x := by
        have hconst : F = fun _ ↦ F x := funext fun z ↦ by rw [Subsingleton.elim z x]
        rw [hconst]; exact differentiableAt_const (F x)
      intro M _
      exact (Subsingleton.elim M (fderiv ℝ F x)) ▸
        subset_convexHull ℝ B_S ⟨fun _ ↦ x, tendsto_const_nhds, fun _ ↦ ⟨hxS, hdF⟩,
          tendsto_const_nhds⟩
    · have hB_S_bd : B_S ⊆ Metric.closedBall 0 (K : ℝ) := by
        rintro M ⟨u, hux, -, huf⟩
        rw [mem_closedBall_zero_iff]
        refine le_of_tendsto huf.norm ?_
        filter_upwards [hux (interior_mem_nhds.mpr hU)] with k hk
        exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hk) hF
      have hB_S_closed : IsClosed B_S := by
        rw [← isSeqClosed_iff_isClosed]
        intro MSeq M hMSeq hM
        choose u hux hud huf using hMSeq
        choose k hk_u hk_f using fun n : ℕ ↦
          let hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          (((hux n).eventually (Metric.ball_mem_nhds x hpos)).and
            ((huf n).eventually (Metric.ball_mem_nhds (MSeq n) hpos))).exists
        refine ⟨fun n ↦ u n (k n), ?_, fun n ↦ hud n (k n), ?_⟩
        · rw [Metric.tendsto_atTop]; intro η hη
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) η hη
          refine ⟨N, fun n hn ↦ (hk_u n).trans ?_⟩
          have hN' := hN n hn
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          rwa [Real.dist_eq, sub_zero, one_div, abs_of_pos hpos] at hN'
        · rw [Metric.tendsto_atTop]; intro η hη
          obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (η / 2) (half_pos hη)
          obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hM (η / 2) (half_pos hη)
          refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
          have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          rw [Real.dist_eq, sub_zero, one_div, abs_of_pos hpos] at h1
          calc dist (fderiv ℝ F (u n (k n))) M
              ≤ dist (fderiv ℝ F (u n (k n))) (MSeq n) + dist (MSeq n) M := dist_triangle _ _ _
            _ < ((n : ℝ) + 1)⁻¹ + η / 2 :=
                add_lt_add (hk_f n) (hN₂ n ((le_max_right N₁ N₂).trans hn))
            _ < η / 2 + η / 2 := add_lt_add_left h1 (η / 2)
            _ = η := add_halves η
      have hB_S_cpt : IsCompact B_S :=
        (isCompact_closedBall 0 (K : ℝ)).of_isClosed_subset hB_S_closed hB_S_bd
      rw [VariationalAnalysis.clarkeJacobian_def]
      refine convexHull_min ?_ (convex_convexHull ℝ B_S)
      intro L₀ hL₀; by_contra hnot
      obtain ⟨Λ, α, hα_lt, hα_gt⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ B_S) hB_S_cpt.convexHull.isClosed hnot
      obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior x
        (mem_interior_iff_mem_nhds.mpr hU)
      have hball_le : ∃ δ₁ > 0, Metric.ball x (2 * δ₁) ⊆ interior U ∧
          ∀ z ∈ Metric.ball x (2 * δ₁), z ∉ S → DifferentiableAt ℝ F z →
            Λ (fderiv ℝ F z) ≤ α := by
        by_contra hno; push Not at hno
        let ρ : ℕ → ℝ := fun n ↦ (δ₀ / 4) * ((n : ℝ) + 1)⁻¹
        have hsub_n : ∀ n : ℕ, Metric.ball x (2 * ρ n) ⊆ interior U := fun n z hz ↦ by
          refine hball₀ (Metric.mem_ball.mpr ?_)
          have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          calc dist z x < 2 * ((δ₀ / 4) * ((n : ℝ) + 1)⁻¹) := Metric.mem_ball.mp hz
            _ ≤ 2 * ((δ₀ / 4) * 1) := by gcongr
            _ < δ₀ := by linarith
        choose z hz_ball hz_S hz_diff hz_gt using fun n : ℕ ↦
          hno (ρ n) (by positivity) (hsub_n n)
        have hz_bd : ∀ n, fderiv ℝ F (z n) ∈ Metric.closedBall 0 (K : ℝ) := fun n ↦ by
          rw [mem_closedBall_zero_iff]
          exact norm_fderiv_le_of_lipschitzOn ℝ
            (mem_interior_iff_mem_nhds.mp (hsub_n n (hz_ball n))) hF
        obtain ⟨A, -, φ_sub, hφ_sub, hA_lim⟩ :=
          (isCompact_closedBall 0 (K : ℝ)).tendsto_subseq hz_bd
        have hz_lim := tendsto_subseq_of_ball_inv_add (c := δ₀ / 2) (half_pos hδ₀).le
          (fun n ↦ Metric.mem_ball.mpr ((Metric.mem_ball.mp (hz_ball n)).trans_le
            (le_of_eq (by ring))))
          hφ_sub
        have hA_mem : A ∈ B_S :=
          ⟨z ∘ φ_sub, hz_lim, fun k ↦ ⟨hz_S (φ_sub k), hz_diff (φ_sub k)⟩, hA_lim⟩
        have hge : α ≤ Λ A :=
          ge_of_tendsto ((Λ.continuous.tendsto A).comp hA_lim)
            (.of_forall fun k ↦ (hz_gt (φ_sub k)).le)
        exact absurd hge (not_le.mpr (hα_lt A (subset_convexHull ℝ B_S hA_mem)))
      obtain ⟨δ₁, hδ₁, hsub_δ₁, hball_le⟩ := hball_le
      obtain ⟨u, hux, hud, huf⟩ := VariationalAnalysis.mem_bouligandJacobian_iff.mp hL₀
      obtain ⟨k, hk_u, hk_Λ⟩ := ((hux.eventually (Metric.ball_mem_nhds x (half_pos hδ₁))).and
        (((Λ.continuous.tendsto L₀).comp huf).eventually (eventually_gt_nhds hα_gt))).exists
      have hF_ball : LipschitzOnWith K F (Metric.closedBall (u k) (2 * (δ₁ / 2))) := by
        refine hF.mono (Subset.trans ?_ (hsub_δ₁.trans interior_subset))
        intro z hz; rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]
        calc dist z x ≤ dist z (u k) + dist (u k) x := dist_triangle _ _ _
          _ < 2 * (δ₁ / 2) + δ₁ / 2 := add_lt_add_of_le_of_lt hz (Metric.mem_ball.mp hk_u)
          _ < 2 * δ₁ := by linarith
      obtain ⟨φ, hφ⟩ := exists_isMollifier d
      obtain ⟨R, hR_pos, hR⟩ := hφ.2.1.isBounded.subset_closedBall_lt 0 0
      have htend_Λ := (Λ.continuous.tendsto (fderiv ℝ F (u k))).comp
        (tendsto_fderiv_mollify_of_differentiableAt (half_pos hδ₁) hF_ball (hud k) hφ hR_pos hR)
      have hev_ε_pos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
      have hev_ε_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < (δ₁ / 2) / R :=
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (div_pos (half_pos hδ₁) hR_pos))
      have hev_ε_Λ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          α < Λ (fderiv ℝ (fun w ↦ ∫ y, scaledMollifier φ ε y • F (w - y)) (u k)) :=
        htend_Λ.eventually (eventually_gt_nhds hk_Λ)
      obtain ⟨ε, hε_pos, hε_lt, hε_Λ⟩ := (hev_ε_pos.and (hev_ε_lt.and hev_ε_Λ)).exists
      have hεR : ε * R < δ₁ / 2 := (lt_div_iff₀ hR_pos).mp hε_lt
      obtain ⟨hmoll_int, hmoll_eq⟩ :=
        mollify_vec_fderiv_eq (half_pos hδ₁) hF_ball hφ hR hε_pos hεR
      have hΛ_eq : Λ (fderiv ℝ (fun w ↦ ∫ y, scaledMollifier φ ε y • F (w - y)) (u k)) =
          ∫ y, scaledMollifier φ ε y * Λ (fderiv ℝ F (u k - y)) := by
        rw [hmoll_eq, ← Λ.integral_comp_comm hmoll_int]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only; rw [ContinuousLinearMap.map_smul, smul_eq_mul]
      have hae_notS' : ∀ᵐ z ∂volume, z ∉ S :=
        ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hS)
      have hae_notS : ∀ᵐ y ∂volume, u k - y ∉ S :=
        (Measure.measurePreserving_sub_left volume (u k)).quasiMeasurePreserving.ae hae_notS'
      have hae_diff : ∀ᵐ y ∂volume,
          u k - y ∈ Metric.ball x (2 * δ₁) → DifferentiableAt ℝ F (u k - y) := by
        have hae_ball : ∀ᵐ z ∂volume, z ∈ Metric.ball x (2 * δ₁) → DifferentiableAt ℝ F z := by
          filter_upwards [(hF.mono (hsub_δ₁.trans interior_subset)).ae_differentiableWithinAt_of_mem
            (μ := volume)] with z hz_dw hz_mem
          exact (hz_dw hz_mem).differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)
        exact (Measure.measurePreserving_sub_left volume (u k)).quasiMeasurePreserving.ae hae_ball
      have hle_int : (∫ y, scaledMollifier φ ε y * Λ (fderiv ℝ F (u k - y))) ≤ α := by
        have hint_lam : Integrable (fun y ↦ scaledMollifier φ ε y * Λ (fderiv ℝ F (u k - y))) :=
          (Λ.integrable_comp hmoll_int).congr (.of_forall fun y ↦ by
            dsimp only; rw [ContinuousLinearMap.map_smul, smul_eq_mul])
        refine integral_scaledMollifier_mul_le_of_ae hφ hε_pos hint_lam ?_
        filter_upwards [hae_notS, hae_diff] with y hyS hydiff hyt
        have hy_ball : u k - y ∈ Metric.ball x (2 * δ₁) := by
          have h1 := sub_mem_ball_of_mem_tsupport_scaledMollifier hR hε_pos hk_u hyt hεR
          exact Metric.ball_subset_ball (by linarith) h1
        exact hball_le (u k - y) hy_ball hyS (hydiff hy_ball)
      rw [hΛ_eq] at hε_Λ
      exact absurd hle_int (not_le.mpr hε_Λ)
  · rw [VariationalAnalysis.clarkeJacobian_def]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro M ⟨u, hux, hud, huf⟩
    exact subset_convexHull ℝ _
      (VariationalAnalysis.mem_bouligandJacobian_iff.mpr ⟨u, hux, fun k ↦ (hud k).2, huf⟩)

/-- Sum inclusion for generalized Hessians of locally `C^{1,1}` functions:
`\Hess(h_1 + h_2; x) \subseteq \Hess(h_1; x) + \Hess(h_2; x)`. -/
theorem generalizedHessian_add_subset {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₁ : IsC11On G h₁) (hh₂ : IsC11On G h₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    generalizedHessian (h₁ + h₂) x ⊆ generalizedHessian h₁ x + generalizedHessian h₂ x := by
  have hh₁₂ : IsC11On G (h₁ + h₂) := hh₁.add hh₂ hG
  rw [generalizedHessian_eq_image_clarkeJacobian hG hh₁₂ hx,
    generalizedHessian_eq_image_clarkeJacobian hG hh₁ hx,
    generalizedHessian_eq_image_clarkeJacobian hG hh₂ hx]
  let e := VariationalAnalysis.euclideanCLMToMatrix d d
  suffices hclarke : VariationalAnalysis.clarkeJacobian (gradient (h₁ + h₂)) x ⊆
      VariationalAnalysis.clarkeJacobian (gradient h₁) x +
        VariationalAnalysis.clarkeJacobian (gradient h₂) x by
    rintro M ⟨L, hL, rfl⟩
    obtain ⟨L₁, hL₁, L₂, hL₂, rfl⟩ := hclarke hL
    exact ⟨e L₁, ⟨L₁, hL₁, rfl⟩, e L₂, ⟨L₂, hL₂, rfl⟩, (map_add e L₁ L₂).symm⟩
  have hev_grad : gradient (h₁ + h₂) =ᶠ[𝓝 x] gradient h₁ + gradient h₂ := by
    filter_upwards [hG.mem_nhds hx] with y hy
    have hd₁ : DifferentiableAt ℝ h₁ y :=
      ((hh₁.contDiffOn y hy).differentiableWithinAt one_ne_zero).differentiableAt (hG.mem_nhds hy)
    have hd₂ : DifferentiableAt ℝ h₂ y :=
      ((hh₂.contDiffOn y hy).differentiableWithinAt one_ne_zero).differentiableAt (hG.mem_nhds hy)
    exact TauCeti.gradient_add hd₁ hd₂
  rw [VariationalAnalysis.clarkeJacobian_congr hev_grad]
  obtain ⟨K₁, U₁, hU₁, hlip₁⟩ := hh₁.locallyLipschitzOn_gradient hx
  rw [hG.nhdsWithin_eq hx] at hU₁
  obtain ⟨K₂, U₂, hU₂, hlip₂⟩ := hh₂.locallyLipschitzOn_gradient hx
  rw [hG.nhdsWithin_eq hx] at hU₂
  let U := G ∩ (U₁ ∩ U₂)
  have hU_mem : U ∈ 𝓝 x := Filter.inter_mem (hG.mem_nhds hx) (Filter.inter_mem hU₁ hU₂)
  have hlip₁₂ : LipschitzOnWith (K₁ + K₂) (gradient h₁ + gradient h₂) U := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    simp only [Pi.add_apply, NNReal.coe_add]
    calc dist (gradient h₁ a + gradient h₂ a) (gradient h₁ b + gradient h₂ b)
        ≤ dist (gradient h₁ a) (gradient h₁ b) + dist (gradient h₂ a) (gradient h₂ b) :=
          dist_add_add_le _ _ _ _
      _ ≤ (K₁ : ℝ) * dist a b + (K₂ : ℝ) * dist a b :=
          add_le_add (hlip₁.dist_le_mul (x := a) (y := b) ha.2.1 hb.2.1)
            (hlip₂.dist_le_mul (x := a) (y := b) ha.2.2 hb.2.2)
      _ = ((K₁ : ℝ) + K₂) * dist a b := by ring
  let S₁ := {z ∈ G | ¬ DifferentiableAt ℝ (gradient h₁) z}
  let S₂ := {z ∈ G | ¬ DifferentiableAt ℝ (gradient h₂) z}
  have hS₁ : MeasureTheory.volume S₁ = 0 := by
    rw [show S₁ = {z | ¬ (z ∈ G → DifferentiableAt ℝ (gradient h₁) z)} by ext; simp [S₁]]
    exact ae_iff.mp (hh₁.locallyLipschitzOn_gradient.ae_differentiableAt_of_mem hG (μ := volume))
  have hS₂ : MeasureTheory.volume S₂ = 0 := by
    rw [show S₂ = {z | ¬ (z ∈ G → DifferentiableAt ℝ (gradient h₂) z)} by ext; simp [S₂]]
    exact ae_iff.mp (hh₂.locallyLipschitzOn_gradient.ae_differentiableAt_of_mem hG (μ := volume))
  have hS : MeasureTheory.volume (S₁ ∪ S₂) = 0 := measure_union_null hS₁ hS₂
  rw [clarkeJacobian_eq_convexHull_bouligandJacobianAvoid hU_mem hlip₁₂ hS]
  have hconv_sum : Convex ℝ
      (VariationalAnalysis.clarkeJacobian (gradient h₁) x +
        VariationalAnalysis.clarkeJacobian (gradient h₂) x) :=
    (VariationalAnalysis.convex_clarkeJacobian (gradient h₁) x).add
      (VariationalAnalysis.convex_clarkeJacobian (gradient h₂) x)
  refine convexHull_min ?_ hconv_sum
  rintro M ⟨u, hux, hud, huf⟩
  have hnhds_int : G ∩ (interior U₁ ∩ interior U₂) ∈ 𝓝 x :=
    Filter.inter_mem (hG.mem_nhds hx)
      (Filter.inter_mem (interior_mem_nhds.mpr hU₁) (interior_mem_nhds.mpr hU₂))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hux.eventually hnhds_int)
  let v := fun k ↦ u (k + N)
  have hv_lim : Tendsto v atTop (𝓝 x) := hux.comp (tendsto_add_atTop_nat N)
  have hv_mem : ∀ k, v k ∈ G ∧ v k ∈ interior U₁ ∧ v k ∈ interior U₂ :=
    fun k ↦ hN (k + N) (Nat.le_add_left N k)
  have hv_diff₁ : ∀ k, DifferentiableAt ℝ (gradient h₁) (v k) := fun k ↦ by
    by_contra hnot; exact (hud (k + N)).1 (Or.inl ⟨(hv_mem k).1, hnot⟩)
  have hv_diff₂ : ∀ k, DifferentiableAt ℝ (gradient h₂) (v k) := fun k ↦ by
    by_contra hnot; exact (hud (k + N)).1 (Or.inr ⟨(hv_mem k).1, hnot⟩)
  have hv_bd₁ : ∀ k, fderiv ℝ (gradient h₁) (v k) ∈ Metric.closedBall 0 (K₁ : ℝ) := fun k ↦ by
    rw [mem_closedBall_zero_iff]
    exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (hv_mem k).2.1) hlip₁
  obtain ⟨M₁, -, φ₁, hφ₁, hM₁⟩ := (isCompact_closedBall 0 (K₁ : ℝ)).tendsto_subseq hv_bd₁
  have hv_bd₂ : ∀ k, fderiv ℝ (gradient h₂) (v (φ₁ k)) ∈ Metric.closedBall 0 (K₂ : ℝ) := fun k ↦ by
    rw [mem_closedBall_zero_iff]
    exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp (hv_mem (φ₁ k)).2.2) hlip₂
  obtain ⟨M₂, -, φ₂, hφ₂, hM₂⟩ := (isCompact_closedBall 0 (K₂ : ℝ)).tendsto_subseq hv_bd₂
  let ψ := φ₁ ∘ φ₂
  have hψ_strict : StrictMono ψ := hφ₁.comp hφ₂
  have hvψ_lim : Tendsto (v ∘ ψ) atTop (𝓝 x) := hv_lim.comp hψ_strict.tendsto_atTop
  have hM₁_mem : M₁ ∈ VariationalAnalysis.clarkeJacobian (gradient h₁) x :=
    VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian (gradient h₁) x
      (VariationalAnalysis.mem_bouligandJacobian_iff.mpr
        ⟨v ∘ ψ, hvψ_lim, fun k ↦ hv_diff₁ (ψ k), hM₁.comp hφ₂.tendsto_atTop⟩)
  have hM₂_mem : M₂ ∈ VariationalAnalysis.clarkeJacobian (gradient h₂) x :=
    VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian (gradient h₂) x
      (VariationalAnalysis.mem_bouligandJacobian_iff.mpr
        ⟨v ∘ ψ, hvψ_lim, fun k ↦ hv_diff₂ (ψ k), hM₂⟩)
  have hsum_lim : Tendsto (fun k ↦ fderiv ℝ (gradient h₁ + gradient h₂) (v (ψ k)))
      atTop (𝓝 (M₁ + M₂)) := by
    have heq : (fun k ↦ fderiv ℝ (gradient h₁ + gradient h₂) (v (ψ k))) =
        fun k ↦ fderiv ℝ (gradient h₁) (v (ψ k)) + fderiv ℝ (gradient h₂) (v (ψ k)) := by
      ext k w
      rw [fderiv_add (hv_diff₁ (ψ k)) (hv_diff₂ (ψ k)), add_apply]
    rw [heq]
    exact (hM₁.comp hφ₂.tendsto_atTop).add hM₂
  have hM_lim' : Tendsto (fun k ↦ fderiv ℝ (gradient h₁ + gradient h₂) (v (ψ k))) atTop (𝓝 M) :=
    huf.comp ((tendsto_add_atTop_nat N).comp hψ_strict.tendsto_atTop)
  have hM_eq : M = M₁ + M₂ := tendsto_nhds_unique hM_lim' hsum_lim
  exact hM_eq ▸ ⟨M₁, hM₁_mem, M₂, hM₂_mem, rfl⟩

end Papers.arxiv_2605_08491
