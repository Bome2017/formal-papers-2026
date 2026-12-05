module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daozhi Han, Nan Jiang, Jonah H. Nissan,
   Sayantan Sarkar, "A family of second order, linear, unconditionally stable methods for the
   Cahn-Hilliard-Navier-Stokes equations", arXiv:2608.26046, https://arxiv.org/abs/2608.26046.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Gauss--Green Cutoffs, PDE Integration by Parts, `L⁴` Embeddings, and MMS Fields

Foundational analytic infrastructure for the linear, unconditionally stable IMEX
Cahn--Hilliard--Navier--Stokes (CHNS) scheme of `arXiv:2608.26046`:

1. **Linearity of spatial differential operators**: compatibility of `gradient`,
   `Laplacian.laplacian`, and `MeasureTheory.fderivDivergence` with sums, scalar multiples,
   and finite linear combinations.
2. **Classical Gauss--Green cutoffs and CHNS PDE integration by parts**: cutoff globalization of
   `ContDiffOn ℝ 1` fields on bounded open `IsGaussGreenBoundaryDomain` domains `Ω ⊆ ℝ^d`, the
   product-rule Gauss--Green formula, the five CHNS PDE integration-by-parts identities (phase
   advection, Neumann chemical-potential Laplacian, solenoidal pressure orthogonality, convective
   skew-symmetry, and vector viscous Dirichlet energy), and `vecGradL2NormSq`.
3. **Sobolev `L⁴` embeddings and Hölder integrability (`1 ≤ d ≤ 3`)**: `W^{1,2}(Ω) ↪ L⁴(Ω)` and
   `H¹₀(Ω; ℝ^d) ↪ L⁴(Ω; ℝ^d)` on bounded Lipschitz domains via `euclideanSplitEquiv`, together
   with `(4, 4, 2)` and `(4, 2, 4)` Hölder integrability of CHNS weak-form trilinear couplings.
4. **Method of Manufactured Solutions (MMS) analytical fields on `[0, 1]²`**: `mmsVel`,
   `mmsPressure`, and `mmsPhi`, with exact divergence-freeness, no-slip boundary vanishing, and
   homogeneous Neumann boundary derivatives on all four faces of `[0, 1]²`.

## Main declarations

* **Operator linearity**: `gradient_fun_add`, `gradient_fun_sub`, `gradient_fun_const_mul`,
  `gradient_fun_sum`, `gradient_fun_linearComb`, `laplacian_fun_add`, `laplacian_fun_sub`,
  `laplacian_fun_const_smul`, `laplacian_fun_sum`, `laplacian_fun_linearComb`,
  `fderivDivergence_fun_add`, `fderivDivergence_fun_sub`, `fderivDivergence_fun_const_smul`,
  `fderivDivergence_fun_sum`, `fderivDivergence_fun_linearComb`.
* **Gauss--Green cutoffs & PDE IBP**: `integrableOn_fderivDivergence_of_contDiffOn`,
  `integral_fderivDivergence_eq_boundary_of_contDiffOn`,
  `integral_mul_fderivDivergence_add_inner_grad_of_contDiffOn`,
  `integral_fderivDivergence_smul_mul_eq_neg_inner_grad`,
  `integral_mul_laplacian_eq_neg_inner_grad`,
  `integral_inner_grad_eq_zero_of_divFree_dirichlet`,
  `integral_inner_directionalConvection_self_eq_zero`,
  `integral_inner_vecLaplacian_self_eq_neg_sum_grad`, `vecGradL2NormSq`,
  `vecGradL2NormSq_def`, `vecGradL2NormSq_nonneg`, `vecGradL2NormSq_zero`,
  `integral_inner_vecLaplacian_self_eq_neg_vecGradL2NormSq`.
* **Sobolev `L⁴` & Hölder integrability**:
  `exists_eLpNorm_four_w1p_le_of_isBoundedLipschitzDomain`,
  `memLp_four_w1p_of_isBoundedLipschitzDomain`, `memLp_four_velocityValFun`,
  `integrable_w1p_mul_velocity_inner_grad`, `integrable_w1p_mul_lp_mul_w1p`,
  `integrable_w1p_smul_grad_inner_velocity`, `integral_w1p_smul_grad_inner_velocity`.
* **MMS fields**: `mmsVel`, `mmsVel_def`, `mmsPressure`, `mmsPressure_def`, `mmsPhi`,
  `mmsPhi_def`, `contDiff_mmsVel`, `contDiff_mmsPressure`, `contDiff_mmsPhi`,
  `pointwiseDiv_mmsVel_eq_zero`, `fderivDivergence_mmsVel_eq_zero`,
  `mmsVel_eq_zero_on_frontier_unitSquare`, `inner_gradient_mmsPhi_left_face`,
  `inner_gradient_mmsPhi_right_face`, `inner_gradient_mmsPhi_bottom_face`,
  `inner_gradient_mmsPhi_top_face`, `mmsPhi_normalDeriv_eq_zero_on_faces`.

## Source correspondence

- Specification file: `CHNS_final.tex`:
  - `\label{model}` and `\label{uncon_stab}`: PDE operators, cutoffs, Gauss--Green IBP
    identities, and `L⁴`/Hölder integrability.
  - `\label{eq:mms_u}`, `\label{eq:mms_phi}`: `mmsVel`, `mmsPressure`,
    `mmsPhi`, divergence-freeness, and boundary conditions on `[0, 1]²`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_26046

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
  TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Linearity of Spatial Differential Operators -/

section OperatorLinearity

section GradientAndLaplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The gradient of a pointwise sum of two differentiable scalar fields is the sum of their
gradients. -/
theorem gradient_fun_add {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y + g y) x = ∇ f x + ∇ g x :=
  TauCeti.gradient_add hf hg

/-- The gradient of a pointwise difference of two differentiable scalar fields is the difference of
their gradients. -/
theorem gradient_fun_sub {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y - g y) x = ∇ f x - ∇ g x :=
  TauCeti.gradient_sub hf hg

/-- The gradient of a constant real scalar multiple `y ↦ c * f y` is `c • ∇ f x`. -/
theorem gradient_fun_const_mul (c : ℝ) (f : E → ℝ) (x : E) :
    ∇ (fun y ↦ c * f y) x = c • ∇ f x := by
  change ∇ (c • f) x = c • ∇ f x
  simpa only [conj_trivial] using TauCeti.gradient_const_smul c (f := f) (x := x)

/-- The gradient of a finite pointwise sum of differentiable scalar fields is the sum of their
gradients. -/
theorem gradient_fun_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    ∇ (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, ∇ (f k) x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [toDual_gradient, map_sum]
  exact fderiv_fun_sum hf

/-- The gradient of a finite linear combination `y ↦ ∑ k ∈ s, c k * f k y` of differentiable
scalar fields equals `∑ k ∈ s, c k • ∇ (f k) x`. -/
theorem gradient_fun_linearComb {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {f : ι → E → ℝ} {x : E} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    ∇ (fun y ↦ ∑ k ∈ s, c k * f k y) x = ∑ k ∈ s, c k • ∇ (f k) x := by
  rw [gradient_fun_sum s fun k hk ↦ (hf k hk).const_mul (c k)]
  exact Finset.sum_congr rfl fun k _ ↦ gradient_fun_const_mul (c k) (f k) x

/-- The Laplacian of a pointwise sum of two `C²` functions at `x` is the sum of their
Laplacians. -/
theorem laplacian_fun_add {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y + g y) x = Δ f x + Δ g x := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ f z + g z) y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_fun_add (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have hfd_f : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfd_g : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    hev.fderiv_eq, fderiv_fun_add hfd_f hfd_g, map_add]

/-- The Laplacian of a pointwise difference of two `C²` functions at `x` is the difference of their
Laplacians. -/
theorem laplacian_fun_sub {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Δ (fun y ↦ f y - g y) x = Δ f x - Δ g x := by
  have hneg : Δ (fun y ↦ -g y) x = -Δ g x := by
    simpa only [Function.comp_def, neg_apply, ContinuousLinearMap.id_apply] using
      hg.laplacian_CLM_comp_left (l := -ContinuousLinearMap.id ℝ F)
  simpa only [sub_eq_add_neg, hneg] using laplacian_fun_add hf hg.neg

/-- The Laplacian of a scalar multiple `y ↦ c • f y` of a `C²` function at `x` is `c • Δ f x`. -/
theorem laplacian_fun_const_smul (c : ℝ) {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun y ↦ c • f y) x = c • Δ f x := by
  simpa only [Function.comp_def, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply] using
    hf.laplacian_CLM_comp_left (l := c • ContinuousLinearMap.id ℝ F)

/-- The Laplacian of a finite pointwise sum of `C²` functions at `x` is the sum of their
Laplacians. -/
theorem laplacian_fun_sum {ι : Type*} (s : Finset ι) {f : ι → E → F} {x : E}
    (hf : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) x) :
    Δ (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, Δ (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : ContDiffAt ℝ 2 (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ 2 (fun y ↦ ∑ k ∈ s, f k y) x :=
      ContDiffAt.sum fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    rw [laplacian_fun_add hfa hfs, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- The Laplacian of a finite linear combination `y ↦ ∑ k ∈ s, c k • f k y` of `C²` functions at
`x` equals `∑ k ∈ s, c k • Δ (f k) x`. -/
theorem laplacian_fun_linearComb {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {f : ι → E → F} {x : E} (hf : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) x) :
    Δ (fun y ↦ ∑ k ∈ s, c k • f k y) x = ∑ k ∈ s, c k • Δ (f k) x := by
  rw [laplacian_fun_sum s (f := fun k y ↦ c k • f k y) fun k hk ↦ contDiffAt_const.smul (hf k hk)]
  exact Finset.sum_congr rfl fun k hk ↦ laplacian_fun_const_smul (c k) (hf k hk)

end GradientAndLaplacian

section DivergenceLinearity

variable {d : ℕ}

private lemma differentiableAt_proj_comp
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ F y j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hF

/-- Coordinate divergence of a pointwise sum of two differentiable vector fields at `x`. -/
theorem fderivDivergence_fun_add
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y + G y) x = fderivDivergence F x + fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (fun y ↦ F y j + G y j) x (EuclideanSpace.single j 1) = _
  rw [fderiv_fun_add (differentiableAt_proj_comp hF j) (differentiableAt_proj_comp hG j),
    add_apply]

/-- Coordinate divergence of a pointwise difference of two differentiable vector fields at `x`. -/
theorem fderivDivergence_fun_sub
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y - G y) x = fderivDivergence F x - fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (fun y ↦ F y j - G y j) x (EuclideanSpace.single j 1) = _
  rw [fderiv_fun_sub (differentiableAt_proj_comp hF j) (differentiableAt_proj_comp hG j),
    sub_apply]

/-- Coordinate divergence of a scalar multiple `y ↦ c • F y` of a differentiable vector field at
`x`. -/
theorem fderivDivergence_fun_const_smul (c : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ c • F y) x = c * fderivDivergence F x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (fun y ↦ c * F y j) x (EuclideanSpace.single j 1) = _
  rw [fderiv_const_mul (differentiableAt_proj_comp hF j) c, smul_apply, smul_eq_mul]

/-- Coordinate divergence of a finite pointwise sum of differentiable vector fields at `x`. -/
theorem fderivDivergence_fun_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    fderivDivergence (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, fderivDivergence (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fderivDivergence_apply]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [fderivDivergence_fun_add (hF a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

/-- Coordinate divergence of a finite linear combination `y ↦ ∑ k ∈ s, c k • F k y` of
differentiable vector fields at `x`. -/
theorem fderivDivergence_fun_linearComb {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {F : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    fderivDivergence (fun y ↦ ∑ k ∈ s, c k • F k y) x =
      ∑ k ∈ s, c k * fderivDivergence (F k) x := by
  rw [fderivDivergence_fun_sum s (F := fun k y ↦ c k • F k y)
    fun k hk ↦ (hF k hk).const_smul (c k)]
  exact Finset.sum_congr rfl fun k hk ↦ fderivDivergence_fun_const_smul (c k) (hF k hk)

end DivergenceLinearity

end OperatorLinearity

/-! ### Section 2: Gauss--Green Cutoffs and PDE Integration-by-Parts Identities -/

section GaussGreenIBP

variable {d : ℕ}

private lemma continuousOn_fderivDivergence
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (fderivDivergence F) U := by
  rw [fderivDivergence_def]
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : ContDiffOn ℝ 1 (fun y ↦ F y j) U := pj.contDiff.contDiffOn.comp hF (mapsTo_univ _ _)
  have hd : ContinuousOn (fderiv ℝ (fun y ↦ F y j)) U :=
    (hFj.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  exact hd.clm_apply continuousOn_const

private lemma continuousOn_gradient_of_contDiffOn
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (∇ f) U := by
  rw [show (∇ f) = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ f x) from by ext x; rfl]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
    ((hf.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm)

private lemma contDiffOn_gradient_of_contDiffOn_two
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (∇ f) U :=
  fun _ hx ↦ ((hf.contDiffAt (hU.mem_nhds hx)).gradient_right (m := 1) le_rfl).contDiffWithinAt

private lemma integrableOn_of_continuousOn_closure_subset
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hcl : closure Ω ⊆ U) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g U) :
    IntegrableOn g Ω volume :=
  ((hg.mono hcl).integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure

private lemma fderivDivergence_smul_apply
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hV : DifferentiableAt ℝ V x) :
    fderivDivergence (fun y ↦ f y • V y) x = f x * fderivDivergence V x + ⟪∇ f x, V x⟫_ℝ := by
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ f y * V y j) x (EuclideanSpace.single j 1) =
        f x * fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1) +
          fderiv ℝ f x (EuclideanSpace.single j 1) * V x j := fun j ↦ by
    have hVj : DifferentiableAt ℝ (fun y ↦ V y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hV
    rw [(hf.hasFDerivAt.fun_mul hVj.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hgrad_inner :
      ∑ j : Fin d, fderiv ℝ f x (EuclideanSpace.single j 1) * V x j = ⟪∇ f x, V x⟫_ℝ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    conv_rhs =>
      rw [show V x = ∑ j : Fin d, V x j • EuclideanSpace.single j (1 : ℝ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, hgrad_inner]

private lemma fderivDivergence_gradient_eq_laplacian_at
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    fderivDivergence (∇ u) x = Δ u x := by
  have hdu' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdu',
    fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : EuclideanSpace.basisFun (Fin d) ℝ j = EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hfun : (fun y ↦ ∇ u y j) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) := by
    ext y
    have hproj : ⟪∇ u y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ∇ u y j := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [← hproj, gradient, InnerProductSpace.toDual_symm_apply]
  rw [hb, hfun]

private lemma inner_gradient_norm_sq_eq
    {w v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) :
    ⟪∇ (fun y ↦ ‖v y‖ ^ 2) x, w x⟫_ℝ =
      2 * ⟪TauCeti.PDE.directionalConvection w v x, v x⟫_ℝ := by
  rw [inner_gradient_left, hv.hasFDerivAt.norm_sq.fderiv, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, TauCeti.PDE.directionalConvection_apply, real_inner_comm (v x)]

/-- If `F` is `C¹` on an open neighborhood `U ⊇ closure Ω` of a bounded set `Ω`, then
`fderivDivergence F` is integrable on `Ω`. -/
theorem integrableOn_fderivDivergence_of_contDiffOn
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hcl : closure Ω ⊆ U) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiffOn ℝ 1 F U) :
    IntegrableOn (fderivDivergence F) Ω volume :=
  integrableOn_of_continuousOn_closure_subset hΩ_bdd hcl (continuousOn_fderivDivergence hU hF)

/-- **Classical Gauss--Green divergence theorem for `ContDiffOn ℝ 1` vector fields**:
if `Ω ⊆ ℝ^d` is a bounded open Gauss--Green domain with bundle `D`, `U ⊇ closure Ω` is open, and
`F` is `C¹` on `U`, then `∫ x in Ω, fderivDivergence F x = ∫ y in frontier Ω, ⟪F y, ν y⟫ ∂σ`. -/
theorem integral_fderivDivergence_eq_boundary_of_contDiffOn
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiffOn ℝ 1 F U) :
    ∫ x in Ω, fderivDivergence F x =
      ∫ y in frontier Ω, ⟪F y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  obtain ⟨η, hη_smooth, -, hη_one, -, hη_supp⟩ :=
    hΩ_bdd.isCompact_closure.exists_contDiff_cutoff hU hcl
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ η x • F x
  have hG_cd : ContDiff ℝ 1 G :=
    hF.contDiff_smul_of_tsupport_subset hU (hη_smooth.of_le (by simp)).contDiffOn hη_supp
  have hGG := ((isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 G hG_cd).2.2
  have hG_eq : ∀ x ∈ closure Ω, G =ᶠ[𝓝 x] F := fun x hx ↦ by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hη_one hx)] with y (hy : η y = 1)
    simp [G, hy]
  have hlhs : ∫ x in Ω, fderivDivergence F x = ∫ x in Ω, fderivDivergence G x := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    have hev : G =ᶠ[𝓝 x] F := hG_eq x (subset_closure hx)
    simp only [fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hevj : (fun y ↦ G y j) =ᶠ[𝓝 x] fun y ↦ F y j := hev.mono fun _ hy ↦ congrArg (· j) hy
    rw [hevj.fderiv_eq]
  have hrhs :
      (∫ y in frontier Ω, ⟪G y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure) =
        ∫ y in frontier Ω, ⟪F y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
    rw [(hG_eq y (frontier_subset_closure hy)).self_of_nhds]
  rw [hlhs, hGG, hrhs]

/-- **Product-rule Gauss--Green identity for `ContDiffOn ℝ 1` fields**:
`∫ x in Ω, (f x * fderivDivergence V x + ⟪∇ f x, V x⟫_ℝ) =
  ∫ y in frontier Ω, f y * ⟪V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure`. -/
theorem integral_mul_fderivDivergence_add_inner_grad_of_contDiffOn
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : ContDiffOn ℝ 1 V U) :
    ∫ x in Ω, (f x * fderivDivergence V x + ⟪∇ f x, V x⟫_ℝ) =
      ∫ y in frontier Ω, f y * ⟪V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  have hGG := integral_fderivDivergence_eq_boundary_of_contDiffOn
    hΩ_open hΩ_bdd hU hcl hD (F := fun y ↦ f y • V y) (hf.smul hV)
  have hlhs : ∫ x in Ω, fderivDivergence (fun y ↦ f y • V y) x =
      ∫ x in Ω, (f x * fderivDivergence V x + ⟪∇ f x, V x⟫_ℝ) := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    have hxU : x ∈ U := hcl (subset_closure hx)
    exact fderivDivergence_smul_apply
      ((hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      ((hV.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
  have hrhs :
      (∫ y in frontier Ω, ⟪f y • V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure) =
        ∫ y in frontier Ω, f y * ⟪V y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ real_inner_smul_left _ _ _
  rw [← hlhs, hGG, hrhs]

/-- **CHNS IBP Identity 1 (advection of phase field)**: when `v = 0` on `frontier Ω`,
`∫ x in Ω, fderivDivergence (fun y ↦ ψ y • v y) x * χ x = -∫ x in Ω, ψ x * ⟪v x, ∇ χ x⟫_ℝ`. -/
theorem integral_fderivDivergence_smul_mul_eq_neg_inner_grad
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {ψ χ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ 1 ψ U) (hχ : ContDiffOn ℝ 1 χ U)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiffOn ℝ 1 v U)
    (hv_bdy : ∀ y ∈ frontier Ω, v y = 0) :
    ∫ x in Ω, fderivDivergence (fun y ↦ ψ y • v y) x * χ x =
      -∫ x in Ω, ψ x * ⟪v x, ∇ χ x⟫_ℝ := by
  have hibp := integral_mul_fderivDivergence_add_inner_grad_of_contDiffOn
    hΩ_open hΩ_bdd hU hcl hD hχ (V := fun y ↦ ψ y • v y) (hψ.smul hv)
  have hbdy0 : ∫ y in frontier Ω, χ y * ⟪ψ y • v y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hv_bdy y hy]
  have hint1 : IntegrableOn (fun x ↦ χ x * fderivDivergence (fun y ↦ ψ y • v y) x) Ω volume :=
    integrableOn_of_continuousOn_closure_subset hΩ_bdd hcl
      (hχ.continuousOn.mul (continuousOn_fderivDivergence hU (hψ.smul hv)))
  have hint2 : IntegrableOn (fun x ↦ ⟪∇ χ x, ψ x • v x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_closure_subset hΩ_bdd hcl
      ((continuousOn_gradient_of_contDiffOn hU hχ).inner (hψ.continuousOn.smul hv.continuousOn))
  rw [hbdy0, integral_add hint1 hint2] at hibp
  have hlhs : (∫ x in Ω, χ x * fderivDivergence (fun y ↦ ψ y • v y) x) =
      ∫ x in Ω, fderivDivergence (fun y ↦ ψ y • v y) x * χ x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ mul_comm _ _
  have hrhs : (∫ x in Ω, ⟪∇ χ x, ψ x • v x⟫_ℝ) = ∫ x in Ω, ψ x * ⟪v x, ∇ χ x⟫_ℝ :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by
      rw [inner_smul_right, real_inner_comm]
  linarith

/-- **CHNS IBP Identity 2 (Neumann Laplacian)**: when `⟪∇ χ y, D.outwardNormal y⟫_ℝ = 0` on
`frontier Ω`, `∫ x in Ω, ψ x * Δ χ x = -∫ x in Ω, ⟪∇ ψ x, ∇ χ x⟫_ℝ`. -/
theorem integral_mul_laplacian_eq_neg_inner_grad
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {ψ χ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ 1 ψ U) (hχ : ContDiffOn ℝ 2 χ U)
    (hχ_bdy : ∀ y ∈ frontier Ω, ⟪∇ χ y, D.outwardNormal y⟫_ℝ = 0) :
    ∫ x in Ω, ψ x * Δ χ x = -∫ x in Ω, ⟪∇ ψ x, ∇ χ x⟫_ℝ := by
  have hgradχ_cd : ContDiffOn ℝ 1 (∇ χ) U := contDiffOn_gradient_of_contDiffOn_two hU hχ
  have hibp := integral_mul_fderivDivergence_add_inner_grad_of_contDiffOn
    hΩ_open hΩ_bdd hU hcl hD hψ hgradχ_cd
  have hbdy0 : ∫ y in frontier Ω, ψ y * ⟪∇ χ y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hχ_bdy y hy, mul_zero]
  have hint1 : IntegrableOn (fun x ↦ ψ x * fderivDivergence (∇ χ) x) Ω volume :=
    integrableOn_of_continuousOn_closure_subset hΩ_bdd hcl
      (hψ.continuousOn.mul (continuousOn_fderivDivergence hU hgradχ_cd))
  have hint2 : IntegrableOn (fun x ↦ ⟪∇ ψ x, ∇ χ x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_closure_subset hΩ_bdd hcl
      ((continuousOn_gradient_of_contDiffOn hU hψ).inner hgradχ_cd.continuousOn)
  rw [hbdy0, integral_add hint1 hint2] at hibp
  have hlhs : (∫ x in Ω, ψ x * fderivDivergence (∇ χ) x) = ∫ x in Ω, ψ x * Δ χ x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by
      rw [fderivDivergence_gradient_eq_laplacian_at
        (hχ.contDiffAt (hU.mem_nhds (hcl (subset_closure hx))))]
  linarith

/-- **CHNS IBP Identity 3 (pressure orthogonality)**: if `fderivDivergence v = 0` on `Ω` and
`v = 0` on `frontier Ω`, then `∫ x in Ω, ⟪∇ p x, v x⟫_ℝ = 0`. -/
theorem integral_inner_grad_eq_zero_of_divFree_dirichlet
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiffOn ℝ 1 p U)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiffOn ℝ 1 v U)
    (hv_div : ∀ x ∈ Ω, fderivDivergence v x = 0) (hv_bdy : ∀ y ∈ frontier Ω, v y = 0) :
    ∫ x in Ω, ⟪∇ p x, v x⟫_ℝ = 0 := by
  have hibp := integral_mul_fderivDivergence_add_inner_grad_of_contDiffOn
    hΩ_open hΩ_bdd hU hcl hD hp hv
  have hbdy0 : ∫ y in frontier Ω, p y * ⟪v y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hv_bdy y hy]
  have hlhs : ∫ x in Ω, (p x * fderivDivergence v x + ⟪∇ p x, v x⟫_ℝ) =
      ∫ x in Ω, ⟪∇ p x, v x⟫_ℝ :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hv_div x hx, mul_zero, zero_add]
  rw [← hlhs, hibp, hbdy0]

/-- **CHNS IBP Identity 4 (convective skew-symmetry)**: if `fderivDivergence w = 0` on `Ω` and
`v = 0` on `frontier Ω`, then `∫ x in Ω, ⟪TauCeti.PDE.directionalConvection w v x, v x⟫_ℝ = 0`. -/
theorem integral_inner_directionalConvection_self_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {w v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hw : ContDiffOn ℝ 1 w U) (hv : ContDiffOn ℝ 1 v U)
    (hw_div : ∀ x ∈ Ω, fderivDivergence w x = 0) (hv_bdy : ∀ y ∈ frontier Ω, v y = 0) :
    ∫ x in Ω, ⟪TauCeti.PDE.directionalConvection w v x, v x⟫_ℝ = 0 := by
  have hnorm_cd : ContDiffOn ℝ 1 (fun y ↦ ‖v y‖ ^ 2) U := by
    have heq : (fun y ↦ ‖v y‖ ^ 2) = fun y ↦ ⟪v y, v y⟫_ℝ := by
      ext y; exact (real_inner_self_eq_norm_sq (v y)).symm
    rw [heq]
    exact hv.inner ℝ hv
  have hibp := integral_mul_fderivDivergence_add_inner_grad_of_contDiffOn
    hΩ_open hΩ_bdd hU hcl hD hnorm_cd hw
  have hbdy0 :
      ∫ y in frontier Ω, ‖v y‖ ^ 2 * ⟪w y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hv_bdy y hy]
  have hlhs :
      ∫ x in Ω, (‖v x‖ ^ 2 * fderivDivergence w x + ⟪∇ (fun y ↦ ‖v y‖ ^ 2) x, w x⟫_ℝ) =
        ∫ x in Ω, 2 * ⟪TauCeti.PDE.directionalConvection w v x, v x⟫_ℝ := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    have hvd : DifferentiableAt ℝ v x :=
      (hv.contDiffAt (hU.mem_nhds (hcl (subset_closure hx)))).differentiableAt one_ne_zero
    rw [hw_div x hx, mul_zero, zero_add, inner_gradient_norm_sq_eq hvd]
  rw [hlhs, integral_const_mul, hbdy0] at hibp
  linarith

private lemma integral_mul_laplacian_self_eq_neg_grad_sq
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hu_bdy : ∀ y ∈ frontier Ω, u y = 0) :
    ∫ x in Ω, u x * Δ u x = -∫ x in Ω, ‖∇ u x‖ ^ 2 := by
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) U := contDiffOn_gradient_of_contDiffOn_two hU hu
  have hibp := integral_mul_fderivDivergence_add_inner_grad_of_contDiffOn
    hΩ_open hΩ_bdd hU hcl hD (hu.of_le (by norm_num)) hgrad_cd
  have hbdy0 : ∫ y in frontier Ω, u y * ⟪∇ u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hu_bdy y hy, zero_mul]
  have hint1 : IntegrableOn (fun x ↦ u x * fderivDivergence (∇ u) x) Ω volume :=
    integrableOn_of_continuousOn_closure_subset hΩ_bdd hcl
      (hu.continuousOn.mul (continuousOn_fderivDivergence hU hgrad_cd))
  have hint2 : IntegrableOn (fun x ↦ ⟪∇ u x, ∇ u x⟫_ℝ) Ω volume :=
    integrableOn_of_continuousOn_closure_subset hΩ_bdd hcl
      (hgrad_cd.continuousOn.inner hgrad_cd.continuousOn)
  rw [hbdy0, integral_add hint1 hint2] at hibp
  have hlhs : (∫ x in Ω, u x * fderivDivergence (∇ u) x) = ∫ x in Ω, u x * Δ u x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by
      rw [fderivDivergence_gradient_eq_laplacian_at
        (hu.contDiffAt (hU.mem_nhds (hcl (subset_closure hx))))]
  have hrhs : (∫ x in Ω, ⟪∇ u x, ∇ u x⟫_ℝ) = ∫ x in Ω, ‖∇ u x‖ ^ 2 :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ real_inner_self_eq_norm_sq _
  linarith

/-- **CHNS IBP Identity 5 (viscous Laplacian Dirichlet energy)**: for `ContDiffOn ℝ 2 v U` with
`v = 0` on `frontier Ω`,
`∫ x in Ω, ⟪Δ v x, v x⟫_ℝ = - ∑ i : Fin d, ∫ x in Ω, ‖∇ (fun y ↦ v y i) x‖ ^ 2`. -/
theorem integral_inner_vecLaplacian_self_eq_neg_sum_grad
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiffOn ℝ 2 v U)
    (hv_bdy : ∀ y ∈ frontier Ω, v y = 0) :
    ∫ x in Ω, ⟪Δ v x, v x⟫_ℝ = -∑ i : Fin d, ∫ x in Ω, ‖∇ (fun y ↦ v y i) x‖ ^ 2 := by
  have hcomp : ∀ i : Fin d,
      ∫ x in Ω, v x i * Δ (fun y ↦ v y i) x = -∫ x in Ω, ‖∇ (fun y ↦ v y i) x‖ ^ 2 := fun i ↦
    integral_mul_laplacian_self_eq_neg_grad_sq hΩ_open hΩ_bdd hU hcl hD
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hv (mapsTo_univ _ _))
      fun y hy ↦ by simp [hv_bdy y hy]
  have hint_comp : ∀ i : Fin d, IntegrableOn (fun x ↦ v x i * Δ (fun y ↦ v y i) x) Ω volume := by
    intro i
    have hvi : ContDiffOn ℝ 2 (fun y ↦ v y i) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hv (mapsTo_univ _ _)
    exact integrableOn_of_continuousOn_closure_subset hΩ_bdd hcl
      (hvi.continuousOn.mul (hvi.continuousOn_laplacian hU))
  have hinner_eq : ∫ x in Ω, ⟪Δ v x, v x⟫_ℝ =
      ∫ x in Ω, ∑ i : Fin d, v x i * Δ (fun y ↦ v y i) x := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hproj := ((hv.contDiffAt (hU.mem_nhds (hcl (subset_closure hx)))).laplacian_CLM_comp_left
      (l := EuclideanSpace.proj (𝕜 := ℝ) i)).symm
    rw [RCLike.inner_apply, conj_trivial]
    exact congrArg (v x i * ·) hproj
  rw [hinner_eq, integral_finsetSum _ fun i _ ↦ hint_comp i]
  simp_rw [hcomp, Finset.sum_neg_distrib]

/-- Squared `L²(Ω)` gradient norm of a vector field `v : ℝ^d → ℝ^d`, defined as
`∑ i : Fin d, ∫ x in Ω, ‖∇ (fun y ↦ v y i) x‖ ^ 2`. -/
def vecGradL2NormSq (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∫ x in Ω, ‖∇ (fun y ↦ v y i) x‖ ^ 2

/-- Definitional unfolding of `vecGradL2NormSq`. -/
theorem vecGradL2NormSq_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    vecGradL2NormSq Ω v = ∑ i : Fin d, ∫ x in Ω, ‖∇ (fun y ↦ v y i) x‖ ^ 2 := by rfl

/-- Nonnegativity of `vecGradL2NormSq Ω v`. -/
theorem vecGradL2NormSq_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ vecGradL2NormSq Ω v :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- The zero vector field has `vecGradL2NormSq Ω 0 = 0`. -/
@[simp, grind =]
theorem vecGradL2NormSq_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    vecGradL2NormSq Ω 0 = 0 := by
  simp [vecGradL2NormSq_def, gradient]

/-- Viscous Laplacian identity expressed with `vecGradL2NormSq`: for `ContDiffOn ℝ 2 v U` with
`v = 0` on `frontier Ω`, `∫ x in Ω, ⟪Δ v x, v x⟫_ℝ = -vecGradL2NormSq Ω v`. -/
theorem integral_inner_vecLaplacian_self_eq_neg_vecGradL2NormSq
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hcl : closure Ω ⊆ U)
    (hD : IsGaussGreenBoundaryDomain Ω D)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiffOn ℝ 2 v U)
    (hv_bdy : ∀ y ∈ frontier Ω, v y = 0) :
    ∫ x in Ω, ⟪Δ v x, v x⟫_ℝ = -vecGradL2NormSq Ω v :=
  integral_inner_vecLaplacian_self_eq_neg_sum_grad hΩ_open hΩ_bdd hU hcl hD hv hv_bdy

end GaussGreenIBP

/-! ### Section 3: Sobolev `L⁴` Embeddings and Hölder Integrability (`1 ≤ d ≤ 3`) -/

section SobolevL4AndHolder

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma holderTriple_4_4_2 : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

private lemma holderTriple_2_2_1 : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by rw [inv_one, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

private lemma exists_eLpNorm_four_w1p_enorm_le
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ≥0, ∀ φ : W1p volume Ω 2,
      eLpNorm (W1p.value φ) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        C * ‖φ‖ₑ := by
  have hd : 0 < d := by omega
  let e := TauCeti.PDE.euclideanSplitEquiv hd
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω' : Set _) := by
    ext x
    change x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ↔ e x ∈ e '' (Ω : Set _)
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ e.injective hzx ▸ hz⟩
  have hΩ'Ω : (Ω' : Set _) = e.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set _) := by
    ext y
    change y ∈ e '' (Ω : Set (EuclideanSpace ℝ (Fin d))) ↔ e.symm y ∈ (Ω : Set _)
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, e.symm_apply_apply],
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hmp : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (volume.restrict (Ω' : Set _)) := by
    have h := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    rwa [← hΩΩ'] at h
  have hdim : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) = d := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  obtain ⟨L, hL_lip, hL_bdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hbound' : ∃ C : ℝ≥0, ∀ u : W1p volume Ω' 2,
      eLpNorm (W1p.value u) 4 (volume.restrict (Ω' : Set _)) ≤ C * ‖u‖ₑ := by
    by_cases hd2 : d ≤ 2
    · have hps : (2 : ℝ≥0∞)⁻¹ <
          (4 : ℝ≥0∞)⁻¹ + (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0∞)⁻¹ := by
        rw [hdim]
        have hle : (2 : ℝ≥0∞)⁻¹ ≤ (d : ℝ≥0∞)⁻¹ := by
          refine ENNReal.inv_le_inv.mpr ?_
          exact_mod_cast hd2
        have hninv_top : (d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
          ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hd.ne')
        have hpos : (0 : ℝ≥0∞) < (4 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
        exact hle.trans_lt
          (by simpa only [zero_add] using ENNReal.add_lt_add_right hninv_top hpos)
      exact W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
        (p := 2) (s := 4) (by norm_num) hps hL_lip hL_bdd
    · have hd_eq : d = 3 := by omega
      have hexp : (6 : ℝ≥0∞)⁻¹ +
          (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0∞)⁻¹ =
          (2 : ℝ≥0∞)⁻¹ := by
        rw [hdim, hd_eq]; norm_cast
        rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          show (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ =
            ((2 : ℝ≥0∞)⁻¹ + 1) * (3 : ℝ≥0∞)⁻¹ by rw [add_mul, one_mul],
          show (2 : ℝ≥0∞)⁻¹ + 1 = 3 * (2 : ℝ≥0∞)⁻¹ by
            rw [← ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]; ring,
          mul_comm (3 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          mul_one]
      exact W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith (p := 2) (pstar := 6)
        (by norm_num) hexp hL_lip hL_bdd (by norm_num)
  obtain ⟨C, hC⟩ := hbound'
  refine ⟨C, fun φ ↦ ?_⟩
  let u : W1p volume Ω' 2 := W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hΩ'Ω φ
  have hu_ae : (fun x ↦ W1p.value u (e x)) =ᵐ[volume.restrict (Ω : Set _)] W1p.value φ := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hΩ'Ω φ)] with x hx
    simpa [e] using hx
  have heq : eLpNorm (W1p.value φ) 4 (volume.restrict (Ω : Set _)) =
      eLpNorm (W1p.value u) 4 (volume.restrict (Ω' : Set _)) := by
    rw [← eLpNorm_congr_ae hu_ae]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp
  rw [heq]
  refine (hC u).trans ?_
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    (W1p.norm_compAffineIsometryEquivL_le e.symm.toAffineIsometryEquiv hΩ'Ω φ)

/-- **Quantitative Sobolev `W^{1,2}(Ω) ↪ L⁴(Ω)` bound (`1 ≤ d ≤ 3`)**: on any bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`), there exists `C > 0` such that
`(eLpNorm (W1p.value φ) 4 (volume.restrict Ω)).toReal ≤ C * ‖φ‖` for all `φ : W1p volume Ω 2`. -/
theorem exists_eLpNorm_four_w1p_le_of_isBoundedLipschitzDomain
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ φ : W1p volume Ω 2,
      (eLpNorm (W1p.value φ) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C * ‖φ‖ := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_four_w1p_enorm_le hd1 hd3 hΩ
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun φ ↦ ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) (hC₀ φ)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at hreal
  exact hreal.trans (by nlinarith [norm_nonneg φ])

/-- **Sobolev `W^{1,2}(Ω) ↪ L⁴(Ω)` membership (`1 ≤ d ≤ 3`)**: on any bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`), every `φ : W1p volume Ω 2` satisfies
`MemLp (W1p.value φ) 4 (volume.restrict Ω)`. -/
theorem memLp_four_w1p_of_isBoundedLipschitzDomain
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (φ : W1p volume Ω 2) :
    MemLp (W1p.value φ) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_w1p_enorm_le hd1 hd3 hΩ
  exact (hC φ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)

/-- **Vector `H¹₀(Ω; ℝ^d) ↪ L⁴(Ω; ℝ^d)` membership (`1 ≤ d ≤ 3`)**: on any bounded open domain
`Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`), every `u : SobolevH10Vec Ω` satisfies
`MemLp (velocityValFun u) 4 (volume.restrict Ω)`. -/
theorem memLp_four_velocityValFun
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.PDE.SobolevH10Vec Ω) :
    MemLp (TauCeti.PDE.velocityValFun u) 4
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  MemLp.of_le_of_le (TauCeti.PDE.memLp_two_velocityValFun u)
    (TauCeti.PDE.memLp_six_velocityValFun hd1 hd3 hb u) (by norm_num) (by norm_num) (by norm_num)

/-- **`(4, 4, 2)` Hölder integrability of scalar-velocity-gradient couplings**: on a bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`),
`x ↦ W1p.value φ x * ⟪velocityValFun u x, W1p.gradient ψ x⟫_ℝ` is integrable on `Ω`. -/
theorem integrable_w1p_mul_velocity_inner_grad
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ ψ : W1p volume Ω 2) (u : TauCeti.PDE.SobolevH10Vec Ω) :
    Integrable (fun x ↦ W1p.value φ x * ⟪TauCeti.PDE.velocityValFun u x, W1p.gradient ψ x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have := holderTriple_4_4_2; have := holderTriple_2_2_1
  have hφ : MemLp (W1p.value φ) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_four_w1p_of_isBoundedLipschitzDomain hd1 hd3 hΩ φ
  have hu : MemLp (TauCeti.PDE.velocityValFun u) 4
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_four_velocityValFun hd1 hd3 (isBoundedLipschitzDomain_iff.mp hΩ).1 u
  have hψ : MemLp (W1p.gradient ψ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp (W1p.gradient ψ)
  have hφu : MemLp (fun x ↦ ‖W1p.value φ x‖ * ‖TauCeti.PDE.velocityValFun u x‖) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hφ.norm.mul hu.norm
  have hbound : Integrable
      (fun x ↦ ‖W1p.value φ x‖ * ‖TauCeti.PDE.velocityValFun u x‖ * ‖W1p.gradient ψ x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_one_iff_integrable.mp (hφu.mul hψ.norm)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ W1p.value φ x * ⟪TauCeti.PDE.velocityValFun u x, W1p.gradient ψ x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.aestronglyMeasurable (W1p.value φ)).mul
      ((TauCeti.PDE.aestronglyMeasurable_velocityValFun u).inner
        (Lp.aestronglyMeasurable (W1p.gradient ψ)))
  refine Integrable.mono' hbound hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  calc ‖W1p.value φ x‖ * |⟪TauCeti.PDE.velocityValFun u x, W1p.gradient ψ x⟫_ℝ|
      ≤ ‖W1p.value φ x‖ * (‖TauCeti.PDE.velocityValFun u x‖ * ‖W1p.gradient ψ x‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖W1p.value φ x‖ * ‖TauCeti.PDE.velocityValFun u x‖ * ‖W1p.gradient ψ x‖ :=
        (mul_assoc _ _ _).symm

/-- **`(4, 2, 4)` Hölder integrability of scalar triple products**: on a bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`), `x ↦ W1p.value φ x * (q x) * W1p.value ψ x` is integrable on `Ω` for
`φ ψ : W1p volume Ω 2` and `q : Lp ℝ 2 (volume.restrict Ω)`. -/
theorem integrable_w1p_mul_lp_mul_w1p
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ ψ : W1p volume Ω 2) (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ W1p.value φ x * (q : EuclideanSpace ℝ (Fin d) → ℝ) x * W1p.value ψ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have := holderTriple_4_4_2; have := holderTriple_2_2_1
  have hφ : MemLp (W1p.value φ) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_four_w1p_of_isBoundedLipschitzDomain hd1 hd3 hΩ φ
  have hψ : MemLp (W1p.value ψ) 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_four_w1p_of_isBoundedLipschitzDomain hd1 hd3 hΩ ψ
  have hφψ : MemLp (fun x ↦ W1p.value φ x * W1p.value ψ x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hφ.mul hψ
  exact (memLp_one_iff_integrable.mp (hφψ.mul (Lp.memLp q))).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)

/-- **`(4, 2, 4)` Hölder integrability of capillary forcing couplings**: on a bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`), `x ↦ ⟪W1p.value φ x • W1p.gradient μ x, velocityValFun v x⟫_ℝ`
is integrable on `Ω`. -/
theorem integrable_w1p_smul_grad_inner_velocity
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ μ : W1p volume Ω 2) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    Integrable (fun x ↦ ⟪W1p.value φ x • W1p.gradient μ x, TauCeti.PDE.velocityValFun v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine (integrable_w1p_mul_velocity_inner_grad hd1 hd3 hΩ φ μ v).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_left, real_inner_comm]

/-- Integral cancellation identity for the capillary coupling against the advection pairing:
`∫ x in Ω, ⟪W1p.value φ x • W1p.gradient μ x, velocityValFun v x⟫_ℝ =
  ∫ x in Ω, W1p.value φ x * ⟪velocityValFun v x, W1p.gradient μ x⟫_ℝ`. -/
theorem integral_w1p_smul_grad_inner_velocity
    (φ μ : W1p volume Ω 2) (v : TauCeti.PDE.SobolevH10Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.value φ x • W1p.gradient μ x, TauCeti.PDE.velocityValFun v x⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value φ x * ⟪TauCeti.PDE.velocityValFun v x, W1p.gradient μ x⟫_ℝ :=
  integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_smul_left, real_inner_comm])

end SobolevL4AndHolder

/-! ### Section 4: MMS Analytical Fields on `[0, 1]²` -/

section MMSFields

/-- Exact manufactured velocity field `u_ex(x, y, t)` on `ℝ²`:
`(π sin²(π x₀) sin(2π x₁) cos(t), -π sin(2π x₀) sin²(π x₁) cos(t))`. -/
def mmsVel (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then Real.pi * Real.sin (Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) * Real.cos t
    else -Real.pi * Real.sin (2 * Real.pi * x 0) * Real.sin (Real.pi * x 1) ^ 2 * Real.cos t

/-- Definitional unfolding of `mmsVel`. -/
theorem mmsVel_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mmsVel t x = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then
        Real.pi * Real.sin (Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) * Real.cos t
      else
        -Real.pi * Real.sin (2 * Real.pi * x 0) * Real.sin (Real.pi * x 1) ^ 2 * Real.cos t := by
  rfl

@[simp, grind =]
theorem mmsVel_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mmsVel t x 0 =
      Real.pi * Real.sin (Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) * Real.cos t := by rfl

@[simp, grind =]
theorem mmsVel_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mmsVel t x 1 =
      -Real.pi * Real.sin (2 * Real.pi * x 0) * Real.sin (Real.pi * x 1) ^ 2 * Real.cos t := by rfl

/-- Exact manufactured pressure field `p_ex(x, y, t) = cos(π x₀) cos(π x₁) cos(t)` on `ℝ²`. -/
def mmsPressure (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos t

/-- Definitional unfolding of `mmsPressure`. -/
theorem mmsPressure_def (t : ℝ) :
    mmsPressure t = fun x ↦ Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos t := by
  rfl

@[simp, grind =]
theorem mmsPressure_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mmsPressure t x = Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos t := by
  rfl

/-- Exact manufactured phase field `φ_ex(x, y, t) = (1 / 10) cos(t) cos(π x₀) cos(π x₁)` on `ℝ²`. -/
def mmsPhi (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 10 : ℝ) * Real.cos t * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1)

/-- Definitional unfolding of `mmsPhi`. -/
theorem mmsPhi_def (t : ℝ) :
    mmsPhi t = fun x ↦
      (1 / 10 : ℝ) * Real.cos t * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by rfl

@[simp, grind =]
theorem mmsPhi_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mmsPhi t x =
      (1 / 10 : ℝ) * Real.cos t * Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by rfl

private lemma mmsVel_eq_linComb (t : ℝ) :
    mmsVel t = fun x ↦
      (Real.pi * Real.sin (Real.pi * x 0) ^ 2 * Real.sin (2 * Real.pi * x 1) * Real.cos t) •
        EuclideanSpace.single 0 1 +
      (-Real.pi * Real.sin (2 * Real.pi * x 0) * Real.sin (Real.pi * x 1) ^ 2 * Real.cos t) •
        EuclideanSpace.single 1 1 := by
  ext x i; fin_cases i <;> simp

private lemma contDiff_coord_fin2 (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Smoothness (`C^∞`) of the manufactured velocity field `mmsVel t` on `ℝ²`. -/
theorem contDiff_mmsVel (t : ℝ) : ContDiff ℝ ∞ (mmsVel t) := by
  rw [mmsVel_eq_linComb]
  have hs0 := Real.contDiff_sin.comp ((contDiff_const (c := Real.pi)).mul (contDiff_coord_fin2 0))
  have hs1 := Real.contDiff_sin.comp ((contDiff_const (c := Real.pi)).mul (contDiff_coord_fin2 1))
  have hs20 :=
    Real.contDiff_sin.comp ((contDiff_const (c := 2 * Real.pi)).mul (contDiff_coord_fin2 0))
  have hs21 :=
    Real.contDiff_sin.comp ((contDiff_const (c := 2 * Real.pi)).mul (contDiff_coord_fin2 1))
  exact (((((contDiff_const.mul (hs0.pow 2)).mul hs21).mul contDiff_const).smul contDiff_const).add
    ((((contDiff_const.mul hs20).mul (hs1.pow 2)).mul contDiff_const).smul contDiff_const))

/-- Smoothness (`C^∞`) of the manufactured pressure field `mmsPressure t` on `ℝ²`. -/
theorem contDiff_mmsPressure (t : ℝ) : ContDiff ℝ ∞ (mmsPressure t) :=
  ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord_fin2 0))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord_fin2 1)))).mul contDiff_const

/-- Smoothness (`C^∞`) of the manufactured phase field `mmsPhi t` on `ℝ²`. -/
theorem contDiff_mmsPhi (t : ℝ) : ContDiff ℝ ∞ (mmsPhi t) :=
  (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord_fin2 0)))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord_fin2 1)))

private lemma fderiv_apply_single_eq_deriv
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x)
    (i : Fin 2) {dval : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single i 1)) dval 0) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = dval := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hf.hasFDerivAt
  exact (by simpa [Function.comp_def] using hfx.comp_hasDerivAt 0 hline :
    HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single i 1)) _ 0).unique hd

private lemma hasDerivAt_sin_pi_add (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * (a + s))) (Real.cos (Real.pi * a) * Real.pi) 0 := by
  have haff : HasDerivAt (fun s : ℝ ↦ Real.pi * (a + s)) Real.pi 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).const_mul Real.pi
  simpa [add_zero] using haff.sin

private lemma hasDerivAt_cos_pi_add (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * (a + s)))
      (-Real.sin (Real.pi * a) * Real.pi) 0 := by
  have haff : HasDerivAt (fun s : ℝ ↦ Real.pi * (a + s)) Real.pi 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).const_mul Real.pi
  simpa [add_zero] using haff.cos

/-- The manufactured velocity field `mmsVel t` has identically zero coordinate divergence
`fderivDivergence (mmsVel t) x = 0` everywhere on `ℝ²`. -/
theorem fderivDivergence_mmsVel_eq_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderivDivergence (mmsVel t) x = 0 := by
  have hdiff : Differentiable ℝ (mmsVel t) := (contDiff_mmsVel t).differentiable (by simp)
  have hd0 := differentiableAt_proj_comp (hdiff x) 0
  have hd1 := differentiableAt_proj_comp (hdiff x) 1
  have h0_line : HasDerivAt (fun s : ℝ ↦ mmsVel t (x + s • EuclideanSpace.single 0 1) 0)
      (Real.pi * (2 * Real.sin (Real.pi * x 0) * (Real.cos (Real.pi * x 0) * Real.pi)) *
        Real.sin (2 * Real.pi * x 1) * Real.cos t) 0 := by
    rw [show (fun s : ℝ ↦ mmsVel t (x + s • EuclideanSpace.single 0 1) 0) =
        fun s : ℝ ↦ Real.pi * Real.sin (Real.pi * (x 0 + s)) ^ 2 *
          Real.sin (2 * Real.pi * x 1) * Real.cos t from by ext s; simp]
    simpa [pow_one, mul_assoc] using
      (((hasDerivAt_sin_pi_add (x 0)).pow 2).const_mul Real.pi).mul_const
        (Real.sin (2 * Real.pi * x 1)) |>.mul_const (Real.cos t)
  have h1_line : HasDerivAt (fun s : ℝ ↦ mmsVel t (x + s • EuclideanSpace.single 1 1) 1)
      (-Real.pi * Real.sin (2 * Real.pi * x 0) *
        (2 * Real.sin (Real.pi * x 1) * (Real.cos (Real.pi * x 1) * Real.pi)) * Real.cos t) 0 := by
    rw [show (fun s : ℝ ↦ mmsVel t (x + s • EuclideanSpace.single 1 1) 1) =
        fun s : ℝ ↦ -Real.pi * Real.sin (2 * Real.pi * x 0) *
          Real.sin (Real.pi * (x 1 + s)) ^ 2 * Real.cos t from by ext s; simp]
    simpa [pow_one, mul_assoc] using
      (((hasDerivAt_sin_pi_add (x 1)).pow 2).const_mul
        (-Real.pi * Real.sin (2 * Real.pi * x 0))).mul_const (Real.cos t)
  rw [fderivDivergence_apply, Fin.sum_univ_two,
    fderiv_apply_single_eq_deriv hd0 0 h0_line, fderiv_apply_single_eq_deriv hd1 1 h1_line,
    show 2 * Real.pi * x 0 = 2 * (Real.pi * x 0) by ring, Real.sin_two_mul,
    show 2 * Real.pi * x 1 = 2 * (Real.pi * x 1) by ring, Real.sin_two_mul]
  ring

/-- The manufactured velocity field `mmsVel t` is pointwise divergence-free everywhere on `ℝ²`. -/
theorem pointwiseDiv_mmsVel_eq_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (mmsVel t) x = 0 := by
  have hdiff : DifferentiableAt ℝ (mmsVel t) x :=
    ((contDiff_mmsVel t).differentiable (by simp)) x
  have hsp : PaperLib.Analysis.PDE.spatialDiv (mmsVel t) x = fderivDivergence (mmsVel t) x := by
    rw [PaperLib.Analysis.PDE.spatialDiv_apply, fderivDivergence_apply]
    exact Finset.sum_congr rfl fun i _ ↦ PaperLib.Analysis.PDE.partialDeriv_apply i _ x
  rw [TauCeti.PDE.pointwiseDiv_apply,
    ← PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hdiff, hsp,
    fderivDivergence_mmsVel_eq_zero]

/-- On the boundary `frontier [0, 1]²`, the manufactured velocity field `mmsVel t` vanishes
identically (homogeneous Dirichlet no-slip boundary condition). -/
theorem mmsVel_eq_zero_on_frontier_unitSquare (t : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ frontier (PaperLib.Analysis.PDE.euclideanBox (0 : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))))) :
    mmsVel t y = 0 := by
  let box := PaperLib.Analysis.PDE.euclideanBox (0 : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
  change y ∈ frontier box at hy
  have hy_mem : y ∈ box := by
    have hcl := hy.1
    rwa [(PaperLib.Analysis.PDE.isClosed_euclideanBox _ _).closure_eq] at hcl
  have hy_not_int : y ∉ interior box := hy.2
  rw [PaperLib.Analysis.PDE.mem_euclideanBox_iff] at hy_mem
  rw [PaperLib.Analysis.PDE.interior_euclideanBox, Set.mem_ofPred_eq, not_forall] at hy_not_int
  obtain ⟨i, hi⟩ := hy_not_int
  have hbd : ∀ j : Fin 2, ¬(0 < y j ∧ y j < 1) → y j = 0 ∨ y j = 1 := fun j hj ↦ by
    have hle := hy_mem j; change (0 : ℝ) ≤ y j ∧ y j ≤ 1 at hle
    by_contra hne; push Not at hne
    exact hj ⟨lt_of_le_of_ne hle.1 (Ne.symm hne.1), lt_of_le_of_ne hle.2 hne.2⟩
  have hface : y 0 = 0 ∨ y 0 = 1 ∨ y 1 = 0 ∨ y 1 = 1 := by
    fin_cases i
    · rcases hbd 0 hi with h0 | h1 <;> [exact Or.inl h0; exact Or.inr (Or.inl h1)]
    · rcases hbd 1 hi with h0 | h1
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr h1))
  ext k
  rcases hface with h0 | h1 | h0 | h1
  · fin_cases k <;> simp [h0]
  · fin_cases k <;> simp [h1, Real.sin_two_pi]
  · fin_cases k <;> simp [h0]
  · fin_cases k <;> simp [h1, Real.sin_two_pi]

private lemma inner_gradient_mmsPhi_single_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪∇ (mmsPhi t) x, EuclideanSpace.single 0 1⟫_ℝ =
      -(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by
  have hdiff : DifferentiableAt ℝ (mmsPhi t) x :=
    ((contDiff_mmsPhi t).differentiable (by simp)) x
  have hline : HasDerivAt (fun s : ℝ ↦ mmsPhi t (x + s • EuclideanSpace.single 0 1))
      (-(1 / 10 : ℝ) * Real.pi * Real.cos t * Real.sin (Real.pi * x 0) *
        Real.cos (Real.pi * x 1)) 0 := by
    rw [show (fun s : ℝ ↦ mmsPhi t (x + s • EuclideanSpace.single 0 1)) =
        fun s : ℝ ↦ (1 / 10 : ℝ) * Real.cos t * Real.cos (Real.pi * (x 0 + s)) *
          Real.cos (Real.pi * x 1) from by ext s; simp]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (((hasDerivAt_cos_pi_add (x 0)).const_mul ((1 / 10 : ℝ) * Real.cos t)).mul_const
        (Real.cos (Real.pi * x 1)))
  rw [inner_gradient_left, fderiv_apply_single_eq_deriv hdiff 0 hline]

private lemma inner_gradient_mmsPhi_single_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪∇ (mmsPhi t) x, EuclideanSpace.single 1 1⟫_ℝ =
      -(1 / 10 : ℝ) * Real.pi * Real.cos t *
        Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
  have hdiff : DifferentiableAt ℝ (mmsPhi t) x :=
    ((contDiff_mmsPhi t).differentiable (by simp)) x
  have hline : HasDerivAt (fun s : ℝ ↦ mmsPhi t (x + s • EuclideanSpace.single 1 1))
      (-(1 / 10 : ℝ) * Real.pi * Real.cos t * Real.cos (Real.pi * x 0) *
        Real.sin (Real.pi * x 1)) 0 := by
    rw [show (fun s : ℝ ↦ mmsPhi t (x + s • EuclideanSpace.single 1 1)) =
        fun s : ℝ ↦ (1 / 10 : ℝ) * Real.cos t * Real.cos (Real.pi * x 0) *
          Real.cos (Real.pi * (x 1 + s)) from by ext s; simp]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_cos_pi_add (x 1)).const_mul
        ((1 / 10 : ℝ) * Real.cos t * Real.cos (Real.pi * x 0)))
  rw [inner_gradient_left, fderiv_apply_single_eq_deriv hdiff 1 hline]

/-- Homogeneous Neumann boundary condition of `mmsPhi t` on the left face `{x | x 0 = 0}` of
`[0, 1]²` with outward normal `-e₀`. -/
theorem inner_gradient_mmsPhi_left_face (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) :
    ⟪∇ (mmsPhi t) x, -(EuclideanSpace.single 0 1)⟫_ℝ = 0 := by
  rw [inner_neg_right, inner_gradient_mmsPhi_single_zero, hx]
  simp

/-- Homogeneous Neumann boundary condition of `mmsPhi t` on the right face `{x | x 0 = 1}` of
`[0, 1]²` with outward normal `e₀`. -/
theorem inner_gradient_mmsPhi_right_face (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 1) :
    ⟪∇ (mmsPhi t) x, EuclideanSpace.single 0 1⟫_ℝ = 0 := by
  rw [inner_gradient_mmsPhi_single_zero, hx]
  simp

/-- Homogeneous Neumann boundary condition of `mmsPhi t` on the bottom face `{x | x 1 = 0}` of
`[0, 1]²` with outward normal `-e₁`. -/
theorem inner_gradient_mmsPhi_bottom_face (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    ⟪∇ (mmsPhi t) x, -(EuclideanSpace.single 1 1)⟫_ℝ = 0 := by
  rw [inner_neg_right, inner_gradient_mmsPhi_single_one, hx]
  simp

/-- Homogeneous Neumann boundary condition of `mmsPhi t` on the top face `{x | x 1 = 1}` of
`[0, 1]²` with outward normal `e₁`. -/
theorem inner_gradient_mmsPhi_top_face (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 1) :
    ⟪∇ (mmsPhi t) x, EuclideanSpace.single 1 1⟫_ℝ = 0 := by
  rw [inner_gradient_mmsPhi_single_one, hx]
  simp

/-- Combined homogeneous Neumann boundary condition for `mmsPhi t` on all four faces of
`[0, 1]²`. -/
theorem mmsPhi_normalDeriv_eq_zero_on_faces (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (x 0 = 0 → ⟪∇ (mmsPhi t) x, -(EuclideanSpace.single 0 1)⟫_ℝ = 0) ∧
    (x 0 = 1 → ⟪∇ (mmsPhi t) x, EuclideanSpace.single 0 1⟫_ℝ = 0) ∧
    (x 1 = 0 → ⟪∇ (mmsPhi t) x, -(EuclideanSpace.single 1 1)⟫_ℝ = 0) ∧
    (x 1 = 1 → ⟪∇ (mmsPhi t) x, EuclideanSpace.single 1 1⟫_ℝ = 0) :=
  ⟨inner_gradient_mmsPhi_left_face t, inner_gradient_mmsPhi_right_face t,
    inner_gradient_mmsPhi_bottom_face t, inner_gradient_mmsPhi_top_face t⟩

end MMSFields

end Papers.arxiv_2608_26046

end
