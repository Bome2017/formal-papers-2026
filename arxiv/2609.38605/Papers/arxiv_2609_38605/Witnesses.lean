module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Bellorin, "Quasi-Einstein metrics
   from Horava gravity", arXiv:2609.38605 (v1), https://arxiv.org/abs/2609.38605. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38605.QuasiEinsteinEquiv
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Concrete Geometric Witnesses and Counterexamples for Hořava–Quasi-Einstein Equivalence

This module constructs four concrete, non-flat and non-degenerate realizations of the equivalence
and sharpness theorems formalized in `QuasiEinsteinEquiv.lean` and `StaticEquations.lean` from
Jorge Bellorín's preprint *"Quasi-Einstein metrics from Hořava gravity"* (`arXiv:2609.38605v1`):

1. **Non-flat 3D finite-`m` quasi-Einstein and static-orthogonal Hořava witness**
   (`witness_quasiEinstein_upperHalfSpaceProd`): on $\mathbb{R} \times \mathbb{H}^2$ (realized via
   `ℝ × TauCeti.UpperHalfSpace ℝ`) with $(\alpha, \beta, \Lambda) = (1/2, 1, -3/2)$, potential
   $f(t, x) = \sqrt{2}\,t$, and lapse $N(t, x) = e^{-\sqrt{2}\,t}$, we have $m = 2$, $\gamma = -2$,
   $k = -1$, `IsQuasiEinstein` and `PotentialLaplaceEq`, a static-orthogonal Hořava solution, and a
   constant-metric zero-shift `IsTimeDependentHoravaSolution` for every supermetric parameter
   $\lambda \in \mathbb{R}$, with non-constant $N$ and non-vanishing Ricci curvature.
2. **Non-trivial 3D steady gradient Ricci soliton boundary witness**
   (`witness_steadySoliton_boundary`): on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) at the
   $\alpha = \beta = 1$, $\Lambda = -1/2$ boundary ($m = \infty$, $\gamma = -1$) with linear
   potential $f(x) = x_0$ and lapse $N(x) = e^{-x_0}$, $(M, g, f)$ is a steady gradient Ricci
   soliton solving `PotentialLaplaceEq (-1)` and yielding a static-orthogonal Hořava solution with
   non-constant lapse.
3. **Counterexample to the unguarded forward claim at $\alpha / \beta > 1$**
   (`counterexample_staticHorava_not_quasiEinstein`): on the non-flat 3D product
   $\mathbb{R} \times S^2$ (`ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`) with
   $(\alpha, \beta, \Lambda) = (3, 2, -1/2)$, all standing and local hypotheses of the paper's
   forward claim hold ($0 < \alpha, \beta$, $\alpha \ne \beta$, $2\beta - \alpha \ne 0$, smooth
   positive non-constant lapse $N(t, x) = e^{-\sqrt{2}\,t}$, and
   `IsStaticOrthogonalHoravaSolution`), yet `horavaDimParam 3 2 = -2 < 0` and
   `¬ IsQuasiEinstein ... (-Real.log ∘ N) m' k'` for every $m', k' \in \mathbb{R}$. This witnesses
   the Case 1 erratum documented in `README.md#formalization-notes` for `quasiEinstein.tex:201-213`.
4. **Sharpness of $\dim M = 3$ in the reduced–static equivalence**
   (`counterexample_fourDim_reduced_not_static`): on the 4-dimensional hyperbolic product
   $\mathbb{R} \times \mathbb{H}^3$ (`ℝ × TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`) with
   $(\alpha, \beta, \Lambda) = (0, 1, -2)$ ($\gamma = -2$) and $N(t, x) = e^{-\sqrt{2}\,t}$, the
   reduced system (`LapseHelmholtzEq` and `ReducedMetricEq`) holds everywhere, whereas both
   `ReducedHamiltonianEq` and `StaticHamiltonianConstraint` fail at every point (by scalar
   curvature mismatch $-6 \ne -4$), so `IsStaticOrthogonalHoravaSolution` fails.

All results in this module use only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.38605».witness_quasiEinstein_upperHalfSpaceProd`: non-flat 3D witness on
  $\mathbb{R} \times \mathbb{H}^2$.
- `Papers.«arxiv-2609.38605».witness_steadySoliton_boundary`: 3D $\alpha = \beta$ boundary witness
  on $\mathbb{R}^3$.
- `Papers.«arxiv-2609.38605».counterexample_staticHorava_not_quasiEinstein`: 3D $\mathbb{R} \times
  S^2$ counterexample at $\alpha / \beta > 1$ ($m = -2 < 0$).
- `Papers.«arxiv-2609.38605».counterexample_fourDim_reduced_not_static`: 4D $\mathbb{R} \times
  \mathbb{H}^3$ sharpness counterexample for `staticOrthogonal_iff_reduced`.

## Source correspondence

- `\label{quasiEinstein}`, `\label{m}` (`quasiEinstein.tex:201-213`, Eqs. (2.14)–(2.15)):
  `witness_quasiEinstein_upperHalfSpaceProd`, `counterexample_staticHorava_not_quasiEinstein`
- $\alpha = \beta$ ($m \to \infty$) boundary remark (`quasiEinstein.tex:98, 209`):
  `witness_steadySoliton_boundary`
- Reduced vs. static equivalence in 3D (`quasiEinstein.tex:199-200`):
  `counterexample_fourDim_reduced_not_static`

## Formalization notes

See `README.md#formalization-notes`: `counterexample_staticHorava_not_quasiEinstein` explicitly
verifies that the
forward claim in `quasiEinstein.tex:201-213` fails when $\alpha / \beta > 1$ (specifically
$1 < \alpha / \beta < 2$, where $m = (1 - \alpha / \beta)^{-1} < 0$) under the paper's own
definition $0 < m \le \infty$ (`quasiEinstein.tex:90`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38605

open Bundle CovariantDerivative TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti

/-! ### 1. Private Linear-Affine Potential Helpers on `ℝ` and `ℝ × N` -/

section AffineHelpers

private theorem mgradient_mul_real (c t : ℝ) :
    mgradient 𝓘(ℝ, ℝ) (fun s : ℝ ↦ c * s) t = (NormedSpace.fromTangentSpace t).symm c := by
  have hgrad : gradient (fun s : ℝ ↦ c * s) t = c := by
    rw [gradient_eq_deriv, deriv_const_mul_field]
    simp
  have hg := mgradient_eq_gradient (fun s : ℝ ↦ c * s) t
  exact hg.trans hgrad

private theorem norm_sq_mgradient_mul_real (c t : ℝ) :
    ‖mgradient 𝓘(ℝ, ℝ) (fun s : ℝ ↦ c * s) t‖ ^ 2 = c ^ 2 := by
  rw [mgradient_mul_real, norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
    Real.norm_eq_abs, sq_abs]

private theorem hessian_mul_real (c t : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) t) :
    hessian 𝓘(ℝ, ℝ) (fun s : ℝ ↦ c * s) t u v = 0 := by
  have hgrad : gradient (fun s : ℝ ↦ c * s) = fun _ : ℝ ↦ c := by
    ext s
    rw [gradient_eq_deriv, deriv_const_mul_field]
    simp
  have hdiff : DifferentiableAt ℝ (gradient (fun s : ℝ ↦ c * s)) t := by
    rw [hgrad]
    exact differentiableAt_const c
  rw [hessian_eq_iteratedFDeriv_model_space hdiff]
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hL : (fun s : ℝ ↦ c * s) = L := funext fun s ↦ by simp [L]
  have hfderiv : fderiv ℝ (fun s : ℝ ↦ c * s) = fun _ : ℝ ↦ L := by
    funext s
    rw [hL]
    exact L.hasFDerivAt.fderiv
  have h2 : iteratedFDeriv ℝ 2 (fun s : ℝ ↦ c * s) t = 0 := by
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_two_apply, hfderiv]
    simp
  rw [h2]
  simp

section ProdAffine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

private theorem contMDiff_affine_comp_fst (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ ((fun t : ℝ ↦ c * t) ∘ Prod.fst : ℝ × N → ℝ) :=
  (contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst

private theorem mvfderiv_affine_comp_fst (c : ℝ) (p : ℝ × N)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod J) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod J) ((fun t : ℝ ↦ c * t) ∘ Prod.fst) p u =
      c * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t) c p.1 := by
    simpa using (hasDerivAt_id p.1).const_mul c
  rw [HasDerivAt.mvfderiv_comp_fst_apply hd u, smul_eq_mul, mul_comm]
  simp only [tangentSpaceProdEquiv_apply]

private theorem sqrt_two_mul_fromTangentSpace_prod (p : ℝ × N)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod J) p) :
    Real.sqrt 2 * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 *
        (Real.sqrt 2 * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1) =
      2 * inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 := by
  have hinner : inner ℝ (tangentSpaceProdEquiv p u).1 (tangentSpaceProdEquiv p v).1 =
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 *
        NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 := by
    rw [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner]
  calc Real.sqrt 2 * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 *
        (Real.sqrt 2 * NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1)
      = (Real.sqrt 2 * Real.sqrt 2) *
          (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 *
            NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1) := by ring
    _ = 2 * (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1) := by
        rw [Real.mul_self_sqrt (by norm_num)]

section ProdRiemannian

variable [FiniteDimensional ℝ F] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

private theorem norm_sq_mgradient_affine_comp_fst (c : ℝ) (p : ℝ × N) :
    ‖mgradient (𝓘(ℝ, ℝ).prod J) ((fun t : ℝ ↦ c * t) ∘ Prod.fst) p‖ ^ 2 = c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_prod,
    TauCeti.Manifold.mgradient_comp_fst, inner_zero_right, add_zero,
    real_inner_self_eq_norm_sq, norm_sq_mgradient_mul_real]

variable [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private theorem hessian_affine_comp_fst (c : ℝ) (p : ℝ × N)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod J) p) :
    hessian (𝓘(ℝ, ℝ).prod J) ((fun t : ℝ ↦ c * t) ∘ Prod.fst) p u v = 0 := by
  have hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 (fun t : ℝ ↦ c * t) p.1 :=
    (contDiff_const.mul contDiff_id).contDiffAt.contMDiffAt
  rw [TauCeti.Manifold.hessian_comp_fst hf u v, hessian_mul_real]

private theorem laplaceBeltrami_affine_comp_fst (c : ℝ) (p : ℝ × N) :
    laplaceBeltrami (𝓘(ℝ, ℝ).prod J) ((fun t : ℝ ↦ c * t) ∘ Prod.fst) p = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓘(ℝ, ℝ).prod J) p)
  rw [laplaceBeltrami_eq_sum_hessian (𝓘(ℝ, ℝ).prod J) _ p b]
  exact Finset.sum_eq_zero fun i _ ↦ hessian_affine_comp_fst J c p (b i) (b i)

private theorem potentialLaplaceEq_sqrt_two_comp_fst (p : ℝ × N) :
    PotentialLaplaceEq (𝓘(ℝ, ℝ).prod J) (-2)
      ((fun t : ℝ ↦ Real.sqrt 2 * t) ∘ Prod.fst) p := by
  rw [potentialLaplaceEq_iff, laplaceBeltrami_affine_comp_fst, norm_sq_mgradient_affine_comp_fst]
  norm_num

end ProdRiemannian

end ProdAffine

private theorem qe_pot_of_riemannianBundle_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (inst₁ inst₂ : RiemannianBundle (fun y : M ↦ TangentSpace I y))
    (hinst : inst₁ = inst₂)
    [hc₁ : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := inst₁
      IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [hc₂ : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := inst₂
      IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    {f : M → ℝ} {m k γ : ℝ}
    (hqe : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := inst₂
      IsQuasiEinstein I f m k)
    (hf : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := inst₂
      ∀ x : M, PotentialLaplaceEq I γ f x) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := inst₁;
      IsQuasiEinstein I f m k) ∧
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := inst₁;
        ∀ x : M, PotentialLaplaceEq I γ f x) := by
  subst hinst
  have hceq : hc₁ = hc₂ := Subsingleton.elim _ _
  subst hceq
  exact ⟨hqe, hf⟩

end AffineHelpers

/-! ### 2. Witness 1: Non-Flat 3D Quasi-Einstein and Hořava Solution on `ℝ × ℍ²` -/

section WitnessUpperHalfSpace

/-- **Witness 1**: On the non-flat 3-dimensional manifold $\mathbb{R} \times \mathbb{H}^2$, the
metric and lapse $N(t, x) = e^{-\sqrt{2}\,t}$ give a finite-$m$ ($m = 2$) quasi-Einstein metric
with $k = -1$ solving `PotentialLaplaceEq (-2)` and defining both a static-orthogonal Hořava
solution and a constant-metric zero-shift time-dependent Hořava solution for
$(\alpha, \beta, \Lambda) = (1/2, 1, -3/2)$ and every $\lambda \in \mathbb{R}$. -/
theorem witness_quasiEinstein_upperHalfSpaceProd (lam : ℝ) :
    let M₁ := ℝ × TauCeti.UpperHalfSpace ℝ
    let I₁ := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
    let f : M₁ → ℝ := fun p ↦ Real.sqrt 2 * p.1
    let N : M₁ → ℝ := fun p ↦ Real.exp (-f p)
    let g₀ : Bundle.ContMDiffRiemannianMetric I₁ ∞ (ℝ × WithLp 2 (ℝ × ℝ))
        (fun p : M₁ ↦ TangentSpace I₁ p) :=
      ((riemannianMetricVectorSpace ℝ).ofLE le_top).prodTangentSpace
        (TauCeti.UpperHalfSpace.riemannianMetric.ofLE le_top)
    Module.finrank ℝ (ℝ × WithLp 2 (ℝ × ℝ)) = 3 ∧
      IsQuasiEinstein I₁ f 2 (-1) ∧
      (∀ p : M₁, PotentialLaplaceEq I₁ (-2) f p) ∧
      IsStaticOrthogonalHoravaSolution I₁ (1 / 2) 1 (-3 / 2) N ∧
      IsTimeDependentHoravaSolution I₁ (1 / 2) 1 lam (-3 / 2)
        (fun _ ↦ g₀) (fun _ ↦ N) (fun _ _ ↦ 0) ∧
      (∃ p q : M₁, N p ≠ N q) ∧
      ∃ (p : M₁) (v : TangentSpace I₁ p),
        (leviCivitaConnection I₁ M₁).ricciTensor p v v ≠ 0 := by
  intro M₁ I₁ f N g₀
  have hdim : Module.finrank ℝ (ℝ × WithLp 2 (ℝ × ℝ)) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self,
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hf_eq : f = (fun t : ℝ ↦ Real.sqrt 2 * t) ∘ Prod.fst := rfl
  have hf_diff : ContMDiff I₁ 𝓘(ℝ) ∞ f := by
    rw [hf_eq]
    exact contMDiff_affine_comp_fst 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) (Real.sqrt 2)
  have hric_eq : ∀ (p : M₁) (u v : TangentSpace I₁ p),
      (leviCivitaConnection I₁ M₁).ricciTensor p u v =
        -inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
    intro p u v
    rw [ricciTensor_leviCivitaConnection_prod, ricciTensor_leviCivitaConnection_model_space,
      UpperHalfSpace.ricciTensor_eq, Module.finrank_self]
    simp
  have hqe : IsQuasiEinstein I₁ f 2 (-1) := by
    refine ⟨by norm_num, hf_diff, fun p u v ↦ ?_⟩
    rw [bakryEmeryRicciDim_apply, bakryEmeryRicci_apply, hric_eq, hf_eq,
      hessian_affine_comp_fst, mvfderiv_affine_comp_fst, mvfderiv_affine_comp_fst,
      sqrt_two_mul_fromTangentSpace_prod, inner_tangentSpace_prod]
    ring
  have hpot : ∀ p : M₁, PotentialLaplaceEq I₁ (-2) f p := by
    intro p
    rw [hf_eq]
    exact potentialLaplaceEq_sqrt_two_comp_fst 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) p
  have hm : (2 : ℝ) = horavaDimParam (1 / 2) 1 := by
    rw [horavaDimParam_def]; norm_num
  have hgam : horavaGamma (1 / 2) 1 (-3 / 2) = -2 := by
    rw [horavaGamma_def]; norm_num
  have hk : (-1 : ℝ) = horavaGamma (1 / 2) 1 (-3 / 2) / 2 := by
    rw [hgam]; norm_num
  have hpot_gam : ∀ p : M₁, PotentialLaplaceEq I₁ (horavaGamma (1 / 2) 1 (-3 / 2)) f p := by
    rw [hgam]; exact hpot
  have hstat : IsStaticOrthogonalHoravaSolution I₁ (1 / 2) 1 (-3 / 2) N :=
    quasiEinstein_to_horava I₁ hdim one_ne_zero (by norm_num) hm hk hqe hpot_gam
  have hg₀ : (⟨g₀.toRiemannianMetric⟩ :
      RiemannianBundle (fun p : M₁ ↦ TangentSpace I₁ p)) =
      TauCeti.Manifold.instRiemannianBundleProd := by
    dsimp only [g₀]
    rw [Bundle.ContMDiffRiemannianMetric.prodTangentSpace_toRiemannianMetric,
      Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE,
      Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]
    exact congrArg RiemannianBundle.mk TauCeti.Manifold.riemannianBundleProd_g.symm
  have htr :
      (let _ : RiemannianBundle (fun y : M₁ ↦ TangentSpace I₁ y) := ⟨g₀.toRiemannianMetric⟩;
        IsQuasiEinstein I₁ f 2 (-1)) ∧
      (let _ : RiemannianBundle (fun y : M₁ ↦ TangentSpace I₁ y) := ⟨g₀.toRiemannianMetric⟩;
        ∀ p : M₁, PotentialLaplaceEq I₁ (horavaGamma (1 / 2) 1 (-3 / 2)) f p) := by
    let _ : (let _ : RiemannianBundle (fun y : M₁ ↦ TangentSpace I₁ y) :=
          ⟨g₀.toRiemannianMetric⟩;
        IsContMDiffRiemannianBundle I₁ ∞ (ℝ × WithLp 2 (ℝ × ℝ))
          (fun y : M₁ ↦ TangentSpace I₁ y)) :=
      Bundle.instIsContMDiffRiemannianBundle g₀
    exact qe_pot_of_riemannianBundle_eq I₁ ⟨g₀.toRiemannianMetric⟩
      TauCeti.Manifold.instRiemannianBundleProd hg₀ hqe hpot_gam
  have htd : IsTimeDependentHoravaSolution I₁ (1 / 2) 1 lam (-3 / 2)
      (fun _ ↦ g₀) (fun _ ↦ N) (fun _ _ ↦ 0) :=
    quasiEinstein_to_timeDependentHorava I₁ lam g₀ hdim one_ne_zero (by norm_num) hm hk
      htr.1 htr.2
  let x₀ : TauCeti.UpperHalfSpace ℝ :=
    TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, (1 : ℝ))) (by simp)
  have hN_nc : ∃ p q : M₁, N p ≠ N q := by
    refine ⟨(0, x₀), (1, x₀), ?_⟩
    simp only [N, f, mul_zero, neg_zero, Real.exp_zero, mul_one, ne_eq]
    exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))).ne'
  have hnonflat : ∃ (p : M₁) (v : TangentSpace I₁ p),
      (leviCivitaConnection I₁ M₁).ricciTensor p v v ≠ 0 := by
    let p₀ : M₁ := (0, x₀)
    let w₀ : TangentSpace 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x₀ :=
      (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x₀).symm (WithLp.toLp 2 (0, (1 : ℝ)))
    let v₀ : TangentSpace I₁ p₀ := (tangentSpaceProdEquiv p₀).symm (0, w₀)
    refine ⟨p₀, v₀, ?_⟩
    rw [hric_eq]
    simp only [v₀, ContinuousLinearEquiv.apply_symm_apply, UpperHalfSpace.inner_def]
    have hww : inner ℝ (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x₀ w₀)
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) x₀ w₀) = 1 := by
      simp [w₀]
    rw [hww]
    exact neg_ne_zero.mpr
      (div_ne_zero one_ne_zero (pow_ne_zero 2 (UpperHalfSpace.height_pos x₀).ne'))
  exact ⟨hdim, hqe, hpot, hstat, htd, hN_nc, hnonflat⟩

end WitnessUpperHalfSpace

/-! ### 3. Witness 2: 3D Steady Gradient Ricci Soliton Boundary (`α = β`) -/

section WitnessSteadySoliton

/-- **Witness 2**: On Euclidean 3-space $\mathbb{R}^3$ at the boundary $\alpha = \beta = 1$ with
$\Lambda = -1/2$ ($\gamma = -1$), the linear potential $f(x) = x_0$ defines a steady gradient Ricci
soliton solving `PotentialLaplaceEq (-1)` and yielding a static-orthogonal Hořava solution with
non-constant lapse $N(x) = e^{-x_0}$. -/
theorem witness_steadySoliton_boundary :
    let M₂ := EuclideanSpace ℝ (Fin 3)
    let I₂ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    let f : M₂ → ℝ := fun x ↦ x 0
    let N : M₂ → ℝ := fun x ↦ Real.exp (-(x 0))
    Module.finrank ℝ M₂ = 3 ∧
      TauCeti.Manifold.IsGradientRicciSoliton I₂ f 0 ∧
      (∀ x : M₂, PotentialLaplaceEq I₂ (-1) f x) ∧
      IsStaticOrthogonalHoravaSolution I₂ 1 1 (-1 / 2) N ∧
      N 0 ≠ N (EuclideanSpace.single 0 1) := by
  intro M₂ I₂ f N
  have hdim : Module.finrank ℝ M₂ = 3 := finrank_euclideanSpace_fin
  let L : M₂ →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfL : f = L := rfl
  have hf_cd : ContDiff ℝ ∞ f := by rw [hfL]; exact L.contDiff
  have hf_cmd : ContMDiff I₂ 𝓘(ℝ) ∞ f := hf_cd.contMDiff
  let e₀ : M₂ := EuclideanSpace.single 0 1
  have hf_inner : ∀ y : M₂, f y = inner ℝ e₀ y := fun y ↦ by
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  have hgrad_eq : ∀ x : M₂, gradient f x = e₀ := fun x ↦ by
    have hfa : HasFDerivAt f (innerSL ℝ e₀) x := by
      have heq : f = fun y ↦ innerSL ℝ e₀ y := funext hf_inner
      rw [heq]
      exact (innerSL ℝ e₀).hasFDerivAt
    have hga : HasGradientAt f e₀ x := hasGradientAt_iff_hasFDerivAt.mpr hfa
    exact hga.gradient
  have hhess : ∀ (x : M₂) (u v : TangentSpace I₂ x), hessian I₂ f x u v = 0 := by
    intro x u v
    have hgrad_fun : gradient f = fun _ : M₂ ↦ e₀ := funext hgrad_eq
    have hdiff : DifferentiableAt ℝ (gradient f) x := by
      rw [hgrad_fun]
      exact differentiableAt_const e₀
    rw [hessian_eq_iteratedFDeriv_model_space hdiff]
    have hfderiv : fderiv ℝ f = fun _ : M₂ ↦ L := by
      funext y
      rw [hfL]
      exact L.hasFDerivAt.fderiv
    have h2 : iteratedFDeriv ℝ 2 f x = 0 := by
      apply ContinuousMultilinearMap.ext
      intro m
      rw [iteratedFDeriv_two_apply, hfderiv]
      simp
    rw [h2]
    simp
  have hsol : TauCeti.Manifold.IsGradientRicciSoliton I₂ f 0 := by
    refine ⟨hf_cmd, fun x u v ↦ ?_⟩
    rw [bakryEmeryRicci_apply, ricciTensor_leviCivitaConnection_model_space, hhess]
    simp
  have hpot : ∀ x : M₂, PotentialLaplaceEq I₂ (-1) f x := by
    intro x
    rw [potentialLaplaceEq_iff]
    let b := stdOrthonormalBasis ℝ (TangentSpace I₂ x)
    have hlap : laplaceBeltrami I₂ f x = 0 := by
      rw [laplaceBeltrami_eq_sum_hessian I₂ f x b]
      exact Finset.sum_eq_zero fun i _ ↦ hhess x (b i) (b i)
    have hnorm : ‖mgradient I₂ f x‖ = 1 := by
      rw [norm_mgradient_eq_norm_gradient_of_eq rfl, hgrad_eq]
      exact EuclideanSpace.orthonormal_single.1 0
    rw [hlap, hnorm]
    norm_num
  have hhorava : IsStaticOrthogonalHoravaSolution I₂ 1 1 (-1 / 2) N := by
    have hpot' : ∀ x : M₂, PotentialLaplaceEq I₂ (2 * (-1 / 2 : ℝ)) f x := by
      intro x
      rw [show (2 : ℝ) * (-1 / 2) = -1 by norm_num]
      exact hpot x
    exact isGradientRicciSoliton_to_horava I₂ hdim one_ne_zero hsol hpot'
  have hN_nc : N 0 ≠ N (EuclideanSpace.single 0 1) := by
    have hs : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := PiLp.single_eq_same 2 0 1
    simp only [N, PiLp.zero_apply, neg_zero, Real.exp_zero, hs, ne_eq]
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne'
  exact ⟨hdim, hsol, hpot, hhorava, hN_nc⟩

end WitnessSteadySoliton

/-! ### 4. Witness 3: Case 1 Counterexample on `ℝ × S²` (`α / β > 1`) -/

section WitnessSphereCounterexample

private theorem sphereProd_ricciTensor_eq
    (hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1)) :
    let _ := hfact
    ∀ (p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 2))
          (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).ricciTensor p u v =
        inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  intro _ p u v
  rw [ricciTensor_leviCivitaConnection_prod, ricciTensor_leviCivitaConnection_model_space,
    TauCeti.ricciTensor_sphere]
  norm_num

private theorem sphereProd_staticHoravaSolution
    (hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1)) :
    let _ := hfact
    let M₃ := ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let I₃ := 𝓘(ℝ, ℝ).prod (𝓡 2)
    let N : M₃ → ℝ := fun p ↦ Real.exp (-(Real.sqrt 2 * p.1))
    IsStaticOrthogonalHoravaSolution I₃ 3 2 (-1 / 2) N := by
  intro _ M₃ I₃ N
  let f : M₃ → ℝ := fun p ↦ Real.sqrt 2 * p.1
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hf_eq : f = (fun t : ℝ ↦ Real.sqrt 2 * t) ∘ Prod.fst := rfl
  have hf_diff : ContMDiff I₃ 𝓘(ℝ) ∞ f := by
    rw [hf_eq]
    exact contMDiff_affine_comp_fst (𝓡 2) (Real.sqrt 2)
  have hN_diff : ContMDiff I₃ 𝓘(ℝ) ∞ N := contMDiff_exp_neg I₃ hf_diff
  have hN_nz : ∀ p : M₃, N p ≠ 0 := fun p ↦ (Real.exp_pos (-f p)).ne'
  have hgam : horavaGamma 3 2 (-1 / 2) = -2 := by rw [horavaGamma_def]; norm_num
  have hpot : ∀ p : M₃, PotentialLaplaceEq I₃ (horavaGamma 3 2 (-1 / 2)) f p := by
    intro p
    rw [hgam, hf_eq]
    exact potentialLaplaceEq_sqrt_two_comp_fst (𝓡 2) p
  have hHelm : ∀ p : M₃, LapseHelmholtzEq I₃ (horavaGamma 3 2 (-1 / 2)) N p := fun p ↦
    (lapseHelmholtzEq_exp_neg_iff I₃ (hf_diff.of_le (by simp)) p).mpr (hpot p)
  have hRedEom : ∀ (p : M₃) (u v : TangentSpace I₃ p),
      ReducedMetricEq I₃ 3 2 (horavaGamma 3 2 (-1 / 2)) N p u v := by
    intro p u v
    rw [hgam, reducedMetricEq_exp_neg_iff I₃ (hf_diff p |>.of_le (by simp)) u v,
      sphereProd_ricciTensor_eq hfact, hf_eq, hessian_affine_comp_fst, mvfderiv_affine_comp_fst,
      mvfderiv_affine_comp_fst, sqrt_two_mul_fromTangentSpace_prod, inner_tangentSpace_prod]
    ring
  exact (staticOrthogonal_iff_reduced I₃ 3 2 (-1 / 2) hdim (by norm_num) hN_diff hN_nz).mpr
    ⟨hHelm, hRedEom⟩

private theorem sphereProd_nonflat
    (hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1)) :
    let _ := hfact
    let M₃ := ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let I₃ := 𝓘(ℝ, ℝ).prod (𝓡 2)
    ∃ (p : M₃) (v : TangentSpace I₃ p),
      (leviCivitaConnection I₃ M₃).ricciTensor p v v ≠ 0 := by
  intro _ M₃ I₃
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1,
      mem_sphere_zero_iff_norm.mpr (EuclideanSpace.orthonormal_single.1 0)⟩
  let p₀ : M₃ := (0, x₀)
  let b_sph := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x₀)
  let w : TangentSpace (𝓡 2) x₀ :=
    b_sph ⟨0, by
      rw [(tangentSpaceCastModel (𝓡 2) x₀).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
      norm_num⟩
  have hw_inner : inner ℝ w w = 1 := b_sph.inner_eq_one _
  let v₁ : TangentSpace I₃ p₀ := (tangentSpaceProdEquiv p₀).symm (0, w)
  refine ⟨p₀, v₁, ?_⟩
  rw [sphereProd_ricciTensor_eq hfact]
  simp only [v₁, ContinuousLinearEquiv.apply_symm_apply]
  rw [hw_inner]
  exact one_ne_zero

private theorem sphereProd_not_quasiEinstein
    (hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1)) :
    let _ := hfact
    let M₃ := ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let I₃ := 𝓘(ℝ, ℝ).prod (𝓡 2)
    let f : M₃ → ℝ := fun p ↦ Real.sqrt 2 * p.1
    let N : M₃ → ℝ := fun p ↦ Real.exp (-f p)
    ∀ m' k' : ℝ, ¬ IsQuasiEinstein I₃ (fun p ↦ -Real.log (N p)) m' k' := by
  intro _ M₃ I₃ f N m' k' hqe
  have hm' : 0 < m' := hqe.m_pos
  have hf_eq : f = (fun t : ℝ ↦ Real.sqrt 2 * t) ∘ Prod.fst := rfl
  have hf_log : (fun p : M₃ ↦ -Real.log (N p)) = f := neg_log_exp_neg_eq f
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1,
      mem_sphere_zero_iff_norm.mpr (EuclideanSpace.orthonormal_single.1 0)⟩
  let p₀ : M₃ := (0, x₀)
  let h₁ : TangentSpace I₃ p₀ :=
    (tangentSpaceProdEquiv p₀).symm ((NormedSpace.fromTangentSpace p₀.1).symm 1, 0)
  have heq1 := hqe.bakryEmeryRicciDim_eq p₀ h₁ h₁
  rw [hf_log, bakryEmeryRicciDim_apply, bakryEmeryRicci_apply, sphereProd_ricciTensor_eq hfact,
    hf_eq, hessian_affine_comp_fst, mvfderiv_affine_comp_fst, inner_tangentSpace_prod] at heq1
  simp only [h₁, ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, add_zero] at heq1
  have h11 : inner ℝ ((NormedSpace.fromTangentSpace p₀.1).symm (1 : ℝ) :
        TangentSpace 𝓘(ℝ, ℝ) p₀.1)
      ((NormedSpace.fromTangentSpace p₀.1).symm (1 : ℝ)) = 1 := by
    rw [inner_tangentSpace_vectorSpace]
    simp
  rw [h11] at heq1
  have hk1 : -2 / m' = k' := by
    have hsqrt : Real.sqrt 2 * 1 * (Real.sqrt 2 * 1) = 2 := by
      calc Real.sqrt 2 * 1 * (Real.sqrt 2 * 1) = Real.sqrt 2 * Real.sqrt 2 := by ring
        _ = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsqrt, zero_sub, mul_one] at heq1
    linarith [show -(m'⁻¹ * 2) = -2 / m' by ring]
  let b_sph := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x₀)
  let w : TangentSpace (𝓡 2) x₀ :=
    b_sph ⟨0, by
      rw [(tangentSpaceCastModel (𝓡 2) x₀).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
      norm_num⟩
  have hw_inner : inner ℝ w w = 1 := b_sph.inner_eq_one _
  let v₁ : TangentSpace I₃ p₀ := (tangentSpaceProdEquiv p₀).symm (0, w)
  have heq2 := hqe.bakryEmeryRicciDim_eq p₀ v₁ v₁
  rw [hf_log, bakryEmeryRicciDim_apply, bakryEmeryRicci_apply, sphereProd_ricciTensor_eq hfact,
    hf_eq, hessian_affine_comp_fst, mvfderiv_affine_comp_fst, inner_tangentSpace_prod] at heq2
  simp only [v₁, ContinuousLinearEquiv.apply_symm_apply, map_zero, mul_zero, zero_add,
    add_zero, inner_zero_left, hw_inner, sub_zero, mul_one] at heq2
  have hcontra : -2 / m' = 1 := hk1.trans heq2.symm
  have hneg : -2 / m' < 0 := div_neg_of_neg_of_pos (by norm_num) hm'
  linarith

/-- **Witness 3 (Case 1 Counterexample)**: On the non-flat 3-dimensional product
$\mathbb{R} \times S^2$ with $(\alpha, \beta, \Lambda) = (3, 2, -1/2)$ and smooth positive
non-constant lapse $N(t, x) = e^{-\sqrt{2}\,t}$, all standing and local hypotheses of the
forward claim hold ($0 < \alpha, \beta$, $\alpha \ne \beta$, $2\beta - \alpha \ne 0$, and
`IsStaticOrthogonalHoravaSolution`), yet `horavaDimParam 3 2 = -2 < 0` and
`¬ IsQuasiEinstein ... (-Real.log ∘ N) m' k'` for all $m', k' \in \mathbb{R}$. -/
theorem counterexample_staticHorava_not_quasiEinstein :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let M₃ := ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let I₃ := 𝓘(ℝ, ℝ).prod (𝓡 2)
    let f : M₃ → ℝ := fun p ↦ Real.sqrt 2 * p.1
    let N : M₃ → ℝ := fun p ↦ Real.exp (-f p)
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 ∧
      0 < (3 : ℝ) ∧ 0 < (2 : ℝ) ∧ (3 : ℝ) ≠ 2 ∧ 2 * (2 : ℝ) - 3 ≠ 0 ∧
      (∀ p : M₃, 0 < N p) ∧
      IsStaticOrthogonalHoravaSolution I₃ 3 2 (-1 / 2) N ∧
      horavaDimParam 3 2 = -2 ∧ horavaDimParam 3 2 < 0 ∧
      (∃ p q : M₃, N p ≠ N q) ∧
      (∃ (p : M₃) (v : TangentSpace I₃ p),
        (leviCivitaConnection I₃ M₃).ricciTensor p v v ≠ 0) ∧
      ∀ m' k' : ℝ, ¬ IsQuasiEinstein I₃ (fun p ↦ -Real.log (N p)) m' k' := by
  intro hfact M₃ I₃ f N
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  have hN_pos : ∀ p : M₃, 0 < N p := fun p ↦ Real.exp_pos (-f p)
  have hm_eq : horavaDimParam 3 2 = -2 := by rw [horavaDimParam_def]; norm_num
  have hm_neg : horavaDimParam 3 2 < 0 := by rw [hm_eq]; norm_num
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1,
      mem_sphere_zero_iff_norm.mpr (EuclideanSpace.orthonormal_single.1 0)⟩
  have hN_nc : ∃ p q : M₃, N p ≠ N q := by
    refine ⟨(0, x₀), (1, x₀), ?_⟩
    simp only [N, f, mul_zero, neg_zero, Real.exp_zero, mul_one, ne_eq]
    exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))).ne'
  exact ⟨hdim, by norm_num, by norm_num, by norm_num, by norm_num,
    hN_pos, sphereProd_staticHoravaSolution hfact, hm_eq, hm_neg, hN_nc,
    sphereProd_nonflat hfact, sphereProd_not_quasiEinstein hfact⟩

end WitnessSphereCounterexample

/-! ### 5. Witness 4: Sharpness of `dim = 3` in Reduced vs. Static Equivalence (`ℝ × ℍ³`) -/

section WitnessFourDimSharpness

/-- **Witness 4 (Dimension-3 sharpness)**: On the 4-dimensional hyperbolic product
$\mathbb{R} \times \mathbb{H}^3$ with $(\alpha, \beta, \Lambda) = (0, 1, -2)$ ($\gamma = -2$) and
$N(t, x) = e^{-\sqrt{2}\,t}$, the reduced equations `LapseHelmholtzEq` and `ReducedMetricEq` hold
everywhere, whereas `ReducedHamiltonianEq`, `StaticHamiltonianConstraint`, and
`IsStaticOrthogonalHoravaSolution` fail everywhere. -/
theorem counterexample_fourDim_reduced_not_static :
    let M₄ := ℝ × TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))
    let I₄ := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
    let f : M₄ → ℝ := fun p ↦ Real.sqrt 2 * p.1
    let N : M₄ → ℝ := fun p ↦ Real.exp (-f p)
    Module.finrank ℝ (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) = 4 ∧
      ContMDiff I₄ 𝓘(ℝ) ∞ N ∧
      (∀ p : M₄, 0 < N p) ∧
      (∀ p : M₄, N p ≠ 0) ∧
      (∀ p : M₄, LapseHelmholtzEq I₄ (horavaGamma 0 1 (-2)) N p) ∧
      (∀ (p : M₄) (u v : TangentSpace I₄ p),
        ReducedMetricEq I₄ 0 1 (horavaGamma 0 1 (-2)) N p u v) ∧
      (∀ p : M₄, ¬ ReducedHamiltonianEq I₄ 0 1 (horavaGamma 0 1 (-2)) N p) ∧
      (∀ p : M₄, ¬ StaticHamiltonianConstraint I₄ 0 1 (-2) N p) ∧
      ¬ IsStaticOrthogonalHoravaSolution I₄ 0 1 (-2) N := by
  intro M₄ I₄ f N
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let J₃ := 𝓘(ℝ, WithLp 2 (E₂ × ℝ))
  have hdim : Module.finrank ℝ (ℝ × WithLp 2 (E₂ × ℝ)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_self,
      (WithLp.linearEquiv 2 ℝ (E₂ × ℝ)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self]
  have hf_eq : f = (fun t : ℝ ↦ Real.sqrt 2 * t) ∘ Prod.fst := rfl
  have hf_diff : ContMDiff I₄ 𝓘(ℝ) ∞ f := by
    rw [hf_eq]
    exact contMDiff_affine_comp_fst J₃ (Real.sqrt 2)
  have hN_diff : ContMDiff I₄ 𝓘(ℝ) ∞ N := contMDiff_exp_neg I₄ hf_diff
  have hN_pos : ∀ p : M₄, 0 < N p := fun p ↦ Real.exp_pos (-f p)
  have hN_nz : ∀ p : M₄, N p ≠ 0 := fun p ↦ (hN_pos p).ne'
  have hgam : horavaGamma 0 1 (-2) = -2 := by rw [horavaGamma_def]; norm_num
  have hpot : ∀ p : M₄, PotentialLaplaceEq I₄ (horavaGamma 0 1 (-2)) f p := by
    intro p
    rw [hgam, hf_eq]
    exact potentialLaplaceEq_sqrt_two_comp_fst J₃ p
  have hHelm : ∀ p : M₄, LapseHelmholtzEq I₄ (horavaGamma 0 1 (-2)) N p := fun p ↦
    (lapseHelmholtzEq_exp_neg_iff I₄ (hf_diff.of_le (by simp)) p).mpr (hpot p)
  have hric_eq : ∀ (p : M₄) (u v : TangentSpace I₄ p),
      (leviCivitaConnection I₄ M₄).ricciTensor p u v =
        -2 * inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
    intro p u v
    rw [ricciTensor_leviCivitaConnection_prod, ricciTensor_leviCivitaConnection_model_space,
      UpperHalfSpace.ricciTensor_eq, finrank_euclideanSpace_fin]
    simp
  have hRedEom : ∀ (p : M₄) (u v : TangentSpace I₄ p),
      ReducedMetricEq I₄ 0 1 (horavaGamma 0 1 (-2)) N p u v := by
    intro p u v
    rw [hgam, reducedMetricEq_exp_neg_iff I₄ (hf_diff p |>.of_le (by simp)) u v, hric_eq, hf_eq,
      hessian_affine_comp_fst, mvfderiv_affine_comp_fst, mvfderiv_affine_comp_fst,
      sqrt_two_mul_fromTangentSpace_prod, inner_tangentSpace_prod]
    ring
  have hscal_eq : ∀ p : M₄, (leviCivitaConnection I₄ M₄).scalarCurvature p = -6 := by
    intro p
    rw [scalarCurvature_leviCivitaConnection_prod, scalarCurvature_leviCivitaConnection_model_space,
      zero_add]
    have hricH : (leviCivitaConnection J₃ (UpperHalfSpace E₂)).ricciTensor p.2 =
        (-2 : ℝ) • innerₗ (TangentSpace J₃ p.2) := by
      ext u v
      rw [UpperHalfSpace.ricciTensor_eq, finrank_euclideanSpace_fin]
      simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply, Nat.cast_ofNat]
    let covH := leviCivitaConnection J₃ (UpperHalfSpace E₂)
    rw [covH.scalarCurvature_eq_of_ricciTensor_eq_smul_inner p.2 (-2) hricH,
      (tangentSpaceCastModel J₃ p.2).toLinearEquiv.finrank_eq,
      (WithLp.linearEquiv 2 ℝ (E₂ × ℝ)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self]
    norm_num
  have hNotRedHam : ∀ p : M₄, ¬ ReducedHamiltonianEq I₄ 0 1 (horavaGamma 0 1 (-2)) N p := by
    intro p h
    rw [hgam, reducedHamiltonianEq_exp_neg_iff I₄ ((hf_diff p).mdifferentiableAt (by simp)),
      hscal_eq] at h
    norm_num at h
  have hNotStatHam : ∀ p : M₄, ¬ StaticHamiltonianConstraint I₄ 0 1 (-2) N p := by
    intro p h
    rw [staticHamiltonianConstraint_iff] at h
    dsimp only at h
    rw [hscal_eq] at h
    norm_num at h
  have hNotSol : ¬ IsStaticOrthogonalHoravaSolution I₄ 0 1 (-2) N := by
    intro hsol
    let y₀ : UpperHalfSpace E₂ :=
      UpperHalfSpace.mk (WithLp.toLp 2 (0, (1 : ℝ))) (by simp)
    exact hNotStatHam (0, y₀) (hsol.hamiltonian_constraint (0, y₀))
  exact ⟨hdim, hN_diff, hN_pos, hN_nz, hHelm, hRedEom, hNotRedHam, hNotStatHam, hNotSol⟩

end WitnessFourDimSharpness

end Papers.arxiv_2609_38605
