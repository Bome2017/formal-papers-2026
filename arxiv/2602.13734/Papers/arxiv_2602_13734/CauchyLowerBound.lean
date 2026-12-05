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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2602_13734.Defs

import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spectral Lower Bound for $C_\Omega$ and Sharp Norm of the Dirichlet–Cauchy Operator

General planar-domain results from David Kalaj, *"The $L^2$-Norm of the Cauchy transform on
circular annuli"* (`arXiv:2602.13734`): Introduction spectral lower bound (`main.tex:98–114`)
$\lambda_1(\Omega)^{-1} \le \|\frac{1}{4} C_\Omega^* C_\Omega\| = \frac{1}{4}\|C_\Omega\|^2$, and
Section 3 Dirichlet–Cauchy operator (`eq:PoissonDirichlet`, `eq:DirichletCauchy`, `thm:KalajNorm`,
`rem:Normalization`) $\|\mathcal{C}_\Omega\| = 1/(2\sqrt{\lambda_1(\Omega)})$ vs.
$\|(-4)\mathcal{C}_\Omega\| = 2/\sqrt{\lambda_1(\Omega)}$.

## Main declarations

* `Papers.«arxiv-2602.13734».domainFirstDirichletEigenvalue_pos`,
  `Papers.«arxiv-2602.13734».isDirichletEigenvalue_domainFirstDirichletEigenvalue`,
  `Papers.«arxiv-2602.13734».domainFirstDirichletEigenvalue_le_of_isDirichletEigenvalue`:
  positivity, attainment, and minimality of the first Dirichlet eigenvalue $\lambda_1(\Omega)$.
* `Papers.«arxiv-2602.13734».cauchyTransformL2_norm_sq_div_four_ge`:
  spectral lower bound $\lambda_1(\Omega)^{-1} \le \frac{1}{4}\|C_\Omega\|^2$.
* `Papers.«arxiv-2602.13734».dirichletCauchyOp`,
  `Papers.«arxiv-2602.13734».norm_dirichletCauchyOp`,
  `Papers.«arxiv-2602.13734».norm_dirichletCauchyOp_ne_two_div_sqrt`,
  `Papers.«arxiv-2602.13734».norm_normalizedDirichletCauchyOp`:
  Dirichlet–Cauchy operator $\mathcal{C}_\Omega = \partial_z (-\Delta_0)^{-1}$ and its sharp
  operator norm.

## Formalization notes

* Under literal $-\Delta u = g$ (`\label{eq:PoissonDirichlet}`) and
  $\partial_z = \frac{1}{2}(\partial_x - i\partial_y)$ (`\label{eq:DirichletCauchy}`), the sharp
  norm is $1/(2\sqrt{\lambda_1(\Omega)})$ (`norm_dirichletCauchyOp`), disproving `2/k_1`
  (`norm_dirichletCauchyOp_ne_two_div_sqrt`); `2/k_1` holds for `(-4 : ℂ) • dirichletCauchyOp`
  (`norm_normalizedDirichletCauchyOp`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Bornology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2602_13734

/-! ### Measure-Preserving Euclidean Transport and Energy Form Helpers -/

private abbrev eucSet (Ω : Opens ℂ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (opensToEuclidean Ω : Set (EuclideanSpace ℝ (Fin 2)))
private abbrev eucL2R (Ω : Opens ℂ) : Type := Lp ℝ 2 (volume.restrict (eucSet Ω))
private abbrev eucL2C (Ω : Opens ℂ) : Type := Lp ℂ 2 (volume.restrict (eucSet Ω))
private abbrev eucL2V (Ω : Opens ℂ) : Type :=
  Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (eucSet Ω))
private abbrev eucW1p (Ω : Opens ℂ) : Type := TauCeti.W1p volume (opensToEuclidean Ω) 2
private abbrev eucW1p0 (Ω : Opens ℂ) : Type := TauCeti.W1p0 volume (opensToEuclidean Ω) 2
private abbrev lapA : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

private lemma mpToEuc (Ω : Opens ℂ) :
    MeasurePreserving complexToEuclidean (volume.restrict (Ω : Set ℂ))
      (volume.restrict (eucSet Ω)) := by
  have hpre : complexToEuclidean ⁻¹' (eucSet Ω) = (Ω : Set ℂ) := by
    ext z; simp [eucSet, mem_opensToEuclidean]
  simpa only [hpre] using complexToEuclidean.measurePreserving.restrict_preimage
    (opensToEuclidean Ω).isOpen.measurableSet

private lemma mpFromEuc (Ω : Opens ℂ) :
    MeasurePreserving complexToEuclidean.symm (volume.restrict (eucSet Ω))
      (volume.restrict (Ω : Set ℂ)) := by
  have hpre : complexToEuclidean.symm ⁻¹' (Ω : Set ℂ) = eucSet Ω := by
    ext p; simp [eucSet, mem_opensToEuclidean]
  simpa only [hpre] using complexToEuclidean.symm.measurePreserving.restrict_preimage
    Ω.isOpen.measurableSet

private lemma energyFormH1_laplacian_symm (Ω : Opens ℂ) (u v : eucW1p0 Ω) :
    TauCeti.PDE.energyFormH1 lapA 0 0 (u : eucW1p Ω) (v : eucW1p Ω) =
      TauCeti.PDE.energyFormH1 lapA 0 0 (v : eucW1p Ω) (u : eucW1p Ω) := by
  simp only [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_comm]

private lemma energyFormH1_laplacian_self (Ω : Opens ℂ) (u : eucW1p Ω) :
    TauCeti.PDE.energyFormH1 lapA 0 0 u u = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]

private lemma gradient_smul (Ω : Opens ℂ) (a : ℝ) (u : eucW1p Ω) :
    TauCeti.W1p.gradient (a • u) = a • TauCeti.W1p.gradient u := by
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]

private lemma gradient_zero (Ω : Opens ℂ) : TauCeti.W1p.gradient (0 : eucW1p Ω) = 0 := by
  rw [← TauCeti.W1p.gradientL_apply, map_zero]

private lemma isWeakSolutionDirichlet_laplacian_iff {Ω : Opens ℂ} {f : eucL2R Ω} {u : eucW1p0 Ω} :
    TauCeti.PDE.IsWeakSolutionDirichlet lapA 0 0 f u ↔ ∀ v : eucW1p0 Ω,
      ⟪TauCeti.W1p.gradient (u : eucW1p Ω), TauCeti.W1p.gradient (v : eucW1p Ω)⟫_ℝ =
        ⟪f, TauCeti.W1p.value (v : eucW1p Ω)⟫_ℝ := by
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff]; refine forall_congr' fun v ↦ ?_
  have hrhs : ⟪f, TauCeti.W1p.value (v : eucW1p Ω)⟫_ℝ =
      ∫ x in eucSet Ω, f x * TauCeti.W1p.value (v : eucW1p Ω) x := by
    rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, hrhs]

/-! ### Part 1: Positivity of $\lambda_1(\Omega)$ and Spectral Lower Bound for $C_\Omega$ -/

/-- The first Dirichlet eigenvalue $\lambda_1(\Omega)$ of $-\Delta$ on any nonempty bounded open
set $\Omega \subset \mathbb{C}$ is strictly positive. -/
theorem domainFirstDirichletEigenvalue_pos (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (hΩne : (Ω : Set ℂ).Nonempty) :
    0 < domainFirstDirichletEigenvalue Ω hΩ := by
  have h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  rw [domainFirstDirichletEigenvalue_eq Ω hΩ h.choose h.choose_spec]
  exact TauCeti.PDE.firstDirichletEigenvalue_pos h.choose h.choose_spec
    (isBounded_opensToEuclidean hΩ) (energyFormH1_laplacian_symm Ω) (nonempty_opensToEuclidean hΩne)

/-- The first Dirichlet eigenvalue $\lambda_1(\Omega)$ of $-\Delta$ is attained as a weak
Dirichlet eigenvalue on any nonempty bounded open set $\Omega \subset \mathbb{C}$. -/
theorem isDirichletEigenvalue_domainFirstDirichletEigenvalue (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (hΩne : (Ω : Set ℂ).Nonempty) :
    TauCeti.PDE.IsDirichletEigenvalue volume (opensToEuclidean Ω) (fun _ ↦ 1) 0 0
      (domainFirstDirichletEigenvalue Ω hΩ) := by
  have h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  rw [domainFirstDirichletEigenvalue_eq Ω hΩ h.choose h.choose_spec]
  exact TauCeti.PDE.isDirichletEigenvalue_first h.choose h.choose_spec
    (isBounded_opensToEuclidean hΩ) (energyFormH1_laplacian_symm Ω) (nonempty_opensToEuclidean hΩne)

/-- The first Dirichlet eigenvalue $\lambda_1(\Omega)$ is no greater than any weak Dirichlet
eigenvalue $\mu$ of $-\Delta$ on $\Omega$. -/
theorem domainFirstDirichletEigenvalue_le_of_isDirichletEigenvalue (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) {μ : ℝ}
    (hμ : TauCeti.PDE.IsDirichletEigenvalue volume (opensToEuclidean Ω) (fun _ ↦ 1) 0 0 μ) :
    domainFirstDirichletEigenvalue Ω hΩ ≤ μ := by
  have h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  rw [domainFirstDirichletEigenvalue_eq Ω hΩ h.choose h.choose_spec]
  exact TauCeti.PDE.firstDirichletEigenvalue_le h.choose h.choose_spec hμ

/-- $C^*$-identity for $\frac{1}{4} C_\Omega^* C_\Omega$ on any bounded measurable
$\Omega \subset \mathbb{C}$. -/
theorem cauchyTransformL2_adjoint_comp_norm_eq (Ω : Set ℂ) (hΩm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) :
    ‖((1 / 4 : ℂ) • ((cauchyTransformL2 Ω hΩm hΩ).adjoint.comp (cauchyTransformL2 Ω hΩm hΩ)))‖ =
      (1 / 4 : ℝ) * ‖cauchyTransformL2 Ω hΩm hΩ‖ ^ 2 := by
  rw [norm_smul, ContinuousLinearMap.norm_adjoint_comp_self, sq,
    show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]

private lemma fderiv_testFunction_eq_inner {Ω : Opens ℂ} (φ : 𝓓(opensToEuclidean Ω, ℝ))
    (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p v =
      ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p, v⟫_ℝ := by
  rw [← InnerProductSpace.toDual_apply_apply, _root_.toDual_gradient]

private lemma norm_sq_conjWirtingerDeriv_ofReal_comp {Ω : Opens ℂ}
    (φ : 𝓓(opensToEuclidean Ω, ℝ)) (z : ℂ) :
    ‖TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ ((φ (complexToEuclidean w) : ℝ) : ℂ)) z 1‖ ^ 2 =
      (1 / 4 : ℝ) * ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (complexToEuclidean z)‖ ^ 2 := by
  set p := complexToEuclidean z
  have hu : HasFDerivAt (fun w : ℂ ↦ ((φ (complexToEuclidean w) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p).comp
        complexToEuclidean.toContinuousLinearMap)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      (((φ.contDiff.differentiable (by simp)) p).hasFDerivAt.comp z complexToEuclidean.hasFDerivAt)
  have hdir : ∀ w : ℂ, fderiv ℝ (fun t : ℂ ↦ ((φ (complexToEuclidean t) : ℝ) : ℂ)) z w =
      ((⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p, complexToEuclidean w⟫_ℝ : ℝ) : ℂ) := fun w ↦ by
    rw [hu.fderiv]; simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      fderiv_testFunction_eq_inner]; rfl
  have h1 : fderiv ℝ (fun t : ℂ ↦ ((φ (complexToEuclidean t) : ℝ) : ℂ)) z 1 =
      ((∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p 0 : ℝ) : ℂ) := by
    rw [hdir 1, complexToEuclidean_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; simp
  have hI : fderiv ℝ (fun t : ℂ ↦ ((φ (complexToEuclidean t) : ℝ) : ℂ)) z Complex.I =
      ((∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p 1 : ℝ) : ℂ) := by
    rw [hdir Complex.I, complexToEuclidean_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]; simp
  rw [TauCeti.conjWirtingerDeriv_apply]; simp only [smul_eq_mul, mul_one, h1, hI, norm_mul, mul_pow,
    show ‖(2 : ℂ)⁻¹‖ ^ 2 = (1 / 4 : ℝ) by norm_num, Complex.sq_norm, Complex.normSq_apply,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring

private lemma testFunction_value_sq_le_cauchy_norm (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (φ : 𝓓(opensToEuclidean Ω, ℝ)) :
    ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (opensToEuclidean Ω) 2 φ)‖ ^ 2 ≤
      ((1 / 4 : ℝ) * ‖cauchyTransformL2 Ω Ω.isOpen.measurableSet hΩ‖ ^ 2) *
        ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (opensToEuclidean Ω) 2 φ)‖ ^ 2 :=
  by
  let u : ℂ → ℂ := fun z ↦ ((φ (complexToEuclidean z) : ℝ) : ℂ)
  let v : ℂ → ℂ := fun z ↦ TauCeti.conjWirtingerDeriv u z 1
  have hu_c1 : ContDiff ℝ 1 u :=
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp complexToEuclidean.contDiff)).of_le (by simp)
  have hu_cpt : HasCompactSupport u :=
    (φ.hasCompactSupport.comp_homeomorph complexToEuclidean.toHomeomorph).comp_left
      Complex.ofReal_zero
  have hv_cont : Continuous v := by
    have hf := hu_c1.continuous_fderiv one_ne_zero; simp only [v, TauCeti.conjWirtingerDeriv_apply]
    exact ((hf.clm_apply continuous_const).add
      ((hf.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  have hv0 : ∀ z : ℂ, u =ᶠ[𝓝 z] (0 : ℂ → ℂ) → v z = 0 := fun z hu0 ↦ by
    change TauCeti.conjWirtingerDeriv u z 1 = 0
    rw [hu0.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply]; simp
  have hv_compl : ∀ z ∉ (Ω : Set ℂ), v z = 0 := fun z hz ↦ hv0 z <| by
    have hp : complexToEuclidean z ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      fun hmem ↦ hz (by simpa [mem_opensToEuclidean] using φ.tsupport_subset hmem)
    filter_upwards [complexToEuclidean.continuous.continuousAt.preimage_mem_nhds
      (notMem_tsupport_iff_eventuallyEq.mp hp)] with w hw
    have hφw : φ (complexToEuclidean w) = 0 := hw; simp only [u, hφw, Complex.ofReal_zero]; rfl
  have hv_cpt : HasCompactSupport v := hu_cpt.mono' fun z hz ↦ by
    by_contra hmem; exact hz (hv0 z (notMem_tsupport_iff_eventuallyEq.mp hmem))
  have hu_mem : MemLp u 2 (volume.restrict (Ω : Set ℂ)) :=
    hu_c1.continuous.memLp_of_hasCompactSupport hu_cpt
  have hv_mem : MemLp v 2 (volume.restrict (Ω : Set ℂ)) :=
    hv_cont.memLp_of_hasCompactSupport hv_cpt
  have hind : (Ω : Set ℂ).indicator v = v :=
    Set.indicator_eq_self.mpr fun z hz ↦ by_contra fun hzΩ ↦ hz (hv_compl z hzΩ)
  have hCv : cauchyTransformL2 Ω Ω.isOpen.measurableSet hΩ (hv_mem.toLp v) = hu_mem.toLp u :=
    Lp.ext <| by
      filter_upwards [cauchyTransformL2_toLp_apply_ae Ω.isOpen.measurableSet hΩ hv_mem,
        hu_mem.coeFn_toLp] with z hz hu_eq
      rw [hz, hu_eq, hind]; exact hu_cpt.cauchyTransform_conjWirtingerDeriv hu_c1 z
  have hsq : ‖hu_mem.toLp u‖ ^ 2 ≤
      ‖cauchyTransformL2 Ω Ω.isOpen.measurableSet hΩ‖ ^ 2 * ‖hv_mem.toLp v‖ ^ 2 := by
    have hle := hCv ▸ (cauchyTransformL2 Ω Ω.isOpen.measurableSet hΩ).le_opNorm (hv_mem.toLp v)
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hemb := complexToEuclidean.toMeasurableEquiv.measurableEmbedding
  have hu_norm : ‖hu_mem.toLp u‖ ^ 2 =
      ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume (opensToEuclidean Ω) 2 φ)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact (integral_congr_ae (hu_mem.coeFn_toLp.mono fun z hz ↦ by
        simp only [hz, u, Complex.norm_real])).trans <|
      ((mpToEuc Ω).integral_comp hemb (fun p ↦ ‖φ p‖ ^ 2)).trans <|
        integral_congr_ae ((TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono
          fun p hp ↦ by simp only [hp])
  have hv_norm : ‖hv_mem.toLp v‖ ^ 2 = (1 / 4 : ℝ) *
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (opensToEuclidean Ω) 2 φ)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      TauCeti.W1p.gradient_ofTestFunctionₗ]
    refine (integral_congr_ae (hv_mem.coeFn_toLp.mono fun z hz ↦ by
      simp only [hz]; exact norm_sq_conjWirtingerDeriv_ofReal_comp φ z)).trans ?_
    rw [integral_const_mul,
      (mpToEuc Ω).integral_comp hemb (fun p ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) p‖ ^ 2)]
    exact congrArg ((1 / 4 : ℝ) * ·) <| integral_congr_ae
      ((TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono fun _ hp ↦ by simp [hp])
  rw [hu_norm, hv_norm] at hsq; linarith

/-- Spectral lower bound $\lambda_1(\Omega)^{-1} \le \frac{1}{4}\|C_\Omega\|^2$ for every
nonempty bounded open planar set $\Omega \subset \mathbb{C}$ (`main.tex:105–114`). -/
theorem cauchyTransformL2_norm_sq_div_four_ge (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (hΩne : (Ω : Set ℂ).Nonempty) :
    (domainFirstDirichletEigenvalue Ω hΩ)⁻¹ ≤
      (1 / 4 : ℝ) * ‖cauchyTransformL2 Ω Ω.isOpen.measurableSet hΩ‖ ^ 2 := by
  set K : ℝ := (1 / 4 : ℝ) * ‖cauchyTransformL2 Ω Ω.isOpen.measurableSet hΩ‖ ^ 2
  have hclosed : IsClosed {w : eucW1p Ω |
      ‖TauCeti.W1p.valueL w‖ ^ 2 ≤ K * ‖TauCeti.W1p.gradientL w‖ ^ 2} :=
    isClosed_le ((continuous_pow 2).comp (continuous_norm.comp TauCeti.W1p.valueL.continuous))
      (continuous_const.mul
        ((continuous_pow 2).comp (continuous_norm.comp TauCeti.W1p.gradientL.continuous)))
  have hall : ∀ w : eucW1p0 Ω,
      ‖TauCeti.W1p.value (w : eucW1p Ω)‖ ^ 2 ≤ K * ‖TauCeti.W1p.gradient (w : eucW1p Ω)‖ ^ 2 :=
    fun w ↦ by
      simpa only [Set.mem_ofPred_eq, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply] using
        TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ by
          simpa only [Set.mem_ofPred_eq, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply]
            using testFunction_value_sq_le_cauchy_norm Ω hΩ φ) w.2
  have hK_pos : 0 < K := by
    obtain ⟨w₀, hw₀⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume)
      (Omega := opensToEuclidean Ω) (p := 2) (nonempty_opensToEuclidean hΩne)
    rcases eq_or_lt_of_le (show 0 ≤ K by positivity) with hK0 | hKpos
    · have := hall w₀; rw [← hK0, zero_mul] at this; linarith [sq_pos_of_pos (norm_pos_iff.mpr hw₀)]
    · exact hKpos
  have h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  have hmem : K⁻¹ ≤ TauCeti.PDE.firstDirichletEigenvalue h.choose h.choose_spec :=
    (TauCeti.PDE.isGreatest_firstDirichletEigenvalue h.choose h.choose_spec
      (energyFormH1_laplacian_symm Ω) (nonempty_opensToEuclidean hΩne)).2 fun w ↦ by
      rw [energyFormH1_laplacian_self]; exact (inv_mul_le_iff₀ hK_pos).mpr (hall w)
  rw [← domainFirstDirichletEigenvalue_eq Ω hΩ h.choose h.choose_spec] at hmem
  exact (inv_le_comm₀ (domainFirstDirichletEigenvalue_pos Ω hΩ hΩne) hK_pos).mpr hmem

/-- Equivalent operator-norm form $\lambda_1(\Omega)^{-1} \le \|\frac{1}{4} C_\Omega^* C_\Omega\|$
of the introduction proposition (`main.tex:105–114`). -/
theorem cauchyTransformL2_adjoint_comp_norm_ge (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (hΩne : (Ω : Set ℂ).Nonempty) :
    (domainFirstDirichletEigenvalue Ω hΩ)⁻¹ ≤
      ‖((1 / 4 : ℂ) • ((cauchyTransformL2 Ω Ω.isOpen.measurableSet hΩ).adjoint.comp
        (cauchyTransformL2 Ω Ω.isOpen.measurableSet hΩ)))‖ := by
  rw [cauchyTransformL2_adjoint_comp_norm_eq]; exact cauchyTransformL2_norm_sq_div_four_ge Ω hΩ hΩne

/-- Spectral lower bound $2 / \sqrt{\lambda_1(\Omega)} \le \|C_\Omega\|$ for every nonempty
bounded open planar set $\Omega \subset \mathbb{C}$ (`main.tex:98–103`). -/
theorem cauchyTransformL2_norm_ge_two_div_sqrt (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (hΩne : (Ω : Set ℂ).Nonempty) :
    2 / Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ) ≤
      ‖cauchyTransformL2 Ω Ω.isOpen.measurableSet hΩ‖ := by
  have hlam := domainFirstDirichletEigenvalue_pos Ω hΩ hΩne
  have hge := cauchyTransformL2_norm_sq_div_four_ge Ω hΩ hΩne
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [div_pow, Real.sq_sqrt hlam.le, div_eq_mul_inv]; linarith

/-! ### Part 2: The Dirichlet–Cauchy Operator and Its Exact $L^2$ Norm -/

private def toEucL2 (Ω : Opens ℂ) : DomainL2 Ω →L[ℂ] eucL2C Ω :=
  (Lp.compMeasurePreservingₗᵢ ℂ complexToEuclidean.symm (mpFromEuc Ω)).toContinuousLinearMap
private def fromEucL2 (Ω : Opens ℂ) : eucL2C Ω →L[ℂ] DomainL2 Ω :=
  (Lp.compMeasurePreservingₗᵢ ℂ complexToEuclidean (mpToEuc Ω)).toContinuousLinearMap
private def eucReL2 (Ω : Opens ℂ) : DomainL2 Ω →L[ℝ] eucL2R Ω :=
  (Complex.reCLM.compLpL 2 (volume.restrict (eucSet Ω))).comp ((toEucL2 Ω).restrictScalars ℝ)
private def eucImL2 (Ω : Opens ℂ) : DomainL2 Ω →L[ℝ] eucL2R Ω :=
  (Complex.imCLM.compLpL 2 (volume.restrict (eucSet Ω))).comp ((toEucL2 Ω).restrictScalars ℝ)

private lemma eucReL2_apply_ae (Ω : Opens ℂ) (g : DomainL2 Ω) :
    ∀ᵐ p ∂volume.restrict (eucSet Ω), eucReL2 Ω g p = (g (complexToEuclidean.symm p)).re := by
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (toEucL2 Ω g),
    Lp.coeFn_compMeasurePreserving g (mpFromEuc Ω)] with p hre hmp
  change (Complex.reCLM.compLpL 2 _ (toEucL2 Ω g)) p = _
  rw [hre, Complex.reCLM_apply]; exact congrArg Complex.re hmp

private lemma eucImL2_apply_ae (Ω : Opens ℂ) (g : DomainL2 Ω) :
    ∀ᵐ p ∂volume.restrict (eucSet Ω), eucImL2 Ω g p = (g (complexToEuclidean.symm p)).im := by
  filter_upwards [Complex.imCLM.coeFn_compLpL (p := 2) (toEucL2 Ω g),
    Lp.coeFn_compMeasurePreserving g (mpFromEuc Ω)] with p him hmp
  change (Complex.imCLM.compLpL 2 _ (toEucL2 Ω g)) p = _
  rw [him, Complex.imCLM_apply]; exact congrArg Complex.im hmp

private lemma eucReL2_smul (Ω : Opens ℂ) (c : ℂ) (g : DomainL2 Ω) :
    eucReL2 Ω (c • g) = c.re • eucReL2 Ω g - c.im • eucImL2 Ω g := Lp.ext <| by
  filter_upwards [eucReL2_apply_ae Ω (c • g), eucReL2_apply_ae Ω g, eucImL2_apply_ae Ω g,
    (mpFromEuc Ω).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g),
    Lp.coeFn_sub (c.re • eucReL2 Ω g) (c.im • eucImL2 Ω g),
    Lp.coeFn_smul c.re (eucReL2 Ω g), Lp.coeFn_smul c.im (eucImL2 Ω g)]
    with p h1 hr hi hsg hsub hs1 hs2
  have hsg' : (c • g) (complexToEuclidean.symm p) = c * g (complexToEuclidean.symm p) := hsg
  simp only [h1, hsg', hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, smul_eq_mul, hr, hi,
    Complex.mul_re]

private lemma eucImL2_smul (Ω : Opens ℂ) (c : ℂ) (g : DomainL2 Ω) :
    eucImL2 Ω (c • g) = c.im • eucReL2 Ω g + c.re • eucImL2 Ω g := Lp.ext <| by
  filter_upwards [eucImL2_apply_ae Ω (c • g), eucReL2_apply_ae Ω g, eucImL2_apply_ae Ω g,
    (mpFromEuc Ω).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g),
    Lp.coeFn_add (c.im • eucReL2 Ω g) (c.re • eucImL2 Ω g),
    Lp.coeFn_smul c.im (eucReL2 Ω g), Lp.coeFn_smul c.re (eucImL2 Ω g)]
    with p h1 hr hi hsg hadd hs1 hs2
  have hsg' : (c • g) (complexToEuclidean.symm p) = c * g (complexToEuclidean.symm p) := hsg
  simp only [h1, hsg', hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, smul_eq_mul, hr, hi,
    Complex.mul_im]; ring

private lemma norm_sq_eucReL2_add_eucImL2 (Ω : Opens ℂ) (g : DomainL2 Ω) :
    ‖eucReL2 Ω g‖ ^ 2 + ‖eucImL2 Ω g‖ ^ 2 = ‖g‖ ^ 2 := by
  have hto : ‖toEucL2 Ω g‖ = ‖g‖ := Lp.norm_compMeasurePreserving g (mpFromEuc Ω)
  rw [← hto, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← Lp.integral_norm_sq_eq_norm_sq, ← integral_add (Lp.memLp (eucReL2 Ω g)).norm.integrable_sq
      (Lp.memLp (eucImL2 Ω g)).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [eucReL2_apply_ae Ω g, eucImL2_apply_ae Ω g,
    Lp.coeFn_compMeasurePreserving g (mpFromEuc Ω)] with p hr hi hmp
  have hmp' : (toEucL2 Ω g) p = g (complexToEuclidean.symm p) := hmp
  simp only [hr, hi, hmp', Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]; ring

private def dirichletSol (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (f : eucL2R Ω) :
    eucW1p0 Ω :=
  let h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  TauCeti.PDE.weakSolutionDirichlet h.choose h.choose_spec f

private def dirichletSolOp (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ)) :
    eucL2R Ω →L[ℝ] eucL2R Ω :=
  let h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  TauCeti.PDE.dirichletSolutionOperator h.choose h.choose_spec

private lemma isWeakSolutionDirichlet_dirichletSol (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (f : eucL2R Ω) :
    TauCeti.PDE.IsWeakSolutionDirichlet lapA 0 0 f (dirichletSol Ω hΩ f) :=
  let h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet h.choose h.choose_spec f

private lemma eq_dirichletSol (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    {f : eucL2R Ω} {u : eucW1p0 Ω} (hu : TauCeti.PDE.IsWeakSolutionDirichlet lapA 0 0 f u) :
    u = dirichletSol Ω hΩ f :=
  let h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  TauCeti.PDE.eq_weakSolutionDirichlet h.choose h.choose_spec hu

private lemma dirichletSol_add (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (f g : eucL2R Ω) : dirichletSol Ω hΩ (f + g) = dirichletSol Ω hΩ f + dirichletSol Ω hΩ g := by
  symm; refine eq_dirichletSol Ω hΩ (isWeakSolutionDirichlet_laplacian_iff.mpr fun v ↦ ?_)
  have h1 := isWeakSolutionDirichlet_laplacian_iff.mp
    (isWeakSolutionDirichlet_dirichletSol Ω hΩ f) v
  have h2 := isWeakSolutionDirichlet_laplacian_iff.mp
    (isWeakSolutionDirichlet_dirichletSol Ω hΩ g) v
  change ⟪TauCeti.W1p.gradient ((dirichletSol Ω hΩ f : eucW1p Ω) +
    (dirichletSol Ω hΩ g : eucW1p Ω)), _⟫_ℝ = _
  rw [TauCeti.W1p.gradient_add, inner_add_left, h1, h2, inner_add_left]

private lemma dirichletSol_smul (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (a : ℝ) (f : eucL2R Ω) : dirichletSol Ω hΩ (a • f) = a • dirichletSol Ω hΩ f := by
  symm; refine eq_dirichletSol Ω hΩ (isWeakSolutionDirichlet_laplacian_iff.mpr fun v ↦ ?_)
  have h1 := isWeakSolutionDirichlet_laplacian_iff.mp
    (isWeakSolutionDirichlet_dirichletSol Ω hΩ f) v
  change ⟪TauCeti.W1p.gradient (a • (dirichletSol Ω hΩ f : eucW1p Ω)), _⟫_ℝ = _
  rw [gradient_smul, real_inner_smul_left, h1, real_inner_smul_left]

private lemma dirichletSol_zero (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ)) :
    dirichletSol Ω hΩ 0 = 0 := by
  have h := dirichletSol_smul Ω hΩ 0 0; rwa [zero_smul, zero_smul] at h

private lemma norm_gradient_dirichletSol_sq_le (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (f : eucL2R Ω) :
    ‖TauCeti.W1p.gradient (dirichletSol Ω hΩ f : eucW1p Ω)‖ ^ 2 ≤ ‖dirichletSolOp Ω hΩ‖ * ‖f‖ ^ 2 :=
  by
  have heq := isWeakSolutionDirichlet_laplacian_iff.mp
    (isWeakSolutionDirichlet_dirichletSol Ω hΩ f) (dirichletSol Ω hΩ f)
  rw [real_inner_self_eq_norm_sq] at heq
  have hval : TauCeti.W1p.value (dirichletSol Ω hΩ f : eucW1p Ω) = dirichletSolOp Ω hΩ f :=
    (TauCeti.PDE.dirichletSolutionOperator_apply _ _ f).symm
  calc ‖TauCeti.W1p.gradient (dirichletSol Ω hΩ f : eucW1p Ω)‖ ^ 2
      = ⟪f, dirichletSolOp Ω hΩ f⟫_ℝ := hval ▸ heq
    _ ≤ ‖f‖ * ‖dirichletSolOp Ω hΩ f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖dirichletSolOp Ω hΩ‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left ((dirichletSolOp Ω hΩ).le_opNorm f) (norm_nonneg f)
    _ = ‖dirichletSolOp Ω hΩ‖ * ‖f‖ ^ 2 := by ring

private lemma norm_gradient_dirichletSol_le (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (f : eucL2R Ω) :
    ‖TauCeti.W1p.gradient (dirichletSol Ω hΩ f : eucW1p Ω)‖ ≤
      Real.sqrt ‖dirichletSolOp Ω hΩ‖ * ‖f‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
    rw [mul_pow, Real.sq_sqrt (ContinuousLinearMap.opNorm_nonneg (dirichletSolOp Ω hΩ))]
    exact norm_gradient_dirichletSol_sq_le Ω hΩ f

private def dirichletGradL (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ)) :
    eucL2R Ω →L[ℝ] eucL2V Ω :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ TauCeti.W1p.gradient (dirichletSol Ω hΩ f : eucW1p Ω)
      map_add' := fun f₁ f₂ ↦ by rw [dirichletSol_add]; exact TauCeti.W1p.gradient_add _ _
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, dirichletSol_smul]; exact gradient_smul Ω a _ }
    (Real.sqrt ‖dirichletSolOp Ω hΩ‖) (norm_gradient_dirichletSol_le Ω hΩ)

private def dzVecCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))) -
    (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).comp (EuclideanSpace.proj (1 : Fin 2))))

private lemma dzVecCLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    dzVecCLM v = (1 / 2 : ℂ) * (((v 0 : ℝ) : ℂ) - Complex.I * ((v 1 : ℝ) : ℂ)) := by
  simp only [dzVecCLM, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    Complex.real_smul, EuclideanSpace.proj, PiLp.proj_apply]; push_cast; ring

private def dzLp (Ω : Opens ℂ) : eucL2V Ω →L[ℝ] eucL2C Ω :=
  dzVecCLM.compLpL 2 (volume.restrict (eucSet Ω))

private def dirichletCauchyEucL (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ)) :
    DomainL2 Ω →L[ℝ] eucL2C Ω :=
  ((dzLp Ω).comp ((dirichletGradL Ω hΩ).comp (eucReL2 Ω))) +
    Complex.I • ((dzLp Ω).comp ((dirichletGradL Ω hΩ).comp (eucImL2 Ω)))

/-- The **Dirichlet–Cauchy operator** $\mathcal{C}_\Omega : L^2(\Omega) \to L^2(\Omega)$ defined
by $\mathcal{C}_\Omega[g] = \partial_z u = \frac{1}{2}(\partial_x u - i \partial_y u)$, where
$u \in H^1_0(\Omega; \mathbb{C})$ is the unique weak solution of $-\Delta u = g$ in $\Omega$
(`eq:PoissonDirichlet`, `eq:DirichletCauchy`). -/
def dirichletCauchyOp (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ)) :
    DomainL2 Ω →L[ℂ] DomainL2 Ω where
  toFun := fun g ↦ fromEucL2 Ω (dirichletCauchyEucL Ω hΩ g)
  map_add' := fun _ _ ↦ by rw [map_add, map_add]
  map_smul' := fun c g ↦ by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    let L : eucL2R Ω →L[ℝ] eucL2C Ω := (dzLp Ω).comp (dirichletGradL Ω hΩ)
    have hEuc : ∀ f : DomainL2 Ω,
        dirichletCauchyEucL Ω hΩ f = L (eucReL2 Ω f) + Complex.I • L (eucImL2 Ω f) := fun _ ↦ rfl
    rw [hEuc, hEuc, eucReL2_smul, eucImL2_smul, map_sub, map_add, map_smul, map_smul, map_smul,
      map_smul]
    set A := L (eucReL2 Ω g); set B := L (eucImL2 Ω g)
    have hre : ∀ (r : ℝ) (x : eucL2C Ω), r • x = (r : ℂ) • x :=
      fun r x ↦ (Complex.coe_smul r x).symm
    rw [hre c.re A, hre c.im B, hre c.im A, hre c.re B]
    set a : ℂ := (c.re : ℂ); set b : ℂ := (c.im : ℂ)
    have hc : c = a + b * Complex.I := (Complex.re_add_im c).symm
    have hI2 : (a + b * Complex.I) * Complex.I = -b + a * Complex.I := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hc, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hI2]; module
  cont := (fromEucL2 Ω).continuous.comp (dirichletCauchyEucL Ω hΩ).continuous

private lemma dirichletCauchyEucL_apply_ae (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (g : DomainL2 Ω) : ∀ᵐ p ∂volume.restrict (eucSet Ω), dirichletCauchyEucL Ω hΩ g p =
      (1 / 2 : ℂ) * (((TauCeti.W1p.gradient (dirichletSol Ω hΩ (eucReL2 Ω g) : eucW1p Ω) p 0 +
        TauCeti.W1p.gradient (dirichletSol Ω hΩ (eucImL2 Ω g) : eucW1p Ω) p 1 : ℝ) : ℂ) +
      Complex.I * ((TauCeti.W1p.gradient (dirichletSol Ω hΩ (eucImL2 Ω g) : eucW1p Ω) p 0 -
        TauCeti.W1p.gradient (dirichletSol Ω hΩ (eucReL2 Ω g) : eucW1p Ω) p 1 : ℝ) : ℂ)) := by
  set GRe := TauCeti.W1p.gradient (dirichletSol Ω hΩ (eucReL2 Ω g) : eucW1p Ω)
  set GIm := TauCeti.W1p.gradient (dirichletSol Ω hΩ (eucImL2 Ω g) : eucW1p Ω)
  rw [show dirichletCauchyEucL Ω hΩ g = dzLp Ω GRe + Complex.I • dzLp Ω GIm by
    simp [dirichletCauchyEucL, dirichletGradL, GRe, GIm]]
  filter_upwards [Lp.coeFn_add (dzLp Ω GRe) (Complex.I • dzLp Ω GIm),
    Lp.coeFn_smul Complex.I (dzLp Ω GIm), dzVecCLM.coeFn_compLpL (p := 2) GRe,
    dzVecCLM.coeFn_compLpL (p := 2) GIm] with p hadd hsmul h1 h2
  have h1' : (dzLp Ω GRe) p = dzVecCLM (GRe p) := h1
  have h2' : (dzLp Ω GIm) p = dzVecCLM (GIm p) := h2
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1', h2', dzVecCLM_apply,
    dzVecCLM_apply]; apply Complex.ext <;> simp <;> ring

/-- Characterization of `dirichletCauchyOp Ω hΩ g` via the weak Dirichlet solutions `uRe, uIm` of
$-\Delta u_{\mathrm{re}} = \mathrm{Re}\,g$ and $-\Delta u_{\mathrm{im}} = \mathrm{Im}\,g$
(`eq:PoissonDirichlet`, `eq:DirichletCauchy`). -/
theorem dirichletCauchyOp_spec (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (g : DomainL2 Ω)
    {gRe gIm : Lp ℝ 2 (volume.restrict (opensToEuclidean Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hgRe : ∀ᵐ p ∂volume.restrict (opensToEuclidean Ω : Set (EuclideanSpace ℝ (Fin 2))),
      gRe p = (g (complexToEuclidean.symm p)).re)
    (hgIm : ∀ᵐ p ∂volume.restrict (opensToEuclidean Ω : Set (EuclideanSpace ℝ (Fin 2))),
      gIm p = (g (complexToEuclidean.symm p)).im)
    {uRe uIm : TauCeti.W1p0 volume (opensToEuclidean Ω) 2}
    (huRe : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
      gRe uRe)
    (huIm : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
      gIm uIm) : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), dirichletCauchyOp Ω hΩ g z = (1 / 2 : ℂ) *
      (((TauCeti.W1p.gradient (uRe : TauCeti.W1p volume (opensToEuclidean Ω) 2)
          (complexToEuclidean z) 0 +
        TauCeti.W1p.gradient (uIm : TauCeti.W1p volume (opensToEuclidean Ω) 2)
          (complexToEuclidean z) 1 : ℝ) : ℂ) +
      Complex.I * ((TauCeti.W1p.gradient (uIm : TauCeti.W1p volume (opensToEuclidean Ω) 2)
            (complexToEuclidean z) 0 -
          TauCeti.W1p.gradient (uRe : TauCeti.W1p volume (opensToEuclidean Ω) 2)
            (complexToEuclidean z) 1 : ℝ) : ℂ)) := by
  have hgRe_eq : gRe = eucReL2 Ω g := Lp.ext <| by
    filter_upwards [hgRe, eucReL2_apply_ae Ω g] with p h1 h2; exact h1.trans h2.symm
  have hgIm_eq : gIm = eucImL2 Ω g := Lp.ext <| by
    filter_upwards [hgIm, eucImL2_apply_ae Ω g] with p h1 h2; exact h1.trans h2.symm
  rw [eq_dirichletSol Ω hΩ (hgRe_eq ▸ huRe : TauCeti.PDE.IsWeakSolutionDirichlet lapA 0 0 _ uRe),
    eq_dirichletSol Ω hΩ (hgIm_eq ▸ huIm : TauCeti.PDE.IsWeakSolutionDirichlet lapA 0 0 _ uIm)]
  filter_upwards [Lp.coeFn_compMeasurePreserving (dirichletCauchyEucL Ω hΩ g) (mpToEuc Ω),
    (mpToEuc Ω).quasiMeasurePreserving.ae_eq_comp (dirichletCauchyEucL_apply_ae Ω hΩ g)]
    with z hmp heval; exact hmp.trans heval

private def rot90CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) -
    ((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

private lemma inner_rot90CLM (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, rot90CLM y⟫_ℝ = x 0 * y 1 - x 1 * y 0 := by
  simp only [rot90CLM, sub_apply, ContinuousLinearMap.smulRight_apply, inner_sub_right,
    inner_smul_right, EuclideanSpace.inner_single_right, EuclideanSpace.proj, PiLp.proj_apply,
    conj_trivial]; ring

private lemma integral_cross_gradient_testFunction (Ω : Opens ℂ)
    (φ ψ : 𝓓(opensToEuclidean Ω, ℝ)) :
    ∫ x in eucSet Ω,
      (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x 0 * ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x 1 -
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x 1 * ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x 0) =
      0 := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (φ x, ψ x)
  have hF_c2 : ContDiff ℝ 2 F := (φ.contDiff.prodMk ψ.contDiff).of_le (by simp)
  have hF_cpt : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact
    (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact) fun x hx ↦ by
      simp only [Function.mem_support, F, ne_eq, Prod.mk_eq_zero, not_and_or] at hx
      exact hx.elim (fun h ↦ Or.inl (subset_tsupport _ h)) (fun h ↦ Or.inr (subset_tsupport _ h))
  let b : LinearMap.BilinForm ℝ (ℝ × ℝ) := LinearMap.mk₂ ℝ (fun p q : ℝ × ℝ ↦ p.1 * q.2 - p.2 * q.1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  have hfderiv_e : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      fderiv ℝ F x (EuclideanSpace.single i 1) =
        (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x i, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x i) := by
    intro x i
    have hF' := ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt.prodMk
      ((ψ.contDiff.differentiable (by simp)) x).hasFDerivAt
    rw [hF'.fderiv, ContinuousLinearMap.prod_apply]
    exact Prod.ext
      (by rw [fderiv_testFunction_eq_inner φ x, EuclideanSpace.inner_single_right]; simp)
      (by rw [fderiv_testFunction_eq_inner ψ x, EuclideanSpace.inner_single_right]; simp)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x 0 * ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x 1 -
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x 1 * ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x 0 =
      b (fderiv ℝ F x (EuclideanSpace.single 0 1)) (fderiv ℝ F x (EuclideanSpace.single 1 1)) :=
    fun x ↦ by rw [hfderiv_e x 0, hfderiv_e x 1]; simp only [b, LinearMap.mk₂_apply]; ring
  simp_rw [hpt]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact TauCeti.integral_bilinForm_fderiv_apply_eq_zero_of_isAlt
      (fun _ ↦ by simp only [b, LinearMap.mk₂_apply]; ring) hF_c2 hF_cpt _ _
  · intro x hx; rw [← hpt x]
    have hφ0 : ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
      TauCeti.gradient_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
    simp [hφ0]

/-- Vanishing of the Jacobian cross-gradient integral for any $u, v \in H^1_0(\Omega)$. -/
theorem integral_cross_gradient_eq_zero (Ω : Opens ℂ)
    (u v : TauCeti.W1p0 volume (opensToEuclidean Ω) 2) :
    ∫ x in (opensToEuclidean Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume (opensToEuclidean Ω) 2) x 0 *
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (opensToEuclidean Ω) 2) x 1 -
      TauCeti.W1p.gradient (u : TauCeti.W1p volume (opensToEuclidean Ω) 2) x 1 *
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (opensToEuclidean Ω) 2) x 0) = 0 := by
  let U := opensToEuclidean Ω
  let JL : eucL2V Ω →L[ℝ] eucL2V Ω := rot90CLM.compLpL 2 (volume.restrict (eucSet Ω))
  have hinner : ∀ a b : eucW1p Ω,
      ⟪TauCeti.W1p.gradientL a, JL (TauCeti.W1p.gradientL b)⟫_ℝ = ∫ x in eucSet Ω,
        (TauCeti.W1p.gradient a x 0 * TauCeti.W1p.gradient b x 1 -
          TauCeti.W1p.gradient a x 1 * TauCeti.W1p.gradient b x 0) := fun a b ↦ by
    rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rot90CLM.coeFn_compLpL (p := 2) (TauCeti.W1p.gradient b)] with x hx
    have hx' : (JL (TauCeti.W1p.gradient b)) x = rot90CLM (TauCeti.W1p.gradient b x) := hx
    rw [hx', inner_rot90CLM]
  rw [← hinner u.1 v.1]
  have htest : ∀ φ ψ : 𝓓(U, ℝ),
      ⟪TauCeti.W1p.gradientL (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ),
        JL (TauCeti.W1p.gradientL (TauCeti.W1p.ofTestFunctionₗ volume U 2 ψ))⟫_ℝ = 0 := fun φ ψ ↦ by
    rw [hinner, TauCeti.W1p.gradient_ofTestFunctionₗ, TauCeti.W1p.gradient_ofTestFunctionₗ,
      integral_congr_ae (by
        filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
          TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ] with x hφ hψ
        rw [hφ, hψ])]
    exact integral_cross_gradient_testFunction Ω φ ψ
  have hright : ∀ φ : 𝓓(U, ℝ),
      ⟪TauCeti.W1p.gradientL (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ),
        JL (TauCeti.W1p.gradientL v.1)⟫_ℝ = 0 := fun φ ↦
    TauCeti.w1p0Submodule_subset_of_isClosed
      (s := {b : eucW1p Ω | ⟪TauCeti.W1p.gradientL (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ),
        JL (TauCeti.W1p.gradientL b)⟫_ℝ = 0})
      (isClosed_eq (continuous_const.inner (JL.continuous.comp TauCeti.W1p.gradientL.continuous))
        continuous_const) (htest φ) v.2
  exact TauCeti.w1p0Submodule_subset_of_isClosed
    (s := {a : eucW1p Ω | ⟪TauCeti.W1p.gradientL a, JL (TauCeti.W1p.gradientL v.1)⟫_ℝ = 0})
    (isClosed_eq (TauCeti.W1p.gradientL.continuous.inner continuous_const) continuous_const)
    hright u.2

private lemma norm_sq_dz_pair (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖(1 / 2 : ℂ) * (((x 0 + y 1 : ℝ) : ℂ) + Complex.I * ((y 0 - x 1 : ℝ) : ℂ))‖ ^ 2 =
      (1 / 4 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) + (1 / 2 : ℝ) * (x 0 * y 1 - x 1 * y 0) := by
  rw [norm_mul, mul_pow, show ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) by norm_num, Complex.sq_norm,
    Complex.normSq_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]; ring

private lemma norm_sq_dirichletCauchyOp_eq (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (g : DomainL2 Ω) :
    ‖dirichletCauchyOp Ω hΩ g‖ ^ 2 = (1 / 4 : ℝ) *
      (‖TauCeti.W1p.gradient (dirichletSol Ω hΩ (eucReL2 Ω g) : eucW1p Ω)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (dirichletSol Ω hΩ (eucImL2 Ω g) : eucW1p Ω)‖ ^ 2) := by
  set uRe := dirichletSol Ω hΩ (eucReL2 Ω g); set uIm := dirichletSol Ω hΩ (eucImL2 Ω g)
  set GRe := TauCeti.W1p.gradient (uRe : eucW1p Ω); set GIm := TauCeti.W1p.gradient (uIm : eucW1p Ω)
  have hfrom : ‖dirichletCauchyOp Ω hΩ g‖ = ‖dirichletCauchyEucL Ω hΩ g‖ :=
    Lp.norm_compMeasurePreserving (dirichletCauchyEucL Ω hΩ g) (mpToEuc Ω)
  rw [hfrom, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq GRe,
    ← Lp.integral_norm_sq_eq_norm_sq GIm]
  have hint_cross : Integrable (fun x ↦ GRe x 0 * GIm x 1 - GRe x 1 * GIm x 0)
      (volume.restrict (eucSet Ω)) :=
    (L2.integrable_inner GRe (rot90CLM.compLpL 2 (volume.restrict (eucSet Ω)) GIm)).congr <| by
      filter_upwards [rot90CLM.coeFn_compLpL (p := 2) GIm] with x hx
      have hx' : (rot90CLM.compLpL 2 (volume.restrict (eucSet Ω)) GIm) x = rot90CLM (GIm x) := hx
      rw [hx', inner_rot90CLM]
  have hint_sq : Integrable (fun x ↦ ‖GRe x‖ ^ 2 + ‖GIm x‖ ^ 2) (volume.restrict (eucSet Ω)) :=
    (Lp.memLp GRe).norm.integrable_sq.add (Lp.memLp GIm).norm.integrable_sq
  have hpt : ∀ᵐ p ∂volume.restrict (eucSet Ω),
      ‖dirichletCauchyEucL Ω hΩ g p‖ ^ 2 = (1 / 4 : ℝ) * (‖GRe p‖ ^ 2 + ‖GIm p‖ ^ 2) +
        (1 / 2 : ℝ) * (GRe p 0 * GIm p 1 - GRe p 1 * GIm p 0) := by
    filter_upwards [dirichletCauchyEucL_apply_ae Ω hΩ g] with p hp
    rw [hp]; exact norm_sq_dz_pair (GRe p) (GIm p)
  rw [integral_congr_ae hpt, integral_add (hint_sq.const_mul _) (hint_cross.const_mul _),
    integral_const_mul, integral_const_mul, integral_cross_gradient_eq_zero Ω uRe uIm, mul_zero,
    add_zero, integral_add (Lp.memLp GRe).norm.integrable_sq (Lp.memLp GIm).norm.integrable_sq]
private def ofRealEucL2 (Ω : Opens ℂ) (f : eucL2R Ω) : DomainL2 Ω :=
  fromEucL2 Ω (Complex.ofRealCLM.compLpL 2 (volume.restrict (eucSet Ω)) f)

private lemma ofRealEucL2_apply_ae (Ω : Opens ℂ) (f : eucL2R Ω) :
    ∀ᵐ p ∂volume.restrict (eucSet Ω), ofRealEucL2 Ω f (complexToEuclidean.symm p) = (f p : ℂ) := by
  filter_upwards [(mpFromEuc Ω).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving
        (Complex.ofRealCLM.compLpL 2 (volume.restrict (eucSet Ω)) f) (mpToEuc Ω)),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) f] with p hmp hof
  have h0 : ofRealEucL2 Ω f (complexToEuclidean.symm p) =
      (Complex.ofRealCLM.compLpL 2 (volume.restrict (eucSet Ω)) f)
        (complexToEuclidean (complexToEuclidean.symm p)) := hmp
  rw [complexToEuclidean.apply_symm_apply] at h0; rw [h0, hof, Complex.ofRealCLM_apply]

private lemma eucReL2_ofRealEucL2 (Ω : Opens ℂ) (f : eucL2R Ω) :
    eucReL2 Ω (ofRealEucL2 Ω f) = f := Lp.ext <| by
  filter_upwards [eucReL2_apply_ae Ω (ofRealEucL2 Ω f), ofRealEucL2_apply_ae Ω f] with p hre hev
  rw [hre, hev, Complex.ofReal_re]

private lemma eucImL2_ofRealEucL2 (Ω : Opens ℂ) (f : eucL2R Ω) :
    eucImL2 Ω (ofRealEucL2 Ω f) = 0 := Lp.ext <| by
  filter_upwards [eucImL2_apply_ae Ω (ofRealEucL2 Ω f), ofRealEucL2_apply_ae Ω f,
    Lp.coeFn_zero ℝ 2 (volume.restrict (eucSet Ω))] with p him hev hz
  rw [him, hev, hz, Pi.zero_apply, Complex.ofReal_im]

private lemma norm_ofRealEucL2 (Ω : Opens ℂ) (f : eucL2R Ω) : ‖ofRealEucL2 Ω f‖ = ‖f‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hsq := norm_sq_eucReL2_add_eucImL2 Ω (ofRealEucL2 Ω f)
    rw [eucReL2_ofRealEucL2, eucImL2_ofRealEucL2, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    exact hsq.symm

private lemma dirichletSol_of_eigenvec (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    {lam : ℝ} (hlam : 0 < lam) {u : eucW1p0 Ω}
    (hu : ∀ v : eucW1p0 Ω, TauCeti.PDE.energyFormH1 lapA 0 0 (u : eucW1p Ω) (v : eucW1p Ω) =
      lam * ⟪TauCeti.W1p.value (u : eucW1p Ω), TauCeti.W1p.value (v : eucW1p Ω)⟫_ℝ) :
    dirichletSol Ω hΩ (TauCeti.W1p.value (u : eucW1p Ω)) = lam⁻¹ • u := by
  symm; refine eq_dirichletSol Ω hΩ (isWeakSolutionDirichlet_laplacian_iff.mpr fun v ↦ ?_)
  have hv := hu v; rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at hv
  change ⟪TauCeti.W1p.gradient (lam⁻¹ • (u : eucW1p Ω)), _⟫_ℝ = _
  rw [gradient_smul, real_inner_smul_left, hv, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]

private lemma norm_dirichletCauchyOp_of_eigenvec (Ω : Opens ℂ) (hΩ : IsBounded (Ω : Set ℂ))
    {lam : ℝ} (hlam : 0 < lam) {u : eucW1p0 Ω} (hu_ne : u ≠ 0)
    (hu : ∀ v : eucW1p0 Ω, TauCeti.PDE.energyFormH1 lapA 0 0 (u : eucW1p Ω) (v : eucW1p Ω) =
      lam * ⟪TauCeti.W1p.value (u : eucW1p Ω), TauCeti.W1p.value (v : eucW1p Ω)⟫_ℝ) :
    1 / (2 * Real.sqrt lam) ≤ ‖dirichletCauchyOp Ω hΩ‖ := by
  set f : eucL2R Ω := TauCeti.W1p.value (u : eucW1p Ω)
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr fun hf0 ↦ hu_ne <| Subtype.ext <|
    TauCeti.W1p.ext_value (hf0.trans (by simp [← TauCeti.W1p.valueL_apply]))
  have hgrad : ‖TauCeti.W1p.gradient (u : eucW1p Ω)‖ ^ 2 = lam * ‖f‖ ^ 2 := by
    have huu := hu u; rwa [energyFormH1_laplacian_self, real_inner_self_eq_norm_sq] at huu
  have hCg : ‖dirichletCauchyOp Ω hΩ (ofRealEucL2 Ω f)‖ =
      1 / (2 * Real.sqrt lam) * ‖ofRealEucL2 Ω f‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [norm_sq_dirichletCauchyOp_eq Ω hΩ (ofRealEucL2 Ω f), eucReL2_ofRealEucL2,
        eucImL2_ofRealEucL2, dirichletSol_of_eigenvec Ω hΩ hlam hu, dirichletSol_zero,
        norm_ofRealEucL2]
      change (1 / 4 : ℝ) * (‖TauCeti.W1p.gradient (lam⁻¹ • (u : eucW1p Ω))‖ ^ 2 +
        ‖TauCeti.W1p.gradient (0 : eucW1p Ω)‖ ^ 2) = _
      rw [gradient_smul, gradient_zero, norm_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow, hgrad, mul_pow, div_pow, one_pow,
        mul_pow, Real.sq_sqrt hlam.le]; field_simp [hlam.ne']; ring
  have hle := (dirichletCauchyOp Ω hΩ).le_opNorm (ofRealEucL2 Ω f)
  rw [hCg] at hle; exact le_of_mul_le_mul_right hle (norm_ofRealEucL2 Ω f ▸ hf_pos)

private lemma norm_dirichletCauchyOp_le (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (hΩne : (Ω : Set ℂ).Nonempty) :
    ‖dirichletCauchyOp Ω hΩ‖ ≤ 1 / (2 * Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ)) := by
  have hlam := domainFirstDirichletEigenvalue_pos Ω hΩ hΩne
  have h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  have hSnorm : ‖dirichletSolOp Ω hΩ‖ = (domainFirstDirichletEigenvalue Ω hΩ)⁻¹ := by
    have hdef : domainFirstDirichletEigenvalue Ω hΩ = ‖dirichletSolOp Ω hΩ‖⁻¹ := by
      rw [domainFirstDirichletEigenvalue_eq Ω hΩ h.choose h.choose_spec,
        TauCeti.PDE.firstDirichletEigenvalue_def]; rfl
    rw [hdef, inv_inv]
  generalize domainFirstDirichletEigenvalue Ω hΩ = lam at hlam hSnorm ⊢
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [norm_sq_dirichletCauchyOp_eq Ω hΩ g]
  have h1 := norm_gradient_dirichletSol_sq_le Ω hΩ (eucReL2 Ω g)
  have h2 := norm_gradient_dirichletSol_sq_le Ω hΩ (eucImL2 Ω g)
  rw [hSnorm] at h1 h2
  have h3 : lam⁻¹ * ‖eucReL2 Ω g‖ ^ 2 + lam⁻¹ * ‖eucImL2 Ω g‖ ^ 2 = lam⁻¹ * ‖g‖ ^ 2 := by
    rw [← mul_add, norm_sq_eucReL2_add_eucImL2]
  have h4 : (1 / (2 * Real.sqrt lam) * ‖g‖) ^ 2 = (1 / 4 : ℝ) * (lam⁻¹ * ‖g‖ ^ 2) := by
    rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hlam.le]; field_simp [hlam.ne']; ring
  rw [h4]; linarith

/-- **Sharp $L^2$ norm of the Dirichlet–Cauchy operator**: on every nonempty bounded open planar
set $\Omega \subset \mathbb{C}$,
$\|\mathcal{C}_\Omega\|_{L^2(\Omega)\to L^2(\Omega)} = 1 / (2\sqrt{\lambda_1(\Omega)})$. -/
theorem norm_dirichletCauchyOp (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (hΩne : (Ω : Set ℂ).Nonempty) :
    ‖dirichletCauchyOp Ω hΩ‖ = 1 / (2 * Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ)) := by
  refine le_antisymm (norm_dirichletCauchyOp_le Ω hΩ hΩne) ?_
  have h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (isBounded_opensToEuclidean hΩ)
  have heig := TauCeti.PDE.isDirichletEigenvalue_first h.choose h.choose_spec
    (isBounded_opensToEuclidean hΩ) (energyFormH1_laplacian_symm Ω) (nonempty_opensToEuclidean hΩne)
  rw [← domainFirstDirichletEigenvalue_eq Ω hΩ h.choose h.choose_spec] at heig
  obtain ⟨u₁, hu₁_ne, hu₁_eq⟩ := (TauCeti.PDE.isDirichletEigenvalue_iff _).mp heig
  exact norm_dirichletCauchyOp_of_eigenvec Ω hΩ (domainFirstDirichletEigenvalue_pos Ω hΩ hΩne)
    hu₁_ne hu₁_eq

/-- The rescaled Dirichlet–Cauchy operator $(-4)\mathcal{C}_\Omega$ for $u_{z\bar z} = g$
(`thm:KalajNorm`, `rem:Normalization`). -/
def normalizedDirichletCauchyOp (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ)) :
    DomainL2 Ω →L[ℂ] DomainL2 Ω := (-4 : ℂ) • dirichletCauchyOp Ω hΩ

/-- Unfolding formula for `normalizedDirichletCauchyOp`. -/
lemma normalizedDirichletCauchyOp_def (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ)) :
    normalizedDirichletCauchyOp Ω hΩ = (-4 : ℂ) • dirichletCauchyOp Ω hΩ := by rfl

/-- Exact norm scaling law for scalar multiples of `dirichletCauchyOp` (`rem:Normalization`). -/
theorem norm_smul_dirichletCauchyOp (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (hΩne : (Ω : Set ℂ).Nonempty) (c : ℂ) :
    ‖c • dirichletCauchyOp Ω hΩ‖ =
      ‖c‖ / (2 * Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ)) := by
  rw [norm_smul, norm_dirichletCauchyOp Ω hΩ hΩne, mul_one_div]

/-- Sharp norm $\|(-4)\mathcal{C}_\Omega\| = 2/\sqrt{\lambda_1(\Omega)}$ under the
$u_{z\bar z} = g$ convention (`eq:KalajNorm`, `rem:Normalization`). -/
theorem norm_normalizedDirichletCauchyOp (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (hΩne : (Ω : Set ℂ).Nonempty) :
    ‖normalizedDirichletCauchyOp Ω hΩ‖ = 2 / Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ) := by
  rw [normalizedDirichletCauchyOp_def, norm_smul_dirichletCauchyOp Ω hΩ hΩne (-4 : ℂ),
    show ‖(-4 : ℂ)‖ = (4 : ℝ) by norm_num]; ring

/-- Disproof of the literal `eq:KalajNorm` formula under `eq:PoissonDirichlet` ($-\Delta u = g$)
and `eq:DirichletCauchy` ($\partial_z = \frac{1}{2}(\partial_x - i\partial_y)$). -/
theorem norm_dirichletCauchyOp_ne_two_div_sqrt (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (hΩne : (Ω : Set ℂ).Nonempty) :
    ‖dirichletCauchyOp Ω hΩ‖ ≠ 2 / Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ) := by
  rw [norm_dirichletCauchyOp Ω hΩ hΩne]
  have hs := (Real.sqrt_pos.mpr (domainFirstDirichletEigenvalue_pos Ω hΩ hΩne)).ne'
  intro heq; have h1 := congrArg (· * (2 * Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ))) heq
  field_simp [hs] at h1; norm_num at h1

/-- Normalization corollary for $2\partial_z u$ (`c = 2`, `rem:Normalization`). -/
theorem norm_two_smul_dirichletCauchyOp (Ω : Opens ℂ) (hΩ : Bornology.IsBounded (Ω : Set ℂ))
    (hΩne : (Ω : Set ℂ).Nonempty) :
    ‖(2 : ℂ) • dirichletCauchyOp Ω hΩ‖ = 1 / Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ) := by
  rw [norm_smul_dirichletCauchyOp Ω hΩ hΩne (2 : ℂ), show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]; ring

/-- Normalization corollary for the Kalaj (2012, IEOT) constant (`c = √2`, `rem:Normalization`). -/
theorem norm_sqrt_two_smul_dirichletCauchyOp (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (hΩne : (Ω : Set ℂ).Nonempty) :
    ‖(Real.sqrt 2 : ℂ) • dirichletCauchyOp Ω hΩ‖ =
      1 / (Real.sqrt 2 * Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ)) := by
  rw [norm_smul_dirichletCauchyOp Ω hΩ hΩne (Real.sqrt 2 : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hslam := (Real.sqrt_pos.mpr (domainFirstDirichletEigenvalue_pos Ω hΩ hΩne)).ne'
  field_simp [hs2, hslam]; rw [Real.sq_sqrt (by norm_num)]

/-- Normalization corollary for $c = -4$ (`rem:Normalization`). -/
theorem norm_neg_four_smul_dirichletCauchyOp (Ω : Opens ℂ)
    (hΩ : Bornology.IsBounded (Ω : Set ℂ)) (hΩne : (Ω : Set ℂ).Nonempty) :
    ‖(-4 : ℂ) • dirichletCauchyOp Ω hΩ‖ = 2 / Real.sqrt (domainFirstDirichletEigenvalue Ω hΩ) :=
  norm_normalizedDirichletCauchyOp Ω hΩ hΩne

end Papers.arxiv_2602_13734

end
