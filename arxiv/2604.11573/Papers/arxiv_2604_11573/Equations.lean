module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, Saurav
   Samantaray, "Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
   Anelastic Limit of the Isentropic Euler Equations with Gravity", arXiv:2604.11573,
   https://arxiv.org/abs/2604.11573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Compressible Isentropic Euler System with Gravity and Anelastic Scaling

Governing equations, isentropic equation of state, hydrostatic equilibrium density, linearized
hydrostatic balance, penalized momentum reformulation, anelastic incompressible limit system, and
well-prepared / ill-prepared multi-scale initial data decompositions on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2604_11573.divergence`, `Papers.arxiv_2604_11573.tensorDivergence`,
  `Papers.arxiv_2604_11573.divergence_gradient_eq_laplacian`,
  `Papers.arxiv_2604_11573.integral_divergence_box_eq_zero`,
  `Papers.arxiv_2604_11573.eq_const_of_gradient_eq_zero_on_box`,
  `Papers.arxiv_2604_11573.integral_pos_of_pos_on_box`.
- `Papers.arxiv_2604_11573.isentropicPressure`,
  `Papers.arxiv_2604_11573.isentropicPressureDeriv`,
  `Papers.arxiv_2604_11573.isentropicPressure_asymptotic_expansion`.
- `Papers.arxiv_2604_11573.anelasticEquilibriumDensity`,
  `Papers.arxiv_2604_11573.IsHydrostaticBalance`,
  `Papers.arxiv_2604_11573.IsLinearHydrostaticBalance`,
  `Papers.arxiv_2604_11573.anelasticEquilibriumDensity_isHydrostaticBalance`,
  `Papers.arxiv_2604_11573.anelasticEquilibriumDensity_isLinearHydrostaticBalance`,
  `Papers.arxiv_2604_11573.eq_const_mul_of_isLinearHydrostaticBalance`.
- `Papers.arxiv_2604_11573.IsCompressibleIsentropicEuler`,
  `Papers.arxiv_2604_11573.IsPenalizedCompressibleEuler`,
  `Papers.arxiv_2604_11573.isCompressibleIsentropicEuler_iff_penalized`,
  `Papers.arxiv_2604_11573.IsAnelasticIncompressibleLimit`.
- `Papers.arxiv_2604_11573.IsWellPrepared`, `Papers.arxiv_2604_11573.IsIllPrepared`.

## Source correspondence

- `ex_article.tex`:
  - `\label{eq:iseuler_mass_ane}`, `\label{eq:iseuler_mom_ane}`: `IsCompressibleIsentropicEuler`.
  - `\label{eq:EOS}`: `isentropicPressure`, `isentropicPressureDeriv`.
  - `\label{eq:hydro_bal_an}`, `\label{eq:rho_eq}`: `IsHydrostaticBalance`,
    `anelasticEquilibriumDensity`, `anelasticEquilibriumDensity_isHydrostaticBalance`.
  - `\label{eq:ane_lim_div}`, `\label{eq:ane_lim_mom}`: `IsAnelasticIncompressibleLimit`.
  - `\label{def:wellprep_id}`: `IsWellPrepared`.
  - `\label{def:illprep_id}`: `IsIllPrepared`.
  - `\label{eq:hydro_bal_lin}`, `\label{eq:lin_hydrobal}`: `IsLinearHydrostaticBalance`,
    `anelasticEquilibriumDensity_isLinearHydrostaticBalance`,
    `eq_const_mul_of_isLinearHydrostaticBalance`, `isCompressibleIsentropicEuler_iff_penalized`.
-/

public section

namespace Papers.arxiv_2604_11573

open InnerProductSpace MeasureTheory Filter Set
open scoped Gradient Laplacian Topology

/-! ### Spatial Differential Operators on `EuclideanSpace ℝ (Fin d)` -/

section VectorCalculus

variable {d : ℕ}

/-- Spatial divergence $\nabla \cdot \mathbf{q}(x) = \sum_{i=1}^d \partial_{x_i} q_i(x)$ of a
vector field $\mathbf{q} : \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d) \to
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
@[expose] noncomputable def divergence
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ (q y).ofLp i) x (EuclideanSpace.single i 1)

lemma divergence_def
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divergence q x =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ (q y).ofLp i) x (EuclideanSpace.single i 1) := rfl

lemma divergence_apply
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divergence q x =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ (q y).ofLp i) x (EuclideanSpace.single i 1) := rfl

/-- Divergence of the zero vector field vanishes everywhere. -/
@[simp, grind =]
theorem divergence_zero (x : EuclideanSpace ℝ (Fin d)) :
    divergence (fun _ ↦ 0) x = 0 := by
  simp [divergence]

/-- Linearity of `divergence` under addition of differentiable vector fields. -/
theorem divergence_add
    {q₁ q₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hq₁ : DifferentiableAt ℝ q₁ x) (hq₂ : DifferentiableAt ℝ q₂ x) :
    divergence (fun y ↦ q₁ y + q₂ y) x = divergence q₁ x + divergence q₂ x := by
  simp only [divergence, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (q₁ y).ofLp i) x :=
    show DifferentiableAt ℝ ((EuclideanSpace.proj i) ∘ q₁) x from
      (EuclideanSpace.proj i).differentiableAt.comp x hq₁
  have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (q₂ y).ofLp i) x :=
    show DifferentiableAt ℝ ((EuclideanSpace.proj i) ∘ q₂) x from
      (EuclideanSpace.proj i).differentiableAt.comp x hq₂
  change fderiv ℝ ((fun y ↦ (q₁ y).ofLp i) + (fun y ↦ (q₂ y).ofLp i)) x _ = _
  rw [fderiv_add h1 h2, add_apply]

/-- Linearity of `divergence` under subtraction of differentiable vector fields. -/
theorem divergence_sub
    {q₁ q₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hq₁ : DifferentiableAt ℝ q₁ x) (hq₂ : DifferentiableAt ℝ q₂ x) :
    divergence (fun y ↦ q₁ y - q₂ y) x = divergence q₁ x - divergence q₂ x := by
  simp only [divergence, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (q₁ y).ofLp i) x :=
    show DifferentiableAt ℝ ((EuclideanSpace.proj i) ∘ q₁) x from
      (EuclideanSpace.proj i).differentiableAt.comp x hq₁
  have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (q₂ y).ofLp i) x :=
    show DifferentiableAt ℝ ((EuclideanSpace.proj i) ∘ q₂) x from
      (EuclideanSpace.proj i).differentiableAt.comp x hq₂
  change fderiv ℝ ((fun y ↦ (q₁ y).ofLp i) - (fun y ↦ (q₂ y).ofLp i)) x _ = _
  rw [fderiv_sub h1 h2, sub_apply]

/-- Homogeneity of `divergence` under constant scalar multiplication. -/
theorem divergence_const_smul (c : ℝ)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hq : DifferentiableAt ℝ q x) :
    divergence (fun y ↦ c • q y) x = c * divergence q x := by
  simp only [divergence, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (q y).ofLp i) x :=
    show DifferentiableAt ℝ ((EuclideanSpace.proj i) ∘ q) x from
      (EuclideanSpace.proj i).differentiableAt.comp x hq
  change fderiv ℝ (c • fun y ↦ (q y).ofLp i) x _ = _
  rw [fderiv_const_smul h1 c, smul_apply, smul_eq_mul]

/-- Convective momentum tensor divergence $\nabla \cdot (\rho \mathbf{u} \otimes \mathbf{u})$,
whose $j$-th component is $\sum_{i=1}^d \partial_{x_i}(\rho u_i u_j)$. -/
@[expose] noncomputable def tensorDivergence
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    divergence (fun y ↦ (ρ y * (u y).ofLp j) • u y) x

lemma tensorDivergence_def
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorDivergence ρ u x = WithLp.toLp 2 fun j : Fin d ↦
      divergence (fun y ↦ (ρ y * (u y).ofLp j) • u y) x := rfl

@[simp, grind =]
lemma tensorDivergence_apply
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (tensorDivergence ρ u x).ofLp j =
      divergence (fun y ↦ (ρ y * (u y).ofLp j) • u y) x := rfl

/-- On `EuclideanSpace ℝ (Fin d)`, the divergence of the gradient of a $C^2$ scalar function
equals its Laplacian: $\nabla \cdot (\nabla f)(x) = \Delta f(x)$. -/
theorem divergence_gradient_eq_laplacian
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) :
    divergence (∇ f) x = (Δ f) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (v := EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [divergence]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : (EuclideanSpace.basisFun (Fin d) ℝ) i = EuclideanSpace.single i 1 :=
    EuclideanSpace.basisFun_apply (ι := Fin d) (𝕜 := ℝ) i
  rw [he]
  have hgrad_diff : DifferentiableAt ℝ (∇ f) x := by
    have h1 : ContDiffAt ℝ 1 (∇ f) x := hf.gradient_right (by norm_num)
    exact h1.differentiableAt one_ne_zero
  have hcomp :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (∇ f y).ofLp i) x (EuclideanSpace.single i 1) =
        ⟪fderiv ℝ (∇ f) x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
    have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) (∇ f x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hchain := hproj.comp x hgrad_diff.hasFDerivAt
    change fderiv ℝ ((fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) ∘ ∇ f) x
      (EuclideanSpace.single i 1) = _
    rw [hchain.fderiv, ContinuousLinearMap.comp_apply]
    symm
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    rfl
  rw [hcomp]
  have hhess :
      ⟪fderiv ℝ (∇ f) x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    have hdual : ∀ y, ⟪∇ f y, EuclideanSpace.single i 1⟫_ℝ =
        fderiv ℝ f y (EuclideanSpace.single i 1) := fun _ ↦ toDual_symm_apply
    have h0 : x + (0 : ℝ) • EuclideanSpace.single i 1 = x := by simp
    have hderiv_inner :
        HasDerivAt (fun t : ℝ ↦ ⟪∇ f (x + t • EuclideanSpace.single i 1),
          EuclideanSpace.single i 1⟫_ℝ)
          ⟪fderiv ℝ (∇ f) x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1) |>.const_add x
      have hgrad0 : HasFDerivAt (∇ f) (fderiv ℝ (∇ f) x)
          (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
        rw [h0]
        exact hgrad_diff.hasFDerivAt
      have h1 := hgrad0.comp_hasDerivAt 0 hline
      have hlin_inner : HasFDerivAt
          (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, EuclideanSpace.single i 1⟫_ℝ)
          (toDual ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single i 1))
          (∇ f (x + (0 : ℝ) • EuclideanSpace.single i 1)) := by
        convert (toDual ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single i 1)).hasFDerivAt
          using 1
        ext v
        exact real_inner_comm _ _
      refine (hlin_inner.comp_hasDerivAt 0 h1).congr_deriv ?_
      change ⟪EuclideanSpace.single i 1, (fderiv ℝ (∇ f) x) (EuclideanSpace.single i 1)⟫_ℝ = _
      exact real_inner_comm _ _
    have hderiv_fd :
        HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1))
          (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) 0 := by
      have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
        (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      have hf2_0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x)
          (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
        rw [h0]
        exact hf2.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1) |>.const_add x
      have h1 := hf2_0.comp_hasDerivAt 0 hline
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp_hasDerivAt
        0 h1
    simp_rw [hdual] at hderiv_inner
    exact hderiv_inner.unique hderiv_fd
  rw [hhess, iteratedFDeriv_two_apply]
  rfl

/-- Box divergence theorem on a rectangular domain $\Omega = \prod_{i=1}^{n+1} [a_i, b_i]$:
if $\mathbf{q}$ is $C^1$ on an open neighborhood of $\Omega$ and satisfies either periodic or
no-flux boundary conditions on the faces of $\Omega$, then
$\int_\Omega \nabla \cdot \mathbf{q}(x)\,dx = 0$. -/
theorem integral_divergence_box_eq_zero {n : ℕ}
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {q : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, ContDiffAt ℝ 1 q x)
    (hbc : (∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
        (q (WithLp.toLp 2 (Fin.insertNth i (b i) y))).ofLp i =
          (q (WithLp.toLp 2 (Fin.insertNth i (a i) y))).ofLp i) ∨
      (∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
        (q (WithLp.toLp 2 (Fin.insertNth i (b i) y))).ofLp i = 0 ∧
        (q (WithLp.toLp 2 (Fin.insertNth i (a i) y))).ofLp i = 0)) :
    (∫ x in Set.Icc a b, divergence q (WithLp.toLp 2 x)) = 0 := by
  let toLpCLM : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ofLpCLM : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ (q (WithLp.toLp 2 x)).ofLp
  let f' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    fun x ↦ ofLpCLM.comp ((fderiv ℝ q (WithLp.toLp 2 x)).comp toLpCLM)
  have hf_diff : ∀ x ∈ Set.Icc a b, HasFDerivAt f (f' x) x := by
    intro x hx
    have hq_diff : DifferentiableAt ℝ q (WithLp.toLp 2 x) :=
      (hq (WithLp.toLp 2 x) ⟨x, hx, rfl⟩).differentiableAt one_ne_zero
    exact (ofLpCLM.hasFDerivAt.comp (WithLp.toLp 2 x) hq_diff.hasFDerivAt).comp x
      toLpCLM.hasFDerivAt
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx ↦ (hf_diff x hx).continuousAt.continuousWithinAt
  have hfd : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ (∅ : Set (Fin (n + 1) → ℝ)),
      HasFDerivAt f (f' x) x := by
    intro x hx
    rw [Set.sdiff_empty] at hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hx
    exact hf_diff x ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2.le⟩
  have hsingle : ∀ i : Fin (n + 1), toLpCLM (Pi.single i 1) = EuclideanSpace.single i 1 := by
    intro i
    ext j
    simp [toLpCLM, EuclideanSpace.single]
  have hdiv_eq : ∀ x ∈ Set.Icc a b,
      ∑ i : Fin (n + 1), f' x (Pi.single i 1) i = divergence q (WithLp.toLp 2 x) := by
    intro x hx
    have hq_diff : DifferentiableAt ℝ q (WithLp.toLp 2 x) :=
      (hq (WithLp.toLp 2 x) ⟨x, hx, rfl⟩).differentiableAt one_ne_zero
    simp only [f', divergence, ContinuousLinearMap.comp_apply, hsingle]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hproj_diff : HasFDerivAt ((ContinuousLinearMap.proj (R := ℝ) i) ∘ (ofLpCLM ∘ q))
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ofLpCLM.comp (fderiv ℝ q (WithLp.toLp 2 x)))) (WithLp.toLp 2 x) :=
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp _
        (ofLpCLM.hasFDerivAt.comp _ hq_diff.hasFDerivAt)
    have hproj_fn : ((ContinuousLinearMap.proj (R := ℝ) i) ∘ (ofLpCLM ∘ q)) =
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ (q y).ofLp i) := rfl
    rw [hproj_fn] at hproj_diff
    rw [hproj_diff.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
  have hint : IntegrableOn (fun x ↦ ∑ i, f' x (Pi.single i 1) i) (Set.Icc a b) := by
    have hcont_sum : ContinuousOn (fun x ↦ ∑ i, f' x (Pi.single i 1) i) (Set.Icc a b) := by
      intro x hx
      have hq1 : ContDiffAt ℝ 1 q (WithLp.toLp 2 x) := hq (WithLp.toLp 2 x) ⟨x, hx, rfl⟩
      have hfd1 : ContinuousAt (fderiv ℝ q) (WithLp.toLp 2 x) := hq1.continuousAt_fderiv one_ne_zero
      have hterm : ∀ i : Fin (n + 1),
          ContinuousAt (fun z : Fin (n + 1) → ℝ ↦ f' z (Pi.single i 1) i) x := by
        intro i
        have h1 : ContinuousAt (fun z : Fin (n + 1) → ℝ ↦ fderiv ℝ q (WithLp.toLp 2 z)) x :=
          hfd1.comp toLpCLM.continuous.continuousAt
        have h2 : ContinuousAt
            (fun z : Fin (n + 1) → ℝ ↦ fderiv ℝ q (WithLp.toLp 2 z) (toLpCLM (Pi.single i 1))) x :=
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (toLpCLM (Pi.single i 1))).continuous.continuousAt.comp h1
        exact ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
          ofLpCLM.continuous).continuousAt.comp h2
      have hsum : ContinuousAt (fun z : Fin (n + 1) → ℝ ↦ ∑ i, f' z (Pi.single i 1) i) x := by
        induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
        | empty => exact continuousAt_const
        | @insert a' s' ha' ih =>
            simp_rw [Finset.sum_insert ha']
            exact (hterm a').add ih
      exact hsum.continuousWithinAt
    exact hcont_sum.integrableOn_compact isCompact_Icc
  have hdiv_thm := integral_divergence_of_hasFDerivAt_off_countable a b hle f f' ∅
    countable_empty hfc hfd hint
  have hae : ∀ᵐ x ∂volume, x ∈ Set.Icc a b →
      ∑ i : Fin (n + 1), f' x (Pi.single i 1) i = divergence q (WithLp.toLp 2 x) :=
    Filter.Eventually.of_forall fun x hx ↦ hdiv_eq x hx
  rw [← setIntegral_congr_ae measurableSet_Icc hae, hdiv_thm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases hbc with hper | hnoflux
  · have heq_face : (fun x ↦ f (Fin.insertNth i (b i) x) i) =
        (fun x ↦ f (Fin.insertNth i (a i) x) i) := by
      ext x
      exact hper i x
    rw [heq_face, sub_self]
  · have hb_zero : (fun x ↦ f (Fin.insertNth i (b i) x) i) = 0 := by
      ext x
      exact (hnoflux i x).1
    have ha_zero : (fun x ↦ f (Fin.insertNth i (a i) x) i) = 0 := by
      ext x
      exact (hnoflux i x).2
    rw [hb_zero, ha_zero, sub_self]

/-- On a convex rectangular box $\Omega = \prod_{i=1}^d [a_i, b_i]$, if $g$ is differentiable at
every point of $\Omega$ and $\nabla g(x) = 0$ on $\Omega$, then $g$ is constant on $\Omega$. -/
theorem eq_const_of_gradient_eq_zero_on_box
    {a b : Fin d → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ g x)
    (hg_grad : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, ∇ g x = 0) :
    ∃ K : ℝ, ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, g x = K := by
  let toLpLM : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  have hconv : Convex ℝ (WithLp.toLp 2 '' Set.Icc a b) := by
    have : (WithLp.toLp 2 '' Set.Icc a b) = toLpLM '' Set.Icc a b := rfl
    rw [this]
    exact (convex_Icc a b).linear_image toLpLM
  rcases Set.eq_empty_or_nonempty (WithLp.toLp 2 '' Set.Icc a b) with hemp | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx ↦ by rw [hemp] at hx; exact False.elim hx⟩
  · refine ⟨g x₀, fun x hx ↦ ?_⟩
    let toLpCLE : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
    let seg : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ WithLp.toLp 2 (fun j ↦ (1 - t) * x₀.ofLp j + t * x.ofLp j)
    have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ WithLp.toLp 2 '' Set.Icc a b := by
      intro t ht
      rcases hx₀ with ⟨u₀, hu₀, rfl⟩
      rcases hx with ⟨u, hu, rfl⟩
      refine ⟨fun j ↦ (1 - t) * u₀ j + t * u j, ?_, rfl⟩
      exact (convex_Icc a b) hu₀ hu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hseg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (g ∘ seg) 0 t := by
      intro t ht
      have hcoord : ∀ j : Fin d,
          HasDerivAt (fun s : ℝ ↦ (1 - s) * x₀.ofLp j + s * x.ofLp j)
            (x.ofLp j - x₀.ofLp j) t := by
        intro j
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * x₀.ofLp j) ((-1) * x₀.ofLp j) t :=
          ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const (x₀.ofLp j)
        have h2 : HasDerivAt (fun s : ℝ ↦ s * x.ofLp j) (1 * x.ofLp j) t :=
          (hasDerivAt_id t).mul_const (x.ofLp j)
        exact (h1.add h2).congr_deriv (by ring)
      have hpi : HasDerivAt (fun s : ℝ ↦ fun j ↦ (1 - s) * x₀.ofLp j + s * x.ofLp j)
          (fun j ↦ x.ofLp j - x₀.ofLp j) t :=
        (((hasFDerivAt_pi (𝕜 := ℝ)).mpr fun j ↦
          (hcoord j).hasFDerivAt (𝕜 := ℝ)).hasDerivAt).congr_deriv
          (by ext j; simp only [ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul])
      have hg_at : HasFDerivAt (𝕜 := ℝ) g 0 (seg t) := by
        have hfd0 : fderiv ℝ g (seg t) = 0 :=
          (TauCeti.gradient_eq_zero_iff (𝕜 := ℝ)).mp (hg_grad (seg t) (hseg_mem t ht))
        rw [← hfd0]
        exact (hg_diff (seg t) (hseg_mem t ht)).hasFDerivAt
      have hseg_at : HasDerivAt seg (toLpCLE (fun j ↦ x.ofLp j - x₀.ofLp j)) t :=
        (toLpCLE.hasFDerivAt (𝕜 := ℝ)).comp_hasDerivAt t hpi
      exact (hg_at.comp_hasDerivAt t hseg_at).congr_deriv rfl
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hseg_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht)
          (hseg_deriv t ht).differentiableAt, (hseg_deriv t ht).hasFDerivAt.fderiv,
          ContinuousLinearMap.toSpanSingleton_zero])
      (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
    have hseg1 : seg 1 = x := by
      ext j
      simp [seg]
    have hseg0 : seg 0 = x₀ := by
      ext j
      simp [seg]
    simp only [Function.comp_apply, hseg1, hseg0] at hconst
    exact hconst

/-- On a non-degenerate rectangular box $\Omega = \prod_{i=1}^d [a_i, b_i]$ with $a_i < b_i$,
any continuous strictly positive scalar field has strictly positive integral over $\Omega$. -/
theorem integral_pos_of_pos_on_box
    {a b : Fin d → ℝ} (hlt : ∀ i, a i < b i)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : ContinuousOn ρ (WithLp.toLp 2 '' Set.Icc a b))
    (hpos : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, 0 < ρ x) :
    0 < ∫ x in Set.Icc a b, ρ (WithLp.toLp 2 x) := by
  let eL : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  have hcomp : ContinuousOn (fun x : Fin d → ℝ ↦ ρ (WithLp.toLp 2 x)) (Set.Icc a b) :=
    hcont.comp eL.continuous.continuousOn fun x hx ↦ ⟨x, hx, rfl⟩
  have hint : IntegrableOn (fun x ↦ ρ (WithLp.toLp 2 x)) (Set.Icc a b) :=
    hcomp.integrableOn_compact isCompact_Icc
  have hvol : 0 < volume (Set.Icc a b) := by
    rw [Real.volume_Icc_pi, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlt i))).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun x hx ↦ (hpos _ ⟨x, hx, rfl⟩).le) hint]
  have hsub : Set.Icc a b ⊆ Function.support (fun x ↦ ρ (WithLp.toLp 2 x)) ∩ Set.Icc a b := by
    intro x hx
    exact ⟨Function.mem_support.mpr (hpos _ ⟨x, hx, rfl⟩).ne', hx⟩
  exact lt_of_lt_of_le hvol (measure_mono hsub)

end VectorCalculus

/-! ### Isentropic Equation of State and Hydrostatic Equilibrium -/

section EquationOfState

/-- Isentropic power-law equation of state $p = P(\rho) = \rho^\gamma$. -/
@[expose] noncomputable def isentropicPressure (γ ρ : ℝ) : ℝ := ρ ^ γ

lemma isentropicPressure_def (γ ρ : ℝ) : isentropicPressure γ ρ = ρ ^ γ := rfl

@[simp, grind =]
lemma isentropicPressure_apply (γ ρ : ℝ) : isentropicPressure γ ρ = ρ ^ γ := rfl

/-- Derivative of the isentropic pressure $P'(\rho) = \gamma \rho^{\gamma - 1}$. -/
@[expose] noncomputable def isentropicPressureDeriv (γ ρ : ℝ) : ℝ := γ * ρ ^ (γ - 1)

lemma isentropicPressureDeriv_def (γ ρ : ℝ) :
    isentropicPressureDeriv γ ρ = γ * ρ ^ (γ - 1) := rfl

@[simp, grind =]
lemma isentropicPressureDeriv_apply (γ ρ : ℝ) :
    isentropicPressureDeriv γ ρ = γ * ρ ^ (γ - 1) := rfl

/-- Pointwise derivative of $r \mapsto P(r) = r^\gamma$ at any $\rho > 0$. -/
theorem hasDerivAt_isentropicPressure (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (isentropicPressure γ) (isentropicPressureDeriv γ ρ) ρ := by
  change HasDerivAt (fun x : ℝ ↦ x ^ γ) (γ * ρ ^ (γ - 1)) ρ
  exact Real.hasDerivAt_rpow_const (Or.inl hρ.ne')

/-- Second-order asymptotic expansion $P(\rho_0 + \varepsilon^2 \rho_2) = P(\rho_0) +
\varepsilon^2 \rho_2 P'(\rho_0) + o(\varepsilon^2)$ as $\varepsilon \to 0$ when $\rho_0 > 0$. -/
theorem isentropicPressure_asymptotic_expansion (γ : ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (ρ₂ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ (isentropicPressure γ (ρ₀ + ε ^ 2 * ρ₂) - isentropicPressure γ ρ₀ -
        ε ^ 2 * (ρ₂ * isentropicPressureDeriv γ ρ₀)) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  by_cases hρ₂ : ρ₂ = 0
  · simp [hρ₂]
  · have hd := (hasDerivAt_isentropicPressure γ hρ₀).hasDerivWithinAt (s := Set.univ)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    have huniv : (Set.univ \ {ρ₀} : Set ℝ) = {ρ₀}ᶜ := by ext x; simp
    rw [huniv] at hd
    have hmap : Tendsto (fun ε : ℝ ↦ ρ₀ + ε ^ 2 * ρ₂) (𝓝[≠] 0) (𝓝[≠] ρ₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun ε : ℝ ↦ ρ₀ + ε ^ 2 * ρ₂) := by fun_prop
        have hlim : Tendsto (fun ε : ℝ ↦ ρ₀ + ε ^ 2 * ρ₂) (𝓝 0) (𝓝 (ρ₀ + (0 : ℝ) ^ 2 * ρ₂)) :=
          hcont.continuousAt.tendsto
        simpa using hlim.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : ε ≠ 0 := hε
        simp [Set.mem_compl_iff, Set.mem_singleton_iff, pow_eq_zero_iff two_ne_zero, hε0, hρ₂]
    have hcomp := hd.comp hmap
    have hsub_tendsto :
        Tendsto (fun ε : ℝ ↦ slope (isentropicPressure γ) ρ₀ (ρ₀ + ε ^ 2 * ρ₂) -
          isentropicPressureDeriv γ ρ₀) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hcomp.sub (tendsto_const_nhds (x := isentropicPressureDeriv γ ρ₀))
    have hrew : (fun ε : ℝ ↦ (isentropicPressure γ (ρ₀ + ε ^ 2 * ρ₂) - isentropicPressure γ ρ₀ -
        ε ^ 2 * (ρ₂ * isentropicPressureDeriv γ ρ₀)) / ε ^ 2) =ᶠ[𝓝[≠] 0]
        fun ε : ℝ ↦ ρ₂ * (slope (isentropicPressure γ) ρ₀ (ρ₀ + ε ^ 2 * ρ₂) -
          isentropicPressureDeriv γ ρ₀) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
      simp only [slope_def_field, add_sub_cancel_left]
      rw [sub_div, mul_div_cancel_left₀ _ hε2, mul_sub]
      congr 1
      rw [← mul_div_assoc, mul_comm ρ₂, mul_div_mul_right _ _ hρ₂]
    rw [tendsto_congr' hrew]
    simpa using tendsto_const_nhds.mul hsub_tendsto

end EquationOfState

section HydrostaticBalance

variable {d : ℕ}

/-- Nonlinear hydrostatic balance $\nabla p_{(0)} = -\rho_{(0)} \nabla \phi$. -/
@[expose] def IsHydrostaticBalance
    (γ : ℝ) (φ ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x = -(ρ₀ x • ∇ φ x)

lemma isHydrostaticBalance_def
    (γ : ℝ) (φ ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsHydrostaticBalance γ φ ρ₀ x =
      (∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x = -(ρ₀ x • ∇ φ x)) := rfl

@[simp, grind =]
lemma isHydrostaticBalance_iff
    {γ : ℝ} {φ ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsHydrostaticBalance γ φ ρ₀ x ↔
      ∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x = -(ρ₀ x • ∇ φ x) := Iff.rfl

/-- Linearized hydrostatic balance $\nabla \rho - \frac{\rho}{\rho_{\mathrm{eq}}} \nabla
\rho_{\mathrm{eq}} = 0$. -/
@[expose] def IsLinearHydrostaticBalance
    (ρeq ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x = 0

lemma isLinearHydrostaticBalance_def
    (ρeq ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsLinearHydrostaticBalance ρeq ρ x =
      (∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x = 0) := rfl

@[simp, grind =]
lemma isLinearHydrostaticBalance_iff
    {ρeq ρ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsLinearHydrostaticBalance ρeq ρ x ↔
      ∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x = 0 := Iff.rfl

/-- Anelastic equilibrium density $\rho_{\mathrm{eq}}(\mathbf{x}) :=
\left(C_0 - \frac{\gamma - 1}{\gamma} \phi(\mathbf{x})\right)^{\frac{1}{\gamma - 1}}$. -/
@[expose] noncomputable def anelasticEquilibriumDensity
    (γ C₀ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1))

lemma anelasticEquilibriumDensity_def
    (γ C₀ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    anelasticEquilibriumDensity γ C₀ φ x =
      (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1)) := rfl

@[simp, grind =]
lemma anelasticEquilibriumDensity_apply
    (γ C₀ : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    anelasticEquilibriumDensity γ C₀ φ x =
      (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1)) := rfl

/-- Strict positivity of `anelasticEquilibriumDensity` wherever $C_0 - \frac{\gamma - 1}{\gamma}
\phi(x) > 0$. -/
theorem anelasticEquilibriumDensity_pos
    {γ C₀ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hbase : 0 < C₀ - (γ - 1) / γ * φ x) :
    0 < anelasticEquilibriumDensity γ C₀ φ x :=
  Real.rpow_pos_of_pos hbase _

/-- Gradient formula `\label{eq:hydro_bal_lin}` for $\rho_{\mathrm{eq}}$:
$\nabla \rho_{\mathrm{eq}}(x) = -\frac{1}{\gamma} \rho_{\mathrm{eq}}(x)^{2 - \gamma}
\nabla \phi(x)$. -/
theorem gradient_anelasticEquilibriumDensity
    {γ C₀ : ℝ} (hγ : 1 < γ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x)
    (hbase : 0 < C₀ - (γ - 1) / γ * φ x) :
    ∇ (anelasticEquilibriumDensity γ C₀ φ) x =
      (-(1 / γ) * anelasticEquilibriumDensity γ C₀ φ x ^ (2 - γ)) • ∇ φ x := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hbase_grad :
      HasGradientAt (fun y ↦ C₀ - (γ - 1) / γ * φ y) (-((γ - 1) / γ) • ∇ φ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt (fun y ↦ C₀ - (γ - 1) / γ * φ y)
        (-(((γ - 1) / γ) • fderiv ℝ φ x)) x := by
      convert (hasFDerivAt_const C₀ x).sub (hφ.hasFDerivAt.const_mul ((γ - 1) / γ)) using 1
      simp [sub_eq_add_neg]
    convert hfd using 1
    simp [map_smul]
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (1 / (γ - 1)))
      ((1 / (γ - 1)) * (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1) - 1))
      (C₀ - (γ - 1) / γ * φ x) :=
    Real.hasDerivAt_rpow_const (Or.inl hbase.ne')
  have hcomp :
      HasGradientAt (fun y ↦ (C₀ - (γ - 1) / γ * φ y) ^ (1 / (γ - 1)))
        (((1 / (γ - 1)) * (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1) - 1)) •
          (-((γ - 1) / γ) • ∇ φ x)) x :=
    hrpow.comp_hasGradientAt (g := fun y ↦ C₀ - (γ - 1) / γ * φ y) hbase_grad
  have hgrad_eq : ∇ (anelasticEquilibriumDensity γ C₀ φ) x =
      ((1 / (γ - 1)) * (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1) - 1)) •
        (-((γ - 1) / γ) • ∇ φ x) :=
    hcomp.gradient
  rw [hgrad_eq, ← smul_assoc, smul_eq_mul]
  congr 1
  have hpow_id : (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1) - 1) =
      (C₀ - (γ - 1) / γ * φ x) ^ ((2 - γ) / (γ - 1)) := by
    congr 1
    field_simp [hγ1]
    ring
  rw [hpow_id, anelasticEquilibriumDensity, ← Real.rpow_mul hbase.le]
  have hexp : (1 / (γ - 1)) * (2 - γ) = (2 - γ) / (γ - 1) := one_div_mul_eq_div _ _
  rw [hexp]
  calc
    1 / (γ - 1) * (C₀ - (γ - 1) / γ * φ x) ^ ((2 - γ) / (γ - 1)) * -((γ - 1) / γ)
      = (1 / (γ - 1) * -((γ - 1) / γ)) * (C₀ - (γ - 1) / γ * φ x) ^ ((2 - γ) / (γ - 1)) := by
          ring
    _ = -(1 / γ) * (C₀ - (γ - 1) / γ * φ x) ^ ((2 - γ) / (γ - 1)) := by
          congr 1
          field_simp [hγ0, hγ1]

/-- The anelastic equilibrium density satisfies the nonlinear hydrostatic balance
$\nabla P(\rho_{\mathrm{eq}}) = -\rho_{\mathrm{eq}} \nabla \phi$. -/
theorem anelasticEquilibriumDensity_isHydrostaticBalance
    {γ C₀ : ℝ} (hγ : 1 < γ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x)
    (hbase : 0 < C₀ - (γ - 1) / γ * φ x) :
    IsHydrostaticBalance γ φ (anelasticEquilibriumDensity γ C₀ φ) x := by
  rw [isHydrostaticBalance_iff]
  have hγ0 : γ ≠ 0 := by linarith
  have hρpos := anelasticEquilibriumDensity_pos hbase
  have hρdiff : DifferentiableAt ℝ (anelasticEquilibriumDensity γ C₀ φ) x := by
    have hbase_diff : DifferentiableAt ℝ (fun y ↦ C₀ - (γ - 1) / γ * φ y) x :=
      (differentiableAt_const C₀).sub (hφ.const_mul _)
    exact hbase_diff.rpow_const (Or.inl hbase.ne')
  have hp := (hasDerivAt_isentropicPressure γ hρpos).comp_hasGradientAt hρdiff.hasGradientAt
  have hp_grad : ∇ (fun y ↦ isentropicPressure γ (anelasticEquilibriumDensity γ C₀ φ y)) x =
      isentropicPressureDeriv γ (anelasticEquilibriumDensity γ C₀ φ x) •
        ∇ (anelasticEquilibriumDensity γ C₀ φ) x := hp.gradient
  rw [hp_grad, gradient_anelasticEquilibriumDensity hγ hφ hbase, ← smul_assoc, smul_eq_mul,
    ← neg_smul]
  congr 1
  simp only [isentropicPressureDeriv]
  have hpow : anelasticEquilibriumDensity γ C₀ φ x ^ (γ - 1) *
      anelasticEquilibriumDensity γ C₀ φ x ^ (2 - γ) =
      anelasticEquilibriumDensity γ C₀ φ x := by
    rw [← Real.rpow_add hρpos]
    have : γ - 1 + (2 - γ) = 1 := by ring
    rw [this, Real.rpow_one]
  calc
    γ * anelasticEquilibriumDensity γ C₀ φ x ^ (γ - 1) *
        (-(1 / γ) * anelasticEquilibriumDensity γ C₀ φ x ^ (2 - γ))
      = -(γ * (1 / γ)) * (anelasticEquilibriumDensity γ C₀ φ x ^ (γ - 1) *
          anelasticEquilibriumDensity γ C₀ φ x ^ (2 - γ)) := by ring
    _ = -anelasticEquilibriumDensity γ C₀ φ x := by
          rw [hpow]
          field_simp [hγ0]

/-- Every positive density function satisfies the linearized hydrostatic balance relative to
itself: $\nabla \rho_{\mathrm{eq}} - \frac{\rho_{\mathrm{eq}}}{\rho_{\mathrm{eq}}} \nabla
\rho_{\mathrm{eq}} = 0$. -/
theorem anelasticEquilibriumDensity_isLinearHydrostaticBalance
    {ρeq : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hρ : ρeq x ≠ 0) :
    IsLinearHydrostaticBalance ρeq ρeq x := by
  simp [IsLinearHydrostaticBalance, div_self hρ]

/-- Any scalar multiple $K \rho_{\mathrm{eq}}$ satisfies the linearized hydrostatic balance. -/
theorem const_mul_isLinearHydrostaticBalance
    {ρeq : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ρeq x ≠ 0) (K : ℝ) :
    IsLinearHydrostaticBalance ρeq (fun y ↦ K * ρeq y) x := by
  rw [isLinearHydrostaticBalance_iff]
  have hgrad : ∇ (fun y ↦ K * ρeq y) x = K • ∇ ρeq x := by
    change ∇ (K • ρeq) x = K • ∇ ρeq x
    rw [TauCeti.gradient_const_smul K]
    simp
  rw [hgrad, mul_div_cancel_right₀ K hρ, sub_self]

/-- Uniqueness up to a constant multiple for the linearized hydrostatic balance on a box
$\Omega = \prod_{i=1}^d [a_i, b_i]$: if $\rho_{\mathrm{eq}} > 0$ and both $\rho,
\rho_{\mathrm{eq}}$ are differentiable on $\Omega$ with $\nabla \rho -
\frac{\rho}{\rho_{\mathrm{eq}}}\nabla \rho_{\mathrm{eq}} = 0$ on $\Omega$, then $\rho = K
\rho_{\mathrm{eq}}$ on $\Omega$ for some constant $K \in \mathbb{R}$. -/
theorem eq_const_mul_of_isLinearHydrostaticBalance
    {a b : Fin d → ℝ}
    {ρeq ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ ρeq x)
    (hρ_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ ρ x)
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, 0 < ρeq x)
    (hlin : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, IsLinearHydrostaticBalance ρeq ρ x) :
    ∃ K : ℝ, ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, ρ x = K * ρeq x := by
  have hquot_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      DifferentiableAt ℝ (fun y ↦ ρ y / ρeq y) x := by
    intro x hx
    have hfun : (fun y ↦ ρ y / ρeq y) = (fun y ↦ ρ y * (ρeq y)⁻¹) := by
      ext y; exact div_eq_mul_inv _ _
    rw [hfun]
    exact (hρ_diff x hx).mul
      ((hasDerivAt_inv (hρeq_pos x hx).ne').differentiableAt.comp x (hρeq_diff x hx))
  have hquot_grad : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      ∇ (fun y ↦ ρ y / ρeq y) x = 0 := by
    intro x hx
    have h1 : DifferentiableAt ℝ ρ x := hρ_diff x hx
    have h2 : DifferentiableAt ℝ ρeq x := hρeq_diff x hx
    have hne : ρeq x ≠ 0 := (hρeq_pos x hx).ne'
    have hlin_x : ∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x = 0 := hlin x hx
    have hdiv : HasGradientAt (fun y ↦ ρ y / ρeq y)
        (((ρeq x ^ 2)⁻¹) • ((ρeq x) • ∇ ρ x - (ρ x) • ∇ ρeq x)) x := by
      have hfd : HasFDerivAt (fun y ↦ ρ y * (ρeq y)⁻¹)
          (ρ x • (-(ρeq x ^ 2)⁻¹ • fderiv ℝ ρeq x) + (ρeq x)⁻¹ • fderiv ℝ ρ x) x :=
        h1.hasFDerivAt.mul ((hasDerivAt_inv hne).comp_hasFDerivAt x h2.hasFDerivAt)
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfun : (fun y ↦ ρ y / ρeq y) = (fun y ↦ ρ y * (ρeq y)⁻¹) := by
        ext y; exact div_eq_mul_inv _ _
      rw [hfun]
      convert hfd using 1
      ext v
      simp [sub_eq_add_neg, smul_eq_mul, sq]
      field_simp [hne]
      ring
    rw [hdiv.gradient]
    have hnum : (ρeq x) • ∇ ρ x - (ρ x) • ∇ ρeq x =
        (ρeq x) • (∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x) := by
      rw [smul_sub, ← smul_assoc, smul_eq_mul, mul_div_cancel₀ _ hne]
    rw [hnum, hlin_x, smul_zero, smul_zero]
  obtain ⟨K, hK⟩ := eq_const_of_gradient_eq_zero_on_box hquot_diff hquot_grad
  refine ⟨K, fun x hx ↦ ?_⟩
  have hKx := hK x hx
  exact (div_eq_iff (hρeq_pos x hx).ne').mp hKx

/-- Uniqueness up to an integration constant $C_0$ for the nonlinear hydrostatic balance
$\nabla P(\rho_0) = -\rho_0 \nabla \phi$ on a box
$\Omega = \prod_{i=1}^d [a_i, b_i]$: if $\gamma > 1$, $\rho_0 > 0$, and both $\rho_0, \phi$ are
differentiable on $\Omega$ satisfying `IsHydrostaticBalance γ φ ρ₀` on $\Omega$, then there exists
$C_0 \in \mathbb{R}$ such that $\rho_0 = \rho_{\mathrm{eq}}$ (`anelasticEquilibriumDensity γ C₀ φ`)
on $\Omega$. -/
theorem eq_anelasticEquilibriumDensity_of_isHydrostaticBalance
    {γ : ℝ} (hγ : 1 < γ) {a b : Fin d → ℝ}
    {φ ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ φ x)
    (hρ₀_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ ρ₀ x)
    (hρ₀_pos : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, 0 < ρ₀ x)
    (hhb : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, IsHydrostaticBalance γ φ ρ₀ x) :
    ∃ C₀ : ℝ, ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b,
      0 < C₀ - (γ - 1) / γ * φ x ∧
      ρ₀ x = anelasticEquilibriumDensity γ C₀ φ x := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ γ / (γ - 1) * ρ₀ y ^ (γ - 1) + φ y
  have hg_diff : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, DifferentiableAt ℝ g x := by
    intro x hx
    have hrpow : DifferentiableAt ℝ (fun y ↦ ρ₀ y ^ (γ - 1)) x :=
      (hρ₀_diff x hx).rpow_const (Or.inl (hρ₀_pos x hx).ne')
    exact (hrpow.const_mul (γ / (γ - 1))).add (hφ_diff x hx)
  have hg_grad : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, ∇ g x = 0 := by
    intro x hx
    have hρpos := hρ₀_pos x hx
    have hρdiff := hρ₀_diff x hx
    have hp_grad :
        ∇ (fun y ↦ isentropicPressure γ (ρ₀ y)) x =
          isentropicPressureDeriv γ (ρ₀ x) • ∇ ρ₀ x :=
      ((hasDerivAt_isentropicPressure γ hρpos).comp_hasGradientAt hρdiff.hasGradientAt).gradient
    have hhb_x : isentropicPressureDeriv γ (ρ₀ x) • ∇ ρ₀ x = -(ρ₀ x • ∇ φ x) := by
      rw [← hp_grad]
      exact isHydrostaticBalance_iff.mp (hhb x hx)
    have hrpow_diff : DifferentiableAt ℝ (fun y ↦ γ / (γ - 1) * ρ₀ y ^ (γ - 1)) x :=
      ((hρ₀_diff x hx).rpow_const (Or.inl hρpos.ne')).const_mul (γ / (γ - 1))
    have hrpow_grad : ∇ (fun y ↦ γ / (γ - 1) * ρ₀ y ^ (γ - 1)) x =
        (γ * ρ₀ x ^ (γ - 2)) • ∇ ρ₀ x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ γ / (γ - 1) * u ^ (γ - 1))
          (γ / (γ - 1) * ((γ - 1) * ρ₀ x ^ (γ - 1 - 1))) (ρ₀ x) :=
        (Real.hasDerivAt_rpow_const (Or.inl hρpos.ne')).const_mul (γ / (γ - 1))
      have h2 := h1.comp_hasGradientAt (g := ρ₀) hρdiff.hasGradientAt
      have h2g : ∇ (fun y ↦ γ / (γ - 1) * ρ₀ y ^ (γ - 1)) x =
          (γ / (γ - 1) * ((γ - 1) * ρ₀ x ^ (γ - 1 - 1))) • ∇ ρ₀ x := h2.gradient
      rw [h2g]
      congr 1
      have hsub : γ - 1 - 1 = γ - 2 := by ring
      rw [hsub]
      field_simp [hγ1]
    have hg_grad_eq : ∇ g x = (γ * ρ₀ x ^ (γ - 2)) • ∇ ρ₀ x + ∇ φ x := by
      change ∇ ((fun y ↦ γ / (γ - 1) * ρ₀ y ^ (γ - 1)) + φ) x = _
      rw [TauCeti.gradient_add hrpow_diff (hφ_diff x hx), hrpow_grad]
    rw [hg_grad_eq]
    have hpow_mul : ρ₀ x * (γ * ρ₀ x ^ (γ - 2)) = isentropicPressureDeriv γ (ρ₀ x) := by
      rw [isentropicPressureDeriv_apply]
      have hid : 1 + (γ - 2) = γ - 1 := by ring
      calc
        ρ₀ x * (γ * ρ₀ x ^ (γ - 2)) = γ * (ρ₀ x ^ (1 : ℝ) * ρ₀ x ^ (γ - 2)) := by
          rw [Real.rpow_one]; ring
        _ = γ * ρ₀ x ^ (1 + (γ - 2)) := by rw [← Real.rpow_add hρpos]
        _ = γ * ρ₀ x ^ (γ - 1) := by rw [hid]
    have hscaled : ρ₀ x • ((γ * ρ₀ x ^ (γ - 2)) • ∇ ρ₀ x + ∇ φ x) = 0 := by
      rw [smul_add, ← smul_assoc, smul_eq_mul, hpow_mul, hhb_x, neg_add_cancel]
    exact (smul_eq_zero.mp hscaled).resolve_left hρpos.ne'
  obtain ⟨K, hK⟩ := eq_const_of_gradient_eq_zero_on_box hg_diff hg_grad
  refine ⟨(γ - 1) / γ * K, fun x hx ↦ ?_⟩
  have hKx : γ / (γ - 1) * ρ₀ x ^ (γ - 1) + φ x = K := hK x hx
  have hbase_eq : (γ - 1) / γ * K - (γ - 1) / γ * φ x = ρ₀ x ^ (γ - 1) := by
    have h1 : K - φ x = γ / (γ - 1) * ρ₀ x ^ (γ - 1) := by linarith
    calc
      (γ - 1) / γ * K - (γ - 1) / γ * φ x = (γ - 1) / γ * (K - φ x) := by ring
      _ = (γ - 1) / γ * (γ / (γ - 1) * ρ₀ x ^ (γ - 1)) := by rw [h1]
      _ = ρ₀ x ^ (γ - 1) := by field_simp [hγ0, hγ1]
  refine ⟨?_, ?_⟩
  · rw [hbase_eq]
    exact Real.rpow_pos_of_pos (hρ₀_pos x hx) _
  · rw [anelasticEquilibriumDensity_apply, hbase_eq, ← Real.rpow_mul (hρ₀_pos x hx).le,
      mul_one_div_cancel hγ1, Real.rpow_one]

end HydrostaticBalance

/-! ### Governing PDEs, Penalized Reformulation, Limit System & Initial Data -/

section GoverningSystems

variable {d : ℕ}

/-- Pointwise spatial residual of the compressible isentropic Euler equations with gravity in
anelastic scaling (`\label{eq:iseuler_mass_ane}`–`\label{eq:iseuler_mom_ane}`). -/
@[expose] def IsCompressibleIsentropicEuler
    (γ ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtρ ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtq u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  dtρ x + divergence (fun y ↦ ρ y • u y) x = 0 ∧
  dtq x + tensorDivergence ρ u x +
    (1 / ε ^ 2) • ∇ (fun y ↦ isentropicPressure γ (ρ y)) x =
      -((1 / ε ^ 2) • (ρ x • ∇ φ x))

lemma isCompressibleIsentropicEuler_def
    (γ ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtρ ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtq u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsCompressibleIsentropicEuler γ ε φ dtρ ρ dtq u x =
      (dtρ x + divergence (fun y ↦ ρ y • u y) x = 0 ∧
      dtq x + tensorDivergence ρ u x +
        (1 / ε ^ 2) • ∇ (fun y ↦ isentropicPressure γ (ρ y)) x =
          -((1 / ε ^ 2) • (ρ x • ∇ φ x))) := rfl

@[simp, grind =]
lemma isCompressibleIsentropicEuler_iff
    {γ ε : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {dtρ ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {dtq u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsCompressibleIsentropicEuler γ ε φ dtρ ρ dtq u x ↔
      dtρ x + divergence (fun y ↦ ρ y • u y) x = 0 ∧
      dtq x + tensorDivergence ρ u x +
        (1 / ε ^ 2) • ∇ (fun y ↦ isentropicPressure γ (ρ y)) x =
          -((1 / ε ^ 2) • (ρ x • ∇ φ x)) := Iff.rfl

/-- Penalized reformulation of the compressible isentropic Euler equations obtained by adding and
subtracting $\frac{1}{\varepsilon^2}\left(\nabla \rho - \frac{\rho}{\rho_{\mathrm{eq}}} \nabla
\rho_{\mathrm{eq}}\right)$ in the momentum equation (Section 2.2). -/
@[expose] def IsPenalizedCompressibleEuler
    (γ ε : ℝ) (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtρ ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtq u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  dtρ x + divergence (fun y ↦ ρ y • u y) x = 0 ∧
  dtq x + tensorDivergence ρ u x +
    (1 / ε ^ 2) • ∇ (fun y ↦ isentropicPressure γ (ρ y)) x +
    (1 / ε ^ 2) • (ρ x • ∇ φ x) -
    (1 / ε ^ 2) • (∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x) +
    (1 / ε ^ 2) • (∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x) = 0

lemma isPenalizedCompressibleEuler_def
    (γ ε : ℝ) (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtρ ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtq u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsPenalizedCompressibleEuler γ ε φ ρeq dtρ ρ dtq u x =
      (dtρ x + divergence (fun y ↦ ρ y • u y) x = 0 ∧
      dtq x + tensorDivergence ρ u x +
        (1 / ε ^ 2) • ∇ (fun y ↦ isentropicPressure γ (ρ y)) x +
        (1 / ε ^ 2) • (ρ x • ∇ φ x) -
        (1 / ε ^ 2) • (∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x) +
        (1 / ε ^ 2) • (∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x) = 0) := rfl

@[simp, grind =]
lemma isPenalizedCompressibleEuler_iff
    {γ ε : ℝ} {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {dtρ ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {dtq u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsPenalizedCompressibleEuler γ ε φ ρeq dtρ ρ dtq u x ↔
      dtρ x + divergence (fun y ↦ ρ y • u y) x = 0 ∧
      dtq x + tensorDivergence ρ u x +
        (1 / ε ^ 2) • ∇ (fun y ↦ isentropicPressure γ (ρ y)) x +
        (1 / ε ^ 2) • (ρ x • ∇ φ x) -
        (1 / ε ^ 2) • (∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x) +
        (1 / ε ^ 2) • (∇ ρ x - (ρ x / ρeq x) • ∇ ρeq x) = 0 := Iff.rfl

/-- Exact algebraic equivalence between the compressible isentropic Euler equations
(`\label{eq:iseuler_mass_ane}`–`\label{eq:iseuler_mom_ane}`) and their penalized reformulation. -/
theorem isCompressibleIsentropicEuler_iff_penalized
    (γ ε : ℝ) (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtρ ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtq u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsCompressibleIsentropicEuler γ ε φ dtρ ρ dtq u x ↔
      IsPenalizedCompressibleEuler γ ε φ ρeq dtρ ρ dtq u x := by
  simp only [IsCompressibleIsentropicEuler, IsPenalizedCompressibleEuler, sub_add_cancel]
  refine and_congr_right fun _ ↦ ?_
  rw [eq_neg_iff_add_eq_zero]

/-- Variable-density anelastic incompressible limit system
(`\label{eq:ane_lim_div}`–`\label{eq:ane_lim_mom}`) closed by $p_{(2)} = \rho_{(2)}
P'(\rho_{(0)})$. -/
@[expose] def IsAnelasticIncompressibleLimit
    (γ : ℝ) (φ ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtq₀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  divergence (fun y ↦ ρ₀ y • u₀ y) x = 0 ∧
  dtq₀ x + tensorDivergence ρ₀ u₀ x +
    ∇ (fun y ↦ ρ₂ y * isentropicPressureDeriv γ (ρ₀ y)) x =
      -(ρ₂ x • ∇ φ x)

lemma isAnelasticIncompressibleLimit_def
    (γ : ℝ) (φ ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (dtq₀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsAnelasticIncompressibleLimit γ φ ρ₀ ρ₂ dtq₀ u₀ x =
      (divergence (fun y ↦ ρ₀ y • u₀ y) x = 0 ∧
      dtq₀ x + tensorDivergence ρ₀ u₀ x +
        ∇ (fun y ↦ ρ₂ y * isentropicPressureDeriv γ (ρ₀ y)) x =
          -(ρ₂ x • ∇ φ x)) := rfl

@[simp, grind =]
lemma isAnelasticIncompressibleLimit_iff
    {γ : ℝ} {φ ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {dtq₀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsAnelasticIncompressibleLimit γ φ ρ₀ ρ₂ dtq₀ u₀ x ↔
      divergence (fun y ↦ ρ₀ y • u₀ y) x = 0 ∧
      dtq₀ x + tensorDivergence ρ₀ u₀ x +
        ∇ (fun y ↦ ρ₂ y * isentropicPressureDeriv γ (ρ₀ y)) x =
          -(ρ₂ x • ∇ φ x) := Iff.rfl

/-- Well-prepared multi-scale initial data decomposition:
$\rho(\varepsilon) = \rho_{(0)} + \varepsilon^2 \rho_{(2)}$ and $\mathbf{u}(\varepsilon) =
\mathbf{u}_{(0)} + \varepsilon \mathbf{u}_{(1)}$ with $\rho_{(0)} = \rho_{\mathrm{eq}}$ and
$\nabla \cdot (\rho_{(0)} \mathbf{u}_{(0)}) = 0$ on $\Omega$. -/
@[expose] def IsWellPrepared
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ ε x, ρ ε x = ρ₀ x + ε ^ 2 * ρ₂ x) ∧
  (∀ ε x, u ε x = u₀ x + ε • u₁ x) ∧
  (∀ x ∈ Ω, ρ₀ x = ρeq x) ∧
  (∀ x ∈ Ω, divergence (fun y ↦ ρ₀ y • u₀ y) x = 0)

lemma isWellPrepared_def
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsWellPrepared Ω ρeq ρ u ρ₀ ρ₂ u₀ u₁ =
      ((∀ ε x, ρ ε x = ρ₀ x + ε ^ 2 * ρ₂ x) ∧
      (∀ ε x, u ε x = u₀ x + ε • u₁ x) ∧
      (∀ x ∈ Ω, ρ₀ x = ρeq x) ∧
      (∀ x ∈ Ω, divergence (fun y ↦ ρ₀ y • u₀ y) x = 0)) := rfl

@[simp, grind =]
lemma isWellPrepared_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsWellPrepared Ω ρeq ρ u ρ₀ ρ₂ u₀ u₁ ↔
      (∀ ε x, ρ ε x = ρ₀ x + ε ^ 2 * ρ₂ x) ∧
      (∀ ε x, u ε x = u₀ x + ε • u₁ x) ∧
      (∀ x ∈ Ω, ρ₀ x = ρeq x) ∧
      (∀ x ∈ Ω, divergence (fun y ↦ ρ₀ y • u₀ y) x = 0) := Iff.rfl

/-- Ill-prepared multi-scale initial data decomposition on a box
$\Omega = \prod_{i=1}^d [a_i, b_i]$:
$\rho(\varepsilon) = \rho_{(0)} + \varepsilon^2 \rho_{(2)}$ and $\mathbf{u}(\varepsilon) =
\mathbf{u}_{(0)} + \varepsilon \mathbf{u}_{(1)}$ with $L^2(\Omega)$-bounded leading density
$\rho_{(0)}$ and leading mass flux divergence $\nabla \cdot (\rho_{(0)} \mathbf{u}_{(0)})$. -/
@[expose] def IsIllPrepared
    (a b : Fin d → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ ε x, ρ ε x = ρ₀ x + ε ^ 2 * ρ₂ x) ∧
  (∀ ε x, u ε x = u₀ x + ε • u₁ x) ∧
  MemLp (fun x : Fin d → ℝ ↦ ρ₀ (WithLp.toLp 2 x)) 2 (volume.restrict (Set.Icc a b)) ∧
  MemLp (fun x : Fin d → ℝ ↦ divergence (fun z ↦ ρ₀ z • u₀ z) (WithLp.toLp 2 x)) 2
    (volume.restrict (Set.Icc a b))

lemma isIllPrepared_def
    (a b : Fin d → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsIllPrepared a b ρ u ρ₀ ρ₂ u₀ u₁ =
      ((∀ ε x, ρ ε x = ρ₀ x + ε ^ 2 * ρ₂ x) ∧
      (∀ ε x, u ε x = u₀ x + ε • u₁ x) ∧
      MemLp (fun x : Fin d → ℝ ↦ ρ₀ (WithLp.toLp 2 x)) 2 (volume.restrict (Set.Icc a b)) ∧
      MemLp (fun x : Fin d → ℝ ↦ divergence (fun z ↦ ρ₀ z • u₀ z) (WithLp.toLp 2 x)) 2
        (volume.restrict (Set.Icc a b))) := rfl

@[simp, grind =]
lemma isIllPrepared_iff
    {a b : Fin d → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsIllPrepared a b ρ u ρ₀ ρ₂ u₀ u₁ ↔
      (∀ ε x, ρ ε x = ρ₀ x + ε ^ 2 * ρ₂ x) ∧
      (∀ ε x, u ε x = u₀ x + ε • u₁ x) ∧
      MemLp (fun x : Fin d → ℝ ↦ ρ₀ (WithLp.toLp 2 x)) 2 (volume.restrict (Set.Icc a b)) ∧
      MemLp (fun x : Fin d → ℝ ↦ divergence (fun z ↦ ρ₀ z • u₀ z) (WithLp.toLp 2 x)) 2
        (volume.restrict (Set.Icc a b)) := Iff.rfl

/-- Every well-prepared initial datum on a compact box $\Omega = \prod_{i=1}^d [a_i, b_i]$ with
continuous $\rho_{\mathrm{eq}}$ is also ill-prepared (`\label{def:wellprep_id}` $\implies$
`\label{def:illprep_id}`). -/
theorem IsWellPrepared.isIllPrepared_of_box
    {a b : Fin d → ℝ}
    {ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀ ρ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hwp : IsWellPrepared (WithLp.toLp 2 '' Set.Icc a b) ρeq ρ u ρ₀ ρ₂ u₀ u₁)
    (hcont : ContinuousOn ρeq (WithLp.toLp 2 '' Set.Icc a b)) :
    IsIllPrepared a b ρ u ρ₀ ρ₂ u₀ u₁ := by
  let eL : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  refine ⟨hwp.1, hwp.2.1, ?_, ?_⟩
  · have hcont₀ : ContinuousOn (fun x : Fin d → ℝ ↦ ρ₀ (WithLp.toLp 2 x)) (Set.Icc a b) :=
      (hcont.congr fun x hx ↦ hwp.2.2.1 x hx).comp eL.continuous.continuousOn
        fun x hx ↦ ⟨x, hx, rfl⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont₀
    exact (memLp_top_of_bound (hcont₀.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))).mono_exponent
      le_top
  · have hcont_div : ContinuousOn
        (fun x : Fin d → ℝ ↦ divergence (fun z ↦ ρ₀ z • u₀ z) (WithLp.toLp 2 x)) (Set.Icc a b) :=
      (continuousOn_const.congr fun x hx ↦ hwp.2.2.2 x hx).comp eL.continuous.continuousOn
        fun x hx ↦ ⟨x, hx, rfl⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_div
    exact (memLp_top_of_bound (hcont_div.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))).mono_exponent
      le_top

end GoverningSystems

end Papers.arxiv_2604_11573
