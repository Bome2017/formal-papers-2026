module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Sobolev Spaces and Their
   Applications to Partial Differential Equations", arXiv:2606.14994 (v1),
   https://arxiv.org/abs/2606.14994v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Weak Formulations of the Dirichlet and Neumann Poisson Problems (`arXiv:2606.14994v1`)

This module formalizes Section 5 (*Application to PDEs*) of Shihan Kanungo's *Sobolev Spaces and
Their Applications to Partial Differential Equations* (`arXiv:2606.14994v1`), covering the weak
variational formulations and Lax–Milgram well-posedness of the Poisson equation $-\Delta u = f$
with homogeneous Dirichlet and homogeneous Neumann boundary conditions.

## Main declarations

* `classical_poisson_satisfies_weak_test`: Green's identity
  $\int_\Omega \nabla u \cdot \nabla \varphi = \int_\Omega f \varphi$ for every $C^2$ solution of
  $-\Delta u = f$ on $\Omega$ and every test function $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$.
* `IsWeakDirichletPoisson`, `dirichletBilinearForm`, `dirichletBilinearForm_isCoercive`,
  `dirichlet_poisson_well_posed`, `classical_dirichlet_poisson_is_weak_solution`: weak Dirichlet
  Poisson formulation in $H_0^1(\Omega)$, coercivity of the Dirichlet gradient form on bounded
  domains, Lax–Milgram existence and uniqueness, and agreement with classical solutions.
* `IsWeakNeumannPoisson`, `neumann_poisson_compatibility`, `neumann_poisson_unique_up_to_const`:
  weak Neumann Poisson formulation in $H^1(\Omega)$, the necessary compatibility condition
  $\int_\Omega f = 0$ on bounded domains, and uniqueness up to an almost-everywhere constant on
  connected domains.
* `zeroMeanH1`, `isClosed_zeroMeanH1`, `neumannBilinearForm`, `neumannForcing`,
  `neumannBilinearForm_isCoercive_of_poincare`, `neumann_poisson_existsUnique_zeroMean_of_poincare`:
  the closed zero-mean Hilbert subspace $V = \{v \in H^1(\Omega) \mid \int_\Omega v = 0\}$,
  coercivity of the gradient form under a Poincaré–Wirtinger inequality on $V$, and Lax–Milgram
  existence and uniqueness of weak Neumann solutions in $V$.
* `neumann_poisson_existsUnique_zeroMean_of_convex`,
  `neumann_poisson_existsUnique_zeroMean_of_isLipschitzDomainWith`,
  `exists_isWeakNeumannPoisson_iff_of_convex`,
  `exists_isWeakNeumannPoisson_iff_of_isLipschitzDomainWith`: concrete geometric instantiations on
  all bounded convex open domains and all bounded connected Lipschitz domains.

## Source correspondence

* `main.tex` (`arXiv:2606.14994v1`), Section 5:
  * Lines 358–376: `classical_poisson_satisfies_weak_test`,
    `classical_dirichlet_poisson_is_weak_solution`.
  * Lines 378–390: `IsWeakDirichletPoisson`, `dirichletBilinearForm`,
    `dirichletBilinearForm_isCoercive`, `dirichlet_poisson_well_posed`.
  * Lines 392–425: `IsWeakNeumannPoisson`, `neumann_poisson_compatibility`.
  * Line 426: `neumann_poisson_unique_up_to_const`.
  * Lines 427–450: `zeroMeanH1`, `isClosed_zeroMeanH1`, `neumannBilinearForm`, `neumannForcing`,
    `neumannBilinearForm_isCoercive_of_poincare`,
    `neumann_poisson_existsUnique_zeroMean_of_poincare`,
    `neumann_poisson_existsUnique_zeroMean_of_convex`,
    `neumann_poisson_existsUnique_zeroMean_of_isLipschitzDomainWith`,
    `exists_isWeakNeumannPoisson_iff_of_convex`,
    `exists_isWeakNeumannPoisson_iff_of_isLipschitzDomainWith`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Bornology InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2606_14994

/-! ### Helper Identities for $L^2$ Inner Products of Sobolev Gradients and Values -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem inner_gradient_eq_setIntegral {Ω : Opens E}
    (u v : TauCeti.W1p volume Ω 2) :
    ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ =
      ∫ x in (Ω : Set E), inner ℝ (TauCeti.W1p.gradient u x) (TauCeti.W1p.gradient v x) := by
  rw [L2.inner_def]

private theorem inner_forcing_value_eq_setIntegral {Ω : Opens E}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (v : TauCeti.W1p volume Ω 2) :
    ⟪f, TauCeti.W1p.value v⟫_ℝ =
      ∫ x in (Ω : Set E), f x * TauCeti.W1p.value v x := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [RCLike.inner_apply, mul_comm])

private theorem isFiniteMeasure_restrict_of_isBounded {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) :
    IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
  isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne

end Helpers

/-! ### Section 5.1: The Dirichlet Poisson Problem -/

section DirichletPoisson

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
  TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

variable {n : ℕ}

/-- **Green's identity for classical solutions against compactly supported test functions**
(`main.tex`, lines 364–376). If $u \in C^2(\Omega)$ satisfies $-\Delta u = f$ pointwise on
$\Omega \subseteq \mathbb{R}^{n+1}$, then for every test function
$\varphi \in \mathcal{D}(\Omega, \mathbb{R})$,
$$
  \int_\Omega \nabla u \cdot \nabla \varphi \, dx = \int_\Omega f \cdot \varphi \, dx.
$$
-/
theorem classical_poisson_satisfies_weak_test
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), -Δ u x = f x)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        inner ℝ (∇ u x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x * φ x := by
  have hweak : TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (∇ u x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hu.of_le one_le_two)
  have h1 := hweak.integral_laplacian_smul_eq_neg_integral_inner φ
  have h2 := hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  have hgrad_all :
      ∫ x, inner ℝ (∇ u x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) =
        ∫ x, f x * φ x := by
    have hcomm :
        ∫ x, inner ℝ (∇ u x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) =
          ∫ x, inner ℝ (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) (∇ u x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
    rw [hcomm, ← neg_neg (∫ x, inner ℝ (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) (∇ u x)),
      ← h1, h2, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    · dsimp only
      rw [smul_eq_mul, ← heq x hx]
      ring
    · simp [φ.zero_on_compl hx]
  have hgrad_set :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          inner ℝ (∇ u x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) =
        ∫ x, inner ℝ (∇ u x) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hφ : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = 0 :=
      fderiv_of_notMem_tsupport ℝ fun h' ↦ hx (φ.tsupport_subset h')
    simp [gradient, hφ]
  have hf_set :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x * φ x =
        ∫ x, f x * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [φ.zero_on_compl hx]
  rw [hgrad_set, hf_set, hgrad_all]

/-- **Weak solution of the homogeneous Dirichlet Poisson problem** (`main.tex`, lines 378–381).
A function $u \in H_0^1(\Omega)$ is a weak solution of $-\Delta u = f$ in $\Omega$,
$u = 0$ on $\partial\Omega$, if
$$
  \int_\Omega \nabla u \cdot \nabla v \, dx = \int_\Omega f \cdot v \, dx
  \qquad \forall v \in H_0^1(\Omega).
$$
-/
def IsWeakDirichletPoisson (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (u : TauCeti.W1p0 volume Ω 2) : Prop :=
  ∀ v : TauCeti.W1p0 volume Ω 2,
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        inner ℝ (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x)
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x

/-- Definitional characterization of `IsWeakDirichletPoisson`. -/
theorem isWeakDirichletPoisson_iff (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (u : TauCeti.W1p0 volume Ω 2) :
    IsWeakDirichletPoisson Ω f u ↔
      ∀ v : TauCeti.W1p0 volume Ω 2,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            inner ℝ (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x)
              (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by
  rfl

/-- Equivalence between `IsWeakDirichletPoisson` and `TauCeti.PDE.IsWeakSolutionDirichlet` for the
Laplacian (`a = 1`, `b = 0`, `c = 0`). -/
theorem isWeakDirichletPoisson_iff_isWeakSolutionDirichlet
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (u : TauCeti.W1p0 volume Ω 2) :
    IsWeakDirichletPoisson Ω f u ↔
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u := by
  rw [isWeakDirichletPoisson_iff, TauCeti.PDE.isWeakSolutionDirichlet_iff]
  simp_rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, inner_gradient_eq_setIntegral]

private theorem memLp_laplacian_energyIntegrand
    (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- The continuous Dirichlet bilinear form $a(u, v) = \int_\Omega \nabla u \cdot \nabla v \, dx$
on $H_0^1(\Omega)$ (`main.tex`, line 385). -/
def dirichletBilinearForm (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 (memLp_laplacian_energyIntegrand Ω)

/-- The Dirichlet bilinear form evaluates to the $L^2$ inner product of the weak gradients. -/
theorem dirichletBilinearForm_apply (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (u v : TauCeti.W1p0 volume Ω 2) :
    dirichletBilinearForm Ω u v =
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
  exact (TauCeti.PDE.energyFormH1L0_apply (memLp_laplacian_energyIntegrand Ω) u v).trans
    (TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner
      (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2))

/-- Integral formula $a(u, v) = \int_\Omega \nabla u \cdot \nabla v \, dx$ for the Dirichlet
bilinear form. -/
theorem dirichletBilinearForm_eq_setIntegral (Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (u v : TauCeti.W1p0 volume Ω 2) :
    dirichletBilinearForm Ω u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        inner ℝ (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x)
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x) :=
  (dirichletBilinearForm_apply Ω u v).trans
    (inner_gradient_eq_setIntegral (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2))

/-- **Coercivity of the Dirichlet gradient form** (`main.tex`, line 387). On every bounded open
domain $\Omega \subseteq \mathbb{R}^{n+1}$, the bilinear form
$a(u, v) = \int_\Omega \nabla u \cdot \nabla v \, dx$ is coercive on $H_0^1(\Omega)$. -/
theorem dirichletBilinearForm_isCoercive {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsCoercive (dirichletBilinearForm Ω) := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  obtain ⟨R, -, hball⟩ := hΩ.subset_ball_lt 0 0
  exact TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1L0_of_subset_ball h1
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball
    (by simp) (memLp_laplacian_energyIntegrand Ω)

/-- **Well-posedness of the weak Dirichlet Poisson problem** (`main.tex`, lines 383–390). For every
bounded open set $\Omega \subseteq \mathbb{R}^{n+1}$ and every $f \in L^2(\Omega)$, there exists a
unique weak solution $u \in H_0^1(\Omega)$ of $-\Delta u = f$ with homogeneous Dirichlet boundary
condition. -/
theorem dirichlet_poisson_well_posed {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : TauCeti.W1p0 volume Ω 2, IsWeakDirichletPoisson Ω f u := by
  obtain ⟨R, -, hball⟩ := hΩ.subset_ball_lt 0 0
  simpa only [isWeakDirichletPoisson_iff_isWeakSolutionDirichlet] using
    TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hball f

/-- **Every classical Dirichlet solution is a weak solution** (`main.tex`, lines 362, 376). If
$\Omega \subseteq \mathbb{R}^{n+1}$ is bounded, $w \in C^2(\Omega) \cap C(\overline{\Omega})$
vanishes on $\partial\Omega$, and $-\Delta w = f$ almost everywhere on $\Omega$ for
$f \in L^2(\Omega)$, then $w$ represents a weak solution $u \in H_0^1(\Omega)$ of
`IsWeakDirichletPoisson Ω f`. -/
theorem classical_dirichlet_poisson_is_weak_solution
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hw : ContDiffOn ℝ 2 w Ω)
    (hwc : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hw0 : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), w x = 0)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), -Δ w x = f x) :
    ∃ u : TauCeti.W1p0 volume Ω 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))] w ∧
      IsWeakDirichletPoisson Ω f u := by
  have hΔ : MemLp (Δ w) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    have hneg : (-Δ w : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f := hf
    have hmem : MemLp (-Δ w) 2 (volume.restrict (Ω : Set _)) := (Lp.memLp f).ae_eq hneg.symm
    simpa using hmem.neg
  obtain ⟨u, huw, husol⟩ :=
    TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn hΩ hw hwc hw0 hΔ
  have hfeq : hΔ.neg.toLp (-Δ w) = f := by
    refine Lp.ext ?_
    filter_upwards [hΔ.neg.coeFn_toLp, hf] with x h1 h2
    rw [h1, Pi.neg_apply, h2]
  rw [hfeq] at husol
  exact ⟨u, huw, (isWeakDirichletPoisson_iff_isWeakSolutionDirichlet Ω f u).2 husol⟩

end DirichletPoisson

/-! ### Section 5.2: The Neumann Poisson Problem -/

section NeumannPoisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Weak solution of the homogeneous Neumann Poisson problem** (`main.tex`, lines 415–419).
A function $u \in H^1(\Omega)$ is a weak solution of $-\Delta u = f$ in $\Omega$,
$\partial u / \partial n = 0$ on $\partial\Omega$, if
$$
  \int_\Omega \nabla u \cdot \nabla v \, dx = \int_\Omega f \cdot v \, dx
  \qquad \forall v \in H^1(\Omega).
$$
-/
def IsWeakNeumannPoisson (Ω : Opens E)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (u : TauCeti.W1p volume Ω 2) : Prop :=
  ∀ v : TauCeti.W1p volume Ω 2,
    ∫ x in (Ω : Set E), inner ℝ (TauCeti.W1p.gradient u x) (TauCeti.W1p.gradient v x) =
      ∫ x in (Ω : Set E), f x * TauCeti.W1p.value v x

/-- Definitional characterization of `IsWeakNeumannPoisson`. -/
theorem isWeakNeumannPoisson_iff (Ω : Opens E)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (u : TauCeti.W1p volume Ω 2) :
    IsWeakNeumannPoisson Ω f u ↔
      ∀ v : TauCeti.W1p volume Ω 2,
        ∫ x in (Ω : Set E), inner ℝ (TauCeti.W1p.gradient u x) (TauCeti.W1p.gradient v x) =
          ∫ x in (Ω : Set E), f x * TauCeti.W1p.value v x := by
  rfl

/-- **Compatibility condition for the Neumann Poisson problem** (`main.tex`, lines 422–425). On a
bounded open domain $\Omega$, a weak Neumann solution can exist only if $\int_\Omega f \, dx = 0$.
-/
theorem neumann_poisson_compatibility {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u : TauCeti.W1p volume Ω 2}
    (hu : IsWeakNeumannPoisson Ω f u) :
    ∫ x in (Ω : Set E), f x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  have htest := hu (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := 2) (1 : ℝ))
  have hlhs :
      ∫ x in (Ω : Set E),
          inner ℝ (TauCeti.W1p.gradient u x)
            (TauCeti.W1p.gradient (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω 2) x) = 0 := by
    rw [← inner_gradient_eq_setIntegral, TauCeti.W1p.gradient_const, inner_zero_right]
  have hrhs :
      ∫ x in (Ω : Set E),
          f x * TauCeti.W1p.value (TauCeti.W1p.const (1 : ℝ) : TauCeti.W1p volume Ω 2) x =
        ∫ x in (Ω : Set E), f x := by
    rw [TauCeti.W1p.value_const]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) (1 : ℝ)] with x hx
    rw [hx, Function.const_apply, mul_one]
  linarith

/-- **Uniqueness up to an almost-everywhere constant for the Neumann Poisson problem** (`main.tex`,
line 426). On a preconnected open domain $\Omega$, any two weak Neumann solutions with the same
right-hand side $f \in L^2(\Omega)$ differ almost everywhere on $\Omega$ by a constant. -/
theorem neumann_poisson_unique_up_to_const {Ω : Opens E}
    (hconn : IsPreconnected (Ω : Set E))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u₁ u₂ : TauCeti.W1p volume Ω 2}
    (hu₁ : IsWeakNeumannPoisson Ω f u₁) (hu₂ : IsWeakNeumannPoisson Ω f u₂) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set E),
      TauCeti.W1p.value u₁ x - TauCeti.W1p.value u₂ x = c := by
  let w : TauCeti.W1p volume Ω 2 := u₁ - u₂
  have h1 := hu₁ w
  have h2 := hu₂ w
  rw [← inner_gradient_eq_setIntegral] at h1 h2
  have hinner : ⟪TauCeti.W1p.gradient w, TauCeti.W1p.gradient w⟫_ℝ = 0 := by
    have hsub : TauCeti.W1p.gradient w = TauCeti.W1p.gradient u₁ - TauCeti.W1p.gradient u₂ :=
      TauCeti.W1p.gradient_sub u₁ u₂
    calc ⟪TauCeti.W1p.gradient w, TauCeti.W1p.gradient w⟫_ℝ
        = ⟪TauCeti.W1p.gradient u₁ - TauCeti.W1p.gradient u₂, TauCeti.W1p.gradient w⟫_ℝ := by
            rw [hsub]
      _ = ⟪TauCeti.W1p.gradient u₁, TauCeti.W1p.gradient w⟫_ℝ -
            ⟪TauCeti.W1p.gradient u₂, TauCeti.W1p.gradient w⟫_ℝ := inner_sub_left _ _ _
      _ = 0 := by rw [h1, h2, sub_self]
  have hgrad0 : TauCeti.W1p.gradient w = 0 := inner_self_eq_zero.mp hinner
  obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad0
  refine ⟨c, ?_⟩
  filter_upwards [TauCeti.W1p.value_sub_ae u₁ u₂, hc] with x hsub hx
  rw [← Pi.sub_apply, ← hsub, hx]

/-! #### Zero-Mean Hilbert Subspace $V = \{v \in H^1(\Omega) \mid \int_\Omega v = 0\}$ -/

private def integralFunctional (Ω : Opens E) (hΩ : IsBounded (Ω : Set E)) :
    TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  (innerSL ℝ (Lp.const 2 (volume.restrict (Ω : Set E)) (1 : ℝ))).comp TauCeti.W1p.valueL

private theorem integralFunctional_apply (Ω : Opens E) (hΩ : IsBounded (Ω : Set E))
    (v : TauCeti.W1p volume Ω 2) :
    integralFunctional Ω hΩ v = ∫ x in (Ω : Set E), TauCeti.W1p.value v x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  simp only [integralFunctional, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p.valueL_apply]
  rw [inner_forcing_value_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) (1 : ℝ)] with x hx
  rw [hx, Function.const_apply, one_mul]

/-- The zero-mean subspace $V = \{v \in H^1(\Omega) \mid \int_\Omega v \, dx = 0\}$ on a bounded
open domain $\Omega$ (`main.tex`, line 429). -/
def zeroMeanH1 (Ω : Opens E) (hΩ : IsBounded (Ω : Set E)) :
    Submodule ℝ (TauCeti.W1p volume Ω 2) :=
  (integralFunctional Ω hΩ).ker

/-- Membership in `zeroMeanH1 Ω hΩ` is vanishing of the integral over $\Omega$. -/
@[simp]
theorem mem_zeroMeanH1 {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {v : TauCeti.W1p volume Ω 2} :
    v ∈ zeroMeanH1 Ω hΩ ↔ ∫ x in (Ω : Set E), TauCeti.W1p.value v x = 0 := by
  rw [zeroMeanH1, LinearMap.mem_ker]
  exact (integralFunctional_apply Ω hΩ v).symm ▸ Iff.rfl

/-- The zero-mean subspace `zeroMeanH1 Ω hΩ` is closed in $H^1(\Omega)$. -/
theorem isClosed_zeroMeanH1 (Ω : Opens E) (hΩ : IsBounded (Ω : Set E)) :
    IsClosed (zeroMeanH1 Ω hΩ : Set (TauCeti.W1p volume Ω 2)) :=
  (integralFunctional Ω hΩ).isClosed_ker

/-- `zeroMeanH1 Ω hΩ` is a complete Hilbert subspace of $H^1(\Omega)$. -/
instance instCompleteSpaceZeroMeanH1 {Ω : Opens E} (hΩ : IsBounded (Ω : Set E)) :
    CompleteSpace (zeroMeanH1 Ω hΩ) :=
  (isClosed_zeroMeanH1 Ω hΩ).completeSpace_coe

/-- Local `NormedAddCommGroup` instance on $W^{1,2}(\Omega)$. -/
@[instance_reducible]
local instance instNormedAddCommGroupW1p (Ω : Opens E) :
    NormedAddCommGroup (TauCeti.W1p volume Ω 2) :=
  (TauCeti.w1pSubmodule volume Ω 2).toSubmodule.normedAddCommGroup

/-- Local `InnerProductSpace ℝ` instance on $W^{1,2}(\Omega)$. -/
@[instance_reducible]
local instance instInnerProductSpaceW1p (Ω : Opens E) :
    InnerProductSpace ℝ (TauCeti.W1p volume Ω 2) :=
  (TauCeti.w1pSubmodule volume Ω 2).toSubmodule.innerProductSpace

/-- Local `NormedAddCommGroup` instance on the zero-mean subspace `zeroMeanH1 Ω hΩ`. -/
@[instance_reducible]
local instance instNormedAddCommGroupZeroMeanH1 (Ω : Opens E) (hΩ : IsBounded (Ω : Set E)) :
    NormedAddCommGroup (zeroMeanH1 Ω hΩ) :=
  (zeroMeanH1 Ω hΩ).normedAddCommGroup

/-- Local `InnerProductSpace ℝ` instance on the zero-mean subspace `zeroMeanH1 Ω hΩ`. -/
@[instance_reducible]
local instance instInnerProductSpaceZeroMeanH1 (Ω : Opens E) (hΩ : IsBounded (Ω : Set E)) :
    InnerProductSpace ℝ (zeroMeanH1 Ω hΩ) :=
  (zeroMeanH1 Ω hΩ).innerProductSpace

private def zeroMeanGradientL (Ω : Opens E) (hΩ : IsBounded (Ω : Set E)) :
    zeroMeanH1 Ω hΩ →L[ℝ] Lp E 2 (volume.restrict (Ω : Set E)) :=
  TauCeti.W1p.gradientL.comp (zeroMeanH1 Ω hΩ).subtypeL

private def zeroMeanValueL (Ω : Opens E) (hΩ : IsBounded (Ω : Set E)) :
    zeroMeanH1 Ω hΩ →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  TauCeti.W1p.valueL.comp (zeroMeanH1 Ω hΩ).subtypeL

/-- The continuous gradient bilinear form $a(u, v) = \int_\Omega \nabla u \cdot \nabla v \, dx$
restricted to the zero-mean subspace $V$ (`main.tex`, lines 431–435). -/
def neumannBilinearForm (Ω : Opens E) (hΩ : IsBounded (Ω : Set E)) :
    zeroMeanH1 Ω hΩ →L[ℝ] zeroMeanH1 Ω hΩ →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp E 2 (volume.restrict (Ω : Set E)))).bilinearComp
    (zeroMeanGradientL Ω hΩ) (zeroMeanGradientL Ω hΩ)

/-- Evaluation of `neumannBilinearForm` as the $L^2$ inner product of weak gradients. -/
@[simp]
theorem neumannBilinearForm_apply (Ω : Opens E) (hΩ : IsBounded (Ω : Set E))
    (u v : zeroMeanH1 Ω hΩ) :
    neumannBilinearForm Ω hΩ u v =
      ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
  simp only [neumannBilinearForm, zeroMeanGradientL, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.W1p.gradientL_apply,
    Submodule.coe_subtypeL, Submodule.subtype_apply]

/-- Integral formula $a(u, v) = \int_\Omega \nabla u \cdot \nabla v \, dx$ for
`neumannBilinearForm`. -/
theorem neumannBilinearForm_eq_setIntegral (Ω : Opens E) (hΩ : IsBounded (Ω : Set E))
    (u v : zeroMeanH1 Ω hΩ) :
    neumannBilinearForm Ω hΩ u v =
      ∫ x in (Ω : Set E),
        inner ℝ (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x)
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x) := by
  rw [neumannBilinearForm_apply, inner_gradient_eq_setIntegral]

/-- The bounded forcing functional $\ell(v) = \int_\Omega f \cdot v \, dx$ on the zero-mean
subspace $V$ (`main.tex`, line 435). -/
def neumannForcing (Ω : Opens E) (hΩ : IsBounded (Ω : Set E))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    StrongDual ℝ (zeroMeanH1 Ω hΩ) :=
  (innerSL ℝ f).comp (zeroMeanValueL Ω hΩ)

/-- Evaluation of `neumannForcing` as the $L^2$ inner product against $f$. -/
@[simp]
theorem neumannForcing_apply (Ω : Opens E) (hΩ : IsBounded (Ω : Set E))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (v : zeroMeanH1 Ω hΩ) :
    neumannForcing Ω hΩ f v = ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
  simp only [neumannForcing, zeroMeanValueL, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p.valueL_apply, Submodule.coe_subtypeL, Submodule.subtype_apply]

/-- Integral formula $\ell(v) = \int_\Omega f \cdot v \, dx$ for `neumannForcing`. -/
theorem neumannForcing_eq_setIntegral (Ω : Opens E) (hΩ : IsBounded (Ω : Set E))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (v : zeroMeanH1 Ω hΩ) :
    neumannForcing Ω hΩ f v =
      ∫ x in (Ω : Set E), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by
  rw [neumannForcing_apply]
  exact inner_forcing_value_eq_setIntegral f v

/-- Operator-norm bound $\|\ell\|_{V^*} \le \|f\|_{L^2(\Omega)}$ for the Neumann forcing
functional (`main.tex`, line 435). -/
theorem norm_neumannForcing_le (Ω : Opens E) (hΩ : IsBounded (Ω : Set E))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ‖neumannForcing Ω hΩ f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
  rw [neumannForcing_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le (v : TauCeti.W1p volume Ω 2))
    (norm_nonneg f)

/-- **Coercivity of the Neumann gradient bilinear form on $V$** (`main.tex`, lines 431–435).
Whenever the zero-mean Poincaré inequality $\|v\|_{L^2} \le C_P \|\nabla v\|_{L^2}$ holds on
$V = \mathrm{zeroMeanH1}(\Omega)$, the gradient bilinear form is coercive on $V$ with constant
$(C_P^2 + 1)^{-1}$. -/
theorem neumannBilinearForm_isCoercive_of_poincare {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    (hpoinc : ∃ C_P > 0, ∀ v ∈ zeroMeanH1 Ω hΩ,
      ‖TauCeti.W1p.value v‖ ≤ C_P * ‖TauCeti.W1p.gradient v‖) :
    IsCoercive (neumannBilinearForm Ω hΩ) := by
  obtain ⟨C_P, hCP, hbound⟩ := hpoinc
  have hdenom : 0 < C_P ^ 2 + 1 := by positivity
  refine ⟨(C_P ^ 2 + 1)⁻¹, inv_pos.mpr hdenom, fun v ↦ ?_⟩
  have hval : ‖TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)‖ ≤
      C_P * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ := hbound v.1 v.2
  have hval_sq : ‖TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      C_P ^ 2 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hval 2
    simpa [mul_pow] using hsq
  have hnorm_sq : ‖v‖ ^ 2 ≤
      (C_P ^ 2 + 1) * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    rw [← Submodule.norm_coe v, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    nlinarith
  have hdiag : neumannBilinearForm Ω hΩ v v =
      ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    rw [neumannBilinearForm_apply, real_inner_self_eq_norm_sq]
  rw [hdiag, mul_assoc, ← sq, inv_mul_le_iff₀ hdenom]
  exact hnorm_sq

private theorem sub_average_const_mem_zeroMeanH1 {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) (v : TauCeti.W1p volume Ω 2) :
    have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
      isFiniteMeasure_restrict_of_isBounded hΩ
    v - TauCeti.W1p.const (⨍ y in (Ω : Set E), TauCeti.W1p.value v y) ∈ zeroMeanH1 Ω hΩ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  rw [mem_zeroMeanH1]
  set c : ℝ := ⨍ y in (Ω : Set E), TauCeti.W1p.value v y
  have hv_ae :
      TauCeti.W1p.value (v - TauCeti.W1p.const c)
        =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ TauCeti.W1p.value v x - c := by
    filter_upwards [TauCeti.W1p.value_sub_ae v (TauCeti.W1p.const c),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) c] with x hsub hc
    rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc, Function.const_apply]
  rw [integral_congr_ae hv_ae,
    integral_sub ((Lp.memLp (TauCeti.W1p.value v)).integrable one_le_two) (integrable_const c),
    setIntegral_const, smul_eq_mul]
  by_cases hvol : volume (Ω : Set E) = 0
  · have hres : volume.restrict (Ω : Set E) = 0 := Measure.restrict_eq_zero.2 hvol
    simp [hres, measureReal_def, hvol]
  · have hpos : volume.real (Ω : Set E) ≠ 0 :=
      (ENNReal.toReal_pos hvol hΩ.measure_lt_top.ne).ne'
    have hc_def : c = (volume.real (Ω : Set E))⁻¹ * ∫ y in (Ω : Set E), TauCeti.W1p.value v y := by
      simp [c, setAverage_eq, smul_eq_mul]
    rw [hc_def, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul, sub_self]

/-- **Poincaré-to-Neumann Lax–Milgram theorem** (`main.tex`, lines 427–436). On a bounded open
domain $\Omega$ admitting a Poincaré inequality on the zero-mean subspace $V$, for every
$f \in L^2(\Omega)$ satisfying the compatibility condition $\int_\Omega f \, dx = 0$, there exists
a unique $u \in V$ solving `IsWeakNeumannPoisson Ω f u` (against all test functions in
$H^1(\Omega)$). -/
theorem neumann_poisson_existsUnique_zeroMean_of_poincare {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    (hpoinc : ∃ C_P > 0, ∀ v ∈ zeroMeanH1 Ω hΩ,
      ‖TauCeti.W1p.value v‖ ≤ C_P * ‖TauCeti.W1p.gradient v‖)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∫ x in (Ω : Set E), f x = 0) :
    ∃! u : zeroMeanH1 Ω hΩ, IsWeakNeumannPoisson Ω f (u : TauCeti.W1p volume Ω 2) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  have hcoerc : IsCoercive (neumannBilinearForm Ω hΩ) :=
    neumannBilinearForm_isCoercive_of_poincare hΩ hpoinc
  have hiff : ∀ u : zeroMeanH1 Ω hΩ,
      IsWeakNeumannPoisson Ω f (u : TauCeti.W1p volume Ω 2) ↔
        ∀ v : zeroMeanH1 Ω hΩ, neumannBilinearForm Ω hΩ u v = neumannForcing Ω hΩ f v := by
    intro u
    refine ⟨fun hu v ↦ ?_, fun hu v ↦ ?_⟩
    · rw [neumannBilinearForm_eq_setIntegral, neumannForcing_eq_setIntegral]
      exact hu v.1
    · set c : ℝ := ⨍ y in (Ω : Set E), TauCeti.W1p.value v y
      let v₀ : zeroMeanH1 Ω hΩ :=
        ⟨v - TauCeti.W1p.const c, sub_average_const_mem_zeroMeanH1 hΩ v⟩
      have hv₀_eq := hu v₀
      rw [neumannBilinearForm_eq_setIntegral, neumannForcing_eq_setIntegral] at hv₀_eq
      have hgrad : TauCeti.W1p.gradient (v₀ : TauCeti.W1p volume Ω 2) = TauCeti.W1p.gradient v := by
        change TauCeti.W1p.gradient (v - TauCeti.W1p.const c) = _
        rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, sub_zero]
      have hval_ae :
          (fun x ↦ f x * TauCeti.W1p.value (v₀ : TauCeti.W1p volume Ω 2) x)
            =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ f x * TauCeti.W1p.value v x - c * f x := by
        filter_upwards [TauCeti.W1p.value_sub_ae v (TauCeti.W1p.const c),
          Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) c] with x hsub hc
        change f x * TauCeti.W1p.value (v - TauCeti.W1p.const c) x = _
        rw [hsub, Pi.sub_apply, TauCeti.W1p.value_const, hc, Function.const_apply]
        ring
      have hrhs :
          ∫ x in (Ω : Set E), f x * TauCeti.W1p.value (v₀ : TauCeti.W1p volume Ω 2) x =
            ∫ x in (Ω : Set E), f x * TauCeti.W1p.value v x := by
        have hint1 :
            Integrable (fun x ↦ f x * TauCeti.W1p.value v x) (volume.restrict (Ω : Set E)) :=
          (Lp.memLp f).integrable_mul (Lp.memLp (TauCeti.W1p.value v))
        have hint2 : Integrable (fun x ↦ c * f x) (volume.restrict (Ω : Set E)) :=
          ((Lp.memLp f).integrable one_le_two).const_mul c
        rw [integral_congr_ae hval_ae, integral_sub hint1 hint2, integral_const_mul, hf, mul_zero,
          sub_zero]
      rw [hgrad, hrhs] at hv₀_eq
      exact hv₀_eq
  simpa only [hiff] using hcoerc.existsUnique_forall_eq (neumannForcing Ω hΩ f)

/-! #### Concrete Geometric Instantiations: Convex and Lipschitz Domains -/

private theorem poincare_zeroMean_of_eLpNorm_sub_setAverage {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v : TauCeti.W1p volume Ω 2,
      eLpNorm (fun x ↦ TauCeti.W1p.value v x - ⨍ y in (Ω : Set E), TauCeti.W1p.value v y)
        2 (volume.restrict (Ω : Set E)) ≤ ENNReal.ofReal C * ‖TauCeti.W1p.gradient v‖ₑ) :
    ∃ C_P > 0, ∀ v ∈ zeroMeanH1 Ω hΩ,
      ‖TauCeti.W1p.value v‖ ≤ C_P * ‖TauCeti.W1p.gradient v‖ := by
  refine ⟨C + 1, by linarith, fun v hv ↦ ?_⟩
  have havg : ⨍ y in (Ω : Set E), TauCeti.W1p.value v y = 0 := by
    rw [setAverage_eq, (mem_zeroMeanH1 hΩ).mp hv, smul_zero]
  have h1 := hbound v
  simp only [havg, sub_zero] at h1
  have h2 : ‖TauCeti.W1p.value v‖ ≤ C * ‖TauCeti.W1p.gradient v‖ := by
    rw [Lp.norm_def, ← toReal_eNorm (TauCeti.W1p.gradient v),
      ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) h1
  nlinarith [norm_nonneg (TauCeti.W1p.gradient v)]

private theorem poincare_zeroMean_of_measure_zero {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) (hvol : volume (Ω : Set E) = 0) :
    ∃ C_P > 0, ∀ v ∈ zeroMeanH1 Ω hΩ,
      ‖TauCeti.W1p.value v‖ ≤ C_P * ‖TauCeti.W1p.gradient v‖ := by
  refine ⟨1, one_pos, fun v _ ↦ ?_⟩
  have hres : volume.restrict (Ω : Set E) = 0 := Measure.restrict_eq_zero.2 hvol
  have hzero : ‖TauCeti.W1p.value v‖ = 0 := by
    let g : E → ℝ := TauCeti.W1p.value v
    rw [Lp.norm_def]
    change (eLpNorm g 2 (volume.restrict (Ω : Set E))).toReal = 0
    rw [hres, eLpNorm_measure_zero, ENNReal.toReal_zero]
  rw [hzero, one_mul]
  exact norm_nonneg _

/-- **Existence and uniqueness of the zero-mean weak Neumann solution on any bounded convex open
domain** (`main.tex`, lines 427–436). -/
theorem neumann_poisson_existsUnique_zeroMean_of_convex {Ω : Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (hΩ : IsBounded (Ω : Set E))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∫ x in (Ω : Set E), f x = 0) :
    ∃! u : zeroMeanH1 Ω hΩ, IsWeakNeumannPoisson Ω f (u : TauCeti.W1p volume Ω 2) := by
  refine neumann_poisson_existsUnique_zeroMean_of_poincare hΩ ?_ hf
  by_cases hvol : volume (Ω : Set E) = 0
  · exact poincare_zeroMean_of_measure_zero hΩ hvol
  · set C : ℝ :=
      volume.real (ball (0 : E) 1) * diam (Ω : Set E) ^ (Module.finrank ℝ E + 1) /
        volume.real (Ω : Set E)
    refine poincare_zeroMean_of_eLpNorm_sub_setAverage hΩ (C := C) (by positivity) fun v ↦ ?_
    exact TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex (p := 2) ENNReal.ofNat_ne_top
      hconv hΩ Ω.isOpen.measurableSet.nullMeasurableSet subset_rfl hvol v

/-- **Solvability characterization of the weak Neumann Poisson problem on a bounded convex open
domain** (`main.tex`, lines 422–436, 447). -/
theorem exists_isWeakNeumannPoisson_iff_of_convex {Ω : Opens E}
    (hconv : Convex ℝ (Ω : Set E)) (hΩ : IsBounded (Ω : Set E))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))} :
    (∃ u : TauCeti.W1p volume Ω 2, IsWeakNeumannPoisson Ω f u) ↔
      ∫ x in (Ω : Set E), f x = 0 :=
  ⟨fun ⟨_, hu⟩ ↦ neumann_poisson_compatibility hΩ hu, fun hf ↦
    let ⟨u, hu, _⟩ := neumann_poisson_existsUnique_zeroMean_of_convex hconv hΩ hf
    ⟨u.1, hu⟩⟩

/-- **Existence and uniqueness of the zero-mean weak Neumann solution on any bounded connected
Lipschitz domain** (`main.tex`, lines 427–436). -/
theorem neumann_poisson_existsUnique_zeroMean_of_isLipschitzDomainWith
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hLip : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hΩ : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))}
    (hf : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), f x = 0) :
    ∃! u : zeroMeanH1 Ω hΩ, IsWeakNeumannPoisson Ω f (u : TauCeti.W1p volume Ω 2) := by
  refine neumann_poisson_existsUnique_zeroMean_of_poincare hΩ ?_ hf
  by_cases hvol : volume (Ω : Set (WithLp 2 (ℝ × E))) = 0
  · exact poincare_zeroMean_of_measure_zero hΩ hvol
  · obtain ⟨C, hC, hbound⟩ :=
      TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith
        (p := 2) hLip hΩ hconn subset_rfl hvol
    exact poincare_zeroMean_of_eLpNorm_sub_setAverage hΩ hC hbound

/-- **Solvability characterization of the weak Neumann Poisson problem on a bounded connected
Lipschitz domain** (`main.tex`, lines 422–436, 447). -/
theorem exists_isWeakNeumannPoisson_iff_of_isLipschitzDomainWith
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hLip : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hΩ : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))} :
    (∃ u : TauCeti.W1p volume Ω 2, IsWeakNeumannPoisson Ω f u) ↔
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), f x = 0 :=
  ⟨fun ⟨_, hu⟩ ↦ neumann_poisson_compatibility hΩ hu, fun hf ↦
    let ⟨u, hu, _⟩ :=
      neumann_poisson_existsUnique_zeroMean_of_isLipschitzDomainWith hLip hΩ hconn hf
    ⟨u.1, hu⟩⟩

end NeumannPoisson

end Papers.arxiv_2606_14994
