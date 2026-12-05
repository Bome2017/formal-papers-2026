module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Radial Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for
   Multidimensional Singularities", arXiv:2602.08419 (v2), https://arxiv.org/abs/2602.08419v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Flux

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Papers.arxiv_2602_08419.RadialCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# 3D Punctured-Cube Poisson Problem, Gauss Flux Law, and PINN Loss Functions

This module formalizes the 3D bounded-domain punctured-cube Poisson problem, the singular-smooth
solution decomposition, Gauss's law puncture flux identities, and the physics-informed neural
network (PINN) training losses and evaluation metrics from N'guessan and Kim, *Radial
Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for Multidimensional
Singularities* (`arXiv:2602.08419v2`).

## Main declarations

* **Domains & Coulomb potentials**: `Papers.arxiv_2602_08419.cubeDomain`,
  `Papers.arxiv_2602_08419.puncturedCubeDomain`, `Papers.arxiv_2602_08419.coulombPotential3D`,
  `Papers.arxiv_2602_08419.coulombSuperposition`.
* **Singular-smooth decomposition**:
  `Papers.arxiv_2602_08419.harmonicOnNhd_singularSmooth_puncturedCube`,
  `Papers.arxiv_2602_08419.singularSmooth_eq_zero_on_boundary`.
* **Gauss's law puncture flux identity**: `Papers.arxiv_2602_08419.sphereOutwardFlux`,
  `Papers.arxiv_2602_08419.sphereOutwardFlux_coulombPotential3D`,
  `Papers.arxiv_2602_08419.sphereOutwardFlux_eq_zero_of_harmonicOnNhd`,
  `Papers.arxiv_2602_08419.sphereOutwardFlux_singularSmooth`,
  `Papers.arxiv_2602_08419.sphereOutwardFlux_radial_power_sum_3d`.
* **PINN losses & evaluation metrics**: `Papers.arxiv_2602_08419.empiricalMSE`,
  `Papers.arxiv_2602_08419.pinnPDELoss`, `Papers.arxiv_2602_08419.pinnBCLoss`,
  `Papers.arxiv_2602_08419.pinnFluxLoss`,
  `Papers.arxiv_2602_08419.pinnFluxLoss_coulombPotential3D_eq_zero`,
  `Papers.arxiv_2602_08419.pinnTotalLoss`, `Papers.arxiv_2602_08419.discreteL2Norm`,
  `Papers.arxiv_2602_08419.relL2Error`, `Papers.arxiv_2602_08419.gaussFluxError`.

## Source correspondence

* Appendix D (`sec:exp3d`, Eqs. (53)–(69)): `cubeDomain`, `puncturedCubeDomain`,
  `coulombPotential3D`, `coulombSuperposition`, `harmonicOnNhd_singularSmooth_puncturedCube`,
  `singularSmooth_eq_zero_on_boundary`, `sphereOutwardFlux`,
  `sphereOutwardFlux_coulombPotential3D`, `sphereOutwardFlux_eq_zero_of_harmonicOnNhd`,
  `sphereOutwardFlux_singularSmooth`, `sphereOutwardFlux_radial_power_sum_3d`, `empiricalMSE`,
  `pinnPDELoss`, `pinnBCLoss`, `pinnFluxLoss`, `pinnTotalLoss`, `relL2Error`, `gaussFluxError`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_08419

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Cube and Punctured-Cube Domains -/

section Domains

/-- The closed hypercube domain $\Omega = [-1, 1]^d \subset \mathbb{R}^d$. -/
def cubeDomain (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional expansion of `cubeDomain`. -/
theorem cubeDomain_def (d : ℕ) :
    cubeDomain d = {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Membership characterization for `cubeDomain`. -/
@[simp, grind =]
theorem mem_cubeDomain_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeDomain d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- The origin belongs to `cubeDomain d`. -/
theorem zero_mem_cubeDomain (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ cubeDomain d := by
  simp [cubeDomain_def]

/-- `cubeDomain d` is nonempty for every dimension $d \in \mathbb{N}$. -/
theorem nonempty_cubeDomain (d : ℕ) : (cubeDomain d).Nonempty :=
  ⟨0, zero_mem_cubeDomain d⟩

/-- `cubeDomain d` is closed in $\mathbb{R}^d$. -/
theorem isClosed_cubeDomain (d : ℕ) : IsClosed (cubeDomain d) := by
  have heq : cubeDomain d =
      ⋂ i : Fin d,
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (-1) 1 := by
    ext x
    simp [cubeDomain_def]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- `cubeDomain d` is bounded in $\mathbb{R}^d$. -/
theorem isBounded_cubeDomain (d : ℕ) : Bornology.IsBounded (cubeDomain d) := by
  have hsub : cubeDomain d ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖x i‖ ^ 2
          ≤ ∑ _ : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            have hi := mem_cubeDomain_iff.mp hx i
            nlinarith [hi.1, hi.2]
        _ = (d : ℝ) := by simp
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt d := Real.sqrt_le_sqrt hsq
  exact Metric.isBounded_closedBall.subset hsub

/-- `cubeDomain d` is compact in $\mathbb{R}^d$. -/
theorem isCompact_cubeDomain (d : ℕ) : IsCompact (cubeDomain d) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cubeDomain d) (isBounded_cubeDomain d)

/-- `cubeDomain d` is Borel measurable in $\mathbb{R}^d$. -/
theorem measurableSet_cubeDomain (d : ℕ) : MeasurableSet (cubeDomain d) :=
  (isClosed_cubeDomain d).measurableSet

/-- The punctured cube domain
$\Omega_\varepsilon = [-1, 1]^d \setminus \bigcup_{j=1}^J B_\varepsilon(c_j)$
excluding open balls of radius $\varepsilon$ around the $J$ singularity centers. -/
def puncturedCubeDomain (d J : ℕ) (c : Fin J → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  cubeDomain d \ ⋃ j : Fin J, Metric.ball (c j) ε

/-- Definitional expansion of `puncturedCubeDomain`. -/
theorem puncturedCubeDomain_def (d J : ℕ) (c : Fin J → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    puncturedCubeDomain d J c ε = cubeDomain d \ ⋃ j : Fin J, Metric.ball (c j) ε := rfl

/-- Membership characterization for `puncturedCubeDomain`. -/
@[simp, grind =]
theorem mem_puncturedCubeDomain_iff {d J : ℕ} {c : Fin J → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ puncturedCubeDomain d J c ε ↔ x ∈ cubeDomain d ∧ ∀ j : Fin J, ε ≤ dist x (c j) := by
  simp [puncturedCubeDomain_def]

/-- `puncturedCubeDomain` is contained in `cubeDomain`. -/
theorem puncturedCubeDomain_subset_cubeDomain (d J : ℕ)
    (c : Fin J → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    puncturedCubeDomain d J c ε ⊆ cubeDomain d :=
  Set.sdiff_subset

/-- For $\varepsilon > 0$, `puncturedCubeDomain` avoids all singularity centers $c_j$. -/
theorem puncturedCubeDomain_subset_compl_range {d J : ℕ}
    (c : Fin J → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    puncturedCubeDomain d J c ε ⊆ (Set.range c)ᶜ := by
  rintro x hx ⟨j, rfl⟩
  have hle := (mem_puncturedCubeDomain_iff.mp hx).2 j
  rw [dist_self] at hle
  linarith

/-- `puncturedCubeDomain` is closed in $\mathbb{R}^d$. -/
theorem isClosed_puncturedCubeDomain (d J : ℕ)
    (c : Fin J → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsClosed (puncturedCubeDomain d J c ε) :=
  (isClosed_cubeDomain d).sdiff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)

/-- `puncturedCubeDomain` is compact in $\mathbb{R}^d$. -/
theorem isCompact_puncturedCubeDomain (d J : ℕ)
    (c : Fin J → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsCompact (puncturedCubeDomain d J c ε) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_puncturedCubeDomain d J c ε)
    ((isBounded_cubeDomain d).subset (puncturedCubeDomain_subset_cubeDomain d J c ε))

/-- `puncturedCubeDomain` is Borel measurable in $\mathbb{R}^d$. -/
theorem measurableSet_puncturedCubeDomain (d J : ℕ)
    (c : Fin J → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    MeasurableSet (puncturedCubeDomain d J c ε) :=
  (isClosed_puncturedCubeDomain d J c ε).measurableSet

end Domains

/-! ### 2. Coulomb Potentials and Singular-Smooth Decomposition -/

section SingularSmooth

/-- Single-charge 3D Coulomb potential $G(x) = q \cdot G_3(x - c) = \frac{q}{4\pi \|x - c\|}$
defined via `TauCeti.newtonianKernel 3`. -/
def coulombPotential3D (q : ℝ) (c x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  q * TauCeti.newtonianKernel 3 (x - c)

/-- Definitional expansion of `coulombPotential3D`. -/
theorem coulombPotential3D_def (q : ℝ) (c x : EuclideanSpace ℝ (Fin 3)) :
    coulombPotential3D q c x = q * TauCeti.newtonianKernel 3 (x - c) := rfl

/-- Explicit classical formula $G(x) = \frac{q}{4\pi \|x - c\|}$ for `coulombPotential3D`. -/
theorem coulombPotential3D_eq (q : ℝ) (c x : EuclideanSpace ℝ (Fin 3)) :
    coulombPotential3D q c x = q / (4 * Real.pi * ‖x - c‖) := by
  rw [coulombPotential3D_def, TauCeti.newtonianKernel_three, div_eq_mul_inv]

/-- `coulombPotential3D q c` is harmonic at every point $x \neq c$. -/
theorem harmonicAt_coulombPotential3D (q : ℝ) {c x : EuclideanSpace ℝ (Fin 3)} (hxc : x ≠ c) :
    InnerProductSpace.HarmonicAt (coulombPotential3D q c) x := by
  have hfun : coulombPotential3D q c = q • fun y ↦ TauCeti.newtonianKernel 3 (y - c) := rfl
  rw [hfun]
  exact (TauCeti.harmonicAt_newtonianKernel_sub 3 hxc).const_smul

/-- `coulombPotential3D q c` is harmonic on $\mathbb{R}^3 \setminus \{c\}$. -/
theorem harmonicOnNhd_coulombPotential3D (q : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    InnerProductSpace.HarmonicOnNhd (coulombPotential3D q c) ({c}ᶜ) :=
  fun _ hx ↦ harmonicAt_coulombPotential3D q (Set.mem_compl_singleton_iff.mp hx)

/-- Multi-charge 3D Coulomb superposition
$u_{\mathrm{sing}}(x) = \sum_{j=1}^J \frac{q_j}{4\pi \|x - c_j\|}$. -/
def coulombSuperposition {J : ℕ} (q : Fin J → ℝ)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin J, coulombPotential3D (q j) (c j) x

/-- Definitional expansion of `coulombSuperposition`. -/
theorem coulombSuperposition_def {J : ℕ} (q : Fin J → ℝ)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombSuperposition q c x = ∑ j : Fin J, coulombPotential3D (q j) (c j) x := rfl

/-- Explicit classical formula for `coulombSuperposition`. -/
theorem coulombSuperposition_eq {J : ℕ} (q : Fin J → ℝ)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    coulombSuperposition q c x = ∑ j : Fin J, q j / (4 * Real.pi * ‖x - c j‖) := by
  simp only [coulombSuperposition_def, coulombPotential3D_eq]

private lemma harmonicAt_finset_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, InnerProductSpace.HarmonicAt (f i) x) :
    InnerProductSpace.HarmonicAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `coulombSuperposition q c` is harmonic on $\mathbb{R}^3 \setminus \mathrm{range}\,c$. -/
theorem harmonicOnNhd_coulombSuperposition {J : ℕ} (q : Fin J → ℝ)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) :
    InnerProductSpace.HarmonicOnNhd (coulombSuperposition q c) (Set.range c)ᶜ := by
  intro x hx
  have hfun : coulombSuperposition q c = fun y ↦ ∑ j : Fin J, coulombPotential3D (q j) (c j) y :=
    funext (coulombSuperposition_def q c)
  rw [hfun]
  refine harmonicAt_finset_sum Finset.univ fun j _ ↦ ?_
  exact harmonicAt_coulombPotential3D (q j) fun h ↦ hx ⟨j, h.symm⟩

/-- `coulombSuperposition q c` is harmonic on the punctured cube domain $\Omega_\varepsilon$
for every $\varepsilon > 0$. -/
theorem harmonicOnNhd_coulombSuperposition_puncturedCube {J : ℕ} (q : Fin J → ℝ)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    InnerProductSpace.HarmonicOnNhd (coulombSuperposition q c) (puncturedCubeDomain 3 J c ε) :=
  (harmonicOnNhd_coulombSuperposition q c).mono (puncturedCubeDomain_subset_compl_range c hε)

/-- **Singular-smooth interior harmonicity**: if $v$ is harmonic on the cube $\Omega = [-1, 1]^3$
and $\varepsilon > 0$, then $u = u_{\mathrm{sing}} + v$ is harmonic on the punctured cube
$\Omega_\varepsilon$. -/
theorem harmonicOnNhd_singularSmooth_puncturedCube {J : ℕ} (q : Fin J → ℝ)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hv : InnerProductSpace.HarmonicOnNhd v (cubeDomain 3)) :
    InnerProductSpace.HarmonicOnNhd (fun x ↦ coulombSuperposition q c x + v x)
      (puncturedCubeDomain 3 J c ε) :=
  (harmonicOnNhd_coulombSuperposition_puncturedCube q c hε).add
    (hv.mono (puncturedCubeDomain_subset_cubeDomain 3 J c ε))

/-- **Singular-smooth Dirichlet boundary condition**: if $v = -u_{\mathrm{sing}}$ on
$\partial\Omega$, then $u = u_{\mathrm{sing}} + v$ vanishes identically on
$\partial\Omega \setminus \mathrm{range}\,c$. -/
theorem singularSmooth_eq_zero_on_boundary {J : ℕ} (q : Fin J → ℝ)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hv_bc : ∀ x ∈ frontier (cubeDomain 3), v x = -coulombSuperposition q c x) :
    ∀ x ∈ frontier (cubeDomain 3) \ Set.range c,
      coulombSuperposition q c x + v x = 0 := by
  intro x hx
  rw [hv_bc x hx.1, add_neg_cancel]

end SingularSmooth

/-! ### 3. Gauss's Law Puncture Flux Identity -/

section GaussFlux

/-- Outward normal flux $\oint_{\partial B_\varepsilon(c_0)} \nabla w \cdot \mathbf{n}\,dS$
of a function $w : \mathbb{R}^d \to \mathbb{R}$ across the sphere of radius $\varepsilon$
centered at $c_0$. -/
def sphereOutwardFlux (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  ε ^ ((d : ℝ) - 1) *
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u ∂MeasureTheory.volume.toSphere

/-- Definitional expansion of `sphereOutwardFlux`. -/
theorem sphereOutwardFlux_def (d : ℕ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    sphereOutwardFlux d w c₀ ε =
      ε ^ ((d : ℝ) - 1) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u ∂MeasureTheory.volume.toSphere :=
  rfl

/-- Additivity of `sphereOutwardFlux` when both functions are differentiable on the sphere
$\partial B_\varepsilon(c_0)$ with integrable directional derivatives. -/
theorem sphereOutwardFlux_add {d : ℕ} {w₁ w₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c₀ : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hw₁ : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      DifferentiableAt ℝ w₁ (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))))
    (hw₂ : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      DifferentiableAt ℝ w₂ (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))))
    (hint₁ : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      fderiv ℝ w₁ (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u) MeasureTheory.volume.toSphere)
    (hint₂ : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      fderiv ℝ w₂ (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u) MeasureTheory.volume.toSphere) :
    sphereOutwardFlux d (fun x ↦ w₁ x + w₂ x) c₀ ε =
      sphereOutwardFlux d w₁ c₀ ε + sphereOutwardFlux d w₂ c₀ ε := by
  rw [sphereOutwardFlux_def, sphereOutwardFlux_def, sphereOutwardFlux_def]
  have hcongr : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      fderiv ℝ (fun x ↦ w₁ x + w₂ x) (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        fderiv ℝ w₁ (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u +
          fderiv ℝ w₂ (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u := by
    ext u
    change fderiv ℝ (w₁ + w₂) (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u = _
    rw [fderiv_add (hw₁ u) (hw₂ u), add_apply]
  rw [hcongr, integral_add hint₁ hint₂, mul_add]

private lemma integrable_fderiv_sphere_of_harmonicOnNhd {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hsphere : Metric.sphere c₀ |ε| ⊆ U) (hw : InnerProductSpace.HarmonicOnNhd w U) :
    Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u) MeasureTheory.volume.toSphere := by
  let S₁ := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have hfd_cont : ContinuousOn (fderiv ℝ w) U :=
    hw.contDiffOn.continuousOn_fderiv_of_isOpen hU (by norm_num)
  obtain ⟨M, hM⟩ :=
    (isCompact_sphere c₀ |ε|).exists_bound_of_continuousOn (hfd_cont.norm.mono hsphere)
  have hmap_cont : Continuous (fun u : S₁ ↦ c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) :=
    continuous_const.add ((continuous_const (y := ε)).smul continuous_subtype_val)
  have hmap_mem : ∀ u : S₁, c₀ + ε • (u : EuclideanSpace ℝ (Fin d)) ∈ Metric.sphere c₀ |ε| := by
    intro u
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere u, mul_one]
  have hfd : Continuous (fun u : S₁ ↦ fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d)))) :=
    hfd_cont.comp_continuous hmap_cont fun u ↦ hsphere (hmap_mem u)
  have hcont : Continuous (fun u : S₁ ↦
      fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u) :=
    hfd.clm_apply continuous_subtype_val
  refine (integrable_const M).mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  calc ‖fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d))) u‖
      ≤ ‖fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d)))‖ *
          ‖(u : EuclideanSpace ℝ (Fin d))‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d)))‖ := by
        rw [norm_eq_of_mem_sphere u, mul_one]
    _ ≤ ‖‖fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d)))‖‖ := le_abs_self _
    _ ≤ M := hM _ (hmap_mem u)

/-- **(a) Gauss's law for a single 3D Coulomb potential**: for any $\varepsilon > 0$, the outward
flux of $G(x) = \frac{q}{4\pi \|x - c_0\|}$ across $\partial B_\varepsilon(c_0)$ equals $-q$. -/
theorem sphereOutwardFlux_coulombPotential3D (q : ℝ) (c₀ : EuclideanSpace ℝ (Fin 3))
    {ε : ℝ} (hε : 0 < ε) :
    sphereOutwardFlux 3 (coulombPotential3D q c₀) c₀ ε = -q := by
  rw [sphereOutwardFlux_def]
  have hcongr : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      fderiv ℝ (coulombPotential3D q c₀) (c₀ + ε • (u : EuclideanSpace ℝ (Fin 3))) u) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        q * fderiv ℝ (fun y ↦ TauCeti.newtonianKernel 3 (y - c₀))
          (c₀ + ε • (u : EuclideanSpace ℝ (Fin 3))) u := by
    ext u
    have hfun : coulombPotential3D q c₀ = fun y ↦ q * TauCeti.newtonianKernel 3 (y - c₀) :=
      funext (coulombPotential3D_def q c₀)
    have hne : c₀ + ε • (u : EuclideanSpace ℝ (Fin 3)) ≠ c₀ := by
      intro h
      have h0 : ε • (u : EuclideanSpace ℝ (Fin 3)) = 0 := by
        have h' := congr_arg (fun v ↦ v - c₀) h
        simpa using h'
      have hu0 : (u : EuclideanSpace ℝ (Fin 3)) = 0 :=
        (smul_eq_zero.mp h0).resolve_left hε.ne'
      have hnorm := norm_eq_of_mem_sphere u
      rw [hu0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hdiff : DifferentiableAt ℝ (fun y ↦ TauCeti.newtonianKernel 3 (y - c₀))
        (c₀ + ε • (u : EuclideanSpace ℝ (Fin 3))) :=
      (TauCeti.hasFDerivAt_newtonianKernel_sub 3 (by norm_num) hne).differentiableAt
    rw [hfun, fderiv_const_mul hdiff, smul_apply, smul_eq_mul]
  rw [hcongr, integral_const_mul, mul_left_comm,
    TauCeti.integral_fderiv_newtonianKernel_sub_sphere_normal 3 (by norm_num) (by norm_num) hε]
  ring

private lemma exists_radius_gt_closedBall_subset_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {c₀ : E} {ε : ℝ} (hε : 0 ≤ ε) {U : Set E}
    (hU : IsOpen U) (hsub : Metric.closedBall c₀ ε ⊆ U) :
    ∃ R : ℝ, ε < R ∧ Metric.closedBall c₀ R ⊆ U := by
  classical
  have hcover_ex : ∀ x ∈ Metric.closedBall c₀ ε, ∃ r : ℝ, 0 < r ∧ Metric.ball x (2 * r) ⊆ U := by
    intro x hx
    obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU x (hsub hx)
    exact ⟨r / 2, half_pos hr0, by simpa [two_mul] using hrU⟩
  choose r hr_pos hr_sub using fun x (hx : x ∈ Metric.closedBall c₀ ε) ↦ hcover_ex x hx
  let U_ball : E → Set E := fun x ↦
    if hx : x ∈ Metric.closedBall c₀ ε then Metric.ball x (r x hx) else ∅
  have hU_open : ∀ x, IsOpen (U_ball x) := fun x ↦ by
    dsimp only [U_ball]
    split_ifs
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  have hU_cover : Metric.closedBall c₀ ε ⊆ ⋃ x, U_ball x := fun x hx ↦
    Set.mem_iUnion.mpr ⟨x, by
      simp only [U_ball, hx, ↓reduceDIte]
      exact Metric.mem_ball_self (hr_pos x hx)⟩
  obtain ⟨t, ht_sub⟩ := (isCompact_closedBall c₀ ε).elim_finite_subcover U_ball hU_open hU_cover
  let t' : Finset E := t.filter (fun x ↦ x ∈ Metric.closedBall c₀ ε)
  have ht'_sub : Metric.closedBall c₀ ε ⊆ ⋃ x ∈ t', U_ball x := by
    intro z hz
    obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht_sub hz)
    have hx_cb : x ∈ Metric.closedBall c₀ ε := by
      by_contra hnot
      dsimp only [U_ball] at hzx
      split_ifs at hzx
      exact hzx
    exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hxt, hx_cb⟩, hzx⟩
  have ht'_ne : t'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem := ht'_sub (Metric.mem_closedBall_self hε)
    simp [hemp] at hmem
  let r' : E → ℝ := fun x ↦ if hx : x ∈ Metric.closedBall c₀ ε then r x hx else 1
  have hr'_pos : ∀ x ∈ t', 0 < r' x := fun x hx ↦ by
    have hx_cb := (Finset.mem_filter.mp hx).2
    simp only [r', hx_cb, ↓reduceDIte]
    exact hr_pos x hx_cb
  let δ : ℝ := t'.inf' ht'_ne r'
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht'_ne).mpr hr'_pos
  refine ⟨ε + δ / 2, by linarith, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall] at hy
  rcases le_or_gt (dist y c₀) ε with hle | hgt
  · exact hsub (Metric.mem_closedBall.mpr hle)
  · have hdy_pos : 0 < dist y c₀ := lt_of_le_of_lt hε hgt
    let z : E := c₀ + (ε / dist y c₀) • (y - c₀)
    have hz_dist : dist z c₀ = ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hε hdy_pos.le), ← dist_eq_norm,
        div_mul_cancel₀ _ hdy_pos.ne']
    have hz_mem : z ∈ Metric.closedBall c₀ ε := Metric.mem_closedBall.mpr hz_dist.le
    obtain ⟨x, hxt', hzx⟩ := Set.mem_iUnion₂.mp (ht'_sub hz_mem)
    have hx_cb : x ∈ Metric.closedBall c₀ ε := (Finset.mem_filter.mp hxt').2
    simp only [U_ball, hx_cb, ↓reduceDIte, Metric.mem_ball] at hzx
    have hδ_le : δ ≤ r x hx_cb := by
      have hle' := Finset.inf'_le r' hxt'
      simpa only [r', hx_cb, ↓reduceDIte] using hle'
    have hyz : dist y z ≤ δ / 2 := by
      have heq : y - z = (1 - ε / dist y c₀) • (y - c₀) := by
        dsimp only [z]
        rw [sub_smul, one_smul]
        abel
      rw [dist_eq_norm, heq, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hdy_pos).mpr hgt.le)),
        ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ hdy_pos.ne']
      linarith
    have hyx : dist y x < 2 * r x hx_cb := by
      calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
        _ < δ / 2 + r x hx_cb := by linarith
        _ ≤ r x hx_cb / 2 + r x hx_cb := by linarith
        _ < 2 * r x hx_cb := by linarith [hr_pos x hx_cb]
    exact hr_sub x hx_cb (Metric.mem_ball.mpr hyx)

/-- **(b) Vanishing of outward sphere flux for harmonic functions**: for `1 ≤ d`, `0 < ε`,
open `U` with `Metric.closedBall c₀ ε ⊆ U`, and `InnerProductSpace.HarmonicOnNhd w U`,
the outward flux of `w` across $\partial B_\varepsilon(c_0)$ vanishes identically. -/
theorem sphereOutwardFlux_eq_zero_of_harmonicOnNhd {d : ℕ} (hd : 1 ≤ d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 < ε) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hsub : Metric.closedBall c₀ ε ⊆ U) (hw : InnerProductSpace.HarmonicOnNhd w U) :
    sphereOutwardFlux d w c₀ ε = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨R, hεR, hR_sub⟩ := exists_radius_gt_closedBall_subset_open hε.le hU hsub
  let δ : ℝ := min (ε / 2) ((R - ε) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hεR))
  have hs_pos : ∀ s ∈ Metric.ball ε δ, 0 < s := fun s hs ↦ by
    have hdist : @dist ℝ _ s ε < δ := Metric.mem_ball.mp hs
    rw [Real.dist_eq, abs_lt] at hdist
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hs_lt_R : ∀ s ∈ Metric.ball ε δ, s < R := fun s hs ↦ by
    have hdist : @dist ℝ _ s ε < δ := Metric.mem_ball.mp hs
    rw [Real.dist_eq, abs_lt] at hdist
    have hδ_le : δ ≤ (R - ε) / 2 := min_le_right _ _
    linarith
  let S₁ := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let μ : Measure S₁ := MeasureTheory.volume.toSphere
  have hmem_cb : ∀ s ∈ Metric.ball ε δ, ∀ u : S₁,
      c₀ + s • (u : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall c₀ R := by
    intro s hs u
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hs_pos s hs).le, norm_eq_of_mem_sphere u, mul_one]
    exact (hs_lt_R s hs).le
  have hw_cont : ContinuousOn w U := hw.continuousOn
  have hfderiv_cont : ContinuousOn (fderiv ℝ w) U :=
    hw.contDiffOn.continuousOn_fderiv_of_isOpen hU (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall c₀ R).exists_bound_of_continuousOn (hw_cont.mono hR_sub)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall c₀ R).exists_bound_of_continuousOn (hfderiv_cont.norm.mono hR_sub)
  let F : ℝ → S₁ → ℝ := fun s u ↦ w (c₀ + s • (u : EuclideanSpace ℝ (Fin d)))
  let F' : ℝ → S₁ → ℝ :=
    fun s u ↦ fderiv ℝ w (c₀ + s • (u : EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d))
  have hmap_cont : ∀ s : ℝ, Continuous (fun u : S₁ ↦ c₀ + s • (u : EuclideanSpace ℝ (Fin d))) :=
    fun s ↦ continuous_const.add ((continuous_const (y := s)).smul continuous_subtype_val)
  have hF_meas : ∀ᶠ s in 𝓝 ε, AEStronglyMeasurable (F s) μ := by
    filter_upwards [Metric.ball_mem_nhds ε hδ_pos] with s hs
    exact (hw_cont.comp_continuous (hmap_cont s)
      fun u ↦ hR_sub (hmem_cb s hs u)).aestronglyMeasurable
  have hF_int : Integrable (F ε) μ := by
    have hε_mem : ε ∈ Metric.ball ε δ := Metric.mem_ball_self hδ_pos
    have hcont : Continuous (F ε) :=
      hw_cont.comp_continuous (hmap_cont ε) fun u ↦ hR_sub (hmem_cb ε hε_mem u)
    refine (integrable_const C).mono' hcont.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    exact hC _ (hmem_cb ε hε_mem u)
  have hF'_meas : AEStronglyMeasurable (F' ε) μ := by
    have hε_mem : ε ∈ Metric.ball ε δ := Metric.mem_ball_self hδ_pos
    have hfd : Continuous (fun u : S₁ ↦ fderiv ℝ w (c₀ + ε • (u : EuclideanSpace ℝ (Fin d)))) :=
      hfderiv_cont.comp_continuous (hmap_cont ε) fun u ↦ hR_sub (hmem_cb ε hε_mem u)
    have hcont : Continuous (F' ε) := hfd.clm_apply continuous_subtype_val
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂μ, ∀ s ∈ Metric.ball ε δ, ‖F' s u‖ ≤ M := by
    refine ae_of_all _ fun u s hs ↦ ?_
    calc ‖fderiv ℝ w (c₀ + s • (u : EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d))‖
        ≤ ‖fderiv ℝ w (c₀ + s • (u : EuclideanSpace ℝ (Fin d)))‖ *
            ‖(u : EuclideanSpace ℝ (Fin d))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ w (c₀ + s • (u : EuclideanSpace ℝ (Fin d)))‖ := by
          rw [norm_eq_of_mem_sphere u, mul_one]
      _ ≤ ‖‖fderiv ℝ w (c₀ + s • (u : EuclideanSpace ℝ (Fin d)))‖‖ := le_abs_self _
      _ ≤ M := hM _ (hmem_cb s hs u)
  have h_diff : ∀ᵐ u ∂μ, ∀ s ∈ Metric.ball ε δ, HasDerivAt (F · u) (F' s u) s := by
    refine ae_of_all _ fun u s hs ↦ ?_
    have hy : c₀ + s • (u : EuclideanSpace ℝ (Fin d)) ∈ U := hR_sub (hmem_cb s hs u)
    have hw_diff : HasFDerivAt w (fderiv ℝ w (c₀ + s • (u : EuclideanSpace ℝ (Fin d))))
        (c₀ + s • (u : EuclideanSpace ℝ (Fin d))) :=
      ((hw _ hy).1.differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ c₀ + t • (u : EuclideanSpace ℝ (Fin d)))
        (u : EuclideanSpace ℝ (Fin d)) s := by
      simpa using ((hasDerivAt_id s).smul_const (u : EuclideanSpace ℝ (Fin d))).const_add c₀
    exact hw_diff.comp_hasDerivAt s hline
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ε hδ_pos) hF_meas hF_int hF'_meas h_bound (integrable_const M) h_diff).2
  have hev_const : (fun s : ℝ ↦ ∫ u : S₁, F s u ∂μ) =ᶠ[𝓝 ε] fun _ ↦ μ.real Set.univ • w c₀ := by
    filter_upwards [Metric.ball_mem_nhds ε hδ_pos] with s hs
    have hharm_s : InnerProductSpace.HarmonicOnNhd w (Metric.closedBall c₀ s) :=
      hw.mono ((Metric.closedBall_subset_closedBall (hs_lt_R s hs).le).trans hR_sub)
    exact hharm_s.integral_toSphere_eq (hs_pos s hs).le
  have hderiv_zero : HasDerivAt (fun s : ℝ ↦ ∫ u : S₁, F s u ∂μ) 0 ε :=
    (hasDerivAt_const ε (μ.real Set.univ • w c₀)).congr_of_eventuallyEq hev_const
  have hint_zero : ∫ u : S₁, F' ε u ∂μ = 0 := hderiv_int.unique hderiv_zero
  rw [sphereOutwardFlux_def]
  change ε ^ ((d : ℝ) - 1) * ∫ u : S₁, F' ε u ∂μ = 0
  rw [hint_zero, mul_zero]

/-- **(c) Gauss's law puncture flux identity for singular-smooth solutions**: when the centers
$c : \mathrm{Fin}\,J \to \mathbb{R}^3$ are pairwise separated by $\varepsilon < \|c_i - c_k\|$
($i \neq k$, $\varepsilon > 0$) and $v$ is harmonic on an open neighborhood of
`Metric.closedBall (c j) ε`, the outward flux of $u = u_{\mathrm{sing}} + v$ across
$\partial B_\varepsilon(c_j)$ equals $-q_j$. -/
theorem sphereOutwardFlux_singularSmooth {J : ℕ} (q : Fin J → ℝ)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ i k : Fin J, i ≠ k → ε < ‖c i - c k‖) (j : Fin J)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hball : Metric.closedBall (c j) ε ⊆ U)
    (hv : InnerProductSpace.HarmonicOnNhd v U) :
    sphereOutwardFlux 3 (fun x ↦ coulombSuperposition q c x + v x) (c j) ε = -q j := by
  classical
  let s_other : Finset (Fin J) := Finset.univ.erase j
  let r₀ : ℝ := if h : s_other.Nonempty then s_other.inf' h (fun i ↦ ‖c i - c j‖) else ε + 1
  have hr₀_gt : ε < r₀ := by
    dsimp only [r₀]
    split_ifs with hne
    · refine (Finset.lt_inf'_iff hne).mpr fun i hi ↦ ?_
      exact hsep i j (Finset.ne_of_mem_erase hi)
    · linarith
  let U' : Set (EuclideanSpace ℝ (Fin 3)) := U ∩ Metric.ball (c j) r₀
  have hU'_open : IsOpen U' := hU.inter Metric.isOpen_ball
  have hball' : Metric.closedBall (c j) ε ⊆ U' := by
    intro x hx
    refine ⟨hball hx, ?_⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr₀_gt
  let w : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ (∑ i ∈ s_other, coulombPotential3D (q i) (c i) x) + v x
  have hw_harm : InnerProductSpace.HarmonicOnNhd w U' := by
    intro x hx
    have hsum : InnerProductSpace.HarmonicAt
        (fun y ↦ ∑ i ∈ s_other, coulombPotential3D (q i) (c i) y) x := by
      refine harmonicAt_finset_sum s_other fun i hi ↦ ?_
      have hne_s : s_other.Nonempty := ⟨i, hi⟩
      have hr₀_eq : r₀ = s_other.inf' hne_s (fun k ↦ ‖c k - c j‖) := dite_eq_left hne_s
      have hle_ci : r₀ ≤ ‖c i - c j‖ := hr₀_eq ▸ Finset.inf'_le (fun k ↦ ‖c k - c j‖) hi
      have hx_ball : dist x (c j) < r₀ := Metric.mem_ball.mp hx.2
      have hxc : x ≠ c i := by
        intro h
        subst h
        rw [dist_eq_norm] at hx_ball
        linarith
      exact harmonicAt_coulombPotential3D (q i) hxc
    exact hsum.add (hv x hx.1)
  have hu_eq : (fun x ↦ coulombSuperposition q c x + v x) =
      fun x ↦ coulombPotential3D (q j) (c j) x + w x := by
    ext x
    rw [coulombSuperposition_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    dsimp only [w, s_other]
    ring
  have hsphere_compl : Metric.sphere (c j) |ε| ⊆ ({c j}ᶜ : Set _) := by
    intro x hx hxj
    rw [Metric.mem_sphere, Set.mem_singleton_iff.mp hxj, dist_self, abs_of_pos hε] at hx
    linarith
  have hsphere_U' : Metric.sphere (c j) |ε| ⊆ U' := by
    rw [abs_of_pos hε]
    exact Metric.sphere_subset_closedBall.trans hball'
  have hdiff₁ : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      DifferentiableAt ℝ (coulombPotential3D (q j) (c j))
        (c j + ε • (u : EuclideanSpace ℝ (Fin 3))) := fun u ↦ by
    have hmem : c j + ε • (u : EuclideanSpace ℝ (Fin 3)) ∈ ({c j}ᶜ : Set _) :=
      hsphere_compl (by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere u, mul_one])
    have hat := harmonicAt_coulombPotential3D (q j) (Set.mem_compl_singleton_iff.mp hmem)
    exact hat.1.differentiableAt (by norm_num)
  have hdiff₂ : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      DifferentiableAt ℝ w (c j + ε • (u : EuclideanSpace ℝ (Fin 3))) := fun u ↦ by
    have hmem : c j + ε • (u : EuclideanSpace ℝ (Fin 3)) ∈ U' :=
      hsphere_U' (by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere u, mul_one])
    exact (hw_harm _ hmem).1.differentiableAt (by norm_num)
  have hint₁ := integrable_fderiv_sphere_of_harmonicOnNhd isOpen_compl_singleton hsphere_compl
    (harmonicOnNhd_coulombPotential3D (q j) (c j))
  have hint₂ := integrable_fderiv_sphere_of_harmonicOnNhd hU'_open hsphere_U' hw_harm
  rw [hu_eq, sphereOutwardFlux_add hdiff₁ hdiff₂ hint₁ hint₂,
    sphereOutwardFlux_coulombPotential3D (q j) (c j) hε,
    sphereOutwardFlux_eq_zero_of_harmonicOnNhd (by norm_num : 1 ≤ 3) hε hU'_open hball' hw_harm,
    add_zero]

/-- **(d) Closed-form outward sphere flux for single-center 3D radial power models**: for
$f(x) = \sum_{k=1}^K a_k \|x - c_0\|^{\mu_k} + b_0$ and $\varepsilon > 0$, the outward flux across
$\partial B_\varepsilon(c_0)$ equals $4\pi \sum_{k=1}^K a_k \mu_k \varepsilon^{\mu_k + 1}$. -/
theorem sphereOutwardFlux_radial_power_sum_3d {K : ℕ} (a μ : Fin K → ℝ) (b₀ : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε) :
    sphereOutwardFlux 3
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (∑ k : Fin K, a k * ‖x - c₀‖ ^ μ k) + b₀) c₀ ε =
      4 * Real.pi * ∑ k : Fin K, a k * μ k * ε ^ (μ k + 1) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (∑ k : Fin K, a k * ‖x - c₀‖ ^ μ k) + b₀
  have hf_fderiv : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      fderiv ℝ f (c₀ + ε • (u : EuclideanSpace ℝ (Fin 3))) u =
        ∑ k : Fin K, a k * μ k * ε ^ (μ k - 1) := by
    intro u
    let y : EuclideanSpace ℝ (Fin 3) := c₀ + ε • (u : EuclideanSpace ℝ (Fin 3))
    have hyc : y - c₀ ≠ 0 := by
      have hyc_eq : y - c₀ = ε • (u : EuclideanSpace ℝ (Fin 3)) := add_sub_cancel_left c₀ _
      rw [hyc_eq]
      intro h0
      have hu0 : (u : EuclideanSpace ℝ (Fin 3)) = 0 := (smul_eq_zero.mp h0).resolve_left hε.ne'
      have hnorm := norm_eq_of_mem_sphere u
      rw [hu0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hterm : ∀ k : Fin K,
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ a k * ‖x - c₀‖ ^ μ k)
          (a k • ((μ k * ‖y - c₀‖ ^ (μ k - 2)) • innerSL ℝ (y - c₀))) y := fun k ↦ by
      have hpow := (TauCeti.hasFDerivAt_norm_rpow_of_ne (μ k) hyc).comp y
        ((hasFDerivAt_id y).sub_const c₀)
      simpa using hpow.const_mul (a k)
    have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∑ k : Fin K, a k * ‖x - c₀‖ ^ μ k)
        (∑ k : Fin K, a k • ((μ k * ‖y - c₀‖ ^ (μ k - 2)) • innerSL ℝ (y - c₀))) y :=
      HasFDerivAt.fun_sum fun k _ ↦ hterm k
    have hf_has : HasFDerivAt f
        (∑ k : Fin K, a k • ((μ k * ‖y - c₀‖ ^ (μ k - 2)) • innerSL ℝ (y - c₀))) y :=
      hsum.add_const b₀
    rw [hf_has.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hyc_eq : y - c₀ = ε • (u : EuclideanSpace ℝ (Fin 3)) := add_sub_cancel_left c₀ _
    have hyc_norm : ‖y - c₀‖ = ε := by
      rw [hyc_eq, norm_smul, Real.norm_of_nonneg hε.le, norm_eq_of_mem_sphere u, mul_one]
    have hinner : ⟪y - c₀, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ = ε := by
      rw [hyc_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
        one_pow, mul_one]
    rw [hyc_norm, hinner]
    have hexp : ε ^ (μ k - 2) * ε = ε ^ (μ k - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε]
      congr 1
      ring
    calc a k * (μ k * ε ^ (μ k - 2) * ε) = a k * μ k * (ε ^ (μ k - 2) * ε) := by ring
      _ = a k * μ k * ε ^ (μ k - 1) := by rw [hexp]
  rw [sphereOutwardFlux_def]
  change ε ^ ((3 : ℝ) - 1) * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    fderiv ℝ f (c₀ + ε • (u : EuclideanSpace ℝ (Fin 3))) u ∂MeasureTheory.volume.toSphere = _
  simp_rw [hf_fderiv]
  rw [integral_const, SphericalHarmonic.toSphere_volume_fin_three_real_univ, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : ε ^ ((3 : ℝ) - 1) * ε ^ (μ k - 1) = ε ^ (μ k + 1) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  calc ε ^ ((3 : ℝ) - 1) * (4 * Real.pi * (a k * μ k * ε ^ (μ k - 1)))
      = 4 * Real.pi * (a k * μ k * (ε ^ ((3 : ℝ) - 1) * ε ^ (μ k - 1))) := by ring
    _ = 4 * Real.pi * (a k * μ k * ε ^ (μ k + 1)) := by rw [hexp]

end GaussFlux

/-! ### 4. Empirical MSE, PINN Losses, and Evaluation Metrics -/

section PINNLosses

/-- Empirical mean squared error (supervised training loss) on $N$ collocation points:
$$\mathcal{L}_{\mathrm{sup}} = \frac{1}{N}
  \sum_{i=1}^N (u(\mathbf{x}_i) - u^\star(\mathbf{x}_i))^2.$$ -/
def empiricalMSE {E : Type*} (u target : E → ℝ) {N : ℕ} (pts : Fin N → E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (u (pts i) - target (pts i)) ^ 2

/-- Definitional expansion of `empiricalMSE`. -/
theorem empiricalMSE_def {E : Type*} (u target : E → ℝ) {N : ℕ} (pts : Fin N → E) :
    empiricalMSE u target pts =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (u (pts i) - target (pts i)) ^ 2 := rfl

/-- Nonnegativity of `empiricalMSE`. -/
theorem empiricalMSE_nonneg {E : Type*} (u target : E → ℝ) {N : ℕ} (pts : Fin N → E) :
    0 ≤ empiricalMSE u target pts := by
  rw [empiricalMSE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For $N \ge 1$, `empiricalMSE` vanishes if and only if $u$ matches `target` at every
sample point. -/
theorem empiricalMSE_eq_zero_iff {E : Type*} (u target : E → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (pts : Fin N → E) :
    empiricalMSE u target pts = 0 ↔ ∀ i : Fin N, u (pts i) = target (pts i) := by
  have hN_ne : ((N : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [empiricalMSE_def, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))), fun h i _ ↦ ?_⟩
  rw [h i, sub_self, sq, zero_mul]

/-- Interior PDE residual loss for the Laplace equation on the punctured domain:
$$\mathcal{L}_{\mathrm{PDE}} = \frac{1}{N_{\mathrm{int}}}
  \sum_{i=1}^{N_{\mathrm{int}}} (\Delta u(\mathbf{x}_i))^2.$$ -/
def pinnPDELoss {d N_int : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin N_int → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N_int : ℝ)⁻¹ * ∑ i : Fin N_int, (Laplacian.laplacian u (pts i)) ^ 2

/-- Definitional expansion of `pinnPDELoss`. -/
theorem pinnPDELoss_def {d N_int : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin N_int → EuclideanSpace ℝ (Fin d)) :
    pinnPDELoss u pts = (N_int : ℝ)⁻¹ * ∑ i : Fin N_int, (Laplacian.laplacian u (pts i)) ^ 2 :=
  rfl

/-- Nonnegativity of `pinnPDELoss`. -/
theorem pinnPDELoss_nonneg {d N_int : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin N_int → EuclideanSpace ℝ (Fin d)) :
    0 ≤ pinnPDELoss u pts := by
  rw [pinnPDELoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_int))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For $N_{\mathrm{int}} \ge 1$, `pinnPDELoss` vanishes if and only if $\Delta u$ vanishes at
every interior collocation point. -/
theorem pinnPDELoss_eq_zero_iff {d N_int : ℕ} (hN : 1 ≤ N_int)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (pts : Fin N_int → EuclideanSpace ℝ (Fin d)) :
    pinnPDELoss u pts = 0 ↔ ∀ i : Fin N_int, Laplacian.laplacian u (pts i) = 0 := by
  have hN_ne : ((N_int : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [pinnPDELoss_def, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ sq_eq_zero_iff.mp (h i (Finset.mem_univ i)), fun h i _ ↦ ?_⟩
  rw [h i, sq, zero_mul]

/-- Homogeneous Dirichlet boundary condition loss:
$$\mathcal{L}_{\mathrm{BC}} = \frac{1}{N_{\mathrm{bc}}}
  \sum_{i=1}^{N_{\mathrm{bc}}} u(\mathbf{x}_i)^2.$$ -/
def pinnBCLoss {d N_bc : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin N_bc → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N_bc : ℝ)⁻¹ * ∑ i : Fin N_bc, (u (pts i)) ^ 2

/-- Definitional expansion of `pinnBCLoss`. -/
theorem pinnBCLoss_def {d N_bc : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin N_bc → EuclideanSpace ℝ (Fin d)) :
    pinnBCLoss u pts = (N_bc : ℝ)⁻¹ * ∑ i : Fin N_bc, (u (pts i)) ^ 2 := rfl

/-- `pinnBCLoss` coincides with `empiricalMSE` against the zero target function. -/
theorem pinnBCLoss_eq_empiricalMSE {d N_bc : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin N_bc → EuclideanSpace ℝ (Fin d)) :
    pinnBCLoss u pts = empiricalMSE u 0 pts := by
  simp [pinnBCLoss_def, empiricalMSE_def]

/-- Nonnegativity of `pinnBCLoss`. -/
theorem pinnBCLoss_nonneg {d N_bc : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (pts : Fin N_bc → EuclideanSpace ℝ (Fin d)) :
    0 ≤ pinnBCLoss u pts := by
  rw [pinnBCLoss_eq_empiricalMSE]
  exact empiricalMSE_nonneg u 0 pts

/-- For $N_{\mathrm{bc}} \ge 1$, `pinnBCLoss` vanishes if and only if $u$ vanishes at every
boundary collocation point. -/
theorem pinnBCLoss_eq_zero_iff {d N_bc : ℕ} (hN : 1 ≤ N_bc)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (pts : Fin N_bc → EuclideanSpace ℝ (Fin d)) :
    pinnBCLoss u pts = 0 ↔ ∀ i : Fin N_bc, u (pts i) = 0 := by
  rw [pinnBCLoss_eq_empiricalMSE, empiricalMSE_eq_zero_iff u 0 hN pts]
  simp

/-- Discrete Gauss flux loss across $J$ puncture spheres of radius $\varepsilon$ using
$N_{\mathrm{sphere}}$ sample points and outward unit normals per sphere:
$$\mathcal{L}_{\mathrm{flux}} = \sum_{j=1}^J \left(
  4\pi\varepsilon^2 \cdot \frac{1}{N_{\mathrm{sphere}}}
  \sum_{i=1}^{N_{\mathrm{sphere}}} \nabla u(\mathbf{x}_{j,i}) \cdot \mathbf{n}_{j,i}
  + q_j \right)^2.$$ -/
def pinnFluxLoss {J N_sphere : ℕ} (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : Fin J → ℝ) (ε : ℝ)
    (pts : Fin J → Fin N_sphere → EuclideanSpace ℝ (Fin 3))
    (normals : Fin J → Fin N_sphere → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin J,
    (4 * Real.pi * ε ^ 2 *
      ((N_sphere : ℝ)⁻¹ * ∑ i : Fin N_sphere, ⟪∇ u (pts j i), normals j i⟫_ℝ) + q j) ^ 2

/-- Definitional expansion of `pinnFluxLoss`. -/
theorem pinnFluxLoss_def {J N_sphere : ℕ} (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : Fin J → ℝ) (ε : ℝ)
    (pts : Fin J → Fin N_sphere → EuclideanSpace ℝ (Fin 3))
    (normals : Fin J → Fin N_sphere → EuclideanSpace ℝ (Fin 3)) :
    pinnFluxLoss u q ε pts normals =
      ∑ j : Fin J,
        (4 * Real.pi * ε ^ 2 *
          ((N_sphere : ℝ)⁻¹ * ∑ i : Fin N_sphere, ⟪∇ u (pts j i), normals j i⟫_ℝ) + q j) ^ 2 :=
  rfl

/-- Nonnegativity of `pinnFluxLoss`. -/
theorem pinnFluxLoss_nonneg {J N_sphere : ℕ} (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : Fin J → ℝ) (ε : ℝ)
    (pts : Fin J → Fin N_sphere → EuclideanSpace ℝ (Fin 3))
    (normals : Fin J → Fin N_sphere → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ pinnFluxLoss u q ε pts normals := by
  rw [pinnFluxLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `pinnFluxLoss` vanishes if and only if each sphere's discrete Gauss flux residual vanishes. -/
theorem pinnFluxLoss_eq_zero_iff {J N_sphere : ℕ} (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : Fin J → ℝ) (ε : ℝ)
    (pts : Fin J → Fin N_sphere → EuclideanSpace ℝ (Fin 3))
    (normals : Fin J → Fin N_sphere → EuclideanSpace ℝ (Fin 3)) :
    pinnFluxLoss u q ε pts normals = 0 ↔
      ∀ j : Fin J,
        4 * Real.pi * ε ^ 2 *
          ((N_sphere : ℝ)⁻¹ * ∑ i : Fin N_sphere, ⟪∇ u (pts j i), normals j i⟫_ℝ) + q j = 0 := by
  rw [pinnFluxLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h j ↦ sq_eq_zero_iff.mp (h j (Finset.mem_univ j)), fun h j _ ↦ ?_⟩
  rw [h j, sq, zero_mul]

/-- Exact vanishing of the discrete quadrature `pinnFluxLoss` for a single 3D Coulomb potential
$G(x) = \frac{q_0}{4\pi \|x - c_0\|}$ sampled at arbitrary points on $\partial B_\varepsilon(c_0)$
($N_{\mathrm{sphere}} \ge 1$, $\varepsilon > 0$). -/
theorem pinnFluxLoss_coulombPotential3D_eq_zero {N_sphere : ℕ} (hN : 1 ≤ N_sphere)
    (q₀ : ℝ) (c₀ : EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε)
    (dirs : Fin N_sphere → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    pinnFluxLoss (coulombPotential3D q₀ c₀) (fun _ : Fin 1 ↦ q₀) ε
      (fun _ i ↦ c₀ + ε • (dirs i : EuclideanSpace ℝ (Fin 3)))
      (fun _ i ↦ (dirs i : EuclideanSpace ℝ (Fin 3))) = 0 := by
  rw [pinnFluxLoss_eq_zero_iff]
  intro j
  fin_cases j
  have hvol : MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  have hterm : ∀ i : Fin N_sphere,
      ⟪∇ (coulombPotential3D q₀ c₀) (c₀ + ε • (dirs i : EuclideanSpace ℝ (Fin 3))),
        (dirs i : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -(q₀ / (4 * Real.pi * ε ^ 2)) := by
    intro i
    let y : EuclideanSpace ℝ (Fin 3) := c₀ + ε • (dirs i : EuclideanSpace ℝ (Fin 3))
    have hyc : y ≠ c₀ := by
      intro h
      have h0 : ε • (dirs i : EuclideanSpace ℝ (Fin 3)) = 0 := by
        have h' : (c₀ + ε • (dirs i : EuclideanSpace ℝ (Fin 3))) - c₀ = c₀ - c₀ :=
          congr_arg (fun v ↦ v - c₀) h
        simpa [add_sub_cancel_left] using h'
      have hu0 : (dirs i : EuclideanSpace ℝ (Fin 3)) = 0 :=
        (smul_eq_zero.mp h0).resolve_left hε.ne'
      have hnorm := norm_eq_of_mem_sphere (dirs i)
      rw [hu0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hfun : coulombPotential3D q₀ c₀ = fun z ↦ q₀ * TauCeti.newtonianKernel 3 (z - c₀) :=
      funext (coulombPotential3D_def q₀ c₀)
    have hf_fderiv := (TauCeti.hasFDerivAt_newtonianKernel_sub 3 (by norm_num) hyc).const_mul q₀
    have hgrad_fun : HasGradientAt (fun z ↦ q₀ * TauCeti.newtonianKernel 3 (z - c₀))
        ((toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
          (q₀ • (-(↑(3 : ℕ) * MeasureTheory.volume.real
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ *
            ‖y - c₀‖ ^ (-((3 : ℕ) : ℝ))) • innerSL ℝ (y - c₀))) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simp only [LinearIsometryEquiv.apply_symm_apply]
      exact hf_fderiv
    rw [hfun, hgrad_fun.gradient, InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul,
      ← (TauCeti.hasFDerivAt_newtonianKernel_sub 3 (by norm_num) hyc).fderiv,
      TauCeti.fderiv_newtonianKernel_sub_apply_sphere_normal 3 (by norm_num) hε (dirs i), hvol]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hε_ne : ε ≠ 0 := hε.ne'
    have hrpow : ε ^ (1 - ((3 : ℕ) : ℝ)) = (ε ^ 2)⁻¹ := by
      rw [show (1 - ((3 : ℕ) : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg hε.le]
      norm_cast
    rw [hrpow]
    field_simp [hpi, hε_ne]
    norm_num
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N_sphere : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp [hN_ne, hpi, hε_ne]
  ring

/-- Composite physics-informed neural network loss combining PDE residual, Dirichlet boundary
condition, and Gauss flux losses:
$$\mathcal{L}_{\mathrm{pinn}} = \lambda_{\mathrm{PDE}} \mathcal{L}_{\mathrm{PDE}}
  + \lambda_{\mathrm{BC}} \mathcal{L}_{\mathrm{BC}}
  + \lambda_{\mathrm{flux}} \mathcal{L}_{\mathrm{flux}}.$$ -/
def pinnTotalLoss (lamPDE lamBC lamFlux lossPDE lossBC lossFlux : ℝ) : ℝ :=
  lamPDE * lossPDE + lamBC * lossBC + lamFlux * lossFlux

/-- Definitional expansion of `pinnTotalLoss`. -/
theorem pinnTotalLoss_def (lamPDE lamBC lamFlux lossPDE lossBC lossFlux : ℝ) :
    pinnTotalLoss lamPDE lamBC lamFlux lossPDE lossBC lossFlux =
      lamPDE * lossPDE + lamBC * lossBC + lamFlux * lossFlux := rfl

/-- Nonnegativity of `pinnTotalLoss` under nonnegative weights and component losses. -/
theorem pinnTotalLoss_nonneg {lamPDE lamBC lamFlux lossPDE lossBC lossFlux : ℝ}
    (hw₁ : 0 ≤ lamPDE) (hw₂ : 0 ≤ lamBC) (hw₃ : 0 ≤ lamFlux)
    (hl₁ : 0 ≤ lossPDE) (hl₂ : 0 ≤ lossBC) (hl₃ : 0 ≤ lossFlux) :
    0 ≤ pinnTotalLoss lamPDE lamBC lamFlux lossPDE lossBC lossFlux := by
  rw [pinnTotalLoss_def]
  positivity

/-- Under strictly positive weights and nonnegative component losses, `pinnTotalLoss` vanishes
if and only if all three component losses vanish simultaneously. -/
theorem pinnTotalLoss_eq_zero_iff {lamPDE lamBC lamFlux lossPDE lossBC lossFlux : ℝ}
    (hw₁ : 0 < lamPDE) (hw₂ : 0 < lamBC) (hw₃ : 0 < lamFlux)
    (hl₁ : 0 ≤ lossPDE) (hl₂ : 0 ≤ lossBC) (hl₃ : 0 ≤ lossFlux) :
    pinnTotalLoss lamPDE lamBC lamFlux lossPDE lossBC lossFlux = 0 ↔
      lossPDE = 0 ∧ lossBC = 0 ∧ lossFlux = 0 := by
  rw [pinnTotalLoss_def]
  have hm₁ : 0 ≤ lamPDE * lossPDE := mul_nonneg hw₁.le hl₁
  have hm₂ : 0 ≤ lamBC * lossBC := mul_nonneg hw₂.le hl₂
  have hm₃ : 0 ≤ lamFlux * lossFlux := mul_nonneg hw₃.le hl₃
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h12 : lamPDE * lossPDE + lamBC * lossBC = 0 := by linarith
    have h3 : lamFlux * lossFlux = 0 := by linarith
    have h1 : lamPDE * lossPDE = 0 := by linarith
    have h2 : lamBC * lossBC = 0 := by linarith
    exact ⟨(mul_eq_zero.mp h1).resolve_left hw₁.ne',
      (mul_eq_zero.mp h2).resolve_left hw₂.ne',
      (mul_eq_zero.mp h3).resolve_left hw₃.ne'⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    ring

/-- Discrete Euclidean $\ell_2$ norm $\left(\sum_{i=1}^N f(\mathbf{x}_i)^2\right)^{1/2}$ on
held-out evaluation points. -/
def discreteL2Norm {E : Type*} (f : E → ℝ) {N : ℕ} (pts : Fin N → E) : ℝ :=
  Real.sqrt (∑ i : Fin N, (f (pts i)) ^ 2)

/-- Definitional expansion of `discreteL2Norm`. -/
theorem discreteL2Norm_def {E : Type*} (f : E → ℝ) {N : ℕ} (pts : Fin N → E) :
    discreteL2Norm f pts = Real.sqrt (∑ i : Fin N, (f (pts i)) ^ 2) := rfl

/-- Nonnegativity of `discreteL2Norm`. -/
theorem discreteL2Norm_nonneg {E : Type*} (f : E → ℝ) {N : ℕ} (pts : Fin N → E) :
    0 ≤ discreteL2Norm f pts :=
  Real.sqrt_nonneg _

/-- Relative $L^2$ error on held-out evaluation points:
$$\mathrm{Rel}_{L^2} = \frac{\|u - u^\star\|_2}{\|u^\star\|_2}.$$ -/
def relL2Error {E : Type*} (u uStar : E → ℝ) {N : ℕ} (pts : Fin N → E) : ℝ :=
  discreteL2Norm (fun x ↦ u x - uStar x) pts / discreteL2Norm uStar pts

/-- Definitional expansion of `relL2Error`. -/
theorem relL2Error_def {E : Type*} (u uStar : E → ℝ) {N : ℕ} (pts : Fin N → E) :
    relL2Error u uStar pts =
      discreteL2Norm (fun x ↦ u x - uStar x) pts / discreteL2Norm uStar pts := rfl

/-- Nonnegativity of `relL2Error`. -/
theorem relL2Error_nonneg {E : Type*} (u uStar : E → ℝ) {N : ℕ} (pts : Fin N → E) :
    0 ≤ relL2Error u uStar pts :=
  div_nonneg (discreteL2Norm_nonneg _ pts) (discreteL2Norm_nonneg _ pts)

/-- When $u = u^\star$, `relL2Error` vanishes identically. -/
theorem relL2Error_self {E : Type*} (u : E → ℝ) {N : ℕ} (pts : Fin N → E) :
    relL2Error u u pts = 0 := by
  simp [relL2Error_def, discreteL2Norm_def]

/-- When the reference solution has nonzero discrete $\ell_2$ norm on `pts`, `relL2Error`
vanishes if and only if $u$ matches $u^\star$ at every evaluation point. -/
theorem relL2Error_eq_zero_iff {E : Type*} (u uStar : E → ℝ) {N : ℕ} (pts : Fin N → E)
    (href : discreteL2Norm uStar pts ≠ 0) :
    relL2Error u uStar pts = 0 ↔ ∀ i : Fin N, u (pts i) = uStar (pts i) := by
  rw [relL2Error_def, div_eq_zero_iff, or_iff_left href, discreteL2Norm_def,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))), fun h i _ ↦ ?_⟩
  rw [h i, sub_self, sq, zero_mul]

/-- Absolute Gauss-law puncture flux error
$$\mathrm{FluxErr}_j = \left|\oint_{\partial B_\varepsilon(\mathbf{c}_j)}
  \nabla u \cdot \mathbf{n}\,dS + q_j\right|.$$ -/
def gaussFluxError (u : EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : ℝ :=
  |sphereOutwardFlux 3 u c₀ ε + q|

/-- Definitional expansion of `gaussFluxError`. -/
theorem gaussFluxError_def (u : EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    gaussFluxError u q c₀ ε = |sphereOutwardFlux 3 u c₀ ε + q| := rfl

/-- Nonnegativity of `gaussFluxError`. -/
theorem gaussFluxError_nonneg (u : EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    0 ≤ gaussFluxError u q c₀ ε :=
  abs_nonneg _

/-- Exact vanishing of `gaussFluxError` for singular-smooth solutions on separated puncture
spheres. -/
theorem gaussFluxError_singularSmooth {J : ℕ} (q : Fin J → ℝ)
    (c : Fin J → EuclideanSpace ℝ (Fin 3)) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ i k : Fin J, i ≠ k → ε < ‖c i - c k‖) (j : Fin J)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hball : Metric.closedBall (c j) ε ⊆ U)
    (hv : InnerProductSpace.HarmonicOnNhd v U) :
    gaussFluxError (fun x ↦ coulombSuperposition q c x + v x) (q j) (c j) ε = 0 := by
  rw [gaussFluxError_def, sphereOutwardFlux_singularSmooth q c hε hsep j hU hball hv,
    neg_add_cancel, abs_zero]

end PINNLosses

end Papers.arxiv_2602_08419

end
