module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Primal-Dual Level-Set Geodesic Definitions and Foundational Geometry

Core geometric, variational, discrete-time, and PDE definitions together with foundational
level-set geometry and algebraic update identities for computing geodesic distances on implicit
surfaces $\{\varphi = 0\} \subseteq \mathbb{R}^3$.

## Main declarations

- `Papers.arxiv_2601_23244.surfaceTangentSpace`, `Papers.arxiv_2601_23244.IsSurfaceOrientation`,
  `Papers.arxiv_2601_23244.levelSetUnitNormal`: smooth-curve tangent space, unit normal
  orientation,
  and normalized level-set gradient field, with
  `Papers.arxiv_2601_23244.surfaceTangentSpace_levelSet_eq`
  and `Papers.arxiv_2601_23244.isSurfaceOrientation_levelSetUnitNormal`.
- `Papers.arxiv_2601_23244.curveVel`, `Papers.arxiv_2601_23244.curveAccel`,
  `Papers.arxiv_2601_23244.admissiblePaths`, `Papers.arxiv_2601_23244.curveLength`,
  `Papers.arxiv_2601_23244.curveKineticEnergy`, `Papers.arxiv_2601_23244.curvePEnergy`,
  `Papers.arxiv_2601_23244.geodesicLength`, `Papers.arxiv_2601_23244.geodesicEnergyDistSq`,
  `Papers.arxiv_2601_23244.geodesicEnergyDist`: parameterized curve derivatives on $[0, 1]$,
  admissible
  level-set paths, length and $m$-power energy functionals, and infimal geodesic distances.
- `Papers.arxiv_2601_23244.IsLevelSetGeodesic`, `Papers.arxiv_2601_23244.IsMinimalGeodesic`,
  `Papers.arxiv_2601_23244.IsConstantSpeedCurve`: level-set geodesics, minimal geodesics, and
  constant-speed curves, with
  `Papers.arxiv_2601_23244.inner_curveAccel_curveVel_eq_zero_of_isLevelSetGeodesic` and
  `Papers.arxiv_2601_23244.isLevelSetGeodesic_iff_orthog_surfaceTangentSpace`.
- `Papers.arxiv_2601_23244.geodesicLagrangian`, `Papers.arxiv_2601_23244.regGeodesicLagrangian`,
  `Papers.arxiv_2601_23244.IsOptimalityPair`, `Papers.arxiv_2601_23244.gdaStep`,
  `Papers.arxiv_2601_23244.regDualStep`, `Papers.arxiv_2601_23244.regGdaStep`,
  `Papers.arxiv_2601_23244.pdhgExtrapolatedDual`, `Papers.arxiv_2601_23244.pdhgStep`,
  `Papers.arxiv_2601_23244.pdhgIter`, `Papers.arxiv_2601_23244.IsImplicitPdhgStep`: primal-dual
  Lagrangians,
  first-order optimality system, gradient descent-ascent, regularized GDA, accelerated PDHG, and
  implicit-diffusion PDHG updates.
- `Papers.arxiv_2601_23244.IsPdhgPdeSolution`, `Papers.arxiv_2601_23244.IsPdhgEquilibrium`,
  `Papers.arxiv_2601_23244.IsLevelSetTubeRegular`, `Papers.arxiv_2601_23244.pdhgLyapunov`:
  high-resolution PDE
  system, steady-state equilibrium equations, tubular regularity condition, and Lyapunov
  functional.
- `Papers.arxiv_2601_23244.lineInitCurve`, `Papers.arxiv_2601_23244.zeroDualInit`,
  `Papers.arxiv_2601_23244.randomQuadInitCurve`, `Papers.arxiv_2601_23244.discretePdhgStep`,
  `Papers.arxiv_2601_23244.discretePdhgIter`, `Papers.arxiv_2601_23244.geodesicAbsError`,
  `Papers.arxiv_2601_23244.geodesicRelError`, `Papers.arxiv_2601_23244.discreteSurfaceError`,
  `Papers.arxiv_2601_23244.continuousSurfaceError`, `Papers.arxiv_2601_23244.pdhgVar1Step`,
  `Papers.arxiv_2601_23244.pdhgVar2Step`: initializations, finite-difference PDHG discretization,
  error
  metrics, and modified PDHG schemes.

## Source correspondence

- Section 1.1 (`ll. 114–130`): `Papers.arxiv_2601_23244.surfaceTangentSpace`,
  `Papers.arxiv_2601_23244.IsSurfaceOrientation`, `Papers.arxiv_2601_23244.levelSetUnitNormal`,
  `Papers.arxiv_2601_23244.inner_gradient_deriv_eq_zero_of_mapsTo_levelSet`,
  `Papers.arxiv_2601_23244.inner_gradient_eq_zero_of_mem_surfaceTangentSpace`,
  `Papers.arxiv_2601_23244.surfaceTangentSpace_levelSet_eq`,
  `Papers.arxiv_2601_23244.isSurfaceOrientation_levelSetUnitNormal_of_continuousOn_gradient`,
  `Papers.arxiv_2601_23244.isSurfaceOrientation_levelSetUnitNormal`,
  `Papers.arxiv_2601_23244.isLevelSetGeodesic_of_parallel_levelSetUnitNormal`.
- `\label{sec:prob-setup}`, and Section 2.1
  (`ll. 136–160, 228–244, 249–254`): `Papers.arxiv_2601_23244.curveVel`,
  `Papers.arxiv_2601_23244.curveAccel`, `Papers.arxiv_2601_23244.admissiblePaths`,
  `Papers.arxiv_2601_23244.curveLength`, `Papers.arxiv_2601_23244.curveKineticEnergy`,
  `Papers.arxiv_2601_23244.curvePEnergy`, `Papers.arxiv_2601_23244.geodesicLength`,
  `Papers.arxiv_2601_23244.geodesicEnergyDistSq`, `Papers.arxiv_2601_23244.geodesicEnergyDist`,
  `Papers.arxiv_2601_23244.IsLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.inner_curveAccel_curveVel_eq_zero_of_isLevelSetGeodesic`,
  `Papers.arxiv_2601_23244.isLevelSetGeodesic_iff_orthog_surfaceTangentSpace`,
  `Papers.arxiv_2601_23244.IsMinimalGeodesic`, `Papers.arxiv_2601_23244.IsConstantSpeedCurve`,
  `Papers.arxiv_2601_23244.geodesicLagrangian`.
- Section 2.2 (`ll. 300–315`): `Papers.arxiv_2601_23244.IsOptimalityPair`.
- `\label{sec:grad_desc_asc}`, and Section 2.4 (`ll. 328–370`):
  `Papers.arxiv_2601_23244.lagrangianDualVarDeriv`,
  `Papers.arxiv_2601_23244.lagrangianPrimalVarDeriv`,
  `Papers.arxiv_2601_23244.gdaDualStep`, `Papers.arxiv_2601_23244.gdaPrimalStep`,
  `Papers.arxiv_2601_23244.gdaStep`,
  `Papers.arxiv_2601_23244.regGeodesicLagrangian`,
  `Papers.arxiv_2601_23244.regLagrangianDualVarDeriv`,
  `Papers.arxiv_2601_23244.regLagrangianPrimalVarDeriv`, `Papers.arxiv_2601_23244.regDualStep`,
  `Papers.arxiv_2601_23244.regGdaPrimalStep`, `Papers.arxiv_2601_23244.regGdaStep`,
  `Papers.arxiv_2601_23244.implicit_regDualStep_iff`.
- `\label{sec:acceleration}`, `\label{eqs:PDHG_update+}`
  (`ll. 374–406`): `Papers.arxiv_2601_23244.extrapolatedDual`,
  `Papers.arxiv_2601_23244.pdhgExtrapolatedDual`, `Papers.arxiv_2601_23244.pdhgPrimalStep`,
  `Papers.arxiv_2601_23244.pdhgStep`, `Papers.arxiv_2601_23244.pdhgIter`,
  `Papers.arxiv_2601_23244.IsImplicitPdhgStep`,
  `Papers.arxiv_2601_23244.isImplicitPdhgStep_one_iff`.
- `\label{sec:PDEsystem}`, and Section 3.3
  (`ll. 413–447, 534–566`): `Papers.arxiv_2601_23244.pdhgExtrapolatedDual_eq_convex_comb`,
  `Papers.arxiv_2601_23244.IsPdhgPdeSolution`, `Papers.arxiv_2601_23244.IsPdhgEquilibrium`,
  `Papers.arxiv_2601_23244.isPdhgPdeSolution_const_iff_isPdhgEquilibrium`,
  `Papers.arxiv_2601_23244.IsLevelSetTubeRegular`,
  `Papers.arxiv_2601_23244.fderiv_gradient_eq_toEuclideanCLM_euclideanHessian`,
  `Papers.arxiv_2601_23244.norm_fderiv_gradient_eq_norm_toEuclideanCLM_euclideanHessian`,
  `Papers.arxiv_2601_23244.pdhgLyapunov`, `Papers.arxiv_2601_23244.pdhgLyapunov_nonneg`.
- Section 4.1–4.2 and `\label{eqs:Discrete_scheme}` (`ll. 715–754`):
  `Papers.arxiv_2601_23244.lineInitCurve`, `Papers.arxiv_2601_23244.zeroDualInit`,
  `Papers.arxiv_2601_23244.randomQuadInitCurve`, `Papers.arxiv_2601_23244.discreteGridStep`,
  `Papers.arxiv_2601_23244.discreteGridPoint`, `Papers.arxiv_2601_23244.discreteSecondDiff`,
  `Papers.arxiv_2601_23244.discretePdhgDualStep`,
  `Papers.arxiv_2601_23244.discretePdhgExtrapolatedDual`,
  `Papers.arxiv_2601_23244.discretePdhgPrimalStep`, `Papers.arxiv_2601_23244.discretePdhgStep`,
  `Papers.arxiv_2601_23244.discretePdhgIter`, `Papers.arxiv_2601_23244.geodesicAbsError`,
  `Papers.arxiv_2601_23244.geodesicRelError`, `Papers.arxiv_2601_23244.discreteSurfaceError`,
  `Papers.arxiv_2601_23244.continuousSurfaceError`.
- `\label{eqs:PDHG_var1}` and `\label{eqs:PDHG_var2}` (`ll. 858–916`):
  `Papers.arxiv_2601_23244.pdhgVar1BarDual`, `Papers.arxiv_2601_23244.pdhgVar1Step`,
  `Papers.arxiv_2601_23244.pdhgVar2ExtrapolatedDual`,
  `Papers.arxiv_2601_23244.pdhgVar2PrimalStep`,
  `Papers.arxiv_2601_23244.pdhgVar2Step`,
  `Papers.arxiv_2601_23244.pdhgVar2ExtrapolatedDual_eq_diff`,
  `Papers.arxiv_2601_23244.pdhgVar2ExtrapolatedDual_eq_omega_diff`.
-/

@[expose] public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1.1: Surface tangent space, orientation, and level-set unit normal -/

/-- The geometric tangent space $T_p\Omega$ to $\Omega \subseteq \mathbb{R}^3$ at $p$, consisting
of initial velocities $\dot{\xi}(0)$ of smooth (`ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`) curves
$\xi \colon (-\varepsilon, \varepsilon) \to \Omega$ with $\varepsilon > 0$ and $\xi(0) = p$. -/
def surfaceTangentSpace (Ω : Set ℝ³) (p : ℝ³) : Set ℝ³ :=
  {v | ∃ ε > 0, ∃ ξ : ℝ → ℝ³,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ (Set.Ioo (-ε) ε) ∧
      MapsTo ξ (Set.Ioo (-ε) ε) Ω ∧ ξ 0 = p ∧ deriv ξ 0 = v}
lemma surfaceTangentSpace_def (Ω : Set ℝ³) (p : ℝ³) :
    surfaceTangentSpace Ω p =
      {v | ∃ ε > 0, ∃ ξ : ℝ → ℝ³,
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ (Set.Ioo (-ε) ε) ∧
          MapsTo ξ (Set.Ioo (-ε) ε) Ω ∧ ξ 0 = p ∧ deriv ξ 0 = v} := rfl
@[simp, grind =]
lemma mem_surfaceTangentSpace_iff {Ω : Set ℝ³} {p v : ℝ³} :
    v ∈ surfaceTangentSpace Ω p ↔
      ∃ ε > 0, ∃ ξ : ℝ → ℝ³,
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ (Set.Ioo (-ε) ε) ∧
          MapsTo ξ (Set.Ioo (-ε) ε) Ω ∧ ξ 0 = p ∧ deriv ξ 0 = v := Iff.rfl

/-- At any point $p \in \Omega$, the zero vector belongs to `surfaceTangentSpace Ω p`. -/
theorem zero_mem_surfaceTangentSpace {Ω : Set ℝ³} {p : ℝ³} (hp : p ∈ Ω) :
    0 ∈ surfaceTangentSpace Ω p :=
  ⟨1, zero_lt_one, fun _ ↦ p, contDiffOn_const, fun _ _ ↦ hp, rfl, deriv_const 0 p⟩

/-- Predicate asserting that $N \colon \mathbb{R}^3 \to \mathbb{R}^3$ is a continuous unit normal
orientation of $\Omega$: $N$ is continuous on $\Omega$, and for every $p \in \Omega$,
$\|N(p)\| = 1$ and $N(p)$ is orthogonal to every vector in `surfaceTangentSpace Ω p`. -/
def IsSurfaceOrientation (Ω : Set ℝ³) (N : ℝ³ → ℝ³) : Prop :=
  ContinuousOn N Ω ∧ ∀ p ∈ Ω, ‖N p‖ = 1 ∧ ∀ v ∈ surfaceTangentSpace Ω p, ⟪N p, v⟫_ℝ = 0
lemma isSurfaceOrientation_def (Ω : Set ℝ³) (N : ℝ³ → ℝ³) :
    IsSurfaceOrientation Ω N =
      (ContinuousOn N Ω ∧ ∀ p ∈ Ω, ‖N p‖ = 1 ∧ ∀ v ∈ surfaceTangentSpace Ω p, ⟪N p, v⟫_ℝ = 0) := rfl
@[simp, grind =]
lemma isSurfaceOrientation_iff {Ω : Set ℝ³} {N : ℝ³ → ℝ³} :
    IsSurfaceOrientation Ω N ↔
      ContinuousOn N Ω ∧
        ∀ p ∈ Ω, ‖N p‖ = 1 ∧ ∀ v ∈ surfaceTangentSpace Ω p, ⟪N p, v⟫_ℝ = 0 := Iff.rfl

/-- Normalized gradient field $N_\varphi(p) = \|\nabla\varphi(p)\|^{-1} \nabla\varphi(p)$ of a
level-set function $\varphi \colon \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def levelSetUnitNormal (φ : ℝ³ → ℝ) (p : ℝ³) : ℝ³ := ‖gradient φ p‖⁻¹ • gradient φ p
lemma levelSetUnitNormal_def (φ : ℝ³ → ℝ) (p : ℝ³) :
    levelSetUnitNormal φ p = ‖gradient φ p‖⁻¹ • gradient φ p := rfl

/-- At any point $p$ with $\nabla\varphi(p) \ne 0$, `levelSetUnitNormal φ p` has unit norm. -/
theorem norm_levelSetUnitNormal {φ : ℝ³ → ℝ} {p : ℝ³} (h : gradient φ p ≠ 0) :
    ‖levelSetUnitNormal φ p‖ = 1 := by
  rw [levelSetUnitNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Along any curve $\gamma \colon [0, 1] \to \mathbb{R}^3$ lying in $\{\varphi = 0\}$, if
$\varphi$ is differentiable at $\gamma(t)$ and $\gamma$ is differentiable within $[0, 1]$ at
$t \in [0, 1]$, then $\nabla\varphi(\gamma(t))$ is orthogonal to the velocity of $\gamma$ at $t$. -/
theorem inner_gradient_deriv_eq_zero_of_mapsTo_levelSet
    {φ : ℝ³ → ℝ} {γ : ℝ → ℝ³} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hφ : DifferentiableAt ℝ φ (γ t))
    (hγ : DifferentiableWithinAt ℝ γ (Set.Icc 0 1) t)
    (h0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ (γ s) = 0) :
    ⟪gradient φ (γ t), derivWithin γ (Set.Icc 0 1) t⟫_ℝ = 0 := by
  have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have hcomp : HasDerivWithinAt (φ ∘ γ)
      ⟪gradient φ (γ t), derivWithin γ (Set.Icc 0 1) t⟫_ℝ (Set.Icc 0 1) t := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      hφ.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t hγ.hasDerivWithinAt
  have hzero : HasDerivWithinAt (φ ∘ γ) 0 (Set.Icc 0 1) t :=
    (hasDerivWithinAt_const t (Set.Icc 0 1) (0 : ℝ)).congr h0 (h0 t ht)
  exact (hcomp.derivWithin hud).symm.trans (hzero.derivWithin hud)

/-- If $\varphi$ is differentiable at $p$, every tangent vector in
`surfaceTangentSpace (levelSet φ 0) p` is orthogonal to $\nabla\varphi(p)$. -/
theorem inner_gradient_eq_zero_of_mem_surfaceTangentSpace
    {φ : ℝ³ → ℝ} {p v : ℝ³}
    (hφ : DifferentiableAt ℝ φ p) (hv : v ∈ surfaceTangentSpace (levelSet φ 0) p) :
    ⟪gradient φ p, v⟫_ℝ = 0 := by
  obtain ⟨ε, hε, ξ, hξ_smooth, hξ_maps, hξ0, rfl⟩ := mem_surfaceTangentSpace_iff.mp hv
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hξ_diff : DifferentiableAt ℝ ξ 0 :=
    ((hξ_smooth 0 h0_mem).contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).differentiableAt (by simp)
  have hφ_at : HasGradientAt φ (gradient φ p) (ξ 0) := hξ0 ▸ hφ.hasGradientAt
  have hcomp : HasDerivAt (φ ∘ ξ) ⟪gradient φ p, deriv ξ 0⟫_ℝ 0 := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      hφ_at.hasFDerivAt.comp_hasDerivAt 0 hξ_diff.hasDerivAt
  have hev : (φ ∘ ξ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with s hs
    exact mem_levelSet_iff.mp (hξ_maps hs)
  exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

/-- At a regular point $p \in \{\varphi = 0\}$ inside an open set $U$ where
`ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ U` and $\nabla\varphi(p) \ne 0$, the curve tangent space
`surfaceTangentSpace (levelSet φ 0) p` coincides with the orthogonal complement
$\{v \mid \langle \nabla\varphi(p), v\rangle = 0\}$. -/
theorem surfaceTangentSpace_levelSet_eq
    {φ : ℝ³ → ℝ} {U : Set ℝ³} {p : ℝ³} (hU : IsOpen U) (hpU : p ∈ U)
    (hφ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ U)
    (hp : p ∈ levelSet φ 0) (hg : gradient φ p ≠ 0) :
    surfaceTangentSpace (levelSet φ 0) p = {v | ⟪gradient φ p, v⟫_ℝ = 0} := by
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hφ_at : ∀ x ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ x := fun x hx ↦
    (hφ x hx).contDiffAt (hU.mem_nhds hx)
  refine Subset.antisymm
    (fun v hv ↦ inner_gradient_eq_zero_of_mem_surfaceTangentSpace
      ((hφ_at p hpU).differentiableAt htop) hv)
    fun v (hv : ⟪gradient φ p, v⟫_ℝ = 0) ↦ ?_
  set g : ℝ³ := gradient φ p
  let A : ℝ × ℝ →L[ℝ] ℝ³ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight g
  let Φ : ℝ × ℝ → ℝ³ := fun su ↦ p + A su
  let F : ℝ × ℝ → ℝ := fun su ↦ φ (Φ su)
  have hΦ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := contDiff_const.add A.contDiff
  have hΦ0 : Φ (0, 0) = p := by simp [Φ, A]
  have hF_at : ∀ q : ℝ × ℝ, Φ q ∈ U → ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F q := fun q hq ↦
    (hφ_at (Φ q) hq).comp q hΦ_smooth.contDiffAt
  have cdf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (0, 0) := hF_at (0, 0) (hΦ0.symm ▸ hpU)
  have hF_fd_at : ∀ q : ℝ × ℝ, Φ q ∈ U →
      HasFDerivAt F ((InnerProductSpace.toDual ℝ ℝ³ (gradient φ (Φ q))).comp A) q := fun q hq ↦
    ((hφ_at (Φ q) hq).differentiableAt htop).hasGradientAt.hasFDerivAt.comp q
      (A.hasFDerivAt.const_add p)
  have hF_inl : fderiv ℝ F (0, 0) ∘L .inl ℝ ℝ ℝ = 0 := by
    rw [(hF_fd_at (0, 0) (hΦ0.symm ▸ hpU)).fderiv, hΦ0]; ext
    change ⟪g, (1 : ℝ) • v + (0 : ℝ) • g⟫_ℝ = 0
    simp [hv]
  have hF_inr_inv : ∀ q : ℝ × ℝ, Φ q ∈ U → ⟪gradient φ (Φ q), g⟫_ℝ ≠ 0 →
      (fderiv ℝ F q ∘L .inr ℝ ℝ ℝ).IsInvertible := fun q hq hc ↦ by
    set c : ℝ := ⟪gradient φ (Φ q), g⟫_ℝ
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun u ↦ c * u
        invFun := fun u ↦ c⁻¹ * u
        map_add' := mul_add c
        map_smul' := fun r u ↦ by simp [mul_left_comm]
        left_inv := inv_mul_cancel_left₀ hc
        right_inv := mul_inv_cancel_left₀ hc
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    refine ⟨e, ?_⟩
    rw [(hF_fd_at q hq).fderiv]; ext
    change c * 1 = ⟪gradient φ (Φ q), (0 : ℝ) • v + (1 : ℝ) • g⟫_ℝ
    rw [zero_smul, one_smul, zero_add, mul_one]
  have if₂ : (fderiv ℝ F (0, 0) ∘L .inr ℝ ℝ ℝ).IsInvertible :=
    hF_inr_inv (0, 0) (hΦ0.symm ▸ hpU) <| by
      rw [hΦ0, real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  let ψ : ℝ → ℝ := cdf.implicitFunction htop if₂
  have hψ0 : ψ 0 = 0 := cdf.implicitFunction_apply_self htop if₂
  have hψ_deriv : HasDerivAt ψ 0 0 := by
    have hfd := (cdf.hasStrictFDerivAt_implicitFunction htop if₂).hasFDerivAt
    rw [hF_inl, ContinuousLinearMap.comp_zero] at hfd
    simpa using hfd.hasDerivAt
  have hψ_cont_0 : ContinuousAt ψ 0 := hψ_deriv.continuousAt
  have hpair_cont_0 : ContinuousAt (fun s : ℝ ↦ (s, ψ s)) 0 := continuousAt_id.prodMk hψ_cont_0
  obtain ⟨W, hW_sub, hW_open, hW0⟩ :=
    mem_nhds_iff.mp (cdf.eventually_apply_eq_iff_implicitFunction htop if₂)
  have hgrad_cont : ContinuousOn (gradient φ) U := by
    let L := (InnerProductSpace.toDual ℝ ℝ³).symm.toLinearIsometry.toContinuousLinearMap
    intro x hx
    exact (L.contDiff.contDiffAt.comp x
      ((hφ_at x hx).fderiv_right (m := 1) (by simp))).continuousAt.continuousWithinAt
  have hinner_nhds : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ⟪gradient φ (Φ q), g⟫_ℝ ≠ 0 := by
    have hcont_in : ContinuousAt (fun q : ℝ × ℝ ↦ ⟪gradient φ (Φ q), g⟫_ℝ) (0, 0) :=
      ((hgrad_cont (Φ (0, 0)) (hΦ0.symm ▸ hpU)).continuousAt
        (hU.mem_nhds (hΦ0.symm ▸ hpU))).comp hΦ_smooth.continuous.continuousAt |>.inner
        continuousAt_const
    have hne0 : ⟪gradient φ (Φ (0, 0)), g⟫_ℝ ≠ 0 := by
      rw [hΦ0, real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    exact hcont_in.eventually_ne hne0
  have hgood_nhds : ∀ᶠ s in 𝓝 (0 : ℝ),
      (s, ψ s) ∈ W ∧ Φ (s, ψ s) ∈ U ∧ ⟪gradient φ (Φ (s, ψ s)), g⟫_ℝ ≠ 0 ∧
        F (s, ψ s) = F (0, 0) := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), (s, ψ s) ∈ W :=
      hpair_cont_0.eventually (by simpa [hψ0] using hW_open.mem_nhds hW0)
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), Φ (s, ψ s) ∈ U :=
      (hΦ_smooth.continuous.continuousAt.comp hpair_cont_0).eventually
        (by simpa [hψ0, hΦ0] using hU.mem_nhds hpU)
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ⟪gradient φ (Φ (s, ψ s)), g⟫_ℝ ≠ 0 :=
      hpair_cont_0.eventually (by simpa only [hψ0] using hinner_nhds)
    have h4 := cdf.eventually_apply_implicitFunction htop if₂
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  have hIoo_ball : Set.Ioo (-ε) ε ⊆ Metric.ball (0 : ℝ) ε := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs
  have hψ_on : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (Set.Ioo (-ε) ε) := fun s hs ↦ by
    obtain ⟨hsW, hsU, hsne, hsF⟩ := hball (hIoo_ball hs)
    have cdf_s : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (s, ψ s) := hF_at (s, ψ s) hsU
    have if₂_s := hF_inr_inv (s, ψ s) hsU hsne
    let ψ_s : ℝ → ℝ := cdf_s.implicitFunction htop if₂_s
    have hψ_s_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ_s s :=
      cdf_s.contDiffAt_implicitFunction htop if₂_s
    have hψ_s_cont : ContinuousAt ψ_s s := (hψ_s_cd.differentiableAt htop).continuousAt
    have hψ_s_at : ψ_s s = ψ s := cdf_s.implicitFunction_apply_self htop if₂_s
    have heq_ev : ψ =ᶠ[𝓝 s] ψ_s := by
      have hW_ev : ∀ᶠ x in 𝓝 s, (x, ψ_s x) ∈ W :=
        (continuousAt_id.prodMk hψ_s_cont).eventually
          (by simpa [hψ_s_at] using hW_open.mem_nhds hsW)
      have hF_ev := cdf_s.eventually_apply_implicitFunction htop if₂_s
      filter_upwards [hW_ev, hF_ev] with x hxW hxF
      exact (hW_sub hxW).mp (hxF.trans hsF)
    exact (hψ_s_cd.congr_of_eventuallyEq heq_ev).contDiffWithinAt
  let ξ : ℝ → ℝ³ := fun s ↦ Φ (s, ψ s)
  refine mem_surfaceTangentSpace_iff.mpr ⟨ε, hε, ξ, ?_, ?_, ?_, ?_⟩
  · exact hΦ_smooth.contDiffOn.comp (contDiffOn_id.prodMk hψ_on) (mapsTo_univ _ _)
  · intro s hs
    have heq : F (s, ψ s) = F (0, 0) := (hball (hIoo_ball hs)).2.2.2
    have hF0 : F (0, 0) = 0 := by
      rw [show F (0, 0) = φ (Φ (0, 0)) from rfl, hΦ0, mem_levelSet_iff.mp hp]
    exact mem_levelSet_iff.mpr (heq.trans hF0)
  · simp [ξ, hψ0, hΦ0]
  · have hpair : HasDerivAt (fun s : ℝ ↦ (s, ψ s)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk hψ_deriv
    have hΦ_at : HasFDerivAt Φ A (0, ψ 0) := hψ0 ▸ A.hasFDerivAt.const_add p
    change deriv (Φ ∘ fun s ↦ (s, ψ s)) 0 = v
    rw [(HasFDerivAt.comp_hasDerivAt 0 hΦ_at hpair).deriv]
    simp [A]

/-- If $\nabla\varphi$ is continuous on $\{\varphi = 0\}$, $\varphi$ is differentiable at every
point of $\{\varphi = 0\}$, and $\nabla\varphi$ is nonvanishing on $\{\varphi = 0\}$, then
`levelSetUnitNormal φ` defines a continuous unit normal orientation of `levelSet φ 0`. -/
theorem isSurfaceOrientation_levelSetUnitNormal_of_continuousOn_gradient
    {φ : ℝ³ → ℝ} (hcont : ContinuousOn (gradient φ) (levelSet φ 0))
    (hdiff : ∀ p ∈ levelSet φ 0, DifferentiableAt ℝ φ p)
    (hreg : ∀ p ∈ levelSet φ 0, gradient φ p ≠ 0) :
    IsSurfaceOrientation (levelSet φ 0) (levelSetUnitNormal φ) := by
  refine isSurfaceOrientation_iff.mpr ⟨?_, fun p hp ↦ ⟨norm_levelSetUnitNormal (hreg p hp), ?_⟩⟩
  · have hnorm_cont : ContinuousOn (fun p ↦ ‖gradient φ p‖⁻¹) (levelSet φ 0) :=
      (continuous_norm.comp_continuousOn hcont).inv₀ fun p hp ↦ norm_ne_zero_iff.mpr (hreg p hp)
    exact hnorm_cont.smul hcont
  · intro v hv
    rw [levelSetUnitNormal_def, real_inner_smul_left,
      inner_gradient_eq_zero_of_mem_surfaceTangentSpace (hdiff p hp) hv, mul_zero]

/-- If $\varphi$ is $C^2$ on an open neighborhood $U$ of $\{\varphi = 0\}$ and
$\nabla\varphi(p) \ne 0$ for all $p \in \{\varphi = 0\}$, then `levelSetUnitNormal φ` is a
surface orientation of `levelSet φ 0`. -/
theorem isSurfaceOrientation_levelSetUnitNormal
    {φ : ℝ³ → ℝ} {U : Set ℝ³} (hU : IsOpen U) (hsub : levelSet φ 0 ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hreg : ∀ p ∈ levelSet φ 0, gradient φ p ≠ 0) :
    IsSurfaceOrientation (levelSet φ 0) (levelSetUnitNormal φ) := by
  let L := (InnerProductSpace.toDual ℝ ℝ³).symm.toLinearIsometry.toContinuousLinearMap
  have hC2_at : ∀ p ∈ levelSet φ 0, ContDiffAt ℝ 2 φ p := fun p hp ↦
    (hφ p (hsub hp)).contDiffAt (hU.mem_nhds (hsub hp))
  have hgrad_cont : ContinuousOn (gradient φ) (levelSet φ 0) := fun p hp ↦
    (L.contDiff.contDiffAt.comp p
      ((hC2_at p hp).fderiv_right (m := 1) (by norm_num))).continuousAt.continuousWithinAt
  exact isSurfaceOrientation_levelSetUnitNormal_of_continuousOn_gradient hgrad_cont
    (fun p hp ↦ (hC2_at p hp).differentiableAt (by norm_num)) hreg

/-! ### Sections 1.2 & 2.1: Curve derivatives, admissible paths, length, energy, and geodesics -/

/-- Velocity $\dot{\gamma}(t)$ of a curve $\gamma \colon \mathbb{R} \to \mathbb{R}^3$ within the
parameter interval $[0, 1]$. -/
noncomputable def curveVel (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ := derivWithin γ (Set.Icc 0 1) t
lemma curveVel_def (γ : ℝ → ℝ³) (t : ℝ) : curveVel γ t = derivWithin γ (Set.Icc 0 1) t := rfl

/-- Acceleration $\ddot{\gamma}(t)$ of a curve $\gamma \colon \mathbb{R} \to \mathbb{R}^3$ within
the parameter interval $[0, 1]$. -/
noncomputable def curveAccel (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ := derivWithin (curveVel γ) (Set.Icc 0 1) t
lemma curveAccel_def (γ : ℝ → ℝ³) (t : ℝ) :
    curveAccel γ t = derivWithin (curveVel γ) (Set.Icc 0 1) t := rfl

/-- At interior points $t \in (0, 1)$, `curveVel γ t` agrees with `deriv γ t`. -/
theorem curveVel_eq_deriv_of_mem_Ioo {γ : ℝ → ℝ³} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    curveVel γ t = deriv γ t :=
  derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)

/-- At any $t \in [0, 1]$ where $\gamma$ is differentiable, `curveVel γ t = deriv γ t`. -/
theorem curveVel_eq_deriv_of_differentiableAt {γ : ℝ → ℝ³} {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hγ : DifferentiableAt ℝ γ t) : curveVel γ t = deriv γ t :=
  hγ.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- At interior points $t \in (0, 1)$, `curveAccel γ t` agrees with `deriv (deriv γ) t`. -/
theorem curveAccel_eq_deriv_deriv_of_mem_Ioo {γ : ℝ → ℝ³} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    curveAccel γ t = deriv (deriv γ) t := by
  have hev : curveVel γ =ᶠ[𝓝 t] deriv γ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact curveVel_eq_deriv_of_mem_Ioo hs
  rw [curveAccel_def,
    derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self),
    hev.deriv_eq]

/-- For a globally $C^2$ curve $\gamma$, `curveAccel γ t = deriv (deriv γ) t` on $[0, 1]$. -/
theorem curveAccel_eq_deriv_deriv_of_contDiff {γ : ℝ → ℝ³} {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hγ : ContDiff ℝ 2 γ) : curveAccel γ t = deriv (deriv γ) t := by
  have hdiff : ∀ s, DifferentiableAt ℝ γ s := fun s ↦ hγ.contDiffAt.differentiableAt (by norm_num)
  have hvel_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, curveVel γ s = deriv γ s := fun s hs ↦
    curveVel_eq_deriv_of_differentiableAt hs (hdiff s)
  have hC1_deriv : ContDiff ℝ 1 (deriv γ) :=
    ((ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff).comp
      (hγ.fderiv_right (m := 1) (by norm_num))
  have hd2 : HasDerivWithinAt (deriv γ) (deriv (deriv γ) t) (Set.Icc 0 1) t :=
    (hC1_deriv.contDiffAt.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt
  exact (hd2.congr hvel_eq (hvel_eq t ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

@[simp]
lemma curveVel_const (c : ℝ³) (t : ℝ) : curveVel (fun _ ↦ c) t = 0 := by simp [curveVel_def]

/-- Linearity of `curveVel` under pointwise addition on $[0, 1]$. -/
theorem curveVel_add {γ₁ γ₂ : ℝ → ℝ³} {t : ℝ}
    (h₁ : DifferentiableWithinAt ℝ γ₁ (Set.Icc 0 1) t)
    (h₂ : DifferentiableWithinAt ℝ γ₂ (Set.Icc 0 1) t) :
    curveVel (fun s ↦ γ₁ s + γ₂ s) t = curveVel γ₁ t + curveVel γ₂ t :=
  derivWithin_add h₁ h₂

/-- Linearity of `curveVel` under pointwise subtraction on $[0, 1]$. -/
theorem curveVel_sub {γ₁ γ₂ : ℝ → ℝ³} {t : ℝ}
    (h₁ : DifferentiableWithinAt ℝ γ₁ (Set.Icc 0 1) t)
    (h₂ : DifferentiableWithinAt ℝ γ₂ (Set.Icc 0 1) t) :
    curveVel (fun s ↦ γ₁ s - γ₂ s) t = curveVel γ₁ t - curveVel γ₂ t :=
  derivWithin_sub h₁ h₂

/-- Linearity of `curveVel` under constant scalar multiplication on $[0, 1]$. -/
theorem curveVel_smul (c : ℝ) {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : DifferentiableWithinAt ℝ γ (Set.Icc 0 1) t) :
    curveVel (fun s ↦ c • γ s) t = c • curveVel γ t :=
  derivWithin_const_smul c hγ

/-- If $\gamma$ is $C^1$ on $[0, 1]$, then `curveVel γ` is continuous on $[0, 1]$. -/
theorem continuousOn_curveVel {γ : ℝ → ℝ³} (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 1)) :
    ContinuousOn (curveVel γ) (Set.Icc 0 1) :=
  (ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).continuous.comp_continuousOn
    (hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)

/-- If $\gamma$ is $C^2$ on $[0, 1]$, then `curveVel γ` is $C^1$ on $[0, 1]$. -/
theorem contDiffOn_curveVel {γ : ℝ → ℝ³} (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (curveVel γ) (Set.Icc 0 1) :=
  (ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)).contDiff.comp_contDiffOn
    (hγ.fderivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 1) (by norm_num))

/-- If $\gamma$ is $C^2$ on $[0, 1]$, then `curveAccel γ` is continuous on $[0, 1]$. -/
theorem continuousOn_curveAccel {γ : ℝ → ℝ³} (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) :
    ContinuousOn (curveAccel γ) (Set.Icc 0 1) :=
  continuousOn_curveVel (contDiffOn_curveVel hγ)

@[simp]
lemma curveAccel_const (c : ℝ³) (t : ℝ) : curveAccel (fun _ ↦ c) t = 0 := by
  have hvel : curveVel (fun _ ↦ c) = fun _ ↦ (0 : ℝ³) := funext (curveVel_const c)
  simp [curveAccel_def, hvel]

/-- Linearity of `curveAccel` under pointwise addition of $C^2$ curves on $[0, 1]$. -/
theorem curveAccel_add {γ₁ γ₂ : ℝ → ℝ³} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h₁ : ContDiffOn ℝ 2 γ₁ (Set.Icc 0 1)) (h₂ : ContDiffOn ℝ 2 γ₂ (Set.Icc 0 1)) :
    curveAccel (fun s ↦ γ₁ s + γ₂ s) t = curveAccel γ₁ t + curveAccel γ₂ t := by
  have hvel_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      curveVel (fun u ↦ γ₁ u + γ₂ u) s = curveVel γ₁ s + curveVel γ₂ s := fun s hs ↦
    curveVel_add ((h₁ s hs).differentiableWithinAt (by norm_num))
      ((h₂ s hs).differentiableWithinAt (by norm_num))
  rw [curveAccel_def, derivWithin_congr hvel_eq (hvel_eq t ht)]
  exact derivWithin_add (((contDiffOn_curveVel h₁) t ht).differentiableWithinAt one_ne_zero)
    (((contDiffOn_curveVel h₂) t ht).differentiableWithinAt one_ne_zero)

/-- Linearity of `curveAccel` under pointwise subtraction of $C^2$ curves on $[0, 1]$. -/
theorem curveAccel_sub {γ₁ γ₂ : ℝ → ℝ³} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h₁ : ContDiffOn ℝ 2 γ₁ (Set.Icc 0 1)) (h₂ : ContDiffOn ℝ 2 γ₂ (Set.Icc 0 1)) :
    curveAccel (fun s ↦ γ₁ s - γ₂ s) t = curveAccel γ₁ t - curveAccel γ₂ t := by
  have hvel_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      curveVel (fun u ↦ γ₁ u - γ₂ u) s = curveVel γ₁ s - curveVel γ₂ s := fun s hs ↦
    curveVel_sub ((h₁ s hs).differentiableWithinAt (by norm_num))
      ((h₂ s hs).differentiableWithinAt (by norm_num))
  rw [curveAccel_def, derivWithin_congr hvel_eq (hvel_eq t ht)]
  exact derivWithin_sub (((contDiffOn_curveVel h₁) t ht).differentiableWithinAt one_ne_zero)
    (((contDiffOn_curveVel h₂) t ht).differentiableWithinAt one_ne_zero)

/-- Linearity of `curveAccel` under constant scalar multiplication of a $C^2$ curve on $[0, 1]$. -/
theorem curveAccel_smul (c : ℝ) {γ : ℝ → ℝ³} {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 1)) :
    curveAccel (fun s ↦ c • γ s) t = c • curveAccel γ t := by
  have hvel_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      curveVel (fun u ↦ c • γ u) s = c • curveVel γ s := fun s hs ↦
    curveVel_smul c ((hγ s hs).differentiableWithinAt (by norm_num))
  rw [curveAccel_def, derivWithin_congr hvel_eq (hvel_eq t ht)]
  exact derivWithin_const_smul c
    (((contDiffOn_curveVel hγ) t ht).differentiableWithinAt one_ne_zero)

/-- The set $\Gamma(p, q, \Omega)$ of $C^1$ paths $\gamma$ on $[0, 1]$ from $p$ to $q$ constrained
to the zero level set $\{\varphi = 0\}$. -/
def admissiblePaths (φ : ℝ³ → ℝ) (p q : ℝ³) : Set (ℝ → ℝ³) :=
  {γ | ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (γ t) = 0}
lemma admissiblePaths_def (φ : ℝ³ → ℝ) (p q : ℝ³) :
    admissiblePaths φ p q =
      {γ | ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (γ t) = 0} := rfl
@[simp, grind =]
lemma mem_admissiblePaths_iff {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³} :
    γ ∈ admissiblePaths φ p q ↔
      ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (γ t) = 0 := Iff.rfl

private lemma ae_uIoc_zero_one_mem_Ioo :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne] with t ht₁ ht
  rw [uIoc_of_le zero_le_one] at ht
  exact ⟨ht.1, lt_of_le_of_ne ht.2 ht₁⟩

/-- Arc length $\int_0^1 \|\dot{\gamma}(t)\|\,dt$ of a curve $\gamma$ on $[0, 1]$. -/
noncomputable def curveLength (γ : ℝ → ℝ³) : ℝ := ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖
lemma curveLength_def (γ : ℝ → ℝ³) : curveLength γ = ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ := rfl

/-- `curveLength γ` agrees with $\int_0^1 \|\mathrm{deriv}\,\gamma(t)\|\,dt$ since `curveVel γ`
and `deriv γ` coincide on $(0, 1)$. -/
theorem curveLength_eq_integral_deriv (γ : ℝ → ℝ³) :
    curveLength γ = ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_zero_one_mem_Ioo] with t ht hmem
  rw [curveVel_eq_deriv_of_mem_Ioo (ht hmem)]

/-- Arc length on $[0, 1]$ is nonnegative. -/
theorem curveLength_nonneg (γ : ℝ → ℝ³) : 0 ≤ curveLength γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _

/-- Kinetic energy $\frac{1}{2}\int_0^1 \|\dot{\gamma}(t)\|^2\,dt$ of a curve $\gamma$ on
$[0, 1]$. -/
noncomputable def curveKineticEnergy (γ : ℝ → ℝ³) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ 2
lemma curveKineticEnergy_def (γ : ℝ → ℝ³) :
    curveKineticEnergy γ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ 2 := rfl

/-- `curveKineticEnergy γ` agrees with $\frac{1}{2}\int_0^1 \|\mathrm{deriv}\,\gamma(t)\|^2\,dt$. -/
theorem curveKineticEnergy_eq_integral_deriv (γ : ℝ → ℝ³) :
    curveKineticEnergy γ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ ^ 2 := by
  rw [curveKineticEnergy_def]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_zero_one_mem_Ioo] with t ht hmem
  rw [curveVel_eq_deriv_of_mem_Ioo (ht hmem)]

/-- Kinetic energy on $[0, 1]$ is nonnegative. -/
theorem curveKineticEnergy_nonneg (γ : ℝ → ℝ³) : 0 ≤ curveKineticEnergy γ :=
  mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)

/-- The $m$-power velocity functional $\int_0^1 \|\dot{\gamma}(t)\|^m\,dt$ on $[0, 1]$ for
$m \in \mathbb{R}$. -/
noncomputable def curvePEnergy (m : ℝ) (γ : ℝ → ℝ³) : ℝ := ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ m
lemma curvePEnergy_def (m : ℝ) (γ : ℝ → ℝ³) :
    curvePEnergy m γ = ∫ t in (0 : ℝ)..1, ‖curveVel γ t‖ ^ m := rfl

/-- At exponent $m = 2$, `curvePEnergy 2 γ` equals twice `curveKineticEnergy γ`. -/
theorem curvePEnergy_two_eq_two_mul_curveKineticEnergy (γ : ℝ → ℝ³) :
    curvePEnergy 2 γ = 2 * curveKineticEnergy γ := by
  rw [curvePEnergy_def, curveKineticEnergy_def, ← mul_assoc]; norm_num [Real.rpow_two]

/-- At exponent $m = 1$, `curvePEnergy 1 γ` equals `curveLength γ`. -/
theorem curvePEnergy_one_eq_curveLength (γ : ℝ → ℝ³) : curvePEnergy 1 γ = curveLength γ := by
  simp [curvePEnergy_def, curveLength_def]

/-- `curvePEnergy m γ` agrees with $\int_0^1 \|\mathrm{deriv}\,\gamma(t)\|^m\,dt$. -/
theorem curvePEnergy_eq_integral_deriv (m : ℝ) (γ : ℝ → ℝ³) :
    curvePEnergy m γ = ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ ^ m := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_zero_one_mem_Ioo] with t ht hmem
  rw [curveVel_eq_deriv_of_mem_Ioo (ht hmem)]

/-- For every real exponent $m \in \mathbb{R}$, `curvePEnergy m γ` is nonnegative. -/
theorem curvePEnergy_nonneg (m : ℝ) (γ : ℝ → ℝ³) : 0 ≤ curvePEnergy m γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) m

/-- Infimal geodesic arc length
$L(p, q) = \inf_{\gamma \in \Gamma(p, q, \{\varphi = 0\})} \int_0^1 \|\dot{\gamma}(t)\|\,dt$. -/
noncomputable def geodesicLength (φ : ℝ³ → ℝ) (p q : ℝ³) : ℝ :=
  sInf (curveLength '' admissiblePaths φ p q)
lemma geodesicLength_def (φ : ℝ³ → ℝ) (p q : ℝ³) :
    geodesicLength φ p q = sInf (curveLength '' admissiblePaths φ p q) := rfl

/-- The image of `admissiblePaths φ p q` under `curveLength` is bounded below by $0$. -/
theorem bddBelow_image_curveLength (φ : ℝ³ → ℝ) (p q : ℝ³) :
    BddBelow (curveLength '' admissiblePaths φ p q) :=
  ⟨0, fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ curveLength_nonneg γ⟩

/-- The image of `admissiblePaths φ p q` under `curvePEnergy m` is bounded below by $0$. -/
theorem bddBelow_image_curvePEnergy (m : ℝ) (φ : ℝ³ → ℝ) (p q : ℝ³) :
    BddBelow (curvePEnergy m '' admissiblePaths φ p q) :=
  ⟨0, fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ curvePEnergy_nonneg m γ⟩

/-- Infimal squared energy distance
$d^2(p, q) = \inf_{\gamma \in \Gamma(p, q, \{\varphi = 0\})} \int_0^1 \|\dot{\gamma}(t)\|^2\,dt$. -/
noncomputable def geodesicEnergyDistSq (φ : ℝ³ → ℝ) (p q : ℝ³) : ℝ :=
  sInf (curvePEnergy 2 '' admissiblePaths φ p q)
lemma geodesicEnergyDistSq_def (φ : ℝ³ → ℝ) (p q : ℝ³) :
    geodesicEnergyDistSq φ p q = sInf (curvePEnergy 2 '' admissiblePaths φ p q) := rfl

/-- Energy geodesic distance $d(p, q) = \sqrt{d^2(p, q)}$ between $p$ and $q$ on
$\{\varphi = 0\}$. -/
noncomputable def geodesicEnergyDist (φ : ℝ³ → ℝ) (p q : ℝ³) : ℝ :=
  Real.sqrt (geodesicEnergyDistSq φ p q)
lemma geodesicEnergyDist_def (φ : ℝ³ → ℝ) (p q : ℝ³) :
    geodesicEnergyDist φ p q = Real.sqrt (geodesicEnergyDistSq φ p q) := rfl

/-- `geodesicEnergyDist φ p q` is nonnegative. -/
theorem geodesicEnergyDist_nonneg (φ : ℝ³ → ℝ) (p q : ℝ³) : 0 ≤ geodesicEnergyDist φ p q :=
  Real.sqrt_nonneg _

/-- When `admissiblePaths φ p q` is nonempty, `geodesicEnergyDist φ p q ^ 2` recovers
`geodesicEnergyDistSq φ p q`. -/
theorem geodesicEnergyDist_sq {φ : ℝ³ → ℝ} {p q : ℝ³} (hne : (admissiblePaths φ p q).Nonempty) :
    geodesicEnergyDist φ p q ^ 2 = geodesicEnergyDistSq φ p q :=
  Real.sq_sqrt (le_csInf (hne.image _) fun _ ⟨γ, _, hγ⟩ ↦ hγ ▸ curvePEnergy_nonneg 2 γ)

/-- Predicate asserting that $\gamma$ is a $C^2$ geodesic from $p$ to $q$ on $\{\varphi = 0\}$:
$\gamma \in \Gamma(p, q, \{\varphi = 0\})$, $\gamma$ is $C^2$ on $[0, 1]$, and at every
$t \in [0, 1]$, $\ddot{\gamma}(t)$ is orthogonal to every vector orthogonal to
$\nabla\varphi(\gamma(t))$. -/
def IsLevelSetGeodesic (φ : ℝ³ → ℝ) (p q : ℝ³) (γ : ℝ → ℝ³) : Prop :=
  γ ∈ admissiblePaths φ p q ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : ℝ³, ⟪gradient φ (γ t), v⟫_ℝ = 0 → ⟪curveAccel γ t, v⟫_ℝ = 0
lemma isLevelSetGeodesic_def (φ : ℝ³ → ℝ) (p q : ℝ³) (γ : ℝ → ℝ³) :
    IsLevelSetGeodesic φ p q γ =
      (γ ∈ admissiblePaths φ p q ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : ℝ³,
          ⟪gradient φ (γ t), v⟫_ℝ = 0 → ⟪curveAccel γ t, v⟫_ℝ = 0) := rfl
@[simp, grind =]
lemma isLevelSetGeodesic_iff {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³} :
    IsLevelSetGeodesic φ p q γ ↔
      γ ∈ admissiblePaths φ p q ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : ℝ³,
          ⟪gradient φ (γ t), v⟫_ℝ = 0 → ⟪curveAccel γ t, v⟫_ℝ = 0 := Iff.rfl

/-- Along any level-set geodesic $\gamma$ where $\varphi$ is differentiable at $\gamma(t)$ for all
$t \in [0, 1]$, acceleration is orthogonal to velocity:
$\langle \ddot{\gamma}(t), \dot{\gamma}(t)\rangle = 0$. -/
theorem inner_curveAccel_curveVel_eq_zero_of_isLevelSetGeodesic
    {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³} (hgeo : IsLevelSetGeodesic φ p q γ)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ (γ t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪curveAccel γ t, curveVel γ t⟫_ℝ = 0 := by
  intro t ht
  obtain ⟨hadm, _, horth⟩ := isLevelSetGeodesic_iff.mp hgeo
  obtain ⟨hC1, _, _, h0⟩ := mem_admissiblePaths_iff.mp hadm
  exact horth t ht (curveVel γ t)
    (inner_gradient_deriv_eq_zero_of_mapsTo_levelSet ht (hφ t ht)
      ((hC1 t ht).differentiableWithinAt one_ne_zero) h0)

/-- Any $C^2$ admissible curve $\gamma$ on $\{\varphi = 0\}$ whose acceleration $\ddot{\gamma}(t)$
is parallel to `levelSetUnitNormal φ (γ t)` at every $t \in [0, 1]$ is a level-set geodesic. -/
theorem isLevelSetGeodesic_of_parallel_levelSetUnitNormal
    {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³} (hadm : γ ∈ admissiblePaths φ p q)
    (hC2 : ContDiffOn ℝ 2 γ (Set.Icc 0 1))
    (hpar : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c : ℝ, curveAccel γ t = c • levelSetUnitNormal φ (γ t)) :
    IsLevelSetGeodesic φ p q γ := by
  refine isLevelSetGeodesic_iff.mpr ⟨hadm, hC2, fun t ht v hv ↦ ?_⟩
  obtain ⟨c, hc⟩ := hpar t ht
  rw [hc, levelSetUnitNormal_def, smul_smul, real_inner_smul_left, hv, mul_zero]

/-- When `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ` and $\nabla\varphi(\gamma(t)) \ne 0$ along $[0, 1]$,
`IsLevelSetGeodesic φ p q γ` is equivalent to $\ddot{\gamma}(t)$ being orthogonal to the geometric
tangent space `surfaceTangentSpace (levelSet φ 0) (γ t)` for every $t \in [0, 1]$. -/
theorem isLevelSetGeodesic_iff_orthog_surfaceTangentSpace
    {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hreg : ∀ t ∈ Set.Icc (0 : ℝ) 1, gradient φ (γ t) ≠ 0) :
    IsLevelSetGeodesic φ p q γ ↔
      γ ∈ admissiblePaths φ p q ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ v ∈ surfaceTangentSpace (levelSet φ 0) (γ t), ⟪curveAccel γ t, v⟫_ℝ = 0 := by
  rw [isLevelSetGeodesic_iff]
  refine and_congr_right fun hadm ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have hmem : γ t ∈ levelSet φ 0 :=
    mem_levelSet_iff.mpr ((mem_admissiblePaths_iff.mp hadm).2.2.2 t ht)
  rw [surfaceTangentSpace_levelSet_eq isOpen_univ (mem_univ _) hφ.contDiffOn hmem (hreg t ht)]
  rfl

/-- Predicate asserting that $\gamma$ is a minimal geodesic from $p$ to $q$ on $\{\varphi = 0\}$:
$\gamma$ is a level-set geodesic and achieves minimal arc length over `admissiblePaths φ p q`. -/
def IsMinimalGeodesic (φ : ℝ³ → ℝ) (p q : ℝ³) (γ : ℝ → ℝ³) : Prop :=
  IsLevelSetGeodesic φ p q γ ∧ ∀ ξ ∈ admissiblePaths φ p q, curveLength γ ≤ curveLength ξ
lemma isMinimalGeodesic_def (φ : ℝ³ → ℝ) (p q : ℝ³) (γ : ℝ → ℝ³) :
    IsMinimalGeodesic φ p q γ =
      (IsLevelSetGeodesic φ p q γ ∧
        ∀ ξ ∈ admissiblePaths φ p q, curveLength γ ≤ curveLength ξ) := rfl
@[simp, grind =]
lemma isMinimalGeodesic_iff {φ : ℝ³ → ℝ} {p q : ℝ³} {γ : ℝ → ℝ³} :
    IsMinimalGeodesic φ p q γ ↔
      IsLevelSetGeodesic φ p q γ ∧
        ∀ ξ ∈ admissiblePaths φ p q, curveLength γ ≤ curveLength ξ := Iff.rfl

/-- Predicate asserting that $\gamma$ has constant speed $\|\dot{\gamma}(t)\| = c$ on $[0, 1]$. -/
def IsConstantSpeedCurve (γ : ℝ → ℝ³) : Prop := ∃ c : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖curveVel γ t‖ = c
lemma isConstantSpeedCurve_def (γ : ℝ → ℝ³) :
    IsConstantSpeedCurve γ = (∃ c : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖curveVel γ t‖ = c) := rfl
@[simp, grind =]
lemma isConstantSpeedCurve_iff {γ : ℝ → ℝ³} :
    IsConstantSpeedCurve γ ↔ ∃ c : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖curveVel γ t‖ = c := Iff.rfl

/-! ### Sections 2.1–2.5: Lagrangians, optimality conditions, GDA, and PDHG updates -/

/-- Constrained geodesic saddle-point Lagrangian
$\mathcal{L}[\gamma, \lambda] = \frac{1}{2}\int_0^1 \|\dot{\gamma}(t)\|^2\,dt
+ \int_0^1 \lambda(t)\varphi(\gamma(t))\,dt$. -/
noncomputable def geodesicLagrangian (φ : ℝ³ → ℝ) (γ : ℝ → ℝ³) (lam : ℝ → ℝ) : ℝ :=
  curveKineticEnergy γ + ∫ t in (0 : ℝ)..1, lam t * φ (γ t)
lemma geodesicLagrangian_def (φ : ℝ³ → ℝ) (γ : ℝ → ℝ³) (lam : ℝ → ℝ) :
    geodesicLagrangian φ γ lam = curveKineticEnergy γ + ∫ t in (0 : ℝ)..1, lam t * φ (γ t) := rfl

/-- Regularized geodesic saddle-point Lagrangian
$\mathcal{L}_\varepsilon[\gamma, \lambda] = \mathcal{L}[\gamma, \lambda]
- \frac{\varepsilon}{2}\int_0^1 \lambda(t)^2\,dt$. -/
noncomputable def regGeodesicLagrangian (φ : ℝ³ → ℝ) (ε : ℝ) (γ : ℝ → ℝ³) (lam : ℝ → ℝ) : ℝ :=
  geodesicLagrangian φ γ lam - (ε / 2) * ∫ t in (0 : ℝ)..1, (lam t) ^ 2
lemma regGeodesicLagrangian_def (φ : ℝ³ → ℝ) (ε : ℝ) (γ : ℝ → ℝ³) (lam : ℝ → ℝ) :
    regGeodesicLagrangian φ ε γ lam =
      geodesicLagrangian φ γ lam - (ε / 2) * ∫ t in (0 : ℝ)..1, (lam t) ^ 2 := rfl

/-- Expanded integral formula for `regGeodesicLagrangian`. -/
theorem regGeodesicLagrangian_eq (φ : ℝ³ → ℝ) (ε : ℝ) (γ : ℝ → ℝ³) (lam : ℝ → ℝ) :
    regGeodesicLagrangian φ ε γ lam =
      curveKineticEnergy γ + (∫ t in (0 : ℝ)..1, lam t * φ (γ t)) -
        (ε / 2) * ∫ t in (0 : ℝ)..1, (lam t) ^ 2 := rfl

/-- First-order saddle-point optimality conditions for $(\lambda, \gamma)$:
$\gamma \in \Gamma(p, q, \{\varphi = 0\})$, $\gamma$ is $C^2$ on $[0, 1]$, and
$-\ddot{\gamma}(t) + \lambda(t)\nabla\varphi(\gamma(t)) = 0$ for every $t \in [0, 1]$. -/
def IsOptimalityPair (φ : ℝ³ → ℝ) (p q : ℝ³) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) : Prop :=
  γ ∈ admissiblePaths φ p q ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, -curveAccel γ t + lam t • gradient φ (γ t) = 0
lemma isOptimalityPair_def (φ : ℝ³ → ℝ) (p q : ℝ³) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    IsOptimalityPair φ p q lam γ =
      (γ ∈ admissiblePaths φ p q ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, -curveAccel γ t + lam t • gradient φ (γ t) = 0) := rfl
@[simp, grind =]
lemma isOptimalityPair_iff {φ : ℝ³ → ℝ} {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³} :
    IsOptimalityPair φ p q lam γ ↔
      γ ∈ admissiblePaths φ p q ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, -curveAccel γ t + lam t • gradient φ (γ t) = 0 := Iff.rfl

/-- Dual variational derivative
$\frac{\delta\mathcal{L}}{\delta\lambda}(t) = \varphi(\gamma(t))$. -/
def lagrangianDualVarDeriv (φ : ℝ³ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ := φ (γ t)
lemma lagrangianDualVarDeriv_def (φ : ℝ³ → ℝ) (γ : ℝ → ℝ³) :
    lagrangianDualVarDeriv φ γ = fun t ↦ φ (γ t) := rfl
@[simp, grind =]
lemma lagrangianDualVarDeriv_apply (φ : ℝ³ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    lagrangianDualVarDeriv φ γ t = φ (γ t) := rfl

/-- Primal variational derivative
$\frac{\delta\mathcal{L}}{\delta\gamma}(t) =
-\ddot{\gamma}(t) + \lambda(t)\nabla\varphi(\gamma(t))$. -/
noncomputable def lagrangianPrimalVarDeriv (φ : ℝ³ → ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  -curveAccel γ t + lam t • gradient φ (γ t)
lemma lagrangianPrimalVarDeriv_def (φ : ℝ³ → ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    lagrangianPrimalVarDeriv φ lam γ = fun t ↦ -curveAccel γ t + lam t • gradient φ (γ t) := rfl
@[simp, grind =]
lemma lagrangianPrimalVarDeriv_apply (φ : ℝ³ → ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    lagrangianPrimalVarDeriv φ lam γ t = -curveAccel γ t + lam t • gradient φ (γ t) := rfl

/-- Dual variational derivative
$\frac{\delta\mathcal{L}_\varepsilon}{\delta\lambda}(t) =
\varphi(\gamma(t)) - \varepsilon\lambda(t)$ of the regularized Lagrangian. -/
def regLagrangianDualVarDeriv (φ : ℝ³ → ℝ) (ε : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  φ (γ t) - ε * lam t
lemma regLagrangianDualVarDeriv_def (φ : ℝ³ → ℝ) (ε : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    regLagrangianDualVarDeriv φ ε lam γ = fun t ↦ φ (γ t) - ε * lam t := rfl
@[simp, grind =]
lemma regLagrangianDualVarDeriv_apply (φ : ℝ³ → ℝ) (ε : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    regLagrangianDualVarDeriv φ ε lam γ t = φ (γ t) - ε * lam t := rfl

/-- Primal variational derivative
$\frac{\delta\mathcal{L}_\varepsilon}{\delta\gamma}(t) =
-\ddot{\gamma}(t) + \lambda(t)\nabla\varphi(\gamma(t))$ of the regularized Lagrangian. -/
noncomputable def regLagrangianPrimalVarDeriv (φ : ℝ³ → ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  -curveAccel γ t + lam t • gradient φ (γ t)
lemma regLagrangianPrimalVarDeriv_def (φ : ℝ³ → ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    regLagrangianPrimalVarDeriv φ lam γ = fun t ↦ -curveAccel γ t + lam t • gradient φ (γ t) := rfl
@[simp, grind =]
lemma regLagrangianPrimalVarDeriv_apply (φ : ℝ³ → ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    regLagrangianPrimalVarDeriv φ lam γ t = -curveAccel γ t + lam t • gradient φ (γ t) := rfl

/-- Unregularized GDA dual ascent step
$\lambda_{k+1}(t) = \lambda_k(t) + \tau_\lambda \varphi(\gamma_k(t))$. -/
def gdaDualStep (φ : ℝ³ → ℝ) (τLam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  lam t + τLam * φ (γ t)
lemma gdaDualStep_def (φ : ℝ³ → ℝ) (τLam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    gdaDualStep φ τLam lam γ = fun t ↦ lam t + τLam * φ (γ t) := rfl
@[simp, grind =]
lemma gdaDualStep_apply (φ : ℝ³ → ℝ) (τLam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    gdaDualStep φ τLam lam γ t = lam t + τLam * φ (γ t) := rfl

/-- Unregularized GDA primal descent step
$\gamma_{k+1}(t) = \gamma_k(t)
- \tau_\gamma(-\ddot{\gamma}_k(t) + \lambda_{k+1}(t)\nabla\varphi(\gamma_k(t)))$. -/
noncomputable def gdaPrimalStep (φ : ℝ³ → ℝ) (τLam τGam : ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  γ t - τGam • (-curveAccel γ t + gdaDualStep φ τLam lam γ t • gradient φ (γ t))
lemma gdaPrimalStep_def (φ : ℝ³ → ℝ) (τLam τGam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    gdaPrimalStep φ τLam τGam lam γ =
      fun t ↦ γ t - τGam • (-curveAccel γ t + gdaDualStep φ τLam lam γ t • gradient φ (γ t)) := rfl
@[simp, grind =]
lemma gdaPrimalStep_apply (φ : ℝ³ → ℝ) (τLam τGam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    gdaPrimalStep φ τLam τGam lam γ t =
      γ t - τGam • (-curveAccel γ t + gdaDualStep φ τLam lam γ t • gradient φ (γ t)) := rfl

/-- Combined unregularized GDA map $(\lambda_k, \gamma_k) \mapsto (\lambda_{k+1}, \gamma_{k+1})$. -/
noncomputable def gdaStep (φ : ℝ³ → ℝ) (τLam τGam : ℝ)
    (u : (ℝ → ℝ) × (ℝ → ℝ³)) : (ℝ → ℝ) × (ℝ → ℝ³) :=
  (gdaDualStep φ τLam u.1 u.2, gdaPrimalStep φ τLam τGam u.1 u.2)
lemma gdaStep_def (φ : ℝ³ → ℝ) (τLam τGam : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    gdaStep φ τLam τGam u = (gdaDualStep φ τLam u.1 u.2, gdaPrimalStep φ τLam τGam u.1 u.2) := rfl
@[simp, grind =]
lemma gdaStep_apply (φ : ℝ³ → ℝ) (τLam τGam : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    gdaStep φ τLam τGam u = (gdaDualStep φ τLam u.1 u.2, gdaPrimalStep φ τLam τGam u.1 u.2) := rfl

/-- Regularized dual proximal-ascent update
$\lambda_{k+1}(t) =
\frac{1}{1 + \varepsilon\tau_\lambda}(\lambda_k(t) + \tau_\lambda\varphi(\gamma_k(t)))$. -/
noncomputable def regDualStep (φ : ℝ³ → ℝ) (ε τLam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  (1 / (1 + ε * τLam)) * (lam t + τLam * φ (γ t))
lemma regDualStep_def (φ : ℝ³ → ℝ) (ε τLam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    regDualStep φ ε τLam lam γ = fun t ↦ (1 / (1 + ε * τLam)) * (lam t + τLam * φ (γ t)) := rfl
@[simp, grind =]
lemma regDualStep_apply (φ : ℝ³ → ℝ) (ε τLam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    regDualStep φ ε τLam lam γ t = (1 / (1 + ε * τLam)) * (lam t + τLam * φ (γ t)) := rfl

/-- Equivalence between the implicit regularized dual equation
$\lambda_{k+1}(t) = \lambda_k(t) + \tau_\lambda(\varphi(\gamma_k(t)) - \varepsilon\lambda_{k+1}(t))$
and the explicit formula `regDualStep` when $1 + \varepsilon\tau_\lambda \ne 0$. -/
theorem implicit_regDualStep_iff {φ : ℝ³ → ℝ} {ε τLam : ℝ} (hden : 1 + ε * τLam ≠ 0)
    (lam lamNext : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    lamNext t = lam t + τLam * (φ (γ t) - ε * lamNext t) ↔
      lamNext t = regDualStep φ ε τLam lam γ t := by
  rw [regDualStep_apply]
  constructor
  · intro h
    have hmul : (1 + ε * τLam) * lamNext t = lam t + τLam * φ (γ t) := by linarith
    field_simp [hden]; linarith
  · intro h; rw [h]; field_simp [hden]; ring

/-- Regularized GDA primal descent step
$\gamma_{k+1}(t) = \gamma_k(t)
- \tau_\gamma(-\ddot{\gamma}_k(t) + \lambda_{k+1}(t)\nabla\varphi(\gamma_k(t)))$. -/
noncomputable def regGdaPrimalStep (φ : ℝ³ → ℝ) (ε τLam τGam : ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  γ t - τGam • (-curveAccel γ t + regDualStep φ ε τLam lam γ t • gradient φ (γ t))
lemma regGdaPrimalStep_def (φ : ℝ³ → ℝ) (ε τLam τGam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    regGdaPrimalStep φ ε τLam τGam lam γ =
      fun t ↦ γ t - τGam •
        (-curveAccel γ t + regDualStep φ ε τLam lam γ t • gradient φ (γ t)) := rfl
@[simp, grind =]
lemma regGdaPrimalStep_apply (φ : ℝ³ → ℝ) (ε τLam τGam : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    regGdaPrimalStep φ ε τLam τGam lam γ t =
      γ t - τGam • (-curveAccel γ t + regDualStep φ ε τLam lam γ t • gradient φ (γ t)) := rfl

/-- Combined regularized GDA map $(\lambda_k, \gamma_k) \mapsto (\lambda_{k+1}, \gamma_{k+1})$. -/
noncomputable def regGdaStep (φ : ℝ³ → ℝ) (ε τLam τGam : ℝ)
    (u : (ℝ → ℝ) × (ℝ → ℝ³)) : (ℝ → ℝ) × (ℝ → ℝ³) :=
  (regDualStep φ ε τLam u.1 u.2, regGdaPrimalStep φ ε τLam τGam u.1 u.2)
lemma regGdaStep_def (φ : ℝ³ → ℝ) (ε τLam τGam : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    regGdaStep φ ε τLam τGam u =
      (regDualStep φ ε τLam u.1 u.2, regGdaPrimalStep φ ε τLam τGam u.1 u.2) := rfl
@[simp, grind =]
lemma regGdaStep_apply (φ : ℝ³ → ℝ) (ε τLam τGam : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    regGdaStep φ ε τLam τGam u =
      (regDualStep φ ε τLam u.1 u.2, regGdaPrimalStep φ ε τLam τGam u.1 u.2) := rfl

/-- Dual relaxation operator
$\tilde{\lambda}_{k+1}(t) = \lambda_{k+1}(t) + \omega(\lambda_{k+1}(t) - \lambda_k(t))$. -/
def extrapolatedDual (ω : ℝ) (lam lamNext : ℝ → ℝ) (t : ℝ) : ℝ :=
  lamNext t + ω * (lamNext t - lam t)
lemma extrapolatedDual_def (ω : ℝ) (lam lamNext : ℝ → ℝ) :
    extrapolatedDual ω lam lamNext = fun t ↦ lamNext t + ω * (lamNext t - lam t) := rfl
@[simp, grind =]
lemma extrapolatedDual_apply (ω : ℝ) (lam lamNext : ℝ → ℝ) (t : ℝ) :
    extrapolatedDual ω lam lamNext t = lamNext t + ω * (lamNext t - lam t) := rfl

/-- Extrapolated PDHG dual multiplier $\tilde{\lambda}_{k+1}(t)$ obtained by relaxing
`regDualStep φ ε τLam lam γ` against `lam` with parameter $\omega$. -/
noncomputable def pdhgExtrapolatedDual (φ : ℝ³ → ℝ) (ε τLam ω : ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  extrapolatedDual ω lam (regDualStep φ ε τLam lam γ) t
lemma pdhgExtrapolatedDual_def (φ : ℝ³ → ℝ) (ε τLam ω : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    pdhgExtrapolatedDual φ ε τLam ω lam γ =
      fun t ↦ extrapolatedDual ω lam (regDualStep φ ε τLam lam γ) t := rfl
@[simp, grind =]
lemma pdhgExtrapolatedDual_apply (φ : ℝ³ → ℝ) (ε τLam ω : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    pdhgExtrapolatedDual φ ε τLam ω lam γ t =
      extrapolatedDual ω lam (regDualStep φ ε τLam lam γ) t := rfl

/-- Accelerated PDHG primal update
$\gamma_{k+1}(t) = \gamma_k(t)
- \tau_\gamma(-\ddot{\gamma}_k(t) + \tilde{\lambda}_{k+1}(t)\nabla\varphi(\gamma_k(t)))$. -/
noncomputable def pdhgPrimalStep (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  γ t - τGam • (-curveAccel γ t + pdhgExtrapolatedDual φ ε τLam ω lam γ t • gradient φ (γ t))
lemma pdhgPrimalStep_def (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    pdhgPrimalStep φ ε τLam τGam ω lam γ =
      fun t ↦ γ t - τGam •
        (-curveAccel γ t + pdhgExtrapolatedDual φ ε τLam ω lam γ t • gradient φ (γ t)) := rfl
@[simp, grind =]
lemma pdhgPrimalStep_apply (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    pdhgPrimalStep φ ε τLam τGam ω lam γ t =
      γ t - τGam •
        (-curveAccel γ t + pdhgExtrapolatedDual φ ε τLam ω lam γ t • gradient φ (γ t)) := rfl

/-- Single iteration $(\lambda_k, \gamma_k) \mapsto (\lambda_{k+1}, \gamma_{k+1})$ of the
semi-discrete regularized accelerated PDHG scheme. -/
noncomputable def pdhgStep (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ)
    (u : (ℝ → ℝ) × (ℝ → ℝ³)) : (ℝ → ℝ) × (ℝ → ℝ³) :=
  (regDualStep φ ε τLam u.1 u.2, pdhgPrimalStep φ ε τLam τGam ω u.1 u.2)
lemma pdhgStep_def (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgStep φ ε τLam τGam ω u =
      (regDualStep φ ε τLam u.1 u.2, pdhgPrimalStep φ ε τLam τGam ω u.1 u.2) := rfl
@[simp, grind =]
lemma pdhgStep_apply (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgStep φ ε τLam τGam ω u =
      (regDualStep φ ε τLam u.1 u.2, pdhgPrimalStep φ ε τLam τGam ω u.1 u.2) := rfl

/-- $k$-step iterate sequence $U_k = (\lambda_k, \gamma_k)$ of `pdhgStep` starting from $U_0$. -/
noncomputable def pdhgIter (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ)
    (u₀ : (ℝ → ℝ) × (ℝ → ℝ³)) : ℕ → (ℝ → ℝ) × (ℝ → ℝ³)
  | 0 => u₀
  | k + 1 => pdhgStep φ ε τLam τGam ω (pdhgIter φ ε τLam τGam ω u₀ k)
@[simp, grind =]
lemma pdhgIter_zero (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u₀ : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgIter φ ε τLam τGam ω u₀ 0 = u₀ := rfl
@[simp, grind =]
lemma pdhgIter_succ (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u₀ : (ℝ → ℝ) × (ℝ → ℝ³)) (k : ℕ) :
    pdhgIter φ ε τLam τGam ω u₀ (k + 1) =
      pdhgStep φ ε τLam τGam ω (pdhgIter φ ε τLam τGam ω u₀ k) := rfl
lemma pdhgIter_def (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u₀ : (ℝ → ℝ) × (ℝ → ℝ³)) (k : ℕ) :
    pdhgIter φ ε τLam τGam ω u₀ k = (pdhgStep φ ε τLam τGam ω)^[k] u₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pdhgIter_succ, ih, Function.iterate_succ_apply']

/-- Implicit-diffusion PDHG transition relation on $[0, 1]$ between $(\lambda_k, \gamma_k)$ and
$(\lambda_{k+1}, \gamma_{k+1})$, where $-\ddot{\gamma}_{k+1}$ is treated implicitly in the primal
step. -/
def IsImplicitPdhgStep (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ)
    (lam lamNext : ℝ → ℝ) (γ γNext : ℝ → ℝ³) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    lamNext t = regDualStep φ ε τLam lam γ t ∧
      γNext t = γ t - τGam •
        (-curveAccel γNext t + extrapolatedDual ω lam lamNext t • gradient φ (γ t))
lemma isImplicitPdhgStep_def (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ)
    (lam lamNext : ℝ → ℝ) (γ γNext : ℝ → ℝ³) :
    IsImplicitPdhgStep φ ε τLam τGam ω lam lamNext γ γNext =
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        lamNext t = regDualStep φ ε τLam lam γ t ∧
          γNext t = γ t - τGam •
            (-curveAccel γNext t + extrapolatedDual ω lam lamNext t • gradient φ (γ t))) := rfl
@[simp, grind =]
lemma isImplicitPdhgStep_iff {φ : ℝ³ → ℝ} {ε τLam τGam ω : ℝ}
    {lam lamNext : ℝ → ℝ} {γ γNext : ℝ → ℝ³} :
    IsImplicitPdhgStep φ ε τLam τGam ω lam lamNext γ γNext ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lamNext t = regDualStep φ ε τLam lam γ t ∧
          γNext t = γ t - τGam •
            (-curveAccel γNext t + extrapolatedDual ω lam lamNext t • gradient φ (γ t)) := Iff.rfl

/-- Specialization of `IsImplicitPdhgStep` at $\omega = 1$, where the extrapolated multiplier
reduces to $2\lambda_{k+1}(t) - \lambda_k(t)$. -/
theorem isImplicitPdhgStep_one_iff (φ : ℝ³ → ℝ) (ε τLam τGam : ℝ)
    (lam lamNext : ℝ → ℝ) (γ γNext : ℝ → ℝ³) :
    IsImplicitPdhgStep φ ε τLam τGam 1 lam lamNext γ γNext ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lamNext t = regDualStep φ ε τLam lam γ t ∧
          γNext t = γ t - τGam •
            (-curveAccel γNext t + (2 * lamNext t - lam t) • gradient φ (γ t)) := by
  rw [isImplicitPdhgStep_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ?_
  rw [extrapolatedDual_apply,
    show lamNext t + 1 * (lamNext t - lam t) = 2 * lamNext t - lam t by ring]

/-! ### Sections 3.1–3.3: High-resolution PDE system, equilibrium, tube regularity, and Lyapunov -/

/-- Solution predicate for the high-resolution PDHG PDE system on a flow-time domain
$S \subseteq \mathbb{R}$, with flow time $s \in S$ as the first argument (`lam s t` models
$\lambda(t, s)$ and `γ s t` models $\gamma(t, s)$) and curve parameter $t \in [0, 1]$ as the
second argument. -/
def IsPdhgPdeSolution (φ : ℝ³ → ℝ) (ε α : ℝ) (p q : ℝ³) (S : Set ℝ)
    (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℝ → ℝ³) : Prop :=
  (∀ s ∈ S, γ s 0 = p ∧ γ s 1 = q) ∧
    (∀ s ∈ S, ContinuousOn (lam s) (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 (γ s) (Set.Icc 0 1)) ∧
    ∀ s ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s' ↦ lam s' t) (-ε * lam s t + φ (γ s t)) S s ∧
        HasDerivWithinAt (fun s' ↦ γ s' t)
          (curveAccel (γ s) t - ((1 - α * ε) * lam s t + α * φ (γ s t)) • gradient φ (γ s t)) S s
lemma isPdhgPdeSolution_def (φ : ℝ³ → ℝ) (ε α : ℝ) (p q : ℝ³) (S : Set ℝ)
    (lam : ℝ → ℝ → ℝ) (γ : ℝ → ℝ → ℝ³) :
    IsPdhgPdeSolution φ ε α p q S lam γ =
      ((∀ s ∈ S, γ s 0 = p ∧ γ s 1 = q) ∧
        (∀ s ∈ S, ContinuousOn (lam s) (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 (γ s) (Set.Icc 0 1)) ∧
        ∀ s ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s' ↦ lam s' t) (-ε * lam s t + φ (γ s t)) S s ∧
            HasDerivWithinAt (fun s' ↦ γ s' t)
              (curveAccel (γ s) t -
                ((1 - α * ε) * lam s t + α * φ (γ s t)) • gradient φ (γ s t)) S s) := rfl
@[simp, grind =]
lemma isPdhgPdeSolution_iff {φ : ℝ³ → ℝ} {ε α : ℝ} {p q : ℝ³} {S : Set ℝ}
    {lam : ℝ → ℝ → ℝ} {γ : ℝ → ℝ → ℝ³} :
    IsPdhgPdeSolution φ ε α p q S lam γ ↔
      (∀ s ∈ S, γ s 0 = p ∧ γ s 1 = q) ∧
        (∀ s ∈ S, ContinuousOn (lam s) (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 (γ s) (Set.Icc 0 1)) ∧
        ∀ s ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun s' ↦ lam s' t) (-ε * lam s t + φ (γ s t)) S s ∧
            HasDerivWithinAt (fun s' ↦ γ s' t)
              (curveAccel (γ s) t -
                ((1 - α * ε) * lam s t + α * φ (γ s t)) • gradient φ (γ s t)) S s := Iff.rfl

/-- Steady-state equilibrium predicate for $(\lambda^*, \gamma^*)$ on $[0, 1]$: fixed endpoints
$\gamma^*(0) = p$ and $\gamma^*(1) = q$, regularity $\lambda^* \in C^0([0, 1])$ and
$\gamma^* \in C^2([0, 1])$, $-\varepsilon\lambda^*(t) + \varphi(\gamma^*(t)) = 0$, and
$\ddot{\gamma}^*(t)
- ((1 - \alpha\varepsilon)\lambda^*(t) + \alpha\varphi(\gamma^*(t)))\nabla\varphi(\gamma^*(t))
= 0$. -/
def IsPdhgEquilibrium (φ : ℝ³ → ℝ) (ε α : ℝ) (p q : ℝ³) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ ContinuousOn lam (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -ε * lam t + φ (γ t) = 0 ∧
        curveAccel γ t - ((1 - α * ε) * lam t + α * φ (γ t)) • gradient φ (γ t) = 0
lemma isPdhgEquilibrium_def (φ : ℝ³ → ℝ) (ε α : ℝ) (p q : ℝ³) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    IsPdhgEquilibrium φ ε α p q lam γ =
      (γ 0 = p ∧ γ 1 = q ∧ ContinuousOn lam (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          -ε * lam t + φ (γ t) = 0 ∧
            curveAccel γ t - ((1 - α * ε) * lam t + α * φ (γ t)) • gradient φ (γ t) = 0) := rfl
@[simp, grind =]
lemma isPdhgEquilibrium_iff {φ : ℝ³ → ℝ} {ε α : ℝ} {p q : ℝ³} {lam : ℝ → ℝ} {γ : ℝ → ℝ³} :
    IsPdhgEquilibrium φ ε α p q lam γ ↔
      γ 0 = p ∧ γ 1 = q ∧ ContinuousOn lam (Set.Icc 0 1) ∧ ContDiffOn ℝ 2 γ (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          -ε * lam t + φ (γ t) = 0 ∧
            curveAccel γ t - ((1 - α * ε) * lam t + α * φ (γ t)) • gradient φ (γ t) = 0 := Iff.rfl

/-- A flow-time-stationary pair `(fun _ ↦ lam, fun _ ↦ γ)` solves the PDHG PDE system on
$[0, \infty)$ if and only if `(lam, γ)` satisfies `IsPdhgEquilibrium`. -/
theorem isPdhgPdeSolution_const_iff_isPdhgEquilibrium
    (φ : ℝ³ → ℝ) (ε α : ℝ) (p q : ℝ³) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    IsPdhgPdeSolution φ ε α p q (Set.Ici 0) (fun _ ↦ lam) (fun _ ↦ γ) ↔
      IsPdhgEquilibrium φ ε α p q lam γ := by
  rw [isPdhgPdeSolution_iff, isPdhgEquilibrium_iff]
  constructor
  · rintro ⟨hbc, hreg, hpde⟩
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have hud : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 h0
    refine ⟨(hbc 0 h0).1, (hbc 0 h0).2, (hreg 0 h0).1, (hreg 0 h0).2, fun t ht ↦ ?_⟩
    obtain ⟨hd_lam, hd_gam⟩ := hpde 0 h0 t ht
    exact ⟨(hd_lam.derivWithin hud).symm.trans
        ((hasDerivWithinAt_const 0 (Set.Ici 0) (lam t)).derivWithin hud),
      (hd_gam.derivWithin hud).symm.trans
        ((hasDerivWithinAt_const 0 (Set.Ici 0) (γ t)).derivWithin hud)⟩
  · rintro ⟨hp, hq, hlam, hγ, heq⟩
    refine ⟨fun _ _ ↦ ⟨hp, hq⟩, fun _ _ ↦ ⟨hlam, hγ⟩, fun s _ t ht ↦ ?_⟩
    rw [(heq t ht).1, (heq t ht).2]
    exact ⟨hasDerivWithinAt_const s (Set.Ici 0) (lam t),
      hasDerivWithinAt_const s (Set.Ici 0) (γ t)⟩

/-- Tubular regularity condition on `closedTube φ a = {x | |φ x| ≤ a}`: $a > 0$, $\nu > 0$,
$\varphi$ is $C^2$ on `closedTube φ a`, and for all $x \in \mathrm{closedTube}\,\varphi\,a$,
$\|\nabla\varphi(x)\|^2 \ge \nu$ and $2 a \|D^2\varphi(x)\| \le \nu$. -/
def IsLevelSetTubeRegular (φ : ℝ³ → ℝ) (a ν : ℝ) : Prop :=
  0 < a ∧ 0 < ν ∧ ContDiffOn ℝ 2 φ (closedTube φ a) ∧
    ∀ x ∈ closedTube φ a,
      ν ≤ ‖gradient φ x‖ ^ 2 ∧
        2 * a * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian φ x)‖ ≤ ν
lemma isLevelSetTubeRegular_def (φ : ℝ³ → ℝ) (a ν : ℝ) :
    IsLevelSetTubeRegular φ a ν =
      (0 < a ∧ 0 < ν ∧ ContDiffOn ℝ 2 φ (closedTube φ a) ∧
        ∀ x ∈ closedTube φ a,
          ν ≤ ‖gradient φ x‖ ^ 2 ∧
            2 * a * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian φ x)‖ ≤ ν) := rfl
@[simp, grind =]
lemma isLevelSetTubeRegular_iff {φ : ℝ³ → ℝ} {a ν : ℝ} :
    IsLevelSetTubeRegular φ a ν ↔
      0 < a ∧ 0 < ν ∧ ContDiffOn ℝ 2 φ (closedTube φ a) ∧
        ∀ x ∈ closedTube φ a,
          ν ≤ ‖gradient φ x‖ ^ 2 ∧
            2 * a * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian φ x)‖ ≤ ν := Iff.rfl

/-- If $\varphi \colon \mathbb{R}^3 \to \mathbb{R}$ is $C^2$ at $x$, the Fréchet derivative
`fderiv ℝ (gradient φ) x` coincides with `Matrix.toEuclideanCLM (euclideanHessian φ x)`. -/
theorem fderiv_gradient_eq_toEuclideanCLM_euclideanHessian
    {φ : ℝ³ → ℝ} {x : ℝ³} (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (gradient φ) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian φ x) := by
  let L := (InnerProductSpace.toDual ℝ ℝ³).symm.toLinearIsometry.toContinuousLinearMap
  have hg : DifferentiableAt ℝ (gradient φ) x :=
    (L.contDiff.contDiffAt.comp x
      (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  ext v i
  have hv := fderiv_gradient_eq_matVecMul_euclideanHessian hg v
  rw [matVecMul_def] at hv
  exact congrArg (fun w : ℝ³ ↦ w i) hv

/-- If $\varphi \colon \mathbb{R}^3 \to \mathbb{R}$ is $C^2$ at $x$, the operator norm of
`fderiv ℝ (gradient φ) x` equals the operator norm of
`Matrix.toEuclideanCLM (euclideanHessian φ x)`. -/
theorem norm_fderiv_gradient_eq_norm_toEuclideanCLM_euclideanHessian
    {φ : ℝ³ → ℝ} {x : ℝ³} (hφ : ContDiffAt ℝ 2 φ x) :
    ‖fderiv ℝ (gradient φ) x‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessian φ x)‖ :=
  congrArg norm (fderiv_gradient_eq_toEuclideanCLM_euclideanHessian hφ)

/-- Lyapunov functional
$J(\lambda, \gamma) = \int_0^1 (-\varepsilon\lambda(t) + \varphi(\gamma(t)))^2\,dt
+ \mu\int_0^1 \|\ddot{\gamma}(t) -
((1 - \alpha\varepsilon)\lambda(t) + \alpha\varphi(\gamma(t)))\nabla\varphi(\gamma(t))\|^2\,dt$. -/
noncomputable def pdhgLyapunov (φ : ℝ³ → ℝ) (ε α μ : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) : ℝ :=
  (∫ t in (0 : ℝ)..1, (-ε * lam t + φ (γ t)) ^ 2) +
    μ * ∫ t in (0 : ℝ)..1,
      ‖curveAccel γ t - ((1 - α * ε) * lam t + α * φ (γ t)) • gradient φ (γ t)‖ ^ 2
lemma pdhgLyapunov_def (φ : ℝ³ → ℝ) (ε α μ : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    pdhgLyapunov φ ε α μ lam γ =
      (∫ t in (0 : ℝ)..1, (-ε * lam t + φ (γ t)) ^ 2) +
        μ * ∫ t in (0 : ℝ)..1,
          ‖curveAccel γ t - ((1 - α * ε) * lam t + α * φ (γ t)) • gradient φ (γ t)‖ ^ 2 := rfl

/-- For $\mu \ge 0$, `pdhgLyapunov φ ε α μ lam γ` is nonnegative. -/
theorem pdhgLyapunov_nonneg {φ : ℝ³ → ℝ} {ε α μ : ℝ} (hμ : 0 ≤ μ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    0 ≤ pdhgLyapunov φ ε α μ lam γ :=
  add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hμ (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _))

/-! ### Section 4: Initializations, finite-difference scheme, error metrics, and variations -/

/-- Straight-line initial curve $\gamma_0(t) = (1 - t)p + t q$ from $p$ to $q$. -/
def lineInitCurve (p q : ℝ³) (t : ℝ) : ℝ³ := (1 - t) • p + t • q
lemma lineInitCurve_def (p q : ℝ³) : lineInitCurve p q = fun t ↦ (1 - t) • p + t • q := rfl
@[simp, grind =]
lemma lineInitCurve_apply (p q : ℝ³) (t : ℝ) : lineInitCurve p q t = (1 - t) • p + t • q := rfl
lemma lineInitCurve_zero (p q : ℝ³) : lineInitCurve p q 0 = p := by simp
lemma lineInitCurve_one (p q : ℝ³) : lineInitCurve p q 1 = q := by simp

/-- Constant zero initial dual multiplier $\lambda_0(t) = 0$. -/
def zeroDualInit : ℝ → ℝ := fun _ ↦ 0
lemma zeroDualInit_def : zeroDualInit = fun _ ↦ (0 : ℝ) := rfl
@[simp, grind =]
lemma zeroDualInit_apply (t : ℝ) : zeroDualInit t = 0 := rfl

/-- Perturbed quadratic initial curve
$\gamma_0(t) = (1 - t)p + \tau_r t(1 - t)r + t q$ parameterized by $r \in \mathbb{R}^3$ and
$\tau_r \in \mathbb{R}$. -/
def randomQuadInitCurve (p q r : ℝ³) (τr : ℝ) (t : ℝ) : ℝ³ :=
  (1 - t) • p + (τr * (1 - t) * t) • r + t • q
lemma randomQuadInitCurve_def (p q r : ℝ³) (τr : ℝ) :
    randomQuadInitCurve p q r τr = fun t ↦ (1 - t) • p + (τr * (1 - t) * t) • r + t • q := rfl
@[simp, grind =]
lemma randomQuadInitCurve_apply (p q r : ℝ³) (τr : ℝ) (t : ℝ) :
    randomQuadInitCurve p q r τr t = (1 - t) • p + (τr * (1 - t) * t) • r + t • q := rfl
lemma randomQuadInitCurve_zero (p q r : ℝ³) (τr : ℝ) :
    randomQuadInitCurve p q r τr 0 = p := by simp
lemma randomQuadInitCurve_one (p q r : ℝ³) (τr : ℝ) :
    randomQuadInitCurve p q r τr 1 = q := by simp

/-- Uniform mesh step $\Delta t = 1 / m$ for a grid of $m$ subintervals on $[0, 1]$. -/
noncomputable def discreteGridStep (m : ℕ) : ℝ := 1 / (m : ℝ)
lemma discreteGridStep_def (m : ℕ) : discreteGridStep m = 1 / (m : ℝ) := rfl
@[simp, grind =]
lemma discreteGridStep_apply (m : ℕ) : discreteGridStep m = 1 / (m : ℝ) := rfl

/-- Uniform mesh node $t_i = i \Delta t$ at grid index $i \in \mathbb{N}$. -/
noncomputable def discreteGridPoint (m i : ℕ) : ℝ := (i : ℝ) * discreteGridStep m
lemma discreteGridPoint_def (m : ℕ) :
    discreteGridPoint m = fun (i : ℕ) ↦ (i : ℝ) * discreteGridStep m := rfl
@[simp, grind =]
lemma discreteGridPoint_apply (m i : ℕ) :
    discreteGridPoint m i = (i : ℝ) * discreteGridStep m := rfl

/-- Centered second finite difference
$\frac{\gamma(t_{i+1}) - 2\gamma(t_i) + \gamma(t_{i-1})}{\Delta t^2}$ at interior grid index $i$. -/
noncomputable def discreteSecondDiff (m : ℕ) (γ : ℕ → ℝ³) (i : ℕ) : ℝ³ :=
  (1 / discreteGridStep m ^ 2) • (γ (i + 1) - (2 : ℝ) • γ i + γ (i - 1))
lemma discreteSecondDiff_def (m : ℕ) (γ : ℕ → ℝ³) :
    discreteSecondDiff m γ =
      fun i ↦ (1 / discreteGridStep m ^ 2) • (γ (i + 1) - (2 : ℝ) • γ i + γ (i - 1)) := rfl
@[simp, grind =]
lemma discreteSecondDiff_apply (m : ℕ) (γ : ℕ → ℝ³) (i : ℕ) :
    discreteSecondDiff m γ i =
      (1 / discreteGridStep m ^ 2) • (γ (i + 1) - (2 : ℝ) • γ i + γ (i - 1)) := rfl

/-- Fully discrete PDHG dual update at grid node $i$:
$\lambda_{k+1}(t_i) =
\frac{1}{1 + \varepsilon\tau_\lambda}(\lambda_k(t_i) + \tau_\lambda\varphi(\gamma_k(t_i)))$. -/
noncomputable def discretePdhgDualStep (φ : ℝ³ → ℝ) (ε τLam : ℝ)
    (lam : ℕ → ℝ) (γ : ℕ → ℝ³) (i : ℕ) : ℝ :=
  (1 / (1 + ε * τLam)) * (lam i + τLam * φ (γ i))
lemma discretePdhgDualStep_def (φ : ℝ³ → ℝ) (ε τLam : ℝ) (lam : ℕ → ℝ) (γ : ℕ → ℝ³) :
    discretePdhgDualStep φ ε τLam lam γ =
      fun i ↦ (1 / (1 + ε * τLam)) * (lam i + τLam * φ (γ i)) := rfl
@[simp, grind =]
lemma discretePdhgDualStep_apply (φ : ℝ³ → ℝ) (ε τLam : ℝ) (lam : ℕ → ℝ) (γ : ℕ → ℝ³) (i : ℕ) :
    discretePdhgDualStep φ ε τLam lam γ i = (1 / (1 + ε * τLam)) * (lam i + τLam * φ (γ i)) := rfl

/-- Fully discrete PDHG extrapolated dual multiplier
$\tilde{\lambda}_{k+1}(t_i) = \lambda_{k+1}(t_i) + \omega(\lambda_{k+1}(t_i) - \lambda_k(t_i))$. -/
noncomputable def discretePdhgExtrapolatedDual (φ : ℝ³ → ℝ) (ε τLam ω : ℝ)
    (lam : ℕ → ℝ) (γ : ℕ → ℝ³) (i : ℕ) : ℝ :=
  discretePdhgDualStep φ ε τLam lam γ i + ω * (discretePdhgDualStep φ ε τLam lam γ i - lam i)
lemma discretePdhgExtrapolatedDual_def (φ : ℝ³ → ℝ) (ε τLam ω : ℝ) (lam : ℕ → ℝ) (γ : ℕ → ℝ³) :
    discretePdhgExtrapolatedDual φ ε τLam ω lam γ =
      fun i ↦ discretePdhgDualStep φ ε τLam lam γ i +
        ω * (discretePdhgDualStep φ ε τLam lam γ i - lam i) := rfl
@[simp, grind =]
lemma discretePdhgExtrapolatedDual_apply (φ : ℝ³ → ℝ) (ε τLam ω : ℝ)
    (lam : ℕ → ℝ) (γ : ℕ → ℝ³) (i : ℕ) :
    discretePdhgExtrapolatedDual φ ε τLam ω lam γ i =
      discretePdhgDualStep φ ε τLam lam γ i +
        ω * (discretePdhgDualStep φ ε τLam lam γ i - lam i) := rfl

/-- Fully discrete PDHG primal update on $\{0, \ldots, m\}$ enforcing boundary conditions
$0 \mapsto p$, $m \mapsto q$ (for $m > 0$), and the centered finite-difference update on interior
indices $1 \le i < m$. -/
noncomputable def discretePdhgPrimalStep (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (lam : ℕ → ℝ) (γ : ℕ → ℝ³) (i : ℕ) : ℝ³ :=
  if i = 0 then p
  else if i < m then
    γ i - τGam • (-discreteSecondDiff m γ i +
      discretePdhgExtrapolatedDual φ ε τLam ω lam γ i • gradient φ (γ i))
  else if i = m then q
  else γ i
lemma discretePdhgPrimalStep_def (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (lam : ℕ → ℝ) (γ : ℕ → ℝ³) :
    discretePdhgPrimalStep φ m ε τLam τGam ω p q lam γ =
      fun i ↦
        if i = 0 then p
        else if i < m then
          γ i - τGam • (-discreteSecondDiff m γ i +
            discretePdhgExtrapolatedDual φ ε τLam ω lam γ i • gradient φ (γ i))
        else if i = m then q
        else γ i := rfl
@[simp, grind =]
lemma discretePdhgPrimalStep_apply (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (lam : ℕ → ℝ) (γ : ℕ → ℝ³) (i : ℕ) :
    discretePdhgPrimalStep φ m ε τLam τGam ω p q lam γ i =
      if i = 0 then p
      else if i < m then
        γ i - τGam • (-discreteSecondDiff m γ i +
          discretePdhgExtrapolatedDual φ ε τLam ω lam γ i • gradient φ (γ i))
      else if i = m then q
      else γ i := rfl
lemma discretePdhgPrimalStep_zero (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (lam : ℕ → ℝ) (γ : ℕ → ℝ³) :
    discretePdhgPrimalStep φ m ε τLam τGam ω p q lam γ 0 = p := by simp
lemma discretePdhgPrimalStep_last (φ : ℝ³ → ℝ) {m : ℕ} (hm : 0 < m) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (lam : ℕ → ℝ) (γ : ℕ → ℝ³) :
    discretePdhgPrimalStep φ m ε τLam τGam ω p q lam γ m = q := by simp [hm.ne']
lemma discretePdhgPrimalStep_interior (φ : ℝ³ → ℝ) {m i : ℕ} (hi₀ : 1 ≤ i) (him : i < m)
    (ε τLam τGam ω : ℝ) (p q : ℝ³) (lam : ℕ → ℝ) (γ : ℕ → ℝ³) :
    discretePdhgPrimalStep φ m ε τLam τGam ω p q lam γ i =
      γ i - τGam • (-discreteSecondDiff m γ i +
        discretePdhgExtrapolatedDual φ ε τLam ω lam γ i • gradient φ (γ i)) := by
  simp [Nat.pos_iff_ne_zero.mp hi₀, him]

/-- Combined fully discrete PDHG iteration step on $\{0, \ldots, m\}$. -/
noncomputable def discretePdhgStep (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (u : (ℕ → ℝ) × (ℕ → ℝ³)) : (ℕ → ℝ) × (ℕ → ℝ³) :=
  (discretePdhgDualStep φ ε τLam u.1 u.2, discretePdhgPrimalStep φ m ε τLam τGam ω p q u.1 u.2)
lemma discretePdhgStep_def (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (u : (ℕ → ℝ) × (ℕ → ℝ³)) :
    discretePdhgStep φ m ε τLam τGam ω p q u =
      (discretePdhgDualStep φ ε τLam u.1 u.2,
        discretePdhgPrimalStep φ m ε τLam τGam ω p q u.1 u.2) := rfl
@[simp, grind =]
lemma discretePdhgStep_apply (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (u : (ℕ → ℝ) × (ℕ → ℝ³)) :
    discretePdhgStep φ m ε τLam τGam ω p q u =
      (discretePdhgDualStep φ ε τLam u.1 u.2,
        discretePdhgPrimalStep φ m ε τLam τGam ω p q u.1 u.2) := rfl

/-- $k$-step iterate sequence of `discretePdhgStep` starting from discrete initial data $u_0$. -/
noncomputable def discretePdhgIter (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (u₀ : (ℕ → ℝ) × (ℕ → ℝ³)) : ℕ → (ℕ → ℝ) × (ℕ → ℝ³)
  | 0 => u₀
  | k + 1 => discretePdhgStep φ m ε τLam τGam ω p q (discretePdhgIter φ m ε τLam τGam ω p q u₀ k)
@[simp, grind =]
lemma discretePdhgIter_zero (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (u₀ : (ℕ → ℝ) × (ℕ → ℝ³)) :
    discretePdhgIter φ m ε τLam τGam ω p q u₀ 0 = u₀ := rfl
@[simp, grind =]
lemma discretePdhgIter_succ (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (u₀ : (ℕ → ℝ) × (ℕ → ℝ³)) (k : ℕ) :
    discretePdhgIter φ m ε τLam τGam ω p q u₀ (k + 1) =
      discretePdhgStep φ m ε τLam τGam ω p q (discretePdhgIter φ m ε τLam τGam ω p q u₀ k) := rfl
lemma discretePdhgIter_def (φ : ℝ³ → ℝ) (m : ℕ) (ε τLam τGam ω : ℝ) (p q : ℝ³)
    (u₀ : (ℕ → ℝ) × (ℕ → ℝ³)) (k : ℕ) :
    discretePdhgIter φ m ε τLam τGam ω p q u₀ k =
      (discretePdhgStep φ m ε τLam τGam ω p q)^[k] u₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [discretePdhgIter_succ, ih, Function.iterate_succ_apply']

/-- Absolute geodesic length error $|L(\gamma) - d|$ against target geodesic distance $d$. -/
noncomputable def geodesicAbsError (γ : ℝ → ℝ³) (d : ℝ) : ℝ := |curveLength γ - d|
lemma geodesicAbsError_def (γ : ℝ → ℝ³) (d : ℝ) : geodesicAbsError γ d = |curveLength γ - d| := rfl
@[simp, grind =]
lemma geodesicAbsError_apply (γ : ℝ → ℝ³) (d : ℝ) :
    geodesicAbsError γ d = |curveLength γ - d| := rfl

/-- Relative geodesic length error $|L(\gamma) - d| / d$ against target geodesic distance $d$. -/
noncomputable def geodesicRelError (γ : ℝ → ℝ³) (d : ℝ) : ℝ := |curveLength γ - d| / d
lemma geodesicRelError_def (γ : ℝ → ℝ³) (d : ℝ) :
    geodesicRelError γ d = |curveLength γ - d| / d := rfl
@[simp, grind =]
lemma geodesicRelError_apply (γ : ℝ → ℝ³) (d : ℝ) :
    geodesicRelError γ d = |curveLength γ - d| / d := rfl

/-- Discrete surface error
$|\lambda^\top \varphi(\gamma)| = |\sum_{i=0}^m \lambda_i \varphi(\gamma_i)|$ over grid nodes
$\{0, \ldots, m\}$. -/
def discreteSurfaceError (φ : ℝ³ → ℝ) (m : ℕ) (lam : ℕ → ℝ) (γ : ℕ → ℝ³) : ℝ :=
  |∑ i ∈ Finset.range (m + 1), lam i * φ (γ i)|
lemma discreteSurfaceError_def (φ : ℝ³ → ℝ) (m : ℕ) (lam : ℕ → ℝ) (γ : ℕ → ℝ³) :
    discreteSurfaceError φ m lam γ = |∑ i ∈ Finset.range (m + 1), lam i * φ (γ i)| := rfl
@[simp, grind =]
lemma discreteSurfaceError_apply (φ : ℝ³ → ℝ) (m : ℕ) (lam : ℕ → ℝ) (γ : ℕ → ℝ³) :
    discreteSurfaceError φ m lam γ = |∑ i ∈ Finset.range (m + 1), lam i * φ (γ i)| := rfl

/-- Continuous surface error $|\int_0^1 \lambda(t)\varphi(\gamma(t))\,dt|$ on $[0, 1]$. -/
noncomputable def continuousSurfaceError (φ : ℝ³ → ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) : ℝ :=
  |∫ t in (0 : ℝ)..1, lam t * φ (γ t)|
lemma continuousSurfaceError_def (φ : ℝ³ → ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    continuousSurfaceError φ lam γ = |∫ t in (0 : ℝ)..1, lam t * φ (γ t)| := rfl
@[simp, grind =]
lemma continuousSurfaceError_apply (φ : ℝ³ → ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    continuousSurfaceError φ lam γ = |∫ t in (0 : ℝ)..1, lam t * φ (γ t)| := rfl

/-- Double-dual update
$\bar{\lambda}_{k+1}(t) =
\frac{1}{1 + \varepsilon\tau_\lambda}(\tilde{\lambda}_{k+1}(t) + \tau_\lambda\varphi(\gamma_k(t)))$
used in the first PDHG variation. -/
noncomputable def pdhgVar1BarDual (φ : ℝ³ → ℝ) (ε τLam ω : ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  (1 / (1 + ε * τLam)) * (pdhgExtrapolatedDual φ ε τLam ω lam γ t + τLam * φ (γ t))
lemma pdhgVar1BarDual_def (φ : ℝ³ → ℝ) (ε τLam ω : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    pdhgVar1BarDual φ ε τLam ω lam γ =
      fun t ↦ (1 / (1 + ε * τLam)) *
        (pdhgExtrapolatedDual φ ε τLam ω lam γ t + τLam * φ (γ t)) := rfl
@[simp, grind =]
lemma pdhgVar1BarDual_apply (φ : ℝ³ → ℝ) (ε τLam ω : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    pdhgVar1BarDual φ ε τLam ω lam γ t =
      (1 / (1 + ε * τLam)) * (pdhgExtrapolatedDual φ ε τLam ω lam γ t + τLam * φ (γ t)) := rfl

/-- Single iteration $(\lambda_k, \gamma_k) \mapsto (\bar{\lambda}_{k+1}, \gamma_{k+1})$ of the
first modified PDHG scheme. -/
noncomputable def pdhgVar1Step (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ)
    (u : (ℝ → ℝ) × (ℝ → ℝ³)) : (ℝ → ℝ) × (ℝ → ℝ³) :=
  (pdhgVar1BarDual φ ε τLam ω u.1 u.2, pdhgPrimalStep φ ε τLam τGam ω u.1 u.2)
lemma pdhgVar1Step_def (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgVar1Step φ ε τLam τGam ω u =
      (pdhgVar1BarDual φ ε τLam ω u.1 u.2, pdhgPrimalStep φ ε τLam τGam ω u.1 u.2) := rfl
@[simp, grind =]
lemma pdhgVar1Step_apply (φ : ℝ³ → ℝ) (ε τLam τGam ω : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgVar1Step φ ε τLam τGam ω u =
      (pdhgVar1BarDual φ ε τLam ω u.1 u.2, pdhgPrimalStep φ ε τLam τGam ω u.1 u.2) := rfl

/-- Euler-discretized extrapolated dual multiplier
$\tilde{\lambda}_{k+1}(t) = (1 - \alpha\varepsilon)\lambda_{k+1}(t) + \alpha\varphi(\gamma_k(t))$
used in the second PDHG variation. -/
noncomputable def pdhgVar2ExtrapolatedDual (φ : ℝ³ → ℝ) (ε τLam α : ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  (1 - α * ε) * regDualStep φ ε τLam lam γ t + α * φ (γ t)
lemma pdhgVar2ExtrapolatedDual_def (φ : ℝ³ → ℝ) (ε τLam α : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    pdhgVar2ExtrapolatedDual φ ε τLam α lam γ =
      fun t ↦ (1 - α * ε) * regDualStep φ ε τLam lam γ t + α * φ (γ t) := rfl
@[simp, grind =]
lemma pdhgVar2ExtrapolatedDual_apply (φ : ℝ³ → ℝ) (ε τLam α : ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    pdhgVar2ExtrapolatedDual φ ε τLam α lam γ t =
      (1 - α * ε) * regDualStep φ ε τLam lam γ t + α * φ (γ t) := rfl

/-- Primal update of the second PDHG variation using `pdhgVar2ExtrapolatedDual`. -/
noncomputable def pdhgVar2PrimalStep (φ : ℝ³ → ℝ) (ε τLam τGam α : ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  γ t - τGam • (-curveAccel γ t + pdhgVar2ExtrapolatedDual φ ε τLam α lam γ t • gradient φ (γ t))
lemma pdhgVar2PrimalStep_def (φ : ℝ³ → ℝ) (ε τLam τGam α : ℝ) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) :
    pdhgVar2PrimalStep φ ε τLam τGam α lam γ =
      fun t ↦ γ t - τGam •
        (-curveAccel γ t + pdhgVar2ExtrapolatedDual φ ε τLam α lam γ t • gradient φ (γ t)) := rfl
@[simp, grind =]
lemma pdhgVar2PrimalStep_apply (φ : ℝ³ → ℝ) (ε τLam τGam α : ℝ)
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    pdhgVar2PrimalStep φ ε τLam τGam α lam γ t =
      γ t - τGam •
        (-curveAccel γ t + pdhgVar2ExtrapolatedDual φ ε τLam α lam γ t • gradient φ (γ t)) := rfl

/-- Single iteration $(\lambda_k, \gamma_k) \mapsto (\lambda_{k+1}, \gamma_{k+1})$ of the second
modified PDHG scheme. -/
noncomputable def pdhgVar2Step (φ : ℝ³ → ℝ) (ε τLam τGam α : ℝ)
    (u : (ℝ → ℝ) × (ℝ → ℝ³)) : (ℝ → ℝ) × (ℝ → ℝ³) :=
  (regDualStep φ ε τLam u.1 u.2, pdhgVar2PrimalStep φ ε τLam τGam α u.1 u.2)
lemma pdhgVar2Step_def (φ : ℝ³ → ℝ) (ε τLam τGam α : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgVar2Step φ ε τLam τGam α u =
      (regDualStep φ ε τLam u.1 u.2, pdhgVar2PrimalStep φ ε τLam τGam α u.1 u.2) := rfl
@[simp, grind =]
lemma pdhgVar2Step_apply (φ : ℝ³ → ℝ) (ε τLam τGam α : ℝ) (u : (ℝ → ℝ) × (ℝ → ℝ³)) :
    pdhgVar2Step φ ε τLam τGam α u =
      (regDualStep φ ε τLam u.1 u.2, pdhgVar2PrimalStep φ ε τLam τGam α u.1 u.2) := rfl

/-- Algebraic identity expressing `pdhgExtrapolatedDual` as the linear combination
$(1 - \alpha\varepsilon)\lambda_k(t) + \alpha\varphi(\gamma_k(t))$ with
$\alpha = (1 + \omega)\frac{\tau_\lambda}{1 + \varepsilon\tau_\lambda}$. -/
theorem pdhgExtrapolatedDual_eq_convex_comb (φ : ℝ³ → ℝ) {ε τLam ω α : ℝ}
    (hden : 1 + ε * τLam ≠ 0) (hα : α = (1 + ω) * (τLam / (1 + ε * τLam)))
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    pdhgExtrapolatedDual φ ε τLam ω lam γ t = (1 - α * ε) * lam t + α * φ (γ t) := by
  rw [pdhgExtrapolatedDual_apply, extrapolatedDual_apply, regDualStep_apply, hα]
  field_simp [hden]; ring

/-- Algebraic identity rewriting `pdhgVar2ExtrapolatedDual` in difference form
$\lambda_{k+1}(t) + \frac{\alpha}{\tau_\lambda}(\lambda_{k+1}(t) - \lambda_k(t))$ when
$\tau_\lambda \ne 0$ and $1 + \varepsilon\tau_\lambda \ne 0$. -/
theorem pdhgVar2ExtrapolatedDual_eq_diff (φ : ℝ³ → ℝ) {ε τLam α : ℝ}
    (hτ : τLam ≠ 0) (hden : 1 + ε * τLam ≠ 0) (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    pdhgVar2ExtrapolatedDual φ ε τLam α lam γ t =
      regDualStep φ ε τLam lam γ t + (α / τLam) * (regDualStep φ ε τLam lam γ t - lam t) := by
  rw [pdhgVar2ExtrapolatedDual_apply, regDualStep_apply]; field_simp [hτ, hden]; ring

/-- Under $\alpha = (1 + \omega)\frac{\tau_\lambda}{1 + \varepsilon\tau_\lambda}$ with
$1 + \varepsilon\tau_\lambda \ne 0$, `pdhgVar2ExtrapolatedDual` equals
$\lambda_{k+1}(t) + \frac{1 + \omega}{1 + \varepsilon\tau_\lambda}(\lambda_{k+1}(t) - \lambda_k(t))$
pointwise on $\mathbb{R}$. -/
theorem pdhgVar2ExtrapolatedDual_eq_omega_diff (φ : ℝ³ → ℝ) {ε τLam ω α : ℝ}
    (hden : 1 + ε * τLam ≠ 0) (hα : α = (1 + ω) * (τLam / (1 + ε * τLam)))
    (lam : ℝ → ℝ) (γ : ℝ → ℝ³) (t : ℝ) :
    pdhgVar2ExtrapolatedDual φ ε τLam α lam γ t =
      regDualStep φ ε τLam lam γ t +
        ((1 + ω) / (1 + ε * τLam)) * (regDualStep φ ε τLam lam γ t - lam t) := by
  by_cases hτ : τLam = 0
  · subst hτ
    simp [hα]
  · rw [pdhgVar2ExtrapolatedDual_eq_diff φ hτ hden]
    have hcoeff : α / τLam = (1 + ω) / (1 + ε * τLam) := by
      rw [hα]
      field_simp [hτ, hden]
    rw [hcoeff]

end Papers.arxiv_2601_23244
