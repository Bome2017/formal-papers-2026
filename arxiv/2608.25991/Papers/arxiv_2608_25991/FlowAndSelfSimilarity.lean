module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huilong Ren, "Plasticity as Directional
   Stationarity: Yielding, Flow, and Hardening from One Functional", arXiv:2608.25991 (v1),
   https://arxiv.org/abs/2608.25991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25991.Defs
public import PaperLib.Analysis.Convex.MaxAffineEnvelope
public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import PaperLib.MeasureTheory.Integral.BathtubPrinciple
public import TauCeti.Analysis.Convex.Differentiability
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multidimensional Flow Rules, Nonsmooth Gauges, and Self-Similar Families

Formalization of Sections 2.4 and 2.5 of Huilong Ren's paper on directional-stationarity
plasticity, proved under standard Lean axioms.

## Main declarations

- Support functions, active direction selection, Danskin subdifferential, normality, and 1D `|ξ|`:
  `plasticSupportFun_convexHull`, `isMinOn_varFirst_iff_isMaxOn_work`,
  `mem_plasticActiveDirections_iff_isMaxOn`, `subdifferential_plasticSupportFun_eq_convexHull`,
  `inner_eq_plasticSupportFun_of_mem_subdifferential`, `reducedForce_eq_plasticSupportFun_sub`,
  `subdifferential_plasticSupportFun_eq_singleton_gradient`,
  `plasticSupportFun_unitInterval_eq_abs`.
- Regular non-associated rescaling and dissipation (`§2.4`):
  `reducedForce_rescaledNonAssocDirection`, `rescaledNonAssoc_ratio_pos`,
  `contDiffOn_rescaledNonAssocDirection`, `norm_rescaledNonAssocDirection_le`,
  `dissipatedWork_eq_dissipative_resistance`, `dissipatedWork_nonneg`.
- Nonsmooth gauges, max-gauges, forward/reverse slip, and inverse design (`§2.4`):
  `mem_subdifferential_isGauge_iff`, `inner_eq_of_mem_subdifferential_isGauge`,
  `reducedForce_eq_sub_of_mem_subdifferential_isGauge`,
  `inner_hasGradientAt_eq_of_isPositivelyHomogeneous`, `subdifferential_finsetSupFun_eq_convexHull`,
  `forwardReverse_max_eq_abs_sub`, `forwardReverse_le_zero_iff`, `inverseDesign_compatibility_iff`.
- Self-similar alignment PDE, ray solution, and homogeneous gauge families (`§2.5`):
  `reducedForce_of_gradient_alignment`, `selfSimilar_ray_ode_deriv`, `selfSimilar_ray_solution`,
  `selfSimilarPotentialHat`, `isPositivelyHomogeneous_selfSimilarPotentialHat`,
  `selfSimilar_general_yield_eq`, `hasGradientAt_selfSimilarGaugePotential`,
  `inner_selfSimilarTangent`, `reducedForce_selfSimilarTangent`, `hasGradientAt_selfSimilarYield`,
  `selfSimilarYield_m_one`, `selfSimilarYield_m_two`, `selfSimilarYield_m_four`,
  `selfSimilarYield_eq_zero_iff`.
- Hill quadratic, Drucker--Prager, and polyhedral gauges (`§2.5`):
  `hillQuadraticGauge`, `isGauge_hillQuadraticGauge`, `hasGradientAt_hillQuadraticGauge`,
  `selfSimilarYield_hillQuadraticGauge`, `selfSimilarTangent_hillQuadraticGauge`,
  `druckerPragerGauge`, `hasGradientAt_druckerPragerGauge`,
  `selfSimilarYield_druckerPragerGauge`, `selfSimilarTangent_druckerPragerGauge`,
  `polyhedralGauge`, `isGauge_polyhedralGauge`, `smul_subdifferential_polyhedralGauge_subset`.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`, lines 518--842):
  `\label{subsec:ss_assoc_nonassoc}`, `\label{eq:ss_selfsimilar_polyhedral_family}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open Filter Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace Pointwise Topology

/-! ### 1. Associated Flow and Support Functions (§2.4) -/

section SupportFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma plasticSupportFun_eq_sSup (U : Set H) (ξ : H) :
    plasticSupportFun U ξ = sSup ((fun N : H ↦ ⟪ξ, N⟫_ℝ) '' U) := by
  rw [plasticSupportFun_apply, Optimization.supEnvelope_def]

private lemma bddAbove_inner_image {U : Set H} (hbdd : Bornology.IsBounded U) (ξ : H) :
    BddAbove ((fun N : H ↦ ⟪ξ, N⟫_ℝ) '' U) := by
  obtain ⟨R, hRU⟩ := hbdd.subset_closedBall (0 : H)
  refine ⟨‖ξ‖ * R, ?_⟩; rintro _ ⟨N, hNU, rfl⟩
  have hN : ‖N‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hRU hNU
  exact (le_abs_self _).trans
    ((abs_real_inner_le_norm ξ N).trans (mul_le_mul_of_nonneg_left hN (norm_nonneg ξ)))

/-- Replacing $\mathcal{U}$ by $\mathrm{co}(\mathcal{U})$ leaves $G(\xi)$ unchanged
(`eq:ss_support_function`). -/
theorem plasticSupportFun_convexHull {U : Set H} (hne : U.Nonempty)
    (hbdd : Bornology.IsBounded U) (ξ : H) :
    plasticSupportFun (convexHull ℝ U) ξ = plasticSupportFun U ξ := by
  rw [plasticSupportFun_eq_sSup, plasticSupportFun_eq_sSup]
  apply le_antisymm
  · refine csSup_le ((convexHull_nonempty_iff.mpr hne).image _) ?_
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨N, hNU, hMN⟩ := ((innerₗ H ξ).convexOn convex_univ).exists_ge_of_mem_convexHull
      (Set.subset_univ U) hM
    exact hMN.trans (le_csSup (bddAbove_inner_image hbdd ξ) ⟨N, hNU, rfl⟩)
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨N, hNU, rfl⟩
    exact le_csSup (bddAbove_inner_image (isBounded_convexHull.mpr hbdd) ξ)
      ⟨N, subset_convexHull ℝ U hNU, rfl⟩

/-- Minimizing first variation at $\delta\lambda > 0$ equals maximizing $\langle \xi, N \rangle$
(`eq:ss_variational_direction_selection`). -/
theorem isMinOn_varFirst_iff_isMaxOn_work {U : Set H} {ξ M : H} {R δlam : ℝ}
    (hδ : 0 < δlam) :
    IsMinOn (fun N ↦ (-⟪ξ, N⟫_ℝ + R) * δlam) U M ↔ IsMaxOn (fun N ↦ ⟪ξ, N⟫_ℝ) U M := by
  refine ⟨fun h N hN ↦ ?_, fun h N hN ↦ ?_⟩
  · exact neg_le_neg_iff.mp (le_of_add_le_add_right (le_of_mul_le_mul_right (h hN) hδ))
  · have hle : ⟪ξ, N⟫_ℝ ≤ ⟪ξ, M⟫_ℝ := h hN
    exact mul_le_mul_of_nonneg_right (by linarith) hδ.le

/-- Active support directions coincide with maximizers on nonempty compact $\mathcal{U}$
(`eq:ss_variational_direction_selection`). -/
theorem mem_plasticActiveDirections_iff_isMaxOn {U : Set H} (hne : U.Nonempty)
    (hcomp : IsCompact U) (ξ M : H) :
    M ∈ plasticActiveDirections U ξ ↔ M ∈ U ∧ IsMaxOn (fun N ↦ ⟪ξ, N⟫_ℝ) U M := by
  have hcont : Continuous fun N : H ↦ ⟪ξ, N⟫_ℝ := continuous_const.inner continuous_id
  rw [plasticActiveDirections_def]
  exact Optimization.mem_activeSupSet_iff_isMaxOn hne hcomp
    (Φ := fun N y : H ↦ ⟪y, N⟫_ℝ) (x := ξ) hcont.continuousOn (p := M)

private lemma subdifferential_inner_singleton (N ξ : H) :
    TauCeti.subdifferential (innerₗ H) (fun y : H ↦ (⟪y, N⟫_ℝ : EReal)) ξ = {N} := by
  ext M; rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, Set.mem_singleton_iff]
  refine ⟨fun h ↦ eq_of_sub_eq_zero ?_, fun h y ↦ by rw [h]; simp [inner_sub_left]⟩
  rw [← norm_eq_zero]; by_contra hne
  have hpos : 0 < ‖M - N‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)
  have hpt := h (ξ + (M - N))
  simp only [add_sub_cancel_left, inner_add_left, inner_sub_left] at hpt
  have hsq : ⟪M - N, M - N⟫_ℝ ≤ 0 := by
    rw [inner_sub_right, inner_sub_left, inner_sub_left]; linarith
  exact hpos.not_ge ((real_inner_self_nonpos.mp hsq).symm ▸ by simp)

/-- On finite-dimensional $H$, $\partial G(\xi) = \mathrm{co}(\arg\max_{\mathcal{U}} \xi)$
(`eq:ss_support_subgradient`). -/
theorem subdifferential_plasticSupportFun_eq_convexHull [FiniteDimensional ℝ H]
    {U : Set H} (hne : U.Nonempty) (hcomp : IsCompact U) (ξ : H) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ (plasticSupportFun U y : EReal)) ξ =
      convexHull ℝ (plasticActiveDirections U ξ) := by
  have hsub := Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull hne hcomp
    (fun N _ ↦ ((innerₗ H).flip N).convexOn convex_univ)
    (fun _ ↦ (continuous_const.inner continuous_id).continuousOn) ξ
  have hflip : (fun N z : H ↦ ⟪z, N⟫_ℝ) = fun N ↦ ⇑((innerₗ H).flip N) := by
    ext N z; simp only [LinearMap.flip_apply, innerₗ_apply_apply]
  have hpf : (fun y ↦ (plasticSupportFun U y : EReal)) =
      fun y ↦ (Optimization.supEnvelope U (fun N ↦ ⇑((innerₗ H).flip N)) y : EReal) := by
    ext y; rw [plasticSupportFun_apply, hflip]
  rw [hpf, hsub, plasticActiveDirections_def, hflip]; dsimp only; congr 1; ext M
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨N, hNA, hMN⟩ ↦ ?_, fun hMA ↦ ⟨M, hMA, ?_⟩⟩
  · have hfun : (fun x ↦ (((innerₗ H).flip N x : ℝ) : EReal)) =
        fun y : H ↦ (⟪y, N⟫_ℝ : EReal) := by
      ext y; simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm N y]
    rw [hfun, subdifferential_inner_singleton] at hMN
    rwa [Set.mem_singleton_iff.mp hMN]
  · have hfun : (fun x ↦ (((innerₗ H).flip M x : ℝ) : EReal)) =
        fun y : H ↦ (⟪y, M⟫_ℝ : EReal) := by
      ext y; simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm M y]
    rw [hfun, subdifferential_inner_singleton]; exact Set.mem_singleton M

/-- Every $M \in \partial G(\xi)$ satisfies $\langle \xi, M \rangle = G(\xi)$
(`eq:ss_support_subgradient`). -/
theorem inner_eq_plasticSupportFun_of_mem_subdifferential [FiniteDimensional ℝ H]
    {U : Set H} (hne : U.Nonempty) (hcomp : IsCompact U) {ξ M : H}
    (hM : M ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (plasticSupportFun U y : EReal)) ξ) :
    ⟪ξ, M⟫_ℝ = plasticSupportFun U ξ := by
  rw [subdifferential_plasticSupportFun_eq_convexHull hne hcomp ξ] at hM
  obtain ⟨N₁, hN₁, hMN₁⟩ :=
    ((innerₗ H ξ).convexOn convex_univ).exists_ge_of_mem_convexHull (Set.subset_univ _) hM
  obtain ⟨N₂, hN₂, hMN₂⟩ :=
    ((innerₗ H ξ).concaveOn convex_univ).exists_le_of_mem_convexHull (Set.subset_univ _) hM
  rw [mem_plasticActiveDirections_iff] at hN₁ hN₂
  exact le_antisymm (le_trans hMN₁ hN₁.2.le) (le_trans hN₂.2.ge hMN₂)

/-- Every $M \in \partial G(\xi)$ gives reduced force $F = G(\xi) - R$ (`eq:ss_support_force`). -/
theorem reducedForce_eq_plasticSupportFun_sub [FiniteDimensional ℝ H]
    {U : Set H} (hne : U.Nonempty) (hcomp : IsCompact U) {ξ M : H} (R : ℝ)
    (hM : M ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (plasticSupportFun U y : EReal)) ξ) :
    reducedForce ξ M R = plasticSupportFun U ξ - R := by
  rw [reducedForce_apply, inner_eq_plasticSupportFun_of_mem_subdifferential hne hcomp hM]

/-- At a differentiable point of $G$, $\partial G(\xi) = \{\nabla G(\xi)\}$ and
$\nabla (G - R)(\xi) = \nabla G(\xi)$ (`eq:ss_support_force`). -/
theorem subdifferential_plasticSupportFun_eq_singleton_gradient [FiniteDimensional ℝ H]
    {U : Set H} (hne : U.Nonempty) (hcomp : IsCompact U) {ξ : H} (R : ℝ)
    (hdiff : DifferentiableAt ℝ (plasticSupportFun U) ξ) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ (plasticSupportFun U y : EReal)) ξ =
        {gradient (plasticSupportFun U) ξ} ∧
      gradient (fun y ↦ plasticSupportFun U y - R) ξ = gradient (plasticSupportFun U) ξ := by
  have hconv : ConvexOn ℝ Set.univ (plasticSupportFun U) := by
    rw [plasticSupportFun_def]
    exact Optimization.convexOn_supEnvelope convex_univ hne hcomp
      (fun N _ ↦ ((innerₗ H).flip N).convexOn convex_univ)
      (fun _ _ ↦ (continuous_const.inner continuous_id).continuousOn)
  have hepi : Convex ℝ {p : H × ℝ | (plasticSupportFun U p.1 : EReal) ≤ p.2} := by
    classical simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
      (u := plasticSupportFun U)).1 hconv
  have hpf : (fun y ↦ (plasticSupportFun U y : EReal).toReal) = plasticSupportFun U := by
    ext y; exact EReal.toReal_coe _
  have hdiff' : DifferentiableAt ℝ (fun y ↦ (plasticSupportFun U y : EReal).toReal) ξ := by
    rwa [hpf]
  have hgrad_mem : gradient (plasticSupportFun U) ξ ∈
      TauCeti.subdifferential (innerₗ H) (fun y ↦ (plasticSupportFun U y : EReal)) ξ := by
    have hmem := TauCeti.gradient_toReal_mem_subdifferential hepi
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hdiff'
    rwa [hpf] at hmem
  refine ⟨?_, ?_⟩
  · ext M; rw [Set.mem_singleton_iff]
    refine ⟨fun hM ↦ ?_, fun h ↦ h ▸ hgrad_mem⟩
    have hg := TauCeti.gradient_toReal_eq_of_mem_subdifferential hM
      (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hdiff'
    rw [hpf] at hg; exact hg.symm
  · exact ((hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt).sub_const
      R).hasGradientAt.gradient.trans (LinearIsometryEquiv.symm_apply_apply _ _)

/-- In 1D, $\mathcal{U} = \{-1, 1\}$ gives $G(\xi) = |\xi|$ (`§2.4`). -/
theorem plasticSupportFun_unitInterval_eq_abs (ξ : ℝ) :
    plasticSupportFun ({-1, 1} : Set ℝ) ξ = |ξ| := by
  rw [plasticSupportFun_eq_sSup]
  have himg : (fun N : ℝ ↦ ⟪ξ, N⟫_ℝ) '' ({-1, 1} : Set ℝ) = {-ξ, ξ} := by
    ext r; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, RCLike.inner_apply,
      conj_trivial]
    refine ⟨?_, ?_⟩
    · rintro ⟨N, rfl | rfl, rfl⟩ <;> [left; right] <;> ring
    · rintro (rfl | rfl)
      · exact ⟨-1, Or.inl rfl, by ring⟩
      · exact ⟨1, Or.inr rfl, by ring⟩
  rw [himg, csSup_pair, sup_comm]; exact abs_eq_max_neg.symm

end SupportFunction

/-! ### 2. Regular Non-Associated Rescaling and Dissipation (§2.4) -/

section NonAssociatedAndDissipation

/-- Work-normalized non-associated direction reproduces $f^{\mathrm{tar}} = \varphi - R$
(`eq:prescribed_yield`). -/
theorem reducedForce_rescaledNonAssocDirection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : ℝ} {ξ m : H} (R : ℝ) (hm : 0 < ⟪ξ, m⟫_ℝ) :
    reducedForce ξ (rescaledNonAssocDirection φ ξ m) R = φ - R := by
  rw [reducedForce_apply, rescaledNonAssocDirection_apply, real_inner_smul_right,
    div_mul_cancel₀ _ hm.ne']

/-- Positive collinearity scalar $\varphi / \langle \xi, m \rangle > 0$ on the regular region
(`eq:ss_na_regular_region`, `eq:normalized_nonassoc`). -/
theorem rescaledNonAssoc_ratio_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ c₀ φ₀ : ℝ} {ξ m : H} (hc₀ : 0 < c₀) (hφ₀ : 0 < φ₀)
    (hm : c₀ ≤ ⟪ξ, m⟫_ℝ) (hφ : φ₀ ≤ φ) :
    0 < φ / ⟪ξ, m⟫_ℝ :=
  div_pos (hφ₀.trans_le hφ) (hc₀.trans_le hm)

/-- On a regular work-positive region with $C^1$ data, $M(\xi, z)$ is $C^1$
(`eq:ss_na_regular_region`, `eq:normalized_nonassoc`). -/
theorem contDiffOn_rescaledNonAssocDirection {H Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (H × Z)} {φ : H × Z → ℝ} {m : H × Z → H} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hwork : ∀ p ∈ U, c₀ ≤ ⟪p.1, m p⟫_ℝ)
    (hφ : ContDiffOn ℝ 1 φ U) (hm : ContDiffOn ℝ 1 m U) :
    ContDiffOn ℝ 1 (fun p ↦ rescaledNonAssocDirection (φ p) p.1 (m p)) U := by
  have hpf : (fun p : H × Z ↦ rescaledNonAssocDirection (φ p) p.1 (m p)) =
      fun p ↦ (φ p / ⟪p.1, m p⟫_ℝ) • m p := by ext p; rw [rescaledNonAssocDirection_apply]
  rw [hpf]
  have hden := (ContinuousLinearMap.fst ℝ H Z).contDiff.contDiffOn.inner ℝ hm
  exact (hφ.div hden fun p hp ↦ (hc₀.trans_le (hwork p hp)).ne').smul hm

/-- Uniform norm bound on the rescaled non-associated direction (`eq:normalized_nonassoc`). -/
theorem norm_rescaledNonAssocDirection_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ c₀ Φmax Mmax : ℝ} {ξ m : H}
    (hc₀ : 0 < c₀) (hφ_nn : 0 ≤ φ) (hm : c₀ ≤ ⟪ξ, m⟫_ℝ)
    (hφ_le : φ ≤ Φmax) (hm_le : ‖m‖ ≤ Mmax) :
    ‖rescaledNonAssocDirection φ ξ m‖ ≤ (Φmax / c₀) * Mmax := by
  rw [rescaledNonAssocDirection_apply, norm_smul,
    Real.norm_of_nonneg (div_nonneg hφ_nn (hc₀.le.trans hm))]
  exact mul_le_mul (div_le_div₀ (hφ_nn.trans hφ_le) hφ_le hc₀ hm) hm_le (norm_nonneg m)
    (div_nonneg (hφ_nn.trans hφ_le) hc₀.le)

/-- Dissipated work identity $(\langle \xi, M \rangle - R^{\mathrm{e}})\,\delta\lambda =
R^{\mathrm{d}}\,\delta\lambda$ (`eq:ss_resistance_split`, `eq:ss_na_dissipation_positive`). -/
theorem dissipatedWork_eq_dissipative_resistance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ξ M : H} {R Rd Re δlam : ℝ}
    (hsplit : R = Rd + Re) (hact : reducedForce ξ M R = 0) :
    (⟪ξ, M⟫_ℝ - Re) * δlam = Rd * δlam := by
  rw [reducedForce_apply] at hact; rw [show ⟪ξ, M⟫_ℝ - Re = Rd by linarith]

/-- Nonnegativity of dissipated work along $\delta\lambda \ge 0$ when $R^{\mathrm{d}} \ge 0$
(`eq:ss_na_dissipation_positive`). -/
theorem dissipatedWork_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ξ M : H} {R Rd Re δlam : ℝ} (hsplit : R = Rd + Re) (hRd : 0 ≤ Rd)
    (hact : reducedForce ξ M R = 0) (hδ : 0 ≤ δlam) :
    0 ≤ (⟪ξ, M⟫_ℝ - Re) * δlam := by
  rw [dissipatedWork_eq_dissipative_resistance hsplit hact]; exact mul_nonneg hRd hδ

end NonAssociatedAndDissipation

/-! ### 3. Nonsmooth Gauges, Max-Gauges, Forward-Reverse Slip, and Inverse Design (§2.4) -/

section NonsmoothGauges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Euler's subgradient identity for a positively homogeneous gauge $G$:
$M \in \partial G(\xi) \iff M \in \partial G(0) \land \langle \xi, M \rangle = G(\xi)$
(`eq:ss_subgradient_definition`, `eq:ss_subgradient_euler`). -/
theorem mem_subdifferential_isGauge_iff {G : H → ℝ} (hG : Convex.IsGauge G) (ξ M : H) :
    M ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (G y : EReal)) ξ ↔
      M ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (G y : EReal)) 0 ∧ ⟪ξ, M⟫_ℝ = G ξ := by
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, sub_zero, hG.map_zero, zero_add]
  refine ⟨fun h ↦ ?_, fun ⟨h0, heq⟩ y ↦ by rw [inner_sub_left, heq]; linarith [h0 y]⟩
  have h0 := h 0; have h2 := h ((2 : ℝ) • ξ)
  have hG2 : G ((2 : ℝ) • ξ) = 2 * G ξ := hG.posHom ξ (by positivity)
  rw [hG.map_zero, zero_sub, inner_neg_left] at h0
  rw [two_smul ℝ ξ, add_sub_cancel_right, ← two_smul ℝ ξ, hG2] at h2
  have heq : ⟪ξ, M⟫_ℝ = G ξ := by linarith
  exact ⟨fun y ↦ by have hy := h y; rw [inner_sub_left] at hy; linarith, heq⟩

/-- Every subgradient $M \in \partial G(\xi)$ of a gauge satisfies $\langle \xi, M \rangle = G(\xi)$
(`eq:ss_subgradient_euler`). -/
theorem inner_eq_of_mem_subdifferential_isGauge {G : H → ℝ} (hG : Convex.IsGauge G)
    {ξ M : H} (hM : M ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (G y : EReal)) ξ) :
    ⟪ξ, M⟫_ℝ = G ξ :=
  ((mem_subdifferential_isGauge_iff hG ξ M).1 hM).2

/-- Directional force structure $F = G(\xi) - R$ for $M \in \partial G(\xi)$
(`eq:ss_nonsmooth_directional_structure`). -/
theorem reducedForce_eq_sub_of_mem_subdifferential_isGauge {G : H → ℝ} (hG : Convex.IsGauge G)
    {ξ M : H} (R : ℝ)
    (hM : M ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (G y : EReal)) ξ) :
    reducedForce ξ M R = G ξ - R := by
  rw [reducedForce_apply, inner_eq_of_mem_subdifferential_isGauge hG hM]

/-- Smooth Euler homogeneity identity: if $G$ is positively homogeneous of degree one with
gradient $g$ at $\xi$, then $\langle \xi, g \rangle = G(\xi)$ (`eq:ss_subgradient_euler`). -/
theorem inner_hasGradientAt_eq_of_isPositivelyHomogeneous [CompleteSpace H] {G : H → ℝ}
    (hG : Convex.IsPositivelyHomogeneous G) {ξ g : H} (hg : HasGradientAt G g ξ) :
    ⟪ξ, g⟫_ℝ = G ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [hG.map_zero]
  have ho := hasGradientAt_iff_isLittleO.mp hg
  have ht : Filter.Tendsto (fun t : ℝ ↦ t • ξ) (𝓝 (1 : ℝ)) (𝓝 ξ) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ t • ξ) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) • ξ)) :=
      Filter.Tendsto.smul tendsto_id tendsto_const_nhds
    rwa [one_smul] at h1
  have hbound : ∀ c : ℝ, 0 < c → |G ξ - ⟪g, ξ⟫_ℝ| ≤ c * ‖ξ‖ := fun c hc ↦ by
    have hev := (ho.comp_tendsto ht).bound hc
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set h : ℝ := min (δ / 2) (1 / 2)
    have hh0 : 0 < h := lt_min (half_pos hδ) (by norm_num)
    have hdist : dist (1 + h) 1 < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hpos : (0 : ℝ) < 1 + h := by linarith
    have hle := hball hdist
    have hG1 : G ((1 + h) • ξ) = (1 + h) * G ξ := hG ξ hpos.le
    have hsub : (1 + h) • ξ - ξ = h • ξ := by rw [add_smul, one_smul, add_sub_cancel_left]
    dsimp only [Function.comp_def] at hle
    rw [hG1, hsub, real_inner_smul_right, Real.norm_eq_abs, norm_smul,
      Real.norm_eq_abs, abs_of_pos hh0] at hle
    have hid : (1 + h) * G ξ - G ξ - h * ⟪g, ξ⟫_ℝ = h * (G ξ - ⟪g, ξ⟫_ℝ) := by ring
    rw [hid, abs_mul, abs_of_pos hh0] at hle
    exact le_of_mul_le_mul_left (hle.trans_eq (by ring)) hh0
  have hzero : |G ξ - ⟪g, ξ⟫_ℝ| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hbound (ε / ‖ξ‖) (div_pos hε (norm_pos_iff.mpr hξ))
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hξ)] at h1
    linarith
  have heq : G ξ - ⟪g, ξ⟫_ℝ = 0 := abs_nonpos_iff.mp hzero
  rw [real_inner_comm]; linarith

/-- Subdifferential of a finite pointwise maximum of convex differentiable functions equals the
convex hull of active gradients (`eq:ss_max_gauge`, `eq:ss_max_gauge_subdifferential`). -/
theorem subdifferential_finsetSupFun_eq_convexHull [FiniteDimensional ℝ H]
    {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (g : ι → H → ℝ) (grad : ι → H) (ξ : H)
    (hconv : ∀ α ∈ s, ConvexOn ℝ Set.univ (g α))
    (hgrad : ∀ α ∈ s, HasGradientAt (g α) (grad α) ξ) :
    TauCeti.subdifferential (innerₗ H)
        (fun y ↦ ((TauCeti.finsetSupFun s hne g y : ℝ) : EReal)) ξ =
      convexHull ℝ (grad '' (TauCeti.activeMaxSet s hne g ξ : Set ι)) := by
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  have hs_ne : (s : Set ι).Nonempty := hne
  have hs_comp : IsCompact (s : Set ι) := s.finite_toSet.isCompact
  have hcont : ∀ y : H, ContinuousOn (fun α : ι ↦ g α y) (s : Set ι) := fun _ ↦
    continuous_of_discreteTopology.continuousOn
  have hsub := Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull
    hs_ne hs_comp (fun α hα ↦ hconv α hα) hcont ξ
  have hsup_eq : ∀ y : H,
      TauCeti.finsetSupFun s hne g y = Optimization.supEnvelope (s : Set ι) g y := fun y ↦ by
    rw [Optimization.supEnvelope_def]
    exact le_antisymm ((TauCeti.finsetSupFun_le_iff hne g).2 fun α hα ↦
      le_csSup (hs_comp.image_of_continuousOn (hcont y)).bddAbove ⟨α, hα, rfl⟩)
      (csSup_le (hs_ne.image _)
        (by rintro _ ⟨α, hα, rfl⟩; exact TauCeti.le_finsetSupFun hne g hα y))
  have hsup : (fun y : H ↦ ((TauCeti.finsetSupFun s hne g y : ℝ) : EReal)) =
      fun y ↦ (Optimization.supEnvelope (s : Set ι) g y : EReal) := by ext y; rw [hsup_eq]
  have hact : Optimization.activeSupSet (s : Set ι) g ξ =
      (TauCeti.activeMaxSet s hne g ξ : Set ι) := by
    ext α; simp only [Optimization.mem_activeSupSet_iff, Finset.mem_coe,
      TauCeti.mem_activeMaxSet_iff, hsup_eq]
  rw [hsup, hsub, hact]; congr 1; ext M
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, Set.mem_image]
  refine ⟨fun ⟨α, hαA, hM⟩ ↦ ⟨α, hαA, ?_⟩, fun ⟨α, hαA, hM⟩ ↦ ⟨α, hαA, ?_⟩⟩
  · have hαs : α ∈ s := TauCeti.activeMaxSet_subset hne g ξ hαA
    have hdiff : DifferentiableAt ℝ (fun y ↦ ((g α y : ℝ) : EReal).toReal) ξ :=
      (hgrad α hαs).differentiableAt
    exact (hgrad α hαs).gradient.symm.trans (TauCeti.gradient_toReal_eq_of_mem_subdifferential hM
      (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hdiff)
  · have hαs : α ∈ s := TauCeti.activeMaxSet_subset hne g ξ hαA
    have hepi : Convex ℝ {p : H × ℝ | ((g α p.1 : ℝ) : EReal) ≤ p.2} := by
      classical simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ)
        (u := g α)).1 (hconv α hαs)
    refine hM ▸ TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ H) hepi
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (hasGradientAt_iff_hasFDerivAt.mp (hgrad α hαs)) fun v ↦ ?_
    simp [InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- Forward/reverse slip equivalence (`eq:ss_forward_reverse_slip`). -/
theorem forwardReverse_max_eq_abs_sub (τ R : ℝ) : max (τ - R) (-τ - R) = |τ| - R := by
  rcases le_total 0 τ with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]

/-- Forward/reverse KKT feasibility equivalence (`eq:ss_forward_reverse_slip`). -/
theorem forwardReverse_le_zero_iff (τ R : ℝ) : (τ - R ≤ 0 ∧ -τ - R ≤ 0) ↔ |τ| - R ≤ 0 := by
  rw [← forwardReverse_max_eq_abs_sub τ R, max_le_iff]

/-- Inverse-design compatibility condition (`eq:ss_inverse_design_compatibility`). -/
theorem inverseDesign_compatibility_iff {ιI : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {ιA : Type*} (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R fTar : ιA → ℝ) (a : ιA) :
    fTar a = multiReducedForce X M R a ↔ fTar a + R a = ∑ I, ⟪X I, M I a⟫_ℝ := by
  rw [multiReducedForce_apply]; constructor <;> intro h <;> linarith

end NonsmoothGauges

/-! ### 4. Self-Similar Associated Families (§2.5) -/

section SelfSimilarFamilies

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Proportionality $G_{,\xi} = k F_{,\xi}$ gives $F = k \langle \xi, F_{,\xi} \rangle - R$
(`eq:ss_selfsimilar_alignment`, `eq:ss_selfsimilar_pde`). -/
theorem reducedForce_of_gradient_alignment {ξ gradG gradF : H} {k R : ℝ}
    (halign : gradG = k • gradF) :
    reducedForce ξ gradG R = k * ⟪ξ, gradF⟫_ℝ - R := by
  rw [reducedForce_apply, halign, real_inner_smul_right]

/-- Along a ray $\xi = \varrho n$, the self-similar PDE gives
$k \varrho\,\partial_\varrho \Phi = \Phi$ (`eq:ss_selfsimilar_ray_solution`). -/
theorem selfSimilar_ray_ode_deriv {Φ : H → ℝ} {n : H} {k : ℝ} (hk : 0 < k)
    (hray : ∀ ϱ : ℝ, 0 < ϱ → HasDerivAt (fun r : ℝ ↦ Φ (r • n)) (Φ (ϱ • n) / (k * ϱ)) ϱ)
    {ϱ : ℝ} (hϱ : 0 < ϱ) :
    k * ϱ * deriv (fun r : ℝ ↦ Φ (r • n)) ϱ = Φ (ϱ • n) := by
  rw [(hray ϱ hϱ).deriv]; field_simp [hk.ne', hϱ.ne']

/-- Integrating $k \varrho \partial_\varrho \Phi = \Phi$ yields
$\Phi(\varrho n) = \varrho^{1/k} \Phi(n)$ for $\varrho > 0$ (`eq:ss_selfsimilar_ray_solution`). -/
theorem selfSimilar_ray_solution {Φ : H → ℝ} {n : H} {k : ℝ} (hk : 0 < k)
    (hray : ∀ ϱ : ℝ, 0 < ϱ → HasDerivAt (fun r : ℝ ↦ Φ (r • n)) (Φ (ϱ • n) / (k * ϱ)) ϱ)
    {ϱ : ℝ} (hϱ : 0 < ϱ) :
    Φ (ϱ • n) = ϱ ^ (1 / k) * Φ n := by
  let ψ : ℝ → ℝ := fun r ↦ r ^ (-(1 / k)) * Φ (r • n)
  have hψ_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ 0 r := fun r hr ↦ by
    have hr0 : 0 < r := hr
    have hmul := (Real.hasDerivAt_rpow_const (p := -(1 / k)) (Or.inl hr0.ne')).mul (hray r hr0)
    refine hmul.congr_deriv ?_
    rw [Real.rpow_sub hr0, Real.rpow_one]; field_simp [hk.ne', hr0.ne']; ring
  have hconst : ψ ϱ = ψ 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr ↦ (hψ_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hψ_deriv r hr).deriv) hϱ (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)
  have hmul := congrArg (fun x ↦ ϱ ^ (1 / k) * x) (hconst.trans (by simp [ψ] : ψ 1 = Φ n))
  rwa [← mul_assoc, ← Real.rpow_add hϱ, add_neg_cancel, Real.rpow_zero, one_mul] at hmul

/-- Dimensionless potential
$\widehat{\Phi}_m(\widehat{\xi}) = \Phi(\sigma_* \widehat{\xi}) / \sigma_*$
(`eq:ss_selfsimilar_general_solution`). -/
noncomputable def selfSimilarPotentialHat (Φ : H → ℝ) (σStar : ℝ) (ξHat : H) : ℝ :=
  Φ (σStar • ξHat) / σStar

theorem selfSimilarPotentialHat_def (Φ : H → ℝ) (σStar : ℝ) :
    selfSimilarPotentialHat Φ σStar = fun ξHat ↦ Φ (σStar • ξHat) / σStar := by rfl

@[simp, grind =]
theorem selfSimilarPotentialHat_apply (Φ : H → ℝ) (σStar : ℝ) (ξHat : H) :
    selfSimilarPotentialHat Φ σStar ξHat = Φ (σStar • ξHat) / σStar := by rfl

/-- $\widehat{\Phi}_m$ is positively homogeneous of degree $m = 1/k$
(`eq:ss_selfsimilar_general_solution`). -/
theorem isPositivelyHomogeneous_selfSimilarPotentialHat {Φ : H → ℝ} {k σStar : ℝ}
    (hk : 0 < k)
    (hray : ∀ (n : H) (ϱ : ℝ), 0 < ϱ →
      HasDerivAt (fun r : ℝ ↦ Φ (r • n)) (Φ (ϱ • n) / (k * ϱ)) ϱ) :
    MeasureTheory.IsPositivelyHomogeneous (1 / k) (selfSimilarPotentialHat Φ σStar) := by
  rw [MeasureTheory.isPositivelyHomogeneous_iff]
  intro a ha ξHat
  rw [selfSimilarPotentialHat_apply, selfSimilarPotentialHat_apply, smul_comm,
    selfSimilar_ray_solution hk (hray (σStar • ξHat)) ha]
  ring

/-- General self-similar yield representation
$F(\xi) = \sigma_* \widehat{\Phi}_m(\xi / \sigma_*) - R$ (`eq:ss_selfsimilar_general_solution`). -/
theorem selfSimilar_general_yield_eq {F Φ : H → ℝ} {σStar R : ℝ} (hσ : 0 < σStar)
    (hΦ : ∀ ξ, Φ ξ = F ξ + R) (ξ : H) :
    F ξ = σStar * selfSimilarPotentialHat Φ σStar ((1 / σStar) • ξ) - R := by
  rw [selfSimilarPotentialHat_apply, smul_smul, mul_one_div_cancel hσ.ne', one_smul,
    mul_div_cancel₀ _ hσ.ne', hΦ ξ]; ring

/-- Gradient of $G_m(\xi) = \frac{\sigma_*}{m} (\rho(\xi)/\sigma_*)^m$ equals
$M_m = (\rho/\sigma_*)^{m-1} \nabla\rho$ (`eq:ss_selfsimilar_gauge_potential`). -/
theorem hasGradientAt_selfSimilarGaugePotential [CompleteSpace H]
    {ρ : H → ℝ} {ξ gradρ : H} {σStar m : ℝ}
    (hσ : 0 < σStar) (hm : m ≠ 0) (hρpos : 0 < ρ ξ) (hρ : HasGradientAt ρ gradρ ξ) :
    HasGradientAt (fun y ↦ selfSimilarGaugePotential σStar m (ρ y))
      (selfSimilarTangent σStar m (ρ ξ) gradρ) ξ := by
  have hpow := ((hasDerivAt_id (ρ ξ)).div_const σStar).rpow_const
    (p := m) (Or.inl (div_pos hρpos hσ).ne')
  have houter : HasDerivAt (selfSimilarGaugePotential σStar m)
      ((ρ ξ / σStar) ^ (m - 1)) (ρ ξ) := by
    rw [selfSimilarGaugePotential_def]
    refine (hpow.const_mul (σStar / m)).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hσ.ne', hm]
  rw [selfSimilarTangent_apply]; exact houter.comp_hasGradientAt hρ

/-- Euler's identity gives $\langle \xi, M_m \rangle = \sigma_* (\rho / \sigma_*)^m$
(`eq:ss_selfsimilar_gauge_family`). -/
theorem inner_selfSimilarTangent {ξ gradρ : H} {σStar m r : ℝ}
    (hσ : 0 < σStar) (hr : 0 < r) (heul : ⟪ξ, gradρ⟫_ℝ = r) :
    ⟪ξ, selfSimilarTangent σStar m r gradρ⟫_ℝ = σStar * (r / σStar) ^ m := by
  rw [selfSimilarTangent_apply, real_inner_smul_right, heul,
    Real.rpow_sub_one (div_pos hr hσ).ne' m]
  field_simp [hσ.ne', hr.ne']

/-- Reduced yield force $F_m = \langle \xi, M_m \rangle - R = \sigma_* (\rho/\sigma_*)^m - R$
(`eq:ss_selfsimilar_gauge_family`). -/
theorem reducedForce_selfSimilarTangent {ξ gradρ : H} {σStar m r R : ℝ}
    (hσ : 0 < σStar) (hr : 0 < r) (heul : ⟪ξ, gradρ⟫_ℝ = r) :
    reducedForce ξ (selfSimilarTangent σStar m r gradρ) R = selfSimilarYield σStar m r R := by
  rw [reducedForce_apply, selfSimilarYield_apply, inner_selfSimilarTangent hσ hr heul]

/-- Associated normality $F_{m,\xi} = m M_m$ (`eq:ss_selfsimilar_gauge_family`). -/
theorem hasGradientAt_selfSimilarYield [CompleteSpace H]
    {ρ : H → ℝ} {ξ gradρ : H} {σStar m R : ℝ}
    (hσ : 0 < σStar) (hρpos : 0 < ρ ξ) (hρ : HasGradientAt ρ gradρ ξ) :
    HasGradientAt (fun y ↦ selfSimilarYield σStar m (ρ y) R)
      (m • selfSimilarTangent σStar m (ρ ξ) gradρ) ξ := by
  have hpow := ((hasDerivAt_id (ρ ξ)).div_const σStar).rpow_const
    (p := m) (Or.inl (div_pos hρpos hσ).ne')
  have houter : HasDerivAt (fun r ↦ selfSimilarYield σStar m r R)
      (m * (ρ ξ / σStar) ^ (m - 1)) (ρ ξ) := by
    simp_rw [selfSimilarYield_apply]
    refine ((hpow.const_mul σStar).sub_const R).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hσ.ne']
  rw [selfSimilarTangent_apply, smul_smul]; exact houter.comp_hasGradientAt hρ

/-- Representative family member $m = 1$ (`eq:ss_selfsimilar_representative_members`). -/
theorem selfSimilarYield_m_one {σStar ρ σ₀ Hh lam : ℝ} (hσ : 0 < σStar) :
    selfSimilarYield σStar 1 ρ (σ₀ + Hh * lam) = ρ - (σ₀ + Hh * lam) := by
  rw [selfSimilarYield_apply, Real.rpow_one, mul_div_cancel₀ _ hσ.ne']

/-- Representative family member $m = 2$ (`eq:ss_selfsimilar_representative_members`). -/
theorem selfSimilarYield_m_two {σStar ρ σ₀ Hh lam : ℝ} (hσ : 0 < σStar) :
    selfSimilarYield σStar 2 ρ (σ₀ + Hh * lam) = ρ ^ 2 / σStar - (σ₀ + Hh * lam) := by
  rw [selfSimilarYield_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hσ.ne']

/-- Representative family member $m = 4$ (`eq:ss_selfsimilar_representative_members`). -/
theorem selfSimilarYield_m_four {σStar ρ σ₀ Hh lam : ℝ} (hσ : 0 < σStar) :
    selfSimilarYield σStar 4 ρ (σ₀ + Hh * lam) = ρ ^ 4 / σStar ^ 3 - (σ₀ + Hh * lam) := by
  rw [selfSimilarYield_apply, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hσ.ne']

/-- Homothetic yield-surface scaling $\rho = \sigma_* (R/\sigma_*)^{1/m}$
(`eq:ss_selfsimilar_surface_scaling`). -/
theorem selfSimilarYield_eq_zero_iff {σStar m r R : ℝ}
    (hσ : 0 < σStar) (hm : 0 < m) (hR : 0 < R) (hr : 0 ≤ r) :
    selfSimilarYield σStar m r R = 0 ↔ r = σStar * (R / σStar) ^ (1 / m) := by
  rw [selfSimilarYield_apply, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpow : (r / σStar) ^ m = R / σStar := by rw [eq_div_iff hσ.ne', mul_comm]; exact h
    have hinv := congrArg (· ^ (1 / m)) hpow
    rwa [← Real.rpow_mul (div_nonneg hr hσ.le), mul_one_div_cancel hm.ne', Real.rpow_one,
      div_eq_iff hσ.ne', mul_comm] at hinv
  · rw [h, mul_div_cancel_left₀ _ hσ.ne', ← Real.rpow_mul (div_pos hR hσ).le,
      one_div_mul_cancel hm.ne', Real.rpow_one, mul_div_cancel₀ _ hσ.ne']

end SelfSimilarFamilies

/-! ### 5. Classical Self-Similar Gauge Families (§2.5) -/

section ClassicalGauges

private lemma inner_smul_right_frobenius {ι : Type*} [Fintype ι] (t : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪A, t • B⟫_ℝ = t * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm (t • B) A, Matrix.frobenius_inner_smul_left t B A, RCLike.conj_to_real,
    real_inner_comm B A]

private lemma isLittleO_quad_bound {F : Type*} [NormedAddCommGroup F] (q : F → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hq : ∀ A : F, ‖q A‖ ≤ C * ‖A‖ ^ 2) (ξ : F) :
    (fun x' : F ↦ q (x' - ξ)) =o[𝓝 ξ] fun x' ↦ x' - ξ := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds ξ
    (div_pos hc (add_pos_of_nonneg_of_pos hC zero_lt_one))] with x' hx'
  have hdist : ‖x' - ξ‖ < c / (C + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
  calc ‖q (x' - ξ)‖ ≤ C * ‖x' - ξ‖ ^ 2 := hq (x' - ξ)
    _ = C * ‖x' - ξ‖ * ‖x' - ξ‖ := by ring
    _ ≤ (C + 1) * (c / (C + 1)) * ‖x' - ξ‖ := by gcongr; linarith
    _ = c * ‖x' - ξ‖ := by rw [mul_div_cancel₀ _ (by linarith)]

/-- Hill quadratic anisotropic gauge $\rho_{\mathrm{H}}(\xi) = \sqrt{\xi : \mathbb{H} : \xi}$
(`eq:ss_selfsimilar_hill_family`). -/
noncomputable def hillQuadraticGauge {ι : Type*} [Fintype ι] (Hmat : FourthOrderTensor ι)
    (ξ : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt ⟪ξ, applyMatrix Hmat ξ⟫_ℝ

theorem hillQuadraticGauge_def {ι : Type*} [Fintype ι] (Hmat : FourthOrderTensor ι) :
    hillQuadraticGauge Hmat = fun ξ ↦ Real.sqrt ⟪ξ, applyMatrix Hmat ξ⟫_ℝ := by rfl

@[simp, grind =]
theorem hillQuadraticGauge_apply {ι : Type*} [Fintype ι] (Hmat : FourthOrderTensor ι)
    (ξ : Matrix ι ι ℝ) :
    hillQuadraticGauge Hmat ξ = Real.sqrt ⟪ξ, applyMatrix Hmat ξ⟫_ℝ := by rfl

/-- $\rho_{\mathrm{H}}$ is a positively homogeneous convex gauge when $\mathbb{H}$ has major
symmetry and is positive semidefinite (`eq:ss_selfsimilar_hill_family`). -/
theorem isGauge_hillQuadraticGauge {ι : Type*} [Fintype ι] {Hmat : FourthOrderTensor ι}
    (hH : HasMajorSymm Hmat) (hpos : ∀ A : Matrix ι ι ℝ, 0 ≤ ⟪A, applyMatrix Hmat A⟫_ℝ) :
    Convex.IsGauge (hillQuadraticGauge Hmat) := by
  rw [Convex.isGauge_iff]
  have hhom : Convex.IsPositivelyHomogeneous (hillQuadraticGauge Hmat) := by
    rw [Convex.isPositivelyHomogeneous_iff]; intro ξ t ht
    rw [hillQuadraticGauge_apply, hillQuadraticGauge_apply, applyMatrix_smul_right,
      inner_smul_right_frobenius, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  have hsubadd : ∀ x y : Matrix ι ι ℝ,
      hillQuadraticGauge Hmat (x + y) ≤ hillQuadraticGauge Hmat x + hillQuadraticGauge Hmat y := by
    intro x y
    have hexp : ∀ a b : Matrix ι ι ℝ, ⟪a + b, applyMatrix Hmat (a + b)⟫_ℝ =
        ⟪a, applyMatrix Hmat a⟫_ℝ + 2 * ⟪a, applyMatrix Hmat b⟫_ℝ +
          ⟪b, applyMatrix Hmat b⟫_ℝ := fun a b ↦ by
      rw [applyMatrix_add_right, inner_add_left, inner_add_right, inner_add_right,
        frobenius_inner_applyMatrix_of_hasMajorSymm hH b a,
        real_inner_comm (applyMatrix Hmat b) a]
      ring
    have hsq : ⟪x, applyMatrix Hmat y⟫_ℝ ^ 2 ≤
        ⟪x, applyMatrix Hmat x⟫_ℝ * ⟪y, applyMatrix Hmat y⟫_ℝ := by
      have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪y, applyMatrix Hmat y⟫_ℝ +
          2 * t * ⟪x, applyMatrix Hmat y⟫_ℝ + ⟪x, applyMatrix Hmat x⟫_ℝ := fun t ↦ by
        have h := hpos (x + t • y)
        rw [hexp, applyMatrix_smul_right, inner_smul_right_frobenius,
          inner_smul_right_frobenius, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real] at h
        linarith
      by_cases hy0 : ⟪y, applyMatrix Hmat y⟫_ℝ = 0
      · by_contra hgt; push Not at hgt; rw [hy0, mul_zero] at hgt
        have hne : ⟪x, applyMatrix Hmat y⟫_ℝ ≠ 0 := fun hz ↦ by rw [hz] at hgt; norm_num at hgt
        have hbad := hdisc ((-⟪x, applyMatrix Hmat x⟫_ℝ - 1) / (2 * ⟪x, applyMatrix Hmat y⟫_ℝ))
        rw [hy0, mul_zero, zero_add] at hbad
        have hc : 2 * ((-⟪x, applyMatrix Hmat x⟫_ℝ - 1) / (2 * ⟪x, applyMatrix Hmat y⟫_ℝ)) *
            ⟪x, applyMatrix Hmat y⟫_ℝ = -⟪x, applyMatrix Hmat x⟫_ℝ - 1 := by field_simp [hne]
        rw [hc] at hbad; linarith
      · have hypos : 0 < ⟪y, applyMatrix Hmat y⟫_ℝ := lt_of_le_of_ne (hpos y) (Ne.symm hy0)
        have hbad := hdisc (-⟪x, applyMatrix Hmat y⟫_ℝ / ⟪y, applyMatrix Hmat y⟫_ℝ)
        have hs : (-⟪x, applyMatrix Hmat y⟫_ℝ / ⟪y, applyMatrix Hmat y⟫_ℝ) ^ 2 *
            ⟪y, applyMatrix Hmat y⟫_ℝ + 2 *
            (-⟪x, applyMatrix Hmat y⟫_ℝ / ⟪y, applyMatrix Hmat y⟫_ℝ) *
            ⟪x, applyMatrix Hmat y⟫_ℝ + ⟪x, applyMatrix Hmat x⟫_ℝ =
            (⟪x, applyMatrix Hmat x⟫_ℝ * ⟪y, applyMatrix Hmat y⟫_ℝ -
              ⟪x, applyMatrix Hmat y⟫_ℝ ^ 2) / ⟪y, applyMatrix Hmat y⟫_ℝ := by
          field_simp [hypos.ne']; ring
        rw [hs, div_nonneg_iff] at hbad
        rcases hbad with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    have hcs : ⟪x, applyMatrix Hmat y⟫_ℝ ≤
        Real.sqrt ⟪x, applyMatrix Hmat x⟫_ℝ * Real.sqrt ⟪y, applyMatrix Hmat y⟫_ℝ := by
      rw [← Real.sqrt_mul (hpos x)]; exact (le_abs_self _).trans
        ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq))
    have hsqx := Real.sq_sqrt (hpos x); have hsqy := Real.sq_sqrt (hpos y)
    rw [hillQuadraticGauge_apply]
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    rw [hexp, hillQuadraticGauge_apply, hillQuadraticGauge_apply]; nlinarith
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩, fun x ↦ Real.sqrt_nonneg _, hhom⟩
  simp only [smul_eq_mul]
  exact (hsubadd _ _).trans_eq (by rw [hhom x ha, hhom y hb])

/-- Gradient of the Hill quadratic gauge where $\rho_{\mathrm{H}}(\xi) > 0$
(`eq:ss_selfsimilar_hill_family`). -/
theorem hasGradientAt_hillQuadraticGauge {ι : Type*} [Fintype ι]
    {Hmat : FourthOrderTensor ι} (hH : HasMajorSymm Hmat) {ξ : Matrix ι ι ℝ}
    (hξ : 0 < hillQuadraticGauge Hmat ξ) :
    HasGradientAt (hillQuadraticGauge Hmat)
      ((hillQuadraticGauge Hmat ξ)⁻¹ • applyMatrix Hmat ξ) ξ := by
  have hinner : HasGradientAt (fun y : Matrix ι ι ℝ ↦ ⟪y, applyMatrix Hmat y⟫_ℝ)
      ((2 : ℝ) • applyMatrix Hmat ξ) ξ := by
    rw [hasGradientAt_iff_isLittleO]
    have hrem : (fun x' : Matrix ι ι ℝ ↦ ⟪x', applyMatrix Hmat x'⟫_ℝ -
        ⟪ξ, applyMatrix Hmat ξ⟫_ℝ - ⟪(2 : ℝ) • applyMatrix Hmat ξ, x' - ξ⟫_ℝ) =
        fun x' ↦ ⟪x' - ξ, applyMatrix Hmat (x' - ξ)⟫_ℝ := by
      ext x'; rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
      have h1 : x' = (x' - ξ) + ξ := (sub_add_cancel x' ξ).symm
      calc ⟪x', applyMatrix Hmat x'⟫_ℝ - ⟪ξ, applyMatrix Hmat ξ⟫_ℝ -
            2 * ⟪applyMatrix Hmat ξ, x' - ξ⟫_ℝ
          = ⟪(x' - ξ) + ξ, applyMatrix Hmat ((x' - ξ) + ξ)⟫_ℝ - ⟪ξ, applyMatrix Hmat ξ⟫_ℝ -
            2 * ⟪applyMatrix Hmat ξ, x' - ξ⟫_ℝ := by rw [← h1]
        _ = ⟪x' - ξ, applyMatrix Hmat (x' - ξ)⟫_ℝ := by
            rw [applyMatrix_add_right, inner_add_left, inner_add_right, inner_add_right,
              frobenius_inner_applyMatrix_of_hasMajorSymm hH ξ (x' - ξ),
              real_inner_comm (x' - ξ) (applyMatrix Hmat ξ)]
            ring
    rw [hrem]
    set C : ℝ := ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, |Hmat i j k l|
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine isLittleO_quad_bound (fun A ↦ ⟪A, applyMatrix Hmat A⟫_ℝ) C hC0 (fun A ↦ ?_) ξ
    rw [Real.norm_eq_abs, frobenius_real_inner_eq_sum_mul]; simp only [applyMatrix_apply]
    simp only [C, Finset.sum_mul, sq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    have h1 : |A i j| ≤ ‖A‖ := by
      simpa [Real.norm_eq_abs] using norm_apply_le_frobenius_norm A i j
    have hkl : |∑ k : ι, ∑ l : ι, Hmat i j k l * A k l| ≤
        ∑ k : ι, ∑ l : ι, |Hmat i j k l| * ‖A‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [abs_mul]
      have h2 : |A k l| ≤ ‖A‖ := by
        simpa [Real.norm_eq_abs] using norm_apply_le_frobenius_norm A k l
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    calc |A i j| * |∑ k : ι, ∑ l : ι, Hmat i j k l * A k l|
        ≤ ‖A‖ * (∑ k : ι, ∑ l : ι, |Hmat i j k l| * ‖A‖) :=
          mul_le_mul h1 hkl (abs_nonneg _) (norm_nonneg A)
      _ = ∑ k : ι, ∑ l : ι, |Hmat i j k l| * (‖A‖ * ‖A‖) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hne : ⟪ξ, applyMatrix Hmat ξ⟫_ℝ ≠ 0 := by
    intro hz; rw [hillQuadraticGauge_apply, hz, Real.sqrt_zero] at hξ; exact hξ.false
  have hcomp := (Real.hasDerivAt_sqrt hne).comp_hasGradientAt
    (g := fun y : Matrix ι ι ℝ ↦ ⟪y, applyMatrix Hmat y⟫_ℝ) hinner
  have heq : Real.sqrt ∘ (fun y : Matrix ι ι ℝ ↦ ⟪y, applyMatrix Hmat y⟫_ℝ) =
      hillQuadraticGauge Hmat := by ext y; simp [hillQuadraticGauge_apply]
  rw [heq, hasGradientAt_iff_isLittleO] at hcomp
  rw [hasGradientAt_iff_isLittleO]
  refine hcomp.congr_left fun x' ↦ ?_
  congr 1
  have hsq : 0 < Real.sqrt ⟪ξ, applyMatrix Hmat ξ⟫_ℝ := by rwa [← hillQuadraticGauge_apply]
  simp only [inner_smul_left, Matrix.frobenius_inner_smul_left,
    conj_trivial, hillQuadraticGauge_apply]
  field_simp [hsq.ne']

/-- Self-similar Hill yield $F_m^{\mathrm{H}} = \sigma_*^{1-m} (\xi:\mathbb{H}:\xi)^{m/2} - R$
(`eq:ss_selfsimilar_hill_family`). -/
theorem selfSimilarYield_hillQuadraticGauge {ι : Type*} [Fintype ι]
    (Hmat : FourthOrderTensor ι) {σStar m R : ℝ} (hσ : 0 < σStar)
    {ξ : Matrix ι ι ℝ} (hpos : 0 ≤ ⟪ξ, applyMatrix Hmat ξ⟫_ℝ) :
    selfSimilarYield σStar m (hillQuadraticGauge Hmat ξ) R =
      σStar ^ (1 - m) * ⟪ξ, applyMatrix Hmat ξ⟫_ℝ ^ (m / 2) - R := by
  rw [selfSimilarYield_apply, hillQuadraticGauge_apply, Real.sqrt_eq_rpow,
    Real.div_rpow (Real.rpow_nonneg hpos _) hσ.le, ← Real.rpow_mul hpos,
    show (1 / 2 : ℝ) * m = m / 2 by ring, Real.rpow_sub hσ, Real.rpow_one]
  field_simp [hσ.ne']

/-- Self-similar Hill tangent
$M_m^{\mathrm{H}} = \sigma_*^{1-m}(\xi:\mathbb{H}:\xi)^{m/2-1}\mathbb{H}:\xi$
(`eq:ss_selfsimilar_hill_family`). -/
theorem selfSimilarTangent_hillQuadraticGauge {ι : Type*} [Fintype ι]
    (Hmat : FourthOrderTensor ι) {σStar m : ℝ} (hσ : 0 < σStar)
    {ξ : Matrix ι ι ℝ} (hpos : 0 < ⟪ξ, applyMatrix Hmat ξ⟫_ℝ) :
    selfSimilarTangent σStar m (hillQuadraticGauge Hmat ξ)
        ((hillQuadraticGauge Hmat ξ)⁻¹ • applyMatrix Hmat ξ) =
      (σStar ^ (1 - m) * ⟪ξ, applyMatrix Hmat ξ⟫_ℝ ^ (m / 2 - 1)) • applyMatrix Hmat ξ := by
  rw [selfSimilarTangent_apply, smul_smul, hillQuadraticGauge_apply]
  congr 1
  have hq : 0 < Real.sqrt ⟪ξ, applyMatrix Hmat ξ⟫_ℝ := Real.sqrt_pos.mpr hpos
  rw [Real.div_rpow hq.le hσ.le, Real.rpow_sub hσ, Real.rpow_one, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le, div_mul_eq_mul_div, ← Real.rpow_add hpos,
    show (1 / 2 : ℝ) * (m - 1) + -(1 / 2 : ℝ) = m / 2 - 1 by ring, div_eq_mul_inv,
    mul_comm (⟪ξ, applyMatrix Hmat ξ⟫_ℝ ^ (m / 2 - 1)),
    show (σStar ^ m / σStar)⁻¹ = σStar ^ (1 - m) by rw [Real.rpow_sub hσ, Real.rpow_one, inv_div],
    mul_comm (σStar ^ (1 - m))]

/-- Pressure-sensitive gauge
$\rho_{\mathrm{p}}(\xi) = q(\mathrm{dev}\,\xi) + \alpha (\mathrm{tr}\,\xi/3)$
(`eq:ss_selfsimilar_pressure_family`). -/
noncomputable def druckerPragerGauge (α : ℝ) (ξ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  vonMisesStress (deviatoric ξ) + α * (ξ.trace / 3)

theorem druckerPragerGauge_def (α : ℝ) :
    druckerPragerGauge α = fun ξ ↦ vonMisesStress (deviatoric ξ) + α * (ξ.trace / 3) := by rfl

@[simp, grind =]
theorem druckerPragerGauge_apply (α : ℝ) (ξ : Matrix (Fin 3) (Fin 3) ℝ) :
    druckerPragerGauge α ξ = vonMisesStress (deviatoric ξ) + α * (ξ.trace / 3) := by rfl

/-- Gradient of $\rho_{\mathrm{p}} = q + \alpha p$ (`eq:ss_selfsimilar_pressure_family`). -/
theorem hasGradientAt_druckerPragerGauge (α : ℝ) {ξ : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : 0 < vonMisesStress (deviatoric ξ)) :
    HasGradientAt (druckerPragerGauge α)
      ((3 / (2 * vonMisesStress (deviatoric ξ))) • deviatoric ξ +
        (α / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ := by
  have hvm : HasGradientAt (fun y : Matrix (Fin 3) (Fin 3) ℝ ↦ vonMisesStress (deviatoric y))
      ((3 / (2 * vonMisesStress (deviatoric ξ))) • deviatoric ξ) ξ := by
    have hq_sq : (3 / 2 : ℝ) * ⟪deviatoric ξ, deviatoric ξ⟫_ℝ ≠ 0 := fun hz ↦ by
      rw [vonMisesStress_apply, hz, Real.sqrt_zero] at hq; exact hq.false
    have hquad : HasGradientAt (fun y : Matrix (Fin 3) (Fin 3) ℝ ↦
        (3 / 2 : ℝ) * ⟪deviatoric y, deviatoric y⟫_ℝ) ((3 : ℝ) • deviatoric ξ) ξ := by
      rw [hasGradientAt_iff_isLittleO]
      have hrem : (fun x' : Matrix (Fin 3) (Fin 3) ℝ ↦
          (3 / 2 : ℝ) * ⟪deviatoric x', deviatoric x'⟫_ℝ -
          (3 / 2 : ℝ) * ⟪deviatoric ξ, deviatoric ξ⟫_ℝ -
          ⟪(3 : ℝ) • deviatoric ξ, x' - ξ⟫_ℝ) =
          fun x' ↦ (3 / 2 : ℝ) * ‖deviatoric (x' - ξ)‖ ^ 2 := by
        ext x'
        have hsub : x' = (x' - ξ) + ξ := (sub_add_cancel x' ξ).symm
        calc (3 / 2 : ℝ) * ⟪deviatoric x', deviatoric x'⟫_ℝ -
              (3 / 2 : ℝ) * ⟪deviatoric ξ, deviatoric ξ⟫_ℝ - ⟪(3 : ℝ) • deviatoric ξ, x' - ξ⟫_ℝ
            = (3 / 2 : ℝ) * ⟪deviatoric (x' - ξ) + deviatoric ξ,
                deviatoric (x' - ξ) + deviatoric ξ⟫_ℝ -
              (3 / 2 : ℝ) * ⟪deviatoric ξ, deviatoric ξ⟫_ℝ - 3 * ⟪deviatoric ξ, x' - ξ⟫_ℝ := by
                conv_lhs => rw [hsub, deviatoric_add]; rw [add_sub_cancel_right]
                rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
          _ = (3 / 2 : ℝ) * ‖deviatoric (x' - ξ)‖ ^ 2 := by
              rw [inner_add_left, inner_add_right, inner_add_right,
                real_inner_comm (deviatoric (x' - ξ)) (deviatoric ξ),
                ← frobenius_inner_deviatoric_right (x' - ξ) ξ,
                real_inner_comm (deviatoric ξ) (x' - ξ),
                real_inner_self_eq_norm_sq]
              ring
      rw [hrem]
      refine isLittleO_quad_bound (fun A ↦ (3 / 2 : ℝ) * ‖deviatoric A‖ ^ 2) (3 / 2)
        (by norm_num) (fun A ↦ ?_) ξ
      have hsq := frobenius_norm_sq_eq_trace_add_deviatoric A
      have htr : 0 ≤ (Fintype.card (Fin 3) : ℝ)⁻¹ * A.trace ^ 2 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr; nlinarith [sq_nonneg ‖deviatoric A‖, sq_nonneg ‖A‖, norm_nonneg (deviatoric A),
        norm_nonneg A]
    have hcomp := (Real.hasDerivAt_sqrt hq_sq).comp_hasGradientAt
      (g := fun y : Matrix (Fin 3) (Fin 3) ℝ ↦ (3 / 2 : ℝ) * ⟪deviatoric y, deviatoric y⟫_ℝ)
      hquad
    have heq : Real.sqrt ∘ (fun y : Matrix (Fin 3) (Fin 3) ℝ ↦
        (3 / 2 : ℝ) * ⟪deviatoric y, deviatoric y⟫_ℝ) =
        fun y ↦ vonMisesStress (deviatoric y) := by ext y; simp [vonMisesStress_apply]
    rw [heq, hasGradientAt_iff_isLittleO] at hcomp
    rw [hasGradientAt_iff_isLittleO]
    refine hcomp.congr_left fun x' ↦ ?_
    congr 1
    simp only [inner_smul_left, Matrix.frobenius_inner_smul_left,
      conj_trivial, ← vonMisesStress_apply]
    ring
  have htr : HasGradientAt (fun y : Matrix (Fin 3) (Fin 3) ℝ ↦ α * (y.trace / 3))
      ((α / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ := by
    rw [hasGradientAt_iff_isLittleO]
    have hzero : (fun x' : Matrix (Fin 3) (Fin 3) ℝ ↦ α * (x'.trace / 3) - α * (ξ.trace / 3) -
        ⟪(α / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ), x' - ξ⟫_ℝ) = 0 := by
      ext x'; rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
        frobenius_real_inner_eq_sum_mul]
      have h1 : ∑ i : Fin 3, ∑ j : Fin 3,
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (x' - ξ) i j = (x' - ξ).trace := by
        simp [Matrix.one_apply, Matrix.trace]
      rw [h1, Matrix.trace_sub]; simp only [Pi.zero_apply]; ring
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  rw [hasGradientAt_iff_isLittleO] at hvm htr ⊢
  have hdiff : (fun x' : Matrix (Fin 3) (Fin 3) ℝ ↦
      druckerPragerGauge α x' - druckerPragerGauge α ξ -
      ⟪(3 / (2 * vonMisesStress (deviatoric ξ))) • deviatoric ξ +
        (α / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ), x' - ξ⟫_ℝ) =
      (fun x' ↦ vonMisesStress (deviatoric x') - vonMisesStress (deviatoric ξ) -
        ⟪(3 / (2 * vonMisesStress (deviatoric ξ))) • deviatoric ξ, x' - ξ⟫_ℝ) +
      (fun x' ↦ α * (x'.trace / 3) - α * (ξ.trace / 3) -
        ⟪(α / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ), x' - ξ⟫_ℝ) := by
    ext x'; simp only [Pi.add_apply, druckerPragerGauge_apply, inner_add_left]; ring
  rw [hdiff]; exact hvm.add htr

/-- Self-similar pressure-sensitive yield function
$F_m^{\mathrm{p}} = \sigma_*^{1-m}(q + \alpha p)^m - R$ (`eq:ss_selfsimilar_pressure_family`). -/
theorem selfSimilarYield_druckerPragerGauge (α σStar m R : ℝ) (hσ : 0 < σStar)
    {ξ : Matrix (Fin 3) (Fin 3) ℝ} (hp : 0 ≤ druckerPragerGauge α ξ) :
    selfSimilarYield σStar m (druckerPragerGauge α ξ) R =
      σStar ^ (1 - m) * (druckerPragerGauge α ξ) ^ m - R := by
  rw [selfSimilarYield_apply, Real.div_rpow hp hσ.le, Real.rpow_sub hσ, Real.rpow_one]
  field_simp [hσ.ne']

/-- Self-similar pressure-sensitive flow direction formula
(`eq:ss_selfsimilar_pressure_family`). -/
theorem selfSimilarTangent_druckerPragerGauge (α σStar m : ℝ)
    (ξ : Matrix (Fin 3) (Fin 3) ℝ) :
    selfSimilarTangent σStar m (druckerPragerGauge α ξ)
        ((3 / (2 * vonMisesStress (deviatoric ξ))) • deviatoric ξ +
          (α / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      ((druckerPragerGauge α ξ / σStar) ^ (m - 1)) •
        ((3 / (2 * vonMisesStress (deviatoric ξ))) • deviatoric ξ +
          (α / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [selfSimilarTangent_apply]

/-- Polyhedral stress gauge
$\rho_{\mathrm{poly}}(\xi) = \max_{\alpha \in s} |\langle L_\alpha, \xi \rangle|$
(`eq:ss_selfsimilar_polyhedral_family`). -/
noncomputable def polyhedralGauge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (L : ι → H) (ξ : H) : ℝ :=
  TauCeti.finsetSupFun s hne (fun α y ↦ |⟪L α, y⟫_ℝ|) ξ

theorem polyhedralGauge_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (L : ι → H) :
    polyhedralGauge s hne L = TauCeti.finsetSupFun s hne (fun α y ↦ |⟪L α, y⟫_ℝ|) := by rfl

@[simp, grind =]
theorem polyhedralGauge_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (L : ι → H) (ξ : H) :
    polyhedralGauge s hne L ξ = TauCeti.finsetSupFun s hne (fun α y ↦ |⟪L α, y⟫_ℝ|) ξ := by rfl

/-- Every polyhedral gauge $\rho_{\mathrm{poly}}$ is a positively homogeneous convex gauge
(`eq:ss_selfsimilar_polyhedral_family`). -/
theorem isGauge_polyhedralGauge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (L : ι → H) :
    Convex.IsGauge (polyhedralGauge s hne L) := by
  rw [Convex.isGauge_iff]
  have hconv_item : ∀ α : ι, ConvexOn ℝ Set.univ (fun y : H ↦ |⟪L α, y⟫_ℝ|) := fun α ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hnn : ∀ ξ, 0 ≤ polyhedralGauge s hne L ξ := fun ξ ↦ by
    have ⟨α, hα⟩ := hne
    exact (abs_nonneg _).trans (TauCeti.le_finsetSupFun hne (fun α y ↦ |⟪L α, y⟫_ℝ|) hα ξ)
  have hhom : Convex.IsPositivelyHomogeneous (polyhedralGauge s hne L) := by
    rw [Convex.isPositivelyHomogeneous_iff]; intro ξ t ht
    rw [polyhedralGauge_apply, polyhedralGauge_apply]
    refine le_antisymm ((TauCeti.finsetSupFun_le_iff hne _).2 fun α hα ↦ ?_) ?_
    · rw [real_inner_smul_right, abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left
        (TauCeti.le_finsetSupFun hne (fun α y ↦ |⟪L α, y⟫_ℝ|) hα ξ) ht
    · obtain ⟨α, hα, heq⟩ := TauCeti.exists_mem_finsetSupFun_eq hne (fun α y ↦ |⟪L α, y⟫_ℝ|) ξ
      have h1 := TauCeti.le_finsetSupFun hne (fun α y ↦ |⟪L α, y⟫_ℝ|) hα (t • ξ)
      rw [real_inner_smul_right, abs_mul, abs_of_nonneg ht, heq] at h1
      exact h1
  exact ⟨TauCeti.convexOn_finsetSupFun hne (fun α _ ↦ hconv_item α), hnn, hhom⟩

/-- Subdifferential inclusion for the degree-$m$ self-similar polyhedral gauge ($m \ge 1$):
$(\rho_{\mathrm{poly}}(\xi)/\sigma_*)^{m-1} \partial\rho_{\mathrm{poly}}(\xi) \subseteq
\partial G_m^{\mathrm{poly}}(\xi)$ (`eq:ss_selfsimilar_polyhedral_family`). -/
theorem smul_subdifferential_polyhedralGauge_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (L : ι → H)
    {σStar m : ℝ} (hσ : 0 < σStar) (hm : 1 ≤ m) (ξ : H) :
    ((polyhedralGauge s hne L ξ / σStar) ^ (m - 1)) •
        TauCeti.subdifferential (innerₗ H) (fun y ↦ (polyhedralGauge s hne L y : EReal)) ξ ⊆
      TauCeti.subdifferential (innerₗ H)
        (fun y ↦ (selfSimilarGaugePotential σStar m (polyhedralGauge s hne L y) : EReal)) ξ := by
  intro M hM; rcases Set.mem_smul_set.mp hM with ⟨g, hg, rfl⟩
  rw [TauCeti.mem_subdifferential_coe_iff] at hg ⊢; intro y
  simp only [innerₗ_apply_apply, selfSimilarGaugePotential_apply] at hg ⊢
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hG := isGauge_polyhedralGauge s hne L
  have hρx_nn : 0 ≤ polyhedralGauge s hne L ξ := hG.nonneg ξ
  have hρy_nn : 0 ≤ polyhedralGauge s hne L y := hG.nonneg y
  have hconv_pow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ (σStar / m) * (r / σStar) ^ m) := by
    refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hbase := (convexOn_rpow hm).2 (div_nonneg hu hσ.le) (div_nonneg hv hσ.le) ha hb hab
    simp only [smul_eq_mul] at hbase
    rw [show (a * u + b * v) / σStar = a * (u / σStar) + b * (v / σStar) by ring]
    have hmul := mul_le_mul_of_nonneg_left hbase (div_pos hσ hm_pos).le; linarith
  have hderiv : HasDerivAt (fun r : ℝ ↦ (σStar / m) * (r / σStar) ^ m)
      ((polyhedralGauge s hne L ξ / σStar) ^ (m - 1)) (polyhedralGauge s hne L ξ) := by
    have hpow := ((hasDerivAt_id (polyhedralGauge s hne L ξ)).div_const σStar).rpow_const
      (p := m) (Or.inr hm)
    refine (hpow.const_mul (σStar / m)).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hσ.ne', hm_pos.ne']
  have htan : (σStar / m) * (polyhedralGauge s hne L ξ / σStar) ^ m +
      (polyhedralGauge s hne L ξ / σStar) ^ (m - 1) *
        (polyhedralGauge s hne L y - polyhedralGauge s hne L ξ) ≤
      (σStar / m) * (polyhedralGauge s hne L y / σStar) ^ m := by
    rcases lt_trichotomy (polyhedralGauge s hne L y) (polyhedralGauge s hne L ξ) with
      hlt | heq | hgt
    · have hslope := hconv_pow.slope_le_of_hasDerivAt hρy_nn hρx_nn hlt hderiv
      rw [slope_def_field] at hslope
      have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp hslope; linarith
    · rw [heq]; ring_nf; exact le_rfl
    · have hslope := hconv_pow.le_slope_of_hasDerivAt hρx_nn hρy_nn hgt hderiv
      rw [slope_def_field] at hslope
      have hmul := (le_div_iff₀ (sub_pos.mpr hgt)).mp hslope; linarith
  have hsubg : ⟪y - ξ, g⟫_ℝ ≤ polyhedralGauge s hne L y - polyhedralGauge s hne L ξ := by
    linarith [hg y]
  have hscale : 0 ≤ (polyhedralGauge s hne L ξ / σStar) ^ (m - 1) :=
    Real.rpow_nonneg (div_nonneg hρx_nn hσ.le) _
  rw [real_inner_smul_right]; nlinarith

end ClassicalGauges

end Papers.arxiv_2608_25991
