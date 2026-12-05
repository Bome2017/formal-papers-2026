module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2609_14947.Defs
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Group.Generator
public import TauCeti.Analysis.Semigroups.Group.InverseSemigroups

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Neg
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Target Stiffness Operator, Skew-Adjoint Generator, and Unitary Group

Formalizes Appendix `lem:skew` of the heavy-chain paper on the real Hilbert spaces
`ChainV c₀ hc₀`, `L2Chain`, and `ChainStateSpace c₀ hc₀`:

1. **Gelfand triple and Riesz inverse**: density of `chainVToL2 : ChainV →L[ℝ] L2Chain`, the
   form inverse `chainFormInvV : L2Chain →L[ℝ] ChainV` and
   `chainFormInvL2 : L2Chain →L[ℝ] L2Chain`.
2. **Stiffness operator**: `chainStiffnessL : L2Chain →ₗ.[ℝ] L2Chain` and its pullback
   `chainStiffnessV : ChainV →ₗ.[ℝ] L2Chain`, variational identity `⟪u, χ⟫_V = ⟪L (j u), j χ⟫`,
   strict positivity (`HasLowerBound`), surjectivity, and `IsSelfAdjoint (chainStiffnessL c₀ hc₀)`
   via `LinearPMap.isSelfAdjoint_of_surjective_sub_smul`.
3. **Smooth PDE characterization (`eq:formIBP`, `eq:tip`, `eq:goalbc`)**: integration by parts on
   `(0, 1]` showing that `φ ∈ C^2((0, 1])` with `√x φ', -(x φ')' ∈ L^2(0, 1)` automatically
   satisfies `lim_{x→0^+} x φ'(x) = 0`, and that `j u ∈ D(L)` iff `φ'(1) = -c₀ φ(1)` with
   `L φ = -(x φ')'`.
4. **Skew-adjoint generator and unitary group (`eq:genA`, `eq:phispring`)**: `targetWaveGen` is
   densely defined, skew-adjoint (`𝒜† = -𝒜`), and both `±𝒜` are m-dissipative (by Lax–Milgram),
   generating the unitary `StronglyContinuousGroup` `targetConservativeGroup` conserving energy
   `‖√x u_x‖² + ‖u_t‖² + c₀ u(1)²`, with unique classical and mild Cauchy-problem solutions.

## Source correspondence

- Appendix `\label{sec:skewproof}` (`\label{lem:skew}`, `\label{eq:genA}`, `\label{eq:formIBP}`),
  and `\eqref{eq:tip}`, `\eqref{eq:goalbc}`, `\eqref{eq:phispring}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction LinearPMap Interval

namespace Papers.arxiv_2609_14947

/-! ### Dense Gelfand embedding and Riesz inverse -/

section GelfandInverse

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

private def clampRealFun (f : ℝ → ℝ) (hf : Continuous f) : ℝ →ᵇ ℝ :=
  { toFun := fun x ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x)
    continuous_toFun := hf.comp (continuous_subtype_val.comp continuous_projIcc)
    map_bounded' := by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
        (hf.abs.continuousOn : ContinuousOn (fun t : ℝ ↦ |f t|) (Set.Icc 0 1))
      refine ⟨2 * max M 0, fun x y ↦ ?_⟩
      have hx : |f (Set.projIcc (0 : ℝ) 1 zero_le_one x)| ≤ max M 0 :=
        le_trans (hM ⟨_, (Set.projIcc (0 : ℝ) 1 zero_le_one x).2, rfl⟩) (le_max_left _ _)
      have hy : |f (Set.projIcc (0 : ℝ) 1 zero_le_one y)| ≤ max M 0 :=
        le_trans (hM ⟨_, (Set.projIcc (0 : ℝ) 1 zero_le_one y).2, rfl⟩) (le_max_left _ _)
      rw [Real.dist_eq]
      linarith [abs_sub (f (Set.projIcc (0 : ℝ) 1 zero_le_one x))
        (f (Set.projIcc (0 : ℝ) 1 zero_le_one y))] }

private theorem clampRealFun_apply (f : ℝ → ℝ) (hf : Continuous f) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampRealFun f hf x = f x := by
  change f (Set.projIcc (0 : ℝ) 1 zero_le_one x) = f x
  rw [Set.projIcc_of_mem zero_le_one hx]

/-- Density of `chainVToL2 (toChainV φ)` for smooth functions `φ : ChainPreV c₀ hc₀` in
`L2Chain`. -/
theorem denseRange_chainVToL2_toChainV :
    DenseRange (fun φ : ChainPreV c₀ hc₀ ↦ chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ φ)) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g, hg⟩ := (BoundedContinuousFunction.toLp_denseRange (E := ℝ) (𝕜 := ℝ) (μ := μ01)
    (p := 2) (by norm_num)).exists_dist_lt f (half_pos hε)
  rw [dist_comm] at hg
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g g.continuous.continuousOn
    (ε / 3) hε3
  have hPsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ P.eval x) := by
    simpa [Polynomial.aeval_def] using P.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (⊤ : ℕ∞)
  let φ : ChainPreV c₀ hc₀ := ChainPreV.ofSmooth c₀ hc₀ (fun x ↦ P.eval x) hPsmooth
  let pBcf : ℝ →ᵇ ℝ := clampRealFun (fun x ↦ P.eval x) P.continuous
  have htoLp : chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ φ) =
      BoundedContinuousFunction.toLp 2 μ01 ℝ pBcf := by
    apply Lp.ext
    filter_upwards [chainVToL2_toChainV c₀ hc₀ φ,
      BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ01) (𝕜 := ℝ) pBcf,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxIoo
    rw [hx1, hx2, clampRealFun_apply _ _ (Set.Ioo_subset_Icc_self hxIoo)]
    exact ChainPreV.eval_ofSmooth _ hPsmooth (Set.Ioo_subset_Icc_self hxIoo)
  have hdist1 : dist (BoundedContinuousFunction.toLp 2 μ01 ℝ pBcf)
      (BoundedContinuousFunction.toLp 2 μ01 ℝ g) ≤ ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    refine norm_toLp_le_sup_Ioo hε3.le fun x hx ↦ ?_
    rw [sub_apply, clampRealFun_apply _ _ (Set.Ioo_subset_Icc_self hx)]
    exact (hP x (Set.Ioo_subset_Icc_self hx)).le
  refine ⟨φ, ?_⟩
  rw [dist_comm, htoLp]
  calc dist (BoundedContinuousFunction.toLp 2 μ01 ℝ pBcf) f
      ≤ dist (BoundedContinuousFunction.toLp 2 μ01 ℝ pBcf)
          (BoundedContinuousFunction.toLp 2 μ01 ℝ g) +
        dist (BoundedContinuousFunction.toLp 2 μ01 ℝ g) f := dist_triangle _ _ _
    _ < ε / 3 + ε / 2 := add_lt_add_of_le_of_lt hdist1 hg
    _ < ε := by linarith

/-- The continuous embedding `chainVToL2 : ChainV c₀ hc₀ →L[ℝ] L2Chain` has dense range. -/
theorem denseRange_chainVToL2 : DenseRange (chainVToL2 c₀ hc₀) := by
  refine (denseRange_chainVToL2_toChainV c₀ hc₀).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨toChainV c₀ hc₀ φ, rfl⟩

/-- Riesz/Gelfand inverse `(I + ·)` of the energy form `V → L^2 → V* → V` sending `f ∈ L²(0, 1)`
to the unique `u ∈ V` solving `⟪u, χ⟫_V = ⟪f, j χ⟫_{L²}` for all `χ ∈ V`. -/
def chainFormInvV : L2Chain →L[ℝ] ChainV c₀ hc₀ :=
  (InnerProductSpace.toDual ℝ
    (ChainV c₀ hc₀)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (chainVToL2 c₀ hc₀).gelfandDual

/-- Composition `L⁻¹ = j ∘ chainFormInvV : L2Chain →L[ℝ] L2Chain`. -/
def chainFormInvL2 : L2Chain →L[ℝ] L2Chain :=
  (chainVToL2 c₀ hc₀).comp (chainFormInvV c₀ hc₀)

theorem chainFormInvL2_def :
    chainFormInvL2 c₀ hc₀ = (chainVToL2 c₀ hc₀).comp (chainFormInvV c₀ hc₀) := by
  unfold chainFormInvL2
  rfl

@[simp]
theorem chainFormInvL2_apply (f : L2Chain) :
    chainFormInvL2 c₀ hc₀ f = chainVToL2 c₀ hc₀ (chainFormInvV c₀ hc₀ f) := by
  unfold chainFormInvL2
  rfl

/-- Fundamental variational identity of the Riesz/Gelfand inverse:
`⟪chainFormInvV f, χ⟫_V = ⟪f, j χ⟫_{L²}`. -/
@[simp]
theorem inner_chainFormInvV (f : L2Chain) (χ : ChainV c₀ hc₀) :
    ⟪chainFormInvV c₀ hc₀ f, χ⟫_ℝ = ⟪f, chainVToL2 c₀ hc₀ χ⟫_ℝ := by
  unfold chainFormInvV
  change ⟪(InnerProductSpace.toDual ℝ (ChainV c₀ hc₀)).symm
    ((chainVToL2 c₀ hc₀).gelfandDual f), χ⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.gelfandDual_apply]

/-- Injectivity of `chainFormInvV`. -/
theorem chainFormInvV_injective : Function.Injective (chainFormInvV c₀ hc₀) := by
  have h1 : Function.Injective ((chainVToL2 c₀ hc₀).gelfandDual) :=
    ContinuousLinearMap.gelfandDual_injective _ (denseRange_chainVToL2 c₀ hc₀)
  unfold chainFormInvV
  exact (InnerProductSpace.toDual ℝ (ChainV c₀ hc₀)).symm.injective.comp h1

/-- Injectivity of `chainFormInvL2`. -/
theorem chainFormInvL2_injective : Function.Injective (chainFormInvL2 c₀ hc₀) := by
  rw [chainFormInvL2_def]
  exact (chainVToL2_injective c₀ hc₀).comp (chainFormInvV_injective c₀ hc₀)

/-- `chainFormInvV` has dense range in `ChainV c₀ hc₀`. -/
theorem denseRange_chainFormInvV : DenseRange (chainFormInvV c₀ hc₀) := by
  rw [DenseRange, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro χ hχ
  have hj0 : chainVToL2 c₀ hc₀ χ = 0 := by
    refine ext_inner_right ℝ fun f ↦ ?_
    rw [inner_zero_left, real_inner_comm, ← inner_chainFormInvV c₀ hc₀ f χ, real_inner_comm]
    exact (Submodule.mem_orthogonal' _ χ).mp hχ _ ⟨f, rfl⟩
  exact chainVToL2_injective c₀ hc₀ (hj0.trans (map_zero _).symm)

/-- Symmetry of `chainFormInvL2` on `L2Chain`. -/
theorem inner_chainFormInvL2_symm (f g : L2Chain) :
    ⟪chainFormInvL2 c₀ hc₀ f, g⟫_ℝ = ⟪f, chainFormInvL2 c₀ hc₀ g⟫_ℝ := by
  calc ⟪chainFormInvL2 c₀ hc₀ f, g⟫_ℝ
      = ⟪g, chainVToL2 c₀ hc₀ (chainFormInvV c₀ hc₀ f)⟫_ℝ := by
          rw [chainFormInvL2_apply, real_inner_comm]
    _ = ⟪chainFormInvV c₀ hc₀ g, chainFormInvV c₀ hc₀ f⟫_ℝ :=
        (inner_chainFormInvV c₀ hc₀ g _).symm
    _ = ⟪chainFormInvV c₀ hc₀ f, chainFormInvV c₀ hc₀ g⟫_ℝ := real_inner_comm _ _
    _ = ⟪f, chainFormInvL2 c₀ hc₀ g⟫_ℝ := by
          rw [chainFormInvL2_apply, inner_chainFormInvV]

end GelfandInverse

/-! ### Stiffness operator `chainStiffnessL` and `chainStiffnessV` -/

section StiffnessOperator

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

/-- Unbounded stiffness operator `L` on `L^2(0, 1)` associated with the closed energy form
`a(φ, χ) = ∫₀¹ x φ' χ' dx + c₀ φ(1) χ(1)`, defined as the inverse of `chainFormInvL2`. -/
def chainStiffnessL : L2Chain →ₗ.[ℝ] L2Chain where
  domain := LinearMap.range (chainFormInvL2 c₀ hc₀).toLinearMap
  toFun := (LinearEquiv.ofInjective (chainFormInvL2 c₀ hc₀).toLinearMap
    (chainFormInvL2_injective c₀ hc₀)).symm.toLinearMap

theorem mem_chainStiffnessL_domain_iff {y : L2Chain} :
    y ∈ (chainStiffnessL c₀ hc₀).domain ↔
      y ∈ LinearMap.range (chainFormInvL2 c₀ hc₀).toLinearMap := by
  unfold chainStiffnessL
  rfl

theorem chainStiffnessL_chainFormInvL2 (f : L2Chain)
    (hmem : chainFormInvL2 c₀ hc₀ f ∈ (chainStiffnessL c₀ hc₀).domain) :
    chainStiffnessL c₀ hc₀ ⟨chainFormInvL2 c₀ hc₀ f, hmem⟩ = f := by
  unfold chainStiffnessL
  let T := (chainFormInvL2 c₀ hc₀).toLinearMap
  have heq : (⟨chainFormInvL2 c₀ hc₀ f, hmem⟩ : LinearMap.range T) =
      LinearEquiv.ofInjective T (chainFormInvL2_injective c₀ hc₀) f := rfl
  change (LinearEquiv.ofInjective T (chainFormInvL2_injective c₀ hc₀)).symm
    ⟨chainFormInvL2 c₀ hc₀ f, hmem⟩ = f
  rw [heq, LinearEquiv.symm_apply_apply]

theorem chainFormInvL2_chainStiffnessL (x : (chainStiffnessL c₀ hc₀).domain) :
    chainFormInvL2 c₀ hc₀ (chainStiffnessL c₀ hc₀ x) = (x : L2Chain) := by
  unfold chainStiffnessL at x ⊢
  let T := (chainFormInvL2 c₀ hc₀).toLinearMap
  exact LinearEquiv.ofInjective_symm_apply T (h := chainFormInvL2_injective c₀ hc₀) x

/-- `chainStiffnessL` is surjective onto `L2Chain` (resolvent shift `μ = 0`). -/
theorem surjective_chainStiffnessL : Function.Surjective (chainStiffnessL c₀ hc₀) := by
  intro f
  have hmem : chainFormInvL2 c₀ hc₀ f ∈ (chainStiffnessL c₀ hc₀).domain :=
    (mem_chainStiffnessL_domain_iff c₀ hc₀).mpr (LinearMap.mem_range_self _ f)
  exact ⟨⟨chainFormInvL2 c₀ hc₀ f, hmem⟩, chainStiffnessL_chainFormInvL2 c₀ hc₀ f hmem⟩

/-- Every vector in `D(chainStiffnessL)` lies in the range of `chainVToL2`. -/
theorem mem_chainStiffnessL_domain_subset_range {y : L2Chain}
    (hy : y ∈ (chainStiffnessL c₀ hc₀).domain) :
    y ∈ LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap := by
  rw [mem_chainStiffnessL_domain_iff] at hy
  rcases hy with ⟨f, rfl⟩
  exact ⟨chainFormInvV c₀ hc₀ f, (chainFormInvL2_apply c₀ hc₀ f).symm⟩

/-- Variational characterization: for `u ∈ V` with `j u ∈ D(L)`,
`⟪u, χ⟫_V = ⟪L (j u), j χ⟫_{L²}` for all `χ ∈ V`. -/
theorem inner_chainV_eq_inner_chainStiffnessL {u : ChainV c₀ hc₀}
    (hu : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain) (χ : ChainV c₀ hc₀) :
    ⟪u, χ⟫_ℝ =
      ⟪chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩, chainVToL2 c₀ hc₀ χ⟫_ℝ := by
  have heq : chainVToL2 c₀ hc₀ u =
      chainVToL2 c₀ hc₀
        (chainFormInvV c₀ hc₀ (chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩)) := by
    rw [← chainFormInvL2_apply, chainFormInvL2_chainStiffnessL]
  have hu_eq : u = chainFormInvV c₀ hc₀ (chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩) :=
    chainVToL2_injective c₀ hc₀ heq
  conv_lhs => rw [hu_eq]
  rw [inner_chainFormInvV]

/-- Equivalence between `j u ∈ D(L)` with `L (j u) = f` and the weak form
`∀ χ : ChainV, ⟪u, χ⟫_V = ⟪f, j χ⟫_{L²}`. -/
theorem chainVToL2_mem_chainStiffnessL_iff (u : ChainV c₀ hc₀) (f : L2Chain) :
    (∃ hu : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain,
      chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩ = f) ↔
    ∀ χ : ChainV c₀ hc₀, ⟪u, χ⟫_ℝ = ⟪f, chainVToL2 c₀ hc₀ χ⟫_ℝ := by
  constructor
  · rintro ⟨hu, rfl⟩ χ
    exact inner_chainV_eq_inner_chainStiffnessL c₀ hc₀ hu χ
  · intro hweak
    have hu_eq : u = chainFormInvV c₀ hc₀ f := by
      refine ext_inner_right ℝ fun χ ↦ ?_
      rw [hweak χ, inner_chainFormInvV]
    have hmem : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain := by
      rw [mem_chainStiffnessL_domain_iff]
      refine ⟨f, ?_⟩
      change chainFormInvL2 c₀ hc₀ f = chainVToL2 c₀ hc₀ u
      rw [chainFormInvL2_apply, ← hu_eq]
    refine ⟨hmem, ?_⟩
    have hinv : chainFormInvL2 c₀ hc₀ (chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hmem⟩) =
        chainFormInvL2 c₀ hc₀ f := by
      rw [chainFormInvL2_chainStiffnessL, chainFormInvL2_apply, ← hu_eq]
    exact chainFormInvL2_injective c₀ hc₀ hinv

/-- Formal symmetry of `chainStiffnessL`. -/
theorem isFormalAdjoint_chainStiffnessL :
    (chainStiffnessL c₀ hc₀).IsFormalAdjoint (chainStiffnessL c₀ hc₀) := by
  intro x y
  let f := chainStiffnessL c₀ hc₀ x
  let g := chainStiffnessL c₀ hc₀ y
  have hx : (x : L2Chain) = chainFormInvL2 c₀ hc₀ f := (chainFormInvL2_chainStiffnessL _ _ x).symm
  have hy : (y : L2Chain) = chainFormInvL2 c₀ hc₀ g := (chainFormInvL2_chainStiffnessL _ _ y).symm
  calc ⟪chainStiffnessL c₀ hc₀ x, (y : L2Chain)⟫_ℝ
      = ⟪f, chainFormInvL2 c₀ hc₀ g⟫_ℝ := by rw [hy]
    _ = ⟪chainFormInvL2 c₀ hc₀ f, g⟫_ℝ := (inner_chainFormInvL2_symm c₀ hc₀ f g).symm
    _ = ⟪(x : L2Chain), chainStiffnessL c₀ hc₀ y⟫_ℝ := by rw [← hx]

/-- Strict positivity / lower bound of `chainStiffnessL` from the Poincaré bound
\eqref{eq:poincare}. -/
theorem hasLowerBound_chainStiffnessL :
    (chainStiffnessL c₀ hc₀).HasLowerBound (1 / (2 * max 1 (1 / c₀))) := by
  rw [LinearPMap.hasLowerBound_real_iff]
  intro x
  let u : ChainV c₀ hc₀ := chainFormInvV c₀ hc₀ (chainStiffnessL c₀ hc₀ x)
  have hx : (x : L2Chain) = chainVToL2 c₀ hc₀ u := by
    simpa [u, chainFormInvL2_apply] using (chainFormInvL2_chainStiffnessL c₀ hc₀ x).symm
  have hinner : ⟪(x : L2Chain), chainStiffnessL c₀ hc₀ x⟫_ℝ = ‖u‖ ^ 2 := by
    rw [hx, real_inner_comm, ← inner_chainFormInvV c₀ hc₀ _ u, real_inner_self_eq_norm_sq]
  set M : ℝ := max 1 (1 / c₀)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMc : 1 / c₀ ≤ M := le_max_right _ _
  have htr : (chainVTrace c₀ hc₀ u) ^ 2 ≤ M * (c₀ * (chainVTrace c₀ hc₀ u) ^ 2) := by
    calc (chainVTrace c₀ hc₀ u) ^ 2
        = (1 / c₀) * (c₀ * (chainVTrace c₀ hc₀ u) ^ 2) := by field_simp [hc₀.ne']
      _ ≤ M * (c₀ * (chainVTrace c₀ hc₀ u) ^ 2) := by gcongr
  have hgrad := le_mul_of_one_le_left (sq_nonneg ‖chainVGrad c₀ hc₀ u‖) hM1
  have hL2_le : ‖(x : L2Chain)‖ ^ 2 ≤ 2 * M * ‖u‖ ^ 2 := by
    rw [hx, norm_sq_chainV c₀ hc₀ u]
    calc ‖chainVToL2 c₀ hc₀ u‖ ^ 2
        ≤ 2 * (chainVTrace c₀ hc₀ u) ^ 2 + 2 * ‖chainVGrad c₀ hc₀ u‖ ^ 2 :=
          poincare_bound c₀ hc₀ u
      _ ≤ 2 * (M * (c₀ * (chainVTrace c₀ hc₀ u) ^ 2)) +
          2 * (M * ‖chainVGrad c₀ hc₀ u‖ ^ 2) := by gcongr
      _ = 2 * M * (‖chainVGrad c₀ hc₀ u‖ ^ 2 + c₀ * (chainVTrace c₀ hc₀ u) ^ 2) := by ring
  rw [hinner, one_div, inv_mul_le_iff₀ (mul_pos two_pos (lt_of_lt_of_le zero_lt_one hM1))]
  linarith

/-- Nonnegativity of `chainStiffnessL`. -/
theorem isNonnegative_chainStiffnessL : (chainStiffnessL c₀ hc₀).IsNonnegative :=
  (hasLowerBound_chainStiffnessL c₀ hc₀).isNonnegative (by positivity)

/-- Self-adjointness of `chainStiffnessL` via the `μ = 0` shift surjectivity criterion. -/
theorem isSelfAdjoint_chainStiffnessL : IsSelfAdjoint (chainStiffnessL c₀ hc₀) := by
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul (isFormalAdjoint_chainStiffnessL c₀ hc₀)
    (μ := 0) fun y ↦ ?_
  obtain ⟨x, hx⟩ := surjective_chainStiffnessL c₀ hc₀ y
  exact ⟨x, by simpa using hx⟩

/-- Density of `(chainStiffnessL c₀ hc₀).domain` in `L2Chain`. -/
theorem dense_chainStiffnessL_domain :
    Dense ((chainStiffnessL c₀ hc₀).domain : Set L2Chain) :=
  (isSelfAdjoint_chainStiffnessL c₀ hc₀).dense_domain

/-- Pullback of `chainStiffnessL` to `ChainV c₀ hc₀` along `chainVToL2`. -/
def chainStiffnessV : ChainV c₀ hc₀ →ₗ.[ℝ] L2Chain where
  domain := (chainStiffnessL c₀ hc₀).domain.comap (chainVToL2 c₀ hc₀).toLinearMap
  toFun := (chainStiffnessL c₀ hc₀).toFun.comp
    (((chainVToL2 c₀ hc₀).toLinearMap.domRestrict _).codRestrict _ fun x ↦ x.2)

theorem mem_chainStiffnessV_domain_iff {u : ChainV c₀ hc₀} :
    u ∈ (chainStiffnessV c₀ hc₀).domain ↔
      chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain := by
  unfold chainStiffnessV
  rfl

theorem chainStiffnessV_apply (u : (chainStiffnessV c₀ hc₀).domain) :
    chainStiffnessV c₀ hc₀ u =
      chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ (u : ChainV c₀ hc₀),
        (mem_chainStiffnessV_domain_iff c₀ hc₀).mp u.2⟩ := by
  unfold chainStiffnessV
  rfl

/-- `(chainStiffnessV c₀ hc₀).domain` coincides with `LinearMap.range (chainFormInvV c₀ hc₀)`. -/
theorem chainStiffnessV_domain_eq_range :
    (chainStiffnessV c₀ hc₀).domain = LinearMap.range (chainFormInvV c₀ hc₀).toLinearMap := by
  ext u
  rw [mem_chainStiffnessV_domain_iff, mem_chainStiffnessL_domain_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, chainVToL2_injective c₀ hc₀ ?_⟩
    simpa [chainFormInvL2_apply] using hf
  · rintro ⟨f, rfl⟩
    exact ⟨f, by change chainFormInvL2 c₀ hc₀ f = _; rw [chainFormInvL2_apply]; rfl⟩

/-- Density of `(chainStiffnessV c₀ hc₀).domain` in `ChainV c₀ hc₀`. -/
theorem dense_chainStiffnessV_domain :
    Dense ((chainStiffnessV c₀ hc₀).domain : Set (ChainV c₀ hc₀)) := by
  rw [chainStiffnessV_domain_eq_range, LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  exact denseRange_chainFormInvV c₀ hc₀

end StiffnessOperator

/-! ### Smooth PDE characterization and integration by parts (`eq:formIBP`) -/

section SmoothPDE

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

private theorem abs_integral_L2Chain_Ioo_sub_le (h : L2Chain) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    |∫ s in Set.Ioo a b, h s| ≤ √(b - a) * ‖h‖ := by
  have hμ : μ01 (Set.Ioo a b) ≠ ∞ :=
    ne_top_of_le_ne_top (by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top) (measure_mono (Set.Ioo_subset_Ioo ha0 hb1))
  let indLp : L2Chain := indicatorConstLp (2 : ℝ≥0∞) (measurableSet_Ioo (α := ℝ)) hμ (1 : ℝ)
  have hcoe : (indLp : ℝ → ℝ) =ᵐ[μ01] (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Ioo) (hμs := hμ) (c := (1 : ℝ))
  have hinter : Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo a b :=
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha0 hb1)
  have hinner_eq (k : L2Chain) : ⟪indLp, k⟫_ℝ = ∫ s in Set.Ioo a b, k s := by
    rw [MeasureTheory.L2.inner_def]
    have h_ae : (fun s ↦ ⟪indLp s, k s⟫_ℝ) =ᵐ[μ01] (Set.Ioo a b).indicator (k : ℝ → ℝ) := by
      filter_upwards [hcoe] with s hs
      rw [hs, real_inner_eq_re_inner, RCLike.re_to_real]
      by_cases hm : s ∈ Set.Ioo a b <;> simp [hm]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, hinter]
  have hnorm_ind : ‖indLp‖ = √(b - a) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (sub_nonneg.mpr hab), ← real_inner_self_eq_norm_sq, hinner_eq]
    have h_ae : (indLp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo ha0 hb1) le_rfl) hcoe,
        ae_restrict_mem measurableSet_Ioo] with s hs hsm
      simp [hs, hsm]
    rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp h_ae),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  simpa [hinner_eq h, hnorm_ind] using abs_real_inner_le_norm indLp h

private theorem tendsto_intervalIntegral_Ioo_nhdsGT {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, f x) (𝓝[>] 0) (𝓝 (∫ x in Set.Ioo (0 : ℝ) 1, f x)) := by
  have hint_eq : (fun ε : ℝ ↦ ∫ x in ε..1, f x) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε ↦ ∫ x, (Set.Ioi ε).indicator f x ∂μ01 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hinter : Set.Ioi ε ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo ε 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hε.1.trans h1, h3⟩⟩
    rw [intervalIntegral.integral_of_le hε.2.le, integral_Ioc_eq_integral_Ioo,
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hinter]
  refine Tendsto.congr' hint_eq.symm
    (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
      (Filter.Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Ioi ε <;> simp [hx])
      hf.integrable.norm ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε
  simp [Set.mem_Ioi.mpr hε.2]

private theorem derivWithin_Ioc_eq_deriv {φ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    derivWithin φ (Set.Ioc (0 : ℝ) 1) x = deriv φ x :=
  derivWithin_of_mem_nhds
    (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hx⟩)

private theorem derivWithin_mul_derivWithin_Ioc_eq {φ : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    derivWithin (fun t ↦ t * derivWithin φ (Set.Ioc (0 : ℝ) 1) t) (Set.Ioc (0 : ℝ) 1) x =
      deriv (fun t ↦ t * deriv φ t) x := by
  have hev : (fun t ↦ t * derivWithin φ (Set.Ioc (0 : ℝ) 1) t) =ᶠ[𝓝 x]
      fun t ↦ t * deriv φ t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [derivWithin_Ioc_eq_deriv ht]
  rw [derivWithin_of_mem_nhds (mem_nhds_iff.mpr
    ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hx⟩)]
  exact hev.deriv_eq

private theorem dense_chainVToL2_vanishing_one {k : L2Chain}
    (hk : ∀ χ : ChainPreV c₀ hc₀, χ.eval 1 = 0 →
      ⟪k, chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ χ)⟫_ℝ = 0) :
    k = 0 := by
  refine (denseRange_chainVToL2_toChainV c₀ hc₀).eq_zero_of_inner_left ℝ fun φ ↦ ?_
  let y : L2Chain := chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ φ)
  obtain ⟨F, hF, hEq⟩ := φ.exists_smooth
  let χn : ℕ → ChainPreV c₀ hc₀ := fun n ↦
    ChainPreV.ofSmooth c₀ hc₀ (fun t ↦ (1 - t ^ (n + 1)) * F t)
      ((contDiff_const.sub (contDiff_id.pow (n + 1))).mul hF)
  have hint_ky : Integrable (fun t ↦ ⟪k t, y t⟫_ℝ) μ01 := L2.integrable_inner k y
  have h0 : ∀ n : ℕ, ∫ t, (1 - t ^ (n + 1)) * ⟪k t, y t⟫_ℝ ∂μ01 = 0 := fun n ↦ by
    have hχ1 : (χn n).eval 1 = 0 := by
      rw [ChainPreV.eval_ofSmooth _ _ (Set.right_mem_Icc.mpr zero_le_one)]; simp
    have h_ae : (fun t ↦ (1 - t ^ (n + 1)) * ⟪k t, y t⟫_ℝ) =ᵐ[μ01]
        fun t ↦ ⟪k t, chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ (χn n)) t⟫_ℝ := by
      filter_upwards [chainVToL2_toChainV c₀ hc₀ (χn n), chainVToL2_toChainV c₀ hc₀ φ,
        ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht01
      have hχ_t : (χn n).eval t = (1 - t ^ (n + 1)) * φ.eval t := by
        rw [ChainPreV.eval_ofSmooth _ _ (Set.Ioo_subset_Icc_self ht01),
          hEq t (Set.Ioo_subset_Icc_self ht01)]
      simp only [RCLike.inner_apply, conj_trivial, ht1, hχ_t, show y t = φ.eval t from ht2]
      ring
    rw [integral_congr_ae h_ae, ← MeasureTheory.L2.inner_def]
    exact hk (χn n) hχ1
  have hlim : Tendsto (fun n : ℕ ↦ ∫ t, (1 - t ^ (n + 1)) * ⟪k t, y t⟫_ℝ ∂μ01) atTop
      (𝓝 (∫ t, ⟪k t, y t⟫_ℝ ∂μ01)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t ↦ ‖⟪k t, y t⟫_ℝ‖)
      (fun n ↦ (continuous_const.sub (continuous_id.pow (n + 1))).aestronglyMeasurable.mul
        hint_ky.aestronglyMeasurable)
      hint_ky.norm (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht01
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ ht01.1.le ht01.2.le)), ← Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (pow_nonneg ht01.1.le _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht01
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one ht01.1.le ht01.2).comp
        (tendsto_add_atTop_nat 1)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).mul_const ⟪k t, y t⟫_ℝ
  rw [MeasureTheory.L2.inner_def]
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ (h0 n).symm))

private theorem chainVGrad_eq_fst (u : ChainV c₀ hc₀) :
    chainVGrad c₀ hc₀ u = (chainVEquiv c₀ hc₀ u).fst := by
  let L2 : ChainV c₀ hc₀ →L[ℝ] L2Chain :=
    WithLp.fstL 2 ℝ L2Chain ℝ ∘L (chainVEquiv c₀ hc₀).toContinuousLinearEquiv
  have heq : chainVGrad c₀ hc₀ = L2 := by
    refine ContinuousLinearMap.ext_on ((denseRange_toChainV c₀ hc₀).mono Submodule.subset_span) ?_
    rintro _ ⟨φ, rfl⟩
    simp only [L2, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.fstL_apply,
      chainVGrad_toChainV, chainVEquiv_toChainV, WithLp.toLp_fst]
  exact congrArg (fun T : ChainV c₀ hc₀ →L[ℝ] L2Chain ↦ T u) heq

private theorem chainVTrace_eq_snd (u : ChainV c₀ hc₀) :
    chainVTrace c₀ hc₀ u = (1 / √c₀) * (chainVEquiv c₀ hc₀ u).snd := by
  let L2 : ChainV c₀ hc₀ →L[ℝ] ℝ :=
    (1 / √c₀) • (WithLp.sndL 2 ℝ L2Chain ℝ ∘L (chainVEquiv c₀ hc₀).toContinuousLinearEquiv)
  have heq : chainVTrace c₀ hc₀ = L2 := by
    refine ContinuousLinearMap.ext_on ((denseRange_toChainV c₀ hc₀).mono Submodule.subset_span) ?_
    rintro _ ⟨φ, rfl⟩
    simp only [L2, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.sndL_apply, chainVTrace_toChainV,
      chainVEquiv_toChainV, WithLp.toLp_snd, smul_eq_mul]
    field_simp [hc₀.ne']
  exact congrArg (fun T : ChainV c₀ hc₀ →L[ℝ] ℝ ↦ T u) heq

/-- If `φ ∈ C²((0, 1])` has `g = √x φ' ∈ L²(0, 1)` and `u ∈ V` has `chainVGrad u = g` and
`chainVTrace u = φ(1)`, then `chainVToL2 u = φ` almost everywhere on `(0, 1)`. -/
theorem chainVToL2_smooth_ae_eq {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1))
    {u : ChainV c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    (htrace : chainVTrace c₀ hc₀ u = φ 1) :
    (chainVToL2 c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] φ := by
  have hcont_d : ContinuousOn (derivWithin φ (Set.Ioc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) 1) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 1) (by norm_num)
  have hdiff_on : DifferentiableOn ℝ φ (Set.Ioc (0 : ℝ) 1) := hφ.differentiableOn (by norm_num)
  filter_upwards [chainVToL2_ae_eq c₀ hc₀ u, ae_restrict_mem measurableSet_Ioo] with x hx hx01
  have h_ae : (fun s ↦ chainVGrad c₀ hc₀ u s / √s) =ᵐ[volume.restrict (Set.Ioo x 1)]
      derivWithin φ (Set.Ioc (0 : ℝ) 1) := by
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hx01.1.le) le_rfl)
      hgrad, ae_restrict_mem measurableSet_Ioo] with s hs hsm
    have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hx01.1 hsm.1, hsm.2⟩
    rw [hs, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs01.1).ne', derivWithin_Ioc_eq_deriv hs01]
  have hpoin : poincareIntegralVal (chainVGrad c₀ hc₀ u) x = φ 1 - φ x := by
    have hIcc : Set.Icc x 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun y hy ↦ ⟨lt_of_lt_of_le hx01.1 hy.1, hy.2⟩
    change ∫ s in Set.Ioc x 1, chainVGrad c₀ hc₀ u s / √s = φ 1 - φ x
    rw [integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp h_ae),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx01.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx01.2.le (hφ.continuousOn.mono hIcc)
        (fun y hy ↦ (hdiff_on y (Set.Ioo_subset_Ioc_self
          ⟨lt_trans hx01.1 hy.1, hy.2⟩)).hasDerivWithinAt.hasDerivAt
          (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo,
            ⟨lt_trans hx01.1 hy.1, hy.2⟩⟩))
        ((hcont_d.mono hIcc).intervalIntegrable_of_Icc hx01.2.le)]
  rw [hx, htrace, hpoin]; ring

/-- Existence of the energy-space representative `u : ChainV` for a `C²((0, 1])` function `φ`
whose weighted derivative `g = √x φ'` lies in `L²(0, 1)`. -/
theorem exists_chainV_of_smooth {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1))
    {g : L2Chain} (hg : (g : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x) :
    ∃ u : ChainV c₀ hc₀,
      chainVGrad c₀ hc₀ u = g ∧ chainVTrace c₀ hc₀ u = φ 1 ∧
        (chainVToL2 c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] φ := by
  let u : ChainV c₀ hc₀ := (chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (g, √c₀ * φ 1))
  have hgrad : chainVGrad c₀ hc₀ u = g := by rw [chainVGrad_eq_fst]; simp [u]
  have htrace : chainVTrace c₀ hc₀ u = φ 1 := by
    rw [chainVTrace_eq_snd]
    simp only [u, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_snd]
    field_simp [hc₀.ne']
  exact ⟨u, hgrad, htrace, chainVToL2_smooth_ae_eq c₀ hc₀ hφ (by simpa [hgrad] using hg) htrace⟩

/-- Quantitative Cauchy estimate on `(0, 1]` for `x φ'(x)` when `-(x φ'(x))' ∈ L²(0, 1)`. -/
theorem abs_mul_deriv_sub_le {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1))
    {h : L2Chain} (hh : (h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv φ t) x)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    |x * deriv φ x - y * deriv φ y| ≤ √|x - y| * ‖h‖ := by
  let q : ℝ → ℝ := fun t ↦ t * derivWithin φ (Set.Ioc (0 : ℝ) 1) t
  have hq1 : ContDiffOn ℝ 1 q (Set.Ioc (0 : ℝ) 1) :=
    contDiffOn_id.mul (hφ.derivWithin (uniqueDiffOn_Ioc 0 1) (by norm_num))
  have hq'_cont : ContinuousOn (derivWithin q (Set.Ioc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) 1) :=
    hq1.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 1) (by norm_num)
  have key : ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 → a ≤ b →
      |q b - q a| ≤ √(b - a) * ‖h‖ := fun {a b} ha hb hab ↦ by
    have hIcc : Set.Icc a b ⊆ Set.Ioc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨lt_of_lt_of_le ha.1 ht.1, ht.2.trans hb.2.le⟩
    have hftc : ∫ t in a..b, derivWithin q (Set.Ioc (0 : ℝ) 1) t = q b - q a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hq1.continuousOn.mono hIcc)
        (fun t ht ↦ ((hq1.differentiableOn (by norm_num)) t
          (hIcc (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt.hasDerivAt
          (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo,
            ⟨lt_trans ha.1 ht.1, ht.2.trans hb.2⟩⟩))
        ((hq'_cont.mono hIcc).intervalIntegrable_of_Icc hab)
    have hae : (fun t ↦ derivWithin q (Set.Ioc (0 : ℝ) 1) t) =ᵐ[volume.restrict (Set.Ioo a b)]
        fun t ↦ -h t := by
      filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo ha.1.le hb.2.le) le_rfl)
        hh, ae_restrict_mem measurableSet_Ioo] with t ht htm
      rw [derivWithin_mul_derivWithin_Ioc_eq ⟨lt_trans ha.1 htm.1, htm.2.trans hb.2⟩, ht, neg_neg]
    have hq_int : q b - q a = -∫ t in Set.Ioo a b, h t := by
      rw [← hftc, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hae),
        integral_neg]
    rw [hq_int, abs_neg]
    exact abs_integral_L2Chain_Ioo_sub_le h ha.1.le hab hb.2.le
  rw [← derivWithin_Ioc_eq_deriv hx, ← derivWithin_Ioc_eq_deriv hy]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (x * _), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact key hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact key hy hx hyx

/-- Existence of a finite limit `ℓ` of `x φ'(x)` as `x → 0⁺` whenever `-(x φ'(x))' ∈ L²(0, 1)`. -/
theorem exists_tendsto_mul_deriv_nhdsGT {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1))
    {h : L2Chain} (hh : (h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv φ t) x) :
    ∃ ℓ : ℝ, Tendsto (fun x ↦ x * deriv φ x) (𝓝[>] 0) (𝓝 ℓ) := by
  let q : ℝ → ℝ := fun x ↦ x * deriv φ x
  have hcauchy : Cauchy (Filter.map q (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    let δ : ℝ := min 1 ((ε / (‖h‖ + 1)) ^ 2)
    have hδpos : 0 < δ := lt_min zero_lt_one (by positivity)
    refine ⟨q '' Set.Ioo (0 : ℝ) δ, ?_, ?_⟩
    · refine mem_map.mpr (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδpos, fun x hx ↦
        ⟨x, ⟨hx.2, by simpa [Real.dist_eq, abs_of_pos hx.2] using hx.1⟩, rfl⟩⟩)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hxy : |x - y| < δ := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have hlt : √|x - y| < ε / (‖h‖ + 1) := by
        calc √|x - y| < √((ε / (‖h‖ + 1)) ^ 2) :=
              Real.sqrt_lt_sqrt (abs_nonneg _) (hxy.trans_le (min_le_right _ _))
          _ = ε / (‖h‖ + 1) := Real.sqrt_sq (by positivity)
      rw [Real.dist_eq]
      calc |q x - q y| ≤ √|x - y| * ‖h‖ := abs_mul_deriv_sub_le hφ hh
            ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩ ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
        _ ≤ √|x - y| * (‖h‖ + 1) := by gcongr; linarith
        _ < (ε / (‖h‖ + 1)) * (‖h‖ + 1) := by gcongr
        _ = ε := div_mul_cancel₀ _ (by positivity)
  exact cauchy_iff_exists_le_nhds.mp hcauchy |>.imp fun _ hℓ ↦ hℓ

/-- Automatic free-end tip condition \eqref{eq:tip}: if `φ ∈ C²((0, 1])` satisfies both
`√x φ' ∈ L²(0, 1)` and `-(x φ')' ∈ L²(0, 1)`, then `lim_{x→0⁺} x φ'(x) = 0`. -/
theorem tendsto_mul_deriv_nhdsGT_zero {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1))
    {g h : L2Chain} (hg : (g : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    (hh : (h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv φ t) x) :
    Tendsto (fun x ↦ x * deriv φ x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ℓ, hℓ⟩ := exists_tendsto_mul_deriv_nhdsGT hφ hh
  suffices h0 : ℓ = 0 by simpa [h0] using hℓ
  by_contra hne
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), |x * deriv φ x - ℓ| < |ℓ| / 2 :=
    Metric.tendsto_nhds.mp hℓ (|ℓ| / 2) (half_pos (abs_pos.mpr hne))
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ₀ : ℝ := min δ 1
  have hδ₀pos : 0 < δ₀ := lt_min hδpos zero_lt_one
  let a : ℝ := δ₀ * Real.exp (-((4 * (‖g‖ ^ 2 + 1)) / (ℓ ^ 2)))
  have hapos : 0 < a := mul_pos hδ₀pos (Real.exp_pos _)
  have ha_lt : a < δ₀ := by
    have hneg : -((4 * (‖g‖ ^ 2 + 1)) / (ℓ ^ 2)) < 0 := by
      have : 0 < (4 * (‖g‖ ^ 2 + 1)) / (ℓ ^ 2) := by positivity
      linarith
    calc a < δ₀ * 1 := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr hneg) hδ₀pos
      _ = δ₀ := mul_one _
  have hlog : (ℓ ^ 2 / 4) * Real.log (δ₀ / a) = ‖g‖ ^ 2 + 1 := by
    have hdiv : δ₀ / a = Real.exp ((4 * (‖g‖ ^ 2 + 1)) / (ℓ ^ 2)) := by
      dsimp [a]
      rw [div_mul_eq_div_div, div_self hδ₀pos.ne', one_div, ← Real.exp_neg, neg_neg]
    rw [hdiv, Real.log_exp]
    have hℓ2 : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hne
    field_simp [hℓ2]
  have hlow_int : (ℓ ^ 2 / 4) * Real.log (δ₀ / a) =
      ∫ x in Set.Ioo a δ₀, (ℓ ^ 2 / 4) * x⁻¹ := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha_lt.le, integral_inv_of_pos hapos hδ₀pos]
  have hae_le : (fun x : ℝ ↦ (ℓ ^ 2 / 4) * x⁻¹) ≤ᵐ[volume.restrict (Set.Ioo a δ₀)]
      fun x ↦ g x * g x := by
    have hsub : volume.restrict (Set.Ioo a δ₀) ≤ μ01 :=
      Measure.restrict_mono (Set.Ioo_subset_Ioo hapos.le (min_le_right _ _)) le_rfl
    filter_upwards [ae_mono hsub hg, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    have hxδ : x ∈ Set.Ioo (0 : ℝ) δ := ⟨lt_trans hapos hxm.1, hxm.2.trans_le (min_le_left _ _)⟩
    have hnear : |x * deriv φ x - ℓ| < |ℓ| / 2 :=
      hδsub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hxδ.1] using hxδ.2, hxδ.1⟩
    have hge : |ℓ| / 2 ≤ |x * deriv φ x| := by
      have := abs_sub_abs_le_abs_sub ℓ (x * deriv φ x); rw [abs_sub_comm] at this; linarith
    have hsq : ℓ ^ 2 / 4 ≤ (x * deriv φ x) ^ 2 := by
      calc ℓ ^ 2 / 4 = (|ℓ| / 2) ^ 2 := by rw [div_pow, sq_abs]; norm_num
        _ ≤ |x * deriv φ x| ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
        _ = (x * deriv φ x) ^ 2 := sq_abs _
    have hgx : (√x * deriv φ x) * (√x * deriv φ x) = (x * deriv φ x) ^ 2 * x⁻¹ := by
      calc (√x * deriv φ x) * (√x * deriv φ x) = (√x * √x) * (deriv φ x) ^ 2 := by ring
        _ = x * (deriv φ x) ^ 2 := by rw [Real.mul_self_sqrt hxδ.1.le]
        _ = (x * deriv φ x) ^ 2 * x⁻¹ := by field_simp [hxδ.1.ne']
    rw [hx, hgx]
    exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hxδ.1.le)
  have hint_l : IntegrableOn (fun x : ℝ ↦ (ℓ ^ 2 / 4) * x⁻¹) (Set.Ioo a δ₀) volume :=
    Integrable.const_mul ((continuousOn_inv₀.mono fun x hx ↦
      (lt_of_lt_of_le hapos (Set.mem_Icc.mp hx).1).ne').integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self) _
  have hgg_eq : (fun x : ℝ ↦ g x * g x) = fun x : ℝ ↦ ⟪g x, g x⟫_ℝ := by
    ext x; rw [RCLike.inner_apply, conj_trivial]
  have hgg_int : IntegrableOn (fun x : ℝ ↦ g x * g x) (Set.Ioo (0 : ℝ) 1) volume :=
    hgg_eq.symm ▸ L2.integrable_inner g g
  have hle_norm : ∫ x in Set.Ioo a δ₀, g x * g x ≤ ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, ← hgg_eq]
    exact setIntegral_mono_set hgg_int (Filter.Eventually.of_forall fun x ↦ mul_self_nonneg (g x))
      (Filter.Eventually.of_forall (Set.Ioo_subset_Ioo hapos.le (min_le_right _ _)))
  have hmono := setIntegral_mono_ae_restrict hint_l
    (hgg_int.mono_set (Set.Ioo_subset_Ioo hapos.le (min_le_right _ _))) hae_le
  linarith

/-- Integration by parts \eqref{eq:formIBP} for the energy inner product against any test
function `χ ∈ ChainPreV` (and in particular for `χ` vanishing near `0`, where `χ.eval 0 = 0`). -/
theorem inner_chainV_eq_IBP_of_smooth {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1))
    {u : ChainV c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    (htrace : chainVTrace c₀ hc₀ u = φ 1)
    {h : L2Chain} (hh : (h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv φ t) x)
    {ℓ : ℝ} (hℓ : Tendsto (fun x ↦ x * deriv φ x) (𝓝[>] 0) (𝓝 ℓ))
    (χ : ChainPreV c₀ hc₀) :
    ⟪u, toChainV c₀ hc₀ χ⟫_ℝ =
      ⟪h, chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ χ)⟫_ℝ +
        (derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 + c₀ * φ 1) * χ.eval 1 - ℓ * χ.eval 0 := by
  rw [inner_chainV, htrace, chainVTrace_toChainV]
  have h_ae_lhs : (fun x ↦ ⟪chainVGrad c₀ hc₀ u x,
      chainVGrad c₀ hc₀ (toChainV c₀ hc₀ χ) x⟫_ℝ) =ᵐ[μ01]
      fun x ↦ x * deriv φ x * chainPreVDeriv χ x := by
    filter_upwards [hgrad, chainVGrad_toChainV_ae c₀ hc₀ χ,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx01
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2]
    calc √x * chainPreVDeriv χ x * (√x * deriv φ x)
        = (√x * √x) * deriv φ x * chainPreVDeriv χ x := by ring
      _ = x * deriv φ x * chainPreVDeriv χ x := by rw [Real.mul_self_sqrt hx01.1.le]
  have h_ae_rhs : (fun x ↦ ⟪h x, chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ χ) x⟫_ℝ) =ᵐ[μ01]
      fun x ↦ (-deriv (fun t ↦ t * deriv φ t) x) * χ.eval x := by
    filter_upwards [hh, chainVToL2_toChainV c₀ hc₀ χ] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
  have hgrad_int : ⟪chainVGrad c₀ hc₀ u, chainVGrad c₀ hc₀ (toChainV c₀ hc₀ χ)⟫_ℝ =
      ∫ x in Set.Ioo (0 : ℝ) 1, x * deriv φ x * chainPreVDeriv χ x := by
    rw [MeasureTheory.L2.inner_def, integral_congr_ae h_ae_lhs]
  have hh_int : ⟪h, chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ χ)⟫_ℝ =
      ∫ x in Set.Ioo (0 : ℝ) 1, (-deriv (fun t ↦ t * deriv φ t) x) * χ.eval x := by
    rw [MeasureTheory.L2.inner_def, integral_congr_ae h_ae_rhs]
  let q : ℝ → ℝ := fun t ↦ t * derivWithin φ (Set.Ioc (0 : ℝ) 1) t
  have hq1 : ContDiffOn ℝ 1 q (Set.Ioc (0 : ℝ) 1) :=
    contDiffOn_id.mul (hφ.derivWithin (uniqueDiffOn_Ioc 0 1) (by norm_num))
  have hq'_cont : ContinuousOn (derivWithin q (Set.Ioc (0 : ℝ) 1)) (Set.Ioc (0 : ℝ) 1) :=
    hq1.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 1) (by norm_num)
  have hIBP_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x in ε..1, x * deriv φ x * chainPreVDeriv χ x =
        (∫ x in ε..1, (-deriv (fun t ↦ t * deriv φ t) x) * χ.eval x) +
          derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 * χ.eval 1 - (ε * deriv φ ε) * χ.eval ε := by
    intro ε hε
    have hIcc : Set.Icc ε 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦ ⟨lt_of_lt_of_le hε.1 ht.1, ht.2⟩
    have hIcc01 : Set.Icc ε 1 ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ ⟨le_trans hε.1.le ht.1, ht.2⟩
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hε.2.le] at hx ⊢
        exact ((hq1.differentiableOn (by norm_num)) x (hIcc hx)).hasDerivWithinAt.mono hIcc)
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hε.2.le] at hx ⊢
        exact (χ.hasDerivWithinAt_eval (hIcc01 hx)).mono hIcc01)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hε.2.le).mpr
        (hq'_cont.mono hIcc).integrableOn_Icc)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hε.2.le).mpr
        (χ.continuousOn_chainPreVDeriv.mono hIcc01).integrableOn_Icc)
    have hlhs : ∫ x in ε..1, x * deriv φ x * chainPreVDeriv χ x =
        ∫ x in ε..1, q x * chainPreVDeriv χ x := by
      rw [intervalIntegral.integral_of_le hε.2.le, intervalIntegral.integral_of_le hε.2.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp [q]; rw [derivWithin_Ioc_eq_deriv ⟨lt_trans hε.1 hx.1, hx.2⟩]
    have hrhs : ∫ x in ε..1, derivWithin q (Set.Ioc (0 : ℝ) 1) x * χ.eval x =
        -∫ x in ε..1, (-deriv (fun t ↦ t * deriv φ t) x) * χ.eval x := by
      rw [intervalIntegral.integral_of_le hε.2.le, intervalIntegral.integral_of_le hε.2.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [derivWithin_mul_derivWithin_Ioc_eq ⟨lt_trans hε.1 hx.1, hx.2⟩]; ring
    have hq1_val : q 1 = derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 := by simp [q]
    have hqε_val : q ε = ε * deriv φ ε := by dsimp [q]; rw [derivWithin_Ioc_eq_deriv hε]
    rw [hlhs, hibp, hrhs, hq1_val, hqε_val]; ring
  have hlim_lhs := tendsto_intervalIntegral_Ioo_nhdsGT ((L2.integrable_inner _ _).congr h_ae_lhs)
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      (∫ x in ε..1, (-deriv (fun t ↦ t * deriv φ t) x) * χ.eval x) +
        derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 * χ.eval 1 - (ε * deriv φ ε) * χ.eval ε)
      (𝓝[>] 0)
      (𝓝 ((∫ x in Set.Ioo (0 : ℝ) 1, (-deriv (fun t ↦ t * deriv φ t) x) * χ.eval x) +
        derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 * χ.eval 1 - ℓ * χ.eval 0)) :=
    ((tendsto_intervalIntegral_Ioo_nhdsGT
      ((L2.integrable_inner _ _).congr h_ae_rhs)).add tendsto_const_nhds).sub
      (hℓ.mul (χ.continuous_eval.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have heq_lim := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr'
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ (hIBP_eps ε hε).symm))
  rw [hgrad_int, hh_int, heq_lim]; ring

/-- Smooth characterization of `D(chainStiffnessL)` (`lem:skew`, \eqref{eq:tip},
\eqref{eq:goalbc}): if `φ ∈ C²((0, 1])` has `√x φ' ∈ L²(0, 1)`, `-(x φ')' ∈ L²(0, 1)`, and
`j u ∈ D(L)`, then:
1. `lim_{x→0⁺} x φ'(x) = 0`,
2. `φ'(1) = -c₀ φ(1)` (as left derivative on `(0, 1]`),
3. `L (j u) = -(x φ')'` in `L²(0, 1)`. -/
theorem chainStiffnessL_smooth_characterization {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1)) {u : ChainV c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    (htrace : chainVTrace c₀ hc₀ u = φ 1)
    {h : L2Chain} (hh : (h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv φ t) x)
    (hu : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain) :
    Tendsto (fun x ↦ x * deriv φ x) (𝓝[>] 0) (𝓝 0) ∧
      derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * φ 1 ∧
      chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩ = h := by
  have htip : Tendsto (fun x ↦ x * deriv φ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_mul_deriv_nhdsGT_zero hφ hgrad hh
  set f : L2Chain := chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩
  have hident : ∀ χ : ChainPreV c₀ hc₀,
      ⟪f - h, chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ χ)⟫_ℝ =
        (derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 + c₀ * φ 1) * χ.eval 1 := fun χ ↦ by
    have hweak := inner_chainV_eq_inner_chainStiffnessL c₀ hc₀ hu (toChainV c₀ hc₀ χ)
    have hibp := inner_chainV_eq_IBP_of_smooth c₀ hc₀ hφ hgrad htrace hh htip χ
    rw [inner_sub_left, ← hweak, hibp]
    ring
  have hf_eq : f = h := by
    refine sub_eq_zero.mp (dense_chainVToL2_vanishing_one c₀ hc₀ fun χ hχ1 ↦ ?_)
    rw [hident χ, hχ1, mul_zero]
  let χ₁ : ChainPreV c₀ hc₀ := ChainPreV.ofSmooth c₀ hc₀ (fun _ ↦ (1 : ℝ)) contDiff_const
  have hχ₁_val : χ₁.eval 1 = 1 :=
    ChainPreV.eval_ofSmooth _ contDiff_const (Set.right_mem_Icc.mpr zero_le_one)
  have hbc : derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * φ 1 := by
    have h0 := hident χ₁
    rw [hf_eq, sub_self, inner_zero_left, hχ₁_val, mul_one] at h0
    linarith
  exact ⟨htip, hbc, hf_eq⟩

/-- Converse smooth characterization: if `φ ∈ C²((0, 1])` has `√x φ' ∈ L²(0, 1)`,
`-(x φ')' ∈ L²(0, 1)`, and `φ'(1) = -c₀ φ(1)` on `(0, 1]`, then `j u ∈ D(chainStiffnessL)` with
`L (j u) = -(x φ')'`. -/
theorem mem_chainStiffnessL_of_smooth {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1)) {u : ChainV c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    (htrace : chainVTrace c₀ hc₀ u = φ 1)
    {h : L2Chain} (hh : (h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv φ t) x)
    (hbc : derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * φ 1) :
    ∃ hu : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain,
      chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩ = h := by
  rw [chainVToL2_mem_chainStiffnessL_iff]
  have htip : Tendsto (fun x ↦ x * deriv φ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_mul_deriv_nhdsGT_zero hφ hgrad hh
  have hdense : Dense (Submodule.span ℝ (Set.range (toChainV c₀ hc₀)) : Set (ChainV c₀ hc₀)) :=
    (denseRange_toChainV c₀ hc₀).mono Submodule.subset_span
  let L1 : ChainV c₀ hc₀ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ (ChainV c₀ hc₀)).gelfandDual u
  let L2 : ChainV c₀ hc₀ →L[ℝ] ℝ := (chainVToL2 c₀ hc₀).gelfandDual h
  have hL : L1 = L2 := by
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨χ, rfl⟩
    simp only [L1, L2, ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply]
    rw [inner_chainV_eq_IBP_of_smooth c₀ hc₀ hφ hgrad htrace hh htip χ, hbc]
    ring
  intro χ
  simpa [L1, L2, ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply] using
    congrArg (fun T : ChainV c₀ hc₀ →L[ℝ] ℝ ↦ T χ) hL

/-- Bidirectional smooth domain characterization of `chainStiffnessL`: `j u ∈ D(L)` with
`L (j u) = -(x φ')'` iff `lim_{x→0⁺} x φ'(x) = 0` and `φ'(1) = -c₀ φ(1)`. -/
theorem mem_chainStiffnessL_iff_smooth {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1)) {u : ChainV c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    (htrace : chainVTrace c₀ hc₀ u = φ 1)
    {h : L2Chain} (hh : (h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv φ t) x) :
    (∃ hu : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain,
      chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩ = h) ↔
      Tendsto (fun x ↦ x * deriv φ x) (𝓝[>] 0) (𝓝 0) ∧
        derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * φ 1 := by
  constructor
  · rintro ⟨hu, rfl⟩
    have ⟨htip, hbc, _⟩ := chainStiffnessL_smooth_characterization c₀ hc₀ hφ hgrad htrace hh hu
    exact ⟨htip, hbc⟩
  · rintro ⟨_, hbc⟩
    exact mem_chainStiffnessL_of_smooth c₀ hc₀ hφ hgrad htrace hh hbc

/-- Smooth domain characterization using the two-sided derivative `deriv φ 1` when `φ` is `C²`
on an open neighborhood of `(0, 1]` such as `(0, ∞)`. -/
theorem mem_chainStiffnessL_iff_smooth_Ioi {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioi (0 : ℝ))) {u : ChainV c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    (htrace : chainVTrace c₀ hc₀ u = φ 1)
    {h : L2Chain} (hh : (h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv φ t) x) :
    (∃ hu : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain,
      chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩ = h) ↔
      Tendsto (fun x ↦ x * deriv φ x) (𝓝[>] 0) (𝓝 0) ∧ deriv φ 1 = -c₀ * φ 1 := by
  have hφ_ioc : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1) :=
    hφ.mono (fun _ hx ↦ hx.1)
  have hdiff1 : DifferentiableAt ℝ φ 1 :=
    (hφ.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds zero_lt_one)
  have hd1 : derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 = deriv φ 1 :=
    hdiff1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 1 ⟨zero_lt_one, le_rfl⟩)
  rw [mem_chainStiffnessL_iff_smooth c₀ hc₀ hφ_ioc hgrad htrace hh, hd1]

end SmoothPDE

/-! ### Skew-adjoint generator `targetWaveGen` and unitary group (`eq:genA`, `eq:phispring`) -/

section TargetGroup

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

private def invChainVToL2 :
    LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap →ₗ[ℝ] ChainV c₀ hc₀ :=
  (LinearEquiv.ofInjective (chainVToL2 c₀ hc₀).toLinearMap
    (chainVToL2_injective c₀ hc₀)).symm.toLinearMap

private theorem chainVToL2_invChainVToL2
    (y : LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap) :
    chainVToL2 c₀ hc₀ (invChainVToL2 c₀ hc₀ y) = (y : L2Chain) :=
  LinearEquiv.ofInjective_symm_apply (chainVToL2 c₀ hc₀).toLinearMap
    (h := chainVToL2_injective c₀ hc₀) y

private theorem invChainVToL2_chainVToL2 (w : ChainV c₀ hc₀)
    (hw : chainVToL2 c₀ hc₀ w ∈ LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap) :
    invChainVToL2 c₀ hc₀ ⟨chainVToL2 c₀ hc₀ w, hw⟩ = w := by
  unfold invChainVToL2
  exact LinearEquiv.symm_apply_apply
    (LinearEquiv.ofInjective (chainVToL2 c₀ hc₀).toLinearMap (chainVToL2_injective c₀ hc₀)) w

/-- Domain `D(𝒜) = D(L) × V` of the skew-adjoint generator `targetWaveGen` \eqref{eq:genA},
viewed as a submodule of `ChainStateSpace c₀ hc₀ = V × L²(0, 1)`. -/
def targetWaveGenDomain : Submodule ℝ (ChainStateSpace c₀ hc₀) where
  carrier := {z | chainVToL2 c₀ hc₀ z.fst ∈ (chainStiffnessL c₀ hc₀).domain ∧
    z.snd ∈ LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap}
  zero_mem' :=
    ⟨by rw [show (0 : ChainStateSpace c₀ hc₀).fst = 0 from rfl, map_zero]; exact zero_mem _,
     by rw [show (0 : ChainStateSpace c₀ hc₀).snd = 0 from rfl]; exact zero_mem _⟩
  add_mem' := by
    rintro z w ⟨hz1, hz2⟩ ⟨hw1, hw2⟩
    exact ⟨by change chainVToL2 c₀ hc₀ (z.fst + w.fst) ∈ _; rw [map_add]; exact add_mem hz1 hw1,
      add_mem hz2 hw2⟩
  smul_mem' := by
    rintro r z ⟨hz1, hz2⟩
    exact ⟨by
        change chainVToL2 c₀ hc₀ (r • z.fst) ∈ _; rw [map_smul]
        exact (chainStiffnessL c₀ hc₀).domain.smul_mem r hz1,
      (LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap).smul_mem r hz2⟩

private theorem mem_targetWaveGenDomain_iff {z : ChainStateSpace c₀ hc₀} :
    z ∈ targetWaveGenDomain c₀ hc₀ ↔
      chainVToL2 c₀ hc₀ z.fst ∈ (chainStiffnessL c₀ hc₀).domain ∧
        z.snd ∈ LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap :=
  Iff.rfl

/-- Skew-adjoint target wave generator \eqref{eq:genA} on `ChainStateSpace c₀ hc₀`:
`𝒜 (u, j w) = (w, -L (j u))`. -/
def targetWaveGen : ChainStateSpace c₀ hc₀ →ₗ.[ℝ] ChainStateSpace c₀ hc₀ where
  domain := targetWaveGenDomain c₀ hc₀
  toFun :=
    { toFun := fun z ↦ WithLp.toLp 2
        (invChainVToL2 c₀ hc₀ ⟨z.val.snd, ((mem_targetWaveGenDomain_iff c₀ hc₀).mp z.prop).2⟩,
          -chainStiffnessL c₀ hc₀
            ⟨chainVToL2 c₀ hc₀ z.val.fst, ((mem_targetWaveGenDomain_iff c₀ hc₀).mp z.prop).1⟩)
      map_add' := fun z w ↦ by
        rw [WithLp.ext_iff]
        refine Prod.ext (map_add (invChainVToL2 c₀ hc₀) ⟨z.val.snd, _⟩ ⟨w.val.snd, _⟩) ?_
        have hsub : (⟨chainVToL2 c₀ hc₀ (z + w).val.fst,
            ((mem_targetWaveGenDomain_iff c₀ hc₀).mp (z + w).prop).1⟩ :
              (chainStiffnessL c₀ hc₀).domain) =
            ⟨chainVToL2 c₀ hc₀ z.val.fst, ((mem_targetWaveGenDomain_iff c₀ hc₀).mp z.prop).1⟩ +
              ⟨chainVToL2 c₀ hc₀ w.val.fst,
                ((mem_targetWaveGenDomain_iff c₀ hc₀).mp w.prop).1⟩ := by
          ext1; exact map_add (chainVToL2 c₀ hc₀) z.val.fst w.val.fst
        change -chainStiffnessL c₀ hc₀ _ =
          -chainStiffnessL c₀ hc₀ _ + -chainStiffnessL c₀ hc₀ _
        rw [hsub, LinearPMap.map_add, neg_add]
      map_smul' := fun r z ↦ by
        rw [WithLp.ext_iff, RingHom.id_apply]
        refine Prod.ext (map_smul (invChainVToL2 c₀ hc₀) r ⟨z.val.snd, _⟩) ?_
        have hsub : (⟨chainVToL2 c₀ hc₀ (r • z).val.fst,
            ((mem_targetWaveGenDomain_iff c₀ hc₀).mp (r • z).prop).1⟩ :
              (chainStiffnessL c₀ hc₀).domain) =
            r • ⟨chainVToL2 c₀ hc₀ z.val.fst,
              ((mem_targetWaveGenDomain_iff c₀ hc₀).mp z.prop).1⟩ := by
          ext1; exact map_smul (chainVToL2 c₀ hc₀) r z.val.fst
        change -chainStiffnessL c₀ hc₀ _ = r • -chainStiffnessL c₀ hc₀ _
        rw [hsub, LinearPMap.map_smul, smul_neg] }

theorem mem_targetWaveGen_domain_iff {z : ChainStateSpace c₀ hc₀} :
    z ∈ (targetWaveGen c₀ hc₀).domain ↔
      chainVToL2 c₀ hc₀ z.fst ∈ (chainStiffnessL c₀ hc₀).domain ∧
        z.snd ∈ LinearMap.range (chainVToL2 c₀ hc₀).toLinearMap := by
  unfold targetWaveGen targetWaveGenDomain
  rfl

theorem mem_targetWaveGen_domain_mk {u w : ChainV c₀ hc₀}
    (hu : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain) :
    WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w) ∈ (targetWaveGen c₀ hc₀).domain := by
  rw [mem_targetWaveGen_domain_iff]
  exact ⟨hu, ⟨w, rfl⟩⟩

@[simp]
theorem targetWaveGen_apply_mk {u w : ChainV c₀ hc₀}
    (hmem : WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w) ∈ (targetWaveGen c₀ hc₀).domain) :
    targetWaveGen c₀ hc₀ ⟨WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w), hmem⟩ =
      WithLp.toLp 2 (w, -chainStiffnessL c₀ hc₀
        ⟨chainVToL2 c₀ hc₀ u, ((mem_targetWaveGen_domain_iff c₀ hc₀).mp hmem).1⟩) := by
  unfold targetWaveGen
  rw [WithLp.ext_iff]
  exact Prod.ext (invChainVToL2_chainVToL2 c₀ hc₀ w _) rfl

theorem targetWaveGen_apply_fst (U : (targetWaveGen c₀ hc₀).domain) :
    chainVToL2 c₀ hc₀ (targetWaveGen c₀ hc₀ U).fst = (U : ChainStateSpace c₀ hc₀).snd := by
  unfold targetWaveGen
  exact chainVToL2_invChainVToL2 c₀ hc₀
    ⟨(U : ChainStateSpace c₀ hc₀).snd, ((mem_targetWaveGen_domain_iff c₀ hc₀).mp U.2).2⟩

theorem targetWaveGen_apply_snd (U : (targetWaveGen c₀ hc₀).domain) :
    (targetWaveGen c₀ hc₀ U).snd =
      -chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ (U : ChainStateSpace c₀ hc₀).fst,
        ((mem_targetWaveGen_domain_iff c₀ hc₀).mp U.2).1⟩ := by
  unfold targetWaveGen
  rfl

/-- Density of `D(targetWaveGen)` in `ChainStateSpace c₀ hc₀`. -/
theorem dense_targetWaveGen_domain :
    Dense ((targetWaveGen c₀ hc₀).domain : Set (ChainStateSpace c₀ hc₀)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  have hprod : ∀ a b : ChainStateSpace c₀ hc₀,
      ⟪a, b⟫_ℝ = ⟪a.fst, b.fst⟫_ℝ + ⟪a.snd, b.snd⟫_ℝ :=
    fun a b ↦ WithLp.prod_inner_apply a b
  have h1 : z.fst = 0 := by
    refine (dense_chainStiffnessV_domain c₀ hc₀).eq_zero_of_inner_left ℝ fun u hu ↦ ?_
    have hmem : WithLp.toLp 2 (u, (0 : L2Chain)) ∈ (targetWaveGen c₀ hc₀).domain :=
      (mem_targetWaveGen_domain_iff c₀ hc₀).mpr
        ⟨(mem_chainStiffnessV_domain_iff c₀ hc₀).mp hu, zero_mem _⟩
    have h0 := (Submodule.mem_orthogonal' _ z).mp hz _ hmem
    rw [hprod] at h0; simpa using h0
  have h2 : z.snd = 0 := by
    refine (denseRange_chainVToL2 c₀ hc₀).eq_zero_of_inner_left ℝ fun w ↦ ?_
    have h0 := (Submodule.mem_orthogonal' _ z).mp hz _
      (mem_targetWaveGen_domain_mk c₀ hc₀ (u := 0) (w := w) (by rw [map_zero]; exact zero_mem _))
    rw [hprod] at h0; simpa using h0
  rw [WithLp.ext_iff]
  exact Prod.ext h1 h2

/-- Skew-symmetry of `targetWaveGen`: `⟪𝒜 U, W⟫ = -⟪U, 𝒜 W⟫`. -/
theorem inner_targetWaveGen (U W : (targetWaveGen c₀ hc₀).domain) :
    ⟪targetWaveGen c₀ hc₀ U, (W : ChainStateSpace c₀ hc₀)⟫_ℝ =
      -⟪(U : ChainStateSpace c₀ hc₀), targetWaveGen c₀ hc₀ W⟫_ℝ := by
  have hU := (mem_targetWaveGen_domain_iff c₀ hc₀).mp U.2
  have hW := (mem_targetWaveGen_domain_iff c₀ hc₀).mp W.2
  have hL : ⟪targetWaveGen c₀ hc₀ U, (W : ChainStateSpace c₀ hc₀)⟫_ℝ =
      ⟪(targetWaveGen c₀ hc₀ U).fst, (W : ChainStateSpace c₀ hc₀).fst⟫_ℝ +
        ⟪(targetWaveGen c₀ hc₀ U).snd, (W : ChainStateSpace c₀ hc₀).snd⟫_ℝ :=
    WithLp.prod_inner_apply _ _
  have hR : ⟪(U : ChainStateSpace c₀ hc₀), targetWaveGen c₀ hc₀ W⟫_ℝ =
      ⟪(U : ChainStateSpace c₀ hc₀).fst, (targetWaveGen c₀ hc₀ W).fst⟫_ℝ +
        ⟪(U : ChainStateSpace c₀ hc₀).snd, (targetWaveGen c₀ hc₀ W).snd⟫_ℝ :=
    WithLp.prod_inner_apply _ _
  have h1 : ⟪(targetWaveGen c₀ hc₀ U).fst, (W : ChainStateSpace c₀ hc₀).fst⟫_ℝ =
      -⟪(U : ChainStateSpace c₀ hc₀).snd, (targetWaveGen c₀ hc₀ W).snd⟫_ℝ := by
    rw [real_inner_comm, inner_chainV_eq_inner_chainStiffnessL c₀ hc₀ hW.1,
      targetWaveGen_apply_fst, targetWaveGen_apply_snd, inner_neg_right, neg_neg,
      real_inner_comm]
  have h2 : ⟪(targetWaveGen c₀ hc₀ U).snd, (W : ChainStateSpace c₀ hc₀).snd⟫_ℝ =
      -⟪(U : ChainStateSpace c₀ hc₀).fst, (targetWaveGen c₀ hc₀ W).fst⟫_ℝ := by
    rw [targetWaveGen_apply_snd, inner_neg_left, ← targetWaveGen_apply_fst c₀ hc₀ W,
      ← inner_chainV_eq_inner_chainStiffnessL c₀ hc₀ hU.1]
  linarith

/-- Energy-neutrality of `targetWaveGen`: `⟪𝒜 U, U⟫ = 0`. -/
theorem inner_targetWaveGen_self (U : (targetWaveGen c₀ hc₀).domain) :
    ⟪targetWaveGen c₀ hc₀ U, (U : ChainStateSpace c₀ hc₀)⟫_ℝ = 0 := by
  have h := inner_targetWaveGen c₀ hc₀ U U
  have hc := real_inner_comm (targetWaveGen c₀ hc₀ U : ChainStateSpace c₀ hc₀)
    (U : ChainStateSpace c₀ hc₀)
  linarith

/-- Formal skew-adjointness: `-targetWaveGen` is a formal adjoint of `targetWaveGen`. -/
theorem isFormalAdjoint_targetWaveGen_neg :
    (targetWaveGen c₀ hc₀).IsFormalAdjoint (-(targetWaveGen c₀ hc₀)) := fun U W ↦ by
  rw [LinearPMap.neg_apply, inner_neg_right]
  exact inner_targetWaveGen c₀ hc₀ U ⟨(W : ChainStateSpace c₀ hc₀), W.2⟩

/-- `targetWaveGen` is dissipative (`⟪𝒜 U, U⟫ ≤ 0`). -/
theorem isDissipative_targetWaveGen :
    TauCeti.Semigroups.IsDissipative (targetWaveGen c₀ hc₀) :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr fun U ↦
    (inner_targetWaveGen_self c₀ hc₀ U).le

/-- `-targetWaveGen` is dissipative (`⟪-𝒜 U, U⟫ ≤ 0`). -/
theorem isDissipative_neg_targetWaveGen :
    TauCeti.Semigroups.IsDissipative (-(targetWaveGen c₀ hc₀)) :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr fun U ↦ by
    rw [LinearPMap.neg_apply, inner_neg_left]
    have h0 := inner_targetWaveGen_self c₀ hc₀ ⟨(U : ChainStateSpace c₀ hc₀), U.2⟩
    change -⟪targetWaveGen c₀ hc₀ ⟨(U : ChainStateSpace c₀ hc₀), U.2⟩,
      (U : ChainStateSpace c₀ hc₀)⟫_ℝ ≤ 0
    rw [h0, neg_zero]

private def chainHelmholtzBilin : ChainV c₀ hc₀ →L[ℝ] ChainV c₀ hc₀ →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ (ChainV c₀ hc₀)).gelfandDual +
    ((chainVToL2 c₀ hc₀).gelfandDual.comp (chainVToL2 c₀ hc₀))

private theorem chainHelmholtzBilin_apply (u χ : ChainV c₀ hc₀) :
    chainHelmholtzBilin c₀ hc₀ u χ =
      ⟪u, χ⟫_ℝ + ⟪chainVToL2 c₀ hc₀ u, chainVToL2 c₀ hc₀ χ⟫_ℝ := by
  unfold chainHelmholtzBilin
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    ContinuousLinearMap.id_apply]

private theorem isCoercive_chainHelmholtzBilin :
    IsCoercive (chainHelmholtzBilin c₀ hc₀) := by
  refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
  rw [chainHelmholtzBilin_apply, real_inner_self_eq_norm_sq, one_mul, ← sq]
  nlinarith [real_inner_self_nonneg (x := chainVToL2 c₀ hc₀ u)]

private theorem solve_chainHelmholtz (rhs : L2Chain) :
    ∃ u : ChainV c₀ hc₀, ∃ hu : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain,
      chainStiffnessL c₀ hc₀ ⟨chainVToL2 c₀ hc₀ u, hu⟩ = rhs - chainVToL2 c₀ hc₀ u := by
  let r : ChainV c₀ hc₀ := (InnerProductSpace.toDual ℝ (ChainV c₀ hc₀)).symm
    ((chainVToL2 c₀ hc₀).gelfandDual rhs)
  let hcoer := isCoercive_chainHelmholtzBilin c₀ hc₀
  let u : ChainV c₀ hc₀ := hcoer.continuousLinearEquivOfBilin.symm r
  have hweak : ∀ χ : ChainV c₀ hc₀,
      ⟪u, χ⟫_ℝ = ⟪rhs - chainVToL2 c₀ hc₀ u, chainVToL2 c₀ hc₀ χ⟫_ℝ := fun χ ↦ by
    have hlm := hcoer.continuousLinearEquivOfBilin_apply u χ
    rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.gelfandDual_apply, chainHelmholtzBilin_apply] at hlm
    rw [inner_sub_left]
    linarith
  exact ⟨u, (chainVToL2_mem_chainStiffnessL_iff c₀ hc₀ u (rhs - chainVToL2 c₀ hc₀ u)).mpr hweak⟩

/-- Surjectivity of `I - targetWaveGen` on `ChainStateSpace c₀ hc₀` via Lax–Milgram. -/
theorem surjective_one_smul_sub_targetWaveGen :
    Function.Surjective
      (fun U : (targetWaveGen c₀ hc₀).domain ↦
        (1 : ℝ) • (U : ChainStateSpace c₀ hc₀) - targetWaveGen c₀ hc₀ U) := by
  intro Z
  obtain ⟨u, hu, hLu⟩ := solve_chainHelmholtz c₀ hc₀ (Z.snd + chainVToL2 c₀ hc₀ Z.fst)
  let w : ChainV c₀ hc₀ := u - Z.fst
  let U : (targetWaveGen c₀ hc₀).domain :=
    ⟨WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w), mem_targetWaveGen_domain_mk c₀ hc₀ hu⟩
  refine ⟨U, ?_⟩
  dsimp only
  rw [one_smul, targetWaveGen_apply_mk c₀ hc₀ U.2, WithLp.ext_iff]
  refine Prod.ext (by change u - w = Z.fst; simp [w]) ?_
  change chainVToL2 c₀ hc₀ w - (-chainStiffnessL c₀ hc₀
    ⟨chainVToL2 c₀ hc₀ u, ((mem_targetWaveGen_domain_iff c₀ hc₀).mp U.2).1⟩) = Z.snd
  rw [sub_neg_eq_add, hLu, show w = u - Z.fst from rfl, map_sub]
  abel

/-- Surjectivity of `I + targetWaveGen` on `ChainStateSpace c₀ hc₀` via Lax–Milgram. -/
theorem surjective_one_smul_sub_neg_targetWaveGen :
    Function.Surjective
      (fun U : (-(targetWaveGen c₀ hc₀)).domain ↦
        (1 : ℝ) • (U : ChainStateSpace c₀ hc₀) - (-(targetWaveGen c₀ hc₀)) U) := by
  intro Z
  obtain ⟨u, hu, hLu⟩ := solve_chainHelmholtz c₀ hc₀ (chainVToL2 c₀ hc₀ Z.fst - Z.snd)
  let w : ChainV c₀ hc₀ := Z.fst - u
  have hmem : WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w) ∈ (-(targetWaveGen c₀ hc₀)).domain := by
    rw [LinearPMap.neg_domain]; exact mem_targetWaveGen_domain_mk c₀ hc₀ hu
  let U : (-(targetWaveGen c₀ hc₀)).domain := ⟨WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w), hmem⟩
  refine ⟨U, ?_⟩
  dsimp only
  rw [one_smul, LinearPMap.neg_apply, sub_neg_eq_add]
  change WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w) +
    targetWaveGen c₀ hc₀ ⟨WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w), U.2⟩ = Z
  rw [targetWaveGen_apply_mk c₀ hc₀ U.2, WithLp.ext_iff]
  refine Prod.ext (by change u + w = Z.fst; simp [w]) ?_
  change chainVToL2 c₀ hc₀ w + (-chainStiffnessL c₀ hc₀
    ⟨chainVToL2 c₀ hc₀ u, ((mem_targetWaveGen_domain_iff c₀ hc₀).mp U.2).1⟩) = Z.snd
  rw [hLu, show w = Z.fst - u from rfl, map_sub]
  abel

/-- `targetWaveGen` is m-dissipative on `ChainStateSpace c₀ hc₀`. -/
theorem isMDissipative_targetWaveGen :
    TauCeti.Semigroups.IsMDissipative (targetWaveGen c₀ hc₀) :=
  (isDissipative_targetWaveGen c₀ hc₀).isMDissipative one_pos
    (surjective_one_smul_sub_targetWaveGen c₀ hc₀)

/-- `-targetWaveGen` is m-dissipative on `ChainStateSpace c₀ hc₀`. -/
theorem isMDissipative_neg_targetWaveGen :
    TauCeti.Semigroups.IsMDissipative (-(targetWaveGen c₀ hc₀)) :=
  (isDissipative_neg_targetWaveGen c₀ hc₀).isMDissipative one_pos
    (surjective_one_smul_sub_neg_targetWaveGen c₀ hc₀)

/-- Exact skew-adjointness (`lem:skew`, \eqref{eq:genA}):
`(targetWaveGen c₀ hc₀)† = -targetWaveGen c₀ hc₀`. -/
theorem targetWaveGen_adjoint_eq_neg :
    (targetWaveGen c₀ hc₀)† = -(targetWaveGen c₀ hc₀) := by
  let A := targetWaveGen c₀ hc₀
  have hd : Dense (A.domain : Set (ChainStateSpace c₀ hc₀)) := dense_targetWaveGen_domain c₀ hc₀
  have hle : -A ≤ A† := (isFormalAdjoint_targetWaveGen_neg c₀ hc₀).le_adjoint hd
  have hdom : A†.domain ≤ (-A).domain := fun z hz ↦ by
    let z' : A†.domain := ⟨z, hz⟩
    obtain ⟨x₀, hx₀⟩ := surjective_one_smul_sub_neg_targetWaveGen c₀ hc₀ (z - A† z')
    obtain ⟨u, hu⟩ := surjective_one_smul_sub_targetWaveGen c₀ hc₀
      (z - (x₀ : ChainStateSpace c₀ hc₀))
    dsimp only at hx₀ hu
    rw [one_smul, LinearPMap.neg_apply, sub_neg_eq_add] at hx₀
    rw [one_smul] at hu
    have h1 : ⟪z, A u⟫_ℝ = ⟪A† z', (u : ChainStateSpace c₀ hc₀)⟫_ℝ := by
      conv_lhs => rw [real_inner_comm]
      conv_rhs => rw [real_inner_comm]
      exact (LinearPMap.adjoint_isFormalAdjoint hd).symm u z'
    have h2 : ⟪(x₀ : ChainStateSpace c₀ hc₀), A u⟫_ℝ =
        -⟪A ⟨x₀.1, x₀.2⟩, (u : ChainStateSpace c₀ hc₀)⟫_ℝ := by
      have hs := inner_targetWaveGen c₀ hc₀ ⟨x₀.1, x₀.2⟩ u; linarith
    have hx₀' : (x₀ : ChainStateSpace c₀ hc₀) + A ⟨x₀.1, x₀.2⟩ = z - A† z' := hx₀
    have hdiff : ⟪z - (x₀ : ChainStateSpace c₀ hc₀),
        z - (x₀ : ChainStateSpace c₀ hc₀)⟫_ℝ = 0 := by
      calc ⟪z - (x₀ : ChainStateSpace c₀ hc₀), z - (x₀ : ChainStateSpace c₀ hc₀)⟫_ℝ
          = ⟪z - (x₀ : ChainStateSpace c₀ hc₀), (u : ChainStateSpace c₀ hc₀) - A u⟫_ℝ := by
              rw [hu]
        _ = (⟪z, (u : ChainStateSpace c₀ hc₀)⟫_ℝ - ⟪z, A u⟫_ℝ) -
              (⟪(x₀ : ChainStateSpace c₀ hc₀), (u : ChainStateSpace c₀ hc₀)⟫_ℝ -
                ⟪(x₀ : ChainStateSpace c₀ hc₀), A u⟫_ℝ) := by
              rw [inner_sub_left, inner_sub_right, inner_sub_right]
        _ = ⟪z - A† z', (u : ChainStateSpace c₀ hc₀)⟫_ℝ -
              ⟪(x₀ : ChainStateSpace c₀ hc₀) + A ⟨x₀.1, x₀.2⟩,
                (u : ChainStateSpace c₀ hc₀)⟫_ℝ := by
              rw [h1, h2, sub_neg_eq_add, inner_sub_left, inner_add_left]
        _ = 0 := by rw [hx₀', sub_self]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)) ▸ x₀.2
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm

private def targetPosSemigroup :
    TauCeti.Semigroups.ContractionSemigroup (ChainStateSpace c₀ hc₀) :=
  (isMDissipative_targetWaveGen c₀ hc₀).yosidaLimitSemigroup (dense_targetWaveGen_domain c₀ hc₀)

private def targetNegSemigroup :
    TauCeti.Semigroups.ContractionSemigroup (ChainStateSpace c₀ hc₀) :=
  (isMDissipative_neg_targetWaveGen c₀ hc₀).yosidaLimitSemigroup
    (by rw [LinearPMap.neg_domain]; exact dense_targetWaveGen_domain c₀ hc₀)

private theorem targetSemigroups_gen_eq_neg :
    (targetNegSemigroup c₀ hc₀).toStronglyContinuousSemigroup.generator =
      -(targetPosSemigroup c₀ hc₀).toStronglyContinuousSemigroup.generator := by
  unfold targetNegSemigroup targetPosSemigroup
  rw [TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_generator,
    TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_generator]

/-- Unitary `StronglyContinuousGroup` on `ChainStateSpace c₀ hc₀` generated by `targetWaveGen`
(\eqref{eq:phispring}, `lem:skew`). -/
def targetConservativeGroup :
    TauCeti.Semigroups.StronglyContinuousGroup (ChainStateSpace c₀ hc₀) :=
  (targetPosSemigroup c₀ hc₀).toStronglyContinuousSemigroup.toGroupOfInverse
    (targetNegSemigroup c₀ hc₀).toStronglyContinuousSemigroup
    (TauCeti.Semigroups.StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg
      (targetSemigroups_gen_eq_neg c₀ hc₀))
    (TauCeti.Semigroups.StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg'
      (targetSemigroups_gen_eq_neg c₀ hc₀))

/-- The infinitesimal generator of `targetConservativeGroup` is `targetWaveGen`. -/
theorem targetConservativeGroup_generator :
    (targetConservativeGroup c₀ hc₀).generator = targetWaveGen c₀ hc₀ := by
  rw [TauCeti.Semigroups.StronglyContinuousGroup.generator_def]
  unfold targetConservativeGroup
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.toGroupOfInverse_toSemigroup]
  unfold targetPosSemigroup
  exact TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_generator _ _

/-- Every operator of `targetConservativeGroup` is a contraction (`‖U(t)‖ ≤ 1`). -/
theorem opNorm_targetConservativeGroup_le_one (t : ℝ) :
    ‖targetConservativeGroup c₀ hc₀ t‖ ≤ 1 := by
  unfold targetConservativeGroup
  rcases le_total 0 t with ht | ht
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonneg
      _ _ _ _ ht]
    exact (targetPosSemigroup c₀ hc₀).contracting_real t
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.toGroupOfInverse_apply_of_nonpos
      _ _ _ _ ht]
    exact (targetNegSemigroup c₀ hc₀).contracting_real (-t)

/-- Every operator `targetConservativeGroup c₀ hc₀ t` is an isometry (`lem:skew`). -/
theorem isometry_targetConservativeGroup (t : ℝ) :
    Isometry (targetConservativeGroup c₀ hc₀ t) :=
  (targetConservativeGroup c₀ hc₀).isometry_of_forall_norm_le_one
    (opNorm_targetConservativeGroup_le_one c₀ hc₀) t

/-- Norm preservation `‖U(t) z‖ = ‖z‖` for all `t : ℝ` and `z : ChainStateSpace c₀ hc₀`. -/
@[simp]
theorem norm_targetConservativeGroup_apply (t : ℝ) (z : ChainStateSpace c₀ hc₀) :
    ‖targetConservativeGroup c₀ hc₀ t z‖ = ‖z‖ :=
  (targetConservativeGroup c₀ hc₀).norm_map_apply_eq_of_norm_le_one t
    (opNorm_targetConservativeGroup_le_one c₀ hc₀ t)
    (opNorm_targetConservativeGroup_le_one c₀ hc₀ (-t)) z

/-- Unitary inner-product preservation `⟪U(t) x, U(t) y⟫ = ⟪x, y⟫` for all `t : ℝ`. -/
theorem inner_targetConservativeGroup (t : ℝ) (x y : ChainStateSpace c₀ hc₀) :
    ⟪targetConservativeGroup c₀ hc₀ t x, targetConservativeGroup c₀ hc₀ t y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let L : ChainStateSpace c₀ hc₀ →ₗᵢ[ℝ] ChainStateSpace c₀ hc₀ :=
    { toLinearMap := (targetConservativeGroup c₀ hc₀ t).toLinearMap
      norm_map' := norm_targetConservativeGroup_apply c₀ hc₀ t }
  exact L.inner_map_map x y

/-- Exact energy conservation along `targetConservativeGroup` (`lem:skew`):
`‖√x φ_x(t)‖² + ‖φ_t(t)‖² + c₀ φ(1, t)² = ‖√x φ_x(0)‖² + ‖φ_t(0)‖² + c₀ φ(1, 0)²`. -/
theorem energy_targetConservativeGroup (t : ℝ) (z : ChainStateSpace c₀ hc₀) :
    ‖chainVGrad c₀ hc₀ (targetConservativeGroup c₀ hc₀ t z).fst‖ ^ 2 +
        ‖(targetConservativeGroup c₀ hc₀ t z).snd‖ ^ 2 +
        c₀ * (chainVTrace c₀ hc₀ (targetConservativeGroup c₀ hc₀ t z).fst) ^ 2 =
      ‖chainVGrad c₀ hc₀ z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 + c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2 := by
  rw [← norm_sq_chainStateSpace c₀ hc₀ (targetConservativeGroup c₀ hc₀ t z),
    ← norm_sq_chainStateSpace c₀ hc₀ z, norm_targetConservativeGroup_apply]

/-- Two-sided differentiability along `targetConservativeGroup` for initial states in
`D(targetWaveGen)`. -/
theorem hasDerivAt_targetConservativeGroup (z : (targetWaveGen c₀ hc₀).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ targetConservativeGroup c₀ hc₀ s (z : ChainStateSpace c₀ hc₀))
      (targetConservativeGroup c₀ hc₀ t (targetWaveGen c₀ hc₀ z)) t := by
  have hz_dom : (z : ChainStateSpace c₀ hc₀) ∈ (targetConservativeGroup c₀ hc₀).domain := by
    rw [← (targetConservativeGroup c₀ hc₀).generator_domain, targetConservativeGroup_generator]
    exact z.2
  have hd := (targetConservativeGroup c₀ hc₀).hasDerivAt ⟨(z : ChainStateSpace c₀ hc₀), hz_dom⟩ t
  have hgen : (targetConservativeGroup c₀ hc₀).generator
      ⟨(z : ChainStateSpace c₀ hc₀), by
        rw [(targetConservativeGroup c₀ hc₀).generator_domain]; exact hz_dom⟩ =
      targetWaveGen c₀ hc₀ z :=
    LinearPMap.congr_fun (targetConservativeGroup_generator c₀ hc₀) _ z.2
  rwa [hgen] at hd

private theorem targetConservativeGroup_toSemigroup_gen :
    (targetConservativeGroup c₀ hc₀).toSemigroup.generator = targetWaveGen c₀ hc₀ := by
  rw [← TauCeti.Semigroups.StronglyContinuousGroup.generator_def]
  exact targetConservativeGroup_generator c₀ hc₀

/-- Classical solution existence for initial states in `D(targetWaveGen)`. -/
theorem isClassicalSolution_targetConservativeGroup (z : (targetWaveGen c₀ hc₀).domain) :
    TauCeti.Semigroups.IsClassicalSolution (targetWaveGen c₀ hc₀) (z : ChainStateSpace c₀ hc₀)
      (fun t ↦ targetConservativeGroup c₀ hc₀ t (z : ChainStateSpace c₀ hc₀)) := by
  let G := targetConservativeGroup c₀ hc₀
  have hz_dom : (z : ChainStateSpace c₀ hc₀) ∈ G.toSemigroup.domain := by
    rw [← G.domain_def, ← G.generator_domain, targetConservativeGroup_generator]; exact z.2
  have hcl :=
    G.toSemigroup.isClassicalSolution_realOperator ⟨(z : ChainStateSpace c₀ hc₀), hz_dom⟩
  rw [targetConservativeGroup_toSemigroup_gen] at hcl
  rcases (TauCeti.Semigroups.isClassicalSolution_iff).mp hcl with ⟨_, u', hu'c, hu'⟩
  refine (TauCeti.Semigroups.isClassicalSolution_iff).mpr ⟨by simp, u', hu'c, fun t ht ↦ ?_⟩
  obtain ⟨hut, hder, heq⟩ := hu' t ht
  have hUeq : (fun s : ℝ ↦ G.toSemigroup.realOperator s (z : ChainStateSpace c₀ hc₀)) =ᶠ[
      𝓝[Set.Ici 0] t] fun s : ℝ ↦ G s (z : ChainStateSpace c₀ hc₀) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    exact DFunLike.congr_fun (G.toSemigroup_realOperator_of_nonneg hs) _
  have hUt :=
    DFunLike.congr_fun (G.toSemigroup_realOperator_of_nonneg ht) (z : ChainStateSpace c₀ hc₀)
  refine ⟨by rwa [← hUt], hder.congr_of_eventuallyEq hUeq.symm hUt.symm, ?_⟩
  rw [heq]; exact congrArg (targetWaveGen c₀ hc₀) (Subtype.ext hUt)

/-- Mild solution existence for every initial state in `ChainStateSpace c₀ hc₀`. -/
theorem isMildSolution_targetConservativeGroup (z : ChainStateSpace c₀ hc₀) :
    TauCeti.Semigroups.IsMildSolution (targetWaveGen c₀ hc₀) z
      (fun t ↦ targetConservativeGroup c₀ hc₀ t z) := by
  let G := targetConservativeGroup c₀ hc₀
  have hm := G.toSemigroup.isMildSolution_realOperator z
  rw [targetConservativeGroup_toSemigroup_gen] at hm
  rcases (TauCeti.Semigroups.isMildSolution_iff).mp hm with ⟨hc, hcont, _, hint⟩
  refine (TauCeti.Semigroups.isMildSolution_iff).mpr ⟨hc, ?_, by simp, fun t ht ↦ ?_⟩
  · exact hcont.congr fun s hs ↦
      (DFunLike.congr_fun (G.toSemigroup_realOperator_of_nonneg hs) z).symm
  · obtain ⟨hut, heq⟩ := hint t ht
    have hcongr : ∫ s in Set.Ioc 0 t, G.toSemigroup.realOperator s z =
        ∫ s in Set.Ioc 0 t, G s z :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        DFunLike.congr_fun (G.toSemigroup_realOperator_of_nonneg hs.1.le) z
    have hUt := DFunLike.congr_fun (G.toSemigroup_realOperator_of_nonneg ht) z
    refine ⟨by rwa [← hcongr], ?_⟩
    rw [← hUt, ← heq]; exact congrArg (targetWaveGen c₀ hc₀) (Subtype.ext hcongr.symm)

/-- Uniqueness of classical solutions to the abstract Cauchy problem `Z' = 𝒜 Z` on `[0, ∞)`. -/
theorem isClassicalSolution_targetWaveGen_eq {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsClassicalSolution (targetWaveGen c₀ hc₀) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = targetConservativeGroup c₀ hc₀ t z := by
  rw [← targetConservativeGroup_toSemigroup_gen c₀ hc₀] at hu
  have heq := hu.eq_realOperator ht
  rwa [DFunLike.congr_fun
    ((targetConservativeGroup c₀ hc₀).toSemigroup_realOperator_of_nonneg ht) z] at heq

/-- Uniqueness of mild solutions to the abstract Cauchy problem `Z' = 𝒜 Z` on `[0, ∞)`. -/
theorem isMildSolution_targetWaveGen_eq {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsMildSolution (targetWaveGen c₀ hc₀) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = targetConservativeGroup c₀ hc₀ t z := by
  rw [← targetConservativeGroup_toSemigroup_gen c₀ hc₀] at hu
  have heq := hu.eq_realOperator ht
  rwa [DFunLike.congr_fun
    ((targetConservativeGroup c₀ hc₀).toSemigroup_realOperator_of_nonneg ht) z] at heq

/-- Energy conservation for every classical solution of \eqref{eq:phispring}. -/
theorem isClassicalSolution_targetWaveGen_conserves_energy {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsClassicalSolution (targetWaveGen c₀ hc₀) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖chainVGrad c₀ hc₀ (u t).fst‖ ^ 2 + ‖(u t).snd‖ ^ 2 +
        c₀ * (chainVTrace c₀ hc₀ (u t).fst) ^ 2 =
      ‖chainVGrad c₀ hc₀ z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 + c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2 := by
  rw [isClassicalSolution_targetWaveGen_eq c₀ hc₀ hu ht, energy_targetConservativeGroup]

/-- Energy conservation for every mild solution of \eqref{eq:phispring}. -/
theorem isMildSolution_targetWaveGen_conserves_energy {z : ChainStateSpace c₀ hc₀}
    {u : ℝ → ChainStateSpace c₀ hc₀}
    (hu : TauCeti.Semigroups.IsMildSolution (targetWaveGen c₀ hc₀) z u)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖chainVGrad c₀ hc₀ (u t).fst‖ ^ 2 + ‖(u t).snd‖ ^ 2 +
        c₀ * (chainVTrace c₀ hc₀ (u t).fst) ^ 2 =
      ‖chainVGrad c₀ hc₀ z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 + c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2 := by
  rw [isMildSolution_targetWaveGen_eq c₀ hc₀ hu ht, energy_targetConservativeGroup]

/-- Concrete PDE form of `targetWaveGen` on smooth domain states (`eq:genA`, `eq:phispring`):
for `(u, j w) ∈ D(𝒜)` where `u` represents `φ ∈ C²((0, 1])` with `-(x φ')' ∈ L²(0, 1)`, the tip
condition \eqref{eq:tip} and spring boundary condition \eqref{eq:goalbc} hold automatically, and
`𝒜 (u, j w) = (w, (x φ')')`. -/
theorem targetWaveGen_smooth_eq {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Set.Ioc (0 : ℝ) 1))
    {u w : ChainV c₀ hc₀}
    (hgrad : (chainVGrad c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] fun x ↦ √x * deriv φ x)
    (htrace : chainVTrace c₀ hc₀ u = φ 1)
    {h : L2Chain} (hh : (h : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -deriv (fun t ↦ t * deriv φ t) x)
    (hmem : WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w) ∈ (targetWaveGen c₀ hc₀).domain) :
    Tendsto (fun x ↦ x * deriv φ x) (𝓝[>] 0) (𝓝 0) ∧
      derivWithin φ (Set.Ioc (0 : ℝ) 1) 1 = -c₀ * φ 1 ∧
      targetWaveGen c₀ hc₀ ⟨WithLp.toLp 2 (u, chainVToL2 c₀ hc₀ w), hmem⟩ =
        WithLp.toLp 2 (w, -h) := by
  have hu : chainVToL2 c₀ hc₀ u ∈ (chainStiffnessL c₀ hc₀).domain :=
    ((mem_targetWaveGen_domain_iff c₀ hc₀).mp hmem).1
  obtain ⟨htip, hbc, hL⟩ := chainStiffnessL_smooth_characterization c₀ hc₀ hφ hgrad htrace hh hu
  refine ⟨htip, hbc, ?_⟩
  rw [targetWaveGen_apply_mk c₀ hc₀ hmem, hL]

end TargetGroup

end Papers.arxiv_2609_14947
