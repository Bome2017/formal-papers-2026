module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Xu, "From Weak Nonlinear Perturbation
   to the Homotopy Analysis Method: A Rigorous Derivation and Theoretical Unification",
   arXiv:2604.13063 (v1), https://arxiv.org/abs/2604.13063. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2604_13063.PerturbationFormulation
public import TauCeti.Analysis.Calculus.ParametricFDeriv

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Analytic Continuation and Boundary Compatibility of the Homotopy Path

This module formalizes the differential regularity, Implicit Function Theorem preconditions,
real-analytic continuation criteria, continuity properties, and boundary compatibility of the
homotopy operator `homotopyOp` on real Banach spaces under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_13063.hasFDerivAt_iff_tendsto_norm_div`,
  `Papers.arxiv_2604_13063.homotopyOp_zero_eq_zero_iff`,
  `Papers.arxiv_2604_13063.homotopyOp_one_eq_zero_iff`,
  `Papers.arxiv_2604_13063.contDiff_homotopyOp`,
  `Papers.arxiv_2604_13063.continuousOn_homotopyOp_Icc`,
  `Papers.arxiv_2604_13063.analyticOnNhd_homotopyOp`,
  `Papers.arxiv_2604_13063.analyticOnNhd_homotopyOp_fst`,
  `Papers.arxiv_2604_13063.hasFDerivAt_homotopyOp_snd`,
  `Papers.arxiv_2604_13063.spatialFDeriv_homotopyOp`,
  `Papers.arxiv_2604_13063.continuous_spatialFDeriv_homotopyOp`,
  `Papers.arxiv_2604_13063.spatialFDeriv_homotopyOp_zero`,
  `Papers.arxiv_2604_13063.isInvertible_spatialFDeriv_homotopyOp_zero`: Fréchet, endpoint,
  regularity, and IFT preconditions for `homotopyOp`.
* `Papers.arxiv_2604_13063.exists_local_contDiff_homotopy_curve`,
  `Papers.arxiv_2604_13063.exists_local_analytic_homotopy_curve`: local `C^∞` and real-analytic
  implicit solution curves around `(0, u₀)`.
* `Papers.arxiv_2604_13063.analyticOnNhd_of_continuousOn_zero_locus`,
  `Papers.arxiv_2604_13063.contDiffOn_of_continuousOn_zero_locus`,
  `Papers.arxiv_2604_13063.eqOn_analytic_continuation_of_eventuallyEq`,
  `Papers.arxiv_2604_13063.eqOn_of_continuousOn_zero_locus`,
  `Papers.arxiv_2604_13063.exists_unique_analytic_continuation_on_Icc`: repaired Zeidler-type
  proper nondegenerate global real-analytic continuation criterion on `[0, 1]`.
* `Papers.arxiv_2604_13063.hamAuxResidual`,
  `Papers.arxiv_2604_13063.homotopyOp_eq_zero_iff_fixedPoint`,
  `Papers.arxiv_2604_13063.exists_analytic_homotopy_curve_of_contraction`,
  `Papers.arxiv_2604_13063.exists_contDiff_homotopy_curve_of_contraction`: quantitative HAM
  contraction continuation theorems on real Banach spaces.
* `Papers.arxiv_2604_13063.continuousOn_extended_curve`,
  `Papers.arxiv_2604_13063.extended_curve_eps_delta`,
  `Papers.arxiv_2604_13063.isClosed_homotopy_zero_locus`,
  `Papers.arxiv_2604_13063.continuousOn_of_isClosed_graph_of_isCompact`,
  `Papers.arxiv_2604_13063.boundary_compatibility_tendsto`,
  `Papers.arxiv_2604_13063.isInvertible_spatialFDeriv_homotopyOp_one_iff`,
  `Papers.arxiv_2604_13063.eventually_isInvertible_spatialFDeriv_near_one`: continuity,
  compact closed-graph principle, and boundary compatibility at `ε = 1`.

## Source correspondence

* Section 3.2, Definition 3.2 (1)–(4), IFT (`arXiv:2604.13063v1`):
  `hasFDerivAt_iff_tendsto_norm_div`, `homotopyOp_zero_eq_zero_iff`, `homotopyOp_one_eq_zero_iff`,
  `contDiff_homotopyOp`, `continuousOn_homotopyOp_Icc`, `hasFDerivAt_homotopyOp_snd`,
  `spatialFDeriv_homotopyOp`, `continuous_spatialFDeriv_homotopyOp`,
  `spatialFDeriv_homotopyOp_zero`, `isInvertible_spatialFDeriv_homotopyOp_zero`,
  `exists_local_contDiff_homotopy_curve`, `exists_local_analytic_homotopy_curve`.
* Section 4, Lemma 4.1 (`arXiv:2604.13063v1`): `analyticOnNhd_homotopyOp_fst`,
  `analyticOnNhd_homotopyOp`, `analyticOnNhd_of_continuousOn_zero_locus`,
  `eqOn_analytic_continuation_of_eventuallyEq`, `exists_unique_analytic_continuation_on_Icc`,
  `hamAuxResidual`, `homotopyOp_eq_zero_iff_fixedPoint`,
  `exists_analytic_homotopy_curve_of_contraction`, `exists_contDiff_homotopy_curve_of_contraction`.
* Section 4, Theorem 4.1 & Proposition 4.1 (`arXiv:2604.13063v1`): `continuousOn_extended_curve`,
  `extended_curve_eps_delta`, `isClosed_homotopy_zero_locus`,
  `continuousOn_of_isClosed_graph_of_isCompact`, `boundary_compatibility_tendsto`,
  `isInvertible_spatialFDeriv_homotopyOp_one_iff`, `eventually_isInvertible_spatialFDeriv_near_one`.

## Formalization Notes

* **Section 3.2, Definition 3.2 (`arXiv:2604.13063v1`)**: `C^∞`-smoothness is defined via a
  continuous first Fréchet derivative (`ContDiff ℝ 1`), conflating `C^1` with `C^∞`
  (`exists_contDiff_one_not_contDiff_two`); IFT results require genuine `ContDiff ℝ ∞`.
* **Section 3.2 & Section 4, Lemma 4.1 (`arXiv:2604.13063v1`)**: Global continuation fails under
  slicewise analyticity and smoothness (`exists_analytic_homotopy_no_continuous_curve`,
  `exists_affine_homotopy_singular_at_half`, `exists_smooth_implicit_not_analyticAt`);
  `exists_unique_analytic_continuation_on_Icc` gives the repaired criterion.
* **Section 4, Theorem 4.1 (`arXiv:2604.13063v1`)**: A closed graph of a nonlinear curve does
  not yield continuity (`exists_closed_graph_not_continuousOn_Icc`); compactness
  (`continuousOn_of_isClosed_graph_of_isCompact`) or regularity (`continuousOn_extended_curve`)
  is required.
* **Section 4, Proposition 4.1 (`arXiv:2604.13063v1`)**: Uniqueness of `F u_star = 0` does not
  imply `(fderiv ℝ F u_star).IsInvertible` (`exists_unique_root_not_isInvertible_fderiv`), nor
  does convex combination preserve invertibility (`exists_affine_homotopy_singular_at_half`);
  `eventually_isInvertible_spatialFDeriv_near_one` assumes `(fderiv ℝ F u_star).IsInvertible`.
-/

public section

open Filter Asymptotics
open scoped Topology BoundedContinuousFunction ContDiff NNReal

namespace Papers.arxiv_2604_13063

/-! ### Section 3.2: Fréchet Differentiability, Endpoints, and Homotopy Regularity -/

section FrechetAndEndpoints

/-- Characterization of the Fréchet derivative `HasFDerivAt F D u` on real normed spaces by the
norm-quotient limit `‖F (u + h) - F u - D h‖ / ‖h‖ → 0` as `h → 0`, `h ≠ 0`. -/
theorem hasFDerivAt_iff_tendsto_norm_div {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {u : X} {D : X →L[ℝ] Y} :
    HasFDerivAt F D u ↔
      Tendsto (fun h : X ↦ ‖F (u + h) - F u - D h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]; constructor
  · intro ho; rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isLittleO_iff.mp ho (half_pos hε))
    refine ⟨δ, hδ, fun h hh hdist ↦ ?_⟩
    have hbound : ‖F (u + h) - F u - D h‖ ≤ (ε / 2) * ‖h‖ :=
      hball (by simpa [dist_eq_norm] using hdist)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact ((div_le_iff₀ (norm_pos_iff.mpr hh)).mpr hbound).trans_lt (half_lt_self hε)
  · intro ht; rw [isLittleO_iff]; intro c hc
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht c hc
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun h hh ↦ ?_⟩
    rcases eq_or_ne h 0 with rfl | hne
    · simp
    · have hlt := hball hne (by simpa [dist_eq_norm] using hh)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact ((div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hlt).le

/-- When `L_opt` is injective, `homotopyOp L_opt h H F u₀ (0, u) = 0` holds iff `u = u₀`. -/
theorem homotopyOp_zero_eq_zero_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module (↥Ω →ᵇ ℝ) Y]
    {L_opt : X →L[ℝ] Y} (hL : Function.Injective L_opt)
    (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ u : X) :
    homotopyOp L_opt h H F u₀ (0, u) = 0 ↔ u = u₀ := by
  rw [homotopyOp_zero_left, hL.eq_iff' (map_zero L_opt), sub_eq_zero]

/-- When `h ≠ 0` and `H` is a unit in `↥Ω →ᵇ ℝ`, `homotopyOp L_opt h H F u₀ (1, u) = 0` holds
iff `F u = 0`. -/
theorem homotopyOp_one_eq_zero_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Module (↥Ω →ᵇ ℝ) Y] [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]
    (L_opt : X →L[ℝ] Y) {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H)
    (F : X → Y) (u₀ u : X) : homotopyOp L_opt h H F u₀ (1, u) = 0 ↔ F u = 0 := by
  rw [homotopyOp_one_left, scaled_eq_zero_iff hh hH]

end FrechetAndEndpoints

section HomotopyRegularity

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module (↥Ω →ᵇ ℝ) Y]

private lemma homotopyOp_eq_auxMulCLM [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]
    (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X) :
    homotopyOp L_opt h H F u₀ =
      fun p : ℝ × X ↦ (1 - p.1) • L_opt (p.2 - u₀) + (p.1 * h) • auxMulCLM H (F p.2) := by
  ext p; rw [homotopyOp_apply, auxMulCLM_apply]

/-- For every fixed `u : X`, the `ε`-slice `ε ↦ homotopyOp L_opt h H F u₀ (ε, u)` is real-analytic
on all of `ℝ`, without any regularity hypotheses on `F`. -/
theorem analyticOnNhd_homotopyOp_fst
    (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ u : X) :
    AnalyticOnNhd ℝ (fun ε ↦ homotopyOp L_opt h H F u₀ (ε, u)) Set.univ := fun _ _ ↦ by
  rw [show (fun t : ℝ ↦ homotopyOp L_opt h H F u₀ (t, u)) =
      fun t : ℝ ↦ (1 - t) • L_opt (u - u₀) + (t * h) • (H • F u) from
    funext fun t ↦ homotopyOp_apply L_opt h H F u₀ (t, u)]
  exact ((analyticAt_const.sub analyticAt_id).smul analyticAt_const).add
    ((analyticAt_id.mul analyticAt_const).smul analyticAt_const)

variable [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]

/-- If `F` is `C^m`-smooth on an open set `O` (for any `m : ℕ∞ω`), then `homotopyOp L_opt h H F u₀`
is `C^m`-smooth on `Set.univ ×ˢ O`. -/
theorem contDiffOn_homotopyOp_on {m : ℕ∞ω} {O : Set X}
    (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y}
    (hF : ContDiffOn ℝ m F O) (u₀ : X) :
    ContDiffOn ℝ m (homotopyOp L_opt h H F u₀) (Set.univ ×ˢ O) := by
  rw [homotopyOp_eq_auxMulCLM]
  exact ((contDiffOn_const.sub contDiff_fst.contDiffOn).smul
    (L_opt.contDiff.comp_contDiffOn (contDiff_snd.contDiffOn.sub contDiffOn_const))).add
    ((contDiff_fst.contDiffOn.mul contDiffOn_const).smul
      ((auxMulCLM H).contDiff.comp_contDiffOn (hF.comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2)))

/-- If `F : X → Y` is `C^∞`-smooth, then `homotopyOp L_opt h H F u₀` is jointly `C^∞`-smooth. -/
theorem contDiff_homotopyOp (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y}
    (hF : ContDiff ℝ ∞ F) (u₀ : X) : ContDiff ℝ ∞ (homotopyOp L_opt h H F u₀) := by
  rw [← contDiffOn_univ, ← Set.univ_prod_univ]
  exact contDiffOn_homotopyOp_on L_opt h H hF.contDiffOn u₀

/-- If `F : X → Y` is continuous, then `homotopyOp L_opt h H F u₀` is continuous on
`Set.Icc (0 : ℝ) 1 ×ˢ Set.univ`. -/
theorem continuousOn_homotopyOp_Icc (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y}
    (hF : Continuous F) (u₀ : X) :
    ContinuousOn (homotopyOp L_opt h H F u₀) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  rw [homotopyOp_eq_auxMulCLM]
  exact (((continuous_const.sub continuous_fst).smul
    (L_opt.continuous.comp (continuous_snd.sub continuous_const))).add
    ((continuous_fst.mul continuous_const).smul
      ((auxMulCLM H).continuous.comp (hF.comp continuous_snd)))).continuousOn

/-- If `F` is real-analytic on a set `O`, then `homotopyOp L_opt h H F u₀` is jointly real-analytic
on `Set.univ ×ˢ O`. -/
theorem analyticOnNhd_homotopyOp_on {O : Set X}
    (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y}
    (hF : AnalyticOnNhd ℝ F O) (u₀ : X) :
    AnalyticOnNhd ℝ (homotopyOp L_opt h H F u₀) (Set.univ ×ˢ O) := fun p hp ↦ by
  rw [homotopyOp_eq_auxMulCLM]
  exact ((analyticAt_const.sub analyticAt_fst).smul
    ((L_opt.analyticAt _).comp (analyticAt_snd.sub analyticAt_const))).add
    ((analyticAt_fst.mul analyticAt_const).smul
      ((auxMulCLM H).analyticAt _ |>.comp ((hF p.2 hp.2).comp analyticAt_snd)))

/-- If `F` is everywhere real-analytic on `X`, then `homotopyOp L_opt h H F u₀` is jointly
real-analytic everywhere on `ℝ × X`. -/
theorem analyticOnNhd_homotopyOp (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y}
    (hF : AnalyticOnNhd ℝ F Set.univ) (u₀ : X) :
    AnalyticOnNhd ℝ (homotopyOp L_opt h H F u₀) Set.univ := by
  rw [← Set.univ_prod_univ]; exact analyticOnNhd_homotopyOp_on L_opt h H hF u₀

/-- Partial Fréchet derivative of `homotopyOp L_opt h H F u₀` in the spatial variable `u` at
fixed `ε`. -/
theorem hasFDerivAt_homotopyOp_snd (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y}
    (u₀ : X) (ε : ℝ) {u : X} (hF : DifferentiableAt ℝ F u) :
    HasFDerivAt (fun v ↦ homotopyOp L_opt h H F u₀ (ε, v))
      ((1 - ε) • L_opt + (ε * h) • ((auxMulCLM H).comp (fderiv ℝ F u))) u := by
  rw [show (fun v ↦ homotopyOp L_opt h H F u₀ (ε, v)) =
      fun v ↦ (1 - ε) • L_opt (v - u₀) + (ε * h) • auxMulCLM H (F v) from
    funext fun v ↦ by rw [homotopyOp_apply, auxMulCLM_apply]]
  have h1 : HasFDerivAt (fun v ↦ (1 - ε) • L_opt (v - u₀)) ((1 - ε) • L_opt) u := by
    convert ((L_opt.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const u₀)).const_smul (1 - ε))
      using 1
    · ext v; simp [map_sub]
    · simp
  exact h1.add (((auxMulCLM H).hasFDerivAt.comp u hF.hasFDerivAt).const_smul (ε * h))

/-- Joint Fréchet differentiability of `homotopyOp L_opt h H F u₀` at `(ε, u)` whenever `F` is
differentiable at `u`. -/
theorem differentiableAt_homotopyOp (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y}
    (u₀ : X) (ε : ℝ) {u : X} (hF : DifferentiableAt ℝ F u) :
    DifferentiableAt ℝ (homotopyOp L_opt h H F u₀) (ε, u) := by
  rw [homotopyOp_eq_auxMulCLM]
  exact ((differentiableAt_const 1 |>.sub differentiableAt_fst).smul
    (L_opt.differentiableAt.comp (ε, u) (differentiableAt_snd.sub_const u₀))).add
    ((differentiableAt_fst.mul_const h).smul
      ((auxMulCLM H).differentiableAt.comp (ε, u) (hF.comp (ε, u) differentiableAt_snd)))

/-- Explicit formula for the spatial Fréchet derivative `spatialFDeriv` of `homotopyOp`. -/
theorem spatialFDeriv_homotopyOp (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y}
    (u₀ : X) (ε : ℝ) {u : X} (hF : DifferentiableAt ℝ F u) :
    spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u ε =
      (1 - ε) • L_opt + (ε * h) • ((auxMulCLM H).comp (fderiv ℝ F u)) := by
  rw [← fderiv_timeSlice (differentiableAt_homotopyOp L_opt h H u₀ ε hF),
    (hasFDerivAt_homotopyOp_snd L_opt h H u₀ ε hF).fderiv]

/-- Continuity of the spatial Fréchet derivative `(ε, u) ↦ spatialFDeriv (homotopyOp ...) u ε`
when `F` is `C^1`. -/
theorem continuous_spatialFDeriv_homotopyOp (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    {F : X → Y} (hF : ContDiff ℝ 1 F) (u₀ : X) :
    Continuous (fun p : ℝ × X ↦ spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) p.2 p.1) := by
  rw [show (fun p : ℝ × X ↦ spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) p.2 p.1) =
      fun p : ℝ × X ↦ (1 - p.1) • L_opt + (p.1 * h) • ((auxMulCLM H).comp (fderiv ℝ F p.2)) from
    funext fun p ↦ spatialFDeriv_homotopyOp L_opt h H u₀ p.1
      ((hF.differentiable one_ne_zero).differentiableAt)]
  have hcomp : Continuous (fun x : X ↦ (auxMulCLM (Y := Y) H).comp (fderiv ℝ F x)) :=
    ((ContinuousLinearMap.compL ℝ X Y Y (auxMulCLM H)).continuous).comp
      (hF.continuous_fderiv one_ne_zero)
  exact ((continuous_const.sub continuous_fst).smul continuous_const).add
    ((continuous_fst.mul continuous_const).smul (hcomp.comp continuous_snd))

/-- At `ε = 0`, the spatial Fréchet derivative of `homotopyOp` reduces to `L_opt`. -/
theorem spatialFDeriv_homotopyOp_zero (L_opt : X →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y}
    (u₀ : X) (hF : DifferentiableAt ℝ F u₀) :
    spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u₀ 0 = L_opt := by
  rw [spatialFDeriv_homotopyOp L_opt h H u₀ 0 hF]; simp

/-- At `(0, u₀)`, if `L_opt` is invertible and `F` is differentiable at `u₀`, then the spatial
Fréchet derivative of `homotopyOp` is invertible. -/
theorem isInvertible_spatialFDeriv_homotopyOp_zero {L_opt : X →L[ℝ] Y} (hL : L_opt.IsInvertible)
    (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y} (u₀ : X) (hF : DifferentiableAt ℝ F u₀) :
    (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u₀ 0).IsInvertible := by
  rwa [spatialFDeriv_homotopyOp_zero L_opt h H u₀ hF]

end HomotopyRegularity

section LocalIFT

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Module (↥Ω →ᵇ ℝ) Y] [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]

/-- Local Banach-space `C^∞` Implicit Function Theorem at `(0, u₀)` for `homotopyOp`. -/
theorem exists_local_contDiff_homotopy_curve {L_opt : X →L[ℝ] Y} (hL : L_opt.IsInvertible)
    (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y} (hF : ContDiff ℝ ∞ F) (u₀ : X) :
    ∃ W₀ : Set ℝ, ∃ u_loc : ℝ → X,
      IsOpen W₀ ∧ (0 : ℝ) ∈ W₀ ∧ ContDiffOn ℝ ∞ u_loc W₀ ∧ u_loc 0 = u₀ ∧
      (∀ ε ∈ W₀, homotopyOp L_opt h H F u₀ (ε, u_loc ε) = 0) ∧
      ∀ᶠ p : ℝ × X in 𝓝 (0, u₀), homotopyOp L_opt h H F u₀ p = 0 ↔ u_loc p.1 = p.2 := by
  let G := homotopyOp L_opt h H F u₀
  have hG : ContDiff ℝ ∞ G := contDiff_homotopyOp L_opt h H hF u₀
  have hG0 : G (0, u₀) = 0 := homotopyOp_zero_u0 L_opt h H F u₀
  have hi : (fderiv ℝ G (0, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ X).IsInvertible := by
    rw [← spatialFDeriv_def]
    exact isInvertible_spatialFDeriv_homotopyOp_zero hL h H u₀
      ((hF.differentiable (by simp)).differentiableAt)
  obtain ⟨U, hU_open, h0U, hU_cd⟩ := hG.contDiffOn.exists_isOpen_contDiffOn_implicitFunction
    isOpen_univ (Set.mem_univ (0, u₀)) (by simp) hi
  let cdf := hG.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (0, u₀)))
  let u_loc := cdf.implicitFunction (by simp) hi
  have hev_apply : ∀ᶠ ε in 𝓝 (0 : ℝ), G (ε, u_loc ε) = 0 := by
    have h1 := cdf.eventually_apply_implicitFunction (by simp) hi; rwa [hG0] at h1
  obtain ⟨V, hV_eq, hV_open, h0V⟩ := eventually_nhds_iff.mp hev_apply
  refine ⟨U ∩ V, u_loc, hU_open.inter hV_open, ⟨h0U, h0V⟩, hU_cd.mono Set.inter_subset_left,
    cdf.implicitFunction_apply_self (by simp) hi, fun ε hε ↦ hV_eq ε hε.2, ?_⟩
  have h_iff := cdf.eventually_apply_eq_iff_implicitFunction (by simp) hi; rwa [hG0] at h_iff

/-- Local Banach-space real-analytic Implicit Function Theorem at `(0, u₀)` for `homotopyOp`,
assuming only real-analyticity of `F` at `u₀`. -/
theorem exists_local_analytic_homotopy_curve {L_opt : X →L[ℝ] Y} (hL : L_opt.IsInvertible)
    (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y} {u₀ : X} (hF : AnalyticAt ℝ F u₀) :
    ∃ W₀ : Set ℝ, ∃ u_loc : ℝ → X,
      IsOpen W₀ ∧ (0 : ℝ) ∈ W₀ ∧ AnalyticOnNhd ℝ u_loc W₀ ∧ u_loc 0 = u₀ ∧
      (∀ ε ∈ W₀, homotopyOp L_opt h H F u₀ (ε, u_loc ε) = 0) ∧
      ∀ᶠ p : ℝ × X in 𝓝 (0, u₀), homotopyOp L_opt h H F u₀ p = 0 ↔ u_loc p.1 = p.2 := by
  let G := homotopyOp L_opt h H F u₀
  have hG0 : G (0, u₀) = 0 := homotopyOp_zero_u0 L_opt h H F u₀
  have hG_ana : AnalyticAt ℝ G (0, u₀) := by
    rw [show G = fun q : ℝ × X ↦ (1 - q.1) • L_opt (q.2 - u₀) +
        (q.1 * h) • auxMulCLM H (F q.2) from homotopyOp_eq_auxMulCLM L_opt h H F u₀]
    exact ((analyticAt_const.sub analyticAt_fst).smul
      ((L_opt.analyticAt _).comp (analyticAt_snd.sub analyticAt_const))).add
      ((analyticAt_fst.mul analyticAt_const).smul
        ((auxMulCLM H).analyticAt _ |>.comp (hF.comp analyticAt_snd)))
  let df := hG_ana.hasStrictFDerivAt
  have hi : (fderiv ℝ G (0, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ X).IsInvertible := by
    rw [← spatialFDeriv_def]
    exact isInvertible_spatialFDeriv_homotopyOp_zero hL h H u₀ hF.differentiableAt
  let u_loc : ℝ → X := fun ε ↦ df.jointImplicitFunctionOfProdDomain hi (ε, 0)
  have hu_ana0 : AnalyticAt ℝ u_loc 0 := by
    have hjoint := df.analyticAt_jointImplicitFunctionOfProdDomain hi hG_ana
    rw [hG0] at hjoint
    exact hjoint.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hev_ana : ∀ᶠ ε in 𝓝 (0 : ℝ), AnalyticAt ℝ u_loc ε :=
    (isOpen_analyticAt ℝ u_loc).mem_nhds hu_ana0
  have hev_apply : ∀ᶠ ε in 𝓝 (0 : ℝ), G (ε, u_loc ε) = 0 := by
    have h1 := df.eventually_apply_jointImplicitFunctionOfProdDomain hi
    rw [hG0] at h1
    simpa [u_loc] using (continuousAt_id.prodMk continuousAt_const).eventually h1
  obtain ⟨W₀, hW₀_sub, hW₀_open, h0W₀⟩ := eventually_nhds_iff.mp (hev_ana.and hev_apply)
  refine ⟨W₀, u_loc, hW₀_open, h0W₀, fun ε hε ↦ (hW₀_sub ε hε).1,
    by simpa [u_loc, hG0] using df.jointImplicitFunctionOfProdDomain_apply_self hi,
    fun ε hε ↦ (hW₀_sub ε hε).2, ?_⟩
  have hev_iff := df.eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain hi
  rw [hG0] at hev_iff
  simpa only [u_loc, G, id_eq] using
    (continuousAt_id.prodMk continuousAt_const).eventually hev_iff

end LocalIFT

/-! ### Section 4, Lemma 4.1: Repaired Real-Analytic Continuation and Contraction Paths -/

section AnalyticContinuation

/-- Identity-principle uniqueness: two real-analytic curves on a preconnected set `U` containing
`0` that agree on a neighborhood of `0` agree everywhere on `U`. -/
theorem eqOn_analytic_continuation_of_eventuallyEq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set ℝ} (hU : IsPreconnected U) (h0 : (0 : ℝ) ∈ U) {u₁ u₂ : ℝ → X}
    (hu₁ : AnalyticOnNhd ℝ u₁ U) (hu₂ : AnalyticOnNhd ℝ u₂ U) (hev : u₁ =ᶠ[𝓝 0] u₂) :
    Set.EqOn u₁ u₂ U :=
  hu₁.eqOn_of_preconnected_of_eventuallyEq hu₂ hU h0 hev

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private lemma exists_local_analytic_zero_locus {U : Set ℝ} {O : Set X}
    (hU : IsOpen U) (hO : IsOpen O) {G : ℝ × X → Y} (hG : AnalyticOnNhd ℝ G (U ×ˢ O))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ U) {y₀ : X} (hy₀ : y₀ ∈ O) (hG0 : G (ε₀, y₀) = 0)
    (hreg : (spatialFDeriv (𝕜 := ℝ) G y₀ ε₀).IsInvertible) :
    ∃ r > 0, ∃ δ > 0, ∃ φ : ℝ → X,
      Metric.ball ε₀ r ⊆ U ∧ Metric.ball y₀ δ ⊆ O ∧ AnalyticOnNhd ℝ φ (Metric.ball ε₀ r) ∧
      φ ε₀ = y₀ ∧ (∀ ε ∈ Metric.ball ε₀ r, φ ε ∈ O ∧ G (ε, φ ε) = 0) ∧
      ∀ ε ∈ Metric.ball ε₀ r, ∀ z ∈ Metric.ball y₀ δ, G (ε, z) = 0 ↔ φ ε = z := by
  have hG_at : AnalyticAt ℝ G (ε₀, y₀) := hG (ε₀, y₀) ⟨hε₀, hy₀⟩
  let df := hG_at.hasStrictFDerivAt
  have hi : (fderiv ℝ G (ε₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ X).IsInvertible := by
    rwa [← spatialFDeriv_def]
  let φ : ℝ → X := fun ε ↦ df.jointImplicitFunctionOfProdDomain hi (ε, 0)
  have hφ_at : AnalyticAt ℝ φ ε₀ := by
    have hj := df.analyticAt_jointImplicitFunctionOfProdDomain hi hG_at
    rw [hG0] at hj; exact hj.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hφ0 : φ ε₀ = y₀ := by
    simpa [φ, hG0] using df.jointImplicitFunctionOfProdDomain_apply_self hi
  have hev_U : ∀ᶠ ε in 𝓝 ε₀, ε ∈ U := hU.mem_nhds hε₀
  have hev_ana : ∀ᶠ ε in 𝓝 ε₀, AnalyticAt ℝ φ ε := (isOpen_analyticAt ℝ φ).mem_nhds hφ_at
  have hev_O : ∀ᶠ ε in 𝓝 ε₀, φ ε ∈ O :=
    hφ_at.continuousAt.eventually_mem (by rw [hφ0]; exact hO.mem_nhds hy₀)
  have hev_G : ∀ᶠ ε in 𝓝 ε₀, G (ε, φ ε) = 0 := by
    have h1 := df.eventually_apply_jointImplicitFunctionOfProdDomain hi
    rw [hG0] at h1
    simpa [φ] using (continuousAt_id.prodMk continuousAt_const).eventually h1
  have hev_iff : ∀ᶠ p : ℝ × X in 𝓝 (ε₀, y₀), G p = 0 ↔ φ p.1 = p.2 := by
    have h1 := df.eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain hi
    rw [hG0] at h1
    simpa [φ] using (continuousAt_id.prodMk continuousAt_const).eventually h1
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hev_U.and (hev_ana.and (hev_O.and hev_G)))
  obtain ⟨ρ, hρ, hball₂⟩ := Metric.mem_nhds_iff.mp
    (hev_iff.and (continuousAt_snd.eventually_mem (hO.mem_nhds hy₀)))
  refine ⟨min r₁ ρ, lt_min hr₁ hρ, ρ, hρ, φ,
    fun ε hε ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hε)).1,
    fun z hz ↦ (hball₂ (show ((ε₀, z) : ℝ × X) ∈ Metric.ball (ε₀, y₀) ρ by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa using hρ)
        (Metric.mem_ball.mp hz))).2,
    fun ε hε ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hε)).2.1, hφ0,
    fun ε hε ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hε)).2.2, fun ε hε z hz ↦ ?_⟩
  have hmem : (ε, z) ∈ Metric.ball (ε₀, y₀) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hε) (min_le_right _ _)) (Metric.mem_ball.mp hz)
  exact (hball₂ hmem).1

/-- Any continuous branch `u : U → O` of zeros of a jointly real-analytic operator `G` along
which `spatialFDeriv (𝕜 := ℝ) G (u ε) ε` is everywhere invertible is real-analytic on `U`. -/
theorem analyticOnNhd_of_continuousOn_zero_locus {U : Set ℝ} (hU : IsOpen U) {O : Set X}
    (hO : IsOpen O) {G : ℝ × X → Y} (hG : AnalyticOnNhd ℝ G (U ×ˢ O)) {u : ℝ → X}
    (hu_cont : ContinuousOn u U) (hu_mem : ∀ ε ∈ U, u ε ∈ O) (hu_zero : ∀ ε ∈ U, G (ε, u ε) = 0)
    (hu_reg : ∀ ε ∈ U, (spatialFDeriv (𝕜 := ℝ) G (u ε) ε).IsInvertible) :
    AnalyticOnNhd ℝ u U := fun ε₀ hε₀ ↦ by
  obtain ⟨r, hr, δ, hδ, φ, -, -, hφ_ana, -, -, hφ_iff⟩ :=
    exists_local_analytic_zero_locus hU hO hG hε₀ (hu_mem ε₀ hε₀) (hu_zero ε₀ hε₀) (hu_reg ε₀ hε₀)
  have hev : u =ᶠ[𝓝 ε₀] φ := by
    filter_upwards [Metric.ball_mem_nhds ε₀ hr,
      (hu_cont.continuousAt (hU.mem_nhds hε₀)).eventually_mem (Metric.ball_mem_nhds (u ε₀) hδ),
      hU.mem_nhds hε₀] with ε h1 h2 h3
    exact ((hφ_iff ε h1 (u ε) h2).mp (hu_zero ε h3)).symm
  exact (hφ_ana ε₀ (Metric.mem_ball_self hr)).congr hev.symm

/-- Any continuous branch `u : U → O` of zeros of a `C^n`-smooth operator `G` (`n ≠ 0`) along
which `spatialFDeriv (𝕜 := ℝ) G (u ε) ε` is everywhere invertible is `C^n`-smooth on `U`. -/
theorem contDiffOn_of_continuousOn_zero_locus {m : ℕ∞ω} (hm : m ≠ 0)
    {U : Set ℝ} (hU : IsOpen U) {O : Set X} (hO : IsOpen O) {G : ℝ × X → Y}
    (hG : ContDiffOn ℝ m G (U ×ˢ O)) {u : ℝ → X} (hu_cont : ContinuousOn u U)
    (hu_mem : ∀ ε ∈ U, u ε ∈ O) (hu_zero : ∀ ε ∈ U, G (ε, u ε) = 0)
    (hu_reg : ∀ ε ∈ U, (spatialFDeriv (𝕜 := ℝ) G (u ε) ε).IsInvertible) :
    ContDiffOn ℝ m u U := fun ε₀ hε₀ ↦ by
  have hG_at : ContDiffAt ℝ m G (ε₀, u ε₀) :=
    hG.contDiffAt ((hU.prod hO).mem_nhds ⟨hε₀, hu_mem ε₀ hε₀⟩)
  have hi : (fderiv ℝ G (ε₀, u ε₀) ∘L ContinuousLinearMap.inr ℝ ℝ X).IsInvertible := by
    rw [← spatialFDeriv_def]; exact hu_reg ε₀ hε₀
  have hev_iff := hG_at.eventually_apply_eq_iff_implicitFunction hm hi
  rw [hu_zero ε₀ hε₀] at hev_iff
  have hev : u =ᶠ[𝓝 ε₀] hG_at.implicitFunction hm hi := by
    have hprod : Tendsto (fun ε ↦ (ε, u ε)) (𝓝 ε₀) (𝓝 (ε₀, u ε₀)) :=
      continuousAt_id.prodMk (hu_cont.continuousAt (hU.mem_nhds hε₀))
    filter_upwards [hU.mem_nhds hε₀, hprod.eventually hev_iff] with ε hεU hε_iff
    exact (hε_iff.mp (hu_zero ε hεU)).symm
  exact ((hG_at.contDiffAt_implicitFunction hm hi).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Global uniqueness on `[0, T]` among continuous branches of zeros of `G` when `spatialFDeriv`
is invertible along the zero locus in `[0, T] ×ˢ O`. -/
theorem eqOn_of_continuousOn_zero_locus {U : Set ℝ} (hU : IsOpen U) {O : Set X} (hO : IsOpen O)
    {G : ℝ × X → Y} (hG : AnalyticOnNhd ℝ G (U ×ˢ O)) {T : ℝ} (hT0 : 0 ≤ T)
    (hIT : Set.Icc (0 : ℝ) T ⊆ U)
    (hreg : ∀ ε ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ O, G (ε, y) = 0 →
      (spatialFDeriv (𝕜 := ℝ) G y ε).IsInvertible)
    {u₁ u₂ : ℝ → X} (hu₁_cont : ContinuousOn u₁ (Set.Icc 0 T))
    (hu₂_cont : ContinuousOn u₂ (Set.Icc 0 T)) (hu_eq0 : u₁ 0 = u₂ 0)
    (hu₁_zero : ∀ ε ∈ Set.Icc 0 T, u₁ ε ∈ O ∧ G (ε, u₁ ε) = 0)
    (hu₂_zero : ∀ ε ∈ Set.Icc 0 T, u₂ ε ∈ O ∧ G (ε, u₂ ε) = 0) :
    Set.EqOn u₁ u₂ (Set.Icc 0 T) := by
  let A : Set (Set.Icc (0 : ℝ) T) := {t | u₁ t.1 = u₂ t.1}
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, Set.left_mem_Icc.mpr hT0⟩⟩
  have : PreconnectedSpace (Set.Icc (0 : ℝ) T) :=
    Subtype.preconnectedSpace (convex_Icc (0 : ℝ) T).isPreconnected
  have hA_closed : IsClosed A :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hu₁_cont)
      (continuousOn_iff_continuous_domRestrict.mp hu₂_cont)
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]; intro t ht
    obtain ⟨htO, htG⟩ := hu₁_zero t.1 t.2
    obtain ⟨r, hr, δ, hδ, φ, -, -, -, -, -, hφ_iff⟩ := exists_local_analytic_zero_locus
      hU hO hG (hIT t.2) htO htG (hreg t.1 t.2 (u₁ t.1) htO htG)
    have h1_at : ContinuousAt (fun s : Set.Icc (0 : ℝ) T ↦ u₁ s.1) t :=
      (continuousOn_iff_continuous_domRestrict.mp hu₁_cont).continuousAt
    have h2_at : ContinuousAt (fun s : Set.Icc (0 : ℝ) T ↦ u₂ s.1) t :=
      (continuousOn_iff_continuous_domRestrict.mp hu₂_cont).continuousAt
    have hev2 : ∀ᶠ s : Set.Icc (0 : ℝ) T in 𝓝 t, u₂ s.1 ∈ Metric.ball (u₁ t.1) δ := by
      rw [show u₁ t.1 = u₂ t.1 from ht]
      exact h2_at.eventually_mem (Metric.ball_mem_nhds (u₂ t.1) hδ)
    obtain ⟨V, hV_sub, hV_open, htV⟩ := eventually_nhds_iff.mp
      ((continuous_subtype_val.continuousAt.eventually_mem (Metric.ball_mem_nhds t.1 hr)).and
        ((h1_at.eventually_mem (Metric.ball_mem_nhds (u₁ t.1) hδ)).and hev2))
    refine ⟨V, fun s hs ↦ ?_, hV_open, htV⟩
    obtain ⟨hs_r, hs1, hs2⟩ := hV_sub s hs
    exact ((hφ_iff s.1 hs_r (u₁ s.1) hs1).mp (hu₁_zero s.1 s.2).2).symm.trans
      ((hφ_iff s.1 hs_r (u₂ s.1) hs2).mp (hu₂_zero s.1 s.2).2)
  have hA_univ : A = Set.univ :=
    IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨⟨0, Set.left_mem_Icc.mpr hT0⟩, hu_eq0⟩
  intro ε hε
  have hmem : (⟨ε, hε⟩ : Set.Icc (0 : ℝ) T) ∈ A := by rw [hA_univ]; trivial
  exact hmem

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma continuousOn_Icc_ite {t₀ T : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    {u₁ u₂ : ℝ → X} (h₁ : ContinuousOn u₁ (Set.Icc 0 t₀))
    (h₂ : ContinuousOn u₂ (Set.Icc t₀ T)) (heq : u₁ t₀ = u₂ t₀) :
    ContinuousOn (fun ε ↦ if ε ≤ t₀ then u₁ ε else u₂ ε) (Set.Icc 0 T) := by
  rw [(Set.Icc_union_Icc_eq_Icc ht₀0 ht₀T).symm]
  refine ContinuousOn.union_of_isClosed (h₁.congr fun ε hε ↦ by simp [hε.2])
    (h₂.congr fun ε hε ↦ ?_) isClosed_Icc isClosed_Icc
  rcases eq_or_lt_of_le hε.1 with rfl | hlt
  · simp [heq]
  · simp [not_le.mpr hlt]

/-- Repaired global real-analytic continuation criterion on `[0, 1]`: if `G` is jointly
real-analytic on `U ×ˢ O` (`[0, 1] ⊆ U`, `u₀ ∈ O`), `G (0, u₀) = 0`, `spatialFDeriv G u ε` is
invertible at every zero `(ε, u) ∈ [0, 1] ×ˢ O`, and the zero locus over `[0, 1]` in `O` is
compact, then there exist an open neighborhood `W` of `[0, 1]` inside `U` and a real-analytic
curve `u : ℝ → X` on `W` solving `G (ε, u ε) = 0` with `u 0 = u₀`, and `u` is the unique
continuous solution on `[0, 1]`. -/
theorem exists_unique_analytic_continuation_on_Icc
    {U : Set ℝ} (hU : IsOpen U) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ U)
    {O : Set X} (hO : IsOpen O) {u₀ : X} (hu₀O : u₀ ∈ O)
    {G : ℝ × X → Y} (hG : AnalyticOnNhd ℝ G (U ×ˢ O)) (hG0 : G (0, u₀) = 0)
    (hreg : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ O, G (ε, u) = 0 →
      (spatialFDeriv (𝕜 := ℝ) G u ε).IsInvertible)
    (hcomp : IsCompact {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ O ∧ G p = 0}) :
    ∃ u : ℝ → X, ∃ W : Set ℝ,
      IsOpen W ∧ Set.Icc (0 : ℝ) 1 ⊆ W ∧ W ⊆ U ∧ AnalyticOnNhd ℝ u W ∧
      u 0 = u₀ ∧ (∀ ε ∈ W, u ε ∈ O ∧ G (ε, u ε) = 0) ∧
      (∀ v : ℝ → X, ContinuousOn v (Set.Icc (0 : ℝ) 1) → v 0 = u₀ →
        (∀ ε ∈ Set.Icc (0 : ℝ) 1, v ε ∈ O ∧ G (ε, v ε) = 0) →
          Set.EqOn v u (Set.Icc (0 : ℝ) 1)) := by
  let S : Set (Set.Icc (0 : ℝ) 1) :=
    {T | ∃ u : ℝ → X, ContinuousOn u (Set.Icc 0 T.1) ∧ u 0 = u₀ ∧
      ∀ ε ∈ Set.Icc 0 T.1, u ε ∈ O ∧ G (ε, u ε) = 0}
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
  have hS0 : (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ S :=
    ⟨fun _ ↦ u₀, continuousOn_const, rfl, fun ε hε ↦ by
      obtain rfl : ε = 0 := le_antisymm hε.2 hε.1; exact ⟨hu₀O, hG0⟩⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]; intro T ⟨u, hu_cont, hu0, hu_zero⟩
    obtain ⟨hTO, hTG⟩ := hu_zero T.1 (Set.right_mem_Icc.mpr T.2.1)
    obtain ⟨r, hr, -, -, φ, -, -, hφ_ana, hφT, hφ_zero, -⟩ := exists_local_analytic_zero_locus
      hU hO hG (hIcc T.2) hTO hTG (hreg T.1 T.2 (u T.1) hTO hTG)
    refine ⟨{T' : Set.Icc (0 : ℝ) 1 | T'.1 ∈ Metric.ball T.1 r}, fun T' hT' ↦ ?_,
      (Metric.isOpen_ball.preimage continuous_subtype_val), by simpa using hr⟩
    rcases le_or_gt T'.1 T.1 with hle | hgt
    · exact ⟨u, hu_cont.mono (Set.Icc_subset_Icc_right hle), hu0,
        fun ε hε ↦ hu_zero ε (Set.Icc_subset_Icc_right hle hε)⟩
    · have hsub_ball : Set.Icc T.1 T'.1 ⊆ Metric.ball T.1 r := fun ε hε ↦ by
        have hT'mem : T'.1 ∈ Metric.ball T.1 r := hT'
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hT'mem
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hε.1)]; linarith [hε.2]
      refine ⟨fun ε ↦ if ε ≤ T.1 then u ε else φ ε,
        continuousOn_Icc_ite T.2.1 hgt.le hu_cont (hφ_ana.continuousOn.mono hsub_ball) hφT.symm,
        by simp [T.2.1, hu0], fun ε hε ↦ ?_⟩
      dsimp only; split_ifs with hεT
      · exact hu_zero ε ⟨hε.1, hεT⟩
      · exact hφ_zero ε (hsub_ball ⟨(not_le.mp hεT).le, hε.2⟩)
  have hS_closed : IsClosed S := IsSeqClosed.isClosed fun T_seq T_lim hT_mem hT_tend ↦ by
    rcases le_or_gt T_lim.1 0 with hT_le | _
    · rwa [show T_lim = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ from
        Subtype.ext (le_antisymm hT_le T_lim.2.1)]
    · by_cases hex : ∃ m : ℕ, T_lim.1 ≤ (T_seq m).1
      · obtain ⟨m, hm⟩ := hex; obtain ⟨u_m, hu_m_cont, hu_m0, hu_m_zero⟩ := hT_mem m
        exact ⟨u_m, hu_m_cont.mono (Set.Icc_subset_Icc_right hm), hu_m0,
          fun ε hε ↦ hu_m_zero ε (Set.Icc_subset_Icc_right hm hε)⟩
      · push Not at hex; choose u_seq hu_cont hu_0 hu_zero using hT_mem
        let p_seq : ℕ → ℝ × X := fun m ↦ ((T_seq m).1, u_seq m (T_seq m).1)
        obtain ⟨p_star, hp_star_mem, sub_seq, hsub_strict, hsub_tend⟩ := hcomp.tendsto_subseq
          fun m ↦ by
            have hm := hu_zero m (T_seq m).1 (Set.right_mem_Icc.mpr (T_seq m).2.1)
            exact ⟨(T_seq m).2, hm.1, hm.2⟩
        have hfst_eq : p_star.1 = T_lim.1 := tendsto_nhds_unique
          (continuous_fst.continuousAt.tendsto.comp hsub_tend)
          ((continuous_subtype_val.continuousAt.tendsto.comp hT_tend).comp
            hsub_strict.tendsto_atTop)
        have hpG : G (T_lim.1, p_star.2) = 0 := by
          have h := hp_star_mem.2.2; rwa [← Prod.eta p_star, hfst_eq] at h
        obtain ⟨r, hr, δ, hδ, ψ, -, -, hψ_ana, -, hψ_zero, hψ_iff⟩ :=
          exists_local_analytic_zero_locus hU hO hG (hIcc T_lim.2) hp_star_mem.2.1 hpG
            (hreg T_lim.1 T_lim.2 p_star.2 hp_star_mem.2.1 hpG)
        have htend_k : Tendsto (fun k ↦ p_seq (sub_seq k)) atTop (𝓝 (T_lim.1, p_star.2)) := by
          rw [show (T_lim.1, p_star.2) = p_star from Prod.ext hfst_eq.symm rfl]; exact hsub_tend
        obtain ⟨k, hk_ball, hku_ball⟩ :=
          ((continuous_fst.continuousAt.tendsto.comp htend_k |>.eventually
            (Metric.ball_mem_nhds T_lim.1 hr)).and
            (continuous_snd.continuousAt.tendsto.comp htend_k |>.eventually
              (Metric.ball_mem_nhds p_star.2 hδ))).exists
        let m := sub_seq k; let t₀ := (T_seq m).1; have ht₀0 : 0 ≤ t₀ := (T_seq m).2.1
        have hk_ball' : t₀ ∈ Metric.ball T_lim.1 r := hk_ball
        have ht₀_lt : t₀ < T_lim.1 := hex m
        have ht₀_match : ψ t₀ = u_seq m t₀ := (hψ_iff t₀ hk_ball' (u_seq m t₀) hku_ball).mp
          (hu_zero m t₀ (Set.right_mem_Icc.mpr ht₀0)).2
        have hsub_ball : Set.Icc t₀ T_lim.1 ⊆ Metric.ball T_lim.1 r := fun ε hε ↦ by
          have := Metric.mem_ball.mp hk_ball'
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt), neg_sub] at this
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hε.2), neg_sub]
          linarith [hε.1]
        refine ⟨fun ε ↦ if ε ≤ t₀ then u_seq m ε else ψ ε,
          continuousOn_Icc_ite ht₀0 ht₀_lt.le (hu_cont m)
            (hψ_ana.continuousOn.mono hsub_ball) ht₀_match.symm,
          by simp [ht₀0, hu_0 m], fun ε hε ↦ ?_⟩
        dsimp only; split_ifs with hεt
        · exact hu_zero m ε ⟨hε.1, hεt⟩
        · exact hψ_zero ε (hsub_ball ⟨(not_le.mp hεt).le, hε.2⟩)
  obtain ⟨u_Icc, hu_cont, hu0, hu_zero⟩ :
      (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by
    rw [IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, hS0⟩]; trivial
  have hcover : ∀ t : Set.Icc (0 : ℝ) 1, ∃ r > 0, ∃ φ : ℝ → X,
      Set.Ioo (t.1 - r) (t.1 + r) ⊆ U ∧ AnalyticOnNhd ℝ φ (Set.Ioo (t.1 - r) (t.1 + r)) ∧
      (∀ ε ∈ Set.Ioo (t.1 - r) (t.1 + r), φ ε ∈ O ∧ G (ε, φ ε) = 0) ∧
      ∀ ε ∈ Set.Ioo (t.1 - r) (t.1 + r) ∩ Set.Icc (0 : ℝ) 1, φ ε = u_Icc ε := fun t ↦ by
    obtain ⟨htO, htG⟩ := hu_zero t.1 t.2
    obtain ⟨r₁, hr₁, δ, hδ, φ, hU_sub, -, hφ_ana, -, hφ_zero, hφ_iff⟩ :=
      exists_local_analytic_zero_locus hU hO hG (hIcc t.2) htO htG
        (hreg t.1 t.2 (u_Icc t.1) htO htG)
    obtain ⟨s, hs_open, hts, hs_sub⟩ := mem_nhdsWithin.mp
      ((hu_cont t.1 t.2).eventually_mem (Metric.ball_mem_nhds (u_Icc t.1) hδ))
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (hs_open.mem_nhds hts)
    let r := min r₁ r₂
    have hIoo_ball : Set.Ioo (t.1 - r) (t.1 + r) ⊆ Metric.ball t.1 r := fun ε hε ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    refine ⟨r, lt_min hr₁ hr₂, φ,
      hIoo_ball.trans ((Metric.ball_subset_ball (min_le_left _ _)).trans hU_sub),
      hφ_ana.mono (hIoo_ball.trans (Metric.ball_subset_ball (min_le_left _ _))),
      fun ε hε ↦ hφ_zero ε (Metric.ball_subset_ball (min_le_left _ _) (hIoo_ball hε)),
      fun ε ⟨hε_Ioo, hε_Icc⟩ ↦ (hφ_iff ε
        (Metric.ball_subset_ball (min_le_left _ _) (hIoo_ball hε_Ioo)) (u_Icc ε)
        (hs_sub ⟨hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) (hIoo_ball hε_Ioo)),
          hε_Icc⟩)).mp (hu_zero ε hε_Icc).2⟩
  choose r_fn hr_pos φ_fn hI_subU hφ_ana hφ_zero hφ_agree using hcover
  obtain ⟨F_fin, hF_cover⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 ↦ Set.Ioo (t.1 - r_fn t) (t.1 + r_fn t)) (fun _ ↦ isOpen_Ioo)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩,
      ⟨by linarith [hr_pos ⟨x, hx⟩], by linarith [hr_pos ⟨x, hx⟩]⟩⟩)
  have hagree : ∀ t₁ t₂ : Set.Icc (0 : ℝ) 1, Set.EqOn (φ_fn t₁) (φ_fn t₂)
      (Set.Ioo (t₁.1 - r_fn t₁) (t₁.1 + r_fn t₁) ∩
        Set.Ioo (t₂.1 - r_fn t₂) (t₂.1 + r_fn t₂)) := fun t₁ t₂ ε hε ↦ by
    let a := max (max (t₁.1 - r_fn t₁) (t₂.1 - r_fn t₂)) 0
    let b := min (min (t₁.1 + r_fn t₁) (t₂.1 + r_fn t₂)) 1
    have hab : a < b := by
      dsimp only [a, b]; simp only [lt_min_iff, max_lt_iff]; repeat' constructor
      all_goals linarith [hr_pos t₁, hr_pos t₂, t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2,
        hε.1.1, hε.1.2, hε.2.1, hε.2.2]
    let z := (a + b) / 2; have hza : a < z := by dsimp [z]; linarith
    have hzb : z < b := by dsimp [z]; linarith
    have hz1 : z ∈ Set.Ioo (t₁.1 - r_fn t₁) (t₁.1 + r_fn t₁) :=
      ⟨lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hza,
        lt_of_lt_of_le hzb (le_trans (min_le_left _ _) (min_le_left _ _))⟩
    have hz2 : z ∈ Set.Ioo (t₂.1 - r_fn t₂) (t₂.1 + r_fn t₂) :=
      ⟨lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hza,
        lt_of_lt_of_le hzb (le_trans (min_le_left _ _) (min_le_right _ _))⟩
    have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (le_max_right _ _) hza, lt_of_lt_of_le hzb (min_le_right _ _)⟩
    have hev_eq : φ_fn t₁ =ᶠ[𝓝 z] φ_fn t₂ := by
      filter_upwards [((isOpen_Ioo.inter isOpen_Ioo).inter isOpen_Ioo).mem_nhds
        ⟨⟨hz1, hz2⟩, hz01⟩] with x hx
      rw [hφ_agree t₁ x ⟨hx.1.1, Set.Ioo_subset_Icc_self hx.2⟩,
        hφ_agree t₂ x ⟨hx.1.2, Set.Ioo_subset_Icc_self hx.2⟩]
    exact ((hφ_ana t₁).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hφ_ana t₂).mono Set.inter_subset_right)
      ((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected ⟨hz1, hz2⟩ hev_eq hε
  let W : Set ℝ := ⋃ t ∈ F_fin, Set.Ioo (t.1 - r_fn t) (t.1 + r_fn t)
  classical
  let u : ℝ → X := fun ε ↦
    if hε : ∃ t ∈ F_fin, ε ∈ Set.Ioo (t.1 - r_fn t) (t.1 + r_fn t)
    then φ_fn hε.choose ε else u_Icc ε
  have hu_eq_on : ∀ t ∈ F_fin, Set.EqOn u (φ_fn t) (Set.Ioo (t.1 - r_fn t) (t.1 + r_fn t)) :=
    fun t ht ε hε ↦ by
      dsimp only [u]; split_ifs with hex
      · exact hagree hex.choose t ⟨hex.choose_spec.2, hε⟩
      · exact False.elim (hex ⟨t, ht, hε⟩)
  have hu_ana : AnalyticOnNhd ℝ u W := fun ε hε ↦ by
    obtain ⟨t, htF, hεI⟩ := Set.mem_iUnion₂.mp hε
    exact ((hφ_ana t) ε hεI).congr
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hεI) (fun x hx ↦ (hu_eq_on t htF hx).symm))
  have hu0' : u 0 = u₀ := by
    obtain ⟨t, htF, hεI⟩ := Set.mem_iUnion₂.mp (hF_cover (Set.left_mem_Icc.mpr zero_le_one))
    rw [hu_eq_on t htF hεI, hφ_agree t 0 ⟨hεI, Set.left_mem_Icc.mpr zero_le_one⟩, hu0]
  have hu_W_zero : ∀ ε ∈ W, u ε ∈ O ∧ G (ε, u ε) = 0 := fun ε hε ↦ by
    obtain ⟨t, htF, hεI⟩ := Set.mem_iUnion₂.mp hε; rw [hu_eq_on t htF hεI]; exact hφ_zero t ε hεI
  exact ⟨u, W, isOpen_biUnion fun _ _ ↦ isOpen_Ioo, hF_cover,
    Set.iUnion₂_subset fun t _ ↦ hI_subU t, hu_ana, hu0', hu_W_zero, fun v hv_cont hv0 hv_zero ↦
      eqOn_of_continuousOn_zero_locus hU hO hG zero_le_one hIcc hreg hv_cont
        (hu_ana.continuousOn.mono hF_cover) (by rw [hv0, hu0']) hv_zero
        (fun ε hε ↦ hu_W_zero ε (hF_cover hε))⟩

end AnalyticContinuation

/-! ### Quantitative HAM Contraction Continuation Theorem -/

section ContractionContinuation

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module (↥Ω →ᵇ ℝ) Y]

/-- Residual fixed-point map `u ↦ (u - u₀) - h • eL.symm (H • F u)` associated with the
preconditioned homotopy operator `homotopyOp (eL : X →L[ℝ] Y) h H F u₀`. -/
noncomputable def hamAuxResidual (eL : X ≃L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    (F : X → Y) (u₀ u : X) : X := (u - u₀) - h • eL.symm (H • F u)

/-- Functional characterization of `hamAuxResidual`. -/
theorem hamAuxResidual_def (eL : X ≃L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X) :
    hamAuxResidual eL h H F u₀ = fun u ↦ (u - u₀) - h • eL.symm (H • F u) := by rfl

@[simp, grind =]
theorem hamAuxResidual_apply (eL : X ≃L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ u : X) :
    hamAuxResidual eL h H F u₀ u = (u - u₀) - h • eL.symm (H • F u) := by rfl

/-- The preconditioned homotopy equation `homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, u) = 0` is
equivalent for every `ε : ℝ` and `u : X` to `u₀ + ε • hamAuxResidual eL h H F u₀ u = u`. -/
theorem homotopyOp_eq_zero_iff_fixedPoint (eL : X ≃L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    (F : X → Y) (u₀ : X) (ε : ℝ) (u : X) :
    homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, u) = 0 ↔
      u₀ + ε • hamAuxResidual eL h H F u₀ u = u := by
  have heq : homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, u) =
      eL ((u - u₀) - ε • hamAuxResidual eL h H F u₀ u) := by
    simp only [homotopyOp_apply, hamAuxResidual_apply, map_sub, eL.map_smul,
      eL.apply_symm_apply, ContinuousLinearEquiv.coe_coe, sub_smul, one_smul, smul_sub, mul_smul]
    abel
  rw [heq, eL.map_eq_zero_iff, sub_eq_zero, sub_eq_iff_eq_add', eq_comm]

private lemma hasFDerivAt_hamAuxResidual [IsBoundedSMul (↥Ω →ᵇ ℝ) Y]
    [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y] (eL : X ≃L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ)
    {F : X → Y} (u₀ : X) {u : X} {D : X →L[ℝ] Y} (hD : HasFDerivAt F D u) :
    HasFDerivAt (hamAuxResidual eL h H F u₀)
      (ContinuousLinearMap.id ℝ X -
        h • ((eL.symm : Y →L[ℝ] X).comp ((auxMulCLM H).comp D))) u := by
  rw [show hamAuxResidual eL h H F u₀ =
      fun v ↦ (v - u₀) - h • (eL.symm : Y →L[ℝ] X) (auxMulCLM H (F v)) from
    funext fun v ↦ by rw [hamAuxResidual_apply, auxMulCLM_apply, ContinuousLinearEquiv.coe_coe]]
  exact ((hasFDerivAt_id u).sub_const u₀).sub
    ((((eL.symm : Y →L[ℝ] X).hasFDerivAt.comp u ((auxMulCLM H).hasFDerivAt.comp u hD))).const_smul
      h)

private lemma isInvertible_spatialFDeriv_of_contraction [CompleteSpace X]
    [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]
    (eL : X ≃L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y} (u₀ : X) {R : ℝ} {q : ℝ≥0}
    (hlip : LipschitzOnWith q (hamAuxResidual eL h H F u₀) (Metric.closedBall u₀ R))
    {ε : ℝ} {u : X} (hu : u ∈ Metric.ball u₀ R) (hF : DifferentiableAt ℝ F u)
    (hεq : |ε| * (q : ℝ) < 1) :
    (spatialFDeriv (𝕜 := ℝ) (homotopyOp (eL : X →L[ℝ] Y) h H F u₀) u ε).IsInvertible := by
  let A := spatialFDeriv (𝕜 := ℝ) (homotopyOp (eL : X →L[ℝ] Y) h H F u₀) u ε
  have hA : A = (1 - ε) • (eL : X →L[ℝ] Y) + (ε * h) • ((auxMulCLM H).comp (fderiv ℝ F u)) :=
    spatialFDeriv_homotopyOp (eL : X →L[ℝ] Y) h H u₀ ε hF
  let D_res : X →L[ℝ] X := ContinuousLinearMap.id ℝ X -
    h • ((eL.symm : Y →L[ℝ] X).comp ((auxMulCLM H).comp (fderiv ℝ F u)))
  have hball_nhds : Metric.closedBall u₀ R ∈ 𝓝 u :=
    Metric.mem_nhds_iff.mpr ⟨R - dist u u₀, sub_pos.mpr (Metric.mem_ball.mp hu), fun y hy ↦
      Metric.mem_closedBall.mpr ((dist_triangle y u u₀).trans (by
        rw [Metric.mem_ball] at hy; linarith))⟩
  have hnorm_res : ‖D_res‖ ≤ (q : ℝ) :=
    (hasFDerivAt_hamAuxResidual eL h H u₀ hF.hasFDerivAt).le_of_lipschitzOn hball_nhds hlip
  let B : X →L[ℝ] X := (eL.symm : Y →L[ℝ] X).comp A
  have hB_eq : B = ContinuousLinearMap.id ℝ X - ε • D_res := by
    ext x
    simp only [B, hA, D_res, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_add, map_smul,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [sub_smul, one_smul, smul_sub, mul_smul]; abel
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨eL, ContinuousLinearMap.ext fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · have hB_norm : ‖B - ((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X) : X →L[ℝ] X)‖₊ <
        ‖((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X).symm : X →L[ℝ] X)‖₊⁻¹ := by
      have hrefl : ‖((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X).symm : X →L[ℝ] X)‖₊ = 1 := by
        simp
      rw [hrefl, inv_one, ← NNReal.coe_lt_coe, coe_nnNorm, ContinuousLinearEquiv.coe_refl,
        hB_eq, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hnorm_res (abs_nonneg ε)).trans_lt hεq
    obtain ⟨eB, heB⟩ :=
      ContinuousLinearMap.isInvertible_of_norm_sub_lt (ContinuousLinearEquiv.refl ℝ X) hB_norm
    refine ⟨eB.trans eL, ContinuousLinearMap.ext fun x ↦ ?_⟩
    have hx := congrArg (eL : X → Y) (DFunLike.congr_fun heB x)
    dsimp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hx
    rw [eL.apply_symm_apply] at hx; exact hx

private lemma exists_contraction_curve_with_reg [CompleteSpace X]
    [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]
    (eL : X ≃L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y} (u₀ : X)
    {R : ℝ} (hR : 0 < R) {q : ℝ≥0} (hq : q < 1)
    (hlip : LipschitzOnWith q (hamAuxResidual eL h H F u₀) (Metric.closedBall u₀ R))
    (hcenter : ‖hamAuxResidual eL h H F u₀ u₀‖ < (1 - (q : ℝ)) * R)
    (hF_diff : ∀ u ∈ Metric.ball u₀ R, DifferentiableAt ℝ F u) :
    ∃ W : Set ℝ, ∃ u : ℝ → X,
      IsOpen W ∧ IsPreconnected W ∧ Set.Icc (0 : ℝ) 1 ⊆ W ∧ u 0 = u₀ ∧ ContinuousOn u W ∧
      (∀ ε ∈ W, u ε ∈ Metric.ball u₀ R ∧
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, u ε) = 0 ∧
        (spatialFDeriv (𝕜 := ℝ) (homotopyOp (eL : X →L[ℝ] Y) h H F u₀) (u ε) ε).IsInvertible) ∧
      (∀ ε ∈ W, ∀ v ∈ Metric.closedBall u₀ R,
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, v) = 0 → v = u ε) ∧
      {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball u₀ R ∧
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ p = 0} = (fun ε ↦ (ε, u ε)) '' Set.Icc (0 : ℝ) 1 ∧
      IsCompact {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball u₀ R ∧
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ p = 0} := by
  let M : ℝ := ‖hamAuxResidual eL h H F u₀ u₀‖ + (q : ℝ) * R
  have hM_nonneg : 0 ≤ M := add_nonneg (norm_nonneg _) (mul_nonneg q.coe_nonneg hR.le)
  have hM_lt : M < R := by dsimp only [M]; linarith
  have hq_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq
  let δ : ℝ := min ((1 - (q : ℝ)) / (2 * ((q : ℝ) + 1))) ((R - M) / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hM_lt) (by positivity))
  have hδq : (1 + δ) * (q : ℝ) < 1 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left
      ((1 - (q : ℝ)) / (2 * ((q : ℝ) + 1))) ((R - M) / (2 * (M + 1)))) q.coe_nonneg
    have h2 : ((1 - (q : ℝ)) / (2 * ((q : ℝ) + 1))) * (q : ℝ) ≤ (1 - (q : ℝ)) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [q.coe_nonneg, hq.le]
    nlinarith
  have hδM : (1 + δ) * M < R := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right
      ((1 - (q : ℝ)) / (2 * ((q : ℝ) + 1))) ((R - M) / (2 * (M + 1)))) hM_nonneg
    have h2 : ((R - M) / (2 * (M + 1))) * M ≤ (R - M) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hM_nonneg, hM_lt]
    linarith
  let W : Set ℝ := Set.Ioo (-δ) (1 + δ); let K : Set X := Metric.closedBall u₀ R
  let q' : ℝ≥0 := ⟨(1 + δ) * (q : ℝ), by positivity⟩
  have hq'_val : (q' : ℝ) = (1 + δ) * (q : ℝ) := rfl
  let T : ℝ → X → X := fun ε v ↦ u₀ + ε • hamAuxResidual eL h H F u₀ v
  have hres_bound : ∀ v ∈ K, ‖hamAuxResidual eL h H F u₀ v‖ ≤ M := fun v hv ↦ by
    have hv_dist : ‖v - u₀‖ ≤ R := by simpa [K, dist_eq_norm] using Metric.mem_closedBall.mp hv
    have hsub := hlip.norm_sub_le hv (Metric.mem_closedBall_self hR.le)
    calc ‖hamAuxResidual eL h H F u₀ v‖
        = ‖(hamAuxResidual eL h H F u₀ v - hamAuxResidual eL h H F u₀ u₀) +
            hamAuxResidual eL h H F u₀ u₀‖ := by simp
      _ ≤ ‖hamAuxResidual eL h H F u₀ v - hamAuxResidual eL h H F u₀ u₀‖ +
            ‖hamAuxResidual eL h H F u₀ u₀‖ := norm_add_le _ _
      _ ≤ (q : ℝ) * ‖v - u₀‖ + ‖hamAuxResidual eL h H F u₀ u₀‖ := by gcongr
      _ ≤ (q : ℝ) * R + ‖hamAuxResidual eL h H F u₀ u₀‖ := by gcongr
      _ = M := add_comm _ _
  have hε_abs : ∀ ε ∈ W, |ε| < 1 + δ := fun ε hε ↦ abs_lt.mpr ⟨by linarith [hε.1], hε.2⟩
  have hmaps_ball : ∀ ε ∈ W, ∀ v ∈ K, T ε v ∈ Metric.ball u₀ R := fun ε hε v hv ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [T, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hε_abs ε hε).le (hres_bound v hv) (norm_nonneg _)
      (by positivity)).trans_lt hδM
  have hmaps : ∀ ε ∈ W, Set.MapsTo (T ε) K K := fun ε hε v hv ↦
    Metric.ball_subset_closedBall (hmaps_ball ε hε v hv)
  have hcontract : ∀ ε (hε : ε ∈ W), ContractingWith q' ((hmaps ε hε).restrict (T ε) K K) :=
    fun ε hε ↦ ⟨hδq, lipschitzWith_iff_dist_le_mul.mpr fun v₁ v₂ ↦ by
      simp only [Set.MapsTo.val_restrict_apply, Subtype.dist_eq, dist_eq_norm, T,
        add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
      calc |ε| * ‖hamAuxResidual eL h H F u₀ v₁.1 - hamAuxResidual eL h H F u₀ v₂.1‖
          ≤ (1 + δ) * ((q : ℝ) * ‖v₁.1 - v₂.1‖) :=
            mul_le_mul (hε_abs ε hε).le (hlip.norm_sub_le v₁.2 v₂.2) (norm_nonneg _) (by positivity)
        _ = (q' : ℝ) * ‖v₁.1 - v₂.1‖ := by rw [hq'_val]; ring⟩
  have hex_fp : ∀ ε ∈ W, ∃ y ∈ K, Function.IsFixedPt (T ε) y := fun ε hε ↦ by
    obtain ⟨y, hyK, hyfp, -⟩ := (hcontract ε hε).exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete (hmaps ε hε) (Metric.mem_closedBall_self hR.le)
      (edist_ne_top u₀ _)
    exact ⟨y, hyK, hyfp⟩
  classical
  let u : ℝ → X := fun ε ↦ if hε : ε ∈ W then (hex_fp ε hε).choose else u₀
  have hu_memK : ∀ ε ∈ W, u ε ∈ K := fun ε hε ↦ by
    dsimp only [u]; split_ifs; exact (hex_fp ε hε).choose_spec.1
  have hu_fp : ∀ ε ∈ W, T ε (u ε) = u ε := fun ε hε ↦ by
    dsimp only [u]; split_ifs; exact (hex_fp ε hε).choose_spec.2
  have hu_ball : ∀ ε ∈ W, u ε ∈ Metric.ball u₀ R := fun ε hε ↦ by
    rw [← hu_fp ε hε]; exact hmaps_ball ε hε (u ε) (hu_memK ε hε)
  have hu_uniq : ∀ ε ∈ W, ∀ v ∈ K, homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, v) = 0 →
      v = u ε := fun ε hε v hvK hv0 ↦ congrArg Subtype.val <|
    (hcontract ε hε).fixedPoint_unique' (x := ⟨v, hvK⟩) (y := ⟨u ε, hu_memK ε hε⟩)
      (Subtype.ext (by rw [Set.MapsTo.val_restrict_apply]
                       exact (homotopyOp_eq_zero_iff_fixedPoint eL h H F u₀ ε v).mp hv0))
      (Subtype.ext (by rw [Set.MapsTo.val_restrict_apply]; exact hu_fp ε hε))
  have hu0 : u 0 = u₀ := (hu_uniq 0 ⟨by linarith, by linarith⟩ u₀
    (Metric.mem_closedBall_self hR.le) (homotopyOp_zero_u0 _ _ _ _ _)).symm
  have hu_cont : ContinuousOn u W := by
    have h1q' : 0 < 1 - (q' : ℝ) := sub_pos.mpr hδq
    have hlip_u : ∀ ε₁ ∈ W, ∀ ε₂ ∈ W, ‖u ε₁ - u ε₂‖ ≤ (R / (1 - (q' : ℝ))) * |ε₁ - ε₂| := by
      intro ε₁ hε₁ ε₂ hε₂
      have hdist := (hcontract ε₂ hε₂).dist_le_of_fixedPoint ⟨u ε₁, hu_memK ε₁ hε₁⟩
        (y := ⟨u ε₂, hu_memK ε₂ hε₂⟩)
        (Subtype.ext (by rw [Set.MapsTo.val_restrict_apply]; exact hu_fp ε₂ hε₂))
      have hstep : ‖u ε₁ - T ε₂ (u ε₁)‖ ≤ R * |ε₁ - ε₂| := calc
        ‖u ε₁ - T ε₂ (u ε₁)‖ = ‖T ε₁ (u ε₁) - T ε₂ (u ε₁)‖ := by rw [hu_fp ε₁ hε₁]
        _ = |ε₁ - ε₂| * ‖hamAuxResidual eL h H F u₀ (u ε₁)‖ := by
          simp [T, ← sub_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ |ε₁ - ε₂| * M :=
          mul_le_mul_of_nonneg_left (hres_bound (u ε₁) (hu_memK ε₁ hε₁)) (abs_nonneg _)
        _ ≤ R * |ε₁ - ε₂| := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hM_lt.le (abs_nonneg _)
      have hdist_real : ‖u ε₁ - u ε₂‖ ≤ ‖u ε₁ - T ε₂ (u ε₁)‖ / (1 - (q' : ℝ)) := by
        simpa [Subtype.dist_eq, dist_eq_norm] using hdist
      calc ‖u ε₁ - u ε₂‖ ≤ (R * |ε₁ - ε₂|) / (1 - (q' : ℝ)) :=
          hdist_real.trans (div_le_div_of_nonneg_right hstep h1q'.le)
        _ = (R / (1 - (q' : ℝ))) * |ε₁ - ε₂| := by ring
    intro ε₀ hε₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
    let L : ℝ := R / (1 - (q' : ℝ)) + 1; have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun ε₁ hε₁ hdist ↦ ?_⟩
    rw [dist_eq_norm]; rw [Real.dist_eq] at hdist
    calc ‖u ε₁ - u ε₀‖ ≤ (R / (1 - (q' : ℝ))) * |ε₁ - ε₀| := hlip_u ε₁ hε₁ ε₀ hε₀
      _ ≤ L * |ε₁ - ε₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
      _ = ε := mul_div_cancel₀ _ hL.ne'
  have hIcc_W : Set.Icc (0 : ℝ) 1 ⊆ W := fun ε hε ↦ ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hu_sol : ∀ ε ∈ W, u ε ∈ Metric.ball u₀ R ∧
      homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, u ε) = 0 ∧
      (spatialFDeriv (𝕜 := ℝ) (homotopyOp (eL : X →L[ℝ] Y) h H F u₀) (u ε) ε).IsInvertible :=
    fun ε hε ↦ ⟨hu_ball ε hε, (homotopyOp_eq_zero_iff_fixedPoint eL h H F u₀ ε (u ε)).mpr
      (hu_fp ε hε), isInvertible_spatialFDeriv_of_contraction eL h H u₀ hlip (hu_ball ε hε)
        (hF_diff (u ε) (hu_ball ε hε))
        ((mul_le_mul_of_nonneg_right (hε_abs ε hε).le q.coe_nonneg).trans_lt hδq)⟩
  have hset : {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball u₀ R ∧
      homotopyOp (eL : X →L[ℝ] Y) h H F u₀ p = 0} = (fun ε ↦ (ε, u ε)) '' Set.Icc (0 : ℝ) 1 := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hp1, hp2, hp0⟩
      exact ⟨p.1, hp1, Prod.ext rfl
        ((hu_uniq p.1 (hIcc_W hp1) p.2 (Metric.ball_subset_closedBall hp2) hp0).symm)⟩
    · rintro ⟨ε, hε, rfl⟩; exact ⟨hε, (hu_sol ε (hIcc_W hε)).1, (hu_sol ε (hIcc_W hε)).2.1⟩
  have hcomp : IsCompact {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball u₀ R ∧
      homotopyOp (eL : X →L[ℝ] Y) h H F u₀ p = 0} := by
    rw [hset]
    exact isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (hu_cont.mono hIcc_W))
  exact ⟨W, u, isOpen_Ioo, (convex_Ioo _ _).isPreconnected, hIcc_W, hu0, hu_cont, hu_sol,
    hu_uniq, hset, hcomp⟩

/-- Quantitative HAM contraction continuation theorem (real-analytic version): under a ball
contraction condition on `hamAuxResidual`, there exists an open interval `W ⊇ [0, 1]` and a unique
solution curve `u : ℝ → X` inside `Metric.closedBall u₀ R` which maps `W` into `Metric.ball u₀ R`,
is real-analytic on `W`, has invertible spatial derivative everywhere on `W`, and gives a compact
zero locus over `[0, 1]` inside `Metric.ball u₀ R`. -/
theorem exists_analytic_homotopy_curve_of_contraction [CompleteSpace X] [CompleteSpace Y]
    [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]
    (eL : X ≃L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y} (u₀ : X)
    {R : ℝ} (hR : 0 < R) {q : ℝ≥0} (hq : q < 1)
    (hlip : LipschitzOnWith q (hamAuxResidual eL h H F u₀) (Metric.closedBall u₀ R))
    (hcenter : ‖hamAuxResidual eL h H F u₀ u₀‖ < (1 - (q : ℝ)) * R)
    (hF_ana : AnalyticOnNhd ℝ F (Metric.ball u₀ R)) :
    ∃ W : Set ℝ, ∃ u : ℝ → X,
      IsOpen W ∧ IsPreconnected W ∧ Set.Icc (0 : ℝ) 1 ⊆ W ∧ u 0 = u₀ ∧
      (∀ ε ∈ W, u ε ∈ Metric.ball u₀ R ∧
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, u ε) = 0 ∧
        (spatialFDeriv (𝕜 := ℝ) (homotopyOp (eL : X →L[ℝ] Y) h H F u₀) (u ε) ε).IsInvertible) ∧
      AnalyticOnNhd ℝ u W ∧
      (∀ ε ∈ W, ∀ v ∈ Metric.closedBall u₀ R,
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, v) = 0 → v = u ε) ∧
      {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball u₀ R ∧
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ p = 0} = (fun ε ↦ (ε, u ε)) '' Set.Icc (0 : ℝ) 1 ∧
      IsCompact {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball u₀ R ∧
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ p = 0} := by
  obtain ⟨W, u, hW_open, hW_conn, hIcc_W, hu0, hu_cont, hu_sol, hu_uniq, hset, hcomp⟩ :=
    exists_contraction_curve_with_reg eL h H u₀ hR hq hlip hcenter
      fun v hv ↦ (hF_ana v hv).differentiableAt
  have hG_ana : AnalyticOnNhd ℝ (homotopyOp (eL : X →L[ℝ] Y) h H F u₀)
      (W ×ˢ Metric.ball u₀ R) :=
    (analyticOnNhd_homotopyOp_on (eL : X →L[ℝ] Y) h H hF_ana u₀).mono
      (Set.prod_mono (Set.subset_univ W) Set.Subset.rfl)
  exact ⟨W, u, hW_open, hW_conn, hIcc_W, hu0, hu_sol,
    analyticOnNhd_of_continuousOn_zero_locus hW_open Metric.isOpen_ball hG_ana hu_cont
      (fun ε hε ↦ (hu_sol ε hε).1) (fun ε hε ↦ (hu_sol ε hε).2.1)
      (fun ε hε ↦ (hu_sol ε hε).2.2), hu_uniq, hset, hcomp⟩

/-- Quantitative HAM contraction continuation theorem (`C^∞`-smooth version): under a ball
contraction condition on `hamAuxResidual`, there exists an open interval `W ⊇ [0, 1]` and a unique
solution curve `u : ℝ → X` inside `Metric.closedBall u₀ R` which maps `W` into `Metric.ball u₀ R`,
is `C^∞`-smooth on `W`, has invertible spatial derivative everywhere on `W`, and gives a compact
zero locus over `[0, 1]` inside `Metric.ball u₀ R`. -/
theorem exists_contDiff_homotopy_curve_of_contraction [CompleteSpace X] [CompleteSpace Y]
    [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]
    (eL : X ≃L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) {F : X → Y} (u₀ : X)
    {R : ℝ} (hR : 0 < R) {q : ℝ≥0} (hq : q < 1)
    (hlip : LipschitzOnWith q (hamAuxResidual eL h H F u₀) (Metric.closedBall u₀ R))
    (hcenter : ‖hamAuxResidual eL h H F u₀ u₀‖ < (1 - (q : ℝ)) * R)
    (hF_cd : ContDiffOn ℝ ∞ F (Metric.ball u₀ R)) :
    ∃ W : Set ℝ, ∃ u : ℝ → X,
      IsOpen W ∧ IsPreconnected W ∧ Set.Icc (0 : ℝ) 1 ⊆ W ∧ u 0 = u₀ ∧
      (∀ ε ∈ W, u ε ∈ Metric.ball u₀ R ∧
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, u ε) = 0 ∧
        (spatialFDeriv (𝕜 := ℝ) (homotopyOp (eL : X →L[ℝ] Y) h H F u₀) (u ε) ε).IsInvertible) ∧
      ContDiffOn ℝ ∞ u W ∧
      (∀ ε ∈ W, ∀ v ∈ Metric.closedBall u₀ R,
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ (ε, v) = 0 → v = u ε) ∧
      {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball u₀ R ∧
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ p = 0} = (fun ε ↦ (ε, u ε)) '' Set.Icc (0 : ℝ) 1 ∧
      IsCompact {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball u₀ R ∧
        homotopyOp (eL : X →L[ℝ] Y) h H F u₀ p = 0} := by
  obtain ⟨W, u, hW_open, hW_conn, hIcc_W, hu0, hu_cont, hu_sol, hu_uniq, hset, hcomp⟩ :=
    exists_contraction_curve_with_reg eL h H u₀ hR hq hlip hcenter
      fun v hv ↦ ((hF_cd.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds hv))
  have hG_cd : ContDiffOn ℝ ∞ (homotopyOp (eL : X →L[ℝ] Y) h H F u₀)
      (W ×ˢ Metric.ball u₀ R) :=
    (contDiffOn_homotopyOp_on (eL : X →L[ℝ] Y) h H hF_cd u₀).mono
      (Set.prod_mono (Set.subset_univ W) Set.Subset.rfl)
  exact ⟨W, u, hW_open, hW_conn, hIcc_W, hu0, hu_sol,
    contDiffOn_of_continuousOn_zero_locus (by simp) hW_open Metric.isOpen_ball hG_cd hu_cont
      (fun ε hε ↦ (hu_sol ε hε).1) (fun ε hε ↦ (hu_sol ε hε).2.1)
      (fun ε hε ↦ (hu_sol ε hε).2.2), hu_uniq, hset, hcomp⟩

end ContractionContinuation

/-! ### Section 4, Theorem 4.1: Continuity of the Extended Curve and Closed-Graph Principle -/

section ContinuityAndClosedGraph

/-- Any real-analytic curve on an open neighborhood `W` containing `[0, 1]` is continuous on
`[0, 1]`. -/
theorem continuousOn_extended_curve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℝ → X} {W : Set ℝ} (hu : AnalyticOnNhd ℝ u W) (hW : Set.Icc (0 : ℝ) 1 ⊆ W) :
    ContinuousOn u (Set.Icc (0 : ℝ) 1) := hu.continuousOn.mono hW

/-- Any `C^∞`-smooth curve on a set `W` containing `[0, 1]` is continuous on `[0, 1]`. -/
theorem continuousOn_extended_curve_of_contDiffOn {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℝ → X} {W : Set ℝ} (hu : ContDiffOn ℝ ∞ u W)
    (hW : Set.Icc (0 : ℝ) 1 ⊆ W) :
    ContinuousOn u (Set.Icc (0 : ℝ) 1) := hu.continuousOn.mono hW

/-- Explicit `ε`-`δ` continuity of any continuous curve on `[0, 1]`. -/
theorem eps_delta_of_continuousOn_Icc {X : Type*} [NormedAddCommGroup X]
    {u : ℝ → X} (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1)) :
    ∀ ε₀ ∈ Set.Icc (0 : ℝ) 1, ∀ δ > 0, ∃ η > 0,
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, |ε - ε₀| < η → ‖u ε - u ε₀‖ < δ := fun ε₀ hε₀ δ hδ ↦ by
  obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.mp (hu ε₀ hε₀) δ hδ
  exact ⟨η, hη, fun ε hε hdist ↦ by
    simpa [dist_eq_norm] using hball hε (by simpa [Real.dist_eq] using hdist)⟩

/-- Explicit `ε`-`δ` continuity on `[0, 1]` of an extended real-analytic curve. -/
theorem extended_curve_eps_delta {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℝ → X} {W : Set ℝ} (hu : AnalyticOnNhd ℝ u W) (hW : Set.Icc (0 : ℝ) 1 ⊆ W) :
    ∀ ε₀ ∈ Set.Icc (0 : ℝ) 1, ∀ δ > 0, ∃ η > 0,
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, |ε - ε₀| < η → ‖u ε - u ε₀‖ < δ :=
  eps_delta_of_continuousOn_Icc (continuousOn_extended_curve hu hW)

/-- For any continuous map `G : ℝ × X → Y`, the zero locus over `[0, 1]` is closed in `ℝ × X`. -/
theorem isClosed_homotopy_zero_locus {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Zero Y] [T2Space Y] {G : ℝ × X → Y} (hG : Continuous G) :
    IsClosed {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ G p = 0} :=
  (isClosed_Icc.preimage continuous_fst).inter ((isClosed_singleton (x := (0 : Y))).preimage hG)

/-- Compact closed-graph lemma: if `u : ℝ → X` maps `[0, 1]` into a compact subset `K ⊆ X` and
its graph over `[0, 1]` is closed in `ℝ × X`, then `u` is continuous on `[0, 1]`. -/
theorem continuousOn_of_isClosed_graph_of_isCompact {X : Type*} [TopologicalSpace X]
    {u : ℝ → X} {K : Set X} (hK : IsCompact K) (huK : ∀ ε ∈ Set.Icc (0 : ℝ) 1, u ε ∈ K)
    (hclosed : IsClosed {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = u p.1}) :
    ContinuousOn u (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]; intro F hF
  let C : Set (ℝ × X) :=
    {p : ℝ × X | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = u p.1} ∩ (Set.Icc (0 : ℝ) 1 ×ˢ (K ∩ F))
  have hC_closed : IsClosed (Prod.fst '' C) :=
    (((isCompact_Icc.prod (hK.inter_right hF)).inter_left hclosed).image continuous_fst).isClosed
  have hpre : Set.Icc (0 : ℝ) 1 ∩ u ⁻¹' F = Prod.fst '' C := by
    ext ε; simp only [C, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq,
      Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨hε, huF⟩; exact ⟨ε, u ε, ⟨⟨hε, rfl⟩, hε, huK ε hε, huF⟩, rfl⟩
    · rintro ⟨_, y, ⟨⟨hε, hy⟩, -, -, hyF⟩, rfl⟩; exact ⟨hε, by simpa [hy] using hyF⟩
  have h_eq : ((Set.Icc (0 : ℝ) 1).domRestrict u) ⁻¹' F =
      Subtype.val ⁻¹' (Set.Icc (0 : ℝ) 1 ∩ u ⁻¹' F) := by ext ⟨ε, hε⟩; simp [Set.domRestrict_apply]
  rw [h_eq, hpre]; exact hC_closed.preimage continuous_subtype_val

end ContinuityAndClosedGraph

/-! ### Section 4, Proposition 4.1: Repaired Boundary Compatibility at `ε = 1` -/

section BoundaryCompatibility

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Module (↥Ω →ᵇ ℝ) Y] [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]

/-- Boundary compatibility at `ε = 1`: along any continuous homotopy zero curve on `[0, 1]`
targeting a unique root `u_star` of `F`, we have `u 1 = u_star`, `u ε → u_star` as `ε → 1⁻`,
and the spatial Fréchet derivative converges to `spatialFDeriv (𝕜 := ℝ) ... u_star 1`. -/
theorem boundary_compatibility_tendsto (L_opt : X →L[ℝ] Y) {h : ℝ} (hh : h ≠ 0)
    {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) {F : X → Y} (hF : ContDiff ℝ 1 F) (u₀ : X)
    {u_star : X} (_hu_star : F u_star = 0) (hu_uniq : ∀ u, F u = 0 → u = u_star)
    {u : ℝ → X} (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu_zero : ∀ ε ∈ Set.Icc (0 : ℝ) 1, homotopyOp L_opt h H F u₀ (ε, u ε) = 0) :
    u 1 = u_star ∧
      Tendsto u (𝓝[<] 1) (𝓝 u_star) ∧
      Tendsto (fun ε ↦ spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) (u ε) ε) (𝓝[<] 1)
        (𝓝 (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u_star 1)) := by
  have hu1 : u 1 = u_star := by
    have h0 := hu_zero 1 (Set.right_mem_Icc.mpr zero_le_one)
    rw [homotopyOp_one_eq_zero_iff L_opt hh hH F u₀ (u 1)] at h0; exact hu_uniq (u 1) h0
  have htend_u : Tendsto u (𝓝[<] 1) (𝓝 u_star) := by
    have hwithin : Tendsto u (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (u 1)) :=
      hu_cont 1 (Set.right_mem_Icc.mpr zero_le_one)
    rw [hu1] at hwithin
    exact hwithin.mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self))
  exact ⟨hu1, htend_u,
    ((continuous_spatialFDeriv_homotopyOp L_opt h H hF u₀).continuousAt.tendsto).comp
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds htend_u)⟩

/-- At `ε = 1`, `spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u_star 1` is invertible if
and only if `fderiv ℝ F u_star` is invertible (for `h ≠ 0` and unit `H`). -/
theorem isInvertible_spatialFDeriv_homotopyOp_one_iff (L_opt : X →L[ℝ] Y) {h : ℝ} (hh : h ≠ 0)
    {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) {F : X → Y} (u₀ u_star : X)
    (hF_diff : DifferentiableAt ℝ F u_star) :
    (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u_star 1).IsInvertible ↔
      (fderiv ℝ F u_star).IsInvertible := by
  let e : Y ≃L[ℝ] Y := scaledAuxCLE hh hH
  have hsf : spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u_star 1 =
      (e : Y →L[ℝ] Y).comp (fderiv ℝ F u_star) := by
    rw [spatialFDeriv_homotopyOp L_opt h H u₀ 1 hF_diff]; ext x; simp [e, auxMulCLM_apply]
  rw [hsf]; constructor
  · rintro ⟨eComp, heComp⟩; refine ⟨eComp.trans e.symm, ContinuousLinearMap.ext fun x ↦ ?_⟩
    simpa [ContinuousLinearEquiv.trans_apply] using
      (congrArg e.symm (DFunLike.congr_fun heComp x)).trans (e.symm_apply_apply _)
  · rintro ⟨eF, heF⟩; refine ⟨eF.trans e, ContinuousLinearMap.ext fun x ↦ ?_⟩
    simp [ContinuousLinearEquiv.trans_apply, ← heF]

/-- Stability of invertibility near `ε = 1`: under the boundary-compatibility hypotheses together
with invertibility of `fderiv ℝ F u_star` and completeness of `X`, `spatialFDeriv` is invertible at
`(1, u_star)` and on a one-sided neighborhood `𝓝[≤] 1` along `u`. -/
theorem eventually_isInvertible_spatialFDeriv_near_one [CompleteSpace X]
    (L_opt : X →L[ℝ] Y) {h : ℝ} (hh : h ≠ 0) {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H)
    {F : X → Y} (hF : ContDiff ℝ 1 F) (u₀ : X) {u_star : X} (hu_star : F u_star = 0)
    (hu_uniq : ∀ u, F u = 0 → u = u_star) (hF_inv : (fderiv ℝ F u_star).IsInvertible)
    {u : ℝ → X} (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu_zero : ∀ ε ∈ Set.Icc (0 : ℝ) 1, homotopyOp L_opt h H F u₀ (ε, u ε) = 0) :
    (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u_star 1).IsInvertible ∧
      ∀ᶠ ε in 𝓝[≤] (1 : ℝ),
        (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) (u ε) ε).IsInvertible := by
  obtain ⟨hu1, -, htend_lt⟩ := boundary_compatibility_tendsto L_opt hh hH hF u₀ hu_star hu_uniq
    hu_cont hu_zero
  obtain ⟨e₁, he₁⟩ :
      (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u_star 1).IsInvertible :=
    (isInvertible_spatialFDeriv_homotopyOp_one_iff L_opt hh hH u₀ u_star
      ((hF.differentiable one_ne_zero).differentiableAt)).mpr hF_inv
  have hev_lt : ∀ᶠ ε in 𝓝[<] (1 : ℝ),
      (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) (u ε) ε).IsInvertible := by
    rcases subsingleton_or_nontrivial X with hX | hX
    · refine Filter.Eventually.of_forall fun _ ↦ ⟨e₁, ContinuousLinearMap.ext fun x ↦ ?_⟩
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
      have hsymm_ne : ((e₁.symm : Y →L[ℝ] X)) ≠ 0 := fun h0 ↦ hx₀ <| by
        have hx := congrArg (fun T : Y →L[ℝ] X ↦ T (e₁ x₀)) h0; simpa using hx
      have hball : Metric.ball (e₁ : X →L[ℝ] Y) (‖(e₁.symm : Y →L[ℝ] X)‖₊⁻¹ : ℝ) ∈
          𝓝 (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u_star 1) := by
        rw [← he₁]
        exact Metric.ball_mem_nhds _ (NNReal.coe_pos.mpr (inv_pos.mpr (nnNorm_pos.mpr hsymm_ne)))
      filter_upwards [htend_lt hball] with ε hε
      have hnn : ‖spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) (u ε) ε -
          (e₁ : X →L[ℝ] Y)‖₊ < ‖(e₁.symm : Y →L[ℝ] X)‖₊⁻¹ := by
        rw [← NNReal.coe_lt_coe, coe_nnNorm]; simpa [Metric.mem_ball, dist_eq_norm] using hε
      exact ContinuousLinearMap.isInvertible_of_norm_sub_lt e₁ hnn
  have hev_le : ∀ᶠ ε in 𝓝[≤] (1 : ℝ),
      (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) (u ε) ε).IsInvertible := by
    rw [show 𝓝[≤] (1 : ℝ) = 𝓝[<] 1 ⊔ pure 1 by
      rw [← Set.Iio_union_right, nhdsWithin_union, nhdsWithin_singleton], Filter.eventually_sup]
    exact ⟨hev_lt, by simpa [hu1] using ⟨e₁, he₁⟩⟩
  exact ⟨⟨e₁, he₁⟩, hev_le⟩

end BoundaryCompatibility

/-! ### Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Separation of `C¹` and `C²`: `x ↦ x * |x|` has a continuous first Fréchet derivative
(`ContDiff ℝ 1`) yet is not `C²` (`¬ ContDiff ℝ 2`). -/
theorem exists_contDiff_one_not_contDiff_two :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ ¬ ContDiff ℝ 2 f := by
  let f : ℝ → ℝ := fun x ↦ x * |x|
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (2 * |x|) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hd : HasDerivAt (fun t : ℝ ↦ -(t * t)) (-(x + x)) x := by
        convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).neg using 1
        · ext t; simp
        · simp
      refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx)
        fun t ht ↦ by simp [f, abs_of_neg ht])).congr_deriv ?_
      simp [abs_of_neg hx]; ring
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [f, zero_add, abs_zero, mul_zero, sub_zero, zero_mul]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      have habs : |h| < c := by simpa [Real.dist_eq] using hh
      simp only [smul_zero, sub_zero, Real.norm_eq_abs, abs_mul, abs_abs]; nlinarith [abs_nonneg h]
    · have hd : HasDerivAt (fun t : ℝ ↦ t * t) (x + x) x := by
        convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
        · ext t; simp
        · simp
      refine (hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx)
        fun t ht ↦ by simp [f, abs_of_pos ht])).congr_deriv ?_
      simp [abs_of_pos hx]; ring
  have hderiv_eq : deriv f = fun x : ℝ ↦ 2 * |x| := funext fun x ↦ (hf_deriv x).deriv
  refine ⟨f, contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf_deriv x).differentiableAt, by
    rw [hderiv_eq]; exact continuous_const.mul continuous_abs⟩, fun hc2 ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (deriv f) 0 :=
    ((contDiff_succ_iff_deriv.mp hc2).2.2.differentiable one_ne_zero).differentiableAt
  rw [hderiv_eq] at hdiff; set c := deriv (fun x : ℝ ↦ 2 * |x|) 0; have hc := hdiff.hasDerivAt
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (2 * |0 + t| - 2 * |0|)) (𝓝[>] 0) (𝓝 2) :=
    Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ by
      simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
      rw [abs_of_pos ht]; field_simp [ne_of_gt ht]) tendsto_const_nhds
  have h2 : Tendsto (fun t : ℝ ↦ t⁻¹ • (2 * |0 + t| - 2 * |0|)) (𝓝[<] 0) (𝓝 (-2)) :=
    Tendsto.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ by
      simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
      rw [abs_of_neg ht]; field_simp [ne_of_lt ht]) tendsto_const_nhds
  have hpos : c = 2 := tendsto_nhds_unique
    (hc.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)) h1
  have hneg : c = -2 := tendsto_nhds_unique
    (hc.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)) h2
  linarith

/-- Even on the Banach algebra `Y = ↥Set.univ →ᵇ ℝ` with `L_opt = id` (invertible), `h = 1`,
`H = 1`, and a polynomial operator `F` having a unique root `u_star = 2 • 1` with invertible
`fderiv ℝ F u_star`, no continuous curve `u : [0, 1] → Y` solves
`homotopyOp L_opt h H F 0 (ε, u ε) = 0`. -/
theorem exists_analytic_homotopy_no_continuous_curve :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ; let Y := ↥Ω →ᵇ ℝ
    ∃ (L_opt : Y →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : Y → Y) (u₀ u_star : Y),
      L_opt.IsInvertible ∧ h ≠ 0 ∧ IsUnit H ∧ AnalyticOnNhd ℝ F Set.univ ∧
      F u_star = 0 ∧ (∀ u, F u = 0 → u = u_star) ∧ (fderiv ℝ F u_star).IsInvertible ∧
      ¬ ∃ u : ℝ → Y, ContinuousOn u (Set.Icc (0 : ℝ) 1) ∧
        ∀ ε ∈ Set.Icc (0 : ℝ) 1, homotopyOp L_opt h H F u₀ (ε, u ε) = 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ; let Y := ↥Ω →ᵇ ℝ
  let L_opt : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y
  let h : ℝ := 1; let H : ↥Ω →ᵇ ℝ := 1; let u₀ : Y := 0; let u_star : Y := (2 : ℝ) • 1
  let g : Y → Y := fun v ↦ (10 : ℝ) • (v - 1) ^ 2 + 1
  let F : Y → Y := fun v ↦ (v - u_star) * g v
  have hF_eval : ∀ (u : Y) (r : ↥Ω), F u r = (u r - 2) * (10 * (u r - 1) ^ 2 + 1) :=
    fun u r ↦ by simp [F, g, u_star, smul_eq_mul]
  have hF_root : ∀ u : Y, F u = 0 ↔ u = u_star := fun u ↦ ⟨fun hu ↦ by
    ext r; have hr := DFunLike.congr_fun hu r
    rw [hF_eval, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero] at hr
    rcases hr with hr1 | hr2
    · simp [u_star, sub_eq_zero.mp hr1]
    · exfalso; nlinarith [sq_nonneg (u r - 1)],
    by rintro rfl; ext r; rw [hF_eval]; simp [u_star]⟩
  have hg_diff : DifferentiableAt ℝ g u_star :=
    ((((hasFDerivAt_id u_star).sub_const (1 : Y)).pow 2).differentiableAt.const_smul
      (10 : ℝ)).add_const (1 : Y)
  have hF_deriv : HasFDerivAt F ((11 : ℝ) • ContinuousLinearMap.id ℝ Y) u_star := by
    have hg_val : g u_star = (11 : ℝ) • 1 := by ext r; simp [g, u_star]; norm_num
    convert ((hasFDerivAt_id u_star).sub_const u_star).mul hg_diff.hasFDerivAt using 1
    · ext v r; simp [F]
    · ext v r; simp [hg_val, smul_eq_mul]
  refine ⟨L_opt, h, H, F, u₀, u_star,
    ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ Y),
    one_ne_zero, isUnit_one, fun _ _ ↦ (analyticAt_id.sub analyticAt_const).mul
      (((analyticAt_const (v := (10 : ℝ))).smul
        ((analyticAt_id.sub analyticAt_const).pow 2)).add analyticAt_const),
    (hF_root u_star).mpr rfl, fun u hu ↦ (hF_root u).mp hu, by
    rw [hF_deriv.fderiv]
    exact ⟨(Units.mk0 (11 : ℝ) (by norm_num)) • ContinuousLinearEquiv.refl ℝ Y,
      by ext v r; simp [smul_eq_mul]; rfl⟩, ?_⟩
  rintro ⟨u, hu_cont, hu_zero⟩
  let r₀ : ↥Ω := ⟨0, Set.mem_univ _⟩; let φ : ℝ → ℝ := fun ε ↦ u ε r₀
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun ε₀ hε₀ ↦ by
    rw [Metric.continuousWithinAt_iff]; intro δ hδ
    obtain ⟨η, hη, hball⟩ := Metric.continuousWithinAt_iff.mp (hu_cont ε₀ hε₀) δ hδ
    refine ⟨η, hη, fun ε hε hdist ↦ ?_⟩
    have hlt := hball hε hdist; rw [dist_eq_norm] at hlt
    exact ((u ε - u ε₀).norm_coe_le_norm r₀).trans_lt hlt
  have hφ_eq : ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      (1 - ε) * φ ε + ε * ((φ ε - 2) * (10 * (φ ε - 1) ^ 2 + 1)) = 0 := fun ε hε ↦ by
    have h0 := DFunLike.congr_fun (hu_zero ε hε) r₀
    rw [homotopyOp_apply] at h0; dsimp only [L_opt, h, H, u₀] at h0
    have h0' : (((1 - ε) • (u ε - 0) + (ε * 1) • (1 : Y) • F (u ε)) : Y) r₀ = (0 : Y) r₀ := h0
    simp only [sub_zero, mul_one, add_apply, smul_apply, smul_eq_mul, FunLike.coe_zero,
      Pi.zero_apply] at h0'
    simpa [φ, hF_eval] using h0'
  have hφ0 : φ 0 = 0 := by have := hφ_eq 0 (Set.left_mem_Icc.mpr zero_le_one); linarith
  have hφ1 : φ 1 = 2 := by
    have := hφ_eq 1 (Set.right_mem_Icc.mpr zero_le_one)
    simp only [sub_self, zero_mul, one_mul, zero_add, mul_eq_zero] at this
    rcases this with h1 | h2
    · linarith
    · exfalso; nlinarith [sq_nonneg (φ 1 - 1)]
  obtain ⟨ε₂, hε₂_Icc, hφ_ε₂⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hφ_cont (by rw [hφ0, hφ1]; norm_num : (3 / 2 : ℝ) ∈ Set.Icc (φ 0) (φ 1))
  have hε₂_val : ε₂ = 6 / 13 := by have h0 := hφ_eq ε₂ hε₂_Icc; rw [hφ_ε₂] at h0; linarith
  obtain ⟨ε₁, hε₁_Icc, hφ_ε₁⟩ := intermediate_value_Icc hε₂_Icc.1
    (hφ_cont.mono (Set.Icc_subset_Icc_right hε₂_Icc.2))
    (by rw [hφ0, hφ_ε₂]; norm_num : (1 : ℝ) ∈ Set.Icc (φ 0) (φ ε₂))
  have hε₁_val : ε₁ = 1 / 2 := by
    have h0 := hφ_eq ε₁ (Set.Icc_subset_Icc_right hε₂_Icc.2 hε₁_Icc); rw [hφ_ε₁] at h0; linarith
  linarith [hε₁_Icc.2, hε₂_val, hε₁_val]

/-- Even for an affine operator `F u = -u - 1` on `Y = ↥Set.univ →ᵇ ℝ` with `L_opt = id`
(invertible) and `fderiv ℝ F (-1) = -id` (invertible), at `ε = 1 / 2` the homotopy equation has
no solution and its spatial Fréchet derivative vanishes identically. -/
theorem exists_affine_homotopy_singular_at_half :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let Y := ↥Ω →ᵇ ℝ
    ∃ (L_opt : Y →L[ℝ] Y) (h : ℝ) (H : ↥Ω →ᵇ ℝ) (F : Y → Y) (u₀ u_star : Y),
      L_opt.IsInvertible ∧ h ≠ 0 ∧ IsUnit H ∧ AnalyticOnNhd ℝ F Set.univ ∧
      F u_star = 0 ∧ (∀ u, F u = 0 → u = u_star) ∧ (fderiv ℝ F u_star).IsInvertible ∧
      (∀ u : Y, homotopyOp L_opt h H F u₀ (1 / 2, u) ≠ 0) ∧
      ∀ u : Y, ¬ (spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u (1 / 2)).IsInvertible := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ; let Y := ↥Ω →ᵇ ℝ
  let L_opt : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y
  let h : ℝ := 1; let H : ↥Ω →ᵇ ℝ := 1; let u₀ : Y := 0; let u_star : Y := -1
  let F : Y → Y := fun u ↦ -u - 1
  have hF_deriv : ∀ u : Y, HasFDerivAt F (-ContinuousLinearMap.id ℝ Y) u := fun u ↦
    (hasFDerivAt_id u).neg.sub_const (1 : Y)
  refine ⟨L_opt, h, H, F, u₀, u_star,
    ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ Y),
    one_ne_zero, isUnit_one, fun u _ ↦ analyticAt_id.neg.sub analyticAt_const,
    by simp [F, u_star], fun u hu ↦ by simpa [F, u_star, sub_eq_zero, neg_eq_iff_eq_neg] using hu,
    by rw [(hF_deriv u_star).fderiv]
       exact ⟨(Units.mk0 (-1 : ℝ) (by norm_num)) • ContinuousLinearEquiv.refl ℝ Y,
         by ext u r; simp; rfl⟩, ?_, ?_⟩
  · intro u heq
    have hcalc : homotopyOp L_opt h H F u₀ (1 / 2, u) = -((1 / 2 : ℝ) • (1 : Y)) := by
      rw [homotopyOp_apply]; ext r; simp [L_opt, h, H, u₀, F, smul_eq_mul]; ring
    rw [hcalc] at heq
    have hr := DFunLike.congr_fun heq ⟨0, Set.mem_univ _⟩; simp at hr
  · intro u ⟨e, he⟩
    have hsf : spatialFDeriv (𝕜 := ℝ) (homotopyOp L_opt h H F u₀) u (1 / 2) = 0 := by
      rw [spatialFDeriv_homotopyOp L_opt h H u₀ (1 / 2) (hF_deriv u).differentiableAt,
        (hF_deriv u).fderiv]
      ext v r; simp [L_opt, h, H, smul_eq_mul]; ring
    rw [hsf] at he
    have h1 : (1 : Y) = 0 := by simpa using DFunLike.congr_fun he (e.symm 1)
    have h0 := DFunLike.congr_fun h1 ⟨0, Set.mem_univ _⟩; simp at h0

/-- Even when `G : ℝ × ℝ → ℝ` is real-analytic in `ε` for each fixed `u` and `C^∞`-smooth in
`u` for each fixed `ε`, with everywhere invertible `spatialFDeriv`, the unique continuous
implicit curve `u : [0, 1] → ℝ` need not be real-analytic on `[0, 1]`. -/
theorem exists_smooth_implicit_not_analyticAt :
    ∃ G : ℝ × ℝ → ℝ,
      (∀ u : ℝ, AnalyticOnNhd ℝ (fun ε ↦ G (ε, u)) Set.univ) ∧
      (∀ ε : ℝ, ContDiff ℝ ∞ (fun u ↦ G (ε, u))) ∧ G (0, 0) = 0 ∧
      (∀ ε u : ℝ, (spatialFDeriv (𝕜 := ℝ) G u ε).IsInvertible) ∧
      ∃ u : ℝ → ℝ, Continuous u ∧ u (1 / 2) = 1 / 2 ∧ (∀ ε : ℝ, G (ε, u ε) = 0) ∧
        ¬ AnalyticAt ℝ u (1 / 2) := by
  let f : ℝ → ℝ := fun u ↦ u + expNegInvGlue (u - 1 / 2)
  let G : ℝ × ℝ → ℝ := fun p ↦ f p.2 - p.1
  have hf_cd : ContDiff ℝ ∞ f :=
    contDiff_id.add (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
  have hf_mono : StrictMono f := fun a b hab ↦ by
    have := expNegInvGlue.monotone (sub_le_sub_right hab.le (1 / 2 : ℝ)); dsimp only [f]; linarith
  have hf_deriv_pos : ∀ u : ℝ, 1 ≤ deriv f u := fun u ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    have hcd : DifferentiableAt ℝ expNegInvGlue (u - 1 / 2) :=
      (expNegInvGlue.contDiff.differentiable (n := ∞) (by simp)).differentiableAt
    have hd2 : HasDerivAt (fun x : ℝ ↦ expNegInvGlue (x - 1 / 2))
        (deriv expNegInvGlue (u - 1 / 2)) u := by
      convert hcd.hasDerivAt.comp u ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)) using 1
      · rfl
      · ring
    have hd_sum : deriv f u = 1 + deriv expNegInvGlue (u - 1 / 2) := by
      convert (hd1.add hd2).deriv using 1
    linarith [expNegInvGlue.monotone.deriv_nonneg (x := u - 1 / 2)]
  have hG_reg : ∀ ε u : ℝ, (spatialFDeriv (𝕜 := ℝ) G u ε).IsInvertible := fun ε u ↦ by
    have hG_diff : DifferentiableAt ℝ G (ε, u) :=
      (((hf_cd.comp contDiff_snd).sub contDiff_fst).differentiable (n := ∞)
        (by simp)).differentiableAt
    have hf_diff : DifferentiableAt ℝ f u :=
      (hf_cd.differentiable (n := ∞) (by simp)).differentiableAt
    have hsf_eq : spatialFDeriv (𝕜 := ℝ) G u ε = deriv f u • ContinuousLinearMap.id ℝ ℝ := by
      rw [← fderiv_timeSlice hG_diff, (hf_diff.hasDerivAt.sub_const ε).hasFDerivAt.fderiv]
      ext; simp [smul_eq_mul, mul_comm]
    rw [hsf_eq]
    exact ⟨(Units.mk0 (deriv f u) (by linarith [hf_deriv_pos u])) •
      ContinuousLinearEquiv.refl ℝ ℝ, by ext; simp [smul_eq_mul]⟩
  have hf_surj : Function.Surjective f := fun y ↦ by
    let a := min y (0 : ℝ); let b := max y (1 : ℝ)
    have hfa : f a ≤ y := by
      have h0 := expNegInvGlue.zero_of_nonpos (by linarith [min_le_right y (0 : ℝ)] : a - 1 / 2 ≤ 0)
      simp only [f, h0, add_zero]; exact min_le_left _ _
    have hfb : y ≤ f b := by
      have hb0 := expNegInvGlue.nonneg (b - 1 / 2); dsimp only [f]; linarith [le_max_left y (1 : ℝ)]
    exact (intermediate_value_Icc (le_trans (min_le_right _ _) (le_trans zero_le_one
      (le_max_right _ _))) hf_cd.continuous.continuousOn ⟨hfa, hfb⟩).imp fun _ h ↦ h.2
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective f hf_mono hf_surj; let u : ℝ → ℝ := e.symm
  have hu_apply : ∀ ε : ℝ, f (u ε) = ε := e.apply_symm_apply
  have hu_left : ∀ x : ℝ, u (f x) = x := e.symm_apply_apply
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]; intro ε₀; rw [Metric.continuousAt_iff]; intro r hr
    refine ⟨r, hr, fun ε hε ↦ ?_⟩; rw [Real.dist_eq] at hε ⊢
    have hmono_diff : ∀ x y : ℝ, x ≤ y → y - x ≤ f y - f x := fun x y hxy ↦ by
      have := expNegInvGlue.monotone (sub_le_sub_right hxy (1 / 2 : ℝ)); dsimp only [f]; linarith
    have hdist_le : |u ε - u ε₀| ≤ |ε - ε₀| := by
      rcases le_total (u ε₀) (u ε) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have h1 := hmono_diff (u ε₀) (u ε) hle; rw [hu_apply ε, hu_apply ε₀] at h1
        exact h1.trans (le_abs_self _)
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have h1 := hmono_diff (u ε) (u ε₀) hle; rw [hu_apply ε, hu_apply ε₀] at h1
        rw [abs_sub_comm]; exact h1.trans (le_abs_self _)
    exact hdist_le.trans_lt hε
  have hu_not_ana : ¬ AnalyticAt ℝ u (1 / 2) := fun hana ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_analyticAt ℝ u).mem_nhds hana)
    have hu_on : AnalyticOnNhd ℝ u (Metric.ball (1 / 2 : ℝ) δ) := fun z hz ↦ hball hz
    let z₀ : ℝ := 1 / 2 - δ / 2
    have hz₀_mem : z₀ ∈ Metric.ball (1 / 2 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [z₀]; exact ⟨by linarith, by linarith⟩
    have hev_id : u =ᶠ[𝓝 z₀] id := by
      filter_upwards [Iio_mem_nhds (show z₀ < 1 / 2 by dsimp [z₀]; linarith)] with ε hε
      have h0 := expNegInvGlue.zero_of_nonpos (by linarith [Set.mem_Iio.mp hε] : ε - 1 / 2 ≤ 0)
      have hfε : f ε = ε := by dsimp [f]; rw [h0, add_zero]
      simpa [hfε] using hu_left ε
    have heq_on := hu_on.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_id)
      (convex_ball _ _).isPreconnected hz₀_mem hev_id
    let ε₁ : ℝ := 1 / 2 + δ / 2
    have huε₁ : u ε₁ = ε₁ := heq_on (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [ε₁]; exact ⟨by linarith, by linarith⟩)
    have hfε₁ : f ε₁ = ε₁ := calc
      f ε₁ = f (u ε₁) := by rw [huε₁]
      _ = ε₁ := hu_apply ε₁
    have hglue0 : expNegInvGlue (δ / 2) = 0 := by
      have : ε₁ + expNegInvGlue (ε₁ - 1 / 2) = ε₁ := hfε₁
      rw [show ε₁ - 1 / 2 = δ / 2 by dsimp [ε₁]; ring] at this; linarith
    exact (expNegInvGlue.pos_of_pos (by linarith : 0 < δ / 2)).ne' hglue0
  exact ⟨G, fun u _ _ ↦ (analyticAt_const (v := f u)).sub analyticAt_id,
    fun ε ↦ hf_cd.sub contDiff_const, by simp [G, f], hG_reg, u, hu_cont,
    by simpa [f, expNegInvGlue.zero_of_nonpos (by norm_num : (1 / 2 : ℝ) - 1 / 2 ≤ 0)]
      using hu_left (1 / 2), fun ε ↦ by simp [G, hu_apply ε], hu_not_ana⟩

/-- A nonlinear curve `u : [0, 1] → ℝ` can have a closed graph in `ℝ × ℝ` without being
continuous on `[0, 1]`. -/
theorem exists_closed_graph_not_continuousOn_Icc :
    let u : ℝ → ℝ := fun ε ↦ if ε = 0 then 0 else ε⁻¹
    IsClosed {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = u p.1} ∧
      ¬ ContinuousOn u (Set.Icc (0 : ℝ) 1) := by
  let u : ℝ → ℝ := fun ε ↦ if ε = 0 then 0 else ε⁻¹
  have hset : {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = u p.1} =
      ({(0, 0)} ∪ {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 * p.2 = 1}) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Prod.ext_iff]
    constructor
    · rintro ⟨hp1, hp2⟩; by_cases h0 : p.1 = 0
      · left; exact ⟨h0, by simpa [u, h0] using hp2⟩
      · right; refine ⟨hp1, ?_⟩
        dsimp only [u] at hp2; split_ifs at hp2; rw [hp2, mul_inv_cancel₀ h0]
    · rintro (⟨h1, h2⟩ | ⟨hp1, hmul⟩)
      · exact ⟨by rw [h1]; exact Set.left_mem_Icc.mpr zero_le_one, by simp [u, h1, h2]⟩
      · have hne : p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hmul
        refine ⟨hp1, ?_⟩; dsimp only [u]; split_ifs with h0
        · exact absurd h0 hne
        · exact eq_inv_of_mul_eq_one_right hmul
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = u p.1} := by
    rw [hset]; exact isClosed_singleton.union ((isClosed_Icc.preimage continuous_fst).inter
      (isClosed_singleton.preimage (continuous_fst.mul continuous_snd)))
  have hnot : ¬ ContinuousOn u (Set.Icc (0 : ℝ) 1) := fun hcont ↦ by
    have hc := hcont 0 (Set.left_mem_Icc.mpr zero_le_one)
    have h0 : u 0 = 0 := by simp [u]
    rw [ContinuousWithinAt, h0] at hc
    have htend := hc.mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self))
    have hmul : Tendsto (fun ε : ℝ ↦ ε * u ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul htend
    have hev : (fun ε : ℝ ↦ ε * u ε) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε; simp [u, (ne_of_gt hε)]
    exact one_ne_zero (tendsto_const_nhds_iff.mp (hmul.congr' hev))
  exact ⟨hclosed, hnot⟩

/-- Uniqueness of a root `F u_star = 0` for a `C^∞` operator does not imply invertibility of
`fderiv ℝ F u_star`. -/
theorem exists_unique_root_not_isInvertible_fderiv (u_star : ℝ) :
    let F : ℝ → ℝ := fun u ↦ (u - u_star) ^ 3
    ContDiff ℝ ∞ F ∧ F u_star = 0 ∧ (∀ u, F u = 0 → u = u_star) ∧
      ¬ (fderiv ℝ F u_star).IsInvertible := by
  let F : ℝ → ℝ := fun u ↦ (u - u_star) ^ 3
  have hF_deriv : HasFDerivAt F (0 : ℝ →L[ℝ] ℝ) u_star := by
    have hpow := ((hasDerivAt_id u_star).sub_const u_star).pow 3
    convert hpow.hasFDerivAt using 1
    · ext x; simp [F]
    · simp
  refine ⟨(contDiff_id.sub contDiff_const).pow 3, by simp,
    fun u hu ↦ by simpa [sub_eq_zero] using hu, ?_⟩
  rintro ⟨e, he⟩; rw [hF_deriv.fderiv] at he; simpa using DFunLike.congr_fun he (e.symm 1)

end ErrataCounterexamples

end Papers.arxiv_2604_13063
