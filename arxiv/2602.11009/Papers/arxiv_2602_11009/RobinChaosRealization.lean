module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11009.Defs
public import Papers.arxiv_2602_11009.RobinPDE
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Papers.arxiv_2602_11009.DevaneyAndSplitting
import Papers.arxiv_2602_11009.RelativeChaosProperties
import Papers.arxiv_2602_11009.RobinComplexModes
import Papers.arxiv_2602_11009.RobinExpModes
import Papers.arxiv_2602_11009.RobinLaplaceTotality
import TauCeti.Analysis.Semigroups.Complexification
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Robin Semigroup Chaos Realization, Alternating-Window Witness, and Section 8 Errata

This module completes the formalization of Section 8 of `arXiv:2602.11009v1` for the boundary-driven
Robin reaction--diffusion--transport semigroup on $L^2(\mathbb{R}_+)$:
$$
  \partial_t u = \alpha \partial_{xx} u + \beta \partial_x u + \gamma u, \qquad
  \partial_x u(t, 0) + \kappa u(t, 0) = 0.
$$

## Main declarations

- `Papers.arxiv_2602_11009.effectiveReactionRate_one_six_eight`: evaluates $\rho = -1$ at
  $(\alpha, \beta, \gamma) = (1, 6, 8)$.
- `Papers.arxiv_2602_11009.robinSemigroup_devaneyChaotic_at_neg_rho`,
  `Papers.arxiv_2602_11009.erratum_robin_dsw_positive_rho_counterexample`: establishes Devaney
  chaos and norm-anchored relative chaos of the $(1, 6, 8, 0)$ Robin semigroup via the
  Desch--Schappacher--Webb criterion on its complexification, refuting the literal $\rho > 0$
  threshold claimed in Section 8.2.
- `Papers.arxiv_2602_11009.exists_robinSemigroup_alternating_energy_windows_witness`: constructs a
  classical initial state $u_0 \in D(A_R)$ and explicit dissipation/amplification window sequences
  jointly satisfying every hypothesis of
  `isRelativelyChaoticTrajectory_of_alternating_energy_windows`.
- `Papers.arxiv_2602_11009.erratum_kappa_dissipation_sign_counterexample`,
  `Papers.arxiv_2602_11009.erratum_fixed_shifted_robin_increasing_kappa_counterexample`: refutes
  the reversed $\kappa$-sign boundary dissipation claims in `rem:boundary_flux_meaning` and
  `prop:effective_reaction_energy`.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`):
  - Section 8.2 (`ABDPDES`, lines 1365--1401): DSW realization and $\rho > 0$ threshold.
  - Section 8.3 (lines 1403--1507): `rem:boundary_flux_meaning`,
    `prop:effective_reaction_energy`, and `thm:energy_relative_chaos`.

## Formalization Notes

1. In Section 8.2 (`Chaos_relative_Beyond_topolo.tex`, line 1380), the text asserts that Devaney
   chaos of $(A_R, D(A_R))$ via the Desch--Schappacher--Webb criterion can be concluded only when
   $\rho = \gamma - \beta^2 / (4\alpha) > 0$. At $(\alpha, \beta, \gamma, \kappa) = (1, 6, 8, 0)$,
   one has $\rho = 8 - 36 / 4 = -1 < 0$, yet the Robin semigroup is Devaney chaotic (and hence
   relatively chaotic) on $L^2(\mathbb{R}_+)$.
2. In Section 8.3 (`rem:boundary_flux_meaning`, line 1466, and `prop:effective_reaction_energy`,
   line 1478), the sign of the Robin boundary parameter $\kappa$ is reversed: because the boundary
   flux contribution in $\frac{1}{2}\frac{d}{dt}\|u(t)\|_{L^2}^2$ is $+\alpha\kappa (u(t, 0))^2$,
   $\kappa > 0$ injects boundary energy and $\kappa < 0$ enforces boundary dissipation. At
   $(\alpha, \beta, \gamma) = (1, 0, 0)$ ($\eta = \rho = 0$), $\kappa = 1 > 0$ admits the growing
   eigenmode $u_0(x) = e^{-x}$ with $\|S_+(t) u_0\|_{L^2} = e^t \|u_0\|_{L^2} \to +\infty$ and
   positive energy flux rate $1/2 > 0$, whereas $\kappa = -1 < 0$ yields a uniform contraction
   semigroup with nonpositive energy flux rate on all of $H^2(\mathbb{R}_+)$. Furthermore, when
   $\kappa + \eta = 0$ is held fixed ($\alpha = 1, \gamma = 0, \beta = 2\kappa$), increasing
   $\kappa$ from $0$ to $1$ decreases $\rho = -\kappa^2$ from $0$ to $-1$ rather than
   strengthening boundary damping independently of $\rho$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2602_11009

open TauCeti TauCeti.Semigroups

/-! ### Section 8.2: DSW / Devaney Chaos at $(\alpha, \beta, \gamma, \kappa) = (1, 6, 8, 0)$ -/

section RobinDSWRealization

private lemma nontrivial_l2PosHalfLine : Nontrivial L2PosHalfLine := by
  refine ⟨0, Wkp.value 2 (reExpH2 1 1 zero_lt_one), fun h ↦ ?_⟩
  have h0 : Wkp.value 2 (0 : H2PosHalfLine) = 0 := by rw [← Wkp.valueL_apply, map_zero]
  have htr := congrArg h2TraceVal (Wkp.ext 2 (h0.trans h))
  rw [map_zero, h2TraceVal_reExpH2] at htr
  norm_num at htr

private lemma separableSpace_complexification_l2 :
    TopologicalSpace.SeparableSpace (TauCeti.Complexification L2PosHalfLine) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have h2nd : SecondCountableTopology L2PosHalfLine := inferInstance
  have hsep : TopologicalSpace.SeparableSpace L2PosHalfLine :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  have hprod : TopologicalSpace.SeparableSpace (L2PosHalfLine × L2PosHalfLine) := inferInstance
  exact (TauCeti.Complexification.equivProd L2PosHalfLine).symm.surjective.denseRange.separableSpace
    (TauCeti.Complexification.equivProd L2PosHalfLine).symm.continuous

private lemma dense_image_of_continuous_surjective {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (π : E → F) (hcont : Continuous π) (hsurj : Function.Surjective π)
    {A : Set E} (hA : Dense A) : Dense (π '' A) := by
  rw [Dense] at hA ⊢
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  have hx : x ∈ closure A := hA x
  exact image_closure_subset_closure_image hcont ⟨x, hx, rfl⟩

private lemma isDevaneyChaotic_of_complexify
    (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hdevℂ : IsDevaneyChaoticSemigroup S.complexify) :
    IsDevaneyChaoticSemigroup S := by
  let π : TauCeti.Complexification L2PosHalfLine →L[ℝ] L2PosHalfLine :=
    TauCeti.Complexification.reCLM L2PosHalfLine
  have hsurj : Function.Surjective π := fun x ↦ ⟨TauCeti.Complexification.ofReal x, by simp [π]⟩
  have hintertwine : ∀ (t : ℝ) (w : TauCeti.Complexification L2PosHalfLine),
      π (S.complexify.realOperator t w) = S.realOperator t (π w) := by
    intro t w
    simp only [π, S.complexify_realOperator t, TauCeti.Complexification.reCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.complexify_apply_re]
  refine ⟨?_, ?_⟩
  · obtain ⟨w₀, hw₀⟩ := hdevℂ.1
    refine ⟨π w₀, (dense_image_of_continuous_surjective π π.continuous hsurj hw₀).mono ?_⟩
    rintro _ ⟨z, ⟨t, ht0, rfl⟩, rfl⟩
    exact ⟨t, ht0, (hintertwine t w₀).symm⟩
  · refine (dense_image_of_continuous_surjective π π.continuous hsurj hdevℂ.2).mono ?_
    rintro _ ⟨w, ⟨t₀, ht₀, hw_per⟩, rfl⟩
    exact ⟨t₀, ht₀, by rw [← hintertwine t₀ w, hw_per]⟩

/-- At $(\alpha, \beta, \gamma) = (1, 6, 8)$, the effective reaction rate
$\rho = \gamma - \beta^2 / (4\alpha)$ equals $-1 < 0$. -/
theorem effectiveReactionRate_one_six_eight :
    effectiveReactionRate 1 6 8 = -1 := by
  rw [effectiveReactionRate_def]
  norm_num

/-- **Devaney and relative chaos of the $(1, 6, 8, 0)$ Robin semigroup at $\rho = -1 < 0$**: any
$C_0$-semigroup `S` on $L^2(\mathbb{R}_+)$ generated by `robinOperator 1 6 8 0` is Devaney chaotic
and chaotic relative to the zero reference trajectory. -/
theorem robinSemigroup_devaneyChaotic_at_neg_rho
    (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator 1 6 8 0) :
    IsDevaneyChaoticSemigroup S ∧ IsRelativelyChaoticSemigroup S 0 := by
  have : TopologicalSpace.SeparableSpace (TauCeti.Complexification L2PosHalfLine) :=
    separableSpace_complexification_l2
  have : Nontrivial L2PosHalfLine := nontrivial_l2PosHalfLine
  have hSℂ : S.complexify.IsComplexLinear := S.isComplexLinear_complexify
  have hU_open : IsOpen robinSpectralBall := by
    rw [robinSpectralBall_def]
    exact Metric.isOpen_ball
  have hU_conn : IsPreconnected robinSpectralBall := by
    rw [robinSpectralBall_def]
    exact (convex_ball robinSpectralCenter (1 / 2)).isPreconnected
  have hz₀U : robinSpectralCenter ∈ robinSpectralBall := by
    rw [robinSpectralBall_def]
    exact Metric.mem_ball_self (by norm_num)
  have hf_eig : ∀ z ∈ robinSpectralBall,
      ∃ hz : robinEigenMode z ∈ (S.complexify.complexGenerator hSℂ).domain,
        robinEigenMode z ≠ 0 ∧
          S.complexify.complexGenerator hSℂ ⟨robinEigenMode z, hz⟩ = z • robinEigenMode z := by
    intro z hz
    have hgraph := robinEigenMode_mem_complexGenerator_graph S hgen hz
    rw [LinearPMap.mem_graph_iff] at hgraph
    obtain ⟨⟨y, hy_dom⟩, hy_eq, hAy⟩ := hgraph
    dsimp only at hy_eq hAy
    subst y
    exact ⟨hy_dom, robinEigenMode_ne_zero hz, hAy⟩
  have hdevℂ : IsDevaneyChaoticSemigroup S.complexify :=
    desch_schappacher_webb hSℂ hU_open hU_conn hz₀U robinSpectralCenter_re
      hf_eig differentiableOn_dual_robinEigenMode dense_span_robinEigenMode
  have hdev : IsDevaneyChaoticSemigroup S := isDevaneyChaotic_of_complexify S hdevℂ
  exact ⟨hdev, isRelativelyChaoticSemigroup_of_devaneyChaotic hdev (isReferenceTrajectory_zero S)⟩

/-- **Counterexample to the literal $\rho > 0$ requirement for DSW Devaney chaos**: at
$(\alpha, \beta, \gamma, \kappa) = (1, 6, 8, 0)$, the Robin semigroup exists and is Devaney
chaotic (and relatively chaotic) even though $\rho = \gamma - \beta^2 / (4\alpha) = -1 < 0$. -/
theorem erratum_robin_dsw_positive_rho_counterexample :
    ∃ S : StronglyContinuousSemigroup L2PosHalfLine,
      S.generator = robinOperator 1 6 8 0 ∧
      effectiveReactionRate 1 6 8 < 0 ∧
      IsDevaneyChaoticSemigroup S ∧
      IsRelativelyChaoticSemigroup S 0 := by
  obtain ⟨S, hgen⟩ := exists_semigroup_robinOperator zero_lt_one 6 8 0
  obtain ⟨hdev, hrel⟩ := robinSemigroup_devaneyChaotic_at_neg_rho S hgen
  exact ⟨S, hgen, by rw [effectiveReactionRate_one_six_eight]; norm_num, hdev, hrel⟩

end RobinDSWRealization

/-! ### Section 8.3: Joint Non-Vacuity of Alternating-Window Relative Chaos -/

section AlternatingWindowWitness

private lemma linearPMap_congr_apply {A B : L2PosHalfLine →ₗ.[ℝ] L2PosHalfLine} (h : A = B)
    (x : A.domain) (y : B.domain) (hxy : (x : L2PosHalfLine) = y) : A x = B y := by
  cases h; congr; exact Subtype.ext hxy

private lemma robinEnergyFluxRate_eq_inner_robinOperator (α β γ κ : ℝ)
    (xDom : (robinOperator α β γ κ).domain) (hut : (xDom : L2PosHalfLine) ∈ robinDomain κ) :
    robinEnergyFluxRate α β γ κ (robinDomainLift κ hut) =
      ⟪robinOperator α β γ κ xDom, (xDom : L2PosHalfLine)⟫_ℝ := by
  have hself := inner_robinOperator_self α β γ κ xDom
  have hlift_eq : robinDomainLift κ (coe_mem_robinDomain xDom) = robinDomainLift κ hut :=
    robinDomainLift_eq_of_value_eq κ _ (value_robinDomainLift κ hut)
  dsimp only at hself
  rw [hself, hlift_eq, robinEnergyFluxRate_def, value_robinDomainLift]
  ring

private lemma realOperator_resolvent_comm (S : StronglyContinuousSemigroup L2PosHalfLine)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (lam : ℝ) (hlam : ω < lam)
    (t : ℝ) (z : L2PosHalfLine) :
    S.realOperator t (S.resolvent hb lam hlam z) =
      S.resolvent hb lam hlam (S.realOperator t z) := by
  let R := S.resolvent hb lam hlam
  let y : L2PosHalfLine := R z
  have hy : y ∈ S.domain := S.resolvent_mem_domain hb lam hlam z
  have hty : S.realOperator t y ∈ S.domain := S.realOperator_mem_domain hy
  have hleft := S.resolventLeftInv hb lam hlam ⟨S.realOperator t y, hty⟩
  have hcomm := S.realOperator_generator_map (s := t) ⟨y, hy⟩
  have hright := S.resolventRightInv hb lam hlam z
  have harg : lam • S.realOperator t y -
      S.generator ⟨S.realOperator t y, by rw [S.generator_domain]; exact hty⟩ =
      S.realOperator t z := by
    rw [hcomm, ← (S.realOperator t).map_smul, ← (S.realOperator t).map_sub]
    exact congrArg (S.realOperator t) hright
  rw [harg] at hleft
  exact hleft.symm

private lemma exists_normalized_robin_eigenmode {w : ℝ} (hw1 : 0 < w) (hw2 : w < 3) :
    ∃ (u_m : L2PosHalfLine) (hu_m : u_m ∈ (robinOperator 1 6 8 0).domain),
      ‖u_m‖ = 1 ∧ robinOperator 1 6 8 0 ⟨u_m, hu_m⟩ = (w ^ 2 - 1) • u_m := by
  let c₁ : ℂ := ((3 + w : ℝ) : ℂ)
  let c₂ : ℂ := ((3 - w : ℝ) : ℂ)
  have hc₁ : 0 < c₁.re := by simp [c₁]; linarith
  have hc₂ : 0 < c₂.re := by simp [c₂]; linarith
  let u₁ : H2PosHalfLine := reExpH2 1 c₁ hc₁
  let u₂ : H2PosHalfLine := reExpH2 1 c₂ hc₂
  let U : H2PosHalfLine := (3 - w) • u₁ - (3 + w) • u₂
  have htr_val : h2TraceVal U = -2 * w := by
    dsimp [U, u₁, u₂]
    rw [map_sub, map_smul, map_smul, h2TraceVal_reExpH2, h2TraceVal_reExpH2]
    simp only [Complex.one_re, smul_eq_mul]
    ring
  have htr_der : h2TraceDeriv U = 0 := by
    dsimp [U, u₁, u₂]
    rw [map_sub, map_smul, map_smul, h2TraceDeriv_reExpH2, h2TraceDeriv_reExpH2]
    simp only [c₁, c₂, neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re, smul_eq_mul]
    ring
  have hbc : h2TraceDeriv U + 0 * h2TraceVal U = 0 := by rw [htr_der, zero_mul, add_zero]
  let v : L2PosHalfLine := Wkp.value 2 U
  have hv_ne : v ≠ 0 := by
    intro h0
    have hwkp0 : Wkp.value 2 (0 : H2PosHalfLine) = 0 := by rw [← Wkp.valueL_apply, map_zero]
    have hU0 : U = 0 := Wkp.ext 2 (h0.trans hwkp0.symm)
    have htr0 : h2TraceVal U = 0 := by rw [hU0, map_zero]
    linarith
  have hv_dom : v ∈ (robinOperator 1 6 8 0).domain := by
    rw [robinOperator_domain, mem_robinDomain_iff]
    exact ⟨U, hbc, rfl⟩
  have hsec_U : h2SecondDerivL2 U =
      (3 - w) • h2SecondDerivL2 u₁ - (3 + w) • h2SecondDerivL2 u₂ := by
    dsimp [U]; rw [map_sub, map_smul, map_smul]
  have hfo_U : Wkp.firstOrder 1 U =
      (3 - w) • Wkp.firstOrder 1 u₁ - (3 + w) • Wkp.firstOrder 1 u₂ := by
    dsimp [U]
    rw [← Wkp.firstOrderL_apply, map_sub, map_smul, map_smul,
      Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]
  have hgrad_U : W1p.gradient (Wkp.firstOrder 1 U) =
      (3 - w) • W1p.gradient (Wkp.firstOrder 1 u₁) -
        (3 + w) • W1p.gradient (Wkp.firstOrder 1 u₂) := by
    rw [hfo_U, ← W1p.gradientL_apply, map_sub, map_smul, map_smul,
      W1p.gradientL_apply, W1p.gradientL_apply]
  have hval_U : v = (3 - w) • Wkp.value 2 u₁ - (3 + w) • Wkp.value 2 u₂ := by
    dsimp [v, U]
    rw [← Wkp.valueL_apply, map_sub, map_smul, map_smul, Wkp.valueL_apply, Wkp.valueL_apply]
  have hdiff_U : (1 : ℝ) • h2SecondDerivL2 U + (6 : ℝ) • W1p.gradient (Wkp.firstOrder 1 U) +
      (8 : ℝ) • v = (w ^ 2 - 1) • v := by
    rw [hsec_U, hgrad_U, hval_U]
    have hd1 := robinDiff_reExpH2_real 1 6 8 (3 + w) (by linarith)
    have hd2 := robinDiff_reExpH2_real 1 6 8 (3 - w) (by linarith)
    dsimp only at hd1 hd2
    have h1_eq : (1 : ℝ) • h2SecondDerivL2 u₁ + (6 : ℝ) • W1p.gradient (Wkp.firstOrder 1 u₁) +
        (8 : ℝ) • Wkp.value 2 u₁ = (w ^ 2 - 1) • Wkp.value 2 u₁ := by convert hd1 using 2; ring
    have h2_eq : (1 : ℝ) • h2SecondDerivL2 u₂ + (6 : ℝ) • W1p.gradient (Wkp.firstOrder 1 u₂) +
        (8 : ℝ) • Wkp.value 2 u₂ = (w ^ 2 - 1) • Wkp.value 2 u₂ := by convert hd2 using 2; ring
    calc (1 : ℝ) • ((3 - w) • h2SecondDerivL2 u₁ - (3 + w) • h2SecondDerivL2 u₂) +
          (6 : ℝ) • ((3 - w) • W1p.gradient (Wkp.firstOrder 1 u₁) -
            (3 + w) • W1p.gradient (Wkp.firstOrder 1 u₂)) +
          (8 : ℝ) • ((3 - w) • Wkp.value 2 u₁ - (3 + w) • Wkp.value 2 u₂)
        = (3 - w) • ((1 : ℝ) • h2SecondDerivL2 u₁ + (6 : ℝ) • W1p.gradient (Wkp.firstOrder 1 u₁) +
            (8 : ℝ) • Wkp.value 2 u₁) -
          (3 + w) • ((1 : ℝ) • h2SecondDerivL2 u₂ + (6 : ℝ) • W1p.gradient (Wkp.firstOrder 1 u₂) +
            (8 : ℝ) • Wkp.value 2 u₂) := by module
      _ = (3 - w) • ((w ^ 2 - 1) • Wkp.value 2 u₁) - (3 + w) • ((w ^ 2 - 1) • Wkp.value 2 u₂) := by
          rw [h1_eq, h2_eq]
      _ = (w ^ 2 - 1) • ((3 - w) • Wkp.value 2 u₁ - (3 + w) • Wkp.value 2 u₂) := by module
  have hv_eig : robinOperator 1 6 8 0 ⟨v, hv_dom⟩ = (w ^ 2 - 1) • v := by
    rw [robinOperator_apply_of_value_eq 1 6 8 0 ⟨v, hv_dom⟩ (rfl : Wkp.value 2 U = v)]
    exact hdiff_U
  let u_m : L2PosHalfLine := (‖v‖⁻¹) • v
  have hu_m_dom : u_m ∈ (robinOperator 1 6 8 0).domain :=
    (robinOperator 1 6 8 0).domain.smul_mem (‖v‖⁻¹) hv_dom
  refine ⟨u_m, hu_m_dom, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · have hsub : (⟨u_m, hu_m_dom⟩ : (robinOperator 1 6 8 0).domain) = (‖v‖⁻¹) • ⟨v, hv_dom⟩ := rfl
    rw [hsub, (robinOperator 1 6 8 0).map_smul, hv_eig, smul_smul, mul_comm, ← smul_smul]

private lemma exists_time_ge_dist_lt (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hnot_fd : ¬ FiniteDimensional ℝ L2PosHalfLine) {v₀ : L2PosHalfLine}
    (hv₀ : Dense {y : L2PosHalfLine | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t v₀ = y})
    (target : L2PosHalfLine) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t₀ : ℝ, max T 0 ≤ t₀ ∧ dist (S.realOperator t₀ v₀) target < ε := by
  let K : Set L2PosHalfLine := (fun t : ℝ ↦ S.realOperator t v₀) '' Set.Icc 0 (max T 0)
  have hK : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (S.continuous_realOperator_apply v₀).continuousOn
  have hW_ne : (Metric.ball target ε \ K).Nonempty := by
    by_contra! hempty
    have hsub : Metric.closedBall target (ε / 2) ⊆ K := by
      intro x hx
      by_contra hxK
      have hx_mem : x ∈ Metric.ball target ε \ K :=
        ⟨Metric.closedBall_subset_ball (half_lt_self hε) hx, hxK⟩
      rw [hempty] at hx_mem
      simp at hx_mem
    have hcb : IsCompact (Metric.closedBall target (ε / 2)) :=
      hK.of_isClosed_subset Metric.isClosed_closedBall hsub
    exact hnot_fd (FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hε) hcb)
  obtain ⟨_, ⟨ht_ball, ht_notK⟩, ⟨t₀, ht₀0, rfl⟩⟩ :=
    hv₀.inter_open_nonempty _ (Metric.isOpen_ball.sdiff hK.isClosed) hW_ne
  have ht₀_gt : max T 0 < t₀ := by
    by_contra! hle
    exact ht_notK ⟨t₀, ⟨ht₀0, hle⟩, rfl⟩
  exact ⟨t₀, ht₀_gt.le, Metric.mem_ball.mp ht_ball⟩

private lemma robin_eigenmode_window (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator 1 6 8 0)
    (hnot_fd : ¬ FiniteDimensional ℝ L2PosHalfLine)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M)
    {v₀ : L2PosHalfLine}
    (hv₀ : Dense {y : L2PosHalfLine | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t v₀ = y})
    {u_m : L2PosHalfLine} (hu_m_dom : u_m ∈ (robinOperator 1 6 8 0).domain)
    (hu_m_norm : ‖u_m‖ = 1) {lam : ℝ} (hlam_ge : -1 ≤ lam)
    (hu_m_eig : robinOperator 1 6 8 0 ⟨u_m, hu_m_dom⟩ = lam • u_m)
    {r : ℝ} (hr : 0 < r) (T : ℝ) :
    let lam0 := max ω 3 + 1
    let hlam : ω < lam0 := lt_of_le_of_lt (le_max_left ω 3) (lt_add_one _)
    let u₀ := S.resolvent hb lam0 hlam v₀
    ∃ t₀ : ℝ, max T 0 ≤ t₀ ∧
      (1 / 2 : ℝ) * r ≤ ‖S.realOperator t₀ u₀‖ ∧
      ‖S.realOperator t₀ u₀‖ ≤ 2 * r ∧
      ∀ (t : ℝ) (hut : S.realOperator t u₀ ∈ robinDomain 0), t ∈ Set.Icc t₀ (t₀ + 1) →
        (lam - 1 / 4) * ‖S.realOperator t u₀‖ ^ 2 ≤
          robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) ∧
        robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) ≤
          (lam + 1 / 4) * ‖S.realOperator t u₀‖ ^ 2 := by
  intro lam0 hlam u₀
  let R := S.resolvent hb lam0 hlam
  let y_m : L2PosHalfLine := (lam0 - lam) • u_m
  have hu_m_S : u_m ∈ S.domain := by
    rw [S.generator_domain.symm, hgen]
    exact hu_m_dom
  have hgen_um : S.generator ⟨u_m, by simpa [S.generator_domain] using hu_m_S⟩ = lam • u_m :=
    (linearPMap_congr_apply hgen _ ⟨u_m, hu_m_dom⟩ rfl).trans hu_m_eig
  have hR_ym : R y_m = u_m := by
    have hleft := S.resolventLeftInv hb lam0 hlam ⟨u_m, hu_m_S⟩
    rw [hgen_um, ← sub_smul] at hleft
    exact hleft
  have horb_ym : ∀ s : ℝ, 0 ≤ s → S.realOperator s y_m = Real.exp (lam * s) • y_m := by
    intro s hs
    have horb_um := realOperator_eq_exp_smul_of_real_eigenvec S hu_m_S lam hgen_um s hs
    dsimp [y_m]
    rw [(S.realOperator s).map_smul, horb_um, smul_smul, mul_comm, ← smul_smul]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
  have hlam_sub_pos : 0 < lam0 - ω := sub_pos.mpr hlam
  let C_R : ℝ := M / (lam0 - ω)
  have hCR_pos : 0 < C_R := div_pos hM_pos hlam_sub_pos
  have hR_norm : ‖R‖ ≤ C_R := S.resolvent_norm_le hb lam0 hlam
  let K : ℝ := (|lam0 - lam| + 1) * C_R + 1
  have hK_ge1 : 1 ≤ K := by dsimp [K]; nlinarith [abs_nonneg (lam0 - lam)]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have hCR_le_K : C_R ≤ K := by dsimp [K]; nlinarith [abs_nonneg (lam0 - lam)]
  have hmul_le_K : |lam0 - lam| * C_R + 1 ≤ K := by dsimp [K]; linarith
  let C_S : ℝ := M * Real.exp (max ω 0)
  have hCS_ge1 : 1 ≤ C_S := by
    have hexp1 : 1 ≤ Real.exp (max ω 0) := Real.one_le_exp (le_max_right ω 0)
    nlinarith [hb.one_le]
  have hCS_pos : 0 < C_S := lt_of_lt_of_le zero_lt_one hCS_ge1
  have hS_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖S.realOperator s‖ ≤ C_S := by
    intro s hs
    refine (hb.bound s hs.1).trans ?_
    have hωs : ω * s ≤ max ω 0 := by
      calc ω * s ≤ max ω 0 * s := mul_le_mul_of_nonneg_right (le_max_left ω 0) hs.1
        _ ≤ max ω 0 * 1 := mul_le_mul_of_nonneg_left hs.2 (le_max_right ω 0)
        _ = max ω 0 := mul_one _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hωs) hM_pos.le
  let ε : ℝ := r / (24 * K * C_S)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨t₀, ht₀, hdist⟩ := exists_time_ge_dist_lt S hnot_fd hv₀ (r • y_m) hε_pos T
  have ht₀_nonneg : 0 ≤ t₀ := (le_max_right T 0).trans ht₀
  let δ₀ : L2PosHalfLine := S.realOperator t₀ v₀ - r • y_m
  have hδ₀_norm : ‖δ₀‖ < ε := by simpa [δ₀, dist_eq_norm] using hdist
  have hexp_third : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) hexp1.le
  have hwindow : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let t := t₀ + s
      let r_s := r * Real.exp (lam * s)
      (1 / 2 : ℝ) * r_s ≤ ‖S.realOperator t u₀‖ ∧
      ‖S.realOperator t u₀‖ ≤ 2 * r_s ∧
      ∀ hut : S.realOperator t u₀ ∈ robinDomain 0,
        (lam - 1 / 4) * ‖S.realOperator t u₀‖ ^ 2 ≤
          robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) ∧
        robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) ≤
          (lam + 1 / 4) * ‖S.realOperator t u₀‖ ^ 2 := by
    intro s hs t r_s
    have hrs_pos : 0 < r_s := mul_pos hr (Real.exp_pos _)
    have hrs_ge : r / 3 ≤ r_s := by
      have hlams : -1 ≤ lam * s := by nlinarith [hs.1, hs.2]
      calc r / 3 = r * (1 / 3) := by ring
        _ ≤ r * Real.exp (-1) := mul_le_mul_of_nonneg_left hexp_third hr.le
        _ ≤ r * Real.exp (lam * s) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlams) hr.le
    let δ_s : L2PosHalfLine := S.realOperator s δ₀
    have hv_t : S.realOperator t v₀ = r_s • y_m + δ_s := by
      have ht_eq : t = s + t₀ := add_comm t₀ s
      have hv_t₀ : S.realOperator t₀ v₀ = r • y_m + δ₀ := (add_sub_cancel _ _).symm
      rw [ht_eq, S.realOperator_add_apply s t₀ hs.1 ht₀_nonneg, hv_t₀,
        (S.realOperator s).map_add, (S.realOperator s).map_smul, horb_ym s hs.1,
        smul_smul]
    have hδs_norm : ‖δ_s‖ ≤ r_s / (8 * K) := by
      calc ‖δ_s‖ ≤ ‖S.realOperator s‖ * ‖δ₀‖ := (S.realOperator s).le_opNorm δ₀
        _ ≤ C_S * ε := mul_le_mul (hS_bound s hs) hδ₀_norm.le (norm_nonneg _) hCS_pos.le
        _ = (r / 3) / (8 * K) := by dsimp [ε]; field_simp [hK_pos.ne', hCS_pos.ne']; ring
        _ ≤ r_s / (8 * K) := div_le_div_of_nonneg_right hrs_ge (by positivity)
    let η : L2PosHalfLine := R δ_s
    have hη_norm : ‖η‖ ≤ r_s / 8 := by
      calc ‖η‖ ≤ ‖R‖ * ‖δ_s‖ := R.le_opNorm δ_s
        _ ≤ C_R * (r_s / (8 * K)) := mul_le_mul hR_norm hδs_norm (norm_nonneg _) hCR_pos.le
        _ ≤ K * (r_s / (8 * K)) := mul_le_mul_of_nonneg_right hCR_le_K (by positivity)
        _ = r_s / 8 := by field_simp [hK_pos.ne']
    have hu_t : S.realOperator t u₀ = r_s • u_m + η := by
      dsimp only [u₀]
      rw [realOperator_resolvent_comm S hb lam0 hlam t v₀, hv_t, map_add, map_smul, hR_ym]
    have hrm_norm : ‖r_s • u_m‖ = r_s := by
      rw [norm_smul, Real.norm_of_nonneg hrs_pos.le, hu_m_norm, mul_one]
    have hu_ge : (1 / 2 : ℝ) * r_s ≤ ‖S.realOperator t u₀‖ := by
      have htri : ‖r_s • u_m‖ ≤ ‖r_s • u_m + η‖ + ‖η‖ := norm_le_add_norm_add _ _
      rw [hu_t]
      linarith
    have hu_le : ‖S.realOperator t u₀‖ ≤ 2 * r_s := by
      rw [hu_t]
      have htri := norm_add_le (r_s • u_m) η
      linarith
    refine ⟨hu_ge, hu_le, fun hut ↦ ?_⟩
    let xDom : (robinOperator 1 6 8 0).domain :=
      ⟨S.realOperator t u₀, (robinOperator_domain 1 6 8 0).symm ▸ hut⟩
    have hflux_eq : robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) =
        lam0 * ‖S.realOperator t u₀‖ ^ 2 - ⟪S.realOperator t v₀, S.realOperator t u₀⟫_ℝ := by
      rw [robinEnergyFluxRate_eq_inner_robinOperator 1 6 8 0 xDom hut]
      have hut_eq : S.realOperator t u₀ = R (S.realOperator t v₀) :=
        realOperator_resolvent_comm S hb lam0 hlam t v₀
      have hright := S.resolventRightInv hb lam0 hlam (S.realOperator t v₀)
      have hgen_ut : robinOperator 1 6 8 0 xDom =
          lam0 • S.realOperator t u₀ - S.realOperator t v₀ := by
        have hgen_eq := linearPMap_congr_apply hgen
          ⟨R (S.realOperator t v₀), by
            rw [S.generator_domain]
            exact S.resolvent_mem_domain hb lam0 hlam (S.realOperator t v₀)⟩
          xDom hut_eq.symm
        rw [hgen_eq, ← hut_eq] at hright
        calc robinOperator 1 6 8 0 xDom
            = lam0 • S.realOperator t u₀ -
                (lam0 • S.realOperator t u₀ - robinOperator 1 6 8 0 xDom) := by abel
          _ = lam0 • S.realOperator t u₀ - S.realOperator t v₀ := by rw [hright]
      dsimp only [xDom]
      rw [hgen_ut, inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    have hres_diff : (lam0 - lam) • S.realOperator t u₀ - S.realOperator t v₀ =
        (lam0 - lam) • η - δ_s := by
      rw [hu_t, hv_t, smul_add, smul_smul, mul_comm (lam0 - lam) r_s, ← smul_smul]
      abel
    have habs_diff : |robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) -
        lam * ‖S.realOperator t u₀‖ ^ 2| ≤ (1 / 4 : ℝ) * ‖S.realOperator t u₀‖ ^ 2 := by
      have hid : robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) -
          lam * ‖S.realOperator t u₀‖ ^ 2 =
          ⟪(lam0 - lam) • η - δ_s, S.realOperator t u₀⟫_ℝ := by
        rw [hflux_eq, ← hres_diff, inner_sub_left, inner_smul_left, conj_trivial,
          real_inner_self_eq_norm_sq]
        ring
      rw [hid]
      have hcs : |⟪(lam0 - lam) • η - δ_s, S.realOperator t u₀⟫_ℝ| ≤
          ‖(lam0 - lam) • η - δ_s‖ * ‖S.realOperator t u₀‖ :=
        abs_real_inner_le_norm _ _
      have hnorm_err : ‖(lam0 - lam) • η - δ_s‖ ≤ (1 / 4 : ℝ) * ‖S.realOperator t u₀‖ := by
        have htri : ‖(lam0 - lam) • η - δ_s‖ ≤ ‖(lam0 - lam) • η‖ + ‖δ_s‖ := norm_sub_le _ _
        have hsm : ‖(lam0 - lam) • η‖ = |lam0 - lam| * ‖η‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        have hη_step : |lam0 - lam| * ‖η‖ ≤ |lam0 - lam| * (C_R * ‖δ_s‖) :=
          mul_le_mul_of_nonneg_left (R.le_opNorm δ_s |>.trans
            (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _))) (abs_nonneg _)
        calc ‖(lam0 - lam) • η - δ_s‖
            ≤ (|lam0 - lam| * C_R + 1) * ‖δ_s‖ := by linarith
          _ ≤ K * (r_s / (8 * K)) := mul_le_mul hmul_le_K hδs_norm (norm_nonneg _) hK_pos.le
          _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * r_s) := by field_simp [hK_pos.ne']; ring
          _ ≤ (1 / 4 : ℝ) * ‖S.realOperator t u₀‖ :=
              mul_le_mul_of_nonneg_left hu_ge (by norm_num)
      calc |⟪(lam0 - lam) • η - δ_s, S.realOperator t u₀⟫_ℝ|
          ≤ ‖(lam0 - lam) • η - δ_s‖ * ‖S.realOperator t u₀‖ := hcs
        _ ≤ ((1 / 4 : ℝ) * ‖S.realOperator t u₀‖) * ‖S.realOperator t u₀‖ :=
            mul_le_mul_of_nonneg_right hnorm_err (norm_nonneg _)
        _ = (1 / 4 : ℝ) * ‖S.realOperator t u₀‖ ^ 2 := by ring
    rw [abs_sub_le_iff] at habs_diff
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hu₀_ge, hu₀_le, _⟩ := hwindow 0 ⟨le_rfl, zero_le_one⟩
  simp only [add_zero, mul_zero, Real.exp_zero, mul_one] at hu₀_ge hu₀_le
  refine ⟨t₀, ht₀, hu₀_ge, hu₀_le, fun t hut ht ↦ ?_⟩
  have hs : t - t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  have hwt := hwindow (t - t₀) hs
  have heq_t : t₀ + (t - t₀) = t := add_sub_cancel t₀ t
  rw [heq_t] at hwt
  exact hwt.2.2 hut

/-- **Joint non-vacuity of alternating-window relative chaos**: for the $(1, 6, 8, 0)$ Robin
semigroup `S` on $L^2(\mathbb{R}_+)$, there exist a classical initial state `u₀ ∈ robinDomain 0`
and explicit dissipation/amplification window sequences `a, b, ν, c, d, μ : ℕ → ℝ` jointly
satisfying every hypothesis of `isRelativelyChaoticTrajectory_of_alternating_energy_windows` and
yielding `IsRelativelyChaoticTrajectory S u₀ 0`. -/
theorem exists_robinSemigroup_alternating_energy_windows_witness
    (S : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen : S.generator = robinOperator 1 6 8 0) :
    ∃ (u₀ : L2PosHalfLine) (_ : u₀ ∈ robinDomain 0) (a b ν c d μ : ℕ → ℝ),
      (∀ n, 0 ≤ a n) ∧ (∀ n, a n ≤ b n) ∧ Filter.Tendsto b Filter.atTop Filter.atTop ∧
      (∀ (n : ℕ) (t : ℝ) (hut : S.realOperator t u₀ ∈ robinDomain 0),
        t ∈ Set.Icc (a n) (b n) →
        robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) ≤
          -ν n * ‖S.realOperator t u₀‖ ^ 2) ∧
      Filter.Tendsto
        (fun n ↦ Real.exp (-ν n * (b n - a n)) * ‖S.realOperator (a n) u₀‖)
        Filter.atTop (nhds 0) ∧
      (∀ n, 0 ≤ c n) ∧ (∀ n, c n ≤ d n) ∧ Filter.Tendsto d Filter.atTop Filter.atTop ∧
      (∀ (n : ℕ) (t : ℝ) (hut : S.realOperator t u₀ ∈ robinDomain 0),
        t ∈ Set.Icc (c n) (d n) →
        μ n * ‖S.realOperator t u₀‖ ^ 2 ≤
          robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut)) ∧
      Filter.Tendsto
        (fun n ↦ Real.exp (μ n * (d n - c n)) * ‖S.realOperator (c n) u₀‖)
        Filter.atTop Filter.atTop ∧
      IsRelativelyChaoticTrajectory S u₀ 0 := by
  obtain ⟨hdev, hrel⟩ := robinSemigroup_devaneyChaotic_at_neg_rho S hgen
  obtain ⟨v₀, hv₀⟩ := hdev.1
  have hnot_fd : ¬ FiniteDimensional ℝ L2PosHalfLine := by
    intro hfd
    obtain ⟨w₀, _, hw₀⟩ := hrel.inter_open_nonempty Set.univ isOpen_univ ⟨0, trivial⟩
    exact not_exists_relativelyChaoticTrajectory_of_finiteDimensional S w₀ 0 hw₀
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let lam0 : ℝ := max ω 3 + 1
  have hlam : ω < lam0 := lt_of_le_of_lt (le_max_left ω 3) (lt_add_one _)
  let u₀ : L2PosHalfLine := S.resolvent hb lam0 hlam v₀
  have hu₀ : u₀ ∈ robinDomain 0 := by
    rw [← robinOperator_domain 1 6 8 0, ← hgen, S.generator_domain]
    exact S.resolvent_mem_domain hb lam0 hlam v₀
  obtain ⟨u_d, hu_d_dom, hu_d_norm, hu_d_eig⟩ :=
    exists_normalized_robin_eigenmode (w := 1 / 2) (by norm_num) (by norm_num)
  have hu_d_eig' : robinOperator 1 6 8 0 ⟨u_d, hu_d_dom⟩ = (-3 / 4 : ℝ) • u_d := by
    convert hu_d_eig using 2; norm_num
  obtain ⟨u_a, hu_a_dom, hu_a_norm, hu_a_eig⟩ :=
    exists_normalized_robin_eigenmode (w := 2) (by norm_num) (by norm_num)
  have hu_a_eig' : robinOperator 1 6 8 0 ⟨u_a, hu_a_dom⟩ = (3 : ℝ) • u_a := by
    convert hu_a_eig using 2; norm_num
  have hd_step : ∀ n : ℕ, ∃ t₀ : ℝ, (n : ℝ) ≤ t₀ ∧
      ‖S.realOperator t₀ u₀‖ ≤ 2 * (1 / ((n : ℝ) + 1)) ∧
      ∀ (t : ℝ) (hut : S.realOperator t u₀ ∈ robinDomain 0), t ∈ Set.Icc t₀ (t₀ + 1) →
        robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) ≤
          -(1 / 2 : ℝ) * ‖S.realOperator t u₀‖ ^ 2 := by
    intro n
    obtain ⟨t₀, ht₀, _, hu_le, hwin⟩ := robin_eigenmode_window S hgen hnot_fd hb hv₀
      hu_d_dom hu_d_norm (by norm_num : (-1 : ℝ) ≤ -3 / 4) hu_d_eig'
      (by positivity : 0 < 1 / ((n : ℝ) + 1)) (n : ℝ)
    refine ⟨t₀, (le_max_left (n : ℝ) 0).trans ht₀, hu_le, fun t hut ht ↦ ?_⟩
    have hle := (hwin t hut ht).2
    nlinarith [sq_nonneg ‖S.realOperator t u₀‖]
  have ha_step : ∀ n : ℕ, ∃ t₀ : ℝ, (n : ℝ) ≤ t₀ ∧
      (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ ‖S.realOperator t₀ u₀‖ ∧
      ∀ (t : ℝ) (hut : S.realOperator t u₀ ∈ robinDomain 0), t ∈ Set.Icc t₀ (t₀ + 1) →
        (1 : ℝ) * ‖S.realOperator t u₀‖ ^ 2 ≤
          robinEnergyFluxRate 1 6 8 0 (robinDomainLift 0 hut) := by
    intro n
    obtain ⟨t₀, ht₀, hu_ge, _, hwin⟩ := robin_eigenmode_window S hgen hnot_fd hb hv₀
      hu_a_dom hu_a_norm (by norm_num : (-1 : ℝ) ≤ 3) hu_a_eig'
      (by positivity : 0 < (n : ℝ) + 1) (n : ℝ)
    refine ⟨t₀, (le_max_left (n : ℝ) 0).trans ht₀, hu_ge, fun t hut ht ↦ ?_⟩
    have hge := (hwin t hut ht).1
    nlinarith [sq_nonneg ‖S.realOperator t u₀‖]
  choose a ha_ge ha_norm hdiss_raw using hd_step
  choose c hc_ge hc_norm hamp_raw using ha_step
  let b : ℕ → ℝ := fun n ↦ a n + 1
  let ν : ℕ → ℝ := fun _ ↦ 1 / 2
  let d : ℕ → ℝ := fun n ↦ c n + 1
  let μ : ℕ → ℝ := fun _ ↦ 1
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ (Nat.cast_nonneg n).trans (ha_ge n)
  have hab : ∀ n, a n ≤ b n := fun n ↦ by dsimp [b]; linarith
  have hb_top : Filter.Tendsto b Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ (ha_ge n).trans (hab n)) tendsto_natCast_atTop_atTop
  have hdiss_lim : Filter.Tendsto
      (fun n ↦ Real.exp (-ν n * (b n - a n)) * ‖S.realOperator (a n) u₀‖)
      Filter.atTop (nhds 0) := by
    have hlim0 : Filter.Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim0
    have hexp_le : Real.exp (-ν n * (b n - a n)) ≤ 1 := by
      dsimp [ν, b]
      rw [add_sub_cancel_left]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    calc Real.exp (-ν n * (b n - a n)) * ‖S.realOperator (a n) u₀‖
        ≤ 1 * (2 * (1 / ((n : ℝ) + 1))) :=
          mul_le_mul hexp_le (ha_norm n) (norm_nonneg _) zero_le_one
      _ = 2 * (1 / ((n : ℝ) + 1)) := one_mul _
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ (Nat.cast_nonneg n).trans (hc_ge n)
  have hcd : ∀ n, c n ≤ d n := fun n ↦ by dsimp [d]; linarith
  have hd_top : Filter.Tendsto d Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ (hc_ge n).trans (hcd n)) tendsto_natCast_atTop_atTop
  have hamp_lim : Filter.Tendsto
      (fun n ↦ Real.exp (μ n * (d n - c n)) * ‖S.realOperator (c n) u₀‖)
      Filter.atTop Filter.atTop := by
    have hlim_inf : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) + 1))
        Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    refine Filter.tendsto_atTop_mono (fun n ↦ ?_) hlim_inf
    have hexp_ge : 1 ≤ Real.exp (μ n * (d n - c n)) := by
      dsimp [μ, d]
      rw [add_sub_cancel_left]
      exact Real.one_le_exp (by norm_num)
    calc (1 / 2 : ℝ) * ((n : ℝ) + 1)
        = 1 * ((1 / 2 : ℝ) * ((n : ℝ) + 1)) := (one_mul _).symm
      _ ≤ Real.exp (μ n * (d n - c n)) * ‖S.realOperator (c n) u₀‖ :=
          mul_le_mul hexp_ge (hc_norm n) (by positivity) (Real.exp_pos _).le
  exact ⟨u₀, hu₀, a, b, ν, c, d, μ, ha_nonneg, hab, hb_top, hdiss_raw, hdiss_lim,
    hc_nonneg, hcd, hd_top, hamp_raw, hamp_lim,
    isRelativelyChaoticTrajectory_of_alternating_energy_windows 1 6 8 0 S hgen hu₀
      ha_nonneg hab hb_top hdiss_raw hdiss_lim hc_nonneg hcd hd_top hamp_raw hamp_lim⟩

end AlternatingWindowWitness

/-! ### Section 8.3: Errata on Boundary Dissipation Sign -/

section KappaDissipationSignErrata

/-- **Counterexample to the reversed $\kappa$-sign boundary dissipation claim**: at
$(\alpha, \beta, \gamma) = (1, 0, 0)$ (where $\eta = 0$ and $\rho = 0$), taking $\kappa = 1 > 0$
produces an eigenmode $u_0(x) = e^{-x} \in D(A_R)$ with strictly positive boundary energy injection
`robinEnergyFluxRate 1 0 0 1 U₀ = 1 / 2` and unbounded exponential growth
$\|S_+(t) u_0\|_{L^2} = e^t \|u_0\|_{L^2} \to +\infty$, whereas $\kappa = -1 < 0$ yields a
uniform contraction semigroup with nonpositive energy flux rate on all of $H^2(\mathbb{R}_+)$
(refuting `rem:boundary_flux_meaning` and `prop:effective_reaction_energy`). -/
theorem erratum_kappa_dissipation_sign_counterexample
    (Spos Sneg : StronglyContinuousSemigroup L2PosHalfLine)
    (hgen_pos : Spos.generator = robinOperator 1 0 0 1)
    (hgen_neg : Sneg.generator = robinOperator 1 0 0 (-1)) :
    driftExponent 1 0 = 0 ∧
    effectiveReactionRate 1 0 0 = 0 ∧
    (∃ U₀ : H2PosHalfLine,
      h2TraceDeriv U₀ + 1 * h2TraceVal U₀ = 0 ∧
      Wkp.value 2 U₀ ≠ 0 ∧
      robinEnergyFluxRate 1 0 0 1 U₀ = 1 / 2 ∧
      (∀ t : ℝ, 0 ≤ t → Spos.realOperator t (Wkp.value 2 U₀) = Real.exp t • Wkp.value 2 U₀) ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖Spos.realOperator t (Wkp.value 2 U₀)‖)
        Filter.atTop Filter.atTop) ∧
    (∀ V : H2PosHalfLine, robinEnergyFluxRate 1 0 0 (-1) V ≤ 0) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ v : L2PosHalfLine, ‖Sneg.realOperator t v‖ ≤ ‖v‖) := by
  have hη : driftExponent 1 0 = 0 := by rw [driftExponent_def]; norm_num
  have hρ : effectiveReactionRate 1 0 0 = 0 := by rw [effectiveReactionRate_def]; norm_num
  let U₀ : H2PosHalfLine := reExpH2 1 1 zero_lt_one
  let u₀ : L2PosHalfLine := Wkp.value 2 U₀
  have htr_val : h2TraceVal U₀ = 1 := by dsimp [U₀]; rw [h2TraceVal_reExpH2]; norm_num
  have htr_der : h2TraceDeriv U₀ = -1 := by dsimp [U₀]; rw [h2TraceDeriv_reExpH2]; norm_num
  have hbc : h2TraceDeriv U₀ + 1 * h2TraceVal U₀ = 0 := by linarith
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hwkp0 : Wkp.value 2 (0 : H2PosHalfLine) = 0 := by rw [← Wkp.valueL_apply, map_zero]
    have hU0 : U₀ = 0 := Wkp.ext 2 (h0.trans hwkp0.symm)
    have htr0 : h2TraceVal U₀ = 0 := by rw [hU0, map_zero]
    linarith
  have hgrad_neg : W1p.gradient (Wkp.firstOrder 1 U₀) = -u₀ := by
    let f1 : L2PosHalfLine := (memLp_reExpFun 1 1 zero_lt_one).toLp _
    have hu₀_f1 : u₀ = f1 := value_reExpH2 1 1 zero_lt_one
    rw [hu₀_f1]
    dsimp [U₀]
    rw [gradient_reExpH2]
    apply Lp.ext
    filter_upwards [(memLp_reExpFun (-1 * 1) 1 zero_lt_one).coeFn_toLp,
      Lp.coeFn_neg f1, (memLp_reExpFun 1 1 zero_lt_one).coeFn_toLp] with x hx1 hxneg hx2
    dsimp [f1] at hxneg ⊢
    rw [hx1, hxneg, hx2]
    simp only [reExpFun_apply, neg_mul, one_mul, Complex.neg_re]
  have hnorm_sq : ‖u₀‖ ^ 2 = 1 / 2 := by
    have hibp := integral_gradient_mul_add_value_mul_gradient
      (Wkp.firstOrder 1 U₀) (Wkp.firstOrder 1 U₀)
    have hv : W1p.value (Wkp.firstOrder 1 U₀) = u₀ := Wkp.value_firstOrder 1 U₀
    have htr : halfLineTraceZero (Wkp.firstOrder 1 U₀) = 1 :=
      (h2TraceVal_apply U₀).symm.trans htr_val
    rw [hv, hgrad_neg, htr, inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq] at hibp
    linarith
  have hgrad_sq : ‖W1p.gradient (Wkp.firstOrder 1 U₀)‖ ^ 2 = 1 / 2 := by
    rw [hgrad_neg, norm_neg, hnorm_sq]
  have hflux_pos : robinEnergyFluxRate 1 0 0 1 U₀ = 1 / 2 := by
    rw [robinEnergyFluxRate_def, hgrad_sq, htr_val]
    change -1 * (1 / 2) + 1 * 1 * 1 ^ 2 - (0 / 2) * 1 ^ 2 + 0 * ‖u₀‖ ^ 2 = 1 / 2
    rw [hnorm_sq]; norm_num
  obtain ⟨hmem_dom, heig⟩ := robinOperator_reExpH2_eq 1 0 0 1 1 1 zero_lt_one
    (by norm_num) 1 (by norm_num)
  have hu₀_S : u₀ ∈ Spos.domain := by
    rw [Spos.generator_domain.symm, hgen_pos, robinOperator_domain, mem_robinDomain_iff]
    exact ⟨U₀, hbc, rfl⟩
  have hgen_u₀ : Spos.generator ⟨u₀, by simpa [Spos.generator_domain] using hu₀_S⟩ = (1 : ℝ) • u₀ :=
    (linearPMap_congr_apply hgen_pos _ ⟨u₀, hmem_dom⟩ rfl).trans heig
  have horb_pos : ∀ t : ℝ, 0 ≤ t → Spos.realOperator t u₀ = Real.exp t • u₀ := by
    intro t ht
    simpa using realOperator_eq_exp_smul_of_real_eigenvec Spos hu₀_S 1 hgen_u₀ t ht
  have htendsto :
      Filter.Tendsto (fun t : ℝ ↦ ‖Spos.realOperator t u₀‖) Filter.atTop Filter.atTop := by
    have heq : (fun t : ℝ ↦ ‖Spos.realOperator t u₀‖) =ᶠ[Filter.atTop]
        fun t : ℝ ↦ Real.exp t * ‖u₀‖ := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [horb_pos t ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
    rw [Filter.tendsto_congr' heq]
    exact Real.tendsto_exp_atTop.atTop_mul_const (norm_pos_iff.mpr hu₀_ne)
  have hflux_neg : ∀ V : H2PosHalfLine, robinEnergyFluxRate 1 0 0 (-1) V ≤ 0 := by
    intro V
    rw [robinEnergyFluxRate_def]
    nlinarith [sq_nonneg ‖W1p.gradient (Wkp.firstOrder 1 V)‖, sq_nonneg (h2TraceVal V)]
  obtain ⟨_, hdecay⟩ := robinSemigroup_exp_decay_of_dissipative zero_lt_one
    (by norm_num : (1 : ℝ) * (-1) - 0 / 2 ≤ 0) Sneg hgen_neg
  have hcontr : ∀ (t : ℝ), 0 ≤ t → ∀ v : L2PosHalfLine, ‖Sneg.realOperator t v‖ ≤ ‖v‖ :=
    fun t ht v ↦ by simpa using hdecay t ht v
  exact ⟨hη, hρ, ⟨U₀, hbc, hu₀_ne, hflux_pos, horb_pos, htendsto⟩, hflux_neg, hcontr⟩

/-- **Counterexample to `prop:effective_reaction_energy` under fixed $\kappa + \eta$**: holding
$\kappa + \eta = 0$ fixed along $\alpha = 1, \gamma = 0, \beta(\kappa) = 2\kappa$, increasing
$\kappa$ from $0$ to $1$ strictly decreases the effective reaction rate $\rho(\kappa) = -\kappa^2$
from $0$ to $-1$ and strictly decreases `effectiveHeatEnergyRate` for every nonzero
$V \in H^2(\mathbb{R}_+)$. -/
theorem erratum_fixed_shifted_robin_increasing_kappa_counterexample :
    let κ₁ : ℝ := 0
    let κ₂ : ℝ := 1
    let β₁ : ℝ := 2 * κ₁
    let β₂ : ℝ := 2 * κ₂
    κ₁ + driftExponent 1 β₁ = κ₂ + driftExponent 1 β₂ ∧
    effectiveReactionRate 1 β₂ 0 < effectiveReactionRate 1 β₁ 0 ∧
    ∀ {V : H2PosHalfLine}, V ≠ 0 →
      effectiveHeatEnergyRate 1 (effectiveReactionRate 1 β₂ 0)
        (κ₂ + driftExponent 1 β₂) V <
      effectiveHeatEnergyRate 1 (effectiveReactionRate 1 β₁ 0)
        (κ₁ + driftExponent 1 β₁) V := by
  intro κ₁ κ₂ β₁ β₂
  have hshift1 : κ₁ + driftExponent 1 β₁ = 0 := by dsimp [κ₁, β₁]; rw [driftExponent_def]; norm_num
  have hshift2 : κ₂ + driftExponent 1 β₂ = 0 := by dsimp [κ₂, β₂]; rw [driftExponent_def]; norm_num
  have hρ1 : effectiveReactionRate 1 β₁ 0 = 0 := by
    dsimp [β₁, κ₁]; rw [effectiveReactionRate_def]; norm_num
  have hρ2 : effectiveReactionRate 1 β₂ 0 = -1 := by
    dsimp [β₂, κ₂]; rw [effectiveReactionRate_def]; norm_num
  refine ⟨hshift1.trans hshift2.symm, by rw [hρ1, hρ2]; norm_num, fun {V} hV ↦ ?_⟩
  rw [hshift1, hshift2, hρ1, hρ2]
  exact effectiveHeatEnergyRate_strictMono_rho 1 0 (by norm_num) hV

end KappaDissipationSignErrata

end Papers.arxiv_2602_11009

end
