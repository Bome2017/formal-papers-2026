module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.HyperplaneGraphs
public import Papers.arxiv_2603_17727.LiouvilleNeg

import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Convex.Contractible

/-!
# Bernstein-Type Theorem and Curvature Value Distribution for Entire ZMC Graphs

This module formalizes Section 4.1 (`\label{Sec:3.2}`) of Akamine–Lee–Yang
(`arXiv:2603.17727v1`):

1. **Holomorphic developing map for ZMC surfaces (Lemma 4.1, `\label{lemma:Schwarzian_ZMC}`,
   `\eqref{eq:S(g)}`)**:
   - `exists_zmc_holomorphic_map`: on any simply connected open domain `𝒰 ⊆ ℂ`, a zero mean
     curvature horosphere graph `X(z) = Φ(z, e^{-ω(z)})` admits a holomorphic map `g : ℂ → ℂ`
     with nowhere-vanishing derivative on `𝒰` satisfying `S(g) = 2 Q` and `e^ω = |g_z|`.
   - `zmc_holomorphic_map_unique`: on any connected open domain `𝒰 ⊆ ℂ`, such a holomorphic map
     `g` is unique up to Euclidean similarities `g ↦ a g + b` with `|a| = 1`.
2. **Bernstein-type theorem for entire ZMC graphs (Proposition 4.2, `\label{prop:zmc}`,
   `\eqref{eq:K_S(g)}`)**:
   - `gaussianCurvature_zmc_eq_neg_norm_schwarzian_div_sq`: `K = -|S(g) / g_z²|²`.
   - `entire_zmc_graph_eq_horosphere_of_bddBelow_gaussianCurvature` and
     `isLightConeHorosphere_of_entire_zmc_bddBelow_gaussianCurvature`: any entire ZMC graph in
     `ℚ³₊` whose Gaussian curvature `K` is bounded below has constant height `τ ≡ t₀ > 0`, and
     its image is the horosphere `parallelHorosphere t₀` of `ℚ³₊`.
3. **Value distribution of `K` via Picard's little theorem (Corollary 4.3)**:
   - `entire_zmc_graph_gaussianCurvature_surjOn_Iio_zero` and
     `entire_zmc_graph_eq_horosphere_of_neg_exceptional_value`: the Gaussian curvature of any
     entire ZMC graph in `ℚ³₊` other than a horosphere attains every negative real value.

## Main declarations

* `exists_zmc_holomorphic_map`, `zmc_holomorphic_map_unique`: Lemma 4.1
  (`\label{lemma:Schwarzian_ZMC}`).
* `gaussianCurvature_zmc_eq_neg_norm_schwarzian_div_sq`,
  `entire_zmc_graph_eq_horosphere_of_bddBelow_gaussianCurvature`,
  `isLightConeHorosphere_of_entire_zmc_bddBelow_gaussianCurvature`: Proposition 4.2
  (`\label{prop:zmc}`).
* `entire_zmc_graph_gaussianCurvature_surjOn_Iio_zero`,
  `entire_zmc_graph_eq_horosphere_of_neg_exceptional_value`: Corollary 4.3.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 4.1 (`\label{Sec:3.2}`): Lemma 4.1 (`\label{lemma:Schwarzian_ZMC}`, `\eqref{eq:S(g)}`),
  Proposition 4.2 (`\label{prop:zmc}`, `\eqref{eq:K_S(g)}`), and Corollary 4.3.

-/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2603_17727

/-! ### 1. Holomorphic Developing Map `g` for ZMC Surfaces (Lemma 4.1) -/

section ZMCHolomorphicMap

private lemma isSimplyConnected_univ_complex : IsSimplyConnected (univ : Set ℂ) :=
  have : ContractibleSpace (univ : Set ℂ) := Convex.contractibleSpace convex_univ univ_nonempty
  SimplyConnectedSpace.ofContractible _

private lemma re_sub_eq_const_of_hasDerivAt_two_mul_realDerivZ {U : Set ℂ} {ω : ℂ → ℝ}
    {F : ℂ → ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) (hω1 : ContDiffOn ℝ 1 ω U)
    (hF : ∀ z ∈ U, HasDerivAt F (2 * realDerivZ ω z) z) :
    ∀ z ∈ U, ∀ w ∈ U, (F z).re - ω z = (F w).re - ω w := by
  let φ : ℂ → ℝ := fun z ↦ (F z).re - ω z
  have hφ_deriv : ∀ z ∈ U, fderiv ℝ φ z = 0 := by
    intro z hz
    have hFR : DifferentiableAt ℝ F z := (hF z hz).differentiableAt.restrictScalars ℝ
    have hF_fd : ((ContinuousLinearMap.toSpanSingleton ℂ (2 * realDerivZ ω z)).restrictScalars ℝ) =
        fderiv ℝ F z :=
      ((hF z hz).hasFDerivAt.restrictScalars ℝ).unique hFR.hasFDerivAt
    have hFz : HasFDerivAt (fun y ↦ (F y).re) (Complex.reCLM.comp (fderiv ℝ F z)) z :=
      Complex.reCLM.hasFDerivAt.comp z hFR.hasFDerivAt
    have hωz : HasFDerivAt ω (fderiv ℝ ω z) z :=
      ((hω1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hz)).hasFDerivAt
    have hfd : fderiv ℝ φ z = Complex.reCLM.comp (fderiv ℝ F z) - fderiv ℝ ω z :=
      (hFz.sub hωz).fderiv
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hfd]
    simp only [zero_apply, sub_apply,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, ← hF_fd,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, realDerivZ_eq_fderiv]
    simp [Complex.mul_re]; ring
  intro z hz w hw
  exact hUo.is_const_of_fderiv_eq_zero hUc
    (fun z hz ↦ (((Complex.reCLM.differentiableAt.comp z
      ((hF z hz).differentiableAt.restrictScalars ℝ)).sub
      ((hω1.differentiableOn one_ne_zero).differentiableAt
        (hUo.mem_nhds hz))).differentiableWithinAt))
    hφ_deriv hz hw

/-- **Lemma 4.1 (`\label{lemma:Schwarzian_ZMC}`, existence, `\eqref{eq:S(g)}`)**:
For any zero mean curvature horosphere graph `X(z) = Φ(z, e^{-ω(z)})` on a simply connected open
domain `𝒰 ⊆ ℂ`, there exists a holomorphic function `g : ℂ → ℂ` on `𝒰` with nowhere-vanishing
derivative such that `S(g) = 2 Q` and `e^ω = |g_z|` everywhere on `𝒰`. -/
theorem exists_zmc_holomorphic_map {ω : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hUsc : IsSimplyConnected U) (hω3 : ContDiffOn ℝ 3 ω U)
    (hzmc : ∀ z ∈ U, meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z = 0) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g U ∧
      (∀ z ∈ U, deriv g z ≠ 0) ∧
      (∀ z ∈ U, TauCeti.schwarzian g z =
        2 * hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
          (graphGaussMap (fun w ↦ Real.exp (-ω w))) z) ∧
      (∀ z ∈ U, Real.exp (ω z) = ‖deriv g z‖) := by
  have hω2 : ContDiffOn ℝ 2 ω U := hω3.of_le (by norm_num)
  have hω1 : ContDiffOn ℝ 1 ω U := hω3.of_le (by norm_num)
  have hharm : ∀ z ∈ U, realDerivZZbar ω z = 0 := by
    intro z hz
    have hmc := meanCurvature_horosphereGraph_exp_neg hUo hω3 hz
    rw [hzmc z hz] at hmc
    have hexp_ne : 2 * Real.exp (-2 * ω z) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hmc.symm).resolve_left hexp_ne
  have hf_diff : DifferentiableOn ℂ (fun w ↦ 2 * realDerivZ ω w) U := fun z hz ↦
    ((differentiableAt_realDerivZ_of_realDerivZZbar_eq_zero
      (hω2.contDiffAt (hUo.mem_nhds hz)) (hharm z hz)).const_mul 2).differentiableWithinAt
  obtain ⟨F₀, hF₀⟩ := exists_holomorphic_primitive_of_isSimplyConnected hUo hUsc hf_diff
  obtain ⟨z₀, hz₀⟩ := hUsc.nonempty
  set c₀ : ℝ := (F₀ z₀).re - ω z₀
  let F : ℂ → ℂ := fun w ↦ F₀ w - (c₀ : ℂ)
  have hF_deriv : ∀ z ∈ U, HasDerivAt F (2 * realDerivZ ω z) z := fun z hz ↦
    (hF₀ z hz).sub_const (c₀ : ℂ)
  have hF_re : ∀ z ∈ U, (F z).re = ω z := by
    intro z hz
    have hUc : IsPreconnected U :=
      isPreconnected_iff_preconnectedSpace.mpr (by
        have : SimplyConnectedSpace U := hUsc
        infer_instance)
    have hconst := re_sub_eq_const_of_hasDerivAt_two_mul_realDerivZ hUo hUc
      hω1 hF₀ z hz z₀ hz₀
    dsimp only [F, c₀]; simp; linarith
  have hexpF_diff : DifferentiableOn ℂ (fun w ↦ Complex.exp (F w)) U := fun z hz ↦
    (Complex.differentiable_exp.differentiableAt.comp z
      (hF_deriv z hz).differentiableAt).differentiableWithinAt
  obtain ⟨g, hg_deriv⟩ := exists_holomorphic_primitive_of_isSimplyConnected hUo hUsc hexpF_diff
  refine ⟨g, fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [(hg_deriv z hz).deriv]
    exact Complex.exp_ne_zero _
  · have hQ := hopfDiff_horosphereGraph_exp_neg hUo hω2 hz
    rw [hQ]
    have hdg_ev : deriv g =ᶠ[𝓝 z] fun w ↦ Complex.exp (F w) :=
      Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦ (hg_deriv w hw).deriv
    have hF_diff : DifferentiableOn ℂ F U :=
      fun w hw ↦ (hF_deriv w hw).differentiableAt.differentiableWithinAt
    have hF_an : AnalyticAt ℂ F z := hF_diff.analyticAt (hUo.mem_nhds hz)
    have hdF_ev : deriv F =ᶠ[𝓝 z] fun w ↦ 2 * realDerivZ ω w :=
      Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦ (hF_deriv w hw).deriv
    have hdF_eq : deriv F z = 2 * realDerivZ ω z := (hF_deriv z hz).deriv
    have hωz_holo : DifferentiableAt ℂ (realDerivZ ω) z :=
      differentiableAt_realDerivZ_of_realDerivZZbar_eq_zero
        (hω2.contDiffAt (hUo.mem_nhds hz)) (hharm z hz)
    have hddF_eq : deriv (deriv F) z = 2 * realDerivZZ ω z := by
      rw [hdF_ev.deriv_eq, deriv_const_mul _ hωz_holo,
        ← derivZ_eq_deriv_of_differentiableAt hωz_holo]
      rfl
    have hd2g : HasDerivAt (deriv g) (Complex.exp (F z) * deriv F z) z := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hdg_ev
      exact (hF_an.differentiableAt.hasDerivAt.cexp).congr_deriv (by ring)
    have hdd2g_ev : deriv (deriv g) =ᶠ[𝓝 z] fun w ↦ Complex.exp (F w) * deriv F w := by
      filter_upwards [hUo.mem_nhds hz, hdg_ev.eventuallyEq_nhds] with w hw hev_w
      rw [hev_w.deriv_eq]
      exact ((hF_deriv w hw).differentiableAt.hasDerivAt.cexp).deriv.trans (by ring)
    have hd3g : deriv (deriv (deriv g)) z =
        Complex.exp (F z) * (deriv (deriv F) z + (deriv F z) ^ 2) := by
      rw [hdd2g_ev.deriv_eq]
      have h1 := ((hF_an.differentiableAt.hasDerivAt.cexp).mul
        hF_an.deriv.differentiableAt.hasDerivAt).deriv
      convert h1 using 1; ring
    rw [TauCeti.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      (hg_deriv z hz).deriv, hd2g.deriv, hd3g, hdF_eq, hddF_eq]
    have hexp_ne : Complex.exp (F z) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp_ne]; ring
  · rw [(hg_deriv z hz).deriv, Complex.norm_exp, hF_re z hz]

/-- **Lemma 4.1 (`\label{lemma:Schwarzian_ZMC}`, uniqueness)**:
On a connected open domain `𝒰 ⊆ ℂ`, any two holomorphic functions `g₁, g₂ : ℂ → ℂ` satisfying
`‖deriv g₁ z‖ = e^{ω(z)}` and `‖deriv g₂ z‖ = e^{ω(z)}` on `𝒰` are related by a Euclidean
similarity `g₂ z = a * g₁ z + b` with `‖a‖ = 1`. -/
theorem zmc_holomorphic_map_unique {ω : ℂ → ℝ} {g₁ g₂ : ℂ → ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hg₁ : DifferentiableOn ℂ g₁ U) (hg₂ : DifferentiableOn ℂ g₂ U)
    (hnorm₁ : ∀ z ∈ U, ‖deriv g₁ z‖ = Real.exp (ω z))
    (hnorm₂ : ∀ z ∈ U, ‖deriv g₂ z‖ = Real.exp (ω z)) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ U, g₂ z = a * g₁ z + b := by
  by_cases hU : U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hU
    let q : ℂ → ℂ := fun z ↦ deriv g₂ z / deriv g₁ z
    have hdg₁_ne : ∀ z ∈ U, deriv g₁ z ≠ 0 := fun z hz h0 ↦ by
      have h1 := hnorm₁ z hz
      rw [h0, norm_zero] at h1
      linarith [Real.exp_pos (ω z)]
    have hq_diff : DifferentiableOn ℂ q U := fun z hz ↦
      (((hg₂.analyticAt (hUo.mem_nhds hz)).deriv.differentiableAt).div
        ((hg₁.analyticAt (hUo.mem_nhds hz)).deriv.differentiableAt)
        (hdg₁_ne z hz)).differentiableWithinAt
    have hq_norm : ∀ z ∈ U, ‖q z‖ = 1 := fun z hz ↦ by
      rw [norm_div, hnorm₂ z hz, hnorm₁ z hz, div_self (Real.exp_pos _).ne']
    set a : ℂ := q z₀
    have ha_norm : ‖a‖ = 1 := hq_norm z₀ hz₀
    have hq_const : ∀ z ∈ U, q z = a := fun z hz ↦
      eqOn_const_of_differentiableOn_norm_eq hUo hUc hq_diff
        (fun x hx y hy ↦ (hq_norm x hx).trans (hq_norm y hy).symm) z hz z₀ hz₀
    have hdiff0 : DifferentiableOn ℂ (fun z ↦ g₂ z - a * g₁ z) U :=
      hg₂.sub (hg₁.const_mul a)
    have hderiv0 : EqOn (deriv (fun z ↦ g₂ z - a * g₁ z)) 0 U := by
      intro z hz
      have h1 := (((hg₂.differentiableAt (hUo.mem_nhds hz)).hasDerivAt).sub
        (((hg₁.differentiableAt (hUo.mem_nhds hz)).hasDerivAt).const_mul a)).deriv
      have hqa : deriv g₂ z = a * deriv g₁ z :=
        (div_eq_iff (hdg₁_ne z hz)).mp (hq_const z hz)
      change deriv (g₂ - fun y ↦ a * g₁ y) z = 0
      rw [h1, hqa, sub_self]
    set b : ℂ := g₂ z₀ - a * g₁ z₀
    refine ⟨a, b, ha_norm, fun z hz ↦ ?_⟩
    have hc := hUo.is_const_of_deriv_eq_zero hUc hdiff0 hderiv0 hz hz₀
    dsimp only [b]
    linear_combination hc
  · rw [not_nonempty_iff_eq_empty] at hU
    subst hU
    exact ⟨1, 0, norm_one, fun _ hz ↦ False.elim hz⟩

end ZMCHolomorphicMap

/-! ### 2. Bernstein-Type Theorem for Entire ZMC Graphs (Proposition 4.2) -/

section ZMCBernstein

/-- **Curvature–Schwarzian identity (`\eqref{eq:K_S(g)}`)**:
For a ZMC horosphere graph `X(z) = Φ(z, e^{-ω(z)})` represented by `g` with `S(g) = 2 Q` and
`e^ω = |g_z|`, the Gaussian curvature satisfies `K = -|S(g) / g_z²|²`. -/
theorem gaussianCurvature_zmc_eq_neg_norm_schwarzian_div_sq {ω : ℂ → ℝ} {g : ℂ → ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hω3 : ContDiffOn ℝ 3 ω U)
    (hzmc : ∀ z ∈ U, meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z = 0)
    (hS : ∀ z ∈ U, TauCeti.schwarzian g z =
      2 * hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) z)
    (hnorm : ∀ z ∈ U, Real.exp (ω z) = ‖deriv g z‖)
    {z : ℂ} (hz : z ∈ U) :
    gaussianCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z =
      -‖TauCeti.schwarzian g z / (deriv g z) ^ 2‖ ^ 2 := by
  have hω2 : ContDiffOn ℝ 2 ω U := hω3.of_le (by norm_num)
  have hK_id := meanCurvature_sq_sub_gaussianCurvature_exp_neg hUo hω2 hz
  have hQ_eq := hopfDiff_horosphereGraph_exp_neg hUo hω2 hz
  rw [hzmc z hz, zero_pow two_ne_zero, zero_sub, ← hQ_eq] at hK_id
  have hQ_S : hopfDiff (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) z = TauCeti.schwarzian g z / 2 := by
    rw [hS z hz]; ring
  have hK_val : gaussianCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z =
      -(4 * Real.exp (-4 * ω z) * ‖TauCeti.schwarzian g z / 2‖ ^ 2) := by
    rw [← hQ_S]; linarith
  rw [hK_val, norm_div, norm_div, norm_pow, ← hnorm z hz, norm_ofNat]
  have hexp_ne : Real.exp (ω z) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_rel : Real.exp (-4 * ω z) = (Real.exp (ω z) ^ 4)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  rw [hexp_rel]; field_simp [hexp_ne]; ring

/-- **Proposition 4.2 (`\label{prop:zmc}`)**:
Let `τ : ℂ → ℝ` define an entire `C³` horosphere graph in `ℚ³₊` with zero mean curvature
everywhere on `ℂ`. If its Gaussian curvature `K` is bounded below on `ℂ`, then `τ` is a positive
constant `t₀ > 0`, so the graph is a horosphere `parallelHorosphere t₀` of `ℚ³₊`. -/
theorem entire_zmc_graph_eq_horosphere_of_bddBelow_gaussianCurvature {τ : ℂ → ℝ}
    (hτ : IsEntireHorosphereGraph τ) (hτ3 : ContDiff ℝ 3 τ)
    (hzmc : ∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z = 0)
    (hbdd : ∃ m : ℝ, ∀ z : ℂ, m ≤ gaussianCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ z : ℂ, τ z = t₀ := by
  obtain ⟨_, hτpos⟩ := isEntireHorosphereGraph_iff.mp hτ
  let ω : ℂ → ℝ := fun w ↦ -Real.log (τ w)
  have hτ_eq : τ = fun w ↦ Real.exp (-ω w) := by
    ext w; dsimp only [ω]; rw [neg_neg, Real.exp_log (hτpos w)]
  have hω3 : ContDiff ℝ 3 ω := (hτ3.log fun w ↦ (hτpos w).ne').neg
  have hzmc_ω : ∀ z ∈ (univ : Set ℂ), meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z = 0 := by
    intro z _; rw [← hτ_eq]; exact hzmc z
  obtain ⟨g, hg_diff, hdg_ne, hS, hnorm⟩ :=
    exists_zmc_holomorphic_map isOpen_univ isSimplyConnected_univ_complex hω3.contDiffOn hzmc_ω
  obtain ⟨m, hm⟩ := hbdd
  have hq_bdd : ∃ C : ℝ, ∀ z : ℂ,
      ‖TauCeti.schwarzian g z / (deriv g z) ^ 2‖ ≤ C := by
    refine ⟨Real.sqrt (max (-m) 0), fun z ↦ ?_⟩
    have hK := gaussianCurvature_zmc_eq_neg_norm_schwarzian_div_sq isOpen_univ hω3.contDiffOn
      hzmc_ω hS hnorm (mem_univ z)
    have hm_z : m ≤ gaussianCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
        (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z := by
      rw [← hτ_eq]; exact hm z
    rw [hK] at hm_z
    have hsq_le : ‖TauCeti.schwarzian g z / (deriv g z) ^ 2‖ ^ 2 ≤ max (-m) 0 :=
      le_max_of_le_left (by linarith)
    exact (Real.le_sqrt (norm_nonneg _) (le_max_right _ _)).mpr hsq_le
  obtain ⟨a, b, ha_ne, hg_aff⟩ := deriv_eq_const_of_schwarzian_div_sq_bounded
    (differentiableOn_univ.mp hg_diff) (fun z ↦ hdg_ne z (mem_univ z)) hq_bdd
  have hdg_const : ∀ z : ℂ, deriv g z = a := fun z ↦ by
    have heq : g = fun w ↦ a * w + b := funext hg_aff
    rw [heq]; simp
  refine ⟨‖a‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr ha_ne), fun z ↦ ?_⟩
  have h1 := hnorm z (mem_univ z)
  rw [hdg_const z] at h1
  have hτ_val : τ z = (Real.exp (ω z))⁻¹ := by
    rw [congrFun hτ_eq z, Real.exp_neg]
  rw [hτ_val, h1]

/-- Geometric form of Proposition 4.2 (`\label{prop:zmc}`): under the hypotheses of
`entire_zmc_graph_eq_horosphere_of_bddBelow_gaussianCurvature`, the image of `horosphereGraph τ` is
a horosphere of `ℚ³₊`. -/
theorem isLightConeHorosphere_of_entire_zmc_bddBelow_gaussianCurvature {τ : ℂ → ℝ}
    (hτ : IsEntireHorosphereGraph τ) (hτ3 : ContDiff ℝ 3 τ)
    (hzmc : ∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z = 0)
    (hbdd : ∃ m : ℝ, ∀ z : ℂ, m ≤ gaussianCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z) :
    IsLightConeHorosphere (Set.range (horosphereGraph τ)) := by
  obtain ⟨t₀, ht₀, hτ_eq⟩ :=
    entire_zmc_graph_eq_horosphere_of_bddBelow_gaussianCurvature hτ hτ3 hzmc hbdd
  have hfun : τ = fun _ ↦ t₀ := funext hτ_eq
  rw [hfun, range_horosphereGraph_const ht₀]
  exact isLightConeHorosphere_parallelHorosphere ht₀

end ZMCBernstein

/-! ### 3. Value Distribution of `K` via Picard's Little Theorem (Corollary 4.3) -/

section LittlePicardAndCorollary

private lemma differentiable_schwarzian_div_sq {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hdg : ∀ z : ℂ, deriv g z ≠ 0) :
    Differentiable ℂ (fun z ↦ TauCeti.schwarzian g z / (deriv g z) ^ 2) := by
  intro z
  have hga : AnalyticAt ℂ g z := hg.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)
  have hd1 : DifferentiableAt ℂ (deriv g) z := hga.deriv.differentiableAt
  have hd2 : DifferentiableAt ℂ (deriv (deriv g)) z := hga.deriv.deriv.differentiableAt
  have hd3 : DifferentiableAt ℂ (deriv (deriv (deriv g))) z :=
    hga.deriv.deriv.deriv.differentiableAt
  have hS_eq : TauCeti.schwarzian g =
      fun w ↦ deriv (deriv (deriv g)) w / deriv g w -
        (3 / 2 : ℂ) * (deriv (deriv g) w / deriv g w) ^ 2 := by
    ext w
    rw [TauCeti.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    field_simp [hdg w]
  have hS : DifferentiableAt ℂ (TauCeti.schwarzian g) z := by
    rw [hS_eq]
    exact (hd3.div hd1 (hdg z)).sub ((hd2.div hd1 (hdg z)).pow 2 |>.const_mul (3 / 2 : ℂ))
  exact hS.div (hd1.pow 2) (pow_ne_zero 2 (hdg z))

/-- **Corollary 4.3 (value distribution of Gaussian curvature)**:
For any entire `C³` zero mean curvature horosphere graph `X = horosphereGraph τ` in `ℚ³₊` whose
image is not a horosphere of `ℚ³₊`, the Gaussian curvature `K` attains every negative real value
`k < 0`. -/
theorem entire_zmc_graph_gaussianCurvature_surjOn_Iio_zero {τ : ℂ → ℝ}
    (hτ : IsEntireHorosphereGraph τ) (hτ3 : ContDiff ℝ 3 τ)
    (hzmc : ∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z = 0)
    (hnot_horo : ¬ IsLightConeHorosphere (Set.range (horosphereGraph τ))) :
    ∀ k : ℝ, k < 0 → ∃ z : ℂ,
      gaussianCurvature (horosphereGraph τ) (graphGaussMap τ)
        (fun w ↦ -Real.log (τ w)) z = k := by
  obtain ⟨_, hτpos⟩ := isEntireHorosphereGraph_iff.mp hτ
  let ω : ℂ → ℝ := fun w ↦ -Real.log (τ w)
  have hτ_eq : τ = fun w ↦ Real.exp (-ω w) := by
    ext w; dsimp only [ω]; rw [neg_neg, Real.exp_log (hτpos w)]
  have hω3 : ContDiff ℝ 3 ω := (hτ3.log fun w ↦ (hτpos w).ne').neg
  have hzmc_ω : ∀ z ∈ (univ : Set ℂ), meanCurvature (horosphereGraph (fun w ↦ Real.exp (-ω w)))
      (graphGaussMap (fun w ↦ Real.exp (-ω w))) ω z = 0 := by
    intro z _; rw [← hτ_eq]; exact hzmc z
  obtain ⟨g, hg_diff, hdg_ne, hS, hnorm⟩ :=
    exists_zmc_holomorphic_map isOpen_univ isSimplyConnected_univ_complex hω3.contDiffOn hzmc_ω
  let q : ℂ → ℂ := fun z ↦ TauCeti.schwarzian g z / (deriv g z) ^ 2
  have hK_eq : ∀ z : ℂ, gaussianCurvature (horosphereGraph τ) (graphGaussMap τ) ω z =
      -‖q z‖ ^ 2 := by
    intro z
    have h1 := gaussianCurvature_zmc_eq_neg_norm_schwarzian_div_sq isOpen_univ hω3.contDiffOn
      hzmc_ω hS hnorm (mem_univ z)
    rwa [← hτ_eq] at h1
  have hq_diff : Differentiable ℂ q :=
    differentiable_schwarzian_div_sq (differentiableOn_univ.mp hg_diff)
      (fun z ↦ hdg_ne z (mem_univ z))
  have hq_nc : ∃ z w : ℂ, q z ≠ q w := by
    by_contra hconst
    push Not at hconst
    apply hnot_horo
    refine isLightConeHorosphere_of_entire_zmc_bddBelow_gaussianCurvature hτ hτ3 hzmc
      ⟨-‖q 0‖ ^ 2, fun z ↦ ?_⟩
    change -‖q 0‖ ^ 2 ≤ gaussianCurvature (horosphereGraph τ) (graphGaussMap τ) ω z
    rw [hK_eq z, hconst z 0]
  have hpic := Complex.range_eq_univ_or_exists_eq_compl_singleton hq_diff hq_nc
  intro k hk
  set r : ℝ := Real.sqrt (-k)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hk)
  have hr_sq : r ^ 2 = -k := Real.sq_sqrt (neg_nonneg.mpr hk.le)
  have hne_pm : ((r : ℂ) : ℂ) ≠ -(r : ℂ) := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.neg_re] at hre
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, ‖q z‖ = r := by
    rcases hpic with huniv | ⟨p, hp⟩
    · have hmem : (r : ℂ) ∈ Set.range q := by rw [huniv]; trivial
      obtain ⟨z, hz⟩ := hmem
      exact ⟨z, by rw [hz, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]⟩
    · by_cases hp_r : (r : ℂ) = p
      · have hmem : -(r : ℂ) ∈ Set.range q := by
          rw [hp, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact fun h ↦ hne_pm (hp_r.trans h.symm)
        obtain ⟨z, hz⟩ := hmem
        exact ⟨z, by rw [hz, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]⟩
      · have hmem : (r : ℂ) ∈ Set.range q := by
          rw [hp, Set.mem_compl_iff, Set.mem_singleton_iff]
          exact hp_r
        obtain ⟨z, hz⟩ := hmem
        exact ⟨z, by rw [hz, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]⟩
  refine ⟨z, ?_⟩
  change gaussianCurvature (horosphereGraph τ) (graphGaussMap τ) ω z = k
  rw [hK_eq z, hz, hr_sq, neg_neg]

/-- **Corollary 4.3 (exceptional negative value rigidity)**:
If an entire `C³` zero mean curvature horosphere graph `X = horosphereGraph τ` in `ℚ³₊` has a
negative exceptional value `k < 0` for its Gaussian curvature `K`, then `τ` is a positive constant
`t₀ > 0` and the image of `X` is a horosphere of `ℚ³₊`. -/
theorem entire_zmc_graph_eq_horosphere_of_neg_exceptional_value {τ : ℂ → ℝ}
    (hτ : IsEntireHorosphereGraph τ) (hτ3 : ContDiff ℝ 3 τ)
    (hzmc : ∀ z : ℂ, meanCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z = 0)
    {k : ℝ} (hk : k < 0)
    (hexc : ∀ z : ℂ, gaussianCurvature (horosphereGraph τ) (graphGaussMap τ)
      (fun w ↦ -Real.log (τ w)) z ≠ k) :
    (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ z : ℂ, τ z = t₀) ∧
      IsLightConeHorosphere (Set.range (horosphereGraph τ)) := by
  have hhoro : IsLightConeHorosphere (Set.range (horosphereGraph τ)) := by
    by_contra hnot_horo
    obtain ⟨z, hz⟩ :=
      entire_zmc_graph_gaussianCurvature_surjOn_Iio_zero hτ hτ3 hzmc hnot_horo k hk
    exact hexc z hz
  obtain ⟨_, n, k₀, hnH, _, hnn, hk₀, hS_eq⟩ := isLightConeHorosphere_iff.mp hhoro
  obtain ⟨_, hτpos⟩ := isEntireHorosphereGraph_iff.mp hτ
  let n₁ : Matrix (Fin 2) (Fin 2) ℂ := k₀⁻¹ • n
  have hn₁H : n₁.IsHermitian := hnH.smul (IsSelfAdjoint.all _)
  have hn₁_0 : hermInner n₁ n₁ = 0 := by
    rw [hermInner_smul_left, hermInner_smul_right, hnn, mul_zero, mul_zero]
  let c := hermCoords n₁
  have hn₁_eq : n₁ = hyperplaneNormal (-(c 0 - c 3) / 2) (-(c 0 + c 3) / 2) (c 1) (c 2) := by
    rw [← hermMatrix_hermCoords hn₁H, hyperplaneNormal_def]
    congr 1; ext i; fin_cases i <;> simp [c] <;> ring
  set a : ℝ := -(c 0 - c 3) / 2
  set b : ℝ := -(c 0 + c 3) / 2
  have hτ_hyp : ∀ z : ℂ, τ z = hyperplaneHeight a b (c 1) (c 2) z := by
    intro z
    have hmem_S : horosphereGraph τ z ∈ Set.range (horosphereGraph τ) := ⟨z, rfl⟩
    rw [hS_eq] at hmem_S
    obtain ⟨hH_S, hinner_S⟩ := mem_lorentzHyperplane_iff.mp hmem_S.1
    have hmem1 : horosphereGraph τ z ∈ lorentzHyperplane n₁ 1 := by
      rw [mem_lorentzHyperplane_iff]
      refine ⟨hH_S, ?_⟩
      rw [hermInner_smul_right, hinner_S, inv_mul_cancel₀ hk₀]
    rw [hn₁_eq, horosphereGraph_def] at hmem1
    exact (halfSpaceMapC_mem_lorentzHyperplane_iff (hτpos z) z).mp hmem1
  have hτ_eq_h : τ = hyperplaneHeight a b (c 1) (c 2) := funext hτ_hyp
  have hent := (isEntireHorosphereGraph_hyperplaneHeight_iff a b (c 1) (c 2)).mp (hτ_eq_h ▸ hτ)
  rw [hn₁_eq, hermInner_hyperplaneNormal_self] at hn₁_0
  rcases hent with ⟨ha_pos, hb⟩ | ⟨ha0, hb_pos, hc1, hc2⟩
  · have hlt : c 1 ^ 2 + c 2 ^ 2 < b * (4 * a) := (div_lt_iff₀ (by linarith : 0 < 4 * a)).mp hb
    linarith
  · refine ⟨⟨b, hb_pos, fun z ↦ ?_⟩, hhoro⟩
    rw [hτ_hyp z, hyperplaneHeight_def, ha0, hc1, hc2]; ring

end LittlePicardAndCorollary

end Papers.arxiv_2603_17727
