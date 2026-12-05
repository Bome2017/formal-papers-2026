module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Papers.arxiv_2609_12006.WeierstrassAlgebra
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Root-Based Weierstrass Elliptic Solution Map and Lattice Charts

Forward analytic synthesis of the root-based Weierstrass `℘` representation
`U(z) = U₀ + R'(U₀) / (4 (℘[L](z - z₀) - R''(U₀) / 24))` for quartic traveling-wave equations
`(U')^2 = R_4(U)` anchored at a root `U₀`, together with period-lattice existence for nonsingular
invariants (`Δ ≠ 0`), removable-singularity holomorphic charts across lattice points `l₀ ∈ L`, and
uniformization of nonsingular quartic phase states on the affine Weierstrass curve.

## Main declarations

* **Root-based Weierstrass solution map and forward ODE synthesis**:
  * `Papers.arxiv_2609_12006.rootWeierstrassMap`, `rootWeierstrassMap_def`,
    `rootWeierstrassMap_periodic`: root-based Weierstrass `℘` map anchored at `U₀` and its lattice
    periodicity.
  * `Papers.arxiv_2609_12006.analyticAt_rootWeierstrassMap`, `hasDerivAt_rootWeierstrassMap`,
    `deriv_rootWeierstrassMap_eq`: holomorphicity and explicit first-derivative formula away from
    `z₀ + L.lattice` and the poles `℘[L](z - z₀) = R''(U₀) / 24`.
  * `Papers.arxiv_2609_12006.rootWeierstrassMap_solves_quartic_ode`,
    `exists_periodPair_rootWeierstrassMap`: forward synthesis proving that `rootWeierstrassMap`
    solves `(U')^2 = R(U)` and `2 U'' = R'(U)` for any `PeriodPair` with invariants `(g₂, g₃)`, and
    existence of such a `PeriodPair` whenever `Δ(g₂, g₃) ≠ 0`.
* **Removable lattice charts and phase-state uniformization**:
  * `Papers.arxiv_2609_12006.rootWeierstrassDen`, `rootWeierstrassDen_def`,
    `rootWeierstrassDen_self`, `continuousAt_rootWeierstrassDen`,
    `analyticAt_rootWeierstrassDen_of_notMem`: desingularized denominator clearing the double pole
    of `℘[L]` at `l₀ ∈ L.lattice`.
  * `Papers.arxiv_2609_12006.rootWeierstrassChart`, `rootWeierstrassChart_def`,
    `rootWeierstrassChart_self`, `analyticAt_rootWeierstrassChart_of_notMem`,
    `analyticAt_rootWeierstrassChart`, `rootWeierstrassChart_eq_map`: holomorphic chart extending
    `rootWeierstrassMap` across `z₀ + l₀` with value `U₀`.
  * `Papers.arxiv_2609_12006.exists_lattice_point_of_quartic_state`: elliptic uniformization of a
    nonsingular quartic phase state `(u₁, du₁)` with `u₁ ≠ U₀` and `du₁^2 = R(u₁)`.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 6 (`\label{eq:quartic}`, Theorem 6.1):
    `rootWeierstrassMap`, `deriv_rootWeierstrassMap_eq`, `rootWeierstrassMap_solves_quartic_ode`,
    `exists_periodPair_rootWeierstrassMap`, `rootWeierstrassDen`, `rootWeierstrassChart`,
    `analyticAt_rootWeierstrassChart`, `rootWeierstrassChart_eq_map`,
    `exists_lattice_point_of_quartic_state`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Polynomial Set TauCeti
open scoped PeriodPair Topology

namespace Papers.arxiv_2609_12006

/-! ### 1. Root-Based Weierstrass `℘` Map and Forward Quartic ODE Synthesis -/

section ForwardWeierstrassMap

/-- Root-based Weierstrass `℘` solution map
`U(z) = U₀ + R'(U₀) / (4 (℘[L](z - z₀) - R''(U₀) / 24))` associated to a root `U₀` of `R`
and period lattice `L`. -/
def rootWeierstrassMap (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair) (z₀ z : ℂ) : ℂ :=
  U₀ + R.derivative.eval U₀ /
    (4 * (℘[L] (z - z₀) - R.derivative.derivative.eval U₀ / 24))

/-- Definitional expansion of `rootWeierstrassMap`. -/
theorem rootWeierstrassMap_def (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair) (z₀ z : ℂ) :
    rootWeierstrassMap R U₀ L z₀ z = U₀ + R.derivative.eval U₀ /
      (4 * (℘[L] (z - z₀) - R.derivative.derivative.eval U₀ / 24)) := by rfl

/-- Lattice periodicity of `rootWeierstrassMap R U₀ L z₀` along every period `l ∈ L.lattice`. -/
theorem rootWeierstrassMap_periodic (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair) (z₀ : ℂ)
    (l : L.lattice) : Function.Periodic (rootWeierstrassMap R U₀ L z₀) l := by
  intro z
  simp only [rootWeierstrassMap_def, show z + (l : ℂ) - z₀ = (z - z₀) + (l : ℂ) by ring,
    L.weierstrassP_add_coe]

/-- Analyticity of `rootWeierstrassMap R U₀ L z₀` at any point `z` with `z - z₀ ∉ L.lattice` and
`℘[L] (z - z₀) ≠ R''(U₀) / 24`. -/
theorem analyticAt_rootWeierstrassMap (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair)
    {z₀ z : ℂ} (hlat : z - z₀ ∉ L.lattice)
    (hden : ℘[L] (z - z₀) ≠ R.derivative.derivative.eval U₀ / 24) :
    AnalyticAt ℂ (rootWeierstrassMap R U₀ L z₀) z := by
  have h℘ : AnalyticAt ℂ (fun ζ ↦ ℘[L] (ζ - z₀)) z :=
    (L.analyticOnNhd_weierstrassP (z - z₀) hlat).comp_of_eq
      (analyticAt_id.sub analyticAt_const) rfl
  have hden' : 4 * (℘[L] (z - z₀) - R.derivative.derivative.eval U₀ / 24) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hden)
  have hdiv : AnalyticAt ℂ (fun ζ ↦ R.derivative.eval U₀ /
      (4 * (℘[L] (ζ - z₀) - R.derivative.derivative.eval U₀ / 24))) z :=
    analyticAt_const.div (analyticAt_const.mul (h℘.sub analyticAt_const)) hden'
  exact (analyticAt_const.add hdiv).congr (Eventually.of_forall fun _ ↦ rfl)

private lemma countable_lattice (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Equiv.countable_iff L.latticeEquivProd.toEquiv |>.mpr inferInstance)

private lemma weierstrassP_not_eventuallyConst (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    ¬ EventuallyConst (℘[L]) (𝓝 w) := by
  intro hconst
  rw [eventuallyConst_iff_exists_eventuallyEq] at hconst
  obtain ⟨c, hc⟩ := hconst
  have hpc : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    ((countable_lattice L).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hana : AnalyticOnNhd ℂ (fun ζ ↦ ℘[L] ζ - c) (L.lattice : Set ℂ)ᶜ :=
    fun ζ hζ ↦ (L.analyticOnNhd_weierstrassP ζ hζ).sub analyticAt_const
  have heq : EqOn (fun ζ ↦ ℘[L] ζ - c) 0 (L.lattice : Set ℂ)ᶜ :=
    hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpc hw
      (by simpa [EventuallyEq, sub_eq_zero] using hc)
  obtain ⟨z, hz, hz_eq⟩ := L.exists_weierstrassP_eq (c + 1)
  have hzero := heq hz
  simp only [Pi.zero_apply, sub_eq_zero, hz_eq] at hzero
  have : (1 : ℂ) = 0 := by linear_combination hzero
  exact one_ne_zero this

private lemma eq_of_nhdsNE_continuousAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z) (hev : f =ᶠ[𝓝[≠] z] g) : f z = g z :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

private lemma isOpen_good_weierstrass_locus (L : PeriodPair) (z₀ w₀ : ℂ) :
    IsOpen {z : ℂ | z - z₀ ∉ L.lattice ∧ ℘[L] (z - z₀) ≠ w₀} := by
  have h1 : IsOpen {z : ℂ | z - z₀ ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)
  have hcont : ContinuousOn (fun z : ℂ ↦ ℘[L] (z - z₀)) {z : ℂ | z - z₀ ∉ L.lattice} :=
    fun z hz ↦ ((L.analyticOnNhd_weierstrassP (z - z₀) hz).continuousAt.comp_of_eq
      (continuousAt_id.sub continuousAt_const) rfl).continuousWithinAt
  exact hcont.isOpen_inter_preimage h1 isOpen_ne

/-- `HasDerivAt` formula for `rootWeierstrassMap R U₀ L z₀` away from `z₀ + L.lattice` and the
poles `℘[L](z - z₀) = R''(U₀) / 24`. -/
theorem hasDerivAt_rootWeierstrassMap (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair)
    {z₀ z : ℂ} (hlat : z - z₀ ∉ L.lattice)
    (hden : ℘[L] (z - z₀) ≠ R.derivative.derivative.eval U₀ / 24) :
    HasDerivAt (rootWeierstrassMap R U₀ L z₀)
      (-R.derivative.eval U₀ * (4 * ℘'[L] (z - z₀)) /
        (4 * (℘[L] (z - z₀) - R.derivative.derivative.eval U₀ / 24)) ^ 2) z := by
  have hsub : ℘[L] (z - z₀) - R.derivative.derivative.eval U₀ / 24 ≠ 0 := sub_ne_zero.mpr hden
  have hden4 : 4 * (℘[L] (z - z₀) - R.derivative.derivative.eval U₀ / 24) ≠ 0 :=
    mul_ne_zero (by norm_num) hsub
  have h℘ : HasDerivAt (fun ξ ↦ ℘[L] (ξ - z₀)) (℘'[L] (z - z₀)) z := by
    have hsub' : HasDerivAt (fun ξ : ℂ ↦ ξ - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    simpa [Function.comp_def] using (L.hasDerivAt_weierstrassP hlat).comp z hsub'
  have hd : HasDerivAt (fun ξ ↦ 4 * (℘[L] (ξ - z₀) - R.derivative.derivative.eval U₀ / 24))
      (4 * ℘'[L] (z - z₀)) z := by
    simpa using (h℘.sub_const (R.derivative.derivative.eval U₀ / 24)).const_mul 4
  have hU := ((hd.inv hden4).const_mul (R.derivative.eval U₀)).const_add U₀
  have hU' : HasDerivAt (rootWeierstrassMap R U₀ L z₀)
      (R.derivative.eval U₀ * (-(4 * ℘'[L] (z - z₀)) /
        (4 * (℘[L] (z - z₀) - R.derivative.derivative.eval U₀ / 24)) ^ 2)) z := by
    refine hU.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
    simp [rootWeierstrassMap_def, div_eq_mul_inv]
  convert hU' using 1
  ring

/-- Explicit complex derivative formula for `rootWeierstrassMap R U₀ L z₀` away from
`z₀ + L.lattice` and the poles `℘[L](z - z₀) = R''(U₀) / 24`. -/
theorem deriv_rootWeierstrassMap_eq (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair)
    {z₀ z : ℂ} (hlat : z - z₀ ∉ L.lattice)
    (hden : ℘[L] (z - z₀) ≠ R.derivative.derivative.eval U₀ / 24) :
    deriv (rootWeierstrassMap R U₀ L z₀) z =
      -R.derivative.eval U₀ * (4 * ℘'[L] (z - z₀)) /
        (4 * (℘[L] (z - z₀) - R.derivative.derivative.eval U₀ / 24)) ^ 2 :=
  (hasDerivAt_rootWeierstrassMap R U₀ L hlat hden).deriv

/-- **Forward Weierstrass representation**: if `R : Polynomial ℂ` has `natDegree ≤ 4`, `U₀` is a
root of `R`, and `L : PeriodPair` has invariants `L.g₂ = quarticWeierstrassG2 R U₀` and
`L.g₃ = quarticWeierstrassG3 R U₀`, then away from `z₀ + L.lattice` and the poles of
`rootWeierstrassMap R U₀ L z₀`, the function `U = rootWeierstrassMap R U₀ L z₀` is analytic and
satisfies `(U')^2 = R(U)` and `2 U'' = R'(U)`. -/
theorem rootWeierstrassMap_solves_quartic_ode {R : Polynomial ℂ} (hdeg : R.natDegree ≤ 4)
    {U₀ : ℂ} (hroot : R.eval U₀ = 0) {L : PeriodPair}
    (hg₂ : L.g₂ = quarticWeierstrassG2 R U₀) (hg₃ : L.g₃ = quarticWeierstrassG3 R U₀)
    (z₀ : ℂ) :
    ∀ z : ℂ, z - z₀ ∉ L.lattice →
      ℘[L] (z - z₀) ≠ R.derivative.derivative.eval U₀ / 24 →
      AnalyticAt ℂ (rootWeierstrassMap R U₀ L z₀) z ∧
        deriv (rootWeierstrassMap R U₀ L z₀) z ^ 2 =
          R.eval (rootWeierstrassMap R U₀ L z₀ z) ∧
        2 * iteratedDeriv 2 (rootWeierstrassMap R U₀ L z₀) z =
          R.derivative.eval (rootWeierstrassMap R U₀ L z₀ z) := by
  have hopen := isOpen_good_weierstrass_locus L z₀ (R.derivative.derivative.eval U₀ / 24)
  have hsq_all : ∀ ζ : ℂ, ζ - z₀ ∉ L.lattice →
      ℘[L] (ζ - z₀) ≠ R.derivative.derivative.eval U₀ / 24 →
      deriv (rootWeierstrassMap R U₀ L z₀) ζ ^ 2 =
        R.eval (rootWeierstrassMap R U₀ L z₀ ζ) := by
    intro ζ hlat hden
    have hsub : ℘[L] (ζ - z₀) - R.derivative.derivative.eval U₀ / 24 ≠ 0 := sub_ne_zero.mpr hden
    rw [deriv_rootWeierstrassMap_eq R U₀ L hlat hden, rootWeierstrassMap_def,
      quartic_weierstrass_eval_identity hdeg hroot hden,
      ← hg₂, ← hg₃, ← L.derivWeierstrassP_sq (ζ - z₀) hlat]
    field_simp [hsub]
    ring
  have heq_on : ∀ ζ : ℂ, ζ - z₀ ∉ L.lattice →
      ℘[L] (ζ - z₀) ≠ R.derivative.derivative.eval U₀ / 24 →
      deriv (rootWeierstrassMap R U₀ L z₀) ζ *
        (2 * iteratedDeriv 2 (rootWeierstrassMap R U₀ L z₀) ζ -
          R.derivative.eval (rootWeierstrassMap R U₀ L z₀ ζ)) = 0 := by
    intro ζ hlatζ hdenζ
    have hanaζ := analyticAt_rootWeierstrassMap R U₀ L hlatζ hdenζ
    have hev : (fun ξ ↦ deriv (rootWeierstrassMap R U₀ L z₀) ξ ^ 2) =ᶠ[𝓝 ζ]
        fun ξ ↦ R.eval (rootWeierstrassMap R U₀ L z₀ ξ) := by
      filter_upwards [hopen.mem_nhds ⟨hlatζ, hdenζ⟩] with ξ hξ
      exact hsq_all ξ hξ.1 hξ.2
    have hdiff1 : HasDerivAt (deriv (rootWeierstrassMap R U₀ L z₀))
        (iteratedDeriv 2 (rootWeierstrassMap R U₀ L z₀) ζ) ζ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hanaζ.deriv.differentiableAt.hasDerivAt
    have hL : HasDerivAt (fun ξ ↦ deriv (rootWeierstrassMap R U₀ L z₀) ξ ^ 2)
        (2 * deriv (rootWeierstrassMap R U₀ L z₀) ζ *
          iteratedDeriv 2 (rootWeierstrassMap R U₀ L z₀) ζ) ζ := by
      convert hdiff1.pow 2 using 1
      ring
    have hR : HasDerivAt (fun ξ ↦ R.eval (rootWeierstrassMap R U₀ L z₀ ξ))
        (R.derivative.eval (rootWeierstrassMap R U₀ L z₀ ζ) *
          deriv (rootWeierstrassMap R U₀ L z₀) ζ) ζ :=
      (R.hasDerivAt _).comp ζ hanaζ.differentiableAt.hasDerivAt
    have huniq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    linear_combination huniq
  intro z hlat hden
  have hana : AnalyticAt ℂ (rootWeierstrassMap R U₀ L z₀) z :=
    analyticAt_rootWeierstrassMap R U₀ L hlat hden
  refine ⟨hana, hsq_all z hlat hden, ?_⟩
  by_cases hA : R.derivative.eval U₀ = 0
  · have hconst : rootWeierstrassMap R U₀ L z₀ = fun _ ↦ U₀ := by
      ext ζ; simp [rootWeierstrassMap_def, hA]
    have hd2 : iteratedDeriv 2 (rootWeierstrassMap R U₀ L z₀) z = 0 := by
      rw [hconst, iteratedDeriv_const]; norm_num
    rw [hd2, mul_zero, rootWeierstrassMap_def, hA, zero_div, add_zero, hA]
  · have hnotconst : ¬ (deriv (rootWeierstrassMap R U₀ L z₀) =ᶠ[𝓝 z] 0) := by
      intro hdz_ev
      obtain ⟨r, hr, hr_open⟩ := Metric.isOpen_iff.mp hopen z ⟨hlat, hden⟩
      obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.mp hdz_ev
      set ρ := min r r'
      have hρ : 0 < ρ := lt_min hr hr'
      have hU_const : ∀ ζ ∈ Metric.ball z ρ,
          rootWeierstrassMap R U₀ L z₀ ζ = rootWeierstrassMap R U₀ L z₀ z := by
        intro ζ hζ
        refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball z ρ)
          (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_) hζ (Metric.mem_ball_self hρ)
        · have hξo := hr_open (Metric.ball_subset_ball (min_le_left _ _) hξ)
          exact (analyticAt_rootWeierstrassMap R U₀ L hξo.1 hξo.2).differentiableWithinAt
        · have hξo := hr_open (Metric.ball_subset_ball (min_le_left _ _) hξ)
          have hda := (analyticAt_rootWeierstrassMap R U₀ L hξo.1 hξo.2).differentiableAt
          rw [hda.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hξ)]
          exact ContinuousLinearMap.ext fun v ↦ by
            simp [hball (Metric.ball_subset_ball (min_le_right _ _) hξ)]
      apply weierstrassP_not_eventuallyConst L hlat
      rw [eventuallyConst_iff_exists_eventuallyEq]
      refine ⟨℘[L] (z - z₀), Metric.eventually_nhds_iff.mpr ⟨ρ, hρ, fun w hw ↦ ?_⟩⟩
      have hwz : w + z₀ ∈ Metric.ball z ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        rw [dist_eq_norm] at hw
        simpa [show (w + z₀) - z = w - (z - z₀) by ring] using hw
      have hU_eq := hU_const (w + z₀) hwz
      have hwo := hr_open (Metric.ball_subset_ball (min_le_left _ _) hwz)
      simp only [rootWeierstrassMap_def, add_sub_cancel_right, add_right_inj] at hU_eq
      have hden_w : 4 * (℘[L] w - R.derivative.derivative.eval U₀ / 24) ≠ 0 :=
        mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by simpa using hwo.2))
      have hden_z : 4 * (℘[L] (z - z₀) - R.derivative.derivative.eval U₀ / 24) ≠ 0 :=
        mul_ne_zero (by norm_num) (sub_ne_zero.mpr hden)
      rw [div_eq_div_iff hden_w hden_z] at hU_eq
      have hmul := mul_left_cancel₀ hA hU_eq.symm
      linear_combination hmul / 4
    have hdz_ne : ∀ᶠ ζ in 𝓝[≠] z, deriv (rootWeierstrassMap R U₀ L z₀) ζ ≠ 0 :=
      (hana.deriv.eventually_eq_zero_or_eventually_ne_zero).resolve_left hnotconst
    have hev_ode : ∀ᶠ ζ in 𝓝[≠] z,
        2 * iteratedDeriv 2 (rootWeierstrassMap R U₀ L z₀) ζ =
          R.derivative.eval (rootWeierstrassMap R U₀ L z₀ ζ) := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hlat, hden⟩), hdz_ne] with ζ hζ hdzζ
      exact sub_eq_zero.mp ((mul_eq_zero.mp (heq_on ζ hζ.1 hζ.2)).resolve_left hdzζ)
    have hana_good : AnalyticOnNhd ℂ (rootWeierstrassMap R U₀ L z₀)
        {ξ : ℂ | ξ - z₀ ∉ L.lattice ∧ ℘[L] (ξ - z₀) ≠ R.derivative.derivative.eval U₀ / 24} :=
      fun ξ hξ ↦ analyticAt_rootWeierstrassMap R U₀ L hξ.1 hξ.2
    have hcontL : ContinuousAt
        (fun ζ ↦ 2 * iteratedDeriv 2 (rootWeierstrassMap R U₀ L z₀) ζ) z := by
      have h1 : ContinuousAt (fun ζ ↦ 2 * deriv (deriv (rootWeierstrassMap R U₀ L z₀)) ζ) z :=
        continuousAt_const.mul (hana_good.deriv.deriv z ⟨hlat, hden⟩).continuousAt
      refine h1.congr (Eventually.of_forall fun ζ ↦ ?_)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcontR : ContinuousAt
        (fun ζ ↦ R.derivative.eval (rootWeierstrassMap R U₀ L z₀ ζ)) z :=
      R.derivative.continuousAt.comp hana.continuousAt
    exact eq_of_nhdsNE_continuousAt hcontL hcontR hev_ode

/-- **Existence of a Weierstrass period lattice for a nonsingular quartic**: for any polynomial
`R` of degree `≤ 4` with root `U₀` and nonzero discriminant `Δ(g₂, g₃) ≠ 0`, there exists a
`PeriodPair` `L` realizing `(g₂, g₃)` whose `rootWeierstrassMap` solves `(U')^2 = R(U)` and
`2 U'' = R'(U)`. -/
theorem exists_periodPair_rootWeierstrassMap {R : Polynomial ℂ} (hdeg : R.natDegree ≤ 4)
    {U₀ : ℂ} (hroot : R.eval U₀ = 0)
    (hΔ : weierstrassDiscriminant (quarticWeierstrassG2 R U₀) (quarticWeierstrassG3 R U₀) ≠ 0) :
    ∃ L : PeriodPair,
      L.g₂ = quarticWeierstrassG2 R U₀ ∧
      L.g₃ = quarticWeierstrassG3 R U₀ ∧
      ∀ (z₀ z : ℂ), z - z₀ ∉ L.lattice →
        ℘[L] (z - z₀) ≠ R.derivative.derivative.eval U₀ / 24 →
        AnalyticAt ℂ (rootWeierstrassMap R U₀ L z₀) z ∧
          deriv (rootWeierstrassMap R U₀ L z₀) z ^ 2 =
            R.eval (rootWeierstrassMap R U₀ L z₀ z) ∧
          2 * iteratedDeriv 2 (rootWeierstrassMap R U₀ L z₀) z =
            R.derivative.eval (rootWeierstrassMap R U₀ L z₀ z) := by
  rw [weierstrassDiscriminant_def] at hΔ
  obtain ⟨L, hg₂, hg₃⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
  exact ⟨L, hg₂, hg₃, fun z₀ z hlat hden ↦
    rootWeierstrassMap_solves_quartic_ode hdeg hroot hg₂ hg₃ z₀ z hlat hden⟩

end ForwardWeierstrassMap

/-! ### 2. Removable Lattice Charts and Phase-State Uniformization -/

section LatticeChartsAndUniformization

/-- Desingularized denominator `4 ((w - l₀)^2 (℘[L - l₀](w) - 1 / l₀^2 - w₀) + 1)` clearing the
double pole of `℘[L]` at a lattice point `l₀ ∈ L.lattice`. -/
def rootWeierstrassDen (L : PeriodPair) (l₀ w₀ w : ℂ) : ℂ :=
  4 * ((w - l₀) ^ 2 * (℘[L - l₀] w - 1 / l₀ ^ 2 - w₀) + 1)

/-- Definitional expansion of `rootWeierstrassDen`. -/
theorem rootWeierstrassDen_def (L : PeriodPair) (l₀ w₀ w : ℂ) :
    rootWeierstrassDen L l₀ w₀ w =
      4 * ((w - l₀) ^ 2 * (℘[L - l₀] w - 1 / l₀ ^ 2 - w₀) + 1) := by rfl

/-- At `w = l₀`, the desingularized denominator `rootWeierstrassDen` evaluates to `4`. -/
@[simp] theorem rootWeierstrassDen_self (L : PeriodPair) (l₀ w₀ : ℂ) :
    rootWeierstrassDen L l₀ w₀ l₀ = 4 := by
  simp [rootWeierstrassDen_def]

/-- Analyticity of `rootWeierstrassDen L l₀ w₀` at any point `w ∉ L.lattice \ {l₀}`. -/
theorem analyticAt_rootWeierstrassDen_of_notMem (L : PeriodPair) (l₀ w₀ : ℂ) {w : ℂ}
    (hw : w ∉ (L.lattice \ {l₀} : Set ℂ)) :
    AnalyticAt ℂ (rootWeierstrassDen L l₀ w₀) w :=
  analyticAt_const.mul ((((analyticAt_id.sub analyticAt_const).pow 2).mul
    (((L.analyticOnNhd_weierstrassPExcept l₀ w hw).sub analyticAt_const).sub
      analyticAt_const)).add analyticAt_const)

/-- Continuity of `rootWeierstrassDen L l₀ w₀` at `l₀`. -/
theorem continuousAt_rootWeierstrassDen (L : PeriodPair) (l₀ w₀ : ℂ) :
    ContinuousAt (rootWeierstrassDen L l₀ w₀) l₀ :=
  (analyticAt_rootWeierstrassDen_of_notMem L l₀ w₀ (by simp)).continuousAt

/-- Removable-singularity holomorphic chart
`U₀ + R'(U₀) (w - l₀)^2 / rootWeierstrassDen L l₀ (R''(U₀) / 24) w` extending
`w ↦ rootWeierstrassMap R U₀ L z₀ (w + z₀)` across a lattice point `l₀ ∈ L.lattice`. -/
def rootWeierstrassChart (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair)
    (l₀ w : ℂ) : ℂ :=
  U₀ + R.derivative.eval U₀ * (w - l₀) ^ 2 /
    rootWeierstrassDen L l₀ (R.derivative.derivative.eval U₀ / 24) w

/-- Definitional expansion of `rootWeierstrassChart`. -/
theorem rootWeierstrassChart_def (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair) (l₀ w : ℂ) :
    rootWeierstrassChart R U₀ L l₀ w =
      U₀ + R.derivative.eval U₀ * (w - l₀) ^ 2 /
        rootWeierstrassDen L l₀ (R.derivative.derivative.eval U₀ / 24) w := by rfl

/-- At the lattice point `l₀`, the removable chart `rootWeierstrassChart` evaluates to `U₀`. -/
@[simp] theorem rootWeierstrassChart_self (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair) (l₀ : ℂ) :
    rootWeierstrassChart R U₀ L l₀ l₀ = U₀ := by
  simp [rootWeierstrassChart_def]

/-- Analyticity of `rootWeierstrassChart R U₀ L l₀` at any `w ∉ L.lattice \ {l₀}` where
`rootWeierstrassDen` is nonzero. -/
theorem analyticAt_rootWeierstrassChart_of_notMem (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair)
    (l₀ : ℂ) {w : ℂ} (hw : w ∉ (L.lattice \ {l₀} : Set ℂ))
    (hden : rootWeierstrassDen L l₀ (R.derivative.derivative.eval U₀ / 24) w ≠ 0) :
    AnalyticAt ℂ (rootWeierstrassChart R U₀ L l₀) w :=
  analyticAt_const.add
    ((analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 2)).div
      (analyticAt_rootWeierstrassDen_of_notMem L l₀ (R.derivative.derivative.eval U₀ / 24) hw)
      hden)

/-- Analyticity of `rootWeierstrassChart R U₀ L l₀` at the lattice point `l₀`. -/
theorem analyticAt_rootWeierstrassChart (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair)
    (l₀ : ℂ) : AnalyticAt ℂ (rootWeierstrassChart R U₀ L l₀) l₀ :=
  analyticAt_rootWeierstrassChart_of_notMem R U₀ L l₀ (by simp) (by simp)

/-- Away from `l₀ ∈ L.lattice` where `rootWeierstrassDen` is nonzero, `℘[L] w ≠ R''(U₀) / 24` and
`rootWeierstrassChart R U₀ L l₀ w` agrees with `rootWeierstrassMap R U₀ L z₀ (w + z₀)`. -/
theorem rootWeierstrassChart_eq_map (R : Polynomial ℂ) (U₀ : ℂ) (L : PeriodPair)
    {l₀ : ℂ} (hl₀ : l₀ ∈ L.lattice) (z₀ : ℂ) {w : ℂ} (hw : w ≠ l₀)
    (hden : rootWeierstrassDen L l₀ (R.derivative.derivative.eval U₀ / 24) w ≠ 0) :
    ℘[L] w ≠ R.derivative.derivative.eval U₀ / 24 ∧
      rootWeierstrassChart R U₀ L l₀ w = rootWeierstrassMap R U₀ L z₀ (w + z₀) := by
  have hw2 : (w - l₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hw)
  have hden_eq : (w - l₀) ^ 2 * (℘[L - l₀] w - 1 / l₀ ^ 2 -
      R.derivative.derivative.eval U₀ / 24) + 1 =
      (w - l₀) ^ 2 * (℘[L] w - R.derivative.derivative.eval U₀ / 24) := by
    rw [L.weierstrassPExcept_def ⟨l₀, hl₀⟩]
    field_simp [hw2]
    ring
  simp only [rootWeierstrassDen_def, hden_eq] at hden
  have h℘_ne : ℘[L] w ≠ R.derivative.derivative.eval U₀ / 24 := by
    intro heq
    rw [heq, sub_self, mul_zero, mul_zero] at hden
    exact hden rfl
  refine ⟨h℘_ne, ?_⟩
  simp only [rootWeierstrassChart_def, rootWeierstrassDen_def, rootWeierstrassMap_def, hden_eq]
  rw [add_sub_cancel_right]
  field_simp [hw2, sub_ne_zero.mpr h℘_ne]

/-- **Elliptic uniformization of a nonsingular quartic phase state**: for a polynomial `R` of
degree `≤ 4` with simple root `U₀`, a `PeriodPair` `L` realizing `(quarticWeierstrassG2 R U₀,
quarticWeierstrassG3 R U₀)`, and a phase state `(u₁, du₁)` satisfying `u₁ ≠ U₀` and
`du₁^2 = R(u₁)`, there exists a non-lattice point `ζ₁ ∉ L.lattice` whose Weierstrass coordinates
`(℘[L] ζ₁, ℘'[L] ζ₁)` match the depressed Weierstrass image `(w₁, p₁)` of `(u₁, du₁)`. -/
theorem exists_lattice_point_of_quartic_state
    {R : Polynomial ℂ} (hdeg : R.natDegree ≤ 4)
    {U₀ : ℂ} (hroot : R.eval U₀ = 0) (hsimple : R.derivative.eval U₀ ≠ 0)
    {L : PeriodPair} (hg₂ : L.g₂ = quarticWeierstrassG2 R U₀)
    (hg₃ : L.g₃ = quarticWeierstrassG3 R U₀)
    {u₁ du₁ : ℂ} (hu₁ : u₁ ≠ U₀) (hode : du₁ ^ 2 = R.eval u₁) :
    let A := R.derivative.eval U₀
    let w₀ := R.derivative.derivative.eval U₀ / 24
    let w₁ := A / (4 * (u₁ - U₀)) + w₀
    let p₁ := -A / (4 * (u₁ - U₀) ^ 2) * du₁
    ∃ ζ₁ ∉ L.lattice, ℘[L] ζ₁ = w₁ ∧ ℘'[L] ζ₁ = p₁ ∧ w₁ ≠ w₀ ∧
      U₀ + A / (4 * (w₁ - w₀)) = u₁ := by
  intro A w₀ w₁ p₁
  have hA : A ≠ 0 := hsimple
  have hu₁_sub : u₁ - U₀ ≠ 0 := sub_ne_zero.mpr hu₁
  have hw₁_ne : w₁ ≠ w₀ := by
    simp only [w₁, ne_eq, add_eq_right]
    exact div_ne_zero hA (mul_ne_zero (by norm_num) hu₁_sub)
  have hu₁_inv : U₀ + A / (4 * (w₁ - w₀)) = u₁ := by
    have hw_sub : w₁ - w₀ = A / (4 * (u₁ - U₀)) := by simp only [w₁, add_sub_cancel_right]
    rw [hw_sub]
    field_simp [hA, hu₁_sub]
    ring
  have hcurve_pt : L.weierstrassCurve.toAffine.Nonsingular w₁ (p₁ / 2) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
      PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄,
      PeriodPair.weierstrassCurve_a₆]
    have heval := quartic_weierstrass_eval_identity hdeg hroot hw₁_ne
    rw [hu₁_inv, ← hode, ← hg₂, ← hg₃] at heval
    have hw₁_sub : w₁ - w₀ ≠ 0 := sub_ne_zero.mpr hw₁_ne
    have h4w : 4 * w₁ ^ 3 - L.g₂ * w₁ - L.g₃ =
        (16 * (w₁ - w₀) ^ 4 / A ^ 2) * du₁ ^ 2 := by
      change du₁ ^ 2 = A ^ 2 / (16 * (w₁ - w₀) ^ 4) * (4 * w₁ ^ 3 - L.g₂ * w₁ - L.g₃) at heval
      rw [heval]
      field_simp [hA, hw₁_sub]
    have hp₁_sq : (p₁ / 2) ^ 2 = (4 * w₁ ^ 3 - L.g₂ * w₁ - L.g₃) / 4 := by
      rw [h4w]
      simp only [p₁, w₁, add_sub_cancel_right]
      field_simp [hA, hu₁_sub]
      ring
    linear_combination hp₁_sq
  obtain ⟨ζ₁, hζ₁⟩ := L.weierstrassPoint_surjective (.some w₁ (p₁ / 2) hcurve_pt)
  have hζ₁_not : ζ₁ ∉ L.lattice := by
    rw [← L.weierstrassPoint_eq_zero_iff, hζ₁]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  rw [L.weierstrassPoint_of_notMem hζ₁_not, WeierstrassCurve.Affine.Point.some.injEq] at hζ₁
  exact ⟨ζ₁, hζ₁_not, hζ₁.1, (div_left_inj₀ two_ne_zero).mp hζ₁.2, hw₁_ne, hu₁_inv⟩

end LatticeChartsAndUniformization

end Papers.arxiv_2609_12006
