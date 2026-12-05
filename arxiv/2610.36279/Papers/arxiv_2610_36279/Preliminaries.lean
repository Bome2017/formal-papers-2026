module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Kewarth, "Boundary and Interior of
   Root Sets of Power Series", arXiv:2610.36279v1, https://arxiv.org/abs/2610.36279v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2610_36279.Defs

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Preliminaries on Attractors, Root Multiplicity, and Connectedness

This module formalizes the preliminary results for the power-series root set $\mathcal{M}_M$, the
attractor family $A_{\lambda, M}$, and the iterated function system branches $f_{s, \lambda}$:
1. **Lebesgue measure scaling and zero-area lemma**: complex affine scaling of planar Lebesgue
   measure (`volume_smul_compl_add`, `volume_ifsMap_image`), vanishing area of $A_{\lambda, M}$
   for $\|\lambda\| < (M + 1)^{-1/2}$ (`volume_attractorSet_eq_zero`), and empty interior
   (`interior_attractorSet_eq_empty_of_volume_eq_zero`,
   `interior_attractorSet_eq_empty_of_norm_lt`).
2. **Jensen–Parseval bound and simplicity of nonreal roots**: combination of Jensen's formula,
   convexity of $\exp$, and Parseval's identity for power series with bounded integer coefficients
   (`jensen_parseval_evalSeries_bound`), yielding simplicity
   (`analyticOrderNatAt_evalSeries_eq_one`) and nonvanishing derivative
   (`derivSeries_ne_zero_of_evalSeries_eq_zero`) at nonreal roots in the disk
   $\|\lambda\| \le (M + 1)^{-1/2}$.
3. **Hausdorff continuity of the attractor family**: Lipschitz dependence on compact sub-disks
   (`hausdorffDist_attractorSet_le`) and continuity in the Hausdorff metric
   (`tendsto_hausdorffDist_attractorSet`).
4. **Strip separation and connectedness equivalence**: horizontal strip separation for compact
   connected planar sets disjoint from their unit translate (`disjoint_add_nat_of_disjoint_add_one`)
   and the connectedness characterization $A_{\lambda, M}$ is connected iff $\lambda \in
   \mathcal{M}_M$ (`isConnected_attractorSet_iff_mem_rootSet`).

## Main declarations

- `volume_smul_compl_add`, `volume_ifsMap_image`, `volume_attractorSet_eq_zero`,
  `interior_attractorSet_eq_empty_of_volume_eq_zero`, `interior_attractorSet_eq_empty_of_norm_lt`
- `jensen_parseval_evalSeries_bound`, `analyticOrderNatAt_evalSeries_eq_one`,
  `derivSeries_ne_zero_of_evalSeries_eq_zero`
- `hausdorffDist_attractorSet_le`, `tendsto_hausdorffDist_attractorSet`
- `disjoint_add_nat_of_disjoint_add_one`, `isConnected_attractorSet_iff_mem_rootSet`

## Source correspondence

- `Interiorpts.tex` (Section 2, zero-area lemma): `volume_smul_compl_add`, `volume_ifsMap_image`,
  `volume_attractorSet_eq_zero`, `interior_attractorSet_eq_empty_of_volume_eq_zero`,
  `interior_attractorSet_eq_empty_of_norm_lt`.
- `Interiorpts.tex` (Section 2, simple-root lemma): `jensen_parseval_evalSeries_bound`,
  `analyticOrderNatAt_evalSeries_eq_one`, `derivSeries_ne_zero_of_evalSeries_eq_zero`.
- `Interiorpts.tex` (Section 2, Hausdorff continuity): `hausdorffDist_attractorSet_le`,
  `tendsto_hausdorffDist_attractorSet`.
- `Interiorpts.tex` (Section 1, connectedness equivalence): `disjoint_add_nat_of_disjoint_add_one`,
  `isConnected_attractorSet_iff_mem_rootSet`.
-/

@[expose] public section

namespace Papers.arxiv_2610_36279

section LebesgueScalingAndZeroArea

open MeasureTheory Set
open scoped ENNReal

/-- Scaling of planar Lebesgue measure under a complex affine map $z \mapsto \lambda z + c$. -/
theorem volume_smul_compl_add (lam c : ℂ) (S : Set ℂ) :
    MeasureTheory.volume ((fun z ↦ lam * z + c) '' S) =
      ENNReal.ofReal (‖lam‖ ^ 2) * MeasureTheory.volume S := by
  let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mul ℂ ℂ lam).restrictScalars ℝ
  have himg : (fun z ↦ lam * z + c) '' S = (· + c) '' (L '' S) := by
    ext w
    simp only [Set.mem_image, L, LinearMap.coe_restrictScalars, LinearMap.mul_apply',
      exists_exists_and_eq_and]
  have hdet : LinearMap.det L = ‖lam‖ ^ 2 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    have hm (i j : Fin 2) :
        (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L) i j =
          ![![lam.re, -lam.im], ![lam.im, lam.re]] i j := by
      fin_cases i <;> fin_cases j <;>
        simp [L, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    rw [hm 0 0, hm 1 1, hm 0 1, hm 1 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  rw [himg, Set.image_add_right, MeasureTheory.measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_image_linearMap, hdet, abs_of_nonneg (sq_nonneg _)]

/-- Planar Lebesgue measure scaling under an IFS branch `ifsMap lam s`. -/
theorem volume_ifsMap_image {M : ℕ} (lam : ℂ) (s : Fin (M + 1)) (S : Set ℂ) :
    MeasureTheory.volume (ifsMap lam s '' S) =
      ENNReal.ofReal (‖lam‖ ^ 2) * MeasureTheory.volume S := by
  rw [show ifsMap lam s = fun z ↦ lam * z + ((s : ℕ) : ℂ) from funext (ifsMap_apply lam s)]
  exact volume_smul_compl_add lam ((s : ℕ) : ℂ) S

/-- If $\|\lambda\| < (M + 1)^{-1/2}$, then the attractor $A_{\lambda, M}$ has Lebesgue measure
zero. -/
theorem volume_attractorSet_eq_zero {M : ℕ} {lam : ℂ}
    (hlam : ‖lam‖ < 1 / Real.sqrt ((M : ℝ) + 1)) :
    MeasureTheory.volume (attractorSet M lam) = 0 := by
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt ((M : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((M : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hlam1 : ‖lam‖ < 1 := hlam.trans_le (div_le_one_of_le₀ hsqrt_ge (by positivity))
  have hsq : ((M : ℝ) + 1) * ‖lam‖ ^ 2 < 1 := by
    have h1 : ‖lam‖ ^ 2 < (1 / Real.sqrt ((M : ℝ) + 1)) ^ 2 :=
      pow_lt_pow_left₀ hlam (norm_nonneg lam) two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt hM1.le] at h1
    calc ((M : ℝ) + 1) * ‖lam‖ ^ 2
        < ((M : ℝ) + 1) * (1 / ((M : ℝ) + 1)) := by gcongr
      _ = 1 := mul_one_div_cancel hM1.ne'
  have hcomp : IsCompact (attractorSet M lam) := isCompact_attractorSet hlam1
  have hfin : MeasureTheory.volume (attractorSet M lam) ≠ ⊤ := hcomp.measure_lt_top.ne
  have hle : MeasureTheory.volume (attractorSet M lam) ≤
      ENNReal.ofReal (((M : ℝ) + 1) * ‖lam‖ ^ 2) * MeasureTheory.volume (attractorSet M lam) := by
    calc MeasureTheory.volume (attractorSet M lam)
        = MeasureTheory.volume (⋃ s : Fin (M + 1), ifsMap lam s '' attractorSet M lam) := by
          rw [attractorSet_eq_iUnion hlam1]
      _ ≤ ∑' s : Fin (M + 1), MeasureTheory.volume (ifsMap lam s '' attractorSet M lam) :=
          measure_iUnion_le _
      _ = ∑ _s : Fin (M + 1),
            ENNReal.ofReal (‖lam‖ ^ 2) * MeasureTheory.volume (attractorSet M lam) := by
          rw [tsum_fintype]
          refine Finset.sum_congr rfl fun s _ ↦ volume_ifsMap_image lam s (attractorSet M lam)
      _ = ((M + 1 : ℕ) : ℝ≥0∞) *
            (ENNReal.ofReal (‖lam‖ ^ 2) * MeasureTheory.volume (attractorSet M lam)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((M : ℝ) + 1) * ‖lam‖ ^ 2) *
            MeasureTheory.volume (attractorSet M lam) := by
          rw [← mul_assoc, ENNReal.ofReal_mul hM1.le]
          congr 1
          rw [show ((M : ℝ) + 1) = ((M + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  by_contra hne
  have hlt : ENNReal.ofReal (((M : ℝ) + 1) * ‖lam‖ ^ 2) *
        MeasureTheory.volume (attractorSet M lam) <
      1 * MeasureTheory.volume (attractorSet M lam) := by
    simpa [mul_comm] using ENNReal.mul_lt_mul_right hne hfin (ENNReal.ofReal_lt_one.mpr hsq)
  rw [one_mul] at hlt
  exact not_le_of_gt hlt hle

/-- If $A_{\lambda, M}$ has zero planar Lebesgue measure, then its interior is empty. -/
theorem interior_attractorSet_eq_empty_of_volume_eq_zero {M : ℕ} {lam : ℂ}
    (hvol : MeasureTheory.volume (attractorSet M lam) = 0) :
    interior (attractorSet M lam) = ∅ :=
  isOpen_interior.eq_empty_of_measure_zero (MeasureTheory.measure_mono_null interior_subset hvol)

/-- If $\|\lambda\| < (M + 1)^{-1/2}$, then the attractor $A_{\lambda, M}$ has empty interior. -/
theorem interior_attractorSet_eq_empty_of_norm_lt {M : ℕ} {lam : ℂ}
    (hlam : ‖lam‖ < 1 / Real.sqrt ((M : ℝ) + 1)) :
    interior (attractorSet M lam) = ∅ :=
  interior_attractorSet_eq_empty_of_volume_eq_zero (volume_attractorSet_eq_zero hlam)

end LebesgueScalingAndZeroArea

section JensenParsevalAndSimpleRoots

open Filter MeasureTheory Metric Real
open scoped Topology

private lemma iteratedDeriv_evalSeries_conj {p : ℕ → ℤ} {C : ℝ} (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) :
    ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv k (evalSeries p) (starRingEnd ℂ z) =
        starRingEnd ℂ (iteratedDeriv k (evalSeries p) z) := by
  intro k
  induction k with
  | zero =>
      intro z _
      simp [iteratedDeriv_zero, evalSeries_conj]
  | succ k ih =>
      intro z hz
      let g := iteratedDeriv k (evalSeries p)
      have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
        dsimp [g]
        rw [iteratedDeriv_eq_iterate]
        exact (analyticOnNhd_evalSeries hp w hw).iterated_deriv k
      have hw_ball : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have hgz_diff : DifferentiableAt ℂ g z := (hg_an z hz).differentiableAt
      have heq_nhds : g =ᶠ[𝓝 (starRingEnd ℂ z)]
          fun u ↦ starRingEnd ℂ (g (starRingEnd ℂ u)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw_ball] with u hu
        have hu' : starRingEnd ℂ u ∈ Metric.ball (0 : ℂ) 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hu
        rw [← ih (starRingEnd ℂ u) hu', Complex.conj_conj]
      have hderiv_conj : HasDerivAt (fun u ↦ starRingEnd ℂ (g (starRingEnd ℂ u)))
          (starRingEnd ℂ (deriv g z)) (starRingEnd ℂ z) := by
        rw [hasDerivAt_iff_tendsto]
        have hlim := hasDerivAt_iff_tendsto.mp hgz_diff.hasDerivAt
        have hmaps : Filter.Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ z)) (𝓝 z) := by
          convert (Complex.continuous_conj.continuousAt (x := starRingEnd ℂ z)).tendsto
          exact (Complex.conj_conj z).symm
        refine (hlim.comp hmaps).congr fun u ↦ ?_
        simp only [Function.comp_apply, smul_eq_mul]
        have h1 : starRingEnd ℂ (g (starRingEnd ℂ u)) -
            starRingEnd ℂ (g (starRingEnd ℂ (starRingEnd ℂ z))) -
            (u - starRingEnd ℂ z) * starRingEnd ℂ (deriv g z) =
            starRingEnd ℂ (g (starRingEnd ℂ u) - g z -
              (starRingEnd ℂ u - z) * deriv g z) := by
          simp only [Complex.conj_conj, map_sub, map_mul]
        rw [h1, Complex.norm_conj]
        have h2 : ‖u - starRingEnd ℂ z‖ = ‖starRingEnd ℂ u - z‖ := by
          rw [← Complex.norm_conj (u - starRingEnd ℂ z), map_sub, Complex.conj_conj]
        rw [h2]
      have hderiv_g : HasDerivAt g (starRingEnd ℂ (deriv g z)) (starRingEnd ℂ z) :=
        hderiv_conj.congr_of_eventuallyEq heq_nhds
      rw [iteratedDeriv_succ]
      exact hderiv_g.deriv

private lemma analyticOrderAt_evalSeries_ne_top {p : ℕ → ℤ} {C : ℝ}
    (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) (hp0 : p 0 ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : analyticOrderAt (evalSeries p) z ≠ ⊤ := by
  refine (analyticOnNhd_evalSeries hp).analyticOrderAt_ne_top_of_isPreconnected
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hz ?_
  have hf0 : evalSeries p 0 ≠ 0 := by simp [evalSeries_zero, hp0]
  have h0 := (analyticOnNhd_evalSeries hp 0
    (Metric.mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero
  rw [h0.mpr hf0]
  exact ENat.zero_ne_top

private lemma analyticOrderNatAt_evalSeries_conj {p : ℕ → ℤ} {C : ℝ}
    (hp : ∀ j, ‖(p j : ℂ)‖ ≤ C) (hp0 : p 0 ≠ 0) {lam : ℂ}
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderNatAt (evalSeries p) (starRingEnd ℂ lam) =
      analyticOrderNatAt (evalSeries p) lam := by
  have hne : analyticOrderAt (evalSeries p) lam ≠ ⊤ :=
    analyticOrderAt_evalSeries_ne_top hp hp0 hlam
  have hlam_c : starRingEnd ℂ lam ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hlam
  set m := analyticOrderNatAt (evalSeries p) lam
  have hm : analyticOrderAt (evalSeries p) lam = m := (Nat.cast_analyticOrderNatAt hne).symm
  have hiter :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      (analyticOnNhd_evalSeries hp lam hlam)).mp hm
  have hm_c : analyticOrderAt (evalSeries p) (starRingEnd ℂ lam) = m := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticOnNhd_evalSeries hp _ hlam_c)]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [iteratedDeriv_evalSeries_conj hp k lam hlam, hiter.1 k hk, map_zero]
    · rw [iteratedDeriv_evalSeries_conj hp m lam hlam, ne_eq, map_eq_zero]
      exact hiter.2
  rw [analyticOrderNatAt, hm_c, ENat.toNat_natCast]

private lemma exp_two_mul_circleAverage_log_norm_le {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R)) (hf0 : f 0 ≠ 0) :
    Real.exp (2 * Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R) ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 R := by
  have hconn : IsConnected (Metric.closedBall (0 : ℂ) R) :=
    ⟨⟨0, Metric.mem_closedBall_self hR.le⟩, (convex_closedBall 0 R).isPreconnected⟩
  have hcodisc_ball : f ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (Metric.closedBall (0 : ℂ) R) :=
    hf.preimage_zero_mem_codiscreteWithin hf0 (Metric.mem_closedBall_self hR.le) hconn
  have hcodisc_sphere : f ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |R|) :=
    Filter.codiscreteWithin_mono (by rw [abs_of_pos hR]; exact Metric.sphere_subset_closedBall)
      hcodisc_ball
  have hae_ne : ∀ᵐ θ ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      f (circleMap 0 R θ) ≠ 0 := by
    rw [← Set.uIoc_of_le Real.two_pi_pos.le]
    exact ae_restrict_le_codiscreteWithin measurableSet_uIoc
      (Filter.codiscreteWithin_mono (Set.subset_univ _)
        (circleMap_preimage_codiscrete hR.ne' hcodisc_sphere))
  let u : ℝ → ℝ := fun θ ↦
    if f (circleMap 0 R θ) = 0 then 0 else Real.log (‖f (circleMap 0 R θ)‖ ^ 2)
  have hu_ae : u =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))]
      fun θ ↦ 2 * Real.log ‖f (circleMap 0 R θ)‖ := by
    filter_upwards [hae_ne] with θ hθ
    simp [u, hθ, Real.log_pow]
  have hexp_ae :
      (fun θ ↦ Real.exp (u θ)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))]
        fun θ ↦ ‖f (circleMap 0 R θ)‖ ^ 2 := by
    filter_upwards [hae_ne] with θ hθ
    dsimp [u]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hθ),
      Real.exp_log (sq_pos_of_pos (norm_pos_iff.mpr hθ))]
  have hint_log : CircleIntegrable (fun z ↦ Real.log ‖f z‖) 0 R :=
    (hf.mono (by
      rw [abs_of_pos hR]
      exact Metric.sphere_subset_closedBall)).meromorphicOn.circleIntegrable_log_norm
  have hint_u : MeasureTheory.IntegrableOn u (Set.Ioc 0 (2 * Real.pi)) MeasureTheory.volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (hint_log.const_mul 2)).congr_fun_ae hu_ae.symm
  have hcont_sq : ContinuousOn (fun θ ↦ ‖f (circleMap 0 R θ)‖ ^ 2) (Set.Icc 0 (2 * Real.pi)) := by
    refine ((hf.continuousOn.comp (continuous_circleMap 0 R).continuousOn fun θ _ ↦ ?_).norm).pow 2
    simp [abs_of_pos hR]
  have hint_exp : MeasureTheory.IntegrableOn (fun θ ↦ Real.exp (u θ))
      (Set.Ioc 0 (2 * Real.pi)) MeasureTheory.volume :=
    (hcont_sq.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun_ae hexp_ae.symm
  have hvol0 : MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero, ne_eq, ENNReal.ofReal_eq_zero]; linarith [Real.pi_pos]
  have hvol_top : MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hjensen := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
    hvol0 hvol_top (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hint_u hint_exp
  have hvol_eq : MeasureTheory.volume.real (Set.Ioc (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
    rw [MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  have havg_u : (⨍ θ in Set.Ioc 0 (2 * Real.pi), u θ) =
      2 * Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R := by
    rw [setAverage_congr_fun measurableSet_Ioc (ae_imp_of_ae_restrict hu_ae),
      MeasureTheory.setAverage_eq, hvol_eq, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_const_mul, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
    ring
  have havg_exp : (⨍ θ in Set.Ioc 0 (2 * Real.pi), Real.exp (u θ)) =
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 R := by
    rw [setAverage_congr_fun measurableSet_Ioc (ae_imp_of_ae_restrict hexp_ae),
      MeasureTheory.setAverage_eq, hvol_eq, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      Real.circleAverage_def]
  rwa [havg_u, havg_exp] at hjensen

private lemma integral_exp_int_mul_I (n : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hn
  · simp [hn]
  · have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have htop : Complex.exp ((n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [htop]
    simp

private lemma circleAverage_norm_sq_coeffPoly (N : ℕ) (p : ℕ → ℤ) (R : ℝ) :
    Real.circleAverage (fun z ↦ ‖Polynomial.eval z (coeffPoly N p)‖ ^ 2) 0 R =
      ∑ j ∈ Finset.range (N + 1), (p j : ℝ) ^ 2 * R ^ (2 * j) := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have hpt : ∀ θ : ℝ, ‖Polynomial.eval (circleMap 0 R θ) (coeffPoly N p)‖ ^ 2 =
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ((p j : ℂ) * (p k : ℂ) * (R : ℂ) ^ (j + k)) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ))).re := by
    intro θ
    rw [← Complex.ofReal_re (‖Polynomial.eval (circleMap 0 R θ) (coeffPoly N p)‖ ^ 2),
      Complex.ofReal_pow, ← Complex.mul_conj', eval_coeffPoly_eq, map_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, map_intCast, circleMap_zero, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp ((k : ℂ) * ((θ : ℂ) * -Complex.I)) =
        Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((p j : ℂ) * ((R : ℂ) ^ j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)))) *
          ((p k : ℂ) * ((R : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * -Complex.I))))
        = ((p j : ℂ) * (p k : ℂ) * ((R : ℂ) ^ j * (R : ℂ) ^ k)) *
            (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp ((k : ℂ) * ((θ : ℂ) * -Complex.I))) := by ring
      _ = ((p j : ℂ) * (p k : ℂ) * (R : ℂ) ^ (j + k)) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
          rw [pow_add, hexp]
  simp_rw [hpt]
  have hint_term : ∀ j k : ℕ, IntervalIntegrable (fun θ : ℝ ↦
      ((p j : ℂ) * (p k : ℂ) * (R : ℂ) ^ (j + k)) *
        Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := fun j k ↦
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hint_outer : ∀ j : ℕ, IntervalIntegrable (fun θ : ℝ ↦
      ∑ k ∈ Finset.range (N + 1),
        ((p j : ℂ) * (p k : ℂ) * (R : ℂ) ^ (j + k)) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) := fun j ↦
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hint_sum : IntervalIntegrable (fun θ : ℝ ↦
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ((p j : ℂ) * (p k : ℂ) * (R : ℂ) ^ (j + k)) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.reCLM (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ((p j : ℂ) * (p k : ℂ) * (R : ℂ) ^ (j + k)) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ))) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm hint_sum,
    intervalIntegral.integral_finsetSum fun j _ ↦ hint_outer j]
  have hsum : (∑ j ∈ Finset.range (N + 1),
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∑ k ∈ Finset.range (N + 1),
        ((p j : ℂ) * (p k : ℂ) * (R : ℂ) ^ (j + k)) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ))) =
      ∑ j ∈ Finset.range (N + 1),
        ((p j : ℂ) * (p j : ℂ) * (R : ℂ) ^ (2 * j)) * ((2 * Real.pi : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint_term j k]
    have hinner : ∑ k ∈ Finset.range (N + 1),
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ((p j : ℂ) * (p k : ℂ) * (R : ℂ) ^ (j + k)) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
        ∑ k ∈ Finset.range (N + 1),
          if k = j then ((p j : ℂ) * (p j : ℂ) * (R : ℂ) ^ (2 * j)) * ((2 * Real.pi : ℝ) : ℂ)
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      by_cases hkj : k = j
      · subst hkj; simp [two_mul]
      · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp [hkj, hne]
    rw [hinner, Finset.sum_ite_eq' _ _ _]
    simp [hj]
  rw [hsum]
  simp only [Complex.reCLM_apply, map_sum, Complex.ofReal_re, ← Complex.ofReal_intCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [← Finset.sum_mul, mul_comm _ (2 * Real.pi), ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma tendsto_circleAverage_norm_sq_coeffPoly {M : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Filter.Tendsto
      (fun N ↦ Real.circleAverage (fun z ↦ ‖Polynomial.eval z (coeffPoly N p)‖ ^ 2) 0 R)
      Filter.atTop
      (𝓝 (Real.circleAverage (fun z ↦ ‖evalSeries p z‖ ^ 2) 0 R)) := by
  let f := evalSeries p
  let B : ℝ := |(p 0 : ℝ)| + (M : ℝ) / (1 - R)
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  have hf_bound : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, ‖f z‖ ≤ B := by
    intro z hz
    have hzn : ‖z‖ = R := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_nonneg hR0] using hz
    have htail := norm_evalSeries_sub_coeffPoly_le (N := 0) (fun j hj ↦ hp j hj) (hzn ▸ hR1)
    have h0 : Polynomial.eval z (coeffPoly 0 p) = (p 0 : ℂ) := by simp [eval_coeffPoly_eq]
    rw [h0, hzn, pow_one] at htail
    have hnorm0 : ‖(p 0 : ℂ)‖ = |(p 0 : ℝ)| := Complex.norm_intCast (p 0)
    have hRle : (M : ℝ) * R / (1 - R) ≤ (M : ℝ) / (1 - R) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hR1.le) h1R.le
    calc ‖f z‖ = ‖(f z - (p 0 : ℂ)) + (p 0 : ℂ)‖ := by ring_nf
      _ ≤ ‖f z - (p 0 : ℂ)‖ + ‖(p 0 : ℂ)‖ := norm_add_le _ _
      _ ≤ (M : ℝ) / (1 - R) + |(p 0 : ℝ)| := add_le_add (htail.trans hRle) hnorm0.le
      _ = B := add_comm _ _
  have hdiff_bound : ∀ N : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) |R|,
      |‖Polynomial.eval z (coeffPoly N p)‖ ^ 2 - ‖f z‖ ^ 2| ≤
        (2 * B + (M : ℝ) / (1 - R)) * ((M : ℝ) * R ^ (N + 1) / (1 - R)) := by
    intro N z hz
    have hzn : ‖z‖ = R := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_nonneg hR0] using hz
    have htail := norm_evalSeries_sub_coeffPoly_le (N := N) (fun j hj ↦ hp j (by omega))
      (hzn ▸ hR1)
    rw [hzn, norm_sub_rev] at htail
    have hFN : ‖Polynomial.eval z (coeffPoly N p)‖ ≤ B + (M : ℝ) / (1 - R) := by
      have hpow : R ^ (N + 1) ≤ 1 := pow_le_one₀ hR0 hR1.le
      have htail' : (M : ℝ) * R ^ (N + 1) / (1 - R) ≤ (M : ℝ) / (1 - R) :=
        div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hpow) h1R.le
      calc ‖Polynomial.eval z (coeffPoly N p)‖
          = ‖(Polynomial.eval z (coeffPoly N p) - f z) + f z‖ := by ring_nf
        _ ≤ ‖Polynomial.eval z (coeffPoly N p) - f z‖ + ‖f z‖ := norm_add_le _ _
        _ ≤ (M : ℝ) / (1 - R) + B := add_le_add (htail.trans htail') (hf_bound z hz)
        _ = B + (M : ℝ) / (1 - R) := add_comm _ _
    have hsub_norm : |‖Polynomial.eval z (coeffPoly N p)‖ - ‖f z‖| ≤
        (M : ℝ) * R ^ (N + 1) / (1 - R) :=
      (abs_norm_sub_norm_le _ _).trans htail
    rw [show ‖Polynomial.eval z (coeffPoly N p)‖ ^ 2 - ‖f z‖ ^ 2 =
        (‖Polynomial.eval z (coeffPoly N p)‖ - ‖f z‖) *
          (‖Polynomial.eval z (coeffPoly N p)‖ + ‖f z‖) by ring, abs_mul]
    have hsum_abs : |‖Polynomial.eval z (coeffPoly N p)‖ + ‖f z‖| ≤
        2 * B + (M : ℝ) / (1 - R) := by
      rw [abs_of_nonneg (by positivity)]
      linarith [hf_bound z hz, hFN]
    rw [mul_comm]
    exact mul_le_mul hsum_abs hsub_norm (abs_nonneg _) (by positivity)
  have havg_bound : ∀ N : ℕ,
      |Real.circleAverage (fun z ↦ ‖Polynomial.eval z (coeffPoly N p)‖ ^ 2) 0 R -
        Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 R| ≤
        (2 * B + (M : ℝ) / (1 - R)) * ((M : ℝ) * R ^ (N + 1) / (1 - R)) := by
    intro N
    have hcont1 : Continuous fun z : ℂ ↦ ‖Polynomial.eval z (coeffPoly N p)‖ ^ 2 := by
      simp_rw [eval_coeffPoly_eq]; fun_prop
    have hci1 : CircleIntegrable (fun z ↦ ‖Polynomial.eval z (coeffPoly N p)‖ ^ 2) 0 R :=
      ContinuousOn.circleIntegrable' hcont1.continuousOn
    have hci2 : CircleIntegrable (fun z ↦ ‖f z‖ ^ 2) 0 R := by
      obtain ⟨C, hpC⟩ := exists_bound_of_one_le_mem_coeffE hp
      have hcont : ContinuousOn (fun z ↦ ‖f z‖ ^ 2) (Metric.sphere 0 |R|) := by
        refine ((continuousOn_evalSeries hpC).mono ?_).norm.pow 2
        intro z hz
        rw [Metric.mem_sphere, dist_zero_right, abs_of_nonneg hR0] at hz
        simpa [Metric.mem_ball, dist_zero_right, hz] using hR1
      exact ContinuousOn.circleIntegrable' hcont
    rw [← Real.circleAverage_fun_sub hci1 hci2]
    refine Real.abs_circleAverage_le_circleAverage_abs.trans
      (Real.circleAverage_mono_on_of_le_circle (hci1.sub hci2).abs fun z hz ↦ hdiff_bound N z hz)
  have htend_rhs : Filter.Tendsto (fun N : ℕ ↦
      (2 * B + (M : ℝ) / (1 - R)) * ((M : ℝ) * R ^ (N + 1) / (1 - R)))
      Filter.atTop (𝓝 0) := by
    simpa [mul_zero, zero_div] using
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1).comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul (M : ℝ)).div_const (1 - R)).const_mul
          (2 * B + (M : ℝ) / (1 - R))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htend_rhs
  simpa [Real.norm_eq_abs] using havg_bound N

/-- Jensen–Parseval bound for power series with $p_0 \neq 0$ and $p_j \in E_M$ ($j \ge 1$):
at any nonreal $\lambda$ with $0 < \|\lambda\| < R < 1$, the multiplicity $m$ of $\lambda$ satisfies
$(R / \|\lambda\|)^{4m} \le 1 + M^2 R^2 / (p_0^2 (1 - R^2))$. -/
theorem jensen_parseval_evalSeries_bound {M : ℕ} {p : ℕ → ℤ} (hp0 : p 0 ≠ 0)
    (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_im : lam.im ≠ 0)
    {R : ℝ} (hR_gt : ‖lam‖ < R) (hR_lt : R < 1) :
    (R / ‖lam‖) ^ (4 * analyticOrderNatAt (evalSeries p) lam) ≤
      1 + ((M : ℝ) ^ 2 * R ^ 2) / ((p 0 : ℝ) ^ 2 * (1 - R ^ 2)) := by
  have hR_pos : 0 < R := (norm_nonneg lam).trans_lt hR_gt
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  obtain ⟨C, hpC⟩ := exists_bound_of_one_le_mem_coeffE hp
  have hf_ball : AnalyticOnNhd ℂ (evalSeries p) (Metric.ball 0 1) :=
    analyticOnNhd_evalSeries hpC
  have hcb_sub : Metric.closedBall (0 : ℂ) |R| ⊆ Metric.ball (0 : ℂ) 1 := by
    rw [abs_of_pos hR_pos]
    exact Metric.closedBall_subset_ball hR_lt
  have hf_cb : AnalyticOnNhd ℂ (evalSeries p) (Metric.closedBall 0 |R|) := hf_ball.mono hcb_sub
  have hf0 : evalSeries p 0 ≠ 0 := by simp [evalSeries_zero, hp0]
  have hjensen := hf_cb.circleAverage_log_norm hf0
  rw [evalSeries_zero, Complex.norm_intCast] at hjensen
  have hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hR_gt.trans hR_lt
  have hlam_cb : lam ∈ Metric.closedBall (0 : ℂ) |R| := by
    rw [abs_of_pos hR_pos, Metric.mem_closedBall, dist_zero_right]; exact hR_gt.le
  have hlam_c_cb : starRingEnd ℂ lam ∈ Metric.closedBall (0 : ℂ) |R| := by
    rw [abs_of_pos hR_pos, Metric.mem_closedBall, dist_zero_right, Complex.norm_conj]
    exact hR_gt.le
  let m := analyticOrderNatAt (evalSeries p) lam
  have hm_conj : analyticOrderNatAt (evalSeries p) (starRingEnd ℂ lam) = m :=
    analyticOrderNatAt_evalSeries_conj hpC hp0 hlam_ball
  have hdiv_lam :
      (MeromorphicOn.divisor (evalSeries p) (Metric.closedBall 0 |R|) lam : ℝ) = m := by
    rw [hf_cb.meromorphicOn.divisor_eq_analyticOrderNatAt (hf_cb lam hlam_cb) hlam_cb]
    simp [m]
  have hdiv_conj :
      (MeromorphicOn.divisor (evalSeries p) (Metric.closedBall 0 |R|) (starRingEnd ℂ lam) : ℝ) =
        m := by
    rw [hf_cb.meromorphicOn.divisor_eq_analyticOrderNatAt (hf_cb _ hlam_c_cb) hlam_c_cb, hm_conj]
    simp [m]
  have hne_conj : starRingEnd ℂ lam ≠ lam := fun h ↦ hlam_im (Complex.conj_eq_iff_im.mp h)
  let D := MeromorphicOn.divisor (evalSeries p) (Metric.closedBall 0 |R|)
  let g : ℂ → ℝ := fun u ↦ (D u : ℝ) * Real.log (R * ‖0 - u‖⁻¹)
  have hg_nonneg : ∀ u : ℂ, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |R|
    · have hD0 : (0 : ℝ) ≤ D u := by
        exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_cb u
      by_cases hu0 : u = 0
      · subst hu0; simp [g]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have huR : ‖u‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR_pos] using hu
        have h1le : 1 ≤ R * ‖0 - u‖⁻¹ := by
          rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div hu_pos]; exact huR
        exact mul_nonneg hD0 (Real.log_nonneg h1le)
    · have hD0 : D u = 0 := Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
      simp [g, hD0]
  have hsupp : g.support.Finite := by
    refine (D.finiteSupport (isCompact_closedBall 0 |R|)).subset fun u hu ↦ ?_
    intro hnot
    exact hu (by simp [g, hnot])
  have hpair_le : g lam + g (starRingEnd ℂ lam) ≤ ∑ᶠ u : ℂ, g u := by
    let S : Finset ℂ := insert lam (insert (starRingEnd ℂ lam) hsupp.toFinset)
    have hsub : g.support ⊆ S := fun u hu ↦
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsupp.mem_toFinset.mpr hu))
    rw [finsum_eq_sum_of_support_subset g hsub]
    have hsub2 : ({lam, starRingEnd ℂ lam} : Finset ℂ) ⊆ S := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [S]
    rw [← Finset.sum_pair hne_conj.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun u _ _ ↦ hg_nonneg u
  have hglam : g lam = (m : ℝ) * Real.log (R / ‖lam‖) := by
    dsimp [g, D]; rw [hdiv_lam, zero_sub, norm_neg, div_eq_mul_inv]
  have hgconj : g (starRingEnd ℂ lam) = (m : ℝ) * Real.log (R / ‖lam‖) := by
    dsimp [g, D]; rw [hdiv_conj, zero_sub, norm_neg, Complex.norm_conj, div_eq_mul_inv]
  have hjensen_ineq : 2 * (m : ℝ) * Real.log (R / ‖lam‖) + Real.log |(p 0 : ℝ)| ≤
      Real.circleAverage (fun z ↦ Real.log ‖evalSeries p z‖) 0 R := by
    rw [hjensen]
    linarith [hpair_le, hglam, hgconj]
  have hexp_le := Real.exp_le_exp.mpr (by linarith [hjensen_ineq] :
    2 * Real.log |(p 0 : ℝ)| + 4 * (m : ℝ) * Real.log (R / ‖lam‖) ≤
      2 * Real.circleAverage (fun z ↦ Real.log ‖evalSeries p z‖) 0 R)
  have hp0_ne : (p 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp0
  have hp0_sq_pos : 0 < (p 0 : ℝ) ^ 2 := sq_pos_of_ne_zero hp0_ne
  have hexp_lhs : Real.exp (2 * Real.log |(p 0 : ℝ)| + 4 * (m : ℝ) * Real.log (R / ‖lam‖)) =
      (p 0 : ℝ) ^ 2 * (R / ‖lam‖) ^ (4 * m) := by
    rw [Real.exp_add, show (2 : ℝ) * Real.log |(p 0 : ℝ)| = Real.log (|(p 0 : ℝ)| ^ 2) by
        rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_ne_zero (abs_ne_zero.mpr hp0_ne)), sq_abs,
      show (4 : ℝ) * (m : ℝ) * Real.log (R / ‖lam‖) = ((4 * m : ℕ) : ℝ) * Real.log (R / ‖lam‖) by
        push_cast; ring,
      ← Real.log_pow, Real.exp_log (pow_pos (div_pos hR_pos hlam_pos) _)]
  have hconc := exp_two_mul_circleAverage_log_norm_le hR_pos (abs_of_pos hR_pos ▸ hf_cb) hf0
  have hparseval_le : ∀ N : ℕ,
      Real.circleAverage (fun z ↦ ‖Polynomial.eval z (coeffPoly N p)‖ ^ 2) 0 R ≤
        (p 0 : ℝ) ^ 2 + (M : ℝ) ^ 2 * R ^ 2 / (1 - R ^ 2) := by
    intro N
    rw [circleAverage_norm_sq_coeffPoly N p R, Finset.sum_range_succ']
    simp only [pow_zero, mul_zero, mul_one]
    have hR2_nonneg : 0 ≤ R ^ 2 := sq_nonneg R
    have hR2_lt : R ^ 2 < 1 := by nlinarith
    have htail : ∑ j ∈ Finset.range N, (p (j + 1) : ℝ) ^ 2 * R ^ (2 * (j + 1)) ≤
        (M : ℝ) ^ 2 * R ^ 2 / (1 - R ^ 2) := by
      calc ∑ j ∈ Finset.range N, (p (j + 1) : ℝ) ^ 2 * R ^ (2 * (j + 1))
          ≤ ∑ j ∈ Finset.range N, (M : ℝ) ^ 2 * R ^ 2 * (R ^ 2) ^ j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hpj : |(p (j + 1) : ℝ)| ≤ (M : ℝ) := by
              exact_mod_cast abs_int_le_of_mem_coeffE (hp (j + 1) (by omega))
            have hsq : (p (j + 1) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [abs_le.mp hpj]
            have hpowj : R ^ (2 * (j + 1)) = R ^ 2 * (R ^ 2) ^ j := by
              rw [mul_add, mul_one, pow_add, pow_mul, mul_comm ((R ^ 2) ^ j)]
            calc (p (j + 1) : ℝ) ^ 2 * R ^ (2 * (j + 1))
                = (p (j + 1) : ℝ) ^ 2 * (R ^ 2 * (R ^ 2) ^ j) := by rw [hpowj]
              _ ≤ (M : ℝ) ^ 2 * (R ^ 2 * (R ^ 2) ^ j) :=
                  mul_le_mul_of_nonneg_right hsq (by positivity)
              _ = (M : ℝ) ^ 2 * R ^ 2 * (R ^ 2) ^ j := by ring
        _ = (M : ℝ) ^ 2 * R ^ 2 * ∑ j ∈ Finset.range N, (R ^ 2) ^ j := by rw [← Finset.mul_sum]
        _ ≤ (M : ℝ) ^ 2 * R ^ 2 * ∑' j : ℕ, (R ^ 2) ^ j := by
            gcongr
            exact (summable_geometric_of_lt_one hR2_nonneg hR2_lt).sum_le_tsum
              (Finset.range N) fun _ _ ↦ by positivity
        _ = (M : ℝ) ^ 2 * R ^ 2 / (1 - R ^ 2) := by
            rw [tsum_geometric_of_lt_one hR2_nonneg hR2_lt, div_eq_mul_inv]
    linarith
  have havg_sq_le : Real.circleAverage (fun z ↦ ‖evalSeries p z‖ ^ 2) 0 R ≤
      (p 0 : ℝ) ^ 2 + (M : ℝ) ^ 2 * R ^ 2 / (1 - R ^ 2) :=
    le_of_tendsto (tendsto_circleAverage_norm_sq_coeffPoly hp hR_pos.le hR_lt)
      (Filter.Eventually.of_forall hparseval_le)
  have hmul_le : (p 0 : ℝ) ^ 2 * (R / ‖lam‖) ^ (4 * m) ≤
      (p 0 : ℝ) ^ 2 + (M : ℝ) ^ 2 * R ^ 2 / (1 - R ^ 2) := by
    rw [← hexp_lhs]
    exact hexp_le.trans (hconc.trans havg_sq_le)
  have hdiv := div_le_div_of_nonneg_right hmul_le hp0_sq_pos.le
  rw [mul_div_cancel_left₀ _ hp0_sq_pos.ne', add_div, div_self hp0_sq_pos.ne',
    div_div, mul_comm (1 - R ^ 2)] at hdiv
  exact hdiv

/-- Every nonreal root $\lambda$ of `evalSeries p` with $p_0 = 1$, $p_j \in E_M$ ($j \ge 1$), and
$\|\lambda\| \le (M + 1)^{-1/2}$ is simple, i.e. has analytic order $1$. -/
theorem analyticOrderNatAt_evalSeries_eq_one {M : ℕ} (hM : 1 ≤ M) {p : ℕ → ℤ} (hp0 : p 0 = 1)
    (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) {lam : ℂ} (hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1)
    (hlam_im : lam.im ≠ 0) (hlam_le : ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1))
    (hroot : evalSeries p lam = 0) :
    analyticOrderNatAt (evalSeries p) lam = 1 := by
  have hlam0 : lam ≠ 0 := by rintro rfl; simp at hlam_im
  have hp0_ne : p 0 ≠ 0 := by omega
  obtain ⟨C, hpC⟩ := exists_bound_of_one_le_mem_coeffE hp
  have hf_an : AnalyticAt ℂ (evalSeries p) lam := analyticOnNhd_evalSeries hpC lam hlam_ball
  have hne_top : analyticOrderAt (evalSeries p) lam ≠ ⊤ :=
    analyticOrderAt_evalSeries_ne_top hpC hp0_ne hlam_ball
  set m := analyticOrderNatAt (evalSeries p) lam
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have h0 : analyticOrderAt (evalSeries p) lam = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hne_top]
      exact congrArg Nat.cast hm0
    exact (hf_an.analyticOrderAt_eq_zero.mp h0) hroot
  have hm_lt2 : m < 2 := by
    by_contra! hm2
    let R : ℝ := Real.sqrt (4 / 5)
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1_ge2 : (2 : ℝ) ≤ (M : ℝ) + 1 := by linarith
    have hR2 : R ^ 2 = 4 / 5 := Real.sq_sqrt (by norm_num)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
    have hR_lt1 : R < 1 := by
      calc R = Real.sqrt (4 / 5) := rfl
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 1 := Real.sqrt_one
    have hlam_lt_R : ‖lam‖ < R := by
      have h1 : (1 / Real.sqrt ((M : ℝ) + 1)) ^ 2 ≤ 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        exact one_div_le_one_div_of_le (by norm_num) hM1_ge2
      have hsq_lt : ‖lam‖ ^ 2 < R ^ 2 := by
        calc ‖lam‖ ^ 2 ≤ (1 / Real.sqrt ((M : ℝ) + 1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2
          _ ≤ 1 / 2 := h1
          _ < 4 / 5 := by norm_num
          _ = R ^ 2 := hR2.symm
      nlinarith [norm_nonneg lam, hR_pos]
    have hbound := jensen_parseval_evalSeries_bound hp0_ne hp hlam0 hlam_im hlam_lt_R hR_lt1
    rw [hp0, Int.cast_one, one_pow, one_mul, hR2] at hbound
    have hrhs : 1 + (M : ℝ) ^ 2 * (4 / 5) / (1 - 4 / 5) = 1 + 4 * (M : ℝ) ^ 2 := by ring
    rw [hrhs] at hbound
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
    have hlam_sq_le : ‖lam‖ ^ 2 ≤ 1 / ((M : ℝ) + 1) := by
      calc ‖lam‖ ^ 2 ≤ (1 / Real.sqrt ((M : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2
        _ = 1 / ((M : ℝ) + 1) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hratio_sq : 4 * ((M : ℝ) + 1) / 5 ≤ (R / ‖lam‖) ^ 2 := by
      rw [div_pow, hR2]
      calc 4 * ((M : ℝ) + 1) / 5 = (4 / 5) / (1 / ((M : ℝ) + 1)) := by
            field_simp [show (M : ℝ) + 1 ≠ 0 by positivity]
        _ ≤ (4 / 5) / ‖lam‖ ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hlam_pos) hlam_sq_le
    have hratio_ge1 : (1 : ℝ) ≤ R / ‖lam‖ := (one_le_div hlam_pos).mpr hlam_lt_R.le
    have hpow8 : (4 * ((M : ℝ) + 1) / 5) ^ 4 ≤ (R / ‖lam‖) ^ (4 * m) := by
      calc (4 * ((M : ℝ) + 1) / 5) ^ 4 ≤ ((R / ‖lam‖) ^ 2) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hratio_sq 4
        _ = (R / ‖lam‖) ^ 8 := by ring
        _ ≤ (R / ‖lam‖) ^ (4 * m) := pow_le_pow_right₀ hratio_ge1 (by omega)
    have hpoly : 1 + 4 * (M : ℝ) ^ 2 < (4 * ((M : ℝ) + 1) / 5) ^ 4 := by
      have hy : 0 ≤ (M : ℝ) - 1 := sub_nonneg.mpr hM_real
      have hdiff : (4 * ((M : ℝ) + 1) / 5) ^ 4 - (1 + 4 * (M : ℝ) ^ 2) =
          (256 * ((M : ℝ) - 1) ^ 4 + 2048 * ((M : ℝ) - 1) ^ 3 +
            3644 * ((M : ℝ) - 1) ^ 2 + 3192 * ((M : ℝ) - 1) + 971) / 625 := by ring
      linarith [show (0 : ℝ) < (256 * ((M : ℝ) - 1) ^ 4 + 2048 * ((M : ℝ) - 1) ^ 3 +
        3644 * ((M : ℝ) - 1) ^ 2 + 3192 * ((M : ℝ) - 1) + 971) / 625 by positivity]
    linarith
  omega

/-- Under the hypotheses of the simple-root lemma, the derivative series `derivSeries p` does not
vanish at $\lambda$. -/
theorem derivSeries_ne_zero_of_evalSeries_eq_zero {M : ℕ} (hM : 1 ≤ M) {p : ℕ → ℤ}
    (hp0 : p 0 = 1) (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) {lam : ℂ}
    (hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1) (hlam_im : lam.im ≠ 0)
    (hlam_le : ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1)) (hroot : evalSeries p lam = 0) :
    derivSeries p lam ≠ 0 := by
  have hp0_ne : p 0 ≠ 0 := by omega
  obtain ⟨C, hpC⟩ := exists_bound_of_one_le_mem_coeffE hp
  have hf_an : AnalyticAt ℂ (evalSeries p) lam := analyticOnNhd_evalSeries hpC lam hlam_ball
  have hne_top : analyticOrderAt (evalSeries p) lam ≠ ⊤ :=
    analyticOrderAt_evalSeries_ne_top hpC hp0_ne hlam_ball
  have hord1 : analyticOrderAt (evalSeries p) lam = ((0 : ℕ) : ℕ∞) + 1 := by
    rw [← Nat.cast_analyticOrderNatAt hne_top,
      analyticOrderNatAt_evalSeries_eq_one hM hp0 hp hlam_ball hlam_im hlam_le hroot,
      Nat.cast_one, Nat.cast_zero, zero_add]
  have hderiv_ord : analyticOrderAt (deriv (evalSeries p)) lam = 0 := by
    change analyticOrderAt (deriv (evalSeries p)) lam = ((0 : ℕ) : ℕ∞)
    exact (analyticOrderAt_deriv_eq_iff (n := 0) hf_an hroot).mp hord1
  rw [← deriv_evalSeries_eq hpC hlam_ball]
  exact hf_an.deriv.analyticOrderAt_eq_zero.mp hderiv_ord

end JensenParsevalAndSimpleRoots

section HausdorffContinuity

open Filter Metric
open scoped Topology

private lemma norm_pow_sub_pow_le {r : ℝ} (hr0 : 0 ≤ r) {x y : ℂ} (hx : ‖x‖ ≤ r)
    (hy : ‖y‖ ≤ r) : ∀ k : ℕ, ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ ((k : ℝ) + 1) * r ^ k * ‖x - y‖
  | 0 => by simp
  | k + 1 => by
      have ih := norm_pow_sub_pow_le hr0 hx hy k
      have hsplit : x ^ (k + 2) - y ^ (k + 2) =
          x * (x ^ (k + 1) - y ^ (k + 1)) + (x - y) * y ^ (k + 1) := by ring
      rw [hsplit]
      have h1 : ‖x * (x ^ (k + 1) - y ^ (k + 1))‖ ≤
          r * (((k : ℝ) + 1) * r ^ k * ‖x - y‖) := by
        rw [norm_mul]; exact mul_le_mul hx ih (norm_nonneg _) hr0
      have h2 : ‖(x - y) * y ^ (k + 1)‖ ≤ ‖x - y‖ * r ^ (k + 1) := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy (k + 1))
          (norm_nonneg _)
      calc ‖x * (x ^ (k + 1) - y ^ (k + 1)) + (x - y) * y ^ (k + 1)‖
          ≤ ‖x * (x ^ (k + 1) - y ^ (k + 1))‖ + ‖(x - y) * y ^ (k + 1)‖ := norm_add_le _ _
        _ ≤ r * (((k : ℝ) + 1) * r ^ k * ‖x - y‖) + ‖x - y‖ * r ^ (k + 1) := add_le_add h1 h2
        _ = ((↑(k + 1) : ℝ) + 1) * r ^ (k + 1) * ‖x - y‖ := by push_cast; rw [pow_succ]; ring

private lemma tsum_add_one_mul_pow_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ((k : ℝ) + 1) * r ^ k = 1 / (1 - r) ^ 2 := by
  have hrn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  rw [show (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) = fun k : ℕ ↦ (k : ℝ) * r ^ k + r ^ k from
      funext fun k ↦ by ring,
    (hasSum_coe_mul_geometric_of_norm_lt_one hrn).summable.tsum_add
      (summable_geometric_of_lt_one hr0 hr1),
    tsum_coe_mul_geometric_of_norm_lt_one hrn, tsum_geometric_of_lt_one hr0 hr1, inv_eq_one_div]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  field_simp [hne]
  ring

private lemma summable_add_one_mul_pow_local {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) := by
  have hrn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  exact ((hasSum_coe_mul_geometric_of_norm_lt_one hrn).summable.add
    (summable_geometric_of_lt_one hr0 hr1)).congr fun k : ℕ ↦ by ring

/-- Quantitative Hausdorff Lipschitz bound for the attractor map $\lambda \mapsto A_{\lambda, M}$
on every closed disk $\overline{B}(0, r)$ with $0 \le r < 1$. -/
theorem hausdorffDist_attractorSet_le {M : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {lam eta : ℂ} (hlam : ‖lam‖ ≤ r) (heta : ‖eta‖ ≤ r) :
    Metric.hausdorffDist (attractorSet M lam) (attractorSet M eta) ≤
      (M : ℝ) / (1 - r) ^ 2 * ‖lam - eta‖ := by
  have hlam1 : ‖lam‖ < 1 := hlam.trans_lt hr1
  have heta1 : ‖eta‖ < 1 := heta.trans_lt hr1
  have hpt : ∀ b : ℕ → ℤ, (∀ j, b j ∈ digitT M) →
      ‖(∑' j : ℕ, (b j : ℂ) * lam ^ j) - (∑' j : ℕ, (b j : ℂ) * eta ^ j)‖ ≤
        (M : ℝ) / (1 - r) ^ 2 * ‖lam - eta‖ := fun b hb ↦ by
    have hbC : ∀ j, ‖(b j : ℂ)‖ ≤ (M : ℝ) := fun j ↦ norm_int_le_of_mem_digitT (hb j)
    have hs_lam := summable_evalSeries hbC hlam1
    have hs_eta := summable_evalSeries hbC heta1
    rw [← hs_lam.tsum_sub hs_eta, (hs_lam.sub hs_eta).tsum_eq_zero_add]
    simp only [pow_zero, mul_one, sub_self, zero_add]
    have hnorm_sum : Summable (fun k : ℕ ↦
        ‖(b (k + 1) : ℂ) * lam ^ (k + 1) - (b (k + 1) : ℂ) * eta ^ (k + 1)‖) :=
      (((summable_nat_add_iff 1).mpr (summable_norm_evalSeries hbC hlam1)).add
        ((summable_nat_add_iff 1).mpr (summable_norm_evalSeries hbC heta1))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ norm_sub_le _ _
    have hrhs_sum : Summable (fun k : ℕ ↦ (M : ℝ) * (((k : ℝ) + 1) * r ^ k * ‖lam - eta‖)) :=
      ((summable_add_one_mul_pow_local hr0 hr1).mul_right ‖lam - eta‖).mul_left (M : ℝ)
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ((hnorm_sum.tsum_le_tsum (fun k ↦ ?_)
      hrhs_sum).trans ?_)
    · rw [← mul_sub, norm_mul]
      exact mul_le_mul (hbC (k + 1)) (norm_pow_sub_pow_le hr0 hlam heta k) (norm_nonneg _)
        (Nat.cast_nonneg _)
    · rw [tsum_mul_left, tsum_mul_right, tsum_add_one_mul_pow_eq hr0 hr1]; ring_nf; rfl
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro x hx; obtain ⟨b, hb, rfl⟩ := mem_attractorSet_iff.mp hx
    exact ⟨_, mem_attractorSet_iff.mpr ⟨b, hb, rfl⟩, by rw [Complex.dist_eq]; exact hpt b hb⟩
  · rintro y hy; obtain ⟨b, hb, rfl⟩ := mem_attractorSet_iff.mp hy
    exact ⟨_, mem_attractorSet_iff.mpr ⟨b, hb, rfl⟩,
      by rw [Complex.dist_eq, norm_sub_rev]; exact hpt b hb⟩

/-- Continuity of $\lambda \mapsto A_{\lambda, M}$ in the Hausdorff distance on $\mathbb{D}$. -/
theorem tendsto_hausdorffDist_attractorSet {M : ℕ} {lam : ℂ}
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    Filter.Tendsto (fun eta ↦ Metric.hausdorffDist (attractorSet M eta) (attractorSet M lam))
      (𝓝 lam) (𝓝 0) := by
  have hlam1 : ‖lam‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlam
  let r : ℝ := (‖lam‖ + 1) / 2
  have hlam_r : ‖lam‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hnhds : Metric.ball (0 : ℂ) r ∈ 𝓝 lam :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hlam_r)
  have hlim : Filter.Tendsto (fun eta : ℂ ↦ (M : ℝ) / (1 - r) ^ 2 * ‖eta - lam‖)
      (𝓝 lam) (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id).const_mul ((M : ℝ) / (1 - r) ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg) ?_
  filter_upwards [hnhds] with eta heta
  exact hausdorffDist_attractorSet_le ((norm_nonneg lam).trans hlam_r.le) hr1
    (by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp heta).le) hlam_r.le

end HausdorffContinuity

section ConnectednessEquivalence

open Complex Metric Set TauCeti
open scoped Real Topology

private lemma joinedIn_of_mem_connectedComponentIn_strip {S B : Set ℂ} (hSc : Convex ℝ S)
    (hB : IsClosed B) {a b : ℂ} (ha : a ∈ S \ B) (hb : b ∈ connectedComponentIn (S \ B) a) :
    JoinedIn (S \ B) a b := by
  have _ : LocallyPathConnectedSpace S := hSc.locallyPathConnectedSpace
  let U : Set S := (Subtype.val : S → ℂ) ⁻¹' Bᶜ
  have _ : LocallyPathConnectedSpace U :=
    (hB.isOpen_compl.preimage continuous_subtype_val).locallyPathConnectedSpace
  let K : Set ℂ := connectedComponentIn (S \ B) a
  have hK_sub : K ⊆ S \ B := connectedComponentIn_subset _ _
  let K₀ : Set S := (Subtype.val : S → ℂ) ⁻¹' K
  have hK₀_pre : IsPreconnected K₀ := Topology.IsInducing.subtypeVal.isPreconnected_image.mp <| by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (hK_sub.trans Set.sdiff_subset)]
    exact isPreconnected_connectedComponentIn
  let K₁ : Set U := (Subtype.val : U → S) ⁻¹' K₀
  have hK₀_sub : K₀ ⊆ U := fun x hx ↦ (hK_sub hx).2
  have hK₁_pre : IsPreconnected K₁ := Topology.IsInducing.subtypeVal.isPreconnected_image.mp <| by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hK₀_sub]
    exact hK₀_pre
  let a₁ : U := ⟨⟨a, ha.1⟩, ha.2⟩
  let b₁ : U := ⟨⟨b, (hK_sub hb).1⟩, (hK_sub hb).2⟩
  have hb₁_pc : b₁ ∈ pathComponent a₁ := by
    rw [pathComponent_eq_connectedComponent]
    exact (hK₁_pre.subset_connectedComponent (mem_connectedComponentIn ha : a₁ ∈ K₁)) hb
  obtain ⟨γ₁⟩ := hb₁_pc
  exact ⟨γ₁.map (continuous_subtype_val.comp continuous_subtype_val),
    fun t ↦ ⟨(γ₁ t).1.2, (γ₁ t).2⟩⟩

private lemma borsuk_mem_slitPlane_of_notMem_segment {q₁ q₂ z : ℂ}
    (hz : z ∉ segment ℝ q₁ q₂) : (z - q₁) / (z - q₂) ∈ Complex.slitPlane := by
  have hz2 : z ≠ q₂ := fun h ↦ hz (h ▸ right_mem_segment ℝ q₁ q₂)
  rw [Complex.mem_slitPlane_iff]
  by_contra! hnot
  rcases hnot with ⟨hre, him⟩
  let r : ℝ := -((z - q₁) / (z - q₂)).re
  have hr0 : 0 ≤ r := neg_nonneg.mpr hre
  have heq_r : (z - q₁) / (z - q₂) = ((-r : ℝ) : ℂ) := Complex.ext (by simp [r]) (by simp [him])
  have hmul : z - q₁ = ((-r : ℝ) : ℂ) * (z - q₂) := (div_eq_iff (sub_ne_zero.mpr hz2)).mp heq_r
  have h1r : (0 : ℝ) < 1 + r := by linarith
  have hz_seg : z = (1 / (1 + r)) • q₁ + (r / (1 + r)) • q₂ := by
    have hmul' : (1 + (r : ℂ)) * z = q₁ + (r : ℂ) * q₂ := by
      push_cast at hmul; linear_combination hmul
    have hc : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast h1r.ne'
    apply mul_left_cancel₀ hc
    rw [hmul', Complex.real_smul, Complex.real_smul, mul_add]
    push_cast
    field_simp [hc]
  exact hz ⟨1 / (1 + r), r / (1 + r), by positivity, by positivity, by field_simp [h1r.ne'],
    hz_seg.symm⟩

private lemma segment_path_mem_box {a b : ℂ} {P : ℂ → Prop}
    (hconv : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 → P (s • a + t • b)) :
    ∃ γ : Path a b, ∀ z ∈ range γ, P z := by
  refine ⟨⟨⟨fun t ↦ ((1 - (t : ℝ)) • a + (t : ℝ) • b), by fun_prop⟩, by simp, by simp⟩, ?_⟩
  rintro z ⟨t, rfl⟩
  exact hconv (1 - (t : ℝ)) (t : ℝ) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)

private lemma arg_pos_of_re_pos_im_pos (w : ℂ) (hre : 0 < w.re) (him : 0 < w.im) :
    0 < w.arg ∧ w.arg < Real.pi / 2 :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
    (fun h ↦ him.ne' (Complex.arg_eq_zero_iff.mp h.symm).2),
   (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2⟩

private lemma arg_neg_of_re_pos_im_neg (w : ℂ) (hre : 0 < w.re) (him : w.im < 0) :
    -(Real.pi / 2) < w.arg ∧ w.arg < 0 :=
  ⟨(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).1,
   Complex.arg_neg_iff.mpr him⟩

private lemma eq_of_exp_eq_of_im_diff_lt {u v : ℂ} (hexp : Complex.exp u = Complex.exp v)
    (hbound : |u.im - v.im| < 2 * Real.pi) : u = v := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  have h2pi_im : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by simp
  have h2pi_re : (2 * (Real.pi : ℂ) * Complex.I).re = 0 := by simp
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    h2pi_im, h2pi_re, mul_zero, add_zero] at him
  have hk0 : k = 0 := by
    by_contra hkne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have him' : u.im - v.im = (k : ℝ) * (2 * Real.pi) := by linarith
    rw [him', abs_mul, abs_of_pos Real.two_pi_pos] at hbound
    nlinarith [Real.pi_pos]
  rw [hk, hk0]; simp

private lemma mem_Icc_of_convex_combo {x y lo hi a b : ℝ} (hxlo : lo ≤ x) (hxhi : x ≤ hi)
    (hylo : lo ≤ y) (hyhi : y ≤ hi) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lo ≤ a * x + b * y ∧ a * x + b * y ≤ hi :=
  ⟨by calc lo = a * lo + b * lo := by linear_combination -lo * hab
      _ ≤ a * x + b * y :=
        add_le_add (mul_le_mul_of_nonneg_left hxlo ha) (mul_le_mul_of_nonneg_left hylo hb),
   by calc a * x + b * y ≤ a * hi + b * hi :=
        add_le_add (mul_le_mul_of_nonneg_left hxhi ha) (mul_le_mul_of_nonneg_left hyhi hb)
      _ = hi := by linear_combination hi * hab⟩

private lemma convex_strip (hmin hmax : ℝ) : Convex ℝ {z : ℂ | hmin ≤ z.im ∧ z.im ≤ hmax} :=
  fun _ hx _ hy _ _ ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.smul_im, smul_eq_mul]
    exact mem_Icc_of_convex_combo hx.1 hx.2 hy.1 hy.2 ha hb hab

private lemma notMem_connectedComponentIn_strip_sdiff {B : Set ℂ} (hBc : IsCompact B)
    (hBconn : IsConnected B) {p₁ p₂ : ℂ} (hp₁ : p₁ ∈ B) (hp₂ : p₂ ∈ B)
    (h_max : ∀ z ∈ B, z.im ≤ p₁.im) (hlt : p₂.im < p₁.im)
    {x_min x_max : ℝ} (hx_min : ∀ z ∈ B, x_min ≤ z.re) (hx_max : ∀ z ∈ B, z.re ≤ x_max) :
    ((x_max + 1 : ℝ) : ℂ) + (p₂.im : ℂ) * Complex.I ∉
      connectedComponentIn ({z : ℂ | p₂.im ≤ z.im ∧ z.im ≤ p₁.im} \ B)
        (((x_min - 1 : ℝ) : ℂ) + (p₂.im : ℂ) * Complex.I) := by
  intro hconn
  let S : Set ℂ := {z : ℂ | p₂.im ≤ z.im ∧ z.im ≤ p₁.im}
  let z_L : ℂ := ((x_min - 1 : ℝ) : ℂ) + (p₂.im : ℂ) * Complex.I
  let z_R : ℂ := ((x_max + 1 : ℝ) : ℂ) + (p₂.im : ℂ) * Complex.I
  have hzL_mem : z_L ∈ S \ B := by
    refine ⟨⟨by simp [z_L], by simp [z_L, hlt.le]⟩, fun hB ↦ ?_⟩
    have := hx_min z_L hB; simp [z_L] at this; linarith
  obtain ⟨γ, hγ_mem⟩ :=
    joinedIn_of_mem_connectedComponentIn_strip (convex_strip p₂.im p₁.im) hBc.isClosed hzL_mem hconn
  let q₁ : ℂ := p₁ + Complex.I
  let q₂ : ℂ := p₂ - Complex.I
  let B' : Set ℂ := B ∪ segment ℝ p₁ q₁ ∪ segment ℝ p₂ q₂
  have hB'_conn : IsConnected B' :=
    (hBconn.union ⟨p₁, hp₁, left_mem_segment ℝ p₁ q₁⟩
      ((convex_segment p₁ q₁).isConnected ⟨p₁, left_mem_segment ℝ p₁ q₁⟩)).union
      ⟨p₂, Or.inl hp₂, left_mem_segment ℝ p₂ q₂⟩
      ((convex_segment p₂ q₂).isConnected ⟨p₂, left_mem_segment ℝ p₂ q₂⟩)
  have hq₁_B' : q₁ ∈ B' := Or.inl (Or.inr (right_mem_segment ℝ p₁ q₁))
  have hq₂_B' : q₂ ∈ B' := Or.inr (right_mem_segment ℝ p₂ q₂)
  have hB'_disj_γ : B' ⊆ (range γ)ᶜ := by
    rintro w hwB' ⟨t, rfl⟩
    have htS := hγ_mem t
    rcases hwB' with (hw | hw) | hw
    · exact htS.2 hw
    · obtain ⟨a, b, ha, hb, hab, heq⟩ := hw
      have him : (γ t).im = p₁.im + b := by
        rw [← heq]; simp [q₁, Complex.add_im]; linear_combination p₁.im * hab
      have hb0 : b = 0 := by linarith [htS.1.2]
      have ha1 : a = 1 := by linarith
      have hwp1 : γ t = p₁ := by rw [← heq, ha1, hb0]; simp
      exact htS.2 (hwp1 ▸ hp₁)
    · obtain ⟨a, b, ha, hb, hab, heq⟩ := hw
      have him : (γ t).im = p₂.im - b := by
        rw [← heq]; simp [q₂, Complex.add_im]; linear_combination p₂.im * hab
      have hb0 : b = 0 := by linarith [htS.1.1]
      have ha1 : a = 1 := by linarith
      have hwp2 : γ t = p₂ := by rw [← heq, ha1, hb0]; simp
      rw [hwp2] at htS; exact htS.2 hp₂
  let Box : Set ℂ := {z : ℂ | x_min ≤ z.re ∧ z.re ≤ x_max ∧ z.im ≤ p₁.im + 1}
  have hBox_conv : Convex ℝ Box := fun x hx y hy a b ha hb hab ↦ by
    simp only [Box, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    have hre := mem_Icc_of_convex_combo hx.1 hx.2.1 hy.1 hy.2.1 ha hb hab
    have him := mem_Icc_of_convex_combo (lo := min x.im y.im) (hi := p₁.im + 1)
      (min_le_left _ _) hx.2.2 (min_le_right _ _) hy.2.2 ha hb hab
    exact ⟨hre.1, hre.2, him.2⟩
  have hp₁_box : p₁ ∈ Box := ⟨hx_min p₁ hp₁, hx_max p₁ hp₁, by linarith [h_max p₁ hp₁]⟩
  have hp₂_box : p₂ ∈ Box := ⟨hx_min p₂ hp₂, hx_max p₂ hp₂, by linarith [h_max p₂ hp₂]⟩
  have hq₁_box : q₁ ∈ Box := ⟨by simpa [q₁] using hp₁_box.1, by simpa [q₁] using hp₁_box.2.1,
    by simp [q₁]⟩
  have hq₂_box : q₂ ∈ Box := ⟨by simpa [q₂] using hp₂_box.1, by simpa [q₂] using hp₂_box.2.1,
    by simp [q₂]; linarith [hlt]⟩
  have hB'_box : B' ⊆ Box :=
    Set.union_subset
      (Set.union_subset (fun z hz ↦ ⟨hx_min z hz, hx_max z hz, by linarith [h_max z hz]⟩)
        (hBox_conv.segment_subset hp₁_box hq₁_box))
      (hBox_conv.segment_subset hp₂_box hq₂_box)
  have hseg_box : segment ℝ q₁ q₂ ⊆ Box := hBox_conv.segment_subset hq₁_box hq₂_box
  let w_L : ℂ := ((x_min - 1 : ℝ) : ℂ) + ((p₁.im + 2 : ℝ) : ℂ) * Complex.I
  let w_R : ℂ := ((x_max + 1 : ℝ) : ℂ) + ((p₁.im + 2 : ℝ) : ℂ) * Complex.I
  obtain ⟨σ₁, hσ₁⟩ := segment_path_mem_box (a := z_L) (b := w_L)
    (P := fun z ↦ z.re = x_min - 1) fun s t _ _ hst ↦ by
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, z_L, w_L, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
      linear_combination (x_min - 1) * hst
  obtain ⟨σ₂, hσ₂⟩ := segment_path_mem_box (a := w_L) (b := w_R)
    (P := fun z ↦ z.im = p₁.im + 2) fun s t _ _ hst ↦ by
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, w_L, w_R, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
        zero_add]
      linear_combination (p₁.im + 2) * hst
  obtain ⟨σ₃, hσ₃⟩ := segment_path_mem_box (a := w_R) (b := z_R)
    (P := fun z ↦ z.re = x_max + 1) fun s t _ _ hst ↦ by
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, w_R, z_R, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im]
      linear_combination (x_max + 1) * hst
  let σ : Path z_L z_R := (σ₁.trans σ₂).trans σ₃
  have hσ_box : ∀ z ∈ range σ, z ∉ Box := fun z hz hbox ↦ by
    rcases (by simpa [σ, Path.trans_range] using hz :
      z ∈ (range σ₁ ∪ range σ₂) ∪ range σ₃) with (h1 | h2) | h3
    · linarith [hσ₁ _ h1, hbox.1]
    · linarith [hσ₂ _ h2, hbox.2.2]
    · linarith [hσ₃ _ h3, hbox.2.1]
  have hB'_disj : B' ⊆ (range γ ∪ range σ)ᶜ := fun z hz hmem ↦
    hmem.elim (fun h1 ↦ hB'_disj_γ hz h1) fun h2 ↦ hσ_box z h2 (hB'_box hz)
  have hclosed_union : IsClosed (range γ ∪ range σ) :=
    ((isCompact_range γ.continuous).union (isCompact_range σ.continuous)).isClosed
  obtain ⟨L, hLc, hLeq⟩ := hasContinuousLogOn_iff.mp (hasContinuousLogOn_sub_div_sub hclosed_union
    (hB'_conn.isPreconnected.subset_connectedComponentIn hq₁_B' hB'_disj hq₂_B'))
  let logS : ℂ → ℂ := fun z ↦
    (Real.pi : ℂ) * Complex.I + Complex.log (Complex.I * (z - q₁)) -
      Complex.log (-Complex.I * (z - q₂))
  have hS_log_slit1 : ∀ z ∈ S, Complex.I * (z - q₁) ∈ Complex.slitPlane := fun z hz ↦ by
    rw [Complex.mem_slitPlane_iff]; refine Or.inl ?_
    simp [q₁, Complex.mul_re, Complex.sub_im]; linarith [hz.2]
  have hS_log_slit2 : ∀ z ∈ S, -Complex.I * (z - q₂) ∈ Complex.slitPlane := fun z hz ↦ by
    rw [Complex.mem_slitPlane_iff]; refine Or.inl ?_
    simp [q₂, Complex.mul_re, Complex.sub_im]; linarith [hz.1]
  have hS_exp : ∀ z ∈ S, Complex.exp (logS z) = (z - q₁) / (z - q₂) := fun z hz ↦ by
    have h1 := Complex.slitPlane_ne_zero (hS_log_slit1 z hz)
    have h2 := Complex.slitPlane_ne_zero (hS_log_slit2 z hz)
    have hz2 : z - q₂ ≠ 0 := fun h ↦ h2 (by simp [h])
    dsimp [logS]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log h1,
      Complex.exp_log h2]
    field_simp [hz2]
  have hγ_S : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.extend t ∈ S := fun t ht ↦ by
    change γ.extend ((⟨t, ht⟩ : unitInterval) : ℝ) ∈ S
    rw [γ.extend_apply]; exact (hγ_mem ⟨t, ht⟩).1
  have hdiff_γ : logS z_R - L z_R = logS z_L - L z_L := by
    let d : ℝ → ℂ := fun t ↦ logS (γ.extend t) - L (γ.extend t)
    have hcL : ContinuousOn (fun t : ℝ ↦ L (γ.extend t)) (Set.Icc 0 1) :=
      hLc.comp γ.continuous_extend.continuousOn fun t _ ↦
        Or.inl (γ.extend_range ▸ Set.mem_range_self t)
    have hc1 :=
      ((continuous_const.mul (γ.continuous_extend.sub continuous_const)).continuousOn).clog
        fun t ht ↦ hS_log_slit1 _ (hγ_S t ht)
    have hc2 :=
      ((continuous_const.mul (γ.continuous_extend.sub continuous_const)).continuousOn).clog
        fun t ht ↦ hS_log_slit2 _ (hγ_S t ht)
    have hd_exp : ∀ w ∈ d '' Set.Icc 0 1, Complex.exp w = 1 := by
      rintro w ⟨t, ht, rfl⟩
      have hgt_S := hγ_S t ht
      have h1 : γ.extend t - q₁ ≠ 0 := fun h ↦
        Complex.slitPlane_ne_zero (hS_log_slit1 _ hgt_S) (by simp [h])
      have h4 : γ.extend t - q₂ ≠ 0 := fun h ↦
        Complex.slitPlane_ne_zero (hS_log_slit2 _ hgt_S) (by simp [h])
      dsimp [d]
      rw [Complex.exp_sub, hS_exp _ hgt_S,
        hLeq _ (Or.inl (γ.extend_range ▸ Set.mem_range_self t)), div_self (div_ne_zero h1 h4)]
    simpa [d, z_L, z_R] using eq_of_isPreconnected_of_forall_exp_eq_one
      (isPreconnected_Icc.image d (((continuousOn_const.add hc1).sub hc2).sub hcL)) hd_exp
      (Set.mem_image_of_mem d (right_mem_Icc.mpr zero_le_one))
      (Set.mem_image_of_mem d (left_mem_Icc.mpr zero_le_one))
  have hσ_slit : ∀ z ∈ range σ, (z - q₁) / (z - q₂) ∈ Complex.slitPlane := fun z hz ↦
    borsuk_mem_slitPlane_of_notMem_segment fun hseg ↦ hσ_box z hz (hseg_box hseg)
  have hdiff_σ : Complex.log ((z_R - q₁) / (z_R - q₂)) - L z_R =
      Complex.log ((z_L - q₁) / (z_L - q₂)) - L z_L := by
    let d : ℝ → ℂ := fun t ↦
      Complex.log ((σ.extend t - q₁) / (σ.extend t - q₂)) - L (σ.extend t)
    have hcL : ContinuousOn (fun t : ℝ ↦ L (σ.extend t)) (Set.Icc 0 1) :=
      hLc.comp σ.continuous_extend.continuousOn fun t _ ↦
        Or.inr (σ.extend_range ▸ Set.mem_range_self t)
    have hc_div :
        ContinuousOn (fun t : ℝ ↦ (σ.extend t - q₁) / (σ.extend t - q₂)) (Set.Icc 0 1) :=
      (σ.continuous_extend.continuousOn.sub continuousOn_const).div
        (σ.continuous_extend.continuousOn.sub continuousOn_const) fun t _ ↦
        sub_ne_zero.mpr fun h ↦
          hσ_box (σ.extend t) (σ.extend_range ▸ Set.mem_range_self t) (h ▸ hB'_box hq₂_B')
    have hd_cont := (hc_div.clog fun t _ ↦
      hσ_slit _ (σ.extend_range ▸ Set.mem_range_self t)).sub hcL
    have hd_exp : ∀ w ∈ d '' Set.Icc 0 1, Complex.exp w = 1 := by
      rintro w ⟨t, _, rfl⟩
      have hnz : (σ.extend t - q₁) / (σ.extend t - q₂) ≠ 0 :=
        Complex.slitPlane_ne_zero (hσ_slit _ (σ.extend_range ▸ Set.mem_range_self t))
      dsimp [d]
      rw [Complex.exp_sub, Complex.exp_log hnz,
        hLeq _ (Or.inr (σ.extend_range ▸ Set.mem_range_self t)), div_self hnz]
    simpa [d, z_L, z_R] using eq_of_isPreconnected_of_forall_exp_eq_one
      (isPreconnected_Icc.image d hd_cont) hd_exp
      (Set.mem_image_of_mem d (right_mem_Icc.mpr zero_le_one))
      (Set.mem_image_of_mem d (left_mem_Icc.mpr zero_le_one))
  have hzL_S : z_L ∈ S := ⟨by simp [z_L], by simp [z_L, hlt.le]⟩
  have hzR_S : z_R ∈ S := ⟨by simp [z_R], by simp [z_R, hlt.le]⟩
  have hlog_eq_L : logS z_L = Complex.log ((z_L - q₁) / (z_L - q₂)) := by
    refine eq_of_exp_eq_of_im_diff_lt ?_ ?_
    · rw [hS_exp z_L hzL_S,
        Complex.exp_log (Complex.slitPlane_ne_zero (hσ_slit z_L ⟨0, σ.source⟩))]
    · have ha := arg_neg_of_re_pos_im_neg (Complex.I * (z_L - q₁))
        (by simp [z_L, q₁, Complex.mul_re, Complex.sub_im]; linarith)
        (by simp [z_L, q₁, Complex.mul_im, Complex.sub_re]; linarith [hx_min p₁ hp₁])
      have hb := arg_pos_of_re_pos_im_pos (-Complex.I * (z_L - q₂))
        (by simp [z_L, q₂, Complex.mul_re, Complex.sub_im])
        (by simp [z_L, q₂, Complex.mul_im, Complex.sub_re]; linarith [hx_min p₂ hp₂])
      simp only [logS, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.log_im]
      rw [abs_lt]
      exact ⟨by linarith [Complex.arg_le_pi ((z_L - q₁) / (z_L - q₂))],
        by linarith [Complex.neg_pi_lt_arg ((z_L - q₁) / (z_L - q₂))]⟩
  have hlog_eq_R :
      logS z_R = Complex.log ((z_R - q₁) / (z_R - q₂)) + 2 * Real.pi * Complex.I := by
    refine eq_of_exp_eq_of_im_diff_lt ?_ ?_
    · rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hS_exp z_R hzR_S,
        Complex.exp_log (Complex.slitPlane_ne_zero (hσ_slit z_R ⟨1, σ.target⟩))]
    · have hc := arg_pos_of_re_pos_im_pos (Complex.I * (z_R - q₁))
        (by simp [z_R, q₁, Complex.mul_re, Complex.sub_im]; linarith)
        (by simp [z_R, q₁, Complex.mul_im, Complex.sub_re]; linarith [hx_max p₁ hp₁])
      have hd := arg_neg_of_re_pos_im_neg (-Complex.I * (z_R - q₂))
        (by simp [z_R, q₂, Complex.mul_re, Complex.sub_im])
        (by simp [z_R, q₂, Complex.mul_im, Complex.sub_re]; linarith [hx_max p₂ hp₂])
      have h2pi_re : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by simp
      simp only [logS, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
        Complex.log_im, h2pi_re]
      rw [abs_lt]
      exact ⟨by linarith [Complex.arg_le_pi ((z_R - q₁) / (z_R - q₂))],
        by linarith [Complex.neg_pi_lt_arg ((z_R - q₁) / (z_R - q₂))]⟩
  have h2pi : (2 * Real.pi : ℂ) * Complex.I = 0 := by
    linear_combination hdiff_γ - hdiff_σ - hlog_eq_R + hlog_eq_L
  have him2pi := congrArg Complex.im h2pi
  simp at him2pi

private lemma convex_strip_re (hmin hmax : ℝ) {P : Set ℝ} (hP : Convex ℝ P) :
    Convex ℝ {z : ℂ | (hmin ≤ z.im ∧ z.im ≤ hmax) ∧ z.re ∈ P} :=
  fun _ hx _ hy _ _ ha hb hab ↦
    ⟨convex_strip hmin hmax hx.1 hy.1 ha hb hab,
     by simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using hP hx.2 hy.2 ha hb hab⟩

/-- If a compact connected subset $B \subseteq \mathbb{C}$ is disjoint from its unit translate
$B + 1$, then $B$ is disjoint from $B + n$ for every integer $n \ge 1$. -/
theorem disjoint_add_nat_of_disjoint_add_one {B : Set ℂ} (hBc : IsCompact B)
    (hBconn : IsConnected B) (hdisj : Disjoint B ((· + (1 : ℂ)) '' B)) {n : ℕ}
    (hn : 1 ≤ n) : Disjoint B ((· + (n : ℂ)) '' B) := by
  have hne : B.Nonempty := hBconn.nonempty
  obtain ⟨p₁, hp₁, hp₁_max⟩ := hBc.exists_isMaxOn hne Complex.continuous_im.continuousOn
  obtain ⟨p₂, hp₂, hp₂_min⟩ := hBc.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨w_max, hw_max, hw_max_re⟩ := hBc.exists_isMaxOn hne Complex.continuous_re.continuousOn
  obtain ⟨w_min, hw_min, hw_min_re⟩ := hBc.exists_isMinOn hne Complex.continuous_re.continuousOn
  rcases eq_or_lt_of_le (hp₂_min hp₁) with him_eq | hlt
  · have him_const : ∀ z ∈ B, z.im = p₂.im := fun z hz ↦
      le_antisymm ((hp₁_max hz).trans him_eq.symm.le) (hp₂_min hz)
    have hconn_re : IsConnected (Complex.re '' B) :=
      hBconn.image _ Complex.continuous_re.continuousOn
    have hnot_le : w_max.re < w_min.re + 1 := by
      by_contra! hle
      obtain ⟨z, hzB, hzr⟩ := hconn_re.Icc_subset (Set.mem_image_of_mem _ hw_min)
        (Set.mem_image_of_mem _ hw_max) ⟨by linarith, hle⟩
      have hzw : z = w_min + 1 :=
        Complex.ext (by simpa using hzr) (by simp [him_const z hzB, him_const w_min hw_min])
      exact Set.disjoint_left.mp hdisj hzB ⟨w_min, hw_min, hzw.symm⟩
    rw [Set.disjoint_left]
    rintro _ hzB ⟨w, hwB, rfl⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (w + (n : ℂ)).re ≤ w_max.re := hw_max_re hzB
    have h2 : w_min.re ≤ w.re := hw_min_re hwB
    simp only [Complex.add_re, Complex.natCast_re] at h1
    linarith
  · let S : Set ℂ := {z : ℂ | p₂.im ≤ z.im ∧ z.im ≤ p₁.im}
    let z_L : ℂ := ((w_min.re - 1 : ℝ) : ℂ) + (p₂.im : ℂ) * Complex.I
    let z_R : ℂ := ((w_max.re + 1 : ℝ) : ℂ) + (p₂.im : ℂ) * Complex.I
    let U_L : Set ℂ := connectedComponentIn (S \ B) z_L
    let U_R : Set ℂ := connectedComponentIn (S \ B) z_R
    have hzR_not_UL : z_R ∉ U_L :=
      notMem_connectedComponentIn_strip_sdiff hBc hBconn hp₁ hp₂ hp₁_max hlt hw_min_re hw_max_re
    have hzR_UR : z_R ∈ U_R := mem_connectedComponentIn
      ⟨⟨by simp [z_R], by simp [z_R, hlt.le]⟩, fun hzB ↦ by
        have := hw_max_re hzB; simp [z_R] at this; linarith⟩
    have hUL_disj_UR : Disjoint U_L U_R := Set.disjoint_left.mpr fun y hyL hyR ↦ by
      have heq : U_L = U_R := (connectedComponentIn_eq hyL).trans (connectedComponentIn_eq hyR).symm
      exact hzR_not_UL (by rw [heq]; exact hzR_UR)
    let L₀ : Set ℂ := {z : ℂ | (p₂.im ≤ z.im ∧ z.im ≤ p₁.im) ∧ z.re ∈ Set.Iio w_min.re}
    let R₀ : Set ℂ := {z : ℂ | (p₂.im ≤ z.im ∧ z.im ≤ p₁.im) ∧ z.re ∈ Set.Ioi w_max.re}
    have hL₀_sub_UL : L₀ ⊆ U_L :=
      (convex_strip_re p₂.im p₁.im (convex_Iio _)).isPreconnected.subset_connectedComponentIn
        ⟨⟨by simp [z_L], by simp [z_L, hlt.le]⟩, by simp [z_L]⟩ fun z hz ↦ by
        dsimp [L₀] at hz
        exact ⟨hz.1, fun hzB ↦ by
          linarith [Set.mem_Iio.mp hz.2, show w_min.re ≤ z.re from hw_min_re hzB]⟩
    have hR₀_sub_UR : R₀ ⊆ U_R :=
      (convex_strip_re p₂.im p₁.im (convex_Ioi _)).isPreconnected.subset_connectedComponentIn
        ⟨⟨by simp [z_R], by simp [z_R, hlt.le]⟩, by simp [z_R]⟩ fun z hz ↦ by
        dsimp [R₀] at hz
        exact ⟨hz.1, fun hzB ↦ by
          linarith [Set.mem_Ioi.mp hz.2, show z.re ≤ w_max.re from hw_max_re hzB]⟩
    have hwmin_UL : w_min - 1 ∈ U_L :=
      hL₀_sub_UL ⟨⟨by simp only [Complex.sub_im, Complex.one_im, sub_zero]; exact hp₂_min hw_min,
        by simp only [Complex.sub_im, Complex.one_im, sub_zero]; exact hp₁_max hw_min⟩, by simp⟩
    have hB_sub1_sub_UL : (· - (1 : ℂ)) '' B ⊆ U_L := by
      have hsub := (hBconn.isPreconnected.image _
        (continuous_id.sub continuous_const).continuousOn).subset_connectedComponentIn
        (Set.mem_image_of_mem _ hw_min) (F := S \ B) <| by
        rintro _ ⟨w, hwB, rfl⟩
        exact ⟨⟨by simpa using hp₂_min hwB, by simpa using hp₁_max hwB⟩,
          fun hB ↦ Set.disjoint_left.mp hdisj hwB ⟨w - 1, hB, by ring⟩⟩
      simpa [U_L, connectedComponentIn_eq hwmin_UL] using hsub
    have hzR1_UR : z_R + 1 ∈ U_R :=
      hR₀_sub_UR ⟨⟨by simp [z_R], by simp [z_R, hlt.le]⟩, by simp [z_R]; linarith⟩
    have hUR_shift : (· + (1 : ℂ)) '' U_R ⊆ U_R := by
      have hsub := (isPreconnected_connectedComponentIn.image _
        (continuous_id.add continuous_const).continuousOn).subset_connectedComponentIn
        (Set.mem_image_of_mem _ hzR_UR) (F := S \ B) <| by
        rintro _ ⟨w, hwUR, rfl⟩
        have hwS := connectedComponentIn_subset _ _ hwUR
        exact ⟨⟨by simpa using hwS.1.1, by simpa using hwS.1.2⟩,
          fun hw1B ↦ Set.disjoint_left.mp hUL_disj_UR (hB_sub1_sub_UL ⟨w + 1, hw1B, by ring⟩) hwUR⟩
      simpa [U_R, connectedComponentIn_eq hzR1_UR] using hsub
    have hwmax1_UR : w_max + 1 ∈ U_R :=
      hR₀_sub_UR ⟨⟨by simp only [Complex.add_im, Complex.one_im, add_zero]; exact hp₂_min hw_max,
        by simp only [Complex.add_im, Complex.one_im, add_zero]; exact hp₁_max hw_max⟩, by simp⟩
    have hB_shift1 : (· + (1 : ℂ)) '' B ⊆ U_R := by
      have hsub := (hBconn.isPreconnected.image _
        (continuous_id.add continuous_const).continuousOn).subset_connectedComponentIn
        (Set.mem_image_of_mem _ hw_max) (F := S \ B) <| by
        rintro _ ⟨w, hwB, rfl⟩
        exact ⟨⟨by simpa using hp₂_min hwB, by simpa using hp₁_max hwB⟩,
          fun hw1B ↦ Set.disjoint_left.mp hdisj hw1B ⟨w, hwB, rfl⟩⟩
      simpa [U_R, connectedComponentIn_eq hwmax1_UR] using hsub
    have hB_shiftn : ∀ m : ℕ, 1 ≤ m → (· + (m : ℂ)) '' B ⊆ U_R := fun m hm ↦ by
      induction m with
      | zero => omega
      | succ k ih =>
          rcases eq_or_lt_of_le hm with hk | hk
          · have hk0 : k = 0 := by omega
            subst hk0; simpa using hB_shift1
          · have hdecomp : (· + ((k + 1 : ℕ) : ℂ)) '' B =
                (· + (1 : ℂ)) '' ((· + (k : ℂ)) '' B) := by
              ext z; simp only [Set.mem_image, exists_exists_and_eq_and, Nat.cast_add, Nat.cast_one]
              constructor <;> rintro ⟨w, hw, rfl⟩ <;> exact ⟨w, hw, by ring⟩
            rw [hdecomp]; exact (Set.image_mono (ih (by omega))).trans hUR_shift
    rw [Set.disjoint_left]
    intro z hzB hz_shift
    exact (connectedComponentIn_subset _ _ (hB_shiftn n hn hz_shift)).2 hzB

/-- Connectedness equivalence for the attractor family: for $M \ge 1$ and $\lambda \in
\mathbb{D}$, $A_{\lambda, M}$ is connected if and only if $\lambda \in \mathcal{M}_M$. -/
theorem isConnected_attractorSet_iff_mem_rootSet {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    IsConnected (attractorSet M lam) ↔ lam ∈ rootSet M := by
  have hlam1 : ‖lam‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlam
  let A : Set ℂ := attractorSet M lam
  have hA_comp : IsCompact A := isCompact_attractorSet hlam1
  have hA_ne : A.Nonempty := attractorSet_nonempty M lam
  have hA_union : (⋃ s : Fin (M + 1), ifsMap lam s '' A) = A := attractorSet_eq_iUnion hlam1
  constructor
  · intro hA_conn
    by_contra hnot
    let B : Set ℂ := (lam * ·) '' A
    have hB_comp : IsCompact B := hA_comp.image (continuous_const.mul continuous_id)
    have hB_conn : IsConnected B :=
      hA_conn.image _ (continuous_const.mul continuous_id).continuousOn
    have hdisj1 : Disjoint B ((· + (1 : ℂ)) '' B) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hxA, rfl⟩ ⟨_, ⟨y, hyA, rfl⟩, hxy⟩
      obtain ⟨q, hq, hqval⟩ := (mem_differenceSet_iff_evalSeries hlam1).mp
        (mem_differenceSet_iff.mpr ⟨y, hyA, x, hxA, rfl⟩)
      obtain ⟨Cq, hCq⟩ := exists_bound_of_from_mem_coeffE (N := 0) fun j _ ↦ hq j
      let p : ℕ → ℤ := fun j ↦ match j with | 0 => 1 | k + 1 => q k
      have hp0 : p 0 = 1 := rfl
      have hp : ∀ j, 1 ≤ j → p j ∈ coeffE M := fun j hj ↦ by
        cases j with | zero => omega | succ k => exact hq k
      have hpeval : evalSeries p lam = 0 := by
        obtain ⟨Cp, hCp⟩ := exists_bound_of_one_le_mem_coeffE hp
        rw [evalSeries_eq_add_tsum hCp hlam1]
        have htsum : ∑' j : ℕ, (p (j + 1) : ℂ) * lam ^ (j + 1) = lam * evalSeries q lam := by
          rw [evalSeries_def, ← (summable_evalSeries hCq hlam1).tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          simp only [p]; rw [pow_succ']; ring
        rw [htsum, hqval, hp0]
        linear_combination hxy
      exact hnot (mem_rootSet_iff.mpr ⟨hlam, p, hp0, hp, hpeval⟩)
    have hdisj_lt : ∀ s t : Fin (M + 1), (s : ℕ) < (t : ℕ) →
        Disjoint (ifsMap lam s '' A) (ifsMap lam t '' A) := by
      intro s t hlt
      let n : ℕ := (t : ℕ) - (s : ℕ)
      have hdisj_n := disjoint_add_nat_of_disjoint_add_one hB_comp hB_conn hdisj1 (by omega : 1 ≤ n)
      rw [Set.disjoint_left]
      rintro w ⟨x, hxA, hwx⟩ ⟨y, hyA, hwy⟩
      simp only [ifsMap_apply] at hwx hwy
      have hsub : lam * x = lam * y + (n : ℂ) := by
        have ht : ((t : ℕ) : ℂ) = ((s : ℕ) : ℂ) + (n : ℂ) := by norm_cast; omega
        linear_combination hwx - hwy + ht
      exact Set.disjoint_left.mp hdisj_n ⟨x, hxA, rfl⟩ ⟨lam * y, ⟨y, hyA, rfl⟩, hsub.symm⟩
    have hdisj_pieces : Pairwise fun s t : Fin (M + 1) ↦
        Disjoint (ifsMap lam s '' A) (ifsMap lam t '' A) := fun s t hst ↦
      (lt_or_gt_of_ne (Fin.val_ne_of_ne hst)).elim (hdisj_lt s t) fun h ↦ (hdisj_lt t s h).symm
    let s₀ : Fin (M + 1) := ⟨0, Nat.succ_pos M⟩
    let s₁ : Fin (M + 1) := ⟨1, by omega⟩
    have hs01 : s₀ ≠ s₁ := by simp [Fin.ext_iff, s₀, s₁]
    let U : Set ℂ := ifsMap lam s₀ '' A
    let V : Set ℂ := ⋃ s : {s : Fin (M + 1) // s ≠ s₀}, ifsMap lam s.1 '' A
    have hU_closed : IsClosed U :=
      (hA_comp.image ((isHyperbolicIFS_ifsMap M lam hlam1).continuous s₀)).isClosed
    have hV_closed : IsClosed V :=
      (isCompact_iUnion fun s : {s : Fin (M + 1) // s ≠ s₀} ↦
        hA_comp.image ((isHyperbolicIFS_ifsMap M lam hlam1).continuous s.1)).isClosed
    have hA_sub : A ⊆ U ∪ V := fun z hz ↦ by
      obtain ⟨s, hzs⟩ := Set.mem_iUnion.mp (hA_union.symm ▸ hz)
      by_cases hs : s = s₀
      · subst hs; exact Or.inl hzs
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hzs⟩)
    have hUV_disj : A ∩ (U ∩ V) = ∅ := by
      ext z
      simp only [U, V, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro _ hzU ⟨⟨s, hs⟩, hzV⟩
      exact Set.disjoint_left.mp (hdisj_pieces hs.symm) hzU hzV
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hA_conn.isPreconnected)
        U V hU_closed hV_closed hA_sub hUV_disj with hAU | hAV
    · obtain ⟨w, hwA⟩ := hA_ne
      have hw1 : ifsMap lam s₁ w ∈ A :=
        hA_union ▸ Set.mem_iUnion.mpr ⟨s₁, Set.mem_image_of_mem _ hwA⟩
      exact Set.disjoint_left.mp (hdisj_pieces hs01) (hAU hw1) (Set.mem_image_of_mem _ hwA)
    · obtain ⟨w, hwA⟩ := hA_ne
      have hw0 : ifsMap lam s₀ w ∈ A :=
        hA_union ▸ Set.mem_iUnion.mpr ⟨s₀, Set.mem_image_of_mem _ hwA⟩
      obtain ⟨⟨s, hs⟩, hw0V⟩ := Set.mem_iUnion.mp (hAV hw0)
      exact Set.disjoint_left.mp (hdisj_pieces hs.symm) (Set.mem_image_of_mem _ hwA) hw0V
  · intro hroot
    rw [mem_rootSet_iff] at hroot
    rcases hroot with ⟨_, p, hp0, hp, hpeval⟩
    obtain ⟨C, hpC⟩ := exists_bound_of_one_le_mem_coeffE hp
    let q : ℕ → ℤ := fun j ↦ -p (j + 1)
    have hq : ∀ j, q j ∈ coeffE M := fun j ↦ neg_mem_coeffE (hp (j + 1) (by omega))
    obtain ⟨Cq, hCq⟩ := exists_bound_of_from_mem_coeffE (N := 0) fun j _ ↦ hq j
    have hlam_eq1 : lam * evalSeries q lam = 1 := by
      have hsum := evalSeries_eq_add_tsum hpC hlam1
      have hqsum : ∑' j : ℕ, (p (j + 1) : ℂ) * lam ^ (j + 1) = -lam * evalSeries q lam := by
        rw [evalSeries_def, ← (summable_evalSeries hCq hlam1).tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        simp only [q, Int.cast_neg, pow_succ']; ring
      rw [hpeval, hp0, Int.cast_one, hqsum] at hsum
      linear_combination hsum
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ :=
      mem_differenceSet_iff.mp ((mem_differenceSet_iff_evalSeries hlam1).mpr ⟨q, hq, rfl⟩)
    have hstep_meet : ∀ s : ℕ, (hs1 : s + 1 < M + 1) →
        (ifsMap lam ⟨s, Nat.lt_of_succ_lt hs1⟩ '' A ∩
          ifsMap lam ⟨s + 1, hs1⟩ '' A).Nonempty := fun s hs1 ↦
      ⟨ifsMap lam ⟨s, Nat.lt_of_succ_lt hs1⟩ x₀, Set.mem_image_of_mem _ hx₀, y₀, hy₀, by
        simp only [ifsMap_apply]
        have hlam_xy : lam * (x₀ - y₀) = 1 := by rw [hxy₀]; exact hlam_eq1
        calc lam * y₀ + ((s + 1 : ℕ) : ℂ) = lam * y₀ + 1 + (s : ℂ) := by push_cast; ring
          _ = lam * y₀ + lam * (x₀ - y₀) + (s : ℂ) := by rw [hlam_xy]
          _ = lam * x₀ + (s : ℂ) := by ring⟩
    refine ⟨hA_ne, ?_⟩
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed hA_comp.isClosed]
    intro U V hUc hVc hA_sub hUV_disj
    by_contra! hnot_sub
    rcases hnot_sub with ⟨hnotU, hnotV⟩
    obtain ⟨u₀, hu₀A, hu₀nV⟩ := Set.not_subset.mp hnotV
    obtain ⟨v₀, hv₀A, hv₀nU⟩ := Set.not_subset.mp hnotU
    let U' : Set ℂ := A ∩ U
    let V' : Set ℂ := A ∩ V
    have hU'_ne : U'.Nonempty := ⟨u₀, hu₀A, (hA_sub hu₀A).resolve_right hu₀nV⟩
    have hV'_ne : V'.Nonempty := ⟨v₀, hv₀A, (hA_sub hv₀A).resolve_left hv₀nU⟩
    have hU'V'_disj : Disjoint U' V' :=
      hUV_disj.mono Set.inter_subset_right Set.inter_subset_right
    obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ U', ∀ v ∈ V', δ ≤ dist u v := by
      obtain ⟨r, hr0, hr_sub⟩ := hU'V'_disj.exists_thickenings (hA_comp.inter_right hUc)
        (hA_comp.inter_right hVc).isClosed
      refine ⟨r, hr0, fun u hu v hv ↦ ?_⟩
      by_contra! hlt
      exact Set.disjoint_left.mp hr_sub
        (Metric.mem_thickening_iff.mpr ⟨u, hu, by rwa [dist_comm]⟩)
        (Metric.self_subset_thickening hr0 V' hv)
    obtain ⟨D, hD_pos, hD_diam⟩ : ∃ D : ℝ, 0 < D ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := by
      obtain ⟨R, hR⟩ := hA_comp.isBounded.subset_closedBall (0 : ℂ)
      refine ⟨max (2 * R) 1, by positivity, fun x hx y hy ↦ (dist_triangle x 0 y).trans ?_⟩
      have hx' := mem_closedBall_zero_iff.mp (hR hx)
      have hy' := mem_closedBall_zero_iff.mp (hR hy)
      simp only [dist_zero_right, dist_zero_left]; linarith [le_max_left (2 * R) 1]
    have htend : Filter.Tendsto (fun k : ℕ ↦ ‖lam‖ ^ k * D) Filter.atTop (𝓝 0) := by
      simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam) hlam1).mul_const D
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    let PureAt : ℕ → Prop := fun m ↦ ∀ F : ℂ → ℂ,
      (∀ x y, dist (F x) (F y) ≤ ‖lam‖ ^ m * dist x y) → F '' A ⊆ A → F '' A ⊆ U' ∨ F '' A ⊆ V'
    have hPure_base : PureAt k := fun F hFlip hFA ↦ by
      by_cases hV : (F '' A ∩ V').Nonempty
      · refine Or.inr ?_; rintro _ ⟨x, hxA, rfl⟩
        have hFx := hFA (Set.mem_image_of_mem _ hxA)
        rcases hA_sub hFx with hxU | hxV
        · obtain ⟨_, ⟨y, hyA, rfl⟩, hyV⟩ := hV
          have := hδ_le _ ⟨hFx, hxU⟩ _ hyV; have := hFlip x y
          have := mul_le_mul_of_nonneg_left (hD_diam x hxA y hyA) (pow_nonneg (norm_nonneg lam) k)
          linarith
        · exact ⟨hFx, hxV⟩
      · refine Or.inl ?_; rintro _ ⟨x, hxA, rfl⟩
        have hFx := hFA (Set.mem_image_of_mem _ hxA)
        exact ⟨hFx, (hA_sub hFx).resolve_right fun hxV ↦
          hV ⟨F x, Set.mem_image_of_mem _ hxA, hFx, hxV⟩⟩
    have hPure_step : ∀ m : ℕ, PureAt (m + 1) → PureAt m := fun m ihm F hFlip hFA ↦ by
      have hbranch : ∀ s : Fin (M + 1),
          F '' (ifsMap lam s '' A) ⊆ U' ∨ F '' (ifsMap lam s '' A) ⊆ V' := fun s ↦ by
        rw [← Set.image_comp]
        refine ihm (F ∘ ifsMap lam s) (fun x y ↦ ?_) ?_
        · refine (hFlip _ _).trans_eq ?_
          simp only [ifsMap_apply, Complex.dist_eq]
          rw [show lam * x + ((s : ℕ) : ℂ) - (lam * y + ((s : ℕ) : ℂ)) =
              lam * (x - y) by ring, norm_mul, pow_succ]; ring
        · rintro _ ⟨x, hxA, rfl⟩
          exact hFA ⟨ifsMap lam s x,
            hA_union ▸ Set.mem_iUnion.mpr ⟨s, Set.mem_image_of_mem _ hxA⟩, rfl⟩
      have hchain : ∀ P Q : Set ℂ, Disjoint P Q → (∀ s : Fin (M + 1),
            F '' (ifsMap lam s '' A) ⊆ P ∨ F '' (ifsMap lam s '' A) ⊆ Q) →
          F '' (ifsMap lam ⟨0, Nat.succ_pos M⟩ '' A) ⊆ P →
          ∀ s : ℕ, (hs : s < M + 1) → F '' (ifsMap lam ⟨s, hs⟩ '' A) ⊆ P := by
        intro P Q hPQ hbr h0 s hs
        induction s with
        | zero => exact h0
        | succ j ihj =>
            obtain ⟨w, hw1, hw2⟩ := hstep_meet j hs
            exact (hbr ⟨j + 1, hs⟩).resolve_right fun hQ ↦ Set.disjoint_left.mp hPQ
              (ihj (by omega) (Set.mem_image_of_mem _ hw1)) (hQ (Set.mem_image_of_mem _ hw2))
      have hcover : ∀ P : Set ℂ, (∀ s : Fin (M + 1), F '' (ifsMap lam s '' A) ⊆ P) →
          F '' A ⊆ P := by
        intro P hP
        rintro _ ⟨z, hzA, rfl⟩
        obtain ⟨s, hzs⟩ := Set.mem_iUnion.mp (hA_union.symm ▸ hzA)
        exact hP s ⟨z, hzs, rfl⟩
      rcases hbranch ⟨0, Nat.succ_pos M⟩ with h0U | h0V
      · exact Or.inl (hcover U' fun s ↦ hchain U' V' hU'V'_disj hbranch h0U s.1 s.2)
      · exact Or.inr (hcover V' fun s ↦
          hchain V' U' hU'V'_disj.symm (fun t ↦ (hbranch t).symm) h0V s.1 s.2)
    have hPure_down : ∀ d : ℕ, d ≤ k → PureAt (k - d) := fun d hd ↦ by
      induction d with
      | zero => simpa using hPure_base
      | succ d ihd =>
          have h1 := ihd (by omega)
          rw [show k - d = (k - (d + 1)) + 1 by omega] at h1
          exact hPure_step _ h1
    rcases (by simpa using hPure_down k le_rfl : PureAt 0)
        id (fun _ _ ↦ by simp) (fun _ hz ↦ by simpa using hz) with hU | hV
    · obtain ⟨v, hv⟩ := hV'_ne; exact Set.disjoint_left.mp hU'V'_disj (hU ⟨v, hv.1, rfl⟩) hv
    · obtain ⟨u, hu⟩ := hU'_ne; exact Set.disjoint_left.mp hU'V'_disj hu (hV ⟨u, hu.1, rfl⟩)

end ConnectednessEquivalence

end Papers.arxiv_2610_36279

end
