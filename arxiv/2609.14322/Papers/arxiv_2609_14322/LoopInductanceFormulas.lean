module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan K. Zhogolev, Mikhail Y. Petrov,
   Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov, "Efficient calculation of
   inductive coupling for arrays of wire ring resonators", arXiv:2609.14322 (v1),
   https://arxiv.org/abs/2609.14322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2609_14322.Defs

import PaperLib.Analysis.RetardedLayerPotential.OutgoingWaves
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral

/-!
# Loop Inductance Integral Reductions, Helmholtz Equation, and Boundary Behavior

Double-angle integral reductions for parallel and orthogonal circular current loops, exterior
$C^\infty$ regularity and the homogeneous Helmholtz equation $(\Delta + k^2) L_{12} = 0$,
far-field decay at infinity, zero-separation vanishing for orthogonal loops, non-integrability
of the coincident zero-thickness parallel self-inductance singularity, and refutation of the
claimed universal `kR > 1` Atkinson–Wilcox convergence range for parallel loops at `k = 4`
(`arXiv:2609.14322v1`).

## Main declarations

* `Papers.arxiv_2609_14322.norm_sq_parallelLoop_sub_eq`, `inner_deriv_parallelLoop`,
  `mutualInductanceLoops_parallelLoop_eq`: double-angle reduction (`eq:inductance_rings_P`,
  `eq:inductance_ABC_P`).
* `Papers.arxiv_2609_14322.norm_sq_orthoLoop_sub_eq`, `inner_deriv_orthoLoop`,
  `mutualInductanceLoops_orthoLoop_eq`: double-angle reduction (`eq:inductance_rings_O`,
  `eq:inductance_ABC_O`).
* `Papers.arxiv_2609_14322.contDiffOn_mutualInductanceLoops`, `helmholtz_mutualInductanceLoops`,
  `contDiffOn_mutualInductanceParallel`, `helmholtz_mutualInductanceParallel`,
  `contDiffOn_mutualInductanceOrtho`, `helmholtz_mutualInductanceOrtho`: exterior $C^\infty$
  regularity and `eq:Helm_L`.
* `Papers.arxiv_2609_14322.tendsto_mutualInductanceLoops_cocompact`,
  `mutualInductanceOrtho_zero`, `not_integrable_parallel_zero_eq_radius`: boundary conditions.
* `Papers.arxiv_2609_14322.no_atkinsonWilcox_series_parallel_k4_to_one`: refutation of the
  `kR > 1` convergence claim at `main.tex:185-189` for `mutualInductanceParallel 1 4 1 1`.

## Source correspondence

* `main.tex` (`arXiv:2609.14322v1`):
  Sec. 2 (`main.tex:106-140`, `eq:inductance_rings_P`–`eq:inductance_ABC_O`) and Sec. 3
  (`main.tex:158-166`, `eq:Helm_L`, boundary behavior, and `main.tex:185-189` convergence claim).

## Formalization Notes

At $R = 0$ with $a_1 = a_2 > 0$, `main.tex:165` treats $L|_{R=0} = L^{(0)}_{12}$ as a finite
self-inductance constant despite the zero-thickness assumption (`main.tex:62`), whereas
`not_integrable_parallel_zero_eq_radius` establishes that the $1 / r_{12}$ integral diverges.
At `main.tex:185-189`, `no_atkinsonWilcox_series_parallel_k4_to_one` shows that the `(kR)⁻¹`
series for `mutualInductanceParallel 1 4 1 1` cannot converge on all `R > 1 / 4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14322

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval Real

/-! ### Double-angle reductions for parallel and orthogonal circular loops -/

private lemma euc3_eq_coords (R : Euclid3) : R = euc3 (R 0) (R 1) (R 2) := by
  ext i; fin_cases i <;> simp

private lemma deriv_parallelLoop1 (a₁ φ₁ : ℝ) :
    deriv (parallelLoop1 a₁) φ₁ = euc3 (-a₁ * Real.sin φ₁) (a₁ * Real.cos φ₁) 0 := by
  rw [show parallelLoop1 a₁ = fun t ↦ euc3 (a₁ * Real.cos t) (a₁ * Real.sin t) 0 from
    funext fun t ↦ parallelLoop1_def a₁ t]
  exact (hasDerivAt_euc3 (by simpa [mul_neg] using (Real.hasDerivAt_cos φ₁).const_mul a₁)
    (by simpa using (Real.hasDerivAt_sin φ₁).const_mul a₁) (hasDerivAt_const φ₁ 0)).deriv

private lemma deriv_parallelLoop2 (a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    deriv (parallelLoop2 a₂ R) φ₂ = euc3 (-a₂ * Real.sin φ₂) (a₂ * Real.cos φ₂) 0 := by
  rw [show parallelLoop2 a₂ R = fun t ↦ R + parallelLoop1 a₂ t from
    funext fun t ↦ parallelLoop2_def a₂ R t, deriv_const_add']
  exact deriv_parallelLoop1 a₂ φ₂

private lemma deriv_orthoLoop1 (a₁ φ₁ : ℝ) :
    deriv (orthoLoop1 a₁) φ₁ = euc3 (a₁ * Real.sin φ₁) (-a₁ * Real.cos φ₁) 0 := by
  rw [show orthoLoop1 a₁ = fun t ↦ euc3 (-a₁ * Real.cos t) (-a₁ * Real.sin t) 0 from
    funext fun t ↦ orthoLoop1_def a₁ t]
  exact (hasDerivAt_euc3
    (by simpa [mul_neg, neg_mul, neg_neg] using (Real.hasDerivAt_cos φ₁).const_mul (-a₁))
    (by simpa [neg_mul] using (Real.hasDerivAt_sin φ₁).const_mul (-a₁))
    (hasDerivAt_const φ₁ 0)).deriv

private lemma deriv_orthoLoop2 (a₂ : ℝ) (R : Euclid3) (φ₂ : ℝ) :
    deriv (orthoLoop2 a₂ R) φ₂ = euc3 0 (a₂ * Real.cos φ₂) (a₂ * Real.sin φ₂) := by
  rw [show orthoLoop2 a₂ R = fun t ↦ R + euc3 0 (a₂ * Real.sin t) (-a₂ * Real.cos t) from
    funext fun t ↦ orthoLoop2_def a₂ R t]
  exact (HasDerivAt.const_add R (hasDerivAt_euc3 (hasDerivAt_const φ₂ 0)
    (by simpa using (Real.hasDerivAt_sin φ₂).const_mul a₂)
    (by simpa [mul_neg, neg_mul, neg_neg] using
      (Real.hasDerivAt_cos φ₂).const_mul (-a₂)))).deriv

/-- Squared distance `‖parallelLoop2 a₂ R φ₂ - parallelLoop1 a₁ φ₁‖ ^ 2` in terms of the
coefficients `coeffAPar`, `coeffBPar`, and `coeffCPar` (`eq:inductance_ABC_P`). -/
theorem norm_sq_parallelLoop_sub_eq (a₁ a₂ : ℝ) (R : Euclid3) (φ₁ φ₂ : ℝ) :
    ‖parallelLoop2 a₂ R φ₂ - parallelLoop1 a₁ φ₁‖ ^ 2 =
      coeffAPar a₁ a₂ R φ₂ + coeffBPar a₁ a₂ R φ₂ * Real.cos φ₁ +
        coeffCPar a₁ a₂ R φ₂ * Real.sin φ₁ := by
  rw [coeffAPar_def, coeffBPar_def, coeffCPar_def, deltaB_def,
    Real.sq_sqrt (by positivity), parallelLoop2_def, parallelLoop1_def, parallelLoop1_def,
    euc3_eq_coords R, euc3_add, euc3_sub, norm_sq_euc3]
  simp only [euc3_apply_zero, euc3_apply_one, euc3_apply_two]
  linear_combination (a₁ ^ 2) * Real.cos_sq_add_sin_sq φ₁ +
    (a₂ ^ 2) * Real.cos_sq_add_sin_sq φ₂

/-- Tangential velocity pairing `⟪r₁'(φ₁), r₂'(φ₂)⟫ = a₁ a₂ cos (φ₂ - φ₁)` for parallel
circular loops (`eq:inductance_rings_P`). -/
theorem inner_deriv_parallelLoop (a₁ a₂ : ℝ) (R : Euclid3) (φ₁ φ₂ : ℝ) :
    ⟪deriv (parallelLoop1 a₁) φ₁, deriv (parallelLoop2 a₂ R) φ₂⟫_ℝ =
      a₁ * a₂ * Real.cos (φ₂ - φ₁) := by
  rw [deriv_parallelLoop1, deriv_parallelLoop2, inner_euc3, Real.cos_sub]
  ring

/-- Equivalence between the double contour integral `mutualInductanceLoops` and the explicit
double-angle formula `mutualInductanceParallel` (`eq:inductance_rings_P`). -/
theorem mutualInductanceLoops_parallelLoop_eq (μ₀ k a₁ a₂ : ℝ) (R : Euclid3) :
    mutualInductanceLoops μ₀ k (parallelLoop1 a₁) (parallelLoop2 a₂ R) =
      mutualInductanceParallel μ₀ k a₁ a₂ R := by
  rw [mutualInductanceLoops_def, mutualInductanceParallel_def]
  have hinner : ∀ φ₂ : ℝ,
      (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          helmholtzGreen k ‖parallelLoop2 a₂ R φ₂ - parallelLoop1 a₁ φ₁‖ *
            ((⟪deriv (parallelLoop1 a₁) φ₁, deriv (parallelLoop2 a₂ R) φ₂⟫_ℝ : ℝ) : ℂ)) =
        ((a₁ * a₂ : ℝ) : ℂ) * ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          ((Real.cos (φ₂ - φ₁) : ℝ) : ℂ) * helmholtzGreen k (Real.sqrt (coeffAPar a₁ a₂ R φ₂ +
            coeffBPar a₁ a₂ R φ₂ * Real.cos φ₁ + coeffCPar a₁ a₂ R φ₂ * Real.sin φ₁)) := by
    intro φ₂
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
    rw [inner_deriv_parallelLoop, ← Real.sqrt_sq (norm_nonneg _), norm_sq_parallelLoop_sub_eq]
    push_cast; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1; push_cast; ring

/-- Squared distance `‖orthoLoop2 a₂ R φ₂ - orthoLoop1 a₁ φ₁‖ ^ 2` in terms of the
coefficients `coeffAOrtho`, `coeffBOrtho`, and `coeffCOrtho` (`eq:inductance_ABC_O`). -/
theorem norm_sq_orthoLoop_sub_eq (a₁ a₂ : ℝ) (R : Euclid3) (φ₁ φ₂ : ℝ) :
    ‖orthoLoop2 a₂ R φ₂ - orthoLoop1 a₁ φ₁‖ ^ 2 =
      coeffAOrtho a₁ a₂ R φ₂ + coeffBOrtho a₁ R * Real.cos φ₁ +
        coeffCOrtho a₁ a₂ R φ₂ * Real.sin φ₁ := by
  rw [coeffAOrtho_def, coeffBOrtho_def, coeffCOrtho_def, deltaB_def,
    Real.sq_sqrt (by positivity), orthoLoop2_def, orthoLoop1_def,
    euc3_eq_coords R, euc3_add, euc3_sub, norm_sq_euc3]
  simp only [euc3_apply_zero, euc3_apply_one, euc3_apply_two]
  linear_combination (a₁ ^ 2) * Real.cos_sq_add_sin_sq φ₁ +
    (a₂ ^ 2) * Real.cos_sq_add_sin_sq φ₂

/-- Tangential velocity pairing `⟪r₁'(φ₁), (r₂^⊥)'(φ₂)⟫ = -a₁ a₂ cos φ₁ cos φ₂` for orthogonal
circular loops (`eq:inductance_rings_O`). -/
theorem inner_deriv_orthoLoop (a₁ a₂ : ℝ) (R : Euclid3) (φ₁ φ₂ : ℝ) :
    ⟪deriv (orthoLoop1 a₁) φ₁, deriv (orthoLoop2 a₂ R) φ₂⟫_ℝ =
      -a₁ * a₂ * Real.cos φ₁ * Real.cos φ₂ := by
  rw [deriv_orthoLoop1, deriv_orthoLoop2, inner_euc3]
  ring

/-- Equivalence between the double contour integral `mutualInductanceLoops` for `parallelLoop1`
and `orthoLoop2` and the explicit double-angle formula `mutualInductanceOrtho`
(`eq:inductance_rings_O`), obtained via the `π`-shift `orthoLoop1_eq_parallelLoop1_add_pi` and
`2π`-periodicity in `φ₁`. -/
theorem mutualInductanceLoops_orthoLoop_eq (μ₀ k a₁ a₂ : ℝ) (R : Euclid3) :
    mutualInductanceLoops μ₀ k (parallelLoop1 a₁) (orthoLoop2 a₂ R) =
      mutualInductanceOrtho μ₀ k a₁ a₂ R := by
  rw [mutualInductanceLoops_def, mutualInductanceOrtho_def]
  have hinner : ∀ φ₂ : ℝ,
      (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          helmholtzGreen k ‖orthoLoop2 a₂ R φ₂ - parallelLoop1 a₁ φ₁‖ *
            ((⟪deriv (parallelLoop1 a₁) φ₁, deriv (orthoLoop2 a₂ R) φ₂⟫_ℝ : ℝ) : ℂ)) =
        ((-a₁ * a₂ : ℝ) : ℂ) * ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          ((Real.cos φ₁ * Real.cos φ₂ : ℝ) : ℂ) * helmholtzGreen k
            (Real.sqrt (coeffAOrtho a₁ a₂ R φ₂ + coeffBOrtho a₁ R * Real.cos φ₁ +
              coeffCOrtho a₁ a₂ R φ₂ * Real.sin φ₁)) := by
    intro φ₂
    let g : ℝ → ℂ := fun φ₁ ↦ helmholtzGreen k ‖orthoLoop2 a₂ R φ₂ - parallelLoop1 a₁ φ₁‖ *
      ((⟪deriv (parallelLoop1 a₁) φ₁, deriv (orthoLoop2 a₂ R) φ₂⟫_ℝ : ℝ) : ℂ)
    have hper_g : Function.Periodic g (2 * Real.pi) := fun x ↦ by
      have h1 : parallelLoop1 a₁ (x + 2 * Real.pi) = parallelLoop1 a₁ x := by
        simp [parallelLoop1_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have h2 : deriv (parallelLoop1 a₁) (x + 2 * Real.pi) = deriv (parallelLoop1 a₁) x := by
        simp [deriv_parallelLoop1, Real.cos_add_two_pi, Real.sin_add_two_pi]
      simp only [g, h1, h2]
    have hshift : ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), g φ₁ =
        ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), g (φ₁ + Real.pi) := by
      calc ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), g φ₁
          = ∫ φ₁ in Real.pi..(Real.pi + 2 * Real.pi), g φ₁ := by
            simpa using (hper_g.intervalIntegral_add_eq 0 Real.pi)
        _ = ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), g (φ₁ + Real.pi) := by simp [add_comm]
    change (∫ φ₁ in (0 : ℝ)..(2 * Real.pi), g φ₁) = _
    rw [hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
    have hd_shift : deriv (parallelLoop1 a₁) (φ₁ + Real.pi) = deriv (orthoLoop1 a₁) φ₁ := by
      rw [deriv_parallelLoop1, deriv_orthoLoop1, Real.cos_add_pi, Real.sin_add_pi]
      simp [mul_neg, neg_mul]
    dsimp only [g]
    rw [← orthoLoop1_eq_parallelLoop1_add_pi, hd_shift, inner_deriv_orthoLoop,
      ← Real.sqrt_sq (norm_nonneg _), norm_sq_orthoLoop_sub_eq]
    push_cast; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1; push_cast; ring

/-! ### Exterior regularity and homogeneous Helmholtz PDE (`eq:Helm_L`) -/

private lemma helmholtzGreen_eq_outgoingHelmholtzKernel (k : ℝ) {x y : Euclid3} (hxy : x ≠ y) :
    helmholtzGreen k ‖x - y‖ =
      ((4 * Real.pi : ℝ) : ℂ) * TauCeti.outgoingHelmholtzKernel 1 x y (-k) := by
  have hnorm : (‖x - y‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  have hpi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [helmholtzGreen_def, TauCeti.outgoingHelmholtzKernel_def]
  push_cast
  have hexp : Complex.exp (-Complex.I * (-(k : ℂ) / 1) * (‖x - y‖ : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (‖x - y‖ : ℂ)) := by
    congr 1; ring
  rw [hexp]
  field_simp [hnorm, hpi]

private abbrev LoopInterval : Type := Set.Icc (0 : ℝ) (2 * Real.pi)
private abbrev LoopSquare : Type := LoopInterval × LoopInterval

private def loopIntervalMeasure : Measure LoopInterval :=
  (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).comap (↑)

private def loopSquareMeasure : Measure LoopSquare :=
  loopIntervalMeasure.prod loopIntervalMeasure

private lemma loopIntervalMeasure_map :
    Measure.map ((↑) : LoopInterval → ℝ) loopIntervalMeasure =
      volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have hemb := MeasurableEmbedding.subtype_coe
    (measurableSet_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
  rw [loopIntervalMeasure, hemb.map_comap, Subtype.range_coe,
    Measure.restrict_restrict measurableSet_Icc, inter_self]

private instance instIsFiniteMeasureLoopInterval : IsFiniteMeasure loopIntervalMeasure := by
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := ((↑) : LoopInterval → ℝ)),
    ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, loopIntervalMeasure_map,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private instance instIsFiniteMeasureLoopSquare : IsFiniteMeasure loopSquareMeasure :=
  Measure.prod.instIsFiniteMeasure _ _

private lemma norm_le_norm_add_sub_add (R γ₁ γ₂' : Euclid3) :
    ‖R‖ ≤ ‖R + γ₂' - γ₁‖ + ‖γ₁‖ + ‖γ₂'‖ := by
  have h1 : ‖R‖ ≤ ‖R + γ₂'‖ + ‖γ₂'‖ := by simpa using norm_sub_le (R + γ₂') γ₂'
  have h2 : ‖R + γ₂'‖ ≤ ‖R + γ₂' - γ₁‖ + ‖γ₁‖ := by simpa using norm_add_le (R + γ₂' - γ₁) γ₁
  linarith

private lemma norm_add_sub_ge_of_bounds {R γ₁ γ₂' : Euclid3} {R₁ R₂ : ℝ}
    (h₁ : ‖γ₁‖ ≤ R₁) (h₂ : ‖γ₂'‖ ≤ R₂) (hR : R₁ + R₂ < ‖R‖) : R + γ₂' ≠ γ₁ := by
  intro hEq
  have h0 : ‖R + γ₂' - γ₁‖ = 0 := by simp [hEq]
  linarith [norm_le_norm_add_sub_add R γ₁ γ₂']

private lemma outgoingKernel_add_sub_contDiffOn (k : ℝ) :
    ContDiffOn ℝ ∞
      (fun q : Euclid3 × (Euclid3 × Euclid3) ↦
        ((4 * Real.pi : ℝ) : ℂ) * TauCeti.outgoingHelmholtzKernel 1 (q.1 + q.2.2) q.2.1 (-k))
      {q : Euclid3 × (Euclid3 × Euclid3) | q.1 + q.2.2 ≠ q.2.1} := by
  let g : Euclid3 × (Euclid3 × Euclid3) → Euclid3 × Euclid3 := fun q ↦ (q.1 + q.2.2, q.2.1)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_fst.add (contDiff_snd.comp contDiff_snd)).prodMk (contDiff_fst.comp contDiff_snd)
  exact ((contDiffOn_const (c := ((4 * Real.pi : ℝ) : ℂ))).mul
    (TauCeti.contDiffOn_outgoingHelmholtzKernel_offDiag 1 (-k))).comp hg.contDiffOn fun _ h ↦ h

private lemma integral_loopInterval_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) :
    (∫ p : LoopInterval, f p.1 ∂loopIntervalMeasure) = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  have hemb := MeasurableEmbedding.subtype_coe
    (measurableSet_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
  have h := hemb.integral_map (μ := loopIntervalMeasure) f
  rw [loopIntervalMeasure_map] at h
  rw [intervalIntegral.integral_of_le (by positivity),
    MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  exact h.symm

private lemma loopSquare_weight_cont {γ₁ γ₂' : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂') :
    Integrable (fun p : LoopSquare ↦ ⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ) loopSquareMeasure :=
  (((hγ₁.continuous_deriv le_rfl).comp (continuous_subtype_val.comp continuous_fst)).inner
    ((hγ₂.continuous_deriv le_rfl).comp
      (continuous_subtype_val.comp continuous_snd))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma loopSquare_iota_cont {γ₁ γ₂' : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂') :
    Continuous (fun p : LoopSquare ↦ (γ₁ p.1.1, γ₂' p.2.1)) :=
  (hγ₁.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    (hγ₂.continuous.comp (continuous_subtype_val.comp continuous_snd))

private lemma mutualInductanceLoops_eq_loopSquare_integral {μ₀ k : ℝ} {γ₁ γ₂' : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂') {R₁ R₂ : ℝ}
    (hb₁ : ∀ φ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖γ₁ φ₁‖ ≤ R₁)
    (hb₂ : ∀ φ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖γ₂' φ₂‖ ≤ R₂)
    {R : Euclid3} (hR : R₁ + R₂ < ‖R‖) :
    mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ R + γ₂' φ₂) =
      ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ p : LoopSquare, ⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ •
          (((4 * Real.pi : ℝ) : ℂ) *
            TauCeti.outgoingHelmholtzKernel 1 (R + γ₂' p.2.1) (γ₁ p.1.1) (-k))
          ∂loopSquareMeasure := by
  let G : ℝ → ℝ → ℂ := fun φ₁ φ₂ ↦
    (((4 * Real.pi : ℝ) : ℂ) *
      TauCeti.outgoingHelmholtzKernel 1 (R + γ₂' φ₂) (γ₁ φ₁) (-k)) *
      ((⟪deriv γ₁ φ₁, deriv γ₂' φ₂⟫_ℝ : ℝ) : ℂ)
  have hker := (outgoingKernel_add_sub_contDiffOn k).continuousOn.comp_continuous
    (continuous_const.prodMk (loopSquare_iota_cont hγ₁ hγ₂))
    fun q ↦ norm_add_sub_ge_of_bounds (hb₁ q.1.1 q.1.2) (hb₂ q.2.1 q.2.2) hR
  have hder : Continuous (fun p : LoopSquare ↦ ((⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (((hγ₁.continuous_deriv le_rfl).comp (continuous_subtype_val.comp continuous_fst)).inner
        ((hγ₂.continuous_deriv le_rfl).comp (continuous_subtype_val.comp continuous_snd)))
  have hint_sq : Integrable (fun p : LoopSquare ↦ G p.1.1 p.2.1) loopSquareMeasure :=
    (hker.mul hder).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : (∫ p : LoopSquare, G p.1.1 p.2.1 ∂loopSquareMeasure) =
      ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂ := by
    rw [loopSquareMeasure, MeasureTheory.integral_prod_symm _ hint_sq]
    simp_rw [fun p₂ : LoopInterval ↦ integral_loopInterval_eq (fun φ₁ ↦ G φ₁ p₂.1)]
    exact integral_loopInterval_eq (fun φ₂ ↦ ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂)
  rw [mutualInductanceLoops_def]
  congr 1
  have hcongr : (∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
        helmholtzGreen k ‖R + γ₂' φ₂ - γ₁ φ₁‖ *
          ((⟪deriv γ₁ φ₁, deriv (fun φ₂ ↦ R + γ₂' φ₂) φ₂⟫_ℝ : ℝ) : ℂ)) =
      ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂ := by
    refine intervalIntegral.integral_congr fun φ₂ h₂ ↦
      intervalIntegral.integral_congr fun φ₁ h₁ ↦ ?_
    rw [Set.uIcc_of_le (by positivity)] at h₁ h₂
    rw [deriv_const_add', helmholtzGreen_eq_outgoingHelmholtzKernel k
      (norm_add_sub_ge_of_bounds (hb₁ φ₁ h₁) (hb₂ φ₂ h₂) hR)]
  rw [hcongr, ← hsq]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by
    dsimp only [G]; rw [Complex.real_smul, mul_comm])

/-- Exterior `C^∞` regularity of `R ↦ mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ R + γ₂' φ₂)`
on `{R : Euclid3 | R₁ + R₂ < ‖R‖}`. -/
theorem contDiffOn_mutualInductanceLoops (μ₀ k : ℝ) {γ₁ γ₂' : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂') {R₁ R₂ : ℝ}
    (hb₁ : ∀ φ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖γ₁ φ₁‖ ≤ R₁)
    (hb₂ : ∀ φ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖γ₂' φ₂‖ ≤ R₂) :
    ContDiffOn ℝ ∞ (fun R ↦ mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ R + γ₂' φ₂))
      {R : Euclid3 | R₁ + R₂ < ‖R‖} := by
  let W : Set (Euclid3 × (Euclid3 × Euclid3)) := {q | q.1 + q.2.2 ≠ q.2.1}
  have hW : IsOpen W := isOpen_ne_fun (continuous_fst.add (continuous_snd.comp continuous_snd))
    (continuous_fst.comp continuous_snd)
  have hUW : ∀ R ∈ {R : Euclid3 | R₁ + R₂ < ‖R‖}, ∀ p : LoopSquare,
      (R, (γ₁ p.1.1, γ₂' p.2.1)) ∈ W :=
    fun _ hR p ↦ norm_add_sub_ge_of_bounds (hb₁ p.1.1 p.1.2) (hb₂ p.2.1 p.2.2) hR
  exact (contDiffOn_const (c := ((μ₀ / (4 * Real.pi) : ℝ) : ℂ)) |>.mul
    (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := loopSquareMeasure) (n := (⊤ : ℕ∞))
      (loopSquare_weight_cont hγ₁ hγ₂) (loopSquare_iota_cont hγ₁ hγ₂)
      hW (outgoingKernel_add_sub_contDiffOn k) hUW)).congr
    fun R hR ↦ mutualInductanceLoops_eq_loopSquare_integral hγ₁ hγ₂ hb₁ hb₂ hR

/-- Pointwise homogeneous Helmholtz equation `(Δ + k²) L₁₂(R) = 0` on `{R | R₁ + R₂ < ‖R‖}`
(`eq:Helm_L`). -/
theorem helmholtz_mutualInductanceLoops (μ₀ k : ℝ) {γ₁ γ₂' : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂') {R₁ R₂ : ℝ}
    (hb₁ : ∀ φ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖γ₁ φ₁‖ ≤ R₁)
    (hb₂ : ∀ φ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖γ₂' φ₂‖ ≤ R₂)
    {R : Euclid3} (hR : R₁ + R₂ < ‖R‖) :
    Δ (fun R' ↦ mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ R' + γ₂' φ₂)) R +
      ((k : ℂ) ^ 2) * mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ R + γ₂' φ₂) = 0 := by
  let U : Set Euclid3 := {R' : Euclid3 | R₁ + R₂ < ‖R'‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let W : Set (Euclid3 × (Euclid3 × Euclid3)) := {q | q.1 + q.2.2 ≠ q.2.1}
  let F : Euclid3 × (Euclid3 × Euclid3) → ℂ := fun q ↦
    ((4 * Real.pi : ℝ) : ℂ) * TauCeti.outgoingHelmholtzKernel 1 (q.1 + q.2.2) q.2.1 (-k)
  have hW : IsOpen W := isOpen_ne_fun (continuous_fst.add (continuous_snd.comp continuous_snd))
    (continuous_fst.comp continuous_snd)
  have hF : ContDiffOn ℝ 2 F W :=
    (outgoingKernel_add_sub_contDiffOn k).of_le (WithTop.coe_le_coe.mpr le_top)
  have hUW : ∀ R' ∈ U, ∀ p : LoopSquare, (R', (γ₁ p.1.1, γ₂' p.2.1)) ∈ W :=
    fun _ hR' p ↦ norm_add_sub_ge_of_bounds (hb₁ p.1.1 p.1.2) (hb₂ p.2.1 p.2.2) hR'
  let I : Euclid3 → ℂ := fun R' ↦
    ∫ p : LoopSquare, ⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ •
      F (R', (γ₁ p.1.1, γ₂' p.2.1)) ∂loopSquareMeasure
  have hev : (fun R' ↦ mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ R' + γ₂' φ₂)) =ᶠ[𝓝 R]
      fun R' ↦ ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) * I R' := by
    filter_upwards [hU_open.mem_nhds hR] with R' hR'
    exact mutualInductanceLoops_eq_loopSquare_integral hγ₁ hγ₂ hb₁ hb₂ hR'
  have hI_cd : ContDiffAt ℝ 2 I R :=
    (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := loopSquareMeasure) (n := 2)
      (loopSquare_weight_cont hγ₁ hγ₂) (loopSquare_iota_cont hγ₁ hγ₂) hW hF hUW).contDiffAt
      (hU_open.mem_nhds hR)
  have hl := hI_cd.laplacian_CLM_comp_left
    (l := ContinuousLinearMap.mul ℝ ℂ ((μ₀ / (4 * Real.pi) : ℝ) : ℂ))
  have hlap_I := TauCeti.laplacian_integral_smul_of_contDiffOn (μ := loopSquareMeasure)
    (loopSquare_weight_cont hγ₁ hγ₂) (loopSquare_iota_cont hγ₁ hγ₂) hW hF (hUW R hR)
  have hslice : ∀ p : LoopSquare,
      Δ (fun x ↦ F (x, (γ₁ p.1.1, γ₂' p.2.1))) R =
        -(((k : ℂ) ^ 2) * F (R, (γ₁ p.1.1, γ₂' p.2.1))) := fun p ↦ by
    have hxy := hUW R hR p
    let ker := fun z ↦ TauCeti.outgoingHelmholtzKernel 1 z (γ₁ p.1.1) (-k)
    have hcd_ker : ContDiffAt ℝ 2 ker (R + γ₂' p.2.1) :=
      ((TauCeti.contDiffOn_outgoingHelmholtzKernel 1 (γ₁ p.1.1) (-k)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hxy)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hl₄ := hcd_ker.laplacian_CLM_comp_left
      (l := ContinuousLinearMap.mul ℝ ℂ ((4 * Real.pi : ℝ) : ℂ))
    have hlap_k := TauCeti.laplacian_outgoingHelmholtzKernel (by norm_num : (0 : ℝ) < 1) hxy (-k)
    simp only [div_one, Complex.ofReal_neg] at hlap_k
    rw [show (fun x ↦ F (x, (γ₁ p.1.1, γ₂' p.2.1))) =
        fun x ↦ (fun z ↦ ((4 * Real.pi : ℝ) : ℂ) * ker z) (x + γ₂' p.2.1) from rfl,
      congrFun (TauCeti.laplacian_comp_add_right
        (fun z ↦ ((4 * Real.pi : ℝ) : ℂ) * ker z) (γ₂' p.2.1)) R,
      (by exact hl₄ : Δ (fun z ↦ ((4 * Real.pi : ℝ) : ℂ) * ker z) (R + γ₂' p.2.1) =
        ((4 * Real.pi : ℝ) : ℂ) * Δ ker (R + γ₂' p.2.1))]
    linear_combination ((4 * Real.pi : ℝ) : ℂ) * hlap_k
  have hlap_zero : Δ I R = -(((k : ℂ) ^ 2) * I R) := by
    rw [hlap_I]; simp_rw [hslice]
    rw [show (fun p : LoopSquare ↦ ⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ •
        -(((k : ℂ) ^ 2) * F (R, (γ₁ p.1.1, γ₂' p.2.1)))) =
        fun p : LoopSquare ↦ -(((k : ℂ) ^ 2) *
          (⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ • F (R, (γ₁ p.1.1, γ₂' p.2.1)))) by
      ext p; simp only [Complex.real_smul]; ring, integral_neg, integral_const_mul]
  rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
    (by exact hl : Δ (fun R' ↦ ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) * I R') R =
      ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) * Δ I R), hlap_zero,
    mutualInductanceLoops_eq_loopSquare_integral hγ₁ hγ₂ hb₁ hb₂ hR]
  change ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) * -(((k : ℂ) ^ 2) * I R) +
    ((k : ℂ) ^ 2) * (((μ₀ / (4 * Real.pi) : ℝ) : ℂ) * I R) = 0
  ring

private lemma contDiff_parallelLoop1 (a : ℝ) : ContDiff ℝ 1 (parallelLoop1 a) := by
  rw [show parallelLoop1 a = fun t ↦ euc3 (a * Real.cos t) (a * Real.sin t) 0 from
    funext fun t ↦ parallelLoop1_def a t]
  exact contDiff_euc3 (contDiff_const.mul Real.contDiff_cos)
    (contDiff_const.mul Real.contDiff_sin) contDiff_const

private lemma norm_parallelLoop1 (a φ : ℝ) : ‖parallelLoop1 a φ‖ = |a| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), parallelLoop1_def, norm_sq_euc3, sq_abs]
  linear_combination (a ^ 2) * Real.cos_sq_add_sin_sq φ

private def orthoLoop2Offset (a₂ φ₂ : ℝ) : Euclid3 :=
  euc3 0 (a₂ * Real.sin φ₂) (-a₂ * Real.cos φ₂)

private lemma contDiff_orthoLoop2Offset (a₂ : ℝ) : ContDiff ℝ 1 (orthoLoop2Offset a₂) :=
  contDiff_euc3 contDiff_const (contDiff_const.mul Real.contDiff_sin)
    (contDiff_const.mul Real.contDiff_cos)

private lemma norm_orthoLoop2Offset (a₂ φ₂ : ℝ) : ‖orthoLoop2Offset a₂ φ₂‖ = |a₂| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), orthoLoop2Offset, norm_sq_euc3, sq_abs]
  linear_combination (a₂ ^ 2) * Real.sin_sq_add_cos_sq φ₂

private lemma mutualInductanceParallel_eq_shift (μ₀ k a₁ a₂ : ℝ) :
    (fun R ↦ mutualInductanceLoops μ₀ k (parallelLoop1 a₁) (fun φ₂ ↦ R + parallelLoop1 a₂ φ₂)) =
      mutualInductanceParallel μ₀ k a₁ a₂ := by
  ext R
  rw [show (fun φ₂ ↦ R + parallelLoop1 a₂ φ₂) = parallelLoop2 a₂ R from
    funext fun φ₂ ↦ (parallelLoop2_def a₂ R φ₂).symm, mutualInductanceLoops_parallelLoop_eq]

private lemma mutualInductanceOrtho_eq_shift (μ₀ k a₁ a₂ : ℝ) :
    (fun R ↦ mutualInductanceLoops μ₀ k (parallelLoop1 a₁)
      (fun φ₂ ↦ R + orthoLoop2Offset a₂ φ₂)) = mutualInductanceOrtho μ₀ k a₁ a₂ := by
  ext R
  rw [show (fun φ₂ ↦ R + orthoLoop2Offset a₂ φ₂) = orthoLoop2 a₂ R from
    funext fun φ₂ ↦ (orthoLoop2_def a₂ R φ₂).symm, mutualInductanceLoops_orthoLoop_eq]

/-- Exterior `C^∞` smoothness of `mutualInductanceParallel μ₀ k a₁ a₂` on
`{R : Euclid3 | |a₁| + |a₂| < ‖R‖}`. -/
theorem contDiffOn_mutualInductanceParallel (μ₀ k a₁ a₂ : ℝ) :
    ContDiffOn ℝ ∞ (mutualInductanceParallel μ₀ k a₁ a₂)
      {R : Euclid3 | |a₁| + |a₂| < ‖R‖} := by
  rw [← mutualInductanceParallel_eq_shift]
  exact contDiffOn_mutualInductanceLoops μ₀ k (contDiff_parallelLoop1 a₁)
    (contDiff_parallelLoop1 a₂) (fun φ₁ _ ↦ (norm_parallelLoop1 a₁ φ₁).le)
    (fun φ₂ _ ↦ (norm_parallelLoop1 a₂ φ₂).le)

/-- Homogeneous Helmholtz equation `(Δ + k²) L₁₂^‖(R) = 0` for `|a₁| + |a₂| < ‖R‖`
(`eq:Helm_L`). -/
theorem helmholtz_mutualInductanceParallel (μ₀ k a₁ a₂ : ℝ) {R : Euclid3}
    (hR : |a₁| + |a₂| < ‖R‖) :
    Δ (mutualInductanceParallel μ₀ k a₁ a₂) R +
      ((k : ℂ) ^ 2) * mutualInductanceParallel μ₀ k a₁ a₂ R = 0 := by
  rw [← mutualInductanceParallel_eq_shift]
  exact helmholtz_mutualInductanceLoops μ₀ k (contDiff_parallelLoop1 a₁)
    (contDiff_parallelLoop1 a₂) (fun φ₁ _ ↦ (norm_parallelLoop1 a₁ φ₁).le)
    (fun φ₂ _ ↦ (norm_parallelLoop1 a₂ φ₂).le) hR

/-- Exterior `C^∞` smoothness of `mutualInductanceOrtho μ₀ k a₁ a₂` on
`{R : Euclid3 | |a₁| + |a₂| < ‖R‖}`. -/
theorem contDiffOn_mutualInductanceOrtho (μ₀ k a₁ a₂ : ℝ) :
    ContDiffOn ℝ ∞ (mutualInductanceOrtho μ₀ k a₁ a₂)
      {R : Euclid3 | |a₁| + |a₂| < ‖R‖} := by
  rw [← mutualInductanceOrtho_eq_shift]
  exact contDiffOn_mutualInductanceLoops μ₀ k (contDiff_parallelLoop1 a₁)
    (contDiff_orthoLoop2Offset a₂) (fun φ₁ _ ↦ (norm_parallelLoop1 a₁ φ₁).le)
    (fun φ₂ _ ↦ (norm_orthoLoop2Offset a₂ φ₂).le)

/-- Homogeneous Helmholtz equation `(Δ + k²) L₁₂^⊥(R) = 0` for `|a₁| + |a₂| < ‖R‖`
(`eq:Helm_L`). -/
theorem helmholtz_mutualInductanceOrtho (μ₀ k a₁ a₂ : ℝ) {R : Euclid3}
    (hR : |a₁| + |a₂| < ‖R‖) :
    Δ (mutualInductanceOrtho μ₀ k a₁ a₂) R +
      ((k : ℂ) ^ 2) * mutualInductanceOrtho μ₀ k a₁ a₂ R = 0 := by
  rw [← mutualInductanceOrtho_eq_shift]
  exact helmholtz_mutualInductanceLoops μ₀ k (contDiff_parallelLoop1 a₁)
    (contDiff_orthoLoop2Offset a₂) (fun φ₁ _ ↦ (norm_parallelLoop1 a₁ φ₁).le)
    (fun φ₂ _ ↦ (norm_orthoLoop2Offset a₂ φ₂).le) hR

/-! ### Boundary conditions: far-field decay, orthogonal zero-separation, parallel singularity -/

/-- Far-field decay `L₁₂(R) → 0` as `‖R‖ → ∞` (`main.tex:165`). -/
theorem tendsto_mutualInductanceLoops_cocompact (μ₀ k : ℝ) {γ₁ γ₂' : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂') :
    Tendsto (fun R ↦ mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ R + γ₂' φ₂))
      (cocompact Euclid3) (𝓝 0) := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ₁.continuous.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ₂.continuous.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  obtain ⟨D₁, hD₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hγ₁.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  obtain ⟨D₂, hD₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hγ₂.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 (2 * Real.pi)))
  let B : ℝ := max 0 R₁ + max 0 R₂
  let D : ℝ := max 0 D₁ * max 0 D₂
  let C : ℝ := |μ₀| / (4 * Real.pi) * (2 * Real.pi) ^ 2 * (2 * D)
  rw [← Metric.cobounded_eq_cocompact]
  have hfar : ∀ᶠ R : Euclid3 in Bornology.cobounded Euclid3, 2 * max 1 B < ‖R‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (2 * max 1 B))
  refine squeeze_zero_norm' ?_ (by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).const_mul C)
  filter_upwards [hfar] with R hR
  have hB : B ≤ max 1 B := le_max_right 1 B
  have hR_pos : 0 < ‖R‖ := by linarith [le_max_left (1 : ℝ) B]
  rw [mutualInductanceLoops_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hpt : ∀ φ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ φ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖helmholtzGreen k ‖R + γ₂' φ₂ - γ₁ φ₁‖ *
        ((⟪deriv γ₁ φ₁, deriv (fun φ₂ ↦ R + γ₂' φ₂) φ₂⟫_ℝ : ℝ) : ℂ)‖ ≤ 2 * D / ‖R‖ := by
    intro φ₂ h₂ φ₁ h₁
    have h1 : ‖γ₁ φ₁‖ ≤ max 0 R₁ := (hR₁ φ₁ h₁).trans (le_max_right 0 R₁)
    have h2 : ‖γ₂' φ₂‖ ≤ max 0 R₂ := (hR₂ φ₂ h₂).trans (le_max_right 0 R₂)
    have hge : ‖R‖ / 2 ≤ ‖R + γ₂' φ₂ - γ₁ φ₁‖ := by
      linarith [norm_le_norm_add_sub_add R (γ₁ φ₁) (γ₂' φ₂)]
    have hpos : 0 < ‖R + γ₂' φ₂ - γ₁ φ₁‖ := by linarith
    have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (‖R + γ₂' φ₂ - γ₁ φ₁‖ : ℂ))‖ = 1 := by
      rw [show Complex.I * (k : ℂ) * (‖R + γ₂' φ₂ - γ₁ φ₁‖ : ℂ) =
        ((k * ‖R + γ₂' φ₂ - γ₁ φ₁‖ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hgreen : ‖helmholtzGreen k ‖R + γ₂' φ₂ - γ₁ φ₁‖‖ ≤ 2 / ‖R‖ := by
      rw [helmholtzGreen_def, norm_div, hexp, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, one_div]
      exact (inv_anti₀ (half_pos hR_pos) hge).trans_eq (by ring)
    have hinner_le : |⟪deriv γ₁ φ₁, deriv (fun φ₂ ↦ R + γ₂' φ₂) φ₂⟫_ℝ| ≤ D := by
      rw [deriv_const_add']
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hD₁ φ₁ h₁).trans (le_max_right 0 D₁))
        ((hD₂ φ₂ h₂).trans (le_max_right 0 D₂)) (norm_nonneg _) (le_max_left 0 D₁))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hgreen hinner_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have houter_bd :
      ‖∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          helmholtzGreen k ‖R + γ₂' φ₂ - γ₁ φ₁‖ *
            ((⟪deriv γ₁ φ₁, deriv (fun φ₂ ↦ R + γ₂' φ₂) φ₂⟫_ℝ : ℝ) : ℂ)‖ ≤
        ((2 * D / ‖R‖) * (2 * Real.pi)) * (2 * Real.pi) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun φ₂ h₂ ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg (by positivity)])
    rw [Set.uIoc_of_le (by positivity)] at h₂
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun φ₁ h₁ ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg (by positivity)])
    rw [Set.uIoc_of_le (by positivity)] at h₁
    exact hpt φ₂ (Set.Ioc_subset_Icc_self h₂) φ₁ (Set.Ioc_subset_Icc_self h₁)
  calc |μ₀ / (4 * Real.pi)| * _
      ≤ (|μ₀| / (4 * Real.pi)) * (((2 * D / ‖R‖) * (2 * Real.pi)) * (2 * Real.pi)) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
        exact mul_le_mul_of_nonneg_left houter_bd (by positivity)
    _ = C / ‖R‖ := by dsimp only [C]; ring

/-- Far-field decay `mutualInductanceParallel μ₀ k a₁ a₂ R → 0` as `‖R‖ → ∞`. -/
theorem tendsto_mutualInductanceParallel_cocompact (μ₀ k a₁ a₂ : ℝ) :
    Tendsto (mutualInductanceParallel μ₀ k a₁ a₂) (cocompact Euclid3) (𝓝 0) := by
  rw [← mutualInductanceParallel_eq_shift]
  exact tendsto_mutualInductanceLoops_cocompact μ₀ k (contDiff_parallelLoop1 a₁)
    (contDiff_parallelLoop1 a₂)

/-- Far-field decay `mutualInductanceOrtho μ₀ k a₁ a₂ R → 0` as `‖R‖ → ∞`. -/
theorem tendsto_mutualInductanceOrtho_cocompact (μ₀ k a₁ a₂ : ℝ) :
    Tendsto (mutualInductanceOrtho μ₀ k a₁ a₂) (cocompact Euclid3) (𝓝 0) := by
  rw [← mutualInductanceOrtho_eq_shift]
  exact tendsto_mutualInductanceLoops_cocompact μ₀ k (contDiff_parallelLoop1 a₁)
    (contDiff_orthoLoop2Offset a₂)

/-- At `R = 0`, the radicand of `mutualInductanceOrtho` is strictly positive whenever
`|a₁| ≠ |a₂|`. -/
theorem ortho_radicand_zero_pos_of_abs_ne {a₁ a₂ : ℝ} (hne : |a₁| ≠ |a₂|) (φ₁ φ₂ : ℝ) :
    0 < coeffAOrtho a₁ a₂ 0 φ₂ + coeffBOrtho a₁ 0 * Real.cos φ₁ +
      coeffCOrtho a₁ a₂ 0 φ₂ * Real.sin φ₁ := by
  rw [← norm_sq_orthoLoop_sub_eq]
  refine sq_pos_of_ne_zero fun hnorm ↦ hne ?_
  have h1 := congrArg (fun v : Euclid3 ↦ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
    (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
  simp only [orthoLoop2_def, orthoLoop1_def, zero_add, euc3_apply_zero, euc3_apply_one,
    euc3_apply_two] at h1
  have hsq1 : |a₁| ^ 2 = |a₂| ^ 2 := by
    rw [sq_abs, sq_abs]
    linear_combination -h1 + (a₂ ^ 2) * Real.sin_sq_add_cos_sq φ₂ -
      (a₁ ^ 2) * Real.cos_sq_add_sin_sq φ₁
  exact (sq_eq_sq₀ (abs_nonneg a₁) (abs_nonneg a₂)).mp hsq1

private lemma intervalIntegral_eq_zero_of_sub_neg (f : ℝ → ℂ) {a b c : ℝ}
    (hc : a + b = c) (hodd : ∀ x, f (c - x) = -f x) : (∫ x in a..b, f x) = 0 := by
  have heq : (∫ x in a..b, f x) = ∫ x in a..b, f (c - x) := by
    have h := intervalIntegral.integral_comp_sub_left f c (a := a) (b := b)
    rw [show c - b = a by linarith, show c - a = b by linarith] at h
    exact h.symm
  have hneg : (∫ x in a..b, f (c - x)) = -∫ x in a..b, f x := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  have hsum : (∫ x in a..b, f x) + ∫ x in a..b, f x = 0 := by
    nth_rw 2 [heq]; rw [hneg, add_neg_cancel]
  exact add_self_eq_zero.mp hsum

/-- Concentric orthogonal loops have zero mutual inductance (`L₁₂^⊥(0) = 0`, `main.tex:165`),
by the odd reflection symmetry `φ₁ ↦ π - φ₁`. -/
theorem mutualInductanceOrtho_zero (μ₀ k a₁ a₂ : ℝ) :
    mutualInductanceOrtho μ₀ k a₁ a₂ 0 = 0 := by
  rw [mutualInductanceOrtho_def]
  have hinner : ∀ φ₂ : ℝ,
      (∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          ((Real.cos φ₁ * Real.cos φ₂ : ℝ) : ℂ) *
            helmholtzGreen k
              (Real.sqrt (coeffAOrtho a₁ a₂ 0 φ₂ + coeffBOrtho a₁ 0 * Real.cos φ₁ +
                coeffCOrtho a₁ a₂ 0 φ₂ * Real.sin φ₁))) = 0 := by
    intro φ₂
    let f : ℝ → ℂ := fun φ₁ ↦
      ((Real.cos φ₁ * Real.cos φ₂ : ℝ) : ℂ) *
        helmholtzGreen k
          (Real.sqrt (coeffAOrtho a₁ a₂ 0 φ₂ + coeffBOrtho a₁ 0 * Real.cos φ₁ +
            coeffCOrtho a₁ a₂ 0 φ₂ * Real.sin φ₁))
    have hcoeffB : coeffBOrtho a₁ 0 = 0 := by simp [coeffBOrtho_def]
    have hodd : ∀ x, f (Real.pi - x) = -f x := fun x ↦ by
      simp only [f, hcoeffB, zero_mul, add_zero, Real.cos_pi_sub, Real.sin_pi_sub]
      push_cast; ring
    have hper : Function.Periodic f (2 * Real.pi) := fun x ↦ by
      simp only [f, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have h1 := intervalIntegral_eq_zero_of_sub_neg f (zero_add Real.pi) hodd
    have h2 := intervalIntegral_eq_zero_of_sub_neg f (a := Real.pi) (b := 2 * Real.pi)
      (by ring : Real.pi + 2 * Real.pi = 3 * Real.pi) fun x ↦ by
      rw [show 3 * Real.pi - x = (Real.pi - x) + 2 * Real.pi by ring, hper, hodd]
    have hint : IntervalIntegrable f volume 0 (2 * Real.pi) := by
      by_cases hcos : Real.cos φ₂ = 0
      · have hf0 : f = 0 := by ext φ₁; simp [f, hcos]
        rw [hf0]; exact IntervalIntegrable.zero
      · by_cases ha : a₁ = 0 ∨ a₂ = 0
        · have hf_eq : f = fun φ₁ ↦ ((Real.cos φ₁ * Real.cos φ₂ : ℝ) : ℂ) *
              helmholtzGreen k (Real.sqrt (a₁ ^ 2 + a₂ ^ 2)) := by
            ext φ₁
            rcases ha with rfl | rfl <;>
              simp [f, coeffAOrtho_def, coeffBOrtho_def, coeffCOrtho_def, deltaB_def]
          rw [hf_eq]; exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
        · push Not at ha
          have hsin_lt : |Real.sin φ₂| < 1 := by
            rw [← sq_lt_one_iff_abs_lt_one]
            linarith [Real.sin_sq_add_cos_sq φ₂, sq_pos_of_ne_zero hcos]
          have hrad_pos : ∀ φ₁ : ℝ, 0 < coeffAOrtho a₁ a₂ 0 φ₂ + coeffBOrtho a₁ 0 * Real.cos φ₁ +
              coeffCOrtho a₁ a₂ 0 φ₂ * Real.sin φ₁ := fun φ₁ ↦ by
            simp only [coeffAOrtho_def, coeffBOrtho_def, coeffCOrtho_def, deltaB_def,
              PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
              Real.sqrt_zero, mul_zero, zero_mul, sub_zero]
            have hcross : |2 * a₁ * a₂ * Real.sin φ₂ * Real.sin φ₁| < 2 * |a₁| * |a₂| := by
              calc |2 * a₁ * a₂ * Real.sin φ₂ * Real.sin φ₁|
                  = (2 * |a₁| * |a₂|) * (|Real.sin φ₂| * |Real.sin φ₁|) := by
                    simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring
                _ ≤ (2 * |a₁| * |a₂|) * (|Real.sin φ₂| * 1) := by
                    gcongr; exact Real.abs_sin_le_one φ₁
                _ < (2 * |a₁| * |a₂|) * 1 := by
                    have hpos : 0 < 2 * |a₁| * |a₂| :=
                      mul_pos (mul_pos zero_lt_two (abs_pos.mpr ha.1)) (abs_pos.mpr ha.2)
                    nlinarith
                _ = 2 * |a₁| * |a₂| := mul_one _
            have hsq_le : 2 * |a₁| * |a₂| ≤ a₁ ^ 2 + a₂ ^ 2 := by
              nlinarith [sq_nonneg (|a₁| - |a₂|), sq_abs a₁, sq_abs a₂]
            linarith [(abs_lt.mp (lt_of_lt_of_le hcross hsq_le)).1]
          have hgreen : Continuous fun φ₁ ↦ helmholtzGreen k
              (Real.sqrt (coeffAOrtho a₁ a₂ 0 φ₂ + coeffBOrtho a₁ 0 * Real.cos φ₁ +
                coeffCOrtho a₁ a₂ 0 φ₂ * Real.sin φ₁)) := by
            simp_rw [helmholtzGreen_def]
            refine Continuous.div (Complex.continuous_exp.comp (by fun_prop))
              (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop)))
              fun φ₁ ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hrad_pos φ₁)).ne'
          exact ((Complex.continuous_ofReal.comp
            (Real.continuous_cos.mul continuous_const)).mul hgreen).intervalIntegrable _ _
    have hsub1 : Set.uIcc 0 Real.pi ⊆ Set.uIcc 0 (2 * Real.pi) := by
      rw [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
    have hsub2 : Set.uIcc Real.pi (2 * Real.pi) ⊆ Set.uIcc 0 (2 * Real.pi) := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc_left Real.pi_pos.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hsub1) (hint.mono_set hsub2), h1, h2, add_zero]
  simp_rw [hinner]
  simp

private lemma not_integrable_parallel_zero_eq_radius_aux {E : Type*} [NormedAddCommGroup E]
    {a₁ : ℝ} (ha₁ : 0 < a₁) {F : ℝ × ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioc x₀ 1,
      ‖parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀‖⁻¹ ≤ C * ‖F (x₀, y)‖) :
    ¬ IntegrableOn F (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  intro hint
  have hint1 : IntegrableOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := hint.mono_set
    (Set.prod_mono (Set.Icc_subset_Icc_right (by linarith [Real.two_le_pi]))
      (Set.Icc_subset_Icc_right (by linarith [Real.two_le_pi])))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint1
  have hpos : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self,
      Real.volume_Ioo, sub_zero]
    simp
  have hex : ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun y : ℝ ↦ F (x₀, y)) (Set.Icc (0 : ℝ) 1) := by
    by_contra hno; push Not at hno
    have hzero : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∉ Set.Ioo (0 : ℝ) 1 :=
      hint1.prod_right_ae.mono fun x hx hmem ↦ hno x hmem hx
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x | ¬ x ∉ Set.Ioo (0 : ℝ) 1} := fun _ hx hnot ↦ hnot hx
    exact hpos (measure_mono_null hsub (ae_iff.mp hzero))
  obtain ⟨x₀, hx₀, hx₀_int⟩ := hex
  have hint_inv : IntegrableOn (fun y : ℝ ↦ (y - x₀)⁻¹) (Set.Ioc x₀ 1) := by
    refine ((hx₀_int.mono_set (Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_left hx₀.1.le))).norm.const_mul (C * (a₁ * Real.sqrt 2))).mono'
      (((continuousOn_id.sub continuousOn_const).inv₀
        fun y hy ↦ sub_ne_zero.mpr (Set.mem_Ioc.mp hy).1.ne').aestronglyMeasurable
        measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun y hy ↦ ?_
    have hyx_pos : 0 < y - x₀ := sub_pos.mpr hy.1
    have hnorm_le : ‖parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀‖ ≤
        (a₁ * Real.sqrt 2) * (y - x₀) := by
      rw [parallelLoop2_def, parallelLoop1_def, parallelLoop1_def, zero_add, euc3_sub,
        ← Real.sqrt_sq (norm_nonneg _), norm_sq_euc3]
      have hc : (Real.cos y - Real.cos x₀) ^ 2 ≤ (y - x₀) ^ 2 := by
        have := abs_le.mp (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul y x₀)
        simpa [sq_abs] using sq_le_sq' this.1 this.2
      have hs : (Real.sin y - Real.sin x₀) ^ 2 ≤ (y - x₀) ^ 2 := by
        have := abs_le.mp (by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul y x₀)
        simpa [sq_abs] using sq_le_sq' this.1 this.2
      have hsq : (a₁ * Real.cos y - a₁ * Real.cos x₀) ^ 2 +
          (a₁ * Real.sin y - a₁ * Real.sin x₀) ^ 2 + (0 - 0 : ℝ) ^ 2 ≤
          ((a₁ * Real.sqrt 2) * (y - x₀)) ^ 2 :=
        calc (a₁ * Real.cos y - a₁ * Real.cos x₀) ^ 2 +
              (a₁ * Real.sin y - a₁ * Real.sin x₀) ^ 2 + (0 - 0 : ℝ) ^ 2
            = a₁ ^ 2 * ((Real.cos y - Real.cos x₀) ^ 2 + (Real.sin y - Real.sin x₀) ^ 2) := by
              ring
          _ ≤ a₁ ^ 2 * ((y - x₀) ^ 2 + (y - x₀) ^ 2) := by gcongr
          _ = ((a₁ * Real.sqrt 2) * (y - x₀)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hnorm_pos : 0 < ‖parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro hEq
      have hxy : Real.cos (y - x₀) = 1 := by
        have h0 := congrArg (fun v : Euclid3 ↦ v 0 * Real.cos x₀ + v 1 * Real.sin x₀) hEq
        simp only [parallelLoop2_def, parallelLoop1_def, zero_add, euc3_apply_zero,
          euc3_apply_one] at h0
        rw [Real.cos_sub]
        have h1 : a₁ * Real.cos x₀ * Real.cos x₀ + a₁ * Real.sin x₀ * Real.sin x₀ = a₁ := by
          linear_combination a₁ * Real.cos_sq_add_sin_sq x₀
        exact mul_left_cancel₀ ha₁.ne' (by linarith)
      have hlt : Real.cos (y - x₀) < Real.cos 0 := Real.strictAntiOn_cos
        (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hyx_pos.le, by linarith [hy.2, hx₀.1, Real.two_le_pi]⟩ hyx_pos
      linarith [Real.cos_zero]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hyx_pos.le), inv_le_iff_one_le_mul₀ hyx_pos]
    calc (1 : ℝ) = ‖parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀‖⁻¹ *
          ‖parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀‖ := (inv_mul_cancel₀ hnorm_pos.ne').symm
      _ ≤ (C * ‖F (x₀, y)‖) * (a₁ * Real.sqrt 2 * (y - x₀)) :=
          mul_le_mul (hbd x₀ hx₀ y hy) hnorm_le (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
      _ = C * (a₁ * Real.sqrt 2) * ‖F (x₀, y)‖ * (y - x₀) := by ring
  have hint_0 : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 (1 - x₀) := by
    simpa [sub_add_cancel] using ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀.2.le).mpr
      hint_inv).comp_add_right x₀
  rcases intervalIntegrable_inv_iff.mp hint_0 with hEq | hnot
  · linarith [hx₀.2]
  · exact hnot Set.left_mem_uIcc

/-- At `R = 0` and `a₁ = a₂ > 0`, the zero-thickness parallel loop separation inverse
`‖parallelLoop2 a₁ 0 φ₂ - parallelLoop1 a₁ φ₁‖⁻¹` is not integrable on `[0, 2π]²`, witnessing
the logarithmic divergence of zero-thickness self-inductance (`main.tex:165`). -/
theorem not_integrable_parallel_zero_eq_radius {a₁ : ℝ} (ha₁ : 0 < a₁) :
    ¬ IntegrableOn (fun p : ℝ × ℝ ↦ ‖parallelLoop2 a₁ 0 p.2 - parallelLoop1 a₁ p.1‖⁻¹)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
  not_integrable_parallel_zero_eq_radius_aux ha₁ zero_le_one fun _ _ _ _ ↦ by
    rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]

/-- At `R = 0` and `a₁ = a₂ > 0`, the actual double-angle integrand
`cos (φ₂ - φ₁) * helmholtzGreen k ‖parallelLoop2 a₁ 0 φ₂ - parallelLoop1 a₁ φ₁‖` of
`mutualInductanceParallel` is not integrable on `[0, 2π]²` (`main.tex:165`). -/
theorem not_integrable_parallel_integrand_zero_eq_radius (k : ℝ) {a₁ : ℝ} (ha₁ : 0 < a₁) :
    ¬ IntegrableOn (fun p : ℝ × ℝ ↦ ((Real.cos (p.2 - p.1) : ℝ) : ℂ) *
        helmholtzGreen k ‖parallelLoop2 a₁ 0 p.2 - parallelLoop1 a₁ p.1‖)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  refine not_integrable_parallel_zero_eq_radius_aux ha₁ zero_le_two fun x₀ hx₀ y hy ↦ ?_
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (y - x₀) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hy.1], by linarith [hy.2, hx₀.1, Real.pi_gt_three]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hy.2, hx₀.1, Real.pi_gt_three])
  have hnorm_hg : ‖helmholtzGreen k ‖parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀‖‖ =
      ‖parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀‖⁻¹ := by
    have harg : Complex.I * (k : ℂ) * (‖parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀‖ : ℂ) =
        ((k * ‖parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀‖ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [helmholtzGreen_def, norm_div, harg, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), one_div]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hnorm_hg]
  linarith [mul_le_mul_of_nonneg_right hcos
    (inv_nonneg.mpr (norm_nonneg (parallelLoop2 a₁ 0 y - parallelLoop1 a₁ x₀)))]

/-- At `R = 0` and `a₁ = a₂ > 0`, the `mutualInductanceLoops` integrand
`helmholtzGreen k ‖parallelLoop2 a₁ 0 φ₂ - parallelLoop1 a₁ φ₁‖ * ⟪r₁', r₂'⟫` is not integrable
on `[0, 2π]²` (`main.tex:165`). -/
theorem not_integrable_parallel_loops_integrand_zero_eq_radius (k : ℝ) {a₁ : ℝ} (ha₁ : 0 < a₁) :
    ¬ IntegrableOn (fun p : ℝ × ℝ ↦
        helmholtzGreen k ‖parallelLoop2 a₁ 0 p.2 - parallelLoop1 a₁ p.1‖ *
          ((⟪deriv (parallelLoop1 a₁) p.1, deriv (parallelLoop2 a₁ 0) p.2⟫_ℝ : ℝ) : ℂ))
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  intro hint
  apply not_integrable_parallel_integrand_zero_eq_radius k ha₁
  have hEq : (fun p : ℝ × ℝ ↦ ((Real.cos (p.2 - p.1) : ℝ) : ℂ) *
      helmholtzGreen k ‖parallelLoop2 a₁ 0 p.2 - parallelLoop1 a₁ p.1‖) =
      fun p : ℝ × ℝ ↦ ((a₁ ^ 2 : ℝ) : ℂ)⁻¹ *
        (helmholtzGreen k ‖parallelLoop2 a₁ 0 p.2 - parallelLoop1 a₁ p.1‖ *
          ((⟪deriv (parallelLoop1 a₁) p.1, deriv (parallelLoop2 a₁ 0) p.2⟫_ℝ : ℝ) : ℂ)) := by
    ext p
    rw [inner_deriv_parallelLoop a₁ a₁ 0 p.1 p.2]
    have ha : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁.ne'
    push_cast; field_simp [ha]
  exact hEq ▸ hint.const_mul _

/-! ### Eq. (14) counterexample for parallel circular loops (`k = 4`) -/

private lemma cpow_half_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ ((2 : ℂ)⁻¹)).re ∧ z ^ ((2 : ℂ)⁻¹) ≠ 0 ∧ z ^ ((2 : ℂ)⁻¹) + 1 ≠ 0 := by
  have hre : 0 < (z ^ ((2 : ℂ)⁻¹)).re := by
    rw [show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.cpow_ofReal_re]
    refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)) _) ?_
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg z],
      by linarith [(Complex.arg_le_pi z).lt_of_ne (Complex.slitPlane_arg_ne_pi hz)]⟩
  refine ⟨hre, fun h ↦ by simp [h] at hre, fun h ↦ ?_⟩
  have h1 : (z ^ ((2 : ℂ)⁻¹) + 1).re = 0 := by simp [h]
  linarith [show (z ^ ((2 : ℂ)⁻¹) + 1).re = (z ^ ((2 : ℂ)⁻¹)).re + 1 by simp]

private def parQ (R : ℂ) (t : ℝ) : ℂ := R ^ 2 + ((2 - 2 * Real.cos t : ℝ) : ℂ)

private def parIntegrand (R : ℂ) (t : ℝ) : ℂ :=
  ((Real.cos t : ℝ) : ℂ) *
    (Complex.exp (Complex.I * 4 * (parQ R t) ^ ((2 : ℂ)⁻¹)) / (parQ R t) ^ ((2 : ℂ)⁻¹))

private def parExt (R : ℂ) : ℂ :=
  Complex.exp (-Complex.I * 4 * R) * ((1 / 2 : ℝ) : ℂ) *
    ∫ t in (0 : ℝ)..(2 * Real.pi), parIntegrand R t

private lemma parQ_mem_slitPlane {R : ℂ} (hR : 0 < R.re) (t : ℝ) :
    parQ R t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (parQ R t).im = 0
  · refine Or.inl ?_
    have him' : 2 * R.re * R.im = 0 := by
      have h := him
      simp only [parQ, Complex.add_im, Complex.ofReal_im, add_zero, sq, Complex.mul_im] at h
      linarith
    have hRim : R.im = 0 := by
      rcases mul_eq_zero.mp him' with h0 | h0
      · linarith
      · exact h0
    have hre : (parQ R t).re = R.re ^ 2 + (2 - 2 * Real.cos t) := by
      simp only [parQ, Complex.add_re, Complex.ofReal_re, sq, Complex.mul_re, hRim, mul_zero,
        sub_zero]
    linarith [Real.cos_le_one t, sq_pos_of_pos hR]
  · exact Or.inr him

private lemma parExt_eq_parallel (R : ℝ) :
    Complex.exp (-Complex.I * 4 * (R : ℂ)) *
        mutualInductanceParallel 1 4 1 1 (sphericalVec R 0 0) = parExt (R : ℂ) := by
  have hper : Function.Periodic (parIntegrand (R : ℂ)) (2 * Real.pi) := fun t ↦ by
    simp only [parIntegrand, parQ, Real.cos_add_two_pi]
  have hinner : ∀ φ₂ : ℝ,
      (∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ((Real.cos (φ₂ - φ₁) : ℝ) : ℂ) *
          helmholtzGreen 4 (Real.sqrt (coeffAPar 1 1 (sphericalVec R 0 0) φ₂ +
            coeffBPar 1 1 (sphericalVec R 0 0) φ₂ * Real.cos φ₁ +
            coeffCPar 1 1 (sphericalVec R 0 0) φ₂ * Real.sin φ₁))) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), parIntegrand (R : ℂ) t := by
    intro φ₂
    have harg : ∀ φ₁ : ℝ, coeffAPar 1 1 (sphericalVec R 0 0) φ₂ +
          coeffBPar 1 1 (sphericalVec R 0 0) φ₂ * Real.cos φ₁ +
          coeffCPar 1 1 (sphericalVec R 0 0) φ₂ * Real.sin φ₁ =
        R ^ 2 + (2 - 2 * Real.cos (φ₁ - φ₂)) := fun φ₁ ↦ by
      have hsph : sphericalVec R 0 0 = euc3 0 0 R := by
        simp [sphericalVec_def, sphericalUnitVec_def]
      rw [hsph, coeffAPar_def, coeffBPar_def, coeffCPar_def, deltaB_def, Real.cos_sub φ₁ φ₂]
      simp [Real.sqrt_zero]; ring
    have hcongr : (∫ φ₁ in (0 : ℝ)..(2 * Real.pi), ((Real.cos (φ₂ - φ₁) : ℝ) : ℂ) *
          helmholtzGreen 4 (Real.sqrt (coeffAPar 1 1 (sphericalVec R 0 0) φ₂ +
            coeffBPar 1 1 (sphericalVec R 0 0) φ₂ * Real.cos φ₁ +
            coeffCPar 1 1 (sphericalVec R 0 0) φ₂ * Real.sin φ₁))) =
        ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), parIntegrand (R : ℂ) (φ₁ - φ₂) := by
      refine intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
      have hpos : 0 ≤ R ^ 2 + (2 - 2 * Real.cos (φ₁ - φ₂)) := by
        linarith [Real.cos_le_one (φ₁ - φ₂), sq_nonneg R]
      have hS : (parQ (R : ℂ) (φ₁ - φ₂)) ^ ((2 : ℂ)⁻¹) =
          (Real.sqrt (R ^ 2 + (2 - 2 * Real.cos (φ₁ - φ₂))) : ℂ) := by
        rw [show parQ (R : ℂ) (φ₁ - φ₂) = ((R ^ 2 + (2 - 2 * Real.cos (φ₁ - φ₂)) : ℝ) : ℂ) by
          simp only [parQ]; push_cast; ring,
          Real.sqrt_eq_rpow, show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
          Complex.ofReal_cpow hpos]
        norm_num
      have hcos_eq : Real.cos (φ₁ - φ₂) = Real.cos (φ₂ - φ₁) := by
        rw [← Real.cos_neg (φ₁ - φ₂), neg_sub]
      simp only [parIntegrand, helmholtzGreen_def]
      rw [harg φ₁, hS, hcos_eq]
      simp only [Complex.ofReal_ofNat]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (parIntegrand (R : ℂ)) φ₂,
      show 2 * Real.pi - φ₂ = (0 - φ₂) + 2 * Real.pi by ring]
    simpa [zero_add] using hper.intervalIntegral_add_eq (0 - φ₂) 0
  rw [mutualInductanceParallel_def, parExt]
  simp_rw [hinner, intervalIntegral.integral_const, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring

private lemma analyticOnNhd_parExt : AnalyticOnNhd ℂ parExt {R : ℂ | 0 < R.re} := by
  refine DifferentiableOn.analyticOnNhd (fun R₀ hR₀ ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  let δ : ℝ := R₀.re / 2
  have hδ : 0 < δ := half_pos hR₀
  have hsub : ∀ R ∈ Metric.closedBall R₀ δ, 0 < R.re := fun R hR ↦ by
    have hre : |R.re - R₀.re| ≤ R₀.re / 2 :=
      (Complex.abs_re_le_norm (R - R₀)).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm, δ] using hR)
    have hR₀' : 0 < R₀.re := hR₀
    linarith [(abs_le.mp hre).1]
  let G : ℂ → LoopInterval → ℂ := fun R t ↦ parIntegrand R t.1
  let G' : ℂ → LoopInterval → ℂ := fun R t ↦
    let Q := parQ R t.1
    let S := Q ^ ((2 : ℂ)⁻¹)
    let S' := (2 : ℂ)⁻¹ * Q ^ ((2 : ℂ)⁻¹ - 1) * (2 * R)
    let E := Complex.exp (Complex.I * 4 * S)
    ((Real.cos t.1 : ℝ) : ℂ) * (((E * (Complex.I * 4 * S')) * S - E * S') / S ^ 2)
  have hQ_cont : Continuous fun q : ℂ × LoopInterval ↦ parQ q.1 q.2.1 :=
    (continuous_fst.pow 2).add (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_cos.comp (continuous_subtype_val.comp continuous_snd)))))
  have hS_cont : ContinuousOn (fun q : ℂ × LoopInterval ↦ (parQ q.1 q.2.1) ^ ((2 : ℂ)⁻¹))
      ({R : ℂ | 0 < R.re} ×ˢ Set.univ) :=
    hQ_cont.continuousOn.cpow continuousOn_const fun q hq ↦ parQ_mem_slitPlane hq.1 q.2.1
  have hE_cont := (hS_cont.const_mul (Complex.I * 4)).cexp
  have hcos_cont : Continuous fun q : ℂ × LoopInterval ↦ ((Real.cos q.2.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_subtype_val.comp continuous_snd))
  have hG_cont : ContinuousOn (fun q : ℂ × LoopInterval ↦ G q.1 q.2)
      ({R : ℂ | 0 < R.re} ×ˢ Set.univ) :=
    hcos_cont.continuousOn.mul (hE_cont.div hS_cont fun q hq ↦
      (cpow_half_re_pos (parQ_mem_slitPlane hq.1 q.2.1)).2.1)
  have hG'_cont : ContinuousOn (fun q : ℂ × LoopInterval ↦ G' q.1 q.2)
      ({R : ℂ | 0 < R.re} ×ˢ Set.univ) := by
    have hSm : ContinuousOn (fun q : ℂ × LoopInterval ↦ (parQ q.1 q.2.1) ^ ((2 : ℂ)⁻¹ - 1))
        ({R : ℂ | 0 < R.re} ×ˢ Set.univ) :=
      hQ_cont.continuousOn.cpow continuousOn_const fun q hq ↦ parQ_mem_slitPlane hq.1 q.2.1
    have hS' : ContinuousOn (fun q : ℂ × LoopInterval ↦
        (2 : ℂ)⁻¹ * (parQ q.1 q.2.1) ^ ((2 : ℂ)⁻¹ - 1) * (2 * q.1))
        ({R : ℂ | 0 < R.re} ×ˢ Set.univ) :=
      ((continuousOn_const (c := (2 : ℂ)⁻¹)).mul hSm).mul
        (continuousOn_const.mul continuous_fst.continuousOn)
    exact hcos_cont.continuousOn.mul ((((hE_cont.mul
      ((continuousOn_const (c := Complex.I * 4)).mul hS')).mul hS_cont).sub
      (hE_cont.mul hS')).div (hS_cont.pow 2) fun q hq ↦
      pow_ne_zero 2 (cpow_half_re_pos (parQ_mem_slitPlane hq.1 q.2.1)).2.1)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall R₀ δ).prod isCompact_univ).exists_bound_of_continuousOn
    (hG'_cont.mono (Set.prod_mono hsub Subset.rfl))
  have hF_meas : ∀ᶠ R in 𝓝 R₀, AEStronglyMeasurable (G R) loopIntervalMeasure := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hR₀] with R hR
    exact (hG_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨hR, Set.mem_univ t⟩).aestronglyMeasurable
  have hG_int : Integrable (G R₀) loopIntervalMeasure :=
    (hG_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨hR₀, Set.mem_univ t⟩).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG'_meas : AEStronglyMeasurable (G' R₀) loopIntervalMeasure :=
    (hG'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨hR₀, Set.mem_univ t⟩).aestronglyMeasurable
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds R₀ hδ) hF_meas hG_int hG'_meas
    (Eventually.of_forall fun t R hR ↦ hC (R, t) ⟨hR, Set.mem_univ t⟩)
    (integrable_const C) (Eventually.of_forall fun t R hR ↦ by
      have hQsp := parQ_mem_slitPlane (hsub R hR) t.1
      have hQ : HasDerivAt (fun z : ℂ ↦ parQ z t.1) (2 * R) R := by
        simpa [parQ] using ((hasDerivAt_pow 2 R).add_const
          ((2 - 2 * Real.cos t.1 : ℝ) : ℂ))
      have hS := hQ.cpow_const (c := ((2 : ℂ)⁻¹)) hQsp
      have hE := (hS.const_mul (Complex.I * 4)).cexp
      exact (hE.div hS (cpow_half_re_pos hQsp).2.1).const_mul _)).2
  have hcexp :=
    (((hasDerivAt_id' R₀).const_mul (-Complex.I * 4)).cexp).mul_const ((1 / 2 : ℝ) : ℂ)
  have hd_ext : HasDerivAt parExt _ R₀ :=
    (hcexp.mul hd_int).congr_of_eventuallyEq (Eventually.of_forall fun R ↦ by
      dsimp only [parExt, G, Pi.mul_apply]
      rw [integral_loopInterval_eq (parIntegrand R)])
  exact hd_ext.differentiableAt.differentiableWithinAt

private lemma parQ_sqrt_im_pos {Q : ℂ} (hQim : 0 < Q.im) :
    0 < (Q ^ ((2 : ℂ)⁻¹)).im ∧ (Q.re ≤ 0 → ‖Q‖ ≤ 2 * (Q ^ ((2 : ℂ)⁻¹)).im ^ 2) := by
  have hQsp : Q ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hQim.ne')
  have hQne : Q ≠ 0 := Complex.slitPlane_ne_zero hQsp
  have hsin : 0 < Real.sin Q.arg := by
    rw [Complex.sin_arg]; exact div_pos hQim (norm_pos_iff.mpr hQne)
  have harg0 : 0 < Q.arg := by
    by_contra hle
    push Not at hle
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg Q).le]
  have hargπ : Q.arg < Real.pi :=
    (Complex.arg_le_pi Q).lt_of_ne (Complex.slitPlane_arg_ne_pi hQsp)
  have him : 0 < (Q ^ ((2 : ℂ)⁻¹)).im := by
    rw [show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.cpow_ofReal_im]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hQne) _)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  refine ⟨him, fun hQre ↦ ?_⟩
  set S := Q ^ ((2 : ℂ)⁻¹)
  have hsq : S ^ 2 = Q := by
    dsimp [S]; rw [show ((2 : ℂ)⁻¹) = (((2 : ℕ) : ℂ)⁻¹) by norm_num]
    exact Complex.cpow_nat_inv_pow Q two_ne_zero
  have hnorm_sq : ‖Q‖ = S.re ^ 2 + S.im ^ 2 := by
    rw [← hsq, norm_pow, Complex.sq_norm, Complex.normSq_apply]; ring
  have hre_sq : Q.re = S.re ^ 2 - S.im ^ 2 := by
    rw [← hsq, sq, Complex.mul_re]; ring
  linarith [sq_nonneg S.re]

private lemma parExt_blowup (M : ℝ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 / 16 ∧ M < ‖parExt ((x : ℂ) + 2 * Complex.I)‖ := by
  let K : ℝ := max 2 (4 * (max 0 M + 17 * Real.pi + 1))
  let x : ℝ := (Real.exp (-K) / 2) ^ 2
  have hexp2 : Real.exp (-K) ≤ 1 / 2 := by
    have h3 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hK2 : (2 : ℝ) ≤ K := le_max_left _ _
    have h1 : Real.exp (-K) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h13 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) h3.le).trans_eq (one_div _).symm
    linarith
  have hx_pos : 0 < x := by positivity
  have h2sq : 2 * Real.sqrt x = Real.exp (-K) := by
    dsimp [x]; rw [Real.sqrt_sq (by positivity)]; ring
  have h2sq_lt : 2 * Real.sqrt x ≤ 1 / 2 := h2sq.symm ▸ hexp2
  have hx_le : x ≤ 1 / 16 := by
    have h4x : (2 * Real.sqrt x) ^ 2 ≤ (1 / 2) ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg x]) h2sq_lt
    nlinarith [Real.sq_sqrt hx_pos.le]
  refine ⟨x, hx_pos, hx_le, ?_⟩
  let R : ℂ := (x : ℂ) + 2 * Complex.I
  let S : ℝ → ℂ := fun t ↦ (parQ R t) ^ ((2 : ℂ)⁻¹)
  have hQ_parts : ∀ t : ℝ,
      (parQ R t).re = x ^ 2 - 2 - 2 * Real.cos t ∧ (parQ R t).im = 4 * x := fun t ↦ by
    simp only [parQ, R, Complex.add_re, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_im, Complex.ofReal_im, add_zero, sq, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    constructor <;> ring
  have hSim_pos : ∀ t : ℝ, 0 < (S t).im := fun t ↦
    (parQ_sqrt_im_pos (by rw [(hQ_parts t).2]; positivity)).1
  have hS_ne : ∀ t : ℝ, S t ≠ 0 := fun t h ↦
    absurd (by simp [h] : (S t).im = 0) (hSim_pos t).ne'
  have hQ_cont : Continuous (parQ R) :=
    continuous_const.add (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.mul Real.continuous_cos)))
  have hS_cont : Continuous S :=
    hQ_cont.cpow continuous_const fun t ↦ parQ_mem_slitPlane (by simp [R, hx_pos]) t
  have hIrem_cont : Continuous (fun t : ℝ ↦
      ((Real.cos t : ℝ) : ℂ) * ((Complex.exp (Complex.I * 4 * S t) - 1) / S t)) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).mul
      (((Complex.continuous_exp.comp (continuous_const.mul hS_cont)).sub continuous_const).div
        hS_cont hS_ne)
  have hIsing_cont : Continuous (fun t : ℝ ↦ ((Real.cos t : ℝ) : ℂ) * (S t)⁻¹) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).mul (hS_cont.inv₀ hS_ne)
  let I_rem : ℂ := ∫ t in (0 : ℝ)..(2 * Real.pi),
    ((Real.cos t : ℝ) : ℂ) * ((Complex.exp (Complex.I * 4 * S t) - 1) / S t)
  let I_sing : ℂ := ∫ t in (0 : ℝ)..(2 * Real.pi), ((Real.cos t : ℝ) : ℂ) * (S t)⁻¹
  have hsplit : (∫ t in (0 : ℝ)..(2 * Real.pi), parIntegrand R t) = I_rem + I_sing := by
    rw [← intervalIntegral.integral_add (hIrem_cont.intervalIntegrable _ _)
      (hIsing_cont.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [parIntegrand, S]; field_simp [hS_ne t]; ring
  have hrem_bd : ‖I_rem‖ ≤ 16 * Real.pi := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8) fun t _ ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg (by positivity)]; ring)
    have hE1 : ‖Complex.exp (Complex.I * 4 * S t)‖ ≤ 1 := by
      rw [Complex.norm_exp,
        show (Complex.I * 4 * S t).re = -4 * (S t).im by simp [Complex.mul_re],
        Real.exp_le_one_iff]
      linarith [hSim_pos t]
    have hfrac : ‖(Complex.exp (Complex.I * 4 * S t) - 1) / S t‖ ≤ 8 := by
      rw [norm_div]
      by_cases h4 : 4 * ‖S t‖ ≤ 1
      · have harg : ‖Complex.I * 4 * S t‖ ≤ 1 := by
          simpa [norm_mul, Complex.norm_I] using h4
        calc ‖Complex.exp (Complex.I * 4 * S t) - 1‖ / ‖S t‖
            ≤ (2 * ‖Complex.I * 4 * S t‖) / ‖S t‖ :=
              div_le_div_of_nonneg_right (Complex.norm_exp_sub_one_le harg) (norm_nonneg _)
          _ = 8 := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat]
              field_simp [(norm_pos_iff.mpr (hS_ne t)).ne']
              norm_num
      · push Not at h4
        have hnum : ‖Complex.exp (Complex.I * 4 * S t) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by norm_num; linarith)
        calc ‖Complex.exp (Complex.I * 4 * S t) - 1‖ / ‖S t‖
            ≤ 2 / ‖S t‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
          _ ≤ 8 := by rw [div_le_iff₀ (norm_pos_iff.mpr (hS_ne t))]; linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.cos t| * ‖(Complex.exp (Complex.I * 4 * S t) - 1) / S t‖
        ≤ 1 * 8 := mul_le_mul (Real.abs_cos_le_one t) hfrac (norm_nonneg _) zero_le_one
      _ = 8 := one_mul 8
  let g : ℝ → ℝ := fun t ↦ (((Real.cos t : ℝ) : ℂ) * (S t)⁻¹).im
  have hg_eq : ∀ t : ℝ, g t = Real.cos t * (-(S t).im / Complex.normSq (S t)) := fun t ↦ by
    dsimp only [g]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_im]
    ring
  have hg_cont : Continuous g := Complex.continuous_im.comp hIsing_cont
  have hIsing_im : I_sing.im = ∫ t in (0 : ℝ)..(2 * Real.pi), g t :=
    (Complex.imCLM.intervalIntegral_comp_comm (hIsing_cont.intervalIntegrable _ _)).symm
  have hg_split : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
      (∫ t in (0 : ℝ)..(Real.pi / 2), g t) +
      (∫ t in (Real.pi / 2)..(3 * Real.pi / 2), g t) +
      (∫ t in (3 * Real.pi / 2)..(2 * Real.pi), g t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (0 : ℝ) (Real.pi / 2))
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) (2 * Real.pi))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
      (hg_cont.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi))
    linarith
  have hQ_ge1 : ∀ t : ℝ, 0 ≤ Real.cos t → 1 ≤ ‖S t‖ := fun t hcos ↦ by
    have hre1 : (parQ R t).re ≤ -1 := by
      have hx1 : x ^ 2 ≤ 1 := by nlinarith
      linarith [(hQ_parts t).1]
    have hQ1 : 1 ≤ ‖parQ R t‖ := by
      calc (1 : ℝ) ≤ |(parQ R t).re| := by rw [abs_of_nonpos (by linarith)]; linarith
        _ ≤ ‖parQ R t‖ := Complex.abs_re_le_norm _
    have hsq : S t ^ 2 = parQ R t := by
      dsimp [S]; rw [show ((2 : ℂ)⁻¹) = (((2 : ℕ) : ℂ)⁻¹) by norm_num]
      exact Complex.cpow_nat_inv_pow _ two_ne_zero
    have hnorm2 : 1 ≤ ‖S t‖ ^ 2 := by simpa [← norm_pow, hsq] using hQ1
    nlinarith [norm_nonneg (S t)]
  have hg_ge_neg1 : ∀ t : ℝ, 0 ≤ Real.cos t → -1 ≤ g t := fun t hcos ↦ by
    have hnorm1 : ‖((Real.cos t : ℝ) : ℂ) * (S t)⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      calc |Real.cos t| * ‖S t‖⁻¹ ≤ 1 * 1⁻¹ :=
            mul_le_mul (Real.abs_cos_le_one t) (inv_anti₀ zero_lt_one (hQ_ge1 t hcos))
              (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
        _ = 1 := by norm_num
    exact (abs_le.mp ((Complex.abs_im_le_norm _).trans hnorm1)).1
  have hint1 : -(Real.pi / 2) ≤ ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    calc -(Real.pi / 2) = ∫ _ in (0 : ℝ)..(Real.pi / 2), (-1 : ℝ) := by
          simp [intervalIntegral.integral_const]
      _ ≤ ∫ t in (0 : ℝ)..(Real.pi / 2), g t :=
          intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
            (hg_cont.intervalIntegrable _ _) fun t ht ↦
              hg_ge_neg1 t (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
  have hint3 : -(Real.pi / 2) ≤ ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), g t := by
    calc -(Real.pi / 2) = ∫ _ in (3 * Real.pi / 2)..(2 * Real.pi), (-1 : ℝ) := by
          simp [intervalIntegral.integral_const]; ring
      _ ≤ ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), g t :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) intervalIntegrable_const
            (hg_cont.intervalIntegrable _ _) fun t ht ↦ by
              have hcos : 0 ≤ Real.cos t := by
                rw [← Real.cos_sub_two_pi t]
                exact Real.cos_nonneg_of_mem_Icc
                  ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
              exact hg_ge_neg1 t hcos
  have hg_nonneg_mid : ∀ t ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2), 0 ≤ g t := fun t ht ↦ by
    rw [hg_eq]
    have hcos : Real.cos t ≤ 0 := by
      have h1 : t - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hcos_eq : Real.cos t = -Real.cos (t - Real.pi) := by
        rw [← Real.cos_add_pi (t - Real.pi), sub_add_cancel]
      rw [hcos_eq]
      linarith [Real.cos_nonneg_of_mem_Icc h1]
    have him_neg : -(S t).im / Complex.normSq (S t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hSim_pos t).le) (Complex.normSq_nonneg _)
    exact mul_nonneg_of_nonpos_of_nonpos hcos him_neg
  have hmid_mono : (∫ t in (Real.pi + 2 * Real.sqrt x)..(Real.pi + 1), g t) ≤
      ∫ t in (Real.pi / 2)..(3 * Real.pi / 2), g t :=
    intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos, Real.sqrt_nonneg x])
      (by linarith) (by linarith [Real.two_le_pi])
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        hg_nonneg_mid t (Set.Ioc_subset_Icc_self ht))
      (hg_cont.intervalIntegrable _ _)
  have hsub_int : ∫ u in (2 * Real.sqrt x)..1, (4 * u)⁻¹ ≤
      ∫ t in (Real.pi + 2 * Real.sqrt x)..(Real.pi + 1), g t := by
    rw [add_comm Real.pi (2 * Real.sqrt x), add_comm Real.pi 1,
      ← intervalIntegral.integral_comp_add_right g Real.pi]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuousOn_const.mul continuousOn_id).inv₀ (fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith [h2sq_lt])] at hu
        have h2x : 0 < 2 * Real.sqrt x := by positivity
        dsimp only [Pi.mul_apply, id_eq]
        exact mul_ne_zero (by norm_num) (by linarith [hu.1]))).intervalIntegrable
      ((hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _) fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    have hu_le : u ≤ 1 := hu.2
    have h4x : 4 * x ≤ u ^ 2 := by
      have : (2 * Real.sqrt x) ^ 2 ≤ u ^ 2 :=
        sq_le_sq' (by linarith [hu_pos, Real.sqrt_nonneg x]) hu.1
      nlinarith [Real.sq_sqrt hx_pos.le]
    have hsin_lo : u / Real.pi ≤ Real.sin (u / 2) := by
      have hle := Real.mul_le_sin (half_pos hu_pos).le (by linarith [Real.two_le_pi])
      have heq : 2 / Real.pi * (u / 2) = u / Real.pi := by ring
      linarith
    have hsin_hi : Real.sin (u / 2) ≤ u / 2 := Real.sin_le (half_pos hu_pos).le
    have hcos_eq : Real.cos (u + Real.pi) = -Real.cos u := Real.cos_add_pi u
    have hQ_re_eq : (parQ R (u + Real.pi)).re = x ^ 2 - 4 * Real.sin (u / 2) ^ 2 := by
      have hcos_half : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (u / 2)
        rw [show 2 * (u / 2) = u by ring] at h2
        linear_combination h2 + 2 * Real.cos_sq_add_sin_sq (u / 2)
      rw [(hQ_parts (u + Real.pi)).1, hcos_eq, hcos_half]
      ring
    have hQ_re_nonpos : (parQ R (u + Real.pi)).re ≤ 0 := by
      rw [hQ_re_eq]
      have hsq_sin : (u / Real.pi) ^ 2 ≤ Real.sin (u / 2) ^ 2 :=
        sq_le_sq' (by linarith [div_nonneg hu_pos.le Real.pi_pos.le]) hsin_lo
      have hx_sq : x ^ 2 ≤ u ^ 2 / 64 := by nlinarith
      have hpi2 : Real.pi ^ 2 < 64 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have h4_pi : u ^ 2 / 64 ≤ 4 * (u / Real.pi) ^ 2 := by
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (sq_pos_of_pos Real.pi_pos)]
        nlinarith [sq_nonneg u]
      linarith
    have hQ_norm_le : ‖parQ R (u + Real.pi)‖ ≤ 2 * u ^ 2 := by
      have habs_re : |(parQ R (u + Real.pi)).re| ≤ u ^ 2 := by
        rw [abs_of_nonpos hQ_re_nonpos, hQ_re_eq]
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have hsin2 : 4 * Real.sin (u / 2) ^ 2 ≤ u ^ 2 := by
          have hsin_nn : 0 ≤ Real.sin (u / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (half_pos hu_pos).le (by linarith [Real.two_le_pi])
          have : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := sq_le_sq' (by linarith) hsin_hi
          linarith
        linarith
      have hre2 : (parQ R (u + Real.pi)).re ^ 2 ≤ (u ^ 2) ^ 2 := by
        simpa [sq_abs] using
          sq_le_sq' (by linarith [abs_nonneg (parQ R (u + Real.pi)).re]) habs_re
      have him2 : (parQ R (u + Real.pi)).im ^ 2 ≤ (u ^ 2) ^ 2 := by
        rw [(hQ_parts (u + Real.pi)).2]
        exact sq_le_sq' (by linarith) h4x
      have hnorm2 : ‖parQ R (u + Real.pi)‖ ^ 2 ≤ (2 * u ^ 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      exact le_of_sq_le_sq hnorm2 (by positivity)
    have h2S : ‖parQ R (u + Real.pi)‖ ≤ 2 * (S (u + Real.pi)).im ^ 2 :=
      (parQ_sqrt_im_pos (by rw [(hQ_parts _).2]; positivity)).2 hQ_re_nonpos
    have hsqS : S (u + Real.pi) ^ 2 = parQ R (u + Real.pi) := by
      dsimp [S]; rw [show ((2 : ℂ)⁻¹) = (((2 : ℕ) : ℂ)⁻¹) by norm_num]
      exact Complex.cpow_nat_inv_pow _ two_ne_zero
    have hnormSq_eq : Complex.normSq (S (u + Real.pi)) = ‖parQ R (u + Real.pi)‖ := by
      rw [Complex.normSq_eq_norm_sq, ← norm_pow, hsqS]
    have hratio : 1 / (2 * u) ≤ (S (u + Real.pi)).im / Complex.normSq (S (u + Real.pi)) := by
      rw [hnormSq_eq]
      have hQpos : 0 < ‖parQ R (u + Real.pi)‖ :=
        norm_pos_iff.mpr (Complex.slitPlane_ne_zero (parQ_mem_slitPlane (by simp [R, hx_pos]) _))
      have hsq_le : (1 / (2 * u)) ^ 2 ≤ ((S (u + Real.pi)).im / ‖parQ R (u + Real.pi)‖) ^ 2 := by
        rw [div_pow, div_pow, one_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
        calc (1 : ℝ) / (4 * u ^ 2)
            ≤ 1 / (2 * ‖parQ R (u + Real.pi)‖) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = ‖parQ R (u + Real.pi)‖ / (2 * ‖parQ R (u + Real.pi)‖ ^ 2) := by
              field_simp [hQpos.ne']
          _ ≤ (S (u + Real.pi)).im ^ 2 / ‖parQ R (u + Real.pi)‖ ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact le_of_sq_le_sq hsq_le (div_nonneg (hSim_pos _).le hQpos.le)
    have hcos_u : 1 / 2 ≤ Real.cos u := by
      have hpi3 : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hu_mem : u ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨hu_pos.le, by linarith [Real.pi_gt_three, hu_le]⟩
      have hle := Real.strictAntiOn_cos.antitoneOn hu_mem hpi3
        (by linarith [Real.pi_gt_three, hu_le])
      simpa [Real.cos_pi_div_three] using hle
    rw [hg_eq, hcos_eq]
    calc (4 * u)⁻¹ = (1 / 2) * (1 / (2 * u)) := by ring
      _ ≤ Real.cos u * ((S (u + Real.pi)).im / Complex.normSq (S (u + Real.pi))) :=
          mul_le_mul hcos_u hratio (by positivity) (by linarith)
      _ = -Real.cos u * (-(S (u + Real.pi)).im / Complex.normSq (S (u + Real.pi))) := by ring
  have hlog : ∫ u in (2 * Real.sqrt x)..1, (4 * u)⁻¹ = -(1 / 4) * Real.log (2 * Real.sqrt x) := by
    rw [show (fun u : ℝ ↦ (4 * u)⁻¹) = fun u ↦ (4⁻¹ : ℝ) * u⁻¹ by ext u; ring,
      intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) zero_lt_one,
      Real.log_div one_ne_zero (by positivity), Real.log_one]
    ring
  have hlog_ge : max 0 M + 17 * Real.pi + 1 ≤ -(1 / 4) * Real.log (2 * Real.sqrt x) := by
    rw [h2sq, Real.log_exp]
    have hK_ge : 4 * (max 0 M + 17 * Real.pi + 1) ≤ K := le_max_right _ _
    linarith
  have hpar_im : max 0 M + 1 ≤ (I_rem + I_sing).im := by
    have hIrem_im : -(16 * Real.pi) ≤ I_rem.im :=
      (abs_le.mp ((Complex.abs_im_le_norm I_rem).trans hrem_bd)).1
    rw [Complex.add_im, hIsing_im, hg_split]
    linarith [hint1, hint3, hmid_mono, hsub_int, hlog, hlog_ge]
  have hexp8 : 1 ≤ ‖Complex.exp (-Complex.I * 4 * R) * ((1 / 2 : ℝ) : ℂ)‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real,
      show (-Complex.I * 4 * R).re = 8 by simp [R, Complex.mul_re]; norm_num,
      Real.norm_of_nonneg (by positivity)]
    have h9 : (9 : ℝ) < Real.exp 8 := by
      linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)]
    linarith
  have hnorm_sum : max 0 M + 1 ≤ ‖I_rem + I_sing‖ :=
    hpar_im.trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
  rw [parExt, hsplit, norm_mul]
  calc M < max 0 M + 1 := by linarith [le_max_right (0 : ℝ) M]
    _ = 1 * (max 0 M + 1) := (one_mul _).symm
    _ ≤ ‖Complex.exp (-Complex.I * 4 * R) * ((1 / 2 : ℝ) : ℂ)‖ * ‖I_rem + I_sing‖ :=
        mul_le_mul hexp8 hnorm_sum (by positivity) (norm_nonneg _)

/-- Even for parallel circular loops (`a₁ = a₂ = 1`, `μ₀ = 1`) at `k = 4`, there is NO sequence
`c : ℕ → ℂ` whose `(k R)⁻¹` series sums to `exp (-i k R) * L₁₂^‖(R, 0, 0)` for all `R > 1 / 4`,
refuting the claimed universal `k R > 1` convergence range (`main.tex:185-189`). -/
theorem no_atkinsonWilcox_series_parallel_k4_to_one :
    ¬ ∃ c : ℕ → ℂ, ∀ R : ℝ, 1 / 4 < R →
      HasSum (fun n : ℕ ↦ c n / ((4 : ℂ) * (R : ℂ)) ^ (n + 1))
        (Complex.exp (-Complex.I * 4 * (R : ℂ)) *
          mutualInductanceParallel 1 4 1 1 (sphericalVec R 0 0)) := by
  rintro ⟨c, hc⟩
  let d : ℕ → ℂ
    | 0 => 0
    | m + 1 => c m / (4 : ℂ) ^ (m + 1)
  have hrad : ENNReal.ofReal 4 ≤ (FormalMultilinearSeries.ofScalars ℂ d).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ_lt : (ρ : ℝ) < 4 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp (by simpa using hρ)
    let r' : ℝ := ((ρ : ℝ) + 4) / 2
    have hr'_pos : 0 < r' := by positivity [ρ.2]
    have hR : 1 / 4 < r'⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ hr'_pos (by dsimp [r']; linarith)
    obtain ⟨M, hM⟩ := ((hc r'⁻¹ hR).summable.tendsto_atTop_zero.norm).bddAbove_range
    refine (FormalMultilinearSeries.ofScalars ℂ d).le_radius_of_bound (max 0 M) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    rcases n with _ | m
    · simp only [d, norm_zero, zero_mul]; exact le_max_left 0 M
    · have hm : ‖d (m + 1)‖ * r' ^ (m + 1) ≤ M := by
        refine (hM ⟨m, rfl⟩).trans_eq' ?_
        dsimp only [d]
        rw [mul_pow, ← div_div, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hr'_pos.le), inv_pow, div_inv_eq_mul]
      have hρ_le : (ρ : ℝ) ^ (m + 1) ≤ r' ^ (m + 1) :=
        pow_le_pow_left₀ ρ.2 (by dsimp [r']; linarith) _
      exact (mul_le_mul_of_nonneg_left hρ_le (norm_nonneg _)).trans (hm.trans (le_max_right 0 M))
  have hrad_pos : 0 < (FormalMultilinearSeries.ofScalars ℂ d).radius :=
    (ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hrad
  let g : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (E := ℂ) d
  have hg_ana : AnalyticOnNhd ℂ g (Metric.ball 0 4) :=
    ((FormalMultilinearSeries.ofScalars ℂ d).hasFPowerSeriesOnBall hrad_pos).analyticOnNhd.mono
      fun z hz ↦ by
        rw [Metric.mem_eball, edist_dist]
        exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
          (Metric.mem_ball.mp hz)).trans_le hrad
  have hg_real : ∀ R : ℝ, 1 / 4 < R → g ((R : ℂ)⁻¹) = parExt (R : ℂ) := by
    intro R hR
    rw [← parExt_eq_parallel R]
    have hsum_d : HasSum (fun m : ℕ ↦ d (m + 1) * ((R : ℂ)⁻¹) ^ (m + 1))
        (Complex.exp (-Complex.I * 4 * (R : ℂ)) *
          mutualInductanceParallel 1 4 1 1 (sphericalVec R 0 0)) := by
      refine (hc R hR).congr_fun fun m ↦ ?_
      dsimp only [d]; rw [mul_pow, inv_pow]; ring
    have hg_sum : HasSum (fun n : ℕ ↦ d n * ((R : ℂ)⁻¹) ^ n)
        (Complex.exp (-Complex.I * 4 * (R : ℂ)) *
          mutualInductanceParallel 1 4 1 1 (sphericalVec R 0 0)) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      simpa [d] using hsum_d
    rw [show g ((R : ℂ)⁻¹) = ∑' n : ℕ, d n • ((R : ℂ)⁻¹) ^ n from
      FormalMultilinearSeries.ofScalars_sum_eq d ((R : ℂ)⁻¹)]
    simpa [smul_eq_mul] using hg_sum.tsum_eq
  let A : Set ℂ := {R : ℂ | 0 < R.re ∧ (1 / 2 : ℝ) < R.im}
  let B : Set ℂ := {R : ℂ | (1 / 2 : ℝ) < R.re}
  have hA_conv : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    simp only [A, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
      add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    · constructor <;> nlinarith [hab, mul_pos ha_pos hx.1, mul_nonneg hb hy.1.le,
        mul_pos ha_pos (by linarith [hx.2] : 0 < x.im - 1 / 2),
        mul_nonneg hb (by linarith [hy.2] : 0 ≤ y.im - 1 / 2)]
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    simp only [B, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith [hy]
    · nlinarith [hab, mul_pos ha_pos (by linarith [hx] : 0 < x.re - 1 / 2),
        mul_nonneg hb (by linarith [hy] : 0 ≤ y.re - 1 / 2)]
  have hAB_pre : IsPreconnected (A ∪ B) :=
    IsPreconnected.union ((1 : ℂ) + Complex.I)
      (by simp only [A, Set.mem_ofPred_eq, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
          Complex.add_im, Complex.one_im, Complex.I_im, zero_add]; norm_num)
      (by simp only [B, Set.mem_ofPred_eq, Complex.add_re, Complex.one_re, Complex.I_re,
          add_zero]; norm_num)
      hA_conv.isPreconnected hB_conv.isPreconnected
  have hAB_re : A ∪ B ⊆ {R : ℂ | 0 < R.re} := by
    rintro R (hR | hR)
    · exact hR.1
    · dsimp only [B, Set.mem_ofPred_eq] at hR; exact lt_trans (by norm_num) hR
  have hAB_inv : ∀ R ∈ A ∪ B, R⁻¹ ∈ Metric.ball (0 : ℂ) 4 := fun R hR ↦ by
    have hR_half : (1 / 2 : ℝ) < ‖R‖ := by
      rcases hR with ⟨_, him⟩ | hre
      · exact him.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm R))
      · exact hre.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm R))
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    calc ‖R‖⁻¹ < (1 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hR_half
      _ = 2 := by norm_num
      _ < 4 := by norm_num
  have hg_inv_ana : AnalyticOnNhd ℂ (fun R ↦ g R⁻¹) (A ∪ B) := fun R hR ↦
    (hg_ana R⁻¹ (hAB_inv R hR)).comp
      (analyticAt_id.inv fun h0 ↦ by
        have hpos : 0 < R.re := hAB_re hR
        have hR0 : R = 0 := h0
        rw [hR0, Complex.zero_re] at hpos
        exact hpos.ne' rfl)
  have heqOn : Set.EqOn (fun R ↦ g R⁻¹) parExt (A ∪ B) := by
    refine hg_inv_ana.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_parExt.mono hAB_re) hAB_pre (Or.inr (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re))
      ?_
    let s : ℕ → ℂ := fun j ↦ ((1 + ((j + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
    have hts : Tendsto s atTop (𝓝 1) := by
      have h0 : Tendsto (fun j : ℕ ↦ (1 : ℝ) + ((j + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      simpa [s, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h0
    refine (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hts
      (Eventually.of_forall fun j ↦ ?_)).frequently (Filter.Eventually.frequently
      (Eventually.of_forall fun j ↦ hg_real (1 + ((j + 1 : ℕ) : ℝ)⁻¹) (by
        have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith)))
    intro h1
    have := congrArg Complex.re h1
    simp only [s, Complex.ofReal_re, Complex.one_re] at this
    have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hg_ana.continuousOn.mono fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]; linarith)
  obtain ⟨x, hx_pos, hx_le, hx_big⟩ := parExt_blowup M
  have hmemU : (x : ℂ) + 2 * Complex.I ∈ A ∪ B :=
    Or.inl ⟨by simp [hx_pos], by simp; norm_num⟩
  have hmemB : ((x : ℂ) + 2 * Complex.I)⁻¹ ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    have h2im : ((x : ℂ) + 2 * Complex.I).im = 2 := by simp
    have h2 : (2 : ℝ) ≤ ‖(x : ℂ) + 2 * Complex.I‖ := by
      rw [← h2im]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
  have hleM : ‖parExt ((x : ℂ) + 2 * Complex.I)‖ ≤ M := by
    rw [← heqOn hmemU]; exact hM _ hmemB
  linarith

end Papers.arxiv_2609_14322

end
