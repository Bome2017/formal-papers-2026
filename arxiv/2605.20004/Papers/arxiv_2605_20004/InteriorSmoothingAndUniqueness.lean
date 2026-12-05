module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Algebra
public import Papers.arxiv_2605_20004.InteriorSymbolCalculus
public import TauCeti.Analysis.Pseudodifferential.Composition.Classical
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Recovery
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Interior Right-Smoothing Operators and Cutoff-Exponential Symbol Uniqueness

Right-smoothing operators `IsRightSmoothingH0Op` on $H^0(\mathbb{R}^n; \mathbb{C})$, their
algebraic and weak-expectation closure properties, compact spatial support inheritance for
classical symbol expansions, and cutoff-exponential uniqueness of homogeneous symbol components
modulo right-smoothing operators in Lean with standard axioms for Cătălin I. Cârstea, *"A note
on several inverse problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `IsRightSmoothingH0Op`, `isRightSmoothingH0Op_iff`, `IsRightSmoothingH0Op.zero`, `.add`, `.neg`,
  `.sub`, `.smul`, `.comp_left`, `.comp_quantizeSobolev`,
  `isRightSmoothingH0Op_quantizeSobolev_of_isSmoothing`,
  `isRightSmoothingH0Op_of_uniform_weak_expectation_schwartz`,
  `isRightSmoothingH0Op_of_uniform_weak_expectation`.
* `hasCompactSpatialSupport_cutoffSymbol_term`, `hasCompactSpatialSupport_remainder`.
* `exists_norm_toBesselPotentialSpaceCLM_cutoffExponential_le`,
  `term_eq_zero_of_isRightSmoothingH0Op`, `isSmoothing_toSymbol_of_isRightSmoothingH0Op`,
  `term_eq_of_sub_isRightSmoothingH0Op`.

## Source correspondence

* `\label{sec:Green-potential}`,
  `\label{sec:conductivity-Green}`:
  closure under weak expectation and symbol uniqueness modulo smoothing operators.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Right-Smoothing Operators on `H⁰(ℝⁿ; ℂ)` -/

section RightSmoothing

/-- An operator `R : H⁰(ℝⁿ; ℂ) →L[ℂ] H⁰(ℝⁿ; ℂ)` is *right-smoothing* if for every `M : ℕ`, it
factors as `R = R_M ∘ I_{0,-M}` for a bounded operator `R_M : H^{-M}(ℝⁿ; ℂ) →L[ℂ] H⁰(ℝⁿ; ℂ)`. -/
def IsRightSmoothingH0Op {n : ℕ}
    (R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) : Prop :=
  ∀ M : ℕ, ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
    R = R_M ∘L BesselPotentialSpace.inclusion (by linarith : (-(M : ℝ)) ≤ 0)

/-- Characterization of `IsRightSmoothingH0Op` by continuous factorizations through `H^{-M}`. -/
theorem isRightSmoothingH0Op_iff {n : ℕ}
    (R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) :
    IsRightSmoothingH0Op R ↔
      ∀ M : ℕ, ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
        R = R_M ∘L BesselPotentialSpace.inclusion (by linarith : (-(M : ℝ)) ≤ 0) :=
  Iff.rfl

@[simp]
theorem IsRightSmoothingH0Op.zero {n : ℕ} :
    IsRightSmoothingH0Op (0 : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) :=
  fun _ ↦ ⟨0, by simp⟩

/-- Sum of right-smoothing operators on `H⁰`. -/
theorem IsRightSmoothingH0Op.add {n : ℕ}
    {R₁ R₂ : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (h₁ : IsRightSmoothingH0Op R₁) (h₂ : IsRightSmoothingH0Op R₂) :
    IsRightSmoothingH0Op (R₁ + R₂) := fun M ↦
  let ⟨A₁, h₁⟩ := h₁ M; let ⟨A₂, h₂⟩ := h₂ M; ⟨A₁ + A₂, by rw [h₁, h₂, add_comp]⟩

/-- Negation of a right-smoothing operator on `H⁰`. -/
theorem IsRightSmoothingH0Op.neg {n : ℕ}
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsRightSmoothingH0Op R) : IsRightSmoothingH0Op (-R) := fun M ↦
  let ⟨A, hA⟩ := hR M; ⟨-A, by rw [hA, ContinuousLinearMap.neg_comp]⟩

/-- Difference of right-smoothing operators on `H⁰`. -/
theorem IsRightSmoothingH0Op.sub {n : ℕ}
    {R₁ R₂ : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (h₁ : IsRightSmoothingH0Op R₁) (h₂ : IsRightSmoothingH0Op R₂) :
    IsRightSmoothingH0Op (R₁ - R₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Complex scalar multiple of a right-smoothing operator on `H⁰`. -/
theorem IsRightSmoothingH0Op.smul {n : ℕ} (c : ℂ)
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsRightSmoothingH0Op R) : IsRightSmoothingH0Op (c • R) := fun M ↦
  let ⟨A, hA⟩ := hR M; ⟨c • A, by rw [hA, ContinuousLinearMap.smul_comp]⟩

/-- Postcomposing a right-smoothing operator on `H⁰` with any bounded operator `H⁰ → H⁰` remains
right-smoothing. -/
theorem IsRightSmoothingH0Op.comp_left {n : ℕ}
    (T : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsRightSmoothingH0Op R) : IsRightSmoothingH0Op (T ∘L R) := fun M ↦
  let ⟨A, hA⟩ := hR M; ⟨T ∘L A, by rw [hA, ContinuousLinearMap.comp_assoc]⟩

/-- Precomposing a right-smoothing operator on `H⁰` with the `H⁰` quantization of a compactly
spatially supported symbol of nonpositive order `m ≤ 0` preserves `IsRightSmoothingH0Op`. -/
theorem IsRightSmoothingH0Op.comp_quantizeSobolev {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsRightSmoothingH0Op R) (a : Symbol n ℂ ℂ m) (ha : a.HasCompactSpatialSupport) :
    IsRightSmoothingH0Op
      (R ∘L (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        a.quantizeSobolev ha 0)) := fun M ↦ by
  obtain ⟨R_M, hR_M⟩ := hR M
  refine ⟨R_M ∘L BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ -(M : ℝ) - m) ∘L
    a.quantizeSobolev ha (-(M : ℝ)), ?_⟩
  ext u : 1; rw [hR_M]; simp only [ContinuousLinearMap.comp_apply]
  rw [BesselPotentialSpace.inclusion_inclusion, ← BesselPotentialSpace.inclusion_inclusion
    (by linarith : -(M : ℝ) - m ≤ 0 - m) (by linarith : -(M : ℝ) ≤ -(M : ℝ) - m)]
  congr 2
  simpa only [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (Symbol.inclusion_comp_quantizeSobolev ha (by linarith : -(M : ℝ) ≤ 0)) u

/-- The `H⁰` quantization of a compactly spatially supported smoothing symbol of nonpositive order
`m ≤ 0` is right-smoothing on `H⁰`. -/
theorem isRightSmoothingH0Op_quantizeSobolev_of_isSmoothing {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    (r : Symbol n ℂ ℂ m) (hr_sm : r.IsSmoothing) (hr_supp : r.HasCompactSpatialSupport) :
    IsRightSmoothingH0Op
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        r.quantizeSobolev hr_supp 0) := fun M ↦ by
  obtain ⟨r', hr'⟩ := Symbol.isSmoothing_iff.1 hr_sm (-(M : ℝ))
  have hr'_supp : r'.HasCompactSpatialSupport := hr_supp.of_coefficient_eq hr'
  refine ⟨BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ -(M : ℝ) - -(M : ℝ)) ∘L
    r'.quantizeSobolev hr'_supp (-(M : ℝ)),
    BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
      BesselPotentialSpace.ext ?_⟩
  ext φ
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, hr']

/-- **Uniform weak expectations preserve right-smoothing** (Schwartz-test form): if `RBar` is
represented weakly on Schwartz functions as the `μ`-integral of a measurable family `R x` whose
factors `H^{-M} → H⁰` have `μ`-a.e. uniformly bounded norms for each `M`, then `RBar` is
right-smoothing on `H⁰`. -/
theorem isRightSmoothingH0Op_of_uniform_weak_expectation_schwartz {n : ℕ}
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (R : 𝒳 → H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (RBar : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hExp : ∀ φ ψ : 𝓢(CoordinateSpace n, ℂ),
      Integrable (fun x ↦ inner ℂ (R x (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ)) μ ∧
      inner ℂ (RBar (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ) =
        ∫ x, inner ℂ (R x (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ) ∂μ)
    (hUnif : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ,
      ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
        R x = R_M ∘L BesselPotentialSpace.inclusion (by linarith : (-(M : ℝ)) ≤ 0) ∧
          ‖R_M‖ ≤ C) :
    IsRightSmoothingH0Op RBar := fun M ↦ by
  obtain ⟨C, hC0, hC⟩ := hUnif M
  let K : ℝ := μ.real Set.univ * C
  let ι₀ := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) 0 2
  let ιM := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) (-(M : ℝ)) 2
  have hbound : ∀ φ : 𝓢(CoordinateSpace n, ℂ), ‖RBar (ι₀ φ)‖ ≤ K * ‖ιM φ‖ := fun φ ↦ by
    set u := RBar (ι₀ φ)
    have hdense : ∀ y : H^{0}(CoordinateSpace n, ℂ), ‖inner ℂ u y‖ ≤ K * ‖ιM φ‖ * ‖y‖ :=
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ)
        (p := 2) 0 ENNReal.ofNat_ne_top).induction (by
          rintro _ ⟨ψ, rfl⟩
          obtain ⟨hInt, hEq⟩ := hExp φ ψ; rw [hEq]
          refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hInt.norm
            (integrable_const (C * ‖ιM φ‖ * ‖ι₀ ψ‖)) ?_).trans_eq
            (by rw [integral_const, smul_eq_mul]; dsimp [K]; ring))
          filter_upwards [hC] with x ⟨R_M, hR_M, hR_M_norm⟩
          refine (norm_inner_le_norm _ _).trans ?_
          rw [hR_M, ContinuousLinearMap.comp_apply,
            BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
          gcongr
          exact (R_M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR_M_norm (norm_nonneg _)))
        (isClosed_le (continuous_const.inner continuous_id).norm (by fun_prop))
    have hself : ‖u‖ * ‖u‖ ≤ K * ‖ιM φ‖ * ‖u‖ := by
      simpa [inner_self_eq_norm_sq_to_K, sq] using hdense u
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
    · exact hu0 ▸ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hC0) (norm_nonneg _)
    · exact le_of_mul_le_mul_right hself hupos
  refine ⟨(RBar.toLinearMap.comp ι₀.toLinearMap).extendOfNorm ιM.toLinearMap,
    BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
  exact (LinearMap.extendOfNorm_eq (f := RBar.toLinearMap.comp ι₀.toLinearMap)
    (e := ιM.toLinearMap) (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (-(M : ℝ))
      ENNReal.ofNat_ne_top) ⟨K, hbound⟩ φ).symm

/-- **Uniform weak expectations preserve right-smoothing** on `H⁰`. -/
theorem isRightSmoothingH0Op_of_uniform_weak_expectation {n : ℕ}
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (R : 𝒳 → H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (RBar : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hExp : ∀ u v : H^{0}(CoordinateSpace n, ℂ),
      Integrable (fun x ↦ inner ℂ (R x u) v) μ ∧ inner ℂ (RBar u) v = ∫ x, inner ℂ (R x u) v ∂μ)
    (hUnif : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ,
      ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
        R x = R_M ∘L BesselPotentialSpace.inclusion (by linarith : (-(M : ℝ)) ≤ 0) ∧ ‖R_M‖ ≤ C) :
    IsRightSmoothingH0Op RBar :=
  isRightSmoothingH0Op_of_uniform_weak_expectation_schwartz R RBar (fun _ _ ↦ hExp _ _) hUnif

end RightSmoothing

/-! ### 2. Compact Spatial Support of Classical Terms and Remainders -/

section ClassicalSupport

private lemma term_coefficient_eq_zero_of_toSymbol_coefficient_eq_zero {n : ℕ}
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {m : ℝ} (a : ClassicalSymbol n V W m) {y : CoordinateSpace n}
    (hy : ∀ ξ, a.toSymbol.coefficient (y, ξ) = 0) (j : ℕ) (ξ : CoordinateSpace n) :
    (a.term j).coefficient (y, ξ) = 0 := by
  induction j using Nat.strong_induction_on generalizing ξ with
  | _ j ih =>
    rcases eq_or_ne ξ 0 with rfl | hξ; · simp
    rw [← norm_le_zero_iff]
    set χ : FrequencyCutoff (CoordinateSpace n) := default
    obtain ⟨C, hC0, hC⟩ := (a.remainder χ (j + 1)).exists_bound {y} isCompact_singleton [] []
    have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    set D := C * 2 ^ (|m - (j + 1 : ℕ)| / 2) * ‖ξ‖ ^ (m - (j + 1 : ℕ))
    refine ge_of_tendsto (by simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul D) ?_
    filter_upwards [eventually_ge_atTop (2 / ‖ξ‖), eventually_gt_atTop 0] with t ht ht0
    have htξ : 2 ≤ ‖t • ξ‖ := by
      rwa [norm_smul, Real.norm_of_nonneg ht0.le, ← div_le_iff₀ hξ0]
    have hrem :
        (a.remainder χ (j + 1)).coefficient (y, t • ξ) = -(a.term j).coefficient (y, t • ξ) := by
      simp only [ClassicalSymbol.coefficient_remainder, Finset.sum_range_succ, hy (t • ξ),
        χ.apply_eq_one_of_two_le_norm htξ, one_smul, Finset.sum_eq_zero fun i hi ↦
          ih i (Finset.mem_range.1 hi) (t • ξ), zero_add, zero_sub]
    have h := hC y rfl (t • ξ)
    rw [mixedDeriv_nil_nil, hrem, norm_neg, HomogeneousSymbol.norm_homogeneous _ y ξ ht0] at h
    have hw := one_add_norm_sq_rpow_le_norm_rpow (by linarith : 1 ≤ ‖t • ξ‖) (m - (j + 1 : ℕ))
    simp only [List.length_nil, Nat.cast_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht0.le,
      Real.mul_rpow ht0.le hξ0.le] at h hw
    refine le_of_mul_le_mul_left ((h.trans (mul_le_mul_of_nonneg_left hw hC0)).trans_eq ?_)
      (Real.rpow_pos_of_pos ht0 (m - j))
    rw [show t ^ (m - (j + 1 : ℕ)) = t ^ (m - (j : ℝ)) * t ^ (-1 : ℝ) from by
      rw [← Real.rpow_add ht0]; congr 1; push_cast; ring]
    dsimp only [D]; ring

/-- Every cut-off homogeneous term `χ(ξ) a_{m-j}(x, ξ)` of a classical symbol with compact
spatial support also has compact spatial support. -/
theorem hasCompactSpatialSupport_cutoffSymbol_term {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m : ℝ} {a : ClassicalSymbol n V W m} (ha : a.toSymbol.HasCompactSpatialSupport)
    (χ : FrequencyCutoff (CoordinateSpace n)) (j : ℕ) :
    (HomogeneousSymbol.cutoffSymbol χ (a.term j)).HasCompactSpatialSupport :=
  let ⟨K, hK, hKa⟩ := Symbol.hasCompactSpatialSupport_iff.mp ha
  Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by
    rw [HomogeneousSymbol.coefficient_cutoffSymbol,
      term_coefficient_eq_zero_of_toSymbol_coefficient_eq_zero a (hKa x hx) j ξ, smul_zero]⟩

/-- Every classical asymptotic remainder `a.remainder χ N` of a classical symbol with compact
spatial support also has compact spatial support. -/
theorem hasCompactSpatialSupport_remainder {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m : ℝ} {a : ClassicalSymbol n V W m} (ha : a.toSymbol.HasCompactSpatialSupport)
    (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    (a.remainder χ N).HasCompactSpatialSupport :=
  let ⟨K, hK, hKa⟩ := Symbol.hasCompactSpatialSupport_iff.mp ha
  Symbol.hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ ↦ by
    rw [ClassicalSymbol.coefficient_remainder, hKa x hx ξ, zero_sub,
      Finset.sum_eq_zero fun k _ ↦ by
        rw [term_coefficient_eq_zero_of_toSymbol_coefficient_eq_zero a (hKa x hx) k ξ, smul_zero],
      neg_zero]⟩

end ClassicalSupport

/-! ### 3. Cutoff-Exponential Estimates and Symbol Uniqueness -/

section CutoffExponentialUniqueness

private lemma one_add_norm_add_sq_rpow_smul_le {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    {w₀ : CoordinateSpace n} (hw₀ : w₀ ≠ 0) {t : ℝ} (ht : 0 < t) (y : CoordinateSpace n) :
    (1 + ‖t • w₀ + y‖ ^ 2) ^ (d / 2) ≤
      2 ^ (|d| / 2) * ‖w₀‖ ^ d * t ^ d * (1 + ‖y‖ ^ 2) ^ (|d| / 2) := by
  have hw_pos : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  have htw_pos : 0 < ‖t • w₀‖ := norm_pos_iff.2 (smul_ne_zero ht.ne' hw₀)
  have htw : (1 + ‖t • w₀‖ ^ 2) ^ (d / 2) ≤ ‖w₀‖ ^ d * t ^ d := by
    refine (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos htw_pos)
      (le_add_of_nonneg_left zero_le_one) (by linarith)).trans_eq ?_
    rw [← Real.rpow_natCast ‖t • w₀‖ 2, ← Real.rpow_mul htw_pos.le,
      show (2 : ℕ) * (d / 2) = d by push_cast; ring, norm_smul,
      Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le hw_pos.le, mul_comm]
  refine ((one_add_norm_add_sq_rpow_le_mul d (t • w₀) y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htw
      (Real.rpow_nonneg zero_le_two _))
      (Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _))).trans_eq (by ring)

/-- High-frequency `H^{-M}` decay of the cutoff exponential `y ↦ exp(i ⟪y, t • ξ₀⟫) φ(y)`: for
`ξ₀ ≠ 0` and `t > 0`, `‖φ.cutoffExponential 1 (t • ξ₀) 1‖_{H^{-M}} ≤ C * t^{-M}`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_cutoffExponential_le {n : ℕ}
    (φ : 𝓢(CoordinateSpace n, ℂ)) {ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2
          (φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ))‖ ≤
        C * t ^ (-(M : ℝ)) := by
  let w₀ : CoordinateSpace n := (2 * π)⁻¹ • ξ₀
  have hw₀ : w₀ ≠ 0 := smul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') hξ₀
  let C₀ : ℝ := 2 ^ ((M : ℝ) / 2) * ‖w₀‖ ^ (-(M : ℝ))
  have hC₀ : 0 ≤ C₀ :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨C₀ * ‖SchwartzMap.toBesselPotentialSpaceCLM (M : ℝ) 2 φ‖,
    mul_nonneg hC₀ (norm_nonneg _), fun t ht ↦ ?_⟩
  let u_t := φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ); let c : CoordinateSpace n := t • w₀
  have hFour : ∀ η : CoordinateSpace n, 𝓕 u_t (η + c) = 𝓕 φ η := fun η ↦ by
    rw [SchwartzMap.fourier_cutoffExponential φ one_ne_zero (t • ξ₀) (1 : ℂ) (η + c),
      show c = (2 * π)⁻¹ • (t • ξ₀) by simp [c, w₀, smul_comm t], add_sub_cancel_right]; simp
  have hmeas := (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (-(M : ℝ)) u_t 2
    ).aestronglyMeasurable
  have hshift :
      eLpNorm (fun η ↦ (((1 + ‖η‖ ^ 2) ^ (-(M : ℝ) / 2) : ℝ) : ℂ) • 𝓕 u_t η) 2 volume =
        eLpNorm (fun η ↦ (((1 + ‖η + c‖ ^ 2) ^ (-(M : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ η) 2 volume := by
    simpa only [Function.comp_def, hFour] using
      (eLpNorm_comp_measurePreserving hmeas (measurePreserving_add_right volume c)).symm
  let g : CoordinateSpace n → ℂ := fun η ↦ (((1 + ‖η‖ ^ 2) ^ ((M : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ η
  have hmono :
      eLpNorm (fun η ↦ (((1 + ‖η + c‖ ^ 2) ^ (-(M : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ η) 2 volume ≤
        ENNReal.ofReal (C₀ * t ^ (-(M : ℝ))) * eLpNorm g 2 volume := by
    have hmeas' : AEStronglyMeasurable
        (fun η ↦ (((1 + ‖η + c‖ ^ 2) ^ (-(M : ℝ) / 2) : ℝ) : ℂ) • 𝓕 φ η) volume :=
      (hmeas.comp_measurePreserving (measurePreserving_add_right volume c)).congr
        (.of_forall fun η ↦ by simp [hFour])
    have hle := eLpNorm_mono_eNorm (p := 2) (g := ((C₀ * t ^ (-(M : ℝ)) : ℝ) : ℂ) • g)
      hmeas' fun η ↦ by
      rw [eNorm_le_iff_norm_le]
      have hp := one_add_norm_add_sq_rpow_smul_le (neg_nonpos.2 (Nat.cast_nonneg M)) hw₀ ht η
      rw [add_comm c η, abs_neg, Nat.abs_cast] at hp
      simp only [g, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _),
        Real.norm_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg ht.le _))]
      exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
    rwa [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg ht.le _))] at hle
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, hshift,
    SchwartzMap.norm_toBesselPotentialSpaceCLM, mul_assoc]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (M : ℝ) φ 2).eLpNorm_ne_top)
    hmono).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC₀ (Real.rpow_nonneg ht.le _)),
    mul_assoc, mul_comm (t ^ (-(M : ℝ)))]

private lemma norm_toBesselPotentialSpaceCLM_zero_cutoffExponential_le {n : ℕ}
    (χ₀ : 𝓢(CoordinateSpace n, ℂ)) (ξ : CoordinateSpace n) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (χ₀.cutoffExponential 1 ξ (1 : ℂ))‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ₀‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero, SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
  refine ENNReal.toReal_mono (χ₀.memLp 2 volume).eLpNorm_ne_top (eLpNorm_mono_eNorm
    (χ₀.cutoffExponential 1 ξ (1 : ℂ)).continuous.aestronglyMeasurable fun x ↦ ?_)
  rw [eNorm_le_iff_norm_le, SchwartzMap.cutoffExponential_apply χ₀ one_ne_zero ξ (1 : ℂ) x,
    one_smul, smul_eq_mul, mul_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma toLp_inclusion_quantizeSobolev_zero {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    (b : Symbol n ℂ ℂ d) (hb : b.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, ℂ)) :
    (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
        (b.quantizeSobolev hb 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))).toLp =ᵐ[volume]
      quantizeSchwartzValue b.coefficient u := by
  set w := BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
    (b.quantizeSobolev hb 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
  have hf := hb.memLp_quantizeSchwartzValue u 2
  have hdistr : (w.toLp : 𝓢'(CoordinateSpace n, ℂ)) = (hf.toLp _ : 𝓢'(CoordinateSpace n, ℂ)) := by
    ext φ; have h := w.bessel_toDistr_eq_toLp
    rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] at h
    rw [← h, BesselPotentialSpace.toDistr_inclusion,
      Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp only [hx, smul_eq_mul])
  exact (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure (CoordinateSpace n))) (p := 2))
    (by simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using hdistr)
    ▸ hf.coeFn_toLp)

private lemma inner_toBessel_zero_inclusion_quantizeSobolev {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    (b : Symbol n ℂ ℂ d) (hb : b.HasCompactSpatialSupport) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
          (b.quantizeSobolev hb 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))) =
      ∫ x, star (v x) * quantizeSchwartzValue b.coefficient u x := by
  rw [← BesselPotentialSpace.inner_toLp_toLp, L2.inner_def,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  refine integral_congr_ae ?_
  filter_upwards [v.coeFn_toLp 2 volume, toLp_inclusion_quantizeSobolev_zero hd b hb u] with
    x hxv hxw
  rw [hxv, hxw, RCLike.inner_apply', starRingEnd_apply]

private lemma star_cutoffExponential_mul_quantizeSchwartzValue {n : ℕ}
    (c : CoordinateSpace n × CoordinateSpace n → ℂ →L[ℂ] ℂ)
    (φ χ₀ : 𝓢(CoordinateSpace n, ℂ)) (ξ x : CoordinateSpace n) :
    star (χ₀.cutoffExponential 1 ξ (1 : ℂ) x) *
        quantizeSchwartzValue c (φ.cutoffExponential 1 ξ (1 : ℂ)) x =
      star (χ₀ x) * ∫ η, 𝐞 ⟪η, x⟫ • (c (x, ξ + (2 * π) • η) 1 * 𝓕 φ η) := by
  have hvx : star (χ₀.cutoffExponential 1 ξ (1 : ℂ) x) =
      star (χ₀ x) * Complex.exp (-(⟪x, ξ⟫ * Complex.I)) := by
    rw [SchwartzMap.cutoffExponential_apply χ₀ one_ne_zero ξ (1 : ℂ) x, one_smul, smul_eq_mul,
      mul_one, star_mul, Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
  have hq : quantizeSchwartzValue c (φ.cutoffExponential 1 ξ (1 : ℂ)) x =
      Complex.exp (⟪x, ξ⟫ * Complex.I) *
        ∫ η, 𝐞 ⟪η, x⟫ • (c (x, ξ + (2 * π) • η) 1 * 𝓕 φ η) := by
    rw [quantizeSchwartzValue_cutoffExponential c φ one_ne_zero ξ (1 : ℂ) x, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    simp only [one_smul, mul_one, inner_add_left, AddChar.map_add_eq_mul, mul_smul]
    rw [Circle.smul_def (𝐞 ⟪(2 * π)⁻¹ • ξ, x⟫), smul_eq_mul,
      Real.fourierChar_apply ⟪(2 * π)⁻¹ • ξ, x⟫,
      show 2 * π * ⟪(2 * π)⁻¹ • ξ, x⟫ = ⟪x, ξ⟫ by
        rw [inner_smul_left, real_inner_comm ξ x]; simp [mul_assoc],
      map_smul, smul_eq_mul, mul_comm (𝓕 φ η)]
  rw [hvx, hq, ← mul_assoc, mul_assoc (star (χ₀ x)), ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

private lemma integral_rpow_norm_fourier_cutoffExponential_le {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    (φ : 𝓢(CoordinateSpace n, ℂ)) {ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    (∫ ζ, (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (d / 2) *
        ‖𝓕 (φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ)) ζ‖) ≤
      (2 ^ (|d| / 2) * ‖ξ₀‖ ^ d *
        ∫ η, (1 + ‖(2 * π) • η‖ ^ 2) ^ (|d| / 2) * ‖𝓕 φ η‖) * t ^ d := by
  let c : CoordinateSpace n := (2 * π)⁻¹ • (t • ξ₀)
  have hshift :
      (∫ ζ, (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (d / 2) *
          ‖𝓕 (φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ)) ζ‖) =
        ∫ η, (1 + ‖t • ξ₀ + (2 * π) • η‖ ^ 2) ^ (d / 2) * ‖𝓕 φ η‖ := by
    rw [← integral_add_left_eq_self (fun ζ ↦ (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (d / 2) *
      ‖𝓕 (φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ)) ζ‖) c]
    refine integral_congr_ae (.of_forall fun η ↦ ?_); dsimp only
    rw [smul_add, smul_inv_smul₀ Real.two_pi_pos.ne',
      SchwartzMap.fourier_cutoffExponential φ one_ne_zero (t • ξ₀) (1 : ℂ) (c + η),
      add_sub_cancel_left]; simp
  have hI_int : Integrable (fun η ↦ (1 + ‖(2 * π) • η‖ ^ 2) ^ (|d| / 2) * ‖𝓕 φ η‖) :=
    (𝓕 φ).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) |d|
  have hpt : ∀ η, (1 + ‖t • ξ₀ + (2 * π) • η‖ ^ 2) ^ (d / 2) * ‖𝓕 φ η‖ ≤
      (2 ^ (|d| / 2) * ‖ξ₀‖ ^ d * t ^ d) *
        ((1 + ‖(2 * π) • η‖ ^ 2) ^ (|d| / 2) * ‖𝓕 φ η‖) := fun η ↦
    (mul_le_mul_of_nonneg_right (one_add_norm_add_sq_rpow_smul_le hd hξ₀ ht ((2 * π) • η))
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hmeas : AEStronglyMeasurable
      (fun η : CoordinateSpace n ↦ (1 + ‖t • ξ₀ + (2 * π) • η‖ ^ 2) ^ (d / 2) * ‖𝓕 φ η‖)
      volume := ((Continuous.rpow_const (by fun_prop)
    (fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')).mul
    (𝓕 φ).continuous.norm).aestronglyMeasurable
  rw [hshift]
  refine ((integral_mono ((hI_int.const_mul _).mono' hmeas (.of_forall fun η ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg
      (add_nonneg zero_le_one (sq_nonneg _)) _) (norm_nonneg _))]
    exact hpt η)) (hI_int.const_mul _) hpt).trans_eq (integral_const_mul _ _)).trans_eq ?_
  rw [mul_assoc (2 ^ (|d| / 2) * ‖ξ₀‖ ^ d), mul_comm (t ^ d), ← mul_assoc]

private lemma exists_norm_inner_remainder_cutoffExponential_le {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    (rem : Symbol n ℂ ℂ d) (hrem : rem.HasCompactSpatialSupport)
    (φ χ₀ : 𝓢(CoordinateSpace n, ℂ)) {ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖∫ x, star (χ₀.cutoffExponential 1 (t • ξ₀) (1 : ℂ) x) *
          quantizeSchwartzValue rem.coefficient (φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ)) x‖ ≤
        C * t ^ d := by
  obtain ⟨C₀, hC₀, hremC⟩ := Symbol.isUniform_iff.mp hrem.isUniform [] []
  have hC : ∀ x ξ, ‖rem.coefficient (x, ξ)‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) := fun x ξ ↦ by
    simpa [mixedDeriv_nil_nil] using hremC x ξ
  let K := C₀ * (2 ^ (|d| / 2) * ‖ξ₀‖ ^ d *
    ∫ η, (1 + ‖(2 * π) • η‖ ^ 2) ^ (|d| / 2) * ‖𝓕 φ η‖)
  refine ⟨K * ∫ x, ‖χ₀ x‖, mul_nonneg (mul_nonneg hC₀ (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (norm_nonneg _) _))
    (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one
      (sq_nonneg _)) _) (norm_nonneg _)))) (integral_nonneg fun _ ↦ norm_nonneg _), fun t ht ↦ ?_⟩
  let u_t := φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ)
  let v_t := χ₀.cutoffExponential 1 (t • ξ₀) (1 : ℂ)
  have hint : Integrable fun x ↦
      ‖star (v_t x) * quantizeSchwartzValue rem.coefficient u_t x‖ :=
    ((v_t.memLp 2 volume).norm.integrable_mul
      (hrem.memLp_quantizeSchwartzValue u_t 2).norm).congr (.of_forall fun x ↦ by
        dsimp only; rw [Pi.mul_apply, norm_mul, norm_star])
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint
    (χ₀.integrable.norm.mul_const (K * t ^ d)) fun x ↦ ?_).trans_eq ?_)
  · rw [norm_mul, norm_star, SchwartzMap.cutoffExponential_apply χ₀ one_ne_zero (t • ξ₀)
      (1 : ℂ) x, one_smul, smul_eq_mul, mul_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_mul_of_nonneg_left ((norm_quantizeSchwartzValue_le (hC x) u_t).trans
      ((mul_le_mul_of_nonneg_left (integral_rpow_norm_fourier_cutoffExponential_le hd φ hξ₀ ht)
        hC₀).trans_eq (mul_assoc _ _ _).symm)) (norm_nonneg _)
  · rw [integral_mul_const, mul_left_comm, ← mul_assoc]

private lemma norm_cutoffSymbol_eta_integrand_le {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    {b : Symbol n ℂ ℂ d} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : ∀ x ξ, ‖b.coefficient (x, ξ)‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (d / 2))
    (φ : 𝓢(CoordinateSpace n, ℂ)) {ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0) {t : ℝ} (ht : 0 < t)
    (x η : CoordinateSpace n) :
    ‖((t ^ (-d) : ℝ) : ℂ) *
        (𝐞 ⟪η, x⟫ • (b.coefficient (x, t • ξ₀ + (2 * π) • η) 1 * 𝓕 φ η))‖ ≤
      C₀ * (2 ^ (|d| / 2) * ‖ξ₀‖ ^ d) *
        ((1 + ‖(2 * π) • η‖ ^ 2) ^ (|d| / 2) * ‖𝓕 φ η‖) := by
  have h1 : ‖b.coefficient (x, t • ξ₀ + (2 * π) • η) 1‖ ≤
      C₀ * (2 ^ (|d| / 2) * ‖ξ₀‖ ^ d * t ^ d * (1 + ‖(2 * π) • η‖ ^ 2) ^ (|d| / 2)) :=
    ((b.coefficient _).le_opNorm 1).trans (by
      rw [norm_one, mul_one]
      exact (hb x _).trans (mul_le_mul_of_nonneg_left
        (one_add_norm_add_sq_rpow_smul_le hd hξ₀ ht ((2 * π) • η)) hC₀))
  rw [norm_mul, Circle.norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    (Real.rpow_nonneg ht.le _)).trans_eq ?_
  have halg : ∀ a b c u v w : ℝ, a * (b * (c * u * v) * w) = (a * u) * (b * c) * (v * w) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [halg, show t ^ (-d) * t ^ d = 1 by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero],
    one_mul]

private lemma aesm_cutoffSymbol_eta_integrand {n : ℕ} {d : ℝ} (b : Symbol n ℂ ℂ d)
    (φ : 𝓢(CoordinateSpace n, ℂ)) (ξ₀ x : CoordinateSpace n) (t : ℝ) :
    AEStronglyMeasurable (fun η ↦ ((t ^ (-d) : ℝ) : ℂ) *
      (𝐞 ⟪η, x⟫ • (b.coefficient (x, t • ξ₀ + (2 * π) • η) 1 * 𝓕 φ η))) volume :=
  (continuous_const.mul ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
    ).smul (((ContinuousLinearMap.apply ℂ ℂ 1).continuous.comp ((b.continuous_coefficient_slice
      x).comp (continuous_const.add (continuous_const_smul (2 * π))))).mul
      (𝓕 φ).continuous))).aestronglyMeasurable

private lemma tendsto_cutoffSymbol_eta_integral {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d)
    (χ : FrequencyCutoff (CoordinateSpace n)) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : ∀ x ξ, ‖(HomogeneousSymbol.cutoffSymbol χ a).coefficient (x, ξ)‖ ≤
      C₀ * (1 + ‖ξ‖ ^ 2) ^ (d / 2))
    (φ : 𝓢(CoordinateSpace n, ℂ)) {ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0)
    (x : CoordinateSpace n) :
    Tendsto (fun t : ℝ ↦ ∫ η, ((t ^ (-d) : ℝ) : ℂ) *
      (𝐞 ⟪η, x⟫ • ((HomogeneousSymbol.cutoffSymbol χ a).coefficient
        (x, t • ξ₀ + (2 * π) • η) 1 * 𝓕 φ η))) atTop (𝓝 (a.coefficient (x, ξ₀) 1 * φ x)) := by
  let b := HomogeneousSymbol.cutoffSymbol χ a
  let boundη : CoordinateSpace n → ℝ := fun η ↦
    C₀ * (2 ^ (|d| / 2) * ‖ξ₀‖ ^ d) * ((1 + ‖(2 * π) • η‖ ^ 2) ^ (|d| / 2) * ‖𝓕 φ η‖)
  have hfour_inv : (∫ η, 𝐞 ⟪η, x⟫ • (a.coefficient (x, ξ₀) 1 * 𝓕 φ η)) =
      a.coefficient (x, ξ₀) 1 * φ x := by
    rw [integral_congr_ae (.of_forall fun η ↦
        (mul_smul_comm (𝐞 ⟪η, x⟫) (a.coefficient (x, ξ₀) 1) (𝓕 φ η)).symm),
      integral_const_mul, ← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  rw [← hfour_inv]
  refine tendsto_integral_filter_of_dominated_convergence boundη
    (.of_forall fun t ↦ aesm_cutoffSymbol_eta_integrand b φ ξ₀ x t)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact .of_forall (norm_cutoffSymbol_eta_integrand_le hd hC₀ hb φ hξ₀ ht x))
    (((𝓕 φ).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) |d|).const_mul _)
    (.of_forall fun η ↦ ?_)
  have ha_lim : Tendsto (fun t : ℝ ↦ a.coefficient (x, ξ₀ + (t⁻¹ * (2 * π)) • η) 1)
      atTop (𝓝 (a.coefficient (x, ξ₀) 1)) := by
    have hξ_lim : Tendsto (fun t : ℝ ↦ ξ₀ + (t⁻¹ * (2 * π)) • η) atTop (𝓝 ξ₀) := by
      simpa using (tendsto_const_nhds (x := ξ₀)).add
        ((tendsto_inv_atTop_zero.mul_const (2 * π)).smul_const η)
    exact (((ContinuousLinearMap.apply ℂ ℂ 1).continuous.continuousAt.comp
      ((a.continuousOn_coefficient.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ h ↦ h).continuousAt (isOpen_ne.mem_nhds hξ₀))).tendsto).comp hξ_lim
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖t • ξ₀ + (2 * π) • η‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have htri := norm_sub_le (t • ξ₀ + (2 * π) • η) ((2 * π) • η)
      rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le] at htri
      rw [← sub_eq_add_neg]; exact sub_le_iff_le_add.2 htri)
      (tendsto_atTop_add_const_right atTop (-‖(2 * π) • η‖)
        (tendsto_id.atTop_mul_const (norm_pos_iff.2 hξ₀)))
  refine (tendsto_const_nhds.smul (ha_lim.mul tendsto_const_nhds)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hnorm_lim.eventually_ge_atTop (2 : ℝ)]
    with t ht h2
  have hhom := a.homogeneous x (ξ₀ + (t⁻¹ * (2 * π)) • η) t ht
  rw [smul_add, smul_smul, mul_inv_cancel_left₀ ht.ne' (2 * π)] at hhom
  rw [HomogeneousSymbol.coefficient_cutoffSymbol, χ.apply_eq_one_of_two_le_norm h2, one_smul,
    hhom, smul_apply, Complex.real_smul, mul_assoc ((t ^ d : ℝ) : ℂ),
    ← mul_smul_comm (𝐞 ⟪η, x⟫) ((t ^ d : ℝ) : ℂ), ← mul_assoc ((t ^ (-d) : ℝ) : ℂ),
    ← Complex.ofReal_mul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]

private lemma tendsto_inner_cutoffSymbol_cutoffExponential {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d)
    (χ : FrequencyCutoff (CoordinateSpace n))
    (ha_supp : (HomogeneousSymbol.cutoffSymbol χ a).HasCompactSpatialSupport)
    (φ χ₀ : 𝓢(CoordinateSpace n, ℂ)) {ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ((t ^ (-d) : ℝ) : ℂ) *
      ∫ x, star (χ₀.cutoffExponential 1 (t • ξ₀) (1 : ℂ) x) *
        quantizeSchwartzValue (HomogeneousSymbol.cutoffSymbol χ a).coefficient
          (φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ)) x)
      atTop (𝓝 (∫ x, star (χ₀ x) * (a.coefficient (x, ξ₀) 1 * φ x))) := by
  let b := HomogeneousSymbol.cutoffSymbol χ a
  obtain ⟨C₀, hC₀, hbC⟩ := Symbol.isUniform_iff.mp ha_supp.isUniform [] []
  have hb : ∀ x ξ, ‖b.coefficient (x, ξ)‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (d / 2) := fun x ξ ↦ by
    simpa only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero] using hbC x ξ
  let boundη : CoordinateSpace n → ℝ := fun η ↦
    C₀ * (2 ^ (|d| / 2) * ‖ξ₀‖ ^ d) * ((1 + ‖(2 * π) • η‖ ^ 2) ^ (|d| / 2) * ‖𝓕 φ η‖)
  have hboundη_int : Integrable boundη :=
    ((𝓕 φ).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) |d|).const_mul _
  have hrew : ∀ t x, ((t ^ (-d) : ℝ) : ℂ) *
      (star (χ₀.cutoffExponential 1 (t • ξ₀) (1 : ℂ) x) *
        quantizeSchwartzValue b.coefficient (φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ)) x) =
      star (χ₀ x) * ∫ η, ((t ^ (-d) : ℝ) : ℂ) *
        (𝐞 ⟪η, x⟫ • (b.coefficient (x, t • ξ₀ + (2 * π) • η) 1 * 𝓕 φ η)) := fun t x ↦ by
    rw [star_cutoffExponential_mul_quantizeSchwartzValue b.coefficient φ χ₀ (t • ξ₀) x,
      ← mul_assoc, mul_comm ((t ^ (-d) : ℝ) : ℂ) (star (χ₀ x)), mul_assoc, ← integral_const_mul]
  simp_rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖χ₀ x‖ * ∫ η, boundη η)
    (.of_forall fun t ↦ Continuous.aestronglyMeasurable (continuous_const.mul
      ((χ₀.cutoffExponential 1 (t • ξ₀) 1).continuous.star.mul
        (b.continuous_quantizeSchwartzValue_coefficient (φ.cutoffExponential 1 (t • ξ₀) 1)))))
    ?_ (χ₀.integrable.norm.mul_const _) (.of_forall fun x ↦
      (tendsto_const_nhds.mul (tendsto_cutoffSymbol_eta_integral hd a χ hC₀ hb φ hξ₀ x)).congr
        fun t ↦ (hrew t x).symm)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine .of_forall fun x ↦ ?_
  rw [hrew t x, norm_mul, norm_star]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (integral_mono
    (hboundη_int.mono' (aesm_cutoffSymbol_eta_integrand b φ ξ₀ x t).norm (.of_forall fun η ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_cutoffSymbol_eta_integrand_le hd hC₀ hb φ hξ₀ ht x η))
    hboundη_int (norm_cutoffSymbol_eta_integrand_le hd hC₀ hb φ hξ₀ ht x))) (norm_nonneg _)

private lemma eq_zero_of_integral_star_mul_eq_zero {n : ℕ} {f : CoordinateSpace n → ℂ}
    (hf : Continuous f)
    (h : ∀ φ χ₀ : 𝓢(CoordinateSpace n, ℂ), ∫ x, star (χ₀ x) * (f x * φ x) = 0)
    (x₀ : CoordinateSpace n) : f x₀ = 0 := by
  have hae : f =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable fun g hg hgc ↦ ?_
    obtain ⟨ψ, hψ_sm, _, hψ_one, hψ_cpt, _⟩ :=
      hgc.isCompact.exists_contDiff_cutoff isOpen_univ (Set.subset_univ _)
    let φ : 𝓢(CoordinateSpace n, ℂ) := (hgc.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    let χ₀ : 𝓢(CoordinateSpace n, ℂ) :=
      (hψ_cpt.comp_left Complex.ofRealCLM.map_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hψ_sm)
    rw [← h φ χ₀]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [φ, χ₀, HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply,
      Complex.ofRealCLM_apply]
    by_cases hx : x ∈ tsupport g
    · rw [interior_subset (hψ_one hx), Complex.ofReal_one, star_one, one_mul,
        mul_comm (f x), Complex.real_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero, mul_zero,
        zero_smul]
  exact congrFun ((hf.ae_eq_iff_eq volume continuous_zero).1 hae) x₀

private lemma quantizeSobolev_eq_of_symbol_eq {n : ℕ} {m : ℝ} {a b : Symbol n ℂ ℂ m}
    (h : a = b) (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    a.quantizeSobolev ha s = b.quantizeSobolev hb s := by subst h; rfl

/-- **Cutoff-exponential uniqueness modulo right-smoothing**: if `a` is a classical symbol of
order `m ≤ 0` with compact spatial support whose `H⁰` quantization `Op_0(a)` is right-smoothing
(`IsRightSmoothingH0Op`), then every homogeneous component `a.term j` vanishes identically. -/
theorem term_eq_zero_of_isRightSmoothingH0Op {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    (a : ClassicalSymbol n ℂ ℂ m) (ha : a.toSymbol.HasCompactSpatialSupport)
    (hSm : IsRightSmoothingH0Op
      (BesselPotentialSpace.inclusion (sub_nonneg.2 hm) ∘L a.toSymbol.quantizeSobolev ha 0))
    (j : ℕ) : a.term j = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    refine HomogeneousSymbol.ext_of_ne_zero fun x ξ₀ hξ₀ ↦ ContinuousLinearMap.ext fun z ↦ ?_
    simp only [HomogeneousSymbol.coefficient_zero, Pi.zero_apply, zero_apply]
    rw [← mul_one z, ← smul_eq_mul, map_smul, smul_eq_mul, mul_eq_zero]; right
    have hcont : Continuous fun y ↦ (a.term j).coefficient (y, ξ₀) 1 :=
      (ContinuousLinearMap.apply ℂ ℂ 1).continuous.comp
        ((a.term j).continuousOn_coefficient.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ hξ₀)
    refine eq_zero_of_integral_star_mul_eq_zero hcont (fun φ χ₀ ↦ ?_) x
    set χ : FrequencyCutoff (CoordinateSpace n) := default
    set d : ℝ := m - j; set d' : ℝ := m - (j + 1 : ℕ)
    have hdm : d ≤ m := sub_le_self _ (Nat.cast_nonneg _)
    have hd'm : d' ≤ m := sub_le_self _ (Nat.cast_nonneg _)
    have hd : d ≤ 0 := hdm.trans hm; have hd' : d' ≤ 0 := hd'm.trans hm
    let b₁ : Symbol n ℂ ℂ d := HomogeneousSymbol.cutoffSymbol χ (a.term j)
    let b₂ : Symbol n ℂ ℂ d' := a.remainder χ (j + 1)
    have hb₁ : b₁.HasCompactSpatialSupport := hasCompactSpatialSupport_cutoffSymbol_term ha χ j
    have hb₂ : b₂.HasCompactSpatialSupport := hasCompactSpatialSupport_remainder ha χ (j + 1)
    have ha_decomp : a.toSymbol = Symbol.inclusion hdm b₁ + Symbol.inclusion hd'm b₂ := by
      have hrem := a.inclusion_remainder χ (j + 1)
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
        simp [ih k (Finset.mem_range.1 hk)], zero_add] at hrem
      exact eq_add_of_sub_eq' hrem.symm
    have hop_split :
        BesselPotentialSpace.inclusion (sub_nonneg.2 hm) ∘L a.toSymbol.quantizeSobolev ha 0 =
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d) ∘L
            b₁.quantizeSobolev hb₁ 0 +
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d') ∘L
            b₂.quantizeSobolev hb₂ 0 := by
      rw [quantizeSobolev_eq_of_symbol_eq ha_decomp ha
          ((hb₁.inclusion hdm).add (hb₂.inclusion hd'm)) 0,
        Symbol.quantizeSobolev_add (hb₁.inclusion hdm) (hb₂.inclusion hd'm) _ 0,
        ContinuousLinearMap.comp_add,
        Symbol.quantizeSobolev_inclusion hdm hb₁ (hb₁.inclusion hdm) 0,
        Symbol.quantizeSobolev_inclusion hd'm hb₂ (hb₂.inclusion hd'm) 0]
      congr 1 <;>
      · ext u : 1; simp only [ContinuousLinearMap.comp_apply,
          BesselPotentialSpace.inclusion_inclusion]
    let u_t : ℝ → 𝓢(CoordinateSpace n, ℂ) := fun t ↦ φ.cutoffExponential 1 (t • ξ₀) (1 : ℂ)
    let v_t : ℝ → 𝓢(CoordinateSpace n, ℂ) := fun t ↦ χ₀.cutoffExponential 1 (t • ξ₀) (1 : ℂ)
    have hsplit : ∀ t : ℝ,
        ((t ^ (-d) : ℝ) : ℂ) * inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (v_t t))
          ((BesselPotentialSpace.inclusion (sub_nonneg.2 hm) ∘L a.toSymbol.quantizeSobolev ha 0)
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (u_t t))) =
          ((t ^ (-d) : ℝ) : ℂ) *
            (∫ y, star (v_t t y) * quantizeSchwartzValue b₁.coefficient (u_t t) y) +
          ((t ^ (-d) : ℝ) : ℂ) *
            (∫ y, star (v_t t y) * quantizeSchwartzValue b₂.coefficient (u_t t) y) := fun t ↦ by
      rw [hop_split, add_apply, inner_add_right, mul_add, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, inner_toBessel_zero_inclusion_quantizeSobolev hd b₁ hb₁,
        inner_toBessel_zero_inclusion_quantizeSobolev hd' b₂ hb₂]
    have hlim_a : Tendsto (fun t : ℝ ↦ ((t ^ (-d) : ℝ) : ℂ) *
        inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (v_t t))
          ((BesselPotentialSpace.inclusion (sub_nonneg.2 hm) ∘L a.toSymbol.quantizeSobolev ha 0)
            (SchwartzMap.toBesselPotentialSpaceCLM 0 2 (u_t t)))) atTop (𝓝 0) := by
      obtain ⟨M, hM⟩ := exists_nat_gt (-d); obtain ⟨R_M, hR_M⟩ := hSm M
      obtain ⟨Cφ, -, hCφ⟩ := exists_norm_toBesselPotentialSpaceCLM_cutoffExponential_le φ hξ₀ M
      let Ctot := ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 χ₀‖ * ‖R_M‖ * Cφ
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun t ↦ Ctot * t ^ (-((M : ℝ) + d)))
        (.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (M : ℝ) + d)).const_mul Ctot)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), hR_M,
        ContinuousLinearMap.comp_apply, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
      refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul
        (norm_toBesselPotentialSpaceCLM_zero_cutoffExponential_le χ₀ (t • ξ₀))
        ((R_M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCφ t ht) (norm_nonneg _)))
        (norm_nonneg _) (norm_nonneg _))) (Real.rpow_nonneg ht.le _)).trans_eq ?_
      rw [show t ^ (-((M : ℝ) + d)) = t ^ (-d) * t ^ (-(M : ℝ)) from by
        rw [← Real.rpow_add ht]; congr 1; ring]; dsimp [Ctot]; ring
    have hlim_rem : Tendsto (fun t : ℝ ↦ ((t ^ (-d) : ℝ) : ℂ) *
        ∫ y, star (v_t t y) * quantizeSchwartzValue b₂.coefficient (u_t t) y) atTop (𝓝 0) := by
      obtain ⟨Crem, -, hCrem⟩ :=
        exists_norm_inner_remainder_cutoffExponential_le hd' b₂ hb₂ φ χ₀ hξ₀
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul Crem)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      refine (mul_le_mul_of_nonneg_left (hCrem t ht) (Real.rpow_nonneg ht.le _)).trans_eq ?_
      rw [show t ^ (-1 : ℝ) = t ^ (-d) * t ^ d' from by
        rw [← Real.rpow_add ht]; congr 1; dsimp [d, d']; push_cast; ring]; ring
    exact tendsto_nhds_unique
      (tendsto_inner_cutoffSymbol_cutoffExponential hd (a.term j) χ hb₁ φ χ₀ hξ₀)
      ((sub_zero (0 : ℂ) ▸ hlim_a.sub hlim_rem).congr fun t ↦ by
        rw [hsplit t, add_sub_cancel_right])

/-- If the `H⁰` quantization of a compactly spatially supported classical symbol of order `m ≤ 0`
is right-smoothing, then the full symbol is smoothing. -/
theorem isSmoothing_toSymbol_of_isRightSmoothingH0Op {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    (a : ClassicalSymbol n ℂ ℂ m) (ha : a.toSymbol.HasCompactSpatialSupport)
    (hSm : IsRightSmoothingH0Op
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        a.toSymbol.quantizeSobolev ha 0)) :
    a.toSymbol.IsSmoothing :=
  (ClassicalSymbol.isSmoothing_toSymbol_iff a).2
    (term_eq_zero_of_isRightSmoothingH0Op hm a ha hSm)

/-- Two compactly spatially supported classical symbols of order `m ≤ 0` whose `H⁰` quantizations
differ by a right-smoothing operator have identical homogeneous terms `a.term j = b.term j`. -/
theorem term_eq_of_sub_isRightSmoothingH0Op {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    (a b : ClassicalSymbol n ℂ ℂ m)
    (ha : a.toSymbol.HasCompactSpatialSupport) (hb : b.toSymbol.HasCompactSpatialSupport)
    (hSm : IsRightSmoothingH0Op
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          a.toSymbol.quantizeSobolev ha 0 -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b.toSymbol.quantizeSobolev hb 0))
    (j : ℕ) : a.term j = b.term j := by
  have hsub_supp : (a - b).toSymbol.HasCompactSpatialSupport := by
    rw [ClassicalSymbol.toSymbol_sub]; exact ha.sub hb
  have hsub_op : BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
      (a - b).toSymbol.quantizeSobolev hsub_supp 0 =
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          a.toSymbol.quantizeSobolev ha 0 -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b.toSymbol.quantizeSobolev hb 0 := by
    rw [quantizeSobolev_eq_of_symbol_eq (ClassicalSymbol.toSymbol_sub a b)
        hsub_supp (ha.sub hb) 0,
      Symbol.quantizeSobolev_sub ha hb (ha.sub hb) 0, ContinuousLinearMap.comp_sub]
  rw [← sub_eq_zero, ← ClassicalSymbol.term_sub]
  exact term_eq_zero_of_isRightSmoothingH0Op hm (a - b) hsub_supp (hsub_op ▸ hSm) j

end CutoffExponentialUniqueness

end Papers.arxiv_2605_20004
