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

public import Papers.arxiv_2605_20004.ParametrixTermsStructure
public import Papers.arxiv_2605_20004.InteriorLocalizedSymbols

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

/-!
# Separated Symbol Seminorm Bounds and Single-Order Weak Expectations

Single-order weak-expectation factorization through `H^{-M} → H^0`, compactly supported frequency
cutoffs `PureFreqHomog.cutoffSymbol2`, uniform $C^N$-controlled `Symbol.seminorm` bounds for
separated products `(mulSmoothSchwartz k η) • f_sym`, and Fubini weak expectation for quantized
separated symbols in Lean with standard axioms for Cătălin I. Cârstea, *"A note on several
inverse problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations

* `exists_factor_H0_of_uniform_weak_expectation_schwartz`: single-`M` weak-expectation
  factorization `RBar = R_M ∘L inclusion`.
* `smulLeftCLM_comp_inclusion_order`, `quantizeSobolev_comp_smulLeftCLM_testToSchwartzC'`:
  Sobolev inclusion and cutoff-composition compatibility helpers.
* `PureFreqHomog.cutoffSymbol2`, `PureFreqHomog.coefficient_cutoffSymbol2`,
  `PureFreqHomog.coefficient_cutoffSymbol2_of_four_le`: high-frequency cutoff `χ(ξ / 2) • pf(ξ)`.
* `exists_seminorm_ofSpatialSchwartz_mulSmoothSchwartz_le`,
  `exists_seminorm_ofSpatialSchwartz_comp_le`, `exists_ae_seminorm_separated_le`: uniform $C^N$
  and a.e. `Symbol.seminorm` control for separated symbols.
* `inner_quantizeSobolev_separated_expectation`: weak expectation (Fubini) identity for separated
  symbols under `IsUniformlyCNBounded`.

## Source correspondence

* `\label{sec:Green-potential}`, `\label{sec:conductivity-Green}`: uniform seminorm bounds and
  expectation commutativity for separated parametrix symbols.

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

/-! ### 1. Single-Order Weak-Expectation Factorization and Sobolev Helpers -/

section WeakFactorization

/-- Single-order weak-expectation factorization: if `RBar` agrees weakly on Schwartz functions with
the `μ`-integral of `R x`, and `μ`-a.e. `R x` factors through `H^{-M} → H⁰` with norm `≤ C`, then
`RBar` factors through `H^{-M} → H⁰`. -/
theorem exists_factor_H0_of_uniform_weak_expectation_schwartz {n : ℕ}
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (R : 𝒳 → H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (RBar : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) (M : ℕ)
    (hExp : ∀ φ ψ : 𝓢(CoordinateSpace n, ℂ),
      Integrable (fun x ↦ inner ℂ (R x (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ)) μ ∧
      inner ℂ (RBar (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ) =
        ∫ x, inner ℂ (R x (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ) ∂μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ x ∂μ,
      ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
        R x = R_M ∘L BesselPotentialSpace.inclusion (by linarith : (-(M : ℝ)) ≤ 0) ∧ ‖R_M‖ ≤ C) :
    ∃ R_M : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ),
      RBar = R_M ∘L BesselPotentialSpace.inclusion (by linarith : (-(M : ℝ)) ≤ 0) := by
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

/-- Multiplication by a Schwartz function commutes with Sobolev space inclusions. -/
theorem smulLeftCLM_comp_inclusion_order {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {r s : ℝ} (h : r ≤ s) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.smulLeftCLM (F := V) r φ ∘L BesselPotentialSpace.inclusion h =
      BesselPotentialSpace.inclusion h ∘L BesselPotentialSpace.smulLeftCLM (F := V) s φ := by
  ext1 u
  apply BesselPotentialSpace.ext
  simp [BesselPotentialSpace.toDistr_smulLeftCLM, BesselPotentialSpace.toDistr_inclusion]

private lemma quantizeSobolev_eq_of_symbol_eq' {n : ℕ} {m : ℝ} {a b : Symbol n ℂ ℂ m}
    (h : a = b) (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    a.quantizeSobolev ha s = b.quantizeSobolev hb s := by subst h; rfl

/-- Right composition of a quantized classical symbol with `smulLeftCLM 0 (testToSchwartzC η)`
equals quantization of the sharp product with `ofSpatialSchwartz ℂ (testToSchwartzC η)`. -/
theorem quantizeSobolev_comp_smulLeftCLM_testToSchwartzC' {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {m : ℝ} (_hm : m ≤ 0)
    (b : ClassicalSymbol n ℂ ℂ m) (hb : b.toSymbol.HasCompactSpatialSupport) (η : 𝓓(Ω, ℝ)) :
    (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        b.toSymbol.quantizeSobolev hb 0) ∘L
      BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) =
    BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (m + 0)) ∘L
      (b.sharp (ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC η))
        (hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC η)).toSymbol.quantizeSobolev
        (hasCompactSpatialSupport_sharp_testToSchwartzC b hb η) 0 := by
  let Mη := ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC η)
  let hbη := hasCompactSpatialSupport_ofSpatialSchwartz_testToSchwartzC η
  have hMη : BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC η) =
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - 0) ∘L
        Mη.toSymbol.quantizeSobolev hbη 0 := by
    rw [← Symbol.quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM
      (V := ℂ) (hasCompactSupport_testToSchwartzC η) 0]
    congr 1
    exact quantizeSobolev_eq_of_symbol_eq'
      (ClassicalSymbol.toSymbol_ofSpatialSchwartz (V := ℂ) (testToSchwartzC η)).symm _ _ 0
  ext u : 1
  simp only [ContinuousLinearMap.comp_apply]
  rw [hMη, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (b.toSymbol.quantizeSobolev hb 0)
      (BesselPotentialSpace.inclusion _),
    ← Symbol.inclusion_comp_quantizeSobolev hb (by linarith : (0 : ℝ) ≤ 0 - 0),
    ContinuousLinearMap.comp_apply, BesselPotentialSpace.inclusion_inclusion,
    ← ContinuousLinearMap.comp_apply (b.toSymbol.quantizeSobolev hb (0 - 0)),
    Symbol.quantizeSobolev_sharp_algebra hb hbη 0, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.inclusion_inclusion]
  congr 1
  exact DFunLike.congr_fun (quantizeSobolev_eq_of_symbol_eq'
    (ClassicalSymbol.toSymbol_sharp b Mη hbη).symm (hb.sharp hbη)
    (hasCompactSpatialSupport_sharp_testToSchwartzC b hb η) 0) u

end WeakFactorization

/-! ### 2. High-Frequency Cutoff for Pure-Frequency Homogeneous Symbols -/

section CutoffSymbol2

private lemma contDiff_cutoffDiff_mul_homog {n : ℕ} {d : ℝ}
    (χ : FrequencyCutoff (CoordinateSpace n))
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) ℂ ℂ d) :
    ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      ((χ p.2 - χ ((1 / 2 : ℝ) • p.2) : ℝ) : ℂ) • a.coefficient p) := by
  let f : CoordinateSpace n × CoordinateSpace n → ℂ →L[ℂ] ℂ :=
    fun p ↦ ((χ p.2 - χ ((1 / 2 : ℝ) • p.2) : ℝ) : ℂ) • a.coefficient p
  change ContDiff ℝ ∞ f
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x, ξ⟩
  rcases lt_or_ge ‖ξ‖ 1 with hlt | hge
  · have hzero : f =ᶠ[𝓝 (x, ξ)] 0 := by
      have hopen : IsOpen {p : CoordinateSpace n × CoordinateSpace n | ‖p.2‖ < 1} :=
        isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with p hp
      have hp1 : χ p.2 = 0 := χ.apply_eq_zero_of_norm_le_one (le_of_lt hp)
      have hp2 : χ ((1 / 2 : ℝ) • p.2) = 0 := by
        refine χ.apply_eq_zero_of_norm_le_one ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [le_of_lt hp]
      have hp2' : χ ((2 : ℝ)⁻¹ • p.2) = 0 := by simpa [one_div] using hp2
      simp [f, hp1, hp2']
    exact (contDiffAt_const (c := (0 : ℂ →L[ℂ] ℂ))).congr_of_eventuallyEq hzero
  · have hξ : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hχ_cd : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦
        ((χ p.2 - χ ((1 / 2 : ℝ) • p.2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        ((χ.contDiff.comp contDiff_snd).sub
          (χ.contDiff.comp ((contDiff_const (c := (1 / 2 : ℝ))).smul contDiff_snd)))
    have ha_on : ContDiffOn ℝ ∞ f {p | p.2 ≠ 0} := hχ_cd.contDiffOn.smul a.contDiffOn_coefficient
    exact ha_on.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds hξ)

/-- High-frequency cutoff `χ((1/2) • ξ) • pf(ξ)` of a pure-frequency homogeneous symbol, vanishing
on `‖ξ‖ ≤ 2` and agreeing with `pf` on `4 ≤ ‖ξ‖`. -/
def PureFreqHomog.cutoffSymbol2 {n : ℕ} {d : ℝ} (χ : FrequencyCutoff (CoordinateSpace n))
    (pf : PureFreqHomog n d) : Symbol n ℂ ℂ d :=
  HomogeneousSymbol.cutoffSymbol χ pf.sym -
    Symbol.ofBoundedFrequencySupport
      (fun p ↦ ((χ p.2 - χ ((1 / 2 : ℝ) • p.2) : ℝ) : ℂ) • pf.sym.coefficient p)
      (contDiff_cutoffDiff_mul_homog χ pf.sym) 4 (fun x ξ hξ ↦ by
        have h2 : 2 ≤ ‖ξ‖ := by linarith
        have h4 : 2 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
        have h4' : χ ((2 : ℝ)⁻¹ • ξ) = 1 := by
          simpa [one_div] using χ.apply_eq_one_of_two_le_norm h4
        simp [χ.apply_eq_one_of_two_le_norm h2, h4'])

@[simp]
theorem PureFreqHomog.coefficient_cutoffSymbol2 {n : ℕ} {d : ℝ}
    (χ : FrequencyCutoff (CoordinateSpace n)) (pf : PureFreqHomog n d)
    (x ξ : CoordinateSpace n) :
    (pf.cutoffSymbol2 χ).coefficient (x, ξ) =
      χ ((1 / 2 : ℝ) • ξ) • pf.sym.coefficient (x, ξ) := by
  simp only [PureFreqHomog.cutoffSymbol2, Symbol.coefficient_sub, Pi.sub_apply,
    HomogeneousSymbol.coefficient_cutoffSymbol, Symbol.coefficient_ofBoundedFrequencySupport]
  rw [← Complex.coe_smul, ← Complex.coe_smul, Complex.ofReal_sub, sub_smul, sub_sub_cancel]

theorem PureFreqHomog.coefficient_cutoffSymbol2_of_four_le {n : ℕ} {d : ℝ}
    (χ : FrequencyCutoff (CoordinateSpace n)) (pf : PureFreqHomog n d)
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : 4 ≤ ‖ξ‖) :
    (pf.cutoffSymbol2 χ).coefficient (x, ξ) = pf.sym.coefficient (x, ξ) := by
  have h4 : 2 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
  rw [pf.coefficient_cutoffSymbol2, χ.apply_eq_one_of_two_le_norm h4, one_smul]

end CutoffSymbol2

/-! ### 3. Separated Symbol Seminorm Estimates -/

section SeminormBounds

private lemma norm_fderivWithin_eval_le_cNorm {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (k : SmoothOnClosure Ω) {i M : ℕ}
    (hi : i ≤ M) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    ‖iteratedFDerivWithin ℝ i k.eval (Ω : Set (CoordinateSpace n)) x‖ ≤ k.cNorm hΩ M := by
  rw [iteratedFDerivWithin_of_isOpen i Ω.isOpen hx, ← k.jet_eq_iteratedFDeriv i hx]
  exact k.norm_jet_apply_le_cNorm hΩ hi ⟨x, subset_closure hx⟩

private lemma exists_bound_norm_iteratedFDeriv_test {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (η : 𝓓(Ω, ℝ)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ m, ∀ x : CoordinateSpace n, ‖iteratedFDeriv ℝ i (η : _ → ℝ) x‖ ≤ B := by
  have hbd : ∀ i : ℕ, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ x : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (η : _ → ℝ) x‖ ≤ B_i := fun i ↦ by
    obtain ⟨M, hM⟩ := η.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      ((η.contDiff.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
    refine ⟨max 0 M, le_max_left 0 M, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport (η : CoordinateSpace n → ℝ)
    · simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        (hM x hx).trans (le_max_right 0 M)
    · have h0 : (η : CoordinateSpace n → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx) fun y hy ↦
          image_eq_zero_of_notMem_tsupport hy
      have hd : iteratedFDeriv ℝ i (η : CoordinateSpace n → ℝ) x = 0 := by
        rw [(h0.iteratedFDeriv ℝ i).self_of_nhds]; simp
      rw [hd, norm_zero]
      exact le_max_left 0 M
  choose B hB0 hB using hbd
  refine ⟨∑ i ∈ Finset.range (m + 1), B i, Finset.sum_nonneg fun i _ ↦ hB0 i, fun i hi x ↦ ?_⟩
  exact (hB i x).trans (Finset.single_le_sum (fun j _ ↦ hB0 j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

private lemma norm_coordinateDeriv_mulSmoothSchwartz_le_of_le {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (η : 𝓓(Ω, ℝ)) (α : List (Fin n)) {M : ℕ} (hαM : α.length ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : SmoothOnClosure Ω) (x : CoordinateSpace n),
      ‖TauCeti.coordinateDeriv α (fun y ↦ (mulSmoothSchwartz k η y : ℂ)) x‖ ≤
        C * k.cNorm hΩ M := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_norm_iteratedFDeriv_test η α.length
  let C : ℝ := (∑ i ∈ Finset.range (α.length + 1), (α.length.choose i : ℝ)) * B
  refine ⟨C, mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hB0, fun k x ↦ ?_⟩
  by_cases hx : x ∈ Ω
  · have hfun : (fun y ↦ (mulSmoothSchwartz k η y : ℂ)) =
        Complex.ofRealCLM ∘ (fun y ↦ k.eval y * η y) := by
      ext y; simp
    have hcd_real : ContDiff ℝ ∞ fun y ↦ k.eval y * η y :=
      (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right
        k.contDiffOn_eval η.contDiff.contDiffOn Ω.isOpen η.tsupport_subset
    have hcd_C : ContDiff ℝ α.length fun y ↦ (mulSmoothSchwartz k η y : ℂ) := by
      rw [hfun]; exact (Complex.ofRealCLM.contDiff.comp hcd_real).of_le (by simp)
    have hnorm_ofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
      Complex.ofRealCLM.opNorm_le_bound zero_le_one fun r ↦ by simp
    refine (TauCeti.norm_coordinateDeriv_le α hcd_C x).trans ?_
    rw [hfun]
    refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      (hcd_real.contDiffAt.of_le (by simp)) le_rfl).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hnorm_ofReal).trans ?_
    rw [← iteratedFDerivWithin_of_isOpen α.length Ω.isOpen hx]
    refine (norm_iteratedFDerivWithin_mul_le k.contDiffOn_eval η.contDiff.contDiffOn
      Ω.isOpen.uniqueDiffOn hx (by simp)).trans ?_
    have hterm : ∀ i ∈ Finset.range (α.length + 1),
        (α.length.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i k.eval (Ω : Set (CoordinateSpace n)) x‖ *
            ‖iteratedFDerivWithin ℝ (α.length - i) (η : _ → ℝ) (Ω : Set (CoordinateSpace n)) x‖ ≤
          (α.length.choose i : ℝ) * (k.cNorm hΩ M * B) := fun i hi ↦ by
      have hi_le : i ≤ α.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen (α.length - i) Ω.isOpen hx, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul
        (norm_fderivWithin_eval_le_cNorm hΩ k (hi_le.trans hαM) hx)
        (hB (α.length - i) (Nat.sub_le _ _) x) (norm_nonneg _) (k.cNorm_nonneg hΩ M))
        (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.sum_mul]
    dsimp only [C]; ring
  · have hzero : (fun y ↦ (mulSmoothSchwartz k η y : ℂ)) =ᶠ[𝓝 x] 0 := by
      have hnt : x ∉ tsupport (η : CoordinateSpace n → ℝ) := fun h ↦ hx (η.tsupport_subset h)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnt] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    rw [(hzero.coordinateDeriv α).self_of_nhds, TauCeti.coordinateDeriv_zero, Pi.zero_apply,
      norm_zero]
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hB0)
      (k.cNorm_nonneg hΩ M)

private lemma exists_seminorm_ofSpatialSchwartz_mulSmoothSchwartz_le_of_le {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (K : Compacts (CoordinateSpace n)) (η : 𝓓(Ω, ℝ)) (α β : List (Fin n))
    {M : ℕ} (hαM : α.length ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : SmoothOnClosure Ω,
      Symbol.seminorm K α β (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) ≤
        C * k.cNorm hΩ M := by
  by_cases hβ : β = []
  · subst hβ
    obtain ⟨C, hC0, hC⟩ := norm_coordinateDeriv_mulSmoothSchwartz_le_of_le hΩ η α hαM
    refine ⟨C, hC0, fun k ↦ Symbol.seminorm_le_bound K α [] _
      (mul_nonneg hC0 (k.cNorm_nonneg hΩ M)) fun x _ ξ ↦ ?_⟩
    let f : CoordinateSpace n → ℂ →L[ℂ] ℂ :=
      fun y ↦ (mulSmoothSchwartz k η y : ℂ) • ContinuousLinearMap.id ℂ ℂ
    have hcoeff : (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)).coefficient =
        fun p ↦ f p.1 := by
      funext ⟨y, ζ⟩; simp [f, Symbol.coefficient_ofSpatialSchwartz]
    rw [hcoeff, TauCeti.mixedDeriv_nil_comp_fst f]
    let L : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℂ ℂ)
    have hL : f = L ∘ (fun y ↦ (mulSmoothSchwartz k η y : ℂ)) := by
      funext y; simp [f, L, ContinuousLinearMap.smulRight_apply]
    rw [hL, L.coordinateDeriv_comp_left α ((mulSmoothSchwartz k η).smooth ⊤ |>.of_le (by simp)) x]
    simp only [L, ContinuousLinearMap.smulRight_apply, List.length_nil, Nat.cast_zero, sub_zero,
      norm_smul, ContinuousLinearMap.id_apply, ContinuousLinearMap.norm_id, mul_one, zero_div,
      Real.rpow_zero]
    exact hC k x
  · refine ⟨0, le_rfl, fun k ↦ ?_⟩
    rw [zero_mul]
    refine Symbol.seminorm_le_bound K α β _ le_rfl fun x _ ξ ↦ ?_
    let f : CoordinateSpace n → ℂ →L[ℂ] ℂ :=
      fun y ↦ (mulSmoothSchwartz k η y : ℂ) • ContinuousLinearMap.id ℂ ℂ
    have hcoeff : (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)).coefficient =
        fun p ↦ f p.1 := by
      funext ⟨y, ζ⟩; simp [f, Symbol.coefficient_ofSpatialSchwartz]
    rw [hcoeff, TauCeti.mixedDeriv_comp_fst f α hβ x ξ, norm_zero, zero_mul]

/-- Uniform $C^{|\alpha|}$-controlled `Symbol.seminorm` bound for
`Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)`. -/
theorem exists_seminorm_ofSpatialSchwartz_mulSmoothSchwartz_le {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (K : Compacts (CoordinateSpace n)) (η : 𝓓(Ω, ℝ)) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : SmoothOnClosure Ω,
      Symbol.seminorm K α β (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) ≤
        C * k.cNorm hΩ α.length :=
  exists_seminorm_ofSpatialSchwartz_mulSmoothSchwartz_le_of_le hΩ K η α β le_rfl

private lemma mem_le_foldr_max_zero : ∀ (l : List ℕ) {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | [], _, ha => by simp at ha
  | b :: l, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact le_max_left _ _
    · exact (mem_le_foldr_max_zero l ha').trans (le_max_right _ _)

/-- Uniform $C^N$-controlled `Symbol.seminorm` bound for a separated symbol product
`(Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)).comp f_sym`. -/
theorem exists_seminorm_ofSpatialSchwartz_comp_le {n : ℕ} {d : ℝ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (K : Compacts (CoordinateSpace n)) (η : 𝓓(Ω, ℝ)) (f_sym : Symbol n ℂ ℂ d)
    (α β : List (Fin n)) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : SmoothOnClosure Ω,
      Symbol.seminorm K α β ((Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)).comp f_sym) ≤
        C * k.cNorm hΩ N := by
  let S_α := α.sublists'.revzip
  let N : ℕ := (S_α.map fun s ↦ s.1.length).foldr max 0
  have hN_le : ∀ s ∈ S_α, s.1.length ≤ N := fun s hs ↦
    mem_le_foldr_max_zero _ (List.mem_map_of_mem hs)
  have hsp : ∀ s ∈ S_α, ∀ β₁ : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ k : SmoothOnClosure Ω,
      Symbol.seminorm K s.1 β₁ (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) ≤
        C * k.cNorm hΩ N := fun s hs β₁ ↦
    exists_seminorm_ofSpatialSchwartz_mulSmoothSchwartz_le_of_le hΩ K η s.1 β₁ (hN_le s hs)
  choose C_sp hC_sp0 hC_sp using fun s : {s : List (Fin n) × List (Fin n) // s ∈ S_α} ↦
    fun β₁ : List (Fin n) ↦ hsp s.1 s.2 β₁
  let C : ℝ := (β.sublists'.revzip.map fun t ↦ (S_α.attach.map fun s ↦
    C_sp s t.1 * Symbol.seminorm K s.1.2 t.2 f_sym).sum).sum
  have hC0 : 0 ≤ C := List.sum_nonneg fun _ ht ↦ by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ht
    exact List.sum_nonneg fun _ hs ↦ by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
      exact mul_nonneg (hC_sp0 s t.1) (apply_nonneg _ _)
  refine ⟨N, C, hC0, fun k ↦ ?_⟩
  refine (Symbol.seminorm_comp_le K α β _ f_sym).trans ?_
  have hattach : ∀ t : List (Fin n) × List (Fin n),
      (S_α.map fun s ↦
        Symbol.seminorm K s.1 t.1 (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) *
          Symbol.seminorm K s.2 t.2 f_sym).sum =
      (S_α.attach.map fun s ↦
        Symbol.seminorm K s.1.1 t.1 (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) *
          Symbol.seminorm K s.1.2 t.2 f_sym).sum := fun t ↦
    congrArg List.sum (List.attach_map_val (l := S_α)).symm
  calc (β.sublists'.revzip.map fun t ↦ (S_α.map fun s ↦
          Symbol.seminorm K s.1 t.1 (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) *
            Symbol.seminorm K s.2 t.2 f_sym).sum).sum
      = (β.sublists'.revzip.map fun t ↦ (S_α.attach.map fun s ↦
          Symbol.seminorm K s.1.1 t.1 (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)) *
            Symbol.seminorm K s.1.2 t.2 f_sym).sum).sum := by
        refine congrArg List.sum (List.map_congr_left fun t _ ↦ hattach t)
    _ ≤ (β.sublists'.revzip.map fun t ↦ (S_α.attach.map fun s ↦
          (C_sp s t.1 * k.cNorm hΩ N) * Symbol.seminorm K s.1.2 t.2 f_sym).sum).sum := by
        refine List.sum_le_sum fun t _ ↦ List.sum_le_sum fun s _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hC_sp s t.1 k) (apply_nonneg _ _)
    _ = C * k.cNorm hΩ N := by
        have hrow : ∀ t : List (Fin n) × List (Fin n),
            (S_α.attach.map fun s ↦
              (C_sp s t.1 * k.cNorm hΩ N) * Symbol.seminorm K s.1.2 t.2 f_sym).sum =
            (S_α.attach.map fun s ↦
              C_sp s t.1 * Symbol.seminorm K s.1.2 t.2 f_sym).sum * k.cNorm hΩ N := fun t ↦ by
          have hr : (fun s : {s : List (Fin n) × List (Fin n) // s ∈ S_α} ↦
              (C_sp s t.1 * k.cNorm hΩ N) * Symbol.seminorm K s.1.2 t.2 f_sym) =
              fun s ↦ (C_sp s t.1 * Symbol.seminorm K s.1.2 t.2 f_sym) *
                k.cNorm hΩ N := funext fun s ↦ by ring
          rw [hr, ← List.sum_map_mul_right]
        dsimp only [C]
        simp_rw [hrow, ← List.sum_map_mul_right]

/-- Uniform a.e. `Symbol.seminorm` bound for a separated random symbol
`(Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz (k s) η)).comp f_sym`. -/
theorem exists_ae_seminorm_separated_le {n : ℕ} {d : ℝ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} {k : 𝒳 → SmoothOnClosure Ω}
    (hk : IsUniformlyCNBounded hΩ μ k) (K : Compacts (CoordinateSpace n))
    (η : 𝓓(Ω, ℝ)) (f_sym : Symbol n ℂ ℂ d) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂μ,
      Symbol.seminorm K α β ((Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz (k s) η)).comp f_sym) ≤
        C := by
  obtain ⟨N, C₀, hC₀, hbd⟩ := exists_seminorm_ofSpatialSchwartz_comp_le hΩ K η f_sym α β
  obtain ⟨B, hB⟩ := hk.2 N
  refine ⟨C₀ * max 0 B, mul_nonneg hC₀ (le_max_left 0 B), ?_⟩
  filter_upwards [hB] with s hs
  exact (hbd (k s)).trans (mul_le_mul_of_nonneg_left (hs.trans (le_max_right 0 B)) hC₀)

end SeminormBounds

/-! ### 4. Weak Expectation (Fubini) for Separated Quantized Symbols -/

section WeakExpectationSeparated

private lemma quantizeSchwartzValue_separated_eq {n : ℕ} {d : ℝ}
    {Ω : Opens (CoordinateSpace n)} (k : SmoothOnClosure Ω) (η : 𝓓(Ω, ℝ))
    (f_sym : Symbol n ℂ ℂ d) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue
        ((Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz k η)).comp f_sym).coefficient u x =
      (((k.eval x * η x : ℝ) : ℂ)) * quantizeSchwartzValue f_sym.coefficient u x := by
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [Symbol.coefficient_comp, Symbol.coefficient_ofSpatialSchwartz, mulSmoothSchwartz_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Circle.smul_def]
  ring

private lemma inner_inclusion_quantizeSobolev_left_eq {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    (a : Symbol n ℂ ℂ d) (ha : a.HasCompactSpatialSupport) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    inner ℂ
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
          (a.quantizeSobolev ha 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) =
      star (∫ x, star (v x) * quantizeSchwartzValue a.coefficient u x) := by
  have hinner :
      inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)
          (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
            (a.quantizeSobolev ha 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))) =
        ∫ x, star (v x) * quantizeSchwartzValue a.coefficient u x := by
    rw [← BesselPotentialSpace.inner_toLp_toLp, L2.inner_def,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    have hto : (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
        (a.quantizeSobolev ha 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))).toLp =ᵐ[volume]
        quantizeSchwartzValue a.coefficient u := by
      set w := BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d)
        (a.quantizeSobolev ha 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
      have hf := ha.memLp_quantizeSchwartzValue u 2
      have hdistr :
          (w.toLp : 𝓢'(CoordinateSpace n, ℂ)) = (hf.toLp _ : 𝓢'(CoordinateSpace n, ℂ)) := by
        ext φ
        have h := w.bessel_toDistr_eq_toLp
        rw [TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply] at h
        rw [← h, BesselPotentialSpace.toDistr_inclusion,
          Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
          Lp.toTemperedDistribution_apply]
        exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp only [hx, smul_eq_mul])
      exact (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure (CoordinateSpace n))) (p := 2))
        (by simpa only [ContinuousLinearMap.coe_coe,
          Lp.toTemperedDistributionCLM_apply] using hdistr)
        ▸ hf.coeFn_toLp)
    refine integral_congr_ae ?_
    filter_upwards [v.coeFn_toLp 2 volume, hto] with x hxv hxw
    rw [hxv, hxw, RCLike.inner_apply', starRingEnd_apply]
  rw [← inner_conj_symm, hinner, Complex.star_def]

private lemma measurable_prod_eval_mul {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {𝒳 : Type*} [MeasurableSpace 𝒳] {k : 𝒳 → SmoothOnClosure Ω}
    (hk : Measurable k) (η : 𝓓(Ω, ℝ)) :
    Measurable fun p : 𝒳 × CoordinateSpace n ↦ (k p.1).eval p.2 * η p.2 := by
  have hcont : Continuous fun p : SmoothOnClosure Ω × CoordinateSpace n ↦
      p.1.eval p.2 * η p.2 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨q₀, x₀⟩
    by_cases hx₀ : x₀ ∈ tsupport (η : CoordinateSpace n → ℝ)
    · have hxΩ : x₀ ∈ (Ω : Set (CoordinateSpace n)) := η.tsupport_subset hx₀
      obtain ⟨K, ⟨hK_nhds, hK_cpt⟩, hK_sub⟩ :=
        (compact_basis_nhds x₀).mem_iff.mp (Ω.isOpen.mem_nhds hxΩ)
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
      let ιK : C(K, closure (SetLike.coe Ω)) :=
        ⟨fun x ↦ ⟨x.1, subset_closure (hK_sub x.2)⟩, continuous_subtype_val.subtype_mk _⟩
      have hcomp : Continuous fun q : SmoothOnClosure Ω ↦ q.toContinuousMap.comp ιK :=
        (ContinuousMap.continuous_precomp ιK).comp SmoothOnClosure.continuous_toContinuousMap
      have hevalK : Continuous fun p : SmoothOnClosure Ω × K ↦
          (p.1.toContinuousMap.comp ιK) p.2 :=
        continuous_eval.comp ((hcomp.comp continuous_fst).prodMk continuous_snd)
      have hOn : ContinuousOn (fun p : SmoothOnClosure Ω × CoordinateSpace n ↦ p.1.eval p.2)
          (Set.univ ×ˢ K) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hmap : Continuous
            fun p : (Set.univ ×ˢ K : Set (SmoothOnClosure Ω × CoordinateSpace n)) ↦
              ((p.1.1, ⟨p.1.2, p.2.2⟩) : SmoothOnClosure Ω × K) :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.2)
        refine (hevalK.comp hmap).congr fun p ↦ ?_
        exact (SmoothOnClosure.eval_of_mem_closure _
          (subset_closure (hK_sub p.2.2))).symm
      have hAt : ContinuousAt (fun p : SmoothOnClosure Ω × CoordinateSpace n ↦ p.1.eval p.2)
          (q₀, x₀) :=
        hOn.continuousAt (by rw [nhds_prod_eq]; exact Filter.prod_mem_prod Filter.univ_mem hK_nhds)
      exact hAt.mul (η.contDiff.continuous.continuousAt.comp continuousAt_snd)
    · have hzero : (fun p : SmoothOnClosure Ω × CoordinateSpace n ↦ p.1.eval p.2 * η p.2) =ᶠ[
          𝓝 (q₀, x₀)] 0 := by
        have hopen : IsOpen
            ((Set.univ : Set (SmoothOnClosure Ω)) ×ˢ (tsupport (η : CoordinateSpace n → ℝ))ᶜ) :=
          isOpen_univ.prod (isClosed_tsupport _).isOpen_compl
        filter_upwards [hopen.mem_nhds ⟨trivial, hx₀⟩] with p hp
        simp [image_eq_zero_of_notMem_tsupport hp.2]
      exact continuousAt_const.congr_of_eventuallyEq hzero
  exact hcont.measurable.comp ((hk.comp measurable_fst).prodMk measurable_snd)

/-- Weak expectation (Fubini) identity for separated quantized symbols `(mulSmoothSchwartz (k s) η)
• f_sym` under `IsUniformlyCNBounded`. -/
theorem inner_quantizeSobolev_separated_expectation {n : ℕ} {d : ℝ} (hd : d ≤ 0)
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ]
    {k : 𝒳 → SmoothOnClosure Ω} (hk : IsUniformlyCNBounded hΩ μ k)
    (η : 𝓓(Ω, ℝ)) (f_sym : Symbol n ℂ ℂ d) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    let S : 𝒳 → Symbol n ℂ ℂ (0 + d) := fun s ↦
      (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz (k s) η)).comp f_sym
    let SBar : Symbol n ℂ ℂ (0 + d) :=
      (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz (meanSmoothOnClosure hΩ hk) η)).comp f_sym
    let hS : ∀ s, (S s).HasCompactSpatialSupport := fun s ↦
      (Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ
        (hasCompactSupport_mulSmoothSchwartz (k s) η)).comp_right f_sym
    let hSBar : SBar.HasCompactSpatialSupport :=
      (Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ
        (hasCompactSupport_mulSmoothSchwartz (meanSmoothOnClosure hΩ hk) η)).comp_right f_sym
    Integrable (fun s ↦ inner ℂ
      ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (0 + d)) ∘L
        (S s).quantizeSobolev (hS s) 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)) μ ∧
    inner ℂ
      ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (0 + d)) ∘L
        SBar.quantizeSobolev hSBar 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) =
      ∫ s, inner ℂ
        ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (0 + d)) ∘L
          (S s).quantizeSobolev (hS s) 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) ∂μ := by
  intro S SBar hS hSBar
  have hd' : 0 + d ≤ 0 := by linarith
  let g : CoordinateSpace n → ℂ := fun x ↦
    star (v x) * quantizeSchwartzValue f_sym.coefficient u x
  have hg_cont : Continuous g :=
    (v.continuous.star).mul (f_sym.continuous_quantizeSchwartzValue_coefficient u)
  have hrew : ∀ q : SmoothOnClosure Ω,
      let Sq := (Symbol.ofSpatialSchwartz ℂ (mulSmoothSchwartz q η)).comp f_sym
      let hSq := (Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ
        (hasCompactSupport_mulSmoothSchwartz q η)).comp_right f_sym
      inner ℂ ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (0 + d)) ∘L
          Sq.quantizeSobolev hSq 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) =
        ∫ x, (((q.eval x * η x : ℝ) : ℂ) * star (g x)) ∂volume := fun q ↦ by
    dsimp only [ContinuousLinearMap.comp_apply]
    rw [inner_inclusion_quantizeSobolev_left_eq hd' _ _ u v]
    simp_rw [quantizeSchwartzValue_separated_eq q η f_sym u, g]
    have hmul : (fun x ↦ star (v x) * (((q.eval x * η x : ℝ) : ℂ) *
        quantizeSchwartzValue f_sym.coefficient u x)) =
        fun x ↦ (((q.eval x * η x : ℝ) : ℂ) *
          (star (v x) * quantizeSchwartzValue f_sym.coefficient u x)) := funext fun x ↦ by ring
    rw [hmul, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal]
  obtain ⟨B, hB⟩ := hk.2 0
  let B₀ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left 0 B
  let F : 𝒳 × CoordinateSpace n → ℂ := fun p ↦ (((k p.1).eval p.2 * η p.2 : ℝ) : ℂ) * star (g p.2)
  have hF_meas_strict : Measurable F :=
    (Complex.ofRealCLM.continuous.measurable.comp (measurable_prod_eval_mul hk.1 η)).mul
      (hg_cont.star.measurable.comp measurable_snd)
  have hF_meas : AEStronglyMeasurable F (μ.prod volume) := hF_meas_strict.aestronglyMeasurable
  have hF_prod : Integrable F (μ.prod volume) := by
    have hbound_int : Integrable (fun p : 𝒳 × CoordinateSpace n ↦ B₀ * |η p.2| * ‖g p.2‖)
        (μ.prod volume) := by
      have h1 : Integrable (fun _ : 𝒳 ↦ (1 : ℝ)) μ := integrable_const 1
      have h2 : Integrable (fun x : CoordinateSpace n ↦ B₀ * |η x| * ‖g x‖) volume := by
        have hcont : Continuous fun x ↦ B₀ * |η x| * ‖g x‖ :=
          (continuous_const.mul η.contDiff.continuous.abs).mul hg_cont.norm
        exact hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.intro η.hasCompactSupport.isCompact fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport hx])
      simpa using h1.mul_prod h2
    refine hbound_int.mono' hF_meas ?_
    have hae : ∀ᵐ s ∂μ, ∀ x, ‖F (s, x)‖ ≤ B₀ * |η x| * ‖g x‖ := by
      filter_upwards [hB] with s hs x
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, norm_star, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        (norm_nonneg _)
      by_cases hx : x ∈ closure (Ω : Set (CoordinateSpace n))
      · rw [SmoothOnClosure.eval_of_mem_closure _ hx]
        exact ((k s).abs_apply_le_cNorm hΩ 0 ⟨x, hx⟩).trans (hs.trans (le_max_right 0 B))
      · rw [SmoothOnClosure.eval_of_notMem_closure _ hx, abs_zero]
        exact hB₀
    exact (Measure.ae_prod_iff_ae_ae (p := fun p ↦ ‖F p‖ ≤ B₀ * |η p.2| * ‖g p.2‖)
      (measurableSet_le hF_meas_strict.norm ((measurable_const.mul
        (η.contDiff.continuous.abs.measurable.comp measurable_snd)).mul
          (hg_cont.norm.measurable.comp measurable_snd)))).mpr
      (hae.mono fun _ hs ↦ .of_forall hs)
  have hF_prod' : Integrable (Function.uncurry fun s x ↦ F (s, x)) (μ.prod volume) :=
    hF_prod.congr (.of_forall fun p ↦ by cases p; rfl)
  have hswap := integral_integral_swap hF_prod'
  have hInt_s : Integrable (fun s ↦ ∫ x, F (s, x) ∂volume) μ := hF_prod.integral_prod_left
  dsimp only [F] at hInt_s hswap
  have hEq_s : (fun s ↦ inner ℂ
      ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (0 + d)) ∘L
        (S s).quantizeSobolev (hS s) 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)) =
      fun s ↦ ∫ x, (((k s).eval x * η x : ℝ) : ℂ) * star (g x) ∂volume :=
    funext fun s ↦ hrew (k s)
  have hEq_bar : inner ℂ
      ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - (0 + d)) ∘L
        SBar.quantizeSobolev hSBar 0) (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) =
      ∫ x, (((meanSmoothOnClosure hΩ hk).eval x * η x : ℝ) : ℂ) * star (g x) ∂volume :=
    hrew (meanSmoothOnClosure hΩ hk)
  rw [hEq_s, hEq_bar]
  refine ⟨hInt_s, ?_⟩
  rw [hswap]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_mul_const]
  congr 1
  have hmean : (meanSmoothOnClosure hΩ hk).eval x * η x = ∫ s, (k s).eval x * η x ∂μ := by
    rw [integral_mul_const, meanSmoothOnClosure_eval]
  rw [hmean]
  have hint_x : Integrable (fun s ↦ (k s).eval x * η x) μ := (integrable_const (B₀ * |η x|)).mono'
    (((SmoothOnClosure.continuous_eval_pt x).measurable.comp hk.1).mul_const (η x)
      |>.aestronglyMeasurable)
    (hB.mono fun s hs ↦ by
      change |(k s).eval x * η x| ≤ B₀ * |η x|
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hx : x ∈ closure (Ω : Set (CoordinateSpace n))
      · rw [SmoothOnClosure.eval_of_mem_closure _ hx]
        exact ((k s).abs_apply_le_cNorm hΩ 0 ⟨x, hx⟩).trans (hs.trans (le_max_right 0 B))
      · rw [SmoothOnClosure.eval_of_notMem_closure _ hx, abs_zero]
        exact hB₀)
  exact (Complex.ofRealCLM.integral_comp_comm hint_x).symm

end WeakExpectationSeparated

end Papers.arxiv_2605_20004
