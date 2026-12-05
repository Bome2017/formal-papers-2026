module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lakshmi Lavanya, "Differentiation and
   Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group",
   arXiv:2610.40508, https://arxiv.org/abs/2610.40508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Krukowski's Characterizations of the Fourier Transform on ℝ and LCA Groups

This module formalizes Section 1 (lines 54--128) of R. Lakshmi Lavanya,
*Differentiation and Shift Property Characterisations of the Group Fourier Transform on the
Heisenberg Group* (`arXiv:2610.40508`), establishing Krukowski's two characterizations of the
Fourier transform on $\mathbb{R}$ and on locally compact abelian (LCA) groups.

## Main declarations

- **Real-line differentiation characterization**:
  - `IsDiracDeltaSeqR`: $C_c^1(\mathbb{R})$ Dirac delta sequences supported in
    $[-1/(k+1), 1/(k+1)]$, nonnegative, even, and of integral one.
  - `HasDiracDeltaPropR`, `IsIntegralTransformWithKernel`, `HasTimeDiffPropR`: the Dirac delta
    property, integral transform representation with bounded continuous kernel differentiable in the
    first variable, and the time differentiation property $T(f')(y) = 2\pi i y \, T(f)(y)$.
  - `krukowski_diff_char`: every integral transform $T : L^1(\mathbb{R}) \to C^b(\mathbb{R})$
    satisfying the time differentiation property and Dirac delta property equals the Euclidean
    Fourier transform $T(f)(y) = \int_{\mathbb{R}} e^{-2\pi i x y} f(x) \, dx$.
  - `exists_isDiracDeltaSeqR`, `fourierTransformCLM_isIntegralTransformWithKernel`,
    `fourierTransformCLM_hasTimeDiffPropR`, `fourierTransformCLM_hasDiracDeltaPropR`,
    `fourierTransformCLM_krukowski_witness`: non-vacuity and concrete verification for
    `Real.Lp.fourierTransformCLM ℝ ℂ`.
- **LCA group shift characterization**:
  - `IsDiracDeltaFamilyLCA`: symmetric compactly supported continuous approximate identities
    $(\delta_U)_U$ indexed by open identity neighborhoods on an LCA group $G$.
  - `HasDiracDeltaPropLCA`, `HasTimeShiftPropLCA`: the Dirac delta property and left-translation
    covariance $T(L_x f)(\chi) = \overline{\chi(x)} \, T(f)(\chi)$ on $L^1(G, \mu)$.
  - `krukowski_shift_char`: every continuous linear map
    $T : L^1(G, \mu) \to C^b(\widehat{G})$ (for a regular Haar measure $\mu$) satisfying the time
    shift property and Dirac delta property equals the LCA Fourier transform
    $T(f)(\chi) = \int_G f(x) \overline{\chi(x)} \, d\mu(x)$.
  - `exists_isDiracDeltaFamilyLCA`, `l1FourierTransformCLM`,
    `l1FourierTransformCLM_hasTimeShiftPropLCA`, `l1FourierTransformCLM_hasDiracDeltaPropLCA`,
    `circle_l1FourierTransformCLM_witness`: inhabitation of Dirac delta families and concrete
    witnesses on general LCA groups and on `Circle`.

## Source correspondence

- `Diiferentiation_and_Shift_Characterisations.tex`, Section 1 (lines 54--128):
  - `def:diracseq` (lines 56--64): `IsDiracDeltaSeqR` (indexed over `k : ℕ` with support radius
    `1 / ((k : ℝ) + 1)`).
  - Definition 1.2 (lines 66--71): `HasDiracDeltaPropR`.
  - Definition 1.3 (lines 75--84): `IsIntegralTransformWithKernel`, `HasTimeDiffPropR`.
  - `thm:kruk` (lines 85--95): `krukowski_diff_char`.
  - `def:diracfam` (lines 100--108): `IsDiracDeltaFamilyLCA` (including the support condition
    `tsupport (δ U) ⊆ U.1`, matching Krukowski [Krukowski2] and Definition 3.1 of the source,
    which is required for the shift characterization).
  - Definition 1.6 & `eq:ktransln` (lines 110--124): `HasDiracDeltaPropLCA`, `HasTimeShiftPropLCA`.
  - Theorem 1.7 (lines 118--128): `krukowski_shift_char` (with `[μ.Regular]` making the standard
    Radon Haar measure assumption explicit on non-second-countable LCA groups).

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace Papers.arxiv_2610_40508

/-! ### Real-Line Differentiation Characterization -/

section RealLine

/-- A sequence `δ : ℕ → ℝ → ℝ` is a Dirac delta sequence on `ℝ` if each `δ k` is `C¹` with
compact support contained in `[-1 / (k + 1), 1 / (k + 1)]`, nonnegative, even, and integrates
to `1`. -/
structure IsDiracDeltaSeqR (δ : ℕ → ℝ → ℝ) : Prop where
  /-- Each `δ k` is continuously differentiable. -/
  contDiff : ∀ k, ContDiff ℝ 1 (δ k)
  /-- Each `δ k` has compact support. -/
  hasCompactSupport : ∀ k, HasCompactSupport (δ k)
  /-- The closed support of `δ k` is contained in `[-1 / (k + 1), 1 / (k + 1)]`. -/
  tsupport_subset : ∀ k, tsupport (δ k) ⊆ Set.Icc (-1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1))
  /-- Each `δ k` is nonnegative everywhere. -/
  nonneg : ∀ k x, 0 ≤ δ k x
  /-- Each `δ k` is even. -/
  symm : ∀ k x, δ k (-x) = δ k x
  /-- Each `δ k` has integral `1`. -/
  integral_eq_one : ∀ k, ∫ x, δ k x = 1

/-- Unfolding characterization of `IsDiracDeltaSeqR`. -/
theorem isDiracDeltaSeqR_iff (δ : ℕ → ℝ → ℝ) :
    IsDiracDeltaSeqR δ ↔
      (∀ k, ContDiff ℝ 1 (δ k)) ∧
      (∀ k, HasCompactSupport (δ k)) ∧
      (∀ k, tsupport (δ k) ⊆ Set.Icc (-1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1))) ∧
      (∀ k x, 0 ≤ δ k x) ∧
      (∀ k x, δ k (-x) = δ k x) ∧
      (∀ k, ∫ x, δ k x = 1) :=
  ⟨fun h ↦ ⟨h.contDiff, h.hasCompactSupport, h.tsupport_subset, h.nonneg, h.symm,
      h.integral_eq_one⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Each term of a real-line Dirac delta sequence is integrable. -/
theorem IsDiracDeltaSeqR.integrable {δ : ℕ → ℝ → ℝ} (hδ : IsDiracDeltaSeqR δ) (k : ℕ) :
    Integrable (δ k) :=
  (hδ.contDiff k).continuous.integrable_of_hasCompactSupport (hδ.hasCompactSupport k)

/-- The complex coercion of each term of a real-line Dirac delta sequence is integrable. -/
theorem IsDiracDeltaSeqR.integrable_ofReal {δ : ℕ → ℝ → ℝ} (hδ : IsDiracDeltaSeqR δ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (δ k x : ℂ)) :=
  (hδ.integrable k).ofReal

/-- A map `T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)` satisfies the Dirac delta property on `ℝ`
if there exists a Dirac delta sequence `δ` such that `T (δ k) y → 1` as `k → ∞` for every
`y : ℝ`. -/
def HasDiracDeltaPropR (T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)) : Prop :=
  ∃ δ : ℕ → ℝ → ℝ, ∃ hδ : IsDiracDeltaSeqR δ,
    ∀ y : ℝ, Tendsto (fun k ↦ T ((hδ.integrable_ofReal k).toL1 (fun x : ℝ ↦ (δ k x : ℂ))) y)
      atTop (𝓝 1)

/-- Definitional unfolding of `HasDiracDeltaPropR`. -/
theorem hasDiracDeltaPropR_def (T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)) :
    HasDiracDeltaPropR T ↔
      ∃ δ : ℕ → ℝ → ℝ, ∃ hδ : IsDiracDeltaSeqR δ,
        ∀ y : ℝ, Tendsto (fun k ↦ T ((hδ.integrable_ofReal k).toL1 (fun x : ℝ ↦ (δ k x : ℂ))) y)
          atTop (𝓝 1) :=
  Iff.rfl

/-- A map `T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)` is an integral transform with kernel
`K : ℝ × ℝ → ℂ` if `K` is continuous, bounded, differentiable in the first variable, and
represents `T` via `T f y = ∫ x, K (x, y) * f x`. -/
structure IsIntegralTransformWithKernel
    (T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)) (K : ℝ × ℝ → ℂ) : Prop where
  /-- The kernel `K` is jointly continuous. -/
  continuous_kernel : Continuous K
  /-- The kernel `K` is bounded on `ℝ × ℝ`. -/
  bddAbove_kernel : BddAbove (Set.range fun p ↦ ‖K p‖)
  /-- For each fixed `y`, `x ↦ K (x, y)` is differentiable. -/
  differentiable_fst : ∀ y, Differentiable ℝ (fun x ↦ K (x, y))
  /-- Integral representation of `T`. -/
  integral_eq : ∀ (f : Lp ℂ 1 (volume : Measure ℝ)) (y : ℝ), T f y = ∫ x : ℝ, K (x, y) * f x

/-- Unfolding characterization of `IsIntegralTransformWithKernel`. -/
theorem isIntegralTransformWithKernel_iff
    (T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)) (K : ℝ × ℝ → ℂ) :
    IsIntegralTransformWithKernel T K ↔
      Continuous K ∧ BddAbove (Set.range fun p ↦ ‖K p‖) ∧
      (∀ y, Differentiable ℝ (fun x ↦ K (x, y))) ∧
      (∀ (f : Lp ℂ 1 (volume : Measure ℝ)) (y : ℝ), T f y = ∫ x : ℝ, K (x, y) * f x) :=
  ⟨fun h ↦ ⟨h.continuous_kernel, h.bddAbove_kernel, h.differentiable_fst, h.integral_eq⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Evaluation of an integral transform on an integrable function `g : ℝ → ℂ`. -/
theorem IsIntegralTransformWithKernel.integral_toL1
    {T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)} {K : ℝ × ℝ → ℂ}
    (hK : IsIntegralTransformWithKernel T K) {g : ℝ → ℂ} (hg : Integrable g) (y : ℝ) :
    T (hg.toL1 g) y = ∫ x : ℝ, K (x, y) * g x := by
  rw [hK.integral_eq]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toL1] with x hx
  rw [hx]

/-- A map `T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)` satisfies the time differentiation
property on `ℝ` if `T (deriv f) y = (2 * π * i * y) * T f y` for every `f ∈ C_c¹(ℝ, ℂ)` and
`y : ℝ`. -/
def HasTimeDiffPropR (T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)) : Prop :=
  ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) (y : ℝ),
    T (((hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv).toL1 (deriv f)) y =
      (2 * Real.pi * Complex.I * y) *
        T ((hf.continuous.integrable_of_hasCompactSupport hcs).toL1 f) y

/-- Definitional unfolding of `HasTimeDiffPropR`. -/
theorem hasTimeDiffPropR_def (T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)) :
    HasTimeDiffPropR T ↔
      ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) (y : ℝ),
        T (((hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport
            hcs.deriv).toL1 (deriv f)) y =
          (2 * Real.pi * Complex.I * y) *
            T ((hf.continuous.integrable_of_hasCompactSupport hcs).toL1 f) y :=
  Iff.rfl

private theorem tendsto_integral_exp_mul_diracSeqR {δ : ℕ → ℝ → ℝ} (hδ : IsDiracDeltaSeqR δ)
    (y : ℝ) :
    Tendsto (fun k ↦ ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) *
        (δ k x : ℂ))
      atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont : Continuous fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) := by
    fun_prop
  have hnhds : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ),
      ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) - 1‖ < ε := by
    have h0 : Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (y : ℂ)) = 1 := by simp
    have htend := ((hcont.continuousAt (x := 0)).tendsto).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [htend] with x hx
    simpa [h0, dist_eq_norm] using hx
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp hnhds
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  rw [eventually_atTop]
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle : 1 / ((k : ℝ) + 1) < r := by
    calc 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < r := hN
  have hint_exp : Integrable (fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) * (δ k x : ℂ)) := by
    refine ((hδ.integrable_ofReal k).norm).mono' (hcont.aestronglyMeasurable.mul
      (hδ.integrable_ofReal k).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
      rw [show -2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) =
          ((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hnorm1, one_mul]
  have hint_one : ∫ x : ℝ, (δ k x : ℂ) = 1 := by
    have h1 := Complex.ofRealCLM.integral_comp_comm (hδ.integrable k)
    exact h1.trans (by simp [hδ.integral_eq_one k])
  have hsub : (∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) *
        (δ k x : ℂ)) - 1 =
      ∫ x : ℝ, (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) - 1) *
        (δ k x : ℂ) := by
    conv_lhs => rw [← hint_one, ← integral_sub hint_exp (hδ.integrable_ofReal k)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [dist_eq_norm, hsub]
  have hbound : ∃ η < ε, ∀ x : ℝ,
      ‖(Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) - 1) * (δ k x : ℂ)‖ ≤
        η * δ k x := by
    by_cases hne : (tsupport (δ k)).Nonempty
    · let S := Set.Icc (-1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1))
      have hsup : ∃ η < ε, ∀ x ∈ S,
          ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) - 1‖ ≤ η := by
        have hcomp : IsCompact S := isCompact_Icc
        have hneS : S.Nonempty := ⟨0, by
          simp only [S, Set.mem_Icc]
          constructor
          · exact div_nonpos_iff.mpr (Or.inr ⟨by norm_num, by positivity⟩)
          · positivity⟩
        obtain ⟨x₀, hx₀, hx₀max⟩ := hcomp.exists_isMaxOn hneS
          (hcont.sub continuous_const).norm.continuousOn
        refine ⟨‖Complex.exp (-2 * Real.pi * Complex.I * (x₀ : ℂ) * (y : ℂ)) - 1‖, ?_,
          fun x hx ↦ hx₀max hx⟩
        apply hr_ball
        rw [Real.dist_eq, sub_zero, abs_lt]
        have hneg : -1 / ((k : ℝ) + 1) = -(1 / ((k : ℝ) + 1)) := by ring
        exact ⟨by linarith [hx₀.1, hneg], by linarith [hx₀.2]⟩
      obtain ⟨η, hη, hηS⟩ := hsup
      refine ⟨η, hη, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport (δ k)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hδ.nonneg k x)]
        exact mul_le_mul_of_nonneg_right (hηS x (hδ.tsupport_subset k hx)) (hδ.nonneg k x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · refine ⟨0, hε, fun x ↦ ?_⟩
      have hx : x ∉ tsupport (δ k) := fun h ↦ hne ⟨x, h⟩
      simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨η, hη_lt, hη_le⟩ := hbound
  have hint_sub : Integrable (fun x : ℝ ↦
      (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) - 1) * (δ k x : ℂ)) :=
    (hint_exp.sub (hδ.integrable_ofReal k)).congr (.of_forall fun x ↦ by
      dsimp only
      rw [Pi.sub_apply]
      ring)
  calc ‖∫ x : ℝ, (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) - 1) *
          (δ k x : ℂ)‖
      ≤ ∫ x : ℝ, ‖(Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) - 1) *
          (δ k x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, η * δ k x :=
        integral_mono hint_sub.norm ((hδ.integrable k).const_mul η) hη_le
    _ = η * ∫ x : ℝ, δ k x := integral_const_mul η _
    _ = η := by rw [hδ.integral_eq_one k, mul_one]
    _ < ε := hη_lt

/-- **Krukowski's Differentiation Characterization on `ℝ`**: any integral transform
`T : L¹(ℝ) → C^b(ℝ)` satisfying the time differentiation property and the Dirac delta property
coincides with the Euclidean Fourier transform
`T f y = ∫ x, Complex.exp (-2 * Real.pi * Complex.I * x * y) * f x`. -/
theorem krukowski_diff_char
    {T : Lp ℂ 1 (volume : Measure ℝ) → (ℝ →ᵇ ℂ)} {K : ℝ × ℝ → ℂ}
    (hK : IsIntegralTransformWithKernel T K)
    (hdiff : HasTimeDiffPropR T)
    (hdelta : HasDiracDeltaPropR T) :
    ∀ (f : Lp ℂ 1 (volume : Measure ℝ)) (y : ℝ),
      T f y = ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) * f x := by
  have hker : ∀ x y : ℝ, K (x, y) = Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) := by
    intro x y
    let u : ℝ → ℂ := fun t ↦ K (t, y)
    have hu_cont : Continuous u := hK.continuous_kernel.comp (continuous_id.prodMk continuous_const)
    let c : ℂ := 2 * Real.pi * Complex.I * y
    let G : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, c * u s
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (c * u t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right ((hu_cont.const_mul c).intervalIntegrable 0 t)
        ((hu_cont.const_mul c).stronglyMeasurableAtFilter _ _) (hu_cont.const_mul c).continuousAt
    have hconst_R : ∀ R : ℝ, 0 < R → ∃ k : ℂ, EqOn (fun t ↦ u t + G t) (fun _ ↦ k)
        (Set.Ioo (-R) R) := by
      intro R hR
      have hcont_uG : Continuous fun t ↦ u t + G t :=
        hu_cont.add (continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt)
      refine hcont_uG.continuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero
        fun ψ hψ hψsupp ↦ ?_
      have hψ_comp : HasCompactSupport ψ := isCompact_Icc.of_isClosed_subset
        (isClosed_tsupport ψ) (hψsupp.trans Set.Ioo_subset_Icc_self)
      let f : ℝ → ℂ := fun t ↦ (ψ t : ℂ)
      have hf_cd : ContDiff ℝ 1 f :=
        (Complex.ofRealCLM.contDiff.comp hψ).of_le (by simp)
      have hf_cs : HasCompactSupport f := hψ_comp.comp_left Complex.ofReal_zero
      have hf_deriv : deriv f = fun t ↦ Complex.ofReal (deriv ψ t) := by
        ext t
        have hdψ := (hψ.differentiable (by simp) t).hasDerivAt
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdψ
        simpa [f, Function.comp_def] using hcomp.deriv
      have hdiff_eval := hdiff f hf_cd hf_cs y
      rw [hK.integral_toL1, hK.integral_toL1] at hdiff_eval
      have hG_ibp : ∫ t in (-R)..R, (c * u t) * f t + G t * deriv f t =
          G R * f R - G (-R) * f (-R) :=
        intervalIntegral.integral_deriv_mul_eq_sub
          (fun t _ ↦ hG_deriv t)
          (fun t _ ↦ (hf_cd.differentiable one_ne_zero t).hasDerivAt)
          ((hu_cont.const_mul c).intervalIntegrable _ _)
          ((hf_cd.continuous_deriv le_rfl).intervalIntegrable _ _)
      have hfR : f R = 0 := by
        simp [f, image_eq_zero_of_notMem_tsupport (fun h ↦ (hψsupp h).2.ne rfl)]
      have hfnegR : f (-R) = 0 := by
        simp [f, image_eq_zero_of_notMem_tsupport (fun h ↦ (hψsupp h).1.ne rfl)]
      rw [hfR, hfnegR, mul_zero, mul_zero, sub_zero] at hG_ibp
      have hwhole1 : ∫ t in (-R)..R, (c * u t) * f t + G t * deriv f t =
          ∫ t, (c * u t) * f t + G t * deriv f t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
        have hnot : t ∉ Set.Ioo (-R) R := fun h ↦ ht ⟨h.1, h.2.le⟩
        have hf0 : f t = 0 := by
          simp [f, image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (hψsupp h))]
        have hdf0 : deriv f t = 0 :=
          deriv_of_notMem_tsupport fun h ↦
            hnot (hψsupp (tsupport_comp_subset Complex.ofReal_zero ψ h))
        simp [hf0, hdf0]
      rw [hwhole1] at hG_ibp
      have hint_cu : Integrable (fun t ↦ (c * u t) * f t) :=
        ((hu_cont.const_mul c).mul hf_cd.continuous).integrable_of_hasCompactSupport
          hf_cs.mul_left
      have hint_Gd : Integrable (fun t ↦ G t * deriv f t) :=
        ((continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt).mul
          (hf_cd.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
          hf_cs.deriv.mul_left
      rw [integral_add hint_cu hint_Gd] at hG_ibp
      have hcu_eq : ∫ t, (c * u t) * f t = c * ∫ t, u t * f t := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        ring
      have hud_eq : ∫ t, u t * deriv f t = c * ∫ t, u t * f t := hdiff_eval
      have hint_ud : Integrable (fun t ↦ u t * deriv f t) :=
        (hu_cont.mul (hf_cd.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
          hf_cs.deriv.mul_left
      calc ∫ t, deriv ψ t • (u t + G t)
          = ∫ t, (u t + G t) * deriv f t := by
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            simp only [hf_deriv, Complex.real_smul]
            ring
        _ = ∫ t, (u t * deriv f t + G t * deriv f t) := by
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            ring
        _ = (∫ t, u t * deriv f t) + ∫ t, G t * deriv f t := integral_add hint_ud hint_Gd
        _ = (∫ t, (c * u t) * f t) + ∫ t, G t * deriv f t := by rw [hud_eq, hcu_eq]
        _ = 0 := hG_ibp
    have hu_eq_sub : ∀ t : ℝ, u t + G t = u 0 := by
      intro t
      let R := |t| + 1
      have hR : 0 < R := by positivity
      obtain ⟨k, hk⟩ := hconst_R R hR
      have htR : t ∈ Set.Ioo (-R) R := by
        rw [Set.mem_Ioo]
        exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      have h0R : (0 : ℝ) ∈ Set.Ioo (-R) R := by constructor <;> linarith
      have hG0 : G 0 = 0 := intervalIntegral.integral_same
      have h1 := hk htR
      have h2 := hk h0R
      dsimp only at h1 h2
      rw [hG0, add_zero] at h2
      rw [h1, h2]
    have hu_deriv : ∀ t : ℝ, HasDerivAt u (-c * u t) t := by
      intro t
      have hsub : ∀ s : ℝ, u s = u 0 - G s := fun s ↦ eq_sub_of_add_eq (hu_eq_sub s)
      have hd : HasDerivAt (fun s ↦ u 0 - G s) (-c * u t) t := by
        convert (hasDerivAt_const t (u 0)).sub (hG_deriv t) using 1
        ring
      exact hd.congr_of_eventuallyEq (.of_forall hsub)
    let w : ℝ → ℂ := fun t ↦ Complex.exp (c * t) * u t
    have hw_deriv : ∀ t : ℝ, HasDerivAt w 0 t := by
      intro t
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * s)) (c * Complex.exp (c * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
        simpa [mul_comm] using hlin.cexp
      have hprod := hexp.mul (hu_deriv t)
      convert hprod using 1
      ring
    have hw_const : ∀ t : ℝ, w t = w 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
        (fun s ↦ (hw_deriv s).deriv) t 0
    have hu_formula : ∀ t : ℝ, u t = u 0 * Complex.exp (-c * t) := by
      intro t
      have hwt := hw_const t
      simp only [w, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hwt
      calc u t = Complex.exp (-c * t) * (Complex.exp (c * t) * u t) := by
            rw [← mul_assoc, ← Complex.exp_add]
            have hzero : -c * (t : ℂ) + c * t = 0 := by ring
            rw [hzero, Complex.exp_zero, one_mul]
        _ = Complex.exp (-c * t) * u 0 := by rw [hwt]
        _ = u 0 * Complex.exp (-c * t) := mul_comm _ _
    obtain ⟨δ, hδ, hδ_lim⟩ := hdelta
    have hT_formula : ∀ k : ℕ,
        T ((hδ.integrable_ofReal k).toL1 (fun s : ℝ ↦ (δ k s : ℂ))) y =
          u 0 * ∫ s : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (y : ℂ)) *
            (δ k s : ℂ) := by
      intro k
      rw [hK.integral_toL1 (hδ.integrable_ofReal k) y, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      have hus := hu_formula s
      change u s * (δ k s : ℂ) = _
      rw [hus]
      have harg : -c * (s : ℂ) = -2 * Real.pi * Complex.I * (s : ℂ) * (y : ℂ) := by
        dsimp [c]
        ring
      rw [harg]
      ring
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        u 0 * ∫ s : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (y : ℂ)) *
          (δ k s : ℂ))
        atTop (𝓝 (u 0 * 1)) :=
      tendsto_const_nhds.mul (tendsto_integral_exp_mul_diracSeqR hδ y)
    have hu0 : u 0 = 1 := by
      have heq := tendsto_nhds_unique (hδ_lim y) (hlim_rhs.congr fun k ↦ (hT_formula k).symm)
      simpa using heq.symm
    have hux := hu_formula x
    rw [hu0, one_mul] at hux
    have harg : -c * (x : ℂ) = -2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) := by
      dsimp [c]
      ring
    simpa [u, harg] using hux
  intro f y
  rw [hK.integral_eq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [hker x y]

/-! ### Witnesses on ℝ -/

/-- Auxiliary smooth bump on `ℝ` supported in `[-1 / (k + 1), 1 / (k + 1)]`. -/
def canonicalBumpR (k : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((k : ℝ) + 1))
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hk]
    linarith

/-- Explicit $C_c^1(\mathbb{R})$ Dirac delta sequence constructed from `ContDiffBump`. -/
def canonicalDiracDeltaSeqR (k : ℕ) : ℝ → ℝ :=
  (canonicalBumpR k).normed volume

/-- `canonicalDiracDeltaSeqR` satisfies `IsDiracDeltaSeqR`, proving non-vacuity. -/
theorem isDiracDeltaSeqR_canonical : IsDiracDeltaSeqR canonicalDiracDeltaSeqR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (canonicalBumpR k).contDiff_normed (n := 1)
  · intro k
    exact (canonicalBumpR k).hasCompactSupport_normed
  · intro k
    rw [canonicalDiracDeltaSeqR, (canonicalBumpR k).tsupport_normed_eq, Real.closedBall_eq_Icc,
      zero_sub, zero_add]
    change Set.Icc (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1)) ⊆
      Set.Icc (-1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1))
    rw [neg_div]
  · intro k x
    exact (canonicalBumpR k).nonneg_normed x
  · intro k x
    exact (canonicalBumpR k).normed_neg x
  · intro k
    exact (canonicalBumpR k).integral_normed

/-- Existence of a Dirac delta sequence on `ℝ`. -/
theorem exists_isDiracDeltaSeqR : ∃ δ, IsDiracDeltaSeqR δ :=
  ⟨canonicalDiracDeltaSeqR, isDiracDeltaSeqR_canonical⟩

/-- The Mathlib `L¹(ℝ)` Fourier transform `Real.Lp.fourierTransformCLM ℝ ℂ` is an integral
transform with kernel `(x, y) ↦ exp (-2π i x y)`. -/
theorem fourierTransformCLM_isIntegralTransformWithKernel :
    IsIntegralTransformWithKernel (Real.Lp.fourierTransformCLM ℝ ℂ)
      (fun p : ℝ × ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (p.1 : ℂ) * (p.2 : ℂ))) := by
  refine ⟨by fun_prop, ⟨1, ?_⟩, fun y ↦ by fun_prop, fun f y ↦ ?_⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    dsimp only
    rw [show -2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) =
        ((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  · simp only [Real.Lp.fourierTransformCLM_apply, Real.Lp.fourierTransform_apply,
      Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [show ((-2 * Real.pi * x * y : ℝ) : ℂ) * Complex.I =
        -2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ) by push_cast; ring]

/-- The Mathlib `L¹(ℝ)` Fourier transform satisfies the time differentiation property. -/
theorem fourierTransformCLM_hasTimeDiffPropR :
    HasTimeDiffPropR (Real.Lp.fourierTransformCLM ℝ ℂ) := by
  intro f hf hcs y
  have hK := fourierTransformCLM_isIntegralTransformWithKernel
  rw [hK.integral_toL1, hK.integral_toL1]
  obtain ⟨r, hr_sub⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max r 0 + 1
  have hR : 0 < R := by positivity
  have hts_sub : tsupport f ⊆ Set.Ioo (-R) R := by
    intro x hx
    have hmem : x ∈ Metric.closedBall (0 : ℝ) r := hr_sub hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
    exact ⟨by linarith [hmem.1, le_max_left r 0], by linarith [hmem.2, le_max_left r 0]⟩
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ))
  let c : ℂ := -2 * Real.pi * Complex.I * y
  have he_deriv : ∀ x : ℝ, HasDerivAt e (c * e x) x := by
    intro x
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    have hcexp := hlin.cexp
    have he_eq : (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) = e := by
      ext s
      dsimp [e, c]
      ring_nf
    rw [he_eq] at hcexp
    convert hcexp using 1
    dsimp [e, c]
    ring_nf
  have he_cont : Continuous e := by dsimp [e]; fun_prop
  have h_ibp : ∫ x in (-R)..R, e x * deriv f x =
      e R * f R - e (-R) * f (-R) - ∫ x in (-R)..R, (c * e x) * f x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ he_deriv x)
      (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
      ((he_cont.const_mul c).intervalIntegrable _ _)
      ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hfR : f R = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hts_sub h).2.ne rfl
  have hfnegR : f (-R) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hts_sub h).1.ne rfl
  rw [hfR, hfnegR, mul_zero, mul_zero, sub_zero, zero_sub] at h_ibp
  have hwhole_lhs : ∫ x in (-R)..R, e x * deriv f x = ∫ x : ℝ, e x * deriv f x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ Set.Ioo (-R) R := fun h ↦ hx ⟨h.1, h.2.le⟩
    have hdx : deriv f x = 0 :=
      deriv_of_notMem_tsupport fun h ↦ hnot (hts_sub h)
    simp [hdx]
  have hwhole_rhs : ∫ x in (-R)..R, (c * e x) * f x = ∫ x : ℝ, (c * e x) * f x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ Set.Ioo (-R) R := fun h ↦ hx ⟨h.1, h.2.le⟩
    have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hts_sub h)
    simp [hfx]
  rw [hwhole_lhs, hwhole_rhs] at h_ibp
  rw [h_ibp]
  have hce : ∫ x : ℝ, (c * e x) * f x = c * ∫ x : ℝ, e x * f x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [hce]
  dsimp [c, e]
  ring

/-- The Mathlib `L¹(ℝ)` Fourier transform satisfies the Dirac delta property on `ℝ`. -/
theorem fourierTransformCLM_hasDiracDeltaPropR :
    HasDiracDeltaPropR (Real.Lp.fourierTransformCLM ℝ ℂ) := by
  refine ⟨canonicalDiracDeltaSeqR, isDiracDeltaSeqR_canonical, fun y ↦ ?_⟩
  have hK := fourierTransformCLM_isIntegralTransformWithKernel
  simpa only [hK.integral_toL1] using
    tendsto_integral_exp_mul_diracSeqR isDiracDeltaSeqR_canonical y

/-- End-to-end non-vacuity witness for `krukowski_diff_char` on
`Real.Lp.fourierTransformCLM ℝ ℂ`. -/
theorem fourierTransformCLM_krukowski_witness :
    HasTimeDiffPropR (Real.Lp.fourierTransformCLM ℝ ℂ) ∧
      HasDiracDeltaPropR (Real.Lp.fourierTransformCLM ℝ ℂ) ∧
      (∀ (f : Lp ℂ 1 (volume : Measure ℝ)) (y : ℝ),
        Real.Lp.fourierTransformCLM ℝ ℂ f y =
          ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (y : ℂ)) * f x) :=
  ⟨fourierTransformCLM_hasTimeDiffPropR,
   fourierTransformCLM_hasDiracDeltaPropR,
   krukowski_diff_char
     fourierTransformCLM_isIntegralTransformWithKernel
     fourierTransformCLM_hasTimeDiffPropR
     fourierTransformCLM_hasDiracDeltaPropR⟩

end RealLine

/-! ### Locally Compact Abelian Group Shift Characterization -/

section LCA

/-- A family `(δ U)_U` indexed by open neighborhoods `U` of `1 : G` is a Dirac delta family on a
locally compact abelian group `G` with Haar measure `μ` if each `δ U` is continuous, compactly
supported inside `U`, nonnegative, symmetric (`δ U x⁻¹ = δ U x`), and integrates to `1`. -/
structure IsDiracDeltaFamilyLCA {G : Type*} [One G] [Inv G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G)
    (δ : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} → G → ℝ) : Prop where
  /-- Each `δ U` is continuous. -/
  continuous : ∀ U, Continuous (δ U)
  /-- Each `δ U` has compact support. -/
  hasCompactSupport : ∀ U, HasCompactSupport (δ U)
  /-- Each `δ U` is supported inside `U`. -/
  tsupport_subset : ∀ U, tsupport (δ U) ⊆ U.1
  /-- Each `δ U` is nonnegative. -/
  nonneg : ∀ U x, 0 ≤ δ U x
  /-- Each `δ U` is symmetric under group inversion. -/
  symm : ∀ U x, δ U x⁻¹ = δ U x
  /-- Each `δ U` has integral `1` against `μ`. -/
  integral_eq_one : ∀ U, ∫ x, δ U x ∂μ = 1

/-- Unfolding characterization of `IsDiracDeltaFamilyLCA`. -/
theorem isDiracDeltaFamilyLCA_iff {G : Type*} [One G] [Inv G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G)
    (δ : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} → G → ℝ) :
    IsDiracDeltaFamilyLCA μ δ ↔
      (∀ U, Continuous (δ U)) ∧
      (∀ U, HasCompactSupport (δ U)) ∧
      (∀ U, tsupport (δ U) ⊆ U.1) ∧
      (∀ U x, 0 ≤ δ U x) ∧
      (∀ U x, δ U x⁻¹ = δ U x) ∧
      (∀ U, ∫ x, δ U x ∂μ = 1) :=
  ⟨fun h ↦ ⟨h.continuous, h.hasCompactSupport, h.tsupport_subset, h.nonneg, h.symm,
      h.integral_eq_one⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Each term of an LCA Dirac delta family is integrable against `μ`. -/
theorem IsDiracDeltaFamilyLCA.integrable {G : Type*} [One G] [Inv G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {δ : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} → G → ℝ} (hδ : IsDiracDeltaFamilyLCA μ δ)
    (U : {U : Set G // IsOpen U ∧ (1 : G) ∈ U}) : Integrable (δ U) μ :=
  (hδ.continuous U).integrable_of_hasCompactSupport (hδ.hasCompactSupport U)

/-- The complex coercion of each term of an LCA Dirac delta family is integrable against `μ`. -/
theorem IsDiracDeltaFamilyLCA.integrable_ofReal {G : Type*} [One G] [Inv G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {δ : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} → G → ℝ} (hδ : IsDiracDeltaFamilyLCA μ δ)
    (U : {U : Set G // IsOpen U ∧ (1 : G) ∈ U}) : Integrable (fun x : G ↦ (δ U x : ℂ)) μ :=
  (hδ.integrable U).ofReal

/-- A map `T : Lp ℂ 1 μ → (PontryaginDual G →ᵇ ℂ)` satisfies the Dirac delta property on `G` if
there exists a Dirac delta family `δ` such that `T (δ U) χ → 1` along `atBot` on open
neighborhoods of `1 : G` for every `χ : PontryaginDual G`. -/
def HasDiracDeltaPropLCA {G : Type*} [CommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    (T : Lp ℂ 1 μ → (PontryaginDual G →ᵇ ℂ)) : Prop :=
  ∃ δ : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} → G → ℝ, ∃ hδ : IsDiracDeltaFamilyLCA μ δ,
    ∀ χ : PontryaginDual G,
      Tendsto (fun U ↦ T ((hδ.integrable_ofReal U).toL1 (fun x : G ↦ (δ U x : ℂ))) χ)
        atBot (𝓝 1)

/-- Definitional unfolding of `HasDiracDeltaPropLCA`. -/
theorem hasDiracDeltaPropLCA_def {G : Type*} [CommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    (T : Lp ℂ 1 μ → (PontryaginDual G →ᵇ ℂ)) :
    HasDiracDeltaPropLCA T ↔
      ∃ δ : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} → G → ℝ, ∃ hδ : IsDiracDeltaFamilyLCA μ δ,
        ∀ χ : PontryaginDual G,
          Tendsto (fun U ↦ T ((hδ.integrable_ofReal U).toL1 (fun x : G ↦ (δ U x : ℂ))) χ)
            atBot (𝓝 1) :=
  Iff.rfl

/-- A map `T : Lp ℂ 1 μ → (PontryaginDual G →ᵇ ℂ)` satisfies the time shift property on `G` if
left translation by `x : G` multiplies `T f χ` by `star (χ x : ℂ)`. -/
def HasTimeShiftPropLCA {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
    (T : Lp ℂ 1 μ → (PontryaginDual G →ᵇ ℂ)) : Prop :=
  ∀ (f : Lp ℂ 1 μ) (x : G) (χ : PontryaginDual G),
    T (Lp.leftTranslation μ 1 ℂ x f) χ = star (χ x : ℂ) * T f χ

/-- Definitional unfolding of `HasTimeShiftPropLCA`. -/
theorem hasTimeShiftPropLCA_def {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulLeftInvariant] (T : Lp ℂ 1 μ → (PontryaginDual G →ᵇ ℂ)) :
    HasTimeShiftPropLCA T ↔
      ∀ (f : Lp ℂ 1 μ) (x : G) (χ : PontryaginDual G),
        T (Lp.leftTranslation μ 1 ℂ x f) χ = star (χ x : ℂ) * T f χ :=
  Iff.rfl

private theorem integral_inv_eq_self_of_hasCompactSupport {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] {f : G → ℝ} (hf : Continuous f)
    (hcs : HasCompactSupport f) :
    ∫ x, f x⁻¹ ∂μ = ∫ x, f x ∂μ := by
  have hint_inv : ∫ x, f x⁻¹ ∂μ = ∫ x, f x ∂μ.inv := by
    have hme : MeasurableEmbedding (Inv.inv : G → G) := (MeasurableEquiv.inv G).measurableEmbedding
    rw [Measure.inv_def, hme.integral_map]
  have hmul : Measure.IsMulLeftInvariant μ.inv := inferInstance
  have hc_sq : (Measure.haarScalarFactor μ.inv μ : ℝ) ^ 2 = 1 := by
    obtain ⟨⟨g, hg_cont⟩, hg_comp, hg_nonneg, hg_one⟩ := exists_continuous_nonneg_pos (1 : G)
    have hpos : 0 < ∫ x, g x ∂μ :=
      hg_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_comp hg_nonneg hg_one
    have h1 := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ.inv μ
      hg_cont hg_comp
    have hinv_g : ∫ x, g x⁻¹ ∂μ.inv = ∫ x, g x ∂μ := by
      have hme : MeasurableEmbedding (Inv.inv : G → G) :=
        (MeasurableEquiv.inv G).measurableEmbedding
      rw [Measure.inv_def, hme.integral_map]
      simp
    have h2 := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ.inv μ
      (hg_cont.comp continuous_inv) (hg_comp.comp_homeomorph (Homeomorph.inv G))
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h1 h2
    have h2' : ∫ x, g x ∂μ = (Measure.haarScalarFactor μ.inv μ : ℝ) * ∫ x, g x⁻¹ ∂μ := by
      simpa [← hinv_g] using h2
    have h1' : ∫ x, g x⁻¹ ∂μ = (Measure.haarScalarFactor μ.inv μ : ℝ) * ∫ x, g x ∂μ := by
      have hg_inv_int : ∫ x, g x⁻¹ ∂μ = ∫ x, g x ∂μ.inv := by
        have hme : MeasurableEmbedding (Inv.inv : G → G) :=
          (MeasurableEquiv.inv G).measurableEmbedding
        rw [Measure.inv_def, hme.integral_map]
      rw [hg_inv_int]
      exact h1
    have hmul_eq : (1 : ℝ) * ∫ x, g x ∂μ =
        ((Measure.haarScalarFactor μ.inv μ : ℝ) ^ 2) * ∫ x, g x ∂μ := by
      conv_lhs => rw [one_mul, h2', h1']
      ring
    exact mul_right_cancel₀ hpos.ne' hmul_eq.symm
  have hc_one : (Measure.haarScalarFactor μ.inv μ : ℝ) = 1 := by
    rcases sq_eq_one_iff.mp hc_sq with h | h
    · exact h
    · linarith [NNReal.coe_nonneg (Measure.haarScalarFactor μ.inv μ)]
  rw [hint_inv, Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ.inv μ hf hcs,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, hc_one, one_mul]

/-- Existence of a symmetric Dirac delta family on any locally compact Hausdorff abelian group
with Haar measure `μ`. -/
theorem exists_isDiracDeltaFamilyLCA {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ δ : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} → G → ℝ, IsDiracDeltaFamilyLCA μ δ := by
  have hpick : ∀ U : {U : Set G // IsOpen U ∧ (1 : G) ∈ U},
      ∃ φ : CompactlySupportedContinuousMap G ℝ,
        0 ≤ φ ∧ tsupport φ ⊆ U.1 ∩ (Inv.inv ⁻¹' U.1) ∧ ∫ x, φ x ∂μ = 1 := by
    intro U
    have hU_mem : U.1 ∩ (Inv.inv ⁻¹' U.1) ∈ 𝓝 (1 : G) := by
      refine Filter.inter_mem (U.2.1.mem_nhds U.2.2) ?_
      have hinv : IsOpen (Inv.inv ⁻¹' U.1) := U.2.1.preimage continuous_inv
      exact hinv.mem_nhds (by simpa using U.2.2)
    exact TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ hU_mem
  choose φ hφ_nn hφ_supp hφ_int using hpick
  refine ⟨fun U x ↦ (φ U x + φ U x⁻¹) / 2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro U
    exact ((φ U).continuous.add ((φ U).continuous.comp continuous_inv)).div_const 2
  · intro U
    exact ((φ U).hasCompactSupport.add
      ((φ U).hasCompactSupport.comp_homeomorph (Homeomorph.inv G))).comp_left
      (g := fun t : ℝ ↦ t / 2) (by norm_num)
  · intro U
    have hsub1 : tsupport (fun x ↦ (φ U x + φ U x⁻¹) / 2) ⊆
        tsupport (fun x ↦ φ U x + φ U x⁻¹) := by
      refine closure_minimal (fun x hx ↦ subset_tsupport _ ?_) (isClosed_tsupport _)
      intro h0
      exact hx (by simp [h0])
    have hsub2 : tsupport (fun x ↦ φ U x + φ U x⁻¹) ⊆
        tsupport (φ U) ∪ tsupport (fun x ↦ φ U x⁻¹) := tsupport_add _ _
    have hsub3 : tsupport (fun x ↦ (φ U) x⁻¹) ⊆ Inv.inv ⁻¹' tsupport (φ U) := by
      refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport _).preimage continuous_inv)
      exact subset_tsupport (φ U) hx
    refine hsub1.trans (hsub2.trans (union_subset ((hφ_supp U).trans Set.inter_subset_left) ?_))
    intro x hx
    have hx' : x⁻¹ ∈ U.1 ∩ (Inv.inv ⁻¹' U.1) := hφ_supp U (hsub3 hx)
    simpa using hx'.2
  · intro U x
    exact div_nonneg (add_nonneg (hφ_nn U x) (hφ_nn U x⁻¹)) (by norm_num)
  · intro U x
    simp [inv_inv, add_comm]
  · intro U
    have h1 : Integrable (φ U) μ :=
      (φ U).continuous.integrable_of_hasCompactSupport (φ U).hasCompactSupport
    have h2 : Integrable (fun x ↦ (φ U) x⁻¹) μ :=
      ((φ U).continuous.comp continuous_inv).integrable_of_hasCompactSupport
        ((φ U).hasCompactSupport.comp_homeomorph (Homeomorph.inv G))
    have hinv_eq : ∫ x, (φ U) x⁻¹ ∂μ = ∫ x, (φ U) x ∂μ :=
      integral_inv_eq_self_of_hasCompactSupport (φ U).continuous (φ U).hasCompactSupport
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_add h1 h2, hinv_eq, hφ_int U]
    norm_num

private lemma convolutionL_comm_of_commGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {h k : G → ℂ} (hhc : Continuous h) (hhs : HasCompactSupport h)
    (hkc : Continuous k) (hks : HasCompactSupport k) :
    Lp.convolutionL μ 1 ENNReal.one_ne_top
        ((hhc.integrable_of_hasCompactSupport hhs).toL1 h)
        ((hkc.integrable_of_hasCompactSupport hks).toL1 k) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top
        ((hkc.integrable_of_hasCompactSupport hks).toL1 k)
        ((hhc.integrable_of_hasCompactSupport hhs).toL1 h) := by
  refine Lp.ext ?_
  filter_upwards [Lp.convolutionL_toL1_ae_eq (μ := μ) hhc hhs hkc hks,
    Lp.convolutionL_toL1_ae_eq (μ := μ) hkc hks hhc hhs] with x hx1 hx2
  rw [hx1, hx2]
  rw [← integral_div_left_eq_self (fun y ↦ h y • k (y⁻¹ * x)) μ x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev, inv_inv]
  rw [show x * y⁻¹ = y⁻¹ * x from mul_comm x y⁻¹,
    show y * x⁻¹ * x = y from by group, mul_comm]

/-- **Krukowski's Shift Characterization on LCA Groups**: any continuous `ℂ`-linear map
`T : L¹(G, μ) →L[ℂ] C^b(Ĝ)` (for a locally compact Hausdorff abelian group `G` with regular Haar
measure `μ`) satisfying the time shift property and the Dirac delta property coincides with the
LCA Fourier transform `T f χ = ∫ x, f x * star (χ x : ℂ) ∂μ`. -/
theorem krukowski_shift_char
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {T : Lp ℂ 1 μ →L[ℂ] (PontryaginDual G →ᵇ ℂ)}
    (hshift : HasTimeShiftPropLCA T)
    (hdelta : HasDiracDeltaPropLCA T) :
    ∀ (f : Lp ℂ 1 μ) (χ : PontryaginDual G),
      T f χ = ∫ x, f x * star (χ x : ℂ) ∂μ := by
  obtain ⟨δ, hδ, hδ_lim⟩ := hdelta
  have : Nonempty {U : Set G // IsOpen U ∧ (1 : G) ∈ U} := ⟨⟨Set.univ, isOpen_univ, trivial⟩⟩
  have : IsCodirectedOrder {U : Set G // IsOpen U ∧ (1 : G) ∈ U} :=
    ⟨fun U V ↦ ⟨⟨U.1 ∩ V.1, U.2.1.inter V.2.1, U.2.2, V.2.2⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩⟩
  have hneBot : (atBot : Filter {U : Set G // IsOpen U ∧ (1 : G) ∈ U}).NeBot :=
    Filter.atBot_neBot
  intro f χ
  let ev : (PontryaginDual G →ᵇ ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ φ χ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun φ ↦ by simpa using BoundedContinuousFunction.norm_coe_le_norm φ χ
  let Λ : Lp ℂ 1 μ →L[ℂ] ℂ := ev.comp T
  let Φ : Lp ℂ 1 μ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ∫ x, u x * star (χ x : ℂ) ∂μ
        map_add' := fun u v ↦ by
          have hu : Integrable (fun x ↦ u x * star (χ x : ℂ)) μ :=
            (L1.integrable_coeFn u).norm.mono'
              ((L1.integrable_coeFn u).aestronglyMeasurable.mul
                (continuous_star.comp (continuous_subtype_val.comp
                  (map_continuous χ))).aestronglyMeasurable)
              (.of_forall fun x ↦ by simp)
          have hv : Integrable (fun x ↦ v x * star (χ x : ℂ)) μ :=
            (L1.integrable_coeFn v).norm.mono'
              ((L1.integrable_coeFn v).aestronglyMeasurable.mul
                (continuous_star.comp (continuous_subtype_val.comp
                  (map_continuous χ))).aestronglyMeasurable)
              (.of_forall fun x ↦ by simp)
          rw [← integral_add hu hv]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add u v] with x hx
          simp only [Pi.add_apply] at hx
          rw [hx, add_mul]
        map_smul' := fun c u ↦ by
          rw [RingHom.id_apply, ← integral_smul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c u] with x hx
          simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
          rw [hx, mul_assoc] }
      1 fun u ↦ by
        rw [one_mul, L1.norm_eq_integral_norm]
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (.of_forall fun x ↦ ?_))
        simp
  have hdense := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) ENNReal.one_ne_top
  have heq : Λ = Φ := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    refine congrFun (Continuous.ext_on hdense Λ.continuous Φ.continuous ?_) u
    rintro v ⟨g, hgc, hgs, hv⟩
    have hgi : Integrable g μ := hgc.integrable_of_hasCompactSupport hgs
    have hv_eq : v = hgi.toL1 g := Lp.ext (hv.trans hgi.coeFn_toL1.symm)
    subst hv_eq
    let g₁ := hgi.toL1 g
    let dU (U : {U : Set G // IsOpen U ∧ (1 : G) ∈ U}) : Lp ℂ 1 μ :=
      (hδ.integrable_ofReal U).toL1 (fun x : G ↦ (δ U x : ℂ))
    have hcomm (U : {U : Set G // IsOpen U ∧ (1 : G) ∈ U}) :
        Lp.convolutionL μ 1 ENNReal.one_ne_top g₁ (dU U) =
          Lp.convolutionL μ 1 ENNReal.one_ne_top (dU U) g₁ :=
      convolutionL_comm_of_commGroup hgc hgs
        (Complex.continuous_ofReal.comp (hδ.continuous U))
        ((hδ.hasCompactSupport U).comp_left Complex.ofReal_zero)
    have htend_conv : Tendsto (fun U ↦ Lp.convolutionL μ 1 ENNReal.one_ne_top (dU U) g₁)
        atBot (𝓝 g₁) := by
      have h_eq : ∀ U, Lp.convolutionL μ 1 ENNReal.one_ne_top (dU U) g₁ =
          ∫ y, dU U y • Lp.leftTranslation μ 1 ℂ y g₁ ∂μ :=
        fun U ↦ Lp.convolutionL_apply (dU U) g₁
      simp_rw [h_eq]
      refine TauCeti.tendsto_integral_smul_of_tendsto (C := 1) (x₀ := (1 : G)) ?_ ?_ ?_ ?_ ?_
      · refine .of_forall fun U ↦ ?_
        have h1 := integral_congr_ae (hδ.integrable_ofReal U).coeFn_toL1
        have h2 := Complex.ofRealCLM.integral_comp_comm (hδ.integrable U)
        simpa [dU, hδ.integral_eq_one U] using h1.trans h2
      · refine .of_forall fun U ↦ ?_
        rw [L1.norm_eq_integral_norm]
        have hnorm : ∫ x, ‖dU U x‖ ∂μ = ∫ x, δ U x ∂μ := by
          refine integral_congr_ae ?_
          have hdx : dU U =ᵐ[μ] fun x : G ↦ (δ U x : ℂ) := (hδ.integrable_ofReal U).coeFn_toL1
          filter_upwards [hdx] with x hx
          rw [hx, Complex.norm_real, Real.norm_of_nonneg (hδ.nonneg U x)]
        rw [hnorm, hδ.integral_eq_one U]
      · intro W hW
        let U₀ : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} :=
          ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW⟩
        rw [eventually_atBot]
        refine ⟨U₀, fun V hVU ↦ ?_⟩
        filter_upwards [(hδ.integrable_ofReal V).coeFn_toL1] with x hx hxW
        have h0 : δ V x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hxW (interior_subset (hVU (hδ.tsupport_subset V hmem)))
        dsimp only [dU]
        rw [hx, h0, Complex.ofReal_zero]
      · refine .of_forall fun U ↦ ?_
        exact (Lp.integrable_smul_leftTranslation ENNReal.one_ne_top
          (L1.integrable_coeFn (dU U)) g₁).aestronglyMeasurable
      · simpa using (Lp.continuous_leftTranslation_apply ENNReal.one_ne_top g₁).tendsto 1
    have hLHS : Tendsto (fun U ↦ Λ (Lp.convolutionL μ 1 ENNReal.one_ne_top g₁ (dU U)))
        atBot (𝓝 (Λ g₁)) := by
      simp_rw [hcomm]
      exact (Λ.continuous.tendsto g₁).comp htend_conv
    have h_eval (U : {U : Set G // IsOpen U ∧ (1 : G) ∈ U}) :
        Λ (Lp.convolutionL μ 1 ENNReal.one_ne_top g₁ (dU U)) =
          T (dU U) χ * ∫ y, g y * star (χ y : ℂ) ∂μ := by
      rw [Lp.convolutionL_toL1 hgi (dU U),
        ← Λ.integral_comp_comm (Lp.integrable_smul_leftTranslation ENNReal.one_ne_top hgi (dU U))]
      have hcongr : ∫ y, Λ (g y • Lp.leftTranslation μ 1 ℂ y (dU U)) ∂μ =
          ∫ y, (g y * star (χ y : ℂ)) * T (dU U) χ ∂μ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        have hsmul : Λ (g y • Lp.leftTranslation μ 1 ℂ y (dU U)) =
            g y * Λ (Lp.leftTranslation μ 1 ℂ y (dU U)) := by
          rw [map_smul, smul_eq_mul]
        have hL : Λ (Lp.leftTranslation μ 1 ℂ y (dU U)) =
            T (Lp.leftTranslation μ 1 ℂ y (dU U)) χ := rfl
        rw [hsmul, hL, hshift (dU U) y χ]
        ring
      rw [hcongr, integral_mul_const, mul_comm]
    have hRHS : Tendsto (fun U ↦ Λ (Lp.convolutionL μ 1 ENNReal.one_ne_top g₁ (dU U)))
        atBot (𝓝 (1 * ∫ y, g y * star (χ y : ℂ) ∂μ)) := by
      simp_rw [h_eval]
      exact (hδ_lim χ).mul tendsto_const_nhds
    have heq_g := tendsto_nhds_unique hLHS hRHS
    rw [one_mul] at heq_g
    calc Λ g₁ = ∫ y, g y * star (χ y : ℂ) ∂μ := heq_g
      _ = Φ g₁ := by
          dsimp [Φ, g₁]
          refine integral_congr_ae ?_
          filter_upwards [hgi.coeFn_toL1] with y hy
          exact congrArg (fun z : ℂ ↦ z * star (χ y : ℂ)) hy.symm
  exact congrArg (fun F : Lp ℂ 1 μ →L[ℂ] ℂ ↦ F f) heq

/-! ### Witnesses on LCA Groups -/

/-- Continuity of the `L¹(G, μ)` Fourier transform on `PontryaginDual G` for a regular Haar
measure `μ`. -/
theorem continuous_l1FourierTransform_of_regular {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.Regular] (f : Lp ℂ 1 μ) :
    Continuous (fun χ : PontryaginDual G ↦ ∫ x, f x * star (χ x : ℂ) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro χ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hdense := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) ENNReal.one_ne_top
  obtain ⟨u, hu_ball, g, hgc, hgs, hug⟩ := Metric.dense_iff.mp hdense f (ε / 3) (by positivity)
  have hgi : Integrable g μ := hgc.integrable_of_hasCompactSupport hgs
  let K : Set G := tsupport g
  have hK : IsCompact K := hgs
  let M : ℝ := (∫ x, ‖g x‖ ∂μ) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  let δ : ℝ := ε / (3 * M)
  have hδ : 0 < δ := by positivity
  have heval : Continuous (fun p : PontryaginDual G × G ↦ ‖(p.1 p.2 : ℂ) - (χ₀ p.2 : ℂ)‖) :=
    ((continuous_subtype_val.comp (continuous_eval (F := G →ₜ* Circle))).sub
      (continuous_subtype_val.comp ((map_continuous χ₀).comp continuous_snd))).norm
  have hnear : ∀ᶠ χ in 𝓝 χ₀, ∀ x ∈ K, ‖(χ x : ℂ) - (χ₀ x : ℂ)‖ < δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    exact (heval.continuousAt (x := (χ₀, x))).eventually (isOpen_Iio.mem_nhds
      (show ‖(χ₀ x : ℂ) - (χ₀ x : ℂ)‖ < δ by simpa using hδ))
  filter_upwards [hnear] with χ hχ
  have hint (v : Lp ℂ 1 μ) (ψ : PontryaginDual G) :
      Integrable (fun x ↦ v x * star (ψ x : ℂ)) μ :=
    (L1.integrable_coeFn v).norm.mono'
      ((L1.integrable_coeFn v).aestronglyMeasurable.mul
        (continuous_star.comp (continuous_subtype_val.comp
          (map_continuous ψ))).aestronglyMeasurable)
      (.of_forall fun x ↦ by simp)
  have hdiff_fu (ψ : PontryaginDual G) :
      ‖(∫ x, f x * star (ψ x : ℂ) ∂μ) - ∫ x, u x * star (ψ x : ℂ) ∂μ‖ < ε / 3 := by
    rw [← integral_sub (hint f ψ) (hint u ψ)]
    calc ‖∫ x, (f x * star (ψ x : ℂ) - u x * star (ψ x : ℂ)) ∂μ‖
        ≤ ∫ x, ‖f x * star (ψ x : ℂ) - u x * star (ψ x : ℂ)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x - u x‖ ∂μ := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only
          have hsub : f x * star (ψ x : ℂ) - u x * star (ψ x : ℂ) =
              (f x - u x) * star (ψ x : ℂ) := (sub_mul _ _ _).symm
          rw [hsub, norm_mul, norm_star, Circle.norm_coe, mul_one]
      _ = ‖f - u‖ := by
          rw [L1.norm_eq_integral_norm]
          exact integral_congr_ae ((Lp.coeFn_sub f u).symm.fun_comp fun z ↦ ‖z‖)
      _ < ε / 3 := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hu_ball
          exact hu_ball
  have hdiff_g : ‖(∫ x, u x * star (χ x : ℂ) ∂μ) - ∫ x, u x * star (χ₀ x : ℂ) ∂μ‖ < ε / 3 := by
    have hgu (ψ : PontryaginDual G) :
        ∫ x, u x * star (ψ x : ℂ) ∂μ = ∫ x, g x * star (ψ x : ℂ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hug] with x hx
      rw [hx]
    rw [hgu χ, hgu χ₀]
    have hg_int (ψ : PontryaginDual G) : Integrable (fun x ↦ g x * star (ψ x : ℂ)) μ :=
      hgi.norm.mono' (hgi.aestronglyMeasurable.mul (continuous_star.comp
        (continuous_subtype_val.comp (map_continuous ψ))).aestronglyMeasurable)
        (.of_forall fun x ↦ by simp)
    rw [← integral_sub (hg_int χ) (hg_int χ₀)]
    have hpt : ∀ x, ‖g x * star (χ x : ℂ) - g x * star (χ₀ x : ℂ)‖ ≤ δ * ‖g x‖ := by
      intro x
      by_cases hx : x ∈ K
      · rw [← mul_sub, ← star_sub, norm_mul, norm_star, mul_comm]
        exact mul_le_mul_of_nonneg_right (hχ x hx).le (norm_nonneg _)
      · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hg0]
    calc ‖∫ x, (g x * star (χ x : ℂ) - g x * star (χ₀ x : ℂ)) ∂μ‖
        ≤ ∫ x, ‖g x * star (χ x : ℂ) - g x * star (χ₀ x : ℂ)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, δ * ‖g x‖ ∂μ :=
          integral_mono ((hg_int χ).sub (hg_int χ₀)).norm (hgi.norm.const_mul δ) hpt
      _ = δ * ∫ x, ‖g x‖ ∂μ := integral_const_mul δ _
      _ < δ * M := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε / 3 := by dsimp [δ]; field_simp [hM.ne']
  rw [dist_eq_norm]
  calc ‖(∫ x, f x * star (χ x : ℂ) ∂μ) - ∫ x, f x * star (χ₀ x : ℂ) ∂μ‖
      ≤ ‖(∫ x, f x * star (χ x : ℂ) ∂μ) - ∫ x, u x * star (χ x : ℂ) ∂μ‖ +
          ‖(∫ x, u x * star (χ x : ℂ) ∂μ) - ∫ x, f x * star (χ₀ x : ℂ) ∂μ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖(∫ x, f x * star (χ x : ℂ) ∂μ) - ∫ x, u x * star (χ x : ℂ) ∂μ‖ +
          (‖(∫ x, u x * star (χ x : ℂ) ∂μ) - ∫ x, u x * star (χ₀ x : ℂ) ∂μ‖ +
           ‖(∫ x, u x * star (χ₀ x : ℂ) ∂μ) - ∫ x, f x * star (χ₀ x : ℂ) ∂μ‖) := by
        gcongr
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        have h3 := hdiff_fu χ₀
        rw [norm_sub_rev] at h3
        exact add_lt_add (hdiff_fu χ) (add_lt_add hdiff_g h3)
    _ = ε := by ring

/-- The `L¹(G, μ)` Fourier transform as a continuous `ℂ`-linear map
`Lp ℂ 1 μ →L[ℂ] (PontryaginDual G →ᵇ ℂ)` for a regular Haar measure `μ` on an LCA group `G`. -/
def l1FourierTransformCLM {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.Regular] :
    Lp ℂ 1 μ →L[ℂ] (PontryaginDual G →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun χ ↦ ∫ x, f x * star (χ x : ℂ) ∂μ)
          (continuous_l1FourierTransform_of_regular f)
          ‖f‖
          fun χ ↦ by
            rw [L1.norm_eq_integral_norm]
            refine (norm_integral_le_integral_norm _).trans_eq
              (integral_congr_ae (.of_forall fun x ↦ ?_))
            simp
      map_add' := fun f g ↦ by
        ext χ
        have hf : Integrable (fun x ↦ f x * star (χ x : ℂ)) μ :=
          (L1.integrable_coeFn f).norm.mono'
            ((L1.integrable_coeFn f).aestronglyMeasurable.mul
              (continuous_star.comp (continuous_subtype_val.comp
                (map_continuous χ))).aestronglyMeasurable)
            (.of_forall fun x ↦ by simp)
        have hg : Integrable (fun x ↦ g x * star (χ x : ℂ)) μ :=
          (L1.integrable_coeFn g).norm.mono'
            ((L1.integrable_coeFn g).aestronglyMeasurable.mul
              (continuous_star.comp (continuous_subtype_val.comp
                (map_continuous χ))).aestronglyMeasurable)
            (.of_forall fun x ↦ by simp)
        simp only [FunLike.coe_add, Pi.add_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        rw [← integral_add hf hg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [Pi.add_apply] at hx
        rw [hx, add_mul]
      map_smul' := fun c f ↦ by
        ext χ
        simp only [FunLike.coe_smul, Pi.smul_apply,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, RingHom.id_apply]
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [hx, mul_assoc] }
    1 fun f ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
      intro χ
      simp only [LinearMap.coe_mk, AddHom.coe_mk,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      rw [L1.norm_eq_integral_norm]
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (.of_forall fun x ↦ ?_))
      simp

/-- Evaluation formula for `l1FourierTransformCLM`. -/
@[simp, grind =]
theorem l1FourierTransformCLM_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.Regular]
    (f : Lp ℂ 1 μ) (χ : PontryaginDual G) :
    l1FourierTransformCLM μ f χ = ∫ x, f x * star (χ x : ℂ) ∂μ := by
  simp [l1FourierTransformCLM]

/-- `l1FourierTransformCLM μ` satisfies the time shift property on `G`. -/
theorem l1FourierTransformCLM_hasTimeShiftPropLCA {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    HasTimeShiftPropLCA (l1FourierTransformCLM μ) := by
  intro f x χ
  simp only [l1FourierTransformCLM_apply]
  rw [← integral_const_mul]
  have htr : ∫ y, Lp.leftTranslation μ 1 ℂ x f y * star (χ y : ℂ) ∂μ =
      ∫ y, f (x⁻¹ * y) * star (χ y : ℂ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) x f] with y hy
    rw [hy]
  rw [htr, ← integral_mul_left_eq_self (fun y ↦ f (x⁻¹ * y) * star (χ y : ℂ)) x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [inv_mul_cancel_left, map_mul, Circle.coe_mul, star_mul']
  ring

/-- `l1FourierTransformCLM μ` satisfies the Dirac delta property on `G`. -/
theorem l1FourierTransformCLM_hasDiracDeltaPropLCA {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    HasDiracDeltaPropLCA (l1FourierTransformCLM μ) := by
  have : Nonempty {U : Set G // IsOpen U ∧ (1 : G) ∈ U} := ⟨⟨Set.univ, isOpen_univ, trivial⟩⟩
  have : IsCodirectedOrder {U : Set G // IsOpen U ∧ (1 : G) ∈ U} :=
    ⟨fun U V ↦ ⟨⟨U.1 ∩ V.1, U.2.1.inter V.2.1, U.2.2, V.2.2⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩⟩
  obtain ⟨δ, hδ⟩ := exists_isDiracDeltaFamilyLCA μ
  refine ⟨δ, hδ, fun χ ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous (fun x : G ↦ star (χ x : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp (map_continuous χ))
  have hnhds : ∀ᶠ x in 𝓝 (1 : G), ‖star (χ x : ℂ) - 1‖ < ε := by
    have h1 : star ((χ 1 : Circle) : ℂ) = 1 := by simp
    have htend := ((hcont.continuousAt (x := 1)).tendsto).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [htend] with x hx
    simpa [h1, dist_eq_norm] using hx
  obtain ⟨W, hW_sub, hW_open, hW1⟩ := mem_nhds_iff.mp hnhds
  let U₀ : {U : Set G // IsOpen U ∧ (1 : G) ∈ U} := ⟨W, hW_open, hW1⟩
  rw [eventually_atBot]
  refine ⟨U₀, fun V hVU ↦ ?_⟩
  have heval : l1FourierTransformCLM μ
      ((hδ.integrable_ofReal V).toL1 (fun x : G ↦ (δ V x : ℂ))) χ =
      ∫ x, (δ V x : ℂ) * star (χ x : ℂ) ∂μ := by
    rw [l1FourierTransformCLM_apply]
    refine integral_congr_ae ?_
    filter_upwards [(hδ.integrable_ofReal V).coeFn_toL1] with x hx
    rw [hx]
  have hint1 : ∫ x, (δ V x : ℂ) ∂μ = 1 := by
    have h1 := Complex.ofRealCLM.integral_comp_comm (hδ.integrable V)
    exact h1.trans (by simp [hδ.integral_eq_one V])
  have hint_prod : Integrable (fun x : G ↦ (δ V x : ℂ) * star (χ x : ℂ)) μ :=
    (hδ.integrable_ofReal V).norm.mono'
      ((hδ.integrable_ofReal V).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (.of_forall fun x ↦ by simp)
  have hsub : l1FourierTransformCLM μ
      ((hδ.integrable_ofReal V).toL1 (fun x : G ↦ (δ V x : ℂ))) χ - 1 =
      ∫ x, (δ V x : ℂ) * (star (χ x : ℂ) - 1) ∂μ := by
    rw [heval]
    conv_lhs => rw [← hint1, ← integral_sub hint_prod (hδ.integrable_ofReal V)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [dist_eq_norm, hsub]
  have hmax : ∃ η < ε, ∀ x : G, ‖(δ V x : ℂ) * (star (χ x : ℂ) - 1)‖ ≤ η * δ V x := by
    by_cases hne : (tsupport (δ V)).Nonempty
    · obtain ⟨x₀, hx₀, hx₀max⟩ := (hδ.hasCompactSupport V).exists_isMaxOn hne
        (hcont.sub continuous_const).norm.continuousOn
      refine ⟨‖star (χ x₀ : ℂ) - 1‖, hW_sub (hVU (hδ.tsupport_subset V hx₀)), fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport (δ V)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hδ.nonneg V x), mul_comm]
        exact mul_le_mul_of_nonneg_right (hx₀max hx) (hδ.nonneg V x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · refine ⟨0, hε, fun x ↦ ?_⟩
      have hx : x ∉ tsupport (δ V) := fun h ↦ hne ⟨x, h⟩
      simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨η, hη_lt, hη_le⟩ := hmax
  have hint_diff : Integrable (fun x : G ↦ (δ V x : ℂ) * (star (χ x : ℂ) - 1)) μ :=
    (hint_prod.sub (hδ.integrable_ofReal V)).congr (.of_forall fun x ↦ by
      dsimp only
      rw [Pi.sub_apply]
      ring)
  calc ‖∫ x, (δ V x : ℂ) * (star (χ x : ℂ) - 1) ∂μ‖
      ≤ ∫ x, ‖(δ V x : ℂ) * (star (χ x : ℂ) - 1)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, η * δ V x ∂μ :=
        integral_mono hint_diff.norm ((hδ.integrable V).const_mul η) hη_le
    _ = η * ∫ x, δ V x ∂μ := integral_const_mul η _
    _ = η := by rw [hδ.integral_eq_one V, mul_one]
    _ < ε := hη_lt

/-- Concrete non-vacuity witness on the nontrivial compact abelian group `Circle` equipped with
its Borel $\sigma$-algebra and Haar measure `MeasureTheory.Measure.haar`. -/
theorem circle_l1FourierTransformCLM_witness :
    let _ : MeasurableSpace Circle := borel Circle
    let _ : BorelSpace Circle := ⟨rfl⟩
    HasTimeShiftPropLCA (l1FourierTransformCLM (Measure.haar : Measure Circle)) ∧
      HasDiracDeltaPropLCA (l1FourierTransformCLM (Measure.haar : Measure Circle)) ∧
      (∀ (f : Lp ℂ 1 (Measure.haar : Measure Circle)) (χ : PontryaginDual Circle),
        l1FourierTransformCLM (Measure.haar : Measure Circle) f χ =
          ∫ x, f x * star (χ x : ℂ) ∂(Measure.haar : Measure Circle)) := by
  let _ : MeasurableSpace Circle := borel Circle
  let _ : BorelSpace Circle := ⟨rfl⟩
  exact ⟨l1FourierTransformCLM_hasTimeShiftPropLCA Measure.haar,
    l1FourierTransformCLM_hasDiracDeltaPropLCA Measure.haar,
    krukowski_shift_char
      (l1FourierTransformCLM_hasTimeShiftPropLCA Measure.haar)
      (l1FourierTransformCLM_hasDiracDeltaPropLCA Measure.haar)⟩

end LCA

end Papers.arxiv_2610_40508

end
