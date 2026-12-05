module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.CramerRate
public import PaperLib.Probability.LargeDeviations.CramerTail
public import Papers.arxiv_2609_27766.DualityHelpers
public import Papers.arxiv_2609_27766.MasterPrinciple

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Rung 6: I.I.D. Increments, Exact Chernoff–Stein Rate, and Positivity Criterion

This module formalizes Section 4.6 and Appendix A.9 (`hyp:iid`, `cor:rung6`, `lem:positive`,
`rem:positive`) of Patrick Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail
Hypotheses* (`arXiv:2609.27766v1`):

1. **I.i.d. increments hypothesis** (`hyp:iid`): `IsIIDIncHyp μ₁ E c` for a measurable e-variable
   `E : 𝒳 → ℝ≥0∞` with `0 < E < ⊤` `μ₁`-a.s., `logVal E` `μ₁`-integrable, and positive e-power
   `c = ∫ x, logVal E x ∂μ₁ > 0`.
2. **Tilted exponent and Chernoff–Stein exponent** (`cor:rung6`): `tiltedExponent μ₁ E s =
   -log E_{μ₁}[E^{-s}]` (`Λ_s(E) = -negLogMGF μ₁ E s`) and `chernoffSteinExp μ₁ E =
   sup_{s ≥ 0} Λ_s(E)` (`Λ(E)`).
3. **Exact Rung 6 majorant, Legendre transform, tilt stationarity, and Cramér limit**
   (`cor:rung6`, `eq:sstar-rung6`, `eq:bound-rung6`, `eq:cramerlimit`, `eq:cramerlimit-seq`):
   `rung6Majorant` equals the true anchored CGF with equality (minimal among all majorants),
   its Legendre transform is `sup_{s ≥ 0} {Λ_s(E) - s (c - x)}`, the optimizing tilt solves
   `E_{Q_s}[log E] = ℓ / t`, the finite-horizon bound `γ̄_t(α) ≤ γ_t(α) ≤ exp(-sup_{s ≥ 0}
   (t Λ_s(E) - s ℓ))` holds, and under `0 ∈ interior {x | cramerRate (logVal E) μ₁ x < ⊤}` the
   fixed-horizon exponential rate converges to `-Λ(E)` while the sequential rate satisfies
   `liminf (-1/t log γ̄_t(α)) ≥ Λ(E)`.
4. **Existence of a positive exponent** (`lem:positive`, `rem:positive`): extended log-expectation
   `logExtExpectation P₁ E` in `[-∞, +∞]` (permitting `P₁(E = 0) > 0` with `log 0 = -∞`),
   equivalence of `Λ(E) > 0` (`∃ s > 0, E_{P₁}[E^{-s}] < 1`) with `c > 0` and
   `∃ s₀ > 0, E_{P₁}[E^{-s₀}] < ∞`, invariance of the supremum over `s ∈ ℝ` when `c > 0`, and the
   explicit heavy-lower-tail counterexample (`P₁(log E = -k) ∝ k^{-3}` plus a positive atom) with
   `c > 0`, `E|log E| < ∞`, and `Λ(E) = 0`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### I.i.d. increments hypothesis (`hyp:iid`) and Chernoff–Stein exponents -/

section Definitions

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **I.i.d. increments hypothesis** (`hyp:iid`): `E : 𝒳 → ℝ≥0∞` is measurable with `0 < E < ⊤`
`μ₁`-a.s., `logVal E` is `μ₁`-integrable, and `c = E_{μ₁}[log E] > 0`. -/
def IsIIDIncHyp (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) (c : ℝ) : Prop :=
  Measurable E ∧
    (∀ᵐ x ∂μ₁, 0 < E x ∧ E x < ⊤) ∧
    Integrable (logVal E) μ₁ ∧
    c = ∫ x, logVal E x ∂μ₁ ∧
    0 < c

/-- Definitional unfolding of `IsIIDIncHyp`. -/
theorem isIIDIncHyp_def (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) (c : ℝ) :
    IsIIDIncHyp μ₁ E c =
      (Measurable E ∧
        (∀ᵐ x ∂μ₁, 0 < E x ∧ E x < ⊤) ∧
        Integrable (logVal E) μ₁ ∧
        c = ∫ x, logVal E x ∂μ₁ ∧
        0 < c) := by
  rfl

/-- Characterization of `IsIIDIncHyp`. -/
@[simp]
theorem isIIDIncHyp_iff {μ₁ : Measure 𝒳} {E : 𝒳 → ℝ≥0∞} {c : ℝ} :
    IsIIDIncHyp μ₁ E c ↔
      Measurable E ∧
        (∀ᵐ x ∂μ₁, 0 < E x ∧ E x < ⊤) ∧
        Integrable (logVal E) μ₁ ∧
        c = ∫ x, logVal E x ∂μ₁ ∧
        0 < c := by
  rfl

/-- **Tilted exponent** (`cor:rung6`): `Λ_s(E) = -log E_{μ₁}[E^{-s}] ∈ [-∞, +∞]`. -/
noncomputable def tiltedExponent (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) (s : ℝ) : EReal :=
  -ENNReal.log (∫⁻ x, E x ^ (-s) ∂μ₁)

/-- Definitional unfolding of `tiltedExponent`. -/
theorem tiltedExponent_def (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) (s : ℝ) :
    tiltedExponent μ₁ E s = -ENNReal.log (∫⁻ x, E x ^ (-s) ∂μ₁) := by
  rfl

/-- `tiltedExponent` is the negation of `negLogMGF` from `DualityHelpers.lean`. -/
theorem tiltedExponent_eq_neg_negLogMGF (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) (s : ℝ) :
    tiltedExponent μ₁ E s = -negLogMGF μ₁ E s := by
  rw [tiltedExponent_def, negLogMGF_def]

/-- At `s = 0`, `tiltedExponent μ₁ E 0 = 0` under any probability measure `μ₁`. -/
@[simp]
theorem tiltedExponent_zero (μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₁] (E : 𝒳 → ℝ≥0∞) :
    tiltedExponent μ₁ E 0 = 0 := by
  simp [tiltedExponent_eq_neg_negLogMGF]

/-- **Chernoff–Stein exponent** (`cor:rung6`): `Λ(E) = sup_{s ≥ 0} Λ_s(E) ∈ [0, ∞]`. -/
noncomputable def chernoffSteinExp (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s), (max (tiltedExponent μ₁ E s) 0).toENNReal

/-- Definitional unfolding of `chernoffSteinExp`. -/
theorem chernoffSteinExp_def (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) :
    chernoffSteinExp μ₁ E =
      ⨆ (s : ℝ) (_ : 0 ≤ s), (max (tiltedExponent μ₁ E s) 0).toENNReal := by
  rfl

/-- **Exact Rung 6 majorant** (`cor:rung6`): `ψ(s) = max(s c - Λ_s(E), 0)` in `ℝ≥0∞`, agreeing
with `s c - Λ_s(E) = s c + log E_{μ₁}[E^{-s}]` on `s ≥ 0` by Jensen's inequality. -/
noncomputable def rung6Majorant (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) (c s : ℝ) : ℝ≥0∞ :=
  (max ((s * c : ℝ) - tiltedExponent μ₁ E s) 0).toENNReal

/-- Definitional unfolding of `rung6Majorant`. -/
theorem rung6Majorant_def (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) (c s : ℝ) :
    rung6Majorant μ₁ E c s = (max ((s * c : ℝ) - tiltedExponent μ₁ E s) 0).toENNReal := by
  rfl

/-- At `s = 0`, `rung6Majorant μ₁ E c 0 = 0`. -/
@[simp]
theorem rung6Majorant_zero (μ₁ : Measure 𝒳) [IsProbabilityMeasure μ₁] (E : 𝒳 → ℝ≥0∞) (c : ℝ) :
    rung6Majorant μ₁ E c 0 = 0 := by
  simp [rung6Majorant_def]

end Definitions

/-! ### Jensen bounds, drift certificate, and exactness of `rung6Majorant` (`cor:rung6`) -/

section MajorantAndRate

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma toENNReal_max_coe_zero_rung6 (r : ℝ) :
    (max (r : EReal) 0).toENNReal = ENNReal.ofReal r := by
  rcases le_total r 0 with hr | hr
  · rw [max_eq_right (EReal.coe_nonpos.mpr hr), EReal.toENNReal_zero,
      ENNReal.ofReal_of_nonpos hr]
  · rw [max_eq_left (EReal.coe_nonneg.mpr hr), EReal.real_coe_toENNReal]

private lemma exp_neg_mul_integral_le_lintegral_rpow {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ x ∂μ₁, 0 < E x ∧ E x < ⊤)
    (hint : Integrable (logVal E) μ₁) (s : ℝ) :
    ENNReal.ofReal (Real.exp (-s * ∫ x, logVal E x ∂μ₁)) ≤ ∫⁻ x, E x ^ (-s) ∂μ₁ := by
  rw [lintegral_rpow_neg_eq_lintegral_exp hE_ae]
  by_cases hfin : Integrable (fun x ↦ Real.exp (-s * logVal E x)) μ₁
  · rw [← ofReal_integral_eq_lintegral_ofReal hfin (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ trivial) (hint.const_mul (-s)) hfin
    rw [integral_const_mul] at hj
    exact hj
  · have htop : ∫⁻ x, ENNReal.ofReal (Real.exp (-s * logVal E x)) ∂μ₁ = ⊤ := by
      by_contra hne
      exact hfin ((lintegral_ofReal_ne_top_iff_integrable
        (measurable_exp.comp ((measurable_logVal hE).const_mul (-s))).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp hne)
    rw [htop]
    exact le_top

/-- Jensen upper bound on the tilted exponent: `Λ_s(E) ≤ s * E_{μ₁}[log E]` for every `s ∈ ℝ`. -/
theorem tiltedExponent_le_mul_mean {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ x ∂μ₁, 0 < E x ∧ E x < ⊤)
    (hint : Integrable (logVal E) μ₁) (s : ℝ) :
    tiltedExponent μ₁ E s ≤ ((s * ∫ x, logVal E x ∂μ₁ : ℝ) : EReal) := by
  have hle := exp_neg_mul_integral_le_lintegral_rpow hE hE_ae hint s
  have hlog := ENNReal.logOrderIso.monotone hle
  rw [ENNReal.logOrderIso_apply, ENNReal.logOrderIso_apply,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
  rw [tiltedExponent_def]
  have hneg := EReal.neg_le_neg_iff.mpr hlog
  simpa [EReal.coe_neg, neg_mul, neg_neg] using hneg

/-- Under `IsIIDIncHyp μ₁ E c`, the constant drift `c` is a valid `IsDriftCertificate` on the
i.i.d. product space. -/
theorem IsIIDIncHyp.isDriftCertificate {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c) :
    IsDriftCertificate (fun n ω ↦ E (ω n)) (fun _ _ ↦ c) (iidFiltration 𝒳) (iidMeasure μ₁) := by
  obtain ⟨hE, hE_ae, hint, hc_eq, _⟩ := isIIDIncHyp_iff.mp h
  let Eseq : ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun k ω ↦ E (ω k)
  have hmap : ∀ n : ℕ, (iidMeasure μ₁).map (fun ω : ℕ → 𝒳 ↦ ω n) = μ₁ := fun n ↦ by
    rw [iidMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) n
  have hpos_lt : ∀ n : ℕ, ∀ᵐ ω ∂iidMeasure μ₁, 0 < Eseq n ω ∧ Eseq n ω < ⊤ := fun n ↦ by
    rw [ae_iff] at hE_ae ⊢
    have hpre : {ω : ℕ → 𝒳 | ¬ (0 < E (ω n) ∧ E (ω n) < ⊤)} =
        (fun ω ↦ ω n) ⁻¹' {x | ¬ (0 < E x ∧ E x < ⊤)} := rfl
    have hm : MeasurableSet {x : 𝒳 | 0 < E x ∧ E x < ⊤} :=
      (hE measurableSet_Ioi).inter (hE measurableSet_Iio)
    change iidMeasure μ₁ {ω : ℕ → 𝒳 | ¬ (0 < E (ω n) ∧ E (ω n) < ⊤)} = 0
    rw [hpre, ← Measure.map_apply (measurable_pi_apply n) hm.compl, hmap n]
    exact hE_ae
  have hL_eq : ∀ n (ω : ℕ → 𝒳), logIncrementReal Eseq n ω = logVal E (ω n) := fun _ _ ↦ by
    rw [logIncrementReal_def, logVal_def]
  have hint_step : ∀ n : ℕ,
      Integrable (fun ω : ℕ → 𝒳 ↦ logIncrementReal Eseq n ω - c) (iidMeasure μ₁) := fun n ↦ by
    simp_rw [hL_eq]
    have h1 : Integrable (fun ω : ℕ → 𝒳 ↦ logVal E (ω n)) (iidMeasure μ₁) := by
      have hm : Integrable (logVal E) ((iidMeasure μ₁).map (fun ω : ℕ → 𝒳 ↦ ω n)) := by
        rwa [hmap n]
      exact hm.comp_measurable (measurable_pi_apply n)
    exact h1.sub (integrable_const c)
  refine isDriftCertificate_of_condExp_sub_nonneg (fun _ ↦ measurable_const)
    (fun n ↦ (hpos_lt n).mono fun _ hω ↦ hω.1)
    (fun n ↦ (hpos_lt n).mono fun _ hω ↦ hω.2) hint_step fun n ↦ ?_
  have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance)
      (iidFiltration 𝒳 n) (iidMeasure μ₁) := by
    have hpi : iIndep (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω k) inferInstance)
        (iidMeasure μ₁) := by
      rw [iidMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁) (X := fun _ x ↦ x) fun _ ↦ measurable_id
    have hdisj : Disjoint ({n} : Set ℕ) {k : ℕ | k < n} := by simp [Set.disjoint_singleton_left]
    simpa [iidFiltration_apply, iSup_singleton] using
      indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) hpi hdisj
  have hce :
      (iidMeasure μ₁)[fun ω ↦ logIncrementReal Eseq n ω - c | iidFiltration 𝒳 n] =ᵐ[iidMeasure μ₁]
        fun _ ↦ ∫ ω, (logIncrementReal Eseq n ω - c) ∂iidMeasure μ₁ := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((iidFiltration 𝒳).le n) (hint_step n)
      (fun _ _ _ ↦ integrableOn_const (by finiteness)) (fun s hs _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    have hmeas_s : MeasurableSet s := (iidFiltration 𝒳).le n s hs
    rw [setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
    have hm_f : Measurable[MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance]
        (fun ω : ℕ → 𝒳 ↦ logIncrementReal Eseq n ω - c) := by
      have hm : Measurable (fun x : 𝒳 ↦ logVal E x - c) :=
        (measurable_logVal hE).sub measurable_const
      have hcomp : (fun ω : ℕ → 𝒳 ↦ logIncrementReal Eseq n ω - c) =
          (fun x : 𝒳 ↦ logVal E x - c) ∘ (fun ω : ℕ → 𝒳 ↦ ω n) := by
        ext ω; simp [hL_eq]
      rw [hcomp]
      exact hm.comp (Measurable.of_comap_le le_rfl)
    have hnonneg_mul : ∀ g : (ℕ → 𝒳) → ℝ,
        Measurable[MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance] g →
        (∀ ω, 0 ≤ g ω) → Integrable g (iidMeasure μ₁) →
        ∫ ω, g ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω ∂iidMeasure μ₁ =
          (∫ ω, g ω ∂iidMeasure μ₁) * ∫ ω, s.indicator (1 : (ℕ → 𝒳) → ℝ) ω ∂iidMeasure μ₁ := by
      intro g hg_m hg_nn hg_int
      have hgl_int : Integrable (fun ω ↦ g ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω) (iidMeasure μ₁) :=
        hg_int.indicator hmeas_s |>.congr (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ s <;> simp [hω])
      have hgl_nn : ∀ ω, 0 ≤ g ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω := fun ω ↦ by
        by_cases hω : ω ∈ s <;> simp [hω, hg_nn ω]
      have hprod_eq : ∀ ω, ENNReal.ofReal (g ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω) =
          ENNReal.ofReal (g ω) * s.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω := fun ω ↦ by
        by_cases hω : ω ∈ s <;> simp [hω]
      have hmul_lint := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        ((measurable_pi_apply n).comap_le) ((iidFiltration 𝒳).le n) hind
        (ENNReal.measurable_ofReal.comp hg_m)
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
      rw [integral_indicator_one hmeas_s, measureReal_def,
        ← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hgl_nn)
          (mul_nonneg (integral_nonneg hg_nn) ENNReal.toReal_nonneg),
        ofReal_integral_eq_lintegral_ofReal hgl_int (ae_of_all _ hgl_nn),
        ENNReal.ofReal_mul (integral_nonneg hg_nn),
        ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [hprod_eq]
      exact hmul_lint.trans (by congr 1; exact lintegral_indicator_one hmeas_s)
    let f : (ℕ → 𝒳) → ℝ := fun ω ↦ logIncrementReal Eseq n ω - c
    let fp : (ℕ → 𝒳) → ℝ := fun ω ↦ max (f ω) 0
    let fn : (ℕ → 𝒳) → ℝ := fun ω ↦ max (-f ω) 0
    have hfp_m : Measurable[MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance] fp :=
      hm_f.max measurable_const
    have hfn_m : Measurable[MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance] fn :=
      hm_f.neg.max measurable_const
    have hfp_int : Integrable fp (iidMeasure μ₁) := (hint_step n).pos_part
    have hfn_int : Integrable fn (iidMeasure μ₁) := (hint_step n).neg_part
    have hf_decomp : f = fun ω ↦ fp ω - fn ω := by
      ext ω
      dsimp [fp, fn]
      rcases le_total 0 (f ω) with h0 | h0
      · simp [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
      · simp [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
    have hmul : ∫ ω, f ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω ∂iidMeasure μ₁ =
        (∫ ω, f ω ∂iidMeasure μ₁) * ∫ ω, s.indicator (1 : (ℕ → 𝒳) → ℝ) ω ∂iidMeasure μ₁ := by
      have h1 : (fun ω ↦ f ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω) =
          fun ω ↦ fp ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω -
            fn ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω := by
        ext ω; rw [hf_decomp]; dsimp; ring
      have hp_ind : Integrable (fun ω ↦ fp ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω) (iidMeasure μ₁) :=
        hfp_int.indicator hmeas_s |>.congr (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ s <;> simp [hω])
      have hn_ind : Integrable (fun ω ↦ fn ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω) (iidMeasure μ₁) :=
        hfn_int.indicator hmeas_s |>.congr (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ s <;> simp [hω])
      rw [h1, integral_sub hp_ind hn_ind,
        hnonneg_mul fp hfp_m (fun _ ↦ le_max_right _ _) hfp_int,
        hnonneg_mul fn hfn_m (fun _ ↦ le_max_right _ _) hfn_int,
        hf_decomp, integral_sub hfp_int hfn_int, sub_mul]
    have hlhs : ∫ ω, f ω * s.indicator (1 : (ℕ → 𝒳) → ℝ) ω ∂iidMeasure μ₁ =
        ∫ ω in s, f ω ∂iidMeasure μ₁ := by
      rw [← integral_indicator hmeas_s]
      congr 1 with ω; by_cases hω : ω ∈ s <;> simp [hω]
    have hrhs : ∫ ω, s.indicator (1 : (ℕ → 𝒳) → ℝ) ω ∂iidMeasure μ₁ =
        ((iidMeasure μ₁) s).toReal := by
      rw [integral_indicator_one hmeas_s, measureReal_def]
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  have hmean0 : ∫ ω, (logIncrementReal Eseq n ω - c) ∂iidMeasure μ₁ = 0 := by
    simp_rw [hL_eq]
    have h1 : Integrable (fun ω : ℕ → 𝒳 ↦ logVal E (ω n)) (iidMeasure μ₁) := by
      have hm : Integrable (logVal E) ((iidMeasure μ₁).map (fun ω : ℕ → 𝒳 ↦ ω n)) := by
        rwa [hmap n]
      exact hm.comp_measurable (measurable_pi_apply n)
    rw [integral_sub h1 (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hint_map : ∫ ω, logVal E (ω n) ∂iidMeasure μ₁ = ∫ x, logVal E x ∂μ₁ := by
      have hm := (integral_map (μ := iidMeasure μ₁) (φ := fun ω ↦ ω n) (f := logVal E)
        (measurable_pi_apply n).aemeasurable (measurable_logVal hE).aestronglyMeasurable).symm
      rwa [hmap n] at hm
    rw [hint_map, ← hc_eq, sub_self]
  filter_upwards [hce] with ω hω
  rw [hω, hmean0]
  exact le_rfl

/-- Single-step identity `(rung6Majorant μ₁ E c s : EReal) = s * c - tiltedExponent μ₁ E s` under
`IsIIDIncHyp μ₁ E c` for all `s : ℝ`. -/
theorem coe_rung6Majorant_eq {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c) (s : ℝ) :
    (rung6Majorant μ₁ E c s : EReal) = (s * c : ℝ) - tiltedExponent μ₁ E s := by
  obtain ⟨hE, hE_ae, hint, hc_eq, _⟩ := isIIDIncHyp_iff.mp h
  have hj := tiltedExponent_le_mul_mean hE hE_ae hint s
  rw [← hc_eq] at hj
  have hnn : (0 : EReal) ≤ (s * c : ℝ) - tiltedExponent μ₁ E s := by
    rcases eq_top_or_lt_top (tiltedExponent μ₁ E s) with htop | hlt
    · rw [htop] at hj; exact absurd hj (EReal.coe_lt_top _).not_ge
    · rcases eq_bot_or_bot_lt (tiltedExponent μ₁ E s) with hbot | hgt
      · rw [hbot, sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top]; exact le_top
      · lift tiltedExponent μ₁ E s to ℝ using ⟨hlt.ne, hgt.ne'⟩ with r
        rw [← EReal.coe_sub]
        exact EReal.coe_nonneg.mpr (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hj))
  rw [rung6Majorant_def, max_eq_left hnn, EReal.coe_toENNReal hnn]

/-- Single-step anchored CGF identity: `log E_{μ₁}[e^{s c} E^{-s}] = s c - Λ_s(E)`. -/
theorem log_lintegral_anchored_eq_sub_tiltedExponent (μ₁ : Measure 𝒳) (E : 𝒳 → ℝ≥0∞) (c s : ℝ) :
    ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s) ∂μ₁) =
      (s * c : ℝ) - tiltedExponent μ₁ E s := by
  have hc_ne_top : ENNReal.ofReal (Real.exp (s * c)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hc_ne_top, ENNReal.log_mul_add,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, tiltedExponent_def,
    sub_eq_add_neg, neg_neg]

/-- **Rung 6 exact majorant and minimality** (`cor:rung6`): under `IsIIDIncHyp μ₁ E c`,
`rung6Majorant μ₁ E c` is an `IsMajorant` on `[0, ∞)`, achieves equality with `anchoredCondCGF`
`iidMeasure μ₁`-a.s. at every step `n` and tilt `s ≥ 0`, and is pointwise dominated by every
other majorant. -/
theorem isMajorant_rung6_exact {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c) :
    IsMajorant (fun n ω ↦ E (ω n)) (fun _ _ ↦ c) ⊤
      (fun _ s _ ↦ rung6Majorant μ₁ E c s) (iidFiltration 𝒳) (iidMeasure μ₁) ∧
    (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s →
      ∀ᵐ ω ∂iidMeasure μ₁,
        anchoredCondCGF (iidMeasure μ₁) (iidFiltration 𝒳) (fun k ω' ↦ E (ω' k))
          (fun _ _ ↦ c) n s ω = (rung6Majorant μ₁ E c s : EReal)) ∧
    (∀ (sMax : ℝ≥0∞) (ψ : ℕ → ℝ → (ℕ → 𝒳) → ℝ≥0∞),
      IsMajorant (fun n ω ↦ E (ω n)) (fun _ _ ↦ c) sMax ψ (iidFiltration 𝒳) (iidMeasure μ₁) →
      ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
        ∀ᵐ ω ∂iidMeasure μ₁, rung6Majorant μ₁ E c s ≤ ψ n s ω) := by
  obtain ⟨hE, _, _, _, _⟩ := isIIDIncHyp_iff.mp h
  have hstep_eq : ∀ s : ℝ,
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s) ∂μ₁) =
        (rung6Majorant μ₁ E c s : EReal) := fun s ↦ by
    rw [log_lintegral_anchored_eq_sub_tiltedExponent, coe_rung6Majorant_eq h s]
  have hmaj : IsMajorant (fun n ω ↦ E (ω n)) (fun _ _ ↦ c) ⊤
      (fun _ s _ ↦ rung6Majorant μ₁ E c s) (iidFiltration 𝒳) (iidMeasure μ₁) :=
    iid_isMajorant hE ENNReal.zero_lt_top (rung6Majorant_zero μ₁ E c)
      fun s _ _ ↦ (hstep_eq s).le
  have hae_eq : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s →
      ∀ᵐ ω ∂iidMeasure μ₁,
        anchoredCondCGF (iidMeasure μ₁) (iidFiltration 𝒳) (fun k ω' ↦ E (ω' k))
          (fun _ _ ↦ c) n s ω = (rung6Majorant μ₁ E c s : EReal) := by
    intro n s _
    have hFmeas : Measurable (fun x : 𝒳 ↦ ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s)) :=
      measurable_const.mul (hE.pow_const (-s))
    have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance)
        (iidFiltration 𝒳 n) (iidMeasure μ₁) := by
      have hpi : iIndep (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω k) inferInstance)
          (iidMeasure μ₁) := by
        rw [iidMeasure_def]
        exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁) (X := fun _ x ↦ x) fun _ ↦ measurable_id
      have hdisj : Disjoint ({n} : Set ℕ) {k : ℕ | k < n} := by simp [Set.disjoint_singleton_left]
      simpa [iidFiltration_apply, iSup_singleton] using
        indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) hpi hdisj
    have hmap : (iidMeasure μ₁).map (fun ω : ℕ → 𝒳 ↦ ω n) = μ₁ := by
      rw [iidMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) n
    have hint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s) ∂iidMeasure μ₁ =
        ∫⁻ x, ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s) ∂μ₁ := by
      have hm := (lintegral_map (μ := iidMeasure μ₁) hFmeas (measurable_pi_apply n)).symm
      rwa [hmap] at hm
    have hcond : (iidMeasure μ₁)⁻[fun ω ↦ ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s) |
        iidFiltration 𝒳 n] =ᵐ[iidMeasure μ₁]
        fun _ ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (s * c)) * E x ^ (-s) ∂μ₁ := by
      rw [← hint_eq]
      refine (ae_eq_condLExp (hm := (iidFiltration 𝒳).le n) (iidMeasure μ₁)
        (fun ω ↦ ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s)) measurable_const
        fun A hA ↦ ?_).symm
      rw [setLIntegral_const]
      have hmeas_A : MeasurableSet A := (iidFiltration 𝒳).le n A hA
      have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        ((measurable_pi_apply n).comap_le) ((iidFiltration 𝒳).le n) hind
        (hFmeas.comp (Measurable.of_comap_le le_rfl))
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA)
      have hlhs : ∫⁻ ω, (ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s)) *
            A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ =
          ∫⁻ ω in A, ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s) ∂iidMeasure μ₁ := by
        rw [← lintegral_indicator hmeas_A]
        congr 1 with ω; by_cases hω : ω ∈ A <;> simp [hω]
      have hrhs : ∫⁻ ω, A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ = iidMeasure μ₁ A := by
        rw [lintegral_indicator_one hmeas_A]
      change ∫⁻ ω, (ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s)) *
            A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ =
          (∫⁻ ω, ENNReal.ofReal (Real.exp (s * c)) * E (ω n) ^ (-s) ∂iidMeasure μ₁) *
            ∫⁻ ω, A.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₁ at hmul
      rw [hlhs, hrhs] at hmul
      exact hmul.symm
    filter_upwards [hcond] with ω hω
    rw [anchoredCondCGF_def, anchoredCondMGF_def]
    change ENNReal.log ((iidMeasure μ₁)⁻[fun ω' ↦
      ENNReal.ofReal (Real.exp (s * c)) * E (ω' n) ^ (-s) | iidFiltration 𝒳 n] ω) = _
    rw [hω, hstep_eq s]
  refine ⟨hmaj, hae_eq, fun sMax ψ hψ n s hs0 hsMax ↦ ?_⟩
  filter_upwards [hae_eq n s hs0, (isMajorant_iff.mp hψ).2.2.2 n s hs0 hsMax] with ω hEq hle
  rw [hEq] at hle
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hle

/-- **Rate function of Rung 6** (`cor:rung6`): for every `x : ℝ`,
`ψ^⋆(x) = sup_{s ≥ 0} {Λ_s(E) - s (c - x)}` (and coincides with `dualityDual μ₁ E (c - x)`). -/
theorem rateFun_rung6 {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c) (x : ℝ) :
    rateFun ⊤ (rung6Majorant μ₁ E c) x =
      ⨆ (s : ℝ) (_ : 0 ≤ s),
        (max (tiltedExponent μ₁ E s - ((s * (c - x) : ℝ) : EReal)) 0).toENNReal ∧
    rateFun ⊤ (rung6Majorant μ₁ E c) x = dualityDual μ₁ E (c - x) := by
  obtain ⟨hE, hE_ae, _, _, _⟩ := isIIDIncHyp_iff.mp h
  have h1 : rateFun ⊤ (rung6Majorant μ₁ E c) x = dualityDual μ₁ E (c - x) := by
    rw [rateFun_def, dualityDual_def]
    refine le_antisymm (iSup₂_le fun s ⟨hs0, _, hfin⟩ ↦ ?_) (iSup₂_le fun s ⟨hs0, hs_fin⟩ ↦ ?_)
    · have hcoe := coe_rung6Majorant_eq h s
      have hs_fin : negLogMGF μ₁ E s ≠ ⊤ := by
        intro htop
        rw [tiltedExponent_eq_neg_negLogMGF, htop, EReal.neg_top, sub_eq_add_neg,
          EReal.neg_bot, EReal.coe_add_top] at hcoe
        exact hfin (EReal.coe_ennreal_eq_top_iff.mp hcoe)
      have hne_bot := negLogMGF_ne_bot hE hE_ae s
      have hcoe_eq : negLogMGF μ₁ E s = ((negLogMGF μ₁ E s).toReal : EReal) :=
        (EReal.coe_toReal hs_fin hne_bot).symm
      have hEq : (rung6Majorant μ₁ E c s : EReal) =
          ((s * c + (negLogMGF μ₁ E s).toReal : ℝ) : EReal) := by
        rw [hcoe, tiltedExponent_eq_neg_negLogMGF, sub_eq_add_neg, neg_neg]
        conv_lhs => rw [hcoe_eq]
        rw [EReal.coe_add]
      have hnn : 0 ≤ s * c + (negLogMGF μ₁ E s).toReal := by
        have h0 : (0 : EReal) ≤ (rung6Majorant μ₁ E c s : EReal) := EReal.coe_ennreal_nonneg _
        rwa [hEq, EReal.coe_nonneg] at h0
      have htr : (rung6Majorant μ₁ E c s).toReal = s * c + (negLogMGF μ₁ E s).toReal := by
        have henn : rung6Majorant μ₁ E c s =
            ENNReal.ofReal (s * c + (negLogMGF μ₁ E s).toReal) := by
          apply EReal.coe_ennreal_injective
          rw [hEq, EReal.coe_ennreal_ofReal, max_eq_left hnn]
        rw [henn, ENNReal.toReal_ofReal hnn]
      refine le_iSup₂_of_le s ⟨hs0, hs_fin⟩ ?_
      rw [htr]
      exact le_of_eq (by congr 1; ring)
    · have hne_bot := negLogMGF_ne_bot hE hE_ae s
      have hcoe := coe_rung6Majorant_eq h s
      have hcoe_eq : negLogMGF μ₁ E s = ((negLogMGF μ₁ E s).toReal : EReal) :=
        (EReal.coe_toReal hs_fin hne_bot).symm
      have hEq : (rung6Majorant μ₁ E c s : EReal) =
          ((s * c + (negLogMGF μ₁ E s).toReal : ℝ) : EReal) := by
        rw [hcoe, tiltedExponent_eq_neg_negLogMGF, sub_eq_add_neg, neg_neg]
        conv_lhs => rw [hcoe_eq]
        rw [EReal.coe_add]
      have hfin : rung6Majorant μ₁ E c s ≠ ⊤ := by
        intro htop; rw [htop, EReal.coe_ennreal_top] at hEq
        exact (EReal.coe_ne_top _) hEq.symm
      have hnn : 0 ≤ s * c + (negLogMGF μ₁ E s).toReal := by
        have h0 : (0 : EReal) ≤ (rung6Majorant μ₁ E c s : EReal) := EReal.coe_ennreal_nonneg _
        rwa [hEq, EReal.coe_nonneg] at h0
      have htr : (rung6Majorant μ₁ E c s).toReal = s * c + (negLogMGF μ₁ E s).toReal := by
        have henn : rung6Majorant μ₁ E c s =
            ENNReal.ofReal (s * c + (negLogMGF μ₁ E s).toReal) := by
          apply EReal.coe_ennreal_injective
          rw [hEq, EReal.coe_ennreal_ofReal, max_eq_left hnn]
        rw [henn, ENNReal.toReal_ofReal hnn]
      refine le_iSup₂_of_le s ⟨hs0, ENNReal.ofReal_lt_top, hfin⟩ ?_
      rw [htr]
      exact le_of_eq (by congr 1; ring)
  refine ⟨?_, h1⟩
  rw [h1, dualityDual_def]
  refine le_antisymm (iSup₂_le fun s ⟨hs0, hs_fin⟩ ↦ ?_) (iSup₂_le fun s hs0 ↦ ?_)
  · refine le_iSup₂_of_le s hs0 ?_
    have hne_bot := negLogMGF_ne_bot hE hE_ae s
    have hcoe_eq : negLogMGF μ₁ E s = ((negLogMGF μ₁ E s).toReal : EReal) :=
      (EReal.coe_toReal hs_fin hne_bot).symm
    have hrew : tiltedExponent μ₁ E s - ((s * (c - x) : ℝ) : EReal) =
        ((-(negLogMGF μ₁ E s).toReal - s * (c - x) : ℝ) : EReal) := by
      rw [tiltedExponent_eq_neg_negLogMGF]
      conv_lhs => rw [hcoe_eq]
      rw [← EReal.coe_neg, ← EReal.coe_sub]
    rw [hrew, toENNReal_max_coe_zero_rung6]
    exact le_of_eq (by congr 1; ring)
  · by_cases hs_fin : negLogMGF μ₁ E s = ⊤
    · rw [tiltedExponent_eq_neg_negLogMGF, hs_fin, EReal.neg_top, EReal.bot_sub,
        max_eq_right bot_le, EReal.toENNReal_zero]
      exact zero_le (α := ℝ≥0∞)
    · refine le_iSup₂_of_le s ⟨hs0, hs_fin⟩ ?_
      have hne_bot := negLogMGF_ne_bot hE hE_ae s
      have hcoe_eq : negLogMGF μ₁ E s = ((negLogMGF μ₁ E s).toReal : EReal) :=
        (EReal.coe_toReal hs_fin hne_bot).symm
      have hrew : tiltedExponent μ₁ E s - ((s * (c - x) : ℝ) : EReal) =
          ((-(negLogMGF μ₁ E s).toReal - s * (c - x) : ℝ) : EReal) := by
        rw [tiltedExponent_eq_neg_negLogMGF]
        conv_lhs => rw [hcoe_eq]
        rw [← EReal.coe_neg, ← EReal.coe_sub]
      rw [hrew, toENNReal_max_coe_zero_rung6]
      exact le_of_eq (by congr 1; ring)

/-- At `x = c`, the Rung 6 rate function equals the Chernoff–Stein exponent `Λ(E)`. -/
theorem rateFun_rung6_at_drift {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c) :
    rateFun ⊤ (rung6Majorant μ₁ E c) c = chernoffSteinExp μ₁ E := by
  rw [(rateFun_rung6 h c).1, chernoffSteinExp_def]
  simp

/-- Bridge between `dualityDual μ₁ E y` and `cramerRate (logVal E) μ₁ y` for `y ≤ E_{μ₁}[log E]`.
-/
theorem dualityDual_eq_cramerRate_of_le_mean {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ x ∂μ₁, 0 < E x ∧ E x < ⊤)
    (hint : Integrable (logVal E) μ₁) {y : ℝ} (hy : y ≤ ∫ x, logVal E x ∂μ₁) :
    dualityDual μ₁ E y = cramerRate (logVal E) μ₁ y := by
  rw [cramerRate_eq_cramerRateNeg_of_le hint hy, cramerRateNeg_def, dualityDual_def]
  refine le_antisymm (iSup₂_le fun s ⟨hs0, hs_fin⟩ ↦ ?_) (sSup_le ?_)
  · have hint_exp : -s ∈ integrableExpSet (logVal E) μ₁ :=
      (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs_fin
    have hcgf : (negLogMGF μ₁ E s).toReal = cgf (logVal E) μ₁ (-s) := by
      rw [negLogMGF_eq_coe_log_integral hE hE_ae hs_fin, EReal.toReal_coe, cgf, mgf]
    refine le_sSup ⟨-s, ⟨hint_exp, neg_nonpos.mpr hs0⟩, ?_⟩
    rw [hcgf]
  · rintro _ ⟨u, ⟨hu_int, hu0⟩, rfl⟩
    have hs_fin : negLogMGF μ₁ E (-u) ≠ ⊤ := by
      rw [negLogMGF_ne_top_iff_integrable_exp hE hE_ae]
      change Integrable (fun ω ↦ Real.exp (u * logVal E ω)) μ₁ at hu_int
      simpa using hu_int
    have hcgf : (negLogMGF μ₁ E (-u)).toReal = cgf (logVal E) μ₁ u := by
      rw [negLogMGF_eq_coe_log_integral hE hE_ae hs_fin, EReal.toReal_coe, cgf, mgf]
      simp
    refine le_iSup₂_of_le (-u) ⟨neg_nonneg.mpr hu0, hs_fin⟩ ?_
    simp [hcgf]

/-- In particular, under `IsIIDIncHyp μ₁ E c`, `chernoffSteinExp μ₁ E = cramerRate (logVal E) μ₁ 0`
(`Λ(E) = I(0)`). -/
theorem chernoffSteinExp_eq_cramerRate_zero {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c) :
    chernoffSteinExp μ₁ E = cramerRate (logVal E) μ₁ 0 := by
  obtain ⟨hE, hE_ae, hint, hc_eq, hc_pos⟩ := isIIDIncHyp_iff.mp h
  rw [← rateFun_rung6_at_drift h, (rateFun_rung6 h c).2, sub_self,
    dualityDual_eq_cramerRate_of_le_mean hE hE_ae hint (by linarith)]

/-- **Optimizing tilt equation of Rung 6** (`cor:rung6`, `eq:sstar-rung6`): for every interior tilt
`s ∈ (0, s_max)` (where `s_max = dualitySMax μ₁ E`), `d/ds Λ_s(E) = E_{Q_s}[log E]`, so the
stationarity condition `(d/ds)(t Λ_s(E) - s ℓ) = 0` is `E_{Q_s}[log E] = ℓ / t`. -/
theorem rung6_optimising_tilt_stationarity {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ x ∂μ₁, 0 < E x ∧ E x < ⊤)
    {s : ℝ} (hs0 : 0 < s) (hsMax : ENNReal.ofReal s < dualitySMax μ₁ E)
    {t : ℕ} (ht : 0 < t) (ℓ : ℝ) :
    HasDerivAt (fun u ↦ (tiltedExponent μ₁ E u).toReal)
      (∫ x, logVal E x ∂tiltedLaw μ₁ E s) s ∧
    HasDerivAt (fun u ↦ (t : ℝ) * (tiltedExponent μ₁ E u).toReal - u * ℓ)
      ((t : ℝ) * (∫ x, logVal E x ∂tiltedLaw μ₁ E s) - ℓ) s ∧
    (deriv (fun u ↦ (t : ℝ) * (tiltedExponent μ₁ E u).toReal - u * ℓ) s = 0 ↔
      ∫ x, logVal E x ∂tiltedLaw μ₁ E s = ℓ / (t : ℝ)) := by
  have hd_neg := hasDerivAt_negLogMGF_toReal hE hE_ae hs0 hsMax
  have hXint := integrable_logVal_tiltedLaw_of_interior hE hE_ae hs0 hsMax
  have hmean_eq : (tiltedMean μ₁ E s).toReal = ∫ x, logVal E x ∂tiltedLaw μ₁ E s := by
    rw [tiltedMean_def, extExpectation_eq_coe_integral hXint, EReal.toReal_coe]
  have hfun_eq : (fun u ↦ (tiltedExponent μ₁ E u).toReal) =
      fun u ↦ -(negLogMGF μ₁ E u).toReal := by
    ext u
    rw [tiltedExponent_eq_neg_negLogMGF]
    rcases eq_top_or_lt_top (negLogMGF μ₁ E u) with htop | hlt
    · simp [htop]
    · rcases eq_bot_or_bot_lt (negLogMGF μ₁ E u) with hbot | hgt
      · simp [hbot]
      · lift negLogMGF μ₁ E u to ℝ using ⟨hlt.ne, hgt.ne'⟩ with r
        simp [← EReal.coe_neg]
  have hd_tilt : HasDerivAt (fun u ↦ (tiltedExponent μ₁ E u).toReal)
      (∫ x, logVal E x ∂tiltedLaw μ₁ E s) s := by
    rw [hfun_eq, ← hmean_eq, ← neg_neg (tiltedMean μ₁ E s).toReal]
    exact hd_neg.neg
  have hd_obj : HasDerivAt (fun u ↦ (t : ℝ) * (tiltedExponent μ₁ E u).toReal - u * ℓ)
      ((t : ℝ) * (∫ x, logVal E x ∂tiltedLaw μ₁ E s) - ℓ) s := by
    have hlin : HasDerivAt (fun u : ℝ ↦ u * ℓ) (1 * ℓ) s := (hasDerivAt_id s).mul_const ℓ
    simpa [one_mul] using (hd_tilt.const_mul (t : ℝ)).fun_sub hlin
  refine ⟨hd_tilt, hd_obj, ?_⟩
  rw [hd_obj.deriv]
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  constructor
  · intro h0
    rw [eq_div_iff ht_ne, mul_comm]
    linarith
  · intro hEq
    rw [hEq, mul_div_cancel₀ _ ht_ne, sub_self]

/-- **Rung 6 finite-horizon type-II error bound** (`cor:rung6`, `eq:bound-rung6`): under
`IsIIDIncHyp μ₁ E c`, for every horizon `t : ℕ` and level `α ∈ (0, 1)` (writing `ℓ = log(1 / α)`),
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-sup_{s ≥ 0} {t Λ_s(E) - s ℓ})`. -/
theorem rung6_typeII_bound {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c)
    (t : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let ℓ := Real.log (1 / α)
    sequentialTypeII (iidMeasure μ₁) (fun n ω ↦ E (ω n)) t α ≤
      fixedHorizonTypeII (iidMeasure μ₁) (fun n ω ↦ E (ω n)) t α ∧
    fixedHorizonTypeII (iidMeasure μ₁) (fun n ω ↦ E (ω n)) t α ≤
      expNegRate (⨆ (s : ℝ) (_ : 0 ≤ s),
        (max ((t : EReal) * tiltedExponent μ₁ E s - ((s * ℓ : ℝ) : EReal)) 0).toENNReal) := by
  intro ℓ
  refine ⟨sequentialTypeII_le_fixedHorizonTypeII _ _ t hα0 hα1, ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hsup0 : (⨆ (s : ℝ) (_ : 0 ≤ s),
        (max (((0 : ℕ) : EReal) * tiltedExponent μ₁ E s - ((s * ℓ : ℝ) : EReal)) 0).toENNReal) =
        0 := by
      refine le_antisymm (iSup₂_le fun s hs0 ↦ ?_) (zero_le (α := ℝ≥0∞))
      have hℓ_pos : 0 < ℓ := Real.log_pos ((one_lt_div hα0).mpr hα1)
      have h0mul : ((0 : ℕ) : EReal) * tiltedExponent μ₁ E s - ((s * ℓ : ℝ) : EReal) =
          ((- (s * ℓ) : ℝ) : EReal) := by
        simp [EReal.coe_neg]
      rw [h0mul, toENNReal_max_coe_zero_rung6]
      exact (ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (mul_nonneg hs0 hℓ_pos.le))).le
    rw [hsup0, expNegRate_zero, fixedHorizonTypeII_def, measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  obtain ⟨hE, hE_ae, hint, hc_eq, _⟩ := isIIDIncHyp_iff.mp h
  have hbound := iid_typeII_bound hE (hE_ae.mono fun _ hx ↦ hx.2) ENNReal.zero_lt_top
    (rung6Majorant_zero μ₁ E c) (fun s _ _ ↦ by
      rw [log_lintegral_anchored_eq_sub_tiltedExponent, coe_rung6Majorant_eq h s]) ht hα0 hα1
  by_cases htc : (t : ℝ) * c < ℓ
  · have hsup0 : (⨆ (s : ℝ) (_ : 0 ≤ s),
        (max ((t : EReal) * tiltedExponent μ₁ E s - ((s * ℓ : ℝ) : EReal)) 0).toENNReal) = 0 := by
      refine le_antisymm (iSup₂_le fun s hs0 ↦ ?_) (zero_le (α := ℝ≥0∞))
      have hj := tiltedExponent_le_mul_mean hE hE_ae hint s
      rw [← hc_eq] at hj
      have hcast : (t : EReal) = ((t : ℝ) : EReal) := by push_cast; rfl
      have hmul : (t : EReal) * tiltedExponent μ₁ E s ≤ (((t : ℝ) * (s * c) : ℝ) : EReal) := by
        rw [hcast]
        exact (mul_le_mul_of_nonneg_left hj (EReal.coe_nonneg.mpr (Nat.cast_nonneg t))).trans_eq
          (EReal.coe_mul _ _).symm
      have hle_sℓ : (((t : ℝ) * (s * c) : ℝ) : EReal) ≤ ((s * ℓ : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by nlinarith)
      have hsub_np : (t : EReal) * tiltedExponent μ₁ E s - ((s * ℓ : ℝ) : EReal) ≤ 0 := by
        rcases eq_bot_or_bot_lt ((t : EReal) * tiltedExponent μ₁ E s) with hb | hgt
        · simp [hb]
        · have hlt_top : (t : EReal) * tiltedExponent μ₁ E s < ⊤ :=
            (hmul.trans hle_sℓ).trans_lt (EReal.coe_lt_top _)
          lift (t : EReal) * tiltedExponent μ₁ E s to ℝ using ⟨hlt_top.ne, hgt.ne'⟩ with r
          have hr : r ≤ s * ℓ := EReal.coe_le_coe_iff.mp (hmul.trans hle_sℓ)
          rw [← EReal.coe_sub]
          exact EReal.coe_nonpos.mpr (sub_nonpos.mpr hr)
      rw [max_eq_right hsub_np, EReal.toENNReal_zero]
    rw [hsup0, expNegRate_zero, fixedHorizonTypeII_def, measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  · push Not at htc
    refine hbound.2.trans ?_
    refine expNegRate_antitone ?_
    have hΔ : deviation (fun k ↦ (k : ℝ) * c) α t = (t : ℝ) * c - ℓ := by
      rw [deviation_def, max_eq_left (sub_nonneg.mpr htc)]
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hcx : c - deviation (fun k ↦ (k : ℝ) * c) α t / (t : ℝ) = ℓ / (t : ℝ) := by
      rw [hΔ]; field_simp [ht_pos.ne']; ring
    rw [(rateFun_rung6 h _).1, hcx, ENNReal.mul_iSup]
    refine le_of_eq (iSup_congr fun s ↦ ?_)
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun _ ↦ ?_
    by_cases hs_top : negLogMGF μ₁ E s = ⊤
    · have hbot : tiltedExponent μ₁ E s = ⊥ := by
        rw [tiltedExponent_eq_neg_negLogMGF, hs_top, EReal.neg_top]
      have ht_pos_ereal : (0 : EReal) < (t : EReal) := by
        have hcast : (t : EReal) = ((t : ℝ) : EReal) := by push_cast; rfl
        rw [hcast]; exact EReal.coe_pos.mpr ht_pos
      rw [hbot, EReal.mul_bot_of_pos ht_pos_ereal, EReal.bot_sub, EReal.bot_sub,
        max_eq_right bot_le, EReal.toENNReal_zero, mul_zero]
    · have hne_bot := negLogMGF_ne_bot hE hE_ae s
      have hcast : (t : EReal) = ((t : ℝ) : EReal) := by push_cast; rfl
      have hcoe_eq : negLogMGF μ₁ E s = ((negLogMGF μ₁ E s).toReal : EReal) :=
        (EReal.coe_toReal hs_top hne_bot).symm
      have hrew1 : tiltedExponent μ₁ E s - ((s * (ℓ / (t : ℝ)) : ℝ) : EReal) =
          ((-(negLogMGF μ₁ E s).toReal - s * (ℓ / (t : ℝ)) : ℝ) : EReal) := by
        rw [tiltedExponent_eq_neg_negLogMGF]
        conv_lhs => rw [hcoe_eq]
        rw [← EReal.coe_neg, ← EReal.coe_sub]
      have hrew2 : (t : EReal) * tiltedExponent μ₁ E s - ((s * ℓ : ℝ) : EReal) =
          (((t : ℝ) * (-(negLogMGF μ₁ E s).toReal) - s * ℓ : ℝ) : EReal) := by
        rw [hcast, tiltedExponent_eq_neg_negLogMGF]
        conv_lhs => rw [hcoe_eq]
        rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_sub]
      rw [hrew1, hrew2, toENNReal_max_coe_zero_rung6, toENNReal_max_coe_zero_rung6,
        ← ENNReal.ofReal_natCast t, ← ENNReal.ofReal_mul ht_pos.le]
      congr 1
      field_simp [ht_pos.ne']

/-- **Exact Cramér limit for Rung 6 (`EReal` form)** (`cor:rung6`, `eq:cramerlimit`): under
`IsIIDIncHyp μ₁ E c` and `0 ∈ interior {x | cramerRate (logVal E) μ₁ x < ⊤}`, for every fixed
`α ∈ (0, 1)`, `((t + 1)⁻¹ : EReal) * ENNReal.log (iidMeasure μ₁ {ω | W_{t+1} ≤ 1 / α})` tends to
`-(chernoffSteinExp μ₁ E : EReal)` as `t → ∞`. -/
theorem rung6_cramer_limit_ereal {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c)
    (h0_int : 0 ∈ interior {x : ℝ | cramerRate (logVal E) μ₁ x < ⊤})
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (iidMeasure μ₁ {ω | wealth (fun k ω' ↦ E (ω' k)) (n + 1) ω ≤
          ENNReal.ofReal (1 / α)}))
      atTop (𝓝 (-(chernoffSteinExp μ₁ E : EReal))) := by
  obtain ⟨hE, hE_ae, hint, hc_eq, hc_pos⟩ := isIIDIncHyp_iff.mp h
  let Y : ℕ → (ℕ → 𝒳) → ℝ := fun k ω ↦ logVal E (ω k)
  have hmap_k : ∀ k : ℕ, (iidMeasure μ₁).map (fun ω : ℕ → 𝒳 ↦ ω k) = μ₁ := fun k ↦ by
    rw [iidMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁) k
  have hindep : iIndepFun Y (iidMeasure μ₁) := by
    have hpi : iIndepFun (fun (k : ℕ) (ω : ℕ → 𝒳) ↦ ω k) (iidMeasure μ₁) := by
      rw [iidMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁) (X := fun _ x ↦ x) fun _ ↦ measurable_id
    exact hpi.comp (fun _ ↦ logVal E) fun _ ↦ measurable_logVal hE
  have hmap_Y : ∀ k : ℕ, (iidMeasure μ₁).map (Y k) = μ₁.map (logVal E) := fun k ↦ by
    have hcomp : Y k = logVal E ∘ (fun ω : ℕ → 𝒳 ↦ ω k) := rfl
    rw [hcomp, ← Measure.map_map (measurable_logVal hE) (measurable_pi_apply k), hmap_k k]
  have hident : ∀ k : ℕ, IdentDistrib (Y k) (Y 0) (iidMeasure μ₁) (iidMeasure μ₁) := fun k ↦
    ⟨((measurable_logVal hE).comp (measurable_pi_apply k)).aemeasurable,
      ((measurable_logVal hE).comp (measurable_pi_apply 0)).aemeasurable,
      (hmap_Y k).trans (hmap_Y 0).symm⟩
  have hY0_law : IdentDistrib (Y 0) (logVal E) (iidMeasure μ₁) μ₁ :=
    ⟨((measurable_logVal hE).comp (measurable_pi_apply 0)).aemeasurable,
      (measurable_logVal hE).aemeasurable, hmap_Y 0⟩
  have hY0_int : Integrable (Y 0) (iidMeasure μ₁) := by
    have hm : Integrable (logVal E) ((iidMeasure μ₁).map (fun ω : ℕ → 𝒳 ↦ ω 0)) := by
      rwa [hmap_k 0]
    exact hm.comp_measurable (measurable_pi_apply 0)
  have hY0_mean : (iidMeasure μ₁)[Y 0] = c := by
    dsimp [Y]
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_logVal hE).aestronglyMeasurable, hmap_k 0, ← hc_eq]
  have hrate_eq : cramerRate (Y 0) (iidMeasure μ₁) = cramerRate (logVal E) μ₁ :=
    hY0_law.cramerRate_eq
  have h0_int' : 0 ∈ interior {x : ℝ | cramerRate (Y 0) (iidMeasure μ₁) x < ⊤} := by
    rwa [hrate_eq]
  have hℓ : 0 ≤ Real.log (1 / α) := (Real.log_pos ((one_lt_div hα0).mpr hα1)).le
  have hlim := tendsto_inv_mul_log_prob_empiricalMean_le_div_of_cramerRate_finite
    hindep hident hY0_int (by rwa [hY0_mean]) h0_int' hℓ
  rw [hrate_eq, ← chernoffSteinExp_eq_cramerRate_zero h] at hlim
  refine hlim.congr fun n ↦ ?_
  congr 2
  have hall_ae : ∀ᵐ ω ∂iidMeasure μ₁, ∀ k < n + 1, 0 < E (ω k) ∧ E (ω k) < ⊤ := by
    refine (ae_ball_iff (Set.to_countable ({k : ℕ | k < n + 1}))).mpr fun k _ ↦ ?_
    rw [ae_iff] at hE_ae ⊢
    have hpre : {ω : ℕ → 𝒳 | ¬ (0 < E (ω k) ∧ E (ω k) < ⊤)} =
        (fun ω ↦ ω k) ⁻¹' {x | ¬ (0 < E x ∧ E x < ⊤)} := rfl
    have hm : MeasurableSet {x : 𝒳 | 0 < E x ∧ E x < ⊤} :=
      (hE measurableSet_Ioi).inter (hE measurableSet_Iio)
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hm.compl, hmap_k k]
    exact hE_ae
  refine measure_congr ?_
  filter_upwards [hall_ae] with ω hω
  have hW_pos : 0 < wealth (fun k ω' ↦ E (ω' k)) (n + 1) ω := by
    rw [wealth_def, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ (hω k (Finset.mem_range.mp hk)).1.ne'
  have hW_lt : wealth (fun k ω' ↦ E (ω' k)) (n + 1) ω < ⊤ := by
    rw [wealth_def]
    exact ENNReal.prod_lt_top fun k hk ↦ (hω k (Finset.mem_range.mp hk)).2
  have hsum := log_wealth_toReal_eq_sum (E := fun k ω' ↦ E (ω' k)) (t := n + 1) (ω := ω)
    (fun k hk ↦ (hω k hk).1) (fun k hk ↦ (hω k hk).2)
  have hW_eq : wealth (fun k ω' ↦ E (ω' k)) (n + 1) ω =
      ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range (n + 1), Y k ω)) := by
    have h1 : (ENNReal.log (wealth (fun k ω' ↦ E (ω' k)) (n + 1) ω)).toReal =
        ∑ k ∈ Finset.range (n + 1), Y k ω := by
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [Y]
      rw [logIncrementReal_def, logVal_def]
    have hlog_coe : ENNReal.log (wealth (fun k ω' ↦ E (ω' k)) (n + 1) ω) =
        ((∑ k ∈ Finset.range (n + 1), Y k ω : ℝ) : EReal) := by
      rw [← h1]
      exact (EReal.coe_toReal (ENNReal.log_eq_top_iff.not.mpr hW_lt.ne)
        (ENNReal.log_eq_bot_iff.not.mpr hW_pos.ne')).symm
    have hexp := congrArg EReal.exp hlog_coe
    rwa [ENNReal.exp_log, EReal.exp_coe] at hexp
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hexp_iff : Real.exp (∑ k ∈ Finset.range (n + 1), Y k ω) ≤ 1 / α ↔
      ∑ k ∈ Finset.range (n + 1), Y k ω ≤ Real.log (1 / α) :=
    ⟨fun h ↦ (Real.log_le_log (Real.exp_pos _) h).trans_eq' (Real.log_exp _),
      fun h ↦ (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (one_div_pos.mpr hα0))⟩
  have hiff : ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), Y k ω ≤
      Real.log (1 / α) / ((n : ℝ) + 1) ↔
      wealth (fun k ω' ↦ E (ω' k)) (n + 1) ω ≤ ENNReal.ofReal (1 / α) := by
    rw [hW_eq, ENNReal.ofReal_le_ofReal_iff (one_div_pos.mpr hα0).le,
      hexp_iff, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos)]
  exact hiff

/-- **Exact Cramér limit for Rung 6 (`ℝ` form)** (`cor:rung6`, `eq:cramerlimit`): under
`IsIIDIncHyp μ₁ E c` and `0 ∈ interior {x | cramerRate (logVal E) μ₁ x < ⊤}`, for every fixed
`α ∈ (0, 1)`, `(1 / t) * Real.log (fixedHorizonTypeII (iidMeasure μ₁) (fun n ω ↦ E (ω n)) t α)`
tends to `-(chernoffSteinExp μ₁ E).toReal` as `t → ∞`. -/
theorem rung6_cramer_limit {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c)
    (h0_int : 0 ∈ interior {x : ℝ | cramerRate (logVal E) μ₁ x < ⊤})
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    chernoffSteinExp μ₁ E < ⊤ ∧
    Tendsto (fun t : ℕ ↦ (1 / (t : ℝ)) *
        Real.log (fixedHorizonTypeII (iidMeasure μ₁) (fun n ω ↦ E (ω n)) t α))
      atTop (𝓝 (-(chernoffSteinExp μ₁ E).toReal)) := by
  have hfin : chernoffSteinExp μ₁ E < ⊤ := by
    rw [chernoffSteinExp_eq_cramerRate_zero h]
    exact interior_subset h0_int
  refine ⟨hfin, ?_⟩
  have hereal := rung6_cramer_limit_ereal h h0_int hα0 hα1
  set L : ℝ := -(chernoffSteinExp μ₁ E).toReal
  have hlim_coe : (-(chernoffSteinExp μ₁ E : EReal)) = (L : EReal) := by
    rw [← EReal.coe_ennreal_toReal hfin.ne, EReal.coe_neg]
  rw [hlim_coe] at hereal
  have hshift : Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) *
      Real.log (fixedHorizonTypeII (iidMeasure μ₁) (fun k ω ↦ E (ω k)) (n + 1) α))
      atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlo_lt : ((L - ε : ℝ) : EReal) < (L : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    have hhi_lt : (L : EReal) < ((L + ε : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    have hev := (hereal.eventually (Ioo_mem_nhds hlo_lt hhi_lt))
    filter_upwards [hev] with n ⟨hgt, hlt⟩
    set P_n := iidMeasure μ₁ {ω | wealth (fun k ω' ↦ E (ω' k)) (n + 1) ω ≤
      ENNReal.ofReal (1 / α)}
    have hPn_ne0 : P_n ≠ 0 := by
      intro h0
      have hn_pos : (0 : EReal) < (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
        EReal.coe_pos.mpr (by positivity)
      rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos hn_pos] at hgt
      exact (EReal.bot_lt_coe _).not_ge hgt.le
    have hPn_lt : P_n ≠ ⊤ := measure_ne_top _ _
    have hval_eq : (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log P_n =
        (((1 / ((n + 1 : ℕ) : ℝ)) *
          Real.log (fixedHorizonTypeII (iidMeasure μ₁) (fun k ω ↦ E (ω k)) (n + 1) α) : ℝ) :
          EReal) := by
      rw [ENNReal.log_pos_real hPn_ne0 hPn_lt, ← EReal.coe_mul,
        fixedHorizonTypeII_def, measureReal_def, one_div]
      congr 2
      push_cast
      rfl
    rw [hval_eq, EReal.coe_lt_coe_iff] at hgt hlt
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hshift

/-- **Sequential Cramér lower bound for Rung 6** (`cor:rung6`, `eq:cramerlimit-seq`): under
`IsIIDIncHyp μ₁ E c` and `0 ∈ interior {x | cramerRate (logVal E) μ₁ x < ⊤}`, for every fixed
`α ∈ (0, 1)`, `(chernoffSteinExp μ₁ E : EReal) ≤ liminf_{t → ∞} (-1/t log γ̄_t(α))`. -/
theorem rung6_sequential_cramer_liminf {μ₁ : Measure 𝒳} [IsProbabilityMeasure μ₁]
    {E : 𝒳 → ℝ≥0∞} {c : ℝ} (h : IsIIDIncHyp μ₁ E c)
    (h0_int : 0 ∈ interior {x : ℝ | cramerRate (logVal E) μ₁ x < ⊤})
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (chernoffSteinExp μ₁ E : EReal) ≤
      liminf (fun n : ℕ ↦ -((((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (iidMeasure μ₁ {ω | ((n + 1 : ℕ) : WithTop ℕ) <
          rejectionTime (fun k ω' ↦ E (ω' k)) α ω}))) atTop := by
  have hereal := rung6_cramer_limit_ereal h h0_int hα0 hα1
  have hneg : Tendsto (fun n : ℕ ↦ -((((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (iidMeasure μ₁ {ω | wealth (fun k ω' ↦ E (ω' k)) (n + 1) ω ≤
        ENNReal.ofReal (1 / α)}))) atTop (𝓝 (chernoffSteinExp μ₁ E : EReal)) := by
    simpa [Function.comp_def] using (continuous_neg (G := EReal)).continuousAt.tendsto.comp hereal
  rw [← hneg.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
  rw [EReal.neg_le_neg_iff]
  have hn_nn : (0 : EReal) ≤ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (by positivity)
  refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) hn_nn
  refine measure_mono fun ω hω ↦ ?_
  rw [mem_ofPred_eq, coe_lt_rejectionTime_iff] at hω
  exact hω (n + 1) (Nat.succ_pos n) le_rfl

end MajorantAndRate

/-! ### Existence of a positive exponent (`lem:positive`, `rem:positive`) -/

section PositiveExponent

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Extended log-expectation** `E_{P₁}[log E] ∈ [-∞, +∞]` for any `[0, ∞]`-valued random
variable `E`, computed directly from the positive and negative parts of `ENNReal.log (E ω)`
without totalizing `log 0 = -∞` or `log ∞ = +∞` to `0`. -/
noncomputable def logExtExpectation (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) : EReal :=
  (∫⁻ ω, (max (ENNReal.log (E ω)) 0).toENNReal ∂P₁ : EReal) -
    (∫⁻ ω, (max (-ENNReal.log (E ω)) 0).toENNReal ∂P₁ : EReal)

/-- Definitional unfolding of `logExtExpectation`. -/
theorem logExtExpectation_def (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) :
    logExtExpectation P₁ E =
      (∫⁻ ω, (max (ENNReal.log (E ω)) 0).toENNReal ∂P₁ : EReal) -
        (∫⁻ ω, (max (-ENNReal.log (E ω)) 0).toENNReal ∂P₁ : EReal) := by
  rfl

/-- When `0 < E < ⊤` `P₁`-a.e., `logExtExpectation P₁ E` agrees with
`extExpectation P₁ (logVal E)`. -/
theorem logExtExpectation_eq_extExpectation {P₁ : Measure Ω} {E : Ω → ℝ≥0∞}
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) :
    logExtExpectation P₁ E = extExpectation P₁ (logVal E) := by
  rw [logExtExpectation_def, extExpectation_def]
  have hpos_eq :
      (∫⁻ ω, (max (ENNReal.log (E ω)) 0).toENNReal ∂P₁) =
        ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂P₁ := by
    refine lintegral_congr_ae (hE_ae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [log_eq_coe_logVal hω.1 hω.2, toENNReal_max_coe_zero_rung6]
  have hneg_eq :
      (∫⁻ ω, (max (-ENNReal.log (E ω)) 0).toENNReal ∂P₁) =
        ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ := by
    refine lintegral_congr_ae (hE_ae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [log_eq_coe_logVal hω.1 hω.2, ← EReal.coe_neg, toENNReal_max_coe_zero_rung6]
  rw [hpos_eq, hneg_eq]

/-- **Equivalence for a positive Chernoff–Stein exponent** (`lem:positive`): let `E : Ω → ℝ≥0∞` be
measurable with `(log E)_+` having finite `P₁`-lintegral so that `c = E_{P₁}[log E] ∈ [-∞, +∞)` is
well defined (explicitly permitting `P₁ {ω | E ω = 0} > 0`, where `log 0 = -∞` and `c = -∞`). Then:
- `(i)` `chernoffSteinExp P₁ E > 0` ↔ `∃ s : ℝ, 0 < s ∧ ∫⁻ ω, E ω ^ (-s) ∂P₁ < 1`;
- `(i) ↔ (ii)` `(0 : EReal) < logExtExpectation P₁ E ∧ ∃ s₀ : ℝ, 0 < s₀ ∧
  ∫⁻ ω, E ω ^ (-s₀) ∂P₁ < ⊤`;
- Moreover, when `(0 : EReal) < logExtExpectation P₁ E`, restricting the tilt to `s ≥ 0` loses
  nothing: `⨆ s : ℝ, (max (tiltedExponent P₁ E s) 0).toENNReal = chernoffSteinExp P₁ E`. -/
theorem chernoffSteinExp_pos_iff {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E)
    (hpos_part : ∫⁻ ω, (max (ENNReal.log (E ω)) 0).toENNReal ∂P₁ < ⊤) :
    (0 < chernoffSteinExp P₁ E ↔ ∃ s : ℝ, 0 < s ∧ ∫⁻ ω, E ω ^ (-s) ∂P₁ < 1) ∧
    (0 < chernoffSteinExp P₁ E ↔
      (0 : EReal) < logExtExpectation P₁ E ∧
        ∃ s₀ : ℝ, 0 < s₀ ∧ ∫⁻ ω, E ω ^ (-s₀) ∂P₁ < ⊤) ∧
    ((0 : EReal) < logExtExpectation P₁ E →
      (⨆ s : ℝ, (max (tiltedExponent P₁ E s) 0).toENNReal) = chernoffSteinExp P₁ E) := by
  have hchar : 0 < chernoffSteinExp P₁ E ↔ ∃ s : ℝ, 0 < s ∧ ∫⁻ ω, E ω ^ (-s) ∂P₁ < 1 := by
    rw [chernoffSteinExp_def, lt_iSup_iff]
    constructor
    · rintro ⟨s, hs⟩
      rw [lt_iSup_iff] at hs
      obtain ⟨hs0, hpos_s⟩ := hs
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp at hpos_s
      refine ⟨s, hs_pos, ?_⟩
      have hgt0 : (0 : EReal) < tiltedExponent P₁ E s := by
        by_contra hle
        rw [max_eq_right (not_lt.mp hle), EReal.toENNReal_zero] at hpos_s
        exact lt_irrefl _ hpos_s
      rw [tiltedExponent_def, EReal.neg_pos] at hgt0
      rw [← ENNReal.log_one] at hgt0
      exact ENNReal.logOrderIso.lt_iff_lt.mp hgt0
    · rintro ⟨s, hs_pos, hlt1⟩
      refine ⟨s, lt_iSup_iff.mpr ⟨hs_pos.le, ?_⟩⟩
      have hlog_neg : ENNReal.log (∫⁻ ω, E ω ^ (-s) ∂P₁) < 0 := by
        rw [← ENNReal.log_one]
        exact ENNReal.logOrderIso.strictMono hlt1
      have hgt0 : (0 : EReal) < tiltedExponent P₁ E s := by
        rw [tiltedExponent_def, EReal.neg_pos]; exact hlog_neg
      rw [max_eq_left hgt0.le]
      by_contra hle0
      have h0 : (tiltedExponent P₁ E s).toENNReal = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
      exact hgt0.not_ge (EReal.toENNReal_eq_zero_iff.mp h0)
  by_cases hzero : P₁ {ω | E ω = 0} = 0
  · have hm_pos : Measurable fun ω ↦ (max (ENNReal.log (E ω)) 0).toENNReal :=
      measurable_ereal_toENNReal.comp ((ENNReal.measurable_log.comp hE).max measurable_const)
    have hE_lt : ∀ᵐ ω ∂P₁, E ω < ⊤ := by
      filter_upwards [ae_lt_top' hm_pos.aemeasurable hpos_part.ne] with ω hω
      by_contra htop
      have hEq : E ω = ⊤ := top_le_iff.mp (not_lt.mp htop)
      simp [hEq] at hω
    have hE_pos : ∀ᵐ ω ∂P₁, 0 < E ω := by
      rw [ae_iff]
      convert hzero using 2
      ext ω
      simp [pos_iff_ne_zero]
    have hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤ := hE_pos.and hE_lt
    rw [logExtExpectation_eq_extExpectation hE_ae]
    have hpos_logVal : ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂P₁ < ⊤ := by
      have heq : (∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂P₁) =
          ∫⁻ ω, (max (ENNReal.log (E ω)) 0).toENNReal ∂P₁ := by
        refine lintegral_congr_ae (hE_ae.mono fun ω hω ↦ ?_)
        dsimp only
        rw [log_eq_coe_logVal hω.1 hω.2, toENNReal_max_coe_zero_rung6]
      rwa [heq]
    have hequiv : (∃ s : ℝ, 0 < s ∧ ∫⁻ ω, E ω ^ (-s) ∂P₁ < 1) ↔
        ((0 : EReal) < extExpectation P₁ (logVal E) ∧
          ∃ s₀ : ℝ, 0 < s₀ ∧ ∫⁻ ω, E ω ^ (-s₀) ∂P₁ < ⊤) := by
      constructor
      · rintro ⟨s, hs_pos, hlt1⟩
        have hfin : ∫⁻ ω, E ω ^ (-s) ∂P₁ < ⊤ := hlt1.trans ENNReal.one_lt_top
        have hn_fin : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤ := by
          have hle : ∀ ω, ENNReal.ofReal (s * (-logVal E ω)) ≤
              ENNReal.ofReal (Real.exp (-s * logVal E ω)) := fun ω ↦ by
            refine ENNReal.ofReal_le_ofReal ?_
            have := Real.add_one_le_exp (-s * logVal E ω)
            linarith
          have hmul_fin : ENNReal.ofReal s * ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤ := by
            have hm_neg : Measurable (fun ω ↦ ENNReal.ofReal (-logVal E ω)) :=
              ENNReal.measurable_ofReal.comp (measurable_logVal hE).neg
            rw [← lintegral_const_mul _ hm_neg]
            have hcongr : (fun ω ↦ ENNReal.ofReal s * ENNReal.ofReal (-logVal E ω)) =
                fun ω ↦ ENNReal.ofReal (s * (-logVal E ω)) := by
              ext ω; rw [ENNReal.ofReal_mul hs_pos.le]
            rw [hcongr]
            refine (lintegral_mono hle).trans_lt ?_
            rwa [← lintegral_rpow_neg_eq_lintegral_exp hE_ae]
          exact lt_top_iff_ne_top.mpr fun ht ↦ hmul_fin.ne
            (by rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs_pos).ne'])
        have hint : Integrable (logVal E) P₁ :=
          integrable_of_lintegral_pos_neg_lt_top (measurable_logVal hE).aemeasurable hpos_logVal
            hn_fin
        have hj := exp_neg_mul_integral_le_lintegral_rpow hE hE_ae hint s
        have hexp_lt1 : Real.exp (-s * ∫ ω, logVal E ω ∂P₁) < 1 := by
          have h1 := hj.trans_lt hlt1
          rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at h1
        have hneg : -s * ∫ ω, logVal E ω ∂P₁ < 0 := Real.exp_lt_one_iff.mp hexp_lt1
        have hc_pos : 0 < ∫ ω, logVal E ω ∂P₁ := by nlinarith
        refine ⟨?_, s, hs_pos, hfin⟩
        rw [extExpectation_eq_coe_integral hint]
        exact EReal.coe_pos.mpr hc_pos
      · rintro ⟨hc_pos_ereal, s₀, hs₀_pos, hs₀_fin⟩
        have hint : Integrable (logVal E) P₁ :=
          integrable_of_extExpectation_gt_bot (measurable_logVal hE).aemeasurable hpos_logVal
            (EReal.bot_lt_zero.trans hc_pos_ereal)
        have hc_pos : 0 < ∫ ω, logVal E ω ∂P₁ := by
          rwa [extExpectation_eq_coe_integral hint, EReal.coe_pos] at hc_pos_ereal
        have hs₀_mgf : negLogMGF P₁ E s₀ ≠ ⊤ := by
          rw [negLogMGF_def, ne_eq, ENNReal.log_eq_top_iff]
          exact hs₀_fin.ne
        have hs₀_int_exp := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s₀).mp hs₀_mgf
        have hquot_lim : Tendsto
            (fun s : ℝ ↦ ∫ ω, (Real.exp (-s * logVal E ω) - 1) / s ∂P₁)
            (𝓝[>] 0) (𝓝 (-∫ ω, logVal E ω ∂P₁)) := by
          have hbound_int : Integrable
              (fun ω ↦ |logVal E ω| + Real.exp (-s₀ * logVal E ω) / s₀ + 1 / s₀) P₁ :=
            (hint.norm.add (hs₀_int_exp.div_const s₀)).add (integrable_const _)
          have hlim := tendsto_integral_filter_of_dominated_convergence
            (bound := fun ω ↦ |logVal E ω| + Real.exp (-s₀ * logVal E ω) / s₀ + 1 / s₀)
            (F := fun s ω ↦ (Real.exp (-s * logVal E ω) - 1) / s)
            (f := fun ω ↦ -logVal E ω) (l := 𝓝[>] 0)
            (Eventually.of_forall fun s ↦
              (((measurable_exp.comp ((measurable_logVal hE).const_mul (-s))).sub
                measurable_const).div_const s).aestronglyMeasurable)
            (by
              filter_upwards [Ioo_mem_nhdsGT hs₀_pos] with s ⟨hs_gt, hs_lt⟩
              refine ae_of_all _ fun ω ↦ ?_
              rw [Real.norm_eq_abs]
              set x := logVal E ω
              rcases le_total 0 x with hx | hx
              · have h1 : 1 - s * x ≤ Real.exp (-s * x) := by
                  have := Real.add_one_le_exp (-s * x); linarith
                have h2 : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
                have habs : |(Real.exp (-s * x) - 1) / s| ≤ x := by
                  rw [abs_div, abs_of_pos hs_gt, div_le_iff₀ hs_gt,
                    abs_of_nonpos (by linarith)]
                  linarith
                have hx_abs : x = |x| := (abs_of_nonneg hx).symm
                have hpos_extra : 0 ≤ Real.exp (-s₀ * x) / s₀ + 1 / s₀ := by positivity
                linarith
              · have hge0 : 0 ≤ (Real.exp (-s * x) - 1) / s :=
                  div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by nlinarith))) hs_gt.le
                have hch := Real.exp_mul_le_add_mul (a := 0) (b := s₀) (x := s)
                  hs₀_pos ⟨hs_gt.le, hs_lt.le⟩ (-x)
                simp only [mul_zero, Real.exp_zero, mul_one, zero_mul, sub_zero,
                  div_self hs₀_pos.ne'] at hch
                have hexp_eq1 : (-x) * s = -s * x := by ring
                have hexp_eq2 : (-x) * s₀ = -s₀ * x := by ring
                rw [hexp_eq1, hexp_eq2] at hch
                have hdiv_le : (Real.exp (-s * x) - 1) / s ≤
                    (Real.exp (-s₀ * x) - 1) / s₀ := by
                  rw [div_le_iff₀ hs_gt]
                  linarith
                rw [abs_of_nonneg hge0]
                have hpos1 : 0 ≤ |x| := abs_nonneg x
                have hsub_le : (Real.exp (-s₀ * x) - 1) / s₀ ≤
                    Real.exp (-s₀ * x) / s₀ + 1 / s₀ := by
                  rw [sub_div]
                  linarith [show (0 : ℝ) ≤ 1 / s₀ by positivity]
                linarith)
            hbound_int
            (ae_of_all _ fun ω ↦ by
              have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * logVal E ω))
                  (-logVal E ω) 0 := by
                have h1 : HasDerivAt (fun s : ℝ ↦ -s * logVal E ω) (-logVal E ω) 0 := by
                  simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (logVal E ω)
                simpa using h1.exp
              have hsl := hd.tendsto_slope_zero_right
              refine hsl.congr fun s ↦ ?_
              simp only [zero_add, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul]
              ring)
          simpa [integral_neg] using hlim
        have hev_both : ∀ᶠ s in 𝓝[>] 0,
            s ∈ Ioo 0 s₀ ∧ ∫ ω, (Real.exp (-s * logVal E ω) - 1) / s ∂P₁ < 0 :=
          Filter.Eventually.and (Ioo_mem_nhdsGT hs₀_pos)
            (hquot_lim.eventually (gt_mem_nhds (neg_lt_zero.mpr hc_pos)))
        have hne : (𝓝[>] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by simp)
        obtain ⟨s, ⟨hs_gt, hs_lt⟩, hq_neg⟩ := hev_both.exists
        have hs_mgf : negLogMGF P₁ E s ≠ ⊤ :=
          negLogMGF_ne_top_of_le hE hE_ae hs_gt.le hs_lt.le hs₀_mgf
        have hs_int_exp := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs_mgf
        have hq_eq : ∫ ω, (Real.exp (-s * logVal E ω) - 1) / s ∂P₁ =
            ((∫ ω, Real.exp (-s * logVal E ω) ∂P₁) - 1) / s := by
          simp_rw [div_eq_mul_inv]
          rw [integral_mul_const, integral_sub hs_int_exp (integrable_const 1),
            integral_const, probReal_univ, smul_eq_mul, mul_one]
        rw [hq_eq, div_neg_iff] at hq_neg
        have hint_lt1 : ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ < 1 := by
          rcases hq_neg with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        refine ⟨s, hs_gt, ?_⟩
        rw [lintegral_rpow_neg_eq_lintegral_exp hE_ae,
          ← ofReal_integral_eq_lintegral_ofReal hs_int_exp
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hint_lt1
    refine ⟨hchar, hchar.trans hequiv, fun hc_pos_ereal ↦ ?_⟩
    have hint : Integrable (logVal E) P₁ :=
      integrable_of_extExpectation_gt_bot (measurable_logVal hE).aemeasurable hpos_logVal
        (EReal.bot_lt_zero.trans hc_pos_ereal)
    have hc_pos : 0 < ∫ ω, logVal E ω ∂P₁ := by
      rwa [extExpectation_eq_coe_integral hint, EReal.coe_pos] at hc_pos_ereal
    refine le_antisymm (iSup_le fun s ↦ ?_)
      (iSup₂_le fun s hs0 ↦ le_iSup (fun u ↦ (max (tiltedExponent P₁ E u) 0).toENNReal) s)
    rcases le_or_gt 0 s with hs0 | hs_neg
    · exact le_iSup₂_of_le s hs0 le_rfl
    · have hj := tiltedExponent_le_mul_mean hE hE_ae hint s
      have hneg : ((s * ∫ ω, logVal E ω ∂P₁ : ℝ) : EReal) < 0 :=
        EReal.coe_neg'.mpr (mul_neg_of_neg_of_pos hs_neg hc_pos)
      have hnp : tiltedExponent P₁ E s ≤ 0 := hj.trans hneg.le
      rw [max_eq_right hnp, EReal.toENNReal_zero]
      exact zero_le (α := ℝ≥0∞)
  · have htop_rpow : ∀ s : ℝ, 0 < s → ∫⁻ ω, E ω ^ (-s) ∂P₁ = ⊤ := fun s hs ↦ by
      refine eq_top_iff.mpr ?_
      calc
        (⊤ : ℝ≥0∞) = ⊤ * P₁ {ω | E ω = 0} := (ENNReal.top_mul hzero).symm
        _ = ∫⁻ _ in {ω | E ω = 0}, (⊤ : ℝ≥0∞) ∂P₁ := (setLIntegral_const _ _).symm
        _ = ∫⁻ ω in {ω | E ω = 0}, E ω ^ (-s) ∂P₁ := by
          refine setLIntegral_congr_fun (hE (measurableSet_singleton 0)) fun ω hω ↦ ?_
          simp only [mem_ofPred_eq] at hω
          rw [hω, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)]
        _ ≤ ∫⁻ ω, E ω ^ (-s) ∂P₁ := setLIntegral_le_lintegral _ _
    have hneg_top : ∫⁻ ω, (max (-ENNReal.log (E ω)) 0).toENNReal ∂P₁ = ⊤ := by
      refine eq_top_iff.mpr ?_
      calc
        (⊤ : ℝ≥0∞) = ⊤ * P₁ {ω | E ω = 0} := (ENNReal.top_mul hzero).symm
        _ = ∫⁻ _ in {ω | E ω = 0}, (⊤ : ℝ≥0∞) ∂P₁ := (setLIntegral_const _ _).symm
        _ = ∫⁻ ω in {ω | E ω = 0}, (max (-ENNReal.log (E ω)) 0).toENNReal ∂P₁ := by
          refine setLIntegral_congr_fun (hE (measurableSet_singleton 0)) fun ω hω ↦ ?_
          simp only [mem_ofPred_eq] at hω
          simp [hω]
        _ ≤ ∫⁻ ω, (max (-ENNReal.log (E ω)) 0).toENNReal ∂P₁ := setLIntegral_le_lintegral _ _
    have hlog_bot : logExtExpectation P₁ E = ⊥ := by
      rw [logExtExpectation_def, hneg_top, EReal.coe_ennreal_top, EReal.sub_top]
    refine ⟨hchar, hchar.trans ⟨fun ⟨s, hs, hlt⟩ ↦ ?_, fun ⟨hc, _⟩ ↦ ?_⟩, fun hc ↦ ?_⟩
    · rw [htop_rpow s hs] at hlt
      exact (not_lt_of_ge le_top hlt).elim
    · rw [hlog_bot] at hc
      exact (not_lt_of_ge bot_le hc).elim
    · rw [hlog_bot] at hc
      exact (not_lt_of_ge bot_le hc).elim

private lemma ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) = f 0 + ∑' k : ℕ, f (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun M ↦ ?_)
  · rcases N with _ | M
    · simp
    · rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun m ↦ f 0 + ∑ i ∈ Finset.range m, f (i + 1)) M
  · rw [add_comm, ← Finset.sum_range_succ']
    exact le_iSup (fun n ↦ ∑ i ∈ Finset.range n, f i) (M + 1)

/-- **Explicit heavy-lower-tail witness for `rem:positive`**: on `ℕ`, let `P₁` assign mass
`(1 / (2 * ζ₃)) * (k + 1)^{-3}` (`ζ₃ = ∑' k : ℕ, 1 / (k + 1 : ℝ)^3`) to `k + 1` where
`E(k + 1) = exp(-(k + 1))`, and mass `1 / 2` to `0` where `E(0) = exp M` with `M` large enough that
`c = E_{P₁}[log E] > 0`. Then `E` is an e-variable under a probability measure `P₀` with `P₁ ≪ P₀`,
`IsIIDIncHyp P₁ E c` holds (`E_{P₁}|log E| < ∞` and `c > 0`), yet `E_{P₁}[E^{-s}] = ∞` for every
`s > 0` and hence `chernoffSteinExp P₁ E = 0`. -/
theorem exists_positive_epower_zero_chernoffSteinExp :
    ∃ (P₀ P₁ : Measure ℕ) (E : ℕ → ℝ≥0∞) (c : ℝ),
      IsProbabilityMeasure P₀ ∧
      IsProbabilityMeasure P₁ ∧
      P₁ ≪ P₀ ∧
      ∫⁻ k, E k ∂P₀ ≤ 1 ∧
      IsIIDIncHyp P₁ E c ∧
      (∀ s : ℝ, 0 < s → ∫⁻ k, E k ^ (-s) ∂P₁ = ⊤) ∧
      chernoffSteinExp P₁ E = 0 := by
  have hsum_inv_sq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact (summable_nat_add_iff 1).mpr hp |>.congr fun k ↦ by push_cast; rfl
  have hsum_inv_cube : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 3) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr hp |>.congr fun k ↦ by push_cast; rfl
  set Z : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 3
  have hZ_pos : 0 < Z := by
    have h0 : (0 : ℝ) < (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 3 := by positivity
    exact h0.trans_le (hsum_inv_cube.le_tsum 0 fun k _ ↦ by positivity)
  set S₂ : ℝ := ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  set M : ℝ := S₂ / Z + 2
  have hM_pos : 0 < M := by positivity
  let w₁ : ℕ → ℝ≥0∞ := fun n ↦
    match n with
    | 0 => ENNReal.ofReal (1 / 2)
    | k + 1 => ENNReal.ofReal ((1 / (2 * Z)) * (1 / ((k : ℝ) + 1) ^ 3))
  let P₁ : Measure ℕ := Measure.count.withDensity w₁
  have hw₁_sum : ∑' n : ℕ, w₁ n = 1 := by
    rw [ennreal_tsum_zero_add]
    have hsum_tail_real : Summable (fun k : ℕ ↦ (1 / (2 * Z)) * (1 / ((k : ℝ) + 1) ^ 3)) :=
      hsum_inv_cube.mul_left _
    have htsum_tail : (∑' k : ℕ, w₁ (k + 1)) = ENNReal.ofReal (1 / 2) := by
      dsimp only [w₁]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_tail_real,
        tsum_mul_left]
      congr 1
      change (1 / (2 * Z)) * Z = 1 / 2
      field_simp [hZ_pos.ne']
    rw [htsum_tail]
    dsimp [w₁]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hP₁_prob : IsProbabilityMeasure P₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, hw₁_sum]
  let E : ℕ → ℝ≥0∞ := fun n ↦
    match n with
    | 0 => ENNReal.ofReal (Real.exp M)
    | k + 1 => ENNReal.ofReal (Real.exp (-((k : ℝ) + 1)))
  set p₀ : ℝ := 1 / (2 * Real.exp M)
  have hp₀_pos : 0 < p₀ := by positivity
  have hp₀_lt1 : p₀ < 1 := by
    have : (1 : ℝ) ≤ Real.exp M := Real.one_le_exp hM_pos.le
    dsimp [p₀]
    rw [div_lt_one (by positivity)]
    linarith
  let w₀ : ℕ → ℝ≥0∞ := fun n ↦
    match n with
    | 0 => ENNReal.ofReal p₀
    | k + 1 => ENNReal.ofReal (((1 - p₀) / Z) * (1 / ((k : ℝ) + 1) ^ 3))
  let P₀ : Measure ℕ := Measure.count.withDensity w₀
  have hw₀_sum : ∑' n : ℕ, w₀ n = 1 := by
    rw [ennreal_tsum_zero_add]
    have hsum_tail_real : Summable (fun k : ℕ ↦ ((1 - p₀) / Z) * (1 / ((k : ℝ) + 1) ^ 3)) :=
      hsum_inv_cube.mul_left _
    have htsum_tail : (∑' k : ℕ, w₀ (k + 1)) = ENNReal.ofReal (1 - p₀) := by
      dsimp only [w₀]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_tail_real,
        tsum_mul_left]
      congr 1
      change ((1 - p₀) / Z) * Z = 1 - p₀
      field_simp [hZ_pos.ne']
    rw [htsum_tail]
    dsimp [w₀]
    rw [← ENNReal.ofReal_add hp₀_pos.le (sub_nonneg.mpr hp₀_lt1.le)]
    ring_nf
    exact ENNReal.ofReal_one
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, hw₀_sum]
  have hac : P₁ ≪ P₀ := by
    intro A hA0
    have hAm : MeasurableSet A := trivial
    rw [withDensity_apply _ hAm] at hA0 ⊢
    rw [← lintegral_indicator hAm, lintegral_count, tsum_eq_zero_iff] at hA0 ⊢
    intro a
    by_cases ha : a ∈ A
    · exfalso
      have h0 : w₀ a = 0 := by simpa [ha] using hA0 a
      have hw₀_pos : 0 < w₀ a := by
        rcases a with _ | k
        · exact ENNReal.ofReal_pos.mpr hp₀_pos
        · exact ENNReal.ofReal_pos.mpr (mul_pos (div_pos (sub_pos.mpr hp₀_lt1) hZ_pos)
            (by positivity))
      exact hw₀_pos.ne' h0
    · simp [ha]
  have hE_evar : ∫⁻ n, E n ∂P₀ ≤ 1 := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable w₀)
      (measurable_of_countable E), lintegral_count, ennreal_tsum_zero_add]
    have h0_val : (w₀ * E) 0 = ENNReal.ofReal (1 / 2) := by
      dsimp [w₀, E, p₀]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [(Real.exp_pos M).ne']
    have htail_half : ∀ k : ℕ, (w₀ * E) (k + 1) ≤ w₀ (k + 1) * ENNReal.ofReal (1 / 2) :=
      fun k ↦ by
        have hexp_le : Real.exp (-((k : ℝ) + 1)) ≤ 1 / 2 := by
          have h1 : Real.exp (-((k : ℝ) + 1)) ≤ Real.exp (-1) :=
            Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          have h3 : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (by norm_num) h2
          exact h1.trans h3
        change w₀ (k + 1) * E (k + 1) ≤ w₀ (k + 1) * ENNReal.ofReal (1 / 2)
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hexp_le) _
    have htail_sum_le : (∑' k : ℕ, (w₀ * E) (k + 1)) ≤
        ∑' k : ℕ, w₀ (k + 1) * ENNReal.ofReal (1 / 2) :=
      tsum_le_tsum htail_half
    have hsum_w₀_tail : (∑' k : ℕ, w₀ (k + 1)) ≤ 1 := by
      calc
        ∑' k : ℕ, w₀ (k + 1) ≤ w₀ 0 + ∑' k : ℕ, w₀ (k + 1) := le_add_self
        _ = ∑' n : ℕ, w₀ n := (ennreal_tsum_zero_add w₀).symm
        _ = 1 := hw₀_sum
    calc
      (w₀ * E) 0 + ∑' k : ℕ, (w₀ * E) (k + 1)
          ≤ ENNReal.ofReal (1 / 2) + ∑' k : ℕ, w₀ (k + 1) * ENNReal.ofReal (1 / 2) :=
            add_le_add h0_val.le htail_sum_le
      _ = ENNReal.ofReal (1 / 2) + (∑' k : ℕ, w₀ (k + 1)) * ENNReal.ofReal (1 / 2) := by
            rw [ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal (1 / 2) + 1 * ENNReal.ofReal (1 / 2) :=
            add_le_add_right (mul_le_mul_left hsum_w₀_tail _) _
      _ = 1 := by
            rw [one_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
  have hlogVal : ∀ n : ℕ, logVal E n =
      match n with
      | 0 => M
      | k + 1 => -((k : ℝ) + 1) := fun n ↦ by
    rcases n with _ | k
    · rw [logVal_def]; dsimp [E]
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.toReal_coe]
    · rw [logVal_def]; dsimp [E]
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.toReal_coe]
  have hE_ae : ∀ᵐ n ∂P₁, 0 < E n ∧ E n < ⊤ := ae_of_all _ fun n ↦ by
    rcases n with _ | k <;>
      exact ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
  have hint_log : Integrable (logVal E) P₁ := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
      (measurable_of_countable _), lintegral_count, ennreal_tsum_zero_add]
    have hsum_norm : Summable (fun k : ℕ ↦ (1 / (2 * Z)) * (1 / ((k : ℝ) + 1) ^ 2)) :=
      hsum_inv_sq.mul_left _
    have htail_eq : ∀ k : ℕ, (w₁ * fun n ↦ ‖logVal E n‖ₑ) (k + 1) =
        ENNReal.ofReal ((1 / (2 * Z)) * (1 / ((k : ℝ) + 1) ^ 2)) := fun k ↦ by
      simp only [Pi.mul_apply, w₁, hlogVal, Real.eNorm_eq_ofReal_abs, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
    simp_rw [htail_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_norm]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩
  set c : ℝ := ∫ n, logVal E n ∂P₁
  have hc_pos : 0 < c := by
    have hpos_eq : ∫⁻ n, ENNReal.ofReal (logVal E n) ∂P₁ = ENNReal.ofReal (M / 2) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
        (measurable_of_countable _), lintegral_count, ennreal_tsum_zero_add]
      have h0 : (w₁ * fun n ↦ ENNReal.ofReal (logVal E n)) 0 = ENNReal.ofReal (M / 2) := by
        simp only [Pi.mul_apply, w₁, hlogVal]
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      have htail0 : ∀ k : ℕ, (w₁ * fun n ↦ ENNReal.ofReal (logVal E n)) (k + 1) = 0 := fun k ↦ by
        simp only [Pi.mul_apply, hlogVal,
          ENNReal.ofReal_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k] : -((k : ℝ) + 1) ≤ 0),
          mul_zero]
      simp [h0, htail0]
    have hneg_eq : ∫⁻ n, ENNReal.ofReal (-logVal E n) ∂P₁ =
        ENNReal.ofReal ((1 / (2 * Z)) * S₂) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
        (measurable_of_countable _), lintegral_count, ennreal_tsum_zero_add]
      have h0 : (w₁ * fun n ↦ ENNReal.ofReal (-logVal E n)) 0 = 0 := by
        simp only [Pi.mul_apply, hlogVal, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hM_pos.le),
          mul_zero]
      have hsum_neg : Summable (fun k : ℕ ↦ (1 / (2 * Z)) * (1 / ((k : ℝ) + 1) ^ 2)) :=
        hsum_inv_sq.mul_left _
      have htail_k : ∀ k : ℕ, (w₁ * fun n ↦ ENNReal.ofReal (-logVal E n)) (k + 1) =
          ENNReal.ofReal ((1 / (2 * Z)) * (1 / ((k : ℝ) + 1) ^ 2)) := fun k ↦ by
        simp only [Pi.mul_apply, w₁, hlogVal, neg_neg]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
      simp_rw [h0, zero_add, htail_k]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_neg, tsum_mul_left]
    have hc_val : c = M / 2 - (1 / (2 * Z)) * S₂ := by
      dsimp [c]
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint_log, hpos_eq, hneg_eq,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    rw [hc_val]
    dsimp [M]
    have hcalc : (S₂ / Z + 2) / 2 - 1 / (2 * Z) * S₂ = 1 := by
      field_simp [hZ_pos.ne']; ring
    linarith
  have hiid : IsIIDIncHyp P₁ E c :=
    isIIDIncHyp_iff.mpr ⟨measurable_of_countable _, hE_ae, hint_log, rfl, hc_pos⟩
  have hdiv_all : ∀ s : ℝ, 0 < s → ∫⁻ n, E n ^ (-s) ∂P₁ = ⊤ := fun s hs_pos ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
      (measurable_of_countable _), lintegral_count, ennreal_tsum_zero_add]
    have hconst_pos : 0 < (1 / (2 * Z)) * (s ^ 3 / 6) := by positivity
    have hterm_ge : ∀ k : ℕ,
        ENNReal.ofReal ((1 / (2 * Z)) * (s ^ 3 / 6)) ≤
          (w₁ * fun n ↦ E n ^ (-s)) (k + 1) := fun k ↦ by
      change ENNReal.ofReal ((1 / (2 * Z)) * (s ^ 3 / 6)) ≤ w₁ (k + 1) * E (k + 1) ^ (-s)
      have hexp_rpow : E (k + 1) ^ (-s) = ENNReal.ofReal (Real.exp (s * ((k : ℝ) + 1))) := by
        dsimp [E]
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        congr 2; ring
      rw [hexp_rpow]
      dsimp [w₁]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hu_nn : 0 ≤ s * ((k : ℝ) + 1) := by positivity
      have hcub : (s * ((k : ℝ) + 1)) ^ 3 / 6 ≤ Real.exp (s * ((k : ℝ) + 1)) := by
        have hsum4 := Real.sum_le_exp_of_nonneg hu_nn 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum4
        linarith [pow_nonneg hu_nn 1, pow_nonneg hu_nn 2]
      have hmul := mul_le_mul_of_nonneg_left hcub
        (by positivity : 0 ≤ (1 / (2 * Z)) * (1 / ((k : ℝ) + 1) ^ 3))
      have hcancel : (1 / (2 * Z)) * (1 / ((k : ℝ) + 1) ^ 3) * ((s * ((k : ℝ) + 1)) ^ 3 / 6) =
          (1 / (2 * Z)) * (s ^ 3 / 6) := by
        field_simp [hZ_pos.ne', show ((k : ℝ) + 1) ≠ 0 by positivity]
      linarith
    have htail_top : (∑' k : ℕ, (w₁ * fun n ↦ E n ^ (-s)) (k + 1)) = ⊤ := by
      refine eq_top_iff.mpr (le_trans ?_ (tsum_le_tsum hterm_ge))
      rw [ENNReal.tsum_const, ENat.card_eq_top_of_infinite]
      exact (ENNReal.top_mul (ENNReal.ofReal_pos.mpr hconst_pos).ne').ge
    rw [htail_top, add_top]
  have hcs_zero : chernoffSteinExp P₁ E = 0 := by
    rw [chernoffSteinExp_def]
    refine le_antisymm (iSup₂_le fun s hs0 ↦ ?_) (zero_le (α := ℝ≥0∞))
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp
    · rw [tiltedExponent_def, hdiv_all s hs_pos, ENNReal.log_top, EReal.neg_top,
        max_eq_right bot_le, EReal.toENNReal_zero]
  exact ⟨P₀, P₁, E, c, hP₀_prob, hP₁_prob, hac, hE_evar, hiid, hdiv_all, hcs_zero⟩

end PositiveExponent

end Papers.arxiv_2609_27766
