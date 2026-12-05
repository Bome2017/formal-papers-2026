module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.AdvancedComposition
public import CslibFrontier.Privacy.DifferentialPrivacy.ExponentialMechanism
public import CslibFrontier.Probability.Concentration
public import Papers.arxiv_2606_11283.Defs
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import TauCeti.Probability.Distributions.Laplace.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Subsampling and Differential Privacy Background (arXiv:2606.11283)

Formalization of Lemma 1 (`lem:subsampling`, Section 2, `main.tex:330-337`) and Appendix A.1
(Differential Privacy, `main.tex:911-968`) from Ghazi et al. (`arXiv:2606.11283`).

## Main definitions

* `laplaceMech`, `laplacePiMech`: 1D and `k`-dimensional Laplace mechanisms using
  `TauCeti.Probability.laplaceMeasure`.
* `laplaceThresholdPMF`: exact Bernoulli pushforward `1[a + ξ < τ]` of `ξ ~ Lap(b)` used in
  Algorithm 1 (`alg:IPMWU`).

## Main results

* `subsampling_accuracy` (`lem:subsampling`): Hoeffding + union bound for i.i.d. subsampling from a
  fractional histogram.
* `measureDP_laplaceMech`, `laplaceMech_tail`, `laplaceMech_expect`, `measureDP_laplacePiMech`,
  `laplacePiMech_tail_le`, `laplacePiMech_expect_sup_le`: 1D and high-dimensional Laplace mechanism
  privacy, tail, and expectation bounds (`prop:Laplace_mech`).
* `not_laplacePi_lt_bound`: counterexample to the `< τ` inequality direction typo in
  `prop:Laplace_mech` (`main.tex:925`).
* `differentiallyPrivate_laplaceThresholdPMF`, `laplaceThresholdPMF_true_le`,
  `laplaceThresholdPMF_false_le`: pure-DP and tail bounds for the exact Laplace threshold test.
* `not_dp_expMech_without_factor_two`: counterexample showing the exponential mechanism with scale
  `Δ / ε` (`main.tex:931,951`) fails `ε`-DP.
* `expMech_dp`, `expMech_utility_tail`, `gumbelMax_prob_eq_softmax`: repaired exponential mechanism
  (`2Δ / ε`, reusing `Cslib.Privacy.exponentialMechanism`) and exact Gumbel-max equivalence.
* `dp_postprocessing_map`, `dp_postprocessing_bind`, `dp_adaptiveComposition_basic`,
  `dp_adaptiveComposition_advanced`: post-processing and basic/advanced adaptive composition
  (`main.tex:964-968`), reusing `CslibFrontier.Privacy.DifferentialPrivacy`.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory Set

public section

namespace Papers.arxiv_2606_11283

/-! ### Lemma 1: Subsampling Accuracy (`lem:subsampling`, `main.tex:330-337`) -/

/-- Single-query Hoeffding tail for `m` i.i.d. samples from a fractional histogram `h`. -/
theorem subsampling_single_query_tail {d m : ℕ} (h : PMF (Domain d)) (f : BoolQuery d)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ h).toOuterMeasure
      {X : Dataset m d | γ ≤ |queryAvg f X - pmfQueryEval f h|}).toReal ≤
        2 * Real.exp (-2 * m * γ ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    have h1 := Cslib.Probability.PMF.toOuterMeasure_le_one
      (Cslib.Probability.PMF.pi fun _ : Fin 0 ↦ h)
      {X : Dataset 0 d | γ ≤ |queryAvg f X - pmfQueryEval f h|}
    have h2 : ((Cslib.Probability.PMF.pi fun _ : Fin 0 ↦ h).toOuterMeasure
        {X : Dataset 0 d | γ ≤ |queryAvg f X - pmfQueryEval f h|}).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
    linarith
  have hconc := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (fun _ : Fin m ↦ h) (fun _ x ↦ boolToReal (f x))
    (fun _ x _ ↦ boolToReal_mem_Icc (f x)) hγ
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hconc
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hevent : {X : Dataset m d | γ ≤ |queryAvg f X - pmfQueryEval f h|} =
      {X : Dataset m d | (m : ℝ) * γ ≤
        |(∑ i : Fin m, boolToReal (f (X i))) - (m : ℝ) * pmfQueryEval f h|} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    have hdiff : (∑ i : Fin m, boolToReal (f (X i))) - (m : ℝ) * pmfQueryEval f h =
        (m : ℝ) * (queryAvg f X - pmfQueryEval f h) := by
      rw [queryAvg_eq_sum_div]
      field_simp
    rw [hdiff, abs_mul, abs_of_pos hmR]
    exact (mul_le_mul_iff_right₀ hmR).symm
  rw [hevent, pmfQueryEval_eq_sum]
  exact hconc

/-- Failure-event form of **Lemma 1 (`lem:subsampling`, `main.tex:330-337`)**: the probability that
some query in `F` deviates by strictly more than `√((1 / m) ln (2 |F| / β))` is at most `β`. -/
theorem subsampling_bad_event_le {ι : Type*} [Fintype ι] {d m : ℕ} (hm : 0 < m)
    (h : PMF (Domain d)) (F : ι → BoolQuery d) {β : ℝ} (hβ : 0 < β) :
    (Cslib.Probability.PMF.pi fun _ : Fin m ↦ h).toOuterMeasure
      {X : Dataset m d | ∃ q : ι,
        Real.sqrt ((1 / (m : ℝ)) * Real.log (2 * (Fintype.card ι : ℝ) / β)) <
          |queryAvg (F q) X - pmfQueryEval (F q) h|} ≤ ENNReal.ofReal β := by
  set p := Cslib.Probability.PMF.pi fun _ : Fin m ↦ h
  set γ : ℝ := Real.sqrt ((1 / (m : ℝ)) * Real.log (2 * (Fintype.card ι : ℝ) / β))
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard0 | hcardPos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    have hempty : {X : Dataset m d | ∃ q : ι, γ < |queryAvg (F q) X - pmfQueryEval (F q) h|} =
        ∅ := by
      ext X; simp
    rw [hempty]
    simp
  by_cases hβ1 : 1 ≤ β
  · exact (Cslib.Probability.PMF.toOuterMeasure_le_one p _).trans
      (ENNReal.one_le_ofReal.mpr hβ1)
  push Not at hβ1
  have hcardR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcardPos
  have hratio : 1 ≤ 2 * (Fintype.card ι : ℝ) / β := by
    rw [le_div_iff₀ hβ]
    linarith
  have hlog : 0 ≤ Real.log (2 * (Fintype.card ι : ℝ) / β) := Real.log_nonneg hratio
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  have hγsq : γ ^ 2 = (1 / (m : ℝ)) * Real.log (2 * (Fintype.card ι : ℝ) / β) :=
    Real.sq_sqrt (mul_nonneg (by positivity) hlog)
  rw [ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hβ.le]
  have hsub : {X : Dataset m d | ∃ q : ι, γ < |queryAvg (F q) X - pmfQueryEval (F q) h|} ⊆
      ⋃ q ∈ (Finset.univ : Finset ι),
        {X : Dataset m d | γ ≤ |queryAvg (F q) X - pmfQueryEval (F q) h|} := by
    intro X hX
    rcases hX with ⟨q, hq⟩
    exact Set.mem_biUnion (Finset.mem_univ q) hq.le
  calc (p.toOuterMeasure _).toReal
      ≤ (p.toOuterMeasure (⋃ q ∈ (Finset.univ : Finset ι),
          {X : Dataset m d | γ ≤ |queryAvg (F q) X - pmfQueryEval (F q) h|})).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (OuterMeasure.mono _ hsub)
    _ ≤ ∑ q ∈ (Finset.univ : Finset ι),
          (p.toOuterMeasure
            {X : Dataset m d | γ ≤ |queryAvg (F q) X - pmfQueryEval (F q) h|}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le p Finset.univ _
    _ ≤ ∑ _q ∈ (Finset.univ : Finset ι), 2 * Real.exp (-2 * m * γ ^ 2) :=
        Finset.sum_le_sum fun q _ ↦ subsampling_single_query_tail h (F q) hγ0
    _ = (Fintype.card ι : ℝ) * (2 * Real.exp (-2 * m * γ ^ 2)) := by
        simp [Finset.sum_const]
    _ ≤ (Fintype.card ι : ℝ) * (2 * Real.exp (-Real.log (2 * (Fintype.card ι : ℝ) / β))) := by
        gcongr
        have hmul : -2 * (m : ℝ) * γ ^ 2 = -2 * Real.log (2 * (Fintype.card ι : ℝ) / β) := by
          rw [hγsq]; field_simp
        rw [hmul]
        linarith
    _ = β := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

/-- **Lemma 1 (`lem:subsampling`, `main.tex:330-337`)**: for any fractional histogram `h ∈ Δ_D`
and `m` i.i.d. samples `X ~ h^m`, with probability at least `1 - β`, every query `f ∈ F` satisfies
`|f(X) - ⟨f, h⟩| ≤ √((1 / m) ln (2 |F| / β))`. -/
theorem subsampling_accuracy {ι : Type*} [Fintype ι] {d m : ℕ} (hm : 0 < m)
    (h : PMF (Domain d)) (F : ι → BoolQuery d) {β : ℝ} (hβ : 0 < β) :
    ENNReal.ofReal (1 - β) ≤
      (Cslib.Probability.PMF.pi fun _ : Fin m ↦ h).toOuterMeasure
        {X : Dataset m d | ∀ q : ι,
          |queryAvg (F q) X - pmfQueryEval (F q) h| ≤
            Real.sqrt ((1 / (m : ℝ)) * Real.log (2 * (Fintype.card ι : ℝ) / β))} := by
  set p := Cslib.Probability.PMF.pi fun _ : Fin m ↦ h
  set E := {X : Dataset m d | ∀ q : ι,
    |queryAvg (F q) X - pmfQueryEval (F q) h| ≤
      Real.sqrt ((1 / (m : ℝ)) * Real.log (2 * (Fintype.card ι : ℝ) / β))}
  have hcompl : Eᶜ = {X : Dataset m d | ∃ q : ι,
      Real.sqrt ((1 / (m : ℝ)) * Real.log (2 * (Fintype.card ι : ℝ) / β)) <
        |queryAvg (F q) X - pmfQueryEval (F q) h|} := by
    ext X
    simp [E]
  have hbad := subsampling_bad_event_le hm h F hβ
  rw [← hcompl] at hbad
  have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p E
  have hbadReal : (p.toOuterMeasure Eᶜ).toReal ≤ β :=
    (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      hβ.le).mp hbad
  by_cases h1 : 1 - β ≤ 0
  · rw [ENNReal.ofReal_of_nonpos h1]
    exact bot_le
  push Not at h1
  rw [ENNReal.ofReal_le_iff_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  linarith

/-! ### Laplace Mechanism (`prop:Laplace_mech`, `main.tex:916-928`) -/

/-- One-dimensional Laplace mechanism returning `f(X) + Lap(Δ / ε)` (`main.tex:918`). -/
noncomputable def laplaceMech {D : Type*} (f : D → ℝ) (Δ ε : ℝ) (X : D) : Measure ℝ :=
  TauCeti.Probability.laplaceMeasure (f X) (Δ / ε)

/-- High-dimensional `k`-coordinate Laplace mechanism returning `F(X) + Lap(Δ / ε)^k`
(`main.tex:923`). -/
noncomputable def laplacePiMech {D : Type*} {k : ℕ} (F : D → Fin k → ℝ) (Δ ε : ℝ) (X : D) :
    Measure (Fin k → ℝ) :=
  Measure.pi fun j : Fin k ↦ TauCeti.Probability.laplaceMeasure (F X j) (Δ / ε)

private theorem laplacePDF_ratio_le {μ₁ μ₂ b : ℝ} (hb : 0 < b) (y : ℝ) :
    TauCeti.Probability.laplacePDF μ₁ b y ≤
      ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / b)) * TauCeti.Probability.laplacePDF μ₂ b y := by
  rw [TauCeti.Probability.laplacePDF_of_pos hb, TauCeti.Probability.laplacePDF_of_pos hb,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have htri : |y - μ₂| - |μ₁ - μ₂| ≤ |y - μ₁| := by
    have h := abs_sub_le y μ₁ μ₂
    linarith [abs_sub_comm μ₁ μ₂]
  have hexp : -|y - μ₁| / b ≤ |μ₁ - μ₂| / b + -|y - μ₂| / b := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  calc (2 * b)⁻¹ * Real.exp (-|y - μ₁| / b)
      ≤ (2 * b)⁻¹ * Real.exp (|μ₁ - μ₂| / b + -|y - μ₂| / b) := by
        gcongr
    _ = Real.exp (|μ₁ - μ₂| / b) * ((2 * b)⁻¹ * Real.exp (-|y - μ₂| / b)) := by
        rw [Real.exp_add]; ring

/-- **Proposition (`prop:Laplace_mech`, 1D privacy, `main.tex:918`)**: the 1D Laplace mechanism
with sensitivity `Δ > 0` and privacy parameter `ε > 0` satisfies `(ε, 0)`-DP. -/
theorem measureDP_laplaceMech {D : Type*} {Adj : D → D → Prop} {f : D → ℝ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hf : Cslib.Privacy.Sensitivity Adj f Δ) :
    MeasureDP Adj (laplaceMech f Δ ε) ε 0 := by
  intro X X' hXX' E hE
  have hb : 0 < Δ / ε := div_pos hΔ hε
  simp only [laplaceMech, add_zero, TauCeti.Probability.laplaceMeasure_eq_withDensity,
    withDensity_apply _ hE]
  calc ∫⁻ y in E, TauCeti.Probability.laplacePDF (f X) (Δ / ε) y
      ≤ ∫⁻ y in E, ENNReal.ofReal (Real.exp ε) *
          TauCeti.Probability.laplacePDF (f X') (Δ / ε) y := by
        refine setLIntegral_mono' hE fun y _ ↦ (laplacePDF_ratio_le (μ₂ := f X') hb y).trans ?_
        gcongr
        have hdiv : |f X - f X'| / (Δ / ε) ≤ ε := by
          rw [div_le_iff₀ hb]
          have hsens : |f X - f X'| ≤ Δ := hf hXX'
          calc |f X - f X'| ≤ Δ := hsens
            _ = ε * (Δ / ε) := by field_simp
        exact hdiv
    _ = ENNReal.ofReal (Real.exp ε) *
          ∫⁻ y in E, TauCeti.Probability.laplacePDF (f X') (Δ / ε) y :=
        lintegral_const_mul _ (TauCeti.Probability.measurable_laplacePDF _ _)

/-- **Proposition (`prop:Laplace_mech`, 1D tail, `main.tex:920`)**:
`Pr[|f̂(X) - f(X)| > τ] = exp(-ε τ / Δ)` for all `τ > 0`. -/
theorem laplaceMech_tail {D : Type*} (f : D → ℝ) {Δ ε τ : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hτ : 0 < τ) (X : D) :
    (laplaceMech f Δ ε X).real {y : ℝ | τ < |y - f X|} = Real.exp (-ε * τ / Δ) := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (f X) (Δ / ε)) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (f X)
  have hsplit : {y : ℝ | τ < |y - f X|} = Iio (f X - τ) ∪ Ioi (f X + τ) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor <;> intro h <;> rcases h with h1 | h2
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  have hdisj : Disjoint (Iio (f X - τ)) (Ioi (f X + τ)) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [Set.mem_Iio, Set.mem_Ioi] at hy1 hy2
    linarith
  have hsing : TauCeti.Probability.laplaceMeasure (f X) (Δ / ε) {f X - τ} = 0 := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton _)
  have hIio : (TauCeti.Probability.laplaceMeasure (f X) (Δ / ε)).real (Iio (f X - τ)) =
      (TauCeti.Probability.laplaceMeasure (f X) (Δ / ε)).real (Iic (f X - τ)) := by
    have hae : Iio (f X - τ) =ᵐ[TauCeti.Probability.laplaceMeasure (f X) (Δ / ε)]
        Iic (f X - τ) := Iio_ae_eq_Iic' hsing
    simp only [measureReal_def, measure_congr hae]
  unfold laplaceMech
  rw [hsplit, measureReal_union hdisj measurableSet_Ioi, hIio,
    TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith),
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (by linarith)]
  have h1 : (f X - τ - f X) / (Δ / ε) = -ε * τ / Δ := by field_simp; ring
  have h2 : -(f X + τ - f X) / (Δ / ε) = -ε * τ / Δ := by field_simp; ring
  rw [h1, h2]
  ring

/-- **Proposition (`prop:Laplace_mech`, 1D expectation, `main.tex:921`)**:
`E[|f̂(X) - f(X)|] = Δ / ε`. -/
theorem laplaceMech_expect {D : Type*} (f : D → ℝ) {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (X : D) :
    ∫ y, |y - f X| ∂laplaceMech f Δ ε X = Δ / ε := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  simpa [laplaceMech] using
    TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb (f X) 1

/-- **Proposition (`prop:Laplace_mech`, high-dimensional privacy, `main.tex:923`)**: adding
independent `Lap(Δ / ε)` noise to each coordinate of `F : D → Fin k → ℝ` with `ℓ₁`-sensitivity
`Δ` satisfies `(ε, 0)`-DP. -/
theorem measureDP_laplacePiMech {D : Type*} {k : ℕ} {Adj : D → D → Prop}
    {F : D → Fin k → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hF : ∀ ⦃X X'⦄, Adj X X' → ∑ j : Fin k, |F X j - F X' j| ≤ Δ) :
    MeasureDP Adj (laplacePiMech F Δ ε) ε 0 := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  intro X X' hXX' E hE
  simp only [laplacePiMech, add_zero]
  have hpi : ∀ (μ : Fin k → ℝ),
      (Measure.pi fun j : Fin k ↦ TauCeti.Probability.laplaceMeasure (μ j) (Δ / ε)) =
        (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).withDensity
          (fun y ↦ ∏ j : Fin k, TauCeti.Probability.laplacePDF (μ j) (Δ / ε) (y j)) := by
    intro μ
    have : ∀ j : Fin k,
        IsProbabilityMeasure (volume.withDensity (TauCeti.Probability.laplacePDF (μ j) (Δ / ε))) :=
      fun j ↦ by
        rw [← TauCeti.Probability.laplaceMeasure_eq_withDensity]
        exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ j)
    simp_rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    exact TauCeti.pi_withDensity (fun _ : Fin k ↦ (volume : Measure ℝ))
      (fun j ↦ TauCeti.Probability.measurable_laplacePDF (μ j) (Δ / ε))
  rw [hpi (F X), hpi (F X'), withDensity_apply _ hE, withDensity_apply _ hE]
  calc ∫⁻ y in E, ∏ j : Fin k, TauCeti.Probability.laplacePDF (F X j) (Δ / ε) (y j)
        ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
      ≤ ∫⁻ y in E, ENNReal.ofReal (Real.exp ε) *
          ∏ j : Fin k, TauCeti.Probability.laplacePDF (F X' j) (Δ / ε) (y j)
        ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) := by
        refine setLIntegral_mono' hE fun y _ ↦ ?_
        have hstep : ∏ j : Fin k, TauCeti.Probability.laplacePDF (F X j) (Δ / ε) (y j) ≤
            (∏ j : Fin k, ENNReal.ofReal (Real.exp (|F X j - F X' j| / (Δ / ε)))) *
              ∏ j : Fin k, TauCeti.Probability.laplacePDF (F X' j) (Δ / ε) (y j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod fun j _ ↦ laplacePDF_ratio_le (μ₂ := F X' j) hb (y j)
        refine hstep.trans ?_
        gcongr
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        rw [← Finset.sum_div, div_le_iff₀ hb]
        calc ∑ j : Fin k, |F X j - F X' j| ≤ Δ := hF hXX'
          _ = ε * (Δ / ε) := by field_simp
    _ = ENNReal.ofReal (Real.exp ε) *
          ∫⁻ y in E, ∏ j : Fin k, TauCeti.Probability.laplacePDF (F X' j) (Δ / ε) (y j)
            ∂(Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) := by
        refine lintegral_const_mul _ ?_
        exact Finset.measurable_prod _ fun j _ ↦
          (TauCeti.Probability.measurable_laplacePDF _ _).comp (measurable_pi_apply j)

/-- Counterexample to the literal `< τ` direction typo in `prop:Laplace_mech` (`main.tex:925`):
for `k = 1`, `Δ = 1`, `ε = 1`, `τ = 2`, `Pr[|Z| < 2] = 1 - exp(-2) > exp(-2)`. -/
theorem not_laplacePi_lt_bound :
    1 * Real.exp (-(1 : ℝ) * 2 / 1) <
      (TauCeti.Probability.laplaceMeasure 0 1).real {y : ℝ | |y| < 2} := by
  have hb : (0 : ℝ) < 1 := one_pos
  have hprob := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have htail := laplaceMech_tail (fun _ : Unit ↦ (0 : ℝ)) one_pos one_pos
    (by norm_num : (0 : ℝ) < 2) ()
  simp only [laplaceMech, div_one, sub_zero, neg_mul, one_mul] at htail
  have hsing1 : TauCeti.Probability.laplaceMeasure 0 1 {2} = 0 := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton _)
  have hsing2 : TauCeti.Probability.laplaceMeasure 0 1 {-2} = 0 := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton _)
  have hcomp : {y : ℝ | |y| < 2}ᶜ = {y : ℝ | 2 < |y|} ∪ ({2} ∪ {-2}) := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl <;> simp
    · rintro (hlt | rfl | rfl) <;> norm_num at *
      exact hlt.le
  have hmeas_lt : MeasurableSet {y : ℝ | |y| < (2 : ℝ)} :=
    measurableSet_lt (continuous_abs.measurable) measurable_const
  have hzero : TauCeti.Probability.laplaceMeasure 0 1 ({2} ∪ {-2}) = 0 := by
    have hle := measure_union_le (μ := TauCeti.Probability.laplaceMeasure 0 1) {2} {-2}
    rw [hsing1, hsing2, add_zero] at hle
    exact le_antisymm hle bot_le
  have hcompl_eq : (TauCeti.Probability.laplaceMeasure 0 1).real {y : ℝ | |y| < 2}ᶜ =
      (TauCeti.Probability.laplaceMeasure 0 1).real {y : ℝ | 2 < |y|} := by
    rw [hcomp, measureReal_def, measureReal_def]
    congr 1
    exact le_antisymm
      ((measure_union_le _ _).trans (by rw [hzero, add_zero]))
      (measure_mono Set.subset_union_left)
  have hprob_lt : (TauCeti.Probability.laplaceMeasure 0 1).real {y : ℝ | |y| < 2} =
      1 - Real.exp (-2) := by
    have h1 := measureReal_compl (μ := TauCeti.Probability.laplaceMeasure 0 1) hmeas_lt
    have huniv : (TauCeti.Probability.laplaceMeasure 0 1).real Set.univ = 1 := by
      simp [measureReal_def]
    linarith [h1, huniv, hcompl_eq, htail]
  rw [hprob_lt]
  have hexp2 : Real.exp (-2) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 2 := by
      have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg]
    calc (Real.exp 2)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ two_pos h2
      _ = 1 / 2 := by norm_num
  linarith

/-- **Repaired Proposition (`prop:Laplace_mech`, high-dimensional tail, `main.tex:925`)**:
`Pr[‖F̂(X) - F(X)‖_∞ > τ] ≤ k · exp(-ε τ / Δ)` for all `τ > 0`. -/
theorem laplacePiMech_tail_le {D : Type*} {k : ℕ} (F : D → Fin k → ℝ) {Δ ε τ : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hτ : 0 < τ) (X : D) :
    (laplacePiMech F Δ ε X).real {y : Fin k → ℝ | ∃ j : Fin k, τ < |y j - F X j|} ≤
      (k : ℝ) * Real.exp (-ε * τ / Δ) := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have : ∀ j : Fin k, IsProbabilityMeasure
      (TauCeti.Probability.laplaceMeasure (F X j) (Δ / ε)) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (F X j)
  have : IsProbabilityMeasure (laplacePiMech F Δ ε X) := by
    unfold laplacePiMech
    infer_instance
  have hunion : {y : Fin k → ℝ | ∃ j : Fin k, τ < |y j - F X j|} =
      ⋃ j ∈ (Finset.univ : Finset (Fin k)),
        (fun y : Fin k → ℝ ↦ y j) ⁻¹' {t : ℝ | τ < |t - F X j|} := by
    ext y; simp
  rw [hunion]
  calc (laplacePiMech F Δ ε X).real _
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin k)),
          (laplacePiMech F Δ ε X).real
            ((fun y : Fin k → ℝ ↦ y j) ⁻¹' {t : ℝ | τ < |t - F X j|}) :=
        measureReal_biUnion_finset_le Finset.univ _
    _ = ∑ j ∈ (Finset.univ : Finset (Fin k)),
          (TauCeti.Probability.laplaceMeasure (F X j) (Δ / ε)).real {t : ℝ | τ < |t - F X j|} := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmeas : MeasurableSet {t : ℝ | τ < |t - F X j|} :=
          measurableSet_lt measurable_const
            (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
        have hmp := MeasureTheory.measurePreserving_eval
          (fun j : Fin k ↦ TauCeti.Probability.laplaceMeasure (F X j) (Δ / ε)) j
        simp only [laplacePiMech, measureReal_def, hmp.measure_preimage hmeas.nullMeasurableSet]
    _ = ∑ _j ∈ (Finset.univ : Finset (Fin k)), Real.exp (-ε * τ / Δ) :=
        Finset.sum_congr rfl fun j _ ↦ laplaceMech_tail (fun X ↦ F X j) hΔ hε hτ X
    _ = (k : ℝ) * Real.exp (-ε * τ / Δ) := by simp

/-- **Proposition (`prop:Laplace_mech`, high-dimensional expectation, `main.tex:926`)**:
`E[‖F̂(X) - F(X)‖_∞] ≤ (Δ / ε) · (1 + ln k)` for all `k ≥ 1`. -/
theorem laplacePiMech_expect_sup_le {D : Type*} {k : ℕ} (hk : 0 < k) (F : D → Fin k → ℝ)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (X : D) :
    ∫ y, ((Finset.univ.sup (α := ℝ≥0) fun j : Fin k ↦ Real.toNNReal |y j - F X j|) : ℝ)
        ∂laplacePiMech F Δ ε X ≤ (Δ / ε) * (1 + Real.log k) := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  set b : ℝ := Δ / ε
  set μ := laplacePiMech F Δ ε X
  have : ∀ j : Fin k, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (F X j) b) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (F X j)
  have : IsProbabilityMeasure μ := by
    unfold μ laplacePiMech
    infer_instance
  let M : (Fin k → ℝ) → ℝ := fun y ↦
    ((Finset.univ.sup (α := ℝ≥0) fun j : Fin k ↦ Real.toNNReal |y j - F X j|) : ℝ)
  have hM_nonneg : ∀ y, 0 ≤ M y := fun y ↦ NNReal.coe_nonneg _
  have hM_meas : Measurable M := by
    have hcoord : ∀ j : Fin k, Measurable (fun y : Fin k → ℝ ↦ Real.toNNReal |y j - F X j|) :=
      fun j ↦ continuous_real_toNNReal.measurable.comp
        (continuous_abs.measurable.comp ((measurable_pi_apply j).sub measurable_const))
    have hsup : Measurable (fun y : Fin k → ℝ ↦
        Finset.univ.sup (α := ℝ≥0) fun j : Fin k ↦ Real.toNNReal |y j - F X j|) := by
      classical
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sup_insert]
        exact (hcoord a).sup ih
    exact NNReal.continuous_coe.measurable.comp hsup
  have hM_gt : ∀ t : ℝ, 0 < t → {y | t < M y} = {y | ∃ j : Fin k, t < |y j - F X j|} := by
    intro t ht
    ext y
    simp only [Set.mem_ofPred_eq, M]
    constructor
    · intro h
      by_contra hall
      push Not at hall
      have hle : (Finset.univ.sup (α := ℝ≥0) fun j : Fin k ↦
          Real.toNNReal |y j - F X j|) ≤ Real.toNNReal t :=
        Finset.sup_le fun j _ ↦ Real.toNNReal_le_toNNReal (hall j)
      have hcoe := NNReal.coe_le_coe.mpr hle
      rw [Real.coe_toNNReal t ht.le] at hcoe
      linarith
    · rintro ⟨j, hj⟩
      have hle : Real.toNNReal |y j - F X j| ≤
          Finset.univ.sup (α := ℝ≥0) fun r : Fin k ↦ Real.toNNReal |y r - F X r| :=
        Finset.le_sup (α := ℝ≥0)
          (f := fun r : Fin k ↦ Real.toNNReal |y r - F X r|) (Finset.mem_univ j)
      have hcoe := NNReal.coe_le_coe.mpr hle
      rw [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe
      linarith
  have htail_bound : ∀ t : ℝ, 0 < t →
      μ.real {y | t < M y} ≤ min 1 ((k : ℝ) * Real.exp (-t / b)) := by
    intro t ht
    rw [le_min_iff]
    constructor
    · rw [measureReal_def]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))
    · rw [hM_gt t ht]
      have h := laplacePiMech_tail_le F hΔ hε ht X
      have heq : -ε * t / Δ = -t / b := by
        dsimp [b]; field_simp
      rwa [heq] at h
  set t₀ : ℝ := b * Real.log k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht0_nonneg : 0 ≤ t₀ := mul_nonneg hb.le (Real.log_nonneg hk1)
  have hmaj_int1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 t₀) volume :=
    integrableOn_const (by simp)
  have hmaj_int2 : IntegrableOn (fun t : ℝ ↦ (k : ℝ) * Real.exp (-t / b)) (Ioi t₀) volume := by
    have hfun : (fun t : ℝ ↦ (k : ℝ) * Real.exp (-t / b)) =
        fun t ↦ (k : ℝ) * Real.exp (-b⁻¹ * t) := by
      funext t; congr 2; ring
    have hint := integrableOn_exp_mul_Ioi (a := -b⁻¹) (by rw [neg_lt_zero]; positivity) t₀
    rw [hfun]
    exact hint.const_mul (k : ℝ)
  have hmaj_int : IntegrableOn (fun t : ℝ ↦ min 1 ((k : ℝ) * Real.exp (-t / b)))
      (Ioi 0) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 t₀ ∪ Ioi t₀ := (Set.Ioc_union_Ioi_eq_Ioi ht0_nonneg).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · refine hmaj_int1.mono' ?_ ?_
      · exact (measurable_const.min (measurable_const.mul
          (Real.measurable_exp.comp (measurable_id.neg.div_const b)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        rw [Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
        exact min_le_left _ _
    · refine hmaj_int2.mono' ?_ ?_
      · exact (measurable_const.min (measurable_const.mul
          (Real.measurable_exp.comp (measurable_id.neg.div_const b)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        rw [Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
        exact min_le_right _ _
  have hM_int : Integrable M μ := by
    have hcoord_int : ∀ j : Fin k, Integrable (fun y : Fin k → ℝ ↦ |y j - F X j|) μ := by
      intro j
      have hmp := MeasureTheory.measurePreserving_eval
        (fun j : Fin k ↦ TauCeti.Probability.laplaceMeasure (F X j) b) j
      have hi1 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (μ := F X j) (b := b) 1
      have hi1' : Integrable (fun t : ℝ ↦ |t - F X j|)
          (TauCeti.Probability.laplaceMeasure (F X j) b) := by
        simpa using hi1
      exact hmp.integrable_comp_of_integrable hi1'
    have hsum_int : Integrable (fun y : Fin k → ℝ ↦ ∑ j : Fin k, |y j - F X j|) μ :=
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hcoord_int j
    refine hsum_int.mono' hM_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hM_nonneg y)]
    have hle : (Finset.univ.sup (α := ℝ≥0) fun j : Fin k ↦ Real.toNNReal |y j - F X j|) ≤
        Real.toNNReal (∑ j : Fin k, |y j - F X j|) := by
      refine Finset.sup_le fun j _ ↦ Real.toNNReal_le_toNNReal ?_
      exact Finset.single_le_sum (f := fun r : Fin k ↦ |y r - F X r|)
        (fun r _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hcoe := NNReal.coe_le_coe.mpr hle
    rwa [Real.coe_toNNReal _ (Finset.sum_nonneg fun r _ ↦ abs_nonneg _)] at hcoe
  have hanti : Antitone (fun t : ℝ ↦ μ.real {y | t < M y}) := fun s t hst ↦
    measureReal_mono (fun y hy ↦ lt_of_le_of_lt hst hy)
  have hlayer := hM_int.integral_eq_integral_meas_lt (ae_of_all _ hM_nonneg)
  change ∫ y, M y ∂μ ≤ b * (1 + Real.log k)
  rw [hlayer]
  calc ∫ t in Ioi (0 : ℝ), μ.real {y | t < M y}
      ≤ ∫ t in Ioi (0 : ℝ), min 1 ((k : ℝ) * Real.exp (-t / b)) := by
        refine setIntegral_mono_on ?_ hmaj_int measurableSet_Ioi fun t ht ↦ htail_bound t ht
        refine hmaj_int.mono' hanti.measurable.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact htail_bound t ht
    _ = (∫ t in Ioc (0 : ℝ) t₀, min 1 ((k : ℝ) * Real.exp (-t / b))) +
          (∫ t in Ioi t₀, min 1 ((k : ℝ) * Real.exp (-t / b))) := by
        rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hmaj_int.mono_set Set.Ioc_subset_Ioi_self)
          (hmaj_int.mono_set (Set.Ioi_subset_Ioi ht0_nonneg)),
          Set.Ioc_union_Ioi_eq_Ioi ht0_nonneg]
    _ ≤ (∫ _t in Ioc (0 : ℝ) t₀, (1 : ℝ)) + (∫ t in Ioi t₀, (k : ℝ) * Real.exp (-t / b)) :=
        add_le_add
          (setIntegral_mono_on (hmaj_int.mono_set Set.Ioc_subset_Ioi_self) hmaj_int1
            measurableSet_Ioc fun t _ ↦ min_le_left _ _)
          (setIntegral_mono_on (hmaj_int.mono_set (Set.Ioi_subset_Ioi ht0_nonneg)) hmaj_int2
            measurableSet_Ioi fun t _ ↦ min_le_right _ _)
    _ = t₀ + b := by
        have h1 : ∫ _t in Ioc (0 : ℝ) t₀, (1 : ℝ) = t₀ := by
          rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht0_nonneg]
        have h2 : ∫ t in Ioi t₀, (k : ℝ) * Real.exp (-t / b) = b := by
          rw [integral_const_mul]
          have hrate : (fun t : ℝ ↦ Real.exp (-t / b)) = fun t ↦ Real.exp (-b⁻¹ * t) := by
            funext t; congr 1; ring
          rw [hrate, integral_exp_mul_Ioi (a := -b⁻¹) (by rw [neg_lt_zero]; positivity) t₀]
          have hexp : Real.exp (-b⁻¹ * t₀) = (k : ℝ)⁻¹ := by
            have hmul : -b⁻¹ * t₀ = -Real.log k := by
              dsimp [t₀]; field_simp
            rw [hmul, Real.exp_neg, Real.exp_log (by positivity)]
          rw [hexp]
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp
        rw [h1, h2]
    _ = b * (1 + Real.log k) := by dsimp [t₀]; ring

/-! ### Exact Laplace Threshold Bernoulli Mechanism (used in Algorithm 1 `IPMWU`) -/

/-- Probability that `a + ξ < τ` for `ξ ~ Lap(0, b)`: equals `cdf (laplaceMeasure 0 b) (τ - a)`. -/
noncomputable def laplaceThresholdProb (b τ a : ℝ) : ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 b) (τ - a)

theorem laplaceThresholdProb_mem_Icc {b : ℝ} (hb : 0 < b) (τ a : ℝ) :
    laplaceThresholdProb b τ a ∈ Set.Icc (0 : ℝ) 1 := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  exact ⟨ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩

theorem laplaceThresholdProb_eq_measureReal {b : ℝ} (hb : 0 < b) (τ a : ℝ) :
    laplaceThresholdProb b τ a =
      (TauCeti.Probability.laplaceMeasure 0 b).real {ξ : ℝ | a + ξ < τ} := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hset : {ξ : ℝ | a + ξ < τ} = Iio (τ - a) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_Iio]; constructor <;> intro h <;> linarith
  have hsing : TauCeti.Probability.laplaceMeasure 0 b {τ - a} = 0 := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton _)
  have hae : Iio (τ - a) =ᵐ[TauCeti.Probability.laplaceMeasure 0 b] Iic (τ - a) :=
    Iio_ae_eq_Iic' hsing
  rw [hset, laplaceThresholdProb, ProbabilityTheory.cdf_eq_real, measureReal_def, measureReal_def,
    measure_congr hae]

/-- Exact `PMF Bool` distribution of the threshold test `1[a + ξ < τ]` for `ξ ~ Lap(0, b)`. -/
noncomputable def laplaceThresholdPMF (b : ℝ) (hb : 0 < b) (τ a : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun r : Bool ↦ ENNReal.ofReal
      (if r then laplaceThresholdProb b τ a else 1 - laplaceThresholdProb b τ a))
    (by
      have hmem := laplaceThresholdProb_mem_Icc hb τ a
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hmem.1 (by linarith [hmem.2]), add_sub_cancel, ENNReal.ofReal_one])

theorem laplaceThresholdPMF_true {b : ℝ} (hb : 0 < b) (τ a : ℝ) :
    (laplaceThresholdPMF b hb τ a true).toReal = laplaceThresholdProb b τ a := by
  simp only [laplaceThresholdPMF, PMF.ofFintype_apply, ↓reduceIte]
  exact ENNReal.toReal_ofReal (laplaceThresholdProb_mem_Icc hb τ a).1

theorem laplaceThresholdPMF_false {b : ℝ} (hb : 0 < b) (τ a : ℝ) :
    (laplaceThresholdPMF b hb τ a false).toReal = 1 - laplaceThresholdProb b τ a := by
  have hmem := laplaceThresholdProb_mem_Icc hb τ a
  simp only [laplaceThresholdPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
  exact ENNReal.toReal_ofReal (by linarith [hmem.2])

/-- Pure `(ε, 0)`-DP of the exact Laplace threshold test `1[q(X) + Lap(Δ / ε) < τ]`. -/
theorem differentiallyPrivate_laplaceThresholdPMF {D : Type*} {Adj : D → D → Prop}
    {q : D → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (hq : Cslib.Privacy.Sensitivity Adj q Δ)
    (τ : ℝ) :
    DifferentiallyPrivate Adj
      (fun X ↦ laplaceThresholdPMF (Δ / ε) (div_pos hΔ hε) τ (q X)) ε 0 := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hdp := measureDP_laplaceMech (f := q) hΔ hε hq
  refine Cslib.Privacy.DifferentiallyPrivate.of_apply_le fun X X' hXX' r ↦ ?_
  have hshift : ∀ (c : ℝ) (E : Set ℝ), MeasurableSet E →
      TauCeti.Probability.laplaceMeasure c (Δ / ε) E =
        TauCeti.Probability.laplaceMeasure 0 (Δ / ε) ((fun ξ ↦ c + ξ) ⁻¹' E) := by
    intro c E hE
    have hpre : MeasurableSet ((fun ξ : ℝ ↦ c + ξ) ⁻¹' E) :=
      (measurable_const.add measurable_id) hE
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
      TauCeti.Probability.laplaceMeasure_eq_withDensity,
      withDensity_apply _ hE, withDensity_apply _ hpre,
      ← lintegral_indicator hE, ← lintegral_indicator hpre,
      ← MeasureTheory.lintegral_add_left_eq_self
        (E.indicator (TauCeti.Probability.laplacePDF c (Δ / ε))) c]
    refine lintegral_congr fun ξ ↦ ?_
    by_cases hmem : c + ξ ∈ E
    · rw [Set.indicator_of_mem hmem,
        Set.indicator_of_mem (show ξ ∈ (fun ξ ↦ c + ξ) ⁻¹' E from hmem)]
      simp [TauCeti.Probability.laplacePDF_of_pos hb]
    · rw [Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem (show ξ ∉ (fun ξ ↦ c + ξ) ⁻¹' E from hmem)]
  cases r
  · have hE : MeasurableSet (Ici τ) := measurableSet_Ici
    have hstep := hdp hXX' (Ici τ) hE
    rw [add_zero] at hstep
    have hfalse_eq : ∀ Z : D,
        laplaceThresholdPMF (Δ / ε) hb τ (q Z) false =
          laplaceMech q Δ ε Z (Ici τ) := by
      intro Z
      have : IsProbabilityMeasure (laplaceMech q Δ ε Z) :=
        TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (q Z)
      have h1 : (laplaceThresholdPMF (Δ / ε) hb τ (q Z) false).toReal =
          (laplaceMech q Δ ε Z (Ici τ)).toReal := by
        rw [laplaceThresholdPMF_false hb τ (q Z), laplaceThresholdProb_eq_measureReal hb τ (q Z)]
        unfold laplaceMech
        rw [hshift (q Z) (Ici τ) hE]
        have hcomp : {ξ : ℝ | q Z + ξ < τ}ᶜ = (fun ξ ↦ q Z + ξ) ⁻¹' Ici τ := by
          ext ξ
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_preimage, Set.mem_Ici]
        have hmeas_lt : MeasurableSet {ξ : ℝ | q Z + ξ < τ} :=
          measurableSet_lt (measurable_const.add measurable_id) measurable_const
        have hprob0 := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
        have hc := measureReal_compl (μ := TauCeti.Probability.laplaceMeasure 0 (Δ / ε)) hmeas_lt
        have huniv : (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)).real Set.univ = 1 := by
          simp [measureReal_def]
        rw [hcomp, huniv] at hc
        simpa [measureReal_def] using hc.symm
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (measure_ne_top _ _)).mp h1
    rw [hfalse_eq X, hfalse_eq X']
    exact hstep
  · have hE : MeasurableSet (Iio τ) := measurableSet_Iio
    have hstep := hdp hXX' (Iio τ) hE
    rw [add_zero] at hstep
    have htrue_eq : ∀ Z : D,
        laplaceThresholdPMF (Δ / ε) hb τ (q Z) true =
          laplaceMech q Δ ε Z (Iio τ) := by
      intro Z
      have : IsProbabilityMeasure (laplaceMech q Δ ε Z) :=
        TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (q Z)
      have h1 : (laplaceThresholdPMF (Δ / ε) hb τ (q Z) true).toReal =
          (laplaceMech q Δ ε Z (Iio τ)).toReal := by
        rw [laplaceThresholdPMF_true hb τ (q Z), laplaceThresholdProb_eq_measureReal hb τ (q Z)]
        unfold laplaceMech
        rw [hshift (q Z) (Iio τ) hE]
        rfl
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (measure_ne_top _ _)).mp h1
    rw [htrue_eq X, htrue_eq X']
    exact hstep

/-- Tail bound for false acceptance: if `a ≥ τ + γ`, then
`Pr[a + Lap(b) < τ] ≤ exp(-γ / b) / 2`. -/
theorem laplaceThresholdPMF_true_le {b : ℝ} (hb : 0 < b) {τ a γ : ℝ}
    (hγ : 0 ≤ γ) (ha : τ + γ ≤ a) :
    (laplaceThresholdPMF b hb τ a true).toReal ≤ Real.exp (-γ / b) / 2 := by
  rw [laplaceThresholdPMF_true hb τ a, laplaceThresholdProb,
    TauCeti.Probability.cdf_laplaceMeasure_eq hb 0 (τ - a)]
  have hle : τ - a ≤ -γ := by linarith
  have hnonpos : τ - a ≤ 0 := by linarith
  split_ifs with hlt
  · gcongr
    linarith
  · have hzero : τ - a = 0 := le_antisymm hnonpos (not_lt.mp hlt)
    have hγ0 : γ = 0 := by linarith
    rw [hzero, hγ0]
    norm_num

/-- Tail bound for false rejection: if `a + γ ≤ τ`, then
`Pr[a + Lap(b) ≥ τ] ≤ exp(-γ / b) / 2`. -/
theorem laplaceThresholdPMF_false_le {b : ℝ} (hb : 0 < b) {τ a γ : ℝ}
    (hγ : 0 ≤ γ) (ha : a + γ ≤ τ) :
    (laplaceThresholdPMF b hb τ a false).toReal ≤ Real.exp (-γ / b) / 2 := by
  rw [laplaceThresholdPMF_false hb τ a, laplaceThresholdProb,
    TauCeti.Probability.cdf_laplaceMeasure_eq hb 0 (τ - a)]
  have hge : γ ≤ τ - a := by linarith
  have hnonneg : 0 ≤ τ - a := by linarith
  rw [ite_eq_right (not_lt.mpr hnonneg)]
  have hsub : 1 - (1 - Real.exp (-(τ - a - 0) / b) / 2) = Real.exp (-(τ - a) / b) / 2 := by
    simp only [sub_zero]; ring
  rw [hsub]
  gcongr

/-! ### Exponential Mechanism & Gumbel-Max Trick (`alg:exp_mech`, `prop:exp_mech`) -/

/-- Counterexample showing that the unhalved exponential mechanism
`Pr[Y = y] ∝ exp(ε score(y, X) / Δ)` (`main.tex:931,951`) fails `(ε, 0)`-DP for `|Y| = 3`,
`ε = 1`, `Δ = 1`. -/
theorem not_dp_expMech_without_factor_two :
    let u : Bool → Fin 3 → ℝ := fun b j ↦
      if b then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 1)
    let p : Bool → Fin 3 → ℝ := fun b j ↦
      Real.exp (u b j) / ∑ w : Fin 3, Real.exp (u b w)
    (∀ b b' j, |u b j - u b' j| ≤ 1) ∧
    Real.exp 1 * p false 0 < p true 0 := by
  intro u p
  refine ⟨?_, ?_⟩
  · intro b b' j
    cases b <;> cases b' <;> fin_cases j <;> norm_num [u]
  · have hsum_f : ∑ w : Fin 3, Real.exp (u false w) = 1 + 2 * Real.exp 1 := by
      simp [Fin.sum_univ_three, u]; ring
    have hsum_t : ∑ w : Fin 3, Real.exp (u true w) = Real.exp 1 + 2 := by
      simp [Fin.sum_univ_three, u]; ring
    have hpf : p false 0 = 1 / (1 + 2 * Real.exp 1) := by
      dsimp only [p]
      rw [hsum_f]
      simp [u]
    have hpt : p true 0 = Real.exp 1 / (Real.exp 1 + 2) := by
      dsimp only [p]
      rw [hsum_t]
      simp [u]
    rw [hpf, hpt]
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hd1 : 0 < 1 + 2 * Real.exp 1 := by positivity
    have hd2 : 0 < Real.exp 1 + 2 := by positivity
    rw [mul_one_div, div_lt_div_iff₀ hd1 hd2]
    nlinarith

/-- **Proposition (`prop:exp_mech`, privacy, `main.tex:955-962`)**: the repaired exponential
mechanism (`2Δ / ε` scale, `Cslib.Privacy.exponentialMechanism`) is `(ε, 0)`-DP. -/
theorem expMech_dp {D R : Type*} [Fintype R] [Nonempty R] {Adj : D → D → Prop}
    {u : D → R → ℝ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hu : Cslib.Privacy.PointwiseSensitivity Adj u Δ) :
    DifferentiallyPrivate Adj (Cslib.Privacy.exponentialMechanism u Δ ε) ε 0 :=
  Cslib.Privacy.differentiallyPrivate_exponentialMechanism hΔ hε hu

/-- **Proposition (`prop:exp_mech`, utility tail, `main.tex:961`)**:
`Pr[score(Y, X) ≤ max_w score(w, X) - (2Δ / ε)(ln |Y| + τ)] ≤ exp(-τ)`. -/
theorem expMech_utility_tail {D R : Type*} [Fintype R] [Nonempty R]
    (u : D → R → ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (X : D) (τ : ℝ) :
    (Cslib.Privacy.exponentialMechanism u Δ ε X).toOuterMeasure
      {r | u X r ≤ Cslib.Privacy.optUtility u X -
        2 * Δ / ε * (Real.log (Fintype.card R) + τ)} ≤ ENNReal.ofReal (Real.exp (-τ)) :=
  Cslib.Privacy.exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card hΔ hε X τ

/-- **Gumbel-Max Trick (`alg:exp_mech`, `main.tex:932,949-952`)**: if `Z_i ~ Gumbel(0, s)` are
i.i.d. (`s > 0`), then for any finite score vector `v : Fin k → ℝ` and index `j`, the probability
that `v j + Z j` is maximal at `j` equals `exp (v j / s) / ∑ i, exp (v i / s)`. -/
theorem gumbelMax_prob_eq_softmax {k : ℕ} (v : Fin k → ℝ) {s : ℝ} (hs : 0 < s) (j : Fin k) :
    (Measure.pi fun _ : Fin k ↦ TauCeti.Probability.gumbelMeasure 0 s).real
      {z : Fin k → ℝ | ∀ i : Fin k, i ≠ j → v i + z i ≤ v j + z j} =
        Real.exp (v j / s) / ∑ i : Fin k, Real.exp (v i / s) := by
  have : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 s) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hs 0
  set g := TauCeti.Probability.gumbelMeasure 0 s
  set E : Set (Fin k → ℝ) := {z | ∀ i : Fin k, i ≠ j → v i + z i ≤ v j + z j}
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋂ i : Fin k, if i = j then Set.univ else
        {z : Fin k → ℝ | v i + z i ≤ v j + z j} := by
      ext z
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun i ↦ ?_
      split_ifs with hij <;> simp [hij]
    rw [hEq]
    refine MeasurableSet.iInter fun i ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_le (measurable_const.add (measurable_pi_apply i))
        (measurable_const.add (measurable_pi_apply j))
  let e : (Fin k → ℝ) ≃ᵐ ℝ × ({i : Fin k // i ≠ j} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k ↦ ℝ) (fun i ↦ i = j)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piUnique fun _ : {i : Fin k // i = j} ↦ ℝ) (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin k ↦ g)
      (g.prod (Measure.pi fun _ : {i : Fin k // i ≠ j} ↦ g)) := by
    have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin k ↦ g) (fun i ↦ i = j)
    have h2 : MeasurePreserving (MeasurableEquiv.piUnique fun _ : {i : Fin k // i = j} ↦ ℝ)
        (Measure.pi fun _ : {i : Fin k // i = j} ↦ g) g :=
      MeasureTheory.measurePreserving_piUnique fun _ : {i : Fin k // i = j} ↦ g
    have hcomp :=
      (h2.prod (MeasurePreserving.id (Measure.pi fun _ : {i : Fin k // i ≠ j} ↦ g))).comp
        (by convert h1)
    exact hcomp
  let Fset : Set (ℝ × ({i : Fin k // i ≠ j} → ℝ)) :=
    {p | ∀ i : {i : Fin k // i ≠ j}, p.2 i ≤ v j - v i.1 + p.1}
  have hpre : E = e ⁻¹' Fset := by
    ext z
    simp only [E, Fset, Set.mem_preimage, Set.mem_ofPred_eq, e, MeasurableEquiv.trans_apply]
    constructor
    · intro h ⟨i, hi⟩
      have := h i hi
      change z i ≤ v j - v i + z j
      linarith
    · intro h i hi
      have := h ⟨i, hi⟩
      change z i ≤ v j - v i + z j at this
      linarith
  have hF_meas : MeasurableSet Fset := by
    rw [hpre] at hE_meas
    exact (e.measurableSet_preimage).mp hE_meas
  have hmeas_eq : (Measure.pi fun _ : Fin k ↦ g) E =
      (g.prod (Measure.pi fun _ : {i : Fin k // i ≠ j} ↦ g)) Fset := by
    rw [hpre, hmp.measure_preimage hF_meas.nullMeasurableSet]
  rw [measureReal_def, hmeas_eq, Measure.prod_apply hF_meas]
  have hslice : ∀ x : ℝ,
      (Measure.pi fun _ : {i : Fin k // i ≠ j} ↦ g) (Prod.mk x ⁻¹' Fset) =
        ∏ i : {i : Fin k // i ≠ j},
          ENNReal.ofReal (Real.exp (-Real.exp (-((v j - v i.1 + x) / s)))) := by
    intro x
    have hrect : Prod.mk x ⁻¹' Fset =
        Set.univ.pi (fun i : {i : Fin k // i ≠ j} ↦ Iic (v j - v i.1 + x)) := by
      ext w
      simp [Fset, Pi.le_def, Subtype.forall]
    rw [hrect, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa [g] using TauCeti.Probability.gumbelMeasure_Iic hs 0 (v j - v i.1 + x)
  simp_rw [hslice]
  set C : ℝ := ∑ i : Fin k, Real.exp ((v i - v j) / s)
  have hC_pos : 0 < C := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  have hC_eq : C = (∑ i : Fin k, Real.exp (v i / s)) / Real.exp (v j / s) := by
    dsimp [C]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_sub]
    congr 1
    ring
  have hm_prod : Measurable (fun x : ℝ ↦
      ∏ i : {i : Fin k // i ≠ j},
        ENNReal.ofReal (Real.exp (-Real.exp (-((v j - v i.1 + x) / s))))) :=
    Finset.measurable_prod _ fun i _ ↦
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp
          (Real.measurable_exp.comp (((measurable_const.add measurable_id).div_const s).neg)).neg)
  have hint_eq :
      ∫⁻ x, (∏ i : {i : Fin k // i ≠ j},
          ENNReal.ofReal (Real.exp (-Real.exp (-((v j - v i.1 + x) / s))))) ∂g =
        ENNReal.ofReal (1 / C) := by
    rw [show g = volume.withDensity (TauCeti.Probability.gumbelPDF 0 s) from
      TauCeti.Probability.gumbelMeasure_eq_withDensity 0 s,
      lintegral_withDensity_eq_lintegral_mul _
        (TauCeti.Probability.measurable_gumbelPDF 0 s) hm_prod]
    have hpt : ∀ x : ℝ,
        TauCeti.Probability.gumbelPDF 0 s x *
          (∏ i : {i : Fin k // i ≠ j},
            ENNReal.ofReal (Real.exp (-Real.exp (-((v j - v i.1 + x) / s))))) =
          ENNReal.ofReal (1 / C) *
            TauCeti.Probability.gumbelPDF (s * Real.log C) s x := by
      intro x
      rw [TauCeti.Probability.gumbelPDF_eq_ofReal, TauCeti.Probability.gumbelPDF_eq_ofReal,
        TauCeti.Probability.gumbelPDFReal_of_pos hs, TauCeti.Probability.gumbelPDFReal_of_pos hs,
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.exp_sum]
      have hsum_exp :
          Real.exp (-((x - 0) / s)) +
            ∑ i : {i : Fin k // i ≠ j}, Real.exp (-((v j - v i.1 + x) / s)) =
          C * Real.exp (-(x / s)) := by
        have hsplit : C = Real.exp ((v j - v j) / s) +
            ∑ i : {i : Fin k // i ≠ j}, Real.exp ((v i.1 - v j) / s) := by
          dsimp [C]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          congr 1
          refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun ⟨a, ha⟩ _ ↦ ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsplit, add_mul, Finset.sum_mul]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Real.exp_add]
          congr 1
          ring
      have hshift_exp : Real.exp (-((x - s * Real.log C) / s)) = C * Real.exp (-(x / s)) := by
        have h1 : -((x - s * Real.log C) / s) = Real.log C + -(x / s) := by
          field_simp; ring
        rw [h1, Real.exp_add, Real.exp_log hC_pos]
      rw [hshift_exp]
      have hneg : -(Real.exp (-((x - 0) / s))) +
          ∑ i : {i : Fin k // i ≠ j}, -Real.exp (-((v j - v i.1 + x) / s)) =
          -(C * Real.exp (-(x / s))) := by
        rw [Finset.sum_neg_distrib, ← neg_add, hsum_exp]
      calc Real.exp (-((x - 0) / s)) * Real.exp (-Real.exp (-((x - 0) / s))) / s *
            Real.exp (∑ i : {i : Fin k // i ≠ j}, -Real.exp (-((v j - v i.1 + x) / s)))
          = Real.exp (-(x / s)) *
              (Real.exp (-Real.exp (-((x - 0) / s))) *
                Real.exp (∑ i : {i : Fin k // i ≠ j},
                  -Real.exp (-((v j - v i.1 + x) / s)))) / s := by
            simp only [sub_zero]; ring
        _ = Real.exp (-(x / s)) * Real.exp (-(C * Real.exp (-(x / s)))) / s := by
            rw [← Real.exp_add, hneg]
        _ = 1 / C * (C * Real.exp (-(x / s)) * Real.exp (-(C * Real.exp (-(x / s)))) / s) := by
            field_simp
    simp only [Pi.mul_apply]
    simp_rw [hpt]
    rw [lintegral_const_mul _ (TauCeti.Probability.measurable_gumbelPDF _ _),
      TauCeti.Probability.lintegral_gumbelPDF_eq_one hs (s * Real.log C), mul_one]
  rw [hint_eq, ENNReal.toReal_ofReal (by positivity), hC_eq, one_div_div]

/-! ### Post-Processing & Adaptive Composition (`main.tex:964-968`) -/

/-- Post-processing preserves `(ε, δ)`-DP (`main.tex:964`), reusing `CslibFrontier`. -/
theorem dp_postprocessing_map {D R R' : Type*} {Adj : D → D → Prop} {M : D → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (h : DifferentiallyPrivate Adj M ε δ) (f : R → R') :
    DifferentiallyPrivate Adj (fun X ↦ (M X).map f) ε δ :=
  h.map f

/-- Randomized post-processing preserves `(ε, δ)`-DP (`main.tex:964`), reusing `CslibFrontier`. -/
theorem dp_postprocessing_bind {D R R' : Type*} {Adj : D → D → Prop} {M : D → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (h : DifferentiallyPrivate Adj M ε δ) (K : R → PMF R') :
    DifferentiallyPrivate Adj (fun X ↦ (M X).bind K) ε δ :=
  h.bind K

/-- **Proposition (Adaptive composition — basic, `main.tex:966-967`)**: the adaptive composition of
`k` mechanisms, each `(ε, δ)`-DP, satisfies `(k ε, k δ)`-DP. -/
theorem dp_adaptiveComposition_basic {D R : Type*} {Adj : D → D → Prop}
    {M : List R → D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (h : ∀ history : List R, DifferentiallyPrivate Adj (M history) ε δ) (k : ℕ) :
    DifferentiallyPrivate Adj (Cslib.Privacy.adaptiveComposition M k) (k * ε) (k * δ) := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition (ε := fun _ ↦ ε)
      (δ := fun _ ↦ δ) h k

/-- Algebraic identity `(e^ε - 1) / (e^ε + 1) = tanh (ε / 2)`. -/
theorem exp_sub_one_div_exp_add_one_eq_tanh_half (ε : ℝ) :
    (Real.exp ε - 1) / (Real.exp ε + 1) = Real.tanh (ε / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (ε / 2) := Real.exp_pos _
  have hsq : Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (-(ε / 2)) = (Real.exp (ε / 2))⁻¹ := Real.exp_neg _
  rw [hinv]
  field_simp
  nlinarith

/-- **Proposition (Adaptive composition — advanced, `main.tex:966-968`)**: for a symmetric
adjacency relation and `0 < δ' ≤ 1`, the `k`-fold adaptive composition of `(ε, δ)`-DP mechanisms
(`ε ≥ 0`) satisfies `(ε', k δ + δ')`-DP with
`ε' = ε * (√(2 k ln(1 / δ')) + k (e^ε - 1) / (e^ε + 1))`. -/
theorem dp_adaptiveComposition_advanced {D R : Type*} {Adj : D → D → Prop}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) {M : List R → D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hε : 0 ≤ ε) (h : ∀ history : List R, DifferentiallyPrivate Adj (M history) ε δ)
    (k : ℕ) {δ' : ℝ} (hδ' : 0 < δ') :
    DifferentiallyPrivate Adj (Cslib.Privacy.adaptiveComposition M k)
      (ε * (Real.sqrt (2 * k * Real.log (1 / δ')) + k * ((Real.exp ε - 1) / (Real.exp ε + 1))))
      (k * δ + ENNReal.ofReal δ') := by
  have hcomp := Cslib.Privacy.DifferentiallyPrivate.advancedComposition_sqrt hAdj hε h k hδ'
  rw [exp_sub_one_div_exp_add_one_eq_tanh_half]
  exact hcomp.mono (le_of_eq (by ring)) le_rfl

end Papers.arxiv_2606_11283
