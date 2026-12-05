module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.Efficiency

import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Finite Uniform Probability-Space Helpers for Counterexamples and Witnesses

Develops reusable finite-space (`Fin N`) probability, conditional-expectation, conditional
independence, variance, and identification-predicate verification lemmas used in
`ErrataCounterexamples.lean` and `IntendedDomainWitness.lean` for
*Causal Small Area Estimation with Survey-only Covariates* (`arXiv:2605.03285`).

## Main declarations

- `Papers.arxiv_2605_03285.unifFin`,
  `Papers.arxiv_2605_03285.instIsProbabilityMeasureUnifFin`: uniform probability measure on
  `Fin N`.
- `Papers.arxiv_2605_03285.integral_unifFin`,
  `Papers.arxiv_2605_03285.unifFin_real_bool_of_len`,
  `Papers.arxiv_2605_03285.unifFin_real_and_eq_of_len`,
  `Papers.arxiv_2605_03285.areaProb_unifFin_of_len`,
  `Papers.arxiv_2605_03285.variance_unifFin_of_zero_mean`,
  `Papers.arxiv_2605_03285.areaATE_unifFin_of_int`: exact finite-sum integral, area
  probability, variance, and area-ATE formulas.
- `Papers.arxiv_2605_03285.isSamplingProb_unifFin`,
  `Papers.arxiv_2605_03285.isSampleAreaProb_unifFin`,
  `Papers.arxiv_2605_03285.isSamplePropensity_unifFin`,
  `Papers.arxiv_2605_03285.isAreaSamplePropensity_unifFin`,
  `Papers.arxiv_2605_03285.isOutcomeRegression_unifFin`,
  `Papers.arxiv_2605_03285.isSamplingIgnorable_unifFin`,
  `Papers.arxiv_2605_03285.isSampleUnconfounded_unifFin`,
  `Papers.arxiv_2605_03285.isAreaIgnorable_unifFin`: fiber-wise decidable verification
  bridges for nuisance specifications and `(A1)`–`(A4)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Papers.arxiv_2605_03285

public section

/-! ### Finite probability space helpers -/

section FiniteProbabilityHelpers

/-- Uniform probability measure `(N : ℝ≥0∞)⁻¹ • Measure.count` on `Fin N`. -/
@[expose] noncomputable def unifFin (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional equality for `unifFin`. -/
theorem unifFin_def (N : ℕ) : unifFin N = (N : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `unifFin N` is a probability measure whenever `N ≠ 0`. -/
instance instIsProbabilityMeasureUnifFin (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (unifFin N) where
  measure_univ := by
    have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have huniv : (Set.univ : Set (Fin N)).encard = N := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rw [unifFin_def, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
      ENat.toENNReal_coe, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top N)

private lemma unifFin_singleton {N : ℕ} (ω : Fin N) :
    unifFin N {ω} = (N : ℝ≥0∞)⁻¹ := by
  rw [unifFin_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

/-- Expectation under `unifFin N` equals the average over `Fin N`. -/
theorem integral_unifFin {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    ∫ ω, f ω ∂unifFin N = (∑ ω : Fin N, f ω) / (N : ℝ) := by
  rw [integral_fintype (f := f) Integrable.of_finite]
  simp only [measureReal_def, unifFin_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

private lemma unifFin_real_set {N : ℕ} [NeZero N] (s : Set (Fin N)) :
    (unifFin N).real s = (∑ ω : Fin N, s.indicator (fun _ ↦ (1 : ℝ)) ω) / (N : ℝ) := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_unifFin]
  rfl

/-- Strict positivity of `(unifFin N).real s` implies `unifFin N s ≠ 0`. -/
theorem unifFin_ne_zero_of_real_pos {N : ℕ} [NeZero N] {s : Set (Fin N)}
    (h : 0 < (unifFin N).real s) : unifFin N s ≠ 0 :=
  (measureReal_ne_zero_iff).mp h.ne'

/-- Sum of `Bool` indicator `if p ω = true then 1 else 0` equals the filtered list length. -/
theorem sum_bool_ite_eq_natCast {N : ℕ} (p : Fin N → Bool) :
    (∑ ω : Fin N, if p ω = true then (1 : ℝ) else 0) =
      (((List.finRange N).filter p).length : ℝ) := by
  rw [Fin.sum_univ_def]
  induction List.finRange N with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih, add_comm]

private lemma unifFin_real_bool {N : ℕ} [NeZero N] (b : Fin N → Bool) :
    (unifFin N).real {ω | b ω = true} =
      (((List.finRange N).filter b).length : ℝ) / (N : ℝ) := by
  rw [unifFin_real_set]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, sum_bool_ite_eq_natCast]

/-- Probability of `{ω | b ω = true}` under `unifFin N` from a decided filter length. -/
theorem unifFin_real_bool_of_len {N : ℕ} [NeZero N] (b : Fin N → Bool) (k : ℕ)
    (hlen : ((List.finRange N).filter b).length = k) :
    (unifFin N).real {ω | b ω = true} = (k : ℝ) / (N : ℝ) := by
  rw [unifFin_real_bool, hlen]

/-- Sum of an integer-valued function over `Fin N` cast to `ℝ`. -/
theorem sum_fin_int_eq_cast {N : ℕ} (f : Fin N → ℝ) (g : Fin N → ℤ)
    (hf : ∀ ω, f ω = (g ω : ℝ)) :
    (∑ ω : Fin N, f ω) = (((List.finRange N).map g).sum : ℤ) := by
  simp_rw [hf, Fin.sum_univ_def, Int.cast_list_sum, List.map_map, Function.comp_def]

private lemma sum_ite_eq_filter_len {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (∑ ω : Fin N, if P ω then (1 : ℝ) else 0) =
      (((List.finRange N).filter (fun ω ↦ decide (P ω))).length : ℝ) := by
  rw [← sum_bool_ite_eq_natCast]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : P ω <;> simp [h]

private lemma sum_ite_boolInd_eq_filter_len {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (B : Fin N → Bool) :
    (∑ ω : Fin N, if P ω then boolInd (B ω) else 0) =
      (((List.finRange N).filter (fun ω ↦ decide (P ω) && B ω)).length : ℝ) := by
  rw [← sum_bool_ite_eq_natCast]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hP : P ω <;> cases B ω <;> simp [hP]

private lemma sum_ite_areaInd_eq_filter_len {N : ℕ} {𝒜 : Type*} [DecidableEq 𝒜]
    (P : Fin N → Prop) [DecidablePred P] (j : 𝒜) (A : Fin N → 𝒜) :
    (∑ ω : Fin N, if P ω then areaInd j (A ω) else 0) =
      (((List.finRange N).filter (fun ω ↦ decide (P ω ∧ A ω = j))).length : ℝ) := by
  rw [← sum_bool_ite_eq_natCast]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hP : P ω
  · by_cases hA : A ω = j <;> simp [hP, hA]
  · simp [hP]

/-- Probability of `{ω | S ω = true ∧ T ω = t}` under `unifFin N` from a decided filter length. -/
theorem unifFin_real_and_eq_of_len {N : ℕ} [NeZero N] (S : Fin N → Bool) {ι : Type*}
    [DecidableEq ι] (T : Fin N → ι) (t : ι) (k : ℕ)
    (hlen : ((List.finRange N).filter fun ω ↦ S ω && decide (T ω = t)).length = k) :
    (unifFin N).real {ω | S ω = true ∧ T ω = t} = (k : ℝ) / (N : ℝ) := by
  have heq : {ω | S ω = true ∧ T ω = t} =
      {ω | (S ω && decide (T ω = t)) = true} := by ext ω; simp
  rw [heq, unifFin_real_bool_of_len _ k hlen]

/-- Area share `areaProb (unifFin N) A j` computed from a decided filter length. -/
theorem areaProb_unifFin_of_len {N : ℕ} [NeZero N] {𝒜 : Type*} [DecidableEq 𝒜]
    (A : Fin N → 𝒜) (j : 𝒜) (k : ℕ)
    (hlen : ((List.finRange N).filter fun ω ↦ decide (A ω = j)).length = k) :
    areaProb (unifFin N) A j = (k : ℝ) / (N : ℝ) := by
  have heq : {ω | A ω = j} = {ω | decide (A ω = j) = true} := by ext ω; simp
  rw [areaProb_def, heq, unifFin_real_bool_of_len _ k hlen]

/-- Converts a cross-multiplied integer identity `den * a = num * b` into `(a : ℝ) = r * b`. -/
theorem nat_ratio_cast {a b : ℕ} (r : ℝ) (num den : ℕ) (hden : (den : ℝ) ≠ 0)
    (hr : r = (num : ℝ) / (den : ℝ)) (h : den * a = num * b) : (a : ℝ) = r * (b : ℝ) := by
  rw [hr]
  have h' : (den : ℝ) * (a : ℝ) = (num : ℝ) * (b : ℝ) := by exact_mod_cast h
  field_simp [hden]
  linarith

/-- Specialization of `nat_ratio_cast` with `r = (n : ℝ) / (d : ℝ)`. -/
theorem nat_ratio_cast_of_num_den {a b : ℕ} (n d : ℕ) (hd : d ≠ 0)
    (h : d * a = n * b) : (a : ℝ) = ((n : ℝ) / (d : ℝ)) * (b : ℝ) :=
  nat_ratio_cast _ n d (Nat.cast_ne_zero.mpr hd) rfl h

/-- Any real function on a discrete finite space belongs to `L²(μ)` under a finite measure `μ`. -/
theorem memLp_two_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) :
    MemLp f 2 μ := by
  rcases isEmpty_or_nonempty Ω with hE | _
  · exact (show f = 0 from funext fun ω ↦ False.elim (hE.false ω)) ▸ MemLp.zero
  · obtain ⟨ω₀, hC⟩ := Finite.exists_max (fun ω ↦ ‖f ω‖)
    exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable ‖f ω₀‖
      (Eventually.of_forall hC)

private lemma variance_unifFin {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    Var[f; unifFin N] =
      (∑ ω : Fin N, (f ω - (∑ ω' : Fin N, f ω') / (N : ℝ)) ^ 2) / (N : ℝ) := by
  rw [variance_eq_integral (memLp_two_of_finite f).aemeasurable, integral_unifFin,
    integral_unifFin]

/-- Exact variance of a zero-mean integer-valued function on `Fin N` with constant nonzero
square `c` on a subset `{ω | p ω = true}` of cardinality `k`. -/
theorem variance_unifFin_of_zero_mean {N : ℕ} [NeZero N] (f : Fin N → ℝ)
    (g : Fin N → ℤ) (hf : ∀ ω, f ω = (g ω : ℝ))
    (hsum : ((List.finRange N).map g).sum = 0)
    (c : ℝ) (p : Fin N → Bool) (k : ℕ)
    (hsq : ∀ ω, (f ω) ^ 2 = if p ω then c else 0)
    (hlen : ((List.finRange N).filter p).length = k) :
    Var[f; unifFin N] = c * (k : ℝ) / (N : ℝ) := by
  rw [variance_unifFin, sum_fin_int_eq_cast f g hf, hsum, Int.cast_zero, zero_div]
  simp_rw [sub_zero]
  have hcongr : (∑ ω : Fin N, (f ω) ^ 2) =
      c * (∑ ω : Fin N, if p ω = true then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [hsq ω]; cases p ω <;> simp
  rw [hcongr, sum_bool_ite_eq_natCast, hlen]

/-- Evaluates `areaATE (unifFin N) A Y j` from an integer sum representing within-area effects. -/
theorem areaATE_unifFin_of_int {N : ℕ} [NeZero N] {𝒜 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] [DecidableEq 𝒜] (A : Fin N → 𝒜) (Y : Bool → Fin N → ℝ)
    (j : 𝒜) (p : ℝ) (hp : areaProb (unifFin N) A j = p) (g : Fin N → ℤ)
    (hg : ∀ ω, (if A ω = j then Y true ω - Y false ω else 0) = (g ω : ℝ))
    (s : ℤ) (hs : ((List.finRange N).map g).sum = s) :
    areaATE (unifFin N) A Y j = (s : ℝ) / (p * (N : ℝ)) := by
  rw [areaATE_eq_integral_div Measurable.of_discrete, integral_unifFin, hp]
  have hcongr : (∑ ω : Fin N, areaInd j (A ω) / p * (Y true ω - Y false ω)) =
      (∑ ω : Fin N, if A ω = j then Y true ω - Y false ω else 0) / p := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : A ω = j <;> simp [h, div_eq_mul_inv, mul_comm]
  rw [hcongr, sum_fin_int_eq_cast _ g hg, hs, div_div]

private lemma condExp_comap_ae_eq_of_fibers {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (K : Ω → ι) (f : Ω → ℝ) (g : ι → ℝ)
    (h : ∀ i : ι, ∫ ω in K ⁻¹' {i}, f ω ∂μ = g i * μ.real (K ⁻¹' {i})) :
    μ[f | MeasurableSpace.comap K inferInstance] =ᵐ[μ] fun ω ↦ g (K ω) := by
  have hK : Measurable K := Measurable.of_discrete
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hK
    Integrable.of_finite Integrable.of_finite
    (Measurable.of_discrete.comp (comap_measurable K)).stronglyMeasurable.aestronglyMeasurable
    fun i ↦ ?_).symm
  have hm : MeasurableSet (K ⁻¹' {i}) := hK (measurableSet_singleton i)
  have hcongr : ∫ ω in K ⁻¹' {i}, (g ∘ K) ω ∂μ = ∫ _ in K ⁻¹' {i}, g i ∂μ :=
    setIntegral_congr_fun hm fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp only [Function.comp_apply, hω]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm, h i]

private lemma condExp_unifFin_comap_ae_eq {N : ℕ} [NeZero N] {ι : Type*} [Finite ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [DecidableEq ι]
    (K : Fin N → ι) (f : Fin N → ℝ) (g : ι → ℝ)
    (h : ∀ i : ι, (∑ ω : Fin N, if K ω = i then f ω else 0) =
      g i * (∑ ω : Fin N, if K ω = i then (1 : ℝ) else 0)) :
    (unifFin N)[f | MeasurableSpace.comap K inferInstance] =ᵐ[unifFin N] fun ω ↦ g (K ω) := by
  refine condExp_comap_ae_eq_of_fibers K f g fun i ↦ ?_
  rw [← integral_indicator MeasurableSet.of_discrete, integral_unifFin, unifFin_real_set]
  have hL : (∑ ω : Fin N, (K ⁻¹' {i}).indicator f ω) =
      ∑ ω : Fin N, if K ω = i then f ω else 0 :=
    Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : K ω = i <;> simp [hω]
  have hR : (∑ ω : Fin N, (K ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω) =
      ∑ ω : Fin N, if K ω = i then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : K ω = i <;> simp [hω]
  rw [hL, hR, h i]; ring

private lemma unifFin_cond_real_eq {N : ℕ} {s t : Set (Fin N)} :
    ((unifFin N)[|s]).real t = (unifFin N).real (s ∩ t) / (unifFin N).real s := by
  rw [measureReal_def, measureReal_def, measureReal_def,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, mul_comm, div_eq_mul_inv]

private lemma integral_cond_unifFin_set_eq {N : ℕ} [NeZero N] {s t : Set (Fin N)}
    (hs0 : unifFin N s ≠ 0) (f : Fin N → ℝ) :
    ∫ ω in t, f ω ∂(unifFin N)[|s] =
      (∑ ω : Fin N, (s ∩ t).indicator f ω) / (N : ℝ) / (unifFin N).real s := by
  have hs_pos : (unifFin N).real s ≠ 0 := (measureReal_ne_zero_iff).mpr hs0
  rw [← integral_indicator MeasurableSet.of_discrete, eq_div_iff hs_pos, mul_comm,
    measureReal_mul_integral_cond MeasurableSet.of_discrete hs0, integral_unifFin]
  congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hωs : ω ∈ s <;> by_cases hωt : ω ∈ t <;> simp [hωs, hωt]

private lemma condExp_cond_unifFin_comap_ae_eq {N : ℕ} [NeZero N] {s : Set (Fin N)}
    [DecidablePred (· ∈ s)] (hs0 : unifFin N s ≠ 0) {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] [DecidableEq ι] (K : Fin N → ι) (f : Fin N → ℝ) (g : ι → ℝ)
    (h : ∀ i : ι, (∑ ω : Fin N, if ω ∈ s ∧ K ω = i then f ω else 0) =
      g i * (∑ ω : Fin N, if ω ∈ s ∧ K ω = i then (1 : ℝ) else 0)) :
    (unifFin N)[|s][f | MeasurableSpace.comap K inferInstance] =ᵐ[(unifFin N)[|s]]
      fun ω ↦ g (K ω) := by
  have : IsProbabilityMeasure ((unifFin N)[|s]) := cond_isProbabilityMeasure hs0
  refine condExp_comap_ae_eq_of_fibers K f g fun i ↦ ?_
  have h1 : ∫ ω in K ⁻¹' {i}, f ω ∂(unifFin N)[|s] =
      (∑ ω : Fin N, if ω ∈ s ∧ K ω = i then f ω else 0) / (N : ℝ) / (unifFin N).real s := by
    rw [integral_cond_unifFin_set_eq hs0 f]
    congr 2; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hωs : ω ∈ s <;> by_cases hωi : K ω = i <;> simp [hωs, hωi]
  have h2 : ((unifFin N)[|s]).real (K ⁻¹' {i}) =
      (∑ ω : Fin N, if ω ∈ s ∧ K ω = i then (1 : ℝ) else 0) / (N : ℝ) / (unifFin N).real s := by
    rw [unifFin_cond_real_eq, unifFin_real_set]
    congr 2; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hωs : ω ∈ s <;> by_cases hωi : K ω = i <;> simp [hωs, hωi]
  rw [h1, h2, h i]; ring

private lemma setIntegral_ite_eq_unifFin {N : ℕ} [NeZero N] {ι β : Type*} [DecidableEq ι]
    [DecidableEq β] (K : Fin N → ι) (k : ι) (W : Fin N → β) (b : β) (r : ℝ)
    (h : (((List.finRange N).filter fun ω ↦ decide (K ω = k ∧ W ω = b)).length : ℝ) =
      r * (((List.finRange N).filter fun ω ↦ decide (K ω = k)).length : ℝ)) :
    ∫ ω in K ⁻¹' {k}, (if W ω = b then (1 : ℝ) else 0) ∂unifFin N =
      r * (unifFin N).real (K ⁻¹' {k}) := by
  rw [← integral_indicator MeasurableSet.of_discrete, integral_unifFin, unifFin_real_set]
  have hL : (∑ ω : Fin N, (K ⁻¹' {k}).indicator (fun ω' ↦ if W ω' = b then (1 : ℝ) else 0) ω) =
      ∑ ω : Fin N, if K ω = k ∧ W ω = b then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h1 : K ω = k
    · by_cases h2 : W ω = b <;> simp [h1, h2]
    · simp [h1]
  have hR : (∑ ω : Fin N, (K ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) ω) =
      ∑ ω : Fin N, if K ω = k then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h1 : K ω = k <;> simp [h1]
  rw [hL, hR, sum_ite_eq_filter_len, sum_ite_eq_filter_len, h]; ring

private lemma setIntegral_ite_eq_cond_unifFin {N : ℕ} [NeZero N] (S : Fin N → Bool)
    (hS0 : unifFin N {ω | S ω = true} ≠ 0) {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (K : Fin N → ι) (k : ι) (W : Fin N → β) (b : β) (r : ℝ)
    (h : (((List.finRange N).filter fun ω ↦ S ω && decide (K ω = k ∧ W ω = b)).length : ℝ) =
      r * (((List.finRange N).filter fun ω ↦ S ω && decide (K ω = k)).length : ℝ)) :
    ∫ ω in K ⁻¹' {k}, (if W ω = b then (1 : ℝ) else 0) ∂(unifFin N)[|{ω | S ω = true}] =
      r * ((unifFin N)[|{ω | S ω = true}]).real (K ⁻¹' {k}) := by
  rw [integral_cond_unifFin_set_eq hS0, unifFin_cond_real_eq]
  simp_rw [unifFin_real_set]
  have hL : (∑ ω : Fin N, ({ω | S ω = true} ∩ K ⁻¹' {k}).indicator
      (fun ω' ↦ if W ω' = b then (1 : ℝ) else 0) ω) =
      ∑ ω : Fin N, if S ω = true ∧ K ω = k ∧ W ω = b then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    cases h1 : S ω
    · simp [h1]
    · by_cases h2 : K ω = k
      · by_cases h3 : W ω = b <;> simp [h1, h2, h3]
      · simp [h1, h2]
  have hR : (∑ ω : Fin N, ({ω | S ω = true} ∩ K ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) ω) =
      ∑ ω : Fin N, if S ω = true ∧ K ω = k then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    cases h1 : S ω
    · simp [h1]
    · by_cases h2 : K ω = k <;> simp [h1, h2]
  rw [hL, hR, sum_ite_eq_filter_len, sum_ite_eq_filter_len]
  have hb : ∀ (s : Bool) (P : Prop) [Decidable P],
      (s && decide P) = decide (s = true ∧ P) := fun s P _ ↦ by
    cases s <;> by_cases hp : P <;> simp [hp]
  simp only [hb] at h
  rw [h]; ring

private lemma comap_sup_comap_eq {Ω α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (F : Ω → α) (G : Ω → γ) :
    MeasurableSpace.comap F inferInstance ⊔ MeasurableSpace.comap G inferInstance =
      MeasurableSpace.comap (fun ω ↦ (F ω, G ω)) inferInstance := by
  refine le_antisymm ?_ ?_
  · have hF : Measurable[MeasurableSpace.comap (fun ω ↦ (F ω, G ω)) inferInstance] F :=
      measurable_fst.comp (comap_measurable _)
    have hG : Measurable[MeasurableSpace.comap (fun ω ↦ (F ω, G ω)) inferInstance] G :=
      measurable_snd.comp (comap_measurable _)
    exact sup_le hF.comap_le hG.comap_le
  · exact Measurable.comap_le
      (((comap_measurable F).mono le_sup_left le_rfl).prodMk
        ((comap_measurable G).mono le_sup_right le_rfl))

private lemma condIndepFun_congr_left {Ω α β : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {m₁ m₂ : MeasurableSpace Ω} (heq : m₁ = m₂)
    {hm₁ : m₁ ≤ mΩ} {hm₂ : m₂ ≤ mΩ} {F : Ω → α} {W : Ω → β}
    (h : @CondIndepFun Ω m₂ mΩ _ hm₂ α β _ _ F W μ _) :
    @CondIndepFun Ω m₁ mΩ _ hm₁ α β _ _ F W μ _ := by
  subst heq; exact h

private lemma condIndepFun_congr_measure {Ω α β : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ μ₂ : Measure Ω} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (heq : μ₁ = μ₂)
    {m : MeasurableSpace Ω} {hm : m ≤ mΩ} {F : Ω → α} {W : Ω → β}
    (h : @CondIndepFun Ω m mΩ _ hm α β _ _ F W μ₂ _) :
    @CondIndepFun Ω m mΩ _ hm α β _ _ F W μ₁ _ := by
  subst heq; exact h

private lemma condExp_finsetSum_ae_eq {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} (m : MeasurableSpace Ω) (I : Finset β)
    (f : β → Ω → ℝ) (g : β → Ω → ℝ)
    (hf_int : ∀ b ∈ I, Integrable (f b) μ) (hf : ∀ b ∈ I, μ[f b | m] =ᵐ[μ] g b) :
    μ[∑ b ∈ I, f b | m] =ᵐ[μ] fun ω ↦ ∑ b ∈ I, g b ω := by
  refine (condExp_finsetSum hf_int _).trans ?_
  exact ((Filter.eventually_all_finset I).mpr hf).mono fun ω hω ↦ by
    simp only [Finset.sum_apply]; exact Finset.sum_congr rfl hω

private lemma condIndepFun_of_finite_fibers {Ω α β γ : Type*} [Finite Ω] [mΩ : MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [StandardBorelSpace Ω]
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite β] [MeasurableSpace β] [DecidableEq β]
    [Finite γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
    {μ : Measure Ω} [IsFiniteMeasure μ] (F : Ω → α) (G : Ω → γ) (W : Ω → β) (p : γ → β → ℝ)
    (hFG : ∀ (a : α) (g : γ) (b : β),
      ∫ ω in (fun ω ↦ (F ω, G ω)) ⁻¹' {(a, g)}, (if W ω = b then (1 : ℝ) else 0) ∂μ =
        p g b * μ.real ((fun ω ↦ (F ω, G ω)) ⁻¹' {(a, g)}))
    (hG : ∀ (g : γ) (b : β),
      ∫ ω in G ⁻¹' {g}, (if W ω = b then (1 : ℝ) else 0) ∂μ = p g b * μ.real (G ⁻¹' {g})) :
    CondIndepFun (MeasurableSpace.comap G inferInstance)
      (Measurable.of_discrete (f := G)).comap_le F W μ := by
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
    Measurable.of_discrete.comap_le Measurable.of_discrete.comap_le
    Measurable.of_discrete.comap_le ?_
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rintro _ ⟨s, _, rfl⟩
  let I : Finset β := Finset.univ.filter (· ∈ s)
  have hind_eq : (W ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) =
      ∑ b ∈ I, fun ω ↦ (if W ω = b then (1 : ℝ) else 0) := by
    ext ω; simp only [Finset.sum_apply, I]
    by_cases hω : W ω ∈ s <;> simp [hω]
  have h1_fib : ∀ b ∈ I, μ[fun ω ↦ if W ω = b then (1 : ℝ) else 0 |
      MeasurableSpace.comap (fun ω ↦ (F ω, G ω)) inferInstance] =ᵐ[μ] fun ω ↦ p (G ω) b :=
    fun b _ ↦ condExp_comap_ae_eq_of_fibers (fun ω' ↦ (F ω', G ω'))
      (fun ω' ↦ if W ω' = b then (1 : ℝ) else 0) (fun q : α × γ ↦ p q.2 b)
      (fun ⟨a, g⟩ ↦ by simpa using hFG a g b)
  have h2_fib : ∀ b ∈ I, μ[fun ω ↦ if W ω = b then (1 : ℝ) else 0 |
      MeasurableSpace.comap G inferInstance] =ᵐ[μ] fun ω ↦ p (G ω) b := fun b _ ↦
    condExp_comap_ae_eq_of_fibers G
      (fun ω' ↦ if W ω' = b then (1 : ℝ) else 0) (fun g : γ ↦ p g b)
      (fun g ↦ by simpa using hG g b)
  have h1 : μ[(W ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap F inferInstance ⊔ MeasurableSpace.comap G inferInstance] =ᵐ[μ]
      fun ω ↦ ∑ b ∈ I, p (G ω) b := by
    rw [hind_eq, comap_sup_comap_eq]
    exact condExp_finsetSum_ae_eq _ I _ _ (fun _ _ ↦ Integrable.of_finite) h1_fib
  have h2 : μ[(W ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap G inferInstance] =ᵐ[μ]
      fun ω ↦ ∑ b ∈ I, p (G ω) b := by
    rw [hind_eq]
    exact condExp_finsetSum_ae_eq _ I _ _ (fun _ _ ↦ Integrable.of_finite) h2_fib
  exact h1.trans h2.symm

private lemma condIndepFun_comp_of_finite_fibers {Ω α β γ δ : Type*} [Finite Ω]
    [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [StandardBorelSpace Ω]
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β] [DecidableEq β]
    [Finite γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
    [MeasurableSpace δ] {μ : Measure Ω} [IsFiniteMeasure μ]
    (F : Ω → α) (G : Ω → γ) (W : Ω → β) (φ : β → δ) (p : γ → β → ℝ)
    (hFG : ∀ (a : α) (g : γ) (b : β),
      ∫ ω in (fun ω ↦ (F ω, G ω)) ⁻¹' {(a, g)}, (if W ω = b then (1 : ℝ) else 0) ∂μ =
        p g b * μ.real ((fun ω ↦ (F ω, G ω)) ⁻¹' {(a, g)}))
    (hG : ∀ (g : γ) (b : β),
      ∫ ω in G ⁻¹' {g}, (if W ω = b then (1 : ℝ) else 0) ∂μ = p g b * μ.real (G ⁻¹' {g})) :
    CondIndepFun (MeasurableSpace.comap G inferInstance)
      (Measurable.of_discrete (f := G)).comap_le F (φ ∘ W) μ := by
  have hφ : Measurable φ := fun _ _ ↦ MeasurableSet.of_discrete
  have hle : MeasurableSpace.comap (φ ∘ W) inferInstance ≤
      MeasurableSpace.comap W inferInstance :=
    (hφ.comp (comap_measurable W)).comap_le
  exact condIndep_of_condIndep_of_le_right
    (condIndepFun_of_finite_fibers F G W p hFG hG) hle

private lemma condIndepFun_unifFin_comp {N : ℕ} [NeZero N] {α β γ δ : Type*}
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β] [DecidableEq β]
    [Finite γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [DecidableEq γ]
    [MeasurableSpace δ] (F : Fin N → α) (G : Fin N → γ)
    (W : Fin N → β) (φ : β → δ) (p : γ → β → ℝ)
    (hFG : ∀ (a : α) (g : γ) (b : β),
      (((List.finRange N).filter fun ω ↦ decide ((F ω = a ∧ G ω = g) ∧ W ω = b)).length : ℝ) =
        p g b * (((List.finRange N).filter fun ω ↦ decide (F ω = a ∧ G ω = g)).length : ℝ))
    (hG : ∀ (g : γ) (b : β),
      (((List.finRange N).filter fun ω ↦ decide (G ω = g ∧ W ω = b)).length : ℝ) =
        p g b * (((List.finRange N).filter fun ω ↦ decide (G ω = g)).length : ℝ)) :
    CondIndepFun (MeasurableSpace.comap G inferInstance)
      (Measurable.of_discrete (f := G)).comap_le F (φ ∘ W) (unifFin N) := by
  refine condIndepFun_comp_of_finite_fibers F G W φ p (fun a g b ↦ ?_) (fun g b ↦ ?_)
  · exact setIntegral_ite_eq_unifFin (fun ω ↦ (F ω, G ω)) (a, g) W b (p g b)
      (by simpa [Prod.ext_iff, and_assoc] using hFG a g b)
  · exact setIntegral_ite_eq_unifFin G g W b (p g b) (hG g b)

private lemma condIndepFun_cond_unifFin_comp {N : ℕ} [NeZero N] (S : Fin N → Bool)
    (hS0 : unifFin N {ω | S ω = true} ≠ 0) {α β γ δ : Type*}
    [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β] [DecidableEq β]
    [Finite γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [DecidableEq γ]
    [MeasurableSpace δ] (F : Fin N → α) (G : Fin N → γ)
    (W : Fin N → β) (φ : β → δ) (p : γ → β → ℝ)
    (hFG : ∀ (a : α) (g : γ) (b : β),
      (((List.finRange N).filter
          fun ω ↦ S ω && decide ((F ω = a ∧ G ω = g) ∧ W ω = b)).length : ℝ) =
        p g b * (((List.finRange N).filter
          fun ω ↦ S ω && decide (F ω = a ∧ G ω = g)).length : ℝ))
    (hG : ∀ (g : γ) (b : β),
      (((List.finRange N).filter fun ω ↦ S ω && decide (G ω = g ∧ W ω = b)).length : ℝ) =
        p g b * (((List.finRange N).filter fun ω ↦ S ω && decide (G ω = g)).length : ℝ)) :
    CondIndepFun (MeasurableSpace.comap G inferInstance)
      (Measurable.of_discrete (f := G)).comap_le F (φ ∘ W) (sampledMeasure (unifFin N) S) := by
  have : IsProbabilityMeasure ((unifFin N)[|{ω | S ω = true}]) := cond_isProbabilityMeasure hS0
  have : IsProbabilityMeasure (sampledMeasure (unifFin N) S) :=
    isProbabilityMeasure_sampledMeasure hS0
  refine condIndepFun_congr_measure (F := F) (W := φ ∘ W) (sampledMeasure_def (unifFin N) S) ?_
  refine condIndepFun_comp_of_finite_fibers F G W φ p (fun a g b ↦ ?_) (fun g b ↦ ?_)
  · exact setIntegral_ite_eq_cond_unifFin S hS0 (fun ω ↦ (F ω, G ω)) (a, g) W b (p g b)
      (by simpa [Prod.ext_iff, and_assoc] using hFG a g b)
  · exact setIntegral_ite_eq_cond_unifFin S hS0 G g W b (p g b) (hG g b)

/-- Verifies `IsSamplingProb` on `unifFin N` from fiber count ratios. -/
theorem isSamplingProb_unifFin {N : ℕ} [NeZero N] {𝒳 𝒜 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [DecidableEq 𝒳]
    [Finite 𝒜] [MeasurableSpace 𝒜] [DiscreteMeasurableSpace 𝒜] [DecidableEq 𝒜]
    (X : Fin N → 𝒳) (A : Fin N → 𝒜) (S : Fin N → Bool) (πS : 𝒳 → 𝒜 → ℝ)
    (h : ∀ x a,
      (((List.finRange N).filter fun ω ↦ decide ((X ω, A ω) = (x, a)) && S ω).length : ℝ) =
        πS x a * (((List.finRange N).filter fun ω ↦ decide ((X ω, A ω) = (x, a))).length : ℝ)) :
    IsSamplingProb (unifFin N) X A S πS := by
  refine isSamplingProb_iff.mpr ⟨Measurable.of_discrete, ?_⟩
  rw [sigmaXA_def]
  refine condExp_unifFin_comap_ae_eq (fun ω ↦ (X ω, A ω)) (fun ω ↦ boolInd (S ω))
    (fun q ↦ πS q.1 q.2) fun ⟨x, a⟩ ↦ ?_
  rw [sum_ite_boolInd_eq_filter_len, sum_ite_eq_filter_len]
  exact h x a

/-- Verifies `IsSampleAreaProb` on `unifFin N` from fiber count ratios. -/
theorem isSampleAreaProb_unifFin {N : ℕ} [NeZero N] {𝒳 𝒵 𝒜 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [DecidableEq 𝒳]
    [Finite 𝒵] [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵] [DecidableEq 𝒵]
    [DecidableEq 𝒜] (X : Fin N → 𝒳) (Z : Fin N → 𝒵) (A : Fin N → 𝒜) (S : Fin N → Bool)
    (hS0 : unifFin N {ω | S ω = true} ≠ 0) (πA₀ : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (h : ∀ j x z,
      (((List.finRange N).filter
          fun ω ↦ S ω && decide ((X ω, Z ω) = (x, z) ∧ A ω = j)).length : ℝ) =
        πA₀ j x z * (((List.finRange N).filter
          fun ω ↦ S ω && decide ((X ω, Z ω) = (x, z))).length : ℝ)) :
    IsSampleAreaProb (unifFin N) X Z A S πA₀ := by
  refine isSampleAreaProb_iff.mpr ⟨fun _ ↦ Measurable.of_discrete, fun j ↦ ?_⟩
  rw [sampledMeasure_def, sigmaXZ_def]
  refine condExp_cond_unifFin_comap_ae_eq hS0 (fun ω ↦ (X ω, Z ω))
    (fun ω ↦ areaInd j (A ω)) (fun q ↦ πA₀ j q.1 q.2) fun ⟨x, z⟩ ↦ ?_
  rw [sum_ite_areaInd_eq_filter_len, sum_ite_eq_filter_len]
  simpa [Bool.decide_eq_true, and_assoc] using h j x z

/-- Verifies `IsSamplePropensity` on `unifFin N` from fiber count ratios. -/
theorem isSamplePropensity_unifFin {N : ℕ} [NeZero N] {𝒳 𝒵 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [DecidableEq 𝒳]
    [Finite 𝒵] [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵] [DecidableEq 𝒵]
    (X : Fin N → 𝒳) (Z : Fin N → 𝒵) (T S : Fin N → Bool)
    (hS0 : unifFin N {ω | S ω = true} ≠ 0) (e₀ : 𝒳 → 𝒵 → ℝ)
    (h : ∀ x z,
      (((List.finRange N).filter
          fun ω ↦ S ω && decide ((X ω, Z ω) = (x, z)) && T ω).length : ℝ) =
        e₀ x z * (((List.finRange N).filter
          fun ω ↦ S ω && decide ((X ω, Z ω) = (x, z))).length : ℝ)) :
    IsSamplePropensity (unifFin N) X Z T S e₀ := by
  refine isSamplePropensity_iff.mpr ⟨Measurable.of_discrete, ?_⟩
  rw [sampledMeasure_def, sigmaXZ_def]
  refine condExp_cond_unifFin_comap_ae_eq hS0 (fun ω ↦ (X ω, Z ω))
    (fun ω ↦ boolInd (T ω)) (fun q ↦ e₀ q.1 q.2) fun ⟨x, z⟩ ↦ ?_
  rw [sum_ite_boolInd_eq_filter_len, sum_ite_eq_filter_len]
  simpa [Bool.decide_eq_true, Bool.and_assoc] using h x z

/-- Verifies `IsAreaSamplePropensity` on `unifFin N` from fiber count ratios. -/
theorem isAreaSamplePropensity_unifFin {N : ℕ} [NeZero N] {𝒳 𝒵 𝒜 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [DecidableEq 𝒳]
    [Finite 𝒵] [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵] [DecidableEq 𝒵]
    [DecidableEq 𝒜] (X : Fin N → 𝒳) (Z : Fin N → 𝒵) (A : Fin N → 𝒜) (T S : Fin N → Bool)
    (hSA0 : ∀ j, unifFin N {ω | S ω = true ∧ A ω = j} ≠ 0) (ej : 𝒜 → 𝒳 → 𝒵 → ℝ)
    (h : ∀ j x z,
      (((List.finRange N).filter
          fun ω ↦ S ω && decide (A ω = j ∧ (X ω, Z ω) = (x, z)) && T ω).length : ℝ) =
        ej j x z * (((List.finRange N).filter
          fun ω ↦ S ω && decide (A ω = j ∧ (X ω, Z ω) = (x, z))).length : ℝ)) :
    IsAreaSamplePropensity (unifFin N) X Z A T S ej := by
  refine isAreaSamplePropensity_iff.mpr ⟨fun _ ↦ Measurable.of_discrete, fun j ↦ ?_⟩
  rw [sigmaXZ_def]
  refine condExp_cond_unifFin_comap_ae_eq (hSA0 j) (fun ω ↦ (X ω, Z ω))
    (fun ω ↦ boolInd (T ω)) (fun q ↦ ej j q.1 q.2) fun ⟨x, z⟩ ↦ ?_
  rw [sum_ite_boolInd_eq_filter_len, sum_ite_eq_filter_len]
  simpa [Bool.decide_eq_true, Bool.and_assoc] using h j x z

/-- Verifies `IsOutcomeRegression` on `unifFin N` from fiber sums. -/
theorem isOutcomeRegression_unifFin {N : ℕ} [NeZero N] {𝒳 𝒵 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [DecidableEq 𝒳]
    [Finite 𝒵] [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵] [DecidableEq 𝒵]
    (X : Fin N → 𝒳) (Z : Fin N → 𝒵) (T S : Fin N → Bool) (Y : Bool → Fin N → ℝ)
    (hST0 : ∀ t, unifFin N {ω | S ω = true ∧ T ω = t} ≠ 0) (m₀ : Bool → 𝒳 → 𝒵 → ℝ)
    (h : ∀ t x z,
      (∑ ω : Fin N, if ω ∈ {ω | S ω = true ∧ T ω = t} ∧ (X ω, Z ω) = (x, z)
        then realizedOutcome T Y ω else 0) =
        m₀ t x z * (∑ ω : Fin N, if ω ∈ {ω | S ω = true ∧ T ω = t} ∧ (X ω, Z ω) = (x, z)
          then (1 : ℝ) else 0)) :
    IsOutcomeRegression (unifFin N) X Z T S (realizedOutcome T Y) m₀ := by
  refine isOutcomeRegression_iff.mpr ⟨fun _ ↦ Measurable.of_discrete, fun t ↦ ?_⟩
  rw [sigmaXZ_def]
  exact condExp_cond_unifFin_comap_ae_eq (hST0 t) (fun ω ↦ (X ω, Z ω))
    (realizedOutcome T Y) (fun q ↦ m₀ t q.1 q.2) (fun ⟨x, z⟩ ↦ h t x z)

/-- Verifies `(A1)` (`IsSamplingIgnorable`) on `unifFin N` via conditional factorization of a
finite summary statistic `W`. -/
theorem isSamplingIgnorable_unifFin {N : ℕ} [NeZero N] {𝒳 𝒵 𝒜 β : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [DecidableEq 𝒳]
    [MeasurableSpace 𝒵]
    [Finite 𝒜] [MeasurableSpace 𝒜] [DiscreteMeasurableSpace 𝒜] [DecidableEq 𝒜]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β] [DecidableEq β]
    (X : Fin N → 𝒳) (Z : Fin N → 𝒵) (A : Fin N → 𝒜) (T S : Fin N → Bool) (Y : Bool → Fin N → ℝ)
    (W : Fin N → β) (φ : β → ℝ × ℝ × Bool × 𝒵) (p : (𝒳 × 𝒜) → β → ℝ)
    (hφ : ∀ ω, φ (W ω) = (Y false ω, Y true ω, T ω, Z ω))
    (hFG : ∀ (s : Bool) (q : 𝒳 × 𝒜) (b : β),
      (((List.finRange N).filter
          fun ω ↦ (S ω == s) && decide ((X ω, A ω) = q ∧ W ω = b)).length : ℝ) =
        p q b * (((List.finRange N).filter
          fun ω ↦ (S ω == s) && decide ((X ω, A ω) = q)).length : ℝ))
    (hG : ∀ (q : 𝒳 × 𝒜) (b : β),
      (((List.finRange N).filter fun ω ↦ decide ((X ω, A ω) = q ∧ W ω = b)).length : ℝ) =
        p q b * (((List.finRange N).filter fun ω ↦ decide ((X ω, A ω) = q)).length : ℝ)) :
    IsSamplingIgnorable (unifFin N) X Z A T S Y
      Measurable.of_discrete Measurable.of_discrete := by
  refine isSamplingIgnorable_iff.mpr ?_
  have heq : (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) = φ ∘ W := funext fun ω ↦ (hφ ω).symm
  rw [heq]
  refine (condIndepFun_congr_left (sigmaXA_def X A)
    (condIndepFun_unifFin_comp S (fun ω ↦ (X ω, A ω)) W φ p ?_ hG)).symm
  intro s q b
  have hb : ∀ x y : Bool, decide (x = y) = (x == y) := fun x y ↦ by cases x <;> cases y <;> rfl
  simpa [Bool.decide_eq_true, hb, and_assoc] using hFG s q b

/-- Verifies `(A2)` (`IsSampleUnconfounded`) on `unifFin N` via conditional factorization of `W`. -/
theorem isSampleUnconfounded_unifFin {N : ℕ} [NeZero N] {𝒳 𝒵 β : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [DecidableEq 𝒳]
    [Finite 𝒵] [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵] [DecidableEq 𝒵]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β] [DecidableEq β]
    (X : Fin N → 𝒳) (Z : Fin N → 𝒵) (T S : Fin N → Bool) (Y : Bool → Fin N → ℝ)
    (hS0 : unifFin N {ω | S ω = true} ≠ 0)
    (W : Fin N → β) (φ : β → ℝ × ℝ) (p : (𝒳 × 𝒵) → β → ℝ)
    (hφ : ∀ ω, φ (W ω) = (Y false ω, Y true ω))
    (hFG : ∀ (t : Bool) (q : 𝒳 × 𝒵) (b : β),
      (((List.finRange N).filter
          fun ω ↦ S ω && (T ω == t) && decide ((X ω, Z ω) = q ∧ W ω = b)).length : ℝ) =
        p q b * (((List.finRange N).filter
          fun ω ↦ S ω && (T ω == t) && decide ((X ω, Z ω) = q)).length : ℝ))
    (hG : ∀ (q : 𝒳 × 𝒵) (b : β),
      (((List.finRange N).filter
          fun ω ↦ S ω && decide ((X ω, Z ω) = q ∧ W ω = b)).length : ℝ) =
        p q b * (((List.finRange N).filter
          fun ω ↦ S ω && decide ((X ω, Z ω) = q)).length : ℝ)) :
    IsSampleUnconfounded (unifFin N) X Z T S Y
      Measurable.of_discrete Measurable.of_discrete := by
  refine isSampleUnconfounded_iff.mpr (isUnconfounded_iff.mpr ?_)
  have : IsProbabilityMeasure (sampledMeasure (unifFin N) S) :=
    isProbabilityMeasure_sampledMeasure hS0
  have heq : (fun ω ↦ (Y false ω, Y true ω)) = φ ∘ W := funext fun ω ↦ (hφ ω).symm
  rw [heq]
  refine condIndepFun_congr_left (sigmaXZ_def X Z)
    (condIndepFun_cond_unifFin_comp S hS0 T (fun ω ↦ (X ω, Z ω)) W φ p ?_ hG)
  intro t q b
  have hb : ∀ x y : Bool, decide (x = y) = (x == y) := fun x y ↦ by cases x <;> cases y <;> rfl
  simpa [Bool.decide_eq_true, hb, Bool.and_assoc, and_assoc] using hFG t q b

/-- Verifies `(A4)` (`IsAreaIgnorable`) on `unifFin N` via conditional factorization of `W`. -/
theorem isAreaIgnorable_unifFin {N : ℕ} [NeZero N] {𝒳 𝒵 𝒜 β : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [DecidableEq 𝒳]
    [Finite 𝒵] [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵] [DecidableEq 𝒵]
    [Finite 𝒜] [MeasurableSpace 𝒜] [DiscreteMeasurableSpace 𝒜] [DecidableEq 𝒜]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β] [DecidableEq β]
    (X : Fin N → 𝒳) (Z : Fin N → 𝒵) (A : Fin N → 𝒜) (T S : Fin N → Bool) (Y : Bool → Fin N → ℝ)
    (hS0 : unifFin N {ω | S ω = true} ≠ 0)
    (W : Fin N → β) (φ : β → ℝ × ℝ × Bool) (p : (𝒳 × 𝒵) → β → ℝ)
    (hφ : ∀ ω, φ (W ω) = (Y false ω, Y true ω, T ω))
    (hFG : ∀ (a : 𝒜) (q : 𝒳 × 𝒵) (b : β),
      (((List.finRange N).filter
          fun ω ↦ S ω && decide (A ω = a ∧ (X ω, Z ω) = q ∧ W ω = b)).length : ℝ) =
        p q b * (((List.finRange N).filter
          fun ω ↦ S ω && decide (A ω = a ∧ (X ω, Z ω) = q)).length : ℝ))
    (hG : ∀ (q : 𝒳 × 𝒵) (b : β),
      (((List.finRange N).filter
          fun ω ↦ S ω && decide ((X ω, Z ω) = q ∧ W ω = b)).length : ℝ) =
        p q b * (((List.finRange N).filter
          fun ω ↦ S ω && decide ((X ω, Z ω) = q)).length : ℝ)) :
    IsAreaIgnorable (unifFin N) X Z A T S Y
      Measurable.of_discrete Measurable.of_discrete := by
  refine isAreaIgnorable_iff.mpr ?_
  have : IsProbabilityMeasure (sampledMeasure (unifFin N) S) :=
    isProbabilityMeasure_sampledMeasure hS0
  have heq : (fun ω ↦ (Y false ω, Y true ω, T ω)) = φ ∘ W := funext fun ω ↦ (hφ ω).symm
  rw [heq]
  refine (condIndepFun_congr_left (sigmaXZ_def X Z)
    (condIndepFun_cond_unifFin_comp S hS0 A (fun ω ↦ (X ω, Z ω)) W φ p ?_ hG)).symm
  intro a q b
  simpa [Bool.decide_eq_true, and_assoc] using hFG a q b

end FiniteProbabilityHelpers

end

end Papers.arxiv_2605_03285
