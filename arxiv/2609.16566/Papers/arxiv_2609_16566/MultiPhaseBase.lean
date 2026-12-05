module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.MomentStaircase
public import Papers.arxiv_2609_16566.PerturbationParams
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Multi-Phase Base Model, Catastrophe PGF Specialization, and Algebraic Staircase

This module formalizes §7.1 of `arXiv:2609.16566` under
standard Lean axioms:
1. **Shifted negative-binomial multi-phase base model**: defines `multiPhaseBaseLaw r pStep`, proves
   its equivalence with the `r`-fold convolution `multiPhaseIterConv r pStep` of `geom1Law pStep`
   and with the sum of `r` independent `geom1Law pStep` phase durations, computes its closed-form
   PGF, and derives its mean, variance, and squared coefficient of variation `(1 - pStep) / r < 1`.
2. **Catastrophe PGF specialization and algebraic staircase**: defines `mpSigma` and `mpRho`,
   specializes `memSuccessProb`, `memMean`, `memJet _ _ 1`, completion-time variance, and
   `memDrpDelta` to `multiPhaseBaseLaw r pStep`, and proves the rational closed form for every
   logarithmic derivative `(\log g)^{(k)}(1 - q)` (`k ≥ 1`).

## Main declarations

* `Papers.arxiv_2609_16566.multiPhaseBaseLaw`, `multiPhaseIterConv`,
  `multiPhaseBaseLaw_eq_multiPhaseIterConv`, `hasLaw_sum_multiPhaseBaseLaw`,
  `pgf_multiPhaseBaseLaw` — multi-phase base law, `r`-fold geometric convolution, and closed PGF.
* `Papers.arxiv_2609_16566.integral_multiPhaseBaseLaw`, `variance_multiPhaseBaseLaw`,
  `cvSq_multiPhaseBaseLaw`, `cvSq_multiPhaseBaseLaw_lt_one` — base moments and CV criterion.
* `Papers.arxiv_2609_16566.mpSigma`, `mpRho`, `memSuccessProb_multiPhaseBaseLaw`,
  `integral_memorylessCompletionLaw_multiPhaseBaseLaw`, `memJet_multiPhaseBaseLaw_one`,
  `variance_multiPhaseCompletionLaw`, `iteratedDeriv_log_pgf_multiPhaseBaseLaw`,
  `memDrpDelta_multiPhaseBaseLaw` — catastrophe specialization and algebraic log-derivative
  staircase.

## Source correspondence

* `arXiv:2609.16566`, §7.1 and §7.2 Remark 7.2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Multi-Phase Base Completion Law, Moments, and Closed-Form PGF -/

/-- Base completion law of an `r`-phase task with per-step phase completion probability `pStep`,
defined as the `r`-shifted negative-binomial law `(negativeBinomialMeasure r pStep).map (· + r)`. -/
def multiPhaseBaseLaw (r : ℕ) (pStep : ℝ) : Measure ℕ :=
  (negativeBinomialMeasure (r : ℝ) pStep).map (· + r)

/-- Unapplied defining equation for `multiPhaseBaseLaw`. -/
theorem multiPhaseBaseLaw_def :
    multiPhaseBaseLaw = fun (r : ℕ) (pStep : ℝ) ↦
      (negativeBinomialMeasure (r : ℝ) pStep).map (· + r) := by
  rfl

@[simp]
theorem multiPhaseBaseLaw_apply (r : ℕ) (pStep : ℝ) :
    multiPhaseBaseLaw r pStep = (negativeBinomialMeasure (r : ℝ) pStep).map (· + r) := by
  rfl

/-- Iterated `r`-fold convolution of the single-phase shifted geometric law `geom1Law pStep` on
`ℕ`. -/
def multiPhaseIterConv : ℕ → ℝ → Measure ℕ
  | 0, _ => Measure.dirac 0
  | r + 1, pStep => multiPhaseIterConv r pStep ∗ geom1Law pStep

/-- Recursive characterization for `multiPhaseIterConv` at `0`. -/
@[simp]
theorem multiPhaseIterConv_zero (pStep : ℝ) :
    multiPhaseIterConv 0 pStep = Measure.dirac 0 := by
  rfl

/-- Recursive characterization for `multiPhaseIterConv` at `r + 1`. -/
@[simp]
theorem multiPhaseIterConv_succ (r : ℕ) (pStep : ℝ) :
    multiPhaseIterConv (r + 1) pStep = multiPhaseIterConv r pStep ∗ geom1Law pStep := by
  rfl

/-- `multiPhaseBaseLaw r pStep` is a probability measure on `ℕ` for `pStep ∈ (0, 1)`. -/
theorem isProbabilityMeasure_multiPhaseBaseLaw (r : ℕ) {pStep : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (multiPhaseBaseLaw r pStep) := by
  let _ := isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg r) hp.1 hp.2.le
  exact ⟨by rw [multiPhaseBaseLaw_apply, Measure.map_apply .of_discrete MeasurableSet.univ]; simp⟩

/-- `multiPhaseBaseLaw r pStep` assigns zero mass to `0` whenever `1 ≤ r`. -/
theorem multiPhaseBaseLaw_zero {r : ℕ} (hr : 1 ≤ r) (pStep : ℝ) :
    multiPhaseBaseLaw r pStep {0} = 0 := by
  rw [multiPhaseBaseLaw_apply, Measure.map_apply .of_discrete (measurableSet_singleton 0)]
  have hempty : ((· + r : ℕ → ℕ) ⁻¹' ({0} : Set ℕ)) = ∅ := by
    ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    omega
  rw [hempty, measure_empty]

/-- At `r = 0` and `pStep ∈ (0, 1)`, `multiPhaseBaseLaw 0 pStep` is `Measure.dirac 0`. -/
theorem multiPhaseBaseLaw_zero_phases {pStep : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    multiPhaseBaseLaw 0 pStep = Measure.dirac 0 := by
  rw [multiPhaseBaseLaw_apply, Nat.cast_zero, negativeBinomialMeasure_zero hp.1 hp.2.le]; simp

/-- Closed-form probability-generating function of `geom1Law pStep` on `|(1 - pStep) * z| < 1`. -/
theorem pgf_geom1Law {pStep : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) {z : ℝ}
    (hz : |(1 - pStep) * z| < 1) :
    pgf id (geom1Law pStep) z = pStep * z / (1 - (1 - pStep) * z) := by
  let p_ui : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one pStep
  have hp_coe : (p_ui : ℝ) = pStep := by
    dsimp [p_ui]; rw [Set.coe_projIcc, min_eq_right hp.2.le, max_eq_right hp.1.le]
  have hp_ne : p_ui ≠ 0 := fun h0 ↦ hp.1.ne' (by rw [← hp_coe, h0]; rfl)
  have hz' : |(1 - (p_ui : ℝ)) * z| < 1 := by rwa [hp_coe]
  rw [geom1Law_apply_eq, pgf_def, integral_map .of_discrete .of_discrete]
  dsimp only [id_eq]
  simp_rw [pow_succ, integral_mul_const]
  have hpgf : (∫ a : ℕ, z ^ a ∂geometricMeasure p_ui) = pgf id (geometricMeasure p_ui) z := by
    rw [pgf_def]; rfl
  rw [hpgf, pgf_geometricMeasure hp_ne hz', hp_coe]; ring

/-- Closed-form probability-generating function of `multiPhaseBaseLaw r pStep` on
`|(1 - pStep) * z| < 1`. -/
theorem pgf_multiPhaseBaseLaw (r : ℕ) {pStep : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) {z : ℝ}
    (hz : |(1 - pStep) * z| < 1) :
    pgf id (multiPhaseBaseLaw r pStep) z = (pStep * z / (1 - (1 - pStep) * z)) ^ r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [multiPhaseBaseLaw_zero_phases hp, pgf_def]; simp
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    rw [multiPhaseBaseLaw_apply, pgf_def, integral_map .of_discrete .of_discrete]
    dsimp only [id_eq]
    simp_rw [pow_add, integral_mul_const]
    have hpgf : (∫ a : ℕ, z ^ a ∂negativeBinomialMeasure (r : ℝ) pStep) =
        pgf id (negativeBinomialMeasure (r : ℝ) pStep) z := by
      rw [pgf_def]; rfl
    rw [hpgf, pgf_negativeBinomialMeasure hr_pos hp.1 hp.2.le hz,
      show (pStep / (1 - (1 - pStep) * z)).rpow (r : ℝ) =
        (pStep / (1 - (1 - pStep) * z)) ^ r from Real.rpow_natCast _ r,
      ← mul_pow, div_mul_eq_mul_div]

private lemma isProbabilityMeasure_multiPhaseIterConv (r : ℕ) (pStep : ℝ) :
    IsProbabilityMeasure (multiPhaseIterConv r pStep) := by
  induction r with
  | zero => rw [multiPhaseIterConv_zero]; infer_instance
  | succ r ih =>
    let _ := ih; let _ := isProbabilityMeasure_geom1Law pStep
    rw [multiPhaseIterConv_succ, Measure.conv]
    exact ⟨by rw [Measure.map_apply (.of_discrete : Measurable fun p : ℕ × ℕ ↦ p.1 + p.2)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma abs_one_sub_mul_lt_one_of_abs_lt_one {pStep z : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hz : |z| < 1) : |(1 - pStep) * z| < 1 := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2.le)]
  have h1 : (1 - pStep) * |z| ≤ 1 * |z| :=
    mul_le_mul_of_nonneg_right (by linarith [hp.1]) (abs_nonneg z)
  linarith

/-- Equivalence of `multiPhaseBaseLaw r pStep` with the `r`-fold convolution
`multiPhaseIterConv r pStep` of `geom1Law pStep`. -/
theorem multiPhaseBaseLaw_eq_multiPhaseIterConv (r : ℕ) {pStep : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    multiPhaseBaseLaw r pStep = multiPhaseIterConv r pStep := by
  let _ := isProbabilityMeasure_multiPhaseBaseLaw r hp
  let _ := isProbabilityMeasure_multiPhaseIterConv r pStep
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz_abs : |z| < 1 := abs_lt.mpr hz
  have hdom := abs_one_sub_mul_lt_one_of_abs_lt_one hp hz_abs
  rw [pgf_multiPhaseBaseLaw r hp hdom]
  induction r with
  | zero => simp [pgf_def]
  | succ r ih =>
    let _ := isProbabilityMeasure_multiPhaseIterConv r pStep
    let _ := isProbabilityMeasure_geom1Law pStep
    rw [multiPhaseIterConv_succ, Measure.pgf_conv_of_abs_le_one _ _ hz_abs.le, ← ih,
      pgf_geom1Law hp hdom, pow_succ]

/-- Sum of `r` mutually independent random variables with law `geom1Law pStep` has law
`multiPhaseBaseLaw r pStep`. -/
theorem hasLaw_sum_multiPhaseBaseLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ} {pStep : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (geom1Law pStep) P) (r : ℕ) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range r, X i ω) (multiPhaseBaseLaw r pStep) P := by
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range r, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hlaw i).aemeasurable
  refine ⟨hsum_meas, ?_⟩
  let _ : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i ∈ Finset.range r, X i ω)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hsum_meas MeasurableSet.univ]; simp⟩
  let _ := isProbabilityMeasure_multiPhaseBaseLaw r hp
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz_abs : |z| < 1 := abs_lt.mpr hz
  have hdom := abs_one_sub_mul_lt_one_of_abs_lt_one hp hz_abs
  rw [pgf_map hsum_meas z, pgf_multiPhaseBaseLaw r hp hdom]
  have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range r, X i ω) = ∑ i ∈ Finset.range r, X i := by
    ext ω; simp
  rw [hsum_fn, TauCeti.Probability.iIndepFun.pgf_sum hindep (Finset.range r) z
    (fun i _ ↦ integrable_pow_of_abs_le_one (hlaw i).aemeasurable hz_abs.le)]
  have hfac : ∀ i ∈ Finset.range r, pgf (X i) P z = pStep * z / (1 - (1 - pStep) * z) :=
    fun i _ ↦ by rw [TauCeti.Probability.HasLaw.pgf_eq (hlaw i) z, pgf_geom1Law hp hdom]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

/-! ### Base Moments, Squared Coefficient of Variation, and PGF Specialization -/

private lemma map_cast_multiPhaseBaseLaw (r : ℕ) (pStep : ℝ) :
    (multiPhaseBaseLaw r pStep).map (Nat.cast : ℕ → ℝ) =
      ((negativeBinomialMeasure (r : ℝ) pStep).map (Nat.cast : ℕ → ℝ)).map
        (fun x : ℝ ↦ x + (r : ℝ)) := by
  rw [multiPhaseBaseLaw_apply, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext k; simp

/-- Mean of `multiPhaseBaseLaw r pStep`: `E[T₀] = r / pStep`. -/
theorem integral_multiPhaseBaseLaw (r : ℕ) {pStep : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t : ℕ, (t : ℝ) ∂(multiPhaseBaseLaw r pStep) = (r : ℝ) / pStep := by
  let _ := isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg r) hp.1 hp.2.le
  let ν := (negativeBinomialMeasure (r : ℝ) pStep).map (Nat.cast : ℕ → ℝ)
  let _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply .of_discrete MeasurableSet.univ]; simp⟩
  have hint_id : Integrable (id : ℝ → ℝ) ν :=
    (memLp_id_map_cast_negativeBinomialMeasure 1).integrable le_rfl
  rw [← integral_map (f := fun x : ℝ ↦ x) .of_discrete aestronglyMeasurable_id,
    map_cast_multiPhaseBaseLaw,
    integral_map (f := fun x : ℝ ↦ x) (by fun_prop) aestronglyMeasurable_id]
  change (∫ x : ℝ, (id x + (r : ℝ)) ∂ν) = (r : ℝ) / pStep
  rw [integral_add hint_id (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul]
  change (∫ x : ℝ, x ∂ν) + (r : ℝ) = (r : ℝ) / pStep
  rw [integral_id_map_cast_negativeBinomialMeasure (Nat.cast_nonneg r) hp.1 hp.2.le]
  have hp0 : pStep ≠ 0 := hp.1.ne'
  field_simp; ring

/-- Variance of `multiPhaseBaseLaw r pStep`: `Var(T₀) = r * (1 - pStep) / pStep ^ 2`. -/
theorem variance_multiPhaseBaseLaw (r : ℕ) {pStep : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    variance (fun t : ℕ ↦ (t : ℝ)) (multiPhaseBaseLaw r pStep) =
      (r : ℝ) * (1 - pStep) / pStep ^ 2 := by
  let _ := isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg r) hp.1 hp.2.le
  let ν := (negativeBinomialMeasure (r : ℝ) pStep).map (Nat.cast : ℕ → ℝ)
  let _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply .of_discrete MeasurableSet.univ]; simp⟩
  have hmem2 : MemLp (id : ℝ → ℝ) 2 ν := memLp_id_map_cast_negativeBinomialMeasure 2
  have hid : IdentDistrib (fun t : ℕ ↦ (t : ℝ)) (id : ℝ → ℝ)
      (multiPhaseBaseLaw r pStep) ((multiPhaseBaseLaw r pStep).map (Nat.cast : ℕ → ℝ)) :=
    ⟨Measurable.of_discrete.aemeasurable, aemeasurable_id, by rw [Measure.map_id]⟩
  have hid2 : IdentDistrib (id : ℝ → ℝ) (fun x : ℝ ↦ x + (r : ℝ))
      (ν.map (fun x : ℝ ↦ x + (r : ℝ))) ν :=
    ⟨aemeasurable_id, (by fun_prop : Measurable fun x : ℝ ↦ x + (r : ℝ)).aemeasurable, by simp⟩
  rw [hid.variance_eq, map_cast_multiPhaseBaseLaw, hid2.variance_eq]
  have hvar : variance (fun x : ℝ ↦ x + (r : ℝ)) ν = variance (id : ℝ → ℝ) ν :=
    variance_add_const hmem2.aestronglyMeasurable (r : ℝ)
  rw [hvar, variance_id_map_cast_negativeBinomialMeasure (Nat.cast_nonneg r) hp.1 hp.2.le]

/-- Squared coefficient of variation `Var(T₀) / E[T₀] ^ 2 = (1 - pStep) / r` for `1 ≤ r`
(`Remark 7.2`). -/
theorem cvSq_multiPhaseBaseLaw {r : ℕ} (hr : 1 ≤ r) {pStep : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    variance (fun t : ℕ ↦ (t : ℝ)) (multiPhaseBaseLaw r pStep) /
        (∫ t : ℕ, (t : ℝ) ∂(multiPhaseBaseLaw r pStep)) ^ 2 =
      (1 - pStep) / (r : ℝ) := by
  rw [variance_multiPhaseBaseLaw r hp, integral_multiPhaseBaseLaw r hp]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_ne : pStep ≠ 0 := hp.1.ne'
  field_simp

/-- By Remark 7.2, the squared coefficient of variation satisfies `CV² < 1`
for all `r ≥ 1` (in particular for `r ≥ 2`), so voluntary restart would be detrimental while
forced catastrophe remains fully operative. -/
theorem cvSq_multiPhaseBaseLaw_lt_one {r : ℕ} (hr : 1 ≤ r) {pStep : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) :
    variance (fun t : ℕ ↦ (t : ℝ)) (multiPhaseBaseLaw r pStep) /
        (∫ t : ℕ, (t : ℝ) ∂(multiPhaseBaseLaw r pStep)) ^ 2 < 1 := by
  rw [cvSq_multiPhaseBaseLaw hr hp, div_lt_one (Nat.cast_pos.mpr hr)]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith [hp.1]

/-- Denominator parameter `σ = 1 - (1 - pStep) * (1 - q)` in §7.1. -/
def mpSigma (pStep q : ℝ) : ℝ :=
  1 - (1 - pStep) * (1 - q)

/-- Unapplied defining equation for `mpSigma`. -/
theorem mpSigma_def :
    mpSigma = fun pStep q : ℝ ↦ 1 - (1 - pStep) * (1 - q) := by
  rfl

@[simp]
theorem mpSigma_apply (pStep q : ℝ) :
    mpSigma pStep q = 1 - (1 - pStep) * (1 - q) := by
  rfl

/-- Alternative form `σ = pStep + q * (1 - pStep)`. -/
theorem mpSigma_eq_add (pStep q : ℝ) : mpSigma pStep q = pStep + q * (1 - pStep) := by
  rw [mpSigma_apply]; ring

/-- For `pStep, q ∈ (0, 1)`, `mpSigma pStep q ∈ (0, 1)`. -/
theorem mpSigma_mem_Ioo {pStep q : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : mpSigma pStep q ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mpSigma_eq_add]
  exact ⟨by nlinarith [hp.1, hp.2, hq.1], by nlinarith [hp.1, hp.2, hq.1, hq.2]⟩

/-- Ratio parameter `ρ = pStep * (1 - q) / mpSigma pStep q` in §7.1. -/
def mpRho (pStep q : ℝ) : ℝ :=
  pStep * (1 - q) / mpSigma pStep q

/-- Unapplied defining equation for `mpRho`. -/
theorem mpRho_def :
    mpRho = fun pStep q : ℝ ↦ pStep * (1 - q) / mpSigma pStep q := by
  rfl

@[simp]
theorem mpRho_apply (pStep q : ℝ) :
    mpRho pStep q = pStep * (1 - q) / mpSigma pStep q := by
  rfl

/-- For `pStep, q ∈ (0, 1)`, `mpRho pStep q ∈ (0, 1)`. -/
theorem mpRho_mem_Ioo {pStep q : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : mpRho pStep q ∈ Set.Ioo (0 : ℝ) 1 := by
  have hσ := mpSigma_mem_Ioo hp hq
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  rw [mpRho_apply]
  refine ⟨div_pos (mul_pos hp.1 hs_pos) hσ.1, ?_⟩
  rw [div_lt_one hσ.1, mpSigma_eq_add]
  nlinarith [hq.1, hp.1, hp.2]

private lemma abs_one_sub_mul_one_sub_lt_one {pStep q : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : |(1 - pStep) * (1 - q)| < 1 := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2.le), abs_of_nonneg (sub_nonneg.mpr hq.2.le)]
  nlinarith [hp.1, hp.2, hq.1, hq.2]

/-- Single-attempt success probability for the multi-phase task:
`memSuccessProb (multiPhaseBaseLaw r pStep) q = mpRho pStep q ^ r`. -/
theorem memSuccessProb_multiPhaseBaseLaw (r : ℕ) {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memSuccessProb (multiPhaseBaseLaw r pStep) q = mpRho pStep q ^ r := by
  rw [memSuccessProb_apply, pgf_multiPhaseBaseLaw r hp (abs_one_sub_mul_one_sub_lt_one hp hq),
    mpRho_apply, mpSigma_apply]

/-- Expected completion time for the multi-phase task:
`E[T] = (1 - ρ ^ r) / (q * ρ ^ r)`. -/
theorem memMean_multiPhaseBaseLaw (r : ℕ) {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memMean (multiPhaseBaseLaw r pStep) q =
      (1 - mpRho pStep q ^ r) / (q * mpRho pStep q ^ r) := by
  rw [memMean_apply, memSuccessProb_multiPhaseBaseLaw r hp hq]

/-- Integral form of the expected completion time for the multi-phase task. -/
theorem integral_memorylessCompletionLaw_multiPhaseBaseLaw {r : ℕ} (hr : 1 ≤ r)
    {pStep q : ℝ} (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t : ℕ, (t : ℝ) ∂(memorylessCompletionLaw (multiPhaseBaseLaw r pStep) q) =
      (1 - mpRho pStep q ^ r) / (q * mpRho pStep q ^ r) := by
  let _ := isProbabilityMeasure_multiPhaseBaseLaw r hp
  rw [integral_memorylessCompletionLaw (multiPhaseBaseLaw_zero hr pStep) hq,
    memSuccessProb_multiPhaseBaseLaw r hp hq]

/-- First PGF derivative at `1 - q` for the multi-phase task:
`D₁ = g'(1 - q) = r * ρ ^ r / ((1 - q) * σ)`. -/
theorem memJet_multiPhaseBaseLaw_one (r : ℕ) {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memJet (multiPhaseBaseLaw r pStep) q 1 =
      (r : ℝ) * mpRho pStep q ^ r / ((1 - q) * mpSigma pStep q) := by
  have hσ := mpSigma_mem_Ioo hp hq
  have hρ := mpRho_mem_Ioo hp hq
  have hs_ne : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  have hσ_ne : mpSigma pStep q ≠ 0 := hσ.1.ne'
  let f : ℝ → ℝ := fun z ↦ pStep * z / (1 - (1 - pStep) * z)
  have hopen : IsOpen {z : ℝ | |(1 - pStep) * z| < 1} :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const
  have hev : pgf id (multiPhaseBaseLaw r pStep) =ᶠ[𝓝 (1 - q)] fun z ↦ f z ^ r := by
    filter_upwards [hopen.mem_nhds (abs_one_sub_mul_one_sub_lt_one hp hq)] with z hz
    exact pgf_multiPhaseBaseLaw r hp hz
  have hf_deriv : HasDerivAt f (pStep / mpSigma pStep q ^ 2) (1 - q) := by
    have hn : HasDerivAt (fun z : ℝ ↦ pStep * z) pStep (1 - q) := by
      simpa using (hasDerivAt_id (1 - q)).const_mul pStep
    have hd : HasDerivAt (fun z : ℝ ↦ 1 - (1 - pStep) * z) (-(1 - pStep)) (1 - q) := by
      simpa using ((hasDerivAt_id (1 - q)).const_mul (1 - pStep)).const_sub 1
    convert hn.div hd (by simpa [mpSigma_apply] using hσ_ne) using 1
    rw [mpSigma_apply]; field_simp; ring
  have hpow_deriv : HasDerivAt (fun z : ℝ ↦ f z ^ r)
      ((r : ℝ) * f (1 - q) ^ (r - 1) * (pStep / mpSigma pStep q ^ 2)) (1 - q) :=
    hf_deriv.pow r
  rw [memJet_apply, iteratedDeriv_one, hev.deriv_eq, hpow_deriv.deriv]
  have hf_val : f (1 - q) = mpRho pStep q := by dsimp [f]; rw [mpRho_apply, mpSigma_apply]
  rw [hf_val]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    subst hm
    simp only [Nat.succ_sub_one]
    rw [pow_succ _ m, mpRho_apply]
    field_simp [hs_ne, hσ_ne, hρ.1.ne']

/-- Completion-time variance of the multi-phase task under memoryless catastrophe, depending
only on `ρ ^ r` and `D₁` and never on `D₂`. -/
theorem variance_multiPhaseCompletionLaw {r : ℕ} (hr : 1 ≤ r) {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    variance (fun n : ℕ ↦ (n : ℝ)) (memorylessCompletionLaw (multiPhaseBaseLaw r pStep) q) =
      ((1 - mpRho pStep q ^ r) * (1 + mpRho pStep q ^ r * (1 - q)) -
        2 * q * (1 - q) * ((r : ℝ) * mpRho pStep q ^ r / ((1 - q) * mpSigma pStep q))) /
      ((mpRho pStep q ^ r) ^ 2 * q ^ 2) := by
  let _ := isProbabilityMeasure_multiPhaseBaseLaw r hp
  rw [variance_memorylessCompletionLaw (multiPhaseBaseLaw_zero hr pStep) hq,
    memSuccessProb_multiPhaseBaseLaw r hp hq, memJet_multiPhaseBaseLaw_one r hp hq]

/-! ### Algebraic Logarithmic-Derivative Staircase -/

private lemma iteratedDeriv_log_self :
    ∀ k : ℕ, 1 ≤ k → ∀ z : ℝ, z ≠ 0 →
      iteratedDeriv k Real.log z = (-1 : ℝ) ^ (k - 1) * (k - 1).factorial / z ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro z hz
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [iteratedDeriv_one, Real.deriv_log z]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hev : iteratedDeriv k Real.log =ᶠ[𝓝 z]
          fun u : ℝ ↦ (-1 : ℝ) ^ (k - 1) * (k - 1).factorial / u ^ k :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) (fun u hu ↦ ih hk1 u hu)
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hd_inv : HasDerivAt (fun u : ℝ ↦ (u ^ k)⁻¹)
          (-((k : ℝ) * z ^ (k - 1)) / (z ^ k) ^ 2) z :=
        (hasDerivAt_pow k z).inv (pow_ne_zero k hz)
      have hd_full : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ (k - 1) * (k - 1).factorial / u ^ k)
          ((-1 : ℝ) ^ (k - 1) * (k - 1).factorial *
            (-((k : ℝ) * z ^ (k - 1)) / (z ^ k) ^ 2)) z := by
        simpa only [div_eq_mul_inv] using
          hd_inv.const_mul ((-1 : ℝ) ^ (k - 1) * (k - 1).factorial)
      rw [hd_full.deriv]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [pow_succ (-1 : ℝ) m, show m.succ = m + 1 from rfl]
      field_simp [hz]
      rw [show z ^ (m + 1 + 1) = z ^ 2 * z ^ m from by ring,
        show (z ^ (m + 1)) ^ 2 = z ^ 2 * z ^ (m * 2) from by
          rw [← pow_mul, show (m + 1) * 2 = 2 + m * 2 by ring, pow_add]]
      have hz2 : z ^ m * z ^ m = z ^ (m * 2) := by rw [← pow_add, mul_two]
      rw [show -(↑(m + 1) * z ^ m * (z ^ 2 * z ^ m)) =
          -(↑(m + 1) * z ^ 2 * (z ^ m * z ^ m)) by ring, hz2]
      push_cast; ring

private lemma iteratedDeriv_neg_log_one_sub_mul (a : ℝ) :
    ∀ k : ℕ, 1 ≤ k → ∀ z : ℝ, 1 - a * z ≠ 0 →
      iteratedDeriv k (fun u : ℝ ↦ -Real.log (1 - a * u)) z =
        (k - 1).factorial * a ^ k / (1 - a * z) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro z hz
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Nat.zero_add, iteratedDeriv_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
        one_mul, pow_one, pow_one]
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - a * u) (-a) z := by
        simpa using ((hasDerivAt_id z).const_mul a).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - a * u)) (-(-a / (1 - a * z))) z :=
        (h1.log hz).neg
      simpa [neg_div, neg_neg] using h2.deriv
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hopen : IsOpen {u : ℝ | 1 - a * u ≠ 0} :=
        isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
      have hev : iteratedDeriv k (fun u : ℝ ↦ -Real.log (1 - a * u)) =ᶠ[𝓝 z]
          fun u : ℝ ↦ (k - 1).factorial * a ^ k / (1 - a * u) ^ k :=
        Filter.eventually_of_mem (hopen.mem_nhds hz) (fun u hu ↦ ih hk1 u hu)
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hd_den : HasDerivAt (fun u : ℝ ↦ (1 - a * u) ^ k)
          ((k : ℝ) * (1 - a * z) ^ (k - 1) * (-a)) z :=
        (by simpa using ((hasDerivAt_id z).const_mul a).const_sub 1 :
          HasDerivAt (fun u : ℝ ↦ 1 - a * u) (-a) z).pow k
      have hd_inv : HasDerivAt (fun u : ℝ ↦ ((1 - a * u) ^ k)⁻¹)
          (-((k : ℝ) * (1 - a * z) ^ (k - 1) * (-a)) / ((1 - a * z) ^ k) ^ 2) z :=
        hd_den.inv (pow_ne_zero k hz)
      have hd_full : HasDerivAt (fun u : ℝ ↦ (k - 1).factorial * a ^ k / (1 - a * u) ^ k)
          (((k - 1).factorial : ℝ) * a ^ k *
            (-((k : ℝ) * (1 - a * z) ^ (k - 1) * (-a)) / ((1 - a * z) ^ k) ^ 2)) z := by
        simpa only [div_eq_mul_inv] using hd_inv.const_mul (((k - 1).factorial : ℝ) * a ^ k)
      rw [hd_full.deriv]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [show m.succ = m + 1 from rfl]
      field_simp [hz]
      rw [show (1 - a * z) ^ (m + 1 + 1) = (1 - a * z) ^ 2 * (1 - a * z) ^ m from by ring,
        show ((1 - a * z) ^ (m + 1)) ^ 2 = (1 - a * z) ^ 2 * (1 - a * z) ^ (m * 2) from by
          rw [← pow_mul, show (m + 1) * 2 = 2 + m * 2 by ring, pow_add]]
      have hpow2 : (1 - a * z) ^ m * (1 - a * z) ^ m = (1 - a * z) ^ (m * 2) := by
        rw [← pow_add, mul_two]
      have hapow : a ^ (m + 1 + 1) = a ^ (m + 1) * a := by rw [pow_succ]
      rw [hapow, ← hpow2]
      push_cast; ring

/-- Logarithmic-derivative staircase formula:
for every `k ≥ 1`, the `k`-th derivative of `z ↦ Real.log (pgf id (multiPhaseBaseLaw r pStep) z)`
at `s = 1 - q` is the rational function
`r * (k - 1)! * ((-1) ^ (k - 1) / (1 - q) ^ k + (1 - pStep) ^ k / mpSigma pStep q ^ k)`. -/
theorem iteratedDeriv_log_pgf_multiPhaseBaseLaw (r : ℕ) {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun z ↦ Real.log (pgf id (multiPhaseBaseLaw r pStep) z)) (1 - q) =
      (r : ℝ) * ((k - 1).factorial : ℝ) *
        ((-1 : ℝ) ^ (k - 1) / (1 - q) ^ k + (1 - pStep) ^ k / mpSigma pStep q ^ k) := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hσ := mpSigma_mem_Ioo hp hq
  let U : Set ℝ := {z : ℝ | |(1 - pStep) * z| < 1 ∧ 0 < z}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const).inter
      (isOpen_lt continuous_const continuous_id)
  have hev : (fun z ↦ Real.log (pgf id (multiPhaseBaseLaw r pStep) z)) =ᶠ[𝓝 (1 - q)]
      fun z ↦ (r : ℝ) * ((Real.log pStep + Real.log z) + -Real.log (1 - (1 - pStep) * z)) := by
    filter_upwards [hU_open.mem_nhds ⟨abs_one_sub_mul_one_sub_lt_one hp hq, hs_pos⟩] with
      z ⟨hz_abs, hz_pos⟩
    have hden_pos : 0 < 1 - (1 - pStep) * z :=
      sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hz_abs)
    rw [pgf_multiPhaseBaseLaw r hp hz_abs, Real.log_pow,
      Real.log_div (mul_pos hp.1 hz_pos).ne' hden_pos.ne',
      Real.log_mul hp.1.ne' hz_pos.ne']
    ring
  rw [hev.iteratedDeriv_eq]
  have hcd_const : ContDiffAt ℝ k (fun _ : ℝ ↦ Real.log pStep) (1 - q) := contDiffAt_const
  have hcd_log : ContDiffAt ℝ k Real.log (1 - q) := Real.contDiffAt_log.mpr hs_pos.ne'
  have hcd_neglog : ContDiffAt ℝ k (fun z : ℝ ↦ -Real.log (1 - (1 - pStep) * z)) (1 - q) := by
    have h1 : ContDiffAt ℝ k (fun z : ℝ ↦ 1 - (1 - pStep) * z) (1 - q) :=
      contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    have h2 : ContDiffAt ℝ k Real.log (1 - (1 - pStep) * (1 - q)) :=
      Real.contDiffAt_log.mpr (by simpa [mpSigma_apply] using hσ.1.ne')
    exact (h2.comp (1 - q) h1).neg
  have hcd_add : ContDiffAt ℝ k (fun z : ℝ ↦ Real.log pStep + Real.log z) (1 - q) :=
    hcd_const.add hcd_log
  change iteratedDeriv k
      ((r : ℝ) • fun z : ℝ ↦ (Real.log pStep + Real.log z) + -Real.log (1 - (1 - pStep) * z))
      (1 - q) = _
  have hadd1 : (fun x : ℝ ↦ Real.log pStep + Real.log x + -Real.log (1 - (1 - pStep) * x)) =
      (fun z ↦ Real.log pStep + Real.log z) + (fun z ↦ -Real.log (1 - (1 - pStep) * z)) := rfl
  have hadd2 : (fun z : ℝ ↦ Real.log pStep + Real.log z) =
      (fun _ : ℝ ↦ Real.log pStep) + Real.log := rfl
  rw [iteratedDeriv_const_smul (hcd_add.add hcd_neglog), smul_eq_mul, hadd1,
    iteratedDeriv_add hcd_add hcd_neglog, hadd2, iteratedDeriv_add hcd_const hcd_log,
    iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add,
    iteratedDeriv_log_self k hk (1 - q) hs_pos.ne',
    iteratedDeriv_neg_log_one_sub_mul (1 - pStep) k hk (1 - q)
      (by simpa [mpSigma_apply] using hσ.1.ne'), mpSigma_apply]
  ring

/-- Derivative reduction cancellation (`Remark 7.1`): for `k ≥ 2`,
`memDrpDelta (multiPhaseBaseLaw r pStep) q k = -k * (1 - q) ^ (k - 1) * D_{k - 1}`, depending
only on `D_{k - 1}` and canceling `D_k` identically. -/
theorem memDrpDelta_multiPhaseBaseLaw (r : ℕ) {pStep q : ℝ}
    (hp : pStep ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 2 ≤ k) :
    memDrpDelta (multiPhaseBaseLaw r pStep) q k =
      -(k : ℝ) * (1 - q) ^ (k - 1) * memJet (multiPhaseBaseLaw r pStep) q (k - 1) := by
  let _ := isProbabilityMeasure_multiPhaseBaseLaw r hp
  exact memDrpDelta_of_two_le (multiPhaseBaseLaw r pStep) hq hk

end Papers.arxiv_2609_16566
