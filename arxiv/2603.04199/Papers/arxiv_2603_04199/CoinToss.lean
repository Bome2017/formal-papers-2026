module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Bell, Timothy Johnston, Antoine
   Luciano, Christian P Robert, "Bayesian Adversarial Privacy", arXiv:2603.04199 (v2),
   https://arxiv.org/abs/2603.04199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04199.Framework
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Posterior

/-!
# Bayesian Adversarial Privacy: Coin-Toss Example and Randomised Response

This module formalizes Sections 4.1–4.2 (and §4 introduction) of `arXiv:2603.04199v2`
(`sections/coin_toss_v6.tex:1-75`) under standard Lean axioms: the two-coin model, full release
(§4.1), null release (§4.1), and the randomised response family $q^{(\omega)}$ (§4.2), including
the extended $[0, 1]$ Bayes-optimal decision rules for $\omega \in [0, 1]$ and closed-form risks.

## Main declarations

- `Papers.arxiv_2603_04199.coinPrior`, `Papers.arxiv_2603_04199.coinLikelihood`,
  `Papers.arxiv_2603_04199.coinBobLoss`, `Papers.arxiv_2603_04199.coinEveLoss`,
  `Papers.arxiv_2603_04199.coinLikelihood_comp_coinPrior`: two-coin statistical model and
  marginal predictive distribution $(3/4, 1/4)$.
- `Papers.arxiv_2603_04199.bobBayesRiskReal_coin_full`,
  `Papers.arxiv_2603_04199.eveBayesRiskReal_coin_full`,
  `Papers.arxiv_2603_04199.aliceBayesRiskReal_coin_full`: §4.1 full-release Bayes optimality and
  risks ($R_B = 1/4$, $R_E = 0$, $R_A = 1/4$).
- `Papers.arxiv_2603_04199.bobBayesRiskReal_coin_null`,
  `Papers.arxiv_2603_04199.eveBayesRiskReal_coin_null`,
  `Papers.arxiv_2603_04199.aliceBayesRiskReal_coin_null`,
  `Papers.arxiv_2603_04199.calibrationLambda_coin`: §4.1 null-release Bayes optimality, risks
  ($R_B = 1/2$, $R_E = 3/4$, $R_A = 1/2 - 3\lambda/4$), and indifference $\lambda = 1/3$.
- `Papers.arxiv_2603_04199.coinRandKernel`, `Papers.arxiv_2603_04199.coinRandKernel_one_sub`,
  `Papers.arxiv_2603_04199.aliceBayesRiskReal_coinRand_symm`: §4.2 randomised response channel,
  endpoint reductions ($\omega \in \{0, 1/2, 1\}$), and $\omega \leftrightarrow 1 - \omega$
  symmetry.
- `Papers.arxiv_2603_04199.isArgminEstimator_coinRandBobRule`,
  `Papers.arxiv_2603_04199.isArgminEstimator_coinRandEveRule`: Bayes-optimality proofs of
  `coinRandBobRule` and `coinRandEveRule` (matching `\eqref{equ-coin-toss-bob-decision}` and
  `\eqref{equ-coin-toss-eve-decision}` on $[0, 1/2]$ and extending by symmetry to $[0, 1]$).
- `Papers.arxiv_2603_04199.bobBayesRiskReal_coinRand`,
  `Papers.arxiv_2603_04199.eveBayesRiskReal_coinRand`,
  `Papers.arxiv_2603_04199.aliceBayesRiskReal_coinRand`,
  `Papers.arxiv_2603_04199.coinRandMinRisk_le_aliceBayesRiskReal`,
  `Papers.arxiv_2603_04199.aliceBayesRiskReal_coinRand_calibrated_strict_dominance`: closed-form
  risks, regime-by-regime optimal $\omega^\star(\lambda)$, and strict dominance at $\lambda = 1/3$.

## Source correspondence

- `sections/coin_toss_v6.tex:1-15`: `coinParamVal`, `coinPrior`, `coinLikelihood`, `coinBobLoss`,
  `coinEveLoss`, `coinLikelihood_comp_coinPrior`.
- `sections/coin_toss_v6.tex:16-24` (§4.1 Full): `dataPosterior_coin_full`,
  `paramPosterior_coin_full_false`, `paramPosterior_coin_full_true`,
  `isArgminEstimator_coinEve_full`, `isArgminEstimator_coinBob_full`, `alicePointLoss_coin_full`,
  `bobBayesRiskReal_coin_full`, `eveBayesRiskReal_coin_full`, `aliceBayesRiskReal_coin_full`.
- `sections/coin_toss_v6.tex:25-30` (§4.1 Null): `paramPosterior_coin_null`,
  `dataPosterior_coin_null`,
  `isArgminEstimator_coinBob_null_const`, `isBayesEstimator_coinBob_null_uniform`,
  `isArgminEstimator_coinEve_null`, `bobBayesRiskReal_coin_null`, `eveBayesRiskReal_coin_null`,
  `aliceBayesRiskReal_coin_null`, `calibrationLambda_coin`.
- `sections/coin_toss_v6.tex:31-75` (§4.2 Randomised Response): `coinRandKernel`,
  `coinRandKernel_zero`, `coinRandKernel_one`, `coinRandKernel_half`, `coinRandKernel_one_sub`,
  `isArgminEstimator_coinRandBobRule`, `isArgminEstimator_coinRandEveRule`,
  `bobBayesRiskReal_coinRand`, `eveBayesRiskReal_coinRand`, `aliceBayesRiskReal_coinRand`,
  `coinRandMinRisk_le_aliceBayesRiskReal`, `aliceBayesRiskReal_coinRand_eq_min_iff_of_lt`,
  `aliceBayesRiskReal_coinRand_eq_min_iff_of_eq`, `aliceBayesRiskReal_coinRand_eq_min_iff_of_gt`,
  `aliceBayesRiskReal_coinRand_calibrated_strict_dominance`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2603_04199

/-! ### Private Measure, Posterior, and Bayes-Optimality Helpers -/

section PrivateHelpers

private lemma bool_measure_apply (μ : Measure Bool) (s : Set Bool) :
    μ s = s.indicator (fun _ ↦ 1) false * μ {false} +
      s.indicator (fun _ ↦ 1) true * μ {true} := by
  have h : μ s = ∫⁻ x, s.indicator (fun _ ↦ 1) x ∂μ := by
    rw [lintegral_indicator MeasurableSet.of_discrete, setLIntegral_one]
  rw [h, lintegral_fintype, Fintype.sum_bool, add_comm]

private lemma bool_measure_ext_singleton {μ ν : Measure Bool}
    (h0 : μ {false} = ν {false}) (h1 : μ {true} = ν {true}) : μ = ν :=
  Measure.ext fun s _ ↦ by rw [bool_measure_apply μ s, bool_measure_apply ν s, h0, h1]

private lemma bool_indicator_mul {α : Type*} (u : Set α) (f : α → ℝ≥0∞) (x : α) :
    u.indicator f x = u.indicator (fun _ ↦ 1) x * f x := by
  classical by_cases hx : x ∈ u <;> simp [hx]

private lemma bool_ae_eq_eval {α : Type*} {μ : Measure Bool} {f g : Bool → α}
    (hae : f =ᵐ[μ] g) {b : Bool} (hb : μ {b} ≠ 0) : f b = g b := by
  by_contra hne
  exact hb (measure_mono_null (fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst hy; exact hne) hae)

private lemma unit_ae_eq_eval {α : Type*} {μ : Measure Unit} [IsProbabilityMeasure μ]
    {f g : Unit → α} (hae : f =ᵐ[μ] g) : f () = g () := by
  by_contra hne
  have hpos : μ {()} ≠ 0 := by
    have hu : ({()} : Set Unit) = Set.univ := Set.eq_univ_of_forall fun u ↦ by cases u; rfl
    rw [hu, measure_univ]; exact one_ne_zero
  exact hpos (measure_mono_null (fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst hy; exact hne) hae)

private lemma bool_posterior_singleton {κ η : Kernel Bool Bool}
    [IsMarkovKernel κ] [IsMarkovKernel η] (π : Measure Bool) [IsProbabilityMeasure π]
    (hsingle : ∀ a b : Bool, (κ ∘ₘ π) {a} * η a {b} = π {b} * κ b {a}) :
    η =ᵐ[κ ∘ₘ π] κ†π := by
  refine ae_eq_posterior_of_compProd_eq (Measure.ext_prod fun {s t} hs ht ↦ ?_)
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
    Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs]
  have h1 : (∫⁻ a in s, η a t ∂(κ ∘ₘ π)) =
      s.indicator (fun _ ↦ 1) false * (κ ∘ₘ π) {false} * η false t +
        s.indicator (fun _ ↦ 1) true * (κ ∘ₘ π) {true} * η true t := by
    rw [← lintegral_indicator hs, lintegral_fintype, Fintype.sum_bool, add_comm,
      bool_indicator_mul s _ false, bool_indicator_mul s _ true]; ring
  have h2 : (∫⁻ b in t, κ b s ∂π) =
      t.indicator (fun _ ↦ 1) false * π {false} * κ false s +
        t.indicator (fun _ ↦ 1) true * π {true} * κ true s := by
    rw [← lintegral_indicator ht, lintegral_fintype, Fintype.sum_bool, add_comm,
      bool_indicator_mul t _ false, bool_indicator_mul t _ true]; ring
  rw [h1, h2]
  simp_rw [bool_measure_apply (η _) t, bool_measure_apply (κ _) s, mul_add]
  have h00 := hsingle false false; have h01 := hsingle false true
  have h10 := hsingle true false; have h11 := hsingle true true
  calc _ = (s.indicator (fun _ ↦ 1) false * t.indicator (fun _ ↦ 1) false) *
        ((κ ∘ₘ π) {false} * η false {false}) +
      (s.indicator (fun _ ↦ 1) false * t.indicator (fun _ ↦ 1) true) *
        ((κ ∘ₘ π) {false} * η false {true}) +
      (s.indicator (fun _ ↦ 1) true * t.indicator (fun _ ↦ 1) false) *
        ((κ ∘ₘ π) {true} * η true {false}) +
      (s.indicator (fun _ ↦ 1) true * t.indicator (fun _ ↦ 1) true) *
        ((κ ∘ₘ π) {true} * η true {true}) := by ring
    _ = _ := by rw [h00, h01, h10, h11]; ring

private lemma posterior_unit_eq (κ : Kernel Bool Unit) [IsMarkovKernel κ]
    (μ : Measure Bool) [IsProbabilityMeasure μ] : (κ†μ) () = μ := by
  have hκ : ∀ x : Bool, κ x = Measure.dirac () := fun x ↦ Measure.ext fun s _ ↦ by
    by_cases h : () ∈ s
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun u ↦ by cases u; exact h
      rw [hs, measure_univ, measure_univ]
    · have hs : s = ∅ := Set.eq_empty_of_forall_notMem fun u hu ↦ by cases u; exact h hu
      rw [hs, measure_empty, measure_empty]
  have hcomp : κ ∘ₘ μ = Measure.dirac () := Measure.ext fun s hs ↦ by
    rw [Measure.bind_apply hs κ.aemeasurable]
    simp_rw [hκ]; rw [lintegral_const, measure_univ, mul_one]
  have hae : Kernel.const Unit μ =ᵐ[κ ∘ₘ μ] κ†μ := by
    refine ae_eq_posterior_of_compProd_eq (Measure.ext_prod fun {s t} hs ht ↦ ?_)
    rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
      Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs, hcomp]
    simp_rw [Kernel.const_apply, hκ]; rw [setLIntegral_const, setLIntegral_const]; ring
  exact (unit_ae_eq_eval hae).symm

private lemma bernoulliBool_apply_true (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide),
    ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl

private lemma bernoulliBool_apply_false (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by decide) rfl,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]; rfl

private lemma bernoulliBool_swap (p : unitInterval) :
    bernoulliMeasure false true p =
      bernoulliMeasure true false ⟨1 - (p : ℝ), sub_nonneg.mpr p.2.2, sub_le_self 1 p.2.1⟩ := by
  refine bool_measure_ext_singleton ?_ ?_
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton false) rfl (by decide),
      bernoulliBool_apply_false]
    simp only [sub_sub_cancel]; rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton true) (by decide) rfl,
      bernoulliBool_apply_true, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]; rfl

private lemma bool_comp_apply_singleton (κ : Kernel Bool Bool) (π : Measure Bool) (a : Bool) :
    (κ ∘ₘ π) {a} = π {false} * κ false {a} + π {true} * κ true {a} := by
  rw [Measure.bind_apply (measurableSet_singleton a) κ.aemeasurable,
    lintegral_fintype, Fintype.sum_bool, add_comm]; ring

private lemma ofReal_integral_bool (μ : Measure Bool) [IsProbabilityMeasure μ]
    {f : Bool → ℝ} (hf : ∀ θ, 0 ≤ f θ) :
    ∫⁻ θ, ENNReal.ofReal (f θ) ∂μ = ENNReal.ofReal (∫ θ, f θ ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hf)).symm

private lemma isArgminEstimator_bob_of_postRisk_le
    {H : Type*} [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (L : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {f : H → Bool} (hL_nn : ∀ θ d, 0 ≤ L θ d)
    (hmin : ∀ η d, bobPostRisk L p q π η (f η) ≤ bobPostRisk L p q π η d) :
    IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L θ d)) (q ∘ₖ p) π f := by
  refine ⟨Measurable.of_discrete, ae_of_all _ fun η ↦ le_antisymm (le_iInf fun d ↦ ?_)
    (iInf_le _ (f η))⟩
  have h := hmin η d; rw [bobPostRisk_def] at h; dsimp only at h
  rw [paramPosterior_apply] at h
  rw [ofReal_integral_bool _ (fun θ ↦ hL_nn θ (f η)), ofReal_integral_bool _ (fun θ ↦ hL_nn θ d)]
  exact ENNReal.ofReal_le_ofReal h

private lemma isArgminEstimator_eve_of_postRisk_le
    {H : Type*} [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (L : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {f : H → Bool} (hL_nn : ∀ x d, 0 ≤ L x d)
    (hmin : ∀ η d, evePostRisk L p q π η (f η) ≤ evePostRisk L p q π η d) :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L x d)) q (p ∘ₘ π) f := by
  refine ⟨Measurable.of_discrete, ae_of_all _ fun η ↦ le_antisymm (le_iInf fun d ↦ ?_)
    (iInf_le _ (f η))⟩
  have h := hmin η d; rw [evePostRisk_def] at h; dsimp only at h
  rw [dataPosterior_apply] at h
  rw [ofReal_integral_bool _ (fun x ↦ hL_nn x (f η)), ofReal_integral_bool _ (fun x ↦ hL_nn x d)]
  exact ENNReal.ofReal_le_ofReal h

private lemma not_isArgminEstimator_of_lt
    (L : Bool → Bool → ℝ) (P : Kernel Bool Bool) [IsMarkovKernel P]
    (π : Measure Bool) [IsProbabilityMeasure π] {f : Bool → Bool} {η d : Bool}
    (hL_nn : ∀ θ b, 0 ≤ L θ b) (hpos : (P ∘ₘ π) {η} ≠ 0)
    (hlt : ∫ θ, L θ d ∂((P†π) η) < ∫ θ, L θ (f η) ∂((P†π) η)) :
    ¬ IsArgminEstimator (fun θ b ↦ ENNReal.ofReal (L θ b)) P π f := by
  intro harg
  have hle : ∫⁻ θ, ENNReal.ofReal (L θ (f η)) ∂((P†π) η) ≤
      ∫⁻ θ, ENNReal.ofReal (L θ d) ∂((P†π) η) := by
    rw [bool_ae_eq_eval harg.property hpos]; exact iInf_le _ d
  rw [ofReal_integral_bool _ (fun θ ↦ hL_nn θ (f η)),
    ofReal_integral_bool _ (fun θ ↦ hL_nn θ d),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun θ ↦ hL_nn θ d)] at hle
  linarith

private lemma bobBayesRiskReal_eq_of_isArgmin
    {H : Type*} [MeasurableSpace H]
    (L_B : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {δ_B : H → Bool} (hnn : ∀ θ d, 0 ≤ L_B θ d) {C : ℝ} (hbd : ∀ θ d, L_B θ d ≤ C)
    (hopt : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π δ_B) :
    bobBayesRiskReal L_B p q π = bobIntegratedRisk L_B p q δ_B π := by
  rw [bobIntegratedRisk_eq_toReal_avgRisk L_B p q π hopt.measurable Measurable.of_discrete hnn hbd,
    hopt.isBayesEstimator Measurable.of_discrete.ennreal_ofReal, bobBayesRiskReal_def]

private lemma eveBayesRiskReal_eq_of_isArgmin
    {H : Type*} [MeasurableSpace H]
    (L_E : Bool → Bool → ℝ) (p : Kernel Bool Bool) (q : Kernel Bool H)
    (π : Measure Bool) [IsProbabilityMeasure π] [IsMarkovKernel p] [IsMarkovKernel q]
    {δ_E : H → Bool} (hnn : ∀ x d, 0 ≤ L_E x d) {C : ℝ} (hbd : ∀ x d, L_E x d ≤ C)
    (hopt : IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π) δ_E) :
    eveBayesRiskReal L_E p q π = eveIntegratedRisk L_E p q δ_E π := by
  rw [eveIntegratedRisk_eq_toReal_avgRisk L_E p q π hopt.measurable Measurable.of_discrete hnn hbd,
    hopt.isBayesEstimator Measurable.of_discrete.ennreal_ofReal, eveBayesRiskReal_def]

private lemma kernel_map_not_involutive (K : Kernel Bool Bool) :
    (K.map Bool.not).map Bool.not = K := by
  ext x s hs
  rw [Kernel.map_apply' _ Measurable.of_discrete _ hs,
    Kernel.map_apply' _ Measurable.of_discrete _ (Measurable.of_discrete hs)]
  congr 1; ext b; simp

private lemma kernel_map_not_comp (q p : Kernel Bool Bool) :
    q.map Bool.not ∘ₖ p = (q ∘ₖ p).map Bool.not := by
  ext θ s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.map_apply' _ Measurable.of_discrete _ hs,
    Kernel.comp_apply' _ _ _ (Measurable.of_discrete hs)]
  exact lintegral_congr fun x ↦ Kernel.map_apply' _ Measurable.of_discrete _ hs

private lemma bayesRisk_map_not (ℓ : Bool → Bool → ℝ≥0∞) (K : Kernel Bool Bool)
    (π : Measure Bool) : bayesRisk ℓ (K.map Bool.not) π = bayesRisk ℓ K π := by
  have hmeas : Measurable Bool.not := Measurable.of_discrete
  refine le_antisymm ?_ (bayesRisk_le_bayesRisk_map ℓ K π hmeas)
  have h : bayesRisk ℓ (K.map Bool.not) π ≤ bayesRisk ℓ ((K.map Bool.not).map Bool.not) π :=
    bayesRisk_le_bayesRisk_map ℓ (K.map Bool.not) π hmeas
  rwa [kernel_map_not_involutive] at h

end PrivateHelpers

/-! ### Section 4: The Coin-Toss Statistical Model -/

section Model

/-- Numerical value of the coin parameter $\theta \in \{0, 1/2\}$ encoded on `Bool`:
`false` represents the double-tailed coin ($\theta = 0$) and `true` represents the fair coin
($\theta = 1/2$). -/
def coinParamVal (θ : Bool) : ℝ :=
  if θ then 1 / 2 else 0

lemma coinParamVal_def : coinParamVal = fun θ ↦ if θ then 1 / 2 else 0 := by rfl

@[simp] lemma coinParamVal_false : coinParamVal false = 0 := by rfl
@[simp] lemma coinParamVal_true : coinParamVal true = 1 / 2 := by rfl

/-- Uniform prior $\pi$ on the two coins $\theta \in \{0, 1/2\}$ (`sections/coin_toss_v6.tex:3`). -/
def coinPrior : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

lemma coinPrior_def :
    coinPrior = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

instance instIsProbabilityMeasureCoinPrior : IsProbabilityMeasure coinPrior := by
  rw [coinPrior_def]; infer_instance

lemma coinPrior_singleton_false : coinPrior {false} = ENNReal.ofReal (1 / 2) := by
  rw [coinPrior_def, bernoulliBool_apply_false]; norm_num

lemma coinPrior_singleton_true : coinPrior {true} = ENNReal.ofReal (1 / 2) := by
  rw [coinPrior_def, bernoulliBool_apply_true]

lemma coinPrior_real_false : coinPrior.real {false} = 1 / 2 := by
  rw [measureReal_def, coinPrior_singleton_false, ENNReal.toReal_ofReal (by norm_num)]

lemma coinPrior_real_true : coinPrior.real {true} = 1 / 2 := by
  rw [measureReal_def, coinPrior_singleton_true, ENNReal.toReal_ofReal (by norm_num)]

/-- Likelihood kernel $X \mid \theta \sim \mathrm{Bern}(\theta)$ (`sections/coin_toss_v6.tex:3`):
$\theta = 0$ (`false`) always yields tails (`false`), and $\theta = 1/2$ (`true`) yields a fair
coin toss. -/
def coinLikelihood : Kernel Bool Bool :=
  Kernel.boolKernel (Measure.dirac false)
    (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)

lemma coinLikelihood_def :
    coinLikelihood = Kernel.boolKernel (Measure.dirac false)
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by rfl

@[simp]
lemma coinLikelihood_false : coinLikelihood false = Measure.dirac false := by
  rw [coinLikelihood_def]; rfl

@[simp]
lemma coinLikelihood_true :
    coinLikelihood true = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [coinLikelihood_def]; rfl

instance instIsMarkovKernelCoinLikelihood : IsMarkovKernel coinLikelihood := by
  rw [coinLikelihood_def]; infer_instance

/-- Bob's $0$–$1$ inference loss $L_B(\theta, \delta) = \mathbbm{1}\{\delta \neq \theta\}$
(`sections/coin_toss_v6.tex:5`). -/
def coinBobLoss (θ d : Bool) : ℝ :=
  binaryZeroOneLoss θ d

lemma coinBobLoss_def : coinBobLoss = binaryZeroOneLoss := by rfl

@[simp]
lemma coinBobLoss_apply (θ d : Bool) : coinBobLoss θ d = binaryZeroOneLoss θ d := by rfl

lemma coinBobLoss_nonneg (θ d : Bool) : 0 ≤ coinBobLoss θ d := binaryZeroOneLoss_nonneg θ d
lemma coinBobLoss_le_one (θ d : Bool) : coinBobLoss θ d ≤ 1 := binaryZeroOneLoss_le_one θ d

/-- Eve's asymmetric privacy loss (`sections/coin_toss_v6.tex:7-12`): $0$ on a match, $1$ on a
false positive ($\delta = 1, x = 0$), and $10$ on a false negative ($\delta = 0, x = 1$). -/
def coinEveLoss (x d : Bool) : ℝ :=
  if x = d then 0 else if x then 10 else 1

lemma coinEveLoss_def :
    coinEveLoss = fun x d ↦ if x = d then 0 else if x then 10 else 1 := by rfl

@[simp]
lemma coinEveLoss_apply (x d : Bool) :
    coinEveLoss x d = if x = d then 0 else if x then 10 else 1 := by rfl

lemma coinEveLoss_nonneg (x d : Bool) : 0 ≤ coinEveLoss x d := by cases x <;> cases d <;> simp
lemma coinEveLoss_le_ten (x d : Bool) : coinEveLoss x d ≤ 10 := by cases x <;> cases d <;> norm_num

/-- Marginal predictive distribution $p \circ_m \pi$ of the coin toss $X$:
$\mathbb{P}(X = 0) = 3/4$ and $\mathbb{P}(X = 1) = 1/4$. -/
theorem coinLikelihood_comp_coinPrior :
    coinLikelihood ∘ₘ coinPrior =
      bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩ := by
  refine bool_measure_ext_singleton ?_ ?_
  · rw [bool_comp_apply_singleton, coinPrior_singleton_false, coinPrior_singleton_true,
      coinLikelihood_false, coinLikelihood_true, Measure.dirac_apply_of_mem rfl,
      bernoulliBool_apply_false, bernoulliBool_apply_false]
    simp only [mul_one]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · rw [bool_comp_apply_singleton, coinPrior_singleton_false, coinPrior_singleton_true,
      coinLikelihood_false, coinLikelihood_true, Measure.dirac_apply' _ (measurableSet_singleton _),
      bernoulliBool_apply_true, bernoulliBool_apply_true]
    simp only [Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)), mul_zero,
      zero_add]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

lemma coinMarginal_singleton_false :
    (coinLikelihood ∘ₘ coinPrior) {false} = ENNReal.ofReal (3 / 4) := by
  rw [coinLikelihood_comp_coinPrior, bernoulliBool_apply_false]; norm_num

lemma coinMarginal_singleton_true :
    (coinLikelihood ∘ₘ coinPrior) {true} = ENNReal.ofReal (1 / 4) := by
  rw [coinLikelihood_comp_coinPrior, bernoulliBool_apply_true]

lemma coinMarginal_real_false : (coinLikelihood ∘ₘ coinPrior).real {false} = 3 / 4 := by
  rw [measureReal_def, coinMarginal_singleton_false, ENNReal.toReal_ofReal (by norm_num)]

lemma coinMarginal_real_true : (coinLikelihood ∘ₘ coinPrior).real {true} = 1 / 4 := by
  rw [measureReal_def, coinMarginal_singleton_true, ENNReal.toReal_ofReal (by norm_num)]

private lemma coinMarginal_singleton_ne_zero (x : Bool) :
    (coinLikelihood ∘ₘ coinPrior) {x} ≠ 0 := by
  cases x
  · rw [coinMarginal_singleton_false]; positivity
  · rw [coinMarginal_singleton_true]; positivity

end Model

/-! ### Section 4.1: The Full Release -/

section FullRelease

/-- Under full release, Eve's data posterior is the point mass $\delta_x$
(`sections/coin_toss_v6.tex:20`). -/
theorem dataPosterior_coin_full (x : Bool) :
    dataPosterior coinLikelihood (fullRelease Bool) coinPrior x = Measure.dirac x := by
  have hcomp : fullRelease Bool ∘ₘ (coinLikelihood ∘ₘ coinPrior) = coinLikelihood ∘ₘ coinPrior := by
    rw [fullRelease_def]; simp
  have hae : Kernel.id =ᵐ[fullRelease Bool ∘ₘ (coinLikelihood ∘ₘ coinPrior)]
      (fullRelease Bool)†(coinLikelihood ∘ₘ coinPrior) := by
    refine bool_posterior_singleton (coinLikelihood ∘ₘ coinPrior) fun a b ↦ ?_
    rw [hcomp, Kernel.id_apply, fullRelease_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  rw [dataPosterior_apply]
  have hpos : (fullRelease Bool ∘ₘ (coinLikelihood ∘ₘ coinPrior)) {x} ≠ 0 := by
    rw [hcomp]; exact coinMarginal_singleton_ne_zero x
  exact (bool_ae_eq_eval hae hpos).symm

theorem evePostRisk_coin_full (x d : Bool) :
    evePostRisk coinEveLoss coinLikelihood (fullRelease Bool) coinPrior x d = coinEveLoss x d := by
  rw [evePostRisk_def]; dsimp only
  rw [dataPosterior_coin_full, integral_dirac]

/-- Eve's Bayes-optimal decision rule under full release is $\delta_E(x, q^{\mathrm{full}}) = x$
(`sections/coin_toss_v6.tex:20`). -/
theorem isArgminEstimator_coinEve_full :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (coinEveLoss x d))
      (fullRelease Bool) (coinLikelihood ∘ₘ coinPrior) id := by
  refine isArgminEstimator_eve_of_postRisk_le coinEveLoss coinLikelihood (fullRelease Bool)
    coinPrior coinEveLoss_nonneg fun x d ↦ ?_
  rw [id_eq, evePostRisk_coin_full, evePostRisk_coin_full]
  cases x <;> cases d <;> norm_num

/-- Under full release, Eve's Bayes risk vanishes: $R_E(\pi, q^{\mathrm{full}}) = 0$
(`sections/coin_toss_v6.tex:20`). -/
theorem eveBayesRiskReal_coin_full :
    eveBayesRiskReal coinEveLoss coinLikelihood (fullRelease Bool) coinPrior = 0 := by
  rw [eveBayesRiskReal_eq_of_isArgmin coinEveLoss coinLikelihood (fullRelease Bool) coinPrior
    coinEveLoss_nonneg coinEveLoss_le_ten isArgminEstimator_coinEve_full,
    eveIntegratedRisk_def, coinLikelihood_comp_coinPrior, integral_bernoulliMeasure]
  simp

private def coinFullBobPost : Kernel Bool Bool :=
  Kernel.boolKernel (bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩)
    (Measure.dirac true)

private instance : IsMarkovKernel coinFullBobPost := by unfold coinFullBobPost; infer_instance

private lemma paramPosterior_coin_full_eq (x : Bool) :
    paramPosterior coinLikelihood (fullRelease Bool) coinPrior x = coinFullBobPost x := by
  have hcomp_k : fullRelease Bool ∘ₖ coinLikelihood = coinLikelihood := by
    rw [fullRelease_def, Kernel.id_comp]
  have hae : coinFullBobPost =ᵐ[(fullRelease Bool ∘ₖ coinLikelihood) ∘ₘ coinPrior]
      (fullRelease Bool ∘ₖ coinLikelihood)†coinPrior := by
    refine bool_posterior_singleton coinPrior fun a b ↦ ?_
    rw [hcomp_k]; cases a <;> cases b
    · rw [coinMarginal_singleton_false, coinPrior_singleton_false, coinLikelihood_false,
        Measure.dirac_apply_of_mem rfl, mul_one, show coinFullBobPost false =
          bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩ from rfl,
        bernoulliBool_apply_false, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    · rw [coinMarginal_singleton_false, coinPrior_singleton_true, coinLikelihood_true,
        bernoulliBool_apply_false, show coinFullBobPost false =
          bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩ from rfl,
        bernoulliBool_apply_true, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    · rw [coinMarginal_singleton_true, coinPrior_singleton_false, coinLikelihood_false,
        show coinFullBobPost true = Measure.dirac true from rfl]; simp
    · rw [coinMarginal_singleton_true, coinPrior_singleton_true, coinLikelihood_true,
        bernoulliBool_apply_true, show coinFullBobPost true = Measure.dirac true from rfl,
        Measure.dirac_apply_of_mem rfl, mul_one, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [paramPosterior_apply]
  have hpos : ((fullRelease Bool ∘ₖ coinLikelihood) ∘ₘ coinPrior) {x} ≠ 0 := by
    rw [hcomp_k]; exact coinMarginal_singleton_ne_zero x
  exact (bool_ae_eq_eval hae hpos).symm

/-- Bob's posterior given $X = 0$ under full release:
$\mathbb{P}(\theta = 0 \mid X = 0) = 2/3$ and $\mathbb{P}(\theta = 1/2 \mid X = 0) = 1/3$
(`sections/coin_toss_v6.tex:20`). -/
theorem paramPosterior_coin_full_false :
    paramPosterior coinLikelihood (fullRelease Bool) coinPrior false =
      bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩ :=
  paramPosterior_coin_full_eq false

theorem paramPosterior_coin_full_false_real_false :
    (paramPosterior coinLikelihood (fullRelease Bool) coinPrior false).real {false} = 2 / 3 := by
  rw [paramPosterior_coin_full_false, measureReal_def, bernoulliBool_apply_false,
    ENNReal.toReal_ofReal (by norm_num)]; norm_num

theorem paramPosterior_coin_full_false_real_true :
    (paramPosterior coinLikelihood (fullRelease Bool) coinPrior false).real {true} = 1 / 3 := by
  rw [paramPosterior_coin_full_false, measureReal_def, bernoulliBool_apply_true,
    ENNReal.toReal_ofReal (by norm_num)]

/-- Observing $X = 1$ reveals $\theta = 1/2$ with certainty (`sections/coin_toss_v6.tex:3`). -/
theorem paramPosterior_coin_full_true :
    paramPosterior coinLikelihood (fullRelease Bool) coinPrior true = Measure.dirac true :=
  paramPosterior_coin_full_eq true

theorem bobPostRisk_coin_full_false (d : Bool) :
    bobPostRisk coinBobLoss coinLikelihood (fullRelease Bool) coinPrior false d =
      if d then 2 / 3 else 1 / 3 := by
  rw [bobPostRisk_def]; dsimp only
  rw [paramPosterior_coin_full_false, integral_bernoulliMeasure]
  cases d
  · simp [binaryZeroOneLoss_def]
  · simp [binaryZeroOneLoss_def]; norm_num

theorem bobPostRisk_coin_full_true (d : Bool) :
    bobPostRisk coinBobLoss coinLikelihood (fullRelease Bool) coinPrior true d =
      if d then 0 else 1 := by
  rw [bobPostRisk_def]; dsimp only
  rw [paramPosterior_coin_full_true, integral_dirac]
  cases d <;> simp [binaryZeroOneLoss_def]

/-- Bob's Bayes-optimal decision rule under full release is $\delta_B(0) = 0$ (`false`),
$\delta_B(1) = 1/2$ (`true`) (`sections/coin_toss_v6.tex:20`). -/
theorem isArgminEstimator_coinBob_full :
    IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (fullRelease Bool ∘ₖ coinLikelihood) coinPrior id := by
  refine isArgminEstimator_bob_of_postRisk_le coinBobLoss coinLikelihood (fullRelease Bool)
    coinPrior coinBobLoss_nonneg fun x d ↦ ?_
  cases x
  · rw [id_eq, bobPostRisk_coin_full_false, bobPostRisk_coin_full_false]; cases d <;> norm_num
  · rw [id_eq, bobPostRisk_coin_full_true, bobPostRisk_coin_full_true]; cases d <;> norm_num

/-- Alice's pointwise loss under full release (`sections/coin_toss_v6.tex:20`):
independent of $\lambda$, equal to $\mathbbm{1}\{\theta \neq x\}$ pointwise and to
$\mathbbm{1}\{x = 0,\, \theta = 1/2\}$ on the support of $(\theta, X)$. -/
theorem alicePointLoss_coin_full (lam : ℝ) (θ x : Bool) :
    alicePointLoss coinBobLoss coinEveLoss (fullRelease Bool) id id lam θ x =
      if θ = x then 0 else 1 := by
  rw [alicePointLoss_def, fullRelease_apply, integral_dirac, integral_dirac]
  cases θ <;> cases x <;> simp [binaryZeroOneLoss_def]

theorem alicePointLoss_coin_full_on_support (lam : ℝ) {θ x : Bool} (hsupp : θ = false → x = false) :
    alicePointLoss coinBobLoss coinEveLoss (fullRelease Bool) id id lam θ x =
      if x = false ∧ θ = true then 1 else 0 := by
  rw [alicePointLoss_coin_full]
  cases θ <;> cases x
  · simp
  · exact absurd (hsupp rfl) (by decide)
  · simp
  · simp

/-- Under full release, Bob's Bayes risk is $R_B(\pi, q^{\mathrm{full}}) = 1/4$. -/
theorem bobBayesRiskReal_coin_full :
    bobBayesRiskReal coinBobLoss coinLikelihood (fullRelease Bool) coinPrior = 1 / 4 := by
  rw [bobBayesRiskReal_eq_of_isArgmin coinBobLoss coinLikelihood (fullRelease Bool) coinPrior
    coinBobLoss_nonneg coinBobLoss_le_one isArgminEstimator_coinBob_full,
    bobIntegratedRisk_def, coinPrior_def, integral_bernoulliMeasure]
  simp only [coinLikelihood_true, coinLikelihood_false, fullRelease_apply, integral_dirac,
    integral_bernoulliMeasure, id_eq, coinBobLoss_apply, binaryZeroOneLoss_def, smul_eq_mul]
  norm_num

/-- Under full release, Alice's integrated Bayes risk is $R_A(\pi, q^{\mathrm{full}}) = 1/4$
for every $\lambda \in \mathbb{R}$ (`sections/coin_toss_v6.tex:21-23`). -/
theorem aliceBayesRiskReal_coin_full (lam : ℝ) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (fullRelease Bool) lam coinPrior =
      1 / 4 := by
  rw [aliceBayesRiskReal_def, bobBayesRiskReal_coin_full, eveBayesRiskReal_coin_full]; ring

end FullRelease

/-! ### Section 4.1: The Null Release -/

section NullRelease

/-- Under null release, Bob's posterior coincides with the prior $\pi$
(`sections/coin_toss_v6.tex:25`). -/
theorem paramPosterior_coin_null :
    paramPosterior coinLikelihood (nullRelease Bool) coinPrior () = coinPrior := by
  rw [paramPosterior_apply]
  exact posterior_unit_eq (nullRelease Bool ∘ₖ coinLikelihood) coinPrior

/-- Under null release, both decisions $\delta \in \{0, 1/2\}$ incur Bob posterior risk $1/2$
(`sections/coin_toss_v6.tex:25`). -/
theorem bobPostRisk_coin_null (d : Bool) :
    bobPostRisk coinBobLoss coinLikelihood (nullRelease Bool) coinPrior () d = 1 / 2 := by
  rw [bobPostRisk_def]; dsimp only
  rw [paramPosterior_coin_null, coinPrior_def, integral_bernoulliMeasure]
  cases d
  · simp [binaryZeroOneLoss_def]
  · simp [binaryZeroOneLoss_def]; norm_num

/-- Both constant actions $\delta_B \equiv 0$ and $\delta_B \equiv 1/2$ are Bayes-optimal for Bob
under null release (`sections/coin_toss_v6.tex:25`). -/
theorem isArgminEstimator_coinBob_null_const (d : Bool) :
    IsArgminEstimator (fun θ d' ↦ ENNReal.ofReal (coinBobLoss θ d'))
      (nullRelease Bool ∘ₖ coinLikelihood) coinPrior (fun _ : Unit ↦ d) := by
  refine isArgminEstimator_bob_of_postRisk_le coinBobLoss coinLikelihood (nullRelease Bool)
    coinPrior coinBobLoss_nonneg fun u d' ↦ ?_
  cases u; rw [bobPostRisk_coin_null, bobPostRisk_coin_null]

/-- Under null release, Bob's Bayes risk is $R_B(\pi, q^\dagger) = 1/2$
(`sections/coin_toss_v6.tex:25`). -/
theorem bobBayesRiskReal_coin_null :
    bobBayesRiskReal coinBobLoss coinLikelihood (nullRelease Bool) coinPrior = 1 / 2 := by
  rw [bobBayesRiskReal_eq_of_isArgmin coinBobLoss coinLikelihood (nullRelease Bool) coinPrior
    coinBobLoss_nonneg coinBobLoss_le_one (isArgminEstimator_coinBob_null_const false),
    bobIntegratedRisk_def, coinPrior_def, integral_bernoulliMeasure]
  simp only [coinLikelihood_true, coinLikelihood_false, nullRelease_apply, integral_dirac,
    integral_bernoulliMeasure, coinBobLoss_apply, binaryZeroOneLoss_def, smul_eq_mul]
  norm_num

/-- Uniform randomisation over $\{0, 1/2\}$ is also a Bayes estimator for Bob under null release
and achieves the same risk $1/2$ (`sections/coin_toss_v6.tex:25`). -/
theorem isBayesEstimator_coinBob_null_uniform :
    IsBayesEstimator (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (nullRelease Bool ∘ₖ coinLikelihood) (Kernel.const Unit coinPrior) coinPrior := by
  have havg_eq : avgRisk (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (nullRelease Bool ∘ₖ coinLikelihood) (Kernel.const Unit coinPrior) coinPrior =
      ENNReal.ofReal (1 / 2) := by
    have hcomp : Kernel.const Unit coinPrior ∘ₖ (nullRelease Bool ∘ₖ coinLikelihood) =
        Kernel.const Bool coinPrior := by ext θ s hs; simp [nullRelease_def]
    rw [avgRisk, hcomp, lintegral_fintype, Fintype.sum_bool, coinPrior_singleton_true,
      coinPrior_singleton_false]
    have hinner : ∀ θ : Bool,
        ∫⁻ d, ENNReal.ofReal (coinBobLoss θ d) ∂coinPrior = ENNReal.ofReal (1 / 2) := fun θ ↦ by
      rw [ofReal_integral_bool coinPrior (fun d ↦ coinBobLoss_nonneg θ d), coinPrior_def,
        integral_bernoulliMeasure]
      congr 1
      cases θ
      · simp [binaryZeroOneLoss_def]
      · simp [binaryZeroOneLoss_def]; norm_num
    simp only [Kernel.const_apply, hinner]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hbayes_eq : bayesRisk (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (nullRelease Bool ∘ₖ coinLikelihood) coinPrior = ENNReal.ofReal (1 / 2) := by
    have hdet := (isArgminEstimator_coinBob_null_const false).isBayesEstimator
      Measurable.of_discrete.ennreal_ofReal
    have hne : bayesRisk (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
        (nullRelease Bool ∘ₖ coinLikelihood) coinPrior ≠ ⊤ := by
      rw [← hdet, avgRisk]
      refine ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) ?_
      calc ∫⁻ θ, ∫⁻ d, ENNReal.ofReal (coinBobLoss θ d)
            ∂(((isArgminEstimator_coinBob_null_const false).kernel ∘ₖ
              (nullRelease Bool ∘ₖ coinLikelihood)) θ) ∂coinPrior
          ≤ ∫⁻ θ, ∫⁻ _, (1 : ℝ≥0∞)
            ∂(((isArgminEstimator_coinBob_null_const false).kernel ∘ₖ
              (nullRelease Bool ∘ₖ coinLikelihood)) θ) ∂coinPrior := by
            gcongr with θ d
            exact (ENNReal.ofReal_le_ofReal (coinBobLoss_le_one θ d)).trans (by simp)
        _ = ∫⁻ _, (1 : ℝ≥0∞) ∂coinPrior :=
            lintegral_congr fun θ ↦ by rw [lintegral_const, measure_univ, one_mul]
        _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
    rw [← ENNReal.ofReal_toReal hne]; congr 1
    simpa [bobBayesRiskReal_def] using bobBayesRiskReal_coin_null
  rw [IsBayesEstimator, havg_eq, hbayes_eq]

/-- Under null release, Eve's data posterior is the marginal predictive $p \circ_m \pi$. -/
theorem dataPosterior_coin_null :
    dataPosterior coinLikelihood (nullRelease Bool) coinPrior () = coinLikelihood ∘ₘ coinPrior := by
  rw [dataPosterior_apply]; exact posterior_unit_eq (nullRelease Bool) (coinLikelihood ∘ₘ coinPrior)

theorem evePostRisk_coin_null_false :
    evePostRisk coinEveLoss coinLikelihood (nullRelease Bool) coinPrior () false = 5 / 2 := by
  rw [evePostRisk_def]; dsimp only
  rw [dataPosterior_coin_null, coinLikelihood_comp_coinPrior, integral_bernoulliMeasure]
  simp only [coinEveLoss_apply, Bool.true_eq_false, ↓reduceIte, smul_eq_mul]; norm_num

theorem evePostRisk_coin_null_true :
    evePostRisk coinEveLoss coinLikelihood (nullRelease Bool) coinPrior () true = 3 / 4 := by
  rw [evePostRisk_def]; dsimp only
  rw [dataPosterior_coin_null, coinLikelihood_comp_coinPrior, integral_bernoulliMeasure]
  simp only [coinEveLoss_apply, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]; norm_num

/-- Eve's Bayes-optimal decision under null release is $\delta_E(\dagger, q^\dagger) = 1$
(`sections/coin_toss_v6.tex:25`). -/
theorem isArgminEstimator_coinEve_null :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (coinEveLoss x d))
      (nullRelease Bool) (coinLikelihood ∘ₘ coinPrior) (fun _ : Unit ↦ true) := by
  refine isArgminEstimator_eve_of_postRisk_le coinEveLoss coinLikelihood (nullRelease Bool)
    coinPrior coinEveLoss_nonneg fun u d ↦ ?_
  cases u; cases d
  · rw [evePostRisk_coin_null_true, evePostRisk_coin_null_false]; norm_num
  · exact le_rfl

/-- Under null release, Eve's Bayes risk is $R_E(\pi, q^\dagger) = 3/4$
(`sections/coin_toss_v6.tex:25-28`). -/
theorem eveBayesRiskReal_coin_null :
    eveBayesRiskReal coinEveLoss coinLikelihood (nullRelease Bool) coinPrior = 3 / 4 := by
  rw [eveBayesRiskReal_eq_of_isArgmin coinEveLoss coinLikelihood (nullRelease Bool) coinPrior
    coinEveLoss_nonneg coinEveLoss_le_ten isArgminEstimator_coinEve_null,
    eveIntegratedRisk_def, coinLikelihood_comp_coinPrior, integral_bernoulliMeasure]
  simp only [nullRelease_apply, integral_dirac, coinEveLoss_apply, ↓reduceIte,
    Bool.false_eq_true, smul_eq_mul]; norm_num

/-- Alice's integrated Bayes risk under null release (`sections/coin_toss_v6.tex:26-28`):
$R_A(\pi, q^\dagger) = \frac{1}{2} - \frac{3}{4}\lambda$. -/
theorem aliceBayesRiskReal_coin_null (lam : ℝ) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (nullRelease Bool) lam coinPrior =
      1 / 2 - 3 / 4 * lam := by
  rw [aliceBayesRiskReal_def, bobBayesRiskReal_coin_null, eveBayesRiskReal_coin_null]; ring

/-- Indifference calibration multiplier equating full and null release risks
(`sections/coin_toss_v6.tex:29`, `\eqref{equ-lambda-full=dagger}`): $\lambda = 1/3$. -/
theorem calibrationLambda_coin :
    calibrationLambda coinBobLoss coinEveLoss coinLikelihood coinPrior = 1 / 3 := by
  rw [calibrationLambda_def, bobBayesRiskReal_coin_null, bobBayesRiskReal_coin_full,
    eveBayesRiskReal_coin_null, eveBayesRiskReal_coin_full]
  norm_num

theorem aliceBayesRiskReal_coin_null_eq_full_at_third :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (nullRelease Bool) (1 / 3) coinPrior =
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood (fullRelease Bool)
        (1 / 3) coinPrior := by
  rw [aliceBayesRiskReal_coin_null, aliceBayesRiskReal_coin_full]; norm_num

end NullRelease

/-! ### Section 4.2: Randomised Response Channel, Symmetry, and Bayes Rules -/

section RandomisedResponse

/-- Randomised response channel $q^{(\omega)}$ (`sections/coin_toss_v6.tex:33`):
flips $x \in \mathrm{Bool}$ to $\neg x$ with probability $\omega$ and retains $x$ with probability
$1 - \omega$. -/
def coinRandKernel {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) : Kernel Bool Bool :=
  Kernel.boolKernel (bernoulliMeasure true false ⟨ω, hω0, hω1⟩)
    (bernoulliMeasure false true ⟨ω, hω0, hω1⟩)

lemma coinRandKernel_def {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    coinRandKernel hω0 hω1 = Kernel.boolKernel (bernoulliMeasure true false ⟨ω, hω0, hω1⟩)
      (bernoulliMeasure false true ⟨ω, hω0, hω1⟩) := by rfl

@[simp]
lemma coinRandKernel_apply {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (x : Bool) :
    coinRandKernel hω0 hω1 x = bernoulliMeasure (!x) x ⟨ω, hω0, hω1⟩ := by
  rw [coinRandKernel_def]; cases x <;> rfl

instance instIsMarkovKernelCoinRandKernel {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    IsMarkovKernel (coinRandKernel hω0 hω1) := by
  rw [coinRandKernel_def]; infer_instance

/-- At $\omega = 0$, randomised response reduces to the full release
(`sections/coin_toss_v6.tex:33`). -/
theorem coinRandKernel_zero :
    coinRandKernel (le_refl (0 : ℝ)) zero_le_one = fullRelease Bool := by
  ext x s _
  rw [coinRandKernel_apply, fullRelease_apply]
  change bernoulliMeasure (!x) x 0 s = Measure.dirac x s
  rw [bernoulliMeasure_zero]

/-- At $\omega = 1$, randomised response deterministically negates the input
(`sections/coin_toss_v6.tex:33`). -/
theorem coinRandKernel_one :
    coinRandKernel zero_le_one (le_refl (1 : ℝ)) =
      Kernel.deterministic Bool.not Measurable.of_discrete := by
  ext x s _
  rw [coinRandKernel_apply, Kernel.deterministic_apply]
  change bernoulliMeasure (!x) x 1 s = Measure.dirac (!x) s
  rw [bernoulliMeasure_one]

/-- At $\omega = 1/2$, randomised response outputs an independent $\mathrm{Bern}(1/2)$ bit
(`sections/coin_toss_v6.tex:33`). -/
theorem coinRandKernel_half :
    coinRandKernel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) =
      Kernel.const Bool coinPrior := by
  ext x s _
  rw [coinRandKernel_apply, Kernel.const_apply, coinPrior_def]
  cases x
  · rfl
  · rw [Bool.not_true, bernoulliBool_swap]; congr 2; ext; norm_num

/-- Symmetry identity (`sections/coin_toss_v6.tex:33`): $q^{(1 - \omega)}$ is the pushforward
of $q^{(\omega)}$ by Boolean negation. -/
theorem coinRandKernel_one_sub {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    coinRandKernel (sub_nonneg.mpr hω1) (sub_le_self 1 hω0) =
      (coinRandKernel hω0 hω1).map Bool.not := by
  ext x s _
  rw [coinRandKernel_apply, Kernel.map_apply _ Measurable.of_discrete, coinRandKernel_apply,
    map_bernoulliMeasure, Bool.not_not]
  cases x
  · simp only [Bool.not_false]; rw [bernoulliBool_swap]
  · simp only [Bool.not_true]; rw [bernoulliBool_swap]; congr 2; ext; ring

/-- Symmetry of Bob's Bayes risk under $\omega \leftrightarrow 1 - \omega$
(`sections/coin_toss_v6.tex:33`). -/
theorem bobBayesRiskReal_coinRand_symm {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    bobBayesRiskReal coinBobLoss coinLikelihood
        (coinRandKernel (sub_nonneg.mpr hω1) (sub_le_self 1 hω0)) coinPrior =
      bobBayesRiskReal coinBobLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior := by
  rw [bobBayesRiskReal_def, bobBayesRiskReal_def, coinRandKernel_one_sub hω0 hω1,
    kernel_map_not_comp, bayesRisk_map_not]

/-- Symmetry of Eve's Bayes risk under $\omega \leftrightarrow 1 - \omega$
(`sections/coin_toss_v6.tex:33`). -/
theorem eveBayesRiskReal_coinRand_symm {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    eveBayesRiskReal coinEveLoss coinLikelihood
        (coinRandKernel (sub_nonneg.mpr hω1) (sub_le_self 1 hω0)) coinPrior =
      eveBayesRiskReal coinEveLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior := by
  rw [eveBayesRiskReal_def, eveBayesRiskReal_def, coinRandKernel_one_sub hω0 hω1,
    bayesRisk_map_not]

/-- Symmetry of Alice's Bayes risk under $\omega \leftrightarrow 1 - \omega$
(`sections/coin_toss_v6.tex:33`). -/
theorem aliceBayesRiskReal_coinRand_symm {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (lam : ℝ) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel (sub_nonneg.mpr hω1) (sub_le_self 1 hω0)) lam coinPrior =
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel hω0 hω1) lam coinPrior := by
  rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def,
    bobBayesRiskReal_coinRand_symm hω0 hω1, eveBayesRiskReal_coinRand_symm hω0 hω1]

/-! #### Marginal and Exact Posteriors under Randomised Response -/

private lemma coinRandKernel_singleton_false {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (x : Bool) :
    coinRandKernel hω0 hω1 x {false} =
      if x then ENNReal.ofReal ω else ENNReal.ofReal (1 - ω) := by
  rw [coinRandKernel_apply]; cases x
  · simpa using bernoulliBool_apply_false ⟨ω, hω0, hω1⟩
  · simp only [Bool.not_true, ↓reduceIte]
    rw [bernoulliMeasure_apply_of_mem_of_notMem ⟨ω, hω0, hω1⟩
      (measurableSet_singleton false) rfl (by decide), ENNReal.ofReal_eq_coe_nnreal hω0]; rfl

private lemma coinRandKernel_singleton_true {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (x : Bool) :
    coinRandKernel hω0 hω1 x {true} =
      if x then ENNReal.ofReal (1 - ω) else ENNReal.ofReal ω := by
  rw [coinRandKernel_apply]; cases x
  · simpa using bernoulliBool_apply_true ⟨ω, hω0, hω1⟩
  · simp only [Bool.not_true, ↓reduceIte]
    rw [bernoulliMeasure_apply_of_notMem_of_mem ⟨ω, hω0, hω1⟩
      (measurableSet_singleton true) (by decide) rfl,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hω1)]; rfl

/-- Marginal probability of $\eta = 0$ under $q^{(\omega)}$: $(3 - 2\omega)/4$. -/
lemma coinRandMarginal_singleton_false {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    (coinRandKernel hω0 hω1 ∘ₘ (coinLikelihood ∘ₘ coinPrior)) {false} =
      ENNReal.ofReal ((3 - 2 * ω) / 4) := by
  rw [bool_comp_apply_singleton, coinMarginal_singleton_false, coinMarginal_singleton_true,
    coinRandKernel_singleton_false, coinRandKernel_singleton_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  congr 1; ring

/-- Marginal probability of $\eta = 1$ under $q^{(\omega)}$: $(1 + 2\omega)/4$. -/
lemma coinRandMarginal_singleton_true {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    (coinRandKernel hω0 hω1 ∘ₘ (coinLikelihood ∘ₘ coinPrior)) {true} =
      ENNReal.ofReal ((1 + 2 * ω) / 4) := by
  rw [bool_comp_apply_singleton, coinMarginal_singleton_false, coinMarginal_singleton_true,
    coinRandKernel_singleton_true, coinRandKernel_singleton_true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  congr 1; ring

private lemma coinRandMarginal_ne_zero {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (η : Bool) :
    (coinRandKernel hω0 hω1 ∘ₘ (coinLikelihood ∘ₘ coinPrior)) {η} ≠ 0 := by
  cases η
  · rw [coinRandMarginal_singleton_false hω0 hω1]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  · rw [coinRandMarginal_singleton_true hω0 hω1]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))

private lemma coinRandComp_singleton {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (θ η : Bool) :
    (coinRandKernel hω0 hω1 ∘ₖ coinLikelihood) θ {η} =
      match θ, η with
      | false, false => ENNReal.ofReal (1 - ω)
      | false, true  => ENNReal.ofReal ω
      | true,  false => ENNReal.ofReal (1 / 2)
      | true,  true  => ENNReal.ofReal (1 / 2) := by
  rw [Kernel.comp_apply, Measure.bind_apply (measurableSet_singleton η) (Kernel.aemeasurable _),
    lintegral_fintype, Fintype.sum_bool, add_comm]
  cases θ <;> cases η
  · rw [coinLikelihood_false, Measure.dirac_apply_of_mem rfl,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
      coinRandKernel_singleton_false]; simp
  · rw [coinLikelihood_false, Measure.dirac_apply_of_mem rfl,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
      coinRandKernel_singleton_true]; simp
  · rw [coinLikelihood_true, bernoulliBool_apply_false, bernoulliBool_apply_true,
      coinRandKernel_singleton_false, coinRandKernel_singleton_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hω0,
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]; congr 1; ring
  · rw [coinLikelihood_true, bernoulliBool_apply_false, bernoulliBool_apply_true,
      coinRandKernel_singleton_true, coinRandKernel_singleton_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_mul hω0, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]; congr 1; ring

private def pBob0 {ω : ℝ} (hω1 : ω ≤ 1) : unitInterval :=
  ⟨1 / (3 - 2 * ω), div_nonneg zero_le_one (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩

private def pBob1 {ω : ℝ} (hω0 : 0 ≤ ω) : unitInterval :=
  ⟨1 / (1 + 2 * ω), div_nonneg zero_le_one (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩

private def coinRandBobPost {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) : Kernel Bool Bool :=
  Kernel.boolKernel (bernoulliMeasure true false (pBob0 hω1))
    (bernoulliMeasure true false (pBob1 hω0))

private instance {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    IsMarkovKernel (coinRandBobPost hω0 hω1) := by unfold coinRandBobPost; infer_instance

private lemma paramPosterior_coinRand_eq {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (η : Bool) :
    paramPosterior coinLikelihood (coinRandKernel hω0 hω1) coinPrior η =
      coinRandBobPost hω0 hω1 η := by
  have hassoc : (coinRandKernel hω0 hω1 ∘ₖ coinLikelihood) ∘ₘ coinPrior =
      coinRandKernel hω0 hω1 ∘ₘ (coinLikelihood ∘ₘ coinPrior) := Measure.comp_assoc.symm
  have hne0 : (3 - 2 * ω : ℝ) ≠ 0 := by linarith
  have hne1 : (1 + 2 * ω : ℝ) ≠ 0 := by linarith
  have hae : coinRandBobPost hω0 hω1 =ᵐ[(coinRandKernel hω0 hω1 ∘ₖ coinLikelihood) ∘ₘ coinPrior]
      (coinRandKernel hω0 hω1 ∘ₖ coinLikelihood)†coinPrior := by
    refine bool_posterior_singleton coinPrior fun a b ↦ ?_
    rw [hassoc]; cases a <;> cases b
    · rw [coinRandMarginal_singleton_false hω0 hω1, coinPrior_singleton_false,
        coinRandComp_singleton, show coinRandBobPost hω0 hω1 false =
          bernoulliMeasure true false (pBob0 hω1) from rfl, bernoulliBool_apply_false,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [pBob0]; field_simp [hne0]; ring
    · rw [coinRandMarginal_singleton_false hω0 hω1, coinPrior_singleton_true,
        coinRandComp_singleton, show coinRandBobPost hω0 hω1 false =
          bernoulliMeasure true false (pBob0 hω1) from rfl, bernoulliBool_apply_true,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [pBob0]; field_simp [hne0]; ring
    · rw [coinRandMarginal_singleton_true hω0 hω1, coinPrior_singleton_false,
        coinRandComp_singleton, show coinRandBobPost hω0 hω1 true =
          bernoulliMeasure true false (pBob1 hω0) from rfl, bernoulliBool_apply_false,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [pBob1]; field_simp [hne1]; ring
    · rw [coinRandMarginal_singleton_true hω0 hω1, coinPrior_singleton_true,
        coinRandComp_singleton, show coinRandBobPost hω0 hω1 true =
          bernoulliMeasure true false (pBob1 hω0) from rfl, bernoulliBool_apply_true,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [pBob1]; field_simp [hne1]; ring
  rw [paramPosterior_apply]
  have hpos : ((coinRandKernel hω0 hω1 ∘ₖ coinLikelihood) ∘ₘ coinPrior) {η} ≠ 0 := by
    rw [hassoc]; exact coinRandMarginal_ne_zero hω0 hω1 η
  exact (bool_ae_eq_eval hae hpos).symm

/-- Bob's exact posterior expected loss at $\eta = 0$ under $q^{(\omega)}$. -/
theorem bobPostRisk_coinRand_false {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (d : Bool) :
    bobPostRisk coinBobLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior false d =
      if d then 2 * (1 - ω) / (3 - 2 * ω) else 1 / (3 - 2 * ω) := by
  rw [bobPostRisk_def]; dsimp only
  rw [paramPosterior_coinRand_eq hω0 hω1 false,
    show coinRandBobPost hω0 hω1 false = bernoulliMeasure true false (pBob0 hω1) from rfl,
    integral_bernoulliMeasure]
  have hne : (3 - 2 * ω : ℝ) ≠ 0 := by linarith
  cases d
  · simp [binaryZeroOneLoss_def, pBob0]
  · simp only [coinBobLoss_apply, binaryZeroOneLoss_def, ↓reduceIte, Bool.false_eq_true,
      smul_eq_mul, mul_zero, zero_add, mul_one, pBob0]
    field_simp [hne]; ring

/-- Bob's exact posterior expected loss at $\eta = 1$ under $q^{(\omega)}$. -/
theorem bobPostRisk_coinRand_true {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (d : Bool) :
    bobPostRisk coinBobLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior true d =
      if d then 2 * ω / (1 + 2 * ω) else 1 / (1 + 2 * ω) := by
  rw [bobPostRisk_def]; dsimp only
  rw [paramPosterior_coinRand_eq hω0 hω1 true,
    show coinRandBobPost hω0 hω1 true = bernoulliMeasure true false (pBob1 hω0) from rfl,
    integral_bernoulliMeasure]
  have hne : (1 + 2 * ω : ℝ) ≠ 0 := by linarith
  cases d
  · simp [binaryZeroOneLoss_def, pBob1]
  · simp only [coinBobLoss_apply, binaryZeroOneLoss_def, ↓reduceIte, Bool.false_eq_true,
      smul_eq_mul, mul_zero, zero_add, mul_one, pBob1]
    field_simp [hne]; ring

private def pEve0 {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) : unitInterval :=
  ⟨ω / (3 - 2 * ω), div_nonneg hω0 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private def pEve1 {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) : unitInterval :=
  ⟨(1 - ω) / (1 + 2 * ω), div_nonneg (sub_nonneg.mpr hω1) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩

private def coinRandEvePost {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) : Kernel Bool Bool :=
  Kernel.boolKernel (bernoulliMeasure true false (pEve0 hω0 hω1))
    (bernoulliMeasure true false (pEve1 hω0 hω1))

private instance {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    IsMarkovKernel (coinRandEvePost hω0 hω1) := by unfold coinRandEvePost; infer_instance

private lemma dataPosterior_coinRand_eq {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (η : Bool) :
    dataPosterior coinLikelihood (coinRandKernel hω0 hω1) coinPrior η =
      coinRandEvePost hω0 hω1 η := by
  have hne0 : (3 - 2 * ω : ℝ) ≠ 0 := by linarith
  have hne1 : (1 + 2 * ω : ℝ) ≠ 0 := by linarith
  have hae : coinRandEvePost hω0 hω1 =ᵐ[coinRandKernel hω0 hω1 ∘ₘ (coinLikelihood ∘ₘ coinPrior)]
      (coinRandKernel hω0 hω1)†(coinLikelihood ∘ₘ coinPrior) := by
    refine bool_posterior_singleton (coinLikelihood ∘ₘ coinPrior) fun a b ↦ ?_
    cases a <;> cases b
    · rw [coinRandMarginal_singleton_false hω0 hω1, coinMarginal_singleton_false,
        coinRandKernel_singleton_false, show coinRandEvePost hω0 hω1 false =
          bernoulliMeasure true false (pEve0 hω0 hω1) from rfl, bernoulliBool_apply_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [pEve0]; field_simp [hne0]; ring
    · rw [coinRandMarginal_singleton_false hω0 hω1, coinMarginal_singleton_true,
        coinRandKernel_singleton_false, show coinRandEvePost hω0 hω1 false =
          bernoulliMeasure true false (pEve0 hω0 hω1) from rfl, bernoulliBool_apply_true]
      simp only [↓reduceIte]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [pEve0]; field_simp [hne0]
    · rw [coinRandMarginal_singleton_true hω0 hω1, coinMarginal_singleton_false,
        coinRandKernel_singleton_true, show coinRandEvePost hω0 hω1 true =
          bernoulliMeasure true false (pEve1 hω0 hω1) from rfl, bernoulliBool_apply_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [pEve1]; field_simp [hne1]; ring
    · rw [coinRandMarginal_singleton_true hω0 hω1, coinMarginal_singleton_true,
        coinRandKernel_singleton_true, show coinRandEvePost hω0 hω1 true =
          bernoulliMeasure true false (pEve1 hω0 hω1) from rfl, bernoulliBool_apply_true]
      simp only [↓reduceIte]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; simp only [pEve1]; field_simp [hne1]
  rw [dataPosterior_apply]
  exact (bool_ae_eq_eval hae (coinRandMarginal_ne_zero hω0 hω1 η)).symm

/-- Eve's exact posterior expected loss at $\eta = 0$ under $q^{(\omega)}$. -/
theorem evePostRisk_coinRand_false {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (d : Bool) :
    evePostRisk coinEveLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior false d =
      if d then 3 * (1 - ω) / (3 - 2 * ω) else 10 * ω / (3 - 2 * ω) := by
  rw [evePostRisk_def]; dsimp only
  rw [dataPosterior_coinRand_eq hω0 hω1 false,
    show coinRandEvePost hω0 hω1 false = bernoulliMeasure true false (pEve0 hω0 hω1) from rfl,
    integral_bernoulliMeasure]
  have hne : (3 - 2 * ω : ℝ) ≠ 0 := by linarith
  cases d
  · simp only [coinEveLoss_apply, Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true,
      smul_eq_mul, mul_zero, add_zero, pEve0]
    exact (eq_div_iff hne).mpr (by rw [mul_right_comm, div_mul_cancel₀ _ hne]; ring)
  · simp only [coinEveLoss_apply, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_zero,
      zero_add, mul_one, pEve0]
    exact (eq_div_iff hne).mpr (by rw [sub_mul, one_mul, div_mul_cancel₀ _ hne]; ring)

/-- Eve's exact posterior expected loss at $\eta = 1$ under $q^{(\omega)}$. -/
theorem evePostRisk_coinRand_true {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (d : Bool) :
    evePostRisk coinEveLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior true d =
      if d then 3 * ω / (1 + 2 * ω) else 10 * (1 - ω) / (1 + 2 * ω) := by
  rw [evePostRisk_def]; dsimp only
  rw [dataPosterior_coinRand_eq hω0 hω1 true,
    show coinRandEvePost hω0 hω1 true = bernoulliMeasure true false (pEve1 hω0 hω1) from rfl,
    integral_bernoulliMeasure]
  have hne : (1 + 2 * ω : ℝ) ≠ 0 := by linarith
  cases d
  · simp only [coinEveLoss_apply, Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true,
      smul_eq_mul, mul_zero, add_zero, pEve1]
    exact (eq_div_iff hne).mpr (by rw [mul_right_comm, div_mul_cancel₀ _ hne]; ring)
  · simp only [coinEveLoss_apply, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_zero,
      zero_add, mul_one, pEve1]
    exact (eq_div_iff hne).mpr (by rw [sub_mul, one_mul, div_mul_cancel₀ _ hne]; ring)

/-! #### Bayes-Optimal Decision Rules for Bob and Eve under Randomised Response -/

/-- Bob's randomised-response Bayes decision rule (`sections/coin_toss_v6.tex:35-39`,
`\label{equ-coin-toss-bob-decision}` extended to $[0, 1]$): Bob follows $\eta$ when
$\omega < 1/2$ and reverses $\eta$ when $\omega \ge 1/2$. -/
def coinRandBobRule (ω : ℝ) (η : Bool) : Bool :=
  decide ((η = true ∧ ω < 1 / 2) ∨ (η = false ∧ 1 / 2 ≤ ω))

lemma coinRandBobRule_def :
    coinRandBobRule =
      fun ω η ↦ decide ((η = true ∧ ω < 1 / 2) ∨ (η = false ∧ 1 / 2 ≤ ω)) := by rfl

@[simp]
lemma coinRandBobRule_apply (ω : ℝ) (η : Bool) :
    coinRandBobRule ω η =
      decide ((η = true ∧ ω < 1 / 2) ∨ (η = false ∧ 1 / 2 ≤ ω)) := by rfl

/-- `coinRandBobRule ω` is a Bayes argmin estimator for Bob for every $\omega \in [0, 1]$. -/
theorem isArgminEstimator_coinRandBobRule {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (coinRandKernel hω0 hω1 ∘ₖ coinLikelihood) coinPrior (coinRandBobRule ω) := by
  refine isArgminEstimator_bob_of_postRisk_le coinBobLoss coinLikelihood (coinRandKernel hω0 hω1)
    coinPrior coinBobLoss_nonneg fun η d ↦ ?_
  cases η
  · rw [bobPostRisk_coinRand_false hω0 hω1, bobPostRisk_coinRand_false hω0 hω1,
      coinRandBobRule_apply]
    by_cases h : (1 / 2 : ℝ) ≤ ω <;> cases d <;>
      simp only [Bool.false_eq_true, false_and, true_and, false_or, h, decide_true, decide_false,
        ↓reduceIte, le_rfl]
    · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · rw [bobPostRisk_coinRand_true hω0 hω1, bobPostRisk_coinRand_true hω0 hω1, coinRandBobRule_apply]
    by_cases h : ω < (1 / 2 : ℝ) <;> cases d <;>
      simp only [true_and, Bool.true_eq_false, false_and, or_false, h, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, le_rfl]
    · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    · exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Eve's randomised-response Bayes decision rule (`sections/coin_toss_v6.tex:40-48`,
`\label{equ-coin-toss-eve-decision}` extended to $[0, 1]$): Eve chooses $\delta_E = 1$
when $(\eta = 1, \omega \le 10/13)$ or $(\eta = 0, \omega \ge 3/13)$, and $\delta_E = 0$ otherwise.
-/
def coinRandEveRule (ω : ℝ) (η : Bool) : Bool :=
  decide ((η = true ∧ ω ≤ 10 / 13) ∨ (η = false ∧ 3 / 13 ≤ ω))

lemma coinRandEveRule_def :
    coinRandEveRule =
      fun ω η ↦ decide ((η = true ∧ ω ≤ 10 / 13) ∨ (η = false ∧ 3 / 13 ≤ ω)) := by rfl

@[simp]
lemma coinRandEveRule_apply (ω : ℝ) (η : Bool) :
    coinRandEveRule ω η =
      decide ((η = true ∧ ω ≤ 10 / 13) ∨ (η = false ∧ 3 / 13 ≤ ω)) := by rfl

/-- Eve's randomised-response decision rule `coinRandEveRule ω` is a Bayes argmin estimator for
every $\omega \in [0, 1]$. -/
theorem isArgminEstimator_coinRandEveRule {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (coinEveLoss x d))
      (coinRandKernel hω0 hω1) (coinLikelihood ∘ₘ coinPrior) (coinRandEveRule ω) := by
  refine isArgminEstimator_eve_of_postRisk_le coinEveLoss coinLikelihood (coinRandKernel hω0 hω1)
    coinPrior coinEveLoss_nonneg fun η d ↦ ?_
  cases η
  · rw [evePostRisk_coinRand_false hω0 hω1, evePostRisk_coinRand_false hω0 hω1,
      coinRandEveRule_apply]
    by_cases h : (3 / 13 : ℝ) ≤ ω <;> cases d <;>
      simp only [Bool.false_eq_true, false_and, true_and, false_or, h, decide_true, decide_false,
        ↓reduceIte, le_rfl]
    · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · rw [evePostRisk_coinRand_true hω0 hω1, evePostRisk_coinRand_true hω0 hω1, coinRandEveRule_apply]
    by_cases h : ω ≤ (10 / 13 : ℝ) <;> cases d <;>
      simp only [true_and, Bool.true_eq_false, false_and, or_false, h, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, le_rfl]
    · exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    · exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-! #### Closed-Form Risks and Regime-by-Regime Optimal $\omega^\star(\lambda)$ -/

/-- Closed-form Bob Bayes risk under randomised response (`sections/coin_toss_v6.tex:33, 50-51`):
$R_B(\omega) = \frac{1}{4} + \frac{1}{2}\min(\omega, 1 - \omega)$. -/
theorem bobBayesRiskReal_coinRand {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    bobBayesRiskReal coinBobLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior =
      1 / 4 + 1 / 2 * min ω (1 - ω) := by
  rw [bobBayesRiskReal_eq_of_isArgmin coinBobLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior
    coinBobLoss_nonneg coinBobLoss_le_one (isArgminEstimator_coinRandBobRule hω0 hω1),
    bobIntegratedRisk_def, coinPrior_def, integral_bernoulliMeasure]
  simp only [coinLikelihood_true, coinLikelihood_false, coinRandKernel_apply,
    integral_bernoulliMeasure, integral_dirac, Bool.not_false, Bool.not_true,
    coinBobLoss_apply, binaryZeroOneLoss_def, coinRandBobRule_apply, smul_eq_mul]
  by_cases h : ω < 1 / 2
  · have hnot : ¬ (1 / 2 : ℝ) ≤ ω := not_le.mpr h
    rw [min_eq_left (by linarith)]
    simp only [true_and, Bool.true_eq_false, false_and, or_false, h, hnot,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; ring
  · have hge : (1 / 2 : ℝ) ≤ ω := not_lt.mp h
    rw [min_eq_right (by linarith)]
    simp only [true_and, Bool.true_eq_false, false_and, or_false, false_or, h, hge,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; ring

/-- Closed-form Eve Bayes risk under randomised response (`sections/coin_toss_v6.tex:33, 53-57`):
$R_E(\omega) = \frac{13}{4}\omega$ on $[0, 3/13)$, $\frac{3}{4}$ on $[3/13, 10/13]$, and
$\frac{13}{4}(1 - \omega)$ on $(10/13, 1]$. -/
theorem eveBayesRiskReal_coinRand {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    eveBayesRiskReal coinEveLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior =
      if ω < 3 / 13 then 13 / 4 * ω
      else if ω ≤ 10 / 13 then 3 / 4
      else 13 / 4 * (1 - ω) := by
  rw [eveBayesRiskReal_eq_of_isArgmin coinEveLoss coinLikelihood (coinRandKernel hω0 hω1) coinPrior
    coinEveLoss_nonneg coinEveLoss_le_ten (isArgminEstimator_coinRandEveRule hω0 hω1),
    eveIntegratedRisk_def, coinLikelihood_comp_coinPrior, integral_bernoulliMeasure]
  simp only [coinRandKernel_apply, integral_bernoulliMeasure, Bool.not_false, Bool.not_true,
    coinEveLoss_apply, coinRandEveRule_apply, smul_eq_mul]
  by_cases h1 : ω < 3 / 13
  · have hle : ω ≤ (10 / 13 : ℝ) := by linarith
    have hnot : ¬ (3 / 13 : ℝ) ≤ ω := not_le.mpr h1
    simp only [h1, ↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false,
      hle, hnot, decide_true, decide_false, Bool.false_eq_true]; ring
  · have hge : (3 / 13 : ℝ) ≤ ω := not_lt.mp h1
    by_cases h2 : ω ≤ 10 / 13
    · simp only [h1, h2, ↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false, false_or,
        hge, decide_true, Bool.false_eq_true]; ring
    · simp only [h1, h2, ↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false, false_or,
        hge, decide_true, decide_false, Bool.false_eq_true]; ring

/-- At $\omega = 1/2$, randomised response reproduces the null-release Bayes risks
$R_B(1/2) = 1/2$ and $R_E(1/2) = 3/4$ (`sections/coin_toss_v6.tex:33, 50-57`). -/
theorem bobBayesRiskReal_coinRand_half :
    bobBayesRiskReal coinBobLoss coinLikelihood
      (coinRandKernel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1))
      coinPrior = 1 / 2 := by
  rw [bobBayesRiskReal_coinRand]; norm_num

theorem eveBayesRiskReal_coinRand_half :
    eveBayesRiskReal coinEveLoss coinLikelihood
      (coinRandKernel (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1))
      coinPrior = 3 / 4 := by
  rw [eveBayesRiskReal_coinRand]; norm_num

/-- Closed-form Alice integrated Bayes risk under randomised response
(`sections/coin_toss_v6.tex:33, 50-60`). -/
theorem aliceBayesRiskReal_coinRand {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (lam : ℝ) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel hω0 hω1) lam coinPrior =
      (1 / 4 + 1 / 2 * min ω (1 - ω)) -
        lam * (if ω < 3 / 13 then 13 / 4 * ω
          else if ω ≤ 10 / 13 then 3 / 4
          else 13 / 4 * (1 - ω)) := by
  rw [aliceBayesRiskReal_def, bobBayesRiskReal_coinRand hω0 hω1,
    eveBayesRiskReal_coinRand hω0 hω1]

/-- Minimal Alice risk over the randomised-response family (`sections/coin_toss_v6.tex:68-72`):
$1/4$ when $\lambda < 2/13$, and $19/52 - 3\lambda/4$ when $\lambda \ge 2/13$. -/
def coinRandMinRisk (lam : ℝ) : ℝ :=
  if lam < 2 / 13 then 1 / 4 else 19 / 52 - 3 / 4 * lam

lemma coinRandMinRisk_def :
    coinRandMinRisk = fun lam ↦ if lam < 2 / 13 then 1 / 4 else 19 / 52 - 3 / 4 * lam := by rfl

@[simp]
lemma coinRandMinRisk_apply (lam : ℝ) :
    coinRandMinRisk lam = if lam < 2 / 13 then 1 / 4 else 19 / 52 - 3 / 4 * lam := by rfl

/-- Global optimality lower bound: `coinRandMinRisk lam` lower-bounds Alice's Bayes risk across
all randomised-response parameters $\omega \in [0, 1]$ (`sections/coin_toss_v6.tex:33, 60-73`). -/
theorem coinRandMinRisk_le_aliceBayesRiskReal {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (lam : ℝ) :
    coinRandMinRisk lam ≤
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel hω0 hω1) lam coinPrior := by
  rw [coinRandMinRisk_apply, aliceBayesRiskReal_coinRand hω0 hω1 lam]
  split_ifs with hlam h1 h2
  · rw [min_eq_left (by linarith)]; nlinarith
  · cases le_total ω (1 / 2) with
    | inl hle => rw [min_eq_left (by linarith)]; nlinarith
    | inr hge => rw [min_eq_right (by linarith)]; nlinarith
  · rw [min_eq_right (by linarith)]; nlinarith
  · rw [min_eq_left (by linarith)]; nlinarith
  · cases le_total ω (1 / 2) with
    | inl hle => rw [min_eq_left (by linarith)]; nlinarith
    | inr hge => rw [min_eq_right (by linarith)]; nlinarith
  · rw [min_eq_right (by linarith)]; nlinarith

/-- Optimal parameter set for $\lambda < 2/13$ (`sections/coin_toss_v6.tex:33, 62-66`):
$\omega^\star(\lambda) \in \{0, 1\}$ with minimal risk $1/4$. -/
theorem aliceBayesRiskReal_coinRand_eq_min_iff_of_lt {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    {lam : ℝ} (hlam : lam < 2 / 13) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel hω0 hω1) lam coinPrior = 1 / 4 ↔
      ω = 0 ∨ ω = 1 := by
  rw [aliceBayesRiskReal_coinRand hω0 hω1 lam]
  constructor
  · intro heq
    split_ifs at heq with h1 h2
    · rw [min_eq_left (by linarith)] at heq; left; nlinarith
    · cases le_total ω (1 / 2) with
      | inl hle => rw [min_eq_left (by linarith)] at heq; nlinarith
      | inr hge => rw [min_eq_right (by linarith)] at heq; nlinarith
    · rw [min_eq_right (by linarith)] at heq; right; nlinarith
  · rintro (rfl | rfl) <;> norm_num

/-- Optimal parameter set at the threshold $\lambda = 2/13$ (`sections/coin_toss_v6.tex:33, 62-72`):
$\omega^\star(2/13) \in [0, 3/13] \cup [10/13, 1]$ with minimal risk $1/4$. -/
theorem aliceBayesRiskReal_coinRand_eq_min_iff_of_eq {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel hω0 hω1) (2 / 13) coinPrior = 1 / 4 ↔
      ω ≤ 3 / 13 ∨ 10 / 13 ≤ ω := by
  rw [aliceBayesRiskReal_coinRand hω0 hω1 (2 / 13)]
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith)]
    exact ⟨fun _ ↦ Or.inl (by linarith), fun _ ↦ by ring⟩
  · cases le_total ω (1 / 2) with
    | inl hle =>
      rw [min_eq_left (by linarith)]
      exact ⟨fun heq ↦ Or.inl (by linarith), fun h ↦ by rcases h with h | h <;> linarith⟩
    | inr hge =>
      rw [min_eq_right (by linarith)]
      exact ⟨fun heq ↦ Or.inr (by linarith), fun h ↦ by rcases h with h | h <;> linarith⟩
  · rw [min_eq_right (by linarith)]
    exact ⟨fun _ ↦ Or.inr (by linarith), fun _ ↦ by ring⟩

/-- Optimal parameter set for $\lambda > 2/13$ (`sections/coin_toss_v6.tex:33, 62-72`):
$\omega^\star(\lambda) \in \{3/13, 10/13\}$ with minimal risk $19/52 - 3\lambda/4$. -/
theorem aliceBayesRiskReal_coinRand_eq_min_iff_of_gt {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    {lam : ℝ} (hlam : 2 / 13 < lam) :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel hω0 hω1) lam coinPrior = 19 / 52 - 3 / 4 * lam ↔
      ω = 3 / 13 ∨ ω = 10 / 13 := by
  rw [aliceBayesRiskReal_coinRand hω0 hω1 lam]
  constructor
  · intro heq
    split_ifs at heq with h1 h2
    · rw [min_eq_left (by linarith)] at heq; nlinarith
    · cases le_total ω (1 / 2) with
      | inl hle => rw [min_eq_left (by linarith)] at heq; left; linarith
      | inr hge => rw [min_eq_right (by linarith)] at heq; right; linarith
    · rw [min_eq_right (by linarith)] at heq; nlinarith
  · rintro (rfl | rfl) <;> (norm_num; ring)

/-- At the calibrated multiplier $\lambda = 1/3$, taking $\omega = 3/13$ achieves risk $3/26$. -/
theorem aliceBayesRiskReal_coinRand_calibrated_opt :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
      (coinRandKernel (by norm_num : (0 : ℝ) ≤ 3 / 13) (by norm_num : (3 / 13 : ℝ) ≤ 1))
      (1 / 3) coinPrior = 3 / 26 := by
  rw [aliceBayesRiskReal_coinRand]; norm_num

/-- By symmetry, $\omega = 10/13$ also achieves risk $3/26$ at $\lambda = 1/3$. -/
theorem aliceBayesRiskReal_coinRand_calibrated_opt_symm :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
      (coinRandKernel (by norm_num : (0 : ℝ) ≤ 10 / 13) (by norm_num : (10 / 13 : ℝ) ≤ 1))
      (1 / 3) coinPrior = 3 / 26 := by
  rw [aliceBayesRiskReal_coinRand]; norm_num

/-- Strict dominance at $\lambda = 1/3$ (`sections/coin_toss_v6.tex:74`): calibrated randomised
response ($\omega = 3/13$ or $10/13$, risk $3/26$) strictly dominates both full release and null
release (each having risk $1/4$). -/
theorem aliceBayesRiskReal_coinRand_calibrated_strict_dominance :
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel (by norm_num : (0 : ℝ) ≤ 3 / 13) (by norm_num : (3 / 13 : ℝ) ≤ 1))
        (1 / 3) coinPrior <
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (fullRelease Bool) (1 / 3) coinPrior ∧
    aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (coinRandKernel (by norm_num : (0 : ℝ) ≤ 3 / 13) (by norm_num : (3 / 13 : ℝ) ≤ 1))
        (1 / 3) coinPrior <
      aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood
        (nullRelease Bool) (1 / 3) coinPrior := by
  rw [aliceBayesRiskReal_coinRand_calibrated_opt, aliceBayesRiskReal_coin_full,
    aliceBayesRiskReal_coin_null]
  norm_num

end RandomisedResponse

end Papers.arxiv_2603_04199
