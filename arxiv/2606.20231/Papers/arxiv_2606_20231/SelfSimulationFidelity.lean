module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishanu Chattopadhyay, "Thermodynamic
   Measure of Intelligence", arXiv:2606.20231 (v1), https://arxiv.org/abs/2606.20231. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20231.Defs
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

/-!
# Self-Simulation Fidelity Bounds and Binary KL Amplification Bridge

This module formalizes the mathematical bridge between recursive self-simulation fidelity,
rare-valid trajectory probability lift, and path-space Kullback–Leibler divergence in
`arXiv:2606.20231v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.20231».measureReal_le_mul_of_rnDeriv_le` and
  `Papers.«arxiv-2606.20231».mul_measureReal_le_of_le_rnDeriv`: event probability bounds from
  almost-everywhere Radon–Nikodym likelihood-ratio bounds.
* `Papers.«arxiv-2606.20231».rareValidLift_le_of_rnDeriv_le`,
  `Papers.«arxiv-2606.20231».div_le_rvFidelity_of_le_rareValidLift`,
  `Papers.«arxiv-2606.20231».not_le_rareValidLift_of_gt`, and
  `Papers.«arxiv-2606.20231».intelligencePotential_le_of_rnDeriv_le`: necessity of rare-valid
  self-simulation fidelity for simulated lift and intelligence potential under bounded
  true-positive amplification and no unidentified amplification.
* `Papers.«arxiv-2606.20231».le_rareValidLift_of_le_rnDeriv`,
  `Papers.«arxiv-2606.20231».le_rareValidLift_of_one_sub_le_rvFidelity`,
  `Papers.«arxiv-2606.20231».le_intelligencePotential_of_exists_policy`, and
  `Papers.«arxiv-2606.20231».eventually_sub_le_intelligencePotential_of_tendsto_rvFidelity`:
  near-sufficiency of rare-valid fidelity under effective simulated actuation and convergence
  toward the actuation-limited bound `\alpha_{\min} - 1` as fidelity approaches `1`.
* `Papers.«arxiv-2606.20231».eventCoarseGraining`,
  `Papers.«arxiv-2606.20231».klDiv_map_eventCoarseGraining_le`,
  `Papers.«arxiv-2606.20231».ofReal_binaryKLDiv_rareValid_le_klDiv`,
  `Papers.«arxiv-2606.20231».ofReal_binaryKLDiv_rareValidLift_le_klDiv`,
  `Papers.«arxiv-2606.20231».binaryKLDiv_rareValid_le_toReal_klDiv`, and
  `Papers.«arxiv-2606.20231».binaryKLDiv_rareValidLift_le_toReal_klDiv`: binary coarse-graining
  data-processing lower bounds relating rare-valid lift to path-measure Kullback–Leibler
  divergence.
* `Papers.«arxiv-2606.20231».exists_selfSimulationFidelity_kl_witness`: continuous-space joint
  witness on `ℝ` inhabiting all hypotheses of the necessity, near-sufficiency, and binary KL
  bridge theorems simultaneously.

## Source correspondence

* Section II (`sec:selfmodeling`), Theorem 1 (`thm:rv_fidelity_necessity`, Eqs.
  `eq:alpha_max_on_true_positive`, `eq:no_unidentified_amplification`, `eq:rv_necessity_bound`,
  and `eq:rv_necessity_i0`, `main.tex:262-305`) and Appendix A.1 (`main.tex:1423-1474`).
* Section II (`sec:selfmodeling`), Theorem 2 (`thm:rv_fidelity_sufficiency`, Eqs.
  `eq:alpha_min_on_true_positive`, `eq:beta_min_on_missed_valid`,
  `eq:rv_sufficiency_bound_general`, and `eq:rv_sufficiency_bound_epsilon`, `main.tex:310-350`)
  and Appendix A.2 (`main.tex:1475-1520`).
* Section III (`sec:definition`), Lemma 1 (`lem:rare_valid_binary_kl`, Eqs.
  `eq:binary_kl_bridge` and `eq:Idelta_kl_bridge`, `main.tex:400-431`) and Appendix A.5
  (`main.tex:1595-1604`).
-/

public section

namespace Papers.arxiv_2606_20231

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal Topology

/-! ### Radon–Nikodym event mass bounds -/

section LikelihoodRatioBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `P_π ≪ P₀` and `(P_π.rnDeriv P₀ ω).toReal ≤ c` holds `P₀`-almost everywhere on a measurable
set `E`, then `P_π.real E ≤ c * P₀.real E`. -/
theorem measureReal_le_mul_of_rnDeriv_le (P_π P₀ : Measure Ω) [IsFiniteMeasure P_π]
    [IsFiniteMeasure P₀] {E : Set Ω} (hE : MeasurableSet E) (hac : P_π ≪ P₀) {c : ℝ}
    (hc : ∀ᵐ ω ∂P₀, ω ∈ E → (P_π.rnDeriv P₀ ω).toReal ≤ c) :
    P_π.real E ≤ c * P₀.real E := by
  have hint_rn : IntegrableOn (fun ω ↦ (P_π.rnDeriv P₀ ω).toReal) E P₀ :=
    Measure.integrable_toReal_rnDeriv.integrableOn
  have hint_c : IntegrableOn (fun _ : Ω ↦ c) E P₀ := integrableOn_const
  have hae : ∀ᵐ ω ∂(P₀.restrict E), (P_π.rnDeriv P₀ ω).toReal ≤ c :=
    (ae_restrict_iff' hE).mpr hc
  calc
    P_π.real E = ∫ ω in E, (P_π.rnDeriv P₀ ω).toReal ∂P₀ :=
      (Measure.setIntegral_toReal_rnDeriv hac E).symm
    _ ≤ ∫ _ in E, c ∂P₀ := integral_mono_ae hint_rn hint_c hae
    _ = c * P₀.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- If `c ≤ (P_π.rnDeriv P₀ ω).toReal` holds `P₀`-almost everywhere on a measurable set `E`, then
`c * P₀.real E ≤ P_π.real E` without requiring absolute continuity `P_π ≪ P₀`. -/
theorem mul_measureReal_le_of_le_rnDeriv (P_π P₀ : Measure Ω) [IsFiniteMeasure P_π]
    [IsFiniteMeasure P₀] {E : Set Ω} (hE : MeasurableSet E) {c : ℝ}
    (hc : ∀ᵐ ω ∂P₀, ω ∈ E → c ≤ (P_π.rnDeriv P₀ ω).toReal) :
    c * P₀.real E ≤ P_π.real E := by
  have hint_c : IntegrableOn (fun _ : Ω ↦ c) E P₀ := integrableOn_const
  have hint_rn : IntegrableOn (fun ω ↦ (P_π.rnDeriv P₀ ω).toReal) E P₀ :=
    Measure.integrable_toReal_rnDeriv.integrableOn
  have hae : ∀ᵐ ω ∂(P₀.restrict E), c ≤ (P_π.rnDeriv P₀ ω).toReal :=
    (ae_restrict_iff' hE).mpr hc
  calc
    c * P₀.real E = ∫ _ in E, c ∂P₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in E, (P_π.rnDeriv P₀ ω).toReal ∂P₀ := integral_mono_ae hint_c hint_rn hae
    _ ≤ P_π.real E := Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top P_π E)

/-- Decomposition of the real measure of any event `V` across a measurable targetable set `A`:
`P.real V = P.real (A ∩ V) + P.real (V \ A)`. -/
private theorem measureReal_eq_inter_add_diff (P : Measure Ω) [IsFiniteMeasure P] (V : Set Ω)
    {A : Set Ω} (hA : MeasurableSet A) :
    P.real V = P.real (A ∩ V) + P.real (V \ A) := by
  have hm := (measure_inter_add_sdiff V hA (μ := P)).symm
  have hto := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hto
  simpa only [measureReal_def, inter_comm] using hto

/-! ### Necessity of rare-valid self-simulation fidelity -/

/-- Under absolute continuity `P_π ≪ P₀`, bounded amplification `(P_π.rnDeriv P₀).toReal ≤ α_max`
on the true-positive set `A ∩ V`, and no amplification `(P_π.rnDeriv P₀).toReal ≤ 1` on the missed
valid set `V \ A`, the induced rare-valid probability mass satisfies
`P_π.real V ≤ P₀.real V * (1 + (α_max - 1) * rvFidelity P₀ V A)`. -/
theorem measureReal_rareValid_le_of_rnDeriv_le (P_π P₀ : Measure Ω)
    [IsProbabilityMeasure P_π] [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V) (hac : P_π ≪ P₀)
    {α_max : ℝ}
    (hα : ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → (P_π.rnDeriv P₀ ω).toReal ≤ α_max)
    (hmiss : ∀ᵐ ω ∂P₀, ω ∈ V \ A → (P_π.rnDeriv P₀ ω).toReal ≤ 1) :
    P_π.real V ≤ P₀.real V * (1 + (α_max - 1) * rvFidelity P₀ V A) := by
  have htp : P_π.real (A ∩ V) ≤ α_max * P₀.real (A ∩ V) :=
    measureReal_le_mul_of_rnDeriv_le P_π P₀ (hA.inter hV) hac hα
  have hfn : P_π.real (V \ A) ≤ 1 * P₀.real (V \ A) :=
    measureReal_le_mul_of_rnDeriv_le P_π P₀ (hV.diff hA) hac hmiss
  rw [measureReal_inter_eq_mul_rvFidelity P₀ hδ.ne'] at htp
  rw [one_mul, measureReal_diff_eq_mul_one_sub_rvFidelity P₀ hA hδ.ne'] at hfn
  have hdecomp := measureReal_eq_inter_add_diff P_π V hA
  linarith

/-- **Necessity of rare-valid self-simulation fidelity (lift bound).** If `P_π ≪ P₀`, the
Radon–Nikodym derivative is at most `α_max` almost everywhere on `A ∩ V`, and at most `1` almost
everywhere on `V \ A`, then `rareValidLift P_π P₀ V ≤ (α_max - 1) * rvFidelity P₀ V A`. -/
theorem rareValidLift_le_of_rnDeriv_le (P_π P₀ : Measure Ω)
    [IsProbabilityMeasure P_π] [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V) (hac : P_π ≪ P₀)
    {α_max : ℝ}
    (hα : ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → (P_π.rnDeriv P₀ ω).toReal ≤ α_max)
    (hmiss : ∀ᵐ ω ∂P₀, ω ∈ V \ A → (P_π.rnDeriv P₀ ω).toReal ≤ 1) :
    rareValidLift P_π P₀ V ≤ (α_max - 1) * rvFidelity P₀ V A := by
  have hm := measureReal_rareValid_le_of_rnDeriv_le P_π P₀ hV hA hδ hac hα hmiss
  rw [rareValidLift_eq_div_sub_one P_π P₀ hδ.ne']
  have hdiv : P_π.real V / P₀.real V ≤ 1 + (α_max - 1) * rvFidelity P₀ V A := by
    rw [div_le_iff₀ hδ]
    linarith
  linarith

/-- When `1 ≤ α_max`, any policy obeying the true-positive amplification cap `α_max` and no
unidentified amplification on `V \ A` has rare-valid lift at most `α_max - 1`. -/
theorem rareValidLift_le_sub_one_of_rnDeriv_le (P_π P₀ : Measure Ω)
    [IsProbabilityMeasure P_π] [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V) (hac : P_π ≪ P₀)
    {α_max : ℝ} (hα1 : 1 ≤ α_max)
    (hα : ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → (P_π.rnDeriv P₀ ω).toReal ≤ α_max)
    (hmiss : ∀ᵐ ω ∂P₀, ω ∈ V \ A → (P_π.rnDeriv P₀ ω).toReal ≤ 1) :
    rareValidLift P_π P₀ V ≤ α_max - 1 := by
  refine (rareValidLift_le_of_rnDeriv_le P_π P₀ hV hA hδ hac hα hmiss).trans ?_
  exact mul_le_of_le_one_right (sub_nonneg.mpr hα1) (rvFidelity_le_one P₀ V A)

/-- **Necessity of rare-valid self-simulation fidelity (minimum fidelity for target lift).**
If `1 < α_max` and a policy obeying the amplification bounds achieves lift at least `I₀`, then
`I₀ / (α_max - 1) ≤ rvFidelity P₀ V A`. -/
theorem div_le_rvFidelity_of_le_rareValidLift (P_π P₀ : Measure Ω)
    [IsProbabilityMeasure P_π] [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V) (hac : P_π ≪ P₀)
    {α_max I₀ : ℝ} (hα1 : 1 < α_max)
    (hα : ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → (P_π.rnDeriv P₀ ω).toReal ≤ α_max)
    (hmiss : ∀ᵐ ω ∂P₀, ω ∈ V \ A → (P_π.rnDeriv P₀ ω).toReal ≤ 1)
    (hI₀ : I₀ ≤ rareValidLift P_π P₀ V) :
    I₀ / (α_max - 1) ≤ rvFidelity P₀ V A := by
  have hbound := hI₀.trans (rareValidLift_le_of_rnDeriv_le P_π P₀ hV hA hδ hac hα hmiss)
  rwa [div_le_iff₀ (sub_pos.mpr hα1), mul_comm]

/-- Positive target lift `0 < I₀` under bounded amplification `1 < α_max` forces strictly positive
rare-valid self-simulation fidelity together with the quantitative lower bound
`I₀ / (α_max - 1) ≤ rvFidelity P₀ V A`. -/
theorem rvFidelity_pos_of_le_rareValidLift (P_π P₀ : Measure Ω)
    [IsProbabilityMeasure P_π] [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V) (hac : P_π ≪ P₀)
    {α_max I₀ : ℝ} (hα1 : 1 < α_max) (hI₀_pos : 0 < I₀)
    (hα : ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → (P_π.rnDeriv P₀ ω).toReal ≤ α_max)
    (hmiss : ∀ᵐ ω ∂P₀, ω ∈ V \ A → (P_π.rnDeriv P₀ ω).toReal ≤ 1)
    (hI₀ : I₀ ≤ rareValidLift P_π P₀ V) :
    I₀ / (α_max - 1) ≤ rvFidelity P₀ V A ∧ 0 < rvFidelity P₀ V A := by
  have hle := div_le_rvFidelity_of_le_rareValidLift P_π P₀ hV hA hδ hac hα1 hα hmiss hI₀
  exact ⟨hle, (div_pos hI₀_pos (sub_pos.mpr hα1)).trans_le hle⟩

/-- **Impossibility above the amplification budget.** If `1 ≤ α_max` and `α_max - 1 < I₀`, then no
policy satisfying the true-positive cap `α_max` and no unidentified amplification on `V \ A` can
attain lift `I₀`. -/
theorem not_le_rareValidLift_of_gt (P_π P₀ : Measure Ω)
    [IsProbabilityMeasure P_π] [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V) (hac : P_π ≪ P₀)
    {α_max I₀ : ℝ} (hα1 : 1 ≤ α_max) (hI₀ : α_max - 1 < I₀)
    (hα : ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → (P_π.rnDeriv P₀ ω).toReal ≤ α_max)
    (hmiss : ∀ᵐ ω ∂P₀, ω ∈ V \ A → (P_π.rnDeriv P₀ ω).toReal ≤ 1) :
    ¬ (I₀ ≤ rareValidLift P_π P₀ V) := by
  have hcap := rareValidLift_le_sub_one_of_rnDeriv_le P_π P₀ hV hA hδ hac hα1 hα hmiss
  linarith

/-- **Policy-class supremum necessity bound.** Across a nonempty simulated policy class `S`, if
every policy `π ∈ S` induces a probability measure absolutely continuous with respect to `P₀` with
true-positive amplification at most `α_max` and missed-valid amplification at most `1`, then
`intelligencePotential P_sim S P₀ V ≤ (α_max - 1) * rvFidelity P₀ V A`. -/
theorem intelligencePotential_le_of_rnDeriv_le {Pol : Type*} (P_sim : Pol → Measure Ω)
    {S : Set Pol} (hS : S.Nonempty) (P₀ : Measure Ω) [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V)
    (hprob : ∀ π ∈ S, IsProbabilityMeasure (P_sim π))
    (hac : ∀ π ∈ S, P_sim π ≪ P₀) {α_max : ℝ}
    (hα : ∀ π ∈ S, ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → ((P_sim π).rnDeriv P₀ ω).toReal ≤ α_max)
    (hmiss : ∀ π ∈ S, ∀ᵐ ω ∂P₀, ω ∈ V \ A → ((P_sim π).rnDeriv P₀ ω).toReal ≤ 1) :
    intelligencePotential P_sim S P₀ V ≤ (α_max - 1) * rvFidelity P₀ V A := by
  rw [intelligencePotential_le_iff P_sim hS P₀ V
    (bddAbove_image_rareValidLift P_sim S P₀ hprob hδ)]
  intro π hπ
  have _ : IsProbabilityMeasure (P_sim π) := hprob π hπ
  exact rareValidLift_le_of_rnDeriv_le (P_sim π) P₀ hV hA hδ (hac π hπ) (hα π hπ) (hmiss π hπ)

/-- **Policy-class minimum fidelity bound.** If `1 < α_max` and `intelligencePotential` across a
nonempty simulated policy class `S` is at least `I₀`, then
`I₀ / (α_max - 1) ≤ rvFidelity P₀ V A`. -/
theorem div_le_rvFidelity_of_le_intelligencePotential {Pol : Type*} (P_sim : Pol → Measure Ω)
    {S : Set Pol} (hS : S.Nonempty) (P₀ : Measure Ω) [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V)
    (hprob : ∀ π ∈ S, IsProbabilityMeasure (P_sim π))
    (hac : ∀ π ∈ S, P_sim π ≪ P₀) {α_max I₀ : ℝ} (hα1 : 1 < α_max)
    (hα : ∀ π ∈ S, ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → ((P_sim π).rnDeriv P₀ ω).toReal ≤ α_max)
    (hmiss : ∀ π ∈ S, ∀ᵐ ω ∂P₀, ω ∈ V \ A → ((P_sim π).rnDeriv P₀ ω).toReal ≤ 1)
    (hI₀ : I₀ ≤ intelligencePotential P_sim S P₀ V) :
    I₀ / (α_max - 1) ≤ rvFidelity P₀ V A := by
  have hpot := intelligencePotential_le_of_rnDeriv_le P_sim hS P₀ hV hA hδ hprob hac hα hmiss
  have hbound := hI₀.trans hpot
  rwa [div_le_iff₀ (sub_pos.mpr hα1), mul_comm]

/-- **Policy-class impossibility above the amplification budget.** When `1 ≤ α_max` and
`α_max - 1 < I₀`, the intelligence potential over `S` cannot reach `I₀`. -/
theorem not_le_intelligencePotential_of_gt {Pol : Type*} (P_sim : Pol → Measure Ω)
    {S : Set Pol} (hS : S.Nonempty) (P₀ : Measure Ω) [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V)
    (hprob : ∀ π ∈ S, IsProbabilityMeasure (P_sim π))
    (hac : ∀ π ∈ S, P_sim π ≪ P₀) {α_max I₀ : ℝ} (hα1 : 1 ≤ α_max) (hI₀ : α_max - 1 < I₀)
    (hα : ∀ π ∈ S, ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → ((P_sim π).rnDeriv P₀ ω).toReal ≤ α_max)
    (hmiss : ∀ π ∈ S, ∀ᵐ ω ∂P₀, ω ∈ V \ A → ((P_sim π).rnDeriv P₀ ω).toReal ≤ 1) :
    ¬ (I₀ ≤ intelligencePotential P_sim S P₀ V) := by
  have hpot := intelligencePotential_le_of_rnDeriv_le P_sim hS P₀ hV hA hδ hprob hac hα hmiss
  have hcap : (α_max - 1) * rvFidelity P₀ V A ≤ α_max - 1 :=
    mul_le_of_le_one_right (sub_nonneg.mpr hα1) (rvFidelity_le_one P₀ V A)
  linarith

/-! ### Near-sufficiency under effective simulated actuation -/

/-- Lower bound on induced rare-valid probability mass under lower likelihood-ratio bounds `α_min`
on `A ∩ V` and `β_min` on `V \ A`:
`P₀.real V * (α_min * rvFidelity P₀ V A + β_min * (1 - rvFidelity P₀ V A)) ≤ P_π.real V`. -/
theorem mul_le_measureReal_rareValid_of_le_rnDeriv (P_π P₀ : Measure Ω)
    [IsProbabilityMeasure P_π] [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V) {α_min β_min : ℝ}
    (hα : ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → α_min ≤ (P_π.rnDeriv P₀ ω).toReal)
    (hβ : ∀ᵐ ω ∂P₀, ω ∈ V \ A → β_min ≤ (P_π.rnDeriv P₀ ω).toReal) :
    P₀.real V * (α_min * rvFidelity P₀ V A + β_min * (1 - rvFidelity P₀ V A)) ≤ P_π.real V := by
  have htp : α_min * P₀.real (A ∩ V) ≤ P_π.real (A ∩ V) :=
    mul_measureReal_le_of_le_rnDeriv P_π P₀ (hA.inter hV) hα
  have hfn : β_min * P₀.real (V \ A) ≤ P_π.real (V \ A) :=
    mul_measureReal_le_of_le_rnDeriv P_π P₀ (hV.diff hA) hβ
  rw [measureReal_inter_eq_mul_rvFidelity P₀ hδ.ne'] at htp
  rw [measureReal_diff_eq_mul_one_sub_rvFidelity P₀ hA hδ.ne'] at hfn
  have hdecomp := measureReal_eq_inter_add_diff P_π V hA
  linarith

/-- **Near-sufficiency under effective simulated actuation (general fidelity bound).** If a
simulated policy `P_π` amplifies true-positive trajectories in `A ∩ V` by at least `α_min` and
missed valid trajectories in `V \ A` by at least `β_min` (`P₀`-a.e.), then
`α_min * rvFidelity P₀ V A + β_min * (1 - rvFidelity P₀ V A) - 1 ≤ rareValidLift P_π P₀ V`. -/
theorem le_rareValidLift_of_le_rnDeriv (P_π P₀ : Measure Ω)
    [IsProbabilityMeasure P_π] [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V) {α_min β_min : ℝ}
    (hα : ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → α_min ≤ (P_π.rnDeriv P₀ ω).toReal)
    (hβ : ∀ᵐ ω ∂P₀, ω ∈ V \ A → β_min ≤ (P_π.rnDeriv P₀ ω).toReal) :
    α_min * rvFidelity P₀ V A + β_min * (1 - rvFidelity P₀ V A) - 1 ≤
      rareValidLift P_π P₀ V := by
  have hm := mul_le_measureReal_rareValid_of_le_rnDeriv P_π P₀ hV hA hδ hα hβ
  rw [rareValidLift_eq_div_sub_one P_π P₀ hδ.ne']
  have hdiv : α_min * rvFidelity P₀ V A + β_min * (1 - rvFidelity P₀ V A) ≤
      P_π.real V / P₀.real V := by
    rw [le_div_iff₀ hδ]
    linarith
  linarith

/-- **Near-sufficiency under `1 - ε` fidelity.** If `β_min ≤ α_min` and
`1 - ε ≤ rvFidelity P₀ V A`, then
`(α_min - 1) - (α_min - β_min) * ε ≤ rareValidLift P_π P₀ V`. -/
theorem le_rareValidLift_of_one_sub_le_rvFidelity (P_π P₀ : Measure Ω)
    [IsProbabilityMeasure P_π] [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V) {α_min β_min ε : ℝ}
    (hβα : β_min ≤ α_min) (hΦ : 1 - ε ≤ rvFidelity P₀ V A)
    (hα : ∀ᵐ ω ∂P₀, ω ∈ A ∩ V → α_min ≤ (P_π.rnDeriv P₀ ω).toReal)
    (hβ : ∀ᵐ ω ∂P₀, ω ∈ V \ A → β_min ≤ (P_π.rnDeriv P₀ ω).toReal) :
    (α_min - 1) - (α_min - β_min) * ε ≤ rareValidLift P_π P₀ V := by
  have hgen := le_rareValidLift_of_le_rnDeriv P_π P₀ hV hA hδ hα hβ
  have hmono : (α_min - β_min) * (1 - ε) ≤ (α_min - β_min) * rvFidelity P₀ V A :=
    mul_le_mul_of_nonneg_left hΦ (sub_nonneg.mpr hβα)
  linarith

/-- **Policy-class supremum near-sufficiency (general fidelity form).** If a simulated policy class
`S` of probability laws contains at least one policy satisfying the lower likelihood-ratio bounds
`α_min` on `A ∩ V` and `β_min` on `V \ A`, then `intelligencePotential` is bounded below by
`α_min * rvFidelity P₀ V A + β_min * (1 - rvFidelity P₀ V A) - 1`. -/
theorem le_intelligencePotential_of_exists_rnDeriv_le {Pol : Type*} (P_sim : Pol → Measure Ω)
    {S : Set Pol} (P₀ : Measure Ω) [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V)
    (hprob : ∀ π' ∈ S, IsProbabilityMeasure (P_sim π')) {α_min β_min : ℝ}
    (hex : ∃ π ∈ S,
      (∀ᵐ ω ∂P₀, ω ∈ A ∩ V → α_min ≤ ((P_sim π).rnDeriv P₀ ω).toReal) ∧
      (∀ᵐ ω ∂P₀, ω ∈ V \ A → β_min ≤ ((P_sim π).rnDeriv P₀ ω).toReal)) :
    α_min * rvFidelity P₀ V A + β_min * (1 - rvFidelity P₀ V A) - 1 ≤
      intelligencePotential P_sim S P₀ V := by
  rcases hex with ⟨π, hπ, hα, hβ⟩
  have _ : IsProbabilityMeasure (P_sim π) := hprob π hπ
  exact (le_rareValidLift_of_le_rnDeriv (P_sim π) P₀ hV hA hδ hα hβ).trans
    (rareValidLift_le_intelligencePotential P_sim P₀ hπ hprob hδ)

/-- **Policy-class supremum near-sufficiency (`ε`-error form).** When `β_min ≤ α_min`,
`1 - ε ≤ rvFidelity P₀ V A`, and `S` contains an effectively actuating simulated policy,
`(α_min - 1) - (α_min - β_min) * ε ≤ intelligencePotential P_sim S P₀ V`. -/
theorem le_intelligencePotential_of_exists_policy {Pol : Type*} (P_sim : Pol → Measure Ω)
    {S : Set Pol} (P₀ : Measure Ω) [IsProbabilityMeasure P₀] {V A : Set Ω}
    (hV : MeasurableSet V) (hA : MeasurableSet A) (hδ : 0 < P₀.real V)
    (hprob : ∀ π' ∈ S, IsProbabilityMeasure (P_sim π')) {α_min β_min ε : ℝ}
    (hβα : β_min ≤ α_min) (hΦ : 1 - ε ≤ rvFidelity P₀ V A)
    (hex : ∃ π ∈ S,
      (∀ᵐ ω ∂P₀, ω ∈ A ∩ V → α_min ≤ ((P_sim π).rnDeriv P₀ ω).toReal) ∧
      (∀ᵐ ω ∂P₀, ω ∈ V \ A → β_min ≤ ((P_sim π).rnDeriv P₀ ω).toReal)) :
    (α_min - 1) - (α_min - β_min) * ε ≤ intelligencePotential P_sim S P₀ V := by
  rcases hex with ⟨π, hπ, hα, hβ⟩
  have _ : IsProbabilityMeasure (P_sim π) := hprob π hπ
  exact (le_rareValidLift_of_one_sub_le_rvFidelity (P_sim π) P₀ hV hA hδ hβα hΦ hα hβ).trans
    (rareValidLift_le_intelligencePotential P_sim P₀ hπ hprob hδ)

/-- **Asymptotic actuation-limited lower bound as fidelity approaches `1`.** Along any sequence of
simulations whose rare-valid self-simulation fidelity converges to `1` and each of which admits a
policy with lower amplification bounds `(α_min, β_min)`, the intelligence potential eventually
exceeds `(α_min - 1) - η` for every `η > 0`. -/
theorem eventually_sub_le_intelligencePotential_of_tendsto_rvFidelity {Pol : Type*}
    (P_sim : ℕ → Pol → Measure Ω) (S : ℕ → Set Pol) (P₀ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (P₀ n)] (V A : ℕ → Set Ω)
    (hV : ∀ n, MeasurableSet (V n)) (hA : ∀ n, MeasurableSet (A n))
    (hδ : ∀ n, 0 < (P₀ n).real (V n))
    (hprob : ∀ n, ∀ π' ∈ S n, IsProbabilityMeasure (P_sim n π')) {α_min β_min : ℝ}
    (hex : ∀ n, ∃ π ∈ S n,
      (∀ᵐ ω ∂(P₀ n), ω ∈ A n ∩ V n → α_min ≤ ((P_sim n π).rnDeriv (P₀ n) ω).toReal) ∧
      (∀ᵐ ω ∂(P₀ n), ω ∈ V n \ A n → β_min ≤ ((P_sim n π).rnDeriv (P₀ n) ω).toReal))
    (hΦ : Tendsto (fun n ↦ rvFidelity (P₀ n) (V n) (A n)) atTop (𝓝 1))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, (α_min - 1) - η ≤ intelligencePotential (P_sim n) (S n) (P₀ n) (V n) := by
  have hlim : Tendsto
      (fun n ↦ α_min * rvFidelity (P₀ n) (V n) (A n) +
        β_min * (1 - rvFidelity (P₀ n) (V n) (A n)) - 1)
      atTop (𝓝 (α_min - 1)) := by
    have h1 : Tendsto (fun n ↦ α_min * rvFidelity (P₀ n) (V n) (A n)) atTop (𝓝 (α_min * 1)) :=
      hΦ.const_mul α_min
    have h2 : Tendsto (fun n ↦ β_min * (1 - rvFidelity (P₀ n) (V n) (A n))) atTop
        (𝓝 (β_min * (1 - 1))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hΦ).const_mul β_min
    have h3 := (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h3
  have hev : ∀ᶠ n in atTop,
      (α_min - 1) - η <
        α_min * rvFidelity (P₀ n) (V n) (A n) +
          β_min * (1 - rvFidelity (P₀ n) (V n) (A n)) - 1 :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  exact hn.le.trans (le_intelligencePotential_of_exists_rnDeriv_le (P_sim n) (P₀ n)
    (hV n) (hA n) (hδ n) (hprob n) (hex n))

/-- **Exact asymptotic convergence when true-positive amplification is tight.** If every policy in
`S n` satisfies the upper bound `α` on `A n ∩ V n` and `1` on `V n \ A n`, while at least one
policy in `S n` achieves lower bound `α` on `A n ∩ V n` and `β_min` on `V n \ A n`, then
`rvFidelity → 1` drives `intelligencePotential` to `α - 1`. -/
theorem tendsto_intelligencePotential_of_tendsto_rvFidelity {Pol : Type*}
    (P_sim : ℕ → Pol → Measure Ω) (S : ℕ → Set Pol) (P₀ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (P₀ n)] (V A : ℕ → Set Ω)
    (hV : ∀ n, MeasurableSet (V n)) (hA : ∀ n, MeasurableSet (A n))
    (hδ : ∀ n, 0 < (P₀ n).real (V n))
    (hprob : ∀ n, ∀ π' ∈ S n, IsProbabilityMeasure (P_sim n π'))
    (hac : ∀ n, ∀ π ∈ S n, P_sim n π ≪ P₀ n) {α β_min : ℝ}
    (hupper_tp : ∀ n, ∀ π ∈ S n,
      ∀ᵐ ω ∂(P₀ n), ω ∈ A n ∩ V n → ((P_sim n π).rnDeriv (P₀ n) ω).toReal ≤ α)
    (hupper_miss : ∀ n, ∀ π ∈ S n,
      ∀ᵐ ω ∂(P₀ n), ω ∈ V n \ A n → ((P_sim n π).rnDeriv (P₀ n) ω).toReal ≤ 1)
    (hex : ∀ n, ∃ π ∈ S n,
      (∀ᵐ ω ∂(P₀ n), ω ∈ A n ∩ V n → α ≤ ((P_sim n π).rnDeriv (P₀ n) ω).toReal) ∧
      (∀ᵐ ω ∂(P₀ n), ω ∈ V n \ A n → β_min ≤ ((P_sim n π).rnDeriv (P₀ n) ω).toReal))
    (hΦ : Tendsto (fun n ↦ rvFidelity (P₀ n) (V n) (A n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ intelligencePotential (P_sim n) (S n) (P₀ n) (V n)) atTop (𝓝 (α - 1)) := by
  have hlow_lim : Tendsto
      (fun n ↦ α * rvFidelity (P₀ n) (V n) (A n) +
        β_min * (1 - rvFidelity (P₀ n) (V n) (A n)) - 1)
      atTop (𝓝 (α - 1)) := by
    have h1 : Tendsto (fun n ↦ α * rvFidelity (P₀ n) (V n) (A n)) atTop (𝓝 (α * 1)) :=
      hΦ.const_mul α
    have h2 : Tendsto (fun n ↦ β_min * (1 - rvFidelity (P₀ n) (V n) (A n))) atTop
        (𝓝 (β_min * (1 - 1))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hΦ).const_mul β_min
    simpa using (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hup_lim : Tendsto (fun n ↦ (α - 1) * rvFidelity (P₀ n) (V n) (A n)) atTop (𝓝 (α - 1)) := by
    simpa using hΦ.const_mul (α - 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim (fun n ↦ ?_) (fun n ↦ ?_)
  · exact le_intelligencePotential_of_exists_rnDeriv_le (P_sim n) (P₀ n)
      (hV n) (hA n) (hδ n) (hprob n) (hex n)
  · rcases hex n with ⟨π, hπ, _, _⟩
    exact intelligencePotential_le_of_rnDeriv_le (P_sim n) ⟨π, hπ⟩ (P₀ n)
      (hV n) (hA n) (hδ n) (hprob n) (hac n) (hupper_tp n) (hupper_miss n)

end LikelihoodRatioBounds

/-! ### Binary coarse-graining and KL divergence bridge -/

section BinaryKLBridge

/-- Binary coarse-graining map associated with an event `V`, sending trajectories in `V` to `true`
and trajectories in `Vᶜ` to `false`. -/
@[nolint defsWithUnderscore]
noncomputable def eventCoarseGraining {Ω : Type*} (V : Set Ω) (ω : Ω) : Bool :=
  (Classical.propDecidable (ω ∈ V)).decide

theorem eventCoarseGraining_def {Ω : Type*} (V : Set Ω) :
    eventCoarseGraining V = fun ω ↦ (Classical.propDecidable (ω ∈ V)).decide := by
  rfl

@[simp]
theorem eventCoarseGraining_apply {Ω : Type*} (V : Set Ω) (ω : Ω) :
    eventCoarseGraining V ω = (Classical.propDecidable (ω ∈ V)).decide := by
  rfl

theorem eventCoarseGraining_eq_true_iff {Ω : Type*} {V : Set Ω} {ω : Ω} :
    eventCoarseGraining V ω = true ↔ ω ∈ V := by
  rw [eventCoarseGraining_apply]
  exact @decide_eq_true_iff (ω ∈ V) (Classical.propDecidable (ω ∈ V))

theorem eventCoarseGraining_eq_false_iff {Ω : Type*} {V : Set Ω} {ω : Ω} :
    eventCoarseGraining V ω = false ↔ ω ∉ V := by
  rw [eventCoarseGraining_apply]
  exact @decide_eq_false_iff_not (ω ∈ V) (Classical.propDecidable (ω ∈ V))

/-- Indicator factorization of `eventCoarseGraining V` through `(· == 1) ∘ V.indicator 1`. -/
private theorem eventCoarseGraining_eq_comp_indicator {Ω : Type*} (V : Set Ω) :
    eventCoarseGraining V = (fun n : ℕ ↦ n == 1) ∘ V.indicator (fun _ ↦ 1) := by
  classical
  funext ω
  by_cases hω : ω ∈ V <;> simp [hω]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of the binary coarse-graining map `eventCoarseGraining V` when `V` is
measurable. -/
theorem measurable_eventCoarseGraining {V : Set Ω} (hV : MeasurableSet V) :
    Measurable (eventCoarseGraining V) := by
  rw [eventCoarseGraining_eq_comp_indicator]
  have htoBool : Measurable (fun n : ℕ ↦ n == 1) := fun _ _ ↦ trivial
  exact htoBool.comp (measurable_const.indicator hV)

/-- Pushforward of any probability measure `P` along `eventCoarseGraining V` is the Bernoulli
measure on `Bool` with success probability `P.real V`. -/
theorem map_eventCoarseGraining (P : Measure Ω) [IsProbabilityMeasure P] {V : Set Ω}
    (hV : MeasurableSet V) :
    P.map (eventCoarseGraining V) =
      bernoulliMeasure true false ⟨P.real V, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ := by
  rw [eventCoarseGraining_eq_comp_indicator]
  have hind : Measurable (V.indicator (fun _ : Ω ↦ (1 : ℕ))) := measurable_const.indicator hV
  have htoBool : Measurable (fun n : ℕ ↦ n == 1) := fun _ _ ↦ trivial
  rw [← Measure.map_map htoBool hind,
    (hasLaw_indicator_bernoulliMeasure (1 : ℕ) hV.nullMeasurableSet (P := P)).map_eq,
    map_bernoulliMeasure]
  rfl

/-- **Data-processing contraction for binary coarse-graining.** Pushing finite measures `P` and
`P₀` forward to the binary partition `{V, Vᶜ}` cannot increase Kullback–Leibler divergence. -/
theorem klDiv_map_eventCoarseGraining_le (P P₀ : Measure Ω) [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] {V : Set Ω} (hV : MeasurableSet V) :
    klDiv (P.map (eventCoarseGraining V)) (P₀.map (eventCoarseGraining V)) ≤ klDiv P P₀ :=
  klDiv_map_le P P₀ (measurable_eventCoarseGraining hV)

/-- When `0 < P₀.real V < 1`, the Kullback–Leibler divergence between the coarse-grained Bernoulli
laws equals `ENNReal.ofReal (binaryKLDiv (P.real V) (P₀.real V))`. -/
theorem klDiv_map_eventCoarseGraining_eq_ofReal_binaryKLDiv (P P₀ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V : Set Ω}
    (hV : MeasurableSet V) (hδ0 : 0 < P₀.real V) (hδ1 : P₀.real V < 1) :
    klDiv (P.map (eventCoarseGraining V)) (P₀.map (eventCoarseGraining V)) =
      ENNReal.ofReal (binaryKLDiv (P.real V) (P₀.real V)) := by
  rw [map_eventCoarseGraining P hV, map_eventCoarseGraining P₀ hV, ← binaryKL_def,
    binaryKL_of_pos_of_lt_one _ hδ0 hδ1, ← binaryKLDiv_def]

/-- **Rare-valid amplification implies path-measure divergence (`ℝ≥0∞` event-mass form).** For any
probability measures `P, P₀` and measurable event `V` with `0 < P₀.real V < 1`,
`ENNReal.ofReal (binaryKLDiv (P.real V) (P₀.real V)) ≤ klDiv P P₀`. -/
theorem ofReal_binaryKLDiv_rareValid_le_klDiv (P P₀ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V : Set Ω}
    (hV : MeasurableSet V) (hδ0 : 0 < P₀.real V) (hδ1 : P₀.real V < 1) :
    ENNReal.ofReal (binaryKLDiv (P.real V) (P₀.real V)) ≤ klDiv P P₀ := by
  rw [← klDiv_map_eventCoarseGraining_eq_ofReal_binaryKLDiv P P₀ hV hδ0 hδ1]
  exact klDiv_map_eventCoarseGraining_le P P₀ hV

/-- **Rare-valid amplification implies path-measure divergence (`ℝ≥0∞` lift form).** For any
probability measures `P, P₀` and measurable event `V` with `0 < P₀.real V < 1`,
`ENNReal.ofReal (binaryKLDiv (P₀.real V * (1 + rareValidLift P P₀ V)) (P₀.real V)) ≤ klDiv P P₀`. -/
theorem ofReal_binaryKLDiv_rareValidLift_le_klDiv (P P₀ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V : Set Ω}
    (hV : MeasurableSet V) (hδ0 : 0 < P₀.real V) (hδ1 : P₀.real V < 1) :
    ENNReal.ofReal
        (binaryKLDiv (P₀.real V * (1 + rareValidLift P P₀ V)) (P₀.real V)) ≤
      klDiv P P₀ := by
  rw [← measureReal_eq_mul_one_add_rareValidLift P P₀ hδ0.ne']
  exact ofReal_binaryKLDiv_rareValid_le_klDiv P P₀ hV hδ0 hδ1

/-- **Rare-valid amplification implies path-measure divergence (`ℝ` event-mass form).** When
`klDiv P P₀ ≠ ∞` and `0 < P₀.real V < 1`,
`binaryKLDiv (P.real V) (P₀.real V) ≤ (klDiv P P₀).toReal`. -/
theorem binaryKLDiv_rareValid_le_toReal_klDiv (P P₀ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V : Set Ω}
    (hV : MeasurableSet V) (hδ0 : 0 < P₀.real V) (hδ1 : P₀.real V < 1)
    (hkl : klDiv P P₀ ≠ ∞) :
    binaryKLDiv (P.real V) (P₀.real V) ≤ (klDiv P P₀).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hkl).mp (ofReal_binaryKLDiv_rareValid_le_klDiv P P₀ hV hδ0 hδ1)

/-- **Rare-valid amplification implies path-measure divergence (`ℝ` lift form).** When
`klDiv P P₀ ≠ ∞` and `0 < P₀.real V < 1`,
`binaryKLDiv (P₀.real V * (1 + rareValidLift P P₀ V)) (P₀.real V) ≤ (klDiv P P₀).toReal`. -/
theorem binaryKLDiv_rareValidLift_le_toReal_klDiv (P P₀ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V : Set Ω}
    (hV : MeasurableSet V) (hδ0 : 0 < P₀.real V) (hδ1 : P₀.real V < 1)
    (hkl : klDiv P P₀ ≠ ∞) :
    binaryKLDiv (P₀.real V * (1 + rareValidLift P P₀ V)) (P₀.real V) ≤ (klDiv P P₀).toReal := by
  rw [← measureReal_eq_mul_one_add_rareValidLift P P₀ hδ0.ne']
  exact binaryKLDiv_rareValid_le_toReal_klDiv P P₀ hV hδ0 hδ1 hkl

/-- Nonzero rare-valid lift (`rareValidLift P P₀ V ≠ 0`) forces strictly positive path-measure
Kullback–Leibler divergence `0 < klDiv P P₀`. -/
theorem klDiv_pos_of_rareValidLift_ne_zero (P P₀ : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {V : Set Ω}
    (hV : MeasurableSet V) (hδ0 : 0 < P₀.real V) (hδ1 : P₀.real V < 1)
    (hI : rareValidLift P P₀ V ≠ 0) :
    0 < klDiv P P₀ := by
  have hp_ne : P.real V ≠ P₀.real V := by
    intro heq
    apply hI
    rw [rareValidLift_def, heq, sub_self, zero_div]
  have hd_pos : 0 < binaryKLDiv (P.real V) (P₀.real V) :=
    (binaryKLDiv_pos_iff ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨hδ0, hδ1⟩).mpr hp_ne
  exact (ENNReal.ofReal_pos.mpr hd_pos).trans_le
    (ofReal_binaryKLDiv_rareValid_le_klDiv P P₀ hV hδ0 hδ1)

end BinaryKLBridge

/-! ### Joint continuous-space non-vacuity witness -/

section NonVacuity

private noncomputable def witnessBaseline : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

private instance instIsProbabilityMeasureWitnessBaseline :
    IsProbabilityMeasure witnessBaseline := by
  refine ⟨?_⟩
  rw [witnessBaseline, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

private noncomputable def witnessWeight (x : ℝ) : ℝ≥0∞ :=
  if x ∈ Ioc (1 / 8 : ℝ) (1 / 4) then 2
  else if x ∈ Ioc (1 / 4 : ℝ) (1 / 2) then ENNReal.ofReal (1 / 2)
  else 1

private theorem measurable_witnessWeight : Measurable witnessWeight := by
  unfold witnessWeight
  exact Measurable.ite measurableSet_Ioc measurable_const
    (Measurable.ite measurableSet_Ioc measurable_const measurable_const)

private theorem witnessBaseline_apply_sub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    witnessBaseline (Ioc a b) = ENNReal.ofReal (b - a) := by
  have hsub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc ha hb
  rw [witnessBaseline, Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hsub,
    Real.volume_Ioc]

private noncomputable def witnessPolicy : Measure ℝ :=
  witnessBaseline.withDensity witnessWeight

private theorem witnessPolicy_univ : witnessPolicy univ = 1 := by
  have hpart1 : Ioc (0 : ℝ) 1 = Ioc 0 (1 / 2) ∪ Ioc (1 / 2) 1 :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hpart2 : Ioc (0 : ℝ) (1 / 2) = Ioc 0 (1 / 4) ∪ Ioc (1 / 4) (1 / 2) :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hpart3 : Ioc (0 : ℝ) (1 / 4) = Ioc 0 (1 / 8) ∪ Ioc (1 / 8) (1 / 4) :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hd1 : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hd2 : Disjoint (Ioc (0 : ℝ) (1 / 4)) (Ioc (1 / 4) (1 / 2)) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hd3 : Disjoint (Ioc (0 : ℝ) (1 / 8)) (Ioc (1 / 8) (1 / 4)) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hnull_base : witnessBaseline (Ioc (0 : ℝ) 1)ᶜ = 0 := by
    rw [witnessBaseline, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self,
      measure_empty]
  have hnull_pol : witnessPolicy (Ioc (0 : ℝ) 1)ᶜ = 0 :=
    withDensity_absolutelyContinuous witnessBaseline witnessWeight hnull_base
  have huniv : witnessPolicy univ = witnessPolicy (Ioc (0 : ℝ) 1) := by
    have hm := (measure_add_measure_compl (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
      (μ := witnessPolicy)).symm
    rw [hnull_pol, add_zero] at hm
    exact hm
  have h_e1 : witnessPolicy (Ioc (0 : ℝ) (1 / 8)) = ENNReal.ofReal (1 / 8) := by
    rw [witnessPolicy, withDensity_apply _ measurableSet_Ioc]
    have hcongr : EqOn witnessWeight (fun _ ↦ (1 : ℝ≥0∞)) (Ioc (0 : ℝ) (1 / 8)) := by
      intro x hx
      unfold witnessWeight
      rcases hx with ⟨hx0, hx1⟩
      split_ifs with h1 h2
      · rcases h1 with ⟨h1l, _⟩; linarith
      · rcases h2 with ⟨h2l, _⟩; linarith
      · rfl
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_one,
      witnessBaseline_apply_sub (by norm_num) (by norm_num)]
    norm_num
  have h_e2 : witnessPolicy (Ioc (1 / 8 : ℝ) (1 / 4)) = ENNReal.ofReal (1 / 4) := by
    rw [witnessPolicy, withDensity_apply _ measurableSet_Ioc]
    have hcongr : EqOn witnessWeight (fun _ ↦ (2 : ℝ≥0∞)) (Ioc (1 / 8 : ℝ) (1 / 4)) := by
      intro x hx
      unfold witnessWeight
      split_ifs with h1
      · rfl
      · exact False.elim (h1 hx)
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const,
      witnessBaseline_apply_sub (by norm_num) (by norm_num),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h_e3 : witnessPolicy (Ioc (1 / 4 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 8) := by
    rw [witnessPolicy, withDensity_apply _ measurableSet_Ioc]
    have hcongr : EqOn witnessWeight (fun _ ↦ ENNReal.ofReal (1 / 2))
        (Ioc (1 / 4 : ℝ) (1 / 2)) := by
      intro x hx
      unfold witnessWeight
      split_ifs with h1
      · rcases hx with ⟨hxl, _⟩; rcases h1 with ⟨_, h1r⟩; linarith
      · rfl
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const,
      witnessBaseline_apply_sub (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h_e4 : witnessPolicy (Ioc (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    rw [witnessPolicy, withDensity_apply _ measurableSet_Ioc]
    have hcongr : EqOn witnessWeight (fun _ ↦ (1 : ℝ≥0∞)) (Ioc (1 / 2 : ℝ) 1) := by
      intro x hx
      unfold witnessWeight
      rcases hx with ⟨hxl, _⟩
      split_ifs with h1 h2
      · rcases h1 with ⟨_, h1r⟩; linarith
      · rcases h2 with ⟨_, h2r⟩; linarith
      · rfl
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_one,
      witnessBaseline_apply_sub (by norm_num) (by norm_num)]
    norm_num
  rw [huniv, hpart1, measure_union hd1 measurableSet_Ioc,
    hpart2, measure_union hd2 measurableSet_Ioc,
    hpart3, measure_union hd3 measurableSet_Ioc,
    h_e1, h_e2, h_e3, h_e4, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private instance instIsProbabilityMeasureWitnessPolicy :
    IsProbabilityMeasure witnessPolicy :=
  ⟨witnessPolicy_univ⟩

/-- Continuous-space joint non-vacuity witness on `ℝ` simultaneously satisfying all hypotheses of
the fidelity necessity, near-sufficiency, and binary KL bridge theorems with nontrivial fidelity
`0 < rvFidelity P₀ V A < 1`, positive rare-valid lift, and `0 < klDiv P_π P₀ < ∞`. -/
theorem exists_selfSimulationFidelity_kl_witness :
    ∃ (P₀ P_π : Measure ℝ) (V A : Set ℝ) (α_min α_max β_min : ℝ),
      IsProbabilityMeasure P₀ ∧
      IsProbabilityMeasure P_π ∧
      MeasurableSet V ∧
      MeasurableSet A ∧
      0 < P₀.real V ∧
      P₀.real V < 1 ∧
      0 < rvFidelity P₀ V A ∧
      rvFidelity P₀ V A < 1 ∧
      P_π ≪ P₀ ∧
      1 < α_min ∧
      α_min ≤ α_max ∧
      0 ≤ β_min ∧
      β_min ≤ α_min ∧
      (∀ᵐ ω ∂P₀, ω ∈ A ∩ V → (P_π.rnDeriv P₀ ω).toReal ≤ α_max) ∧
      (∀ᵐ ω ∂P₀, ω ∈ V \ A → (P_π.rnDeriv P₀ ω).toReal ≤ 1) ∧
      (∀ᵐ ω ∂P₀, ω ∈ A ∩ V → α_min ≤ (P_π.rnDeriv P₀ ω).toReal) ∧
      (∀ᵐ ω ∂P₀, ω ∈ V \ A → β_min ≤ (P_π.rnDeriv P₀ ω).toReal) ∧
      0 < rareValidLift P_π P₀ V ∧
      0 < klDiv P_π P₀ ∧
      klDiv P_π P₀ < ∞ := by
  refine ⟨witnessBaseline, witnessPolicy, Ioc 0 (1 / 4), Ioc (1 / 8) (3 / 8), 2, 2, 1,
    inferInstance, inferInstance, measurableSet_Ioc, measurableSet_Ioc, ?_⟩
  have hV_mass : witnessBaseline.real (Ioc 0 (1 / 4)) = 1 / 4 := by
    rw [measureReal_def, witnessBaseline_apply_sub (by norm_num) (by norm_num)]
    norm_num
  have hAV_eq : Ioc (1 / 8 : ℝ) (3 / 8) ∩ Ioc 0 (1 / 4) = Ioc (1 / 8) (1 / 4) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc]
    refine ⟨fun hx ↦ ⟨hx.1.1, hx.2.2⟩, fun hx ↦ ⟨⟨hx.1, by linarith⟩, ⟨by linarith, hx.2⟩⟩⟩
  have hVA_sub : Ioc (0 : ℝ) (1 / 4) \ Ioc (1 / 8) (3 / 8) ⊆ Ioc 0 (1 / 8) := by
    intro x hx
    simp only [Set.mem_sdiff, mem_Ioc, not_and_or, not_lt, not_le] at hx ⊢
    rcases hx with ⟨⟨hx0, hx1⟩, hx2 | hx2⟩
    · exact ⟨hx0, hx2⟩
    · linarith
  have hΦ_val : rvFidelity witnessBaseline (Ioc 0 (1 / 4)) (Ioc (1 / 8) (3 / 8)) = 1 / 2 := by
    rw [rvFidelity_def, hAV_eq, hV_mass, measureReal_def,
      witnessBaseline_apply_sub (by norm_num) (by norm_num)]
    norm_num
  have hac : witnessPolicy ≪ witnessBaseline :=
    withDensity_absolutelyContinuous witnessBaseline witnessWeight
  have hrn : witnessPolicy.rnDeriv witnessBaseline =ᵐ[witnessBaseline] witnessWeight :=
    witnessBaseline.rnDeriv_withDensity measurable_witnessWeight
  have hae_tp_le : ∀ᵐ ω ∂witnessBaseline,
      ω ∈ Ioc (1 / 8 : ℝ) (3 / 8) ∩ Ioc 0 (1 / 4) →
        (witnessPolicy.rnDeriv witnessBaseline ω).toReal ≤ 2 := by
    filter_upwards [hrn] with ω hω hmem
    rw [hAV_eq] at hmem
    rw [hω]
    unfold witnessWeight
    split_ifs with h1
    · norm_num
    · exact False.elim (h1 hmem)
  have hae_tp_ge : ∀ᵐ ω ∂witnessBaseline,
      ω ∈ Ioc (1 / 8 : ℝ) (3 / 8) ∩ Ioc 0 (1 / 4) →
        2 ≤ (witnessPolicy.rnDeriv witnessBaseline ω).toReal := by
    filter_upwards [hrn] with ω hω hmem
    rw [hAV_eq] at hmem
    rw [hω]
    unfold witnessWeight
    split_ifs with h1
    · norm_num
    · exact False.elim (h1 hmem)
  have hae_miss_le : ∀ᵐ ω ∂witnessBaseline,
      ω ∈ Ioc (0 : ℝ) (1 / 4) \ Ioc (1 / 8) (3 / 8) →
        (witnessPolicy.rnDeriv witnessBaseline ω).toReal ≤ 1 := by
    filter_upwards [hrn] with ω hω hmem
    rcases hVA_sub hmem with ⟨h0, h18⟩
    rw [hω]
    unfold witnessWeight
    split_ifs with h1 h2
    · rcases h1 with ⟨h1l, _⟩; linarith
    · rcases h2 with ⟨h2l, _⟩; linarith
    · norm_num
  have hae_miss_ge : ∀ᵐ ω ∂witnessBaseline,
      ω ∈ Ioc (0 : ℝ) (1 / 4) \ Ioc (1 / 8) (3 / 8) →
        1 ≤ (witnessPolicy.rnDeriv witnessBaseline ω).toReal := by
    filter_upwards [hrn] with ω hω hmem
    rcases hVA_sub hmem with ⟨h0, h18⟩
    rw [hω]
    unfold witnessWeight
    split_ifs with h1 h2
    · rcases h1 with ⟨h1l, _⟩; linarith
    · rcases h2 with ⟨h2l, _⟩; linarith
    · norm_num
  have hlift_ge := le_rareValidLift_of_le_rnDeriv witnessPolicy witnessBaseline
    (V := Ioc 0 (1 / 4)) (A := Ioc (1 / 8) (3 / 8))
    measurableSet_Ioc measurableSet_Ioc (by linarith) hae_tp_ge hae_miss_ge
  have hlift_pos : 0 < rareValidLift witnessPolicy witnessBaseline (Ioc 0 (1 / 4)) := by
    rw [hΦ_val] at hlift_ge
    linarith
  have hkl_pos : 0 < klDiv witnessPolicy witnessBaseline :=
    klDiv_pos_of_rareValidLift_ne_zero witnessPolicy witnessBaseline measurableSet_Ioc
      (by linarith) (by linarith) hlift_pos.ne'
  have hkl_lt : klDiv witnessPolicy witnessBaseline < ∞ := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    let M : ℝ := max (klFun 2) (max (klFun (1 / 2)) (klFun 1))
    have hbound : ∀ᵐ ω ∂witnessBaseline,
        ENNReal.ofReal (klFun (witnessPolicy.rnDeriv witnessBaseline ω).toReal) ≤
          ENNReal.ofReal M := by
      filter_upwards [hrn] with ω hω
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hω]
      unfold witnessWeight
      split_ifs
      · simp [M]
      · have hto : (ENNReal.ofReal (1 / 2)).toReal = 1 / 2 := by norm_num
        rw [hto]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · simp [M]
    calc
      ∫⁻ ω, ENNReal.ofReal (klFun (witnessPolicy.rnDeriv witnessBaseline ω).toReal)
          ∂witnessBaseline
        ≤ ∫⁻ _, ENNReal.ofReal M ∂witnessBaseline := lintegral_mono_ae hbound
      _ = ENNReal.ofReal M * witnessBaseline univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine ⟨by linarith, by linarith, by linarith, by linarith, hac, by norm_num, le_rfl,
    by norm_num, by norm_num, hae_tp_le, hae_miss_le, hae_tp_ge, hae_miss_ge,
    hlift_pos, hkl_pos, hkl_lt⟩

end NonVacuity

end Papers.arxiv_2606_20231
