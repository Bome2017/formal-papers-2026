module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Better Privacy Guarantees
   for Larger Groups", arXiv:2607.14406 (v1), https://arxiv.org/abs/2607.14406. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2607_14406.Problem

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2607_14406.TwoCountLower
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Error--Information Inequality and Many-Count Lower Bounds

Information-theoretic many-count lower bounds on count-dependent group-wise zCDP budgets for
mechanisms satisfying relative expected absolute error $r \in (0, 1)$ at positive counts, proved
under standard Lean axioms:

1. **Error--information inequality**: any real estimator $\widetilde{J}(Y)$ of a finitely
   supported integer random variable $J$ with expected absolute error $D$ forces mutual information
   $I(J; Y) \ge H(J) - \log(2e(D + 1/4))$, proved via independent $[-1/2, 1/2]$ dithering and the
   Donsker--Varadhan variational comparison against a Laplace density.
2. **General many-count inequality**: combining quadratic group-privacy KL bounds along
   replicated datasets with the error--information lower bound yields
   $v(n) \ge \pos{H(J) - \log(2e(r(n + \mathbb{E}J) + 1/4))} / \mathbb{E}(J - j_\star)^2$ for
   every $n \ge 1$ and every finitely supported prior $J$ on $\mathbb{N}$.
3. **Uniform-prior bounds and small-$r$ constant**: instantiating $J$ uniformly on
   $\{0, \ldots, K - 1\}$ with odd $K \ge 3$ and $j_\star = (K - 1)/2$ gives explicit finite and
   asymptotic lower bounds, peaking at $3/(2e^3)$ in the $r \downarrow 0$ limit.

## Main declarations

- `Papers.«arxiv-2607.14406».error_information_ineq`,
  `Papers.«arxiv-2607.14406».error_information_ineq_toReal`: absolute-error mutual information lower
  bound via uniform dithering and Laplace comparison.
- `Papers.«arxiv-2607.14406».many_count_lower_bound`: general many-count lower bound on $v(n)$ for
  arbitrary finitely supported priors $J$ on $\mathbb{N}$.
- `Papers.«arxiv-2607.14406».uniform_many_count_lower_bound`,
  `Papers.«arxiv-2607.14406».uniform_many_count_asymptotic`: finite-sample and asymptotic uniform
  many-count lower bounds.
- `Papers.«arxiv-2607.14406».uniform_many_count_small_r`,
  `Papers.«arxiv-2607.14406».uniform_many_count_limit_le_three_div_two_exp_three`,
  `Papers.«arxiv-2607.14406».uniform_many_count_limit_attained`: $r \downarrow 0$ limit and exact
  upper bound $3/(2e^3)$ attained at $a = 2e^{3/2}$.

## Source correspondence

From `main.tex` (`arXiv:2607.14406v1`), Sections 6.2--6.3 (lines
625--814):
- `\label[lemma]{lem:error-information}`, `\eqref{eq:error-information}` (lines 629--679):
  `error_information_ineq`, `error_information_ineq_toReal`.
- `\label[theorem]{thm:manycount}`, `\eqref{eq:general-many-count}` (lines 683--758):
  `many_count_lower_bound`.
- `\label[corollary]{cor:uniform-lower}`, `\eqref{eq:uniform-finite}` (lines 766--795):
  `uniform_many_count_lower_bound`.
- `\eqref{eq:uniform-asymptotic}` (lines 797--806): `uniform_many_count_asymptotic`.
- `\eqref{eq:uniform-constant}` (lines 807--813): `uniform_many_count_small_r`,
  `uniform_many_count_limit_le_three_div_two_exp_three`, `uniform_many_count_limit_attained`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_14406

/-! ### Absolute error forces information via uniform dithering -/

section ErrorInformation

private noncomputable def uniformDitherMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))

private lemma isProbabilityMeasure_uniformDitherMeasure :
    IsProbabilityMeasure uniformDitherMeasure :=
  ⟨by rw [uniformDitherMeasure, Measure.restrict_apply .univ, Set.univ_inter, Real.volume_Ioc]
      norm_num⟩

private lemma integrable_and_integral_abs_uniformDitherMeasure :
    Integrable (fun u : ℝ ↦ |u|) uniformDitherMeasure ∧
      ∫ u : ℝ, |u| ∂uniformDitherMeasure = 1 / 4 := by
  have _ := isProbabilityMeasure_uniformDitherMeasure
  refine ⟨Integrable.of_bound continuous_abs.aestronglyMeasurable (1 / 2) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  · rw [uniformDitherMeasure,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      ← intervalIntegral.integral_add_adjacent_intervals
        (continuous_abs.intervalIntegrable (-1 / 2) 0)
        (continuous_abs.intervalIntegrable 0 (1 / 2)),
      intervalIntegral.integral_congr fun u hu ↦ abs_of_nonpos (by
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hu; exact hu.2),
      intervalIntegral.integral_congr fun u hu ↦ abs_of_nonneg (by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu; exact hu.1),
      intervalIntegral.integral_neg, integral_id, integral_id]
    norm_num

private lemma mutualInfoRV_dither_le {Ω Y_space : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y_space] (P : Measure Ω) [IsProbabilityMeasure P]
    {J : Ω → ℤ} (hJ : Measurable J) {Y : Ω → Y_space} (hY : Measurable Y)
    {J_tilde : Y_space → ℝ} (hJt : Measurable J_tilde) :
    mutualInfoRV (fun p : Ω × ℝ ↦ (J p.1 : ℝ) + p.2) (fun p : Ω × ℝ ↦ J_tilde (Y p.1))
      (P.prod uniformDitherMeasure) ≤ mutualInfoRV J Y P := by
  classical
  have _ := isProbabilityMeasure_uniformDitherMeasure
  let P' := P.prod uniformDitherMeasure
  let fX : ℤ × ℝ → ℝ := fun q ↦ (q.1 : ℝ) + q.2
  have hfX : Measurable fX := (measurable_from_top.comp measurable_fst).add measurable_snd
  have hgJU : Measurable (fun p : Ω × ℝ ↦ (J p.1, p.2)) :=
    (hJ.comp measurable_fst).prodMk measurable_snd
  have hgY : Measurable (fun p : Ω × ℝ ↦ Y p.1) := hY.comp measurable_fst
  refine (mutualInfoRV_comp_le (P := P') hgJU.aemeasurable hgY.aemeasurable hfX hJt).trans_eq ?_
  let e : (ℤ × ℝ) × Y_space ≃ᵐ (ℤ × Y_space) × ℝ :=
    { toFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
      measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst) }
  let μ : Measure (ℤ × Y_space) := P.map fun ω ↦ (J ω, Y ω)
  let τ : Measure ((ℤ × ℝ) × Y_space) := P'.map fun p ↦ ((J p.1, p.2), Y p.1)
  have hτ_eq : τ = (μ.prod uniformDitherMeasure).map e.symm := by
    have hpm : μ.prod uniformDitherMeasure = P'.map (Prod.map (fun ω ↦ (J ω, Y ω)) id) := by
      rw [← Measure.map_id (μ := uniformDitherMeasure),
        Measure.map_prod_map P uniformDitherMeasure (hJ.prodMk hY) measurable_id]
    rw [hpm, Measure.map_map e.symm.measurable ((hJ.prodMk hY).prodMap measurable_id)]; rfl
  have hτ_fst : τ.fst = (P.map J).prod uniformDitherMeasure := by
    rw [Measure.fst, Measure.map_map measurable_fst (hgJU.prodMk hgY)]
    change P'.map (Prod.map J id) = _
    rw [← Measure.map_id (μ := uniformDitherMeasure),
      Measure.map_prod_map P uniformDitherMeasure hJ measurable_id]
  have hτ_snd : τ.snd = P.map Y := by
    rw [Measure.snd, Measure.map_map measurable_snd (hgJU.prodMk hgY)]
    change P'.map (Y ∘ Prod.fst) = _
    rw [← Measure.map_map hY measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hmarg_eq : τ.fst.prod τ.snd = ((μ.fst.prod μ.snd).prod uniformDitherMeasure).map e.symm := by
    have h1 : μ.fst = P.map J := by
      rw [Measure.fst, Measure.map_map measurable_fst (hJ.prodMk hY)]; rfl
    have h2 : μ.snd = P.map Y := by
      rw [Measure.snd, Measure.map_map measurable_snd (hJ.prodMk hY)]; rfl
    rw [hτ_fst, hτ_snd, h1, h2]
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply e.symm.measurable (hs.prod ht),
      Measure.prod_apply (e.symm.measurable (hs.prod ht))]
    have hpre : ∀ x : ℤ × Y_space, (Prod.mk x ⁻¹' (e.symm ⁻¹' (s ×ˢ t))) =
        if x.2 ∈ t then {u : ℝ | (x.1, u) ∈ s} else ∅ := fun x ↦ by
      ext u; by_cases hxt : x.2 ∈ t <;> simp [e, hxt]
    simp_rw [hpre]
    have hmu : Measurable fun z : ℤ ↦ uniformDitherMeasure {u : ℝ | (z, u) ∈ s} :=
      measurable_from_top
    have hset_t : MeasurableSet {p : ℤ × Y_space | p.2 ∈ t} := measurable_snd ht
    have hite_f : ∀ p : ℤ × Y_space,
        uniformDitherMeasure (if p.2 ∈ t then {u : ℝ | (p.1, u) ∈ s} else ∅) =
        if p.2 ∈ t then uniformDitherMeasure {u : ℝ | (p.1, u) ∈ s} else 0 :=
      fun p ↦ by by_cases hp : p.2 ∈ t <;> simp [hp]
    simp_rw [hite_f]
    rw [MeasureTheory.lintegral_prod
      (fun p : ℤ × Y_space ↦ if p.2 ∈ t then uniformDitherMeasure {u : ℝ | (p.1, u) ∈ s} else 0)
      (Measurable.ite hset_t (hmu.comp measurable_fst) measurable_const).aemeasurable]
    have hinner : ∀ z : ℤ, (∫⁻ y : Y_space,
        (if y ∈ t then uniformDitherMeasure {u : ℝ | (z, u) ∈ s} else 0) ∂(P.map Y)) =
        (P.map Y) t * uniformDitherMeasure {u : ℝ | (z, u) ∈ s} := fun z ↦ by
      have hite : (fun y : Y_space ↦
          (if y ∈ t then uniformDitherMeasure {u : ℝ | (z, u) ∈ s} else 0)) =
          t.indicator (fun _ ↦ uniformDitherMeasure {u : ℝ | (z, u) ∈ s}) := by
        ext y; by_cases hy : y ∈ t <;> simp [hy]
      rw [hite, lintegral_indicator ht, setLIntegral_const, mul_comm]
    simp_rw [hinner]
    rw [lintegral_const_mul _ hmu, Measure.prod_apply hs, mul_comm]; rfl
  have hkl_eq : ∀ {ν₁ ν₂ : Measure ((ℤ × Y_space) × ℝ)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      klDiv (ν₁.map e.symm) (ν₂.map e.symm) = klDiv ν₁ ν₂ := fun {ν₁ ν₂} _ _ ↦ by
    refine le_antisymm (klDiv_map_le ν₁ ν₂ e.symm.measurable) ?_
    have h := klDiv_map_le (ν₁.map e.symm) (ν₂.map e.symm) e.measurable
    simpa only [Measure.map_map e.measurable e.symm.measurable,
      MeasurableEquiv.self_comp_symm, Measure.map_id] using h
  rw [mutualInfoRV_def, mutualInfo_def]
  change klDiv τ (τ.fst.prod τ.snd) = _
  rw [hmarg_eq, hτ_eq, hkl_eq, Measure.klDiv_prod_left, measure_univ, one_mul,
    ← mutualInfo_def, ← mutualInfoRV_def]

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private noncomputable def ditheredDensity (μ : Measure ℤ) (S_pos : Finset ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ S_pos, μ.real {j} * (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator 1 x

private lemma ditheredDensity_nonneg (μ : Measure ℤ) (S_pos : Finset ℤ) (x : ℝ) :
    0 ≤ ditheredDensity μ S_pos x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (Set.indicator_nonneg (by simp) _)

private lemma measurable_ditheredDensity (μ : Measure ℤ) (S_pos : Finset ℤ) :
    Measurable (ditheredDensity μ S_pos) :=
  Finset.measurable_sum S_pos fun _ _ ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Ioc)

private lemma ditheredDensity_eq_at (μ : Measure ℤ) {S_pos : Finset ℤ} {j : ℤ}
    (hj : j ∈ S_pos) {u : ℝ} (hu : u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    ditheredDensity μ S_pos ((j : ℝ) + u) = μ.real {j} := by
  have hmem : (j : ℝ) + u ∈ Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2) :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hdisj : ∀ j' ∈ S_pos, j' ≠ j →
      (j : ℝ) + u ∉ Set.Ioc ((j' : ℝ) - 1 / 2) ((j' : ℝ) + 1 / 2) := fun j' _ hne hmem' ↦ by
    have h1 : j' < j + 1 := by
      rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [hmem'.1, hmem.2]
    have h2 : j < j' + 1 := by
      rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [hmem.1, hmem'.2]
    exact hne (by omega)
  rw [ditheredDensity, Finset.sum_eq_single j
    (fun j' hj' hne ↦ by rw [Set.indicator_of_notMem (hdisj j' hj' hne), mul_zero])
    (fun hnot ↦ absurd hj hnot), Set.indicator_of_mem hmem, Pi.one_apply, mul_one]

private lemma map_dither_eq_withDensity (μ : Measure ℤ) [IsProbabilityMeasure μ]
    {S_pos : Finset ℤ} (hS : ∀ᵐ j ∂μ, j ∈ S_pos) :
    (μ.prod uniformDitherMeasure).map (fun q : ℤ × ℝ ↦ (q.1 : ℝ) + q.2) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ditheredDensity μ S_pos x)) := by
  have _ := isProbabilityMeasure_uniformDitherMeasure
  have hq : Measurable (fun q : ℤ × ℝ ↦ (q.1 : ℝ) + q.2) :=
    (measurable_from_top.comp measurable_fst).add measurable_snd
  ext s hs
  rw [Measure.map_apply hq hs, Measure.prod_apply (hq hs), withDensity_apply _ hs]
  have htrans : ∀ j : ℤ, uniformDitherMeasure {u : ℝ | (j : ℝ) + u ∈ s} =
      ∫⁻ x in s, (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator 1 x ∂volume := fun j ↦ by
    let T : ℝ → ℝ := fun u ↦ (j : ℝ) + u
    have hT : Measurable T := measurable_const_add (j : ℝ)
    have hs_pre : MeasurableSet {u : ℝ | (j : ℝ) + u ∈ s} := hT hs
    have hpre : {u : ℝ | (j : ℝ) + u ∈ s} ∩ Set.Ioc (-1 / 2 : ℝ) (1 / 2) =
        T ⁻¹' (s ∩ Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioc, T]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, ⟨by linarith, by linarith⟩⟩
    rw [uniformDitherMeasure, Measure.restrict_apply hs_pre, hpre,
      ← Measure.map_apply hT (hs.inter measurableSet_Ioc),
      (measurePreserving_add_left volume (j : ℝ)).map_eq,
      Set.inter_comm, ← Measure.restrict_apply measurableSet_Ioc,
      ← lintegral_indicator_one measurableSet_Ioc]
  have hae : (fun j : ℤ ↦ uniformDitherMeasure {u : ℝ | (j : ℝ) + u ∈ s}) =ᵐ[μ]
      fun k ↦ ∑ j ∈ S_pos, ({j} : Set ℤ).indicator
        (fun _ ↦ uniformDitherMeasure {u : ℝ | (j : ℝ) + u ∈ s}) k := by
    filter_upwards [hS] with k hk
    rw [Finset.sum_eq_single k
      (fun j _ hne ↦ Set.indicator_of_notMem (s := {j}) (fun hm : k = j ↦ hne hm.symm) _)
      (fun hnot ↦ absurd hk hnot), Set.indicator_of_mem rfl]
  have h_eq : (∫⁻ x : ℤ, uniformDitherMeasure (Prod.mk x ⁻¹' (fun q ↦ ↑q.1 + q.2) ⁻¹' s) ∂μ) =
      ∫⁻ j : ℤ, uniformDitherMeasure {u : ℝ | (j : ℝ) + u ∈ s} ∂μ := rfl
  rw [h_eq, lintegral_congr_ae hae, lintegral_sum_finset μ S_pos _ fun j _ ↦
    measurable_const.indicator (measurableSet_singleton j)]
  have hlhs : (∑ j ∈ S_pos, ∫⁻ k : ℤ, ({j} : Set ℤ).indicator
      (fun _ ↦ uniformDitherMeasure {u : ℝ | (j : ℝ) + u ∈ s}) k ∂μ) =
      ∑ j ∈ S_pos, μ {j} *
        ∫⁻ x in s, (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator 1 x ∂volume :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [lintegral_indicator (measurableSet_singleton j), setLIntegral_const, mul_comm, htrans j]
  have hrhs : (∫⁻ x in s, ENNReal.ofReal (ditheredDensity μ S_pos x) ∂volume) =
      ∑ j ∈ S_pos, μ {j} *
        ∫⁻ x in s, (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator 1 x ∂volume := by
    have hsum : ∀ x : ℝ, ENNReal.ofReal (ditheredDensity μ S_pos x) =
        ∑ j ∈ S_pos, μ {j} *
          (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator 1 x := fun x ↦ by
      rw [ditheredDensity, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg measureReal_nonneg (Set.indicator_nonneg (by simp) _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
      by_cases hx : x ∈ Set.Ioc ((j : ℝ) - 2⁻¹) ((j : ℝ) + 2⁻¹) <;> simp [hx]
    simp_rw [hsum]
    rw [lintegral_sum_finset (volume.restrict s) S_pos
      (fun j x ↦ μ {j} * (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator 1 x)
      fun j _ ↦ measurable_const.mul (measurable_const.indicator measurableSet_Ioc)]
    exact Finset.sum_congr rfl fun j _ ↦
      lintegral_const_mul _ (measurable_const.indicator measurableSet_Ioc)
  rw [hlhs, hrhs]

private lemma error_information_ae {Ω Y_space : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y_space] (P : Measure Ω) [IsProbabilityMeasure P]
    {J : Ω → ℤ} (hJ_meas : Measurable J) (hJ_fin : ∃ S : Finset ℤ, ∀ᵐ ω ∂P, J ω ∈ S)
    {Y : Ω → Y_space} (hY_meas : Measurable Y)
    {J_tilde : Y_space → ℝ} (hJt_meas : Measurable J_tilde)
    (hint : Integrable (fun ω ↦ |(J ω : ℝ) - J_tilde (Y ω)|) P) :
    ENNReal.ofReal ((InformationTheory.shannonEntropy (P.map J)).toReal -
      Real.log (2 * Real.exp 1 * (∫ ω, |(J ω : ℝ) - J_tilde (Y ω)| ∂P + 1 / 4))) ≤
      InformationTheory.mutualInfoRV J Y P := by
  have _ := isProbabilityMeasure_uniformDitherMeasure
  obtain ⟨S, hS_ae⟩ := hJ_fin
  let μ : Measure ℤ := P.map J
  let S_pos : Finset ℤ := S.filter (fun j ↦ 0 < μ.real {j})
  have hS_μ : ∀ᵐ j ∂μ, j ∈ S :=
    (ae_map_iff hJ_meas.aemeasurable (Finset.measurableSet S)).mpr hS_ae
  have hS_pos_μ : ∀ᵐ j ∂μ, j ∈ S_pos := by
    have hdiff_null : μ (↑(S \ S_pos) : Set ℤ) = 0 := by
      have hbi : (↑(S \ S_pos) : Set ℤ) = ⋃ j ∈ (↑(S \ S_pos) : Set ℤ), {j} := by ext j; simp
      rw [hbi, measure_biUnion_null_iff (S \ S_pos).countable_toSet]
      intro j hj
      have hle0 : μ.real {j} ≤ 0 := by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hlt⟩)
      exact ((ENNReal.toReal_eq_zero_iff (μ {j})).mp
        (le_antisymm hle0 measureReal_nonneg)).resolve_right (measure_ne_top μ _)
    have hcompl : μ {j | ¬ (j ∈ S → j ∈ S_pos)} = 0 := by
      convert hdiff_null using 2; ext j; simp [not_imp]
    filter_upwards [hS_μ, ae_iff.mpr hcompl] with j hj1 hj2; exact hj2 hj1
  have hS_pos_ae : ∀ᵐ ω ∂P, J ω ∈ S_pos :=
    (ae_map_iff hJ_meas.aemeasurable (Finset.measurableSet S_pos)).mp hS_pos_μ
  let P' := P.prod uniformDitherMeasure
  let X : Ω × ℝ → ℝ := fun p ↦ (J p.1 : ℝ) + p.2
  let J_hat : Ω × ℝ → ℝ := fun p ↦ J_tilde (Y p.1)
  have hX_meas : Measurable X := (measurable_from_top.comp (hJ_meas.comp measurable_fst)).add
    measurable_snd
  have hJh_meas : Measurable J_hat := hJt_meas.comp (hY_meas.comp measurable_fst)
  let φ : Ω × ℝ → ℝ × ℝ := fun p ↦ (J_hat p, X p)
  have hφ_meas : Measurable φ := hJh_meas.prodMk hX_meas
  let ρ : Measure (ℝ × ℝ) := P'.map φ
  have _ : IsProbabilityMeasure ρ := inferInstance
  have hρ_snd : ρ.snd =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ditheredDensity μ S_pos x)) := by
    let fX : ℤ × ℝ → ℝ := fun q ↦ (q.1 : ℝ) + q.2
    have hfX : Measurable fX := (measurable_from_top.comp measurable_fst).add measurable_snd
    have hcomp : Prod.snd ∘ φ = fX ∘ Prod.map J id := rfl
    have hid_eq : uniformDitherMeasure.map id = uniformDitherMeasure := Measure.map_id
    rw [Measure.snd, Measure.map_map measurable_snd hφ_meas, hcomp,
      ← Measure.map_map hfX (hJ_meas.prodMap measurable_id)]
    dsimp only [P']
    rw [← Measure.map_prod_map P uniformDitherMeasure hJ_meas measurable_id, hid_eq]
    exact map_dither_eq_withDensity μ hS_pos_μ
  have hH_sum : (InformationTheory.shannonEntropy μ).toReal =
      ∑ j ∈ S_pos, Real.negMulLog (μ.real {j}) := by
    have hzero : ∀ j : ℤ, j ∉ S_pos → μ.real {j} = 0 := fun j hj ↦ by
      by_cases hjS : j ∈ S
      · have hle0 : μ.real {j} ≤ 0 := by
          by_contra hlt; push Not at hlt; exact hj (Finset.mem_filter.mpr ⟨hjS, hlt⟩)
        exact le_antisymm hle0 measureReal_nonneg
      · have hnull : μ {j} = 0 := measure_mono_null (fun k hk ↦ hk ▸ hjS) (ae_iff.mp hS_μ)
        simp [Measure.real, hnull]
    rw [shannonEntropy_def, tsum_eq_sum (s := S_pos) (fun j hj ↦ by simp [hzero j hj])]
    have hnn : ∀ j ∈ S_pos, 0 ≤ Real.negMulLog (μ.real {j}) := fun j _ ↦
      Real.negMulLog_nonneg measureReal_nonneg
        ((measureReal_mono (Set.subset_univ {j})).trans_eq probReal_univ)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
  let D : ℝ := ∫ ω, |(J ω : ℝ) - J_tilde (Y ω)| ∂P
  have hD_nn : 0 ≤ D := integral_nonneg fun _ ↦ abs_nonneg _
  let d : ℝ := D + 1 / 4
  have hd_pos : 0 < d := by positivity
  let f_X : ℝ → ℝ := ditheredDensity μ S_pos
  let g : ℝ × ℝ → ℝ := fun q ↦ -|q.2 - q.1| / d - Real.log (2 * d) - Real.log (f_X q.2)
  have hg_meas : Measurable g :=
    (((continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)).neg.div_const d).sub
      measurable_const).sub ((measurable_ditheredDensity μ S_pos).log.comp measurable_snd)
  have hlog_int_eq : Integrable (fun q : ℝ × ℝ ↦ -Real.log (f_X q.2)) ρ ∧
      ∫ q : ℝ × ℝ, (-Real.log (f_X q.2)) ∂ρ = (InformationTheory.shannonEntropy μ).toReal := by
    let k_J : ℤ → ℝ := fun j ↦ -Real.log (μ.real {j})
    have hk_int : Integrable (fun ω ↦ k_J (J ω)) P := by
      refine Integrable.of_bound
        ((measurable_from_top : Measurable k_J).comp hJ_meas).aestronglyMeasurable
        (∑ j ∈ S_pos, |k_J j|) ?_
      filter_upwards [hS_pos_ae] with ω hω
      exact Real.norm_eq_abs _ ▸ Finset.single_le_sum (fun j _ ↦ abs_nonneg (k_J j)) hω
    have hae_dith : (fun p : Ω × ℝ ↦ -Real.log (f_X (X p))) =ᵐ[P'] fun p ↦ k_J (J p.1) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS_pos_ae,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp1 hp2
      change -Real.log (ditheredDensity μ S_pos ((J p.1 : ℝ) + p.2)) = k_J (J p.1)
      rw [ditheredDensity_eq_at μ hp1 hp2]
    have hmeas_log : Measurable (fun q : ℝ × ℝ ↦ -Real.log (f_X q.2)) :=
      ((measurable_ditheredDensity μ S_pos).log.comp measurable_snd).neg
    refine ⟨(integrable_map_measure hmeas_log.aestronglyMeasurable hφ_meas.aemeasurable).mpr
      ((hk_int.comp_fst uniformDitherMeasure).congr hae_dith.symm), ?_⟩
    rw [integral_map hφ_meas.aemeasurable hmeas_log.aestronglyMeasurable,
      integral_congr_ae hae_dith, integral_prod _ (hk_int.comp_fst uniformDitherMeasure)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hpt_sum : (fun ω ↦ k_J (J ω)) =ᵐ[P]
        fun ω ↦ ∑ j ∈ S_pos, (J ⁻¹' {j}).indicator (fun _ ↦ k_J j) ω := by
      filter_upwards [hS_pos_ae] with ω hω
      rw [Finset.sum_eq_single (J ω)
        (fun j _ hne ↦ Set.indicator_of_notMem (s := J ⁻¹' {j}) (fun hm : J ω = j ↦ hne hm.symm) _)
        (fun hnot ↦ absurd hω hnot), Set.indicator_of_mem rfl]
    rw [integral_congr_ae hpt_sum,
      integral_finsetSum _ fun j _ ↦
        (integrable_const _).indicator (hJ_meas (measurableSet_singleton j))]
    have hterms : (∑ j ∈ S_pos, ∫ ω : Ω, (J ⁻¹' {j}).indicator (fun _ ↦ k_J j) ω ∂P) =
        ∑ j ∈ S_pos, Real.negMulLog (μ.real {j}) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator (hJ_meas (measurableSet_singleton j)), setIntegral_const, smul_eq_mul]
      have hm : P.real (J ⁻¹' {j}) = μ.real {j} := by
        rw [Measure.real, Measure.real, Measure.map_apply hJ_meas (measurableSet_singleton j)]
      rw [hm]; dsimp [k_J]; rw [Real.negMulLog_def]; ring
    rw [hterms, hH_sum]
  obtain ⟨hU_int, hU_val⟩ := integrable_and_integral_abs_uniformDitherMeasure
  have herr_int : Integrable (fun q : ℝ × ℝ ↦ |q.2 - q.1|) ρ ∧
      ∫ q : ℝ × ℝ, |q.2 - q.1| ∂ρ ≤ d := by
    have hbd : Integrable (fun p : Ω × ℝ ↦ |(J p.1 : ℝ) - J_tilde (Y p.1)| + |p.2|) P' :=
      (hint.comp_fst uniformDitherMeasure).add (hU_int.comp_snd P)
    have hP'_int : Integrable (fun p : Ω × ℝ ↦ |X p - J_hat p|) P' := Integrable.mono' hbd
      (continuous_abs.measurable.comp (hX_meas.sub hJh_meas)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs, show X p - J_hat p = ((J p.1 : ℝ) - J_tilde (Y p.1)) + p.2
          from by dsimp [X, J_hat]; ring]
        exact abs_add_le _ _)
    have hq_meas : Measurable (fun q : ℝ × ℝ ↦ |q.2 - q.1|) :=
      continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)
    refine ⟨(integrable_map_measure hq_meas.aestronglyMeasurable hφ_meas.aemeasurable).mpr
      hP'_int, ?_⟩
    rw [integral_map hφ_meas.aemeasurable hq_meas.aestronglyMeasurable]
    calc ∫ p : Ω × ℝ, |X p - J_hat p| ∂P'
        ≤ ∫ p : Ω × ℝ, (|(J p.1 : ℝ) - J_tilde (Y p.1)| + |p.2|) ∂P' :=
          integral_mono hP'_int hbd fun p ↦ by
            rw [show X p - J_hat p = ((J p.1 : ℝ) - J_tilde (Y p.1)) + p.2
              from by dsimp [X, J_hat]; ring]
            exact abs_add_le _ _
      _ = (∫ p : Ω × ℝ, |(J p.1 : ℝ) - J_tilde (Y p.1)| ∂P') + ∫ p : Ω × ℝ, |p.2| ∂P' :=
          integral_add (hint.comp_fst uniformDitherMeasure) (hU_int.comp_snd P)
      _ = D + 1 / 4 := by
          rw [integral_prod _ (hint.comp_fst uniformDitherMeasure),
            integral_prod_symm _ (hU_int.comp_snd P)]
          simp [D, hU_val]
  let g1 : ℝ × ℝ → ℝ := fun q ↦ -|q.2 - q.1| / d - Real.log (2 * d)
  let g2 : ℝ × ℝ → ℝ := fun q ↦ -Real.log (f_X q.2)
  have hg1_int : Integrable g1 ρ := (herr_int.1.neg.div_const d).sub (integrable_const _)
  have hg2_int : Integrable g2 ρ := hlog_int_eq.1
  have hg_eq_add : g = g1 + g2 := funext fun q ↦ by dsimp [g, g1, g2]; ring
  have hg_int : Integrable g ρ := hg_eq_add ▸ hg1_int.add hg2_int
  have hg_int_ge : (InformationTheory.shannonEntropy μ).toReal - Real.log (2 * Real.exp 1 * d) ≤
      ∫ q, g q ∂ρ := by
    have hg1_sub : Integrable (fun q : ℝ × ℝ ↦ -|q.2 - q.1| / d) ρ := herr_int.1.neg.div_const d
    have hdiv : ∫ q : ℝ × ℝ, -|q.2 - q.1| / d ∂ρ = -(∫ q : ℝ × ℝ, |q.2 - q.1| ∂ρ) / d := by
      simp_rw [div_eq_mul_inv, integral_mul_const, integral_neg]
    rw [hg_eq_add]
    change (InformationTheory.shannonEntropy μ).toReal - Real.log (2 * Real.exp 1 * d) ≤
      ∫ q : ℝ × ℝ, (g1 q + g2 q) ∂ρ
    rw [integral_add hg1_int hg2_int]
    have hg2_val : ∫ q : ℝ × ℝ, g2 q ∂ρ = (InformationTheory.shannonEntropy μ).toReal :=
      hlog_int_eq.2
    have hg1_val : ∫ q : ℝ × ℝ, g1 q ∂ρ =
        -(∫ q : ℝ × ℝ, |q.2 - q.1| ∂ρ) / d - Real.log (2 * d) := by
      change ∫ q : ℝ × ℝ, (-|q.2 - q.1| / d - Real.log (2 * d)) ∂ρ = _
      rw [integral_sub hg1_sub (integrable_const _), hdiv, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [hg1_val, hg2_val]
    have hdiv_le : (∫ q, |q.2 - q.1| ∂ρ) / d ≤ 1 := (div_le_one hd_pos).mpr herr_int.2
    have hneg_div : (-∫ q : ℝ × ℝ, |q.2 - q.1| ∂ρ) / d =
        -((∫ q : ℝ × ℝ, |q.2 - q.1| ∂ρ) / d) := neg_div _ _
    have hlog_eq : Real.log (2 * Real.exp 1 * d) = Real.log (2 * d) + 1 := by
      rw [show 2 * Real.exp 1 * d = (2 * d) * Real.exp 1 from by ring,
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    linarith
  let ν : Measure (ℝ × ℝ) := ρ.fst.prod ρ.snd
  have hpdf_le : ∀ y_hat x : ℝ, f_X x * Real.exp (g (y_hat, x)) ≤ laplacePDFReal y_hat d x := by
    intro y_hat x
    rcases le_or_gt (f_X x) 0 with hf0 | hfpos
    · rw [le_antisymm hf0 (ditheredDensity_nonneg μ S_pos x), zero_mul]
      exact laplacePDFReal_nonneg y_hat d x
    · have hexp_g : Real.exp (g (y_hat, x)) = Real.exp (-|x - y_hat| / d) / (2 * d) / f_X x := by
        dsimp [g]; rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hfpos]
      rw [hexp_g, laplacePDFReal_of_pos hd_pos]
      exact le_of_eq (by field_simp [hfpos.ne'])
  have hlint_exp : ∫⁻ q, ENNReal.ofReal (Real.exp (g q)) ∂ν ≤ 1 := by
    rw [lintegral_prod _ hg_meas.exp.ennreal_ofReal.aemeasurable]
    have hinner : ∀ y_hat : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (g (y_hat, x))) ∂ρ.snd ≤ 1 := by
      intro y_hat
      have hmy : Measurable fun x ↦ ENNReal.ofReal (Real.exp (g (y_hat, x))) :=
        (hg_meas.comp (measurable_const.prodMk measurable_id)).exp.ennreal_ofReal
      rw [hρ_snd, lintegral_withDensity_eq_lintegral_mul _
        (measurable_ditheredDensity μ S_pos).ennreal_ofReal hmy]
      calc ∫⁻ x, ENNReal.ofReal (f_X x) * ENNReal.ofReal (Real.exp (g (y_hat, x))) ∂volume
          = ∫⁻ x, ENNReal.ofReal (f_X x * Real.exp (g (y_hat, x))) ∂volume :=
            lintegral_congr fun x ↦ (ENNReal.ofReal_mul (ditheredDensity_nonneg μ S_pos x)).symm
        _ ≤ ∫⁻ x, laplacePDF y_hat d x ∂volume :=
            lintegral_mono fun x ↦
              laplacePDF_eq_ofReal y_hat d x ▸ ENNReal.ofReal_le_ofReal (hpdf_le y_hat x)
        _ = 1 := lintegral_laplacePDF_eq_one hd_pos y_hat
    exact (lintegral_mono hinner).trans (by simp)
  have hexp_int : Integrable (fun q ↦ Real.exp (g q)) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hg_meas.exp.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp (hlint_exp.trans_lt ENNReal.one_lt_top).ne
  have hexp_le_one : ∫ q, Real.exp (g q) ∂ν ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ENNReal.ofReal_one]
    exact hlint_exp
  have hlog_exp_nonpos : Real.log (∫ q, Real.exp (g q) ∂ν) ≤ 0 :=
    Real.log_nonpos (integral_exp_pos hexp_int).le hexp_le_one
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := ρ) (ν := ν) hg_int hexp_int
  have hle_sub : (InformationTheory.shannonEntropy μ).toReal - Real.log (2 * Real.exp 1 * d) ≤
      ∫ x : ℝ × ℝ, g x ∂ρ - Real.log (∫ x : ℝ × ℝ, Real.exp (g x) ∂ν) :=
    le_sub_iff_add_le.mpr (add_le_of_le_of_nonpos hg_int_ge hlog_exp_nonpos)
  have hbound_ρ : ENNReal.ofReal ((InformationTheory.shannonEntropy μ).toReal -
      Real.log (2 * Real.exp 1 * d)) ≤ mutualInfo ρ :=
    (ENNReal.ofReal_le_ofReal hle_sub).trans (by rwa [← mutualInfo_def] at hdv)
  have hcomm : mutualInfo ρ = mutualInfoRV X J_hat P' := by
    rw [← mutualInfoRV_def, mutualInfoRV_comm hJh_meas.aemeasurable hX_meas.aemeasurable]
  exact hbound_ρ.trans (hcomm.le.trans (mutualInfoRV_dither_le P hJ_meas hY_meas hJt_meas))

/-- **Error--information inequality**: for any finitely supported integer random variable $J$ and
any measurable estimator $\widetilde{J}(Y)$ with expected absolute error $D = \mathbb{E}|J -
\widetilde{J}(Y)|$, $I(J; Y) \ge H(J) - \log(2e(D + 1/4))$. -/
theorem error_information_ineq {Ω Y_space : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y_space] (P : Measure Ω) [IsProbabilityMeasure P]
    {J : Ω → ℤ} (hJ_meas : Measurable J) (hJ_fin : ∃ S : Finset ℤ, ∀ ω, J ω ∈ S)
    {Y : Ω → Y_space} (hY_meas : Measurable Y)
    {J_tilde : Y_space → ℝ} (hJt_meas : Measurable J_tilde)
    (hint : Integrable (fun ω ↦ |(J ω : ℝ) - J_tilde (Y ω)|) P) :
    ENNReal.ofReal ((InformationTheory.shannonEntropy (P.map J)).toReal -
      Real.log (2 * Real.exp 1 * (∫ ω, |(J ω : ℝ) - J_tilde (Y ω)| ∂P + 1 / 4))) ≤
      InformationTheory.mutualInfoRV J Y P :=
  let ⟨S, hS⟩ := hJ_fin
  error_information_ae P hJ_meas ⟨S, ae_of_all P hS⟩ hY_meas hJt_meas hint

/-- Real-valued **error--information inequality** when $I(J; Y) < \infty$. -/
theorem error_information_ineq_toReal {Ω Y_space : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y_space] (P : Measure Ω) [IsProbabilityMeasure P]
    {J : Ω → ℤ} (hJ_meas : Measurable J) (hJ_fin : ∃ S : Finset ℤ, ∀ ω, J ω ∈ S)
    {Y : Ω → Y_space} (hY_meas : Measurable Y)
    {J_tilde : Y_space → ℝ} (hJt_meas : Measurable J_tilde)
    (hint : Integrable (fun ω ↦ |(J ω : ℝ) - J_tilde (Y ω)|) P)
    (hfin : InformationTheory.mutualInfoRV J Y P ≠ ⊤) :
    (InformationTheory.shannonEntropy (P.map J)).toReal -
      Real.log (2 * Real.exp 1 * (∫ ω, |(J ω : ℝ) - J_tilde (Y ω)| ∂P + 1 / 4)) ≤
      (InformationTheory.mutualInfoRV J Y P).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (error_information_ineq P hJ_meas hJ_fin hY_meas hJt_meas hint)

end ErrorInformation

/-! ### General many-count inequality -/

section ManyCountLowerBound

private lemma isGroupZCDP_replicate_klDiv_le_symm {U Y : Type*} [MeasurableSpace Y] {k : ℕ}
    {groupOf : U → Fin k} {M : Multiset U → Measure Y} [∀ D, IsProbabilityMeasure (M D)]
    {v : ℕ → ℝ} (hpriv : IsGroupZCDP groupOf M v) (u₀ : U) {n n₁ n₂ : ℕ}
    (hn₁ : n ≤ n₁) (hn₂ : n ≤ n₂) :
    klDiv (M (Multiset.replicate n₁ u₀)) (M (Multiset.replicate n₂ u₀)) ≤
      ENNReal.ofReal (((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 * v n) := by
  rcases le_or_gt n₁ n₂ with hle | hlt
  · refine (isGroupZCDP_replicate_klDiv_le hpriv u₀ hle).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show ((n₂ - n₁ : ℕ) : ℝ) ^ 2 = ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 by rw [Nat.cast_sub hle]; ring]
    exact mul_le_mul_of_nonneg_left (hpriv.antitone hn₁) (sq_nonneg _)
  · have hle : n₂ ≤ n₁ := hlt.le
    let d : ℕ := n₁ - n₂
    let P_chain : Fin (d + 1) → Measure Y := fun t ↦ M (Multiset.replicate (n₂ + t.val) u₀)
    obtain ⟨_, hv_anti, hbound⟩ := (isGroupZCDP_def groupOf M v).mp hpriv
    have hrenyi : ∀ α : ℝ, 1 < α → renyiDiv (ENNReal.ofReal α) (M (Multiset.replicate n₁ u₀))
        (M (Multiset.replicate n₂ u₀)) ≤ ENNReal.ofReal (α * ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 * v n) := by
      intro α hα
      have hedge : ∀ j : Fin d, ∀ β : ℝ, 1 < β →
          max (renyiDiv (ENNReal.ofReal β) (P_chain j.castSucc) (P_chain j.succ))
            (renyiDiv (ENNReal.ofReal β) (P_chain j.succ) (P_chain j.castSucc)) ≤
            ENNReal.ofReal (β * v n) := fun j β hβ ↦ by
        have hstep := hbound (neighborInGroup_replicate_succ (groupOf := groupOf) (u := u₀) rfl
          (n₂ + j.val)) β hβ
        rw [groupCount_replicate_self rfl, groupCount_replicate_self rfl,
          max_eq_right (Nat.le_succ _), Nat.succ_eq_add_one] at hstep
        dsimp [P_chain]
        rw [← Nat.add_assoc n₂ j.val 1]
        exact hstep.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hv_anti (by omega)) (zero_lt_one.trans hβ).le))
      have hgp := pathwise_zcdp_group_privacy P_chain (hpriv.nonneg n) hedge hα
      have hP0 : P_chain 0 = M (Multiset.replicate n₂ u₀) := by simp [P_chain]
      have hPlast : P_chain (Fin.last d) = M (Multiset.replicate n₁ u₀) := by
        simp [P_chain, d, Nat.add_sub_of_le hle]
      rw [hP0, hPlast, show ((d : ℕ) : ℝ) ^ 2 = ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 from by
        dsimp [d]; rw [Nat.cast_sub hle]] at hgp
      exact (le_max_right _ _).trans hgp
    have hfin : renyiDiv (ENNReal.ofReal 2) (M (Multiset.replicate n₁ u₀))
        (M (Multiset.replicate n₂ u₀)) ≠ ⊤ :=
      ((hrenyi 2 (by norm_num)).trans_lt ENNReal.ofReal_lt_top).ne
    have hcont : Continuous fun α : ℝ ↦ ENNReal.ofReal (α * ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 * v n) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hlim_rhs : Filter.Tendsto
        (fun α : ℝ ↦ ENNReal.ofReal (α * ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 * v n))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (ENNReal.ofReal (((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 * v n))) := by
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto (tendsto_renyiDiv_ofReal_nhdsGT_one (by norm_num) hfin) hlim_rhs
      (eventually_mem_nhdsWithin.mono fun α hα ↦ hrenyi α hα)

private lemma shannonEntropy_map_natCast (μ : Measure ℕ) :
    InformationTheory.shannonEntropy (μ.map (Nat.cast : ℕ → ℤ)) =
      InformationTheory.shannonEntropy μ := by
  let f : ℤ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.negMulLog ((μ.map (Nat.cast : ℕ → ℤ)).real {z}))
  have hsupp : Function.support f ⊆ Set.range (Nat.cast : ℕ → ℤ) := fun z hz ↦ by
    by_contra hnot
    have hpre : (Nat.cast : ℕ → ℤ) ⁻¹' {z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ hnot ⟨m, hm⟩
    have h0 : (μ.map (Nat.cast : ℕ → ℤ)).real {z} = 0 := by
      rw [Measure.real, Measure.map_apply measurable_from_top (measurableSet_singleton z), hpre,
        measure_empty, ENNReal.toReal_zero]
    exact hz (by simp [f, h0])
  rw [shannonEntropy_def, shannonEntropy_def]
  change ∑' z : ℤ, f z = _
  rw [← tsum_subtype_eq_of_support_subset hsupp,
    ← (Equiv.ofInjective (Nat.cast : ℕ → ℤ) Nat.cast_injective).tsum_eq
      (fun x : Set.range (Nat.cast : ℕ → ℤ) ↦ f x.1)]
  refine tsum_congr fun m ↦ ?_
  have hpre : (Nat.cast : ℕ → ℤ) ⁻¹' {(m : ℤ)} = {m} := by ext k; simp [Nat.cast_inj]
  simp only [Equiv.ofInjective_apply, f, Measure.real,
    Measure.map_apply measurable_from_top (measurableSet_singleton (m : ℤ)), hpre]

/-- **Many-count inequality for privacy and utility**: for any $0 < r$, any mechanism
satisfying positive-count relative accuracy `SatisfiesPositiveUtility` at level $r$ and
count-dependent $v$-group-wise zCDP, any base count $n \ge 1$, any finitely supported $\mathbb{N}$-
valued random variable $J$, and any $j_\star \in \mathbb{N}$ with $\mathbb{E}(J - j_\star)^2 > 0$,
$v(n) \ge \frac{[H(J) - \log(2e(r(n + \mathbb{E}J) + 1/4))]_+}{\mathbb{E}(J - j_\star)^2}$. -/
theorem many_count_lower_bound {U : Type*} [Nonempty U] {k : ℕ}
    (groupOf : U → Fin k) (M : Multiset U → Measure (Fin k → ℝ))
    [∀ D, IsProbabilityMeasure (M D)] {r : ℝ} (hr₀ : 0 < r)
    (hutil : SatisfiesPositiveUtility groupOf M r) {v : ℕ → ℝ}
    (hpriv : IsGroupZCDP groupOf M v) {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (J : Ω → ℕ) (hJ_meas : Measurable J) (hJ_fin : ∃ S : Finset ℕ, ∀ ω, J ω ∈ S)
    (j_star : ℕ) (hvar : 0 < ∫ ω, ((J ω : ℝ) - (j_star : ℝ)) ^ 2 ∂P) :
    max ((InformationTheory.shannonEntropy (P.map J)).toReal -
      Real.log (2 * Real.exp 1 * (r * ((n : ℝ) + ∫ ω, (J ω : ℝ) ∂P) + 1 / 4))) 0 /
      (∫ ω, ((J ω : ℝ) - (j_star : ℝ)) ^ 2 ∂P) ≤ v n := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  obtain ⟨S, hS⟩ := hJ_fin
  let i : Fin k := groupOf u₀
  let proj : (Fin k → ℝ) → ℝ := fun y ↦ y i
  have hproj : Measurable proj := measurable_pi_apply i
  let M_i : ℕ → Measure ℝ := fun m ↦ (M (Multiset.replicate m u₀)).map proj
  have hMi_prob : ∀ m : ℕ, IsProbabilityMeasure (M_i m) := fun _ ↦ inferInstance
  let κ : ProbabilityTheory.Kernel ℕ ℝ := ⟨fun j ↦ M_i (n + j), Measurable.of_discrete⟩
  have _ : IsMarkovKernel κ := ⟨fun j ↦ hMi_prob (n + j)⟩
  let μ_J : Measure ℕ := P.map J
  have _ : IsProbabilityMeasure μ_J := inferInstance
  let ρ : Measure (ℕ × ℝ) := μ_J ⊗ₘ κ
  have _ : IsProbabilityMeasure ρ := inferInstance
  have hJ_int : Integrable (fun ω ↦ (J ω : ℝ)) P :=
    Integrable.of_bound (measurable_from_top.comp hJ_meas).aestronglyMeasurable
      (∑ j ∈ S, (j : ℝ)) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg j) (hS ω))
  have hvar_int : Integrable (fun ω ↦ ((J ω : ℝ) - (j_star : ℝ)) ^ 2) P :=
    Integrable.of_bound
      (((measurable_from_top.comp hJ_meas).sub measurable_const).pow_const 2).aestronglyMeasurable
      (∑ j ∈ S, ((j : ℝ) - (j_star : ℝ)) ^ 2) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (f := fun j : ℕ ↦ ((j : ℝ) - (j_star : ℝ)) ^ 2)
          (fun j _ ↦ sq_nonneg ((j : ℝ) - (j_star : ℝ))) (hS ω))
  have hpriv_mi : InformationTheory.mutualInfo ρ ≤
      ENNReal.ofReal (v n * ∫ ω, ((J ω : ℝ) - (j_star : ℝ)) ^ 2 ∂P) := by
    have h1 := InformationTheory.mutualInfo_le_klDiv_fst_prod ρ (M_i (n + j_star))
    have h2 : klDiv ρ (ρ.fst.prod (M_i (n + j_star))) =
        ∫⁻ j : ℕ, klDiv (M_i (n + j)) (M_i (n + j_star)) ∂μ_J := by
      rw [Measure.fst_compProd, ← Measure.compProd_const]; exact TauCeti.klDiv_compProd_right
    have h3 : (∫⁻ j : ℕ, klDiv (M_i (n + j)) (M_i (n + j_star)) ∂μ_J) ≤
        ∫⁻ j : ℕ, ENNReal.ofReal (((j : ℝ) - (j_star : ℝ)) ^ 2 * v n) ∂μ_J :=
      lintegral_mono fun j ↦ by
        have hsymm := isGroupZCDP_replicate_klDiv_le_symm hpriv u₀
          (Nat.le_add_right n j) (Nat.le_add_right n j_star)
        rw [show ((n + j : ℕ) : ℝ) - ((n + j_star : ℕ) : ℝ) = (j : ℝ) - (j_star : ℝ)
          from by push_cast; ring] at hsymm
        exact (klDiv_map_le _ _ hproj).trans hsymm
    have h4 : (∫⁻ j : ℕ, ENNReal.ofReal (((j : ℝ) - (j_star : ℝ)) ^ 2 * v n) ∂μ_J) =
        ENNReal.ofReal (v n * ∫ ω, ((J ω : ℝ) - (j_star : ℝ)) ^ 2 ∂P) := by
      rw [lintegral_map (Measurable.ennreal_ofReal (by fun_prop)) hJ_meas,
        ← ofReal_integral_eq_lintegral_ofReal (hvar_int.mul_const (v n))
          (ae_of_all P fun _ ↦ mul_nonneg (sq_nonneg _) (hpriv.nonneg n)),
        integral_mul_const, mul_comm]
    exact h1.trans (h2 ▸ h3.trans_eq h4)
  have hmi_ne_top : InformationTheory.mutualInfo ρ ≠ ⊤ :=
    (hpriv_mi.trans_lt ENNReal.ofReal_lt_top).ne
  let J' : ℕ × ℝ → ℤ := fun q ↦ (q.1 : ℤ)
  have hJ'_meas : Measurable J' := measurable_from_top.comp measurable_fst
  have hJ'_fin : ∃ S' : Finset ℤ, ∀ᵐ q ∂ρ, J' q ∈ S' := by
    refine ⟨S.image Int.ofNat, ?_⟩
    have hae_μ : ∀ᵐ j ∂μ_J, j ∈ (S : Set ℕ) :=
      (ae_map_iff hJ_meas.aemeasurable (Finset.measurableSet S)).mpr (ae_of_all P hS)
    filter_upwards [Measure.ae_compProd_of_ae_fst κ (Finset.measurableSet S) hae_μ] with q hq
    exact Finset.mem_image.mpr ⟨q.1, hq, rfl⟩
  let J_tilde : ℝ → ℝ := fun y ↦ y - (n : ℝ)
  have hJt_meas : Measurable J_tilde := measurable_id.sub measurable_const
  have herr_lint : (∫⁻ q : ℕ × ℝ, ENNReal.ofReal |(J' q : ℝ) - J_tilde q.2| ∂ρ) ≤
      ENNReal.ofReal (r * ((n : ℝ) + ∫ ω, (J ω : ℝ) ∂P)) := by
    have hmeas_F : Measurable fun q : ℕ × ℝ ↦ ENNReal.ofReal |(J' q : ℝ) - J_tilde q.2| :=
      Measurable.ennreal_ofReal (continuous_abs.measurable.comp
        (((measurable_from_top : Measurable fun m : ℕ ↦ ((m : ℤ) : ℝ)).comp measurable_fst).sub
          (hJt_meas.comp measurable_snd)))
    rw [Measure.lintegral_compProd hmeas_F]
    have hfiber : ∀ j : ℕ,
        (∫⁻ y : ℝ, ENNReal.ofReal |(J' (j, y) : ℝ) - J_tilde y| ∂(κ j)) ≤
          ENNReal.ofReal (r * ((n : ℝ) + (j : ℝ))) := fun j ↦ by
      have hcnt := groupCount_replicate_self (groupOf := groupOf) (u := u₀) rfl (n + j)
      obtain ⟨hint_m, hexp_m⟩ := (satisfiesPositiveUtility_def groupOf M r).mp hutil
        (Multiset.replicate (n + j) u₀) i (by rw [hcnt]; omega)
      rw [hcnt] at hint_m hexp_m
      have hint_mi : Integrable (fun z : ℝ ↦ |z - ((n + j : ℕ) : ℝ)|) (M_i (n + j)) :=
        (integrable_map_measure (g := fun z : ℝ ↦ |z - ((n + j : ℕ) : ℝ)|)
          (by fun_prop) hproj.aemeasurable).mpr hint_m
      have hexp_mi : ∫ z : ℝ, |z - ((n + j : ℕ) : ℝ)| ∂(M_i (n + j)) ≤ r * ((n + j : ℕ) : ℝ) := by
        rwa [integral_map hproj.aemeasurable (f := fun z : ℝ ↦ |z - ((n + j : ℕ) : ℝ)|)
          (by fun_prop)]
      have hlin := (integrable_and_integral_abs_sub_le_iff_lintegral (M_i (n + j))
        (mul_nonneg hr₀.le (Nat.cast_nonneg _))).mp ⟨hint_mi, hexp_mi⟩
      have heq_f : (fun y : ℝ ↦ ENNReal.ofReal |(J' (j, y) : ℝ) - J_tilde y|) =
          fun y : ℝ ↦ ENNReal.ofReal |y - ((n + j : ℕ) : ℝ)| := by
        ext y; simp only [J', J_tilde, Int.cast_natCast, Nat.cast_add]; rw [abs_sub_comm]; ring_nf
      rw [heq_f, ← show r * ((n + j : ℕ) : ℝ) = r * ((n : ℝ) + (j : ℝ)) by push_cast; ring]
      exact hlin
    calc (∫⁻ j : ℕ, ∫⁻ y : ℝ, ENNReal.ofReal |(J' (j, y) : ℝ) - J_tilde y| ∂(κ j) ∂μ_J)
        ≤ ∫⁻ j : ℕ, ENNReal.ofReal (r * ((n : ℝ) + (j : ℝ))) ∂μ_J := lintegral_mono hfiber
      _ = ∫⁻ ω : Ω, ENNReal.ofReal (r * ((n : ℝ) + (J ω : ℝ))) ∂P :=
          lintegral_map (Measurable.ennreal_ofReal (by fun_prop)) hJ_meas
      _ = ENNReal.ofReal (∫ ω : Ω, r * ((n : ℝ) + (J ω : ℝ)) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal
            (((integrable_const (n : ℝ)).add hJ_int).const_mul r) (ae_of_all P fun ω ↦
              mul_nonneg hr₀.le (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).symm
      _ = ENNReal.ofReal (r * ((n : ℝ) + ∫ ω, (J ω : ℝ) ∂P)) := by
          rw [integral_const_mul, integral_add (integrable_const (n : ℝ)) hJ_int,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
  have herr_int : Integrable (fun q : ℕ × ℝ ↦ |(J' q : ℝ) - J_tilde q.2|) ρ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ ↦ abs_nonneg _)).mp
      (herr_lint.trans_lt ENNReal.ofReal_lt_top).ne
  have herr_bd : ∫ q : ℕ × ℝ, |(J' q : ℝ) - J_tilde q.2| ∂ρ ≤
      r * ((n : ℝ) + ∫ ω, (J ω : ℝ) ∂P) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr₀.le (add_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _))),
      ofReal_integral_eq_lintegral_ofReal herr_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact herr_lint
  have hut_ineq := error_information_ae ρ hJ'_meas hJ'_fin measurable_snd hJt_meas herr_int
  have hmi_J'_le :
      InformationTheory.mutualInfoRV J' Prod.snd ρ ≤ InformationTheory.mutualInfo ρ := by
    refine (InformationTheory.mutualInfoRV_comp_le (X := Prod.fst) (Y := Prod.snd) (P := ρ)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℤ)) measurable_id).trans_eq ?_
    rw [mutualInfoRV_def, show (fun q : ℕ × ℝ ↦ (q.1, q.2)) = id from rfl, Measure.map_id]
  have hH_eq : InformationTheory.shannonEntropy (ρ.map J') =
      InformationTheory.shannonEntropy (P.map J) := by
    have hmap : ρ.map J' = (P.map J).map (Nat.cast : ℕ → ℤ) := by
      change ρ.map ((Nat.cast : ℕ → ℤ) ∘ Prod.fst) = _
      rw [← Measure.map_map measurable_from_top measurable_fst, ← Measure.fst, Measure.fst_compProd]
    rw [hmap, shannonEntropy_map_natCast]
  rw [hH_eq] at hut_ineq
  have hreal_ut : (InformationTheory.shannonEntropy (P.map J)).toReal -
      Real.log (2 * Real.exp 1 * (r * ((n : ℝ) + ∫ ω, (J ω : ℝ) ∂P) + 1 / 4)) ≤
      v n * ∫ ω, ((J ω : ℝ) - (j_star : ℝ)) ^ 2 ∂P := by
    have hD_nn : 0 ≤ ∫ q : ℕ × ℝ, |(J' q : ℝ) - J_tilde q.2| ∂ρ :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hlog_mono :
        Real.log (2 * Real.exp 1 * (∫ q : ℕ × ℝ, |(J' q : ℝ) - J_tilde q.2| ∂ρ + 1 / 4)) ≤
          Real.log (2 * Real.exp 1 * (r * ((n : ℝ) + ∫ ω, (J ω : ℝ) ∂P) + 1 / 4)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hut_real := (ENNReal.ofReal_le_iff_le_toReal
      (hmi_J'_le.trans_lt (lt_of_le_of_lt hpriv_mi ENNReal.ofReal_lt_top)).ne).mp hut_ineq
    have hpriv_real := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (hpriv.nonneg n) hvar.le) hpriv_mi
    have hmi_real := ENNReal.toReal_mono hmi_ne_top hmi_J'_le
    linarith
  exact (div_le_iff₀ hvar).mpr (max_le hreal_ut (mul_nonneg (hpriv.nonneg n) hvar.le))

end ManyCountLowerBound

/-! ### Explicit uniform-prior many-count lower bounds and small-$r$ limit -/

section UniformManyCount

private lemma sum_range_cast_id (K : ℕ) :
    2 * ∑ m ∈ Finset.range K, (m : ℝ) = (K : ℝ) * ((K : ℝ) - 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_cast_sq (K : ℕ) :
    6 * ∑ m ∈ Finset.range K, (m : ℝ) ^ 2 = (K : ℝ) * ((K : ℝ) - 1) * (2 * (K : ℝ) - 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- **Uniform many-count bound**: for any mechanism satisfying `SatisfiesPositiveUtility` at level
$r \in (0, 1)$ and `IsGroupZCDP` with budget $v$, and any odd integer $K \ge 3$ and base count
$n \ge 1$, $v(n) \ge \frac{12}{K^2 - 1} \left[\log \frac{K}{2e(r(n + (K - 1)/2) + 1/4)}\right]_+$.
-/
theorem uniform_many_count_lower_bound {U : Type*} [Nonempty U] {k : ℕ}
    (groupOf : U → Fin k) (M : Multiset U → Measure (Fin k → ℝ))
    [∀ D, IsProbabilityMeasure (M D)] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hutil : SatisfiesPositiveUtility groupOf M r) {v : ℕ → ℝ}
    (hpriv : IsGroupZCDP groupOf M v) {K n : ℕ} (hK_odd : Odd K) (hK3 : 3 ≤ K)
    (hn : 1 ≤ n) :
    (12 / ((K : ℝ) ^ 2 - 1)) * max (Real.log ((K : ℝ) / (2 * Real.exp 1 *
      (r * ((n : ℝ) + ((K : ℝ) - 1) / 2) + 1 / 4)))) 0 ≤ v n := by
  have _ : NeZero K := ⟨by omega⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let P : Measure (Fin K) := (PMF.uniformFintype (Fin K)).toMeasure
  let J : Fin K → ℕ := Fin.val
  let j_star : ℕ := (K - 1) / 2
  have hj_star : (j_star : ℝ) = ((K : ℝ) - 1) / 2 := by
    obtain ⟨t, rfl⟩ := hK_odd
    have ht : j_star = t := by dsimp [j_star]; omega
    rw [ht]; push_cast; ring
  have hH_eq : (InformationTheory.shannonEntropy (P.map J)).toReal = Real.log (K : ℝ) := by
    have hmap_real : ∀ m : ℕ, (P.map J).real {m} = if m < K then (K : ℝ)⁻¹ else 0 := fun m ↦ by
      rw [Measure.real, Measure.map_apply measurable_from_top (measurableSet_singleton m)]
      split_ifs with hm
      · have hpre : J ⁻¹' {m} = {⟨m, hm⟩} := by ext x; simp [J, Fin.ext_iff]
        rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      · have hpre : J ⁻¹' {m} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hm (hx ▸ x.isLt)
        simp [hpre]
    rw [shannonEntropy_def, tsum_eq_sum (s := Finset.range K) (fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm; simp [hmap_real m, not_lt.mpr hm])]
    have hterm : ∀ m ∈ Finset.range K, ENNReal.ofReal (Real.negMulLog ((P.map J).real {m})) =
        ENNReal.ofReal (Real.log (K : ℝ) / (K : ℝ)) := fun m hm ↦ by
      rw [hmap_real m, ite_eq_left (Finset.mem_range.mp hm), Real.negMulLog_def]
      dsimp only; rw [Real.log_inv]; congr 1; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K),
      mul_div_cancel₀ _ hK_pos.ne',
      ENNReal.toReal_ofReal (Real.log_nonneg (by linarith : 1 ≤ (K : ℝ)))]
  have hmean_eq : ∫ x : Fin K, (J x : ℝ) ∂P = ((K : ℝ) - 1) / 2 := by
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum]
    dsimp [J]; rw [Fin.sum_univ_eq_sum_range (fun m ↦ (m : ℝ))]
    have hid := sum_range_cast_id K
    field_simp [hK_pos.ne']; linarith
  have hvar_eq : ∫ x : Fin K, ((J x : ℝ) - (j_star : ℝ)) ^ 2 ∂P = ((K : ℝ) ^ 2 - 1) / 12 := by
    rw [PMF.integral_eq_sum, hj_star]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum]
    dsimp [J]; rw [Fin.sum_univ_eq_sum_range (fun m ↦ ((m : ℝ) - ((K : ℝ) - 1) / 2) ^ 2)]
    have hexp : ∑ m ∈ Finset.range K, ((m : ℝ) - ((K : ℝ) - 1) / 2) ^ 2 =
        (∑ m ∈ Finset.range K, (m : ℝ) ^ 2) -
          ((K : ℝ) - 1) * (∑ m ∈ Finset.range K, (m : ℝ)) +
          (K : ℝ) * ((K : ℝ) - 1) ^ 2 / 4 := by
      have hterm : ∀ m ∈ Finset.range K, ((m : ℝ) - ((K : ℝ) - 1) / 2) ^ 2 =
          (m : ℝ) ^ 2 - ((K : ℝ) - 1) * (m : ℝ) + ((K : ℝ) - 1) ^ 2 / 4 := fun m _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hs1 := sum_range_cast_id K
    have hs2 := sum_range_cast_sq K
    rw [hexp]; field_simp [hK_pos.ne']; nlinarith
  have hK_ge : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
  have hvar_pos : 0 < ∫ x : Fin K, ((J x : ℝ) - (j_star : ℝ)) ^ 2 ∂P := by rw [hvar_eq]; nlinarith
  have hmc := many_count_lower_bound groupOf M hr₀ hutil hpriv hn P J measurable_from_top
    ⟨Finset.range K, fun x ↦ Finset.mem_range.mpr x.isLt⟩ j_star hvar_pos
  rw [hH_eq, hmean_eq, hvar_eq] at hmc
  have hden_pos : 0 < r * ((n : ℝ) + ((K : ℝ) - 1) / 2) + 1 / 4 := by nlinarith
  rw [← Real.log_div hK_pos.ne' (by positivity)] at hmc
  refine le_trans (le_of_eq ?_) hmc
  field_simp [show (K : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]

/-- **Asymptotic uniform many-count bound**: for any $0 < r < 1$, any $a > 0$, and any mechanism
satisfying `SatisfiesPositiveUtility` at level $r$ and `IsGroupZCDP` with budget $v$,
$\liminf_{n \to \infty} r^2 n^2 v(n) \ge \frac{12}{a^2} \left[\log \frac{a}{2e(1 + ar/2)}\right]_+$.
-/
theorem uniform_many_count_asymptotic {U : Type*} [Nonempty U] {k : ℕ}
    (groupOf : U → Fin k) (M : Multiset U → Measure (Fin k → ℝ))
    [∀ D, IsProbabilityMeasure (M D)] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hutil : SatisfiesPositiveUtility groupOf M r) {v : ℕ → ℝ}
    (hpriv : IsGroupZCDP groupOf M v) {a : ℝ} (ha : 0 < a) :
    (((12 / a ^ 2) * max (Real.log (a / (2 * Real.exp 1 * (1 + a * r / 2)))) 0 : ℝ) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ ((r ^ 2 * (n : ℝ) ^ 2 * v n : ℝ) : EReal)) Filter.atTop := by
  let K : ℕ → ℕ := fun n ↦ 2 * Nat.floor (a * r * (n : ℝ) / 2) + 3
  let q : ℕ → ℝ := fun n ↦ (K n : ℝ) / (r * (n : ℝ))
  let inv_rn : ℕ → ℝ := fun n ↦ 1 / (r * (n : ℝ))
  let inv_n : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
  have hinv_n : Filter.Tendsto inv_n Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv_rn : Filter.Tendsto inv_rn Filter.atTop (nhds 0) := by
    have h0 := (tendsto_const_nhds (x := 1 / r)).mul hinv_n
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    dsimp [inv_rn, inv_n]; ring
  have hq_lim : Filter.Tendsto q Filter.atTop (nhds a) := by
    have hlow : Filter.Tendsto (fun n : ℕ ↦ a + inv_rn n) Filter.atTop (nhds a) := by
      simpa using (tendsto_const_nhds (x := a)).add hinv_rn
    have hup : Filter.Tendsto (fun n : ℕ ↦ a + 3 * inv_rn n) Filter.atTop (nhds a) := by
      simpa using (tendsto_const_nhds (x := a)).add (hinv_rn.const_mul 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlt := Nat.lt_floor_add_one (a * r * (n : ℝ) / 2)
      have hK_ge : a * r * (n : ℝ) + 1 ≤ (K n : ℝ) := by dsimp [K]; push_cast; linarith
      rw [show a + inv_rn n = (a * r * (n : ℝ) + 1) / (r * (n : ℝ)) from by
        dsimp [inv_rn]; field_simp [hr₀.ne', hn_pos.ne']]
      exact div_le_div_of_nonneg_right hK_ge (mul_pos hr₀ hn_pos).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hle := Nat.floor_le (by positivity : 0 ≤ a * r * (n : ℝ) / 2)
      have hK_le : (K n : ℝ) ≤ a * r * (n : ℝ) + 3 := by dsimp [K]; push_cast; linarith
      rw [show a + 3 * inv_rn n = (a * r * (n : ℝ) + 3) / (r * (n : ℝ)) from by
        dsimp [inv_rn]; field_simp [hr₀.ne', hn_pos.ne']]
      exact div_le_div_of_nonneg_right hK_le (mul_pos hr₀ hn_pos).le
  let f_seq : ℕ → ℝ := fun n ↦
    (12 / (q n ^ 2 - (inv_rn n) ^ 2)) *
      max (Real.log (q n / (2 * Real.exp 1 * (1 + q n * r / 2 - inv_n n / 2 + inv_rn n / 4)))) 0
  have hf_lim : Filter.Tendsto f_seq Filter.atTop
      (nhds ((12 / a ^ 2) * max (Real.log (a / (2 * Real.exp 1 * (1 + a * r / 2)))) 0)) := by
    have hfac1 : Filter.Tendsto (fun n ↦ 12 / (q n ^ 2 - (inv_rn n) ^ 2)) Filter.atTop
        (nhds (12 / a ^ 2)) := by
      have hden := (hq_lim.pow 2).sub (hinv_rn.pow 2)
      rw [zero_pow two_ne_zero, sub_zero] at hden
      exact tendsto_const_nhds.div hden (pow_ne_zero 2 ha.ne')
    have hden_in : Filter.Tendsto (fun n ↦ 1 + q n * r / 2 - inv_n n / 2 + inv_rn n / 4)
        Filter.atTop (nhds (1 + a * r / 2)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
        ((hq_lim.mul_const r).div_const 2)).sub (hinv_n.div_const 2)).add (hinv_rn.div_const 4)
    have harg := hq_lim.div ((tendsto_const_nhds (x := 2 * Real.exp 1)).mul hden_in) (by positivity)
    exact hfac1.mul (((Real.continuousAt_log (by positivity)).tendsto.comp harg).max
      tendsto_const_nhds)
  have hereal_lim : Filter.Tendsto (fun n : ℕ ↦ ((f_seq n : ℝ) : EReal)) Filter.atTop
      (nhds (((12 / a ^ 2) *
        max (Real.log (a / (2 * Real.exp 1 * (1 + a * r / 2)))) 0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hf_lim
  rw [← hereal_lim.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrn_pos : 0 < r * (n : ℝ) := mul_pos hr₀ hn_pos
  have hK_odd : Odd (K n) := ⟨Nat.floor (a * r * (n : ℝ) / 2) + 1, by dsimp [K]; ring⟩
  have hK3 : 3 ≤ K n := by dsimp [K]; omega
  have hfin := uniform_many_count_lower_bound groupOf M hr₀ hr₁ hutil hpriv hK_odd hK3 hn
  have hK_gt : (1 : ℝ) < (K n : ℝ) := by exact_mod_cast (by omega : 1 < K n)
  have hfac : 12 / (q n ^ 2 - (inv_rn n) ^ 2) =
      r ^ 2 * (n : ℝ) ^ 2 * (12 / ((K n : ℝ) ^ 2 - 1)) := by
    dsimp [q, inv_rn]; field_simp [hrn_pos.ne', (show (K n : ℝ) ^ 2 - 1 ≠ 0 by nlinarith)]
  have hden_eq : 1 + q n * r / 2 - inv_n n / 2 + inv_rn n / 4 =
      (r * ((n : ℝ) + ((K n : ℝ) - 1) / 2) + 1 / 4) / (r * (n : ℝ)) := by
    dsimp [q, inv_n, inv_rn]; field_simp [hr₀.ne', hn_pos.ne']; ring
  have harg : q n / (2 * Real.exp 1 * (1 + q n * r / 2 - inv_n n / 2 + inv_rn n / 4)) =
      (K n : ℝ) / (2 * Real.exp 1 * (r * ((n : ℝ) + ((K n : ℝ) - 1) / 2) + 1 / 4)) := by
    rw [hden_eq]; dsimp [q]
    have hden_pos : 0 < r * ((n : ℝ) + ((K n : ℝ) - 1) / 2) + 1 / 4 := by positivity
    field_simp [hrn_pos.ne', hden_pos.ne']
  have hf_eq : f_seq n = r ^ 2 * (n : ℝ) ^ 2 * ((12 / ((K n : ℝ) ^ 2 - 1)) *
      max (Real.log ((K n : ℝ) /
        (2 * Real.exp 1 * (r * ((n : ℝ) + ((K n : ℝ) - 1) / 2) + 1 / 4)))) 0) := by
    dsimp [f_seq]; rw [hfac, harg, mul_assoc]
  exact EReal.coe_le_coe_iff.mpr (hf_eq ▸ mul_le_mul_of_nonneg_left hfin (by positivity))

/-- **Small-$r$ limit of the uniform many-count bound**: evaluating the asymptotic coefficient at
$a = 2e^{3/2}$ and letting $r \downarrow 0$ yields $3/(2e^3)$. -/
theorem uniform_many_count_small_r :
    Filter.Tendsto (fun r : ℝ ↦ (12 / (2 * Real.exp (3 / 2)) ^ 2) *
      max (Real.log ((2 * Real.exp (3 / 2)) / (2 * Real.exp 1 *
        (1 + (2 * Real.exp (3 / 2)) * r / 2)))) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / (2 * Real.exp 3))) := by
  let a₀ : ℝ := 2 * Real.exp (3 / 2)
  let g : ℝ → ℝ := fun r ↦ (12 / a₀ ^ 2) *
    max (Real.log (a₀ / (2 * Real.exp 1 * (1 + a₀ * r / 2)))) 0
  have hg_cont : ContinuousAt g 0 := by
    have hquot : ContinuousAt (fun r : ℝ ↦ a₀ / (2 * Real.exp 1 * (1 + a₀ * r / 2))) 0 :=
      continuousAt_const.div (by fun_prop) (by positivity)
    exact continuousAt_const.mul ((hquot.log (by positivity)).max continuousAt_const)
  have hg0 : g 0 = 3 / (2 * Real.exp 3) := by
    have hexp_sq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by rw [sq, ← Real.exp_add]; norm_num
    have harg : a₀ / (2 * Real.exp 1 * (1 + a₀ * 0 / 2)) = Real.exp (1 / 2) := by
      dsimp [a₀]
      rw [mul_zero, zero_div, add_zero, mul_one, mul_div_mul_left _ _ two_ne_zero, ← Real.exp_sub]
      norm_num
    dsimp [g]; rw [harg, Real.log_exp, max_eq_left (by norm_num)]
    dsimp [a₀]; rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hexp_sq]; ring
  rw [← hg0]
  exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Exact upper bound for the uniform small-$r$ expression**: for every $a > 0$,
$\frac{12}{a^2} \left[\log \frac{a}{2e}\right]_+ \le \frac{3}{2e^3}$. -/
theorem uniform_many_count_limit_le_three_div_two_exp_three {a : ℝ} (ha : 0 < a) :
    (12 / a ^ 2) * max (Real.log (a / (2 * Real.exp 1))) 0 ≤ 3 / (2 * Real.exp 3) := by
  rcases le_or_gt a (2 * Real.exp 1) with ha_le | ha_gt
  · have hlog := Real.log_nonpos (div_nonneg ha.le (by positivity))
      ((div_le_one (by positivity)).mpr ha_le)
    rw [max_eq_right hlog, mul_zero]; positivity
  · let u : ℝ := Real.log (a / (2 * Real.exp 1))
    have hu_pos : 0 < u := Real.log_pos ((one_lt_div (by positivity)).mpr ha_gt)
    rw [max_eq_left hu_pos.le]
    have ha_eq : a = 2 * Real.exp (u + 1) := by
      rw [Real.exp_add, Real.exp_log (div_pos ha (by positivity))]
      field_simp [(Real.exp_pos 1).ne']
    have ha_sq : a ^ 2 = 4 * Real.exp (2 * u + 2) := by
      rw [ha_eq, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq, ← Real.exp_add]; ring_nf
    have hexp_u : 2 * u ≤ Real.exp (2 * u - 1) := by linarith [Real.add_one_le_exp (2 * u - 1)]
    have hmul : 2 * u * Real.exp 3 ≤ Real.exp (2 * u + 2) := by
      have h := mul_le_mul_of_nonneg_right hexp_u (Real.exp_pos 3).le
      rwa [← Real.exp_add, show 2 * u - 1 + 3 = 2 * u + 2 by ring] at h
    rw [ha_sq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- **Attainment of the uniform small-$r$ maximum**: the upper bound $3/(2e^3)$ is attained at
$a = 2e^{3/2}$. -/
theorem uniform_many_count_limit_attained :
    (12 / (2 * Real.exp (3 / 2)) ^ 2) *
      max (Real.log ((2 * Real.exp (3 / 2)) / (2 * Real.exp 1))) 0 = 3 / (2 * Real.exp 3) := by
  have harg : (2 * Real.exp (3 / 2 : ℝ)) / (2 * Real.exp 1) = Real.exp (1 / 2) := by
    rw [mul_div_mul_left _ _ two_ne_zero, ← Real.exp_sub]; norm_num
  have hexp_sq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by rw [sq, ← Real.exp_add]; norm_num
  rw [harg, Real.log_exp, max_eq_left (by norm_num), mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
    hexp_sq]
  ring

end UniformManyCount

end Papers.arxiv_2607_14406
