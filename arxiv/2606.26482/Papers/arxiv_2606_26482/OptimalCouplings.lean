module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.Defs
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter
public import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FrechetMean

/-!
# Multi-Marginal Optimal Couplings, Wasserstein Barycenters, and Gaussian Transport

This module formalizes the foundational optimal transport results, Wasserstein space and barycenter
properties, Gaussian `W₂` closed forms, multi-source empirical risk functional, and compiling
errata counterexamples with sharp repairs inside `namespace Papers.«arxiv-2606.26482»` for Luo and
Zhang (`arXiv:2606.26482v1`), all proved under standard Lean axioms.

## Main declarations

- **Tightness of multi-marginal transference plans**:
  `Papers.«arxiv-2606.26482».isTightMeasureSet_pi_of_map`,
  `Papers.«arxiv-2606.26482».isTightMeasureSet_setOf_isMultiCoupling`,
  `Papers.«arxiv-2606.26482».isTightMeasureSet_setOf_isMultiCoupling_probabilityMeasure`.
- **Weak lower semicontinuity of signed cost functionals**:
  `Papers.«arxiv-2606.26482».le_liminf_splitPlanCost_of_tendsto`,
  `Papers.«arxiv-2606.26482».le_liminf_splitPlanCost_pi_of_tendsto`,
  `Papers.«arxiv-2606.26482».le_liminf_integral_of_tendsto_split`,
  `Papers.«arxiv-2606.26482».le_liminf_lintegral_ofReal_add_integral_of_tendsto_split`,
  `Papers.«arxiv-2606.26482».lowerSemicontinuous_lintegral_pi_of_nonneg`.
- **Existence of optimal multi-couplings on closed subsets**:
  `Papers.«arxiv-2606.26482».exists_isMultiCoupling_mem_isMinOn_of_isClosed_ereal`,
  `Papers.«arxiv-2606.26482».exists_isMultiCoupling_mem_isMinOn_of_isClosed`,
  `Papers.«arxiv-2606.26482».exists_isMultiCoupling_isMinOn_splitPlanCost`,
  `Papers.«arxiv-2606.26482».exists_hasLaw_isMinOn_of_isClosed`.
- **Wasserstein moments, barycenters, Gaussian `W₂` transport, and errata counterexamples**:
  `Papers.«arxiv-2606.26482».hasFiniteMoment_iff_forall_lintegral_edist_rpow_lt_top`,
  `Papers.«arxiv-2606.26482».hasFiniteMoment_iff_forall_integrable_dist_rpow`,
  `Papers.«arxiv-2606.26482».hasFiniteMoment_subtype_iff_exists_lintegral_edist_rpow_lt_top`,
  `Papers.«arxiv-2606.26482».wassersteinEDist_rpow_eq_iInf_lintegral`,
  `Papers.«arxiv-2606.26482».exists_wassersteinBarycenter_of_isWeightVec`,
  `Papers.«arxiv-2606.26482».gaussianWassersteinSq_eq_trace_sub`,
  `Papers.«arxiv-2606.26482».wassersteinEDist_two_multivariateGaussian_rpow_two_eq`,
  `Papers.«arxiv-2606.26482».affineGeometricMean_eq_sqrt_mul_mul_sqrt`,
  `Papers.«arxiv-2606.26482».mul_affineGeometricMean_linear_sq`,
  `Papers.«arxiv-2606.26482».isOptimalCoupling_graphPlan_affineGeometricMean`,
  `Papers.«arxiv-2606.26482».erratum_literal_gaussian_density_lintegral_top`,
  `Papers.«arxiv-2606.26482».multivariateGaussian_eq_withDensity_and_lintegral_eq_one`,
  `Papers.«arxiv-2606.26482».erratum_literal_gaussian_w2_sq_counterexample`.
- **Multi-source domain adaptation empirical risk and concrete `Fin 2` witnesses**:
  `Papers.«arxiv-2606.26482».empiricalRisk`,
  `Papers.«arxiv-2606.26482».empiricalRisk_nonneg`,
  `Papers.«arxiv-2606.26482».empiricalRisk_le`,
  `Papers.«arxiv-2606.26482».empiricalRisk_eq_convexComb`,
  `Papers.«arxiv-2606.26482».exists_isMultiCoupling_mem_isMinOn_fin_two`,
  `Papers.«arxiv-2606.26482».exists_not_isMinOn_of_not_isClosed_fin_two`,
  `Papers.«arxiv-2606.26482».wasserstein_gaussian_affine_fin_two`,
  `Papers.«arxiv-2606.26482».domainAdaptation_fin_two_witness`.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`), Section 2
  (`\label{sec:Pre}`, lines 300–423): `\label{eq:Wp}`, `\label{thm:existence of infimum}`,
  `\label{lem:Lower semicontinuity of the cost functional}`,
  `\label{lem:Tightness of transference plans}`, Wasserstein barycenters (lines 389–398), Gaussian
  `W₂` transport (lines 401–414), and `\label{sec:Optimal transport for domain adaptation}`
  (lines 416–423). See `README.md#formalization-notes` for the Section 2.2 Gaussian display notes.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Ring Set TauCeti
open scoped ENNReal InnerProductSpace RealInnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Tightness of Multi-Marginal Transference Plans -/

section Tightness

variable {ι : Type*} {X : ι → Type*} [∀ k, TopologicalSpace (X k)] [∀ k, MeasurableSpace (X k)]

/-- A set of measures on a finite product space is tight whenever each coordinate marginal image
family is tight. -/
theorem isTightMeasureSet_pi_of_map [Finite ι] {S : Set (Measure (∀ k, X k))}
    (hS : ∀ k, IsTightMeasureSet ((fun π : Measure (∀ k, X k) ↦ π.map (Function.eval k)) '' S)) :
    IsTightMeasureSet S := by
  have := Fintype.ofFinite ι
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  choose K hK hKμ using fun k ↦ (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hS k))
    _ (ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _))
  refine ⟨univ.pi K, isCompact_univ_pi hK, fun π hπ ↦ ?_⟩
  have hsub : (univ.pi K)ᶜ ⊆ ⋃ k, Function.eval k ⁻¹' (K k)ᶜ := fun x hx ↦ by
    simpa only [Set.mem_pi, mem_univ, true_implies, not_forall, mem_iUnion, mem_preimage,
      mem_compl_iff, Function.eval] using hx
  calc π (univ.pi K)ᶜ ≤ ∑ k, π (Function.eval k ⁻¹' (K k)ᶜ) :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ k, (π.map (Function.eval k)) (K k)ᶜ :=
        Finset.sum_le_sum fun k _ ↦ Measure.le_map_apply (measurable_pi_apply k).aemeasurable _
    _ ≤ ∑ _k : ι, ε / Fintype.card ι := Finset.sum_le_sum fun k _ ↦ hKμ k _ ⟨π, hπ, rfl⟩
    _ ≤ ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact ENNReal.mul_div_le

/-- Multi-marginal transference plans whose marginals range over tight sets `T k` form a tight
set of measures on the product space. -/
theorem isTightMeasureSet_setOf_isMultiCoupling [Finite ι] {T : ∀ k, Set (Measure (X k))}
    (hT : ∀ k, IsTightMeasureSet (T k)) : IsTightMeasureSet {π : Measure (∀ k, X k) |
      ∃ μ : ∀ k, Measure (X k), (∀ k, μ k ∈ T k) ∧ TauCeti.Measure.IsMultiCoupling π μ} := by
  refine isTightMeasureSet_pi_of_map fun k ↦ (hT k).subset ?_
  rintro - ⟨π, ⟨μ, hμ, hπ⟩, rfl⟩
  beta_reduce
  rw [hπ.marginal_eq k]
  exact hμ k

/-- Tightness of multi-marginal transference plans with `ProbabilityMeasure` marginals ranging
over tight subsets. -/
theorem isTightMeasureSet_setOf_isMultiCoupling_probabilityMeasure [Finite ι]
    {T : ∀ k, Set (ProbabilityMeasure (X k))} (hT : ∀ k, IsTightMeasureSet
      ((fun ν : ProbabilityMeasure (X k) ↦ (ν : Measure (X k))) '' T k)) :
    IsTightMeasureSet {π : Measure (∀ k, X k) | ∃ μ : ∀ k, ProbabilityMeasure (X k),
      (∀ k, μ k ∈ T k) ∧ TauCeti.Measure.IsMultiCoupling π (fun k ↦ (μ k : Measure (X k)))} :=
  (isTightMeasureSet_setOf_isMultiCoupling hT).subset fun _ ⟨μ, hμ, hπ⟩ ↦
    ⟨fun k ↦ (μ k : Measure (X k)), fun k ↦ ⟨μ k, hμ k, rfl⟩, hπ⟩

end Tightness

/-! ### 2. Lower Semicontinuity of the Signed Cost Functional -/

section CostLSC

private lemma lowerSemicontinuous_sub_toENNReal {Ω : Type*} [TopologicalSpace Ω]
    {c h : Ω → EReal} (hc : LowerSemicontinuous c) (hh : UpperSemicontinuous h)
    (hc_bot : ∀ x, c x ≠ ⊥) (hh_top : ∀ x, h x ≠ ⊤) :
    LowerSemicontinuous (fun x ↦ (c x - h x).toENNReal) := by
  have hsub : LowerSemicontinuous (fun x ↦ c x - h x) := by
    simp_rw [sub_eq_add_neg]
    exact hc.add' (continuous_neg.comp_upperSemicontinuous_antitone hh
      fun _ _ hab ↦ EReal.neg_le_neg_iff.mpr hab) fun x ↦
        EReal.continuousAt_add (.inr (by simp [hh_top x])) (.inl (hc_bot x))
  exact EReal.continuous_toENNReal.comp_lowerSemicontinuous hsub
    fun _ _ hab ↦ EReal.toENNReal_le_toENNReal hab

private lemma coe_ennreal_add_le_liminf {γ : Type*} {L : Filter γ} {A : γ → ℝ≥0∞} {A₀ : ℝ≥0∞}
    {g : γ → ℝ} {a : ℝ} (hA : A₀ ≤ liminf A L) (hg : Tendsto g L (𝓝 a)) :
    (A₀ : EReal) + (a : EReal) ≤ liminf (fun l ↦ (A l : EReal) + (g l : EReal)) L := by
  rcases L.eq_or_neBot with rfl | _
  · simp
  have hA' : (A₀ : EReal) ≤ liminf (fun l ↦ (A l : EReal)) L := by
    rw [le_liminf_iff]
    intro b hb
    by_cases hb0 : b < 0
    · exact Filter.Eventually.of_forall fun l ↦ hb0.trans_le (EReal.coe_ennreal_nonneg (A l))
    · have h0b : 0 ≤ b := not_lt.1 hb0
      have hlt : b.toENNReal < A₀ := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal h0b]
        exact hb
      filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hA)] with l hl
      rwa [← EReal.coe_toENNReal h0b, EReal.coe_ennreal_lt_coe_ennreal_iff]
  calc (A₀ : EReal) + (a : EReal) ≤ liminf (fun l ↦ (A l : EReal)) L +
        liminf (fun l ↦ (g l : EReal)) L := by
          rw [← (EReal.tendsto_coe.mpr hg).liminf_eq]
          exact add_le_add hA' le_rfl
    _ ≤ liminf (fun l ↦ (A l : EReal) + (g l : EReal)) L := EReal.le_liminf_add

/-- Filter-based weak lower semicontinuity of `splitPlanCost c h` on `ProbabilityMeasure Ω` for
lower semicontinuous `c : Ω → ℝ ∪ {+∞}` and upper semicontinuous `h : Ω → ℝ ∪ {-∞}`. -/
theorem le_liminf_splitPlanCost_of_tendsto {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {γ : Type*} {L : Filter γ} {c h : Ω → EReal}
    (hc : LowerSemicontinuous c) (hh : UpperSemicontinuous h) (hc_bot : ∀ x, c x ≠ ⊥)
    (hh_top : ∀ x, h x ≠ ⊤) {πs : γ → ProbabilityMeasure Ω} {π : ProbabilityMeasure Ω}
    (hπ : Tendsto πs L (𝓝 π)) (hint : Tendsto (fun l ↦ ∫ x, (h x).toReal ∂(πs l : Measure Ω))
      L (𝓝 (∫ x, (h x).toReal ∂(π : Measure Ω)))) :
    splitPlanCost c h π.toMeasure ≤ liminf (fun l ↦ splitPlanCost c h (πs l).toMeasure) L := by
  simp_rw [splitPlanCost_def]
  exact coe_ennreal_add_le_liminf (le_liminf_lintegral_of_tendsto_probabilityMeasure
    (lowerSemicontinuous_sub_toENNReal hc hh hc_bot hh_top) hπ) hint

/-- Sequential weak lower semicontinuity of `splitPlanCost c h` on finite products of
pseudometrizable spaces for `EReal`-valued `c` (`c x ≠ ⊥`) and `h ≤ c` (`h x ≠ ⊤`). -/
theorem le_liminf_splitPlanCost_pi_of_tendsto {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ k, TopologicalSpace (X k)] [∀ k, TopologicalSpace.PseudoMetrizableSpace (X k)]
    [∀ k, MeasurableSpace (X k)] [OpensMeasurableSpace (∀ k, X k)] {c h : (∀ k, X k) → EReal}
    (hc : LowerSemicontinuous c) (hh : UpperSemicontinuous h) (hc_bot : ∀ x, c x ≠ ⊥)
    (hh_top : ∀ x, h x ≠ ⊤) {πs : ℕ → ProbabilityMeasure (∀ k, X k)}
    {π : ProbabilityMeasure (∀ k, X k)} (hπ : Tendsto πs atTop (𝓝 π))
    (hint : Tendsto (fun l ↦ ∫ x, (h x).toReal ∂(πs l : Measure (∀ k, X k))) atTop
      (𝓝 (∫ x, (h x).toReal ∂(π : Measure (∀ k, X k))))) :
    splitPlanCost c h π.toMeasure ≤ liminf (fun l ↦ splitPlanCost c h (πs l).toMeasure) atTop := by
  let : PseudoMetricSpace (∀ k, X k) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (∀ k, X k)
  exact le_liminf_splitPlanCost_of_tendsto hc hh hc_bot hh_top hπ hint

/-- Sequential weak lower semicontinuity of the split cost functional on a finite product when
`h : (∀ k, X k) → ℝ` is real-valued upper semicontinuous with `(h x : EReal) ≤ c x`. -/
theorem le_liminf_integral_of_tendsto_split {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ k, TopologicalSpace (X k)] [∀ k, TopologicalSpace.PseudoMetrizableSpace (X k)]
    [∀ k, MeasurableSpace (X k)] [OpensMeasurableSpace (∀ k, X k)] {c : (∀ k, X k) → EReal}
    {h : (∀ k, X k) → ℝ} (hc : LowerSemicontinuous c) (hh : UpperSemicontinuous h)
    (hle : ∀ x, (h x : EReal) ≤ c x) {πs : ℕ → ProbabilityMeasure (∀ k, X k)}
    {π : ProbabilityMeasure (∀ k, X k)} (hπ : Tendsto πs atTop (𝓝 π)) (hint : Tendsto
      (fun l ↦ ∫ x, h x ∂(πs l : Measure (∀ k, X k))) atTop
      (𝓝 (∫ x, h x ∂(π : Measure (∀ k, X k))))) :
    ((∫⁻ x, (c x - (h x : EReal)).toENNReal ∂(π : Measure (∀ k, X k)) : ℝ≥0∞) : EReal) +
        ((∫ x, h x ∂(π : Measure (∀ k, X k)) : ℝ) : EReal) ≤ liminf (fun l ↦
      ((∫⁻ x, (c x - (h x : EReal)).toENNReal ∂(πs l : Measure (∀ k, X k)) : ℝ≥0∞) : EReal) +
        ((∫ x, h x ∂(πs l : Measure (∀ k, X k)) : ℝ) : EReal)) atTop := by
  have hhE : UpperSemicontinuous (fun x ↦ (h x : EReal)) :=
    continuous_coe_real_ereal.comp_upperSemicontinuous hh EReal.coe_strictMono.monotone
  have h := le_liminf_splitPlanCost_pi_of_tendsto hc hhE
    (fun x ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hle x)) (fun _ ↦ EReal.coe_ne_top _)
    hπ (by simpa only [EReal.toReal_coe] using hint)
  simpa only [splitPlanCost_def, EReal.toReal_coe] using h

/-- Real-valued cost specialization of weak lower semicontinuity using
`ENNReal.ofReal (c x - h x)`. -/
theorem le_liminf_lintegral_ofReal_add_integral_of_tendsto_split {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ k, TopologicalSpace (X k)]
    [∀ k, TopologicalSpace.PseudoMetrizableSpace (X k)] [∀ k, MeasurableSpace (X k)]
    [OpensMeasurableSpace (∀ k, X k)] {c h : (∀ k, X k) → ℝ} (hc : LowerSemicontinuous c)
    (hh : UpperSemicontinuous h) (hle : ∀ x, h x ≤ c x)
    {πs : ℕ → ProbabilityMeasure (∀ k, X k)} {π : ProbabilityMeasure (∀ k, X k)}
    (hπ : Tendsto πs atTop (𝓝 π)) (hint : Tendsto
      (fun l ↦ ∫ x, h x ∂(πs l : Measure (∀ k, X k))) atTop
      (𝓝 (∫ x, h x ∂(π : Measure (∀ k, X k))))) :
    ((∫⁻ x, ENNReal.ofReal (c x - h x) ∂(π : Measure (∀ k, X k)) : ℝ≥0∞) : EReal) +
        ((∫ x, h x ∂(π : Measure (∀ k, X k)) : ℝ) : EReal) ≤ liminf (fun l ↦
      ((∫⁻ x, ENNReal.ofReal (c x - h x) ∂(πs l : Measure (∀ k, X k)) : ℝ≥0∞) : EReal) +
        ((∫ x, h x ∂(πs l : Measure (∀ k, X k)) : ℝ) : EReal)) atTop := by
  have hcE : LowerSemicontinuous (fun x ↦ (c x : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hc EReal.coe_strictMono.monotone
  have hres (x : ∀ k, X k) :
      ((c x : EReal) - (h x : EReal)).toENNReal = ENNReal.ofReal (c x - h x) := by
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
  simpa only [hres] using le_liminf_integral_of_tendsto_split hcE hh
    (fun x ↦ EReal.coe_le_coe_iff.2 (hle x)) hπ hint

/-- Nonnegative lower semicontinuous costs on finite products induce weakly lower semicontinuous
lintegral functionals on `ProbabilityMeasure`. -/
theorem lowerSemicontinuous_lintegral_pi_of_nonneg {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ k, TopologicalSpace (X k)] [∀ k, TopologicalSpace.PseudoMetrizableSpace (X k)]
    [∀ k, MeasurableSpace (X k)] [OpensMeasurableSpace (∀ k, X k)] {c : (∀ k, X k) → ℝ≥0∞}
    (hc : LowerSemicontinuous c) : LowerSemicontinuous fun π : ProbabilityMeasure (∀ k, X k) ↦
      ∫⁻ x, c x ∂(π : Measure (∀ k, X k)) := by
  let : PseudoMetricSpace (∀ k, X k) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (∀ k, X k)
  exact lowerSemicontinuous_lintegral_probabilityMeasure hc

end CostLSC

/-! ### 3. Existence of Optimal Multi-Marginal Couplings on Closed Subsets -/

section Existence

private lemma ereal_finsetSum_ne_top {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma upperSemicontinuous_finsetSum_ereal {α Ω : Type*} [TopologicalSpace Ω] (s : Finset α)
    {f : α → Ω → EReal} (hf : ∀ i ∈ s, UpperSemicontinuous (f i))
    (htop : ∀ i ∈ s, ∀ x, f i x ≠ ⊤) :
    UpperSemicontinuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [upperSemicontinuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_usc := hf a (Finset.mem_insert_self a s)
    have hs_usc := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))
    exact ha_usc.add' hs_usc fun x ↦ EReal.continuousAt_add
      (.inl (htop a (Finset.mem_insert_self a s) x))
      (.inr (ereal_finsetSum_ne_top s fun i hi ↦ htop i (Finset.mem_insert_of_mem hi) x))

private lemma ereal_finsetSum_eq_coe_toReal {α : Type*} (s : Finset α) {f : α → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add,
      EReal.coe_toReal (htop a (Finset.mem_insert_self a s))
        (hbot a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

variable {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ k, TopologicalSpace (X k)]
  [∀ k, PolishSpace (X k)] [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]

/-- Existence of an optimal coupling on a closed subset `J` of multi-couplings for `EReal`-valued
upper semicontinuous marginal lower bounds `u k : X k → ℝ ∪ {-∞}` (`u k x ≠ ⊤`, a.e. `≠ ⊥`, and
`toReal`-integrable) and lower semicontinuous cost `c : (∀ k, X k) → ℝ ∪ {+∞}`. -/
theorem exists_isMultiCoupling_mem_isMinOn_of_isClosed_ereal {μ : ∀ k, Measure (X k)}
    [∀ k, IsProbabilityMeasure (μ k)] {u : ∀ k, X k → EReal}
    (hu_top : ∀ k x, u k x ≠ ⊤) (hu_ae_bot : ∀ k, ∀ᵐ y ∂μ k, u k y ≠ ⊥)
    (hu_usc : ∀ k, UpperSemicontinuous (u k))
    (hu_int : ∀ k, Integrable (fun y ↦ (u k y).toReal) (μ k))
    {c : (∀ k, X k) → EReal} (hc_lsc : LowerSemicontinuous c) (hc_bot : ∀ x, c x ≠ ⊥)
    (huc : ∀ x, ∑ k, u k (x k) ≤ c x)
    {J : Set (ProbabilityMeasure (∀ k, X k))} (hJ_closed : IsClosed J)
    (hJ_sub : ∀ π ∈ J, TauCeti.Measure.IsMultiCoupling π.toMeasure μ)
    (hJ_lt : (⨅ π ∈ J, splitPlanCost c (fun x ↦ ∑ k, u k (x k)) π.toMeasure) < ⊤) :
    ∃ γ ∈ J, IsMinOn (fun π : ProbabilityMeasure (∀ k, X k) ↦
        splitPlanCost c (fun x ↦ ∑ k, u k (x k)) π.toMeasure) J γ ∧
      (∀ᵐ x ∂γ.toMeasure,
        ((c x - ∑ k, u k (x k)).toENNReal : EReal) + ∑ k, u k (x k) = c x) := by
  have hJne : J.Nonempty := by
    by_contra hne
    exact hJ_lt.ne (iInf_eq_top.2 fun π ↦ iInf_eq_top.2 fun hπ ↦ absurd ⟨π, hπ⟩ hne)
  let μp : ∀ k, ProbabilityMeasure (X k) := fun k ↦ ⟨μ k, inferInstance⟩
  let hsum : (∀ k, X k) → EReal := fun x ↦ ∑ k, u k (x k)
  have hh_top : ∀ x, hsum x ≠ ⊤ := fun x ↦ ereal_finsetSum_ne_top Finset.univ fun k _ ↦ hu_top k _
  have husc_sum : UpperSemicontinuous hsum :=
    upperSemicontinuous_finsetSum_ereal Finset.univ
      (fun k _ ↦ (hu_usc k).comp (continuous_apply k)) (fun k _ x ↦ hu_top k (x k))
  let : PseudoMetricSpace (∀ k, X k) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (∀ k, X k)
  let C_u : ℝ := ∑ k, ∫ y, (u k y).toReal ∂μ k
  let F : ProbabilityMeasure (∀ k, X k) → EReal := fun π ↦
    ((∫⁻ x, (c x - hsum x).toENNReal ∂π.toMeasure : ℝ≥0∞) : EReal) + (C_u : EReal)
  have hF_lsc : LowerSemicontinuous F :=
    (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_lintegral_probabilityMeasure
        (lowerSemicontinuous_sub_toENNReal hc_lsc husc_sum hc_bot hh_top))
      EReal.coe_ennreal_strictMono.monotone).add'
      lowerSemicontinuous_const fun _ ↦ EReal.continuousAt_add
        (.inr (EReal.coe_ne_bot C_u)) (.inr (EReal.coe_ne_top C_u))
  have hae_bot_of_mem (π : ProbabilityMeasure (∀ k, X k)) (hπ : π ∈ J) :
      ∀ᵐ x ∂π.toMeasure, ∀ k, u k (x k) ≠ ⊥ := by
    refine ae_all_iff.2 fun k ↦ ?_
    have hmp : MeasurePreserving (Function.eval k) π.toMeasure (μ k) :=
      ⟨measurable_pi_apply k, (hJ_sub π hπ).marginal_eq k⟩
    exact hmp.quasiMeasurePreserving.ae (hu_ae_bot k)
  have hFeq : ∀ π ∈ J, splitPlanCost c hsum π.toMeasure = F π := fun π hπ ↦ by
    have hmp (k : ι) : MeasurePreserving (Function.eval k) π.toMeasure (μ k) :=
      ⟨measurable_pi_apply k, (hJ_sub π hπ).marginal_eq k⟩
    have hae_toReal : (fun x ↦ (hsum x).toReal) =ᵐ[π.toMeasure]
        fun x ↦ ∑ k, (u k (x k)).toReal := by
      filter_upwards [hae_bot_of_mem π hπ] with x hx
      dsimp only [hsum]
      rw [ereal_finsetSum_eq_coe_toReal Finset.univ (fun k _ ↦ hx k) (fun k _ ↦ hu_top k (x k)),
        EReal.toReal_coe]
    have hint_k (k : ι) : Integrable (fun x : ∀ j, X j ↦ (u k (x k)).toReal) π.toMeasure :=
      ((hmp k).integrable_comp (hu_int k).aestronglyMeasurable).2 (hu_int k)
    rw [splitPlanCost_def, integral_congr_ae hae_toReal,
      show (∫ x, ∑ k, (u k (x k)).toReal ∂π.toMeasure) = C_u from
        (integral_finsetSum _ fun k _ ↦ hint_k k).trans
          (Finset.sum_congr rfl fun k _ ↦
            (hJ_sub π hπ).integral_comp_eval k (hu_int k).aestronglyMeasurable)]
  obtain ⟨γ, hγJ, hγmin⟩ := (hF_lsc.lowerSemicontinuousOn J).exists_isMinOn hJne
    ((isCompact_setOfPred_isMultiCoupling (μ := μp) fun _ ↦
      isTightMeasureSet_singleton).of_isClosed_subset hJ_closed fun π hπ ↦ hJ_sub π hπ)
  refine ⟨γ, hγJ, fun π hπ ↦ ?_, ?_⟩
  · change splitPlanCost c hsum γ.toMeasure ≤ splitPlanCost c hsum π.toMeasure
    rw [hFeq γ hγJ, hFeq π hπ]
    exact hγmin hπ
  · filter_upwards [hae_bot_of_mem γ hγJ] with x hx
    let r : ℝ := ∑ k, (u k (x k)).toReal
    have hr : ∑ k, u k (x k) = (r : EReal) :=
      ereal_finsetSum_eq_coe_toReal Finset.univ (fun k _ ↦ hx k) (fun k _ ↦ hu_top k (x k))
    have hle : (r : EReal) ≤ c x := hr ▸ huc x
    have h0 : 0 ≤ c x - (r : EReal) :=
      (EReal.sub_nonneg (.inr (EReal.coe_ne_top r)) (.inr (EReal.coe_ne_bot r))).2 hle
    rw [hr, EReal.coe_toENNReal h0, EReal.sub_add_cancel]

/-- Existence of an optimal coupling on a closed subset `J` of multi-couplings for real-valued
upper semicontinuous marginal lower bounds `u k : X k → ℝ`. -/
theorem exists_isMultiCoupling_mem_isMinOn_of_isClosed {μ : ∀ k, Measure (X k)}
    [∀ k, IsProbabilityMeasure (μ k)] {u : ∀ k, X k → ℝ}
    (hu_usc : ∀ k, UpperSemicontinuous (u k)) (hu_int : ∀ k, Integrable (u k) (μ k))
    {c : (∀ k, X k) → EReal} (hc_lsc : LowerSemicontinuous c)
    (huc : ∀ x, ((∑ k, u k (x k) : ℝ) : EReal) ≤ c x)
    {J : Set (ProbabilityMeasure (∀ k, X k))} (hJ_closed : IsClosed J)
    (hJ_sub : ∀ π ∈ J, TauCeti.Measure.IsMultiCoupling π.toMeasure μ)
    (hJ_lt : (⨅ π ∈ J,
      splitPlanCost c (fun x ↦ ((∑ k, u k (x k) : ℝ) : EReal)) π.toMeasure) < ⊤) :
    ∃ γ ∈ J, IsMinOn (fun π : ProbabilityMeasure (∀ k, X k) ↦
        splitPlanCost c (fun x ↦ ((∑ k, u k (x k) : ℝ) : EReal)) π.toMeasure) J γ := by
  have hsum_pt (x : ∀ k, X k) :
      ∑ k, ((u k (x k) : ℝ) : EReal) = ((∑ k, u k (x k) : ℝ) : EReal) := by
    simpa only [EReal.toReal_coe] using ereal_finsetSum_eq_coe_toReal Finset.univ
      (f := fun k ↦ ((u k (x k) : ℝ) : EReal))
      (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _)
  have hsum_eq : (fun x : ∀ k, X k ↦ ∑ k, ((u k (x k) : ℝ) : EReal)) =
      fun x ↦ ((∑ k, u k (x k) : ℝ) : EReal) := funext hsum_pt
  obtain ⟨γ, hγJ, hγmin, -⟩ := exists_isMultiCoupling_mem_isMinOn_of_isClosed_ereal
    (u := fun k y ↦ (u k y : EReal))
    (fun _ _ ↦ EReal.coe_ne_top _)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_bot _)
    (fun k ↦ continuous_coe_real_ereal.comp_upperSemicontinuous (hu_usc k)
      EReal.coe_strictMono.monotone)
    (fun k ↦ by simpa only [EReal.toReal_coe] using hu_int k)
    hc_lsc (fun x ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (huc x))
    (fun x ↦ (hsum_pt x).trans_le (huc x))
    hJ_closed hJ_sub (by simpa only [hsum_eq] using hJ_lt)
  exact ⟨γ, hγJ, by simpa only [hsum_eq] using hγmin⟩

/-- Full multi-coupling specialization `J = {π | IsMultiCoupling π.toMeasure μ}` of optimal
coupling existence. -/
theorem exists_isMultiCoupling_isMinOn_splitPlanCost {μ : ∀ k, Measure (X k)}
    [∀ k, IsProbabilityMeasure (μ k)] {u : ∀ k, X k → ℝ}
    (hu_usc : ∀ k, UpperSemicontinuous (u k)) (hu_int : ∀ k, Integrable (u k) (μ k))
    {c : (∀ k, X k) → EReal} (hc_lsc : LowerSemicontinuous c)
    (huc : ∀ x, ((∑ k, u k (x k) : ℝ) : EReal) ≤ c x)
    (hlt : (⨅ π ∈ {π : ProbabilityMeasure (∀ k, X k) |
      TauCeti.Measure.IsMultiCoupling π.toMeasure μ},
      splitPlanCost c (fun x ↦ ((∑ k, u k (x k) : ℝ) : EReal)) π.toMeasure) < ⊤) :
    ∃ γ : ProbabilityMeasure (∀ k, X k), TauCeti.Measure.IsMultiCoupling γ.toMeasure μ ∧
      IsMinOn (fun π : ProbabilityMeasure (∀ k, X k) ↦
        splitPlanCost c (fun x ↦ ((∑ k, u k (x k) : ℝ) : EReal)) π.toMeasure)
        {π : ProbabilityMeasure (∀ k, X k) | TauCeti.Measure.IsMultiCoupling π.toMeasure μ} γ :=
  exists_isMultiCoupling_mem_isMinOn_of_isClosed hu_usc hu_int hc_lsc huc
    (isClosed_setOfPred_isMultiCoupling fun k ↦ ⟨μ k, inferInstance⟩) (fun _ hπ ↦ hπ) hlt

/-- Random-variable formulation of optimal coupling existence on a closed subset `J`: constructs a
probability space `(Ω, P)` and random variables `X_rv k : Ω → X k` with marginal laws
`HasLaw (X_rv k) (μ k) P` whose joint law belongs to `J` and minimizes `splitPlanCost`. -/
theorem exists_hasLaw_isMinOn_of_isClosed {μ : ∀ k, Measure (X k)}
    [∀ k, IsProbabilityMeasure (μ k)] {u : ∀ k, X k → EReal}
    (hu_top : ∀ k x, u k x ≠ ⊤) (hu_ae_bot : ∀ k, ∀ᵐ y ∂μ k, u k y ≠ ⊥)
    (hu_usc : ∀ k, UpperSemicontinuous (u k))
    (hu_int : ∀ k, Integrable (fun y ↦ (u k y).toReal) (μ k))
    {c : (∀ k, X k) → EReal} (hc_lsc : LowerSemicontinuous c) (hc_bot : ∀ x, c x ≠ ⊥)
    (huc : ∀ x, ∑ k, u k (x k) ≤ c x)
    {J : Set (ProbabilityMeasure (∀ k, X k))} (hJ_closed : IsClosed J)
    (hJ_sub : ∀ π ∈ J, TauCeti.Measure.IsMultiCoupling π.toMeasure μ)
    (hJ_lt : (⨅ π ∈ J, splitPlanCost c (fun x ↦ ∑ k, u k (x k)) π.toMeasure) < ⊤) :
    ∃ (Ω : Type (max u v)) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (X_rv : ∀ k, Ω → X k),
      (∀ k, @HasLaw Ω (X k) mΩ _ (X_rv k) (μ k) P) ∧
      ∃ γ ∈ J, @HasLaw Ω (∀ k, X k) mΩ _ (fun ω k ↦ X_rv k ω) γ.toMeasure P ∧
        IsMinOn (fun π : ProbabilityMeasure (∀ k, X k) ↦
          splitPlanCost c (fun x ↦ ∑ k, u k (x k)) π.toMeasure) J γ := by
  obtain ⟨γ, hγJ, hγmin, -⟩ := exists_isMultiCoupling_mem_isMinOn_of_isClosed_ereal
    hu_top hu_ae_bot hu_usc hu_int hc_lsc hc_bot huc hJ_closed hJ_sub hJ_lt
  exact ⟨∀ k, X k, inferInstance, γ.toMeasure, γ.prop, Function.eval,
    fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, (hJ_sub γ hγJ).marginal_eq k⟩,
    γ, hγJ, ⟨aemeasurable_id, Measure.map_id⟩, hγmin⟩

end Existence

/-! ### 4. Wasserstein Spaces, Barycenters, Gaussian OT, and Errata Counterexamples -/

section WassersteinAndGaussian

/-- Basepoint independence of `TauCeti.HasFiniteMoment` for `0 < p < ∞`. -/
theorem hasFiniteMoment_iff_forall_lintegral_edist_rpow_lt_top {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Nonempty Ω] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    HasFiniteMoment p μ ↔ ∀ x₀ : Ω, ∫⁻ x, edist x₀ x ^ p.toReal ∂μ < ⊤ :=
  ⟨fun hμ x₀ ↦ ((hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀ μ).1 hμ).lt_top,
    fun h ↦ let ⟨x₀⟩ := ‹Nonempty Ω›
      (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀ μ).2 (h x₀).ne⟩

/-- On Borel pseudometric spaces (`1 ≤ p < ∞`), finite `p`-th moment is equivalent to integrability
of `dist x x₀ ^ p.toReal` for every basepoint `x₀`. -/
theorem hasFiniteMoment_iff_forall_integrable_dist_rpow {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [Nonempty Ω] {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) (μ : ProbabilityMeasure Ω) : HasFiniteMoment p (μ : Measure Ω) ↔
      ∀ x₀ : Ω, Integrable (fun x ↦ dist x x₀ ^ p.toReal) (μ : Measure Ω) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  refine ⟨fun hμ x₀ ↦ ?_, fun hint ↦
    (hasFiniteMoment_iff_forall_lintegral_edist_rpow_lt_top hp0 hp (μ : Measure Ω)).2 fun x₀ ↦ ?_⟩
  · simpa only [Real.norm_eq_abs, abs_dist] using
      (memLp_dist_iff_memLp_edist.2
        (hμ.memLp measurable_edist_right.aestronglyMeasurable)).integrable_norm_rpow hp0 hp
  · rw [show ∫⁻ x, edist x₀ x ^ p.toReal ∂(μ : Measure Ω) =
        ENNReal.ofReal (∫ x, dist x x₀ ^ p.toReal ∂(μ : Measure Ω)) by
      rw [ofReal_integral_eq_lintegral_ofReal (hint x₀)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)]
      exact lintegral_congr fun x ↦ by
        rw [edist_dist, dist_comm, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg]]
    exact ENNReal.ofReal_lt_top

/-- Subtype characterization of `TauCeti.HasFiniteMoment p` on a subset `s ⊆ X`. -/
theorem hasFiniteMoment_subtype_iff_exists_lintegral_edist_rpow_lt_top {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (μ : ProbabilityMeasure s) : HasFiniteMoment p (μ : Measure s) ↔
      ∃ x₀ : s, ∫⁻ x, edist x₀ x ^ p.toReal ∂(μ : Measure s) < ⊤ :=
  ⟨fun h ↦ let ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (μ : Measure s)
      ⟨x₀, ((hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀ _).1 h).lt_top⟩,
    fun ⟨x₀, hx₀⟩ ↦ (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀ _).2 hx₀.ne⟩

/-- For `0 < p < ∞`, `wassersteinEDist p μ ν ^ p.toReal` equals the infimum of
`∫⁻ edist z.1 z.2 ^ p.toReal ∂π` over couplings `π` of `μ` and `ν`. -/
theorem wassersteinEDist_rpow_eq_iInf_lintegral {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (μ ν : Measure Ω) : wassersteinEDist p μ ν ^ p.toReal =
      ⨅ (π : Measure (Ω × Ω)) (_ : IsCoupling π μ ν), ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂π := by
  rw [wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp, transportCost_def]

/-- Existence of a `p`-Wasserstein barycenter on a proper Polish metric space for finitely many
measures `μ : ι → WassersteinSpace p Ω` and simplex weights `τ : ι → ℝ` (`IsWeightVec τ`),
attaining the weighted sum `∑ k, τ_k W_p(ν, μ_k)^p`. -/
theorem exists_wassersteinBarycenter_of_isWeightVec {ι Ω : Type*} [Fintype ι] [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [ProperSpace Ω] [PolishSpace Ω] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {τ : ι → ℝ} (hτ : IsWeightVec τ)
    (μ : ι → WassersteinSpace p Ω) :
    let w : ι → ℝ≥0 := fun k ↦ ⟨τ k, hτ.nonneg k⟩
    ∃ ν : WassersteinSpace p Ω,
      IsFrechetBarycenter p (∑ k, w k • Measure.dirac (μ k)) ν ∧
      IsMinOn (fun ν' : WassersteinSpace p Ω ↦
        ∑ k, ENNReal.ofReal (τ k) *
          wassersteinEDist p ((ν' : ProbabilityMeasure Ω) : Measure Ω)
            ((μ k : ProbabilityMeasure Ω) : Measure Ω) ^ p.toReal) Set.univ ν := by
  intro w
  have hw : ∑ k, w k = 1 :=
    NNReal.coe_injective (by rw [NNReal.coe_sum, NNReal.coe_one]; exact hτ.sum_eq_one)
  obtain ⟨ν, hν⟩ := WassersteinSpace.exists_isFrechetBarycenter_sum_smul_dirac hp_top hw μ
  refine ⟨ν, hν, ?_⟩
  have hmin := (WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn hp_top μ ν).1 hν
  have hcoe (k : ι) : ENNReal.ofReal (τ k) = (w k : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (hτ.nonneg k)
  simpa only [hcoe] using hmin

section GaussianOT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace-combined form of `TauCeti.gaussianWassersteinSq`. -/
theorem gaussianWassersteinSq_eq_trace_sub (m₀ m₁ : EuclideanSpace ℝ ι) (S₀ S₁ : Matrix ι ι ℝ) :
    gaussianWassersteinSq m₀ m₁ S₀ S₁ = ‖m₀ - m₁‖ ^ 2 +
      Matrix.trace (S₀ + S₁ - (2 : ℝ) • CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀)) := by
  rw [gaussianWassersteinSq_def, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- Closed-form squared `2`-Wasserstein distance between multivariate Gaussians with positive
semidefinite covariances `S₀, S₁`. -/
theorem wassersteinEDist_two_multivariateGaussian_rpow_two_eq {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosSemidef) (hS₁ : S₁.PosSemidef) (m₀ m₁ : EuclideanSpace ℝ ι) :
    wassersteinEDist 2 (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁) ^ (2 : ℝ) =
      ENNReal.ofReal (‖m₀ - m₁‖ ^ 2 +
        Matrix.trace (S₀ + S₁ - (2 : ℝ) • CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀))) := by
  rw [wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hS₀ hS₁,
    gaussianWassersteinSq_eq_trace_sub]

/-- Matrix square-root representation of the affine Gaussian optimal transport map
`TauCeti.Probability.affineGeometricMean` when `S₀` is positive definite. -/
theorem affineGeometricMean_eq_sqrt_mul_mul_sqrt {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (S₁ : Matrix ι ι ℝ) (m₀ m₁ x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁ x = ((CFC.sqrt S₀)⁻¹ *
      CFC.sqrt (CFC.sqrt S₀ * S₁ * CFC.sqrt S₀) * (CFC.sqrt S₀)⁻¹).toEuclideanLin (x - m₀) +
      m₁ := by
  rw [TauCeti.Probability.affineGeometricMean_sub,
    hS₀.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]

/-- Algebraic square identity `(S₀ A)^2 = S₀ S₁` and `S₀⁻¹ (S₀ A) = A` for the linear part
`A = geometricMean S₀⁻¹ʳ S₁` of the Gaussian optimal transport map. -/
theorem mul_affineGeometricMean_linear_sq {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef) :
    let A := geometricMean S₀⁻¹ʳ S₁
    (S₀ * A) * (S₀ * A) = S₀ * S₁ ∧ S₀⁻¹ * (S₀ * A) = A := by
  intro A
  have hH : (geometricMean S₀⁻¹ʳ S₁).IsHermitian := Matrix.isHermitian_geometricMean
  have hASA : A * S₀ * A = S₁ := by
    dsimp [A]
    simpa only [hH.eq] using hS₀.mul_mul_conjTranspose_geometricMean hS₁
  have _ : Invertible S₀ := hS₀.isUnit.invertible
  exact ⟨by calc (S₀ * A) * (S₀ * A) = S₀ * (A * S₀ * A) := by simp only [Matrix.mul_assoc]
      _ = S₀ * S₁ := by rw [hASA],
    by simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]⟩

/-- When `S₀` is positive definite and `S₁` is positive semidefinite,
`TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁` is a Kantorovich optimal transport map for
`edist ^ 2`, and its graph plan is an optimal coupling. -/
theorem isOptimalCoupling_graphPlan_affineGeometricMean {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef) (m₀ m₁ : EuclideanSpace ℝ ι) :
    IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2 ^ (2 : ℝ))
        (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁)
        (TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁) ∧
      IsOptimalCoupling
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2 ^ (2 : ℝ))
        (graphPlan (TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁)
          (multivariateGaussian m₀ S₀))
        (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁) := by
  let T := TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁
  let cHalf : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  have hopt :=
    TauCeti.Probability.isKantorovichOptimalTransportMap_affineGeometricMean hS₀ hS₁ m₀ m₁
  have hcost : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2 ^ (2 : ℝ)) =
      fun z ↦ (2 : ℝ≥0∞) * cHalf z := funext fun z ↦ by
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, show ‖z.1 - z.2‖ ^ 2 = 2 * (‖z.1 - z.2‖ ^ 2 / 2) by ring,
      ENNReal.ofReal_mul (by norm_num)]
    simp [cHalf]
  have hK : IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2 ^ (2 : ℝ))
      (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁) T := ⟨hopt.toHasLaw, by
    rw [hcost, transportMapCost_def, lintegral_const_mul' 2 (fun x ↦ cHalf (x, T x))
      ENNReal.ofNat_ne_top, transportCost_const_mul (by norm_num) ENNReal.ofNat_ne_top,
      ← transportMapCost_def, hopt.transportMapCost_eq]⟩
  exact ⟨hK, (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hK.toHasLaw
    (ENNReal.continuous_rpow_const.comp continuous_edist).measurable.aemeasurable).1 hK⟩

/-- Counterexample to the unscaled positive-exponent Gaussian density display: on
`EuclideanSpace ℝ (Fin 1)` with `m = 0` and `S = 1`, the literal expression
`(2π)^(-n/2) (det S)^(-n/2) exp ⟪x - m, S⁻¹ (x - m)⟫` integrates to `⊤ ≠ 1` with respect to
Lebesgue measure. -/
theorem erratum_literal_gaussian_density_lintegral_top :
    let m : EuclideanSpace ℝ (Fin 1) := 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let g_lit : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
        S.det ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
        Real.exp ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫
    S.PosDef ∧
      ∫⁻ x, ENNReal.ofReal (g_lit x) ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))) = ⊤ ∧
      ∫⁻ x, ENNReal.ofReal (g_lit x) ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))) ≠ 1 := by
  intro m S g_lit
  have hS : S.PosDef := Matrix.PosDef.one
  let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hle : ∀ x : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal c ≤ ENNReal.ofReal (g_lit x) := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [g_lit, m, S, c]
    rw [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one, inv_one,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply, sub_zero,
      real_inner_self_eq_norm_sq]
    exact le_mul_of_one_le_right hc_pos.le (Real.one_le_exp (sq_nonneg ‖x‖))
  have htop : ∫⁻ x, ENNReal.ofReal (g_lit x)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))) = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ENNReal.ofReal c * (volume : Measure (EuclideanSpace ℝ (Fin 1))) Set.univ := by
          rw [measure_univ_of_isAddLeftInvariant,
            ENNReal.mul_top (ENNReal.ofReal_pos.2 hc_pos).ne']
      _ = ∫⁻ _ : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal c ∂volume := by
          rw [lintegral_const]
      _ ≤ ∫⁻ x, ENNReal.ofReal (g_lit x) ∂volume := lintegral_mono hle
  exact ⟨hS, htop, by rw [htop]; exact ENNReal.top_ne_one⟩

/-- Sharp repaired Gaussian density theorem: for positive-definite `S`, `multivariateGaussian m S`
has Lebesgue density `(2π)^(-n/2) (det S)^(-1/2) exp (-⟪x - m, S⁻¹ (x - m)⟫ / 2)` integrating to
`1`, whereas for non-`PosDef` covariance `multivariateGaussian m S` is mutually singular with
respect to Lebesgue measure. -/
theorem multivariateGaussian_eq_withDensity_and_lintegral_eq_one {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m S =
        volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S) ∧
      ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x ∂volume = 1 ∧
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x ∂volume = 1 := by
  have hwd := TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
  have hlint : ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x ∂volume = 1 := by
    calc ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF m S x ∂volume
        = (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = multivariateGaussian m S Set.univ := by rw [← hwd]
      _ = 1 := measure_univ
  have hnonneg : ∀ x, 0 ≤ TauCeti.Probability.multivariateGaussianPDFReal m S x :=
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S
  have hmeas : Measurable (TauCeti.Probability.multivariateGaussianPDFReal m S) :=
    TauCeti.Probability.measurable_multivariateGaussianPDFReal m S
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg)]
    have heq : (fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x)) =
        TauCeti.Probability.multivariateGaussianPDF m S :=
      (TauCeti.Probability.multivariateGaussianPDF_def m S).symm
    rw [heq, hlint]
    exact ENNReal.one_lt_top
  have hreal : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x ∂volume = 1 := by
    have hof : ENNReal.ofReal
        (∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x ∂volume) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)]
      simpa only [← TauCeti.Probability.multivariateGaussianPDF_def] using hlint
    have hint_nn : 0 ≤ ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x ∂volume :=
      integral_nonneg hnonneg
    simpa [ENNReal.toReal_ofReal hint_nn] using congrArg ENNReal.toReal hof
  exact ⟨hwd, hlint, hreal⟩

/-- Counterexample to the unsquared mean-difference term in the literal Gaussian `W₂²` display: on
`EuclideanSpace ℝ (Fin 2)` for `N(0, 1)` and `N(2 • e₀, 1)`, `(W₂)^2 = 4`, whereas the literal
expression `‖m₀ - m₁‖ + Tr(S₀ + S₁ - 2 (S₀^{1/2} S₁ S₀^{1/2})^{1/2})` evaluates to `2 ≠ 4`. -/
theorem erratum_literal_gaussian_w2_sq_counterexample :
    let m₀ : EuclideanSpace ℝ (Fin 2) := 0
    let m₁ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    S.PosDef ∧
      (wassersteinEDist 2 (multivariateGaussian m₀ S)
        (multivariateGaussian m₁ S)).toReal ^ 2 = 4 ∧
      ‖m₀ - m₁‖ +
        Matrix.trace (S + S - (2 : ℝ) • CFC.sqrt (CFC.sqrt S * S * CFC.sqrt S)) = 2 ∧
      (wassersteinEDist 2 (multivariateGaussian m₀ S)
        (multivariateGaussian m₁ S)).toReal ^ 2 ≠
        ‖m₀ - m₁‖ +
          Matrix.trace (S + S - (2 : ℝ) • CFC.sqrt (CFC.sqrt S * S * CFC.sqrt S)) := by
  intro m₀ m₁ S
  have hS : S.PosDef := Matrix.PosDef.one
  have hnorm : ‖m₀ - m₁‖ = 2 := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_ofNat,
      show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one]
  have htr : Matrix.trace (S + S - (2 : ℝ) • CFC.sqrt (CFC.sqrt S * S * CFC.sqrt S)) = 0 := by
    simp [S, CFC.sqrt_one, two_smul]
  have hw2 : (wassersteinEDist 2 (multivariateGaussian m₀ S)
      (multivariateGaussian m₁ S)).toReal ^ 2 = 4 := by
    rw [wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS.posSemidef
      hS.posSemidef, gaussianWassersteinSq_eq_trace_sub, hnorm, htr]
    norm_num
  refine ⟨hS, hw2, by linarith, ?_⟩
  rw [hw2, hnorm, htr]
  norm_num

end GaussianOT

end WassersteinAndGaussian

/-! ### 5. Multi-Source Domain Adaptation Empirical Risk and Concrete Witnesses -/

section DomainAdaptation

/-- Multi-source empirical risk functional
`R(f) = (∑ k, n k)⁻¹ * ∑ k, ∑ i, loss (f x_{k,i}) y_{k,i}`. -/
def empiricalRisk {K d L : ℕ} {n : Fin K → ℕ}
    (source : ∀ k : Fin K, Fin (n k) → (EuclideanSpace ℝ (Fin d) × (Fin L → ℝ)))
    (loss : (Fin L → ℝ) → (Fin L → ℝ) → ℝ) (f : EuclideanSpace ℝ (Fin d) → Fin L → ℝ) : ℝ :=
  (∑ k, ∑ i, loss (f (source k i).1) (source k i).2) / ∑ k, (n k : ℝ)

theorem empiricalRisk_def {K d L : ℕ} {n : Fin K → ℕ}
    (source : ∀ k : Fin K, Fin (n k) → (EuclideanSpace ℝ (Fin d) × (Fin L → ℝ)))
    (loss : (Fin L → ℝ) → (Fin L → ℝ) → ℝ) :
    empiricalRisk source loss = fun f ↦
      (∑ k, ∑ i, loss (f (source k i).1) (source k i).2) / ∑ k, (n k : ℝ) := by
  rfl

@[simp, grind =]
theorem empiricalRisk_apply {K d L : ℕ} {n : Fin K → ℕ}
    (source : ∀ k : Fin K, Fin (n k) → (EuclideanSpace ℝ (Fin d) × (Fin L → ℝ)))
    (loss : (Fin L → ℝ) → (Fin L → ℝ) → ℝ) (f : EuclideanSpace ℝ (Fin d) → Fin L → ℝ) :
    empiricalRisk source loss f =
      (∑ k, ∑ i, loss (f (source k i).1) (source k i).2) / ∑ k, (n k : ℝ) := by
  rfl

/-- Nonnegativity of `empiricalRisk` for pointwise nonnegative losses. -/
theorem empiricalRisk_nonneg {K d L : ℕ} {n : Fin K → ℕ}
    (source : ∀ k : Fin K, Fin (n k) → (EuclideanSpace ℝ (Fin d) × (Fin L → ℝ)))
    {loss : (Fin L → ℝ) → (Fin L → ℝ) → ℝ} {f : EuclideanSpace ℝ (Fin d) → Fin L → ℝ}
    (hloss : ∀ k i, 0 ≤ loss (f (source k i).1) (source k i).2) :
    0 ≤ empiricalRisk source loss f :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ hloss k i)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Pointwise loss upper bound transfers to `empiricalRisk` when the total sample size is
positive. -/
theorem empiricalRisk_le {K d L : ℕ} {n : Fin K → ℕ}
    (source : ∀ k : Fin K, Fin (n k) → (EuclideanSpace ℝ (Fin d) × (Fin L → ℝ)))
    {loss : (Fin L → ℝ) → (Fin L → ℝ) → ℝ} {f : EuclideanSpace ℝ (Fin d) → Fin L → ℝ} {M : ℝ}
    (hpos : 0 < ∑ k, n k) (hloss : ∀ k i, loss (f (source k i).1) (source k i).2 ≤ M) :
    empiricalRisk source loss f ≤ M := by
  rw [empiricalRisk_apply, div_le_iff₀ (by exact_mod_cast hpos)]
  calc ∑ k, ∑ i : Fin (n k), loss (f (source k i).1) (source k i).2
      ≤ ∑ k, ∑ _i : Fin (n k), M :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hloss k i
    _ = M * ∑ k, (n k : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_comm]

/-- Multi-source empirical risk decomposes as a sample-size-weighted convex combination of
per-source empirical risks. -/
theorem empiricalRisk_eq_convexComb {K d L : ℕ} {n : Fin K → ℕ}
    (source : ∀ k : Fin K, Fin (n k) → (EuclideanSpace ℝ (Fin d) × (Fin L → ℝ)))
    (loss : (Fin L → ℝ) → (Fin L → ℝ) → ℝ) (f : EuclideanSpace ℝ (Fin d) → Fin L → ℝ)
    (hpos : 0 < ∑ k, n k) :
    let N : ℝ := ∑ k, (n k : ℝ)
    let w : Fin K → ℝ := fun k ↦ (n k : ℝ) / N
    IsWeightVec w ∧ empiricalRisk source loss f =
      ∑ k, w k * ((∑ i, loss (f (source k i).1) (source k i).2) / (n k : ℝ)) := by
  intro N w
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hpos
  refine ⟨⟨fun k ↦ by positivity, by simp [w, ← Finset.sum_div, div_self hN.ne', N]⟩, ?_⟩
  rw [empiricalRisk_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : n k = 0
  · simp [w, hk]
  · have hnk : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    dsimp only [w, N]
    field_simp [hnk]

end DomainAdaptation

section Witnesses

private lemma isProb_half_dirac {Ω : Type*} [MeasurableSpace Ω] (a b : Ω) :
    IsProbabilityMeasure
      (((1 / 2 : ℝ≥0∞) • Measure.dirac a) + ((1 / 2 : ℝ≥0∞) • Measure.dirac b)) := ⟨by
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1⟩

private lemma lintegral_edist_pi_half_dirac {Ω : Type*} [PseudoEMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] (a b : Ω) :
    let μ₀ := (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b
    ∫⁻ z, edist (z 0) (z 1) ∂Measure.pi (fun _ : Fin 2 ↦ μ₀) = (1 / 2 : ℝ≥0∞) * edist a b := by
  intro μ₀
  have : ∀ k : Fin 2, IsProbabilityMeasure μ₀ := fun _ ↦ isProb_half_dirac a b
  have hmp := (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ₀)).symm
  have hpair (p : Ω × Ω) : edist (((MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ Ω).symm p) 0)
      (((MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ Ω).symm p) 1) = edist p.1 p.2 := by
    cases p
    rfl
  rw [← hmp.map_eq, lintegral_map (by fun_prop) hmp.measurable]
  simp_rw [hpair]
  rw [lintegral_prod _ (by fun_prop)]
  have hm (x : Ω) : Measurable (edist x) :=
    (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable
  simp_rw [show ∀ x : Ω, ∫⁻ y, edist x y ∂μ₀ = (1 / 2 : ℝ≥0∞) * edist x a +
    (1 / 2 : ℝ≥0∞) * edist x b from fun x ↦ by
      simp only [μ₀, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ (hm x),
        smul_eq_mul]]
  simp only [μ₀, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ (by fun_prop :
    Measurable fun x : Ω ↦ (1 / 2 : ℝ≥0∞) * edist x a + (1 / 2 : ℝ≥0∞) * edist x b),
    smul_eq_mul, edist_self, edist_comm b a, mul_zero, add_zero, zero_add]
  rw [← mul_add, ← two_mul, ← mul_assoc, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private lemma diag_isMultiCoupling {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω) :
    TauCeti.Measure.IsMultiCoupling (μ₀.map fun x (_ : Fin 2) ↦ x) (fun _ ↦ μ₀) := ⟨fun k ↦ by
  rw [Measure.map_map (measurable_pi_apply k) (by fun_prop)]
  exact Measure.map_id⟩

/-- Concrete non-vacuity witness on `Fin 2 → EuclideanSpace ℝ (Fin 2)` for constrained optimal
multi-coupling existence with signed cost `edist(z₀, z₁)² - ‖z₀‖²`. -/
theorem exists_isMultiCoupling_mem_isMinOn_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac ((3 : ℝ) • e₀)
    let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ μ₀
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦ if k = 0 then -‖x‖ ^ 2 else 0
    let c : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EReal :=
      fun z ↦ ((edist (z 0) (z 1) ^ 2 : ℝ≥0∞) : EReal) + ((-‖z 0‖ ^ 2 : ℝ) : EReal)
    let J : Set (ProbabilityMeasure (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
      {π | TauCeti.Measure.IsMultiCoupling π.toMeasure μ ∧
        ∫⁻ z, edist (z 0) (z 1) ∂π.toMeasure ≤ 1}
    ProbabilityMeasure.pi (fun k ↦ ⟨μ k, ⟨by
        simp only [μ, μ₀, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact ENNReal.add_halves 1⟩⟩) ∉ J ∧
      ∃ γ ∈ J, IsMinOn (fun π : ProbabilityMeasure (Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦
        splitPlanCost c (fun x ↦ ((∑ k, u k (x k) : ℝ) : EReal)) π.toMeasure) J γ := by
  intro e₀ μ₀ μ u c J
  have : IsProbabilityMeasure (μ 0) := isProb_half_dirac 0 _
  have : IsProbabilityMeasure (μ 1) := isProb_half_dirac 0 _
  have h3e₀ : edist (0 : EuclideanSpace ℝ (Fin 2)) ((3 : ℝ) • e₀) = 3 := by
    rw [edist_dist, dist_zero_left, norm_smul, Real.norm_ofNat, show ‖e₀‖ = 1 by simp [e₀],
      mul_one]
    norm_num
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let μp : ∀ k : Fin 2, ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ ⟨μ k, isProb_half_dirac 0 _⟩
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have hle := hmem.2
    change ∫⁻ z, edist (z 0) (z 1) ∂(ProbabilityMeasure.pi μp).toMeasure ≤ 1 at hle
    rw [ProbabilityMeasure.toMeasure_pi] at hle
    change ∫⁻ z, edist (z 0) (z 1) ∂Measure.pi (fun _ : Fin 2 ↦ μ₀) ≤ 1 at hle
    rw [lintegral_edist_pi_half_dirac 0 ((3 : ℝ) • e₀), h3e₀, one_div,
      ← ENNReal.div_eq_inv_mul] at hle
    exact hle.not_gt ((ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)).2 (by norm_num))
  · have hed : Continuous (fun z : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ edist (z 0) (z 1)) :=
      (continuous_apply 0).edist (continuous_apply 1)
    have hed2 : Continuous (fun z : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
        edist (z 0) (z 1) ^ (2 : ℕ)) := by
      convert (ENNReal.continuous_rpow_const (y := 2)).comp hed using 1
      funext z
      exact (ENNReal.rpow_two _).symm
    have hu_int (k : Fin 2) : Integrable (u k) (μ k) := by
      have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ -‖x‖ ^ 2) μ₀ :=
        ((integrable_dirac (a := (0 : EuclideanSpace ℝ (Fin 2))) eNorm_lt_top).smul_measure
          (by simp)).add_measure ((integrable_dirac (a := (3 : ℝ) • e₀)
            eNorm_lt_top).smul_measure (by simp))
      fin_cases k <;> simp [u, μ, h0]
    have hc_lsc : LowerSemicontinuous c := by
      have hsub : Continuous fun z : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
          ((-‖z 0‖ ^ 2 : ℝ) : EReal) :=
        continuous_coe_real_ereal.comp (((continuous_norm.comp (continuous_apply 0)).pow 2).neg)
      exact (continuous_iff_continuousAt.2 fun z ↦ (EReal.continuousAt_add
        (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp
        ((continuous_coe_ennreal_ereal.comp hed2).continuousAt.prodMk
          hsub.continuousAt)).lowerSemicontinuous
    let : PseudoMetricSpace (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Fin 2 → EuclideanSpace ℝ (Fin 2))
    let diag : ProbabilityMeasure (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      ⟨μ₀.map (fun x _ ↦ x), ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩⟩
    have hdiagJ : diag ∈ J := ⟨diag_isMultiCoupling μ₀, by
      rw [ProbabilityMeasure.coe_mk, lintegral_map (by fun_prop) (by fun_prop)]; simp⟩
    have hdiag_cost :
        splitPlanCost c (fun x ↦ ((∑ k, u k (x k) : ℝ) : EReal)) diag.toMeasure < ⊤ := by
      rw [splitPlanCost_def]
      refine EReal.add_lt_top (ne_of_lt ?_) (EReal.coe_ne_top _)
      have hres (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
          (c x - ((∑ k, u k (x k) : ℝ) : EReal)).toENNReal = edist (x 0) (x 1) ^ 2 := by
        rw [Fin.sum_univ_two,
          show u 0 (x 0) = -‖x 0‖ ^ 2 from ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
          show u 1 (x 1) = 0 from ite_eq_right_iff.2 (fun h ↦ absurd h h10), add_zero]
        dsimp only [c]
        rw [EReal.add_sub_cancel_right, EReal.toENNReal_coe]
      simp_rw [hres]
      rw [ProbabilityMeasure.coe_mk, lintegral_map (by fun_prop) (by fun_prop)]
      simp
    exact exists_isMultiCoupling_mem_isMinOn_of_isClosed
      (fun k ↦ Continuous.upperSemicontinuous (by dsimp [u]; split_ifs <;> fun_prop))
      hu_int hc_lsc (fun x ↦ by
        simp only [Fin.sum_univ_two, u, ↓reduceIte, h10, add_zero, c]
        exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _))
      ((isClosed_setOfPred_isMultiCoupling μp).inter
        (isClosed_setOfPred_lintegral_le_probabilityMeasure hed.lowerSemicontinuous 1))
      (fun _ hπ ↦ hπ.1) ((iInf₂_le diag hdiagJ).trans_lt hdiag_cost)

/-- Sharpness witness for `IsClosed J`: dropping closedness makes the infimal transport cost
unattained on `Fin 2 → EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isMinOn_of_not_isClosed_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀
    let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ μ₀
    let c : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EReal := fun z ↦ (edist (z 0) (z 1) : EReal)
    let J : Set (ProbabilityMeasure (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
      {π | TauCeti.Measure.IsMultiCoupling π.toMeasure μ ∧
        0 < ∫⁻ z, edist (z 0) (z 1) ∂π.toMeasure}
    (⨅ π ∈ J, splitPlanCost c 0 π.toMeasure) < ⊤ ∧
      ¬ ∃ γ ∈ J, IsMinOn (fun π : ProbabilityMeasure (Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦
        splitPlanCost c 0 π.toMeasure) J γ := by
  intro e₀ μ₀ μ c J
  have : IsProbabilityMeasure (μ 0) := isProb_half_dirac 0 e₀
  have : IsProbabilityMeasure (μ 1) := isProb_half_dirac 0 e₀
  have he₀ : edist (0 : EuclideanSpace ℝ (Fin 2)) e₀ = 1 := by
    rw [edist_dist, dist_zero_left]
    simp [e₀]
  let diag : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) := μ₀.map (fun x _ ↦ x)
  have hdiag_mc := diag_isMultiCoupling μ₀
  have hprod_mc := TauCeti.Measure.isMultiCoupling_pi μ
  have hdiag_cost : ∫⁻ z, edist (z 0) (z 1) ∂diag = 0 := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    simp
  have hprod_cost : ∫⁻ z, edist (z 0) (z 1) ∂Measure.pi μ = (1 / 2 : ℝ≥0∞) := by
    rw [lintegral_edist_pi_half_dirac 0 e₀, he₀, mul_one]
  let prodProb : ProbabilityMeasure (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    ⟨Measure.pi μ, hprod_mc.isProbabilityMeasure 0⟩
  have hprodJ : prodProb ∈ J := ⟨hprod_mc, by
    change 0 < ∫⁻ z, edist (z 0) (z 1) ∂Measure.pi μ
    rw [hprod_cost]
    norm_num⟩
  have hprod_lt : splitPlanCost c 0 prodProb.toMeasure < ⊤ := by
    rw [splitPlanCost_zero]
    simp only [c, EReal.toENNReal_coe]
    change (∫⁻ z, edist (z 0) (z 1) ∂Measure.pi μ : EReal) < ⊤
    rw [hprod_cost, ← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff]
    exact ENNReal.div_lt_top (by norm_num) (by norm_num)
  refine ⟨(iInf₂_le prodProb hprodJ).trans_lt hprod_lt, fun ⟨γ, hγJ, hγmin⟩ ↦ ?_⟩
  let γ' : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • diag + (1 / 2 : ℝ≥0∞) • γ.toMeasure
  have hγ'_prob : IsProbabilityMeasure γ' := ⟨by
    have := hdiag_mc.isProbabilityMeasure 0
    simp only [γ', add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hγ'J : (⟨γ', hγ'_prob⟩ : ProbabilityMeasure _) ∈ J := by
    refine ⟨⟨fun k ↦ ?_⟩, ?_⟩
    · change Measure.map (Function.eval k) γ' = μ k
      have hm : Measurable (Function.eval k : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → _) :=
        measurable_pi_apply k
      rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul, hdiag_mc.marginal_eq k,
        hγJ.1.marginal_eq k, ← add_smul, ENNReal.add_halves 1, one_smul] <;> exact hm.aemeasurable
    · change 0 < ∫⁻ z, edist (z 0) (z 1) ∂γ'
      simp only [γ', lintegral_add_measure, lintegral_smul_measure, hdiag_cost, smul_eq_mul,
        mul_zero, zero_add]
      exact ENNReal.mul_pos (by norm_num) hγJ.2.ne'
  have hγ_lt : ∫⁻ z, edist (z 0) (z 1) ∂γ.toMeasure < ⊤ := by
    have hle := (hγmin hprodJ).trans_lt hprod_lt
    simp only [splitPlanCost_zero, c, EReal.toENNReal_coe] at hle
    rwa [← EReal.coe_ennreal_top, EReal.coe_ennreal_lt_coe_ennreal_iff] at hle
  have hlt : splitPlanCost c 0 γ' < splitPlanCost c 0 γ.toMeasure := by
    rw [splitPlanCost_zero, splitPlanCost_zero]
    simp only [c, EReal.toENNReal_coe, EReal.coe_ennreal_lt_coe_ennreal_iff, γ',
      lintegral_add_measure, lintegral_smul_measure, hdiag_cost, smul_eq_mul, mul_zero, zero_add]
    calc (1 / 2 : ℝ≥0∞) * ∫⁻ z, edist (z 0) (z 1) ∂γ.toMeasure
        = (∫⁻ z, edist (z 0) (z 1) ∂γ.toMeasure) * (1 / 2) := mul_comm _ _
      _ < (∫⁻ z, edist (z 0) (z 1) ∂γ.toMeasure) * 1 :=
          ENNReal.mul_lt_mul_right hγJ.2.ne' hγ_lt.ne (by norm_num)
      _ = ∫⁻ z, edist (z 0) (z 1) ∂γ.toMeasure := mul_one _
  exact hlt.not_ge (hγmin hγ'J)

/-- Concrete Gaussian `W₂` and affine map witness on `EuclideanSpace ℝ (Fin 2)` with degenerate
target covariance `S₁ = diagonal ![4, 0]`. -/
theorem wasserstein_gaussian_affine_fin_two :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![4, 0] : Fin 2 → ℝ)
    let m₀ : EuclideanSpace ℝ (Fin 2) := 0
    let m₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 : ℝ)
    S₀.PosDef ∧ S₁.PosSemidef ∧ ¬ S₁.PosDef ∧
      wassersteinEDist 2 (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁) ^ (2 : ℝ) =
        ENNReal.ofReal 11 ∧
      (∀ x, TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁ x =
        (Matrix.diagonal (![2, 0] : Fin 2 → ℝ)).toEuclideanLin x + m₁) ∧
      IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (multivariateGaussian m₀ S₀) (multivariateGaussian m₁ S₁)
        (TauCeti.Probability.affineGeometricMean S₀ S₁ m₀ m₁) := by
  intro S₀ S₁ m₀ m₁
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  have hS₁ : S₁.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![2, 0] : Fin 2 → ℝ)
  have hM : M.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hMsq : M ^ 2 = S₁ := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, S₁, Matrix.mul_apply]
    norm_num
  have hsqrt : CFC.sqrt S₁ = M := by
    rw [← hMsq]
    exact CFC.sqrt_sq M (Matrix.nonneg_iff_posSemidef.2 hM)
  have hgm : geometricMean S₀⁻¹ʳ S₁ = M := by
    rw [hS₀.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt]
    simp [S₀, CFC.sqrt_one, hsqrt]
  refine ⟨hS₀, hS₁, fun h ↦ by
    have := h.det_pos
    simp [S₁, Matrix.det_diagonal, Fin.prod_univ_two] at this, ?_,
    fun x ↦ by simp [TauCeti.Probability.affineGeometricMean_sub, hgm, m₀, M],
    (isOptimalCoupling_graphPlan_affineGeometricMean hS₀ hS₁ m₀ m₁).1⟩
  rw [wassersteinEDist_two_multivariateGaussian_rpow_two_eq hS₀.posSemidef hS₁,
    show ‖m₀ - m₁‖ ^ 2 = 9 by
      rw [zero_sub, norm_neg, PiLp.norm_eq_of_L2]
      simp [m₁, EuclideanSpace.single]
      norm_num]
  simp only [S₀, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, hsqrt, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul, S₁, M,
    Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Multi-source domain adaptation and simplex witness (`K = 2`, `L = 2`, `d = 2`). -/
theorem domainAdaptation_fin_two_witness :
    let n : Fin 2 → ℕ := ![1, 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y₀ : Fin 2 → ℝ := Pi.single 0 1
    let y₁ : Fin 2 → ℝ := Pi.single 1 1
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let source : ∀ k : Fin 2, Fin (n k) → EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) :=
      fun k _ ↦ if k = 0 then (x₀, y₀) else (-x₀, y₁)
    let loss : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun a b ↦ ∑ j, (a j - b j) ^ 2
    IsOneHotSimplex y₀ ∧ IsOneHotSimplex y₁ ∧ IsWeightVec y₀ ∧
      empiricalRisk source loss (fun _ ↦ y₀) = 4 / 3 ∧
      IsPosWeightVec w ∧ ¬ IsOneHotSimplex w := by
  intro n x₀ y₀ y₁ w source loss
  have hw : IsPosWeightVec w :=
    isPosWeightVec_iff w |>.2 ⟨fun i ↦ by fin_cases i <;> norm_num [w], by norm_num [w]⟩
  refine ⟨isOneHotSimplex_single 0, isOneHotSimplex_single 1,
    (isOneHotSimplex_single 0).isWeightVec, ?_, hw, fun h ↦ ?_⟩
  · simp only [empiricalRisk_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      source, loss, y₀, y₁, sub_self, Pi.single_eq_same]
    norm_num [n]
  · rcases ((isOneHotSimplex_iff_isWeightVec w).1 h).2 0 with h0 | h0 <;> norm_num [w] at h0

end Witnesses

end Papers.arxiv_2606_26482

end
