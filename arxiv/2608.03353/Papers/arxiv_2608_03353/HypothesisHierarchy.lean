module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.MarkovChain.Period
public import Papers.arxiv_2608_03353.GibbsRandomScan
public import Papers.arxiv_2608_03353.MetropolisHastings
public import Papers.arxiv_2608_03353.ParallelTempering

/-!
# Logical Hierarchy of Convergence Hypotheses, Target Domination, and Strict Separations

This module formalizes joint measurability of one-step transition densities under `∀ x, T x ≪ π`
on countably generated measurable spaces, the finite-state-space equivalence between `(E)` and
irreducibility plus aperiodicity, the singular-iterate boundary regime where dominated initial laws
converge under `(U)` while `(S)`, `(R)`, `(L)`, `(P)`, and pointwise convergence all fail, the
finite-time target domination `π ≪ (T ^ n) x` and `(L)` verifications across all five settings, and
the complete logical hierarchy with strict separations `(M) ⇏ (E)` and `(E) ⇏ (M)`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03353.exists_jointDensity_of_forall_ac_countablyGenerated`: jointly
  measurable transition density from `∀ x, T x ≪ π` under countable generation.
* `Papers.arxiv_2608_03353.invariant_singleton_ne_zero_of_isIrreducible_finite`,
  `hasEventualPositiveDensity_iff_forall_exists_forall_pos_of_finite`,
  `hasEventualPositiveDensity_iff_isIrreducible_and_isAperiodic_of_finite`, and
  `tendsto_supTVDist_and_unique_of_isIrreducible_and_isAperiodic_finite`: finite-state equivalence.
* `Papers.arxiv_2608_03353.singularMass_and_supTVDist_eq_one_of_mutuallySingular`,
  `Papers.arxiv_2608_03353.not_criteria_of_forall_pow_mutuallySingular`, and
  `Papers.arxiv_2608_03353.tendsto_supTVDist_dominated_of_forall_pow_mutuallySingular`:
  singular-iterate boundary regime.
* `Papers.arxiv_2608_03353.HasPositiveDensity.forall_target_ac`,
  `Papers.arxiv_2608_03353.HasAEPositiveDensity.ae_target_ac`,
  `Papers.arxiv_2608_03353.HasAtomPlusDensity.ae_target_ac`,
  `Papers.arxiv_2608_03353.HasEventualPositiveDensity.forall_exists_target_ac`,
  `Papers.arxiv_2608_03353.gibbsTarget_ac_gibbsRandScanKernel_pow`, and
  `Papers.arxiv_2608_03353.ae_temperingTarget_ac_parallelTemperingKernel`: finite-time target
  domination and `(L)` across all five settings.
* `Papers.arxiv_2608_03353.HasPositiveDensity.hasAtomPlusDensity`,
  `not_hasEventualPositiveDensity_of_hasAtomPlusDensityWith_pos_holdingProb`,
  `Papers.arxiv_2608_03353.gaussRWMHKernel_separation`,
  `Papers.arxiv_2608_03353.derangementFin3Kernel_separation`, and
  `Papers.arxiv_2608_03353.hypothesis_hierarchy_summary`: full implication hierarchy and concrete
  strict separations between `(M)` and `(E)`.

## Source correspondence

* `\label{rem:jointmeasurability}` — `acPart_eq_self_of_absolutelyContinuous` and
  `exists_jointDensity_of_forall_ac_countablyGenerated`.
* `\label{rem:finite}` — `invariant_singleton_ne_zero_of_isIrreducible_finite`,
  `hasEventualPositiveDensity_iff_forall_exists_forall_pos_of_finite`,
  `hasEventualPositiveDensity_iff_isIrreducible_and_isAperiodic_of_finite`, and
  `tendsto_supTVDist_and_unique_of_isIrreducible_and_isAperiodic_finite`.
* `\label{rem:pcn}` — `singularMass_and_supTVDist_eq_one_of_mutuallySingular`,
  `not_criteria_of_forall_pow_mutuallySingular`, and
  `tendsto_supTVDist_dominated_of_forall_pow_mutuallySingular`.
* `\label{rem:roadmap}` and `\label{rem:Lverification}` —
  `absolutelyContinuous_and_singularMass_eq_zero_of_le`,
  `absolutelyContinuous_withDensity_of_ae_pos`, `HasPositiveDensity.forall_target_ac`,
  `HasPositiveDensity.hasAsymptoticDomination`, `HasAEPositiveDensity.ae_target_ac`,
  `HasAEPositiveDensity.hasAsymptoticDomination`, `HasAtomPlusDensity.ae_target_ac`,
  `HasAtomPlusDensity.hasAsymptoticDomination`,
  `HasEventualPositiveDensity.forall_exists_target_ac`,
  `gibbsTarget_ac_gibbsRandScanKernel_pow`, `hasAsymptoticDomination_gibbsRandScanKernel`,
  `ae_temperingTarget_ac_parallelTemperingKernel`,
  `hasAsymptoticDomination_parallelTemperingKernel`, and
  `ae_temperingTarget_ac_and_domination_parallelTempering_of_atomPlusDensity`.
* `\label{rem:comparison}` — `HasAEPositiveDensity.hasAtomPlusDensity`,
  `HasPositiveDensity.hasAtomPlusDensity`, `holdingProb_pow_le_pow_apply_singleton`,
  `not_hasEventualPositiveDensity_of_hasAtomPlusDensityWith_pos_holdingProb`, `gaussRWProposal`,
  `stdNormalMeasure`, `gaussRWMHDensity`, `gaussRWMHKernel`, `gaussRWMHKernel_invariant`,
  `hasAtomPlusDensityWith_gaussRWMHKernel`, `hasAtomPlusDensity_gaussRWMHKernel`,
  `gaussRWMHKernel_mhRejectProb_pos`, `not_hasEventualPositiveDensity_gaussRWMHKernel`,
  `not_hasPositiveDensity_gaussRWMHKernel`, `gaussRWMHKernel_separation`, `uniformFin3`,
  `derangementFin3Kernel`, `derangementFin3Kernel_invariant`,
  `derangementFin3Kernel_sq_singleton_pos`, `hasEventualPositiveDensity_derangementFin3Kernel`,
  `not_hasPositiveDensity_derangementFin3Kernel`, `not_hasAtomPlusDensity_derangementFin3Kernel`,
  `derangementFin3Kernel_separation`, and `hypothesis_hierarchy_summary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03353

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

private theorem setLIntegral_singleton_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) {y : α} (hy : MeasurableSet ({y} : Set α)) :
    ∫⁻ z in {y}, f z ∂μ = f y * μ {y} := by
  rw [← lintegral_indicator hy]
  have hind : Set.indicator ({y} : Set α) f = Set.indicator ({y} : Set α) (fun _ ↦ f y) := by
    ext z; by_cases hz : z = y <;> simp [hz]
  rw [hind, lintegral_indicator hy, setLIntegral_const]

/-! ### Joint Measurability under Pointwise Absolute Continuity -/

section JointMeasurability

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- When `ν ≪ μ` for `σ`-finite measures `μ` and `ν`, `acPart ν μ` coincides with `ν`. -/
theorem acPart_eq_self_of_absolutelyContinuous {μ ν : Measure 𝓧} [SigmaFinite μ] [SigmaFinite ν]
    (hac : ν ≪ μ) : acPart ν μ = ν :=
  (eq_acPart_and_singPart_of_add_of_mutuallySingular (add_zero ν).symm hac
    Measure.MutuallySingular.zero_left).1.symm

/-- On a countably generated measurable space `𝓧`, if `T x ≪ π` for every `x : 𝓧`, then `T` admits
a jointly measurable nonnegative transition density `t : 𝓧 → 𝓧 → ℝ≥0` with respect to `π`. -/
theorem exists_jointDensity_of_forall_ac_countablyGenerated [MeasurableSpace.CountablyGenerated 𝓧]
    (T : Kernel 𝓧 𝓧) [IsMarkovKernel T] (π : Measure 𝓧) [IsProbabilityMeasure π]
    (hac : ∀ x : 𝓧, T x ≪ π) :
    ∃ t : 𝓧 → 𝓧 → ℝ≥0, Measurable (Function.uncurry t) ∧
      ∀ x : 𝓧, ∀ A : Set 𝓧, MeasurableSet A → T x A = ∫⁻ y in A, (t x y : ℝ≥0∞) ∂π := by
  obtain ⟨t, ht, hden, -, -⟩ := exists_jointLebesgueDensity_of_countablyGenerated T π 1
  exact ⟨t, ht, fun x A hA ↦ by
    simpa only [pow_one, acPart_eq_self_of_absolutelyContinuous (hac x)] using hden x A hA⟩

end JointMeasurability

/-! ### Finite-State-Space Characterization via Irreducibility and Aperiodicity -/

section FiniteStateSpace

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

private theorem measurableSet_of_eq_top (hm : ‹MeasurableSpace 𝓧› = ⊤) (A : Set 𝓧) :
    MeasurableSet A := hm ▸ trivial

private theorem mutualAbsCont_iff_forall_singleton_pos_of_full_support {ν π : Measure 𝓧}
    (hsupp : ∀ x : 𝓧, π {x} ≠ 0) :
    MutuallyAbsolutelyContinuous ν π ↔ ∀ y : 𝓧, 0 < ν {y} := by
  rw [mutuallyAbsolutelyContinuous_iff]
  refine ⟨fun ⟨_, hπν⟩ y ↦ pos_iff_ne_zero.mpr fun hy0 ↦ hsupp y (hπν hy0), fun hpos ↦ ⟨?_, ?_⟩⟩
  · refine Measure.AbsolutelyContinuous.mk fun A _ hπA ↦ ?_
    simp [Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      hsupp y (measure_mono_null (Set.singleton_subset_iff.mpr hy) hπA)]
  · refine Measure.AbsolutelyContinuous.mk fun A _ hνA ↦ ?_
    simp [Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      (hpos y).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hy) hνA)]

variable [Finite 𝓧]

/-- On a finite discrete measurable space, every invariant probability measure `π` of a
`Measure.count`-irreducible kernel `T` assigns strictly positive mass to every singleton. -/
theorem invariant_singleton_ne_zero_of_isIrreducible_finite (hm : ‹MeasurableSpace 𝓧› = ⊤)
    {T : Kernel 𝓧 𝓧} [T.IsIrreducible Measure.count]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) : ∀ x : 𝓧, π {x} ≠ 0 := by
  have : MeasurableSingletonClass 𝓧 := ⟨fun x ↦ measurableSet_of_eq_top hm {x}⟩
  have ⟨y₀, hy₀⟩ : ∃ y₀ : 𝓧, π {y₀} ≠ 0 := by
    by_contra! hall
    exact one_ne_zero (measure_univ (μ := π) ▸
      ((show (Set.univ : Set 𝓧) = ⋃ y : 𝓧, {y} by ext y; simp) ▸ measure_iUnion_null hall))
  intro x
  have hcount : Measure.count ({x} : Set 𝓧) > 0 := by
    rw [Measure.count_singleton]; exact zero_lt_one
  obtain ⟨n, hn_pos⟩ := Kernel.IsIrreducible.irreducible (κ := T) (measurableSet_of_eq_top hm {x})
    hcount y₀
  refine (lt_of_lt_of_le (ENNReal.mul_pos hn_pos.ne' hy₀) ?_).ne'
  calc
    (T ^ n : Kernel 𝓧 𝓧) y₀ {x} * π {y₀} = ∫⁻ z in {y₀}, (T ^ n : Kernel 𝓧 𝓧) z {x} ∂π :=
      (setLIntegral_singleton_eq π (fun z ↦ (T ^ n : Kernel 𝓧 𝓧) z {x})
        (measurableSet_of_eq_top hm {y₀})).symm
    _ ≤ ∫⁻ z, (T ^ n : Kernel 𝓧 𝓧) z {x} ∂π := setLIntegral_le_lintegral {y₀} _
    _ = π {x} := by
      rw [← Measure.bind_apply (measurableSet_of_eq_top hm {x}) (T ^ n : Kernel 𝓧 𝓧).aemeasurable,
        hπ.pow_comp n]

/-- On a finite discrete measurable space where `π` has full support, `(E)` holds if and only if
every state `x` admits `n ≥ 1` with `(T ^ n) x {y} > 0` for all `y`. -/
theorem hasEventualPositiveDensity_iff_forall_exists_forall_pos_of_finite
    (hm : ‹MeasurableSpace 𝓧› = ⊤) {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hsupp : ∀ x : 𝓧, π {x} ≠ 0) :
    HasEventualPositiveDensity T π ↔
      ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧ ∀ y : 𝓧, 0 < (T ^ n : Kernel 𝓧 𝓧) x {y} := by
  have : MeasurableSpace.CountablyGenerated 𝓧 := by
    refine ⟨⟨Set.range Set.singleton, Set.countable_range _, ?_⟩⟩
    rw [hm]
    refine le_antisymm (fun s _ ↦ ?_) le_top
    rw [show s = ⋃ x ∈ s, {x} by ext x; simp]
    exact MeasurableSet.biUnion (m := MeasurableSpace.generateFrom (Set.range Set.singleton))
      s.toFinite.countable fun x _ ↦ MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩
  rw [hasEventualPositiveDensity_iff_forall_exists_mutualAbsCont_of_countablyGenerated hπ]
  simp_rw [mutualAbsCont_iff_forall_singleton_pos_of_full_support hsupp]

/-- On a finite discrete measurable space where `π` has full support, `(E)` holds if and only if
`T` is `Measure.count`-irreducible and aperiodic. -/
theorem hasEventualPositiveDensity_iff_isIrreducible_and_isAperiodic_of_finite
    (hm : ‹MeasurableSpace 𝓧› = ⊤) {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hsupp : ∀ x : 𝓧, π {x} ≠ 0) :
    HasEventualPositiveDensity T π ↔ T.IsIrreducible Measure.count ∧ T.IsAperiodic := by
  refine ⟨fun hE ↦ ⟨?_, ?_⟩, fun ⟨hirr, haper⟩ ↦ ?_⟩
  · rw [Kernel.isIrreducible_iff]
    intro A _ hcount a
    obtain ⟨y, hyA⟩ : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hcount
    obtain ⟨n, _, hpos⟩ :=
      (hasEventualPositiveDensity_iff_forall_exists_forall_pos_of_finite hm hπ hsupp).mp hE a
    exact ⟨n, (hpos y).trans_le (measure_mono (Set.singleton_subset_iff.mpr hyA))⟩
  · rw [T.isAperiodic_iff]
    intro x
    obtain ⟨n₀, hn₀, hev⟩ := hE.forall_eventually_mutualAbsCont hπ x
    have hpos₀ : 0 < (T ^ n₀ : Kernel 𝓧 𝓧) x {x} :=
      (mutualAbsCont_iff_forall_singleton_pos_of_full_support hsupp).mp (hev n₀ le_rfl) x
    have hpos₁ : 0 < (T ^ (n₀ + 1) : Kernel 𝓧 𝓧) x {x} :=
      (mutualAbsCont_iff_forall_singleton_pos_of_full_support hsupp).mp
        (hev (n₀ + 1) (Nat.le_succ n₀)) x
    have hdvd₀ := T.period_dvd_of_mem_returnLengths (T.mem_returnLengths.mpr ⟨hn₀, hpos₀⟩)
    have hdvd₁ := T.period_dvd_of_mem_returnLengths
      (T.mem_returnLengths.mpr ⟨Nat.succ_pos n₀, hpos₁⟩)
    exact Nat.dvd_one.mp (by simpa using Nat.dvd_sub hdvd₁ hdvd₀)
  · rw [hasEventualPositiveDensity_iff_forall_exists_forall_pos_of_finite hm hπ hsupp]
    intro x
    have : T.IsIrreducible Measure.count := hirr
    exact ((eventually_ge_atTop 1).and
      (eventually_all.mpr fun y ↦ haper.eventually_pos_pow_apply_singleton x y)).exists

/-- **Classical finite-state convergence theorem via `(E)`**: on a finite discrete measurable space,
an irreducible aperiodic Markov kernel `T` with invariant probability measure `π` forces `π` to have
full support, satisfies `(E)`, converges in total variation from every initial probability measure,
and has unique invariant probability measure `π`. -/
theorem tendsto_supTVDist_and_unique_of_isIrreducible_and_isAperiodic_finite
    (hm : ‹MeasurableSpace 𝓧› = ⊤) {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    [T.IsIrreducible Measure.count] (haper : T.IsAperiodic)
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) :
    (∀ x : 𝓧, π {x} ≠ 0) ∧ HasEventualPositiveDensity T π ∧
      (∀ μ : Measure 𝓧, IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) ∧
      (∀ π' : Measure 𝓧, IsProbabilityMeasure π' → T.Invariant π' → π' = π) := by
  have hsupp := invariant_singleton_ne_zero_of_isIrreducible_finite hm hπ
  have hE := (hasEventualPositiveDensity_iff_isIrreducible_and_isAperiodic_of_finite hm hπ
    hsupp).mpr ⟨‹_›, haper⟩
  obtain ⟨hconv, huniq⟩ := tendsto_supTVDist_and_unique_of_hasEventualPositiveDensity hπ hE
  exact ⟨hsupp, hE, hconv, huniq⟩

end FiniteStateSpace

/-! ### Singular-Iterate Boundary Regime -/

section SingularIteratesBoundary

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Whenever `(T ^ n) x ⟂ₘ π`, both directional singular masses and `supTVDist ((T ^ n) x) π` equal
`1`. -/
theorem singularMass_and_supTVDist_eq_one_of_mutuallySingular {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] {n : ℕ} {x : 𝓧}
    (hsing : (T ^ n : Kernel 𝓧 𝓧) x ⟂ₘ π) :
    singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π = 1 ∧ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x) = 1 ∧
      supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π = 1 := by
  have h1 : singularMass ((T ^ n : Kernel 𝓧 𝓧) x) π = 1 := (singularMass_eq_one_iff _ _).mpr hsing
  exact ⟨h1, (singularMass_eq_one_iff _ _).mpr hsing.symm,
    le_antisymm (supTVDist_le_one _ _) (h1 ▸ singularMass_le_supTVDist_left _ _)⟩

/-- If every positive iterate `(T ^ n) x` (`n ≥ 1`) is mutually singular with respect to `π`, then
pointwise total-variation convergence fails everywhere and `(S)`, `(R)`, `(L)`, and `(P)` all fail.
-/
theorem not_criteria_of_forall_pow_mutuallySingular {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hsing : ∀ n : ℕ, 1 ≤ n → ∀ x : 𝓧, (T ^ n : Kernel 𝓧 𝓧) x ⟂ₘ π) :
    (∀ x : 𝓧, ¬ Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) ∧
      ¬ HasAsymptoticAbsCont T π ∧ ¬ HasRegularisation T π ∧
      ¬ HasAsymptoticDomination T π ∧ ¬ HasMinorantDensity T π := by
  have ⟨x₀⟩ : Nonempty 𝓧 := nonempty_of_isProbabilityMeasure π
  have hnot_tv : ∀ x : 𝓧,
      ¬ Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0) := fun x h0 ↦
    one_ne_zero (tendsto_nhds_unique (tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦
      (singularMass_and_supTVDist_eq_one_of_mutuallySingular (hsing n hn x)).2.2) h0)
  have hnot_S : ¬ HasAsymptoticAbsCont T π := fun hS ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ singularMass ((T ^ n : Kernel 𝓧 𝓧) x₀) π) atTop (𝓝 0) := by
      simpa only [hasAsymptoticAbsContAt_iff,
        Measure.dirac_bind (T ^ _ : Kernel 𝓧 𝓧).measurable x₀] using
        hasAsymptoticAbsCont_iff_forall_dirac.mp hS x₀
    exact one_ne_zero (tendsto_nhds_unique (tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦
      (singularMass_and_supTVDist_eq_one_of_mutuallySingular (hsing n hn x₀)).1) h0)
  have hnot_L : ¬ HasAsymptoticDomination T π := fun hL ↦ by
    have : (ae π).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero π)
    obtain ⟨x, hx⟩ := hL.exists
    exact one_ne_zero (tendsto_nhds_unique (tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦
      (singularMass_and_supTVDist_eq_one_of_mutuallySingular (hsing n hn x)).2.1) hx)
  exact ⟨hnot_tv, hnot_S, fun hR ↦ hnot_S ((hasAsymptoticAbsCont_iff_hasRegularisation hπ).mpr hR),
    hnot_L, fun hP ↦ hnot_L (hP.hasAsymptoticDomination hπ)⟩

/-- When all positive iterates `(T ^ n) x` are mutually singular with respect to `π` and `(U)`
holds, `(J)` holds, pointwise convergence from `x` fails everywhere, and every `M • π`-dominated
initial probability measure `μ` still satisfies `supTVDist ((T ^ n) ∘ₘ μ) π → 0`. -/
theorem tendsto_supTVDist_dominated_of_forall_pow_mutuallySingular {T : Kernel 𝓧 𝓧}
    [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hsing : ∀ n : ℕ, 1 ≤ n → ∀ x : 𝓧, (T ^ n : Kernel 𝓧 𝓧) x ⟂ₘ π)
    (hU : HasUniformOverlap T π) :
    HasJointLebesgueDensity T π ∧
      (∀ x : 𝓧, ¬ Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) x) π) atTop (𝓝 0)) ∧
      (∀ M : ℝ, 1 ≤ M → ∀ μ : Measure 𝓧, IsProbabilityMeasure μ → μ ≤ ENNReal.ofReal M • π →
        Tendsto (fun n : ℕ ↦ supTVDist ((T ^ n : Kernel 𝓧 𝓧) ∘ₘ μ) π) atTop (𝓝 0)) :=
  ⟨hasJointLebesgueDensity_of_forall_mutuallySingular hsing,
    (not_criteria_of_forall_pow_mutuallySingular hπ hsing).1,
    fun _ hM μ hμ_prob hμ_le ↦
      @tendsto_supTVDist_target_of_dominated _ _ T _ π _ hπ hU _ hM μ hμ_prob hμ_le⟩

end SingularIteratesBoundary

/-! ### Finite-Time Target Domination and `(L)` Verifications Across All Five Settings -/

section AbstractSettingsDME

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- If `π ≪ σ` and `σ ≤ α` for finite measures `π` and `α`, then `π ≪ α` and
`singularMass π α = 0`. -/
theorem absolutelyContinuous_and_singularMass_eq_zero_of_le {π σ α : Measure 𝓧}
    [IsFiniteMeasure π] [IsFiniteMeasure α] (hac : π ≪ σ) (hle : σ ≤ α) :
    π ≪ α ∧ singularMass π α = 0 := by
  have hπα : π ≪ α := hac.trans (Measure.absolutelyContinuous_of_le hle)
  exact ⟨hπα, (singularMass_eq_zero_iff π α).mpr hπα⟩

/-- If `f : 𝓧 → ℝ≥0` is measurable and `π`-a.e. positive, then `π ≪ π.withDensity f`. -/
theorem absolutelyContinuous_withDensity_of_ae_pos {π : Measure 𝓧} {f : 𝓧 → ℝ≥0}
    (hf : Measurable f) (hpos : ∀ᵐ y ∂π, 0 < f y) :
    π ≪ π.withDensity (fun y ↦ (f y : ℝ≥0∞)) := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
  rw [withDensity_apply _ hA, setLIntegral_eq_zero_iff hA hf.coe_nnreal_ennreal] at h0
  have hae : ∀ᵐ y ∂π, y ∉ A := by
    filter_upwards [h0, hpos] with y hy0 hypos hyA
    exact (ENNReal.coe_pos.mpr hypos).ne' (hy0 hyA)
  simpa only [Classical.not_not, Set.ofPred_mem_eq] using ae_iff.mp hae

private theorem ac_and_singularMass_eq_zero_of_ae_pos_minorant {π α : Measure 𝓧}
    [IsFiniteMeasure π] [IsFiniteMeasure α] {f : 𝓧 → ℝ≥0} (hf : Measurable f)
    (hpos : ∀ᵐ y ∂π, 0 < f y)
    (hminor : ∀ A : Set 𝓧, MeasurableSet A → ∫⁻ y in A, (f y : ℝ≥0∞) ∂π ≤ α A) :
    π ≪ α ∧ singularMass π α = 0 :=
  absolutelyContinuous_and_singularMass_eq_zero_of_le
    (absolutelyContinuous_withDensity_of_ae_pos hf hpos)
    (Measure.le_iff.mpr fun A hA ↦ (withDensity_apply _ hA).trans_le (hminor A hA))

/-- Under `(D)`, `π ≪ T x` and `singularMass π (T x) = 0` hold at `n = 1` for every `x : 𝓧`. -/
theorem HasPositiveDensity.forall_target_ac {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsFiniteMeasure π] (hD : HasPositiveDensity T π) :
    ∀ x : 𝓧, π ≪ T x ∧ singularMass π (T x) = 0 := by
  obtain ⟨t, ht, hpos, hker⟩ := hasPositiveDensity_iff.mp hD
  exact fun x ↦ ac_and_singularMass_eq_zero_of_ae_pos_minorant ht.of_uncurry_left
    (ae_of_all _ (hpos x)) fun A hA ↦ (hker x A hA).symm.le

/-- Under `(A)` and `(D)`, asymptotic target domination `(L)` holds. -/
theorem HasPositiveDensity.hasAsymptoticDomination {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) (hD : HasPositiveDensity T π) :
    HasAsymptoticDomination T π :=
  hasAsymptoticDomination_of_ae_exists_ac hπ
    (ae_of_all _ fun x ↦ ⟨1, by simpa only [pow_one] using (hD.forall_target_ac x).1⟩)

/-- Under `HasAEPositiveDensity T π`, `π ≪ T x` and `singularMass π (T x) = 0` hold `π`-a.e. -/
theorem HasAEPositiveDensity.ae_target_ac {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hD : HasAEPositiveDensity T π) :
    ∀ᵐ x ∂π, π ≪ T x ∧ singularMass π (T x) = 0 := by
  obtain ⟨t, ht, hae, hker⟩ := hasAEPositiveDensity_iff.mp hD
  filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const ht)).mp hae]
    with x hx
  exact ac_and_singularMass_eq_zero_of_ae_pos_minorant ht.of_uncurry_left hx
    fun A hA ↦ (hker x A hA).symm.le

/-- Under `(A)` and `HasAEPositiveDensity T π`, asymptotic target domination `(L)` holds. -/
theorem HasAEPositiveDensity.hasAsymptoticDomination {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π)
    (hD : HasAEPositiveDensity T π) : HasAsymptoticDomination T π := by
  refine hasAsymptoticDomination_of_ae_exists_ac hπ ?_
  filter_upwards [hD.ae_target_ac] with x hx; exact ⟨1, by simpa only [pow_one] using hx.1⟩

/-- Under `(M)`, `π ≪ T x` and `singularMass π (T x) = 0` hold at `n = 1` for `π`-a.e. `x`. -/
theorem HasAtomPlusDensity.ae_target_ac {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hM : HasAtomPlusDensity T π) :
    ∀ᵐ x ∂π, π ≪ T x ∧ singularMass π (T x) = 0 := by
  obtain ⟨k, hk⟩ := hasAtomPlusDensity_iff.mp hM
  filter_upwards [(Measure.ae_prod_iff_ae_ae
    (measurableSet_lt measurable_const hk.measurable)).mp hk.ae_pos] with x hx
  exact ac_and_singularMass_eq_zero_of_ae_pos_minorant hk.measurable.of_uncurry_left hx
    fun A hA ↦ (hk.apply_eq x hA) ▸ le_self_add

/-- Under `(A)` and `(M)`, asymptotic target domination `(L)` holds. -/
theorem HasAtomPlusDensity.hasAsymptoticDomination {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsProbabilityMeasure π] (hπ : T.Invariant π) (hM : HasAtomPlusDensity T π) :
    HasAsymptoticDomination T π := by
  refine hasAsymptoticDomination_of_ae_exists_ac hπ ?_
  filter_upwards [hM.ae_target_ac] with x hx; exact ⟨1, by simpa only [pow_one] using hx.1⟩

/-- Under `(E)`, every starting state `x` admits `n ≥ 1` with `π ≪ (T ^ n) x` and
`singularMass π ((T ^ n) x) = 0`. -/
theorem HasEventualPositiveDensity.forall_exists_target_ac {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} [IsFiniteMeasure π] (hE : HasEventualPositiveDensity T π) :
    ∀ x : 𝓧, ∃ n : ℕ, 1 ≤ n ∧
      π ≪ (T ^ n : Kernel 𝓧 𝓧) x ∧ singularMass π ((T ^ n : Kernel 𝓧 𝓧) x) = 0 := fun x ↦
  let ⟨n, hn, hmut⟩ := hE.forall_exists_mutualAbsCont x
  ⟨n, hn, hmut.absolutelyContinuous_right,
    (singularMass_eq_zero_iff _ _).mpr hmut.absolutelyContinuous_right⟩

end AbstractSettingsDME

section GibbsDomination

variable {d : ℕ} [NeZero d] {𝓨 : Fin d → Type*} [∀ i, MeasurableSpace (𝓨 i)]
  (lam : ∀ i : Fin d, Measure (𝓨 i)) [∀ i, SigmaFinite (lam i)]
  (p : (∀ i : Fin d, 𝓨 i) → ℝ≥0) (hp : Measurable p) (hp_pos : ∀ x, 0 < p x)
  (hp_int : ∫⁻ x, (p x : ℝ≥0∞) ∂(Measure.pi lam) = 1) (hcond : HasFullConditionals lam p)

/-- For the uniform random-scan Gibbs sampler on `d ≥ 1` factors, one sweep (`n = d`) achieves
`gibbsTarget lam p ≪ ((gibbsRandScanKernel ... ^ d) x)` and zero singular mass at every `x`. -/
theorem gibbsTarget_ac_gibbsRandScanKernel_pow (x : ∀ j : Fin d, 𝓨 j) :
    gibbsTarget lam p ≪
        ((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ d :
            Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x) ∧
      singularMass (gibbsTarget lam p)
        (((gibbsRandScanKernel lam p hp hp_pos hp_int hcond ^ d :
            Kernel (∀ j : Fin d, 𝓨 j) (∀ j : Fin d, 𝓨 j)) x)) = 0 := by
  have : IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_gibbsTarget hp_int
  exact ac_and_singularMass_eq_zero_of_ae_pos_minorant
    (measurable_gibbsMinorant lam hp).of_uncurry_left
    (ae_of_all _ (gibbsMinorant_pos hp hp_pos hp_int hcond x))
    fun A hA ↦ setLIntegral_gibbsMinorant_le_gibbsRandScanKernel_pow
      lam p hp hp_pos hp_int hcond x hA

/-- The uniform random-scan Gibbs sampler satisfies asymptotic target domination `(L)`. -/
theorem hasAsymptoticDomination_gibbsRandScanKernel :
    HasAsymptoticDomination (gibbsRandScanKernel lam p hp hp_pos hp_int hcond)
      (gibbsTarget lam p) := by
  have : IsProbabilityMeasure (gibbsTarget lam p) := isProbabilityMeasure_gibbsTarget hp_int
  exact hasAsymptoticDomination_of_ae_exists_ac
    (gibbsRandScanKernel_invariant lam p hp hp_pos hp_int hcond)
    (ae_of_all _ fun x ↦
      ⟨d, (gibbsTarget_ac_gibbsRandScanKernel_pow lam p hp hp_pos hp_int hcond x).1⟩)

end GibbsDomination

section ParallelTemperingDomination

variable {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ} [NeZero K]

/-- For parallel tempering with `ω ∈ [0, 1)`, one step (`n = 1`) achieves
`temperingTarget lam₀ p ≪ parallelTemperingKernel R p hp_meas 𝓢 ω x` and zero singular mass for
`temperingTarget lam₀ p`-almost every `x`. -/
theorem ae_temperingTarget_ac_parallelTemperingKernel (lam₀ : Measure 𝓨) {p : Fin K → 𝓨 → ℝ≥0}
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0} (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0) :
    ∀ᵐ x ∂temperingTarget lam₀ p,
      temperingTarget lam₀ p ≪ parallelTemperingKernel R p hp_meas 𝓢 ω x ∧
        singularMass (temperingTarget lam₀ p) (parallelTemperingKernel R p hp_meas 𝓢 ω x) = 0 := by
  have : ∀ k : Fin K, IsProbabilityMeasure (replicaTarget lam₀ p k) := fun k ↦
    replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
  have : IsProbabilityMeasure (temperingTarget lam₀ p) :=
    temperingTarget_isProbabilityMeasure lam₀ hp_int
  have : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
    isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀ hω₁
  obtain ⟨hminor0, -, -⟩ := convergence_of_minorized_parallelUpdate lam₀ hp_int hκ_meas hR_minor
    hκ_pos (0 : Kernel (Fin K → 𝓨) (Fin K → 𝓨)) hω₁
  have hcoord : ∀ k : Fin K, ∀ᵐ x' ∂temperingTarget lam₀ p,
      (replicaTarget lam₀ p k) {y | κ k y (x' k) = 0} = 0 := fun k ↦
    (measurePreserving_eval (replicaTarget lam₀ p) k).quasiMeasurePreserving.ae (hκ_pos k)
  have hpos_swap : ∀ᵐ x' ∂temperingTarget lam₀ p, ∀ᵐ x ∂temperingTarget lam₀ p,
      0 < temperingMinorant κ ω x x' := by
    filter_upwards [ae_all_iff.mpr hcoord] with x' hx'
    rw [ae_iff]
    have hsub : {x : Fin K → 𝓨 | ¬ 0 < temperingMinorant κ ω x x'} ⊆
        ⋃ k : Fin K, (Function.eval k) ⁻¹' {y | κ k y (x' k) = 0} := fun x hx ↦ by
      have hx0 : temperingMinorant κ ω x x' = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hx)
      rw [temperingMinorant_def, mul_eq_zero] at hx0
      have hw_pos : 0 < Real.toNNReal (1 - ω) := Real.toNNReal_pos.mpr (sub_pos.mpr hω₁)
      obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp (hx0.resolve_left hw_pos.ne')
      exact Set.mem_iUnion.mpr ⟨k, hk0⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    let qmp : MeasurePreserving (Function.eval k : (Fin K → 𝓨) → 𝓨)
        (temperingTarget lam₀ p) (replicaTarget lam₀ p k) :=
      measurePreserving_eval (replicaTarget lam₀ p) k
    have hslice : MeasurableSet {y | κ k y (x' k) = 0} :=
      ((hκ_meas k).comp (measurable_id.prodMk measurable_const)) (measurableSet_singleton 0)
    rw [← Measure.map_apply (measurable_pi_apply k) hslice, qmp.map_eq]
    exact hx' k
  have hu_meas : Measurable (Function.uncurry (temperingMinorant κ ω)) :=
    measurable_temperingMinorant hκ_meas ω
  have hlt_meas :
      MeasurableSet {q : (Fin K → 𝓨) × (Fin K → 𝓨) | 0 < temperingMinorant κ ω q.2 q.1} :=
    measurableSet_lt measurable_const (hu_meas.comp measurable_swap)
  filter_upwards [(Measure.ae_ae_comm hlt_meas).mp hpos_swap] with x hx
  refine ac_and_singularMass_eq_zero_of_ae_pos_minorant hu_meas.of_uncurry_left hx fun A hA ↦ ?_
  have hle0 := hminor0 x hA
  rw [withDensity_apply _ hA, perturbedProductKernel_apply_set, zero_apply,
    FunLike.coe_zero, Pi.zero_apply, mul_zero, add_zero] at hle0
  exact hle0.trans (by rw [parallelTemperingKernel_apply_set]; exact le_self_add)

/-- Parallel tempering satisfies asymptotic target domination `(L)` under its minorized
within-chain update hypotheses. -/
theorem hasAsymptoticDomination_parallelTemperingKernel (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0} (hκ_meas : ∀ k : Fin K, Measurable (Function.uncurry (κ k)))
    (hR_minor : ∀ (k : Fin K) (y : 𝓨) {B : Set 𝓨}, MeasurableSet B →
      (replicaTarget lam₀ p k).withDensity (fun y' ↦ (κ k y y' : ℝ≥0∞)) B ≤ R k y B)
    (hκ_pos : ∀ k : Fin K, ∀ᵐ y' ∂replicaTarget lam₀ p k,
      (replicaTarget lam₀ p k) {y | κ k y y' = 0} = 0) :
    HasAsymptoticDomination (parallelTemperingKernel R p hp_meas 𝓢 ω) (temperingTarget lam₀ p) := by
  have : IsProbabilityMeasure (temperingTarget lam₀ p) :=
    temperingTarget_isProbabilityMeasure lam₀ hp_int
  have : IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) :=
    isMarkovKernel_parallelTemperingKernel R p hp_meas h𝓢 hω₀ hω₁
  refine hasAsymptoticDomination_of_ae_exists_ac
    (parallelTemperingKernel_invariant lam₀ hp_meas hp_pos hp_int hR_inv h𝓢 hω₀ hω₁) ?_
  filter_upwards [ae_temperingTarget_ac_parallelTemperingKernel lam₀ hp_meas hp_int h𝓢 hω₀ hω₁
    hκ_meas hR_minor hκ_pos] with x hx
  exact ⟨1, by simpa only [pow_one] using hx.1⟩

/-- Direct specialization of one-step target domination and `(L)` for parallel tempering when each
within-chain kernel `R k` satisfies `HasAtomPlusDensityWith (R k) (replicaTarget lam₀ p k) (κ k)`.
-/
theorem ae_temperingTarget_ac_and_domination_parallelTempering_of_atomPlusDensity
    (lam₀ : Measure 𝓨) [SigmaFinite lam₀] {p : Fin K → 𝓨 → ℝ≥0}
    (hp_meas : ∀ k : Fin K, Measurable (p k)) (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR_inv : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1)
    {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hR_M : ∀ k : Fin K, HasAtomPlusDensityWith (R k) (replicaTarget lam₀ p k) (κ k)) :
    (∀ᵐ x ∂temperingTarget lam₀ p,
      temperingTarget lam₀ p ≪ parallelTemperingKernel R p hp_meas 𝓢 ω x ∧
        singularMass (temperingTarget lam₀ p) (parallelTemperingKernel R p hp_meas 𝓢 ω x) = 0) ∧
      HasAsymptoticDomination (parallelTemperingKernel R p hp_meas 𝓢 ω)
        (temperingTarget lam₀ p) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (replicaTarget lam₀ p k) := fun k ↦
    replicaTarget_isProbabilityMeasure lam₀ p k (hp_int k)
  have h1 := fun k ↦ (minorant_and_ae_slice_of_hasAtomPlusDensityWith (hR_M k)).1
  have h2 := fun k ↦ (minorant_and_ae_slice_of_hasAtomPlusDensityWith (hR_M k)).2.1
  have h3 := fun k ↦ (minorant_and_ae_slice_of_hasAtomPlusDensityWith (hR_M k)).2.2
  exact ⟨ae_temperingTarget_ac_parallelTemperingKernel lam₀ hp_meas hp_int h𝓢 hω₀ hω₁ h1 h2 h3,
    hasAsymptoticDomination_parallelTemperingKernel lam₀ hp_meas hp_pos hp_int hR_inv h𝓢 hω₀ hω₁
      h1 h2 h3⟩

end ParallelTemperingDomination

/-! ### Complete Logical Hierarchy and Strict Separations `(M) ⇏ (E)` and `(E) ⇏ (M)` -/

section ForwardAndGeneralAtomObstruction

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- `HasAEPositiveDensity T π` implies `HasAtomPlusDensity T π` with `k := t`, `θ ≡ 1`, `r ≡ 0`. -/
theorem HasAEPositiveDensity.hasAtomPlusDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} (hD : HasAEPositiveDensity T π) : HasAtomPlusDensity T π := by
  obtain ⟨t, ht, hae, hker⟩ := hasAEPositiveDensity_iff.mp hD
  have hθ : ∀ x : 𝓧, movingProb π t x = 1 := fun x ↦ by
    rw [movingProb_def]; exact lintegral_density_eq_one_of_isMarkovKernel hker x
  refine ⟨t, ht, fun x ↦ (hθ x).le, fun x A hA ↦ ?_, fun x ↦ (hθ x).symm ▸ zero_lt_one, hae⟩
  rw [holdingProb_def, lintegral_density_eq_one_of_isMarkovKernel hker x, ENNReal.toReal_one,
    sub_self, ENNReal.ofReal_zero, zero_mul, add_zero]
  exact hker x A hA

/-- **`(D)` implies `(M)`**: any Markov kernel admitting an everywhere positive transition density
with respect to `π` satisfies `HasAtomPlusDensity T π`. -/
theorem HasPositiveDensity.hasAtomPlusDensity {T : Kernel 𝓧 𝓧} [IsMarkovKernel T]
    {π : Measure 𝓧} (hD : HasPositiveDensity T π) : HasAtomPlusDensity T π :=
  hD.hasAEPositiveDensity.hasAtomPlusDensity

/-- Under `HasAtomPlusDensityWith T π k` on a space with measurable singletons, `(T ^ n) x {x}` is
bounded below by `ENNReal.ofReal (holdingProb π k x ^ n)`. -/
theorem holdingProb_pow_le_pow_apply_singleton [MeasurableSingletonClass 𝓧] {T : Kernel 𝓧 𝓧}
    {π : Measure 𝓧} {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k) (x : 𝓧) (n : ℕ) :
    ENNReal.ofReal (holdingProb π k x ^ n) ≤ (T ^ n : Kernel 𝓧 𝓧) x {x} := by
  induction n with
  | zero =>
    have h0 : (T ^ 0 : Kernel 𝓧 𝓧) = Kernel.id := (pow_zero T).trans Kernel.one_def
    rw [h0, Kernel.id_apply]; simp
  | succ n ih =>
    have h1 : ENNReal.ofReal (holdingProb π k x) ≤ (T ^ 1 : Kernel 𝓧 𝓧) x {x} := by
      rw [pow_one, hM.apply_eq x (measurableSet_singleton x), Set.indicator_of_mem rfl,
        Pi.one_apply, mul_one]
      exact le_add_self
    calc
      ENNReal.ofReal (holdingProb π k x ^ (n + 1)) =
          ENNReal.ofReal (holdingProb π k x ^ n) * ENNReal.ofReal (holdingProb π k x) := by
        rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg (hM.holdingProb_nonneg x) n)]
      _ ≤ (T ^ n : Kernel 𝓧 𝓧) x {x} * (T ^ 1 : Kernel 𝓧 𝓧) x {x} := mul_le_mul' ih h1
      _ ≤ (T ^ (n + 1) : Kernel 𝓧 𝓧) x {x} :=
        T.pow_apply_singleton_mul_le_pow_add_apply n 1 x x

/-- **General obstruction `(M) ⇏ (E)` on atomless targets**: if `π` is singleton-free and `T`
satisfies `HasAtomPlusDensityWith T π k` with `0 < holdingProb π k x`, then every iterate
`(T ^ n) x` carries an atom of mass at least `holdingProb π k x ^ n > 0` at `x`, violates
`(T ^ n) x ≪ π`, and refutes both `(E)` and `(D)`. -/
theorem not_hasEventualPositiveDensity_of_hasAtomPlusDensityWith_pos_holdingProb
    [MeasurableSingletonClass 𝓧] {T : Kernel 𝓧 𝓧} {π : Measure 𝓧} [NullSingletonClass π]
    {k : 𝓧 → 𝓧 → ℝ≥0} (hM : HasAtomPlusDensityWith T π k) {x : 𝓧}
    (hr : 0 < holdingProb π k x) :
    (∀ n : ℕ, ENNReal.ofReal (holdingProb π k x ^ n) ≤ (T ^ n : Kernel 𝓧 𝓧) x {x} ∧
        0 < (T ^ n : Kernel 𝓧 𝓧) x {x} ∧ ¬ ((T ^ n : Kernel 𝓧 𝓧) x ≪ π)) ∧
      ¬ HasEventualPositiveDensity T π ∧ ¬ HasPositiveDensity T π := by
  have hall : ∀ n : ℕ, ENNReal.ofReal (holdingProb π k x ^ n) ≤ (T ^ n : Kernel 𝓧 𝓧) x {x} ∧
      0 < (T ^ n : Kernel 𝓧 𝓧) x {x} ∧ ¬ ((T ^ n : Kernel 𝓧 𝓧) x ≪ π) := fun n ↦ by
    have hle := holdingProb_pow_le_pow_apply_singleton hM x n
    have hpos := (ENNReal.ofReal_pos.mpr (pow_pos hr n)).trans_le hle
    exact ⟨hle, hpos, fun hac ↦ hpos.ne' (hac (measure_singleton x))⟩
  have hnot_E : ¬ HasEventualPositiveDensity T π := fun hE ↦
    let ⟨n, _, hmut⟩ := hE.forall_exists_mutualAbsCont x
    (hall n).2.2 hmut.absolutelyContinuous_left
  refine ⟨hall, hnot_E, fun hD ↦ ?_⟩
  obtain ⟨_, _, _, hker⟩ := hasPositiveDensity_iff.mp hD
  refine (hall 1).2.2 ((pow_one T).symm ▸ Measure.AbsolutelyContinuous.mk fun A hA hπA ↦ ?_)
  rw [hker x A hA, setLIntegral_measure_zero _ _ hπA]

end ForwardAndGeneralAtomObstruction

section GaussianRWMHSeparation

/-- Symmetric Gaussian random-walk proposal density `q(x, y) = φ(y - x)` on `ℝ`. -/
noncomputable def gaussRWProposal (x y : ℝ) : ℝ≥0 := stdNormalDensity (y - x)

theorem gaussRWProposal_def (x y : ℝ) : gaussRWProposal x y = stdNormalDensity (y - x) := by rfl

/-- Joint measurability of `gaussRWProposal`. -/
@[fun_prop]
theorem measurable_gaussRWProposal : Measurable (Function.uncurry gaussRWProposal) := by
  exact measurable_stdNormalDensity.comp (measurable_snd.sub measurable_fst)

/-- Strict positivity of `gaussRWProposal` everywhere on `ℝ × ℝ`. -/
theorem gaussRWProposal_pos (x y : ℝ) : 0 < gaussRWProposal x y := by
  exact stdNormalDensity_pos (y - x)

/-- Symmetry `gaussRWProposal x y = gaussRWProposal y x` of the Gaussian random-walk proposal. -/
theorem gaussRWProposal_symm (x y : ℝ) : gaussRWProposal x y = gaussRWProposal y x := by
  ext; simp only [gaussRWProposal_def, stdNormalDensity_def, gaussianPDFReal_def]; congr 2; ring

/-- Unit normalization `∫⁻ y, gaussRWProposal x y = 1` with respect to Lebesgue measure on `ℝ`. -/
theorem lintegral_gaussRWProposal (x : ℝ) : ∫⁻ y : ℝ, (gaussRWProposal x y : ℝ≥0∞) = 1 := by
  simp only [gaussRWProposal_def]
  rw [MeasureTheory.lintegral_sub_right_eq_self (fun z : ℝ ↦ (stdNormalDensity z : ℝ≥0∞)) x]
  exact lintegral_stdNormalDensity

/-- Standard normal probability measure `π = φ · λ` on `ℝ`. -/
noncomputable def stdNormalMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity fun x ↦ (stdNormalDensity x : ℝ≥0∞)

theorem stdNormalMeasure_def :
    stdNormalMeasure = (volume : Measure ℝ).withDensity fun x ↦ (stdNormalDensity x : ℝ≥0∞) := by
  rfl

/-- `stdNormalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureStdNormalMeasure : IsProbabilityMeasure stdNormalMeasure where
  measure_univ := by
    rw [stdNormalMeasure_def]
    exact (isProbabilityMeasure_withDensity lintegral_stdNormalDensity).measure_univ

/-- `stdNormalMeasure` assigns measure zero to singletons on `ℝ`. -/
instance instNullSingletonClassStdNormalMeasure : NullSingletonClass stdNormalMeasure where
  measure_singleton x := by
    rw [stdNormalMeasure_def]
    exact withDensity_absolutelyContinuous (volume : Measure ℝ) _ (measure_singleton x)

/-- Off-diagonal density `k(x, y) = κ_MH(x, y) / φ(y)` of `gaussRWMHKernel` with respect to
`stdNormalMeasure`. -/
noncomputable def gaussRWMHDensity (x y : ℝ) : ℝ≥0 :=
  mhOffDiagDensity stdNormalDensity gaussRWProposal x y / stdNormalDensity y

theorem gaussRWMHDensity_def (x y : ℝ) :
    gaussRWMHDensity x y =
      mhOffDiagDensity stdNormalDensity gaussRWProposal x y / stdNormalDensity y := by rfl

/-- The Gaussian random-walk Metropolis–Hastings Markov kernel on `ℝ` targeting `stdNormalMeasure`,
defined via canonical `ProbabilityTheory.mhKernel`. -/
noncomputable def gaussRWMHKernel : Kernel ℝ ℝ :=
  ProbabilityTheory.mhKernel (volume : Measure ℝ) (fun x ↦ (stdNormalDensity x : ℝ≥0∞))
    (fun x y ↦ (gaussRWProposal x y : ℝ≥0∞))

theorem gaussRWMHKernel_def :
    gaussRWMHKernel =
      ProbabilityTheory.mhKernel (volume : Measure ℝ) (fun x ↦ (stdNormalDensity x : ℝ≥0∞))
        (fun x y ↦ (gaussRWProposal x y : ℝ≥0∞)) := by rfl

/-- `gaussRWMHKernel` is a Markov kernel on `ℝ`. -/
instance instIsMarkovKernelGaussRWMHKernel : IsMarkovKernel gaussRWMHKernel := by
  rw [gaussRWMHKernel_def]
  exact ProbabilityTheory.isMarkovKernel_mhKernel volume
    measurable_stdNormalDensity.coe_nnreal_ennreal
    (measurable_uncurry_coe_nnreal_ennreal measurable_gaussRWProposal) lintegral_gaussRWProposal

/-- `stdNormalMeasure` is invariant under `gaussRWMHKernel`. -/
theorem gaussRWMHKernel_invariant : gaussRWMHKernel.Invariant stdNormalMeasure := by
  rw [gaussRWMHKernel_def, stdNormalMeasure_def]
  exact ProbabilityTheory.invariant_mhKernel volume
    measurable_stdNormalDensity.coe_nnreal_ennreal
    (measurable_uncurry_coe_nnreal_ennreal measurable_gaussRWProposal)
    (fun _ ↦ ENNReal.coe_ne_top) (fun _ _ ↦ ENNReal.coe_ne_top) lintegral_gaussRWProposal

private theorem measurable_gaussRWMHDensity : Measurable (Function.uncurry gaussRWMHDensity) :=
  measurable_nnreal_div
    (measurable_mhOffDiagDensity measurable_stdNormalDensity measurable_gaussRWProposal)
    (measurable_stdNormalDensity.comp measurable_snd)

private theorem setLIntegral_gaussRWMHDensity_eq (x : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ y in A, (gaussRWMHDensity x y : ℝ≥0∞) ∂stdNormalMeasure =
      ∫⁻ y in A, (mhOffDiagDensity stdNormalDensity gaussRWProposal x y : ℝ≥0∞) := by
  rw [stdNormalMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
    measurable_stdNormalDensity.coe_nnreal_ennreal
    measurable_gaussRWMHDensity.of_uncurry_left.coe_nnreal_ennreal hA]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.mul_apply, gaussRWMHDensity_def]
  rw [← ENNReal.coe_mul, mul_div_cancel₀ _ (stdNormalDensity_pos y).ne']

/-- Explicit `HasAtomPlusDensityWith` witness for `gaussRWMHKernel` with respect to
`stdNormalMeasure`. -/
theorem hasAtomPlusDensityWith_gaussRWMHKernel :
    HasAtomPlusDensityWith gaussRWMHKernel stdNormalMeasure gaussRWMHDensity := by
  have hθ_eq : ∀ x : ℝ, movingProb stdNormalMeasure gaussRWMHDensity x =
      movingProb (volume : Measure ℝ) (mhOffDiagDensity stdNormalDensity gaussRWProposal) x :=
    fun x ↦ by
      simpa only [movingProb_def, Measure.restrict_univ] using
        setLIntegral_gaussRWMHDensity_eq x MeasurableSet.univ
  refine ⟨measurable_gaussRWMHDensity, fun x ↦ (hθ_eq x).trans_le
      (movingProb_mhOffDiagDensity_le_one lintegral_gaussRWProposal x),
    fun x A hA ↦ ?_, fun x ↦ ?_, ae_of_all _ fun q ↦ ?_⟩
  · rw [gaussRWMHKernel_def, mhKernel_apply_measurable volume measurable_stdNormalDensity
        measurable_gaussRWProposal lintegral_gaussRWProposal x hA,
      setLIntegral_gaussRWMHDensity_eq x hA]
    congr 2
    simp only [holdingProb_def, ← movingProb_def, hθ_eq x]
  · rw [hθ_eq x, movingProb_def, lintegral_pos_iff_support
      (measurable_mhOffDiagDensity measurable_stdNormalDensity
        measurable_gaussRWProposal).of_uncurry_left.coe_nnreal_ennreal]
    have hsupp : Function.support
        (fun y ↦ (mhOffDiagDensity stdNormalDensity gaussRWProposal x y : ℝ≥0∞)) = Set.univ := by
      ext y
      simp only [Function.mem_support, ne_eq, ENNReal.coe_eq_zero, Set.mem_univ, iff_true,
        ← pos_iff_ne_zero]
      exact (mhOffDiagDensity_pos_iff stdNormalDensity_pos gaussRWProposal x y).mpr
        ⟨gaussRWProposal_pos x y, gaussRWProposal_pos y x⟩
    rw [hsupp, Real.volume_univ]; exact ENNReal.coe_lt_top
  · exact div_pos ((mhOffDiagDensity_pos_iff stdNormalDensity_pos gaussRWProposal q.1 q.2).mpr
      ⟨gaussRWProposal_pos q.1 q.2, gaussRWProposal_pos q.2 q.1⟩) (stdNormalDensity_pos q.2)

/-- `gaussRWMHKernel` satisfies assumption `(M)` with respect to `stdNormalMeasure`. -/
theorem hasAtomPlusDensity_gaussRWMHKernel :
    HasAtomPlusDensity gaussRWMHKernel stdNormalMeasure :=
  ⟨gaussRWMHDensity, hasAtomPlusDensityWith_gaussRWMHKernel⟩

private theorem stdNormalDensity_strict_lt_of_abs_lt {x y : ℝ} (hxy : |x| < y) :
    stdNormalDensity y < stdNormalDensity x := by
  have hy_nn : 0 ≤ y := (abs_nonneg x).trans hxy.le
  have hsq : x ^ 2 < y ^ 2 := by
    rw [← sq_abs x]
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg x), abs_of_nonneg hy_nn])
  rw [← NNReal.coe_lt_coe]
  simp only [stdNormalDensity_def, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)

/-- At every starting point `x : ℝ`, `gaussRWMHKernel` has strictly positive holding probability
`holdingProb volume (mhOffDiagDensity stdNormalDensity gaussRWProposal) x`. -/
theorem gaussRWMHKernel_holdingProb_pos (x : ℝ) :
    0 < holdingProb (volume : Measure ℝ)
      (mhOffDiagDensity stdNormalDensity gaussRWProposal) x := by
  set f : ℝ → ℝ≥0∞ := fun y ↦ (gaussRWProposal x y : ℝ≥0∞)
  set g : ℝ → ℝ≥0∞ := fun y ↦ (mhOffDiagDensity stdNormalDensity gaussRWProposal x y : ℝ≥0∞)
  have hf_meas : Measurable f := measurable_gaussRWProposal.of_uncurry_left.coe_nnreal_ennreal
  have hg_meas : Measurable g := (measurable_mhOffDiagDensity measurable_stdNormalDensity
    measurable_gaussRWProposal).of_uncurry_left.coe_nnreal_ennreal
  have hgf : g ≤ f := fun y ↦
    ENNReal.coe_le_coe.mpr (mhOffDiagDensity_le_proposal stdNormalDensity gaussRWProposal x y)
  have hg_le : ∫⁻ y, g y ≤ 1 := (lintegral_mono hgf).trans_eq (lintegral_gaussRWProposal x)
  have hg_ne_top : ∫⁻ y, g y ≠ ⊤ := (hg_le.trans_lt ENNReal.one_lt_top).ne
  have hsub_pos : 0 < ∫⁻ y, (f y - g y) := by
    rw [lintegral_pos_iff_support (f := fun y ↦ f y - g y) (hf_meas.sub hg_meas)]
    have hsub_set : Set.Ici (|x| + 1) ⊆ Function.support (fun y ↦ f y - g y) := fun y hy ↦ by
      have hp_lt := stdNormalDensity_strict_lt_of_abs_lt (x := x) (y := y)
        (by simp only [Set.mem_Ici] at hy; linarith)
      have hgf_lt : g y < f y := by
        refine ENNReal.coe_lt_coe.mpr ?_
        rw [mhOffDiagDensity_eq_min_div stdNormalDensity_pos gaussRWProposal x y,
          div_lt_iff₀' (stdNormalDensity_pos x), min_lt_iff]
        exact Or.inr (by
          rw [gaussRWProposal_symm y x]
          exact mul_lt_mul_of_pos_right hp_lt (gaussRWProposal_pos x y))
      exact Function.mem_support.mpr (tsub_pos_of_lt hgf_lt).ne'
    have hvol : (0 : ℝ≥0∞) < volume (Set.Ici (|x| + 1)) := by
      rw [Real.volume_Ici]; exact ENNReal.coe_lt_top
    exact hvol.trans_le (measure_mono hsub_set)
  have hlt_one : ∫⁻ y, g y < 1 := by
    have hadd : (∫⁻ y, (f y - g y)) + ∫⁻ y, g y = 1 := by
      rw [lintegral_sub hg_meas hg_ne_top (ae_of_all _ hgf), lintegral_gaussRWProposal x,
        tsub_add_cancel_of_le hg_le]
    by_contra! hge
    have heq1 : ∫⁻ y, g y = 1 := le_antisymm hg_le hge
    have h0 : (∫⁻ y, (f y - g y)) + 1 = 0 + 1 := by simpa only [heq1, zero_add] using hadd
    exact hsub_pos.ne' ((ENNReal.add_left_inj ENNReal.one_ne_top).mp h0)
  rw [holdingProb_def, sub_pos]
  simpa using (ENNReal.toReal_lt_toReal hg_ne_top ENNReal.one_ne_top).mpr hlt_one

/-- At every starting point `x : ℝ`, `gaussRWMHKernel` has strictly positive canonical rejection
probability `ProbabilityTheory.acceptRejectRejectionProb`. -/
theorem gaussRWMHKernel_rejectProb_pos (x : ℝ) :
    0 < ProbabilityTheory.acceptRejectRejectionProb
      (ProbabilityTheory.proposalDensityKernel (volume : Measure ℝ)
        (fun z w ↦ (gaussRWProposal z w : ℝ≥0∞)))
      (ProbabilityTheory.mhAcceptProb (fun z ↦ (stdNormalDensity z : ℝ≥0∞))
        (fun z w ↦ (gaussRWProposal z w : ℝ≥0∞))) x := by
  let p' : ℝ → ℝ≥0∞ := fun z ↦ (stdNormalDensity z : ℝ≥0∞)
  let q' : ℝ → ℝ → ℝ≥0∞ := fun z w ↦ (gaussRWProposal z w : ℝ≥0∞)
  have hp' : Measurable p' := measurable_stdNormalDensity.coe_nnreal_ennreal
  have hq' : Measurable (Function.uncurry q') := measurable_gaussRWProposal.coe_nnreal_ennreal
  have hα : Measurable (Function.uncurry (ProbabilityTheory.mhAcceptProb p' q')) :=
    ProbabilityTheory.measurable_uncurry_mhAcceptProb hp' hq'
  let _ : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel (volume : Measure ℝ) q') :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel volume hq' lintegral_gaussRWProposal
  rw [ProbabilityTheory.acceptRejectRejectionProb_eq_one_sub _ hα x
      (ProbabilityTheory.mhAcceptProb_le_one p' q' x),
    ProbabilityTheory.proposalDensityKernel_apply volume hq' x,
    lintegral_withDensity_eq_lintegral_mul volume hq'.of_uncurry_left hα.of_uncurry_left]
  have hint_eq : (∫⁻ y, (q' x * ProbabilityTheory.mhAcceptProb p' q' x) y) =
      movingProb (volume : Measure ℝ) (mhOffDiagDensity stdNormalDensity gaussRWProposal) x :=
    lintegral_congr fun y ↦ (coe_mhOffDiagDensity stdNormalDensity gaussRWProposal x y).symm
  rw [hint_eq, (ennreal_ofReal_holdingProb_eq
    (movingProb_mhOffDiagDensity_le_one lintegral_gaussRWProposal x)).symm]
  exact ENNReal.ofReal_pos.mpr (gaussRWMHKernel_holdingProb_pos x)

/-- `gaussRWMHKernel` violates assumption `(E)` with respect to `stdNormalMeasure`. -/
theorem not_hasEventualPositiveDensity_gaussRWMHKernel :
    ¬ HasEventualPositiveDensity gaussRWMHKernel stdNormalMeasure := by
  have hr0 : 0 < holdingProb stdNormalMeasure gaussRWMHDensity 0 := by
    have hθ0 : movingProb stdNormalMeasure gaussRWMHDensity 0 =
        movingProb (volume : Measure ℝ) (mhOffDiagDensity stdNormalDensity gaussRWProposal) 0 := by
      simpa only [movingProb_def, Measure.restrict_univ] using
        setLIntegral_gaussRWMHDensity_eq 0 MeasurableSet.univ
    rw [holdingProb_def, ← movingProb_def, hθ0]; exact gaussRWMHKernel_holdingProb_pos 0
  exact (not_hasEventualPositiveDensity_of_hasAtomPlusDensityWith_pos_holdingProb
    hasAtomPlusDensityWith_gaussRWMHKernel hr0).2.1

/-- `gaussRWMHKernel` violates assumption `(D)` with respect to `stdNormalMeasure`. -/
theorem not_hasPositiveDensity_gaussRWMHKernel :
    ¬ HasPositiveDensity gaussRWMHKernel stdNormalMeasure :=
  fun hD ↦ not_hasEventualPositiveDensity_gaussRWMHKernel hD.hasEventualPositiveDensity

/-- **Concrete separation `(M) ⇏ (E)`**: `gaussRWMHKernel` leaves `stdNormalMeasure` invariant,
satisfies `(M)`, has strictly positive rejection probability everywhere, converges in total
variation from every initial probability measure with unique stationary measure `stdNormalMeasure`,
and violates both `(E)` and `(D)`. -/
theorem gaussRWMHKernel_separation :
    gaussRWMHKernel.Invariant stdNormalMeasure ∧
      HasAtomPlusDensity gaussRWMHKernel stdNormalMeasure ∧
      (∀ x : ℝ, 0 < ProbabilityTheory.acceptRejectRejectionProb
        (ProbabilityTheory.proposalDensityKernel (volume : Measure ℝ)
          (fun z w ↦ (gaussRWProposal z w : ℝ≥0∞)))
        (ProbabilityTheory.mhAcceptProb (fun z ↦ (stdNormalDensity z : ℝ≥0∞))
          (fun z w ↦ (gaussRWProposal z w : ℝ≥0∞))) x) ∧
      ¬ HasEventualPositiveDensity gaussRWMHKernel stdNormalMeasure ∧
      ¬ HasPositiveDensity gaussRWMHKernel stdNormalMeasure ∧
      (∀ μ : Measure ℝ, IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦ supTVDist ((gaussRWMHKernel ^ n : Kernel ℝ ℝ) ∘ₘ μ)
          stdNormalMeasure) atTop (𝓝 0)) ∧
      (∀ π' : Measure ℝ, IsProbabilityMeasure π' → gaussRWMHKernel.Invariant π' →
        π' = stdNormalMeasure) := by
  obtain ⟨_, _, _, hconv, huniq⟩ := tendsto_supTVDist_and_unique_mhKernel_of_forall_pos
    measurable_stdNormalDensity stdNormalDensity_pos lintegral_stdNormalDensity
    measurable_gaussRWProposal lintegral_gaussRWProposal gaussRWProposal_pos
  exact ⟨gaussRWMHKernel_invariant, hasAtomPlusDensity_gaussRWMHKernel,
    gaussRWMHKernel_rejectProb_pos, not_hasEventualPositiveDensity_gaussRWMHKernel,
    not_hasPositiveDensity_gaussRWMHKernel, hconv, huniq⟩

end GaussianRWMHSeparation

section DerangementFin3Separation

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The uniform probability distribution `(1/3, 1/3, 1/3)` on `Fin 3`. -/
noncomputable def uniformFin3 : Measure (Fin 3) := ∑ i : Fin 3, (3 : ℝ≥0∞)⁻¹ • Measure.dirac i

theorem uniformFin3_def : uniformFin3 = ∑ i : Fin 3, (3 : ℝ≥0∞)⁻¹ • Measure.dirac i := by rfl

theorem uniformFin3_apply (A : Set (Fin 3)) :
    uniformFin3 A = ∑ i : Fin 3, (3 : ℝ≥0∞)⁻¹ * A.indicator 1 i := by
  rw [uniformFin3_def, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' i MeasurableSet.of_discrete]

@[simp]
theorem uniformFin3_singleton (x : Fin 3) : uniformFin3 {x} = (3 : ℝ≥0∞)⁻¹ := by
  rw [uniformFin3_apply, Finset.sum_eq_single x]
  · simp
  · exact fun z _ hzx ↦ by
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hzx), mul_zero]
  · exact fun hx ↦ False.elim (hx (Finset.mem_univ x))

/-- `uniformFin3` is a probability measure on `Fin 3`. -/
instance instIsProbabilityMeasureUniformFin3 : IsProbabilityMeasure uniformFin3 where
  measure_univ := by
    rw [uniformFin3_apply]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Symmetric uniform off-diagonal transition kernel on `Fin 3` with rows `(0, 1/2, 1/2)`,
`(1/2, 0, 1/2)`, and `(1/2, 1/2, 0)`. -/
noncomputable def derangementFin3Kernel : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable fun x ↦ ∑ y ∈ Finset.univ.erase x, (2 : ℝ≥0∞)⁻¹ • Measure.dirac y

theorem derangementFin3Kernel_def (x : Fin 3) :
    derangementFin3Kernel x = ∑ y ∈ Finset.univ.erase x, (2 : ℝ≥0∞)⁻¹ • Measure.dirac y := by
  rfl

theorem derangementFin3Kernel_apply (x : Fin 3) (A : Set (Fin 3)) :
    derangementFin3Kernel x A = ∑ y ∈ Finset.univ.erase x, (2 : ℝ≥0∞)⁻¹ * A.indicator 1 y := by
  rw [derangementFin3Kernel_def, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' y MeasurableSet.of_discrete]

@[simp]
theorem derangementFin3Kernel_singleton (x y : Fin 3) :
    derangementFin3Kernel x {y} = if y = x then 0 else (2 : ℝ≥0∞)⁻¹ := by
  rw [derangementFin3Kernel_apply]
  by_cases hyx : y = x
  · subst hyx; rw [ite_eq_left rfl]
    exact Finset.sum_eq_zero fun z hz ↦ by
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Finset.ne_of_mem_erase hz)),
        mul_zero]
  · rw [ite_eq_right hyx, Finset.sum_eq_single y]
    · simp
    · exact fun z _ hzy ↦ by
        rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hzy), mul_zero]
    · exact fun hy_mem ↦ False.elim (hy_mem (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩))

/-- `derangementFin3Kernel` is a Markov kernel on `Fin 3`. -/
instance instIsMarkovKernelDerangementFin3Kernel : IsMarkovKernel derangementFin3Kernel where
  isProbabilityMeasure x := ⟨by
    rw [derangementFin3Kernel_apply]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
      Nat.add_one_sub_one, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

/-- `uniformFin3` is invariant under the doubly stochastic kernel `derangementFin3Kernel`. -/
theorem derangementFin3Kernel_invariant : derangementFin3Kernel.Invariant uniformFin3 := by
  change derangementFin3Kernel ∘ₘ uniformFin3 = uniformFin3
  ext A _
  rw [Measure.bind_apply MeasurableSet.of_discrete derangementFin3Kernel.aemeasurable,
    lintegral_fintype, uniformFin3_apply]
  calc
    (∑ x : Fin 3, derangementFin3Kernel x A * uniformFin3 {x}) =
        ∑ x : Fin 3, ∑ y : Fin 3,
          if y ≠ x then (3 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * A.indicator 1 y) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have heq : Finset.univ.erase x = Finset.filter (fun y : Fin 3 ↦ y ≠ x) Finset.univ := by
        ext y; simp [Finset.mem_erase]
      rw [uniformFin3_singleton, mul_comm _ (3 : ℝ≥0∞)⁻¹, derangementFin3Kernel_apply,
        Finset.mul_sum, heq, Finset.sum_filter]
    _ = ∑ y : Fin 3, ∑ x : Fin 3,
          if y ≠ x then (3 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * A.indicator 1 y) else 0 := Finset.sum_comm
    _ = ∑ y : Fin 3, (3 : ℝ≥0∞)⁻¹ * A.indicator 1 y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcard : (Finset.univ.erase y).card = 2 := by simp
      have heq : Finset.univ.erase y = Finset.filter (fun x : Fin 3 ↦ y ≠ x) Finset.univ := by
        ext x; simp [Finset.mem_erase, ne_comm]
      rw [← Finset.sum_filter, ← heq, Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc,
        ← mul_assoc]
      have h23 : (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ := by
        rw [mul_comm (2 : ℝ≥0∞) (3 : ℝ≥0∞)⁻¹, mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      rw [show ((2 : ℕ) : ℝ≥0∞) = 2 by norm_num, h23]

/-- Every entry of the two-step transition matrix `derangementFin3Kernel ^ 2` is strictly positive.
-/
theorem derangementFin3Kernel_sq_singleton_pos (x y : Fin 3) :
    0 < (derangementFin3Kernel ^ 2 : Kernel (Fin 3) (Fin 3)) x {y} := by
  have hcard : 0 < ((Finset.univ.erase x).erase y).card := by
    have h1 : (Finset.univ.erase x).card = 2 := by simp
    by_cases hy : y ∈ Finset.univ.erase x
    · simp [Finset.card_erase_of_mem hy, h1]
    · simp [Finset.erase_eq_of_notMem hy, h1]
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
  have hxz_pos : 0 < (derangementFin3Kernel ^ 1 : Kernel (Fin 3) (Fin 3)) x {z} := by
    rw [pow_one, derangementFin3Kernel_singleton,
      ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))]
    exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hzy_pos : 0 < (derangementFin3Kernel ^ 1 : Kernel (Fin 3) (Fin 3)) z {y} := by
    rw [pow_one, derangementFin3Kernel_singleton, ite_eq_right (Finset.ne_of_mem_erase hz).symm]
    exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  simpa using derangementFin3Kernel.pow_add_apply_pos hxz_pos hzy_pos

/-- `derangementFin3Kernel` satisfies assumption `(E)` with respect to `uniformFin3`. -/
theorem hasEventualPositiveDensity_derangementFin3Kernel :
    HasEventualPositiveDensity derangementFin3Kernel uniformFin3 :=
  (hasEventualPositiveDensity_iff_forall_exists_forall_pos_of_finite rfl
    derangementFin3Kernel_invariant fun x ↦ by
      rw [uniformFin3_singleton]; exact (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).ne').mpr
    fun x ↦ ⟨2, by norm_num, derangementFin3Kernel_sq_singleton_pos x⟩

/-- `derangementFin3Kernel` violates assumption `(D)` with respect to `uniformFin3`. -/
theorem not_hasPositiveDensity_derangementFin3Kernel :
    ¬ HasPositiveDensity derangementFin3Kernel uniformFin3 := by
  intro hD
  obtain ⟨t, _, ht_pos, hker⟩ := hasPositiveDensity_iff.mp hD
  have h0 := hker 0 {0} MeasurableSet.of_discrete
  rw [derangementFin3Kernel_singleton, ite_eq_left rfl,
    setLIntegral_singleton_eq uniformFin3 _ MeasurableSet.of_discrete, uniformFin3_singleton] at h0
  exact (ENNReal.mul_pos (ENNReal.coe_pos.mpr (ht_pos 0 0)).ne'
    (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).ne').ne' h0.symm

/-- `derangementFin3Kernel` violates assumption `(M)` with respect to `uniformFin3`: off-diagonal
matching forces `k 0 1 * 3⁻¹ = 2⁻¹` and `k 0 2 * 3⁻¹ = 2⁻¹`, so `movingProb uniformFin3 k 0 ≤ 1`
forces `k 0 0 = 0`, contradicting `(uniformFin3.prod uniformFin3)`-a.e. positivity on `{(0, 0)}`. -/
theorem not_hasAtomPlusDensity_derangementFin3Kernel :
    ¬ HasAtomPlusDensity derangementFin3Kernel uniformFin3 := by
  rintro ⟨k, hM⟩
  have h_off : ∀ y : Fin 3, y ≠ 0 → (k 0 y : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := fun y hy ↦ by
    have h := hM.apply_eq 0 (A := {y}) MeasurableSet.of_discrete
    rw [derangementFin3Kernel_singleton, ite_eq_right hy,
      setLIntegral_singleton_eq uniformFin3 _ MeasurableSet.of_discrete, uniformFin3_singleton,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy.symm), mul_zero, add_zero] at h
    exact h.symm
  have hθ0 : movingProb uniformFin3 k 0 = (k 0 0 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ + 1 := by
    rw [movingProb_def, lintegral_fintype, Fin.sum_univ_three]
    simp only [uniformFin3_singleton]
    rw [h_off 1 (by decide), h_off 2 (by decide), add_assoc, ← two_mul,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hk00_zero : k 0 0 = 0 := by
    have h1_le : (1 : ℝ≥0∞) + (k 0 0 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ ≤ 1 + 0 := by
      rw [add_zero, add_comm, ← hθ0]; exact hM.movingProb_le_one 0
    have hmul0 : (k 0 0 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = 0 :=
      nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h1_le)
    exact ENNReal.coe_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right
      (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).ne')
  have hprod00_zero : (uniformFin3.prod uniformFin3) {(0, 0)} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr (by simp [hk00_zero])) (ae_iff.mp hM.ae_pos)
  have hprod00_pos : 0 < (uniformFin3.prod uniformFin3) {(0, 0)} := by
    rw [show ({((0 : Fin 3), (0 : Fin 3))} : Set (Fin 3 × Fin 3)) =
        ({0} : Set (Fin 3)) ×ˢ ({0} : Set (Fin 3)) by ext ⟨a, b⟩; simp [Prod.ext_iff],
      Measure.prod_prod, uniformFin3_singleton]
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).ne'
      (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).ne'
  exact hprod00_pos.ne' hprod00_zero

/-- **Concrete separation `(E) ⇏ (M)`**: on `Fin 3`, `derangementFin3Kernel` leaves `uniformFin3`
invariant, satisfies `(E)`, converges in total variation from every initial probability measure
with unique stationary measure `uniformFin3`, and violates both `(D)` and `(M)`. -/
theorem derangementFin3Kernel_separation :
    derangementFin3Kernel.Invariant uniformFin3 ∧
      HasEventualPositiveDensity derangementFin3Kernel uniformFin3 ∧
      ¬ HasPositiveDensity derangementFin3Kernel uniformFin3 ∧
      ¬ HasAtomPlusDensity derangementFin3Kernel uniformFin3 ∧
      (∀ μ : Measure (Fin 3), IsProbabilityMeasure μ →
        Tendsto (fun n : ℕ ↦
          supTVDist ((derangementFin3Kernel ^ n : Kernel (Fin 3) (Fin 3)) ∘ₘ μ) uniformFin3)
          atTop (𝓝 0)) ∧
      (∀ π' : Measure (Fin 3), IsProbabilityMeasure π' → derangementFin3Kernel.Invariant π' →
        π' = uniformFin3) := by
  obtain ⟨hconv, huniq⟩ := tendsto_supTVDist_and_unique_of_hasEventualPositiveDensity
    derangementFin3Kernel_invariant hasEventualPositiveDensity_derangementFin3Kernel
  exact ⟨derangementFin3Kernel_invariant, hasEventualPositiveDensity_derangementFin3Kernel,
    not_hasPositiveDensity_derangementFin3Kernel, not_hasAtomPlusDensity_derangementFin3Kernel,
    hconv, huniq⟩

end DerangementFin3Separation

/-- **Master hypothesis hierarchy**: under `hπ : T.Invariant π`, both chains
`(D) → (M) → (P) ∧ (S) → (L) ∧ (S)` and `(D) → (E) → (P) ∧ (S) → (L) ∧ (S)` hold, and under `(J)`
(`HasJointLebesgueDensity T π`) the pair `(P) ∧ (S)` is equivalent to `(L) ∧ (S)`. -/
theorem hypothesis_hierarchy_summary {𝓧 : Type*} [MeasurableSpace 𝓧]
    {T : Kernel 𝓧 𝓧} [IsMarkovKernel T] {π : Measure 𝓧} [IsProbabilityMeasure π]
    (hπ : T.Invariant π) :
    (HasPositiveDensity T π → HasAtomPlusDensity T π) ∧
      (HasAtomPlusDensity T π → HasMinorantDensity T π ∧ HasAsymptoticAbsCont T π) ∧
      (HasPositiveDensity T π → HasEventualPositiveDensity T π) ∧
      (HasEventualPositiveDensity T π → HasMinorantDensity T π ∧ HasAsymptoticAbsCont T π) ∧
      (HasMinorantDensity T π ∧ HasAsymptoticAbsCont T π →
        HasAsymptoticDomination T π ∧ HasAsymptoticAbsCont T π) ∧
      (HasJointLebesgueDensity T π →
        ((HasMinorantDensity T π ∧ HasAsymptoticAbsCont T π) ↔
          (HasAsymptoticDomination T π ∧ HasAsymptoticAbsCont T π))) := by
  refine ⟨HasPositiveDensity.hasAtomPlusDensity,
    fun hM ↦ ⟨hM.hasMinorantDensity, hM.hasAsymptoticAbsCont hπ⟩,
    HasPositiveDensity.hasEventualPositiveDensity,
    fun hE ↦ ⟨hE.hasMinorantDensity, hE.hasAsymptoticAbsCont⟩,
    fun ⟨hP, hS⟩ ↦ ⟨hP.hasAsymptoticDomination hπ, hS⟩, fun hJ ↦ ?_⟩
  rw [hasAsymptoticDomination_iff_hasMinorantDensity_of_hasJointLebesgueDensity hπ hJ]

end Papers.arxiv_2608_03353
