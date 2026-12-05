module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Baggiani, Martin Herdegen, Leandro
   Sanchez-Betancourt, "Competition between DEXs through Dynamic Fees", arXiv:2603.09669 (v1),
   https://arxiv.org/abs/2603.09669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.JumpControl
public import PaperLib.Probability.PointProcess.CountingIntensity.Survival
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.PointProcess.SpecificEntropy
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Dynamic Fee Competition Between Decentralized Exchanges: Two-Channel Poisson Path Space

Constructs the canonical product probability space `(DuopolyOmega, duopolyFiltration,
duopolyMeasure)` carrying two independent unit-rate Poisson random measures `M₁` and `M₂` with
disjoint jump epochs on `(0, ∞)`, superposition counting measure `Mtot = M₁ + M₂`, clipped
channel adaptedness, and the stochastic-intensity inheritance lemma
`isStochasticIntensity_of_jumpIntegralOn` for thinned counting processes.

## Main declarations

- `GoodPoissonPath`, `PoissonPathSpace`, `DuopolyOmega`, `duopolyMeasure`, `isProb_duopolyMeasure`
- `M₁`, `M₂`, `Mtot`, `duopolyFiltration`, `rawTime`, `rawIsSell`, `clipSell`
- `isStochasticIntensity_M₁`, `isStochasticIntensity_M₂`, `isStochasticIntensity_of_jumpIntegralOn`

## Source correspondence

- `main_New.tex` (`arXiv:2603.09669v1`): Section 2
  (lines 265--293).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_09669

section PoissonPathSpace

/-! ### 1. Product Poisson Path Space and Joint Filtration -/

/-- Regularity predicate for a unit-rate Poisson sample measure on `(0, ∞)`: integer-valued on
`(0, ∞)`, simple (`ν {x} ≤ 1` for `x > 0`), finite on every bounded interval `(0, T]`, and
unbounded in total mass. -/
def GoodPoissonPath (ν : Measure ℝ) : Prop :=
  ((ν.restrict (Set.Ioi 0)).IsIntegerValued) ∧ (∀ x > 0, ν {x} ≤ 1) ∧
  (∀ T ≥ 0, ν (Set.Ioc 0 T) < ∞) ∧ (∀ n : ℕ, ∃ m : ℕ, (n + 1 : ℝ≥0∞) ≤ ν (Set.Ioc 0 (m : ℝ)))

private lemma ae_goodPoissonPath :
    ∀ᵐ ν ∂((volume : Measure ℝ).poissonLaw), GoodPoissonPath ν := by
  filter_upwards [ae_isSimpleLocallyFiniteIntegerValued_poissonLaw (volume : Measure ℝ),
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)).ae_eq_top
      measurableSet_Ioi Real.volume_Ioi] with ν ⟨hlf, hint, hsimp⟩ htop
  have : IsLocallyFiniteMeasure ν := hlf
  have hfin : ∀ T ≥ 0, ν (Set.Ioc 0 T) < ∞ :=
    fun T _ ↦ (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  refine ⟨hint.restrict, fun x _ ↦ hsimp x, hfin, fun n ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hle (m : ℕ) : ν (Set.Ioc 0 (m : ℝ)) ≤ n := by
    obtain ⟨k, hk⟩ := hint.exists_eq_natCast measurableSet_Ioc (hfin m (Nat.cast_nonneg m))
    have hm := hnot m; rw [hk] at hm ⊢; norm_cast at hm ⊢; omega
  have htend : Tendsto (fun m : ℕ ↦ ν (Set.Ioc 0 (m : ℝ))) atTop (𝓝 (ν (Set.Ioi 0))) :=
    (show Set.Ioi (0 : ℝ) = ⋃ m : ℕ, Set.Ioc 0 (m : ℝ) by
      ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      exact ⟨fun hx ↦ let ⟨m, hm⟩ := exists_nat_ge x; ⟨m, hx, hm⟩, fun ⟨_, hx, _⟩ ↦ hx⟩) ▸
      tendsto_measure_iUnion_atTop fun _ _ hab ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hab)
  rw [show ν (Set.Ioi 0) = ∞ from htop] at htend
  exact ENNReal.natCast_ne_top n (top_le_iff.mp (le_of_tendsto htend (Eventually.of_forall hle)))

/-- Subtype of regular Poisson sample measures on `ℝ`. -/
abbrev PoissonPathSpace : Type := {ν : Measure ℝ // GoodPoissonPath ν}

private lemma comap_subtype_prob_and_apply {α : Type*} [MeasurableSpace α]
    {p : α → Prop} {μ : Measure α} [IsProbabilityMeasure μ] (hp : ∀ᵐ x ∂μ, p x) :
    IsProbabilityMeasure (μ.comap (Subtype.val : {x // p x} → α)) ∧
    ∀ u : Set α, MeasurableSet u →
      (μ.comap (Subtype.val : {x // p x} → α)) (Subtype.val ⁻¹' u) = μ u := by
  have hnm (s : Set {x // p x}) (hs : MeasurableSet s) :
      NullMeasurableSet ((Subtype.val : {x // p x} → α) '' s) μ := by
    rw [MeasurableSpace.measurableSet_comap] at hs; obtain ⟨u, hu, rfl⟩ := hs
    rw [show (Subtype.val : {x // p x} → α) '' (Subtype.val ⁻¹' u) = u ∩ {x | p x} by ext; simp,
      ← compl_compl {x | p x}]
    exact hu.nullMeasurableSet.inter (NullMeasurableSet.of_null (ae_iff.mp hp)).compl
  have happ (u : Set α) (hu : MeasurableSet u) :
      (μ.comap (Subtype.val : {x // p x} → α)) (Subtype.val ⁻¹' u) = μ u := by
    rw [Measure.comap_preimage Subtype.val μ Subtype.val_injective measurable_subtype_coe hnm hu,
      Subtype.range_val]
    exact measure_congr (hp.mono fun x hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩)
  exact ⟨⟨by simpa using (happ Set.univ MeasurableSet.univ).trans measure_univ⟩, happ⟩

/-- Every counting jump time of a `GoodPoissonPath` measure is finite (`≠ ∞`). -/
theorem good_countingJumpTime_ne_top {ν : Measure ℝ} (hν : GoodPoissonPath ν) (n : ℕ) :
    countingJumpTime ν n ≠ ∞ :=
  let ⟨m, hm⟩ := hν.2.2.2 n
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((countingJumpTime_le_ofReal_iff hν.2.2.1 n (Nat.cast_nonneg m)).mpr hm)

/-- Every real jump time of a `GoodPoissonPath` measure is strictly positive. -/
theorem good_countingJumpTime_pos {ν : Measure ℝ} (hν : GoodPoissonPath ν) (n : ℕ) :
    0 < (countingJumpTime ν n).toReal :=
  ENNReal.toReal_pos (countingJumpTime_pos hν.2.2.1 n).ne' (good_countingJumpTime_ne_top hν n)

/-- The sequence of real jump times of a `GoodPoissonPath` measure is an orderly jump sequence. -/
theorem good_isOrderlyJumpSeq {ν : Measure ℝ} (hν : GoodPoissonPath ν) :
    IsOrderlyJumpSeq (fun n ↦ (countingJumpTime ν n).toReal) := by
  refine ⟨(good_countingJumpTime_pos hν 0).le, fun j k hjk ↦
    (ENNReal.toReal_lt_toReal (good_countingJumpTime_ne_top hν j)
      (good_countingJumpTime_ne_top hν k)).mpr (countingJumpTime_strictMono_of_lt_top
        hν.1 hν.2.1 hν.2.2.1 hjk (good_countingJumpTime_ne_top hν j)),
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt b
  obtain ⟨k, hk⟩ := hν.1.exists_eq_natCast measurableSet_Ioc
    (by rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioi, max_self]
        exact hν.2.2.1 m (Nat.cast_nonneg m))
  rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioi, max_self] at hk
  refine ⟨k, fun n hn ↦ hm.le.trans ?_⟩
  have hlt : ENNReal.ofReal (m : ℝ) < countingJumpTime ν n := by
    rw [← not_le, countingJumpTime_le_ofReal_iff hν.2.2.1 n (Nat.cast_nonneg m), hk]
    norm_cast; omega
  exact (by simpa [ENNReal.toReal_ofReal (Nat.cast_nonneg m)] using
    (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (good_countingJumpTime_ne_top hν n)).mpr hlt :
      (m : ℝ) < (countingJumpTime ν n).toReal).le

/-- A positive point `x > 0` carries nonzero `ν`-mass iff it equals a counting jump time of `ν`. -/
theorem good_singleton_ne_zero_iff {ν : Measure ℝ} (hν : GoodPoissonPath ν)
    {x : ℝ} (hx : 0 < x) :
    ν {x} ≠ 0 ↔ ∃ n : ℕ, (countingJumpTime ν n).toReal = x := by
  have happ := congrArg (fun μ : Measure ℝ ↦ μ {x})
    (restrict_Ioi_eq_sum_dirac_countingJumpTime hν.1 hν.2.2.1)
  rw [Measure.restrict_apply (measurableSet_singleton x),
    Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hx),
    Measure.sum_apply _ (measurableSet_singleton x)] at happ
  rw [happ]; constructor
  · intro hne
    by_contra hno; push Not at hno
    refine hne (tsum_eq_zero_iff.mpr fun n ↦ ?_)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (good_countingJumpTime_ne_top hν n) h),
      Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_notMem (by
        simp only [Set.mem_singleton_iff]; exact hno n)]
  · rintro ⟨n, rfl⟩ h0
    have h1 : (1 : ℝ≥0∞) ≤ ∑' k : ℕ, (if countingJumpTime ν k ≠ ∞ then
        Measure.dirac (countingJumpTime ν k).toReal else 0) {(countingJumpTime ν n).toReal} := by
      refine le_trans ?_ (le_tsum _ n); simp [good_countingJumpTime_ne_top hν n]
    exact zero_ne_one (le_zero_iff.mp (h1.trans_eq h0)).symm

/-- Agreement of `seqCountingProcess` on jump times of `ν` with `ν.real (Set.Ioc 0 t)`. -/
theorem good_seqCountingProcess_eq_measureReal {ν : Measure ℝ} (hν : GoodPoissonPath ν)
    (t : ℝ) :
    seqCountingProcess (fun n (_ : Unit) ↦ (countingJumpTime ν n).toReal) t () =
      ν.real (Set.Ioc 0 t) := by
  have hord := good_isOrderlyJumpSeq hν
  rcases le_or_gt t 0 with ht | ht
  · rw [seqCountingProcess_eq_epochCount hord t,
      (epochCount_eq_zero_iff hord t).mpr (ht.trans_lt (good_countingJumpTime_pos hν 0)),
      Nat.cast_zero, Set.Ioc_eq_empty (not_lt.mpr ht), measureReal_empty]
  · obtain ⟨k, _, hkr⟩ := orderly_count_nat hν.1 hν.2.2.1 ht.le
    rw [hkr, seqCountingProcess_eq_epochCount hord t]; congr 1
    obtain ⟨hle, hgt⟩ := (orderly_count_eq_iff hν.1 hν.2.2.1 k ht.le).mp hkr
    refine le_antisymm ((epochCount_le_iff_lt hord k t).mpr (by
      simpa [ENNReal.toReal_ofReal ht.le] using (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
        (good_countingJumpTime_ne_top hν k)).mpr hgt)) ?_
    cases k with
    | zero => exact Nat.zero_le _
    | succ j =>
      rw [add_one_le_epochCount_iff hord j t]
      simpa [ENNReal.toReal_ofReal ht.le] using (ENNReal.toReal_le_toReal
        (good_countingJumpTime_ne_top hν j) ENNReal.ofReal_ne_top).mpr (hle ⟨j, Nat.lt_succ_self j⟩)

private def P₀ : Measure PoissonPathSpace := ((volume : Measure ℝ).poissonLaw).comap Subtype.val
private lemma isProb_P₀ : IsProbabilityMeasure P₀ :=
  (comap_subtype_prob_and_apply ae_goodPoissonPath).1
private lemma map_val_P₀ : P₀.map Subtype.val = (volume : Measure ℝ).poissonLaw := by
  ext s hs; rw [Measure.map_apply measurable_subtype_coe hs]
  exact (comap_subtype_prob_and_apply ae_goodPoissonPath).2 s hs

private lemma ae_disjoint_jumpTimes_prod :
    ∀ᵐ p ∂(P₀.prod P₀), ∀ n₁ n₂ : ℕ,
      (countingJumpTime p.1.1 n₁).toReal ≠ (countingJumpTime p.2.1 n₂).toReal := by
  let : IsProbabilityMeasure P₀ := isProb_P₀
  have hmeas_disj : MeasurableSet {p : PoissonPathSpace × PoissonPathSpace |
      ∀ n₁ n₂ : ℕ, (countingJumpTime p.1.1 n₁).toReal ≠ (countingJumpTime p.2.1 n₂).toReal} := by
    have heq_s : {p : PoissonPathSpace × PoissonPathSpace |
        ∀ n₁ n₂ : ℕ, (countingJumpTime p.1.1 n₁).toReal ≠ (countingJumpTime p.2.1 n₂).toReal} =
        ⋂ n₁ : ℕ, ⋂ n₂ : ℕ, {p : PoissonPathSpace × PoissonPathSpace |
          (countingJumpTime p.1.1 n₁).toReal = (countingJumpTime p.2.1 n₂).toReal}ᶜ := by
      ext p; simp
    rw [heq_s]; exact MeasurableSet.iInter fun n₁ ↦ MeasurableSet.iInter fun n₂ ↦
      (measurableSet_eq_fun (ENNReal.measurable_toReal.comp ((measurable_countingJumpTime n₁).comp
        (measurable_subtype_coe.comp measurable_fst)))
        (ENNReal.measurable_toReal.comp ((measurable_countingJumpTime n₂).comp
          (measurable_subtype_coe.comp measurable_snd)))).compl
  rw [Measure.ae_prod_iff_ae_ae hmeas_disj]; refine ae_of_all P₀ fun ω₁ ↦ ?_
  let S : Set ℝ := Set.range (fun n₁ : ℕ ↦ (countingJumpTime ω₁.1 n₁).toReal)
  have hS_cnt : S.Countable := Set.countable_range _
  have hvol_S : (volume : Measure ℝ) S = 0 := hS_cnt.measure_zero volume
  have hprm0 : TauCeti.Probability.IsPoissonRandomMeasure P₀ Subtype.val volume :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)).of_identDistrib
      measurable_subtype_coe
      ⟨measurable_id.aemeasurable, measurable_subtype_coe.aemeasurable, by simp [map_val_P₀]⟩
  have hmap_eq :=
    (hprm0.hasLaw hS_cnt.measurableSet (by rw [hvol_S]; exact ENNReal.zero_lt_top)).map_eq
  rw [hvol_S, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
    Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero] at hmap_eq
  have hmeas_S : Measurable (fun ω₂ : PoissonPathSpace ↦ ω₂.1 S) :=
    (Measure.measurable_coe hS_cnt.measurableSet).comp measurable_subtype_coe
  have hae_zero : ∀ᵐ ω₂ ∂P₀, ω₂.1 S = 0 := ae_iff.mpr (by
    rw [show {ω₂ : PoissonPathSpace | ¬ ω₂.1 S = 0} =
        (fun ω₂ : PoissonPathSpace ↦ ω₂.1 S) ⁻¹' {(0 : ℝ≥0∞)}ᶜ from rfl,
      ← Measure.map_apply hmeas_S (measurableSet_singleton 0).compl, hmap_eq]; simp)
  filter_upwards [hae_zero] with ω₂ hω₂ n₁ n₂ heq
  have hne : ω₂.1 {(countingJumpTime ω₂.1 n₂).toReal} ≠ 0 :=
    (good_singleton_ne_zero_iff ω₂.2 (good_countingJumpTime_pos ω₂.2 n₂)).mpr ⟨n₂, rfl⟩
  exact hne (le_zero_iff.mp
    ((measure_mono (Set.singleton_subset_iff.mpr (Set.mem_range.mpr ⟨n₁, heq⟩))).trans_eq hω₂))

/-- Canonical sample space of pairs of regular Poisson sample measures with pairwise disjoint jump
times on `(0, ∞)`. -/
abbrev DuopolyOmega : Type :=
  {p : PoissonPathSpace × PoissonPathSpace //
    ∀ n₁ n₂ : ℕ, (countingJumpTime p.1.1 n₁).toReal ≠ (countingJumpTime p.2.1 n₂).toReal}

/-- Canonical product probability measure on `DuopolyOmega` induced by two independent unit-rate
Poisson random measures on `(0, ∞)`. -/
def duopolyMeasure : Measure DuopolyOmega :=
  (let _ : IsProbabilityMeasure P₀ := isProb_P₀; P₀.prod P₀).comap Subtype.val

/-- Probability-measure instance proof for `duopolyMeasure`. -/
theorem isProb_duopolyMeasure : IsProbabilityMeasure duopolyMeasure :=
  let _ : IsProbabilityMeasure P₀ := isProb_P₀
  (comap_subtype_prob_and_apply ae_disjoint_jumpTimes_prod).1

private lemma duopolyMeasure_preimage (u : Set (PoissonPathSpace × PoissonPathSpace))
    (hu : MeasurableSet u) :
    duopolyMeasure (Subtype.val ⁻¹' u) =
      (let _ : IsProbabilityMeasure P₀ := isProb_P₀; P₀.prod P₀) u :=
  let _ : IsProbabilityMeasure P₀ := isProb_P₀
  (comap_subtype_prob_and_apply ae_disjoint_jumpTimes_prod).2 u hu

/-- First Poisson channel counting measure (buy arrivals) on `DuopolyOmega`. -/
def M₁ (ω : DuopolyOmega) : Measure ℝ := ω.1.1.1

/-- Second Poisson channel counting measure (sell arrivals) on `DuopolyOmega`. -/
def M₂ (ω : DuopolyOmega) : Measure ℝ := ω.1.2.1

/-- Regularity of `M₁ ω` for every `ω : DuopolyOmega`. -/
theorem good_M₁ (ω : DuopolyOmega) : GoodPoissonPath (M₁ ω) := ω.1.1.2

/-- Regularity of `M₂ ω` for every `ω : DuopolyOmega`. -/
theorem good_M₂ (ω : DuopolyOmega) : GoodPoissonPath (M₂ ω) := ω.1.2.2

/-- Pairwise disjointness of jump times between `M₁ ω` and `M₂ ω`. -/
theorem disjoint_jumpTimes_M₁_M₂ (ω : DuopolyOmega) (n₁ n₂ : ℕ) :
    (countingJumpTime (M₁ ω) n₁).toReal ≠ (countingJumpTime (M₂ ω) n₂).toReal := ω.2 n₁ n₂

/-- Measurability of `M₁`. -/
theorem measurable_M₁ : Measurable M₁ :=
  measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)

/-- Measurability of `M₂`. -/
theorem measurable_M₂ : Measurable M₂ :=
  measurable_subtype_coe.comp (measurable_snd.comp measurable_subtype_coe)

private def ℱ₁ : Filtration ℝ (inferInstance : MeasurableSpace DuopolyOmega) :=
  poissonRestrictionFiltration M₁
private def ℱ₂ : Filtration ℝ (inferInstance : MeasurableSpace DuopolyOmega) :=
  poissonRestrictionFiltration M₂

/-- Joint natural restriction filtration `ℱ₁ ⊔ ℱ₂` generated by `M₁` and `M₂` on `DuopolyOmega`. -/
def duopolyFiltration : Filtration ℝ (inferInstance : MeasurableSpace DuopolyOmega) :=
  ℱ₁ ⊔ ℱ₂

private lemma indep_joint_filtration_and_stochasticIntensity :
    IsStochasticIntensity duopolyFiltration duopolyMeasure
      (fun t ω ↦ (M₁ ω).real (Set.Ioc 0 t)) (fun _ _ ↦ 1) ∧
    IsStochasticIntensity duopolyFiltration duopolyMeasure
      (fun t ω ↦ (M₂ ω).real (Set.Ioc 0 t)) (fun _ _ ↦ 1) := by
  let : IsProbabilityMeasure P₀ := isProb_P₀
  let : IsProbabilityMeasure duopolyMeasure := isProb_duopolyMeasure
  have hbase := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  have hprm0 : TauCeti.Probability.IsPoissonRandomMeasure P₀ Subtype.val volume :=
    hbase.of_identDistrib measurable_subtype_coe
      ⟨measurable_id.aemeasurable, measurable_subtype_coe.aemeasurable, by simp [map_val_P₀]⟩
  have hmk (coord : Bool) : IsStochasticIntensity duopolyFiltration duopolyMeasure
      (fun t ω ↦ (if coord then M₂ ω else M₁ ω).real (Set.Ioc 0 t)) (fun _ _ ↦ 1) := by
    let Mc : DuopolyOmega → Measure ℝ := fun ω ↦ if coord then M₂ ω else M₁ ω
    have hMc : Measurable Mc := by cases coord; exacts [measurable_M₁, measurable_M₂]
    have hmap : duopolyMeasure.map Mc = (volume : Measure ℝ).poissonLaw := by
      ext s hs; rw [Measure.map_apply hMc hs]
      cases coord
      · rw [show Mc ⁻¹' s = Subtype.val ⁻¹' ((Subtype.val ⁻¹' s) ×ˢ Set.univ) by ext; simp [Mc, M₁],
          duopolyMeasure_preimage _ ((measurable_subtype_coe hs).prod MeasurableSet.univ),
          Measure.prod_prod, measure_univ, mul_one, ← Measure.map_apply measurable_subtype_coe hs,
          map_val_P₀]
      · rw [show Mc ⁻¹' s = Subtype.val ⁻¹' (Set.univ ×ˢ (Subtype.val ⁻¹' s)) by ext; simp [Mc, M₂],
          duopolyMeasure_preimage _ (MeasurableSet.univ.prod (measurable_subtype_coe hs)),
          Measure.prod_prod, measure_univ, one_mul, ← Measure.map_apply measurable_subtype_coe hs,
          map_val_P₀]
    have hprm : TauCeti.Probability.IsPoissonRandomMeasure duopolyMeasure Mc volume :=
      hbase.of_identDistrib hMc ⟨measurable_id.aemeasurable, hMc.aemeasurable, by simp [hmap]⟩
    have hmart : Martingale (fun t ω ↦ (Mc ω).real (Set.Ioc 0 t) - volume.real (Set.Ioc 0 t))
        duopolyFiltration duopolyMeasure := by
      refine hprm.martingale_measureReal_Ioc_sub (fun _ _ ↦ measure_Ioc_lt_top)
        (fun t ↦ ?_) fun s t _ _ ↦ ?_
      · cases coord
        · exact (adapted_measureReal_Ioc_poissonRestrictionFiltration measurable_M₁ t).mono
            (le_sup_left : ℱ₁ t ≤ duopolyFiltration t) le_rfl
        · exact (adapted_measureReal_Ioc_poissonRestrictionFiltration measurable_M₂ t).mono
            (le_sup_right : ℱ₂ t ≤ duopolyFiltration t) le_rfl
      · change Indep (MeasurableSpace.comap (fun ω : DuopolyOmega ↦ (Mc ω).restrict (Set.Ioc s t))
          inferInstance) (ℱ₁ s ⊔ ℱ₂ s) duopolyMeasure
        rw [show ℱ₁ s = _ from poissonRestrictionFiltration_apply_of_measurable measurable_M₁ s,
          show ℱ₂ s = _ from poissonRestrictionFiltration_apply_of_measurable measurable_M₂ s]
        let f₁ : PoissonPathSpace → Measure ℝ := fun x ↦ x.1.restrict (Set.Ioc 0 s)
        let g : PoissonPathSpace → Measure ℝ := fun x ↦ x.1.restrict (Set.Ioc s t)
        have hf : Measurable f₁ := (Measure.measurable_restrict measurableSet_Ioc).comp
          measurable_subtype_coe
        have hg : Measurable g := (Measure.measurable_restrict measurableSet_Ioc).comp
          measurable_subtype_coe
        have hind : IndepFun g f₁ P₀ := hprm0.indepFun_restrict measurableSet_Ioc measurableSet_Ioc
          (Set.Ioc_disjoint_Ioc_of_le le_rfl).symm
        let m₀ : MeasurableSpace DuopolyOmega := inferInstance
        let mA := MeasurableSpace.comap (fun ω : DuopolyOmega ↦ f₁ ω.1.1) inferInstance
        let mB := MeasurableSpace.comap (fun ω : DuopolyOmega ↦ f₁ ω.1.2) inferInstance
        let Gfun : DuopolyOmega → Measure ℝ := fun ω ↦ (Mc ω).restrict (Set.Ioc s t)
        let mG := MeasurableSpace.comap Gfun inferInstance
        have hmA_le : mA ≤ m₀ := (hf.comp (measurable_fst.comp measurable_subtype_coe)).comap_le
        have hmB_le : mB ≤ m₀ := (hf.comp (measurable_snd.comp measurable_subtype_coe)).comap_le
        have hmG_le : mG ≤ m₀ := ((Measure.measurable_restrict measurableSet_Ioc).comp hMc).comap_le
        let pAB : Set (Set DuopolyOmega) :=
          {S | ∃ A B, MeasurableSet[mA] A ∧ MeasurableSet[mB] B ∧ S = A ∩ B}
        have hpAB_pi : IsPiSystem pAB := by
          rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
          exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, @MeasurableSet.inter _ mA _ _ hA₁ hA₂,
            @MeasurableSet.inter _ mB _ _ hB₁ hB₂, by ext x; simp; tauto⟩
        have hpAB_gen : mA ⊔ mB = MeasurableSpace.generateFrom pAB :=
          le_antisymm (sup_le ((@MeasurableSpace.generateFrom_measurableSet DuopolyOmega mA) ▸
            MeasurableSpace.generateFrom_mono fun A hA ↦ ⟨A, Set.univ, hA,
              @MeasurableSet.univ _ mB, (Set.inter_univ A).symm⟩)
            ((@MeasurableSpace.generateFrom_measurableSet DuopolyOmega mB) ▸
              MeasurableSpace.generateFrom_mono fun B hB ↦ ⟨Set.univ, B,
                @MeasurableSet.univ _ mA, hB, (Set.univ_inter B).symm⟩))
            (MeasurableSpace.generateFrom_le fun _ ⟨A, B, hA, hB, hEq⟩ ↦ hEq ▸
              @MeasurableSet.inter _ (mA ⊔ mB) _ _
                ((le_sup_left : mA ≤ mA ⊔ mB) A hA) ((le_sup_right : mB ≤ mA ⊔ mB) B hB))
        refine IndepSets.indep hmG_le (sup_le hmA_le hmB_le)
          MeasurableSpace.isPiSystem_measurableSet hpAB_pi
          (@MeasurableSpace.generateFrom_measurableSet DuopolyOmega mG).symm hpAB_gen ?_
        intro E S hE hS; rw [Set.mem_ofPred_eq] at hE hS
        obtain ⟨UG, hUG, rfl⟩ := hE; obtain ⟨_, _, ⟨UA, hUA, rfl⟩, ⟨UB, hUB, rfl⟩, rfl⟩ := hS
        have hAB : duopolyMeasure ((fun ω : DuopolyOmega ↦ f₁ ω.1.1) ⁻¹' UA ∩
            (fun ω : DuopolyOmega ↦ f₁ ω.1.2) ⁻¹' UB) = P₀ (f₁ ⁻¹' UA) * P₀ (f₁ ⁻¹' UB) := by
          rw [show (fun ω : DuopolyOmega ↦ f₁ ω.1.1) ⁻¹' UA ∩
              (fun ω : DuopolyOmega ↦ f₁ ω.1.2) ⁻¹' UB =
              Subtype.val ⁻¹' ((f₁ ⁻¹' UA) ×ˢ (f₁ ⁻¹' UB)) by ext ω; simp,
            duopolyMeasure_preimage _ ((hf hUA).prod (hf hUB)), Measure.prod_prod]
        refine Filter.Eventually.of_forall fun _ ↦ ?_; simp only [Kernel.const_apply]
        cases coord
        · rw [show Gfun ⁻¹' UG ∩ ((fun ω : DuopolyOmega ↦ f₁ ω.1.1) ⁻¹' UA ∩
              (fun ω : DuopolyOmega ↦ f₁ ω.1.2) ⁻¹' UB) = Subtype.val ⁻¹'
              ((g ⁻¹' UG ∩ f₁ ⁻¹' UA) ×ˢ (f₁ ⁻¹' UB)) by ext ω; simp [Gfun, Mc, M₁, g]; tauto,
            show Gfun ⁻¹' UG = Subtype.val ⁻¹' ((g ⁻¹' UG) ×ˢ Set.univ) by
              ext ω; simp [Gfun, Mc, M₁, g],
            duopolyMeasure_preimage _ (((hg hUG).inter (hf hUA)).prod (hf hUB)),
            duopolyMeasure_preimage _ ((hg hUG).prod MeasurableSet.univ),
            Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
            hind.measure_inter_preimage_eq_mul _ _ hUG hUA, hAB, mul_assoc]
        · rw [show Gfun ⁻¹' UG ∩ ((fun ω : DuopolyOmega ↦ f₁ ω.1.1) ⁻¹' UA ∩
              (fun ω : DuopolyOmega ↦ f₁ ω.1.2) ⁻¹' UB) = Subtype.val ⁻¹'
              ((f₁ ⁻¹' UA) ×ˢ (g ⁻¹' UG ∩ f₁ ⁻¹' UB)) by ext ω; simp [Gfun, Mc, M₂, g]; tauto,
            show Gfun ⁻¹' UG = Subtype.val ⁻¹' (Set.univ ×ˢ (g ⁻¹' UG)) by
              ext ω; simp [Gfun, Mc, M₂, g],
            duopolyMeasure_preimage _ ((hf hUA).prod ((hg hUG).inter (hf hUB))),
            duopolyMeasure_preimage _ (MeasurableSet.univ.prod (hg hUG)),
            Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
            hind.measure_inter_preimage_eq_mul _ _ hUG hUB, hAB]; ring
    refine ⟨fun _ _ _ ↦ zero_le_one, fun _ _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne,
      fun t ↦ @measurable_const ℝ DuopolyOmega _ (duopolyFiltration t) _,
      fun _ ↦ integrable_const _,
      (show compensatedCount (fun t ω ↦ (Mc ω).real (Set.Ioc 0 t)) (fun _ _ ↦ 1) =
        fun t ω ↦ (Mc ω).real (Set.Ioc 0 t) - volume.real (Set.Ioc 0 t) by
          ext t ω; simp [compensatedCount_apply, integratedIntensity_apply]) ▸ hmart⟩
  exact ⟨hmk false, hmk true⟩

/-! ### 2. Superposition Measure, Raw Epochs, and Clipped Adaptedness -/

/-- Superposition counting measure `M₁ + M₂` of both Poisson arrival channels. -/
def Mtot (ω : DuopolyOmega) : Measure ℝ := M₁ ω + M₂ ω

/-- Regularity of the superposition counting measure `Mtot ω`. -/
theorem good_Mtot (ω : DuopolyOmega) : GoodPoissonPath (Mtot ω) := by
  have h1 := good_M₁ ω; have h2 := good_M₂ ω
  refine ⟨by rw [Mtot, Measure.restrict_add]; exact h1.1.add h2.1, fun x hx ↦ ?_,
    fun T hT ↦ ?_, fun n ↦ ?_⟩
  · change M₁ ω {x} + M₂ ω {x} ≤ 1
    by_cases h10 : M₁ ω {x} = 0
    · rw [h10, zero_add]; exact h2.2.1 x hx
    · have h20 : M₂ ω {x} = 0 := by
        by_contra h2ne
        obtain ⟨n₁, hn₁⟩ := (good_singleton_ne_zero_iff h1 hx).mp h10
        obtain ⟨n₂, hn₂⟩ := (good_singleton_ne_zero_iff h2 hx).mp h2ne
        exact disjoint_jumpTimes_M₁_M₂ ω n₁ n₂ (hn₁.trans hn₂.symm)
      rw [h20, add_zero]; exact h1.2.1 x hx
  · change M₁ ω (Set.Ioc 0 T) + M₂ ω (Set.Ioc 0 T) < ∞
    exact ENNReal.add_lt_top.mpr ⟨h1.2.2.1 T hT, h2.2.2.1 T hT⟩
  · obtain ⟨m, hm⟩ := h1.2.2.2 n
    exact ⟨m, hm.trans (le_self_add : M₁ ω (Set.Ioc 0 (m : ℝ)) ≤
      M₁ ω (Set.Ioc 0 (m : ℝ)) + M₂ ω (Set.Ioc 0 (m : ℝ)))⟩

/-- `k`-th superposition arrival epoch `(countingJumpTime (Mtot ω) k).toReal`. -/
def rawTime (k : ℕ) (ω : DuopolyOmega) : ℝ := (countingJumpTime (Mtot ω) k).toReal

/-- Channel indicator `true` iff the `k`-th superposition epoch comes from `M₂` (sell). -/
def rawIsSell (k : ℕ) (ω : DuopolyOmega) : Bool := decide (M₂ ω {rawTime k ω} ≠ 0)

/-- Orderliness of the superposition jump sequence `k ↦ rawTime k ω`. -/
theorem rawTime_isOrderly (ω : DuopolyOmega) : IsOrderlyJumpSeq (fun k ↦ rawTime k ω) :=
  good_isOrderlyJumpSeq (good_Mtot ω)

/-- Strict positivity of every superposition arrival epoch `rawTime k ω`. -/
theorem rawTime_pos (k : ℕ) (ω : DuopolyOmega) : 0 < rawTime k ω :=
  good_countingJumpTime_pos (good_Mtot ω) k

/-- Dichotomy: each superposition epoch `rawTime k ω` belongs either to `M₁` or to `M₂`. -/
theorem rawTime_channel_dichotomy (k : ℕ) (ω : DuopolyOmega) :
    (rawIsSell k ω = false → ∃ n₁, (countingJumpTime (M₁ ω) n₁).toReal = rawTime k ω) ∧
    (rawIsSell k ω = true → ∃ n₂, (countingJumpTime (M₂ ω) n₂).toReal = rawTime k ω) := by
  have htot_ne : Mtot ω {rawTime k ω} ≠ 0 :=
    (good_singleton_ne_zero_iff (good_Mtot ω) (rawTime_pos k ω)).mpr ⟨k, rfl⟩
  refine ⟨fun hf ↦ ?_, fun ht ↦ ?_⟩
  · have h20 : M₂ ω {rawTime k ω} = 0 := by simpa [rawIsSell] using hf
    have h1ne : M₁ ω {rawTime k ω} ≠ 0 := by
      intro h10; exact htot_ne (by rw [Mtot, add_apply, h10, h20, zero_add])
    exact (good_singleton_ne_zero_iff (good_M₁ ω) (rawTime_pos k ω)).mp h1ne
  · dsimp only [rawIsSell] at ht; rw [decide_eq_true_eq] at ht
    exact (good_singleton_ne_zero_iff (good_M₂ ω) (rawTime_pos k ω)).mp ht

/-- Every jump epoch of `M₁ ω` occurs at a unique superposition index `k` with `rawIsSell k ω =
false`. -/
theorem rawTime_hits_M₁ (ω : DuopolyOmega) (n₁ : ℕ) :
    ∃! k, rawTime k ω = (countingJumpTime (M₁ ω) n₁).toReal ∧ rawIsSell k ω = false := by
  have hpos := good_countingJumpTime_pos (good_M₁ ω) n₁
  have h1ne : M₁ ω {(countingJumpTime (M₁ ω) n₁).toReal} ≠ 0 :=
    (good_singleton_ne_zero_iff (good_M₁ ω) hpos).mpr ⟨n₁, rfl⟩
  have htot : Mtot ω {(countingJumpTime (M₁ ω) n₁).toReal} ≠ 0 := fun h0 ↦
    h1ne (le_zero_iff.mp ((le_self_add : M₁ ω _ ≤ M₁ ω _ + M₂ ω _).trans_eq h0))
  obtain ⟨k, hk⟩ := (good_singleton_ne_zero_iff (good_Mtot ω) hpos).mp htot
  have h20 : M₂ ω {rawTime k ω} = 0 := by
    by_contra h2ne
    obtain ⟨n₂, hn₂⟩ := (good_singleton_ne_zero_iff (good_M₂ ω) (rawTime_pos k ω)).mp h2ne
    exact disjoint_jumpTimes_M₁_M₂ ω n₁ n₂ (hk.symm.trans hn₂.symm)
  refine ⟨k, ⟨hk, by dsimp only [rawIsSell]; rw [decide_eq_false_iff_not, not_not]; exact h20⟩,
    fun j ⟨hj, _⟩ ↦ (rawTime_isOrderly ω).2.1.injective (hj.trans hk.symm)⟩

/-- Every jump epoch of `M₂ ω` occurs at a unique superposition index `k` with `rawIsSell k ω =
true`. -/
theorem rawTime_hits_M₂ (ω : DuopolyOmega) (n₂ : ℕ) :
    ∃! k, rawTime k ω = (countingJumpTime (M₂ ω) n₂).toReal ∧ rawIsSell k ω = true := by
  have hpos := good_countingJumpTime_pos (good_M₂ ω) n₂
  have h2ne : M₂ ω {(countingJumpTime (M₂ ω) n₂).toReal} ≠ 0 :=
    (good_singleton_ne_zero_iff (good_M₂ ω) hpos).mpr ⟨n₂, rfl⟩
  have htot : Mtot ω {(countingJumpTime (M₂ ω) n₂).toReal} ≠ 0 := fun h0 ↦
    h2ne (le_zero_iff.mp ((le_add_self : M₂ ω _ ≤ M₁ ω _ + M₂ ω _).trans_eq h0))
  obtain ⟨k, hk⟩ := (good_singleton_ne_zero_iff (good_Mtot ω) hpos).mp htot
  refine ⟨k, ⟨hk, ?_⟩, fun j ⟨hj, _⟩ ↦
    (rawTime_isOrderly ω).2.1.injective (hj.trans hk.symm)⟩
  dsimp only [rawIsSell]; rw [decide_eq_true_eq]; dsimp only [rawTime]; rw [hk]; exact h2ne

/-- Both buy and sell arrivals occur infinitely often along every `ω : DuopolyOmega`. -/
theorem rawIsSell_inf (ω : DuopolyOmega) :
    (∀ N, ∃ k ≥ N, rawIsSell k ω = false) ∧ (∀ N, ∃ k ≥ N, rawIsSell k ω = true) := by
  refine ⟨fun N ↦ ?_, fun N ↦ ?_⟩
  · obtain ⟨n₁, hn₁⟩ :=
      Filter.tendsto_atTop_atTop.mp (good_isOrderlyJumpSeq (good_M₁ ω)).2.2 (rawTime N ω)
    obtain ⟨k, ⟨hk, hkf⟩, _⟩ := rawTime_hits_M₁ ω n₁
    exact ⟨k, (rawTime_isOrderly ω).2.1.le_iff_le.mp ((hn₁ n₁ le_rfl).trans_eq hk.symm), hkf⟩
  · obtain ⟨n₂, hn₂⟩ :=
      Filter.tendsto_atTop_atTop.mp (good_isOrderlyJumpSeq (good_M₂ ω)).2.2 (rawTime N ω)
    obtain ⟨k, ⟨hk, hkt⟩, _⟩ := rawTime_hits_M₂ ω n₂
    exact ⟨k, (rawTime_isOrderly ω).2.1.le_iff_le.mp ((hn₂ n₂ le_rfl).trans_eq hk.symm), hkt⟩

private lemma measurable_measure_add {α : Type*} {m : MeasurableSpace α} {f g : α → Measure ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun x ↦ f x + g x) := by
  let : MeasurableSpace α := m
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  exact ((Measure.measurable_coe hs).comp hf).add ((Measure.measurable_coe hs).comp hg)

/-- Equivalence between finite clipped jump times on `(0, t]` and `≤ t` for `GoodPoissonPath`. -/
theorem countingJumpTime_restrict_Ioc_eq {ν : Measure ℝ} (hν : GoodPoissonPath ν)
    (t : ℝ) (k : ℕ) :
    (countingJumpTime (ν.restrict (Set.Ioc 0 t)) k ≠ ∞ ↔ (countingJumpTime ν k).toReal ≤ t) ∧
    ((countingJumpTime ν k).toReal ≤ t →
      countingJumpTime (ν.restrict (Set.Ioc 0 t)) k = countingJumpTime ν k) := by
  have hfin := hν.2.2.1
  have hfinR : ∀ T ≥ 0, (ν.restrict (Set.Ioc 0 t)) (Set.Ioc 0 T) < ∞ :=
    fun T hT ↦ (Measure.restrict_apply_le _ _).trans_lt (hfin T hT)
  have heq (hle : (countingJumpTime ν k).toReal ≤ t) :
      countingJumpTime (ν.restrict (Set.Ioc 0 t)) k = countingJumpTime ν k := by
    have hpos := good_countingJumpTime_pos hν k
    refine le_antisymm ?_ ?_
    · rw [← ENNReal.ofReal_toReal (good_countingJumpTime_ne_top hν k)]
      refine (countingJumpTime_le_ofReal_iff hfinR k hpos.le).mpr ?_
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right hle)]
      exact (countingJumpTime_le_ofReal_iff hfin k hpos.le).mp
        (by rw [ENNReal.ofReal_toReal (good_countingJumpTime_ne_top hν k)])
    · refine le_of_forall_lt fun c hc ↦ ?_
      have hc_ne : c ≠ ∞ := ne_top_of_lt (hc.trans_le le_top)
      by_contra hnot; push Not at hnot
      have h1 : countingJumpTime (ν.restrict (Set.Ioc 0 t)) k ≤ ENNReal.ofReal c.toReal := by
        rwa [ENNReal.ofReal_toReal hc_ne]
      have h2 := (countingJumpTime_le_ofReal_iff hfinR k ENNReal.toReal_nonneg).mp h1
      have h3 := (countingJumpTime_le_ofReal_iff hfin k ENNReal.toReal_nonneg).mpr
        (h2.trans (Measure.restrict_apply_le _ _))
      rw [ENNReal.ofReal_toReal hc_ne] at h3; exact not_lt.mpr h3 hc
  refine ⟨⟨fun hne ↦ ?_, fun hle ↦ (heq hle).symm ▸ good_countingJumpTime_ne_top hν k⟩, heq⟩
  by_contra hgt; push Not at hgt
  obtain ⟨m, hm⟩ := exists_nat_ge (countingJumpTime (ν.restrict (Set.Ioc 0 t)) k).toReal
  have hRm : (k + 1 : ℝ≥0∞) ≤ (ν.restrict (Set.Ioc 0 t)) (Set.Ioc 0 (m : ℝ)) :=
    (countingJumpTime_le_ofReal_iff hfinR k (Nat.cast_nonneg m)).mp
      ((ENNReal.ofReal_toReal hne) ▸ ENNReal.ofReal_le_ofReal hm)
  rw [Measure.restrict_apply measurableSet_Ioc] at hRm
  rcases lt_or_ge t 0 with ht | ht
  · rw [Set.Ioc_eq_empty (not_lt.mpr ht.le), Set.inter_empty, measure_empty] at hRm
    exact absurd hRm (by simp)
  · have hMle := (countingJumpTime_le_ofReal_iff hfin k ht).mpr
      (hRm.trans (measure_mono Set.inter_subset_right))
    have := (ENNReal.toReal_le_toReal (good_countingJumpTime_ne_top hν k)
      ENNReal.ofReal_ne_top).mpr hMle
    rw [ENNReal.toReal_ofReal ht] at this; exact not_le.mpr hgt this

/-- Clipped channel indicator at horizon `t` for the `k`-th superposition jump. -/
def clipSell (t : ℝ) (k : ℕ) (ω : DuopolyOmega) : Bool :=
  decide (((M₂ ω).restrict (Set.Ioc 0 t))
    {(countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k).toReal} ≠ 0)

private lemma measurable_restrict_M₁ (t : ℝ) :
    Measurable[duopolyFiltration t] (fun ω : DuopolyOmega ↦ (M₁ ω).restrict (Set.Ioc 0 t)) := by
  refine Measurable.mono ?_ (le_sup_left : ℱ₁ t ≤ duopolyFiltration t) le_rfl
  rw [show ℱ₁ t = _ from poissonRestrictionFiltration_apply_of_measurable measurable_M₁ t]
  exact comap_measurable _

private lemma measurable_restrict_M₂ (t : ℝ) :
    Measurable[duopolyFiltration t] (fun ω : DuopolyOmega ↦ (M₂ ω).restrict (Set.Ioc 0 t)) := by
  refine Measurable.mono ?_ (le_sup_right : ℱ₂ t ≤ duopolyFiltration t) le_rfl
  rw [show ℱ₂ t = _ from poissonRestrictionFiltration_apply_of_measurable measurable_M₂ t]
  exact comap_measurable _

private lemma measurable_restrict_Mtot (t : ℝ) :
    Measurable[duopolyFiltration t] (fun ω : DuopolyOmega ↦ (Mtot ω).restrict (Set.Ioc 0 t)) := by
  have heq : (fun ω : DuopolyOmega ↦ (Mtot ω).restrict (Set.Ioc 0 t)) =
      fun ω ↦ (M₁ ω).restrict (Set.Ioc 0 t) + (M₂ ω).restrict (Set.Ioc 0 t) := by
    ext1 ω; exact Measure.restrict_add (M₁ ω) (M₂ ω) (Set.Ioc 0 t)
  rw [heq]; exact measurable_measure_add (measurable_restrict_M₁ t) (measurable_restrict_M₂ t)

/-- `duopolyFiltration t`-measurability of `ω ↦ countingJumpTime ((Mtot ω).restrict (Ioc 0 t)) k`.
-/
theorem measurable_countingJumpTime_restrict_Mtot (t : ℝ) (k : ℕ) :
    Measurable[duopolyFiltration t]
      (fun ω ↦ countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k) :=
  let : MeasurableSpace DuopolyOmega := duopolyFiltration t
  (measurable_countingJumpTime k).comp (measurable_restrict_Mtot t)

/-- Equivalence between finite clipped superposition jump time and `rawTime k ω ≤ t`. -/
theorem countingJumpTime_restrict_Mtot_ne_top_iff (t : ℝ) (k : ℕ) (ω : DuopolyOmega) :
    countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k ≠ ∞ ↔ rawTime k ω ≤ t :=
  (countingJumpTime_restrict_Ioc_eq (good_Mtot ω) t k).1

/-- Equivalence for strict upper bound `rawTime k ω < t` via clipped superposition jump time. -/
theorem countingJumpTime_restrict_Mtot_lt_iff (t : ℝ) (j : ℕ) (ω : DuopolyOmega) :
    (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) j ≠ ∞ ∧
      (countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) j).toReal < t) ↔
      rawTime j ω < t := by
  constructor
  · rintro ⟨hne, hlt'⟩
    have hle := (countingJumpTime_restrict_Ioc_eq (good_Mtot ω) t j).1.mp hne
    rwa [(countingJumpTime_restrict_Ioc_eq (good_Mtot ω) t j).2 hle] at hlt'
  · intro hlt'
    have hle := hlt'.le
    have heq := (countingJumpTime_restrict_Ioc_eq (good_Mtot ω) t j).2 hle
    exact ⟨(countingJumpTime_restrict_Ioc_eq (good_Mtot ω) t j).1.mpr hle, heq ▸ hlt'⟩

/-- `duopolyFiltration t`-measurability of the clipped channel indicator `clipSell t k`. -/
theorem measurable_clipSell (t : ℝ) (k : ℕ) :
    Measurable[duopolyFiltration t] (clipSell t k) := by
  let : MeasurableSpace DuopolyOmega := duopolyFiltration t
  have hTk := measurable_countingJumpTime_restrict_Mtot t k
  have hiff (ω : DuopolyOmega) :
      ((M₂ ω).restrict (Set.Ioc 0 t))
        {(countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k).toReal} ≠ 0 ↔
      ∃ m : ℕ, countingJumpTime ((M₂ ω).restrict (Set.Ioc 0 t)) m ≠ ∞ ∧
        countingJumpTime ((M₂ ω).restrict (Set.Ioc 0 t)) m =
          countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k := by
    by_cases hle : rawTime k ω ≤ t
    · have hTeq := (countingJumpTime_restrict_Ioc_eq (good_Mtot ω) t k).2 hle
      have hsub : {(countingJumpTime (Mtot ω) k).toReal} ⊆ Set.Ioc 0 t :=
        Set.singleton_subset_iff.mpr ⟨rawTime_pos k ω, hle⟩
      rw [hTeq, Measure.restrict_apply (measurableSet_singleton _),
        Set.inter_eq_self_of_subset_left hsub]
      constructor
      · intro hne
        obtain ⟨m, hm⟩ := (good_singleton_ne_zero_iff (good_M₂ ω) (rawTime_pos k ω)).mp hne
        dsimp only [rawTime] at hm
        have hmle : (countingJumpTime (M₂ ω) m).toReal ≤ t := hm.le.trans hle
        have hmeq := (countingJumpTime_restrict_Ioc_eq (good_M₂ ω) t m).2 hmle
        refine ⟨m, hmeq ▸ good_countingJumpTime_ne_top (good_M₂ ω) m, hmeq.trans ?_⟩
        rw [← ENNReal.ofReal_toReal (good_countingJumpTime_ne_top (good_M₂ ω) m),
          ← ENNReal.ofReal_toReal (good_countingJumpTime_ne_top (good_Mtot ω) k), hm]
      · rintro ⟨m, hmne, hmeq⟩
        have hmle := (countingJumpTime_restrict_Ioc_eq (good_M₂ ω) t m).1.mp hmne
        rw [(countingJumpTime_restrict_Ioc_eq (good_M₂ ω) t m).2 hmle] at hmeq
        exact (good_singleton_ne_zero_iff (good_M₂ ω) (rawTime_pos k ω)).mpr
          ⟨m, congrArg ENNReal.toReal hmeq⟩
    · have hTinf : countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k = ∞ :=
        not_ne_iff.mp fun hne ↦ hle ((countingJumpTime_restrict_Ioc_eq (good_Mtot ω) t k).1.mp hne)
      rw [hTinf, ENNReal.toReal_top, Measure.restrict_apply (measurableSet_singleton 0),
        show ({0} : Set ℝ) ∩ Set.Ioc 0 t = ∅ by ext x; simp, measure_empty]
      simp
  let S : Set DuopolyOmega := {ω | ((M₂ ω).restrict (Set.Ioc 0 t))
    {(countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k).toReal} ≠ 0}
  have hset : S = ⋃ m : ℕ, ({ω | countingJumpTime ((M₂ ω).restrict (Set.Ioc 0 t)) m ≠ ∞} ∩
      {ω | countingJumpTime ((M₂ ω).restrict (Set.Ioc 0 t)) m =
        countingJumpTime ((Mtot ω).restrict (Set.Ioc 0 t)) k}) := by
    ext ω; exact (hiff ω).trans (by simp)
  have hset_meas : MeasurableSet S := by
    rw [hset]
    exact MeasurableSet.iUnion fun m ↦
      ((measurableSet_eq_fun ((measurable_countingJumpTime m).comp (measurable_restrict_M₂ t))
        measurable_const).compl).inter
        (measurableSet_eq_fun ((measurable_countingJumpTime m).comp (measurable_restrict_M₂ t)) hTk)
  refine measurable_to_countable' fun b ↦ ?_
  cases b
  · have hpre : clipSell t k ⁻¹' {false} = Sᶜ := by
      ext ω; exact decide_eq_false_iff_not
    rw [hpre]; exact hset_meas.compl
  · have hpre : clipSell t k ⁻¹' {true} = S := by
      ext ω; exact decide_eq_true_iff
    rw [hpre]; exact hset_meas

/-- Agreement of `clipSell t k ω` with `rawIsSell k ω` whenever `rawTime k ω ≤ t`. -/
theorem clipSell_eq_of_le {t : ℝ} {k : ℕ} {ω : DuopolyOmega} (hle : rawTime k ω ≤ t) :
    clipSell t k ω = rawIsSell k ω := by
  have hTeq := (countingJumpTime_restrict_Ioc_eq (good_Mtot ω) t k).2 hle
  have hsub : {(countingJumpTime (Mtot ω) k).toReal} ⊆ Set.Ioc 0 t :=
    Set.singleton_subset_iff.mpr ⟨rawTime_pos k ω, hle⟩
  dsimp only [clipSell, rawIsSell]
  rw [hTeq, Measure.restrict_apply (measurableSet_singleton _),
    Set.inter_eq_self_of_subset_left hsub]; rfl

private lemma isAdaptedStoppingSeq_of_measure (M : DuopolyOmega → Measure ℝ)
    (hgood : ∀ ω, GoodPoissonPath (M ω))
    (hMR : ∀ t, Measurable[duopolyFiltration t] (fun ω ↦ (M ω).restrict (Set.Ioc 0 t))) :
    IsAdaptedStoppingSeq duopolyFiltration (fun n ω ↦ (countingJumpTime (M ω) n).toReal) := by
  intro n t
  have hset : {ω : DuopolyOmega | (countingJumpTime (M ω) n).toReal ≤ t} =
      (fun ω ↦ countingJumpTime ((M ω).restrict (Set.Ioc 0 t)) n) ⁻¹' {∞}ᶜ := by
    ext ω; exact (countingJumpTime_restrict_Ioc_eq (hgood ω) t n).1.symm
  rw [hset]
  let : MeasurableSpace DuopolyOmega := duopolyFiltration t
  exact ((measurable_countingJumpTime n).comp (hMR t)) (measurableSet_singleton ∞).compl

/-- Adapted stopping-time property for the jump epochs of `M₁`. -/
theorem isAdaptedStoppingSeq_M₁ :
    IsAdaptedStoppingSeq duopolyFiltration (fun n ω ↦ (countingJumpTime (M₁ ω) n).toReal) :=
  isAdaptedStoppingSeq_of_measure M₁ good_M₁ measurable_restrict_M₁

/-- Adapted stopping-time property for the jump epochs of `M₂`. -/
theorem isAdaptedStoppingSeq_M₂ :
    IsAdaptedStoppingSeq duopolyFiltration (fun n ω ↦ (countingJumpTime (M₂ ω) n).toReal) :=
  isAdaptedStoppingSeq_of_measure M₂ good_M₂ measurable_restrict_M₂

/-- Unit stochastic intensity for the sequential counting process of `M₁` under
`duopolyFiltration`. -/
theorem isStochasticIntensity_M₁ :
    IsStochasticIntensity duopolyFiltration duopolyMeasure
      (seqCountingProcess (fun n ω ↦ (countingJumpTime (M₁ ω) n).toReal)) (fun _ _ ↦ 1) := by
  have heq : seqCountingProcess (fun n ω ↦ (countingJumpTime (M₁ ω) n).toReal) =
      fun t ω ↦ (M₁ ω).real (Set.Ioc 0 t) := by
    ext t ω; exact good_seqCountingProcess_eq_measureReal (good_M₁ ω) t
  rw [heq]; exact indep_joint_filtration_and_stochasticIntensity.1

/-- Unit stochastic intensity for the sequential counting process of `M₂` under
`duopolyFiltration`. -/
theorem isStochasticIntensity_M₂ :
    IsStochasticIntensity duopolyFiltration duopolyMeasure
      (seqCountingProcess (fun n ω ↦ (countingJumpTime (M₂ ω) n).toReal)) (fun _ _ ↦ 1) := by
  have heq : seqCountingProcess (fun n ω ↦ (countingJumpTime (M₂ ω) n).toReal) =
      fun t ω ↦ (M₂ ω).real (Set.Ioc 0 t) := by
    ext t ω; exact good_seqCountingProcess_eq_measureReal (good_M₂ ω) t
  rw [heq]; exact indep_joint_filtration_and_stochasticIntensity.2

/-! ### 3. Stochastic Intensity Inheritance for Thinned Jump Integrals -/

private lemma integrable_finset_sum_on {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun u ↦ ∑ i ∈ s, f i u) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_on {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ u, (∑ i ∈ s, f i u) ∂μ = ∑ i ∈ s, ∫ u, f i u ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_on s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Any orderly adapted counting process `τ₂` obtained by thinning a unit-rate Poisson counting
process `τ₁` by an adapted `[0, 1]`-valued left-continuous factor `H` has stochastic intensity
`H` with respect to `(duopolyFiltration, duopolyMeasure)`. -/
theorem isStochasticIntensity_of_jumpIntegralOn {τ₁ τ₂ : ℕ → DuopolyOmega → ℝ}
    {H : ℝ → DuopolyOmega → ℝ}
    (hτ₁_adap : IsAdaptedStoppingSeq duopolyFiltration τ₁)
    (hτ₁_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ₁ n ω))
    (hr₁ : IsStochasticIntensity duopolyFiltration duopolyMeasure (seqCountingProcess τ₁)
      (fun _ _ ↦ 1))
    (hτ₂_adap : IsAdaptedStoppingSeq duopolyFiltration τ₂)
    (hτ₂_ord : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ₂ n ω))
    (hH_adap : Adapted duopolyFiltration H) (hH_nn : ∀ u ω, 0 ≤ H u ω)
    (hH_le1 : ∀ u ω, H u ω ≤ 1)
    (hH_lc : ∀ ω, ∀ u > 0, ContinuousWithinAt (fun s' ↦ H s' ω) (Set.Iic u) u)
    (hN_eq : ∀ t ≥ 0, ∀ ω, seqCountingProcess τ₂ t ω = jumpIntegralOn τ₁ H 0 t ω)
    (hN_nonpos : ∀ t ≤ 0, ∀ ω, seqCountingProcess τ₂ t ω = 0) :
    IsStochasticIntensity duopolyFiltration duopolyMeasure (seqCountingProcess τ₂) H := by
  let : IsProbabilityMeasure duopolyMeasure := isProb_duopolyMeasure
  have hH_bdd : ∀ u ω, |H u ω| ≤ 1 := fun u ω ↦ abs_le.mpr ⟨by linarith [hH_nn u ω], hH_le1 u ω⟩
  have hH_intOn (t : ℝ) (ht : 0 ≤ t) (ω : DuopolyOmega) :
      IntegrableOn (fun u ↦ H u ω) (Set.Ioc 0 t) :=
    (integrable_and_integral_jumpIntegralOn_eq_on_Ioc hτ₁_adap hτ₁_ord hr₁ (fun u _ ↦ hH_adap u)
      ⟨1, fun u _ ω' ↦ hH_bdd u ω'⟩ (fun ω' u hu ↦ hH_lc ω' u hu.1) le_rfl ht).2.2.1 ω
      |>.congr_fun (fun u _ ↦ by ring) measurableSet_Ioc
  have hI_meas_int (t : ℝ) : Measurable[duopolyFiltration t] (integratedIntensity H t) ∧
      Integrable (integratedIntensity H t) duopolyMeasure := by
    rcases le_or_gt t 0 with ht | ht
    · have hz : integratedIntensity H t = 0 :=
        funext fun ω ↦ integratedIntensity_eq_zero_of_nonpos H ht ω
      rw [hz]
      exact ⟨@measurable_const ℝ DuopolyOmega _ (duopolyFiltration t) _, integrable_zero _ _ _⟩
    · have hprop := integrable_and_integral_jumpIntegralOn_eq_on_Ioc hτ₁_adap hτ₁_ord hr₁
        (fun u _ ↦ hH_adap u) ⟨1, fun u _ ω' ↦ hH_bdd u ω'⟩ (fun ω' u hu ↦ hH_lc ω' u hu.1)
        le_rfl ht.le
      have heqI : integratedIntensity H t = fun ω ↦ ∫ u in Set.Ioc 0 t, H u ω * 1 := by
        ext ω; simp [integratedIntensity_apply]
      refine ⟨?_, heqI ▸ hprop.2.1⟩
      let rsum (m : ℕ) (ω : DuopolyOmega) : ℝ :=
        ∑ k ∈ Finset.range (2 ^ m), H ((k : ℝ) * t / 2 ^ m) ω * (t / 2 ^ m)
      have hmeas_r (m : ℕ) : Measurable[duopolyFiltration t] (rsum m) := by
        let : MeasurableSpace DuopolyOmega := duopolyFiltration t
        refine Finset.measurable_sum _ fun k hk ↦ ?_
        have hle : (k : ℝ) * t / (2 ^ m : ℝ) ≤ t := by
          rw [div_le_iff₀ (by positivity)]
          have : (k : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
          nlinarith
        exact ((hH_adap _).mono (duopolyFiltration.mono hle) le_rfl).mul measurable_const
      have htend (ω : DuopolyOmega) : Tendsto (fun m ↦ rsum m ω) atTop
          (𝓝 (integratedIntensity H t ω)) := by
        let step (m : ℕ) (u : ℝ) : ℝ := ∑ k ∈ Finset.range (2 ^ m),
          (Set.Ioc ((k : ℝ) * t / 2 ^ m) (((k + 1 : ℕ) : ℝ) * t / 2 ^ m)).indicator
            (fun _ ↦ H ((k : ℝ) * t / 2 ^ m) ω) u
        have hstep_int (m : ℕ) : ∫ u in Set.Ioc 0 t, step m u = rsum m ω := by
          dsimp only [step, rsum]
          rw [integral_finset_sum_on _ fun k _ ↦
            (integrableOn_const (measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k + 1 ≤ 2 ^ m := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          have hsub : Set.Ioc ((k : ℝ) * t / 2 ^ m) (((k + 1 : ℕ) : ℝ) * t / 2 ^ m) ⊆
              Set.Ioc 0 t := by
            refine Set.Ioc_subset_Ioc (by positivity) ?_
            rw [div_le_iff₀ (by positivity)]
            have : ((k + 1 : ℕ) : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast hkm
            nlinarith
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by
              gcongr; exact_mod_cast Nat.le_succ k)]
          push_cast; ring
        have hcell (m : ℕ) (u : ℝ) (hu : u ∈ Set.Ioc 0 t) :
            ∃ k : ℕ, k < 2 ^ m ∧
              u ∈ Set.Ioc ((k : ℝ) * t / 2 ^ m) (((k + 1 : ℕ) : ℝ) * t / 2 ^ m) ∧
              step m u = H ((k : ℝ) * t / 2 ^ m) ω := by
          have hpos_h : 0 < t / (2 ^ m : ℝ) := by positivity
          let k : ℕ := ⌈u / (t / (2 ^ m : ℝ))⌉₊ - 1
          have hceil_pos : 0 < ⌈u / (t / (2 ^ m : ℝ))⌉₊ := Nat.ceil_pos.mpr (div_pos hu.1 hpos_h)
          have hk_lt : k < 2 ^ m := by
            have hle_u : u / (t / (2 ^ m : ℝ)) ≤ (2 ^ m : ℝ) := by
              rw [div_le_iff₀ hpos_h]; field_simp; linarith [hu.2]
            have := Nat.ceil_le.mpr
              (by exact_mod_cast hle_u : u / (t / (2 ^ m : ℝ)) ≤ ((2 ^ m : ℕ) : ℝ))
            omega
          have hk_mem :
              u ∈ Set.Ioc ((k : ℝ) * t / 2 ^ m) (((k + 1 : ℕ) : ℝ) * t / 2 ^ m) := by
            have h1 : (k : ℝ) < u / (t / (2 ^ m : ℝ)) := Nat.lt_ceil.mp (by omega)
            have h2 : u / (t / (2 ^ m : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
              rw [show k + 1 = ⌈u / (t / (2 ^ m : ℝ))⌉₊ by omega]; exact Nat.le_ceil _
            rw [lt_div_iff₀ hpos_h] at h1; rw [div_le_iff₀ hpos_h] at h2
            exact ⟨by linarith [show (k : ℝ) * (t / 2 ^ m) = (k : ℝ) * t / 2 ^ m by ring],
              by linarith [show ((k + 1 : ℕ) : ℝ) * (t / 2 ^ m) =
                ((k + 1 : ℕ) : ℝ) * t / 2 ^ m by ring]⟩
          refine ⟨k, hk_lt, hk_mem, ?_⟩
          dsimp only [step]; rw [Finset.sum_eq_single k]
          · exact Set.indicator_of_mem hk_mem _
          · intro j _ hjk
            refine Set.indicator_of_notMem (fun hj ↦ hjk ?_) _
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have : ((j + 1 : ℕ) : ℝ) * t / 2 ^ m ≤ (k : ℝ) * t / 2 ^ m := by
                gcongr; exact_mod_cast Nat.succ_le_of_lt hlt'
              linarith [hj.2, hk_mem.1]
            · have : ((k + 1 : ℕ) : ℝ) * t / 2 ^ m ≤ (j : ℝ) * t / 2 ^ m := by
                gcongr; exact_mod_cast Nat.succ_le_of_lt hgt'
              linarith [hj.1, hk_mem.2]
          · intro hnot; exact absurd (Finset.mem_range.mpr hk_lt) hnot
        have hstep_lim : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 t)),
            Tendsto (fun m ↦ step m u) atTop (𝓝 (H u ω)) := by
          refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.mp (hH_lc ω u hu.1) ε hε
          obtain ⟨M, hM⟩ := exists_nat_gt (t / δ)
          refine ⟨M, fun m hm ↦ ?_⟩
          have hpow_gt : t / δ < (2 ^ m : ℝ) :=
            hM.trans_le (by exact_mod_cast hm.trans (Nat.lt_two_pow_self.le))
          have hmesh : t / (2 ^ m : ℝ) < δ := (div_lt_iff₀ (by positivity)).mpr
            (by have := (div_lt_iff₀ hδ).mp hpow_gt; linarith)
          obtain ⟨k, _, hk_mem, hval⟩ := hcell m u hu
          rw [hval]
          refine hδu hk_mem.1.le ?_
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hk_mem.1)]
          have hlen : ((k + 1 : ℕ) : ℝ) * t / 2 ^ m - (k : ℝ) * t / 2 ^ m = t / 2 ^ m := by
            push_cast; ring
          linarith [hk_mem.2]
        have hstep_bdd (m : ℕ) : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 t)), ‖step m u‖ ≤ 1 := by
          refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
          obtain ⟨k, _, _, hval⟩ := hcell m u hu
          rw [hval, Real.norm_eq_abs]; exact hH_bdd _ ω
        have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun m ↦ (Finset.measurable_sum _ fun k _ ↦
            measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
          (integrableOn_const measure_Ioc_lt_top.ne) hstep_bdd hstep_lim
        exact hdom.congr fun m ↦ hstep_int m
      let : MeasurableSpace DuopolyOmega := duopolyFiltration t
      exact measurable_of_tendsto_metrizable hmeas_r (tendsto_pi_nhds.mpr htend)
  have hN_adap (t : ℝ) : Measurable[duopolyFiltration t] (seqCountingProcess τ₂ t) := by
    let : MeasurableSpace DuopolyOmega := duopolyFiltration t
    have hfun : seqCountingProcess τ₂ t = fun ω ↦ ((epochCount (fun n ↦ τ₂ n ω) t : ℕ) : ℝ) :=
      funext fun ω ↦ seqCountingProcess_eq_epochCount (hτ₂_ord ω) t
    rw [hfun]
    have hpre (k : ℕ) : MeasurableSet ((fun ω ↦ epochCount (fun n ↦ τ₂ n ω) t) ⁻¹' {k}) := by
      have hset : (fun ω ↦ epochCount (fun n ↦ τ₂ n ω) t) ⁻¹' {k} =
          (if k = 0 then Set.univ else {ω | τ₂ (k - 1) ω ≤ t}) ∩ {ω | τ₂ k ω ≤ t}ᶜ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_compl_iff]
        cases k with
        | zero =>
          rw [epochCount_eq_zero_iff (hτ₂_ord ω) t]
          simp
        | succ j =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Set.mem_ofPred_eq, not_le]
          rw [← add_one_le_epochCount_iff (hτ₂_ord ω) j t,
            ← epochCount_le_iff_lt (hτ₂_ord ω) (j + 1) t]
          omega
      rw [hset]
      cases k with
      | zero => simp [(hτ₂_adap 0 t).compl]
      | succ j => exact (hτ₂_adap j t).inter (hτ₂_adap (j + 1) t).compl
    exact Measurable.comp Measurable.of_discrete (measurable_to_countable' hpre)
  have hN_int (t : ℝ) : Integrable (seqCountingProcess τ₂ t) duopolyMeasure := by
    rcases le_or_gt t 0 with ht | ht
    · rw [show seqCountingProcess τ₂ t = 0 from funext (hN_nonpos t ht)]
      exact integrable_zero _ _ _
    · rw [show seqCountingProcess τ₂ t = jumpIntegralOn τ₁ H 0 t from funext (hN_eq t ht.le)]
      exact (integrable_and_integral_jumpIntegralOn_eq_on_Ioc hτ₁_adap hτ₁_ord hr₁
        (fun u _ ↦ hH_adap u) ⟨1, fun u _ ω' ↦ hH_bdd u ω'⟩ (fun ω' u hu ↦ hH_lc ω' u hu.1)
        le_rfl ht.le).1
  refine ⟨fun t _ ω ↦ hH_nn t ω, hH_intOn, fun t ↦ (hI_meas_int t).1,
    fun t ↦ (hI_meas_int t).2, ?_⟩
  have hcomp_adap :
      StronglyAdapted duopolyFiltration (compensatedCount (seqCountingProcess τ₂) H) :=
    fun t ↦ ((hN_adap t).sub (hI_meas_int t).1).stronglyMeasurable
  rw [hcomp_adap.martingale_iff_setIntegral_eq (fun t ↦ (hN_int t).sub (hI_meas_int t).2)]
  intro s t hst B hB
  rcases le_or_gt t 0 with ht0 | ht0
  · have hs0 : s ≤ 0 := hst.trans ht0
    refine setIntegral_congr_fun (duopolyFiltration.le s B hB) fun ω _ ↦ ?_
    rw [compensatedCount_apply, compensatedCount_apply, hN_nonpos t ht0 ω, hN_nonpos s hs0 ω,
      integratedIntensity_eq_zero_of_nonpos H ht0 ω,
      integratedIntensity_eq_zero_of_nonpos H hs0 ω]
  · let s' : ℝ := max s 0
    have hs'_nn : 0 ≤ s' := le_max_right s 0
    have hs't : s' ≤ t := max_le hst ht0.le
    have hBs' : MeasurableSet[duopolyFiltration s'] B :=
      duopolyFiltration.mono (le_max_left s 0) B hB
    have hBm : MeasurableSet B := duopolyFiltration.le s B hB
    let H_B : ℝ → DuopolyOmega → ℝ := fun u ω' ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω' * H u ω'
    have hHB_adap : ∀ u ∈ Set.Ioc s' t, Measurable[duopolyFiltration u] (H_B u) := fun u hu ↦
      (measurable_const.indicator hBs' |>.mono (duopolyFiltration.mono hu.1.le) le_rfl).mul
        (hH_adap u)
    have hHB_bdd : ∃ C : ℝ, ∀ u ∈ Set.Ioc s' t, ∀ ω', |H_B u ω'| ≤ C := ⟨1, fun u _ ω' ↦ by
      dsimp only [H_B]; rw [abs_mul]
      by_cases hω' : ω' ∈ B
      · simpa [Set.indicator_of_mem hω'] using hH_bdd u ω'
      · simp [Set.indicator_of_notMem hω']⟩
    have hHB_lc : ∀ ω', ∀ u ∈ Set.Ioc s' t,
        ContinuousWithinAt (fun v ↦ H_B v ω') (Set.Iic u) u := fun ω' u hu ↦
      continuousWithinAt_const.mul (hH_lc ω' u (hs'_nn.trans_lt hu.1))
    have hHB := integrable_and_integral_jumpIntegralOn_eq_on_Ioc hτ₁_adap hτ₁_ord hr₁
      hHB_adap hHB_bdd hHB_lc hs'_nn hs't
    have hdiff_eq (ω : DuopolyOmega) :
        B.indicator (fun ω' ↦ compensatedCount (seqCountingProcess τ₂) H t ω' -
          compensatedCount (seqCountingProcess τ₂) H s ω') ω =
        jumpIntegralOn τ₁ H_B s' t ω - ∫ u in Set.Ioc s' t, H_B u ω * 1 := by
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω]
        have hHB_eq : ∀ u, H_B u ω = H u ω := fun u ↦ by
          dsimp only [H_B]; rw [Set.indicator_of_mem hω, one_mul]
        have hJ_eq : jumpIntegralOn τ₁ H_B s' t ω = jumpIntegralOn τ₁ H s' t ω :=
          jumpIntegralOn_congr (hτ₁_ord ω) fun u _ ↦ hHB_eq u
        have hI_eq : (∫ u in Set.Ioc s' t, H_B u ω * 1) = ∫ u in Set.Ioc s' t, H u ω :=
          setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [hHB_eq u, mul_one]
        have hNs : seqCountingProcess τ₂ s ω = jumpIntegralOn τ₁ H 0 s' ω := by
          rcases le_or_gt s 0 with hs0 | hs0
          · have hs'0 : s' = 0 := max_eq_right hs0
            rw [hN_nonpos s hs0 ω, hs'0, jumpIntegralOn_eq_zero_of_le H (hτ₁_ord ω) le_rfl]
          · have hs's : s' = s := max_eq_left hs0.le
            rw [hs's]; exact hN_eq s hs0.le ω
        have hIs : integratedIntensity H s ω = integratedIntensity H s' ω := by
          rcases le_or_gt s 0 with hs0 | hs0
          · have hs'0 : s' = 0 := max_eq_right hs0
            rw [hs'0, integratedIntensity_eq_zero_of_nonpos H hs0 ω,
              integratedIntensity_zero]
          · dsimp only [s']; rw [max_eq_left hs0.le]
        have hNsplit := jumpIntegralOn_split H (hτ₁_ord ω) hs'_nn hs't
        have hIsplit := integratedIntensity_sub_eq_setIntegral_Ioc hs'_nn hs't
          (hH_intOn t ht0.le ω)
        rw [hJ_eq, hI_eq, compensatedCount_apply, compensatedCount_apply, hN_eq t ht0.le ω,
          hNs, hNsplit, hIs]
        linarith
      · rw [Set.indicator_of_notMem hω]
        have hHB_zero : ∀ u, H_B u ω = 0 := fun u ↦ by
          dsimp only [H_B]; rw [Set.indicator_of_notMem hω, zero_mul]
        have hJ0 : jumpIntegralOn τ₁ H_B s' t ω = 0 := by
          rw [jumpIntegralOn_congr (H₂ := fun _ _ ↦ 0) (hτ₁_ord ω) (fun u _ ↦ hHB_zero u),
            jumpIntegralOn_apply]
          simp
        have hI0 : (∫ u in Set.Ioc s' t, H_B u ω * 1) = 0 :=
          (setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
            show H_B u ω * 1 = (0 : ℝ) by rw [hHB_zero u, zero_mul]).trans (by simp)
        rw [hJ0, hI0, sub_zero]
    have hzero : ∫ ω, B.indicator (fun ω' ↦ compensatedCount (seqCountingProcess τ₂) H t ω' -
        compensatedCount (seqCountingProcess τ₂) H s ω') ω ∂duopolyMeasure = 0 := by
      rw [integral_congr_ae (ae_of_all duopolyMeasure hdiff_eq), integral_sub hHB.1 hHB.2.1,
        hHB.2.2.2, sub_self]
    rw [integral_indicator hBm] at hzero
    have hint_t : IntegrableOn (compensatedCount (seqCountingProcess τ₂) H t) B duopolyMeasure :=
      ((hN_int t).sub (hI_meas_int t).2).integrableOn
    have hint_s : IntegrableOn (compensatedCount (seqCountingProcess τ₂) H s) B duopolyMeasure :=
      ((hN_int s).sub (hI_meas_int s).2).integrableOn
    rw [integral_sub hint_t hint_s] at hzero
    exact (sub_eq_zero.mp hzero).symm

end PoissonPathSpace

end Papers.arxiv_2603_09669

end
