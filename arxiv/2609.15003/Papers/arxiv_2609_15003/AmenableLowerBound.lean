module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Chen, Jie Zou, "The Borel
   Distinguishing Number of Schreier Graphs", arXiv:2609.15003,
   https://arxiv.org/abs/2609.15003. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15003.Characterization
public import PaperLib.Dynamics.TopologicalEntropy.AmenableShiftEntropy
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import Mathlib.MeasureTheory.Group.Action
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.GroupTheory.Amenable.Sequence

/-!
# The Lower Bound for Amenable Group Shifts

Amenable shift entropy, maximal-entropy uniqueness of the uniform Bernoulli measure, and lower
bounds and dichotomy for Borel distinguishing numbers of free-part Schreier graphs of amenable
group shifts inside `Papers.«arxiv-2609.15003»` for `arXiv:2609.15003v1`.

## Main declarations

* `Papers.«arxiv-2609.15003».hasFoelnerSets_iff_exists_foelnerSeq`,
  `Papers.«arxiv-2609.15003».amenable_iff_exists_foelnerSeq`: sequential Følner characterizations
  of `TauCeti.HasFoelnerSets` and `TauCeti.Amenable` for countable groups.
* `Papers.«arxiv-2609.15003».ShiftSpace.rightToLeftShiftHomeomorph`,
  `Papers.«arxiv-2609.15003».ShiftSpace.metrizableSpace`,
  `Papers.«arxiv-2609.15003».ShiftSpace.isModZeroConjugate_rightToLeftShiftEquiv`: equivariant
  homeomorphism, metrizability, and mod-zero measurable conjugacy transporting entropy between
  `ShiftSpace Γ Y` and `MulAction.BernoulliShift Γ Y`.
* `Papers.«arxiv-2609.15003».shiftSpace_uniformMeasure_entropy`,
  `Papers.«arxiv-2609.15003».shiftSpace_topologicalEntropy`,
  `Papers.«arxiv-2609.15003».shiftSpace_amenableKSEntropy_le_topologicalEntropy`,
  `Papers.«arxiv-2609.15003».shiftSpace_topologicalEntropy_eq_iSup_amenableKSEntropy`:
  Kolmogorov–Sinai entropy, open-cover topological entropy, and variational principle on
  `ShiftSpace Γ (Fin n)`.
* `Papers.«arxiv-2609.15003».measure_uniqueness`,
  `Papers.«arxiv-2609.15003».existsUnique_measure_amenableKSEntropy_eq_log`: uniqueness of
  `ShiftSpace.uniformMeasure Γ (Fin n)` as the maximal-entropy `Γ`-invariant Borel probability
  measure on `ShiftSpace Γ (Fin n)`.
* `Papers.«arxiv-2609.15003».ShiftSpace.freePartUniformMeasure`,
  `Papers.«arxiv-2609.15003».shiftSpace_freePartUniformMeasure_entropy`,
  `Papers.«arxiv-2609.15003».isModZeroConjugate_map_of_measurableEmbedding`,
  `Papers.«arxiv-2609.15003».amenableKSEntropy_map_of_measurableEmbedding`: restricted uniform
  Bernoulli measure on the conull free part and entropy invariance along `Γ`-equivariant measurable
  embeddings.
* `Papers.«arxiv-2609.15003».amenable_lower_bound_one`,
  `Papers.«arxiv-2609.15003».amenable_lower_bound_two`,
  `Papers.«arxiv-2609.15003».amenable_lower_bound`: amenable shift lower bounds
  $D_B(\mathcal{G}) \ge n$ and $D_B(\mathcal{G}) \ge n + 1$.
* `Papers.«arxiv-2609.15003».amenable_dichotomy_trivial`,
  `Papers.«arxiv-2609.15003».amenable_dichotomy`: amenable dichotomy $D_B(\mathcal{G}) = n$ when
  $A_e(\Gamma, S)$ is trivial and $D_B(\mathcal{G}) \ge n + 1$ when $A_e(\Gamma, S)$ is nontrivial.

## Source correspondence

* Section 1, Theorem 1.2 (`\label{12}`, `main.tex:91–97`) of `arXiv:2609.15003v1`:
  `amenable_dichotomy_trivial`, `amenable_dichotomy`.
* Section 4 (`main.tex:224–318`) of `arXiv:2609.15003v1`:
  * Følner-sequence characterization and mod-zero entropy invariance (`main.tex:226–251`):
    `hasFoelnerSets_iff_exists_foelnerSeq`, `amenable_iff_exists_foelnerSeq`,
    `ShiftSpace.rightToLeftShiftHomeomorph`, `ShiftSpace.metrizableSpace`,
    `ShiftSpace.isModZeroConjugate_rightToLeftShiftEquiv`,
    `ShiftSpace.amenableKSEntropy_map_rightToLeftShiftEquiv`,
    `ShiftSpace.isModZeroConjugate_uniformMeasure`.
  * Theorem 4.1 (`main.tex:253–255`, citing Kerr–Li, *Ergodic Theory: Independence and
    Dichotomies*, Theorem 9.9): `shiftSpace_uniformMeasure_entropy`.
  * Remark 4.2 (`main.tex:256–258`, conull free-part restriction):
    `ShiftSpace.freePart_measurableSet`, `ShiftSpace.freePartUniformMeasure`,
    `ShiftSpace.map_subtype_freePartUniformMeasure`,
    `ShiftSpace.isModZeroConjugate_freePartUniformMeasure`,
    `shiftSpace_freePartUniformMeasure_entropy`.
  * Theorem 4.3 (`main.tex:260–262`, citing Kerr–Li, Example 9.41):
    `shiftSpace_topologicalEntropy`.
  * Theorem 4.4 (`\label{variational}`, `main.tex:269–271`, citing Kerr–Li, Theorem 9.48):
    general compact metric space theorem proved in `PaperLib`
    (`Dynamics.variationalPrinciple_actionCoverEntropy_metric`), specialized to
    `ShiftSpace Γ (Fin n)` in `shiftSpace_amenableKSEntropy_le_topologicalEntropy` and
    `shiftSpace_topologicalEntropy_eq_iSup_amenableKSEntropy`.
  * Lemma 4.5 (`\label{uniqueness}`, `main.tex:279–291`): `shiftSpace_amenableKSEntropy_le_log`,
    `measure_uniqueness`, `existsUnique_measure_amenableKSEntropy_eq_log`.
  * Theorem 4.6 (`\label{lowerbound}`, `main.tex:298–318`):
    `isModZeroConjugate_map_of_measurableEmbedding`,
    `amenableKSEntropy_map_of_measurableEmbedding`, `amenable_lower_bound_one`,
    `amenable_lower_bound_two`, `amenable_lower_bound`.
-/

@[expose] public section

open Cardinal ENNReal EReal Filter Function MeasureTheory ProbabilityTheory Set
open scoped MulAction Pointwise symmDiff Topology

namespace Papers.arxiv_2609_15003

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (Measure.map f μ) :=
  ⟨by rw [Measure.map_apply hf .univ, Set.preimage_univ, measure_univ]⟩

section FoelnerAndConjugacy

/-- A countable group `Γ` admits Følner sets if and only if there exists a sequence of nonempty
finite subsets `F : ℕ → Finset Γ` with `|(g • F n) ∆ F n| / |F n| → 0` for every `g : Γ`. -/
theorem hasFoelnerSets_iff_exists_foelnerSeq {Γ : Type*} [Group Γ] [Countable Γ] [DecidableEq Γ] :
    TauCeti.HasFoelnerSets Γ ↔ ∃ F : ℕ → Finset Γ, (∀ n, (F n).Nonempty) ∧
      ∀ g : Γ, Tendsto (fun n ↦ (((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 0) :=
  TauCeti.hasFoelnerSets_iff_exists_seq

/-- A countable discrete topological group `Γ` is amenable if and only if it admits a sequence of
nonempty finite subsets `F : ℕ → Finset Γ` with `|(g • F n) ∆ F n| / |F n| → 0` for every `g : Γ`.
-/
theorem amenable_iff_exists_foelnerSeq {Γ : Type*} [Group Γ] [Countable Γ] [DecidableEq Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ] :
    TauCeti.Amenable Γ ↔ ∃ F : ℕ → Finset Γ, (∀ n, (F n).Nonempty) ∧
      ∀ g : Γ, Tendsto (fun n ↦ (((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 0) :=
  TauCeti.amenable_iff_hasFoelnerSets.trans TauCeti.hasFoelnerSets_iff_exists_seq

namespace ShiftSpace

/-- Canonical `Γ`-equivariant homeomorphism between right shifts `ShiftSpace Γ Y` and left shifts
`MulAction.BernoulliShift Γ Y` given by coordinate inversion `h ↦ h⁻¹`. -/
def rightToLeftShiftHomeomorph (Γ Y : Type*) [Group Γ] [TopologicalSpace Y] :
    ShiftSpace Γ Y ≃ₜ MulAction.BernoulliShift Γ Y where
  toFun x := MulAction.BernoulliShift.ofFn fun h ↦ x h⁻¹
  invFun ω := ofFn fun h ↦ ω h⁻¹
  left_inv x := by ext h; simp
  right_inv ω := by ext h; simp
  continuous_toFun := continuous_pi fun h ↦ continuous_apply h⁻¹
  continuous_invFun := continuous_pi fun h ↦ continuous_apply h⁻¹

@[simp] lemma rightToLeftShiftHomeomorph_apply {Γ Y : Type*} [Group Γ] [TopologicalSpace Y]
    (x : ShiftSpace Γ Y) (h : Γ) : rightToLeftShiftHomeomorph Γ Y x h = x h⁻¹ := rfl

@[simp] lemma rightToLeftShiftHomeomorph_symm_apply {Γ Y : Type*} [Group Γ] [TopologicalSpace Y]
    (ω : MulAction.BernoulliShift Γ Y) (h : Γ) :
    (rightToLeftShiftHomeomorph Γ Y).symm ω h = ω h⁻¹ := rfl

/-- `rightToLeftShiftHomeomorph` intertwines the right shift on `ShiftSpace Γ Y` with the left
shift on `MulAction.BernoulliShift Γ Y`. -/
@[simp] theorem rightToLeftShiftHomeomorph_smul {Γ Y : Type*} [Group Γ] [TopologicalSpace Y]
    (g : Γ) (x : ShiftSpace Γ Y) :
    rightToLeftShiftHomeomorph Γ Y (g • x) = g • rightToLeftShiftHomeomorph Γ Y x := by
  ext h; simp [rightToLeftShiftHomeomorph_apply, MulAction.BernoulliShift.smul_apply, mul_inv_rev]

/-- For countable `Γ` and finite discrete `Y`, `ShiftSpace Γ Y` is metrizable. -/
theorem metrizableSpace {Γ Y : Type*} [Countable Γ] [Finite Y] [TopologicalSpace Y]
    [DiscreteTopology Y] : TopologicalSpace.MetrizableSpace (ShiftSpace Γ Y) := by
  let _ : SecondCountableTopology Y := inferInstance
  let _ : T3Space Y := inferInstance
  let _ : T2Space (ShiftSpace Γ Y) := inferInstance
  let _ : RegularSpace (ShiftSpace Γ Y) := inferInstanceAs (RegularSpace (Γ → Y))
  infer_instance

/-- Every measure `μ` on `ShiftSpace Γ Y` is mod-zero measurably conjugate to its pushforward
along `rightToLeftShiftEquiv Γ Y`. -/
theorem isModZeroConjugate_rightToLeftShiftEquiv {Γ Y : Type*} [Group Γ] [MeasurableSpace Y]
    (μ : Measure (ShiftSpace Γ Y)) :
    MulAction.IsModZeroConjugate Γ μ (Measure.map (rightToLeftShiftEquiv Γ Y) μ) :=
  MulAction.IsModZeroConjugate.of_measurableEquiv (rightToLeftShiftEquiv Γ Y)
    ⟨(rightToLeftShiftEquiv Γ Y).measurable, rfl⟩ rightToLeftShiftEquiv_smul

/-- Pushing forward a measure along `rightToLeftShiftEquiv Γ Y` preserves amenable
Kolmogorov–Sinai entropy. -/
theorem amenableKSEntropy_map_rightToLeftShiftEquiv {Γ Y : Type*} [Group Γ] [MeasurableSpace Y]
    (μ : Measure (ShiftSpace Γ Y)) :
    MeasureTheory.amenableKSEntropy Γ (Measure.map (rightToLeftShiftEquiv Γ Y) μ) =
      MeasureTheory.amenableKSEntropy Γ μ :=
  (MeasureTheory.amenableKSEntropy_congr (isModZeroConjugate_rightToLeftShiftEquiv μ)).symm

/-- `rightToLeftShiftEquiv Γ Y` realizes a mod-zero measurable conjugacy between
`ShiftSpace.uniformMeasure Γ Y` and the uniform Bernoulli measure on
`MulAction.BernoulliShift Γ Y`. -/
theorem isModZeroConjugate_uniformMeasure {Γ Y : Type*} [Group Γ] [Finite Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    MulAction.IsModZeroConjugate Γ (uniformMeasure Γ Y)
      (MulAction.BernoulliShift.measure Γ (uniformOn (Set.univ : Set Y))) :=
  MulAction.IsModZeroConjugate.of_measurableEquiv (rightToLeftShiftEquiv Γ Y)
    measurePreserving_rightToLeftShiftEquiv rightToLeftShiftEquiv_smul

end ShiftSpace

end FoelnerAndConjugacy

section ShiftEntropyAndUniqueness

private lemma log_nat_eq_ereal {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.log (k : ℝ≥0∞) = (Real.log k : EReal) := by
  have hk0 : 0 < k := by omega
  rw [ENNReal.log_pos_real (Nat.cast_ne_zero.mpr hk0.ne') (ENNReal.natCast_ne_top k),
    ENNReal.toReal_natCast]

/-- For any group `Γ` admitting Følner sets and `1 ≤ n`, the uniform Bernoulli measure on
`ShiftSpace Γ (Fin n)` has amenable Kolmogorov–Sinai entropy `log n`. -/
theorem shiftSpace_uniformMeasure_entropy {Γ : Type*} [Group Γ] (hΓ : TauCeti.HasFoelnerSets Γ)
    {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.amenableKSEntropy Γ (ShiftSpace.uniformMeasure Γ (Fin n)) =
      ENNReal.ofReal (Real.log n) := by
  have : NeZero n := ⟨by omega⟩
  rw [MeasureTheory.amenableKSEntropy_congr ShiftSpace.isModZeroConjugate_uniformMeasure,
    MulAction.BernoulliShift.amenableKSEntropy_uniformOn_eq_log_card hΓ, Fintype.card_fin]

/-- Along any Følner sequence `F : ℕ → Finset Γ` of a countable group `Γ`, the open-cover
topological entropy of the right shift `Γ ↷ ShiftSpace Γ (Fin n)` (`1 ≤ n`) equals `log n`. -/
theorem shiftSpace_topologicalEntropy {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] {F : ℕ → Finset Γ}
    (hFne : ∀ k, (F k).Nonempty)
    (hFoel : IsFoelner Γ (Measure.count : Measure Γ) atTop (fun k ↦ (F k : Set Γ)))
    {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.actionCoverEntropy (Measure.count : Measure Γ) (fun k ↦ (F k : Set Γ))
        (Set.univ : Set (ShiftSpace Γ (Fin n))) = ENNReal.log (n : ℝ≥0∞) := by
  have : NeZero n := ⟨by omega⟩
  rw [← Dynamics.actionCoverEntropy_univ_homeomorph (Measure.count : Measure Γ)
      (fun k ↦ (F k : Set Γ)) (ShiftSpace.rightToLeftShiftHomeomorph Γ (Fin n))
      ShiftSpace.rightToLeftShiftHomeomorph_smul,
    Dynamics.actionCoverEntropy_bernoulliShift_eq_log_card hFne hFoel, Fintype.card_fin]

/-- Every `Γ`-invariant Borel probability measure `μ` on `ShiftSpace Γ (Fin n)` (`1 ≤ n`) has
amenable Kolmogorov–Sinai entropy at most `log n`. -/
theorem shiftSpace_amenableKSEntropy_le_log {Γ : Type*} [Group Γ] (hΓ : TauCeti.HasFoelnerSets Γ)
    {n : ℕ} (hn : 1 ≤ n) (μ : Measure (ShiftSpace Γ (Fin n)))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ (ShiftSpace Γ (Fin n)) μ] :
    MeasureTheory.amenableKSEntropy Γ μ ≤ ENNReal.ofReal (Real.log n) := by
  have : NeZero n := ⟨by omega⟩
  let e := ShiftSpace.rightToLeftShiftEquiv Γ (Fin n)
  let μL := Measure.map e μ
  have : IsProbabilityMeasure μL := isProbabilityMeasure_map_of_measurable μ e.measurable
  have : SMulInvariantMeasure Γ (MulAction.BernoulliShift Γ (Fin n)) μL :=
    MeasureTheory.smulInvariantMeasure_map μ e ShiftSpace.rightToLeftShiftEquiv_smul e.measurable
  rw [← ShiftSpace.amenableKSEntropy_map_rightToLeftShiftEquiv μ]
  simpa [Fintype.card_fin] using MulAction.BernoulliShift.amenableKSEntropy_le_log_card hΓ μL

/-- Along any Følner sequence `F : ℕ → Finset Γ` of a countable group `Γ`, every `Γ`-invariant
Borel probability measure `ν` on `ShiftSpace Γ (Fin n)` (`1 ≤ n`) has amenable Kolmogorov–Sinai
entropy bounded above by the open-cover topological entropy. -/
theorem shiftSpace_amenableKSEntropy_le_topologicalEntropy {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] {F : ℕ → Finset Γ}
    (hFne : ∀ k, (F k).Nonempty)
    (hFoel : IsFoelner Γ (Measure.count : Measure Γ) atTop (fun k ↦ (F k : Set Γ)))
    {n : ℕ} (hn : 1 ≤ n) (ν : Measure (ShiftSpace Γ (Fin n)))
    [IsProbabilityMeasure ν] [SMulInvariantMeasure Γ (ShiftSpace Γ (Fin n)) ν] :
    (MeasureTheory.amenableKSEntropy Γ ν : EReal) ≤
      Dynamics.actionCoverEntropy (Measure.count : Measure Γ) (fun k ↦ (F k : Set Γ))
        (Set.univ : Set (ShiftSpace Γ (Fin n))) := by
  classical
  have hΓ : TauCeti.HasFoelnerSets Γ :=
    TauCeti.HasFoelnerSets.of_tendsto_card_smul_symmDiff_div_card (Eventually.of_forall hFne)
      (fun g ↦ hFoel.tendsto_card_smul_symmDiff_div_card g)
  rw [shiftSpace_topologicalEntropy hFne hFoel hn, log_nat_eq_ereal hn]
  have hle : MeasureTheory.amenableKSEntropy Γ ν ≤ ENNReal.ofReal (Real.log n) :=
    shiftSpace_amenableKSEntropy_le_log hΓ hn ν
  calc (MeasureTheory.amenableKSEntropy Γ ν : EReal)
      ≤ (ENNReal.ofReal (Real.log n) : EReal) := by exact_mod_cast hle
    _ = (Real.log n : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_natCast_nonneg n)]

/-- Along any Følner sequence `F : ℕ → Finset Γ` of a countable group `Γ`, the open-cover
topological entropy of `Γ ↷ ShiftSpace Γ (Fin n)` (`1 ≤ n`) equals the supremum of
`amenableKSEntropy Γ ν` over all `Γ`-invariant Borel probability measures `ν`. -/
theorem shiftSpace_topologicalEntropy_eq_iSup_amenableKSEntropy {Γ : Type*} [Group Γ]
    [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] {F : ℕ → Finset Γ}
    (hFne : ∀ k, (F k).Nonempty)
    (hFoel : IsFoelner Γ (Measure.count : Measure Γ) atTop (fun k ↦ (F k : Set Γ)))
    {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.actionCoverEntropy (Measure.count : Measure Γ) (fun k ↦ (F k : Set Γ))
        (Set.univ : Set (ShiftSpace Γ (Fin n))) =
      ⨆ (ν : Measure (ShiftSpace Γ (Fin n))) (_ : IsProbabilityMeasure ν)
        (_ : SMulInvariantMeasure Γ (ShiftSpace Γ (Fin n)) ν),
        (MeasureTheory.amenableKSEntropy Γ ν : EReal) := by
  classical
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (iSup_le fun ν ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    shiftSpace_amenableKSEntropy_le_topologicalEntropy hFne hFoel hn ν)
  have hΓ : TauCeti.HasFoelnerSets Γ :=
    TauCeti.HasFoelnerSets.of_tendsto_card_smul_symmDiff_div_card (Eventually.of_forall hFne)
      (fun g ↦ hFoel.tendsto_card_smul_symmDiff_div_card g)
  let μ₀ := ShiftSpace.uniformMeasure Γ (Fin n)
  have hent : (MeasureTheory.amenableKSEntropy Γ μ₀ : EReal) = ENNReal.log (n : ℝ≥0∞) := by
    rw [shiftSpace_uniformMeasure_entropy hΓ hn, EReal.coe_ennreal_ofReal,
      max_eq_left (Real.log_natCast_nonneg n), log_nat_eq_ereal hn]
  rw [shiftSpace_topologicalEntropy hFne hFoel hn, ← hent]
  exact le_iSup_of_le μ₀ (le_iSup_of_le inferInstance (le_iSup_of_le inferInstance le_rfl))

/-- For any group `Γ` admitting Følner sets and `1 ≤ n`, a `Γ`-invariant Borel probability measure
`μ` on `ShiftSpace Γ (Fin n)` has amenable Kolmogorov–Sinai entropy `log n` if and only if
`μ = ShiftSpace.uniformMeasure Γ (Fin n)`. -/
theorem measure_uniqueness {Γ : Type*} [Group Γ] (hΓ : TauCeti.HasFoelnerSets Γ)
    {n : ℕ} (hn : 1 ≤ n) (μ : Measure (ShiftSpace Γ (Fin n)))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ (ShiftSpace Γ (Fin n)) μ] :
    MeasureTheory.amenableKSEntropy Γ μ = ENNReal.ofReal (Real.log n) ↔
      μ = ShiftSpace.uniformMeasure Γ (Fin n) := by
  refine ⟨fun hmax ↦ ?_, fun h ↦ h ▸ shiftSpace_uniformMeasure_entropy hΓ hn⟩
  have : NeZero n := ⟨by omega⟩
  let e := ShiftSpace.rightToLeftShiftEquiv Γ (Fin n)
  let μL := Measure.map e μ
  have : IsProbabilityMeasure μL := isProbabilityMeasure_map_of_measurable μ e.measurable
  have : SMulInvariantMeasure Γ (MulAction.BernoulliShift Γ (Fin n)) μL :=
    MeasureTheory.smulInvariantMeasure_map μ e ShiftSpace.rightToLeftShiftEquiv_smul e.measurable
  have hmaxL : MeasureTheory.amenableKSEntropy Γ μL =
      ENNReal.ofReal (Real.log (Fintype.card (Fin n))) := by
    rw [ShiftSpace.amenableKSEntropy_map_rightToLeftShiftEquiv, hmax, Fintype.card_fin]
  have hmap_eq : Measure.map e μ = Measure.map e (ShiftSpace.uniformMeasure Γ (Fin n)) :=
    (MulAction.BernoulliShift.eq_uniformOn_of_amenableKSEntropy_eq_log_card hΓ μL hmaxL).trans
      ShiftSpace.measurePreserving_rightToLeftShiftEquiv.map_eq.symm
  have hcomp : (⇑e.symm ∘ ⇑e) = id := funext e.left_inv
  calc μ = Measure.map e.symm (Measure.map e μ) := by
          rw [Measure.map_map e.symm.measurable e.measurable, hcomp, Measure.map_id]
    _ = Measure.map e.symm (Measure.map e (ShiftSpace.uniformMeasure Γ (Fin n))) := by rw [hmap_eq]
    _ = ShiftSpace.uniformMeasure Γ (Fin n) := by
          rw [Measure.map_map e.symm.measurable e.measurable, hcomp, Measure.map_id]

/-- For any group `Γ` admitting Følner sets and `1 ≤ n`, `ShiftSpace.uniformMeasure Γ (Fin n)` is
the unique `Γ`-invariant Borel probability measure on `ShiftSpace Γ (Fin n)` achieving amenable
Kolmogorov–Sinai entropy `log n`. -/
theorem existsUnique_measure_amenableKSEntropy_eq_log {Γ : Type*} [Group Γ]
    (hΓ : TauCeti.HasFoelnerSets Γ) {n : ℕ} (hn : 1 ≤ n) :
    ∃! μ : Measure (ShiftSpace Γ (Fin n)),
      ∃ (_ : IsProbabilityMeasure μ) (_ : SMulInvariantMeasure Γ (ShiftSpace Γ (Fin n)) μ),
        MeasureTheory.amenableKSEntropy Γ μ = ENNReal.ofReal (Real.log n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨ShiftSpace.uniformMeasure Γ (Fin n),
    ⟨inferInstance, inferInstance, shiftSpace_uniformMeasure_entropy hΓ hn⟩, ?_⟩
  rintro μ ⟨_, _, hmax⟩
  exact (measure_uniqueness hΓ hn μ).mp hmax

end ShiftEntropyAndUniqueness

section FreePartAndEmbeddingEntropy

/-- Any `Γ`-equivariant measurable embedding `φ : X → Z` from a probability space `(X, μ)` into a
measurable `Γ`-space `Z` induces a mod-zero measurable conjugacy between `(X, μ)` and its
pushforward `(Z, Measure.map φ μ)`. -/
theorem isModZeroConjugate_map_of_measurableEmbedding {Γ X Z : Type*} [Group Γ]
    [MulAction Γ X] [MulAction Γ Z] [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {φ : X → Z} (hφ : MeasurableEmbedding φ) (heq : ∀ (g : Γ) (x : X), φ (g • x) = g • φ x) :
    MulAction.IsModZeroConjugate Γ μ (Measure.map φ μ) := by
  classical
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let A : Set Z := Set.range φ
  have hA : MeasurableSet A := hφ.measurableSet_range
  let ψ : Z → X := fun z ↦ if hz : z ∈ A then hz.choose else x₀
  have hψ_φ (x : X) : ψ (φ x) = x := by
    have hx : φ x ∈ A := ⟨x, rfl⟩
    simp only [ψ, hx, ↓reduceDIte]; exact hφ.injective hx.choose_spec
  have hφ_ψ {z : Z} (hz : z ∈ A) : φ (ψ z) = z := by
    simp only [ψ, hz, ↓reduceDIte]; exact hz.choose_spec
  have hψ_meas : Measurable ψ := fun B hB ↦ by
    have hpre : ψ ⁻¹' B = if x₀ ∈ B then (φ '' B) ∪ Aᶜ else φ '' B := by
      ext z
      by_cases hz : z ∈ A
      · have hz' : z ∉ Aᶜ := fun h ↦ h hz
        have himg : z ∈ φ '' B ↔ ψ z ∈ B :=
          ⟨fun ⟨x, hxB, hzx⟩ ↦ by rwa [← hzx, hψ_φ], fun hψB ↦ ⟨ψ z, hψB, hφ_ψ hz⟩⟩
        split_ifs <;> simp [hz', himg]
      · have hzA : z ∈ Aᶜ := hz
        have hnimg : z ∉ φ '' B := fun ⟨x, _, hzx⟩ ↦ hz ⟨x, hzx⟩
        simp only [Set.mem_preimage, ψ, hz, ↓reduceDIte]
        split_ifs with hx₀ <;> simp [hx₀, hzA, hnimg]
    rw [hpre]; split_ifs
    · exact (hφ.measurableSet_image.mpr hB).union hA.compl
    · exact hφ.measurableSet_image.mpr hB
  let ν : Measure Z := Measure.map φ μ
  have hν_ac : ν Aᶜ = 0 := by
    rw [Measure.map_apply hφ.measurable hA.compl,
      show φ ⁻¹' Aᶜ = ∅ by ext x; simp [A], measure_empty]
  have hA_ae : ∀ᵐ z ∂ν, z ∈ A := mem_ae_iff.mpr hν_ac
  have hmp_ψ : MeasurePreserving ψ ν μ := ⟨hψ_meas, by
    rw [Measure.map_map hψ_meas hφ.measurable, show ψ ∘ φ = id from funext hψ_φ, Measure.map_id]⟩
  refine ⟨φ, ψ, ⟨⟨hφ.measurable, rfl⟩, fun g ↦ Eventually.of_forall (heq g)⟩,
    ⟨hmp_ψ, fun g ↦ ?_⟩, Eventually.of_forall hψ_φ, hA_ae.mono fun z hz ↦ hφ_ψ hz⟩
  filter_upwards [hA_ae] with z hz
  obtain ⟨x, rfl⟩ := hz
  rw [← heq g x, hψ_φ, hψ_φ]

/-- Pushing forward a probability measure `μ` along a `Γ`-equivariant measurable embedding
preserves amenable Kolmogorov–Sinai entropy. -/
theorem amenableKSEntropy_map_of_measurableEmbedding {Γ X Z : Type*} [Group Γ]
    [MulAction Γ X] [MulAction Γ Z] [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableConstSMul Γ X] [MeasurableConstSMul Γ Z] (μ : Measure X) [IsProbabilityMeasure μ]
    {φ : X → Z} (hφ : MeasurableEmbedding φ) (heq : ∀ (g : Γ) (x : X), φ (g • x) = g • φ x) :
    MeasureTheory.amenableKSEntropy Γ (Measure.map φ μ) = MeasureTheory.amenableKSEntropy Γ μ :=
  (MeasureTheory.amenableKSEntropy_congr
    (isModZeroConjugate_map_of_measurableEmbedding μ hφ heq)).symm

namespace ShiftSpace

/-- For a countable group `Γ` and measurable alphabet `Y` with `[MeasurableEq Y]`, the free part
`MulAction.freePart Γ (ShiftSpace Γ Y)` is a measurable subset of `ShiftSpace Γ Y`. -/
theorem freePart_measurableSet {Γ Y : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Y]
    [MeasurableEq Y] : MeasurableSet (MulAction.freePart Γ (ShiftSpace Γ Y)) := by
  rw [← rightToLeftShiftEquiv_preimage_freePart]
  exact (rightToLeftShiftEquiv Γ Y).measurable MulAction.BernoulliShift.freePart_measurableSet

/-- Subtype restriction of `ShiftSpace.uniformMeasure Γ Y` to the free part
`MulAction.freePart Γ (ShiftSpace Γ Y)`. -/
noncomputable def freePartUniformMeasure (Γ Y : Type*) [Group Γ] [MeasurableSpace Y] :
    Measure (MulAction.freePart Γ (ShiftSpace Γ Y)) :=
  (uniformMeasure Γ Y).comap Subtype.val

/-- On a countably infinite group `Γ` and finite nontrivial alphabet `Y` with measurable
singletons, pushing `freePartUniformMeasure Γ Y` forward along `Subtype.val` recovers
`uniformMeasure Γ Y`. -/
theorem map_subtype_freePartUniformMeasure {Γ Y : Type*} [Group Γ] [Countable Γ] [Infinite Γ]
    [Finite Y] [Nontrivial Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    Measure.map Subtype.val (freePartUniformMeasure Γ Y) = uniformMeasure Γ Y := by
  have : MeasurableEq Y := ⟨DiscreteMeasurableSpace.forall_measurableSet _⟩
  have hX : MeasurableSet (MulAction.freePart Γ (ShiftSpace Γ Y)) := freePart_measurableSet
  have hcompl : uniformMeasure Γ Y (MulAction.freePart Γ (ShiftSpace Γ Y))ᶜ = 0 := by
    rw [measure_compl hX (measure_ne_top _ _), freePart_uniformMeasure_eq_one, measure_univ,
      tsub_self]
  ext B hB
  rw [Measure.map_apply measurable_subtype_coe hB, freePartUniformMeasure,
    Measure.comap_apply Subtype.val Subtype.coe_injective (fun _ ↦ hX.subtype_image) _
      (hB.preimage measurable_subtype_coe)]
  have hae : (Subtype.val '' (Subtype.val ⁻¹' B : Set (MulAction.freePart Γ (ShiftSpace Γ Y)))) =ᵐ[
      uniformMeasure Γ Y] B := by
    filter_upwards [mem_ae_iff.mpr hcompl] with z hz
    exact ⟨fun ⟨_, hm, hxz⟩ ↦ hxz ▸ hm, fun hm ↦ ⟨⟨z, hz⟩, hm, rfl⟩⟩
  exact measure_congr hae

/-- On a countably infinite group `Γ` and finite nontrivial alphabet `Y` with measurable
singletons, `freePartUniformMeasure Γ Y` is a probability measure. -/
instance instIsProbabilityMeasureFreePartUniformMeasure {Γ Y : Type*} [Group Γ] [Countable Γ]
    [Infinite Γ] [Finite Y] [Nontrivial Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    IsProbabilityMeasure (freePartUniformMeasure Γ Y) where
  measure_univ := by
    have : MeasurableEq Y := ⟨DiscreteMeasurableSpace.forall_measurableSet _⟩
    have hX : MeasurableSet (MulAction.freePart Γ (ShiftSpace Γ Y)) := freePart_measurableSet
    rw [freePartUniformMeasure,
      Measure.comap_apply Subtype.val Subtype.coe_injective (fun _ ↦ hX.subtype_image) _ .univ,
      Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact freePart_uniformMeasure_eq_one

/-- `freePartUniformMeasure Γ Y` is invariant under the restricted right shift action of `Γ`. -/
instance instSMulInvariantFreePartUniformMeasure {Γ Y : Type*} [Group Γ] [Countable Γ]
    [Finite Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    SMulInvariantMeasure Γ (MulAction.freePart Γ (ShiftSpace Γ Y))
      (freePartUniformMeasure Γ Y) where
  measure_preimage_smul g s hs := by
    have : MeasurableEq Y := ⟨DiscreteMeasurableSpace.forall_measurableSet _⟩
    have hX : MeasurableSet (MulAction.freePart Γ (ShiftSpace Γ Y)) := freePart_measurableSet
    rw [freePartUniformMeasure,
      Measure.comap_apply Subtype.val Subtype.coe_injective (fun _ ↦ hX.subtype_image) _
        (hs.preimage (measurable_const_smul g)),
      Measure.comap_apply Subtype.val Subtype.coe_injective (fun _ ↦ hX.subtype_image) _ hs]
    have himg : Subtype.val '' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (Subtype.val '' s) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨g • x, hx, rfl⟩
      · rintro ⟨y, hy, hyz⟩
        change y.1 = g • z at hyz
        have hgz : g • z ∈ MulAction.freePart Γ (ShiftSpace Γ Y) := hyz ▸ y.2
        have hz : z ∈ MulAction.freePart Γ (ShiftSpace Γ Y) := by
          simpa [inv_smul_smul] using MulAction.freePart_smul_mem g⁻¹ hgz
        refine ⟨⟨z, hz⟩, ?_, rfl⟩
        simpa [show g • (⟨z, hz⟩ : MulAction.freePart Γ (ShiftSpace Γ Y)) = y from
          Subtype.ext hyz.symm] using hy
    rw [himg]; exact measure_preimage_smul (uniformMeasure Γ Y) g (Subtype.val '' s)

/-- On a countably infinite group `Γ` and finite nontrivial alphabet `Y` with measurable
singletons, the restricted action on `(MulAction.freePart Γ (ShiftSpace Γ Y),
freePartUniformMeasure Γ Y)` is mod-zero measurably conjugate to `(ShiftSpace Γ Y,
uniformMeasure Γ Y)`. -/
theorem isModZeroConjugate_freePartUniformMeasure {Γ Y : Type*} [Group Γ] [Countable Γ]
    [Infinite Γ] [Finite Y] [Nontrivial Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    MulAction.IsModZeroConjugate Γ (freePartUniformMeasure Γ Y) (uniformMeasure Γ Y) := by
  have : MeasurableEq Y := ⟨DiscreteMeasurableSpace.forall_measurableSet _⟩
  rw [← map_subtype_freePartUniformMeasure]
  exact isModZeroConjugate_map_of_measurableEmbedding (freePartUniformMeasure Γ Y)
    (MeasurableEmbedding.subtype_coe freePart_measurableSet) (fun _ _ ↦ rfl)

end ShiftSpace

/-- On a countably infinite group `Γ` admitting Følner sets and `2 ≤ n`, restricting
`ShiftSpace.uniformMeasure Γ (Fin n)` to the conull free part preserves amenable Kolmogorov–Sinai
entropy `log n`. -/
theorem shiftSpace_freePartUniformMeasure_entropy {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ]
    (hΓ : TauCeti.HasFoelnerSets Γ) {n : ℕ} (hn : 2 ≤ n) :
    MeasureTheory.amenableKSEntropy Γ (ShiftSpace.freePartUniformMeasure Γ (Fin n)) =
      ENNReal.ofReal (Real.log n) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [MeasureTheory.amenableKSEntropy_congr ShiftSpace.isModZeroConjugate_freePartUniformMeasure]
  exact shiftSpace_uniformMeasure_entropy hΓ (by omega)

end FreePartAndEmbeddingEntropy

section AmenableLowerBounds

private lemma cardinal_le_of_lt_natCast_succ {κ : Cardinal.{0}} {k : ℕ}
    (h : κ < ((k + 1 : ℕ) : Cardinal.{0})) : κ ≤ (k : Cardinal.{0}) := by
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp (h.trans (Cardinal.natCast_lt_aleph0))
  have hm : m < k + 1 := Nat.cast_lt.mp h
  exact Nat.cast_le.mpr (by omega)

/-- For any countably infinite group `Γ` admitting Følner sets, subset `S : Set Γ`, and `2 ≤ n`,
the Borel distinguishing number of `MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))` is
at least `n`. -/
theorem amenable_lower_bound_one {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ]
    (hΓ : TauCeti.HasFoelnerSets Γ) (S : Set Γ) {n : ℕ} (hn : 2 ≤ n) :
    (n : Cardinal.{0}) ≤
      (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))).borelDistinguishingNumber := by
  by_contra! hlt
  have hle := cardinal_le_of_lt_natCast_succ
    (k := n - 1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)])
  obtain ⟨f, hf⟩ := SimpleGraph.borelDistinguishingNumber_le_natCast_iff.mp hle
  let φ := symbolicFactorMap (Γ := Γ) f
  have hφ_emb := measurableEmbedding_symbolicFactorMap_of_freePartSchreierGraph hf
  have hφ_eq := symbolicFactorMap_smul (Γ := Γ) f
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let μ := ShiftSpace.freePartUniformMeasure Γ (Fin n)
  let ν := Measure.map φ μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_map_of_measurable μ hφ_emb.measurable
  have : SMulInvariantMeasure Γ (ShiftSpace Γ (Fin (n - 1))) ν :=
    MeasureTheory.smulInvariantMeasure_map μ φ hφ_eq hφ_emb.measurable
  have hν_ent : MeasureTheory.amenableKSEntropy Γ ν = ENNReal.ofReal (Real.log n) :=
    (amenableKSEntropy_map_of_measurableEmbedding μ hφ_emb hφ_eq).trans
      (shiftSpace_freePartUniformMeasure_entropy hΓ hn)
  have hle_ent := shiftSpace_amenableKSEntropy_le_log hΓ (by omega : 1 ≤ n - 1) ν
  rw [hν_ent, ENNReal.ofReal_le_ofReal_iff (Real.log_natCast_nonneg (n - 1))] at hle_ent
  exact not_le_of_gt
    (Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_lt.mpr (by omega)))
    hle_ent

/-- If `Γ` is a countably infinite group admitting Følner sets, `S` is a symmetric generating set
with `CayleyAutOrigin Γ S` nontrivial, and `2 ≤ n`, then the Borel distinguishing number of
`MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))` is at least `n + 1`. -/
theorem amenable_lower_bound_two {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ]
    (hΓ : TauCeti.HasFoelnerSets Γ) {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    (hAut : Nontrivial (CayleyAutOrigin Γ S)) {n : ℕ} (hn : 2 ≤ n) :
    ((n + 1 : ℕ) : Cardinal.{0}) ≤
      (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))).borelDistinguishingNumber := by
  by_contra! hlt
  obtain ⟨f, hf⟩ :=
    SimpleGraph.borelDistinguishingNumber_le_natCast_iff.mp (cardinal_le_of_lt_natCast_succ hlt)
  let φ := symbolicFactorMap (Γ := Γ) f
  have hφ_emb := measurableEmbedding_symbolicFactorMap_of_freePartSchreierGraph hf
  have hφ_eq := symbolicFactorMap_smul (Γ := Γ) f
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have : NeZero n := ⟨by omega⟩
  let μ := ShiftSpace.freePartUniformMeasure Γ (Fin n)
  let ν := Measure.map φ μ
  let lam := ShiftSpace.uniformMeasure Γ (Fin n)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_map_of_measurable μ hφ_emb.measurable
  have : SMulInvariantMeasure Γ (ShiftSpace Γ (Fin n)) ν :=
    MeasureTheory.smulInvariantMeasure_map μ φ hφ_eq hφ_emb.measurable
  have hν_ent : MeasureTheory.amenableKSEntropy Γ ν = ENNReal.ofReal (Real.log n) :=
    (amenableKSEntropy_map_of_measurableEmbedding μ hφ_emb hφ_eq).trans
      (shiftSpace_freePartUniformMeasure_entropy hΓ hn)
  have hν_eq : ν = lam := (measure_uniqueness hΓ (by omega) ν).mp hν_ent
  let A : Set (ShiftSpace Γ (Fin n)) := Set.range φ
  have hA_meas : MeasurableSet A := hφ_emb.measurableSet_range
  have hlam_Ac : lam Aᶜ = 0 := by
    have hlam_A : lam A = 1 := by
      rw [← hν_eq, Measure.map_apply hφ_emb.measurable hA_meas, Set.preimage_range, measure_univ]
    rw [measure_compl hA_meas (measure_ne_top lam A), hlam_A, measure_univ, tsub_self]
  have ⟨γ, hγ⟩ := exists_ne (1 : CayleyAutOrigin Γ S)
  have himg_eq : (γ • ·) '' A = (fun α : ShiftSpace Γ (Fin n) ↦ γ⁻¹ • α) ⁻¹' A := by
    ext α; exact ⟨fun ⟨β, hβ, hβα⟩ ↦ by simpa [← hβα] using hβ,
      fun h ↦ ⟨γ⁻¹ • α, h, smul_inv_smul γ α⟩⟩
  have hlam_γAc : lam ((γ • ·) '' A)ᶜ = 0 := by
    rw [himg_eq, ← Set.preimage_compl,
      (CayleyAutOrigin.measurePreserving_smul γ⁻¹).measure_preimage hA_meas.compl.nullMeasurableSet]
    exact hlam_Ac
  have hinter_compl : lam (A ∩ (γ • ·) '' A)ᶜ = 0 := by
    rw [Set.compl_inter]; exact measure_union_null hlam_Ac hlam_γAc
  obtain ⟨_, hdisj⟩ :=
    (isBorelDistinguishingColoring_freePartSchreierGraph_iff_pairwise_disjoint hS hf.measurable).mp
      hf
  have h1γ : Disjoint A ((γ • ·) '' A) := by simpa using hdisj hγ.symm
  rw [Set.disjoint_iff_inter_eq_empty.mp h1γ, Set.compl_empty, measure_univ] at hinter_compl
  exact one_ne_zero hinter_compl

/-- For any countably infinite group `Γ` admitting Følner sets, symmetric generating set `S`, and
`2 ≤ n`, the Borel distinguishing number of
`MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))` is at least `n`, and at least `n + 1`
when `CayleyAutOrigin Γ S` is nontrivial. -/
theorem amenable_lower_bound {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ]
    (hΓ : TauCeti.HasFoelnerSets Γ) {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    {n : ℕ} (hn : 2 ≤ n) :
    (n : Cardinal.{0}) ≤
      (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))).borelDistinguishingNumber ∧
    (Nontrivial (CayleyAutOrigin Γ S) →
      ((n + 1 : ℕ) : Cardinal.{0}) ≤
        (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))).borelDistinguishingNumber) :=
  ⟨amenable_lower_bound_one hΓ S hn, fun hAut ↦ amenable_lower_bound_two hΓ hS hAut hn⟩

/-- If `Γ` is a countably infinite group admitting Følner sets, `S` is a symmetric generating set
with `CayleyAutOrigin Γ S` a subsingleton, and `2 ≤ n`, then the Borel distinguishing number of
`MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))` equals `n`. -/
theorem amenable_dichotomy_trivial {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ]
    (hΓ : TauCeti.HasFoelnerSets Γ) {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    (htriv : Subsingleton (CayleyAutOrigin Γ S)) {n : ℕ} (hn : 2 ≤ n) :
    (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))).borelDistinguishingNumber =
      (n : Cardinal.{0}) :=
  le_antisymm (trivial_cayleyAutOrigin_distinguishing_le hS htriv n)
    (amenable_lower_bound_one hΓ S hn)

/-- Dichotomy for the Borel distinguishing number of
`MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))` (`2 ≤ n`) over a countably infinite
group `Γ` admitting Følner sets with symmetric generating set `S`: it equals `n` if
`CayleyAutOrigin Γ S` is a subsingleton, and is at least `n + 1` if `CayleyAutOrigin Γ S` is
nontrivial. -/
theorem amenable_dichotomy {Γ : Type*} [Group Γ] [Countable Γ] [Infinite Γ]
    (hΓ : TauCeti.HasFoelnerSets Γ) {S : Set Γ} (hS : Group.IsSymmetricGeneratingSet S)
    {n : ℕ} (hn : 2 ≤ n) :
    (Subsingleton (CayleyAutOrigin Γ S) →
      (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))).borelDistinguishingNumber =
        (n : Cardinal.{0})) ∧
    (Nontrivial (CayleyAutOrigin Γ S) →
      ((n + 1 : ℕ) : Cardinal.{0}) ≤
        (MulAction.freePartSchreierGraph Γ S (ShiftSpace Γ (Fin n))).borelDistinguishingNumber) :=
  ⟨fun htriv ↦ amenable_dichotomy_trivial hΓ hS htriv hn,
    fun hAut ↦ amenable_lower_bound_two hΓ hS hAut hn⟩

end AmenableLowerBounds

end Papers.arxiv_2609_15003
