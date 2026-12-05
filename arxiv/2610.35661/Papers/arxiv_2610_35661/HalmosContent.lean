module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "The Riesz representation
   in submetric spaces and its probabilistic aspects", arXiv:2610.35661,
   https://arxiv.org/abs/2610.35661. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Content
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2610_35661.Submetric

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Halmos' Content, Tight Measures, and Random Elements in Submetric Spaces

This module formalizes Appendices A, B, and C of Adam Jakubowski, *"The Riesz representation in
submetric spaces and its probabilistic aspects"* (`arXiv:2610.35661`).

## Main declarations

* `TauContent`: real-valued bounded monotone subadditive set function on compact sets of a
  topological space, additive on disjoint compact sets, together with its bridge
  `TauContent.toMathlibContent` to `MeasureTheory.Content`.
* `TauContent.innerContent`, `TauContent.outerMeasure`, `thinMeasurableSpace`, and
  `TauContent.thinMeasure`: Halmos' inner content, outer measure, thin `σ`-algebra
  `σ(K_τ)`, and finite measure generated on `thinMeasurableSpace` in a Hausdorff space.
* `isTightMeasureSet_iff_ofReal`, `isTightMeasureSet_thin_iff_iSup_eq_one`,
  `isTightMeasureSet_borel_iff_iSup_eq_one`, and
  `exists_unique_tauRegular_tauRadon_extension`: characterizations of `τ`-tightness and
  existence and uniqueness of the `τ`-tight, `τ`-regular, and `τ`-Radon Borel probability
  extension of a tight probability measure on `thinMeasurableSpace` in a submetric space.
* `universallyCompactMeasurableSpace`, `SubmetricRandomElement`,
  `submetricRandomElement_measurable_completion_universallyCompact`, and
  `submetricRandomElement_measurable_completion_borel`: measurability of tight
  `σ(K_τ)`-random elements in a submetric space with respect to the `ℙ`-completion of the
  domain `σ`-algebra and both the universally compact `σ`-algebra and the Borel `σ`-algebra.

## Source correspondence

* Appendix A: Definition `\ref{halmcont}` (`TauContent`), Remark on empty set
  (`TauContent.apply_bot`), Definition `\ref{inncont}` (`TauContent.innerContent`), Theorem A
  (`TauContent.innerContent_bot`, `TauContent.innerContent_mono`, `TauContent.innerContent_iSup_le`,
  `TauContent.innerContent_iSup_disjoint`), Definition `\ref{outmeas}` (`TauContent.outerMeasure`),
  Theorem `\ref{outhalm}` (`TauContent.outerMeasure_opens`, `TauContent.le_outerMeasure_compacts`),
  Theorem `\ref{halm}` (`TauContent.measurableSet_caratheodory_iff_opens`,
  `TauContent.measurableSet_caratheodory_of_isCompact`), and Theorem `\ref{apmain}`
  (`thinMeasurableSpace`, `TauContent.thinMeasure`, `TauContent.le_thinMeasure_compact`).
* Appendix B: tightness characterizations and Proposition `\ref{prop: unif}`
  (`exists_unique_tauRegular_tauRadon_extension`).
* Appendix C: `SubmetricRandomElement`, `universallyCompactMeasurableSpace`,
  and Appendix C Theorem (`submetricRandomElement_measurable_completion_universallyCompact`,
  `submetricRandomElement_measurable_completion_borel`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_35661

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Function NNReal Topology

noncomputable section

/-! ### Appendix A: Halmos' content in Hausdorff spaces -/

/-- A `τ`-content on a topological space `X` is a nonnegative, uniformly bounded, monotone,
finitely subadditive function on compact sets of `X` that is additive on disjoint compact sets. -/
structure TauContent (X : Type*) [TopologicalSpace X] where
  /-- Underlying real-valued set function on compact subsets. -/
  toFun : Compacts X → ℝ
  /-- Nonnegativity of a `τ`-content. -/
  nonneg' : ∀ K : Compacts X, 0 ≤ toFun K
  /-- Uniform upper boundedness (`sup_{K ∈ K_τ} λ(K) < +∞`). -/
  bddAbove' : BddAbove (Set.range toFun)
  /-- Monotonicity with respect to inclusion of compact sets. -/
  mono' : ∀ K₁ K₂ : Compacts X, (K₁ : Set X) ⊆ K₂ → toFun K₁ ≤ toFun K₂
  /-- Finite subadditivity on compact unions. -/
  sup_le' : ∀ K₁ K₂ : Compacts X, toFun (K₁ ⊔ K₂) ≤ toFun K₁ + toFun K₂
  /-- Finite additivity on disjoint compact sets. -/
  sup_disjoint' : ∀ K₁ K₂ : Compacts X,
    Disjoint (K₁ : Set X) K₂ → toFun (K₁ ⊔ K₂) = toFun K₁ + toFun K₂

namespace TauContent

section Basic

variable {X : Type*} [TopologicalSpace X]

instance instFunLikeCompactsReal : FunLike (TauContent X) (Compacts X) ℝ where
  coe lam := lam.toFun
  coe_injective lam₁ lam₂ h := by
    cases lam₁
    cases lam₂
    congr

@[ext]
theorem ext {lam₁ lam₂ : TauContent X} (h : ∀ K : Compacts X, lam₁ K = lam₂ K) : lam₁ = lam₂ :=
  DFunLike.ext lam₁ lam₂ h

variable (lam : TauContent X)

/-- Evaluation of a `τ`-content is nonnegative. -/
theorem apply_nonneg (K : Compacts X) : 0 ≤ lam K :=
  lam.nonneg' K

/-- The range of a `τ`-content is bounded above. -/
theorem bddAbove : BddAbove (Set.range lam) :=
  lam.bddAbove'

/-- Monotonicity of a `τ`-content with respect to set inclusion. -/
theorem mono {K₁ K₂ : Compacts X} (h : (K₁ : Set X) ⊆ K₂) : lam K₁ ≤ lam K₂ :=
  lam.mono' K₁ K₂ h

/-- Subadditivity of a `τ`-content on unions of two compact sets. -/
theorem sup_le (K₁ K₂ : Compacts X) : lam (K₁ ⊔ K₂) ≤ lam K₁ + lam K₂ :=
  lam.sup_le' K₁ K₂

/-- Additivity of a `τ`-content on disjoint compact sets. -/
theorem sup_disjoint {K₁ K₂ : Compacts X} (h : Disjoint (K₁ : Set X) K₂) :
    lam (K₁ ⊔ K₂) = lam K₁ + lam K₂ :=
  lam.sup_disjoint' K₁ K₂ h

/-- Every `τ`-content vanishes on the empty compact set. -/
@[simp]
theorem apply_bot : lam ⊥ = 0 := by
  have h := lam.sup_disjoint (K₁ := ⊥) (K₂ := ⊥) disjoint_bot_left
  rw [bot_sup_eq] at h
  linarith

/-- Every value `lam K` is bounded above by the global supremum `sSup (Set.range lam)`. -/
theorem le_sSup_range (K : Compacts X) : lam K ≤ sSup (Set.range lam) :=
  le_csSup lam.bddAbove ⟨K, rfl⟩

/-- The global supremum of a `τ`-content is nonnegative. -/
theorem sSup_range_nonneg : 0 ≤ sSup (Set.range lam) :=
  (lam.apply_nonneg ⊥).trans (lam.le_sSup_range ⊥)

/-- Canonical conversion of a real-valued `TauContent` into Mathlib's `MeasureTheory.Content`. -/
def toMathlibContent : MeasureTheory.Content X where
  toFun K := Real.toNNReal (lam K)
  mono' _ _ h := Real.toNNReal_mono (lam.mono h)
  sup_disjoint' K₁ K₂ h _ _ := by
    rw [lam.sup_disjoint h, Real.toNNReal_add (lam.apply_nonneg K₁) (lam.apply_nonneg K₂)]
  sup_le' K₁ K₂ :=
    (Real.toNNReal_mono (lam.sup_le K₁ K₂)).trans_eq
      (Real.toNNReal_add (lam.apply_nonneg K₁) (lam.apply_nonneg K₂))

@[simp]
theorem toMathlibContent_apply (K : Compacts X) :
    lam.toMathlibContent K = ENNReal.ofReal (lam K) := by
  unfold toMathlibContent
  rfl

/-- The inner `τ`-content induced by `lam` on open subsets of `X`. -/
def innerContent (U : Opens X) : ℝ :=
  sSup {r : ℝ | ∃ K : Compacts X, (K : Set X) ⊆ U ∧ r = lam K}

/-- Defining formula for `TauContent.innerContent`. -/
theorem innerContent_def (U : Opens X) :
    lam.innerContent U = sSup {r : ℝ | ∃ K : Compacts X, (K : Set X) ⊆ U ∧ r = lam K} := by
  unfold innerContent
  rfl

private theorem innerContent_set_nonempty (U : Opens X) :
    {r : ℝ | ∃ K : Compacts X, (K : Set X) ⊆ U ∧ r = lam K}.Nonempty :=
  ⟨0, ⊥, by simp, lam.apply_bot.symm⟩

private theorem innerContent_set_bddAbove (U : Opens X) :
    BddAbove {r : ℝ | ∃ K : Compacts X, (K : Set X) ⊆ U ∧ r = lam K} := by
  refine ⟨sSup (Set.range lam), ?_⟩
  rintro r ⟨K, -, rfl⟩
  exact lam.le_sSup_range K

/-- The inner `τ`-content of an open set is nonnegative. -/
theorem innerContent_nonneg (U : Opens X) : 0 ≤ lam.innerContent U :=
  le_csSup (lam.innerContent_set_bddAbove U) ⟨⊥, by simp, lam.apply_bot.symm⟩

/-- The inner `τ`-content of any open set is bounded above by `sSup (Set.range lam)`. -/
theorem innerContent_le_sSup_range (U : Opens X) :
    lam.innerContent U ≤ sSup (Set.range lam) := by
  refine csSup_le (lam.innerContent_set_nonempty U) ?_
  rintro r ⟨K, -, rfl⟩
  exact lam.le_sSup_range K

/-- For every compact subset `K ⊆ U`, `lam K ≤ lam.innerContent U`. -/
theorem le_innerContent {K : Compacts X} {U : Opens X} (hKU : (K : Set X) ⊆ U) :
    lam K ≤ lam.innerContent U :=
  le_csSup (lam.innerContent_set_bddAbove U) ⟨K, hKU, rfl⟩

/-- Compatibility between `TauContent.innerContent` and `MeasureTheory.Content.innerContent`. -/
theorem ofReal_innerContent (U : Opens X) :
    ENNReal.ofReal (lam.innerContent U) = lam.toMathlibContent.innerContent U := by
  refine le_antisymm ?_ ?_
  · have htop : lam.toMathlibContent.innerContent U ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := sSup (Set.range lam))) ?_
      refine iSup₂_le fun K _ ↦ ?_
      rw [lam.toMathlibContent_apply]
      exact ENNReal.ofReal_le_ofReal (lam.le_sSup_range K)
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine csSup_le (lam.innerContent_set_nonempty U) ?_
    rintro r ⟨K, hKU, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal htop, ← lam.toMathlibContent_apply]
    exact lam.toMathlibContent.le_innerContent K U hKU
  · refine iSup₂_le fun K hKU ↦ ?_
    rw [lam.toMathlibContent_apply]
    exact ENNReal.ofReal_le_ofReal (lam.le_innerContent hKU)

/-- The inner `τ`-content vanishes on the empty open set. -/
@[simp]
theorem innerContent_bot : lam.innerContent ⊥ = 0 := by
  have h : ENNReal.ofReal (lam.innerContent ⊥) = 0 := by
    rw [lam.ofReal_innerContent, lam.toMathlibContent.innerContent_bot]
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (lam.innerContent_nonneg ⊥)

/-- Monotonicity of the inner `τ`-content on open sets. -/
theorem innerContent_mono {U V : Opens X} (hUV : (U : Set X) ⊆ V) :
    lam.innerContent U ≤ lam.innerContent V := by
  rw [← ENNReal.ofReal_le_ofReal_iff (lam.innerContent_nonneg V),
    lam.ofReal_innerContent, lam.ofReal_innerContent]
  exact lam.toMathlibContent.innerContent_mono U.isOpen V.isOpen hUV

private lemma disjoint_finset_sup_compacts {ι : Type*} {t : Finset ι} {K : ι → Compacts X}
    {A : Set X} (h : ∀ i ∈ t, Disjoint A (K i : Set X)) :
    Disjoint A ((t.sup K : Compacts X) : Set X) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    rw [Finset.sup_insert, Compacts.coe_sup]
    exact disjoint_sup_right.mpr
      ⟨h b (Finset.mem_insert_self b s), ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩

private theorem finset_sum_compact_eq {s : Finset ℕ} {U : ℕ → Opens X}
    (hdisj : Pairwise (Disjoint on fun n ↦ (U n : Set X)))
    {K : ℕ → Compacts X} (hKU : ∀ i ∈ s, (K i : Set X) ⊆ U i) :
    ∑ i ∈ s, lam (K i) = lam (s.sup K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert,
      ih (fun i hi ↦ hKU i (Finset.mem_insert_of_mem hi))]
    refine (lam.sup_disjoint ?_).symm
    refine disjoint_finset_sup_compacts fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    exact (hdisj hne).mono (hKU a (Finset.mem_insert_self a t))
      (hKU i (Finset.mem_insert_of_mem hi))

private theorem finset_sum_innerContent_le {s : Finset ℕ} {U : ℕ → Opens X}
    (hdisj : Pairwise (Disjoint on fun n ↦ (U n : Set X))) {C : ℝ}
    (hC : ∀ K : ℕ → Compacts X, (∀ i ∈ s, (K i : Set X) ⊆ U i) → lam (s.sup K) ≤ C) :
    ∑ i ∈ s, lam.innerContent (U i) ≤ C := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := hC (fun _ ↦ ⊥) (by simp)
    simpa using h0
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, ← le_sub_iff_add_le]
    refine csSup_le (lam.innerContent_set_nonempty (U a)) ?_
    rintro r ⟨Ka, hKa, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine ih fun K hKt ↦ ?_
    rw [le_sub_iff_add_le, add_comm]
    let K' : ℕ → Compacts X := fun i ↦ if i = a then Ka else K i
    have hK' : ∀ i ∈ insert a t, (K' i : Set X) ⊆ U i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa [K'] using hKa
      · have hne : i ≠ a := fun h ↦ ha (h ▸ hit)
        simpa [K', hne] using hKt i hit
    have hbound := hC K' hK'
    rw [← lam.finset_sum_compact_eq hdisj hK', Finset.sum_insert ha] at hbound
    have hKa_eq : lam (K' a) = lam Ka := by simp [K']
    have ht_eq : ∑ i ∈ t, lam (K' i) = ∑ i ∈ t, lam (K i) := by
      refine Finset.sum_congr rfl fun i hit ↦ ?_
      have hne : i ≠ a := fun h ↦ ha (h ▸ hit)
      simp [K', hne]
    rw [hKa_eq, ht_eq, lam.finset_sum_compact_eq hdisj hKt] at hbound
    exact hbound

/-- For any pairwise disjoint sequence of open sets, the sequence of inner `τ`-contents is
summable. -/
theorem summable_innerContent_of_pairwise_disjoint {U : ℕ → Opens X}
    (hdisj : Pairwise (Disjoint on fun n ↦ (U n : Set X))) :
    Summable (fun n ↦ lam.innerContent (U n)) := by
  refine summable_of_sum_le (c := sSup (Set.range lam))
    (fun n ↦ lam.innerContent_nonneg (U n)) fun s ↦ ?_
  exact lam.finset_sum_innerContent_le hdisj fun K _ ↦ lam.le_sSup_range (s.sup K)

/-- Countable subadditivity of the inner `τ`-content in `ℝ≥0∞` on Hausdorff spaces. -/
theorem innerContent_iSup_le_ennreal [T2Space X] (U : ℕ → Opens X) :
    ENNReal.ofReal (lam.innerContent (⨆ n, U n)) ≤
      ∑' n, ENNReal.ofReal (lam.innerContent (U n)) := by
  simp_rw [lam.ofReal_innerContent]
  exact lam.toMathlibContent.innerContent_iSup_nat U

/-- Countable subadditivity of the real-valued inner `τ`-content on Hausdorff spaces when the
series of inner contents is summable. -/
theorem innerContent_iSup_le [T2Space X] (U : ℕ → Opens X)
    (hsum : Summable (fun n ↦ lam.innerContent (U n))) :
    lam.innerContent (⨆ n, U n) ≤ ∑' n, lam.innerContent (U n) := by
  have hnn : ∀ n, 0 ≤ lam.innerContent (U n) := fun n ↦ lam.innerContent_nonneg (U n)
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn), ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact lam.innerContent_iSup_le_ennreal U

/-- Countable additivity of the inner `τ`-content on pairwise disjoint open sets in a Hausdorff
space. -/
theorem innerContent_iSup_disjoint [T2Space X] {U : ℕ → Opens X}
    (hdisj : Pairwise (Disjoint on fun n ↦ (U n : Set X))) :
    lam.innerContent (⨆ n, U n) = ∑' n, lam.innerContent (U n) := by
  have hsum := lam.summable_innerContent_of_pairwise_disjoint hdisj
  refine le_antisymm (lam.innerContent_iSup_le U hsum) ?_
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  refine lam.finset_sum_innerContent_le hdisj fun K hKU ↦ ?_
  refine lam.le_innerContent ?_
  rw [Compacts.coe_finset_sup, Opens.coe_iSup]
  exact Finset.sup_le fun i hi ↦ (hKU i hi).trans (Set.subset_iUnion (fun n ↦ (U n : Set X)) i)

/-- The outer measure on `X` induced by a `τ`-content `lam`. -/
def outerMeasure : MeasureTheory.OuterMeasure X :=
  lam.toMathlibContent.outerMeasure

/-- Defining formula relating `TauContent.outerMeasure` to `MeasureTheory.Content.outerMeasure`. -/
theorem outerMeasure_def :
    lam.outerMeasure = lam.toMathlibContent.outerMeasure := by
  unfold outerMeasure
  rfl

/-- Characterization of `TauContent.outerMeasure` as an infimum over open supersets. -/
theorem outerMeasure_apply_eq_iInf [T2Space X] (E : Set X) :
    lam.outerMeasure E =
      ⨅ (U : Opens X) (_ : E ⊆ U), ENNReal.ofReal (lam.innerContent U) := by
  rw [outerMeasure_def, lam.toMathlibContent.outerMeasure_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun U ↦ le_iInf fun hEU ↦ ?_
    rw [lam.ofReal_innerContent]
    exact iInf₂_le_of_le (U : Set X) U.isOpen (iInf_le _ hEU)
  · refine le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun hEU ↦ ?_
    refine iInf₂_le_of_le ⟨U, hU⟩ hEU ?_
    rw [lam.ofReal_innerContent]

/-- On open sets of a Hausdorff space, `lam.outerMeasure` agrees with `lam.innerContent`. -/
theorem outerMeasure_opens [T2Space X] (U : Opens X) :
    lam.outerMeasure U = ENNReal.ofReal (lam.innerContent U) := by
  rw [outerMeasure_def, lam.toMathlibContent.outerMeasure_opens U, lam.ofReal_innerContent]

/-- On compact sets of a Hausdorff space, `lam.outerMeasure` dominates `lam`. -/
theorem le_outerMeasure_compacts [T2Space X] (K : Compacts X) :
    ENNReal.ofReal (lam K) ≤ lam.outerMeasure K := by
  rw [outerMeasure_def, ← lam.toMathlibContent_apply]
  exact lam.toMathlibContent.le_outerMeasure_compacts K

/-- Carathéodory measurability criterion for `lam.outerMeasure` tested against open sets in a
Hausdorff space. -/
theorem measurableSet_caratheodory_iff_opens [T2Space X] (E : Set X) :
    MeasurableSet[lam.outerMeasure.caratheodory] E ↔
      ∀ U : Opens X, lam.outerMeasure (U ∩ E) + lam.outerMeasure (U \ E) ≤ lam.outerMeasure U :=
  lam.toMathlibContent.outerMeasure_caratheodory E

/-- Every compact subset of a Hausdorff space is Carathéodory measurable for `lam.outerMeasure`. -/
theorem measurableSet_caratheodory_of_isCompact [T2Space X] {K : Set X} (hK : IsCompact K) :
    MeasurableSet[lam.outerMeasure.caratheodory] K := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact lam.toMathlibContent.borel_le_caratheodory K hK.isClosed.measurableSet

end Basic

end TauContent

/-- The thin `σ`-algebra `σ(K_τ)` generated by all compact subsets of a topological space `X`. -/
@[instance_reducible]
def thinMeasurableSpace (X : Type*) [TopologicalSpace X] : MeasurableSpace X :=
  MeasurableSpace.generateFrom {K : Set X | IsCompact K}

/-- Defining formula for `thinMeasurableSpace`. -/
theorem thinMeasurableSpace_def (X : Type*) [TopologicalSpace X] :
    thinMeasurableSpace X = MeasurableSpace.generateFrom {K : Set X | IsCompact K} := by
  unfold thinMeasurableSpace
  rfl

/-- Every compact subset of `X` is measurable in `thinMeasurableSpace X`. -/
theorem measurableSet_thin_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) : MeasurableSet[thinMeasurableSpace X] K :=
  MeasurableSpace.measurableSet_generateFrom hK

/-- In a Hausdorff space, the thin `σ`-algebra `σ(K_τ)` is contained in the Borel `σ`-algebra. -/
theorem thinMeasurableSpace_le_borel {X : Type*} [TopologicalSpace X] [T2Space X] :
    thinMeasurableSpace X ≤ borel X := by
  refine MeasurableSpace.generateFrom_le fun K (hK : IsCompact K) ↦ ?_
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact hK.isClosed.measurableSet

namespace TauContent

variable {X : Type*} [TopologicalSpace X] [T2Space X] (lam : TauContent X)

/-- Every set in `thinMeasurableSpace X` is Carathéodory measurable for `lam.outerMeasure`. -/
theorem thinMeasurableSpace_le_caratheodory :
    thinMeasurableSpace X ≤ lam.outerMeasure.caratheodory :=
  MeasurableSpace.generateFrom_le fun _ (hK : IsCompact _) ↦
    lam.measurableSet_caratheodory_of_isCompact hK

/-- The finite measure on `thinMeasurableSpace X` generated by a `τ`-content `lam` in a
Hausdorff space. -/
def thinMeasure : @MeasureTheory.Measure X (thinMeasurableSpace X) :=
  @MeasureTheory.OuterMeasure.toMeasure X (thinMeasurableSpace X)
    lam.outerMeasure lam.thinMeasurableSpace_le_caratheodory

/-- Evaluation of `lam.thinMeasure` on thin measurable sets agrees with `lam.outerMeasure`. -/
theorem thinMeasure_apply {A : Set X} (hA : MeasurableSet[thinMeasurableSpace X] A) :
    lam.thinMeasure A = lam.outerMeasure A :=
  @MeasureTheory.toMeasure_apply X (thinMeasurableSpace X)
    lam.outerMeasure lam.thinMeasurableSpace_le_caratheodory A hA

/-- The measure `lam.thinMeasure` on `thinMeasurableSpace X` is finite. -/
theorem isFiniteMeasure_thinMeasure :
    @MeasureTheory.IsFiniteMeasure X (thinMeasurableSpace X) lam.thinMeasure := by
  refine ⟨?_⟩
  rw [lam.thinMeasure_apply MeasurableSet.univ, ← Opens.coe_top, lam.outerMeasure_opens ⊤]
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (lam.innerContent_le_sSup_range ⊤))
    ENNReal.ofReal_lt_top

/-- On compact sets of a Hausdorff space, `lam.thinMeasure` dominates `lam`. -/
theorem le_thinMeasure_compact (K : Compacts X) :
    ENNReal.ofReal (lam K) ≤ lam.thinMeasure K := by
  rw [lam.thinMeasure_apply (measurableSet_thin_of_isCompact K.isCompact)]
  exact lam.le_outerMeasure_compacts K

end TauContent

/-! ### Appendix B: Tight measures on submetric spaces -/

/-- Characterization of `MeasureTheory.IsTightMeasureSet` using real-valued `ε > 0`. -/
theorem isTightMeasureSet_iff_ofReal {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (S : Set (MeasureTheory.Measure X)) :
    IsTightMeasureSet S ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ Kᶜ ≤ ENNReal.ofReal ε := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    exact h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  · intro h ε hε
    obtain ⟨r, -, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr_real : 0 < r := ENNReal.ofReal_pos.mp hr_pos
    obtain ⟨K, hKc, hKμ⟩ := h r hr_real
    exact ⟨K, hKc, fun μ hμ ↦ (hKμ μ hμ).trans hr_lt.le⟩

/-- Characterization of `MeasureTheory.IsTightMeasureSet {μ}` using real-valued `ε > 0`. -/
theorem isTightMeasureSet_singleton_iff_ofReal {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : MeasureTheory.Measure X) :
    IsTightMeasureSet {μ} ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ μ Kᶜ ≤ ENNReal.ofReal ε := by
  rw [isTightMeasureSet_iff_ofReal]
  simp only [Set.mem_singleton_iff, forall_eq]

/-- Characterization of uniform `τ`-tightness for an indexed family of measures using real-valued
`ε > 0`. -/
theorem isTightMeasureSet_range_iff_ofReal {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ι → MeasureTheory.Measure X) :
    IsTightMeasureSet (Set.range μ) ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ i : ι, μ i Kᶜ ≤ ENNReal.ofReal ε := by
  rw [isTightMeasureSet_iff_ofReal]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

private theorem isTightMeasureSet_singleton_iff_iSup_eq_one_of_measurable
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [IsProbabilityMeasure μ] (hK_meas : ∀ K : Set X, IsCompact K → MeasurableSet K) :
    IsTightMeasureSet {μ} ↔ (⨆ (K : Set X) (_ : IsCompact K), μ K) = 1 := by
  rw [isTightMeasureSet_singleton_iff_ofReal]
  have huniv : μ Set.univ = 1 := MeasureTheory.measure_univ
  have hprob_le : ∀ {S : Set X}, μ S ≤ 1 := fun {S} ↦
    (MeasureTheory.measure_mono (Set.subset_univ S)).trans_eq huniv
  have hcompl : ∀ {K : Set X}, IsCompact K → μ K + μ Kᶜ = 1 := fun {K} hK ↦ by
    rw [← huniv]
    exact MeasureTheory.measure_add_measure_compl (hK_meas K hK)
  constructor
  · intro htight
    refine le_antisymm (iSup₂_le fun K _ ↦ hprob_le) ?_
    refine le_of_forall_lt fun r hr ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0
      obtain ⟨K, hKc, hKμ⟩ := htight (1 / 2) (by norm_num)
      have hsum := hcompl hKc
      have hpos : (0 : ℝ≥0∞) < μ K := by
        by_contra! hle
        have h0 : μ K = 0 := nonpos_iff_eq_zero.mp hle
        rw [h0, zero_add] at hsum
        rw [hsum, ← ENNReal.ofReal_one] at hKμ
        have : (1 : ℝ) ≤ 1 / 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hKμ
        linarith
      exact hpos.trans_le (le_iSup₂_of_le K hKc le_rfl)
    · have hr_lt_top : r ≠ ⊤ := ne_top_of_lt hr
      have hr_lt_one : r.toReal < 1 := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal hr_lt_top ENNReal.one_ne_top).mpr hr
      set ε : ℝ := (1 - r.toReal) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨K, hKc, hKμ⟩ := htight ε hε
      have hsum := hcompl hKc
      have hle : 1 - ENNReal.ofReal ε ≤ μ K := by
        rw [tsub_le_iff_right]
        exact hsum.symm.le.trans (add_le_add_right hKμ (μ K))
      have hr_lt : r < 1 - ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_toReal hr_lt_top, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub 1 hε.le]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (by dsimp [ε]; linarith [hr_lt_one, ENNReal.toReal_nonneg (a := r)])).mpr
          (by dsimp [ε]; linarith [hr_lt_one, ENNReal.toReal_nonneg (a := r)])
      exact (hr_lt.trans_le hle).trans_le (le_iSup₂_of_le K hKc le_rfl)
  · intro hsup ε hε
    by_cases hε1 : 1 ≤ ε
    · refine ⟨∅, isCompact_empty, ?_⟩
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hε1
      exact hprob_le.trans h1
    · push Not at hε1
      have hlt : 1 - ENNReal.ofReal ε < ⨆ (K : Set X) (_ : IsCompact K), μ K := by
        rw [hsup, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hε.le]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
      rw [lt_iSup_iff] at hlt
      rcases hlt with ⟨K, hlt⟩
      rw [lt_iSup_iff] at hlt
      rcases hlt with ⟨hKc, hK⟩
      refine ⟨K, hKc, ?_⟩
      have hsum := hcompl hKc
      have hfin1 : μ K ≠ ⊤ := MeasureTheory.measure_ne_top μ K
      have hfin2 : μ Kᶜ ≠ ⊤ := MeasureTheory.measure_ne_top μ Kᶜ
      have h1_eq : (μ K).toReal + (μ Kᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add hfin1 hfin2, hsum, ENNReal.toReal_one]
      have hsub_ne_top : (1 - ENNReal.ofReal ε : ℝ≥0∞) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      have hK_real : 1 - ε < (μ K).toReal := by
        rw [← ENNReal.toReal_ofReal hε.le, ← ENNReal.toReal_one,
          ← ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hε1.le) ENNReal.one_ne_top]
        exact (ENNReal.toReal_lt_toReal hsub_ne_top hfin1).mpr hK
      rw [← ENNReal.ofReal_toReal hfin2]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A probability measure on `thinMeasurableSpace X` is tight if and only if the supremum of its
values on compact sets equals `1`. -/
theorem isTightMeasureSet_thin_iff_iSup_eq_one {X : Type*} [τ : TopologicalSpace X]
    (μ : @MeasureTheory.Measure X (thinMeasurableSpace X))
    (hμ : @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) μ) :
    @IsTightMeasureSet X (thinMeasurableSpace X) τ {μ} ↔
      (⨆ (K : Set X) (_ : IsCompact K), μ K) = 1 :=
  @isTightMeasureSet_singleton_iff_iSup_eq_one_of_measurable X τ (thinMeasurableSpace X) μ hμ
    fun _ hK ↦ measurableSet_thin_of_isCompact hK

/-- A Borel probability measure on a Hausdorff space is `τ`-tight if and only if the supremum of
its values on compact sets equals `1`. -/
theorem isTightMeasureSet_borel_iff_iSup_eq_one {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    [IsProbabilityMeasure μ] :
    IsTightMeasureSet {μ} ↔ (⨆ (K : Set X) (_ : IsCompact K), μ K) = 1 :=
  isTightMeasureSet_singleton_iff_iSup_eq_one_of_measurable μ fun _ hK ↦ hK.isClosed.measurableSet

private lemma compact_t2_eq_of_le {K : Type*} (τ₁ τ₂ : TopologicalSpace K) (hle : τ₁ ≤ τ₂)
    (hc : @CompactSpace K τ₁) (ht2 : @T2Space K τ₂) : τ₁ = τ₂ := by
  have hcont : @Continuous K K τ₁ τ₂ id := (@continuous_id_iff_le K τ₁ τ₂).mpr hle
  ext s
  constructor
  · intro hs
    have hs_closed : @IsClosed K τ₁ sᶜ := by
      let _ : TopologicalSpace K := τ₁
      exact hs.isClosed_compl
    have hs_comp : @IsCompact K τ₁ sᶜ := by
      let _ : TopologicalSpace K := τ₁
      exact hs_closed.isCompact
    have hs_comp₂ : @IsCompact K τ₂ sᶜ := by
      simpa using @IsCompact.image K K τ₁ τ₂ sᶜ id hs_comp hcont
    have hs_closed₂ : @IsClosed K τ₂ sᶜ := by
      let _ : TopologicalSpace K := τ₂
      exact hs_comp₂.isClosed
    let _ : TopologicalSpace K := τ₂
    simpa using hs_closed₂.isOpen_compl
  · intro hs
    exact @Continuous.isOpen_preimage K K τ₁ τ₂ id hcont s hs

private lemma open_induced_metric_exists {X : Type*} (p : X → Prop) (d : MetricSpace X)
    (s : Set (Subtype p))
    (hs : @IsOpen (Subtype p)
      (@MetricSpace.induced (Subtype p) X Subtype.val
        Subtype.val_injective d).toUniformSpace.toTopologicalSpace s) :
    ∃ t : Set X, @IsOpen X d.toUniformSpace.toTopologicalSpace t ∧ Subtype.val ⁻¹' t = s := by
  let _ : MetricSpace X := d
  let d_sub : MetricSpace (Subtype p) :=
    @MetricSpace.induced (Subtype p) X Subtype.val Subtype.val_injective d
  have hs' : @IsOpen (Subtype p) d_sub.toUniformSpace.toTopologicalSpace s := hs
  have hopen : ∀ x ∈ s, ∃ r > 0, @Metric.ball (Subtype p) d_sub.toPseudoMetricSpace x r ⊆ s :=
    (@Metric.isOpen_iff (Subtype p) d_sub.toPseudoMetricSpace s).mp hs'
  choose r hr_pos hr_sub using hopen
  refine ⟨⋃ x : s, Metric.ball x.1.1 (r x.1 x.2),
    isOpen_iUnion fun _ ↦ Metric.isOpen_ball, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_iUnion, Metric.mem_ball]
  constructor
  · rintro ⟨x, hdist⟩
    exact hr_sub x.1 x.2 hdist
  · intro hy
    exact ⟨⟨y, hy⟩, by simpa using hr_pos y hy⟩

private lemma metric_subtype_top_eq {X : Type*} [τ : TopologicalSpace X]
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace)
    {K : Set X} (hK : IsCompact K) :
    @instTopologicalSpaceSubtype X (· ∈ K) τ =
      (@MetricSpace.induced K X Subtype.val
        Subtype.val_injective d).toUniformSpace.toTopologicalSpace := by
  let τ_sub : TopologicalSpace K := @instTopologicalSpaceSubtype X (· ∈ K) τ
  let d_sub : MetricSpace K := @MetricSpace.induced K X Subtype.val Subtype.val_injective d
  let τ_d : TopologicalSpace K := d_sub.toUniformSpace.toTopologicalSpace
  have hcomp : @CompactSpace K τ_sub := isCompact_iff_compactSpace.mp hK
  have ht2_d : @T2Space K τ_d := by
    let _ : MetricSpace K := d_sub
    infer_instance
  have hle : τ_sub ≤ τ_d := by
    intro s hs
    have hcont_val : @Continuous K X τ_sub d.toUniformSpace.toTopologicalSpace Subtype.val :=
      @Continuous.mk K X τ_sub d.toUniformSpace.toTopologicalSpace Subtype.val fun u hu ↦
        @IsOpen.preimage K X τ_sub τ Subtype.val (@continuous_subtype_val X τ (· ∈ K)) u
          (hd_le u hu)
    obtain ⟨t, ht_open, rfl⟩ := open_induced_metric_exists (· ∈ K) d s hs
    exact @Continuous.isOpen_preimage K X τ_sub d.toUniformSpace.toTopologicalSpace
      Subtype.val hcont_val t ht_open
  exact compact_t2_eq_of_le τ_sub τ_d hle hcomp ht2_d

private lemma metric_isOpen_exists_iUnion_isClosed {C : Type*} (d_sub : MetricSpace C)
    {V : Set C} (hV : @IsOpen C d_sub.toUniformSpace.toTopologicalSpace V) :
    ∃ F : ℕ → Set C,
      (∀ n, @IsClosed C d_sub.toUniformSpace.toTopologicalSpace (F n)) ∧
      (∀ n, F n ⊆ V) ∧ ⋃ n, F n = V ∧ Monotone F := by
  let _ : MetricSpace C := d_sub
  exact hV.exists_iUnion_isClosed

private lemma isCompact_inter_isOpen_isSigmaCompact {X : Type*} [τ : TopologicalSpace X]
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace)
    {U C : Set X} (hU : IsOpen U) (hC : IsCompact C) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ U ∩ C = ⋃ n : ℕ, K n := by
  let d_sub : MetricSpace C := @MetricSpace.induced C X Subtype.val Subtype.val_injective d
  have htop_eq := metric_subtype_top_eq d hd_le hC
  let V : Set C := Subtype.val ⁻¹' U
  have hV_open_tau : IsOpen V := hU.preimage continuous_subtype_val
  have hV_open_d : @IsOpen C d_sub.toUniformSpace.toTopologicalSpace V := by
    rwa [← htop_eq]
  obtain ⟨F, hF_closed_d, -, hV_union, -⟩ :=
    metric_isOpen_exists_iUnion_isClosed d_sub hV_open_d
  have hcomp_C : CompactSpace C := isCompact_iff_compactSpace.mp hC
  refine ⟨fun n ↦ Subtype.val '' (F n), fun n ↦ ?_, ?_⟩
  · have hFn_closed_tau : IsClosed (F n) := by
      change @IsClosed C (@instTopologicalSpaceSubtype X (· ∈ C) τ) (F n)
      rw [htop_eq]
      exact hF_closed_d n
    have hFn_comp : IsCompact (F n) := hFn_closed_tau.isCompact
    exact hFn_comp.image continuous_subtype_val
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨hxU, hxC⟩
      have hxV : (⟨x, hxC⟩ : C) ∈ V := hxU
      rw [← hV_union, Set.mem_iUnion] at hxV
      rcases hxV with ⟨n, hxn⟩
      exact ⟨n, ⟨x, hxC⟩, hxn, rfl⟩
    · rintro ⟨n, ⟨y, hyC⟩, hyn, rfl⟩
      have hxV : (⟨y, hyC⟩ : C) ∈ V := by
        rw [← hV_union, Set.mem_iUnion]
        exact ⟨n, hyn⟩
      exact ⟨hxV, hyC⟩

/-- In a submetric space, the intersection of any Borel set with any compact set is measurable in
`thinMeasurableSpace X`. -/
theorem inter_isCompact_measurableSet_thin {X : Type*} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X) {B K : Set X} (hB : MeasurableSet[borel X] B) (hK : IsCompact K) :
    MeasurableSet[thinMeasurableSpace X] (B ∩ K) := by
  obtain ⟨d, hd_le⟩ := isSubmetricSpace_iff.mp hsub
  let m : MeasurableSpace X :=
    { MeasurableSet' := fun A ↦ ∀ C : Set X, IsCompact C →
        MeasurableSet[thinMeasurableSpace X] (A ∩ C)
      measurableSet_empty := fun C _ ↦ by simp
      measurableSet_compl := fun A hA C hC ↦ by
        have hdiff : Aᶜ ∩ C = C \ (A ∩ C) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
          tauto
        rw [hdiff]
        exact (measurableSet_thin_of_isCompact hC).diff (hA C hC)
      measurableSet_iUnion := fun f hf C hC ↦ by
        rw [Set.iUnion_inter]
        exact MeasurableSet.iUnion fun n ↦ hf n C hC }
  have hle : borel X ≤ m := by
    refine MeasurableSpace.generateFrom_le fun U (hU : IsOpen U) C hC ↦ ?_
    obtain ⟨F, hFc, hUC⟩ := isCompact_inter_isOpen_isSigmaCompact d hd_le hU hC
    rw [hUC]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_thin_of_isCompact (hFc n)
  exact hle B hB K hK

private theorem exists_compact_exhaustion_of_tight_thin {X : Type*} [τ : TopologicalSpace X]
    {μ : @MeasureTheory.Measure X (thinMeasurableSpace X)}
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) τ {μ}) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ Monotone K ∧
      ∀ n, μ (K n)ᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  have htight_real :=
    (@isTightMeasureSet_singleton_iff_ofReal X τ (thinMeasurableSpace X) μ).mp htight
  have hex : ∀ n : ℕ, ∃ C : Set X, IsCompact C ∧ μ Cᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n ↦ htight_real (1 / ((n : ℝ) + 1)) (by positivity)
  choose C hCc hCμ using hex
  refine ⟨Set.accumulate C, fun n ↦ ?_, Set.monotone_accumulate, fun n ↦ ?_⟩
  · rw [Set.accumulate_def]
    exact (Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hCc i
  · exact (MeasureTheory.measure_mono
      (Set.compl_subset_compl.mpr (Set.subset_accumulate (x := n)))).trans (hCμ n)

private lemma innerRegular_metric_compact_subtype {X : Type*} {τ : TopologicalSpace X}
    (d_sub : MetricSpace X) (htop : τ = d_sub.toUniformSpace.toTopologicalSpace)
    [CompactSpace X] (ν : @MeasureTheory.Measure X (@borel X τ))
    (hν_fin : @MeasureTheory.IsFiniteMeasure X (@borel X τ) ν)
    {s : Set X} (hs : MeasurableSet[@borel X τ] s) {r : ℝ≥0∞} (hr : r < ν s) :
    ∃ F : Set X, F ⊆ s ∧ @IsCompact X τ F ∧ r < ν F := by
  let _ : TopologicalSpace X := τ
  let _ : MetricSpace X := d_sub.replaceTopology htop
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hwreg : MeasureTheory.Measure.WeaklyRegular ν :=
    MeasureTheory.Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure ν
  have hνs_ne_top : ν s ≠ ∞ := @MeasureTheory.measure_ne_top X (borel X) ν hν_fin s
  obtain ⟨F, hFs, hF_closed, hrF⟩ := hwreg.innerRegular_measurable ⟨hs, hνs_ne_top⟩ r hr
  exact ⟨F, hFs, hF_closed.isCompact, hrF⟩

private theorem innerRegular_on_compact_subspace {X : Type*} [τ : TopologicalSpace X]
    (d : MetricSpace X) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace)
    (μ_tilde : @MeasureTheory.Measure X (borel X))
    (hprob : @MeasureTheory.IsProbabilityMeasure X (borel X) μ_tilde)
    {K : Set X} (hKc : IsCompact K) {B : Set X} (hB : MeasurableSet[borel X] B)
    {r : ℝ≥0∞} (hr : r < μ_tilde (B ∩ K)) :
    ∃ F : Set X, F ⊆ B ∧ IsCompact F ∧ r < μ_tilde F := by
  have ht2 : T2Space X := (isSubmetricSpace_iff.mpr ⟨d, hd_le⟩).t2Space
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hce : Topology.IsClosedEmbedding (Subtype.val : K → X) :=
    hKc.isClosed.isClosedEmbedding_subtypeVal
  have hme : MeasurableEmbedding (Subtype.val : K → X) := hce.measurableEmbedding
  let ν : MeasureTheory.Measure K := MeasureTheory.Measure.comap (Subtype.val : K → X) μ_tilde
  have hν_apply : ∀ {S : Set K}, ν S = μ_tilde (Subtype.val '' S) :=
    fun {S} ↦ hme.comap_apply μ_tilde S
  have hν_fin : MeasureTheory.IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hν_apply]
    exact lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ _))
      (MeasureTheory.measure_lt_top μ_tilde Set.univ)
  let s_tau : Set K := Subtype.val ⁻¹' B
  have hs_tau_meas : MeasurableSet s_tau := continuous_subtype_val.measurable hB
  have hν_stau : ν s_tau = μ_tilde (B ∩ K) := by
    rw [hν_apply, Subtype.image_preimage_coe, Set.inter_comm]
  have hlt_stau : r < ν s_tau := by rwa [hν_stau]
  have hcomp_sub : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let d_sub : MetricSpace K := @MetricSpace.induced K X Subtype.val Subtype.val_injective d
  have htop_eq := metric_subtype_top_eq d hd_le hKc
  obtain ⟨F_tau, hF_sub, hF_comp, hr_F⟩ :=
    innerRegular_metric_compact_subtype d_sub htop_eq ν hν_fin hs_tau_meas hlt_stau
  refine ⟨Subtype.val '' F_tau, ?_, hF_comp.image continuous_subtype_val, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hF_sub hx
  · rwa [← hν_apply]

/-- **Proposition `\ref{prop: unif}`**: Every tight probability measure on `thinMeasurableSpace X`
in a submetric space `(X, τ)` admits a unique `τ`-regular Borel probability extension and a unique
`τ`-Radon Borel probability extension, which coincide and are `τ`-tight. -/
theorem exists_unique_tauRegular_tauRadon_extension {X : Type*} [τ : TopologicalSpace X]
    (hsub : IsSubmetricSpace X)
    (μ : @MeasureTheory.Measure X (thinMeasurableSpace X))
    (hμ : @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) μ)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) τ {μ}) :
    ∃ μ_tilde : @MeasureTheory.Measure X (borel X),
      @MeasureTheory.IsProbabilityMeasure X (borel X) μ_tilde ∧
      (∀ K : Set X, IsCompact K → μ_tilde K = μ K) ∧
      @IsTightMeasureSet X (borel X) τ {μ_tilde} ∧
      @MeasureTheory.Measure.InnerRegularWRT X (borel X) μ_tilde IsClosed
        (@MeasurableSet X (borel X)) ∧
      @MeasureTheory.Measure.InnerRegular X (borel X) τ μ_tilde ∧
      (∀ ν : @MeasureTheory.Measure X (borel X),
        @MeasureTheory.IsProbabilityMeasure X (borel X) ν →
        @MeasureTheory.Measure.InnerRegularWRT X (borel X) ν IsClosed
          (@MeasurableSet X (borel X)) →
        (∀ K : Set X, IsCompact K → ν K = μ K) → ν = μ_tilde) ∧
      (∀ ν : @MeasureTheory.Measure X (borel X),
        @MeasureTheory.IsProbabilityMeasure X (borel X) ν →
        @MeasureTheory.Measure.InnerRegular X (borel X) τ ν →
        (∀ K : Set X, IsCompact K → ν K = μ K) → ν = μ_tilde) := by
  have ht2 : T2Space X := hsub.t2Space
  obtain ⟨Kseq, hKcomp, hKmono, hKcompl⟩ := exists_compact_exhaustion_of_tight_thin htight
  set Kinf : Set X := ⋃ n : ℕ, Kseq n
  have hKseq_thin : ∀ n, MeasurableSet[thinMeasurableSpace X] (Kseq n) :=
    fun n ↦ measurableSet_thin_of_isCompact (hKcomp n)
  have hKinf_thin : MeasurableSet[thinMeasurableSpace X] Kinf :=
    MeasurableSet.iUnion hKseq_thin
  have hKinf_borel : MeasurableSet[borel X] Kinf :=
    thinMeasurableSpace_le_borel Kinf hKinf_thin
  have hKinf_compl_zero : μ Kinfᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine ge_of_tendsto' hlim fun n ↦ ?_
    exact (MeasureTheory.measure_mono
      (Set.compl_subset_compl.mpr (Set.subset_iUnion Kseq n))).trans (hKcompl n)
  have hKinf_one : μ Kinf = 1 := by
    have hsum := @MeasureTheory.measure_add_measure_compl X (thinMeasurableSpace X) μ Kinf
      hKinf_thin
    rw [hKinf_compl_zero, add_zero, @MeasureTheory.measure_univ X (thinMeasurableSpace X) μ hμ]
      at hsum
    exact hsum
  have hB_thin : ∀ {B : Set X}, MeasurableSet[borel X] B →
      MeasurableSet[thinMeasurableSpace X] (B ∩ Kinf) := by
    intro B hB
    rw [Set.inter_iUnion]
    exact MeasurableSet.iUnion fun n ↦ inter_isCompact_measurableSet_thin hsub hB (hKcomp n)
  let μ_tilde : @MeasureTheory.Measure X (borel X) :=
    @MeasureTheory.Measure.ofMeasurable X (borel X) (fun B _ ↦ μ (B ∩ Kinf))
      (by simp)
      (fun f hf hdisj ↦ by
        let _ : MeasurableSpace X := thinMeasurableSpace X
        rw [Set.iUnion_inter]
        refine MeasureTheory.measure_iUnion
          (hdisj.mono fun i j hij ↦ hij.mono Set.inter_subset_left Set.inter_subset_left)
          fun i ↦ hB_thin (hf i))
  have hμ_tilde_apply : ∀ {B : Set X}, MeasurableSet[borel X] B → μ_tilde B = μ (B ∩ Kinf) :=
    fun hB ↦ @MeasureTheory.Measure.ofMeasurable_apply X (borel X) _ _ _ _ hB
  have hprob : @MeasureTheory.IsProbabilityMeasure X (borel X) μ_tilde := by
    refine ⟨?_⟩
    rw [hμ_tilde_apply MeasurableSet.univ, Set.univ_inter]
    exact hKinf_one
  have hagree : ∀ K : Set X, IsCompact K → μ_tilde K = μ K := by
    intro K hKc
    have hKb : MeasurableSet[borel X] K :=
      thinMeasurableSpace_le_borel K (measurableSet_thin_of_isCompact hKc)
    rw [hμ_tilde_apply hKb]
    have hdiff_zero : μ (K \ Kinf) = 0 :=
      MeasureTheory.measure_mono_null (fun _ hx ↦ hx.2) hKinf_compl_zero
    have hunion := @MeasureTheory.measure_union X (thinMeasurableSpace X) μ (K ∩ Kinf) (K \ Kinf)
      disjoint_inf_sdiff ((measurableSet_thin_of_isCompact hKc).diff hKinf_thin)
    rw [Set.inter_union_sdiff, hdiff_zero, add_zero] at hunion
    exact hunion.symm
  have htight_tilde : @IsTightMeasureSet X (borel X) τ {μ_tilde} := by
    rw [@isTightMeasureSet_singleton_iff_ofReal X τ (borel X) μ_tilde]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨Kseq N, hKcomp N, ?_⟩
    have hKc_borel : MeasurableSet[borel X] (Kseq N)ᶜ :=
      (thinMeasurableSpace_le_borel (Kseq N) (hKseq_thin N)).compl
    rw [hμ_tilde_apply hKc_borel]
    exact (MeasureTheory.measure_mono Set.inter_subset_left).trans
      ((hKcompl N).trans (ENNReal.ofReal_le_ofReal hN.le))
  obtain ⟨d, hd_le⟩ := isSubmetricSpace_iff.mp hsub
  have hradon : @MeasureTheory.Measure.InnerRegular X (borel X) τ μ_tilde := by
    let _ : MeasurableSpace X := borel X
    refine ⟨fun B hB r hr ↦ ?_⟩
    have hsup_μ : μ (B ∩ Kinf) = ⨆ n, μ (B ∩ Kseq n) := by
      let _ : MeasurableSpace X := thinMeasurableSpace X
      rw [Set.inter_iUnion]
      have hmono : Monotone (fun n ↦ B ∩ Kseq n) :=
        fun _ _ hij ↦ Set.inter_subset_inter_right B (hKmono hij)
      exact hmono.measure_iUnion
    rw [hμ_tilde_apply hB, hsup_μ] at hr
    rcases lt_iSup_iff.mp hr with ⟨n, hn⟩
    have hKn_borel : MeasurableSet[borel X] (Kseq n) :=
      thinMeasurableSpace_le_borel (Kseq n) (hKseq_thin n)
    have hμ_tilde_BKn : μ_tilde (B ∩ Kseq n) = μ (B ∩ Kseq n) := by
      rw [hμ_tilde_apply (hB.inter hKn_borel)]
      have hsubK : Kseq n ⊆ Kinf := Set.subset_iUnion Kseq n
      have heq : (B ∩ Kseq n) ∩ Kinf = B ∩ Kseq n := by
        ext x
        simp only [Set.mem_inter_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsubK h.2⟩⟩
      rw [heq]
    have hn' : r < μ_tilde (B ∩ Kseq n) := by rwa [hμ_tilde_BKn]
    exact innerRegular_on_compact_subspace d hd_le μ_tilde hprob (hKcomp n) hB hn'
  have hreg : @MeasureTheory.Measure.InnerRegularWRT X (borel X) μ_tilde IsClosed
      (@MeasurableSet X (borel X)) :=
    fun B hB r hr ↦ by
      rcases hradon.innerRegular hB r hr with ⟨F, hFB, hFc, hF⟩
      exact ⟨F, hFB, hFc.isClosed, hF⟩
  have huniq_reg :
      ∀ ν : @MeasureTheory.Measure X (borel X),
        @MeasureTheory.IsProbabilityMeasure X (borel X) ν →
        @MeasureTheory.Measure.InnerRegularWRT X (borel X) ν IsClosed
          (@MeasurableSet X (borel X)) →
        (∀ K : Set X, IsCompact K → ν K = μ K) → ν = μ_tilde := by
    intro ν hν_prob hν_reg hν_agree
    have hν_Kinf : ν Kinf = 1 := by
      have hsup : ν Kinf = ⨆ n, ν (Kseq n) := by
        let _ : MeasurableSpace X := borel X
        exact hKmono.measure_iUnion
      rw [hsup]
      simp_rw [fun n ↦ hν_agree (Kseq n) (hKcomp n)]
      have hsup_μ : μ Kinf = ⨆ n, μ (Kseq n) := by
        let _ : MeasurableSpace X := thinMeasurableSpace X
        exact hKmono.measure_iUnion
      rw [← hsup_μ, hKinf_one]
    have hν_Kinf_compl : ν Kinfᶜ = 0 := by
      have hsum := @MeasureTheory.measure_add_measure_compl X (borel X) ν Kinf hKinf_borel
      rw [hν_Kinf, @MeasureTheory.measure_univ X (borel X) ν hν_prob] at hsum
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm)
    have hclosed_eq : ∀ F : Set X, IsClosed F → ν F = μ_tilde F := by
      intro F hF
      have hF_borel : MeasurableSet[borel X] F := by
        let _ : MeasurableSpace X := borel X
        have _ : BorelSpace X := ⟨rfl⟩
        exact hF.measurableSet
      have hν_F : ν F = ν (F ∩ Kinf) := by
        have hunion := @MeasureTheory.measure_union X (borel X) ν (F ∩ Kinf) (F \ Kinf)
          disjoint_inf_sdiff (hF_borel.diff hKinf_borel)
        have hdiff_zero : ν (F \ Kinf) = 0 :=
          MeasureTheory.measure_mono_null (fun _ hx ↦ hx.2) hν_Kinf_compl
        rw [Set.inter_union_sdiff, hdiff_zero, add_zero] at hunion
        exact hunion
      rw [hν_F, hμ_tilde_apply hF_borel, Set.inter_iUnion]
      have hmono : Monotone (fun n ↦ F ∩ Kseq n) :=
        fun _ _ hij ↦ Set.inter_subset_inter_right F (hKmono hij)
      have hsup1 : ν (⋃ i, F ∩ Kseq i) = ⨆ n, ν (F ∩ Kseq n) := by
        let _ : MeasurableSpace X := borel X
        exact hmono.measure_iUnion
      have hsup2 : μ (⋃ i, F ∩ Kseq i) = ⨆ n, μ (F ∩ Kseq n) := by
        let _ : MeasurableSpace X := thinMeasurableSpace X
        exact hmono.measure_iUnion
      rw [hsup1, hsup2]
      refine iSup_congr fun n ↦ ?_
      exact hν_agree (F ∩ Kseq n) ((hKcomp n).inter_left hF)
    let _ : MeasurableSpace X := borel X
    refine MeasureTheory.Measure.ext fun B hB ↦ ?_
    exact hν_reg.eq_of_innerRegularWRT_of_forall_eq hreg hclosed_eq hB
  refine ⟨μ_tilde, hprob, hagree, htight_tilde, hreg, hradon, huniq_reg, ?_⟩
  intro ν hν_prob hν_radon hν_agree
  refine huniq_reg ν hν_prob (fun B hB r hr ↦ ?_) hν_agree
  rcases hν_radon.innerRegular hB r hr with ⟨F, hFB, hFc, hF⟩
  exact ⟨F, hFB, hFc.isClosed, hF⟩

/-! ### Appendix C: Random elements in submetric spaces -/

/-- The `σ`-algebra `A_τ` of universally compact-measurable subsets of a Hausdorff space `(X, τ)`,
consisting of all sets `A` such that `A ∩ K` is Borel measurable for every compact `K`. -/
@[instance_reducible]
def universallyCompactMeasurableSpace (X : Type*) [TopologicalSpace X] [T2Space X] :
    MeasurableSpace X where
  MeasurableSet' A := ∀ K : Set X, IsCompact K → MeasurableSet[borel X] (A ∩ K)
  measurableSet_empty K _ := by simp
  measurableSet_compl A hA K hK := by
    have hK_borel : MeasurableSet[borel X] K :=
      thinMeasurableSpace_le_borel K (measurableSet_thin_of_isCompact hK)
    have hdiff : Aᶜ ∩ K = K \ (A ∩ K) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
      tauto
    rw [hdiff]
    exact hK_borel.diff (hA K hK)
  measurableSet_iUnion f hf K hK := by
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun n ↦ hf n K hK

/-- Characterization of measurable sets in `universallyCompactMeasurableSpace X`. -/
@[simp]
theorem measurableSet_universallyCompact_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    (A : Set X) :
    MeasurableSet[universallyCompactMeasurableSpace X] A ↔
      ∀ K : Set X, IsCompact K → MeasurableSet[borel X] (A ∩ K) :=
  Iff.rfl

/-- Every Borel subset of a Hausdorff space is universally compact-measurable. -/
theorem borel_le_universallyCompact (X : Type*) [TopologicalSpace X] [T2Space X] :
    borel X ≤ universallyCompactMeasurableSpace X := by
  intro A hA K hK
  have hK_borel : MeasurableSet[borel X] K :=
    thinMeasurableSpace_le_borel K (measurableSet_thin_of_isCompact hK)
  exact hA.inter hK_borel

/-- A mapping `Y : Ω → X` into a topological space `(X, τ)` is a submetric random element if it is
measurable with respect to `thinMeasurableSpace X = σ(K_τ)`. -/
def SubmetricRandomElement {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace X] (Y : Ω → X) : Prop :=
  @Measurable Ω X mΩ (thinMeasurableSpace X) Y

/-- Unfolding characterization of `SubmetricRandomElement`. -/
@[simp]
theorem submetricRandomElement_iff {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [TopologicalSpace X] (Y : Ω → X) :
    SubmetricRandomElement Y ↔ @Measurable Ω X mΩ (thinMeasurableSpace X) Y :=
  Iff.rfl

/-- Tightness of the pushforward law of a submetric random element on `thinMeasurableSpace X`
expressed directly via preimages of compact complements. -/
theorem isTightMeasureSet_map_thin_iff {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    (ℙ : @MeasureTheory.Measure Ω mΩ) [τ : TopologicalSpace X] (Y : Ω → X)
    (hY : SubmetricRandomElement Y) :
    @IsTightMeasureSet X (thinMeasurableSpace X) τ
        {@MeasureTheory.Measure.map Ω X mΩ (thinMeasurableSpace X) Y ℙ} ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ℙ (Y ⁻¹' Kᶜ) ≤ ENNReal.ofReal ε := by
  rw [@isTightMeasureSet_singleton_iff_ofReal X τ (thinMeasurableSpace X)]
  refine forall₂_congr fun ε _ ↦ exists_congr fun K ↦ and_congr_right fun hKc ↦ ?_
  let _ : MeasurableSpace X := thinMeasurableSpace X
  rw [MeasureTheory.Measure.map_apply hY (measurableSet_thin_of_isCompact hKc).compl]

/-- A `σ(K_τ)`-random element in a submetric space `(X, τ)` whose distribution is `τ`-tight is
measurable from the `ℙ`-completion of `mΩ` into `(X, universallyCompactMeasurableSpace X)`. -/
theorem submetricRandomElement_measurable_completion_universallyCompact
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] (ℙ : @MeasureTheory.Measure Ω mΩ)
    [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    (Y : Ω → X) (hY : SubmetricRandomElement Y)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) τ
      {@MeasureTheory.Measure.map Ω X mΩ (thinMeasurableSpace X) Y ℙ}) :
    @Measurable Ω X (@MeasureTheory.NullMeasurableSpace.instMeasurableSpace Ω mΩ ℙ)
      (@universallyCompactMeasurableSpace X τ hsub.t2Space) Y := by
  have ht2 : T2Space X := hsub.t2Space
  have htight' := (isTightMeasureSet_map_thin_iff ℙ Y hY).mp htight
  have hex : ∀ n : ℕ, ∃ C : Set X,
      IsCompact C ∧ ℙ (Y ⁻¹' Cᶜ) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n ↦ htight' (1 / ((n : ℝ) + 1)) (by positivity)
  choose C hCc hCP using hex
  set Kseq : ℕ → Set X := Set.accumulate C
  have hKcomp : ∀ n, IsCompact (Kseq n) := fun n ↦ by
    change IsCompact (Set.accumulate C n)
    rw [Set.accumulate_def]
    exact (Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hCc i
  set Kinf : Set X := ⋃ n : ℕ, Kseq n
  have hKinf_compl_zero : ℙ (Y ⁻¹' Kinfᶜ) = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine ge_of_tendsto' hlim fun n ↦ ?_
    have hsubK : Y ⁻¹' Kinfᶜ ⊆ Y ⁻¹' (C n)ᶜ :=
      Set.preimage_mono (Set.compl_subset_compl.mpr
        ((Set.subset_accumulate (x := n)).trans (Set.subset_iUnion Kseq n)))
    exact (MeasureTheory.measure_mono hsubK).trans (hCP n)
  intro A hA
  have hA_Kinf_thin : MeasurableSet[thinMeasurableSpace X] (A ∩ Kinf) := by
    rw [Set.inter_iUnion]
    refine MeasurableSet.iUnion fun n ↦ ?_
    have hAKn_borel : MeasurableSet[borel X] (A ∩ Kseq n) := hA (Kseq n) (hKcomp n)
    have hAKn_thin := inter_isCompact_measurableSet_thin hsub hAKn_borel (hKcomp n)
    have heq : (A ∩ Kseq n) ∩ Kseq n = A ∩ Kseq n := by
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    rwa [heq] at hAKn_thin
  have hpre_eq : Y ⁻¹' A = Y ⁻¹' (A ∩ Kinf) ∪ Y ⁻¹' (A \ Kinf) := by
    rw [← Set.preimage_union, Set.inter_union_sdiff]
  rw [hpre_eq]
  have h1 : MeasureTheory.NullMeasurableSet (Y ⁻¹' (A ∩ Kinf)) ℙ :=
    (hY hA_Kinf_thin).nullMeasurableSet
  have h2 : MeasureTheory.NullMeasurableSet (Y ⁻¹' (A \ Kinf)) ℙ :=
    MeasureTheory.NullMeasurableSet.of_null
      (MeasureTheory.measure_mono_null (fun _ hx ↦ hx.2) hKinf_compl_zero)
  exact h1.union h2

/-- A `σ(K_τ)`-random element in a submetric space `(X, τ)` whose distribution is `τ`-tight is
Borel measurable with respect to the `ℙ`-completion of `mΩ`. -/
theorem submetricRandomElement_measurable_completion_borel
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] (ℙ : @MeasureTheory.Measure Ω mΩ)
    [τ : TopologicalSpace X] (hsub : IsSubmetricSpace X)
    (Y : Ω → X) (hY : SubmetricRandomElement Y)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) τ
      {@MeasureTheory.Measure.map Ω X mΩ (thinMeasurableSpace X) Y ℙ}) :
    @Measurable Ω X (@MeasureTheory.NullMeasurableSpace.instMeasurableSpace Ω mΩ ℙ)
      (borel X) Y := by
  have ht2 : T2Space X := hsub.t2Space
  have huniv :=
    submetricRandomElement_measurable_completion_universallyCompact ℙ hsub Y hY htight
  intro B hB
  exact huniv (borel_le_universallyCompact X B hB)

end

end

end Papers.arxiv_2610_35661
