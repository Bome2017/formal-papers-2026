module

/- Source paper attribution (adapted work):
   Adapted from: Mateus Jesus de Arruda Campos, Gabriel Fernandes, and Vinicius de Oliveira
   Rodrigues, "A Borel Concept Class of VC Dimension One with a Non-PAC Consistent Learner
   in ZFC", arXiv:2608.30246v1, https://arxiv.org/abs/2608.30246v1. Copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2608_30246.NullIdealTower
public import Papers.arxiv_2608_30246.Preliminaries

/-!
# A Borel Concept Class of VC Dimension One with a Non-PAC Consistent Learner

This module constructs, under standard Lean axioms, a Borel concept class $\mathcal{C}$ on the
closed unit interval $I = [0, 1]$ of Vapnik–Chervonenkis dimension one together with a proper
consistent learning rule $L = (L_n)_{n \ge 1}$ for $\mathcal{C}$ that fails to be probably
approximately correct (PAC).

Starting from the increasing $\mathrm{add}(\mathcal{N})$-indexed Borel null tower
$\langle C_\alpha : \alpha < \mathrm{add}(\mathcal{N}) \rangle$ and adapted Borel probability
measure $\mu$ constructed in `NullIdealTower`, let $Y = \bigcup_{\alpha < \mathrm{add}(\mathcal{N})}
C_\alpha$ and set
$$\mathcal{C} = \{\emptyset, I\} \cup \{C_\alpha : \alpha < \mathrm{add}(\mathcal{N})\}.$$
Because $\mathcal{C}$ is an inclusion chain of Borel sets containing $\emptyset$ and $I$, it is a
Borel concept class of exact VC dimension $1$. Given a labeled sample $\sigma \in (I \times
\{0, 1\})^n$ with positively labeled points $P(\sigma) = \{x_i : b_i = 1\}$, the proper learner
$L_n(\sigma)$ outputs $\emptyset$ when $P(\sigma) = \emptyset$, $C_{\rho(P(\sigma))}$ where
$\rho(P) = \min\{\alpha < \mathrm{add}(\mathcal{N}) : P \subseteq C_\alpha\}$ when
$\emptyset \neq P(\sigma) \subseteq Y$, and $I$ when $P(\sigma) \nsubseteq Y$. Against target $I$
under $\mu$, the true risk satisfies $r_{I, \mu, n}(s) = \mathbf{1}_{Y^n}(s)$, so for every
$0 \le \varepsilon < 1$ the bad-sample event $B_{I, \mu, n}(\varepsilon) = Y^n$ has outer product
probability $(\mu^{\otimes n})^*(Y^n) = 1$, refuting PAC learnability of $L$ and consistent PAC
learnability of $\mathcal{C}$.

## Main declarations

* `Papers.arxiv_2608_30246.zfcUnionSet`, `Papers.arxiv_2608_30246.zfcConceptClass`: the union
  $Y = \bigcup_\alpha C_\alpha \subseteq I$ and the Borel chain concept class
  $\mathcal{C} = \{\emptyset, I\} \cup \{C_\alpha : \alpha < \mathrm{add}(\mathcal{N})\}$.
* `Papers.arxiv_2608_30246.isBorelConceptClass_zfcConceptClass`,
  `Papers.arxiv_2608_30246.isChain_zfcConceptClass`,
  `Papers.arxiv_2608_30246.hasVCDimLe_zfcConceptClass_one`,
  `Papers.arxiv_2608_30246.vcDim_zfcConceptClass`,
  `Papers.arxiv_2608_30246.isNontrivialConceptClass_zfcConceptClass`: Borelness, inclusion-chain
  totality, exact VC dimension $1$, and non-triviality of `zfcConceptClass`.
* `Papers.arxiv_2608_30246.posSamplePoints`, `Papers.arxiv_2608_30246.minCoverIndex`,
  `Papers.arxiv_2608_30246.zfcLearner`: positively labeled sample points $P(\sigma)$, minimum
  covering tower stage $\rho(P)$, and the proper learning rule $L = (L_n)_{n \ge 1}$ for
  `zfcConceptClass`.
* `Papers.arxiv_2608_30246.isConsistentLearner_zfcLearner`: consistency of `zfcLearner` across all
  targets in `zfcConceptClass`.
* `Papers.arxiv_2608_30246.trueRisk_zfcLearner_univ`,
  `Papers.arxiv_2608_30246.badSampleEvent_zfcLearner_univ_eq`,
  `Papers.arxiv_2608_30246.outerMeasure_badSampleEvent_zfcLearner_univ`,
  `Papers.arxiv_2608_30246.measureReal_badSampleEvent_zfcLearner_univ`: exact risk identity
  $r_{I, \mu, n}(s) = \mathbf{1}_{Y^n}(s)$ and full outer product probability of the bad-sample
  events.
* `Papers.arxiv_2608_30246.not_isPACLearner_zfcLearner`,
  `Papers.arxiv_2608_30246.not_isConsistentlyPACLearnable_zfcConceptClass`: failure of PAC
  learnability for `zfcLearner` and failure of consistent PAC learnability for `zfcConceptClass`.
* `Papers.arxiv_2608_30246.exists_borel_vcDim_one_consistent_not_pac`,
  `Papers.arxiv_2608_30246.exists_borel_vcDim_one_consistent_trueRisk_one_outerMeasure_one`,
  `Papers.arxiv_2608_30246.not_forall_borel_finite_vcDim_isConsistentlyPACLearnable`: main
  counterexample theorems on $I = [0, 1]$ and refutation of universal consistent PAC learnability
  for Borel classes of finite VC dimension.

## Source correspondence

* `\label{thm:mainDisplay}` (`sections/01-introduction.tex`, lines 15–20):
  `exists_borel_vcDim_one_consistent_not_pac`,
  `exists_borel_vcDim_one_consistent_trueRisk_one_outerMeasure_one`.
* `sections/03-zfc-counterexample.tex` (lines 147–235, construction of $\mathcal{C}$ and $L$,
  consistency claim, risk calculation, and proof of `\label{thm:mainDisplay}`):
  `zfcUnionSet`, `zfcConceptClass`, `vcDim_zfcConceptClass`, `posSamplePoints`, `minCoverIndex`,
  `zfcLearner`, `isConsistentLearner_zfcLearner`, `trueRisk_zfcLearner_univ`,
  `badSampleEvent_zfcLearner_univ_eq`, `outerMeasure_badSampleEvent_zfcLearner_univ`,
  `not_isPACLearner_zfcLearner`, `not_isConsistentlyPACLearnable_zfcConceptClass`.
* `sections/04-conclusion.tex` (lines 10–12):
  `not_forall_borel_finite_vcDim_isConsistentlyPACLearnable`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal symmDiff

namespace Papers.arxiv_2608_30246

/-! ### 1. Borel chain concept class of VC dimension one on $I = [0, 1]$ -/

/-- The union $Y = \bigcup_{\alpha < \mathrm{add}(\mathcal{N})} C_\alpha \subseteq I$ of the
adapted Borel null tower on $I = [0, 1]$. -/
def zfcUnionSet : Set I :=
  ⋃ α : addNullIdeal.ord.ToType, adaptedNullTower α

/-- Explicit unfolding of `zfcUnionSet`. -/
theorem zfcUnionSet_def :
    zfcUnionSet = ⋃ α : addNullIdeal.ord.ToType, adaptedNullTower α :=
  rfl

/-- Membership in `zfcUnionSet` holds if and only if the point belongs to `adaptedNullTower α` for
some $\alpha < \mathrm{add}(\mathcal{N})$. -/
@[simp, grind =]
theorem mem_zfcUnionSet_iff {x : I} :
    x ∈ zfcUnionSet ↔ ∃ α : addNullIdeal.ord.ToType, x ∈ adaptedNullTower α :=
  mem_iUnion

/-- Under `adaptedNullMeasure`, `zfcUnionSet` has outer measure evaluation equal to $1$. -/
@[simp, grind =]
theorem adaptedNullMeasure_zfcUnionSet : adaptedNullMeasure zfcUnionSet = 1 := by
  rw [zfcUnionSet_def]
  exact adaptedNullMeasure_iUnion_adaptedNullTower

/-- Under `adaptedNullMeasure`, `zfcUnionSet` has outer measure equal to $1$. -/
@[grind =]
theorem outerMeasure_zfcUnionSet : adaptedNullMeasure.toOuterMeasure zfcUnionSet = 1 := by
  rw [zfcUnionSet_def]
  exact outerMeasure_iUnion_adaptedNullTower

/-- Under `adaptedNullMeasure`, `zfcUnionSet` has real-valued outer measure equal to $1$. -/
@[simp, grind =]
theorem adaptedNullMeasure_real_zfcUnionSet : adaptedNullMeasure.real zfcUnionSet = 1 := by
  rw [zfcUnionSet_def]
  exact adaptedNullMeasure_real_iUnion_adaptedNullTower

/-- The Borel concept class $\mathcal{C} = \{\emptyset, I\} \cup \{C_\alpha :
\alpha < \mathrm{add}(\mathcal{N})\}$ on the unit interval $I = [0, 1]$. -/
def zfcConceptClass : Set (Set I) :=
  {∅, Set.univ} ∪ Set.range adaptedNullTower

/-- Explicit unfolding of `zfcConceptClass`. -/
theorem zfcConceptClass_def :
    zfcConceptClass = {∅, Set.univ} ∪ Set.range adaptedNullTower :=
  rfl

/-- Characterization of membership in `zfcConceptClass`. -/
@[simp, grind =]
theorem mem_zfcConceptClass_iff {C : Set I} :
    C ∈ zfcConceptClass ↔
      C = ∅ ∨ C = Set.univ ∨ ∃ α : addNullIdeal.ord.ToType, adaptedNullTower α = C := by
  simp only [zfcConceptClass_def, mem_union, mem_insert_iff, mem_singleton_iff, mem_range,
    or_assoc]

/-- The empty concept $\emptyset$ belongs to `zfcConceptClass`. -/
theorem empty_mem_zfcConceptClass : (∅ : Set I) ∈ zfcConceptClass := by
  simp

/-- The full unit interval $I$ (`Set.univ`) belongs to `zfcConceptClass`. -/
theorem univ_mem_zfcConceptClass : (Set.univ : Set I) ∈ zfcConceptClass := by
  simp

/-- Every stage `adaptedNullTower α` of the Borel null tower belongs to `zfcConceptClass`. -/
theorem adaptedNullTower_mem_zfcConceptClass (α : addNullIdeal.ord.ToType) :
    adaptedNullTower α ∈ zfcConceptClass := by
  simp

/-- Every concept in `zfcConceptClass` is a Borel subset of $I$. -/
theorem isBorelConceptClass_zfcConceptClass : IsBorelConceptClass zfcConceptClass := by
  rw [isBorelConceptClass_iff]
  intro C hC
  rcases mem_zfcConceptClass_iff.mp hC with rfl | rfl | ⟨α, rfl⟩
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ
  · exact measurableSet_adaptedNullTower α

/-- `zfcConceptClass` is totally ordered by set inclusion. -/
theorem isChain_zfcConceptClass : IsChain (· ⊆ ·) zfcConceptClass := by
  intro C₁ hC₁ C₂ hC₂ _
  rcases mem_zfcConceptClass_iff.mp hC₁ with rfl | rfl | ⟨α, rfl⟩
  · exact Or.inl (empty_subset C₂)
  · exact Or.inr (subset_univ C₂)
  · rcases mem_zfcConceptClass_iff.mp hC₂ with rfl | rfl | ⟨β, rfl⟩
    · exact Or.inr (empty_subset _)
    · exact Or.inl (subset_univ _)
    · rcases le_total α β with hle | hle
      · exact Or.inl (monotone_adaptedNullTower hle)
      · exact Or.inr (monotone_adaptedNullTower hle)

/-- `zfcConceptClass` satisfies `HasVCDimLe zfcConceptClass 1`. -/
theorem hasVCDimLe_zfcConceptClass_one : HasVCDimLe zfcConceptClass 1 :=
  hasVCDimLe_one_of_isChain isChain_zfcConceptClass

/-- `zfcConceptClass` has exact Vapnik–Chervonenkis dimension $1$. -/
@[simp, grind =]
theorem vcDim_zfcConceptClass : vcDim zfcConceptClass = 1 :=
  vcDim_eq_one_of_isChain isChain_zfcConceptClass empty_mem_zfcConceptClass univ_mem_zfcConceptClass

/-- `zfcConceptClass` is non-trivial in the sense of Blumer, Ehrenfeucht, Haussler, and Warmuth, as
it contains $\emptyset$, $I$, and nonempty proper Borel null concepts $C_\alpha$. -/
theorem isNontrivialConceptClass_zfcConceptClass : IsNontrivialConceptClass zfcConceptClass := by
  rw [isNontrivialConceptClass_iff, isTrivialConceptClass_iff]
  have hY_ne : zfcUnionSet.Nonempty := by
    by_contra hnot
    rw [not_nonempty_iff_eq_empty] at hnot
    have hzero : adaptedNullMeasure zfcUnionSet = 0 := by simp [hnot]
    have hone : adaptedNullMeasure zfcUnionSet = 1 := adaptedNullMeasure_zfcUnionSet
    exact one_ne_zero (hone.symm.trans hzero)
  obtain ⟨x, hx⟩ := hY_ne
  obtain ⟨α, hxα⟩ := mem_zfcUnionSet_iff.mp hx
  have hα_ne_empty : adaptedNullTower α ≠ ∅ := Nonempty.ne_empty ⟨x, hxα⟩
  have hα_ne_univ : adaptedNullTower α ≠ Set.univ := by
    intro heq
    have hzero := adaptedNullMeasure_adaptedNullTower α
    rw [heq, measure_univ] at hzero
    exact one_ne_zero hzero
  have hempty_ne_univ : (∅ : Set I) ≠ Set.univ :=
    (Nonempty.ne_empty ⟨(0 : I), mem_univ _⟩).symm
  rintro (hempty | ⟨c, hc⟩ | ⟨c₁, c₂, _, _, hpair⟩)
  · exact notMem_empty _ (hempty ▸ empty_mem_zfcConceptClass)
  · have h1 : (∅ : Set I) = c := mem_singleton_iff.mp (hc ▸ empty_mem_zfcConceptClass)
    have h2 : (Set.univ : Set I) = c := mem_singleton_iff.mp (hc ▸ univ_mem_zfcConceptClass)
    exact hempty_ne_univ (h1.trans h2.symm)
  · have h0 : (∅ : Set I) = c₁ ∨ (∅ : Set I) = c₂ := by
      simpa using (hpair ▸ empty_mem_zfcConceptClass : (∅ : Set I) ∈ ({c₁, c₂} : Set (Set I)))
    have h1 : (Set.univ : Set I) = c₁ ∨ (Set.univ : Set I) = c₂ := by
      simpa using (hpair ▸ univ_mem_zfcConceptClass : (Set.univ : Set I) ∈ ({c₁, c₂} : Set (Set I)))
    have hα : adaptedNullTower α = c₁ ∨ adaptedNullTower α = c₂ := by
      simpa using
        (hpair ▸ adaptedNullTower_mem_zfcConceptClass α :
          adaptedNullTower α ∈ ({c₁, c₂} : Set (Set I)))
    rcases h0 with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases hα with hα | hα
    · exact hempty_ne_univ h1.symm
    · exact hempty_ne_univ h1.symm
    · exact hα_ne_empty hα
    · exact hα_ne_univ (hα.trans h1.symm)
    · exact hα_ne_univ (hα.trans h1.symm)
    · exact hα_ne_empty hα
    · exact hempty_ne_univ h1.symm
    · exact hempty_ne_univ h1.symm

/-! ### 2. Positively labeled sample points, minimum cover index, and proper learner -/

/-- The set $P(\sigma) = \{x \in I : \exists i,\, \sigma_i = (x, 1)\}$ of positively labeled points
occurring in a labeled sample $\sigma \in (I \times \{0, 1\})^n$. -/
def posSamplePoints {n : ℕ} (w : Fin n → I × Fin 2) : Set I :=
  {x : I | ∃ i : Fin n, w i = (x, 1)}

/-- Explicit unfolding of `posSamplePoints`. -/
theorem posSamplePoints_def {n : ℕ} (w : Fin n → I × Fin 2) :
    posSamplePoints w = {x : I | ∃ i : Fin n, w i = (x, 1)} :=
  rfl

/-- Membership in `posSamplePoints`. -/
@[simp, grind =]
theorem mem_posSamplePoints_iff {n : ℕ} {w : Fin n → I × Fin 2} {x : I} :
    x ∈ posSamplePoints w ↔ ∃ i : Fin n, w i = (x, 1) :=
  Iff.rfl

/-- For every finite labeled sample, `posSamplePoints` is finite. -/
theorem finite_posSamplePoints {n : ℕ} (w : Fin n → I × Fin 2) :
    (posSamplePoints w).Finite := by
  refine (finite_range (fun i : Fin n ↦ (w i).1)).subset ?_
  rintro x ⟨i, hi⟩
  exact ⟨i, congrArg Prod.fst hi⟩

/-- For a $C$-labeled sample $S_C(s)$, `posSamplePoints` equals $\mathrm{range}(s) \cap C$. -/
theorem posSamplePoints_labeledSample_eq {n : ℕ} (C : Set I) (s : Fin n → I) :
    posSamplePoints (labeledSample C s) = Set.range s ∩ C := by
  ext x
  simp only [mem_posSamplePoints_iff, labeledSample_apply, Prod.mk.injEq, charFun_eq_one_iff,
    mem_inter_iff, mem_range]
  exact ⟨fun ⟨i, hsi, hxC⟩ ↦ ⟨⟨i, hsi⟩, hsi ▸ hxC⟩,
    fun ⟨⟨i, hsi⟩, hxC⟩ ↦ ⟨i, hsi, hsi.symm ▸ hxC⟩⟩

/-- Against the empty target $\emptyset$, `posSamplePoints` is empty. -/
@[simp]
theorem posSamplePoints_labeledSample_empty {n : ℕ} (s : Fin n → I) :
    posSamplePoints (labeledSample (∅ : Set I) s) = ∅ := by
  rw [posSamplePoints_labeledSample_eq, inter_empty]

/-- Against the full target $I$, `posSamplePoints` equals the sample range $\mathrm{range}(s)$. -/
@[simp]
theorem posSamplePoints_labeledSample_univ {n : ℕ} (s : Fin n → I) :
    posSamplePoints (labeledSample (Set.univ : Set I) s) = Set.range s := by
  rw [posSamplePoints_labeledSample_eq, inter_univ]

/-- For every positive sample size $n \ge 1$ and sample $s \in I^n$, the positively labeled sample
set under target $I$ is nonempty. -/
theorem nonempty_posSamplePoints_labeledSample_univ (n : ℕ+) (s : Fin n → I) :
    (posSamplePoints (labeledSample (Set.univ : Set I) s)).Nonempty := by
  rw [posSamplePoints_labeledSample_univ]
  exact ⟨s ⟨0, n.pos⟩, ⟨0, n.pos⟩, rfl⟩

/-- `addNullIdeal.ord.ToType` carries a canonical `ConditionallyCompleteLinearOrderBot` structure
induced by its well-founded linear order and nonemptiness. -/
instance instConditionallyCompleteLinearOrderBotAddNullIdealOrdToType :
    ConditionallyCompleteLinearOrderBot addNullIdeal.ord.ToType :=
  let _ : OrderBot addNullIdeal.ord.ToType := WellFoundedLT.toOrderBot addNullIdeal.ord.ToType
  WellFoundedLT.conditionallyCompleteLinearOrderBot addNullIdeal.ord.ToType

/-- Minimum tower stage $\rho(P) = \min\{\alpha < \mathrm{add}(\mathcal{N}) : P \subseteq
C_\alpha\}$ covering a subset $P \subseteq I$. -/
def minCoverIndex (P : Set I) : addNullIdeal.ord.ToType :=
  sInf {α : addNullIdeal.ord.ToType | P ⊆ adaptedNullTower α}

/-- Explicit unfolding of `minCoverIndex`. -/
theorem minCoverIndex_def (P : Set I) :
    minCoverIndex P = sInf {α : addNullIdeal.ord.ToType | P ⊆ adaptedNullTower α} :=
  rfl

private theorem nonempty_coverSet_finset :
    ∀ F : Finset I, (F : Set I) ⊆ zfcUnionSet →
      {α : addNullIdeal.ord.ToType | (F : Set I) ⊆ adaptedNullTower α}.Nonempty := by
  classical
  intro F
  refine Finset.induction_on F ?_ ?_
  · intro _
    obtain ⟨α₀⟩ := (inferInstance : Nonempty addNullIdeal.ord.ToType)
    exact ⟨α₀, by simp⟩
  · intro x G _ ih hsub
    have hx : x ∈ zfcUnionSet := hsub (by simp)
    have hG : (G : Set I) ⊆ zfcUnionSet :=
      (Finset.coe_subset.mpr (Finset.subset_insert x G)).trans hsub
    obtain ⟨α₁, hx₁⟩ := mem_zfcUnionSet_iff.mp hx
    obtain ⟨α₂, hG₂⟩ := ih hG
    refine ⟨max α₁ α₂, ?_⟩
    change ((insert x G : Finset I) : Set I) ⊆ adaptedNullTower (max α₁ α₂)
    rw [Finset.coe_insert, insert_subset_iff]
    exact ⟨monotone_adaptedNullTower (le_max_left α₁ α₂) hx₁,
      hG₂.trans (monotone_adaptedNullTower (le_max_right α₁ α₂))⟩

/-- Every finite subset $P \subseteq Y$ is contained in `adaptedNullTower α` for at least one stage
$\alpha < \mathrm{add}(\mathcal{N})$. -/
theorem nonempty_coverSet_of_finite_subset_zfcUnionSet {P : Set I} (hfin : P.Finite)
    (hsub : P ⊆ zfcUnionSet) :
    {α : addNullIdeal.ord.ToType | P ⊆ adaptedNullTower α}.Nonempty := by
  have hcoe : (hfin.toFinset : Set I) = P := hfin.coe_toFinset
  rw [← hcoe] at hsub ⊢
  exact nonempty_coverSet_finset hfin.toFinset hsub

/-- For every finite subset $P \subseteq Y$, stage `minCoverIndex P` of `adaptedNullTower` contains
$P$. -/
theorem subset_adaptedNullTower_minCoverIndex {P : Set I} (hfin : P.Finite)
    (hsub : P ⊆ zfcUnionSet) : P ⊆ adaptedNullTower (minCoverIndex P) := by
  rw [minCoverIndex_def]
  exact csInf_mem (nonempty_coverSet_of_finite_subset_zfcUnionSet hfin hsub)

/-- If $P \subseteq C_\beta$, then $\rho(P) \le \beta$. -/
theorem minCoverIndex_le_of_subset {P : Set I} {β : addNullIdeal.ord.ToType}
    (hβ : P ⊆ adaptedNullTower β) : minCoverIndex P ≤ β := by
  rw [minCoverIndex_def]
  exact csInf_le (OrderBot.bddBelow _) hβ

/-- The proper learning rule $L = (L_n)_{n \ge 1}$ for `zfcConceptClass` returning $\emptyset$ when
$P(\sigma) = \emptyset$, $C_{\rho(P(\sigma))}$ when $\emptyset \neq P(\sigma) \subseteq Y$, and $I$
when $P(\sigma) \nsubseteq Y$. -/
def zfcLearner : LearningRule zfcConceptClass := fun n (w : Fin n → I × Fin 2) ↦
  let _ := Classical.propDecidable
  if posSamplePoints w = ∅ then
    ⟨∅, empty_mem_zfcConceptClass⟩
  else if posSamplePoints w ⊆ zfcUnionSet then
    ⟨adaptedNullTower (minCoverIndex (posSamplePoints w)),
      adaptedNullTower_mem_zfcConceptClass _⟩
  else
    ⟨Set.univ, univ_mem_zfcConceptClass⟩

/-- Explicit unfolding of `zfcLearner`. -/
theorem zfcLearner_def (n : ℕ+) (w : Fin n → I × Fin 2) :
    zfcLearner n w =
      let _ := Classical.propDecidable
      if posSamplePoints w = ∅ then
        ⟨∅, empty_mem_zfcConceptClass⟩
      else if posSamplePoints w ⊆ zfcUnionSet then
        ⟨adaptedNullTower (minCoverIndex (posSamplePoints w)),
          adaptedNullTower_mem_zfcConceptClass _⟩
      else
        ⟨Set.univ, univ_mem_zfcConceptClass⟩ :=
  rfl

/-- `zfcLearner` outputs $\emptyset$ when $P(\sigma) = \emptyset$. -/
theorem zfcLearner_coe_of_posSamplePoints_eq_empty {n : ℕ+} {w : Fin n → I × Fin 2}
    (hempty : posSamplePoints w = ∅) :
    (zfcLearner n w : Set I) = ∅ := by
  classical
  rw [zfcLearner_def, ite_eq_left hempty]

/-- `zfcLearner` outputs $C_{\rho(P(\sigma))}$ when $\emptyset \neq P(\sigma) \subseteq Y$. -/
theorem zfcLearner_coe_of_nonempty_of_subset {n : ℕ+} {w : Fin n → I × Fin 2}
    (hne : (posSamplePoints w).Nonempty) (hsub : posSamplePoints w ⊆ zfcUnionSet) :
    (zfcLearner n w : Set I) = adaptedNullTower (minCoverIndex (posSamplePoints w)) := by
  classical
  rw [zfcLearner_def, ite_eq_right hne.ne_empty, ite_eq_left hsub]

/-- `zfcLearner` outputs $I$ (`Set.univ`) when $P(\sigma) \nsubseteq Y$. -/
theorem zfcLearner_coe_of_not_subset {n : ℕ+} {w : Fin n → I × Fin 2}
    (hnot : ¬ posSamplePoints w ⊆ zfcUnionSet) :
    (zfcLearner n w : Set I) = Set.univ := by
  classical
  have hne : posSamplePoints w ≠ ∅ := by
    intro heq
    exact hnot (heq.symm ▸ empty_subset zfcUnionSet)
  rw [zfcLearner_def, ite_eq_right hne, ite_eq_right hnot]

/-! ### 3. Consistency of the learning rule -/

/-- `zfcLearner` is a consistent proper learning rule for `zfcConceptClass`. -/
theorem isConsistentLearner_zfcLearner : IsConsistentLearner zfcLearner := by
  rw [isConsistentLearner_iff]
  intro C hC n s i
  rcases mem_zfcConceptClass_iff.mp hC with rfl | rfl | ⟨β, rfl⟩
  · rw [zfcLearner_coe_of_posSamplePoints_eq_empty (posSamplePoints_labeledSample_empty s)]
  · by_cases hsub : posSamplePoints (labeledSample (Set.univ : Set I) s) ⊆ zfcUnionSet
    · rw [zfcLearner_coe_of_nonempty_of_subset
        (nonempty_posSamplePoints_labeledSample_univ n s) hsub]
      have hcov : posSamplePoints (labeledSample (Set.univ : Set I) s) ⊆
          adaptedNullTower
            (minCoverIndex (posSamplePoints (labeledSample (Set.univ : Set I) s))) :=
        subset_adaptedNullTower_minCoverIndex (finite_posSamplePoints _) hsub
      have hsi : s i ∈ posSamplePoints (labeledSample (Set.univ : Set I) s) := by
        rw [posSamplePoints_labeledSample_univ]
        exact ⟨i, rfl⟩
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hcov hsi⟩
    · rw [zfcLearner_coe_of_not_subset hsub]
  · let w := labeledSample (adaptedNullTower β) s
    rcases (posSamplePoints w).eq_empty_or_nonempty with hempty | hne
    · rw [zfcLearner_coe_of_posSamplePoints_eq_empty hempty]
      refine ⟨False.elim, fun hsi ↦ ?_⟩
      have hmem : s i ∈ posSamplePoints w := by
        rw [posSamplePoints_labeledSample_eq]
        exact ⟨⟨i, rfl⟩, hsi⟩
      rw [hempty] at hmem
      exact hmem
    · have hP_sub_β : posSamplePoints w ⊆ adaptedNullTower β := by
        rw [posSamplePoints_labeledSample_eq]
        exact inter_subset_right
      have hβ_sub_Y : adaptedNullTower β ⊆ zfcUnionSet := fun x hx ↦
        mem_zfcUnionSet_iff.mpr ⟨β, hx⟩
      have hP_sub_Y : posSamplePoints w ⊆ zfcUnionSet := hP_sub_β.trans hβ_sub_Y
      rw [zfcLearner_coe_of_nonempty_of_subset hne hP_sub_Y]
      have hcov : posSamplePoints w ⊆ adaptedNullTower (minCoverIndex (posSamplePoints w)) :=
        subset_adaptedNullTower_minCoverIndex (finite_posSamplePoints w) hP_sub_Y
      have hupper : adaptedNullTower (minCoverIndex (posSamplePoints w)) ⊆ adaptedNullTower β :=
        monotone_adaptedNullTower (minCoverIndex_le_of_subset hP_sub_β)
      refine ⟨fun hsi ↦ hupper hsi, fun hsi ↦ hcov ?_⟩
      rw [posSamplePoints_labeledSample_eq]
      exact ⟨⟨i, rfl⟩, hsi⟩

/-! ### 4. Risk one on $Y^n$, outer probability one, and failure of PAC learnability -/

/-- Against target $I$, if every coordinate of $s \in I^n$ belongs to $Y$, then `zfcLearner` outputs
$C_{\rho(\mathrm{range}(s))}$. -/
theorem zfcLearner_labeledSample_univ_of_mem_pi (n : ℕ+) {s : Fin n → I}
    (hs : s ∈ Set.univ.pi fun _ : Fin n ↦ zfcUnionSet) :
    (zfcLearner n (labeledSample Set.univ s) : Set I) =
      adaptedNullTower (minCoverIndex (Set.range s)) := by
  have hsub : posSamplePoints (labeledSample (Set.univ : Set I) s) ⊆ zfcUnionSet := by
    rw [posSamplePoints_labeledSample_univ]
    rintro _ ⟨i, rfl⟩
    exact hs i (mem_univ i)
  rw [zfcLearner_coe_of_nonempty_of_subset
    (nonempty_posSamplePoints_labeledSample_univ n s) hsub, posSamplePoints_labeledSample_univ]

/-- Against target $I$, if at least one coordinate of $s \in I^n$ lies outside $Y$, then
`zfcLearner` outputs $I$ (`Set.univ`). -/
theorem zfcLearner_labeledSample_univ_of_notMem_pi (n : ℕ+) {s : Fin n → I}
    (hs : s ∉ Set.univ.pi fun _ : Fin n ↦ zfcUnionSet) :
    (zfcLearner n (labeledSample Set.univ s) : Set I) = Set.univ := by
  have hnot : ¬ posSamplePoints (labeledSample (Set.univ : Set I) s) ⊆ zfcUnionSet := by
    rw [posSamplePoints_labeledSample_univ]
    intro hsub
    exact hs fun i _ ↦ hsub ⟨i, rfl⟩
  exact zfcLearner_coe_of_not_subset hnot

/-- Against target $I$ under `adaptedNullMeasure`, the true risk of `zfcLearner` at sample size
$n \ge 1$ equals the indicator function $\mathbf{1}_{Y^n}(s)$. -/
theorem trueRisk_zfcLearner_univ (n : ℕ+) (s : Fin n → I) :
    trueRisk zfcLearner Set.univ adaptedNullMeasure n s =
      (Set.univ.pi fun _ : Fin n ↦ zfcUnionSet).indicator 1 s := by
  by_cases hs : s ∈ Set.univ.pi fun _ : Fin n ↦ zfcUnionSet
  · rw [indicator_of_mem hs, Pi.one_apply]
    refine trueRisk_univ_eq_one_of_measure_eq_zero ?_
    rw [zfcLearner_labeledSample_univ_of_mem_pi n hs]
    exact adaptedNullMeasure_adaptedNullTower _
  · rw [indicator_of_notMem hs]
    exact trueRisk_eq_zero_of_eq (zfcLearner_labeledSample_univ_of_notMem_pi n hs)

/-- Every sample $s \in Y^n$ incurs true risk $1$ under `zfcLearner` against target $I$ and
`adaptedNullMeasure`. -/
theorem trueRisk_zfcLearner_univ_eq_one_of_mem {n : ℕ+} {s : Fin n → I}
    (hs : s ∈ Set.univ.pi fun _ : Fin n ↦ zfcUnionSet) :
    trueRisk zfcLearner Set.univ adaptedNullMeasure n s = 1 := by
  rw [trueRisk_zfcLearner_univ n s, indicator_of_mem hs, Pi.one_apply]

/-- For every $n \ge 1$ and $0 \le \varepsilon < 1$, the bad-sample event of `zfcLearner` against
target $I$ and `adaptedNullMeasure` equals $Y^n$. -/
theorem badSampleEvent_zfcLearner_univ_eq (n : ℕ+) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    badSampleEvent zfcLearner Set.univ adaptedNullMeasure n ε =
      Set.univ.pi fun _ : Fin n ↦ zfcUnionSet := by
  ext s
  rw [mem_badSampleEvent_iff, trueRisk_zfcLearner_univ n s]
  by_cases hs : s ∈ Set.univ.pi fun _ : Fin n ↦ zfcUnionSet
  · simp [hs, hε1]
  · simp [hs, not_lt.mpr hε0]

/-- For every $n \ge 1$ and $0 \le \varepsilon < 1$, the bad-sample event of `zfcLearner` against
target $I$ and `adaptedNullMeasure` has outer product measure $1$. -/
theorem outerMeasure_badSampleEvent_zfcLearner_univ (n : ℕ+) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin n ↦ adaptedNullMeasure).toOuterMeasure
      (badSampleEvent zfcLearner Set.univ adaptedNullMeasure n ε) = 1 := by
  rw [badSampleEvent_zfcLearner_univ_eq n hε0 hε1]
  exact outerMeasure_pi_const_eq_one adaptedNullMeasure outerMeasure_zfcUnionSet n

/-- For every $n \ge 1$ and $0 \le \varepsilon < 1$, the bad-sample event of `zfcLearner` against
target $I$ and `adaptedNullMeasure` has real-valued outer product measure $1$. -/
theorem measureReal_badSampleEvent_zfcLearner_univ (n : ℕ+) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin n ↦ adaptedNullMeasure).real
      (badSampleEvent zfcLearner Set.univ adaptedNullMeasure n ε) = 1 := by
  rw [badSampleEvent_zfcLearner_univ_eq n hε0 hε1]
  exact measureReal_pi_const_eq_one adaptedNullMeasure outerMeasure_zfcUnionSet n

/-- The consistent proper learner `zfcLearner` is not PAC. -/
theorem not_isPACLearner_zfcLearner : ¬ IsPACLearner zfcLearner :=
  not_isPACLearner_of_outerMeasure_badSampleEvent_eq_one univ_mem_zfcConceptClass
    adaptedNullMeasure (ε := 1 / 2) (by norm_num) fun n ↦
      outerMeasure_badSampleEvent_zfcLearner_univ n (by norm_num) (by norm_num)

/-- The Borel concept class `zfcConceptClass` of VC dimension $1$ is not consistently PAC
learnable. -/
theorem not_isConsistentlyPACLearnable_zfcConceptClass :
    ¬ IsConsistentlyPACLearnable zfcConceptClass :=
  not_isConsistentlyPACLearnable_of_consistent_not_pac isConsistentLearner_zfcLearner
    not_isPACLearner_zfcLearner

/-! ### 5. Main counterexample theorems -/

/-- There exist a Borel concept class $\mathcal{C}$ on $I = [0, 1]$ of Vapnik–Chervonenkis
dimension $1$ and a consistent proper learning rule for $\mathcal{C}$ that is not PAC. -/
theorem exists_borel_vcDim_one_consistent_not_pac :
    ∃ (𝒞 : Set (Set I)) (L : LearningRule 𝒞),
      IsBorelConceptClass 𝒞 ∧ vcDim 𝒞 = 1 ∧ IsConsistentLearner L ∧ ¬ IsPACLearner L :=
  ⟨zfcConceptClass, zfcLearner, isBorelConceptClass_zfcConceptClass, vcDim_zfcConceptClass,
    isConsistentLearner_zfcLearner, not_isPACLearner_zfcLearner⟩

/-- Quantitative strengthening: there exist a Borel concept class $\mathcal{C}$ on $I = [0, 1]$ of
VC dimension $1$, a consistent non-PAC proper learning rule $L$ for $\mathcal{C}$, a Borel
probability measure $\mu$ on $I$, and a target concept $C \in \mathcal{C}$ such that at every
sample size $n \ge 1$ the rule incurs true risk $1$ on a sample set of outer product probability
$1$. -/
theorem exists_borel_vcDim_one_consistent_trueRisk_one_outerMeasure_one :
    ∃ (𝒞 : Set (Set I)) (L : LearningRule 𝒞) (μ : Measure I) (C : Set I),
      IsBorelConceptClass 𝒞 ∧ vcDim 𝒞 = 1 ∧ IsConsistentLearner L ∧ ¬ IsPACLearner L ∧
        IsProbabilityMeasure μ ∧ C ∈ 𝒞 ∧
        ∀ n : ℕ+, ∃ S : Set (Fin n → I),
          (Measure.pi fun _ : Fin n ↦ μ).toOuterMeasure S = 1 ∧
          ∀ s ∈ S, trueRisk L C μ n s = 1 :=
  ⟨zfcConceptClass, zfcLearner, adaptedNullMeasure, Set.univ,
    isBorelConceptClass_zfcConceptClass, vcDim_zfcConceptClass, isConsistentLearner_zfcLearner,
    not_isPACLearner_zfcLearner, inferInstance, univ_mem_zfcConceptClass, fun n ↦
      ⟨Set.univ.pi fun _ : Fin n ↦ zfcUnionSet,
        outerMeasure_pi_const_eq_one adaptedNullMeasure outerMeasure_zfcUnionSet n,
        fun _ hs ↦ trueRisk_zfcLearner_univ_eq_one_of_mem hs⟩⟩

/-- Not every Borel concept class on $I = [0, 1]$ of finite VC dimension is consistently PAC
learnable. -/
theorem not_forall_borel_finite_vcDim_isConsistentlyPACLearnable :
    ¬ ∀ 𝒞 : Set (Set I), IsBorelConceptClass 𝒞 → vcDim 𝒞 < ⊤ → IsConsistentlyPACLearnable 𝒞 := by
  intro h
  apply not_isConsistentlyPACLearnable_zfcConceptClass
  refine h zfcConceptClass isBorelConceptClass_zfcConceptClass ?_
  rw [vcDim_zfcConceptClass]
  exact ENat.one_lt_top

end Papers.arxiv_2608_30246
end
