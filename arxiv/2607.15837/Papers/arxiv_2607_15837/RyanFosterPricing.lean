module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.Branching
public import Papers.arxiv_2607_15837.BidirectionalLabeling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ryan–Foster Label Resources, Bidirectional Merging, and Dominance Repairs

Formalizes the pricing-side Ryan–Foster label resource updates, bidirectional merge condition, and
dominance rule from Section 6 (`\label{sec:bnp}`, `main.tex:784–791`) of Mohammed Ghannam, Ambros
Gleixner, Gioni Mexi, and Edward Lam, *"A Numerically-safe Branch-Price-and-Cut Algorithm for the
Length-Constrained Cycle Partition Problem"*, `arXiv:2607.15837v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Ryan–Foster label resources**: `Papers.arxiv_2607_15837.rfMustOfSet`, `rfCannotOfSet`,
  `rfLabelMust`, `rfLabelCannot`, `rfLabelMust_extendLabel`, `rfLabelCannot_extendLabel`,
  `respectsRFBranch_iff_resources`.
- **Bidirectional merge discrepancy & repair**: `exists_counterexample_rf_merge_missing_start`,
  `CanMergeRF`, `canMergeRF_iff_respectsRFBranch`.
- **Dominance rule discrepancy & repair**: `LiteralRFDominates`,
  `exists_counterexample_rf_dominance_unsound`, `SoundRFDominates`, `soundRFDominates_sound`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`, lines 784–791):
- Label resources and incremental updates (`main.tex:786–787`): `rfMustOfSet`, `rfCannotOfSet`,
  `rfLabelMust`, `rfLabelCannot`, `rfLabelMust_initialLabel`, `rfLabelCannot_initialLabel`,
  `rfLabelMust_extendLabel`, `rfLabelCannot_extendLabel`, `respectsRFBranch_iff_resources`.
- Bidirectional merge condition (`main.tex:790`): `exists_counterexample_rf_merge_missing_start`,
  `CanMergeRF`, `canMergeRF_iff_respectsRFBranch`.
- Dominance rule (`main.tex:789`): `LiteralRFDominates`,
  `exists_counterexample_rf_dominance_unsound`, `SoundRFDominates`, `soundRFDominates_sound`.

## Formalization notes

Two discrepancies in the Ryan–Foster pricing rules (`main.tex:789–790`) are disproved and sharply
repaired:
- `main.tex:790`: the bidirectional merge check `m(ℓ_a) ∪ m(ℓ_b) ⊆ N(ℓ_a) ∪ N(ℓ_b)` omits the
  start vertex `s` (`exists_counterexample_rf_merge_missing_start`), repaired by `CanMergeRF`
  (`canMergeRF_iff_respectsRFBranch`).
- `main.tex:789`: adding `m(ℓ') ⊆ m(ℓ)` and `c(ℓ') ⊆ c(ℓ)` to dominance is unsound when a later
  suffix vertex requires a node visited by `ℓ` but skipped by `ℓ'`
  (`exists_counterexample_rf_dominance_unsound`), repaired by `SoundRFDominates`
  (`soundRFDominates_sound`).
-/

public section

namespace Papers.arxiv_2607_15837

/-! ### Ryan–Foster Label Resources and Two Formalization Repairs (`main.tex:784–791`) -/

section RyanFosterPricing
variable {V : Type*}

/-- Accumulated must-set $\bigcup_{u \in S} M_u$ for a vertex set `S`. -/
def rfMustOfSet [DecidableEq V] (rf : RFBranchState V) (S : Finset V) : Finset V :=
  S.biUnion rf.must

lemma rfMustOfSet_def [DecidableEq V] (rf : RFBranchState V) (S : Finset V) :
    rfMustOfSet rf S = S.biUnion rf.must := by rfl

@[simp, grind =] lemma mem_rfMustOfSet [DecidableEq V] {rf : RFBranchState V} {S : Finset V}
    {v : V} : v ∈ rfMustOfSet rf S ↔ ∃ u ∈ S, v ∈ rf.must u := by
  simp [rfMustOfSet_def]

/-- Accumulated cannot-set $\bigcup_{u \in S} C_u$ for a vertex set `S`. -/
def rfCannotOfSet [DecidableEq V] (rf : RFBranchState V) (S : Finset V) : Finset V :=
  S.biUnion rf.cannot

lemma rfCannotOfSet_def [DecidableEq V] (rf : RFBranchState V) (S : Finset V) :
    rfCannotOfSet rf S = S.biUnion rf.cannot := by rfl

@[simp, grind =] lemma mem_rfCannotOfSet [DecidableEq V] {rf : RFBranchState V} {S : Finset V}
    {v : V} : v ∈ rfCannotOfSet rf S ↔ ∃ u ∈ S, v ∈ rf.cannot u := by
  simp [rfCannotOfSet_def]

/-- Label must-resource $m(\ell) = \bigcup_{u \in \{s\} \cup \mathscr{N}(\ell)} M_u$
(`main.tex:786–787`). -/
def rfLabelMust [DecidableEq V] (rf : RFBranchState V) (s : V) (ℓ : PathLabel V) : Finset V :=
  rfMustOfSet rf (insert s ℓ.nodes)

lemma rfLabelMust_def [DecidableEq V] (rf : RFBranchState V) (s : V) (ℓ : PathLabel V) :
    rfLabelMust rf s ℓ = rfMustOfSet rf (insert s ℓ.nodes) := by rfl

@[simp, grind =] lemma mem_rfLabelMust [DecidableEq V] {rf : RFBranchState V} {s : V}
    {ℓ : PathLabel V} {v : V} :
    v ∈ rfLabelMust rf s ℓ ↔ ∃ u ∈ insert s ℓ.nodes, v ∈ rf.must u := by
  simp [rfLabelMust_def]

/-- Label cannot-resource $c(\ell) = \bigcup_{u \in \{s\} \cup \mathscr{N}(\ell)} C_u$
(`main.tex:786–787`). -/
def rfLabelCannot [DecidableEq V] (rf : RFBranchState V) (s : V) (ℓ : PathLabel V) : Finset V :=
  rfCannotOfSet rf (insert s ℓ.nodes)

lemma rfLabelCannot_def [DecidableEq V] (rf : RFBranchState V) (s : V) (ℓ : PathLabel V) :
    rfLabelCannot rf s ℓ = rfCannotOfSet rf (insert s ℓ.nodes) := by rfl

@[simp, grind =] lemma mem_rfLabelCannot [DecidableEq V] {rf : RFBranchState V} {s : V}
    {ℓ : PathLabel V} {v : V} :
    v ∈ rfLabelCannot rf s ℓ ↔ ∃ u ∈ insert s ℓ.nodes, v ∈ rf.cannot u := by
  simp [rfLabelCannot_def]

@[simp, grind =] lemma rfLabelMust_initialLabel [DecidableEq V] (rf : RFBranchState V) (q : V → ℝ)
    (s : V) : rfLabelMust rf s (initialLabel q s) = rf.must s := by
  ext v; simp

@[simp, grind =] lemma rfLabelCannot_initialLabel [DecidableEq V] (rf : RFBranchState V)
    (q : V → ℝ) (s : V) : rfLabelCannot rf s (initialLabel q s) = rf.cannot s := by
  ext v; simp

/-- Incremental must-resource update $m(\ell^+) = m(\ell) \cup M_v$ (`main.tex:787`). -/
@[simp, grind =] theorem rfLabelMust_extendLabel [DecidableEq V] (rf : RFBranchState V)
    (t : V → V → ℝ) (q π : V → ℝ) (s : V) (ℓ : PathLabel V) (v : V) :
    rfLabelMust rf s (extendLabel t q π ℓ v) = rfLabelMust rf s ℓ ∪ rf.must v := by
  ext x
  simp only [mem_rfLabelMust, extendLabel_nodes, Finset.mem_union, Finset.mem_insert]
  constructor
  · rintro ⟨u, rfl | rfl | hu, hxu⟩
    · exact Or.inl ⟨u, Or.inl rfl, hxu⟩
    · exact Or.inr hxu
    · exact Or.inl ⟨u, Or.inr hu, hxu⟩
  · rintro (⟨u, rfl | hu, hxu⟩ | hxv)
    · exact ⟨u, Or.inl rfl, hxu⟩
    · exact ⟨u, Or.inr (Or.inr hu), hxu⟩
    · exact ⟨v, Or.inr (Or.inl rfl), hxv⟩

/-- Incremental cannot-resource update $c(\ell^+) = c(\ell) \cup C_v$ (`main.tex:787`). -/
@[simp, grind =] theorem rfLabelCannot_extendLabel [DecidableEq V] (rf : RFBranchState V)
    (t : V → V → ℝ) (q π : V → ℝ) (s : V) (ℓ : PathLabel V) (v : V) :
    rfLabelCannot rf s (extendLabel t q π ℓ v) = rfLabelCannot rf s ℓ ∪ rf.cannot v := by
  ext x
  simp only [mem_rfLabelCannot, extendLabel_nodes, Finset.mem_union, Finset.mem_insert]
  constructor
  · rintro ⟨u, rfl | rfl | hu, hxu⟩
    · exact Or.inl ⟨u, Or.inl rfl, hxu⟩
    · exact Or.inr hxu
    · exact Or.inl ⟨u, Or.inr hu, hxu⟩
  · rintro (⟨u, rfl | hu, hxu⟩ | hxv)
    · exact ⟨u, Or.inl rfl, hxu⟩
    · exact ⟨u, Or.inr (Or.inr hu), hxu⟩
    · exact ⟨v, Or.inr (Or.inl rfl), hxv⟩

/-- Characterization of `RespectsRFBranch` in terms of accumulated must- and cannot-sets. -/
theorem respectsRFBranch_iff_resources [DecidableEq V] {G : SimpleGraph V}
    (rf : RFBranchState V) (C : ElementaryCycle G) :
    RespectsRFBranch rf C ↔
      rfMustOfSet rf C.nodes ⊆ C.nodes ∧ Disjoint (rfCannotOfSet rf C.nodes) C.nodes := by
  rw [respectsRFBranch_iff, Finset.subset_iff, Finset.disjoint_left]
  constructor
  · rintro ⟨hm, hc⟩
    exact ⟨fun v hv ↦ let ⟨u, hu, hvu⟩ := mem_rfMustOfSet.mp hv; hm u hu v hvu,
      fun v hv ↦ let ⟨u, hu, hvu⟩ := mem_rfCannotOfSet.mp hv; hc u hu v hvu⟩
  · rintro ⟨hm, hc⟩
    exact ⟨fun u hu v hvu ↦ hm (mem_rfMustOfSet.mpr ⟨u, hu, hvu⟩),
      fun u hu v hvu ↦ hc (mem_rfCannotOfSet.mpr ⟨u, hu, hvu⟩)⟩

/-- **Discrepancy A (`main.tex:790`, RF bidirectional merge missing `{s}`)**: on the triangle `K₃`
(`Fin 3`, `t = 1`, `q = 4`) with `s = 0` and must-pair `(0, 1)`, the valid labels `0 → 1 → 2` and
`0 → 2` satisfy `CanMerge` and merge to the RF-respecting cycle `(0, 1, 2, 0)`, yet the literal
line-790 condition `rfLabelMust rf 0 ℓ_a ∪ rfLabelMust rf 0 ℓ_b ⊆ ℓ_a.nodes ∪ ℓ_b.nodes` fails
because `0 = s ∉ ℓ_a.nodes ∪ ℓ_b.nodes`. -/
theorem exists_counterexample_rf_merge_missing_start :
    ∃ (G : SimpleGraph (Fin 3)) (t : Fin 3 → Fin 3 → ℝ) (q π : Fin 3 → ℝ)
      (rf : RFBranchState (Fin 3)) (ℓ_a ℓ_b : PathLabel (Fin 3))
      (hva : ValidLabel G t q π 0 ℓ_a) (hvb : ValidLabel G t q π 0 ℓ_b)
      (hm : CanMerge 0 ℓ_a ℓ_b),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 < t u v) ∧ (∀ i, 0 < q i) ∧
      (∀ u, u ∉ rf.must u ∧ u ∉ rf.cannot u ∧ Disjoint (rf.must u) (rf.cannot u)) ∧
      Disjoint (rfLabelCannot rf 0 ℓ_a) (insert 0 ℓ_a.nodes) ∧
      Disjoint (rfLabelCannot rf 0 ℓ_b) (insert 0 ℓ_b.nodes) ∧
      ℓ_a.time ≤ ℓ_a.minCrit ∧ ℓ_b.time ≤ ℓ_b.minCrit ∧
      RespectsRFBranch rf (mergeLabels hva hvb hm) ∧
      ¬ (rfLabelMust rf 0 ℓ_a ∪ rfLabelMust rf 0 ℓ_b ⊆ ℓ_a.nodes ∪ ℓ_b.nodes) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let t : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  let q : Fin 3 → ℝ := fun _ ↦ 4
  let π : Fin 3 → ℝ := fun _ ↦ 0
  let rf : RFBranchState (Fin 3) := RFBranchState.empty.addMust 0 1
  let ℓ_a : PathLabel (Fin 3) :=
    extendLabel t q π (extendLabel t q π (initialLabel q 0) 1) 2
  let ℓ_b : PathLabel (Fin 3) := extendLabel t q π (initialLabel q 0) 2
  have hva1 : ValidLabel G t q π 0 (extendLabel t q π (initialLabel q 0) 1) :=
    validLabel_extendLabel (validLabel_initialLabel G) (by simp) (by simp [G]) (by simp)
  have hva : ValidLabel G t q π 0 ℓ_a :=
    validLabel_extendLabel hva1 (by simp) (by simp [G]) (by simp)
  have hvb : ValidLabel G t q π 0 ℓ_b :=
    validLabel_extendLabel (validLabel_initialLabel G) (by simp) (by simp [G]) (by simp)
  have hm : CanMerge 0 ℓ_a ℓ_b := by
    rw [canMerge_iff]
    refine ⟨by simp [ℓ_a, ℓ_b], by simp [ℓ_a], ?_, ?_⟩
    · ext x; fin_cases x <;> simp [ℓ_a, ℓ_b]
    · simp only [ℓ_a, ℓ_b, extendLabel_time, extendLabel_minCrit, initialLabel_time,
        initialLabel_minCrit, t, q]; norm_num
  have hrf_inv : ∀ u, u ∉ rf.must u ∧ u ∉ rf.cannot u ∧ Disjoint (rf.must u) (rf.cannot u) := by
    intro u; fin_cases u <;> simp [rf]
  have hca : Disjoint (rfLabelCannot rf 0 ℓ_a) (insert 0 ℓ_a.nodes) := by
    rw [Finset.disjoint_left]; intro x hx; simp [rf, rfLabelCannot] at hx
  have hcb : Disjoint (rfLabelCannot rf 0 ℓ_b) (insert 0 ℓ_b.nodes) := by
    rw [Finset.disjoint_left]; intro x hx; simp [rf, rfLabelCannot] at hx
  have hta : ℓ_a.time ≤ ℓ_a.minCrit := by
    simp only [ℓ_a, extendLabel_time, extendLabel_minCrit, initialLabel_time,
      initialLabel_minCrit, t, q]; norm_num
  have htb : ℓ_b.time ≤ ℓ_b.minCrit := by
    simp only [ℓ_b, extendLabel_time, extendLabel_minCrit, initialLabel_time,
      initialLabel_minCrit, t, q]; norm_num
  refine ⟨G, t, q, π, rf, ℓ_a, ℓ_b, hva, hvb, hm, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num [t],
    fun _ ↦ by norm_num [q], hrf_inv, hca, hcb, hta, htb, ?_, ?_⟩
  · rw [respectsRFBranch_iff]
    refine ⟨fun u _ v hv ↦ ?_, fun u _ v hv ↦ by simp [rf] at hv⟩
    rw [nodes_mergeLabels hva hvb hm]
    fin_cases v <;> simp [ℓ_a, ℓ_b]
  · intro hsub
    have h0_mem : (0 : Fin 3) ∈ rfLabelMust rf 0 ℓ_a ∪ rfLabelMust rf 0 ℓ_b := by
      refine Finset.mem_union_left _ (mem_rfLabelMust.mpr ⟨1, ?_, ?_⟩)
      · simp [ℓ_a]
      · simp [rf]
    have h0_in := hsub h0_mem
    simp [ℓ_a, ℓ_b] at h0_in

/-- Repaired bidirectional merge predicate for Ryan–Foster branching, including the start node `s`
in the visited node set (`main.tex:790`). -/
def CanMergeRF [DecidableEq V] (rf : RFBranchState V) (s : V) (ℓ_a ℓ_b : PathLabel V) : Prop :=
  CanMerge s ℓ_a ℓ_b ∧
    Disjoint (rfLabelCannot rf s ℓ_a) (insert s ℓ_a.nodes) ∧
    Disjoint (rfLabelCannot rf s ℓ_b) (insert s ℓ_b.nodes) ∧
    Disjoint (rfLabelCannot rf s ℓ_a) (insert s ℓ_b.nodes) ∧
    Disjoint (rfLabelCannot rf s ℓ_b) (insert s ℓ_a.nodes) ∧
    rfLabelMust rf s ℓ_a ∪ rfLabelMust rf s ℓ_b ⊆ insert s (ℓ_a.nodes ∪ ℓ_b.nodes)

lemma canMergeRF_def [DecidableEq V] (rf : RFBranchState V) (s : V) (ℓ_a ℓ_b : PathLabel V) :
    CanMergeRF rf s ℓ_a ℓ_b =
      (CanMerge s ℓ_a ℓ_b ∧
        Disjoint (rfLabelCannot rf s ℓ_a) (insert s ℓ_a.nodes) ∧
        Disjoint (rfLabelCannot rf s ℓ_b) (insert s ℓ_b.nodes) ∧
        Disjoint (rfLabelCannot rf s ℓ_a) (insert s ℓ_b.nodes) ∧
        Disjoint (rfLabelCannot rf s ℓ_b) (insert s ℓ_a.nodes) ∧
        rfLabelMust rf s ℓ_a ∪ rfLabelMust rf s ℓ_b ⊆ insert s (ℓ_a.nodes ∪ ℓ_b.nodes)) := by rfl

@[simp, grind =] lemma canMergeRF_iff [DecidableEq V] {rf : RFBranchState V} {s : V}
    {ℓ_a ℓ_b : PathLabel V} :
    CanMergeRF rf s ℓ_a ℓ_b ↔
      CanMerge s ℓ_a ℓ_b ∧
        Disjoint (rfLabelCannot rf s ℓ_a) (insert s ℓ_a.nodes) ∧
        Disjoint (rfLabelCannot rf s ℓ_b) (insert s ℓ_b.nodes) ∧
        Disjoint (rfLabelCannot rf s ℓ_a) (insert s ℓ_b.nodes) ∧
        Disjoint (rfLabelCannot rf s ℓ_b) (insert s ℓ_a.nodes) ∧
        rfLabelMust rf s ℓ_a ∪ rfLabelMust rf s ℓ_b ⊆ insert s (ℓ_a.nodes ∪ ℓ_b.nodes) := by rfl

/-- Exact soundness and completeness of the repaired Ryan–Foster bidirectional merge condition
`CanMergeRF`: a mergeable pair `(ℓ_a, ℓ_b)` satisfies `CanMergeRF` if and only if its merged cycle
respects `rf`. -/
theorem canMergeRF_iff_respectsRFBranch [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q π : V → ℝ} {rf : RFBranchState V} {s : V} {ℓ_a ℓ_b : PathLabel V}
    (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hm : CanMerge s ℓ_a ℓ_b) :
    CanMergeRF rf s ℓ_a ℓ_b ↔ RespectsRFBranch rf (mergeLabels hva hvb hm) := by
  have hunion : (mergeLabels hva hvb hm).nodes = insert s ℓ_a.nodes ∪ insert s ℓ_b.nodes := by
    rw [nodes_mergeLabels hva hvb hm]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hins : insert s (ℓ_a.nodes ∪ ℓ_b.nodes) = insert s ℓ_a.nodes ∪ insert s ℓ_b.nodes := by
    ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  have hmust : rfMustOfSet rf (mergeLabels hva hvb hm).nodes =
      rfLabelMust rf s ℓ_a ∪ rfLabelMust rf s ℓ_b := by
    rw [hunion, rfMustOfSet_def, Finset.union_biUnion, ← rfMustOfSet_def, ← rfMustOfSet_def,
      ← rfLabelMust_def, ← rfLabelMust_def]
  have hcannot : rfCannotOfSet rf (mergeLabels hva hvb hm).nodes =
      rfLabelCannot rf s ℓ_a ∪ rfLabelCannot rf s ℓ_b := by
    rw [hunion, rfCannotOfSet_def, Finset.union_biUnion, ← rfCannotOfSet_def, ← rfCannotOfSet_def,
      ← rfLabelCannot_def, ← rfLabelCannot_def]
  rw [respectsRFBranch_iff_resources, hmust, hcannot, hunion, canMergeRF_iff, hins,
    Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  tauto

/-- Literal Ryan–Foster dominance rule stated in `main.tex:789`. -/
def LiteralRFDominates [DecidableEq V] (rf : RFBranchState V) (s : V)
    (ℓ_a ℓ_b : PathLabel V) : Prop :=
  Dominates ℓ_a ℓ_b ∧
    rfLabelMust rf s ℓ_a ⊆ rfLabelMust rf s ℓ_b ∧
    rfLabelCannot rf s ℓ_a ⊆ rfLabelCannot rf s ℓ_b

lemma literalRFDominates_def [DecidableEq V] (rf : RFBranchState V) (s : V)
    (ℓ_a ℓ_b : PathLabel V) :
    LiteralRFDominates rf s ℓ_a ℓ_b =
      (Dominates ℓ_a ℓ_b ∧
        rfLabelMust rf s ℓ_a ⊆ rfLabelMust rf s ℓ_b ∧
        rfLabelCannot rf s ℓ_a ⊆ rfLabelCannot rf s ℓ_b) := by rfl

@[simp, grind =] lemma literalRFDominates_iff [DecidableEq V] {rf : RFBranchState V} {s : V}
    {ℓ_a ℓ_b : PathLabel V} :
    LiteralRFDominates rf s ℓ_a ℓ_b ↔
      Dominates ℓ_a ℓ_b ∧
        rfLabelMust rf s ℓ_a ⊆ rfLabelMust rf s ℓ_b ∧
        rfLabelCannot rf s ℓ_a ⊆ rfLabelCannot rf s ℓ_b := by rfl

private def rfDomGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 5 ∧ v = 0) ∨ (u = 0 ∧ v = 5) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private lemma rfDomGraph_adj_1 {v : Fin 6} (h : rfDomGraph.Adj 1 v) : v = 0 ∨ v = 2 := by
  fin_cases v <;> simp [rfDomGraph] at h ⊢

private lemma rfDomGraph_adj_3 {v : Fin 6} (h : rfDomGraph.Adj 3 v) : v = 2 ∨ v = 4 := by
  fin_cases v <;> simp [rfDomGraph] at h ⊢

private lemma rfDomGraph_adj_5 {v : Fin 6} (h : rfDomGraph.Adj 5 v) : v = 0 ∨ v = 4 := by
  fin_cases v <;> simp [rfDomGraph] at h ⊢

private def rfDomHamPreCycle : PreCycle rfDomGraph where
  verts := [0, 1, 2, 3, 4, 5]
  verts_ne_nil := by simp
  nodup := by decide
  adj_cyclic _ := fun ⟨k, hk⟩ ↦ by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [rfDomGraph]
    | k + 6 => simp at hk

private lemma preCycle_step_adj {V : Type*} {G : SimpleGraph V} (c : PreCycle G)
    (h2 : 2 ≤ c.verts.length) (k : ℕ) (hk : k < c.verts.length) :
    G.Adj c.verts[k] (c.verts[(k + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) :=
  c.adj_cyclic h2 ⟨k, hk⟩

private lemma preCycle_prev_adj {V : Type*} {G : SimpleGraph V} (c : PreCycle G)
    (h2 : 2 ≤ c.verts.length) (k : ℕ) (hk : k < c.verts.length) :
    G.Adj c.verts[k]
      (c.verts[(k + c.verts.length - 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)) := by
  let p := (k + c.verts.length - 1) % c.verts.length
  have hp : p < c.verts.length := Nat.mod_lt _ c.length_pos
  have hadj := (c.adj_cyclic h2 ⟨p, hp⟩).symm
  have hsucc : (p + 1) % c.verts.length = k := by
    by_cases hk0 : k = 0
    · have hp_eq : p = c.verts.length - 1 := by
        simp [p, hk0, Nat.mod_eq_of_lt (by omega : c.verts.length - 1 < c.verts.length)]
      rw [hp_eq, show c.verts.length - 1 + 1 = c.verts.length by omega, Nat.mod_self, hk0]
    · have hp_eq : p = k - 1 := by
        dsimp only [p]
        rw [show k + c.verts.length - 1 = (k - 1) + c.verts.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp_eq, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
  simpa [p, hsucc] using hadj

private lemma rfDomGraph_unique_cycle_of_135 (C : ElementaryCycle rfDomGraph)
    (h1 : (1 : Fin 6) ∈ C.nodes) (h3 : (3 : Fin 6) ∈ C.nodes) (h5 : (5 : Fin 6) ∈ C.nodes) :
    C = ElementaryCycle.mk rfDomHamPreCycle := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  have hlen3 : 3 ≤ c.verts.length := by
    have hsub : ({1, 3, 5} : Finset (Fin 6)) ⊆ (ElementaryCycle.mk c).nodes := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [ElementaryCycle.card_nodes_mk] at hc
    exact le_trans (by decide : 3 ≤ ({1, 3, 5} : Finset (Fin 6)).card) hc
  have hlen6 : c.verts.length ≤ 6 := by
    simpa [Fintype.card_fin] using c.nodup.length_le_card
  obtain ⟨i1, hi1, hv1⟩ := List.mem_iff_getElem.mp (ElementaryCycle.mem_nodes_mk.mp h1)
  let r1 : List (Fin 6) := c.verts.rotate i1
  have hr1_rot : c.verts ~r r1 := ⟨i1, rfl⟩
  have hr1_len : r1.length = c.verts.length := List.length_rotate c.verts i1
  have hr1_nd : r1.Nodup := hr1_rot.nodup_iff.mp c.nodup
  have hr1_adj : ∀ k (hk : k < r1.length),
      rfDomGraph.Adj r1[k] (r1[(k + 1) % r1.length]'(Nat.mod_lt _ (by omega))) := fun k hk ↦ by
    have hpos : 0 < c.verts.length := by omega
    simp only [r1, List.getElem_rotate, hr1_len]
    have hm : ((k + 1) % c.verts.length + i1) % c.verts.length =
        ((k + i1) % c.verts.length + 1) % c.verts.length := by
      rw [Nat.mod_add_mod, show k + 1 + i1 = (k + i1) + 1 by omega, ← Nat.mod_add_mod]
    simpa [hm] using c.adj_cyclic (by omega) ⟨(k + i1) % c.verts.length, Nat.mod_lt _ hpos⟩
  let c1 : PreCycle rfDomGraph :=
    ⟨r1, List.ne_nil_of_length_pos (by omega), hr1_nd, fun _ ⟨k, hk⟩ ↦ hr1_adj k hk⟩
  have hc1_eq : ElementaryCycle.mk c = ElementaryCycle.mk c1 := by
    rw [ElementaryCycle.mk_eq_mk_iff, PreCycle.dihedralEquiv_def]
    exact Or.inl hr1_rot
  have hc1_0 : c1.verts[0]'(by change 0 < r1.length; omega) = 1 := by
    simp [c1, r1, List.getElem_rotate, Nat.mod_eq_of_lt hi1, hv1]
  have h1_succ : c1.verts[1]'(by change 1 < r1.length; omega) = 0 ∨
      c1.verts[1]'(by change 1 < r1.length; omega) = 2 := by
    have ha := preCycle_step_adj c1 (by change 2 ≤ r1.length; omega) 0
      (by change 0 < r1.length; omega)
    rw [hc1_0] at ha
    have hmod : (0 + 1) % c1.verts.length = 1 :=
      Nat.mod_eq_of_lt (by change 1 < r1.length; omega)
    exact rfDomGraph_adj_1 (by simpa [hmod] using ha)
  have hc1_len : c1.verts.length = r1.length := rfl
  have h1_prev : c1.verts[c1.verts.length - 1]'(by omega) = 0 ∨
      c1.verts[c1.verts.length - 1]'(by omega) = 2 := by
    have ha := preCycle_prev_adj c1 (by omega) 0 (by omega)
    rw [hc1_0] at ha
    have hmod : (0 + c1.verts.length - 1) % c1.verts.length = c1.verts.length - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    exact rfDomGraph_adj_1 (by simpa [hmod] using ha)
  have h1_ne : c1.verts[1]'(by change _ < r1.length; omega) ≠
      c1.verts[c1.verts.length - 1]'(by change _ < r1.length; omega) := by
    intro heq
    have hinj := (List.nodup_iff_injective_getElem.mp c1.nodup) (by
      simpa using heq :
        c1.verts[(⟨1, by change _ < r1.length; omega⟩ : Fin c1.verts.length).1] =
        c1.verts[(⟨c1.verts.length - 1, by change _ < r1.length; omega⟩ : Fin c1.verts.length).1])
    have := Fin.mk.inj hinj; change 1 = r1.length - 1 at this; omega
  let r2 : List (Fin 6) :=
    if c1.verts[1]'(by change _ < r1.length; omega) = 2 then c1.verts
    else c1.verts.reverse.rotate (c1.verts.length - 1)
  have hr2_dih : c1.verts ~r r2 ∨ c1.verts.reverse ~r r2 := by
    dsimp [r2]; split_ifs
    · exact Or.inl (List.IsRotated.refl _)
    · exact Or.inr ⟨c1.verts.length - 1, rfl⟩
  have hr2_len : r2.length = c1.verts.length := by dsimp [r2]; split_ifs <;> simp
  have hr2_nd : r2.Nodup := hr2_dih.elim (fun h ↦ h.nodup_iff.mp c1.nodup)
    (fun h ↦ h.nodup_iff.mp (List.nodup_reverse.mpr c1.nodup))
  have hr2_adj : ∀ k (hk : k < r2.length),
      rfDomGraph.Adj r2[k] (r2[(k + 1) % r2.length]'(Nat.mod_lt _ (by omega))) := fun k hk ↦ by
    dsimp [r2] at hk ⊢; split_ifs at hk ⊢ with h12
    · exact c1.adj_cyclic (by change 2 ≤ r1.length; omega) ⟨k, hk⟩
    · have hL : c1.verts.length = r1.length := rfl
      have hpos : 0 < c1.verts.length := by omega
      have hlen_rev : c1.verts.reverse.length = c1.verts.length := List.length_reverse
      simp only [List.getElem_rotate, List.getElem_reverse, hlen_rev, List.length_rotate,
        Nat.mod_add_mod]
      set a := (k + (c1.verts.length - 1)) % c1.verts.length
      set b := (k + 1 + (c1.verts.length - 1)) % c1.verts.length
      have ha : a < c1.verts.length := Nat.mod_lt _ hpos
      have hb : b < c1.verts.length := Nat.mod_lt _ hpos
      have hstep : ((c1.verts.length - 1 - b) + 1) % c1.verts.length =
          c1.verts.length - 1 - a := by
        have hba : (a + 1) % c1.verts.length = b := by
          dsimp [a, b]
          rw [Nat.mod_add_mod]
          congr 1; omega
        by_cases ha_last : a + 1 = c1.verts.length
        · have hb0 : b = 0 := by rw [← hba, ha_last, Nat.mod_self]
          rw [hb0, Nat.sub_zero, show c1.verts.length - 1 + 1 = c1.verts.length by omega,
            Nat.mod_self]; omega
        · have hbe : b = a + 1 := by rw [← hba, Nat.mod_eq_of_lt (by omega)]
          rw [hbe, show c1.verts.length - 1 - (a + 1) + 1 = c1.verts.length - 1 - a by omega,
            Nat.mod_eq_of_lt (by omega)]
      have hadj := (c1.adj_cyclic (by omega) ⟨c1.verts.length - 1 - b, by omega⟩).symm
      simpa [hstep] using hadj
  let c2 : PreCycle rfDomGraph :=
    ⟨r2, List.ne_nil_of_length_pos (by omega), hr2_nd,
      fun _ ⟨k, hk⟩ ↦ hr2_adj k hk⟩
  have hc2_eq : ElementaryCycle.mk c1 = ElementaryCycle.mk c2 := by
    rw [ElementaryCycle.mk_eq_mk_iff, PreCycle.dihedralEquiv_def]
    exact hr2_dih
  have hc2_len : c2.verts.length = r2.length := rfl
  have h2_0 : c2.verts[0]'(by omega) = 1 := by
    change r2[0]'(by omega) = 1; dsimp [r2]; split_ifs with h12
    · exact hc1_0
    · simp [List.getElem_rotate, List.getElem_reverse,
        Nat.mod_eq_of_lt (by omega : c1.verts.length - 1 < c1.verts.length), hc1_0]
  have h2_1 : c2.verts[1]'(by omega) = 2 := by
    change r2[1]'(by omega) = 2; dsimp [r2]; split_ifs with h12
    · exact h12
    · have hlast2 : c1.verts[c1.verts.length - 1]'(by omega) = 2 := by
        rcases h1_succ with h0 | h2 <;> rcases h1_prev with hp0 | hp2 <;>
          first | exact hp2 | exact absurd (h0.trans hp0.symm) h1_ne | exact absurd h2 h12
      simp only [List.getElem_rotate, List.getElem_reverse, List.length_reverse]
      have hm : (1 + (c1.verts.length - 1)) % c1.verts.length = 0 := by
        rw [show 1 + (c1.verts.length - 1) = c1.verts.length by omega, Nat.mod_self]
      simpa [hm] using hlast2
  have h2_last : c2.verts[c2.verts.length - 1]'(by omega) = 0 := by
    have ha := preCycle_prev_adj c2 (by omega) 0 (by omega)
    rw [h2_0] at ha
    have hmod : (0 + c2.verts.length - 1) % c2.verts.length = c2.verts.length - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rcases rfDomGraph_adj_1 (by simpa [hmod] using ha) with h0 | h2
    · exact h0
    · exfalso
      have hinj := (List.nodup_iff_injective_getElem.mp c2.nodup) (by
        simp [h2_1, h2] :
          c2.verts[(⟨1, by omega⟩ : Fin c2.verts.length).1] =
          c2.verts[(⟨c2.verts.length - 1, by omega⟩ : Fin c2.verts.length).1])
      have := Fin.mk.inj hinj; omega
  have h3_mem : (3 : Fin 6) ∈ c2.verts :=
    ElementaryCycle.mem_nodes_mk.mp (hc2_eq ▸ hc1_eq ▸ h3)
  obtain ⟨i3, hi3, hv3⟩ := List.mem_iff_getElem.mp h3_mem
  have hi3_bounds : 2 ≤ i3 ∧ i3 ≤ c2.verts.length - 2 := by
    have hne0 : i3 ≠ 0 := fun h ↦ by
      have hv0 : c2.verts[0]'(by change _ < r2.length; omega) = 3 := by
        rw [← hv3]; exact getElem_congr_idx h.symm
      rw [h2_0] at hv0; exact absurd hv0 (by decide)
    have hne1 : i3 ≠ 1 := fun h ↦ by
      have hv1' : c2.verts[1]'(by change _ < r2.length; omega) = 3 := by
        rw [← hv3]; exact getElem_congr_idx h.symm
      rw [h2_1] at hv1'; exact absurd hv1' (by decide)
    have hnel : i3 ≠ c2.verts.length - 1 := fun h ↦ by
      have hvl : c2.verts[c2.verts.length - 1]'(by change _ < r2.length; omega) = 3 := by
        rw [← hv3]; exact getElem_congr_idx h.symm
      rw [h2_last] at hvl; exact absurd hvl (by decide)
    change i3 < r2.length at hi3; omega
  have h3_prev_adj := preCycle_prev_adj c2 (by change 2 ≤ r2.length; omega) i3 hi3
  have h3_succ_adj := preCycle_step_adj c2 (by change 2 ≤ r2.length; omega) i3 hi3
  rw [hv3] at h3_prev_adj h3_succ_adj
  have h3_prev_idx : (i3 + c2.verts.length - 1) % c2.verts.length = i3 - 1 := by
    rw [show i3 + c2.verts.length - 1 = (i3 - 1) + c2.verts.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have h3_succ_idx : (i3 + 1) % c2.verts.length = i3 + 1 := Nat.mod_eq_of_lt (by omega)
  have h3_prev := rfDomGraph_adj_3 (by simpa [h3_prev_idx] using h3_prev_adj)
  have h3_succ := rfDomGraph_adj_3 (by simpa [h3_succ_idx] using h3_succ_adj)
  have h3_ne : c2.verts[i3 - 1]'(by omega) ≠ c2.verts[i3 + 1]'(by omega) := by
    intro heq
    have hinj := (List.nodup_iff_injective_getElem.mp c2.nodup) (by
      simpa using heq :
        c2.verts[(⟨i3 - 1, by omega⟩ : Fin c2.verts.length).1] =
        c2.verts[(⟨i3 + 1, by omega⟩ : Fin c2.verts.length).1])
    have := Fin.mk.inj hinj; omega
  have hi3_eq : i3 = 2 := by
    rcases h3_prev with hp2 | hp4
    · have hinj := (List.nodup_iff_injective_getElem.mp c2.nodup) (by
        simp [h2_1, hp2] :
          c2.verts[(⟨i3 - 1, by omega⟩ : Fin c2.verts.length).1] =
          c2.verts[(⟨1, by change _ < r2.length; omega⟩ : Fin c2.verts.length).1])
      have := Fin.mk.inj hinj; omega
    · rcases h3_succ with hs2 | hs4
      · have hinj := (List.nodup_iff_injective_getElem.mp c2.nodup) (by
          simp [h2_1, hs2] :
            c2.verts[(⟨i3 + 1, by omega⟩ : Fin c2.verts.length).1] =
            c2.verts[(⟨1, by change _ < r2.length; omega⟩ : Fin c2.verts.length).1])
        have := Fin.mk.inj hinj; omega
      · exact absurd (hp4.trans hs4.symm) h3_ne
  have h2_2 : c2.verts[2]'(by omega) = 3 := by simpa [hi3_eq] using hv3
  have h2_3 : c2.verts[3]'(by omega) = 4 := by
    rcases h3_succ with hs2 | hs4
    · exfalso
      have hinj := (List.nodup_iff_injective_getElem.mp c2.nodup) (by
        simp [h2_1, hs2] :
          c2.verts[(⟨i3 + 1, by omega⟩ : Fin c2.verts.length).1] =
          c2.verts[(⟨1, by change _ < r2.length; omega⟩ : Fin c2.verts.length).1])
      have := Fin.mk.inj hinj; omega
    · simpa [hi3_eq] using hs4
  have h5_mem : (5 : Fin 6) ∈ c2.verts :=
    ElementaryCycle.mem_nodes_mk.mp (hc2_eq ▸ hc1_eq ▸ h5)
  obtain ⟨i5, hi5, hv5⟩ := List.mem_iff_getElem.mp h5_mem
  have hi5_eq4 : i5 = 4 ∧ c2.verts.length = 6 := by
    have hne0 : i5 ≠ 0 := fun h ↦ by
      have hv' : c2.verts[0]'(by change _ < r2.length; omega) = 5 := by
        rw [← hv5]; exact getElem_congr_idx h.symm
      rw [h2_0] at hv'; exact absurd hv' (by decide)
    have hne1 : i5 ≠ 1 := fun h ↦ by
      have hv' : c2.verts[1]'(by change _ < r2.length; omega) = 5 := by
        rw [← hv5]; exact getElem_congr_idx h.symm
      rw [h2_1] at hv'; exact absurd hv' (by decide)
    have hne2 : i5 ≠ 2 := fun h ↦ by
      have hv' : c2.verts[2]'(by omega) = 5 := by
        rw [← hv5]; exact getElem_congr_idx h.symm
      rw [h2_2] at hv'; exact absurd hv' (by decide)
    have hne3 : i5 ≠ 3 := fun h ↦ by
      have hv' : c2.verts[3]'(by omega) = 5 := by
        rw [← hv5]; exact getElem_congr_idx h.symm
      rw [h2_3] at hv'; exact absurd hv' (by decide)
    have hnel : i5 ≠ c2.verts.length - 1 := fun h ↦ by
      have hv' : c2.verts[c2.verts.length - 1]'(by change _ < r2.length; omega) = 5 := by
        rw [← hv5]; exact getElem_congr_idx h.symm
      rw [h2_last] at hv'; exact absurd hv' (by decide)
    have hL6 : c2.verts.length ≤ 6 := by change r2.length ≤ 6; omega
    omega
  have hL_eq : c2.verts.length = 6 := hi5_eq4.2
  have h2_4 : c2.verts[4]'(by omega) = 5 := by simpa [hi5_eq4.1] using hv5
  have h2_5 : c2.verts[5]'(by omega) = 0 := by simpa [hL_eq] using h2_last
  have hc2_list : c2.verts = [1, 2, 3, 4, 5, 0] := by
    refine List.ext_getElem (by simp [hL_eq]) fun k hk _ ↦ ?_
    match k with
    | 0 => exact h2_0 | 1 => exact h2_1 | 2 => exact h2_2
    | 3 => exact h2_3 | 4 => exact h2_4 | 5 => exact h2_5
    | k + 6 => omega
  rw [hc1_eq, hc2_eq, ElementaryCycle.mk_eq_mk_iff, PreCycle.dihedralEquiv_def]
  left; rw [hc2_list]; exact ⟨5, by decide⟩

/-- **Discrepancy B (`main.tex:789`, Ryan–Foster dominance rule unsound)**: on the 6-vertex graph
`0-1-2-3-4-5-0` with shortcuts `{0, 2}` and `{0, 4}`, `t = 1`, `q = 10`, `π(3) = 10` (`0`
elsewhere), and must-pairs `(1, 3)` and `(5, 3)`:
(i) `(0, 1, 2, 3, 4, 5, 0)` is the unique negative-reduced-cost RF-feasible cycle (reduced cost
`-9`; every other RF-feasible cycle has reduced cost `≥ 1`),
(ii) both `0 → 1 → 2` (at `2`) and `0 → 5 → 4` (at `4`) are dominated under `LiteralRFDominates`
by the 1-step labels `0 → 2` and `0 → 4`,
(iii) yet extending `0 → 2` by `[3, 4, 5, 0]` (or `0 → 4` by `[3, 2, 1, 0]`) yields a cycle
violating `RespectsRFBranch`. -/
theorem exists_counterexample_rf_dominance_unsound :
    ∃ (G : SimpleGraph (Fin 6)) (t : Fin 6 → Fin 6 → ℝ) (q π : Fin 6 → ℝ)
      (rf : RFBranchState (Fin 6)) (C_opt : FeasibleCycle G t q)
      (ℓ_s1 ℓ_l1 ℓ_s2 ℓ_l2 : PathLabel (Fin 6))
      (hvs1 : ValidLabel G t q π 0 (extendWalk t q π ℓ_s1 [3, 4, 5, 0]))
      (hvl1 : ValidLabel G t q π 0 (extendWalk t q π ℓ_l1 [3, 4, 5, 0]))
      (hvs2 : ValidLabel G t q π 0 (extendWalk t q π ℓ_s2 [3, 2, 1, 0]))
      (hvl2 : ValidLabel G t q π 0 (extendWalk t q π ℓ_l2 [3, 2, 1, 0])),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 < t u v) ∧ (∀ i, 0 < q i) ∧
      (∀ u, u ∉ rf.must u ∧ u ∉ rf.cannot u ∧ Disjoint (rf.must u) (rf.cannot u)) ∧
      RespectsRFBranch rf C_opt.1 ∧ reducedCost π C_opt.1 = -9 ∧
      (∀ C : FeasibleCycle G t q, RespectsRFBranch rf C.1 → C ≠ C_opt →
        1 ≤ reducedCost π C.1) ∧
      ValidLabel G t q π 0 ℓ_s1 ∧ ValidLabel G t q π 0 ℓ_l1 ∧
      ValidLabel G t q π 0 ℓ_s2 ∧ ValidLabel G t q π 0 ℓ_l2 ∧
      Disjoint (rfLabelCannot rf 0 ℓ_s1) (insert 0 ℓ_s1.nodes) ∧
      Disjoint (rfLabelCannot rf 0 ℓ_l1) (insert 0 ℓ_l1.nodes) ∧
      Disjoint (rfLabelCannot rf 0 ℓ_s2) (insert 0 ℓ_s2.nodes) ∧
      Disjoint (rfLabelCannot rf 0 ℓ_l2) (insert 0 ℓ_l2.nodes) ∧
      ℓ_s1.time ≤ ℓ_s1.minCrit ∧ ℓ_l1.time ≤ ℓ_l1.minCrit ∧
      ℓ_s2.time ≤ ℓ_s2.minCrit ∧ ℓ_l2.time ≤ ℓ_l2.minCrit ∧
      hvl1.toElementaryCycle (by simp) (by simp) = C_opt.1 ∧
      hvl2.toElementaryCycle (by simp) (by simp) = C_opt.1 ∧
      LiteralRFDominates rf 0 ℓ_s1 ℓ_l1 ∧ LiteralRFDominates rf 0 ℓ_s2 ℓ_l2 ∧
      ¬ RespectsRFBranch rf (hvs1.toElementaryCycle (by simp) (by simp)) ∧
      ¬ RespectsRFBranch rf (hvs2.toElementaryCycle (by simp) (by simp)) := by
  let G := rfDomGraph
  let t : Fin 6 → Fin 6 → ℝ := fun _ _ ↦ 1
  let q : Fin 6 → ℝ := fun _ ↦ 10
  let π : Fin 6 → ℝ := fun v ↦ if v = 3 then 10 else 0
  let rf : RFBranchState (Fin 6) := (RFBranchState.empty.addMust 1 3).addMust 5 3
  have hC_opt_nodes : (ElementaryCycle.mk rfDomHamPreCycle).nodes = Finset.univ := by
    ext x; fin_cases x <;> simp [rfDomHamPreCycle]
  have hC_opt_feas : (ElementaryCycle.mk rfDomHamPreCycle).IsLengthFeasible t q := by
    rw [ElementaryCycle.isLengthFeasible_iff_forall_mem]
    intro i _
    have hcard : 2 ≤ (ElementaryCycle.mk rfDomHamPreCycle).nodes.card := by
      rw [hC_opt_nodes]; decide
    rw [ElementaryCycle.travelTime_const_one_eq_card_of_two_le _ hcard, hC_opt_nodes]
    norm_num [q]
  let C_opt : FeasibleCycle G t q := ⟨ElementaryCycle.mk rfDomHamPreCycle, hC_opt_feas⟩
  let ℓ_s1 := extendLabel t q π (initialLabel q 0) 2
  let ℓ_l1 := extendLabel t q π (extendLabel t q π (initialLabel q 0) 1) 2
  let ℓ_s2 := extendLabel t q π (initialLabel q 0) 4
  let ℓ_l2 := extendLabel t q π (extendLabel t q π (initialLabel q 0) 5) 4
  have hvs1_0 : ValidLabel G t q π 0 ℓ_s1 :=
    validLabel_extendLabel (validLabel_initialLabel G) (by simp) (by simp [G, rfDomGraph]) (by simp)
  have hvl1_0 : ValidLabel G t q π 0 ℓ_l1 :=
    validLabel_extendLabel
      (validLabel_extendLabel (validLabel_initialLabel G) (by simp)
        (by simp [G, rfDomGraph]) (by simp))
      (by simp) (by simp [G, rfDomGraph]) (by simp)
  have hvs2_0 : ValidLabel G t q π 0 ℓ_s2 :=
    validLabel_extendLabel (validLabel_initialLabel G) (by simp) (by simp [G, rfDomGraph]) (by simp)
  have hvl2_0 : ValidLabel G t q π 0 ℓ_l2 :=
    validLabel_extendLabel
      (validLabel_extendLabel (validLabel_initialLabel G) (by simp)
        (by simp [G, rfDomGraph]) (by simp))
      (by simp) (by simp [G, rfDomGraph]) (by simp)
  have hvs1 : ValidLabel G t q π 0 (extendWalk t q π ℓ_s1 [3, 4, 5, 0]) :=
    validLabel_extendWalk hvs1_0 (by simp [ℓ_s1]) (by decide)
      (by simp [ℓ_s1, Finset.disjoint_left]) (by decide)
      (by simp [ℓ_s1, G, rfDomGraph])
  have hvl1 : ValidLabel G t q π 0 (extendWalk t q π ℓ_l1 [3, 4, 5, 0]) :=
    validLabel_extendWalk hvl1_0 (by simp [ℓ_l1]) (by decide)
      (by simp [ℓ_l1, Finset.disjoint_left]) (by decide)
      (by simp [ℓ_l1, G, rfDomGraph])
  have hvs2 : ValidLabel G t q π 0 (extendWalk t q π ℓ_s2 [3, 2, 1, 0]) :=
    validLabel_extendWalk hvs2_0 (by simp [ℓ_s2]) (by decide)
      (by simp [ℓ_s2, Finset.disjoint_left]) (by decide)
      (by simp [ℓ_s2, G, rfDomGraph])
  have hvl2 : ValidLabel G t q π 0 (extendWalk t q π ℓ_l2 [3, 2, 1, 0]) :=
    validLabel_extendWalk hvl2_0 (by simp [ℓ_l2]) (by decide)
      (by simp [ℓ_l2, Finset.disjoint_left]) (by decide)
      (by simp [ℓ_l2, G, rfDomGraph])
  have hrf_inv : ∀ u, u ∉ rf.must u ∧ u ∉ rf.cannot u ∧ Disjoint (rf.must u) (rf.cannot u) := by
    intro u; fin_cases u <;> simp [rf]
  have hcan_disj : ∀ ℓ : PathLabel (Fin 6),
      Disjoint (rfLabelCannot rf 0 ℓ) (insert 0 ℓ.nodes) := fun ℓ ↦ by
    rw [Finset.disjoint_left]; intro x hx; simp [rf, rfLabelCannot] at hx
  have ht_s1 : ℓ_s1.time ≤ ℓ_s1.minCrit := by
    simp only [ℓ_s1, extendLabel_time, extendLabel_minCrit, initialLabel_time,
      initialLabel_minCrit, t, q]; norm_num
  have ht_l1 : ℓ_l1.time ≤ ℓ_l1.minCrit := by
    simp only [ℓ_l1, extendLabel_time, extendLabel_minCrit, initialLabel_time,
      initialLabel_minCrit, t, q]; norm_num
  have ht_s2 : ℓ_s2.time ≤ ℓ_s2.minCrit := by
    simp only [ℓ_s2, extendLabel_time, extendLabel_minCrit, initialLabel_time,
      initialLabel_minCrit, t, q]; norm_num
  have ht_l2 : ℓ_l2.time ≤ ℓ_l2.minCrit := by
    simp only [ℓ_l2, extendLabel_time, extendLabel_minCrit, initialLabel_time,
      initialLabel_minCrit, t, q]; norm_num
  have hcyc_l1 : hvl1.toElementaryCycle (by simp) (by simp) = C_opt.1 := by
    refine rfDomGraph_unique_cycle_of_135 _ ?_ ?_ ?_ <;>
      · rw [hvl1.nodes_toElementaryCycle]; simp [ℓ_l1]
  have hcyc_l2 : hvl2.toElementaryCycle (by simp) (by simp) = C_opt.1 := by
    refine rfDomGraph_unique_cycle_of_135 _ ?_ ?_ ?_ <;>
      · rw [hvl2.nodes_toElementaryCycle]; simp [ℓ_l2]
  refine ⟨G, t, q, π, rf, C_opt, ℓ_s1, ℓ_l1, ℓ_s2, ℓ_l2, hvs1, hvl1, hvs2, hvl2,
    fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num [t], fun _ ↦ by norm_num [q], hrf_inv, ?_, ?_, ?_,
    hvs1_0, hvl1_0, hvs2_0, hvl2_0, hcan_disj ℓ_s1, hcan_disj ℓ_l1, hcan_disj ℓ_s2,
    hcan_disj ℓ_l2, ht_s1, ht_l1, ht_s2, ht_l2, hcyc_l1, hcyc_l2, ?_, ?_, ?_, ?_⟩
  · rw [respectsRFBranch_iff]; exact ⟨fun _ _ v _ ↦ hC_opt_nodes.symm ▸ Finset.mem_univ v,
      fun _ _ v hv ↦ by simp [rf] at hv⟩
  · rw [reducedCost_apply]; change 1 - ∑ i ∈ (ElementaryCycle.mk rfDomHamPreCycle).nodes, π i = -9
    rw [hC_opt_nodes, Fin.sum_univ_six]; norm_num [π]
  · intro C hrf hne
    have hrf' := respectsRFBranch_iff.mp hrf
    have h3 : (3 : Fin 6) ∉ C.1.nodes := fun h3 ↦ by
      have h1 : (1 : Fin 6) ∈ C.1.nodes := hrf'.1 3 h3 1 (by simp [rf])
      have h5 : (5 : Fin 6) ∈ C.1.nodes := hrf'.1 3 h3 5 (by simp [rf])
      exact hne (Subtype.ext (rfDomGraph_unique_cycle_of_135 C.1 h1 h3 h5))
    rw [reducedCost_apply]
    have hsum0 : ∑ i ∈ C.1.nodes, π i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [π, show i ≠ 3 from fun h ↦ h3 (h ▸ hi)]
    linarith
  · rw [literalRFDominates_iff, dominates_iff]
    refine ⟨⟨by simp [ℓ_s1, ℓ_l1], by simp [ℓ_s1, ℓ_l1, π], by simp [ℓ_s1, ℓ_l1, t],
        fun x hx ↦ by
          simp only [ℓ_s1, ℓ_l1, extendLabel_nodes, initialLabel_nodes, Finset.mem_insert,
            Finset.notMem_empty, or_false] at hx ⊢
          exact Or.inl hx⟩,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [mem_rfLabelMust, ℓ_s1, rf, extendLabel_nodes, initialLabel_nodes,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with ⟨u, rfl | rfl, hxu⟩ <;> simp at hxu
    · simp [rf] at hx
  · rw [literalRFDominates_iff, dominates_iff]
    refine ⟨⟨by simp [ℓ_s2, ℓ_l2], by simp [ℓ_s2, ℓ_l2, π], by simp [ℓ_s2, ℓ_l2, t],
        fun x hx ↦ by
          simp only [ℓ_s2, ℓ_l2, extendLabel_nodes, initialLabel_nodes, Finset.mem_insert,
            Finset.notMem_empty, or_false] at hx ⊢
          exact Or.inl hx⟩,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [mem_rfLabelMust, ℓ_s2, rf, extendLabel_nodes, initialLabel_nodes,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with ⟨u, rfl | rfl, hxu⟩ <;> simp at hxu
    · simp [rf] at hx
  · intro hrf1
    have h3 : (3 : Fin 6) ∈ (hvs1.toElementaryCycle (by simp) (by simp)).nodes := by
      rw [hvs1.nodes_toElementaryCycle]; simp [ℓ_s1]
    have h1 := (respectsRFBranch_iff.mp hrf1).1 3 h3 1 (by simp [rf])
    rw [hvs1.nodes_toElementaryCycle] at h1; simp [ℓ_s1] at h1
  · intro hrf2
    have h3 : (3 : Fin 6) ∈ (hvs2.toElementaryCycle (by simp) (by simp)).nodes := by
      rw [hvs2.nodes_toElementaryCycle]; simp [ℓ_s2]
    have h5 := (respectsRFBranch_iff.mp hrf2).1 3 h3 5 (by simp [rf])
    rw [hvs2.nodes_toElementaryCycle] at h5; simp [ℓ_s2] at h5

/-- Sharp repaired Ryan–Foster dominance rule (`main.tex:789`): besides standard dominance and
cannot-set monotonicity, every unsatisfied must-requirement of `ℓ_a` is unsatisfied in `ℓ_b`, and
every node `x ∈ ℓ_b.nodes \ ℓ_a.nodes` visited only by `ℓ_b` has all its must-partners already
inside `insert s ℓ_b.nodes` (so no suffix vertex can require `x`). -/
def SoundRFDominates [DecidableEq V] (rf : RFBranchState V) (s : V)
    (ℓ_a ℓ_b : PathLabel V) : Prop :=
  Dominates ℓ_a ℓ_b ∧
    rfLabelCannot rf s ℓ_a ⊆ rfLabelCannot rf s ℓ_b ∧
    (rfLabelMust rf s ℓ_a \ insert s ℓ_a.nodes) ⊆
      (rfLabelMust rf s ℓ_b \ insert s ℓ_b.nodes) ∧
    ∀ x ∈ ℓ_b.nodes \ ℓ_a.nodes, rf.must x ⊆ insert s ℓ_b.nodes

lemma soundRFDominates_def [DecidableEq V] (rf : RFBranchState V) (s : V)
    (ℓ_a ℓ_b : PathLabel V) :
    SoundRFDominates rf s ℓ_a ℓ_b =
      (Dominates ℓ_a ℓ_b ∧
        rfLabelCannot rf s ℓ_a ⊆ rfLabelCannot rf s ℓ_b ∧
        (rfLabelMust rf s ℓ_a \ insert s ℓ_a.nodes) ⊆
          (rfLabelMust rf s ℓ_b \ insert s ℓ_b.nodes) ∧
        ∀ x ∈ ℓ_b.nodes \ ℓ_a.nodes, rf.must x ⊆ insert s ℓ_b.nodes) := by rfl

@[simp, grind =] lemma soundRFDominates_iff [DecidableEq V] {rf : RFBranchState V} {s : V}
    {ℓ_a ℓ_b : PathLabel V} :
    SoundRFDominates rf s ℓ_a ℓ_b ↔
      Dominates ℓ_a ℓ_b ∧
        rfLabelCannot rf s ℓ_a ⊆ rfLabelCannot rf s ℓ_b ∧
        (rfLabelMust rf s ℓ_a \ insert s ℓ_a.nodes) ⊆
          (rfLabelMust rf s ℓ_b \ insert s ℓ_b.nodes) ∧
        ∀ x ∈ ℓ_b.nodes \ ℓ_a.nodes, rf.must x ⊆ insert s ℓ_b.nodes := by rfl

private lemma getLastD_eq_getLast_aux {α : Type*} :
    ∀ (l : List α) (d : α) (hne : l ≠ []), l.getLastD d = l.getLast hne
  | [], _, hne => absurd rfl hne
  | [_], _, _ => rfl
  | _ :: b :: r, _, _ => by simp [List.getLastD, List.getLast_cons (List.cons_ne_nil b r)]

/-- **Soundness of Repaired Ryan–Foster Dominance**: if `SoundRFDominates rf s ℓ_a ℓ_b` and a
closing suffix `w` completes `ℓ_b` into a length-feasible, RF-respecting cycle, then `w` also
completes `ℓ_a` into a length-feasible, RF-respecting cycle with reduced cost at most that of
`ℓ_b` extended by `w`. -/
theorem soundRFDominates_sound [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    (ht : ∀ u v, t u v = t v u) {q π : V → ℝ} {rf : RFBranchState V} {s : V}
    {ℓ_a ℓ_b : PathLabel V} (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hdom : SoundRFDominates rf s ℓ_a ℓ_b) {w : List V} (hw_ne : w ≠ []) (hw_nd : w.Nodup)
    (hw_disj : Disjoint w.toFinset ℓ_b.nodes) (hw_last : w.getLastD ℓ_b.last = s)
    (hw_drop : s ∉ w.dropLast) (hw_chain : (ℓ_b.last :: w).IsChain G.Adj)
    (hfeas_b : (extendWalk t q π ℓ_b w).time ≤ (extendWalk t q π ℓ_b w).minCrit)
    (hrf_b : ∀ hvb' : ValidLabel G t q π s (extendWalk t q π ℓ_b w),
      RespectsRFBranch rf (hvb'.toElementaryCycle (by simp [hw_ne]) (by simpa using hw_last))) :
    ∃ C_a : FeasibleCycle G t q,
      RespectsRFBranch rf C_a.1 ∧
      reducedCost π C_a.1 ≤ (extendWalk t q π ℓ_b w).redCost := by
  rcases soundRFDominates_iff.mp hdom with ⟨hdom0, hc_sub, hm_sub, hdiff_sub⟩
  rcases dominates_iff.mp hdom0 with ⟨hlast_eq, _, _, hnodes_sub⟩
  have hs_w : s ∈ w := by
    have hl : w.getLast hw_ne = s := by rwa [← getLastD_eq_getLast_aux w ℓ_b.last hw_ne]
    exact hl ▸ List.getLast_mem hw_ne
  have hs_b : s ∉ ℓ_b.nodes := fun hs ↦
    Finset.disjoint_left.mp hw_disj (List.mem_toFinset.mpr hs_w) hs
  have hs_a : s ∉ ℓ_a.nodes := fun hs ↦ hs_b (hnodes_sub hs)
  have hvb' := validLabel_extendWalk hvb hs_b hw_nd hw_disj hw_drop hw_chain
  have hva' := validLabel_extendWalk hva hs_a hw_nd
    (Finset.disjoint_of_subset_right hnodes_sub hw_disj) hw_drop (hlast_eq ▸ hw_chain)
  have hne_a : (extendWalk t q π ℓ_a w).tail ≠ [] := by simp [hw_ne]
  have hlast_a : (extendWalk t q π ℓ_a w).last = s := by simpa [hlast_eq] using hw_last
  have hne_b : (extendWalk t q π ℓ_b w).tail ≠ [] := by simp [hw_ne]
  have hlast_b : (extendWalk t q π ℓ_b w).last = s := by simpa using hw_last
  have hdom' := dominates_iff.mp (dominates_extendWalk t q π w hdom0)
  have hcrit : (extendWalk t q π ℓ_b w).minCrit ≤ (extendWalk t q π ℓ_a w).minCrit := by
    rw [extendWalk_minCrit hw_ne, extendWalk_minCrit hw_ne]
    exact min_le_min (minCrit_ge_of_subset hva hvb hnodes_sub) le_rfl
  let C_a : FeasibleCycle G t q :=
    ⟨hva'.toElementaryCycle hne_a hlast_a,
      (hva'.isLengthFeasible_toElementaryCycle ht hne_a hlast_a).mpr
        (hdom'.2.2.1.trans (hfeas_b.trans hcrit))⟩
  have hnodes_a : C_a.1.nodes = ℓ_a.nodes ∪ w.toFinset := by
    simpa [C_a, extendWalk_nodes] using hva'.nodes_toElementaryCycle hne_a hlast_a
  have hnodes_b : (hvb'.toElementaryCycle hne_b hlast_b).nodes = ℓ_b.nodes ∪ w.toFinset := by
    simpa [extendWalk_nodes] using hvb'.nodes_toElementaryCycle hne_b hlast_b
  have hsub_ab : C_a.1.nodes ⊆ (hvb'.toElementaryCycle hne_b hlast_b).nodes := by
    rw [hnodes_a, hnodes_b]; exact Finset.union_subset_union_left hnodes_sub
  have hrf_b' := respectsRFBranch_iff.mp (hrf_b hvb')
  have hs_wfin : s ∈ w.toFinset := List.mem_toFinset.mpr hs_w
  have hrf_a : RespectsRFBranch rf C_a.1 := by
    rw [respectsRFBranch_iff]
    refine ⟨fun u hu v hvu ↦ ?_, fun u hu v hvu hvC ↦ ?_⟩
    · have hv_b : v ∈ ℓ_b.nodes ∪ w.toFinset :=
        hnodes_b ▸ hrf_b'.1 u (hsub_ab hu) v hvu
      by_cases hva_mem : v ∈ insert s ℓ_a.nodes
      · rw [hnodes_a]
        rcases Finset.mem_insert.mp hva_mem with rfl | hv_la
        · exact Finset.mem_union_right _ hs_wfin
        · exact Finset.mem_union_left _ hv_la
      · by_cases hvw : v ∈ w.toFinset
        · exact hnodes_a ▸ Finset.mem_union_right _ hvw
        · exfalso
          have hv_lb : v ∈ ℓ_b.nodes := (Finset.mem_union.mp hv_b).resolve_right hvw
          have hv_diff : v ∈ ℓ_b.nodes \ ℓ_a.nodes :=
            Finset.mem_sdiff.mpr ⟨hv_lb, fun h ↦ hva_mem (Finset.mem_insert_of_mem h)⟩
          have hu_in_a : u ∈ insert s ℓ_a.nodes := by
            rw [hnodes_a, Finset.mem_union] at hu
            rcases hu with hu_la | hu_w
            · exact Finset.mem_insert_of_mem hu_la
            · have hu_insb : u ∈ insert s ℓ_b.nodes := hdiff_sub v hv_diff (rf.must_symm u v hvu)
              rcases Finset.mem_insert.mp hu_insb with rfl | hu_lb
              · exact Finset.mem_insert_self _ _
              · exact absurd hu_lb (Finset.disjoint_left.mp hw_disj hu_w)
          have hv_unsat : v ∈ rfLabelMust rf s ℓ_a \ insert s ℓ_a.nodes :=
            Finset.mem_sdiff.mpr ⟨mem_rfLabelMust.mpr ⟨u, hu_in_a, hvu⟩, hva_mem⟩
          exact (Finset.mem_sdiff.mp (hm_sub hv_unsat)).2 (Finset.mem_insert_of_mem hv_lb)
    · rw [hnodes_a, Finset.mem_union] at hu
      rcases hu with hu_la | hu_w
      · have hv_cb : v ∈ rfLabelCannot rf s ℓ_b :=
          hc_sub (mem_rfLabelCannot.mpr ⟨u, Finset.mem_insert_of_mem hu_la, hvu⟩)
        obtain ⟨u', hu', hvu'⟩ := mem_rfLabelCannot.mp hv_cb
        have hu'_b : u' ∈ (hvb'.toElementaryCycle hne_b hlast_b).nodes := by
          rw [hnodes_b]
          rcases Finset.mem_insert.mp hu' with rfl | hu'_lb
          · exact Finset.mem_union_right _ hs_wfin
          · exact Finset.mem_union_left _ hu'_lb
        exact hrf_b'.2 u' hu'_b v hvu' (hsub_ab hvC)
      · exact hrf_b'.2 u (hnodes_b ▸ Finset.mem_union_right _ hu_w) v hvu (hsub_ab hvC)
  refine ⟨C_a, hrf_a, ?_⟩
  rw [show C_a.1 = hva'.toElementaryCycle hne_a hlast_a from rfl,
    hva'.reducedCost_toElementaryCycle hne_a hlast_a]
  exact hdom'.2.1

end RyanFosterPricing

end Papers.arxiv_2607_15837
