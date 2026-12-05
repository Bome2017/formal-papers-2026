module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Logic.Relation
public import Papers.arxiv_2606_04416.SampleSplittingFWER

/-!
# Hierarchical Tree Inheritance FWER Control and Rosenbaum $m$-Statistic Weights

Formalization of Goeman–Solari hierarchical tree inheritance testing with sample splitting, general
leaf-weight alpha redistribution, the 35-node NHANES outcome and subgroup hierarchy over 28
stratum-by-outcome hypotheses, and Rosenbaum Huber / InnerTrim $m$-statistic weights from Sections
5, 6.2, Tables 1–2, and Appendices A.3 and D.5 of Bekerman, Mehta, Hasson, Robinson, Small, and
Fogarty (`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations & source correspondence

- **Tree inheritance FWER** (Sec. 6.2, App. A.3): `IsTreeAncestor`, `IsUnrejectedSubtree`,
  `HypothesisTree`, `treeRejectionStep`, `rejectedTreeNodes`, `goemanSolari_sampleSplitting_fwer`.
- **Leaf inheritance & NHANES hierarchy** (Sec. 6.2, Tables 1–2): `isTreeLeaf`, `treeSubLeaves`,
  `treeAllLeaves`, `leafInheritanceBudget`, `leafInheritanceBudget_mono`,
  `leafInheritanceBudget_antichain_sum_le`, `nhanesSubgroupTree`, `nhanesSubgroupTree_hyp_cards`,
  `nhanesSubgroupTree_leaf_inheritance_strict`.
- **Rosenbaum $m$-statistic weights** (Sec. 5, App. D.5): `mStatWeight`, `mStatWeight_neg`,
  `mStatWeight_abs_le_one`, `mStatWeight_monotone`, `huberWeight`, `innerTrimWeight`. Errata: None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

private lemma measurable_decide_of_measurableSet_tree {α : Type*} [MeasurableSpace α]
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    Measurable (fun a ↦ decide (p a)) :=
  (show (fun a ↦ decide (p a)) = fun a ↦ if p a then true else false by
    ext a; by_cases h : p a <;> simp [h]) ▸ Measurable.ite hp measurable_const measurable_const

/-! ### 1. Strong FWER Control via Goeman–Solari Hierarchical Tree Inheritance Testing -/

section TreeInheritanceFWER

/-- Proper ancestor relation induced by `parent : V → Option V`. -/
def IsTreeAncestor {V : Type*} (parent : V → Option V) (u v : V) : Prop :=
  Relation.TransGen (fun a b ↦ parent b = some a) u v
/-- Definitional equality for `IsTreeAncestor`. -/
theorem isTreeAncestor_def {V : Type*} (parent : V → Option V) (u v : V) :
    IsTreeAncestor parent u v ↔ Relation.TransGen (fun a b ↦ parent b = some a) u v := Iff.rfl
/-- Immediate parent implies `IsTreeAncestor`. -/
theorem isTreeAncestor_of_parent_eq_some {V : Type*} {parent : V → Option V} {u v : V}
    (h : parent v = some u) : IsTreeAncestor parent u v := Relation.TransGen.single h
/-- Transitivity of `IsTreeAncestor`. -/
theorem isTreeAncestor_trans {V : Type*} {parent : V → Option V} {u v w : V}
    (huv : IsTreeAncestor parent u v) (hvw : IsTreeAncestor parent v w) :
    IsTreeAncestor parent u w := Relation.TransGen.trans huv hvw

/-- Unrejected-subtree guard: neither `v` nor any proper descendant of `v` belongs to `R`. -/
def IsUnrejectedSubtree {V : Type*} (parent : V → Option V) (R : Finset V) (v : V) : Prop :=
  v ∉ R ∧ ∀ w : V, IsTreeAncestor parent v w → w ∉ R
/-- Definitional equality for `IsUnrejectedSubtree`. -/
theorem isUnrejectedSubtree_def {V : Type*} (parent : V → Option V) (R : Finset V) (v : V) :
    IsUnrejectedSubtree parent R v = (v ∉ R ∧ ∀ w : V, IsTreeAncestor parent v w → w ∉ R) := rfl
/-- Characterization of `IsUnrejectedSubtree`. -/
@[simp, grind =] theorem isUnrejectedSubtree_iff {V : Type*} (parent : V → Option V)
    (R : Finset V) (v : V) :
    IsUnrejectedSubtree parent R v ↔ v ∉ R ∧ ∀ w : V, IsTreeAncestor parent v w → w ∉ R := Iff.rfl

/-- Finite hierarchical hypothesis tree on `V` over `K` elementary nulls with unrejected-subtree
monotone, antichain-subprobability Goeman–Solari alpha-budgets. -/
structure HypothesisTree (V : Type*) [Fintype V] [DecidableEq V] (K : ℕ) where
  /-- Distinguished root node representing the global intersection hypothesis. -/
  root : V
  /-- Parent pointer (`none` at the root, `some p` for every non-root node). -/
  parent : V → Option V
  /-- Strict tree depth function ensuring acyclicity of `parent`. -/
  depth : V → ℕ
  /-- The root node has no parent. -/
  parent_root : parent root = none
  /-- Every non-root node has a parent. -/
  parent_ne_none_of_ne : ∀ v : V, v ≠ root → parent v ≠ none
  /-- Strict depth increase along every parent-to-child edge. -/
  depth_parent_lt : ∀ v p : V, parent v = some p → depth p < depth v
  /-- Subset of elementary hypotheses `Fin K` tested at node `v`. -/
  hyp : V → Finset (Fin K)
  /-- Logical monotonicity: child intersection hypotheses are subsets of parent hypotheses. -/
  hyp_mono : ∀ v p : V, parent v = some p → hyp v ⊆ hyp p
  /-- Monotone alpha-allocation budget `budget R v` given already-rejected nodes `R`. -/
  budget : Finset V → V → ℝ
  /-- Every node receives a nonnegative budget share. -/
  budget_nonneg : ∀ (R : Finset V) (v : V), 0 ≤ budget R v
  /-- Budget shares are monotone nondecreasing as `R` grows on unrejected subtrees. -/
  budget_mono : ∀ {R₁ R₂ : Finset V}, R₁ ⊆ R₂ → ∀ v : V,
    IsUnrejectedSubtree parent R₂ v → budget R₁ v ≤ budget R₂ v
  /-- Antichain subprobability condition over unrejected subtrees. -/
  budget_antichain_sum_le : ∀ (R M : Finset V),
    (∀ u ∈ M, ∀ v ∈ M, u ≠ v → ¬ IsTreeAncestor parent u v) →
    (∀ v ∈ M, IsUnrejectedSubtree parent R v) → ∑ v ∈ M, budget R v ≤ 1

namespace HypothesisTree
variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (T : HypothesisTree V K)
/-- Ancestors have strictly smaller depth than their descendants. -/
theorem depth_lt_of_isTreeAncestor {u v : V} (huv : IsTreeAncestor T.parent u v) :
    T.depth u < T.depth v := by
  induction huv with
  | single h => exact T.depth_parent_lt _ _ h
  | tail _ h ih => exact ih.trans (T.depth_parent_lt _ _ h)
/-- `IsTreeAncestor` is irreflexive. -/
theorem isTreeAncestor_irrefl (v : V) : ¬ IsTreeAncestor T.parent v v :=
  fun h ↦ (T.depth_lt_of_isTreeAncestor h).false
/-- Distinctness of ancestor and descendant. -/
theorem ne_of_isTreeAncestor {u v : V} (huv : IsTreeAncestor T.parent u v) : u ≠ v :=
  fun h ↦ T.isTreeAncestor_irrefl u (h ▸ huv)
/-- No node is an ancestor of `T.root`. -/
theorem not_isTreeAncestor_root (u : V) : ¬ IsTreeAncestor T.parent u T.root := fun h ↦ by
  rcases Relation.TransGen.tail'_iff.mp h with ⟨_, _, hp⟩; rw [T.parent_root] at hp; cases hp
/-- Any node with `parent v = none` is `T.root`. -/
theorem eq_root_of_parent_eq_none {v : V} (hv : T.parent v = none) : v = T.root :=
  by_contra fun hne ↦ T.parent_ne_none_of_ne v hne hv
/-- `T.root` is an ancestor of every non-root node. -/
theorem isTreeAncestor_root_of_ne {v : V} (hv : v ≠ T.root) :
    IsTreeAncestor T.parent T.root v := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, T.depth v = d := ⟨T.depth v, rfl⟩
  induction d using Nat.strong_induction_on generalizing v with | ind d ih =>
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (T.parent_ne_none_of_ne v hv)
    exact if hproot : p = T.root then hproot ▸ isTreeAncestor_of_parent_eq_some hp
      else isTreeAncestor_trans (ih (T.depth p) (hd ▸ T.depth_parent_lt v p hp) hproot rfl)
        (isTreeAncestor_of_parent_eq_some hp)
/-- Hypothesis sets are antitone along `IsTreeAncestor`. -/
theorem hyp_subset_of_isTreeAncestor {u v : V} (huv : IsTreeAncestor T.parent u v) :
    T.hyp v ⊆ T.hyp u := by
  induction huv with
  | single h => exact T.hyp_mono _ _ h
  | tail _ h ih => exact (T.hyp_mono _ _ h).trans ih
/-- Every node whose subtree is unrejected receives budget share at most `1`. -/
theorem budget_le_one (R : Finset V) (v : V) (hv : IsUnrejectedSubtree T.parent R v) :
    T.budget R v ≤ 1 := by
  simpa using T.budget_antichain_sum_le R {v}
    (fun a ha b hb hab ↦ (hab ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hb).symm)).elim) (fun u hu ↦ Finset.mem_singleton.mp hu ▸ hv)
end HypothesisTree

section RejectionStep
variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (T : HypothesisTree V K) (α : ℝ)
  (p : V → ℝ)
/-- One top-down inheritance rejection step on `T` at level `α` for $p$-values `p`. -/
noncomputable def treeRejectionStep (R : Finset V) : Finset V :=
  R ∪ @Finset.filter V (fun v ↦
    (∀ q : V, T.parent v = some q → q ∈ R) ∧ p v ≤ α * T.budget R v)
    (Classical.decPred _) Finset.univ
/-- Definitional equality for `treeRejectionStep`. -/
theorem treeRejectionStep_def (R : Finset V) :
    treeRejectionStep T α p R = R ∪ @Finset.filter V (fun v ↦
      (∀ q : V, T.parent v = some q → q ∈ R) ∧ p v ≤ α * T.budget R v)
      (Classical.decPred _) Finset.univ := rfl
/-- Membership characterization for `treeRejectionStep`. -/
@[simp, grind =] theorem mem_treeRejectionStep_iff (R : Finset V) (v : V) :
    v ∈ treeRejectionStep T α p R ↔
      v ∈ R ∨ ((∀ q : V, T.parent v = some q → q ∈ R) ∧ p v ≤ α * T.budget R v) := by
  classical simp [treeRejectionStep_def]
/-- `treeRejectionStep` is inflationary. -/
theorem subset_treeRejectionStep (R : Finset V) : R ⊆ treeRejectionStep T α p R :=
  fun v hv ↦ (mem_treeRejectionStep_iff T α p R v).mpr (Or.inl hv)
/-- Nodes rejected by Goeman–Solari hierarchical tree inheritance after `Fintype.card V` steps. -/
noncomputable def rejectedTreeNodes : Finset V := (treeRejectionStep T α p)^[Fintype.card V] ∅
/-- Definitional equality for `rejectedTreeNodes`. -/
theorem rejectedTreeNodes_def :
    rejectedTreeNodes T α p = (treeRejectionStep T α p)^[Fintype.card V] ∅ := rfl
end RejectionStep

section FWERHelpers
variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (T : HypothesisTree V K)
  (H_true : Finset (Fin K))
private noncomputable def falseNullNodes : Finset V :=
  @Finset.filter V (fun u ↦ ¬ (T.hyp u ⊆ H_true)) (Classical.decPred _) Finset.univ
@[simp] private lemma mem_falseNullNodes (u : V) :
    u ∈ falseNullNodes T H_true ↔ ¬ (T.hyp u ⊆ H_true) := by classical simp [falseNullNodes]
private lemma isUnrejectedSubtree_falseNullNodes_of_subset {v : V} (hv : T.hyp v ⊆ H_true) :
    IsUnrejectedSubtree T.parent (falseNullNodes T H_true) v :=
  ⟨fun h ↦ (mem_falseNullNodes T H_true v).mp h hv, fun w hvw hw ↦
    (mem_falseNullNodes T H_true w).mp hw ((T.hyp_subset_of_isTreeAncestor hvw).trans hv)⟩
private noncomputable def minimalTrueNullNodes : Finset V :=
  @Finset.filter V (fun v ↦
    T.hyp v ⊆ H_true ∧ ∀ q : V, T.parent v = some q → ¬ (T.hyp q ⊆ H_true))
    (Classical.decPred _) Finset.univ
@[simp] private lemma mem_minimalTrueNullNodes (v : V) :
    v ∈ minimalTrueNullNodes T H_true ↔
      T.hyp v ⊆ H_true ∧ ∀ q : V, T.parent v = some q → ¬ (T.hyp q ⊆ H_true) := by
  classical simp [minimalTrueNullNodes]
private lemma minimalTrueNullNodes_antichain :
    ∀ u ∈ minimalTrueNullNodes T H_true, ∀ v ∈ minimalTrueNullNodes T H_true,
      u ≠ v → ¬ IsTreeAncestor T.parent u v := by
  intro u hu v hv _ huv; rw [mem_minimalTrueNullNodes] at hu hv
  rcases Relation.TransGen.tail'_iff.mp huv with ⟨q, huq, hqv⟩
  exact hv.2 q hqv (((Relation.reflTransGen_iff_eq_or_transGen.mp huq).elim
    (fun h ↦ h ▸ Finset.Subset.rfl) T.hyp_subset_of_isTreeAncestor).trans hu.1)
private lemma exists_minimalTrueNull_le_budget_of_mem_iterate {α : ℝ} (hα : 0 ≤ α)
    (p : V → ℝ) (k : ℕ) :
    (∀ u ∈ (treeRejectionStep T α p)^[k] ∅, ¬ (T.hyp u ⊆ H_true)) ∨
      (∃ v ∈ minimalTrueNullNodes T H_true, p v ≤ α * T.budget (falseNullNodes T H_true) v) := by
  induction k with
  | zero => exact Or.inl fun u hu ↦ by simp at hu
  | succ k ih =>
    refine ih.elim (fun hno ↦ ?_) Or.inr
    by_cases hno' : ∀ u ∈ (treeRejectionStep T α p)^[k + 1] ∅, ¬ (T.hyp u ⊆ H_true)
    · exact Or.inl hno'
    · right; push Not at hno'; obtain ⟨v, hv_mem, hv_true⟩ := hno'
      rw [Function.iterate_succ_apply', mem_treeRejectionStep_iff] at hv_mem
      refine hv_mem.elim (fun hv_old ↦ (hno v hv_old hv_true).elim) fun ⟨hpar, hp_le⟩ ↦
        ⟨v, (mem_minimalTrueNullNodes T H_true v).mpr ⟨hv_true, fun q hqv ↦ hno q (hpar q hqv)⟩,
          hp_le.trans (mul_le_mul_of_nonneg_left (T.budget_mono
            (fun u hu ↦ (mem_falseNullNodes T H_true u).mpr (hno u hu)) v
            (isUnrejectedSubtree_falseNullNodes_of_subset T H_true hv_true)) hα)⟩
end FWERHelpers

private lemma measurableSet_mem_iterate_treeRejectionStep {α : Type*} [MeasurableSpace α]
    {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} (T : HypothesisTree V K) (c : ℝ)
    {f : V → α → ℝ} (hf : ∀ v, Measurable (f v)) : ∀ (k : ℕ) (v : V),
    MeasurableSet {z : α | v ∈ (treeRejectionStep T c (fun u ↦ f u z))^[k] ∅}
  | 0, _ => by simp
  | k + 1, v => by
    let R : α → Finset V := fun z ↦ (treeRejectionStep T c (fun u ↦ f u z))^[k] ∅
    have ih (w : V) : MeasurableSet {z : α | w ∈ R z} :=
      measurableSet_mem_iterate_treeRejectionStep T c hf k w
    have hR (S : Finset V) : MeasurableSet {z : α | R z = S} := by
      convert Finset.measurableSet_biInter Finset.univ (fun w _ ↦
        show MeasurableSet (if w ∈ S then {z | w ∈ R z} else {z | w ∈ R z}ᶜ) by
          split_ifs <;> [exact ih w; exact (ih w).compl]) using 1
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_implies,
        Finset.ext_iff]; exact forall_congr' fun w ↦ by by_cases hw : w ∈ S <;> simp [hw]
    have hstep (S : Finset V) :
        MeasurableSet {z : α | v ∈ treeRejectionStep T c (fun u ↦ f u z) S} := by
      by_cases h1 : v ∈ S
      · convert MeasurableSet.univ using 1
        ext z; simp only [Set.mem_ofPred_eq, mem_treeRejectionStep_iff, Set.mem_univ]; tauto
      · by_cases h2 : ∀ q, T.parent v = some q → q ∈ S
        · convert measurableSet_le (hf v)
            (measurable_const : Measurable fun _ : α ↦ c * T.budget S v) using 1
          ext z; simp only [Set.mem_ofPred_eq, mem_treeRejectionStep_iff]; tauto
        · convert MeasurableSet.empty using 1
          ext z; simp only [Set.mem_ofPred_eq, mem_treeRejectionStep_iff, Set.mem_empty_iff_false]
          tauto
    convert Finset.measurableSet_biUnion Finset.univ (fun S _ ↦ (hR S).inter (hstep S)) using 1
    ext z; simp [Function.iterate_succ_apply', R]

/-- **Strong FWER control of Goeman–Solari hierarchical tree inheritance with sample splitting**:
for `α ∈ [0, 1]`, independent planning and analysis samples `Xp_rv` and `Xa_rv`, measurable
planning rules `planNode v`, and jointly measurable super-uniform analysis $p$-values `pNode v`
under true nulls `T.hyp v ⊆ H_true`, sequential tree inheritance strongly controls FWER at `α`. -/
theorem goemanSolari_sampleSplitting_fwer
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa D : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa] [MeasurableSpace D]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa} (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P) {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}
    (T : HypothesisTree V K) (H_true : Finset (Fin K)) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (planNode : V → Xp → D) (hplan : ∀ v : V, Measurable (planNode v))
    (pNode : V → D → Xa → ℝ) (hp : ∀ v : V, Measurable (Function.uncurry (pNode v)))
    (hunif : ∀ v : V, T.hyp v ⊆ H_true → ∀ d : D, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      P.real {ω | pNode v d (Xa_rv ω) ≤ u} ≤ u) :
    P.real {ω | ∃ v ∈ rejectedTreeNodes T α (fun u ↦ pNode u (planNode u (Xp_rv ω)) (Xa_rv ω)),
      T.hyp v ⊆ H_true} ≤ α := by
  classical
  let analReject : Xp → Xa → Bool := fun x y ↦
    decide (∃ v ∈ rejectedTreeNodes T α (fun u ↦ pNode u (planNode u x) y), T.hyp v ⊆ H_true)
  have hmeas_event : MeasurableSet {z : Xp × Xa |
      ∃ v ∈ rejectedTreeNodes T α (fun u ↦ pNode u (planNode u z.1) z.2), T.hyp v ⊆ H_true} := by
    convert Finset.measurableSet_biUnion (Finset.univ.filter fun v : V ↦ T.hyp v ⊆ H_true)
      (fun v _ ↦ measurableSet_mem_iterate_treeRejectionStep T α
        (fun u ↦ (hp u).comp (((hplan u).comp measurable_fst).prodMk measurable_snd))
        (Fintype.card V) v) using 1; ext z; simp [rejectedTreeNodes_def, and_comm]
  have hanal : Measurable (Function.uncurry analReject) :=
    measurable_decide_of_measurableSet_tree hmeas_event
  have hlevel : ∀ x : Xp, P.real {ω | analReject x (Xa_rv ω) = true} ≤ α := fun x ↦ by
    let F := falseNullNodes T H_true; let M := minimalTrueNullNodes T H_true
    have hM_unrej (v : V) (hvM : v ∈ M) : IsUnrejectedSubtree T.parent F v :=
      isUnrejectedSubtree_falseNullNodes_of_subset T H_true
        ((mem_minimalTrueNullNodes T H_true v).mp hvM).1
    have hsub : {ω | analReject x (Xa_rv ω) = true} ⊆
        ⋃ v ∈ M, {ω | pNode v (planNode v x) (Xa_rv ω) ≤ α * T.budget F v} := fun ω hω ↦ by
      simp only [analReject, decide_eq_true_eq, Set.mem_ofPred_eq] at hω
      rcases exists_minimalTrueNull_le_budget_of_mem_iterate T H_true hα.1
          (fun u ↦ pNode u (planNode u x) (Xa_rv ω)) (Fintype.card V) with hno | ⟨v, hvM, hvle⟩
      · obtain ⟨v, hv_mem, hv_true⟩ := hω; exact (hno v hv_mem hv_true).elim
      · exact Set.mem_biUnion hvM hvle
    have hterm_le : ∀ v ∈ M, P.real {ω | pNode v (planNode v x) (Xa_rv ω) ≤ α * T.budget F v} ≤
        α * T.budget F v := fun v hvM ↦
      hunif v ((mem_minimalTrueNullNodes T H_true v).mp hvM).1 (planNode v x) (α * T.budget F v)
        ⟨mul_nonneg hα.1 (T.budget_nonneg F v), (mul_le_mul hα.2
          (T.budget_le_one F v (hM_unrej v hvM)) (T.budget_nonneg F v) zero_le_one).trans_eq
          (one_mul 1)⟩
    have hsum_le : ∑ v ∈ M, α * T.budget F v ≤ α := by
      rw [← Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left
        (T.budget_antichain_sum_le F M (minimalTrueNullNodes_antichain T H_true) hM_unrej) hα.1
    exact ((measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le M _)).trans ((Finset.sum_le_sum hterm_le).trans hsum_le)
  simpa [analReject] using sampleSplitting_level_alpha P hXp hXa hind measurable_id hanal hlevel

/-! #### Goeman–Solari Leaf-Weight Redistribution and the 35-Node NHANES Hierarchy -/

/-- A node `v` is a leaf of `parent` if no node has `v` as its parent. -/
def isTreeLeaf {V : Type*} (parent : V → Option V) (v : V) : Prop := ¬ ∃ c : V, parent c = some v
/-- Definitional equality for `isTreeLeaf`. -/
theorem isTreeLeaf_def {V : Type*} (parent : V → Option V) (v : V) :
    isTreeLeaf parent v = ¬ ∃ c : V, parent c = some v := rfl
/-- Characterization of `isTreeLeaf`. -/
@[simp, grind =] theorem isTreeLeaf_iff {V : Type*} (parent : V → Option V) (v : V) :
    isTreeLeaf parent v ↔ ¬ ∃ c : V, parent c = some v := Iff.rfl

/-- Leaves in the subtree rooted at `v` (`ℓ = v` or `IsTreeAncestor parent v ℓ`). -/
noncomputable def treeSubLeaves {V : Type*} [Fintype V] (parent : V → Option V) (v : V) :
    Finset V := @Finset.filter V (fun ℓ ↦ isTreeLeaf parent ℓ ∧ (ℓ = v ∨ IsTreeAncestor parent v ℓ))
  (Classical.decPred _) Finset.univ
/-- Membership characterization for `treeSubLeaves`. -/
@[simp, grind =] theorem mem_treeSubLeaves_iff {V : Type*} [Fintype V]
    (parent : V → Option V) (v ℓ : V) :
    ℓ ∈ treeSubLeaves parent v ↔ isTreeLeaf parent ℓ ∧ (ℓ = v ∨ IsTreeAncestor parent v ℓ) := by
  classical simp [treeSubLeaves]

/-- The set of all leaves of `parent`. -/
noncomputable def treeAllLeaves {V : Type*} [Fintype V] (parent : V → Option V) : Finset V :=
  @Finset.filter V (fun ℓ ↦ isTreeLeaf parent ℓ) (Classical.decPred _) Finset.univ
/-- Membership characterization for `treeAllLeaves`. -/
@[simp, grind =] theorem mem_treeAllLeaves_iff {V : Type*} [Fintype V]
    (parent : V → Option V) (ℓ : V) :
    ℓ ∈ treeAllLeaves parent ↔ isTreeLeaf parent ℓ := by classical simp [treeAllLeaves]

/-- If `ℓ` lies in the subtrees of both `u` and `v`, then `u` and `v` are ancestor-comparable. -/
theorem eq_or_isTreeAncestor_of_subtree {V : Type*} (parent : V → Option V) {u v ℓ : V}
    (hu : ℓ = u ∨ IsTreeAncestor parent u ℓ) (hv : ℓ = v ∨ IsTreeAncestor parent v ℓ) :
    u = v ∨ IsTreeAncestor parent u v ∨ IsTreeAncestor parent v u := by
  induction Relation.reflTransGen_iff_eq_or_transGen.mpr hv with
  | refl => exact hu.imp Eq.symm Or.inl
  | @tail b c hvb hbc ih =>
    refine hu.elim (fun h ↦ Or.inr (Or.inr ((Relation.reflTransGen_iff_eq_or_transGen.mp hvb).elim
      (fun hv0 ↦ h ▸ hv0 ▸ .single hbc) fun hv0 ↦ h ▸ .tail hv0 hbc))) fun huc ↦ ?_
    rcases Relation.TransGen.tail'_iff.mp huc with ⟨b', hub', hb'c⟩; cases hb'c.symm.trans hbc
    exact ih (Relation.reflTransGen_iff_eq_or_transGen.mp hub')
      (Relation.reflTransGen_iff_eq_or_transGen.mp hvb)

/-- For any leaf `v`, its subtree leaf set is `{v}`. -/
theorem treeSubLeaves_of_isTreeLeaf {V : Type*} [Fintype V] {parent : V → Option V} {v : V}
    (hv : isTreeLeaf parent v) : treeSubLeaves parent v = {v} := by
  ext ℓ; rw [mem_treeSubLeaves_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, h⟩ ↦ h.resolve_right fun hvℓ ↦ ?_, fun h ↦ ⟨h ▸ hv, Or.inl h⟩⟩
  rcases Relation.TransGen.head'_iff.mp hvℓ with ⟨c, hvc, _⟩; exact hv ⟨c, hvc⟩

section LeafBudget
variable {V : Type*} [Fintype V] [DecidableEq V] (parent : V → Option V)

/-- Goeman–Solari leaf-weight inheritance alpha-budget: once all proper ancestors of `v` lie in `R`,
allocates the ratio of remaining subtree leaf weight to remaining total leaf weight, else `0`. -/
noncomputable def leafInheritanceBudget (w : V → ℝ) (R : Finset V) (v : V) : ℝ :=
  @ite ℝ (∀ a : V, IsTreeAncestor parent a v → a ∈ R) (Classical.propDecidable _)
    ((∑ ℓ ∈ treeSubLeaves parent v \ R, w ℓ) / (∑ ℓ ∈ treeAllLeaves parent \ R, w ℓ)) 0
/-- Definitional equality for `leafInheritanceBudget`. -/
theorem leafInheritanceBudget_def (w : V → ℝ) (R : Finset V) (v : V) :
    leafInheritanceBudget parent w R v =
      @ite ℝ (∀ a : V, IsTreeAncestor parent a v → a ∈ R) (Classical.propDecidable _)
        ((∑ ℓ ∈ treeSubLeaves parent v \ R, w ℓ) / (∑ ℓ ∈ treeAllLeaves parent \ R, w ℓ)) 0 := rfl

/-- Unrejected subtree leaves of `v` form a subset of all unrejected leaves. -/
theorem treeSubLeaves_sdiff_subset_treeAllLeaves_sdiff (R : Finset V) (v : V) :
    treeSubLeaves parent v \ R ⊆ treeAllLeaves parent \ R :=
  Finset.sdiff_subset_sdiff
    (fun ℓ hℓ ↦ (mem_treeAllLeaves_iff parent ℓ).mpr ((mem_treeSubLeaves_iff parent v ℓ).mp hℓ).1)
    Finset.Subset.rfl

/-- For any antichain `M`, the sets `treeSubLeaves parent v \ R` (`v ∈ M`) are pairwise disjoint. -/
theorem pairwiseDisjoint_treeSubLeaves_sdiff_of_antichain (R M : Finset V)
    (hM : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → ¬ IsTreeAncestor parent u v) :
    (M : Set V).PairwiseDisjoint (fun v ↦ treeSubLeaves parent v \ R) :=
  fun u hu v hv huv ↦ Finset.disjoint_left.mpr fun ℓ hℓu hℓv ↦
    (eq_or_isTreeAncestor_of_subtree parent
      ((mem_treeSubLeaves_iff parent u ℓ).mp (Finset.mem_sdiff.mp hℓu).1).2
      ((mem_treeSubLeaves_iff parent v ℓ).mp (Finset.mem_sdiff.mp hℓv).1).2).elim huv
      fun h ↦ h.elim (hM u hu v hv huv) (hM v hv u hu huv.symm)

/-- Nonnegativity of `leafInheritanceBudget` for nonnegative weights `w`. -/
theorem leafInheritanceBudget_nonneg {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (R : Finset V) (v : V) :
    0 ≤ leafInheritanceBudget parent w R v := by
  rw [leafInheritanceBudget_def]; split_ifs <;>
    [exact div_nonneg (Finset.sum_nonneg fun ℓ _ ↦ hw ℓ) (Finset.sum_nonneg fun ℓ _ ↦ hw ℓ);
     exact le_rfl]

/-- Guarded monotonicity of `leafInheritanceBudget` on unrejected subtrees. -/
theorem leafInheritanceBudget_mono {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    {R₁ R₂ : Finset V} (hR : R₁ ⊆ R₂) (v : V) (hv : IsUnrejectedSubtree parent R₂ v) :
    leafInheritanceBudget parent w R₁ v ≤ leafInheritanceBudget parent w R₂ v := by
  have hsdiff {S : Finset V} (hS : S ⊆ R₂) : treeSubLeaves parent v \ S = treeSubLeaves parent v :=
    Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_left.mpr fun ℓ hℓ hℓS ↦
      (((mem_treeSubLeaves_iff parent v ℓ).mp hℓ).2).elim
        (fun h ↦ hv.1 (h ▸ hS hℓS)) (fun hvℓ ↦ hv.2 ℓ hvℓ (hS hℓS)))
  rw [leafInheritanceBudget_def, leafInheritanceBudget_def]; split_ifs with hanc₁ hanc₂
  · rw [hsdiff hR, hsdiff Finset.Subset.rfl]
    have hn : ∑ ℓ ∈ treeSubLeaves parent v, w ℓ ≤ ∑ ℓ ∈ treeAllLeaves parent \ R₂, w ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (hsdiff Finset.Subset.rfl ▸ treeSubLeaves_sdiff_subset_treeAllLeaves_sdiff parent R₂ v)
        fun ℓ _ _ ↦ hw ℓ
    have hd : ∑ ℓ ∈ treeAllLeaves parent \ R₂, w ℓ ≤ ∑ ℓ ∈ treeAllLeaves parent \ R₁, w ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff Finset.Subset.rfl hR)
        fun ℓ _ _ ↦ hw ℓ
    refine (eq_or_lt_of_le (Finset.sum_nonneg fun ℓ (_ : ℓ ∈ treeSubLeaves parent v) ↦ hw ℓ)).elim
      (fun h0 ↦ by simp [← h0]) fun hp ↦ div_le_div_of_nonneg_left hp.le (hp.trans_le hn) hd
  · exact (hanc₂ fun a ha ↦ hR (hanc₁ a ha)).elim
  · exact div_nonneg (Finset.sum_nonneg fun ℓ _ ↦ hw ℓ) (Finset.sum_nonneg fun ℓ _ ↦ hw ℓ)
  · exact le_rfl

/-- Antichain subprobability bound for `leafInheritanceBudget`. -/
theorem leafInheritanceBudget_antichain_sum_le {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (R M : Finset V) (hM : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → ¬ IsTreeAncestor parent u v) :
    ∑ v ∈ M, leafInheritanceBudget parent w R v ≤ 1 := by
  let den : ℝ := ∑ ℓ ∈ treeAllLeaves parent \ R, w ℓ
  have hden_nonneg : 0 ≤ den := Finset.sum_nonneg fun ℓ _ ↦ hw ℓ
  have hterm : ∀ v ∈ M, leafInheritanceBudget parent w R v ≤
      (∑ ℓ ∈ treeSubLeaves parent v \ R, w ℓ) / den := fun v _ ↦ by
    rw [leafInheritanceBudget_def]
    split_ifs <;> [exact le_rfl; exact div_nonneg (Finset.sum_nonneg fun ℓ _ ↦ hw ℓ) hden_nonneg]
  have hnum_le_den : ∑ v ∈ M, ∑ ℓ ∈ treeSubLeaves parent v \ R, w ℓ ≤ den := by
    rw [← Finset.sum_biUnion (pairwiseDisjoint_treeSubLeaves_sdiff_of_antichain parent R M hM)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun v _ ↦
      treeSubLeaves_sdiff_subset_treeAllLeaves_sdiff parent R v) fun ℓ _ _ ↦ hw ℓ
  refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.sum_div]
  exact (eq_or_lt_of_le hden_nonneg).elim (fun h0 ↦ by simp [← h0])
    fun hpos ↦ (div_le_one hpos).mpr hnum_le_den
end LeafBudget

/-- Parent map of the 35-node NHANES outcome and subgroup hierarchy (`0` root, `1..2` age strata,
`3..6` age-by-sex strata, and `7..34` elementary stratum-by-outcome hypotheses). -/
def nhanesParent (v : Fin 35) : Option (Fin 35) :=
  if v.1 = 0 then none else if v.1 < 3 then some 0
  else if v.1 < 5 then some 1 else if v.1 < 7 then some 2
  else if v.1 < 12 then some 3 else if v.1 < 17 then some 4
  else if v.1 < 26 then some 5 else some 6

/-- Intersection hypothesis subset of `Fin 28` tested at each node of the NHANES hierarchy. -/
def nhanesHyp (v : Fin 35) : Finset (Fin 28) :=
  if _ : v.1 = 0 then Finset.univ
  else if _ : v.1 = 1 then Finset.univ.filter (fun k : Fin 28 ↦ k.1 < 10)
  else if _ : v.1 = 2 then Finset.univ.filter (fun k : Fin 28 ↦ 10 ≤ k.1)
  else if _ : v.1 = 3 then Finset.univ.filter (fun k : Fin 28 ↦ k.1 < 5)
  else if _ : v.1 = 4 then Finset.univ.filter (fun k : Fin 28 ↦ 5 ≤ k.1 ∧ k.1 < 10)
  else if _ : v.1 = 5 then Finset.univ.filter (fun k : Fin 28 ↦ 10 ≤ k.1 ∧ k.1 < 19)
  else if _ : v.1 = 6 then Finset.univ.filter (fun k : Fin 28 ↦ 19 ≤ k.1)
  else {⟨v.1 - 7, by omega⟩}

/-- Initial Goeman–Solari leaf weights on the 35-node NHANES hierarchy (`0` on `0..6`, `1 / 20` on
`7..16`, and `1 / 36` on `17..34`). -/
noncomputable def nhanesLeafWeight (v : Fin 35) : ℝ :=
  if v.1 < 7 then 0 else if v.1 < 17 then 1 / 20 else 1 / 36
/-- Nonnegativity of `nhanesLeafWeight`. -/
theorem nhanesLeafWeight_nonneg (v : Fin 35) : 0 ≤ nhanesLeafWeight v := by
  unfold nhanesLeafWeight; split_ifs <;> norm_num

/-- Leaf characterization for `nhanesParent`: a node `v : Fin 35` is a leaf iff `7 ≤ v.1`. -/
theorem isTreeLeaf_nhanesParent_iff (v : Fin 35) : isTreeLeaf nhanesParent v ↔ 7 ≤ v.1 := by
  rw [isTreeLeaf_iff]; refine ⟨fun hv ↦ by_contra fun hlt ↦ ?_, fun hv ⟨c, hc⟩ ↦ ?_⟩
  · have f (u c : Fin 35) (h : v.1 = u.1) (hc : nhanesParent c = some u) :=
      hv ⟨c, (Fin.ext h).symm ▸ hc⟩
    rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4 ∨ v.1 = 5 ∨ v.1 = 6) with
      h | h | h | h | h | h | h
    exacts [f 0 1 h rfl, f 1 3 h rfl, f 2 5 h rfl, f 3 7 h rfl, f 4 12 h rfl, f 5 17 h rfl,
      f 6 26 h rfl]
  · unfold nhanesParent at hc; split_ifs at hc <;> cases hc <;> norm_num at hv

/-- Logical monotonicity of `nhanesHyp` along `nhanesParent`. -/
theorem nhanesHyp_mono (v p : Fin 35) (hvp : nhanesParent v = some p) :
    nhanesHyp v ⊆ nhanesHyp p := by
  rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4 ∨ v.1 = 5 ∨
      v.1 = 6 ∨ 7 ≤ v.1) with h | h | h | h | h | h | h | hv
  · rw [show v = 0 from Fin.ext h] at hvp; cases hvp
  · rw [show v = 1 from Fin.ext h] at hvp; cases hvp; exact Finset.subset_univ _
  · rw [show v = 2 from Fin.ext h] at hvp; cases hvp; exact Finset.subset_univ _
  · rw [show v = 3 from Fin.ext h] at hvp ⊢; cases hvp; intro k; simp [nhanesHyp]; omega
  · rw [show v = 4 from Fin.ext h] at hvp ⊢; cases hvp; intro k; simp [nhanesHyp]
  · rw [show v = 5 from Fin.ext h] at hvp ⊢; cases hvp; intro k; simp [nhanesHyp]; omega
  · rw [show v = 6 from Fin.ext h] at hvp ⊢; cases hvp; intro k; simp [nhanesHyp]; omega
  · have hv7 : nhanesHyp v = {⟨v.1 - 7, by omega⟩} := by
      unfold nhanesHyp; split_ifs <;> first | rfl | omega
    rw [hv7, Finset.singleton_subset_iff]
    unfold nhanesParent at hvp; split_ifs at hvp <;> cases hvp <;> simp [nhanesHyp] <;> omega

/-- Faithful 35-node NHANES outcome and subgroup hierarchy over 28 stratum-by-outcome hypotheses,
with Goeman–Solari leaf-weight redistribution `leafInheritanceBudget nhanesParent
nhanesLeafWeight`. -/
noncomputable def nhanesSubgroupTree : HypothesisTree (Fin 35) 28 where
  root := 0
  parent := nhanesParent
  depth v := if v.1 = 0 then 0 else if v.1 < 3 then 1 else if v.1 < 7 then 2 else 3
  parent_root := rfl
  parent_ne_none_of_ne v hv hp := by
    unfold nhanesParent at hp; split_ifs at hp with h0; exact hv (Fin.ext h0)
  depth_parent_lt v p hvp := by
    unfold nhanesParent at hvp; split_ifs at hvp <;> cases hvp <;> split_ifs <;> omega
  hyp := nhanesHyp
  hyp_mono := nhanesHyp_mono
  budget := leafInheritanceBudget nhanesParent nhanesLeafWeight
  budget_nonneg R v := leafInheritanceBudget_nonneg nhanesParent nhanesLeafWeight_nonneg R v
  budget_mono hR v hv := leafInheritanceBudget_mono nhanesParent nhanesLeafWeight_nonneg hR v hv
  budget_antichain_sum_le R M hM _ :=
    leafInheritanceBudget_antichain_sum_le nhanesParent nhanesLeafWeight_nonneg R M hM

private lemma card_filter_val_Ico {n : ℕ} (a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ a ≤ k.1 ∧ k.1 < b)).card = b - a := by
  rw [← Nat.card_Ico a b]; exact Finset.card_bij (fun (k : Fin n) _ ↦ k.1)
    (fun k hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2.trans_le hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)
/-- Intersection hypothesis cardinalities of the 7 internal stratum nodes of `nhanesSubgroupTree`.
-/
theorem nhanesSubgroupTree_hyp_cards :
    (nhanesSubgroupTree.hyp 0).card = 28 ∧ (nhanesSubgroupTree.hyp 1).card = 10 ∧
      (nhanesSubgroupTree.hyp 2).card = 18 ∧ (nhanesSubgroupTree.hyp 3).card = 5 ∧
      (nhanesSubgroupTree.hyp 4).card = 5 ∧ (nhanesSubgroupTree.hyp 5).card = 9 ∧
      (nhanesSubgroupTree.hyp 6).card = 9 := by
  have hlt (b : ℕ) (hb : b ≤ 28) : (Finset.univ.filter (fun k : Fin 28 ↦ k.1 < b)).card = b := by
    convert card_filter_val_Ico 0 b hb using 2; simp
  have hge (a : ℕ) : (Finset.univ.filter (fun k : Fin 28 ↦ a ≤ k.1)).card = 28 - a := by
    convert card_filter_val_Ico a 28 le_rfl using 2; ext k; simp
  exact ⟨Finset.card_fin 28, hlt 10 (by omega), hge 10, hlt 5 (by omega),
    card_filter_val_Ico 5 10 (by omega), card_filter_val_Ico 10 19 (by omega), hge 19⟩
private lemma isTreeAncestor_iff_of_parent_eq_some {V : Type*} {parent : V → Option V}
    {a b p : V} (hb : parent b = some p) :
    IsTreeAncestor parent a b ↔ a = p ∨ IsTreeAncestor parent a p := by
  rw [isTreeAncestor_def, Relation.TransGen.tail'_iff]
  refine ⟨fun ⟨q, haq, hqb⟩ ↦ ?_, fun h ↦ h.elim (fun h' ↦ ⟨a, .refl, h' ▸ hb⟩)
    fun hap ↦ ⟨p, Relation.TransGen.to_reflTransGen hap, hb⟩⟩
  cases hqb.symm.trans hb; exact (Relation.reflTransGen_iff_eq_or_transGen.mp haq).imp Eq.symm id
private lemma nhanesLeafWeight_sum_allLeaves :
    ∑ ℓ ∈ treeAllLeaves nhanesParent, nhanesLeafWeight ℓ = 1 := by
  let L₁ := Finset.univ.filter (fun ℓ : Fin 35 ↦ 7 ≤ ℓ.1 ∧ ℓ.1 < 17)
  let L₂ := Finset.univ.filter (fun ℓ : Fin 35 ↦ 17 ≤ ℓ.1 ∧ ℓ.1 < 35)
  have hunion : treeAllLeaves nhanesParent = L₁ ∪ L₂ := by
    ext ℓ; simp only [mem_treeAllLeaves_iff, isTreeLeaf_nhanesParent_iff, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, L₁, L₂]; omega
  have hdisj : Disjoint L₁ L₂ := Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsum1 : ∑ ℓ ∈ L₁, nhanesLeafWeight ℓ = 1 / 2 := by
    have heq : ∀ ℓ ∈ L₁, nhanesLeafWeight ℓ = 1 / 20 := fun ℓ h ↦ by
      have := (Finset.mem_filter.mp h).2; rw [nhanesLeafWeight]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl heq, Finset.sum_const, card_filter_val_Ico 7 17 (by omega)]; norm_num
  have hsum2 : ∑ ℓ ∈ L₂, nhanesLeafWeight ℓ = 1 / 2 := by
    have heq : ∀ ℓ ∈ L₂, nhanesLeafWeight ℓ = 1 / 36 := fun ℓ h ↦ by
      have := (Finset.mem_filter.mp h).2; rw [nhanesLeafWeight]; split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl heq, Finset.sum_const, card_filter_val_Ico 17 35 le_rfl]; norm_num
  rw [hunion, Finset.sum_union hdisj, hsum1, hsum2]; norm_num
/-- Strict positive Goeman–Solari alpha inheritance on `nhanesSubgroupTree`: once internal
ancestors `{0, 1, 2, 3}` are rejected, leaf `8` has budget `1 / 20`, and additionally rejecting
sibling leaf `7` strictly increases leaf `8`'s inherited budget to `1 / 19`. -/
theorem nhanesSubgroupTree_leaf_inheritance_strict :
    nhanesSubgroupTree.budget {0, 1, 2, 3} 8 = 1 / 20 ∧
      nhanesSubgroupTree.budget {0, 1, 2, 3, 7} 8 = 1 / 19 ∧
      nhanesSubgroupTree.budget {0, 1, 2, 3} 8 < nhanesSubgroupTree.budget {0, 1, 2, 3, 7} 8 := by
  have hanc8 : ∀ a : Fin 35, IsTreeAncestor nhanesParent a 8 ↔ a = 3 ∨ a = 1 ∨ a = 0 := fun a ↦ by
    have hnot0 : ¬ IsTreeAncestor nhanesParent a 0 := nhanesSubgroupTree.not_isTreeAncestor_root a
    rw [isTreeAncestor_iff_of_parent_eq_some (show nhanesParent 8 = some 3 from rfl),
      isTreeAncestor_iff_of_parent_eq_some (show nhanesParent 3 = some 1 from rfl),
      isTreeAncestor_iff_of_parent_eq_some (show nhanesParent 1 = some 0 from rfl)]; simp [hnot0]
  have hsub8 : treeSubLeaves nhanesParent 8 = {8} :=
    treeSubLeaves_of_isTreeLeaf ((isTreeLeaf_nhanesParent_iff 8).mpr (by norm_num))
  have hbudget8 {R : Finset (Fin 35)} (hsub : ({0, 1, 2, 3} : Finset (Fin 35)) ⊆ R)
      (h8 : (8 : Fin 35) ∉ R) : nhanesSubgroupTree.budget R 8 =
        (1 / 20) / (∑ ℓ ∈ treeAllLeaves nhanesParent \ R, nhanesLeafWeight ℓ) := by
    have hanc : ∀ a : Fin 35, IsTreeAncestor nhanesParent a 8 → a ∈ R := fun a ha ↦ by
      rcases (hanc8 a).mp ha with rfl | rfl | rfl <;> exact hsub (by simp)
    have hnum : treeSubLeaves nhanesParent 8 \ R = {8} := by
      rw [hsub8, Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_singleton_left]; exact h8
    change leafInheritanceBudget nhanesParent nhanesLeafWeight R 8 = _
    rw [leafInheritanceBudget_def]; split_ifs
    rw [hnum, Finset.sum_singleton]; norm_num [nhanesLeafWeight]
  have h0123 : Disjoint (treeAllLeaves nhanesParent) {0, 1, 2, 3} :=
    Finset.disjoint_left.mpr fun ℓ hℓ hR ↦ by
      have h7 := (isTreeLeaf_nhanesParent_iff ℓ).mp ((mem_treeAllLeaves_iff _ _).mp hℓ)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl | rfl <;> norm_num at h7
  have hb1 : nhanesSubgroupTree.budget {0, 1, 2, 3} 8 = 1 / 20 := by
    rw [hbudget8 Finset.Subset.rfl (by simp [Fin.ext_iff]),
      Finset.sdiff_eq_self_iff_disjoint.mpr h0123, nhanesLeafWeight_sum_allLeaves]; norm_num
  have hb2 : nhanesSubgroupTree.budget {0, 1, 2, 3, 7} 8 = 1 / 19 := by
    have hden :
        treeAllLeaves nhanesParent \ {0, 1, 2, 3, 7} = (treeAllLeaves nhanesParent).erase 7 := by
      ext ℓ; simp only [Finset.mem_sdiff, Finset.mem_erase, mem_treeAllLeaves_iff,
        isTreeLeaf_nhanesParent_iff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨h7, hn⟩ ↦ ⟨fun h ↦ hn (Or.inr (Or.inr (Or.inr (Or.inr h)))), h7⟩,
        fun ⟨hne, h7⟩ ↦ ⟨h7, ?_⟩⟩
      rintro (rfl | rfl | rfl | rfl | rfl) <;> [norm_num at h7; norm_num at h7; norm_num at h7;
        norm_num at h7; exact hne rfl]
    have hadd := Finset.sum_erase_add (treeAllLeaves nhanesParent) nhanesLeafWeight
      ((mem_treeAllLeaves_iff _ _).mpr ((isTreeLeaf_nhanesParent_iff 7).mpr (by norm_num)))
    have hden_sum : ∑ ℓ ∈ (treeAllLeaves nhanesParent).erase 7, nhanesLeafWeight ℓ = 19 / 20 := by
      rw [nhanesLeafWeight_sum_allLeaves, show nhanesLeafWeight 7 = 1 / 20 by
        norm_num [nhanesLeafWeight]] at hadd; linarith
    rw [hbudget8 (by intro u; simp; tauto) (by simp [Fin.ext_iff]), hden, hden_sum]; norm_num
  exact ⟨hb1, hb2, by rw [hb1, hb2]; norm_num⟩

end TreeInheritanceFWER

/-! ### 2. Rosenbaum $m$-Statistic Huber / InnerTrim Weight Function -/

section MStatWeight

/-- Rosenbaum $m$-statistic weight function with inner trimming parameter `inner`, outer trimming
parameter `outer`, scale `scale` (typically the median of absolute paired differences), and
paired difference `d`: assigns weight `0` for `|d| < inner * scale`, `Real.sign d` for
`outer * scale ≤ |d|`, and interpolates linearly between `0` and `Real.sign d` on
`[inner * scale, outer * scale)`. -/
noncomputable def mStatWeight (inner outer scale d : ℝ) : ℝ :=
  if |d| < inner * scale then 0
  else if outer * scale ≤ |d| then Real.sign d
  else Real.sign d * ((|d| - inner * scale) / ((outer - inner) * scale))

/-- Definitional equality for `mStatWeight`. -/
theorem mStatWeight_def (inner outer scale d : ℝ) :
    mStatWeight inner outer scale d =
      if |d| < inner * scale then 0
      else if outer * scale ≤ |d| then Real.sign d
      else Real.sign d * ((|d| - inner * scale) / ((outer - inner) * scale)) :=
  rfl

/-- At paired difference `d = 0`, `mStatWeight` vanishes. -/
@[simp, grind =]
theorem mStatWeight_zero (inner outer scale : ℝ) :
    mStatWeight inner outer scale 0 = 0 := by
  rw [mStatWeight_def]
  split_ifs <;> simp

/-- Oddness of `mStatWeight`:
`mStatWeight inner outer scale (-d) = -mStatWeight inner outer scale d`. -/
theorem mStatWeight_neg (inner outer scale d : ℝ) :
    mStatWeight inner outer scale (-d) = -mStatWeight inner outer scale d := by
  rw [mStatWeight_def, mStatWeight_def, abs_neg, Real.sign_neg]
  split_ifs
  · exact neg_zero.symm
  · rfl
  · ring

/-- Nonnegativity of `mStatWeight` on nonnegative paired differences `0 ≤ d`. -/
theorem mStatWeight_nonneg_of_nonneg (inner outer scale : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ mStatWeight inner outer scale d := by
  have hsign : 0 ≤ Real.sign d := by
    rcases eq_or_lt_of_le hd with rfl | hpos
    · simp
    · rw [Real.sign_of_pos hpos]
      exact zero_le_one
  rw [mStatWeight_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact hsign
  · have h1' : inner * scale ≤ |d| := not_lt.mp h1
    have h2' : |d| < outer * scale := not_le.mp h2
    have hnum : 0 ≤ |d| - inner * scale := sub_nonneg.mpr h1'
    have hden : 0 ≤ (outer - inner) * scale := by
      rw [sub_mul]
      linarith
    exact mul_nonneg hsign (div_nonneg hnum hden)

/-- Uniform unit bound `|mStatWeight inner outer scale d| ≤ 1`. -/
theorem mStatWeight_abs_le_one (inner outer scale d : ℝ) :
    |mStatWeight inner outer scale d| ≤ 1 := by
  have hsign : |Real.sign d| ≤ 1 := by
    rcases Real.sign_apply_eq d with h | h | h <;> rw [h] <;> norm_num
  rw [mStatWeight_def]
  split_ifs with h1 h2
  · simp
  · exact hsign
  · have h1' : inner * scale ≤ |d| := not_lt.mp h1
    have h2' : |d| < outer * scale := not_le.mp h2
    have hnum : 0 ≤ |d| - inner * scale := sub_nonneg.mpr h1'
    have hden : 0 < (outer - inner) * scale := by
      rw [sub_mul]
      linarith
    have hq_nonneg : 0 ≤ (|d| - inner * scale) / ((outer - inner) * scale) :=
      div_nonneg hnum hden.le
    have hq_le : (|d| - inner * scale) / ((outer - inner) * scale) ≤ 1 := by
      rw [div_le_one hden, sub_mul]
      linarith
    rw [abs_mul, abs_of_nonneg hq_nonneg]
    calc
      |Real.sign d| * ((|d| - inner * scale) / ((outer - inner) * scale)) ≤ 1 * 1 :=
        mul_le_mul hsign hq_le hq_nonneg zero_le_one
      _ = 1 := one_mul 1

/-- Clamped-linear characterization of `mStatWeight` on nonnegative inputs `0 ≤ d` when
`0 ≤ inner`, `inner < outer`, and `0 < scale`. -/
theorem mStatWeight_eq_min_max_of_nonneg {inner outer scale d : ℝ}
    (hinner : 0 ≤ inner) (hio : inner < outer) (hscale : 0 < scale) (hd : 0 ≤ d) :
    mStatWeight inner outer scale d =
      min 1 (max 0 ((d - inner * scale) / ((outer - inner) * scale))) := by
  have hden : 0 < (outer - inner) * scale := mul_pos (sub_pos.mpr hio) hscale
  rw [mStatWeight_def, abs_of_nonneg hd]
  split_ifs with h1 h2
  · have hlt : (d - inner * scale) / ((outer - inner) * scale) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr h1) hden
    rw [max_eq_left hlt.le, min_eq_right zero_le_one]
  · have hge : 1 ≤ (d - inner * scale) / ((outer - inner) * scale) := by
      rw [le_div_iff₀ hden, one_mul, sub_mul]
      linarith
    have hpos : 0 < d := by
      have ha : 0 ≤ inner * scale := mul_nonneg hinner hscale.le
      have hlt : inner * scale < outer * scale := mul_lt_mul_of_pos_right hio hscale
      linarith
    rw [Real.sign_of_pos hpos, max_eq_right (zero_le_one.trans hge), min_eq_left hge]
  · have h1' : inner * scale ≤ d := not_lt.mp h1
    have h2' : d < outer * scale := not_le.mp h2
    have hq_nonneg : 0 ≤ (d - inner * scale) / ((outer - inner) * scale) :=
      div_nonneg (sub_nonneg.mpr h1') hden.le
    have hq_le : (d - inner * scale) / ((outer - inner) * scale) ≤ 1 := by
      rw [div_le_one hden, sub_mul]
      linarith
    rw [max_eq_right hq_nonneg, min_eq_right hq_le]
    rcases eq_or_lt_of_le hd with rfl | hpos
    · have ha0 : inner * scale = 0 := le_antisymm h1' (mul_nonneg hinner hscale.le)
      simp [ha0]
    · rw [Real.sign_of_pos hpos, one_mul]

/-- Monotonicity of `mStatWeight inner outer scale` on `ℝ` for `0 ≤ inner`, `inner < outer`,
and `0 < scale`. -/
theorem mStatWeight_monotone {inner outer scale : ℝ}
    (hinner : 0 ≤ inner) (hio : inner < outer) (hscale : 0 < scale) :
    Monotone (mStatWeight inner outer scale) := by
  have hmono_nonneg : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      mStatWeight inner outer scale x ≤ mStatWeight inner outer scale y := by
    intro x y hx hxy
    have hy : 0 ≤ y := hx.trans hxy
    rw [mStatWeight_eq_min_max_of_nonneg hinner hio hscale hx,
      mStatWeight_eq_min_max_of_nonneg hinner hio hscale hy]
    have hden : 0 < (outer - inner) * scale := mul_pos (sub_pos.mpr hio) hscale
    have hdiv : (x - inner * scale) / ((outer - inner) * scale) ≤
        (y - inner * scale) / ((outer - inner) * scale) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hden.le
    exact min_le_min le_rfl (max_le_max le_rfl hdiv)
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · exact hmono_nonneg hx hxy
  · rcases le_or_gt 0 y with hy | hy
    · have h1 : mStatWeight inner outer scale x ≤ 0 := by
        rw [← neg_neg x, mStatWeight_neg]
        exact neg_nonpos.mpr (mStatWeight_nonneg_of_nonneg inner outer scale (neg_pos.mpr hx).le)
      exact h1.trans (mStatWeight_nonneg_of_nonneg inner outer scale hy)
    · have hle : -y ≤ -x := neg_le_neg hxy
      have h1 := hmono_nonneg (neg_pos.mpr hy).le hle
      rw [mStatWeight_neg, mStatWeight_neg] at h1
      linarith

/-- Huber $m$-statistic weight function `(inner, outer) = (0, 2.5)`. -/
noncomputable def huberWeight (scale d : ℝ) : ℝ :=
  mStatWeight 0 (5 / 2) scale d

/-- Definitional equality for `huberWeight`. -/
theorem huberWeight_def (scale d : ℝ) :
    huberWeight scale d = mStatWeight 0 (5 / 2) scale d :=
  rfl

/-- Uniform unit bound for `huberWeight`. -/
theorem huberWeight_abs_le_one (scale d : ℝ) : |huberWeight scale d| ≤ 1 :=
  mStatWeight_abs_le_one 0 (5 / 2) scale d

/-- Monotonicity of `huberWeight scale` for `0 < scale`. -/
theorem huberWeight_monotone {scale : ℝ} (hscale : 0 < scale) :
    Monotone (huberWeight scale) :=
  mStatWeight_monotone le_rfl (by norm_num) hscale

/-- Rosenbaum InnerTrim $m$-statistic weight function `(inner, outer) = (0.5, 2.5)`. -/
noncomputable def innerTrimWeight (scale d : ℝ) : ℝ :=
  mStatWeight (1 / 2) (5 / 2) scale d

/-- Definitional equality for `innerTrimWeight`. -/
theorem innerTrimWeight_def (scale d : ℝ) :
    innerTrimWeight scale d = mStatWeight (1 / 2) (5 / 2) scale d :=
  rfl

/-- Uniform unit bound for `innerTrimWeight`. -/
theorem innerTrimWeight_abs_le_one (scale d : ℝ) : |innerTrimWeight scale d| ≤ 1 :=
  mStatWeight_abs_le_one (1 / 2) (5 / 2) scale d

/-- Monotonicity of `innerTrimWeight scale` for `0 < scale`. -/
theorem innerTrimWeight_monotone {scale : ℝ} (hscale : 0 < scale) :
    Monotone (innerTrimWeight scale) :=
  mStatWeight_monotone (by norm_num) (by norm_num) hscale

end MStatWeight

end

end Papers.arxiv_2606_04416
