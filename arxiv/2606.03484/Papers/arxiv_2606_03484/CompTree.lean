module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Basic
public import Papers.arxiv_2606_03484.ProofSearch
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computation Trees, Line-Like / End-Active Structure, and Slice Preservation

This module formalizes computation trees of the linearized Gödel–Löb proof-search algorithm
`prove`, the globally fresh rooted computation tree constructor `computationTree` from an initial
input $\vdash x : \varphi$, line-like and end-active structural invariants across every node and
branch, and subtree monotonicity and interior-slice preservation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.CompRuleStep`,
  `Papers.arxiv_2606_03484.CompTreeNode`, and
  `Papers.arxiv_2606_03484.ComputationTree`: computation trees $(\mathcal{V}, \mathcal{E}, L)$
  whose nodes carry rule annotations in $(\mathsf{CSGL} \setminus \{\Box\mathsf{R}\}) \cup
  \{\Box_{\mathsf{DB}}\}$ and Boolean labels matching `prove`.
- `Papers.arxiv_2606_03484.computationTree`: explicit rooted computation tree $\mathcal{T}(x :
  \varphi)$ built with globally fresh labels across distinct $\Box_{\mathsf{DB}}$ branches.
- `Papers.arxiv_2606_03484.ComputationTree.IsLineLike`,
  `Papers.arxiv_2606_03484.ComputationTree.IsEndActive`,
  `Papers.arxiv_2606_03484.ComputationTree.IsGloballyFresh`,
  `Papers.arxiv_2606_03484.computationTree_isLineLike`,
  `Papers.arxiv_2606_03484.computationTree_isEndActive`, and
  `Papers.arxiv_2606_03484.computationTree_isGloballyFresh`: structural line-like, end-active,
  and sibling global-freshness predicates and theorems for `computationTree x φ`, together with
  subtree monotonicity (`CompTreeNode.IsValid.rel_ant_con_subset`) and $\Box_{\mathsf{DB}}$
  interior-slice preservation (`CompTreeNode.slice_eq_of_boxDB_subtree`).

## Source correspondence

- `sec-proof-search.tex`: `ComputationTree`, `ComputationTree.IsLineLike`,
  `ComputationTree.IsEndActive`, `ComputationTree.IsGloballyFresh`,
  `CompTreeNode.IsValid.rel_ant_con_subset`, and `CompTreeNode.slice_eq_of_boxDB_subtree`.
- `sec-appendix.tex`: `CompTreeNode` and `computationTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

universe u v

section ComputationTreeStructure

/-- Annotated rule step recorded at a node of a computation tree, in
$(\mathsf{CSGL} \setminus \{\Box\mathsf{R}\}) \cup \{\Box_{\mathsf{DB}}\}$. -/
inductive CompRuleStep (Atm : Type u) (Lab : Type v) : Type (max u v)
  | haltInit
  | haltStable
  | impL (x : Lab) (φ ψ : Formula Atm)
  | impR (x : Lab) (φ ψ : Formula Atm)
  | box4L (x y : Lab) (φ : Formula Atm)
  | boxDB (targets : List (Lab × Formula Atm × Lab))

/-- Soundness of a `CompRuleStep` application at conclusion `S` producing `children`. -/
@[expose] def CompRuleStep.Matches {Atm : Type u} {Lab : Type v}
    (S : TreeSequent Atm Lab) (children : List (TreeSequent Atm Lab)) :
    CompRuleStep Atm Lab → Prop
  | .haltInit => S.IsInitial ∧ children = []
  | .haltStable => S.IsStable ∧ children = []
  | .impL x φ ψ => ¬ S.IsInitial ∧ ¬ S.IsStable ∧ ∃ hmem : (x, φ.imp ψ) ∈ S.ant,
      (x, ψ) ∉ S.ant ∧ (x, φ) ∉ S.con ∧
      children = [S.insertAnt x (S.mem_labels_of_mem_ant hmem) ψ,
        S.insertCon x (S.mem_labels_of_mem_ant hmem) φ]
  | .impR x φ ψ => ¬ S.IsInitial ∧ ¬ S.IsStable ∧ ∃ hmem : (x, φ.imp ψ) ∈ S.con,
      ((x, φ) ∉ S.ant ∨ (x, ψ) ∉ S.con) ∧
      children = [(S.insertAnt x (S.mem_labels_of_mem_con hmem) φ).insertCon x
        (by rw [TreeSequent.labels_insertAnt]; exact S.mem_labels_of_mem_con hmem) ψ]
  | .box4L x y φ => ¬ S.IsInitial ∧ ¬ S.IsStable ∧ ∃ hant : (x, φ.box) ∈ S.ant,
      ∃ hrel : (x, y) ∈ S.rel, ((y, φ.box) ∉ S.ant ∨ (y, φ) ∉ S.ant) ∧
      children = [(S.insertAnt y (S.snd_mem_labels_of_mem_rel hrel) φ.box).insertAnt y
        (by rw [TreeSequent.labels_insertAnt]; exact S.snd_mem_labels_of_mem_rel hrel) φ]
  | .boxDB targets => S.IsSaturated ∧ ¬ S.IsStable ∧
      (targets.map fun t ↦ (t.1, t.2.1)).Nodup ∧ (targets.map fun t ↦ t.2.2).Nodup ∧
      (∀ t ∈ targets, S.IsLeaf t.1 ∧ (t.1, t.2.1.box) ∈ S.con ∧ t.2.2 ∉ S.labels) ∧
      (∀ (x : Lab) (φ : Formula Atm),
        S.IsLeaf x → (x, φ.box) ∈ S.con → ∃ y, (x, φ, y) ∈ targets) ∧
      ∃ heq : children.length = targets.length, ∀ i (hi : i < targets.length),
        let t := targets[i]'hi
        ∃ (hx : t.1 ∈ S.labels) (hy : t.2.2 ∉ S.labels),
          children[i]'(heq ▸ hi) = S.extendBoxDB t.1 t.2.2 hx hy t.2.1

@[simp] theorem CompRuleStep.matches_haltInit_iff {Atm : Type u} {Lab : Type v}
    {S : TreeSequent Atm Lab} {children : List (TreeSequent Atm Lab)} :
    CompRuleStep.Matches S children .haltInit ↔ S.IsInitial ∧ children = [] := Iff.rfl

@[simp] theorem CompRuleStep.matches_haltStable_iff {Atm : Type u} {Lab : Type v}
    {S : TreeSequent Atm Lab} {children : List (TreeSequent Atm Lab)} :
    CompRuleStep.Matches S children .haltStable ↔ S.IsStable ∧ children = [] := Iff.rfl

/-- Inductive computation tree node produced by running `prove` root-first, storing the tree
sequent, annotated rule step, Boolean evaluation, and child subtrees. -/
inductive CompTreeNode (Atm : Type u) (Lab : Type v) : Type (max u v)
  | node (seq : TreeSequent Atm Lab) (step : CompRuleStep Atm Lab) (val : Bool)
      (children : List (CompTreeNode Atm Lab)) : CompTreeNode Atm Lab

namespace CompTreeNode

variable {Atm : Type u} {Lab : Type v}

/-- Sequent at the root of a computation tree node. -/
@[expose] def seq : CompTreeNode Atm Lab → TreeSequent Atm Lab
  | .node S _ _ _ => S

/-- Rule step at the root of a computation tree node. -/
@[expose] def step : CompTreeNode Atm Lab → CompRuleStep Atm Lab
  | .node _ r _ _ => r

/-- Boolean valuation at the root of a computation tree node. -/
@[expose] def val : CompTreeNode Atm Lab → Bool
  | .node _ _ b _ => b

/-- Direct child subtrees of a computation tree node. -/
@[expose] def children : CompTreeNode Atm Lab → List (CompTreeNode Atm Lab)
  | .node _ _ _ cs => cs

/-- List of all node sequents occurring in `t` (pre-order). -/
@[expose] def toList : CompTreeNode Atm Lab → List (TreeSequent Atm Lab)
  | .node S _ _ cs => S :: cs.flatMap toList

/-- Subtree membership relation for computation tree nodes. -/
inductive Subtree : CompTreeNode Atm Lab → CompTreeNode Atm Lab → Prop
  | refl (t : CompTreeNode Atm Lab) : Subtree t t
  | child {t₁ c : CompTreeNode Atm Lab} {S step b cs}
      (hc : c ∈ cs) (hs : Subtree t₁ c) : Subtree t₁ (.node S step b cs)

/-- Branch paths of computation tree nodes from `t` down to `u` (length ≥ 1; number of rule
applications along the path is `p.length - 1`). -/
inductive PathFrom : CompTreeNode Atm Lab →
    CompTreeNode Atm Lab → List (CompTreeNode Atm Lab) → Prop
  | nil (t : CompTreeNode Atm Lab) : PathFrom t t [t]
  | step {S step b cs c u p} (hc : c ∈ cs) (hp : PathFrom c u p) :
      PathFrom (.node S step b cs) u (.node S step b cs :: p)

theorem PathFrom.head_eq {t u : CompTreeNode Atm Lab} {p : List (CompTreeNode Atm Lab)}
    (hp : PathFrom t u p) : p.head? = some t := by
  cases hp <;> rfl

theorem PathFrom.ne_nil {t u : CompTreeNode Atm Lab} {p : List (CompTreeNode Atm Lab)}
    (hp : PathFrom t u p) : p ≠ [] := by
  cases hp <;> simp

theorem PathFrom.getLast_eq {t u : CompTreeNode Atm Lab} {p : List (CompTreeNode Atm Lab)}
    (hp : PathFrom t u p) : p.getLast? = some u := by
  induction hp with
  | nil _ => rfl
  | step hc hp ih => rw [List.getLast?_cons_of_ne_nil hp.ne_nil, ih]

theorem PathFrom.subtree_of_mem {t u : CompTreeNode Atm Lab} {p : List (CompTreeNode Atm Lab)}
    (hp : PathFrom t u p) {w : CompTreeNode Atm Lab} (hw : w ∈ p) : Subtree w t := by
  induction hp with
  | nil => rw [List.mem_singleton.mp hw]; exact .refl _
  | step hc hp ih =>
      rcases List.mem_cons.mp hw with rfl | htl
      · exact .refl _
      · exact .child hc (ih htl)

theorem PathFrom.subtree {t u : CompTreeNode Atm Lab} {p : List (CompTreeNode Atm Lab)}
    (hp : PathFrom t u p) : Subtree u t := by
  induction hp with
  | nil => exact .refl _
  | step hc _ ih => exact .child hc ih

theorem mem_toList_iff_exists_subtree {S : TreeSequent Atm Lab}
    (t : CompTreeNode Atm Lab) :
    S ∈ t.toList ↔ ∃ u : CompTreeNode Atm Lab, Subtree u t ∧ u.seq = S := by
  cases t with
  | node S₀ step b cs =>
      simp only [toList, List.mem_cons, List.mem_flatMap]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨c, hc, hmem⟩)
        · exact ⟨_, .refl _, rfl⟩
        · have : c ∈ cs := hc
          obtain ⟨u, hu, rfl⟩ := (mem_toList_iff_exists_subtree c).mp hmem
          exact ⟨u, .child hc hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        cases hu with
        | refl => exact Or.inl rfl
        | child hc hs =>
            exact Or.inr ⟨_, hc, (mem_toList_iff_exists_subtree _).mpr ⟨u, hs, rfl⟩⟩
termination_by sizeOf t
decreasing_by
  · exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem hc) (by simp [CompTreeNode.node.sizeOf_spec])
  · exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem hc) (by simp [CompTreeNode.node.sizeOf_spec])

theorem Subtree.trans {t₁ t₂ t₃ : CompTreeNode Atm Lab}
    (h₁₂ : Subtree t₁ t₂) (h₂₃ : Subtree t₂ t₃) : Subtree t₁ t₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | child hc _ ih => exact .child hc ih

theorem PathFrom.exists_of_subtree {t u : CompTreeNode Atm Lab} (hs : Subtree u t) :
    ∃ p : List (CompTreeNode Atm Lab), PathFrom t u p := by
  induction hs with
  | refl => exact ⟨_, .nil _⟩
  | child hc _ ih => obtain ⟨p, hp⟩ := ih; exact ⟨_, .step hc hp⟩

/-- Local validity of every node in `t`: the rule matches child sequents and `val` matches the
Boolean rule semantics. -/
@[expose] def IsValid : CompTreeNode Atm Lab → Prop
  | .node S r b cs =>
      r.Matches S (cs.map seq) ∧
      (match r with
      | .haltInit => b = true
      | .haltStable => b = false
      | .impL _ _ _ => ∃ c₁ c₂, cs = [c₁, c₂] ∧ b = (c₁.val && c₂.val)
      | .impR _ _ _ => ∃ c, cs = [c] ∧ b = c.val
      | .box4L _ _ _ => ∃ c, cs = [c] ∧ b = c.val
      | .boxDB _ => b = cs.any fun c ↦ c.val) ∧
      (∀ c ∈ cs, c.IsValid)

theorem isValid_node_iff (S : TreeSequent Atm Lab) (r : CompRuleStep Atm Lab) (b : Bool)
    (cs : List (CompTreeNode Atm Lab)) :
    IsValid (.node S r b cs) ↔
      r.Matches S (cs.map seq) ∧
      (match r with
      | .haltInit => b = true
      | .haltStable => b = false
      | .impL _ _ _ => ∃ c₁ c₂, cs = [c₁, c₂] ∧ b = (c₁.val && c₂.val)
      | .impR _ _ _ => ∃ c, cs = [c] ∧ b = c.val
      | .box4L _ _ _ => ∃ c, cs = [c] ∧ b = c.val
      | .boxDB _ => b = cs.any fun c ↦ c.val) ∧
      (∀ c ∈ cs, c.IsValid) := by
  conv_lhs => unfold IsValid

theorem IsValid.subtree {t u : CompTreeNode Atm Lab} (ht : t.IsValid) (hu : Subtree u t) :
    u.IsValid := by
  induction hu with
  | refl => exact ht
  | child hc _ ih =>
      rw [isValid_node_iff] at ht
      exact ih (ht.2.2 _ hc)

theorem IsValid.size_lt_of_step {t : CompTreeNode Atm Lab} (ht : t.IsValid)
    {c : CompTreeNode Atm Lab} (hc : c ∈ t.children) : t.seq.size < c.seq.size := by
  classical
  cases t with
  | node S r b cs =>
      rw [isValid_node_iff] at ht
      obtain ⟨hm, -, -⟩ := ht
      change c ∈ cs at hc
      cases r with
      | haltInit => simp [CompRuleStep.Matches] at hm; simp [hm.2] at hc
      | haltStable => simp [CompRuleStep.Matches] at hm; simp [hm.2] at hc
      | impL x φ ψ =>
          obtain ⟨-, -, hmem, hψ, hφ, hcs⟩ := hm
          have hmem' : c.seq ∈ cs.map seq := List.mem_map_of_mem hc
          rw [hcs] at hmem'
          rcases List.mem_cons.mp hmem' with heq | htl
          · change S.size < c.seq.size
            rw [heq, TreeSequent.size_def, TreeSequent.size_def]
            simp only [TreeSequent.rel_insertAnt, TreeSequent.ant_insertAnt,
              TreeSequent.con_insertAnt]
            have hc1 : (insertForm x ψ S.ant).card = S.ant.card + 1 := by
              change (insert (x, ψ) S.ant).card = _
              exact Finset.card_insert_of_notMem hψ
            omega
          · change S.size < c.seq.size
            rw [List.mem_singleton.mp htl, TreeSequent.size_def, TreeSequent.size_def]
            simp only [TreeSequent.rel_insertCon, TreeSequent.ant_insertCon,
              TreeSequent.con_insertCon]
            have hc1 : (insertForm x φ S.con).card = S.con.card + 1 := by
              change (insert (x, φ) S.con).card = _
              exact Finset.card_insert_of_notMem hφ
            omega
      | impR x φ ψ =>
          obtain ⟨-, -, hmem, hcond, hcs⟩ := hm
          have hmem' : c.seq ∈ cs.map seq := List.mem_map_of_mem hc
          rw [hcs, List.mem_singleton] at hmem'
          change S.size < c.seq.size
          rw [hmem', TreeSequent.size_def, TreeSequent.size_def]
          simp only [TreeSequent.rel_insertCon, TreeSequent.ant_insertCon,
            TreeSequent.con_insertCon, TreeSequent.rel_insertAnt, TreeSequent.ant_insertAnt,
            TreeSequent.con_insertAnt]
          rcases hcond with hφ | hψ
          · have h1 : (insertForm x φ S.ant).card = S.ant.card + 1 := by
              change (insert (x, φ) S.ant).card = _; exact Finset.card_insert_of_notMem hφ
            have h2 := Finset.card_le_card (subset_insertForm x ψ S.con)
            omega
          · have h1 := Finset.card_le_card (subset_insertForm x φ S.ant)
            have h2 : (insertForm x ψ S.con).card = S.con.card + 1 := by
              change (insert (x, ψ) S.con).card = _; exact Finset.card_insert_of_notMem hψ
            omega
      | box4L x y φ =>
          obtain ⟨-, -, hant, hrel, hcond, hcs⟩ := hm
          have hmem' : c.seq ∈ cs.map seq := List.mem_map_of_mem hc
          rw [hcs, List.mem_singleton] at hmem'
          change S.size < c.seq.size
          rw [hmem', TreeSequent.size_def, TreeSequent.size_def]
          simp only [TreeSequent.rel_insertAnt, TreeSequent.ant_insertAnt,
            TreeSequent.con_insertAnt]
          rcases hcond with hbox | hφ
          · have h1 : (insertForm y φ.box S.ant).card = S.ant.card + 1 := by
              change (insert (y, φ.box) S.ant).card = _; exact Finset.card_insert_of_notMem hbox
            have h2 := Finset.card_le_card (subset_insertForm y φ (insertForm y φ.box S.ant))
            omega
          · by_cases hm₁ : (y, φ) ∈ insertForm y φ.box S.ant
            · rcases mem_insertForm_iff.mp hm₁ with heq | hS
              · have := congrArg Formula.symbolLength (Prod.mk.inj heq).2; simp at this
              · exact False.elim (hφ hS)
            · have h1 := Finset.card_le_card (subset_insertForm y φ.box S.ant)
              have h2 : (insertForm y φ (insertForm y φ.box S.ant)).card =
                  (insertForm y φ.box S.ant).card + 1 := by
                change (insert (y, φ) (insertForm y φ.box S.ant)).card = _
                exact Finset.card_insert_of_notMem hm₁
              omega
      | boxDB targets =>
          obtain ⟨-, -, -, -, -, -, heq, hidx⟩ := hm
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have hi' : i < targets.length := by rw [← heq, List.length_map]; exact hi
          obtain ⟨hx, hy, hci⟩ := hidx i hi'
          have hseq_eq : (cs[i]'hi).seq = (cs.map seq)[i]'(by simpa using hi) := by simp
          change S.size < (cs[i]'hi).seq.size
          rw [hseq_eq, hci, TreeSequent.size_extendBoxDB]; omega

/-- Global freshness across sibling branches: for any two distinct child subtrees of any
node `S`, any label occurring in both subtrees already occurs in `S.labels`. -/
@[expose] def IsGloballyFresh : CompTreeNode Atm Lab → Prop
  | .node S _ _ cs =>
      (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        ∀ u₁ u₂ : CompTreeNode Atm Lab,
          Subtree u₁ (cs[i]'hi) → Subtree u₂ (cs[j]'hj) →
          ∀ z : Lab, z ∈ u₁.seq.labels → z ∈ u₂.seq.labels → z ∈ S.labels) ∧
      (∀ c ∈ cs, c.IsGloballyFresh)

theorem isGloballyFresh_node_iff (S : TreeSequent Atm Lab) (r : CompRuleStep Atm Lab) (b : Bool)
    (cs : List (CompTreeNode Atm Lab)) :
    IsGloballyFresh (.node S r b cs) ↔
      (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        ∀ u₁ u₂ : CompTreeNode Atm Lab,
          Subtree u₁ (cs[i]'hi) → Subtree u₂ (cs[j]'hj) →
          ∀ z : Lab, z ∈ u₁.seq.labels → z ∈ u₂.seq.labels → z ∈ S.labels) ∧
      (∀ c ∈ cs, c.IsGloballyFresh) := by
  conv_lhs => unfold IsGloballyFresh

theorem IsGloballyFresh.subtree {t u : CompTreeNode Atm Lab} (ht : t.IsGloballyFresh)
    (hu : Subtree u t) : u.IsGloballyFresh := by
  induction hu with
  | refl => exact ht
  | child hc _ ih =>
      rw [isGloballyFresh_node_iff] at ht
      exact ih (ht.2 _ hc)

private lemma IsValid.step_rel_ant_con_subset {t c : CompTreeNode Atm Lab} (ht : t.IsValid)
    (hc : c ∈ t.children) :
    t.seq.rel ⊆ c.seq.rel ∧ t.seq.ant ⊆ c.seq.ant ∧ t.seq.con ⊆ c.seq.con ∧
      c.seq.root = t.seq.root := by
  cases t with
  | node S r b cs =>
      rw [isValid_node_iff] at ht
      obtain ⟨hm, -, -⟩ := ht
      have hc_mem : c.seq ∈ cs.map seq := List.mem_map_of_mem hc
      change S.rel ⊆ c.seq.rel ∧ S.ant ⊆ c.seq.ant ∧ S.con ⊆ c.seq.con ∧ c.seq.root = S.root
      cases r with
      | haltInit => simp [CompRuleStep.Matches] at hm; simp [hm.2] at hc_mem
      | haltStable => simp [CompRuleStep.Matches] at hm; simp [hm.2] at hc_mem
      | impL x φ ψ =>
          obtain ⟨-, -, _, -, -, hcs⟩ := hm
          rw [hcs] at hc_mem
          rcases List.mem_cons.mp hc_mem with heq | heq
          · rw [heq]; exact ⟨Finset.Subset.refl _, subset_insertForm _ _ _,
              Finset.Subset.refl _, TreeSequent.root_insertAnt _ _ _ _⟩
          · rw [List.mem_singleton.mp heq]; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _,
              subset_insertForm _ _ _, TreeSequent.root_insertCon _ _ _ _⟩
      | impR x φ ψ =>
          obtain ⟨-, -, _, -, hcs⟩ := hm
          rw [hcs, List.mem_singleton] at hc_mem; rw [hc_mem]
          exact ⟨Finset.Subset.refl _, subset_insertForm _ _ _, subset_insertForm _ _ _, by simp⟩
      | box4L x y φ =>
          obtain ⟨-, -, _, _, -, hcs⟩ := hm
          rw [hcs, List.mem_singleton] at hc_mem; rw [hc_mem]
          exact ⟨Finset.Subset.refl _, (subset_insertForm _ _ _).trans (subset_insertForm _ _ _),
            Finset.Subset.refl _, by simp⟩
      | boxDB targets =>
          obtain ⟨-, -, -, -, -, -, heq, hidx⟩ := hm
          change c ∈ cs at hc
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have hi' : i < targets.length := by rw [← heq, List.length_map]; exact hi
          obtain ⟨hx, hy, hci⟩ := hidx i hi'
          have hseq_eq : (cs[i]'hi).seq = (cs.map seq)[i]'(by simpa using hi) := by simp
          rw [hseq_eq, hci]
          exact ⟨subset_insertEdge _ _ _, subset_insertForm _ _ _, subset_insertForm _ _ _,
            TreeSequent.root_extendBoxDB _ _ _ _ _ _⟩

/-- Monotonicity of relational atoms, antecedents, and consequents, together with preservation of
the sequent root label, along subtrees of a valid computation tree node. -/
theorem IsValid.rel_ant_con_subset {t u : CompTreeNode Atm Lab} (ht : t.IsValid)
    (hu : Subtree u t) :
    t.seq.rel ⊆ u.seq.rel ∧ t.seq.ant ⊆ u.seq.ant ∧ t.seq.con ⊆ u.seq.con ∧
      u.seq.root = t.seq.root := by
  induction hu with
  | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, rfl⟩
  | @child c _ _ _ _ hc _ ih =>
      have hstep := ht.step_rel_ant_con_subset (c := c) hc
      have hih := ih (ht.subtree (.child hc (.refl _)))
      exact ⟨hstep.1.trans hih.1, hstep.2.1.trans hih.2.1, hstep.2.2.1.trans hih.2.2.1,
        hih.2.2.2.trans hstep.2.2.2⟩

/-- Every subtree of a valid computation tree node preserves the sequent root label. -/
theorem IsValid.root_eq {t u : CompTreeNode Atm Lab} (ht : t.IsValid) (hu : Subtree u t) :
    u.seq.root = t.seq.root :=
  (ht.rel_ant_con_subset hu).2.2.2

/-- Line-like condition on a `CompTreeNode`: every sequent in the subtree is a line sequent. -/
@[expose] def IsLineLike (t : CompTreeNode Atm Lab) : Prop :=
  ∀ u : CompTreeNode Atm Lab, Subtree u t → u.seq.IsLine

/-- End-active condition on a `CompTreeNode`: every rule application acts at a leaf label and
every initial halting node is leaf-initial. -/
@[expose] def IsEndActive (t : CompTreeNode Atm Lab) : Prop :=
  ∀ u : CompTreeNode Atm Lab, Subtree u t →
    match u.step with
    | .haltInit => u.seq.IsLeafInitial
    | .haltStable => True
    | .impL x _ _ => u.seq.IsLeaf x
    | .impR x _ _ => u.seq.IsLeaf x
    | .box4L _ y _ => u.seq.IsLeaf y
    | .boxDB targets => ∀ p ∈ targets, u.seq.IsLeaf p.1

private lemma step_slice_eq_of_not_isLeaf {S : TreeSequent Atm Lab} {r : CompRuleStep Atm Lab}
    {b : Bool} {cs : List (CompTreeNode Atm Lab)} {c : CompTreeNode Atm Lab} {z : Lab}
    (ht : (node S r b cs).IsValid) (hEA : (node S r b cs).IsEndActive) (hc : c ∈ cs)
    (hz : z ∈ S.labels) (hnl : ¬ S.IsLeaf z) :
    (∀ χ : Formula Atm, (z, χ) ∈ c.seq.ant ↔ (z, χ) ∈ S.ant) ∧
      (∀ χ : Formula Atm, (z, χ) ∈ c.seq.con ↔ (z, χ) ∈ S.con) := by
  rw [isValid_node_iff] at ht
  obtain ⟨hm, -, -⟩ := ht
  have hc_mem : c.seq ∈ cs.map seq := List.mem_map_of_mem hc
  have hrootEA := hEA (node S r b cs) (.refl _)
  cases r with
  | haltInit => simp [CompRuleStep.Matches] at hm; simp [hm.2] at hc_mem
  | haltStable => simp [CompRuleStep.Matches] at hm; simp [hm.2] at hc_mem
  | impL x φ ψ =>
      have hzx : z ≠ x := fun h ↦ hnl (h ▸ hrootEA)
      obtain ⟨-, -, _, -, -, hcs⟩ := hm
      rw [hcs] at hc_mem
      rcases List.mem_cons.mp hc_mem with heq | heq
      · exact ⟨fun χ ↦ by simp [heq, mem_insertForm_iff, hzx], fun χ ↦ by simp [heq]⟩
      · have heq' := List.mem_singleton.mp heq
        exact ⟨fun χ ↦ by simp [heq'], fun χ ↦ by simp [heq', mem_insertForm_iff, hzx]⟩
  | impR x φ ψ =>
      have hzx : z ≠ x := fun h ↦ hnl (h ▸ hrootEA)
      obtain ⟨-, -, _, -, hcs⟩ := hm
      rw [hcs, List.mem_singleton] at hc_mem
      exact ⟨fun χ ↦ by simp [hc_mem, mem_insertForm_iff, hzx],
        fun χ ↦ by simp [hc_mem, mem_insertForm_iff, hzx]⟩
  | box4L x y φ =>
      have hzy : z ≠ y := fun h ↦ hnl (h ▸ hrootEA)
      obtain ⟨-, -, _, _, -, hcs⟩ := hm
      rw [hcs, List.mem_singleton] at hc_mem
      exact ⟨fun χ ↦ by simp [hc_mem, mem_insertForm_iff, hzy], fun χ ↦ by simp [hc_mem]⟩
  | boxDB targets =>
      obtain ⟨-, -, -, -, -, -, heq, hidx⟩ := hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hi' : i < targets.length := by rw [← heq, List.length_map]; exact hi
      obtain ⟨hx, hy, hci⟩ := hidx i hi'
      have hseq_eq : (cs[i]'hi).seq = (cs.map seq)[i]'(by simpa using hi) := by simp
      have hceq := hseq_eq.trans hci
      have hzy : z ≠ (targets[i]'hi').2.2 := fun h ↦ hy (h ▸ hz)
      exact ⟨fun χ ↦ by simp [hceq, mem_insertForm_iff, hzy],
        fun χ ↦ by simp [hceq, mem_insertForm_iff, hzy]⟩

private lemma slice_eq_of_mem_rel_subtree {c u : CompTreeNode Atm Lab} {z w₀ : Lab}
    (hv : c.IsValid) (hEA : c.IsEndActive) (hzw : (z, w₀) ∈ c.seq.rel) (hu : Subtree u c) :
    ¬ u.seq.IsLeaf z ∧
      (∀ χ : Formula Atm, (z, χ) ∈ u.seq.ant ↔ (z, χ) ∈ c.seq.ant) ∧
      (∀ χ : Formula Atm, (z, χ) ∈ u.seq.con ↔ (z, χ) ∈ c.seq.con) := by
  induction hu with
  | refl => exact ⟨fun hl ↦ hl.2 w₀ hzw, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  | @child d S' r' b' cs' hd _ ih =>
      have hzw_d : (z, w₀) ∈ d.seq.rel := (hv.step_rel_ant_con_subset (c := d) hd).1 hzw
      have hstep := step_slice_eq_of_not_isLeaf hv hEA hd
        (S'.fst_mem_labels_of_mem_rel hzw) (fun hl ↦ hl.2 w₀ hzw)
      have hih := ih (hv.subtree (.child hd (.refl _)))
        (fun w hw ↦ hEA w (.child hd hw)) hzw_d
      exact ⟨hih.1, fun χ ↦ (hih.2.1 χ).trans (hstep.1 χ),
        fun χ ↦ (hih.2.2 χ).trans (hstep.2 χ)⟩

/-- Along any subtree of any child premise of a valid, end-active $\Box_{\mathsf{DB}}$ step on a
line sequent `S`, every label `z ∈ S.labels` is strictly non-leaf and retains the exact antecedent
and consequent formula slices it had in `S`. -/
theorem slice_eq_of_boxDB_subtree {S : TreeSequent Atm Lab}
    {targets : List (Lab × Formula Atm × Lab)} {b : Bool}
    {cs : List (CompTreeNode Atm Lab)} {c u : CompTreeNode Atm Lab} {z : Lab}
    (ht : (CompTreeNode.node S (.boxDB targets) b cs).IsValid) (hL : S.IsLine)
    (hEA : (CompTreeNode.node S (.boxDB targets) b cs).IsEndActive)
    (hc : c ∈ cs) (hu : Subtree u c) (hz : z ∈ S.labels) :
    ¬ u.seq.IsLeaf z ∧
      (∀ χ : Formula Atm, (z, χ) ∈ u.seq.ant ↔ (z, χ) ∈ S.ant) ∧
      (∀ χ : Formula Atm, (z, χ) ∈ u.seq.con ↔ (z, χ) ∈ S.con) := by
  have ht' := ht
  rw [isValid_node_iff] at ht'
  obtain ⟨⟨-, -, -, -, ht_prop, -, heq, hidx⟩, -, hcs_v⟩ := ht'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hi' : i < targets.length := by rw [← heq, List.length_map]; exact hi
  obtain ⟨hx, hy, hci⟩ := hidx i hi'
  have hseq_eq : (cs[i]'hi).seq = (cs.map seq)[i]'(by simpa using hi) := by simp
  have hceq := hseq_eq.trans hci
  have htmem := ht_prop (targets[i]'hi') (List.getElem_mem hi')
  have hzw : ∃ w₀, (z, w₀) ∈ (cs[i]'hi).seq.rel := by
    classical
    by_cases hzLeaf : S.IsLeaf z
    · have hzp : z = (targets[i]'hi').1 :=
        ((S.isLeaf_iff_eq_uniqueLeaf hL).mp hzLeaf).trans
          ((S.isLeaf_iff_eq_uniqueLeaf hL).mp htmem.1).symm
      exact ⟨(targets[i]'hi').2.2, hceq ▸ hzp ▸ mem_insertEdge_self _ _ _⟩
    · rw [TreeSequent.isLeaf_iff] at hzLeaf
      push Not at hzLeaf
      obtain ⟨w₀, hw₀⟩ := hzLeaf hz
      exact ⟨w₀, hceq ▸ subset_insertEdge _ _ _ hw₀⟩
  obtain ⟨w₀, hw₀⟩ := hzw
  have hc_mem : cs[i]'hi ∈ cs := List.getElem_mem hi
  have hc_res := slice_eq_of_mem_rel_subtree (hcs_v _ hc_mem)
    (fun w hw ↦ hEA w (.child hc_mem hw)) hw₀ hu
  have hzy : z ≠ (targets[i]'hi').2.2 := fun h ↦ hy (h ▸ hz)
  exact ⟨hc_res.1,
    fun χ ↦ (hc_res.2.1 χ).trans (by simp [hceq, mem_insertForm_iff, hzy]),
    fun χ ↦ (hc_res.2.2 χ).trans (by simp [hceq, mem_insertForm_iff, hzy])⟩

end CompTreeNode

/-- Abstract computation tree $(\mathcal{V}, \mathcal{E}, L)$ on tree sequents: a rooted finite
directed tree of tree sequents whose parent-child edges correspond to valid rule applications in
$(\mathsf{CSGL} \setminus \{\Box\mathsf{R}\}) \cup \{\Box_{\mathsf{DB}}\}$ and whose Boolean
label $L(S)$ equals $\mathsf{prove}(S)$. -/
structure ComputationTree (Atm : Type u) (Lab : Type v) where
  /-- Root node of the computation tree. -/
  tree : CompTreeNode Atm Lab
  /-- Valid computation-tree invariant: local rule and Boolean semantics match everywhere. -/
  valid : tree.IsValid
  /-- Boolean valuation agreement with `prove` across every node in the tree. -/
  label_eq_prove : [Infinite Lab] → ∀ u, CompTreeNode.Subtree u tree → u.val = prove u.seq

namespace ComputationTree

variable {Atm : Type u} {Lab : Type v}

/-- Vertex set $\mathcal{V}$ of a computation tree as a `Finset` of tree sequents. -/
noncomputable def vertices (ct : ComputationTree Atm Lab) : Finset (TreeSequent Atm Lab) := by
  classical exact ct.tree.toList.toFinset

@[simp, grind =] theorem mem_vertices_iff {ct : ComputationTree Atm Lab}
    {S : TreeSequent Atm Lab} :
    S ∈ ct.vertices ↔ ∃ u : CompTreeNode Atm Lab, CompTreeNode.Subtree u ct.tree ∧ u.seq = S := by
  classical
  change S ∈ ct.tree.toList.toFinset ↔ _
  rw [List.mem_toFinset, CompTreeNode.mem_toList_iff_exists_subtree]

/-- Line-like predicate on a `ComputationTree`. -/
@[expose] def IsLineLike (ct : ComputationTree Atm Lab) : Prop := ct.tree.IsLineLike

/-- End-active predicate on a `ComputationTree`. -/
@[expose] def IsEndActive (ct : ComputationTree Atm Lab) : Prop := ct.tree.IsEndActive

/-- Global-freshness predicate on a `ComputationTree`. -/
@[expose] def IsGloballyFresh (ct : ComputationTree Atm Lab) : Prop := ct.tree.IsGloballyFresh

lemma isLineLike_def (ct : ComputationTree Atm Lab) : ct.IsLineLike = ct.tree.IsLineLike := rfl
lemma isEndActive_def (ct : ComputationTree Atm Lab) : ct.IsEndActive = ct.tree.IsEndActive := rfl
lemma isGloballyFresh_def (ct : ComputationTree Atm Lab) :
    ct.IsGloballyFresh = ct.tree.IsGloballyFresh := by rfl

end ComputationTree

end ComputationTreeStructure

section BuildCompTree

open TreeSequent

private noncomputable def assignFreshList {Lab : Type v} [Infinite Lab] {α : Type*} :
    List α → Finset Lab → List (α × Lab) × Finset Lab
  | [], avoid => ([], avoid)
  | a :: as, avoid => by
      classical
      let y := (Infinite.exists_notMem_finset avoid).choose
      let r := assignFreshList as (insert y avoid)
      exact ((a, y) :: r.1, r.2)

private lemma assignFreshList_mem {Lab : Type v} [Infinite Lab] {α : Type*} :
    ∀ (as : List α) (avoid : Finset Lab) {a : α} {y : Lab},
      (a, y) ∈ (assignFreshList as avoid).1 → a ∈ as ∧ y ∉ avoid
  | [], _, _, _, h => by simp [assignFreshList] at h
  | b :: bs, avoid, a, y, h => by
      classical
      let z := (Infinite.exists_notMem_finset avoid).choose
      have hz : z ∉ avoid := (Infinite.exists_notMem_finset avoid).choose_spec
      change (a, y) ∈ (b, z) :: (assignFreshList bs (insert z avoid)).1 at h
      rcases List.mem_cons.mp h with heq | htl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨List.mem_cons_self, hz⟩
      · obtain ⟨hmem, hy⟩ := assignFreshList_mem bs (insert z avoid) htl
        exact ⟨List.mem_cons_of_mem _ hmem, fun hya ↦ hy (Finset.mem_insert_of_mem hya)⟩

private lemma assignFreshList_complete {Lab : Type v} [Infinite Lab] {α : Type*} :
    ∀ (as : List α) (avoid : Finset Lab) {a : α},
      a ∈ as → ∃ y : Lab, (a, y) ∈ (assignFreshList as avoid).1
  | [], _, _, h => by simp at h
  | b :: bs, avoid, a, h => by
      classical
      let z := (Infinite.exists_notMem_finset avoid).choose
      change ∃ y, (a, y) ∈ (b, z) :: (assignFreshList bs (insert z avoid)).1
      rcases List.mem_cons.mp h with rfl | htl
      · exact ⟨z, List.mem_cons_self⟩
      · obtain ⟨y, hy⟩ := assignFreshList_complete bs (insert z avoid) htl
        exact ⟨y, List.mem_cons_of_mem _ hy⟩

private lemma assignFreshList_nodup {Lab : Type v} [Infinite Lab] {α : Type*} :
    ∀ (as : List α) (avoid : Finset Lab),
      ((assignFreshList as avoid).1.map Prod.snd).Nodup ∧
        avoid ⊆ (assignFreshList as avoid).2 ∧
        (∀ p ∈ (assignFreshList as avoid).1, p.2 ∈ (assignFreshList as avoid).2)
  | [], avoid => ⟨List.nodup_nil, Finset.Subset.refl _, fun _ h ↦ by simp [assignFreshList] at h⟩
  | a :: as, avoid => by
      classical
      let y := (Infinite.exists_notMem_finset avoid).choose
      have ih := assignFreshList_nodup as (insert y avoid)
      change (y :: (assignFreshList as (insert y avoid)).1.map Prod.snd).Nodup ∧
        avoid ⊆ (assignFreshList as (insert y avoid)).2 ∧
        ∀ p ∈ (a, y) :: (assignFreshList as (insert y avoid)).1,
          p.2 ∈ (assignFreshList as (insert y avoid)).2
      refine ⟨List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih.1⟩,
        (Finset.subset_insert y avoid).trans ih.2.1, fun p hp ↦ ?_⟩
      · obtain ⟨q, hq, hqy⟩ := List.mem_map.mp hmem
        exact (assignFreshList_mem as (insert y avoid) hq).2 (hqy ▸ Finset.mem_insert_self y avoid)
      · rcases List.mem_cons.mp hp with rfl | htl
        · exact ih.2.1 (Finset.mem_insert_self y avoid)
        · exact ih.2.2 p htl

private lemma assignFreshList_fst_eq {Lab : Type v} [Infinite Lab] {α : Type*} :
    ∀ (as : List α) (avoid : Finset Lab), (assignFreshList as avoid).1.map Prod.fst = as
  | [], _ => rfl
  | a :: as, avoid => by
      classical
      change a :: (assignFreshList as _).1.map Prod.fst = a :: as
      rw [assignFreshList_fst_eq]

private structure CompBuildOut {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (S : TreeSequent Atm Lab) (avoid : Finset Lab) where
  node : CompTreeNode Atm Lab
  avoidOut : Finset Lab
  avoid_subset : avoid ⊆ avoidOut
  isValid : node.IsValid
  seq_eq : node.seq = S
  val_eq : ∀ u, CompTreeNode.Subtree u node → u.val = prove u.seq
  lineLike : S.IsLine → node.IsLineLike
  endActive : S.IsInteriorSaturated → node.IsEndActive
  seqSub : ∀ u, CompTreeNode.Subtree u node → u.seq.seqSubformulas = S.seqSubformulas
  antRelMono : ∀ u, CompTreeNode.Subtree u node → S.rel ⊆ u.seq.rel ∧ S.ant ⊆ u.seq.ant
  globallyFresh : node.IsGloballyFresh
  labels_bound : ∀ u, CompTreeNode.Subtree u node →
    ∀ z ∈ u.seq.labels, z ∈ S.labels ∨ (z ∈ avoidOut ∧ z ∉ avoid)

private lemma CompBuildOut.labels_subset_avoidOut {Atm : Type u} {Lab : Type v} [Infinite Lab]
    {S : TreeSequent Atm Lab} {avoid : Finset Lab} (r : CompBuildOut S avoid)
    (havoid : S.labels ⊆ avoid) {u : CompTreeNode Atm Lab} (hu : CompTreeNode.Subtree u r.node)
    {z : Lab} (hz : z ∈ u.seq.labels) : z ∈ r.avoidOut :=
  (r.labels_bound u hu z hz).elim (fun hzS ↦ r.avoid_subset (havoid hzS)) And.left

private structure BoxDBChildrenOut {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (S : TreeSequent Atm Lab) (items : List (Lab × Formula Atm × Lab)) (avoid : Finset Lab) where
  children : List (CompTreeNode Atm Lab)
  avoidOut : Finset Lab
  avoid_subset : avoid ⊆ avoidOut
  length_eq : children.length = items.length
  seq_at : ∀ i (hi : i < items.length),
    let t := items[i]'hi
    ∃ (hx : t.1 ∈ S.labels) (hy : t.2.2 ∉ S.labels),
      (children[i]'(length_eq ▸ hi)).seq = S.extendBoxDB t.1 t.2.2 hx hy t.2.1
  all_valid : ∀ c ∈ children, c.IsValid
  all_val_eq : ∀ c ∈ children, ∀ u, CompTreeNode.Subtree u c → u.val = prove u.seq
  all_lineLike : S.IsLine → ∀ c ∈ children, c.IsLineLike
  all_endActive : S.IsSaturated → ∀ c ∈ children, c.IsEndActive
  all_seqSub : ∀ c ∈ children, ∀ u, CompTreeNode.Subtree u c →
    u.seq.seqSubformulas = S.seqSubformulas
  all_antRelMono : ∀ c ∈ children, ∀ u, CompTreeNode.Subtree u c →
    S.rel ⊆ u.seq.rel ∧ S.ant ⊆ u.seq.ant
  all_globallyFresh : ∀ c ∈ children, c.IsGloballyFresh
  all_labels_bound : ∀ (i : ℕ) (hi : i < items.length) (u : CompTreeNode Atm Lab),
    CompTreeNode.Subtree u (children[i]'(length_eq ▸ hi)) →
    ∀ z ∈ u.seq.labels, z = (items[i]'hi).2.2 ∨ z ∈ S.labels ∨ (z ∈ avoidOut ∧ z ∉ avoid)
  sibling_fresh : (items.map fun t ↦ t.2.2).Nodup →
    ∀ (i j : ℕ) (hi : i < children.length) (hj : j < children.length), i ≠ j →
      ∀ u₁ u₂ : CompTreeNode Atm Lab,
        CompTreeNode.Subtree u₁ (children[i]'hi) →
        CompTreeNode.Subtree u₂ (children[j]'hj) →
        ∀ z : Lab, z ∈ u₁.seq.labels → z ∈ u₂.seq.labels → z ∈ S.labels

private noncomputable def buildBoxDBChildren {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (S : TreeSequent Atm Lab)
    (hrec : ∀ (x y : Lab) (φ : Formula Atm) (hxLeaf : S.IsLeaf x) (_hcon : (x, φ.box) ∈ S.con)
      (hy : y ∉ S.labels) (avoid' : Finset Lab),
      (S.extendBoxDB x y hxLeaf.1 hy φ).labels ⊆ avoid' →
      CompBuildOut (S.extendBoxDB x y hxLeaf.1 hy φ) avoid') :
    ∀ (items : List (Lab × Formula Atm × Lab)) (avoid : Finset Lab),
      (∀ t ∈ items, S.IsLeaf t.1 ∧ (t.1, t.2.1.box) ∈ S.con ∧ t.2.2 ∉ S.labels ∧ t.2.2 ∈ avoid) →
      S.labels ⊆ avoid →
      BoxDBChildrenOut S items avoid
  | [], avoid, _, _ =>
      { children := [], avoidOut := avoid, avoid_subset := Finset.Subset.refl _, length_eq := rfl,
        seq_at := fun _ hi ↦ by simp at hi, all_valid := fun _ h ↦ by simp at h,
        all_val_eq := fun _ h ↦ by simp at h, all_lineLike := fun _ _ h ↦ by simp at h,
        all_endActive := fun _ _ h ↦ by simp at h, all_seqSub := fun _ h ↦ by simp at h,
        all_antRelMono := fun _ h ↦ by simp at h, all_globallyFresh := fun _ h ↦ by simp at h,
        all_labels_bound := fun _ hi ↦ by simp at hi,
        sibling_fresh := fun _ _ _ hi ↦ by simp at hi }
  | (x, φ, y) :: rest, avoid, hp, hS => by
      classical
      obtain ⟨hxLeaf, hcon, hy_notS, hy_avoid⟩ := hp _ List.mem_cons_self
      have hsub : (S.extendBoxDB x y hxLeaf.1 hy_notS φ).labels ⊆ avoid := fun z hz ↦ by
        rcases (S.mem_labels_extendBoxDB_iff x y hxLeaf.1 hy_notS φ).mp hz with rfl | hzS
        · exact hy_avoid
        · exact hS hzS
      let r₁ := hrec x y φ hxLeaf hcon hy_notS avoid hsub
      have hrest_p : ∀ t ∈ rest,
          S.IsLeaf t.1 ∧ (t.1, t.2.1.box) ∈ S.con ∧ t.2.2 ∉ S.labels ∧ t.2.2 ∈ r₁.avoidOut :=
        fun t ht ↦ by
          obtain ⟨ht1, ht2, ht3, ht4⟩ := hp t (List.mem_cons_of_mem _ ht)
          exact ⟨ht1, ht2, ht3, r₁.avoid_subset ht4⟩
      let r₂ := buildBoxDBChildren S hrec rest r₁.avoidOut hrest_p (hS.trans r₁.avoid_subset)
      exact
        { children := r₁.node :: r₂.children
          avoidOut := r₂.avoidOut
          avoid_subset := r₁.avoid_subset.trans r₂.avoid_subset
          length_eq := by simp [r₂.length_eq]
          seq_at := fun i hi ↦ by
            cases i with
            | zero => exact ⟨hxLeaf.1, hy_notS, r₁.seq_eq⟩
            | succ j => exact r₂.seq_at j (Nat.succ_lt_succ_iff.mp hi)
          all_valid := fun c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact r₁.isValid
            · exact r₂.all_valid c hc'
          all_val_eq := fun c hc u hu ↦ by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact r₁.val_eq u hu
            · exact r₂.all_val_eq c hc' u hu
          all_lineLike := fun hL c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | htl
            · exact r₁.lineLike (hL.extendBoxDB hxLeaf hy_notS φ)
            · exact r₂.all_lineLike hL c htl
          all_endActive := fun hSat c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | htl
            · exact r₁.endActive (hSat.isInteriorSaturated_extendBoxDB hxLeaf hy_notS φ)
            · exact r₂.all_endActive hSat c htl
          all_seqSub := fun c hc u hu ↦ by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact (r₁.seqSub u hu).trans (S.seqSubformulas_extendBoxDB_eq hxLeaf.1 hy_notS hcon)
            · exact r₂.all_seqSub c hc' u hu
          all_antRelMono := fun c hc u hu ↦ by
            rcases List.mem_cons.mp hc with rfl | hc'
            · obtain ⟨hr, ha⟩ := r₁.antRelMono u hu
              exact ⟨(subset_insertEdge x y S.rel).trans hr,
                (subset_insertForm y φ.box S.ant).trans ha⟩
            · exact r₂.all_antRelMono c hc' u hu
          all_globallyFresh := fun c hc ↦
            (List.mem_cons.mp hc).elim (· ▸ r₁.globallyFresh) (r₂.all_globallyFresh c)
          all_labels_bound := fun i hi u hu z hz ↦ by
            cases i with
            | zero =>
                rcases r₁.labels_bound u hu z hz with hz_ext | ⟨hz_out, hz_nav⟩
                · exact ((S.mem_labels_extendBoxDB_iff x y hxLeaf.1 hy_notS φ).mp hz_ext).imp
                    id Or.inl
                · exact Or.inr (Or.inr ⟨r₂.avoid_subset hz_out, hz_nav⟩)
            | succ j =>
                exact (r₂.all_labels_bound j (Nat.succ_lt_succ_iff.mp hi) u hu z hz).imp_right
                  fun h ↦ h.imp_right fun ⟨hz_out, hz_n₁⟩ ↦
                    ⟨hz_out, fun ha ↦ hz_n₁ (r₁.avoid_subset ha)⟩
          sibling_fresh := fun hnd ↦ by
            obtain ⟨hy_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
            have hhead_rest : ∀ (k : ℕ) (hk : k < r₂.children.length)
                (u₀ u' : CompTreeNode Atm Lab),
                CompTreeNode.Subtree u₀ r₁.node → CompTreeNode.Subtree u' (r₂.children[k]'hk) →
                ∀ z ∈ u₀.seq.labels, z ∈ u'.seq.labels → z ∈ S.labels := by
              intro k hk u₀ u' hu₀ hu' z hz₀ hz'
              have hk' : k < rest.length := r₂.length_eq ▸ hk
              have hz_r₁ : z ∈ r₁.avoidOut := r₁.labels_subset_avoidOut hsub hu₀ hz₀
              rcases r₂.all_labels_bound k hk' u' hu' z hz' with hzk | hzS | ⟨_, hz_nav₁⟩
              · have htk_mem : rest[k]'hk' ∈ rest := List.getElem_mem hk'
                have hzk_av : z ∈ avoid := hzk ▸ (hp _ (List.mem_cons_of_mem _ htk_mem)).2.2.2
                have hzy_ne : z ≠ y := fun hzy ↦
                  hy_not_rest (hzy ▸ hzk ▸ List.mem_map_of_mem (f := fun t ↦ t.2.2) htk_mem)
                rcases r₁.labels_bound u₀ hu₀ z hz₀ with hz_ext | ⟨_, hz_nav⟩
                · exact ((S.mem_labels_extendBoxDB_iff x y hxLeaf.1 hy_notS φ).mp hz_ext).elim
                    (False.elim ∘ hzy_ne) id
                · exact False.elim (hz_nav hzk_av)
              · exact hzS
              · exact False.elim (hz_nav₁ hz_r₁)
            intro i j hi hj hne u₁ u₂ hu₁ hu₂ z hz₁ hz₂
            match i, j with
            | 0, 0 => exact False.elim (hne rfl)
            | 0, k + 1 => exact hhead_rest k (Nat.succ_lt_succ_iff.mp hj) u₁ u₂ hu₁ hu₂ z hz₁ hz₂
            | k₁ + 1, 0 => exact hhead_rest k₁ (Nat.succ_lt_succ_iff.mp hi) u₂ u₁ hu₂ hu₁ z hz₂ hz₁
            | k₁ + 1, k₂ + 1 =>
                exact r₂.sibling_fresh hnd_rest k₁ k₂ (Nat.succ_lt_succ_iff.mp hi)
                  (Nat.succ_lt_succ_iff.mp hj) (fun h ↦ hne (congrArg Nat.succ h))
                  u₁ u₂ hu₁ hu₂ z hz₁ hz₂ }

/-- Well-founded constructor of the full computation tree for `S` with global fresh-label
tracking, returning a `CompBuildOut` bundling structural invariants and `prove` equivalence. -/
private noncomputable def buildCompTreeAux {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (S : TreeSequent Atm Lab) (avoid : Finset Lab) (havoid : S.labels ⊆ avoid) :
    CompBuildOut S avoid := by
  classical
  by_cases hInit : S.IsInitial
  · exact
      { node := .node S .haltInit true [], avoidOut := avoid,
        avoid_subset := Finset.Subset.refl _,
        isValid := (CompTreeNode.isValid_node_iff _ _ _ _).mpr
          ⟨⟨hInit, rfl⟩, rfl, fun _ h ↦ by simp at h⟩,
        seq_eq := rfl,
        val_eq := fun u hu ↦ by
          cases hu with | refl => exact (prove_of_isInitial hInit).symm | child hc => simp at hc,
        lineLike := fun hL u hu ↦ by cases hu with | refl => exact hL | child hc => simp at hc,
        endActive := fun hInt u hu ↦ by
          cases hu with
          | refl => exact hInt.isLeafInitial_of_isInitial hInit
          | child hc => simp at hc,
        seqSub := fun u hu ↦ by cases hu with | refl => rfl | child hc => simp at hc,
        antRelMono := fun u hu ↦ by
          cases hu with
          | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
          | child hc => simp at hc,
        globallyFresh := (CompTreeNode.isGloballyFresh_node_iff _ _ _ _).mpr
          ⟨fun _ _ hi ↦ by simp at hi, fun _ h ↦ by simp at h⟩,
        labels_bound := fun u hu z hz ↦ by
          cases hu with | refl => exact Or.inl hz | child hc => simp at hc }
  · by_cases hStab : S.IsStable
    · exact
        { node := .node S .haltStable false [], avoidOut := avoid,
          avoid_subset := Finset.Subset.refl _,
          isValid := (CompTreeNode.isValid_node_iff _ _ _ _).mpr
            ⟨⟨hStab, rfl⟩, rfl, fun _ h ↦ by simp at h⟩,
          seq_eq := rfl,
          val_eq := fun u hu ↦ by
            cases hu with | refl => exact (prove_of_isStable hStab).symm | child hc => simp at hc,
          lineLike := fun hL u hu ↦ by cases hu with | refl => exact hL | child hc => simp at hc,
          endActive := fun _ u hu ↦ by cases hu with | refl => trivial | child hc => simp at hc,
          seqSub := fun u hu ↦ by cases hu with | refl => rfl | child hc => simp at hc,
          antRelMono := fun u hu ↦ by
            cases hu with
            | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
            | child hc => simp at hc,
          globallyFresh := (CompTreeNode.isGloballyFresh_node_iff _ _ _ _).mpr
            ⟨fun _ _ hi ↦ by simp at hi, fun _ h ↦ by simp at h⟩,
          labels_bound := fun u hu z hz ↦ by
            cases hu with | refl => exact Or.inl hz | child hc => simp at hc }
    · by_cases hImpL : S.impLCandidates.Nonempty
      · let c := hImpL.choose
        obtain ⟨hmem, hψ, hφ⟩ := mem_impLCandidates_iff.mp hImpL.choose_spec
        let hx : c.1 ∈ S.labels := S.mem_labels_of_mem_ant hmem
        let S₁ := S.insertAnt c.1 hx c.2.2
        let S₂ := S.insertCon c.1 hx c.2.1
        have hsub₁ : S₁.labels ⊆ avoid := by rw [TreeSequent.labels_insertAnt]; exact havoid
        let r₁ := buildCompTreeAux S₁ avoid hsub₁
        have hsub₂ : S₂.labels ⊆ r₁.avoidOut := by
          rw [TreeSequent.labels_insertCon]; exact havoid.trans r₁.avoid_subset
        let r₂ := buildCompTreeAux S₂ r₁.avoidOut hsub₂
        have heval : EvalProve S (r₁.node.val && r₂.node.val) := by
          rw [r₁.val_eq r₁.node (.refl _), r₁.seq_eq, r₂.val_eq r₂.node (.refl _), r₂.seq_eq]
          exact .impL hInit hStab hmem hψ hφ (evalProve_prove S₁) (evalProve_prove S₂)
        have hseqSub₁ : S₁.seqSubformulas = S.seqSubformulas :=
          S.seqSubformulas_insertAnt_eq hx (mem_seqSubformulas_iff.mpr
            ⟨c.1, c.2.1.imp c.2.2, Or.inl hmem, Formula.right_mem_subformulas_imp _ _⟩)
        have hseqSub₂ : S₂.seqSubformulas = S.seqSubformulas :=
          S.seqSubformulas_insertCon_eq hx (mem_seqSubformulas_iff.mpr
            ⟨c.1, c.2.1.imp c.2.2, Or.inl hmem, Formula.left_mem_subformulas_imp _ _⟩)
        have himpL_fresh : ∀ u₁ u₂ : CompTreeNode Atm Lab,
            CompTreeNode.Subtree u₁ r₁.node → CompTreeNode.Subtree u₂ r₂.node →
            ∀ z : Lab, z ∈ u₁.seq.labels → z ∈ u₂.seq.labels → z ∈ S.labels := by
          intro u₁ u₂ hu₁ hu₂ z hz₁ hz₂
          have hz_r₁ : z ∈ r₁.avoidOut := r₁.labels_subset_avoidOut hsub₁ hu₁ hz₁
          rcases r₂.labels_bound u₂ hu₂ z hz₂ with hzS₂ | ⟨_, hz_nav⟩
          · rwa [TreeSequent.labels_insertCon] at hzS₂
          · exact False.elim (hz_nav hz_r₁)
        exact
          { node := .node S (.impL c.1 c.2.1 c.2.2) (r₁.node.val && r₂.node.val) [r₁.node, r₂.node]
            avoidOut := r₂.avoidOut
            avoid_subset := r₁.avoid_subset.trans r₂.avoid_subset
            isValid := by
              rw [CompTreeNode.isValid_node_iff]
              refine ⟨⟨hInit, hStab, hmem, hψ, hφ, by simp [r₁.seq_eq, r₂.seq_eq, S₁, S₂]⟩,
                ⟨r₁.node, r₂.node, rfl, rfl⟩, fun ch hch ↦ ?_⟩
              rcases List.mem_cons.mp hch with rfl | hc'
              · exact r₁.isValid
              · rw [List.mem_singleton.mp hc']; exact r₂.isValid
            seq_eq := rfl
            val_eq := fun u hu ↦ by
              cases hu with
              | refl => exact heval.eq_prove
              | child hc hs =>
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact r₁.val_eq u hs
                  · rw [List.mem_singleton.mp hc'] at hs; exact r₂.val_eq u hs
            lineLike := fun hL u hu ↦ by
              cases hu with
              | refl => exact hL
              | child hc hs =>
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact r₁.lineLike ((isLine_insertAnt_iff S c.1 hx c.2.2).mpr hL) u hs
                  · rw [List.mem_singleton.mp hc'] at hs
                    exact r₂.lineLike ((isLine_insertCon_iff S c.1 hx c.2.1).mpr hL) u hs
            endActive := fun hInt u hu ↦ by
              have hleaf := hInt.isLeaf_of_impL hmem hψ hφ
              cases hu with
              | refl => exact hleaf
              | child hc hs =>
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact r₁.endActive (hInt.insertAnt_of_isLeaf hleaf c.2.2) u hs
                  · rw [List.mem_singleton.mp hc'] at hs
                    exact r₂.endActive (hInt.insertCon_of_isLeaf hleaf c.2.1) u hs
            seqSub := fun u hu ↦ by
              cases hu with
              | refl => rfl
              | child hc hs =>
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · exact (r₁.seqSub u hs).trans hseqSub₁
                  · rw [List.mem_singleton.mp hc'] at hs; exact (r₂.seqSub u hs).trans hseqSub₂
            antRelMono := fun u hu ↦ by
              cases hu with
              | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
              | child hc hs =>
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · obtain ⟨hr, ha⟩ := r₁.antRelMono u hs
                    exact ⟨hr, (subset_insertForm c.1 c.2.2 S.ant).trans ha⟩
                  · rw [List.mem_singleton.mp hc'] at hs; exact r₂.antRelMono u hs
            globallyFresh := by
              rw [CompTreeNode.isGloballyFresh_node_iff]
              refine ⟨fun i j hi hj hne u₁ u₂ hu₁ hu₂ z hz₁ hz₂ ↦ ?_, fun ch hch ↦ ?_⟩
              · match i, j with
                | 0, 0 => exact False.elim (hne rfl)
                | 0, 1 => exact himpL_fresh u₁ u₂ hu₁ hu₂ z hz₁ hz₂
                | 1, 0 => exact himpL_fresh u₂ u₁ hu₂ hu₁ z hz₂ hz₁
                | 1, 1 => exact False.elim (hne rfl)
                | _ + 2, _ => nomatch hi
                | _, _ + 2 => nomatch hj
              · rcases List.mem_cons.mp hch with rfl | hc'
                · exact r₁.globallyFresh
                · rw [List.mem_singleton.mp hc']; exact r₂.globallyFresh
            labels_bound := fun u hu z hz ↦ by
              cases hu with
              | refl => exact Or.inl hz
              | child hc hs =>
                  rcases List.mem_cons.mp hc with rfl | hc'
                  · rcases r₁.labels_bound u hs z hz with hzS₁ | ⟨hzo, hzn⟩
                    · rw [TreeSequent.labels_insertAnt] at hzS₁; exact Or.inl hzS₁
                    · exact Or.inr ⟨r₂.avoid_subset hzo, hzn⟩
                  · rw [List.mem_singleton.mp hc'] at hs
                    rcases r₂.labels_bound u hs z hz with hzS₂ | ⟨hzo, hzn⟩
                    · rw [TreeSequent.labels_insertCon] at hzS₂; exact Or.inl hzS₂
                    · exact Or.inr ⟨hzo, fun ha ↦ hzn (r₁.avoid_subset ha)⟩ }
      · by_cases hImpR : S.impRCandidates.Nonempty
        · let c := hImpR.choose
          obtain ⟨hmem, hcond⟩ := mem_impRCandidates_iff.mp hImpR.choose_spec
          let hx : c.1 ∈ S.labels := S.mem_labels_of_mem_con hmem
          let S₁ := S.insertAnt c.1 hx c.2.1
          have hx₁ : c.1 ∈ S₁.labels := by rw [TreeSequent.labels_insertAnt]; exact hx
          let S' := S₁.insertCon c.1 hx₁ c.2.2
          have hsub' : S'.labels ⊆ avoid := by
            rw [TreeSequent.labels_insertCon, TreeSequent.labels_insertAnt]; exact havoid
          let r := buildCompTreeAux S' avoid hsub'
          have heval : EvalProve S r.node.val := by
            rw [r.val_eq r.node (.refl _), r.seq_eq]
            exact .impR hInit hStab hmem hcond (evalProve_prove S')
          have hseqSub₁ : S₁.seqSubformulas = S.seqSubformulas :=
            S.seqSubformulas_insertAnt_eq hx (mem_seqSubformulas_iff.mpr
              ⟨c.1, c.2.1.imp c.2.2, Or.inr hmem, Formula.left_mem_subformulas_imp _ _⟩)
          have hseqSub' : S'.seqSubformulas = S.seqSubformulas :=
            (S₁.seqSubformulas_insertCon_eq hx₁ (hseqSub₁.symm ▸ mem_seqSubformulas_iff.mpr
              ⟨c.1, c.2.1.imp c.2.2, Or.inr hmem, Formula.right_mem_subformulas_imp _ _⟩)).trans
              hseqSub₁
          exact
            { node := .node S (.impR c.1 c.2.1 c.2.2) r.node.val [r.node]
              avoidOut := r.avoidOut
              avoid_subset := r.avoid_subset
              isValid := by
                rw [CompTreeNode.isValid_node_iff]
                refine ⟨⟨hInit, hStab, hmem, hcond, by simp [r.seq_eq, S', S₁]⟩,
                  ⟨r.node, rfl, rfl⟩, fun ch hch ↦ ?_⟩
                rw [List.mem_singleton.mp hch]; exact r.isValid
              seq_eq := rfl
              val_eq := fun u hu ↦ by
                cases hu with
                | refl => exact heval.eq_prove
                | child hc hs => rw [List.mem_singleton.mp hc] at hs; exact r.val_eq u hs
              lineLike := fun hL u hu ↦ by
                cases hu with
                | refl => exact hL
                | child hc hs =>
                    rw [List.mem_singleton.mp hc] at hs
                    exact r.lineLike ((isLine_insertCon_iff S₁ c.1 hx₁ c.2.2).mpr
                      ((isLine_insertAnt_iff S c.1 hx c.2.1).mpr hL)) u hs
              endActive := fun hInt u hu ↦ by
                have hleaf := hInt.isLeaf_of_impR hmem hcond
                have hxLeaf₁ : S₁.IsLeaf c.1 := (isLeaf_insertAnt_iff S c.1 hx c.2.1).mpr hleaf
                cases hu with
                | refl => exact hleaf
                | child hc hs =>
                    rw [List.mem_singleton.mp hc] at hs
                    exact r.endActive ((hInt.insertAnt_of_isLeaf hleaf c.2.1).insertCon_of_isLeaf
                      hxLeaf₁ c.2.2) u hs
              seqSub := fun u hu ↦ by
                cases hu with
                | refl => rfl
                | child hc hs =>
                    rw [List.mem_singleton.mp hc] at hs; exact (r.seqSub u hs).trans hseqSub'
              antRelMono := fun u hu ↦ by
                cases hu with
                | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
                | child hc hs =>
                    rw [List.mem_singleton.mp hc] at hs
                    obtain ⟨hr, ha⟩ := r.antRelMono u hs
                    exact ⟨hr, (subset_insertForm c.1 c.2.1 S.ant).trans ha⟩
              globallyFresh := by
                rw [CompTreeNode.isGloballyFresh_node_iff]
                refine ⟨fun i j hi hj hne ↦ ?_, fun ch hch ↦ ?_⟩
                · match i, j with
                  | 0, 0 => exact False.elim (hne rfl)
                  | _ + 1, _ => nomatch hi
                  | _, _ + 1 => nomatch hj
                · rw [List.mem_singleton.mp hch]; exact r.globallyFresh
              labels_bound := fun u hu z hz ↦ by
                cases hu with
                | refl => exact Or.inl hz
                | child hc hs =>
                    rw [List.mem_singleton.mp hc] at hs
                    rcases r.labels_bound u hs z hz with hzS' | hnew
                    · rw [TreeSequent.labels_insertCon, TreeSequent.labels_insertAnt] at hzS'
                      exact Or.inl hzS'
                    · exact Or.inr hnew }
        · by_cases hBox4L : S.box4LCandidates.Nonempty
          · let c := hBox4L.choose
            obtain ⟨hant, hrel, hcond⟩ := mem_box4LCandidates_iff.mp hBox4L.choose_spec
            let hy : c.2.1 ∈ S.labels := S.snd_mem_labels_of_mem_rel hrel
            let S₁ := S.insertAnt c.2.1 hy c.2.2.box
            have hy₁ : c.2.1 ∈ S₁.labels := by rw [TreeSequent.labels_insertAnt]; exact hy
            let S' := S₁.insertAnt c.2.1 hy₁ c.2.2
            have hsub' : S'.labels ⊆ avoid := by
              rw [TreeSequent.labels_insertAnt, TreeSequent.labels_insertAnt]; exact havoid
            let r := buildCompTreeAux S' avoid hsub'
            have heval : EvalProve S r.node.val := by
              rw [r.val_eq r.node (.refl _), r.seq_eq]
              exact .box4L hInit hStab hant hrel hcond (evalProve_prove S')
            have hseqSub₁ : S₁.seqSubformulas = S.seqSubformulas :=
              S.seqSubformulas_insertAnt_eq hy (S.mem_seqSubformulas_of_mem_ant hant)
            have hseqSub' : S'.seqSubformulas = S.seqSubformulas :=
              (S₁.seqSubformulas_insertAnt_eq hy₁ (hseqSub₁.symm ▸ mem_seqSubformulas_iff.mpr
                ⟨c.1, c.2.2.box, Or.inl hant, Formula.mem_subformulas_box_self _⟩)).trans hseqSub₁
            exact
              { node := .node S (.box4L c.1 c.2.1 c.2.2) r.node.val [r.node]
                avoidOut := r.avoidOut
                avoid_subset := r.avoid_subset
                isValid := by
                  rw [CompTreeNode.isValid_node_iff]
                  refine ⟨⟨hInit, hStab, hant, hrel, hcond, by simp [r.seq_eq, S', S₁]⟩,
                    ⟨r.node, rfl, rfl⟩, fun ch hch ↦ ?_⟩
                  rw [List.mem_singleton.mp hch]; exact r.isValid
                seq_eq := rfl
                val_eq := fun u hu ↦ by
                  cases hu with
                  | refl => exact heval.eq_prove
                  | child hc hs => rw [List.mem_singleton.mp hc] at hs; exact r.val_eq u hs
                lineLike := fun hL u hu ↦ by
                  cases hu with
                  | refl => exact hL
                  | child hc hs =>
                      rw [List.mem_singleton.mp hc] at hs
                      exact r.lineLike ((isLine_insertAnt_iff S₁ c.2.1 hy₁ c.2.2).mpr
                        ((isLine_insertAnt_iff S c.2.1 hy c.2.2.box).mpr hL)) u hs
                endActive := fun hInt u hu ↦ by
                  have hleaf := hInt.isLeaf_of_box4L hant hrel hcond
                  have hyLeaf₁ : S₁.IsLeaf c.2.1 :=
                    (isLeaf_insertAnt_iff S c.2.1 hy c.2.2.box).mpr hleaf
                  cases hu with
                  | refl => exact hleaf
                  | child hc hs =>
                      rw [List.mem_singleton.mp hc] at hs
                      let S'Int := hInt.insertAnt_of_isLeaf hleaf c.2.2.box
                      exact r.endActive (S'Int.insertAnt_of_isLeaf hyLeaf₁ c.2.2) u hs
                seqSub := fun u hu ↦ by
                  cases hu with
                  | refl => rfl
                  | child hc hs =>
                      rw [List.mem_singleton.mp hc] at hs; exact (r.seqSub u hs).trans hseqSub'
                antRelMono := fun u hu ↦ by
                  cases hu with
                  | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
                  | child hc hs =>
                      rw [List.mem_singleton.mp hc] at hs
                      obtain ⟨hr, ha⟩ := r.antRelMono u hs
                      exact ⟨hr, (subset_insertForm c.2.1 c.2.2.box S.ant).trans
                        ((subset_insertForm c.2.1 c.2.2 S₁.ant).trans ha)⟩
                globallyFresh := by
                  rw [CompTreeNode.isGloballyFresh_node_iff]
                  refine ⟨fun i j hi hj hne ↦ ?_, fun ch hch ↦ ?_⟩
                  · match i, j with
                    | 0, 0 => exact False.elim (hne rfl)
                    | _ + 1, _ => nomatch hi
                    | _, _ + 1 => nomatch hj
                  · rw [List.mem_singleton.mp hch]; exact r.globallyFresh
                labels_bound := fun u hu z hz ↦ by
                  cases hu with
                  | refl => exact Or.inl hz
                  | child hc hs =>
                      rw [List.mem_singleton.mp hc] at hs
                      rcases r.labels_bound u hs z hz with hzS' | hnew
                      · rw [TreeSequent.labels_insertAnt, TreeSequent.labels_insertAnt] at hzS'
                        exact Or.inl hzS'
                      · exact Or.inr hnew }
          · have hSat := isSaturated_of_no_candidates hInit hImpL hImpR hBox4L
            let rawTargets := S.leafBoxTargets.toList
            let fresh := assignFreshList rawTargets avoid
            let targets : List (Lab × Formula Atm × Lab) :=
              fresh.1.map fun p ↦ (p.1.1, p.1.2, p.2)
            have havoid_sub := (assignFreshList_nodup rawTargets avoid).2.1
            have hy_mem_avoid := (assignFreshList_nodup rawTargets avoid).2.2
            have hp_prop : ∀ t ∈ targets,
                S.IsLeaf t.1 ∧ (t.1, t.2.1.box) ∈ S.con ∧ t.2.2 ∉ S.labels ∧ t.2.2 ∈ fresh.2 := by
              intro t ht
              obtain ⟨⟨⟨x, φ⟩, y⟩, hmem_f, rfl⟩ := List.mem_map.mp ht
              obtain ⟨hmem_r, hy_not⟩ := assignFreshList_mem rawTargets avoid hmem_f
              obtain ⟨hxLeaf, hcon⟩ := mem_leafBoxTargets_iff.mp (Finset.mem_toList.mp hmem_r)
              exact ⟨hxLeaf, hcon, fun hyS ↦ hy_not (havoid hyS), hy_mem_avoid _ hmem_f⟩
            have ht_not_avoid : ∀ t ∈ targets, t.2.2 ∉ avoid := by
              intro t ht
              obtain ⟨⟨⟨x, φ⟩, y⟩, hmem_f, rfl⟩ := List.mem_map.mp ht
              exact (assignFreshList_mem rawTargets avoid hmem_f).2
            let csOut := buildBoxDBChildren S
              (fun x y φ hxLeaf _ hy avoid' havoid' ↦
                buildCompTreeAux (S.extendBoxDB x y hxLeaf.1 hy φ) avoid' havoid')
              targets fresh.2 hp_prop (havoid.trans havoid_sub)
            have hnodup_fst : (targets.map fun t ↦ (t.1, t.2.1)).Nodup := by
              have : (targets.map fun t ↦ (t.1, t.2.1)) = rawTargets := by
                simp only [targets, List.map_map, Function.comp_def, Prod.mk.eta]
                exact assignFreshList_fst_eq rawTargets avoid
              rw [this]; exact Finset.nodup_toList _
            have hnodup_snd : (targets.map fun t ↦ t.2.2).Nodup := by
              have : (targets.map fun t ↦ t.2.2) = fresh.1.map Prod.snd := by
                simp [targets, List.map_map, Function.comp_def]
              rw [this]; exact (assignFreshList_nodup rawTargets avoid).1
            have hComplete : ∀ (x : Lab) (φ : Formula Atm),
                S.IsLeaf x → (x, φ.box) ∈ S.con → ∃ y, (x, φ, y) ∈ targets := by
              intro x φ hxLeaf hcon
              have hmem_r : (x, φ) ∈ rawTargets :=
                Finset.mem_toList.mpr (mem_leafBoxTargets_iff.mpr ⟨hxLeaf, hcon⟩)
              obtain ⟨y, hy⟩ := assignFreshList_complete rawTargets avoid hmem_r
              exact ⟨y, List.mem_map.mpr ⟨((x, φ), y), hy, rfl⟩⟩
            let branches : List (Lab × Formula Atm × Lab × Bool) :=
              (csOut.children.zip targets).map fun ⟨c, t⟩ ↦ (t.1, t.2.1, t.2.2, c.val)
            have hbr_any : (csOut.children.any fun c ↦ c.val) =
                branches.any (fun e ↦ e.2.2.2) := by
              rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
              constructor
              · rintro ⟨c, hc, hcv⟩
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
                have hi' : i < targets.length := csOut.length_eq ▸ hi
                have hzip_len : i < (csOut.children.zip targets).length := by simp [hi, hi']
                have hmem_zip : (csOut.children[i]'hi, targets[i]'hi') ∈
                    csOut.children.zip targets := by
                  rw [← List.getElem_zip]; exact List.getElem_mem hzip_len
                exact ⟨_, List.mem_map.mpr ⟨_, hmem_zip, rfl⟩, hcv⟩
              · rintro ⟨e, he, hev⟩
                obtain ⟨⟨c, t⟩, hct, rfl⟩ := List.mem_map.mp he
                exact ⟨c, (List.of_mem_zip hct).1, hev⟩
            have heval : EvalProve S (csOut.children.any fun c ↦ c.val) := by
              rw [hbr_any]
              have hValid_br : ∀ x φ y b, (x, φ, y, b) ∈ branches →
                  S.IsLeaf x ∧ (x, φ.box) ∈ S.con ∧ y ∉ S.labels := by
                intro x φ y b hmem_b
                obtain ⟨⟨c, t⟩, hct, heq⟩ := List.mem_map.mp hmem_b
                obtain ⟨hxLeaf, hcon, hy_not, -⟩ := hp_prop t (List.of_mem_zip hct).2
                rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
                rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
                rcases Prod.mk.inj heq2 with ⟨rfl, _⟩
                exact ⟨hxLeaf, hcon, hy_not⟩
              refine .boxDB branches hSat hStab ?_ hValid_br ?_
              · intro x φ hxLeaf hcon
                obtain ⟨y, hy⟩ := hComplete x φ hxLeaf hcon
                obtain ⟨i, hi, hti⟩ := List.getElem_of_mem hy
                have hi' : i < csOut.children.length := by simpa [csOut.length_eq] using hi
                have hzip_len : i < (csOut.children.zip targets).length := by simp [hi, hi']
                have hzip : (csOut.children[i]'hi', targets[i]'hi) ∈
                    csOut.children.zip targets := by
                  rw [← List.getElem_zip]; exact List.getElem_mem hzip_len
                refine ⟨y, (csOut.children[i]'hi').val,
                  List.mem_map.mpr ⟨(csOut.children[i]'hi', targets[i]'hi), hzip, ?_⟩⟩
                simp [hti]
              · intro x φ y b hmem_b
                obtain ⟨⟨c, t⟩, hct, heq⟩ := List.mem_map.mp hmem_b
                obtain ⟨i, hiz, hget⟩ := List.mem_iff_getElem.mp hct
                have hi₁ : i < csOut.children.length := (Nat.lt_min.mp (by simpa using hiz)).1
                have hi₂ : i < targets.length := (Nat.lt_min.mp (by simpa using hiz)).2
                rw [List.getElem_zip] at hget
                rcases Prod.mk.inj hget with ⟨hc_eq, ht_eq⟩
                have hc_mem : c ∈ csOut.children := hc_eq ▸ List.getElem_mem hi₁
                obtain ⟨hx, hy, hseq_eq⟩ := csOut.seq_at i hi₂
                rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
                rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
                rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
                have hsub_val := csOut.all_val_eq c hc_mem c (.refl _)
                have hx_t : t.1 ∈ S.labels := (hValid_br _ _ _ _ hmem_b).1.1
                have hy_t : t.2.2 ∉ S.labels := (hValid_br _ _ _ _ hmem_b).2.2
                have hcongr : c.seq = S.extendBoxDB t.1 t.2.2 hx_t hy_t t.2.1 := by
                  rw [← hc_eq, hseq_eq]; simp [ht_eq]
                have hev := evalProve_prove (S.extendBoxDB t.1 t.2.2 hx_t hy_t t.2.1)
                have hprove : c.val = prove (S.extendBoxDB t.1 t.2.2 hx_t hy_t t.2.1) := by
                  rw [← hcongr]; exact hsub_val
                simpa only [← hprove] using hev
            exact
              { node := .node S (.boxDB targets) (csOut.children.any fun c ↦ c.val) csOut.children
                avoidOut := csOut.avoidOut
                avoid_subset := havoid_sub.trans csOut.avoid_subset
                isValid := by
                  rw [CompTreeNode.isValid_node_iff]
                  refine ⟨⟨hSat, hStab, hnodup_fst, hnodup_snd,
                    fun t ht ↦ ⟨(hp_prop t ht).1, (hp_prop t ht).2.1, (hp_prop t ht).2.2.1⟩,
                    hComplete, by simp [csOut.length_eq], fun i hi ↦ ?_⟩, rfl, csOut.all_valid⟩
                  obtain ⟨hx, hy, hseq_i⟩ := csOut.seq_at i hi
                  exact ⟨hx, hy, by simpa using hseq_i⟩
                seq_eq := rfl
                val_eq := fun u hu ↦ by
                  cases hu with
                  | refl => exact heval.eq_prove
                  | child hc hs => exact csOut.all_val_eq _ hc u hs
                lineLike := fun hL u hu ↦ by
                  cases hu with
                  | refl => exact hL
                  | child hc hs => exact csOut.all_lineLike hL _ hc u hs
                endActive := fun _ u hu ↦ by
                  cases hu with
                  | refl => exact fun t ht ↦ (hp_prop t ht).1
                  | child hc hs => exact csOut.all_endActive hSat _ hc u hs
                seqSub := fun u hu ↦ by
                  cases hu with
                  | refl => rfl
                  | child hc hs => exact csOut.all_seqSub _ hc u hs
                antRelMono := fun u hu ↦ by
                  cases hu with
                  | refl => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
                  | child hc hs => exact csOut.all_antRelMono _ hc u hs
                globallyFresh := by
                  rw [CompTreeNode.isGloballyFresh_node_iff]
                  exact ⟨csOut.sibling_fresh hnodup_snd, csOut.all_globallyFresh⟩
                labels_bound := fun u hu z hz ↦ by
                  cases hu with
                  | refl => exact Or.inl hz
                  | child hc hs =>
                      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
                      have hi' : i < targets.length := csOut.length_eq ▸ hi
                      rcases csOut.all_labels_bound i hi' u hs z hz with rfl | hzS | ⟨hzo, hzn⟩
                      · have ht_mem := List.getElem_mem hi'
                        exact Or.inr ⟨csOut.avoid_subset (hp_prop _ ht_mem).2.2.2,
                          ht_not_avoid _ ht_mem⟩
                      · exact Or.inl hzS
                      · exact Or.inr ⟨hzo, fun ha ↦ hzn (havoid_sub ha)⟩ }
termination_by (S.termPhi1, S.termPhi2)
decreasing_by
  · exact TreeSequent.term_impL_left hImpL.choose_spec
  · exact TreeSequent.term_impL_right hImpL.choose_spec
  · exact TreeSequent.term_impR hImpR.choose_spec
  · exact TreeSequent.term_box4L hBox4L.choose_spec
  · exact Prod.Lex.left _ _ (TreeSequent.termPhi1_extendBoxDB_lt
      (TreeSequent.isSaturated_of_no_candidates hInit hImpL hImpR hBox4L)
      hxLeaf (by assumption) hy)

/-- The canonical computation tree $\mathcal{T}(x : \varphi)$ generated by
$\mathsf{prove}(\vdash x : \varphi)$. -/
noncomputable def computationTree {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) : ComputationTree Atm Lab :=
  let res := buildCompTreeAux (TreeSequent.initSequent x φ) {x}
    (by rw [TreeSequent.labels_initSequent])
  { tree := res.node
    valid := res.isValid
    label_eq_prove := fun u hu ↦ res.val_eq u hu }

@[simp] theorem seq_computationTree {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) :
    (computationTree x φ).tree.seq = TreeSequent.initSequent x φ :=
  (buildCompTreeAux (TreeSequent.initSequent x φ) {x}
    (by rw [TreeSequent.labels_initSequent])).seq_eq

@[simp] theorem val_computationTree_eq_prove {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) :
    (computationTree x φ).tree.val = prove (TreeSequent.initSequent x φ) := by
  have h := (computationTree x φ).label_eq_prove (computationTree x φ).tree (.refl _)
  simpa using h

/-- Every computation tree $\mathcal{T}(x : \varphi)$ generated from $\vdash x : \varphi$ is
line-like (every sequent in $\mathcal{T}(x : \varphi)$ is a line sequent). -/
theorem computationTree_isLineLike {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) : (computationTree x φ).IsLineLike :=
  (buildCompTreeAux (TreeSequent.initSequent x φ) {x}
    (by rw [TreeSequent.labels_initSequent])).lineLike (TreeSequent.isLine_initSequent x φ)

/-- Every computation tree $\mathcal{T}(x : \varphi)$ generated from $\vdash x : \varphi$ is
end-active (all rule applications and initial sequent checks occur at leaf labels). -/
theorem computationTree_isEndActive {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) : (computationTree x φ).IsEndActive :=
  (buildCompTreeAux (TreeSequent.initSequent x φ) {x}
    (by rw [TreeSequent.labels_initSequent])).endActive
    (TreeSequent.isInteriorSaturated_initSequent x φ)

/-- Every computation tree $\mathcal{T}(x : \varphi)$ generated from $\vdash x : \varphi$ satisfies
global freshness across sibling branches. -/
theorem computationTree_isGloballyFresh {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) : (computationTree x φ).IsGloballyFresh :=
  (buildCompTreeAux (TreeSequent.initSequent x φ) {x}
    (by rw [TreeSequent.labels_initSequent])).globallyFresh

end BuildCompTree

end Papers.arxiv_2606_03484
