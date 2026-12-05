module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaleem Ullah Qasim, Jiashu Zhang, Hao Li,
   Muhammad Kafeel Shaheen, "VERIFY-RL: Verifiable Recursive Decomposition for Reinforcement
   Learning in Mathematical Reasoning", arXiv:2602.07559 (v1), https://arxiv.org/abs/2602.07559.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07559.CalculusRules

/-!
# Verification Predicates, Verified Decomposition, and Recursive Decomposition Trees

This module formalizes the automated verification predicates (`def:verify`), the `Decompose`
operator (`fig:algorithms`), recursive decomposition trees (`def:decomp_tree`), and the tree
depth bound (`thm:tree_depth`) for `arXiv:2602.07559v1` (`VerifyRL.tex`).

## Main declarations

- `verifyEasier`, `verifyHelpful`, `verifyRelated`, `verifyPair`: the V1--V3 verification
  predicates (`def:verify`) and their equivalence with `isVerifiableEdge` on chain/product rules.
- `verifiedDecompose`, `verifiedDecompose_sound`, `depth_lt_of_mem_verifiedDecompose`,
  `size_lt_of_mem_verifiedDecompose`: the verified decomposition operator (`fig:algorithms`)
  emitting only V1--V3 certified children.
- `DecompTree`, `DecompTree.root`, `DecompTree.vertices`, `DecompTree.edges`,
  `DecompTree.treeDepth`, `DecompTree.IsValid`, `buildDecompTree`, `buildDecompTree_isValid`:
  recursive decomposition trees (`def:decomp_tree`) constructed by well-founded recursion on
  expression nesting depth.
- `treeDepth_le_of_isValid`, `treeDepth_buildDecompTree_le`, `treeDepth_buildDecompTree_basis`:
  the `k - 1` tree depth bound for problems in `D_k` (`thm:tree_depth`) and its sharpness on
  iterated compositions.
- Concrete tree witnesses for Table 1 (`exprSinCosXSq`), Table 2 (`exprSinCosTanXSq`), and `D_5`
  (`exprSinCosExpLogXSq`).

## Source correspondence

- Definition 7 (`def:decomp_tree`): `DecompTree`, `buildDecompTree`.
- Theorem 3 (`thm:tree_depth`): `treeDepth_le_of_isValid`, `treeDepth_buildDecompTree_le`,
  `treeDepth_buildDecompTree_basis`.
- Definition 8 (`def:verify`): `verifyEasier`, `verifyHelpful`, `verifyRelated`, `verifyPair`.
- Figure 2 (`fig:algorithms`, left `Decompose`): `verifiedDecompose`, `verifiedDecompose_sound`.
- Table 1 (`tab:v1v2v3_properties`) & Table 2 (`tab:decomposition_tree`):
  `verifyPair_exprSinCosXSq_exprCosXSq`, `buildDecompTree_exprSinCosTanXSq_props`,
  `buildDecompTree_exprSinCosExpLogXSq_props`.

## Formalization Notes

None in Section 3.3 or Theorem 3 under strict V1 depth decrease (`c.depth < p.depth`), as
enforced by `verifiedDecompose` (`fig:algorithms`). Note that if equal-depth sum-rule edges
(`c.depth = p.depth`, permitted by weak V1 in Definition 6) were included, depth would not
strictly decrease along sum edges, though syntactic size `c.size < p.size` still strictly
decreases.
-/

@[expose] public section

namespace Papers.arxiv_2602_07559

/-! ## Automated Verification Functions (Definition 8) -/

/-- V1 verification predicate: child `c` has strictly smaller nesting depth than parent `p`. -/
def verifyEasier (p c : Expr) : Prop :=
  c.depth < p.depth

/-- Equational characterization of `verifyEasier`. -/
theorem verifyEasier_def (p c : Expr) : verifyEasier p c ↔ c.depth < p.depth :=
  Iff.rfl

/-- V2 verification predicate: the symbolic derivative of `c` appears as a factor or term in the
symbolic derivative of `p`. -/
def verifyHelpful (p c : Expr) : Prop :=
  solContained c p

/-- Equational characterization of `verifyHelpful`. -/
theorem verifyHelpful_def (p c : Expr) : verifyHelpful p c ↔ solContained c p :=
  Iff.rfl

/-- V3 verification predicate: `c` is obtained from `p` via a calculus decomposition rule. -/
def verifyRelated (p c : Expr) : Prop :=
  ∃ r : DecompRule, isRuleChild r p c

/-- Equational characterization of `verifyRelated`. -/
theorem verifyRelated_def (p c : Expr) :
    verifyRelated p c ↔ ∃ r : DecompRule, isRuleChild r p c :=
  Iff.rfl

/-- Combined verification predicate `Verify(p, c)` checking V1 (`verifyEasier`), V2
(`verifyHelpful`), and V3 (`verifyRelated`). -/
def verifyPair (p c : Expr) : Prop :=
  verifyEasier p c ∧ verifyHelpful p c ∧ verifyRelated p c

/-- Equational characterization of `verifyPair`. -/
theorem verifyPair_def (p c : Expr) :
    verifyPair p c ↔ verifyEasier p c ∧ verifyHelpful p c ∧ verifyRelated p c :=
  Iff.rfl

/-- `verifyPair p c` holds if and only if there exists a calculus rule `r` witnessing a strict-V1
verifiable edge `isVerifiableEdge p c r`. -/
theorem verifyPair_iff_exists_isVerifiableEdge (p c : Expr) :
    verifyPair p c ↔ ∃ r : DecompRule, isVerifiableEdge p c r ∧ c.depth < p.depth := by
  constructor
  · rintro ⟨he, hh, r, hr⟩
    refine ⟨r, ⟨?_, hh, isRuleChild_imp_structurallyContained hr, hr⟩, he⟩
    cases r with
    | chain | product => exact he
    | sum => exact le_of_lt he
  · rintro ⟨r, hedge, hlt⟩
    rw [isVerifiableEdge_def] at hedge
    exact ⟨hlt, hedge.2.1, r, hedge.2.2.2⟩

/-- Every strict chain-rule or product-rule verifiable edge satisfies `verifyPair`. -/
theorem verifyPair_of_isVerifiableEdge_ne_sum {p c : Expr} {r : DecompRule}
    (hr : r ≠ .sum) (h : isVerifiableEdge p c r) : verifyPair p c := by
  rw [verifyPair_iff_exists_isVerifiableEdge]
  refine ⟨r, h, ?_⟩
  rw [isVerifiableEdge_def] at h
  cases r with
  | chain | product => exact h.1
  | sum => exact (hr rfl).elim

/-! ## Verified Decomposition Operator (Figure 2, Left) -/

/-- Verified one-step decomposition operator `Decompose(p)`: returns `[]` on base cases
(`p.depth ≤ 1`), extracts the inner expression `(g, .chain)` on compositions `b g`, and filters
product factors `u, v` of `u * v` by strict V1 (`c.depth < p.depth`). -/
def verifiedDecompose (p : Expr) : List (Expr × DecompRule) :=
  if p.depth ≤ 1 then
    []
  else
    match p with
    | .basis _ g => [(g, .chain)]
    | .mul u v =>
        (if u.depth < (Expr.mul u v).depth then [(u, .product)] else []) ++
        (if v.depth < (Expr.mul u v).depth then [(v, .product)] else [])
    | _ => []

/-- Base cases (`p.depth ≤ 1`) produce no decomposition children. -/
@[simp] theorem verifiedDecompose_of_depth_le_one {p : Expr} (hp : p.depth ≤ 1) :
    verifiedDecompose p = [] := by
  simp [verifiedDecompose, hp]

/-- Decomposition of a basis expression `b g` with `1 ≤ g.depth` yields `[(g, .chain)]`. -/
@[simp] theorem verifiedDecompose_basis_of_one_le {b : BasisFn} {g : Expr} (hg : 1 ≤ g.depth) :
    verifiedDecompose (.basis b g) = [(g, .chain)] := by
  unfold verifiedDecompose
  rw [ite_eq_right (by simp only [Expr.depth_basis]; omega)]

/-- Soundness of `verifiedDecompose`: every emitted `(c, r)` satisfies `isVerifiableEdge p c r`,
so all V1--V3 conditions hold by construction. -/
theorem verifiedDecompose_sound {p c : Expr} {r : DecompRule}
    (hmem : (c, r) ∈ verifiedDecompose p) : isVerifiableEdge p c r := by
  unfold verifiedDecompose at hmem
  split_ifs at hmem with hle
  · simp at hmem
  · cases p with
    | var | const _ | add _ _ => simp at hmem
    | basis b g =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact chain_rule_verifiable b c
    | mul u v =>
        simp only [List.mem_append] at hmem
        rcases hmem with hl | hr
        · split_ifs at hl with hlt
          · simp only [List.mem_singleton, Prod.mk.injEq] at hl
            rcases hl with ⟨rfl, rfl⟩
            rw [isVerifiableEdge_product_iff]
            exact ⟨hlt, solContained_mul_left c v, structurallyContained_mul_left c v,
              isRuleChild_mul_left c v⟩
          · simp at hl
        · split_ifs at hr with hlt
          · simp only [List.mem_singleton, Prod.mk.injEq] at hr
            rcases hr with ⟨rfl, rfl⟩
            rw [isVerifiableEdge_product_iff]
            exact ⟨hlt, solContained_mul_right u c, structurallyContained_mul_right u c,
              isRuleChild_mul_right u c⟩
          · simp at hr

/-- Every child emitted by `verifiedDecompose p` satisfies `verifyPair p c`. -/
theorem verifyPair_of_mem_verifiedDecompose {p c : Expr} {r : DecompRule}
    (hmem : (c, r) ∈ verifiedDecompose p) : verifyPair p c := by
  apply verifyPair_of_isVerifiableEdge_ne_sum _ (verifiedDecompose_sound hmem)
  unfold verifiedDecompose at hmem
  split_ifs at hmem with hle
  · simp at hmem
  · cases p with
    | var | const _ | add _ _ => simp at hmem
    | basis _ _ =>
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rw [hmem.2]; decide
    | mul u v =>
        simp only [List.mem_append] at hmem
        rcases hmem with hl | hr
        · split_ifs at hl
          · simp only [List.mem_singleton, Prod.mk.injEq] at hl
            rw [hl.2]; decide
          · simp at hl
        · split_ifs at hr
          · simp only [List.mem_singleton, Prod.mk.injEq] at hr
            rw [hr.2]; decide
          · simp at hr

/-- Every child emitted by `verifiedDecompose p` has strictly smaller nesting depth than `p`. -/
theorem depth_lt_of_mem_verifiedDecompose {p c : Expr} {r : DecompRule}
    (hmem : (c, r) ∈ verifiedDecompose p) : c.depth < p.depth :=
  (verifyPair_of_mem_verifiedDecompose hmem).1

/-- Exact characterization of `verifiedDecompose`: for `1 < p.depth`, `(c, r)` is emitted iff
`verifyPair p c` holds via a non-sum calculus rule `r` (`chain` or `product`). -/
theorem verifiedDecompose_iff {p : Expr} (hp : 1 < p.depth) (c : Expr) (r : DecompRule) :
    (c, r) ∈ verifiedDecompose p ↔ verifyPair p c ∧ isRuleChild r p c ∧ r ≠ .sum := by
  constructor
  · intro hmem
    refine ⟨verifyPair_of_mem_verifiedDecompose hmem, ?_, ?_⟩
    · have hs := verifiedDecompose_sound hmem
      rw [isVerifiableEdge_def] at hs
      exact hs.2.2.2
    · unfold verifiedDecompose at hmem
      rw [ite_eq_right (by omega)] at hmem
      cases p with
      | var | const _ | add _ _ => simp at hmem
      | basis _ _ =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hmem
          rw [hmem.2]; decide
      | mul u v =>
          simp only [List.mem_append] at hmem
          rcases hmem with hl | hr
          · split_ifs at hl
            · simp only [List.mem_singleton, Prod.mk.injEq] at hl
              rw [hl.2]; decide
            · simp at hl
          · split_ifs at hr
            · simp only [List.mem_singleton, Prod.mk.injEq] at hr
              rw [hr.2]; decide
            · simp at hr
  · rintro ⟨hv, hrc, hne⟩
    unfold verifiedDecompose
    rw [ite_eq_right (by omega)]
    cases r with
    | sum => exact (hne rfl).elim
    | chain =>
        rw [isRuleChild_chain] at hrc
        obtain ⟨b, rfl⟩ := hrc
        simp
    | product =>
        rw [isRuleChild_product] at hrc
        obtain ⟨u, v, rfl, rfl | rfl⟩ := hrc
        · simp only [List.mem_append]
          left
          split_ifs with hlt
          · simp
          · exact absurd hv.1 hlt
        · simp only [List.mem_append]
          right
          split_ifs with hlt
          · simp
          · exact absurd hv.1 hlt

/-- Every child emitted by `verifiedDecompose p` has strictly smaller syntactic size than `p`. -/
theorem size_lt_of_mem_verifiedDecompose {p c : Expr} {r : DecompRule}
    (hmem : (c, r) ∈ verifiedDecompose p) : c.size < p.size := by
  have hedge := verifiedDecompose_sound hmem
  rw [isVerifiableEdge_def] at hedge
  have hrc := hedge.2.2.2
  cases r with
  | chain =>
      rw [isRuleChild_chain] at hrc
      obtain ⟨b, rfl⟩ := hrc
      simp [Expr.size_basis]
  | product =>
      rw [isRuleChild_product] at hrc
      obtain ⟨u, v, rfl, rfl | rfl⟩ := hrc
      · simp only [Expr.size_mul]; have := Expr.size_pos v; omega
      · simp only [Expr.size_mul]; have := Expr.size_pos u; omega
  | sum =>
      rw [isRuleChild_sum] at hrc
      obtain ⟨u, v, rfl, rfl | rfl⟩ := hrc
      · simp only [Expr.size_add]; have := Expr.size_pos v; omega
      · simp only [Expr.size_add]; have := Expr.size_pos u; omega

/-! ## Recursive Decomposition Trees (Definition 7 and Theorem 3) -/

/-- Recursive decomposition tree `T(p)` labelled at each node by a differentiation problem and at
each outgoing edge by the applied calculus decomposition rule. -/
inductive DecompTree : Type where
  | node (problem : Expr) (children : List (DecompRule × DecompTree)) : DecompTree

namespace DecompTree

/-- Root problem of a decomposition tree. -/
def root : DecompTree → Expr
  | .node p _ => p

/-- Root of `DecompTree.node p cs`. -/
@[simp] theorem root_node (p : Expr) (cs : List (DecompRule × DecompTree)) :
    root (.node p cs) = p := rfl

mutual
  /-- Vertex list `V(T)` of a decomposition tree, collecting all problem expressions in the tree. -/
  def vertices : DecompTree → List Expr
    | .node p cs => p :: verticesList cs

  /-- Concatenated vertex lists of a list of rule-tagged child trees. -/
  def verticesList : List (DecompRule × DecompTree) → List Expr
    | [] => []
    | (_, t) :: rest => vertices t ++ verticesList rest
end

/-- Root problem always belongs to `DecompTree.vertices`. -/
@[simp] theorem root_mem_vertices (t : DecompTree) : t.root ∈ t.vertices := by
  cases t; simp [vertices]

/-- Vertex membership characterization for `DecompTree.node p cs`. -/
theorem mem_vertices_node_iff (p : Expr) (cs : List (DecompRule × DecompTree)) (x : Expr) :
    x ∈ (DecompTree.node p cs).vertices ↔
      x = p ∨ ∃ ch ∈ cs, x ∈ ch.2.vertices := by
  simp only [vertices, List.mem_cons]
  apply or_congr_right
  induction cs with
  | nil => simp [verticesList]
  | cons ch rest ih =>
      rcases ch with ⟨r, t⟩
      simp only [verticesList, List.mem_append, ih, List.mem_cons, exists_eq_or_imp]

mutual
  /-- Directed edge list `E(T)` of a decomposition tree as triples `(parent, child, rule)`. -/
  def edges : DecompTree → List (Expr × Expr × DecompRule)
    | .node p cs => edgesList p cs

  /-- Directed edges outgoing from `p` into `cs` together with all descendant edges. -/
  def edgesList (p : Expr) : List (DecompRule × DecompTree) → List (Expr × Expr × DecompRule)
    | [] => []
    | (r, t) :: rest => (p, t.root, r) :: (edges t ++ edgesList p rest)
end

/-- Edge membership characterization for `DecompTree.node p cs`. -/
theorem mem_edges_node_iff (p : Expr) (cs : List (DecompRule × DecompTree))
    (e : Expr × Expr × DecompRule) :
    e ∈ (DecompTree.node p cs).edges ↔
      (∃ ch ∈ cs, e = (p, ch.2.root, ch.1)) ∨ (∃ ch ∈ cs, e ∈ ch.2.edges) := by
  simp only [edges]
  induction cs with
  | nil => simp [edgesList]
  | cons ch rest ih =>
      rcases ch with ⟨r, t⟩
      simp only [edgesList, List.mem_cons, List.mem_append, ih, exists_eq_or_imp]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      · rintro ((h | h) | (h | h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))

mutual
  /-- Edge-path depth of a decomposition tree: `0` at leaves (`cs = []`) and `1 + max` of child
  tree depths at internal nodes. -/
  def treeDepth : DecompTree → ℕ
    | .node _ [] => 0
    | .node _ (c :: cs) => 1 + maxTreeDepth (c :: cs)

  /-- Maximum tree depth across a list of child subtrees. -/
  def maxTreeDepth : List (DecompRule × DecompTree) → ℕ
    | [] => 0
    | [(_, t)] => treeDepth t
    | (_, t) :: c :: cs => max (treeDepth t) (maxTreeDepth (c :: cs))
end

/-- Leaf trees with no children have `treeDepth = 0`. -/
@[simp] theorem treeDepth_leaf (p : Expr) : treeDepth (.node p []) = 0 := rfl

/-- Singleton-child trees have `treeDepth = 1 + child.treeDepth`. -/
@[simp] theorem treeDepth_singleton (p : Expr) (r : DecompRule) (t : DecompTree) :
    treeDepth (.node p [(r, t)]) = 1 + t.treeDepth := rfl

private theorem maxTreeDepth_le_of_forall {cs : List (DecompRule × DecompTree)} {m : ℕ}
    (h : ∀ ch ∈ cs, ch.2.treeDepth ≤ m) : maxTreeDepth cs ≤ m := by
  induction cs with
  | nil => simp [maxTreeDepth]
  | cons ch rest ih =>
      rcases ch with ⟨r, t⟩
      cases rest with
      | nil =>
          simp only [maxTreeDepth]
          exact h (r, t) (List.mem_cons_self ..)
      | cons ch₂ rest₂ =>
          simp only [maxTreeDepth]
          exact max_le (h (r, t) (List.mem_cons_self ..))
            (ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc))

private theorem le_maxTreeDepth_of_mem {cs : List (DecompRule × DecompTree)}
    {ch : DecompRule × DecompTree} (hmem : ch ∈ cs) :
    ch.2.treeDepth ≤ maxTreeDepth cs := by
  induction cs with
  | nil => simp at hmem
  | cons c rest ih =>
      rcases c with ⟨r, t⟩
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hmem
          subst hmem; simp [maxTreeDepth]
      | cons c₂ rest₂ =>
          simp only [maxTreeDepth]
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact le_max_left _ _
          · exact le_trans (ih hrest) (le_max_right _ _)

/-- If every child subtree of `node p cs` has `treeDepth ≤ m`, then `(node p cs).treeDepth ≤ m + 1`.
-/
theorem treeDepth_node_le_succ {p : Expr} {cs : List (DecompRule × DecompTree)} {m : ℕ}
    (h : ∀ ch ∈ cs, ch.2.treeDepth ≤ m) :
    (DecompTree.node p cs).treeDepth ≤ m + 1 := by
  cases cs with
  | nil => simp
  | cons c rest =>
      simp only [treeDepth]
      have hmax := maxTreeDepth_le_of_forall h
      omega

/-- Every child subtree of `node p cs` satisfies `1 + ch.2.treeDepth ≤ (node p cs).treeDepth`. -/
theorem succ_treeDepth_le_of_mem {p : Expr} {cs : List (DecompRule × DecompTree)}
    {ch : DecompRule × DecompTree} (hmem : ch ∈ cs) :
    1 + ch.2.treeDepth ≤ (DecompTree.node p cs).treeDepth := by
  cases cs with
  | nil => simp at hmem
  | cons c rest =>
      simp only [treeDepth]
      have hle := le_maxTreeDepth_of_mem hmem
      omega

mutual
  /-- Validity predicate for a decomposition tree: base cases (`p.depth ≤ 1`) are leaves
  (`cs = []`), every parent-child edge satisfies strict-V1 verifiability (`isVerifiableEdge p c r`
  and `c.depth < p.depth`), and every subtree is valid. -/
  def IsValid : DecompTree → Prop
    | .node p cs => (p.depth ≤ 1 → cs = []) ∧ IsValidList p cs

  /-- Validity predicate for a list of rule-tagged child subtrees of parent `p`. -/
  def IsValidList (p : Expr) : List (DecompRule × DecompTree) → Prop
    | [] => True
    | (r, t) :: rest =>
        isVerifiableEdge p t.root r ∧ t.root.depth < p.depth ∧ IsValid t ∧ IsValidList p rest
end

/-- Characterization of `DecompTree.IsValid` at a node `node p cs`. -/
theorem isValid_node_iff (p : Expr) (cs : List (DecompRule × DecompTree)) :
    (DecompTree.node p cs).IsValid ↔
      (p.depth ≤ 1 → cs = []) ∧
      ∀ ch ∈ cs, isVerifiableEdge p ch.2.root ch.1 ∧ ch.2.root.depth < p.depth ∧ ch.2.IsValid := by
  simp only [IsValid]
  apply and_congr_right
  intro _
  have hlist : ∀ l : List (DecompRule × DecompTree),
      IsValidList p l ↔
        ∀ ch ∈ l, isVerifiableEdge p ch.2.root ch.1 ∧ ch.2.root.depth < p.depth ∧ ch.2.IsValid := by
    intro l
    induction l with
    | nil => simp [IsValidList]
    | cons ch rest ih =>
        rcases ch with ⟨r, t⟩
        simp only [IsValidList, ih, List.mem_cons, forall_eq_or_imp]
        tauto
  exact hlist cs

private def ValidSummary (t : DecompTree) : Prop :=
  t.IsValid →
    (∀ {u v : Expr} {r : DecompRule}, (u, v, r) ∈ t.edges →
      isVerifiableEdge u v r ∧ v.depth < u.depth) ∧
    (∀ {v : Expr}, v ∈ t.vertices → v.depth ≤ t.root.depth) ∧
    (1 ≤ t.root.depth → t.treeDepth ≤ t.root.depth - 1)

private theorem isValid_rec_props (t : DecompTree) : ValidSummary t := by
  refine DecompTree.rec
    (motive_1 := ValidSummary)
    (motive_2 := fun cs ↦ ∀ ch ∈ cs, ValidSummary ch.2)
    (motive_3 := fun ch ↦ ValidSummary ch.2)
    ?_ ?_ ?_ ?_ t
  · intro p cs ihcs ht
    rw [isValid_node_iff] at ht
    obtain ⟨hleaf, ht⟩ := ht
    refine ⟨?_, ?_, ?_⟩
    · intro u v r h
      rw [mem_edges_node_iff] at h
      rcases h with ⟨ch, hch, heq⟩ | ⟨ch, hch, h'⟩
      · cases heq
        exact ⟨(ht ch hch).1, (ht ch hch).2.1⟩
      · exact ((ihcs ch hch) (ht ch hch).2.2).1 h'
    · intro v hv
      rw [mem_vertices_node_iff] at hv
      rcases hv with rfl | ⟨ch, hch, hv'⟩
      · exact le_rfl
      · have hle := ((ihcs ch hch) (ht ch hch).2.2).2.1 hv'
        have hlt := (ht ch hch).2.1
        simp only [root_node]
        omega
    · intro hpos
      simp only [root_node] at hpos ⊢
      rcases eq_or_lt_of_le hpos with h1 | hgt1
      · rw [hleaf (by omega)]
        simp
      · have hch_bound : ∀ ch ∈ cs, ch.2.treeDepth ≤ p.depth - 2 := by
          intro ch hch
          obtain ⟨_, hlt, hvalid⟩ := ht ch hch
          rcases Nat.eq_zero_or_pos ch.2.root.depth with hz | hcpos
          · cases htree : ch.2 with
            | node cp ccs =>
                rw [htree, isValid_node_iff] at hvalid
                rw [htree, root_node] at hz
                rw [hvalid.1 (by omega)]
                simp
          · have hb := ((ihcs ch hch) hvalid).2.2 hcpos
            omega
        have hstep := @treeDepth_node_le_succ p cs (p.depth - 2) hch_bound
        omega
  · intro ch hch
    simp at hch
  · intro ch rest ihch ihrest c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hrest
    · exact ihch
    · exact ihrest c hrest
  · intro _ t' iht
    exact iht

/-- Every edge `(u, v, r)` in a valid decomposition tree satisfies `isVerifiableEdge u v r` and
`v.depth < u.depth`. -/
theorem IsValid.edge_props {t : DecompTree} (ht : t.IsValid) {u v : Expr} {r : DecompRule}
    (hedge : (u, v, r) ∈ t.edges) : isVerifiableEdge u v r ∧ v.depth < u.depth :=
  (isValid_rec_props t ht).1 hedge

/-- Every vertex in a valid decomposition tree has depth at most that of the root. -/
theorem IsValid.depth_le_root {t : DecompTree} (ht : t.IsValid) {v : Expr}
    (hv : v ∈ t.vertices) : v.depth ≤ t.root.depth :=
  (isValid_rec_props t ht).2.1 hv

end DecompTree

/-- Construct the canonical recursive decomposition tree `T(p)` by applying `verifiedDecompose`
recursively until base cases (`depth ≤ 1`) are reached. -/
def buildDecompTree (p : Expr) : DecompTree :=
  .node p <|
    (verifiedDecompose p).pmap
      (fun cr (_ : cr ∈ verifiedDecompose p) ↦
        (cr.2, buildDecompTree cr.1))
      (fun _ hmem ↦ hmem)
termination_by p.depth
decreasing_by
  exact depth_lt_of_mem_verifiedDecompose ‹_›

/-- The root of `buildDecompTree p` is `p`. -/
@[simp] theorem root_buildDecompTree (p : Expr) : (buildDecompTree p).root = p := by
  rw [buildDecompTree]
  rfl

/-- `buildDecompTree p` on any expression with `p.depth ≤ 1` is the leaf tree `node p []`. -/
@[simp] theorem buildDecompTree_of_depth_le_one {p : Expr} (hp : p.depth ≤ 1) :
    buildDecompTree p = .node p [] := by
  rw [buildDecompTree]
  simp [hp]

/-- Unfolding of `buildDecompTree` on a basis expression `b g` with `1 ≤ g.depth`. -/
@[simp] theorem buildDecompTree_basis_of_one_le {b : BasisFn} {g : Expr} (hg : 1 ≤ g.depth) :
    buildDecompTree (.basis b g) = .node (.basis b g) [(.chain, buildDecompTree g)] := by
  conv_lhs => rw [buildDecompTree]
  simp [verifiedDecompose_basis_of_one_le hg]

/-- `buildDecompTree p` is always a valid decomposition tree (every edge satisfies V1--V3). -/
theorem buildDecompTree_isValid (p : Expr) : (buildDecompTree p).IsValid := by
  rw [buildDecompTree, DecompTree.isValid_node_iff]
  refine ⟨fun hp ↦ by simp [hp], fun ch hch ↦ ?_⟩
  simp only [List.mem_pmap, Prod.exists] at hch
  rcases hch with ⟨c, r, hmem, rfl⟩
  have hlt : c.depth < p.depth := depth_lt_of_mem_verifiedDecompose hmem
  simp only [root_buildDecompTree]
  exact ⟨verifiedDecompose_sound hmem, hlt, buildDecompTree_isValid c⟩
termination_by p.depth

/-! ## Tree Depth Bound (Theorem 3) -/

/-- General depth bound for any valid decomposition tree: if `t.IsValid` and `1 ≤ t.root.depth`,
then `t.treeDepth ≤ t.root.depth - 1`. -/
theorem treeDepth_le_of_isValid {t : DecompTree} (ht : t.IsValid) (hpos : 1 ≤ t.root.depth) :
    t.treeDepth ≤ t.root.depth - 1 :=
  (DecompTree.isValid_rec_props t ht).2.2 hpos

/-- **Tree Depth Bound (Theorem 3)**: for any problem `p ∈ D_k` (`1 ≤ k`), the recursive
decomposition tree `buildDecompTree p` has depth at most `k - 1`. -/
theorem treeDepth_buildDecompTree_le {p : Expr} {k : ℕ} (hk : 1 ≤ k)
    (hp : p ∈ difficultyPartition k) :
    (buildDecompTree p).treeDepth ≤ k - 1 := by
  rw [mem_difficultyPartition] at hp
  have hbound := treeDepth_le_of_isValid (buildDecompTree_isValid p)
    (by simpa [root_buildDecompTree, hp] using hk)
  simpa [root_buildDecompTree, hp] using hbound

/-- Sharpness of Theorem 3: for a basis application `b g` with `1 ≤ g.depth`, `buildDecompTree`
adds exactly one level of depth over `buildDecompTree g`. -/
theorem treeDepth_buildDecompTree_basis {b : BasisFn} {g : Expr} (hg : 1 ≤ g.depth) :
    (buildDecompTree (.basis b g)).treeDepth = 1 + (buildDecompTree g).treeDepth := by
  rw [buildDecompTree_basis_of_one_le hg]
  rfl

/-! ## Table 1, Table 2, and `D_5` Benchmark Witnesses -/

/-- Table 1 witness: `sin(cos(x^2))` (`D_3`) and `cos(x^2)` (`D_2`) satisfy `verifyPair` (V1--V3).
-/
theorem verifyPair_exprSinCosXSq_exprCosXSq :
    verifyPair exprSinCosXSq exprCosXSq :=
  verifyPair_of_isVerifiableEdge_ne_sum (by decide) (chain_rule_verifiable .sin exprCosXSq)

/-- Table 2 witness: the recursive decomposition tree of `sin(cos(tan(x^2)))` (`D_4`) has depth
`3 = 4 - 1`, is valid, and contains `D_4`, `D_3`, `D_2`, and `D_1` nodes. -/
theorem buildDecompTree_exprSinCosTanXSq_props :
    (buildDecompTree exprSinCosTanXSq).IsValid ∧
      (buildDecompTree exprSinCosTanXSq).treeDepth = 3 ∧
      (buildDecompTree exprSinCosTanXSq).vertices =
        [exprSinCosTanXSq, exprCosTanXSq, exprTanXSq, exprXSq] := by
  refine ⟨buildDecompTree_isValid exprSinCosTanXSq, ?_, ?_⟩
  · rw [exprSinCosTanXSq_def, exprCosTanXSq_def, exprTanXSq_def,
      treeDepth_buildDecompTree_basis (by simp),
      treeDepth_buildDecompTree_basis (by simp),
      treeDepth_buildDecompTree_basis (by simp),
      buildDecompTree_of_depth_le_one (by simp)]
    simp
  · rw [exprSinCosTanXSq_def, exprCosTanXSq_def, exprTanXSq_def,
      buildDecompTree_basis_of_one_le (by simp),
      buildDecompTree_basis_of_one_le (by simp),
      buildDecompTree_basis_of_one_le (by simp),
      buildDecompTree_of_depth_le_one (by simp)]
    simp [DecompTree.vertices, DecompTree.verticesList]

/-- `D_5` witness: the recursive decomposition tree of `sin(cos(exp(log(x^2))))` (`D_5`) is valid
and achieves the sharp upper bound `treeDepth = 4 = 5 - 1`. -/
theorem buildDecompTree_exprSinCosExpLogXSq_props :
    (buildDecompTree exprSinCosExpLogXSq).IsValid ∧
      (buildDecompTree exprSinCosExpLogXSq).treeDepth = 4 := by
  refine ⟨buildDecompTree_isValid exprSinCosExpLogXSq, ?_⟩
  rw [exprSinCosExpLogXSq_def,
    treeDepth_buildDecompTree_basis (by simp),
    treeDepth_buildDecompTree_basis (by simp),
    treeDepth_buildDecompTree_basis (by simp),
    treeDepth_buildDecompTree_basis (by simp),
    buildDecompTree_of_depth_le_one (by simp)]
  simp

end Papers.arxiv_2602_07559
