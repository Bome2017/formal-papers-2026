module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyun Ding, Xu Wang, "On the complexity
   of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant
   metric", arXiv:2605.24379, https://arxiv.org/abs/2605.24379. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24379.ExtensionQuotientSetup

import TauCeti.SetTheory.Ordinal.Family

/-!
# Extension Complexity Upper Bound for $\alpha$-CLI Non-Archimedean Polish Groups

This module formalizes the main tree-decomposition and ordinal rank upper bound of Section 6
and Theorem 1.4 of Ding–Wang in Lean with standard axioms, building on
`Papers.arxiv_2605_24379.ExtensionQuotientSetup`: given a non-archimedean Polish group $G$
and a proper closed normal subgroup $N \triangleleft G$, if $N$ is $\alpha$-CLI and $G / N$
is $\beta$-CLI, then $G$ is $\beta \cdot (\omega \cdot \alpha + 1)$-CLI.

## Main declarations

- `Papers.arxiv_2605_24379.IsBaseOrbitNode`, `Papers.arxiv_2605_24379.BaseOrbitNode`,
  `Papers.arxiv_2605_24379.Phi`, `Papers.arxiv_2605_24379.LexNode`,
  `Papers.arxiv_2605_24379.LexRel`, `Papers.arxiv_2605_24379.wellFounded_lexRel`,
  `Papers.arxiv_2605_24379.relRank_lexRel_le`: base tree $T_B$, fiber augmented trees
  $\Phi(s)$, and lexicographic rank upper bound (Lemma 6.7).
- `Papers.arxiv_2605_24379.OrbitBranch`, `Papers.arxiv_2605_24379.psi`,
  `Papers.arxiv_2605_24379.psi_rel`, `Papers.arxiv_2605_24379.psi_eq_of_mem_inter`,
  `Papers.arxiv_2605_24379.Psi`, `Papers.arxiv_2605_24379.isRelHom_Psi`: branch maps,
  order-reversing homomorphism, and compatibility (Lemmas 6.8 and 6.9).
- `Papers.arxiv_2605_24379.lift_treeRank_groupOrbitTreeRel_le_extension`,
  `Papers.arxiv_2605_24379.treeRank_groupOrbitTreeRel_le_extension`,
  `Papers.arxiv_2605_24379.isAlphaCLI_extension_upperBound`: orbit-tree rank bound
  $\rho(T_{\mathcal{G}}^X) \le \rho(\pi(\mathcal{G})) \cdot (\rho(\mathcal{N}) + 1)$
  (Lemma 6.10) and Theorem 6.11 / Theorem 1.4.

## Source correspondence

- `manuV1.tex`, Section 1 (lines 219–221) and Section 6 (lines
  1309–1504): Lemma 6.7, Lemma 6.8, Lemma 6.9, Lemma 6.10, and Theorem 6.11 / Theorem 1.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology

/-! ### 1. Base Tree $T_B$, Fiber Map $\Phi$, Lexicographic Order $(A, R)$, and Lemma 6.7 -/

section LexicographicTree

universe u v

private theorem equivClass_subgroupDGNB_eq {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X] (k : ℕ) (x : X) :
    equivClass (groupOrbitSeq (subgroupDGNB G_seq N) X k) x =
      MulAction.orbit ↥(N ⊓ (G_seq k).toSubgroup) x := by
  rw [equivClass_groupOrbitSeq]
  ext z
  simp only [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨⟨u, huN⟩, huG⟩, rfl⟩; exact ⟨⟨u, huN, mem_subgroupDGNB_iff.mp huG⟩, rfl⟩
  · rintro ⟨⟨g, hgN, hgG⟩, rfl⟩; exact ⟨⟨⟨g, hgN⟩, mem_subgroupDGNB_iff.mpr hgG⟩, rfl⟩

/-- Predicate identifying nodes $(q_{x,n}, N_{q_{x,n}} \cdot x)$ of $T_{\mathcal{N}}^X$ that lie
in the base tree $T_B$. -/
def IsBaseOrbitNode {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (a : GroupOrbitTree (subgroupDGNB G_seq N) X) : Prop :=
  ∃ (x : X) (n : ℕ),
    a.val =
      (qSeq G_seq N x n, MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup) x)

/-- Definitional unfolding of `IsBaseOrbitNode`. -/
theorem isBaseOrbitNode_def {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (a : GroupOrbitTree (subgroupDGNB G_seq N) X) :
    IsBaseOrbitNode G_seq N a ↔
      ∃ (x : X) (n : ℕ),
        a.val = (qSeq G_seq N x n,
          MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup) x) :=
  Iff.rfl

/-- Next jump index $q_{x, n+1}$ computed canonically from any
`GroupOrbitTree (subgroupDGNB G_seq N) X` node $a = (q_{x,n}, N_{q_{x,n}} \cdot x)$. -/
noncomputable def baseNextIdx {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (a : GroupOrbitTree (subgroupDGNB G_seq N) X) : ℕ :=
  a.val.1 + max (stabilizerQuotientIndex (shiftOpenSubgroup G_seq a.val.1)
    (N.comap (G_seq a.val.1).toSubgroup.subtype) a.2.2.nonempty.some) 1

/-- `baseNextIdx` strictly exceeds `a.val.1`. -/
theorem baseNextIdx_gt {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (a : GroupOrbitTree (subgroupDGNB G_seq N) X) :
    a.val.1 < baseNextIdx G_seq N a :=
  lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (le_max_right _ 1) _)

/-- On a base node $(q_{x,n}, N_{q_{x,n}} \cdot x)$, `baseNextIdx` equals $q_{x, n+1}$. -/
theorem baseNextIdx_eq_qSeq_succ {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    {a : GroupOrbitTree (subgroupDGNB G_seq N) X} {x : X} {n : ℕ}
    (hx : a.val = (qSeq G_seq N x n,
      MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup) x)) :
    baseNextIdx G_seq N a = qSeq G_seq N x (n + 1) := by
  have ha1 : a.val.1 = qSeq G_seq N x n := congrArg Prod.fst hx
  have ha2 : a.val.2 = MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup) x :=
    congrArg Prod.snd hx
  let z := a.2.2.nonempty.some
  have hz : z ∈ MulAction.orbit (N.comap (G_seq (qSeq G_seq N x n)).toSubgroup.subtype : Type u)
      x := by
    rw [orbit_comap_eq_orbit_inf, ← ha2]
    exact a.2.2.nonempty.some_mem
  have hs := stabilizerQuotientIndex_eq_of_mem_orbit
    (shiftOpenSubgroup G_seq (qSeq G_seq N x n))
    (N.comap (G_seq (qSeq G_seq N x n)).toSubgroup.subtype) hz
  rw [baseNextIdx, qSeq_succ]
  change a.val.1 + max (stabilizerQuotientIndex (shiftOpenSubgroup G_seq a.val.1)
    (N.comap (G_seq a.val.1).toSubgroup.subtype) z) 1 = _
  rw [ha1, hs]

/-- Base tree $T_B = \{\emptyset\} \cup \{(q_{x,n}, N_{q_{x,n}} \cdot x) \in T_{\mathcal{N}}^X\}$.
-/
inductive BaseOrbitNode {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) (X : Type v) [MulAction G X] : Type v
  | root : BaseOrbitNode G_seq N X
  | node (node : GroupOrbitTree (subgroupDGNB G_seq N) X)
      (isBase : IsBaseOrbitNode G_seq N node) : BaseOrbitNode G_seq N X

/-- Upward-growing tree order $<_{T_B}$ on `BaseOrbitNode G_seq N X`. -/
def BaseOrbitNodeRel {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) (X : Type v) [MulAction G X] :
    BaseOrbitNode G_seq N X → BaseOrbitNode G_seq N X → Prop
  | .root, .node _ _ => True
  | .node a _, .node b _ => GroupOrbitTreeRel (subgroupDGNB G_seq N) X a b
  | _, .root => False

/-- Relation characterization for `BaseOrbitNodeRel` from `.root`. -/
@[simp]
theorem baseOrbitNodeRel_root_node {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) (X : Type v) [MulAction G X]
    (b : GroupOrbitTree (subgroupDGNB G_seq N) X) (hb : IsBaseOrbitNode G_seq N b) :
    BaseOrbitNodeRel G_seq N X .root (.node b hb) := by
  trivial

/-- Relation characterization for `BaseOrbitNodeRel` between non-root nodes. -/
@[simp, grind =]
theorem baseOrbitNodeRel_node_node {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) (X : Type v) [MulAction G X]
    (a b : GroupOrbitTree (subgroupDGNB G_seq N) X) (ha : IsBaseOrbitNode G_seq N a)
    (hb : IsBaseOrbitNode G_seq N b) :
    BaseOrbitNodeRel G_seq N X (.node a ha) (.node b hb) ↔
      GroupOrbitTreeRel (subgroupDGNB G_seq N) X a b := by
  rfl

/-- No node lies strictly below `.root` in `BaseOrbitNodeRel`. -/
@[simp]
theorem not_baseOrbitNodeRel_root {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) (X : Type v) [MulAction G X]
    (s : BaseOrbitNode G_seq N X) :
    ¬ BaseOrbitNodeRel G_seq N X s .root := by
  cases s <;> exact id

/-- For antitone `G_seq`, `BaseOrbitNodeRel G_seq N X` is an upward-growing tree. -/
theorem isTree_baseOrbitNodeRel {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : Antitone G_seq) (N : Subgroup G) (X : Type v)
    [MulAction G X] :
    IsTree (BaseOrbitNodeRel G_seq N X) := by
  have hrN : IsTree (GroupOrbitTreeRel (subgroupDGNB G_seq N) X) :=
    isTree_groupOrbitTreeRel (show Antitone (subgroupDGNB G_seq N) from
      fun _ _ hmn u hu ↦ mem_subgroupDGNB_iff.mpr (hG hmn (mem_subgroupDGNB_iff.mp hu))) X
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    cases s with
    | root => exact id
    | node a _ => exact hrN.irrefl a
  · rintro s t u hst htu
    cases s with
    | root =>
      cases u with
      | root => cases t <;> cases htu
      | node _ _ => exact trivial
    | node _ _ =>
      cases t with
      | root => exact hst.elim
      | node _ _ =>
        cases u with
        | root => exact htu.elim
        | node _ _ => exact hrN.trans hst htu
  · intro s
    cases s with
    | root =>
      exact Set.finite_empty.subset fun t ht ↦ (not_baseOrbitNodeRel_root G_seq N X t ht).elim
    | node b hb =>
      let f : BaseOrbitNode G_seq N X → Option (GroupOrbitTree (subgroupDGNB G_seq N) X)
        | .root => none
        | .node a _ => some a
      have hf_inj : Function.Injective f := fun s₁ s₂ h ↦ by
        cases s₁ <;> cases s₂ <;> simp_all [f]
      have himg : (f '' {t | BaseOrbitNodeRel G_seq N X t (.node b hb)}).Finite := by
        refine ((hrN.pred_finite b).image some |>.insert none).subset ?_
        rintro _ ⟨t, ht, rfl⟩
        cases t with
        | root => exact Or.inl rfl
        | node a _ => exact Or.inr ⟨a, ht, rfl⟩
      exact himg.of_finite_image hf_inj.injOn
  · rintro s t u hts hus
    cases s with
    | root => cases t <;> cases u <;> exact (not_baseOrbitNodeRel_root G_seq N X _ hts).elim
    | node b hb =>
      cases t with
      | root =>
        cases u with
        | root => exact Or.inl rfl
        | node _ _ => exact Or.inr (Or.inl trivial)
      | node a ha =>
        cases u with
        | root => exact Or.inr (Or.inr trivial)
        | node c hc =>
          rcases hrN.pred_total hts hus with rfl | hac | hca
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hac)
          · exact Or.inr (Or.inr hca)

/-- `BaseOrbitNodeRel` is well-founded whenever $N$ is CLI and closed. -/
theorem isWellFoundedTree_baseOrbitNodeRel {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    {N : Subgroup G} (hN : IsClosed (N : Set G)) (hCLI_N : IsCLIGroup N) {X : Type v}
    [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] :
    IsWellFoundedTree (BaseOrbitNodeRel G_seq N X) := by
  have _ : PolishSpace N := hN.polishSpace
  have _ : ContinuousSMul N X :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  have hwfN := hCLI_N.isWellFoundedTree_groupOrbitTreeRel (isDGNB_subgroupDGNB hG N) (X := X)
  rw [isWellFoundedTree_iff_no_strictMono_chain]
  rintro ⟨f, hf⟩
  have hnode : ∀ r : ℕ, ∃ a ha, f (r + 1) = BaseOrbitNode.node a ha := fun r ↦ by
    cases hfr : f (r + 1) with
    | root => exact ((not_baseOrbitNodeRel_root G_seq N X (f r)) (hfr ▸ hf r)).elim
    | node a ha => exact ⟨a, ha, rfl⟩
  choose g hg hgeq using hnode
  refine (isWellFoundedTree_iff_no_strictMono_chain.mp hwfN) ⟨g, fun r ↦ ?_⟩
  have hr := hf (r + 1)
  rw [hgeq r, hgeq (r + 1)] at hr
  exact hr

/-- Rank bound $\rho(T_B) \le \rho(T_{\mathcal{N}}^X) + 1$ and $\mathrm{lift}(\rho(T_B)) \le
\mathrm{lift}(\rho(\mathcal{N}) + 1)$. -/
theorem lift_treeRank_baseOrbitNodeRel_le {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    {N : Subgroup G} (hN : IsClosed (N : Set G)) (hCLI_N : IsCLIGroup N) {X : Type v}
    [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] :
    treeRank (BaseOrbitNodeRel G_seq N X) ≤
        treeRank (GroupOrbitTreeRel (subgroupDGNB G_seq N) X) + 1 ∧
      Ordinal.lift.{u} (treeRank (BaseOrbitNodeRel G_seq N X)) ≤
        Ordinal.lift.{v} (dgnbRank (subgroupDGNB G_seq N) + 1) := by
  have _ : PolishSpace N := hN.polishSpace
  have _ : ContinuousSMul N X :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  have hrB := isTree_baseOrbitNodeRel hG.antitone N X
  have hwfN := hCLI_N.isWellFoundedTree_groupOrbitTreeRel (isDGNB_subgroupDGNB hG N) (X := X)
  have hwfB := isWellFoundedTree_baseOrbitNodeRel hG hN hCLI_N (X := X)
  have hnode_le : ∀ (a : GroupOrbitTree (subgroupDGNB G_seq N) X)
      (ha : IsBaseOrbitNode G_seq N a),
      treeNodeRank (BaseOrbitNodeRel G_seq N X) (.node a ha) ≤
        treeNodeRank (GroupOrbitTreeRel (subgroupDGNB G_seq N) X) a := by
    suffices ∀ s : BaseOrbitNode G_seq N X, ∀ a ha, s = .node a ha →
        treeNodeRank (BaseOrbitNodeRel G_seq N X) s ≤
          treeNodeRank (GroupOrbitTreeRel (subgroupDGNB G_seq N) X) a from
      fun a ha ↦ this (.node a ha) a ha rfl
    intro s
    induction s using hwfB.induction with
    | h s ih =>
      rintro a ha rfl
      rw [treeNodeRank_eq hwfB (.node a ha)]
      refine Ordinal.iSup_le fun t ↦ ?_
      cases ht : t.1 with
      | root => exact ((not_baseOrbitNodeRel_root G_seq N X (.node a ha)) (ht ▸ t.2)).elim
      | node b hb =>
        have hab : GroupOrbitTreeRel (subgroupDGNB G_seq N) X a b := by
          have := t.2; rwa [ht] at this
        have hlt := treeNodeRank_lt_of_rel hwfN hab
        have hlt' : treeNodeRank (BaseOrbitNodeRel G_seq N X) (.node b hb) <
            treeNodeRank (GroupOrbitTreeRel (subgroupDGNB G_seq N) X) a := by
          rw [← ht]
          exact (ih t.1 t.2 b hb ht).trans_lt hlt
        exact Order.succ_le_of_lt hlt'
  have hroot0 : treeLevel (BaseOrbitNodeRel G_seq N X) 0 = {.root} := by
    ext s
    rw [mem_treeLevel_iff, hrB.treeLength_eq_zero_iff, mem_singleton_iff]
    constructor
    · intro hs
      cases s with
      | root => rfl
      | node a ha => exact (hs .root trivial).elim
    · rintro rfl t ht
      exact not_baseOrbitNodeRel_root G_seq N X t ht
  have hrank_le : treeRank (BaseOrbitNodeRel G_seq N X) ≤
      treeRank (GroupOrbitTreeRel (subgroupDGNB G_seq N) X) + 1 := by
    rw [hrB.treeRank_eq_succ_of_level_zero_singleton hwfB hroot0, Order.succ_eq_add_one]
    refine add_le_add ?_ le_rfl
    rw [treeNodeRank_eq hwfB .root]
    refine Ordinal.iSup_le fun t ↦ ?_
    cases ht : t.1 with
    | root =>
      have hrel := t.2
      rw [ht] at hrel
      exact (not_baseOrbitNodeRel_root G_seq N X .root hrel).elim
    | node a ha =>
      exact Order.succ_le_of_lt ((hnode_le a ha).trans_lt (treeNodeRank_lt_treeRank hwfN a))
  refine ⟨hrank_le, (Ordinal.lift_le.mpr hrank_le).trans ?_⟩
  rw [Ordinal.lift_add, Ordinal.lift_one, Ordinal.lift_add, Ordinal.lift_one]
  exact add_le_add
    (lift_treeRank_groupOrbitTreeRel_le_dgnbRank hCLI_N (isDGNB_subgroupDGNB hG N)) le_rfl

/-- $G_{q_{x, n+1}}$-invariant fiber `SubMulAction` $N_{q_{x, n}} \cdot x \subseteq X$ for a base
node $(q_{x, n}, N_{q_{x, n}} \cdot x)$. -/
def baseOrbitFiber {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (a : GroupOrbitTree (subgroupDGNB G_seq N) X) (ha : IsBaseOrbitNode G_seq N a) :
    SubMulAction ↥(G_seq (baseNextIdx G_seq N a)) X where
  carrier := a.val.2
  smul_mem' g y hy := by
    obtain ⟨x, n, hx⟩ := ha
    have hidx : baseNextIdx G_seq N a = qSeq G_seq N x (n + 1) :=
      baseNextIdx_eq_qSeq_succ G_seq N hx
    have ha2 : a.val.2 = MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup) x :=
      congrArg Prod.snd hx
    rw [ha2] at hy ⊢
    rw [← orbit_qSeq_succ hG N x n]
    obtain ⟨⟨k, hk⟩, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    have hg_mem : (g : G) ∈ (G_seq (qSeq G_seq N x (n + 1))).toSubgroup := by
      rw [← hidx]; exact g.2
    refine MulAction.mem_orbit_iff.mpr ⟨⟨(g : G) * k, Subgroup.mul_mem _
      (Subgroup.mem_sup_left hg_mem) (Subgroup.mem_sup_right hk)⟩, ?_⟩
    simp only [Subgroup.smul_def, mul_smul]
    rfl

/-- Membership characterization for `baseOrbitFiber`. -/
@[simp, grind =]
theorem mem_baseOrbitFiber_iff {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    {a : GroupOrbitTree (subgroupDGNB G_seq N) X} {ha : IsBaseOrbitNode G_seq N a} {y : X} :
    y ∈ baseOrbitFiber hG N a ha ↔ y ∈ a.val.2 := by
  rfl

/-- Fiber augmented orbit tree $\Phi(s)$ attached to each node $s \in T_B$. -/
inductive Phi {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] : BaseOrbitNode G_seq N X → Type v
  | root : GroupOrbitTreePlus (quotientDGNB G_seq N) (OrbitQuotient N X) → Phi hG N .root
  | node (a : GroupOrbitTree (subgroupDGNB G_seq N) X) (ha : IsBaseOrbitNode G_seq N a) :
      GroupOrbitTreePlus (shiftedQuotientDGNB G_seq N (baseNextIdx G_seq N a))
        (OrbitQuotient (N.comap (G_seq (baseNextIdx G_seq N a)).toSubgroup.subtype)
          (baseOrbitFiber hG N a ha)) →
      Phi hG N (.node a ha)

/-- Tree order $<_{\Phi(s)}$ on each fiber `Phi hG N s`. -/
def PhiRel {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] : ∀ s : BaseOrbitNode G_seq N X, Phi hG N s → Phi hG N s → Prop
  | .root, .root C, .root D =>
      GroupOrbitTreePlusRel (quotientDGNB G_seq N) (OrbitQuotient N X) C D
  | .node a ha, .node _ _ C, .node _ _ D =>
      GroupOrbitTreePlusRel (shiftedQuotientDGNB G_seq N (baseNextIdx G_seq N a))
        (OrbitQuotient (N.comap (G_seq (baseNextIdx G_seq N a)).toSubgroup.subtype)
          (baseOrbitFiber hG N a ha)) C D

/-- `PhiRel` on `.root` agrees with `GroupOrbitTreePlusRel` on $X / N$. -/
@[simp, grind =]
theorem phiRel_root_iff {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (C D : GroupOrbitTreePlus (quotientDGNB G_seq N) (OrbitQuotient N X)) :
    PhiRel hG N .root (.root C) (.root D) ↔
      GroupOrbitTreePlusRel (quotientDGNB G_seq N) (OrbitQuotient N X) C D := by
  rfl

/-- `PhiRel` on `.node a ha` agrees with `GroupOrbitTreePlusRel` on the fiber quotient. -/
@[simp, grind =]
theorem phiRel_node_iff {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (a : GroupOrbitTree (subgroupDGNB G_seq N) X) (ha : IsBaseOrbitNode G_seq N a)
    (C D : GroupOrbitTreePlus (shiftedQuotientDGNB G_seq N (baseNextIdx G_seq N a))
      (OrbitQuotient (N.comap (G_seq (baseNextIdx G_seq N a)).toSubgroup.subtype)
        (baseOrbitFiber hG N a ha))) :
    PhiRel hG N (.node a ha) (.node a ha C) (.node a ha D) ↔
      GroupOrbitTreePlusRel (shiftedQuotientDGNB G_seq N (baseNextIdx G_seq N a))
        (OrbitQuotient (N.comap (G_seq (baseNextIdx G_seq N a)).toSubgroup.subtype)
          (baseOrbitFiber hG N a ha)) C D := by
  rfl

private theorem isTreeIso_phiRel_root {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] :
    IsTreeIso (PhiRel hG N (X := X) .root)
      (GroupOrbitTreePlusRel (quotientDGNB G_seq N) (OrbitQuotient N X)) :=
  ⟨fun | .root C => C,
    ⟨fun | .root _, .root _, h => congrArg Phi.root h, fun C => ⟨.root C, rfl⟩⟩,
    fun | .root _, .root _ => Iff.rfl⟩

private theorem isTreeIso_phiRel_node {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (a : GroupOrbitTree (subgroupDGNB G_seq N) X)
    (ha : IsBaseOrbitNode G_seq N a) :
    IsTreeIso (PhiRel hG N (.node a ha))
      (GroupOrbitTreePlusRel (shiftedQuotientDGNB G_seq N (baseNextIdx G_seq N a))
        (OrbitQuotient (N.comap (G_seq (baseNextIdx G_seq N a)).toSubgroup.subtype)
          (baseOrbitFiber hG N a ha))) :=
  ⟨fun | .node _ _ C => C,
    ⟨fun | .node _ _ _, .node _ _ _, h => congrArg (Phi.node a ha) h,
      fun C => ⟨.node a ha C, rfl⟩⟩,
    fun | .node _ _ _, .node _ _ _ => Iff.rfl⟩

/-- Ambient lexicographic set $A = \bigcup_{s \in T_B} \{s\} \times \Phi(s)$. -/
structure LexNode {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    (X : Type v) [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] : Type v where
  /-- Base tree node $s \in T_B$. -/
  base : BaseOrbitNode G_seq N X
  /-- Fiber tree node $C \in \Phi(s)$. -/
  fiber : Phi hG N base

/-- Reverse lexicographic relation $(t, D) \mathrel{R} (s, C) \iff s <_{T_B} t \lor (s = t \land C
<_{\Phi(s)} D)$ on `LexNode`. -/
def LexRel {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] : LexNode hG N X → LexNode hG N X → Prop
  | ⟨t, D⟩, ⟨s, C⟩ =>
      BaseOrbitNodeRel G_seq N X s t ∨ ∃ h : s = t, PhiRel hG N s C (h.symm ▸ D)

/-- Definitional characterization of `LexRel`. -/
@[simp, grind =]
theorem lexRel_iff {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (t s : BaseOrbitNode G_seq N X) (D : Phi hG N t) (C : Phi hG N s) :
    LexRel hG N ⟨t, D⟩ ⟨s, C⟩ ↔
      BaseOrbitNodeRel G_seq N X s t ∨ ∃ h : s = t, PhiRel hG N s C (h.symm ▸ D) := by
  rfl

/-- `LexRel` is well-founded whenever `BaseOrbitNodeRel` and every `PhiRel` fiber are
well-founded. -/
theorem wellFounded_lexRel {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (hwfB : IsWellFoundedTree (BaseOrbitNodeRel G_seq N X))
    (hwfPhi : ∀ s : BaseOrbitNode G_seq N X, IsWellFoundedTree (PhiRel hG N s)) :
    WellFounded (LexRel hG N (X := X)) := by
  refine ⟨fun ⟨s, C⟩ ↦ ?_⟩
  induction s using hwfB.induction with
  | h s ih_s =>
    induction C using (hwfPhi s).induction with
    | h C ih_C =>
      refine Acc.intro (⟨s, C⟩ : LexNode hG N X) fun p hrel ↦ ?_
      rcases p with ⟨t, D⟩
      rcases hrel with hst | ⟨rfl, hCD⟩
      · exact ih_s t hst D
      · exact ih_C D hCD

/-- Lexicographic rank upper bound $\rho(R) \le (\sup_{s \in T_B} \rho(\Phi(s))) \cdot
\rho(T_B)$. -/
theorem relRank_lexRel_le {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (hwfB : IsWellFoundedTree (BaseOrbitNodeRel G_seq N X))
    (hwfPhi : ∀ s : BaseOrbitNode G_seq N X, IsWellFoundedTree (PhiRel hG N s)) :
    relRank (LexRel hG N (X := X)) ≤
      (⨆ s : BaseOrbitNode G_seq N X, treeRank (PhiRel hG N s)) *
        treeRank (BaseOrbitNodeRel G_seq N X) := by
  have hwfR := wellFounded_lexRel hG N hwfB hwfPhi
  set β : Ordinal.{v} := ⨆ s : BaseOrbitNode G_seq N X, treeRank (PhiRel hG N s)
  have hnode : ∀ p : LexNode hG N X,
      relNodeRank (LexRel hG N) p ≤
        β * treeNodeRank (BaseOrbitNodeRel G_seq N X) p.base +
          treeNodeRank (PhiRel hG N p.base) p.fiber := by
    intro p
    induction p using hwfR.induction with
    | h p ih =>
      rcases p with ⟨s, C⟩
      rw [relNodeRank_eq hwfR ⟨s, C⟩]
      refine Ordinal.iSup_le fun ⟨⟨t, D⟩, hrel⟩ ↦ Order.succ_le_of_lt ?_
      have hih := ih ⟨t, D⟩ hrel
      rcases hrel with hst | ⟨rfl, hCD⟩
      · have hD_lt : treeNodeRank (PhiRel hG N t) D < β :=
          (treeNodeRank_lt_treeRank (hwfPhi t) D).trans_le
            (Ordinal.le_iSup (fun u : BaseOrbitNode G_seq N X ↦ treeRank (PhiRel hG N u)) t)
        have hts_succ : Order.succ (treeNodeRank (BaseOrbitNodeRel G_seq N X) t) ≤
            treeNodeRank (BaseOrbitNodeRel G_seq N X) s :=
          Order.succ_le_of_lt (treeNodeRank_lt_of_rel hwfB hst)
        have hlt1 : β * treeNodeRank (BaseOrbitNodeRel G_seq N X) t +
            treeNodeRank (PhiRel hG N t) D <
            β * treeNodeRank (BaseOrbitNodeRel G_seq N X) t + β :=
          (isNormal_add_right _).strictMono hD_lt
        rw [← Ordinal.mul_succ] at hlt1
        exact hih.trans_lt (hlt1.trans_le ((mul_le_mul_right hts_succ β).trans le_self_add))
      · have hDC : treeNodeRank (PhiRel hG N s) D < treeNodeRank (PhiRel hG N s) C :=
          treeNodeRank_lt_of_rel (hwfPhi s) hCD
        exact hih.trans_lt ((isNormal_add_right _).strictMono hDC)
  rw [relRank_eq hwfR]
  refine Ordinal.iSup_le fun ⟨s, C⟩ ↦ Order.succ_le_of_lt ?_
  have hC_lt : treeNodeRank (PhiRel hG N s) C < β :=
    (treeNodeRank_lt_treeRank (hwfPhi s) C).trans_le
      (Ordinal.le_iSup (fun u : BaseOrbitNode G_seq N X ↦ treeRank (PhiRel hG N u)) s)
  have hs_succ : Order.succ (treeNodeRank (BaseOrbitNodeRel G_seq N X) s) ≤
      treeRank (BaseOrbitNodeRel G_seq N X) :=
    Order.succ_le_of_lt (treeNodeRank_lt_treeRank hwfB s)
  have hlt1 : β * treeNodeRank (BaseOrbitNodeRel G_seq N X) s +
      treeNodeRank (PhiRel hG N s) C <
      β * treeNodeRank (BaseOrbitNodeRel G_seq N X) s + β :=
    (isNormal_add_right _).strictMono hC_lt
  rw [← Ordinal.mul_succ] at hlt1
  exact (hnode ⟨s, C⟩).trans_lt (hlt1.trans_le (mul_le_mul_right hs_succ β))

end LexicographicTree

/-! ### 2. Branch Maps $\psi_x$, Compatibility $\Psi$, Lemma 6.10, and Theorem 1.4 -/

section BranchMapsAndMainTheorem

universe u v

/-- Branch $I_x = \{(n, G_n \cdot x) \in T_{\mathcal{G}}^X\}$ of a point $x \in X$. -/
def OrbitBranch {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    {X : Type v} [MulAction G X] (x : X) : Set (GroupOrbitTree G_seq X) :=
  { a : GroupOrbitTree G_seq X | a.val.2 = equivClass (groupOrbitSeq G_seq X a.val.1) x }

/-- Membership characterization for `OrbitBranch`. -/
@[simp, grind =]
theorem mem_orbitBranch_iff {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} {X : Type v} [MulAction G X] {x : X}
    {a : GroupOrbitTree G_seq X} :
    a ∈ OrbitBranch G_seq x ↔ a.val.2 = equivClass (groupOrbitSeq G_seq X a.val.1) x := by
  rfl

/-- Unique jump-interval index $i \in \mathbb{N}$ such that $q_{x, i} \le n < q_{x, i+1}$. -/
noncomputable def jumpIndex {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (x : X) (n : ℕ) : ℕ :=
  Nat.find (⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (id_le_qSeq G_seq N x (n + 1))⟩ :
    ∃ i : ℕ, n < qSeq G_seq N x (i + 1))

private theorem jumpIndex_spec {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (x : X) (n : ℕ) :
    qSeq G_seq N x (jumpIndex G_seq N x n) ≤ n ∧
      n < qSeq G_seq N x (jumpIndex G_seq N x n + 1) := by
  have hhex : ∃ i : ℕ, n < qSeq G_seq N x (i + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (id_le_qSeq G_seq N x (n + 1))⟩
  refine ⟨?_, Nat.find_spec hhex⟩
  cases hidx : jumpIndex G_seq N x n with
  | zero => rw [qSeq_zero]; exact Nat.zero_le n
  | succ j =>
    have hnot : ¬ n < qSeq G_seq N x (j + 1) := Nat.find_min hhex (show j < Nat.find hhex by
      change j < jumpIndex G_seq N x n; rw [hidx]; exact Nat.lt_succ_self j)
    exact Nat.le_of_not_lt hnot

private theorem jumpIndex_eq_of_mem_Ico {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (x : X) {n i : ℕ} (hlo : qSeq G_seq N x i ≤ n) (hhi : n < qSeq G_seq N x (i + 1)) :
    jumpIndex G_seq N x n = i := by
  obtain ⟨hj_lo, hj_hi⟩ := jumpIndex_spec G_seq N x n
  set j := jumpIndex G_seq N x n
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have := (strictMono_qSeq G_seq N x).monotone (Nat.add_one_le_of_lt hlt)
    omega
  · rfl
  · have := (strictMono_qSeq G_seq N x).monotone (Nat.add_one_le_of_lt hgt)
    omega

private theorem jumpIndex_mono {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (x : X) {m n : ℕ} (hmn : m ≤ n) :
    jumpIndex G_seq N x m ≤ jumpIndex G_seq N x n := by
  by_contra hlt
  push Not at hlt
  have hm_lo := (jumpIndex_spec G_seq N x m).1
  have hn_hi := (jumpIndex_spec G_seq N x n).2
  have hle := (strictMono_qSeq G_seq N x).monotone (Nat.add_one_le_of_lt hlt)
  omega

private theorem stabilizerQuotientIndex_shift_zero {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) {X : Type v}
    [MulAction G X] (x : X) :
    stabilizerQuotientIndex (shiftOpenSubgroup G_seq 0)
      (N.comap (G_seq 0).toSubgroup.subtype) x =
      stabilizerQuotientIndex G_seq N x := by
  have htop : (G_seq 0).toSubgroup = ⊤ := by rw [hG.zero_eq_top]; rfl
  have horbN : MulAction.orbit (N.comap (G_seq 0).toSubgroup.subtype : Type u) x =
      MulAction.orbit (N : Type u) x := by
    rw [orbit_comap_eq_orbit_inf, htop, inf_top_eq]
  have horb_sup : ∀ p : ℕ,
      MulAction.orbit ↥((shiftOpenSubgroup G_seq 0 p).toSubgroup ⊔
        N.comap (G_seq 0).toSubgroup.subtype) x =
        MulAction.orbit ↥((G_seq p).toSubgroup ⊔ N) x := fun p ↦ by
    have h1 := orbit_sup_comap_eq_orbit_sup_inf (G_seq 0) (hG.antitone (Nat.zero_le p)) N x
    have hinf : N ⊓ (G_seq 0).toSubgroup = N := by rw [htop, inf_top_eq]
    rw [hinf] at h1
    rw [toSubgroup_shiftOpenSubgroup, Nat.zero_add]
    exact h1
  simp only [stabilizerQuotientIndex_def]
  refine congrArg sInf (Set.ext fun p ↦ ?_)
  exact ⟨fun h ↦ (horb_sup p).symm.trans (h.trans horbN),
    fun h ↦ (horb_sup p).trans (h.trans horbN.symm)⟩

private theorem mem_orbitTreePlus_root {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [MulAction G X] (x : X) {n : ℕ} (hn : n < qSeq G_seq N x 1) :
    IsNonsingletonEquivClass
        (groupOrbitSeq (quotientDGNB G_seq N) (OrbitQuotient N X) n)
        (equivClass (groupOrbitSeq (quotientDGNB G_seq N) (OrbitQuotient N X) n)
          (OrbitQuotient.mk N x)) ∨
      (n = 0 ∧ ∃ q : OrbitQuotient N X,
        equivClass (groupOrbitSeq (quotientDGNB G_seq N) (OrbitQuotient N X) n)
          (OrbitQuotient.mk N x) =
          equivClass (groupOrbitSeq (quotientDGNB G_seq N) (OrbitQuotient N X) 0) q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Or.inr ⟨rfl, OrbitQuotient.mk N x, rfl⟩
  · refine Or.inl ?_
    by_contra hnot
    have hlt_s : n < stabilizerQuotientIndex G_seq N x := by
      rw [qSeq_succ, qSeq_zero, zero_add, stabilizerQuotientIndex_shift_zero hG N x] at hn
      omega
    have hsing : MulAction.orbit (N.quotientOpenSubgroup (G_seq n)).toSubgroup
        (OrbitQuotient.mk N x) = {OrbitQuotient.mk N x} := by
      ext q
      simp only [mem_singleton_iff]
      refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ MulAction.mem_orbit_self _⟩
      by_contra hne
      apply hnot
      refine isNonsingletonEquivClass_equivClass_iff.mpr ⟨q, hne, ?_⟩
      change q ∈ equivClass (groupOrbitSeq (quotientDGNB G_seq N) (OrbitQuotient N X) n)
        (OrbitQuotient.mk N x)
      rw [equivClass_groupOrbitSeq, quotientDGNB_def]
      exact hq
    exact (stabilizerQuotientIndex_le_of_orbit_quotientOpenSubgroup_eq G_seq N hsing).not_gt hlt_s

private theorem mem_orbitTreePlus_succ {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (a₀ : GroupOrbitTree (subgroupDGNB G_seq N) X)
    (ha₀ : IsBaseOrbitNode G_seq N a₀) (x : X) (hx : x ∈ a₀.val.2) {n : ℕ}
    (hlo : baseNextIdx G_seq N a₀ ≤ n)
    (hhi : n < baseNextIdx G_seq N a₀ + max (stabilizerQuotientIndex
      (shiftOpenSubgroup G_seq (baseNextIdx G_seq N a₀))
      (N.comap (G_seq (baseNextIdx G_seq N a₀)).toSubgroup.subtype) x) 1) :
    let k₁ := baseNextIdx G_seq N a₀
    let K₁ := N.comap (G_seq k₁).toSubgroup.subtype
    let Y₁ := baseOrbitFiber hG N a₀ ha₀
    let x₁ : Y₁ := ⟨x, hx⟩
    IsNonsingletonEquivClass
        (groupOrbitSeq (shiftedQuotientDGNB G_seq N k₁) (OrbitQuotient K₁ Y₁) (n - k₁))
        (equivClass (groupOrbitSeq (shiftedQuotientDGNB G_seq N k₁) (OrbitQuotient K₁ Y₁)
          (n - k₁)) (OrbitQuotient.mk K₁ x₁)) ∨
      (n - k₁ = 0 ∧ ∃ q : OrbitQuotient K₁ Y₁,
        equivClass (groupOrbitSeq (shiftedQuotientDGNB G_seq N k₁) (OrbitQuotient K₁ Y₁) (n - k₁))
          (OrbitQuotient.mk K₁ x₁) =
          equivClass (groupOrbitSeq (shiftedQuotientDGNB G_seq N k₁) (OrbitQuotient K₁ Y₁) 0)
            q) := by
  intro k₁ K₁ Y₁ x₁
  rcases Nat.eq_zero_or_pos (n - k₁) with hm0 | hm_pos
  · exact Or.inr ⟨hm0, OrbitQuotient.mk K₁ x₁, by rw [hm0]⟩
  · refine Or.inl ?_
    by_contra hnot
    have hlt_s : n - k₁ < stabilizerQuotientIndex (shiftOpenSubgroup G_seq k₁) K₁ x := by
      change n < k₁ +
        max (stabilizerQuotientIndex (shiftOpenSubgroup G_seq k₁) K₁ x) 1 at hhi
      omega
    have _ : IsTopologicalGroup (G_seq k₁) :=
      inferInstanceAs (IsTopologicalGroup (G_seq k₁).toSubgroup)
    have hsing_Y₁ : MulAction.orbit
        (K₁.quotientOpenSubgroup (shiftOpenSubgroup G_seq k₁ (n - k₁))).toSubgroup
        (OrbitQuotient.mk K₁ x₁) = {OrbitQuotient.mk K₁ x₁} := by
      ext q
      simp only [mem_singleton_iff]
      refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ MulAction.mem_orbit_self _⟩
      by_contra hne
      apply hnot
      refine isNonsingletonEquivClass_equivClass_iff.mpr ⟨q, hne, ?_⟩
      change q ∈ equivClass (groupOrbitSeq (shiftedQuotientDGNB G_seq N k₁) (OrbitQuotient K₁ Y₁)
        (n - k₁)) (OrbitQuotient.mk K₁ x₁)
      rw [equivClass_groupOrbitSeq, shiftedQuotientDGNB_def]
      exact hq
    have hsing_X : MulAction.orbit
        (K₁.quotientOpenSubgroup (shiftOpenSubgroup G_seq k₁ (n - k₁))).toSubgroup
        (OrbitQuotient.mk K₁ x) = {OrbitQuotient.mk K₁ x} := by
      ext q
      simp only [MulAction.mem_orbit_iff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨u, hu⟩, rfl⟩
        rw [K₁.toSubgroup_quotientOpenSubgroup, Subgroup.mem_map] at hu
        obtain ⟨g, hg, rfl⟩ := hu
        have hqY : (QuotientGroup.mk g : (G_seq k₁) ⧸ K₁) • OrbitQuotient.mk K₁ x₁ ∈
            ({OrbitQuotient.mk K₁ x₁} : Set (OrbitQuotient K₁ Y₁)) := by
          rw [← hsing_Y₁]
          exact ⟨⟨QuotientGroup.mk g, by
            rw [K₁.toSubgroup_quotientOpenSubgroup]
            exact Subgroup.mem_map_of_mem _ hg⟩, rfl⟩
        rw [mem_singleton_iff, OrbitQuotient.smul_mk, OrbitQuotient.mk_eq_iff] at hqY
        obtain ⟨k, hk, hkx⟩ := hqY
        change (QuotientGroup.mk g : (G_seq k₁) ⧸ K₁) • OrbitQuotient.mk K₁ x =
          OrbitQuotient.mk K₁ x
        rw [OrbitQuotient.smul_mk, OrbitQuotient.mk_eq_iff]
        exact ⟨k, hk, congrArg Subtype.val hkx⟩
      · rintro rfl
        exact ⟨1, one_smul _ _⟩
    exact (stabilizerQuotientIndex_le_of_orbit_quotientOpenSubgroup_eq
      (shiftOpenSubgroup G_seq k₁) K₁ hsing_X).not_gt hlt_s

private theorem orbit_base_nontrivial_of_branch {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] {x : X} {a : GroupOrbitTree G_seq X} (ha : a ∈ OrbitBranch G_seq x)
    {j : ℕ} (hlo : qSeq G_seq N x (j + 1) ≤ a.val.1) :
    (MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x j)).toSubgroup) x).Nontrivial := by
  have ha_orb : a.val.2 = MulAction.orbit (G_seq a.val.1).toSubgroup x := by
    rw [mem_orbitBranch_iff.mp ha, equivClass_groupOrbitSeq]
  have hsub1 : MulAction.orbit (G_seq a.val.1).toSubgroup x ⊆
      MulAction.orbit (G_seq (qSeq G_seq N x (j + 1))).toSubgroup x :=
    orbit_subset_of_le (OpenSubgroup.toSubgroup_le.mpr (hG.antitone hlo)) x
  have hsub2 : MulAction.orbit (G_seq (qSeq G_seq N x (j + 1))).toSubgroup x ⊆
      MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x j)).toSubgroup) x := by
    rw [← orbit_qSeq_succ hG N x j]
    exact orbit_subset_of_le le_sup_left x
  exact a.2.2.mono (by rw [ha_orb]; exact hsub1.trans hsub2)

private noncomputable def baseNodeOfBranch {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (x : X) (j : ℕ)
    (hnt : (MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x j)).toSubgroup) x).Nontrivial) :
    GroupOrbitTree (subgroupDGNB G_seq N) X :=
  ⟨(qSeq G_seq N x j, MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x j)).toSubgroup) x),
    ⟨⟨x, (equivClass_subgroupDGNB_eq G_seq N (qSeq G_seq N x j) x).symm⟩, hnt⟩⟩

private theorem baseNodeOfBranch_isBase {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X]
    (x : X) (j : ℕ)
    (hnt : (MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x j)).toSubgroup) x).Nontrivial) :
    IsBaseOrbitNode G_seq N (baseNodeOfBranch G_seq N x j hnt) :=
  ⟨x, j, rfl⟩

private noncomputable def psiZero {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (x : X) (a : GroupOrbitTree G_seq X) (hlt : a.val.1 < qSeq G_seq N x 1) :
    LexNode hG N X :=
  ⟨.root, .root ⟨(a.val.1, equivClass (groupOrbitSeq (quotientDGNB G_seq N) (OrbitQuotient N X)
    a.val.1) (OrbitQuotient.mk N x)), mem_orbitTreePlus_root hG N x hlt⟩⟩

private noncomputable def psiSucc {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (x : X) (a : GroupOrbitTree G_seq X) (ha : a ∈ OrbitBranch G_seq x)
    (j : ℕ) (hlo : qSeq G_seq N x (j + 1) ≤ a.val.1) (hhi : a.val.1 < qSeq G_seq N x (j + 2)) :
    LexNode hG N X :=
  let hnt := orbit_base_nontrivial_of_branch hG N ha hlo
  let a₀ := baseNodeOfBranch G_seq N x j hnt
  let ha₀ := baseNodeOfBranch_isBase G_seq N x j hnt
  let k₁ := baseNextIdx G_seq N a₀
  let K₁ := N.comap (G_seq k₁).toSubgroup.subtype
  let Y₁ := baseOrbitFiber hG N a₀ ha₀
  let hx : x ∈ a₀.val.2 := MulAction.mem_orbit_self x
  let x₁ : Y₁ := ⟨x, hx⟩
  let hk₁ : k₁ = qSeq G_seq N x (j + 1) := baseNextIdx_eq_qSeq_succ G_seq N rfl
  let hlo' : k₁ ≤ a.val.1 := hk₁ ▸ hlo
  have hhi' : a.val.1 <
      k₁ + max (stabilizerQuotientIndex (shiftOpenSubgroup G_seq k₁) K₁ x) 1 := by
    have htmp : ∀ m, m = qSeq G_seq N x (j + 1) →
        a.val.1 < m + max (stabilizerQuotientIndex (shiftOpenSubgroup G_seq m)
          (N.comap (G_seq m).toSubgroup.subtype) x) 1 := by
      rintro _ rfl; rwa [← qSeq_succ]
    exact htmp k₁ hk₁
  ⟨.node a₀ ha₀, .node a₀ ha₀
    ⟨(a.val.1 - k₁, equivClass (groupOrbitSeq (shiftedQuotientDGNB G_seq N k₁)
      (OrbitQuotient K₁ Y₁) (a.val.1 - k₁)) (OrbitQuotient.mk K₁ x₁)),
      mem_orbitTreePlus_succ hG N a₀ ha₀ x hx hlo' hhi'⟩⟩

private noncomputable def psiAux {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (x : X) (a : GroupOrbitTree G_seq X) (ha : a ∈ OrbitBranch G_seq x) :
    ∀ i : ℕ, qSeq G_seq N x i ≤ a.val.1 → a.val.1 < qSeq G_seq N x (i + 1) → LexNode hG N X
  | 0, _, hhi => psiZero hG N x a hhi
  | j + 1, hlo, hhi => psiSucc hG N x a ha j hlo hhi

/-- Order-reversing branch map $\psi_x : I_x \to A$ sending nodes along `OrbitBranch` to
`LexNode`. -/
noncomputable def psi {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (x : X) (a : OrbitBranch G_seq (X := X) x) : LexNode hG N X :=
  psiAux hG N x a.1 a.2 (jumpIndex G_seq N x a.1.val.1)
    (jumpIndex_spec G_seq N x a.1.val.1).1 (jumpIndex_spec G_seq N x a.1.val.1).2

private theorem psiAux_eq_of_eq {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (x : X) (a : GroupOrbitTree G_seq X) (ha : a ∈ OrbitBranch G_seq x)
    {i j : ℕ} (hij : i = j)
    (hlo₁ : qSeq G_seq N x i ≤ a.val.1) (hhi₁ : a.val.1 < qSeq G_seq N x (i + 1))
    (hlo₂ : qSeq G_seq N x j ≤ a.val.1) (hhi₂ : a.val.1 < qSeq G_seq N x (j + 1)) :
    psiAux hG N x a ha i hlo₁ hhi₁ = psiAux hG N x a ha j hlo₂ hhi₂ := by
  subst hij; rfl

private theorem psi_eq_psiAux {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (x : X) (a : OrbitBranch G_seq (X := X) x)
    {i : ℕ} (hlo : qSeq G_seq N x i ≤ a.1.val.1) (hhi : a.1.val.1 < qSeq G_seq N x (i + 1)) :
    psi hG N x a = psiAux hG N x a.1 a.2 i hlo hhi :=
  psiAux_eq_of_eq hG N x a.1 a.2 (jumpIndex_eq_of_mem_Ico G_seq N x hlo hhi) _ _ hlo hhi

/-- Each branch map $\psi_x$ reverses the orbit-tree order into `LexRel`. -/
theorem psi_rel {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (x : X) {a b : OrbitBranch G_seq (X := X) x} (hab : GroupOrbitTreeRel G_seq X a.1 b.1) :
    LexRel hG N (psi hG N x b) (psi hG N x a) := by
  have hm_lt : a.1.val.1 < b.1.val.1 := hab.1
  have hij : jumpIndex G_seq N x a.1.val.1 ≤ jumpIndex G_seq N x b.1.val.1 :=
    jumpIndex_mono G_seq N x hm_lt.le
  obtain ⟨i, hi_eq⟩ : ∃ i, jumpIndex G_seq N x a.1.val.1 = i := ⟨_, rfl⟩
  obtain ⟨j, hj_eq⟩ : ∃ j, jumpIndex G_seq N x b.1.val.1 = j := ⟨_, rfl⟩
  have ha_spec : qSeq G_seq N x i ≤ a.1.val.1 ∧ a.1.val.1 < qSeq G_seq N x (i + 1) := by
    rw [← hi_eq]; exact jumpIndex_spec G_seq N x a.1.val.1
  have hb_spec : qSeq G_seq N x j ≤ b.1.val.1 ∧ b.1.val.1 < qSeq G_seq N x (j + 1) := by
    rw [← hj_eq]; exact jumpIndex_spec G_seq N x b.1.val.1
  rw [hi_eq, hj_eq] at hij
  rw [psi_eq_psiAux hG N x a ha_spec.1 ha_spec.2,
    psi_eq_psiAux hG N x b hb_spec.1 hb_spec.2]
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · cases i with
    | zero =>
      refine Or.inr ⟨rfl, ?_⟩
      change GroupOrbitTreePlusRel (quotientDGNB G_seq N) (OrbitQuotient N X) _ _
      refine ⟨hm_lt, equivClass_mono
        (antitone_groupOrbitSeq (isDGNB_quotientDGNB hG N).antitone _ hm_lt.le) _⟩
    | succ k =>
      refine Or.inr ⟨rfl, ?_⟩
      change GroupOrbitTreePlusRel _ _ _ _
      have hnt_a := orbit_base_nontrivial_of_branch hG N a.2 ha_spec.1
      let a₀ := baseNodeOfBranch G_seq N x k hnt_a
      have hk₁ : baseNextIdx G_seq N a₀ = qSeq G_seq N x (k + 1) :=
        baseNextIdx_eq_qSeq_succ G_seq N rfl
      have hsub_lt : a.1.val.1 - baseNextIdx G_seq N a₀ < b.1.val.1 - baseNextIdx G_seq N a₀ := by
        rw [hk₁]; omega
      exact ⟨hsub_lt, equivClass_mono (antitone_groupOrbitSeq
        (isDGNB_shiftedQuotientDGNB hG N _).antitone _ hsub_lt.le) _⟩
  · cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ k => exact Or.inl trivial
    | succ k₁ =>
      cases j with
      | zero => omega
      | succ k₂ =>
        have hk12 : k₁ < k₂ := by omega
        refine Or.inl ?_
        change GroupOrbitTreeRel (subgroupDGNB G_seq N) X _ _
        refine ⟨(strictMono_qSeq G_seq N x) hk12, ?_⟩
        exact orbit_subset_of_le (inf_le_inf_left N (OpenSubgroup.toSubgroup_le.mpr
          (hG.antitone ((strictMono_qSeq G_seq N x).monotone hk12.le)))) x

private theorem orbit_sup_eq_orbit_iff_of_mem_orbit {H : Type u} [Group H] {K P : Subgroup H}
    {Y : Type v} [MulAction H Y] {x y : Y} (hy : y ∈ MulAction.orbit (P : Type u) x) :
    MulAction.orbit ↥(P ⊔ K) x = MulAction.orbit (K : Type u) x ↔
      MulAction.orbit ↥(P ⊔ K) y = MulAction.orbit (K : Type u) y := by
  have haux : ∀ {u v : Y}, v ∈ MulAction.orbit (P : Type u) u →
      MulAction.orbit ↥(P ⊔ K) u = MulAction.orbit (K : Type u) u →
      MulAction.orbit ↥(P ⊔ K) v = MulAction.orbit (K : Type u) v := fun {u v} hv hu ↦ by
    have hvPK : v ∈ MulAction.orbit ↥(P ⊔ K) u := orbit_subset_of_le le_sup_left u hv
    have hvK : v ∈ MulAction.orbit (K : Type u) u := hu ▸ hvPK
    rw [MulAction.orbit_eq_iff.mpr hvPK, MulAction.orbit_eq_iff.mpr hvK, hu]
  exact ⟨haux hy, haux (MulAction.mem_orbit_symm.mp hy)⟩

private theorem qSeq_jump_agree_of_mem_orbit {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] {x y : X} {m : ℕ} (hy : y ∈ MulAction.orbit (G_seq m).toSubgroup x) :
    qSeq G_seq N y (jumpIndex G_seq N x m) = qSeq G_seq N x (jumpIndex G_seq N x m) ∧
      m < qSeq G_seq N y (jumpIndex G_seq N x m + 1) := by
  obtain ⟨i, hi_eq⟩ : ∃ i, jumpIndex G_seq N x m = i := ⟨_, rfl⟩
  have hi_spec : qSeq G_seq N x i ≤ m ∧ m < qSeq G_seq N x (i + 1) := by
    rw [← hi_eq]; exact jumpIndex_spec G_seq N x m
  rw [hi_eq]
  have hqi : qSeq G_seq N y i = qSeq G_seq N x i := by
    cases i with
    | zero => simp
    | succ k =>
      have hy_N : y ∈ MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x k)).toSubgroup) x := by
        rw [← orbit_qSeq_succ hG N x k]
        exact orbit_subset_of_le le_sup_left x
          (orbit_subset_of_le (OpenSubgroup.toSubgroup_le.mpr (hG.antitone hi_spec.1)) x hy)
      exact qSeq_eq_of_mem_orbit hG N hy_N le_rfl
  refine ⟨hqi, ?_⟩
  set kᵢ := qSeq G_seq N x i
  have hkm : kᵢ ≤ m := hi_spec.1
  rcases Nat.eq_or_lt_of_le hkm with hmk | hmk_lt
  · rw [qSeq_succ, hqi, hmk]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (le_max_right _ 1) _)
  · have hlt_s : m - kᵢ < stabilizerQuotientIndex (shiftOpenSubgroup G_seq kᵢ)
        (N.comap (G_seq kᵢ).toSubgroup.subtype) x := by
      have h1 : m < qSeq G_seq N x (i + 1) := hi_spec.2
      rw [qSeq_succ] at h1
      change m < kᵢ + max (stabilizerQuotientIndex (shiftOpenSubgroup G_seq kᵢ)
        (N.comap (G_seq kᵢ).toSubgroup.subtype) x) 1 at h1
      omega
    have hlt_sy : m - kᵢ < stabilizerQuotientIndex (shiftOpenSubgroup G_seq kᵢ)
        (N.comap (G_seq kᵢ).toSubgroup.subtype) y := by
      by_contra hnot
      have hle_p : stabilizerQuotientIndex (shiftOpenSubgroup G_seq kᵢ)
          (N.comap (G_seq kᵢ).toSubgroup.subtype) y ≤ m - kᵢ := Nat.le_of_not_lt hnot
      have horb_y := orbit_sup_inf_of_stabilizerQuotientIndex_le hG N y kᵢ (m - kᵢ) hle_p
      rw [Nat.add_sub_cancel' hkm] at horb_y
      have horb_x := (orbit_sup_eq_orbit_iff_of_mem_orbit (K := N ⊓ (G_seq kᵢ).toSubgroup)
        (P := (G_seq m).toSubgroup) hy).mpr horb_y
      have hle_x : stabilizerQuotientIndex (shiftOpenSubgroup G_seq kᵢ)
          (N.comap (G_seq kᵢ).toSubgroup.subtype) x ≤ m - kᵢ := by
        refine stabilizerQuotientIndex_le_of_orbit_eq _ _ ?_
        have h1 := orbit_sup_comap_eq_orbit_sup_inf (G_seq kᵢ)
          (hG.antitone (Nat.le_add_right kᵢ (m - kᵢ))) N x
        have h2 := orbit_comap_eq_orbit_inf (G_seq kᵢ) N x
        rw [Nat.add_sub_cancel' hkm] at h1
        rw [toSubgroup_shiftOpenSubgroup, Nat.add_sub_cancel' hkm]
        exact h1.trans (horb_x.trans h2.symm)
      omega
    rw [qSeq_succ, hqi]
    have hmax := le_max_left (stabilizerQuotientIndex (shiftOpenSubgroup G_seq kᵢ)
      (N.comap (G_seq kᵢ).toSubgroup.subtype) y) 1
    omega

private theorem psiSucc_eq_of_eq {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X]
    {a₀x a₀y : GroupOrbitTree (subgroupDGNB G_seq N) X} (ha₀_eq : a₀x = a₀y)
    (hax : IsBaseOrbitNode G_seq N a₀x) (hay : IsBaseOrbitNode G_seq N a₀y)
    {mx my : ℕ} (hm : mx = my)
    {Cx : GroupOrbitTreePlus (shiftedQuotientDGNB G_seq N (baseNextIdx G_seq N a₀x))
      (OrbitQuotient (N.comap (G_seq (baseNextIdx G_seq N a₀x)).toSubgroup.subtype)
        (baseOrbitFiber hG N a₀x hax))}
    {Cy : GroupOrbitTreePlus (shiftedQuotientDGNB G_seq N (baseNextIdx G_seq N a₀y))
      (OrbitQuotient (N.comap (G_seq (baseNextIdx G_seq N a₀y)).toSubgroup.subtype)
        (baseOrbitFiber hG N a₀y hay))}
    (hx_eq : Cx.val.1 = mx) (hy_eq : Cy.val.1 = my)
    {x : baseOrbitFiber hG N a₀x hax} {y : baseOrbitFiber hG N a₀y hay}
    (hxC : Cx.val.2 = equivClass
      (groupOrbitSeq (shiftedQuotientDGNB G_seq N (baseNextIdx G_seq N a₀x)) _ mx)
      (OrbitQuotient.mk _ x))
    (hyC : Cy.val.2 = equivClass
      (groupOrbitSeq (shiftedQuotientDGNB G_seq N (baseNextIdx G_seq N a₀y)) _ my)
      (OrbitQuotient.mk _ y))
    (hrel : ∃ g ∈ shiftOpenSubgroup G_seq (baseNextIdx G_seq N a₀x) mx,
      (g : G) • (x : X) = (y : X)) :
    (⟨.node a₀x hax, .node a₀x hax Cx⟩ : LexNode hG N X) =
      ⟨.node a₀y hay, .node a₀y hay Cy⟩ := by
  subst ha₀_eq hm
  refine congrArg (fun C ↦ (⟨.node a₀x hax, .node a₀x hax C⟩ : LexNode hG N X))
    (Subtype.ext (Prod.ext (hx_eq.trans hy_eq.symm) ?_))
  rw [hxC, hyC, equivClass_eq_iff, groupOrbitSeq_rel]
  obtain ⟨g, hg, hgy⟩ := hrel
  refine ⟨QuotientGroup.mk g, ?_, ?_⟩
  · rw [shiftedQuotientDGNB_def, ← OpenSubgroup.mem_toSubgroup]
    rw [Subgroup.toSubgroup_quotientOpenSubgroup
      (N.comap (G_seq (baseNextIdx G_seq N a₀x)).toSubgroup.subtype)]
    exact Subgroup.mem_map_of_mem _ hg
  · rw [OrbitQuotient.smul_mk, OrbitQuotient.mk_eq_iff]
    exact ⟨1, Subgroup.one_mem _, by simpa using Subtype.ext hgy⟩

/-- Compatibility of branch maps: $\psi_x$ and $\psi_y$ agree on $I_x \cap I_y$. -/
theorem psi_eq_of_mem_inter {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    {x y : X} {a : GroupOrbitTree G_seq X} (hx : a ∈ OrbitBranch G_seq x)
    (hy : a ∈ OrbitBranch G_seq y) :
    psi hG N x ⟨a, hx⟩ = psi hG N y ⟨a, hy⟩ := by
  have hxy_cls : equivClass (groupOrbitSeq G_seq X a.val.1) x =
      equivClass (groupOrbitSeq G_seq X a.val.1) y :=
    (mem_orbitBranch_iff.mp hx).symm.trans (mem_orbitBranch_iff.mp hy)
  obtain ⟨g, hg, hgy⟩ := groupOrbitSeq_rel.mp (equivClass_eq_iff.mp hxy_cls)
  have hy_mem : y ∈ MulAction.orbit (G_seq a.val.1).toSubgroup x := ⟨⟨g, hg⟩, hgy⟩
  obtain ⟨hq_eq, hm_hi⟩ := qSeq_jump_agree_of_mem_orbit hG N hy_mem
  obtain ⟨ix, hix⟩ : ∃ ix, jumpIndex G_seq N x a.val.1 = ix := ⟨_, rfl⟩
  rw [hix] at hq_eq hm_hi
  have hx_spec : qSeq G_seq N x ix ≤ a.val.1 ∧ a.val.1 < qSeq G_seq N x (ix + 1) := by
    rw [← hix]; exact jumpIndex_spec G_seq N x a.val.1
  have hm_lo : qSeq G_seq N y ix ≤ a.val.1 := by rw [hq_eq]; exact hx_spec.1
  rw [psi_eq_psiAux hG N x _ hx_spec.1 hx_spec.2, psi_eq_psiAux hG N y _ hm_lo hm_hi]
  cases ix with
  | zero =>
    refine congrArg (fun C ↦ (⟨.root, .root C⟩ : LexNode hG N X)) (Subtype.ext (Prod.ext rfl ?_))
    rw [equivClass_eq_iff, groupOrbitSeq_rel]
    refine ⟨QuotientGroup.mk g, ?_, ?_⟩
    · rw [quotientDGNB_def, ← OpenSubgroup.mem_toSubgroup, N.toSubgroup_quotientOpenSubgroup]
      exact Subgroup.mem_map_of_mem _ hg
    · rw [OrbitQuotient.smul_mk, hgy]
  | succ k =>
    have hy_N : y ∈ MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x k)).toSubgroup) x := by
      rw [← orbit_qSeq_succ hG N x k]
      exact orbit_subset_of_le le_sup_left x
        (orbit_subset_of_le (OpenSubgroup.toSubgroup_le.mpr (hG.antitone hx_spec.1)) x hy_mem)
    have hqk := qSeq_eq_of_mem_orbit hG N hy_N (Nat.le_succ k)
    let a₀x := baseNodeOfBranch G_seq N x k (orbit_base_nontrivial_of_branch hG N hx hx_spec.1)
    let a₀y := baseNodeOfBranch G_seq N y k (orbit_base_nontrivial_of_branch hG N hy hm_lo)
    have ha₀_eq : a₀x = a₀y := by
      refine Subtype.ext (Prod.ext hqk.symm ?_)
      change MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x k)).toSubgroup) x =
        MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N y k)).toSubgroup) y
      rw [hqk, MulAction.orbit_eq_iff]
      exact MulAction.mem_orbit_symm.mp (hqk ▸ hy_N)
    have hk₁_eq : baseNextIdx G_seq N a₀x = qSeq G_seq N x (k + 1) :=
      baseNextIdx_eq_qSeq_succ G_seq N rfl
    have hg_shift :
        (⟨g, hG.antitone (hk₁_eq ▸ hx_spec.1) hg⟩ : G_seq (baseNextIdx G_seq N a₀x)) ∈
          shiftOpenSubgroup G_seq (baseNextIdx G_seq N a₀x)
            (a.val.1 - baseNextIdx G_seq N a₀x) := by
      rw [mem_shiftOpenSubgroup_iff, Nat.add_sub_cancel' (hk₁_eq ▸ hx_spec.1)]
      exact hg
    exact psiSucc_eq_of_eq hG N ha₀_eq _ _
      (congrArg (a.val.1 - ·) (congrArg (baseNextIdx G_seq N) ha₀_eq)) rfl rfl
      (x := ⟨x, MulAction.mem_orbit_self x⟩) (y := ⟨y, MulAction.mem_orbit_self y⟩)
      rfl rfl ⟨⟨g, hG.antitone (hk₁_eq ▸ hx_spec.1) hg⟩, hg_shift, hgy⟩

/-- Glued homomorphism $\Psi = \bigcup_{x \in X} \psi_x : T_{\mathcal{G}}^X \to A$. -/
noncomputable def Psi {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (a : GroupOrbitTree G_seq X) : LexNode hG N X :=
  psi hG N a.2.2.nonempty.some ⟨a, eq_equivClass_of_mem a.2.1 a.2.2.nonempty.some_mem⟩

/-- $\Psi$ is a binary relation homomorphism from $(T_{\mathcal{G}}^X, >)$ to $(A, R)$. -/
theorem isRelHom_Psi {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] :
    IsRelHom (fun a b : GroupOrbitTree G_seq X ↦ GroupOrbitTreeRel G_seq X b a)
      (LexRel hG N) (Psi hG N) := by
  intro a b hab
  have hba : GroupOrbitTreeRel G_seq X b a := hab
  let x := a.2.2.nonempty.some
  have hax : a ∈ OrbitBranch G_seq x :=
    eq_equivClass_of_mem a.2.1 a.2.2.nonempty.some_mem
  have hbx : b ∈ OrbitBranch G_seq x :=
    eq_equivClass_of_mem b.2.1 (hba.2 a.2.2.nonempty.some_mem)
  have hPa : Psi hG N a = psi hG N x ⟨a, hax⟩ := psi_eq_of_mem_inter hG N _ hax
  have hPb : Psi hG N b = psi hG N x ⟨b, hbx⟩ := psi_eq_of_mem_inter hG N _ hbx
  rw [hPa, hPb]
  exact psi_rel hG N x hba

private theorem one_le_dgnbRank_quotientDGNB {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) (hN_ne : N ≠ ⊤)
    (hCLI_Q : IsCLIGroup (G ⧸ N)) :
    1 ≤ dgnbRank (quotientDGNB G_seq N) := by
  have _ : PolishSpace (G ⧸ N) := polishSpace_quotientGroup_of_isClosed N hN
  let Q_seq := quotientDGNB G_seq N
  have hQ : IsDGNB Q_seq := isDGNB_quotientDGNB hG N
  have hex : ∃ g : G, g ∉ N := by
    by_contra h
    push Not at h
    exact hN_ne (eq_top_iff.mpr fun g _ ↦ h g)
  obtain ⟨g, hg⟩ := hex
  let q : G ⧸ N := QuotientGroup.mk g
  have hq_ne1 : q ≠ 1 := fun h1 ↦ hg ((QuotientGroup.eq_one_iff g).mp h1)
  have hk : ∃ k : ℕ, q ∉ Q_seq k := by
    by_contra h
    push Not at h
    have hmem : q ∈ ⋂ k : ℕ, (Q_seq k : Set (G ⧸ N)) := Set.mem_iInter.mpr h
    rw [hQ.iInter_eq_singleton_one] at hmem
    exact hq_ne1 hmem
  obtain ⟨k, hk⟩ := hk
  let z₁ : CanonCosetSpace Q_seq := CanonCosetSpace.mk k (QuotientGroup.mk 1)
  let z₂ : CanonCosetSpace Q_seq := CanonCosetSpace.mk k (QuotientGroup.mk q)
  have hz_ne : z₁ ≠ z₂ := fun h ↦ by
    have hq1 : (QuotientGroup.mk (1 : G ⧸ N) : (G ⧸ N) ⧸ (Q_seq k).toSubgroup) =
        QuotientGroup.mk q :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [QuotientGroup.eq] at hq1
    exact hk (by simpa using hq1)
  have hrel0 : groupOrbitSeq Q_seq (CanonCosetSpace Q_seq) 0 z₁ z₂ :=
    groupOrbitSeq_rel.mpr ⟨q, hQ.zero_eq_top ▸ trivial, by
      change CanonCosetSpace.mk k (q • QuotientGroup.mk 1) =
        CanonCosetSpace.mk k (QuotientGroup.mk q)
      congr 1; change QuotientGroup.mk (q * 1) = QuotientGroup.mk q; rw [mul_one]⟩
  let node₀ : GroupOrbitTree Q_seq (CanonCosetSpace Q_seq) :=
    ⟨(0, equivClass (groupOrbitSeq Q_seq (CanonCosetSpace Q_seq) 0) z₁),
      isNonsingletonEquivClass_equivClass_iff.mpr ⟨z₂, hz_ne.symm, hrel0⟩⟩
  have hwfQ := hCLI_Q.isWellFoundedTree_groupOrbitTreeRel hQ (X := CanonCosetSpace Q_seq)
  rw [dgnbRank_def, treeRank_eq hwfQ, show (1 : Ordinal.{u}) = Order.succ ⊥ by
    rw [Order.succ_eq_add_one, bot_eq_zero, zero_add]]
  exact (Order.succ_le_succ bot_le).trans (Ordinal.le_iSup
    (fun a : GroupOrbitTree Q_seq (CanonCosetSpace Q_seq) ↦
      Order.succ (treeNodeRank (GroupOrbitTreeRel Q_seq (CanonCosetSpace Q_seq)) a)) node₀)

/-- Universe-polymorphic orbit-tree rank bound for a nontrivial closed normal subgroup
$N \triangleleft G$ ($N \ne \top$) with $N$ and $G / N$ CLI:
$\mathrm{lift}(\rho(T_{\mathcal{G}}^X)) \le \mathrm{lift}(\rho(\pi(\mathcal{G})) \cdot
(\rho(\mathcal{N}) + 1))$. -/
theorem lift_treeRank_groupOrbitTreeRel_le_extension {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) (hN_ne : N ≠ ⊤)
    (hCLI_N : IsCLIGroup N) (hCLI_Q : IsCLIGroup (G ⧸ N)) {X : Type v} [TopologicalSpace X]
    [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] :
    IsWellFoundedTree (GroupOrbitTreeRel G_seq X) ∧
      Ordinal.lift.{u} (treeRank (GroupOrbitTreeRel G_seq X)) ≤
        Ordinal.lift.{v} (dgnbRank (quotientDGNB G_seq N) *
          (dgnbRank (subgroupDGNB G_seq N) + 1)) := by
  have _ : PolishSpace (G ⧸ N) := polishSpace_quotientGroup_of_isClosed N hN
  have h1Q : 1 ≤ dgnbRank (quotientDGNB G_seq N) :=
    one_le_dgnbRank_quotientDGNB hG hN hN_ne hCLI_Q
  have hwfB := isWellFoundedTree_baseOrbitNodeRel hG hN hCLI_N (X := X)
  have hPhi : ∀ s : BaseOrbitNode G_seq N X,
      IsWellFoundedTree (PhiRel hG N s) ∧
        Ordinal.lift.{u} (treeRank (PhiRel hG N s)) ≤
          Ordinal.lift.{v} (dgnbRank (quotientDGNB G_seq N)) := fun s ↦ by
    cases s with
    | root =>
      let Q_seq := quotientDGNB G_seq N
      let Y := OrbitQuotient N X
      have hQ := isDGNB_quotientDGNB hG N
      have hiso := isTreeIso_phiRel_root hG N (X := X)
      have hwfY := hCLI_Q.isWellFoundedTree_groupOrbitTreeRel hQ (X := Y)
      have hwfPlus := isWellFoundedTree_orbitTreePlusRel_iff.mpr hwfY
      refine ⟨hiso.isWellFoundedTree_iff.mpr hwfPlus, ?_⟩
      rw [treeRank_eq_of_treeIso hiso]
      rcases isEmpty_or_nonempty (GroupOrbitTree Q_seq Y) with hEmp | hNE
      · exact (Ordinal.lift_le.mpr (treeRank_orbitTreePlusRel_le_one_of_isEmpty hEmp)).trans
          (by simpa only [Ordinal.lift_one] using Ordinal.lift_le.mpr h1Q)
      · rw [treeRank_orbitTreePlusRel_eq_of_nonempty hNE]
        exact lift_treeRank_groupOrbitTreeRel_le_dgnbRank hCLI_Q hQ
    | node a ha =>
      let k₁ := baseNextIdx G_seq N a
      let K₁ := N.comap (G_seq k₁).toSubgroup.subtype
      let Q₁ := shiftedQuotientDGNB G_seq N k₁
      let Y₁ := OrbitQuotient K₁ (baseOrbitFiber hG N a ha)
      have _ : IsTopologicalGroup (G_seq k₁) :=
        inferInstanceAs (IsTopologicalGroup (G_seq k₁).toSubgroup)
      have _ : PolishSpace (G_seq k₁) := (G_seq k₁).isClosed.polishSpace
      have _ : NonarchimedeanGroup (G_seq k₁) :=
        inferInstanceAs (NonarchimedeanGroup (G_seq k₁).toSubgroup)
      have _ : PolishSpace ((G_seq k₁) ⧸ K₁) :=
        polishSpace_quotientGroup_of_isClosed K₁ (hN.preimage continuous_subtype_val)
      have _ : ContinuousSMul (G_seq k₁) (baseOrbitFiber hG N a ha) :=
        ⟨continuous_prod_of_discrete_right.mpr fun y ↦
          continuous_induced_rng.mpr
            (show Continuous (fun g : G_seq k₁ ↦ (g : G) • (y : X)) from
              continuous_subtype_val.smul continuous_const)⟩
      let Q_k₁ := N.quotientOpenSubgroup (G_seq k₁)
      have _ : PolishSpace Q_k₁ := Q_k₁.isClosed.polishSpace
      have hCLI_Qk₁ : IsCLIGroup Q_k₁ := hCLI_Q.closedSubgroup Q_k₁.toSubgroup Q_k₁.isClosed
      have hCLI_Q₁ : IsCLIGroup ((G_seq k₁) ⧸ K₁) :=
        (isCLIGroup_iff_of_continuousMulEquiv (quotientComapContinuousMulEquiv N (G_seq k₁))).mpr
          hCLI_Qk₁
      have hQ₁ := isDGNB_shiftedQuotientDGNB hG N k₁
      have hiso := isTreeIso_phiRel_node hG N a ha
      have hwfY₁ := hCLI_Q₁.isWellFoundedTree_groupOrbitTreeRel hQ₁ (X := Y₁)
      have hwfPlus := isWellFoundedTree_orbitTreePlusRel_iff.mpr hwfY₁
      refine ⟨hiso.isWellFoundedTree_iff.mpr hwfPlus, ?_⟩
      rw [treeRank_eq_of_treeIso hiso]
      rcases isEmpty_or_nonempty (GroupOrbitTree Q₁ Y₁) with hEmp | hNE
      · exact (Ordinal.lift_le.mpr (treeRank_orbitTreePlusRel_le_one_of_isEmpty hEmp)).trans
          (by simpa only [Ordinal.lift_one] using Ordinal.lift_le.mpr h1Q)
      · rw [treeRank_orbitTreePlusRel_eq_of_nonempty hNE]
        exact (lift_treeRank_groupOrbitTreeRel_le_dgnbRank hCLI_Q₁ hQ₁).trans
          (Ordinal.lift_le.mpr (dgnbRank_quotientOpenSubgroup_shift_le hG N hN k₁))
  have hwfPhi : ∀ s, IsWellFoundedTree (PhiRel hG N s) := fun s ↦ (hPhi s).1
  have hwfR := wellFounded_lexRel hG N hwfB hwfPhi
  have hhom := isRelHom_Psi hG N (X := X)
  have hrank_R : treeRank (GroupOrbitTreeRel G_seq X) ≤ relRank (LexRel hG N (X := X)) :=
    hhom.relRank_le hwfR
  have hlex : Ordinal.lift.{u} (treeRank (GroupOrbitTreeRel G_seq X)) ≤
      (⨆ s : BaseOrbitNode G_seq N X, Ordinal.lift.{u} (treeRank (PhiRel hG N s))) *
        Ordinal.lift.{u} (treeRank (BaseOrbitNodeRel G_seq N X)) := by
    calc Ordinal.lift.{u} (treeRank (GroupOrbitTreeRel G_seq X))
        ≤ Ordinal.lift.{u} (relRank (LexRel hG N (X := X))) := Ordinal.lift_le.mpr hrank_R
      _ ≤ Ordinal.lift.{u} ((⨆ s, treeRank (PhiRel hG N s)) *
            treeRank (BaseOrbitNodeRel G_seq N X)) :=
          Ordinal.lift_le.mpr (relRank_lexRel_le hG N hwfB hwfPhi)
      _ = (⨆ s, Ordinal.lift.{u} (treeRank (PhiRel hG N s))) *
            Ordinal.lift.{u} (treeRank (BaseOrbitNodeRel G_seq N X)) := by
          rw [Ordinal.lift_mul, TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
  refine ⟨hhom.wellFounded hwfR, hlex.trans ?_⟩
  rw [Ordinal.lift_mul]
  exact mul_le_mul' (Ordinal.iSup_le fun s ↦ (hPhi s).2)
    (lift_treeRank_baseOrbitNodeRel_le hG hN hCLI_N).2

/-- Same-universe orbit-tree rank bound for a closed normal subgroup $N \triangleleft G$ with
$N \ne \top$ and $N, G / N$ CLI: $\rho(T_{\mathcal{G}}^X) \le \rho(\pi(\mathcal{G})) \cdot
(\rho(\mathcal{N}) + 1)$. -/
theorem treeRank_groupOrbitTreeRel_le_extension {G X : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) (hN_ne : N ≠ ⊤)
    (hCLI_N : IsCLIGroup N) (hCLI_Q : IsCLIGroup (G ⧸ N)) [TopologicalSpace X]
    [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] :
    IsWellFoundedTree (GroupOrbitTreeRel G_seq X) ∧
      treeRank (GroupOrbitTreeRel G_seq X) ≤
        dgnbRank (quotientDGNB G_seq N) * (dgnbRank (subgroupDGNB G_seq N) + 1) := by
  have h := lift_treeRank_groupOrbitTreeRel_le_extension hG hN hN_ne hCLI_N hCLI_Q (X := X)
  exact ⟨h.1, by simpa only [Ordinal.lift_id] using h.2⟩

/-- For a non-archimedean Polish group $G$ and proper closed normal subgroup
$N \triangleleft G$, if $N$ is $\alpha$-CLI and $G / N$ is $\beta$-CLI, then $G$ is
$\beta \cdot (\omega \cdot \alpha + 1)$-CLI. -/
theorem isAlphaCLI_extension_upperBound {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) (hN_ne : N ≠ ⊤) {α β : Ordinal.{u}} (hN_alpha : IsAlphaCLI N α)
    (hQ_beta : IsAlphaCLI (G ⧸ N) β) :
    IsAlphaCLI G (β * (Ordinal.omega0 * α + 1)) := by
  have _ : PolishSpace N := hN.polishSpace
  have _ : PolishSpace (G ⧸ N) := polishSpace_quotientGroup_of_isClosed N hN
  obtain ⟨G_seq, hG⟩ := exists_isDGNB G
  obtain ⟨hCLI_N, hN_all⟩ := (isAlphaCLI_iff_forall_isDGNB (G := N) α).mp hN_alpha
  obtain ⟨hCLI_Q, hQ_all⟩ := (isAlphaCLI_iff_forall_isDGNB (G := G ⧸ N) β).mp hQ_beta
  have hN_rank := hN_all (subgroupDGNB G_seq N) (isDGNB_subgroupDGNB hG N)
  have hQ_rank := hQ_all (quotientDGNB G_seq N) (isDGNB_quotientDGNB hG N)
  obtain ⟨hwfC, hrankC⟩ := treeRank_groupOrbitTreeRel_le_extension hG hN hN_ne hCLI_N hCLI_Q
    (X := CanonCosetSpace G_seq)
  have hCLI_G : IsCLIGroup G :=
    (isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hG).mpr hwfC
  refine ⟨hCLI_G, G_seq, hG, ?_⟩
  rw [dgnbRank_def]
  calc treeRank (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq))
      ≤ dgnbRank (quotientDGNB G_seq N) * (dgnbRank (subgroupDGNB G_seq N) + 1) := hrankC
    _ ≤ (Ordinal.omega0 * β) * (Ordinal.omega0 * α + 1) :=
        mul_le_mul' hQ_rank (add_le_add hN_rank le_rfl)
    _ = Ordinal.omega0 * (β * (Ordinal.omega0 * α + 1)) := mul_assoc _ _ _

end BranchMapsAndMainTheorem

end Papers.arxiv_2605_24379
