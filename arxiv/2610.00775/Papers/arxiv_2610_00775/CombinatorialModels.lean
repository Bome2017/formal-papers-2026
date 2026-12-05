module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi and Madjid Mirzavaziri,
   "Riordan Arrays and Shifted Hankel Determinants of OEIS A005773", arXiv:2610.00775 (v1,
   2026-09-30), https://arxiv.org/abs/2610.00775. Original paper copyright (c) 2026 Daniel Yaqubi
   and Madjid Mirzavaziri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2610_00775.Basic

/-!
# Combinatorial Interpretations of OEIS A005773

Plane rooted trees with bounded non-root outdegree, symmetric Dyck paths with no even-level
peaks, and Dyck words avoiding `DUUU` enumerated by $a_n$
(OEIS A005773) in Section 3 of Yaqubi and Mirzavaziri (`arXiv:2610.00775v1`).

## Main definitions

- `planeTreeEdgeCount`, `planeTreeSubtrees`, `nonRootSubtrees`, `IsUnaryBinaryPlaneTree`,
  `HasNonRootOutdegAtMostTwo`, `planeTreesOfEdges`: edge counts, vertex subtree lists,
  unary-binary plane trees, non-root outdegree bounds, and edge-indexed finite sets on
  `OrderedTree Unit`.
- `dyckStepFlip`, `IsSymmetricDyckWord`, `dyckHeightAt`, `HasNoEvenLevelPeak`: step reversal
  involution, symmetric Dyck words, prefix lattice height, and absence of even-level peaks on
  `DyckWord`.
- `AvoidsDUUU`: avoidance of the contiguous factor `DUUU` in `DyckWord`.

## Main results

- `card_unaryBinaryPlaneTree`: unary-binary plane rooted trees with `k` edges are enumerated by
  `Nat.motzkin k`.
- `card_planeTree_nonRootOutdegAtMostTwo`: plane rooted trees with `n` edges whose non-root
  vertices have outdegree at most `2` are enumerated by `perfectLatticeCount n`.
- `card_symmetricDyckWord_two_mul_sub_one`, `card_symmetricDyckWord_two_mul`: symmetric Dyck paths
  of semilength `2 * n - 1` and `2 * n` (`n ≥ 1`) with no even-level peaks are both enumerated by
  `perfectLatticeCount n`.
- `card_dyckWord_avoidsDUUU`, `card_dyckWord_avoidsDUUU_all`: Dyck words of semilength `n`
  avoiding `DUUU` are enumerated by `perfectLatticeCount n`.

## Source correspondence

- `Generating_functions_for_I_m_n_,_D_m_n,k_,_and_D_n_n,n_.tex`
  (`arXiv:2610.00775v1`, Section 3, lines 931–945):
  - `\label{prop:ordered-trees}`: `card_planeTree_nonRootOutdegAtMostTwo`.
  - `\label{prop:symmetric-dyck}`: `card_symmetricDyckWord_two_mul_sub_one`,
    `card_symmetricDyckWord_two_mul`.
  - `\label{prop:dyck-avoiding}`: `card_dyckWord_avoidsDUUU`, `card_dyckWord_avoidsDUUU_all`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_00775

/-! ### 1. Plane Rooted Trees with Non-Root Outdegree at Most Two -/

section OrderedTrees

/-- Number of edges in an unlabeled plane rooted tree `t : OrderedTree Unit`. -/
def planeTreeEdgeCount (t : OrderedTree Unit) : ℕ := t.nodeCount - 1

/-- Definitional unfolding of `planeTreeEdgeCount`. -/
theorem planeTreeEdgeCount_def (t : OrderedTree Unit) :
    planeTreeEdgeCount t = t.nodeCount - 1 := by rfl

/-- Total vertex count of a plane rooted tree equals `planeTreeEdgeCount t + 1`. -/
theorem nodeCount_eq_planeTreeEdgeCount_add_one (t : OrderedTree Unit) :
    t.nodeCount = planeTreeEdgeCount t + 1 := by
  have h := t.one_le_nodeCount; rw [planeTreeEdgeCount_def]; omega

private theorem sum_map_nodeCount_eq (cs : List (OrderedTree Unit)) :
    (cs.map OrderedTree.nodeCount).sum = cs.length + (cs.map planeTreeEdgeCount).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      nodeCount_eq_planeTreeEdgeCount_add_one c, ih]; omega

/-- Edge count of `.node u cs` equals `cs.length` plus the sum of child edge counts. -/
@[simp, grind =]
theorem planeTreeEdgeCount_node (u : Unit) (cs : List (OrderedTree Unit)) :
    planeTreeEdgeCount (.node u cs) = cs.length + (cs.map planeTreeEdgeCount).sum := by
  rw [planeTreeEdgeCount_def, OrderedTree.nodeCount_node, sum_map_nodeCount_eq]; omega

/-- A single-vertex leaf plane tree `.node () []` has `0` edges. -/
theorem planeTreeEdgeCount_leaf : planeTreeEdgeCount (.node () []) = 0 := by simp

/-- A plane rooted tree has `0` edges iff it is `.node () []`. -/
theorem planeTreeEdgeCount_eq_zero_iff (t : OrderedTree Unit) :
    planeTreeEdgeCount t = 0 ↔ t = .node () [] := by
  cases t with | node u cs =>
    cases u; simp only [planeTreeEdgeCount_node, OrderedTree.node.injEq, true_and]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
    cases cs with | nil => rfl | cons _ _ => simp at h

/-- Peeling off the first child `c` from `.node () (c :: cs)` splits the edge count. -/
theorem planeTreeEdgeCount_cons (c : OrderedTree Unit) (cs : List (OrderedTree Unit)) :
    planeTreeEdgeCount (.node () (c :: cs)) =
      planeTreeEdgeCount c + planeTreeEdgeCount (.node () cs) + 1 := by
  simp only [planeTreeEdgeCount_node, List.length_cons, List.map_cons, List.sum_cons]; omega

/-- All rooted subtrees of an ordered plane tree `t`, listed in pre-order with `t` first. -/
def planeTreeSubtrees : OrderedTree Unit → List (OrderedTree Unit)
  | .node u cs => .node u cs :: (cs.attach.map fun x ↦ planeTreeSubtrees x.1).flatten
  termination_by t => t.nodeCount
  decreasing_by exact OrderedTree.nodeCount_child_lt x.2

/-- Pre-order decomposition of `planeTreeSubtrees` at `.node u cs`. -/
@[simp, grind =]
theorem planeTreeSubtrees_node (u : Unit) (cs : List (OrderedTree Unit)) :
    planeTreeSubtrees (.node u cs) = .node u cs :: (cs.map planeTreeSubtrees).flatten := by
  rw [planeTreeSubtrees]; congr 2
  change (List.map (planeTreeSubtrees ∘ Subtype.val) cs.attach) = List.map planeTreeSubtrees cs
  rw [← List.map_map, List.attach_map_subtype_val]

/-- All non-root vertex subtrees of an ordered plane tree `t`. -/
def nonRootSubtrees (t : OrderedTree Unit) : List (OrderedTree Unit) :=
  (t.children.map planeTreeSubtrees).flatten

/-- Definitional unfolding of `nonRootSubtrees`. -/
theorem nonRootSubtrees_def (t : OrderedTree Unit) :
    nonRootSubtrees t = (t.children.map planeTreeSubtrees).flatten := by rfl

/-- Non-root vertex subtrees of `.node u cs`. -/
@[simp, grind =]
theorem nonRootSubtrees_node (u : Unit) (cs : List (OrderedTree Unit)) :
    nonRootSubtrees (.node u cs) = (cs.map planeTreeSubtrees).flatten := by
  rw [nonRootSubtrees_def, OrderedTree.children_node]

/-- Unary-binary plane rooted trees: every vertex (including the root) has outdegree `≤ 2`. -/
def IsUnaryBinaryPlaneTree : OrderedTree Unit → Prop
  | .node _ cs => cs.length ≤ 2 ∧ ∀ c ∈ cs, IsUnaryBinaryPlaneTree c

/-- Unfolding characterization of `IsUnaryBinaryPlaneTree` on `t.children`. -/
theorem isUnaryBinaryPlaneTree_def (t : OrderedTree Unit) :
    IsUnaryBinaryPlaneTree t ↔
      t.children.length ≤ 2 ∧ ∀ c ∈ t.children, IsUnaryBinaryPlaneTree c := by
  cases t; simp [IsUnaryBinaryPlaneTree]

/-- Constructor characterization of `IsUnaryBinaryPlaneTree` on `.node u cs`. -/
@[simp, grind =]
theorem isUnaryBinaryPlaneTree_node_iff (u : Unit) (cs : List (OrderedTree Unit)) :
    IsUnaryBinaryPlaneTree (.node u cs) ↔
      cs.length ≤ 2 ∧ ∀ c ∈ cs, IsUnaryBinaryPlaneTree c := by rw [IsUnaryBinaryPlaneTree]

/-- A plane rooted tree is unary-binary iff every vertex subtree has outdegree at most `2`. -/
theorem isUnaryBinaryPlaneTree_iff_forall_subtrees (t : OrderedTree Unit) :
    IsUnaryBinaryPlaneTree t ↔ ∀ v ∈ planeTreeSubtrees t, v.children.length ≤ 2 := by
  induction t with | node u cs ih =>
    simp only [isUnaryBinaryPlaneTree_node_iff, planeTreeSubtrees_node, List.mem_cons,
      List.mem_flatten, List.mem_map]
    refine ⟨fun ⟨hl, hc⟩ v hv ↦ ?_, fun h ↦ ⟨by simpa using h (.node u cs) (Or.inl rfl),
      fun c hcm ↦ (ih c hcm).mpr fun v hv ↦ h v (Or.inr ⟨_, ⟨c, hcm, rfl⟩, hv⟩)⟩⟩
    rcases hv with rfl | ⟨_, ⟨c, hcm, rfl⟩, hv⟩
    · simpa using hl
    · exact (ih c hcm).mp (hc c hcm) v hv

/-- Computable decidability of `IsUnaryBinaryPlaneTree`. -/
instance instDecidablePredIsUnaryBinaryPlaneTree : DecidablePred IsUnaryBinaryPlaneTree :=
  fun t ↦ decidable_of_iff (∀ v ∈ planeTreeSubtrees t, v.children.length ≤ 2)
    (isUnaryBinaryPlaneTree_iff_forall_subtrees t).symm

/-- Plane rooted trees in which every non-root vertex has outdegree at most `2`. -/
def HasNonRootOutdegAtMostTwo (t : OrderedTree Unit) : Prop :=
  ∀ c ∈ t.children, IsUnaryBinaryPlaneTree c

/-- Definitional unfolding of `HasNonRootOutdegAtMostTwo`. -/
theorem hasNonRootOutdegAtMostTwo_def (t : OrderedTree Unit) :
    HasNonRootOutdegAtMostTwo t ↔ ∀ c ∈ t.children, IsUnaryBinaryPlaneTree c := by rfl

/-- Constructor characterization of `HasNonRootOutdegAtMostTwo` on `.node u cs`. -/
@[simp, grind =]
theorem hasNonRootOutdegAtMostTwo_node_iff (u : Unit) (cs : List (OrderedTree Unit)) :
    HasNonRootOutdegAtMostTwo (.node u cs) ↔ ∀ c ∈ cs, IsUnaryBinaryPlaneTree c := by
  rw [hasNonRootOutdegAtMostTwo_def, OrderedTree.children_node]

/-- Vertex-level characterization of `HasNonRootOutdegAtMostTwo` via `nonRootSubtrees`. -/
theorem hasNonRootOutdegAtMostTwo_iff_forall_nonRootSubtrees (t : OrderedTree Unit) :
    HasNonRootOutdegAtMostTwo t ↔ ∀ v ∈ nonRootSubtrees t, v.children.length ≤ 2 := by
  rw [hasNonRootOutdegAtMostTwo_def, nonRootSubtrees_def]
  simp only [List.mem_flatten, List.mem_map]
  exact ⟨fun h v ⟨_, ⟨c, hc, rfl⟩, hv⟩ ↦
      (isUnaryBinaryPlaneTree_iff_forall_subtrees c).mp (h c hc) v hv,
    fun h c hc ↦ (isUnaryBinaryPlaneTree_iff_forall_subtrees c).mpr fun v hv ↦
      h v ⟨planeTreeSubtrees c, ⟨c, hc, rfl⟩, hv⟩⟩

/-- Computable decidability of `HasNonRootOutdegAtMostTwo`. -/
instance instDecidablePredHasNonRootOutdegAtMostTwo : DecidablePred HasNonRootOutdegAtMostTwo :=
  fun t ↦ inferInstanceAs (Decidable (∀ c ∈ t.children, IsUnaryBinaryPlaneTree c))

/-- Finite set of all unlabeled plane rooted trees with `n` edges. -/
def planeTreesOfEdges : ℕ → Finset (OrderedTree Unit)
  | 0 => {.node () []}
  | n + 1 => (Finset.range (n + 1)).attach.biUnion fun x ↦
      (planeTreesOfEdges x.1 ×ˢ planeTreesOfEdges (n - x.1)).image fun p ↦
        .node () (p.1 :: p.2.children)
  termination_by n => n
  decreasing_by all_goals (have := Finset.mem_range.mp x.2; omega)

/-- Membership in `planeTreesOfEdges n` holds iff `planeTreeEdgeCount t = n`. -/
theorem mem_planeTreesOfEdges {n : ℕ} {t : OrderedTree Unit} :
    t ∈ planeTreesOfEdges n ↔ planeTreeEdgeCount t = n := by
  induction n using Nat.strong_induction_on generalizing t with | ind n ih =>
    cases n with
    | zero => rw [planeTreesOfEdges, Finset.mem_singleton, planeTreeEdgeCount_eq_zero_iff]
    | succ m =>
      rw [planeTreesOfEdges]; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
      refine ⟨?_, fun ht ↦ ?_⟩
      · rintro ⟨k, hkm, c, t₂, ⟨hc, ht₂⟩, rfl⟩
        have hck := (ih k hkm).mp hc; have ht₂m := (ih (m - k) (by omega)).mp ht₂
        have ht₂_eq : OrderedTree.node () t₂.children = t₂ := by
          simpa using t₂.node_label_children
        rw [planeTreeEdgeCount_cons, ht₂_eq, hck, ht₂m]; omega
      · cases t with | node u cs =>
          cases u; cases cs with
          | nil => simp at ht
          | cons c rest =>
            rw [planeTreeEdgeCount_cons] at ht
            exact ⟨planeTreeEdgeCount c, by omega, c, .node () rest,
              ⟨(ih _ (by omega)).mpr rfl, (ih _ (by omega)).mpr (by omega)⟩, rfl⟩

/-- Finite enumeration of all unlabeled plane rooted trees with `n` edges. -/
instance instFintypePlaneTreeEdgeCount (n : ℕ) :
    Fintype {t : OrderedTree Unit // planeTreeEdgeCount t = n} :=
  Fintype.ofEquiv (planeTreesOfEdges n)
    { toFun := fun x ↦ ⟨x.1, mem_planeTreesOfEdges.mp x.2⟩
      invFun := fun y ↦ ⟨y.1, mem_planeTreesOfEdges.mpr y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Finite enumeration of unary-binary plane rooted trees with `n` edges. -/
instance instFintypeUnaryBinaryPlaneTree (n : ℕ) :
    Fintype {t : OrderedTree Unit // planeTreeEdgeCount t = n ∧ IsUnaryBinaryPlaneTree t} :=
  Fintype.ofEquiv {x : {t : OrderedTree Unit // planeTreeEdgeCount t = n} //
      IsUnaryBinaryPlaneTree x.1} (Equiv.subtypeSubtypeEquivSubtypeInter _ _)

/-- Finite enumeration of plane rooted trees with `n` edges and non-root outdegree `≤ 2`. -/
instance instFintypeNonRootOutdegAtMostTwo (n : ℕ) :
    Fintype {t : OrderedTree Unit // planeTreeEdgeCount t = n ∧ HasNonRootOutdegAtMostTwo t} :=
  Fintype.ofEquiv {x : {t : OrderedTree Unit // planeTreeEdgeCount t = n} //
      HasNonRootOutdegAtMostTwo x.1} (Equiv.subtypeSubtypeEquivSubtypeInter _ _)

private abbrev UbTree (k : ℕ) :=
  {t : OrderedTree Unit // planeTreeEdgeCount t = k ∧ IsUnaryBinaryPlaneTree t}
private abbrev NrTree (n : ℕ) :=
  {t : OrderedTree Unit // planeTreeEdgeCount t = n ∧ HasNonRootOutdegAtMostTwo t}
private theorem ubTree_card_rec (k : ℕ) :
    Fintype.card (UbTree (k + 2)) = Fintype.card (UbTree (k + 1)) +
      ∑ j ∈ Finset.range (k + 1), Fintype.card (UbTree j) * Fintype.card (UbTree (k - j)) := by
  let G : UbTree (k + 1) ⊕ (Σ j : Fin (k + 1), UbTree j.val × UbTree (k - j.val)) →
      UbTree (k + 2) := fun
    | .inl c => ⟨.node () [c.1], by simp [c.2.1]; omega,
        (isUnaryBinaryPlaneTree_node_iff () [c.1]).mpr ⟨by simp, by simp [c.2.2]⟩⟩
    | .inr ⟨j, c₁, c₂⟩ => ⟨.node () [c₁.1, c₂.1],
        by have := j.isLt; simp [c₁.2.1, c₂.2.1]; omega,
        (isUnaryBinaryPlaneTree_node_iff () [c₁.1, c₂.1]).mpr ⟨by simp, by simp [c₁.2.2, c₂.2.2]⟩⟩
  have hbij : Function.Bijective G := ⟨?_, ?_⟩
  · rw [Fintype.card_congr (Equiv.ofBijective G hbij).symm, Fintype.card_sum, Fintype.card_sigma,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ Fintype.card (UbTree j) * Fintype.card (UbTree (k - j)))]
    simp only [Fintype.card_prod]
  · rintro (c | ⟨⟨v₁, h₁⟩, c₁, c₂⟩) (d | ⟨⟨v₂, h₂⟩, d₁, d₂⟩) h
    · injection Subtype.ext_iff.mp h with _ hcs
      exact congrArg Sum.inl (Subtype.ext (List.singleton_injective hcs))
    · injection Subtype.ext_iff.mp h with _ hcs; simp at hcs
    · injection Subtype.ext_iff.mp h with _ hcs; simp at hcs
    · injection Subtype.ext_iff.mp h with _ hcs; injection hcs with hc₁ hrest
      obtain rfl : v₁ = v₂ := c₁.2.1.symm.trans (hc₁ ▸ d₁.2.1)
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
        (Prod.ext (Subtype.ext hc₁) (Subtype.ext (List.singleton_injective hrest)))))
  · rintro ⟨t, he, hub⟩
    cases t with | node u cs =>
      cases u
      rw [isUnaryBinaryPlaneTree_node_iff] at hub
      rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, _⟩⟩⟩
      · simp at he
      · simp only [planeTreeEdgeCount_node, List.length_singleton, List.map_singleton,
          List.sum_singleton] at he
        exact ⟨.inl ⟨c₁, by omega, hub.2 c₁ List.mem_cons_self⟩, rfl⟩
      · simp only [planeTreeEdgeCount_node, List.length_cons, List.length_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he
        have hc₁_lt : planeTreeEdgeCount c₁ < k + 1 := by omega
        have hc₂_eq : planeTreeEdgeCount c₂ =
            k - (⟨planeTreeEdgeCount c₁, hc₁_lt⟩ : Fin (k + 1)).val := by dsimp; omega
        exact ⟨.inr ⟨⟨planeTreeEdgeCount c₁, hc₁_lt⟩, ⟨c₁, rfl, hub.2 c₁ List.mem_cons_self⟩,
          ⟨c₂, hc₂_eq, hub.2 c₂ (List.mem_cons_of_mem c₁ List.mem_cons_self)⟩⟩, rfl⟩
      · exfalso; have hlen := hub.1; simp at hlen

/-- Unary-binary plane rooted trees with `k` edges are enumerated by `Nat.motzkin k`. -/
theorem card_unaryBinaryPlaneTree (k : ℕ) :
    Fintype.card {t : OrderedTree Unit // planeTreeEdgeCount t = k ∧ IsUnaryBinaryPlaneTree t} =
      Nat.motzkin k := by
  refine Nat.eq_motzkin_of_rec (f := fun n ↦ Fintype.card (UbTree n)) ?_ ?_ ubTree_card_rec k
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨.node () [], by simp, by simp⟩, fun ⟨t, he, _⟩ ↦
      Subtype.ext ((planeTreeEdgeCount_eq_zero_iff t).mp he)⟩
  · refine Fintype.card_eq_one_iff.mpr ⟨⟨.node () [.node () []], by simp, by simp⟩,
      fun ⟨t, he, _⟩ ↦ Subtype.ext ?_⟩
    cases t with | node u cs =>
      cases u
      rcases cs with _ | ⟨c₁, _ | ⟨_, _⟩⟩
      · simp at he
      · simp only [planeTreeEdgeCount_node, List.length_singleton, List.map_singleton,
          List.sum_singleton] at he
        have hc₁ : c₁ = .node () [] := (planeTreeEdgeCount_eq_zero_iff c₁).mp (by omega)
        subst hc₁; rfl
      · simp only [planeTreeEdgeCount_node, List.length_cons] at he; omega

/-- For all `n ≥ 0`, `perfectLatticeCount n` (`a_n`, OEIS A005773) counts unlabeled plane rooted
trees with `n` edges in which every non-root vertex has outdegree at most `2`. -/
theorem card_planeTree_nonRootOutdegAtMostTwo : ∀ n : ℕ,
    Fintype.card {t : OrderedTree Unit //
        planeTreeEdgeCount t = n ∧ HasNonRootOutdegAtMostTwo t} = perfectLatticeCount n
  | 0 => Fintype.card_eq_one_iff.mpr ⟨⟨.node () [], by simp, by simp⟩, fun ⟨t, he, _⟩ ↦
      Subtype.ext ((planeTreeEdgeCount_eq_zero_iff t).mp he)⟩
  | n + 1 => by
    let G : (Σ k : Fin (n + 1), UbTree k.val × NrTree (n - k.val)) → NrTree (n + 1) :=
      fun ⟨k, c, t₂⟩ ↦ ⟨.node () (c.1 :: t₂.1.children), by
          have ht₂_eq : OrderedTree.node () t₂.1.children = t₂.1 := by
            simpa using t₂.1.node_label_children
          have := k.isLt; rw [planeTreeEdgeCount_cons, ht₂_eq, c.2.1, t₂.2.1]; omega,
        (hasNonRootOutdegAtMostTwo_node_iff () _).mpr fun d hd ↦ by
          rcases List.mem_cons.mp hd with rfl | hd_r
          · exact c.2.2
          · exact (hasNonRootOutdegAtMostTwo_def t₂.1).mp t₂.2.2 d hd_r⟩
    have hbij : Function.Bijective G := ⟨?_, ?_⟩
    · rw [Fintype.card_congr (Equiv.ofBijective G hbij).symm, Fintype.card_sigma,
        perfectLatticeCount_succ_eq_sum_motzkin_mul,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ Nat.motzkin k * perfectLatticeCount (n - k))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.card_prod, card_unaryBinaryPlaneTree,
        card_planeTree_nonRootOutdegAtMostTwo (n - k.val)]
    · rintro ⟨⟨v₁, h₁⟩, c₁, t₁⟩ ⟨⟨v₂, h₂⟩, c₂, t₂⟩ h
      injection Subtype.ext_iff.mp h with _ hcs; injection hcs with hc hrest
      obtain rfl : v₁ = v₂ := c₁.2.1.symm.trans (hc ▸ c₂.2.1)
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hc)
        (Subtype.ext (OrderedTree.ext (Subsingleton.elim _ _) hrest))))
    · rintro ⟨t, he, hnr⟩
      cases t with | node u cs =>
        cases u
        cases cs with
        | nil => simp at he
        | cons c rest =>
          rw [planeTreeEdgeCount_cons] at he; rw [hasNonRootOutdegAtMostTwo_node_iff] at hnr
          have hlt : planeTreeEdgeCount c < n + 1 := by omega
          have hrest : planeTreeEdgeCount (.node () rest) =
              n - (⟨planeTreeEdgeCount c, hlt⟩ : Fin (n + 1)).val := by dsimp; omega
          exact ⟨⟨⟨planeTreeEdgeCount c, hlt⟩, ⟨c, rfl, hnr c List.mem_cons_self⟩,
            ⟨.node () rest, hrest, (hasNonRootOutdegAtMostTwo_node_iff () rest).mpr fun d hd ↦
              hnr d (List.mem_cons_of_mem c hd)⟩⟩, rfl⟩

end OrderedTrees

/-! ### 2. Symmetric Dyck Paths with No Even-Level Peaks -/

section SymmetricDyck

open Combinatorics

/-- Involution flipping `.U` and `.D` steps of a Dyck path. -/
def dyckStepFlip : DyckStep → DyckStep | .U => .D | .D => .U

/-- Definitional characterization of `dyckStepFlip`. -/
theorem dyckStepFlip_def (s : DyckStep) :
    dyckStepFlip s = match s with | .U => .D | .D => .U := by rfl

/-- Flipping `.U` gives `.D`. -/
@[simp, grind =] theorem dyckStepFlip_U : dyckStepFlip .U = .D := by rfl

/-- Flipping `.D` gives `.U`. -/
@[simp, grind =] theorem dyckStepFlip_D : dyckStepFlip .D = .U := by rfl

/-- `dyckStepFlip` is an involution on `DyckStep`. -/
@[simp, grind =]
theorem dyckStepFlip_dyckStepFlip (s : DyckStep) : dyckStepFlip (dyckStepFlip s) = s := by
  cases s <;> rfl

/-- A Dyck word is symmetric when reversing and flipping steps leaves `p.toList` unchanged. -/
def IsSymmetricDyckWord (p : DyckWord) : Prop := p.toList = (p.toList.map dyckStepFlip).reverse

/-- Definitional unfolding of `IsSymmetricDyckWord`. -/
theorem isSymmetricDyckWord_def (p : DyckWord) :
    IsSymmetricDyckWord p ↔ p.toList = (p.toList.map dyckStepFlip).reverse := by rfl

/-- Computable decidability of `IsSymmetricDyckWord`. -/
instance instDecidablePredIsSymmetricDyckWord : DecidablePred IsSymmetricDyckWord :=
  fun p ↦ inferInstanceAs (Decidable (p.toList = (p.toList.map dyckStepFlip).reverse))

/-- Lattice height of a Dyck path `p` after `k` steps. -/
def dyckHeightAt (p : DyckWord) (k : ℕ) : ℕ :=
  (p.toList.take k).count .U - (p.toList.take k).count .D

/-- Definitional unfolding of `dyckHeightAt`. -/
theorem dyckHeightAt_def (p : DyckWord) (k : ℕ) :
    dyckHeightAt p k = (p.toList.take k).count .U - (p.toList.take k).count .D := by rfl

/-- A Dyck word has no peak at an even level when no `.U, .D` pair reaches an even height. -/
def HasNoEvenLevelPeak (p : DyckWord) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < p.toList.length),
    p.toList[i]'(Nat.lt_of_succ_lt hi) = .U → p.toList[i + 1]'hi = .D →
      ¬ Even (dyckHeightAt p (i + 1))

/-- Definitional unfolding of `HasNoEvenLevelPeak`. -/
theorem hasNoEvenLevelPeak_def (p : DyckWord) :
    HasNoEvenLevelPeak p ↔ ∀ (i : ℕ) (hi : i + 1 < p.toList.length),
      p.toList[i]'(Nat.lt_of_succ_lt hi) = .U → p.toList[i + 1]'hi = .D →
        ¬ Even (dyckHeightAt p (i + 1)) := by rfl

/-- Finite-index reformulation of `HasNoEvenLevelPeak`. -/
theorem hasNoEvenLevelPeak_iff_fin (p : DyckWord) :
    HasNoEvenLevelPeak p ↔ ∀ x : Fin (p.toList.length - 1),
      p.toList[x.val]'(by omega) = .U → p.toList[x.val + 1]'(by omega) = .D →
        ¬ Even (dyckHeightAt p (x.val + 1)) := by
  rw [hasNoEvenLevelPeak_def]; exact ⟨fun h x ↦ h x.val (by omega), fun h i hi ↦ h ⟨i, by omega⟩⟩

/-- Computable decidability of `HasNoEvenLevelPeak`. -/
instance instDecidablePredHasNoEvenLevelPeak : DecidablePred HasNoEvenLevelPeak :=
  fun p ↦ decidable_of_iff (∀ x : Fin (p.toList.length - 1),
    p.toList[x.val]'(by omega) = .U → p.toList[x.val + 1]'(by omega) = .D →
      ¬ Even (dyckHeightAt p (x.val + 1))) (hasNoEvenLevelPeak_iff_fin p).symm

/-- Finite enumeration of symmetric Dyck words of semilength `m` avoiding even-level peaks. -/
instance instFintypeSymmetricNoEvenPeakDyckWord (m : ℕ) :
    Fintype {p : DyckWord // p.semilength = m ∧ IsSymmetricDyckWord p ∧ HasNoEvenLevelPeak p} :=
  Fintype.ofEquiv {x : {p : DyckWord // p.semilength = m} //
      IsSymmetricDyckWord x.1 ∧ HasNoEvenLevelPeak x.1}
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : DyckWord ↦ p.semilength = m)
      (fun p : DyckWord ↦ IsSymmetricDyckWord p ∧ HasNoEvenLevelPeak p))

private theorem count_U_add_count_D (l : List DyckStep) :
    l.count .U + l.count .D = l.length := by
  induction l with | nil => simp | cons s l ih => cases s <;> simp [← ih] <;> omega
private theorem count_map_flip_U (l : List DyckStep) :
    (l.map dyckStepFlip).count .U = l.count .D := by
  induction l with | nil => simp | cons s l ih => cases s <;> simp [ih]
private theorem count_map_flip_D (l : List DyckStep) :
    (l.map dyckStepFlip).count .D = l.count .U := by
  induction l with | nil => simp | cons s l ih => cases s <;> simp [ih]
private theorem even_dyckHeightAt_iff (p : DyckWord) {k : ℕ} (hk : k ≤ p.toList.length) :
    Even (dyckHeightAt p k) ↔ Even k := by
  have hsum := count_U_add_count_D (p.toList.take k); rw [List.length_take_of_le hk] at hsum
  have hle := p.count_D_le_count_U k; rw [dyckHeightAt_def, Nat.even_iff, Nat.even_iff]; omega
private theorem hasNoEvenLevelPeak_iff_odd (p : DyckWord) :
    HasNoEvenLevelPeak p ↔ ∀ (i : ℕ) (hi : i + 1 < p.toList.length), i % 2 = 1 →
      ¬ (p.toList[i]'(Nat.lt_of_succ_lt hi) = .U ∧ p.toList[i + 1]'hi = .D) := by
  rw [hasNoEvenLevelPeak_def]; refine forall₂_congr fun i hi ↦ ?_
  rw [even_dyckHeightAt_iff p hi.le, Nat.even_iff]
  exact ⟨fun h hodd ⟨hU, hD⟩ ↦ h hU hD (by omega), fun h hU hD hev ↦ h (by omega) ⟨hU, hD⟩⟩
private def symDyckWord (h : List DyckStep)
    (hh : ∀ k, (h.take k).count .D ≤ (h.take k).count .U) : DyckWord where
  toList := h ++ (h.map dyckStepFlip).reverse
  count_U_eq_count_D := by
    simp only [List.count_append, List.count_reverse, count_map_flip_U, count_map_flip_D, add_comm]
  count_D_le_count_U i := by
    by_cases hi : i ≤ h.length
    · rw [List.take_append_of_le_length hi]; exact hh i
    · by_cases hi2 : 2 * h.length ≤ i
      · rw [List.take_of_length_le
          (by simp only [List.length_append, List.length_reverse, List.length_map]; omega)]
        simp only [List.count_append, List.count_reverse, count_map_flip_U, count_map_flip_D]; omega
      · rw [List.take_append, List.take_of_length_le (by omega : h.length ≤ i)]
        set q := 2 * h.length - i
        have hsplit : (h.map dyckStepFlip).reverse =
            ((h.drop q).map dyckStepFlip).reverse ++ ((h.take q).map dyckStepFlip).reverse := by
          conv_lhs => rw [← List.take_append_drop q h]
          rw [List.map_append, List.reverse_append]
        have hdlen : (((h.drop q).map dyckStepFlip).reverse).length = i - h.length := by
          simp only [List.length_reverse, List.length_map, List.length_drop]; omega
        rw [hsplit, List.take_left' hdlen]
        simp only [List.count_append, List.count_reverse, count_map_flip_U, count_map_flip_D]
        have hcU : h.count .U = (h.take q).count .U + (h.drop q).count .U := by
          conv_lhs => rw [← List.take_append_drop q h]; exact List.count_append ..
        have hcD : h.count .D = (h.take q).count .D + (h.drop q).count .D := by
          conv_lhs => rw [← List.take_append_drop q h]; exact List.count_append ..
        have hhq := hh q; omega
private theorem semilength_symDyckWord (h : List DyckStep)
    (hh : ∀ k, (h.take k).count .D ≤ (h.take k).count .U) :
    (symDyckWord h hh).semilength = h.length := by
  have hlen : 2 * (symDyckWord h hh).semilength = (h ++ (h.map dyckStepFlip).reverse).length :=
    (symDyckWord h hh).two_mul_semilength_eq_length
  simp only [List.length_append, List.length_reverse, List.length_map] at hlen; omega
private theorem map_flip_flip (h : List DyckStep) :
    (h.map dyckStepFlip).map dyckStepFlip = h := by
  induction h with | nil => rfl | cons _ _ ih =>
    simp only [List.map_cons, dyckStepFlip_dyckStepFlip, ih]
private theorem isSymmetric_symDyckWord (h : List DyckStep)
    (hh : ∀ k, (h.take k).count .D ≤ (h.take k).count .U) :
    IsSymmetricDyckWord (symDyckWord h hh) := by
  rw [isSymmetricDyckWord_def]; simp only [symDyckWord, List.map_append, List.reverse_append,
    List.map_reverse, List.reverse_reverse, map_flip_flip]
private theorem toList_eq_symDyck_of_isSymmetric {p : DyckWord} (hsym : IsSymmetricDyckWord p) :
    p.toList = p.toList.take p.semilength ++
      ((p.toList.take p.semilength).map dyckStepFlip).reverse := by
  have hlen : p.toList.length = 2 * p.semilength := p.two_mul_semilength_eq_length.symm
  set a := p.toList.take p.semilength; set b := p.toList.drop p.semilength
  have hab : p.toList = a ++ b := (List.take_append_drop p.semilength p.toList).symm
  have hal : a.length = p.semilength := by simp only [a, List.length_take, hlen]; omega
  have hbl : ((b.map dyckStepFlip).reverse).length = p.semilength := by
    simp only [b, List.length_reverse, List.length_map, List.length_drop, hlen]; omega
  have heq : a ++ b = (b.map dyckStepFlip).reverse ++ (a.map dyckStepFlip).reverse := by
    have hs := hsym; rw [isSymmetricDyckWord_def] at hs
    conv_lhs => rw [← hab]; rw [hs, hab, List.map_append, List.reverse_append]
  have hd := congrArg (List.drop p.semilength) heq
  rw [List.drop_left' hal, List.drop_left' hbl] at hd; rw [hab, hd]
private theorem getElem_symDyck_right (h : List DyckStep) {i : ℕ}
    (hge : h.length ≤ i) (hlt : i < 2 * h.length) :
    (h ++ (h.map dyckStepFlip).reverse)[i]'(by
        simp only [List.length_append, List.length_reverse, List.length_map]; omega) =
      dyckStepFlip (h[2 * h.length - 1 - i]'(by omega)) := by
  rw [List.getElem_append_right hge]
  simp only [List.getElem_reverse, List.length_map, List.getElem_map]; congr 2; omega
private theorem hasNoEvenLevelPeak_symDyck_iff (h : List DyckStep)
    (hh : ∀ k, (h.take k).count .D ≤ (h.take k).count .U) :
    HasNoEvenLevelPeak (symDyckWord h hh) ↔
      (∀ i (hi : i + 1 < h.length), i % 2 = 1 →
        ¬ (h[i]'(Nat.lt_of_succ_lt hi) = .U ∧ h[i + 1]'hi = .D)) ∧
      (h.length % 2 = 0 → ∀ hpos : 0 < h.length,
        h[h.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = .D) := by
  rw [hasNoEvenLevelPeak_iff_odd]; constructor
  · intro hp; refine ⟨fun i hi hodd ⟨hU, hD⟩ ↦ ?_, fun hev hpos ↦ ?_⟩
    · have hi' : i + 1 < (symDyckWord h hh).toList.length := by
        simp only [symDyckWord, List.length_append, List.length_reverse, List.length_map]; omega
      exact hp i hi' hodd
        ⟨by simpa only [symDyckWord, List.getElem_append_left (Nat.lt_of_succ_lt hi)],
         by simpa only [symDyckWord, List.getElem_append_left hi]⟩
    · have hsub : h.length - 1 < h.length := Nat.sub_lt hpos Nat.one_pos
      rcases DyckStep.dichotomy (h[h.length - 1]'hsub) with hU | hD
      · exfalso
        have hi' : (h.length - 1) + 1 < (symDyckWord h hh).toList.length := by
          simp only [symDyckWord, List.length_append, List.length_reverse, List.length_map]; omega
        refine hp (h.length - 1) hi' (by omega)
          ⟨by simpa only [symDyckWord, List.getElem_append_left hsub], ?_⟩
        have hx := getElem_symDyck_right h (i := (h.length - 1) + 1) (by omega) (by omega)
        simp only [symDyckWord, hx,
          show 2 * h.length - 1 - ((h.length - 1) + 1) = h.length - 1 by omega, hU, dyckStepFlip_U]
      · exact hD
  · rintro ⟨hno, hmid⟩ i hi hodd ⟨hU, hD⟩
    have hLlen : (symDyckWord h hh).toList.length = 2 * h.length := by
      simp only [symDyckWord, List.length_append, List.length_reverse, List.length_map]; omega
    by_cases hlt : i + 1 < h.length
    · simp only [symDyckWord, List.getElem_append_left (Nat.lt_of_succ_lt hlt)] at hU
      simp only [symDyckWord, List.getElem_append_left hlt] at hD; exact hno i hlt hodd ⟨hU, hD⟩
    · by_cases heq : i + 1 = h.length
      · obtain rfl : i = h.length - 1 := by omega
        have hd := hmid (by omega) (by omega)
        simp only [symDyckWord,
          List.getElem_append_left (show h.length - 1 < h.length by omega), hd] at hU
        cases hU
      · let j := 2 * h.length - 2 - i
        have h1 : dyckStepFlip (h[j + 1]'(by omega)) = .U := by
          have hx := getElem_symDyck_right h (by omega : h.length ≤ i) (by omega)
          simpa only [symDyckWord, show 2 * h.length - 1 - i = j + 1 by omega, hx] using hU
        have h2 : dyckStepFlip (h[j]'(by omega)) = .D := by
          have hx := getElem_symDyck_right h (i := i + 1) (by omega) (by omega)
          simpa only [symDyckWord, show 2 * h.length - 1 - (i + 1) = j by omega, hx] using hD
        exact hno j (by omega) (by omega)
          ⟨by cases hx : h[j]'(by omega) <;> simp_all,
           by cases hx : h[j + 1]'(by omega) <;> simp_all⟩
private theorem hasNoEvenLevelPeak_symDyck_odd {m : ℕ} (h : List DyckStep)
    (hlen : h.length = 2 * m + 1) (hh : ∀ k, (h.take k).count .D ≤ (h.take k).count .U) :
    HasNoEvenLevelPeak (symDyckWord h hh) ↔
      ∀ r (hr : r < m), ¬ (h[2 * r + 1]'(by omega) = .U ∧ h[2 * r + 2]'(by omega) = .D) := by
  rw [hasNoEvenLevelPeak_symDyck_iff]
  refine ⟨fun ⟨hno, _⟩ r hr ↦ hno (2 * r + 1) (by omega) (by omega), fun hno ↦ ⟨?_, by omega⟩⟩
  intro i hi hodd; let r := i / 2
  simpa only [show i = 2 * r + 1 by omega, show (2 * r + 1) + 1 = 2 * r + 2 by omega]
    using hno r (by omega)
private def fin3OfPair : DyckStep → DyckStep → Fin 3
  | .U, .U => 0 | .D, .U => 1 | _, _ => 2
private def pairOfFin3 : Fin 3 → List DyckStep
  | 0 => [.U, .U] | 1 => [.D, .U] | 2 => [.D, .D]
private theorem pairOfFin3_fin3OfPair {s₁ s₂ : DyckStep} (hne : ¬ (s₁ = .U ∧ s₂ = .D)) :
    pairOfFin3 (fin3OfPair s₁ s₂) = [s₁, s₂] := by
  cases s₁ <;> cases s₂ <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hne
private theorem pairOfFin3_no_UD (d : Fin 3) {s₁ s₂ : DyckStep} (h : pairOfFin3 d = [s₁, s₂]) :
    ¬ (s₁ = .U ∧ s₂ = .D) := by
  fin_cases d <;> simp only [pairOfFin3, List.cons.injEq, and_true] at h <;>
    rcases h with ⟨rfl, rfl⟩ <;> decide
private theorem stepDiff_pairOfFin3 (d : Fin 3) :
    ((pairOfFin3 d).count .U : ℤ) - (pairOfFin3 d).count .D = 2 * ((1 : ℤ) - (d : ℤ)) := by
  fin_cases d <;> rfl
private def pairWord : ∀ {m : ℕ}, (Fin m → Fin 3) → List DyckStep
  | 0, _ => []
  | m + 1, w => pairWord (fun i : Fin m ↦ w i.castSucc) ++ pairOfFin3 (w (Fin.last m))
private theorem pairWord_len : ∀ {m : ℕ} (w : Fin m → Fin 3), (pairWord w).length = 2 * m
  | 0, _ => rfl
  | m + 1, w => by
    have hl : (pairOfFin3 (w (Fin.last m))).length = 2 := by
      rcases h : w (Fin.last m) with ⟨v, hv⟩
      interval_cases v <;> rfl
    rw [pairWord, List.length_append, pairWord_len, hl]; omega
private theorem pairWord_getElem : ∀ {m : ℕ} (w : Fin m → Fin 3) (r : Fin m),
    [(pairWord w)[2 * r.val]'(by rw [pairWord_len]; omega),
     (pairWord w)[2 * r.val + 1]'(by rw [pairWord_len]; omega)] = pairOfFin3 (w r)
  | m + 1, w, r => by
    have hl : (pairWord (fun i : Fin m ↦ w i.castSucc)).length = 2 * m := pairWord_len _
    refine Fin.lastCases ?_ ?_ r
    · simp only [pairWord, Fin.val_last]
      rw [List.getElem_append_right (by rw [hl]), List.getElem_append_right (by rw [hl]; omega)]
      simp only [hl, Nat.sub_self, show 2 * m + 1 - 2 * m = 1 by omega]
      have hpair : ∀ d : Fin 3,
          [(pairOfFin3 d)[0]'(by fin_cases d <;> simp [pairOfFin3]),
           (pairOfFin3 d)[1]'(by fin_cases d <;> simp [pairOfFin3])] = pairOfFin3 d := by
        intro d; fin_cases d <;> rfl
      exact hpair (w (Fin.last m))
    · intro r'
      have hr' := r'.isLt
      simp only [pairWord, Fin.val_castSucc]
      rw [List.getElem_append_left (by rw [hl]; omega),
        List.getElem_append_left (by rw [hl]; omega)]
      exact pairWord_getElem (fun i : Fin m ↦ w i.castSucc) r'
private theorem pairWord_injective {m : ℕ} : Function.Injective (@pairWord m) := by
  intro w₁ w₂ h; refine funext fun r ↦ ?_
  have h0 : (pairWord w₁)[2 * r.val]'(by rw [pairWord_len]; omega) =
      (pairWord w₂)[2 * r.val]'(by rw [pairWord_len]; omega) := by simp [h]
  have h1 : (pairWord w₁)[2 * r.val + 1]'(by rw [pairWord_len]; omega) =
      (pairWord w₂)[2 * r.val + 1]'(by rw [pairWord_len]; omega) := by simp [h]
  have hp : pairOfFin3 (w₁ r) = pairOfFin3 (w₂ r) :=
    (pairWord_getElem w₁ r).symm.trans (by rw [h0, h1]; exact pairWord_getElem w₂ r)
  have hfin : ∀ a b : Fin 3, pairOfFin3 a = pairOfFin3 b → a = b := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | cases hab
  exact hfin _ _ hp
private theorem pairWord_count_diff : ∀ {m : ℕ} (w : Fin m → Fin 3),
    ((pairWord w).count .U : ℤ) - (pairWord w).count .D = 2 * ∑ i : Fin m, ((1 : ℤ) - (w i : ℤ))
  | 0, _ => by simp [pairWord]
  | m + 1, w => by
    rw [pairWord, List.count_append, List.count_append, Nat.cast_add, Nat.cast_add,
      Fin.sum_univ_castSucc]
    have ih := pairWord_count_diff (fun i : Fin m ↦ w i.castSucc)
    have hlast := stepDiff_pairOfFin3 (w (Fin.last m)); linarith
private theorem pairWord_take_even : ∀ {m : ℕ} (w : Fin m → Fin 3) (t : ℕ), t ≤ m →
    (((pairWord w).take (2 * t)).count .U : ℤ) - ((pairWord w).take (2 * t)).count .D =
      2 * ∑ i : Fin m with i.val < t, ((1 : ℤ) - (w i : ℤ))
  | 0, w, 0, _ => by simp [pairWord]
  | m + 1, w, t, ht => by
    have hl : (pairWord (fun i : Fin m ↦ w i.castSucc)).length = 2 * m := pairWord_len _
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [pairWord, List.take_append_of_le_length (by omega),
        pairWord_take_even (fun i : Fin m ↦ w i.castSucc) t (by omega)]
      congr 1
      rcases t with _ | t'
      · simp
      · have hm_pos : 0 < m := by omega
        refine Finset.sum_nbij' (fun i ↦ i.castSucc)
          (fun i ↦ if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, hm_pos⟩) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hm : i.val < m := by omega
          simp [hm, hi]
        · intro i _; simp [i.isLt]
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hm : i.val < m := by omega
          ext; simp [hm]
        · intro _ _; rfl
    · rw [List.take_of_length_le (by rw [pairWord_len]), pairWord_count_diff]
      congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (true_iff _).mpr i.isLt
private theorem pairWord_walk_iff {m : ℕ} (w : Fin m → Fin 3) :
    (∀ k, ((DyckStep.U :: pairWord w).take k).count .D ≤
        ((DyckStep.U :: pairWord w).take k).count .U) ↔
      ∀ j : Fin m, 0 ≤ ∑ i : Fin m with i ≤ j, ((1 : ℤ) - (w i : ℤ)) := by
  have hsum_eq : ∀ j : Fin m, Finset.univ.filter (· ≤ j) =
      Finset.univ.filter (fun i : Fin m ↦ i.val < j.val + 1) := fun j ↦ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
  constructor
  · intro hk j
    have h := hk (2 * (j.val + 1) + 1)
    rw [List.take_succ_cons] at h
    have hev := pairWord_take_even w (j.val + 1) j.isLt
    have hc1 : (DyckStep.U :: (pairWord w).take (2 * (j.val + 1))).count .D =
        ((pairWord w).take (2 * (j.val + 1))).count .D := by simp
    have hc2 : (DyckStep.U :: (pairWord w).take (2 * (j.val + 1))).count .U =
        ((pairWord w).take (2 * (j.val + 1))).count .U + 1 := by simp
    rw [hc1, hc2] at h; rw [hsum_eq j]; omega
  · intro hj k; cases k with
    | zero => simp
    | succ k' =>
      rw [List.take_succ_cons]
      have hc1 : (DyckStep.U :: (pairWord w).take k').count .D =
          ((pairWord w).take k').count .D := by simp
      have hc2 : (DyckStep.U :: (pairWord w).take k').count .U =
          ((pairWord w).take k').count .U + 1 := by simp
      rw [hc1, hc2]
      by_cases hkm : 2 * m ≤ k'
      · rw [List.take_of_length_le (by rw [pairWord_len]; omega)]
        rcases m with _ | m'
        · simp [pairWord]
        · have hm := hj (Fin.last m')
          have hev := pairWord_take_even w (m' + 1) le_rfl
          rw [List.take_of_length_le (by rw [pairWord_len])] at hev
          have hfin : (Fin.last m').val + 1 = m' + 1 := rfl
          rw [hsum_eq (Fin.last m'), hfin] at hm; omega
      · let r := k' / 2
        have hr : r < m := by omega
        have hbase : 0 ≤ (((pairWord w).take (2 * r)).count .U : ℤ) -
            ((pairWord w).take (2 * r)).count .D := by
          rcases r with _ | r'
          · simp
          · have hjr := hj ⟨r', by omega⟩
            have hev := pairWord_take_even w (r' + 1) (by omega)
            have hfin : (⟨r', by omega⟩ : Fin m).val + 1 = r' + 1 := rfl
            rw [hsum_eq ⟨r', by omega⟩, hfin] at hjr; omega
        rcases Nat.even_or_odd' k' with ⟨q, hq | hq⟩
        · have hk' : k' = 2 * r := by omega
          rw [hk']; omega
        · have hk' : k' = 2 * r + 1 := by omega
          have htake : (pairWord w).take k' =
              (pairWord w).take (2 * r) ++ [(pairWord w)[2 * r]'(by rw [pairWord_len]; omega)] := by
            conv_lhs => rw [hk']
            exact List.take_succ_eq_append_getElem (by rw [pairWord_len]; omega)
          rw [htake, List.count_append, List.count_append]
          cases (pairWord w)[2 * r]'(by rw [pairWord_len]; omega) <;> simp <;> omega
private theorem exists_pairWord : ∀ {m : ℕ} (xs : List DyckStep) (hlen : xs.length = 2 * m),
    (∀ r (hr : r < m), ¬ (xs[2 * r]'(by omega) = .U ∧ xs[2 * r + 1]'(by omega) = .D)) →
    ∃ w : Fin m → Fin 3, pairWord w = xs
  | 0, [], _, _ => ⟨fun i ↦ i.elim0, rfl⟩
  | 0, _ :: _, hlen, _ => by simp at hlen
  | m + 1, xs, hlen, hno => by
    have hlen' : (xs.take (2 * m)).length = 2 * m := by simp [hlen]
    have hno' : ∀ r (hr : r < m), ¬ ((xs.take (2 * m))[2 * r]'(by omega) = .U ∧
        (xs.take (2 * m))[2 * r + 1]'(by omega) = .D) := fun r hr ⟨h1, h2⟩ ↦ by
      simp only [List.getElem_take] at h1 h2; exact hno r (by omega) ⟨h1, h2⟩
    obtain ⟨w', hw'⟩ := exists_pairWord (xs.take (2 * m)) hlen' hno'
    let s₁ := xs[2 * m]'(by omega); let s₂ := xs[2 * m + 1]'(by omega)
    let w : Fin (m + 1) → Fin 3 := Fin.snoc w' (fin3OfPair s₁ s₂)
    refine ⟨w, ?_⟩
    have hw_pref : (fun i : Fin m ↦ w i.castSucc) = w' := funext fun i ↦ Fin.snoc_castSucc ..
    rw [pairWord, hw_pref, hw', show w (Fin.last m) = fin3OfPair s₁ s₂ from Fin.snoc_last ..,
      pairOfFin3_fin3OfPair (hno m (Nat.lt_succ_self m))]
    have hdrop : xs.drop (2 * m) = [s₁, s₂] := by
      have hd1 : xs.drop (2 * m) = xs[2 * m] :: xs.drop (2 * m + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hd2 : xs.drop (2 * m + 1) = xs[2 * m + 1] :: xs.drop (2 * m + 2) :=
        List.drop_eq_getElem_cons (by omega)
      have hdnil : xs.drop (2 * m + 2) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd1, hd2, hdnil]
    have htd := List.take_append_drop (2 * m) xs
    rwa [hdrop] at htd
@[ext]
private structure OddHalfWord (m : ℕ) where
  toList : List DyckStep
  length_eq : toList.length = 2 * m + 1
  walk : ∀ k, (toList.take k).count .D ≤ (toList.take k).count .U
  no_UD : ∀ r (hr : r < m),
    ¬ (toList[2 * r + 1]'(by omega) = .U ∧ toList[2 * r + 2]'(by omega) = .D)
private theorem oddHalf_head_eq_U {m : ℕ} (w : OddHalfWord m) :
    w.toList = .U :: w.toList.tail := by
  rcases hxl : w.toList with _ | ⟨s, rest⟩
  · have hl := w.length_eq; simp [hxl] at hl
  · have h1 := w.walk 1; rw [hxl] at h1; cases s with | U => rfl | D => simp at h1
private def oddSymDyckEquivHalf (m : ℕ) :
    {p : DyckWord // p.semilength = 2 * m + 1 ∧ IsSymmetricDyckWord p ∧ HasNoEvenLevelPeak p} ≃
      OddHalfWord m where
  toFun x :=
    let h := x.1.toList.take (2 * m + 1)
    have hp_len : x.1.toList.length = 4 * m + 2 := by
      have := x.1.two_mul_semilength_eq_length; rw [x.2.1] at this; omega
    have hh_len : h.length = 2 * m + 1 := by simp only [h, List.length_take, hp_len]; omega
    have hh_walk : ∀ k, (h.take k).count .D ≤ (h.take k).count .U := fun k ↦ by
      rw [List.take_take]; exact x.1.count_D_le_count_U _
    have hp_eq : x.1 = symDyckWord h hh_walk := by
      ext1; have hts := toList_eq_symDyck_of_isSymmetric x.2.2.1; rwa [x.2.1] at hts
    ⟨h, hh_len, hh_walk, (hasNoEvenLevelPeak_symDyck_odd h hh_len hh_walk).mp (hp_eq ▸ x.2.2.2)⟩
  invFun w := ⟨symDyckWord w.toList w.walk,
    (semilength_symDyckWord w.toList w.walk).trans w.length_eq,
    isSymmetric_symDyckWord w.toList w.walk,
    (hasNoEvenLevelPeak_symDyck_odd w.toList w.length_eq w.walk).mpr w.no_UD⟩
  left_inv x := by
    apply Subtype.ext; apply DyckWord.ext; dsimp only [symDyckWord]
    have hts := (toList_eq_symDyck_of_isSymmetric x.2.2.1).symm; rwa [x.2.1] at hts
  right_inv w := OddHalfWord.ext (List.take_left' w.length_eq)
private noncomputable def oddHalfEquivWalk (m : ℕ) :
    {w : Fin m → Fin 3 // ∀ j : Fin m, 0 ≤ ∑ i : Fin m with i ≤ j, ((1 : ℤ) - (w i : ℤ))} ≃
      OddHalfWord m :=
  Equiv.ofBijective
    (fun v ↦ ⟨.U :: pairWord v.1, by simp [pairWord_len], (pairWord_walk_iff v.1).mpr v.2,
      fun r hr ⟨hU, hD⟩ ↦ by
        have hg := pairWord_getElem v.1 ⟨r, hr⟩
        simp only [List.getElem_cons_succ] at hU hD
        rw [hU, hD] at hg
        exact pairOfFin3_no_UD (v.1 ⟨r, hr⟩) hg.symm ⟨rfl, rfl⟩⟩)
    ⟨fun v₁ v₂ h ↦ Subtype.ext
        (pairWord_injective (List.cons.inj (congrArg OddHalfWord.toList h)).2),
     fun x ↦ by
       have hcons := oddHalf_head_eq_U x
       have htl : x.toList.tail.length = 2 * m := by
         have := congrArg List.length hcons; rw [x.length_eq, List.length_cons] at this; omega
       obtain ⟨w, hw⟩ := exists_pairWord x.toList.tail htl fun r hr ⟨hU, hD⟩ ↦ by
         have := x.length_eq
         exact x.no_UD r hr
           ⟨by simpa only [List.getElem_tail] using hU,
            by simpa only [List.getElem_tail, show 2 * r + 1 + 1 = 2 * r + 2 by omega] using hD⟩
       have hwk : ∀ j : Fin m, 0 ≤ ∑ i : Fin m with i ≤ j, ((1 : ℤ) - (w i : ℤ)) :=
         (pairWord_walk_iff w).mp fun k ↦ by
           have hx := x.walk k; rwa [hcons, ← hw] at hx
       exact ⟨⟨w, hwk⟩, OddHalfWord.ext (by dsimp only; rw [hw, ← hcons])⟩⟩
private theorem walk_append_D_of_odd {m : ℕ} (h : List DyckStep) (hlen : h.length = 2 * m + 1)
    (hh : ∀ k, (h.take k).count DyckStep.D ≤ (h.take k).count DyckStep.U) :
    ∀ k, ((h ++ [DyckStep.D]).take k).count DyckStep.D ≤
      ((h ++ [DyckStep.D]).take k).count DyckStep.U := fun k ↦ by
  by_cases hk : k ≤ h.length
  · rw [List.take_append_of_le_length hk]; exact hh k
  · rw [List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega),
      List.count_append, List.count_append]
    have hsum := count_U_add_count_D h
    have hle : h.count DyckStep.D ≤ h.count DyckStep.U := by
      simpa only [List.take_of_length_le (le_refl h.length)] using hh h.length
    have hc1 : ([DyckStep.D] : List DyckStep).count DyckStep.D = 1 := rfl
    have hc2 : ([DyckStep.D] : List DyckStep).count DyckStep.U = 0 := rfl
    rw [hc1, hc2]; omega
private def oddHalfEquivEvenSymDyck (m : ℕ) :
    OddHalfWord m ≃ {q : DyckWord //
      q.semilength = 2 * m + 2 ∧ IsSymmetricDyckWord q ∧ HasNoEvenLevelPeak q} where
  toFun w := by
    let hh' := walk_append_D_of_odd w.toList w.length_eq w.walk
    have hlen' : (w.toList ++ [DyckStep.D]).length = 2 * m + 2 := by
      simp only [List.length_append, List.length_singleton, w.length_eq]
    refine ⟨symDyckWord (w.toList ++ [DyckStep.D]) hh',
      (semilength_symDyckWord _ hh').trans hlen', isSymmetric_symDyckWord _ hh',
      (hasNoEvenLevelPeak_symDyck_iff _ hh').mpr ⟨fun i hi hodd ↦ ?_, fun _ _ ↦ ?_⟩⟩
    · have hi_lt : i + 1 < w.toList.length := by have := w.length_eq; omega
      rw [List.getElem_append_left (Nat.lt_of_succ_lt hi_lt), List.getElem_append_left hi_lt]
      let r := i / 2
      simpa only [show i = 2 * r + 1 by omega, show (2 * r + 1) + 1 = 2 * r + 2 by omega]
        using w.no_UD r (by have := w.length_eq; omega)
    · rw [List.getElem_append_right (by have := w.length_eq; omega)]; simp [hlen', w.length_eq]
  invFun y :=
    let h := y.1.toList.take (2 * m + 1)
    have hq_len : y.1.toList.length = 4 * m + 4 := by
      have := y.1.two_mul_semilength_eq_length; rw [y.2.1] at this; omega
    have hh_len : h.length = 2 * m + 1 := by simp only [h, List.length_take, hq_len]; omega
    have hh_walk : ∀ k, (h.take k).count DyckStep.D ≤ (h.take k).count DyckStep.U := fun k ↦ by
      rw [List.take_take]; exact y.1.count_D_le_count_U _
    have hno_y := (hasNoEvenLevelPeak_iff_odd y.1).mp y.2.2.2
    ⟨h, hh_len, hh_walk, fun r hr ⟨hU, hD⟩ ↦ hno_y (2 * r + 1) (by omega) (by omega)
      ⟨by simpa only [h, List.getElem_take] using hU,
       by simpa only [h, List.getElem_take] using hD⟩⟩
  left_inv w := by
    apply OddHalfWord.ext; dsimp only [symDyckWord]
    have hle : 2 * m + 1 ≤ (w.toList ++ [DyckStep.D]).length := by
      simp only [List.length_append, List.length_singleton, w.length_eq]; omega
    rw [List.take_append_of_le_length hle, List.take_left' w.length_eq]
  right_inv y := by
    apply Subtype.ext; apply DyckWord.ext
    have hq_len : y.1.toList.length = 4 * m + 4 := by
      have := y.1.two_mul_semilength_eq_length; rw [y.2.1] at this; omega
    let h' := y.1.toList.take (2 * m + 2)
    have hh'_len : h'.length = 2 * m + 2 := by simp only [h', List.length_take, hq_len]; omega
    have hh'_walk : ∀ k, (h'.take k).count .D ≤ (h'.take k).count .U := fun k ↦ by
      rw [List.take_take]; exact y.1.count_D_le_count_U _
    have hy_eq : y.1 = symDyckWord h' hh'_walk := by
      ext1; have hts := toList_eq_symDyck_of_isSymmetric y.2.2.1; rwa [y.2.1] at hts
    have hs_eq_D : h'[2 * m + 1]'(by omega) = DyckStep.D := by
      have hmid := ((hasNoEvenLevelPeak_symDyck_iff h' hh'_walk).mp (hy_eq ▸ y.2.2.2)).2
        (by omega) (by omega)
      simpa only [show h'.length - 1 = 2 * m + 1 by omega] using hmid
    have hh'_eq : h' = y.1.toList.take (2 * m + 1) ++ [DyckStep.D] := by
      have hc := (List.take_concat_get' h' (2 * m + 1) (by omega)).symm
      rw [List.take_of_length_le (by omega : h'.length ≤ 2 * m + 1 + 1)] at hc
      have htake_eq : h'.take (2 * m + 1) = y.1.toList.take (2 * m + 1) := by
        simp only [h', List.take_take, show min (2 * m + 1) (2 * m + 2) = 2 * m + 1 by omega]
      rw [hc, htake_eq, hs_eq_D]
    dsimp only [symDyckWord]; rw [← hh'_eq]; exact congrArg DyckWord.toList hy_eq.symm

/-- For all `n ≥ 1`, `perfectLatticeCount n` (`a_n`, OEIS A005773) counts symmetric Dyck paths of
semilength `2 * n - 1` having no peaks at an even level. -/
theorem card_symmetricDyckWord_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {p : DyckWord //
        p.semilength = 2 * n - 1 ∧ IsSymmetricDyckWord p ∧ HasNoEvenLevelPeak p} =
      perfectLatticeCount n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, perfectLatticeCount_succ,
    motzkinPrefixCount_eq_nonnegTernaryWalkCount, Nat.nonnegTernaryWalkCount_def,
    ← Fintype.card_coe]
  let E : ↥(Finset.univ.filter fun w : Fin m → Fin 3 ↦
        ∀ j : Fin m, 0 ≤ ∑ i with i ≤ j, ((1 : ℤ) - (w i : ℤ))) ≃
      {w : Fin m → Fin 3 // ∀ j : Fin m, 0 ≤ ∑ i : Fin m with i ≤ j, ((1 : ℤ) - (w i : ℤ))} :=
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr (((oddSymDyckEquivHalf m).trans (oddHalfEquivWalk m).symm).trans E.symm)

/-- For all `n ≥ 1`, `perfectLatticeCount n` (`a_n`, OEIS A005773) counts symmetric Dyck paths of
semilength `2 * n` having no peaks at an even level. -/
theorem card_symmetricDyckWord_two_mul {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {p : DyckWord //
        p.semilength = 2 * n ∧ IsSymmetricDyckWord p ∧ HasNoEvenLevelPeak p} =
      perfectLatticeCount n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  rw [Fintype.card_congr ((oddHalfEquivEvenSymDyck m).symm.trans (oddSymDyckEquivHalf m).symm)]
  exact card_symmetricDyckWord_two_mul_sub_one (Nat.succ_pos m)

end SymmetricDyck

/-! ### 3. Dyck Words Avoiding the Contiguous Factor `DUUU` -/

section DyckAvoidsDUUU

/-- A Dyck word avoids the contiguous factor `DUUU`. -/
def AvoidsDUUU (p : DyckWord) : Prop := ¬ ([DyckStep.D, .U, .U, .U] <:+: p.toList)

/-- Definitional unfolding of `AvoidsDUUU`. -/
theorem avoidsDUUU_def (p : DyckWord) :
    AvoidsDUUU p ↔ ¬ ([DyckStep.D, .U, .U, .U] <:+: p.toList) := by rfl

/-- Computable decidability of `AvoidsDUUU`. -/
instance instDecidablePredAvoidsDUUU : DecidablePred AvoidsDUUU :=
  fun p ↦ inferInstanceAs (Decidable (¬ ([DyckStep.D, .U, .U, .U] <:+: p.toList)))

/-- Finite enumeration of Dyck words of semilength `n` avoiding `DUUU`. -/
instance instFintypeAvoidsDUUUDyckWord (n : ℕ) :
    Fintype {p : DyckWord // p.semilength = n ∧ AvoidsDUUU p} :=
  Fintype.ofEquiv {x : {p : DyckWord // p.semilength = n} // AvoidsDUUU x.1}
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : DyckWord ↦ p.semilength = n) AvoidsDUUU)

private def AvoidsDUUUNoUUU (q : DyckWord) : Prop :=
  AvoidsDUUU q ∧ ¬ ([DyckStep.U, .U, .U] <+: q.toList)
private instance instDecidablePredAvoidsDUUUNoUUU : DecidablePred AvoidsDUUUNoUUU :=
  fun q ↦ inferInstanceAs (Decidable (AvoidsDUUU q ∧ ¬ ([DyckStep.U, .U, .U] <+: q.toList)))
private theorem toList_nest_add (a b : DyckWord) :
    (a.nest + b).toList = DyckStep.U :: (a.toList ++ (DyckStep.D :: b.toList)) := by
  change ([DyckStep.U] ++ a.toList ++ [DyckStep.D]) ++ b.toList = _
  simp only [List.cons_append, List.nil_append, List.append_assoc]
private theorem duuu_infix_append_D_cons_iff (xs ys : List DyckStep) :
    [DyckStep.D, .U, .U, .U] <:+: xs ++ (DyckStep.D :: ys) ↔
      [DyckStep.D, .U, .U, .U] <:+: xs ∨
        [DyckStep.U, .U, .U] <+: ys ∨ [DyckStep.D, .U, .U, .U] <:+: ys := by
  induction xs with
  | nil =>
    rw [List.nil_append, List.infix_cons_iff]
    simp only [List.cons_prefix_cons, true_and, List.infix_nil, List.cons_ne_nil, false_or]
  | cons x xs' ih =>
    rw [List.cons_append, List.infix_cons_iff, ih, List.infix_cons_iff, ← or_assoc]
    refine or_congr_left ?_
    rcases xs' with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, xs''⟩⟩⟩ <;>
      simp [List.cons_prefix_cons, List.prefix_nil]
private theorem avoidsDUUU_nest_add_iff (a b : DyckWord) :
    AvoidsDUUU (a.nest + b) ↔ AvoidsDUUU a ∧ AvoidsDUUUNoUUU b := by
  rw [avoidsDUUU_def, avoidsDUUU_def, AvoidsDUUUNoUUU, avoidsDUUU_def, toList_nest_add,
    List.infix_cons_iff, or_iff_right (by simp [List.cons_prefix_cons]),
    duuu_infix_append_D_cons_iff]; tauto
private theorem uuu_prefix_nest_add_iff (a b : DyckWord) :
    [DyckStep.U, .U, .U] <+: (a.nest + b).toList ↔ [DyckStep.U, .U] <+: a.toList := by
  rw [toList_nest_add, List.cons_prefix_cons]; simp only [true_and]
  rcases ha : a.toList with _ | ⟨x₁, _ | ⟨x₂, xs⟩⟩ <;> simp [List.cons_prefix_cons]
private theorem uu_prefix_iff (a : DyckWord) :
    [DyckStep.U, .U] <+: a.toList ↔ a ≠ 0 ∧ a.insidePart ≠ 0 := by
  by_cases ha : a = 0
  · subst ha; rw [DyckWord.toList_eq_nil.mpr rfl]; simp
  · have htl : a.toList =
        DyckStep.U :: (a.insidePart.toList ++ (DyckStep.D :: a.outsidePart.toList)) := by
      conv_lhs => rw [← DyckWord.nest_insidePart_add_outsidePart ha]
      exact toList_nest_add a.insidePart a.outsidePart
    rw [htl, List.cons_prefix_cons]; simp only [true_and, ha, ne_eq, not_false_eq_true]
    by_cases hi : a.insidePart = 0
    · simp [hi, DyckWord.toList_eq_nil.mpr]
    · simp only [hi, not_false_eq_true, iff_true]
      have hne : a.insidePart.toList ≠ [] := DyckWord.toList_ne_nil.mpr hi
      have hhd := a.insidePart.head_eq_U hne
      cases hxl : a.insidePart.toList with
      | nil => exact absurd hxl hne
      | cons s _ => obtain rfl : s = .U := by simpa [hxl] using hhd
                    simp
private def dyckWordsOf (n : ℕ) : Finset DyckWord :=
  (Finset.univ : Finset {p : DyckWord // p.semilength = n}).map
    ⟨Subtype.val, Subtype.val_injective⟩
private theorem mem_dyckWordsOf {n : ℕ} {p : DyckWord} :
    p ∈ dyckWordsOf n ↔ p.semilength = n := by
  simp only [dyckWordsOf, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
    Subtype.exists]; exact ⟨fun ⟨_, h, hp⟩ ↦ hp ▸ h, fun h ↦ ⟨p, h, rfl⟩⟩
private def noUUUFinset (k : ℕ) : Finset DyckWord := (dyckWordsOf k).filter AvoidsDUUUNoUUU
private def avoidsDUUUFinset (n : ℕ) : Finset DyckWord := (dyckWordsOf n).filter AvoidsDUUU
private theorem dyckWord_eq_zero_of_semilength_zero {p : DyckWord} (hp : p.semilength = 0) :
    p = 0 := by
  have hlen := p.two_mul_semilength_eq_length; rw [hp, mul_zero] at hlen
  exact DyckWord.toList_eq_nil.mp (List.eq_nil_of_length_eq_zero hlen.symm)
private theorem noUUUFinset_card_rec (k : ℕ) :
    (noUUUFinset (k + 2)).card = (noUUUFinset (k + 1)).card +
      ∑ j ∈ Finset.range (k + 1), (noUUUFinset j).card * (noUUUFinset (k - j)).card := by
  let S₁ : Finset DyckWord := (noUUUFinset (k + 1)).image fun b ↦ (0 : DyckWord).nest + b
  let S₂ : Finset DyckWord := (Finset.range (k + 1)).biUnion fun j ↦
    (noUUUFinset j ×ˢ noUUUFinset (k - j)).image fun x ↦ ((0 : DyckWord).nest + x.1).nest + x.2
  have hav0 : AvoidsDUUU (0 : DyckWord) := by
    rw [avoidsDUUU_def, DyckWord.toList_eq_nil.mpr rfl]; simp
  have hpart : noUUUFinset (k + 2) = S₁ ∪ S₂ := by
    ext p; simp only [noUUUFinset, S₁, S₂, Finset.mem_filter, mem_dyckWordsOf, Finset.mem_union,
      Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨hsl, hav, hnu⟩
      have hp_ne : p ≠ 0 := by intro h0; rw [h0, DyckWord.semilength_zero] at hsl; omega
      have hdec := (DyckWord.nest_insidePart_add_outsidePart hp_ne).symm
      have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp_ne
      rw [hdec, avoidsDUUU_nest_add_iff] at hav
      rw [hdec, uuu_prefix_nest_add_iff, uu_prefix_iff] at hnu
      by_cases ha0 : p.insidePart = 0
      · exact Or.inl ⟨p.outsidePart, ⟨by rw [ha0, DyckWord.semilength_zero] at hsum; omega, hav.2⟩,
          by rw [← ha0]; exact hdec.symm⟩
      · have hai0 : p.insidePart.insidePart = 0 := by tauto
        have hadec := (DyckWord.nest_insidePart_add_outsidePart ha0).symm
        have hasum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one ha0
        rw [hai0, DyckWord.semilength_zero] at hasum
        have hav_a : AvoidsDUUUNoUUU p.insidePart.outsidePart := by
          have h1 := hav.1; rw [hadec, hai0, avoidsDUUU_nest_add_iff] at h1; exact h1.2
        exact Or.inr ⟨p.insidePart.outsidePart.semilength, by omega,
          p.insidePart.outsidePart, p.outsidePart, ⟨⟨rfl, hav_a⟩, ⟨by omega, hav.2⟩⟩,
          by rw [← hai0, ← hadec]; exact hdec.symm⟩
    · rintro (⟨b, ⟨hbsl, hbno⟩, rfl⟩ | ⟨j, _, a₂, b, ⟨⟨ha₂sl, ha₂no⟩, ⟨hbsl, hbno⟩⟩, rfl⟩)
      · refine ⟨?_, (avoidsDUUU_nest_add_iff 0 b).mpr ⟨hav0, hbno⟩, ?_⟩
        · rw [DyckWord.semilength_add, DyckWord.semilength_nest, DyckWord.semilength_zero, hbsl]
          omega
        · rw [uuu_prefix_nest_add_iff, uu_prefix_iff]; simp
      · refine ⟨?_, (avoidsDUUU_nest_add_iff _ b).mpr
            ⟨(avoidsDUUU_nest_add_iff 0 a₂).mpr ⟨hav0, ha₂no⟩, hbno⟩, ?_⟩
        · rw [DyckWord.semilength_add, DyckWord.semilength_nest, DyckWord.semilength_add,
            DyckWord.semilength_nest, DyckWord.semilength_zero, ha₂sl, hbsl]; omega
        · rw [uuu_prefix_nest_add_iff, uu_prefix_iff]; simp [DyckWord.nest_ne_zero]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Prod.exists] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, a₂, b₂, _, heq⟩
    have hi := congrArg DyckWord.insidePart heq
    simp only [DyckWord.insidePart_add (DyckWord.nest_ne_zero), DyckWord.insidePart_nest] at hi
    have hsl := congrArg DyckWord.semilength hi
    rw [DyckWord.semilength_add, DyckWord.semilength_nest, DyckWord.semilength_zero] at hsl; omega
  have hpw : ((Finset.range (k + 1) : Set ℕ)).PairwiseDisjoint fun j ↦
      (noUUUFinset j ×ˢ noUUUFinset (k - j)).image fun x ↦
        ((0 : DyckWord).nest + x.1).nest + x.2 := by
    intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, noUUUFinset, Finset.mem_filter,
      mem_dyckWordsOf] at hp₁ hp₂
    rcases hp₁ with ⟨a₁, _, ⟨⟨hs₁, _⟩, _⟩, rfl⟩; rcases hp₂ with ⟨a₂, _, ⟨⟨hs₂, _⟩, _⟩, heq⟩
    have hi := congrArg DyckWord.insidePart heq
    simp only [DyckWord.insidePart_add (DyckWord.nest_ne_zero), DyckWord.insidePart_nest] at hi
    obtain rfl := add_left_cancel hi; exact hne (hs₁.symm.trans hs₂)
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ fun _ _ h ↦ add_left_cancel h, Finset.card_biUnion hpw]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinj : Function.Injective
      (fun x : DyckWord × DyckWord ↦ ((0 : DyckWord).nest + x.1).nest + x.2) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hi := congrArg DyckWord.insidePart h
    simp only [DyckWord.insidePart_add (DyckWord.nest_ne_zero), DyckWord.insidePart_nest] at hi
    have ho := congrArg DyckWord.outsidePart h
    simp only [DyckWord.outsidePart_add (DyckWord.nest_ne_zero), DyckWord.outsidePart_nest,
      zero_add] at ho
    exact Prod.ext (add_left_cancel hi) ho
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product]
private theorem noUUUFinset_card (k : ℕ) : (noUUUFinset k).card = Nat.motzkin k := by
  refine Nat.eq_motzkin_of_rec (f := fun n ↦ (noUUUFinset n).card) ?_ ?_ noUUUFinset_card_rec k
  · suffices noUUUFinset 0 = {0} by rw [this, Finset.card_singleton]
    ext p; simp only [noUUUFinset, Finset.mem_filter, mem_dyckWordsOf, Finset.mem_singleton]
    refine ⟨fun ⟨hs, _⟩ ↦ dyckWord_eq_zero_of_semilength_zero hs, ?_⟩
    rintro rfl; exact ⟨DyckWord.semilength_zero,
      by rw [avoidsDUUU_def, DyckWord.toList_eq_nil.mpr rfl]; simp,
      by rw [DyckWord.toList_eq_nil.mpr rfl]; simp⟩
  · suffices noUUUFinset 1 = {(0 : DyckWord).nest} by rw [this, Finset.card_singleton]
    ext p; simp only [noUUUFinset, Finset.mem_filter, mem_dyckWordsOf, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hs, _⟩
      have hp_ne : p ≠ 0 := by intro h0; rw [h0, DyckWord.semilength_zero] at hs; omega
      have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp_ne
      have hi0 := dyckWord_eq_zero_of_semilength_zero (p := p.insidePart) (by omega)
      have ho0 := dyckWord_eq_zero_of_semilength_zero (p := p.outsidePart) (by omega)
      have hdec := (DyckWord.nest_insidePart_add_outsidePart hp_ne).symm
      rwa [hi0, ho0, add_zero] at hdec
    · rintro rfl
      have htl : ((0 : DyckWord).nest).toList = [DyckStep.U, DyckStep.D] := by
        have h := toList_nest_add 0 0
        rwa [add_zero, DyckWord.toList_eq_nil.mpr rfl, List.nil_append] at h
      exact ⟨by rw [DyckWord.semilength_nest, DyckWord.semilength_zero],
        by rw [avoidsDUUU_def, htl]; decide, by rw [htl]; decide⟩
private theorem avoidsDUUUFinset_card : ∀ n : ℕ, (avoidsDUUUFinset n).card = perfectLatticeCount n
  | 0 => by
    suffices avoidsDUUUFinset 0 = {0} by
      rw [this, Finset.card_singleton, perfectLatticeCount_zero]
    ext p; simp only [avoidsDUUUFinset, Finset.mem_filter, mem_dyckWordsOf, Finset.mem_singleton]
    refine ⟨fun ⟨hs, _⟩ ↦ dyckWord_eq_zero_of_semilength_zero hs, ?_⟩
    rintro rfl; exact ⟨DyckWord.semilength_zero,
      by rw [avoidsDUUU_def, DyckWord.toList_eq_nil.mpr rfl]; simp⟩
  | m + 1 => by
    let S : ℕ → Finset DyckWord := fun k ↦
      (noUUUFinset k ×ˢ avoidsDUUUFinset (m - k)).image fun x ↦ x.2.nest + x.1
    have hpart : avoidsDUUUFinset (m + 1) = (Finset.range (m + 1)).biUnion S := by
      ext p; simp only [avoidsDUUUFinset, noUUUFinset, S, Finset.mem_filter, mem_dyckWordsOf,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨hsl, hav⟩
        have hp_ne : p ≠ 0 := by intro h0; rw [h0, DyckWord.semilength_zero] at hsl; omega
        have hdec := (DyckWord.nest_insidePart_add_outsidePart hp_ne).symm
        have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp_ne
        rw [hdec, avoidsDUUU_nest_add_iff] at hav
        exact ⟨p.outsidePart.semilength, by omega, p.outsidePart, p.insidePart,
          ⟨⟨rfl, hav.2⟩, ⟨by omega, hav.1⟩⟩, hdec.symm⟩
      · rintro ⟨k, _, b, a, ⟨⟨hbsl, hbno⟩, ⟨hasl, haav⟩⟩, rfl⟩
        exact ⟨by rw [DyckWord.semilength_add, DyckWord.semilength_nest, hasl, hbsl]; omega,
          (avoidsDUUU_nest_add_iff a b).mpr ⟨haav, hbno⟩⟩
    have hpw : ((Finset.range (m + 1) : Set ℕ)).PairwiseDisjoint S := by
      intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp₁ hp₂
      simp only [S, Finset.mem_image, Finset.mem_product, Prod.exists, noUUUFinset,
        Finset.mem_filter, mem_dyckWordsOf] at hp₁ hp₂
      rcases hp₁ with ⟨b₁, _, ⟨⟨hs₁, _⟩, _⟩, rfl⟩; rcases hp₂ with ⟨b₂, _, ⟨⟨hs₂, _⟩, _⟩, heq⟩
      have ho := congrArg DyckWord.outsidePart heq
      simp only [DyckWord.outsidePart_add (DyckWord.nest_ne_zero), DyckWord.outsidePart_nest,
        zero_add] at ho; subst ho; exact hne (hs₁.symm.trans hs₂)
    rw [hpart, Finset.card_biUnion hpw, perfectLatticeCount_succ_eq_sum_motzkin_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinj : Function.Injective (fun x : DyckWord × DyckWord ↦ x.2.nest + x.1) := by
      rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h
      have hi := congrArg DyckWord.insidePart h
      simp only [DyckWord.insidePart_add (DyckWord.nest_ne_zero), DyckWord.insidePart_nest] at hi
      have ho := congrArg DyckWord.outsidePart h
      simp only [DyckWord.outsidePart_add (DyckWord.nest_ne_zero), DyckWord.outsidePart_nest,
        zero_add] at ho; exact Prod.ext ho hi
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, noUUUFinset_card,
      avoidsDUUUFinset_card (m - k)]
private theorem card_dyckWord_avoidsDUUU_eq_finset (n : ℕ) :
    Fintype.card {p : DyckWord // p.semilength = n ∧ AvoidsDUUU p} =
      (avoidsDUUUFinset n).card := by
  rw [← Fintype.card_coe]; exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨mem_dyckWordsOf.mpr x.2.1, x.2.2⟩⟩
      invFun := fun y ↦ ⟨y.1, mem_dyckWordsOf.mp (Finset.mem_filter.mp y.2).1,
        (Finset.mem_filter.mp y.2).2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- For all `n ≥ 1`, `perfectLatticeCount n` (`a_n`, OEIS A005773) is the number of Dyck words of
semilength `n` avoiding the contiguous factor `DUUU`. -/
theorem card_dyckWord_avoidsDUUU {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {p : DyckWord // p.semilength = n ∧ AvoidsDUUU p} = perfectLatticeCount n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_dyckWord_avoidsDUUU_eq_finset, avoidsDUUUFinset_card]

/-- Unconditional form for all `n ≥ 0`: Dyck words of semilength `n` avoiding `DUUU` are
enumerated by `perfectLatticeCount n`. -/
theorem card_dyckWord_avoidsDUUU_all (n : ℕ) :
    Fintype.card {p : DyckWord // p.semilength = n ∧ AvoidsDUUU p} = perfectLatticeCount n := by
  rcases n with _ | m
  · rw [card_dyckWord_avoidsDUUU_eq_finset, avoidsDUUUFinset_card]
  · exact card_dyckWord_avoidsDUUU (Nat.succ_pos m)

end DyckAvoidsDUUU


end Papers.arxiv_2610_00775
