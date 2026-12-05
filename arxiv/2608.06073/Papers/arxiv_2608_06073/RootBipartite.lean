module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Tournament
public import Papers.arxiv_2608_06073.HallCapacity

/-!
# Root Bipartite Neighborhood Graph and Hall Deficiency (`arXiv:2608.06073`)

Defines the out- and in-neighborhood finsets `rootOutFinset`, `rootInFinset`, the bipartite
neighborhood operator `rootParents`, and the Hall deficiency `rootDeficiency` of
$G_x = (N^+(x), N^-(x); E)$ at a vertex $x$ of a finite digraph $T$, together with witness
extraction, matching upper bounds, and capacity-two Hall assignments, formalized from Jiangdong Ai
and Yongxin Lan, *Improved Bounds for Unavoidable Claws in Tournaments*
(`final3__2_.tex`, `arXiv:2608.06073`).

## Main declarations

- `Papers.arxiv_2608_06073.rootOutFinset`, `Papers.arxiv_2608_06073.rootInFinset`,
  `Papers.arxiv_2608_06073.rootParents`: finite neighborhood sets $N^+(x)$, $N^-(x)$, and
  $\Gamma_{G_x}(Y)$ with `@[simp]` membership, degree, and disjointness lemmas.
- `Papers.arxiv_2608_06073.rootRel`, `Papers.arxiv_2608_06073.rootDeficiency`,
  `Papers.arxiv_2608_06073.rootFiber`: bipartite graph $G_x$, its Hall deficiency
  $\mathrm{def}(G_x)$, and parent fibers.
- `Papers.arxiv_2608_06073.le_rootDeficiency_of_finset`,
  `Papers.arxiv_2608_06073.exists_finset_witness_rootDeficiency`,
  `Papers.arxiv_2608_06073.rootDeficiency_le_card_sdiff_matching`,
  `Papers.arxiv_2608_06073.exists_capacityTwo_map_at_root`: subset deficiency bounds, witness
  extraction, matching upper bound, and capacity-two maps.

## Source correspondence

- `final3__2_.tex` (, lines 140–146;
  , line 220): `rootOutFinset`, `rootInFinset`, `rootParents`,
  `rootDeficiency`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06073

section RootBipartite

open Finset

variable {V : Type*} [Fintype V]

/-- The finite set `N⁺(x)` of out-neighbors of `x` in `T`. -/
noncomputable def rootOutFinset (T : Digraph V) (x : V) : Finset V :=
  @Finset.filter V (fun p ↦ T.Adj x p) (Classical.decPred _) Finset.univ

/-- Definitional characterization of `rootOutFinset`. -/
lemma rootOutFinset_def (T : Digraph V) (x : V) :
    rootOutFinset T x = @Finset.filter V (fun p ↦ T.Adj x p) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership in `rootOutFinset T x`. -/
@[simp, grind =]
theorem mem_rootOutFinset {T : Digraph V} {x p : V} :
    p ∈ rootOutFinset T x ↔ T.Adj x p := by
  classical
  simp [rootOutFinset]

/-- The cardinality of `rootOutFinset T x` is `T.outDegree x`. -/
@[simp]
theorem card_rootOutFinset (T : Digraph V) (x : V) :
    (rootOutFinset T x).card = T.outDegree x := by
  classical
  have h : rootOutFinset T x = Finset.univ.filter fun w ↦ T.Adj x w := by ext w; simp
  rw [Digraph.outDegree_eq_card_filter, h]

/-- The finite set `N⁻(x)` of in-neighbors of `x` in `T`. -/
noncomputable def rootInFinset (T : Digraph V) (x : V) : Finset V :=
  @Finset.filter V (fun q ↦ T.Adj q x) (Classical.decPred _) Finset.univ

/-- Definitional characterization of `rootInFinset`. -/
lemma rootInFinset_def (T : Digraph V) (x : V) :
    rootInFinset T x = @Finset.filter V (fun q ↦ T.Adj q x) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership in `rootInFinset T x`. -/
@[simp, grind =]
theorem mem_rootInFinset {T : Digraph V} {x q : V} :
    q ∈ rootInFinset T x ↔ T.Adj q x := by
  classical
  simp [rootInFinset]

/-- The cardinality of `rootInFinset T x` is `T.inDegree x`. -/
@[simp]
theorem card_rootInFinset (T : Digraph V) (x : V) :
    (rootInFinset T x).card = T.inDegree x := by
  classical
  have h : rootInFinset T x = Finset.univ.filter fun u ↦ T.Adj u x := by ext u; simp
  rw [Digraph.inDegree_eq_card_filter, h]

/-- In an oriented digraph, `x` does not belong to `rootOutFinset T x`. -/
theorem notMem_rootOutFinset_self {T : Digraph V} (hT : T.IsLoopless) (x : V) :
    x ∉ rootOutFinset T x := by
  simpa using hT.not_adj_self x

/-- In a loopless digraph, `x` does not belong to `rootInFinset T x`. -/
theorem notMem_rootInFinset_self {T : Digraph V} (hT : T.IsLoopless) (x : V) :
    x ∉ rootInFinset T x := by
  simpa using hT.not_adj_self x

/-- In an oriented digraph, `rootOutFinset T x` and `rootInFinset T x` are disjoint. -/
theorem disjoint_rootOutFinset_rootInFinset {T : Digraph V} (hT : T.IsOriented) (x : V) :
    Disjoint (rootOutFinset T x) (rootInFinset T x) := by
  rw [Finset.disjoint_left]
  intro u huOut huIn
  exact hT.not_adj_symm (mem_rootOutFinset.mp huOut) (mem_rootInFinset.mp huIn)

/-- In a tournament, every vertex `u ≠ x` lies in `rootOutFinset T x` or `rootInFinset T x`. -/
theorem mem_rootOutFinset_or_mem_rootInFinset {T : Digraph V} (hT : T.IsTournament)
    {x u : V} (hne : u ≠ x) :
    u ∈ rootOutFinset T x ∨ u ∈ rootInFinset T x := by
  simpa using hT.adj_or_adj hne.symm

/-- The neighborhood `Γ_{G_x}(Y)` in `N⁺(x)` of a subset `Y ⊆ N⁻(x)`: all `p ∈ N⁺(x)` having
an arc `p → y` to some `y ∈ Y`. -/
noncomputable def rootParents (T : Digraph V) (x : V) (Y : Finset V) : Finset V :=
  @Finset.filter V (fun p ↦ T.Adj x p ∧ ∃ y ∈ Y, T.Adj p y) (Classical.decPred _) Finset.univ

/-- Definitional characterization of `rootParents`. -/
lemma rootParents_def (T : Digraph V) (x : V) (Y : Finset V) :
    rootParents T x Y = @Finset.filter V (fun p ↦ T.Adj x p ∧ ∃ y ∈ Y, T.Adj p y)
      (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership in `rootParents T x Y`. -/
@[simp, grind =]
theorem mem_rootParents {T : Digraph V} {x : V} {Y : Finset V} {p : V} :
    p ∈ rootParents T x Y ↔ T.Adj x p ∧ ∃ y ∈ Y, T.Adj p y := by
  classical
  simp [rootParents]

/-- `rootParents T x Y` is always a subset of `rootOutFinset T x`. -/
theorem rootParents_subset_rootOutFinset (T : Digraph V) (x : V) (Y : Finset V) :
    rootParents T x Y ⊆ rootOutFinset T x :=
  fun _ hp ↦ (mem_rootOutFinset).mpr (mem_rootParents.mp hp).1

/-- `rootParents T x` distributes over finite unions. -/
theorem rootParents_union [DecidableEq V] (T : Digraph V) (x : V) (Y₁ Y₂ : Finset V) :
    rootParents T x (Y₁ ∪ Y₂) = rootParents T x Y₁ ∪ rootParents T x Y₂ := by
  ext p
  simp only [mem_rootParents, Finset.mem_union]
  constructor
  · rintro ⟨hxp, y, hy | hy, hpy⟩
    · exact .inl ⟨hxp, y, hy, hpy⟩
    · exact .inr ⟨hxp, y, hy, hpy⟩
  · rintro (⟨hxp, y, hy, hpy⟩ | ⟨hxp, y, hy, hpy⟩)
    · exact ⟨hxp, y, .inl hy, hpy⟩
    · exact ⟨hxp, y, .inr hy, hpy⟩

/-- The bipartite adjacency relation between `rootOutFinset T x` and `rootInFinset T x` where
`p` beats `q` in `T`. -/
def rootRel (T : Digraph V) (x : V)
    (p : rootOutFinset T x) (q : rootInFinset T x) : Prop :=
  T.Adj p.1 q.1

/-- Definitional unfolding of `rootRel`. -/
lemma rootRel_def (T : Digraph V) (x : V)
    (p : rootOutFinset T x) (q : rootInFinset T x) :
    rootRel T x p q = T.Adj p.1 q.1 :=
  rfl

/-- Characterization of `rootRel`. -/
@[simp, grind =]
theorem rootRel_iff (T : Digraph V) (x : V)
    (p : rootOutFinset T x) (q : rootInFinset T x) :
    rootRel T x p q ↔ T.Adj p.1 q.1 :=
  .rfl

private lemma card_biUnion_bipartiteNbrs_eq_rootParents (T : Digraph V) (x : V)
    [DecidableEq (rootOutFinset T x)] [DecidableEq V]
    (Ysub : Finset (rootInFinset T x)) :
    (Ysub.biUnion (bipartiteNbrs (rootRel T x))).card =
      (rootParents T x (Ysub.image Subtype.val)).card := by
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
    have hTpq : T.Adj p.1 q.1 := by
      simpa [mem_bipartiteNbrs] using hpq
    exact mem_rootParents.mpr ⟨mem_rootOutFinset.mp p.2, q.1,
      Finset.mem_image.mpr ⟨q, hq, rfl⟩, hTpq⟩
  · intro p₁ _ p₂ _ h
    exact Subtype.ext h
  · intro p hp
    obtain ⟨hxp, y, hy, hpy⟩ := mem_rootParents.mp hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨p, mem_rootOutFinset.mpr hxp⟩, Finset.mem_biUnion.mpr
      ⟨q, hq, (mem_bipartiteNbrs _ _ _).mpr hpy⟩, rfl⟩

/-- The Hall deficiency `def(G_x)` of the root bipartite graph from `N⁺(x)` to `N⁻(x)` in a
finite digraph `T`. -/
noncomputable def rootDeficiency (T : Digraph V) (x : V) : ℕ := by
  classical
  exact Finset.hallDeficiency (bipartiteNbrs (rootRel T x))

/-- Subset lower bound for `rootDeficiency`: any `Y ⊆ N⁻(x)` and any superset `A` of its
out-neighbor parents in `N⁺(x)` satisfy `|Y| - |A| ≤ def(G_x)`. -/
theorem le_rootDeficiency_of_finset (T : Digraph V) (x : V) {Y A : Finset V}
    (hY : Y ⊆ rootInFinset T x)
    (hA : ∀ p : V, T.Adj x p → (∃ y ∈ Y, T.Adj p y) → p ∈ A) :
    Y.card - A.card ≤ rootDeficiency T x := by
  classical
  let Ysub : Finset (rootInFinset T x) := Finset.univ.filter fun q ↦ q.1 ∈ Y
  have hYimg : Ysub.image Subtype.val = Y := by
    ext y
    simp only [Ysub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ hq, fun hy ↦ ⟨⟨y, hY hy⟩, hy, rfl⟩⟩
  have hYcard : Ysub.card = Y.card := by
    rw [← hYimg, Finset.card_image_of_injective Ysub Subtype.val_injective]
  have hPsub : rootParents T x Y ⊆ A := by
    intro p hp
    obtain ⟨hxp, h⟩ := mem_rootParents.mp hp
    exact hA p hxp h
  have hUcard : (Ysub.biUnion (bipartiteNbrs (rootRel T x))).card ≤ A.card := by
    rw [card_biUnion_bipartiteNbrs_eq_rootParents, hYimg]
    exact Finset.card_le_card hPsub
  have hdef : Ysub.card -
      (Ysub.biUnion (bipartiteNbrs (rootRel T x))).card ≤ rootDeficiency T x := by
    unfold rootDeficiency
    convert Finset.card_sub_card_biUnion_le_hallDeficiency (bipartiteNbrs (rootRel T x)) Ysub
  omega

/-- Witness extraction for `rootDeficiency`: there is a subset `Y ⊆ N⁻(x)` whose neighborhood
deficiency in `N⁺(x)` equals `def(G_x)`. -/
theorem exists_finset_witness_rootDeficiency (T : Digraph V) (x : V) :
    ∃ Y ⊆ rootInFinset T x, Y.card - (rootParents T x Y).card = rootDeficiency T x := by
  classical
  obtain ⟨Ysub, hYsub⟩ := exists_hallDeficiency_witness (rootRel T x)
  let Y : Finset V := Ysub.image Subtype.val
  have hY : Y ⊆ rootInFinset T x := by
    intro y hy
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    exact q.2
  have hYcard : Y.card = Ysub.card :=
    Finset.card_image_of_injective Ysub Subtype.val_injective
  refine ⟨Y, hY, ?_⟩
  rw [hYcard, ← card_biUnion_bipartiteNbrs_eq_rootParents]
  unfold rootDeficiency
  convert hYsub

/-- Matching upper bound for `rootDeficiency`: any injective matching from a subset
`D ⊆ N⁻(x)` into `N⁺(x)` satisfies `def(G_x) ≤ |N⁻(x)| - |D|`. -/
theorem rootDeficiency_le_card_sdiff_matching (T : Digraph V) (x : V)
    {D : Finset V} (hD : D ⊆ rootInFinset T x) (g : D → V) (hg_inj : Function.Injective g)
    (hg_adj : ∀ q : D, T.Adj x (g q) ∧ T.Adj (g q) q.1) :
    rootDeficiency T x ≤ (rootInFinset T x).card - D.card := by
  classical
  let Dsub : Finset (rootInFinset T x) := Finset.univ.filter fun q ↦ q.1 ∈ D
  have hDimg : Dsub.image Subtype.val = D := by
    ext q
    simp only [Dsub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨z, hz, heq⟩ ↦ heq ▸ hz, fun hq ↦ ⟨⟨q, hD hq⟩, hq, rfl⟩⟩
  have hDcard : Dsub.card = D.card := by
    rw [← hDimg, Finset.card_image_of_injective Dsub Subtype.val_injective]
  let g' : Dsub → rootOutFinset T x := fun z ↦
    let q : D := ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩
    ⟨g q, mem_rootOutFinset.mpr (hg_adj q).1⟩
  have hg'_inj : Function.Injective g' := by
    intro z₁ z₂ h
    have hv : g ⟨z₁.1.1, (Finset.mem_filter.mp z₁.2).2⟩ =
        g ⟨z₂.1.1, (Finset.mem_filter.mp z₂.2).2⟩ := congrArg Subtype.val h
    have hq : (⟨z₁.1.1, (Finset.mem_filter.mp z₁.2).2⟩ : D) =
        ⟨z₂.1.1, (Finset.mem_filter.mp z₂.2).2⟩ := hg_inj hv
    exact Subtype.ext (Subtype.ext (congrArg (fun a : D ↦ a.1) hq))
  have hg'_mem : ∀ z : Dsub, g' z ∈ bipartiteNbrs (rootRel T x) z.1 := by
    intro z
    let q : D := ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩
    exact (mem_bipartiteNbrs (rootRel T x) z.1 (g' z)).mpr (hg_adj q).2
  have hle := Finset.card_le_card_sub_hallDeficiency_of_partialInjective
    (bipartiteNbrs (rootRel T x)) Dsub g' hg'_inj hg'_mem
  have hQcard : Fintype.card (rootInFinset T x) = (rootInFinset T x).card :=
    Fintype.card_coe (rootInFinset T x)
  have hbd : rootDeficiency T x ≤ (rootInFinset T x).card := by
    unfold rootDeficiency
    rw [← hQcard]
    convert Finset.hallDeficiency_le_card (bipartiteNbrs (rootRel T x))
  have hle' : Dsub.card ≤ Fintype.card (rootInFinset T x) - rootDeficiency T x := by
    unfold rootDeficiency
    convert hle
  rw [hQcard, hDcard] at hle'
  omega

/-- The fiber of `q ∈ rootInFinset T x` assigned to parent `u : rootOutFinset T x` under
`f : rootInFinset T x → rootOutFinset T x`. -/
noncomputable def rootFiber {T : Digraph V} {x : V}
    (f : rootInFinset T x → rootOutFinset T x) (u : rootOutFinset T x) :
    Finset (rootInFinset T x) :=
  @Finset.filter (rootInFinset T x) (fun q ↦ f q = u) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `rootFiber`. -/
lemma rootFiber_def {T : Digraph V} {x : V}
    (f : rootInFinset T x → rootOutFinset T x) (u : rootOutFinset T x) :
    rootFiber f u =
      @Finset.filter (rootInFinset T x) (fun q ↦ f q = u) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership in `rootFiber`. -/
@[simp, grind =]
theorem mem_rootFiber {T : Digraph V} {x : V}
    (f : rootInFinset T x → rootOutFinset T x) (u : rootOutFinset T x) (q : rootInFinset T x) :
    q ∈ rootFiber f u ↔ f q = u := by
  classical
  simp [rootFiber]

/-- Capacity-two assignment at a vertex `x`: if every subset `Y ⊆ N⁻(x)` has `|Y| ≤ 2 * |Γ(Y)|`
in `G_x`, there is a map `f : rootInFinset T x → rootOutFinset T x` along `T.Adj` with every
load at most `2`, exactly `rootDeficiency T x` parents of load `2`, and
`|N⁻(x)| - rootDeficiency T x` used parents. -/
theorem exists_capacityTwo_map_at_root (T : Digraph V) (x : V)
    (hHall : ∀ Y ⊆ rootInFinset T x, Y.card ≤ 2 * (rootParents T x Y).card) :
    ∃ f : rootInFinset T x → rootOutFinset T x,
      (∀ q : rootInFinset T x, T.Adj (f q).1 q.1) ∧
      (∀ u : rootOutFinset T x, (rootFiber f u).card ≤ 2) ∧
      (@Finset.filter (rootOutFinset T x) (fun u ↦ (rootFiber f u).card = 2)
        (Classical.decPred _) Finset.univ).card = rootDeficiency T x ∧
      (@Finset.filter (rootOutFinset T x) (fun u ↦ (rootFiber f u).Nonempty)
        (Classical.decPred _) Finset.univ).card =
          (rootInFinset T x).card - rootDeficiency T x := by
  classical
  have hHallSub : ∀ Ysub : Finset (rootInFinset T x),
      Ysub.card ≤ 2 * (Ysub.biUnion (bipartiteNbrs (rootRel T x))).card := by
    intro Ysub
    let Y : Finset V := Ysub.image Subtype.val
    have hY : Y ⊆ rootInFinset T x := by
      intro y hy
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
      exact q.2
    have hYcard : Ysub.card = Y.card :=
      (Finset.card_image_of_injective Ysub Subtype.val_injective).symm
    rw [hYcard, card_biUnion_bipartiteNbrs_eq_rootParents]
    exact hHall Y hY
  obtain ⟨f, hfE, hfload, hf2, hf1⟩ := exists_capacityTwo_map_of_hall (rootRel T x) hHallSub
  refine ⟨f, fun q ↦ hfE q, ?_, ?_, ?_⟩
  · intro u
    have hfib : rootFiber f u = Finset.univ.filter fun q ↦ f q = u := by
      ext q; simp
    rw [hfib]
    exact hfload u
  · have hEq : (@Finset.filter (rootOutFinset T x) (fun u ↦ (rootFiber f u).card = 2)
        (Classical.decPred _) Finset.univ) =
        Finset.univ.filter fun u ↦ (Finset.univ.filter fun q ↦ f q = u).card = 2 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfib : rootFiber f u = Finset.univ.filter fun q ↦ f q = u := by
        ext q; simp
      rw [hfib]
    rw [hEq]
    unfold rootDeficiency
    convert hf2
  · have hEq : (@Finset.filter (rootOutFinset T x) (fun u ↦ (rootFiber f u).Nonempty)
        (Classical.decPred _) Finset.univ) =
        Finset.univ.filter fun u ↦ (Finset.univ.filter fun q ↦ f q = u).Nonempty := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfib : rootFiber f u = Finset.univ.filter fun q ↦ f q = u := by
        ext q; simp
      rw [hfib]
    rw [hEq, ← Fintype.card_coe (rootInFinset T x)]
    unfold rootDeficiency
    convert hf1

end RootBipartite

end Papers.arxiv_2608_06073
