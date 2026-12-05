module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs
public import Papers.arxiv_2609_07949.StarContractionPaths
public import Papers.arxiv_2609_07949.BinMove

/-!
# One-Bin Move Path Transfer and Step Theorem

This module proves unique-path length and edge-use transfer lemmas on `moveTree` and establishes
the concrete and existential one-bin-move reduction steps (`oneBinMove_concrete_spec` and
`exists_oneBinMove_step`) for Case 2 of `thm:ten`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_07949.length_uniquePath_moveTree_lift_lift`,
  `Papers.arxiv_2609_07949.mem_edges_uniquePath_moveTree_lift_lift_iff`,
  `Papers.arxiv_2609_07949.uniquePath_moveTree_moveNewLeaf_lift`,
  `Papers.arxiv_2609_07949.length_uniquePath_moveTree_moveNewLeaf_lift`,
  `Papers.arxiv_2609_07949.mem_edges_uniquePath_moveTree_moveNewLeaf_lift_iff`: unique-path
  length and edge correspondence in `moveTree`.
- `Papers.arxiv_2609_07949.oneBinMove_concrete_spec`,
  `Papers.arxiv_2609_07949.exists_oneBinMove_step`: concrete and existential one-bin-move step
  theorems showing capacity positivity, leaf-binning validity, measure decrease by at least `3`,
  and polymorphic coloring restoration.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:ten-colors` (`fig:one-bin-move`, lines 313--376).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Unique Paths in `moveTree` -/

section MovePaths

universe u

private theorem notMem_uniquePath_support_of_mem_leaves {V : Type*} {T : SimpleGraph V}
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {a x y : V} (ha : a ∈ T.leaves)
    (hxa : x ≠ a) (hya : y ≠ a) : a ∉ (hT.uniquePath x y).support := by
  intro ha_mem
  have happ := hT.uniquePath_append_of_mem_support ha_mem
  set p₁ := hT.uniquePath x a
  set p₂ := hT.uniquePath a y
  obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp ha
  have hadj₁ : T.Adj a p₁.penultimate := (p₁.adj_penultimate (Walk.not_nil_of_ne hxa)).symm
  have hadj₂ : T.Adj a p₂.snd := p₂.adj_snd (Walk.not_nil_of_ne hya.symm)
  have heq : p₁.penultimate = p₂.snd := (huniq _ hadj₁).trans (huniq _ hadj₂).symm
  have hpath : (p₁.append p₂).IsPath := happ ▸ hT.uniquePath_isPath x y
  have h1 : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
  have h2 : p₂.snd ∈ p₂.support := p₂.getVert_mem_support 1
  rw [heq] at h1
  exact (hpath.ne_of_mem_support_of_append hadj₂.ne.symm h1 h2) rfl

private theorem not_adj_of_mem_leaves_ne {V : Type*} {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] {a v x : V} (ha : a ∈ T.leaves) (hav : T.Adj a v) (hx : x ≠ v) :
    ¬T.Adj a x := fun hax ↦ by
  obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp ha
  exact hx ((huniq x hax).trans (huniq v hav).symm)

private def moveVal {V : Type u} {a : V} {delA : Bool} (z : MoveVertex V a delA) : Option V := z.1

private theorem moveVal_injective {V : Type u} {a : V} {delA : Bool} :
    Function.Injective (moveVal (V := V) (a := a) (delA := delA)) :=
  fun _ _ h ↦ Subtype.ext h

private def induceMoveTreeHom {V : Type u} (T : SimpleGraph V) (a w : V) (delA : Bool) :
    T.induce {z : V | z ≠ a ∨ delA = false} →g moveTree T a w delA where
  toFun z := moveLift a delA z.2
  map_rel' h := (moveTree_adj_moveLift_moveLift T a w delA _ _).mpr h

private theorem induceMoveTreeHom_injective {V : Type u} (T : SimpleGraph V) (a w : V)
    (delA : Bool) : Function.Injective (induceMoveTreeHom T a w delA) := fun z₁ z₂ h ↦ by
  have hv := congrArg Subtype.val h
  dsimp [induceMoveTreeHom] at hv
  rw [moveLift_val, moveLift_val] at hv
  exact Subtype.ext (Option.some.inj hv)

private theorem uniquePath_moveTree_lift_lift_spec {V : Type u} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {a w : V} {delA : Bool}
    (hdel : delA = true → a ∈ T.leaves ∧ w ≠ a) {x y : V}
    (hx : x ≠ a ∨ delA = false) (hy : y ≠ a ∨ delA = false) :
    let hT' := isTree_moveTree hT hdel
    let q := hT'.uniquePath (moveLift a delA hx) (moveLift a delA hy)
    q.length = (hT.uniquePath x y).length ∧
      q.edges.map (Sym2.map moveVal) = (hT.uniquePath x y).edges.map (Sym2.map Option.some) ∧
      moveNewLeaf V a delA ∉ q.support := by
  let S : Set V := {z : V | z ≠ a ∨ delA = false}
  have hsupp : ∀ z ∈ (hT.uniquePath x y).support, z ∈ S := fun z hz ↦
    if hdb : delA = true then
      Or.inl fun hza ↦ notMem_uniquePath_support_of_mem_leaves hT (hdel hdb).1
        (hx.resolve_right (by simp [hdb])) (hy.resolve_right (by simp [hdb])) (hza ▸ hz)
    else Or.inr (Bool.eq_false_iff.mpr hdb)
  let p_ind := (hT.uniquePath x y).induce S hsupp
  have hx₀ : induceMoveTreeHom T a w delA ⟨x, hsupp x (Walk.start_mem_support _)⟩ =
      moveLift a delA hx := Subtype.ext (by simp [induceMoveTreeHom])
  have hy₀ : induceMoveTreeHom T a w delA ⟨y, hsupp y (Walk.end_mem_support _)⟩ =
      moveLift a delA hy := Subtype.ext (by simp [induceMoveTreeHom])
  let q₀ : (moveTree T a w delA).Walk (moveLift a delA hx) (moveLift a delA hy) :=
    (p_ind.map (induceMoveTreeHom T a w delA)).copy hx₀ hy₀
  have hp_map : p_ind.map (Embedding.induce S).toHom = hT.uniquePath x y :=
    Walk.map_induce (hT.uniquePath x y) hsupp
  have hp_nd : p_ind.support.Nodup := by
    have hnd : (p_ind.map (Embedding.induce S).toHom).support.Nodup :=
      (congrArg Walk.support hp_map) ▸ (hT.uniquePath_isPath x y).support_nodup
    rw [Walk.support_map] at hnd; exact List.Nodup.of_map _ hnd
  have hq₀_path : q₀.IsPath := by
    rw [Walk.isPath_def]; dsimp only [q₀]; rw [Walk.support_copy, Walk.support_map]
    exact hp_nd.map (induceMoveTreeHom_injective T a w delA)
  have huniq : (isTree_moveTree hT hdel).uniquePath (moveLift a delA hx) (moveLift a delA hy) =
      q₀ := ((isTree_moveTree hT hdel).uniquePath_eq_of_isPath hq₀_path).symm
  dsimp only; rw [huniq]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [q₀]
    exact (Walk.length_copy _ _ _).trans ((Walk.length_map _ _).trans
      ((Walk.length_map _ _).symm.trans (congrArg Walk.length hp_map)))
  · dsimp only [q₀]
    have h1 : (p_ind.map (induceMoveTreeHom T a w delA)).edges.map (Sym2.map moveVal) =
        (p_ind.edges.map (Sym2.map (Embedding.induce (G := T) S).toHom)).map
          (Sym2.map Option.some) := by
      rw [Walk.edges_map, List.map_map, List.map_map]
      exact List.map_congr_left fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          dsimp [Function.comp_def, moveVal, induceMoveTreeHom]
          rw [moveLift_val, moveLift_val]
    have h2 : (p_ind.map (Embedding.induce (G := T) S).toHom).edges.map (Sym2.map Option.some) =
        (hT.uniquePath x y).edges.map (Sym2.map Option.some) :=
      congrArg (fun (w : T.Walk x y) ↦ w.edges.map (Sym2.map Option.some)) hp_map
    rw [Walk.edges_copy, h1]
    exact (congrArg (List.map (Sym2.map Option.some))
      (Walk.edges_map (Embedding.induce (G := T) S).toHom p_ind).symm).trans h2
  · dsimp only [q₀]
    rw [Walk.support_copy, Walk.support_map, List.mem_map]
    rintro ⟨z, _, hz⟩; exact moveLift_ne_moveNewLeaf a delA z.2 hz

theorem length_uniquePath_moveTree_lift_lift {V : Type u} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {a w : V} {delA : Bool}
    (hdel : delA = true → a ∈ T.leaves ∧ w ≠ a) {x y : V}
    (hx : x ≠ a ∨ delA = false) (hy : y ≠ a ∨ delA = false) :
    ((isTree_moveTree hT hdel).uniquePath (moveLift a delA hx)
      (moveLift a delA hy)).length = (hT.uniquePath x y).length :=
  (uniquePath_moveTree_lift_lift_spec hT hdel hx hy).1

theorem mem_edges_uniquePath_moveTree_lift_lift_iff {V : Type u} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {a w : V} {delA : Bool}
    (hdel : delA = true → a ∈ T.leaves ∧ w ≠ a) {x y x₁ x₂ : V}
    (hx : x ≠ a ∨ delA = false) (hy : y ≠ a ∨ delA = false)
    (hx₁ : x₁ ≠ a ∨ delA = false) (hx₂ : x₂ ≠ a ∨ delA = false) :
    s(moveLift a delA hx₁, moveLift a delA hx₂) ∈
        ((isTree_moveTree hT hdel).uniquePath (moveLift a delA hx) (moveLift a delA hy)).edges ↔
      s(x₁, x₂) ∈ (hT.uniquePath x y).edges := by
  have hedges := (uniquePath_moveTree_lift_lift_spec hT hdel hx hy).2.1
  have hinj₁ := Sym2.map.injective (moveVal_injective (V := V) (a := a) (delA := delA))
  have hinj₂ := Sym2.map.injective (Option.some_injective (α := V))
  have hmv : ∀ {z : V} (hz : z ≠ a ∨ delA = false), moveVal (moveLift a delA hz) = some z :=
    fun hz ↦ moveLift_val a delA hz
  rw [← List.mem_map_of_injective hinj₁, hedges, Sym2.map_mk, hmv hx₁, hmv hx₂,
    ← Sym2.map_mk Option.some x₁ x₂, List.mem_map_of_injective hinj₂]

theorem uniquePath_moveTree_moveNewLeaf_lift {V : Type u} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {a w : V} {delA : Bool}
    (hdel : delA = true → a ∈ T.leaves ∧ w ≠ a) (hwa : w ≠ a) {y : V}
    (hy : y ≠ a ∨ delA = false) :
    let hT' := isTree_moveTree hT hdel
    let hadj_nw : (moveTree T a w delA).Adj (moveNewLeaf V a delA)
        (moveLift a delA (Or.inl hwa)) :=
      (moveTree_adj_moveNewLeaf_moveLift T a w delA (Or.inl hwa)).mpr rfl
    hT'.uniquePath (moveNewLeaf V a delA) (moveLift a delA hy) =
      Walk.cons hadj_nw (hT'.uniquePath (moveLift a delA (Or.inl hwa)) (moveLift a delA hy)) := by
  set hT' := isTree_moveTree hT hdel
  have hadj_nw : (moveTree T a w delA).Adj (moveNewLeaf V a delA)
      (moveLift a delA (Or.inl hwa)) :=
    (moveTree_adj_moveNewLeaf_moveLift T a w delA (Or.inl hwa)).mpr rfl
  have hnot := (uniquePath_moveTree_lift_lift_spec hT hdel (Or.inl hwa) hy).2.2
  exact (hT'.uniquePath_eq_of_isPath
    ((Walk.cons_isPath_iff hadj_nw _).mpr ⟨hT'.uniquePath_isPath _ _, hnot⟩)).symm

theorem length_uniquePath_moveTree_moveNewLeaf_lift {V : Type u} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {a w : V} {delA : Bool}
    (hdel : delA = true → a ∈ T.leaves ∧ w ≠ a) (hwa : w ≠ a) {y : V}
    (hy : y ≠ a ∨ delA = false) :
    ((isTree_moveTree hT hdel).uniquePath (moveNewLeaf V a delA)
      (moveLift a delA hy)).length = 1 + (hT.uniquePath w y).length := by
  rw [uniquePath_moveTree_moveNewLeaf_lift hT hdel hwa hy, Walk.length_cons,
    length_uniquePath_moveTree_lift_lift hT hdel (Or.inl hwa) hy, add_comm]

theorem mem_edges_uniquePath_moveTree_moveNewLeaf_lift_iff {V : Type u} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {a w : V} {delA : Bool}
    (hdel : delA = true → a ∈ T.leaves ∧ w ≠ a) (hwa : w ≠ a) {y x₁ x₂ : V}
    (hy : y ≠ a ∨ delA = false) (hx₁ : x₁ ≠ a ∨ delA = false) (hx₂ : x₂ ≠ a ∨ delA = false) :
    s(moveLift a delA hx₁, moveLift a delA hx₂) ∈
        ((isTree_moveTree hT hdel).uniquePath (moveNewLeaf V a delA)
          (moveLift a delA hy)).edges ↔
      s(x₁, x₂) ∈ (hT.uniquePath w y).edges := by
  rw [uniquePath_moveTree_moveNewLeaf_lift hT hdel hwa hy, Walk.edges_cons, List.mem_cons]
  constructor
  · rintro (heq | hmem)
    · exfalso; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact moveLift_ne_moveNewLeaf a delA hx₁ h1
      · exact moveLift_ne_moveNewLeaf a delA hx₂ h2
    · exact (mem_edges_uniquePath_moveTree_lift_lift_iff hT hdel (Or.inl hwa) hy hx₁ hx₂).mp hmem
  · exact fun hmem ↦ Or.inr
      ((mem_edges_uniquePath_moveTree_lift_lift_iff hT hdel (Or.inl hwa) hy hx₁ hx₂).mpr hmem)

end MovePaths

/-! ### 2. Edge-Use Transfer, Length Transfer, and One-Bin-Move Step Theorems -/

section OneBinMoveStep

universe u v

private theorem uniquePath_crossing_avw {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v w a y : V}
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    (ha : a ∈ T.starLeaves v w) (hy : y ∉ T.starLeaves v w) (hyv : y ≠ v) :
    (hT.uniquePath a y).length = 2 + (hT.uniquePath w y).length ∧
      (hT.uniquePath a y).edges = s(a, v) :: s(v, w) :: (hT.uniquePath w y).edges := by
  have hav : T.Adj a v := ((T.mem_starLeaves_iff).mp ha).2.symm
  have hya : y ≠ a := fun h ↦ hy (h ▸ ha)
  have hvy_not_a : a ∉ (hT.uniquePath v y).support :=
    notMem_uniquePath_support_of_mem_leaves hT (hleaves a ha) hav.ne.symm hya
  have hp_vy : hT.uniquePath v y = Walk.cons hadj (hT.uniquePath w y) := by
    cases hq : hT.uniquePath v y with
    | nil => exact (hyv.symm rfl).elim
    | @cons _ z _ hvz rest =>
      have hz_eq : z = w := by
        by_contra hzw
        have hz_star : z ∈ T.starLeaves v w := (T.mem_starLeaves_iff).mpr ⟨hzw, hvz⟩
        cases rest with
        | nil => exact hy hz_star
        | @cons _ u _ hzu rest' =>
          have hpath := hT.uniquePath_isPath v y
          rw [hq, Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons,
            List.nodup_cons] at hpath
          exact not_adj_of_mem_leaves_ne (hleaves z hz_star) hvz.symm
            (fun hvu ↦ hpath.1 (List.mem_cons_of_mem _ (hvu ▸ rest'.start_mem_support))) hzu
      subst hz_eq
      have hpath := hT.uniquePath_isPath v y; rw [hq] at hpath
      rw [hT.uniquePath_eq_of_isPath hpath.of_cons]
  have hp_ay : hT.uniquePath a y = Walk.cons hav (hT.uniquePath v y) :=
    (hT.uniquePath_eq_of_isPath
      ((Walk.cons_isPath_iff hav _).mpr ⟨hT.uniquePath_isPath v y, hvy_not_a⟩)).symm
  rw [hp_ay, hp_vy, Walk.length_cons, Walk.length_cons, Walk.edges_cons, Walk.edges_cons]
  exact ⟨by omega, rfl⟩

private theorem uniquePath_local_wy {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v w y : V}
    (hadj : T.Adj v w) (hy : y ∈ T.starLeaves v w) :
    (hT.uniquePath w y).length = 2 ∧ (hT.uniquePath w y).edges = [s(w, v), s(v, y)] := by
  obtain ⟨hyw, hvy⟩ := (T.mem_starLeaves_iff).mp hy
  let q : T.Walk w y := Walk.cons hadj.symm (Walk.cons hvy Walk.nil)
  have hq : q.IsPath := by rw [Walk.isPath_def]; simp [q, hadj.ne.symm, hvy.ne, hyw.symm]
  rw [← hT.uniquePath_eq_of_isPath hq]; exact ⟨rfl, rfl⟩

private theorem partition_P_by_B {ι : Type*} [DecidableEq ι] (P B C : Finset ι) (hBP : B ⊆ P) :
    Disjoint (P \ B) (B ∩ C) ∧ Disjoint ((P \ B) ∪ (B ∩ C)) (B \ C) ∧
      P = ((P \ B) ∪ (B ∩ C)) ∪ (B \ C) := by
  refine ⟨Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1,
    Finset.disjoint_left.mpr fun p h1 h2 ↦ (Finset.mem_union.mp h1).elim
      (fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h2).1)
      (fun h ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h).2), ?_⟩
  ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  exact ⟨fun hp ↦ if hpB : p ∈ B then
      if hpC : p ∈ C then Or.inl (Or.inr ⟨hpB, hpC⟩) else Or.inr ⟨hpB, hpC⟩
    else Or.inl (Or.inl ⟨hp, hpB⟩),
    by rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> first | exact hp | exact hBP hp⟩

private theorem move_notMem_B_spec {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {a w : V} {delA : Bool}
    (hdel_tree : delA = true → a ∈ T.leaves ∧ w ≠ a) {P : Finset ι} [DecidableEq ι]
    {s t : ι → V} {B : Finset ι} (hdel_eq : delA = true → pathsEndingAt P s t a = B)
    {p : ι} (hpP : p ∈ P) (hpB : p ∉ B) :
    ((isTree_moveTree hT hdel_tree).uniquePath (moveSrc a delA B s p)
      (moveDst a delA B t p)).length = (hT.uniquePath (s p) (t p)).length ∧
    ∀ {x₁ x₂ : V} (hx₁ : x₁ ≠ a ∨ delA = false) (hx₂ : x₂ ≠ a ∨ delA = false),
      usesEdge (isTree_moveTree hT hdel_tree) (moveSrc a delA B s) (moveDst a delA B t) p
          s(moveLift a delA hx₁, moveLift a delA hx₂) ↔
        usesEdge hT s t p s(x₁, x₂) := by
  have hend : ∀ {x : V}, (x = a → p ∈ pathsEndingAt P s t a) →
      ∃ (hx : x ≠ a ∨ delA = false), moveEnd a delA B p x = moveLift a delA hx := fun {x} hx ↦ by
    by_cases hxa : x = a
    · have hdel_f : delA = false := Bool.eq_false_iff.mpr fun hdb ↦ hpB ((hdel_eq hdb) ▸ hx hxa)
      exact ⟨Or.inr hdel_f, by rw [hxa, moveEnd_of_notMem_false a B hpB hdel_f]⟩
    · exact ⟨Or.inl hxa, moveEnd_of_ne a delA B p hxa⟩
  obtain ⟨hsl, hseq⟩ := hend fun h ↦ mem_pathsEndingAt_iff.mpr ⟨hpP, Or.inl h⟩
  obtain ⟨htl, hteq⟩ := hend fun h ↦ mem_pathsEndingAt_iff.mpr ⟨hpP, Or.inr h⟩
  refine ⟨?_, fun hx₁ hx₂ ↦ ?_⟩
  · rw [moveSrc_apply, moveDst_apply, hseq, hteq]
    exact length_uniquePath_moveTree_lift_lift hT hdel_tree hsl htl
  · rw [usesEdge_iff, usesEdge_iff, moveSrc_apply, moveDst_apply, hseq, hteq]
    exact mem_edges_uniquePath_moveTree_lift_lift_iff hT hdel_tree hsl htl hx₁ hx₂

private theorem move_from_a_cross_or_loc {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v w a y : V} {delA : Bool}
    (hdel : delA = true → a ∈ T.leaves ∧ w ≠ a) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves) (ha : a ∈ T.starLeaves v w)
    (hyv : y ≠ v) (hya : y ≠ a) :
    let hT' := isTree_moveTree hT hdel
    let moveV := moveLift a delA (Or.inl ((T.mem_starLeaves_iff.mp ha).2.ne))
    let moveW := moveLift a delA (Or.inl (T.mem_starLeaves_iff.mp ha).1.symm)
    let newY := moveLift a delA (Or.inl hya)
    (y ∉ T.starLeaves v w →
      (hT'.uniquePath (moveNewLeaf V a delA) newY).length + 1 = (hT.uniquePath a y).length ∧
      s(v, w) ∈ (hT.uniquePath a y).edges ∧
      s(moveV, moveW) ∉ (hT'.uniquePath (moveNewLeaf V a delA) newY).edges) ∧
    (y ∈ T.starLeaves v w →
      (hT'.uniquePath (moveNewLeaf V a delA) newY).length = (hT.uniquePath a y).length + 1 ∧
      s(v, w) ∉ (hT.uniquePath a y).edges ∧
      s(moveV, moveW) ∈ (hT'.uniquePath (moveNewLeaf V a delA) newY).edges) ∧
    ∀ {x₁ x₂ : V} (hx₁ : x₁ ≠ a ∨ delA = false) (hx₂ : x₂ ≠ a ∨ delA = false),
      x₁ ≠ a → x₂ ≠ a → s(x₁, x₂) ≠ s(v, w) →
      (s(moveLift a delA hx₁, moveLift a delA hx₂) ∈
          (hT'.uniquePath (moveNewLeaf V a delA) newY).edges ↔
        s(x₁, x₂) ∈ (hT.uniquePath a y).edges) := by
  have haw : a ≠ w := (T.mem_starLeaves_iff.mp ha).1
  have hlen' := length_uniquePath_moveTree_moveNewLeaf_lift hT hdel haw.symm (Or.inl hya)
  refine ⟨fun hy_ns ↦ ?_, fun hy_s ↦ ?_, fun {x₁ x₂} hx₁ hx₂ h1a h2a hne_vw ↦ ?_⟩
  · obtain ⟨hlen, hedges⟩ := uniquePath_crossing_avw hT hadj hleaves ha hy_ns hyv
    refine ⟨by omega, by simp [hedges], ?_⟩
    rw [mem_edges_uniquePath_moveTree_moveNewLeaf_lift_iff hT hdel haw.symm (Or.inl hya)]
    have hnd := Walk.edges_nodup_of_support_nodup (hT.uniquePath_isPath a y).support_nodup
    rw [hedges, List.nodup_cons, List.nodup_cons] at hnd; exact hnd.2.1
  · obtain ⟨hlen_wy, hedges_wy⟩ := uniquePath_local_wy hT hadj hy_s
    have hedges_ay : (hT.uniquePath a y).edges = [s(a, v), s(v, y)] :=
      hT.uniquePath_local_edges ha hy_s hya.symm
    have hlen_ay : (hT.uniquePath a y).length = 2 := by rw [← Walk.length_edges, hedges_ay]; rfl
    refine ⟨by omega, ?_, ?_⟩
    · rw [hedges_ay]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Sym2.eq_iff]
      refine ⟨⟨fun h ↦ hadj.ne h.2.symm, fun h ↦ haw h.2.symm⟩,
        ⟨fun h ↦ ((T.mem_starLeaves_iff).mp hy_s).1 h.2.symm, fun h ↦ hadj.ne h.2.symm⟩⟩
    · rw [mem_edges_uniquePath_moveTree_moveNewLeaf_lift_iff hT hdel haw.symm (Or.inl hya),
        hedges_wy]; simp [Sym2.eq_swap]
  · have hne_av : s(x₁, x₂) ≠ s(a, v) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
    rw [mem_edges_uniquePath_moveTree_moveNewLeaf_lift_iff hT hdel haw.symm (Or.inl hya)]
    by_cases hy_s : y ∈ T.starLeaves v w
    · obtain ⟨_, hedges_wy⟩ := uniquePath_local_wy hT hadj hy_s
      have hedges_ay := hT.uniquePath_local_edges ha hy_s hya.symm
      have hne_wv : s(x₁, x₂) ≠ s(w, v) := fun heq ↦ hne_vw (heq.trans Sym2.eq_swap)
      rw [hedges_wy, hedges_ay]; simp [hne_av, hne_wv]
    · obtain ⟨_, hedges⟩ := uniquePath_crossing_avw hT hadj hleaves ha hy_s hyv
      rw [hedges, List.mem_cons, List.mem_cons]; simp [hne_av, hne_vw]

private theorem move_mem_B_spec {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v w a : V} {delA : Bool}
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    (ha : a ∈ T.starLeaves v w) (hv : v ∈ T.internalNodes)
    (hdel_tree : delA = true → a ∈ T.leaves ∧ w ≠ a) {P : Finset ι} [DecidableEq ι]
    {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)} {B : Finset ι} (hB : B ∈ (bins a).parts)
    {p : ι} (hpB : p ∈ B) :
    let hT' := isTree_moveTree hT hdel_tree
    let moveV := moveLift a delA (Or.inl ((T.mem_starLeaves_iff.mp ha).2.ne))
    let moveW := moveLift a delA (Or.inl (T.mem_starLeaves_iff.mp ha).1.symm)
    (p ∈ crossingPaths T v w P s t →
      (hT'.uniquePath (moveSrc a delA B s p) (moveDst a delA B t p)).length + 1 =
        (hT.uniquePath (s p) (t p)).length ∧
      usesEdge hT s t p s(v, w) ∧
      ¬usesEdge hT' (moveSrc a delA B s) (moveDst a delA B t) p s(moveV, moveW)) ∧
    (p ∉ crossingPaths T v w P s t →
      (hT'.uniquePath (moveSrc a delA B s p) (moveDst a delA B t p)).length =
        (hT.uniquePath (s p) (t p)).length + 1 ∧
      ¬usesEdge hT s t p s(v, w) ∧
      usesEdge hT' (moveSrc a delA B s) (moveDst a delA B t) p s(moveV, moveW)) ∧
    ∀ {x₁ x₂ : V} (hx₁ : x₁ ≠ a ∨ delA = false) (hx₂ : x₂ ≠ a ∨ delA = false),
      x₁ ≠ a → x₂ ≠ a → s(x₁, x₂) ≠ s(v, w) →
      (usesEdge hT' (moveSrc a delA B s) (moveDst a delA B t) p
          s(moveLift a delA hx₁, moveLift a delA hx₂) ↔
        usesEdge hT s t p s(x₁, x₂)) := by
  obtain ⟨hpP, hsa | hta⟩ := mem_pathsEndingAt_iff.mp ((bins a).subset hB hpB)
  · obtain ⟨_, ht_leaf, hst_ne⟩ := isLeafPathSystem_iff.mp hP p hpP
    have hta : t p ≠ a := fun h ↦ hst_ne (hsa.trans h.symm)
    have htv : t p ≠ v := fun h ↦ (mem_internalNodes_iff.mp hv) (mem_leaves_iff.mp (h ▸ ht_leaf))
    have hs' : moveSrc a delA B s p = moveNewLeaf V a delA := by
      rw [moveSrc_apply, hsa, moveEnd_of_mem a delA B hpB]
    have ht' : moveDst a delA B t p = moveLift a delA (Or.inl hta) := by
      rw [moveDst_apply, moveEnd_of_ne a delA B p hta]
    obtain ⟨hc, hl, ho⟩ := move_from_a_cross_or_loc hT hdel_tree hadj hleaves ha htv hta
    refine ⟨fun hpc ↦ ?_, fun hpnc ↦ ?_, fun hx₁ hx₂ h1a h2a hvw_ne ↦ ?_⟩
    · have ht_ns : t p ∉ T.starLeaves v w :=
        (mem_crossingPaths_iff.mp hpc).2.elim (fun ⟨_, h⟩ ↦ h) fun ⟨h, _⟩ ↦ (h (hsa ▸ ha)).elim
      obtain ⟨h1, h2, h3⟩ := hc ht_ns
      exact ⟨by rw [hs', ht', hsa]; exact h1, by rw [usesEdge_iff, hsa]; exact h2,
        by rw [usesEdge_iff, hs', ht']; exact h3⟩
    · have ht_s : t p ∈ T.starLeaves v w :=
        by_contra fun hnt ↦ hpnc (mem_crossingPaths_iff.mpr ⟨hpP, Or.inl ⟨hsa ▸ ha, hnt⟩⟩)
      obtain ⟨h1, h2, h3⟩ := hl ht_s
      exact ⟨by rw [hs', ht', hsa]; exact h1, by rw [usesEdge_iff, hsa]; exact h2,
        by rw [usesEdge_iff, hs', ht']; exact h3⟩
    · rw [usesEdge_iff, usesEdge_iff, hs', ht', hsa]; exact ho hx₁ hx₂ h1a h2a hvw_ne
  · obtain ⟨hs_leaf, _, hst_ne⟩ := isLeafPathSystem_iff.mp hP p hpP
    have hsa : s p ≠ a := fun h ↦ hst_ne (h.trans hta.symm)
    have hsv : s p ≠ v := fun h ↦ (mem_internalNodes_iff.mp hv) (mem_leaves_iff.mp (h ▸ hs_leaf))
    have hs' : moveSrc a delA B s p = moveLift a delA (Or.inl hsa) := by
      rw [moveSrc_apply, moveEnd_of_ne a delA B p hsa]
    have ht' : moveDst a delA B t p = moveNewLeaf V a delA := by
      rw [moveDst_apply, hta, moveEnd_of_mem a delA B hpB]
    obtain ⟨hc, hl, ho⟩ := move_from_a_cross_or_loc hT hdel_tree hadj hleaves ha hsv hsa
    refine ⟨fun hpc ↦ ?_, fun hpnc ↦ ?_, fun hx₁ hx₂ h1a h2a hvw_ne ↦ ?_⟩
    · have hs_ns : s p ∉ T.starLeaves v w :=
        (mem_crossingPaths_iff.mp hpc).2.elim (fun ⟨_, h⟩ ↦ (h (hta ▸ ha)).elim) fun ⟨h, _⟩ ↦ h
      obtain ⟨h1, h2, h3⟩ := hc hs_ns
      refine ⟨?_, by rw [← usesEdge_symm_endpoints, usesEdge_iff, hta]; exact h2,
        by rw [← usesEdge_symm_endpoints, usesEdge_iff, hs', ht']; exact h3⟩
      rw [← Walk.length_reverse, (isTree_moveTree hT hdel_tree).uniquePath_reverse,
        ← Walk.length_reverse (hT.uniquePath _ _), hT.uniquePath_reverse, hs', ht', hta]
      exact h1
    · have hs_s : s p ∈ T.starLeaves v w :=
        by_contra fun hns ↦ hpnc (mem_crossingPaths_iff.mpr ⟨hpP, Or.inr ⟨hns, hta ▸ ha⟩⟩)
      obtain ⟨h1, h2, h3⟩ := hl hs_s
      refine ⟨?_, by rw [← usesEdge_symm_endpoints, usesEdge_iff, hta]; exact h2,
        by rw [← usesEdge_symm_endpoints, usesEdge_iff, hs', ht']; exact h3⟩
      rw [← Walk.length_reverse, (isTree_moveTree hT hdel_tree).uniquePath_reverse,
        ← Walk.length_reverse (hT.uniquePath _ _), hT.uniquePath_reverse, hs', ht', hta]
      exact h1
    · rw [← usesEdge_symm_endpoints, ← usesEdge_symm_endpoints (s := s), usesEdge_iff,
        usesEdge_iff, hs', ht', hta]
      exact ho hx₁ hx₂ h1a h2a hvw_ne

private theorem move_usesEdge_other_iff {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v w a : V} {delA : Bool}
    (hadj : T.Adj v w) (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    (ha : a ∈ T.starLeaves v w) (hv : v ∈ T.internalNodes)
    (hdel_tree : delA = true → a ∈ T.leaves ∧ w ≠ a) {P : Finset ι} [DecidableEq ι]
    {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)} {B : Finset ι} (hB : B ∈ (bins a).parts)
    (hdel_eq : delA = true → pathsEndingAt P s t a = B) {p : ι} (hpP : p ∈ P)
    {x₁ x₂ : V} (hx₁ : x₁ ≠ a ∨ delA = false) (hx₂ : x₂ ≠ a ∨ delA = false)
    (h1a : x₁ ≠ a) (h2a : x₂ ≠ a) (hvw_ne : s(x₁, x₂) ≠ s(v, w)) :
    usesEdge (isTree_moveTree hT hdel_tree) (moveSrc a delA B s) (moveDst a delA B t) p
        s(moveLift a delA hx₁, moveLift a delA hx₂) ↔ usesEdge hT s t p s(x₁, x₂) := by
  by_cases hpB : p ∈ B
  · exact (move_mem_B_spec hT hadj hleaves ha hv hdel_tree hP hB hpB).2.2
      hx₁ hx₂ h1a h2a hvw_ne
  · exact (move_notMem_B_spec hT hdel_tree hdel_eq hpP hpB).2 hx₁ hx₂

/-- Concrete one-bin-move step (`fig:one-bin-move`) on `moveTree T a w delA` with explicit
moved capacities `moveCap`, endpoints `moveSrc`/`moveDst`, and bins `moveBins`. -/
theorem oneBinMove_concrete_spec {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {v w : V} (hv : v ∈ T.internalNodes) (hw : w ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {u : Sym2 V → ℕ} (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e) (hu_vw : 2 ≤ u s(v, w))
    {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)}
    (hbins : IsValidLeafBinning T hT u P s t bins)
    {a : V} (ha : a ∈ T.starLeaves v w) {B : Finset ι} (hB : B ∈ (bins a).parts)
    (hB5 : 5 ≤ (B ∩ crossingPaths T v w P s t).card) :
    let delA := decide (u s(a, v) = 1)
    let hdel_tree : delA = true → a ∈ T.leaves ∧ w ≠ a :=
      fun _ ↦ ⟨hleaves a ha, (T.mem_starLeaves_iff.mp ha).1.symm⟩
    let hdel_eq : delA = true → pathsEndingAt P s t a = B :=
      delA_true_imp_pathsEndingAt_eq (hleaves a ha) ((T.mem_starLeaves_iff.mp ha).2.symm)
        (isValidLeafBinning_iff.mp hbins).2.1 hB
    let T' := moveTree T a w delA
    let hT' := isTree_moveTree hT hdel_tree
    let u' := moveCap a v w delA u
    let s' := moveSrc a delA B s
    let t' := moveDst a delA B t
    let bins' := moveBins bins hB hdel_eq
    (∀ e ∈ T'.edgeSet, 1 ≤ u' e) ∧
    IsLeafPathSystem T' P s' t' ∧
    IsValidLeafBinning T' hT' u' P s' t' bins' ∧
    tenColorMeasure hT' P s' t' + 3 ≤ tenColorMeasure hT P s t ∧
    ∀ {α : Type*} (col : ι → α),
      RespectsLeafBins T' bins' col →
      IsValidPathColoring T' hT' u' P s' t' col →
      RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u P s t col := by
  obtain ⟨haw, hva⟩ := (T.mem_starLeaves_iff).mp ha
  have hav : T.Adj a v := hva.symm
  have ha_leaf : a ∈ T.leaves := hleaves a ha
  obtain ⟨hbins_six, hbins_cap, hbins_int⟩ := isValidLeafBinning_iff.mp hbins
  set delA : Bool := decide (u s(a, v) = 1)
  have hdel_eq : delA = true → pathsEndingAt P s t a = B :=
    delA_true_imp_pathsEndingAt_eq ha_leaf hav hbins_cap hB
  have hdel_tree : delA = true → a ∈ T.leaves ∧ w ≠ a := fun _ ↦ ⟨ha_leaf, haw.symm⟩
  let T' : SimpleGraph (MoveVertex V a delA) := moveTree T a w delA
  have hT' : T'.IsTree := isTree_moveTree hT hdel_tree
  let u' : Sym2 (MoveVertex V a delA) → ℕ := moveCap a v w delA u
  let s' : ι → MoveVertex V a delA := moveSrc a delA B s
  let t' : ι → MoveVertex V a delA := moveDst a delA B t
  let bins' : ∀ z : MoveVertex V a delA, Finpartition (pathsEndingAt P s' t' z) :=
    moveBins bins hB hdel_eq
  let moveV : MoveVertex V a delA := moveLift a delA (Or.inl hav.ne.symm)
  let moveW : MoveVertex V a delA := moveLift a delA (Or.inl haw.symm)
  have hB_sub_P : B ⊆ P := fun p hp ↦ (mem_pathsEndingAt_iff.mp ((bins a).subset hB hp)).1
  have hleaf_ne_v : ∀ x ∈ T.leaves, x ≠ v := fun x hx hxv ↦
    (mem_internalNodes_iff.mp hv) (mem_leaves_iff.mp (hxv ▸ hx))
  have hleaf_ne_w : ∀ x ∈ T.leaves, x ≠ w := fun x hx hxw ↦
    (mem_internalNodes_iff.mp hw) (mem_leaves_iff.mp (hxw ▸ hx))
  have hB_loc_card : (B \ crossingPaths T v w P s t).card ≤ 1 := by
    have h1 := Finset.card_sdiff_add_card_inter B (crossingPaths T v w P s t)
    have h2 := hbins_six a ha_leaf B hB; omega
  obtain ⟨hdisj_B, hdisj_B', hP_part⟩ := partition_P_by_B P B (crossingPaths T v w P s t) hB_sub_P
  have hu' : ∀ e ∈ T'.edgeSet, 1 ≤ u' e := fun e he ↦ by
    induction e using Sym2.ind with
    | _ z₁ z₂ =>
      have hadj_z := T'.mem_edgeSet.mp he
      rcases moveVertex_eq_or_eq z₁ with rfl | ⟨x, hx, rfl⟩
      · exact (moveCap_moveNewLeaf_left a v w delA u z₂).ge
      rcases moveVertex_eq_or_eq z₂ with rfl | ⟨y, hy, rfl⟩
      · exact (moveCap_moveNewLeaf_right a v w delA u _).ge
      dsimp only [T'] at hadj_z; rw [moveTree_adj_moveLift_moveLift] at hadj_z
      dsimp only [u']
      have hmk : ∀ {c d p q : V} {hc : c ≠ a ∨ delA = false} {hd : d ≠ a ∨ delA = false}
          {hp : p ≠ a ∨ delA = false} {hq : q ≠ a ∨ delA = false},
          s(c, d) = s(p, q) →
          s(moveLift a delA hc, moveLift a delA hd) =
            s(moveLift a delA hp, moveLift a delA hq) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact Sym2.eq_swap
      by_cases hvw' : s(x, y) = s(v, w)
      · have heq : s(moveLift a delA hx, moveLift a delA hy) = s(moveV, moveW) := hmk hvw'
        rw [heq, moveCap_moveLift_vw]; omega
      · by_cases hav' : delA = false ∧ s(x, y) = s(a, v)
        · obtain ⟨hdel_f, hxy_av⟩ := hav'
          have hne1 : u s(a, v) ≠ 1 := of_decide_eq_false hdel_f
          have h1 := hu s(a, v) (T.mem_edgeSet.mpr hav)
          have heq : s(moveLift a delA hx, moveLift a delA hy) =
              s(moveLift a delA (x := a) (Or.inr hdel_f),
                moveLift a delA (x := v) (Or.inr hdel_f)) := hmk hxy_av
          rw [heq, moveCap_moveLift_av haw u _ _ hdel_f]; omega
        · rw [not_and] at hav'
          have hor : delA = true ∨ s(x, y) ≠ s(a, v) :=
            if hdb : delA = true then Or.inl hdb else Or.inr (hav' (Bool.eq_false_iff.mpr hdb))
          rw [moveCap_moveLift_of_ne u hx hy hvw' hor]; exact hu s(x, y) (T.mem_edgeSet.mpr hadj_z)
  have hleaf_sys' : IsLeafPathSystem T' P s' t' := by
    rw [isLeafPathSystem_iff]
    intro p hpP
    obtain ⟨hs_leaf, ht_leaf, hst_ne⟩ := isLeafPathSystem_iff.mp hP p hpP
    have hmem_leaf : ∀ x ∈ T.leaves, moveEnd a delA B p x ∈ T'.leaves := fun x hx ↦ by
      dsimp only [T']
      rw [mem_leaves_moveTree_iff hT hv hw hadj ha_leaf hav haw, moveEnd_val_ite]
      split_ifs with h
      · trivial
      · simp [hleaf_ne_v x hx, hleaf_ne_w x hx, hx]
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · dsimp only [s']; rw [moveSrc_apply]; exact hmem_leaf (s p) hs_leaf
    · dsimp only [t']; rw [moveDst_apply]; exact hmem_leaf (t p) ht_leaf
    · have hval := congrArg Subtype.val heq
      dsimp only [s', t'] at hval
      rw [moveSrc_apply, moveDst_apply, moveEnd_val_ite, moveEnd_val_ite] at hval
      by_cases hsB : s p = a ∧ (p ∈ B ∨ delA = true) <;>
        by_cases htB : t p = a ∧ (p ∈ B ∨ delA = true)
      · exact hst_ne (hsB.1.trans htB.1.symm)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsB),
          ite_eq_right_of_eq_false _ _ (eq_false htB)] at hval; cases hval
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsB),
          ite_eq_left_of_eq_true _ _ (eq_true htB)] at hval; cases hval
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsB),
          ite_eq_right_of_eq_false _ _ (eq_false htB)] at hval; exact hst_ne (Option.some.inj hval)
  have hbins' : IsValidLeafBinning T' hT' u' P s' t' bins' := by
    rw [isValidLeafBinning_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz C hC
      dsimp only [bins'] at hC
      rcases moveVertex_eq_or_eq z with rfl | ⟨x, hx, rfl⟩
      · rw [moveBins_parts_moveNewLeaf, Finset.mem_singleton] at hC
        exact hC ▸ hbins_six a ha_leaf B hB
      · by_cases hxa : x = a
        · have hdel_f : delA = false := hx.resolve_left (not_not.mpr hxa)
          have hzeq : moveLift a delA hx = moveLift a delA (x := a) (Or.inr hdel_f) :=
            Subtype.ext (by simp [hxa])
          rw [hzeq, moveBins_parts_moveA hdel_f] at hC
          exact hbins_six a ha_leaf C (Finset.mem_of_mem_erase hC)
        · rw [moveBins_parts_moveLift_of_ne bins hB hdel_eq hxa] at hC
          by_cases hxv : x = v
          · have hemp := moveBins_parts_empty_of_internal hP bins hB hdel_eq hxa (hxv ▸ hv)
            rw [moveBins_parts_moveLift_of_ne bins hB hdel_eq hxa] at hemp; simp [hemp] at hC
          · dsimp only [T'] at hz
            have hleaf := (mem_leaves_moveTree_iff hT hv hw hadj ha_leaf hav haw _).mp hz
            simp only [moveLift_val, hxv, ↓reduceIte] at hleaf
            exact hbins_six x hleaf.2 C hC
    · intro z hz y hy
      dsimp only [bins', u']; dsimp only [T'] at hy hz
      rcases moveVertex_eq_or_eq z with rfl | ⟨x, hx, rfl⟩
      · rw [moveBins_parts_moveNewLeaf, Finset.card_singleton, moveCap_moveNewLeaf_left]
      · by_cases hxa : x = a
        · have hdel_f : delA = false := hx.resolve_left (not_not.mpr hxa)
          have hzeq : moveLift a delA hx = moveLift a delA (x := a) (Or.inr hdel_f) :=
            Subtype.ext (by simp [hxa])
          have hy_eq : y = moveLift a delA (x := v) (Or.inr hdel_f) := by
            rcases moveVertex_eq_or_eq y with rfl | ⟨y₀, hy₀, rfl⟩
            · rw [hzeq, moveTree_adj_moveLift_moveNewLeaf] at hy; exact (haw hy).elim
            · rw [hzeq, moveTree_adj_moveLift_moveLift] at hy
              obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp ha_leaf
              exact Subtype.ext (by simp [(huniq y₀ hy).trans (huniq v hav).symm])
          rw [hzeq, hy_eq, moveBins_parts_moveA hdel_f,
            moveCap_moveLift_av haw u _ _ hdel_f, Finset.card_erase_of_mem hB]
          have hc := hbins_cap a ha_leaf v hav; omega
        · by_cases hxv : x = v
          · have heq_l : moveLift a delA hx = moveLift a delA (Or.inl hxa) := Subtype.ext rfl
            rw [heq_l, moveBins_parts_empty_of_internal hP bins hB hdel_eq hxa (hxv ▸ hv)]; simp
          · have hleaf := (mem_leaves_moveTree_iff hT hv hw hadj ha_leaf hav haw _).mp hz
            simp only [moveLift_val, hxv, ↓reduceIte] at hleaf
            obtain ⟨hxw, hx_leaf⟩ := hleaf
            rcases moveVertex_eq_or_eq y with rfl | ⟨y₀, hy₀, rfl⟩
            · rw [moveTree_adj_moveLift_moveNewLeaf] at hy; exact (hxw hy).elim
            · rw [moveTree_adj_moveLift_moveLift] at hy
              have hya : y₀ ≠ a := fun h ↦ not_adj_of_mem_leaves_ne ha_leaf hav hxv (h ▸ hy.symm)
              have hne_vw : s(x, y₀) ≠ s(v, w) := fun heq ↦ by
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hxv h; exact hxw h]
              have hne_av : s(x, y₀) ≠ s(a, v) := fun heq ↦ by
                rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hxa h; exact hya h]
              have heq_l : moveLift a delA hx = moveLift a delA (Or.inl hxa) := Subtype.ext rfl
              rw [heq_l, moveBins_parts_moveLift_of_ne bins hB hdel_eq hxa,
                moveCap_moveLift_of_ne u (Or.inl hxa) hy₀ hne_vw (Or.inr hne_av)]
              exact hbins_cap x hx_leaf y₀ hy
    · intro z₁ z₂ hz
      obtain ⟨x, y, hx, hy, rfl, rfl, hxa, hya, hxy_int⟩ :=
        isInternalEdge_of_moveTree hT hv hw hadj ha_leaf hav haw hz
      dsimp only [u']
      by_cases hvw' : s(x, y) = s(v, w)
      · have he_eq : s(moveLift a delA hx, moveLift a delA hy) = s(moveV, moveW) := by
          rcases Sym2.eq_iff.mp hvw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | rfl | exact Sym2.eq_swap
        rw [he_eq, moveCap_moveLift_vw]
        have hload_split : ∀ {W : Type u} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
            (hG : G.IsTree) (f g : ι → W) (e : Sym2 W),
            edgeLoad hG f g P e = edgeLoad hG f g (P \ B) e +
              edgeLoad hG f g (B ∩ crossingPaths T v w P s t) e +
              edgeLoad hG f g (B \ crossingPaths T v w P s t) e := fun hG f g e ↦ by
          conv_lhs => rw [hP_part]
          rw [edgeLoad_union_disjoint hdisj_B', edgeLoad_union_disjoint hdisj_B]
        have h0' : edgeLoad hT' s' t' (B ∩ crossingPaths T v w P s t) s(moveV, moveW) = 0 := by
          rw [edgeLoad_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun p hp ↦ by simpa only [← usesEdge_iff] using
            ((move_mem_B_spec hT hadj hleaves ha hv hdel_tree hP hB
              (Finset.mem_inter.mp hp).1).1 (Finset.mem_inter.mp hp).2).2.2
        have hloc' : edgeLoad hT' s' t' (B \ crossingPaths T v w P s t) s(moveV, moveW) =
            (B \ crossingPaths T v w P s t).card := by
          rw [edgeLoad_eq_card_filter, Finset.card_filter_eq_iff]
          exact fun p hp ↦ by simpa only [← usesEdge_iff] using
            ((move_mem_B_spec hT hadj hleaves ha hv hdel_tree hP hB
              (Finset.mem_sdiff.mp hp).1).2.1 (Finset.mem_sdiff.mp hp).2).2.2
        have h0 : edgeLoad hT s t (B \ crossingPaths T v w P s t) s(v, w) = 0 := by
          rw [edgeLoad_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun p hp ↦ by simpa only [← usesEdge_iff] using
            ((move_mem_B_spec hT hadj hleaves ha hv hdel_tree hP hB
              (Finset.mem_sdiff.mp hp).1).2.1 (Finset.mem_sdiff.mp hp).2).2.1
        have hcross : edgeLoad hT s t (B ∩ crossingPaths T v w P s t) s(v, w) =
            (B ∩ crossingPaths T v w P s t).card := by
          rw [edgeLoad_eq_card_filter, Finset.card_filter_eq_iff]
          exact fun p hp ↦ by simpa only [← usesEdge_iff] using
            ((move_mem_B_spec hT hadj hleaves ha hv hdel_tree hP hB
              (Finset.mem_inter.mp hp).1).1 (Finset.mem_inter.mp hp).2).2.1
        have hnotB_eq : edgeLoad hT' s' t' (P \ B) s(moveV, moveW) =
            edgeLoad hT s t (P \ B) s(v, w) := by
          rw [edgeLoad_eq_card_filter, edgeLoad_eq_card_filter]
          refine congrArg Finset.card (Finset.filter_congr fun p hp ↦ ?_)
          simp only [← usesEdge_iff]
          exact (move_notMem_B_spec hT hdel_tree hdel_eq
            (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2).2 _ _
        have := hbins_int v w ((hT.isInternalEdge_iff_mem_internalNodes).mpr ⟨hadj, hv, hw⟩)
        have := hload_split hT' s' t' s(moveV, moveW)
        have := hload_split hT s t s(v, w); omega
      · have hne_av : s(x, y) ≠ s(a, v) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hxa h; exact hya h]
        rw [moveCap_moveLift_of_ne u hx hy hvw' (Or.inr hne_av)]
        have heq_load : edgeLoad hT' s' t' P s(moveLift a delA hx, moveLift a delA hy) =
            edgeLoad hT s t P s(x, y) := by
          rw [edgeLoad_eq_card_filter, edgeLoad_eq_card_filter]
          refine congrArg Finset.card (Finset.filter_congr fun p hpP ↦ ?_)
          simp only [← usesEdge_iff]
          exact move_usesEdge_other_iff hT hadj hleaves ha hv hdel_tree hP hB hdel_eq hpP
            hx hy hxa hya hvw'
        rw [heq_load]; exact hbins_int x y hxy_int
  have hmeas : tenColorMeasure hT' P s' t' + 3 ≤ tenColorMeasure hT P s t := by
    rw [tenColorMeasure_def, tenColorMeasure_def]
    have hE : T'.edgeFinset.card ≤ T.edgeFinset.card + 1 :=
      card_edgeFinset_moveTree_le hT hdel_tree
    have hsplit : ∀ (f : ι → ℕ), ∑ p ∈ P, f p =
        (∑ p ∈ P \ B, f p) + (∑ p ∈ B ∩ crossingPaths T v w P s t, f p) +
          (∑ p ∈ B \ crossingPaths T v w P s t, f p) := fun f ↦ by
      conv_lhs => rw [hP_part]; rw [Finset.sum_union hdisj_B', Finset.sum_union hdisj_B]
    have hL_new := hsplit fun p ↦ (hT'.uniquePath (s' p) (t' p)).length
    have hL_old := hsplit fun p ↦ (hT.uniquePath (s p) (t p)).length
    have hsum1 : ∑ p ∈ P \ B, (hT'.uniquePath (s' p) (t' p)).length =
        ∑ p ∈ P \ B, (hT.uniquePath (s p) (t p)).length :=
      Finset.sum_congr rfl fun p hp ↦ (move_notMem_B_spec hT hdel_tree hdel_eq
        (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2).1
    have hsum2 : (∑ p ∈ B ∩ crossingPaths T v w P s t, (hT'.uniquePath (s' p) (t' p)).length) +
        (B ∩ crossingPaths T v w P s t).card =
        ∑ p ∈ B ∩ crossingPaths T v w P s t, (hT.uniquePath (s p) (t p)).length := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp ↦
        ((move_mem_B_spec hT hadj hleaves ha hv hdel_tree hP hB
          (Finset.mem_inter.mp hp).1).1 (Finset.mem_inter.mp hp).2).1
    have hsum3 : ∑ p ∈ B \ crossingPaths T v w P s t, (hT'.uniquePath (s' p) (t' p)).length =
        (∑ p ∈ B \ crossingPaths T v w P s t, (hT.uniquePath (s p) (t p)).length) +
          (B \ crossingPaths T v w P s t).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p hp ↦
        ((move_mem_B_spec hT hadj hleaves ha hv hdel_tree hP hB
          (Finset.mem_sdiff.mp hp).1).2.1 (Finset.mem_sdiff.mp hp).2).1
    omega
  refine ⟨hu', hleaf_sys', hbins', hmeas, fun {α} col hresp' hvalid' ↦ ?_⟩
  have hresp'_m := respectsLeafBins_iff.mp hresp'
  have hvalid'_m := isValidPathColoring_iff.mp hvalid'
  have hresp : RespectsLeafBins T bins col := by
    rw [respectsLeafBins_iff]; intro x hx C hC
    by_cases hxa : x = a
    · rw [hxa] at hC
      by_cases hCB : C = B
      · rw [hCB]
        exact hresp'_m (moveNewLeaf V a delA) (moveNewLeaf_mem_leaves_moveTree T delA haw.symm) B
          (by rw [moveBins_parts_moveNewLeaf]; exact Finset.mem_singleton_self B)
      · have hdel_f : delA = false := Bool.eq_false_iff.mpr fun hdb ↦ hCB
          (Finset.card_le_one.mp ((of_decide_eq_true hdb) ▸ hbins_cap a ha_leaf v hav) C hC B hB)
        have hC' : C ∈ (bins' (moveLift a delA (x := a) (Or.inr hdel_f))).parts := by
          dsimp only [bins']; rw [moveBins_parts_moveA hdel_f]
          exact Finset.mem_erase.mpr ⟨hCB, hC⟩
        have hleaf_a' : moveLift a delA (x := a) (Or.inr hdel_f) ∈ T'.leaves := by
          dsimp only [T']
          rw [mem_leaves_moveTree_iff hT hv hw hadj ha_leaf hav haw, moveLift_val]
          simp [hav.ne, haw, ha_leaf]
        exact hresp'_m _ hleaf_a' C hC'
    · have hx' : moveLift a delA (Or.inl hxa) ∈ T'.leaves := by
        dsimp only [T']
        rw [mem_leaves_moveTree_iff hT hv hw hadj ha_leaf hav haw, moveLift_val]
        simp [hleaf_ne_v x hx, hleaf_ne_w x hx, hx]
      have hC' : C ∈ (bins' (moveLift a delA (Or.inl hxa))).parts := by
        dsimp only [bins']; rw [moveBins_parts_moveLift_of_ne bins hB hdel_eq hxa]; exact hC
      exact hresp'_m _ hx' C hC'
  refine ⟨hresp, isValidPathColoring_iff.mpr fun c e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy := T.mem_edgeSet.mp he
    by_cases hav' : s(x, y) = s(a, v)
    · rw [hav']; exact colorLoad_leaf_edge_le_of_respectsLeafBins hT hP
        ((respectsLeafBins_iff.mp hresp) a ha_leaf) ha_leaf hav (hbins_cap a ha_leaf v hav) c
    · obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp ha_leaf
      have hxa : x ≠ a := fun h ↦ hav' (by subst h; rw [(huniq y hxy).trans (huniq v hav).symm])
      have hya : y ≠ a := fun h ↦
        hav' (by subst h; rw [(huniq x hxy.symm).trans (huniq v hav).symm, Sym2.eq_swap])
      by_cases hvw' : s(x, y) = s(v, w)
      · rw [hvw']
        have hB_inj := (respectsLeafBins_iff.mp hresp) a ha_leaf B hB
        have hfinB : {p : ι | p ∈ B ∧ col p = c}.Finite := B.finite_toSet.subset fun _ h ↦ h.1
        have hB_c : {p : ι | p ∈ B ∧ col p = c}.ncard ≤ 1 :=
          (Set.ncard_le_one hfinB).mpr fun p₁ hp₁ p₂ hp₂ ↦
            hB_inj hp₁.1 hp₂.1 (hp₁.2.trans hp₂.2.symm)
        have hsub : {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT s t p s(v, w)} ⊆
            {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT' s' t' p s(moveV, moveW)} ∪
              {p : ι | p ∈ B ∧ col p = c} := fun p ⟨hpP, hpc, huse⟩ ↦
          if hpB : p ∈ B then Or.inr ⟨hpB, hpc⟩
          else Or.inl
            ⟨hpP, hpc, ((move_notMem_B_spec hT hdel_tree hdel_eq hpP hpB).2 _ _).mpr huse⟩
        have hfin₁ : {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT' s' t' p s(moveV, moveW)}.Finite :=
          P.finite_toSet.subset fun _ h ↦ h.1
        have hle := (Set.ncard_le_ncard hsub (hfin₁.union hfinB)).trans (Set.ncard_union_le _ _)
        have hval_vw :
            {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT' s' t' p s(moveV, moveW)}.ncard ≤
              u' s(moveV, moveW) :=
          hvalid'_m c s(moveV, moveW)
            (T'.mem_edgeSet.mpr ((moveTree_adj_moveLift_moveLift T a w delA _ _).mpr hadj))
        dsimp only [u'] at hval_vw
        rw [moveCap_moveLift_vw] at hval_vw; omega
      · have he_eq : {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT s t p s(x, y)} =
            {p : ι | p ∈ P ∧ col p = c ∧ usesEdge hT' s' t' p
              s(moveLift a delA (Or.inl hxa), moveLift a delA (Or.inl hya))} := by
          ext p; simp only [Set.mem_ofPred_eq]
          have hiff (hpP : p ∈ P) := move_usesEdge_other_iff hT hadj hleaves ha hv hdel_tree hP hB
            hdel_eq hpP (Or.inl hxa) (Or.inl hya) hxa hya hvw'
          exact ⟨fun ⟨hpP, hpc, huse⟩ ↦ ⟨hpP, hpc, (hiff hpP).mpr huse⟩,
            fun ⟨hpP, hpc, huse⟩ ↦ ⟨hpP, hpc, (hiff hpP).mp huse⟩⟩
        rw [he_eq]
        have hval := hvalid'_m c _ (T'.mem_edgeSet.mpr
          ((moveTree_adj_moveLift_moveLift T a w delA (Or.inl hxa) (Or.inl hya)).mpr hxy))
        rwa [moveCap_moveLift_of_ne u (Or.inl hxa) (Or.inl hya) hvw' (Or.inr hav')] at hval

/-- Main one-bin-move step (`fig:one-bin-move`): given an attached star `(v, w)` with
`2 ≤ u s(v, w)` and an attached leaf `a ∈ T.starLeaves v w` carrying a bin `B ∈ (bins a).parts`
with at least `5` crossing paths, there exist a moved vertex type `V' : Type u`, a tree
`T' : SimpleGraph V'`, positive capacities `u'`, moved endpoints `s' t'`, and leaf bins `bins'`
preserving `IsLeafPathSystem` and `IsValidLeafBinning`, strictly decreasing `tenColorMeasure` by
at least `3`, and restoring any polymorphic coloring `(RespectsLeafBins ∧ IsValidPathColoring)`
from `(T', u', bins')` back to `(T, u, bins)`. -/
theorem exists_oneBinMove_step {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {v w : V} (hv : v ∈ T.internalNodes) (hw : w ∈ T.internalNodes) (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {u : Sym2 V → ℕ} (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e) (hu_vw : 2 ≤ u s(v, w))
    {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)}
    (hbins : IsValidLeafBinning T hT u P s t bins)
    {a : V} (ha : a ∈ T.starLeaves v w) {B : Finset ι} (hB : B ∈ (bins a).parts)
    (hB5 : 5 ≤ (B ∩ crossingPaths T v w P s t).card) :
    ∃ (V' : Type u) (_ : Fintype V') (_ : DecidableEq V')
      (T' : SimpleGraph V') (_ : DecidableRel T'.Adj) (hT' : T'.IsTree)
      (u' : Sym2 V' → ℕ) (s' t' : ι → V')
      (bins' : ∀ z : V', Finpartition (pathsEndingAt P s' t' z)),
      (∀ e ∈ T'.edgeSet, 1 ≤ u' e) ∧
      IsLeafPathSystem T' P s' t' ∧
      IsValidLeafBinning T' hT' u' P s' t' bins' ∧
      tenColorMeasure hT' P s' t' + 3 ≤ tenColorMeasure hT P s t ∧
      ∀ {α : Type*} (col : ι → α),
        RespectsLeafBins T' bins' col →
        IsValidPathColoring T' hT' u' P s' t' col →
        RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u P s t col := by
  obtain ⟨hu', hP', hbins', hmeas, hrestore⟩ :=
    oneBinMove_concrete_spec hT hv hw hadj hleaves hu hu_vw hP hbins ha hB hB5
  exact ⟨MoveVertex V a _, inferInstance, inferInstance, moveTree T a w _, inferInstance, _,
    moveCap a v w _ u, moveSrc a _ B s, moveDst a _ B t, moveBins bins hB _,
    hu', hP', hbins', hmeas, hrestore⟩

end OneBinMoveStep

end Papers.arxiv_2609_07949
