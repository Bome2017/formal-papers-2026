module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lillian Ates, Zachary Chapman, John Estes,
   Tyler Jackson, "Average Steps until Absorption on Random Walks on Sea Dragon Trees",
   arXiv:2604.23379v1, https://arxiv.org/abs/2604.23379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2604_23379.GeneralEquations

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sea Dragon Trees and Graph Families

Formalization of the sea dragon definitions and graph families in Section 4 (`chapters/trees.tex`)
and Section 5 (`chapters/sd4_sd2sd3.tex`) of Ates–Chapman–Estes–Jackson (`arXiv:2604.23379v1`):

- `Papers.arxiv_2604_23379.IsSeaDragonSpine` and `Papers.arxiv_2604_23379.IsSeaDragon`: a
  finite/locally-finite tree is a sea dragon if there exists a spine path `P` containing every
  vertex of degree at least `3`.
- Benchmark verification: `Papers.arxiv_2604_23379.isSeaDragon_pathGraph` (every nonempty path
  graph is a sea dragon) and `Papers.arxiv_2604_23379.yBranchTree` (a 10-vertex branching tree
  that is not a sea dragon).
- Concrete canonical constructions of the four sea dragon families on explicit vertex types:
  - `Papers.arxiv_2604_23379.sd1Graph n a k` (`T(n, {k_1, ..., k_a})` on `Fin n ⊕ Fin a`)
  - `Papers.arxiv_2604_23379.sd2Graph n k b` (`T(n, (k, b))` on `Fin n ⊕ Fin b`)
  - `Papers.arxiv_2604_23379.sd3Graph n k c` (`T(n, k^{(c)})` on `Fin n ⊕ Fin c`)
  - `Papers.arxiv_2604_23379.sd4Graph n k r c` (`T(n, k, (c_1, ..., c_r))` on
    `Fin n ⊕ Σ i, Fin (c i)`)
- Connectedness, exact vertex degrees, tree proofs (`SimpleGraph.IsTree`), sea dragon proofs
  (`Papers.arxiv_2604_23379.IsSeaDragon`), stem predicates (`Papers.arxiv_2604_23379.IsStem`), and
  structural graph isomorphisms `sd2GraphIsoSd1Graph`, `sd2GraphIsoSd4Graph`,
  `sd4GraphIsoSd2Graph`, `sd3GraphIsoSd4Graph`.

## Main declarations

- `Papers.arxiv_2604_23379.IsSeaDragonSpine`, `Papers.arxiv_2604_23379.IsSeaDragon`,
  `Papers.arxiv_2604_23379.Iso.isSeaDragon_iff`,
  `Papers.arxiv_2604_23379.IsSeaDragon.of_degree_le_two`,
  `Papers.arxiv_2604_23379.isSeaDragon_pathGraph`, `Papers.arxiv_2604_23379.yBranchTree`,
  `Papers.arxiv_2604_23379.isTree_yBranchTree`,
  `Papers.arxiv_2604_23379.not_isSeaDragon_yBranchTree`.
- `Papers.arxiv_2604_23379.sd1Graph`, `Papers.arxiv_2604_23379.connected_sd1Graph`,
  `Papers.arxiv_2604_23379.isTree_sd1Graph`, `Papers.arxiv_2604_23379.isSeaDragon_sd1Graph`,
  `Papers.arxiv_2604_23379.degree_sd1Graph_inl`, `Papers.arxiv_2604_23379.degree_sd1Graph_inr`.
- `Papers.arxiv_2604_23379.sd4Graph`, `Papers.arxiv_2604_23379.sd4Stem_isStem`,
  `Papers.arxiv_2604_23379.connected_sd4Graph`, `Papers.arxiv_2604_23379.isTree_sd4Graph`,
  `Papers.arxiv_2604_23379.isSeaDragon_sd4Graph`,
  `Papers.arxiv_2604_23379.neighborFinset_sd4Graph_inl_ne`,
  `Papers.arxiv_2604_23379.neighborFinset_sd4Graph_inl_eq`,
  `Papers.arxiv_2604_23379.degree_sd4Graph_inl_ne`,
  `Papers.arxiv_2604_23379.degree_sd4Graph_inl_eq`.
- `Papers.arxiv_2604_23379.sd2Graph`, `Papers.arxiv_2604_23379.sd3Graph`,
  `Papers.arxiv_2604_23379.sd2GraphIsoSd1Graph`, `Papers.arxiv_2604_23379.sd2GraphIsoSd4Graph`,
  `Papers.arxiv_2604_23379.sd4GraphIsoSd2Graph`, `Papers.arxiv_2604_23379.sd3GraphIsoSd4Graph`,
  `Papers.arxiv_2604_23379.isTree_sd2Graph`, `Papers.arxiv_2604_23379.isSeaDragon_sd2Graph`,
  `Papers.arxiv_2604_23379.isTree_sd3Graph`, `Papers.arxiv_2604_23379.isSeaDragon_sd3Graph`,
  `Papers.arxiv_2604_23379.sd3Stem_isStem`.

## Source correspondence

`chapters/trees.tex` and `chapters/sd4_sd2sd3.tex`:
- Section 4 (`chapters/trees.tex`, sea dragon definition): `IsSeaDragonSpine`, `IsSeaDragon`.
- Section 4 (`chapters/trees.tex`, Definition SD1, Figure `SSD1`): `sd1Graph`.
- Section 4 (`chapters/trees.tex`, Definition SD2, Figure `SSD2`): `sd2Graph`,
  `sd2GraphIsoSd1Graph`.
- Section 4 (`chapters/trees.tex`, Definition SD3, Figure `SSD3`): `sd3Graph`, `sd3Stem_isStem`.
- Section 5 (`chapters/sd4_sd2sd3.tex`, category SD4): `sd4Graph`, `sd2GraphIsoSd4Graph`,
  `sd4GraphIsoSd2Graph`, `sd3GraphIsoSd4Graph`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_23379

/-! ### 1. Sea Dragon Predicate and Path/Counterexample Benchmarks -/

section SeaDragonPredicate

private lemma iso_degree_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (v : V) :
    G.degree v = H.degree (e v) := by
  rw [← G.ncard_neighborSet, ← H.ncard_neighborSet, ← e.image_neighborSet,
    Set.ncard_image_of_injective _ e.injective]

/-- A path `P : G.Path s t` is a **sea dragon spine** of `G` when `G` is a tree and every vertex
of degree at least `3` lies in `P.1.support`. -/
@[nolint defsWithUnderscore]
def IsSeaDragonSpine {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {s t : V}
    (P : G.Path s t) : Prop :=
  G.IsTree ∧ ∀ v : V, 3 ≤ G.degree v → v ∈ (P : G.Walk s t).support

/-- Definitional expansion of `IsSeaDragonSpine`. -/
theorem isSeaDragonSpine_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {s t : V}
    (P : G.Path s t) :
    IsSeaDragonSpine G P ↔ G.IsTree ∧ ∀ v : V, 3 ≤ G.degree v → v ∈ (P : G.Walk s t).support := by
  rfl

/-- A graph `G` is a **sea dragon** if it is a tree admitting a spine path `P : G.Path s t`
containing every vertex of degree at least `3`. -/
@[nolint defsWithUnderscore]
def IsSeaDragon {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ (s t : V) (P : G.Path s t), IsSeaDragonSpine G P

/-- Definitional expansion of `IsSeaDragon`. -/
theorem isSeaDragon_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    IsSeaDragon G ↔ ∃ (s t : V) (P : G.Path s t), IsSeaDragonSpine G P := by
  rfl

/-- Any sea dragon graph is a tree. -/
theorem IsSeaDragon.isTree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (h : IsSeaDragon G) : G.IsTree := by
  obtain ⟨_, _, _, hP⟩ := h
  exact hP.1

/-- Isomorphism transfer for `IsSeaDragonSpine`. -/
theorem Iso.isSeaDragonSpine_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) {s t : V} (P : G.Path s t) :
    IsSeaDragonSpine G P ↔ IsSeaDragonSpine H (P.map e.toHom e.injective) := by
  constructor
  · rintro ⟨hT, hdeg⟩
    refine ⟨e.isTree_iff.mp hT, fun w hw ↦ ?_⟩
    rw [← RelIso.apply_symm_apply e w]
    have hdeg' : 3 ≤ G.degree (e.symm w) := by
      rw [iso_degree_eq e, RelIso.apply_symm_apply]
      exact hw
    have hmem := hdeg (e.symm w) hdeg'
    change e (e.symm w) ∈ ((P : G.Walk s t).map e.toHom).support
    rw [Walk.support_map]
    exact List.mem_map_of_mem hmem
  · rintro ⟨hT, hdeg⟩
    refine ⟨e.isTree_iff.mpr hT, fun v hv ↦ ?_⟩
    have hv' : 3 ≤ H.degree (e v) := by
      rw [← iso_degree_eq e]
      exact hv
    have hmem := hdeg (e v) hv'
    change e v ∈ ((P : G.Walk s t).map e.toHom).support at hmem
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨u, hu, heu⟩ := hmem
    rwa [← e.injective heu]

/-- Isomorphism invariance of `IsSeaDragon`. -/
theorem Iso.isSeaDragon_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) :
    IsSeaDragon G ↔ IsSeaDragon H := by
  constructor
  · rintro ⟨s, t, P, hP⟩
    exact ⟨e s, e t, P.map e.toHom e.injective, (Iso.isSeaDragonSpine_iff e P).mp hP⟩
  · rintro ⟨s, t, P, hP⟩
    refine ⟨e.symm s, e.symm t, P.map e.symm.toHom e.symm.injective, ?_⟩
    exact (Iso.isSeaDragonSpine_iff e.symm P).mp hP

/-- Any tree of maximum degree at most `2` is trivially a sea dragon. -/
theorem IsSeaDragon.of_degree_le_two {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (hdeg : ∀ v : V, G.degree v ≤ 2) : IsSeaDragon G := by
  obtain ⟨v⟩ := hG.connected.nonempty
  refine ⟨v, v, Path.nil, hG, fun w hw ↦ ?_⟩
  have := hdeg w
  omega

private def pathGraphWalkTo (m : ℕ) :
    (i : ℕ) → (hi : i ≤ m) → (pathGraph (m + 1)).Walk 0 ⟨i, by omega⟩
  | 0, _ => Walk.nil
  | i + 1, hi =>
    (pathGraphWalkTo m i (by omega)).concat (by
      rw [pathGraph_adj]
      exact Or.inl rfl)

private lemma pathGraphWalkTo_mem_support {m i : ℕ} (hi : i ≤ m) {x : Fin (m + 1)} :
    x ∈ (pathGraphWalkTo m i hi).support ↔ x.val ≤ i := by
  induction i with
  | zero =>
    change x ∈ [(0 : Fin (m + 1))] ↔ x.val ≤ 0
    rw [List.mem_singleton, Fin.ext_iff, Fin.val_zero]
    omega
  | succ i ih =>
    rw [pathGraphWalkTo, Walk.support_concat, List.mem_append, List.mem_singleton,
      ih (by omega), Fin.ext_iff]
    dsimp only
    omega

private lemma pathGraphWalkTo_isPath {m i : ℕ} (hi : i ≤ m) :
    (pathGraphWalkTo m i hi).IsPath := by
  rw [Walk.isPath_def]
  induction i with
  | zero =>
    change ([(0 : Fin (m + 1))]).Nodup
    exact List.nodup_singleton _
  | succ i ih =>
    rw [pathGraphWalkTo, Walk.support_concat, List.nodup_append]
    refine ⟨ih (by omega), List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    rw [pathGraphWalkTo_mem_support (by omega)] at hx
    rw [hy]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega

/-- Canonical spine path `0 → 1 → ... → m` traversing every vertex of `pathGraph (m + 1)`. -/
@[nolint defsWithUnderscore]
def pathGraphSpinePath (m : ℕ) : (pathGraph (m + 1)).Path 0 (Fin.last m) :=
  ⟨pathGraphWalkTo m m le_rfl, pathGraphWalkTo_isPath le_rfl⟩

/-- Every vertex of `Fin (m + 1)` lies on `pathGraphSpinePath m`. -/
theorem mem_support_pathGraphSpinePath (m : ℕ) (x : Fin (m + 1)) :
    x ∈ (pathGraphSpinePath m : (pathGraph (m + 1)).Walk 0 (Fin.last m)).support := by
  rw [pathGraphSpinePath, pathGraphWalkTo_mem_support le_rfl]
  exact Nat.lt_succ_iff.mp x.isLt

private lemma edgeFinset_pathGraph_card (m : ℕ) :
    (pathGraph (m + 1)).edgeFinset.card = m := by
  have heq : (pathGraph (m + 1)).edgeFinset =
      (Finset.univ : Finset (Fin m)).image fun j ↦ s(j.castSucc, j.succ) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (h | h)
      · refine ⟨⟨u.val, by omega⟩, ?_⟩
        rw [Sym2.eq_iff]
        exact Or.inl ⟨Fin.ext rfl, Fin.ext (by rw [Fin.val_succ]; exact h)⟩
      · refine ⟨⟨v.val, by omega⟩, ?_⟩
        rw [Sym2.eq_iff]
        exact Or.inr ⟨Fin.ext rfl, Fin.ext (by rw [Fin.val_succ]; exact h)⟩
    · rintro ⟨j, hj⟩
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have h1v := congrArg Fin.val h1
        have h2v := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at h1v h2v
        omega
      · right
        have h1v := congrArg Fin.val h1
        have h2v := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at h1v h2v
        omega
  rw [heq, Finset.card_image_of_injective _ fun j₁ j₂ hj ↦ ?_, Finset.card_univ, Fintype.card_fin]
  rw [Sym2.eq_iff] at hj
  rcases hj with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h1)
  · have h1v := congrArg Fin.val h1
    have h2v := congrArg Fin.val h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1v h2v
    omega

private lemma sum_degree_pathGraph (m : ℕ) :
    ∑ i : Fin (m + 1), (pathGraph (m + 1)).degree i = 2 * m := by
  rw [sum_degrees_eq_twice_card_edges, edgeFinset_pathGraph_card]

/-- Every nonempty path graph `pathGraph n` (`0 < n`) is a sea dragon. -/
theorem isSeaDragon_pathGraph (n : ℕ) (hn : 0 < n) : IsSeaDragon (pathGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨0, Fin.last m, pathGraphSpinePath m, isTree_pathGraph.mpr (by omega),
    fun x _ ↦ mem_support_pathGraphSpinePath m x⟩

/-- Explicit 10-vertex branching tree witnessing that not all finite trees are sea dragons:
center `0` has three branches `{1, 4, 5}`, `{2, 6, 7}`, `{3, 8, 9}`, giving four vertices
(`0, 1, 2, 3`) of degree `3` that cannot all lie on any single path. -/
@[nolint defsWithUnderscore]
def yBranchTree : SimpleGraph (Fin 10) where
  Adj a b :=
    ((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 4 ∨ b = 5)) ∨
      (a = 2 ∧ (b = 6 ∨ b = 7)) ∨ (a = 3 ∧ (b = 8 ∨ b = 9))) ∨
    ((b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨ (b = 1 ∧ (a = 4 ∨ a = 5)) ∨
      (b = 2 ∧ (a = 6 ∨ a = 7)) ∨ (b = 3 ∧ (a = 8 ∨ a = 9)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

/-- Adjacency characterization of `yBranchTree`. -/
theorem yBranchTree_adj (a b : Fin 10) :
    yBranchTree.Adj a b ↔
      ((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 4 ∨ b = 5)) ∨
        (a = 2 ∧ (b = 6 ∨ b = 7)) ∨ (a = 3 ∧ (b = 8 ∨ b = 9))) ∨
      ((b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨ (b = 1 ∧ (a = 4 ∨ a = 5)) ∨
        (b = 2 ∧ (a = 6 ∨ a = 7)) ∨ (b = 3 ∧ (a = 8 ∨ a = 9))) :=
  Iff.rfl

@[nolint defsWithUnderscore]
instance : DecidableRel yBranchTree.Adj :=
  fun a b ↦ decidable_of_iff' _ (yBranchTree_adj a b)

private lemma yBranchTree_connected : yBranchTree.Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ x : Fin 10, yBranchTree.Reachable 0 x from
    (h0 u).symm.trans (h0 v)
  intro x
  have h01 : yBranchTree.Adj 0 1 := by simp [yBranchTree_adj]
  have h02 : yBranchTree.Adj 0 2 := by simp [yBranchTree_adj]
  have h03 : yBranchTree.Adj 0 3 := by simp [yBranchTree_adj]
  have h14 : yBranchTree.Adj 1 4 := by simp [yBranchTree_adj]
  have h15 : yBranchTree.Adj 1 5 := by simp [yBranchTree_adj]
  have h26 : yBranchTree.Adj 2 6 := by simp [yBranchTree_adj]
  have h27 : yBranchTree.Adj 2 7 := by simp [yBranchTree_adj]
  have h38 : yBranchTree.Adj 3 8 := by simp [yBranchTree_adj]
  have h39 : yBranchTree.Adj 3 9 := by simp [yBranchTree_adj]
  fin_cases x
  · exact Reachable.refl 0
  · exact h01.reachable
  · exact h02.reachable
  · exact h03.reachable
  · exact h01.reachable.trans h14.reachable
  · exact h01.reachable.trans h15.reachable
  · exact h02.reachable.trans h26.reachable
  · exact h02.reachable.trans h27.reachable
  · exact h03.reachable.trans h38.reachable
  · exact h03.reachable.trans h39.reachable

/-- `yBranchTree` is a tree on `10` vertices. -/
theorem isTree_yBranchTree : yBranchTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨yBranchTree_connected, ?_⟩
  have hsum : ∑ v : Fin 10, yBranchTree.degree v = 18 := by
    simp only [← card_neighborFinset_eq_degree]
    decide
  rw [sum_degrees_eq_twice_card_edges] at hsum
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

private def yBranchIndex (v : Fin 10) : Fin 4 :=
  if v = 0 then 0
  else if v = 1 ∨ v = 4 ∨ v = 5 then 1
  else if v = 2 ∨ v = 6 ∨ v = 7 then 2
  else 3

private lemma yBranchIndex_eq_of_adj {x y : Fin 10} (hadj : yBranchTree.Adj x y)
    (hx : x ≠ 0) (hy : y ≠ 0) : yBranchIndex x = yBranchIndex y := by
  fin_cases x <;> fin_cases y <;> simp_all [yBranchTree_adj, yBranchIndex]

private lemma yBranchIndex_eq_of_walk_no_zero {x y : Fin 10} (w : yBranchTree.Walk x y)
    (hx : x ≠ 0) (h0 : 0 ∉ w.support) {z : Fin 10} (hz : z ∈ w.support) :
    yBranchIndex z = yBranchIndex x := by
  induction w with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
  | @cons a b c hadj rest ih =>
    rw [Walk.support_cons, List.mem_cons] at h0 hz
    push Not at h0
    have hb0 : b ≠ 0 := fun hb ↦ h0.2 (hb ▸ rest.start_mem_support)
    have hidx : yBranchIndex b = yBranchIndex a :=
      (yBranchIndex_eq_of_adj hadj hx hb0).symm
    rcases hz with rfl | hz'
    · rfl
    · exact (ih hb0 h0.2 hz').trans hidx

private lemma yBranchIndex_of_walk_from_zero {y : Fin 10} (w : yBranchTree.Walk 0 y)
    (htail : 0 ∉ w.support.tail) :
    ∃ c : Fin 4, ∀ z ∈ w.support, z = 0 ∨ yBranchIndex z = c := by
  cases w with
  | nil =>
    exact ⟨0, fun z hz ↦ Or.inl (by simpa using hz)⟩
  | @cons _ b _ hadj rest =>
    rw [Walk.support_cons, List.tail_cons] at htail
    have hb0 : b ≠ 0 := fun hb ↦ htail (hb ▸ rest.start_mem_support)
    refine ⟨yBranchIndex b, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Or.inl rfl
    · exact Or.inr (yBranchIndex_eq_of_walk_no_zero rest hb0 htail hz')

/-- `yBranchTree` is not a sea dragon (`IsTree` holds while `IsSeaDragon` fails). -/
theorem not_isSeaDragon_yBranchTree : ¬ IsSeaDragon yBranchTree := by
  rintro ⟨s, t, P, -, hdeg⟩
  have hd0 : 3 ≤ yBranchTree.degree 0 := by rw [← card_neighborFinset_eq_degree]; decide
  have hd1 : 3 ≤ yBranchTree.degree 1 := by rw [← card_neighborFinset_eq_degree]; decide
  have hd2 : 3 ≤ yBranchTree.degree 2 := by rw [← card_neighborFinset_eq_degree]; decide
  have hd3 : 3 ≤ yBranchTree.degree 3 := by rw [← card_neighborFinset_eq_degree]; decide
  have h0 : (0 : Fin 10) ∈ (P : yBranchTree.Walk s t).support := hdeg 0 hd0
  have h1 : (1 : Fin 10) ∈ (P : yBranchTree.Walk s t).support := hdeg 1 hd1
  have h2 : (2 : Fin 10) ∈ (P : yBranchTree.Walk s t).support := hdeg 2 hd2
  have h3 : (3 : Fin 10) ∈ (P : yBranchTree.Walk s t).support := hdeg 3 hd3
  let p₁ := (P : yBranchTree.Walk s t).takeUntil 0 h0
  let p₂ := (P : yBranchTree.Walk s t).dropUntil 0 h0
  have hspec : p₁.append p₂ = P := Walk.take_spec (P : yBranchTree.Walk s t) h0
  have hp1_nodup : p₁.reverse.support.Nodup :=
    ((P.isPath.takeUntil h0).reverse).support_nodup
  have hp2_nodup : p₂.support.Nodup := (P.isPath.dropUntil h0).support_nodup
  have h0_rev : (0 : Fin 10) ∉ p₁.reverse.support.tail := by
    cases hr : p₁.reverse with
    | nil => simp
    | cons hadj rest =>
      rw [hr, Walk.support_cons, List.nodup_cons] at hp1_nodup
      rw [Walk.support_cons, List.tail_cons]
      exact hp1_nodup.1
  have h0_drop : (0 : Fin 10) ∉ p₂.support.tail := by
    cases hd : p₂ with
    | nil => simp
    | cons hadj rest =>
      rw [hd, Walk.support_cons, List.nodup_cons] at hp2_nodup
      rw [Walk.support_cons, List.tail_cons]
      exact hp2_nodup.1
  obtain ⟨c₁, hc₁⟩ := yBranchIndex_of_walk_from_zero p₁.reverse h0_rev
  obtain ⟨c₂, hc₂⟩ := yBranchIndex_of_walk_from_zero p₂ h0_drop
  have hsplit : ∀ z ∈ (P : yBranchTree.Walk s t).support,
      z = 0 ∨ yBranchIndex z = c₁ ∨ yBranchIndex z = c₂ := fun z hz ↦ by
    rw [← hspec, Walk.mem_support_append_iff] at hz
    rcases hz with hz₁ | hz₂
    · have hz₁' : z ∈ p₁.reverse.support := by simpa using hz₁
      rcases hc₁ z hz₁' with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hc)
    · rcases hc₂ z hz₂ with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hc)
  have hi1 : yBranchIndex 1 = 1 := rfl
  have hi2 : yBranchIndex 2 = 2 := rfl
  have hi3 : yBranchIndex 3 = 3 := rfl
  have m1 := hsplit 1 h1
  have m2 := hsplit 2 h2
  have m3 := hsplit 3 h3
  rcases m1 with h | h | h <;> rcases m2 with h' | h' | h' <;> rcases m3 with h'' | h'' | h'' <;>
    first
      | exact absurd h (by decide)
      | exact absurd h' (by decide)
      | exact absurd h'' (by decide)
      | (rw [hi1] at h; rw [hi2] at h'; rw [← h] at h'; exact absurd h' (by decide))
      | (rw [hi1] at h; rw [hi3] at h''; rw [← h] at h''; exact absurd h'' (by decide))
      | (rw [hi2] at h'; rw [hi3] at h''; rw [← h'] at h''; exact absurd h'' (by decide))

end SeaDragonPredicate

/-! ### 2. Class SD1 (`T(n, {k_1, ..., k_a})`) -/

section SD1

/-- **SD1 sea dragon graph `T(n, {k_1, ..., k_a})`**: spine `pathGraph n` on `.inl : Fin n → _`,
with `a` pendant leaves `.inr s` (`s : Fin a`) each attached to spine vertex `.inl (k s)`. -/
@[nolint defsWithUnderscore]
def sd1Graph (n a : ℕ) (k : Fin a → Fin n) : SimpleGraph (Fin n ⊕ Fin a) where
  Adj u v := match u, v with
    | .inl i, .inl j => (pathGraph n).Adj i j
    | .inl i, .inr s => i = k s
    | .inr s, .inl j => j = k s
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | s <;> rcases v with j | t
    · exact h.symm
    · exact h
    · exact h
    · exact False.elim h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | s
    · exact (pathGraph n).loopless.irrefl i h
    · exact h⟩

/-- Adjacency of two spine vertices in `sd1Graph`. -/
@[simp]
theorem sd1Graph_adj_inl_inl {n a : ℕ} {k : Fin a → Fin n} (i j : Fin n) :
    (sd1Graph n a k).Adj (.inl i) (.inl j) ↔ (pathGraph n).Adj i j := by
  rfl

/-- Adjacency between a spine vertex and a pendant leaf in `sd1Graph`. -/
@[simp]
theorem sd1Graph_adj_inl_inr {n a : ℕ} {k : Fin a → Fin n} (i : Fin n) (s : Fin a) :
    (sd1Graph n a k).Adj (.inl i) (.inr s) ↔ i = k s := by
  rfl

/-- Adjacency between a pendant leaf and a spine vertex in `sd1Graph`. -/
@[simp]
theorem sd1Graph_adj_inr_inl {n a : ℕ} {k : Fin a → Fin n} (s : Fin a) (j : Fin n) :
    (sd1Graph n a k).Adj (.inr s) (.inl j) ↔ j = k s := by
  rfl

/-- Non-adjacency between any two pendant leaves in `sd1Graph`. -/
@[simp]
theorem sd1Graph_adj_inr_inr {n a : ℕ} {k : Fin a → Fin n} (s t : Fin a) :
    ¬ (sd1Graph n a k).Adj (.inr s) (.inr t) := by
  exact id

@[nolint defsWithUnderscore]
instance (n a : ℕ) (k : Fin a → Fin n) : DecidableRel (sd1Graph n a k).Adj
  | .inl i, .inl j => decidable_of_iff' _ (sd1Graph_adj_inl_inl i j)
  | .inl i, .inr s => decidable_of_iff' _ (sd1Graph_adj_inl_inr i s)
  | .inr s, .inl j => decidable_of_iff' _ (sd1Graph_adj_inr_inl s j)
  | .inr s, .inr t => decidable_of_iff' False (by simp)

/-- Canonical embedding of the spine `pathGraph n` into `sd1Graph n a k`. -/
@[nolint defsWithUnderscore]
def sd1InlHom (n a : ℕ) (k : Fin a → Fin n) : pathGraph n →g sd1Graph n a k where
  toFun := .inl
  map_rel' h := h

@[simp]
theorem sd1InlHom_apply (n a : ℕ) (k : Fin a → Fin n) (i : Fin n) :
    sd1InlHom n a k i = .inl i := by
  rfl

/-- Every `sd1Graph n a k` with `0 < n` is connected. -/
theorem connected_sd1Graph {n : ℕ} (hn : 0 < n) (a : ℕ) (k : Fin a → Fin n) :
    (sd1Graph n a k).Connected := by
  have : Nonempty (Fin n ⊕ Fin a) := ⟨.inl ⟨0, hn⟩⟩
  have hpre : (sd1Graph n a k).Preconnected := fun u v ↦ by
    have h0 : ∀ w : Fin n ⊕ Fin a, (sd1Graph n a k).Reachable (.inl ⟨0, hn⟩) w := fun w ↦ by
      have hinl : ∀ i : Fin n, (sd1Graph n a k).Reachable (.inl ⟨0, hn⟩) (.inl i) := fun i ↦
        (preconnected_pathGraph n ⟨0, hn⟩ i).map (sd1InlHom n a k)
      rcases w with i | s
      · exact hinl i
      · exact (hinl (k s)).trans (Adj.reachable (by simp))
    exact (h0 u).symm.trans (h0 v)
  exact ⟨hpre⟩

/-- Exact neighborhood finset of a pendant leaf `.inr s` in `sd1Graph`. -/
@[simp]
theorem neighborFinset_sd1Graph_inr {n a : ℕ} (k : Fin a → Fin n) (s : Fin a) :
    (sd1Graph n a k).neighborFinset (.inr s) = {.inl (k s)} := by
  ext w
  rw [mem_neighborFinset, Finset.mem_singleton]
  rcases w with j | t
  · simp
  · simp

/-- Exact degree of a pendant leaf `.inr s` in `sd1Graph`: `degree (.inr s) = 1`. -/
@[simp]
theorem degree_sd1Graph_inr {n a : ℕ} (k : Fin a → Fin n) (s : Fin a) :
    (sd1Graph n a k).degree (.inr s) = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sd1Graph_inr, Finset.card_singleton]

/-- Exact neighborhood finset of a spine vertex `.inl i` in `sd1Graph`. -/
theorem neighborFinset_sd1Graph_inl {n a : ℕ} (k : Fin a → Fin n) (i : Fin n) :
    (sd1Graph n a k).neighborFinset (.inl i) =
      ((pathGraph n).neighborFinset i).map ⟨.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter fun s : Fin a ↦ k s = i).map ⟨.inr, Sum.inr_injective⟩ := by
  ext w
  rw [mem_neighborFinset, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  rcases w with j | s
  · simp [mem_neighborFinset]
  · simp [eq_comm]

/-- Exact degree of a spine vertex `.inl i` in `sd1Graph`. -/
theorem degree_sd1Graph_inl {n a : ℕ} (k : Fin a → Fin n) (i : Fin n) :
    (sd1Graph n a k).degree (.inl i) =
      (pathGraph n).degree i + (Finset.univ.filter fun s : Fin a ↦ k s = i).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sd1Graph_inl, Finset.card_union_of_disjoint,
    Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree]
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hw1 hw2
  obtain ⟨_, _, rfl⟩ := hw1
  obtain ⟨_, _, h⟩ := hw2
  cases h

/-- Every `sd1Graph n a k` with `0 < n` is a tree. -/
theorem isTree_sd1Graph {n : ℕ} (hn : 0 < n) (a : ℕ) (k : Fin a → Fin n) :
    (sd1Graph n a k).IsTree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_sd1Graph hn a k, ?_⟩
  have hdeg : ∑ v : Fin (m + 1) ⊕ Fin a, (sd1Graph (m + 1) a k).degree v = 2 * (m + a) := by
    rw [Fintype.sum_sum_type]
    simp_rw [degree_sd1Graph_inl, degree_sd1Graph_inr, Finset.sum_add_distrib,
      sum_degree_pathGraph, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    have hfib : (∑ i : Fin (m + 1), (Finset.univ.filter fun s : Fin a ↦ k s = i).card) = a := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    omega
  rw [sum_degrees_eq_twice_card_edges] at hdeg
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- Every `sd1Graph n a k` with `0 < n` is a sea dragon. -/
theorem isSeaDragon_sd1Graph {n : ℕ} (hn : 0 < n) (a : ℕ) (k : Fin a → Fin n) :
    IsSeaDragon (sd1Graph n a k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨.inl 0, .inl (Fin.last m),
    (pathGraphSpinePath m).map (sd1InlHom (m + 1) a k) Sum.inl_injective,
    isTree_sd1Graph hn a k, fun v hv ↦ ?_⟩
  rcases v with i | s
  · change .inl i ∈ ((pathGraphSpinePath m : (pathGraph (m + 1)).Walk 0 (Fin.last m)).map
      (sd1InlHom (m + 1) a k)).support
    rw [Walk.support_map]
    exact List.mem_map_of_mem (mem_support_pathGraphSpinePath m i)
  · rw [degree_sd1Graph_inr] at hv
    omega

end SD1

/-! ### 3. Class SD4 (`T(n, k, (c_1, ..., c_r))`) -/

section SD4

private lemma fin_sigma_val_eq {r : ℕ} {c : Fin r → ℕ} {p q : Fin r}
    {x : Fin (c p)} {y : Fin (c q)} (h : (⟨p, x⟩ : Σ i, Fin (c i)) = ⟨q, y⟩) :
    p = q ∧ x.val = y.val := by
  obtain ⟨rfl, hheq⟩ := Sigma.mk.inj_iff.mp h
  exact ⟨rfl, congrArg Fin.val (eq_of_heq hheq)⟩

/-- **SD4 sea dragon graph `T(n, k, (c_1, ..., c_r))`**: spine `pathGraph n` on `.inl : Fin n → _`,
together with `r` stems of lengths `c : Fin r → ℕ` attached to spine vertex `.inl k` at their
attachment vertices `.inr ⟨q, ⟨c q - 1, _⟩⟩`. -/
@[nolint defsWithUnderscore]
def sd4Graph (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ) :
    SimpleGraph (Fin n ⊕ (Σ i : Fin r, Fin (c i))) where
  Adj u v := match u, v with
    | .inl i, .inl j => (pathGraph n).Adj i j
    | .inl i, .inr ⟨q, y⟩ => i = k ∧ y.val + 1 = c q
    | .inr ⟨p, x⟩, .inl j => j = k ∧ x.val + 1 = c p
    | .inr ⟨p, x⟩, .inr ⟨q, y⟩ => p = q ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val)
  symm := ⟨fun u v h ↦ by
    rcases u with i | ⟨p, x⟩ <;> rcases v with j | ⟨q, y⟩
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | ⟨p, x⟩
    · exact (pathGraph n).loopless.irrefl i h
    · rcases h.2 with hlt | hlt <;> omega⟩

/-- Adjacency of two spine vertices in `sd4Graph`. -/
@[simp]
theorem sd4Graph_adj_inl_inl {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ} (i j : Fin n) :
    (sd4Graph n k r c).Adj (.inl i) (.inl j) ↔ (pathGraph n).Adj i j := by
  rfl

/-- Adjacency between a spine vertex and a stem vertex in `sd4Graph`. -/
@[simp]
theorem sd4Graph_adj_inl_inr {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ}
    (i : Fin n) (p : Fin r) (x : Fin (c p)) :
    (sd4Graph n k r c).Adj (.inl i) (.inr ⟨p, x⟩) ↔ i = k ∧ x.val + 1 = c p := by
  rfl

/-- Adjacency between a stem vertex and a spine vertex in `sd4Graph`. -/
@[simp]
theorem sd4Graph_adj_inr_inl {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ}
    (p : Fin r) (x : Fin (c p)) (j : Fin n) :
    (sd4Graph n k r c).Adj (.inr ⟨p, x⟩) (.inl j) ↔ j = k ∧ x.val + 1 = c p := by
  rfl

/-- Adjacency between two stem vertices in `sd4Graph`. -/
@[simp]
theorem sd4Graph_adj_inr_inr {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ}
    (p : Fin r) (x : Fin (c p)) (q : Fin r) (y : Fin (c q)) :
    (sd4Graph n k r c).Adj (.inr ⟨p, x⟩) (.inr ⟨q, y⟩) ↔
      p = q ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val) := by
  rfl

@[nolint defsWithUnderscore]
instance (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ) : DecidableRel (sd4Graph n k r c).Adj
  | .inl i, .inl j => decidable_of_iff' _ (sd4Graph_adj_inl_inl i j)
  | .inl i, .inr ⟨q, y⟩ => decidable_of_iff' _ (sd4Graph_adj_inl_inr i q y)
  | .inr ⟨p, x⟩, .inl j => decidable_of_iff' _ (sd4Graph_adj_inr_inl p x j)
  | .inr ⟨p, x⟩, .inr ⟨q, y⟩ => decidable_of_iff' _ (sd4Graph_adj_inr_inr p x q y)

/-- Canonical embedding of the spine `pathGraph n` into `sd4Graph n k r c`. -/
@[nolint defsWithUnderscore]
def sd4InlHom (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ) :
    pathGraph n →g sd4Graph n k r c where
  toFun := .inl
  map_rel' h := h

@[simp]
theorem sd4InlHom_apply (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ) (i : Fin n) :
    sd4InlHom n k r c i = .inl i := by
  rfl

/-- In `sd4Graph n k r c`, each nonempty branch `q` (`0 < c q`) forms a stem
`fun j ↦ .inr ⟨q, j⟩` of length `c q` attached to spine vertex `.inl k`. -/
theorem sd4Stem_isStem {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ} (q : Fin r) (hq : 0 < c q) :
    IsStem (sd4Graph n k r c) (c q) (fun j ↦ .inr ⟨q, j⟩) (.inl k) where
  pos := hq
  inj j₁ j₂ hj := Fin.ext (fin_sigma_val_eq (Sum.inr.inj hj)).2
  v_notMem j hj := by cases hj
  neighborSet_zero := by
    ext w
    rw [mem_neighborSet, Set.mem_singleton_iff]
    rcases w with j | ⟨p, y⟩
    · rw [sd4Graph_adj_inr_inl]
      dsimp only
      split_ifs with h1
      · exact ⟨fun ⟨_, hc⟩ ↦ absurd hc (by omega), fun hw ↦ by cases hw⟩
      · constructor
        · rintro ⟨rfl, _⟩; rfl
        · intro hw
          exact ⟨Sum.inl.inj hw, by omega⟩
    · rw [sd4Graph_adj_inr_inr]
      dsimp only
      split_ifs with h1
      · constructor
        · rintro ⟨hpq, hstep⟩
          subst hpq
          change 0 + 1 = y.val ∨ False at hstep
          rcases hstep with hstep | hfalse
          · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
          · exact False.elim hfalse
        · intro hw
          obtain ⟨hqp, hy⟩ := fin_sigma_val_eq (Sum.inr.inj hw)
          dsimp only at hy
          exact ⟨hqp.symm, Or.inl (by omega)⟩
      · constructor
        · rintro ⟨hpq, hstep⟩
          subst hpq
          have hy_lt := y.isLt
          change 0 + 1 = y.val ∨ False at hstep
          rcases hstep with hstep | hfalse
          · omega
          · exact False.elim hfalse
        · intro hw
          cases hw
  neighborSet_succ i hi := by
    ext w
    rw [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases w with j | ⟨p, y⟩
    · rw [sd4Graph_adj_inr_inl]
      dsimp only
      split_ifs with h2
      · exact ⟨fun ⟨_, hc⟩ ↦ absurd hc (by omega), fun h ↦ by rcases h with h | h <;> cases h⟩
      · constructor
        · rintro ⟨rfl, _⟩; exact Or.inr rfl
        · rintro (hw | hw)
          · cases hw
          · exact ⟨Sum.inl.inj hw, by omega⟩
    · rw [sd4Graph_adj_inr_inr]
      dsimp only
      split_ifs with h2
      · constructor
        · rintro ⟨hpq, hstep⟩
          subst hpq
          rcases hstep with hstep | hstep
          · exact Or.inr (congrArg Sum.inr (Sigma.ext rfl
              (heq_of_eq (Fin.ext (by dsimp only; omega)))))
          · exact Or.inl (congrArg Sum.inr (Sigma.ext rfl
              (heq_of_eq (Fin.ext (by dsimp only; omega)))))
        · rintro (hw | hw) <;>
          · obtain ⟨hqp, hy⟩ := fin_sigma_val_eq (Sum.inr.inj hw)
            dsimp only at hy
            exact ⟨hqp.symm, by omega⟩
      · constructor
        · rintro ⟨hpq, hstep⟩
          subst hpq
          have hy_lt := y.isLt
          rcases hstep with hstep | hstep
          · omega
          · exact Or.inl (congrArg Sum.inr (Sigma.ext rfl
              (heq_of_eq (Fin.ext (by dsimp only; omega)))))
        · rintro (hw | hw)
          · obtain ⟨hqp, hy⟩ := fin_sigma_val_eq (Sum.inr.inj hw)
            dsimp only at hy
            exact ⟨hqp.symm, Or.inr (by omega)⟩
          · cases hw

/-- Every `sd4Graph n k r c` is connected. -/
theorem connected_sd4Graph (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ) :
    (sd4Graph n k r c).Connected := by
  have : Nonempty (Fin n ⊕ (Σ i : Fin r, Fin (c i))) := ⟨.inl k⟩
  have hpre : (sd4Graph n k r c).Preconnected := fun u v ↦ by
    have hk : ∀ w, (sd4Graph n k r c).Reachable w (.inl k) := fun w ↦ by
      have hinl : ∀ i : Fin n, (sd4Graph n k r c).Reachable (.inl i) (.inl k) := fun i ↦
        (preconnected_pathGraph n i k).map (sd4InlHom n k r c)
      rcases w with i | ⟨q, y⟩
      · exact hinl i
      · exact (sd4Stem_isStem q (Nat.zero_lt_of_lt y.isLt)).reachable y
    exact (hk u).trans (hk v).symm
  exact ⟨hpre⟩

/-- Neighborhood finset of any spine vertex `.inl i` with `i ≠ k` in `sd4Graph`. -/
theorem neighborFinset_sd4Graph_inl_ne {n : ℕ} {k i : Fin n} {r : ℕ} {c : Fin r → ℕ}
    (hik : i ≠ k) :
    (sd4Graph n k r c).neighborFinset (.inl i) =
      ((pathGraph n).neighborFinset i).map ⟨.inl, Sum.inl_injective⟩ := by
  ext w
  rw [mem_neighborFinset, Finset.mem_map]
  rcases w with j | ⟨q, y⟩
  · simp [mem_neighborFinset]
  · simp [hik]

/-- Exact degree of any spine vertex `.inl i` with `i ≠ k` in `sd4Graph`. -/
theorem degree_sd4Graph_inl_ne {n : ℕ} {k i : Fin n} {r : ℕ} {c : Fin r → ℕ} (hik : i ≠ k) :
    (sd4Graph n k r c).degree (.inl i) = (pathGraph n).degree i := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sd4Graph_inl_ne hik, Finset.card_map,
    card_neighborFinset_eq_degree]

/-- Neighborhood finset of the attachment hub `.inl k` in `sd4Graph`. -/
theorem neighborFinset_sd4Graph_inl_eq {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ} :
    (sd4Graph n k r c).neighborFinset (.inl k) =
      ((pathGraph n).neighborFinset k).map ⟨.inl, Sum.inl_injective⟩ ∪
        ((Finset.univ.filter fun q : Fin r ↦ 0 < c q).attach.image fun q ↦
          .inr ⟨q.1, ⟨c q.1 - 1, Nat.sub_lt (Finset.mem_filter.mp q.2).2 Nat.zero_lt_one⟩⟩) := by
  ext w
  rw [mem_neighborFinset, Finset.mem_union, Finset.mem_map, Finset.mem_image]
  rcases w with j | ⟨q, y⟩
  · simp [mem_neighborFinset]
  · simp only [sd4Graph_adj_inl_inr, true_and, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
      exists_false, false_or]
    constructor
    · intro hy
      have hq : q ∈ Finset.univ.filter fun q' : Fin r ↦ 0 < c q' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      refine ⟨⟨q, hq⟩, Finset.mem_attach _ _, ?_⟩
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
    · rintro ⟨⟨q', hq'⟩, -, h⟩
      obtain ⟨hqp, hy⟩ := fin_sigma_val_eq (Sum.inr.inj h)
      have hpos : 0 < c q' := (Finset.mem_filter.mp hq').2
      have hcq : c q' = c q := congrArg c hqp
      dsimp only at hy
      omega

private lemma neighborFinset_sd4Graph_inl_eq_card {n : ℕ} (k : Fin n) (r : ℕ) (c : Fin r → ℕ) :
    (sd4Graph n k r c).degree (.inl k) =
      (pathGraph n).degree k + (Finset.univ.filter fun q : Fin r ↦ 0 < c q).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sd4Graph_inl_eq,
    Finset.card_union_of_disjoint, Finset.card_map, card_neighborFinset_eq_degree]
  · congr 1
    rw [Finset.card_image_of_injective, Finset.card_attach]
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
    exact Subtype.ext (fin_sigma_val_eq (Sum.inr.inj h)).1
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_map, Finset.mem_image] at hw1 hw2
    obtain ⟨_, _, rfl⟩ := hw1
    obtain ⟨_, _, h⟩ := hw2
    cases h

/-- Exact degree of the attachment hub `.inl k` in `sd4Graph`. -/
theorem degree_sd4Graph_inl_eq {n : ℕ} (k : Fin n) (r : ℕ) (c : Fin r → ℕ) :
    (sd4Graph n k r c).degree (.inl k) =
      (pathGraph n).degree k + (Finset.univ.filter fun q : Fin r ↦ 0 < c q).card :=
  neighborFinset_sd4Graph_inl_eq_card k r c

private lemma sum_degree_sd4_branch (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ) (q : Fin r) :
    (∑ y : Fin (c q), (sd4Graph n k r c).degree (.inr ⟨q, y⟩)) +
        (if 0 < c q then 1 else 0) = 2 * c q := by
  rcases Nat.eq_zero_or_pos (c q) with hq0 | hqpos
  · simp [hq0]
  · have hstem := sd4Stem_isStem (n := n) (k := k) (r := r) (c := c) q hqpos
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hqpos h]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (c q)))
      (fun y ↦ (sd4Graph n k r c).degree (.inr ⟨q, y⟩)) (Finset.mem_univ ⟨0, hqpos⟩)
    have hdeg0 : (sd4Graph n k r c).degree (.inr ⟨q, ⟨0, hqpos⟩⟩) = 1 := hstem.degree_zero
    have hdeg_succ : ∀ y ∈ (Finset.univ : Finset (Fin (c q))).erase ⟨0, hqpos⟩,
        (sd4Graph n k r c).degree (.inr ⟨q, y⟩) = 2 := fun y hy ↦ by
      have hne : y ≠ ⟨0, hqpos⟩ := (Finset.mem_erase.mp hy).1
      have hy0 : 0 < y.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
      obtain ⟨j, hj⟩ : ∃ j, y.val = j + 1 := ⟨y.val - 1, by omega⟩
      have hj_lt : j + 1 < c q := by omega
      have hy_eq : y = ⟨j + 1, hj_lt⟩ := Fin.ext hj
      rw [hy_eq]
      exact hstem.degree_succ hj_lt
    have hsum2 : ∑ y ∈ (Finset.univ : Finset (Fin (c q))).erase ⟨0, hqpos⟩,
        (sd4Graph n k r c).degree (.inr ⟨q, y⟩) = (c q - 1) * 2 := by
      rw [Finset.sum_congr rfl hdeg_succ, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    rw [← hsplit, hdeg0, hsum2]
    omega

/-- Every `sd4Graph n k r c` is a tree. -/
theorem isTree_sd4Graph (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ) :
    (sd4Graph n k r c).IsTree := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_sd4Graph (m + 1) k r c, ?_⟩
  have hdeg :
      ∑ v : Fin (m + 1) ⊕ (Σ i : Fin r, Fin (c i)), (sd4Graph (m + 1) k r c).degree v =
        2 * (m + ∑ q : Fin r, c q) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hinl : ∑ i : Fin (m + 1), (sd4Graph (m + 1) k r c).degree (.inl i) =
        2 * m + (Finset.univ.filter fun q : Fin r ↦ 0 < c q).card := by
      have hpoint : ∀ i : Fin (m + 1), (sd4Graph (m + 1) k r c).degree (.inl i) =
          (pathGraph (m + 1)).degree i +
            if i = k then (Finset.univ.filter fun q : Fin r ↦ 0 < c q).card else 0 := fun i ↦ by
        by_cases hik : i = k
        · subst hik
          simp [degree_sd4Graph_inl_eq]
        · simp [degree_sd4Graph_inl_ne hik, hik]
      simp_rw [hpoint, Finset.sum_add_distrib, sum_degree_pathGraph]
      simp
    have hinr : (∑ q : Fin r, ∑ y : Fin (c q), (sd4Graph (m + 1) k r c).degree (.inr ⟨q, y⟩)) +
        (Finset.univ.filter fun q : Fin r ↦ 0 < c q).card = 2 * ∑ q : Fin r, c q := by
      have hfilt : (Finset.univ.filter fun q : Fin r ↦ 0 < c q).card =
          ∑ q : Fin r, if 0 < c q then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hfilt, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ sum_degree_sd4_branch (m + 1) k r c q
    omega
  rw [sum_degrees_eq_twice_card_edges] at hdeg
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  omega

/-- Every `sd4Graph n k r c` is a sea dragon. -/
theorem isSeaDragon_sd4Graph (n : ℕ) (k : Fin n) (r : ℕ) (c : Fin r → ℕ) :
    IsSeaDragon (sd4Graph n k r c) := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨.inl 0, .inl (Fin.last m),
    (pathGraphSpinePath m).map (sd4InlHom (m + 1) k r c) Sum.inl_injective,
    isTree_sd4Graph (m + 1) k r c, fun v hv ↦ ?_⟩
  rcases v with i | ⟨q, y⟩
  · change .inl i ∈ ((pathGraphSpinePath m : (pathGraph (m + 1)).Walk 0 (Fin.last m)).map
      (sd4InlHom (m + 1) k r c)).support
    rw [Walk.support_map]
    exact List.mem_map_of_mem (mem_support_pathGraphSpinePath m i)
  · have hle := (sd4Stem_isStem (n := m + 1) (k := k) (r := r) (c := c) q
      (Nat.zero_lt_of_lt y.isLt)).degree_le_two y
    omega

end SD4

/-! ### 4. Classes SD2 (`T(n, (k, b))`) and SD3 (`T(n, k^{(c)})`) -/

section SD2AndSD3

/-- **SD2 sea dragon graph `T(n, (k, b))`**: spine `pathGraph n` on `.inl : Fin n → _`, with `b`
pendant leaves `.inr j` (`j : Fin b`) all attached to spine vertex `.inl k`. -/
@[nolint defsWithUnderscore]
def sd2Graph (n : ℕ) (k : Fin n) (b : ℕ) : SimpleGraph (Fin n ⊕ Fin b) where
  Adj u v := match u, v with
    | .inl i, .inl j => (pathGraph n).Adj i j
    | .inl i, .inr _ => i = k
    | .inr _, .inl j => j = k
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | s <;> rcases v with j | t
    · exact h.symm
    · exact h
    · exact h
    · exact False.elim h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | s
    · exact (pathGraph n).loopless.irrefl i h
    · exact h⟩

/-- Adjacency of two spine vertices in `sd2Graph`. -/
@[simp]
theorem sd2Graph_adj_inl_inl {n : ℕ} {k : Fin n} {b : ℕ} (i j : Fin n) :
    (sd2Graph n k b).Adj (.inl i) (.inl j) ↔ (pathGraph n).Adj i j := by
  rfl

/-- Adjacency between a spine vertex and a leaf in `sd2Graph`. -/
@[simp]
theorem sd2Graph_adj_inl_inr {n : ℕ} {k : Fin n} {b : ℕ} (i : Fin n) (j : Fin b) :
    (sd2Graph n k b).Adj (.inl i) (.inr j) ↔ i = k := by
  rfl

/-- Adjacency between a leaf and a spine vertex in `sd2Graph`. -/
@[simp]
theorem sd2Graph_adj_inr_inl {n : ℕ} {k : Fin n} {b : ℕ} (j : Fin b) (i : Fin n) :
    (sd2Graph n k b).Adj (.inr j) (.inl i) ↔ i = k := by
  rfl

/-- Non-adjacency between any two leaves in `sd2Graph`. -/
@[simp]
theorem sd2Graph_adj_inr_inr {n : ℕ} {k : Fin n} {b : ℕ} (j₁ j₂ : Fin b) :
    ¬ (sd2Graph n k b).Adj (.inr j₁) (.inr j₂) := by
  exact id

@[nolint defsWithUnderscore]
instance (n : ℕ) (k : Fin n) (b : ℕ) : DecidableRel (sd2Graph n k b).Adj
  | .inl i, .inl j => decidable_of_iff' _ (sd2Graph_adj_inl_inl i j)
  | .inl i, .inr s => decidable_of_iff' _ (sd2Graph_adj_inl_inr i s)
  | .inr s, .inl j => decidable_of_iff' _ (sd2Graph_adj_inr_inl s j)
  | .inr s, .inr t => decidable_of_iff' False (by simp)

/-- Canonical isomorphism identifying `sd2Graph n k b` as a special case of `sd1Graph`. -/
@[nolint defsWithUnderscore]
def sd2GraphIsoSd1Graph (n : ℕ) (k : Fin n) (b : ℕ) :
    sd2Graph n k b ≃g sd1Graph n b (fun _ ↦ k) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro u v
    rcases u with i | s <;> rcases v with j | t <;> simp

@[simp]
theorem sd2GraphIsoSd1Graph_apply (n : ℕ) (k : Fin n) (b : ℕ) (v : Fin n ⊕ Fin b) :
    sd2GraphIsoSd1Graph n k b v = v := by
  rfl

@[simp]
theorem sd2GraphIsoSd1Graph_symm_apply (n : ℕ) (k : Fin n) (b : ℕ) (v : Fin n ⊕ Fin b) :
    (sd2GraphIsoSd1Graph n k b).symm v = v := by
  rfl

/-- Canonical isomorphism identifying `sd2Graph n k b` with `sd4Graph n k b (fun _ ↦ 1)`. -/
@[nolint defsWithUnderscore]
def sd2GraphIsoSd4Graph (n : ℕ) (k : Fin n) (b : ℕ) :
    sd2Graph n k b ≃g sd4Graph n k b (fun _ ↦ 1) where
  toFun := Sum.map id fun j ↦ ⟨j, 0⟩
  invFun := Sum.map id fun x ↦ x.1
  left_inv v := by rcases v with i | j <;> rfl
  right_inv v := by
    rcases v with i | ⟨j, y⟩
    · rfl
    · have hy : y = 0 := Subsingleton.elim y 0
      subst hy
      rfl
  map_rel_iff' := by
    intro u v
    rcases u with i | p <;> rcases v with j | q <;> simp

@[simp]
theorem sd2GraphIsoSd4Graph_apply_inl (n : ℕ) (k : Fin n) (b : ℕ) (i : Fin n) :
    sd2GraphIsoSd4Graph n k b (.inl i) = .inl i := by
  rfl

@[simp]
theorem sd2GraphIsoSd4Graph_apply_inr (n : ℕ) (k : Fin n) (b : ℕ) (j : Fin b) :
    sd2GraphIsoSd4Graph n k b (.inr j) = .inr ⟨j, 0⟩ := by
  rfl

@[simp]
theorem sd2GraphIsoSd4Graph_symm_apply_inl (n : ℕ) (k : Fin n) (b : ℕ) (i : Fin n) :
    (sd2GraphIsoSd4Graph n k b).symm (.inl i) = .inl i := by
  rfl

@[simp]
theorem sd2GraphIsoSd4Graph_symm_apply_inr (n : ℕ) (k : Fin n) (b : ℕ)
    (x : Σ _ : Fin b, Fin 1) :
    (sd2GraphIsoSd4Graph n k b).symm (.inr x) = .inr x.1 := by
  rfl

/-- Every `sd2Graph n k b` is connected. -/
theorem connected_sd2Graph (n : ℕ) (k : Fin n) (b : ℕ) : (sd2Graph n k b).Connected :=
  (sd2GraphIsoSd4Graph n k b).connected_iff.mpr (connected_sd4Graph n k b _)

/-- Every `sd2Graph n k b` is a tree. -/
theorem isTree_sd2Graph (n : ℕ) (k : Fin n) (b : ℕ) : (sd2Graph n k b).IsTree :=
  (sd2GraphIsoSd4Graph n k b).isTree_iff.mpr (isTree_sd4Graph n k b _)

/-- Every `sd2Graph n k b` is a sea dragon. -/
theorem isSeaDragon_sd2Graph (n : ℕ) (k : Fin n) (b : ℕ) : IsSeaDragon (sd2Graph n k b) :=
  (Iso.isSeaDragon_iff (sd2GraphIsoSd4Graph n k b)).mpr (isSeaDragon_sd4Graph n k b _)

private lemma sd4_stem_length_eq_one_of_sum_eq {r : ℕ} {c : Fin r → ℕ}
    (hc : ∀ q, 0 < c q) (hrd : ∑ q : Fin r, c q = r) (q₀ : Fin r) : c q₀ = 1 := by
  by_contra hne
  have hge2 : 2 ≤ c q₀ := by
    have := hc q₀
    omega
  have hsplit : ∑ q : Fin r, c q = c q₀ + ∑ q ∈ Finset.univ.erase q₀, c q :=
    (Finset.add_sum_erase Finset.univ c (Finset.mem_univ q₀)).symm
  have htail : r - 1 ≤ ∑ q ∈ Finset.univ.erase q₀, c q := by
    have hcard : (Finset.univ.erase q₀).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ, Fintype.card_fin]
    calc
      r - 1 = ∑ _q ∈ Finset.univ.erase q₀, 1 := by simp [hcard]
      _ ≤ ∑ q ∈ Finset.univ.erase q₀, c q := Finset.sum_le_sum fun q _ ↦ hc q
  have hrpos : 0 < r := Nat.zero_lt_of_lt q₀.isLt
  omega

/-- If an SD4 sea dragon `sd4Graph n k r c` has positive stem lengths satisfying
`∑ q, c q = r`, then it is isomorphic to the SD2 sea dragon `sd2Graph n k r`. -/
@[nolint defsWithUnderscore]
def sd4GraphIsoSd2Graph {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ}
    (hc : ∀ q, 0 < c q) (hrd : ∑ q : Fin r, c q = r) :
    sd4Graph n k r c ≃g sd2Graph n k r where
  toFun := Sum.map id fun x ↦ x.1
  invFun := Sum.map id fun j ↦ ⟨j, ⟨0, hc j⟩⟩
  left_inv v := by
    rcases v with i | ⟨q, y⟩
    · rfl
    · have hcq : c q = 1 := sd4_stem_length_eq_one_of_sum_eq hc hrd q
      have hy0 : y.val = 0 := by
        have := y.isLt
        omega
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hy0.symm)))
  right_inv v := by
    rcases v with i | j <;> rfl
  map_rel_iff' := by
    intro u v
    rcases u with i | ⟨q₁, y₁⟩ <;> rcases v with j | ⟨q₂, y₂⟩
    · simp
    · have hcq : c q₂ = 1 := sd4_stem_length_eq_one_of_sum_eq hc hrd q₂
      have hy0 : y₂.val = 0 := by
        have := y₂.isLt
        omega
      simp [hcq, hy0]
    · have hcq : c q₁ = 1 := sd4_stem_length_eq_one_of_sum_eq hc hrd q₁
      have hy0 : y₁.val = 0 := by
        have := y₁.isLt
        omega
      simp [hcq, hy0]
    · constructor
      · intro h
        exact absurd h (sd2Graph_adj_inr_inr _ _)
      · intro h
        rw [sd4Graph_adj_inr_inr] at h
        rcases h with ⟨hq, hstep⟩
        subst hq
        have hcq : c q₁ = 1 := sd4_stem_length_eq_one_of_sum_eq hc hrd q₁
        have hy1 : y₁.val = 0 := by have := y₁.isLt; omega
        have hy2 : y₂.val = 0 := by have := y₂.isLt; omega
        omega

@[simp]
theorem sd4GraphIsoSd2Graph_apply_inl {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ}
    (hc : ∀ q, 0 < c q) (hrd : ∑ q : Fin r, c q = r) (i : Fin n) :
    sd4GraphIsoSd2Graph (n := n) (k := k) hc hrd (.inl i) = .inl i := by
  rfl

@[simp]
theorem sd4GraphIsoSd2Graph_apply_inr {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ}
    (hc : ∀ q, 0 < c q) (hrd : ∑ q : Fin r, c q = r) (x : Σ i : Fin r, Fin (c i)) :
    sd4GraphIsoSd2Graph (n := n) (k := k) hc hrd (.inr x) = .inr x.1 := by
  rfl

@[simp]
theorem sd4GraphIsoSd2Graph_symm_apply_inl {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ}
    (hc : ∀ q, 0 < c q) (hrd : ∑ q : Fin r, c q = r) (i : Fin n) :
    (sd4GraphIsoSd2Graph (n := n) (k := k) hc hrd).symm (.inl i) = .inl i := by
  rfl

@[simp]
theorem sd4GraphIsoSd2Graph_symm_apply_inr {n : ℕ} {k : Fin n} {r : ℕ} {c : Fin r → ℕ}
    (hc : ∀ q, 0 < c q) (hrd : ∑ q : Fin r, c q = r) (j : Fin r) :
    (sd4GraphIsoSd2Graph (n := n) (k := k) hc hrd).symm (.inr j) =
      .inr ⟨j, ⟨0, hc j⟩⟩ := by
  rfl

/-- **SD3 sea dragon graph `T(n, k^{(c)})`**: spine `pathGraph n` on `.inl : Fin n → _`, with
a single stem `pathGraph c` on `.inr : Fin c → _` attached to `.inl k` at `.inr ⟨c - 1, _⟩`
(and `.inr ⟨0, _⟩` as the degree-`1` leaf when `0 < c`). -/
@[nolint defsWithUnderscore]
def sd3Graph (n : ℕ) (k : Fin n) (c : ℕ) : SimpleGraph (Fin n ⊕ Fin c) where
  Adj u v := match u, v with
    | .inl i, .inl j => (pathGraph n).Adj i j
    | .inl i, .inr y => i = k ∧ y.val + 1 = c
    | .inr x, .inl j => j = k ∧ x.val + 1 = c
    | .inr x, .inr y => (pathGraph c).Adj x y
  symm := ⟨fun u v h ↦ by
    rcases u with i | x <;> rcases v with j | y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | x
    · exact (pathGraph n).loopless.irrefl i h
    · exact (pathGraph c).loopless.irrefl x h⟩

/-- Adjacency of two spine vertices in `sd3Graph`. -/
@[simp]
theorem sd3Graph_adj_inl_inl {n : ℕ} {k : Fin n} {c : ℕ} (i j : Fin n) :
    (sd3Graph n k c).Adj (.inl i) (.inl j) ↔ (pathGraph n).Adj i j := by
  rfl

/-- Adjacency between a spine vertex and a stem vertex in `sd3Graph`. -/
@[simp]
theorem sd3Graph_adj_inl_inr {n : ℕ} {k : Fin n} {c : ℕ} (i : Fin n) (y : Fin c) :
    (sd3Graph n k c).Adj (.inl i) (.inr y) ↔ i = k ∧ y.val + 1 = c := by
  rfl

/-- Adjacency between a stem vertex and a spine vertex in `sd3Graph`. -/
@[simp]
theorem sd3Graph_adj_inr_inl {n : ℕ} {k : Fin n} {c : ℕ} (x : Fin c) (j : Fin n) :
    (sd3Graph n k c).Adj (.inr x) (.inl j) ↔ j = k ∧ x.val + 1 = c := by
  rfl

/-- Adjacency of two stem vertices in `sd3Graph`. -/
@[simp]
theorem sd3Graph_adj_inr_inr {n : ℕ} {k : Fin n} {c : ℕ} (x y : Fin c) :
    (sd3Graph n k c).Adj (.inr x) (.inr y) ↔ (pathGraph c).Adj x y := by
  rfl

@[nolint defsWithUnderscore]
instance (n : ℕ) (k : Fin n) (c : ℕ) : DecidableRel (sd3Graph n k c).Adj
  | .inl i, .inl j => decidable_of_iff' _ (sd3Graph_adj_inl_inl i j)
  | .inl i, .inr y => decidable_of_iff' _ (sd3Graph_adj_inl_inr i y)
  | .inr x, .inl j => decidable_of_iff' _ (sd3Graph_adj_inr_inl x j)
  | .inr x, .inr y => decidable_of_iff' _ (sd3Graph_adj_inr_inr x y)

/-- Canonical isomorphism identifying `sd3Graph n k c` with `sd4Graph n k 1 (fun _ ↦ c)`. -/
@[nolint defsWithUnderscore]
def sd3GraphIsoSd4Graph (n : ℕ) (k : Fin n) (c : ℕ) :
    sd3Graph n k c ≃g sd4Graph n k 1 (fun _ ↦ c) where
  toFun := Sum.map id fun y ↦ ⟨0, y⟩
  invFun := Sum.map id fun x ↦ x.2
  left_inv v := by rcases v with i | y <;> rfl
  right_inv v := by
    rcases v with i | ⟨q, y⟩
    · rfl
    · have hq : q = 0 := Subsingleton.elim q 0
      subst hq
      rfl
  map_rel_iff' := by
    intro u v
    rcases u with i | x <;> rcases v with j | y
    · simp
    · simp
    · simp
    · simp [pathGraph_adj]

@[simp]
theorem sd3GraphIsoSd4Graph_apply_inl (n : ℕ) (k : Fin n) (c : ℕ) (i : Fin n) :
    sd3GraphIsoSd4Graph n k c (.inl i) = .inl i := by
  rfl

@[simp]
theorem sd3GraphIsoSd4Graph_apply_inr (n : ℕ) (k : Fin n) (c : ℕ) (y : Fin c) :
    sd3GraphIsoSd4Graph n k c (.inr y) = .inr ⟨0, y⟩ := by
  rfl

@[simp]
theorem sd3GraphIsoSd4Graph_symm_apply_inl (n : ℕ) (k : Fin n) (c : ℕ) (i : Fin n) :
    (sd3GraphIsoSd4Graph n k c).symm (.inl i) = .inl i := by
  rfl

@[simp]
theorem sd3GraphIsoSd4Graph_symm_apply_inr (n : ℕ) (k : Fin n) (c : ℕ)
    (x : Σ _ : Fin 1, Fin c) :
    (sd3GraphIsoSd4Graph n k c).symm (.inr x) = .inr x.2 := by
  rfl

/-- Every `sd3Graph n k c` is connected. -/
theorem connected_sd3Graph (n : ℕ) (k : Fin n) (c : ℕ) : (sd3Graph n k c).Connected :=
  (sd3GraphIsoSd4Graph n k c).connected_iff.mpr (connected_sd4Graph n k 1 _)

/-- Every `sd3Graph n k c` is a tree. -/
theorem isTree_sd3Graph (n : ℕ) (k : Fin n) (c : ℕ) : (sd3Graph n k c).IsTree :=
  (sd3GraphIsoSd4Graph n k c).isTree_iff.mpr (isTree_sd4Graph n k 1 _)

/-- Every `sd3Graph n k c` is a sea dragon. -/
theorem isSeaDragon_sd3Graph (n : ℕ) (k : Fin n) (c : ℕ) : IsSeaDragon (sd3Graph n k c) :=
  (Iso.isSeaDragon_iff (sd3GraphIsoSd4Graph n k c)).mpr (isSeaDragon_sd4Graph n k 1 _)

/-- In `sd3Graph n k c` with `0 < c`, the branch vertices `fun j ↦ .inr j` form a stem of length
`c` attached to `.inl k`. -/
theorem sd3Stem_isStem {n : ℕ} {k : Fin n} {c : ℕ} (hc : 0 < c) :
    IsStem (sd3Graph n k c) c Sum.inr (.inl k) := by
  have hstem := (sd4Stem_isStem (n := n) (k := k) (r := 1) (c := fun _ ↦ c) 0 hc).map
    (sd3GraphIsoSd4Graph n k c).symm
  have hfun : (⇑(sd3GraphIsoSd4Graph n k c).symm ∘ fun j : Fin c ↦
      (Sum.inr ⟨0, j⟩ : Fin n ⊕ (Σ _ : Fin 1, Fin c))) = Sum.inr := by
    ext j
    simp
  rw [hfun, sd3GraphIsoSd4Graph_symm_apply_inl] at hstem
  exact hstem

end SD2AndSD3

end Papers.arxiv_2604_23379

end
