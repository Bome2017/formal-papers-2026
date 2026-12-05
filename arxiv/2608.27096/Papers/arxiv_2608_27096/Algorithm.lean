module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Giordano Da Lozzo, Petr
   Hliněný, Michael Kaufmann, "Product Structure Meets Track Layouts", arXiv:2608.27096,
   https://arxiv.org/abs/2608.27096. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27096.ProductBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Functional Specification and Correctness of Algorithm 1

This module formalizes Algorithm 1 (`\label{alg:path-track-layout}`, `main.tex:478-509`), its
lexicographic order characterization (`main.tex:515-531`), its specializations to Lemma 1 and
Lemma 3 (`main.tex:511`), and the two-stage algorithm supporting Theorem 1 (`main.tex:534-540`) of
Michael A. Bekos, Giordano Da Lozzo, Petr Hliněný, and Michael Kaufmann,
*Product Structure Meets Track Layouts* (`arXiv:2608.27096`).

## Main definitions

- `OrderedTrackLists`: representation of a `t`-track partition `{(T_a, ≺_a) : 0 ≤ a < t}` of
  `Fin m` by ordered vertex lists, with round-trip conversion to `TrackLayout`
  (`OrderedTrackLists.toTrackLayout`, `TrackLayout.toOrderedTrackLists`).
- `vertexList` (`C_y`), `bucket` (`B_{i,a}`), `activeTracks` (`𝒜_i`), `algPathTrackLayout`
  (`L_ℓ`): functional realization of every phase of Algorithm 1.
- `compressCompleteIndex`, `algCompleteTrackLists`, `algCompleteOrderedLists`: empty-track
  elimination specializing Algorithm 1 at `p = r`, `h = r - 1` to `r * t` tracks (`L511`, `L538`).
- `algTwoStageTrackLayout`: the two-stage construction for `G ⊆ P^h ⊠ D` with `D ⊆ K_r ⊠ H`
  (`L534-540`).

## Main results

- `OrderedTrackLists.sum_length_eq`, `OrderedTrackLists.tracks_le_of_nonempty`: total vertex count
  `∑_a |T_a| = m` and `t ≤ m` when all tracks are nonempty (`L532`).
- `algPathTrackLayoutOrderedLists`: Algorithm 1 produces a valid `OrderedTrackLists` partition of
  `Fin n` with exact track membership `v ∈ L_ℓ ↔ ℓ = t_Ψ(v)` (`L520-522`).
- `algPathTrackLayout_idxOf_lt_iff`: exact lexicographic order equivalence on each output track
  `L_ℓ` (`L531`).
- `algPathTrackLayoutToTrackLayout`: Algorithm 1 outputs a valid `(2h + 1) * t`-track layout of
  every `G ⊆ P^h ⊠ H`.
- `algTwoStageTrackLayout`: the two-stage algorithm outputs a valid `(2h + 1) * r * t`-track
  layout of `G ⊆ P^h ⊠ D` with `D ⊆ K_r ⊠ H`.
-/

public section

open scoped SimpleGraph

namespace Papers.arxiv_2608_27096

/-! ### 1. List-Index Ordering Helpers -/

section ListHelpers

/-- `idxOf` commutes with `List.map` along an injective function. -/
private theorem idxOf_map_of_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (l : List α) {f : α → β} (hf : Function.Injective f) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    by_cases hxa : x = a
    · subst hxa; simp
    · have hfne : f x ≠ f a := fun h ↦ hxa (hf h)
      simp only [List.map_cons, List.idxOf_cons_ne _ hfne, List.idxOf_cons_ne _ hxa, ih]

/-- Position of an element in a `flatMap` of pairwise-disjoint lists compares lexicographically by
outer block position and inner position. -/
private theorem idxOf_flatMap_lt_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {xs : List α} {f : α → List β}
    (hxs : xs.Nodup) (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ z, z ∈ f a → z ∉ f b)
    {a₁ a₂ : α} (ha₁ : a₁ ∈ xs) (ha₂ : a₂ ∈ xs) {z₁ z₂ : β}
    (hz₁ : z₁ ∈ f a₁) (hz₂ : z₂ ∈ f a₂) :
    (xs.flatMap f).idxOf z₁ < (xs.flatMap f).idxOf z₂ ↔
      xs.idxOf a₁ < xs.idxOf a₂ ∨ (a₁ = a₂ ∧ (f a₁).idxOf z₁ < (f a₁).idxOf z₂) := by
  induction xs with
  | nil => simp at ha₁
  | cons x tl ih =>
    rw [List.nodup_cons] at hxs
    obtain ⟨hx_not_mem, htl_nodup⟩ := hxs
    have hdisj_tl : ∀ a ∈ tl, ∀ b ∈ tl, a ≠ b → ∀ z, z ∈ f a → z ∉ f b :=
      fun a ha b hb hab z hz ↦ hdisj a (List.mem_cons_of_mem x ha)
        b (List.mem_cons_of_mem x hb) hab z hz
    simp only [List.flatMap_cons]
    have hnot_in_fx : ∀ {a : α} {z : β}, a ∈ tl → z ∈ f a → z ∉ f x := by
      intro a z ha hz hzx
      have hax : a ≠ x := fun h ↦ hx_not_mem (h ▸ ha)
      exact hdisj a (List.mem_cons_of_mem x ha) x List.mem_cons_self hax z hz hzx
    rcases List.mem_cons.mp ha₁ with rfl | ha₁' <;>
      rcases List.mem_cons.mp ha₂ with rfl | ha₂'
    · rw [List.idxOf_append_of_mem hz₁, List.idxOf_append_of_mem hz₂]
      simp
    · have hz₂_not : z₂ ∉ f a₁ := hnot_in_fx ha₂' hz₂
      rw [List.idxOf_append_of_mem hz₁, List.idxOf_append_of_notMem hz₂_not]
      have hlt_len : (f a₁).idxOf z₁ < (f a₁).length := List.idxOf_lt_length_of_mem hz₁
      have hidx_a₁ : (a₁ :: tl).idxOf a₁ = 0 := List.idxOf_cons_self
      have hne : a₁ ≠ a₂ := fun h ↦ hx_not_mem (h ▸ ha₂')
      have hidx_a₂ : (a₁ :: tl).idxOf a₂ = tl.idxOf a₂ + 1 := List.idxOf_cons_ne _ hne
      rw [hidx_a₁, hidx_a₂]
      simp only [hne, false_and, or_false]
      omega
    · have hz₁_not : z₁ ∉ f a₂ := hnot_in_fx ha₁' hz₁
      rw [List.idxOf_append_of_notMem hz₁_not, List.idxOf_append_of_mem hz₂]
      have hlt_len : (f a₂).idxOf z₂ < (f a₂).length := List.idxOf_lt_length_of_mem hz₂
      have hidx_a₂ : (a₂ :: tl).idxOf a₂ = 0 := List.idxOf_cons_self
      have hne : a₂ ≠ a₁ := fun h ↦ hx_not_mem (h ▸ ha₁')
      have hidx_a₁ : (a₂ :: tl).idxOf a₁ = tl.idxOf a₁ + 1 := List.idxOf_cons_ne _ hne
      rw [hidx_a₁, hidx_a₂]
      simp only [hne.symm, false_and, or_false]
      omega
    · have hz₁_not : z₁ ∉ f x := hnot_in_fx ha₁' hz₁
      have hz₂_not : z₂ ∉ f x := hnot_in_fx ha₂' hz₂
      rw [List.idxOf_append_of_notMem hz₁_not, List.idxOf_append_of_notMem hz₂_not]
      have hne₁ : x ≠ a₁ := fun h ↦ hx_not_mem (h ▸ ha₁')
      have hne₂ : x ≠ a₂ := fun h ↦ hx_not_mem (h ▸ ha₂')
      rw [List.idxOf_cons_ne _ hne₁, List.idxOf_cons_ne _ hne₂]
      rw [Nat.add_lt_add_iff_left, Nat.succ_lt_succ_iff]
      exact ih htl_nodup hdisj_tl ha₁' ha₂'

/-- `idxOf` on `List.finRange n` equals `i.val`. -/
private theorem idxOf_finRange {n : ℕ} (i : Fin n) : (List.finRange n).idxOf i = i.val := by
  have hlt : (List.finRange n).idxOf i < (List.finRange n).length :=
    List.idxOf_lt_length_of_mem (List.mem_finRange i)
  have hget : (List.finRange n)[(List.finRange n).idxOf i]'hlt = i := List.getElem_idxOf hlt
  simp only [List.getElem_finRange] at hget
  exact congrArg Fin.val hget

/-- `Nodup` of `xs.flatMap f` when `xs` is `Nodup`, each `f a` is `Nodup`, and distinct `f a, f b`
are disjoint. -/
private theorem nodup_flatMap_of_disjoint {α β : Type*} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ z, z ∈ f a → z ∉ f b) :
    (xs.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  induction xs with
  | nil => simp
  | cons x tl ih =>
    rw [List.nodup_cons] at hxs
    rw [List.pairwise_cons]
    refine ⟨fun b hb z hzx hzb ↦
      hdisj x List.mem_cons_self b (List.mem_cons_of_mem x hb)
        (fun h ↦ hxs.1 (h ▸ hb)) z hzx hzb,
      ih hxs.2 (fun a ha ↦ hf a (List.mem_cons_of_mem x ha))
        (fun a ha b hb hab z hz ↦ hdisj a (List.mem_cons_of_mem x ha)
          b (List.mem_cons_of_mem x hb) hab z hz)⟩

end ListHelpers

/-! ### 2. Ordered Track-List Representation -/

section OrderedTrackLists

/-- A `t`-track ordered-list partition `{(T_a, ≺_a) : 0 ≤ a < t}` of the vertex set `Fin m`. -/
structure OrderedTrackLists (m t : ℕ) where
  /-- Ordered list of vertices on track `a`. -/
  tracks : Fin t → List (Fin m)
  /-- No track list contains duplicate vertices. -/
  nodup : ∀ a : Fin t, (tracks a).Nodup
  /-- Distinct tracks have disjoint vertex lists. -/
  disjoint : ∀ {a b : Fin t}, a ≠ b → ∀ y : Fin m, y ∈ tracks a → y ∉ tracks b
  /-- Every vertex `y : Fin m` appears on some track. -/
  cover : ∀ y : Fin m, ∃ a : Fin t, y ∈ tracks a

/-- The unique track index `t_L(y) : Fin t` containing `y : Fin m`. -/
def OrderedTrackLists.trackOf {m t : ℕ} (T : OrderedTrackLists m t) (y : Fin m) : Fin t :=
  match h : (List.finRange t).find? (fun a ↦ decide (y ∈ T.tracks a)) with
  | some a => a
  | none =>
    False.elim <| by
      obtain ⟨a, ha⟩ := T.cover y
      have hmem : a ∈ List.finRange t := List.mem_finRange a
      have hnone := List.find?_eq_none.mp h a hmem
      simp [ha] at hnone

/-- Every vertex belongs to the track returned by `T.trackOf`. -/
theorem OrderedTrackLists.mem_tracks_trackOf {m t : ℕ} (T : OrderedTrackLists m t) (y : Fin m) :
    y ∈ T.tracks (T.trackOf y) := by
  unfold trackOf
  split
  · rename_i a ha
    have hpred := List.find?_some ha
    exact of_decide_eq_true hpred
  · rename_i h
    exfalso
    obtain ⟨a, ha⟩ := T.cover y
    have hnone := List.find?_eq_none.mp h a (List.mem_finRange a)
    simp [ha] at hnone

/-- Membership characterization: `y ∈ T.tracks a ↔ T.trackOf y = a`. -/
theorem OrderedTrackLists.mem_tracks_iff {m t : ℕ} (T : OrderedTrackLists m t) {a : Fin t}
    {y : Fin m} : y ∈ T.tracks a ↔ T.trackOf y = a := by
  constructor
  · intro hy
    by_contra hne
    exact T.disjoint hne y (T.mem_tracks_trackOf y) hy
  · rintro rfl
    exact T.mem_tracks_trackOf y

/-- The sum of lengths of all track lists equals `m`. -/
theorem OrderedTrackLists.sum_length_eq {m t : ℕ} (T : OrderedTrackLists m t) :
    ∑ a : Fin t, (T.tracks a).length = m := by
  have hnodup : ((List.finRange t).flatMap T.tracks).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ ↦ T.nodup a, ?_⟩
    exact (List.nodup_finRange t).imp fun hab y hya hyb ↦ T.disjoint hab y hya hyb
  have hperm : ((List.finRange t).flatMap T.tracks).Perm (List.finRange m) := by
    refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange m)).mpr fun y ↦ ?_
    simp only [List.mem_flatMap, List.mem_finRange, true_and, iff_true]
    exact T.cover y
  have hlen := hperm.length_eq
  rw [List.length_flatMap, List.length_finRange] at hlen
  simpa [Fin.sum_univ_def] using hlen

/-- If every track is nonempty, then `t ≤ m`. -/
theorem OrderedTrackLists.tracks_le_of_nonempty {m t : ℕ} (T : OrderedTrackLists m t)
    (hne : ∀ a : Fin t, T.tracks a ≠ []) : t ≤ m := by
  have hle : ∑ _a : Fin t, 1 ≤ ∑ a : Fin t, (T.tracks a).length :=
    Finset.sum_le_sum fun a _ ↦ List.length_pos_iff.mpr (hne a)
  simpa [T.sum_length_eq] using hle

/-- Constructive `TrackAssignment` induced by an `OrderedTrackLists` partition with proper
coloring. -/
def OrderedTrackLists.toTrackAssignment {m t : ℕ} (T : OrderedTrackLists m t)
    (H : SimpleGraph (Fin m)) (hvalid : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v) :
    TrackAssignment H t where
  track := T.trackOf
  valid := hvalid
  order a :=
    @LinearOrder.lift' {y : Fin m // T.trackOf y = a} ℕ inferInstance
      (fun x ↦ (T.tracks a).idxOf x.1)
      (fun x₁ x₂ heq ↦ by
        have hx₁ : x₁.1 ∈ T.tracks a := T.mem_tracks_iff.mpr x₁.2
        have hx₂ : x₂.1 ∈ T.tracks a := T.mem_tracks_iff.mpr x₂.2
        have hlt₁ : (T.tracks a).idxOf x₁.1 < (T.tracks a).length :=
          List.idxOf_lt_length_of_mem hx₁
        have hlt₂ : (T.tracks a).idxOf x₂.1 < (T.tracks a).length :=
          List.idxOf_lt_length_of_mem hx₂
        have hg₁ : (T.tracks a)[(T.tracks a).idxOf x₁.1]'hlt₁ = x₁.1 :=
          List.getElem_idxOf hlt₁
        have hg₂ : (T.tracks a)[(T.tracks a).idxOf x₂.1]'hlt₂ = x₂.1 :=
          List.getElem_idxOf hlt₂
        apply Subtype.ext
        rw [← hg₁, ← hg₂]
        congr 1)

/-- Track function of `T.toTrackAssignment`. -/
@[simp]
theorem OrderedTrackLists.toTrackAssignment_track {m t : ℕ} (T : OrderedTrackLists m t)
    (H : SimpleGraph (Fin m))
    (hvalid : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v) (y : Fin m) :
    (T.toTrackAssignment H hvalid).track y = T.trackOf y := by
  rfl

/-- Strict track order in `T.toTrackAssignment` is comparison of list indices `idxOf`. -/
theorem OrderedTrackLists.toTrackAssignment_lt_iff {m t : ℕ} (T : OrderedTrackLists m t)
    (H : SimpleGraph (Fin m))
    (hvalid : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    {a : Fin t} (u v : {y : Fin m // (T.toTrackAssignment H hvalid).track y = a}) :
    (T.toTrackAssignment H hvalid).lt u v ↔
      (T.tracks a).idxOf u.1 < (T.tracks a).idxOf v.1 := by
  rfl

/-- Convert an `OrderedTrackLists` representation with proper coloring and no X-crossings into a
`TrackLayout`. -/
def OrderedTrackLists.toTrackLayout {m t : ℕ} (T : OrderedTrackLists m t)
    (H : SimpleGraph (Fin m)) (hvalid : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    (hnoX : ¬ (T.toTrackAssignment H hvalid).HasXCrossing) : TrackLayout H t where
  toTrackAssignment := T.toTrackAssignment H hvalid
  no_xCrossing := hnoX

/-- Track function of `T.toTrackLayout`. -/
@[simp]
theorem OrderedTrackLists.toTrackLayout_track {m t : ℕ} (T : OrderedTrackLists m t)
    (H : SimpleGraph (Fin m)) (hvalid : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    (hnoX : ¬ (T.toTrackAssignment H hvalid).HasXCrossing) (y : Fin m) :
    (T.toTrackLayout H hvalid hnoX).track y = T.trackOf y := by
  rfl

/-- Strict order of `T.toTrackLayout` is comparison of list indices `idxOf`. -/
theorem OrderedTrackLists.toTrackLayout_lt_iff {m t : ℕ} (T : OrderedTrackLists m t)
    (H : SimpleGraph (Fin m)) (hvalid : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    (hnoX : ¬ (T.toTrackAssignment H hvalid).HasXCrossing) {a : Fin t}
    (u v : {y : Fin m // (T.toTrackLayout H hvalid hnoX).track y = a}) :
    (T.toTrackLayout H hvalid hnoX).lt u v ↔
      (T.tracks a).idxOf u.1 < (T.tracks a).idxOf v.1 := by
  rfl

/-- The track fiber `{y : Fin m // L.track y = a}` sorted by `L.order a`. -/
private def sortedFiber {m t : ℕ} {H : SimpleGraph (Fin m)} (L : TrackLayout H t) (a : Fin t) :
    List {y : Fin m // L.track y = a} :=
  let r : {y : Fin m // L.track y = a} → {y : Fin m // L.track y = a} → Prop :=
    @LE.le _ (L.order a).toLE
  let _ : IsTrans _ r := ⟨@le_trans _ (L.order a).toPreorder⟩
  let _ : Std.Antisymm r := ⟨@le_antisymm _ (L.order a).toPartialOrder⟩
  let _ : Std.Total r := ⟨@le_total _ (L.order a)⟩
  let _ : DecidableRel r := (L.order a).toDecidableLE
  (Finset.univ : Finset {y : Fin m // L.track y = a}).sort r

private theorem sortedFiber_spec {m t : ℕ} {H : SimpleGraph (Fin m)} (L : TrackLayout H t)
    (a : Fin t) :
    (sortedFiber L a).Nodup ∧
      (∀ u : {y : Fin m // L.track y = a}, u ∈ sortedFiber L a) ∧
      (sortedFiber L a).Pairwise (@LE.le _ (L.order a).toLE) := by
  let r : {y : Fin m // L.track y = a} → {y : Fin m // L.track y = a} → Prop :=
    @LE.le _ (L.order a).toLE
  let _ : IsTrans _ r := ⟨@le_trans _ (L.order a).toPreorder⟩
  let _ : Std.Antisymm r := ⟨@le_antisymm _ (L.order a).toPartialOrder⟩
  let _ : Std.Total r := ⟨@le_total _ (L.order a)⟩
  let _ : DecidableRel r := (L.order a).toDecidableLE
  exact ⟨Finset.sort_nodup _ r, fun u ↦ (Finset.mem_sort r).mpr (Finset.mem_univ u),
    Finset.pairwise_sort _ r⟩

private theorem sortedFiber_nodup {m t : ℕ} {H : SimpleGraph (Fin m)} (L : TrackLayout H t)
    (a : Fin t) : (sortedFiber L a).Nodup :=
  (sortedFiber_spec L a).1

private theorem mem_sortedFiber {m t : ℕ} {H : SimpleGraph (Fin m)} (L : TrackLayout H t)
    {a : Fin t} (u : {y : Fin m // L.track y = a}) : u ∈ sortedFiber L a :=
  (sortedFiber_spec L a).2.1 u

private theorem sortedFiber_pairwise {m t : ℕ} {H : SimpleGraph (Fin m)} (L : TrackLayout H t)
    (a : Fin t) : (sortedFiber L a).Pairwise (@LE.le _ (L.order a).toLE) :=
  (sortedFiber_spec L a).2.2

/-- Convert any `TrackLayout H t` on `Fin m` into an `OrderedTrackLists m t` by sorting each track
fiber according to `L.order a`. -/
def TrackLayout.toOrderedTrackLists {m t : ℕ} {H : SimpleGraph (Fin m)}
    (L : TrackLayout H t) : OrderedTrackLists m t where
  tracks a := (sortedFiber L a).map Subtype.val
  nodup a := (sortedFiber_nodup L a).map Subtype.val_injective
  disjoint := by
    intro a b hab y hya hyb
    rw [List.mem_map] at hya hyb
    obtain ⟨⟨z₁, h1⟩, _, rfl⟩ := hya
    obtain ⟨⟨z₂, h2⟩, _, heq⟩ := hyb
    dsimp only at heq
    subst heq
    exact hab (h1.symm.trans h2)
  cover y := ⟨L.track y, List.mem_map.mpr ⟨⟨y, rfl⟩, mem_sortedFiber L ⟨y, rfl⟩, rfl⟩⟩

/-- `L.toOrderedTrackLists` preserves track indices. -/
@[simp]
theorem TrackLayout.toOrderedTrackLists_trackOf {m t : ℕ} {H : SimpleGraph (Fin m)}
    (L : TrackLayout H t) (y : Fin m) :
    L.toOrderedTrackLists.trackOf y = L.track y := by
  rw [← OrderedTrackLists.mem_tracks_iff]
  exact List.mem_map.mpr ⟨⟨y, rfl⟩, mem_sortedFiber L ⟨y, rfl⟩, rfl⟩

/-- `L.toOrderedTrackLists` preserves the strict track order `L.lt`. -/
theorem TrackLayout.toOrderedTrackLists_idxOf_lt_iff {m t : ℕ} {H : SimpleGraph (Fin m)}
    (L : TrackLayout H t) {a : Fin t} (u v : {y : Fin m // L.track y = a}) :
    (L.toOrderedTrackLists.tracks a).idxOf u.1 < (L.toOrderedTrackLists.tracks a).idxOf v.1 ↔
      L.lt u v := by
  set s := sortedFiber L a
  have hsorted : s.Pairwise (@LE.le _ (L.order a).toLE) := sortedFiber_pairwise L a
  have hu : u ∈ s := mem_sortedFiber L u
  have hv : v ∈ s := mem_sortedFiber L v
  have hidx_u : (s.map Subtype.val).idxOf u.1 = s.idxOf u :=
    idxOf_map_of_injective s Subtype.val_injective u
  have hidx_v : (s.map Subtype.val).idxOf v.1 = s.idxOf v :=
    idxOf_map_of_injective s Subtype.val_injective v
  have htr : L.toOrderedTrackLists.tracks a = s.map Subtype.val := rfl
  rw [htr, hidx_u, hidx_v]
  have hlu : s.idxOf u < s.length := List.idxOf_lt_length_of_mem hu
  have hlv : s.idxOf v < s.length := List.idxOf_lt_length_of_mem hv
  constructor
  · intro hlt
    have hle : @LE.le _ (L.order a).toLE (s[s.idxOf u]'hlu) (s[s.idxOf v]'hlv) :=
      List.pairwise_iff_getElem.mp hsorted (s.idxOf u) (s.idxOf v) hlu hlv hlt
    rw [List.getElem_idxOf hlu, List.getElem_idxOf hlv] at hle
    have hne : u ≠ v := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
    exact @lt_of_le_of_ne _ (L.order a).toPartialOrder u v hle hne
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have huv : u = v := by
        rw [← List.getElem_idxOf hlu, ← List.getElem_idxOf hlv]
        congr 1
        exact heq.symm
      exact L.lt_irrefl v (huv ▸ hlt)
    · have hle : @LE.le _ (L.order a).toLE (s[s.idxOf v]'hlv) (s[s.idxOf u]'hlu) :=
        List.pairwise_iff_getElem.mp hsorted (s.idxOf v) (s.idxOf u) hlv hlu hgt
      rw [List.getElem_idxOf hlu, List.getElem_idxOf hlv] at hle
      exact @not_lt_of_ge _ (L.order a).toPreorder v u hle hlt

end OrderedTrackLists

/-! ### 3. Algorithm 1 -/

section Algorithm1

/-- Phase 1 of Algorithm 1 (`L491-496`, `L527`): for each vertex `y ∈ V(H)`, construct the list
`C_y = {v ∈ V(G) : v.y = y}` in vertex scan order. -/
def vertexList {n m : ℕ} (vy : Fin n → Fin m) (y : Fin m) : List (Fin n) :=
  (List.finRange n).filter fun v ↦ decide (vy v = y)

/-- Unfolding lemma for `vertexList` across module boundaries. -/
theorem vertexList_eq_filter {n m : ℕ} (vy : Fin n → Fin m) (y : Fin m) :
    vertexList vy y = (List.finRange n).filter fun v ↦ decide (vy v = y) := by
  rfl

/-- Membership in `C_y`: `v ∈ vertexList vy y ↔ vy v = y`. -/
theorem mem_vertexList_iff {n m : ℕ} (vy : Fin n → Fin m) {y : Fin m} {v : Fin n} :
    v ∈ vertexList vy y ↔ vy v = y := by
  simp [vertexList]

/-- Phase 2 of Algorithm 1 (`L497-500`, `L524-529`): the bucket
`B_{i,a} = {v ∈ V(G) : v.x = x_i ∧ t_L(v.y) = a}`, ordered by scanning `y ∈ T_a` according to
`≺_a` and appending `v ∈ C_y` with `v.x = x_i`. -/
def bucket {p m t n : ℕ} (tracksH : Fin t → List (Fin m)) (vx : Fin n → Fin p)
    (vy : Fin n → Fin m) (i : Fin p) (a : Fin t) : List (Fin n) :=
  (tracksH a).flatMap fun y ↦ (vertexList vy y).filter fun v ↦ decide (vx v = i)

/-- Unfolding lemma for `bucket` across module boundaries. -/
theorem bucket_eq_flatMap {p m t n : ℕ} (tracksH : Fin t → List (Fin m)) (vx : Fin n → Fin p)
    (vy : Fin n → Fin m) (i : Fin p) (a : Fin t) :
    bucket tracksH vx vy i a =
      (tracksH a).flatMap fun y ↦ (vertexList vy y).filter fun v ↦ decide (vx v = i) := by
  rfl

/-- Active track list `𝒜_i` for path vertex `x_i` (`L494`, `L499`): the tracks `a` for which
bucket `B_{i,a}` is nonempty, in increasing order of `a`. -/
def activeTracks {p m t n : ℕ} (tracksH : Fin t → List (Fin m)) (vx : Fin n → Fin p)
    (vy : Fin n → Fin m) (i : Fin p) : List (Fin t) :=
  (List.finRange t).filter fun a ↦ !(bucket tracksH vx vy i a).isEmpty

/-- Unfolding lemma for `activeTracks` across module boundaries. -/
theorem activeTracks_eq_filter {p m t n : ℕ} (tracksH : Fin t → List (Fin m))
    (vx : Fin n → Fin p) (vy : Fin n → Fin m) (i : Fin p) :
    activeTracks tracksH vx vy i =
      (List.finRange t).filter fun a ↦ !(bucket tracksH vx vy i a).isEmpty := by
  rfl

/-- Phase 3 of Algorithm 1 (`L500-507`, `L529-531`): scan `i = 1, ..., p` and `a ∈ 𝒜_i`, appending
each nonempty bucket `B_{i,a}` to track `L_{(2h + 1)a + (i mod (2h + 1))}`. -/
def algPathTrackLayout {p m t n : ℕ} (h : ℕ) (tracksH : Fin t → List (Fin m))
    (vx : Fin n → Fin p) (vy : Fin n → Fin m) (ℓ : Fin ((2 * h + 1) * t)) : List (Fin n) :=
  (List.finRange p).flatMap fun i ↦
    (activeTracks tracksH vx vy i).flatMap fun a ↦
      if pathPowerTrackIndex h t i a = ℓ then bucket tracksH vx vy i a else []

/-- Unfolding lemma for `algPathTrackLayout` across module boundaries. -/
theorem algPathTrackLayout_eq_def {p m t n : ℕ} (h : ℕ) (tracksH : Fin t → List (Fin m))
    (vx : Fin n → Fin p) (vy : Fin n → Fin m) (ℓ : Fin ((2 * h + 1) * t)) :
    algPathTrackLayout h tracksH vx vy ℓ =
      (List.finRange p).flatMap fun i ↦
        (activeTracks tracksH vx vy i).flatMap fun a ↦
          if pathPowerTrackIndex h t i a = ℓ then bucket tracksH vx vy i a else [] := by
  rfl

/-- Membership in `B_{i,a}`: `v ∈ bucket tracksH vx vy i a ↔ vx v = i ∧ vy v ∈ tracksH a`. -/
theorem mem_bucket_iff {p m t n : ℕ} (tracksH : Fin t → List (Fin m)) (vx : Fin n → Fin p)
    (vy : Fin n → Fin m) {i : Fin p} {a : Fin t} {v : Fin n} :
    v ∈ bucket tracksH vx vy i a ↔ vx v = i ∧ vy v ∈ tracksH a := by
  simp only [bucket, List.mem_flatMap, List.mem_filter, mem_vertexList_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, rfl, hvx⟩
    exact ⟨hvx, hy⟩
  · rintro ⟨hvx, hvy⟩
    exact ⟨vy v, hvy, rfl, hvx⟩

/-- Characterization of when `pathPowerTrackIndex h t i a = ℓ`. -/
private theorem pathPowerTrackIndex_eq_target_iff {p t h : ℕ} {i : Fin p} {a : Fin t}
    {ℓ : Fin ((2 * h + 1) * t)} :
    pathPowerTrackIndex h t i a = ℓ ↔
      a = trackGroupIndex h t ℓ ∧ (i.val + 1) % (2 * h + 1) = ℓ.val % (2 * h + 1) := by
  constructor
  · intro heq
    have hdiv := congrArg (fun k : Fin ((2 * h + 1) * t) ↦ k.val / (2 * h + 1)) heq
    have hmod := congrArg (fun k : Fin ((2 * h + 1) * t) ↦ k.val % (2 * h + 1)) heq
    rw [pathPowerTrackIndex_div] at hdiv
    rw [pathPowerTrackIndex_mod] at hmod
    exact ⟨Fin.ext (by rw [trackGroupIndex_val]; exact hdiv), hmod⟩
  · rintro ⟨rfl, hmod⟩
    apply Fin.ext
    rw [pathPowerTrackIndex_val, trackGroupIndex_val, hmod]
    exact Nat.div_add_mod ℓ.val (2 * h + 1)

/-- Simplified form of the inner `activeTracks` flatMap for a fixed `i` and `ℓ`: only
`a = trackGroupIndex h t ℓ` can contribute, and only when `(i + 1) % (2h + 1) = ℓ % (2h + 1)`. -/
private theorem activeTracks_flatMap_eq {p m t n : ℕ} (h : ℕ)
    (tracksH : Fin t → List (Fin m)) (vx : Fin n → Fin p) (vy : Fin n → Fin m)
    (i : Fin p) (ℓ : Fin ((2 * h + 1) * t)) :
    ((activeTracks tracksH vx vy i).flatMap fun a ↦
        if pathPowerTrackIndex h t i a = ℓ then bucket tracksH vx vy i a else []) =
      if (i.val + 1) % (2 * h + 1) = ℓ.val % (2 * h + 1) then
        bucket tracksH vx vy i (trackGroupIndex h t ℓ)
      else [] := by
  by_cases hmod : (i.val + 1) % (2 * h + 1) = ℓ.val % (2 * h + 1)
  · simp only [hmod, ↓reduceIte]
    set a₀ := trackGroupIndex h t ℓ
    have hstep : ∀ (l : List (Fin t)), l.Nodup →
        (l.flatMap fun a ↦
          if pathPowerTrackIndex h t i a = ℓ then bucket tracksH vx vy i a else []) =
        if a₀ ∈ l then bucket tracksH vx vy i a₀ else [] := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hl
        simp only [List.flatMap_cons, ih hl.2, List.mem_cons]
        by_cases ha : a = a₀
        · subst ha
          have htr : pathPowerTrackIndex h t i a₀ = ℓ :=
            pathPowerTrackIndex_eq_target_iff.mpr ⟨rfl, hmod⟩
          simp only [htr, ↓reduceIte, hl.1, List.append_nil, true_or]
        · have htr : pathPowerTrackIndex h t i a ≠ ℓ := fun hc ↦
            ha (pathPowerTrackIndex_eq_target_iff.mp hc).1
          have hne' : a₀ ≠ a := Ne.symm ha
          simp only [htr, ↓reduceIte, List.nil_append, hne', false_or]
    rw [hstep (activeTracks tracksH vx vy i) ((List.nodup_finRange t).filter _)]
    by_cases hne : (bucket tracksH vx vy i a₀).isEmpty
    · have hnot : a₀ ∉ activeTracks tracksH vx vy i := by
        simp [activeTracks, hne]
      simp only [hnot, ↓reduceIte]
      exact (List.isEmpty_iff.mp hne).symm
    · have hmem : a₀ ∈ activeTracks tracksH vx vy i := by
        simp [activeTracks, hne]
      simp only [hmem, ↓reduceIte]
  · simp only [hmod, ↓reduceIte]
    rw [List.flatMap_eq_nil_iff]
    intro a _
    have htr : pathPowerTrackIndex h t i a ≠ ℓ := fun hc ↦
      hmod (pathPowerTrackIndex_eq_target_iff.mp hc).2
    simp only [htr, ↓reduceIte]

/-- Direct single-`flatMap` characterization of Algorithm 1's output track `L_ℓ`. -/
theorem algPathTrackLayout_eq_flatMap {p m t n : ℕ} (h : ℕ) (tracksH : Fin t → List (Fin m))
    (vx : Fin n → Fin p) (vy : Fin n → Fin m) (ℓ : Fin ((2 * h + 1) * t)) :
    algPathTrackLayout h tracksH vx vy ℓ =
      (List.finRange p).flatMap fun i ↦
        if (i.val + 1) % (2 * h + 1) = ℓ.val % (2 * h + 1) then
          bucket tracksH vx vy i (trackGroupIndex h t ℓ)
        else [] := by
  unfold algPathTrackLayout
  congr 1
  funext i
  exact activeTracks_flatMap_eq h tracksH vx vy i ℓ

/-- Membership in Algorithm 1's output track `L_ℓ` (`L520-522`):
`v ∈ L_ℓ ↔ ℓ = t_Ψ(v) = (2h + 1) * t_L(v.y) + ((ind_P(v.x)) mod (2h + 1))`. -/
theorem mem_algPathTrackLayout_iff {p m t n : ℕ} (h : ℕ) (T : OrderedTrackLists m t)
    (vx : Fin n → Fin p) (vy : Fin n → Fin m) {ℓ : Fin ((2 * h + 1) * t)} {v : Fin n} :
    v ∈ algPathTrackLayout h T.tracks vx vy ℓ ↔
      pathPowerTrackIndex h t (vx v) (T.trackOf (vy v)) = ℓ := by
  rw [algPathTrackLayout_eq_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hv⟩
    split_ifs at hv with hmod
    · rw [mem_bucket_iff, T.mem_tracks_iff] at hv
      obtain ⟨hvx, htr⟩ := hv
      rw [hvx, htr]
      exact pathPowerTrackIndex_eq_target_iff.mpr ⟨rfl, hmod⟩
    · simp at hv
  · intro heq
    obtain ⟨htr, hmod⟩ := pathPowerTrackIndex_eq_target_iff.mp heq
    refine ⟨vx v, List.mem_finRange _, ?_⟩
    simp only [hmod, ↓reduceIte, mem_bucket_iff, T.mem_tracks_iff, true_and]
    exact htr

/-- Each bucket `B_{i,a}` has no duplicate vertices. -/
private theorem bucket_nodup {p m t n : ℕ} (T : OrderedTrackLists m t) (vx : Fin n → Fin p)
    (vy : Fin n → Fin m) (i : Fin p) (a : Fin t) :
    (bucket T.tracks vx vy i a).Nodup := by
  refine nodup_flatMap_of_disjoint (T.nodup a)
    (fun y _ ↦ ((List.nodup_finRange n).filter _).filter _) ?_
  intro y₁ _ y₂ _ hne v hv₁ hv₂
  rw [List.mem_filter, mem_vertexList_iff] at hv₁ hv₂
  exact hne (hv₁.1.symm.trans hv₂.1)

/-- Each output track `L_ℓ` of Algorithm 1 has no duplicate vertices. -/
theorem algPathTrackLayout_nodup {p m t n : ℕ} (h : ℕ) (T : OrderedTrackLists m t)
    (vx : Fin n → Fin p) (vy : Fin n → Fin m) (ℓ : Fin ((2 * h + 1) * t)) :
    (algPathTrackLayout h T.tracks vx vy ℓ).Nodup := by
  rw [algPathTrackLayout_eq_flatMap]
  refine nodup_flatMap_of_disjoint (List.nodup_finRange p) ?_ ?_
  · intro i _
    split_ifs
    · exact bucket_nodup T vx vy i (trackGroupIndex h t ℓ)
    · exact List.nodup_nil
  · intro i₁ _ i₂ _ hne v hv₁ hv₂
    split_ifs at hv₁ hv₂
    · rw [mem_bucket_iff] at hv₁ hv₂
      exact hne (hv₁.1.symm.trans hv₂.1)
    · simp at hv₂
    · simp at hv₁
    · simp at hv₁

/-- Algorithm 1 produces a valid `OrderedTrackLists n ((2h + 1) * t)` partition of `V(G)`. -/
def algPathTrackLayoutOrderedLists {p m t n : ℕ} (h : ℕ) (T : OrderedTrackLists m t)
    (vx : Fin n → Fin p) (vy : Fin n → Fin m) : OrderedTrackLists n ((2 * h + 1) * t) where
  tracks := algPathTrackLayout h T.tracks vx vy
  nodup := algPathTrackLayout_nodup h T vx vy
  disjoint := by
    intro ℓ₁ ℓ₂ hne v h1 h2
    rw [mem_algPathTrackLayout_iff] at h1 h2
    exact hne (h1.symm.trans h2)
  cover v := ⟨pathPowerTrackIndex h t (vx v) (T.trackOf (vy v)),
    (mem_algPathTrackLayout_iff h T vx vy).mpr rfl⟩

/-- `tracks` projection of `algPathTrackLayoutOrderedLists` is `algPathTrackLayout`. -/
@[simp]
theorem algPathTrackLayoutOrderedLists_tracks {p m t n : ℕ} (h : ℕ) (T : OrderedTrackLists m t)
    (vx : Fin n → Fin p) (vy : Fin n → Fin m) :
    (algPathTrackLayoutOrderedLists h T vx vy).tracks =
      algPathTrackLayout h T.tracks vx vy := by
  rfl

/-- `trackOf` on Algorithm 1's output equals the closed-form formula `t_Ψ(v)` (`L520`). -/
@[simp]
theorem algPathTrackLayoutOrderedLists_trackOf {p m t n : ℕ} (h : ℕ) (T : OrderedTrackLists m t)
    (vx : Fin n → Fin p) (vy : Fin n → Fin m) (v : Fin n) :
    (algPathTrackLayoutOrderedLists h T vx vy).trackOf v =
      pathPowerTrackIndex h t (vx v) (T.trackOf (vy v)) := by
  rw [← OrderedTrackLists.mem_tracks_iff]
  exact (mem_algPathTrackLayout_iff h T vx vy).mpr rfl

/-- Within a bucket `B_{i,a}`, when `v ↦ (vx v, vy v)` is injective, `u` precedes `v` iff
`u.y ≺_a v.y` (`L527`). -/
theorem bucket_idxOf_lt_iff {p m t n : ℕ} (T : OrderedTrackLists m t) (vx : Fin n → Fin p)
    (vy : Fin n → Fin m) (hinj : Function.Injective (fun v ↦ (vx v, vy v)))
    {i : Fin p} {a : Fin t} {u v : Fin n}
    (hu : u ∈ bucket T.tracks vx vy i a) (hv : v ∈ bucket T.tracks vx vy i a) :
    (bucket T.tracks vx vy i a).idxOf u < (bucket T.tracks vx vy i a).idxOf v ↔
      (T.tracks a).idxOf (vy u) < (T.tracks a).idxOf (vy v) := by
  obtain ⟨hux, huy⟩ := (mem_bucket_iff T.tracks vx vy).mp hu
  obtain ⟨hvx, hvy⟩ := (mem_bucket_iff T.tracks vx vy).mp hv
  have hu_in : u ∈ (vertexList vy (vy u)).filter (fun w ↦ decide (vx w = i)) := by
    simp [mem_vertexList_iff, hux]
  have hv_in : v ∈ (vertexList vy (vy v)).filter (fun w ↦ decide (vx w = i)) := by
    simp [mem_vertexList_iff, hvx]
  have hdisj : ∀ y₁ ∈ T.tracks a, ∀ y₂ ∈ T.tracks a, y₁ ≠ y₂ →
      ∀ z, z ∈ (vertexList vy y₁).filter (fun w ↦ decide (vx w = i)) →
        z ∉ (vertexList vy y₂).filter (fun w ↦ decide (vx w = i)) := by
    intro y₁ _ y₂ _ hne z h1 h2
    rw [List.mem_filter, mem_vertexList_iff] at h1 h2
    exact hne (h1.1.symm.trans h2.1)
  unfold bucket
  rw [idxOf_flatMap_lt_iff (T.nodup a) hdisj huy hvy hu_in hv_in]
  constructor
  · rintro (hlt | ⟨heq, hlt'⟩)
    · exact hlt
    · have huv : u = v := hinj (Prod.ext (hux.trans hvx.symm) heq)
      subst huv
      exact absurd hlt' (lt_irrefl _)
  · exact Or.inl

/-- **Exact Lexicographic Order Theorem for Algorithm 1 (`main.tex:531`)**: for any two vertices
`u, v` on the same output track `L_ℓ` (when `v ↦ (vx v, vy v)` is injective), `u` precedes `v` in
`L_ℓ` if and only if `vx u < vx v`, or `vx u = vx v` and `vy u` precedes `vy v` in `T_a`. -/
theorem algPathTrackLayout_idxOf_lt_iff {p m t n : ℕ} (h : ℕ) (T : OrderedTrackLists m t)
    (vx : Fin n → Fin p) (vy : Fin n → Fin m)
    (hinj : Function.Injective (fun v ↦ (vx v, vy v)))
    {ℓ : Fin ((2 * h + 1) * t)} {u v : Fin n}
    (hu : u ∈ algPathTrackLayout h T.tracks vx vy ℓ)
    (hv : v ∈ algPathTrackLayout h T.tracks vx vy ℓ) :
    (algPathTrackLayout h T.tracks vx vy ℓ).idxOf u <
        (algPathTrackLayout h T.tracks vx vy ℓ).idxOf v ↔
      vx u < vx v ∨
      (vx u = vx v ∧
        (T.tracks (trackGroupIndex h t ℓ)).idxOf (vy u) <
          (T.tracks (trackGroupIndex h t ℓ)).idxOf (vy v)) := by
  have hu' := (mem_algPathTrackLayout_iff h T vx vy).mp hu
  have hv' := (mem_algPathTrackLayout_iff h T vx vy).mp hv
  obtain ⟨htr_u, hmod_u⟩ := pathPowerTrackIndex_eq_target_iff.mp hu'
  obtain ⟨htr_v, hmod_v⟩ := pathPowerTrackIndex_eq_target_iff.mp hv'
  let f : Fin p → List (Fin n) := fun i ↦
    if (i.val + 1) % (2 * h + 1) = ℓ.val % (2 * h + 1) then
      bucket T.tracks vx vy i (trackGroupIndex h t ℓ)
    else []
  have hdisj : ∀ i₁ ∈ List.finRange p, ∀ i₂ ∈ List.finRange p, i₁ ≠ i₂ →
      ∀ z, z ∈ f i₁ → z ∉ f i₂ := by
    intro i₁ _ i₂ _ hne z h1 h2
    dsimp only [f] at h1 h2
    split_ifs at h1 h2
    · rw [mem_bucket_iff] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
    · simp at h2
    · simp at h1
    · simp at h1
  have hu_f : u ∈ f (vx u) := by
    simp only [f, hmod_u, ↓reduceIte, mem_bucket_iff, T.mem_tracks_iff, true_and]
    exact htr_u
  have hv_f : v ∈ f (vx v) := by
    simp only [f, hmod_v, ↓reduceIte, mem_bucket_iff, T.mem_tracks_iff, true_and]
    exact htr_v
  rw [algPathTrackLayout_eq_flatMap]
  change ((List.finRange p).flatMap f).idxOf u < ((List.finRange p).flatMap f).idxOf v ↔ _
  rw [idxOf_flatMap_lt_iff (List.nodup_finRange p) hdisj (List.mem_finRange _) (List.mem_finRange _)
    hu_f hv_f, idxOf_finRange, idxOf_finRange]
  constructor
  · rintro (hlt | ⟨hvx_eq, hlt_b⟩)
    · exact Or.inl hlt
    · right
      refine ⟨hvx_eq, ?_⟩
      simp only [f, hmod_u, ↓reduceIte] at hlt_b hu_f
      have hv_f' : v ∈ bucket T.tracks vx vy (vx u) (trackGroupIndex h t ℓ) := by
        simpa only [f, ← hvx_eq, hmod_u, ↓reduceIte] using hv_f
      exact (bucket_idxOf_lt_iff T vx vy hinj hu_f hv_f').mp hlt_b
  · rintro (hlt | ⟨hvx_eq, hlt_y⟩)
    · exact Or.inl hlt
    · right
      refine ⟨hvx_eq, ?_⟩
      simp only [f, hmod_u, ↓reduceIte] at hu_f ⊢
      have hv_f' : v ∈ bucket T.tracks vx vy (vx u) (trackGroupIndex h t ℓ) := by
        simpa only [f, ← hvx_eq, hmod_u, ↓reduceIte] using hv_f
      exact (bucket_idxOf_lt_iff T vx vy hinj hu_f hv_f').mpr hlt_y

/-- **Correctness of Algorithm 1**: given a copy
`f : G.Copy (P_p^h ⊠ H)` and an ordered track-list representation `T` of a `t`-track layout of `H`,
Algorithm 1 produces a valid `(2h + 1) * t`-track layout of `G` whose track assignment and track
orders match Lemma 2's construction `Ψ`. -/
def algPathTrackLayoutToTrackLayout {p m t n : ℕ} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin m)} (h : ℕ) (f : G.Copy (graphPower (SimpleGraph.pathGraph p) h ⊠ H))
    (T : OrderedTrackLists m t)
    (hvalidH : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    (hnoXH : ¬ (T.toTrackAssignment H hvalidH).HasXCrossing) :
    TrackLayout G ((2 * h + 1) * t) := by
  let L_H : TrackLayout H t := T.toTrackLayout H hvalidH hnoXH
  let Ψ_raw := pathPowerStrongProdTrackLayout L_H p h
  let vx : Fin n → Fin p := fun v ↦ (f v).1
  let vy : Fin n → Fin m := fun v ↦ (f v).2
  let T_out : OrderedTrackLists n ((2 * h + 1) * t) := algPathTrackLayoutOrderedLists h T vx vy
  have htr_eq : ∀ v : Fin n, T_out.trackOf v = (pathPowerTrackAssignment L_H p h).track (f v) :=
    fun v ↦ by
      simp only [T_out, L_H, algPathTrackLayoutOrderedLists_trackOf,
        pathPowerTrackAssignment_track, OrderedTrackLists.toTrackLayout_track, vx, vy]
  have hvalidG : ∀ ⦃u v : Fin n⦄, G.Adj u v → T_out.trackOf u ≠ T_out.trackOf v := by
    intro u v huv
    rw [htr_eq u, htr_eq v]
    exact (pathPowerTrackAssignment L_H p h).valid (f.toHom.map_rel huv)
  refine T_out.toTrackLayout G hvalidG ?_
  rw [TrackAssignment.hasXCrossing_iff]
  rintro ⟨ℓ₁, ℓ₂, u, u', v, v', huv, hu'v', hu_lt, hv_lt⟩
  rw [OrderedTrackLists.toTrackAssignment_lt_iff] at hu_lt hv_lt
  have hinj : Function.Injective (fun w ↦ (vx w, vy w)) := fun a b hab ↦ f.injective hab
  have hu_tr : T_out.trackOf u.1 = ℓ₁ := u.2
  have hu'_tr : T_out.trackOf u'.1 = ℓ₁ := u'.2
  have hv_tr : T_out.trackOf v.1 = ℓ₂ := v.2
  have hv'_tr : T_out.trackOf v'.1 = ℓ₂ := v'.2
  have hu_mem : u.1 ∈ algPathTrackLayout h T.tracks vx vy ℓ₁ :=
    T_out.mem_tracks_iff.mpr hu_tr
  have hu'_mem : u'.1 ∈ algPathTrackLayout h T.tracks vx vy ℓ₁ :=
    T_out.mem_tracks_iff.mpr hu'_tr
  have hv_mem : v.1 ∈ algPathTrackLayout h T.tracks vx vy ℓ₂ :=
    T_out.mem_tracks_iff.mpr hv_tr
  have hv'_mem : v'.1 ∈ algPathTrackLayout h T.tracks vx vy ℓ₂ :=
    T_out.mem_tracks_iff.mpr hv'_tr
  have hu_lex := (algPathTrackLayout_idxOf_lt_iff h T vx vy hinj hu_mem hu'_mem).mp hu_lt
  have hv_lex := (algPathTrackLayout_idxOf_lt_iff h T vx vy hinj hv'_mem hv_mem).mp hv_lt
  have hu_Ψ : (pathPowerTrackAssignment L_H p h).track (f u.1) = ℓ₁ := (htr_eq u.1).symm.trans hu_tr
  have hu'_Ψ : (pathPowerTrackAssignment L_H p h).track (f u'.1) = ℓ₁ :=
    (htr_eq u'.1).symm.trans hu'_tr
  have hv_Ψ : (pathPowerTrackAssignment L_H p h).track (f v.1) = ℓ₂ := (htr_eq v.1).symm.trans hv_tr
  have hv'_Ψ : (pathPowerTrackAssignment L_H p h).track (f v'.1) = ℓ₂ :=
    (htr_eq v'.1).symm.trans hv'_tr
  have hu_lt_Ψ : (pathPowerTrackAssignment L_H p h).lt ⟨f u.1, hu_Ψ⟩ ⟨f u'.1, hu'_Ψ⟩ := by
    rw [pathPowerTrackAssignment_lt_iff]
    exact hu_lex
  have hv_lt_Ψ : (pathPowerTrackAssignment L_H p h).lt ⟨f v'.1, hv'_Ψ⟩ ⟨f v.1, hv_Ψ⟩ := by
    rw [pathPowerTrackAssignment_lt_iff]
    exact hv_lex
  have hnoX_raw : ¬ (pathPowerTrackAssignment L_H p h).HasXCrossing := by
    rw [← pathPowerStrongProdTrackLayout_toTrackAssignment]
    exact Ψ_raw.no_xCrossing
  exact hnoX_raw
    (TrackAssignment.hasXCrossing_iff.mpr ⟨ℓ₁, ℓ₂, ⟨f u.1, hu_Ψ⟩, ⟨f u'.1, hu'_Ψ⟩,
      ⟨f v.1, hv_Ψ⟩, ⟨f v'.1, hv'_Ψ⟩, f.toHom.map_rel huv, f.toHom.map_rel hu'v',
      hu_lt_Ψ, hv_lt_Ψ⟩)

/-- Track-list output of `algPathTrackLayoutToTrackLayout` agrees with `pathPowerTrackIndex`. -/
theorem algPathTrackLayoutToTrackLayout_track {p m t n : ℕ} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin m)} (h : ℕ) (f : G.Copy (graphPower (SimpleGraph.pathGraph p) h ⊠ H))
    (T : OrderedTrackLists m t)
    (hvalidH : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    (hnoXH : ¬ (T.toTrackAssignment H hvalidH).HasXCrossing) (v : Fin n) :
    (algPathTrackLayoutToTrackLayout h f T hvalidH hnoXH).track v =
      pathPowerTrackIndex h t (f v).1 (T.trackOf (f v).2) := by
  simp [algPathTrackLayoutToTrackLayout]

/-- Strict order of `algPathTrackLayoutToTrackLayout` is comparison of list indices in
`algPathTrackLayout`. -/
theorem algPathTrackLayoutToTrackLayout_lt_iff {p m t n : ℕ} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin m)} (h : ℕ) (f : G.Copy (graphPower (SimpleGraph.pathGraph p) h ⊠ H))
    (T : OrderedTrackLists m t)
    (hvalidH : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    (hnoXH : ¬ (T.toTrackAssignment H hvalidH).HasXCrossing) {ℓ : Fin ((2 * h + 1) * t)}
    (u v : {x : Fin n // (algPathTrackLayoutToTrackLayout h f T hvalidH hnoXH).track x = ℓ}) :
    (algPathTrackLayoutToTrackLayout h f T hvalidH hnoXH).lt u v ↔
      (algPathTrackLayout h T.tracks (fun w ↦ (f w).1) (fun w ↦ (f w).2) ℓ).idxOf u.1 <
        (algPathTrackLayout h T.tracks (fun w ↦ (f w).1) (fun w ↦ (f w).2) ℓ).idxOf v.1 := by
  rfl

end Algorithm1

/-! ### 4. Complete-Factor Compression and Two-Stage Algorithm (`L511`, `L534-540`) -/

section TwoStageAlgorithm

/-- Empty-track compression map for Lemma 3 (`L511`, `L538`): when `r ≥ 1`, `p = r`, and
`h = r - 1`, map each active track index `ℓ = r * a + i` in `Fin (r * t)` to the corresponding
track index `(2(r - 1) + 1) * a + ((i + 1) % (2(r - 1) + 1))` of Algorithm 1. -/
def compressCompleteIndex {r t : ℕ} (hr : 1 ≤ r) (k : Fin (r * t)) :
    Fin ((2 * (r - 1) + 1) * t) :=
  let a : Fin t := ⟨k.val / r, by
    have hlt : k.val < t * r := by have := k.isLt; nlinarith
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr hlt⟩
  let i : Fin r := ⟨k.val % r, Nat.mod_lt _ (by omega)⟩
  pathPowerTrackIndex (r - 1) t i a

/-- Compressed `r * t`-track list output for `D ⊆ K_r ⊠ H` obtained by running Algorithm 1 at
`p = r`, `h = r - 1` and retaining the `r * t` active tracks (`L511`, `L538`). -/
def algCompleteTrackLists {r m t n : ℕ} (hr : 1 ≤ r) (tracksH : Fin t → List (Fin m))
    (vk : Fin n → Fin r) (vy : Fin n → Fin m) (k : Fin (r * t)) : List (Fin n) :=
  algPathTrackLayout (r - 1) tracksH vk vy (compressCompleteIndex hr k)

/-- Membership in `algCompleteTrackLists`: `v` lands on track `r * T.trackOf (vy v) + vk v`. -/
theorem mem_algCompleteTrackLists_iff {r m t n : ℕ} (hr : 1 ≤ r) (T : OrderedTrackLists m t)
    (vk : Fin n → Fin r) (vy : Fin n → Fin m) {k : Fin (r * t)} {v : Fin n} :
    v ∈ algCompleteTrackLists hr T.tracks vk vy k ↔
      k.val = r * (T.trackOf (vy v)).val + (vk v).val := by
  unfold algCompleteTrackLists compressCompleteIndex
  rw [mem_algPathTrackLayout_iff, pathPowerTrackIndex_eq_iff]
  have hmod_inj : ∀ i j : Fin r,
      (i.val + 1) % (2 * (r - 1) + 1) = (j.val + 1) % (2 * (r - 1) + 1) ↔ i = j := by
    intro i j
    rcases eq_or_lt_of_le hr with rfl | hr2
    · exact ⟨fun _ ↦ Subsingleton.elim i j, fun h ↦ by rw [h]⟩
    · have hi : i.val + 1 < 2 * (r - 1) + 1 := by omega
      have hj : j.val + 1 < 2 * (r - 1) + 1 := by omega
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
      exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by rw [h]⟩
  rw [hmod_inj]
  constructor
  · rintro ⟨ha, hi⟩
    have ha' : (T.trackOf (vy v)).val = k.val / r := congrArg Fin.val ha
    have hi' : (vk v).val = k.val % r := congrArg Fin.val hi
    rw [ha', hi']
    exact (Nat.div_add_mod k.val r).symm
  · intro hk
    have hdiv := congrArg (· / r) hk
    have hmod := congrArg (· % r) hk
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (vk v).isLt, add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (vk v).isLt] at hmod
    exact ⟨Fin.ext hdiv.symm, Fin.ext hmod.symm⟩

/-- `algCompleteTrackLists` forms a valid `OrderedTrackLists n (r * t)` partition of `Fin n`. -/
def algCompleteOrderedLists {r m t n : ℕ} (hr : 1 ≤ r) (T : OrderedTrackLists m t)
    (vk : Fin n → Fin r) (vy : Fin n → Fin m) : OrderedTrackLists n (r * t) where
  tracks := algCompleteTrackLists hr T.tracks vk vy
  nodup k := algPathTrackLayout_nodup (r - 1) T vk vy (compressCompleteIndex hr k)
  disjoint := by
    intro k₁ k₂ hne v h1 h2
    rw [mem_algCompleteTrackLists_iff] at h1 h2
    exact hne (Fin.ext (h1.trans h2.symm))
  cover v := by
    refine ⟨⟨r * (T.trackOf (vy v)).val + (vk v).val, ?_⟩, ?_⟩
    · have h1 : (vk v).val < r := (vk v).isLt
      have h2 : (T.trackOf (vy v)).val + 1 ≤ t := (T.trackOf (vy v)).isLt
      have hmul : r * ((T.trackOf (vy v)).val + 1) ≤ r * t := Nat.mul_le_mul_left _ h2
      linarith
    · exact (mem_algCompleteTrackLists_iff hr T vk vy).mpr rfl

/-- Stage 1 correctness (`L538`): running Algorithm 1 at `p = r`, `h = r - 1` and compressing empty
tracks produces a valid `r * t`-track layout of `D ⊆ K_r ⊠ H`. -/
def algCompleteToTrackLayout {r m t nD : ℕ} (hr : 1 ≤ r) {D : SimpleGraph (Fin nD)}
    {H : SimpleGraph (Fin m)} (fD : D.Copy ((⊤ : SimpleGraph (Fin r)) ⊠ H))
    (T : OrderedTrackLists m t)
    (hvalidH : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    (hnoXH : ¬ (T.toTrackAssignment H hvalidH).HasXCrossing) :
    TrackLayout D (r * t) := by
  let vk : Fin nD → Fin r := fun v ↦ (fD v).1
  let vy : Fin nD → Fin m := fun v ↦ (fD v).2
  let fD' : D.Copy (graphPower (SimpleGraph.pathGraph r) (r - 1) ⊠ H) :=
    (SimpleGraph.Copy.ofLE _ _ (by rw [graphPower_pathGraph_eq_top hr])).comp fD
  let Ψ₀ : TrackLayout D ((2 * (r - 1) + 1) * t) :=
    algPathTrackLayoutToTrackLayout (r - 1) fD' T hvalidH hnoXH
  let T_D : OrderedTrackLists nD (r * t) := algCompleteOrderedLists hr T vk vy
  have htr_comp : ∀ v : Fin nD,
      compressCompleteIndex hr (T_D.trackOf v) = Ψ₀.track v := by
    intro v
    have hmem : v ∈ algCompleteTrackLists hr T.tracks vk vy (T_D.trackOf v) :=
      T_D.mem_tracks_trackOf v
    have hk := (mem_algCompleteTrackLists_iff hr T vk vy).mp hmem
    rw [algPathTrackLayoutToTrackLayout_track]
    unfold compressCompleteIndex
    have hdiv : (T_D.trackOf v).val / r = (T.trackOf (vy v)).val := by
      rw [hk, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (vk v).isLt, add_zero]
    have hmod : (T_D.trackOf v).val % r = (vk v).val := by
      rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (vk v).isLt]
    apply pathPowerTrackIndex_eq_iff.mpr
    refine ⟨Fin.ext hdiv, ?_⟩
    change ((T_D.trackOf v).val % r + 1) % (2 * (r - 1) + 1) =
      ((vk v).val + 1) % (2 * (r - 1) + 1)
    rw [hmod]
  have hvalidD : ∀ ⦃u v : Fin nD⦄, D.Adj u v → T_D.trackOf u ≠ T_D.trackOf v := by
    intro u v huv heq
    exact Ψ₀.valid huv (by rw [← htr_comp u, ← htr_comp v, heq])
  refine T_D.toTrackLayout D hvalidD ?_
  rw [TrackAssignment.hasXCrossing_iff]
  rintro ⟨k₁, k₂, u, u', v, v', huv, hu'v', hu_lt, hv_lt⟩
  rw [OrderedTrackLists.toTrackAssignment_lt_iff] at hu_lt hv_lt
  have hu_k : T_D.trackOf u.1 = k₁ := u.2
  have hu'_k : T_D.trackOf u'.1 = k₁ := u'.2
  have hv_k : T_D.trackOf v.1 = k₂ := v.2
  have hv'_k : T_D.trackOf v'.1 = k₂ := v'.2
  have hu_Ψ : Ψ₀.track u.1 = compressCompleteIndex hr k₁ := by
    rw [← htr_comp u.1, hu_k]
  have hu'_Ψ : Ψ₀.track u'.1 = compressCompleteIndex hr k₁ := by
    rw [← htr_comp u'.1, hu'_k]
  have hv_Ψ : Ψ₀.track v.1 = compressCompleteIndex hr k₂ := by
    rw [← htr_comp v.1, hv_k]
  have hv'_Ψ : Ψ₀.track v'.1 = compressCompleteIndex hr k₂ := by
    rw [← htr_comp v'.1, hv'_k]
  have hu_lt_Ψ : Ψ₀.lt ⟨u.1, hu_Ψ⟩ ⟨u'.1, hu'_Ψ⟩ := by
    rw [algPathTrackLayoutToTrackLayout_lt_iff]
    exact hu_lt
  have hv_lt_Ψ : Ψ₀.lt ⟨v'.1, hv'_Ψ⟩ ⟨v.1, hv_Ψ⟩ := by
    rw [algPathTrackLayoutToTrackLayout_lt_iff]
    exact hv_lt
  exact Ψ₀.no_xCrossing (TrackAssignment.hasXCrossing_iff.mpr
    ⟨compressCompleteIndex hr k₁, compressCompleteIndex hr k₂,
      ⟨u.1, hu_Ψ⟩, ⟨u'.1, hu'_Ψ⟩, ⟨v.1, hv_Ψ⟩, ⟨v'.1, hv'_Ψ⟩, huv, hu'v', hu_lt_Ψ, hv_lt_Ψ⟩)

/-- **Two-Stage Algorithm for Theorem 1 (`main.tex:534-540`)**: given `D ⊆ K_r ⊠ H`,
`G ⊆ P_p^h ⊠ D`, and an ordered `t`-track layout `T` of `H`, Stage 1 produces the compressed
`r * t`-track lists `T_D` of `D`, and Stage 2 invokes Algorithm 1 on `G` with `T_D` and `h` to
produce a valid `(2h + 1) * (r * t)`-track layout of `G`. -/
def algTwoStageTrackLayout {p r m t n nD : ℕ} (hr : 1 ≤ r) (h : ℕ)
    {G : SimpleGraph (Fin n)} {D : SimpleGraph (Fin nD)} {H : SimpleGraph (Fin m)}
    (fD : D.Copy ((⊤ : SimpleGraph (Fin r)) ⊠ H))
    (fG : G.Copy (graphPower (SimpleGraph.pathGraph p) h ⊠ D))
    (T : OrderedTrackLists m t)
    (hvalidH : ∀ ⦃u v : Fin m⦄, H.Adj u v → T.trackOf u ≠ T.trackOf v)
    (hnoXH : ¬ (T.toTrackAssignment H hvalidH).HasXCrossing) :
    TrackLayout G ((2 * h + 1) * (r * t)) :=
  let L_D := algCompleteToTrackLayout hr fD T hvalidH hnoXH
  let T_D := algCompleteOrderedLists hr T (fun v ↦ (fD v).1) (fun v ↦ (fD v).2)
  have hvalidD : ∀ ⦃u v : Fin nD⦄, D.Adj u v → T_D.trackOf u ≠ T_D.trackOf v :=
    fun _ _ huv ↦ L_D.valid huv
  have hnoXD : ¬ (T_D.toTrackAssignment D hvalidD).HasXCrossing := L_D.no_xCrossing
  algPathTrackLayoutToTrackLayout h fG T_D hvalidD hnoXD

end TwoStageAlgorithm

end Papers.arxiv_2608_27096
