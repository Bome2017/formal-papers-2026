/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.Fillable

import Mathlib.Tactic.FinCases

/-!
# Tight Vertex Sets and Largest Tight Sets (arXiv:2602.01184v1, Section 3)

Develops `v`-tight vertex sets, their fillability, lattice closure under nonempty unions and
intersections, and the unique `⊆`-largest `v`-tight set `T_{v,D}` for Jankó–Joó
(*Well-order a flame*, `arXiv:2602.01184v1`, Section 3).

## Main declarations

- **`v`-tight sets and `T_{v,D}`**: `IsTight`, `isTight_def`, `isTight_iff`, `IsTight.mem`,
  `IsTight.root_notMem`, `IsTight.ne_root`, `IsTight.isTransversal`, `IsTightIn`,
  `isTightIn_def`, `isTightIn_iff`, `IsTight.isFillable`, `isTight_sUnion`, `isTight_sInter`,
  `isTight_iUnion`, `isTight_iInter`, `isTight_singleton`, `maxTight`, `maxTight_def`,
  `maxTightIn`, `maxTightIn_def`, `isTight_maxTight`, `subset_maxTight`, `mem_maxTight_self`,
  `root_notMem_maxTight`, `isGreatest_maxTight`, `isTightIn_maxTightIn`, `subset_maxTightIn`,
  `mem_maxTightIn_self`, `root_notMem_maxTightIn`, `isGreatest_maxTightIn`.
- **Counterexample and multigraph witness**: `chain4Graph`,
  `not_unanchored_tight_union_inter_fin4`, `fin3Parallel_fillable_and_tight_witness`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 3,
lines 330–368):
- `$v$-tight` sets (lines 330–332): `IsTight`, `IsTightIn`.
- `\label{obs: tight is fillable}` (Observation 3.3, lines 334–341): `IsTight.isFillable`.
- `\label{lem: tight union}` (Lemma 3.4, lines 343–358): `isTight_sUnion`, `isTight_sInter`,
  `isTight_iUnion`, `isTight_iInter`.
- `\label{cor: largest tight}` (Corollary 3.5, lines 360–367): `isTight_singleton`, `maxTight`,
  `maxTightIn`, `isTight_maxTight`, `subset_maxTight`, `mem_maxTight_self`,
  `root_notMem_maxTight`, `isGreatest_maxTight`, `isTightIn_maxTightIn`, `subset_maxTightIn`,
  `mem_maxTightIn_self`, `root_notMem_maxTightIn`, `isGreatest_maxTightIn`.

## Formalization Notes

In `arXiv:2602.01184v1` (Section 3, lines 331–332), the definition of a $v$-tight set omits the
requirement `v ∈ T`, stating only that $T \subseteq V \setminus \{r\}$ has $\delta_D(T)$ as a
transversal of every path system witnessing $\delta_D(v) \in \mathcal{G}_D(v)$. That `v ∈ T`
condition is used in the proofs of Lemma 3.4 (line 356) and subsequent results (lines 459–460,
600). Without `v ∈ T`, on the 4-vertex loopless $r$-rooted flame `0 → 1 → 2 → 3` (`chain4Graph`,
$r = 0$, $v = 3$), both $T_1 = \{1\}$ and $T_2 = \{3\}$ satisfy the unanchored transversal
condition, while neither $T_1 \cup T_2 = \{1, 3\}$ nor $T_1 \cap T_2 = \emptyset$ satisfies it
(`not_unanchored_tight_union_inter_fin4`). `IsTight` restores `v ∈ T`.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 1. Tight Vertex Sets and Largest Tight Sets -/

section TightSets

variable {V E : Type*}

/-- A vertex set `T` is `v`-**tight** in `G` with respect to root `r` if `v ∈ T`, `r ∉ T`, and
for every pairwise edge-disjoint family `Ps` of simple `rv`-paths covering `inEdgesAt G Set.univ v`,
the in-cut `inCut G Set.univ T` is a transversal of `Ps`. -/
def IsTight (G : DirectedMultigraph V E) (r v : V) (T : Set V) : Prop :=
  v ∈ T ∧ r ∉ T ∧
    ∀ Ps : Set (ArrowWalk G.ArrowHom r v),
      (∀ p ∈ Ps, p.IsPath) →
      Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) →
      inEdgesAt G Set.univ v ⊆ (⋃ p ∈ Ps, edgeSet p) →
      IsTransversal G Ps (inCut G Set.univ T)

/-- Unfolding characterization of `IsTight` with explicit arguments. -/
theorem isTight_def (G : DirectedMultigraph V E) (r v : V) (T : Set V) :
    IsTight G r v T ↔
      v ∈ T ∧ r ∉ T ∧
        ∀ Ps : Set (ArrowWalk G.ArrowHom r v),
          (∀ p ∈ Ps, p.IsPath) →
          Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) →
          inEdgesAt G Set.univ v ⊆ (⋃ p ∈ Ps, edgeSet p) →
          IsTransversal G Ps (inCut G Set.univ T) := Iff.rfl

/-- Equivalence characterization of `IsTight`. -/
theorem isTight_iff {G : DirectedMultigraph V E} {r v : V} {T : Set V} :
    IsTight G r v T ↔
      v ∈ T ∧ r ∉ T ∧
        ∀ Ps : Set (ArrowWalk G.ArrowHom r v),
          (∀ p ∈ Ps, p.IsPath) →
          Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) →
          inEdgesAt G Set.univ v ⊆ (⋃ p ∈ Ps, edgeSet p) →
          IsTransversal G Ps (inCut G Set.univ T) := Iff.rfl

/-- Every `v`-tight vertex set contains `v`. -/
theorem IsTight.mem {G : DirectedMultigraph V E} {r v : V} {T : Set V}
    (hT : IsTight G r v T) : v ∈ T := hT.1

/-- Every `v`-tight vertex set with respect to `r` avoids `r`. -/
theorem IsTight.root_notMem {G : DirectedMultigraph V E} {r v : V} {T : Set V}
    (hT : IsTight G r v T) : r ∉ T := hT.2.1

/-- Existence of a `v`-tight vertex set with respect to `r` implies `v ≠ r`. -/
theorem IsTight.ne_root {G : DirectedMultigraph V E} {r v : V} {T : Set V}
    (hT : IsTight G r v T) : v ≠ r := fun h ↦ hT.root_notMem (h ▸ hT.mem)

/-- For a `v`-tight set `T`, `inCut G Set.univ T` is a transversal of every pairwise edge-disjoint
family of simple `rv`-paths covering `inEdgesAt G Set.univ v`. -/
theorem IsTight.isTransversal {G : DirectedMultigraph V E} {r v : V} {T : Set V}
    (hT : IsTight G r v T) {Ps : Set (ArrowWalk G.ArrowHom r v)}
    (hP : ∀ p ∈ Ps, p.IsPath) (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (hcov : inEdgesAt G Set.univ v ⊆ ⋃ p ∈ Ps, edgeSet p) :
    IsTransversal G Ps (inCut G Set.univ T) :=
  hT.2.2 Ps hP hdisj hcov

/-- A vertex set `T` is `v`-tight inside edge subset `F : Set E` if `IsTight (restrict G F) r v T`
holds. -/
def IsTightIn (G : DirectedMultigraph V E) (r : V) (F : Set E) (v : V) (T : Set V) : Prop :=
  IsTight (restrict G F) r v T

/-- Unfolding characterization of `IsTightIn` via `restrict G F`. -/
theorem isTightIn_def (G : DirectedMultigraph V E) (r : V) (F : Set E) (v : V) (T : Set V) :
    IsTightIn G r F v T ↔ IsTight (restrict G F) r v T := Iff.rfl

/-- Characterization of `IsTightIn G r F v T` directly in terms of `G`-paths in `F` and
`inCut G F T`. -/
theorem isTightIn_iff {G : DirectedMultigraph V E} {r : V} {F : Set E} {v : V} {T : Set V} :
    IsTightIn G r F v T ↔
      v ∈ T ∧ r ∉ T ∧
        ∀ Ps : Set (ArrowWalk G.ArrowHom r v),
          (∀ p ∈ Ps, p.IsPath ∧ edgeSet p ⊆ F) →
          Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) →
          inEdgesAt G F v ⊆ (⋃ p ∈ Ps, edgeSet p) →
          IsTransversal G Ps (inCut G F T) := by
  rw [isTightIn_def, isTight_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h Ps hP hdisj hcov ↦ ?_,
    fun h Ps hP hdisj hcov ↦ ?_⟩)
  · let lift (p : ArrowWalk G.ArrowHom r v) (hp : p ∈ Ps) := liftRestrict p (hP p hp).2
    have hlift_e : ∀ p (hp : p ∈ Ps),
        Subtype.val '' edgeSet (lift p hp) = edgeSet p := fun p hp ↦ by
      rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict]
    let Ps' : Set (ArrowWalk (restrict G F).ArrowHom r v) :=
      {q | ∃ p, ∃ hp : p ∈ Ps, lift p hp = q}
    have htrans := h Ps'
      (fun _ ⟨p, hp, hq⟩ ↦ hq ▸ (isPath_liftRestrict _).mpr (hP p hp).1)
      (fun _ ⟨p₁, hp₁, hq₁⟩ _ ⟨p₂, hp₂, hq₂⟩ hne ↦ by
        dsimp only; rw [← hq₁, ← hq₂, disjoint_edgeSet_liftRestrict_iff]
        exact hdisj hp₁ hp₂ fun heq ↦ hne (hq₁ ▸ hq₂ ▸ heq ▸ rfl))
      (fun ⟨e, heF⟩ ⟨_, het⟩ ↦ by
        obtain ⟨p, hp, hpe⟩ := Set.mem_iUnion₂.mp (hcov ⟨heF, het⟩)
        obtain ⟨⟨a, haF⟩, ha, hae⟩ := (hlift_e p hp).symm ▸ hpe
        exact Set.mem_iUnion₂.mpr ⟨lift p hp, ⟨p, hp, rfl⟩,
          (Subtype.ext hae : (⟨a, haF⟩ : F) = ⟨e, heF⟩) ▸ ha⟩)
    rw [isTransversal_iff] at htrans ⊢
    refine ⟨fun e ⟨heF, hsrc, htgt⟩ ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨_, ⟨p, hp, rfl⟩, hmem⟩ := Set.mem_iUnion₂.mp
        (htrans.1 (⟨Set.mem_univ _, hsrc, htgt⟩ : (⟨e, heF⟩ : F) ∈ inCut (restrict G F) Set.univ T))
      exact Set.mem_iUnion₂.mpr ⟨p, hp, (hlift_e p hp) ▸ ⟨⟨e, heF⟩, hmem, rfl⟩⟩
    · obtain ⟨⟨e, heF⟩, ⟨he_lift, he_cut⟩, huniq⟩ := htrans.2 (lift p hp) ⟨p, hp, rfl⟩
      refine ⟨e, ⟨(hlift_e p hp) ▸ ⟨⟨e, heF⟩, he_lift, rfl⟩, ⟨heF, he_cut.2⟩⟩,
        fun e' ⟨he'p, he'cut⟩ ↦ ?_⟩
      obtain ⟨⟨a, haF⟩, ha, hae'⟩ := (hlift_e p hp).symm ▸ he'p
      dsimp only at hae'; subst hae'
      exact congrArg Subtype.val (huniq ⟨a, haF⟩ ⟨ha, Set.mem_univ _, he'cut.2⟩)
  · have htrans := h (mapRestrict '' Ps)
      (fun _ ⟨p, hp, hq⟩ ↦ hq ▸ ⟨isPath_mapRestrict.mpr (hP p hp), edgeSet_mapRestrict_subset p⟩)
      (fun _ ⟨p₁, hp₁, hq₁⟩ _ ⟨p₂, hp₂, hq₂⟩ hne ↦ by
        dsimp only; rw [← hq₁, ← hq₂, disjoint_edgeSet_mapRestrict_iff]
        exact hdisj hp₁ hp₂ fun heq ↦ hne (hq₁ ▸ hq₂ ▸ heq ▸ rfl))
      (fun e ⟨heF, het⟩ ↦ by
        obtain ⟨p, hp, hpe⟩ := Set.mem_iUnion₂.mp
          (hcov (⟨Set.mem_univ _, het⟩ : (⟨e, heF⟩ : F) ∈ inEdgesAt (restrict G F) Set.univ v))
        exact Set.mem_iUnion₂.mpr ⟨mapRestrict p, ⟨p, hp, rfl⟩,
          (edgeSet_mapRestrict p).symm ▸ ⟨⟨e, heF⟩, hpe, rfl⟩⟩)
    rw [isTransversal_iff] at htrans ⊢
    refine ⟨fun ⟨e, heF⟩ ⟨_, hsrc, htgt⟩ ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨_, ⟨p, hp, rfl⟩, hmem⟩ := Set.mem_iUnion₂.mp (htrans.1 ⟨heF, hsrc, htgt⟩)
      rw [edgeSet_mapRestrict] at hmem
      obtain ⟨⟨a, haF⟩, ha, hae⟩ := hmem
      exact Set.mem_iUnion₂.mpr ⟨p, hp, (Subtype.ext hae : (⟨a, haF⟩ : F) = ⟨e, heF⟩) ▸ ha⟩
    · obtain ⟨e, ⟨he_map, he_cut⟩, huniq⟩ := htrans.2 (mapRestrict p) ⟨p, hp, rfl⟩
      rw [edgeSet_mapRestrict] at he_map
      obtain ⟨⟨a, haF⟩, ha, rfl⟩ := he_map
      refine ⟨⟨a, haF⟩, ⟨ha, Set.mem_univ _, he_cut.2⟩, fun ⟨b, hbF⟩ ⟨hb, hbcut⟩ ↦ Subtype.ext ?_⟩
      exact huniq b ⟨(edgeSet_mapRestrict p).symm ▸ ⟨⟨b, hbF⟩, hb, rfl⟩, hbF, hbcut.2⟩

/-- Whenever `inEdgesAt G Set.univ v` is coverable from `r`, every `v`-tight set `T` in `G` is
`r`-fillable. -/
theorem IsTight.isFillable {G : DirectedMultigraph V E} {r v : V} {T : Set V}
    (hcov : IsCoverable G r v (inEdgesAt G Set.univ v)) (hT : IsTight G r v T) :
    IsFillable G r T := by
  classical
  obtain ⟨-, Ps, hP, hdisj, hcovPs⟩ := isCoverable_iff.mp hcov
  obtain ⟨hcut_sub, huniq⟩ := isTransversal_iff.mp (hT.isTransversal hP hdisj hcovPs)
  have hex : ∀ e : inCut G Set.univ T, ∃ p ∈ Ps, e.1 ∈ edgeSet p := fun e ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using hcut_sub e.2
  choose p_of hp_mem hp_edge using hex
  let Q (e : inCut G Set.univ T) : ArrowWalk G.ArrowHom r (G.tgt e.1) :=
    initialSegment (p_of e) e.1 (hp_edge e)
  refine ⟨hT.root_notMem, Q, fun e ↦ ?_, fun e₁ e₂ hne ↦ ?_,
    fun e ↦ mem_edgeSet_initialSegment (p_of e) e.1 (hp_edge e)⟩
  · have hQ_path : (Q e).IsPath := isPath_initialSegment (hP _ (hp_mem e)) e.1 (hp_edge e)
    have hrt : r ≠ G.tgt e.1 := fun h ↦ hT.root_notMem (h ▸ e.2.2.2)
    have hlast : lastEdge (Q e) hrt = e.1 :=
      lastEdge_eq_of_tgt_eq hQ_path (mem_edgeSet_initialSegment _ _ _) hrt
    refine (isSetPath_root_iff_inter_inCut hT.root_notMem e.2.2.2 (Q e)).mpr
      ⟨hQ_path, Set.Subset.antisymm ?_ ?_⟩
    · intro f ⟨hfQ, hfcut⟩
      obtain ⟨e₀, -, hf_uniq⟩ := huniq _ (hp_mem e)
      have he_eq := hf_uniq e.1 ⟨hp_edge e, e.2⟩
      have hf_eq := hf_uniq f ⟨initialSegment_edgeSet_subset _ _ _ hfQ, hfcut⟩
      exact Set.mem_singleton_iff.mpr ((hf_eq.trans he_eq.symm).trans hlast.symm)
    · rw [Set.singleton_subset_iff, hlast]
      exact ⟨mem_edgeSet_initialSegment _ _ _, e.2⟩
  · have hp_ne : p_of e₁ ≠ p_of e₂ := fun heq ↦ by
      obtain ⟨_, -, h_uniq⟩ := huniq _ (hp_mem e₁)
      exact hne (Subtype.ext ((h_uniq e₁.1 ⟨hp_edge e₁, e₁.2⟩).trans
        (h_uniq e₂.1 ⟨heq ▸ hp_edge e₂, e₂.2⟩).symm))
    exact (hdisj (hp_mem e₁) (hp_mem e₂) hp_ne).mono
      (initialSegment_edgeSet_subset _ _ _) (initialSegment_edgeSet_subset _ _ _)

private lemma isTight_of_cut_witness {G : DirectedMultigraph V E} {r v : V} {ℱ : Set (Set V)}
    {S : Set V} (hT : ∀ T ∈ ℱ, IsTight G r v T) (hvS : v ∈ S) (hrS : r ∉ S)
    (hcut_sub : inCut G Set.univ S ⊆ ⋃ T ∈ ℱ, inCut G Set.univ T)
    (hsep : ∀ e₁ e₂, e₁ ∈ inCut G Set.univ S → e₂ ∈ inCut G Set.univ S →
      ∃ T ∈ ℱ, G.tgt e₁ ∈ T ∧ G.src e₂ ∉ T) : IsTight G r v S := by
  refine isTight_iff.mpr ⟨hvS, hrS, fun Ps hP hdisj hcov ↦ isTransversal_iff.mpr ⟨?_, ?_⟩⟩
  · intro e heS; obtain ⟨T, hTF, heT⟩ := Set.mem_iUnion₂.mp (hcut_sub heS)
    exact (isTransversal_iff.mp ((hT T hTF).isTransversal hP hdisj hcov)).1 heT
  · intro Q hQ
    obtain ⟨e₀, he₀, he₀cut, -⟩ := exists_last_inCut_edge Q hrS hvS
    refine ⟨e₀, ⟨he₀, he₀cut⟩, fun e ⟨heQ, hecut⟩ ↦ by_contra fun hne ↦ ?_⟩
    have hcontra : ∀ {a b : E} (haQ : a ∈ edgeSet Q) (hbQ : b ∈ edgeSet Q),
        a ≠ b → a ∈ inCut G Set.univ S → b ∈ inCut G Set.univ S →
        b ∈ edgeSet (terminalSegment Q a haQ) → False := by
      intro a b haQ hbQ hab hacut hbcut hb_term
      obtain ⟨T, hTF, haT, hbT⟩ := hsep a b hacut hbcut
      have hT_tight := hT T hTF
      obtain ⟨f₁, hf₁, hf₁cut, -⟩ :=
        exists_last_inCut_edge (initialSegment Q a haQ) hT_tight.root_notMem haT
      obtain ⟨f₂, hf₂, hf₂cut, -⟩ :=
        exists_last_inCut_edge (terminalSegment Q b hbQ) hbT hT_tight.mem
      have hf₂_in := terminalSegment_edgeSet_subset_sdiff_of_mem (hP Q hQ) haQ hbQ hab hb_term hf₂
      have hf₁_ne : f₁ ≠ f₂ := fun heq ↦ hf₂_in.2 (by
        have hm : f₁ ∈ edgeSet (initialSegment Q a haQ) ∩ edgeSet (terminalSegment Q a haQ) :=
          ⟨hf₁, (heq ▸ hf₂_in).1⟩
        rw [initialSegment_edgeSet_inter_terminalSegment (hP Q hQ) a haQ,
          Set.mem_singleton_iff] at hm; exact heq ▸ hm)
      obtain ⟨_, -, huniq⟩ := (isTransversal_iff.mp (hT_tight.isTransversal hP hdisj hcov)).2 Q hQ
      exact hf₁_ne ((huniq f₁ ⟨initialSegment_edgeSet_subset _ _ _ hf₁, hf₁cut⟩).trans
        (huniq f₂ ⟨terminalSegment_edgeSet_subset _ _ _ hf₂, hf₂cut⟩).symm)
    rcases mem_terminalSegment_or_symm (hP Q hQ) he₀ heQ (Ne.symm hne) with h | h
    · exact hcontra he₀ heQ (Ne.symm hne) he₀cut hecut h
    · exact hcontra heQ he₀ hne hecut he₀cut h

/-- The union of any nonempty family of `v`-tight vertex sets in `G` is `v`-tight. -/
theorem isTight_sUnion (G : DirectedMultigraph V E) {r v : V} {ℱ : Set (Set V)}
    (hℱ : ℱ.Nonempty) (h : ∀ T ∈ ℱ, IsTight G r v T) : IsTight G r v (⋃₀ ℱ) := by
  obtain ⟨T₀, hT₀⟩ := hℱ
  refine isTight_of_cut_witness h ⟨T₀, hT₀, (h T₀ hT₀).mem⟩
    (fun ⟨T, hTF, hrT⟩ ↦ (h T hTF).root_notMem hrT) (inCut_sUnion_subset G Set.univ ℱ) ?_
  rintro e₁ e₂ ⟨_, _, T, hTF, htgt⟩ ⟨_, hsrc, _⟩
  exact ⟨T, hTF, htgt, fun hs ↦ hsrc ⟨T, hTF, hs⟩⟩

/-- The intersection of any nonempty family of `v`-tight vertex sets in `G` is `v`-tight. -/
theorem isTight_sInter (G : DirectedMultigraph V E) {r v : V} {ℱ : Set (Set V)}
    (hℱ : ℱ.Nonempty) (h : ∀ T ∈ ℱ, IsTight G r v T) : IsTight G r v (⋂₀ ℱ) := by
  obtain ⟨T₀, hT₀⟩ := hℱ
  refine isTight_of_cut_witness h (fun T hTF ↦ (h T hTF).mem)
    (fun hr ↦ (h T₀ hT₀).root_notMem (hr T₀ hT₀)) (inCut_sInter_subset G Set.univ ℱ) ?_
  rintro e₁ e₂ ⟨_, _, htgt⟩ ⟨_, hsrc, _⟩
  simp only [Set.mem_sInter, not_forall] at hsrc
  obtain ⟨T, hTF, hs⟩ := hsrc; exact ⟨T, hTF, htgt T hTF, hs⟩

/-- The union of any nonempty indexed family of `v`-tight vertex sets in `G` is `v`-tight. -/
theorem isTight_iUnion (G : DirectedMultigraph V E) {r v : V} {ι : Type*} [Nonempty ι]
    {T : ι → Set V} (h : ∀ i, IsTight G r v (T i)) : IsTight G r v (⋃ i, T i) := by
  rw [← Set.sUnion_range]
  exact isTight_sUnion G (Set.range_nonempty T) fun _ ⟨i, hi⟩ ↦ hi ▸ h i

/-- The intersection of any nonempty indexed family of `v`-tight vertex sets in `G` is `v`-tight.
-/
theorem isTight_iInter (G : DirectedMultigraph V E) {r v : V} {ι : Type*} [Nonempty ι]
    {T : ι → Set V} (h : ∀ i, IsTight G r v (T i)) : IsTight G r v (⋂ i, T i) := by
  rw [← Set.sInter_range]
  exact isTight_sInter G (Set.range_nonempty T) fun _ ⟨i, hi⟩ ↦ hi ▸ h i

/-- For every `v ≠ r`, the singleton `{v}` is `v`-tight in `G` with respect to `r`. -/
theorem isTight_singleton (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r) :
    IsTight G r v {v} := by
  refine isTight_iff.mpr ⟨Set.mem_singleton v, hv.symm,
    fun Ps hP _ hcov ↦ isTransversal_iff.mpr ⟨?_, fun p hp ↦ ?_⟩⟩
  · exact (inCut_singleton_subset_inEdgesAt G Set.univ v).trans hcov
  · refine ⟨lastEdge p hv.symm, ⟨lastEdge_mem_edgeSet p hv.symm, Set.mem_univ _,
        src_ne_tgt_of_mem_edgeSet (hP p hp) (lastEdge_mem_edgeSet p hv.symm),
        by simp [lastEdge_tgt p hv.symm]⟩, ?_⟩
    rintro e ⟨hep, -, -, het⟩
    exact (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hv.symm (hP p hp) hep).mp
      (Set.mem_singleton_iff.mp het)

/-- The `⊆`-largest `v`-tight vertex set in `G` with respect to root `r`, defined as the union of
all `v`-tight sets. -/
def maxTight (G : DirectedMultigraph V E) (r v : V) : Set V :=
  ⋃₀ {T : Set V | IsTight G r v T}

/-- Unfolding characterization of `maxTight G r v` as the union of all `v`-tight vertex sets. -/
theorem maxTight_def (G : DirectedMultigraph V E) (r v : V) :
    maxTight G r v = ⋃₀ {T : Set V | IsTight G r v T} := rfl

/-- The `⊆`-largest `v`-tight vertex set inside edge subset `F : Set E` with respect to root `r`. -/
def maxTightIn (G : DirectedMultigraph V E) (r : V) (F : Set E) (v : V) : Set V :=
  maxTight (restrict G F) r v

/-- Unfolding characterization of `maxTightIn G r F v` via `restrict G F`. -/
theorem maxTightIn_def (G : DirectedMultigraph V E) (r : V) (F : Set E) (v : V) :
    maxTightIn G r F v = maxTight (restrict G F) r v := rfl

/-- For every `v ≠ r`, `maxTight G r v` is `v`-tight in `G`. -/
theorem isTight_maxTight (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r) :
    IsTight G r v (maxTight G r v) :=
  isTight_sUnion G ⟨{v}, isTight_singleton G hv⟩ fun _ hT ↦ hT

/-- Every `v`-tight vertex set `T` in `G` is contained in `maxTight G r v`. -/
theorem subset_maxTight {G : DirectedMultigraph V E} {r v : V} {T : Set V}
    (hT : IsTight G r v T) : T ⊆ maxTight G r v := Set.subset_sUnion_of_mem hT

/-- For every `v ≠ r`, `v` belongs to `maxTight G r v`. -/
theorem mem_maxTight_self (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r) :
    v ∈ maxTight G r v := (isTight_maxTight G hv).mem

/-- The root `r` never belongs to `maxTight G r v`. -/
theorem root_notMem_maxTight (G : DirectedMultigraph V E) (r v : V) :
    r ∉ maxTight G r v := fun ⟨_, hT, hrT⟩ ↦ hT.root_notMem hrT

/-- For every `v ≠ r`, `maxTight G r v` is the `⊆`-greatest `v`-tight vertex set in `G`. -/
theorem isGreatest_maxTight (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r) :
    IsGreatest {T : Set V | IsTight G r v T} (maxTight G r v) :=
  ⟨isTight_maxTight G hv, fun _ hT ↦ subset_maxTight hT⟩

/-- For every `v ≠ r`, `maxTightIn G r F v` is `v`-tight inside `F`. -/
theorem isTightIn_maxTightIn (G : DirectedMultigraph V E) (r : V) (F : Set E) {v : V}
    (hv : v ≠ r) : IsTightIn G r F v (maxTightIn G r F v) := isTight_maxTight (restrict G F) hv

/-- Every `v`-tight vertex set `T` inside `F` is contained in `maxTightIn G r F v`. -/
theorem subset_maxTightIn {G : DirectedMultigraph V E} {r : V} {F : Set E} {v : V} {T : Set V}
    (hT : IsTightIn G r F v T) : T ⊆ maxTightIn G r F v := subset_maxTight hT

/-- For every `v ≠ r`, `v` belongs to `maxTightIn G r F v`. -/
theorem mem_maxTightIn_self (G : DirectedMultigraph V E) (r : V) (F : Set E) {v : V}
    (hv : v ≠ r) : v ∈ maxTightIn G r F v := mem_maxTight_self (restrict G F) hv

/-- The root `r` never belongs to `maxTightIn G r F v`. -/
theorem root_notMem_maxTightIn (G : DirectedMultigraph V E) (r : V) (F : Set E) (v : V) :
    r ∉ maxTightIn G r F v := root_notMem_maxTight (restrict G F) r v

/-- For every `v ≠ r`, `maxTightIn G r F v` is the `⊆`-greatest `v`-tight vertex set inside `F`. -/
theorem isGreatest_maxTightIn (G : DirectedMultigraph V E) (r : V) (F : Set E) {v : V}
    (hv : v ≠ r) : IsGreatest {T : Set V | IsTightIn G r F v T} (maxTightIn G r F v) :=
  isGreatest_maxTight (restrict G F) hv

end TightSets

/-! ### 2. Unanchored Tightness Counterexample and Multigraph Witnesses -/

section Witnesses

/-- Four-vertex directed path `0 → 1 → 2 → 3` with vertices `Fin 4` and edges `Fin 3`. -/
def chain4Graph : DirectedMultigraph (Fin 4) (Fin 3) where
  src e := e.castSucc
  tgt e := e.succ

private lemma chain4Graph_isFlame : IsFlame chain4Graph (0 : Fin 4) := by
  refine ⟨?_, ?_, fun v hv ↦ ⟨Set.Subset.rfl, ?_⟩⟩
  · rw [isLoopless_def]; intro e; fin_cases e <;> decide
  · rw [isRooted_iff]; intro e; fin_cases e <;> decide
  · let p₁ : ArrowWalk chain4Graph.ArrowHom (0 : Fin 4) 1 := (nil 0).cons ⟨0, rfl, rfl⟩
    let p₂ : ArrowWalk chain4Graph.ArrowHom (0 : Fin 4) 2 := p₁.cons ⟨1, rfl, rfl⟩
    let p₃ : ArrowWalk chain4Graph.ArrowHom (0 : Fin 4) 3 := p₂.cons ⟨2, rfl, rfl⟩
    fin_cases v
    · exact (hv rfl).elim
    · refine ⟨{p₁}, ?_, Set.pairwise_singleton _ _, fun e ⟨_, het⟩ ↦ ?_⟩
      · rintro p rfl; simp [isPath_def, p₁, chain4Graph]
      · have he : e = 0 := by fin_cases e <;> simp_all [chain4Graph]
        exact Set.mem_iUnion₂.mpr ⟨p₁, rfl, he ▸ by simp [p₁]⟩
    · refine ⟨{p₂}, ?_, Set.pairwise_singleton _ _, fun e ⟨_, het⟩ ↦ ?_⟩
      · rintro p rfl
        rw [isPath_def, vertices_cons, vertices_cons, vertices_nil]; decide
      · have he : e = 1 := by fin_cases e <;> simp_all [chain4Graph]
        exact Set.mem_iUnion₂.mpr ⟨p₂, rfl, he ▸ by simp [p₂]⟩
    · refine ⟨{p₃}, ?_, Set.pairwise_singleton _ _, fun e ⟨_, het⟩ ↦ ?_⟩
      · rintro p rfl
        rw [isPath_def, vertices_cons, vertices_cons, vertices_cons, vertices_nil]; decide
      · have he : e = 2 := by fin_cases e <;> simp_all [chain4Graph]
        exact Set.mem_iUnion₂.mpr ⟨p₃, rfl, he ▸ by simp [p₃]⟩

private lemma chain4Graph_path_edgeSet_eq_univ
    (p : ArrowWalk chain4Graph.ArrowHom (0 : Fin 4) 3) : edgeSet p = Set.univ := by
  ext e; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  let X : Set (Fin 4) := {v | e.succ ≤ v}
  have he_lt := e.isLt
  have h0 : (0 : Fin 4) ∉ X := by simp [X]
  have h3 : (3 : Fin 4) ∈ X := by change (e : ℕ) + 1 ≤ 3; omega
  obtain ⟨a, ha, hacut, -⟩ := exists_last_inCut_edge p h0 h3
  have hae : a = e := by
    obtain ⟨-, hsrc, htgt⟩ := mem_inCut.mp hacut
    simp only [X, Set.mem_ofPred_eq, Fin.le_iff_val_le_val,
      chain4Graph, Fin.val_castSucc, Fin.val_succ] at hsrc htgt
    exact Fin.ext (by omega)
  exact hae ▸ ha

/-- Counterexample showing that omitting `v ∈ T` from `IsTight` breaks closure under finite union
and intersection: on the 4-vertex loopless rooted flame `0 → 1 → 2 → 3` (`chain4Graph`, `r = 0`,
`v = 3`), both `T₁ = {1}` and `T₂ = {3}` satisfy the unanchored transversal condition, whereas
neither `T₁ ∪ T₂ = {1, 3}` nor `T₁ ∩ T₂ = ∅` satisfies it. -/
theorem not_unanchored_tight_union_inter_fin4 :
    ∃ (V E : Type) (G : DirectedMultigraph V E) (r v : V) (T₁ T₂ : Set V),
      IsFlame G r ∧ v ≠ r ∧
      (r ∉ T₁ ∧ ∀ Ps : Set (ArrowWalk G.ArrowHom r v),
        (∀ p ∈ Ps, p.IsPath) → Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) →
        inEdgesAt G Set.univ v ⊆ (⋃ p ∈ Ps, edgeSet p) →
        IsTransversal G Ps (inCut G Set.univ T₁)) ∧
      (r ∉ T₂ ∧ ∀ Ps : Set (ArrowWalk G.ArrowHom r v),
        (∀ p ∈ Ps, p.IsPath) → Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) →
        inEdgesAt G Set.univ v ⊆ (⋃ p ∈ Ps, edgeSet p) →
        IsTransversal G Ps (inCut G Set.univ T₂)) ∧
      ¬ (∀ Ps : Set (ArrowWalk G.ArrowHom r v),
        (∀ p ∈ Ps, p.IsPath) → Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) →
        inEdgesAt G Set.univ v ⊆ (⋃ p ∈ Ps, edgeSet p) →
        IsTransversal G Ps (inCut G Set.univ (T₁ ∪ T₂))) ∧
      ¬ (∀ Ps : Set (ArrowWalk G.ArrowHom r v),
        (∀ p ∈ Ps, p.IsPath) → Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) →
        inEdgesAt G Set.univ v ⊆ (⋃ p ∈ Ps, edgeSet p) →
        IsTransversal G Ps (inCut G Set.univ (T₁ ∩ T₂))) := by
  let p₀ : ArrowWalk chain4Graph.ArrowHom (0 : Fin 4) 3 :=
    (((nil 0).cons ⟨0, rfl, rfl⟩).cons ⟨1, rfl, rfl⟩).cons ⟨2, rfl, rfl⟩
  have hp₀_path : p₀.IsPath := by
    rw [isPath_def, vertices_cons, vertices_cons, vertices_cons, vertices_nil]; decide
  have hcov₀ : inEdgesAt chain4Graph Set.univ (3 : Fin 4) ⊆ ⋃ p ∈ ({p₀} : Set _), edgeSet p := by
    intro e ⟨_, het⟩
    have he : e = 2 := by fin_cases e <;> simp_all [chain4Graph]
    exact Set.mem_iUnion₂.mpr ⟨p₀, rfl, he ▸ by rw [chain4Graph_path_edgeSet_eq_univ]; trivial⟩
  have hcut1 : inCut chain4Graph Set.univ ({1} : Set (Fin 4)) = {0} := by
    ext e; fin_cases e <;> simp [chain4Graph]
  have hcut3 : inCut chain4Graph Set.univ ({3} : Set (Fin 4)) = {2} := by
    ext e; fin_cases e <;> simp [chain4Graph]
  have hcut13 : inCut chain4Graph Set.univ (({1} : Set (Fin 4)) ∪ {3}) = {0, 2} := by
    ext e; fin_cases e <;> simp [chain4Graph]
  have hcut_inter : inCut chain4Graph Set.univ (({1} : Set (Fin 4)) ∩ {3}) = ∅ := by
    ext e; fin_cases e <;> simp [chain4Graph]
  refine ⟨Fin 4, Fin 3, chain4Graph, 0, 3, {1}, {3}, chain4Graph_isFlame, by decide,
    ⟨by decide, fun Ps _ _ hcov ↦ ?_⟩, ⟨by decide, fun Ps _ _ hcov ↦ ?_⟩, ?_, ?_⟩
  · have h2 := Set.mem_iUnion₂.mp
      (hcov (⟨Set.mem_univ (2 : Fin 3), rfl⟩ : (2 : Fin 3) ∈ inEdgesAt chain4Graph Set.univ 3))
    rw [isTransversal_iff, hcut1]
    refine ⟨fun e he ↦ ?_, fun p hp ↦ ⟨0, ⟨by rw [chain4Graph_path_edgeSet_eq_univ]; trivial, rfl⟩,
        fun e ⟨_, he'⟩ ↦ Set.mem_singleton_iff.mp he'⟩⟩
    obtain ⟨p, hp, -⟩ := h2
    exact (Set.mem_singleton_iff.mp he) ▸ Set.mem_iUnion₂.mpr
      ⟨p, hp, by rw [chain4Graph_path_edgeSet_eq_univ]; trivial⟩
  · have h2 := Set.mem_iUnion₂.mp
      (hcov (⟨Set.mem_univ (2 : Fin 3), rfl⟩ : (2 : Fin 3) ∈ inEdgesAt chain4Graph Set.univ 3))
    rw [isTransversal_iff, hcut3]
    refine ⟨fun e he ↦ ?_, fun p hp ↦ ⟨2, ⟨by rw [chain4Graph_path_edgeSet_eq_univ]; trivial, rfl⟩,
        fun e ⟨_, he'⟩ ↦ Set.mem_singleton_iff.mp he'⟩⟩
    obtain ⟨p, hp, -⟩ := h2
    exact (Set.mem_singleton_iff.mp he) ▸ Set.mem_iUnion₂.mpr
      ⟨p, hp, by rw [chain4Graph_path_edgeSet_eq_univ]; trivial⟩
  · intro h
    have htrans := h {p₀} (fun _ hp ↦ hp ▸ hp₀_path) (Set.pairwise_singleton _ _) hcov₀
    obtain ⟨e, -, huniq⟩ := (isTransversal_iff.mp htrans).2 p₀ rfl
    have h0 := huniq 0 ⟨by rw [chain4Graph_path_edgeSet_eq_univ]; trivial, by rw [hcut13]; simp⟩
    have h2 := huniq 2 ⟨by rw [chain4Graph_path_edgeSet_eq_univ]; trivial, by rw [hcut13]; simp⟩
    exact absurd (h0.trans h2.symm) (by decide)
  · intro h
    have htrans := h {p₀} (fun _ hp ↦ hp ▸ hp₀_path) (Set.pairwise_singleton _ _) hcov₀
    obtain ⟨e, ⟨-, hecut⟩, -⟩ := (isTransversal_iff.mp htrans).2 p₀ rfl
    rw [hcut_inter] at hecut; exact hecut

/-- Parallel-edge non-vacuity and separation witness on `fin3ParallelGraph` rooted at `0`:
`{2}` is `0`-fillable, `{1, 2}` is `2`-tight and properly contains `{2}`, and
`maxTight fin3ParallelGraph 0 2 = {1, 2}`. -/
theorem fin3Parallel_fillable_and_tight_witness :
    IsFillable fin3ParallelGraph (0 : Fin 3) {2} ∧
      IsTight fin3ParallelGraph (0 : Fin 3) 2 {1, 2} ∧
      ({2} : Set (Fin 3)) ⊂ maxTight fin3ParallelGraph (0 : Fin 3) 2 ∧
      maxTight fin3ParallelGraph (0 : Fin 3) 2 = {1, 2} := by
  have hflame := fin3Parallel_flame_witness.1
  have hfill2 : IsFillable fin3ParallelGraph (0 : Fin 3) {2} :=
    (isFlame_iff_forall_singleton_isFillable fin3ParallelGraph hflame.1 hflame.2.1).mp
      hflame 2 (by decide)
  have hcut12 : inCut fin3ParallelGraph Set.univ ({1, 2} : Set (Fin 3)) = {0, 1} := by
    ext e; fin_cases e <;> simp [fin3ParallelGraph_src, fin3ParallelGraph_tgt]
  have h01_mem : ∀ p : ArrowWalk fin3ParallelGraph.ArrowHom (0 : Fin 3) 2,
      (0 : Fin 4) ∈ edgeSet p ∨ (1 : Fin 4) ∈ edgeSet p := fun p ↦ by
    obtain ⟨e, he, hecut, -⟩ := exists_last_inCut_edge p
      (by decide : (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3)))
      (by decide : (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)))
    have h01 : e = 0 ∨ e = 1 := by
      rw [hcut12, Set.mem_insert_iff, Set.mem_singleton_iff] at hecut; exact hecut
    exact h01.elim (fun h ↦ Or.inl (h ▸ he)) (fun h ↦ Or.inr (h ▸ he))
  have htight12 : IsTight fin3ParallelGraph (0 : Fin 3) 2 {1, 2} := by
    refine isTight_iff.mpr
      ⟨by simp, by decide, fun Ps hP hdisj hcov ↦ isTransversal_iff.mpr ⟨?_, ?_⟩⟩
    · intro e he; rw [hcut12] at he
      obtain ⟨p₂, hp₂, hp₂m⟩ := Set.mem_iUnion₂.mp
        (hcov (mem_inEdgesAt.mpr ⟨Set.mem_univ (2 : Fin 4), by simp [fin3ParallelGraph_tgt]⟩))
      obtain ⟨p₃, hp₃, hp₃m⟩ := Set.mem_iUnion₂.mp
        (hcov (mem_inEdgesAt.mpr ⟨Set.mem_univ (3 : Fin 4), by simp [fin3ParallelGraph_tgt]⟩))
      have hp_ne : p₂ ≠ p₃ := by
        rintro rfl
        have h2 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge (by decide) (hP p₂ hp₂) hp₂m).mp
          (by simp [fin3ParallelGraph_tgt])
        have h3 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge (by decide) (hP p₂ hp₂) hp₃m).mp
          (by simp [fin3ParallelGraph_tgt])
        exact absurd (h2.trans h3.symm) (by decide)
      have hdisj23 := hdisj hp₂ hp₃ hp_ne
      rcases h01_mem p₂ with h20 | h21 <;> rcases h01_mem p₃ with h30 | h31
      · exact (Set.disjoint_left.mp hdisj23 h20 h30).elim
      · rcases he with rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨p₂, hp₂, h20⟩
        · exact Set.mem_iUnion₂.mpr ⟨p₃, hp₃, h31⟩
      · rcases he with rfl | rfl
        · exact Set.mem_iUnion₂.mpr ⟨p₃, hp₃, h30⟩
        · exact Set.mem_iUnion₂.mpr ⟨p₂, hp₂, h21⟩
      · exact (Set.disjoint_left.mp hdisj23 h21 h31).elim
    · intro p hp; rcases h01_mem p with h0 | h1
      · refine ⟨0, ⟨h0, by rw [hcut12]; simp⟩, fun e ⟨hep, hecut⟩ ↦ ?_⟩
        rw [hcut12] at hecut; rcases hecut with rfl | rfl
        · rfl
        · exact absurd
            (src_inj_on_isPath (hP p hp) h0 hep (by simp [fin3ParallelGraph_src])) (by decide)
      · refine ⟨1, ⟨h1, by rw [hcut12]; simp⟩, fun e ⟨hep, hecut⟩ ↦ ?_⟩
        rw [hcut12] at hecut; rcases hecut with rfl | rfl
        · exact absurd
            (src_inj_on_isPath (hP p hp) hep h1 (by simp [fin3ParallelGraph_src])) (by decide)
        · rfl
  have hmax_eq : maxTight fin3ParallelGraph (0 : Fin 3) 2 = {1, 2} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (subset_maxTight htight12)
    have hmax_tight := isTight_maxTight fin3ParallelGraph (r := (0 : Fin 3)) (v := 2) (by decide)
    fin_cases x
    · exact (hmax_tight.root_notMem hx).elim
    · simp
    · simp
  refine ⟨hfill2, htight12, ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩, hmax_eq⟩
  · rw [Set.mem_singleton_iff.mp hx, hmax_eq]; simp
  · exact absurd (hsub (by rw [hmax_eq]; simp) : (1 : Fin 3) ∈ ({2} : Set (Fin 3))) (by decide)

end Witnesses

end Papers.arxiv_2602_01184
