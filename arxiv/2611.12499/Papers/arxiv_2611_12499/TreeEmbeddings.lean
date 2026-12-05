module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fern\'andez-Duque, "Dynamic
   Topological Completeness for $\mathbb R^2$", arXiv:2611.12499,
   https://arxiv.org/abs/2611.12499v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12499.SegmentTrees

import Papers.arxiv_2611_12499.OpenBallRefinement

/-!
# Embedded Segment Trees and Commutativity of $\dot\omega$

Formalization of embedded segment trees (`Definition \ref{embedded}`) and branch-and-ball
extension (`Lemma \ref{addbranch}`) from Section 5 of David Fern\'andez-Duque, *Dynamic
Topological Completeness for $\mathbb R^2$* (`arXiv:2611.12499`, `DTLR2.tex` lines 569–632;
`Lemma \ref{commutes}` is in `TreeCommutativity`):

- **`IsEmbedded` (`\Phi \hookrightarrow \Theta`)**: `im(\Phi) \subseteq dom(\Theta)`,
  `θ(y) = ι(φ(y))` on `im(\Phi)`, and upward closure of `ι` along `Θ`.
- **`exists_addBranch` (`Lemma \ref{addbranch}`)**: Adding a new tangent ball `B* ⊂ B` and
  perpendicular branch `b* ⊣ b` while preserving `IsEmbedded` and finiteness.
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section EmbeddedSegmentTrees

/-- An embedding `Φ ↪ Θ` of a segment tree `Φ` into an open ball tree `Θ`
(`Definition \ref{embedded}`, `DTLR2.tex:569–583`). -/
structure IsEmbedded (Φ : SegmentTree) (Θ : OpenBallTree)
    (ι : AxisSegment → OpenBall) : Prop where
  /-- `im(Φ) ⊆ dom(Θ)`. -/
  im_subset : Φ.im ⊆ Θ.dom
  /-- `θ(y) = ι(φ(y))` for every `y ∈ im(Φ)`. -/
  commutes : ∀ (y : Plane) (hy : y ∈ Φ.im),
    Θ.minBall y (im_subset hy) = ι (Φ.branchAt y)
  /-- Whenever `ι(b) ⊂ B ∈ Θ`, there exists `b* ∈ Φ` with `ι(b*) = B` and `b ⊣* b*`. -/
  lift_superset : ∀ b ∈ Φ.branches, ∀ B ∈ Θ.balls, (ι b).toSet ⊂ B.toSet →
    ∃ b' ∈ Φ.branches, ι b' = B ∧ Φ.AttachRelStar b b'

namespace IsEmbedded

/-- Every branch `b` has a point in `b.toSet \ b.endpoints`, where `branchAt` evaluates
to `b`. -/
lemma exists_mem_diff_endpoints (b : AxisSegment) :
    ∃ y : Plane, y ∈ b.toSet ∧ y ∉ b.endpoints := by
  obtain ⟨y, ⟨hy1, hy2⟩, _⟩ :=
    Metric.mem_closure_iff.mp (b.mem_toSet_diff_endpoints_closure b.p1_mem_toSet) 1 zero_lt_one
  exact ⟨y, hy1, hy2⟩

lemma iota_mem_balls {Φ : SegmentTree} {Θ : OpenBallTree} {ι : AxisSegment → OpenBall}
    (h : IsEmbedded Φ Θ ι) {b : AxisSegment} (hb : b ∈ Φ.branches) :
    ι b ∈ Θ.balls := by
  obtain ⟨y, hy, hnot⟩ := exists_mem_diff_endpoints b
  have hyim : y ∈ Φ.im := SegmentTree.mem_im_iff.mpr ⟨b, hb, hy⟩
  rw [← Φ.branchAt_eq_of_not_endpoints hb hy hnot, ← h.commutes y hyim]
  exact (Θ.minBall_mem_ancestors (h.im_subset hyim)).1

lemma diff_endpoints_subset_iota {Φ : SegmentTree} {Θ : OpenBallTree}
    {ι : AxisSegment → OpenBall} (h : IsEmbedded Φ Θ ι)
    {b : AxisSegment} (hb : b ∈ Φ.branches) :
    b.toSet \ b.endpoints ⊆ (ι b).toSet := by
  intro y ⟨hy, hnot⟩
  have hyim : y ∈ Φ.im := SegmentTree.mem_im_iff.mpr ⟨b, hb, hy⟩
  rw [← Φ.branchAt_eq_of_not_endpoints hb hy hnot, ← h.commutes y hyim]
  exact (Θ.minBall_mem_ancestors (h.im_subset hyim)).2

lemma root_subset_iota {Φ : SegmentTree} {Θ : OpenBallTree} {ι : AxisSegment → OpenBall}
    (h : IsEmbedded Φ Θ ι) :
    Φ.root.toSet ⊆ (ι Φ.root).toSet := by
  intro y hy
  have hyim : y ∈ Φ.im := SegmentTree.mem_im_iff.mpr ⟨Φ.root, Φ.root_mem, hy⟩
  have hphi : Φ.branchAt y = Φ.root := by
    refine Φ.branchAt_eq_of_spec hyim Φ.root_mem hy fun b' hb' hy' hne ↦ ?_
    rcases Φ.attachRel_or_symm_of_mem_inter hb' Φ.root_mem hne hy' hy with h1 | h1
    · exact h1.1
    · exact False.elim (Φ.not_attachRel_root hb' h1.1)
  rw [← hphi, ← h.commutes y hyim]
  exact (Θ.minBall_mem_ancestors (h.im_subset hyim)).2

lemma iota_root_eq {Φ : SegmentTree} {Θ : OpenBallTree} {ι : AxisSegment → OpenBall}
    (h : IsEmbedded Φ Θ ι) :
    ι Φ.root = Θ.root := by
  have hmem : ι Φ.root ∈ Θ.balls := h.iota_mem_balls Φ.root_mem
  have hsub := Θ.subset_root _ hmem
  by_contra hne
  have hss : (ι Φ.root).toSet ⊂ Θ.root.toSet :=
    ⟨hsub, fun hsup ↦ hne (OpenBall.toSet_inj (Set.Subset.antisymm hsub hsup))⟩
  obtain ⟨b', hb', hbiota, hrel⟩ :=
    h.lift_superset Φ.root Φ.root_mem Θ.root Θ.root_mem hss
  have hroot : b' = Φ.root :=
    Φ.attachRelStar_antisymm (Φ.attachRelStar_root hb') hrel
  rw [hroot] at hbiota
  exact hne hbiota

lemma iota_ssubset_of_attachRel {Φ : SegmentTree} {Θ : OpenBallTree}
    {ι : AxisSegment → OpenBall} (h : IsEmbedded Φ Θ ι)
    (hinj : Set.InjOn ι Φ.branches) {b₁ b₂ : AxisSegment}
    (hb1 : b₁ ∈ Φ.branches) (hb2 : b₂ ∈ Φ.branches) (har : AttachRel b₁ b₂) :
    (ι b₁).toSet ⊂ (ι b₂).toSet := by
  have har' := har
  obtain ⟨hne, y₀, hy01, hy02⟩ := har'
  have hy0_not2 : y₀ ∉ b₂.endpoints := by
    rcases Φ.attachRel_or_symm_of_mem_inter hb1 hb2 hne
      (b₁.endpoints_subset_toSet hy01) hy02 with h1 | h1
    · exact h1.2.2
    · exact False.elim (hne (Φ.attachRelStar_antisymm
        (Relation.ReflTransGen.single ⟨hb1, hb2, har⟩)
        (Relation.ReflTransGen.single ⟨hb2, hb1, h1.1⟩)))
  have hy0_im : y₀ ∈ Φ.im := SegmentTree.mem_im_iff.mpr ⟨b₂, hb2, hy02⟩
  have hmin : Θ.minBall y₀ (h.im_subset hy0_im) = ι b₂ := by
    rw [h.commutes y₀ hy0_im, Φ.branchAt_eq_of_not_endpoints hb2 hy02 hy0_not2]
  have hy0_iota2 : y₀ ∈ (ι b₂).toSet := by
    rw [← hmin]; exact (Θ.minBall_mem_ancestors (h.im_subset hy0_im)).2
  have hy0_cl1 : y₀ ∈ closure (ι b₁).toSet :=
    closure_mono (h.diff_endpoints_subset_iota hb1)
      (b₁.mem_toSet_diff_endpoints_closure (b₁.endpoints_subset_toSet hy01))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (ι b₂).isOpen_toSet y₀ hy0_iota2
  obtain ⟨z, hz1, hzd⟩ := Metric.mem_closure_iff.mp hy0_cl1 ε hε
  rw [dist_comm] at hzd
  have hinter : ((ι b₁).toSet ∩ (ι b₂).toSet).Nonempty :=
    ⟨z, hz1, hball (Metric.mem_ball.mpr hzd)⟩
  rcases Θ.nested_or_disjoint (h.iota_mem_balls hb1) (h.iota_mem_balls hb2) hinter with
    hsub | hsub
  · refine ⟨hsub, fun hsup ↦ hne (hinj hb1 hb2 (OpenBall.toSet_inj
      (Set.Subset.antisymm hsub hsup)))⟩
  · exfalso
    have hss : (ι b₂).toSet ⊂ (ι b₁).toSet :=
      ⟨hsub, fun hsup ↦ hne (hinj hb1 hb2 (OpenBall.toSet_inj
        (Set.Subset.antisymm hsup hsub)))⟩
    obtain ⟨b', hb', hbiota, hrel⟩ :=
      h.lift_superset b₂ hb2 (ι b₁) (h.iota_mem_balls hb1) hss
    have heq : b' = b₁ := hinj hb' hb1 hbiota
    rw [heq] at hrel
    exact hne (Φ.attachRelStar_antisymm
      (Relation.ReflTransGen.single ⟨hb1, hb2, har⟩) hrel)

lemma iota_subset_of_attachRelStar {Φ : SegmentTree} {Θ : OpenBallTree}
    {ι : AxisSegment → OpenBall} (h : IsEmbedded Φ Θ ι)
    (hinj : Set.InjOn ι Φ.branches) {b₁ b₂ : AxisSegment}
    (hrel : Φ.AttachRelStar b₁ b₂) :
    (ι b₁).toSet ⊆ (ι b₂).toSet := by
  induction hrel with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih =>
    exact ih.trans (h.iota_ssubset_of_attachRel hinj hstep.1 hstep.2.1 hstep.2.2).1

end IsEmbedded

end EmbeddedSegmentTrees

section AddBranch

/-- Helper: adding a leaf ball `B*` to a finite `OpenBallTree` preserves `(obt1)`–`(obt3)`. -/
lemma openBallTree_insert {Θ : OpenBallTree} (hΘ : Θ.balls.Finite) {Bstar : OpenBall}
    (hroot : Bstar.toSet ⊂ Θ.root.toSet)
    (hcond : ∀ B ∈ Θ.balls,
      closure Bstar.toSet ⊆ B.toSet ∨ Disjoint (closure Bstar.toSet) (closure B.toSet)) :
    ∃ Θ' : OpenBallTree, Θ'.root = Θ.root ∧ Θ'.balls = insert Bstar Θ.balls := by
  let Θ' : OpenBallTree :=
    { balls := insert Bstar Θ.balls
      root := Θ.root
      root_mem := Or.inr Θ.root_mem
      subset_root := by
        rintro B (rfl | hB)
        · exact hroot.1
        · exact Θ.subset_root B hB
      disjoint_frontier := by
        rintro B₁ (rfl | hB1) B₂ (rfl | hB2) ⟨p, hp1, hp2⟩
        · rfl
        · exfalso
          rcases hcond B₂ hB2 with hsub | hdisj
          · exact hp2.2 (by
              rw [B₂.isOpen_toSet.interior_eq]; exact hsub (frontier_subset_closure hp1))
          · exact Set.disjoint_left.mp hdisj
              (frontier_subset_closure hp1) (frontier_subset_closure hp2)
        · exfalso
          rcases hcond B₁ hB1 with hsub | hdisj
          · exact hp1.2 (by
              rw [B₁.isOpen_toSet.interior_eq]; exact hsub (frontier_subset_closure hp2))
          · exact Set.disjoint_left.mp hdisj
              (frontier_subset_closure hp2) (frontier_subset_closure hp1)
        · exact Θ.disjoint_frontier B₁ hB1 B₂ hB2 ⟨p, hp1, hp2⟩
      finite_diam_ge := fun r _ ↦ (hΘ.insert Bstar).subset (fun _ h ↦ h.1) }
  exact ⟨Θ', rfl, rfl⟩

/-- Helper: adding a perpendicular leaf branch `b* ⊣ b` disjoint from all other branches
of `Φ` preserves `(seg1)`–`(seg4)`. -/
lemma segmentTree_insert {Φ : SegmentTree} {b bstar : AxisSegment}
    (hb : b ∈ Φ.branches) (hbstar_not : bstar ∉ Φ.branches)
    {ystar : Plane} (hinter : bstar.toSet ∩ b.toSet = {ystar})
    (hend : ystar ∈ bstar.endpoints ∧ ystar ∉ b.endpoints)
    (hdisj : ∀ b' ∈ Φ.branches, b' ≠ b → Disjoint bstar.toSet b'.toSet) :
    ∃ Φ' : SegmentTree, Φ'.root = Φ.root ∧ Φ'.branches = insert bstar Φ.branches := by
  have hseg1 : ∀ b' ∈ insert bstar Φ.branches, b' ≠ Φ.root →
      Disjoint Φ.root.endpoints b'.toSet := by
    rintro b' (rfl | hb') hne'
    · rw [Set.disjoint_left]
      intro p hp_end hp_bstar
      by_cases hbr : b = Φ.root
      · subst hbr
        have hp_mem : p ∈ ({ystar} : Set Plane) :=
          hinter ▸ ⟨hp_bstar, Φ.root.endpoints_subset_toSet hp_end⟩
        exact hend.2 (hp_mem ▸ hp_end)
      · exact Set.disjoint_left.mp (hdisj Φ.root Φ.root_mem (Ne.symm hbr)) hp_bstar
          (Φ.root.endpoints_subset_toSet hp_end)
    · exact Φ.seg1 b' hb' hne'
  have hseg2 : ∀ b₀ ∈ insert bstar Φ.branches, ∀ b₁ ∈ insert bstar Φ.branches, b₀ ≠ b₁ →
      (b₀.toSet ∩ b₁.toSet).Nonempty →
      ∃ y : Plane, b₀.toSet ∩ b₁.toSet = {y} ∧
        ((y ∈ b₀.endpoints ∧ y ∉ b₁.endpoints) ∨
         (y ∈ b₁.endpoints ∧ y ∉ b₀.endpoints)) := by
    rintro b₀ (rfl | hb0) b₁ (rfl | hb1) hne01 hne_inter
    · exact absurd rfl hne01
    · by_cases h1b : b₁ = b
      · subst h1b
        exact ⟨ystar, hinter, Or.inl hend⟩
      · exfalso
        obtain ⟨z, hz0, hz1⟩ := hne_inter
        exact Set.disjoint_left.mp (hdisj b₁ hb1 h1b) hz0 hz1
    · by_cases h0b : b₀ = b
      · subst h0b
        refine ⟨ystar, ?_, Or.inr hend⟩
        rw [Set.inter_comm]; exact hinter
      · exfalso
        obtain ⟨z, hz0, hz1⟩ := hne_inter
        exact Set.disjoint_left.mp (hdisj b₀ hb0 h0b) hz1 hz0
    · exact Φ.seg2 b₀ hb0 b₁ hb1 hne01 hne_inter
  have hseg3 : ∀ b' ∈ insert bstar Φ.branches, b' ≠ Φ.root →
      ∃! p : Plane × AxisSegment,
        p.1 ∈ b'.endpoints ∧ p.2 ∈ insert bstar Φ.branches ∧ p.2 ≠ b' ∧ p.1 ∈ p.2.toSet := by
    rintro b' (rfl | hb') hne'
    · refine ⟨(ystar, b), ⟨hend.1, Or.inr hb, fun h ↦ hbstar_not (h ▸ hb), ?_⟩, ?_⟩
      · have : ystar ∈ ({ystar} : Set Plane) := rfl
        exact (hinter ▸ this).2
      · rintro ⟨p, b''⟩ ⟨hp_end, (rfl | hb''), hne'', hpb⟩
        · exact absurd rfl hne''
        · by_cases hbb : b'' = b
          · subst hbb
            have hp_mem : p ∈ ({ystar} : Set Plane) :=
              hinter ▸ ⟨AxisSegment.endpoints_subset_toSet _ hp_end, hpb⟩
            exact Prod.ext hp_mem rfl
          · exfalso
            exact Set.disjoint_left.mp (hdisj b'' hb'' hbb)
              (AxisSegment.endpoints_subset_toSet _ hp_end) hpb
    · obtain ⟨⟨p, bpar⟩, ⟨hp_end, hbpar, hne_par, hpb⟩, huniq⟩ := Φ.seg3 b' hb' hne'
      refine ⟨(p, bpar), ⟨hp_end, Or.inr hbpar, hne_par, hpb⟩, ?_⟩
      rintro ⟨p', b''⟩ ⟨hp'_end, (rfl | hb''), hne'', hpb'⟩
      · exfalso
        by_cases hbb : b' = b
        · subst hbb
          have hp_mem : p' ∈ ({ystar} : Set Plane) :=
            hinter ▸ ⟨hpb', AxisSegment.endpoints_subset_toSet _ hp'_end⟩
          exact hend.2 (hp_mem ▸ hp'_end)
        · exact Set.disjoint_left.mp (hdisj b' hb' hbb) hpb'
            (AxisSegment.endpoints_subset_toSet _ hp'_end)
      · exact huniq (p', b'') ⟨hp'_end, hb'', hne'', hpb'⟩
  have hno_in : ∀ b' ∈ insert bstar Φ.branches, ¬ AttachRel b' bstar := by
    rintro b' (rfl | hb') ⟨hne', z, hz_end, hz_star⟩
    · exact hne' rfl
    · by_cases hbb : b' = b
      · subst hbb
        have hz_mem : z ∈ ({ystar} : Set Plane) :=
          hinter ▸ ⟨hz_star, AxisSegment.endpoints_subset_toSet _ hz_end⟩
        exact hend.2 (hz_mem ▸ hz_end)
      · exact Set.disjoint_left.mp (hdisj b' hb' hbb) hz_star
          (AxisSegment.endpoints_subset_toSet _ hz_end)
  have hseg4 : ¬ ∃ seq : ℕ → AxisSegment,
      (∀ n, seq n ∈ insert bstar Φ.branches) ∧
      (∀ n, AttachRel (seq n) (seq (n + 1))) := by
    rintro ⟨seq, hmem, hrel⟩
    refine Φ.seg4 ⟨fun n ↦ seq (n + 1), fun n ↦ ?_, fun n ↦ hrel (n + 1)⟩
    rcases hmem (n + 1) with hstar | hphi
    · exfalso
      exact hno_in (seq n) (hmem n) (hstar ▸ hrel n)
    · exact hphi
  let Φ' : SegmentTree :=
    { branches := insert bstar Φ.branches
      root := Φ.root
      root_mem := Or.inr Φ.root_mem
      seg1 := hseg1
      seg2 := hseg2
      seg3 := hseg3
      seg4 := hseg4 }
  exact ⟨Φ', rfl, rfl⟩

/-- **`Lemma \ref{addbranch}` (`DTLR2.tex:611–632`)**: Given finite `Φ ↪_ι Θ`, `b ∈ Φ`, an
open ball `B` intersecting `b`, a finite set of points `avoid` to steer clear of, and a
radius cap `0 < rmax`, there exist `B*`, `b*`, `y*`, `Φ'`, `Θ'`, and `ι'` extending `Φ ↪ Θ`
with `B*.radius ≤ rmax`, `y* ∉ avoid`, `Metric.ball B*.center (2 * B*.radius) ⊆ B.toSet`,
`b*.toSet ⊆ closure B*.toSet ⊆ B.toSet`, `B* ∉ Θ.balls`, and `b* ∉ Φ.branches`. -/
theorem exists_addBranch {Φ : SegmentTree} {Θ : OpenBallTree} {ι : AxisSegment → OpenBall}
    (hΦ : Φ.branches.Finite) (hΘ : Θ.balls.Finite)
    (hemb : IsEmbedded Φ Θ ι)
    {b : AxisSegment} (hb : b ∈ Φ.branches) {B : OpenBall}
    (hinter : (B.toSet ∩ b.toSet).Nonempty)
    (avoid : Finset Plane) {rmax : ℝ} (hrmax : 0 < rmax) :
    let _ := Classical.decEq AxisSegment
    ∃ (Bstar : OpenBall) (bstar : AxisSegment) (ystar : Plane)
      (Φ' : SegmentTree) (Θ' : OpenBallTree),
      Bstar ∉ Θ.balls ∧ bstar ∉ Φ.branches ∧
      Bstar.radius ≤ rmax ∧ ystar ∉ avoid ∧
      Metric.ball Bstar.center (2 * Bstar.radius) ⊆ B.toSet ∧
      closure Bstar.toSet ⊆ B.toSet ∧
      bstar.toSet ⊆ closure Bstar.toSet ∧
      AttachRel bstar b ∧
      bstar.toSet ∩ b.toSet = {ystar} ∧
      ystar ∈ bstar.endpoints ∧ ystar ∉ b.endpoints ∧
      Disjoint Bstar.toSet Φ.im ∧
      (∀ B' ∈ Θ.balls, closure Bstar.toSet ⊆ B'.toSet ∨ Disjoint Bstar.toSet B'.toSet) ∧
      Φ'.root = Φ.root ∧ Φ'.branches = insert bstar Φ.branches ∧
      Θ'.root = Θ.root ∧ Θ'.balls = insert Bstar Θ.balls ∧
      IsEmbedded Φ' Θ' (Function.update ι bstar Bstar) := by
  classical
  let subBalls : Finset OpenBall :=
    hΘ.toFinset.filter (fun B' ↦ closure B'.toSet ⊂ (ι b).toSet)
  let otherBranches : Finset AxisSegment :=
    hΦ.toFinset.filter (fun b' ↦ b' ≠ b)
  let K : Set Plane :=
    (⋃ B' ∈ subBalls, closure B'.toSet) ∪ (⋃ b' ∈ otherBranches, b'.toSet)
  have hK_closed : IsClosed K := by
    refine IsClosed.union ?_ ?_
    · exact isClosed_biUnion_finset fun B' _ ↦ isClosed_closure
    · exact isClosed_biUnion_finset fun b' _ ↦ b'.isClosed_toSet
  let A : Set Plane := B.toSet \ K
  have hA_open : IsOpen A := B.isOpen_toSet.sdiff hK_closed
  have hB'_disj_b : ∀ B' ∈ subBalls, Disjoint B'.toSet b.toSet := by
    intro B' hB'
    rw [Finset.mem_filter, hΘ.mem_toFinset] at hB'
    rw [Set.disjoint_left]
    intro z hzB' hzb
    have hcl := b.mem_toSet_diff_endpoints_closure hzb
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp B'.isOpen_toSet z hzB'
    obtain ⟨y, ⟨hyb, hyend⟩, hyd⟩ := Metric.mem_closure_iff.mp hcl ε hε
    rw [dist_comm] at hyd
    have hyB' : y ∈ B'.toSet := hball (Metric.mem_ball.mpr hyd)
    have hyim : y ∈ Φ.im := SegmentTree.mem_im_iff.mpr ⟨b, hb, hyb⟩
    have hmin : Θ.minBall y (hemb.im_subset hyim) = ι b := by
      rw [hemb.commutes y hyim, Φ.branchAt_eq_of_not_endpoints hb hyb hyend]
    have hsub : (ι b).toSet ⊆ B'.toSet := by
      rw [← hmin]; exact Θ.minBall_subset_of_mem_ancestors (hemb.im_subset hyim) ⟨hB'.1, hyB'⟩
    exact hB'.2.2 (hsub.trans subset_closure)
  have hb_inter_K_fin : (b.toSet ∩ K).Finite := by
    have h1 : (b.toSet ∩ ⋃ B' ∈ subBalls, closure B'.toSet).Finite := by
      rw [Set.inter_iUnion₂]
      refine subBalls.finite_toSet.biUnion fun B' hB' ↦ ?_
      refine (b.inter_frontier_ball_finite B').subset ?_
      intro z ⟨hzb, hzcl⟩
      refine ⟨hzb, hzcl, fun hzint ↦ ?_⟩
      rw [B'.isOpen_toSet.interior_eq] at hzint
      exact Set.disjoint_left.mp (hB'_disj_b B' hB') hzint hzb
    have h2 : (b.toSet ∩ ⋃ b' ∈ otherBranches, b'.toSet).Finite := by
      rw [Set.inter_iUnion₂]
      refine otherBranches.finite_toSet.biUnion fun b' hb' ↦ ?_
      have hb'm := Finset.mem_filter.mp (Finset.mem_coe.mp hb')
      have hb'_mem : b' ∈ Φ.branches := hΦ.mem_toFinset.mp hb'm.1
      by_cases hne : (b.toSet ∩ b'.toSet).Nonempty
      · obtain ⟨y, hy_eq, _⟩ := Φ.seg2 b hb b' hb'_mem hb'm.2.symm hne
        rw [hy_eq]; exact Set.finite_singleton y
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
    rw [Set.inter_union_distrib_left]
    exact h1.union h2
  have hbad_fin : ((b.toSet ∩ K) ∪ b.endpoints ∪ (avoid : Set Plane)).Finite :=
    (hb_inter_K_fin.union ((Set.finite_singleton b.p2).insert b.p1)).union avoid.finite_toSet
  have hB_b_inf : (b.toSet ∩ B.toSet).Infinite := by
    rw [Set.inter_comm] at hinter; exact b.inter_ball_infinite hinter
  have hgood_nonempty :
      ((b.toSet ∩ B.toSet) \ ((b.toSet ∩ K) ∪ b.endpoints ∪ (avoid : Set Plane))).Nonempty :=
    (hB_b_inf.sdiff hbad_fin).nonempty
  obtain ⟨ystar, ⟨hystar_b, hystar_B⟩, hystar_not⟩ := hgood_nonempty
  have hystar_notK : ystar ∉ K := fun h ↦ hystar_not (Or.inl (Or.inl ⟨hystar_b, h⟩))
  have hystar_not_end : ystar ∉ b.endpoints := fun h ↦ hystar_not (Or.inl (Or.inr h))
  have hystar_not_avoid : ystar ∉ avoid := fun h ↦ hystar_not (Or.inr h)
  have hystar_A : ystar ∈ A := ⟨hystar_B, hystar_notK⟩
  have hystar_iota : ystar ∈ (ι b).toSet :=
    hemb.diff_endpoints_subset_iota hb ⟨hystar_b, hystar_not_end⟩
  have hU_open : IsOpen (A ∩ (ι b).toSet) := hA_open.inter (ι b).isOpen_toSet
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open ystar ⟨hystar_A, hystar_iota⟩
  let r := min (δ / 4) rmax
  have hr_pos : 0 < r := lt_min (by linarith) hrmax
  have hr_le_rmax : r ≤ rmax := min_le_right _ _
  have hr_le_delta : 4 * r ≤ δ := by have := min_le_left (δ / 4) rmax; linarith
  let Bstar : OpenBall :=
    if b.isHoriz then ⟨mkPlane (ystar 0) (b.fixed + r), r, hr_pos⟩
    else ⟨mkPlane (b.fixed + r) (ystar 1), r, hr_pos⟩
  let bstar : AxisSegment :=
    if b.isHoriz then ⟨false, ystar 0, b.fixed, b.fixed + r, by linarith⟩
    else ⟨true, ystar 1, b.fixed, b.fixed + r, by linarith⟩
  have hBstar_radius : Bstar.radius = r := by
    dsimp only [Bstar]; split_ifs <;> rfl
  have hdist_center_ystar : dist Bstar.center ystar = r := by
    cases hh : b.isHoriz
    · rw [b.mem_toSet_of_vert hh] at hystar_b
      dsimp only [Bstar]; rw [hh]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsq : dist (mkPlane (b.fixed + r) (ystar 1)) ystar ^ 2 = r ^ 2 := by
        rw [dist_sq_plane, hystar_b.1]; simp
      nlinarith [dist_nonneg (x := mkPlane (b.fixed + r) (ystar 1)) (y := ystar), hr_pos]
    · rw [b.mem_toSet_of_horiz hh] at hystar_b
      dsimp only [Bstar]; rw [hh]; simp only [↓reduceIte]
      have hsq : dist (mkPlane (ystar 0) (b.fixed + r)) ystar ^ 2 = r ^ 2 := by
        rw [dist_sq_plane, hystar_b.1]; simp
      nlinarith [dist_nonneg (x := mkPlane (ystar 0) (b.fixed + r)) (y := ystar), hr_pos]
  have h2Bstar_sub_delta : Metric.ball Bstar.center (2 * Bstar.radius) ⊆ Metric.ball ystar δ := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    rw [hBstar_radius] at hz
    have htri := dist_triangle z Bstar.center ystar
    linarith [hdist_center_ystar]
  have h2Bstar_sub : Metric.ball Bstar.center (2 * Bstar.radius) ⊆ B.toSet := fun z hz ↦
    (hδ_sub (h2Bstar_sub_delta hz)).1.1
  have hcl_Bstar_sub_2 : closure Bstar.toSet ⊆ Metric.ball Bstar.center (2 * Bstar.radius) := by
    intro z hz
    rw [Bstar.closure_toSet, Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    linarith [Bstar.radius_pos]
  have hcl_Bstar_sub_U : closure Bstar.toSet ⊆ A ∩ (ι b).toSet :=
    hcl_Bstar_sub_2.trans (h2Bstar_sub_delta.trans hδ_sub)
  have hcl_Bstar_sub_B : closure Bstar.toSet ⊆ B.toSet := fun z hz ↦
    (hcl_Bstar_sub_U hz).1.1
  have hbstar_sub_cl : bstar.toSet ⊆ closure Bstar.toSet := by
    intro z hz
    rw [Bstar.closure_toSet, Metric.mem_closedBall]
    cases hh : b.isHoriz
    · dsimp only [Bstar, bstar] at hz ⊢; rw [hh] at hz ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢
      have hz' := (AxisSegment.mem_toSet_of_horiz (b := ⟨true, ystar 1, b.fixed, b.fixed + r,
        by linarith⟩) rfl).mp hz
      have hsq : dist z (mkPlane (b.fixed + r) (ystar 1)) ^ 2 ≤ r ^ 2 := by
        rw [dist_sq_plane, hz'.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, add_zero]
        have h1 : |z 0 - (b.fixed + r)| ≤ r := abs_le.mpr ⟨by linarith [hz'.2.1],
          by linarith [hz'.2.2]⟩
        nlinarith [sq_abs (z 0 - (b.fixed + r)), hr_pos]
      nlinarith [dist_nonneg (x := z) (y := mkPlane (b.fixed + r) (ystar 1)), hr_pos]
    · dsimp only [Bstar, bstar] at hz ⊢; rw [hh] at hz ⊢
      simp only [↓reduceIte] at hz ⊢
      have hz' := (AxisSegment.mem_toSet_of_vert (b := ⟨false, ystar 0, b.fixed, b.fixed + r,
        by linarith⟩) rfl).mp hz
      have hsq : dist z (mkPlane (ystar 0) (b.fixed + r)) ^ 2 ≤ r ^ 2 := by
        rw [dist_sq_plane, hz'.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, zero_add]
        have h1 : |z 1 - (b.fixed + r)| ≤ r := abs_le.mpr ⟨by linarith [hz'.2.1],
          by linarith [hz'.2.2]⟩
        nlinarith [sq_abs (z 1 - (b.fixed + r)), hr_pos]
      nlinarith [dist_nonneg (x := z) (y := mkPlane (ystar 0) (b.fixed + r)), hr_pos]
  have hystar_not_Bstar : ystar ∉ Bstar.toSet := by
    rw [OpenBall.mem_toSet, dist_comm, hdist_center_ystar, hBstar_radius]
    exact lt_irrefl r
  have hbstar_diff_sub_Bstar : bstar.toSet \ {ystar} ⊆ Bstar.toSet := by
    intro z ⟨hz, hzne⟩
    rw [OpenBall.mem_toSet]
    cases hh : b.isHoriz
    · rw [b.mem_toSet_of_vert hh] at hystar_b
      dsimp only [Bstar, bstar] at hz ⊢; rw [hh] at hz ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢
      have hz' := (AxisSegment.mem_toSet_of_horiz (b := ⟨true, ystar 1, b.fixed, b.fixed + r,
        by linarith⟩) rfl).mp hz
      have hz0_gt : b.fixed < z 0 := by
        rcases eq_or_lt_of_le hz'.2.1 with h0 | h0
        · exfalso; apply hzne
          exact PiLp.ext fun i ↦ match i with
            | 0 => by rw [← h0, hystar_b.1]
            | 1 => hz'.1
        · exact h0
      have hsq : dist z (mkPlane (b.fixed + r) (ystar 1)) ^ 2 < r ^ 2 := by
        rw [dist_sq_plane, hz'.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, add_zero]
        nlinarith [hz0_gt, hz'.2.2, hr_pos]
      nlinarith [dist_nonneg (x := z) (y := mkPlane (b.fixed + r) (ystar 1)), hr_pos]
    · rw [b.mem_toSet_of_horiz hh] at hystar_b
      dsimp only [Bstar, bstar] at hz ⊢; rw [hh] at hz ⊢
      simp only [↓reduceIte] at hz ⊢
      have hz' := (AxisSegment.mem_toSet_of_vert (b := ⟨false, ystar 0, b.fixed, b.fixed + r,
        by linarith⟩) rfl).mp hz
      have hz1_gt : b.fixed < z 1 := by
        rcases eq_or_lt_of_le hz'.2.1 with h1 | h1
        · exfalso; apply hzne
          exact PiLp.ext fun i ↦ match i with
            | 0 => hz'.1
            | 1 => by rw [← h1, hystar_b.1]
        · exact h1
      have hsq : dist z (mkPlane (ystar 0) (b.fixed + r)) ^ 2 < r ^ 2 := by
        rw [dist_sq_plane, hz'.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, zero_add]
        nlinarith [hz1_gt, hz'.2.2, hr_pos]
      nlinarith [dist_nonneg (x := z) (y := mkPlane (ystar 0) (b.fixed + r)), hr_pos]
  have hbstar_inter_b : bstar.toSet ∩ b.toSet = {ystar} := by
    ext z
    cases hh : b.isHoriz
    · rw [b.mem_toSet_of_vert hh] at hystar_b
      rw [Set.mem_inter_iff, b.mem_toSet_of_vert hh]
      dsimp only [bstar]; rw [hh]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [AxisSegment.mem_toSet_of_horiz (b := ⟨true, ystar 1, b.fixed, b.fixed + r,
        by linarith⟩) rfl]
      constructor
      · rintro ⟨⟨hz1, hz0_lo, hz0_hi⟩, hz0, _, _⟩
        have hfix : z 0 = b.fixed := hz0
        exact PiLp.ext fun i ↦ match i with
          | 0 => hfix.trans hystar_b.1.symm
          | 1 => hz1
      · rintro rfl
        exact ⟨⟨rfl, hystar_b.1 ▸ le_rfl, by linarith [hystar_b.1, hr_pos]⟩, hystar_b⟩
    · rw [b.mem_toSet_of_horiz hh] at hystar_b
      rw [Set.mem_inter_iff, b.mem_toSet_of_horiz hh]
      dsimp only [bstar]; rw [hh]; simp only [↓reduceIte]
      rw [AxisSegment.mem_toSet_of_vert (b := ⟨false, ystar 0, b.fixed, b.fixed + r,
        by linarith⟩) rfl]
      constructor
      · rintro ⟨⟨hz0, hz1_lo, hz1_hi⟩, hz1, _, _⟩
        have hfix : z 1 = b.fixed := hz1
        exact PiLp.ext fun i ↦ match i with
          | 0 => hz0
          | 1 => hfix.trans hystar_b.1.symm
      · rintro rfl
        exact ⟨⟨rfl, hystar_b.1 ▸ le_rfl, by linarith [hystar_b.1, hr_pos]⟩, hystar_b⟩
  have hbstar_p1 : bstar.p1 = ystar := by
    cases hh : b.isHoriz
    · rw [b.mem_toSet_of_vert hh] at hystar_b
      rw [AxisSegment.p1_def]
      have h1 : bstar.isHoriz = true := by dsimp only [bstar]; rw [hh]; simp
      have h2 : bstar.lo = b.fixed := by dsimp only [bstar]; rw [hh]; simp
      have h3 : bstar.fixed = ystar 1 := by dsimp only [bstar]; rw [hh]; simp
      simp only [h1, ↓reduceIte, h2, h3]
      exact PiLp.ext fun i ↦ match i with | 0 => hystar_b.1.symm | 1 => rfl
    · rw [b.mem_toSet_of_horiz hh] at hystar_b
      rw [AxisSegment.p1_def]
      have h1 : bstar.isHoriz = false := by dsimp only [bstar]; rw [hh]; simp
      have h2 : bstar.fixed = ystar 0 := by dsimp only [bstar]; rw [hh]; simp
      have h3 : bstar.lo = b.fixed := by dsimp only [bstar]; rw [hh]; simp
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
      exact PiLp.ext fun i ↦ match i with | 0 => rfl | 1 => hystar_b.1.symm
  have hystar_end_bstar : ystar ∈ bstar.endpoints := Or.inl hbstar_p1.symm
  have hBstar_disj_b : Disjoint Bstar.toSet b.toSet := by
    rw [Set.disjoint_left]
    intro z hzBstar hzb
    rw [OpenBall.mem_toSet] at hzBstar
    cases hh : b.isHoriz
    · rw [b.mem_toSet_of_vert hh] at hzb
      dsimp only [Bstar] at hzBstar; rw [hh] at hzBstar
      simp only [Bool.false_eq_true, ↓reduceIte] at hzBstar
      have hsq : r ^ 2 ≤ dist z (mkPlane (b.fixed + r) (ystar 1)) ^ 2 := by
        rw [dist_sq_plane, hzb.1]; simp only [mkPlane_zero, mkPlane_one]
        nlinarith [sq_nonneg (z 1 - ystar 1)]
      nlinarith [dist_nonneg (x := z) (y := mkPlane (b.fixed + r) (ystar 1)), hr_pos]
    · rw [b.mem_toSet_of_horiz hh] at hzb
      dsimp only [Bstar] at hzBstar; rw [hh] at hzBstar
      simp only [↓reduceIte] at hzBstar
      have hsq : r ^ 2 ≤ dist z (mkPlane (ystar 0) (b.fixed + r)) ^ 2 := by
        rw [dist_sq_plane, hzb.1]; simp only [mkPlane_zero, mkPlane_one]
        nlinarith [sq_nonneg (z 0 - ystar 0)]
      nlinarith [dist_nonneg (x := z) (y := mkPlane (ystar 0) (b.fixed + r)), hr_pos]
  have hBstar_disj_im : Disjoint Bstar.toSet Φ.im := by
    rw [Set.disjoint_left]
    intro z hzBstar hzim
    obtain ⟨b', hb', hzb'⟩ := SegmentTree.mem_im_iff.mp hzim
    by_cases hbb : b' = b
    · subst hbb; exact Set.disjoint_left.mp hBstar_disj_b hzBstar hzb'
    · have hzA : z ∈ A := (hcl_Bstar_sub_U (subset_closure hzBstar)).1
      apply hzA.2; right
      exact Set.mem_iUnion₂.mpr ⟨b', Finset.mem_filter.mpr ⟨hΦ.mem_toFinset.mpr hb', hbb⟩, hzb'⟩
  have hbstar_disj_other : ∀ b' ∈ Φ.branches, b' ≠ b → Disjoint bstar.toSet b'.toSet := by
    intro b' hb' hne
    rw [Set.disjoint_left]
    intro z hzbstar hzb'
    have hzA : z ∈ A := (hcl_Bstar_sub_U (hbstar_sub_cl hzbstar)).1
    apply hzA.2; right
    exact Set.mem_iUnion₂.mpr ⟨b', Finset.mem_filter.mpr ⟨hΦ.mem_toFinset.mpr hb', hne⟩, hzb'⟩
  have hBstar_cond_cl :
      ∀ B' ∈ Θ.balls, closure Bstar.toSet ⊆ B'.toSet ∨
        Disjoint (closure Bstar.toSet) (closure B'.toSet) := by
    intro B' hB'
    by_cases hEq : B' = ι b
    · subst hEq
      left
      exact hcl_Bstar_sub_U.trans Set.inter_subset_right
    · by_cases hinter_ib : ((ι b).toSet ∩ B'.toSet).Nonempty
      · rcases Θ.ancestors_total
            ⟨hemb.iota_mem_balls hb, hinter_ib.choose_spec.1⟩
            ⟨hB', hinter_ib.choose_spec.2⟩ with hsub | hsub
        · left
          exact (hcl_Bstar_sub_U.trans Set.inter_subset_right).trans hsub
        · right
          have hcl : closure B'.toSet ⊆ (ι b).toSet :=
            Θ.closure_subset_of_ssubset hB' (hemb.iota_mem_balls hb) hEq hsub
          have hcl_ss : closure B'.toSet ⊂ (ι b).toSet := by
            refine ⟨hcl, fun hsup ↦ ?_⟩
            have hclopen : IsClopen (ι b).toSet :=
              ⟨(Set.Subset.antisymm hsup hcl).symm ▸ isClosed_closure, (ι b).isOpen_toSet⟩
            rcases isClopen_iff.mp hclopen with hE | hU
            · exact (ι b).nonempty_toSet.ne_empty hE
            · have hnot : (ι b).center + (ι b).radius • mkPlane 1 0 ∉ (ι b).toSet := by
                rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
                  norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos (ι b).radius_pos]
                exact lt_irrefl _
              exact hnot (hU ▸ Set.mem_univ _)
          have hB'_sub : B' ∈ subBalls :=
            Finset.mem_filter.mpr ⟨hΘ.mem_toFinset.mpr hB', hcl_ss⟩
          rw [Set.disjoint_left]
          intro z hzBstar hzB'
          exact (hcl_Bstar_sub_U hzBstar).1.2
            (Or.inl (Set.mem_iUnion₂.mpr ⟨B', hB'_sub, hzB'⟩))
      · right
        have hdisj : Disjoint (ι b).toSet B'.toSet :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter_ib)
        rw [Set.disjoint_left]
        intro z hzBstar hzB'
        have hz_ib : z ∈ (ι b).toSet := (hcl_Bstar_sub_U.trans Set.inter_subset_right) hzBstar
        obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp (ι b).isOpen_toSet z hz_ib
        obtain ⟨w, hwB', hdw⟩ := Metric.mem_closure_iff.mp hzB' r' hr'
        rw [dist_comm] at hdw
        exact Set.disjoint_left.mp hdisj (hball' (Metric.mem_ball.mpr hdw)) hwB'
  have hBstar_cond :
      ∀ B' ∈ Θ.balls, closure Bstar.toSet ⊆ B'.toSet ∨ Disjoint Bstar.toSet B'.toSet := fun B' hB' ↦
    (hBstar_cond_cl B' hB').imp_right (fun h ↦ h.mono subset_closure subset_closure)
  have hBstar_not_mem : Bstar ∉ Θ.balls := by
    intro hmem
    rcases hBstar_cond Bstar hmem with hsub | hdisj
    · have hclopen : IsClopen Bstar.toSet :=
        ⟨(Set.Subset.antisymm subset_closure hsub) ▸ isClosed_closure, Bstar.isOpen_toSet⟩
      rcases isClopen_iff.mp hclopen with hE | hU
      · exact Bstar.nonempty_toSet.ne_empty hE
      · have hnot : Bstar.center + Bstar.radius • mkPlane 1 0 ∉ Bstar.toSet := by
          rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
            norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos Bstar.radius_pos]
          exact lt_irrefl _
        exact hnot (hU ▸ Set.mem_univ _)
    · exact Set.disjoint_left.mp hdisj Bstar.center_mem_toSet Bstar.center_mem_toSet
  have hbstar_not_mem : bstar ∉ Φ.branches := by
    intro hmem
    have hp2_ne : bstar.p2 ≠ ystar := fun hp2 ↦ bstar.p1_ne_p2 (hbstar_p1.trans hp2.symm)
    have hp2_Bstar : bstar.p2 ∈ Bstar.toSet :=
      hbstar_diff_sub_Bstar ⟨bstar.p2_mem_toSet, hp2_ne⟩
    have hp2_im : bstar.p2 ∈ Φ.im :=
      SegmentTree.mem_im_iff.mpr ⟨bstar, hmem, bstar.p2_mem_toSet⟩
    exact Set.disjoint_left.mp hBstar_disj_im hp2_Bstar hp2_im
  have hBstar_root_ss : Bstar.toSet ⊂ Θ.root.toSet := by
    have hsub : Bstar.toSet ⊆ Θ.root.toSet :=
      subset_closure.trans ((hcl_Bstar_sub_U.trans Set.inter_subset_right).trans
        (Θ.subset_root _ (hemb.iota_mem_balls hb)))
    refine ⟨hsub, fun hsup ↦ hBstar_not_mem ?_⟩
    have : Bstar = Θ.root := OpenBall.toSet_inj (Set.Subset.antisymm hsub hsup)
    exact this ▸ Θ.root_mem
  obtain ⟨Θ', hΘ'_root, hΘ'_balls⟩ := openBallTree_insert hΘ hBstar_root_ss hBstar_cond_cl
  obtain ⟨Φ', hΦ'_root, hΦ'_branches⟩ :=
    segmentTree_insert hb hbstar_not_mem hbstar_inter_b ⟨hystar_end_bstar, hystar_not_end⟩
      hbstar_disj_other
  let ι' := Function.update ι bstar Bstar
  have hΦ'_im : Φ'.im = Φ.im ∪ bstar.toSet := by
    ext y
    simp only [SegmentTree.mem_im_iff, hΦ'_branches, Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro ⟨b', (rfl | hb'), hy⟩
      · exact Or.inr hy
      · exact Or.inl ⟨b', hb', hy⟩
    · rintro (⟨b', hb', hy⟩ | hy)
      · exact ⟨b', Or.inr hb', hy⟩
      · exact ⟨bstar, Or.inl rfl, hy⟩
  have him_sub' : Φ'.im ⊆ Θ'.dom := by
    intro y hy
    refine Θ'.mem_dom_of_finite (hΘ'_balls ▸ hΘ.insert Bstar) ?_
    rw [hΘ'_root]
    rcases (hΦ'_im ▸ hy) with hyΦ | hybstar
    · exact (hemb.im_subset hyΦ).1
    · exact (Θ.subset_root _ (hemb.iota_mem_balls hb))
        ((hcl_Bstar_sub_U (hbstar_sub_cl hybstar)).2)
  have hcomm' : ∀ (y : Plane) (hy : y ∈ Φ'.im),
      Θ'.minBall y (him_sub' hy) = ι' (Φ'.branchAt y) := by
    intro y hy
    by_cases hyΦ : y ∈ Φ.im
    · have hnot_Bstar : y ∉ Bstar.toSet := fun h ↦ Set.disjoint_left.mp hBstar_disj_im h hyΦ
      have hphi_eq : Φ'.branchAt y = Φ.branchAt y := by
        have hb_mem := Φ.branchAt_mem hyΦ
        have hy_b := Φ.mem_branchAt hyΦ
        by_cases hyeq : y = ystar
        · have har : AttachRel bstar b :=
            ⟨fun h ↦ hbstar_not_mem (h ▸ hb), ystar, hystar_end_bstar, hystar_b⟩
          have hphi1 : Φ.branchAt ystar = b :=
            Φ.branchAt_eq_of_not_endpoints hb hystar_b hystar_not_end
          have hphi2 : Φ'.branchAt ystar = b := by
            refine Φ'.branchAt_eq_of_attach (hΦ'_branches ▸ Or.inr hb)
              (hΦ'_branches ▸ Or.inl rfl) har hystar_b ?_
            have : ystar ∈ ({ystar} : Set Plane) := rfl
            exact (hbstar_inter_b ▸ this).1
          rw [hyeq, hphi2, hphi1]
        · have hy_not_star : y ∉ bstar.toSet := by
            intro hys
            obtain ⟨b', hb', hyb'⟩ := SegmentTree.mem_im_iff.mp hyΦ
            by_cases hbb : b' = b
            · subst hbb
              have : y ∈ ({ystar} : Set Plane) := hbstar_inter_b ▸ ⟨hys, hyb'⟩
              exact hyeq this
            · exact Set.disjoint_left.mp (hbstar_disj_other b' hb' hbb) hys hyb'
          refine Φ'.branchAt_eq_of_spec hy (hΦ'_branches ▸ Or.inr hb_mem) hy_b ?_
          intro b₁ hb1 hyb1 hne
          rw [hΦ'_branches, Set.mem_insert_iff] at hb1
          rcases hb1 with rfl | hb1
          · exact False.elim (hy_not_star hyb1)
          · exact Φ.branchAt_attachRel_of_mem hyΦ hb1 hyb1 hne
      rw [hphi_eq]
      have hne_bstar : Φ.branchAt y ≠ bstar := fun h ↦ hbstar_not_mem (h ▸ Φ.branchAt_mem hyΦ)
      simp only [ι', Function.update_of_ne hne_bstar]
      rw [← hemb.commutes y hyΦ]
      refine Θ'.minBall_eq_of_subset_and_mem (him_sub' hy) ?_ ?_
      · refine ⟨hΘ'_balls ▸ Or.inr (Θ.minBall_mem_ancestors (hemb.im_subset hyΦ)).1,
          (Θ.minBall_mem_ancestors (hemb.im_subset hyΦ)).2⟩
      · intro B' ⟨hB', hyB'⟩
        rw [hΘ'_balls, Set.mem_insert_iff] at hB'
        rcases hB' with rfl | hB'
        · exact False.elim (hnot_Bstar hyB')
        · exact Θ.minBall_subset_of_mem_ancestors (hemb.im_subset hyΦ) ⟨hB', hyB'⟩
    · have hy_bstar : y ∈ bstar.toSet := (hΦ'_im ▸ hy).resolve_left hyΦ
      have hy_ne : y ≠ ystar := fun h ↦ hyΦ (h ▸ SegmentTree.mem_im_iff.mpr ⟨b, hb, hystar_b⟩)
      have hy_Bstar : y ∈ Bstar.toSet := hbstar_diff_sub_Bstar ⟨hy_bstar, hy_ne⟩
      have hphi_eq : Φ'.branchAt y = bstar := by
        refine Φ'.branchAt_eq_of_mem_diff (hΦ'_branches ▸ Or.inl rfl) hy_bstar ?_
        rintro b' hb' hne hyb'
        rw [hΦ'_branches, Set.mem_insert_iff] at hb'
        rcases hb' with rfl | hb'
        · exact hne rfl
        · exact hyΦ (SegmentTree.mem_im_iff.mpr ⟨b', hb', hyb'⟩)
      rw [hphi_eq]
      simp only [ι', Function.update_self]
      refine Θ'.minBall_eq_of_subset_and_mem (him_sub' hy)
        ⟨hΘ'_balls ▸ Or.inl rfl, hy_Bstar⟩ ?_
      intro B' ⟨hB', hyB'⟩
      rw [hΘ'_balls, Set.mem_insert_iff] at hB'
      rcases hB' with rfl | hB'
      · exact Set.Subset.rfl
      · rcases hBstar_cond B' hB' with hsub | hdisj
        · exact subset_closure.trans hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hy_Bstar hyB')
  have hlift' : ∀ b' ∈ Φ'.branches, ∀ B' ∈ Θ'.balls, (ι' b').toSet ⊂ B'.toSet →
      ∃ b'' ∈ Φ'.branches, ι' b'' = B' ∧ Φ'.AttachRelStar b' b'' := by
    intro b' hb' B' hB' hss
    rw [hΦ'_branches, Set.mem_insert_iff] at hb'
    rw [hΘ'_balls, Set.mem_insert_iff] at hB'
    rcases hb' with rfl | hb'
    · simp only [ι', Function.update_self] at hss
      rcases hB' with rfl | hB'
      · exact False.elim (hss.2 Set.Subset.rfl)
      · have hiota_sub : (ι b).toSet ⊆ B'.toSet := by
          rcases hBstar_cond B' hB' with hsub | hdisj
          · have hinter_iota : ((ι b).toSet ∩ B'.toSet).Nonempty :=
              ⟨Bstar.center, (hcl_Bstar_sub_U (subset_closure Bstar.center_mem_toSet)).2,
                hsub (subset_closure Bstar.center_mem_toSet)⟩
            rcases Θ.ancestors_total
                ⟨hemb.iota_mem_balls hb, hinter_iota.choose_spec.1⟩
                ⟨hB', hinter_iota.choose_spec.2⟩ with h1 | h1
            · exact h1
            · by_cases hEq2 : B' = ι b
              · exact hEq2 ▸ Set.Subset.rfl
              · exfalso
                have hcl := Θ.closure_subset_of_ssubset hB' (hemb.iota_mem_balls hb) hEq2 h1
                have hB'_sub : B' ∈ subBalls := by
                  refine Finset.mem_filter.mpr ⟨hΘ.mem_toFinset.mpr hB', hcl, fun hsup ↦ ?_⟩
                  have hclopen : IsClopen (ι b).toSet :=
                    ⟨(Set.Subset.antisymm hsup hcl).symm ▸ isClosed_closure, (ι b).isOpen_toSet⟩
                  rcases isClopen_iff.mp hclopen with hE | hU
                  · exact (ι b).nonempty_toSet.ne_empty hE
                  · have hnot : (ι b).center + (ι b).radius • mkPlane 1 0 ∉ (ι b).toSet := by
                      rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
                        norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
                        abs_of_pos (ι b).radius_pos]
                      exact lt_irrefl _
                    exact hnot (hU ▸ Set.mem_univ _)
                exact (hcl_Bstar_sub_U (subset_closure Bstar.center_mem_toSet)).1.2
                  (Or.inl (Set.mem_iUnion₂.mpr ⟨B', hB'_sub,
                    subset_closure (hsub (subset_closure Bstar.center_mem_toSet))⟩))
          · exact False.elim (Set.disjoint_left.mp hdisj Bstar.center_mem_toSet
              (hss.1 Bstar.center_mem_toSet))
        have har : AttachRel bstar b :=
          ⟨fun h ↦ hbstar_not_mem (h ▸ hb), ystar, hystar_end_bstar, hystar_b⟩
        have hstep0 : Φ'.AttachRelStar bstar b :=
          Relation.ReflTransGen.single ⟨hΦ'_branches ▸ Or.inl rfl, hΦ'_branches ▸ Or.inr hb, har⟩
        by_cases hEq : B' = ι b
        · subst hEq
          refine ⟨b, hΦ'_branches ▸ Or.inr hb, ?_, hstep0⟩
          exact Function.update_of_ne (fun h ↦ hbstar_not_mem (by rw [← h]; exact hb)) _ _
        · have hss_b : (ι b).toSet ⊂ B'.toSet :=
            ⟨hiota_sub, fun hsup ↦ hEq (OpenBall.toSet_inj (Set.Subset.antisymm hsup hiota_sub))⟩
          obtain ⟨b'', hb'', hbiota, hrel⟩ := hemb.lift_superset b hb B' hB' hss_b
          refine ⟨b'', hΦ'_branches ▸ Or.inr hb'', ?_, hstep0.trans ?_⟩
          · dsimp only [ι']
            rw [Function.update_of_ne (fun h ↦ hbstar_not_mem (by rw [← h]; exact hb''))]
            exact hbiota
          · clear hstep0 hbiota hb''
            induction hrel with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih =>
              exact ih.tail ⟨hΦ'_branches ▸ Or.inr hstep.1, hΦ'_branches ▸ Or.inr hstep.2.1,
                hstep.2.2⟩
    · have hne : b' ≠ bstar := fun h ↦ hbstar_not_mem (by rw [← h]; exact hb')
      rw [show ι' b' = ι b' from Function.update_of_ne hne _ _] at hss
      rcases hB' with rfl | hB'
      · exfalso
        obtain ⟨y, hy1, hy2⟩ := IsEmbedded.exists_mem_diff_endpoints b'
        have hy_iota : y ∈ (ι b').toSet := hemb.diff_endpoints_subset_iota hb' ⟨hy1, hy2⟩
        have hy_im : y ∈ Φ.im := SegmentTree.mem_im_iff.mpr ⟨b', hb', hy1⟩
        exact Set.disjoint_left.mp hBstar_disj_im (hss.1 hy_iota) hy_im
      · obtain ⟨b'', hb'', hbiota, hrel⟩ := hemb.lift_superset b' hb' B' hB' hss
        refine ⟨b'', hΦ'_branches ▸ Or.inr hb'', ?_, ?_⟩
        · rw [show ι' b'' = ι b'' from Function.update_of_ne
            (fun h ↦ hbstar_not_mem (by rw [← h]; exact hb'')) _ _]
          exact hbiota
        · clear hbiota hb''
          induction hrel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            exact ih.tail ⟨hΦ'_branches ▸ Or.inr hstep.1, hΦ'_branches ▸ Or.inr hstep.2.1,
              hstep.2.2⟩
  exact ⟨Bstar, bstar, ystar, Φ', Θ', hBstar_not_mem, hbstar_not_mem,
    hBstar_radius ▸ hr_le_rmax, hystar_not_avoid, h2Bstar_sub, hcl_Bstar_sub_B,
    hbstar_sub_cl, ⟨fun h ↦ hbstar_not_mem (h ▸ hb), ystar, hystar_end_bstar, hystar_b⟩,
    hbstar_inter_b, hystar_end_bstar, hystar_not_end, hBstar_disj_im, hBstar_cond,
    hΦ'_root, hΦ'_branches, hΘ'_root, hΘ'_balls, ⟨him_sub', hcomm', hlift'⟩⟩

end AddBranch

end Papers.arxiv_2611_12499
