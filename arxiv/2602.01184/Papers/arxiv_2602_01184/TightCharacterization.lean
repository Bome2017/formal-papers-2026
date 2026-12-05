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

public import Papers.arxiv_2602_01184.AugmentingPath
public import Papers.arxiv_2602_01184.ContractToRoot
public import Papers.arxiv_2602_01184.FillableClosure
public import Papers.arxiv_2602_01184.Tight

/-!
# Last In-Cut Edges and Tight-Set Characterization of Single-Edge Cover Failure

Develops the last in-cut edge set `lastInCutEdges` of a directed walk system, single-edge deletion
equivalences for in-edge coverability, and the characterization of when deleting a single incoming
edge `e` at `v ≠ r` restores coverability of `inEdgesAt G Set.univ v` in terms of membership of
`G.src e` in `maxTightIn G r (Set.univ \ {e}) v`.

## Main declarations

- **Last in-cut edges**: `lastInCutEdges`, `lastInCutEdges_def`, `mem_lastInCutEdges`,
  `lastInCutEdges_subset_inCut`, `lastInCutEdges_subset_iUnion`,
  `lastInCutEdges_eq_iUnion_terminalSegment`.
- **Single-edge deletion coverability and tight-set characterization**:
  `isCoverable_inEdgesAt_sdiff_singleton_iff`,
  `not_isCoverable_inEdgesAt_iff_src_mem_maxTightIn`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 3,
lines 444–580):
- Terminal-segment last in-cut edges (lines 444–448, 484–486): `lastInCutEdges`,
  `lastInCutEdges_eq_iUnion_terminalSegment`.
- Lemma `\label{lem: char no single}` (lines 464–580):
  `isCoverable_inEdgesAt_sdiff_singleton_iff`,
  `not_isCoverable_inEdgesAt_iff_src_mem_maxTightIn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 1. Last In-Cut Edges and Single-Edge Deletion Coverability -/

section LastInCutAndCover

variable {V E : Type*}

/-- The set of edges in `inCut G Set.univ U` at which some directed walk `p ∈ Ps` makes its last
entry into `U`, meaning that every vertex of `terminalSegment p e he` other than `G.src e` lies in
`U`. -/
def lastInCutEdges (G : DirectedMultigraph V E) (U : Set V) {r v : V}
    (Ps : Set (ArrowWalk G.ArrowHom r v)) : Set E :=
  {e ∈ inCut G Set.univ U |
    ∃ p ∈ Ps, ∃ he : e ∈ edgeSet p,
      ∀ x ∈ (terminalSegment p e he).vertices, x ≠ G.src e → x ∈ U}

/-- Definitional equality for `lastInCutEdges`. -/
theorem lastInCutEdges_def (G : DirectedMultigraph V E) (U : Set V) {r v : V}
    (Ps : Set (ArrowWalk G.ArrowHom r v)) :
    lastInCutEdges G U Ps =
      {e ∈ inCut G Set.univ U |
        ∃ p ∈ Ps, ∃ he : e ∈ edgeSet p,
          ∀ x ∈ (terminalSegment p e he).vertices, x ≠ G.src e → x ∈ U} := rfl

/-- Membership characterization for `lastInCutEdges`. -/
@[simp, grind =]
theorem mem_lastInCutEdges {G : DirectedMultigraph V E} {U : Set V} {r v : V}
    {Ps : Set (ArrowWalk G.ArrowHom r v)} {e : E} :
    e ∈ lastInCutEdges G U Ps ↔
      e ∈ inCut G Set.univ U ∧ ∃ p ∈ Ps, ∃ he : e ∈ edgeSet p,
        ∀ x ∈ (terminalSegment p e he).vertices, x ≠ G.src e → x ∈ U := Iff.rfl

/-- Every edge in `lastInCutEdges G U Ps` belongs to `inCut G Set.univ U`. -/
theorem lastInCutEdges_subset_inCut (G : DirectedMultigraph V E) (U : Set V) {r v : V}
    (Ps : Set (ArrowWalk G.ArrowHom r v)) :
    lastInCutEdges G U Ps ⊆ inCut G Set.univ U := fun _ he ↦ he.1

/-- Every edge in `lastInCutEdges G U Ps` belongs to the edge set of some walk in `Ps`. -/
theorem lastInCutEdges_subset_iUnion (G : DirectedMultigraph V E) (U : Set V) {r v : V}
    (Ps : Set (ArrowWalk G.ArrowHom r v)) :
    lastInCutEdges G U Ps ⊆ ⋃ p ∈ Ps, edgeSet p := fun _ ⟨_, p, hp, he, _⟩ ↦
  Set.mem_iUnion₂.mpr ⟨p, hp, he⟩

private lemma lastInCutEdge_unique_on_isPath {G : DirectedMultigraph V E} {U : Set V} {r v : V}
    {p : ArrowWalk G.ArrowHom r v} (hp : p.IsPath) {e₁ e₂ : E}
    (he₁ : e₁ ∈ edgeSet p) (he₂ : e₂ ∈ edgeSet p)
    (hc₁ : e₁ ∈ inCut G Set.univ U) (hc₂ : e₂ ∈ inCut G Set.univ U)
    (hs₁ : ∀ x ∈ (terminalSegment p e₁ he₁).vertices, x ≠ G.src e₁ → x ∈ U)
    (hs₂ : ∀ x ∈ (terminalSegment p e₂ he₂).vertices, x ≠ G.src e₂ → x ∈ U) : e₁ = e₂ := by
  by_contra hne
  rcases mem_terminalSegment_or_symm hp he₁ he₂ hne with h21 | h12
  · have hsrc : G.src e₂ = G.src e₁ := by_contra fun hne_s ↦
      hc₂.2.1 (hs₁ _ (src_mem_vertices_of_mem_edgeSet h21) hne_s)
    exact hne (src_inj_on_isPath hp he₁ he₂ hsrc.symm)
  · have hsrc : G.src e₁ = G.src e₂ := by_contra fun hne_s ↦
      hc₁.2.1 (hs₂ _ (src_mem_vertices_of_mem_edgeSet h12) hne_s)
    exact hne (src_inj_on_isPath hp he₁ he₂ hsrc)

private lemma mem_terminalSegment_of_eq {G : DirectedMultigraph V E}
    {s t : V} (p : ArrowWalk G.ArrowHom s t) {e f : E} (hef : e = f)
    (hf : f ∈ edgeSet p) : e ∈ edgeSet (terminalSegment p f hf) := by
  subst hef; exact mem_edgeSet_terminalSegment p _ _

private lemma terminalSegment_stay_of_eq {G : DirectedMultigraph V E}
    {U : Set V} {s t : V} (p : ArrowWalk G.ArrowHom s t) {e f : E} (hef : e = f)
    (hf : f ∈ edgeSet p)
    (hstay : ∀ x ∈ (terminalSegment p f hf).vertices, x ≠ G.src f → x ∈ U) :
    ∃ he : e ∈ edgeSet p, ∀ x ∈ (terminalSegment p e he).vertices, x ≠ G.src e → x ∈ U := by
  subst hef; exact ⟨hf, hstay⟩

/-- When `r ∉ U`, `v ∈ U`, and every walk in `Ps` is a simple path, `lastInCutEdges G U Ps` equals
the intersection of `inCut G Set.univ U` with the union of the edge sets of the terminal segments
starting at each path's last edge in `inCut G Set.univ U`. -/
theorem lastInCutEdges_eq_iUnion_terminalSegment {G : DirectedMultigraph V E} (U : Set V)
    {r v : V} (hrU : r ∉ U) (hvU : v ∈ U)
    {Ps : Set (ArrowWalk G.ArrowHom r v)} (hP : ∀ p ∈ Ps, p.IsPath) :
    lastInCutEdges G U Ps =
      inCut G Set.univ U ∩
        ⋃ p ∈ Ps, edgeSet (terminalSegment p (exists_last_inCut_edge p hrU hvU).choose
          (exists_last_inCut_edge p hrU hvU).choose_spec.choose) := by
  ext e
  constructor
  · rintro ⟨hecut, p, hp, hep, hstay⟩
    have hspec := (exists_last_inCut_edge p hrU hvU).choose_spec
    have heeq : e = (exists_last_inCut_edge p hrU hvU).choose :=
      lastInCutEdge_unique_on_isPath (hP p hp) hep hspec.choose hecut hspec.choose_spec.1
        hstay hspec.choose_spec.2.1
    exact ⟨hecut, Set.mem_iUnion₂.mpr ⟨p, hp,
      mem_terminalSegment_of_eq p heeq hspec.choose⟩⟩
  · rintro ⟨hecut, heU⟩
    obtain ⟨p, hp, hep⟩ := Set.mem_iUnion₂.mp heU
    have hspec := (exists_last_inCut_edge p hrU hvU).choose_spec
    have he_src : G.src e = G.src (exists_last_inCut_edge p hrU hvU).choose :=
      by_contra fun hne ↦
        hecut.2.1 (hspec.choose_spec.2.1 _ (src_mem_vertices_of_mem_edgeSet hep) hne)
    have heeq : e = (exists_last_inCut_edge p hrU hvU).choose :=
      src_inj_on_isPath (hP p hp) (terminalSegment_edgeSet_subset _ _ _ hep)
        hspec.choose he_src
    obtain ⟨hep', hstay'⟩ :=
      terminalSegment_stay_of_eq p heeq hspec.choose hspec.choose_spec.2.1
    exact ⟨hecut, p, hp, hep', hstay'⟩

private lemma exists_notMem_lastInCutEdges_of_not_isTransversal {G : DirectedMultigraph V E}
    {U : Set V} {r v : V} (hrU : r ∉ U) (hvU : v ∈ U)
    {Ps : Set (ArrowWalk G.ArrowHom r v)} (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (hnot : ¬ IsTransversal G Ps (inCut G Set.univ U)) :
    ∃ e ∈ inCut G Set.univ U, e ∉ lastInCutEdges G U Ps := by
  classical
  rw [isTransversal_iff] at hnot
  by_cases hsub : inCut G Set.univ U ⊆ ⋃ p ∈ Ps, edgeSet p
  · have hnot_uniq : ¬ ∀ p ∈ Ps, ∃! e : E, e ∈ edgeSet p ∧ e ∈ inCut G Set.univ U := fun h ↦
      hnot ⟨hsub, h⟩
    push Not at hnot_uniq
    obtain ⟨p, hp, hfail⟩ := hnot_uniq
    obtain ⟨e_last, helast_mem, helast_cut, hstay, -⟩ := exists_last_inCut_edge p hrU hvU
    have hex_other : ∃ f : E, f ∈ edgeSet p ∧ f ∈ inCut G Set.univ U ∧ f ≠ e_last := by
      by_contra hno
      push Not at hno
      exact hfail ⟨e_last, ⟨helast_mem, helast_cut⟩, fun f hf ↦ hno f hf.1 hf.2⟩
    obtain ⟨f, hf_mem, hf_cut, hf_ne⟩ := hex_other
    refine ⟨f, hf_cut, fun hlast ↦ ?_⟩
    obtain ⟨_, q, hq, hqf, hq_stay⟩ := hlast
    have hqp : q = p := by_contra fun hne ↦
      Set.disjoint_left.mp (hdisj hq hp hne) hqf hf_mem
    subst hqp
    exact hf_ne (lastInCutEdge_unique_on_isPath (hP q hq) hqf helast_mem hf_cut helast_cut
      hq_stay hstay)
  · obtain ⟨e, hecut, heP⟩ := Set.not_subset.mp hsub
    exact ⟨e, hecut, fun h ↦ heP (lastInCutEdges_subset_iUnion G U Ps h)⟩

/-- For `v ≠ r` and an incoming edge `e ∈ inEdgesAt G Set.univ v`, coverability of
`inEdgesAt G Set.univ v \ {e}` from `r` in `G` is equivalent to coverability of all incoming edges
at `v` from `r` in `restrict G (Set.univ \ {e})`. -/
theorem isCoverable_inEdgesAt_sdiff_singleton_iff {G : DirectedMultigraph V E} {r v : V}
    (hv : v ≠ r) {e : E} (he : e ∈ inEdgesAt G Set.univ v) :
    IsCoverable G r v (inEdgesAt G Set.univ v \ {e}) ↔
      IsCoverable (restrict G (Set.univ \ {e})) r v
        (inEdgesAt (restrict G (Set.univ \ {e})) Set.univ v) := by
  classical
  rw [isCoverable_iff, isCoverable_iff]
  constructor
  · rintro ⟨-, Ps, hP, hdisj, hcov⟩
    let Ps₀ : Set (ArrowWalk G.ArrowHom r v) := {p ∈ Ps | e ∉ edgeSet p}
    let lift : Ps₀ → ArrowWalk (restrict G (Set.univ \ {e})).ArrowHom r v :=
      fun p ↦ liftRestrict p.1
        (show edgeSet p.1 ⊆ Set.univ \ {e} from
          fun a ha ↦ ⟨Set.mem_univ _, fun hae ↦ p.2.2 ((Set.mem_singleton_iff.mp hae) ▸ ha)⟩)
    refine ⟨Set.Subset.rfl, Set.range lift, ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact (isPath_liftRestrict _).mpr (hP p.1 p.2.1)
    · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
      dsimp only [lift]
      rw [disjoint_edgeSet_liftRestrict_iff]
      exact hdisj p₁.2.1 p₂.2.1 fun h ↦ hne (congrArg lift (Subtype.ext h))
    · rintro ⟨a, ha⟩ ⟨_, hat⟩
      have hae : a ∉ ({e} : Set E) := ha.2
      have ha_sdiff : a ∈ inEdgesAt G Set.univ v \ {e} :=
        ⟨⟨Set.mem_univ _, hat⟩, hae⟩
      obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp (hcov ha_sdiff)
      have he_not : e ∉ edgeSet p := fun hep ↦ by
        have h1 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hv.symm (hP p hp) hap).mp hat
        have h2 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hv.symm (hP p hp) hep).mp he.2
        exact hae (h1.trans h2.symm)
      refine Set.mem_iUnion₂.mpr ⟨lift ⟨p, ⟨hp, he_not⟩⟩, ⟨⟨p, ⟨hp, he_not⟩⟩, rfl⟩, ?_⟩
      have him : Subtype.val '' edgeSet (lift ⟨p, ⟨hp, he_not⟩⟩) = edgeSet p := by
        dsimp only [lift]
        rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict]
      obtain ⟨⟨b, hb⟩, hbm, hba⟩ := him.symm ▸ hap
      dsimp at hba; subst hba; exact hbm
  · rintro ⟨-, Ps', hP', hdisj', hcov'⟩
    refine ⟨fun _ h ↦ h.1, mapRestrict '' Ps', ?_, ?_, ?_⟩
    · rintro _ ⟨p', hp', rfl⟩
      exact isPath_mapRestrict.mpr (hP' p' hp')
    · rintro _ ⟨p₁', hp₁', rfl⟩ _ ⟨p₂', hp₂', rfl⟩ hne
      rw [disjoint_edgeSet_mapRestrict_iff]
      exact hdisj' hp₁' hp₂' fun h ↦ hne (congrArg _ h)
    · rintro a ⟨⟨_, hat⟩, hae⟩
      have ha_mem : a ∈ Set.univ \ {e} := ⟨Set.mem_univ _, hae⟩
      obtain ⟨p', hp', hap'⟩ := Set.mem_iUnion₂.mp
        (hcov' (⟨Set.mem_univ _, hat⟩ :
          (⟨a, ha_mem⟩ : ↥(Set.univ \ {e})) ∈
            inEdgesAt (restrict G (Set.univ \ {e})) Set.univ v))
      refine Set.mem_iUnion₂.mpr ⟨mapRestrict p', ⟨p', hp', rfl⟩, ?_⟩
      rw [edgeSet_mapRestrict]
      exact ⟨⟨a, ha_mem⟩, hap', rfl⟩

private lemma isCoverable_inEdgesAt_insert {G : DirectedMultigraph V E} {r v : V} (hv : v ≠ r)
    {e : E} (he : e ∈ inEdgesAt G Set.univ v) (hsr : G.src e = r)
    (hcov : IsCoverable (restrict G (Set.univ \ {e})) r v
      (inEdgesAt (restrict G (Set.univ \ {e})) Set.univ v)) :
    IsCoverable G r v (inEdgesAt G Set.univ v) := by
  rw [isCoverable_iff] at hcov ⊢
  obtain ⟨-, Ps', hP', hdisj', hcov'⟩ := hcov
  let p_e : ArrowWalk G.ArrowHom r v := (nil r).cons ⟨e, hsr, he.2⟩
  have hp_e_path : p_e.IsPath := by
    rw [isPath_def, vertices_cons, vertices_nil, List.concat_eq_append, List.singleton_append]
    exact List.nodup_cons.mpr ⟨by simpa [eq_comm] using hv, List.nodup_singleton _⟩
  let Qs : Set (ArrowWalk G.ArrowHom r v) :=
    insert p_e (mapRestrict '' Ps')
  refine ⟨Set.Subset.rfl, Qs, ?_, ?_, fun a ha ↦ ?_⟩
  · rintro q (rfl | ⟨p', hp', rfl⟩)
    · exact hp_e_path
    · exact isPath_mapRestrict.mpr (hP' p' hp')
  · rintro q₁ (rfl | ⟨p₁', hp₁', rfl⟩) q₂ (rfl | ⟨p₂', hp₂', rfl⟩) hne
    · exact (hne rfl).elim
    · rw [Set.disjoint_left]
      intro a ha₁ ha₂
      simp only [p_e, edgeSet_cons, edgeSet_nil,
        Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at ha₁
      subst ha₁
      exact (edgeSet_mapRestrict_subset p₂' ha₂).2 rfl
    · rw [Set.disjoint_left]
      intro a ha₁ ha₂
      simp only [p_e, edgeSet_cons, edgeSet_nil,
        Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at ha₂
      subst ha₂
      exact (edgeSet_mapRestrict_subset p₁' ha₁).2 rfl
    · rw [disjoint_edgeSet_mapRestrict_iff]
      exact hdisj' hp₁' hp₂' fun h ↦ hne (congrArg _ h)
  · by_cases hae : a = e
    · subst hae; exact Set.mem_iUnion₂.mpr ⟨p_e, Set.mem_insert _ _, by simp [p_e]⟩
    · have ha_mem : a ∈ Set.univ \ {e} := ⟨Set.mem_univ _, hae⟩
      obtain ⟨p', hp', hap'⟩ := Set.mem_iUnion₂.mp
        (hcov' (⟨Set.mem_univ _, ha.2⟩ :
          (⟨a, ha_mem⟩ : ↥(Set.univ \ {e})) ∈
            inEdgesAt (restrict G (Set.univ \ {e})) Set.univ v))
      refine Set.mem_iUnion₂.mpr ⟨mapRestrict p', Set.mem_insert_of_mem _ ⟨p', hp', rfl⟩, ?_⟩
      rw [edgeSet_mapRestrict]
      exact ⟨⟨a, ha_mem⟩, hap', rfl⟩

end LastInCutAndCover

/-! ### 2. Tight-Set Characterization of Single-Edge Cover Failure -/

section TightCharacterization

universe u v

private lemma isFillable_of_isTransversal_inCut {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r v : V} {X : Set V} (hrX : r ∉ X)
    {Ps : Set (ArrowWalk G.ArrowHom r v)} (hP : ∀ p ∈ Ps, p.IsPath)
    (hdisj : Ps.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)))
    (htrans : IsTransversal G Ps (inCut G Set.univ X)) :
    IsFillable G r X := by
  classical
  obtain ⟨htrans_sub, htrans_uniq⟩ := isTransversal_iff.mp htrans
  have hex : ∀ a : inCut G Set.univ X, ∃ p ∈ Ps, a.1 ∈ edgeSet p := fun a ↦
    let ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp (htrans_sub a.2)
    ⟨p, hp, hap⟩
  rw [isFillable_iff]
  refine ⟨hrX, fun a ↦ initialSegment (hex a).choose a.1 (hex a).choose_spec.2,
    fun a ↦ ?_, fun a₁ a₂ hne ↦ ?_, fun a ↦ mem_edgeSet_initialSegment _ _ _⟩
  · let p := (hex a).choose
    have hp_mem := (hex a).choose_spec.1
    have ha_mem := (hex a).choose_spec.2
    have hp_init := isPath_initialSegment (hP p hp_mem) a.1 ha_mem
    have hrt : r ≠ G.tgt a.1 := fun h ↦ hrX (h ▸ a.2.2.2)
    have hlast := lastEdge_eq_of_tgt_eq hp_init (mem_edgeSet_initialSegment p a.1 ha_mem) hrt
    refine (isSetPath_root_iff_inter_inCut hrX a.2.2.2 _).mpr ⟨hp_init, Set.Subset.antisymm ?_ ?_⟩
    · intro b ⟨hb, hbcut⟩
      obtain ⟨_, -, huniq⟩ := htrans_uniq p hp_mem
      have ha_eq := huniq a.1 ⟨ha_mem, a.2⟩
      have hb_eq := huniq b ⟨initialSegment_edgeSet_subset _ _ _ hb, hbcut⟩
      exact Set.mem_singleton_iff.mpr ((hb_eq.trans ha_eq.symm).trans hlast.symm)
    · rw [Set.singleton_subset_iff, hlast]
      exact ⟨mem_edgeSet_initialSegment _ _ _, a.2⟩
  · have hp_ne : (hex a₁).choose ≠ (hex a₂).choose := fun heq ↦ by
      obtain ⟨_, -, huniq⟩ := htrans_uniq _ (hex a₁).choose_spec.1
      exact hne (Subtype.ext ((huniq a₁.1 ⟨(hex a₁).choose_spec.2, a₁.2⟩).trans
        (huniq a₂.1 ⟨heq ▸ (hex a₂).choose_spec.2, a₂.2⟩).symm))
    exact (hdisj (hex a₁).choose_spec.1 (hex a₂).choose_spec.1 hp_ne).mono
      (initialSegment_edgeSet_subset _ _ _) (initialSegment_edgeSet_subset _ _ _)

/-- Given `v ≠ r` and an incoming edge `e ∈ inEdgesAt G Set.univ v` such that
`inEdgesAt G Set.univ v \ {e}` is coverable from `r` in `G`, the full incoming edge set
`inEdgesAt G Set.univ v` fails to be coverable from `r` in `G` if and only if `G.src e` belongs to
the largest `v`-tight set `maxTightIn G r (Set.univ \ {e}) v` in `G` without `e`. -/
theorem not_isCoverable_inEdgesAt_iff_src_mem_maxTightIn {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} (hv : v ≠ r) {e : E}
    (he : e ∈ inEdgesAt G Set.univ v)
    (hcov_sdiff : IsCoverable G r v (inEdgesAt G Set.univ v \ {e})) :
    ¬ IsCoverable G r v (inEdgesAt G Set.univ v) ↔
      G.src e ∈ maxTightIn G r (Set.univ \ {e}) v := by
  classical
  have hcov_res := (isCoverable_inEdgesAt_sdiff_singleton_iff hv he).mp hcov_sdiff
  constructor
  · intro hnot
    have hur : G.src e ≠ r := fun hsr ↦ hnot (isCoverable_inEdgesAt_insert hv he hsr hcov_res)
    let T := fillableClosure G r {G.src e, v}
    have hr_notMem : r ∉ ({G.src e, v} : Set V) := fun h ↦ h.elim hur.symm hv.symm
    have hT_fill := isFillable_fillableClosure G hr_notMem
    have hrT : r ∉ T := hT_fill.root_notMem
    have huT : G.src e ∈ T := subset_fillableClosure G r {G.src e, v} (Set.mem_insert _ _)
    have hvT : v ∈ T :=
      subset_fillableClosure G r {G.src e, v} (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hT_tight : IsTightIn G r (Set.univ \ {e}) v T := by
      by_contra hnot_tight
      rw [isTightIn_iff] at hnot_tight
      push Not at hnot_tight
      obtain ⟨Ps, hP, hdisj, hcovP, hnot_trans⟩ := hnot_tight hvT hrT
      rw [inCut_sdiff_singleton_of_src_mem huT] at hnot_trans
      obtain ⟨f₀, hf₀_cut, hf₀_not⟩ := exists_notMem_lastInCutEdges_of_not_isTransversal
        hrT hvT (fun p hp ↦ (hP p hp).1) hdisj hnot_trans
      let G' := contractToRoot G Tᶜ r
      let r' : ContractVert Tᶜ r := ⟨r, Or.inr rfl⟩
      let v' : ContractVert Tᶜ r := ⟨v, Or.inl (not_not.mpr hvT)⟩
      have hv' : v' ≠ r' := fun h ↦ hv (congrArg Subtype.val h)
      have hr' : G'.IsRooted r' := isRooted_contractToRoot G hrT
      obtain ⟨Ps', hP', hdisj', hcov_Ps', hlast_Ps'⟩ :=
        liftTerminalSystemToContractToRoot hrT hvT (fun p hp ↦ (hP p hp).1) hdisj
      let e' : {a : E // G.tgt a ∉ Tᶜ} := ⟨e, not_not.mpr (he.2 ▸ hvT)⟩
      have hmiss : inEdgesAt G' Set.univ v' \ (⋃ p' ∈ Ps', edgeSet p') ⊆ {e'} := by
        rintro a' ⟨⟨_, hat⟩, haP'⟩
        apply Set.mem_singleton_iff.mpr (Subtype.ext (by_contra fun hae ↦ ?_))
        have het_v : G.tgt a'.1 = v := congrArg Subtype.val hat
        have ha_in : a'.1 ∈ inEdgesAt G (Set.univ \ {e}) v := ⟨⟨Set.mem_univ _, hae⟩, het_v⟩
        exact haP' ((hcov_Ps' a' het_v).mpr (hcovP ha_in))
      rcases augmenting_path_dichotomy_or G' hr' hv' hP' hdisj' with ⟨hI, -⟩ | ⟨-, hII⟩
      · have hcov' := isCoverable_of_optionI_sdiff_singleton G' hv' hP' hdisj' hmiss hI
        obtain ⟨-, Qs', hQ', hQ'disj, hQ'cov⟩ := isCoverable_iff.mp hcov'
        obtain ⟨Qs, hQ, hQdisj, hQcov_iff, -⟩ :=
          backwardExtendContractToRoot hv hvT hT_fill hQ' hQ'disj
        exact hnot (isCoverable_iff.mpr ⟨Set.Subset.rfl, Qs, hQ, hQdisj, fun a ha ↦
          (hQcov_iff ⟨a, not_not.mpr (ha.2 ▸ hvT)⟩ ha.2).mpr (hQ'cov ⟨Set.mem_univ _,
            Subtype.ext ha.2⟩)⟩)
      · obtain ⟨X', hvX', hrX', htrans'⟩ := optionII_iff.mp hII
        have hX'_fill : IsFillable G' r' X' :=
          isFillable_of_isTransversal_inCut hrX' hP' hdisj' htrans'
        have hX_fill := isFillable_preimage_of_isFillable_contractToRoot hT_fill hX'_fill
        let X : Set V := contractMap Tᶜ r ⁻¹' X'
        have htrans'_sub := (isTransversal_iff.mp htrans').1
        have he'_not : e' ∉ ⋃ p' ∈ Ps', edgeSet p' := fun he'P ↦ by
          obtain ⟨p', hp', hep'⟩ := Set.mem_iUnion₂.mp he'P
          obtain ⟨p, hp, hpe⟩ := Set.mem_iUnion₂.mp
            ((hcov_Ps' e' he.2).mp (Set.mem_iUnion₂.mpr ⟨p', hp', hep'⟩))
          exact ((hP p hp).2 hpe).2 rfl
        have huX : G.src e ∈ X := by
          have he'_not_cut : e' ∉ inCut G' Set.univ X' := fun hc ↦ he'_not (htrans'_sub hc)
          have he'_tgt : G'.tgt e' = v' := Subtype.ext he.2
          exact by_contra fun hns ↦ he'_not_cut ⟨Set.mem_univ _, hns, he'_tgt.symm ▸ hvX'⟩
        have hvX : v ∈ X := by
          rw [Set.mem_preimage, contractMap_notMem r (show v ∉ Tᶜ from not_not.mpr hvT)]
          exact hvX'
        have hT_sub_X : T ⊆ X := fillableClosure_minimal G
          (fun x hx ↦ hx.elim (fun h ↦ h ▸ huX) fun h ↦ h ▸ hvX) hX_fill
        let f₀' : {a : E // G.tgt a ∉ Tᶜ} := ⟨f₀, not_not.mpr hf₀_cut.2.2⟩
        have hsrc_f₀ : G'.src f₀' = r' := by
          simp only [G', contractToRoot_src,
            contractMap_mem r (show G.src f₀ ∈ Tᶜ from hf₀_cut.2.1), f₀', r']
        have hf₀_not' : f₀' ∉ ⋃ p' ∈ Ps', edgeSet p' := fun hf₀'P ↦ by
          have him : f₀ ∈ Subtype.val '' {a' : {a : E // G.tgt a ∉ Tᶜ} |
              G'.src a' = r' ∧ a' ∈ (⋃ p' ∈ Ps', edgeSet p')} :=
            ⟨f₀', ⟨hsrc_f₀, hf₀'P⟩, rfl⟩
          rw [hlast_Ps', ← lastInCutEdges_eq_iUnion_terminalSegment T hrT hvT
            (fun p hp ↦ (hP p hp).1)] at him
          exact hf₀_not him
        have hf₀'_not_cut : f₀' ∉ inCut G' Set.univ X' := fun hc ↦ hf₀_not' (htrans'_sub hc)
        have hf₀_tgt_not : G.tgt f₀ ∉ X := fun hxt ↦ by
          have hcm : contractMap Tᶜ r (G.tgt f₀) ∈ X' := hxt
          rw [contractMap_notMem r (show G.tgt f₀ ∉ Tᶜ from not_not.mpr hf₀_cut.2.2)] at hcm
          exact hf₀'_not_cut ⟨Set.mem_univ _, hsrc_f₀.symm ▸ hrX', hcm⟩
        exact hf₀_tgt_not (hT_sub_X hf₀_cut.2.2)
    exact subset_maxTightIn hT_tight huT
  · intro huT hcov
    let T := maxTightIn G r (Set.univ \ {e}) v
    have hT_tight : IsTightIn G r (Set.univ \ {e}) v T := isTightIn_maxTightIn G r _ hv
    obtain ⟨-, Ps, hP, hdisj, hcov_Ps⟩ := isCoverable_iff.mp hcov
    obtain ⟨p_e, hp_e, he_pe⟩ := Set.mem_iUnion₂.mp (hcov_Ps he)
    let Ps' := Ps \ {p_e}
    have hP'_sub : ∀ p ∈ Ps', p.IsPath ∧ edgeSet p ⊆ Set.univ \ {e} := fun p hp ↦
      ⟨hP p hp.1, fun a ha ↦ ⟨Set.mem_univ _, fun hae ↦
        Set.disjoint_left.mp (hdisj hp.1 hp_e fun h ↦ hp.2 h) ha (hae ▸ he_pe)⟩⟩
    have hcov_Ps' : inEdgesAt G (Set.univ \ {e}) v ⊆ ⋃ p ∈ Ps', edgeSet p := by
      rintro f ⟨⟨_, hfe⟩, hft⟩
      obtain ⟨p, hp, hfp⟩ := Set.mem_iUnion₂.mp (hcov_Ps ⟨Set.mem_univ _, hft⟩)
      refine Set.mem_iUnion₂.mpr ⟨p, ⟨hp, fun hpe ↦ hfe ?_⟩, hfp⟩
      subst hpe
      have h1 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hv.symm (hP p hp_e) hfp).mp hft
      have h2 := (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hv.symm (hP p hp_e) he_pe).mp he.2
      exact h1.trans h2.symm
    have htrans := (isTightIn_iff.mp hT_tight).2.2 Ps' hP'_sub
      (hdisj.mono Set.sdiff_subset) hcov_Ps'
    rw [inCut_sdiff_singleton_of_src_mem huT] at htrans
    obtain ⟨f, hf_pe, hf_cut, -⟩ := exists_last_inCut_edge p_e
      (root_notMem_maxTightIn G r (Set.univ \ {e}) v) (mem_maxTightIn_self G r _ hv)
    obtain ⟨q, hq, hfq⟩ := Set.mem_iUnion₂.mp ((isTransversal_iff.mp htrans).1 hf_cut)
    exact Set.disjoint_left.mp (hdisj hp_e hq.1 fun h ↦ hq.2 h.symm) hf_pe hfq

end TightCharacterization

end Papers.arxiv_2602_01184
