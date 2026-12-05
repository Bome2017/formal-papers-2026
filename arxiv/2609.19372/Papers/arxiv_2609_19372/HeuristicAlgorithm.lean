module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franklin Ashworth, Oliver Clarke, Jeffrey
   Giansiracusa, Jackson Jones, Julio Quijas-Aceves, Yue Ren, "The phylogenetic rank of a
   graph", arXiv:2609.19372v1, https://arxiv.org/abs/2609.19372. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19372.HeuristicExtensions

/-!
# Greedy Heuristic Algorithm and Rank-1/2 Exactness

Formalizes Algorithm 4.7 (`greedyAlgorithm`), Remark 4.8 (`pickUnrealizedDist`,
`initializeNewCoordinate`, `extensionFinal`), and Theorem 4.9
(`greedyAlgorithm_rank_eq_one_iff`, `phylogeneticRank_eq_two_of_greedyAlgorithm_rank_eq_two`) from
Section 4 of `arXiv:2609.19372v1` (`heuristicAlgorithm.tex`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_19372

section GreedyAlgorithm

/-- Ordered vertex pairs `(u, w)` realized at exact distance `G.dist u w` by `ι`. -/
noncomputable def realizedPairsOfMap {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ι : VertexPartialTreeMap G) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p : V × V ↦ ∃ (hu : p.1 ∈ ι.dom) (hw : p.2 ∈ ι.dom),
    dist (ι.toPt p.1 hu) (ι.toPt p.2 hw) = (G.dist p.1 p.2 : ℝ)

private lemma mem_realizedPairsOfMap {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ι : VertexPartialTreeMap G} {p : V × V} :
    p ∈ realizedPairsOfMap G ι ↔ ∃ (hu : p.1 ∈ ι.dom) (hw : p.2 ∈ ι.dom),
      dist (ι.toPt p.1 hu) (ι.toPt p.2 hw) = (G.dist p.1 p.2 : ℝ) := by
  classical simp [realizedPairsOfMap]

/-- Ordered distinct vertex pairs `(u, w)` (`u ≠ w`) not realized by any coordinate in `coords`. -/
noncomputable def unrealizedPairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coords : List (VertexPartialTreeMap G)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ∀ i : Fin coords.length,
    ¬ ∃ (hu : p.1 ∈ coords[i].dom) (hw : p.2 ∈ coords[i].dom),
      dist (coords[i].toPt p.1 hu) (coords[i].toPt p.2 hw) = (G.dist p.1 p.2 : ℝ)

private lemma mem_unrealizedPairs {V : Type*} [Fintype V] {G : SimpleGraph V}
    {coords : List (VertexPartialTreeMap G)} {p : V × V} :
    p ∈ unrealizedPairs G coords ↔ p.1 ≠ p.2 ∧ ∀ i : Fin coords.length,
      ¬ ∃ (hu : p.1 ∈ coords[i].dom) (hw : p.2 ∈ coords[i].dom),
        dist (coords[i].toPt p.1 hu) (coords[i].toPt p.2 hw) = (G.dist p.1 p.2 : ℝ) := by
  classical simp [unrealizedPairs]

private lemma mem_unrealizedPairs_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    {coords : List (VertexPartialTreeMap G)} {p : V × V} (hp : p ∈ unrealizedPairs G coords) :
    p.1 ≠ p.2 := (mem_unrealizedPairs.mp hp).1

/-- Remark 4.8(2): pick an unrealized pair maximizing `G.dist p.1 p.2`. -/
noncomputable def pickUnrealizedDist {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coords : List (VertexPartialTreeMap G)) (hne : (unrealizedPairs G coords).Nonempty) :
    { p : V × V // p ∈ unrealizedPairs G coords } :=
  let h := Finset.exists_max_image (unrealizedPairs G coords) (fun p ↦ G.dist p.1 p.2) hne
  ⟨h.choose, h.choose_spec.1⟩

/-- Initialize a new 2-vertex tree coordinate realizing `G.dist v w`
(`initialize_new_coordinate`). -/
noncomputable def initializeNewCoordinate {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (v w : V) (hvw : v ≠ w) :
    { ι : VertexPartialTreeMap G // ι.dom = {v, w} ∧
      ∃ hv hw, dist (ι.toPt v hv) (ι.toPt w hw) = (G.dist v w : ℝ) } := by
  have hpos : (0 : ℝ) < (G.dist v w : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt hG.dist_eq_zero_iff.mp hvw))
  let T := pathTree 1 (fun _ ↦ (G.dist v w : ℝ)) (fun _ ↦ hpos)
  let dom : Finset V := {v, w}
  let toV : ∀ x ∈ dom, Fin T.numVerts :=
    fun x _ ↦ if x = v then ⟨0, by simp [T]⟩ else ⟨1, by simp [T]⟩
  have htoV : ∀ x (hx : x ∈ dom), (toV x hx).1 = if x = v then 0 else 1 := fun x hx ↦ by
    dsimp only [toV]; split_ifs <;> rfl
  have hpref0 : pathPref 1 (fun _ ↦ (G.dist v w : ℝ)) 0 = 0 := by simp [pathPref_def]
  have hpref1 : pathPref 1 (fun _ ↦ (G.dist v w : ℝ)) 1 = (G.dist v w : ℝ) := by
    simp [pathPref_def]
  have hmem : ∀ z ∈ dom, z = v ∨ z = w := fun z hz ↦ by
    simpa only [dom, Finset.mem_insert, Finset.mem_singleton] using hz
  have hlip : ∀ x (hx : x ∈ dom) y (hy : y ∈ dom),
      dist (.vertex (toV x hx) : T.Point) (.vertex (toV y hy)) ≤ (G.dist x y : ℝ) := by
    intro x hx y hy; rw [dist_pathTree_vertex', htoV x hx, htoV y hy]
    rcases hmem x hx with hxv | hxw <;> rcases hmem y hy with hyv | hyw
    · simp [hxv, hyv]
    · simp only [hxv, hyw, ↓reduceIte, Ne.symm hvw, hpref0, hpref1, sub_zero, abs_of_pos hpos,
        le_refl]
    · simp only [hxw, hyv, ↓reduceIte, Ne.symm hvw, hpref0, hpref1, zero_sub, abs_neg,
        abs_of_pos hpos, G.dist_comm, le_refl]
    · simp [hxw, hyw]
  let hv_mem : v ∈ dom := Finset.mem_insert_self v {w}
  let hw_mem : w ∈ dom := Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  refine ⟨⟨dom, T, toV, hlip⟩, rfl, hv_mem, hw_mem, ?_⟩
  change dist (.vertex (toV v hv_mem) : T.Point) (.vertex (toV w hw_mem)) = _
  rw [dist_pathTree_vertex', htoV v hv_mem, htoV w hw_mem]
  simp only [↓reduceIte, Ne.symm hvw, hpref0, hpref1, sub_zero, abs_of_pos hpos]

/-- Total $1$-Lipschitz extension `extension_final` via Kirk's $\mathbb{R}$-tree extension
theorem. -/
noncomputable def extensionFinal {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (ι : VertexPartialTreeMap G) :
    { g : V → ι.tree.Point // (∀ u w, dist (g u) (g w) ≤ (G.dist u w : ℝ)) ∧
      ∀ v (hv : v ∈ ι.dom), g v = ι.toPt v hv } := by
  let _ : MetricSpace V := hG.metricSpace
  have hdist : ∀ u w : V, dist u w = (G.dist u w : ℝ) := fun _ _ ↦ rfl
  let A : Set V := ↑ι.dom
  let f : A → ι.tree.Point := fun v ↦ ι.toPt v.1 v.2
  have hf : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, hdist] using ι.lipschitz a.1 a.2 b.1 b.2
  have hex := Metric.IsRealTree.exists_lipschitzWith_one_extension A hf
  refine ⟨hex.choose, fun u w ↦ ?_, fun v hv ↦ hex.choose_spec.2 ⟨v, hv⟩⟩
  simpa only [NNReal.coe_one, one_mul, hdist] using hex.choose_spec.1.dist_le_mul u w

/-- All valid single-step Type 1–4 extensions of `ι` realizing `(v, w)`. -/
def CandidateExt {V : Type*} (G : SimpleGraph V) (ι : VertexPartialTreeMap G) (v w : V) :
    Set (VertexPartialTreeMap G) :=
  { ext | (∃ (hi : v ∉ ι.dom) (hj : w ∈ ι.dom) (e : Fin ι.tree.numEdges) (rev : Bool)
        (s : Type1FeasibleSol) (hs : Type1Feasible ι v w hj e rev s),
        ext = (extendType1 ι v w hi hj e rev s hs).ext) ∨
      (∃ (hw : w ∉ ι.dom) (hv : v ∈ ι.dom) (e : Fin ι.tree.numEdges) (rev : Bool)
        (s : Type1FeasibleSol) (hs : Type1Feasible ι w v hv e rev s),
        ext = (extendType1 ι w v hw hv e rev s hs).ext) ∨
      (∃ (hi : v ∉ ι.dom) (hj : w ∉ ι.dom) (hvw : v ≠ w),
        (∃ e₁ e₂ rev₁ rev₂ s hs, ext = (extendType2 ι v w hi hj hvw e₁ e₂ rev₁ rev₂ s hs).ext) ∨
        (∃ e rev s hs, ext = (extendType3 ι v w hi hj hvw e rev s hs).ext) ∨
        (∃ e rev s hs, ext = (extendType4 ι v w hi hj hvw e rev s hs).ext)) }

private lemma candidateExt_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ι ext : VertexPartialTreeMap G} {v w : V} (hext : ext ∈ CandidateExt G ι v w) :
    ext.dom = insert v (insert w ι.dom) ∧
      (∃ (hsub : ι.dom ⊆ ext.dom) (emb : ι.tree.Point → ext.tree.Point),
        Isometry emb ∧ ∀ u (hu : u ∈ ι.dom), ext.toPt u (hsub hu) = emb (ι.toPt u hu)) ∧
      (v, w) ∈ realizedPairsOfMap G ext := by
  rcases hext with ⟨hi, hj, e, rev, s, hs, rfl⟩ | ⟨hw, hv, e, rev, s, hs, rfl⟩ |
      ⟨hi, hj, hvw, h234⟩
  · let r := extendType1 ι v w hi hj e rev s hs
    obtain ⟨hsub, emb, hemb, hext, hi', hj', hd⟩ := extendType1_realizes ι v w hi hj e rev s hs
    have hdom : r.ext.dom = insert v (insert w ι.dom) := by
      ext x; simp only [r.mem_dom, Finset.mem_insert]; exact ⟨fun h ↦ by tauto, by
        rintro (rfl | rfl | h); exacts [Or.inl rfl, Or.inr hj, Or.inr h]⟩
    exact ⟨hdom, ⟨hsub, emb, hemb, hext⟩, mem_realizedPairsOfMap.mpr ⟨hi', hj', hd⟩⟩
  · let r := extendType1 ι w v hw hv e rev s hs
    obtain ⟨hsub, emb, hemb, hext, hw', hv', hd⟩ := extendType1_realizes ι w v hw hv e rev s hs
    have hdom : r.ext.dom = insert v (insert w ι.dom) := by
      ext x; simp only [r.mem_dom, Finset.mem_insert]
      refine ⟨?_, ?_⟩
      · rintro (rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h); exacts [Or.inr hv, Or.inl rfl, Or.inr h]
    rw [dist_comm, G.dist_comm] at hd
    exact ⟨hdom, ⟨hsub, emb, hemb, hext⟩, mem_realizedPairsOfMap.mpr ⟨hv', hw', hd⟩⟩
  · rcases h234 with ⟨e₁, e₂, rev₁, rev₂, s, hs, rfl⟩ | ⟨e, rev, s, hs, rfl⟩ | ⟨e, rev, s, hs, rfl⟩
    · let r := extendType2 ι v w hi hj hvw e₁ e₂ rev₁ rev₂ s hs
      obtain ⟨hsub, emb, hemb, hext, hi', hj', hd⟩ := r.realizes
      have hdom : r.ext.dom = insert v (insert w ι.dom) := by
        ext x; simp only [r.mem_dom, Finset.mem_insert]
      exact ⟨hdom, ⟨hsub, emb, hemb, hext⟩, mem_realizedPairsOfMap.mpr ⟨hi', hj', hd⟩⟩
    · let r := extendType3 ι v w hi hj hvw e rev s hs
      obtain ⟨hsub, emb, hemb, hext, hi', hj', hd⟩ := r.realizes
      have hdom : r.ext.dom = insert v (insert w ι.dom) := by
        ext x; simp only [r.mem_dom, Finset.mem_insert]
      exact ⟨hdom, ⟨hsub, emb, hemb, hext⟩, mem_realizedPairsOfMap.mpr ⟨hi', hj', hd⟩⟩
    · let r := extendType4 ι v w hi hj hvw e rev s hs
      obtain ⟨hsub, emb, hemb, hext, hi', hj', hd⟩ := r.realizes
      have hdom : r.ext.dom = insert v (insert w ι.dom) := by
        ext x; simp only [r.mem_dom, Finset.mem_insert]
      exact ⟨hdom, ⟨hsub, emb, hemb, hext⟩, mem_realizedPairsOfMap.mpr ⟨hi', hj', hd⟩⟩

private noncomputable def pickBestExt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (coords : List (VertexPartialTreeMap G)) (ι : VertexPartialTreeMap G) (v w : V)
    (hne : (CandidateExt G ι v w).Nonempty) :
    { ext : VertexPartialTreeMap G // ext ∈ CandidateExt G ι v w ∧
      ∀ ext' ∈ CandidateExt G ι v w,
        (realizedPairsOfMap G ext' ∩ unrealizedPairs G coords).card ≤
          (realizedPairsOfMap G ext ∩ unrealizedPairs G coords).card } := by
  let score (e : VertexPartialTreeMap G) : ℕ :=
    (realizedPairsOfMap G e ∩ unrealizedPairs G coords).card
  let S : Set ℕ := score '' CandidateExt G ι v w
  have hSne : S.Nonempty := hne.image score
  have hSbdd : BddAbove S := ⟨Fintype.card (V × V), by
    rintro _ ⟨e, _, rfl⟩; exact Finset.card_le_univ _⟩
  have hmem : ∃ e ∈ CandidateExt G ι v w, score e = sSup S := Nat.sSup_mem hSne hSbdd
  refine ⟨hmem.choose, hmem.choose_spec.1, fun ext' hext' ↦ ?_⟩
  change score ext' ≤ score hmem.choose
  rw [hmem.choose_spec.2]; exact le_csSup hSbdd ⟨ext', hext', rfl⟩

private noncomputable def tryExtendCoordsAux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (coords : List (VertexPartialTreeMap G)) (p : V × V)
    (hp : p ∈ unrealizedPairs G coords) (i : ℕ) :
    Option { cs : List (VertexPartialTreeMap G) //
      cs.length = coords.length ∧
        (unrealizedPairs G cs).card < (unrealizedPairs G coords).card } := by
  classical
  exact if hi : i < coords.length then
    if hne : (CandidateExt G coords[i] p.1 p.2).Nonempty then
      let best := pickBestExt G coords coords[i] p.1 p.2 hne
      some ⟨coords.set i best.1, List.length_set, Finset.card_lt_card (by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p, hp, fun hmem ↦ ?_⟩
          have hrp := mem_realizedPairsOfMap.mp (candidateExt_spec best.2.1).2.2
          have hnot := (mem_unrealizedPairs.mp hmem).2 ⟨i, by rw [List.length_set]; exact hi⟩
          rw [Fin.getElem_fin, List.getElem_set_self] at hnot
          exact hnot hrp
        · intro q hq
          rw [mem_unrealizedPairs] at hq ⊢
          refine ⟨hq.1, fun j hreal ↦ ?_⟩
          by_cases hj : j.1 = i
          · obtain rfl : j = ⟨i, hi⟩ := Fin.ext hj
            obtain ⟨hsub, emb, hemb, hext⟩ := (candidateExt_spec best.2.1).2.1
            obtain ⟨hq1, hq2, hqd⟩ := hreal
            have hnot := hq.2 ⟨i, by rw [List.length_set]; exact hi⟩
            rw [Fin.getElem_fin, List.getElem_set_self] at hnot
            refine hnot ⟨hsub hq1, hsub hq2, ?_⟩
            rw [hext q.1 hq1, hext q.2 hq2, hemb.dist_eq]; exact hqd
          · have hnot := hq.2 ⟨j.1, by rw [List.length_set]; exact j.isLt⟩
            rw [Fin.getElem_fin, List.getElem_set_ne (Ne.symm hj)] at hnot
            exact hnot hreal)⟩
    else tryExtendCoordsAux G coords p hp (i + 1)
  else none
termination_by coords.length - i

private noncomputable def greedyStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (coords : List (VertexPartialTreeMap G))
    (hne : (unrealizedPairs G coords).Nonempty) :
    { cs : List (VertexPartialTreeMap G) //
      (unrealizedPairs G cs).card < (unrealizedPairs G coords).card } :=
  let p := pickUnrealizedDist G coords hne
  match tryExtendCoordsAux G coords p.1 p.2 0 with
  | some r => ⟨r.1, r.2.2⟩
  | none =>
    let init := initializeNewCoordinate G hG p.1.1 p.1.2 (mem_unrealizedPairs_ne p.2)
    ⟨coords ++ [init.1], Finset.card_lt_card (by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨p.1, p.2, fun hmem ↦ ?_⟩
        have hnot := (mem_unrealizedPairs.mp hmem).2 ⟨coords.length, by simp⟩
        have hlast : (coords ++ [init.1])[coords.length]'(by simp) = init.1 := by simp
        rw [Fin.getElem_fin, hlast] at hnot
        exact hnot init.2.2
      · intro q hq
        rw [mem_unrealizedPairs] at hq ⊢
        refine ⟨hq.1, fun j hreal ↦ ?_⟩
        have hlt : j.1 < (coords ++ [init.1]).length := by
          simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt j.isLt
        have hnot := hq.2 ⟨j.1, hlt⟩
        rw [Fin.getElem_fin, List.getElem_append_left j.isLt] at hnot
        exact hnot hreal)⟩

private noncomputable def greedyLoop {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (coords : List (VertexPartialTreeMap G)) :
    { cs : List (VertexPartialTreeMap G) // unrealizedPairs G cs = ∅ } :=
  if hne : (unrealizedPairs G coords).Nonempty then
    let step := greedyStep G hG coords hne
    have _hdec : (unrealizedPairs G step.1).card < (unrealizedPairs G coords).card := step.2
    greedyLoop G hG step.1
  else ⟨coords, Finset.not_nonempty_iff_eq_empty.mp hne⟩
termination_by (unrealizedPairs G coords).card

/-- Output of Algorithm 4.7 (`greedyAlgorithm`): rank `r` and isometric `TreeEmbedding G hG r`. -/
structure GreedyResult {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected) where
  /-- Number of tree coordinates produced by `greedyAlgorithm`. -/ rank : ℕ
  /-- Valid isometric `TreeEmbedding` into `rank` finite metric trees. -/
  embedding : TreeEmbedding G hG rank

private noncomputable def greedyAlgorithmAux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) : GreedyResult G hG :=
  let res := greedyLoop G hG []
  let coord (i : Fin res.1.length) := extensionFinal G hG res.1[i]
  ⟨res.1.length, TreeEmbedding.ofCoordMaps G hG res.1.length (fun i ↦ res.1[i].tree)
    (fun i v ↦ (coord i).1 v) (fun i u w ↦ (coord i).2.1 u w) (fun u w huw ↦ by
      have hnot : (u, w) ∉ unrealizedPairs G res.1 := by rw [res.2]; exact Finset.notMem_empty _
      rw [mem_unrealizedPairs] at hnot
      push Not at hnot
      obtain ⟨i, hu, hw, hd⟩ := hnot huw
      refine ⟨i, le_of_eq ?_⟩
      rw [(coord i).2.2 u hu, (coord i).2.2 w hw, hd])⟩

/-- Algorithm 4.7: greedy heuristic tree-embedding algorithm. -/
noncomputable def greedyAlgorithm {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected) :
    GreedyResult G hG :=
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V; greedyAlgorithmAux G hG

/-- Exactness of `ι` on its domain `ι.dom`. -/
def IsIsometricOnDom {V : Type*} (G : SimpleGraph V) (ι : VertexPartialTreeMap G) : Prop :=
  ∀ u (hu : u ∈ ι.dom) w (hw : w ∈ ι.dom), dist (ι.toPt u hu) (ι.toPt w hw) = (G.dist u w : ℝ)

private lemma isIsometricOnDom_of_extOneRes {V : Type*} {G : SimpleGraph V}
    {ι : VertexPartialTreeMap G} {v_i : V} {o : ι.tree.Point} {ℓ : ℝ}
    (r : ExtOneRes G ι v_i o ℓ) (hiso : IsIsometricOnDom G ι)
    (hd : ∀ u (hu : u ∈ ι.dom), dist (ι.toPt u hu) o + ℓ = (G.dist v_i u : ℝ)) :
    IsIsometricOnDom G r.ext := fun a ha b hb ↦ by
  rcases (r.mem_dom a).mp ha with rfl | ha0 <;> rcases (r.mem_dom b).mp hb with rfl | hb0
  · simp
  · rw [show r.ext.toPt a ha = r.ext.toPt a r.mem_new from rfl,
      show r.ext.toPt b hb = r.ext.toPt b (r.mem_of_mem hb0) from rfl,
      r.extends_on_dom b hb0, r.dist_new_emb]; exact hd b hb0
  · rw [dist_comm, show r.ext.toPt b hb = r.ext.toPt b r.mem_new from rfl,
      show r.ext.toPt a ha = r.ext.toPt a (r.mem_of_mem ha0) from rfl,
      r.extends_on_dom a ha0, r.dist_new_emb, G.dist_comm]; exact hd a ha0
  · rw [show r.ext.toPt a ha = r.ext.toPt a (r.mem_of_mem ha0) from rfl,
      show r.ext.toPt b hb = r.ext.toPt b (r.mem_of_mem hb0) from rfl,
      r.extends_on_dom a ha0, r.extends_on_dom b hb0, r.isometry_emb.dist_eq]
    exact hiso a ha0 b hb0

private lemma isIsometricOnDom_of_extTwoRes {V : Type*} {G : SimpleGraph V}
    {ι : VertexPartialTreeMap G} {v_i v_j : V} {o₁ o₂ : ι.tree.Point} {ℓ₁ ℓ₂ : ℝ}
    (r : ExtTwoRes G ι v_i v_j o₁ o₂ ℓ₁ ℓ₂) (hiso : IsIsometricOnDom G ι)
    (hd1 : ∀ u (hu : u ∈ ι.dom), dist (ι.toPt u hu) o₁ + ℓ₁ = (G.dist v_i u : ℝ))
    (hd2 : ∀ u (hu : u ∈ ι.dom), dist (ι.toPt u hu) o₂ + ℓ₂ = (G.dist v_j u : ℝ)) :
    IsIsometricOnDom G r.ext := fun a ha b hb ↦ by
  rcases (r.mem_dom a).mp ha with rfl | rfl | ha0 <;>
    rcases (r.mem_dom b).mp hb with rfl | rfl | hb0
  · simp
  · exact r.dist_left_right
  · rw [show r.ext.toPt a ha = r.ext.toPt a r.mem_left from rfl,
      show r.ext.toPt b hb = r.ext.toPt b (r.mem_of_mem hb0) from rfl,
      r.extends_on_dom b hb0, r.dist_left_emb]; exact hd1 b hb0
  · rw [dist_comm, G.dist_comm]; exact r.dist_left_right
  · simp
  · rw [show r.ext.toPt a ha = r.ext.toPt a r.mem_right from rfl,
      show r.ext.toPt b hb = r.ext.toPt b (r.mem_of_mem hb0) from rfl,
      r.extends_on_dom b hb0, r.dist_right_emb]; exact hd2 b hb0
  · rw [dist_comm, show r.ext.toPt b hb = r.ext.toPt b r.mem_left from rfl,
      show r.ext.toPt a ha = r.ext.toPt a (r.mem_of_mem ha0) from rfl,
      r.extends_on_dom a ha0, r.dist_left_emb, G.dist_comm]; exact hd1 a ha0
  · rw [dist_comm, show r.ext.toPt b hb = r.ext.toPt b r.mem_right from rfl,
      show r.ext.toPt a ha = r.ext.toPt a (r.mem_of_mem ha0) from rfl,
      r.extends_on_dom a ha0, r.dist_right_emb, G.dist_comm]; exact hd2 a ha0
  · rw [show r.ext.toPt a ha = r.ext.toPt a (r.mem_of_mem ha0) from rfl,
      show r.ext.toPt b hb = r.ext.toPt b (r.mem_of_mem hb0) from rfl,
      r.extends_on_dom a ha0, r.extends_on_dom b hb0, r.isometry_emb.dist_eq]
    exact hiso a ha0 b hb0

private lemma rank1_type1_feasible {V : Type*} {G : SimpleGraph V} {ι : VertexPartialTreeMap G}
    {v_new v_old : V} (hv_old : v_old ∈ ι.dom) {e : Fin ι.tree.numEdges} {t ℓ : ℝ}
    (ht0 : 0 ≤ t) (htL : t ≤ ι.tree.graph.edgeLen e) (hℓ : 0 ≤ ℓ)
    (hgate : ∀ u (hu : u ∈ ι.dom),
      dist (ι.toPt u hu) (edgePoint ι.tree e false t) + ℓ = (G.dist v_new u : ℝ)) :
    Type1Feasible ι v_new v_old hv_old e false ⟨t, ι.tree.graph.edgeLen e - t, ℓ⟩ := by
  refine ⟨ht0, sub_nonneg.mpr htL, hℓ, by ring, fun hlt ↦ ?_, fun hgt ↦ ?_, fun u hu ↦ ?_⟩
  · have hd := hgate v_old hv_old
    rw [dist_vert_edgePt_split ι.tree e false ht0 (sub_nonneg.mpr htL) (by ring)] at hd
    simp only [hlt, ↓reduceIte] at hd; exact hd
  · have hd := hgate v_old hv_old
    rw [dist_vert_edgePt_split ι.tree e false ht0 (sub_nonneg.mpr htL) (by ring)] at hd
    simp only [not_lt.mpr hgt.le, ↓reduceIte] at hd; exact hd
  · have hd := hgate u hu
    rw [dist_vert_edgePt_split ι.tree e false ht0 (sub_nonneg.mpr htL) (by ring)] at hd
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · simp only [hlt, ↓reduceIte] at hd; exact hd.le
    · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hd; exact hd.le

private lemma rank_one_exists_candidate_isometric {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (T : FinMetricTree) (f : V → T.Point)
    (hf : ∀ u w, dist (f u) (f w) = (G.dist u w : ℝ)) (ι : VertexPartialTreeMap G)
    (hcard : 2 ≤ ι.dom.card) (hiso : IsIsometricOnDom G ι) {v w : V} (hvw : v ≠ w)
    (hnot : ¬ (v ∈ ι.dom ∧ w ∈ ι.dom)) :
    ∃ ext ∈ CandidateExt G ι v w, IsIsometricOnDom G ext := by
  classical
  have hE : 0 < ι.tree.numEdges := by
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ι.dom.card)
    have hpos : (0 : ℝ) < dist (ι.toPt u₁ hu₁) (ι.toPt u₂ hu₂) := by
      rw [hiso u₁ hu₁ u₂ hu₂]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt hG.dist_eq_zero_iff.mp hu12))
    have hne : ι.toVert u₁ hu₁ ≠ ι.toVert u₂ hu₂ := fun heq ↦ by
      have : ι.toPt u₁ hu₁ = ι.toPt u₂ hu₂ := congrArg MetricGraph.Point.vertex heq
      rw [this, dist_self] at hpos; linarith
    have hcardV : 1 < ι.tree.numVerts := by
      simpa only [Fintype.card_fin] using Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
    have hc := ι.tree.isMetricTree.fintype_card_eq; simp only [Fintype.card_fin] at hc; omega
  let S : Finset (Fin ι.tree.numVerts) := ι.dom.attach.image fun u ↦ ι.toVert u.1 u.2
  have hS2 : 2 ≤ S.card := by
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ι.dom.card)
    refine Finset.one_lt_card.mpr ⟨ι.toVert u₁ hu₁,
      Finset.mem_image.mpr ⟨⟨u₁, hu₁⟩, Finset.mem_attach _ _, rfl⟩,
      ι.toVert u₂ hu₂, Finset.mem_image.mpr ⟨⟨u₂, hu₂⟩, Finset.mem_attach _ _, rfl⟩, fun heq ↦ ?_⟩
    have h0 : dist (ι.toPt u₁ hu₁) (ι.toPt u₂ hu₂) = 0 := by
      change dist (.vertex (ι.toVert u₁ hu₁) : ι.tree.Point) (.vertex (ι.toVert u₂ hu₂)) = 0
      rw [heq, dist_self]
    rw [hiso u₁ hu₁ u₂ hu₂] at h0
    exact hu12 (hG.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h0))
  have hmem_pre : ∀ s : S, ∃ u : { u : V // u ∈ ι.dom }, ι.toVert u.1 u.2 = s.1 := fun s ↦ by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp s.2; exact ⟨u, hu⟩
  let u_of (s : S) := (hmem_pre s).choose
  let p : S → T.Point := fun s ↦ f (u_of s).1
  have hp : ∀ s₁ s₂ : S,
      dist (p s₁) (p s₂) = dist (.vertex s₁.1 : ι.tree.Point) (.vertex s₂.1) := fun s₁ s₂ ↦ by
    rw [hf, ← hiso _ (u_of s₁).2 _ (u_of s₂).2]
    simp only [VertexPartialTreeMap.toPt_def, u_of, (hmem_pre s₁).choose_spec,
      (hmem_pre s₂).choose_spec]
  obtain ⟨ψ, hψ, hψv⟩ := isometry_extend_of_segment_span_set (Γ := ι.tree)
    (Sub := SpanSet ι.tree S) (S := S) (fun _ hz ↦ hz) hp
  have hψ_dom : ∀ u (hu : u ∈ ι.dom), ∃ hsp : ι.toPt u hu ∈ SpanSet ι.tree S,
      ψ ⟨ι.toPt u hu, hsp⟩ = f u := fun u hu ↦ by
    let s : S := ⟨ι.toVert u hu, Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hsp : ι.toPt u hu ∈ SpanSet ι.tree S :=
      ⟨s.1, s.2, s.1, s.2, Metric.left_mem_metricSegment _ _⟩
    refine ⟨hsp, ?_⟩
    change ψ ⟨.vertex s.1, hsp⟩ = f u; rw [hψv s hsp]; apply dist_eq_zero.mp
    rw [hf, ← hiso _ (u_of s).2 u hu]
    simp only [VertexPartialTreeMap.toPt_def, u_of, (hmem_pre s).choose_spec, s, dist_self]
  have hgate_dom : ∀ (y : V) (e : Fin ι.tree.numEdges) (t : ℝ)
      (hg : edgePoint ι.tree e false t ∈ SpanSet ι.tree S)
      (hgate : ∀ x (hx : x ∈ SpanSet ι.tree S),
        dist (ψ ⟨x, hx⟩) (f y) =
          dist x (edgePoint ι.tree e false t) + dist (ψ ⟨edgePoint ι.tree e false t, hg⟩) (f y)),
      ∀ u (hu : u ∈ ι.dom), dist (ι.toPt u hu) (edgePoint ι.tree e false t) +
        dist (ψ ⟨edgePoint ι.tree e false t, hg⟩) (f y) = (G.dist y u : ℝ) := by
    intro y e t hg hgate u hu; obtain ⟨hsp, hfeq⟩ := hψ_dom u hu
    rw [← hgate _ hsp, hfeq, hf, G.dist_comm]
  by_cases hv : v ∈ ι.dom <;> by_cases hw : w ∈ ι.dom
  · exact False.elim (hnot ⟨hv, hw⟩)
  · obtain ⟨e, t, ht0, htL, hg, hgate⟩ := exists_gate_on_span ι.tree hS2 hE hψ (f w)
    let hfeas := rank1_type1_feasible hv ht0 htL dist_nonneg (hgate_dom w e t hg hgate)
    let r := extendType1 ι w v hw hv e false _ hfeas
    exact ⟨r.ext, Or.inr (Or.inl ⟨hw, hv, e, false, _, hfeas, rfl⟩),
      isIsometricOnDom_of_extOneRes r hiso (hgate_dom w e t hg hgate)⟩
  · obtain ⟨e, t, ht0, htL, hg, hgate⟩ := exists_gate_on_span ι.tree hS2 hE hψ (f v)
    let hfeas := rank1_type1_feasible hw ht0 htL dist_nonneg (hgate_dom v e t hg hgate)
    let r := extendType1 ι v w hv hw e false _ hfeas
    exact ⟨r.ext, Or.inl ⟨hv, hw, e, false, _, hfeas, rfl⟩,
      isIsometricOnDom_of_extOneRes r hiso (hgate_dom v e t hg hgate)⟩
  · obtain ⟨e₁, t₁, ht₁0, ht₁L, hg₁, hgate₁⟩ := exists_gate_on_span ι.tree hS2 hE hψ (f v)
    obtain ⟨e₂, t₂, ht₂0, ht₂L, hg₂, hgate₂⟩ := exists_gate_on_span ι.tree hS2 hE hψ (f w)
    let g₁ := edgePoint ι.tree e₁ false t₁; let g₂ := edgePoint ι.tree e₂ false t₂
    let ℓ₁ := dist (ψ ⟨g₁, hg₁⟩) (f v); let ℓ₂ := dist (ψ ⟨g₂, hg₂⟩) (f w)
    by_cases hg12 : g₁ = g₂
    · obtain ⟨m, ⟨hm1, hm2, hm3⟩, -⟩ :=
        Metric.IsRealTree.existsUnique_median (ψ ⟨g₁, hg₁⟩) (f v) (f w)
      rw [Metric.mem_metricSegment_iff] at hm1 hm2 hm3
      have hψ12 : ψ ⟨g₁, hg₁⟩ = ψ ⟨g₂, hg₂⟩ := congrArg ψ (Subtype.ext hg12)
      let s : Type3FeasibleSol :=
        ⟨t₁, ι.tree.graph.edgeLen e₁ - t₁, dist (ψ ⟨g₁, hg₁⟩) m, dist m (f v), dist m (f w)⟩
      have hm_eq : dist (ψ ⟨g₁, hg₁⟩) m + dist m (f w) = ℓ₂ := by
        dsimp only [ℓ₂]; rw [← hψ12]; exact hm3
      have hfeas : Type3Feasible ι v w e₁ false s := by
        refine ⟨ht₁0, sub_nonneg.mpr ht₁L, dist_nonneg, dist_nonneg, dist_nonneg, by ring,
          by dsimp only [s]; rw [dist_comm m (f v), hm2, hf], fun u hu ↦ ?_⟩
        have hdv := hgate_dom v e₁ t₁ hg₁ hgate₁ u hu
        have hdw := hgate_dom w e₂ t₂ hg₂ hgate₂ u hu
        have hdw' : dist (ι.toPt u hu) g₁ + (s.x_o + s.x_c2) = (G.dist u w : ℝ) := by
          dsimp only [s]; rw [hm_eq, hg12, G.dist_comm]; exact hdw
        rw [G.dist_comm] at hdv
        rw [dist_vert_edgePt_split ι.tree e₁ false ht₁0
          (sub_nonneg.mpr ht₁L) (by ring)] at hdv hdw'
        refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
        · simp only [hlt, ↓reduceIte] at hdv hdw'; exact ⟨by linarith, by linarith⟩
        · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hdv hdw'; exact ⟨by linarith, by linarith⟩
      let r := extendType3 ι v w hv hw hvw e₁ false s hfeas
      refine ⟨r.ext, Or.inr (Or.inr ⟨hv, hw, hvw, Or.inr (Or.inl ⟨e₁, false, s, hfeas, rfl⟩)⟩),
        isIsometricOnDom_of_extTwoRes r hiso ?_ ?_⟩
      · intro u hu; have hdv := hgate_dom v e₁ t₁ hg₁ hgate₁ u hu; dsimp only [s]; linarith
      · intro u hu; have hdw := hgate_dom w e₂ t₂ hg₂ hgate₂ u hu
        change dist (ι.toPt u hu) g₁ + (s.x_o + s.x_c2) = _
        dsimp only [s]; rw [hm_eq, hg12]; exact hdw
    · have hsum : ℓ₁ + dist g₁ g₂ + ℓ₂ = (G.dist v w : ℝ) := by
        have h1 : dist (f v) (ψ ⟨g₂, hg₂⟩) = dist g₁ g₂ + ℓ₁ := by
          rw [dist_comm, hgate₁ g₂ hg₂, dist_comm g₂ g₁]
        have h2 : dist (ψ ⟨g₁, hg₁⟩) (f w) = dist g₁ g₂ + ℓ₂ := hgate₂ g₁ hg₁
        have h3 : dist (ψ ⟨g₁, hg₁⟩) (ψ ⟨g₂, hg₂⟩) = dist g₁ g₂ := hψ.dist_eq _ _
        have h4 := le_max_iff.mp
          (Metric.IsRealTree.four_point_ineq (f v) (ψ ⟨g₂, hg₂⟩) (ψ ⟨g₁, hg₁⟩) (f w))
        have hge : ℓ₁ + dist g₁ g₂ + ℓ₂ ≤ dist (f v) (f w) := by
          rcases h4 with h | h
          · exfalso; linarith [dist_pos.mpr hg12, dist_comm (ψ ⟨g₁, hg₁⟩) (f v),
              dist_comm (ψ ⟨g₂, hg₂⟩) (f w)]
          · linarith [dist_comm (ψ ⟨g₁, hg₁⟩) (ψ ⟨g₂, hg₂⟩)]
        have hle : dist (f v) (f w) ≤ ℓ₁ + dist g₁ g₂ + ℓ₂ := by
          linarith [dist_triangle (f v) (ψ ⟨g₁, hg₁⟩) (f w),
            dist_triangle (ψ ⟨g₁, hg₁⟩) (ψ ⟨g₂, hg₂⟩) (f w), dist_comm (f v) (ψ ⟨g₁, hg₁⟩)]
        rw [← hf v w]; exact le_antisymm hge hle
      by_cases he12 : e₁ = e₂
      · subst he12
        have hne_t : t₁ ≠ t₂ := fun h ↦ hg12 (by simp [g₁, g₂, h])
        have hd12 : dist g₁ g₂ = |t₂ - t₁| :=
          dist_edgePoint_edgePoint_same ι.tree e₁ false ⟨ht₁0, ht₁L⟩ ⟨ht₂0, ht₂L⟩
        rcases lt_or_gt_of_ne hne_t with htlt | htgt
        · rw [abs_of_pos (sub_pos.mpr htlt)] at hd12
          let s : Type4FeasibleSol := ⟨t₁, ι.tree.graph.edgeLen e₁ - t₂, t₂ - t₁, ℓ₁, ℓ₂⟩
          have hfeas : Type4Feasible ι v w e₁ false s := by
            refine ⟨ht₁0, sub_nonneg.mpr ht₂L, sub_nonneg.mpr htlt.le, dist_nonneg, dist_nonneg,
              by ring, by linarith, fun u hu ↦ ?_⟩
            have hdv := hgate_dom v e₁ t₁ hg₁ hgate₁ u hu
            have hdw := hgate_dom w e₁ t₂ hg₂ hgate₂ u hu
            rw [G.dist_comm] at hdv; rw [G.dist_comm] at hdw
            rw [dist_vert_edgePt_split ι.tree e₁ false ht₁0
              (by linarith : 0 ≤ t₂ - t₁ + (ι.tree.graph.edgeLen e₁ - t₂)) (by ring)] at hdv
            rw [dist_vert_edgePt_split ι.tree e₁ false ht₂0 (sub_nonneg.mpr ht₂L) (by ring)] at hdw
            refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
            · simp only [hlt, ↓reduceIte] at hdv hdw; exact ⟨by linarith, by linarith⟩
            · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hdv hdw; exact ⟨by linarith, by linarith⟩
          let r := extendType4 ι v w hv hw hvw e₁ false s hfeas
          refine ⟨r.ext, Or.inr (Or.inr ⟨hv, hw, hvw, Or.inr (Or.inr ⟨e₁, false, s, hfeas, rfl⟩)⟩),
            isIsometricOnDom_of_extTwoRes r hiso (fun u hu ↦ hgate_dom v e₁ t₁ hg₁ hgate₁ u hu)
              (fun u hu ↦ by
                simpa [s, show t₁ + (t₂ - t₁) = t₂ by ring] using
                  hgate_dom w e₁ t₂ hg₂ hgate₂ u hu)⟩
        · rw [abs_of_neg (sub_neg.mpr htgt), neg_sub] at hd12
          let s : Type4FeasibleSol := ⟨ι.tree.graph.edgeLen e₁ - t₁, t₂, t₁ - t₂, ℓ₁, ℓ₂⟩
          have hg1r : edgePoint ι.tree e₁ true s.x_a = g₁ := by
            simpa [s] using edgePoint_not_rev ι.tree e₁ false t₁
          have hg2r : edgePoint ι.tree e₁ true (s.x_a + s.x_o) = g₂ := by
            simpa [s, show ι.tree.graph.edgeLen e₁ - t₁ + (t₁ - t₂) =
              ι.tree.graph.edgeLen e₁ - t₂ by ring] using edgePoint_not_rev ι.tree e₁ false t₂
          have hfeas : Type4Feasible ι v w e₁ true s := by
            refine ⟨sub_nonneg.mpr ht₁L, ht₂0, sub_nonneg.mpr htgt.le, dist_nonneg, dist_nonneg,
              by ring, by linarith, fun u hu ↦ ?_⟩
            have hdv : dist (ι.toPt u hu) g₁ + ℓ₁ = (G.dist u v : ℝ) := by
              rw [G.dist_comm]; exact hgate_dom v e₁ t₁ hg₁ hgate₁ u hu
            have hdw : dist (ι.toPt u hu) g₂ + ℓ₂ = (G.dist u w : ℝ) := by
              rw [G.dist_comm]; exact hgate_dom w e₁ t₂ hg₂ hgate₂ u hu
            rw [← hg1r, dist_vert_edgePt_split ι.tree e₁ true (sub_nonneg.mpr ht₁L)
              (by linarith : 0 ≤ (t₁ - t₂) + t₂) (by ring)] at hdv
            rw [← hg2r, show s.x_a + s.x_o = ι.tree.graph.edgeLen e₁ - t₂ by dsimp [s]; ring,
              dist_vert_edgePt_split ι.tree e₁ true (sub_nonneg.mpr ht₂L) ht₂0 (by ring)] at hdw
            refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
            · simp only [hlt, ↓reduceIte] at hdv hdw; exact ⟨by linarith, by linarith⟩
            · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hdv hdw; exact ⟨by linarith, by linarith⟩
          let r := extendType4 ι v w hv hw hvw e₁ true s hfeas
          refine ⟨r.ext, Or.inr (Or.inr ⟨hv, hw, hvw, Or.inr (Or.inr ⟨e₁, true, s, hfeas, rfl⟩)⟩),
            isIsometricOnDom_of_extTwoRes r hiso
              (fun u hu ↦ by rw [hg1r]; exact hgate_dom v e₁ t₁ hg₁ hgate₁ u hu)
              (fun u hu ↦ by rw [hg2r]; exact hgate_dom w e₁ t₂ hg₂ hgate₂ u hu)⟩
      · obtain ⟨⟨rev₁, rev₂⟩, -, hmin⟩ := Finset.exists_min_image
          (Finset.univ : Finset (Bool × Bool)) (fun p ↦ dist
            (.vertex (edgeEndpoints ι.tree e₁ p.1).2 : ι.tree.Point)
            (.vertex (edgeEndpoints ι.tree e₂ p.2).1)) Finset.univ_nonempty
        have hmin1 : dist (.vertex (edgeEndpoints ι.tree e₁ rev₁).2 : ι.tree.Point)
            (.vertex (edgeEndpoints ι.tree e₂ rev₂).1) ≤
            dist (.vertex (edgeEndpoints ι.tree e₁ rev₁).1 : ι.tree.Point)
            (.vertex (edgeEndpoints ι.tree e₂ rev₂).1) := by
          have hswap : (edgeEndpoints ι.tree e₁ (!rev₁)).2 = (edgeEndpoints ι.tree e₁ rev₁).1 := by
            cases rev₁ <;> rfl
          simpa [hswap] using hmin (!rev₁, rev₂) (Finset.mem_univ _)
        have hmin2 : dist (.vertex (edgeEndpoints ι.tree e₁ rev₁).2 : ι.tree.Point)
            (.vertex (edgeEndpoints ι.tree e₂ rev₂).1) ≤
            dist (.vertex (edgeEndpoints ι.tree e₁ rev₁).2 : ι.tree.Point)
            (.vertex (edgeEndpoints ι.tree e₂ rev₂).2) := by
          have hswap : (edgeEndpoints ι.tree e₂ (!rev₂)).1 = (edgeEndpoints ι.tree e₂ rev₂).2 := by
            cases rev₂ <;> rfl
          simpa [hswap] using hmin (rev₁, !rev₂) (Finset.mem_univ _)
        let L₁ := ι.tree.graph.edgeLen e₁; let L₂ := ι.tree.graph.edgeLen e₂
        let xa₁ := if rev₁ then L₁ - t₁ else t₁; let xb₁ := if rev₁ then t₁ else L₁ - t₁
        let xa₂ := if rev₂ then L₂ - t₂ else t₂; let xb₂ := if rev₂ then t₂ else L₂ - t₂
        have hg1r : edgePoint ι.tree e₁ rev₁ xa₁ = g₁ := by
          cases rev₁ <;> [rfl; simpa [xa₁] using edgePoint_not_rev ι.tree e₁ false t₁]
        have hg2r : edgePoint ι.tree e₂ rev₂ xa₂ = g₂ := by
          cases rev₂ <;> [rfl; simpa [xa₂] using edgePoint_not_rev ι.tree e₂ false t₂]
        have hxa1 : 0 ≤ xa₁ ∧ xa₁ ≤ L₁ := by
          cases rev₁ <;> simp [xa₁] <;> constructor <;> linarith
        have hxb1 : 0 ≤ xb₁ ∧ xa₁ + xb₁ = L₁ := by cases rev₁ <;> simp [xa₁, xb₁] <;> linarith
        have hxa2 : 0 ≤ xa₂ ∧ xa₂ ≤ L₂ := by
          cases rev₂ <;> simp [xa₂] <;> constructor <;> linarith
        have hxb2 : 0 ≤ xb₂ ∧ xa₂ + xb₂ = L₂ := by cases rev₂ <;> simp [xa₂, xb₂] <;> linarith
        have hd12 : dist g₁ g₂ =
            xb₁ + dist (.vertex (edgeEndpoints ι.tree e₁ rev₁).2 : ι.tree.Point)
              (.vertex (edgeEndpoints ι.tree e₂ rev₂).1) + xa₂ := by
          rw [← hg1r, ← hg2r, dist_edgePoint_edgePoint_distinct ι.tree he12 rev₁ rev₂ hmin1 hmin2
            hxa1.1 hxa1.2 hxa2.1 hxa2.2, show L₁ - xa₁ = xb₁ by linarith]
        let s : Type2FeasibleSol := ⟨xa₁, xb₁, ℓ₁, xa₂, xb₂, ℓ₂⟩
        have hfeas : Type2Feasible ι v w e₁ e₂ rev₁ rev₂ s := by
          refine ⟨he12, hmin1, hmin2, hxa1.1, hxb1.1, dist_nonneg, hxb1.2, hxa2.1, hxb2.1,
            dist_nonneg, hxb2.2, by linarith, fun u hu ↦ ?_⟩
          have hdv : dist (ι.toPt u hu) g₁ + ℓ₁ = (G.dist v u : ℝ) :=
            hgate_dom v e₁ t₁ hg₁ hgate₁ u hu
          have hdw : dist (ι.toPt u hu) g₂ + ℓ₂ = (G.dist w u : ℝ) :=
            hgate_dom w e₂ t₂ hg₂ hgate₂ u hu
          rw [← hg1r, dist_vert_edgePt_split ι.tree e₁ rev₁ hxa1.1 hxb1.1 hxb1.2] at hdv
          rw [← hg2r, dist_vert_edgePt_split ι.tree e₂ rev₂ hxa2.1 hxb2.1 hxb2.2] at hdw
          refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_, fun h4 ↦ ?_⟩
          · simp only [h1, ↓reduceIte] at hdv; exact hdv.le
          · simp only [not_lt.mpr h2.le, ↓reduceIte] at hdv; exact hdv.le
          · simp only [h3, ↓reduceIte] at hdw; exact hdw.le
          · simp only [not_lt.mpr h4.le, ↓reduceIte] at hdw; exact hdw.le
        let r := extendType2 ι v w hv hw hvw e₁ e₂ rev₁ rev₂ s hfeas
        refine ⟨r.ext, Or.inr (Or.inr ⟨hv, hw, hvw, Or.inl ⟨e₁, e₂, rev₁, rev₂, s, hfeas, rfl⟩⟩),
          isIsometricOnDom_of_extTwoRes r hiso
            (fun u hu ↦ by rw [hg1r]; exact hgate_dom v e₁ t₁ hg₁ hgate₁ u hu)
            (fun u hu ↦ by rw [hg2r]; exact hgate_dom w e₂ t₂ hg₂ hgate₂ u hu)⟩

private lemma greedyLoop_rank_one_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (T : FinMetricTree) (f : V → T.Point)
    (hf : ∀ u w, dist (f u) (f w) = (G.dist u w : ℝ)) :
    ∀ n : ℕ, ∀ (ι : VertexPartialTreeMap G),
      (unrealizedPairs G [ι]).card = n → 2 ≤ ι.dom.card → IsIsometricOnDom G ι →
      (greedyLoop G hG [ι]).1.length = 1 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ι hcard_un hdom2 hiso
    rw [greedyLoop]
    by_cases hne : (unrealizedPairs G [ι]).Nonempty
    · simp only [hne, ↓reduceDIte]
      let p := pickUnrealizedDist G [ι] hne
      have hp_vw : p.1.1 ≠ p.1.2 := mem_unrealizedPairs_ne p.2
      have hnot : ¬ (p.1.1 ∈ ι.dom ∧ p.1.2 ∈ ι.dom) := by
        rintro ⟨h1, h2⟩
        have hnot_r := (mem_unrealizedPairs.mp p.2).2 ⟨0, by simp⟩
        exact hnot_r ⟨h1, h2, hiso _ h1 _ h2⟩
      obtain ⟨ext₀, hext₀, hiso₀⟩ :=
        rank_one_exists_candidate_isometric hG T f hf ι hdom2 hiso hp_vw hnot
      have hcand : (CandidateExt G ι p.1.1 p.1.2).Nonempty := ⟨ext₀, hext₀⟩
      have hstep : (greedyStep G hG [ι] hne).1 =
          [(pickBestExt G [ι] ι p.1.1 p.1.2 hcand).1] := by
        dsimp only [greedyStep]
        have htry : ∃ r, tryExtendCoordsAux G [ι] p.1 p.2 0 = some r ∧
            r.1 = [(pickBestExt G [ι] ι p.1.1 p.1.2 hcand).1] := by
          unfold tryExtendCoordsAux
          simp only [List.length_singleton, zero_lt_one, ↓reduceDIte, List.getElem_cons_zero, hcand]
          exact ⟨_, rfl, by simp⟩
        obtain ⟨r, hr1, hr2⟩ := htry; rw [hr1]; exact hr2
      let ext := (pickBestExt G [ι] ι p.1.1 p.1.2 hcand).1
      have hbest := (pickBestExt G [ι] ι p.1.1 p.1.2 hcand).2
      have hspec := candidateExt_spec hbest.1; have hspec0 := candidateExt_spec hext₀
      have hdom_eq : ext.dom = ext₀.dom := hspec.1.trans hspec0.1.symm
      have heq_real : realizedPairsOfMap G ext ∩ unrealizedPairs G [ι] =
          (ext.dom ×ˢ ext.dom) ∩ unrealizedPairs G [ι] := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro q hq; rw [Finset.mem_inter] at hq ⊢; refine ⟨?_, hq.2⟩
          obtain ⟨h1, h2, -⟩ := mem_realizedPairsOfMap.mp hq.1
          exact Finset.mem_product.mpr ⟨h1, h2⟩
        · have hsub0 : (ext.dom ×ˢ ext.dom) ∩ unrealizedPairs G [ι] ⊆
              realizedPairsOfMap G ext₀ ∩ unrealizedPairs G [ι] := by
            intro q hq; rw [Finset.mem_inter] at hq ⊢; refine ⟨?_, hq.2⟩
            rw [hdom_eq, Finset.mem_product] at hq
            exact mem_realizedPairsOfMap.mpr ⟨hq.1.1, hq.1.2, hiso₀ _ hq.1.1 _ hq.1.2⟩
          exact (Finset.card_le_card hsub0).trans (hbest.2 ext₀ hext₀)
      have hiso_ext : IsIsometricOnDom G ext := by
        intro a ha b hb; by_cases hab : a = b; · subst hab; simp
        by_cases hun : (a, b) ∈ unrealizedPairs G [ι]
        · have hmem : (a, b) ∈ realizedPairsOfMap G ext ∩ unrealizedPairs G [ι] := by
            rw [heq_real, Finset.mem_inter, Finset.mem_product]; exact ⟨⟨ha, hb⟩, hun⟩
          obtain ⟨_, _, hd⟩ := mem_realizedPairsOfMap.mp (Finset.mem_inter.mp hmem).1
          exact hd
        · rw [mem_unrealizedPairs] at hun; push Not at hun
          obtain ⟨i, ha0, hb0, hd0⟩ := hun hab; obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          obtain ⟨hsub, emb, hemb, hext⟩ := hspec.2.1
          have ha0' : a ∈ ι.dom := ha0; have hb0' : b ∈ ι.dom := hb0
          rw [show ext.toPt a ha = ext.toPt a (hsub ha0') from rfl,
            show ext.toPt b hb = ext.toPt b (hsub hb0') from rfl,
            hext a ha0', hext b hb0', hemb.dist_eq]
          exact hd0
      have hdom2_ext : 2 ≤ ext.dom.card := hdom2.trans (Finset.card_le_card hspec.2.1.choose)
      have hdec := (greedyStep G hG [ι] hne).2
      rw [hstep] at hdec ⊢; rw [hcard_un] at hdec
      exact ih (unrealizedPairs G [ext]).card hdec ext rfl hdom2_ext hiso_ext
    · simp only [hne, ↓reduceDIte, List.length_singleton]

private lemma greedyAlgorithm_rank_eq_zero_of_subsingleton {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.Connected) (hsub : Subsingleton V) :
    (greedyAlgorithm G hG).rank = 0 := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  have hun : unrealizedPairs G ([] : List (VertexPartialTreeMap G)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      mem_unrealizedPairs_ne hp (hsub.elim p.1 p.2)
  change (greedyLoop G hG []).1.length = 0; rw [greedyLoop]; simp [hun]

/-- Theorem 4.9, part 1: `greedyAlgorithm` outputs
`rank = 1` if and only if `phylogeneticRank G hG = 1`. -/
theorem greedyAlgorithm_rank_eq_one_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) :
    (greedyAlgorithm G hG).rank = 1 ↔ phylogeneticRank G hG = 1 := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have hle : phylogeneticRank G hG ≤ 1 :=
      h1 ▸ phylogeneticRank_le_of_nonempty ⟨(greedyAlgorithm G hG).embedding⟩
    have hne0 : phylogeneticRank G hG ≠ 0 := fun h0 ↦ by
      have := greedyAlgorithm_rank_eq_zero_of_subsingleton G hG
        ((phylogeneticRank_eq_zero_iff G hG).mp h0)
      omega
    omega
  · obtain ⟨ι_glob⟩ := h1 ▸ exists_treeEmbedding_rank G hG
    let T := ι_glob.tree 0; let f : V → T.Point := fun v ↦ ι_glob v 0
    have hf : ∀ u w, dist (f u) (f w) = (G.dist u w : ℝ) := fun u w ↦ by
      refine le_antisymm (ι_glob.dist_coord_le 0 u w) ?_
      obtain ⟨i, hi⟩ := ι_glob.exists_coord_dist_eq (Or.inr le_rfl)
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i; exact hi.ge
    have hnt : Nontrivial V := (one_le_phylogeneticRank_iff G hG).mp (by omega)
    let _ := Fintype.ofFinite V; let _ := Classical.decEq V
    change (greedyLoop G hG []).1.length = 1
    obtain ⟨a, b, hab⟩ := hnt
    have hne0 : (unrealizedPairs G ([] : List (VertexPartialTreeMap G))).Nonempty :=
      ⟨(a, b), mem_unrealizedPairs.mpr ⟨hab, fun i ↦ i.elim0⟩⟩
    rw [greedyLoop]; simp only [hne0, ↓reduceDIte]
    let p := pickUnrealizedDist G [] hne0
    have hp_vw : p.1.1 ≠ p.1.2 := mem_unrealizedPairs_ne p.2
    let init := initializeNewCoordinate G hG p.1.1 p.1.2 hp_vw
    have hstep0 : (greedyStep G hG [] hne0).1 = [init.1] := by
      dsimp only [greedyStep]
      have hnone : tryExtendCoordsAux G [] p.1 p.2 0 = none := by unfold tryExtendCoordsAux; simp
      rw [hnone]; rfl
    rw [hstep0]
    have hdom2 : 2 ≤ init.1.dom.card := by rw [init.2.1, Finset.card_pair hp_vw]
    have hiso0 : IsIsometricOnDom G init.1 := by
      intro x hx y hy
      have hx' : x = p.1.1 ∨ x = p.1.2 := by simpa [init.2.1] using hx
      have hy' : y = p.1.1 ∨ y = p.1.2 := by simpa [init.2.1] using hy
      obtain ⟨h1, h2, hd⟩ := init.2.2
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · simp
      · exact hd
      · rw [dist_comm]; exact hd.trans (congrArg Nat.cast G.dist_comm)
      · simp
    exact greedyLoop_rank_one_invariant G hG T f hf _ init.1 rfl hdom2 hiso0

/-- Theorem 4.9, part 2: if `greedyAlgorithm`
outputs `rank = 2`, then `phylogeneticRank G hG = 2`. -/
theorem phylogeneticRank_eq_two_of_greedyAlgorithm_rank_eq_two {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : G.Connected) (hr : (greedyAlgorithm G hG).rank = 2) :
    phylogeneticRank G hG = 2 := by
  have hle : phylogeneticRank G hG ≤ 2 :=
    hr ▸ phylogeneticRank_le_of_nonempty ⟨(greedyAlgorithm G hG).embedding⟩
  have hne0 : phylogeneticRank G hG ≠ 0 := fun h0 ↦ by
    have := greedyAlgorithm_rank_eq_zero_of_subsingleton G hG
      ((phylogeneticRank_eq_zero_iff G hG).mp h0)
    omega
  have hne1 : phylogeneticRank G hG ≠ 1 := fun h1 ↦ by
    have := (greedyAlgorithm_rank_eq_one_iff G hG).mpr h1; omega
  omega

end GreedyAlgorithm

end Papers.arxiv_2609_19372
