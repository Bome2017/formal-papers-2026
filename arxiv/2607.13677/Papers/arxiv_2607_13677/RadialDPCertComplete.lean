module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.RadialDPCertCompleteComp

import Mathlib.Tactic.Linarith

/-!
# Completeness and `O(log n)` Size Bounds for Parametric Treedepth-DP Certification on `R(G)`

Proves the generic completeness theorem `exists_radialCert` (`main.tex:1250-1390`) for the
parametric 1-round local certification engine `RadialCert proto` (`RadialDPCert.lean`), building on
the per-component builder `exists_compBuildData` in `RadialDPCertCompleteComp.lean`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section RadialCertComplete

/-- Verify `ParentChildMatch` along a spanning-tree edge `D.S.td.parent ch = some par`. -/
private lemma parentChildMatch_of_compBuildData {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : PlanarMap G} {vid : V → ℕ} {faceIdFn : Face M → ℕ × ℕ}
    {p : ℕ} {proto : DPProto p} {color : V ⊕ Face M → Fin (planarColorNum p)}
    {rotRoot : V → G.Dart} {faceRoot : Face M → G.Dart}
    {s : Fin (colorSubsets (planarColorNum p) p).length}
    {K : ((augRadialGraph M).induce
      {x : V ⊕ Face M |
        color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent}
    {M_tab : ℕ} (D : CompBuildData M vid faceIdFn proto color rotRoot faceRoot s K M_tab)
    {ch par : {x : V ⊕ Face M | ∃ hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp}}
    (hp : D.S.td.parent ch = some par) :
    ParentChildMatch (nodeIdOf vid faceIdFn par.1) (D.nodeRec par) (D.nodeRec ch) := by
  let _ : DecidableEq (Face M) := Classical.decEq _
  simp only [CompBuildData.nodeRec_eq]
  have hlev : (D.S.td.level par).1 + 1 = (D.S.td.level ch).1 := (D.S.level_child_eq hp).symm
  refine ⟨(D.rootId_eq ch).trans (D.rootId_eq par).symm,
    by rw [D.parentId_eq ch, hp], hlev, ?_⟩
  have hanc_sub : ∀ i : Fin ((D.S.td.level par).1 + 1),
      (D.S.ancAtChild ch (Fin.cast hlev i).castSucc).1 = (D.S.ancAtChild par i).1 := fun i ↦ by
    have hi_lt : (Fin.cast hlev i).castSucc.1 < (D.S.td.level ch).1 := by
      change i.1 < (D.S.td.level ch).1; omega
    rw [SpanningTD.ancAtChild_eq, dite_eq_left hi_lt, D.S.ancAt_child_eq hp ⟨_, hi_lt⟩,
      SpanningTD.ancAtChild_eq]
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 h1).elim
    · exact (h1 h3).elim
    · rfl
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [D.ancInfo_eq ch, D.ancInfo_eq par]
    simp only [FinAncInfo.ofLocalAncInfo_anc, LocalAncInfo.map_anc, planarLocalAncInfo_anc,
      hanc_sub i]
  · rw [D.ancInfo_eq ch, D.ancInfo_eq par]
    simp only [FinAncInfo.ofLocalAncInfo_adjRad, LocalAncInfo.map_adjRad]
    apply Bool.eq_iff_iff.mpr
    simp only [planarLocalAncInfo_adjRad, hanc_sub i, hanc_sub j]
  · rw [D.ancInfo_eq ch, D.ancInfo_eq par]
    simp only [FinAncInfo.ofLocalAncInfo_adjG, LocalAncInfo.map_adjG]
    apply Bool.eq_iff_iff.mpr
    simp only [planarLocalAncInfo_adjG, hanc_sub i, hanc_sub j]
  · rw [D.ancInfo_eq ch, D.ancInfo_eq par]
    simp only [FinAncInfo.ofLocalAncInfo_edgeFaces, LocalAncInfo.map_edgeFaces]
    congr 1
    by_cases hG : (planarLocalAncInfo M (fun k ↦ (D.S.ancAtChild par k).1)).adjG i j = true
    · obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp hG
      rw [planarLocalAncInfo_edgeFaces_of_adj ((hanc_sub i).trans hu) ((hanc_sub j).trans hw) hadj,
        planarLocalAncInfo_edgeFaces_of_adj hu hw hadj]
    · have hGF : (planarLocalAncInfo M (fun k ↦ (D.S.ancAtChild par k).1)).adjG i j = false :=
        Bool.eq_false_iff.mpr hG
      have hGFc : (planarLocalAncInfo M (fun k ↦ (D.S.ancAtChild ch k).1)).adjG
          (Fin.cast hlev i).castSucc (Fin.cast hlev j).castSucc = false := by
        apply Bool.eq_false_iff.mpr; intro h
        obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
        exact hG ((planarLocalAncInfo_adjG _ _ _).mpr
          ⟨u, w, (hanc_sub i) ▸ hu, (hanc_sub j) ▸ hw, hadj⟩)
      rw [planarLocalAncInfo_edgeFaces_of_adjG_false hGFc,
        planarLocalAncInfo_edgeFaces_of_adjG_false hGF]

/-- Membership of a vertex in its own connected component's support. -/
private lemma mem_supp_self {W : Type*} {H : SimpleGraph W} (w : W) :
    w ∈ (H.connectedComponentMk w).supp :=
  (ConnectedComponent.mem_supp_iff (H.connectedComponentMk w) w).mpr rfl

/-- **Completeness of `RadialDPCert`**: given a finite connected nontrivial `2`-vertex-connected
Wagner-planar graph `G` with combinatorial planar map `M`, injective identifiers `vid < idBound`,
and a bounded DP table oracle for every `≤ p`-color component of `R(G)`, constructs a
`RadialCert proto` assignment passing `RadialLocalOK` at every vertex with bit length
`≤ radialCertSlope p * Nat.log 2 B_raw + radialCertConst p + radialCertTabFactor p * M_tab`. -/
theorem exists_radialCert {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hW : G.IsWagnerPlanar) (hconn : G.Connected) (hnt : Nontrivial V)
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    {vid : V → ℕ} (hid : Function.Injective vid) {idBound : ℕ} (hid_lt : ∀ v, vid v < idBound)
    {p : ℕ} (hp : 1 ≤ p) (proto : DPProto p) [DecidableEq (RadialCert proto)]
    (M_tab : ℕ)
    (horacle :
      ∀ (faceIdFn : Face M → ℕ × ℕ) (_hfid_inj : Function.Injective faceIdFn)
        (_hfid_bd : ∀ f, (faceIdFn f).1 ≤ max idBound (6 * Fintype.card V + 2) ∧
          (faceIdFn f).2 ≤ max idBound (6 * Fintype.card V + 2))
        (color : V ⊕ Face M → Fin (planarColorNum p))
        (s : Fin (colorSubsets (planarColorNum p) p).length),
        let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
        let H_I := (augRadialGraph M).induce {x : V ⊕ Face M | color x ∈ I}
        ∀ (K : H_I.ConnectedComponent),
          let KSet : Set (V ⊕ Face M) := {x : V ⊕ Face M | ∃ hx : color x ∈ I, ⟨x, hx⟩ ∈ K.supp}
          ∀ (S : SpanningTD ((augRadialGraph M).induce KSet) (planarTreeHeight p))
            (children : KSet → List KSet)
            (_hch_nd : ∀ x, (children x).Nodup)
            (_hch_mem : ∀ x u, u ∈ children x ↔ S.td.parent u = some x),
            ∃ (tab : ∀ x : KSet, proto.Tab (S.td.level x))
              (pref : ∀ x : KSet, Fin (children x).length → proto.Tab ((S.td.level x : ℕ) + 1)),
              (∀ x, children x = [] →
                proto.checkLeaf (S.td.level x)
                  (FinAncInfo.ofLocalAncInfo
                    ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
                      (nodeIdOf vid faceIdFn) isVertNat))
                  (nodeIdOf vid faceIdFn x.1) (tab x)) ∧
              (∀ (x : KSet) (hpos : 0 < (children x).length)
                  (hlev : (S.td.level ((children x)[0]'hpos) : ℕ) = (S.td.level x : ℕ) + 1),
                pref x ⟨0, hpos⟩ = proto.tabCast hlev (tab ((children x)[0]'hpos))) ∧
              (∀ (x : KSet) (j : ℕ) (hj : j + 1 < (children x).length)
                  (hlev : (S.td.level ((children x)[j + 1]'hj) : ℕ) = (S.td.level x : ℕ) + 1),
                proto.checkMerge ((S.td.level x : ℕ) + 1)
                  (FinAncInfo.ofLocalAncInfo
                    ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
                      (nodeIdOf vid faceIdFn) isVertNat))
                  (pref x ⟨j, by omega⟩) (proto.tabCast hlev (tab ((children x)[j + 1]'hj)))
                  (pref x ⟨j + 1, hj⟩)) ∧
              (∀ (x : KSet) (hpos : 0 < (children x).length),
                proto.checkParent (S.td.level x)
                  (FinAncInfo.ofLocalAncInfo
                    ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
                      (nodeIdOf vid faceIdFn) isVertNat))
                  (pref x ⟨(children x).length - 1, Nat.sub_lt hpos (by omega)⟩) (tab x)) ∧
              proto.checkRoot (proto.tabCast S.level_root (tab S.root)) ∧
              (∀ x, ((proto.tabCodec (S.td.level x)).enc (tab x)).length ≤ M_tab) ∧
              (∀ x j, ((proto.tabCodec ((S.td.level x : ℕ) + 1)).enc (pref x j)).length ≤ M_tab)) :
    ∃ cert : V → RadialCert proto,
      (∀ v : V,
        RadialLocalOK proto (vid v) (cert v)
          ((G.neighborFinset v).image fun u ↦ (vid u, cert u))) ∧
      (∀ v : V,
        let B_raw := max idBound (6 * Fintype.card V + 2)
        ((radialCertCodec proto).enc (cert v)).length ≤
          radialCertSlope p * Nat.log 2 B_raw + radialCertConst p +
            radialCertTabFactor p * M_tab) := by
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have _ : Finite (Face M) := finite_face M
  let _ : DecidableEq (Face M) := Classical.decEq _
  let B_raw := max idBound (6 * Fintype.card V + 2)
  let B_node := 2 * (B_raw + 1) ^ 2 + 1
  have hvid_le : ∀ v : V, vid v ≤ B_raw := fun v ↦
    le_trans (le_of_lt (hid_lt v)) (le_max_left _ _)
  -- Step 1: Pick `rotRoot` and `faceRoot`, defining injective `faceIdFn` and `nodeId`.
  have hrot_ex : ∀ v : V, ∃ d : G.Dart, d.fst = v := fun v ↦ by
    obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨q⟩ := hconn.preconnected v w
    cases q with
    | nil => exact (hvw rfl).elim
    | @cons _ u _ huv _ => exact ⟨⟨(v, u), huv⟩, rfl⟩
  let rotRoot : V → G.Dart := fun v ↦ (hrot_ex v).choose
  have hrotRoot : ∀ v, (rotRoot v).fst = v := fun v ↦ (hrot_ex v).choose_spec
  let faceRoot : Face M → G.Dart := fun f ↦ (faceOf_surjective M f).choose
  have hfaceRoot : ∀ f, faceOf M (faceRoot f) = f := fun f ↦ (faceOf_surjective M f).choose_spec
  let faceIdFn : Face M → ℕ × ℕ := fun f ↦ (vid (faceRoot f).fst, vid (faceRoot f).snd)
  have hfid_inj : Function.Injective faceIdFn := fun f₁ f₂ h ↦ by
    have h1 : (faceRoot f₁).fst = (faceRoot f₂).fst := hid (congrArg Prod.fst h)
    have h2 : (faceRoot f₁).snd = (faceRoot f₂).snd := hid (congrArg Prod.snd h)
    have hd : faceRoot f₁ = faceRoot f₂ := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
    rw [← hfaceRoot f₁, ← hfaceRoot f₂, hd]
  have hfid_bd : ∀ f, (faceIdFn f).1 ≤ B_raw ∧ (faceIdFn f).2 ≤ B_raw :=
    fun f ↦ ⟨hvid_le _, hvid_le _⟩
  let nodeId : V ⊕ Face M → ℕ := nodeIdOf vid faceIdFn
  have hnode_inj : Function.Injective nodeId := nodeIdOf_injective hid hfid_inj
  have hnode_le : ∀ x : V ⊕ Face M, nodeId x ≤ B_node := nodeIdOf_le_nodeBound hvid_le hfid_bd
  -- Step 2: Obtain low-treedepth coloring of `R(G)` and build `CompBuildData` per `(s, K)`.
  obtain ⟨color, hcolor⟩ :=
    exists_lowTreedepthColoring_isWagnerPlanar hp (augRadialGraph_isWagnerPlanar h2 M)
  have htd_sub : ∀ s : Fin (colorSubsets (planarColorNum p) p).length,
      HasTreedepthLe
        ((augRadialGraph M).induce
          {x : V ⊕ Face M | color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2})
        (planarTDHeight p) := fun s ↦ by
    set L := (colorSubsets (planarColorNum p) p)[s.1]'s.2
    have hsp := colorSubsets_spec (List.getElem_mem s.2)
    have hcard : L.toFinset.card ≤ p := by
      rw [List.toFinset_card_of_nodup hsp.1]; exact hsp.2
    have h1 := hcolor L.toFinset hcard
    have heq : {x : V ⊕ Face M | color x ∈ L.toFinset} = {x : V ⊕ Face M | color x ∈ L} := by
      ext x; simp
    rwa [heq] at h1
  let compOf (s : Fin (colorSubsets (planarColorNum p) p).length)
      (K : ((augRadialGraph M).induce
        {x : V ⊕ Face M |
          color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent) :
      CompBuildData M vid faceIdFn proto color rotRoot faceRoot s K M_tab :=
    Classical.choice (exists_compBuildData M hid faceIdFn hfid_inj proto color
      rotRoot hrotRoot faceRoot hfaceRoot s (htd_sub s) K M_tab
      (horacle faceIdFn hfid_inj hfid_bd color s K))
  -- Step 3: Assemble global `nodePayload` and `dartAux`.
  let mkEntry (x : V ⊕ Face M) (s : Fin (colorSubsets (planarColorNum p) p).length) :
      Option (TDNodeRec proto) :=
    let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
    let H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
    if hx : color x ∈ I then
      let K := H_I.connectedComponentMk ⟨x, hx⟩
      some ((compOf s K).nodeRec ⟨x, hx, mem_supp_self _⟩)
    else none
  let nodePayload (x : V ⊕ Face M) : NodePayload proto := ⟨color x, mkEntry x⟩
  let dartAux (d : G.Dart) : DartAuxRec proto :=
    { vertSlot := fun s ↦
        let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
        let H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
        if hv : color (.inl d.fst) ∈ I then
          let K := H_I.connectedComponentMk ⟨.inl d.fst, hv⟩
          let D := compOf s K
          let k := (permOrbitEquiv M.rot (rotRoot d.fst)).symm
            ⟨d, M.sameCycle_of_fst_eq _ _ (hrotRoot d.fst)⟩
          some ⟨D.S.td.level ⟨.inl d.fst, hv, mem_supp_self _⟩,
            D.vertAux d.fst ⟨hv, mem_supp_self _⟩ k⟩
        else none
      faceSlot := fun s ↦
        let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
        let H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
        let f := faceOf M d
        if hf : color (.inr f) ∈ I then
          let K := H_I.connectedComponentMk ⟨.inr f, hf⟩
          let D := compOf s K
          let k := (permOrbitEquiv M.facePerm (faceRoot f)).symm
            ⟨d, (faceOf_eq_iff M).mp (hfaceRoot f)⟩
          some ⟨D.S.td.level ⟨.inr f, hf, mem_supp_self _⟩,
            D.faceAux f ⟨hf, mem_supp_self _⟩ k⟩
        else none }
  -- Step 4: Build `PlanarMapCert` via `exists_planarMapCert` and define `cert`.
  let _ : DecidableEq (NodePayload proto) := Classical.decEq _
  let _ : DecidableEq (DartAuxRec proto) := Classical.decEq _
  obtain ⟨pmap, hpmap_ok, hpmap_dart, hpmap_bd⟩ :=
    exists_planarMapCert hW hconn hnt M hid hid_lt rotRoot hrotRoot faceRoot hfaceRoot
      (fun f ↦ nodePayload (.inr f)) dartAux
  let cert : V → RadialCert proto := fun v ↦ ⟨nodePayload (.inl v), pmap v⟩
  -- Helper connecting `mkEntry y s` with `compOf s K`'s `slotOf` for adjacent `x, y`.
  have hmkEntry_adj : ∀ (s : Fin (colorSubsets (planarColorNum p) p).length)
      {x y : V ⊕ Face M} (hx : color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2)
      (hxy : (augRadialGraph M).Adj x y),
      let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
      let H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
      let K := H_I.connectedComponentMk ⟨x, hx⟩
      let KSet : Set (V ⊕ Face M) := {z : V ⊕ Face M | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp}
      mkEntry y s = @dite _ (y ∈ KSet) (Classical.propDecidable _)
        (fun hy ↦ some ((compOf s K).nodeRec ⟨y, hy⟩)) (fun _ ↦ none) := by
    intro s x y hx hxy I H_I K KSet
    dsimp only [mkEntry]
    by_cases hyc : color y ∈ I
    · have hreach : H_I.Reachable ⟨x, hx⟩ ⟨y, hyc⟩ :=
        Adj.reachable (G := H_I) (show (augRadialGraph M).Adj x y from hxy)
      have hKeq : H_I.connectedComponentMk ⟨y, hyc⟩ = K :=
        (ConnectedComponent.sound hreach).symm
      have hyK : y ∈ KSet := ⟨hyc, (ConnectedComponent.mem_supp_iff K ⟨y, hyc⟩).mpr hKeq⟩
      rw [dite_eq_left hyc, dite_eq_left hyK]
      have hcongr : ∀ (K₁ K₂ : H_I.ConnectedComponent) (hK : K₁ = K₂)
          (h1 : ⟨y, hyc⟩ ∈ K₁.supp) (h2 : ⟨y, hyc⟩ ∈ K₂.supp),
          (compOf s K₁).nodeRec ⟨y, hyc, h1⟩ = (compOf s K₂).nodeRec ⟨y, hyc, h2⟩ := by
        rintro K₁ _ rfl _ _; rfl
      exact congrArg some (hcongr _ _ hKeq (mem_supp_self _) hyK.choose_spec)
    · have hnyK : y ∉ KSet := fun h ↦ hyc h.choose
      rw [dite_eq_right hyc, dite_eq_right hnyK]
  -- Helper: canonical `DartRec` returned by `edgeOutDart` / `edgeInDart`.
  let mkR (d : G.Dart) : DartRec (NodePayload proto) (DartAuxRec proto) :=
    let eRot := permOrbitEquiv M.rot (rotRoot d.fst)
    let eFace := permOrbitEquiv M.facePerm (faceRoot (faceOf M d))
    ⟨(eRot.symm ⟨d, M.sameCycle_of_fst_eq _ _ (hrotRoot d.fst)⟩).1,
     vid (M.rot d).snd,
     faceIdFn (faceOf M d),
     (eFace.symm ⟨d, (faceOf_eq_iff M).mp (hfaceRoot (faceOf M d))⟩).1,
     permOrbitPeriod M.facePerm (faceRoot (faceOf M d)),
     nodePayload (.inr (faceOf M d)),
     dartAux d⟩
  have hmkR_out : ∀ d : G.Dart,
      edgeOutDart (vid d.fst) (vid d.snd) (pmap d.fst) (pmap d.snd) = some (mkR d) :=
    fun d ↦ (hpmap_dart d).1
  have hmkR_in : ∀ d : G.Dart,
      edgeInDart (vid d.snd) (vid d.fst) (pmap d.snd) (pmap d.fst) = some (mkR d) :=
    fun d ↦ (hpmap_dart d).2
  refine ⟨cert, fun v ↦ ⟨?_, fun s ↦ ⟨?_, ?_, ?_, ?_⟩⟩, fun v ↦ ?_⟩
  · -- Clause (0): `checkPlanarMapCert = true`.
    dsimp only
    have himg : ((G.neighborFinset v).image fun u ↦ (vid u, cert u)).image
        (fun q ↦ (q.1, q.2.pmap)) =
        (G.neighborFinset v).image fun u ↦ (vid u, pmap u) := by
      ext p; simp [cert]
    rw [himg]; exact hpmap_ok v
  · -- Clause (1a): vertex entry presence iff `color (.inl v) ∈ I`.
    dsimp only [cert, nodePayload, mkEntry]
    split_ifs with hv <;> simp [hv]
  · -- Clause (1b): vertex-level checks whenever `(cert v).node.entries s = some recV`.
    intro recV hrecV
    set I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
    set H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
    have hv : color (.inl v) ∈ I := by
      dsimp only [cert, nodePayload, mkEntry] at hrecV
      split_ifs at hrecV with h; exact h
    let K := H_I.connectedComponentMk ⟨.inl v, hv⟩
    let D := compOf s K
    let xV : {z : V ⊕ Face M | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp} :=
      ⟨.inl v, hv, mem_supp_self _⟩
    have hrecV_eq : recV = D.nodeRec xV := by
      dsimp only [cert, nodePayload, mkEntry] at hrecV
      rw [dite_eq_left hv] at hrecV
      exact (Option.some.inj hrecV).symm
    rw [CompBuildData.nodeRec_eq] at hrecV_eq
    subst hrecV_eq
    have hlast_anc : (D.S.ancAtChild xV (Fin.last (D.S.td.level xV).1)).1 = .inl v := by
      rw [SpanningTD.ancAtChild_eq, dite_eq_right (by simp)]
    have hA_eq := D.ancInfo_eq xV
    have hA_anc : ∀ k : Fin ((D.S.td.level xV).1 + 1),
        (D.nodeData xV).ancInfo.anc k = nodeId (D.S.ancAtChild xV k).1 := fun k ↦ by
      rw [hA_eq, FinAncInfo.ofLocalAncInfo_anc, LocalAncInfo.map_anc, planarLocalAncInfo_anc]
    refine ⟨?_, ?_, ?_, ?_, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hA_anc, hlast_anc]; rfl
    · rw [hA_eq, FinAncInfo.ofLocalAncInfo_adjRad, LocalAncInfo.map_adjRad]
      exact Bool.eq_false_iff.mpr fun h ↦
        (radialGraph M).loopless.irrefl _ ((planarLocalAncInfo_adjRad _ _ _).mp h)
    · rw [hA_eq, FinAncInfo.ofLocalAncInfo_adjG, LocalAncInfo.map_adjG]
      exact Bool.eq_false_iff.mpr fun h ↦ by
        obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
        exact G.loopless.irrefl u (Sum.inl.inj (hu.symm.trans hw) ▸ hadj)
    · rw [hA_eq, FinAncInfo.ofLocalAncInfo_edgeFaces, LocalAncInfo.map_edgeFaces]
      have hGF : (planarLocalAncInfo M (fun k ↦ (D.S.ancAtChild xV k).1)).adjG
          (Fin.last (D.S.td.level xV).1) (Fin.last (D.S.td.level xV).1) = false :=
        Bool.eq_false_iff.mpr fun h ↦ by
          obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
          exact G.loopless.irrefl u (Sum.inl.inj (hu.symm.trans hw) ▸ hadj)
      rw [planarLocalAncInfo_edgeFaces_of_adjG_false hGF]; rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hA_eq, FinAncInfo.ofLocalAncInfo_adjRad, LocalAncInfo.map_adjRad,
          planarLocalAncInfo_adjRad, hlast_anc]
        constructor
        · intro hrad
          cases hax : (D.S.ancAtChild xV i.castSucc).1 with
          | inl u => rw [hax] at hrad; exact (radialGraph_adj_inl_inl M u v hrad).elim
          | inr f =>
            rw [hax] at hrad
            obtain ⟨d, hdf, hdv⟩ := (vertexIncidentFace_iff M).mp hrad
            subst hdv
            refine ⟨(vid d.snd, cert d.snd),
              Finset.mem_image_of_mem _ ((G.mem_neighborFinset d.fst d.snd).mpr d.adj),
              mkR d, hmkR_out d, ?_⟩
            rw [← hA_eq, hA_anc, hax, ← hdf]; rfl
        · rintro ⟨q, hq, r, hr, hanc⟩
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
          let d : G.Dart := ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
          have hr_eq : r = mkR d := Option.some.inj (hr.symm.trans (hmkR_out d))
          subst hr_eq
          rw [← hA_eq] at hanc
          have hax : (D.S.ancAtChild xV i.castSucc).1 = .inr (faceOf M d) :=
            hnode_inj ((hA_anc i.castSucc).symm.trans hanc)
          rw [hax]
          exact (radialGraph_adj_inr_inl M (faceOf M d) v).mpr (vertexIncidentFace_fst M d)
      · rw [hA_eq]; simp only [FinAncInfo.ofLocalAncInfo_adjRad, LocalAncInfo.map_adjRad]
        apply Bool.eq_iff_iff.mpr; simp only [planarLocalAncInfo_adjRad]
        exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      · rw [hA_eq, FinAncInfo.ofLocalAncInfo_adjG, LocalAncInfo.map_adjG,
          planarLocalAncInfo_adjG, hlast_anc]
        constructor
        · rintro ⟨u, w, hu, hw, hadj⟩
          have hwv : w = v := Sum.inl.inj hw.symm; subst hwv
          refine ⟨(vid u, cert u),
            Finset.mem_image_of_mem _ ((G.mem_neighborFinset w u).mpr hadj.symm), ?_⟩
          rw [← hA_eq, hA_anc, hu]; rfl
        · rintro ⟨q, hq, hanc⟩
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
          rw [← hA_eq] at hanc
          have hax : (D.S.ancAtChild xV i.castSucc).1 = .inl w :=
            hnode_inj ((hA_anc i.castSucc).symm.trans hanc)
          exact ⟨w, v, hax, rfl, ((G.mem_neighborFinset v w).mp hw).symm⟩
      · rw [hA_eq]; simp only [FinAncInfo.ofLocalAncInfo_adjG, LocalAncInfo.map_adjG]
        apply Bool.eq_iff_iff.mpr; simp only [planarLocalAncInfo_adjG]
        constructor <;> (rintro ⟨a, b, ha, hb, hab⟩; exact ⟨b, a, hb, ha, hab.symm⟩)
      · intro q hq hanc rOut rIn hrOut hrIn
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
        have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        let dOut : G.Dart := ⟨(v, w), hadj⟩
        let dIn : G.Dart := ⟨(w, v), hadj.symm⟩
        have hrOut_eq : rOut = mkR dOut := Option.some.inj (hrOut.symm.trans (hmkR_out dOut))
        have hrIn_eq : rIn = mkR dIn := Option.some.inj (hrIn.symm.trans (hmkR_in dIn))
        subst hrOut_eq; subst hrIn_eq
        have hax : (D.S.ancAtChild xV i.castSucc).1 = .inl w :=
          hnode_inj ((hA_anc i.castSucc).symm.trans hanc)
        have hsym_iff : faceNodeId (faceIdFn (faceOf M dIn)) =
            faceNodeId (faceIdFn (faceOf M dOut)) ↔ faceOf M dIn = faceOf M dOut :=
          ⟨fun h ↦ hfid_inj (faceNodeId_injective h), fun h ↦ by rw [h]⟩
        constructor
        · rw [hA_eq, FinAncInfo.ofLocalAncInfo_edgeFaces, LocalAncInfo.map_edgeFaces,
            planarLocalAncInfo_edgeFaces_of_adj hax hlast_anc hadj.symm]
          split_ifs with h1 h2 h3
          · rfl
          · exact (h2 (hsym_iff.mpr h1)).elim
          · exact (h1 (hsym_iff.mp h3)).elim
          · rfl
        · rw [hA_eq, FinAncInfo.ofLocalAncInfo_edgeFaces, LocalAncInfo.map_edgeFaces,
            planarLocalAncInfo_edgeFaces_of_adj hlast_anc hax hadj]
          split_ifs with h1 h2 h3
          · rfl
          · exact (h2 (hsym_iff.mpr h1.symm).symm).elim
          · exact (h1 (hsym_iff.mp h3.symm).symm).elim
          · rfl
      · intro hno
        have hGF1 : (planarLocalAncInfo M (fun k ↦ (D.S.ancAtChild xV k).1)).adjG
            i.castSucc (Fin.last (D.S.td.level xV).1) = false := by
          apply Bool.eq_false_iff.mpr; intro h
          obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
          have hwv : w = v := Sum.inl.inj (hlast_anc.symm.trans hw).symm; subst hwv
          exact hno ⟨(vid u, cert u),
            Finset.mem_image_of_mem _ ((G.mem_neighborFinset w u).mpr hadj.symm),
            by rw [hA_anc, hu]; rfl⟩
        have hGF2 : (planarLocalAncInfo M (fun k ↦ (D.S.ancAtChild xV k).1)).adjG
            (Fin.last (D.S.td.level xV).1) i.castSucc = false := by
          apply Bool.eq_false_iff.mpr; intro h
          obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
          exact Bool.false_ne_true (hGF1.symm.trans ((planarLocalAncInfo_adjG _ _ _).mpr
            ⟨w, u, hw, hu, hadj.symm⟩))
        rw [hA_eq]
        simp only [FinAncInfo.ofLocalAncInfo_edgeFaces, LocalAncInfo.map_edgeFaces,
          planarLocalAncInfo_edgeFaces_of_adjG_false hGF1,
          planarLocalAncInfo_edgeFaces_of_adjG_false hGF2, List.map_nil, and_self]
    · -- Root vs non-root parent link for vertex `v`.
      by_cases h0 : (D.S.td.level xV).1 = 0
      · rw [dite_eq_left h0]
        have hx_root : xV = D.S.root := by
          by_contra hne
          obtain ⟨par, _, _, hlev⟩ := D.S.parent_of_ne_root xV hne
          omega
        refine ⟨by rw [D.rootId_eq xV, ← hx_root]; rfl,
          by rw [D.parentId_eq xV, hx_root, D.S.parent_root]; rw [← hx_root]; rfl, ?_⟩
        have hrt : ∀ (x : {z : V ⊕ Face M | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp})
            (h0' : (D.S.td.level x).1 = 0), x = D.S.root →
            proto.checkRoot (proto.tabCast h0' (D.nodeData x).tab) := by
          rintro _ h0' rfl; exact D.root_ok
        exact hrt xV h0 hx_root
      · rw [dite_eq_right h0]
        have hx_ne : xV ≠ D.S.root := fun h ↦ h0 (by rw [h, D.S.level_root])
        obtain ⟨par, hpar, _, _⟩ := D.S.parent_of_ne_root xV hx_ne
        refine ⟨fun hEq ↦ hx_ne (Subtype.ext (hnode_inj
            ((D.rootId_eq xV).symm.trans (show (D.nodeData xV).rootId = nodeId (.inl v) from hEq))
            ).symm), ?_⟩
        have htag := D.parentDart_spec xV par hpar
        have hpm := parentChildMatch_of_compBuildData D hpar
        rcases par with ⟨par, hparK⟩
        cases par with
        | inl w =>
          obtain ⟨hadj, hpd⟩ := htag
          have hpd2 : (D.nodeData xV).parentDart.2 = true := by rw [hpd]
          simp only [hpd2, ↓reduceIte]
          have hmemW : mkEntry (.inl w) s = some (D.nodeRec ⟨.inl w, hparK⟩) := by
            rw [hmkEntry_adj s hv ((augRadialGraph_adj_inl_inl M v w).mpr hadj),
              dite_eq_left hparK]
          exact ⟨(vid w, cert w),
            Finset.mem_image_of_mem _ ((G.mem_neighborFinset v w).mpr hadj),
            hpd, D.nodeRec ⟨.inl w, hparK⟩, hmemW, hpm⟩
        | inr f =>
          obtain ⟨d, hdv, hdf, hpd⟩ := htag
          have hpd2 : (D.nodeData xV).parentDart.2 = false := by rw [hpd]
          simp only [hpd2, Bool.false_eq_true, ↓reduceIte]
          have hadj : G.Adj v d.snd := hdv ▸ d.adj
          have hmemF : mkEntry (.inr f) s = some (D.nodeRec ⟨.inr f, hparK⟩) := by
            have hadj_vf : (augRadialGraph M).Adj (.inl v) (.inr f) := by
              have := vertexIncidentFace_fst M d; rwa [hdv, hdf] at this
            rw [hmkEntry_adj s hv hadj_vf, dite_eq_left hparK]
          refine ⟨(vid d.snd, cert d.snd),
            Finset.mem_image_of_mem _ ((G.mem_neighborFinset v d.snd).mpr hadj),
            by rw [← hdv]; exact hpd, mkR d, by rw [← hdv]; exact hmkR_out d,
            D.nodeRec ⟨.inr f, hparK⟩, by dsimp only [mkR, nodePayload]; rw [hdf]; exact hmemF, ?_⟩
          simpa [mkR, hdf, nodeId, CompBuildData.nodeRec_eq] using hpm
    · -- Edge comparability with `G`-neighbors in `I`.
      intro q hq recW hrecW
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have h1 := hmkEntry_adj s hv ((augRadialGraph_adj_inl_inl M v w).mpr hadj)
      have h2 : mkEntry (.inl w) s = some recW := hrecW
      rw [h1] at h2
      split_ifs at h2 with hwK
      have hrecW_eq : recW = D.nodeRec ⟨.inl w, hwK⟩ := (Option.some.inj h2).symm
      subst hrecW_eq
      simp only [CompBuildData.nodeRec_eq]
      refine ⟨(D.rootId_eq xV).trans (D.rootId_eq ⟨.inl w, hwK⟩).symm, ?_⟩
      rcases D.S.td.edge_comparable (u := xV) (v := ⟨.inl w, hwK⟩)
          ((augRadialGraph_adj_inl_inl M v w).mpr hadj) with hvw | hwv
      · obtain ⟨i, hi⟩ := spanningTD_exists_ancAtChild_of_ancestor D.S hvw
        exact Or.inl ⟨i, by
          rw [D.ancInfo_eq, FinAncInfo.ofLocalAncInfo_anc, LocalAncInfo.map_anc,
            planarLocalAncInfo_anc, hi]; rfl⟩
      · obtain ⟨i, hi⟩ := spanningTD_exists_ancAtChild_of_ancestor D.S hwv
        exact Or.inr ⟨i, by rw [hA_anc, hi]; rfl⟩
    · -- Edge comparability with incident faces in `I`.
      intro q hq r hr recF hrecF
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      let d : G.Dart := ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
      have hr_eq : r = mkR d := Option.some.inj (hr.symm.trans (hmkR_out d))
      subst hr_eq
      set f := faceOf M d
      have hadj_vf : (augRadialGraph M).Adj (.inl v) (.inr f) := vertexIncidentFace_fst M d
      have h1 := hmkEntry_adj s hv hadj_vf
      have h2 : mkEntry (.inr f) s = some recF := hrecF
      rw [h1] at h2
      split_ifs at h2 with hfK
      have hrecF_eq : recF = D.nodeRec ⟨.inr f, hfK⟩ := (Option.some.inj h2).symm
      subst hrecF_eq
      simp only [CompBuildData.nodeRec_eq]
      refine ⟨(D.rootId_eq xV).trans (D.rootId_eq ⟨.inr f, hfK⟩).symm, ?_⟩
      rcases D.S.td.edge_comparable (u := xV) (v := ⟨.inr f, hfK⟩) hadj_vf with hvf | hfv
      · obtain ⟨i, hi⟩ := spanningTD_exists_ancAtChild_of_ancestor D.S hvf
        exact Or.inl ⟨i, by
          rw [D.ancInfo_eq, FinAncInfo.ofLocalAncInfo_anc, LocalAncInfo.map_anc,
            planarLocalAncInfo_anc, hi]; rfl⟩
      · obtain ⟨i, hi⟩ := spanningTD_exists_ancAtChild_of_ancestor D.S hfv
        exact Or.inr ⟨i, by rw [hA_anc, hi]; rfl⟩
    · -- Vertex cyclic prefix-merge chain along `M.rot`.
      intro q hq r hr
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      let d : G.Dart := ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
      have hr_eq : r = mkR d := Option.some.inj (hr.symm.trans (hmkR_out d))
      subst hr_eq
      let eRot := permOrbitEquiv M.rot (rotRoot v)
      let k := eRot.symm ⟨d, M.sameCycle_of_fst_eq _ _ (hrotRoot v)⟩
      have hdk : (eRot k).1 = d := congrArg Subtype.val (eRot.apply_symm_apply _)
      have hper_eq : permOrbitPeriod M.rot (rotRoot v) =
          ((G.neighborFinset v).image fun u ↦ (vid u, cert u)).card := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ hid (congrArg Prod.fst h)),
          G.card_neighborFinset_eq_degree, rotOrbitPeriod_eq_degree M rotRoot hrotRoot v]
      have hvs := D.vertAux_spec v ⟨hv, mem_supp_self _⟩ k
      dsimp only [eRot] at hdk
      have haux_eq : (mkR d).aux.vertSlot s =
          some ⟨D.S.td.level xV, D.vertAux v ⟨hv, mem_supp_self _⟩ k⟩ := by
        dsimp only [mkR, dartAux]; rw [dite_eq_left hv]
      have hslot_w : mkEntry (.inl w) s =
          @dite _ ((Sum.inl w : V ⊕ Face M) ∈ {z | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp})
            (Classical.propDecidable _) (fun h ↦ some (D.nodeRec ⟨.inl w, h⟩)) (fun _ ↦ none) :=
        hmkEntry_adj s hv ((augRadialGraph_adj_inl_inl M v w).mpr d.adj)
      have hslot_f : mkEntry (.inr (faceOf M d)) s =
          @dite _ ((Sum.inr (faceOf M d) : V ⊕ Face M) ∈
              {z | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp})
            (Classical.propDecidable _)
            (fun h ↦ some (D.nodeRec ⟨.inr (faceOf M d), h⟩)) (fun _ ↦ none) :=
        hmkEntry_adj s hv (vertexIncidentFace_fst M d)
      simp only [CompBuildData.nodeRec_eq] at hslot_w hslot_f
      refine ⟨D.vertAux v ⟨hv, mem_supp_self _⟩ k, haux_eq, ?_, fun hk0 ↦ ?_, fun hk1 ↦ ?_,
        fun hkl ↦ ?_⟩
      · have h1 := hvs.1; dsimp only at h1; rw [hdk] at h1; rwa [← hslot_f] at h1
      · have h1 := hvs.2.1 hk0; dsimp only at h1; rw [hdk] at h1; rwa [← hslot_w] at h1
      · dsimp only [mkR] at hk1; rw [← hper_eq] at hk1
        have hk1' : k.1 + 1 < permOrbitPeriod M.rot (rotRoot v) := hk1
        let d' := (permOrbitEquiv M.rot (rotRoot v) ⟨k.1 + 1, hk1'⟩).1
        have hd'_eq : M.rot d = d' := by
          have := permOrbitEquiv_succ M.rot (rotRoot v) hk1'
          rwa [show (⟨k.1, by omega⟩ : Fin (permOrbitPeriod M.rot (rotRoot v))) = k from rfl,
            hdk] at this
        have hd'_fst : d'.fst = v := by rw [← hd'_eq, M.rot_fst]
        have hd'_adj : G.Adj v d'.snd := hd'_fst ▸ d'.adj
        have hstep := hvs.2.2.1 hk1'
        have hslot_w' : mkEntry (.inl d'.snd) s =
            @dite _ ((Sum.inl d'.snd : V ⊕ Face M) ∈ {z | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp})
              (Classical.propDecidable _)
              (fun h ↦ some (D.nodeRec ⟨.inl d'.snd, h⟩)) (fun _ ↦ none) :=
          hmkEntry_adj s hv ((augRadialGraph_adj_inl_inl M v d'.snd).mpr hd'_adj)
        simp only [CompBuildData.nodeRec_eq] at hslot_w'
        have haux'_eq : (mkR d').aux.vertSlot s =
            some ⟨D.S.td.level xV, D.vertAux v ⟨hv, mem_supp_self _⟩ ⟨k.1 + 1, hk1'⟩⟩ := by
          dsimp only [mkR, dartAux]
          have hcongr : ∀ (u : V) (hu : u = v) (e : G.Dart) (he : e.fst = u)
              (idx : Fin (permOrbitPeriod M.rot (rotRoot v)))
              (he_eq : e = (permOrbitEquiv M.rot (rotRoot v) idx).1)
              (hcv : color (.inl v) ∈ I),
              ((if h : color (.inl u) ∈ I then
                let Ku := H_I.connectedComponentMk ⟨.inl u, h⟩
                some ⟨(compOf s Ku).S.td.level ⟨.inl u, h, mem_supp_self _⟩,
                  (compOf s Ku).vertAux u ⟨h, mem_supp_self _⟩
                    ((permOrbitEquiv M.rot (rotRoot u)).symm
                      ⟨e, M.sameCycle_of_fst_eq _ _ (by rw [hrotRoot u, he])⟩)⟩
               else none) : Option (Σ t : Fin (planarTreeHeight p), DartSlotAux proto t.1)) =
              some ⟨D.S.td.level xV, D.vertAux v ⟨hcv, mem_supp_self _⟩ idx⟩ := by
            rintro u rfl e he idx rfl hcv
            rw [dite_eq_left hcv]
            have hsymm : (permOrbitEquiv M.rot (rotRoot u)).symm
                ⟨(permOrbitEquiv M.rot (rotRoot u) idx).1,
                  M.sameCycle_of_fst_eq _ _ (by rw [hrotRoot u, he])⟩ = idx :=
              (permOrbitEquiv M.rot (rotRoot u)).symm_apply_apply idx
            rw [hsymm]
          exact hcongr d'.fst hd'_fst d' rfl ⟨k.1 + 1, hk1'⟩ rfl hv
        refine ⟨(vid d'.snd, cert d'.snd),
          Finset.mem_image_of_mem _ ((G.mem_neighborFinset v d'.snd).mpr hd'_adj),
          by dsimp only [mkR]; rw [hd'_eq], mkR d', by rw [← hd'_fst]; exact hmkR_out d',
          D.vertAux v ⟨hv, mem_supp_self _⟩ ⟨k.1 + 1, hk1'⟩, haux'_eq, ?_⟩
        dsimp only at hstep
        rwa [← hslot_w'] at hstep
      · dsimp only [mkR] at hkl; rw [← hper_eq] at hkl
        have hlast := hvs.2.2.2.1 hkl
        cases hp : (D.vertAux v ⟨hv, mem_supp_self _⟩ k).pref2 <;> simpa [hp] using hlast
  · -- Clause (1c): outgoing-dart face checks.
    intro q hq r hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    let d : G.Dart := ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
    have hr_eq : r = mkR d := Option.some.inj (hr.symm.trans (hmkR_out d))
    subst hr_eq
    set f := faceOf M d
    set I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
    set H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
    refine ⟨by dsimp only [mkR, nodePayload, mkEntry]; split_ifs with hf <;> simp [hf, I],
      fun recF hrecF ↦ ?_⟩
    have hf : color (.inr f) ∈ I := by
      dsimp only [mkR, nodePayload, mkEntry] at hrecF
      split_ifs at hrecF with h; exact h
    let K := H_I.connectedComponentMk ⟨.inr f, hf⟩
    let D := compOf s K
    let xF : {z : V ⊕ Face M | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp} :=
      ⟨.inr f, hf, mem_supp_self _⟩
    have hrecF_eq : recF = D.nodeRec xF := by
      dsimp only [mkR, nodePayload, mkEntry] at hrecF
      rw [dite_eq_left hf] at hrecF
      exact (Option.some.inj hrecF).symm
    rw [CompBuildData.nodeRec_eq] at hrecF_eq
    subst hrecF_eq
    let eFace := permOrbitEquiv M.facePerm (faceRoot f)
    let k := eFace.symm ⟨d, (faceOf_eq_iff M).mp (hfaceRoot f)⟩
    have hdk : (eFace k).1 = d := congrArg Subtype.val (eFace.apply_symm_apply _)
    have hfs := D.faceAux_spec f ⟨hf, mem_supp_self _⟩ k
    dsimp only [eFace] at hdk
    refine ⟨fun htf hpd ↦ ?_, D.faceAux f ⟨hf, mem_supp_self _⟩ k, ?_, fun hk0 ↦ ?_⟩
    · have hxF_ne : xF ≠ D.S.root := fun h ↦ by rw [h, D.S.level_root] at htf; omega
      obtain ⟨par, hpar, _, _⟩ := D.S.parent_of_ne_root xF hxF_ne
      have htag := D.parentDart_spec xF par hpar
      rcases par with ⟨par, hparK⟩
      cases par with
      | inr g => exact htag.elim
      | inl u =>
        obtain ⟨d', hd'u, _, hpd'⟩ := htag
        have huv : u = v := by
          have h1 := hpd'.symm.trans hpd
          have := hid (congrArg (fun a : (ℕ × ℕ) × Bool ↦ a.1.1) h1)
          exact hd'u.symm.trans this
        subst huv
        have hmemV : mkEntry (.inl u) s = some (D.nodeRec ⟨.inl u, hparK⟩) := by
          have hadj_fu : (augRadialGraph M).Adj (.inr f) (.inl u) :=
            SimpleGraph.Adj.symm (G := augRadialGraph M) (vertexIncidentFace_fst M d)
          rw [hmkEntry_adj s hf hadj_fu, dite_eq_left hparK]
        exact ⟨D.nodeRec ⟨.inl u, hparK⟩, hmemV, parentChildMatch_of_compBuildData D hpar⟩
    · dsimp only [mkR, dartAux]; rw [dite_eq_left hf]
    · have h1 := hfs.1 hk0; rw [hdk] at h1
      have hslot_v : mkEntry (.inl v) s =
          @dite _ ((Sum.inl v : V ⊕ Face M) ∈ {z | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp})
            (Classical.propDecidable _) (fun h ↦ some (D.nodeRec ⟨.inl v, h⟩)) (fun _ ↦ none) :=
        hmkEntry_adj s hf
          (SimpleGraph.Adj.symm (G := augRadialGraph M) (vertexIncidentFace_fst M d))
      simp only [CompBuildData.nodeRec_eq] at hslot_v
      refine ⟨h1.1, h1.2.1, ?_⟩
      have h3 := h1.2.2
      dsimp only at h3
      rwa [← hslot_v] at h3
  · -- Clause (1d): incoming-dart face checks (`d → M.facePerm d` & final `faceIdx + 1 = faceLen`).
    intro q hq rIn rSym hrIn hrSym recF hrecF
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    let dIn : G.Dart := ⟨(w, v), hadj.symm⟩
    let dOut : G.Dart := ⟨(v, w), hadj⟩
    have hrIn_eq : rIn = mkR dIn := Option.some.inj (hrIn.symm.trans (hmkR_in dIn))
    have hrSym_eq : rSym = mkR dOut := Option.some.inj (hrSym.symm.trans (hmkR_out dOut))
    subst hrIn_eq; subst hrSym_eq
    set f := faceOf M dIn
    set I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
    set H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
    have hf : color (.inr f) ∈ I := by
      dsimp only [mkR, nodePayload, mkEntry] at hrecF
      split_ifs at hrecF with h; exact h
    let K := H_I.connectedComponentMk ⟨.inr f, hf⟩
    let D := compOf s K
    let xF : {z : V ⊕ Face M | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp} :=
      ⟨.inr f, hf, mem_supp_self _⟩
    have hrecF_eq : recF = D.nodeRec xF := by
      dsimp only [mkR, nodePayload, mkEntry] at hrecF
      rw [dite_eq_left hf] at hrecF
      exact (Option.some.inj hrecF).symm
    rw [CompBuildData.nodeRec_eq] at hrecF_eq
    subst hrecF_eq
    let eFace := permOrbitEquiv M.facePerm (faceRoot f)
    let k := eFace.symm ⟨dIn, (faceOf_eq_iff M).mp (hfaceRoot f)⟩
    have hdk : (eFace k).1 = dIn := congrArg Subtype.val (eFace.apply_symm_apply _)
    have hfs := D.faceAux_spec f ⟨hf, mem_supp_self _⟩ k
    dsimp only [eFace] at hdk
    refine ⟨D.faceAux f ⟨hf, mem_supp_self _⟩ k,
      by dsimp only [mkR, dartAux]; rw [dite_eq_left hf], fun hk1 ↦ ?_, fun hkl ↦ ?_⟩
    · -- Step `dIn → d' := M.facePerm dIn = M.rot dOut`.
      let d' := (permOrbitEquiv M.facePerm (faceRoot f) ⟨k.1 + 1, hk1⟩).1
      have hd'_eq : M.facePerm dIn = d' := by
        have := permOrbitEquiv_succ M.facePerm (faceRoot f) hk1
        rwa [show (⟨k.1, by omega⟩ : Fin (permOrbitPeriod M.facePerm (faceRoot f))) = k from rfl,
          hdk] at this
      have hd'_rot : M.rot dOut = d' := hd'_eq
      have hd'_fst : d'.fst = v := by rw [← hd'_eq, M.facePerm_fst]
      have hd'_f : faceOf M d' = f := by rw [← hd'_eq, faceOf_facePerm]
      have hd'_adj : G.Adj v d'.snd := hd'_fst ▸ d'.adj
      have hstep := hfs.2.1 hk1
      have hadj_fv : (augRadialGraph M).Adj (.inr f) (.inl v) :=
        SimpleGraph.Adj.symm (G := augRadialGraph M)
          (by have := vertexIncidentFace_fst M d'; rwa [hd'_fst, hd'_f] at this)
      have hslot_v : mkEntry (.inl v) s =
          @dite _ ((Sum.inl v : V ⊕ Face M) ∈ {z | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp})
            (Classical.propDecidable _) (fun h ↦ some (D.nodeRec ⟨.inl v, h⟩)) (fun _ ↦ none) :=
        hmkEntry_adj s hf hadj_fv
      simp only [CompBuildData.nodeRec_eq] at hslot_v
      have haux'_eq : (mkR d').aux.faceSlot s =
          some ⟨D.S.td.level xF, D.faceAux f ⟨hf, mem_supp_self _⟩ ⟨k.1 + 1, hk1⟩⟩ := by
        dsimp only [mkR, dartAux]
        have hcongr : ∀ (g : Face M) (hg : g = f) (e : G.Dart) (he : faceOf M e = g)
            (idx : Fin (permOrbitPeriod M.facePerm (faceRoot f)))
            (he_eq : e = (permOrbitEquiv M.facePerm (faceRoot f) idx).1)
            (hcf : color (.inr f) ∈ I),
            ((if h : color (.inr g) ∈ I then
              let Kg := H_I.connectedComponentMk ⟨.inr g, h⟩
              some ⟨(compOf s Kg).S.td.level ⟨.inr g, h, mem_supp_self _⟩,
                (compOf s Kg).faceAux g ⟨h, mem_supp_self _⟩
                  ((permOrbitEquiv M.facePerm (faceRoot g)).symm
                    ⟨e, (faceOf_eq_iff M).mp ((hfaceRoot g).trans he.symm)⟩)⟩
             else none) : Option (Σ t : Fin (planarTreeHeight p), FaceSlotAux proto t.1)) =
            some ⟨D.S.td.level xF, D.faceAux f ⟨hcf, mem_supp_self _⟩ idx⟩ := by
          rintro g rfl e he idx rfl hcf
          rw [dite_eq_left hcf]
          have hsymm : (permOrbitEquiv M.facePerm (faceRoot f)).symm
              ⟨(permOrbitEquiv M.facePerm (faceRoot f) idx).1,
                (faceOf_eq_iff M).mp ((hfaceRoot f).trans he.symm)⟩ = idx :=
            (permOrbitEquiv M.facePerm (faceRoot f)).symm_apply_apply idx
          rw [hsymm]
        exact hcongr (faceOf M d') hd'_f d' rfl ⟨k.1 + 1, hk1⟩ rfl hf
      refine ⟨(vid d'.snd, cert d'.snd),
        Finset.mem_image_of_mem _ ((G.mem_neighborFinset v d'.snd).mpr hd'_adj),
        by dsimp only [mkR]; rw [hd'_rot], mkR d', by rw [← hd'_fst]; exact hmkR_out d',
        D.faceAux f ⟨hf, mem_supp_self _⟩ ⟨k.1 + 1, hk1⟩, haux'_eq, ?_, ?_, ?_⟩
      · have h1 := hstep.1; dsimp only [d'] at hd'_fst ⊢; rwa [hd'_fst] at h1
      · intro i; have h2 := hstep.2.1 i; dsimp only [d'] at hd'_fst ⊢; rwa [hd'_fst] at h2
      · have h3 := hstep.2.2
        dsimp only [d'] at hd'_fst h3 ⊢
        rw [hd'_fst] at h3
        rwa [← hslot_v] at h3
    · -- Final dart of face `f`: `k + 1 = faceLen`.
      have hfin := hfs.2.2.1 hkl
      have hA_eq := D.ancInfo_eq xF
      have hlast_anc : (D.S.ancAtChild xF (Fin.last (D.S.td.level xF).1)).1 = .inr f := by
        rw [SpanningTD.ancAtChild_eq, dite_eq_right (by simp)]
      have hrad_diag : (D.nodeData xF).ancInfo.adjRad
          (Fin.last (D.S.td.level xF).1) (Fin.last (D.S.td.level xF).1) = false := by
        rw [hA_eq, FinAncInfo.ofLocalAncInfo_adjRad, LocalAncInfo.map_adjRad]
        exact Bool.eq_false_iff.mpr fun h ↦
          (radialGraph M).loopless.irrefl _ ((planarLocalAncInfo_adjRad _ _ _).mp h)
      have hG_diag : (D.nodeData xF).ancInfo.adjG
          (Fin.last (D.S.td.level xF).1) (Fin.last (D.S.td.level xF).1) = false := by
        rw [hA_eq, FinAncInfo.ofLocalAncInfo_adjG, LocalAncInfo.map_adjG]
        exact Bool.eq_false_iff.mpr fun h ↦ by
          obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
          exact G.loopless.irrefl u (Sum.inl.inj (hu.symm.trans hw) ▸ hadj)
      have hef_diag : (D.nodeData xF).ancInfo.edgeFaces
          (Fin.last (D.S.td.level xF).1) (Fin.last (D.S.td.level xF).1) = [] := by
        rw [hA_eq, FinAncInfo.ofLocalAncInfo_edgeFaces, LocalAncInfo.map_edgeFaces]
        have hGF : (planarLocalAncInfo M (fun j ↦ (D.S.ancAtChild xF j).1)).adjG
            (Fin.last (D.S.td.level xF).1) (Fin.last (D.S.td.level xF).1) = false := by
          simpa [hA_eq] using hG_diag
        rw [planarLocalAncInfo_edgeFaces_of_adjG_false hGF]; rfl
      refine ⟨?_, hrad_diag, hG_diag, hef_diag, fun i ↦ ?_, ?_, ?_⟩
      · rw [hA_eq, FinAncInfo.ofLocalAncInfo_anc, LocalAncInfo.map_anc, planarLocalAncInfo_anc,
          hlast_anc]; rfl
      · have hrad_sym : (D.nodeData xF).ancInfo.adjRad (Fin.last (D.S.td.level xF).1) i.castSucc =
            (D.nodeData xF).ancInfo.adjRad i.castSucc (Fin.last (D.S.td.level xF).1) := by
          rw [hA_eq]; simp only [FinAncInfo.ofLocalAncInfo_adjRad, LocalAncInfo.map_adjRad]
          apply Bool.eq_iff_iff.mpr; simp only [planarLocalAncInfo_adjRad]
          exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
        have hGF1 : (planarLocalAncInfo M (fun j ↦ (D.S.ancAtChild xF j).1)).adjG
            i.castSucc (Fin.last (D.S.td.level xF).1) = false :=
          Bool.eq_false_iff.mpr fun h ↦ by
            obtain ⟨_, _, _, hw, _⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
            rw [hlast_anc] at hw; exact Sum.inl_ne_inr hw.symm
        have hGF2 : (planarLocalAncInfo M (fun j ↦ (D.S.ancAtChild xF j).1)).adjG
            (Fin.last (D.S.td.level xF).1) i.castSucc = false :=
          Bool.eq_false_iff.mpr fun h ↦ by
            obtain ⟨_, _, hu, _, _⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
            rw [hlast_anc] at hu; exact Sum.inl_ne_inr hu.symm
        refine ⟨hfin.2.1 i, hrad_sym.trans (hfin.2.1 i), ?_, ?_, ?_, ?_⟩
        · rw [hA_eq, FinAncInfo.ofLocalAncInfo_adjG, LocalAncInfo.map_adjG, hGF1]
        · rw [hA_eq, FinAncInfo.ofLocalAncInfo_adjG, LocalAncInfo.map_adjG, hGF2]
        · rw [hA_eq, FinAncInfo.ofLocalAncInfo_edgeFaces, LocalAncInfo.map_edgeFaces,
            planarLocalAncInfo_edgeFaces_of_adjG_false hGF1]; rfl
        · rw [hA_eq, FinAncInfo.ofLocalAncInfo_edgeFaces, LocalAncInfo.map_edgeFaces,
            planarLocalAncInfo_edgeFaces_of_adjG_false hGF2]; rfl
      · by_cases h0 : (D.S.td.level xF).1 = 0
        · rw [dite_eq_left h0]
          have hx_root : xF = D.S.root := by
            by_contra hne
            obtain ⟨par, _, _, hlev⟩ := D.S.parent_of_ne_root xF hne
            omega
          refine ⟨by rw [D.rootId_eq xF, ← hx_root]; rfl,
            by rw [D.parentId_eq xF, hx_root, D.S.parent_root]; rw [← hx_root]; rfl, ?_⟩
          have hrt : ∀ (x : {z : V ⊕ Face M | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp})
              (h0' : (D.S.td.level x).1 = 0), x = D.S.root →
              proto.checkRoot (proto.tabCast h0' (D.nodeData x).tab) := by
            rintro _ h0' rfl; exact D.root_ok
          exact hrt xF h0 hx_root
        · rw [dite_eq_right h0]
          have hx_ne : xF ≠ D.S.root := fun h ↦ h0 (by rw [h, D.S.level_root])
          exact ⟨fun hEq ↦ hx_ne (Subtype.ext (hnode_inj
              ((D.rootId_eq xF).symm.trans (show (D.nodeData xF).rootId = nodeId (.inr f) from hEq))
              ).symm), hfin.1 h0⟩
      · cases hp : (D.faceAux f ⟨hf, mem_supp_self _⟩ k).pref <;> simpa [hp] using hfin.2.2
  · -- Bit-length bound on `cert v`.
    have hnp_len : ∀ x : V ⊕ Face M,
        ((nodePayloadCodec proto).enc (nodePayload x)).length ≤
          2 * nodePayloadSlope p * Nat.log 2 B_raw +
            (6 * nodePayloadSlope p + nodePayloadConst p) +
            (colorSubsets (planarColorNum p) p).length * M_tab := fun x ↦ by
      refine nodePayloadCodec_length_le_raw proto fun s ↦ ?_
      dsimp only [nodePayload, mkEntry]
      split_ifs with hx
      · simp only [CompBuildData.nodeRec_eq]
        set I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
        set H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
        let K := H_I.connectedComponentMk ⟨x, hx⟩
        let D := compOf s K
        let xK : {z : V ⊕ Face M | ∃ hz : color z ∈ I, ⟨z, hz⟩ ∈ K.supp} :=
          ⟨x, hx, mem_supp_self _⟩
        have hpd_b := D.parentDart_le hvid_le xK
        have hB_le : B_raw ≤ B_node := by
          dsimp only [B_node]; nlinarith
        have hanc_b := planarLocalAncInfo_map_bounds M (fun i ↦ (D.S.ancAtChild xK i).1) hnode_le
        refine ⟨by rw [D.rootId_eq]; exact hnode_le _,
          by rw [D.parentId_eq]; cases D.S.td.parent xK <;> exact hnode_le _,
          le_trans hpd_b.1 hB_le, le_trans hpd_b.2 hB_le,
          fun i ↦ by rw [D.ancInfo_eq, FinAncInfo.ofLocalAncInfo_anc]; exact hanc_b.1 i,
          fun i j ↦ by rw [D.ancInfo_eq, FinAncInfo.ofLocalAncInfo_edgeFaces]; exact hanc_b.2.1 i j,
          fun i j y hy ↦ by
            rw [D.ancInfo_eq, FinAncInfo.ofLocalAncInfo_edgeFaces] at hy
            exact hanc_b.2.2 i j y hy,
          D.tab_len_le xK⟩
      · trivial
    have hda_len : ∀ d : G.Dart,
        ((dartAuxRecCodec proto).enc (dartAux d)).length ≤
          dartAuxConst p + 3 * (colorSubsets (planarColorNum p) p).length * M_tab := fun d ↦ by
      refine dartAuxRecCodec_length_le_simp proto (fun s ↦ ?_) (fun s ↦ ?_)
      · dsimp only [dartAux]
        split_ifs with hv
        · dsimp only
          set I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
          set H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
          let K := H_I.connectedComponentMk ⟨.inl d.fst, hv⟩
          let D := compOf s K
          let k := (permOrbitEquiv M.rot (rotRoot d.fst)).symm
            ⟨d, M.sameCycle_of_fst_eq _ _ (hrotRoot d.fst)⟩
          have hvs := D.vertAux_spec d.fst ⟨hv, mem_supp_self _⟩ k
          exact ⟨hvs.2.2.2.2.1, hvs.2.2.2.2.2⟩
        · trivial
      · dsimp only [dartAux]
        split_ifs with hf
        · dsimp only
          set I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
          set H_I := (augRadialGraph M).induce {z : V ⊕ Face M | color z ∈ I}
          let K := H_I.connectedComponentMk ⟨.inr (faceOf M d), hf⟩
          let D := compOf s K
          let k := (permOrbitEquiv M.facePerm (faceRoot (faceOf M d))).symm
            ⟨d, (faceOf_eq_iff M).mp (hfaceRoot (faceOf M d))⟩
          exact (D.faceAux_spec (faceOf M d) ⟨hf, mem_supp_self _⟩ k).2.2.2
        · trivial
    obtain ⟨hlen, hown, hV, hE, hF⟩ := hpmap_bd v
    have hpmap_len := planarMapCertCodec_length_le (nodePayloadCodec proto) (dartAuxRecCodec proto)
      (B := B_raw)
      (MP := 2 * nodePayloadSlope p * Nat.log 2 B_raw +
        (6 * nodePayloadSlope p + nodePayloadConst p) +
        (colorSubsets (planarColorNum p) p).length * M_tab)
      (MA := dartAuxConst p + 3 * (colorSubsets (planarColorNum p) p).length * M_tab)
      hlen (fun e he ↦ by
        obtain ⟨h0, hf1, hf2, hf3, hf4, hf5, hf6, ⟨ff, hff⟩, ⟨df, hdf⟩,
          hb1, hb2, hb3, hb4, hb5, hb6, ⟨fb, hfb⟩, ⟨db, hdb⟩⟩ := hown e he
        exact ⟨h0, hf1, hf2, hf3, hf4, hf5, hf6, hff ▸ hnp_len (.inr ff), hdf ▸ hda_len df,
          hb1, hb2, hb3, hb4, hb5, hb6, hfb ▸ hnp_len (.inr fb), hdb ▸ hda_len db⟩)
      hV hE hF
    exact radialCertCodec_length_le_of_bounds proto (hnp_len (.inl v)) hpmap_len

end RadialCertComplete

end Papers.arxiv_2607_13677
