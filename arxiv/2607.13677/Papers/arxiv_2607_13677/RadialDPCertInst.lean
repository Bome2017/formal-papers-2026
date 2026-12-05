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

public import Papers.arxiv_2607_13677.RadialDPCertSound
public import Papers.arxiv_2607_13677.RadialDPCertComplete

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Instantiated Treedepth-DP Local Certification Protocols (`p = 4` and `p = 10`)

This module instantiates the parametric 1-round treedepth-DP certification engine
(`RadialDPCertSound`, `RadialDPCertComplete`) for the two planar connectivity protocols needed by
Theorem 2 (`thm:planar-vc`, `main.tex:1250-1410`):

1. **4-color bad-4-cycle protocol (`fourCycleProto`)**:
   `fourCycleCert_sound` and `fourCycleCert_complete` certify the absence of bad `4`-cycles
   `(a, f, b, g)` in `Λ(G)` with `O(log B)`-bit certificates, reducing `3`-vertex-connectivity to
   `2`-vertex-connectivity + `4 ≤ |V|` via `isVertexConnected_three_iff_no_bad_fourCycle`.
2. **10-color `G`-chordless non-`G`-facial cycle protocol (`tenCycleProto minLen`)**:
   `tenCycleCert_sound` and `tenCycleCert_complete` certify that every `G`-chordless non-`G`-facial
   cycle in `Λ(G)` has length at least `minLen` (for `minLen ≤ 10`, used with `minLen = 8, 10` for
   `k = 4, 5`) with `O(log B)`-bit certificates.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section DPProtoInstances

/-! ### 1. 4-Color Bad-4-Cycle Protocol (`fourCycleProto`) -/

/-- Treedepth-DP protocol (`p = 4`) detecting bad `4`-cycles `(a, f, b, g)` in `Λ(G)`. -/
@[expose]
def fourCycleProto : DPProto 4 where
  Tab := FourCycleTable
  tabCodec := fourCycleTableCodec
  tabCast := FourCycleTable.cast
  tabCast_rfl := FourCycleTable.cast_rfl
  checkLeafB := fun _ A _ T ↦ decide (T = mkLeafFourCycleTable A.toLocalAncInfo)
  checkMergeB := fun _ _ T₁ T₂ Tout ↦ decide (Tout = mergeChildrenFourCycleTable T₁ T₂)
  checkParentB := fun _ A Tch T ↦ decide (T = mergeParentFourCycleTable A.toLocalAncInfo Tch)
  checkRootB := fun T ↦ decide (T.hasBad4 = false)

private lemma fourCycleProto_checkLeaf_iff {t : ℕ} (A : FinAncInfo (t + 1)) (v : ℕ)
    (T : FourCycleTable t) :
    fourCycleProto.checkLeaf t A v T ↔ T = mkLeafFourCycleTable A.toLocalAncInfo :=
  decide_eq_true_iff

private lemma fourCycleProto_checkMerge_iff {t : ℕ} (A : FinAncInfo t)
    (T₁ T₂ Tout : FourCycleTable t) :
    fourCycleProto.checkMerge t A T₁ T₂ Tout ↔ Tout = mergeChildrenFourCycleTable T₁ T₂ :=
  decide_eq_true_iff

private lemma fourCycleProto_checkParent_iff {t : ℕ} (A : FinAncInfo (t + 1))
    (Tch : FourCycleTable (t + 1)) (T : FourCycleTable t) :
    fourCycleProto.checkParent t A Tch T ↔ T = mergeParentFourCycleTable A.toLocalAncInfo Tch :=
  decide_eq_true_iff

private lemma fourCycleProto_checkRoot_iff (T : FourCycleTable 0) :
    fourCycleProto.checkRoot T ↔ T.hasBad4 = false :=
  decide_eq_true_iff

/-- Universal slope constant in `O(log B_raw)` for `fourCycleProto` certificates. -/
noncomputable def fourCycleCertSlope : ℕ :=
  radialCertSlope 4

/-- Universal additive constant for `fourCycleProto` certificates. -/
noncomputable def fourCycleCertConst : ℕ :=
  radialCertConst 4 +
    radialCertTabFactor 4 * (1 + 3 * (planarTreeHeight 4 + 1) * (planarTreeHeight 4 + 1))

/-- **Soundness of `fourCycleProto`**: if every vertex of a finite connected graph `G` with
injective identifiers `vid` passes `RadialLocalOK fourCycleProto`, then `G` admits a combinatorial
planar map `M : PlanarMap G` containing no bad `4`-cycle `(a, f, b, g)`. -/
theorem fourCycleCert_sound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {vid : V → ℕ} (hid : Function.Injective vid)
    [DecidableEq (RadialCert fourCycleProto)] (cert : V → RadialCert fourCycleProto)
    (hacc : ∀ v : V,
      RadialLocalOK fourCycleProto (vid v) (cert v)
        ((G.neighborFinset v).image fun u ↦ (vid u, cert u))) :
    ∃ M : PlanarMap G, ∀ (a b : V) (f g : Face M), ¬ IsBadFourCycle M a b f g := by
  obtain ⟨M, faceIdFn, color, hfid_inj, hcomp⟩ :=
    radialCert_sound hconn hid fourCycleProto cert hacc
  refine ⟨M, fun a b f g hbad ↦ ?_⟩
  let _ : DecidableEq (Fin (planarColorNum 4)) := inferInstance
  let I : Finset (Fin (planarColorNum 4)) :=
    {color (.inl a), color (.inl b), color (.inr f), color (.inr g)}
  have hI_card : I.card ≤ 4 := by
    have h1 := Finset.card_insert_le (color (.inl a))
      ({color (.inl b), color (.inr f), color (.inr g)} : Finset _)
    have h2 := Finset.card_insert_le (color (.inl b))
      ({color (.inr f), color (.inr g)} : Finset _)
    have h3 := Finset.card_insert_le (color (.inr f)) ({color (.inr g)} : Finset _)
    have h4 : ({color (.inr g)} : Finset (Fin (planarColorNum 4))).card = 1 :=
      Finset.card_singleton _
    dsimp only [I]
    omega
  obtain ⟨s, hs⟩ := exists_mem_colorSubsets_of_card_le I hI_card
  set L := (colorSubsets (planarColorNum 4) 4)[s.1]'s.2
  set H_I := (augRadialGraph M).induce {x : V ⊕ Face M | color x ∈ L}
  have ha_col : color (.inl a) ∈ L := (hs _).mpr (by simp [I])
  have hb_col : color (.inl b) ∈ L := (hs _).mpr (by simp [I])
  have hf_col : color (.inr f) ∈ L := (hs _).mpr (by simp [I])
  have hg_col : color (.inr g) ∈ L := (hs _).mpr (by simp [I])
  let K : H_I.ConnectedComponent := H_I.connectedComponentMk ⟨.inl a, ha_col⟩
  let KSet : Set (V ⊕ Face M) := {x : V ⊕ Face M | ∃ hx : color x ∈ L, ⟨x, hx⟩ ∈ K.supp}
  have ha_K : (.inl a : V ⊕ Face M) ∈ KSet :=
    ⟨ha_col, (ConnectedComponent.mem_supp_iff K _).mpr rfl⟩
  have hbad' := isBadFourCycle_iff.mp hbad
  have hadj_af : H_I.Adj ⟨.inl a, ha_col⟩ ⟨.inr f, hf_col⟩ :=
    radialGraph_le_augRadialGraph M ((radialGraph_adj_inl_inr M a f).mpr hbad'.2.2.1)
  have hadj_fb : H_I.Adj ⟨.inr f, hf_col⟩ ⟨.inl b, hb_col⟩ :=
    radialGraph_le_augRadialGraph M ((radialGraph_adj_inr_inl M f b).mpr hbad'.2.2.2.1)
  have hadj_ag : H_I.Adj ⟨.inl a, ha_col⟩ ⟨.inr g, hg_col⟩ :=
    radialGraph_le_augRadialGraph M ((radialGraph_adj_inl_inr M a g).mpr hbad'.2.2.2.2.1)
  have hf_K : (.inr f : V ⊕ Face M) ∈ KSet :=
    ⟨hf_col, (ConnectedComponent.mem_supp_iff K _).mpr
      (ConnectedComponent.sound hadj_af.reachable).symm⟩
  have hb_K : (.inl b : V ⊕ Face M) ∈ KSet :=
    ⟨hb_col, (ConnectedComponent.mem_supp_iff K _).mpr
      (ConnectedComponent.sound (hadj_af.reachable.trans hadj_fb.reachable)).symm⟩
  have hg_K : (.inr g : V ⊕ Face M) ∈ KSet :=
    ⟨hg_col, (ConnectedComponent.mem_supp_iff K _).mpr
      (ConnectedComponent.sound hadj_ag.reachable).symm⟩
  obtain ⟨S, children, tab, pref, hnd, hmem, hleaf, hpref0, hprefS, hpar, hroot⟩ := hcomp s K
  let F : VerifiedFourCycleForest S (nodeIdOf vid faceIdFn) isVertNat children :=
    { tab := fun x ↦ tab x
      pref := fun x j ↦ pref x j
      leaf_check := fun x hnil ↦ by
        have h := (fourCycleProto_checkLeaf_iff _ _ _).mp (hleaf x hnil)
        rwa [FinAncInfo.ofLocalAncInfo_toLocalAncInfo (funext fun _ ↦ LocalAncInfo.map_isVert ..)]
          at h
      pref_zero := hpref0
      pref_succ := fun x j hj hlev ↦ (fourCycleProto_checkMerge_iff _ _ _ _).mp (hprefS x j hj hlev)
      parent_check := fun x hpos ↦ by
        have h := (fourCycleProto_checkParent_iff _ _ _).mp (hpar x hpos)
        rwa [FinAncInfo.ofLocalAncInfo_toLocalAncInfo (funext fun _ ↦ LocalAncInfo.map_isVert ..)]
          at h }
  have hbad_true : (F.tab S.root).hasBad4 = true :=
    (verifiedFourCycleForest_sound S (nodeIdOf_injective hid hfid_inj)
      (isVertNat_nodeIdOf vid faceIdFn) hnd hmem F).mpr
      ⟨a, b, f, g, hbad, ha_K, hb_K, hf_K, hg_K⟩
  have hroot' : (FourCycleTable.cast S.level_root (F.tab S.root)).hasBad4 = false :=
    (fourCycleProto_checkRoot_iff _).mp hroot
  rw [FourCycleTable.cast_hasBad4, hbad_true] at hroot'
  exact Bool.noConfusion hroot'

/-- **Completeness of `fourCycleProto`**: every finite connected nontrivial `2`-vertex-connected
Wagner-planar graph `G` with a combinatorial planar map `M` free of bad `4`-cycles admits a
`RadialCert fourCycleProto` assignment accepted at every vertex with `O(log B_raw)`-bit length. -/
theorem fourCycleCert_complete {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hW : G.IsWagnerPlanar) (hconn : G.Connected) (hnt : Nontrivial V)
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    (hnobad : ∀ (a b : V) (f g : Face M), ¬ IsBadFourCycle M a b f g)
    {vid : V → ℕ} (hid : Function.Injective vid) {idBound : ℕ} (hid_lt : ∀ v, vid v < idBound)
    [DecidableEq (RadialCert fourCycleProto)] :
    ∃ cert : V → RadialCert fourCycleProto,
      (∀ v : V,
        RadialLocalOK fourCycleProto (vid v) (cert v)
          ((G.neighborFinset v).image fun u ↦ (vid u, cert u))) ∧
      (∀ v : V,
        let B_raw := max idBound (6 * Fintype.card V + 2)
        ((radialCertCodec fourCycleProto).enc (cert v)).length ≤
          fourCycleCertSlope * Nat.log 2 B_raw + fourCycleCertConst) := by
  let M_tab : ℕ := 1 + 3 * (planarTreeHeight 4 + 1) * (planarTreeHeight 4 + 1)
  have htab_le : ∀ {t : ℕ} (ht : t ≤ planarTreeHeight 4 + 1) (T : FourCycleTable t),
      ((fourCycleTableCodec t).enc T).length ≤ M_tab := fun {t} ht T ↦ by
    have h1 := fourCycleTableCodec_length_le t T
    have hsq : t * t ≤ (planarTreeHeight 4 + 1) * (planarTreeHeight 4 + 1) :=
      Nat.mul_le_mul ht ht
    have h3 : 3 * t * t = 3 * (t * t) := by ring
    have h3' : 3 * (planarTreeHeight 4 + 1) * (planarTreeHeight 4 + 1) =
        3 * ((planarTreeHeight 4 + 1) * (planarTreeHeight 4 + 1)) := by ring
    dsimp only [M_tab]
    omega
  obtain ⟨cert, hok, hlen⟩ := exists_radialCert hW hconn hnt h2 M hid hid_lt
    (by omega : 1 ≤ 4) fourCycleProto M_tab
    fun faceIdFn hfid_inj _ color s K S children hnd hmem ↦ by
      obtain ⟨F⟩ := exists_verifiedFourCycleForest S (nodeIdOf vid faceIdFn) isVertNat children
      refine ⟨F.tab, F.pref, fun x hnil ↦ ?_, F.pref_zero,
        fun x j hj hlev ↦ (fourCycleProto_checkMerge_iff _ _ _ _).mpr (F.pref_succ x j hj hlev),
        fun x hpos ↦ ?_, ?_,
        fun x ↦ htab_le (by have := (S.td.level x).2; omega) (F.tab x),
        fun x j ↦ htab_le (by have := (S.td.level x).2; omega) (F.pref x j)⟩
      · refine (fourCycleProto_checkLeaf_iff _ _ _).mpr ?_
        rw [FinAncInfo.ofLocalAncInfo_toLocalAncInfo (funext fun _ ↦ LocalAncInfo.map_isVert ..)]
        exact F.leaf_check x hnil
      · refine (fourCycleProto_checkParent_iff _ _ _).mpr ?_
        rw [FinAncInfo.ofLocalAncInfo_toLocalAncInfo (funext fun _ ↦ LocalAncInfo.map_isVert ..)]
        exact F.parent_check x hpos
      · refine (fourCycleProto_checkRoot_iff _).mpr ?_
        dsimp only [fourCycleProto]
        rw [FourCycleTable.cast_hasBad4]
        apply Bool.eq_false_iff.mpr
        intro ht
        obtain ⟨a, b, f, g, hbad, _⟩ := (verifiedFourCycleForest_sound S
          (nodeIdOf_injective hid hfid_inj) (isVertNat_nodeIdOf vid faceIdFn) hnd hmem F).mp ht
        exact hnobad a b f g hbad
  refine ⟨cert, hok, fun v ↦ ?_⟩
  have h1 := hlen v
  dsimp only [fourCycleCertSlope, fourCycleCertConst, M_tab] at h1 ⊢
  omega

/-! ### 2. 10-Color `G`-Chordless Non-`G`-Facial Cycle Protocol (`tenCycleProto`) -/

/-- Transparent boundary-size cast on `FinDPTable` for `tenCycleProto`. -/
@[expose]
noncomputable def finDPCast {t₁ t₂ : ℕ} (h : t₁ = t₂) (F : FinDPTable t₁) : FinDPTable t₂ :=
  h ▸ F

private lemma finDPCast_toDPTable {t₁ t₂ : ℕ} (h : t₁ = t₂) (F : FinDPTable t₁) :
    (finDPCast h F).toDPTable = F.toDPTable.cast h := by
  cases h; rw [DPTable.cast_rfl]; rfl

private lemma dpTable_toFinDPTable_cast {t₁ t₂ : ℕ} (h : t₁ = t₂) (T : DPTable ℕ t₁) :
    (T.cast h).toFinDPTable = finDPCast h T.toFinDPTable := by
  cases h; rw [DPTable.cast_rfl]; rfl

/-- Treedepth-DP protocol (`p = 10`) certifying that every `G`-chordless non-`G`-facial cycle in
`Λ(G)` has length at least `minLen`. -/
@[expose]
noncomputable def tenCycleProto (minLen : ℕ) : DPProto 10 where
  Tab := FinDPTable
  tabCodec := finDPTableCodec
  tabCast := finDPCast
  tabCast_rfl := fun _ ↦ rfl
  checkLeafB := fun _ A vId T ↦
    @decide (CheckLeafDP A.toLocalAncInfo vId T.toDPTable) (Classical.propDecidable _)
  checkMergeB := fun _ A T₁ T₂ Tout ↦
    @decide (CheckMergeChildrenDP A.toLocalAncInfo T₁.toDPTable T₂.toDPTable Tout.toDPTable)
      (Classical.propDecidable _)
  checkParentB := fun _ _ Tch T ↦
    @decide (CheckMergeParentDP Tch.toDPTable T.toDPTable) (Classical.propDecidable _)
  checkRootB := fun T ↦ decide (minLen ≤ T.2)

private lemma tenCycleProto_checkLeaf_iff {minLen t : ℕ} (A : FinAncInfo (t + 1)) (vId : ℕ)
    (T : FinDPTable t) :
    (tenCycleProto minLen).checkLeaf t A vId T ↔
      CheckLeafDP A.toLocalAncInfo vId T.toDPTable :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private lemma tenCycleProto_checkMerge_iff {minLen t : ℕ} (A : FinAncInfo t)
    (T₁ T₂ Tout : FinDPTable t) :
    (tenCycleProto minLen).checkMerge t A T₁ T₂ Tout ↔
      CheckMergeChildrenDP A.toLocalAncInfo T₁.toDPTable T₂.toDPTable Tout.toDPTable :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private lemma tenCycleProto_checkParent_iff {minLen t : ℕ} (A : FinAncInfo (t + 1))
    (Tch : FinDPTable (t + 1)) (T : FinDPTable t) :
    (tenCycleProto minLen).checkParent t A Tch T ↔
      CheckMergeParentDP Tch.toDPTable T.toDPTable :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private lemma tenCycleProto_checkRoot_iff {minLen : ℕ} (T : FinDPTable 0) :
    (tenCycleProto minLen).checkRoot T ↔ minLen ≤ T.2 :=
  decide_eq_true_iff

/-- Universal slope constant in `O(log B_raw)` for `tenCycleProto` certificates. -/
noncomputable def tenCycleCertSlope : ℕ :=
  radialCertSlope 10 +
    radialCertTabFactor 10 * (2 * maxUpTo finDPTableSlope (planarTreeHeight 10 + 1))

/-- Universal additive constant for `tenCycleProto` certificates. -/
noncomputable def tenCycleCertConst : ℕ :=
  radialCertConst 10 +
    radialCertTabFactor 10 *
      (6 * maxUpTo finDPTableSlope (planarTreeHeight 10 + 1) +
        maxUpTo finDPTableConst (planarTreeHeight 10 + 1))

/-- **Soundness of `tenCycleProto minLen`**: if every vertex of a finite `3`-vertex-connected graph
`G` with injective identifiers `vid` passes `RadialLocalOK (tenCycleProto minLen)` (with
`minLen ≤ 10`), then `G` admits a combinatorial planar map `M : PlanarMap G` in which every
`G`-chordless non-`G`-facial cycle in `Λ(G)` has length at least `minLen`. -/
theorem tenCycleCert_sound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : G.IsVertexConnected 3) {vid : V → ℕ} (hid : Function.Injective vid)
    {minLen : ℕ} (hmin : minLen ≤ 10)
    [DecidableEq (RadialCert (tenCycleProto minLen))]
    (cert : V → RadialCert (tenCycleProto minLen))
    (hacc : ∀ v : V,
      RadialLocalOK (tenCycleProto minLen) (vid v) (cert v)
        ((G.neighborFinset v).image fun u ↦ (vid u, cert u))) :
    ∃ M : PlanarMap G,
      ∀ C : List (V ⊕ Face M), IsGChordlessCycle M C → ¬ IsGFacialCycle M C →
        minLen ≤ C.length := by
  have _ : Nonempty V := h3.nonempty
  have hconn : G.Connected := h3.connected (by decide)
  obtain ⟨M, faceIdFn, color, hfid_inj, hcomp⟩ :=
    radialCert_sound hconn hid (tenCycleProto minLen) cert hacc
  refine ⟨M, fun C hch hnfac ↦ ?_⟩
  by_contra hlt
  have hClt : C.length < minLen := by omega
  have hC10 : C.length ≤ 10 := by omega
  let _ : DecidableEq (Fin (planarColorNum 10)) := inferInstance
  let I : Finset (Fin (planarColorNum 10)) := (C.map color).toFinset
  have hI_card : I.card ≤ 10 := by
    calc I.card ≤ (C.map color).length := List.toFinset_card_le _
      _ = C.length := List.length_map _
      _ ≤ 10 := hC10
  obtain ⟨s, hs⟩ := exists_mem_colorSubsets_of_card_le I hI_card
  set L := (colorSubsets (planarColorNum 10) 10)[s.1]'s.2
  set H_I := (augRadialGraph M).induce {x : V ⊕ Face M | color x ∈ L}
  have hC_rad : IsSimpleCycleList (radialGraph M) C := (isGChordlessCycle_iff.mp hch).1
  have hC_pos : 0 < C.length := by have := hC_rad.even_length_radial.2; omega
  have hC_col : ∀ x ∈ C, color x ∈ L := fun x hx ↦
    (hs _).mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  let x0 : {x : V ⊕ Face M | color x ∈ L} := ⟨C[0]'hC_pos, hC_col _ (List.getElem_mem hC_pos)⟩
  let K : H_I.ConnectedComponent := H_I.connectedComponentMk x0
  let KSet : Set (V ⊕ Face M) := {x : V ⊕ Face M | ∃ hx : color x ∈ L, ⟨x, hx⟩ ∈ K.supp}
  have hC_in_K : ∀ x ∈ C, x ∈ KSet := by
    have hidx : ∀ (i : ℕ) (hi : i < C.length),
        (⟨C[i]'hi, hC_col _ (List.getElem_mem hi)⟩ : {x | color x ∈ L}) ∈ K.supp := by
      intro i
      induction i with
      | zero => intro _; exact (ConnectedComponent.mem_supp_iff K _).mpr rfl
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hadj_rad := (isSimpleCycleList_iff.mp hC_rad).2.2 i (by omega)
        have hget : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[i + 1]'hi := by
          congr 1; exact Nat.mod_eq_of_lt hi
        rw [hget] at hadj_rad
        have hadj_H : H_I.Adj ⟨C[i]'(by omega), hC_col _ (List.getElem_mem (by omega))⟩
            ⟨C[i + 1]'hi, hC_col _ (List.getElem_mem hi)⟩ :=
          radialGraph_le_augRadialGraph M hadj_rad
        rw [ConnectedComponent.mem_supp_iff] at hprev ⊢
        exact (ConnectedComponent.sound hadj_H.reachable).symm.trans hprev
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨hC_col _ (List.getElem_mem hi), hidx i hi⟩
  obtain ⟨S, children, tab, pref, hnd, hmem, hleaf, hpref0, hprefS, hpar, hroot⟩ := hcomp s K
  let tabF : ∀ x : KSet, FinDPTable (S.td.level x) := fun x ↦ tab x
  let prefF : ∀ x : KSet, Fin (children x).length → FinDPTable ((S.td.level x : ℕ) + 1) :=
    fun x j ↦ pref x j
  let F : VerifiedDPForest S (nodeIdOf vid faceIdFn) isVertNat children :=
    { tab := fun x ↦ (tabF x).toDPTable
      pref := fun x j ↦ (prefF x j).toDPTable
      leaf_check := fun x hnil ↦ by
        have h := (tenCycleProto_checkLeaf_iff _ _ _).mp (hleaf x hnil)
        rwa [FinAncInfo.ofLocalAncInfo_toLocalAncInfo (funext fun _ ↦ LocalAncInfo.map_isVert ..)]
          at h
      pref_zero := fun x hpos hlev ↦ by
        have h : prefF x ⟨0, hpos⟩ = finDPCast hlev (tabF ((children x)[0]'hpos)) :=
          hpref0 x hpos hlev
        rw [h, finDPCast_toDPTable]
      pref_succ := fun x j hj hlev ↦ by
        have h := (tenCycleProto_checkMerge_iff _ (prefF x ⟨j, by omega⟩)
          (finDPCast hlev (tabF ((children x)[j + 1]'hj)))
          (prefF x ⟨j + 1, hj⟩)).mp (hprefS x j hj hlev)
        rw [FinAncInfo.ofLocalAncInfo_toLocalAncInfo (funext fun _ ↦ LocalAncInfo.map_isVert ..),
          finDPCast_toDPTable] at h
        exact h
      parent_check := fun x hpos ↦ (tenCycleProto_checkParent_iff _ _ _).mp (hpar x hpos) }
  have hsound := (verifiedDPForest_sound h3 S (nodeIdOf_injective hid hfid_inj)
    (isVertNat_nodeIdOf vid faceIdFn) hnd hmem F).2.2 C hC_in_K hch hnfac
  have hell_eq : (finDPCast S.level_root (tabF S.root)).2 = (F.tab S.root).ell := by
    have h1 := finDPCast_toDPTable S.level_root (tabF S.root)
    have h2 := congrArg DPTable.ell h1
    simpa [DPTable.cast_ell, FinDPTable.toDPTable_ell, F] using h2
  have hroot' : minLen ≤ (finDPCast S.level_root (tabF S.root)).2 :=
    (tenCycleProto_checkRoot_iff _).mp hroot
  rw [hell_eq] at hroot'
  omega

/-- **Completeness of `tenCycleProto minLen`**: every finite `3`-vertex-connected Wagner-planar
graph `G` with a combinatorial planar map `M` whose `G`-chordless non-`G`-facial cycles in `Λ(G)`
all have length at least `minLen` (`minLen ≤ 10`) admits a `RadialCert (tenCycleProto minLen)`
assignment accepted at every vertex with `O(log B_raw)`-bit length. -/
theorem tenCycleCert_complete {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hW : G.IsWagnerPlanar) (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {minLen : ℕ} (hmin : minLen ≤ 10)
    (hgood : ∀ C : List (V ⊕ Face M), IsGChordlessCycle M C → ¬ IsGFacialCycle M C →
      minLen ≤ C.length)
    {vid : V → ℕ} (hid : Function.Injective vid) {idBound : ℕ} (hid_lt : ∀ v, vid v < idBound)
    [DecidableEq (RadialCert (tenCycleProto minLen))] :
    ∃ cert : V → RadialCert (tenCycleProto minLen),
      (∀ v : V,
        RadialLocalOK (tenCycleProto minLen) (vid v) (cert v)
          ((G.neighborFinset v).image fun u ↦ (vid u, cert u))) ∧
      (∀ v : V,
        let B_raw := max idBound (6 * Fintype.card V + 2)
        ((radialCertCodec (tenCycleProto minLen)).enc (cert v)).length ≤
          tenCycleCertSlope * Nat.log 2 B_raw + tenCycleCertConst) := by
  have _ : Nonempty V := h3.nonempty
  have hconn : G.Connected := h3.connected (by decide)
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    have h4 : 4 ≤ Nat.card V := h3.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h4; omega)
  let B_raw := max idBound (6 * Fintype.card V + 2)
  let B_node := 2 * (B_raw + 1) ^ 2 + 1
  let S_max := maxUpTo finDPTableSlope (planarTreeHeight 10 + 1)
  let C_max := maxUpTo finDPTableConst (planarTreeHeight 10 + 1)
  let M_tab := S_max * (2 * Nat.log 2 B_raw + 6) + C_max
  have hvid_le : ∀ v : V, vid v ≤ B_raw := fun v ↦
    le_trans (le_of_lt (hid_lt v)) (le_max_left _ _)
  have htab_le : ∀ {t : ℕ} (ht : t ≤ planarTreeHeight 10 + 1) {T : DPTable ℕ t},
      DPTableBounded B_node T → ((finDPTableCodec t).enc T.toFinDPTable).length ≤ M_tab :=
    fun {t} ht {T} hbd ↦ by
      have h1 := finDPTableCodec_length_le hbd
      have h2 := le_maxUpTo finDPTableSlope ht
      have h3' := le_maxUpTo finDPTableConst ht
      have hlog := nat_log_nodeBound_le B_raw
      have hmul : finDPTableSlope t * Nat.log 2 B_node ≤
          S_max * (2 * Nat.log 2 B_raw + 6) := Nat.mul_le_mul h2 hlog
      dsimp only [M_tab, S_max, C_max, B_node] at h1 hmul ⊢
      omega
  obtain ⟨cert, hok, hlen⟩ := exists_radialCert hW hconn hnt h2 M hid hid_lt
    (by omega : 1 ≤ 10) (tenCycleProto minLen) M_tab
    fun faceIdFn hfid_inj hfid_bd color s K S children hnd hmem ↦ by
      have hnode_inj := nodeIdOf_injective hid hfid_inj
      have hvert := isVertNat_nodeIdOf (M := M) vid faceIdFn
      have hnode_bd : ∀ x : V ⊕ Face M, nodeIdOf vid faceIdFn x ≤ B_node :=
        nodeIdOf_le_nodeBound hvid_le hfid_bd
      obtain ⟨F⟩ := exists_verifiedDPForest h3 S (nodeIdOf vid faceIdFn) hnode_inj isVertNat
        hvert children hnd hmem
      obtain ⟨hbd_tab, hbd_pref⟩ := verifiedDPForest_bounds S hnode_bd hmem F
      have hrt_tab : ∀ x, (F.tab x).toFinDPTable.toDPTable = F.tab x := fun x ↦
        DPTable.toFinDPTable_toDPTable (hbd_tab x).entries_bad
      have hrt_pref : ∀ x j, (F.pref x j).toFinDPTable.toDPTable = F.pref x j := fun x j ↦
        DPTable.toFinDPTable_toDPTable (hbd_pref x j).entries_bad
      refine ⟨fun x ↦ (F.tab x).toFinDPTable, fun x j ↦ (F.pref x j).toFinDPTable,
        fun x hnil ↦ ?_, fun x hpos hlev ↦ ?_, fun x j hj hlev ↦ ?_, fun x hpos ↦ ?_, ?_,
        fun x ↦ htab_le (by have := (S.td.level x).2; omega) (hbd_tab x),
        fun x j ↦ htab_le (by have := (S.td.level x).2; omega) (hbd_pref x j)⟩
      · refine (tenCycleProto_checkLeaf_iff _ _ _).mpr ?_
        rw [FinAncInfo.ofLocalAncInfo_toLocalAncInfo (funext fun _ ↦ LocalAncInfo.map_isVert ..),
          hrt_tab x]
        exact F.leaf_check x hnil
      · dsimp only [tenCycleProto]
        rw [F.pref_zero x hpos hlev, dpTable_toFinDPTable_cast]
      · refine (tenCycleProto_checkMerge_iff _ _ _ _).mpr ?_
        dsimp only [tenCycleProto]
        rw [FinAncInfo.ofLocalAncInfo_toLocalAncInfo (funext fun _ ↦ LocalAncInfo.map_isVert ..),
          hrt_pref x ⟨j, by omega⟩, hrt_pref x ⟨j + 1, hj⟩, finDPCast_toDPTable, hrt_tab _]
        exact F.pref_succ x j hj hlev
      · refine (tenCycleProto_checkParent_iff _ _ _).mpr ?_
        rw [hrt_pref x _, hrt_tab x]
        exact F.parent_check x hpos
      · refine (tenCycleProto_checkRoot_iff _).mpr ?_
        dsimp only [tenCycleProto]
        have hell_eq : (finDPCast S.level_root (F.tab S.root).toFinDPTable).2 =
            (F.tab S.root).ell := by
          have h1 := finDPCast_toDPTable S.level_root (F.tab S.root).toFinDPTable
          have h2 := congrArg DPTable.ell h1
          simpa [DPTable.cast_ell, FinDPTable.toDPTable_ell, hrt_tab S.root] using h2
        rw [hell_eq]
        obtain ⟨hle10, hlt_wit, _⟩ :=
          verifiedDPForest_sound h3 S hnode_inj hvert hnd hmem F
        by_cases hlt10 : (F.tab S.root).ell < 10
        · obtain ⟨C, _, hch, hnfac, hClen⟩ := hlt_wit hlt10
          rw [← hClen]; exact hgood C hch hnfac
        · omega
  refine ⟨cert, hok, fun v ↦ ?_⟩
  have h1 := hlen v
  dsimp only [tenCycleCertSlope, tenCycleCertConst, M_tab, S_max, C_max, B_raw] at h1 ⊢
  have hring :
      radialCertSlope 10 * Nat.log 2 (max idBound (6 * Fintype.card V + 2)) + radialCertConst 10 +
        radialCertTabFactor 10 *
          (maxUpTo finDPTableSlope (planarTreeHeight 10 + 1) *
            (2 * Nat.log 2 (max idBound (6 * Fintype.card V + 2)) + 6) +
          maxUpTo finDPTableConst (planarTreeHeight 10 + 1)) =
      (radialCertSlope 10 +
          radialCertTabFactor 10 * (2 * maxUpTo finDPTableSlope (planarTreeHeight 10 + 1))) *
          Nat.log 2 (max idBound (6 * Fintype.card V + 2)) +
        (radialCertConst 10 +
          radialCertTabFactor 10 *
            (6 * maxUpTo finDPTableSlope (planarTreeHeight 10 + 1) +
              maxUpTo finDPTableConst (planarTreeHeight 10 + 1))) := by ring
  omega

end DPProtoInstances

end Papers.arxiv_2607_13677
