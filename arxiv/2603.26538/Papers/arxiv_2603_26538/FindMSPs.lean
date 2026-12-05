module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26538.Syncpoints

import Mathlib.Data.Finset.Card

/-!
# Algorithm 1 (`FindAllMSPs`) and Exact MSP Characterization

This module formalizes Algorithm 1 (`alg:findMSPs`, `main.tex:271-306`) of Ulrich Vogl and
Markus Siegle, *Finding Minimal Clusters in st-DAGs* (`arXiv:2603.26538`).

## Main definitions

* `Papers.arxiv_2603_26538.StDAG.inTwinClass`, `outTwinClass`, `inTwinClasses`,
  `outTwinClasses`: full in-twin and out-twin equivalence classes.
* `Papers.arxiv_2603_26538.StDAG.findAllMSPsLiteral`: literal output set of Algorithm 1
  (`alg:findMSPs`) before guarding halfsyncpoints whose opposite border is a twin class.
* `Papers.arxiv_2603_26538.StDAG.findAllMSPs`: repaired Algorithm 1 adding the
  `¬ G.IsInTwins S` and `¬ G.IsOutTwins P` guards in the halfsyncpoint branches.

## Main results

* `Papers.arxiv_2603_26538.StDAG.mem_findAllMSPs_iff_isMSP`: soundness and completeness of
  `findAllMSPs` — its output is the exact set of all Maximum Syncpoints of `G`.
-/

public section

namespace Papers.arxiv_2603_26538

namespace StDAG

variable {V : Type*} [Fintype V]

/-- Full in-twin equivalence class of vertex `v` (all vertices sharing `predSet v`). -/
noncomputable def inTwinClass (G : StDAG V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w : V ↦ G.predSet w = G.predSet v)

/-- Membership in `inTwinClass`. -/
@[simp]
theorem mem_inTwinClass (G : StDAG V) (v w : V) :
    w ∈ G.inTwinClass v ↔ G.predSet w = G.predSet v := by
  classical
  simp [inTwinClass]

/-- Full out-twin equivalence class of vertex `u` (all vertices sharing `succSet u`). -/
noncomputable def outTwinClass (G : StDAG V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w : V ↦ G.succSet w = G.succSet u)

/-- Membership in `outTwinClass`. -/
@[simp]
theorem mem_outTwinClass (G : StDAG V) (u w : V) :
    w ∈ G.outTwinClass u ↔ G.succSet w = G.succSet u := by
  classical
  simp [outTwinClass]

/-- All nontrivial out-twin classes (size `≥ 2`) of `G`. -/
noncomputable def outTwinClasses (G : StDAG V) : Finset (Finset V) := by
  classical
  exact (Finset.univ.image G.outTwinClass).filter (fun P ↦ 2 ≤ P.card)

/-- Membership in `outTwinClasses`. -/
theorem mem_outTwinClasses (G : StDAG V) (P : Finset V) :
    P ∈ G.outTwinClasses ↔ (∃ u : V, G.outTwinClass u = P) ∧ 2 ≤ P.card := by
  classical
  simp [outTwinClasses]

/-- All nontrivial in-twin classes (size `≥ 2`) of `G`. -/
noncomputable def inTwinClasses (G : StDAG V) : Finset (Finset V) := by
  classical
  exact (Finset.univ.image G.inTwinClass).filter (fun S ↦ 2 ≤ S.card)

/-- Membership in `inTwinClasses`. -/
theorem mem_inTwinClasses (G : StDAG V) (S : Finset V) :
    S ∈ G.inTwinClasses ↔ (∃ v : V, G.inTwinClass v = S) ∧ 2 ≤ S.card := by
  classical
  simp [inTwinClasses]

/-- Literal output set of Algorithm 1 (`FindAllMSPs`, `main.tex:271-306`):
emits `outEdgesOf P` for every out-twin class `P`, `inEdgesOf S` for every in-twin class `S`,
and `{(u, v)}` for every 11SP edge. -/
noncomputable def findAllMSPsLiteral (G : StDAG V) : Finset (Finset (V × V)) := by
  classical
  let fromOut : Finset (Finset (V × V)) := G.outTwinClasses.image G.outEdgesOf
  let fromIn : Finset (Finset (V × V)) := G.inTwinClasses.image G.inEdgesOf
  let from11 : Finset (Finset (V × V)) :=
    (G.edgeFinset.filter (fun e ↦ (G.succSet e.1).card = 1 ∧ (G.predSet e.2).card = 1)).image
      (fun e ↦ {e})
  exact (fromOut ∪ fromIn) ∪ from11

/-- Membership in `findAllMSPsLiteral`. -/
theorem mem_findAllMSPsLiteral (G : StDAG V) (X : Finset (V × V)) :
    X ∈ G.findAllMSPsLiteral ↔
      (∃ P ∈ G.outTwinClasses, G.outEdgesOf P = X) ∨
      (∃ S ∈ G.inTwinClasses, G.inEdgesOf S = X) ∨
      (∃ e ∈ G.edgeFinset, (G.succSet e.1).card = 1 ∧ (G.predSet e.2).card = 1 ∧ {e} = X) := by
  classical
  simp only [findAllMSPsLiteral, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ((h1 | h2) | ⟨e, ⟨he, h1, h2⟩, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨e, he, h1, h2, rfl⟩)
  · rintro (h1 | h2 | ⟨e, he, h1, h2, rfl⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨e, ⟨he, h1, h2⟩, rfl⟩

/-- Repaired Algorithm 1 (`FindAllMSPs`): filters out non-maximal halfsyncpoints whose opposite
border forms a twin class of a strictly larger halfsyncpoint (`¬ G.IsInTwins S` in the BHSP
branch and `¬ G.IsOutTwins P` in the FHSP branch). -/
noncomputable def findAllMSPs (G : StDAG V) : Finset (Finset (V × V)) := by
  classical
  let fromOut : Finset (Finset (V × V)) :=
    (G.outTwinClasses.filter (fun P ↦
      let X := G.outEdgesOf P
      G.SyncCondA X ∨ ¬ G.IsInTwins (endVerts X))).image G.outEdgesOf
  let fromIn : Finset (Finset (V × V)) :=
    (G.inTwinClasses.filter (fun S ↦
      let X := G.inEdgesOf S
      G.SyncCondB X ∨ ¬ G.IsOutTwins (startVerts X))).image G.inEdgesOf
  let from11 : Finset (Finset (V × V)) :=
    (G.edgeFinset.filter (fun e ↦ (G.succSet e.1).card = 1 ∧ (G.predSet e.2).card = 1)).image
      (fun e ↦ {e})
  exact (fromOut ∪ fromIn) ∪ from11

/-- Membership in `findAllMSPs`. -/
theorem mem_findAllMSPs (G : StDAG V) (X : Finset (V × V)) :
    X ∈ G.findAllMSPs ↔
      (∃ P ∈ G.outTwinClasses,
        (G.SyncCondA (G.outEdgesOf P) ∨ ¬ G.IsInTwins (endVerts (G.outEdgesOf P))) ∧
        G.outEdgesOf P = X) ∨
      (∃ S ∈ G.inTwinClasses,
        (G.SyncCondB (G.inEdgesOf S) ∨ ¬ G.IsOutTwins (startVerts (G.inEdgesOf S))) ∧
        G.inEdgesOf S = X) ∨
      (∃ e ∈ G.edgeFinset, (G.succSet e.1).card = 1 ∧ (G.predSet e.2).card = 1 ∧ {e} = X) := by
  classical
  simp only [findAllMSPs, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ((⟨P, ⟨hP, hcond⟩, rfl⟩ | ⟨S, ⟨hS, hcond⟩, rfl⟩) | ⟨e, ⟨he, h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨P, hP, hcond, rfl⟩
    · exact Or.inr (Or.inl ⟨S, hS, hcond, rfl⟩)
    · exact Or.inr (Or.inr ⟨e, he, h1, h2, rfl⟩)
  · rintro (⟨P, hP, hcond, rfl⟩ | ⟨S, hS, hcond, rfl⟩ | ⟨e, he, h1, h2, rfl⟩)
    · exact Or.inl (Or.inl ⟨P, ⟨hP, hcond⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨S, ⟨hS, hcond⟩, rfl⟩)
    · exact Or.inr ⟨e, ⟨he, h1, h2⟩, rfl⟩

/-- Every edge-set `{(u, v)}` with `|Succ(u)| = 1` and `|Pred(v)| = 1` is an FSP (and 11SP). -/
private theorem isFSP_singleton_of_deg_one {G : StDAG V} {e : V × V}
    (he : G.Adj e.1 e.2) (hs1 : (G.succSet e.1).card = 1) (hp1 : (G.predSet e.2).card = 1) :
    G.IsFSP ({e} : Finset (V × V)) := by
  have hP : startVerts ({e} : Finset (V × V)) = {e.1} := by
    ext x; simp [Prod.ext_iff]
  have hS : endVerts ({e} : Finset (V × V)) = {e.2} := by
    ext x; simp [Prod.ext_iff]
  have hsucc : G.succSet e.1 = {e.2} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨(G.mem_succSet e.1 e.2).2 he, fun y hy ↦ by
        rcases Finset.card_eq_one.1 hs1 with ⟨z, hz⟩
        have h1 : e.2 = z := Finset.mem_singleton.1 (hz ▸ (G.mem_succSet e.1 e.2).2 he)
        have h2 : y = z := Finset.mem_singleton.1 (hz ▸ hy)
        exact h2.trans h1.symm⟩
  have hpred : G.predSet e.2 = {e.1} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨(G.mem_predSet e.1 e.2).2 he, fun x hx ↦ by
        rcases Finset.card_eq_one.1 hp1 with ⟨z, hz⟩
        have h1 : e.1 = z := Finset.mem_singleton.1 (hz ▸ (G.mem_predSet e.1 e.2).2 he)
        have h2 : x = z := Finset.mem_singleton.1 (hz ▸ hx)
        exact h2.trans h1.symm⟩
  refine ⟨⟨Finset.singleton_nonempty e, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    exact (G.mem_edgeFinset x).2 (hx ▸ he)
  · intro u hu v hv _
    rw [hP, Finset.mem_singleton] at hu
    rw [hS, Finset.mem_singleton] at hv
    exact Finset.mem_singleton.2 (Prod.ext hu hv)
  · refine ⟨Or.inl (by rw [hS, Finset.card_singleton]), fun v hv ↦ ?_⟩
    rw [hS, Finset.mem_singleton] at hv
    rw [hv, hP, hpred]
  · refine ⟨Or.inl (by rw [hP, Finset.card_singleton]), fun u hu ↦ ?_⟩
    rw [hP, Finset.mem_singleton] at hu
    rw [hu, hS, hsucc]

/-- Helper: `outEdgesOf P` for a nontrivial out-twin class `P` satisfies `IsCompleteEdgeBlock`
and `SyncCondB` with `startVerts = P`. -/
private theorem outTwinClass_block_and_condB {G : StDAG V} {P : Finset V}
    (hP : P ∈ G.outTwinClasses) :
    G.IsCompleteEdgeBlock (G.outEdgesOf P) ∧
    G.SyncCondB (G.outEdgesOf P) ∧
    startVerts (G.outEdgesOf P) = P := by
  classical
  rcases (G.mem_outTwinClasses P).1 hP with ⟨⟨u₀, rfl⟩, hcard⟩
  set P := G.outTwinClass u₀
  have hu₀P : u₀ ∈ P := (G.mem_outTwinClass u₀ u₀).2 rfl
  have hu₀t : u₀ ≠ G.t := by
    intro ht
    rcases Finset.exists_mem_ne (by omega : 1 < P.card) G.t with ⟨u₁, hu₁, hne⟩
    have hsucc := (G.mem_outTwinClass u₀ u₁).1 hu₁
    rw [ht, G.succSet_target, G.succSet_eq_empty_iff] at hsucc
    exact hne hsucc
  rcases G.exists_succ_of_ne_target hu₀t with ⟨v₀, hv₀⟩
  have hPeq : startVerts (G.outEdgesOf P) = P := by
    ext u
    simp only [mem_startVerts, mem_outEdgesOf]
    constructor
    · rintro ⟨_, _, hu⟩; exact hu
    · intro hu
      have huv₀ : G.Adj u v₀ := by
        rw [← G.mem_succSet, (G.mem_outTwinClass u₀ u).1 hu, G.mem_succSet]
        exact hv₀
      exact ⟨v₀, huv₀, hu⟩
  have hSeq : endVerts (G.outEdgesOf P) = G.succSet u₀ := by
    ext v
    simp only [mem_endVerts, mem_outEdgesOf, mem_succSet]
    constructor
    · rintro ⟨u, huv, hu⟩
      rw [← G.mem_succSet, ← (G.mem_outTwinClass u₀ u).1 hu, G.mem_succSet]
      exact huv
    · intro hv
      exact ⟨u₀, hv, hu₀P⟩
  refine ⟨⟨⟨(u₀, v₀), (G.mem_outEdgesOf P (u₀, v₀)).2 ⟨hv₀, hu₀P⟩⟩, ?_, ?_⟩, ?_, hPeq⟩
  · intro e he
    exact (G.mem_edgeFinset e).2 ((G.mem_outEdgesOf P e).1 he).1
  · intro u hu v _ hadj
    rw [hPeq] at hu
    exact (G.mem_outEdgesOf P (u, v)).2 ⟨hadj, hu⟩
  · refine ⟨Or.inr ⟨by rw [hPeq]; exact hcard, fun a ha b hb ↦ ?_⟩, fun u hu ↦ ?_⟩
    · rw [hPeq] at ha hb
      rw [(G.mem_outTwinClass u₀ a).1 ha, (G.mem_outTwinClass u₀ b).1 hb]
    · rw [hPeq] at hu
      rw [hSeq, (G.mem_outTwinClass u₀ u).1 hu]

/-- Helper: `inEdgesOf S` for a nontrivial in-twin class `S` satisfies `IsCompleteEdgeBlock`
and `SyncCondA` with `endVerts = S`. -/
private theorem inTwinClass_block_and_condA {G : StDAG V} {S : Finset V}
    (hS : S ∈ G.inTwinClasses) :
    G.IsCompleteEdgeBlock (G.inEdgesOf S) ∧
    G.SyncCondA (G.inEdgesOf S) ∧
    endVerts (G.inEdgesOf S) = S := by
  classical
  rcases (G.mem_inTwinClasses S).1 hS with ⟨⟨v₀, rfl⟩, hcard⟩
  set S := G.inTwinClass v₀
  have hv₀S : v₀ ∈ S := (G.mem_inTwinClass v₀ v₀).2 rfl
  have hv₀s : v₀ ≠ G.s := by
    intro hs
    rcases Finset.exists_mem_ne (by omega : 1 < S.card) G.s with ⟨v₁, hv₁, hne⟩
    have hpred := (G.mem_inTwinClass v₀ v₁).1 hv₁
    rw [hs, G.predSet_source, G.predSet_eq_empty_iff] at hpred
    exact hne hpred
  rcases G.exists_pred_of_ne_source hv₀s with ⟨u₀, hu₀⟩
  have hSeq : endVerts (G.inEdgesOf S) = S := by
    ext v
    simp only [mem_endVerts, mem_inEdgesOf]
    constructor
    · rintro ⟨_, _, hv⟩; exact hv
    · intro hv
      have hu₀v : G.Adj u₀ v := by
        rw [← G.mem_predSet, (G.mem_inTwinClass v₀ v).1 hv, G.mem_predSet]
        exact hu₀
      exact ⟨u₀, hu₀v, hv⟩
  have hPeq : startVerts (G.inEdgesOf S) = G.predSet v₀ := by
    ext u
    simp only [mem_startVerts, mem_inEdgesOf, mem_predSet]
    constructor
    · rintro ⟨v, huv, hv⟩
      rw [← G.mem_predSet, ← (G.mem_inTwinClass v₀ v).1 hv, G.mem_predSet]
      exact huv
    · intro hu
      exact ⟨v₀, hu, hv₀S⟩
  refine ⟨⟨⟨(u₀, v₀), (G.mem_inEdgesOf S (u₀, v₀)).2 ⟨hu₀, hv₀S⟩⟩, ?_, ?_⟩, ?_, hSeq⟩
  · intro e he
    exact (G.mem_edgeFinset e).2 ((G.mem_inEdgesOf S e).1 he).1
  · intro u _ v hv hadj
    rw [hSeq] at hv
    exact (G.mem_inEdgesOf S (u, v)).2 ⟨hadj, hv⟩
  · refine ⟨Or.inr ⟨by rw [hSeq]; exact hcard, fun a ha b hb ↦ ?_⟩, fun v hv ↦ ?_⟩
    · rw [hSeq] at ha hb
      rw [(G.mem_inTwinClass v₀ a).1 ha, (G.mem_inTwinClass v₀ b).1 hb]
    · rw [hSeq] at hv
      rw [hPeq, (G.mem_inTwinClass v₀ v).1 hv]

/-- Helper: any syncpoint satisfying `SyncCondB` equals `outEdgesOf (startVerts X)`. -/
private theorem outEdgesOf_startVerts_eq {G : StDAG V} {X : Finset (V × V)}
    (hsp : G.IsSyncpoint X) (hB : G.SyncCondB X) :
    G.outEdgesOf (startVerts X) = X := by
  ext ⟨u, v⟩
  rw [mem_outEdgesOf]
  constructor
  · rintro ⟨hadj, hu⟩
    have hv : v ∈ endVerts X := by
      rw [← hB.succSet_eq u hu, G.mem_succSet]
      exact hadj
    rw [hsp.eq_product]
    exact Finset.mem_product.2 ⟨hu, hv⟩
  · intro huv
    have hu : u ∈ startVerts X := (mem_startVerts X u).2 ⟨v, huv⟩
    have hv : v ∈ endVerts X := (mem_endVerts X v).2 ⟨u, huv⟩
    exact ⟨hsp.adj_of_mem hu hv, hu⟩

/-- Helper: any syncpoint satisfying `SyncCondA` equals `inEdgesOf (endVerts X)`. -/
private theorem inEdgesOf_endVerts_eq {G : StDAG V} {X : Finset (V × V)}
    (hsp : G.IsSyncpoint X) (hA : G.SyncCondA X) :
    G.inEdgesOf (endVerts X) = X := by
  ext ⟨u, v⟩
  rw [mem_inEdgesOf]
  constructor
  · rintro ⟨hadj, hv⟩
    have hu : u ∈ startVerts X := by
      rw [← hA.predSet_eq v hv, G.mem_predSet]
      exact hadj
    rw [hsp.eq_product]
    exact Finset.mem_product.2 ⟨hu, hv⟩
  · intro huv
    have hu : u ∈ startVerts X := (mem_startVerts X u).2 ⟨v, huv⟩
    have hv : v ∈ endVerts X := (mem_endVerts X v).2 ⟨u, huv⟩
    exact ⟨hsp.adj_of_mem hu hv, hv⟩

/-- **Soundness and completeness of repaired Algorithm 1 (`findAllMSPs`)**:
`findAllMSPs G` produces the exact set of all Maximum Syncpoints of `G`. -/
theorem mem_findAllMSPs_iff_isMSP (G : StDAG V) (X : Finset (V × V)) :
    X ∈ G.findAllMSPs ↔ G.IsMSP X := by
  classical
  constructor
  · intro hX
    simp only [findAllMSPs, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hX
    rcases hX with (⟨P, ⟨hP, hcond⟩, rfl⟩ | ⟨S, ⟨hS, hcond⟩, rfl⟩) | ⟨e, ⟨he, hs1, hp1⟩, rfl⟩
    · rcases outTwinClass_block_and_condB hP with ⟨hblk, hB, hPeq⟩
      rcases (G.mem_outTwinClasses P).1 hP with ⟨⟨u₀, hu₀eq⟩, hPcard⟩
      by_cases hA : G.SyncCondA (G.outEdgesOf P)
      · exact lemma_maxsp ⟨hblk, hA, hB⟩
      · have hnotTw : ¬ G.IsInTwins (endVerts (G.outEdgesOf P)) := hcond.resolve_left hA
        have hBH : G.IsBHSP (G.outEdgesOf P) := ⟨hblk, hB, hA, by rw [hPeq]; exact hPcard⟩
        refine ⟨(G.isSyncpoint_iff _).2 (Or.inr (Or.inr hBH)), fun Y hY hsub ↦ ?_⟩
        have hPsub : P ⊆ startVerts Y := hPeq ▸ startVerts_mono hsub.1
        have hSsub : endVerts (G.outEdgesOf P) ⊆ endVerts Y := endVerts_mono hsub.1
        rcases hblk.nonempty with ⟨⟨a₀, b₀⟩, hab₀⟩
        have ha₀P : a₀ ∈ P := hPeq ▸ (mem_startVerts _ a₀).2 ⟨b₀, hab₀⟩
        have hb₀S : b₀ ∈ endVerts (G.outEdgesOf P) := (mem_endVerts _ b₀).2 ⟨a₀, hab₀⟩
        rcases (G.isSyncpoint_iff Y).1 hY with hYF | hYFH | hYBH
        · have hSeq : endVerts Y = endVerts (G.outEdgesOf P) := by
            rw [← hYF.condB.succSet_eq a₀ (hPsub ha₀P), hB.succSet_eq a₀ (hPeq.symm ▸ ha₀P)]
          have hPsub2 : startVerts Y ⊆ P := by
            intro u hu
            rw [← hu₀eq, mem_outTwinClass]
            rw [hYF.condB.succSet_eq u hu, hSeq, ← hB.succSet_eq a₀ (hPeq.symm ▸ ha₀P)]
            exact (G.mem_outTwinClass u₀ a₀).1 (hu₀eq.symm ▸ ha₀P)
          have hYsub : Y ⊆ G.outEdgesOf P := by
            intro ⟨u, v⟩ huv
            have huY : u ∈ startVerts Y := (mem_startVerts Y u).2 ⟨v, huv⟩
            have hvY : v ∈ endVerts Y := (mem_endVerts Y v).2 ⟨u, huv⟩
            exact (G.mem_outEdgesOf P (u, v)).2 ⟨hY.adj_of_mem huY hvY, hPsub2 huY⟩
          exact hsub.2 hYsub
        · by_cases hS2 : 2 ≤ (endVerts (G.outEdgesOf P)).card
          · refine hnotTw ⟨hS2, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
            rw [hYFH.condA.predSet_eq v₁ (hSsub hv₁), hYFH.condA.predSet_eq v₂ (hSsub hv₂)]
          · have hS1 : (endVerts (G.outEdgesOf P)).card = 1 := by
              have := Finset.card_pos.2 ⟨b₀, hb₀S⟩
              omega
            have hY2 : 2 ≤ (endVerts Y).card := hYFH.two_le_endVerts
            rcases Finset.exists_mem_ne (by omega : 1 < (endVerts Y).card) b₀ with ⟨w, hwY, hwb⟩
            have ha₀w : G.Adj a₀ w := hY.adj_of_mem (hPsub ha₀P) hwY
            have hwS : w ∈ endVerts (G.outEdgesOf P) := by
              rw [← hB.succSet_eq a₀ (hPeq.symm ▸ ha₀P), G.mem_succSet]
              exact ha₀w
            rcases Finset.card_eq_one.1 hS1 with ⟨z, hz⟩
            have h1 : b₀ = z := Finset.mem_singleton.1 (hz ▸ hb₀S)
            have h2 : w = z := Finset.mem_singleton.1 (hz ▸ hwS)
            exact hwb (h2.trans h1.symm)
        · have hSeq : endVerts Y = endVerts (G.outEdgesOf P) := by
            rw [← hYBH.condB.succSet_eq a₀ (hPsub ha₀P), hB.succSet_eq a₀ (hPeq.symm ▸ ha₀P)]
          have hPsub2 : startVerts Y ⊆ P := by
            intro u hu
            rw [← hu₀eq, mem_outTwinClass]
            rw [hYBH.condB.succSet_eq u hu, hSeq, ← hB.succSet_eq a₀ (hPeq.symm ▸ ha₀P)]
            exact (G.mem_outTwinClass u₀ a₀).1 (hu₀eq.symm ▸ ha₀P)
          have hYsub : Y ⊆ G.outEdgesOf P := by
            intro ⟨u, v⟩ huv
            have huY : u ∈ startVerts Y := (mem_startVerts Y u).2 ⟨v, huv⟩
            have hvY : v ∈ endVerts Y := (mem_endVerts Y v).2 ⟨u, huv⟩
            exact (G.mem_outEdgesOf P (u, v)).2 ⟨hY.adj_of_mem huY hvY, hPsub2 huY⟩
          exact hsub.2 hYsub
    · rcases inTwinClass_block_and_condA hS with ⟨hblk, hA, hSeq⟩
      rcases (G.mem_inTwinClasses S).1 hS with ⟨⟨v₀, hv₀eq⟩, hScard⟩
      by_cases hB : G.SyncCondB (G.inEdgesOf S)
      · exact lemma_maxsp ⟨hblk, hA, hB⟩
      · have hnotTw : ¬ G.IsOutTwins (startVerts (G.inEdgesOf S)) := hcond.resolve_left hB
        have hFH : G.IsFHSP (G.inEdgesOf S) := ⟨hblk, hA, hB, by rw [hSeq]; exact hScard⟩
        refine ⟨(G.isSyncpoint_iff _).2 (Or.inr (Or.inl hFH)), fun Y hY hsub ↦ ?_⟩
        have hSsub : S ⊆ endVerts Y := hSeq ▸ endVerts_mono hsub.1
        have hPsub : startVerts (G.inEdgesOf S) ⊆ startVerts Y := startVerts_mono hsub.1
        rcases hblk.nonempty with ⟨⟨a₀, b₀⟩, hab₀⟩
        have hb₀S : b₀ ∈ S := hSeq ▸ (mem_endVerts _ b₀).2 ⟨a₀, hab₀⟩
        have ha₀P : a₀ ∈ startVerts (G.inEdgesOf S) := (mem_startVerts _ a₀).2 ⟨b₀, hab₀⟩
        rcases (G.isSyncpoint_iff Y).1 hY with hYF | hYFH | hYBH
        · have hPeq : startVerts Y = startVerts (G.inEdgesOf S) := by
            rw [← hYF.condA.predSet_eq b₀ (hSsub hb₀S), hA.predSet_eq b₀ (hSeq.symm ▸ hb₀S)]
          have hSsub2 : endVerts Y ⊆ S := by
            intro v hv
            rw [← hv₀eq, mem_inTwinClass]
            rw [hYF.condA.predSet_eq v hv, hPeq, ← hA.predSet_eq b₀ (hSeq.symm ▸ hb₀S)]
            exact (G.mem_inTwinClass v₀ b₀).1 (hv₀eq.symm ▸ hb₀S)
          have hYsub : Y ⊆ G.inEdgesOf S := by
            intro ⟨u, v⟩ huv
            have huY : u ∈ startVerts Y := (mem_startVerts Y u).2 ⟨v, huv⟩
            have hvY : v ∈ endVerts Y := (mem_endVerts Y v).2 ⟨u, huv⟩
            exact (G.mem_inEdgesOf S (u, v)).2 ⟨hY.adj_of_mem huY hvY, hSsub2 hvY⟩
          exact hsub.2 hYsub
        · have hPeq : startVerts Y = startVerts (G.inEdgesOf S) := by
            rw [← hYFH.condA.predSet_eq b₀ (hSsub hb₀S), hA.predSet_eq b₀ (hSeq.symm ▸ hb₀S)]
          have hSsub2 : endVerts Y ⊆ S := by
            intro v hv
            rw [← hv₀eq, mem_inTwinClass]
            rw [hYFH.condA.predSet_eq v hv, hPeq, ← hA.predSet_eq b₀ (hSeq.symm ▸ hb₀S)]
            exact (G.mem_inTwinClass v₀ b₀).1 (hv₀eq.symm ▸ hb₀S)
          have hYsub : Y ⊆ G.inEdgesOf S := by
            intro ⟨u, v⟩ huv
            have huY : u ∈ startVerts Y := (mem_startVerts Y u).2 ⟨v, huv⟩
            have hvY : v ∈ endVerts Y := (mem_endVerts Y v).2 ⟨u, huv⟩
            exact (G.mem_inEdgesOf S (u, v)).2 ⟨hY.adj_of_mem huY hvY, hSsub2 hvY⟩
          exact hsub.2 hYsub
        · by_cases hP2 : 2 ≤ (startVerts (G.inEdgesOf S)).card
          · refine hnotTw ⟨hP2, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
            rw [hYBH.condB.succSet_eq u₁ (hPsub hu₁), hYBH.condB.succSet_eq u₂ (hPsub hu₂)]
          · have hP1 : (startVerts (G.inEdgesOf S)).card = 1 := by
              have := Finset.card_pos.2 ⟨a₀, ha₀P⟩
              omega
            have hY2 : 2 ≤ (startVerts Y).card := hYBH.two_le_startVerts
            rcases Finset.exists_mem_ne (by omega : 1 < (startVerts Y).card) a₀ with ⟨w, hwY, hwa⟩
            have hwb₀ : G.Adj w b₀ := hY.adj_of_mem hwY (hSsub hb₀S)
            have hwP : w ∈ startVerts (G.inEdgesOf S) := by
              rw [← hA.predSet_eq b₀ (hSeq.symm ▸ hb₀S), G.mem_predSet]
              exact hwb₀
            rcases Finset.card_eq_one.1 hP1 with ⟨z, hz⟩
            have h1 : a₀ = z := Finset.mem_singleton.1 (hz ▸ ha₀P)
            have h2 : w = z := Finset.mem_singleton.1 (hz ▸ hwP)
            exact hwa (h2.trans h1.symm)
    · exact lemma_maxsp (isFSP_singleton_of_deg_one ((G.mem_edgeFinset e).1 he) hs1 hp1)
  · intro hMSP
    simp only [findAllMSPs, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    rcases (G.isSyncpoint_iff X).1 hMSP.isSyncpoint with hF | hFH | hBH
    · by_cases hP2 : 2 ≤ (startVerts X).card
      · left; left
        rcases hMSP.isSyncpoint.startVerts_nonempty with ⟨u₀, hu₀⟩
        have hPeq : startVerts X = G.outTwinClass u₀ := by
          ext u
          simp only [mem_outTwinClass]
          constructor
          · intro hu
            rw [hF.condB.succSet_eq u hu, hF.condB.succSet_eq u₀ hu₀]
          · intro hsucc
            rcases hMSP.isSyncpoint.endVerts_nonempty with ⟨v₀, hv₀⟩
            have huv₀ : G.Adj u v₀ := by
              rw [← G.mem_succSet, hsucc, hF.condB.succSet_eq u₀ hu₀]
              exact hv₀
            rw [← hF.condA.predSet_eq v₀ hv₀, G.mem_predSet]
            exact huv₀
        have hXeq : G.outEdgesOf (startVerts X) = X :=
          outEdgesOf_startVerts_eq hMSP.isSyncpoint hF.condB
        refine ⟨startVerts X,
          ⟨(G.mem_outTwinClasses _).2 ⟨⟨u₀, hPeq.symm⟩, hP2⟩, Or.inl (hXeq.symm ▸ hF.condA)⟩,
          hXeq⟩
      · have hP1 : (startVerts X).card = 1 := by
          have := Finset.card_pos.2 hMSP.isSyncpoint.startVerts_nonempty
          omega
        by_cases hS2 : 2 ≤ (endVerts X).card
        · left; right
          rcases hMSP.isSyncpoint.endVerts_nonempty with ⟨v₀, hv₀⟩
          have hSeq : endVerts X = G.inTwinClass v₀ := by
            ext v
            simp only [mem_inTwinClass]
            constructor
            · intro hv
              rw [hF.condA.predSet_eq v hv, hF.condA.predSet_eq v₀ hv₀]
            · intro hpred
              rcases hMSP.isSyncpoint.startVerts_nonempty with ⟨u₀, hu₀⟩
              have hu₀v : G.Adj u₀ v := by
                rw [← G.mem_predSet, hpred, hF.condA.predSet_eq v₀ hv₀]
                exact hu₀
              rw [← hF.condB.succSet_eq u₀ hu₀, G.mem_succSet]
              exact hu₀v
          have hXeq : G.inEdgesOf (endVerts X) = X :=
            inEdgesOf_endVerts_eq hMSP.isSyncpoint hF.condA
          refine ⟨endVerts X,
            ⟨(G.mem_inTwinClasses _).2 ⟨⟨v₀, hSeq.symm⟩, hS2⟩, Or.inl (hXeq.symm ▸ hF.condB)⟩,
            hXeq⟩
        · right
          have hS1 : (endVerts X).card = 1 := by
            have := Finset.card_pos.2 hMSP.isSyncpoint.endVerts_nonempty
            omega
          rcases Finset.card_eq_one.1 hP1 with ⟨u₀, hu₀⟩
          rcases Finset.card_eq_one.1 hS1 with ⟨v₀, hv₀⟩
          have hXeq : ({(u₀, v₀)} : Finset (V × V)) = X := by
            rw [hMSP.isSyncpoint.eq_product, hu₀, hv₀]
            ext ⟨a, b⟩
            simp [Prod.ext_iff]
          have hadj : G.Adj u₀ v₀ :=
            hMSP.isSyncpoint.adj_of_mem (hu₀.symm ▸ Finset.mem_singleton_self u₀)
              (hv₀.symm ▸ Finset.mem_singleton_self v₀)
          refine ⟨(u₀, v₀), ⟨(G.mem_edgeFinset _).2 hadj, ?_, ?_⟩, hXeq⟩
          · rw [hF.condB.succSet_eq u₀ (hu₀.symm ▸ Finset.mem_singleton_self u₀), hv₀,
              Finset.card_singleton]
          · rw [hF.condA.predSet_eq v₀ (hv₀.symm ▸ Finset.mem_singleton_self v₀), hu₀,
              Finset.card_singleton]
    · left; right
      rcases hMSP.isSyncpoint.endVerts_nonempty with ⟨v₀, hv₀⟩
      have hSeq : endVerts X = G.inTwinClass v₀ := by
        ext v
        simp only [mem_inTwinClass]
        constructor
        · intro hv
          rw [hFH.condA.predSet_eq v hv, hFH.condA.predSet_eq v₀ hv₀]
        · intro hpred
          by_contra hvX
          set S' := G.inTwinClass v₀
          have hS' : S' ∈ G.inTwinClasses := by
            refine (G.mem_inTwinClasses S').2 ⟨⟨v₀, rfl⟩, ?_⟩
            have hsub : endVerts X ⊆ S' := fun w hw ↦ (G.mem_inTwinClass v₀ w).2
              (by rw [hFH.condA.predSet_eq w hw, hFH.condA.predSet_eq v₀ hv₀])
            exact le_trans hFH.two_le_endVerts (Finset.card_le_card hsub)
          rcases inTwinClass_block_and_condA hS' with ⟨hblk', hA', hS'eq⟩
          have hYsp : G.IsSyncpoint (G.inEdgesOf S') := by
            by_cases hB' : G.SyncCondB (G.inEdgesOf S')
            · exact (G.isSyncpoint_iff _).2 (Or.inl ⟨hblk', hA', hB'⟩)
            · exact (G.isSyncpoint_iff _).2
                (Or.inr (Or.inl ⟨hblk', hA', hB',
                  by rw [hS'eq]; exact ((G.mem_inTwinClasses S').1 hS').2⟩))
          have hXsub : X ⊆ G.inEdgesOf S' := by
            intro ⟨a, b⟩ hab
            have hbX : b ∈ endVerts X := (mem_endVerts X b).2 ⟨a, hab⟩
            exact (G.mem_inEdgesOf S' (a, b)).2
              ⟨hMSP.isSyncpoint.adj_of_mem ((mem_startVerts X a).2 ⟨b, hab⟩) hbX,
                (G.mem_inTwinClass v₀ b).2
                  (by rw [hFH.condA.predSet_eq b hbX, hFH.condA.predSet_eq v₀ hv₀])⟩
          have hne : X ≠ G.inEdgesOf S' := by
            intro heq
            have hv' : v ∈ endVerts (G.inEdgesOf S') := by
              rw [hS'eq]; exact (G.mem_inTwinClass v₀ v).2 hpred
            rw [← heq] at hv'
            exact hvX hv'
          exact hMSP.maximal (G.inEdgesOf S') hYsp (Finset.ssubset_iff_subset_ne.2 ⟨hXsub, hne⟩)
      have hXeq : G.inEdgesOf (endVerts X) = X :=
        inEdgesOf_endVerts_eq hMSP.isSyncpoint hFH.condA
      have hnotOut : ¬ G.IsOutTwins (startVerts X) := by
        intro hOut
        rcases hMSP.isSyncpoint.startVerts_nonempty with ⟨u₀, hu₀⟩
        have hP' : G.outTwinClass u₀ ∈ G.outTwinClasses := by
          refine (G.mem_outTwinClasses _).2 ⟨⟨u₀, rfl⟩, ?_⟩
          have hsub : startVerts X ⊆ G.outTwinClass u₀ := fun w hw ↦
            (G.mem_outTwinClass u₀ w).2 (hOut.succSet_eq w hw u₀ hu₀)
          exact le_trans hOut.two_le_card (Finset.card_le_card hsub)
        rcases outTwinClass_block_and_condB hP' with ⟨hblk', hB', hP'eq⟩
        have hYsp : G.IsSyncpoint (G.outEdgesOf (G.outTwinClass u₀)) := by
          by_cases hA' : G.SyncCondA (G.outEdgesOf (G.outTwinClass u₀))
          · exact (G.isSyncpoint_iff _).2 (Or.inl ⟨hblk', hA', hB'⟩)
          · exact (G.isSyncpoint_iff _).2
              (Or.inr (Or.inr ⟨hblk', hB', hA',
                by rw [hP'eq]; exact ((G.mem_outTwinClasses _).1 hP').2⟩))
        have hXsub : X ⊆ G.outEdgesOf (G.outTwinClass u₀) := by
          intro ⟨a, b⟩ hab
          have haX : a ∈ startVerts X := (mem_startVerts X a).2 ⟨b, hab⟩
          exact (G.mem_outEdgesOf _ (a, b)).2
            ⟨hMSP.isSyncpoint.adj_of_mem haX ((mem_endVerts X b).2 ⟨a, hab⟩),
              (G.mem_outTwinClass u₀ a).2 (hOut.succSet_eq a haX u₀ hu₀)⟩
        have hne : X ≠ G.outEdgesOf (G.outTwinClass u₀) := by
          intro heq
          exact hFH.not_condB (heq ▸ hB')
        exact hMSP.maximal _ hYsp (Finset.ssubset_iff_subset_ne.2 ⟨hXsub, hne⟩)
      refine ⟨endVerts X,
        ⟨(G.mem_inTwinClasses _).2 ⟨⟨v₀, hSeq.symm⟩, hFH.two_le_endVerts⟩,
          Or.inr (by rw [hXeq]; exact hnotOut)⟩,
        hXeq⟩
    · left; left
      rcases hMSP.isSyncpoint.startVerts_nonempty with ⟨u₀, hu₀⟩
      have hPeq : startVerts X = G.outTwinClass u₀ := by
        ext u
        simp only [mem_outTwinClass]
        constructor
        · intro hu
          rw [hBH.condB.succSet_eq u hu, hBH.condB.succSet_eq u₀ hu₀]
        · intro hsucc
          by_contra huX
          set P' := G.outTwinClass u₀
          have hP' : P' ∈ G.outTwinClasses := by
            refine (G.mem_outTwinClasses P').2 ⟨⟨u₀, rfl⟩, ?_⟩
            have hsub : startVerts X ⊆ P' := fun w hw ↦ (G.mem_outTwinClass u₀ w).2
              (by rw [hBH.condB.succSet_eq w hw, hBH.condB.succSet_eq u₀ hu₀])
            exact le_trans hBH.two_le_startVerts (Finset.card_le_card hsub)
          rcases outTwinClass_block_and_condB hP' with ⟨hblk', hB', hP'eq⟩
          have hYsp : G.IsSyncpoint (G.outEdgesOf P') := by
            by_cases hA' : G.SyncCondA (G.outEdgesOf P')
            · exact (G.isSyncpoint_iff _).2 (Or.inl ⟨hblk', hA', hB'⟩)
            · exact (G.isSyncpoint_iff _).2
                (Or.inr (Or.inr ⟨hblk', hB', hA',
                  by rw [hP'eq]; exact ((G.mem_outTwinClasses P').1 hP').2⟩))
          have hXsub : X ⊆ G.outEdgesOf P' := by
            intro ⟨a, b⟩ hab
            have haX : a ∈ startVerts X := (mem_startVerts X a).2 ⟨b, hab⟩
            exact (G.mem_outEdgesOf P' (a, b)).2
              ⟨hMSP.isSyncpoint.adj_of_mem haX ((mem_endVerts X b).2 ⟨a, hab⟩),
                (G.mem_outTwinClass u₀ a).2
                  (by rw [hBH.condB.succSet_eq a haX, hBH.condB.succSet_eq u₀ hu₀])⟩
          have hne : X ≠ G.outEdgesOf P' := by
            intro heq
            have hu' : u ∈ startVerts (G.outEdgesOf P') := by
              rw [hP'eq]; exact (G.mem_outTwinClass u₀ u).2 hsucc
            rw [← heq] at hu'
            exact huX hu'
          exact hMSP.maximal (G.outEdgesOf P') hYsp (Finset.ssubset_iff_subset_ne.2 ⟨hXsub, hne⟩)
      have hXeq : G.outEdgesOf (startVerts X) = X :=
        outEdgesOf_startVerts_eq hMSP.isSyncpoint hBH.condB
      have hnotIn : ¬ G.IsInTwins (endVerts X) := by
        intro hIn
        rcases hMSP.isSyncpoint.endVerts_nonempty with ⟨v₀, hv₀⟩
        have hS' : G.inTwinClass v₀ ∈ G.inTwinClasses := by
          refine (G.mem_inTwinClasses _).2 ⟨⟨v₀, rfl⟩, ?_⟩
          have hsub : endVerts X ⊆ G.inTwinClass v₀ := fun w hw ↦
            (G.mem_inTwinClass v₀ w).2 (hIn.predSet_eq w hw v₀ hv₀)
          exact le_trans hIn.two_le_card (Finset.card_le_card hsub)
        rcases inTwinClass_block_and_condA hS' with ⟨hblk', hA', hS'eq⟩
        have hYsp : G.IsSyncpoint (G.inEdgesOf (G.inTwinClass v₀)) := by
          by_cases hB' : G.SyncCondB (G.inEdgesOf (G.inTwinClass v₀))
          · exact (G.isSyncpoint_iff _).2 (Or.inl ⟨hblk', hA', hB'⟩)
          · exact (G.isSyncpoint_iff _).2
              (Or.inr (Or.inl ⟨hblk', hA', hB',
                by rw [hS'eq]; exact ((G.mem_inTwinClasses _).1 hS').2⟩))
        have hXsub : X ⊆ G.inEdgesOf (G.inTwinClass v₀) := by
          intro ⟨a, b⟩ hab
          have hbX : b ∈ endVerts X := (mem_endVerts X b).2 ⟨a, hab⟩
          exact (G.mem_inEdgesOf _ (a, b)).2
            ⟨hMSP.isSyncpoint.adj_of_mem ((mem_startVerts X a).2 ⟨b, hab⟩) hbX,
              (G.mem_inTwinClass v₀ b).2 (hIn.predSet_eq b hbX v₀ hv₀)⟩
        have hne : X ≠ G.inEdgesOf (G.inTwinClass v₀) := by
          intro heq
          exact hBH.not_condA (heq ▸ hA')
        exact hMSP.maximal _ hYsp (Finset.ssubset_iff_subset_ne.2 ⟨hXsub, hne⟩)
      refine ⟨startVerts X,
        ⟨(G.mem_outTwinClasses _).2 ⟨⟨u₀, hPeq.symm⟩, hBH.two_le_startVerts⟩,
          Or.inr (by rw [hXeq]; exact hnotIn)⟩,
        hXeq⟩

end StDAG

end Papers.arxiv_2603_26538
