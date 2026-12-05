module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongtang Shi, "A cubic
   refinement of Jackson's Chvátal--Erdős condition for Hamilton cycles in digraphs",
   arXiv:2606.08401, https://arxiv.org/abs/2606.08401. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.SymmetricConnectivity
public import Papers.arxiv_2606_08401.Defs
public import TauCeti.Combinatorics.Network.Connectivity.Basic

import PaperLib.Combinatorics.Digraph.Domination
import PaperLib.Combinatorics.Digraph.QuasiKernel

/-!
# Path-Cover Contraction, Lemma 4.1, and Hamilton Cycle Lifting

This module formalizes the contraction construction from Section 4 of Ai and Shi
(`arXiv:2606.08401`):

- `exists_pathCoverOn_of_gallaiMilgram`: applying Gallai–Milgram to `D[S]` yields a vertex-disjoint
  directed path cover of `S` of size `q ≤ D.alphaTwo` (with `q = 0` when `S = ∅`).
- `isVertexStrong_contractDigraph` and `lemma_4_1_contraction_connectivity` (Lemma 4.1):
  contracting the paths of the cover into single vertices yields an auxiliary digraph $D^*$ with
  $k(D^*) \ge k(D) - |S|$.
- `hasDirectedHamiltonCycle_of_contractDigraph`: any directed Hamilton cycle in $D^*$ lifts to a
  directed Hamilton cycle in $D$ by expanding each contracted vertex $p_j$ back into $P_j$.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2606_08401

open Finset

section PathCover

private def IsListPathCover {W : Type*} (D : Digraph W) (Ps : Finset (List W)) : Prop :=
  (∀ L ∈ Ps, L ≠ [] ∧ L.Nodup ∧ L.IsChain D.Adj) ∧ ∀ v : W, ∃! L ∈ Ps, v ∈ L

private def IsListCrossCut {W : Type*} (Ps : Finset (List W)) (I : Finset W) : Prop :=
  (∀ L ∈ Ps, ∃! v ∈ I, v ∈ L) ∧ ∀ v ∈ I, ∃ L ∈ Ps, v ∈ L

private def listPathEnds {W : Type*} [DecidableEq W] (Ps : Finset (List W)) : Finset W :=
  Ps.biUnion fun L ↦ L.getLast?.toFinset

private def IsEndMinimalListCover {W : Type*} [DecidableEq W]
    (D : Digraph W) (Ps : Finset (List W)) : Prop :=
  IsListPathCover D Ps ∧ ∀ Q : Finset (List W), IsListPathCover D Q →
    ¬ listPathEnds Q ⊂ listPathEnds Ps

private lemma mem_listPathEnds {W : Type*} [DecidableEq W] {Ps : Finset (List W)} {v : W} :
    v ∈ listPathEnds Ps ↔ ∃ L ∈ Ps, L.getLast? = some v := by
  simp [listPathEnds]

private lemma IsListPathCover.eq_of_mem {W : Type*} {D : Digraph W} {Ps : Finset (List W)}
    (hP : IsListPathCover D Ps) {L₁ L₂ : List W} (h₁ : L₁ ∈ Ps) (h₂ : L₂ ∈ Ps)
    {v : W} (hv₁ : v ∈ L₁) (hv₂ : v ∈ L₂) : L₁ = L₂ :=
  ((hP.2 v).unique ⟨h₁, hv₁⟩ ⟨h₂, hv₂⟩)

private lemma IsListPathCover.getLast_mem {W : Type*} {D : Digraph W} {Ps : Finset (List W)}
    (hP : IsListPathCover D Ps) {L : List W} (hL : L ∈ Ps) {v : W} (hv : L.getLast? = some v) :
    v ∈ L := by
  have hne := (hP.1 L hL).1
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hv
  exact hv ▸ List.getLast_mem hne

private lemma IsListPathCover.isCrossCut_ends {W : Type*} [DecidableEq W] {D : Digraph W}
    {Ps : Finset (List W)} (hP : IsListPathCover D Ps) :
    IsListCrossCut Ps (listPathEnds Ps) := by
  refine ⟨fun L hL ↦ ?_, fun v hv ↦ ?_⟩
  · have hne := (hP.1 L hL).1
    refine ⟨L.getLast hne, ⟨mem_listPathEnds.mpr ⟨L, hL, List.getLast?_eq_some_getLast hne⟩,
      List.getLast_mem hne⟩, fun w ⟨hwE, hwL⟩ ↦ ?_⟩
    obtain ⟨L', hL', hlast'⟩ := mem_listPathEnds.mp hwE
    have heq : L' = L := hP.eq_of_mem hL' hL (hP.getLast_mem hL' hlast') hwL
    subst heq
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast'
    exact hlast'.symm
  · obtain ⟨L, hL, hlast⟩ := mem_listPathEnds.mp hv
    exact ⟨L, hL, hP.getLast_mem hL hlast⟩

private theorem card_eq_of_isPathCover_isCrossCut {W : Type*} {D : Digraph W}
    {Ps : Finset (List W)} {I : Finset W} (hPs : IsListPathCover D Ps)
    (hcross : IsListCrossCut Ps I) : Ps.card = I.card := by
  classical
  refine Finset.card_bij'
    (fun L hL ↦ (hcross.1 L hL).choose)
    (fun v hv ↦ (hPs.2 v).choose)
    (fun L hL ↦ (hcross.1 L hL).choose_spec.1.1)
    (fun v hv ↦ (hPs.2 v).choose_spec.1.1)
    (fun L hL ↦ ?_)
    (fun v hv ↦ ?_)
  · set v := (hcross.1 L hL).choose
    have hvL : v ∈ L := (hcross.1 L hL).choose_spec.1.2
    exact ((hPs.2 v).choose_spec.2 L ⟨hL, hvL⟩).symm
  · set L := (hPs.2 v).choose
    have hLPs : L ∈ Ps := (hPs.2 v).choose_spec.1.1
    have hvL : v ∈ L := (hPs.2 v).choose_spec.1.2
    exact ((hcross.1 L hLPs).choose_spec.2 v ⟨hv, hvL⟩).symm

private lemma isChain_map_induce_iff {W : Type*} {D : Digraph W} {S : Set W}
    {l : List S} :
    (l.map Subtype.val).IsChain D.Adj ↔ l.IsChain (D.induce S).Adj := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.map_cons, List.isChain_cons_cons, Digraph.induce_adj]
      exact and_congr_right fun _ ↦ ih

private lemma isListPathCover_extend_induce {W : Type*} [DecidableEq W] {D : Digraph W}
    {x₁ : W} {Q' : Finset (List {x : W // x ≠ x₁})}
    (hQ' : IsListPathCover (D.induce {x : W | x ≠ x₁}) Q')
    {q : List {x : W // x ≠ x₁}} (hq : q ∈ Q') {y : {x : W // x ≠ x₁}}
    (hlast : q.getLast? = some y) (hadj : D.Adj y.1 x₁) :
    ∃ Q : Finset (List W), IsListPathCover D Q ∧
      listPathEnds Q = insert x₁ (((listPathEnds Q').image Subtype.val).erase y.1) := by
  let extPath : List W := q.map Subtype.val ++ [x₁]
  let Q : Finset (List W) := insert extPath ((Q'.erase q).image (List.map Subtype.val))
  have hq_info := hQ'.1 q hq
  have hext_valid : extPath ≠ [] ∧ extPath.Nodup ∧ extPath.IsChain D.Adj := by
    refine ⟨by simp [extPath], ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hq_info.2.1.map Subtype.val_injective, List.nodup_singleton x₁, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb; subst hb
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp ha
      exact z.2 hab
    · refine (isChain_map_induce_iff.mpr hq_info.2.2).append (List.isChain_singleton x₁)
        fun a ha b hb ↦ ?_
      rw [List.getLast?_map, hlast, Option.map_some, Option.mem_some_iff] at ha
      rw [List.head?_cons, Option.mem_some_iff] at hb
      subst ha hb; exact hadj
  have hQcov : IsListPathCover D Q := by
    refine ⟨?_, fun v ↦ ?_⟩
    · intro L hL
      rcases Finset.mem_insert.mp hL with rfl | hL'
      · exact hext_valid
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hL'
        have hr_info := hQ'.1 r (Finset.mem_of_mem_erase hr)
        exact ⟨mt List.map_eq_nil_iff.mp hr_info.1, hr_info.2.1.map Subtype.val_injective,
          isChain_map_induce_iff.mpr hr_info.2.2⟩
    · by_cases hv : v = x₁
      · subst v
        refine ⟨extPath, ⟨Finset.mem_insert_self _ _,
          List.mem_append_right _ (List.mem_singleton_self x₁)⟩, fun L ⟨hLQ, hx₁L⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hLQ with rfl | hL'
        · rfl
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hL'
          obtain ⟨z, _, hz⟩ := List.mem_map.mp hx₁L
          exact (z.2 hz).elim
      · obtain ⟨r, ⟨hrQ', hvr⟩, hruniq⟩ := hQ'.2 ⟨v, hv⟩
        by_cases hrq : r = q
        · subst hrq
          refine ⟨extPath, ⟨Finset.mem_insert_self _ _,
            List.mem_append_left _ (List.mem_map.mpr ⟨⟨v, hv⟩, hvr, rfl⟩)⟩, fun L ⟨hLQ, hvL⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hLQ with rfl | hL'
          · rfl
          · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hL'
            obtain ⟨z, hzr', hz⟩ := List.mem_map.mp hvL
            have hz' : z = ⟨v, hv⟩ := Subtype.ext hz
            subst hz'
            exact ((Finset.mem_erase.mp hr').1
              (hruniq r' ⟨(Finset.mem_erase.mp hr').2, hzr'⟩)).elim
        · refine ⟨r.map Subtype.val, ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨r, Finset.mem_erase.mpr ⟨hrq, hrQ'⟩, rfl⟩),
            List.mem_map.mpr ⟨⟨v, hv⟩, hvr, rfl⟩⟩, fun L ⟨hLQ, hvL⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp hLQ with rfl | hL'
          · rcases List.mem_append.mp hvL with hvq | hvx
            · obtain ⟨z, hzq, hz⟩ := List.mem_map.mp hvq
              have hz' : z = ⟨v, hv⟩ := Subtype.ext hz
              subst hz'
              exact (hrq (hruniq q ⟨hq, hzq⟩).symm).elim
            · exact (hv (List.mem_singleton.mp hvx)).elim
          · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hL'
            obtain ⟨z, hzr', hz⟩ := List.mem_map.mp hvL
            have hz' : z = ⟨v, hv⟩ := Subtype.ext hz
            subst hz'
            exact congrArg (List.map Subtype.val)
              (hruniq r' ⟨(Finset.mem_erase.mp hr').2, hzr'⟩)
  refine ⟨Q, hQcov, ?_⟩
  ext w
  simp only [mem_listPathEnds, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Q]
  constructor
  · rintro ⟨L, rfl | ⟨r, ⟨hrq, hrQ'⟩, rfl⟩, hLlast⟩
    · simp only [extPath, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq] at hLlast
      exact .inl hLlast.symm
    · rw [List.getLast?_map] at hLlast
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hLlast
      refine .inr ⟨fun hzy ↦ hrq (hQ'.eq_of_mem hrQ' hq (hQ'.getLast_mem hrQ' hz)
        (Subtype.ext hzy ▸ hQ'.getLast_mem hq hlast)), z, ⟨r, hrQ', hz⟩, rfl⟩
  · rintro (rfl | ⟨hwy, z, ⟨r, hrQ', hz⟩, rfl⟩)
    · exact ⟨extPath, .inl rfl, by simp [extPath]⟩
    · have hrq : r ≠ q := fun h ↦ by
        subst h; rw [hlast, Option.some.injEq] at hz; exact hwy (congrArg Subtype.val hz.symm)
      exact ⟨r.map Subtype.val, .inr ⟨r, ⟨hrq, hrQ'⟩, rfl⟩, by rw [List.getLast?_map, hz]; rfl⟩

private lemma isListPathCover_add_singleton_induce {W : Type*} [DecidableEq W] {D : Digraph W}
    {x₁ : W} {Q' : Finset (List {x : W // x ≠ x₁})}
    (hQ' : IsListPathCover (D.induce {x : W | x ≠ x₁}) Q') :
    ∃ Q : Finset (List W), IsListPathCover D Q ∧
      listPathEnds Q = insert x₁ ((listPathEnds Q').image Subtype.val) := by
  let Q : Finset (List W) := insert [x₁] (Q'.image (List.map Subtype.val))
  have hQcov : IsListPathCover D Q := by
    refine ⟨?_, fun v ↦ ?_⟩
    · intro L hL
      rcases Finset.mem_insert.mp hL with rfl | hL'
      · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton x₁, List.isChain_singleton x₁⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hL'
        have hr_info := hQ'.1 r hr
        exact ⟨mt List.map_eq_nil_iff.mp hr_info.1, hr_info.2.1.map Subtype.val_injective,
          isChain_map_induce_iff.mpr hr_info.2.2⟩
    · by_cases hv : v = x₁
      · subst v
        refine ⟨[x₁], ⟨Finset.mem_insert_self _ _, List.mem_singleton_self x₁⟩,
          fun L ⟨hLQ, hx₁L⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hLQ with rfl | hL'
        · rfl
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hL'
          obtain ⟨z, _, hz⟩ := List.mem_map.mp hx₁L
          exact (z.2 hz).elim
      · obtain ⟨r, ⟨hrQ', hvr⟩, hruniq⟩ := hQ'.2 ⟨v, hv⟩
        refine ⟨r.map Subtype.val, ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hrQ'),
          List.mem_map.mpr ⟨⟨v, hv⟩, hvr, rfl⟩⟩, fun L ⟨hLQ, hvL⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hLQ with rfl | hL'
        · exact (hv (List.mem_singleton.mp hvL)).elim
        · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hL'
          obtain ⟨z, hzr', hz⟩ := List.mem_map.mp hvL
          have hz' : z = ⟨v, hv⟩ := Subtype.ext hz
          subst hz'
          exact congrArg (List.map Subtype.val) (hruniq r' ⟨hr', hzr'⟩)
  refine ⟨Q, hQcov, ?_⟩
  ext w
  simp only [mem_listPathEnds, Finset.mem_insert, Finset.mem_image, Q]
  constructor
  · rintro ⟨L, rfl | ⟨r, hr, rfl⟩, hLlast⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hLlast
      exact .inl hLlast.symm
    · rw [List.getLast?_map] at hLlast
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hLlast
      exact .inr ⟨z, ⟨r, hr, hz⟩, rfl⟩
  · rintro (rfl | ⟨z, ⟨r, hr, hz⟩, rfl⟩)
    · exact ⟨[w], .inl rfl, rfl⟩
    · exact ⟨r.map Subtype.val, .inr ⟨r, hr, rfl⟩, by rw [List.getLast?_map, hz]; rfl⟩

private lemma exists_indep_crossCut_of_isEndMinimal_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      {D : Digraph W}, D.IsLoopless → {Ps : Finset (List W)} →
      Fintype.card W = n → IsEndMinimalListCover D Ps →
      ∃ I : Finset W, IsListCrossCut Ps I ∧ D.IsIndepSet (I : Set W) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ D hloop Ps hcard hP
    by_cases hind : D.IsIndepSet (listPathEnds Ps : Set W)
    · exact ⟨listPathEnds Ps, hP.1.isCrossCut_ends, hind⟩
    · rw [Digraph.isIndepSet_iff] at hind
      push Not at hind
      obtain ⟨x₂, hx₂E, x₁, hx₁E, hadj⟩ := hind
      obtain ⟨L₂, hL₂, hL₂last⟩ := mem_listPathEnds.mp (Finset.mem_coe.mp hx₂E)
      obtain ⟨L₁, hL₁, hL₁last⟩ := mem_listPathEnds.mp (Finset.mem_coe.mp hx₁E)
      have hx_ne : x₂ ≠ x₁ := fun h ↦ hloop x₁ (h ▸ hadj)
      have hL_ne : L₂ ≠ L₁ := fun h ↦ by
        subst h; rw [hL₁last, Option.some.injEq] at hL₂last; exact hx_ne hL₂last.symm
      have hL₁_info := hP.1.1 L₁ hL₁
      have hL₂_info := hP.1.1 L₂ hL₂
      have hL₁_decomp : L₁.dropLast ++ [x₁] = L₁ := by
        have hlast : L₁.getLast hL₁_info.1 = x₁ := by
          rw [List.getLast?_eq_some_getLast hL₁_info.1, Option.some.injEq] at hL₁last
          exact hL₁last
        simpa [hlast] using List.dropLast_append_getLast hL₁_info.1
      by_cases hdrop_nil : L₁.dropLast = []
      · have hL₁_eq : L₁ = [x₁] := by simpa [hdrop_nil] using hL₁_decomp.symm
        let L₂' : List W := L₂ ++ [x₁]
        let Q : Finset (List W) := insert L₂' ((Ps.erase L₁).erase L₂)
        have hQcov : IsListPathCover D Q := by
          refine ⟨?_, fun v ↦ ?_⟩
          · intro L hL
            rcases Finset.mem_insert.mp hL with rfl | hL'
            · refine ⟨by simp [L₂'], ?_, ?_⟩
              · rw [List.nodup_append]
                refine ⟨hL₂_info.2.1, List.nodup_singleton x₁, fun a ha b hb hab ↦ ?_⟩
                rw [List.mem_singleton] at hb; subst hb; subst hab
                exact hL_ne (hP.1.eq_of_mem hL₂ hL₁ ha (hP.1.getLast_mem hL₁ hL₁last))
              · refine hL₂_info.2.2.append (List.isChain_singleton x₁) fun a ha b hb ↦ ?_
                rw [hL₂last, Option.mem_some_iff] at ha
                rw [List.head?_cons, Option.mem_some_iff] at hb
                subst ha hb; exact hadj
            · exact hP.1.1 L (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hL'))
          · by_cases hv : v = x₁
            · subst v
              refine ⟨L₂', ⟨Finset.mem_insert_self _ _,
                List.mem_append_right _ (List.mem_singleton_self x₁)⟩, fun L ⟨hLQ, hvL⟩ ↦ ?_⟩
              rcases Finset.mem_insert.mp hLQ with rfl | hL'
              · rfl
              · have hLPs := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hL')
                have hne1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hL')).1
                exact (hne1 (hP.1.eq_of_mem hLPs hL₁ hvL (hP.1.getLast_mem hL₁ hL₁last))).elim
            · obtain ⟨L, ⟨hLPs, hvL⟩, hLuniq⟩ := hP.1.2 v
              by_cases hL_eq₂ : L = L₂
              · subst hL_eq₂
                refine ⟨L₂', ⟨Finset.mem_insert_self _ _, List.mem_append_left _ hvL⟩,
                  fun M ⟨hMQ, hvM⟩ ↦ ?_⟩
                rcases Finset.mem_insert.mp hMQ with rfl | hM'
                · rfl
                · have hMPs := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hM')
                  exact ((Finset.mem_erase.mp hM').1 (hLuniq M ⟨hMPs, hvM⟩)).elim
              · have hL_ne₁ : L ≠ L₁ := fun h ↦ by
                  subst h; rw [hL₁_eq, List.mem_singleton] at hvL; exact hv hvL
                refine ⟨L, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hL_eq₂,
                  Finset.mem_erase.mpr ⟨hL_ne₁, hLPs⟩⟩), hvL⟩, fun M ⟨hMQ, hvM⟩ ↦ ?_⟩
                rcases Finset.mem_insert.mp hMQ with rfl | hM'
                · rcases List.mem_append.mp hvM with hv2 | hvx
                  · exact (hL_eq₂ (hLuniq L₂ ⟨hL₂, hv2⟩).symm).elim
                  · exact (hv (List.mem_singleton.mp hvx)).elim
                · exact hLuniq M ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hM'), hvM⟩
        have hQends : listPathEnds Q ⊆ (listPathEnds Ps).erase x₂ := by
          intro w hw
          obtain ⟨L, hLQ, hLlast⟩ := mem_listPathEnds.mp hw
          rcases Finset.mem_insert.mp hLQ with rfl | hL'
          · simp only [L₂', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq] at hLlast
            subst hLlast
            exact Finset.mem_erase.mpr ⟨hx_ne.symm, Finset.mem_coe.mp hx₁E⟩
          · have hLPs := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hL')
            have hne2 := (Finset.mem_erase.mp hL').1
            refine Finset.mem_erase.mpr ⟨fun hwx ↦ hne2 ?_,
              mem_listPathEnds.mpr ⟨L, hLPs, hLlast⟩⟩
            subst hwx
            exact hP.1.eq_of_mem hLPs hL₂ (hP.1.getLast_mem hLPs hLlast)
              (hP.1.getLast_mem hL₂ hL₂last)
        exact (hP.2 Q hQcov (Finset.ssubset_of_subset_of_ssubset hQends
          (Finset.erase_ssubset (Finset.mem_coe.mp hx₂E)))).elim
      · let W' := {x : W // x ≠ x₁}
        let D' : Digraph W' := D.induce {x : W | x ≠ x₁}
        let L₁' := L₁.dropLast
        have hL₁'_ne : L₁' ≠ [] := hdrop_nil
        let v : W := L₁'.getLast hL₁'_ne
        have hv_mem_L₁' : v ∈ L₁' := List.getLast_mem hL₁'_ne
        have hv_mem_L₁ : v ∈ L₁ := hL₁_decomp ▸ List.mem_append_left _ hv_mem_L₁'
        have hv_ne : v ≠ x₁ := by
          intro hvx
          have hnd : (L₁' ++ [x₁]).Nodup := hL₁_decomp.symm ▸ hL₁_info.2.1
          rw [List.nodup_append] at hnd
          exact hnd.2.2 v hv_mem_L₁' x₁ (List.mem_singleton_self x₁) hvx
        have hv_adj : D.Adj v x₁ := by
          have hch : (L₁' ++ [x₁]).IsChain D.Adj := hL₁_decomp.symm ▸ hL₁_info.2.2
          rw [List.isChain_append] at hch
          exact hch.2.2 v (by rw [List.getLast?_eq_some_getLast hL₁'_ne]; rfl) x₁ rfl
        have hdrop_ne : ∀ z ∈ L₁', z ≠ x₁ := fun z hz hzx ↦ by
          have hnd : (L₁' ++ [x₁]).Nodup := hL₁_decomp.symm ▸ hL₁_info.2.1
          rw [List.nodup_append] at hnd
          exact hnd.2.2 z hz x₁ (List.mem_singleton_self x₁) hzx
        have hother_ne : ∀ L ∈ Ps, L ≠ L₁ → ∀ z ∈ L, z ≠ x₁ := fun L hL hne z hz hzx ↦
          hne (hP.1.eq_of_mem hL hL₁ (hzx ▸ hz) (hP.1.getLast_mem hL₁ hL₁last))
        let lift (L : List W) : List W' :=
          if hL : L ∈ Ps then
            if h1 : L = L₁ then L₁'.pmap Subtype.mk hdrop_ne
            else L.pmap Subtype.mk (hother_ne L hL h1)
          else []
        have hlift_map : ∀ {L : List W}, L ∈ Ps →
            (lift L).map Subtype.val = if L = L₁ then L₁' else L := fun {L} hL ↦ by
          simp only [lift, hL, ↓reduceDIte]
          split_ifs <;> simp [List.map_pmap]
        have hlift_mem : ∀ {L : List W}, L ∈ Ps → ∀ {x : W'},
            x ∈ lift L ↔ x.1 ∈ L := fun {L} hL {x} ↦ by
          have hmap := hlift_map hL
          constructor
          · intro hx
            have hx' : x.1 ∈ (if L = L₁ then L₁' else L) :=
              hmap ▸ List.mem_map_of_mem hx
            split_ifs at hx' with h1
            · subst h1; exact hL₁_decomp ▸ List.mem_append_left _ hx'
            · exact hx'
          · intro hx
            have hx' : x.1 ∈ (lift L).map Subtype.val := by
              rw [hmap]; split_ifs with h1
              · subst h1
                rcases List.mem_append.mp (hL₁_decomp.symm ▸ hx) with h | h
                · exact h
                · exact (x.2 (List.mem_singleton.mp h)).elim
              · exact hx
            obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx'
            exact Subtype.ext hyx ▸ hy
        let Ps' : Finset (List W') := Ps.image lift
        have hPs'cov : IsListPathCover D' Ps' := by
          refine ⟨fun r hr ↦ ?_, fun x ↦ ?_⟩
          · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hr
            have hL_info := hP.1.1 L hL
            have hmap := hlift_map hL
            refine ⟨?_, ?_, ?_⟩
            · intro hnil
              have := congrArg (List.map Subtype.val) hnil
              rw [hmap, List.map_nil] at this
              split_ifs at this with h1
              · exact hL₁'_ne this
              · exact hL_info.1 this
            · refine List.Nodup.of_map Subtype.val ?_
              rw [hmap]; split_ifs with h1
              · subst h1
                exact (hL₁_decomp.symm ▸ hL₁_info.2.1).of_append_left
              · exact hL_info.2.1
            · have hch : ((lift L).map Subtype.val).IsChain D.Adj := by
                rw [hmap]; split_ifs with h1
                · subst h1
                  exact (List.isChain_append.mp (hL₁_decomp.symm ▸ hL₁_info.2.2)).1
                · exact hL_info.2.2
              exact isChain_map_induce_iff.mp hch
          · obtain ⟨L, ⟨hLPs, hxL⟩, hLuniq⟩ := hP.1.2 x.1
            refine ⟨lift L, ⟨Finset.mem_image_of_mem lift hLPs, (hlift_mem hLPs).mpr hxL⟩,
              fun r ⟨hrPs', hxr⟩ ↦ ?_⟩
            obtain ⟨M, hMPs, rfl⟩ := Finset.mem_image.mp hrPs'
            exact congrArg lift (hLuniq M ⟨hMPs, (hlift_mem hMPs).mp hxr⟩)
        have hv_not_ends : v ∉ (listPathEnds Ps).erase x₁ := fun hvE ↦ by
          obtain ⟨hvx₁, hvmem⟩ := Finset.mem_erase.mp hvE
          obtain ⟨L, hL, hLlast⟩ := mem_listPathEnds.mp hvmem
          have heq : L = L₁ := hP.1.eq_of_mem hL hL₁ (hP.1.getLast_mem hL hLlast) hv_mem_L₁
          subst heq
          rw [hL₁last, Option.some.injEq] at hLlast
          exact hvx₁ hLlast.symm
        have hendsPs'_eq : (listPathEnds Ps').image Subtype.val =
            insert v ((listPathEnds Ps).erase x₁) := by
          ext w
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase, mem_listPathEnds, Ps']
          constructor
          · rintro ⟨z, ⟨r, ⟨L, hL, rfl⟩, hrlast⟩, rfl⟩
            have hmlast : ((lift L).map Subtype.val).getLast? = some z.1 := by
              rw [List.getLast?_map, hrlast]; rfl
            rw [hlift_map hL] at hmlast
            split_ifs at hmlast with h1
            · rw [List.getLast?_eq_some_getLast hL₁'_ne, Option.some.injEq] at hmlast
              exact .inl hmlast.symm
            · exact .inr ⟨z.2, L, hL, hmlast⟩
          · rintro (rfl | ⟨hwne, L, hL, hLlast⟩)
            · refine ⟨⟨v, hv_ne⟩, ⟨lift L₁, ⟨L₁, hL₁, rfl⟩, ?_⟩, rfl⟩
              have hmlast : ((lift L₁).map Subtype.val).getLast? = some v := by
                rw [hlift_map hL₁]; simp [List.getLast?_eq_some_getLast hL₁'_ne, v]
              rw [List.getLast?_map] at hmlast
              obtain ⟨z, hz, hzv⟩ := Option.map_eq_some_iff.mp hmlast
              have hzeq : z = ⟨v, hv_ne⟩ := Subtype.ext hzv
              exact hzeq ▸ hz
            · have hLne : L ≠ L₁ := fun h ↦ by
                subst h; rw [hL₁last, Option.some.injEq] at hLlast; exact hwne hLlast.symm
              refine ⟨⟨w, hwne⟩, ⟨lift L, ⟨L, hL, rfl⟩, ?_⟩, rfl⟩
              have hmlast : ((lift L).map Subtype.val).getLast? = some w := by
                rw [hlift_map hL]; simp [hLne, hLlast]
              rw [List.getLast?_map] at hmlast
              obtain ⟨z, hz, hzw⟩ := Option.map_eq_some_iff.mp hmlast
              have hzeq : z = ⟨w, hwne⟩ := Subtype.ext hzw
              exact hzeq ▸ hz
        have hPs'_endMin : IsEndMinimalListCover D' Ps' := by
          refine ⟨hPs'cov, fun Q' hQ' hsub ↦ ?_⟩
          let EndsQ'V := (listPathEnds Q').image Subtype.val
          have hsubV : EndsQ'V ⊆ insert v ((listPathEnds Ps).erase x₁) := by
            rw [← hendsPs'_eq]; exact Finset.image_subset_image hsub.subset
          by_cases hv_mem : v ∈ EndsQ'V
          · obtain ⟨y, hy, hyval⟩ := Finset.mem_image.mp hv_mem
            obtain ⟨q, hqQ', hqlast⟩ := mem_listPathEnds.mp hy
            obtain ⟨Q, hQcov, hQends⟩ :=
              isListPathCover_extend_induce hQ' hqQ' hqlast (hyval.symm ▸ hv_adj)
            have hQ_sub : listPathEnds Q ⊆ listPathEnds Ps := by
              rw [hQends]; intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_coe.mp hx₁E
              · obtain ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp hw'
                rcases Finset.mem_insert.mp (hsubV hw_mem) with h | h
                · exact (hw_ne (h.trans hyval.symm)).elim
                · exact (Finset.mem_erase.mp h).2
            have hQ_card : (listPathEnds Q).card < (listPathEnds Ps).card := by
              have hlt := Finset.card_lt_card hsub
              rw [← Finset.card_image_of_injective _ Subtype.val_injective,
                ← Finset.card_image_of_injective _ Subtype.val_injective, hendsPs'_eq,
                Finset.card_insert_of_notMem hv_not_ends,
                Finset.card_erase_add_one (Finset.mem_coe.mp hx₁E)] at hlt
              refine lt_of_le_of_lt ?_ hlt
              calc (listPathEnds Q).card
                  ≤ (EndsQ'V.erase y.1).card + 1 := by
                    rw [hQends]; exact Finset.card_insert_le _ _
                _ = EndsQ'V.card := Finset.card_erase_add_one (Finset.mem_image_of_mem _ hy)
            exact hP.2 Q hQcov (Finset.ssubset_iff_subset_ne.mpr
              ⟨hQ_sub, fun heq ↦ Nat.ne_of_lt hQ_card (congrArg Finset.card heq)⟩)
          · have hsub_er : EndsQ'V ⊆ (listPathEnds Ps).erase x₁ := fun w hw ↦
              (Finset.mem_insert.mp (hsubV hw)).resolve_left (fun heq ↦ hv_mem (heq ▸ hw))
            have finish : ∀ {Q : Finset (List W)}, IsListPathCover D Q →
                listPathEnds Q ⊆ insert x₁ (EndsQ'V.erase x₂) → False :=
              fun hQ hQsub ↦ hP.2 _ hQ (Finset.ssubset_of_subset_of_ssubset (fun w hw ↦
                (Finset.mem_insert.mp (hQsub hw)).elim
                  (fun h ↦ h ▸ Finset.mem_erase.mpr ⟨hx_ne.symm, Finset.mem_coe.mp hx₁E⟩)
                  (fun h ↦ let ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp h
                    Finset.mem_erase.mpr ⟨hw_ne, (Finset.mem_erase.mp (hsub_er hw_mem)).2⟩))
                (Finset.erase_ssubset (Finset.mem_coe.mp hx₂E)))
            by_cases hx₂_mem : x₂ ∈ EndsQ'V
            · obtain ⟨y, hy, hyval⟩ := Finset.mem_image.mp hx₂_mem
              obtain ⟨q, hqQ', hqlast⟩ := mem_listPathEnds.mp hy
              obtain ⟨Q, hQcov, hQends⟩ :=
                isListPathCover_extend_induce hQ' hqQ' hqlast (hyval.symm ▸ hadj)
              exact finish hQcov (by rw [hQends, hyval])
            · obtain ⟨Q, hQcov, hQends⟩ := isListPathCover_add_singleton_induce hQ'
              exact finish hQcov fun w hw ↦ by
                rw [hQends, Finset.mem_insert] at hw
                rcases hw with rfl | hw'
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨fun h ↦ hx₂_mem (h ▸ hw'), hw'⟩)
        have hlt_card : Fintype.card W' < n :=
          hcard ▸ Fintype.card_subtype_lt (p := fun x ↦ x ≠ x₁) (not_not.mpr rfl)
        obtain ⟨I', hI'cross, hI'ind⟩ := ih _ hlt_card (hloop.induce _) rfl hPs'_endMin
        refine ⟨I'.image Subtype.val, ⟨fun L hL ↦ ?_, fun w hw ↦ ?_⟩, ?_⟩
        · obtain ⟨u', ⟨hu'I', hu'L⟩, huniq⟩ :=
            hI'cross.1 (lift L) (Finset.mem_image_of_mem lift hL)
          exact ⟨u'.1, ⟨Finset.mem_image_of_mem Subtype.val hu'I', (hlift_mem hL).mp hu'L⟩,
            fun w ⟨hwI, hwL⟩ ↦ let ⟨w', hw'I', hw'⟩ := Finset.mem_image.mp hwI
              hw' ▸ congrArg Subtype.val (huniq w' ⟨hw'I', (hlift_mem hL).mpr (hw' ▸ hwL)⟩)⟩
        · obtain ⟨w', hw'I', rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨r, hrPs', hw'r⟩ := hI'cross.2 w' hw'I'
          obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hrPs'
          exact ⟨L, hL, (hlift_mem hL).mp hw'r⟩
        · rw [Finset.coe_image]
          exact Digraph.IsIndepSet.induce_iff.mp hI'ind

private theorem gallai_milgram_digraph {W : Type*} [Finite W]
    (D : Digraph W) (hloop : D.IsLoopless) :
    ∃ (Ps : Finset (List W)) (I : Finset W),
      IsListPathCover D Ps ∧ IsListCrossCut Ps I ∧ D.IsIndepSet (I : Set W) := by
  classical
  have := Fintype.ofFinite W
  have hsing : IsListPathCover D (Finset.univ.image fun v : W ↦ [v]) := by
    refine ⟨fun L hL ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hL
      exact ⟨List.cons_ne_nil _ _, List.nodup_singleton w, List.isChain_singleton w⟩
    · refine ⟨[v], ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), List.mem_singleton_self v⟩,
        fun L ⟨hL, hvL⟩ ↦ ?_⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hL
      rw [List.mem_singleton] at hvL; subst hvL; rfl
  have hex : ∃ k : ℕ, ∃ Ps : Finset (List W), IsListPathCover D Ps ∧ Ps.card = k :=
    ⟨_, _, hsing, rfl⟩
  obtain ⟨Ps, hPs, hPscard⟩ := Nat.find_spec hex
  have hmin : IsEndMinimalListCover D Ps := by
    refine ⟨hPs, fun Q hQ hsub ↦ ?_⟩
    have hlt := Finset.card_lt_card hsub
    rw [← card_eq_of_isPathCover_isCrossCut hQ hQ.isCrossCut_ends,
      ← card_eq_of_isPathCover_isCrossCut hPs hPs.isCrossCut_ends] at hlt
    have hle : Ps.card ≤ Q.card := hPscard ▸ Nat.find_min' hex ⟨Q, hQ, rfl⟩
    omega
  obtain ⟨I, hcross, hind⟩ :=
    exists_indep_crossCut_of_isEndMinimal_aux (Fintype.card W) hloop rfl hmin
  exact ⟨Ps, I, hPs, hcross, hind⟩

/-- Applying the Gallai–Milgram theorem to `D[S]` produces a vertex-disjoint directed path cover
of `S` of size `q ≤ D.alphaTwo` (with `q = 0` when `S = ∅`), together with its start and end
vertices `s` and `r`. -/
theorem exists_pathCoverOn_of_gallaiMilgram {V : Type*} [Finite V]
    (D : Digraph V) (hloop : D.IsLoopless) (S : Finset V) :
    ∃ (q : ℕ) (P : Fin q → List V) (s r : Fin q → V),
      q ≤ D.alphaTwo ∧ (S = ∅ → q = 0) ∧ PathCoverOn D S q P ∧
      ∀ j : Fin q, (P j).head? = some (s j) ∧ (P j).getLast? = some (r j) := by
  classical
  let DS := D.induce (S : Set V)
  have hDSloop : DS.IsLoopless := hloop.induce (S : Set V)
  obtain ⟨Ps, I, hPs, hcross, hI⟩ := gallai_milgram_digraph DS hDSloop
  have hcard_eq : Ps.card = I.card := card_eq_of_isPathCover_isCrossCut hPs hcross
  have hI_le_indep : I.card ≤ DS.indepNum := by
    rw [Digraph.indepNum_def]
    exact hI.toSimpleGraphInclusive.card_le_indepNum
  have hq_le : Ps.card ≤ D.alphaTwo := by
    calc Ps.card = I.card := hcard_eq
      _ ≤ DS.indepNum := hI_le_indep
      _ ≤ DS.alphaTwo := Digraph.indepNum_le_alphaTwo DS
      _ ≤ D.alphaTwo := Digraph.alphaTwo_induce_le D (S : Set V)
  have hS_empty : S = ∅ → Ps.card = 0 := by
    intro hS
    rw [hcard_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x _
    exact Finset.notMem_empty x.1 (hS ▸ x.2)
  let e : Fin Ps.card ≃ Ps := Ps.equivFin.symm
  let P : Fin Ps.card → List V := fun j ↦ (e j).1.map Subtype.val
  have hP_ne : ∀ j : Fin Ps.card, P j ≠ [] := fun j h ↦
    (hPs.1 (e j).1 (e j).2).1 (List.map_eq_nil_iff.mp h)
  have hcov : PathCoverOn D S Ps.card P := by
    rw [pathCoverOn_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      have hL : DS.IsDirectedPath (e j).1 := by
        rw [Digraph.isDirectedPath_iff]
        exact hPs.1 (e j).1 (e j).2
      exact hL.map_subtypeVal
    · intro j v hv
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
      exact x.2
    · intro i j hij v hvi hvj
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hvi
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hvj
      have hxy' : x = y := Subtype.ext hxy.symm
      subst hxy'
      have huniq := hPs.2 x
      have hi_eq : (e i).1 = huniq.choose := huniq.choose_spec.2 (e i).1 ⟨(e i).2, hx⟩
      have hj_eq : (e j).1 = huniq.choose := huniq.choose_spec.2 (e j).1 ⟨(e j).2, hy⟩
      have heq : e i = e j := Subtype.ext (hi_eq.trans hj_eq.symm)
      exact hij (e.injective heq)
    · intro v hv
      obtain ⟨L, ⟨hLPs, hvL⟩, _⟩ := hPs.2 ⟨v, hv⟩
      refine ⟨e.symm ⟨L, hLPs⟩, ?_⟩
      simp only [P, Equiv.apply_symm_apply]
      exact List.mem_map.mpr ⟨⟨v, hv⟩, hvL, rfl⟩
  let s : Fin Ps.card → V := fun j ↦ (P j).head (hP_ne j)
  let r : Fin Ps.card → V := fun j ↦ (P j).getLast (hP_ne j)
  refine ⟨Ps.card, P, s, r, hq_le, hS_empty, hcov, fun j ↦ ?_⟩
  exact ⟨List.head?_eq_some_head (hP_ne j), List.getLast?_eq_some_getLast (hP_ne j)⟩

end PathCover

section ContractionConnectivity

private theorem isChain_pmap_append_single {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {s r : Fin q → V} {y : ContractVertex V S q} {yHat : V}
    (hy_end : ∀ (w : V) (hw : w ∉ S), w ≠ yHat → D.Adj w yHat →
      (contractDigraph D S s r).Adj (Sum.inl ⟨w, hw⟩) y) :
    ∀ (l : List V), l ≠ [] → ∀ (hl_S : ∀ w ∈ l, w ∉ S),
      (l ++ [yHat]).IsChain D.Adj → (l ++ [yHat]).Nodup →
      (l.pmap (fun w hw ↦ (Sum.inl ⟨w, hw⟩ : ContractVertex V S q)) hl_S ++ [y]).IsChain
        (contractDigraph D S s r).Adj
  | [], hl_ne, _, _, _ => (hl_ne rfl).elim
  | [u], _, hl_S, hch, hnd => by
    simp only [List.pmap, List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hch ⊢
    have hu_ne : u ≠ yHat := by simpa using (List.nodup_cons.mp hnd).1
    exact hy_end u (hl_S u (by simp)) hu_ne hch
  | u₁ :: u₂ :: rest, _, hl_S, hch, hnd => by
    have hch_step : D.Adj u₁ u₂ := by
      simp only [List.cons_append, List.isChain_cons_cons] at hch
      exact hch.1
    have hch_tail : ((u₂ :: rest) ++ [yHat]).IsChain D.Adj := by
      simp only [List.cons_append, List.isChain_cons_cons] at hch
      exact hch.2
    have hnd_cons := List.nodup_cons.mp hnd
    have hu_ne : u₁ ≠ u₂ := fun heq ↦ hnd_cons.1 (by simp [heq])
    have hnd_tail : ((u₂ :: rest) ++ [yHat]).Nodup := hnd_cons.2
    have hih := isChain_pmap_append_single hy_end (u₂ :: rest) (List.cons_ne_nil _ _)
      (fun w hw ↦ hl_S w (List.mem_cons_of_mem _ hw)) hch_tail hnd_tail
    simp only [List.pmap, List.cons_append, List.isChain_cons_cons]
    refine ⟨?_, hih⟩
    rw [contractDigraph_adj_inl_inl]
    exact ⟨fun h ↦ hu_ne (congrArg Subtype.val h), hch_step⟩

private theorem isChain_lifted_path {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {s r : Fin q → V} {x y : ContractVertex V S q} {xHat yHat : V}
    (hx_end : ∀ (w : V) (hw : w ∉ S), w ≠ xHat → D.Adj xHat w →
      (contractDigraph D S s r).Adj x (Sum.inl ⟨w, hw⟩))
    (hy_end : ∀ (w : V) (hw : w ∉ S), w ≠ yHat → D.Adj w yHat →
      (contractDigraph D S s r).Adj (Sum.inl ⟨w, hw⟩) y)
    (hxy_adj : D.Adj xHat yHat → (contractDigraph D S s r).Adj x y)
    {mid : List V} (hmid_S : ∀ w ∈ mid, w ∉ S)
    (hch : (xHat :: (mid ++ [yHat])).IsChain D.Adj)
    (hnd : (xHat :: (mid ++ [yHat])).Nodup) :
    (x :: (mid.pmap (fun w hw ↦ (Sum.inl ⟨w, hw⟩ : ContractVertex V S q)) hmid_S ++ [y])).IsChain
      (contractDigraph D S s r).Adj := by
  cases mid with
  | nil =>
    simp only [List.nil_append, List.pmap, List.isChain_cons_cons, List.isChain_singleton,
      and_true] at hch ⊢
    exact hxy_adj hch
  | cons w rest =>
    have hch_first : D.Adj xHat w := by
      simp only [List.cons_append, List.isChain_cons_cons] at hch
      exact hch.1
    have hch_rest : ((w :: rest) ++ [yHat]).IsChain D.Adj := by
      simp only [List.cons_append, List.isChain_cons_cons] at hch
      exact hch.2
    have hnd_cons := List.nodup_cons.mp hnd
    have hw_ne : w ≠ xHat := fun heq ↦ hnd_cons.1 (by simp [heq])
    have hnd_rest : ((w :: rest) ++ [yHat]).Nodup := hnd_cons.2
    have htail := isChain_pmap_append_single hy_end (w :: rest) (List.cons_ne_nil _ _)
      hmid_S hch_rest hnd_rest
    simp only [List.pmap, List.cons_append, List.isChain_cons_cons]
    exact ⟨hx_end w (hmid_S w (by simp)) hw_ne hch_first, htail⟩

private theorem path_decomp_of_ne {V : Type*} {Q : List V} {u v : V}
    (hu : Q.head? = some u) (hv : Q.getLast? = some v) (huv : u ≠ v) :
    Q = u :: (Digraph.pathInterior Q ++ [v]) := by
  cases Q with
  | nil => simp at hu
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have ht_ne : t ≠ [] := by
      rintro rfl
      simp only [List.getLast?_singleton, Option.some.injEq] at hv
      exact huv hv
    have hlast : t.getLast ht_ne = v := by
      have h1 : (a :: t).getLast? = some (t.getLast ht_ne) := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t), List.getLast_cons ht_ne]
      exact Option.some.inj (h1.symm.trans hv)
    rw [Digraph.pathInterior_def, List.tail_cons, ← hlast, List.dropLast_append_getLast ht_ne]

/-- Vertex-strong connectivity preservation under path-cover contraction: if `D` is
`K`-vertex-strong, then `contractDigraph D S s r` is `(K - S.card)`-vertex-strong. -/
theorem isVertexStrong_contractDigraph {V : Type*} [Finite V]
    {D : Digraph V} {S : Finset V} {q : ℕ} {P : Fin q → List V} {s r : Fin q → V}
    (hcov : PathCoverOn D S q P)
    (hend : ∀ j : Fin q, (P j).head? = some (s j) ∧ (P j).getLast? = some (r j))
    {K : ℕ} (hD : TauCeti.IsVertexStrong D.AdjHom K) :
    TauCeti.IsVertexStrong (contractDigraph D S s r).AdjHom (K - S.card) := by
  classical
  have := Fintype.ofFinite V
  have hs_mem : ∀ j : Fin q, s j ∈ P j := fun j ↦ List.mem_of_head? (hend j).1
  have hr_mem : ∀ j : Fin q, r j ∈ P j := fun j ↦ List.mem_of_getLast? (hend j).2
  have hs_S : ∀ j : Fin q, s j ∈ S := fun j ↦ hcov.mem_of_mem (hs_mem j)
  have hr_S : ∀ j : Fin q, r j ∈ S := fun j ↦ hcov.mem_of_mem (hr_mem j)
  rw [Digraph.isVertexStrong_iff_directedPath] at hD ⊢
  have hK_lt_V : K < Fintype.card V := by
    have h1 := hD.1
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt, card_contractVertex]
    by_cases hSV : S.card < Fintype.card V
    · omega
    · have hS_eq : S.card = Fintype.card V := le_antisymm (Finset.card_le_univ S) (not_lt.mp hSV)
      have hV_pos : 0 < Fintype.card V := by omega
      have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_eq ▸ hV_pos)
      obtain ⟨v, hv⟩ := hS_ne
      obtain ⟨j, _⟩ := hcov.exists_mem hv
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (fun hq ↦ Fin.elim0 (hq ▸ j))
      omega
  · intro X hX x hxX y hyX
    by_cases hxy : x = y
    · subst hxy
      refine ⟨[x], ?_, ?_⟩
      · rw [Digraph.isDirectedPathFromTo_iff]
        exact ⟨Digraph.isDirectedPath_singleton _ x, rfl, rfl⟩
      · simp [hxX]
    · let xHat : V := match x with | Sum.inl u => u.1 | Sum.inr i => r i
      let yHat : V := match y with | Sum.inl v => v.1 | Sum.inr j => s j
      have hxy_hat : xHat ≠ yHat := by
        cases x with
        | inl u =>
          cases y with
          | inl v =>
            intro h; simp only [xHat, yHat] at h
            exact hxy (congrArg Sum.inl (Subtype.ext h))
          | inr j =>
            intro h; simp only [xHat, yHat] at h
            exact u.2 (h ▸ hs_S j)
        | inr i =>
          cases y with
          | inl v =>
            intro h; simp only [xHat, yHat] at h
            exact v.2 (h ▸ hr_S i)
          | inr j =>
            intro h; simp only [xHat, yHat] at h
            have hij : i ≠ j := fun h' ↦ hxy (congrArg Sum.inr h')
            exact hcov.disjoint hij (hr_mem i) (h ▸ hs_mem j)
      let Xout : Finset V :=
        (Finset.univ.filter fun u : {v : V // v ∉ S} ↦ (Sum.inl u : ContractVertex V S q) ∈ X).map
          ⟨Subtype.val, Subtype.val_injective⟩
      have hXout_mem : ∀ v : V, v ∈ Xout ↔ ∃ h : v ∉ S, Sum.inl ⟨v, h⟩ ∈ X := by
        intro v
        simp only [Xout, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨w, hw⟩, hmem, rfl⟩; exact ⟨hw, hmem⟩
        · rintro ⟨hv, hmem⟩; exact ⟨⟨v, hv⟩, hmem, rfl⟩
      have hXout_card : Xout.card ≤ X.card := by
        rw [Finset.card_map]
        calc (Finset.univ.filter fun u : {v : V // v ∉ S} ↦
              (Sum.inl u : ContractVertex V S q) ∈ X).card
            = ((Finset.univ.filter fun u : {v : V // v ∉ S} ↦
                (Sum.inl u : ContractVertex V S q) ∈ X).map
                ⟨Sum.inl, Sum.inl_injective⟩).card := (Finset.card_map _).symm
          _ ≤ X.card := Finset.card_le_card (by
              intro z hz
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk] at hz
              obtain ⟨u, hu, rfl⟩ := hz
              exact hu)
      let Y : Finset V := (S \ {xHat, yHat}) ∪ Xout
      have hY_card : Y.card < K := by
        have h1 : Y.card ≤ (S \ {xHat, yHat}).card + Xout.card := Finset.card_union_le _ _
        have h2 : (S \ {xHat, yHat}).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
        omega
      have hxHat_Y : xHat ∉ Y := by
        simp only [Y, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, true_or, not_true_eq_false, and_false, false_or, hXout_mem]
        rintro ⟨hxS, hxmem⟩
        cases x with
        | inl u => exact hxX hxmem
        | inr i => exact hxS (hr_S i)
      have hyHat_Y : yHat ∉ Y := by
        simp only [Y, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, or_true, not_true_eq_false, and_false, false_or, hXout_mem]
        rintro ⟨hyS, hymem⟩
        cases y with
        | inl v => exact hyX hymem
        | inr j => exact hyS (hs_S j)
      obtain ⟨Q, hQ, hQY⟩ := hD.2 Y hY_card hxHat_Y hyHat_Y
      have hQ_decomp : Q = xHat :: (Digraph.pathInterior Q ++ [yHat]) :=
        path_decomp_of_ne hQ.head?_eq hQ.getLast?_eq hxy_hat
      let mid := Digraph.pathInterior Q
      have hmid_props : ∀ w ∈ mid, w ∈ Q ∧ w ≠ xHat ∧ w ≠ yHat := fun w hw ↦
        (Digraph.mem_pathInterior_iff hQ.isDirectedPath.nodup hQ.head?_eq hQ.getLast?_eq).mp hw
      have hmid_not_S : ∀ w ∈ mid, w ∉ S := by
        intro w hw hwS
        obtain ⟨hwQ, hwx, hwy⟩ := hmid_props w hw
        refine hQY w hwQ (Finset.mem_union_left _ ?_)
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hwS, hwx, hwy⟩
      have hmid_not_X : ∀ (w : V) (hw : w ∈ mid),
          (Sum.inl ⟨w, hmid_not_S w hw⟩ : ContractVertex V S q) ∉ X := by
        intro w hw hmem
        have hwQ := (hmid_props w hw).1
        exact hQY w hwQ (Finset.mem_union_right _ ((hXout_mem w).mpr ⟨hmid_not_S w hw, hmem⟩))
      let midLift : List (ContractVertex V S q) :=
        mid.pmap (fun w hw ↦ (Sum.inl ⟨w, hw⟩ : ContractVertex V S q)) hmid_not_S
      let Qstar : List (ContractVertex V S q) := x :: (midLift ++ [y])
      have hQ_nd : (xHat :: (mid ++ [yHat])).Nodup := hQ_decomp ▸ hQ.isDirectedPath.nodup
      have hQ_ch : (xHat :: (mid ++ [yHat])).IsChain D.Adj := hQ_decomp ▸ hQ.isDirectedPath.isChain
      refine ⟨Qstar, ?_, ?_⟩
      · rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
        refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, ?_⟩
        · have hmid_nd : mid.Nodup := by
            have h1 : (mid ++ [yHat]).Nodup := (List.nodup_cons.mp hQ_nd).2
            exact (List.nodup_append.mp h1).1
          have hmidLift_nd : midLift.Nodup := by
            refine hmid_nd.pmap ?_
            intro a ha b hb hab
            exact congrArg Subtype.val (Sum.inl.inj hab)
          have hx_not_mid : x ∉ midLift := by
            intro hmem
            obtain ⟨w, hw, hweq⟩ := List.mem_pmap.mp hmem
            cases x with
            | inl u =>
              have hwu : w = u.1 := congrArg Subtype.val (Sum.inl.inj hweq)
              exact (hmid_props w hw).2.1 hwu
            | inr i => exact Sum.inl_ne_inr hweq
          have hy_not_mid : y ∉ midLift := by
            intro hmem
            obtain ⟨w, hw, hweq⟩ := List.mem_pmap.mp hmem
            cases y with
            | inl v =>
              have hwv : w = v.1 := congrArg Subtype.val (Sum.inl.inj hweq)
              exact (hmid_props w hw).2.2 hwv
            | inr j => exact Sum.inl_ne_inr hweq
          rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hx_not_mid, hxy⟩
          · rw [List.nodup_append]
            refine ⟨hmidLift_nd, List.nodup_singleton y, ?_⟩
            intro a ha b hb hab
            rw [List.mem_singleton.mp hb] at hab
            exact hy_not_mid (hab ▸ ha)
        · refine isChain_lifted_path ?_ ?_ ?_ hmid_not_S hQ_ch hQ_nd
          · intro w hwS hwx hadj
            cases x with
            | inl u =>
              rw [contractDigraph_adj_inl_inl]
              exact ⟨fun h ↦ hwx (congrArg Subtype.val h).symm, hadj⟩
            | inr i =>
              rw [contractDigraph_adj_inr_inl]
              exact hadj
          · intro w hwS hwy hadj
            cases y with
            | inl v =>
              rw [contractDigraph_adj_inl_inl]
              exact ⟨fun h ↦ hwy (congrArg Subtype.val h), hadj⟩
            | inr j =>
              rw [contractDigraph_adj_inl_inr]
              exact hadj
          · intro hadj
            cases x with
            | inl u =>
              cases y with
              | inl v =>
                rw [contractDigraph_adj_inl_inl]
                exact ⟨fun h ↦ hxy (congrArg Sum.inl h), hadj⟩
              | inr j =>
                rw [contractDigraph_adj_inl_inr]
                exact hadj
            | inr i =>
              cases y with
              | inl v =>
                rw [contractDigraph_adj_inr_inl]
                exact hadj
              | inr j =>
                rw [contractDigraph_adj_inr_inr]
                exact ⟨fun h ↦ hxy (congrArg Sum.inr h), hadj⟩
        · change ((x :: midLift) ++ [y]).getLast? = some y
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])]
          rfl
      · intro z hz
        simp only [Qstar, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | hz | rfl
        · exact hxX
        · obtain ⟨w, hw, rfl⟩ := List.mem_pmap.mp hz
          exact hmid_not_X w hw
        · exact hyX

/-- Contracting a vertex-disjoint directed path cover of `S` decreases vertex-strong connectivity
by at most `S.card`, i.e., `k(D) ≤ k(D^*) + |S|`. -/
theorem lemma_4_1_contraction_connectivity {V : Type*} [Finite V]
    {D : Digraph V} {S : Finset V} {q : ℕ} {P : Fin q → List V} {s r : Fin q → V}
    (hcov : PathCoverOn D S q P)
    (hend : ∀ j : Fin q, (P j).head? = some (s j) ∧ (P j).getLast? = some (r j)) :
    TauCeti.vertexStrongConnectivity D.AdjHom ≤
      TauCeti.vertexStrongConnectivity (contractDigraph D S s r).AdjHom + S.card := by
  by_cases hV : Nonempty V
  · have hC : Nonempty (ContractVertex V S q) := by
      by_cases h : ∃ v : V, v ∉ S
      · obtain ⟨v, hv⟩ := h; exact ⟨Sum.inl ⟨v, hv⟩⟩
      · push Not at h
        obtain ⟨v⟩ := hV
        obtain ⟨j, _⟩ := hcov.exists_mem (h v)
        exact ⟨Sum.inr j⟩
    have hlt : TauCeti.vertexStrongConnectivity D.AdjHom < ⊤ :=
      lt_of_lt_of_le (TauCeti.vertexStrongConnectivity_lt_card (Q := D.AdjHom)) le_top
    set K : ℕ := (TauCeti.vertexStrongConnectivity D.AdjHom).toNat
    have hK_eq : (K : ℕ∞) = TauCeti.vertexStrongConnectivity D.AdjHom :=
      ENat.natCast_toNat hlt.ne
    have hD : TauCeti.IsVertexStrong D.AdjHom K :=
      (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity K).mpr hK_eq.le
    have hDstar : TauCeti.IsVertexStrong (contractDigraph D S s r).AdjHom (K - S.card) :=
      isVertexStrong_contractDigraph hcov hend hD
    have hle : ((K - S.card : ℕ) : ℕ∞) ≤
        TauCeti.vertexStrongConnectivity (contractDigraph D S s r).AdjHom :=
      (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity (K - S.card)).mp hDstar
    rw [← hK_eq]
    calc (K : ℕ∞) ≤ ((K - S.card + S.card : ℕ) : ℕ∞) := by
          exact_mod_cast (show K ≤ K - S.card + S.card by omega)
      _ = ((K - S.card : ℕ) : ℕ∞) + (S.card : ℕ∞) := by push_cast; rfl
      _ ≤ TauCeti.vertexStrongConnectivity (contractDigraph D S s r).AdjHom + S.card := by
          gcongr
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [TauCeti.vertexStrongConnectivity_eq_zero_of_subsingleton]
    exact bot_le

end ContractionConnectivity

section HamiltonLifting

private theorem flatMap_ne_nil {α β : Type*} {L : List α} {f : α → List β}
    (hL : L ≠ []) (hf : ∀ x ∈ L, f x ≠ []) : L.flatMap f ≠ [] := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons a rest =>
    rw [List.flatMap_cons]
    exact List.append_ne_nil_of_left_ne_nil (hf a (by simp)) _

private theorem head?_flatMap_of_ne_nil {α β : Type*} {L : List α} {f : α → List β}
    (hL : L ≠ []) (hf : ∀ x ∈ L, f x ≠ []) :
    (L.flatMap f).head? = (f (L.head hL)).head? := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons a rest =>
    rw [List.flatMap_cons, List.head_cons]
    exact List.head?_append_of_ne_nil _ (hf a (by simp))

private theorem getLast?_flatMap_of_ne_nil {α β : Type*} {L : List α} {f : α → List β}
    (hL : L ≠ []) (hf : ∀ x ∈ L, f x ≠ []) :
    (L.flatMap f).getLast? = (f (L.getLast hL)).getLast? := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      have hne : b :: rest' ≠ [] := List.cons_ne_nil b rest'
      have htail_ne : (b :: rest').flatMap f ≠ [] :=
        flatMap_ne_nil hne (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
      rw [List.flatMap_cons, List.getLast?_append_of_ne_nil _ htail_ne, List.getLast_cons hne]
      exact ih hne (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))

private theorem isChain_flatMap {α β : Type*} {R : α → α → Prop} {T : β → β → Prop}
    {f : α → List β} :
    ∀ {L : List α}, L.IsChain R → (∀ x ∈ L, f x ≠ [] ∧ (f x).IsChain T) →
      (∀ a b, R a b → ∀ u ∈ (f a).getLast?, ∀ v ∈ (f b).head?, T u v) →
      (L.flatMap f).IsChain T
  | [], _, _, _ => List.isChain_nil
  | [a], _, hf, _ => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (hf a (by simp)).2
  | a :: b :: rest, hch, hf, hlink => by
    have hab : R a b := (List.isChain_cons_cons.mp hch).1
    have hrest : (b :: rest).IsChain R := (List.isChain_cons_cons.mp hch).2
    have hih := isChain_flatMap hrest (fun x hx ↦ hf x (List.mem_cons_of_mem a hx)) hlink
    rw [List.flatMap_cons, List.isChain_append]
    refine ⟨(hf a (by simp)).2, hih, ?_⟩
    intro u hu v hv
    have hhead : ((b :: rest).flatMap f).head? = (f b).head? := by
      rw [head?_flatMap_of_ne_nil (List.cons_ne_nil b rest)
        (fun x hx ↦ (hf x (List.mem_cons_of_mem a hx)).1), List.head_cons]
    rw [hhead] at hv
    exact hlink a b hab u hu v hv

/-- Hamilton cycle lifting: if the contraction digraph `contractDigraph D S s r` has a directed
Hamilton cycle, then expanding each contracted vertex `Sum.inr j` back into the directed path `P j`
produces a directed Hamilton cycle in `D`. -/
theorem hasDirectedHamiltonCycle_of_contractDigraph {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} {q : ℕ} {P : Fin q → List V} {s r : Fin q → V}
    (hcov : PathCoverOn D S q P)
    (hend : ∀ j : Fin q, (P j).head? = some (s j) ∧ (P j).getLast? = some (r j))
    (hham : (contractDigraph D S s r).HasDirectedHamiltonCycle) :
    D.HasDirectedHamiltonCycle := by
  obtain ⟨Cstar, hCstar, hlenStar⟩ :=
    Digraph.exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
  let expand : ContractVertex V S q → List V := fun z ↦
    match z with
    | Sum.inl u => [u.1]
    | Sum.inr j => P j
  have hexp_ne : ∀ z : ContractVertex V S q, expand z ≠ [] := by
    rintro (u | j)
    · exact List.cons_ne_nil _ _
    · exact hcov.ne_nil j
  have hexp_nd : ∀ z : ContractVertex V S q, (expand z).Nodup := by
    rintro (u | j)
    · exact List.nodup_singleton _
    · exact hcov.nodup j
  have hexp_ch : ∀ z : ContractVertex V S q, (expand z).IsChain D.Adj := by
    rintro (u | j)
    · exact List.isChain_singleton _
    · exact hcov.isChain j
  have hexp_disj : ∀ z₁ z₂ : ContractVertex V S q, z₁ ≠ z₂ →
      List.Disjoint (expand z₁) (expand z₂) := by
    rintro (u | i) (v | j) hne w hw₁ hw₂
    · simp only [expand, List.mem_singleton] at hw₁ hw₂
      exact hne (congrArg Sum.inl (Subtype.ext (hw₁.symm.trans hw₂)))
    · simp only [expand, List.mem_singleton] at hw₁
      exact u.2 (hw₁ ▸ hcov.mem_of_mem hw₂)
    · simp only [expand, List.mem_singleton] at hw₂
      exact v.2 (hw₂ ▸ hcov.mem_of_mem hw₁)
    · exact hcov.disjoint (fun h ↦ hne (congrArg Sum.inr h)) hw₁ hw₂
  have hexp_link : ∀ z₁ z₂ : ContractVertex V S q, (contractDigraph D S s r).Adj z₁ z₂ →
      ∀ u ∈ (expand z₁).getLast?, ∀ v ∈ (expand z₂).head?, D.Adj u v := by
    rintro (u | i) (v | j) hadj a ha b hb
    · rw [contractDigraph_adj_inl_inl] at hadj
      simp only [expand, List.getLast?_singleton, List.head?_cons, Option.mem_def,
        Option.some.injEq] at ha hb
      subst ha; subst hb
      exact hadj.2
    · rw [contractDigraph_adj_inl_inr] at hadj
      simp only [expand, List.getLast?_singleton, (hend j).1, Option.mem_def,
        Option.some.injEq] at ha hb
      subst ha; subst hb
      exact hadj
    · rw [contractDigraph_adj_inr_inl] at hadj
      simp only [expand, (hend i).2, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
      subst ha; subst hb
      exact hadj
    · rw [contractDigraph_adj_inr_inr] at hadj
      simp only [expand, (hend i).2, (hend j).1, Option.mem_def, Option.some.injEq] at ha hb
      subst ha; subst hb
      exact hadj.2
  let C : List V := Cstar.flatMap expand
  have hC_ne : C ≠ [] := flatMap_ne_nil hCstar.ne_nil (fun z _ ↦ hexp_ne z)
  have hC_nd : C.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun z _ ↦ hexp_nd z, ?_⟩
    exact hCstar.nodup.imp_of_mem fun {a b} _ _ hab ↦ hexp_disj a b hab
  have hC_ch : C.IsChain D.Adj :=
    isChain_flatMap hCstar.isChain (fun z _ ↦ ⟨hexp_ne z, hexp_ch z⟩) hexp_link
  have hC_wrap : D.Adj (C.getLast hC_ne) (C.head hC_ne) := by
    have h1 : C.getLast hC_ne ∈ (expand (Cstar.getLast hCstar.ne_nil)).getLast? := by
      rw [← getLast?_flatMap_of_ne_nil hCstar.ne_nil (fun z _ ↦ hexp_ne z),
        List.getLast?_eq_some_getLast hC_ne]
      rfl
    have h2 : C.head hC_ne ∈ (expand (Cstar.head hCstar.ne_nil)).head? := by
      rw [← head?_flatMap_of_ne_nil hCstar.ne_nil (fun z _ ↦ hexp_ne z),
        List.head?_eq_some_head hC_ne]
      rfl
    exact hexp_link _ _ hCstar.adj_getLast_head _ h1 _ h2
  have hC_cyc : D.IsDirectedCycle C := by
    rw [Digraph.isDirectedCycle_iff]
    exact ⟨hC_ne, hC_nd, hC_ch, hC_wrap⟩
  have hCstar_all : ∀ z : ContractVertex V S q, z ∈ Cstar := by
    have hcard : Cstar.toFinset.card = Fintype.card (ContractVertex V S q) := by
      rw [List.toFinset_card_of_nodup hCstar.nodup, hlenStar]
    have huniv : Cstar.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    intro z
    have hz : z ∈ Cstar.toFinset := huniv ▸ Finset.mem_univ z
    exact List.mem_toFinset.mp hz
  have hC_all : ∀ v : V, v ∈ C := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨j, hvj⟩ := hcov.exists_mem hv
      exact List.mem_flatMap.mpr ⟨Sum.inr j, hCstar_all (Sum.inr j), hvj⟩
    · exact List.mem_flatMap.mpr ⟨Sum.inl ⟨v, hv⟩, hCstar_all (Sum.inl ⟨v, hv⟩), by simp [expand]⟩
  have hC_len : C.length = Fintype.card V := by
    have huniv : C.toFinset = Finset.univ := by
      ext v
      simp [List.mem_toFinset, hC_all v]
    rw [← List.toFinset_card_of_nodup hC_nd, huniv, Finset.card_univ]
  exact hC_cyc.hasDirectedHamiltonCycle_of_length_eq_card hC_len

end HamiltonLifting

end Papers.arxiv_2606_08401
