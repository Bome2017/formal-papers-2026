module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_13585.KlrGlobalState

/-!
# Global Betting-Tree Expansion Invariant (`arXiv:2610.13585v1`, Section 4)

Proves `globalState_inv` (maintaining `LeafExpansion ([], [], 1)` for both `A` and `B` across all
dovetailed transitions), `exists_step_of_stage`, and `stageExit_strict_len`.
-/

public section

namespace Papers.arxiv_2610_13585

open Computability InformationTheory
open scoped ENNReal

section GlobalTreeInvariant

private lemma bind_matching_leaves {leaves : List StageLeaf} {emits : List BetEmit}
    (hTree : LeafExpansion ([], [], 1) leaves emits)
    {xsMid xsPre xsPost : List StageLeaf}
    (hfa : List.Forall₂ LeafMatches (xsPre ++ xsMid ++ xsPost) leaves)
    {L_exp : StageLeaf → List StageLeaf} {E_exp : StageLeaf → List BetEmit}
    (hexp : ∀ x ∈ xsMid, LeafExpansion x (L_exp x) (E_exp x)) :
    ∃ leaves' : List StageLeaf,
      LeafExpansion ([], [], 1) leaves' (emits ++ xsMid.flatMap E_exp) ∧
      List.Forall₂ LeafMatches (xsPre ++ xsMid.flatMap L_exp ++ xsPost) leaves' := by
  obtain ⟨lPreMid, lPost, rfl, hfaPreMid, hfaPost⟩ := forall₂_append_left_inv hfa
  obtain ⟨lPre, lMid, rfl, hfaPre, hfaMid⟩ := forall₂_append_left_inv hfaPreMid
  have hnd : (lPre ++ lMid ++ lPost).Nodup :=
    List.Nodup.of_map Prod.fst hTree.prefix_leaves_eq.1
  have hper_i : ∀ i : Fin lMid.length,
      ∃ L_i : List StageLeaf, LeafExpansion lMid[i.1] L_i
        (E_exp (xsMid[i.1]'(by have := hfaMid.length_eq; omega))) ∧
        List.Forall₂ LeafMatches
          (L_exp (xsMid[i.1]'(by have := hfaMid.length_eq; omega))) L_i := fun i ↦ by
    have hxi : xsMid[i.1]'(by have := hfaMid.length_eq; omega) ∈ xsMid := List.getElem_mem _
    have hm : LeafMatches (xsMid[i.1]'(by have := hfaMid.length_eq; omega)) lMid[i.1] := by
      simpa using (List.forall₂_iff_get.mp hfaMid).2 i.1
        (by have := hfaMid.length_eq; omega) i.2
    have hx := hexp _ hxi
    rw [leafMatches_def] at hm
    rcases hm with ⟨h1, h2, h3⟩
    have hrew : (lMid[i.1].1, (xsMid[i.1]'(by have := hfaMid.length_eq; omega)).2.1,
        lMid[i.1].2.2) = xsMid[i.1]'(by have := hfaMid.length_eq; omega) := by
      ext <;> simp [h1, h2]
    have hx' := (congrArg (fun r ↦ LeafExpansion r
      (L_exp (xsMid[i.1]'(by have := hfaMid.length_eq; omega)))
      (E_exp (xsMid[i.1]'(by have := hfaMid.length_eq; omega)))) hrew.symm).mp hx
    exact hx'.replace_root_fa h3
  classical
  let L_i : Fin lMid.length → List StageLeaf := fun i ↦ (hper_i i).choose
  let L : StageLeaf → List StageLeaf := fun y ↦
    if h : ∃ i : Fin lMid.length, lMid[i.1] = y then L_i h.choose else [y]
  let E : StageLeaf → List BetEmit := fun y ↦
    if h : ∃ i : Fin lMid.length, lMid[i.1] = y then
      E_exp (xsMid[h.choose.1]'(by have := hfaMid.length_eq; omega)) else []
  have hnd_mid : lMid.Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  have hnd_pre : ∀ y ∈ lPre, ¬ ∃ i : Fin lMid.length, lMid[i.1] = y := by
    intro y hy ⟨i, hi⟩
    exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 y hy lMid[i.1]
      (List.getElem_mem i.2) hi.symm
  have hnd_post : ∀ y ∈ lPost, ¬ ∃ i : Fin lMid.length, lMid[i.1] = y := by
    intro y hy ⟨i, hi⟩
    exact (List.nodup_append.mp hnd).2.2 lMid[i.1]
      (List.mem_append_right _ (List.getElem_mem i.2)) y hy hi
  have hsub : ∀ y ∈ lPre ++ lMid ++ lPost, LeafExpansion y (L y) (E y) := by
    intro y hy
    by_cases hex : ∃ i : Fin lMid.length, lMid[i.1] = y
    · simp only [L, E, hex, ↓reduceDIte]
      have hsp := (hper_i hex.choose).choose_spec.1
      exact (congrArg (fun r ↦ LeafExpansion r (L_i hex.choose)
        (E_exp (xsMid[hex.choose.1]'(by have := hfaMid.length_eq; omega))))
        hex.choose_spec).mp hsp
    · simp only [L, E, hex, ↓reduceDIte]
      exact LeafExpansion.leaf y
  have hbind := hTree.bind_list hsub
  have hL_pre : lPre.flatMap L = lPre := by
    suffices h : ∀ ys : List StageLeaf, (∀ y ∈ ys, L y = [y]) → ys.flatMap L = ys from
      h lPre fun y hy ↦ by simp [L, hnd_pre y hy]
    intro ys hys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.flatMap_cons, hys y List.mem_cons_self, List.singleton_append,
        ih fun z hz ↦ hys z (List.mem_cons_of_mem _ hz)]
  have hL_post : lPost.flatMap L = lPost := by
    suffices h : ∀ ys : List StageLeaf, (∀ y ∈ ys, L y = [y]) → ys.flatMap L = ys from
      h lPost fun y hy ↦ by simp [L, hnd_post y hy]
    intro ys hys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.flatMap_cons, hys y List.mem_cons_self, List.singleton_append,
        ih fun z hz ↦ hys z (List.mem_cons_of_mem _ hz)]
  have hE_pre : lPre.flatMap E = [] := by
    suffices h : ∀ ys : List StageLeaf, (∀ y ∈ ys, E y = []) → ys.flatMap E = [] from
      h lPre fun y hy ↦ by simp [E, hnd_pre y hy]
    intro ys hys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.flatMap_cons, hys y List.mem_cons_self, List.nil_append,
        ih fun z hz ↦ hys z (List.mem_cons_of_mem _ hz)]
  have hE_post : lPost.flatMap E = [] := by
    suffices h : ∀ ys : List StageLeaf, (∀ y ∈ ys, E y = []) → ys.flatMap E = [] from
      h lPost fun y hy ↦ by simp [E, hnd_post y hy]
    intro ys hys; induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.flatMap_cons, hys y List.mem_cons_self, List.nil_append,
        ih fun z hz ↦ hys z (List.mem_cons_of_mem _ hz)]
  have hL_idx : ∀ i : Fin lMid.length, L lMid[i.1] = L_i i := fun i ↦ by
    have hex : ∃ j : Fin lMid.length, lMid[j.1] = lMid[i.1] := ⟨i, rfl⟩
    have heq_idx : hex.choose = i := Fin.ext (hnd_mid.getElem_inj_iff.mp hex.choose_spec)
    simp only [L, hex, ↓reduceDIte, heq_idx]
  have hE_idx : ∀ i : Fin lMid.length,
      E lMid[i.1] = E_exp (xsMid[i.1]'(by have := hfaMid.length_eq; omega)) := fun i ↦ by
    have hex : ∃ j : Fin lMid.length, lMid[j.1] = lMid[i.1] := ⟨i, rfl⟩
    have heq_idx : hex.choose = i := Fin.ext (hnd_mid.getElem_inj_iff.mp hex.choose_spec)
    simp only [E, hex, ↓reduceDIte, heq_idx]
  have hE_mid : lMid.flatMap E = xsMid.flatMap E_exp := by
    have hl : lMid = (List.finRange lMid.length).map (fun i ↦ lMid[i.1]) := by
      rw [← List.ofFn_eq_map, List.ofFn_getElem]
    have hx : xsMid = (List.finRange lMid.length).map
        (fun i ↦ xsMid[i.1]'(by have := hfaMid.length_eq; omega)) := by
      have hlen : xsMid.length = lMid.length := hfaMid.length_eq
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2
        simp
    conv_lhs => rw [hl]
    conv_rhs => rw [hx]
    rw [List.flatMap_map, List.flatMap_map]
    exact List.flatMap_congr fun i _ ↦ hE_idx i
  have hfa_mid : List.Forall₂ LeafMatches (xsMid.flatMap L_exp) (lMid.flatMap L) := by
    have hl : lMid = (List.finRange lMid.length).map (fun i ↦ lMid[i.1]) := by
      rw [← List.ofFn_eq_map, List.ofFn_getElem]
    have hx : xsMid = (List.finRange lMid.length).map
        (fun i ↦ xsMid[i.1]'(by have := hfaMid.length_eq; omega)) := by
      have hlen : xsMid.length = lMid.length := hfaMid.length_eq
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2
        simp
    conv_lhs => rw [hx]
    conv_rhs => rw [hl]
    rw [List.flatMap_map, List.flatMap_map]
    suffices hfin : ∀ ks : List (Fin lMid.length),
        List.Forall₂ LeafMatches
          (ks.flatMap fun i ↦ L_exp (xsMid[i.1]'(by have := hfaMid.length_eq; omega)))
          (ks.flatMap fun i ↦ L lMid[i.1]) from hfin (List.finRange lMid.length)
    intro ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons, List.flatMap_cons, hL_idx k]
      exact forall₂_append (hper_i k).choose_spec.2 ih
  rw [List.flatMap_append, List.flatMap_append, hL_pre, hL_post] at hbind
  rw [List.flatMap_append, List.flatMap_append, hE_pre, hE_post, hE_mid, List.nil_append,
    List.append_nil] at hbind
  exact ⟨lPre ++ lMid.flatMap L ++ lPost, hbind,
    forall₂_append (forall₂_append hfaPre hfa_mid) hfaPost⟩

private lemma flatMap_singleton_fn {α β : Type*} (xs : List α) (f : α → β) :
    xs.flatMap (fun x ↦ [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_cons, ih]

private lemma perm_flatMap_set_append {α β : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (a' : α) (xs : List α) (f : α → List β) :
    ((l.set i a' ++ xs).flatMap f).Perm
      ((l.take i).flatMap f ++ (f a' ++ xs.flatMap f) ++ (l.drop (i + 1)).flatMap f) := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
    List.flatMap_append, List.flatMap_append, List.flatMap_cons]
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

private lemma stageLeaves_step_F (w₀ c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (iter : ℕ) {leaves : List StageLeaf} {emits : List BetEmit}
    {xsPre xsPost chLeaves : List StageLeaf}
    (hTree : LeafExpansion ([], [], 1) leaves emits)
    (hfa : List.Forall₂ LeafMatches
      (xsPre ++ (stageFMinus c capF capR iter).map (shiftLeaf w₀ (stageEtaF capF)) ++ xsPost)
      leaves)
    (hch : List.Forall₂ LeafMatches
      ((stageFCirc c capF capR iter).map (shiftLeaf w₀ (stageEtaF capF))) chLeaves) :
    ∃ leaves' : List StageLeaf,
      LeafExpansion ([], [], 1) leaves'
        (emits ++ (stageEmitsF c capF capR iter).map (shiftEmit w₀ (stageEtaF capF))) ∧
      List.Forall₂ LeafMatches
        (xsPre ++ ((stageFMinus c capF capR (iter + 1)).map (shiftLeaf w₀ (stageEtaF capF)) ++
          chLeaves) ++ xsPost) leaves' := by
  have hstepF := stageStep_leafExpansion_F c hF hFR iter
  have hetaF_nn : 0 ≤ stageEtaF capF := by rw [stageEtaF_def]; positivity
  let s := stageAnchor c
  let s_n := stageWord c capF capR iter
  let g := stageGrid c capF capR iter
  let Z := stageZ c capF capR iter
  let LF : StageLeaf → List StageLeaf := fun fMinus ↦
    let r := phaseFOnLeaf (encAssign s_n) s.length fMinus
    r.1 ++ ((r.2.1.map (phaseCOnFLeaf g Z)).flatMap Prod.fst)
  let EF : StageLeaf → List BetEmit := fun fMinus ↦
    let r := phaseFOnLeaf (encAssign s_n) s.length fMinus
    r.2.2 ++ ((r.2.1.map (phaseCOnFLeaf g Z)).flatMap Prod.snd)
  let L_exp : StageLeaf → List StageLeaf := fun l ↦
    (LF (l.1.drop w₀.length, l.2.1, l.2.2 - stageEtaF capF)).map (shiftLeaf w₀ (stageEtaF capF))
  let E_exp : StageLeaf → List BetEmit := fun l ↦
    (EF (l.1.drop w₀.length, l.2.1, l.2.2 - stageEtaF capF)).map (shiftEmit w₀ (stageEtaF capF))
  have hdrop : ∀ fMinus : StageLeaf,
      ((shiftLeaf w₀ (stageEtaF capF) fMinus).1.drop w₀.length,
        (shiftLeaf w₀ (stageEtaF capF) fMinus).2.1,
        (shiftLeaf w₀ (stageEtaF capF) fMinus).2.2 - stageEtaF capF) = fMinus := fun fMinus ↦ by
    simp [shiftLeaf_def, add_sub_cancel_left]
  have hexp : ∀ l ∈ (stageFMinus c capF capR iter).map (shiftLeaf w₀ (stageEtaF capF)),
      LeafExpansion l (L_exp l) (E_exp l) := by
    intro l hl
    rw [List.mem_map] at hl
    obtain ⟨fMinus, hfMinus, rfl⟩ := hl
    have hsh := (hstepF.1 fMinus hfMinus).shift (w0 := w₀) hetaF_nn
    have hL_eq : L_exp (shiftLeaf w₀ (stageEtaF capF) fMinus) =
        ((phaseFOnLeaf (encAssign s_n) s.length fMinus).1 ++
          ((phaseFOnLeaf (encAssign s_n) s.length fMinus).2.1.map
            (phaseCOnFLeaf g Z)).flatMap Prod.fst).map
            (fun l ↦ (w₀ ++ l.1, l.2.1, stageEtaF capF + l.2.2)) := by
      dsimp only [L_exp, LF, s, s_n, g, Z]
      rw [hdrop fMinus]
      exact List.map_congr_left fun _ _ ↦ shiftLeaf_def _ _ _
    have hE_eq : E_exp (shiftLeaf w₀ (stageEtaF capF) fMinus) =
        ((phaseFOnLeaf (encAssign s_n) s.length fMinus).2.2 ++
          ((phaseFOnLeaf (encAssign s_n) s.length fMinus).2.1.map
            (phaseCOnFLeaf g Z)).flatMap Prod.snd).map
            (fun e ↦ (w₀ ++ e.1, e.2.1, stageEtaF capF + e.2.2.1, stageEtaF capF + e.2.2.2)) := by
      dsimp only [E_exp, EF, s, s_n, g, Z]
      rw [hdrop fMinus]
      exact List.map_congr_left fun _ _ ↦ shiftEmit_def _ _ _
    rw [hL_eq, hE_eq, shiftLeaf_def]
    exact hsh
  obtain ⟨leaves1, htree1, hfa1⟩ := bind_matching_leaves hTree hfa hexp
  have hpermE : (((stageFMinus c capF capR iter).map (shiftLeaf w₀ (stageEtaF capF))).flatMap
      E_exp).Perm ((stageEmitsF c capF capR iter).map (shiftEmit w₀ (stageEtaF capF))) := by
    rw [List.flatMap_map]
    have hcongr : (stageFMinus c capF capR iter).flatMap
        (fun fMinus ↦ E_exp (shiftLeaf w₀ (stageEtaF capF) fMinus)) =
        ((stageFMinus c capF capR iter).flatMap EF).map (shiftEmit w₀ (stageEtaF capF)) := by
      rw [List.map_flatMap]
      refine List.flatMap_congr fun fMinus _ ↦ ?_
      dsimp only [E_exp]
      rw [hdrop fMinus]
    rw [hcongr]
    exact hstepF.2.2.map _
  have hpermL : (((stageFMinus c capF capR iter).map (shiftLeaf w₀ (stageEtaF capF))).flatMap
      L_exp).Perm
      ((stageFMinus c capF capR (iter + 1)).map (shiftLeaf w₀ (stageEtaF capF)) ++
        (stageFCirc c capF capR iter).map (shiftLeaf w₀ (stageEtaF capF))) := by
    rw [List.flatMap_map]
    have hcongr : (stageFMinus c capF capR iter).flatMap
        (fun fMinus ↦ L_exp (shiftLeaf w₀ (stageEtaF capF) fMinus)) =
        ((stageFMinus c capF capR iter).flatMap LF).map (shiftLeaf w₀ (stageEtaF capF)) := by
      rw [List.map_flatMap]
      refine List.flatMap_congr fun fMinus _ ↦ ?_
      dsimp only [L_exp]
      rw [hdrop fMinus]
    rw [hcongr, ← List.map_append]
    exact hstepF.2.1.map _
  have hperm_all : (xsPre ++ ((stageFMinus c capF capR (iter + 1)).map
      (shiftLeaf w₀ (stageEtaF capF)) ++ (stageFCirc c capF capR iter).map
      (shiftLeaf w₀ (stageEtaF capF))) ++ xsPost).Perm
      (xsPre ++ ((stageFMinus c capF capR iter).map
        (shiftLeaf w₀ (stageEtaF capF))).flatMap L_exp ++ xsPost) :=
    (List.Perm.append_right xsPost (List.Perm.append_left xsPre hpermL.symm))
  obtain ⟨leaves', hperm_leaves, hfa'⟩ := forall₂_of_perm_left hperm_all hfa1
  have hfa_full : List.Forall₂ LeafMatches
      (xsPre ++ ((stageFMinus c capF capR (iter + 1)).map
        (shiftLeaf w₀ (stageEtaF capF)) ++ chLeaves) ++ xsPost)
      (xsPre ++ ((stageFMinus c capF capR (iter + 1)).map
        (shiftLeaf w₀ (stageEtaF capF)) ++ (stageFCirc c capF capR iter).map
        (shiftLeaf w₀ (stageEtaF capF))) ++ xsPost) := by
    have hrefl : ∀ l : List StageLeaf, List.Forall₂ LeafMatches l l := fun l ↦ by
      induction l with | nil => exact List.Forall₂.nil | cons x xs ih =>
        exact List.Forall₂.cons (leafMatches_refl x) ih
    exact forall₂_append (forall₂_append (hrefl xsPre)
      (forall₂_append (hrefl _) (hch.flip.imp fun _ _ h ↦ leafMatches_symm h))) (hrefl xsPost)
  exact ⟨leaves', htree1.perm hperm_leaves (List.Perm.append_left emits hpermE.symm),
    forall₂_trans (R := LeafMatches) (S := LeafMatches) (T := LeafMatches)
      (fun _ _ _ h1 h2 ↦ leafMatches_trans h1 h2) hfa_full hfa'⟩

private lemma stageLeaves_step_R (w₀ c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (iter : ℕ) {leaves : List StageLeaf} {emits : List BetEmit}
    {xsPre xsPost chLeaves rList : List StageLeaf}
    (hrPerm : rList.Perm (stageRCirc c capF capR iter))
    (hTree : LeafExpansion ([], [], 1) leaves emits)
    (hfa : List.Forall₂ LeafMatches
      (xsPre ++ (stageRMinus c capF capR iter).map (shiftLeaf w₀ (stageEtaR capR)) ++ xsPost)
      leaves)
    (hch : List.Forall₂ LeafMatches (rList.map (shiftLeaf w₀ (stageEtaR capR))) chLeaves) :
    ∃ leaves' : List StageLeaf,
      LeafExpansion ([], [], 1) leaves'
        (emits ++ (stageEmitsR c capF capR iter).map (shiftEmit w₀ (stageEtaR capR))) ∧
      List.Forall₂ LeafMatches
        (xsPre ++ ((stageRMinus c capF capR (iter + 1)).map (shiftLeaf w₀ (stageEtaR capR)) ++
          chLeaves) ++ xsPost) leaves' := by
  have hstepR := stageStep_leafExpansion_R c hF hFR iter
  have hR : 0 < capR := hF.trans_le hFR
  have hetaR_nn : 0 ≤ stageEtaR capR := by rw [stageEtaR_def]; positivity
  let s := stageAnchor c
  let s_n := stageWord c capF capR iter
  let g := stageGrid c capF capR iter
  let vAnc := s_n.getD s.length false
  let LR : StageLeaf → List StageLeaf := fun rMinus ↦
    let r := phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc rMinus
    r.1 ++ ((r.2.1.map (phaseCOnRLeaf g)).flatMap Prod.fst)
  let ER : StageLeaf → List BetEmit := fun rMinus ↦
    let r := phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc rMinus
    r.2.2 ++ ((r.2.1.map (phaseCOnRLeaf g)).flatMap Prod.snd)
  let L_exp : StageLeaf → List StageLeaf := fun l ↦
    (LR (l.1.drop w₀.length, l.2.1, l.2.2 - stageEtaR capR)).map (shiftLeaf w₀ (stageEtaR capR))
  let E_exp : StageLeaf → List BetEmit := fun l ↦
    (ER (l.1.drop w₀.length, l.2.1, l.2.2 - stageEtaR capR)).map (shiftEmit w₀ (stageEtaR capR))
  have hdrop : ∀ rMinus : StageLeaf,
      ((shiftLeaf w₀ (stageEtaR capR) rMinus).1.drop w₀.length,
        (shiftLeaf w₀ (stageEtaR capR) rMinus).2.1,
        (shiftLeaf w₀ (stageEtaR capR) rMinus).2.2 - stageEtaR capR) = rMinus := fun rMinus ↦ by
    simp [shiftLeaf_def, add_sub_cancel_left]
  have hexp : ∀ l ∈ (stageRMinus c capF capR iter).map (shiftLeaf w₀ (stageEtaR capR)),
      LeafExpansion l (L_exp l) (E_exp l) := by
    intro l hl
    rw [List.mem_map] at hl
    obtain ⟨rMinus, hrMinus, rfl⟩ := hl
    have hsh := (hstepR.1 rMinus hrMinus).shift (w0 := w₀) hetaR_nn
    have hL_eq : L_exp (shiftLeaf w₀ (stageEtaR capR) rMinus) =
        ((phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc rMinus).1 ++
          ((phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc rMinus).2.1.map
            (phaseCOnRLeaf g)).flatMap Prod.fst).map
            (fun l ↦ (w₀ ++ l.1, l.2.1, stageEtaR capR + l.2.2)) := by
      dsimp only [L_exp, LR, s, s_n, g, vAnc]
      rw [hdrop rMinus]
      exact List.map_congr_left fun _ _ ↦ shiftLeaf_def _ _ _
    have hE_eq : E_exp (shiftLeaf w₀ (stageEtaR capR) rMinus) =
        ((phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc rMinus).2.2 ++
          ((phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc rMinus).2.1.map
            (phaseCOnRLeaf g)).flatMap Prod.snd).map
            (fun e ↦ (w₀ ++ e.1, e.2.1, stageEtaR capR + e.2.2.1, stageEtaR capR + e.2.2.2)) := by
      dsimp only [E_exp, ER, s, s_n, g, vAnc]
      rw [hdrop rMinus]
      exact List.map_congr_left fun _ _ ↦ shiftEmit_def _ _ _
    rw [hL_eq, hE_eq, shiftLeaf_def]
    exact hsh
  obtain ⟨leaves1, htree1, hfa1⟩ := bind_matching_leaves hTree hfa hexp
  have hpermE : (((stageRMinus c capF capR iter).map (shiftLeaf w₀ (stageEtaR capR))).flatMap
      E_exp).Perm ((stageEmitsR c capF capR iter).map (shiftEmit w₀ (stageEtaR capR))) := by
    rw [List.flatMap_map]
    have hcongr : (stageRMinus c capF capR iter).flatMap
        (fun rMinus ↦ E_exp (shiftLeaf w₀ (stageEtaR capR) rMinus)) =
        ((stageRMinus c capF capR iter).flatMap ER).map (shiftEmit w₀ (stageEtaR capR)) := by
      rw [List.map_flatMap]
      refine List.flatMap_congr fun rMinus _ ↦ ?_
      dsimp only [E_exp]
      rw [hdrop rMinus]
    rw [hcongr]
    exact hstepR.2.2.map _
  have hpermL : (((stageRMinus c capF capR iter).map (shiftLeaf w₀ (stageEtaR capR))).flatMap
      L_exp).Perm
      ((stageRMinus c capF capR (iter + 1)).map (shiftLeaf w₀ (stageEtaR capR)) ++
        rList.map (shiftLeaf w₀ (stageEtaR capR))) := by
    rw [List.flatMap_map]
    have hcongr : (stageRMinus c capF capR iter).flatMap
        (fun rMinus ↦ L_exp (shiftLeaf w₀ (stageEtaR capR) rMinus)) =
        ((stageRMinus c capF capR iter).flatMap LR).map (shiftLeaf w₀ (stageEtaR capR)) := by
      rw [List.map_flatMap]
      refine List.flatMap_congr fun rMinus _ ↦ ?_
      dsimp only [L_exp]
      rw [hdrop rMinus]
    rw [hcongr]
    refine (hstepR.2.1.map _).trans ?_
    rw [List.map_append]
    exact List.Perm.append_left _ (hrPerm.symm.map _)
  have hperm_all : (xsPre ++ ((stageRMinus c capF capR (iter + 1)).map
      (shiftLeaf w₀ (stageEtaR capR)) ++ rList.map (shiftLeaf w₀ (stageEtaR capR))) ++
      xsPost).Perm
      (xsPre ++ ((stageRMinus c capF capR iter).map
        (shiftLeaf w₀ (stageEtaR capR))).flatMap L_exp ++ xsPost) :=
    (List.Perm.append_right xsPost (List.Perm.append_left xsPre hpermL.symm))
  obtain ⟨leaves', hperm_leaves, hfa'⟩ := forall₂_of_perm_left hperm_all hfa1
  have hfa_full : List.Forall₂ LeafMatches
      (xsPre ++ ((stageRMinus c capF capR (iter + 1)).map
        (shiftLeaf w₀ (stageEtaR capR)) ++ chLeaves) ++ xsPost)
      (xsPre ++ ((stageRMinus c capF capR (iter + 1)).map
        (shiftLeaf w₀ (stageEtaR capR)) ++ rList.map (shiftLeaf w₀ (stageEtaR capR))) ++
        xsPost) := by
    have hrefl : ∀ l : List StageLeaf, List.Forall₂ LeafMatches l l := fun l ↦ by
      induction l with | nil => exact List.Forall₂.nil | cons x xs ih =>
        exact List.Forall₂.cons (leafMatches_refl x) ih
    exact forall₂_append (forall₂_append (hrefl xsPre)
      (forall₂_append (hrefl _) (hch.flip.imp fun _ _ h ↦ leafMatches_symm h))) (hrefl xsPost)
  exact ⟨leaves', htree1.perm hperm_leaves (List.Perm.append_left emits hpermE.symm),
    forall₂_trans (R := LeafMatches) (S := LeafMatches) (T := LeafMatches)
      (fun _ _ _ h1 h2 ↦ leafMatches_trans h1 h2) hfa_full hfa'⟩

/-- Every time step `t` satisfies `GlobalStateInv (globalState t)`. -/
theorem globalState_inv (t : ℕ) : GlobalStateInv (globalState t) := by
  have hnil : stringAssign [] = [] := List.length_eq_zero_iff.mp (length_stringAssign [])
  induction t with
  | zero =>
    rw [globalState_zero, rootStage_def, globalStateInv_def]
    refine ⟨fun stg hstg ↦ ?_, ?_, ?_⟩
    · rw [List.mem_singleton.mp hstg, activeStageInv_def]
      refine ⟨zero_lt_one, zero_lt_one, ?_⟩
      rw [initStageState_def, ite_eq_left le_rfl, stageRun_zero]
    · refine ⟨[([], [], 1)], LeafExpansion.leaf _, ?_⟩
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, stageLeavesA_def,
        ite_eq_left le_rfl, initStageState_def, ite_eq_left le_rfl]
      have hroot : ([([], stringAssign [], stageNuF 1)].map
          (shiftLeaf [] (stageEtaF 1))) = [([], [], 1)] := by
        simp only [List.map_cons, List.map_nil, shiftLeaf_def, List.nil_append, hnil,
          stageEtaF_def, stageNuF_def]
        norm_num
      rw [hroot]
      exact List.Forall₂.cons (leafMatches_refl _) List.Forall₂.nil
    · refine ⟨[([], [], 1)], LeafExpansion.leaf _, ?_⟩
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, stageLeavesB_def,
        ite_eq_left le_rfl, initStageState_def, ite_eq_left le_rfl]
      have hroot : ([([], stringAssign [], stageNuR 1)].map
          (shiftLeaf [] (stageEtaR 1))) = [([], [], 1)] := by
        simp only [List.map_cons, List.map_nil, shiftLeaf_def, List.nil_append, hnil,
          stageEtaR_def, stageNuR_def]
        norm_num
      rw [hroot]
      exact List.Forall₂.cons (leafMatches_refl _) List.Forall₂.nil
  | succ t ih =>
    rw [globalState_succ, globalStep_def]
    rcases hopt : (globalState t).1[t.unpair.1]? with _ | stg
    · exact ih
    · rcases List.getElem?_eq_some_iff.mp hopt with ⟨hid, hstg_eq⟩
      rw [globalStateInv_def] at ih
      rcases ih with ⟨hinv_st, ⟨leavesA, htreeA, hfaA⟩, ⟨leavesB, htreeB, hfaB⟩⟩
      have hstg_inv := hinv_st stg (hstg_eq ▸ List.getElem_mem hid)
      rw [activeStageInv_def] at hstg_inv
      rcases hstg_inv with ⟨hcapA_pos, hcapB_pos, hst_eq⟩
      dsimp only
      let a₀ := stg.1
      let b₀ := stg.2.1
      let c := stg.2.2.1
      let capA := stg.2.2.2.1
      let capB := stg.2.2.2.2.1
      let iter := stg.2.2.2.2.2.1
      let isAB := decide (capA ≤ capB)
      let capF := if isAB then capA else capB
      let capR := if isAB then capB else capA
      have hF : 0 < capF := by dsimp only [capF, isAB]; split_ifs <;> assumption
      have hFR : capF ≤ capR := by
        dsimp only [capF, capR, isAB]
        by_cases hle : capA ≤ capB
        · simp only [decide_eq_true_eq, ite_eq_left hle]; exact hle
        · simp only [decide_eq_true_eq, ite_eq_right hle]; exact (not_le.mp hle).le
      have hsplit_st : (globalState t).1 =
          (globalState t).1.take t.unpair.1 ++ [stg] ++ (globalState t).1.drop (t.unpair.1 +
            1) := by
        conv_lhs => rw [← List.take_append_drop t.unpair.1 (globalState t).1,
          List.drop_eq_getElem_cons hid, hstg_eq]
        simp [List.append_assoc]
      have hprop := prop_stage c hF hFR
      have hcapF_eq : capF = if capA ≤ capB then capA else capB := by
        dsimp only [capF, isAB]; simp only [decide_eq_true_eq]
      have hcapR_eq : capR = if capA ≤ capB then capB else capA := by
        dsimp only [capR, isAB]; simp only [decide_eq_true_eq]
      have hst_eq' : stg.2.2.2.2.2.2 = stageRun c capF capR iter := by
        rw [hst_eq, ← hcapF_eq, ← hcapR_eq]
      have hexits_eq : (stageStep c capF capR iter stg.2.2.2.2.2.2).2.2.2.2 =
          stageExits c capF capR iter := by
        rw [stageExits_def, hst_eq']
      rw [globalStateInv_def]
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        rw [List.mem_append] at hs
        rcases hs with hs_set | hs_ch
        · rw [List.set_eq_take_append_cons_drop, ite_eq_left hid, List.mem_append,
            List.mem_cons] at hs_set
          rcases hs_set with htake | rfl | hdrop
          · exact hinv_st s (List.mem_of_mem_take htake)
          · rw [stepActiveStage_def]; dsimp only; rw [activeStageInv_def]
            refine ⟨hcapA_pos, hcapB_pos, ?_⟩
            simp only [decide_eq_true_eq]
            rw [stageRun_succ, hst_eq]
          · exact hinv_st s (List.mem_of_mem_drop hdrop)
        · rw [stepActiveStage_def] at hs_ch
          dsimp only at hs_ch
          rw [List.mem_map] at hs_ch
          obtain ⟨ex, hex, rfl⟩ := hs_ch
          have hex' : ex ∈ stageExits c capF capR iter := by
            simpa only [← hcapF_eq, ← hcapR_eq, capF, capR, isAB] using
              (hexits_eq ▸ hex)
          obtain ⟨_, _, _, _, hmin_pos⟩ := hprop.2.1 iter ex hex'
          rw [spawnStage_def]
          cases his : decide (stg.2.2.2.1 ≤ stg.2.2.2.2.1)
          · simp only [Bool.false_eq_true, ↓reduceIte, activeStageInv_def]
            refine ⟨lt_of_lt_of_le hmin_pos (min_le_right _ _),
              lt_of_lt_of_le hmin_pos (min_le_left _ _), ?_⟩
            rw [initStageState_def, stageRun_zero]
          · simp only [↓reduceIte, activeStageInv_def]
            refine ⟨lt_of_lt_of_le hmin_pos (min_le_left _ _),
              lt_of_lt_of_le hmin_pos (min_le_right _ _), ?_⟩
            rw [initStageState_def, stageRun_zero]
      · have hflatA : (globalState t).1.flatMap stageLeavesA =
            ((globalState t).1.take t.unpair.1).flatMap stageLeavesA ++
              stageLeavesA stg ++ ((globalState t).1.drop (t.unpair.1 +
                1)).flatMap stageLeavesA := by
          conv_lhs => rw [hsplit_st, List.flatMap_append, List.flatMap_append,
            List.flatMap_singleton]
        rw [hflatA] at hfaA
        have hperm_next : (((globalState t).1.set t.unpair.1 (stepActiveStage stg).1 ++
            (stepActiveStage stg).2.2.2).flatMap stageLeavesA).Perm
            (((globalState t).1.take t.unpair.1).flatMap stageLeavesA ++
              (stageLeavesA (stepActiveStage stg).1 ++
                (stepActiveStage stg).2.2.2.flatMap stageLeavesA) ++
              ((globalState t).1.drop (t.unpair.1 + 1)).flatMap stageLeavesA) :=
          perm_flatMap_set_append _ hid _ _ stageLeavesA
        by_cases hAB : capA ≤ capB
        · have hAB_eq : (stg.2.2.2.1 ≤ stg.2.2.2.2.1) = True := eq_true hAB
          have hcapF_a : stg.2.2.2.1 = capF :=
            (by rw [hcapF_eq, ite_eq_left hAB] : capF = capA).symm
          have hcapR_b : stg.2.2.2.2.1 = capR :=
            (by rw [hcapR_eq, ite_eq_left hAB] : capR = capB).symm
          have hstA : stageLeavesA stg =
              (stageFMinus c capF capR iter).map (shiftLeaf a₀ (stageEtaF capF)) := by
            rw [stageLeavesA_def, ite_eq_left hAB]
            simp only [hcapF_a, hst_eq', stageFMinus_def]
            rfl
          have hstA' : stageLeavesA (stepActiveStage stg).1 =
              (stageFMinus c capF capR (iter + 1)).map (shiftLeaf a₀ (stageEtaF capF)) := by
            rw [stepActiveStage_def, stageLeavesA_def]
            dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            simp only [hcapF_a, hcapR_b, hst_eq', stageFMinus_def, stageRun_succ]
            rfl
          have hemA : (stepActiveStage stg).2.1 =
              (stageEmitsF c capF capR iter).map (shiftEmit a₀ (stageEtaF capF)) := by
            rw [stepActiveStage_def]; dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            simp only [hcapF_a, hcapR_b, hst_eq', stageEmitsF_def]
            rfl
          have hchA_eq : (stepActiveStage stg).2.2.2.flatMap stageLeavesA =
              (stageExits c capF capR iter).map
                (fun ex ↦ (a₀ ++ ex.1, stringAssign ex.2.2.1, ex.2.2.2.1)) := by
            rw [stepActiveStage_def]; dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            rw [List.flatMap_map]
            simp only [stageLeavesA_spawnStage, decide_eq_true_eq, ↓reduceIte]
            simp only [hcapF_a, hcapR_b, hst_eq']
            rw [← stageExits_def]
            exact flatMap_singleton_fn _ _
          have hchA : List.Forall₂ LeafMatches
              ((stageFCirc c capF capR iter).map (shiftLeaf a₀ (stageEtaF capF)))
              ((stepActiveStage stg).2.2.2.flatMap stageLeavesA) := by
            rw [hchA_eq]
            have hfa := stageFCirc_forall₂_stageExits c hF hFR iter
            rw [List.forall₂_iff_get] at hfa ⊢
            refine ⟨by simpa using hfa.1, fun i h₁ h₂ ↦ ?_⟩
            have hi := hfa.2 i (by simpa using h₁) (by simpa using h₂)
            rw [leafMatches_def]
            simp only [List.get_eq_getElem, List.getElem_map, shiftLeaf_def] at hi ⊢
            refine ⟨by rw [hi.1], hi.2.2, (assignEquiv_def _ _).mpr
              ⟨((assignEquiv_def _ _).mp hi.2.1).2, ((assignEquiv_def _ _).mp hi.2.1).1⟩⟩
          rw [hstA] at hfaA
          obtain ⟨leavesA', htreeA', hfaA'⟩ := stageLeaves_step_F a₀ c hF hFR iter htreeA hfaA hchA
          obtain ⟨leavesA'', hpermA'', hfaA''⟩ := forall₂_of_perm_left hperm_next
            (by rw [hstA']; exact hfaA')
          rw [← hemA] at htreeA'
          exact ⟨leavesA'', htreeA'.perm hpermA'' List.Perm.rfl, hfaA''⟩
        · have hAB_eq : (stg.2.2.2.1 ≤ stg.2.2.2.2.1) = False := eq_false hAB
          have hcapF_b : stg.2.2.2.2.1 = capF :=
            (by rw [hcapF_eq, ite_eq_right hAB] : capF = capB).symm
          have hcapR_a : stg.2.2.2.1 = capR :=
            (by rw [hcapR_eq, ite_eq_right hAB] : capR = capA).symm
          have hstA : stageLeavesA stg =
              (stageRMinus c capF capR iter).map (shiftLeaf a₀ (stageEtaR capR)) := by
            rw [stageLeavesA_def, ite_eq_right hAB]
            simp only [hcapR_a, hst_eq', stageRMinus_def]
            rfl
          have hstA' : stageLeavesA (stepActiveStage stg).1 =
              (stageRMinus c capF capR (iter + 1)).map (shiftLeaf a₀ (stageEtaR capR)) := by
            rw [stepActiveStage_def, stageLeavesA_def]
            dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            simp only [hcapF_b, hcapR_a, hst_eq', stageRMinus_def, stageRun_succ]
            rfl
          have hemA : (stepActiveStage stg).2.1 =
              (stageEmitsR c capF capR iter).map (shiftEmit a₀ (stageEtaR capR)) := by
            rw [stepActiveStage_def]; dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            simp only [hcapF_b, hcapR_a, hst_eq', stageEmitsR_def]
            rfl
          have hchA_eq : (stepActiveStage stg).2.2.2.flatMap stageLeavesA =
              (stageExits c capF capR iter).map
                (fun ex ↦ (a₀ ++ ex.2.1, stringAssign ex.2.2.1, ex.2.2.2.2)) := by
            rw [stepActiveStage_def]; dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            rw [List.flatMap_map]
            simp only [stageLeavesA_spawnStage, decide_eq_true_eq, ↓reduceIte]
            simp only [hcapF_b, hcapR_a, hst_eq']
            rw [← stageExits_def]
            exact flatMap_singleton_fn _ _
          obtain ⟨rList, hrPerm, hfa_r⟩ := stageRCirc_forall₂_stageExits c hF hFR iter
          have hchA : List.Forall₂ LeafMatches (rList.map (shiftLeaf a₀ (stageEtaR capR)))
              ((stepActiveStage stg).2.2.2.flatMap stageLeavesA) := by
            rw [hchA_eq, List.forall₂_iff_get]
            rw [List.forall₂_iff_get] at hfa_r
            refine ⟨by simpa using hfa_r.1, fun i h₁ h₂ ↦ ?_⟩
            have hi := hfa_r.2 i (by simpa using h₁) (by simpa using h₂)
            rw [leafMatches_def]
            simp only [List.get_eq_getElem, List.getElem_map, shiftLeaf_def] at hi ⊢
            refine ⟨by rw [hi.1], hi.2.2, (assignEquiv_def _ _).mpr
              ⟨((assignEquiv_def _ _).mp hi.2.1).2, ((assignEquiv_def _ _).mp hi.2.1).1⟩⟩
          rw [hstA] at hfaA
          obtain ⟨leavesA', htreeA', hfaA'⟩ :=
            stageLeaves_step_R a₀ c hF hFR iter hrPerm htreeA hfaA hchA
          obtain ⟨leavesA'', hpermA'', hfaA''⟩ := forall₂_of_perm_left hperm_next
            (by rw [hstA']; exact hfaA')
          rw [← hemA] at htreeA'
          exact ⟨leavesA'', htreeA'.perm hpermA'' List.Perm.rfl, hfaA''⟩
      · have hflatB : (globalState t).1.flatMap stageLeavesB =
            ((globalState t).1.take t.unpair.1).flatMap stageLeavesB ++
              stageLeavesB stg ++ ((globalState t).1.drop (t.unpair.1 +
                1)).flatMap stageLeavesB := by
          conv_lhs => rw [hsplit_st, List.flatMap_append, List.flatMap_append,
            List.flatMap_singleton]
        rw [hflatB] at hfaB
        have hperm_next : (((globalState t).1.set t.unpair.1 (stepActiveStage stg).1 ++
            (stepActiveStage stg).2.2.2).flatMap stageLeavesB).Perm
            (((globalState t).1.take t.unpair.1).flatMap stageLeavesB ++
              (stageLeavesB (stepActiveStage stg).1 ++
                (stepActiveStage stg).2.2.2.flatMap stageLeavesB) ++
              ((globalState t).1.drop (t.unpair.1 + 1)).flatMap stageLeavesB) :=
          perm_flatMap_set_append _ hid _ _ stageLeavesB
        by_cases hAB : capA ≤ capB
        · have hAB_eq : (stg.2.2.2.1 ≤ stg.2.2.2.2.1) = True := eq_true hAB
          have hcapF_a : stg.2.2.2.1 = capF :=
            (by rw [hcapF_eq, ite_eq_left hAB] : capF = capA).symm
          have hcapR_b : stg.2.2.2.2.1 = capR :=
            (by rw [hcapR_eq, ite_eq_left hAB] : capR = capB).symm
          have hstB : stageLeavesB stg =
              (stageRMinus c capF capR iter).map (shiftLeaf b₀ (stageEtaR capR)) := by
            rw [stageLeavesB_def, ite_eq_left hAB]
            simp only [hcapR_b, hst_eq', stageRMinus_def]
            rfl
          have hstB' : stageLeavesB (stepActiveStage stg).1 =
              (stageRMinus c capF capR (iter + 1)).map (shiftLeaf b₀ (stageEtaR capR)) := by
            rw [stepActiveStage_def, stageLeavesB_def]
            dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            simp only [hcapF_a, hcapR_b, hst_eq', stageRMinus_def, stageRun_succ]
            rfl
          have hemB : (stepActiveStage stg).2.2.1 =
              (stageEmitsR c capF capR iter).map (shiftEmit b₀ (stageEtaR capR)) := by
            rw [stepActiveStage_def]; dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            simp only [hcapF_a, hcapR_b, hst_eq', stageEmitsR_def]
            rfl
          have hchB_eq : (stepActiveStage stg).2.2.2.flatMap stageLeavesB =
              (stageExits c capF capR iter).map
                (fun ex ↦ (b₀ ++ ex.2.1, stringAssign ex.2.2.1, ex.2.2.2.2)) := by
            rw [stepActiveStage_def]; dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            rw [List.flatMap_map]
            simp only [stageLeavesB_spawnStage, decide_eq_true_eq, ↓reduceIte]
            simp only [hcapF_a, hcapR_b, hst_eq']
            rw [← stageExits_def]
            exact flatMap_singleton_fn _ _
          obtain ⟨rList, hrPerm, hfa_r⟩ := stageRCirc_forall₂_stageExits c hF hFR iter
          have hchB : List.Forall₂ LeafMatches (rList.map (shiftLeaf b₀ (stageEtaR capR)))
              ((stepActiveStage stg).2.2.2.flatMap stageLeavesB) := by
            rw [hchB_eq, List.forall₂_iff_get]
            rw [List.forall₂_iff_get] at hfa_r
            refine ⟨by simpa using hfa_r.1, fun i h₁ h₂ ↦ ?_⟩
            have hi := hfa_r.2 i (by simpa using h₁) (by simpa using h₂)
            rw [leafMatches_def]
            simp only [List.get_eq_getElem, List.getElem_map, shiftLeaf_def] at hi ⊢
            refine ⟨by rw [hi.1], hi.2.2, (assignEquiv_def _ _).mpr
              ⟨((assignEquiv_def _ _).mp hi.2.1).2, ((assignEquiv_def _ _).mp hi.2.1).1⟩⟩
          rw [hstB] at hfaB
          obtain ⟨leavesB', htreeB', hfaB'⟩ :=
            stageLeaves_step_R b₀ c hF hFR iter hrPerm htreeB hfaB hchB
          obtain ⟨leavesB'', hpermB'', hfaB''⟩ := forall₂_of_perm_left hperm_next
            (by rw [hstB']; exact hfaB')
          rw [← hemB] at htreeB'
          exact ⟨leavesB'', htreeB'.perm hpermB'' List.Perm.rfl, hfaB''⟩
        · have hAB_eq : (stg.2.2.2.1 ≤ stg.2.2.2.2.1) = False := eq_false hAB
          have hcapF_b : stg.2.2.2.2.1 = capF :=
            (by rw [hcapF_eq, ite_eq_right hAB] : capF = capB).symm
          have hcapR_a : stg.2.2.2.1 = capR :=
            (by rw [hcapR_eq, ite_eq_right hAB] : capR = capA).symm
          have hstB : stageLeavesB stg =
              (stageFMinus c capF capR iter).map (shiftLeaf b₀ (stageEtaF capF)) := by
            rw [stageLeavesB_def, ite_eq_right hAB]
            simp only [hcapF_b, hst_eq', stageFMinus_def]
            rfl
          have hstB' : stageLeavesB (stepActiveStage stg).1 =
              (stageFMinus c capF capR (iter + 1)).map (shiftLeaf b₀ (stageEtaF capF)) := by
            rw [stepActiveStage_def, stageLeavesB_def]
            dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            simp only [hcapF_b, hcapR_a, hst_eq', stageFMinus_def, stageRun_succ]
            rfl
          have hemB : (stepActiveStage stg).2.2.1 =
              (stageEmitsF c capF capR iter).map (shiftEmit b₀ (stageEtaF capF)) := by
            rw [stepActiveStage_def]; dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            simp only [hcapF_b, hcapR_a, hst_eq', stageEmitsF_def]
            rfl
          have hchB_eq : (stepActiveStage stg).2.2.2.flatMap stageLeavesB =
              (stageExits c capF capR iter).map
                (fun ex ↦ (b₀ ++ ex.1, stringAssign ex.2.2.1, ex.2.2.2.1)) := by
            rw [stepActiveStage_def]; dsimp only
            simp only [decide_eq_true_eq, hAB_eq, ↓reduceIte]
            rw [List.flatMap_map]
            simp only [stageLeavesB_spawnStage, decide_eq_true_eq, ↓reduceIte]
            simp only [hcapF_b, hcapR_a, hst_eq']
            rw [← stageExits_def]
            exact flatMap_singleton_fn _ _
          have hchB : List.Forall₂ LeafMatches
              ((stageFCirc c capF capR iter).map (shiftLeaf b₀ (stageEtaF capF)))
              ((stepActiveStage stg).2.2.2.flatMap stageLeavesB) := by
            rw [hchB_eq]
            have hfa := stageFCirc_forall₂_stageExits c hF hFR iter
            rw [List.forall₂_iff_get] at hfa ⊢
            refine ⟨by simpa using hfa.1, fun i h₁ h₂ ↦ ?_⟩
            have hi := hfa.2 i (by simpa using h₁) (by simpa using h₂)
            rw [leafMatches_def]
            simp only [List.get_eq_getElem, List.getElem_map, shiftLeaf_def] at hi ⊢
            refine ⟨by rw [hi.1], hi.2.2, (assignEquiv_def _ _).mpr
              ⟨((assignEquiv_def _ _).mp hi.2.1).2, ((assignEquiv_def _ _).mp hi.2.1).1⟩⟩
          rw [hstB] at hfaB
          obtain ⟨leavesB', htreeB', hfaB'⟩ := stageLeaves_step_F b₀ c hF hFR iter htreeB hfaB hchB
          obtain ⟨leavesB'', hpermB'', hfaB''⟩ := forall₂_of_perm_left hperm_next
            (by rw [hstB']; exact hfaB')
          rw [← hemB] at htreeB'
          exact ⟨leavesB'', htreeB'.perm hpermB'' List.Perm.rfl, hfaB''⟩

lemma exists_step_of_stage {t₀ id : ℕ} (hid : id < (globalState t₀).1.length) :
    ∀ k : ℕ, ∃ t ≥ t₀, ∃ hlen : id < (globalState t).1.length,
      ((globalState t).1[id]'hlen).2.2.2.2.2.1 = (globalState t₀).1[id].2.2.2.2.2.1 + k ∧
      t.unpair.1 = id := by
  have hnext : ∀ t₁ : ℕ, ∀ hid₁ : id < (globalState t₁).1.length,
      ∃ tStar ≥ t₁, ∃ hlen : id < (globalState tStar).1.length,
        ((globalState tStar).1[id]'hlen).2.2.2.2.2.1 =
          ((globalState t₁).1[id]'hid₁).2.2.2.2.2.1 ∧
        tStar.unpair.1 = id := by
    intro t₁ hid₁
    have hex : ∃ t : ℕ, t₁ ≤ t ∧ t.unpair.1 = id :=
      ⟨Nat.pair id t₁, Nat.right_le_pair id t₁, congrArg Prod.fst (Nat.unpair_pair id t₁)⟩
    classical
    let tStar := Nat.find hex
    have ht_spec := Nat.find_spec hex
    have hconst : ∀ s : ℕ, t₁ ≤ s → s ≤ tStar →
        ∃ hs : id < (globalState s).1.length,
          ((globalState s).1[id]'hs).2.2.2.2.2.1 =
            ((globalState t₁).1[id]'hid₁).2.2.2.2.2.1 := by
      intro s hs1 hs2
      induction s with
      | zero =>
        obtain rfl : t₁ = 0 := by omega
        exact ⟨hid₁, rfl⟩
      | succ s ih =>
        by_cases hlt : s < t₁
        · have heq : s + 1 = t₁ := by omega
          subst heq
          exact ⟨hid₁, rfl⟩
        · obtain ⟨hs_len, hs_it⟩ := ih (not_lt.mp hlt) (Nat.le_of_succ_le hs2)
          have hs_ne : s.unpair.1 ≠ id := fun hbad ↦
            Nat.find_min hex (Nat.lt_of_succ_le hs2) ⟨not_lt.mp hlt, hbad⟩
          have hs_len' : id < (globalState (s + 1)).1.length :=
            (globalState_stages_prefix_of_lt (Nat.le_succ s) hs_len).1
          refine ⟨hs_len', ?_⟩
          have hgs : globalState (s + 1) = globalStep s (globalState s) := globalState_succ s
          rcases hopt : (globalState s).1[s.unpair.1]? with _ | stg
          · have h1 : (globalState (s + 1)).1 = (globalState s).1 := by
              rw [hgs, globalStep_def, hopt]
            have hget : (globalState (s + 1)).1[id]'hs_len' = (globalState s).1[id]'hs_len := by
              simp only [h1]
            rw [hget]
            exact hs_it
          · have h1 : (globalState (s + 1)).1 =
                (globalState s).1.set s.unpair.1 (stepActiveStage stg).1 ++
                  (stepActiveStage stg).2.2.2 := by
              rw [hgs, globalStep_def, hopt]
            have hset_len :
                id < ((globalState s).1.set s.unpair.1 (stepActiveStage stg).1).length := by
              rw [List.length_set]; exact hs_len
            have hget : (globalState (s + 1)).1[id]'hs_len' =
                ((globalState s).1.set s.unpair.1 (stepActiveStage stg).1)[id]'hset_len := by
              simp only [h1]
              exact List.getElem_append_left hset_len
            rw [hget, List.getElem_set_ne hs_ne hset_len]
            exact hs_it
    exact ⟨tStar, ht_spec.1, (hconst tStar ht_spec.1 le_rfl).1,
      (hconst tStar ht_spec.1 le_rfl).2, ht_spec.2⟩
  intro k
  induction k with
  | zero =>
    simpa using hnext t₀ hid
  | succ k ih =>
    obtain ⟨t, ht0, hlen, hit, hunp⟩ := ih
    have hstep1_len : id < (globalState (t + 1)).1.length :=
      (globalState_stages_prefix_of_lt (Nat.le_succ t) hlen).1
    have hstep1_it : ((globalState (t + 1)).1[id]'hstep1_len).2.2.2.2.2.1 =
        (globalState t₀).1[id].2.2.2.2.2.1 + (k + 1) := by
      have hgs : globalState (t + 1) = globalStep t (globalState t) := globalState_succ t
      have hopt : (globalState t).1[t.unpair.1]? = some (globalState t).1[id] := by
        rw [hunp]; exact List.getElem?_eq_getElem hlen
      have h1 : (globalState (t + 1)).1 =
          (globalState t).1.set t.unpair.1 (stepActiveStage (globalState t).1[id]).1 ++
            (stepActiveStage (globalState t).1[id]).2.2.2 := by
        rw [hgs, globalStep_def, hopt]
      have hset_len : id <
          ((globalState t).1.set t.unpair.1 (stepActiveStage (globalState t).1[id]).1).length := by
        rw [List.length_set]; exact hlen
      have hget_eq : (globalState (t + 1)).1[id]'hstep1_len =
          ((globalState t).1.set t.unpair.1
            (stepActiveStage (globalState t).1[id]).1)[id]'hset_len := by
        simp only [h1]
        exact List.getElem_append_left hset_len
      have hself : ((globalState t).1.set t.unpair.1
          (stepActiveStage (globalState t).1[id]).1)[id]'hset_len =
          (stepActiveStage (globalState t).1[id]).1 := by
        have h' := List.getElem_set_self (l := (globalState t).1)
          (i := t.unpair.1) (a := (stepActiveStage (globalState t).1[id]).1) (by
            rw [List.length_set, hunp]; exact hlen)
        simp [hunp] at h' ⊢
      rw [hget_eq, hself, stepActiveStage_def]
      dsimp only
      omega
    obtain ⟨t', ht'1, hlen', hit', hunp'⟩ := hnext (t + 1) hstep1_len
    exact ⟨t', ht0.trans (Nat.le_succ t |>.trans ht'1), hlen', hit'.trans hstep1_it, hunp'⟩

private lemma LeafExpansion.length_eq {root : StageLeaf} {leaves : List StageLeaf}
    {emits : List BetEmit} (h : LeafExpansion root leaves emits) :
    ∀ l ∈ leaves, l.2.1.length + root.1.length = root.2.1.length + l.1.length := by
  induction h with
  | leaf r =>
    intro l hl; rw [List.mem_singleton.mp hl]
  | branch _ _ _ _ _ _ hlp _ ih0 ih1 =>
    intro l hl
    rcases List.mem_append.mp (hlp.mem_iff.mp hl) with h0 | h1
    · have h := ih0 l h0
      dsimp only at h ⊢
      simp only [List.length_append, List.length_singleton] at h
      omega
    · have h := ih1 l h1
      dsimp only at h ⊢
      simp only [List.length_append, List.length_singleton] at h
      omega

lemma stageExit_strict_len (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) {ex : StageExit} (hex : ex ∈ stageExits c capF capR n) :
    0 < ex.1.length ∧ 0 < ex.2.1.length := by
  have hlenF : ∀ k : ℕ, ∀ f ∈ stageFMinus c capF capR k, f.2.1.length = c.length + f.1.length := by
    intro k
    induction k with
    | zero =>
      intro f hf; rw [stageFMinus_zero, List.mem_singleton] at hf; subst hf
      simp [length_stringAssign]
    | succ k ih =>
      intro f hf
      have hstep := stageStep_leafExpansion_F c hF hFR k
      have hmem := hstep.2.1.symm.mem_iff.mp (List.mem_append_left _ hf)
      obtain ⟨l, hl, hfl⟩ := List.mem_flatMap.mp hmem
      have hle := (hstep.1 l hl).length_eq f hfl
      have hih := ih l hl
      omega
  have hlenR : ∀ k : ℕ, ∀ r ∈ stageRMinus c capF capR k, r.2.1.length = c.length + r.1.length := by
    intro k
    induction k with
    | zero =>
      intro r hr; rw [stageRMinus_zero, List.mem_singleton] at hr; subst hr
      simp [length_stringAssign]
    | succ k ih =>
      intro r hr
      have hstep := stageStep_leafExpansion_R c hF hFR k
      have hmem := hstep.2.1.symm.mem_iff.mp (List.mem_append_left _ hr)
      obtain ⟨l, hl, hrl⟩ := List.mem_flatMap.mp hmem
      have hle := (hstep.1 l hl).length_eq r hrl
      have hih := ih l hl
      omega
  obtain ⟨fCirc, hfCirc, rCirc, hrCirc, hex_eq, _, hlen_c, heqv_f, heqv_r, _⟩ :=
    (lemma_FR_exit_seqs c hF hFR n).2.2.2.2 ex hex
  have hstepF := stageStep_leafExpansion_F c hF hFR n
  have hf_flat := hstepF.2.1.symm.mem_iff.mp (List.mem_append_right _ hfCirc)
  obtain ⟨lf, hlf, hflf⟩ := List.mem_flatMap.mp hf_flat
  have hfc_len : fCirc.2.1.length = c.length + fCirc.1.length := by
    have := (hstepF.1 lf hlf).length_eq fCirc hflf
    have := hlenF n lf hlf
    omega
  have hstepR := stageStep_leafExpansion_R c hF hFR n
  have hr_flat := hstepR.2.1.symm.mem_iff.mp (List.mem_append_right _ hrCirc)
  obtain ⟨lr, hlr, hrlr⟩ := List.mem_flatMap.mp hr_flat
  have hrc_len : rCirc.2.1.length = c.length + rCirc.1.length := by
    have := (hstepR.1 lr hlr).length_eq rCirc hrlr
    have := hlenR n lr hlr
    omega
  have hsubF : assignPos (stringAssign ex.2.2.1) ⊆ assignPos fCirc.2.1 := fun p hp ↦
    heqv_f.mem_assignPos_iff.mpr hp
  have hlen_subF := (nodup_assignPos_stringAssign ex.2.2.1).length_le_of_subset hsubF
  have hsubR : assignPos (stringAssign ex.2.2.1) ⊆ assignPos rCirc.2.1 := fun p hp ↦
    heqv_r.mem_assignPos_iff.mpr hp
  have hlen_subR := (nodup_assignPos_stringAssign ex.2.2.1).length_le_of_subset hsubR
  simp only [assignPos_def, List.length_map, length_stringAssign] at hlen_subF hlen_subR
  have hex1 : ex.1 = fCirc.1 := by rw [hex_eq]
  have hex2 : ex.2.1 = rCirc.1 := by rw [hex_eq]
  rw [hex1, hex2]
  omega


end GlobalTreeInvariant

end Papers.arxiv_2610_13585
