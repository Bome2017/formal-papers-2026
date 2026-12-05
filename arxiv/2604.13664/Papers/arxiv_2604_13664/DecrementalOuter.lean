module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Maintenance of Loop Nesting Forests in Reducible Flow Graphs", arXiv:2604.13664,
   https://arxiv.org/abs/2604.13664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13664.FlowGraph
public import Papers.arxiv_2604_13664.DFSTree
public import Papers.arxiv_2604_13664.LoopNesting
public import Papers.arxiv_2604_13664.Defs
public import Papers.arxiv_2604_13664.Incremental
public import Papers.arxiv_2604_13664.DecrementalHelpers

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Decremental Inner BFS and Outer Loop Invariants (`arXiv:2604.13664`, Algorithm 3)

This module proves the `findLoopHead` natural-loop equivalence, the soundness and completeness of
`decInnerBFS`, and the multi-level invariant of `decOuterLoop` used in the proof of **Theorem 4.3**
(`removeEdgeLNF_correct`).

## Main results

* `Papers.arxiv_2604_13664.flh_mem_naturalLoop_iff`: equivalence between `w` and
  `findLoopHead state₀.loopHeaders isAnc cardV w h` for membership in any `D`-ancestor loop of `h`.
* `Papers.arxiv_2604_13664.flh_eq_of_not_isAnc`: exact characterization of `findLoopHead` when
  climbing from inside a non-ancestor sub-loop `q` whose parent is a `D`-ancestor of `h`.
* `Papers.arxiv_2604_13664.flh_lh_eq_of_mem_naturalLoop`: lifting any proper member of
  `naturalLoop G₀ D₀ h` yields a direct child of `h` in `state₀.loopHeaders`.
* `Papers.arxiv_2604_13664.decOuterLoop_spec`: full exit invariant of `decOuterLoop`.
-/

public section

namespace Papers.arxiv_2604_13664

section DecrementalOuter

variable {V : Type*}

/-- Universal equivalence between `w` and
`findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h` for membership in any `D`-ancestor
loop `g` of `h`. -/
theorem flh_mem_naturalLoop_iff [Fintype V]
    {G₀ : Digraph V} {r x y h : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (hmin_aff : ∀ g : V, (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
      IsLoopAncestor state₀ g h)
    {isAnc : V → V → Bool} (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (w : V) :
    let u := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h
    IsLoopAncestor state₀ u w ∧
      (u ≠ w → ¬ IsTreeAncestor D.tree u h ∧
        naturalLoop (deleteEdge G₀ x y) D u = naturalLoop G₀ D₀ u ∧
        w ∈ naturalLoop (deleteEdge G₀ x y) D u) ∧
      ∀ g : V, IsTreeAncestor D.tree g h →
        (w ∈ naturalLoop (deleteEdge G₀ x y) D g ↔ u ∈ naturalLoop (deleteEdge G₀ x y) D g) := by
  let G := deleteEdge G₀ x y
  have hle : G ≤ G₀ := deleteEdge_le G₀ x y
  have hred : IsReducible G r := hred₀.anti hle
  set u := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h
  have hrt_uw : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) u w :=
    findLoopHead_reflTransGen state₀.loopHeaders isAnc (Fintype.card V) w h
  have hanc_uw : IsLoopAncestor state₀ u w := isLoopAncestor_iff.mpr hrt_uw
  have hne_prop : u ≠ w → ¬ IsTreeAncestor D.tree u h ∧
      naturalLoop G D u = naturalLoop G₀ D₀ u ∧ w ∈ naturalLoop G D u := by
    intro hne
    have hna_b : isAnc u h = false :=
      findLoopHead_ne_not_isAnc state₀.loopHeaders isAnc (Fintype.card V) w h hne
    have hna : ¬ IsTreeAncestor D.tree u h := fun ha => by
      rw [(hisAnc u h).mpr ha] at hna_b; cases hna_b
    have hnot_la : ¬ IsLoopAncestor state₀ u h := fun hla =>
      hna (dominates_implies_isTreeAncestor D
        (dominates_mono hle (hval₀.dominates_of_isLoopAncestor hred₀ hla)))
    have hnl_eq : naturalLoop G D u = naturalLoop G₀ D₀ u :=
      (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (fun haff => hnot_la (hmin_aff u haff))).2
    have hbu : HasBackEdge G₀ D₀ u := by
      rcases hrt_uw.cases_head with hEq | ⟨c, huc, _⟩
      · exact absurd hEq hne
      · exact hasBackEdge_of_mem_naturalLoop (hval₀.mem_naturalLoop_of_loopHeader huc).2
    have hw_in0 : w ∈ naturalLoop G₀ D₀ u :=
      hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hbu hanc_uw
    exact ⟨hna, hnl_eq, hnl_eq ▸ hw_in0⟩
  refine ⟨hanc_uw, hne_prop, fun g hgh => ?_⟩
  by_cases huw : u = w
  · rw [huw]
  obtain ⟨hna, _, hw_in_u⟩ := hne_prop huw
  have hug : u ≠ g := fun hEq => hna (hEq ▸ hgh)
  have hg_notin_u : g ∉ naturalLoop G D u := fun hg_u =>
    hna (isTreeAncestor_trans (isTreeAncestor_of_mem_naturalLoop hred hg_u) hgh)
  constructor
  · intro hw_g
    rcases naturalLoop_nested_or_disjoint hG hred D u g with hsub | hsup | hdisj
    · exact hsub (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hw_in_u))
    · exact absurd
        (hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hw_g))) hg_notin_u
    · exact absurd hw_g (Set.disjoint_left.mp hdisj hw_in_u)
  · intro hu_g
    exact (naturalLoop_ssubset_of_mem hG hred hug hu_g).1.subset hw_in_u

/-- If `q` is not a `D`-ancestor of `h`, `q`'s `state₀`-header `p` IS a `D`-ancestor of `h`, and
`q` is a `state₀`-loop-ancestor of `w`, then `findLoopHead` from `w` toward `h` lands exactly on
`q`. -/
theorem flh_eq_of_not_isAnc [Fintype V]
    {G₀ : Digraph V} {r x y h q w : V}
    (hred₀ : IsReducible G₀ r) (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    {isAnc : V → V → Bool} (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (hq_not_anc : ¬ IsTreeAncestor D.tree q h)
    {g : V} (hq_lh : state₀.loopHeaders q = some g) (hg_anc : IsTreeAncestor D.tree g h)
    (hrt_qw : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) q w) :
    findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h = q := by
  have hpre_lh : ∀ z a : V, state₀.loopHeaders z = some a → D.pre a < D.pre z :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
  have hanc_lh : ∀ a b : V, state₀.loopHeaders b = some a → IsTreeAncestor D.tree a b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.1
  have hpre_rt : ∀ {a b : V},
      Relation.ReflTransGen (fun u v => state₀.loopHeaders v = some u) a b → D.pre a ≤ D.pre b := by
    intro a b hrt
    induction hrt with
    | refl => exact le_rfl
    | tail _ hs ih => exact le_trans ih (le_of_lt (hpre_lh _ _ hs))
  have hanc_rt : ∀ {a b : V},
      Relation.ReflTransGen (fun u v => state₀.loopHeaders v = some u) a b →
      IsTreeAncestor D.tree a b := by
    intro a b hrt
    induction hrt with
    | refl => exact isTreeAncestor_refl D.tree a
    | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
  have hrt_w'w := findLoopHead_reflTransGen state₀.loopHeaders isAnc (Fintype.card V) w h
  rcases functional_reflTransGen_total state₀.loopHeaders hrt_qw hrt_w'w with h1 | h2
  · rcases h1.cases_tail with hEq | ⟨a, hqa, haw'⟩
    · exact hEq
    · exfalso
      have hstop := findLoopHead_stop_card state₀.loopHeaders isAnc D.pre hpre_lh w h
      rw [haw'] at hstop
      exact hq_not_anc (isTreeAncestor_trans (hanc_rt hqa) ((hisAnc a h).mp hstop))
  · rcases h2.cases_tail with hEq | ⟨a, hwa, haq⟩
    · exact hEq.symm
    · exfalso
      rw [hq_lh, Option.some.injEq] at haq; subst haq
      have hne_w' : findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h ≠ w := by
        intro hEq; rw [hEq] at hwa
        have hlt := hpre_lh q g hq_lh
        have h1 := hpre_rt hwa
        have h2 := hpre_rt hrt_qw
        omega
      have hna := findLoopHead_ne_not_isAnc state₀.loopHeaders isAnc (Fintype.card V) w h hne_w'
      rw [(hisAnc _ h).mpr (isTreeAncestor_trans (hanc_rt hwa) hg_anc)] at hna; cases hna

/-- Lifting any proper member `z ∈ naturalLoop G₀ D₀ h \ {h}` via `findLoopHead` lands on a
direct child of `h` in `state₀.loopHeaders`. -/
theorem flh_lh_eq_of_mem_naturalLoop [Fintype V]
    {G₀ : Digraph V} {r x y h z : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    {isAnc : V → V → Bool} (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (hz_in : z ∈ naturalLoop G₀ D₀ h) (hz_ne : z ≠ h) :
    state₀.loopHeaders (findLoopHead state₀.loopHeaders isAnc (Fintype.card V) z h) = some h := by
  have hpre_lh : ∀ a b : V, state₀.loopHeaders a = some b → D.pre b < D.pre a :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
  have hanc_lh : ∀ a b : V, state₀.loopHeaders b = some a → IsTreeAncestor D.tree a b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.1
  have hpre_rt : ∀ {a b : V},
      Relation.ReflTransGen (fun u v => state₀.loopHeaders v = some u) a b → D.pre a ≤ D.pre b := by
    intro a b hrt
    induction hrt with
    | refl => exact le_rfl
    | tail _ hs ih => exact le_trans ih (le_of_lt (hpre_lh _ _ hs))
  have hanc_rt : ∀ {a b : V},
      Relation.ReflTransGen (fun u v => state₀.loopHeaders v = some u) a b →
      IsTreeAncestor D.tree a b := by
    intro a b hrt
    induction hrt with
    | refl => exact isTreeAncestor_refl D.tree a
    | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
  have hrt_hz : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) h z :=
    isLoopAncestor_iff.mp ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
      (hasBackEdge_of_mem_naturalLoop hz_in)).mp hz_in)
  have hrt_vz := findLoopHead_reflTransGen state₀.loopHeaders isAnc (Fintype.card V) z h
  have hstop := findLoopHead_stop_card state₀.loopHeaders isAnc D.pre hpre_lh z h
  have hv_ne_h : findLoopHead state₀.loopHeaders isAnc (Fintype.card V) z h ≠ h :=
    findLoopHead_ne_of_ne state₀.loopHeaders isAnc
      (fun u => (hisAnc u u).mpr (isTreeAncestor_refl D.tree u)) (Fintype.card V) z h hz_ne
  rcases functional_reflTransGen_total state₀.loopHeaders hrt_hz hrt_vz with h1 | h2
  · rcases h1.cases_tail with hEq | ⟨p, hhp, hpv⟩
    · exact absurd hEq hv_ne_h
    · rw [hpv] at hstop
      have hpeq : p = h :=
        isTreeAncestor_antisymm D.arborescence ((hisAnc p h).mp hstop) (hanc_rt hhp)
      rwa [hpeq] at hpv
  · exfalso
    have hv_ne_z : findLoopHead state₀.loopHeaders isAnc (Fintype.card V) z h ≠ z := by
      intro hEq; rw [hEq] at h2
      rcases h2.cases_head with hEq' | ⟨c, hzc, hch⟩
      · exact hz_ne hEq'
      · have hlt := hpre_lh c z hzc
        have h1 := hpre_rt hch
        have h2' := hpre_rt hrt_hz
        omega
    have hna := findLoopHead_ne_not_isAnc state₀.loopHeaders isAnc (Fintype.card V) z h hv_ne_z
    rw [(hisAnc _ h).mpr (hanc_rt h2)] at hna; cases hna

private lemma decInnerBFS_sound_naturalLoop [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y h h_j : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (hmin_aff : ∀ g : V, (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
      IsLoopAncestor state₀ g h)
    {preds : V → List V} (hpreds : ∀ v w : V, w ∈ preds v ↔ (deleteEdge G₀ x y).Adj w v)
    {isAnc : V → V → Bool} (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    {j : ℕ} (hj : chainAt state₀.loopHeaders h j = some h_j)
    (hanc_hj_h : IsTreeAncestor D.tree h_j h) :
    ∀ (fuel : ℕ) (wl : List V) (lh : V → Option V) (body worklist : List V) (steps pc : ℕ),
      (∀ u ∈ wl, u ∈ naturalLoop (deleteEdge G₀ x y) D h_j ∧
        (lh u = some h ∨ lh u = some h_j)) →
      (∀ u : V, lh u ≠ state₀.loopHeaders u →
        state₀.loopHeaders u = some h ∧
          (lh u = none ∨ ∃ g : V, lh u = some g ∧ isAnc g h = true)) →
      let (_, body', _, _, _) :=
        decInnerBFS preds isAnc (Fintype.card V) h h_j fuel wl lh body worklist steps pc
      ∀ u ∈ body', u ∉ body → u ∈ naturalLoop (deleteEdge G₀ x y) D h_j
  | 0, _, _, _, _, _, _, _, _ => fun _ hu hnot => absurd hu hnot
  | _ + 1, [], _, _, _, _, _, _, _ => fun _ hu hnot => absurd hu hnot
  | k + 1, v :: rest, lh, body, worklist, steps, pc, hwl, hcongr => by
    let G := deleteEdge G₀ x y
    have hpre_lh : ∀ a b : V, state₀.loopHeaders b = some a → D.pre a < D.pre b :=
      fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
    have hpre_hj_h : D.pre h_j ≤ D.pre h := by
      have hrt := chainAt_reflTransGen hj
      clear * - hrt hpre_lh
      induction hrt with
      | refl => exact le_rfl
      | tail _ hs ih => exact le_trans ih (le_of_lt (hpre_lh _ _ hs))
    rw [decInnerBFS_cons]
    dsimp only
    have hv := hwl v List.mem_cons_self
    set lh₁ := Function.update lh v (some h_j)
    set body₁ := if v ∈ body then body else v :: body
    have hcongr₁ : ∀ u : V, lh₁ u ≠ state₀.loopHeaders u →
        state₀.loopHeaders u = some h ∧
          (lh₁ u = none ∨ ∃ g : V, lh₁ u = some g ∧ isAnc g h = true) := by
      intro u hu
      by_cases huv : u = v
      · subst huv
        dsimp only [lh₁] at hu ⊢; rw [Function.update_self] at hu ⊢
        refine ⟨?_, Or.inr ⟨h_j, rfl, (hisAnc h_j h).mpr hanc_hj_h⟩⟩
        rcases hv.2 with h1 | h2
        · by_cases heq : lh u = state₀.loopHeaders u
          · exact heq.symm.trans h1
          · exact (hcongr u heq).1
        · by_cases heq : lh u = state₀.loopHeaders u
          · exact absurd (heq.symm.trans h2).symm hu
          · exact (hcongr u heq).1
      · dsimp only [lh₁] at hu ⊢; rw [Function.update_of_ne huv] at hu ⊢
        exact hcongr u hu
    have hrefl : isAnc h h = true := (hisAnc h h).mpr (isTreeAncestor_refl D.tree h)
    have hflh_eq : ∀ w : V,
        findLoopHead lh₁ isAnc (Fintype.card V) w h =
          findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h :=
      fun w => findLoopHead_congr_of_stop hrefl hcongr₁ (Fintype.card V) w
    have hv_ne_hj : v ≠ h_j := by
      intro hEq; subst hEq
      have hlh_orig : state₀.loopHeaders v = some h ∨ state₀.loopHeaders v = some v := by
        by_cases heq : lh v = state₀.loopHeaders v
        · rw [← heq]; exact hv.2
        · exact Or.inl (hcongr v heq).1
      rcases hlh_orig with h1 | h2
      · have hlt := hpre_lh h v h1; omega
      · have hlt := hpre_lh v v h2; omega
    have hfold_ok : ∀ (xs wl₀ : List V) (pc₀ : ℕ),
        (∀ u ∈ wl₀, u ∈ naturalLoop G D h_j ∧ (lh₁ u = some h ∨ lh₁ u = some h_j)) →
        (∀ w ∈ xs, G.Adj w v) →
        ∀ u ∈ (xs.foldl (fun (acc : List V × ℕ) w =>
          let (wl, p) := acc
          if w == v || isAnc v w then (wl, p + 1)
          else
            let w' := findLoopHead lh₁ isAnc (Fintype.card V) w h
            if (lh₁ w' == some h || lh₁ w' == some h_j) && !(w' ∈ body₁) && !(w' ∈ wl) then
              (wl ++ [w'], p + 1)
            else (wl, p + 1)) (wl₀, pc₀)).1,
          u ∈ naturalLoop G D h_j ∧ (lh₁ u = some h ∨ lh₁ u = some h_j) := by
      intro xs
      induction xs with
      | nil => intro wl₀ _ h0 _ u hu; exact h0 u hu
      | cons w ws ih =>
        intro wl₀ pc₀ h0 hxs
        dsimp only [List.foldl_cons]
        split_ifs with hskip hcond
        · exact ih wl₀ (pc₀ + 1) h0 (fun a ha => hxs a (List.mem_cons_of_mem w ha))
        · apply ih _ (pc₀ + 1) _ (fun a ha => hxs a (List.mem_cons_of_mem w ha))
          intro u hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact h0 u h1
          · rw [List.mem_singleton.mp h2]
            have hok : lh₁ (findLoopHead lh₁ isAnc (Fintype.card V) w h) = some h ∨
                lh₁ (findLoopHead lh₁ isAnc (Fintype.card V) w h) = some h_j := by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
              exact hcond.1.1
            refine ⟨?_, hok⟩
            have hw_ne_hj : w ≠ h_j := by
              intro hEq; subst hEq
              have hflh_w : findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h = w := by
                have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
                cases hcv : Fintype.card V with
                | zero => omega
                | succ c' =>
                  rw [findLoopHead_succ]
                  cases hlw : state₀.loopHeaders w with
                  | none => rfl
                  | some p =>
                    have hp_anc : IsTreeAncestor D.tree p h :=
                      isTreeAncestor_trans (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hlw).2.2.1
                        hanc_hj_h
                    dsimp only; rw [(hisAnc p h).mpr hp_anc]; simp only [↓reduceIte]
              rw [hflh_eq w, hflh_w] at hok
              have hlh_orig : state₀.loopHeaders w = some h ∨ state₀.loopHeaders w = some w := by
                by_cases heq : lh₁ w = state₀.loopHeaders w
                · rwa [← heq]
                · exact Or.inl (hcongr₁ w heq).1
              rcases hlh_orig with h1 | h2
              · have hlt := hpre_lh h w h1; omega
              · have hlt := hpre_lh w w h2; omega
            have hw_in : w ∈ naturalLoop G D h_j :=
              mem_naturalLoop_of_adj_ne (hxs w List.mem_cons_self) hv.1 hv_ne_hj hw_ne_hj
            rw [hflh_eq w]
            exact ((flh_mem_naturalLoop_iff hG₀ hred₀ hG D₀ D hval₀ hmin_aff hisAnc w).2.2
              h_j hanc_hj_h).mp hw_in
        · exact ih wl₀ (pc₀ + 1) h0 (fun a ha => hxs a (List.mem_cons_of_mem w ha))
    have hrest_ok : ∀ u ∈ rest, u ∈ naturalLoop G D h_j ∧ (lh₁ u = some h ∨ lh₁ u = some h_j) := by
      intro u hu
      have hu0 := hwl u (List.mem_cons_of_mem v hu)
      refine ⟨hu0.1, ?_⟩
      by_cases huv : u = v
      · subst huv; dsimp only [lh₁]; rw [Function.update_self]; exact Or.inr rfl
      · dsimp only [lh₁]; rw [Function.update_of_ne huv]; exact hu0.2
    have hwl₁_ok := hfold_ok (preds v) rest pc hrest_ok (fun w hw => (hpreds v w).mp hw)
    dsimp only at hwl₁_ok
    generalize hfold_eq : (preds v).foldl _ (rest, pc) = foldRes at hwl₁_ok ⊢
    rcases foldRes with ⟨wl₁, pc₁⟩
    dsimp only at hwl₁_ok
    have hih := decInnerBFS_sound_naturalLoop hG₀ hred₀ hG D₀ D hval₀ hmin_aff hpreds hisAnc hj
      hanc_hj_h k wl₁ lh₁ body₁ (worklist.filter (fun z => z != v)) (steps + 1) pc₁ hwl₁_ok hcongr₁
    generalize hrec_eq :
      decInnerBFS preds isAnc (Fintype.card V) h h_j k wl₁ lh₁ body₁ _ _ _ = recRes at hih ⊢
    rcases recRes with ⟨lh', body', worklist', steps', pc'⟩
    dsimp only at hih ⊢
    intro u hu hnot
    by_cases huv : u = v
    · subst huv; exact hv.1
    · apply hih u hu
      dsimp only [body₁]
      split_ifs
      · exact hnot
      · rw [List.mem_cons]; push Not; exact ⟨huv, hnot⟩

private lemma decInnerBFS_complete_U₀ [Fintype V]
    {G₀ : Digraph V} {r x y h h_j : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (hh_x : x ∈ naturalLoop G₀ D₀ h) (hh_y : y ∈ naturalLoop G₀ D₀ h)
    (hmin_aff : ∀ g : V, (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
      IsLoopAncestor state₀ g h)
    {preds : V → List V} (hpreds : ∀ v w : V, w ∈ preds v ↔ (deleteEdge G₀ x y).Adj w v)
    {isAnc : V → V → Bool} (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    {j : ℕ} (hj : chainAt state₀.loopHeaders h j = some h_j)
    {lh lh₁ : V → Option V} {body body₁ wl : List V}
    (hwl_sub : ∀ u ∈ wl, u ∈ body₁)
    (hb_sound : ∀ u ∈ body, ∃ i < j, ∃ g : V,
      chainAt state₀.loopHeaders h i = some g ∧ u ∈ naturalLoop (deleteEdge G₀ x y) D g)
    (hlh_out : ∀ u : V, u ∉ body → lh u = state₀.loopHeaders u)
    (hlh₁_out : ∀ u : V, u ∉ body₁ → lh₁ u = lh u)
    (hwl_seed : ∀ z : V, z ≠ h_j → (deleteEdge G₀ x y).Adj z h_j → IsTreeAncestor D.tree h_j z →
      let v := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) z h
      (lh v = some h ∨ lh v = some h_j) → v ∉ body → v ∈ wl)
    (hclosed : ∀ v ∈ body₁, v ∉ body → ∀ w ∈ preds v, w ≠ v → isAnc v w = false →
      let w' := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h
      (lh₁ w' = some h ∨ lh₁ w' = some h_j) → w' ∈ body₁)
    {v : V} (hv_lh : state₀.loopHeaders v = some h)
    (hv_out : ∀ i < j, ∀ g : V, chainAt state₀.loopHeaders h i = some g →
      v ∉ naturalLoop (deleteEdge G₀ x y) D g)
    (hv_in : v ∈ naturalLoop (deleteEdge G₀ x y) D h_j) :
    v ∈ body₁ := by
  let G := deleteEdge G₀ x y
  have hle : G ≤ G₀ := deleteEdge_le G₀ x y
  have hred : IsReducible G r := hred₀.anti hle
  have hpre_lh : ∀ a b : V, state₀.loopHeaders b = some a → D.pre a < D.pre b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
  have hpre_lh' : ∀ a b : V, state₀.loopHeaders a = some b → D.pre b < D.pre a :=
    fun _ _ hab => hpre_lh _ _ hab
  have hanc_lh : ∀ a b : V, state₀.loopHeaders b = some a → IsTreeAncestor D.tree a b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.1
  have hanc_hj_h : IsTreeAncestor D.tree h_j h := by
    have hrt := chainAt_reflTransGen hj
    clear * - hrt hanc_lh
    induction hrt with
    | refl => exact isTreeAncestor_refl D.tree h_j
    | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
  have hpre_hj_h : D.pre h_j ≤ D.pre h := by
    by_cases hEq : h_j = h
    · rw [hEq]
    · exact le_of_lt (D.strict_interval_iff.mpr ⟨hEq, hanc_hj_h⟩).1
  have hv_ne_hj : v ≠ h_j := by
    have hlt := hpre_lh h v hv_lh; intro hEq; subst hEq; omega
  obtain ⟨_, hcases⟩ := mem_naturalLoop_iff.mp hv_in
  rcases hcases with rfl | ⟨z, hzhj, hz_adj, hz_anc, hvz⟩
  · exact absurd rfl hv_ne_hj
  obtain ⟨l, hl, hl_avoid⟩ := reflTransGen_avoid_to_walk hv_ne_hj hvz
  have hno_reentry := no_reentry_smaller_loop hG₀ hred₀ hG D₀ D hval₀ hj hv_lh hv_out hl hl_avoid
    (mem_naturalLoop_of_backEdge hzhj hz_adj hz_anc)
  -- For every vertex `w ∈ l`, its lifted head `u = flh w` is outside `body` with
  -- `state₀.loopHeaders u ∈ {some h, some h_j}`.
  have hl_flh : ∀ w ∈ l,
      let u := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h
      u ∉ body ∧ (state₀.loopHeaders u = some h ∨ state₀.loopHeaders u = some h_j) := by
    intro w hw_mem
    set u := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h
    have hw_ne_hj : w ≠ h_j := hl_avoid w hw_mem
    obtain ⟨l_vw, l_wz, hl_vw, hl_wz, hsub_vw, hsub_wz, _, _⟩ := hl.split_first hw_mem
    have hw_in_hj : w ∈ naturalLoop G D h_j :=
      mem_naturalLoop_of_reflTransGen
        (hl_wz.avoid_set_reflTransGen (S := {h_j})
          (fun a ha hah => hl_avoid a (hsub_wz a ha) (Set.mem_singleton_iff.mp hah)))
        (mem_naturalLoop_of_backEdge hzhj hz_adj hz_anc)
    have hw_in_hj0 : w ∈ naturalLoop G₀ D₀ h_j :=
      deleteEdge_naturalLoop_subset hred₀ hG D₀ D h_j hw_in_hj
    have hu_not_body : u ∉ body := by
      intro hu_b
      obtain ⟨i, hi_lt, g_i, hg_i, hu_in_gi⟩ := hb_sound u hu_b
      have hanc_gi_h : IsTreeAncestor D.tree g_i h := by
        have hrt := chainAt_reflTransGen hg_i
        clear * - hrt hanc_lh
        induction hrt with
        | refl => exact isTreeAncestor_refl D.tree g_i
        | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
      have hw_in_gi : w ∈ naturalLoop G D g_i :=
        ((flh_mem_naturalLoop_iff hG₀ hred₀ hG D₀ D hval₀ hmin_aff hisAnc w).2.2
          g_i hanc_gi_h).mpr hu_in_gi
      exact hno_reentry w hw_mem i hi_lt g_i hg_i hw_in_gi
    refine ⟨hu_not_body, ?_⟩
    have hrt_hj_w : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) h_j w :=
      isLoopAncestor_iff.mp ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
        (hasBackEdge_of_mem_naturalLoop hw_in_hj0)).mp hw_in_hj0)
    have hrt_uw : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) u w :=
      findLoopHead_reflTransGen state₀.loopHeaders isAnc (Fintype.card V) w h
    have hrt_hj_u : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) h_j u ∧
        u ≠ h_j := by
      rcases functional_reflTransGen_total state₀.loopHeaders hrt_hj_w hrt_uw with h1 | h2
      · refine ⟨h1, fun hEq => ?_⟩
        have huw : u ≠ w := fun h2 => hw_ne_hj (hEq ▸ h2).symm
        have hna := findLoopHead_ne_not_isAnc state₀.loopHeaders isAnc (Fintype.card V) w h huw
        change isAnc u h = false at hna
        rw [hEq, (hisAnc h_j h).mpr hanc_hj_h] at hna; cases hna
      · exfalso
        have huw : u ≠ w := by
          intro hEq
          rw [hEq] at h2
          rcases h2.cases_head with hEq2 | ⟨c, huc, hch⟩
          · exact hw_ne_hj hEq2
          · have hlt : D.pre w < D.pre h_j := by
              have h1 := hpre_lh w c huc
              have h2' : D.pre c ≤ D.pre h_j := by
                clear * - hch hpre_lh
                induction hch with
                | refl => exact le_rfl
                | tail _ hs ih => exact le_trans ih (le_of_lt (hpre_lh _ _ hs))
              omega
            have hle' : D.pre h_j ≤ D.pre w :=
              le_of_lt (D.strict_interval_iff.mpr ⟨hw_ne_hj.symm,
                isTreeAncestor_of_mem_naturalLoop hred hw_in_hj⟩).1
            omega
        have hna := findLoopHead_ne_not_isAnc state₀.loopHeaders isAnc (Fintype.card V) w h huw
        have hanc_uhj : IsTreeAncestor D.tree u h_j := by
          clear * - h2 hanc_lh
          induction h2 with
          | refl => exact isTreeAncestor_refl D.tree u
          | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
        rw [(hisAnc u h).mpr (isTreeAncestor_trans hanc_uhj hanc_hj_h)] at hna; cases hna
    rcases hrt_hj_u.1.cases_tail with hEq | ⟨g, hhj_g, hgu⟩
    · exact absurd hEq hrt_hj_u.2
    by_cases hghj : g = h_j
    · exact Or.inr (hghj ▸ hgu)
    have hstop := findLoopHead_stop_card state₀.loopHeaders isAnc D.pre hpre_lh' w h
    rw [hgu] at hstop
    have hanc_gh : IsTreeAncestor D.tree g h := (hisAnc g h).mp hstop
    by_cases hg_anc_h : IsLoopAncestor state₀ g h
    · obtain ⟨i, hi⟩ := exists_chainAt_of_reflTransGen (isLoopAncestor_iff.mp hg_anc_h)
      by_cases hi0 : i = 0
      · subst hi0; rw [chainAt_zero, Option.some.injEq] at hi
        exact Or.inl (hi ▸ hgu)
      · exfalso
        have hi_lt : i < j := by
          have hg_in_hj : g ∈ naturalLoop G₀ D₀ h_j :=
            hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀
              (hasBackEdge_of_mem_naturalLoop hw_in_hj0) (isLoopAncestor_iff.mpr hhj_g)
          have hpre_hj_g : D.pre h_j < D.pre g := by
            have hdom := dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ hg_in_hj)
            exact (D.strict_interval_iff.mpr
              ⟨Ne.symm hghj, dominates_implies_isTreeAncestor D hdom⟩).1
          by_contra hge; push Not at hge
          by_cases hEq : i = j
          · subst hEq; rw [hi, Option.some.injEq] at hj; exact hghj hj
          · have hlt := chainAt_pre_lt hpre_lh (by omega : j < i) hj hi; omega
        have hg_ne_h : g ≠ h := by
          intro hEq; subst hEq
          have hlt := chainAt_pre_lt hpre_lh (by omega : 0 < i) rfl hi; omega
        obtain ⟨_, hh_in_g, hout_g⟩ :=
          strict_anc_localization hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y hg_anc_h hg_ne_h
        have hu_in_g : u ∈ naturalLoop G D g := by
          by_cases hu_in_h0 : u ∈ naturalLoop G₀ D₀ h
          · by_cases huh : u = h
            · rw [huh]; exact hh_in_g
            · have himm := hval₀.immLoopHeader u
              rw [hgu, isImmLoopHeader_some_iff] at himm
              have hsub := himm.2.2 h (Ne.symm huh) hu_in_h0
              have hg_in_h : g ∈ naturalLoop G₀ D₀ h :=
                hsub (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm.2.1))
              have hdom_hg : Dominates G r h g :=
                dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ hg_in_h)
              exact absurd
                (isTreeAncestor_antisymm D.arborescence hanc_gh
                  (dominates_implies_isTreeAncestor D hdom_hg)) hg_ne_h
          · exact (hout_g u hu_in_h0).mpr (hval₀.mem_naturalLoop_of_loopHeader hgu).2
        have hw_in_g : w ∈ naturalLoop G D g :=
          ((flh_mem_naturalLoop_iff hG₀ hred₀ hG D₀ D hval₀ hmin_aff hisAnc w).2.2
            g hanc_gh).mpr hu_in_g
        exact hno_reentry w hw_mem i hi_lt g hi hw_in_g
    · exfalso
      have hnl_g_eq : naturalLoop G D g = naturalLoop G₀ D₀ g :=
        (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (fun haff => hg_anc_h (hmin_aff g haff))).2
      have hu_in_g0 := (hval₀.mem_naturalLoop_of_loopHeader hgu).2
      have hw_in_g0 : w ∈ naturalLoop G₀ D₀ g :=
        hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀
          (hasBackEdge_of_mem_naturalLoop hu_in_g0)
          (IsValidLNF.isLoopAncestor_trans (IsValidLNF.isLoopAncestor_of_loopHeader hgu)
            (isLoopAncestor_iff.mpr hrt_uw))
      have hw_in_g : w ∈ naturalLoop G D g := hnl_g_eq ▸ hw_in_g0
      obtain ⟨l_gh, hl_gh_T⟩ := exists_isWalk_of_isTreeAncestor hanc_gh
      obtain ⟨l_hv, hl_hv_T⟩ := exists_isWalk_of_isTreeAncestor
        (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hv_lh).2.2.1
      have hex_wg : ∃ l_wg, IsWalk G w g l_wg ∧ ∀ a ∈ l_wg, a ∈ naturalLoop G D g := by
        obtain ⟨_, hcs⟩ := mem_naturalLoop_iff.mp hw_in_g
        rcases hcs with rfl | ⟨z', hz'g, hz'adj, hz'anc, hwz'⟩
        · exact ⟨[w], isWalk_singleton G w, fun a ha => by
            rw [List.mem_singleton.mp ha]; exact hw_in_g⟩
        · have hw_ne_g : w ≠ g := by
            intro hEq; subst hEq
            have h1 := (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hgu).2.2.2
            have h2 : D.pre u ≤ D.pre w := by
              clear * - hrt_uw hpre_lh
              induction hrt_uw with
              | refl => exact le_rfl
              | tail _ hs ih => exact le_trans ih (le_of_lt (hpre_lh _ _ hs))
            omega
          obtain ⟨l1, hl1, hl1_av⟩ := reflTransGen_avoid_to_walk hw_ne_g hwz'
          refine ⟨l1 ++ [g], hl1.concat hz'adj, fun a ha => ?_⟩
          rcases List.mem_append.mp ha with ha1 | ha2
          · obtain ⟨_, l_az, _, hl_az, _, hsub_az, _, _⟩ := hl1.split_first ha1
            exact mem_naturalLoop_of_reflTransGen
              (hl_az.avoid_set_reflTransGen (S := {g})
                (fun b hb hbg => hl1_av b (hsub_az b hb) (Set.mem_singleton_iff.mp hbg)))
              (mem_naturalLoop_of_backEdge hz'g hz'adj hz'anc)
          · rw [List.mem_singleton.mp ha2]
            exact mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hw_in_g)
      obtain ⟨l_wg, hl_wg, hl_wg_in⟩ := hex_wg
      have hl_gv_T : IsWalk D.tree g v (l_gh ++ l_hv.tail) := hl_gh_T.append hl_hv_T
      have hl_gw : IsWalk G g w ((l_gh ++ l_hv.tail) ++ l_vw.tail) :=
        (hl_gv_T.mono D.le).append hl_vw
      have hc : IsWalk G g g (((l_gh ++ l_hv.tail) ++ l_vw.tail) ++ l_wg.tail) :=
        hl_gw.append hl_wg
      have hh_in_gv : h ∈ l_gh ++ l_hv.tail := by
        rw [IsWalk.mem_append_iff hl_hv_T.ne_nil (hl_gh_T.getLast?.trans hl_hv_T.head?.symm)]
        exact Or.inl hl_gh_T.getLast_mem
      have hv_in_gv : v ∈ l_gh ++ l_hv.tail := by
        rw [IsWalk.mem_append_iff hl_hv_T.ne_nil (hl_gh_T.getLast?.trans hl_hv_T.head?.symm)]
        exact Or.inr hl_hv_T.getLast_mem
      have hh_mem_c : h ∈ ((l_gh ++ l_hv.tail) ++ l_vw.tail) ++ l_wg.tail := by
        rw [IsWalk.mem_append_iff hl_wg.ne_nil (hl_gw.getLast?.trans hl_wg.head?.symm)]
        left
        rw [IsWalk.mem_append_iff hl_vw.ne_nil
          ((hl_gv_T.mono D.le).getLast?.trans hl_vw.head?.symm)]
        exact Or.inl hh_in_gv
      have hv_mem_c : v ∈ ((l_gh ++ l_hv.tail) ++ l_vw.tail) ++ l_wg.tail := by
        rw [IsWalk.mem_append_iff hl_wg.ne_nil (hl_gw.getLast?.trans hl_wg.head?.symm)]
        left
        rw [IsWalk.mem_append_iff hl_vw.ne_nil
          ((hl_gv_T.mono D.le).getLast?.trans hl_vw.head?.symm)]
        exact Or.inl hv_in_gv
      have hv_ne_g : v ≠ g := by
        have hlt := hpre_lh h v hv_lh
        have hle_gh : D.pre g ≤ D.pre h := by
          by_cases hEq : g = h
          · rw [hEq]
          · exact le_of_lt (D.strict_interval_iff.mpr ⟨hEq, hanc_gh⟩).1
        intro hEq; subst hEq; omega
      obtain ⟨k, hk_mem_c, _, hk_all⟩ :=
        IsValidLNF.mem_naturalLoop_of_cycle D hc hc.head_mem ⟨v, hv_mem_c, hv_ne_g⟩
      have hg_in_k : g ∈ naturalLoop G D k := hk_all g hc.head_mem
      have hh_in_k : h ∈ naturalLoop G D k := hk_all h hh_mem_c
      have hv_in_k : v ∈ naturalLoop G D k := hk_all v hv_mem_c
      by_cases hkg : k = g
      · subst hkg
        have hh_in_k0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D k hh_in_k
        exact hg_anc_h ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
          (hasBackEdge_of_mem_naturalLoop hh_in_k0)).mp hh_in_k0)
      have hk_lt_g : D.pre k < D.pre g :=
        (D.strict_interval_iff.mpr ⟨hkg, isTreeAncestor_of_mem_naturalLoop hred hg_in_k⟩).1
      have hk_mem_l : k ∈ l := by
        rw [IsWalk.mem_append_iff hl_wg.ne_nil (hl_gw.getLast?.trans hl_wg.head?.symm)] at hk_mem_c
        rcases hk_mem_c with hk_gw | hk_wg
        · rw [IsWalk.mem_append_iff hl_vw.ne_nil
            ((hl_gv_T.mono D.le).getLast?.trans hl_vw.head?.symm)] at hk_gw
          rcases hk_gw with hk_tr | hk_vw
          · exfalso
            obtain ⟨lpre, _, hlpre, _, _, _, _, _⟩ := hl_gv_T.split_first hk_tr
            have hle_gk : D.pre g ≤ D.pre k := by
              by_cases hEq : g = k
              · rw [hEq]
              · exact le_of_lt (D.strict_interval_iff.mpr ⟨hEq, hlpre.isTreeAncestor⟩).1
            omega
          · exact hsub_vw k hk_vw
        · exfalso
          have hk_in_g := hl_wg_in k hk_wg
          have hle_gk : D.pre g ≤ D.pre k := by
            by_cases hEq : g = k
            · rw [hEq]
            · exact le_of_lt (D.strict_interval_iff.mpr
                ⟨hEq, isTreeAncestor_of_mem_naturalLoop hred hk_in_g⟩).1
          omega
      have hk_ne_hj : k ≠ h_j := hl_avoid k hk_mem_l
      obtain ⟨_, lkz, _, hlkz, _, hlkz_sub, _, _⟩ := hl.split_first hk_mem_l
      have hk_in_hj : k ∈ naturalLoop G D h_j :=
        mem_naturalLoop_of_reflTransGen
          (hlkz.avoid_set_reflTransGen (S := {h_j})
            (fun a ha hah => hl_avoid a (hlkz_sub a ha) (Set.mem_singleton_iff.mp hah)))
          (mem_naturalLoop_of_backEdge hzhj hz_adj hz_anc)
      have hh_in_k0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D k hh_in_k
      have hk_anc_h : IsLoopAncestor state₀ k h :=
        (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
          (hasBackEdge_of_mem_naturalLoop hh_in_k0)).mp hh_in_k0
      obtain ⟨m, hm⟩ := exists_chainAt_of_reflTransGen (isLoopAncestor_iff.mp hk_anc_h)
      have hpre_hj_k : D.pre h_j < D.pre k :=
        (D.strict_interval_iff.mpr
          ⟨hk_ne_hj.symm, isTreeAncestor_of_mem_naturalLoop hred hk_in_hj⟩).1
      have hm_lt_j : m < j := by
        by_contra hge; push Not at hge
        by_cases hEq : m = j
        · subst hEq; rw [hm, Option.some.injEq] at hj; exact hk_ne_hj hj
        · have hlt := chainAt_pre_lt hpre_lh (by omega : j < m) hj hm; omega
      exact hv_out m hm_lt_j k hm hv_in_k
  let T : Set V := { a | findLoopHead state₀.loopHeaders isAnc (Fintype.card V) a h ∈ body₁ }
  have hz_in_T : z ∈ T := by
    have ⟨hz_not_b, hz_ok⟩ := hl_flh z hl.getLast_mem
    have hz_lh : lh (findLoopHead state₀.loopHeaders isAnc (Fintype.card V) z h) = some h ∨
        lh (findLoopHead state₀.loopHeaders isAnc (Fintype.card V) z h) = some h_j := by
      rw [hlh_out _ hz_not_b]; exact hz_ok
    exact hwl_sub _ (hwl_seed z hzhj hz_adj hz_anc hz_lh hz_not_b)
  by_contra hv_not_b₁
  have hv_flh : findLoopHead state₀.loopHeaders isAnc (Fintype.card V) v h = v := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    cases hcv : Fintype.card V with
    | zero => omega
    | succ c' =>
      rw [findLoopHead_succ]
      rw [hv_lh]; dsimp only
      rw [(hisAnc h h).mpr (isTreeAncestor_refl D.tree h)]
      simp only [↓reduceIte]
  have hv_notin_T : v ∉ T := by
    change findLoopHead state₀.loopHeaders isAnc (Fintype.card V) v h ∉ body₁
    rw [hv_flh]; exact hv_not_b₁
  obtain ⟨q, l₁, _, hqT, hl₁, _, hl₁_sub, _, hl₁_drop⟩ :=
    hl.split_first_set (S := T) ⟨z, hl.getLast_mem, hz_in_T⟩
  have hqv : q ≠ v := fun hEq => hv_notin_T (hEq ▸ hqT)
  have hl₁_len : 2 ≤ l₁.length := by
    cases l₁ with
    | nil => exact absurd rfl hl₁.ne_nil
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = v := Option.some.inj hl₁.head?
        have h2 : a = q := Option.some.inj hl₁.getLast?
        exact absurd (h2.symm.trans h1) hqv
      | cons _ _ => simp
  obtain ⟨w, hvw, hwq, hvw_sub⟩ := hl₁.dropLast_snoc hl₁_len
  have hw_notin_T : w ∉ T := hl₁_drop.1 w hvw.getLast_mem
  have hw_mem_l : w ∈ l := hl₁_sub w (hvw_sub w hvw.getLast_mem)
  have hq_mem_l : q ∈ l := hl₁_sub q hl₁.getLast_mem
  set p := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) q h
  have hp_in_b₁ : p ∈ body₁ := hqT
  have ⟨hp_not_b, hp_ok⟩ := hl_flh q hq_mem_l
  have ⟨hw'_not_b, hw'_ok⟩ := hl_flh w hw_mem_l
  have hp_anc_par : ∃ g_p : V, state₀.loopHeaders p = some g_p ∧ IsTreeAncestor D.tree g_p h := by
    rcases hp_ok with h1 | h2
    · exact ⟨h, h1, isTreeAncestor_refl D.tree h⟩
    · exact ⟨h_j, h2, hanc_hj_h⟩
  by_cases hpq : p = q
  · have hq_in_b₁ : q ∈ body₁ := hpq ▸ hp_in_b₁
    have hq_not_b : q ∉ body := hpq ▸ hp_not_b
    have hq_ok : state₀.loopHeaders q = some h ∨ state₀.loopHeaders q = some h_j := hpq ▸ hp_ok
    have hwq_ne : w ≠ q := fun hEq => hw_notin_T (hEq ▸ hqT)
    by_cases hback : isAnc q w = true
    · have hq_not_anc : ¬ IsTreeAncestor D.tree q h := by
        intro hqh
        have hq_le_h : D.pre q ≤ D.pre h := by
          by_cases hEq : q = h
          · rw [hEq]
          · exact le_of_lt (D.strict_interval_iff.mpr ⟨hEq, hqh⟩).1
        rcases hq_ok with h1 | h2
        · have hlt := hpre_lh h q h1; omega
        · by_cases hqh_eq : q = h
          · subst hqh_eq
            have hj_pos : 0 < j := by
              by_contra h0; have hj0 : j = 0 := by omega
              subst hj0; rw [chainAt_zero, Option.some.injEq] at hj
              subst hj; have hlt := hpre_lh q q h2; omega
            exact hno_reentry w hw_mem_l 0 hj_pos q rfl
              (mem_naturalLoop_of_backEdge hwq_ne hwq ((hisAnc q w).mp hback))
          · have hw_in_q : w ∈ naturalLoop G D q :=
              mem_naturalLoop_of_backEdge hwq_ne hwq ((hisAnc q w).mp hback)
            by_cases hq_la : IsLoopAncestor state₀ q h
            · obtain ⟨i, hi⟩ := exists_chainAt_of_reflTransGen (isLoopAncestor_iff.mp hq_la)
              have hi_lt : i < j := by
                have hlt := hpre_lh h_j q h2
                by_contra hge; push Not at hge
                by_cases hEq : i = j
                · subst hEq; rw [hi, Option.some.injEq] at hj; subst hj; omega
                · have hlt2 := chainAt_pre_lt hpre_lh (by omega : j < i) hj hi; omega
              exact hno_reentry w hw_mem_l i hi_lt q hi hw_in_q
            · obtain ⟨l_qh, hl_qh_T⟩ := exists_isWalk_of_isTreeAncestor hqh
              obtain ⟨l_hv, hl_hv_T⟩ := exists_isWalk_of_isTreeAncestor
                (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hv_lh).2.2.1
              have hl_qv_T : IsWalk D.tree q v (l_qh ++ l_hv.tail) := hl_qh_T.append hl_hv_T
              have hl_qw : IsWalk G q w ((l_qh ++ l_hv.tail) ++ l₁.dropLast.tail) :=
                (hl_qv_T.mono D.le).append hvw
              have hc : IsWalk G q q (((l_qh ++ l_hv.tail) ++ l₁.dropLast.tail) ++ [q]) :=
                hl_qw.concat hwq
              have hh_in_qv : h ∈ l_qh ++ l_hv.tail := by
                rw [IsWalk.mem_append_iff hl_hv_T.ne_nil
                  (hl_qh_T.getLast?.trans hl_hv_T.head?.symm)]
                exact Or.inl hl_qh_T.getLast_mem
              have hv_in_qv : v ∈ l_qh ++ l_hv.tail := by
                rw [IsWalk.mem_append_iff hl_hv_T.ne_nil
                  (hl_qh_T.getLast?.trans hl_hv_T.head?.symm)]
                exact Or.inr hl_hv_T.getLast_mem
              have hh_mem_c : h ∈ ((l_qh ++ l_hv.tail) ++ l₁.dropLast.tail) ++ [q] := by
                rw [List.mem_append]; left
                rw [IsWalk.mem_append_iff hvw.ne_nil
                  ((hl_qv_T.mono D.le).getLast?.trans hvw.head?.symm)]
                exact Or.inl hh_in_qv
              have hv_mem_c : v ∈ ((l_qh ++ l_hv.tail) ++ l₁.dropLast.tail) ++ [q] := by
                rw [List.mem_append]; left
                rw [IsWalk.mem_append_iff hvw.ne_nil
                  ((hl_qv_T.mono D.le).getLast?.trans hvw.head?.symm)]
                exact Or.inl hv_in_qv
              obtain ⟨k, hk_mem_c, _, hk_all⟩ :=
                IsValidLNF.mem_naturalLoop_of_cycle D hc hc.head_mem ⟨v, hv_mem_c, hqv.symm⟩
              have hq_in_k := hk_all q hc.head_mem
              have hh_in_k := hk_all h hh_mem_c
              have hv_in_k := hk_all v hv_mem_c
              by_cases hkq : k = q
              · subst hkq
                have hh_in_k0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D k hh_in_k
                exact hq_la ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                  (hasBackEdge_of_mem_naturalLoop hh_in_k0)).mp hh_in_k0)
              have hk_lt_q : D.pre k < D.pre q :=
                (D.strict_interval_iff.mpr ⟨hkq, isTreeAncestor_of_mem_naturalLoop hred hq_in_k⟩).1
              have hk_mem_l : k ∈ l := by
                rw [List.mem_append] at hk_mem_c
                rcases hk_mem_c with hk1 | hk2
                · rw [IsWalk.mem_append_iff hvw.ne_nil
                    ((hl_qv_T.mono D.le).getLast?.trans hvw.head?.symm)] at hk1
                  rcases hk1 with hk_tr | hk_vw
                  · exfalso
                    obtain ⟨lpre, _, hlpre, _, _, _, _, _⟩ := hl_qv_T.split_first hk_tr
                    have hle_qk : D.pre q ≤ D.pre k := by
                      by_cases hEq : q = k
                      · rw [hEq]
                      · exact le_of_lt (D.strict_interval_iff.mpr ⟨hEq, hlpre.isTreeAncestor⟩).1
                    omega
                  · exact hl₁_sub k (hvw_sub k hk_vw)
                · exact absurd (List.mem_singleton.mp hk2) hkq
              have hk_ne_hj : k ≠ h_j := hl_avoid k hk_mem_l
              obtain ⟨_, lkz, _, hlkz, _, hlkz_sub, _, _⟩ := hl.split_first hk_mem_l
              have hk_in_hj : k ∈ naturalLoop G D h_j :=
                mem_naturalLoop_of_reflTransGen
                  (hlkz.avoid_set_reflTransGen (S := {h_j})
                    (fun a ha hah => hl_avoid a (hlkz_sub a ha) (Set.mem_singleton_iff.mp hah)))
                  (mem_naturalLoop_of_backEdge hzhj hz_adj hz_anc)
              have hh_in_k0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D k hh_in_k
              have hk_anc_h : IsLoopAncestor state₀ k h :=
                (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                  (hasBackEdge_of_mem_naturalLoop hh_in_k0)).mp hh_in_k0
              obtain ⟨m, hm⟩ := exists_chainAt_of_reflTransGen (isLoopAncestor_iff.mp hk_anc_h)
              have hpre_hj_k : D.pre h_j < D.pre k :=
                (D.strict_interval_iff.mpr
                  ⟨hk_ne_hj.symm, isTreeAncestor_of_mem_naturalLoop hred hk_in_hj⟩).1
              have hm_lt_j : m < j := by
                by_contra hge; push Not at hge
                by_cases hEq : m = j
                · subst hEq; rw [hm, Option.some.injEq] at hj; exact hk_ne_hj hj
                · have hlt := chainAt_pre_lt hpre_lh (by omega : j < m) hj hm; omega
              exact hv_out m hm_lt_j k hm hv_in_k
      have hw_in_q0 : w ∈ naturalLoop G₀ D₀ q :=
        deleteEdge_naturalLoop_subset hred₀ hG D₀ D q
          (mem_naturalLoop_of_backEdge hwq_ne hwq ((hisAnc q w).mp hback))
      have hrt_qw : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) q w :=
        isLoopAncestor_iff.mp ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
          (hasBackEdge_of_mem_naturalLoop hw_in_q0)).mp hw_in_q0)
      obtain ⟨g_p, hgp_lh, hgp_anc⟩ := hp_anc_par
      have hflh_w_eq_q := flh_eq_of_not_isAnc hred₀ D₀ D hval₀ hisAnc hq_not_anc
        (hpq ▸ hgp_lh) hgp_anc hrt_qw
      exact hw_notin_T (by
        change findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h ∈ body₁
        rw [hflh_w_eq_q]; exact hq_in_b₁)
    · simp only [Bool.not_eq_true] at hback
      have hw'_lh₁ : lh₁ (findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h) = some h ∨
          lh₁ (findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h) = some h_j := by
        rw [hlh₁_out _ hw_notin_T, hlh_out _ hw'_not_b]; exact hw'_ok
      exact hw_notin_T (hclosed q hq_in_b₁ hq_not_b w ((hpreds q w).mpr hwq) hwq_ne hback hw'_lh₁)
  · obtain ⟨hp_not_anc, hnl_p_eq, hq_in_p⟩ :=
      (flh_mem_naturalLoop_iff hG₀ hred₀ hG D₀ D hval₀ hmin_aff hisAnc q).2.1 hpq
    have hw_in_p : w ∈ naturalLoop G D p := by
      by_cases hwp : w = p
      · rw [hwp]; exact mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hq_in_p)
      · exact mem_naturalLoop_of_adj_ne hwq hq_in_p (Ne.symm hpq) hwp
    have hw_in_p0 : w ∈ naturalLoop G₀ D₀ p := hnl_p_eq ▸ hw_in_p
    have hrt_pw : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) p w :=
      isLoopAncestor_iff.mp ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
        (hasBackEdge_of_mem_naturalLoop hw_in_p0)).mp hw_in_p0)
    obtain ⟨g_p, hgp_lh, hgp_anc⟩ := hp_anc_par
    have hflh_w_eq_p :=
      flh_eq_of_not_isAnc hred₀ D₀ D hval₀ hisAnc hp_not_anc hgp_lh hgp_anc hrt_pw
    exact hw_notin_T (by
      change findLoopHead state₀.loopHeaders isAnc (Fintype.card V) w h ∈ body₁
      rw [hflh_w_eq_p]; exact hp_in_b₁)

/-- Full multi-level invariant and exit postcondition of `decOuterLoop`. -/
theorem decOuterLoop_spec [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y h x' : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (hh_x : x ∈ naturalLoop G₀ D₀ h) (hh_y : y ∈ naturalLoop G₀ D₀ h)
    (hmin_aff : ∀ g : V, (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
      IsLoopAncestor state₀ g h)
    {preds : V → List V} (hpreds : ∀ v w : V, w ∈ preds v ↔ (deleteEdge G₀ x y).Adj w v)
    {isAnc : V → V → Bool} (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (hx'_lh : state₀.loopHeaders x' = some h) :
    ∀ (fuel j : ℕ) (nh? : Option V) (wl : List V) (lh : V → Option V)
      (body worklist : List V) (steps pc : ℕ),
      Fintype.card V + 2 ≤ j + fuel →
      nh? = chainAt state₀.loopHeaders h j →
      body.Nodup →
      (∀ u ∈ body,
        (state₀.loopHeaders u = some h ∨
          ∃ i < j, ∃ g : V, chainAt state₀.loopHeaders h i = some g ∧
            state₀.loopHeaders u = some g) ∧
        (∃ i < j, ∃ g : V, chainAt state₀.loopHeaders h i = some g ∧
          u ∈ naturalLoop (deleteEdge G₀ x y) D g)) →
      (∀ u : V, state₀.loopHeaders u = some h →
        (∃ i < j, ∃ g : V, chainAt state₀.loopHeaders h i = some g ∧
          u ∈ naturalLoop (deleteEdge G₀ x y) D g) → u ∈ body) →
      (∀ u ∈ body, IsImmLoopHeader (deleteEdge G₀ x y) D u (lh u)) →
      (∀ u : V, u ∉ body → lh u = state₀.loopHeaders u) →
      (∀ u : V, lh u ≠ state₀.loopHeaders u →
        state₀.loopHeaders u = some h ∧
          (lh u = none ∨ ∃ g : V, lh u = some g ∧ isAnc g h = true)) →
      (worklist = [] ∧ x' ∈ body ∨ worklist = [x'] ∧ x' ∉ body) →
      (∀ h_j : V, nh? = some h_j →
        wl.Nodup ∧
        (∀ v : V, v ∈ wl ↔
          ∃ z ∈ preds h_j, z ≠ h_j ∧ isAnc h_j z = true ∧
            v = findLoopHead state₀.loopHeaders isAnc (Fintype.card V) z h ∧
            (lh v = some h ∨ lh v = some h_j) ∧ v ∉ body)) →
      let (newHead?, lh', body', worklist', _, _) :=
        decOuterLoop preds isAnc (Fintype.card V) h fuel nh? wl lh body worklist steps pc
      ∃ j' : ℕ, newHead? = chainAt state₀.loopHeaders h j' ∧
        body'.Nodup ∧
        (∀ u ∈ body',
          (state₀.loopHeaders u = some h ∨
            ∃ i < j', ∃ g : V, chainAt state₀.loopHeaders h i = some g ∧
              state₀.loopHeaders u = some g) ∧
          (∃ i < j', ∃ g : V, chainAt state₀.loopHeaders h i = some g ∧
            u ∈ naturalLoop (deleteEdge G₀ x y) D g)) ∧
        (∀ u : V, state₀.loopHeaders u = some h →
          (∃ i < j', ∃ g : V, chainAt state₀.loopHeaders h i = some g ∧
            u ∈ naturalLoop (deleteEdge G₀ x y) D g) → u ∈ body') ∧
        (∀ u ∈ body', IsImmLoopHeader (deleteEdge G₀ x y) D u (lh' u)) ∧
        (∀ u : V, u ∉ body' → lh' u = state₀.loopHeaders u) ∧
        (∀ u : V, lh' u ≠ state₀.loopHeaders u →
          state₀.loopHeaders u = some h ∧
            (lh' u = none ∨ ∃ g : V, lh' u = some g ∧ isAnc g h = true)) ∧
        ((worklist' = [] ∧ x' ∈ body') ∨
          (worklist' = [x'] ∧ x' ∉ body' ∧
            match newHead? with
            | none => True
            | some g => x' ∈ naturalLoop (deleteEdge G₀ x y) D g))
  | 0, j, nh?, wl, lh, body, worklist, steps, pc, hfuel, hnh, hnd, hb_s, hb_u, hlh_b, hlh_o,
      hcongr, hwl_st, _ => by
    have hpre_lh : ∀ a b : V, state₀.loopHeaders b = some a → D.pre a < D.pre b :=
      fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
    have hnone : chainAt state₀.loopHeaders h j = none :=
      chainAt_none_of_ge_card hpre_lh h (by omega)
    rw [hnone] at hnh
    subst hnh
    rw [decOuterLoop_zero]
    refine ⟨j, hnone.symm, hnd, hb_s, hb_u, hlh_b, hlh_o, hcongr, ?_⟩
    rcases hwl_st with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨h2.1, h2.2, trivial⟩
  | k + 1, j, none, wl, lh, body, worklist, steps, pc, _, hnh, hnd, hb_s, hb_u, hlh_b, hlh_o,
      hcongr, hwl_st, _ => by
    rw [decOuterLoop_none]
    refine ⟨j, hnh, hnd, hb_s, hb_u, hlh_b, hlh_o, hcongr, ?_⟩
    rcases hwl_st with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ⟨h2.1, h2.2, trivial⟩
  | k + 1, j, some h_j, wl, lh, body, worklist, steps, pc, hfuel, hnh, hnd, hb_s, hb_u, hlh_b,
      hlh_o, hcongr, hwl_st, hwl_spec => by
    let G := deleteEdge G₀ x y
    have hle : G ≤ G₀ := deleteEdge_le G₀ x y
    have hred : IsReducible G r := hred₀.anti hle
    have hpre_lh : ∀ a b : V, state₀.loopHeaders b = some a → D.pre a < D.pre b :=
      fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
    have hanc_lh : ∀ a b : V, state₀.loopHeaders b = some a → IsTreeAncestor D.tree a b :=
      fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.1
    have hj : chainAt state₀.loopHeaders h j = some h_j := hnh.symm
    have hanc_hj_h : IsTreeAncestor D.tree h_j h := by
      have hrt := chainAt_reflTransGen hj
      clear * - hrt hanc_lh
      induction hrt with
      | refl => exact isTreeAncestor_refl D.tree h_j
      | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
    have hpre_hj_h : D.pre h_j ≤ D.pre h := by
      by_cases hEq : h_j = h
      · rw [hEq]
      · exact le_of_lt (D.strict_interval_iff.mpr ⟨hEq, hanc_hj_h⟩).1
    obtain ⟨hnd_wl, hwl_iff⟩ := hwl_spec h_j rfl
    rw [decOuterLoop_some]
    by_cases hshort : worklist.all (fun z => wl.any (fun w => isAnc z w)) = true
    · simp only [hshort, ↓reduceIte]
      refine ⟨j, hnh, hnd, hb_s, hb_u, hlh_b, hlh_o, hcongr, ?_⟩
      rcases hwl_st with h1 | ⟨hwl_eq, hx'_not_b⟩
      · exact Or.inl h1
      · refine Or.inr ⟨hwl_eq, hx'_not_b, ?_⟩
        rw [hwl_eq] at hshort
        simp only [List.all_cons, List.all_nil, Bool.and_true, List.any_eq_true] at hshort
        obtain ⟨w, hw_wl, hanc_x'w⟩ := hshort
        obtain ⟨z, hz_p, hzhj, hanc_hjz, hw_eq, _, _⟩ := (hwl_iff w).mp hw_wl
        have hw_in_hj : w ∈ naturalLoop G D h_j := by
          rw [hw_eq]
          exact ((flh_mem_naturalLoop_iff hG₀ hred₀ hG D₀ D hval₀ hmin_aff hisAnc z).2.2
            h_j hanc_hj_h).mp (mem_naturalLoop_of_backEdge hzhj ((hpreds h_j z).mp hz_p)
              ((hisAnc h_j z).mp hanc_hjz))
        obtain ⟨lt, hlt_T⟩ := exists_isWalk_of_isTreeAncestor ((hisAnc x' w).mp hanc_x'w)
        have hno_hj : ∀ a ∈ lt, a ≠ h_j := by
          intro a ha hEq; subst hEq
          obtain ⟨lpre, _, hlpre, _, _, _, _, _⟩ := hlt_T.split_first ha
          have hle_pre : D.pre x' ≤ D.pre a := by
            by_cases h1 : x' = a
            · rw [h1]
            · exact le_of_lt (D.strict_interval_iff.mpr ⟨h1, hlpre.isTreeAncestor⟩).1
          have hlt_hx' := hpre_lh h x' hx'_lh
          omega
        exact mem_naturalLoop_of_reflTransGen
          ((hlt_T.mono D.le).avoid_set_reflTransGen (S := {h_j})
            (fun a ha hah => hno_hj a ha (Set.mem_singleton_iff.mp hah))) hw_in_hj
    · simp only [Bool.not_eq_true] at hshort
      simp only [hshort, Bool.false_eq_true, ↓reduceIte]
      have hrefl : isAnc h h = true := (hisAnc h h).mpr (isTreeAncestor_refl D.tree h)
      have hbfs_fuel : Fintype.card V - body.length + 1 ≤
          Fintype.card V * Fintype.card V + Fintype.card V + 2 := by
        have : Fintype.card V - body.length ≤ Fintype.card V := Nat.sub_le _ _
        nlinarith
      have hwl_disj : ∀ u ∈ wl, u ∉ body := fun u hu =>
        let ⟨_, _, _, _, _, _, hnb⟩ := (hwl_iff u).mp hu; hnb
      have hwl_ok : ∀ u ∈ wl, lh u = some h ∨ lh u = some h_j := fun u hu =>
        let ⟨_, _, _, _, _, hok, _⟩ := (hwl_iff u).mp hu; hok
      have hwl_nl : ∀ u ∈ wl, u ∈ naturalLoop G D h_j ∧ (lh u = some h ∨ lh u = some h_j) := by
        intro u hu
        obtain ⟨z, hz_p, hzhj, hanc_hjz, hu_eq, hok, _⟩ := (hwl_iff u).mp hu
        refine ⟨?_, hok⟩
        rw [hu_eq]
        exact ((flh_mem_naturalLoop_iff hG₀ hred₀ hG D₀ D hval₀ hmin_aff hisAnc z).2.2
          h_j hanc_hj_h).mp (mem_naturalLoop_of_backEdge hzhj ((hpreds h_j z).mp hz_p)
            ((hisAnc h_j z).mp hanc_hjz))
      have hbfs_spec := decInnerBFS_spec preds isAnc (Fintype.card V) h h_j state₀.loopHeaders
        hrefl ((hisAnc h_j h).mpr hanc_hj_h)
        (Fintype.card V * Fintype.card V + Fintype.card V + 2) wl lh body worklist steps pc
        hbfs_fuel hnd_wl hnd hwl_disj hwl_ok hcongr
      have hbfs_sound := decInnerBFS_sound_naturalLoop hG₀ hred₀ hG D₀ D hval₀ hmin_aff hpreds
        hisAnc hj hanc_hj_h (Fintype.card V * Fintype.card V + Fintype.card V + 2) wl lh body
        worklist steps pc hwl_nl hcongr
      generalize hbfs_eq :
        decInnerBFS preds isAnc (Fintype.card V) h h_j _ wl lh body worklist steps pc = bfsRes
          at hbfs_spec hbfs_sound ⊢
      rcases bfsRes with ⟨lh₁, body₁, worklist₁, s1, pc1⟩
      dsimp only at hbfs_spec hbfs_sound ⊢
      obtain ⟨hnd₁, hb_sub, hwl_sub, hnew₁, hsame₁, hcongr₁, hwl_out₁, hclosed₁, _, _⟩ := hbfs_spec
      have hb₁_s : ∀ u ∈ body₁,
          (state₀.loopHeaders u = some h ∨
            ∃ i < j + 1, ∃ g : V, chainAt state₀.loopHeaders h i = some g ∧
              state₀.loopHeaders u = some g) ∧
          (∃ i < j + 1, ∃ g : V, chainAt state₀.loopHeaders h i = some g ∧
            u ∈ naturalLoop G D g) := by
        intro u hu
        by_cases hub : u ∈ body
        · obtain ⟨h1, i, hi, g, hg, hu_in⟩ := hb_s u hub
          refine ⟨h1.imp id (fun ⟨i', hi', g', hg', hlh'⟩ => ⟨i', by omega, g', hg', hlh'⟩),
            ⟨i, by omega, g, hg, hu_in⟩⟩
        · have ⟨_, hok⟩ := hnew₁ u hu hub
          rw [hlh_o u hub] at hok
          refine ⟨?_, ⟨j, Nat.lt_succ_self j, h_j, hj, hbfs_sound u hu hub⟩⟩
          rcases hok with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨j, Nat.lt_succ_self j, h_j, hj, h2⟩
      have hb₁_u : ∀ u : V, state₀.loopHeaders u = some h →
          (∃ i < j + 1, ∃ g : V, chainAt state₀.loopHeaders h i = some g ∧
            u ∈ naturalLoop G D g) → u ∈ body₁ := by
        intro u hu_lh ⟨i, hi, g, hg, hu_in⟩
        by_cases hi_lt : i < j
        · exact hb_sub u (hb_u u hu_lh ⟨i, hi_lt, g, hg, hu_in⟩)
        · have hij : i = j := by omega
          subst i
          have hg_eq : g = h_j := Option.some.inj (hg.symm.trans hj)
          subst g
          by_cases hu_prev : ∃ i' < j, ∃ g' : V,
              chainAt state₀.loopHeaders h i' = some g' ∧ u ∈ naturalLoop G D g'
          · exact hb_sub u (hb_u u hu_lh hu_prev)
          · push Not at hu_prev
            exact decInnerBFS_complete_U₀ hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y hmin_aff hpreds hisAnc
              hj hwl_sub (fun a ha => (hb_s a ha).2) hlh_o
              (fun a ha => hsame₁ a (Or.inl ha))
              (fun z hzhj hz_adj hz_anc hok hnb => (hwl_iff _).mpr
                ⟨z, (hpreds h_j z).mpr hz_adj, hzhj, (hisAnc h_j z).mpr hz_anc, rfl, hok, hnb⟩)
              hclosed₁ hu_lh hu_prev hu_in
      have hlh₁_o : ∀ u : V, u ∉ body₁ → lh₁ u = state₀.loopHeaders u := fun u hu =>
        (hsame₁ u (Or.inl hu)).trans (hlh_o u fun hb => hu (hb_sub u hb))
      have hlh₁_b : ∀ u ∈ body₁, IsImmLoopHeader G D u (lh₁ u) := by
        intro u hu
        by_cases hub : u ∈ body
        · rw [hsame₁ u (Or.inr hub)]; exact hlh_b u hub
        · obtain ⟨hset, hok⟩ := hnew₁ u hu hub
          rw [hlh_o u hub] at hok
          rw [hset, isImmLoopHeader_some_iff]
          have hu_in : u ∈ naturalLoop G D h_j := hbfs_sound u hu hub
          have hh_j_ne_u : h_j ≠ u := by
            intro hEq
            rcases hok with h1 | h2
            · have hlt := hpre_lh h u h1; rw [← hEq] at hlt; omega
            · have hlt := hpre_lh h_j u h2; rw [← hEq] at hlt; omega
          refine ⟨hh_j_ne_u, hu_in, fun g hgu hu_g => ?_⟩
          have hu_g0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D g hu_g
          have hsub0 : naturalLoop G₀ D₀ h_j ⊆ naturalLoop G₀ D₀ g := by
            rcases hok with h1 | h2
            · have himm := hval₀.immLoopHeader u
              rw [h1, isImmLoopHeader_some_iff] at himm
              have hsub_hg := himm.2.2 g hgu hu_g0
              have hh_in_g0 : h ∈ naturalLoop G₀ D₀ g :=
                hsub_hg (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm.2.1))
              have hg_anc_h : IsLoopAncestor state₀ g h :=
                (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                  (hasBackEdge_of_mem_naturalLoop hh_in_g0)).mp hh_in_g0
              obtain ⟨m, hm⟩ := exists_chainAt_of_reflTransGen (isLoopAncestor_iff.mp hg_anc_h)
              have hj_le_m : j ≤ m := by
                by_contra hlt; push Not at hlt
                exact hub (hb_u u h1 ⟨m, hlt, g, hm, hu_g⟩)
              by_cases hEq : j = m
              · subst hEq; rw [hj, Option.some.injEq] at hm; rw [hm]
              · have hrt := (chainAt_transGen_of_lt (by omega : j < m) hj hm).to_reflTransGen
                have hh_j_in_g0 : h_j ∈ naturalLoop G₀ D₀ g :=
                  hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀
                    (hasBackEdge_of_mem_naturalLoop hh_in_g0) (isLoopAncestor_iff.mpr hrt)
                have hne : h_j ≠ g := by
                  intro hEq'; subst hEq'
                  have hlt := chainAt_pre_lt hpre_lh (by omega : j < m) hj hm; omega
                exact (naturalLoop_ssubset_of_mem hG₀ hred₀ hne hh_j_in_g0).1.subset
            · have himm := hval₀.immLoopHeader u
              rw [h2, isImmLoopHeader_some_iff] at himm
              exact himm.2.2 g hgu hu_g0
          rcases naturalLoop_nested_or_disjoint hG hred D h_j g with hsub | hsup | hdisj
          · exact hsub
          · by_cases hEq : h_j = g
            · rw [hEq]
            · exfalso
              have hg_in_hj : g ∈ naturalLoop G₀ D₀ h_j :=
                deleteEdge_naturalLoop_subset hred₀ hG D₀ D h_j
                  (hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hu_g)))
              have hhj_in_g0 : h_j ∈ naturalLoop G₀ D₀ g :=
                hsub0 (mem_naturalLoop_self.mpr
                  (hasBackEdge_of_mem_naturalLoop
                    (deleteEdge_naturalLoop_subset hred₀ hG D₀ D h_j hu_in)))
              exact (naturalLoop_ssubset_of_mem hG₀ hred₀ hEq hhj_in_g0).2 hg_in_hj
          · exact absurd hu_g (Set.disjoint_left.mp hdisj hu_in)
      have hhj_not_b₁ : h_j ∉ body₁ := by
        intro hmem
        rcases (hb₁_s h_j hmem).1 with h1 | ⟨i, hi, g, hg, h2⟩
        · have hlt := hpre_lh h h_j h1; omega
        · have hlt := hpre_lh g h_j h2
          by_cases hEq : i = j
          · subst hEq; rw [hg, Option.some.injEq] at hj; subst hj; omega
          · have hlt2 := chainAt_pre_lt hpre_lh (by omega : i < j) hg hj; omega
      have hnext_eq : lh₁ h_j = chainAt state₀.loopHeaders h (j + 1) := by
        rw [hlh₁_o h_j hhj_not_b₁, chainAt_succ, hj]
      have hwl₁_st : worklist₁ = [] ∧ x' ∈ body₁ ∨ worklist₁ = [x'] ∧ x' ∉ body₁ := by
        rcases hwl_st with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨?_, hb_sub x' h2⟩
          cases hw1 : worklist₁ with
          | nil => rfl
          | cons a as =>
            have hm := (hwl_out₁ a).mp (by rw [hw1]; exact List.mem_cons_self)
            rw [h1] at hm; cases hm.1
        · by_cases hx'1 : x' ∈ body₁
          · left
            refine ⟨?_, hx'1⟩
            cases hw1 : worklist₁ with
            | nil => rfl
            | cons a as =>
              have hm := (hwl_out₁ a).mp (by rw [hw1]; exact List.mem_cons_self)
              rw [h1, List.mem_singleton] at hm
              rcases hm with ⟨rfl, hnot | hb⟩
              · exact absurd hx'1 hnot
              · exact absurd hb h2
          · right
            refine ⟨?_, hx'1⟩
            have hmem_iff : ∀ z : V, z ∈ worklist₁ ↔ z = x' := by
              intro z; rw [hwl_out₁ z, h1, List.mem_singleton]
              exact ⟨fun h => h.1, fun h => ⟨h, Or.inl (h ▸ hx'1)⟩⟩
            have hlen_le : ∀ (f : ℕ) (w0 b0 wl0 : List V) (l0 : V → Option V) (s0 p0 : ℕ),
                (decInnerBFS preds isAnc (Fintype.card V) h h_j f w0 l0 b0 wl0 s0 p0).2.2.1.length
                  ≤ wl0.length := by
              intro f
              induction f with
              | zero => intro _ _ _ _ _ _; exact le_rfl
              | succ f ih =>
                intro w0 b0 wl0 l0 s0 p0
                cases w0 with
                | nil => exact le_rfl
                | cons a as =>
                  rw [decInnerBFS_cons]
                  exact le_trans (ih _ _ _ _ _ _) (List.length_filter_le _ _)
            have hle1 : worklist₁.length ≤ 1 := by
              have hlen := hlen_le (Fintype.card V * Fintype.card V + Fintype.card V + 2) wl body
                worklist lh steps pc
              rw [hbfs_eq, h1] at hlen
              simpa using hlen
            cases hw1 : worklist₁ with
            | nil =>
              have hm := (hmem_iff x').mpr rfl
              rw [hw1] at hm; cases hm
            | cons a as =>
              rw [hw1] at hle1
              cases as with
              | nil =>
                have ha : a = x' := (hmem_iff a).mp (by rw [hw1]; exact List.mem_cons_self)
                rw [ha]
              | cons _ _ => simp at hle1
      by_cases hexit : ((lh₁ h_j).isNone || worklist₁.isEmpty) = true
      · simp only [hexit, ↓reduceIte]
        refine ⟨j + 1, hnext_eq, hnd₁, hb₁_s, hb₁_u, hlh₁_b, hlh₁_o, hcongr₁, ?_⟩
        rcases hwl₁_st with h1 | ⟨hw1, hx'1⟩
        · exact Or.inl h1
        · rw [hw1] at hexit
          simp only [List.isEmpty_cons, Bool.or_false, Option.isNone_iff_eq_none] at hexit
          rw [hexit]
          exact Or.inr ⟨hw1, hx'1, trivial⟩
      · simp only [Bool.not_eq_true] at hexit
        simp only [hexit, Bool.false_eq_true, ↓reduceIte]
        cases hnh1 : lh₁ h_j with
        | none => simp [hnh1] at hexit
        | some nh =>
          dsimp only
          have hchain1 : some nh = chainAt state₀.loopHeaders h (j + 1) := hnh1.symm.trans hnext_eq
          have hwlNext_spec := seedBackPreds_spec preds isAnc lh₁ (Fintype.card V) h nh
            (fun v => lh₁ v == some h || lh₁ v == some nh) body₁
          have hflh_eq₁ : ∀ z : V,
              findLoopHead lh₁ isAnc (Fintype.card V) z h =
                findLoopHead state₀.loopHeaders isAnc (Fintype.card V) z h :=
            fun z => findLoopHead_congr_of_stop hrefl hcongr₁ (Fintype.card V) z
          apply decOuterLoop_spec hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y hmin_aff hpreds hisAnc hx'_lh
            k (j + 1) (some nh) _ lh₁ body₁ worklist₁ (s1 + 1) pc1 (by omega) hchain1 hnd₁ hb₁_s
            hb₁_u hlh₁_b hlh₁_o hcongr₁ hwl₁_st
          intro g hg_eq
          rw [Option.some.injEq] at hg_eq; subst hg_eq
          refine ⟨hwlNext_spec.1, fun v => ?_⟩
          rw [hwlNext_spec.2 v]
          constructor
          · rintro ⟨z, hz, hne, hanc, hv, hok, hnb⟩
            rw [hflh_eq₁ z] at hv
            simp only [Bool.or_eq_true, beq_iff_eq] at hok
            exact ⟨z, hz, hne, hanc, hv, hok, hnb⟩
          · rintro ⟨z, hz, hne, hanc, hv, hok, hnb⟩
            refine ⟨z, hz, hne, hanc, by rw [hflh_eq₁ z]; exact hv, ?_, hnb⟩
            simp only [Bool.or_eq_true, beq_iff_eq]; exact hok

end DecrementalOuter

end Papers.arxiv_2604_13664
