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
public import Papers.arxiv_2604_13664.DecrementalOuter

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Correctness of Decremental LNF Maintenance (`arXiv:2604.13664`, Theorem 4.3)

This module proves **Theorem 4.3**: Algorithm 3 (`removeEdgeLNF`, `fig:removeedgelnf`) maintains
the valid Havlak loop nesting forest after deleting any edge `(x, y)` that preserves flow-graph
reachability, relative to any post-deletion DFS spanning tree `D`.

## Main results

* `Papers.arxiv_2604_13664.removeEdgeLNF_correct`: **Theorem 4.3** — `removeEdgeLNF` outputs a
  valid Havlak LNF for `(deleteEdge G₀ x y, D)`.
* `Papers.arxiv_2604_13664.removeEdgeLNF_correct_nonTree`: specialization when `(x, y)` is not
  a tree edge of `D₀` (`D = dfsTreeOfDeleteNonTree D₀ hnt`).
-/

public section

namespace Papers.arxiv_2604_13664

section DecrementalCorrectness

variable {V : Type*}

private lemma validLNF_of_same_loops {G₀ : Digraph V} {r x y : V}
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (hxy_ne : x ≠ y)
    (hnl_eq : ∀ g : V, naturalLoop (deleteEdge G₀ x y) D g = naturalLoop G₀ D₀ g)
    (hhb_iff : ∀ g : V, HasBackEdge (deleteEdge G₀ x y) D g ↔ HasBackEdge G₀ D₀ g) :
    IsValidLNF (deleteEdge G₀ x y) D state₀ := by
  let G := deleteEdge G₀ x y
  rw [isValidLNF_iff]
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [hval₀.loopType_eq v]
    have hadj : G.Adj v v ↔ G₀.Adj v v := by
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, fun ⟨h1, h2⟩ => hxy_ne (h1.symm.trans h2)⟩
    cases hlt : canonicalLoopType G₀ D₀ v with
    | nonHeader =>
      have ⟨h1, h2⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt
      exact (canonicalLoopType_eq_nonHeader_iff.mpr
        ⟨fun hb => h1 ((hhb_iff v).mp hb), fun ha => h2 (hadj.mp ha)⟩).symm
    | selfLoop =>
      have ⟨h1, h2⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt
      exact (canonicalLoopType_eq_selfLoop_iff.mpr
        ⟨fun hb => h1 ((hhb_iff v).mp hb), hadj.mpr h2⟩).symm
    | reducible =>
      have h1 := canonicalLoopType_eq_reducible_iff.mp hlt
      exact (canonicalLoopType_eq_reducible_iff.mpr ((hhb_iff v).mpr h1)).symm
  · have himm0 := hval₀.immLoopHeader v
    cases hlv : state₀.loopHeaders v with
    | none =>
      rw [hlv, isImmLoopHeader_none_iff] at himm0
      rw [isImmLoopHeader_none_iff]
      intro g hg; rw [hnl_eq g]; exact himm0 g hg
    | some g =>
      rw [hlv, isImmLoopHeader_some_iff] at himm0
      rw [isImmLoopHeader_some_iff]
      refine ⟨himm0.1, by rw [hnl_eq]; exact himm0.2.1, fun h' hh' hv => ?_⟩
      rw [hnl_eq] at hv
      rw [hnl_eq, hnl_eq]
      exact himm0.2.2 h' hh' hv

/-- Core handler for Branch 5 of `removeEdgeLNFWithWork`: once the innermost affected header `h`
and seed `x' = findLoopHead state₀.loopHeaders isAnc cardV x h` are resolved, the three loops
(`seedBackPreds`, `decOuterLoop`, `decEvictLoop`) produce a valid Havlak LNF for `(G, D)`. -/
private lemma removeEdgeLNF_resolved_correct [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y h x' : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (hxy_ne : x ≠ y)
    (hh_ne_x : h ≠ x) (hh_x : x ∈ naturalLoop G₀ D₀ h) (hh_y : y ∈ naturalLoop G₀ D₀ h)
    (hmin_aff : ∀ g : V, (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
      IsLoopAncestor state₀ g h)
    {preds : V → List V} (hpreds : ∀ v w : V, w ∈ preds v ↔ (deleteEdge G₀ x y).Adj w v)
    {isAnc : V → V → Bool} (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (hx'_eq : x' = findLoopHead state₀.loopHeaders isAnc (Fintype.card V) x h) :
    let cardV := Fintype.card V
    let wl0 := seedBackPreds preds isAnc state₀.loopHeaders cardV h h
      (fun v => state₀.loopHeaders v == some h) []
    let lt :=
      if wl0.isEmpty && state₀.loopTypes h == .reducible then
        Function.update state₀.loopTypes h
          (if h ∈ preds h then .selfLoop else .nonHeader)
      else state₀.loopTypes
    let (newHead?, lh₁, body₁, worklist₁, s1, pc1) :=
      decOuterLoop preds isAnc cardV h (cardV + 2) (some h) wl0
        state₀.loopHeaders [] [x'] 1 (preds h).length
    let (lh₂, _, _) :=
      decEvictLoop preds isAnc cardV h newHead? body₁ (cardV * cardV + cardV + 2)
        worklist₁ lh₁ s1 pc1
    IsValidLNF (deleteEdge G₀ x y) D { loopTypes := lt, loopHeaders := lh₂ } ∧
      (∀ v : V, lh₂ v ≠ state₀.loopHeaders v → state₀.loopHeaders v = some h) ∧
      (∀ v : V, lt v ≠ state₀.loopTypes v → v = h) := by
  let G := deleteEdge G₀ x y
  have hle : G ≤ G₀ := deleteEdge_le G₀ x y
  have hred : IsReducible G r := hred₀.anti hle
  have hpre_lh : ∀ a b : V, state₀.loopHeaders b = some a → D.pre a < D.pre b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
  have hanc_lh : ∀ a b : V, state₀.loopHeaders b = some a → IsTreeAncestor D.tree a b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.1
  have hrefl : isAnc h h = true := (hisAnc h h).mpr (isTreeAncestor_refl D.tree h)
  have hx'_lh : state₀.loopHeaders x' = some h := by
    rw [hx'_eq]
    exact flh_lh_eq_of_mem_naturalLoop hG₀ hred₀ D₀ D hval₀ hisAnc hh_x hh_ne_x.symm
  set cardV := Fintype.card V
  set wl0 := seedBackPreds preds isAnc state₀.loopHeaders cardV h h
    (fun v => state₀.loopHeaders v == some h) []
  have hwl0_spec := seedBackPreds_spec preds isAnc state₀.loopHeaders cardV h h
    (fun v => state₀.loopHeaders v == some h) []
  have hwl0_empty_iff : wl0.isEmpty = true ↔ ¬ HasBackEdge G D h := by
    rw [List.isEmpty_iff]
    constructor
    · intro hempty hb
      obtain ⟨z, hzh, hz_adj, hz_anc⟩ := hasBackEdge_iff.mp hb
      have hz_in0 : z ∈ naturalLoop G₀ D₀ h :=
        deleteEdge_naturalLoop_subset hred₀ hG D₀ D h
          (mem_naturalLoop_of_backEdge hzh hz_adj hz_anc)
      have hv_lh := flh_lh_eq_of_mem_naturalLoop hG₀ hred₀ D₀ D hval₀ hisAnc hz_in0 hzh
      have hv_in : findLoopHead state₀.loopHeaders isAnc cardV z h ∈ wl0 :=
        (hwl0_spec.2 _).mpr
          ⟨z, (hpreds h z).mpr hz_adj, hzh, (hisAnc h z).mpr hz_anc, rfl,
            beq_iff_eq.mpr hv_lh, by simp⟩
      rw [hempty] at hv_in; cases hv_in
    · intro hnb
      cases hwl : wl0 with
      | nil => rfl
      | cons v vs =>
        have hv_mem : v ∈ seedBackPreds preds isAnc state₀.loopHeaders cardV h h
            (fun u => state₀.loopHeaders u == some h) [] := by
          change v ∈ wl0; rw [hwl]; exact List.mem_cons_self
        obtain ⟨z, hz_p, hzh, hz_anc, _, _, _⟩ := (hwl0_spec.2 v).mp hv_mem
        exact absurd
          (hasBackEdge_iff.mpr ⟨z, hzh, (hpreds h z).mp hz_p, (hisAnc h z).mp hz_anc⟩) hnb
  set lt :=
    if wl0.isEmpty && state₀.loopTypes h == .reducible then
      Function.update state₀.loopTypes h
        (if h ∈ preds h then .selfLoop else .nonHeader)
    else state₀.loopTypes
  have hlt_eq : ∀ v : V, lt v = canonicalLoopType G D v := by
    intro v
    have hadj_v : G.Adj v v ↔ G₀.Adj v v := by
      constructor
      · exact fun h1 => h1.1
      · exact fun h1 => ⟨h1, fun ⟨h2, h3⟩ => hxy_ne (h2.symm.trans h3)⟩
    by_cases hvh : v = h
    · subst v
      have hb0 : HasBackEdge G₀ D₀ h := hasBackEdge_of_mem_naturalLoop hh_x
      have hlt0 : state₀.loopTypes h = .reducible :=
        (hval₀.loopType_eq h).trans (canonicalLoopType_eq_reducible_iff.mpr hb0)
      dsimp only [lt]
      by_cases hbe : HasBackEdge G D h
      · have hne : wl0.isEmpty = false := by
          cases h1 : wl0.isEmpty
          · rfl
          · exact absurd hbe (hwl0_empty_iff.mp h1)
        simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlt0]
        exact (canonicalLoopType_eq_reducible_iff.mpr hbe).symm
      · have hemp : wl0.isEmpty = true := hwl0_empty_iff.mpr hbe
        simp only [hemp, hlt0, beq_self_eq_true, Bool.and_self, ↓reduceIte, Function.update_self]
        by_cases hself : h ∈ preds h
        · simp only [hself, ↓reduceIte]
          exact (canonicalLoopType_eq_selfLoop_iff.mpr ⟨hbe, (hpreds h h).mp hself⟩).symm
        · simp only [hself, ↓reduceIte]
          exact (canonicalLoopType_eq_nonHeader_iff.mpr
            ⟨hbe, fun ha => hself ((hpreds h h).mpr ha)⟩).symm
    · have hlt_v : lt v = state₀.loopTypes v := by
        dsimp only [lt]
        split_ifs <;> first | exact Function.update_of_ne hvh _ _ | rfl
      rw [hlt_v, hval₀.loopType_eq v]
      have hbe_v : HasBackEdge G D v ↔ HasBackEdge G₀ D₀ v := by
        by_cases hva : IsLoopAncestor state₀ v h
        · have ⟨hb, _, _⟩ := strict_anc_localization hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y hva hvh
          have hb0 : HasBackEdge G₀ D₀ v := by
            rcases (isLoopAncestor_iff.mp hva).cases_head with hEq | ⟨p, hvp, _⟩
            · exact absurd hEq hvh
            · exact hasBackEdge_of_mem_naturalLoop (hval₀.mem_naturalLoop_of_loopHeader hvp).2
          exact ⟨fun _ => hb0, fun _ => hb⟩
        · exact (naturalLoop_eq_of_not_affected hred₀ hG D₀ D
            (fun haff => hva (hmin_aff v haff))).1
      cases hlt0 : canonicalLoopType G₀ D₀ v with
      | nonHeader =>
        have ⟨h1, h2⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
        exact (canonicalLoopType_eq_nonHeader_iff.mpr
          ⟨fun hb => h1 (hbe_v.mp hb), fun ha => h2 (hadj_v.mp ha)⟩).symm
      | selfLoop =>
        have ⟨h1, h2⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
        exact (canonicalLoopType_eq_selfLoop_iff.mpr
          ⟨fun hb => h1 (hbe_v.mp hb), hadj_v.mpr h2⟩).symm
      | reducible =>
        have h1 := canonicalLoopType_eq_reducible_iff.mp hlt0
        exact (canonicalLoopType_eq_reducible_iff.mpr (hbe_v.mpr h1)).symm
  have hlt_loc : ∀ v : V, lt v ≠ state₀.loopTypes v → v = h := by
    intro v hne; by_contra hvh; dsimp only [lt] at hne
    split_ifs at hne <;>
      first | (rw [Function.update_of_ne hvh] at hne; exact hne rfl) | exact hne rfl
  have houter := decOuterLoop_spec hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y hmin_aff hpreds hisAnc hx'_lh
    (cardV + 2) 0 (some h) wl0 state₀.loopHeaders [] [x'] 1 (preds h).length
    (by omega) rfl List.nodup_nil (fun _ hu => by cases hu)
    (fun _ _ ⟨_, hi, _⟩ => by omega) (fun _ hu => by cases hu) (fun _ _ => rfl)
    (fun _ hne => absurd rfl hne) (Or.inr ⟨rfl, by simp⟩) (by
      intro g hg; rw [Option.some.injEq] at hg; subst hg
      refine ⟨hwl0_spec.1, fun v => ?_⟩
      rw [hwl0_spec.2 v]
      constructor
      · rintro ⟨z, hz, hne, hanc, hv, hok, hnb⟩
        exact ⟨z, hz, hne, hanc, hv, Or.inl (beq_iff_eq.mp hok), hnb⟩
      · rintro ⟨z, hz, hne, hanc, hv, h1 | h2, hnb⟩
        · exact ⟨z, hz, hne, hanc, hv, beq_iff_eq.mpr h1, hnb⟩
        · exact ⟨z, hz, hne, hanc, hv, beq_iff_eq.mpr h2, hnb⟩)
  generalize houter_eq :
    decOuterLoop preds isAnc cardV h (cardV + 2) (some h) wl0 state₀.loopHeaders [] [x'] 1
      (preds h).length = outerRes at houter ⊢
  rcases outerRes with ⟨newHead?, lh₁, body₁, worklist₁, s1, pc1⟩
  dsimp only at houter ⊢
  obtain ⟨j', hnh_eq, hnd₁, hb₁_s, hb₁_u, hlh₁_b, hlh₁_o, hcongr₁, hwl₁_st⟩ := houter
  have hu_walk_x : ∀ (u : V), state₀.loopHeaders u = some h → u ∉ naturalLoop G D h →
      ∃ l_ux, IsWalk G u x l_ux ∧ ∀ a ∈ l_ux, a ∈ naturalLoop G₀ D₀ h ∧ a ≠ h := by
    intro u hu_lh hu_not_h
    have hu_in0 := (hval₀.mem_naturalLoop_of_loopHeader hu_lh).2
    have hu_ne_h : u ≠ h := (hval₀.mem_naturalLoop_of_loopHeader hu_lh).1.symm
    obtain ⟨_, hcs⟩ := mem_naturalLoop_iff.mp hu_in0
    rcases hcs with rfl | ⟨z, hzh, hz0, hz_anc0, huz⟩
    · exact absurd rfl hu_ne_h
    have hux_G : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) u x := by
      rcases reflTransGen_deleteEdge_split (x := x) (y := y) huz with hG_rt | ⟨_, _, _, hux, _⟩
      · by_cases hzx : z = x ∧ h = y
        · rcases hzx with ⟨rfl, rfl⟩; exact hG_rt
        · exfalso
          have hzG : G.Adj z h := ⟨hz0, hzx⟩
          have hz_anc := (deleteEdge_backEdge_iff hred₀ hG D₀ D hzG).mpr hz_anc0
          exact hu_not_h (mem_naturalLoop_of_reflTransGen hG_rt
            (mem_naturalLoop_of_backEdge hzh hzG hz_anc))
      · exact hux
    obtain ⟨l, hl, hl_av⟩ := reflTransGen_avoid_to_walk hu_ne_h hux_G
    refine ⟨l, hl, fun a ha => ⟨?_, hl_av a ha⟩⟩
    obtain ⟨_, l_ax, _, hl_ax, _, hsub_ax, _, _⟩ := hl.split_first ha
    exact mem_naturalLoop_of_reflTransGen
      ((hl_ax.mono hle).avoid_set_reflTransGen (S := {h})
        (fun b hb hbh => hl_av b (hsub_ax b hb) (Set.mem_singleton_iff.mp hbh))) hh_x
  have hall_U₀_in_of_x' : ∀ {k : ℕ} {g : V}, chainAt state₀.loopHeaders h k = some g →
      x' ∈ naturalLoop G D g → ∀ u : V, state₀.loopHeaders u = some h → u ∈ naturalLoop G D g := by
    intro k g hg hx'_in u hu_lh
    by_cases hu_h : u ∈ naturalLoop G D h
    · by_cases hk0 : k = 0
      · subst hk0; rw [chainAt_zero, Option.some.injEq] at hg; exact hg ▸ hu_h
      · have hne : h ≠ g := by
          intro hEq; subst hEq
          have hlt := chainAt_pre_lt hpre_lh (by omega : 0 < k) rfl hg; omega
        have ⟨_, hh_in_g, _⟩ := strict_anc_localization hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y
          (isLoopAncestor_iff.mpr (chainAt_reflTransGen hg)) hne.symm
        exact (naturalLoop_ssubset_of_mem hG hred hne hh_in_g).1.subset hu_h
    · obtain ⟨l, hl, hl_in⟩ := hu_walk_x u hu_lh hu_h
      have hanc_gh : IsTreeAncestor D.tree g h := by
        have hrt := chainAt_reflTransGen hg
        clear * - hrt hanc_lh
        induction hrt with
        | refl => exact isTreeAncestor_refl D.tree g
        | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
      have hx_in_g : x ∈ naturalLoop G D g :=
        ((flh_mem_naturalLoop_iff hG₀ hred₀ hG D₀ D hval₀ hmin_aff hisAnc x).2.2
          g hanc_gh).mpr (hx'_eq ▸ hx'_in)
      have hno_g : ∀ a ∈ l, a ≠ g := by
        intro a ha hEq; subst hEq
        have ⟨ha_in, ha_ne⟩ := hl_in a ha
        have hlt_ah : D.pre a ≤ D.pre h := by
          by_cases h1 : a = h
          · rw [h1]
          · exact le_of_lt (D.strict_interval_iff.mpr ⟨h1, hanc_gh⟩).1
        have hlt_ha : D.pre h < D.pre a :=
          (D.strict_interval_iff.mpr ⟨ha_ne.symm,
            dominates_implies_isTreeAncestor D
              (dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ ha_in))⟩).1
        omega
      exact mem_naturalLoop_of_reflTransGen
        (hl.avoid_set_reflTransGen (S := {g})
          (fun a ha hag => hno_g a ha (Set.mem_singleton_iff.mp hag))) hx_in_g
  generalize hevict_eq :
    decEvictLoop preds isAnc cardV h newHead? body₁ (cardV * cardV + cardV + 2) worklist₁ lh₁ s1
      pc1 = evictRes
  rcases evictRes with ⟨lh₂, s2, pc2⟩
  have hlh₂_main :
      (∀ v : V, lh₂ v ≠ state₀.loopHeaders v → state₀.loopHeaders v = some h) ∧
      (∀ v : V, state₀.loopHeaders v = some h → IsImmLoopHeader G D v (lh₂ v)) := by
    rcases hwl₁_st with ⟨hwl1_nil, hx'_b₁⟩ | ⟨hwl1_eq, hx'_not_b₁, hnh_spec⟩
    · rw [hwl1_nil] at hevict_eq
      rw [decEvictLoop_nil] at hevict_eq
      have hEq : lh₂ = lh₁ := congrArg Prod.fst hevict_eq.symm
      rw [hEq]
      refine ⟨fun v hv => (hcongr₁ v hv).1, fun v hv_lh => ?_⟩
      obtain ⟨i, hi, g, hg, hx'_in⟩ := (hb₁_s x' hx'_b₁).2
      have hv_in : v ∈ naturalLoop G D g := hall_U₀_in_of_x' hg hx'_in v hv_lh
      exact hlh₁_b v (hb₁_u v hv_lh ⟨i, hi, g, hg, hv_in⟩)
    · by_cases hnh_eq_h : newHead? = some h
      · have hEq : lh₂ = lh₁ := by
          have h1 := decEvictLoop_eq_of_eq_some_h preds isAnc cardV h body₁
            (cardV * cardV + cardV + 2) worklist₁ lh₁ s1 pc1 (by
              intro u hu; rw [hwl1_eq, List.mem_singleton] at hu; subst hu
              rw [hlh₁_o u hx'_not_b₁, hx'_lh])
          rw [hnh_eq_h] at hevict_eq
          rw [hevict_eq] at h1
          exact h1
        rw [hEq]
        rw [hnh_eq_h] at hnh_spec
        refine ⟨fun v hv => (hcongr₁ v hv).1, fun v hv_lh => ?_⟩
        by_cases hvb : v ∈ body₁
        · exact hlh₁_b v hvb
        · rw [hlh₁_o v hvb, hv_lh, isImmLoopHeader_some_iff]
          have hv_in_h : v ∈ naturalLoop G D h := hall_U₀_in_of_x' (k := 0) rfl hnh_spec v hv_lh
          have himm0 := hval₀.immLoopHeader v
          rw [hv_lh, isImmLoopHeader_some_iff] at himm0
          refine ⟨himm0.1, hv_in_h, fun g hgv hv_g => ?_⟩
          have hv_g0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D g hv_g
          have hsub0 := himm0.2.2 g hgv hv_g0
          rcases naturalLoop_nested_or_disjoint hG hred D h g with hsub | hsup | hdisj
          · exact hsub
          · by_cases hhg : h = g
            · rw [hhg]
            · exfalso
              have hg_in_h0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D h
                (hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hv_g)))
              exact (naturalLoop_ssubset_of_mem hG₀ hred₀ hhg
                (hsub0 (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hh_x)))).2 hg_in_h0
          · exact absurd hv_g (Set.disjoint_left.mp hdisj hv_in_h)
      · have hnh_ok : newHead? = none ∨ ∃ g : V, newHead? = some g ∧ isAnc g h = true := by
          cases h1 : newHead? with
          | none => exact Or.inl rfl
          | some g =>
            refine Or.inr ⟨g, rfl, (hisAnc g h).mpr ?_⟩
            have hrt := chainAt_reflTransGen (hnh_eq.symm.trans h1)
            clear * - hrt hanc_lh
            induction hrt with
            | refl => exact isTreeAncestor_refl D.tree g
            | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
        have hev_fuel : (Finset.univ.filter fun u : V => lh₁ u = some h).card + 1 ≤
            cardV * cardV + cardV + 2 := by
          have : (Finset.univ.filter fun u : V => lh₁ u = some h).card ≤ cardV :=
            le_trans (Finset.card_filter_le _ _) (by simp [cardV])
          nlinarith
        have hev_spec := decEvictLoop_spec preds isAnc cardV h newHead? body₁ state₀.loopHeaders
          hrefl hnh_eq_h hnh_ok (cardV * cardV + cardV + 2) worklist₁ lh₁ s1 pc1 hev_fuel
          (by rw [hwl1_eq]; exact List.nodup_singleton x')
          (fun u hu => by
            rw [hwl1_eq, List.mem_singleton] at hu; subst hu
            exact ⟨(hlh₁_o u hx'_not_b₁).trans hx'_lh, hx'_not_b₁⟩)
          hcongr₁
        rw [hevict_eq] at hev_spec
        dsimp only at hev_spec
        obtain ⟨hwl₂', hdiff₂', hclosed₂', _, _⟩ := hev_spec
        have hloc₂ : ∀ v : V, lh₂ v ≠ state₀.loopHeaders v → state₀.loopHeaders v = some h := by
          intro v hv
          by_cases hchg : lh₂ v = lh₁ v
          · rw [hchg] at hv; exact (hcongr₁ v hv).1
          · have ⟨h1, hnb, _⟩ := hdiff₂' v hchg
            rw [hlh₁_o v hnb] at h1; exact h1
        have hevict_all :
            ∀ u : V, state₀.loopHeaders u = some h → u ∉ body₁ → lh₂ u = newHead? := by
          intro u hu_lh hu_nb
          by_contra hne_nh
          have hu_lh₁ : lh₁ u = some h := (hlh₁_o u hu_nb).trans hu_lh
          have hu_lh₂ : lh₂ u = some h := by
            by_cases hchg : lh₂ u = lh₁ u
            · exact hchg.trans hu_lh₁
            · exact absurd (hdiff₂' u hchg).2.2 hne_nh
          have hu_not_h : u ∉ naturalLoop G D h := by
            intro hu_h
            have hj'_pos : 0 < j' := by
              by_contra h0; have hj0 : j' = 0 := by omega
              subst hj0; rw [chainAt_zero] at hnh_eq; exact hnh_eq_h hnh_eq
            exact hu_nb (hb₁_u u hu_lh ⟨0, hj'_pos, h, rfl, hu_h⟩)
          obtain ⟨l, hl, hl_in⟩ := hu_walk_x u hu_lh hu_not_h
          have hl_flh_ok : ∀ w ∈ l,
              let p := findLoopHead state₀.loopHeaders isAnc cardV w h
              state₀.loopHeaders p = some h ∧ p ∉ body₁ := by
            intro w hw
            have ⟨hw_in0, hw_ne⟩ := hl_in w hw
            set p := findLoopHead state₀.loopHeaders isAnc cardV w h
            have hp_lh : state₀.loopHeaders p = some h :=
              flh_lh_eq_of_mem_naturalLoop hG₀ hred₀ D₀ D hval₀ hisAnc hw_in0 hw_ne
            refine ⟨hp_lh, fun hp_b => ?_⟩
            obtain ⟨i, hi_lt, g_i, hg_i, hp_in_gi⟩ := (hb₁_s p hp_b).2
            have hanc_gih : IsTreeAncestor D.tree g_i h := by
              have hrt := chainAt_reflTransGen hg_i
              clear * - hrt hanc_lh
              induction hrt with
              | refl => exact isTreeAncestor_refl D.tree g_i
              | tail _ hs ih => exact isTreeAncestor_trans ih (hanc_lh _ _ hs)
            have hw_in_gi : w ∈ naturalLoop G D g_i :=
              ((flh_mem_naturalLoop_iff hG₀ hred₀ hG D₀ D hval₀ hmin_aff hisAnc w).2.2
                g_i hanc_gih).mpr hp_in_gi
            obtain ⟨l_uw, _, hl_uw, _, hsub_uw, _, _, _⟩ := hl.split_first hw
            have hno_gi : ∀ a ∈ l_uw, a ≠ g_i := by
              intro a ha hEq; subst hEq
              have ⟨ha_in, ha_ne⟩ := hl_in a (hsub_uw a ha)
              have hle_pre : D.pre a ≤ D.pre h := by
                by_cases h1 : a = h
                · rw [h1]
                · exact le_of_lt (D.strict_interval_iff.mpr ⟨h1, hanc_gih⟩).1
              have hlt_pre : D.pre h < D.pre a :=
                (D.strict_interval_iff.mpr ⟨ha_ne.symm,
                  dominates_implies_isTreeAncestor D
                    (dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ ha_in))⟩).1
              omega
            have hu_in_gi : u ∈ naturalLoop G D g_i :=
              mem_naturalLoop_of_reflTransGen
                (hl_uw.avoid_set_reflTransGen (S := {g_i})
                  (fun a ha hag => hno_gi a ha (Set.mem_singleton_iff.mp hag))) hw_in_gi
            exact hu_nb (hb₁_u u hu_lh ⟨i, hi_lt, g_i, hg_i, hu_in_gi⟩)
          let E : Set V := { a | lh₂ (findLoopHead state₀.loopHeaders isAnc cardV a h) ≠ some h }
          have hx_in_E : x ∈ E := by
            change lh₂ (findLoopHead state₀.loopHeaders isAnc cardV x h) ≠ some h
            rw [← hx'_eq, hwl₂' x' (by rw [hwl1_eq]; exact List.mem_cons_self)]
            exact hnh_eq_h
          have hu_flh : findLoopHead state₀.loopHeaders isAnc cardV u h = u := by
            have hpos : 0 < cardV := Fintype.card_pos_iff.mpr ⟨u⟩
            cases hcv : cardV with
            | zero => omega
            | succ c' =>
              rw [findLoopHead_succ, hu_lh]; dsimp only; rw [hrefl]; simp only [↓reduceIte]
          have hu_notin_E : u ∉ E := by
            change ¬ lh₂ (findLoopHead state₀.loopHeaders isAnc cardV u h) ≠ some h
            rw [hu_flh]; exact not_not.mpr hu_lh₂
          obtain ⟨q, l₁, _, hqE, hl₁, _, hl₁_sub, _, hl₁_drop⟩ :=
            hl.split_first_set (S := E) ⟨x, hl.getLast_mem, hx_in_E⟩
          have hqu : q ≠ u := fun hEq => hu_notin_E (hEq ▸ hqE)
          have hl₁_len : 2 ≤ l₁.length := by
            cases l₁ with
            | nil => exact absurd rfl hl₁.ne_nil
            | cons a rest =>
              cases rest with
              | nil =>
                have h1 : a = u := Option.some.inj hl₁.head?
                have h2 : a = q := Option.some.inj hl₁.getLast?
                exact absurd (h2.symm.trans h1) hqu
              | cons _ _ => simp
          obtain ⟨w, huw, hwq, huw_sub⟩ := hl₁.dropLast_snoc hl₁_len
          have hw_notin_E : w ∉ E := hl₁_drop.1 w huw.getLast_mem
          have hw_mem_l : w ∈ l := hl₁_sub w (huw_sub w huw.getLast_mem)
          have hq_mem_l : q ∈ l := hl₁_sub q hl₁.getLast_mem
          set p := findLoopHead state₀.loopHeaders isAnc cardV q h
          have ⟨hp_lh, hp_nb⟩ := hl_flh_ok q hq_mem_l
          have ⟨hw'_lh, hw'_nb⟩ := hl_flh_ok w hw_mem_l
          have hw'_lh₂ : lh₂ (findLoopHead state₀.loopHeaders isAnc cardV w h) = some h :=
            not_not.mp hw_notin_E
          have hp_chg : lh₂ p ≠ lh₁ p := by
            rw [hlh₁_o p hp_nb, hp_lh]; exact hqE
          by_cases hpq : p = q
          · have hq_lh : state₀.loopHeaders q = some h := hpq ▸ hp_lh
            have hq_chg : lh₂ q ≠ lh₁ q := hpq ▸ hp_chg
            have hwq_ne : w ≠ q := fun hEq => hw_notin_E (hEq ▸ hqE)
            by_cases hback : isAnc q w = true
            · have hq_not_anc : ¬ IsTreeAncestor D.tree q h := by
                intro hqh
                have hle_pre : D.pre q ≤ D.pre h := by
                  by_cases h1 : q = h
                  · rw [h1]
                  · exact le_of_lt (D.strict_interval_iff.mpr ⟨h1, hqh⟩).1
                have hlt_pre := hpre_lh h q hq_lh; omega
              have hw_in_q0 : w ∈ naturalLoop G₀ D₀ q :=
                deleteEdge_naturalLoop_subset hred₀ hG D₀ D q
                  (mem_naturalLoop_of_backEdge hwq_ne hwq ((hisAnc q w).mp hback))
              have hrt_qw := isLoopAncestor_iff.mp ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀
                hred₀ (hasBackEdge_of_mem_naturalLoop hw_in_q0)).mp hw_in_q0)
              have hflh_w_eq_q := flh_eq_of_not_isAnc hred₀ D₀ D hval₀ hisAnc hq_not_anc hq_lh
                (isTreeAncestor_refl D.tree h) hrt_qw
              rw [hflh_w_eq_q] at hw'_lh₂
              rw [← hpq] at hw'_lh₂
              exact hqE hw'_lh₂
            · simp only [Bool.not_eq_true] at hback
              exact hw'_nb (hclosed₂' q hq_chg w ((hpreds q w).mpr hwq) hwq_ne hback hw'_lh₂)
          · obtain ⟨hp_not_anc, hnl_p_eq, hq_in_p⟩ :=
              (flh_mem_naturalLoop_iff hG₀ hred₀ hG D₀ D hval₀ hmin_aff hisAnc q).2.1 hpq
            have hw_in_p : w ∈ naturalLoop G D p := by
              by_cases hwp : w = p
              · rw [hwp]; exact mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hq_in_p)
              · exact mem_naturalLoop_of_adj_ne hwq hq_in_p (Ne.symm hpq) hwp
            have hrt_pw := isLoopAncestor_iff.mp ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀
              hred₀ (hasBackEdge_of_mem_naturalLoop (hnl_p_eq ▸ hw_in_p))).mp (hnl_p_eq ▸ hw_in_p))
            have hflh_w_eq_p := flh_eq_of_not_isAnc hred₀ D₀ D hval₀ hisAnc hp_not_anc hp_lh
              (isTreeAncestor_refl D.tree h) hrt_pw
            rw [hflh_w_eq_p] at hw'_lh₂
            exact hqE hw'_lh₂
        refine ⟨hloc₂, fun v hv_lh => ?_⟩
        by_cases hvb : v ∈ body₁
        · have hsame : lh₂ v = lh₁ v := by
            by_contra hchg; exact (hdiff₂' v hchg).2.1 hvb
          rw [hsame]; exact hlh₁_b v hvb
        · rw [hevict_all v hv_lh hvb]
          cases hnh_val : newHead? with
          | none =>
            rw [isImmLoopHeader_none_iff]
            intro g hgv hv_g
            have hv_g0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D g hv_g
            have himm0 := hval₀.immLoopHeader v
            rw [hv_lh, isImmLoopHeader_some_iff] at himm0
            have hh_in_g0 : h ∈ naturalLoop G₀ D₀ g :=
              himm0.2.2 g hgv hv_g0 (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hh_x))
            have hg_anc_h : IsLoopAncestor state₀ g h :=
              (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                (hasBackEdge_of_mem_naturalLoop hh_in_g0)).mp hh_in_g0
            obtain ⟨m, hm⟩ := exists_chainAt_of_reflTransGen (isLoopAncestor_iff.mp hg_anc_h)
            have hm_lt : m < j' := by
              by_contra hge; push Not at hge
              have hnone := chainAt_none_of_le hge (hnh_eq.symm.trans hnh_val)
              rw [hm] at hnone; cases hnone
            exact hvb (hb₁_u v hv_lh ⟨m, hm_lt, g, hm, hv_g⟩)
          | some g =>
            rw [hnh_val] at hnh_spec
            have hg_chain : chainAt state₀.loopHeaders h j' = some g := hnh_eq.symm.trans hnh_val
            have hv_in_g : v ∈ naturalLoop G D g := hall_U₀_in_of_x' hg_chain hnh_spec v hv_lh
            have hgv : g ≠ v := by
              have hlt := hpre_lh h v hv_lh
              have hle_gh : D.pre g ≤ D.pre h := by
                have hrt := chainAt_reflTransGen hg_chain
                clear * - hrt hpre_lh
                induction hrt with
                | refl => exact le_rfl
                | tail _ hs ih => exact le_trans ih (le_of_lt (hpre_lh _ _ hs))
              intro hEq; subst hEq; omega
            rw [isImmLoopHeader_some_iff]
            refine ⟨hgv, hv_in_g, fun g' hg'v hv_g' => ?_⟩
            have hv_g'0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D g' hv_g'
            have himm0 := hval₀.immLoopHeader v
            rw [hv_lh, isImmLoopHeader_some_iff] at himm0
            have hh_in_g'0 : h ∈ naturalLoop G₀ D₀ g' :=
              himm0.2.2 g' hg'v hv_g'0
                (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hh_x))
            have hg'_anc_h : IsLoopAncestor state₀ g' h :=
              (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                (hasBackEdge_of_mem_naturalLoop hh_in_g'0)).mp hh_in_g'0
            obtain ⟨m, hm⟩ := exists_chainAt_of_reflTransGen (isLoopAncestor_iff.mp hg'_anc_h)
            have hj'_le_m : j' ≤ m := by
              by_contra hlt; push Not at hlt
              exact hvb (hb₁_u v hv_lh ⟨m, hlt, g', hm, hv_g'⟩)
            by_cases hEq : j' = m
            · subst hEq; rw [hg_chain, Option.some.injEq] at hm; rw [hm]
            · have hrt := (chainAt_transGen_of_lt (by omega : j' < m) hg_chain hm).to_reflTransGen
              have hg_in_g'0 : g ∈ naturalLoop G₀ D₀ g' :=
                hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀
                  (hasBackEdge_of_mem_naturalLoop hh_in_g'0) (isLoopAncestor_iff.mpr hrt)
              have hne_gg' : g ≠ g' := by
                intro h1; subst h1
                have hlt := chainAt_pre_lt hpre_lh (by omega : j' < m) hg_chain hm; omega
              rcases naturalLoop_nested_or_disjoint hG hred D g g' with hsub | hsup | hdisj
              · exact hsub
              · exfalso
                have hg'_in_g0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D g
                  (hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hv_g')))
                exact (naturalLoop_ssubset_of_mem hG₀ hred₀ hne_gg' hg_in_g'0).2 hg'_in_g0
              · exact absurd hv_g' (Set.disjoint_left.mp hdisj hv_in_g)
  rw [houter_eq]
  dsimp only
  rw [hevict_eq]
  dsimp only
  refine ⟨?_, hlh₂_main.1, hlt_loc⟩
  rw [isValidLNF_iff]
  refine ⟨hlt_eq, fun v => ?_⟩
  by_cases hv_U₀ : state₀.loopHeaders v = some h
  · exact hlh₂_main.2 v hv_U₀
  · have hsame : lh₂ v = state₀.loopHeaders v := by
      by_contra hne; exact hv_U₀ (hlh₂_main.1 v hne)
    dsimp only
    rw [hsame]
    have himm0 := hval₀.immLoopHeader v
    cases hlv : state₀.loopHeaders v with
    | none =>
      rw [hlv, isImmLoopHeader_none_iff] at himm0
      rw [isImmLoopHeader_none_iff]
      intro g hgv hv_g
      exact himm0 g hgv (deleteEdge_naturalLoop_subset hred₀ hG D₀ D g hv_g)
    | some g =>
      rw [hlv, isImmLoopHeader_some_iff] at himm0
      rw [isImmLoopHeader_some_iff]
      have hg_ne_h : g ≠ h := fun hEq => hv_U₀ (hEq ▸ hlv)
      have hv_in_g : v ∈ naturalLoop G D g := by
        by_cases hga : IsLoopAncestor state₀ g h
        · obtain ⟨_, hh_in_g, hout_g⟩ :=
            strict_anc_localization hG₀ hred₀ hG D₀ D hval₀ hh_x hh_y hga hg_ne_h
          by_cases hv_in_h0 : v ∈ naturalLoop G₀ D₀ h
          · by_cases hvh : v = h
            · rw [hvh]; exact hh_in_g
            · exfalso
              have hsub := himm0.2.2 h (Ne.symm hvh) hv_in_h0
              have hg_in_h0 : g ∈ naturalLoop G₀ D₀ h :=
                hsub (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm0.2.1))
              have hdom_hg : Dominates G₀ r h g :=
                header_dominates_of_mem_naturalLoop hred₀ hg_in_h0
              have hdom_gh : Dominates G₀ r g h := hval₀.dominates_of_isLoopAncestor hred₀ hga
              exact hg_ne_h (dominates_antisymm (hG₀.reachable h) hdom_gh hdom_hg)
          · exact (hout_g v hv_in_h0).mpr himm0.2.1
        · have hnl_eq := (naturalLoop_eq_of_not_affected hred₀ hG D₀ D
            (fun haff => hga (hmin_aff g haff))).2
          exact hnl_eq ▸ himm0.2.1
      refine ⟨himm0.1, hv_in_g, fun g' hg'v hv_g' => ?_⟩
      have hsub0 := himm0.2.2 g' hg'v (deleteEdge_naturalLoop_subset hred₀ hG D₀ D g' hv_g')
      rcases naturalLoop_nested_or_disjoint hG hred D g g' with hsub | hsup | hdisj
      · exact hsub
      · by_cases hEq : g = g'
        · rw [hEq]
        · exfalso
          have hg'_in_g0 := deleteEdge_naturalLoop_subset hred₀ hG D₀ D g
            (hsup (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hv_g')))
          have hg_in_g'0 : g ∈ naturalLoop G₀ D₀ g' :=
            hsub0 (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm0.2.1))
          exact (naturalLoop_ssubset_of_mem hG₀ hred₀ hEq hg_in_g'0).2 hg'_in_g0
      · exact absurd hv_g' (Set.disjoint_left.mp hdisj hv_in_g)

/-- **Theorem 4.3 (Correctness of decremental maintenance)**: Algorithm 3 (`removeEdgeLNF`,
`fig:removeedgelnf`) maintains the valid Havlak loop nesting forest after deleting an edge `(x, y)`
of a reducible flow graph `(G₀, r)`, relative to any post-deletion DFS spanning tree `D`. -/
theorem removeEdgeLNF_correct [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hxy0 : G₀.Adj x y) (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (deleteEdge G₀ x y) r)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (deleteEdge G₀ x y).Adj w v)
    (isAnc : V → V → Bool) (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (isFwd : V → V → Bool)
    (hisFwd : ∀ a b : V, isFwd a b = true ↔ IsTreeAncestor D.tree a b ∧ a ≠ b)
    (isBackCross : V → V → Bool)
    (hisBackCross : ∀ a b : V, isBackCross a b = true ↔ D.classifyEdge a b = .backCross) :
    IsValidLNF (deleteEdge G₀ x y) D
      (removeEdgeLNF preds isAnc isFwd isBackCross state₀ x y) := by
  let G := deleteEdge G₀ x y
  have hle : G ≤ G₀ := deleteEdge_le G₀ x y
  have hbe_iff : ∀ {u v : V}, G.Adj u v →
      (IsTreeAncestor D.tree v u ↔ IsTreeAncestor D₀.tree v u) :=
    fun huv => deleteEdge_backEdge_iff hred₀ hG D₀ D huv
  have hpre_lh : ∀ a b : V, state₀.loopHeaders b = some a → D.pre a < D.pre b :=
    fun _ _ hab => (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hab).2.2.2
  rw [removeEdgeLNF_eq_fst]
  by_cases hxy : x = y
  · subst hxy
    rw [removeEdgeLNFWithWork_self]
    have hhb : ∀ g : V, HasBackEdge G D g ↔ HasBackEdge G₀ D₀ g := by
      intro g; rw [hasBackEdge_iff, hasBackEdge_iff]
      constructor
      · rintro ⟨z, hzg, hzG, hanc⟩; exact ⟨z, hzg, hle hzG, (hbe_iff hzG).mp hanc⟩
      · rintro ⟨z, hzg, hz0, hanc0⟩
        have hzG : G.Adj z g := ⟨hz0, fun ⟨h1, h2⟩ => hzg (h1.trans h2.symm)⟩
        exact ⟨z, hzg, hzG, (hbe_iff hzG).mpr hanc0⟩
    have hnl : ∀ g : V, naturalLoop G D g = naturalLoop G₀ D₀ g := by
      intro g
      refine Set.Subset.antisymm (deleteEdge_naturalLoop_subset hred₀ hG D₀ D g) fun v hv => ?_
      obtain ⟨hb0, hcs⟩ := mem_naturalLoop_iff.mp hv
      rcases hcs with hvg | ⟨z, hzg, hz0, hanc0, hvz⟩
      · rw [hvg]; exact mem_naturalLoop_self.mpr ((hhb g).mpr hb0)
      · have hzG : G.Adj z g := ⟨hz0, fun ⟨h1, h2⟩ => hzg (h1.trans h2.symm)⟩
        have hz_inG := mem_naturalLoop_of_backEdge hzg hzG ((hbe_iff hzG).mpr hanc0)
        have hrtG : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ g ∧ b ≠ g) v z := by
          clear * - hvz
          induction hvz with
          | refl => exact .refl
          | @tail c d _ hcd ih =>
            by_cases hcd_eq : c = x ∧ d = x
            · rcases hcd_eq with ⟨rfl, rfl⟩; exact ih
            · exact ih.tail ⟨⟨hcd.1, hcd_eq⟩, hcd.2.1, hcd.2.2⟩
        exact mem_naturalLoop_of_reflTransGen hrtG hz_inG
    rw [isValidLNF_iff]
    dsimp only
    refine ⟨fun v => ?_, fun v => ?_⟩
    · by_cases hvx : v = x
      · subst v
        have hna : ¬ G.Adj x x := fun h => h.2 ⟨rfl, rfl⟩
        rw [hval₀.loopType_eq x]
        cases hlt0 : canonicalLoopType G₀ D₀ x with
        | nonHeader =>
          have ⟨_, h2⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
          exact absurd hxy0 h2
        | selfLoop =>
          have ⟨h1, _⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
          simp only [beq_self_eq_true, ↓reduceIte, Function.update_self]
          exact (canonicalLoopType_eq_nonHeader_iff.mpr
            ⟨fun hb => h1 ((hhb x).mp hb), hna⟩).symm
        | reducible =>
          have h1 := canonicalLoopType_eq_reducible_iff.mp hlt0
          simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
          rw [hval₀.loopType_eq x, hlt0]
          exact (canonicalLoopType_eq_reducible_iff.mpr ((hhb x).mpr h1)).symm
      · have hlt_v : (if (state₀.loopTypes x == .selfLoop) = true then
            Function.update state₀.loopTypes x .nonHeader else state₀.loopTypes) v =
              state₀.loopTypes v := by
          split_ifs <;> first | exact Function.update_of_ne hvx _ _ | rfl
        rw [hlt_v, hval₀.loopType_eq v]
        have hadj : G.Adj v v ↔ G₀.Adj v v := ⟨fun h => h.1, fun h => ⟨h, fun ⟨h1, _⟩ => hvx h1⟩⟩
        cases hlt0 : canonicalLoopType G₀ D₀ v with
        | nonHeader =>
          have ⟨h1, h2⟩ := canonicalLoopType_eq_nonHeader_iff.mp hlt0
          exact (canonicalLoopType_eq_nonHeader_iff.mpr
            ⟨fun hb => h1 ((hhb v).mp hb), fun ha => h2 (hadj.mp ha)⟩).symm
        | selfLoop =>
          have ⟨h1, h2⟩ := canonicalLoopType_eq_selfLoop_iff.mp hlt0
          exact (canonicalLoopType_eq_selfLoop_iff.mpr
            ⟨fun hb => h1 ((hhb v).mp hb), hadj.mpr h2⟩).symm
        | reducible =>
          have h1 := canonicalLoopType_eq_reducible_iff.mp hlt0
          exact (canonicalLoopType_eq_reducible_iff.mpr ((hhb v).mpr h1)).symm
    · have himm0 := hval₀.immLoopHeader v
      cases hlv : state₀.loopHeaders v with
      | none =>
        rw [hlv, isImmLoopHeader_none_iff] at himm0
        rw [isImmLoopHeader_none_iff]
        intro g hg; rw [hnl g]; exact himm0 g hg
      | some g =>
        rw [hlv, isImmLoopHeader_some_iff] at himm0
        rw [isImmLoopHeader_some_iff]
        refine ⟨himm0.1, by rw [hnl]; exact himm0.2.1, fun h' hh' hv => ?_⟩
        rw [hnl] at hv; rw [hnl, hnl]; exact himm0.2.2 h' hh' hv
  · by_cases hskip1 : (isFwd x y || (isBackCross x y && state₀.loopHeaders y == none)) = true
    · rw [removeEdgeLNFWithWork_skip preds isAnc isFwd isBackCross state₀ hxy hskip1]
      dsimp only
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hskip1
      rcases hskip1 with hfwd | ⟨hbc, hly_none⟩
      · have hanc_xy : IsTreeAncestor D.tree x y := ((hisFwd x y).mp hfwd).1
        have hnot_back_xy : ¬ IsTreeAncestor D₀.tree y x := by
          intro hanc0
          have hdom := dominates_mono hle
            ((hred₀.isTreeAncestor_iff_dominates_of_adj D₀ hxy0).mp hanc0)
          exact hxy (isTreeAncestor_antisymm D.arborescence hanc_xy
            (dominates_implies_isTreeAncestor D hdom))
        have hhb : ∀ g : V, HasBackEdge G D g ↔ HasBackEdge G₀ D₀ g := by
          intro g; rw [hasBackEdge_iff, hasBackEdge_iff]
          constructor
          · rintro ⟨z, hzg, hzG, hanc⟩; exact ⟨z, hzg, hle hzG, (hbe_iff hzG).mp hanc⟩
          · rintro ⟨z, hzg, hz0, hanc0⟩
            have hzG : G.Adj z g := ⟨hz0, fun ⟨h1, h2⟩ => hnot_back_xy (h1 ▸ h2 ▸ hanc0)⟩
            exact ⟨z, hzg, hzG, (hbe_iff hzG).mpr hanc0⟩
        have hnl : ∀ g : V, naturalLoop G D g = naturalLoop G₀ D₀ g := by
          intro g
          refine Set.Subset.antisymm (deleteEdge_naturalLoop_subset hred₀ hG D₀ D g) fun v hv => ?_
          obtain ⟨hb0, hcs⟩ := mem_naturalLoop_iff.mp hv
          rcases hcs with hvg | ⟨z, hzg, hz0, hanc0, hvz⟩
          · rw [hvg]; exact mem_naturalLoop_self.mpr ((hhb g).mpr hb0)
          · have hzG : G.Adj z g := ⟨hz0, fun ⟨h1, h2⟩ => hnot_back_xy (h1 ▸ h2 ▸ hanc0)⟩
            have hz_inG := mem_naturalLoop_of_backEdge hzg hzG ((hbe_iff hzG).mpr hanc0)
            have hstep_G : ∀ {a b : V},
                Relation.ReflTransGen (fun u w => G₀.Adj u w ∧ u ≠ g ∧ w ≠ g) a b →
                b ∈ naturalLoop G₀ D₀ g →
                Relation.ReflTransGen (fun u w => G.Adj u w ∧ u ≠ g ∧ w ≠ g) a b := by
              intro a b hrt hb_in
              induction hrt with
              | refl => exact .refl
              | @tail c d hrc hcd ih =>
                have hc_in : c ∈ naturalLoop G₀ D₀ g :=
                  mem_naturalLoop_of_adj_ne hcd.1 hb_in hcd.2.2 hcd.2.1
                by_cases hcd_xy : c = x ∧ d = y
                · rcases hcd_xy with ⟨hc_eq, hd_eq⟩
                  subst c d
                  obtain ⟨lxy, hlxy_T⟩ := exists_isWalk_of_isTreeAncestor hanc_xy
                  have hno_g : ∀ u ∈ lxy, u ≠ g := by
                    intro u hu hEq; subst hEq
                    obtain ⟨lpre, _, hlpre, _, _, _, _, _⟩ := hlxy_T.split_first hu
                    have hle1 : D.pre x ≤ D.pre u := by
                      by_cases h1 : x = u
                      · exact le_of_eq (congrArg D.pre h1)
                      · exact le_of_lt (D.strict_interval_iff.mpr ⟨h1, hlpre.isTreeAncestor⟩).1
                    have hlt2 : D.pre u < D.pre x :=
                      (D.strict_interval_iff.mpr ⟨hcd.2.1.symm,
                        dominates_implies_isTreeAncestor D
                          (dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ hc_in))⟩).1
                    omega
                  exact (ih hc_in).trans ((hlxy_T.mono D.le).avoid_set_reflTransGen (S := {g})
                    (fun u hu hug => hno_g u hu (Set.mem_singleton_iff.mp hug)))
                · exact (ih hc_in).tail ⟨⟨hcd.1, hcd_xy⟩, hcd.2.1, hcd.2.2⟩
            exact mem_naturalLoop_of_reflTransGen
              (hstep_G hvz (mem_naturalLoop_of_backEdge hzg hz0 hanc0)) hz_inG
        exact validLNF_of_same_loops D₀ D hval₀ hxy hnl hhb
      · have hpost_lt : D.post y < D.pre x :=
          D.isBackCross_iff_interval.mp ((hisBackCross x y).mp hbc)
        have hnot_aff : ∀ g : V, ¬ (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) := by
          intro g ⟨_, hx_g, hy_g⟩
          by_cases hyg : y = g
          · subst hyg
            have hanc_yx : IsTreeAncestor D.tree y x :=
              dominates_implies_isTreeAncestor D
                (dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ hx_g))
            have hlt := (D.strict_interval_iff.mpr ⟨Ne.symm hxy, hanc_yx⟩).1
            have hlt2 := D.pre_lt_post x
            have hlt3 := (D.strict_interval_iff.mpr ⟨Ne.symm hxy, hanc_yx⟩).2
            omega
          · have himm_y := hval₀.immLoopHeader y
            rw [hly_none, isImmLoopHeader_none_iff] at himm_y
            exact himm_y g (Ne.symm hyg) hy_g
        exact validLNF_of_same_loops D₀ D hval₀ hxy
          (fun g => (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (hnot_aff g)).2)
          (fun g => (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (hnot_aff g)).1)
    · simp only [Bool.not_eq_true] at hskip1
      have hfwd_f : isFwd x y = false := by
        cases h1 : isFwd x y
        · rfl
        · simp [h1] at hskip1
      have hnanc_xy : ¬ IsTreeAncestor D.tree x y := fun h => by
        have ht := (hisFwd x y).mpr ⟨h, hxy⟩; rw [ht] at hfwd_f; cases hfwd_f
      by_cases hlx_none : (state₀.loopHeaders x == none) = true
      · have hlx : state₀.loopHeaders x = none := beq_iff_eq.mp hlx_none
        rw [removeEdgeLNFWithWork_lh_x_none preds isAnc isFwd isBackCross state₀ hxy hskip1 hlx]
        dsimp only
        have hnot_aff : ∀ g : V, ¬ (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) := by
          intro g ⟨hgx, hx_g, _⟩
          have himm_x := hval₀.immLoopHeader x
          rw [hlx, isImmLoopHeader_none_iff] at himm_x
          exact himm_x g hgx hx_g
        exact validLNF_of_same_loops D₀ D hval₀ hxy
          (fun g => (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (hnot_aff g)).2)
          (fun g => (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (hnot_aff g)).1)
      · simp only [Bool.not_eq_true] at hlx_none
        rw [removeEdgeLNFWithWork_nonTrivial preds isAnc isFwd isBackCross state₀ hxy hskip1
          hlx_none]
        dsimp only
        by_cases hbc : isBackCross x y = true
        · simp only [hbc, ↓reduceIte]
          have hly_ne_none : state₀.loopHeaders y ≠ none := by
            intro h1; simp [hbc, h1] at hskip1
          cases hly : state₀.loopHeaders y with
          | none => exact absurd hly hly_ne_none
          | some hy0 =>
            have hpost_lt : D.post y < D.pre x :=
              D.isBackCross_iff_interval.mp ((hisBackCross x y).mp hbc)
            have hy0_anc := deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hly
            have hhy0_ne_x : hy0 ≠ x := by
              have hlt1 := hy0_anc.2.2.2
              have hlt2 := D.pre_lt_post y
              intro hEq; subst hEq; omega
            have hx_in_hy0 : x ∈ naturalLoop G₀ D₀ hy0 :=
              mem_naturalLoop_of_adj_ne hxy0 (hval₀.mem_naturalLoop_of_loopHeader hly).2
                hy0_anc.1.symm hhy0_ne_x.symm
            have hanc_hy0_x : isAnc hy0 x = true :=
              (hisAnc hy0 x).mpr (dominates_implies_isTreeAncestor D
                (dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ hx_in_hy0)))
            have hclimb : climbUntilAnc state₀.loopHeaders isAnc x (Fintype.card V + 1)
                (some hy0) = some hy0 := by
              rw [climbUntilAnc_some, hanc_hy0_x]; simp only [↓reduceIte]
            rw [hclimb]
            dsimp only
            have hmin_aff : ∀ g : V,
                (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
                IsLoopAncestor state₀ g hy0 := by
              intro g ⟨_, hx_g, hy_g⟩
              have hyg : y ≠ g := by
                intro hEq; subst hEq
                have hanc_yx := dominates_implies_isTreeAncestor D
                  (dominates_mono hle (header_dominates_of_mem_naturalLoop hred₀ hx_g))
                have hlt := (D.strict_interval_iff.mpr ⟨Ne.symm hxy, hanc_yx⟩).2
                have hlt2 := D.pre_lt_post x; omega
              have himm_y := hval₀.immLoopHeader y
              rw [hly, isImmLoopHeader_some_iff] at himm_y
              have hhy0_in_g : hy0 ∈ naturalLoop G₀ D₀ g :=
                himm_y.2.2 g (Ne.symm hyg) hy_g
                  (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm_y.2.1))
              exact (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                (hasBackEdge_of_mem_naturalLoop hhy0_in_g)).mp hhy0_in_g
            exact (removeEdgeLNF_resolved_correct hG₀ hred₀ hG D₀ D hval₀ hxy hhy0_ne_x hx_in_hy0
              (hval₀.mem_naturalLoop_of_loopHeader hly).2 hmin_aff hpreds hisAnc rfl).1
        · simp only [Bool.not_eq_true] at hbc
          simp only [hbc, Bool.false_eq_true, ↓reduceIte]
          by_cases hlxy : (state₀.loopHeaders x == some y) = true
          · simp only [hlxy, ↓reduceIte]
            have hlx_y : state₀.loopHeaders x = some y := beq_iff_eq.mp hlxy
            have hx_in_y := (hval₀.mem_naturalLoop_of_loopHeader hlx_y).2
            have hy_in_y : y ∈ naturalLoop G₀ D₀ y :=
              mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop hx_in_y)
            have hflh_x : x = findLoopHead state₀.loopHeaders isAnc (Fintype.card V) x y := by
              have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
              cases hcv : Fintype.card V with
              | zero => omega
              | succ c' =>
                rw [findLoopHead_succ, hlx_y]; dsimp only
                rw [(hisAnc y y).mpr (isTreeAncestor_refl D.tree y)]
                simp only [↓reduceIte]
            have hmin_aff : ∀ g : V,
                (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
                IsLoopAncestor state₀ g y := by
              intro g ⟨hgx, hx_g, _⟩
              have himm_x := hval₀.immLoopHeader x
              rw [hlx_y, isImmLoopHeader_some_iff] at himm_x
              have hy_in_g : y ∈ naturalLoop G₀ D₀ g := himm_x.2.2 g hgx hx_g hy_in_y
              exact (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                (hasBackEdge_of_mem_naturalLoop hy_in_g)).mp hy_in_g
            exact (removeEdgeLNF_resolved_correct hG₀ hred₀ hG D₀ D hval₀ hxy (Ne.symm hxy) hx_in_y
              hy_in_y hmin_aff hpreds hisAnc hflh_x).1
          · simp only [Bool.not_eq_true] at hlxy
            simp only [hlxy, Bool.false_eq_true, ↓reduceIte]
            have hlyx_f : (state₀.loopHeaders y == some x) = false := by
              cases h1 : state₀.loopHeaders y == some x
              · rfl
              · exfalso
                have hly_x : state₀.loopHeaders y = some x := beq_iff_eq.mp h1
                exact hnanc_xy (deleteEdge_loopHeader_anc hred₀ D₀ D hval₀ hly_x).2.2.1
            simp only [hlyx_f, Bool.false_eq_true, ↓reduceIte]
            set ancX := collectHeaderAncestors state₀.loopHeaders (Fintype.card V + 1) x
            have hancX_iff : ∀ g : V, g ∈ ancX ↔ IsLoopAncestor state₀ g x := fun g =>
              (collectHeaderAncestors_mem_iff hpre_lh x g).trans isLoopAncestor_iff.symm
            have hfirst := findFirstInList_spec hpre_lh ancX y
            cases hres : findFirstInList state₀.loopHeaders ancX (Fintype.card V + 1) (some y) with
            | none =>
              rw [hres] at hfirst
              dsimp only
              have hnot_aff : ∀ g : V,
                  ¬ (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) := by
                intro g ⟨_, hx_g, hy_g⟩
                have hbg := hasBackEdge_of_mem_naturalLoop hx_g
                have hgx := (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀ hbg).mp hx_g
                have hgy := (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀ hbg).mp hy_g
                exact hfirst g (isLoopAncestor_iff.mp hgy) ((hancX_iff g).mpr hgx)
              exact validLNF_of_same_loops D₀ D hval₀ hxy
                (fun g => (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (hnot_aff g)).2)
                (fun g => (naturalLoop_eq_of_not_affected hred₀ hG D₀ D (hnot_aff g)).1)
            | some h =>
              rw [hres] at hfirst
              dsimp only
              have hh_anc_x : IsLoopAncestor state₀ h x := (hancX_iff h).mp hfirst.1
              have hh_anc_y : IsLoopAncestor state₀ h y := isLoopAncestor_iff.mpr hfirst.2.1
              have hh_ne_x : h ≠ x := by
                intro hEq; subst hEq
                exact hnanc_xy (dominates_implies_isTreeAncestor D
                  (dominates_mono hle (hval₀.dominates_of_isLoopAncestor hred₀ hh_anc_y)))
              have hbh : HasBackEdge G₀ D₀ h := by
                rcases (isLoopAncestor_iff.mp hh_anc_x).cases_head with hEq | ⟨p, hhp, _⟩
                · exact absurd hEq hh_ne_x
                · exact hasBackEdge_of_mem_naturalLoop (hval₀.mem_naturalLoop_of_loopHeader hhp).2
              have hh_x : x ∈ naturalLoop G₀ D₀ h :=
                hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hbh hh_anc_x
              have hh_y : y ∈ naturalLoop G₀ D₀ h :=
                hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hbh hh_anc_y
              have hmin_aff : ∀ g : V,
                  (g ≠ x ∧ x ∈ naturalLoop G₀ D₀ g ∧ y ∈ naturalLoop G₀ D₀ g) →
                  IsLoopAncestor state₀ g h := by
                intro g ⟨_, hx_g, hy_g⟩
                have hbg := hasBackEdge_of_mem_naturalLoop hx_g
                have hgx := (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀ hbg).mp hx_g
                have hgy := (hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀ hbg).mp hy_g
                exact isLoopAncestor_iff.mpr
                  (hfirst.2.2 g (isLoopAncestor_iff.mp hgy) ((hancX_iff g).mpr hgx))
              exact (removeEdgeLNF_resolved_correct hG₀ hred₀ hG D₀ D hval₀ hxy hh_ne_x hh_x hh_y
                hmin_aff hpreds hisAnc rfl).1

/-- **Theorem 4.3 (non-tree-edge specialization)**: when `(x, y)` is not a tree edge of `D₀`,
`D = dfsTreeOfDeleteNonTree D₀ hnt` requires no DFST repair and `removeEdgeLNF` produces the
valid Havlak LNF relative to `D`. -/
theorem removeEdgeLNF_correct_nonTree [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hxy0 : G₀.Adj x y) (hG : IsFlowGraph (deleteEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (hnt : ¬ D₀.tree.Adj x y)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (deleteEdge G₀ x y).Adj w v)
    (isAnc : V → V → Bool) (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D₀.tree a b)
    (isFwd : V → V → Bool)
    (hisFwd : ∀ a b : V, isFwd a b = true ↔ IsTreeAncestor D₀.tree a b ∧ a ≠ b)
    (isBackCross : V → V → Bool)
    (hisBackCross : ∀ a b : V, isBackCross a b = true ↔ D₀.classifyEdge a b = .backCross) :
    IsValidLNF (deleteEdge G₀ x y) (dfsTreeOfDeleteNonTree D₀ hnt)
      (removeEdgeLNF preds isAnc isFwd isBackCross state₀ x y) := by
  let D := dfsTreeOfDeleteNonTree D₀ hnt
  have hDeq := dfsTreeOfDeleteNonTree_eq D₀ hnt
  have hisAncD : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b := by
    intro a b; rw [hDeq.1]; exact hisAnc a b
  have hisFwdD : ∀ a b : V, isFwd a b = true ↔ IsTreeAncestor D.tree a b ∧ a ≠ b := by
    intro a b; rw [hDeq.1]; exact hisFwd a b
  have hisBackCrossD : ∀ a b : V, isBackCross a b = true ↔ D.classifyEdge a b = .backCross := by
    intro a b
    rw [hisBackCross a b, D₀.isBackCross_iff_interval, D.isBackCross_iff_interval,
      hDeq.2.1, hDeq.2.2]
  exact removeEdgeLNF_correct hG₀ hred₀ hxy0 hG D₀ D hval₀ preds hpreds
    isAnc hisAncD isFwd hisFwdD isBackCross hisBackCrossD

end DecrementalCorrectness

end Papers.arxiv_2604_13664
