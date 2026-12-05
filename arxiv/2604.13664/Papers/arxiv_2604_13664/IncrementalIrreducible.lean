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
public import Papers.arxiv_2604_13664.IncrementalCorrectness

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Irreducible Direction and Full Equivalence of Theorem 4.2 (`arXiv:2604.13664`)

This module completes **Theorem 4.2** for repaired Algorithm 2 (`addEdgeLNF`): whenever
`insertEdge G₀ x y` is irreducible, `addEdgeLNF` returns `none` (detecting irreducibility),
provided `D` is a Table 3 DFST insertion repair of `D₀` and `coneEdges` contains all `G₀`-edges
inside the repair cone `T₀(D₀.nca x y)`. Combined with `addEdgeLNF_correct`, this yields the full
equivalence `addEdgeLNF_isSome_iff_isReducible`.

## Main results

* `Papers.arxiv_2604_13664.addEdgeLNF_eq_none_of_not_isReducible`: irreducible direction of
  Theorem 4.2.
* `Papers.arxiv_2604_13664.addEdgeLNF_isSome_iff_isReducible`: full iff characterization of
  reducibility detection by `addEdgeLNF`.
* `Papers.arxiv_2604_13664.addEdgeLNF_eq_some_implies`: if `addEdgeLNF` returns `some state'`,
  then `insertEdge G₀ x y` is reducible and `IsValidLNF (insertEdge G₀ x y) D state'`.
* `Papers.arxiv_2604_13664.addEdgeLNF_correct_nonForwardCross`: specialization when `(x, y)` is
  not a forward-cross edge of `D₀` (`coneEdges = []`, `D` unchanged).
-/

public section

namespace Papers.arxiv_2604_13664


section IrreducibleCase

variable {V : Type*}

private lemma foldl_opt_none {α β : Type*} (f : Option α → β → Option α)
    (hnone : ∀ b, f none b = none) : ∀ (xs : List β), xs.foldl f none = none
  | [] => rfl
  | b :: bs => by simp only [List.foldl_cons, hnone b]; exact foldl_opt_none f hnone bs

private lemma reflTransGen_insertEdge_split {G₀ : Digraph V} {x y h u v : V}
    (hrt : Relation.ReflTransGen
      (fun a b => (insertEdge G₀ x y).Adj a b ∧ a ≠ h ∧ b ≠ h) u v) :
    Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) u v ∨
      (x ≠ h ∧ y ≠ h ∧
        Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) u x ∧
        Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) y v) := by
  induction hrt with
  | refl => exact Or.inl .refl
  | @tail c d _ hcd ih =>
    rcases ih with h0 | ⟨hxh, hyh, hux, hyc⟩
    · rcases hcd.1 with hG0 | ⟨rfl, rfl⟩
      · exact Or.inl (h0.tail ⟨hG0, hcd.2.1, hcd.2.2⟩)
      · exact Or.inr ⟨hcd.2.1, hcd.2.2, h0, .refl⟩
    · rcases hcd.1 with hG0 | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hxh, hyh, hux, hyc.tail ⟨hG0, hcd.2.1, hcd.2.2⟩⟩
      · exact Or.inr ⟨hcd.2.1, hcd.2.2, hux, .refl⟩

private lemma foldl_addEdgeLNFStep_to_seq [Fintype V] [DecidableEq V]
    (preds : V → List V) (isAnc : V → V → Bool) :
    ∀ (edges : List (V × V)) (st₀ st_final : LNFState V),
      edges.foldl
        (fun acc e =>
          match acc with
          | none => none
          | some st => (addEdgeLNFStep preds isAnc st e.1 e.2).map (·.1))
        (some st₀) = some st_final →
      ∃ st : ℕ → LNFState V,
        st 0 = st₀ ∧ st edges.length = st_final ∧
        ∀ (k : ℕ) (hk : k < edges.length),
          ∃ s p, addEdgeLNFStep preds isAnc (st k) edges[k].1 edges[k].2 = some (st (k + 1), s, p)
  | [], st₀, st_final, hres => by
    simp only [List.foldl_nil, Option.some.injEq] at hres
    exact ⟨fun _ => st₀, rfl, hres, fun k hk => by cases hk⟩
  | e :: es, st₀, st_final, hres => by
    simp only [List.foldl_cons] at hres
    cases hstep : addEdgeLNFStep preds isAnc st₀ e.1 e.2 with
    | none =>
      rw [hstep, Option.map_none] at hres
      have hnone := foldl_opt_none
        (fun acc (p : V × V) =>
          match acc with
          | none => none
          | some st => (addEdgeLNFStep preds isAnc st p.1 p.2).map (·.1))
        (fun _ => rfl) es
      rw [hnone] at hres
      cases hres
    | some val =>
      rcases val with ⟨st₁, s₁, p₁⟩
      rw [hstep, Option.map_some] at hres
      obtain ⟨st_tail, h0, hlast, hsteps⟩ :=
        foldl_addEdgeLNFStep_to_seq preds isAnc es st₁ st_final hres
      refine ⟨fun k => match k with | 0 => st₀ | k' + 1 => st_tail k', rfl, by
        simpa only [List.length_cons] using hlast, ?_⟩
      intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        exact ⟨s₁, p₁, by rw [h0]; exact hstep⟩
      | succ k' =>
        simp only [List.getElem_cons_succ]
        exact hsteps k' (Nat.lt_of_succ_lt_succ hk)

private lemma propagateIntoLoop_cases [Fintype V] [DecidableEq V]
    {preds : V → List V} {isAnc : V → V → Bool}
    {st₀ st₁ : LNFState V} {h a : V} {lt : V → LoopType} {s p : ℕ}
    (hres : propagateIntoLoop preds isAnc (Fintype.card V) st₀ h lt a = some (st₁, s, p)) :
    let a' := findLoopHead st₀.loopHeaders isAnc (Fintype.card V) a h
    isAnc h a' = true ∧
      ((a' = h ∨ st₀.loopHeaders a' = some h) ∧ st₁.loopHeaders = st₀.loopHeaders ∨
        (a' ≠ h ∧ st₀.loopHeaders a' ≠ some h ∧
          ∃ s' p', addEdgeWorklistLoop preds isAnc (Fintype.card V) h
            (Fintype.card V * Fintype.card V + Fintype.card V + 2) [a'] st₀.loopHeaders 0 0 =
              some (st₁.loopHeaders, s', p'))) := by
  set a' := findLoopHead st₀.loopHeaders isAnc (Fintype.card V) a h
  by_cases hanc : isAnc h a' = true
  · refine ⟨hanc, ?_⟩
    by_cases hstop : (a' == h || st₀.loopHeaders a' == some h) = true
    · rw [propagateIntoLoop_eq_of_stop preds isAnc (Fintype.card V) st₀ h lt a hanc hstop] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, _, _⟩
      left
      simp only [Bool.or_eq_true, beq_iff_eq] at hstop
      exact ⟨hstop, rfl⟩
    · simp only [Bool.not_eq_true] at hstop
      rw [propagateIntoLoop_eq_of_bfs preds isAnc (Fintype.card V) st₀ h lt a hanc hstop] at hres
      right
      have ha'ne : a' ≠ h := by intro hEq; simp [hEq] at hstop
      have hlhne : st₀.loopHeaders a' ≠ some h := by intro hEq; simp [hEq] at hstop
      cases hbfs : addEdgeWorklistLoop preds isAnc (Fintype.card V) h
          (Fintype.card V * Fintype.card V + Fintype.card V + 2) [a'] st₀.loopHeaders 0 0 with
      | none => rw [hbfs] at hres; cases hres
      | some val =>
        rcases val with ⟨lh', s', p'⟩
        rw [hbfs] at hres
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, _, _⟩
        exact ⟨ha'ne, hlhne, s', p', rfl⟩
  · simp only [Bool.not_eq_true] at hanc
    rw [propagateIntoLoop_eq_none_of_not_isAnc preds isAnc (Fintype.card V) st₀ h lt a hanc] at hres
    cases hres

private lemma addEdgeWorklistLoop_ne_header [Fintype V] [DecidableEq V]
    {preds : V → List V} {isAnc : V → V → Bool} {h a' : V} {lh lh' : V → Option V}
    {s' p' : ℕ}
    (ha'ne : a' ≠ h)
    (hbfs : addEdgeWorklistLoop preds isAnc (Fintype.card V) h
      (Fintype.card V * Fintype.card V + Fintype.card V + 2) [a'] lh 0 0 =
        some (lh', s', p')) :
    ∀ u : V, lh' u ≠ lh u → u ≠ h := by
  have hinv := addEdgeWorklistLoop_invariant preds isAnc (Fintype.card V) h
    (fun u => u ≠ h) lh (fun _ _ _ _ _ _ _ _ _ hne _ => hne)
    (Fintype.card V * Fintype.card V + Fintype.card V + 2)
    [a'] lh lh' 0 s' 0 p' (fun _ hne => absurd rfl hne)
    (fun u hu => by rw [List.mem_singleton.mp hu]; exact ha'ne) hbfs
  exact fun u hne => (hinv u hne).2

private lemma addEdgeLNFStep_loopHeaders_cases [Fintype V] [DecidableEq V]
    {preds : V → List V} {isAnc : V → V → Bool}
    {st₀ st₁ : LNFState V} {a b : V} {s p : ℕ}
    (hres : addEdgeLNFStep preds isAnc st₀ a b = some (st₁, s, p)) :
    st₁.loopHeaders = st₀.loopHeaders ∨
      ∃ h a' : V,
        a' = findLoopHead st₀.loopHeaders isAnc (Fintype.card V) a h ∧
        a' ≠ h ∧ st₀.loopHeaders a' ≠ some h ∧ isAnc h a' = true ∧
        ∃ s' p', addEdgeWorklistLoop preds isAnc (Fintype.card V) h
          (Fintype.card V * Fintype.card V + Fintype.card V + 2) [a'] st₀.loopHeaders 0 0 =
            some (st₁.loopHeaders, s', p') := by
  by_cases hab : a = b
  · subst hab
    rw [addEdgeLNFStep_self] at hres
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, _, _⟩
    exact Or.inl rfl
  · by_cases hba : isAnc b a = true
    · rw [addEdgeLNFStep_back preds isAnc st₀ hab hba] at hres
      obtain ⟨hanc, hcases⟩ := propagateIntoLoop_cases hres
      rcases hcases with ⟨_, heq⟩ | ⟨hne, hlh, s', p', hbfs⟩
      · exact Or.inl heq
      · exact Or.inr ⟨b, _, rfl, hne, hlh, hanc, s', p', hbfs⟩
    · simp only [Bool.not_eq_true] at hba
      cases hlb : st₀.loopHeaders b with
      | none =>
        rw [addEdgeLNFStep_nonBack_none preds isAnc st₀ hab hba hlb] at hres
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, _, _⟩
        exact Or.inl rfl
      | some h =>
        by_cases hha : isAnc h a = true
        · by_cases hah : a = h
          · subst hah
            rw [addEdgeLNFStep_nonBack_some_eq preds isAnc st₀ hab hba hlb hha] at hres
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, _, _⟩
            exact Or.inl rfl
          · rw [addEdgeLNFStep_nonBack_some_ne preds isAnc st₀ hab hba hlb hha hah] at hres
            obtain ⟨hanc, hcases⟩ := propagateIntoLoop_cases hres
            rcases hcases with ⟨_, heq⟩ | ⟨hne, hlh, s', p', hbfs⟩
            · exact Or.inl heq
            · exact Or.inr ⟨h, _, rfl, hne, hlh, hanc, s', p', hbfs⟩
        · simp only [Bool.not_eq_true] at hha
          rw [addEdgeLNFStep_nonBack_some_not_isAnc preds isAnc st₀ hab hba hlb hha] at hres
          cases hres

private lemma state₀_loopHeader_isTreeAncestor_D {G₀ : Digraph V} {r x y : V}
    (hred₀ : IsReducible G₀ r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r)
    (hrepair : IsDFSTInsertionRepair D₀ x y D)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (hpre : D₀.classifyEdge x y = .forwardCross → x ≠ y →
      ∀ h₀ : V, state₀.loopHeaders y = some h₀ → IsTreeAncestor D₀.tree h₀ x)
    {z g : V} (hg : state₀.loopHeaders z = some g) :
    g ≠ z ∧ IsTreeAncestor D.tree g z := by
  have hanc0 := hval₀.isTreeAncestor_of_loopHeader hred₀ hg
  refine ⟨hanc0.1, ?_⟩
  rw [isDFSTInsertionRepair_iff] at hrepair
  by_cases hfc : D₀.classifyEdge x y = .forwardCross
  · obtain ⟨hcone_eq, hout⟩ := hrepair.2 hfc
    by_cases hg_cone : IsTreeAncestor D₀.tree (D₀.nca x y) g
    · by_cases hg_eq : g = D₀.nca x y
      · rw [hg_eq]
        exact (hcone_eq z).mpr (hg_eq ▸ hanc0.2.1)
      · -- `g` lies strictly inside `T₀(D₀.nca x y)`, so `Dominates G r g z` must hold.
        have hdom_G : Dominates (insertEdge G₀ x y) r g z := by
          by_contra hndom
          rw [dominates_iff] at hndom
          push Not at hndom
          obtain ⟨l, hl, hg_notin⟩ := hndom
          have hrt_G : Relation.ReflTransGen
              (fun a b => (insertEdge G₀ x y).Adj a b ∧ a ≠ g ∧ b ≠ g) r z :=
            hl.avoid_set_reflTransGen (S := {g})
              (fun u hu hug => hg_notin (Set.mem_singleton_iff.mp hug ▸ hu))
          rcases reflTransGen_insertEdge_split hrt_G with h0 | ⟨_, hyg, hrx, hyz⟩
          · have hr_ne_g : r ≠ g := fun hEq => hg_notin (hEq ▸ hl.head_mem)
            obtain ⟨l0, hl0, hl0_avoid⟩ := reflTransGen_avoid_to_walk hr_ne_g h0
            have hdom0 : Dominates G₀ r g z := hval₀.dominates_of_loopHeader hred₀ hg
            exact hl0_avoid g (hdom0.mem hl0) rfl
          · have hz_in0 := (hval₀.mem_naturalLoop_of_loopHeader hg).2
            have hy_in0 : y ∈ naturalLoop G₀ D₀ g := mem_naturalLoop_of_reflTransGen hyz hz_in0
            have hxy : x ≠ y := by
              intro hEq
              have hr_ne_g : r ≠ g := fun h1 => hg_notin (h1 ▸ hl.head_mem)
              obtain ⟨l0, hl0, hl0_avoid⟩ := reflTransGen_avoid_to_walk hr_ne_g hrx
              rw [hEq] at hl0
              exact hl0_avoid g ((header_dominates_of_mem_naturalLoop hred₀ hy_in0).mem hl0) rfl
            have himm_y := hval₀.immLoopHeader y
            cases hly : state₀.loopHeaders y with
            | none =>
              rw [hly, isImmLoopHeader_none_iff] at himm_y
              exact himm_y g hyg.symm hy_in0
            | some h₀ =>
              rw [hly, isImmLoopHeader_some_iff] at himm_y
              have hsub : naturalLoop G₀ D₀ h₀ ⊆ naturalLoop G₀ D₀ g :=
                himm_y.2.2 g hyg.symm hy_in0
              have hh₀_in_g : h₀ ∈ naturalLoop G₀ D₀ g :=
                hsub (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm_y.2.1))
              have hanc_gh₀ : IsTreeAncestor D₀.tree g h₀ :=
                isTreeAncestor_of_mem_naturalLoop hred₀ hh₀_in_g
              have hanc_h₀x : IsTreeAncestor D₀.tree h₀ x := hpre hfc hxy h₀ hly
              have hanc_gx : IsTreeAncestor D₀.tree g x := isTreeAncestor_trans hanc_gh₀ hanc_h₀x
              have hanc_gy : IsTreeAncestor D₀.tree g y :=
                isTreeAncestor_of_mem_naturalLoop hred₀ hy_in0
              have hanc_g_nca : IsTreeAncestor D₀.tree g (D₀.nca x y) := D₀.le_nca hanc_gx hanc_gy
              exact hg_eq (isTreeAncestor_antisymm D₀.arborescence hanc_g_nca hg_cone)
        exact dominates_implies_isTreeAncestor D hdom_G
    · exact (hout z g (fun h => hg_cone h.2)).2.mpr hanc0.2.1
  · obtain ⟨htree, _, _⟩ := hrepair.1 hfc
    rw [htree]
    exact hanc0.2.1

private lemma mem_S_of_old_chain {lh lh' : V → Option V} {h x' x : V}
    (hx' : lh' x' = some h)
    (hdiff : ∀ u : V, lh' u ≠ lh u → lh' u = some h)
    (hrt : Relation.ReflTransGen (fun a b => lh b = some a) x' x) :
    ∃ p : V, lh' p = some h ∧ Relation.ReflTransGen (fun a b => lh' b = some a) p x := by
  induction hrt with
  | refl => exact ⟨x', hx', .refl⟩
  | @tail c d _ hcd ih =>
    obtain ⟨p, hp, hpc⟩ := ih
    by_cases hld : lh' d = some h
    · exact ⟨d, hld, .refl⟩
    · have hsame : lh' d = lh d := by
        by_contra hneq; exact hld (hdiff d hneq)
      exact ⟨p, hp, hpc.tail (hsame.trans hcd)⟩

private lemma bfs_escape_contradiction {G_walk G : Digraph V} {r h_min z : V}
    (hle_walk : G_walk ≤ G)
    (D : DFSTree G r)
    {preds : V → List V} (hpreds : ∀ v w : V, w ∈ preds v ↔ G.Adj w v)
    {isAnc : V → V → Bool} (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    {lh lh' : V → Option V}
    (h_old_dom : ∀ p : V, lh p = some h_min → Dominates G_walk r h_min p)
    (hdom_below_lh' : ∀ p q : V, D.post p < D.post h_min →
      Relation.ReflTransGen (fun a b => lh' b = some a) p q → Dominates G r p q)
    (hdom_below_back : ∀ w q : V, G.Adj w q → w ≠ q → IsTreeAncestor D.tree q w →
      D.post q < D.post h_min → Dominates G r q w)
    (hlh'_anc : ∀ u g : V, lh' u = some g → g ≠ u ∧ IsTreeAncestor D.tree g u)
    (hpred_closed : ∀ v : V, lh' v = some h_min → lh v ≠ some h_min →
      ∀ w ∈ preds v, w ≠ v → isAnc v w = false →
        ∃ g : V, (g = h_min ∨ lh' g = some h_min) ∧
          Relation.ReflTransGen (fun a b => lh' b = some a) g w)
    {l : List V} (hl : IsWalk G_walk r z l) (hl_avoid : ∀ u ∈ l, u ≠ h_min)
    (hzS : ∃ p : V, lh' p = some h_min ∧ Relation.ReflTransGen (fun a b => lh' b = some a) p z) :
    False := by
  let S : Set V := { u | ∃ p : V, lh' p = some h_min ∧
    Relation.ReflTransGen (fun a b => lh' b = some a) p u }
  have hrt_anc : ∀ {a b : V}, Relation.ReflTransGen (fun u v => lh' v = some u) a b →
      IsTreeAncestor D.tree a b := by
    intro a b hrt
    induction hrt with
    | refl => exact isTreeAncestor_refl D.tree a
    | tail _ hstep ih => exact isTreeAncestor_trans ih (hlh'_anc _ _ hstep).2
  have hr_notin : r ∉ S := by
    rintro ⟨p, hlp, hpr⟩
    have ⟨h1, h2⟩ := hlh'_anc p h_min hlp
    have h3 : IsTreeAncestor D.tree h_min r := isTreeAncestor_trans h2 (hrt_anc hpr)
    have h4 : IsTreeAncestor D.tree r h_min :=
      isTreeAncestor_root_of_isOutArborescence D.arborescence h_min
    have hEq : h_min = r := isTreeAncestor_antisymm D.arborescence h3 h4
    exact hl_avoid r hl.head_mem hEq.symm
  obtain ⟨q, l₁, _, hqS, hl₁, _, hl₁_sub, _, hl₁_drop⟩ :=
    hl.split_first_set (S := S) ⟨z, hl.getLast_mem, hzS⟩
  have hqr : q ≠ r := fun hEq => hr_notin (hEq ▸ hqS)
  have hl₁_len : 2 ≤ l₁.length := by
    cases l₁ with
    | nil => exact absurd rfl hl₁.ne_nil
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = r := Option.some.inj hl₁.head?
        have h2 : a = q := Option.some.inj hl₁.getLast?
        exact absurd (h2.symm.trans h1) hqr
      | cons _ _ => simp
  obtain ⟨w, hrw, hwq, hrw_sub⟩ := hl₁.dropLast_snoc hl₁_len
  have hw_notin : w ∉ S := hl₁_drop.1 w hrw.getLast_mem
  have hw_ne_h : w ≠ h_min := hl_avoid w (hl₁_sub w (hrw_sub w hrw.getLast_mem))
  have hq_ne_h : q ≠ h_min := hl_avoid q (hl₁_sub q hl₁.getLast_mem)
  obtain ⟨p, hlp, hpq⟩ := hqS
  have hp_post : D.post p < D.post h_min :=
    (D.strict_interval_iff.mpr (hlh'_anc p h_min hlp)).2
  by_cases hp_old : lh p = some h_min
  · have hdom_p : Dominates G_walk r h_min p := h_old_dom p hp_old
    by_cases hpq_eq : p = q
    · rw [hpq_eq] at hdom_p
      exact hl_avoid h_min (hl₁_sub h_min (hdom_p.mem hl₁)) rfl
    · have hdom_pq : Dominates G r p q := hdom_below_lh' p q hp_post hpq
      have hp_mem : p ∈ l₁ := hdom_pq.mem (hl₁.mono hle_walk)
      obtain ⟨lp, _, hlp_walk, _, hlp_sub, _, _, _⟩ := hl₁.split_first hp_mem
      exact hl_avoid h_min (hl₁_sub h_min (hlp_sub h_min (hdom_p.mem hlp_walk))) rfl
  · by_cases hpq_eq : p = q
    · subst hpq_eq
      have hwq_G : G.Adj w p := hle_walk hwq
      have hwp_ne : w ≠ p := fun hEq => hw_notin (hEq ▸ ⟨p, hlp, .refl⟩)
      by_cases hback : isAnc p w = true
      · have hdom_pw : Dominates G r p w :=
          hdom_below_back w p hwq_G hwp_ne ((hisAnc p w).mp hback) hp_post
        exact hl₁_drop.1 p (hdom_pw.mem (hrw.mono hle_walk)) ⟨p, hlp, .refl⟩
      · simp only [Bool.not_eq_true] at hback
        obtain ⟨g, hg, hgw⟩ := hpred_closed p hlp hp_old w ((hpreds p w).mpr hwq_G) hwp_ne hback
        rcases hg with rfl | hlg
        · rcases hgw.cases_head with hEq | ⟨p₁, hp₁, hp₁w⟩
          · exact hw_ne_h hEq.symm
          · exact hw_notin ⟨p₁, hp₁, hp₁w⟩
        · exact hw_notin ⟨g, hlg, hgw⟩
    · have hdom_pq : Dominates G r p q := hdom_below_lh' p q hp_post hpq
      have hp_mem : p ∈ l₁ := hdom_pq.mem (hl₁.mono hle_walk)
      have hp_drop : p ∈ l₁.dropLast := by
        cases l₁ with
        | nil => cases hp_mem
        | cons a rest =>
          have hlast : (a :: rest).getLast (List.cons_ne_nil a rest) = q :=
            Option.some.inj (by rw [← List.getLast?_eq_some_getLast]; exact hl₁.getLast?)
          have hsplit := List.dropLast_append_getLast (List.cons_ne_nil a rest)
          rw [hlast] at hsplit
          have hm : p ∈ (a :: rest).dropLast ++ [q] := hsplit.symm ▸ hp_mem
          rcases List.mem_append.mp hm with h1 | h2
          · exact h1
          · exact absurd (List.mem_singleton.mp h2) hpq_eq
      exact hl₁_drop.1 p hp_drop ⟨p, hlp, .refl⟩

/-- **Theorem 4.2 (irreducible direction)**: whenever `insertEdge G₀ x y` is not reducible,
repaired Algorithm 2 (`addEdgeLNF`) returns `none`, assuming `D` is a Table 3 DFST insertion
repair of `D₀` and `coneEdges` covers all `G₀`-edges inside `T₀(D₀.nca x y)`. -/
theorem addEdgeLNF_eq_none_of_not_isReducible [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (hnred : ¬ IsReducible (insertEdge G₀ x y) r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r)
    (hrepair : IsDFSTInsertionRepair D₀ x y D)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (insertEdge G₀ x y).Adj w v)
    (isAnc₀ isAnc : V → V → Bool)
    (hisAnc₀ : ∀ a b : V, isAnc₀ a b = true ↔ IsTreeAncestor D₀.tree a b)
    (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (coneEdges : List (V × V))
    (hcone_complete : D₀.classifyEdge x y = .forwardCross →
      ∀ u v : V, G₀.Adj u v →
        IsTreeAncestor D₀.tree (D₀.nca x y) u →
        IsTreeAncestor D₀.tree (D₀.nca x y) v → (u, v) ∈ coneEdges) :
    addEdgeLNF preds isAnc₀ isAnc (decide (D₀.classifyEdge x y = .forwardCross))
      coneEdges state₀ x y = none := by
  let G := insertEdge G₀ x y
  have hG : IsFlowGraph G r := insertEdge_isFlowGraph hG₀ x y
  have hle : G₀ ≤ G := le_insertEdge G₀ x y
  cases hres : addEdgeLNF preds isAnc₀ isAnc (decide (D₀.classifyEdge x y = .forwardCross))
      coneEdges state₀ x y with
  | none => rfl
  | some st_final =>
    exfalso
    have hpre : D₀.classifyEdge x y = .forwardCross → x ≠ y →
        ∀ h₀ : V, state₀.loopHeaders y = some h₀ → IsTreeAncestor D₀.tree h₀ x := by
      intro hfc hxy h₀ hly
      by_contra hnot
      have hf : isAnc₀ h₀ x = false := by
        cases h0 : isAnc₀ h₀ x
        · rfl
        · exact absurd ((hisAnc₀ h₀ x).mp h0) hnot
      rw [decide_eq_true hfc,
        addEdgeLNF_eq_none_of_preCheck_false preds isAnc₀ isAnc coneEdges state₀ hxy hly hf] at hres
      cases hres
    let edges : List (V × V) :=
      if decide (D₀.classifyEdge x y = .forwardCross) then (x, y) :: coneEdges else [(x, y)]
    have hfold : edges.foldl
        (fun acc e => match acc with
          | none => none
          | some st => (addEdgeLNFStep preds isAnc st e.1 e.2).map (·.1))
        (some state₀) = some st_final := by
      by_cases hfc : D₀.classifyEdge x y = .forwardCross
      · have hpre_ok : x = y ∨ state₀.loopHeaders y = none ∨
            ∃ h₀ : V, state₀.loopHeaders y = some h₀ ∧ isAnc₀ h₀ x = true := by
          by_cases hxy : x = y
          · exact Or.inl hxy
          · cases hly : state₀.loopHeaders y with
            | none => exact Or.inr (Or.inl rfl)
            | some h₀ => exact Or.inr (Or.inr ⟨h₀, rfl, (hisAnc₀ h₀ x).mpr (hpre hfc hxy h₀ hly)⟩)
        rw [decide_eq_true hfc,
          addEdgeLNF_eq_foldl_true preds isAnc₀ isAnc coneEdges state₀ hpre_ok] at hres
        dsimp only [edges]
        simp only [hfc, decide_true, ↓reduceIte]
        convert hres using 2
        funext acc e; cases acc <;> rfl
      · rw [decide_eq_false hfc, addEdgeLNF_eq_foldl_false] at hres
        dsimp only [edges]
        simp only [hfc, decide_false, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
          List.foldl_nil]
        exact hres
    classical
    have hxy_mem : (x, y) ∈ edges := by
      dsimp only [edges]; split_ifs <;> simp
    have hedges_pos : 0 < edges.length := by
      dsimp only [edges]; split_ifs <;> simp
    have hedges_zero : edges[0]'hedges_pos = (x, y) := by
      dsimp only [edges]; split_ifs <;> rfl
    obtain ⟨st, hst0, _, hsteps⟩ :=
      foldl_addEdgeLNFStep_to_seq preds isAnc edges state₀ st_final hfold
    -- Strict `D`-ancestry invariant across all steps `k ≤ edges.length`
    have hst_anc : ∀ (k : ℕ), k ≤ edges.length →
        ∀ z g : V, (st k).loopHeaders z = some g → g ≠ z ∧ IsTreeAncestor D.tree g z := by
      intro k hk
      induction k with
      | zero =>
        rw [hst0]
        exact fun z g hg => state₀_loopHeader_isTreeAncestor_D hred₀ D₀ D hrepair hval₀ hpre hg
      | succ k ih =>
        have hklt : k < edges.length := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_lt hklt)
        obtain ⟨s, p, hstep⟩ := hsteps k hklt
        intro z g hg
        rcases addEdgeLNFStep_loopHeaders_cases hstep with
          heq | ⟨h, a', _, ha'ne, ha'lh, ha'anc, s', p', hbfs⟩
        · rw [heq] at hg; exact ih' z g hg
        · by_cases hchg : (st (k + 1)).loopHeaders z = (st k).loopHeaders z
          · rw [hchg] at hg; exact ih' z g hg
          · have hfuel : remCount (st k).loopHeaders h + 1 ≤
                Fintype.card V * Fintype.card V + Fintype.card V + 2 := by
              have := remCount_le_card (st k).loopHeaders h; nlinarith
            obtain ⟨_, _, hdiff, _, _, _⟩ := addEdgeWorklistLoop_spec preds isAnc (Fintype.card V) h
              (Fintype.card V * Fintype.card V + Fintype.card V + 2) [a']
              (st k).loopHeaders (st (k + 1)).loopHeaders 0 s' 0 p' hfuel
              (List.nodup_singleton a')
              (fun u hu => by rw [List.mem_singleton.mp hu]; exact ha'lh)
              (fun u hu => by rw [List.mem_singleton.mp hu]; exact ha'anc) hbfs
            have hd := hdiff z hchg
            have hzne : z ≠ h := addEdgeWorklistLoop_ne_header ha'ne hbfs z hchg
            have hgh : g = h := Option.some.inj (hg.symm.trans hd.1)
            subst hgh
            exact ⟨hzne.symm, (hisAnc g z).mp hd.2.2⟩
    have hst_post : ∀ (k : ℕ), k ≤ edges.length →
        ∀ {p q : V}, Relation.ReflTransGen (fun a b => (st k).loopHeaders b = some a) p q →
          D.post q ≤ D.post p := by
      intro k hk p q hrt
      induction hrt with
      | refl => exact le_rfl
      | tail _ hstep ih =>
        exact le_trans (le_of_lt (D.strict_interval_iff.mpr (hst_anc k hk _ _ hstep)).2) ih
    -- Any `G`-back-edge `(u, v) ∉ edges` is a `G₀`-back-edge of `D₀`
    have hback_outside : ∀ {u v : V}, G.Adj u v → IsTreeAncestor D.tree v u →
        (u, v) ∉ edges → G₀.Adj u v ∧ IsTreeAncestor D₀.tree v u := by
      intro u v huv hanc hnotin
      have huv0 : G₀.Adj u v := by
        rcases huv with h0 | ⟨rfl, rfl⟩
        · exact h0
        · exact absurd hxy_mem hnotin
      refine ⟨huv0, ?_⟩
      have hrep := isDFSTInsertionRepair_iff.mp hrepair
      by_cases hfc : D₀.classifyEdge x y = .forwardCross
      · have hnot_cone : (u, v) ∉ coneEdges := by
          intro hc; apply hnotin
          dsimp only [edges]; simp [hfc, hc]
        have hnot_both : ¬ (IsTreeAncestor D₀.tree (D₀.nca x y) u ∧
            IsTreeAncestor D₀.tree (D₀.nca x y) v) :=
          fun h => hnot_cone (hcone_complete hfc u v huv0 h.1 h.2)
        exact ((hrep.2 hfc).2 u v hnot_both).2.mp hanc
      · rw [(hrep.1 hfc).1] at hanc; exact hanc
    -- Define the `Bad` predicate and show it is nonempty
    let Bad : V → Prop := fun h =>
      (∃ k : ℕ, k ≤ edges.length ∧ ∃ z : V, (st k).loopHeaders z = some h ∧ ¬ Dominates G r h z) ∨
      (∃ u : V, (u, h) ∈ edges ∧ u ≠ h ∧ IsTreeAncestor D.tree h u ∧ ¬ Dominates G r h u)
    have hbad_nonempty : (Finset.univ.filter Bad).Nonempty := by
      have hnb : ¬ ∀ u v : V, G.Adj u v → IsTreeAncestor D.tree v u → Dominates G r v u := by
        intro hall
        exact hnred ((isReducible_iff_exists_dfst_back_edges_dominate ⟨D⟩).mpr ⟨D, hall⟩)
      push Not at hnb
      obtain ⟨u, v, huv, hanc, hndom⟩ := hnb
      have huv_ne : u ≠ v := fun hEq => hndom (hEq ▸ dominates_refl G r v)
      by_cases hmem : (u, v) ∈ edges
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr ⟨u, hmem, huv_ne, hanc, hndom⟩⟩⟩
      · obtain ⟨huv0, hanc0⟩ := hback_outside huv hanc hmem
        have hu_in0 : u ∈ naturalLoop G₀ D₀ v := mem_naturalLoop_of_backEdge huv_ne huv0 hanc0
        have hrt0 : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) v u :=
          isLoopAncestor_iff.mp ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
            (hasBackEdge_of_mem_naturalLoop hu_in0)).mp hu_in0)
        have hex : ∀ {b : V},
            Relation.ReflTransGen (fun a c => state₀.loopHeaders c = some a) v b →
            ¬ Dominates G r v b →
            ∃ h z : V, state₀.loopHeaders z = some h ∧ ¬ Dominates G r h z := by
          intro b hrt
          induction hrt with
          | refl => intro hnd; exact absurd (dominates_refl G r v) hnd
          | @tail c d _ hcd ih =>
            intro hnd
            by_cases hdom_cd : Dominates G r c d
            · exact ih (fun hvc => hnd (dominates_trans hvc hdom_cd))
            · exact ⟨c, d, hcd, hdom_cd⟩
        obtain ⟨h, z, hhz, hnd⟩ := hex hrt0 hndom
        exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h,
          Or.inl ⟨0, Nat.zero_le _, z, by rw [hst0]; exact hhz, hnd⟩⟩⟩
    obtain ⟨h_min, hh_min_fs, hmin_le⟩ :=
      (Finset.univ.filter Bad).exists_min_image D.post hbad_nonempty
    have hbad_min : Bad h_min := (Finset.mem_filter.mp hh_min_fs).2
    have hnot_bad : ∀ q : V, D.post q < D.post h_min → ¬ Bad q := by
      intro q hlt hbq
      have hle_q := hmin_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hbq⟩)
      omega
    -- Consequence A: chains starting strictly below `h_min` dominate in `G`
    have hdom_below_chain : ∀ (k : ℕ), k ≤ edges.length →
        ∀ p q : V, D.post p < D.post h_min →
          Relation.ReflTransGen (fun a b => (st k).loopHeaders b = some a) p q →
          Dominates G r p q := by
      intro k hk p q hlt hrt
      induction hrt with
      | refl => exact dominates_refl G r p
      | @tail c d hpc hcd ih =>
        have hc_lt : D.post c < D.post h_min := lt_of_le_of_lt (hst_post k hk hpc) hlt
        have hdom_cd : Dominates G r c d := by
          by_contra hnd
          exact hnot_bad c hc_lt (Or.inl ⟨k, hk, d, hcd, hnd⟩)
        exact dominates_trans ih hdom_cd
    -- Consequence B: every `D`-back-edge `(w, q)` in `G` with `D.post q < D.post h_min` dominates
    have hdom_below_back : ∀ w q : V, G.Adj w q → w ≠ q → IsTreeAncestor D.tree q w →
        D.post q < D.post h_min → Dominates G r q w := by
      intro w q hwq hwq_ne hanc hlt
      by_cases hmem : (w, q) ∈ edges
      · by_contra hnd
        exact hnot_bad q hlt (Or.inr ⟨w, hmem, hwq_ne, hanc, hnd⟩)
      · obtain ⟨hwq0, hanc0⟩ := hback_outside hwq hanc hmem
        have hw_in0 := mem_naturalLoop_of_backEdge hwq_ne hwq0 hanc0
        have hrt0 : Relation.ReflTransGen (fun a b => (st 0).loopHeaders b = some a) q w := by
          rw [hst0]
          exact isLoopAncestor_iff.mp ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
            (hasBackEdge_of_mem_naturalLoop hw_in0)).mp hw_in0)
        exact hdom_below_chain 0 (Nat.zero_le _) q w hlt hrt0
    -- Case 1: no `z` violates dominance for `h_min` at `k = 0`
    have hno_k0 : ∀ z : V, state₀.loopHeaders z = some h_min → Dominates G r h_min z := by
      intro z hhz
      by_contra hndom
      rw [dominates_iff] at hndom
      push Not at hndom
      obtain ⟨l, hl, hh_notin⟩ := hndom
      have hrt_G : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h_min ∧ b ≠ h_min) r z :=
        hl.avoid_set_reflTransGen (S := {h_min})
          (fun u hu huh => hh_notin (Set.mem_singleton_iff.mp huh ▸ hu))
      have hz_in0 := (hval₀.mem_naturalLoop_of_loopHeader hhz).2
      have hr_ne_h : r ≠ h_min := fun hEq => hh_notin (hEq ▸ hl.head_mem)
      rcases reflTransGen_insertEdge_split hrt_G with h0 | ⟨hx_ne_h, hy_ne_h, hrx, hyz⟩
      · obtain ⟨l0, hl0, hl0_avoid⟩ := reflTransGen_avoid_to_walk hr_ne_h h0
        exact hl0_avoid h_min ((hval₀.dominates_of_loopHeader hred₀ hhz).mem hl0) rfl
      · obtain ⟨l_rx, hl_rx, hl_rx_avoid⟩ := reflTransGen_avoid_to_walk hr_ne_h hrx
        have hy_in0 : y ∈ naturalLoop G₀ D₀ h_min := mem_naturalLoop_of_reflTransGen hyz hz_in0
        have hdom0_y : Dominates G₀ r h_min y := header_dominates_of_mem_naturalLoop hred₀ hy_in0
        have hxy : x ≠ y := by
          intro hEq; rw [hEq] at hl_rx
          exact hl_rx_avoid h_min (hdom0_y.mem hl_rx) rfl
        -- Show `state₀.loopHeaders y = some h_min`
        have hly_min : state₀.loopHeaders y = some h_min := by
          have himm_y := hval₀.immLoopHeader y
          cases hly : state₀.loopHeaders y with
          | none =>
            rw [hly, isImmLoopHeader_none_iff] at himm_y
            exact absurd hy_in0 (himm_y h_min hy_ne_h.symm)
          | some h₀ =>
            by_contra hne
            have hh₀_ne : h₀ ≠ h_min := fun hEq => hne (by rw [hEq])
            rw [hly, isImmLoopHeader_some_iff] at himm_y
            have hsub := himm_y.2.2 h_min hy_ne_h.symm hy_in0
            have hh₀_in_min : h₀ ∈ naturalLoop G₀ D₀ h_min :=
              hsub (mem_naturalLoop_self.mpr (hasBackEdge_of_mem_naturalLoop himm_y.2.1))
            have hrt_min_h₀ :
                Relation.ReflTransGen (fun a b => (st 0).loopHeaders b = some a) h_min h₀ := by
              rw [hst0]
              exact isLoopAncestor_iff.mp ((hval₀.mem_naturalLoop_iff_isLoopAncestor hG₀ hred₀
                (hasBackEdge_of_mem_naturalLoop hz_in0)).mp hh₀_in_min)
            have hanc_min_h₀ : IsTreeAncestor D.tree h_min h₀ := by
              clear * - hrt_min_h₀ hst_anc
              induction hrt_min_h₀ with
              | refl => exact isTreeAncestor_refl D.tree h_min
              | tail _ hstep ih =>
                exact isTreeAncestor_trans ih (hst_anc 0 (Nat.zero_le _) _ _ hstep).2
            have hh₀_lt : D.post h₀ < D.post h_min :=
              (D.strict_interval_iff.mpr ⟨hh₀_ne.symm, hanc_min_h₀⟩).2
            have hdom_h₀y : Dominates G r h₀ y := by
              by_contra hnd
              exact hnot_bad h₀ hh₀_lt (Or.inl ⟨0, Nat.zero_le _, y, by rw [hst0]; exact hly, hnd⟩)
            have hh₀_notin_rx : h₀ ∉ l_rx := by
              intro hmem
              obtain ⟨l1, _, hl1, _, hl1_sub, _, _, _⟩ := hl_rx.split_first hmem
              have hdom0_h₀ : Dominates G₀ r h_min h₀ :=
                header_dominates_of_mem_naturalLoop hred₀ hh₀_in_min
              exact hl_rx_avoid h_min (hl1_sub h_min (hdom0_h₀.mem hl1)) rfl
            have hwalk_ry : IsWalk G r y (l_rx ++ [y]) :=
              (hl_rx.mono hle).concat (insertEdge_adj_self G₀ x y)
            have hmem_h₀ := hdom_h₀y.mem hwalk_ry
            rcases List.mem_append.mp hmem_h₀ with h1 | h2
            · exact hh₀_notin_rx h1
            · exact himm_y.1 (List.mem_singleton.mp h2)
        -- Show `¬ IsTreeAncestor D.tree y x`
        have hnanc_yx : ¬ IsTreeAncestor D.tree y x := by
          intro hanc_yx
          have hy_lt : D.post y < D.post h_min :=
            (D.strict_interval_iff.mpr (hst_anc 0 (Nat.zero_le _) y h_min
              (by rw [hst0]; exact hly_min))).2
          have hdom_yx : Dominates G r y x :=
            hdom_below_back x y (insertEdge_adj_self G₀ x y) hxy hanc_yx hy_lt
          have hy_mem_rx : y ∈ l_rx := hdom_yx.mem (hl_rx.mono hle)
          obtain ⟨l1, _, hl1, _, hl1_sub, _, _, _⟩ := hl_rx.split_first hy_mem_rx
          exact hl_rx_avoid h_min (hl1_sub h_min (hdom0_y.mem hl1)) rfl
        -- Examine step `k = 0`, edge `edges[0] = (x, y)`
        obtain ⟨s₁, p₁, hstep0⟩ := hsteps 0 hedges_pos
        rw [hedges_zero, hst0] at hstep0
        have hanc_yx_f : isAnc y x = false := by
          cases h : isAnc y x
          · rfl
          · exact absurd ((hisAnc y x).mp h) hnanc_yx
        by_cases hanc_hx : isAnc h_min x = true
        · rw [addEdgeLNFStep_nonBack_some_ne preds isAnc state₀ hxy hanc_yx_f hly_min
            hanc_hx hx_ne_h] at hstep0
          obtain ⟨hx'_anc, hcases⟩ := propagateIntoLoop_cases hstep0
          set x' := findLoopHead state₀.loopHeaders isAnc (Fintype.card V) x h_min
          have hrefl : ∀ u : V, isAnc u u = true := fun u =>
            (hisAnc u u).mpr (isTreeAncestor_refl D.tree u)
          have hx'_ne : x' ≠ h_min :=
            findLoopHead_ne_of_ne state₀.loopHeaders isAnc hrefl (Fintype.card V) x h_min hx_ne_h
          have hrt_x' : Relation.ReflTransGen (fun a b => state₀.loopHeaders b = some a) x' x :=
            findLoopHead_reflTransGen state₀.loopHeaders isAnc (Fintype.card V) x h_min
          rcases hcases with ⟨hstop, _⟩ | ⟨_, hx'_lh, s', p', hbfs⟩
          · rcases hstop with h1 | h2
            · exact hx'_ne h1
            · have hback0 := hasBackEdge_of_mem_naturalLoop
                (hval₀.mem_naturalLoop_of_loopHeader h2).2
              have hx_in0 : x ∈ naturalLoop G₀ D₀ h_min :=
                hval₀.mem_naturalLoop_of_isLoopAncestor hG₀ hred₀ hback0
                  (IsValidLNF.isLoopAncestor_trans (IsValidLNF.isLoopAncestor_of_loopHeader h2)
                    (isLoopAncestor_iff.mpr hrt_x'))
              exact hl_rx_avoid h_min
                ((header_dominates_of_mem_naturalLoop hred₀ hx_in0).mem hl_rx) rfl
          · have hfuel : remCount state₀.loopHeaders h_min + 1 ≤
                Fintype.card V * Fintype.card V + Fintype.card V + 2 := by
              have := remCount_le_card state₀.loopHeaders h_min; nlinarith
            obtain ⟨_, hwl', hdiff, hpred_closed, _, _⟩ := addEdgeWorklistLoop_spec preds isAnc
              (Fintype.card V) h_min (Fintype.card V * Fintype.card V + Fintype.card V + 2)
              [x'] state₀.loopHeaders (st 1).loopHeaders 0 s' 0 p' hfuel
              (List.nodup_singleton x')
              (fun u hu => by rw [List.mem_singleton.mp hu]; exact hx'_lh)
              (fun u hu => by rw [List.mem_singleton.mp hu]; exact hx'_anc) hbfs
            have hxS := mem_S_of_old_chain (hwl' x' List.mem_cons_self)
              (fun u hne => (hdiff u hne).1) hrt_x'
            exact bfs_escape_contradiction hle D hpreds hisAnc
              (fun p hp => hval₀.dominates_of_loopHeader hred₀ hp)
              (hdom_below_chain 1 hedges_pos) hdom_below_back (hst_anc 1 hedges_pos)
              hpred_closed hl_rx hl_rx_avoid hxS
        · simp only [Bool.not_eq_true] at hanc_hx
          rw [addEdgeLNFStep_nonBack_some_not_isAnc preds isAnc state₀ hxy hanc_yx_f hly_min
            hanc_hx] at hstep0
          cases hstep0
    -- Case 2: by induction on `k ≤ edges.length`, no `z` violates dominance for `h_min` at any `k`
    have hno_all_k : ∀ (k : ℕ), k ≤ edges.length →
        ∀ z : V, (st k).loopHeaders z = some h_min → Dominates G r h_min z := by
      intro k hk
      induction k with
      | zero => rw [hst0]; exact hno_k0
      | succ k ih =>
        have hklt : k < edges.length := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_lt hklt)
        obtain ⟨s, p, hstep⟩ := hsteps k hklt
        rcases addEdgeLNFStep_loopHeaders_cases hstep with
          heq | ⟨h, a', _, ha'ne, ha'lh, ha'anc, s', p', hbfs⟩
        · intro z hz; rw [heq] at hz; exact ih' z hz
        · have hfuel : remCount (st k).loopHeaders h + 1 ≤
              Fintype.card V * Fintype.card V + Fintype.card V + 2 := by
            have := remCount_le_card (st k).loopHeaders h; nlinarith
          obtain ⟨_, _, hdiff, hpred_closed, _, _⟩ := addEdgeWorklistLoop_spec preds isAnc
            (Fintype.card V) h (Fintype.card V * Fintype.card V + Fintype.card V + 2)
            [a'] (st k).loopHeaders (st (k + 1)).loopHeaders 0 s' 0 p' hfuel
            (List.nodup_singleton a')
            (fun u hu => by rw [List.mem_singleton.mp hu]; exact ha'lh)
            (fun u hu => by rw [List.mem_singleton.mp hu]; exact ha'anc) hbfs
          by_cases hhh : h = h_min
          · subst hhh
            intro z hz
            by_contra hndom
            rw [dominates_iff] at hndom
            push Not at hndom
            obtain ⟨l, hl, hh_notin⟩ := hndom
            exact bfs_escape_contradiction le_rfl D hpreds hisAnc ih'
              (hdom_below_chain (k + 1) hk) hdom_below_back (hst_anc (k + 1) hk)
              hpred_closed hl (fun u hu hEq => hh_notin (hEq ▸ hu)) ⟨z, hz, .refl⟩
          · intro z hz
            have hsame : (st (k + 1)).loopHeaders z = (st k).loopHeaders z := by
              by_contra hneq
              exact hhh (Option.some.inj ((hdiff z hneq).1.symm.trans hz))
            exact ih' z (hsame.symm.trans hz)
    -- Case 3: eliminate `Bad h_min`
    rcases hbad_min with ⟨k, hk, z, hhz, hndom⟩ | ⟨u, hu_mem, hu_ne, hanc_hu, hndom⟩
    · exact hndom (hno_all_k k hk z hhz)
    · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hu_mem
      obtain ⟨s, p, hstep⟩ := hsteps k hk
      rw [hget] at hstep
      have hanc_b : isAnc h_min u = true := (hisAnc h_min u).mpr hanc_hu
      rw [addEdgeLNFStep_back preds isAnc (st k) hu_ne hanc_b] at hstep
      obtain ⟨hu'_anc, hcases⟩ := propagateIntoLoop_cases hstep
      set u' := findLoopHead (st k).loopHeaders isAnc (Fintype.card V) u h_min
      have hrt_u' : Relation.ReflTransGen (fun a b => (st k).loopHeaders b = some a) u' u :=
        findLoopHead_reflTransGen (st k).loopHeaders isAnc (Fintype.card V) u h_min
      have hdom_u' : Dominates G r h_min u' ∧ (u' = h_min ∨ D.post u' < D.post h_min) := by
        rcases hcases with ⟨h1 | h2, _⟩ | ⟨_, hu'_lh, s', p', hbfs⟩
        · exact ⟨h1 ▸ dominates_refl G r h_min, Or.inl h1⟩
        · exact ⟨hno_all_k k (Nat.le_of_lt hk) u' h2,
            Or.inr (D.strict_interval_iff.mpr (hst_anc k (Nat.le_of_lt hk) u' h_min h2)).2⟩
        · have hfuel : remCount (st k).loopHeaders h_min + 1 ≤
              Fintype.card V * Fintype.card V + Fintype.card V + 2 := by
            have := remCount_le_card (st k).loopHeaders h_min; nlinarith
          obtain ⟨_, hwl', _, _, _, _⟩ := addEdgeWorklistLoop_spec preds isAnc (Fintype.card V)
            h_min (Fintype.card V * Fintype.card V + Fintype.card V + 2)
            [u'] (st k).loopHeaders (st (k + 1)).loopHeaders 0 s' 0 p' hfuel
            (List.nodup_singleton u')
            (fun v hv => by rw [List.mem_singleton.mp hv]; exact hu'_lh)
            (fun v hv => by rw [List.mem_singleton.mp hv]; exact hu'_anc) hbfs
          have hu'1 : (st (k + 1)).loopHeaders u' = some h_min := hwl' u' List.mem_cons_self
          exact ⟨hno_all_k (k + 1) hk u' hu'1,
            Or.inr (D.strict_interval_iff.mpr (hst_anc (k + 1) hk u' h_min hu'1)).2⟩
      rcases hdom_u'.2 with hu'_eq | hu'_lt
      · rcases hrt_u'.cases_head with hEq | ⟨p₁, hp₁, hp₁u⟩
        · exact hu_ne (hEq.symm.trans hu'_eq)
        · rw [hu'_eq] at hp₁
          have hp₁_lt : D.post p₁ < D.post h_min :=
            (D.strict_interval_iff.mpr (hst_anc k (Nat.le_of_lt hk) p₁ h_min hp₁)).2
          exact hndom (dominates_trans (hno_all_k k (Nat.le_of_lt hk) p₁ hp₁)
            (hdom_below_chain k (Nat.le_of_lt hk) p₁ u hp₁_lt hp₁u))
      · exact hndom (dominates_trans hdom_u'.1
          (hdom_below_chain k (Nat.le_of_lt hk) u' u hu'_lt hrt_u'))

/-- **Theorem 4.2 (full iff characterization)**: repaired Algorithm 2 (`addEdgeLNF`) returns
`some _` if and only if `insertEdge G₀ x y` is reducible. -/
theorem addEdgeLNF_isSome_iff_isReducible [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r)
    (hrepair : IsDFSTInsertionRepair D₀ x y D)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (insertEdge G₀ x y).Adj w v)
    (isAnc₀ isAnc : V → V → Bool)
    (hisAnc₀ : ∀ a b : V, isAnc₀ a b = true ↔ IsTreeAncestor D₀.tree a b)
    (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (coneEdges : List (V × V))
    (hcone_mem : ∀ e ∈ coneEdges, (insertEdge G₀ x y).Adj e.1 e.2)
    (hcone_complete : D₀.classifyEdge x y = .forwardCross →
      ∀ u v : V, G₀.Adj u v →
        IsTreeAncestor D₀.tree (D₀.nca x y) u →
        IsTreeAncestor D₀.tree (D₀.nca x y) v → (u, v) ∈ coneEdges) :
    (addEdgeLNF preds isAnc₀ isAnc (decide (D₀.classifyEdge x y = .forwardCross))
      coneEdges state₀ x y).isSome = true ↔
      IsReducible (insertEdge G₀ x y) r := by
  constructor
  · intro hsome
    by_contra hnred
    have hnone := addEdgeLNF_eq_none_of_not_isReducible hG₀ hred₀ hnred D₀ D hrepair hval₀
      preds hpreds isAnc₀ isAnc hisAnc₀ hisAnc coneEdges hcone_complete
    rw [hnone] at hsome
    cases hsome
  · intro hred
    obtain ⟨st', hst', _⟩ := addEdgeLNF_correct hG₀ hred₀ hred D₀ D hval₀
      preds hpreds isAnc₀ isAnc hisAnc₀ hisAnc coneEdges hcone_mem
    rw [hst']
    rfl

/-- **Theorem 4.2 (soundness of returning `some state'`)**: whenever repaired Algorithm 2 returns
`some state'`, the updated flow graph `insertEdge G₀ x y` is reducible and `state'` is its valid
Havlak loop nesting forest relative to `D`. -/
theorem addEdgeLNF_eq_some_implies [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (D₀ : DFSTree G₀ r) (D : DFSTree (insertEdge G₀ x y) r)
    (hrepair : IsDFSTInsertionRepair D₀ x y D)
    {state₀ state' : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (insertEdge G₀ x y).Adj w v)
    (isAnc₀ isAnc : V → V → Bool)
    (hisAnc₀ : ∀ a b : V, isAnc₀ a b = true ↔ IsTreeAncestor D₀.tree a b)
    (hisAnc : ∀ a b : V, isAnc a b = true ↔ IsTreeAncestor D.tree a b)
    (coneEdges : List (V × V))
    (hcone_mem : ∀ e ∈ coneEdges, (insertEdge G₀ x y).Adj e.1 e.2)
    (hcone_complete : D₀.classifyEdge x y = .forwardCross →
      ∀ u v : V, G₀.Adj u v →
        IsTreeAncestor D₀.tree (D₀.nca x y) u →
        IsTreeAncestor D₀.tree (D₀.nca x y) v → (u, v) ∈ coneEdges)
    (hres : addEdgeLNF preds isAnc₀ isAnc (decide (D₀.classifyEdge x y = .forwardCross))
      coneEdges state₀ x y = some state') :
    IsReducible (insertEdge G₀ x y) r ∧ IsValidLNF (insertEdge G₀ x y) D state' := by
  have hred : IsReducible (insertEdge G₀ x y) r :=
    (addEdgeLNF_isSome_iff_isReducible hG₀ hred₀ D₀ D hrepair hval₀ preds hpreds
      isAnc₀ isAnc hisAnc₀ hisAnc coneEdges hcone_mem hcone_complete).mp (by rw [hres]; rfl)
  obtain ⟨st₁, hst₁, hval₁⟩ := addEdgeLNF_correct hG₀ hred₀ hred D₀ D hval₀
    preds hpreds isAnc₀ isAnc hisAnc₀ hisAnc coneEdges hcone_mem
  have hEq : state' = st₁ := Option.some.inj (hres.symm.trans hst₁)
  exact ⟨hred, hEq ▸ hval₁⟩

/-- **Theorem 4.2 (non-forward-cross specialization)**: when `(x, y)` is not a forward-cross edge
of `D₀`, no DFST repair or cone re-processing is needed (`coneEdges = []`), and `addEdgeLNF`
succeeds iff `insertEdge G₀ x y` is reducible, producing the valid LNF relative to the unchanged
DFS tree `dfsTreeOfInsertNonForwardCross D₀ hnfc`. -/
theorem addEdgeLNF_correct_nonForwardCross [Fintype V] [DecidableEq V]
    {G₀ : Digraph V} {r x y : V}
    (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (D₀ : DFSTree G₀ r) (hnfc : D₀.classifyEdge x y ≠ .forwardCross)
    {state₀ : LNFState V} (hval₀ : IsValidLNF G₀ D₀ state₀)
    (preds : V → List V) (hpreds : ∀ v w : V, w ∈ preds v ↔ (insertEdge G₀ x y).Adj w v)
    (isAnc₀ : V → V → Bool)
    (hisAnc₀ : ∀ a b : V, isAnc₀ a b = true ↔ IsTreeAncestor D₀.tree a b) :
    ((addEdgeLNF preds isAnc₀ isAnc₀ false [] state₀ x y).isSome = true ↔
      IsReducible (insertEdge G₀ x y) r) ∧
    (∀ state' : LNFState V, addEdgeLNF preds isAnc₀ isAnc₀ false [] state₀ x y = some state' →
      IsValidLNF (insertEdge G₀ x y) (dfsTreeOfInsertNonForwardCross D₀ hnfc) state') := by
  let D := dfsTreeOfInsertNonForwardCross D₀ hnfc
  have hDeq := dfsTreeOfInsertNonForwardCross_eq D₀ hnfc
  have hrepair : IsDFSTInsertionRepair D₀ x y D :=
    isDFSTInsertionRepair_iff.mpr ⟨fun _ => hDeq, fun h => absurd h hnfc⟩
  have hisAncD : ∀ a b : V, isAnc₀ a b = true ↔ IsTreeAncestor D.tree a b := by
    intro a b; rw [hDeq.1]; exact hisAnc₀ a b
  have hdec : decide (D₀.classifyEdge x y = .forwardCross) = false := decide_eq_false hnfc
  have hiff := addEdgeLNF_isSome_iff_isReducible hG₀ hred₀ D₀ D hrepair hval₀
    preds hpreds isAnc₀ isAnc₀ hisAnc₀ hisAncD [] (fun _ h => by cases h)
    (fun h => absurd h hnfc)
  rw [hdec] at hiff
  refine ⟨hiff, fun state' hres => ?_⟩
  have hres' : addEdgeLNF preds isAnc₀ isAnc₀ (decide (D₀.classifyEdge x y = .forwardCross))
      [] state₀ x y = some state' := by rw [hdec]; exact hres
  exact (addEdgeLNF_eq_some_implies hG₀ hred₀ D₀ D hrepair hval₀ preds hpreds
    isAnc₀ isAnc₀ hisAnc₀ hisAncD [] (fun _ h => by cases h)
    (fun h => absurd h hnfc) hres').2

end IrreducibleCase

end Papers.arxiv_2604_13664
