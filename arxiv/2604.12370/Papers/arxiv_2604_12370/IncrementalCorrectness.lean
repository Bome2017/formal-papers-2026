module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12370.IncrementalLoop

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Correctness and Localized Work Bounds for Algorithm 1 (Incremental BFS)

Proves initial-state invariant establishment (`incBFS_init_sweepInv`) and all headline correctness,
BFST, Corneil–Krueger BFS-ordering, subtree-localization, and work-bound theorems for Algorithm 1
(`incBFS`, `main.tex` Algorithm 1, lines 453–534).

## Main results

* `Papers.arxiv_2604_12370.incBFS_valid`: `incBFS` preserves `ValidBFSState` (Invariants I1, I2,
  I3, exact shortest-path distances, and `succ` consistency) on `addEdge G x y`.
* `Papers.arxiv_2604_12370.incBFS_isBFSTree`: the output tree is a valid `IsBFSTree` on
  `addEdge G x y`.
* `Papers.arxiv_2604_12370.incBFS_isBFSOrdering`: the output `bfsRevInt` is a valid
  Corneil–Krueger `IsBFSOrdering` on `addEdge G x y`.
* `Papers.arxiv_2604_12370.incBFS_level_eq_dist`: exact shortest-path distance characterization.
* `Papers.arxiv_2604_12370.incBFS_scanned_in_subtree`: every vertex whose outgoing adjacency list
  is scanned by `incBFS` lies in the new BFST subtree rooted at `y`, with no duplicates.
* `Papers.arxiv_2604_12370.incBFS_work_bound`: exact per-counter and total-step work bounds
  (`O(|V| + |E|)` worst-case and localized edge-scan bound over the new subtree of `y`).
-/

public section

namespace Papers.arxiv_2604_12370

universe u

section Algorithm1Correctness

variable {V : Type u} [Fintype V]

/-- When `S₀.level x = some lx` and Algorithm 1's update guard fires (`shouldUpdate = true`), the
initial loop state satisfies `SweepInv` at `lvl₀ = lx + 1`, and
`dist (addEdge G x y) r y = lx + 1`. -/
private theorem incBFS_init_sweepInv [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)} {S₀ : BFSState V} {lx : ℕ}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hupd :
      S₀.level y = none ∨
      ∃ ly, S₀.level y = some ly ∧
        (lx + 1 < ly ∨
          (ly = lx + 1 ∧ ∃ py ipy ix,
            S₀.pred y = some py ∧ S₀.bfsInt py = some ipy ∧
            S₀.bfsInt x = some ix ∧ ix < ipy))) :
    let start₀ := S₀.levelStart lx
    let end₀ := S₀.levelEnd lx
    let initState : IncLoopState V :=
      { bfs := S₀
        p := end₀ + 1
        numDiscovered := S₀.bfsRevInt.length
        thisLevel := IncMap.singleton x y
        nextLevel := IncMap.empty
        exclude := fun v ↦ v == y
        monitor := fun _ ↦ false
        work := IncWork.zero }
    SweepInv G r x y A.adjSucc S₀ lx (lx + 1) start₀ end₀ start₀ initState ∧
    start₀ ≤ end₀ ∧
    dist (addEdge G x y) r y = ((lx + 1 : ℕ) : ℕ∞) := by
  let G' := addEdge G x y
  have hlx_lt : lx < S₀.bfsLevel.length := hS₀.invI2.level_lt_length hlx
  have hbounds := valid_level_bounds hS₀ hlx_lt
  set start₀ := S₀.levelStart lx
  set end₀ := S₀.levelEnd lx
  have hend_eq : end₀ = S₀.bfsLevel[lx] := by
    simp [end₀, BFSState.levelEnd_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlx_lt]
  have hse : start₀ ≤ end₀ := hend_eq ▸ hbounds.1
  have hend_lt : end₀ < S₀.bfsRevInt.length := hend_eq ▸ hbounds.2
  have hdx : dist G r x = lx := (hS₀.level_eq_some_iff_dist x lx).mp hlx
  have hdx' : dist G' r x = lx := (dist_addEdge_le_lx_iff hdx x lx le_rfl).mpr hdx
  rcases Option.isSome_iff_exists.mp ((hS₀.bfsInt_isSome_iff x).mpr (by simp [hlx])) with ⟨ix, hix⟩
  have hx_rev : S₀.bfsRevInt[ix]? = some x := (hS₀.bfsInt_iff_revInt x ix).mp hix
  have hix_len : ix < S₀.bfsRevInt.length := hS₀.bfsInt_lt_length hix
  have hix_blk : start₀ ≤ ix ∧ ix ≤ end₀ := by
    have h1 := (hS₀.invI2.level_block_iff lx hlx_lt ix hix_len).mp (by
      have he : S₀.bfsRevInt[ix] = x := by
        rw [List.getElem?_eq_getElem hix_len] at hx_rev; exact Option.some.inj hx_rev
      rwa [he])
    rwa [← hend_eq] at h1
  have hpre_S0_iff : ∀ v, InPrefix S₀ (end₀ + 1) v ↔ ∃ d ≤ lx, S₀.level v = some d := by
    intro v
    constructor
    · rintro ⟨i, hi, hget⟩
      have hi_len : i < S₀.bfsRevInt.length := by omega
      have hv_some : (S₀.level v).isSome = true :=
        (hS₀.bfsInt_isSome_iff v).mp (by simp [(hS₀.bfsInt_iff_revInt v i).mpr hget])
      rcases Option.isSome_iff_exists.mp hv_some with ⟨d, hd⟩
      refine ⟨d, ?_, hd⟩
      by_contra hgt
      have hd_lt : d < S₀.bfsLevel.length := hS₀.invI2.level_lt_length hd
      have hblk := (hS₀.invI2.level_block_iff d hd_lt i hi_len).mp (by
        rw [List.getElem?_eq_getElem hi_len] at hget; rwa [Option.some.inj hget])
      have hsd_gt : end₀ < S₀.levelStart d := by
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]
        by_cases hxm : lx = m
        · subst hxm; omega
        · have := hS₀.invI2.bfsLevel_strictMono hlx_lt (show m < S₀.bfsLevel.length by omega)
            (by omega)
          omega
      omega
    · rintro ⟨d, hdle, hd⟩
      have hd_lt : d < S₀.bfsLevel.length := hS₀.invI2.level_lt_length hd
      rcases Option.isSome_iff_exists.mp ((hS₀.bfsInt_isSome_iff v).mpr (by simp [hd])) with
        ⟨iv, hiv⟩
      have hiv_len : iv < S₀.bfsRevInt.length := hS₀.bfsInt_lt_length hiv
      have hv_rev : S₀.bfsRevInt[iv]? = some v := (hS₀.bfsInt_iff_revInt v iv).mp hiv
      have hblk := (hS₀.invI2.level_block_iff d hd_lt iv hiv_len).mp (by
        rw [List.getElem?_eq_getElem hiv_len] at hv_rev; rwa [Option.some.inj hv_rev])
      have hle_end : S₀.bfsLevel[d] ≤ end₀ := by
        by_cases hdx_eq : d = lx
        · subst hdx_eq; omega
        · have := hS₀.invI2.bfsLevel_strictMono hd_lt hlx_lt (by omega); omega
      exact ⟨iv, by omega, hv_rev⟩
  have hpre_dist_lt : ∀ v, InPrefix S₀ (end₀ + 1) v ↔ ∃ d < lx + 1, dist G' r v = d := by
    intro v
    rw [hpre_S0_iff v]
    constructor
    · rintro ⟨d, hdle, hd⟩
      exact ⟨d, by omega,
        (dist_addEdge_le_lx_iff hdx v d hdle).mpr ((hS₀.level_eq_some_iff_dist v d).mp hd)⟩
    · rintro ⟨d, hdlt, hd⟩
      exact ⟨d, by omega,
        (hS₀.level_eq_some_iff_dist v d).mpr ((dist_addEdge_le_lx_iff hdx v d (by omega)).mp hd)⟩
  have hy_dist : dist G' r y = ((lx + 1 : ℕ) : ℕ∞) := by
    have hle : dist G' r y ≤ ((lx + 1 : ℕ) : ℕ∞) := by
      calc dist G' r y ≤ dist G' r x + 1 :=
            dist_le_dist_add_one (addEdge_adj.mpr (Or.inr ⟨rfl, rfl⟩))
        _ = ((lx + 1 : ℕ) : ℕ∞) := by simp [G', hdx']
    cases hd : dist G' r y with
    | top => rw [hd] at hle; simp at hle
    | coe d =>
      rw [hd] at hle
      have hdle : d ≤ lx + 1 := Nat.cast_le.mp hle
      by_cases hdlt : d ≤ lx
      · exfalso
        have hyG := (dist_addEdge_le_lx_iff hdx y d hdlt).mp hd
        have hy_lvl := (hS₀.level_eq_some_iff_dist y d).mpr hyG
        rcases hupd with hnone | ⟨ly, hly, hcmp⟩
        · rw [hnone] at hy_lvl; cases hy_lvl
        · rw [hly] at hy_lvl; have := Option.some.inj hy_lvl
          rcases hcmp with h1 | ⟨h2, _⟩ <;> omega
      · have : d = lx + 1 := by omega
        subst d; rfl
  have hy_pred_ne_x : S₀.pred y ≠ some x := by
    intro hpx
    rcases (hS₀.invI1.pred_spec hpx).2 with ⟨d, hd, hly⟩
    rw [hlx] at hd; have := Option.some.inj hd; subst d
    rcases hupd with hnone | ⟨ly, hly', hcmp⟩
    · rw [hnone] at hly; cases hly
    · rw [hly'] at hly; have := Option.some.inj hly
      rcases hcmp with h1 | ⟨_, py, ipy, ix', hpy, hipy, hix', hlt⟩
      · omega
      · rw [hpx] at hpy; have := Option.some.inj hpy; subst py
        rw [hix] at hix' hipy
        have := Option.some.inj hix'; have := Option.some.inj hipy; omega
  have hy_opt : IsOptParent G' S₀ (end₀ + 1) x y := by
    refine ⟨addEdge_adj.mpr (Or.inr ⟨rfl, rfl⟩), ⟨ix, by omega, hx_rev⟩, ?_⟩
    intro u' ⟨iu', hiu', hu'_get⟩ hu'_adj
    have hu'_bi : S₀.bfsInt u' = some iu' := (hS₀.bfsInt_iff_revInt u' iu').mpr hu'_get
    refine ⟨ix, iu', hix, hu'_bi, ?_⟩
    by_cases hux : u' = x
    · subst u'; rw [hix] at hu'_bi; have := Option.some.inj hu'_bi; omega
    · have hu'_adjG : G.Adj u' y := (addEdge_adj.mp hu'_adj).resolve_right (fun h ↦ hux h.1)
      rcases (hpre_S0_iff u').mp ⟨iu', hiu', hu'_get⟩ with ⟨du', hdu'_le, hdu'⟩
      rcases hS₀.level_le_add_one_of_adj hdu' hu'_adjG with ⟨ly, hly, hly_le⟩
      rcases hupd with hnone | ⟨ly', hly', hcmp⟩
      · rw [hnone] at hly; cases hly
      · rw [hly'] at hly; have := Option.some.inj hly; subst ly'
        rcases hcmp with hgt | ⟨_, py, ipy, ix', hpy, hipy, hix', hlt⟩
        · omega
        · rcases hS₀.invI3.parent_min_bfsInt hpy (by simp [hdu']) hu'_adjG with
            ⟨ipy', iu'', hipy', hiu'', hle_p⟩
          rw [hipy] at hipy'; rw [hu'_bi] at hiu''; rw [hix] at hix'
          have := Option.some.inj hipy'; have := Option.some.inj hiu''
          have := Option.some.inj hix'; omega
  have hlt_start_lvl : ∀ u iu, iu < start₀ → S₀.bfsRevInt[iu]? = some u →
      ∃ du < lx, S₀.level u = some du := by
    intro u iu hiu hget
    rcases (hpre_S0_iff u).mp ⟨iu, by omega, hget⟩ with ⟨du, hdu_le, hdu⟩
    refine ⟨du, ?_, hdu⟩
    by_contra hge
    have hdeq : du = lx := by omega
    subst du
    have hblk := (hS₀.invI2.level_block_iff lx hlx_lt iu (by omega)).mp (by
      rw [List.getElem?_eq_getElem (by omega)] at hget; rwa [Option.some.inj hget])
    exact absurd hblk.1 (by omega)
  set initState : IncLoopState V :=
    { bfs := S₀, p := end₀ + 1, numDiscovered := S₀.bfsRevInt.length,
      thisLevel := IncMap.singleton x y, nextLevel := IncMap.empty,
      exclude := fun v ↦ v == y, monitor := fun _ ↦ false, work := IncWork.zero }
  have hI0 : IncBaseInv G r x y A.adjSucc S₀ lx (lx + 1) start₀ end₀ start₀ initState :=
    { lvl_ge := le_rfl
      range_valid := ⟨le_rfl, by omega⟩
      p_ge := le_rfl
      p_le_revLen := by change end₀ + 1 ≤ S₀.bfsRevInt.length; omega
      revLen_eq := by change S₀.bfsRevInt.length = max S₀.bfsRevInt.length (end₀ + 1); omega
      numDisc_eq := (card_bfsInt_eq_length hS₀).symm
      prefix_nodup := fun i j hi hj heq ↦ by
        change i < end₀ + 1 at hi; change j < end₀ + 1 at hj
        change S₀.bfsRevInt[i]? = S₀.bfsRevInt[j]? at heq
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at heq
        exact (List.Nodup.getElem_inj_iff hS₀.bfsRevInt_nodup).mp (Option.some.inj heq)
      revInt_zero := hS₀.bfsRevInt_zero
      bfsInt_prefix := fun i v _ hget ↦ (hS₀.bfsInt_iff_revInt v i).mpr hget
      prefix_dist_lt := hpre_dist_lt
      prefix_cur_lvl := fun i _ hlo hhi _ ↦ by change i < end₀ + 1 at hhi; omega
      level_prefix := fun v d hv ↦ by
        rcases (hpre_S0_iff v).mp hv with ⟨dv, hdv_le, hdv⟩
        have hdvG : dist G r v = dv := (hS₀.level_eq_some_iff_dist v dv).mp hdv
        have hdvG' : dist G' r v = dv := (dist_addEdge_le_lx_iff hdx v dv hdv_le).mpr hdvG
        rw [hdv, hdvG']
        constructor
        · intro h; exact congrArg Nat.cast (Option.some.inj h)
        · intro h; exact congrArg some (Nat.cast_injective h)
      level_root := hS₀.invI1.level_root
      pred_root := hS₀.invI1.pred_root
      pred_prefix_spec := fun v p hv hp ↦ by
        rcases hS₀.invI1.pred_spec hp with ⟨hadj, d, hlp, hlv⟩
        rcases (hpre_S0_iff v).mp hv with ⟨dv, hdv_le, hdv⟩
        rw [hdv] at hlv; have := Option.some.inj hlv
        exact ⟨addEdge_adj.mpr (Or.inl hadj),
          (hpre_S0_iff p).mpr ⟨d, by omega, hlp⟩, d, hlp, hdv ▸ hlv⟩
      pred_prefix_isSome := fun v hv hvne ↦ by
        rcases (hpre_S0_iff v).mp hv with ⟨d, _, hd⟩
        exact hS₀.invI1.pred_isSome_of_ne_root (by simp [hd]) hvne
      bfsLevel_len_ge := by change lx + 1 ≤ S₀.bfsLevel.length; omega
      bfsLevel_zero := hS₀.invI2.bfsLevel_zero
      bfsLevel_strictMono := fun l₁ l₂ h₁ h₂ hlt _ ↦ hS₀.invI2.bfsLevel_strictMono h₁ h₂ hlt
      bfsLevel_prev := by
        change S₀.bfsLevel[lx + 1 - 1]? = some end₀
        simp only [Nat.add_sub_cancel, hend_eq]
        exact List.getElem?_eq_getElem hlx_lt
      start₀_eq := by
        change start₀ = S₀.levelStart (lx + 1 - 1)
        simp [start₀]
      level_block_prev := fun l hl _ i hi _ ↦ hS₀.invI2.level_block_iff l hl i hi
      opt_parent_prefix := fun v p hv hp ↦ by
        rcases hS₀.invI1.pred_spec hp with ⟨hadj, d, hlp, hlv⟩
        rcases (hpre_S0_iff v).mp hv with ⟨dv, hdv_le, hdv⟩
        rw [hdv] at hlv; have := Option.some.inj hlv
        refine ⟨addEdge_adj.mpr (Or.inl hadj), (hpre_S0_iff p).mpr ⟨d, by omega, hlp⟩,
          fun u' hu' hu'_adj ↦ ?_⟩
        rcases (hpre_S0_iff u').mp hu' with ⟨du', hdu'_le, hdu'⟩
        have hu'_adjG : G.Adj u' v := by
          rcases addEdge_adj.mp hu'_adj with hG | ⟨hux, hvy⟩
          · exact hG
          · exfalso
            subst v
            rcases (hpre_dist_lt y).mp hv with ⟨dy, hdy_lt, hdy_eq⟩
            rw [hy_dist] at hdy_eq; have := Nat.cast_injective hdy_eq; omega
        exact hS₀.invI3.parent_min_bfsInt hp (by simp [hdu']) hu'_adjG
      parent_mono_prefix := fun i j u v pu pv iu iv hij _ hu hv hpu hpv hiu hiv ↦
        hS₀.invI3.parent_bfsInt_mono hij hu hv hpu hpv hiu hiv
      done_parents_complete := fun u iu v hiu hu hd hopt ↦ by
        exfalso
        rcases hlt_start_lvl u iu hiu hu with ⟨du, hdu_lt, hdu⟩
        have hduG' : dist G' r u = du :=
          (dist_addEdge_le_lx_iff hdx u du (by omega)).mpr
            ((hS₀.level_eq_some_iff_dist u du).mp hdu)
        have hle : dist G' r v ≤ ((du + 1 : ℕ) : ℕ∞) := by
          calc dist G' r v ≤ dist G' r u + 1 := dist_le_dist_add_one hopt.1
            _ = ((du + 1 : ℕ) : ℕ∞) := by simp [G', hduG']
        rw [hd] at hle; have : lx + 1 ≤ du + 1 := Nat.cast_le.mp hle; omega
      succ_done := fun u iu hiu hu ↦ by
        rcases hlt_start_lvl u iu hiu hu with ⟨du, hdu_lt, hdu⟩
        refine ⟨hS₀.succ_nodup u, fun w ↦ ?_, hS₀.succ_sorted u⟩
        rw [hS₀.mem_succ_iff]
        constructor
        · intro hpw
          rcases (hS₀.invI1.pred_spec hpw).2 with ⟨d, hd, hlw⟩
          rw [hdu] at hd; have := Option.some.inj hd
          exact ⟨(hpre_S0_iff w).mpr ⟨d + 1, by omega, hlw⟩, hpw⟩
        · exact And.right
      succ_after := fun u hnot ↦ by
        refine ⟨hS₀.succ_nodup u, fun w ↦ ?_, hS₀.succ_sorted u⟩
        rw [hS₀.mem_succ_iff]
        constructor
        · intro hpw
          refine ⟨fun hwpre ↦ ?_, hpw⟩
          rcases (hS₀.invI1.pred_spec hpw).2 with ⟨du, hdu, hlw⟩
          rcases (hpre_S0_iff w).mp hwpre with ⟨dw, hdw_le, hdw⟩
          rw [hdw] at hlw; have := Option.some.inj hlw
          have hdu_lt : du < lx := by omega
          rcases Option.isSome_iff_exists.mp ((hS₀.bfsInt_isSome_iff u).mpr (by simp [hdu])) with
            ⟨iu, hiu⟩
          have hiu_len : iu < S₀.bfsRevInt.length := hS₀.bfsInt_lt_length hiu
          have hu_rev : S₀.bfsRevInt[iu]? = some u := (hS₀.bfsInt_iff_revInt u iu).mp hiu
          have hblk := (hS₀.invI2.level_block_iff du (by omega) iu hiu_len).mp (by
            rw [List.getElem?_eq_getElem hiu_len] at hu_rev; rwa [Option.some.inj hu_rev])
          have hiu_lt_start : iu < start₀ := by
            obtain ⟨m, rfl⟩ : ∃ m, lx = m + 1 := ⟨lx - 1, by omega⟩
            simp only [start₀, BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show m < S₀.bfsLevel.length by omega), Option.getD_some]
            by_cases hdm : du = m
            · subst hdm; omega
            · have := hS₀.invI2.bfsLevel_strictMono (show du < S₀.bfsLevel.length by omega)
                (show m < S₀.bfsLevel.length by omega) (by omega)
              omega
          exact hnot ⟨iu, by omega, by omega, hu_rev⟩
        · exact And.right
      unfin_level := fun _ _ ↦ rfl
      unfin_pred := fun _ _ ↦ rfl
      unfin_bfsInt := fun _ _ ↦ rfl
      revInt_suffix := fun _ _ ↦ rfl
      thisLevel_dom_lvl := fun u hu ↦ by
        simp only [initState, IncMap.lookup_singleton] at hu
        split_ifs at hu with hux
        · subst u; exact ⟨ix, hix_blk.1, hix_blk.2, hx_rev⟩
        · simp at hu
      thisLevel_bucket_spec := fun u qs hqs ↦ by
        simp only [initState, IncMap.lookup_singleton] at hqs
        split_ifs at hqs with hux
        · subst u
          have hqse : qs = [y] := (Option.some.inj hqs).symm
          subst qs
          refine ⟨List.nodup_singleton y, fun q hq ↦ ?_⟩
          rw [List.mem_singleton.mp hq]
          exact ⟨hy_dist, hy_opt, hy_pred_ne_x, rfl, by simp [initState], Or.inl rfl⟩
      thisLevel_complete := fun u iu v hlo hhi hu hvd hopt hp_ne ↦ by
        change S₀.bfsRevInt[iu]? = some u at hu
        by_cases huv_xy : u = x ∧ v = y
        · rcases huv_xy with ⟨hux, hvy⟩
          subst u; subst v
          exact ⟨[y], by simp [initState], by simp⟩
        · exfalso
          have huvG : G.Adj u v := (addEdge_adj.mp hopt.1).resolve_right huv_xy
          have hu_lvl : S₀.level u = some lx := by
            have hblk := (hS₀.invI2.level_block_iff lx hlx_lt iu (by omega)).mpr
              ⟨hlo, by omega⟩
            rw [List.getElem?_eq_getElem (by omega)] at hu
            rwa [← Option.some.inj hu]
          rcases hS₀.level_le_add_one_of_adj hu_lvl huvG with ⟨lv, hlv, hlv_le⟩
          have hlv_eq : lv = lx + 1 := by
            have hdvG := (hS₀.level_eq_some_iff_dist v lv).mp hlv
            have hle := dist_addEdge_le G r x y v
            rw [hvd, hdvG] at hle; have : lx + 1 ≤ lv := Nat.cast_le.mp hle; omega
          subst lv
          have hv_ne_r : v ≠ r := by
            intro heq; subst heq; rw [hS₀.invI1.level_root] at hlv
            have := Option.some.inj hlv; omega
          rcases Option.isSome_iff_exists.mp
            (hS₀.invI1.pred_isSome_of_ne_root (by simp [hlv]) hv_ne_r) with ⟨pv, hpv⟩
          rcases hS₀.invI3.parent_min_bfsInt hpv (by simp [hu_lvl]) huvG with
            ⟨ipv, iu', hipv, hiu', hle_p⟩
          have hpv_ne_u : pv ≠ u := fun h ↦ hp_ne (h ▸ hpv)
          have hipv_lt : ipv < iu' := by
            by_contra hge
            have : ipv = iu' := by omega
            subst this
            exact hpv_ne_u (Option.some.inj
              (((hS₀.bfsInt_iff_revInt pv ipv).mp hipv).symm.trans
                ((hS₀.bfsInt_iff_revInt u ipv).mp hiu')))
          rcases (hS₀.invI1.pred_spec hpv).2 with ⟨dpv, hdpv, hlv'⟩
          rw [hlv] at hlv'; have := Option.some.inj hlv'
          have hpv_pre : InPrefix S₀ (end₀ + 1) pv := (hpre_S0_iff pv).mpr ⟨dpv, by omega, hdpv⟩
          have hpv_adj' : G'.Adj pv v := addEdge_adj.mpr (Or.inl (hS₀.invI1.pred_spec hpv).1)
          rcases hopt.2.2 pv hpv_pre hpv_adj' with ⟨iu1, ipv1, h1, h2, hle1⟩
          rw [hiu'] at h1; rw [hipv] at h2
          have := Option.some.inj h1; have := Option.some.inj h2; omega
      nextLevel_nonempty_iff := by simp [initState]
      nextLevel_has_dist_succ := by simp [initState]
      nextLevel_dom_cur := fun _ h ↦ by simp [initState] at h
      nextLevel_bucket_spec := fun _ _ h ↦ by simp [initState] at h
      nextLevel_covered := fun _ iq _ hlo hhi ↦ by change iq < end₀ + 1 at hhi; omega
      monitor_unfin_spec := fun _ _ h ↦ by simp [initState] at h
      monitor_rem_complete := fun _ _ _ _ _ _ h ↦ by simp [initState] at h
      exclude_sound := fun z hex _ ↦ by
        simp only [initState, beq_iff_eq] at hex
        subst z
        exact Or.inl ⟨x, [y], by simp [initState], by simp⟩
      unscanned_order := fun u iu hiu hget _ _ ↦ by
        refine ⟨rfl, fun w iw₀ iu₀ h1 h2 h3 ↦ ?_⟩
        have hiu_eq : iu = iu₀ := Option.some.inj
          (((hS₀.bfsInt_iff_revInt u iu).mpr hget).symm.trans h2)
        exact ⟨iw₀, by omega, (hS₀.bfsInt_iff_revInt w iw₀).mp h1⟩
      scanned_nodup := List.nodup_nil
      scanned_in_prefix := fun _ h ↦ by simp [initState] at h
      scanned_in_subtree := fun _ h ↦ by simp [initState] at h
      edgesScanned_eq := by simp [initState]
      fastPathSkips_le := by simp [initState]
      verticesEmitted_le := by simp [initState] }
  refine ⟨{
    base := hI0
    succ_untouched := fun u hnot ↦ by
      refine ⟨hS₀.succ_nodup u, fun w ↦ ?_, hS₀.succ_sorted u⟩
      rw [hS₀.mem_succ_iff]
      constructor
      · intro hpw
        refine ⟨fun hwpre ↦ ?_, hpw⟩
        rcases (hS₀.invI1.pred_spec hpw).2 with ⟨du, hdu, hlw⟩
        rcases (hpre_S0_iff w).mp hwpre with ⟨dw, hdw_le, hdw⟩
        rw [hdw] at hlw; have := Option.some.inj hlw
        have hdu_lt : du < lx := by omega
        rcases Option.isSome_iff_exists.mp ((hS₀.bfsInt_isSome_iff u).mpr (by simp [hdu])) with
          ⟨iu, hiu⟩
        have hiu_len : iu < S₀.bfsRevInt.length := hS₀.bfsInt_lt_length hiu
        have hu_rev : S₀.bfsRevInt[iu]? = some u := (hS₀.bfsInt_iff_revInt u iu).mp hiu
        have hblk := (hS₀.invI2.level_block_iff du (by omega) iu hiu_len).mp (by
          rw [List.getElem?_eq_getElem hiu_len] at hu_rev; rwa [Option.some.inj hu_rev])
        have hiu_lt_start : iu < start₀ := by
          obtain ⟨m, rfl⟩ : ∃ m, lx = m + 1 := ⟨lx - 1, by omega⟩
          simp only [start₀, BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show m < S₀.bfsLevel.length by omega), Option.getD_some]
          by_cases hdm : du = m
          · subst hdm; omega
          · have := hS₀.invI2.bfsLevel_strictMono (show du < S₀.bfsLevel.length by omega)
              (show m < S₀.bfsLevel.length by omega) (by omega)
            omega
        exact hnot ⟨iu, hiu_lt_start, by omega, hu_rev⟩
      · exact And.right
    prefix_cur_lt := fun i _ hlo hhi _ ↦ by change i < end₀ + 1 at hhi; omega
    nextLevel_keys_scanned := fun _ h ↦ by simp at h
    prefix_excl_false := fun u iu hiu hget _ ↦ by
      change (u == y) = false
      apply beq_false_of_ne
      intro heq; subst u
      rcases (hpre_dist_lt y).mp ⟨iu, hiu, hget⟩ with ⟨dy, hdy_lt, hdy_eq⟩
      rw [hy_dist] at hdy_eq; have := Nat.cast_injective hdy_eq; omega }, hse, hy_dist⟩

/-- Combined correctness and work-bound characterization for **Algorithm 1** (`incBFS`). -/
theorem incBFS_spec [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (addEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    let res := incBFS A S
    ValidBFSState (addEdge G x y) r res.1 ∧
    res.2.parentsVisited ≤ res.1.bfsRevInt.length ∧
    res.2.fastPathSkips ≤ res.2.parentsVisited ∧
    res.2.verticesEmitted ≤ res.1.bfsRevInt.length ∧
    res.2.scannedVertices.Nodup ∧
    (∀ q ∈ res.2.scannedVertices, Relation.ReflTransGen res.1.treeDigraph.Adj y q) ∧
    res.2.edgesScanned = (res.2.scannedVertices.map fun q ↦ (A.adjSucc q).length).sum := by
  dsimp only
  cases hlx : S.level x with
  | none =>
    rw [incBFS_of_level_x_none A hlx]
    exact ⟨hS.addEdge_noop (Or.inl hlx), by simp, by simp,
      by simp, List.nodup_nil, (fun _ h ↦ by simp at h), by simp⟩
  | some lx =>
    rw [incBFS_of_level_x_some A hlx]
    dsimp only
    set shouldUpdate : Bool :=
      if (S.level y).isNone = true then true
      else
        match S.level y with
        | none => true
        | some ly =>
          if ly > lx + 1 then true
          else if (ly == lx + 1) = true then
            match S.pred y with
            | none => false
            | some py =>
              match S.bfsInt py, S.bfsInt x with
              | some ipy, some ix => decide (ipy > ix)
              | _, _ => false
          else false
    change
      (let res := if !shouldUpdate then (S, IncWork.zero) else
        incBFSLoop A.adjSucc (S.level y).isNone (Fintype.card V + 1) (lx + 1)
          (S.levelStart lx) (S.levelEnd lx)
          { bfs := S, p := S.levelEnd lx + 1, numDiscovered := S.bfsRevInt.length,
            thisLevel := IncMap.singleton x y, nextLevel := IncMap.empty,
            exclude := fun v ↦ v == y, monitor := fun _ ↦ false, work := IncWork.zero }
      ValidBFSState (addEdge G x y) r res.1 ∧
      res.2.parentsVisited ≤ res.1.bfsRevInt.length ∧
      res.2.fastPathSkips ≤ res.2.parentsVisited ∧
      res.2.verticesEmitted ≤ res.1.bfsRevInt.length ∧
      res.2.scannedVertices.Nodup ∧
      (∀ q ∈ res.2.scannedVertices, Relation.ReflTransGen res.1.treeDigraph.Adj y q) ∧
      res.2.edgesScanned = (res.2.scannedVertices.map fun q ↦ (A.adjSucc q).length).sum)
    by_cases hupd_f : shouldUpdate = false
    · simp only [hupd_f, Bool.not_false, ↓reduceIte]
      have hguard : S.level x = none ∨
          ∃ lx' ly : ℕ, S.level x = some lx' ∧ S.level y = some ly ∧
            (ly < lx' + 1 ∨
              (ly = lx' + 1 ∧ ∃ (p : V) (ip ix : ℕ),
                S.pred y = some p ∧ S.bfsInt p = some ip ∧ S.bfsInt x = some ix ∧ ip ≤ ix)) := by
        cases hly : S.level y with
        | none => simp [shouldUpdate, hly] at hupd_f
        | some ly =>
          simp only [shouldUpdate, hly, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte] at hupd_f
          refine Or.inr ⟨lx, ly, hlx, rfl, ?_⟩
          by_cases hgt : ly > lx + 1
          · simp [hgt] at hupd_f
          · simp only [hgt, ↓reduceIte] at hupd_f
            by_cases heq : ly = lx + 1
            · subst ly
              simp only [beq_self_eq_true, ↓reduceIte] at hupd_f
              have hy_ne_r : y ≠ r := by
                intro heq; subst heq; rw [hS.invI1.level_root] at hly
                have := Option.some.inj hly; omega
              rcases Option.isSome_iff_exists.mp
                (hS.invI1.pred_isSome_of_ne_root (by simp [hly]) hy_ne_r) with ⟨py, hpy⟩
              rcases (hS.invI1.pred_spec hpy).2 with ⟨_, hlpy, _⟩
              rcases Option.isSome_iff_exists.mp
                ((hS.bfsInt_isSome_iff py).mpr (by simp [hlpy])) with ⟨ipy, hipy⟩
              rcases Option.isSome_iff_exists.mp
                ((hS.bfsInt_isSome_iff x).mpr (by simp [hlx])) with ⟨ix, hix⟩
              rw [hpy] at hupd_f; dsimp only at hupd_f
              rw [hipy, hix] at hupd_f; dsimp only at hupd_f
              have hnotgt : ¬ (ipy > ix) := of_decide_eq_false hupd_f
              exact Or.inr ⟨rfl, py, ipy, ix, hpy, hipy, hix, by omega⟩
            · exact Or.inl (by omega)
      exact ⟨hS.addEdge_noop hguard, by simp, by simp,
        by simp, List.nodup_nil, (fun _ h ↦ by simp at h), by simp⟩
    · have hupd_b : shouldUpdate = true := Bool.eq_true_of_not_eq_false hupd_f
      simp only [hupd_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hupd :
          S.level y = none ∨
          ∃ ly, S.level y = some ly ∧
            (lx + 1 < ly ∨
              (ly = lx + 1 ∧ ∃ py ipy ix,
                S.pred y = some py ∧ S.bfsInt py = some ipy ∧
                S.bfsInt x = some ix ∧ ix < ipy)) := by
        cases hly : S.level y with
        | none => exact Or.inl rfl
        | some ly =>
          simp only [shouldUpdate, hly, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte] at hupd_b
          refine Or.inr ⟨ly, rfl, ?_⟩
          by_cases hgt : ly > lx + 1
          · exact Or.inl hgt
          · simp only [hgt, ↓reduceIte] at hupd_b
            by_cases heq : ly = lx + 1
            · subst ly
              simp only [beq_self_eq_true, ↓reduceIte] at hupd_b
              cases hpy : S.pred y with
              | none => simp [hpy] at hupd_b
              | some py =>
                rw [hpy] at hupd_b; dsimp only at hupd_b
                cases hipy : S.bfsInt py with
                | none => simp [hipy] at hupd_b
                | some ipy =>
                  rw [hipy] at hupd_b
                  cases hix : S.bfsInt x with
                  | none => simp [hix] at hupd_b
                  | some ix =>
                    rw [hix] at hupd_b; dsimp only at hupd_b
                    exact Or.inr ⟨rfl, py, ipy, ix, rfl, hipy, rfl, of_decide_eq_true hupd_b⟩
            · have hb : (ly == lx + 1) = false := beq_false_of_ne heq
              simp [hb] at hupd_b
      rcases incBFS_init_sweepInv (A := A) hS hlx hupd with ⟨hSw0, hse0, hy_dist⟩
      exact incBFSLoop_valid hS hlx rfl (Fintype.card V + 1) (lx + 1) (S.levelStart lx)
        (S.levelEnd lx) _ hSw0 hse0 rfl (fun _ ↦ rfl) ⟨y, hy_dist⟩
        (by simp) (by omega)

/-- **Algorithm 1 correctness** (`main.tex` Algorithm 1, lines 453–534):
`incBFS` preserves `ValidBFSState` (Invariants I1, I2, I3, exact distances, and `succ` consistency)
after inserting edge `(x, y)`. -/
theorem incBFS_valid [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (addEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    ValidBFSState (addEdge G x y) r (incBFS A S).1 :=
  (incBFS_spec A hS).1

/-- **Algorithm 1 BFST preservation**: the tree produced by `incBFS` is a valid BFST of
`addEdge G x y` rooted at `r`. -/
theorem incBFS_isBFSTree [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (addEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    IsBFSTree (addEdge G x y) (incBFS A S).1.treeDigraph r :=
  (incBFS_valid A hS).isBFSTree

/-- **Algorithm 1 BFS-ordering preservation**: the vertex sequence `bfsRevInt` produced by `incBFS`
is a valid Corneil–Krueger BFS ordering (`main.tex` §1, lines 125–133) of `addEdge G x y`. -/
theorem incBFS_isBFSOrdering [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (addEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    IsBFSOrdering (addEdge G x y) (incBFS A S).1.bfsRevInt :=
  (incBFS_valid A hS).isBFSOrdering

/-- **Algorithm 1 exact shortest-path distances**: `level v = some d` iff
`dist (addEdge G x y) r v = d`. -/
theorem incBFS_level_eq_dist [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (addEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S)
    (v : V) (d : ℕ) :
    (incBFS A S).1.level v = some d ↔ dist (addEdge G x y) r v = d :=
  (incBFS_valid A hS).level_eq_some_iff_dist v d

/-- **Algorithm 1 subtree localization of scanned vertices**: every vertex whose outgoing adjacency
list `adjSucc q` is scanned by `incBFS` lies in the updated BFST subtree rooted at `y`, and each
such vertex is scanned at most once. -/
theorem incBFS_scanned_in_subtree [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (addEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    (incBFS A S).2.scannedVertices.Nodup ∧
    ∀ q ∈ (incBFS A S).2.scannedVertices,
      Relation.ReflTransGen (incBFS A S).1.treeDigraph.Adj y q :=
  ⟨(incBFS_spec A hS).2.2.2.2.1, (incBFS_spec A hS).2.2.2.2.2.1⟩

/-- **Algorithm 1 exact and worst-case work bounds**:
* `parentsVisited ≤ |V|` and `fastPathSkips ≤ parentsVisited`,
* `verticesEmitted ≤ |V|`,
* `edgesScanned = ∑ q ∈ scannedVertices, deg⁺(q) ≤ ∑ u ∈ V, deg⁺(u)`,
* `totalSteps ≤ 1 + 2 * |V| + ∑ u ∈ V, deg⁺(u)` (`O(n + m)` worst-case, `main.tex` line 401). -/
theorem incBFS_work_bound [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (addEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    let res := incBFS A S
    res.2.parentsVisited ≤ Fintype.card V ∧
    res.2.fastPathSkips ≤ res.2.parentsVisited ∧
    res.2.verticesEmitted ≤ Fintype.card V ∧
    res.2.edgesScanned = (res.2.scannedVertices.map fun q ↦ (A.adjSucc q).length).sum ∧
    res.2.edgesScanned ≤ ∑ u : V, (A.adjSucc u).length ∧
    res.2.totalSteps ≤ 1 + 2 * Fintype.card V + ∑ u : V, (A.adjSucc u).length := by
  rcases incBFS_spec A hS with ⟨hval, hpv, hfps, hem, hnd, _, hedg⟩
  have hlen_le : (incBFS A S).1.bfsRevInt.length ≤ Fintype.card V := by
    have hcard := List.toFinset_card_of_nodup hval.bfsRevInt_nodup
    have hle := Finset.card_le_univ (incBFS A S).1.bfsRevInt.toFinset
    simpa [hcard] using hle
  have hedg_le : (incBFS A S).2.edgesScanned ≤ ∑ u : V, (A.adjSucc u).length := by
    rw [hedg]
    have hsum : ((incBFS A S).2.scannedVertices.map fun q ↦ (A.adjSucc q).length).sum =
        ∑ q ∈ (incBFS A S).2.scannedVertices.toFinset, (A.adjSucc q).length := by
      rw [List.sum_toFinset _ hnd]
    rw [hsum]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  refine ⟨le_trans hpv hlen_le, hfps, le_trans hem hlen_le, hedg, hedg_le, ?_⟩
  rw [IncWork.totalSteps_eq]
  omega

end Algorithm1Correctness

end Papers.arxiv_2604_12370
