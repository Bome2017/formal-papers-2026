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

public import Papers.arxiv_2604_12370.DecrementalLoop

/-!
# Decremental BFS Full Correctness and Work Bounds (Algorithm 2)

This file ties Stage 1 (`decPreScanLoop_spec`), Stage 2 (`decBFSLoop_valid`), and Stage 3
(`decFinalize_valid`) together into the top-level correctness and work-bound theorems for
**Algorithm 2** (`alg:dec-bfs-remove-edge`, `main.tex` lines 547–645).

## Main results

* `Papers.arxiv_2604_12370.decBFS_spec`: unified correctness, subtree localization, and exact
  work-accounting specification of `decBFS`.
* `Papers.arxiv_2604_12370.decBFS_valid`: `decBFS` preserves `ValidBFSState` (Invariants I1, I2,
  I3, exact shortest-path distances, and `succ` consistency) after deleting `(x, y)`.
* `Papers.arxiv_2604_12370.decBFS_isBFSTree`: `decBFS` maintains a valid BFST of `delEdge G x y`.
* `Papers.arxiv_2604_12370.decBFS_isBFSOrdering`: `decBFS` maintains a valid Corneil–Krueger BFS
  ordering of `delEdge G x y`.
* `Papers.arxiv_2604_12370.decBFS_level_eq_dist`: exact shortest-path distance characterization
  `(decBFS A S).1.level v = some d ↔ dist (delEdge G x y) r v = d`.
* `Papers.arxiv_2604_12370.decBFS_prescan_in_subtree`: every vertex whose incoming adjacency list
  is scanned during Stage 1 belongs to the pre-deletion detached subtree `InSubtree S y`, and each
  vertex is scanned at most once.
* `Papers.arxiv_2604_12370.decBFS_work_bound`: exact localized Stage 1 edge count and `O(n + m)`
  worst-case total-step bound for Algorithm 2.
-/

namespace Papers.arxiv_2604_12370

public section

section DecMain

universe u
variable {V : Type u}

/-- Initial Stage 2 state `initLoop` (after Stage 1 pre-scan and removing tree edge `(x, y)`)
satisfies `DecSweepInv` at level `lx + 1`. -/
private theorem decBFS_init_sweepInv [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (delEdge G x y)} {S₀ : BFSState V} {lx : ℕ}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx) (hpy : S₀.pred y = some x) :
    let initPre : DecPreScanState V :=
      { addLevel := IncMap.empty
        monitor := fun _ ↦ false
        unreachable := fun _ ↦ false
        unreachord := []
        work := DecWork.zero }
    let pre := decPreScanLoop A.adjPred S₀ y (S₀.bfsRevInt.length + 1) [(x, [y])] initPre
    let S_cut : BFSState V :=
      { S₀ with
        pred := fun v ↦ if v == y then none else S₀.pred v
        succ := fun u ↦ if u == x then (S₀.succ u).erase y else S₀.succ u }
    let initLoop : DecLoopState V :=
      { bfs := S_cut
        p := S₀.levelEnd lx + 1
        addLevel := pre.addLevel
        monitor := pre.monitor
        unreachable := pre.unreachable
        exclude := fun _ ↦ false
        work := pre.work }
    DecSweepInv G r x y S₀ pre lx (lx + 1) (S₀.levelStart lx) (S₀.levelEnd lx)
      (S₀.levelStart lx) (S₀.levelStart lx) initLoop ∧
    S₀.levelStart lx ≤ S₀.levelEnd lx := by
  let G' := delEdge G x y
  let initPre : DecPreScanState V :=
    { addLevel := IncMap.empty, monitor := fun _ ↦ false, unreachable := fun _ ↦ false,
      unreachord := [], work := DecWork.zero }
  let pre := decPreScanLoop A.adjPred S₀ y (S₀.bfsRevInt.length + 1) [(x, [y])] initPre
  rcases decPreScanLoop_spec (A := A) hS₀ hpy hlx with ⟨hPre, hPre_all⟩
  let S_cut : BFSState V :=
    { S₀ with
      pred := fun v ↦ if v == y then none else S₀.pred v
      succ := fun u ↦ if u == x then (S₀.succ u).erase y else S₀.succ u }
  let initLoop : DecLoopState V :=
    { bfs := S_cut, p := S₀.levelEnd lx + 1, addLevel := pre.addLevel, monitor := pre.monitor,
      unreachable := pre.unreachable, exclude := fun _ ↦ false, work := pre.work }
  have hly : S₀.level y = some (lx + 1) := by
    rcases (hS₀.invI1.pred_spec hpy).2 with ⟨d, h1, h2⟩
    rw [hlx] at h1; exact Option.some.inj h1 ▸ h2
  have hlx_lt : lx < S₀.bfsLevel.length := hS₀.invI2.level_lt_length hlx
  have hend_eq : S₀.levelEnd lx = S₀.bfsLevel[lx]'hlx_lt := by
    rw [BFSState.levelEnd_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlx_lt]
    rfl
  rcases valid_level_bounds hS₀ hlx_lt with ⟨hse', hend_lt'⟩
  have hse : S₀.levelStart lx ≤ S₀.levelEnd lx := hend_eq ▸ hse'
  have hend_lt : S₀.levelEnd lx < S₀.bfsRevInt.length := hend_eq ▸ hend_lt'
  have hlevel_of_idx : ∀ i v, i < S₀.levelEnd lx + 1 → S₀.bfsRevInt[i]? = some v →
      ∃ d ≤ lx, S₀.level v = some d := by
    intro i v hi hget
    have hi_rev : i < S₀.bfsRevInt.length := by omega
    have hbi : S₀.bfsInt v = some i := (hS₀.bfsInt_iff_revInt v i).mpr hget
    have hlv_some : (S₀.level v).isSome = true := (hS₀.bfsInt_isSome_iff v).mp (by rw [hbi]; rfl)
    rcases Option.isSome_iff_exists.mp hlv_some with ⟨d, hd⟩
    refine ⟨d, ?_, hd⟩
    have hd_lt : d < S₀.bfsLevel.length := hS₀.invI2.level_lt_length hd
    have hveq : S₀.bfsRevInt[i]'hi_rev = v := by
      rw [List.getElem?_eq_getElem hi_rev] at hget; exact Option.some.inj hget
    have hblk := (hS₀.invI2.level_block_iff d hd_lt i hi_rev).mp (hveq ▸ hd)
    by_contra hgt
    have hlt_lx : lx < d := by omega
    have hst_d : S₀.bfsLevel[lx]'hlx_lt + 1 ≤ S₀.levelStart d := by
      obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      rw [hm, BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
      have hm_lt : m < S₀.bfsLevel.length := by omega
      rw [List.getElem?_eq_getElem hm_lt]; simp only [Option.getD_some]
      by_cases hlm : lx = m
      · subst hlm; omega
      · have := hS₀.invI2.bfsLevel_strictMono hlx_lt hm_lt (by omega); omega
    omega
  have hidx_of_level : ∀ v d, d ≤ lx → S₀.level v = some d →
      InPrefix S₀ (S₀.levelEnd lx + 1) v := by
    intro v d hdle hlv
    have hd_lt : d < S₀.bfsLevel.length := hS₀.invI2.level_lt_length hlv
    rcases Option.isSome_iff_exists.mp ((hS₀.bfsInt_isSome_iff v).mpr (by rw [hlv]; rfl)) with
      ⟨iv, hiv⟩
    have hget := (hS₀.bfsInt_iff_revInt v iv).mp hiv
    have hiv_lt : iv < S₀.bfsRevInt.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hveq : S₀.bfsRevInt[iv]'hiv_lt = v := by
      rw [List.getElem?_eq_getElem hiv_lt] at hget; exact Option.some.inj hget
    have hblk := (hS₀.invI2.level_block_iff d hd_lt iv hiv_lt).mp (hveq ▸ hlv)
    have hbl_le : S₀.bfsLevel[d]'hd_lt ≤ S₀.bfsLevel[lx]'hlx_lt := by
      by_cases hde : d = lx
      · subst hde; exact le_rfl
      · exact le_of_lt (hS₀.invI2.bfsLevel_strictMono hd_lt hlx_lt (by omega))
    exact ⟨iv, by omega, hget⟩
  have hnot_sub_of_pre : ∀ v, InPrefix S₀ (S₀.levelEnd lx + 1) v → ¬ InSubtree S₀ y v := by
    rintro v ⟨i, hi, hget⟩ hsub
    rcases hlevel_of_idx i v hi hget with ⟨d, hdle, hlv⟩
    rcases hsub.level_ge hS₀ hly with ⟨d', hlv', hge, _⟩
    rw [hlv] at hlv'; have := Option.some.inj hlv'; omega
  have hne_y_of_pre : ∀ v, InPrefix S₀ (S₀.levelEnd lx + 1) v → v ≠ y := fun v hv h ↦
    hnot_sub_of_pre v hv (h ▸ Relation.ReflTransGen.refl)
  have hlt_start_lvl : ∀ u iu, iu < S₀.levelStart lx → S₀.bfsRevInt[iu]? = some u →
      ∃ du < lx, S₀.level u = some du := by
    intro u iu hiu hu
    rcases hlevel_of_idx iu u (by omega) hu with ⟨du, hdle, hlu⟩
    refine ⟨du, ?_, hlu⟩
    by_contra hge
    have hde : du = lx := by omega
    subst du
    have hiu_rev : iu < S₀.bfsRevInt.length := by omega
    have hueq : S₀.bfsRevInt[iu]'hiu_rev = u := by
      rw [List.getElem?_eq_getElem hiu_rev] at hu; exact Option.some.inj hu
    have hblk := (hS₀.invI2.level_block_iff lx hlx_lt iu hiu_rev).mp (hueq ▸ hlu)
    omega
  have hpre_dist_lt : ∀ v, InPrefix S_cut (S₀.levelEnd lx + 1) v ↔
      ∃ d < lx + 1, dist G' r v = d := by
    intro v
    constructor
    · intro hv
      rcases hv with ⟨i, hi, hget⟩
      rcases hlevel_of_idx i v hi hget with ⟨d, hdle, hlv⟩
      exact ⟨d, by omega,
        dist_delEdge_eq_of_not_inSubtree (x := x) hS₀ d v (hnot_sub_of_pre v ⟨i, hi, hget⟩) hlv⟩
    · rintro ⟨d, hdlt, hdd⟩
      have hle : dist G r v ≤ d := (dist_le_delEdge G r x y v).trans (le_of_eq hdd)
      have hreachG : Relation.ReflTransGen G.Adj r v :=
        dist_ne_top_iff.mp fun htop ↦ by
          rw [htop] at hle; exact ENat.natCast_ne_top d (top_le_iff.mp hle)
      rcases Option.isSome_iff_exists.mp ((hS₀.reach_iff v).mpr hreachG) with ⟨dv, hdv⟩
      have hdv_le : dv ≤ d := by
        rw [(hS₀.level_eq_some_iff_dist v dv).mp hdv] at hle; exact Nat.cast_le.mp hle
      exact hidx_of_level v dv (by omega) hdv
  refine ⟨?_, hse⟩
  exact
    { lvl_ge := le_rfl
      start_le_cur := le_rfl
      cur_le_maxP := le_rfl
      maxP_le_end := by omega
      p_ge := le_rfl
      p_le_revLen := by change S₀.levelEnd lx + 1 ≤ S₀.bfsRevInt.length; omega
      revLen_eq := rfl
      addLevel_eq := rfl
      monitor_eq := rfl
      prefix_nodup := fun i j hi hj heq ↦ by
        change i < S₀.levelEnd lx + 1 at hi
        change j < S₀.levelEnd lx + 1 at hj
        have hi' : i < S₀.bfsRevInt.length := by omega
        have hj' : j < S₀.bfsRevInt.length := by omega
        rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at heq
        exact congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hS₀.bfsRevInt_nodup)
            (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) (Option.some.inj heq))
      prefix_sub_S0 := fun i v hi hget ↦ by
        rcases hlevel_of_idx i v hi hget with ⟨d, _, hd⟩; rw [hd]; rfl
      revInt_zero := hS₀.bfsRevInt_zero
      bfsInt_prefix := fun i v _ hget ↦ (hS₀.bfsInt_iff_revInt v i).mpr hget
      prefix_dist_lt := hpre_dist_lt
      prefix_cur_lvl := fun _ _ hlo hi _ ↦ by change _ < S₀.levelEnd lx + 1 at hi; omega
      level_prefix := fun v d hv ↦ by
        have hnot := hnot_sub_of_pre v hv
        constructor
        · intro hlv; exact dist_delEdge_eq_of_not_inSubtree (x := x) hS₀ d v hnot hlv
        · intro hdd
          rcases hv with ⟨i, hi, hget⟩
          rcases hlevel_of_idx i v hi hget with ⟨dv, _, hdv⟩
          have h1 := dist_delEdge_eq_of_not_inSubtree (x := x) hS₀ dv v hnot hdv
          rw [hdd] at h1; exact (Nat.cast_injective h1) ▸ hdv
      level_root := hS₀.invI1.level_root
      pred_root := by
        change (if r == y then none else S₀.pred r) = none
        have hry : r ≠ y := (InSubtree.ne_root_and_parent hS₀ hpy Relation.ReflTransGen.refl).1.symm
        simp [hry, hS₀.invI1.pred_root]
      pred_prefix_isSome := fun v hv hvne ↦ by
        have hvy := hne_y_of_pre v hv
        change (if v == y then none else S₀.pred v).isSome = true
        simp only [beq_iff_eq, hvy, ↓reduceIte]
        rcases hv with ⟨i, hi, hget⟩
        rcases hlevel_of_idx i v hi hget with ⟨d, _, hlv⟩
        exact hS₀.invI1.pred_isSome_of_ne_root (by rw [hlv]; rfl) hvne
      pred_prefix_spec := fun v p hv hpv ↦ by
        have hvy := hne_y_of_pre v hv
        change (if v == y then none else S₀.pred v) = some p at hpv
        simp only [beq_iff_eq, hvy, ↓reduceIte] at hpv
        rcases hS₀.invI1.pred_spec hpv with ⟨hGpv, d, hdp, hdv⟩
        rcases hv with ⟨i, hi, hget⟩
        rcases hlevel_of_idx i v hi hget with ⟨dv, hdv_le, hdv'⟩
        rw [hdv] at hdv'; have : d + 1 = dv := Option.some.inj hdv'
        exact ⟨delEdge_adj.mpr ⟨hGpv, fun ⟨_, h⟩ ↦ hvy h⟩, hidx_of_level p d (by omega) hdp,
          d, hdp, hdv⟩
      order_pres := fun i j u v iu0 iv0 _ _ hu hv _ _ _ hiu0 hiv0 hlt ↦ by
        have h1 := (hS₀.bfsInt_iff_revInt u i).mpr hu
        have h2 := (hS₀.bfsInt_iff_revInt v j).mpr hv
        rw [h1] at hiu0; rw [h2] at hiv0
        have := Option.some.inj hiu0; have := Option.some.inj hiv0; omega
      opt_parent_prefix := fun v p hv hpv ↦ by
        have hvy := hne_y_of_pre v hv
        change (if v == y then none else S₀.pred v) = some p at hpv
        simp only [beq_iff_eq, hvy, ↓reduceIte] at hpv
        rcases hS₀.invI1.pred_spec hpv with ⟨hGpv, d, hdp, hdv⟩
        rcases hv with ⟨i, hi, hget⟩
        rcases hlevel_of_idx i v hi hget with ⟨dv, hdv_le, hdv'⟩
        rw [hdv] at hdv'; have : d + 1 = dv := Option.some.inj hdv'
        refine ⟨delEdge_adj.mpr ⟨hGpv, fun ⟨_, h⟩ ↦ hvy h⟩, hidx_of_level p d (by omega) hdp,
          fun a ⟨ia, hia, ha_get⟩ ha_adj ↦ ?_⟩
        rcases hlevel_of_idx ia a hia ha_get with ⟨da, _, hda⟩
        exact hS₀.invI3.parent_min_bfsInt hpv (by rw [hda]; rfl) (delEdge_adj.mp ha_adj).1
      parent_mono_prefix := fun i j u v pu pv iu iv hij hj hu hv hpu hpv hiu hiv ↦ by
        change j < S₀.levelEnd lx + 1 at hj
        have huy := hne_y_of_pre u ⟨i, by omega, hu⟩
        have hvy := hne_y_of_pre v ⟨j, hj, hv⟩
        change (if u == y then none else S₀.pred u) = some pu at hpu
        change (if v == y then none else S₀.pred v) = some pv at hpv
        simp only [beq_iff_eq, huy, hvy, ↓reduceIte] at hpu hpv
        exact hS₀.invI3.parent_bfsInt_mono hij hu hv hpu hpv hiu hiv
      done_parents_complete := fun u iu v hiu hu hdv hopt ↦ by
        exfalso
        rcases hlt_start_lvl u iu hiu hu with ⟨du, hdu_lt, hlu⟩
        have hdu' : dist G' r u = du :=
          dist_delEdge_eq_of_not_inSubtree (x := x) hS₀ du u
            (hnot_sub_of_pre u ⟨iu, by omega, hu⟩) hlu
        have hle := dist_le_dist_add_one hopt.1 (r := r)
        rw [hdv, hdu'] at hle
        have : lx + 1 ≤ du + 1 := by exact_mod_cast hle
        omega
      bfsLevel_len_ge := by change lx + 1 - 1 ≤ S₀.bfsLevel.length; omega
      bfsLevel_nonempty := hS₀.invI2.bfsLevel_nonempty
      bfsLevel_zero := hS₀.invI2.bfsLevel_zero
      bfsLevel_strictMono := fun l₁ l₂ h₁ h₂ hlt _ ↦ hS₀.invI2.bfsLevel_strictMono h₁ h₂ hlt
      start_eq_levelStart := (levelStart_congr (bfs₁ := S_cut) (bfs₂ := S₀) rfl lx).symm
      level_block_prev := fun l hl _ i hi _ ↦ by
        change S₀.level (S₀.bfsRevInt[i]'hi) = some l ↔ S_cut.levelStart l ≤ i ∧ i ≤ S₀.bfsLevel[l]
        rw [levelStart_congr (bfs₁ := S_cut) (bfs₂ := S₀) rfl l]
        exact hS₀.invI2.level_block_iff l hl i hi
      level_block_cur_parent := fun i v hi hget ↦ by
        have hi_rev : i < S₀.bfsRevInt.length := by omega
        have hveq : S₀.bfsRevInt[i]'hi_rev = v := by
          rw [List.getElem?_eq_getElem hi_rev] at hget; exact Option.some.inj hget
        have hblk := hS₀.invI2.level_block_iff lx hlx_lt i hi_rev
        rw [hveq, ← hend_eq] at hblk
        simpa using hblk
      exclude_iff := fun v ↦ by
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro hsub hv; exact hnot_sub_of_pre v hv hsub
      unreachable_iff := fun v ↦ by
        change pre.unreachable v = true ↔
          pre.unreachable v = true ∧ ¬ InPrefix S₀ (S₀.levelEnd lx + 1) v
        exact ⟨fun hu ↦ ⟨hu, fun hv ↦
          hnot_sub_of_pre v hv ((hPre_all v).mp ((hPre.mon_or_unreach_iff v).mp (Or.inr hu)))⟩,
          And.left⟩
      unfin_pred := fun v _ ↦ by
        change (v = y → (if v == y then none else S₀.pred v) = none) ∧
          (v ≠ y → (if v == y then none else S₀.pred v) = S₀.pred v)
        exact ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
      unfin_level := fun _ _ ↦ rfl
      unfin_bfsInt := fun _ _ ↦ rfl
      succ_done := fun u iu hiu hu ↦ by
        rcases hlt_start_lvl u iu hiu hu with ⟨du, hdu_lt, hlu⟩
        have hux : u ≠ x := fun h ↦ by subst h; rw [hlx] at hlu; have := Option.some.inj hlu; omega
        have hsu : S_cut.succ u = S₀.succ u := by change (if u == x then _ else _) = _; simp [hux]
        refine ⟨hsu ▸ hS₀.succ_nodup u, fun w ↦ ?_, hsu ▸ hS₀.succ_sorted u⟩
        rw [hsu, hS₀.mem_succ_iff u w]
        constructor
        · intro hpw
          rcases (hS₀.invI1.pred_spec hpw).2 with ⟨d, h1, h2⟩
          rw [hlu] at h1; have : d = du := (Option.some.inj h1).symm
          have hwpre := hidx_of_level w (du + 1) (by omega) (this ▸ h2)
          have hwy := hne_y_of_pre w hwpre
          exact ⟨hwpre, by change (if w == y then none else S₀.pred w) = some u; simp [hwy, hpw]⟩
        · intro ⟨hwpre, hpw⟩
          have hwy := hne_y_of_pre w hwpre
          change (if w == y then none else S₀.pred w) = some u at hpw
          simpa [hwy] using hpw
      succ_untouched := fun u hnot ↦ by
        have hno_pre_child : ∀ w, S₀.pred w = some u → ¬ InPrefix S₀ (S₀.levelEnd lx + 1) w := by
          intro w hpw hwpre
          rcases hwpre with ⟨iw, hiw, hw_get⟩
          rcases hlevel_of_idx iw w hiw hw_get with ⟨dw, hdw_le, hlw⟩
          rcases (hS₀.invI1.pred_spec hpw).2 with ⟨du, hlu, hlw'⟩
          rw [hlw] at hlw'; have hdu_lt : du < lx := by have := Option.some.inj hlw'; omega
          rcases hidx_of_level u du (by omega) hlu with ⟨iu, hiu, hu_get⟩
          have hiu_lt : iu < S₀.levelStart lx := by
            by_contra hge
            have hiu_rev : iu < S₀.bfsRevInt.length := by omega
            have hueq : S₀.bfsRevInt[iu]'hiu_rev = u := by
              rw [List.getElem?_eq_getElem hiu_rev] at hu_get; exact Option.some.inj hu_get
            have hblk := (hS₀.invI2.level_block_iff lx hlx_lt iu hiu_rev).mpr
              ⟨by omega, by omega⟩
            rw [hueq, hlu] at hblk; have := Option.some.inj hblk; omega
          exact hnot ⟨iu, hiu_lt, hu_get⟩
        by_cases hux : u = x
        · subst u
          have hsu : S_cut.succ x = (S₀.succ x).erase y := by simp [S_cut]
          refine ⟨hsu ▸ (hS₀.succ_nodup x).erase y, fun w ↦ ?_,
            hsu ▸ isChain_erase (fun _ _ _ ⟨i1, i2, h1, h2, hlt1⟩ ⟨i2', i3, h2', h3, hlt2⟩ ↦ by
              rw [h2] at h2'; exact ⟨i1, i3, h1, h3, by have := Option.some.inj h2'; omega⟩)
              y (hS₀.succ_sorted x)⟩
          rw [hsu, (hS₀.succ_nodup x).mem_erase_iff, hS₀.mem_succ_iff x w]
          constructor
          · intro ⟨hwy, hpw⟩
            exact ⟨hno_pre_child w hpw, by
              change (if w == y then none else S₀.pred w) = some x; simp [hwy, hpw]⟩
          · intro ⟨_, hpw⟩
            change (if w == y then none else S₀.pred w) = some x at hpw
            by_cases hwy : w = y
            · simp [hwy] at hpw
            · simp only [beq_iff_eq, hwy, ↓reduceIte] at hpw; exact ⟨hwy, hpw⟩
        · have hsu : S_cut.succ u = S₀.succ u := by
            change (if u == x then _ else _) = _; simp [hux]
          refine ⟨hsu ▸ hS₀.succ_nodup u, fun w ↦ ?_, hsu ▸ hS₀.succ_sorted u⟩
          rw [hsu, hS₀.mem_succ_iff u w]
          constructor
          · intro hpw
            have hwy : w ≠ y := fun h ↦ hux (Option.some.inj ((h ▸ hpw).symm.trans hpy))
            exact ⟨hno_pre_child w hpw, by
              change (if w == y then none else S₀.pred w) = some u; simp [hwy, hpw]⟩
          · intro ⟨_, hpw⟩
            change (if w == y then none else S₀.pred w) = some u at hpw
            by_cases hwy : w = y
            · simp [hwy] at hpw
            · simp only [beq_iff_eq, hwy, ↓reduceIte] at hpw; exact hpw
      work_pre_eq := ⟨rfl, rfl, rfl, hPre.stage23_zero.2.2⟩
      emitted_le := by
        change pre.work.sweepEmitted ≤ _
        rw [hPre.stage23_zero.2.1]; exact Nat.zero_le _ }

/-- **Algorithm 2 full specification** (`alg:dec-bfs-remove-edge`, `main.tex` lines 547–645):
starting from any valid BFS state `S` on `G` rooted at `r` and post-deletion adjacency lists `A`
for `delEdge G x y`, `decBFS A S` produces a valid BFS state for `delEdge G x y` rooted at `r`
together with exact subtree-localized pre-scan accounting and linear worst-case step bounds. -/
theorem decBFS_spec [Fintype V] [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    let res := decBFS A S
    ValidBFSState (delEdge G x y) r res.1 ∧
    res.1.bfsRevInt.length ≤ S.bfsRevInt.length ∧
    res.2.preScanVertices.Nodup ∧
    (∀ q ∈ res.2.preScanVertices, InSubtree S y q) ∧
    (S.pred y = some x → ∀ q, q ∈ res.2.preScanVertices ↔ InSubtree S y q) ∧
    res.2.preScanVisited = res.2.preScanVertices.length ∧
    res.2.preScanEdges = (res.2.preScanVertices.map fun q ↦ (A.adjPred q).length).sum ∧
    res.2.sweepParentsVisited ≤ res.1.bfsRevInt.length ∧
    res.2.sweepEmitted ≤ res.1.bfsRevInt.length ∧
    res.2.cleanupRemoved ≤ S.bfsRevInt.length := by
  dsimp only
  cases hlx : S.level x with
  | none =>
    rw [decBFS_of_level_x_none A hlx]
    have hpy_ne : S.pred y ≠ some x := fun hpy ↦ by
      rcases (hS.invI1.pred_spec hpy).2 with ⟨_, h1, _⟩; rw [hlx] at h1; cases h1
    exact ⟨hS.delEdge_noop hpy_ne, le_rfl, List.nodup_nil,
      (fun _ h ↦ by simp at h), (fun hpy ↦ (hpy_ne hpy).elim),
      rfl, rfl, by simp, by simp, by simp⟩
  | some lx =>
    cases hly : S.level y with
    | none =>
      rw [decBFS_of_level_y_none A hly]
      have hpy_ne : S.pred y ≠ some x := fun hpy ↦ by
        rcases (hS.invI1.pred_spec hpy).2 with ⟨_, _, h2⟩; rw [hly] at h2; cases h2
      exact ⟨hS.delEdge_noop hpy_ne, le_rfl, List.nodup_nil,
        (fun _ h ↦ by simp at h), (fun hpy ↦ (hpy_ne hpy).elim),
        rfl, rfl, by simp, by simp, by simp⟩
    | some ly =>
      by_cases hpy : S.pred y = some x
      · rw [decBFS_of_tree_edge A hlx hly hpy]
        dsimp only
        rcases decPreScanLoop_spec (A := A) hS hpy hlx with ⟨hPre, hPre_all⟩
        rcases decBFS_init_sweepInv (A := A) hS hlx hpy with ⟨hI0, hse0⟩
        have hlen_le_card : S.bfsRevInt.length ≤ Fintype.card V := by
          have := List.toFinset_card_of_nodup hS.bfsRevInt_nodup
          have := Finset.card_le_univ S.bfsRevInt.toFinset
          omega
        have hPost := decBFSLoop_valid hS hpy hPre hPre_all (Fintype.card V + 1) (lx + 1)
          (S.levelStart lx) (S.levelEnd lx) _ hI0 hse0 rfl
          (by change (decPreScanLoop _ _ _ _ _ _).work.sweepParentsVisited ≤ _
              rw [hPre.stage23_zero.1]; exact Nat.zero_le _)
          (by omega)
        rcases decFinalize_valid hS hPre hPost with
          ⟨hval, hlen, hpv, hpe, hps, hsp, hse, hcl⟩
        exact ⟨hval, hlen, hps ▸ hPre.visited_nodup, fun q hq ↦ (hPre_all q).mp (hps ▸ hq),
          fun _ q ↦ by rw [hps]; exact hPre_all q,
          hpv.trans (hPre.visited_len.trans (congrArg List.length hps.symm)),
          hpe.trans (hPre.edges_eq.trans (by rw [hps])), hsp, hse, hcl⟩
      · rw [decBFS_of_pred_ne A hpy]
        exact ⟨hS.delEdge_noop hpy, le_rfl, List.nodup_nil,
          (fun _ h ↦ by simp at h), (fun h ↦ (hpy h).elim),
          rfl, rfl, by simp, by simp, by simp⟩

/-- **Algorithm 2 correctness** (`main.tex` Algorithm 2, lines 547–645):
`decBFS` preserves `ValidBFSState` (Invariants I1, I2, I3, exact distances, and `succ` consistency)
after deleting edge `(x, y)`. -/
theorem decBFS_valid [Fintype V] [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    ValidBFSState (delEdge G x y) r (decBFS A S).1 :=
  (decBFS_spec A hS).1

/-- **Algorithm 2 BFST preservation**: the tree produced by `decBFS` is a valid BFST of
`delEdge G x y` rooted at `r`. -/
theorem decBFS_isBFSTree [Fintype V] [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    IsBFSTree (delEdge G x y) (decBFS A S).1.treeDigraph r :=
  (decBFS_valid A hS).isBFSTree

/-- **Algorithm 2 BFS-ordering preservation**: the vertex sequence `bfsRevInt` produced by `decBFS`
is a valid Corneil–Krueger BFS ordering (`main.tex` §1, lines 125–133) of `delEdge G x y`. -/
theorem decBFS_isBFSOrdering [Fintype V] [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    IsBFSOrdering (delEdge G x y) (decBFS A S).1.bfsRevInt :=
  (decBFS_valid A hS).isBFSOrdering

/-- **Algorithm 2 exact shortest-path distances**: `level v = some d` iff
`dist (delEdge G x y) r v = d`. -/
theorem decBFS_level_eq_dist [Fintype V] [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S)
    (v : V) (d : ℕ) :
    (decBFS A S).1.level v = some d ↔ dist (delEdge G x y) r v = d :=
  (decBFS_valid A hS).level_eq_some_iff_dist v d

/-- **Algorithm 2 subtree localization of Stage 1 pre-scan**: every vertex whose incoming adjacency
list `adjPred q` is scanned by `decBFS` lies in the pre-deletion BFST subtree `InSubtree S y`, and
each such vertex is scanned at most once. -/
theorem decBFS_prescan_in_subtree [Fintype V] [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    (decBFS A S).2.preScanVertices.Nodup ∧
    (∀ q ∈ (decBFS A S).2.preScanVertices, InSubtree S y q) ∧
    (decBFS A S).2.preScanEdges =
      ((decBFS A S).2.preScanVertices.map fun q ↦ (A.adjPred q).length).sum := by
  rcases decBFS_spec A hS with ⟨_, _, hnd, hsub, _, _, hed, _, _, _⟩
  exact ⟨hnd, hsub, hed⟩

/-- **Algorithm 2 work bound**: Stage 1 scans incoming edges exclusively over the detached subtree
`InSubtree S y`, and the total step count of `decBFS` satisfies both the subtree-localized bound
`4 * |V_T| + ∑ q ∈ preScanVertices, deg⁻(q)` and the worst-case linear bound
`4 * |V| + ∑ v : V, deg⁻(v)` (`O(n + m)`). -/
theorem decBFS_work_bound [Fintype V] [DecidableEq V] {G : Digraph V} {r x y : V}
    (A : AdjLists (delEdge G x y)) {S : BFSState V} (hS : ValidBFSState G r S) :
    (decBFS A S).2.totalSteps ≤
      4 * S.bfsRevInt.length +
        ((decBFS A S).2.preScanVertices.map fun q ↦ (A.adjPred q).length).sum ∧
    (decBFS A S).2.totalSteps ≤
      4 * Fintype.card V + ∑ v : V, (A.adjPred v).length := by
  rcases decBFS_spec A hS with ⟨_, hlen, hnd, hsub, _, hpv, hed, hsp, hse, hcl⟩
  have hpre_le_S : (decBFS A S).2.preScanVertices.length ≤ S.bfsRevInt.length := by
    classical
    have hcard_pre := List.toFinset_card_of_nodup hnd
    have hcard_S := List.toFinset_card_of_nodup hS.bfsRevInt_nodup
    have hsub_fin : (decBFS A S).2.preScanVertices.toFinset ⊆ S.bfsRevInt.toFinset := by
      intro q hq
      rw [List.mem_toFinset] at hq ⊢
      have hq_sub := hsub q hq
      by_cases hqy : q = y
      · subst hqy
        -- `preScanVertices` is only nonempty when `S.level y = some _`.
        by_cases hly : (S.level q).isSome
        · exact (hS.mem_bfsRevInt_iff q).mpr ((hS.reach_iff q).mp hly)
        · exfalso
          -- If `S.level y = none`, `decBFS` returns `DecWork.zero` (`preScanVertices = []`).
          have hly_n : S.level q = none := Option.not_isSome_iff_eq_none.mp hly
          rw [decBFS_of_level_y_none A hly_n] at hq
          simp at hq
      · rcases Relation.ReflTransGen.cases_tail hq_sub with rfl | ⟨a, _, hab⟩
        · exact (hqy rfl).elim
        · have hp := (BFSState.treeDigraph_adj S a q).mp hab
          rcases (hS.invI1.pred_spec hp).2 with ⟨_, _, hlq⟩
          exact (hS.mem_bfsRevInt_iff q).mpr ((hS.reach_iff q).mp (by rw [hlq]; rfl))
    have := Finset.card_le_card hsub_fin
    omega
  have hS_le_card : S.bfsRevInt.length ≤ Fintype.card V := by
    have := List.toFinset_card_of_nodup hS.bfsRevInt_nodup
    have := Finset.card_le_univ S.bfsRevInt.toFinset
    omega
  have hsum_le : ((decBFS A S).2.preScanVertices.map fun q ↦ (A.adjPred q).length).sum ≤
      ∑ v : V, (A.adjPred v).length := by
    classical
    rw [← List.sum_toFinset _ hnd]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  refine ⟨?_, ?_⟩
  · rw [DecWork.totalSteps_eq]; omega
  · rw [DecWork.totalSteps_eq]; omega

end DecMain

end

end Papers.arxiv_2604_12370
