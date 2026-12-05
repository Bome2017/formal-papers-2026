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

public import Papers.arxiv_2604_12370.DecrementalParent
public import Papers.arxiv_2604_12370.IncrementalLoop

/-!
# Decremental BFS Outer Loop and Stage 3 Cleanup (Algorithm 2)

This file completes the full end-to-end correctness and work-accounting proof of **Algorithm 2**
(`alg:dec-bfs-remove-edge`, `main.tex` lines 547–645):
- Stage 2 initialization (`decBFS_init_sweepInv`),
- Stage 2 outer level-by-level loop (`decBFSLoop_valid`),
- Stage 3 backward cleanup (`decFinalize_valid`),
- Top-level headline theorems for `decBFS`.

## Main results

* `Papers.arxiv_2604_12370.decBFS_valid`: `decBFS` preserves `ValidBFSState` (Invariants I1, I2,
  I3, exact shortest-path distances, and `succ` consistency) after deleting `(x, y)`.
* `Papers.arxiv_2604_12370.decBFS_isBFSTree`: `decBFS` maintains a valid BFST of `delEdge G x y`.
* `Papers.arxiv_2604_12370.decBFS_isBFSOrdering`: `decBFS` maintains a valid BFS ordering of
  `delEdge G x y`.
* `Papers.arxiv_2604_12370.decBFS_level_eq_dist`: exact distance preservation
  `(decBFS A S).1.level v = some d ↔ dist (delEdge G x y) r v = d`.
* `Papers.arxiv_2604_12370.decBFS_prescan_in_subtree`: every vertex whose incoming adjacency list
  is scanned during Stage 1 lies in the pre-deletion detached subtree `InSubtree S y`, and is
  scanned at most once.
* `Papers.arxiv_2604_12370.decBFS_work_bound`: exact localized pre-scan edge count and `O(n + m)`
  worst-case step bound for Algorithm 2.
-/

namespace Papers.arxiv_2604_12370

public section

section DecLoop

universe u
variable {V : Type u}

/-- Deleting an edge can only shrink reachability: reachability in `delEdge G x y` implies
reachability in `G`. -/
private theorem reach_of_delEdge {G : Digraph V} {x y r v : V}
    (h : Relation.ReflTransGen (delEdge G x y).Adj r v) :
    Relation.ReflTransGen G.Adj r v := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih => exact ih.tail (delEdge_adj.mp hab).1

/-- After completing all parents at level `lvl` (`curIdx = end₀ + 1`), `InPrefix st1.bfs st1.p`
contains precisely the vertices at `delEdge G x y`-distance `≤ lvl`. -/
private theorem decInPrefix_iff_dist_le {G : Digraph V} {r x y : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {lx lvl start₀ end₀ : ℕ} {st1 : DecLoopState V}
    (hI1 : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ (end₀ + 1) (end₀ + 1) st1) (v : V) :
    InPrefix st1.bfs st1.p v ↔ ∃ d ≤ lvl, dist (delEdge G x y) r v = d := by
  let G' := delEdge G x y
  constructor
  · rintro ⟨i, hi, hget⟩
    by_cases hi_end : i < end₀ + 1
    · rcases (hI1.prefix_dist_lt v).mp ⟨i, hi_end, hget⟩ with ⟨d, hd, hdd⟩
      exact ⟨d, by omega, hdd⟩
    · exact ⟨lvl, le_rfl, (hI1.prefix_cur_lvl i v (by omega) hi hget).1⟩
  · rintro ⟨d, hdle, hdd⟩
    by_cases hdlt : d < lvl
    · exact ((hI1.prefix_dist_lt v).mpr ⟨d, hdlt, hdd⟩).mono hI1.p_ge
    · have hdeq : d = lvl := by omega
      subst d
      have := hI1.lvl_ge
      rcases exists_pred_of_dist_eq_succ
        (show dist G' r v = (((lvl - 1) + 1 : ℕ) : ℕ∞) by
          simpa [show lvl - 1 + 1 = lvl by omega] using hdd) with ⟨u₀, hu₀_adj, hu₀_dist⟩
      have hu₀_pre : InPrefix st1.bfs (end₀ + 1) u₀ :=
        (hI1.prefix_dist_lt u₀).mpr ⟨lvl - 1, by omega, hu₀_dist⟩
      have hex : ∃ j < end₀ + 1, ∃ u, st1.bfs.bfsRevInt[j]? = some u ∧ G'.Adj u v := by
        rcases hu₀_pre with ⟨j, hj, hget⟩; exact ⟨j, hj, u₀, hget, hu₀_adj⟩
      classical
      let jmin := Nat.find hex
      rcases Nat.find_spec hex with ⟨hj_lt, u, hu_get, hu_adj⟩
      have hu_opt : IsOptParent G' st1.bfs (end₀ + 1) u v := by
        refine ⟨hu_adj, ⟨jmin, hj_lt, hu_get⟩, fun a ⟨ja, hja, ha_get⟩ ha_adj ↦ ?_⟩
        exact ⟨jmin, ja, hI1.bfsInt_prefix jmin u (by have := hI1.p_ge; omega) hu_get,
          hI1.bfsInt_prefix ja a (by have := hI1.p_ge; omega) ha_get,
          Nat.find_min' hex ⟨hja, a, ha_get, ha_adj⟩⟩
      exact hI1.done_parents_complete u jmin v hj_lt hu_get hdd hu_opt

/-- Intermediate distance existence: if `dist G r v = d` and `k ≤ d`, some vertex has
distance `k`. -/
private theorem exists_dist_eq_of_le' {G : Digraph V} {r v : V} {d : ℕ}
    (hd : dist G r v = d) : ∀ k ≤ d, ∃ w, dist G r w = k := by
  induction d generalizing v with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst k
    exact ⟨v, hd⟩
  | succ m ih =>
    intro k hk
    by_cases hkm : k = m + 1
    · subst hkm; exact ⟨v, hd⟩
    · rcases exists_pred_of_dist_eq_succ hd with ⟨u, _, hu⟩
      exact ih hu k (by omega)

/-- Specification of the updated level-end array `bl1` at the end of level `lvl` in `decBFSLoop`. -/
private theorem decBl1_spec {G : Digraph V} {r x y : V} {S₀ : BFSState V} {pre : DecPreScanState V}
    {lx lvl start₀ end₀ : ℕ} {st1 : DecLoopState V}
    (hI1 : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ (end₀ + 1) (end₀ + 1) st1) :
    let bl1 :=
      if lvl - 1 == st1.bfs.bfsLevel.length then
        st1.bfs.bfsLevel ++ [end₀]
      else
        st1.bfs.bfsLevel.set (lvl - 1) end₀
    lvl ≤ bl1.length ∧
    bl1[lvl - 1]? = some end₀ ∧
    (∀ l < lvl - 1, bl1[l]? = st1.bfs.bfsLevel[l]?) := by
  dsimp only
  have hge := hI1.bfsLevel_len_ge
  have hlvl := hI1.lvl_ge
  split_ifs with heq
  · have hlen : lvl - 1 = st1.bfs.bfsLevel.length := beq_iff_eq.mp heq
    refine ⟨by simp; omega, by simp [hlen], fun l hl ↦ List.getElem?_append_left (by omega)⟩
  · have hne : lvl - 1 ≠ st1.bfs.bfsLevel.length := fun h ↦ heq (beq_iff_eq.mpr h)
    have hlt : lvl - 1 < st1.bfs.bfsLevel.length := by omega
    refine ⟨by simp; omega, by simp [hlt], fun l hl ↦ List.getElem?_set_ne (by omega)⟩

/-- Strict monotonicity of `bl1` on `0 .. lvl - 1`. -/
private theorem decBl1_strictMono {G : Digraph V} {r x y : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {lx lvl start₀ end₀ : ℕ} {st1 : DecLoopState V}
    (hI1 : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ (end₀ + 1) (end₀ + 1) st1)
    (hse : start₀ ≤ end₀) {bl1 : List ℕ}
    (hbl_last : bl1[lvl - 1]? = some end₀)
    (hbl_prev : ∀ l < lvl - 1, bl1[l]? = st1.bfs.bfsLevel[l]?) :
    ∀ l₁ l₂ (h₁ : l₁ < bl1.length) (h₂ : l₂ < bl1.length), l₁ < l₂ → l₂ < lvl →
      bl1[l₁] < bl1[l₂] := by
  intro l₁ l₂ h₁ h₂ hlt hl₂
  have hge := hI1.bfsLevel_len_ge
  have hget_prev : ∀ l (hl : l < bl1.length) (hll : l < lvl - 1),
      bl1[l] = st1.bfs.bfsLevel[l]'(by omega) := fun l hl hll ↦ by
    have h := hbl_prev l hll
    rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  by_cases h2lt : l₂ < lvl - 1
  · rw [hget_prev l₁ h₁ (by omega), hget_prev l₂ h₂ h2lt]
    exact hI1.bfsLevel_strictMono l₁ l₂ (by omega) (by omega) hlt h2lt
  · have hl2e : l₂ = lvl - 1 := by omega
    subst hl2e
    have hget_end : bl1[lvl - 1]'h₂ = end₀ := by
      have h := hbl_last; rw [List.getElem?_eq_getElem h₂] at h; exact Option.some.inj h
    rw [hget_prev l₁ h₁ (by omega), hget_end]
    have hlm2_lt : lvl - 2 < st1.bfs.bfsLevel.length := by omega
    have hstart_eq : start₀ = st1.bfs.bfsLevel[lvl - 2]'hlm2_lt + 1 := by
      have hs := hI1.start_eq_levelStart
      obtain ⟨m, hm⟩ : ∃ m, lvl - 1 = m + 1 := ⟨lvl - 2, by omega⟩
      rw [hm, BFSState.levelStart_succ, List.getD_eq_getElem?_getD] at hs
      have hme : m = lvl - 2 := by omega
      subst hme
      rw [List.getElem?_eq_getElem hlm2_lt] at hs
      simpa using hs
    have hle_m2 : st1.bfs.bfsLevel[l₁]'(by omega) ≤ st1.bfs.bfsLevel[lvl - 2]'hlm2_lt := by
      by_cases h1e : l₁ = lvl - 2
      · subst h1e; exact le_rfl
      · exact le_of_lt (hI1.bfsLevel_strictMono l₁ (lvl -
        2) (by omega) hlm2_lt (by omega) (by omega))
    omega

/-- Advancing `DecSweepInv` from completed level `lvl` (`curIdx = end₀ + 1`) to the start of level
`lvl + 1` (`start₀' = end₀ + 1`, `end₀' = st1.p - 1`). -/
private theorem decBFSLoop_step_next {G : Digraph V} {r x y : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {lx lvl start₀ end₀ : ℕ} {st1 : DecLoopState V} {bl1 : List ℕ}
    (hI1 : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ (end₀ + 1) (end₀ + 1) st1)
    (hse : start₀ ≤ end₀) (hp_gt : end₀ + 1 < st1.p)
    (hbl_len : lvl ≤ bl1.length) (hbl_last : bl1[lvl - 1]? = some end₀)
    (hbl_prev : ∀ l < lvl - 1, bl1[l]? = st1.bfs.bfsLevel[l]?) :
    DecSweepInv G r x y S₀ pre lx (lvl + 1) (end₀ + 1) (st1.p - 1) (end₀ + 1) (end₀ + 1)
      { st1 with bfs := { st1.bfs with bfsLevel := bl1 } } := by
  let bfs1 : BFSState V := { st1.bfs with bfsLevel := bl1 }
  have hp_eq : st1.p - 1 + 1 = st1.p := by omega
  have hlvl := hI1.lvl_ge
  have hge := hI1.bfsLevel_len_ge
  have hget_prev : ∀ l (hl : l < bl1.length) (hll : l < lvl - 1),
      bl1[l] = st1.bfs.bfsLevel[l]'(by omega) := fun l hl hll ↦ by
    have h := hbl_prev l hll
    rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hget_last : bl1[lvl - 1]'(by omega) = end₀ := by
    have h := hbl_last; rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  have hlevelStart_prev : ∀ l < lvl, bfs1.levelStart l = st1.bfs.levelStart l := by
    intro l hl
    cases l with
    | zero => simp [BFSState.levelStart_zero]
    | succ m =>
      simp only [BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
      have := hbl_prev m (by omega)
      simp only [bfs1, this]
  have hlevelStart_lvl : bfs1.levelStart lvl = end₀ + 1 := by
    obtain ⟨m, hm⟩ : ∃ m, lvl = m + 1 := ⟨lvl - 1, by omega⟩
    rw [hm, BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
    have hme : m = lvl - 1 := by omega
    subst hme
    change (bl1[lvl - 1]?).getD 0 + 1 = end₀ + 1
    rw [hbl_last]; rfl
  have hbl_mono := decBl1_strictMono hI1 hse hbl_last hbl_prev
  exact
    { lvl_ge := by omega
      start_le_cur := le_rfl
      cur_le_maxP := le_rfl
      maxP_le_end := by omega
      p_ge := by change st1.p - 1 + 1 ≤ st1.p; omega
      p_le_revLen := hI1.p_le_revLen
      revLen_eq := hI1.revLen_eq
      addLevel_eq := hI1.addLevel_eq
      monitor_eq := hI1.monitor_eq
      prefix_nodup := hI1.prefix_nodup
      prefix_sub_S0 := hI1.prefix_sub_S0
      revInt_zero := hI1.revInt_zero
      bfsInt_prefix := hI1.bfsInt_prefix
      prefix_dist_lt := fun v ↦ by
        change InPrefix st1.bfs (st1.p - 1 + 1) v ↔ _
        rw [hp_eq, decInPrefix_iff_dist_le hI1 v]
        constructor
        · rintro ⟨d, hd, hdd⟩; exact ⟨d, by omega, hdd⟩
        · rintro ⟨d, hd, hdd⟩; exact ⟨d, by omega, hdd⟩
      prefix_cur_lvl := fun i _ hlo hi _ ↦ by dsimp only at hlo hi; omega
      level_prefix := hI1.level_prefix
      level_root := hI1.level_root
      pred_root := hI1.pred_root
      pred_prefix_isSome := hI1.pred_prefix_isSome
      pred_prefix_spec := fun v p hv hpv ↦ by
        rcases hI1.pred_prefix_spec v p hv hpv with ⟨hadj, hppre, d, hdp, hdv⟩
        exact ⟨hadj, hppre.mono (by have := hI1.p_ge; omega), d, hdp, hdv⟩
      order_pres := hI1.order_pres
      opt_parent_prefix := fun v p hv hpv ↦ by
        rcases hI1.opt_parent_prefix v p hv hpv with ⟨hadj, hppre, hmin⟩
        refine ⟨hadj, hppre.mono (by have := hI1.p_ge; omega), fun a ⟨ia, hia, ha_get⟩ ha_adj ↦ ?_⟩
        by_cases hia_end : ia < end₀ + 1
        · exact hmin a ⟨ia, hia_end, ha_get⟩ ha_adj
        · rcases hppre with ⟨ip, hip, hp_get⟩
          exact ⟨ip, ia, hI1.bfsInt_prefix ip p (by have := hI1.p_ge; omega) hp_get,
            hI1.bfsInt_prefix ia a (by omega) ha_get, by omega⟩
      parent_mono_prefix := hI1.parent_mono_prefix
      done_parents_complete := fun u iu v hiu hu hdv hopt ↦ by
        exfalso
        rcases (hI1.prefix_dist_lt u).mp ⟨iu, hiu, hu⟩ with ⟨du, hdu_lt, hdu⟩
        have hle := dist_le_dist_add_one hopt.1 (r := r)
        rw [hdv, hdu] at hle
        have : lvl + 1 ≤ du + 1 := by exact_mod_cast hle
        omega
      bfsLevel_len_ge := by change lvl + 1 - 1 ≤ bl1.length; omega
      bfsLevel_nonempty := by change 0 < bl1.length; omega
      bfsLevel_zero := by
        change bl1[0]? = some 0
        by_cases h0 : 0 < lvl - 1
        · rw [hbl_prev 0 h0]; exact hI1.bfsLevel_zero
        · have hl1 : lvl = 1 := by omega
          have hst0 : start₀ = 0 := by
            rw [hI1.start_eq_levelStart, hl1]; simp [BFSState.levelStart_zero]
          have hrev0 : st1.bfs.bfsRevInt[0]? = some r := hI1.revInt_zero
          have hend0 : end₀ = 0 := by
            by_contra hne
            have h1_lt : 1 < end₀ + 1 := by omega
            have h1_rev : 1 < st1.bfs.bfsRevInt.length := by
              have := hI1.p_ge; have := hI1.p_le_revLen; omega
            have hget1 := List.getElem?_eq_getElem h1_rev
            have hlv1 := (hI1.level_block_cur_parent 1 _ h1_lt hget1).mpr ⟨by omega, by omega⟩
            rw [hl1] at hlv1
            have hne_r : st1.bfs.bfsRevInt[1]'h1_rev ≠ r := fun h ↦ by
              have := hI1.prefix_nodup 0 1 (by have := hI1.p_ge; omega)
                (by have := hI1.p_ge; omega) (hrev0.trans (h ▸ hget1).symm)
              omega
            have hps := hI1.pred_prefix_isSome _ ⟨1, by have := hI1.p_ge; omega, hget1⟩ hne_r
            rcases Option.isSome_iff_exists.mp hps with ⟨p, hp⟩
            rcases (hI1.pred_prefix_spec _ p ⟨1, by have := hI1.p_ge; omega, hget1⟩ hp).2.2 with
              ⟨d, _, h2⟩
            rw [hlv1] at h2; have := Option.some.inj h2; omega
          rw [hl1] at hbl_last
          simpa [hend0] using hbl_last
      bfsLevel_strictMono := fun l₁ l₂ h₁ h₂ hlt hl₂ ↦ hbl_mono l₁ l₂ h₁ h₂ hlt (by omega)
      start_eq_levelStart := by change end₀ + 1 = bfs1.levelStart lvl; exact hlevelStart_lvl.symm
      level_block_prev := fun l hl hlt i hi hi_end ↦ by
        change l < bl1.length at hl; change i < st1.bfs.bfsRevInt.length at hi
        change st1.bfs.level st1.bfs.bfsRevInt[i] = some l ↔ bfs1.levelStart l ≤ i ∧ i ≤ bl1[l]
        have hlt' : l < lvl := by omega
        rw [hlevelStart_prev l hlt']
        by_cases hll : l < lvl - 1
        · rw [hget_prev l hl hll]
          by_cases hi_e : i < end₀ + 1
          · exact hI1.level_block_prev l (by omega) hll i hi hi_e
          · have hlv_i : st1.bfs.level st1.bfs.bfsRevInt[i] = some lvl :=
              (hI1.prefix_cur_lvl i _ (by omega) (by omega) (List.getElem?_eq_getElem hi)).2.1
            have hle_end : st1.bfs.bfsLevel[l]'(by omega) ≤ end₀ := by
              have hbl_lt := hbl_mono l (lvl - 1) hl (by omega) hll (by omega)
              rw [hget_prev l hl hll, hget_last] at hbl_lt; omega
            constructor
            · intro h; rw [hlv_i] at h; have := Option.some.inj h; omega
            · intro h; omega
        · have hle : l = lvl - 1 := by omega
          subst hle
          rw [← hI1.start_eq_levelStart, hget_last]
          by_cases hi_e : i < end₀ + 1
          · exact hI1.level_block_cur_parent i _ hi_e (List.getElem?_eq_getElem hi)
          · have hlv_i : st1.bfs.level st1.bfs.bfsRevInt[i] = some lvl :=
              (hI1.prefix_cur_lvl i _ (by omega) (by omega) (List.getElem?_eq_getElem hi)).2.1
            constructor
            · intro h; rw [hlv_i] at h; have := Option.some.inj h; omega
            · intro h; omega
      level_block_cur_parent := fun i v hi hget ↦ by
        change st1.bfs.level v = some lvl ↔ end₀ + 1 ≤ i ∧ i ≤ st1.p - 1
        constructor
        · intro hlv
          have hd := (hI1.level_prefix v lvl ⟨i, by omega, hget⟩).mp hlv
          have hge_i := hI1.idx_ge_of_dist_lvl hget hd
          omega
        · intro ⟨hlo, hhi⟩
          exact (hI1.prefix_cur_lvl i v hlo (by omega) hget).2.1
      exclude_iff := hI1.exclude_iff
      unreachable_iff := hI1.unreachable_iff
      unfin_pred := hI1.unfin_pred
      unfin_level := hI1.unfin_level
      unfin_bfsInt := hI1.unfin_bfsInt
      succ_done := hI1.succ_done
      succ_untouched := hI1.succ_untouched
      work_pre_eq := hI1.work_pre_eq
      emitted_le := hI1.emitted_le }

/-- Unified post-condition right after Stage 2 (`decBFSLoop`) and computing `blFinal` in
`decFinalize`, immediately before Stage 3 backward cleanup. -/
structure DecStage2Post (G : Digraph V) (r x y : V) (S₀ : BFSState V)
    (pre : DecPreScanState V) (st2 : DecLoopState V) (blFinal : List ℕ) : Prop where
  p_pos : 0 < st2.p
  p_le_revLen : st2.p ≤ st2.bfs.bfsRevInt.length
  revLen_eq : st2.bfs.bfsRevInt.length = S₀.bfsRevInt.length
  p_add_unreach : st2.p + (pre.unreachord.filter st2.unreachable).length = st2.bfs.bfsRevInt.length
  reach_iff_pre : ∀ v, InPrefix st2.bfs st2.p v ↔ Relation.ReflTransGen (delEdge G x y).Adj r v
  unreach_iff : ∀ v, st2.unreachable v = true ↔ (S₀.level v).isSome ∧ ¬ InPrefix st2.bfs st2.p v
  unreach_sub_pre : ∀ v, st2.unreachable v = true → pre.unreachable v = true
  prefix_nodup : ∀ i j, i < st2.p → j < st2.p →
    st2.bfs.bfsRevInt[i]? = st2.bfs.bfsRevInt[j]? → i = j
  revInt_zero : st2.bfs.bfsRevInt[0]? = some r
  bfsInt_prefix : ∀ i v, i < st2.p → st2.bfs.bfsRevInt[i]? = some v → st2.bfs.bfsInt v = some i
  level_prefix : ∀ v d, InPrefix st2.bfs st2.p v →
    (st2.bfs.level v = some d ↔ dist (delEdge G x y) r v = d)
  level_root : st2.bfs.level r = some 0
  pred_root : st2.bfs.pred r = none
  pred_prefix_isSome : ∀ v, InPrefix st2.bfs st2.p v → v ≠ r → (st2.bfs.pred v).isSome
  pred_prefix_spec : ∀ v p, InPrefix st2.bfs st2.p v → st2.bfs.pred v = some p →
    (delEdge G x y).Adj p v ∧ InPrefix st2.bfs st2.p p ∧
    ∃ d, st2.bfs.level p = some d ∧ st2.bfs.level v = some (d + 1)
  opt_parent_prefix : ∀ v p, InPrefix st2.bfs st2.p v → st2.bfs.pred v = some p →
    IsOptParent (delEdge G x y) st2.bfs st2.p p v
  parent_mono_prefix : ∀ i j u v pu pv iu iv, i < j → j < st2.p →
    st2.bfs.bfsRevInt[i]? = some u → st2.bfs.bfsRevInt[j]? = some v →
    st2.bfs.pred u = some pu → st2.bfs.pred v = some pv →
    st2.bfs.bfsInt pu = some iu → st2.bfs.bfsInt pv = some iv → iu ≤ iv
  unfin_pred : ∀ v, ¬ InPrefix st2.bfs st2.p v →
    (v = y → st2.bfs.pred v = none) ∧ (v ≠ y → st2.bfs.pred v = S₀.pred v)
  unfin_level : ∀ v, ¬ InPrefix st2.bfs st2.p v → st2.bfs.level v = S₀.level v
  unfin_bfsInt : ∀ v, ¬ InPrefix st2.bfs st2.p v → st2.bfs.bfsInt v = S₀.bfsInt v
  succ_in_pre : ∀ u, InPrefix st2.bfs st2.p u →
    (st2.bfs.succ u).Nodup ∧
    (∀ w, w ∈ st2.bfs.succ u ↔ InPrefix st2.bfs st2.p w ∧ st2.bfs.pred w = some u) ∧
    (st2.bfs.succ u).IsChain (fun a b ↦ ∃ ia ib,
      st2.bfs.bfsInt a = some ia ∧ st2.bfs.bfsInt b = some ib ∧ ia < ib)
  succ_of_S0_none : ∀ u, S₀.level u = none → st2.bfs.succ u = []
  bl_nonempty : 0 < blFinal.length
  bl_zero : blFinal[0]? = some 0
  bl_strictMono : ∀ l₁ l₂ (h₁ : l₁ < blFinal.length) (h₂ : l₂ < blFinal.length),
    l₁ < l₂ → blFinal[l₁] < blFinal[l₂]
  bl_last : blFinal.getLast? = some (st2.p - 1)
  bl_block_iff : ∀ l (hl : l < blFinal.length) i (hi : i < st2.p),
    st2.bfs.level (st2.bfs.bfsRevInt[i]'(by omega)) = some l ↔
      ({ st2.bfs with bfsLevel := blFinal } : BFSState V).levelStart l ≤ i ∧ i ≤ blFinal[l]
  bl_level_lt : ∀ v l, InPrefix st2.bfs st2.p v → st2.bfs.level v = some l → l < blFinal.length
  work_pre_eq :
    st2.work.preScanVisited = pre.work.preScanVisited ∧
    st2.work.preScanEdges = pre.work.preScanEdges ∧
    st2.work.preScanVertices = pre.work.preScanVertices ∧
    st2.work.cleanupRemoved = 0
  parents_le : st2.work.sweepParentsVisited ≤ st2.p
  emitted_le : st2.work.sweepEmitted ≤ st2.p

/-- Counting helper: if `unreach_iff` holds, then
`st2.p + unreachCount = st2.bfs.bfsRevInt.length`. -/
private theorem prefix_add_unreach_eq {G : Digraph V} {r x y : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {A : AdjLists (delEdge G x y)} {st2 : DecLoopState V}
    (hS₀ : ValidBFSState G r S₀) (hPre : PreScanCore G r x y A.adjPred S₀ pre)
    (hp_le : st2.p ≤ st2.bfs.bfsRevInt.length)
    (hrev_eq : st2.bfs.bfsRevInt.length = S₀.bfsRevInt.length)
    (hnd : ∀ i j, i < st2.p → j < st2.p → st2.bfs.bfsRevInt[i]? = st2.bfs.bfsRevInt[j]? → i = j)
    (hsub : ∀ i v, i < st2.p → st2.bfs.bfsRevInt[i]? = some v → (S₀.level v).isSome)
    (hunr : ∀ v, st2.unreachable v = true ↔ (S₀.level v).isSome ∧ ¬ InPrefix st2.bfs st2.p v)
    (hunr_sub_pre : ∀ v, st2.unreachable v = true → pre.unreachable v = true) :
    st2.p + (pre.unreachord.filter st2.unreachable).length = st2.bfs.bfsRevInt.length := by
  classical
  let f : Fin st2.p → V := fun j ↦ st2.bfs.bfsRevInt[j.1]'(by omega)
  have hf : Function.Injective f := fun a b hab ↦ Fin.ext <|
    hnd a.1 b.1 a.2 b.2 (by
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      exact congrArg some hab)
  let Pset : Finset V := Finset.univ.image f
  let Uset : Finset V := (pre.unreachord.filter st2.unreachable).toFinset
  let Sset : Finset V := S₀.bfsRevInt.toFinset
  have hP_card : Pset.card = st2.p := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hU_card : Uset.card = (pre.unreachord.filter st2.unreachable).length :=
    List.toFinset_card_of_nodup (hPre.unreachord_nodup.filter _)
  have hS_card : Sset.card = S₀.bfsRevInt.length := List.toFinset_card_of_nodup hS₀.bfsRevInt_nodup
  have hmem_P : ∀ v, v ∈ Pset ↔ InPrefix st2.bfs st2.p v := by
    intro v; simp only [Pset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, List.getElem?_eq_getElem (by omega)⟩
    · rintro ⟨i, hi, hget⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      rw [List.getElem?_eq_getElem (by omega)] at hget; exact Option.some.inj hget
  have hmem_U : ∀ v, v ∈ Uset ↔ st2.unreachable v = true := by
    intro v; simp only [Uset, List.mem_toFinset, List.mem_filter, hPre.unreachord_iff]
    exact ⟨And.right, fun hu ↦ ⟨hunr_sub_pre v hu, hu⟩⟩
  have hmem_S : ∀ v, v ∈ Sset ↔ (S₀.level v).isSome = true := by
    intro v; simp only [Sset, List.mem_toFinset]
    exact (hS₀.mem_bfsRevInt_iff v).trans (hS₀.reach_iff v).symm
  have hdisj : Disjoint Pset Uset := Finset.disjoint_left.mpr fun v hvP hvU ↦
    ((hunr v).mp ((hmem_U v).mp hvU)).2 ((hmem_P v).mp hvP)
  have hunion : Pset ∪ Uset = Sset := by
    ext v; rw [Finset.mem_union, hmem_P, hmem_U, hmem_S, hunr]
    constructor
    · rintro (⟨i, hi, hget⟩ | ⟨hs, _⟩)
      · exact hsub i v hi hget
      · exact hs
    · intro hs
      by_cases hp : InPrefix st2.bfs st2.p v
      · exact Or.inl hp
      · exact Or.inr ⟨hs, hp⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, hP_card, hU_card, hS_card, ← hrev_eq] at hcard
  exact hcard.symm

/-- Building `DecStage2Post` when `decBFSLoop` exits its `while true` loop (`st1.p = end₀ + 1` or
`st1.p ≥ bfs1.bfsRevInt.length`). -/
private theorem decBFSLoop_exit_post {G : Digraph V} {r x y : V}
    {S₀ : BFSState V} {pre : DecPreScanState V} {A : AdjLists (delEdge G x y)}
    {lx lvl start₀ end₀ : ℕ} {st1 : DecLoopState V} {bl1 : List ℕ}
    (hS₀ : ValidBFSState G r S₀) (hpy : S₀.pred y = some x)
    (hPre : PreScanCore G r x y A.adjPred S₀ pre)
    (hPre_all : ∀ q, q ∈ pre.work.preScanVertices ↔ InSubtree S₀ y q)
    (hI1 : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ (end₀ + 1) (end₀ + 1) st1)
    (hse : start₀ ≤ end₀) (hpv_le : st1.work.sweepParentsVisited ≤ end₀ + 1)
    (hbl_len : lvl ≤ bl1.length) (hbl_last : bl1[lvl - 1]? = some end₀)
    (hbl_prev : ∀ l < lvl - 1, bl1[l]? = st1.bfs.bfsLevel[l]?)
    (hexit : st1.p ≥ st1.bfs.bfsRevInt.length ∨ st1.p = end₀ + 1) :
    let st2 : DecLoopState V := { st1 with bfs := { st1.bfs with bfsLevel := bl1.take lvl } }
    DecStage2Post G r x y S₀ pre st2 (decBlFinal pre.unreachord st2) := by
  let G' := delEdge G x y
  let st2 : DecLoopState V := { st1 with bfs := { st1.bfs with bfsLevel := bl1.take lvl } }
  let unreachCount := (pre.unreachord.filter st2.unreachable).length
  let targetLast := st2.bfs.bfsRevInt.length - unreachCount - 1
  let blFinal := decBlFinal pre.unreachord st2
  have hlvl := hI1.lvl_ge
  have hge := hI1.bfsLevel_len_ge
  have hp_ge := hI1.p_ge
  have hp_le := hI1.p_le_revLen
  have hbl_mono := decBl1_strictMono hI1 hse hbl_last hbl_prev
  have htake_len : (bl1.take lvl).length = lvl := by rw [List.length_take]; omega
  have htake_last : (bl1.take lvl).getLast? = some end₀ := by
    rw [List.getLast?_eq_getElem?, htake_len, List.getElem?_take_of_lt (by omega), hbl_last]
  have hreach_iff_pre : ∀ v, InPrefix st1.bfs st1.p v ↔ Relation.ReflTransGen G'.Adj r v := by
    intro v
    rw [decInPrefix_iff_dist_le hI1 v]
    constructor
    · rintro ⟨d, _, hd⟩; exact dist_ne_top_iff.mp (by rw [hd]; exact ENat.natCast_ne_top d)
    · intro hreach
      rcases hexit with hp_ge_len | hp_eq_end
      · have hp_eq : st1.p = S₀.bfsRevInt.length := by have := hI1.revLen_eq; omega
        classical
        let f : Fin st1.p → V := fun j ↦ st1.bfs.bfsRevInt[j.1]'(by omega)
        have hf : Function.Injective f := fun a b hab ↦ Fin.ext <|
          hI1.prefix_nodup a.1 b.1 a.2 b.2 (by
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
            exact congrArg some hab)
        have hsub : Finset.univ.image f ⊆ S₀.bfsRevInt.toFinset := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨⟨i, hi⟩, _, rfl⟩
          simp only [List.mem_toFinset]
          have hlw := hI1.prefix_sub_S0 i _ hi (List.getElem?_eq_getElem (by omega))
          exact (hS₀.mem_bfsRevInt_iff _).mpr ((hS₀.reach_iff _).mp hlw)
        have heq_set : Finset.univ.image f = S₀.bfsRevInt.toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin,
              List.toFinset_card_of_nodup hS₀.bfsRevInt_nodup, hp_eq])
        have hvS0 : v ∈ S₀.bfsRevInt.toFinset := by
          rw [List.mem_toFinset]
          exact (hS₀.mem_bfsRevInt_iff v).mpr (reach_of_delEdge hreach)
        rw [← heq_set] at hvS0
        rcases Finset.mem_image.mp hvS0 with ⟨⟨i, hi⟩, _, rfl⟩
        exact (decInPrefix_iff_dist_le hI1 _).mp ⟨i, hi, List.getElem?_eq_getElem (by omega)⟩
      · have hne_top : dist G' r v ≠ ⊤ := dist_ne_top_iff.mpr hreach
        cases hd : dist G' r v with
        | top => exact (hne_top hd).elim
        | coe d =>
          by_cases hdle : d ≤ lvl
          · exact ⟨d, hdle, rfl⟩
          · exfalso
            rcases exists_dist_eq_of_le' hd lvl (by omega) with ⟨w, hw⟩
            rcases (decInPrefix_iff_dist_le hI1 w).mpr ⟨lvl, le_rfl, hw⟩ with ⟨iw, hiw, hw_get⟩
            have hge_iw := hI1.idx_ge_of_dist_lvl hw_get hw
            omega
  have hunreach_iff : ∀ v, st1.unreachable v = true ↔
      (S₀.level v).isSome = true ∧ ¬ InPrefix st1.bfs st1.p v := by
    intro v
    rw [hI1.unreachable_iff]
    constructor
    · intro ⟨hpre_u, hnot⟩
      have hsub := (hPre_all v).mp ((hPre.mon_or_unreach_iff v).mp (Or.inr hpre_u))
      rcases (hS₀.invI1.pred_spec hpy).2 with ⟨_, _, hly⟩
      rcases hsub.level_ge hS₀ hly with ⟨dv, hlv, _, _⟩
      exact ⟨by rw [hlv]; rfl, hnot⟩
    · intro ⟨hlv, hnot⟩
      refine ⟨?_, hnot⟩
      have hnot_reach : ¬ Relation.ReflTransGen G'.Adj r v :=
        fun h ↦ hnot ((hreach_iff_pre v).mpr h)
      have hv_sub : InSubtree S₀ y v := by
        by_contra hns
        rcases Option.isSome_iff_exists.mp hlv with ⟨dv, hdv⟩
        exact hnot_reach (dist_ne_top_iff.mp (by
          rw [dist_delEdge_eq_of_not_inSubtree (x :=
            x) hS₀ dv v hns hdv]; exact ENat.natCast_ne_top dv))
      rcases (hPre.mon_or_unreach_iff v).mpr ((hPre_all v).mpr hv_sub) with hm | hu
      · exact (hnot_reach (hPre.mon_reach v hm)).elim
      · exact hu
  have hp_add : st1.p + unreachCount = st1.bfs.bfsRevInt.length :=
    prefix_add_unreach_eq hS₀ hPre hp_le hI1.revLen_eq hI1.prefix_nodup hI1.prefix_sub_S0
      hunreach_iff (fun v hu ↦ ((hI1.unreachable_iff v).mp hu).1)
  have htgt_eq : targetLast = st1.p - 1 := by
    change st1.bfs.bfsRevInt.length - unreachCount - 1 = _; omega
  have hbl0_eq : bl1[0]? = some 0 := by
    by_cases h0 : 0 < lvl - 1
    · rw [hbl_prev 0 h0]; exact hI1.bfsLevel_zero
    · have hl1 : lvl = 1 := by omega
      have hst0 : start₀ = 0 := by
        rw [hI1.start_eq_levelStart, hl1]; simp [BFSState.levelStart_zero]
      have hend0 : end₀ = 0 := by
        by_contra hne
        have h1_lt : 1 < end₀ + 1 := by omega
        have h1_rev : 1 < st1.bfs.bfsRevInt.length := by omega
        have hget1 := List.getElem?_eq_getElem h1_rev
        have hlv1 := (hI1.level_block_cur_parent 1 _ h1_lt hget1).mpr ⟨by omega, by omega⟩
        rw [hl1] at hlv1
        have hne_r : st1.bfs.bfsRevInt[1]'h1_rev ≠ r := fun h ↦ by
          have := hI1.prefix_nodup 0 1 (by omega) (by omega)
            (hI1.revInt_zero.trans (h ▸ hget1).symm)
          omega
        rcases Option.isSome_iff_exists.mp
          (hI1.pred_prefix_isSome _ ⟨1, by omega, hget1⟩ hne_r) with ⟨p, hp⟩
        rcases (hI1.pred_prefix_spec _ p ⟨1, by omega, hget1⟩ hp).2.2 with ⟨d, _, h2⟩
        rw [hlv1] at h2; have := Option.some.inj h2; omega
      rw [hl1] at hbl_last
      simpa [hend0] using hbl_last
  have hget_bl1_prev : ∀ l (hl : l < bl1.length) (hll : l < lvl - 1),
      bl1[l] = st1.bfs.bfsLevel[l]'(by omega) := fun l hl hll ↦ by
    have h := hbl_prev l hll
    rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hget_bl1_last : bl1[lvl - 1]'(by omega) = end₀ := by
    have h := hbl_last; rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  -- Unified properties of `blFinal` across both cases (`st1.p = end₀ + 1` vs `st1.p > end₀ + 1`).
  have hblF_props :
      0 < blFinal.length ∧
      blFinal[0]? = some 0 ∧
      (∀ l₁ l₂ (h₁ : l₁ < blFinal.length) (h₂ : l₂ < blFinal.length), l₁ < l₂ →
        blFinal[l₁] < blFinal[l₂]) ∧
      blFinal.getLast? = some (st1.p - 1) ∧
      (∀ l (hl : l < blFinal.length) i (hi : i < st1.p),
        st1.bfs.level (st1.bfs.bfsRevInt[i]'(by omega)) = some l ↔
          ({ st1.bfs with bfsLevel := blFinal } : BFSState V).levelStart l ≤ i ∧ i ≤ blFinal[l]) ∧
      (∀ v l, InPrefix st1.bfs st1.p v → st1.bfs.level v = some l → l < blFinal.length) := by
    let bfsF : BFSState V := { st1.bfs with bfsLevel := blFinal }
    have hblF_def : blFinal =
        if end₀ == st1.p - 1 then bl1.take lvl else bl1.take lvl ++ [st1.p - 1] := by
      dsimp only [blFinal]
      change (if (bl1.take lvl).getLast? != some targetLast then _ else _) = _
      rw [htake_last, htgt_eq]
      by_cases he : end₀ = st1.p - 1
      · rw [he]; simp [st2]
      · have h1 : (some end₀ != some (st1.p - 1)) = true := bne_iff_ne.mpr (by simpa using he)
        have h2 : (end₀ == st1.p - 1) = false := beq_false_of_ne he
        have h3 : st1.bfs.bfsRevInt.length -
            (pre.unreachord.filter st1.unreachable).length - 1 = st1.p - 1 := htgt_eq
        simp [h1, h2, st2, h3]
    by_cases hp_eq : st1.p = end₀ + 1
    · have hblF_eq : blFinal = bl1.take lvl := by
        rw [hblF_def]; simp [show end₀ = st1.p - 1 by omega]
      have hlen : blFinal.length = lvl := by rw [hblF_eq, htake_len]
      have hls_prev : ∀ l < lvl, bfsF.levelStart l = st1.bfs.levelStart l := by
        intro l hlt
        cases l with
        | zero => simp [BFSState.levelStart_zero]
        | succ m =>
          simp only [BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
          change (blFinal[m]?).getD 0 + 1 = _
          rw [hblF_eq, List.getElem?_take_of_lt (by omega), hbl_prev m (by omega)]
      refine ⟨by omega, by rw [hblF_eq, List.getElem?_take_of_lt (by omega), hbl0_eq],
        fun l₁ l₂ h₁ h₂ hlt ↦ by
          have h1 : blFinal[l₁] = bl1[l₁]'(by omega) := by simp [hblF_eq]
          have h2 : blFinal[l₂] = bl1[l₂]'(by omega) := by simp [hblF_eq]
          rw [h1, h2]; exact hbl_mono l₁ l₂ (by omega) (by omega) hlt (by omega),
        by rw [hblF_eq, htake_last, hp_eq]; simp,
        fun l hl i hi ↦ by
          have hl' : l < lvl := by omega
          have hbl_eq_i : blFinal[l] = bl1[l]'(by omega) := by simp [hblF_eq]
          change st1.bfs.level (st1.bfs.bfsRevInt[i]'(by omega)) = some l ↔
            bfsF.levelStart l ≤ i ∧ i ≤ blFinal[l]
          rw [hls_prev l hl', hbl_eq_i]
          by_cases hll : l < lvl - 1
          · rw [hget_bl1_prev l (by omega) hll]
            exact hI1.level_block_prev l (by omega) hll i (by omega) (by omega)
          · have hle : l = lvl - 1 := by omega
            subst l
            rw [← hI1.start_eq_levelStart, hget_bl1_last]
            exact hI1.level_block_cur_parent i _ (by omega) (List.getElem?_eq_getElem (by omega)),
        fun v l hv hlv ↦ by
          rcases (hI1.prefix_dist_lt v).mp (hp_eq ▸ hv) with ⟨d, hd, hdd⟩
          have := (hI1.level_prefix v l hv).mp hlv
          rw [hdd] at this
          have : l = d := (Nat.cast_injective this).symm
          omega⟩
    · have hp_gt : end₀ + 1 < st1.p := by omega
      have hblF_eq : blFinal = bl1.take lvl ++ [st1.p - 1] := by
        rw [hblF_def]; simp [show end₀ ≠ st1.p - 1 by omega]
      have hlen : blFinal.length = lvl + 1 := by rw [hblF_eq, List.length_append, htake_len]; simp
      have hls_prev : ∀ l < lvl, bfsF.levelStart l = st1.bfs.levelStart l := by
        intro l hlt
        cases l with
        | zero => simp [BFSState.levelStart_zero]
        | succ m =>
          simp only [BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
          change (blFinal[m]?).getD 0 + 1 = _
          rw [hblF_eq, List.getElem?_append_left (by rw [htake_len]; omega),
            List.getElem?_take_of_lt (by omega), hbl_prev m (by omega)]
      have hls_lvl : bfsF.levelStart lvl = end₀ + 1 := by
        obtain ⟨m, hm⟩ : ∃ m, lvl = m + 1 := ⟨lvl - 1, by omega⟩
        rw [hm, BFSState.levelStart_succ, List.getD_eq_getElem?_getD]
        have hme : m = lvl - 1 := by omega
        subst m
        change (blFinal[lvl - 1]?).getD 0 + 1 = end₀ + 1
        rw [hblF_eq, List.getElem?_append_left (by rw [htake_len]; omega),
          List.getElem?_take_of_lt (by omega), hbl_last]; rfl
      have hget_lt : ∀ l (hl : l < blFinal.length) (hll : l < lvl), blFinal[l] =
        bl1[l]'(by omega) :=
        fun l hl hll ↦ by
          have h : blFinal[l]? = some (blFinal[l]'hl) := List.getElem?_eq_getElem hl
          have h2 : blFinal[l]? = some (bl1[l]'(by omega)) := by
            rw [hblF_eq, List.getElem?_append_left (by rw [htake_len]; omega),
              List.getElem?_take_of_lt hll, List.getElem?_eq_getElem (by omega)]
          exact Option.some.inj (h.symm.trans h2)
      have hget_lvl : blFinal[lvl]'(by omega) = st1.p - 1 := by
        have h : blFinal[lvl]? = some (blFinal[lvl]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        have h2 : blFinal[lvl]? = some (st1.p - 1) := by
          rw [hblF_eq, List.getElem?_append_right (by rw [htake_len])]; simp [htake_len]
        exact Option.some.inj (h.symm.trans h2)
      refine ⟨by omega,
        by rw [hblF_eq, List.getElem?_append_left (by rw [htake_len]; omega),
          List.getElem?_take_of_lt (by omega), hbl0_eq],
        fun l₁ l₂ h₁ h₂ hlt ↦ by
          by_cases h2lt : l₂ < lvl
          · rw [hget_lt l₁ h₁ (by omega), hget_lt l₂ h₂ h2lt]
            exact hbl_mono l₁ l₂ (by omega) (by omega) hlt h2lt
          · have h2e : l₂ = lvl := by omega
            subst l₂
            rw [hget_lt l₁ h₁ (by omega), hget_lvl]
            have hle_end : bl1[l₁]'(by omega) ≤ end₀ := by
              by_cases h1e : l₁ = lvl - 1
              · subst l₁; rw [hget_bl1_last]
              · have := hbl_mono l₁ (lvl - 1) (by omega) (by omega) (by omega) (by omega)
                rw [hget_bl1_last] at this; omega
            omega,
        by rw [hblF_eq, List.getLast?_append_of_ne_nil _ (by simp)]; simp,
        fun l hl i hi ↦ by
          change st1.bfs.level (st1.bfs.bfsRevInt[i]'(by omega)) = some l ↔
            bfsF.levelStart l ≤ i ∧ i ≤ blFinal[l]
          by_cases hll : l < lvl
          · rw [hls_prev l hll, hget_lt l hl hll]
            by_cases hi_e : i < end₀ + 1
            · by_cases hlm : l < lvl - 1
              · rw [hget_bl1_prev l (by omega) hlm]
                exact hI1.level_block_prev l (by omega) hlm i (by omega) hi_e
              · have hle : l = lvl - 1 := by omega
                subst l
                rw [← hI1.start_eq_levelStart, hget_bl1_last]
                exact hI1.level_block_cur_parent i _ hi_e (List.getElem?_eq_getElem (by omega))
            · have hlv_i : st1.bfs.level (st1.bfs.bfsRevInt[i]'(by omega)) = some lvl :=
                (hI1.prefix_cur_lvl i _ (by omega) hi (List.getElem?_eq_getElem (by omega))).2.1
              have hle_end : bl1[l]'(by omega) ≤ end₀ := by
                by_cases h1e : l = lvl - 1
                · subst l; rw [hget_bl1_last]
                · have := hbl_mono l (lvl - 1) (by omega) (by omega) (by omega) (by omega)
                  rw [hget_bl1_last] at this; omega
              constructor
              · intro h; rw [hlv_i] at h; have := Option.some.inj h; omega
              · intro h; omega
          · have hle : l = lvl := by omega
            subst l
            rw [hls_lvl, hget_lvl]
            constructor
            · intro hlv
              have hd := (hI1.level_prefix _ lvl ⟨i, hi,
                List.getElem?_eq_getElem (by omega)⟩).mp hlv
              have hge_i := hI1.idx_ge_of_dist_lvl (List.getElem?_eq_getElem (by omega)) hd
              omega
            · intro ⟨hlo, hhi⟩
              exact (hI1.prefix_cur_lvl i _ hlo hi (List.getElem?_eq_getElem (by omega))).2.1,
        fun v l hv hlv ↦ by
          rcases (decInPrefix_iff_dist_le hI1 v).mp hv with ⟨d, hdle, hdd⟩
          have := (hI1.level_prefix v l hv).mp hlv
          rw [hdd] at this
          have : l = d := (Nat.cast_injective this).symm
          omega⟩
  exact
    { p_pos := by change 0 < st1.p; omega
      p_le_revLen := hp_le
      revLen_eq := hI1.revLen_eq
      p_add_unreach := hp_add
      reach_iff_pre := hreach_iff_pre
      unreach_iff := hunreach_iff
      unreach_sub_pre := fun v hu ↦ ((hI1.unreachable_iff v).mp hu).1
      prefix_nodup := hI1.prefix_nodup
      revInt_zero := hI1.revInt_zero
      bfsInt_prefix := hI1.bfsInt_prefix
      level_prefix := hI1.level_prefix
      level_root := hI1.level_root
      pred_root := hI1.pred_root
      pred_prefix_isSome := hI1.pred_prefix_isSome
      pred_prefix_spec := fun v p hv hpv ↦ by
        rcases hI1.pred_prefix_spec v p hv hpv with ⟨hadj, hppre, d, hdp, hdv⟩
        exact ⟨hadj, hppre.mono hp_ge, d, hdp, hdv⟩
      opt_parent_prefix := fun v p hv hpv ↦ by
        rcases hI1.opt_parent_prefix v p hv hpv with ⟨hadj, hppre, hmin⟩
        refine ⟨hadj, hppre.mono hp_ge, fun a ⟨ia, hia, ha_get⟩ ha_adj ↦ ?_⟩
        by_cases hia_end : ia < end₀ + 1
        · exact hmin a ⟨ia, hia_end, ha_get⟩ ha_adj
        · rcases hppre with ⟨ip, hip, hp_get⟩
          exact ⟨ip, ia, hI1.bfsInt_prefix ip p (by omega) hp_get,
            hI1.bfsInt_prefix ia a hia ha_get, by omega⟩
      parent_mono_prefix := hI1.parent_mono_prefix
      unfin_pred := hI1.unfin_pred
      unfin_level := hI1.unfin_level
      unfin_bfsInt := hI1.unfin_bfsInt
      succ_in_pre := fun u ⟨iu, hiu, hu_get⟩ ↦ by
        by_cases hiu_end : iu < end₀ + 1
        · exact hI1.succ_done u iu hiu_end hu_get
        · have hu_unt : ¬ ∃ j < end₀ + 1, st1.bfs.bfsRevInt[j]? = some u := fun ⟨j, hj, hget⟩ ↦ by
            have := hI1.prefix_nodup j iu (by omega) hiu (hget.trans hu_get.symm); omega
          rcases hI1.succ_untouched u hu_unt with ⟨hndu, hmemu, _⟩
          have hnil : st1.bfs.succ u = [] := by
            cases hs : st1.bfs.succ u with
            | nil => rfl
            | cons w ws =>
              exfalso
              rcases (hmemu w).mp (by simp [hs]) with ⟨hw_not, hpw⟩
              have hwy : w ≠ y := fun h ↦ by
                have := (hI1.unfin_pred w hw_not).1 h; rw [hpw] at this; cases this
              have hS0p : S₀.pred w = some u := ((hI1.unfin_pred w hw_not).2 hwy).symm.trans hpw
              have hadj' : G'.Adj u w :=
                delEdge_adj.mpr ⟨(hS₀.invI1.pred_spec hS0p).1, fun ⟨_, h⟩ ↦ hwy h⟩
              have hu_reach := (hreach_iff_pre u).mp ⟨iu, hiu, hu_get⟩
              exact hw_not ((hreach_iff_pre w).mpr (hu_reach.tail hadj'))
          refine ⟨hndu, fun w ↦ ?_, by rw [hnil]; exact List.IsChain.nil⟩
          rw [hnil]
          simp only [List.not_mem_nil, false_iff, not_and]
          intro hw_pre hpw
          rcases (hI1.pred_prefix_spec w u hw_pre hpw).2.1 with ⟨j, hj, hget⟩
          exact hu_unt ⟨j, hj, hget⟩
      succ_of_S0_none := fun u hlu ↦ by
        have hu_unt : ¬ ∃ j < end₀ + 1, st1.bfs.bfsRevInt[j]? = some u := fun ⟨j, hj, hget⟩ ↦ by
          have := hI1.prefix_sub_S0 j u (by omega) hget; rw [hlu] at this; cases this
        rcases hI1.succ_untouched u hu_unt with ⟨_, hmemu, _⟩
        cases hs : st1.bfs.succ u with
        | nil => rfl
        | cons w ws =>
          exfalso
          rcases (hmemu w).mp (by simp [hs]) with ⟨hw_not, hpw⟩
          have hwy : w ≠ y := fun h ↦ by
            have := (hI1.unfin_pred w hw_not).1 h; rw [hpw] at this; cases this
          have hS0p : S₀.pred w = some u := ((hI1.unfin_pred w hw_not).2 hwy).symm.trans hpw
          rcases (hS₀.invI1.pred_spec hS0p).2 with ⟨_, h1, _⟩
          rw [hlu] at h1; cases h1
      bl_nonempty := hblF_props.1
      bl_zero := hblF_props.2.1
      bl_strictMono := hblF_props.2.2.1
      bl_last := hblF_props.2.2.2.1
      bl_block_iff := hblF_props.2.2.2.2.1
      bl_level_lt := hblF_props.2.2.2.2.2
      work_pre_eq := hI1.work_pre_eq
      parents_le := by change st1.work.sweepParentsVisited ≤ st1.p; omega
      emitted_le := hI1.emitted_le }

/-- Inductive correctness theorem for Algorithm 2 Stage 2 (`decBFSLoop`). -/
theorem decBFSLoop_valid [DecidableEq V] {G : Digraph V} {r x y : V}
    {S₀ : BFSState V} {pre : DecPreScanState V} {A : AdjLists (delEdge G x y)} {lx : ℕ}
    (hS₀ : ValidBFSState G r S₀) (hpy : S₀.pred y = some x)
    (hPre : PreScanCore G r x y A.adjPred S₀ pre)
    (hPre_all : ∀ q, q ∈ pre.work.preScanVertices ↔ InSubtree S₀ y q) :
    ∀ (fuel lvl start₀ end₀ : ℕ) (st : DecLoopState V),
      DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ start₀ start₀ st →
      start₀ ≤ end₀ →
      st.p = end₀ + 1 →
      st.work.sweepParentsVisited ≤ start₀ →
      S₀.bfsRevInt.length + 1 - st.p ≤ fuel →
      let st2 := decBFSLoop fuel lvl start₀ end₀ st
      DecStage2Post G r x y S₀ pre st2 (decBlFinal pre.unreachord st2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lvl start₀ end₀ st hI _ _ _ hfuel
    exfalso
    have := hI.p_le_revLen; have := hI.revLen_eq; omega
  | succ fuel ih =>
    intro lvl start₀ end₀ st hI hse hp_eq hpv_le hfuel
    rw [decBFSLoop_succ]
    simp only [hse, ↓reduceIte]
    have hcount_eq : start₀ + (end₀ - start₀ + 1) = end₀ + 1 := by omega
    set st1 := decSweepParents lvl (end₀ - start₀ + 1) start₀ st
    rcases decSweepParents_preserves hS₀ hPre hPre_all (end₀ - start₀ + 1) start₀ st hI
      (by omega) with ⟨hI1', _, _, hpv1_eq, _⟩
    have hI1 : DecSweepInv G r x y S₀ pre lx lvl start₀ end₀ (end₀ + 1) (end₀ + 1) st1 :=
      hcount_eq ▸ hI1'
    have hpv1_le : st1.work.sweepParentsVisited ≤ end₀ + 1 := by
      change st1.work.sweepParentsVisited =
        st.work.sweepParentsVisited + (end₀ - start₀ + 1) at hpv1_eq
      omega
    rcases decBl1_spec hI1 with ⟨hbl_len, hbl_last, hbl_prev⟩
    set bl1 :=
      if lvl - 1 == st1.bfs.bfsLevel.length then
        st1.bfs.bfsLevel ++ [end₀]
      else
        st1.bfs.bfsLevel.set (lvl - 1) end₀
    by_cases hexit_b : (decide (st1.p ≥ st1.bfs.bfsRevInt.length) || (st1.p == st.p)) = true
    · simp only [hexit_b, ↓reduceIte]
      have hexit : st1.p ≥ st1.bfs.bfsRevInt.length ∨ st1.p = end₀ + 1 := by
        rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hexit_b
        rwa [hp_eq] at hexit_b
      exact decBFSLoop_exit_post hS₀ hpy hPre hPre_all hI1 hse hpv1_le hbl_len hbl_last hbl_prev
        hexit
    · have hexit_f : (decide (st1.p ≥ st1.bfs.bfsRevInt.length) || (st1.p == st.p)) = false :=
        Bool.eq_false_iff.mpr hexit_b
      simp only [hexit_f, Bool.false_eq_true, ↓reduceIte]
      have hp_ne : st1.p ≠ end₀ + 1 := fun h ↦ hexit_b (by simp [hp_eq, h])
      have hp_gt : end₀ + 1 < st1.p := by have := hI1.p_ge; omega
      have hI_next := decBFSLoop_step_next hI1 hse hp_gt hbl_len hbl_last hbl_prev
      rw [hp_eq]
      exact ih (lvl + 1) (end₀ + 1) (st1.p - 1) _ hI_next (by omega)
        (by change st1.p =
          _; omega) hpv1_le (by change S₀.bfsRevInt.length + 1 - st1.p ≤ fuel; omega)

/-- Stage 3 fold helper: iterating `decCleanupOne` over any duplicate-free list `zs` leaves all
vertices in `InPrefix st2.bfs p` untouched, clears all `z ∈ zs` with `st2.unreachable z = true`,
drops `(zs.filter st2.unreachable).length` trailing slots from `bfsRevInt`, and increments
`cleanupRemoved` by `(zs.filter st2.unreachable).length`. -/
private theorem decCleanup_fold [DecidableEq V] {p : ℕ} {unr : V → Bool} :
    ∀ (zs : List V) (st : DecLoopState V),
      zs.Nodup →
      st.unreachable = unr →
      p + (zs.filter unr).length ≤ st.bfs.bfsRevInt.length →
      (∀ z ∈ zs, unr z = true →
        ¬ InPrefix st.bfs p z ∧
        ∀ oldp, st.bfs.pred z = some oldp → ¬ InPrefix st.bfs p oldp) →
      let st' := zs.foldl decCleanupOne st
      st'.unreachable = unr ∧
      st'.bfs.bfsLevel = st.bfs.bfsLevel ∧
      st'.bfs.bfsRevInt.length = st.bfs.bfsRevInt.length - (zs.filter unr).length ∧
      (∀ i < p, st'.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]?) ∧
      (∀ v, InPrefix st.bfs p v →
        st'.bfs.pred v = st.bfs.pred v ∧ st'.bfs.level v = st.bfs.level v ∧
        st'.bfs.bfsInt v = st.bfs.bfsInt v ∧ st'.bfs.succ v = st.bfs.succ v) ∧
      (∀ v, (v ∉ zs ∨ unr v = false) →
        st'.bfs.pred v = st.bfs.pred v ∧ st'.bfs.level v = st.bfs.level v ∧
        st'.bfs.bfsInt v = st.bfs.bfsInt v ∧ (st.bfs.succ v = [] → st'.bfs.succ v = [])) ∧
      (∀ z ∈ zs, unr z = true →
        st'.bfs.pred z = none ∧ st'.bfs.level z = none ∧
        st'.bfs.bfsInt z = none ∧ st'.bfs.succ z = []) ∧
      st'.work.preScanVisited = st.work.preScanVisited ∧
      st'.work.preScanEdges = st.work.preScanEdges ∧
      st'.work.preScanVertices = st.work.preScanVertices ∧
      st'.work.sweepParentsVisited = st.work.sweepParentsVisited ∧
      st'.work.sweepEmitted = st.work.sweepEmitted ∧
      st'.work.cleanupRemoved = st.work.cleanupRemoved + (zs.filter unr).length := by
  intro zs
  induction zs with
  | nil =>
    intro st _ hunr _ _
    dsimp only [List.foldl, List.filter_nil, List.length_nil]
    rw [Nat.sub_zero, Nat.add_zero]
    exact ⟨hunr, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩,
      fun _ _ ↦ ⟨rfl, rfl, rfl, id⟩, (fun _ h ↦ by cases h), rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons z₀ zs ih =>
    intro st hnd hunr hlen hsafe
    rcases List.nodup_cons.mp hnd with ⟨hz₀_not, hzs_nd⟩
    by_cases hu₀ : unr z₀ = true
    · rcases hsafe z₀ List.mem_cons_self hu₀ with ⟨hz₀_not_pre, hz₀_oldp⟩
      let st1 := decCleanupOne st z₀
      have hst1 :
          st1.unreachable = unr ∧
          st1.bfs.bfsLevel = st.bfs.bfsLevel ∧
          st1.bfs.bfsRevInt = st.bfs.bfsRevInt.dropLast ∧
          st1.bfs.pred = (fun v ↦ if v == z₀ then none else st.bfs.pred v) ∧
          st1.bfs.level = (fun v ↦ if v == z₀ then none else st.bfs.level v) ∧
          st1.bfs.bfsInt = (fun v ↦ if v == z₀ then none else st.bfs.bfsInt v) ∧
          (∀ u, st1.bfs.succ u = if u == z₀ then [] else match st.bfs.pred z₀ with
            | none => st.bfs.succ u
            | some oldp => if u == oldp then (st.bfs.succ u).erase z₀ else st.bfs.succ u) ∧
          st1.work = { st.work with cleanupRemoved := st.work.cleanupRemoved + 1 } := by
        rw [show st1 = _ from decCleanupOne_of_true st z₀ (hunr.symm ▸ hu₀)]
        refine ⟨hunr, rfl, rfl, rfl, rfl, rfl, fun u ↦ ?_, rfl⟩
        by_cases huz : u = z₀ <;> cases st.bfs.pred z₀ <;> simp [huz]
      rcases hst1 with ⟨hunr1, hbl1, hrev1, hpred1, hlv1, hbi1, hsucc1, hwk1⟩
      have hflen : ((z₀ :: zs).filter unr).length = (zs.filter unr).length + 1 := by
        simp [hu₀]
      have hrevLen1 : st1.bfs.bfsRevInt.length = st.bfs.bfsRevInt.length - 1 := by
        rw [hrev1, List.length_dropLast]
      have hrev_lt1 : ∀ i < p, st1.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]? := fun i hi ↦ by
        rw [hrev1, List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]
      have hpre1_iff : ∀ v, InPrefix st1.bfs p v ↔ InPrefix st.bfs p v := fun v ↦ by
        constructor <;> rintro ⟨i, hi, hget⟩
        · exact ⟨i, hi, by rwa [← hrev_lt1 i hi]⟩
        · exact ⟨i, hi, by rw [hrev_lt1 i hi]; exact hget⟩
      have hsafe1 : ∀ z ∈ zs, unr z = true →
          ¬ InPrefix st1.bfs p z ∧
          ∀ oldp, st1.bfs.pred z = some oldp → ¬ InPrefix st1.bfs p oldp := by
        intro z hz huz
        rcases hsafe z (List.mem_cons_of_mem z₀ hz) huz with ⟨h1, h2⟩
        have hzz₀ : z ≠ z₀ := fun h ↦ hz₀_not (h ▸ hz)
        refine ⟨fun h ↦ h1 ((hpre1_iff z).mp h), fun oldp holdp hpre ↦ ?_⟩
        rw [hpred1] at holdp; simp only [beq_iff_eq, hzz₀, ↓reduceIte] at holdp
        exact h2 oldp holdp ((hpre1_iff oldp).mp hpre)
      rcases ih st1 hzs_nd hunr1 (by omega) hsafe1 with
        ⟨hunr2, hbl2, hrevLen2, hrev2, hpre2, hnot2, hclr2, hpv2, hpe2, hps2, hsp2, hse2, hcl2⟩
      simp only [List.foldl_cons]
      refine ⟨hunr2, hbl2.trans hbl1, by rw [hrevLen2, hrevLen1, hflen]; omega,
        fun i hi ↦ (hrev2 i hi).trans (hrev_lt1 i hi),
        fun v hv ↦ ?_, fun v hv ↦ ?_, fun z hz huz ↦ ?_,
        hpv2.trans (by rw [hwk1]), hpe2.trans (by rw [hwk1]), hps2.trans (by rw [hwk1]),
        hsp2.trans (by rw [hwk1]), hse2.trans (by rw [hwk1]), by rw [hcl2, hwk1]; dsimp only; omega⟩
      · rcases hpre2 v ((hpre1_iff v).mpr hv) with ⟨hp, hl, hb, hs⟩
        have hvz₀ : v ≠ z₀ := fun h ↦ hz₀_not_pre (h ▸ hv)
        refine ⟨hp.trans (by rw [hpred1]; simp [hvz₀]), hl.trans (by rw [hlv1]; simp [hvz₀]),
          hb.trans (by rw [hbi1]; simp [hvz₀]), hs.trans ?_⟩
        rw [hsucc1 v]; simp only [beq_iff_eq, hvz₀, ↓reduceIte]
        cases hpo : st.bfs.pred z₀ with
        | none => rfl
        | some oldp =>
          have hvo : v ≠ oldp := fun h ↦ hz₀_oldp oldp hpo (h ▸ hv)
          simp [hvo]
      · have hvz₀ : v ≠ z₀ := by
          rcases hv with hnm | huf
          · exact fun h ↦ hnm (h ▸ List.mem_cons_self)
          · exact fun h ↦ by subst h; rw [hu₀] at huf; cases huf
        have hvzs : v ∉ zs ∨ unr v = false :=
          hv.imp (fun hnm h ↦ hnm (List.mem_cons_of_mem z₀ h)) id
        rcases hnot2 v hvzs with ⟨hp, hl, hb, hs⟩
        refine ⟨hp.trans (by rw [hpred1]; simp [hvz₀]), hl.trans (by rw [hlv1]; simp [hvz₀]),
          hb.trans (by rw [hbi1]; simp [hvz₀]), fun hnil ↦ hs ?_⟩
        rw [hsucc1 v]; simp only [beq_iff_eq, hvz₀, ↓reduceIte]
        cases st.bfs.pred z₀ with
        | none => exact hnil
        | some oldp =>
          by_cases hvo : v = oldp
          · rw [← hvo, hnil]; simp
          · simp [hvo, hnil]
      · rcases List.mem_cons.mp hz with hzz | hzt
        · subst z
          rcases hnot2 z₀ (Or.inl hz₀_not) with ⟨hp, hl, hb, hs⟩
          exact ⟨hp.trans (by rw [hpred1]; simp), hl.trans (by rw [hlv1]; simp),
            hb.trans (by rw [hbi1]; simp), hs (by rw [hsucc1 z₀]; simp)⟩
        · exact hclr2 z hzt huz
    · have hu₀_f : unr z₀ = false := Bool.eq_false_iff.mpr hu₀
      have hstep : decCleanupOne st z₀ = st := decCleanupOne_of_false st z₀ (hunr.symm ▸ hu₀_f)
      have hflen : ((z₀ :: zs).filter unr).length = (zs.filter unr).length := by
        simp [hu₀_f]
      rcases ih st hzs_nd hunr (by omega) (fun z hz ↦ hsafe z (List.mem_cons_of_mem z₀ hz)) with
        ⟨hunr2, hbl2, hrevLen2, hrev2, hpre2, hnot2, hclr2, hpv2, hpe2, hps2, hsp2, hse2, hcl2⟩
      simp only [List.foldl_cons, hstep]
      refine ⟨hunr2, hbl2, by omega, hrev2, hpre2,
        fun v hv ↦ hnot2 v (hv.imp (fun hnm h ↦ hnm (List.mem_cons_of_mem z₀ h)) id),
        fun z hz huz ↦ ?_, hpv2, hpe2, hps2, hsp2, hse2, by omega⟩
      rcases List.mem_cons.mp hz with hzz | hzt
      · subst z; rw [hu₀_f] at huz; cases huz
      · exact hclr2 z hzt huz

/-- Stage 3 finalization turns `DecStage2Post` into a full `ValidBFSState (delEdge G x y) r` plus
exact work bounds. -/
theorem decFinalize_valid [DecidableEq V] {G : Digraph V} {r x y : V} {S₀ : BFSState V}
    {pre : DecPreScanState V} {A : AdjLists (delEdge G x y)} {st2 : DecLoopState V}
    (hS₀ : ValidBFSState G r S₀) (hPre : PreScanCore G r x y A.adjPred S₀ pre)
    (hPost : DecStage2Post G r x y S₀ pre st2 (decBlFinal pre.unreachord st2)) :
    let res := decFinalize pre.unreachord st2
    ValidBFSState (delEdge G x y) r res.1 ∧
    res.1.bfsRevInt.length ≤ S₀.bfsRevInt.length ∧
    res.2.preScanVisited = pre.work.preScanVisited ∧
    res.2.preScanEdges = pre.work.preScanEdges ∧
    res.2.preScanVertices = pre.work.preScanVertices ∧
    res.2.sweepParentsVisited ≤ res.1.bfsRevInt.length ∧
    res.2.sweepEmitted ≤ res.1.bfsRevInt.length ∧
    res.2.cleanupRemoved ≤ S₀.bfsRevInt.length := by
  let unreachCount := (pre.unreachord.filter st2.unreachable).length
  let blFinal := decBlFinal pre.unreachord st2
  let st2' : DecLoopState V := { st2 with bfs := { st2.bfs with bfsLevel := blFinal } }
  have hrev_filter : (pre.unreachord.reverse.filter st2.unreachable).length = unreachCount := by
    rw [List.filter_reverse, List.length_reverse]
  have hsafe : ∀ z ∈ pre.unreachord.reverse, st2.unreachable z = true →
      ¬ InPrefix st2'.bfs st2.p z ∧
      ∀ oldp, st2'.bfs.pred z = some oldp → ¬ InPrefix st2'.bfs st2.p oldp := by
    intro z _ huz
    have hz_not : ¬ InPrefix st2.bfs st2.p z := ((hPost.unreach_iff z).mp huz).2
    refine ⟨hz_not, fun oldp holdp hpre_oldp ↦ ?_⟩
    have hzy : z ≠ y := fun h ↦ by
      have := (hPost.unfin_pred z hz_not).1 h; rw [holdp] at this; cases this
    have hS0p : S₀.pred z = some oldp := ((hPost.unfin_pred z hz_not).2 hzy).symm.trans holdp
    have hadj' : (delEdge G x y).Adj oldp z :=
      delEdge_adj.mpr ⟨(hS₀.invI1.pred_spec hS0p).1, fun ⟨_, h⟩ ↦ hzy h⟩
    exact hz_not
      ((hPost.reach_iff_pre z).mpr (((hPost.reach_iff_pre oldp).mp hpre_oldp).tail hadj'))
  set st3 := pre.unreachord.reverse.foldl decCleanupOne st2'
  rcases decCleanup_fold pre.unreachord.reverse st2'
    (List.nodup_reverse.mpr hPre.unreachord_nodup) rfl
    (by change st2.p + _ ≤ st2.bfs.bfsRevInt.length; rw [hrev_filter]
        have := hPost.p_add_unreach; omega) hsafe with
    ⟨_, hbl3, hrevLen3, hrev3, hpre3, hnot3, hclr3, hpv3, hpe3, hps3, hsp3, hse3, hcl3⟩
  have hlen3 : st3.bfs.bfsRevInt.length = st2.p := by
    change st3.bfs.bfsRevInt.length = st2.bfs.bfsRevInt.length - _ at hrevLen3
    rw [hrevLen3, hrev_filter]
    have := hPost.p_add_unreach; omega
  have hbl3_eq : st3.bfs.bfsLevel = blFinal := hbl3
  have hout_cleared : ∀ v, ¬ InPrefix st2.bfs st2.p v →
      st3.bfs.pred v = none ∧ st3.bfs.level v = none ∧
      st3.bfs.bfsInt v = none ∧ st3.bfs.succ v = [] := by
    intro v hnot
    cases hlv0 : S₀.level v with
    | none =>
      have hv_unr_f : st2.unreachable v = false := Bool.eq_false_iff.mpr fun hu ↦ by
        have := ((hPost.unreach_iff v).mp hu).1; rw [hlv0] at this; cases this
      rcases hnot3 v (Or.inr hv_unr_f) with ⟨hp, hl, hb, hs⟩
      have hp0 : S₀.pred v = none := by
        cases h : S₀.pred v with
        | none => rfl
        | some p => rcases (hS₀.invI1.pred_spec h).2 with ⟨_, _, hlv⟩; rw [hlv0] at hlv; cases hlv
      have hbi0 : S₀.bfsInt v = none := by
        cases h : S₀.bfsInt v with
        | none => rfl
        | some i =>
          have := (hS₀.bfsInt_isSome_iff v).mp (by rw [h]; rfl)
          rw [hlv0] at this; cases this
      have hp2 : st2.bfs.pred v = none := by
        by_cases hvy : v = y
        · exact (hPost.unfin_pred v hnot).1 hvy
        · exact ((hPost.unfin_pred v hnot).2 hvy).trans hp0
      exact ⟨hp.trans hp2, hl.trans ((hPost.unfin_level v hnot).trans hlv0),
        hb.trans ((hPost.unfin_bfsInt v hnot).trans hbi0), hs (hPost.succ_of_S0_none v hlv0)⟩
    | some d =>
      have hv_unr : st2.unreachable v = true := (hPost.unreach_iff v).mpr ⟨by rw [hlv0]; rfl, hnot⟩
      have hv_mem : v ∈ pre.unreachord.reverse :=
        List.mem_reverse.mpr ((hPre.unreachord_iff v).mpr (hPost.unreach_sub_pre v hv_unr))
      exact hclr3 v hv_mem hv_unr
  have hlevel_some_iff : ∀ v, (st3.bfs.level v).isSome = true ↔ InPrefix st2.bfs st2.p v := by
    intro v
    constructor
    · intro hs
      by_contra hnot
      rw [(hout_cleared v hnot).2.1] at hs; cases hs
    · intro hpre
      rw [(hpre3 v hpre).2.1]
      have hreach := (hPost.reach_iff_pre v).mp hpre
      have hne : dist (delEdge G x y) r v ≠ ⊤ := dist_ne_top_iff.mpr hreach
      cases hd : dist (delEdge G x y) r v with
      | top => exact (hne hd).elim
      | coe d => rw [(hPost.level_prefix v d hpre).mpr hd]; rfl
  have hval : ValidBFSState (delEdge G x y) r st3.bfs :=
    { reach_iff := fun v ↦ (hlevel_some_iff v).trans (hPost.reach_iff_pre v)
      invI1 :=
        { level_root :=
            (hpre3 r ⟨0, hPost.p_pos, hPost.revInt_zero⟩).2.1.trans hPost.level_root
          pred_root :=
            (hpre3 r ⟨0, hPost.p_pos, hPost.revInt_zero⟩).1.trans hPost.pred_root
          pred_spec := fun v p hp ↦ by
            have hvpre : InPrefix st2.bfs st2.p v := by
              by_contra hnot; rw [(hout_cleared v hnot).1] at hp; cases hp
            rw [(hpre3 v hvpre).1] at hp
            rcases hPost.pred_prefix_spec v p hvpre hp with ⟨hadj, hppre, d, hdp, hdv⟩
            exact ⟨hadj, d, (hpre3 p hppre).2.1.trans hdp, (hpre3 v hvpre).2.1.trans hdv⟩
          pred_isSome_of_ne_root := fun v hv hvne ↦ by
            have hvpre := (hlevel_some_iff v).mp hv
            rw [(hpre3 v hvpre).1]; exact hPost.pred_prefix_isSome v hvpre hvne }
      invI2 :=
        { bfsLevel_nonempty := hbl3_eq ▸ hPost.bl_nonempty
          bfsLevel_zero := hbl3_eq ▸ hPost.bl_zero
          bfsLevel_strictMono := fun l₁ l₂ h₁ h₂ hlt ↦ by
            have h1' : l₁ < blFinal.length := hbl3_eq ▸ h₁
            have h2' : l₂ < blFinal.length := hbl3_eq ▸ h₂
            simpa only [hbl3_eq] using hPost.bl_strictMono l₁ l₂ h1' h2' hlt
          bfsLevel_last := by rw [hbl3_eq, hlen3]; exact hPost.bl_last
          level_block_iff := fun l hl i hi ↦ by
            have hi2 : i < st2.p := hlen3 ▸ hi
            have hi2_len : i < st2.bfs.bfsRevInt.length := by have := hPost.p_le_revLen; omega
            have hget_eq : st3.bfs.bfsRevInt[i] = st2.bfs.bfsRevInt[i]'hi2_len :=
              Option.some.inj <| by
              rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hi2_len]
              exact hrev3 i hi2
            have hpre_i : InPrefix st2.bfs st2.p (st2.bfs.bfsRevInt[i]'hi2_len) :=
              ⟨i, hi2, List.getElem?_eq_getElem hi2_len⟩
            have hls3 : st3.bfs.levelStart l =
                ({ st2.bfs with bfsLevel := blFinal } : BFSState V).levelStart l :=
              levelStart_congr (bfs₂ := { st2.bfs with bfsLevel := blFinal }) hbl3_eq l
            have hl' : l < blFinal.length := hbl3_eq ▸ hl
            rw [hget_eq, (hpre3 _ hpre_i).2.1, hls3]
            simpa only [hbl3_eq] using hPost.bl_block_iff l hl' i hi2
          level_lt_length := fun v l hl ↦ by
            have hvpre := (hlevel_some_iff v).mp (by rw [hl]; rfl)
            rw [(hpre3 v hvpre).2.1] at hl
            rw [hbl3_eq]; exact hPost.bl_level_lt v l hvpre hl }
      invI3 :=
        { parent_min_bfsInt := fun v p hp u hu hadj ↦ by
            have hvpre : InPrefix st2.bfs st2.p v := by
              by_contra hnot; rw [(hout_cleared v hnot).1] at hp; cases hp
            have hupre : InPrefix st2.bfs st2.p u := (hlevel_some_iff u).mp hu
            rw [(hpre3 v hvpre).1] at hp
            rcases (hPost.opt_parent_prefix v p hvpre hp).2.2 u hupre hadj with
              ⟨ip, iu, hip, hiu, hle⟩
            have hppre := (hPost.pred_prefix_spec v p hvpre hp).2.1
            exact ⟨ip, iu, (hpre3 p hppre).2.2.1.trans hip, (hpre3 u hupre).2.2.1.trans hiu, hle⟩
          parent_bfsInt_mono := fun i j u v pu pv iu iv hij hu hv hpu hpv hiu hiv ↦ by
            have hj_lt : j < st2.p := by
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at hv; cases hv
            rw [hrev3 i (by omega)] at hu; rw [hrev3 j hj_lt] at hv
            have hupre : InPrefix st2.bfs st2.p u := ⟨i, by omega, hu⟩
            have hvpre : InPrefix st2.bfs st2.p v := ⟨j, hj_lt, hv⟩
            rw [(hpre3 u hupre).1] at hpu; rw [(hpre3 v hvpre).1] at hpv
            have hpupre := (hPost.pred_prefix_spec u pu hupre hpu).2.1
            have hpvpre := (hPost.pred_prefix_spec v pv hvpre hpv).2.1
            rw [(hpre3 pu hpupre).2.2.1] at hiu; rw [(hpre3 pv hpvpre).2.2.1] at hiv
            exact hPost.parent_mono_prefix i j u v pu pv iu iv hij hj_lt hu hv hpu hpv hiu hiv }
      bfsRevInt_nodup := List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ Fin.ext <|
        hPost.prefix_nodup i j (hlen3 ▸ hi) (hlen3 ▸ hj) (by
          rw [← hrev3 i (hlen3 ▸ hi), ← hrev3 j (hlen3 ▸ hj),
            List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
          exact congrArg some heq)
      bfsRevInt_zero := (hrev3 0 hPost.p_pos).trans hPost.revInt_zero
      bfsInt_iff_revInt := fun v i ↦ by
        constructor
        · intro hbi
          have hvpre : InPrefix st2.bfs st2.p v := by
            by_contra hnot; rw [(hout_cleared v hnot).2.2.1] at hbi; cases hbi
          rw [(hpre3 v hvpre).2.2.1] at hbi
          rcases hvpre with ⟨j, hj, hget⟩
          have hje : j = i := Option.some.inj ((hPost.bfsInt_prefix j v hj hget).symm.trans hbi)
          subst hje; exact (hrev3 j hj).trans hget
        · intro hget
          have hi_lt : i < st2.p := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          rw [hrev3 i hi_lt] at hget
          exact (hpre3 v ⟨i, hi_lt, hget⟩).2.2.1.trans (hPost.bfsInt_prefix i v hi_lt hget)
      bfsInt_isSome_iff := fun v ↦ by
        rw [hlevel_some_iff]
        constructor
        · intro hs; by_contra hnot; rw [(hout_cleared v hnot).2.2.1] at hs; cases hs
        · intro hpre
          rcases hpre with ⟨i, hi, hget⟩
          rw [(hpre3 v ⟨i, hi, hget⟩).2.2.1, hPost.bfsInt_prefix i v hi hget]; rfl
      succ_nodup := fun u ↦ by
        by_cases hu : InPrefix st2.bfs st2.p u
        · rw [(hpre3 u hu).2.2.2]; exact (hPost.succ_in_pre u hu).1
        · rw [(hout_cleared u hu).2.2.2]; exact List.nodup_nil
      mem_succ_iff := fun u w ↦ by
        by_cases hu : InPrefix st2.bfs st2.p u
        · rw [(hpre3 u hu).2.2.2, (hPost.succ_in_pre u hu).2.1 w]
          constructor
          · intro ⟨hw, hpw⟩; exact (hpre3 w hw).1.trans hpw
          · intro hpw
            have hw : InPrefix st2.bfs st2.p w := by
              by_contra hnot; rw [(hout_cleared w hnot).1] at hpw; cases hpw
            exact ⟨hw, (hpre3 w hw).1.symm.trans hpw⟩
        · rw [(hout_cleared u hu).2.2.2]
          simp only [List.not_mem_nil, false_iff]
          intro hpw
          have hw : InPrefix st2.bfs st2.p w := by
            by_contra hnot; rw [(hout_cleared w hnot).1] at hpw; cases hpw
          rw [(hpre3 w hw).1] at hpw
          exact hu (hPost.pred_prefix_spec w u hw hpw).2.1
      succ_sorted := fun u ↦ by
        by_cases hu : InPrefix st2.bfs st2.p u
        · rw [(hpre3 u hu).2.2.2]
          exact isChain_imp_of_mem (hPost.succ_in_pre u hu).2.2
            fun a ha b hb ⟨ia, ib, hia, hib, hlt⟩ ↦
              ⟨ia, ib, (hpre3 a ((hPost.succ_in_pre u hu).2.1 a |>.mp ha).1).2.2.1.trans hia,
                (hpre3 b ((hPost.succ_in_pre u hu).2.1 b |>.mp hb).1).2.2.1.trans hib, hlt⟩
        · rw [(hout_cleared u hu).2.2.2]; exact List.IsChain.nil }
  change ValidBFSState (delEdge G x y) r st3.bfs ∧
    st3.bfs.bfsRevInt.length ≤ S₀.bfsRevInt.length ∧
    st3.work.preScanVisited = pre.work.preScanVisited ∧
    st3.work.preScanEdges = pre.work.preScanEdges ∧
    st3.work.preScanVertices = pre.work.preScanVertices ∧
    st3.work.sweepParentsVisited ≤ st3.bfs.bfsRevInt.length ∧
    st3.work.sweepEmitted ≤ st3.bfs.bfsRevInt.length ∧
    st3.work.cleanupRemoved ≤ S₀.bfsRevInt.length
  refine ⟨hval, by have := hPost.p_le_revLen; have := hPost.revLen_eq; omega,
    hpv3.trans hPost.work_pre_eq.1, hpe3.trans hPost.work_pre_eq.2.1,
    hps3.trans hPost.work_pre_eq.2.2.1,
    by rw [hsp3, hlen3]; exact hPost.parents_le,
    by rw [hse3, hlen3]; exact hPost.emitted_le,
    by rw [hcl3, hrev_filter, hPost.work_pre_eq.2.2.2]
       have := hPost.p_add_unreach; have := hPost.revLen_eq; omega⟩

end DecLoop

end

end Papers.arxiv_2604_12370
