module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Chubet, Niyathi Kukkapalli, Anvi
   Kudaraya, Donald R. Sheehy, "Product Range Search Problem", arXiv:2603.22500,
   https://arxiv.org/abs/2603.22500. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22500.MergeProof

import Mathlib.Tactic

/-!
# Candidate Transitions for the Local-Maximum Dual-Tree Merge

Completes invariant preservation (`mergeStep_inv`) across the candidate-reblocking and
candidate-placement branches of `MergeState.mergeStep`.

## Main results

- `mergeStep_inv_cand_block`: popping a blocked candidate preserves `MergeInv`.
- `mergeStep_inv_cand_place`: popping an unblocked candidate places it and preserves `MergeInv`.
- `mergeStep_inv`: every ready-node pop in `mergeStep` preserves `MergeInv`.
-/

public section

namespace Papers.arxiv_2603_22500

/-! ### Branch 2: Blocked candidate reblocking preserves `MergeInv` -/

/-- Branch 2 of `mergeStep_inv`: popping a blocked candidate node preserves `MergeInv`. -/
public theorem mergeStep_inv_cand_block {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st)
    (hkFloor_dist : ∀ a, (a ∈ S₁ ∨ a ∈ S₂) → ∀ b, (b ∈ S₁ ∨ b ∈ S₂) → a ≠ b →
      kFloor ≤ Int.floor (Real.logb 2 (dist a b)))
    {uid : ℕ} {und : MergeNode P} {k : ℤ}
    (hact : uid ∈ st.active) (hdeg : st.inDeg uid = 0) (hnd : st.nodes uid = some und)
    (hkind : und.kind = .cand k)
    (hblock : ∃ vid ∈ st.outEdges uid, ∃ vnd ql,
      st.nodes vid = some vnd ∧ st.placedLvl vnd.pt = some ql ∧
      (k : WithTop ℤ) ≤ ql ∧ dist und.pt vnd.pt < (2 : ℝ) ^ k) :
    MergeInv T₁ T₂ kFloor (st.mergeStep uid und) := by
  classical
  obtain ⟨bPt, bl, hplb, hk_bl, hdist_b, hmin_b, hstep⟩ :=
    mergeStep_cand_block st uid und k hkind hblock
  dsimp only at hstep
  set nbrs := st.outEdges uid
  set y := und.pt
  set kStar : ℤ := Int.floor (Real.logb 2 (dist y bPt))
  set idC := st.nextId
  set nC : MergeNode P := ⟨idC, y, 8 * (2 : ℝ) ^ kStar, .cand kStar⟩
  set st1 : MergeState P :=
    { st with
      nextId := st.nextId + 1
      nodes := fun id ↦ if id = idC then some nC else st.nodes id
      active := insert idC (st.active.erase uid)
      outEdges := fun id ↦ if id = idC then ∅ else st.outEdges id
      inDeg := fun id ↦
        if id = idC then 0 else if id ∈ nbrs then st.inDeg id - 1 else st.inDeg id
      steps := st.steps + (1 + nbrs.card)
      spawnParent := fun id ↦ if id = idC then some uid else st.spawnParent id
      poppedLog := (uid, nbrs.card) :: st.poppedLog
      lastBlocker := fun z ↦ if z = y then some (bPt, k) else st.lastBlocker z
      reblockLog := match st.lastBlocker y with
        | some _ => (y, k, bPt) :: st.reblockLog
        | none => st.reblockLog
      firstBlockLog := match st.lastBlocker y with
        | some _ => st.firstBlockLog
        | none => y :: st.firstBlockLog }
  set st2 := st1.connectToSet idC nC nbrs
  have hst2_eq : st.mergeStep uid und = st2 := hstep
  rw [hst2_eq]
  have hf := connectToSet_fields st1 idC nC nbrs
  have hnext : st2.nextId = st.nextId + 1 := hf.1
  have hnodes : st2.nodes = st1.nodes := hf.2.1
  have hact' : st2.active = st1.active := hf.2.2.1
  have hplvl : st2.placedLvl = st.placedLvl := hf.2.2.2.1
  have hppar : st2.placedPar = st.placedPar := hf.2.2.2.2.1
  have hpch : st2.placedCh = st.placedCh := hf.2.2.2.2.2.1
  have hsteps : st2.steps = st.steps + (1 + nbrs.card) := hf.2.2.2.2.2.2.1
  have hsp : st2.spawnParent = st1.spawnParent := hf.2.2.2.2.2.2.2.1
  have hplog : st2.poppedLog = (uid, nbrs.card) :: st.poppedLog := hf.2.2.2.2.2.2.2.2.1
  have hlb : st2.lastBlocker = st1.lastBlocker := hf.2.2.2.2.2.2.2.2.2.1
  have hrb : st2.reblockLog = st1.reblockLog := hf.2.2.2.2.2.2.2.2.2.2.1
  have hfb : st2.firstBlockLog = st1.firstBlockLog := hf.2.2.2.2.2.2.2.2.2.2.2
  have huid_lt : uid < st.nextId := inv.active_lt uid hact
  have hcs := inv.cand_spec uid und k hnd hkind
  have hrad_u : und.rad = 8 * (2 : ℝ) ^ k := hcs.1
  have hy_unpl : st.placedLvl y = none := inv.active_cand_unplaced uid hact und k hnd hkind
  have hy_ne_b : y ≠ bPt := fun h ↦ by rw [h, hplb] at hy_unpl; simp at hy_unpl
  have hd_pos : 0 < dist y bPt := dist_pos.2 hy_ne_b
  have h2kStar_le : (2 : ℝ) ^ kStar ≤ dist y bPt := by
    have hfl : (kStar : ℝ) ≤ Real.logb 2 (dist y bPt) := Int.floor_le _
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl
    rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos, Real.rpow_intCast] at h1
    exact h1
  have hd_lt_2kStar1 : dist y bPt < (2 : ℝ) ^ (kStar + 1) := by
    have h1 : Real.logb 2 (dist y bPt) < ((kStar + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos, Real.rpow_intCast] at h2
    exact h2
  have hkStar_lt : kStar < k := by
    have hlt : (2 : ℝ) ^ kStar < (2 : ℝ) ^ k := lt_of_le_of_lt h2kStar_le hdist_b
    by_contra hge; push Not at hge
    exact not_lt.2 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) hlt
  have hy_mem_union : y ∈ S₁ ∨ y ∈ S₂ := by
    rcases hcs.2.2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hb_mem_union : bPt ∈ S₁ ∨ bPt ∈ S₂ := inv.placed_mem bPt bl hplb
  have hkFloor_kStar : kFloor ≤ kStar := hkFloor_dist y hy_mem_union bPt hb_mem_union hy_ne_b
  have hteleC : dist nC.pt und.pt + nC.rad ≤ und.rad := by
    simp only [nC, y, dist_self, zero_add, hrad_u]
    have hle : (2 : ℝ) ^ kStar ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hkStar_lt.le
    linarith
  have hprC : MergeNode.prioLt nC und :=
    MergeNode.prioLt_of_rad_lt (by
      simp only [nC, hrad_u]
      have hlt : (2 : ℝ) ^ kStar < (2 : ℝ) ^ k :=
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hkStar_lt
      linarith)
  -- Graph wiring via 1 call to `connectToSet_graph_step`.
  have her := inv.erase_ready_graph hact hdeg
  have hst0_lt : ∀ v ∈ st.active.erase uid, v < st.nextId := fun v hv ↦
    inv.active_lt v (Finset.mem_of_mem_erase hv)
  have hst1_old : ∀ id < st.nextId,
      st1.nodes id = st.nodes id ∧ st1.outEdges id = st.outEdges id ∧
      st1.inDeg id = (if id ∈ nbrs then st.inDeg id - 1 else st.inDeg id) := fun id hid ↦ by
    have hne : id ≠ idC := by omega
    simp [st1, hne]
  have hg := connectToSet_graph_step st1 (st.active.erase uid) nbrs idC nC
    (fun h ↦ by have := hst0_lt idC h; omega) (inv.outEdges_sub_erase hact)
    (by simp [st1]) (by simp [st1]) (by simp [st1])
    (fun u hu hmem ↦ by
      rw [(hst1_old u (hst0_lt u hu)).2.1, her.1 u hu idC] at hmem
      have := hst0_lt idC hmem.1; omega)
    (fun v hv vnd hnv hdist ↦ by
      have hv_act : v ∈ st.active := Finset.mem_of_mem_erase hv
      have hv_ne : v ≠ uid := (Finset.mem_erase.1 hv).1
      rw [(hst1_old v (inv.active_lt v hv_act)).1] at hnv
      have hd_uv : dist und.pt vnd.pt ≤ und.rad + vnd.rad := by
        have htri := dist_triangle und.pt nC.pt vnd.pt
        rw [dist_comm und.pt nC.pt] at htri; linarith
      exact (inv.mem_outEdges_of_ready hact hdeg hnd hv_act hv_ne hnv hd_uv).2)
    (fun u hu v ↦ by
      rw [(hst1_old u (hst0_lt u hu)).2.1, her.1 u hu v]
      refine and_congr_right fun hv ↦ ?_
      rw [(hst1_old u (hst0_lt u hu)).1, (hst1_old v (hst0_lt v hv)).1])
    (fun v hv ↦ by
      rw [(hst1_old v (hst0_lt v hv)).2.2]
      exact (her.2 v hv).trans (by
        congr 1; ext u; simp only [Finset.mem_filter]
        exact and_congr_right fun hu ↦ by rw [(hst1_old u (hst0_lt u hu)).2.1]))
  -- Active tree nodes are identical between `st` and `st2`.
  have htree_same : ∀ id s bt,
      (id ∈ st2.active ∧ ∃ nd, st2.nodes id = some nd ∧ nd.kind = .tree s bt) ↔
      (id ∈ st.active ∧ ∃ nd, st.nodes id = some nd ∧ nd.kind = .tree s bt) := by
    intro id s bt
    rw [hact', hnodes]
    constructor
    · rintro ⟨hid, nd, hnd', hk'⟩
      simp only [st1, Finset.mem_insert, Finset.mem_erase] at hid
      rcases hid with rfl | ⟨_, hid_old⟩
      · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
        rw [← hnd'] at hk'; simp [nC] at hk'
      · rw [(hst1_old id (inv.active_lt id hid_old)).1] at hnd'
        exact ⟨hid_old, nd, hnd', hk'⟩
    · rintro ⟨hid, nd, hnd', hk'⟩
      have hne : id ≠ uid := by
        intro h; subst h; rw [hnd] at hnd'
        have := Option.some.inj hnd'; subst this; rw [hkind] at hk'; simp at hk'
      exact ⟨by simp [st1, hne, hid], nd,
        by rw [(hst1_old id (inv.active_lt id hid)).1]; exact hnd', hk'⟩
  have htree_cnt_eq : ∀ side, activeTreeCount st2 side = activeTreeCount st side := by
    intro side
    rw [activeTreeCount_eq, activeTreeCount_eq]
    congr 1; ext id; simp only [Finset.mem_filter, hact', hnodes]
    by_cases hC : id = idC
    · subst hC
      have hna : idC ∉ st.active := fun h ↦ by have := inv.active_lt idC h; omega
      simp [st1, nC, hna]
    · by_cases hu : id = uid
      · rw [hu]
        have hnot : ¬ (match st.nodes uid with
            | some ⟨_, _, _, .tree s _⟩ => s = side | _ => false) := by
          cases und with | mk i pt rd kd =>
            simp only [hnd]; simp only at hkind; subst hkind; simp
        have hna' : uid ∉ st1.active := by simp [st1, show uid ≠ idC by omega]
        simp only [hna', false_and, false_iff, not_and]
        intro _; exact hnot
      · simp [st1, hC, hu]
  -- Helper: no other active candidate besides `idC` has center `y`.
  have hother_cand_ne : ∀ id ∈ st.active.erase uid, ∀ nd k',
      st.nodes id = some nd → nd.kind = .cand k' → nd.pt ≠ y := by
    intro id hid nd k' hnd' hk' hpt
    have hid_ne : id ≠ uid := (Finset.mem_erase.1 hid).1
    have hid_act : id ∈ st.active := Finset.mem_of_mem_erase hid
    exact hid_ne (inv.active_cand_inj id hid_act uid hact nd und k' k hnd' hnd hk' hkind hpt)
  -- Minimality of `bPt` among all placed points of level `≥ k` (hence also `≥ k + 1`).
  have hbPt_min : ∀ q lq, st.placedLvl q = some lq → (k : WithTop ℤ) ≤ lq →
      dist y bPt ≤ dist y q := by
    intro q lq hplq hk_lq
    by_contra hlt; push Not at hlt
    have hlt_2k : dist y q < (2 : ℝ) ^ k := lt_trans hlt hdist_b
    obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ := inv.placed_has_active_tree q lq hplq
    have hrad_t : 0 ≤ tnd.rad := by
      have hts := inv.tree_sub tid tnd s bt htnd htk
      rw [hts.2.1]; cases s
      · exact (subtree_spec T₂ (by simpa using hts.2.2)).2.2.1
      · exact (subtree_spec T₁ (by simpa using hts.2.2)).2.2.1
    have hne : tid ≠ uid := by
      intro h; subst h; rw [hnd] at htnd
      have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
    have hdist_le : dist und.pt tnd.pt ≤ und.rad + tnd.rad := by
      rw [htpt, hrad_u]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      linarith
    have hmem := (inv.mem_outEdges_of_ready hact hdeg hnd htid hne htnd hdist_le).2
    have hle := hmin_b tid hmem tnd lq htnd (htpt ▸ hplq) hk_lq (htpt ▸ hlt_2k)
    rw [htpt] at hle; linarith
  -- Construct `MergeInv` for `st2`.
  refine
    { nodes_dom := fun id ↦ by
        rw [hnext, hnodes]; dsimp [st1]
        split_ifs with hC
        · simp [hC, idC]
        · rw [← inv.nodes_dom id]; omega
      nodes_id := fun id nd h ↦ by
        rw [hnodes] at h; dsimp [st1] at h
        split_ifs at h with hC
        · subst hC; exact (Option.some.inj h).symm ▸ rfl
        · exact inv.nodes_id id nd h
      active_lt := fun id hid ↦ by
        rw [hnext]; rw [hact'] at hid
        simp only [st1, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | ⟨_, h⟩
        · omega
        · have := inv.active_lt id h; omega
      tree_sub := fun id nd s bt hnd' hk' ↦ by
        rw [hnodes] at hnd'; dsimp [st1] at hnd'
        split_ifs at hnd' with hC
        · have := Option.some.inj hnd'; subst this; simp [nC] at hk'
        · exact inv.tree_sub id nd s bt hnd' hk'
      active_tree_part₁ := fun x hx ↦ by
        obtain ⟨id0, ⟨hid0, nd0, bt0, hnd0, hk0, hx0⟩, huniq⟩ := inv.active_tree_part₁ x hx
        have h1 := (htree_same id0 true bt0).2 ⟨hid0, nd0, hnd0, hk0⟩
        refine ⟨id0, ⟨h1.1, by
          obtain ⟨nd1, hnd1, hk1⟩ := h1.2; exact ⟨nd1, bt0, hnd1, hk1, hx0⟩⟩, ?_⟩
        rintro id ⟨hid, nd, bt, hnd', hk', hx'⟩
        have h2 := (htree_same id true bt).1 ⟨hid, nd, hnd', hk'⟩
        obtain ⟨nd2, hnd2, hk2⟩ := h2.2
        exact huniq id ⟨h2.1, nd2, bt, hnd2, hk2, hx'⟩
      active_tree_part₂ := fun x hx ↦ by
        obtain ⟨id0, ⟨hid0, nd0, bt0, hnd0, hk0, hx0⟩, huniq⟩ := inv.active_tree_part₂ x hx
        have h1 := (htree_same id0 false bt0).2 ⟨hid0, nd0, hnd0, hk0⟩
        refine ⟨id0, ⟨h1.1, by
          obtain ⟨nd1, hnd1, hk1⟩ := h1.2; exact ⟨nd1, bt0, hnd1, hk1, hx0⟩⟩, ?_⟩
        rintro id ⟨hid, nd, bt, hnd', hk', hx'⟩
        have h2 := (htree_same id false bt).1 ⟨hid, nd, hnd', hk'⟩
        obtain ⟨nd2, hnd2, hk2⟩ := h2.2
        exact huniq id ⟨h2.1, nd2, bt, hnd2, hk2, hx'⟩
      placed_mem := by rw [hplvl]; exact inv.placed_mem
      placed_root₁ := by rw [hplvl]; exact inv.placed_root₁
      placed_ne_top := by rw [hplvl]; exact inv.placed_ne_top
      placed_has_active_tree := fun x l hl ↦ by
        rw [hplvl] at hl
        obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ := inv.placed_has_active_tree x l hl
        have hne : tid ≠ uid := by
          intro h; subst h; rw [hnd] at htnd
          have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
        exact ⟨tid, by rw [hact']; simp [st1, hne, htid], tnd, s, bt,
          by rw [hnodes, (hst1_old tid (inv.active_lt tid htid)).1]; exact htnd, htk, htpt⟩
      cand_spec := fun id nd k' hnd' hk' ↦ by
        rw [hnodes] at hnd'; dsimp [st1] at hnd'
        split_ifs at hnd' with hC
        · have := Option.some.inj hnd'; subst this
          simp only [nC, MergeKind.cand.injEq] at hk'; subst hk'
          refine ⟨rfl, hkFloor_kStar, hcs.2.2.1, ?_⟩
          have hle_k : ((kStar - 1 : ℤ) : WithTop ℤ) ≤ ((k - 1 : ℤ) : WithTop ℤ) :=
            WithTop.coe_le_coe.2 (by omega)
          rcases hcs.2.2.2 with ⟨h1, hl1⟩ | ⟨h2, hl2⟩
          · exact Or.inl ⟨h1, hle_k.trans hl1⟩
          · exact Or.inr ⟨h2, hle_k.trans hl2⟩
        · exact inv.cand_spec id nd k' hnd' hk'
      active_cand_unplaced := fun id hid nd k' hnd' hk' ↦ by
        rw [hplvl]; rw [hact'] at hid; rw [hnodes] at hnd'
        simp only [st1, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | ⟨_, hid_old⟩
        · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd']; exact hy_unpl
        · rw [(hst1_old id (inv.active_lt id hid_old)).1] at hnd'
          exact inv.active_cand_unplaced id hid_old nd k' hnd' hk'
      active_cand_inj := fun id₁ h1 id₂ h2 nd₁ nd₂ k₁ k₂ hn1 hn2 hk1 hk2 hpt ↦ by
        rw [hact'] at h1 h2; rw [hnodes] at hn1 hn2
        simp only [st1, Finset.mem_insert, Finset.mem_erase] at h1 h2
        rcases h1 with rfl | ⟨hne1, h1o⟩
        · dsimp [st1] at hn1; simp only [↓reduceIte, Option.some.injEq] at hn1
          rcases h2 with rfl | ⟨hne2, h2o⟩
          · rfl
          · rw [(hst1_old id₂ (inv.active_lt id₂ h2o)).1] at hn2
            rw [← hn1] at hpt
            exact absurd hpt.symm (hother_cand_ne id₂ (Finset.mem_erase.2 ⟨hne2, h2o⟩) nd₂ k₂
              hn2 hk2)
        · rw [(hst1_old id₁ (inv.active_lt id₁ h1o)).1] at hn1
          rcases h2 with rfl | ⟨_, h2o⟩
          · dsimp [st1] at hn2; simp only [↓reduceIte, Option.some.injEq] at hn2
            rw [← hn2] at hpt
            exact absurd hpt (hother_cand_ne id₁ (Finset.mem_erase.2 ⟨hne1, h1o⟩) nd₁ k₁
              hn1 hk1)
          · rw [(hst1_old id₂ (inv.active_lt id₂ h2o)).1] at hn2
            exact inv.active_cand_inj id₁ h1o id₂ h2o nd₁ nd₂ k₁ k₂ hn1 hn2 hk1 hk2 hpt
      active_cand_has_tree := fun id hid nd k' hnd' hk' ↦ by
        rw [hact'] at hid; rw [hnodes] at hnd'
        simp only [st1, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | ⟨_, hid_old⟩
        · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd']
          obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ :=
            inv.active_cand_has_tree uid hact und k hnd hkind
          have hne : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          exact ⟨tid, by rw [hact']; simp [st1, hne, htid], tnd, s, bt,
            by rw [hnodes, (hst1_old tid (inv.active_lt tid htid)).1]; exact htnd, htk, htpt⟩
        · rw [(hst1_old id (inv.active_lt id hid_old)).1] at hnd'
          obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ :=
            inv.active_cand_has_tree id hid_old nd k' hnd' hk'
          have hne : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          exact ⟨tid, by rw [hact']; simp [st1, hne, htid], tnd, s, bt,
            by rw [hnodes, (hst1_old tid (inv.active_lt tid htid)).1]; exact htnd, htk, htpt⟩
      unblocked_cand_lvl := fun id hid nd k' hnd' hk' hlb' ↦ by
        rw [hlb] at hlb'; rw [hact'] at hid; rw [hnodes] at hnd'
        simp only [st1, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | ⟨hne, hid_old⟩
        · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd'] at hlb'; simp [st1, nC] at hlb'
        · rw [(hst1_old id (inv.active_lt id hid_old)).1] at hnd'
          have hpt_ne : nd.pt ≠ y :=
            hother_cand_ne id (Finset.mem_erase.2 ⟨hne, hid_old⟩) nd k' hnd' hk'
          have hlb_old : st.lastBlocker nd.pt = none := by simpa [st1, hpt_ne] using hlb'
          exact inv.unblocked_cand_lvl id hid_old nd k' hnd' hk' hlb_old
      point_status := fun x hx ↦ by
        rcases inv.point_status x hx with hpl | ⟨cid, hcid, cnd, k', hcnd, hck, hpt⟩ |
          ⟨tid, htid, tnd, s, p', r', sl', lt', rt', htnd, htk, hxmem, hxne⟩
        · exact Or.inl (by rw [hplvl]; exact hpl)
        · by_cases hcu : cid = uid
          · subst hcu; rw [hnd] at hcnd; have := Option.some.inj hcnd; subst this
            exact Or.inr (Or.inl ⟨idC, by rw [hact']; simp [st1], nC, kStar,
              by rw [hnodes]; simp [st1], rfl, hpt⟩)
          · exact Or.inr (Or.inl ⟨cid, by rw [hact']; simp [st1, hcu, hcid], cnd, k',
              by rw [hnodes, (hst1_old cid (inv.active_lt cid hcid)).1]; exact hcnd, hck, hpt⟩)
        · have htu : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          exact Or.inr (Or.inr ⟨tid, by rw [hact']; simp [st1, htu, htid], tnd, s, p', r', sl',
            lt', rt', by rw [hnodes, (hst1_old tid (inv.active_lt tid htid)).1]; exact htnd,
            htk, hxmem, hxne⟩)
      spawn_spec := fun id nd pid hnd' hsp' ↦ by
        rw [hnodes] at hnd'; rw [hsp] at hsp'; dsimp [st1] at hnd' hsp'
        by_cases hC : id = idC
        · subst hC; simp only [↓reduceIte, Option.some.injEq] at hnd' hsp'
          subst hnd'; subst hsp'
          have huid_na : uid ∉ st2.active := by
            rw [hact']; simp [st1, show uid ≠ idC by omega]
          exact ⟨huid_lt, huid_na, und, by rw [hnodes, (hst1_old uid huid_lt).1]; exact hnd,
            hteleC, hprC⟩
        · simp only [hC, ↓reduceIte] at hnd' hsp'
          obtain ⟨hplt, hpna, pnd, hnp, htele, hpr⟩ := inv.spawn_spec id nd pid hnd' hsp'
          have hid_lt : id < st.nextId := (inv.nodes_dom id).2 (by simp [hnd'])
          have hpid_lt : pid < st.nextId := lt_trans hplt hid_lt
          have hpna' : pid ∉ st2.active := by
            rw [hact']; simp [st1, show pid ≠ idC by omega, hpna]
          exact ⟨hplt, hpna', pnd, by rw [hnodes, (hst1_old pid hpid_lt).1]; exact hnp, htele, hpr⟩
      spawn_some := fun id h3 hlt ↦ by
        rw [hnext] at hlt; rw [hsp]; dsimp [st1]
        split_ifs
        · simp
        · exact inv.spawn_some id h3 (by omega)
      outEdges_iff := by rw [hact']; exact hg.1
      inDeg_eq := by rw [hact']; exact hg.2.1
      past_pop_prio := past_pop_prio_step inv hact hdeg hnd
        (fun id hid ↦ by rw [hnodes]; exact (hst1_old id hid).1)
        (fun p hlt hna ↦ by
          rw [hnext] at hlt; rw [hact'] at hna
          simp only [st1, Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hna
          by_cases hpu : p = uid
          · exact Or.inl hpu
          · exact Or.inr ⟨by omega, fun h ↦ hna.2 hpu h⟩)
        (fun v hv ↦ by
          rw [hact'] at hv; simp only [st1, Finset.mem_insert] at hv
          rcases hv with rfl | hv0
          · exact Or.inr ⟨nC, by rw [hnodes]; simp [st1], hteleC, hprC⟩
          · exact Or.inl hv0)
      placed_parent_spec := by rw [hplvl, hppar]; exact inv.placed_parent_spec
      placed_packing := by rw [hplvl]; exact inv.placed_packing
      placed_ch_nodup := by rw [hpch]; exact inv.placed_ch_nodup
      placed_ch_mem := by rw [hpch, hplvl, hppar]; exact inv.placed_ch_mem
      placed_ch_sorted := by rw [hpch, hplvl]; exact inv.placed_ch_sorted
      steps_eq := by rw [hsteps, hplog, List.map_cons, List.sum_cons, inv.steps_eq]; omega
      lastBlocker_spec := fun z a kPrev hlb' ↦ by
        rw [hlb] at hlb'; dsimp [st1] at hlb'
        by_cases hzy : z = y
        · subst hzy; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlb'
          rcases hlb' with ⟨rfl, rfl⟩
          obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ :=
            inv.active_cand_has_tree uid hact und k hnd hkind
          have htu : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          refine ⟨hy_ne_b,
            ⟨tid, by rw [hact']; simp [st1, htu, htid], tnd, s, bt,
              by rw [hnodes, (hst1_old tid (inv.active_lt tid htid)).1]; exact htnd, htk, htpt⟩,
            ⟨bl, by rw [hplvl]; exact hplb, hk_bl⟩, hdist_b, hcs.2.2.2,
            ⟨uid, by rw [hnext]; omega, by rw [hact']; simp [st1, show uid ≠ idC by omega],
              und, by rw [hnodes, (hst1_old uid huid_lt).1]; exact hnd, rfl, hkind, hrad_u⟩,
            ?_, ?_⟩
          · intro cid hcid cnd k' hcnd hck hpt
            rw [hact'] at hcid; rw [hnodes] at hcnd
            simp only [st1, Finset.mem_insert, Finset.mem_erase] at hcid
            rcases hcid with rfl | ⟨hne, hc_old⟩
            · dsimp [st1] at hcnd; simp only [↓reduceIte, Option.some.injEq] at hcnd
              rw [← hcnd] at hck; exact (MergeKind.cand.inj hck).symm
            · rw [(hst1_old cid (inv.active_lt cid hc_old)).1] at hcnd
              exact absurd hpt (hother_cand_ne cid (Finset.mem_erase.2 ⟨hne, hc_old⟩) cnd k'
                hcnd hck)
          · intro q lq hplq hle
            rw [hplvl] at hplq
            have hk_lq : (k : WithTop ℤ) ≤ lq :=
              (WithTop.coe_le_coe.2 (by omega)).trans hle
            exact hbPt_min q lq hplq hk_lq
        · simp only [hzy, ↓reduceIte] at hlb'
          obtain ⟨hne, ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩, h1, h2, h3,
            ⟨pid, hplt, hpna, pnd, hnp, hppt, hpk, hprad⟩, h4, h5⟩ :=
            inv.lastBlocker_spec z a kPrev hlb'
          have htu : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          refine ⟨hne,
            ⟨tid, by rw [hact']; simp [st1, htu, htid], tnd, s, bt,
              by rw [hnodes, (hst1_old tid (inv.active_lt tid htid)).1]; exact htnd, htk, htpt⟩,
            by rw [hplvl]; exact h1, h2, h3,
            ⟨pid, by rw [hnext]; omega, by rw [hact']; simp [st1, show pid ≠ idC by omega, hpna],
              pnd, by rw [hnodes, (hst1_old pid hplt).1]; exact hnp, hppt, hpk, hprad⟩,
            ?_, by rw [hplvl]; exact h5⟩
          intro cid hcid cnd k' hcnd hck hpt
          rw [hact'] at hcid; rw [hnodes] at hcnd
          simp only [st1, Finset.mem_insert, Finset.mem_erase] at hcid
          rcases hcid with rfl | ⟨_, hc_old⟩
          · dsimp [st1] at hcnd; simp only [↓reduceIte, Option.some.injEq] at hcnd
            rw [← hcnd] at hpt; exact absurd hpt.symm hzy
          · rw [(hst1_old cid (inv.active_lt cid hc_old)).1] at hcnd
            exact h4 cid hc_old cnd k' hcnd hck hpt
      firstBlockLog_nodup := by
        rw [hfb]; dsimp [st1]
        cases hly : st.lastBlocker y with
        | some _ => exact inv.firstBlockLog_nodup
        | none =>
          rw [List.nodup_cons]
          refine ⟨fun hmem ↦ (inv.firstBlockLog_mem y).1 hmem hly, inv.firstBlockLog_nodup⟩
      firstBlockLog_mem := fun z ↦ by
        rw [hfb, hlb]; dsimp [st1]
        cases hly : st.lastBlocker y with
        | some _ =>
          by_cases hzy : z = y
          · subst hzy; simp [inv.firstBlockLog_mem y, hly]
          · simp [hzy, inv.firstBlockLog_mem z]
        | none =>
          by_cases hzy : z = y
          · subst hzy; simp
          · simp [hzy, inv.firstBlockLog_mem z]
      firstBlockLog_sub := fun z hz ↦ by
        rw [hfb] at hz; dsimp [st1] at hz
        cases hly : st.lastBlocker y with
        | some _ => rw [hly] at hz; exact inv.firstBlockLog_sub z hz
        | none =>
          rw [hly, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hy_mem_union
          · exact inv.firstBlockLog_sub z hz'
      reblockLog_nodup := by
        rw [hrb]; dsimp [st1]
        cases hly : st.lastBlocker y with
        | none => exact inv.reblockLog_nodup
        | some _ =>
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, inv.reblockLog_nodup⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨⟨y', k', b'⟩, hmem', heq⟩ := hmem
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨hy', hk'⟩
          rw [hy', hk'] at hmem'
          have hlt := inv.reblockLog_lt_active y k b' hmem' uid hact und k hnd hkind rfl
          omega
      reblockLog_lt_active := fun z k' b' hmem cid hcid cnd k2 hcnd hck hpt ↦ by
        rw [hrb] at hmem; dsimp [st1] at hmem
        rw [hact'] at hcid; rw [hnodes] at hcnd
        simp only [st1, Finset.mem_insert, Finset.mem_erase] at hcid
        have hcase : (z = y ∧ k' = k ∧ b' = bPt) ∨ (z, k', b') ∈ st.reblockLog := by
          cases hly : st.lastBlocker y with
          | none => rw [hly] at hmem; exact Or.inr hmem
          | some _ =>
            rw [hly, List.mem_cons] at hmem
            rcases hmem with heq | hm
            · simp only [Prod.mk.injEq] at heq; exact Or.inl heq
            · exact Or.inr hm
        rcases hcase with ⟨rfl, rfl, rfl⟩ | hm_old
        · rcases hcid with rfl | ⟨hne, hc_old⟩
          · dsimp [st1] at hcnd; simp only [↓reduceIte, Option.some.injEq] at hcnd
            rw [← hcnd] at hck
            have := MergeKind.cand.inj hck; subst this; exact hkStar_lt
          · rw [(hst1_old cid (inv.active_lt cid hc_old)).1] at hcnd
            exact absurd hpt (hother_cand_ne cid (Finset.mem_erase.2 ⟨hne, hc_old⟩) cnd k2
              hcnd hck)
        · rcases hcid with rfl | ⟨_, hc_old⟩
          · dsimp [st1] at hcnd; simp only [↓reduceIte, Option.some.injEq] at hcnd
            rw [← hcnd] at hck hpt
            have hk2 : k2 = kStar := (MergeKind.cand.inj hck).symm
            subst hk2
            have hlt := inv.reblockLog_lt_active z k' b' hm_old uid hact und k hnd hkind hpt
            omega
          · rw [(hst1_old cid (inv.active_lt cid hc_old)).1] at hcnd
            exact inv.reblockLog_lt_active z k' b' hm_old cid hc_old cnd k2 hcnd hck hpt
      reblockLog_spec := fun z k' b' hmem ↦ by
        rw [hrb] at hmem; dsimp [st1] at hmem
        cases hly : st.lastBlocker y with
        | none =>
          rw [hly] at hmem
          obtain ⟨hlb_ne, hrest⟩ := inv.reblockLog_spec z k' b' hmem
          refine ⟨?_, by rw [hplvl]; exact hrest⟩
          rw [hlb]; dsimp [st1]; split_ifs
          · simp
          · exact hlb_ne
        | some p =>
          rw [hly, List.mem_cons] at hmem
          rcases hmem with heq | hm_old
          · simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨hz_eq, hk'_eq, hb'_eq⟩
            rw [hz_eq, hk'_eq, hb'_eq]
            rcases p with ⟨a, kPrev⟩
            obtain ⟨hne_a, _, ⟨la, hpla, hkPrev_la⟩, hd_ya_lt, hy_old, _, hk_fl, ha_min⟩ :=
              inv.lastBlocker_spec y a kPrev hly
            have hk_eq : k = Int.floor (Real.logb 2 (dist y a)) :=
              hk_fl uid hact und k hnd hkind rfl
            have hd_ya_pos : 0 < dist y a := dist_pos.2 hne_a
            have h2k_le_ya : (2 : ℝ) ^ k ≤ dist y a := by
              have hfl : (k : ℝ) ≤ Real.logb 2 (dist y a) := by rw [hk_eq]; exact Int.floor_le _
              have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl
              rw [Real.rpow_logb (by norm_num) (by norm_num) hd_ya_pos, Real.rpow_intCast] at h1
              exact h1
            have hya_lt_2k1 : dist y a < (2 : ℝ) ^ (k + 1) := by
              have h1 : Real.logb 2 (dist y a) < ((k + 1 : ℤ) : ℝ) := by
                push_cast; rw [hk_eq]; exact Int.lt_floor_add_one _
              have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
              rw [Real.rpow_logb (by norm_num) (by norm_num) hd_ya_pos, Real.rpow_intCast] at h2
              exact h2
            have hk_lt_prev : k < kPrev := by
              have hlt : (2 : ℝ) ^ k < (2 : ℝ) ^ kPrev := lt_of_le_of_lt h2k_le_ya hd_ya_lt
              by_contra hge; push Not at hge
              exact not_lt.2 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) hlt
            refine ⟨by rw [hlb]; simp [st1], ?_, hdist_b, ?_⟩
            · have hk_le_prev : (k : WithTop ℤ) ≤ ((kPrev - 1 : ℤ) : WithTop ℤ) :=
                WithTop.coe_le_coe.2 (by omega)
              rcases hy_old with ⟨h1, hl1⟩ | ⟨h2, hl2⟩
              · exact Or.inl ⟨h1, hk_le_prev.trans hl1⟩
              · exact Or.inr ⟨h2, hk_le_prev.trans hl2⟩
            · -- Prove `bl < k + 2`, so `bl = kb ∈ {k, k + 1}`.
              have hbl_lt : bl < ((k + 2 : ℤ) : WithTop ℤ) := by
                by_contra hge; push Not at hge
                by_cases hhi : ((kPrev + 1 : ℤ) : WithTop ℤ) ≤ bl
                · have hle := ha_min bPt bl hplb hhi
                  linarith
                · push Not at hhi
                  cases hbl_c : bl with
                  | top => exact not_lt.2 le_top (hbl_c ▸ hhi)
                  | coe kb =>
                    rw [hbl_c] at hge hhi hplb
                    have hkb_ge : k + 2 ≤ kb := WithTop.coe_le_coe.1 hge
                    have hkb_le : kb ≤ kPrev := by
                      have := WithTop.coe_lt_coe.1 hhi; omega
                    have hb_ne_a : bPt ≠ a := fun h ↦ by rw [h] at hdist_b; linarith
                    have hkb_la : (kb : WithTop ℤ) ≤ la :=
                      (WithTop.coe_le_coe.2 hkb_le).trans hkPrev_la
                    have hpack := inv.placed_packing bPt (kb : WithTop ℤ) a la hplb hpla hb_ne_a
                      kb le_rfl hkb_la
                    have h4le : 4 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ kb := by
                      have h1 : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ kb :=
                        zpow_le_zpow_right₀ (by norm_num) hkb_ge
                      rw [zpow_add₀ (by norm_num)] at h1; norm_num at h1; linarith
                    have htri := dist_triangle bPt y a
                    rw [dist_comm bPt y] at htri
                    rw [zpow_add_one₀ (by norm_num)] at hya_lt_2k1
                    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
                    linarith
              cases hbl_c : bl with
              | top => exact absurd (hbl_c ▸ hbl_lt) (not_lt.2 le_top)
              | coe kb =>
                rw [hbl_c] at hk_bl hbl_lt hplb
                have h1 := WithTop.coe_le_coe.1 hk_bl
                have h2 := WithTop.coe_lt_coe.1 hbl_lt
                exact ⟨kb, by rw [hplvl]; exact hplb, by omega⟩
          · obtain ⟨hlb_ne, hrest⟩ := inv.reblockLog_spec z k' b' hm_old
            refine ⟨?_, by rw [hplvl]; exact hrest⟩
            rw [hlb]; dsimp [st1]; split_ifs
            · simp
            · exact hlb_ne
      popped_count_eq := by
        rw [hplog, List.length_cons, htree_cnt_eq true, htree_cnt_eq false, inv.popped_count_eq]
        have hpl_eq : placedNonRootCount S₁ S₂ T₁.root st2 =
            placedNonRootCount S₁ S₂ T₁.root st := by
          rw [placedNonRootCount_eq, placedNonRootCount_eq, hplvl]
        rw [hpl_eq, hfb, hrb]; dsimp [st1]
        cases hly : st.lastBlocker y <;> simp <;> omega
      level_coverage_status := fun z lvl hz ↦ by
        rcases inv.level_coverage_status z lvl hz with h1 |
          ⟨cid, hcid, cnd, k', hcnd, hck, hpt, hk⟩ |
          ⟨tid, htid, tnd, s, bt, htnd, htk, hzmem, hzne, hrad, hdist⟩
        · exact Or.inl (by rw [hplvl]; exact h1)
        · by_cases hcu : cid = uid
          · subst hcu; rw [hnd] at hcnd; have := Option.some.inj hcnd; subst this
            rw [hkind] at hck; have := MergeKind.cand.inj hck; subst this
            by_cases hlk : lvl ≤ kStar
            · exact Or.inr (Or.inl ⟨idC, by rw [hact']; simp [st1], nC, kStar,
                by rw [hnodes]; simp [st1], rfl, hpt, hlk⟩)
            · push Not at hlk
              refine Or.inl ⟨bPt, bl, by rw [hplvl]; exact hplb,
                (WithTop.coe_le_coe.2 hk).trans hk_bl, ?_⟩
              have hpow : (2 : ℝ) ^ (kStar + 1) ≤ (2 : ℝ) ^ lvl :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              rw [← hpt]; linarith
          · exact Or.inr (Or.inl ⟨cid, by rw [hact']; simp [st1, hcu, hcid], cnd, k',
              by rw [hnodes, (hst1_old cid (inv.active_lt cid hcid)).1]; exact hcnd, hck, hpt, hk⟩)
        · have htu : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          exact Or.inr (Or.inr ⟨tid, by rw [hact']; simp [st1, htu, htid], tnd, s, bt,
            by rw [hnodes, (hst1_old tid (inv.active_lt tid htid)).1]; exact htnd, htk,
            hzmem, hzne, hrad, hdist⟩)
      placed_from_popped_cand := fun c kc hl ↦ by
        rw [hplvl] at hl
        obtain ⟨pid, hplt, hpna, pnd, hnp, hppt, hpk, hprad⟩ :=
          inv.placed_from_popped_cand c kc hl
        exact ⟨pid, by rw [hnext]; omega, by rw [hact']; simp [st1, show pid ≠ idC by omega, hpna],
          pnd, by rw [hnodes, (hst1_old pid hplt).1]; exact hnp, hppt, hpk, hprad⟩
      spawn_tree_child := fun id hid nd s bt pid hnd' hk' hsp' ↦ by
        rw [hact'] at hid; rw [hnodes] at hnd'; rw [hsp] at hsp'
        simp only [st1, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | ⟨_, hid_old⟩
        · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nC] at hk'
        · have hid_lt : id < st.nextId := inv.active_lt id hid_old
          rw [(hst1_old id hid_lt).1] at hnd'
          have hsp_old : st.spawnParent id = some pid := by
            simpa [st1, show id ≠ idC by omega] using hsp'
          obtain ⟨pnd, pbt, hnp, hpk, rest⟩ :=
            inv.spawn_tree_child id hid_old nd s bt pid hnd' hk' hsp_old
          have hplt : pid < st.nextId := (inv.nodes_dom pid).2 (by simp [hnp])
          exact ⟨pnd, pbt, by rw [hnodes, (hst1_old pid hplt).1]; exact hnp, hpk, rest⟩
      spawn_cand_lvl := fun id hid nd k' pid hnd' hk' hsp' ↦ by
        rw [hact'] at hid; rw [hnodes] at hnd'; rw [hsp] at hsp'
        simp only [st1, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | ⟨_, hid_old⟩
        · dsimp [st1] at hnd' hsp'; simp only [↓reduceIte, Option.some.injEq] at hnd' hsp'
          subst hnd'; subst hsp'
          refine ⟨und, by rw [hnodes, (hst1_old uid huid_lt).1]; exact hnd, ?_⟩
          rcases hcs.2.2.2 with ⟨hy1, hl1⟩ | ⟨hy2, hl2⟩
          · refine Or.inl ⟨hy1, fun l hl ↦ ?_⟩
            rw [hl] at hl1
            have hk_le : k - 1 ≤ l := WithTop.coe_le_coe.1 hl1
            have h1 : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ l := zpow_le_zpow_right₀ (by norm_num) hk_le
            have h2 : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
              rw [← zpow_add_one₀ (by norm_num)]; congr 1; omega
            rw [hrad_u]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
            linarith
          · refine Or.inr ⟨hy2, fun l hl ↦ ?_⟩
            rw [hl] at hl2
            have hk_le : k - 1 ≤ l := WithTop.coe_le_coe.1 hl2
            have h1 : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ l := zpow_le_zpow_right₀ (by norm_num) hk_le
            have h2 : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
              rw [← zpow_add_one₀ (by norm_num)]; congr 1; omega
            rw [hrad_u]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
            linarith
        · have hid_lt : id < st.nextId := inv.active_lt id hid_old
          rw [(hst1_old id hid_lt).1] at hnd'
          have hsp_old : st.spawnParent id = some pid := by
            simpa [st1, show id ≠ idC by omega] using hsp'
          obtain ⟨pnd, hnp, rest⟩ :=
            inv.spawn_cand_lvl id hid_old nd k' pid hnd' hk' hsp_old
          have hplt : pid < st.nextId := (inv.nodes_dom pid).2 (by simp [hnp])
          exact ⟨pnd, by rw [hnodes, (hst1_old pid hplt).1]; exact hnp, rest⟩ }

/-! ### Branch 3: Unblocked candidate placement preserves `MergeInv` -/

/-- Branch 3 of `mergeStep_inv`: popping an unblocked candidate node places it and preserves
`MergeInv`. -/
public theorem mergeStep_inv_cand_place {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hdisj : Disjoint S₁ S₂)
    {uid : ℕ} {und : MergeNode P} {k : ℤ}
    (hact : uid ∈ st.active) (hdeg : st.inDeg uid = 0) (hnd : st.nodes uid = some und)
    (hkind : und.kind = .cand k)
    (hnoblock : ∀ vid ∈ st.outEdges uid, ∀ vnd ql,
      st.nodes vid = some vnd → st.placedLvl vnd.pt = some ql →
      (k : WithTop ℤ) ≤ ql → ¬ dist und.pt vnd.pt < (2 : ℝ) ^ k) :
    MergeInv T₁ T₂ kFloor (st.mergeStep uid und) := by
  classical
  have hpar := inv.exists_parent_cand hdisj hact hdeg hnd hkind
  obtain ⟨parPt, parLvl, hplp, hk_pl, hdist_p, hstep⟩ :=
    mergeStep_cand_place st uid und k hkind hnoblock hpar
  set y := und.pt
  set nbrs := st.outEdges uid
  set st' : MergeState P :=
    { st with
      active := st.active.erase uid
      inDeg := fun id ↦ if id ∈ nbrs then st.inDeg id - 1 else st.inDeg id
      steps := st.steps + (1 + nbrs.card)
      poppedLog := (uid, nbrs.card) :: st.poppedLog
      placedLvl := fun z ↦ if z = y then some (k : WithTop ℤ) else st.placedLvl z
      placedPar := fun z ↦ if z = y then parPt else st.placedPar z
      placedCh := fun z ↦ if z = parPt then st.placedCh z ++ [y] else st.placedCh z }
  have hst'_eq : st.mergeStep uid und = st' := hstep
  rw [hst'_eq]
  have huid_lt : uid < st.nextId := inv.active_lt uid hact
  have hcs := inv.cand_spec uid und k hnd hkind
  have hrad_u : und.rad = 8 * (2 : ℝ) ^ k := hcs.1
  have hy_ne_root₁ : y ≠ T₁.root := hcs.2.2.1
  have hy_unpl : st.placedLvl y = none := inv.active_cand_unplaced uid hact und k hnd hkind
  have hy_ne_par : y ≠ parPt := fun h ↦ by rw [h, hplp] at hy_unpl; simp at hy_unpl
  have hy_mem : y ∈ S₁ ∨ y ∈ S₂ := by
    rcases hcs.2.2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have her := inv.erase_ready_graph hact hdeg
  have hother_cand_ne : ∀ id ∈ st.active.erase uid, ∀ nd k',
      st.nodes id = some nd → nd.kind = .cand k' → nd.pt ≠ y := by
    intro id hid nd k' hnd' hk' hpt
    exact (Finset.mem_erase.1 hid).1
      (inv.active_cand_inj id (Finset.mem_of_mem_erase hid) uid hact nd und k' k hnd' hnd hk'
        hkind hpt)
  have htree_cnt_eq : ∀ side, activeTreeCount st' side = activeTreeCount st side := by
    intro side
    rw [activeTreeCount_eq, activeTreeCount_eq]
    congr 1; ext id; simp only [Finset.mem_filter, st', Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, ha⟩, h⟩; exact ⟨ha, h⟩
    · rintro ⟨ha, h⟩
      refine ⟨⟨?_, ha⟩, h⟩
      intro hu; rw [hu] at h
      cases und with | mk i pt rd kd =>
        simp only [hnd] at h; simp only at hkind; subst hkind; simp at h
  -- Packing of newly placed `y` against every already-placed point `q`.
  have hpack_y : ∀ q lq, st.placedLvl q = some lq → ∀ m : ℤ,
      (m : WithTop ℤ) ≤ (k : WithTop ℤ) → (m : WithTop ℤ) ≤ lq → (2 : ℝ) ^ m ≤ dist y q := by
    intro q lq hplq m hmk hmlq
    have hq_ne_y : q ≠ y := fun h ↦ by rw [h, hy_unpl] at hplq; simp at hplq
    by_cases hklq : (k : WithTop ℤ) ≤ lq
    · have hge : (2 : ℝ) ^ k ≤ dist y q := by
        by_contra hlt; push Not at hlt
        obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ := inv.placed_has_active_tree q lq hplq
        have hrad_t : 0 ≤ tnd.rad := by
          have hts := inv.tree_sub tid tnd s bt htnd htk
          rw [hts.2.1]; cases s
          · exact (subtree_spec T₂ (by simpa using hts.2.2)).2.2.1
          · exact (subtree_spec T₁ (by simpa using hts.2.2)).2.2.1
        have hne : tid ≠ uid := by
          intro h; subst h; rw [hnd] at htnd
          have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
        have hdist_le : dist und.pt tnd.pt ≤ und.rad + tnd.rad := by
          rw [htpt, hrad_u]
          have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          linarith
        have hmem := (inv.mem_outEdges_of_ready hact hdeg hnd htid hne htnd hdist_le).2
        exact hnoblock tid hmem tnd lq htnd (htpt ▸ hplq) hklq (htpt ▸ hlt)
      have hm_le : m ≤ k := WithTop.coe_le_coe.1 hmk
      exact (zpow_le_zpow_right₀ (by norm_num) hm_le).trans hge
    · push Not at hklq
      cases hlqc : lq with
      | top => exact absurd (hlqc ▸ hklq) (not_lt.2 le_top)
      | coe kq =>
        rw [hlqc] at hklq hplq hmlq
        have hkq_lt : kq < k := WithTop.coe_lt_coe.1 hklq
        have hm_le : m ≤ kq := WithTop.coe_le_coe.1 hmlq
        have hge : (2 : ℝ) ^ kq ≤ dist y q := by
          by_contra hlt; push Not at hlt
          obtain ⟨qid, hqlt, hqna, qnd, hnq, hqpt, _, hqrad⟩ :=
            inv.placed_from_popped_cand q kq hplq
          have hdist_le : dist qnd.pt und.pt ≤ qnd.rad + und.rad := by
            rw [hqpt, dist_comm, hqrad, hrad_u]
            have h1 : (0 : ℝ) < (2 : ℝ) ^ kq := by positivity
            have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            linarith
          have hpr := inv.past_pop_prio qid hqlt hqna uid hact qnd und hnq hnd hdist_le
          have hrad_le := MergeNode.prioLt_rad_le hpr
          rw [hrad_u, hqrad] at hrad_le
          have hpow : (2 : ℝ) ^ kq < (2 : ℝ) ^ k :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hkq_lt
          linarith
        exact (zpow_le_zpow_right₀ (by norm_num) hm_le).trans hge
  refine
    { nodes_dom := inv.nodes_dom
      nodes_id := inv.nodes_id
      active_lt := fun id hid ↦ inv.active_lt id (Finset.mem_of_mem_erase hid)
      tree_sub := inv.tree_sub
      active_tree_part₁ := fun x hx ↦ by
        obtain ⟨id0, ⟨hid0, nd0, bt0, hnd0, hk0, hx0⟩, huniq⟩ := inv.active_tree_part₁ x hx
        have h0u : id0 ≠ uid := by
          intro h; subst h; rw [hnd] at hnd0
          have := Option.some.inj hnd0; subst this; rw [hkind] at hk0; simp at hk0
        refine ⟨id0, ⟨Finset.mem_erase.2 ⟨h0u, hid0⟩, nd0, bt0, hnd0, hk0, hx0⟩, ?_⟩
        rintro id ⟨hid, rest⟩
        exact huniq id ⟨Finset.mem_of_mem_erase hid, rest⟩
      active_tree_part₂ := fun x hx ↦ by
        obtain ⟨id0, ⟨hid0, nd0, bt0, hnd0, hk0, hx0⟩, huniq⟩ := inv.active_tree_part₂ x hx
        have h0u : id0 ≠ uid := by
          intro h; subst h; rw [hnd] at hnd0
          have := Option.some.inj hnd0; subst this; rw [hkind] at hk0; simp at hk0
        refine ⟨id0, ⟨Finset.mem_erase.2 ⟨h0u, hid0⟩, nd0, bt0, hnd0, hk0, hx0⟩, ?_⟩
        rintro id ⟨hid, rest⟩
        exact huniq id ⟨Finset.mem_of_mem_erase hid, rest⟩
      placed_mem := fun x l hl ↦ by
        dsimp [st'] at hl; split_ifs at hl with hxy
        · exact hxy ▸ hy_mem
        · exact inv.placed_mem x l hl
      placed_root₁ := by
        dsimp [st']; simp only [hy_ne_root₁.symm, ↓reduceIte]; exact inv.placed_root₁
      placed_ne_top := fun x hx ↦ by
        dsimp [st'] at hx; split_ifs at hx with hxy
        · exact absurd (Option.some.inj hx) (WithTop.coe_ne_top)
        · exact inv.placed_ne_top x hx
      placed_has_active_tree := fun x l hl ↦ by
        dsimp [st'] at hl; split_ifs at hl with hxy
        · subst hxy
          obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ :=
            inv.active_cand_has_tree uid hact und k hnd hkind
          have htu : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          exact ⟨tid, Finset.mem_erase.2 ⟨htu, htid⟩, tnd, s, bt, htnd, htk, htpt⟩
        · obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ := inv.placed_has_active_tree x l hl
          have htu : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          exact ⟨tid, Finset.mem_erase.2 ⟨htu, htid⟩, tnd, s, bt, htnd, htk, htpt⟩
      cand_spec := inv.cand_spec
      active_cand_unplaced := fun id hid nd k' hnd' hk' ↦ by
        have hne : nd.pt ≠ y := hother_cand_ne id hid nd k' hnd' hk'
        dsimp [st']; simp only [hne, ↓reduceIte]
        exact inv.active_cand_unplaced id (Finset.mem_of_mem_erase hid) nd k' hnd' hk'
      active_cand_inj := fun id₁ h1 id₂ h2 ↦
        inv.active_cand_inj id₁ (Finset.mem_of_mem_erase h1) id₂ (Finset.mem_of_mem_erase h2)
      active_cand_has_tree := fun id hid nd k' hnd' hk' ↦ by
        obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ :=
          inv.active_cand_has_tree id (Finset.mem_of_mem_erase hid) nd k' hnd' hk'
        have htu : tid ≠ uid := by
          intro h; subst h; rw [hnd] at htnd
          have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
        exact ⟨tid, Finset.mem_erase.2 ⟨htu, htid⟩, tnd, s, bt, htnd, htk, htpt⟩
      unblocked_cand_lvl := fun id hid ↦ inv.unblocked_cand_lvl id (Finset.mem_of_mem_erase hid)
      point_status := fun x hx ↦ by
        rcases inv.point_status x hx with hpl | ⟨cid, hcid, cnd, k', hcnd, hck, hpt⟩ |
          ⟨tid, htid, tnd, s, p', r', sl', lt', rt', htnd, htk, hxmem, hxne⟩
        · refine Or.inl ?_; dsimp [st']; split_ifs
          · simp
          · exact hpl
        · by_cases hcu : cid = uid
          · subst hcu; rw [hnd] at hcnd; have := Option.some.inj hcnd; subst this
            exact Or.inl (by dsimp [st']; simp [y, hpt.symm])
          · exact Or.inr (Or.inl ⟨cid, Finset.mem_erase.2 ⟨hcu, hcid⟩, cnd, k', hcnd, hck, hpt⟩)
        · have htu : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          exact Or.inr (Or.inr ⟨tid, Finset.mem_erase.2 ⟨htu, htid⟩, tnd, s, p', r', sl',
            lt', rt', htnd, htk, hxmem, hxne⟩)
      spawn_spec := fun id nd pid hnd' hsp' ↦ by
        obtain ⟨hplt, hpna, rest⟩ := inv.spawn_spec id nd pid hnd' hsp'
        exact ⟨hplt, fun h ↦ hpna (Finset.mem_of_mem_erase h), rest⟩
      spawn_some := inv.spawn_some
      outEdges_iff := her.1
      inDeg_eq := her.2
      past_pop_prio := past_pop_prio_step inv hact hdeg hnd (fun _ _ ↦ rfl)
        (fun p hlt hna ↦ by
          dsimp [st'] at hna; simp only [Finset.mem_erase, not_and] at hna
          by_cases hpu : p = uid
          · exact Or.inl hpu
          · exact Or.inr ⟨hlt, hna hpu⟩)
        (fun v hv ↦ Or.inl hv)
      placed_parent_spec := fun x kx hl ↦ by
        dsimp [st'] at hl ⊢
        by_cases hxy : x = y
        · subst hxy; simp only [↓reduceIte, Option.some.injEq, WithTop.coe_inj] at hl ⊢
          subst hl
          exact ⟨hy_ne_root₁, parLvl, by simp only [hy_ne_par.symm, ↓reduceIte]; exact hplp,
            hk_pl, hdist_p⟩
        · simp only [hxy, ↓reduceIte] at hl ⊢
          obtain ⟨hxne, ql, hql, hlt1, hlt2⟩ := inv.placed_parent_spec x kx hl
          have hpar_ne : st.placedPar x ≠ y := fun h ↦ by rw [h, hy_unpl] at hql; simp at hql
          exact ⟨hxne, ql, by simp only [hpar_ne, ↓reduceIte]; exact hql, hlt1, hlt2⟩
      placed_packing := fun p lp q lq hp hq hpq m hmp hmq ↦ by
        dsimp [st'] at hp hq
        by_cases hpy : p = y
        · subst hpy
          simp only [↓reduceIte, Option.some.injEq] at hp; subst hp
          simp only [hpq.symm, ↓reduceIte] at hq
          exact hpack_y q lq hq m hmp hmq
        · simp only [hpy, ↓reduceIte] at hp
          by_cases hqy : q = y
          · subst hqy
            simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
            rw [dist_comm]; exact hpack_y p lp hp m hmq hmp
          · simp only [hqy, ↓reduceIte] at hq
            exact inv.placed_packing p lp q lq hp hq hpq m hmp hmq
      placed_ch_nodup := fun p ↦ by
        dsimp [st']; split_ifs with hp
        · rw [List.nodup_append]
          refine ⟨inv.placed_ch_nodup p, List.nodup_singleton y, fun c hc z hz hcz ↦ ?_⟩
          rw [List.mem_singleton] at hz; subst hz; subst hcz
          obtain ⟨⟨kc, hkc⟩, _⟩ := (inv.placed_ch_mem p y).1 hc
          rw [hy_unpl] at hkc; simp at hkc
        · exact inv.placed_ch_nodup p
      placed_ch_mem := fun p c ↦ by
        dsimp [st']
        by_cases hp : p = parPt <;> by_cases hcy : c = y
        · subst hp; subst hcy
          simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true, true_iff]
          exact ⟨⟨k, rfl⟩, trivial⟩
        · subst hp
          simp only [↓reduceIte, hcy, List.mem_append, List.mem_singleton, or_false]
          exact inv.placed_ch_mem p c
        · subst hcy
          simp only [hp, ↓reduceIte, eq_comm (a := parPt), and_false, iff_false]
          intro hc
          obtain ⟨⟨kc, hkc⟩, _⟩ := (inv.placed_ch_mem p y).1 hc
          rw [hy_unpl] at hkc; simp at hkc
        · simp only [hp, hcy, ↓reduceIte]
          exact inv.placed_ch_mem p c
      placed_ch_sorted := fun p ↦ by
        dsimp [st']; split_ifs with hp
        · subst hp; rw [List.pairwise_append]
          refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
          · exact (inv.placed_ch_sorted p).imp_of_mem fun {c₁ c₂} hc₁ hc₂ h l₁ l₂ h1 h2 ↦ by
              have hne1 : c₁ ≠ y := fun hEq ↦ by
                obtain ⟨⟨kc, hkc⟩, _⟩ := (inv.placed_ch_mem p c₁).1 hc₁
                rw [hEq, hy_unpl] at hkc; simp at hkc
              have hne2 : c₂ ≠ y := fun hEq ↦ by
                obtain ⟨⟨kc, hkc⟩, _⟩ := (inv.placed_ch_mem p c₂).1 hc₂
                rw [hEq, hy_unpl] at hkc; simp at hkc
              simp only [hne1, ↓reduceIte] at h1; simp only [hne2, ↓reduceIte] at h2
              exact h l₁ l₂ h1 h2
          · intro c hc z hz l₁ l₂ h1 h2
            rw [List.mem_singleton] at hz; subst hz
            simp only [↓reduceIte, Option.some.injEq] at h2; subst h2
            obtain ⟨⟨kc, hkc⟩, hpc⟩ := (inv.placed_ch_mem p c).1 hc
            have hcy : c ≠ y := fun h ↦ by rw [h, hy_unpl] at hkc; simp at hkc
            simp only [hcy, ↓reduceIte, hkc, Option.some.injEq] at h1; subst h1
            have hdp : dist c p < 4 * (2 : ℝ) ^ kc := by
              have hps := (inv.placed_parent_spec c kc hkc).2
              obtain ⟨_, _, _, hd⟩ := hps; rwa [hpc] at hd
            obtain ⟨cid, hclt, hcna, cnd, hnc, hcpt, _, hcrad⟩ :=
              inv.placed_from_popped_cand c kc hkc
            have hdist_le : dist cnd.pt und.pt ≤ cnd.rad + und.rad := by
              rw [hcpt, hcrad, hrad_u]
              have htri := dist_triangle c p y
              rw [dist_comm p y] at htri
              have h1' : (0 : ℝ) < (2 : ℝ) ^ kc := by positivity
              have h2' : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
              linarith
            have hpr := inv.past_pop_prio cid hclt hcna uid hact cnd und hnc hnd hdist_le
            have hrad_le := MergeNode.prioLt_rad_le hpr
            rw [hrad_u, hcrad] at hrad_le
            have hkle : k ≤ kc := by
              by_contra hgt; push Not at hgt
              have hpow : (2 : ℝ) ^ kc < (2 : ℝ) ^ k :=
                zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt
              linarith
            exact WithTop.coe_le_coe.2 hkle
        · exact (inv.placed_ch_sorted p).imp_of_mem fun {c₁ c₂} hc₁ hc₂ h l₁ l₂ h1 h2 ↦ by
            have hne1 : c₁ ≠ y := fun hEq ↦ by
              obtain ⟨⟨kc, hkc⟩, _⟩ := (inv.placed_ch_mem p c₁).1 hc₁
              rw [hEq, hy_unpl] at hkc; simp at hkc
            have hne2 : c₂ ≠ y := fun hEq ↦ by
              obtain ⟨⟨kc, hkc⟩, _⟩ := (inv.placed_ch_mem p c₂).1 hc₂
              rw [hEq, hy_unpl] at hkc; simp at hkc
            simp only [hne1, ↓reduceIte] at h1; simp only [hne2, ↓reduceIte] at h2
            exact h l₁ l₂ h1 h2
      steps_eq := by dsimp [st']; rw [List.map_cons, List.sum_cons, inv.steps_eq]; omega
      lastBlocker_spec := fun z a kPrev hlb' ↦ by
        obtain ⟨hne, ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩, ⟨la, hpla, hla⟩, hd_za, h3,
          ⟨pid, hplt, hpna, pnd, hnp, hppt, hpk, hprad⟩, h4, h5⟩ :=
          inv.lastBlocker_spec z a kPrev hlb'
        have htu : tid ≠ uid := by
          intro h; subst h; rw [hnd] at htnd
          have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
        have ha_ne_y : a ≠ y := fun h ↦ by rw [h, hy_unpl] at hpla; simp at hpla
        refine ⟨hne, ⟨tid, Finset.mem_erase.2 ⟨htu, htid⟩, tnd, s, bt, htnd, htk, htpt⟩,
          ⟨la, by dsimp [st']; simp only [ha_ne_y, ↓reduceIte]; exact hpla, hla⟩, hd_za, h3,
          ⟨pid, hplt, fun h ↦ hpna (Finset.mem_of_mem_erase h), pnd, hnp, hppt, hpk, hprad⟩,
          fun cid hcid ↦ h4 cid (Finset.mem_of_mem_erase hcid), ?_⟩
        intro q lq hplq hle
        dsimp [st'] at hplq
        by_cases hqy : q = y
        · subst hqy; simp only [↓reduceIte, Option.some.injEq] at hplq; subst hplq
          have hkPrev_lt : kPrev < k := by have := WithTop.coe_le_coe.1 hle; omega
          by_contra hlt; push Not at hlt
          have hdist_le : dist pnd.pt und.pt ≤ pnd.rad + und.rad := by
            rw [hppt, hprad, hrad_u]
            have h1' : (0 : ℝ) < (2 : ℝ) ^ kPrev := by positivity
            have h2' : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            linarith
          have hpr := inv.past_pop_prio pid hplt hpna uid hact pnd und hnp hnd hdist_le
          have hrad_le := MergeNode.prioLt_rad_le hpr
          rw [hrad_u, hprad] at hrad_le
          have hpow : (2 : ℝ) ^ kPrev < (2 : ℝ) ^ k :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hkPrev_lt
          linarith
        · simp only [hqy, ↓reduceIte] at hplq; exact h5 q lq hplq hle
      firstBlockLog_nodup := inv.firstBlockLog_nodup
      firstBlockLog_mem := inv.firstBlockLog_mem
      firstBlockLog_sub := inv.firstBlockLog_sub
      reblockLog_nodup := inv.reblockLog_nodup
      reblockLog_lt_active := fun z k' b' hmem cid hcid ↦
        inv.reblockLog_lt_active z k' b' hmem cid (Finset.mem_of_mem_erase hcid)
      reblockLog_spec := fun z k' b' hmem ↦ by
        obtain ⟨hlb_ne, hz_lev, hdist, kb, hplb, hkb⟩ := inv.reblockLog_spec z k' b' hmem
        have hb_ne_y : b' ≠ y := fun h ↦ by rw [h, hy_unpl] at hplb; simp at hplb
        exact ⟨hlb_ne, hz_lev, hdist, kb,
          by dsimp [st']; simp only [hb_ne_y, ↓reduceIte]; exact hplb, hkb⟩
      popped_count_eq := by
        dsimp only [st']
        rw [List.length_cons, htree_cnt_eq true, htree_cnt_eq false, inv.popped_count_eq]
        have hpl_inc : placedNonRootCount S₁ S₂ T₁.root st' =
            placedNonRootCount S₁ S₂ T₁.root st + 1 := by
          rw [placedNonRootCount_eq, placedNonRootCount_eq]
          have hset : ((S₁ ∪ S₂).filter fun x ↦ x ≠ T₁.root ∧ st'.placedLvl x ≠ none) =
              insert y ((S₁ ∪ S₂).filter fun x ↦ x ≠ T₁.root ∧ st.placedLvl x ≠ none) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, st']
            by_cases hxy : x = y
            · subst hxy
              simp [Finset.mem_union.2 hy_mem, hy_ne_root₁]
            · simp [hxy]
          have hnot : y ∉ (S₁ ∪ S₂).filter fun x ↦ x ≠ T₁.root ∧ st.placedLvl x ≠ none := by
            simp [hy_unpl]
          have h1 : ((S₁ ∪ S₂).filter fun x ↦ x ≠ T₁.root ∧ st'.placedLvl x ≠ none).card =
              ((S₁ ∪ S₂).filter fun x ↦ x ≠ T₁.root ∧ st.placedLvl x ≠ none).card + 1 := by
            rw [hset, Finset.card_insert_of_notMem hnot]
          convert h1
        rw [hpl_inc]; omega
      level_coverage_status := fun z lvl hz ↦ by
        rcases inv.level_coverage_status z lvl hz with ⟨a, la, hpla, hla, hda⟩ |
          ⟨cid, hcid, cnd, k', hcnd, hck, hpt, hk⟩ |
          ⟨tid, htid, tnd, s, bt, htnd, htk, hzmem, hzne, hrad, hdist⟩
        · have ha_ne : a ≠ y := fun h ↦ by rw [h, hy_unpl] at hpla; simp at hpla
          exact Or.inl ⟨a, la, by dsimp [st']; simp only [ha_ne, ↓reduceIte]; exact hpla, hla, hda⟩
        · by_cases hcu : cid = uid
          · subst hcu; rw [hnd] at hcnd; have := Option.some.inj hcnd; subst this
            rw [hkind] at hck; have := MergeKind.cand.inj hck; subst this
            refine Or.inl ⟨y, (k : WithTop ℤ), by dsimp [st']; simp,
              WithTop.coe_le_coe.2 hk, ?_⟩
            rw [← hpt, dist_self]; positivity
          · exact Or.inr (Or.inl ⟨cid, Finset.mem_erase.2 ⟨hcu, hcid⟩, cnd, k', hcnd, hck, hpt, hk⟩)
        · have htu : tid ≠ uid := by
            intro h; subst h; rw [hnd] at htnd
            have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
          exact Or.inr (Or.inr ⟨tid, Finset.mem_erase.2 ⟨htu, htid⟩, tnd, s, bt, htnd, htk,
            hzmem, hzne, hrad, hdist⟩)
      placed_from_popped_cand := fun c kc hl ↦ by
        dsimp [st'] at hl
        by_cases hcy : c = y
        · subst hcy; simp only [↓reduceIte, Option.some.injEq, WithTop.coe_inj] at hl; subst hl
          exact ⟨uid, huid_lt, Finset.notMem_erase uid st.active, und, hnd, rfl, hkind, hrad_u⟩
        · simp only [hcy, ↓reduceIte] at hl
          obtain ⟨pid, hplt, hpna, rest⟩ := inv.placed_from_popped_cand c kc hl
          exact ⟨pid, hplt, fun h ↦ hpna (Finset.mem_of_mem_erase h), rest⟩
      spawn_tree_child := fun id hid ↦ inv.spawn_tree_child id (Finset.mem_of_mem_erase hid)
      spawn_cand_lvl := fun id hid ↦ inv.spawn_cand_lvl id (Finset.mem_of_mem_erase hid) }

/-! ### Combined `mergeStep_inv` -/

/-- Every ready-node pop in `mergeStep` preserves `MergeInv`. -/
public theorem mergeStep_inv {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hdisj : Disjoint S₁ S₂)
    (hkFloor_dist : ∀ a, (a ∈ S₁ ∨ a ∈ S₂) → ∀ b, (b ∈ S₁ ∨ b ∈ S₂) → a ≠ b →
      kFloor ≤ Int.floor (Real.logb 2 (dist a b)))
    (hkFloor_lvl₁ : ∀ x ∈ S₁, x ≠ T₁.root → kFloor ≤ T₁.intLevel x)
    (hkFloor_lvl₂ : ∀ x ∈ S₂, x ≠ T₂.root → kFloor ≤ T₂.intLevel x)
    {uid : ℕ} {und : MergeNode P}
    (hready : uid ∈ st.readySet) (hnd : st.nodes uid = some und) :
    MergeInv T₁ T₂ kFloor (st.mergeStep uid und) := by
  obtain ⟨hact, hdeg, nd', hnd', hpop⟩ := (readySet_mem_iff st uid).1 hready
  rw [hnd] at hnd'; have := Option.some.inj hnd'; subst this
  cases hkind : und.kind with
  | tree side bt =>
    cases bt with
    | leaf _ => rw [hkind, MergeKind.isPoppable_leaf] at hpop; simp at hpop
    | node p r sl lt rt =>
      exact mergeStep_inv_tree_node inv hdisj hkFloor_lvl₁ hkFloor_lvl₂ hact hdeg hnd hkind
  | cand k =>
    by_cases hblock : ∃ vid ∈ st.outEdges uid, ∃ vnd ql,
        st.nodes vid = some vnd ∧ st.placedLvl vnd.pt = some ql ∧
        (k : WithTop ℤ) ≤ ql ∧ dist und.pt vnd.pt < (2 : ℝ) ^ k
    · exact mergeStep_inv_cand_block inv hkFloor_dist hact hdeg hnd hkind hblock
    · exact mergeStep_inv_cand_place inv hdisj hact hdeg hnd hkind
        (fun vid hvid vnd ql hnv hpl hle hlt ↦ hblock ⟨vid, hvid, vnd, ql, hnv, hpl, hle, hlt⟩)

end Papers.arxiv_2603_22500
