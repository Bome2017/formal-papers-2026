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

public import Papers.arxiv_2603_22500.MergeStepCand

import Mathlib.Tactic

/-!
# Termination and Completeness of the Local-Maximum Dual-Tree Merge

Defines the natural-number potential `mergeMeasure`, proves it strictly decreases on every
ready-node pop of `MergeState.mergeStep`, proves that `mergeRunFuel` terminates with `MergeInv`
and `readySet = ∅`, and deduces that every point in `S₁ ∪ S₂` is placed upon termination.

## Main definitions

- `candPotential`, `mergeMeasure`: strictly decreasing termination potential.

## Main results

- `mergeStep_measure_lt`: every ready-node pop strictly decreases `mergeMeasure`.
- `mergeRunFuel_inv_done`: running `mergeRunFuel` with sufficient fuel preserves `MergeInv`,
  preserves `PoppedDegBound`, and terminates with `readySet = ∅`.
- `MergeInv.all_placed_of_readySet_empty`: when `readySet = ∅`, all active nodes are tree leaves
  and every point in `S₁ ∪ S₂` has been placed.
-/

public section

namespace Papers.arxiv_2603_22500

/-- Sum of candidate-level potentials `(k - kFloor).toNat + 1` over all active candidates. -/
public noncomputable def candPotential {P : Type*} (kFloor : ℤ) (st : MergeState P) : ℕ := by
  classical
  exact ∑ id ∈ st.active,
    match st.nodes id with
    | some ⟨_, _, _, .cand k⟩ => (k - kFloor).toNat + 1
    | _ => 0

/-- Natural-number termination potential for the local-maximum merge:
`((|S₁| + |S₂|) - (activeTreeCount true + activeTreeCount false)) * ((kCap - kFloor).toNat + 2) +
candPotential kFloor st`. -/
public noncomputable def mergeMeasure {P : Type*} (S₁ S₂ : Finset P) (kFloor kCap : ℤ)
    (st : MergeState P) : ℕ :=
  ((S₁.card + S₂.card) - (activeTreeCount st true + activeTreeCount st false)) *
      ((kCap - kFloor).toNat + 2) +
    candPotential kFloor st

/-- Every ready-node pop strictly decreases `mergeMeasure`. -/
public theorem mergeStep_measure_lt {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor kCap : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hdisj : Disjoint S₁ S₂)
    (hkFloor_dist : ∀ a, (a ∈ S₁ ∨ a ∈ S₂) → ∀ b, (b ∈ S₁ ∨ b ∈ S₂) → a ≠ b →
      kFloor ≤ Int.floor (Real.logb 2 (dist a b)))
    (hkCap₁ : ∀ x ∈ S₁, x ≠ T₁.root → T₁.intLevel x + 1 ≤ kCap)
    (hkCap₂ : ∀ x ∈ S₂, x ≠ T₂.root → T₂.intLevel x + 1 ≤ kCap)
    {uid : ℕ} {und : MergeNode P}
    (hready : uid ∈ st.readySet) (hnd : st.nodes uid = some und) :
    mergeMeasure S₁ S₂ kFloor kCap (st.mergeStep uid und) <
      mergeMeasure S₁ S₂ kFloor kCap st := by
  classical
  obtain ⟨hact, hdeg, nd', hnd', hpop⟩ := (readySet_mem_iff st uid).1 hready
  rw [hnd] at hnd'; have := Option.some.inj hnd'; subst this
  let wt (stx : MergeState P) (id : ℕ) : ℕ :=
    match stx.nodes id with
    | some ⟨_, _, _, .cand k⟩ => (k - kFloor).toNat + 1
    | _ => 0
  have hcp_eq : ∀ stx, candPotential kFloor stx = ∑ id ∈ stx.active, wt stx id := fun stx ↦ by
    unfold candPotential; rfl
  have hle_cnt := inv.activeTreeCount_le hdisj
  cases hkind : und.kind with
  | tree side bt =>
    cases bt with
    | leaf _ => rw [hkind, MergeKind.isPoppable_leaf] at hpop; simp at hpop
    | node p r sl lt rt =>
      have hstep := mergeStep_tree_node st uid und side p r sl lt rt hkind
      dsimp only at hstep
      set st' := st.mergeStep uid und
      have hnodes' : ∀ id, st'.nodes id =
          if id = st.nextId then some ⟨st.nextId, lt.pt, lt.rad, .tree side lt⟩
          else if id = st.nextId + 1 then some ⟨st.nextId + 1, rt.pt, rt.rad, .tree side rt⟩
          else if id = st.nextId + 2 then
            some ⟨st.nextId + 2, rt.pt, 8 * (2 : ℝ) ^ (sl + 1), .cand (sl + 1)⟩
          else st.nodes id := fun id ↦ by
        rw [hstep, (connectToSet_fields _ _ _ _).2.1, (connectToSet_fields _ _ _ _).2.1,
          (connectToSet_fields _ _ _ _).2.1]
      have hact' : st'.active =
          insert (st.nextId + 2) (insert (st.nextId + 1)
            (insert st.nextId (st.active.erase uid))) := by
        rw [hstep, (connectToSet_fields _ _ _ _).2.2.1, (connectToSet_fields _ _ _ _).2.2.1,
          (connectToSet_fields _ _ _ _).2.2.1]
      have hlt_side := hle_cnt.2.2 uid hact und side p r sl lt rt hnd hkind
      have hsum_lt : activeTreeCount st true + activeTreeCount st false < S₁.card + S₂.card := by
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at hlt_side; omega
        · simp only [↓reduceIte] at hlt_side; omega
      have hsum_inc : activeTreeCount st' true + activeTreeCount st' false =
          activeTreeCount st true + activeTreeCount st false + 1 := by
        have hcnt : ∀ s : Bool, activeTreeCount st' s =
            if s = side then activeTreeCount st s + 1 else activeTreeCount st s := by
          intro s
          rw [activeTreeCount_eq, activeTreeCount_eq]
          let F (stx : MergeState P) := stx.active.filter fun id ↦
            match stx.nodes id with | some ⟨_, _, _, .tree s' _⟩ => s' = s | _ => false
          change (F st').card = if s = side then (F st).card + 1 else (F st).card
          by_cases hs : s = side
          · subst hs; simp only [↓reduceIte]
            have hEq : F st' = insert (st.nextId + 1) (insert st.nextId ((F st).erase uid)) := by
              ext id; simp only [F, Finset.mem_filter, hact', hnodes', Finset.mem_insert,
                Finset.mem_erase]
              by_cases h0 : id = st.nextId
              · subst h0; simp
              · by_cases h1 : id = st.nextId + 1
                · subst h1; simp
                · by_cases h2 : id = st.nextId + 2
                  · subst h2
                    have hna : st.nextId + 2 ∉ st.active := fun h ↦ by
                      have := inv.active_lt _ h; omega
                    simp [hna]
                  · simp only [h0, h1, h2, ↓reduceIte, false_or]; tauto
            have hum : uid ∈ F st := by
              simp only [F, Finset.mem_filter]; refine ⟨hact, ?_⟩
              cases und with | mk i pt rd kd =>
                simp only [hnd]; simp only at hkind; subst hkind; rfl
            have h0n : st.nextId ∉ (F st).erase uid := fun h ↦ by
              have := inv.active_lt _ (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).1; omega
            have h1n : st.nextId + 1 ∉ insert st.nextId ((F st).erase uid) := fun h ↦ by
              rcases Finset.mem_insert.1 h with h' | h'
              · omega
              · have := inv.active_lt _ (Finset.mem_filter.1 (Finset.mem_of_mem_erase h')).1
                omega
            rw [hEq, Finset.card_insert_of_notMem h1n, Finset.card_insert_of_notMem h0n,
              Finset.card_erase_of_mem hum]
            have hpos : 1 ≤ (F st).card := Finset.card_pos.2 ⟨uid, hum⟩
            omega
          · simp only [hs, ↓reduceIte]
            have hEq : F st' = F st := by
              ext id; simp only [F, Finset.mem_filter, hact', hnodes']
              by_cases h0 : id = st.nextId
              · subst h0
                have hna : st.nextId ∉ st.active := fun h ↦ by have := inv.active_lt _ h; omega
                simp [Ne.symm hs, hna]
              · by_cases h1 : id = st.nextId + 1
                · subst h1
                  have hna : st.nextId + 1 ∉ st.active := fun h ↦ by
                    have := inv.active_lt _ h; omega
                  simp [Ne.symm hs, hna]
                · by_cases h2 : id = st.nextId + 2
                  · subst h2
                    have hna : st.nextId + 2 ∉ st.active := fun h ↦ by
                      have := inv.active_lt _ h; omega
                    simp [hna]
                  · by_cases hu : id = uid
                    · rw [hu]
                      have hnot : ¬ (match st.nodes uid with
                          | some ⟨_, _, _, .tree s' _⟩ => s' = s | _ => false) := by
                        cases und with | mk i pt rd kd =>
                          simp only [hnd]; simp only at hkind; subst hkind; exact Ne.symm hs
                      have hna' : uid ∉ insert (st.nextId + 2) (insert (st.nextId + 1)
                          (insert st.nextId (st.active.erase uid))) := by
                        have := inv.active_lt uid hact
                        simp [show uid ≠ st.nextId by omega, show uid ≠ st.nextId + 1 by omega,
                          show uid ≠ st.nextId + 2 by omega]
                      simp only [hna', false_and, false_iff, not_and]
                      intro _; exact hnot
                    · simp [h0, h1, h2, hu]
            rw [hEq]
        rw [hcnt true, hcnt false]; cases side <;> simp <;> omega
      have hsl_le : sl + 1 ≤ kCap := by
        have hts := inv.tree_sub uid und side (.node p r sl lt rt) hnd hkind
        cases side
        · have hns := subtree_node_spec T₂ (by simpa using hts.2.2)
          have hcoe := T₂.coe_intLevel hns.2.2.1 hns.2.2.2.1
          rw [hns.2.2.2.2.1] at hcoe
          have heq : T₂.intLevel rt.pt = sl := WithTop.coe_inj.1 hcoe
          exact heq ▸ hkCap₂ rt.pt hns.2.2.1 hns.2.2.2.1
        · have hns := subtree_node_spec T₁ (by simpa using hts.2.2)
          have hcoe := T₁.coe_intLevel hns.2.2.1 hns.2.2.2.1
          rw [hns.2.2.2.2.1] at hcoe
          have heq : T₁.intLevel rt.pt = sl := WithTop.coe_inj.1 hcoe
          exact heq ▸ hkCap₁ rt.pt hns.2.2.1 hns.2.2.2.1
      have hcp_le : candPotential kFloor st' ≤
          candPotential kFloor st + ((kCap - kFloor).toNat + 1) := by
        rw [hcp_eq st', hcp_eq st, hact']
        have hn0 : st.nextId ∉ st.active.erase uid := fun h ↦ by
          have := inv.active_lt _ (Finset.mem_of_mem_erase h); omega
        have hn1 : st.nextId + 1 ∉ insert st.nextId (st.active.erase uid) := fun h ↦ by
          rcases Finset.mem_insert.1 h with h' | h'
          · omega
          · have := inv.active_lt _ (Finset.mem_of_mem_erase h'); omega
        have hn2 : st.nextId + 2 ∉ insert (st.nextId + 1)
            (insert st.nextId (st.active.erase uid)) := fun h ↦ by
          rcases Finset.mem_insert.1 h with h' | h'
          · omega
          · rcases Finset.mem_insert.1 h' with h'' | h''
            · omega
            · have := inv.active_lt _ (Finset.mem_of_mem_erase h''); omega
        rw [Finset.sum_insert hn2, Finset.sum_insert hn1, Finset.sum_insert hn0]
        have hw0 : wt st' st.nextId = 0 := by simp [wt, hnodes']
        have hw1 : wt st' (st.nextId + 1) = 0 := by simp [wt, hnodes']
        have hw2 : wt st' (st.nextId + 2) = (sl + 1 - kFloor).toNat + 1 := by simp [wt, hnodes']
        have hsum_er : ∑ id ∈ st.active.erase uid, wt st' id ≤ ∑ id ∈ st.active, wt st id := by
          calc ∑ id ∈ st.active.erase uid, wt st' id
              = ∑ id ∈ st.active.erase uid, wt st id := by
                refine Finset.sum_congr rfl fun id hid ↦ ?_
                have hlt := inv.active_lt id (Finset.mem_of_mem_erase hid)
                simp [wt, hnodes', show id ≠ st.nextId by omega,
                  show id ≠ st.nextId + 1 by omega, show id ≠ st.nextId + 2 by omega]
            _ ≤ ∑ id ∈ st.active, wt st id :=
                Finset.sum_le_sum_of_subset (Finset.erase_subset uid st.active)
        rw [hw0, hw1, hw2]
        have htoNat : (sl + 1 - kFloor).toNat ≤ (kCap - kFloor).toNat := by omega
        omega
      unfold mergeMeasure
      rw [hsum_inc]
      have hsub : (S₁.card + S₂.card) - (activeTreeCount st true + activeTreeCount st false) =
          ((S₁.card + S₂.card) - (activeTreeCount st true + activeTreeCount st false + 1)) + 1 := by
        omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega
  | cand k =>
    have hcs := inv.cand_spec uid und k hnd hkind
    have hk_ge : kFloor ≤ k := hcs.2.1
    have hwu : wt st uid = (k - kFloor).toNat + 1 := by
      cases und with | mk i pt rd kd =>
        simp only [wt, hnd]; simp only at hkind; subst hkind; rfl
    by_cases hblock : ∃ vid ∈ st.outEdges uid, ∃ vnd ql,
        st.nodes vid = some vnd ∧ st.placedLvl vnd.pt = some ql ∧
        (k : WithTop ℤ) ≤ ql ∧ dist und.pt vnd.pt < (2 : ℝ) ^ k
    · obtain ⟨bPt, bl, hplb, _, hdist_b, _, hstep⟩ :=
        mergeStep_cand_block st uid und k hkind hblock
      dsimp only at hstep
      set st' := st.mergeStep uid und
      set kStar : ℤ := Int.floor (Real.logb 2 (dist und.pt bPt))
      have hnodes' : ∀ id, st'.nodes id =
          if id = st.nextId then some ⟨st.nextId, und.pt, 8 * (2 : ℝ) ^ kStar, .cand kStar⟩
          else st.nodes id := fun id ↦ by rw [hstep, (connectToSet_fields _ _ _ _).2.1]
      have hact' : st'.active = insert st.nextId (st.active.erase uid) := by
        rw [hstep, (connectToSet_fields _ _ _ _).2.2.1]
      have hy_unpl : st.placedLvl und.pt = none :=
        inv.active_cand_unplaced uid hact und k hnd hkind
      have hy_ne_b : und.pt ≠ bPt := fun h ↦ by rw [h, hplb] at hy_unpl; simp at hy_unpl
      have hd_pos : 0 < dist und.pt bPt := dist_pos.2 hy_ne_b
      have hy_mem : und.pt ∈ S₁ ∨ und.pt ∈ S₂ := by
        rcases hcs.2.2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
      have hkFloor_kStar : kFloor ≤ kStar :=
        hkFloor_dist und.pt hy_mem bPt (inv.placed_mem bPt bl hplb) hy_ne_b
      have hkStar_lt : kStar < k := by
        have hfl : (kStar : ℝ) ≤ Real.logb 2 (dist und.pt bPt) := Int.floor_le _
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl
        rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos, Real.rpow_intCast] at h1
        have hlt : (2 : ℝ) ^ kStar < (2 : ℝ) ^ k := lt_of_le_of_lt h1 hdist_b
        by_contra hge; push Not at hge
        exact not_lt.2 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) hlt
      have htree_eq : ∀ s, activeTreeCount st' s = activeTreeCount st s := fun s ↦ by
        rw [activeTreeCount_eq, activeTreeCount_eq]; congr 1; ext id
        simp only [Finset.mem_filter, hact', hnodes']
        by_cases h0 : id = st.nextId
        · subst h0
          have hna : st.nextId ∉ st.active := fun h ↦ by have := inv.active_lt _ h; omega
          simp [hna]
        · by_cases hu : id = uid
          · rw [hu]
            have hnot : ¬ (match st.nodes uid with
                | some ⟨_, _, _, .tree s' _⟩ => s' = s | _ => false) := by
              cases und with | mk i pt rd kd =>
                simp only [hnd]; simp only at hkind; subst hkind; simp
            have hna' : uid ∉ insert st.nextId (st.active.erase uid) := by
              have := inv.active_lt uid hact
              simp [show uid ≠ st.nextId by omega]
            simp only [hna', false_and, false_iff, not_and]
            intro _; exact hnot
          · simp [h0, hu]
      have hcp_lt : candPotential kFloor st' < candPotential kFloor st := by
        rw [hcp_eq st', hcp_eq st, hact']
        have hn0 : st.nextId ∉ st.active.erase uid := fun h ↦ by
          have := inv.active_lt _ (Finset.mem_of_mem_erase h); omega
        rw [Finset.sum_insert hn0, ← Finset.add_sum_erase _ _ hact]
        have hw0 : wt st' st.nextId = (kStar - kFloor).toNat + 1 := by simp [wt, hnodes']
        have hser : ∑ id ∈ st.active.erase uid, wt st' id =
            ∑ id ∈ st.active.erase uid, wt st id := by
          refine Finset.sum_congr rfl fun id hid ↦ ?_
          have hlt := inv.active_lt id (Finset.mem_of_mem_erase hid)
          simp [wt, hnodes', show id ≠ st.nextId by omega]
        rw [hw0, hser, hwu]
        omega
      unfold mergeMeasure
      rw [htree_eq true, htree_eq false]
      omega
    · have hpar := inv.exists_parent_cand hdisj hact hdeg hnd hkind
      have hnb : ∀ vid ∈ st.outEdges uid, ∀ vnd ql,
          st.nodes vid = some vnd → st.placedLvl vnd.pt = some ql →
          (k : WithTop ℤ) ≤ ql → ¬ dist und.pt vnd.pt < (2 : ℝ) ^ k :=
        fun vid hvid vnd ql hnv hpl hle hlt ↦ hblock ⟨vid, hvid, vnd, ql, hnv, hpl, hle, hlt⟩
      obtain ⟨_, _, _, _, _, hstep⟩ := mergeStep_cand_place st uid und k hkind hnb hpar
      set st' := st.mergeStep uid und
      have hact' : st'.active = st.active.erase uid := by rw [hstep]
      have hnodes' : st'.nodes = st.nodes := by rw [hstep]
      have htree_eq : ∀ s, activeTreeCount st' s = activeTreeCount st s := fun s ↦ by
        rw [activeTreeCount_eq, activeTreeCount_eq]; congr 1; ext id
        simp only [Finset.mem_filter, hact', hnodes', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, ha⟩, h⟩; exact ⟨ha, h⟩
        · rintro ⟨ha, h⟩
          refine ⟨⟨?_, ha⟩, h⟩
          intro hu; rw [hu] at h
          cases und with | mk i pt rd kd =>
            simp only [hnd] at h; simp only at hkind; subst hkind; simp at h
      have hcp_lt : candPotential kFloor st' < candPotential kFloor st := by
        rw [hcp_eq st', hcp_eq st, hact']
        have hser : ∑ id ∈ st.active.erase uid, wt st' id =
            ∑ id ∈ st.active.erase uid, wt st id := by
          refine Finset.sum_congr rfl fun id _ ↦ by simp [wt, hnodes']
        rw [hser, ← Finset.add_sum_erase _ _ hact, hwu]
        omega
      unfold mergeMeasure
      rw [htree_eq true, htree_eq false]
      omega

/-- Running `mergeRunFuel` with fuel `≥ mergeMeasure` preserves `MergeInv`, preserves any
`PoppedDegBound B` maintained by every step, and terminates with `readySet = ∅`. -/
public theorem mergeRunFuel_inv_done {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor kCap : ℤ} {B : ℕ}
    (hdisj : Disjoint S₁ S₂)
    (hkFloor_dist : ∀ a, (a ∈ S₁ ∨ a ∈ S₂) → ∀ b, (b ∈ S₁ ∨ b ∈ S₂) → a ≠ b →
      kFloor ≤ Int.floor (Real.logb 2 (dist a b)))
    (hkFloor_lvl₁ : ∀ x ∈ S₁, x ≠ T₁.root → kFloor ≤ T₁.intLevel x)
    (hkFloor_lvl₂ : ∀ x ∈ S₂, x ≠ T₂.root → kFloor ≤ T₂.intLevel x)
    (hkCap₁ : ∀ x ∈ S₁, x ≠ T₁.root → T₁.intLevel x + 1 ≤ kCap)
    (hkCap₂ : ∀ x ∈ S₂, x ≠ T₂.root → T₂.intLevel x + 1 ≤ kCap)
    (hdeg_step : ∀ st, MergeInv T₁ T₂ kFloor st →
      ∀ uid ∈ st.readySet, (st.outEdges uid).card ≤ B) :
    ∀ (fuel : ℕ) (st : MergeState P),
      MergeInv T₁ T₂ kFloor st →
      PoppedDegBound B st →
      mergeMeasure S₁ S₂ kFloor kCap st ≤ fuel →
      MergeInv T₁ T₂ kFloor (mergeRunFuel fuel st) ∧
      PoppedDegBound B (mergeRunFuel fuel st) ∧
      ¬ (mergeRunFuel fuel st).readySet.Nonempty := by
  intro fuel
  induction fuel with
  | zero =>
    intro st inv hpb hmeas
    simp only [mergeRunFuel_zero]
    refine ⟨inv, hpb, ?_⟩
    intro hne
    set uid := st.readySet.min' hne
    have hready : uid ∈ st.readySet := Finset.min'_mem st.readySet hne
    obtain ⟨_, _, und, hnd, _⟩ := (readySet_mem_iff st uid).1 hready
    have hlt := mergeStep_measure_lt inv hdisj hkFloor_dist hkCap₁ hkCap₂ hready hnd
    omega
  | succ n ih =>
    intro st inv hpb hmeas
    by_cases hne : st.readySet.Nonempty
    · set uid := st.readySet.min' hne
      have hready : uid ∈ st.readySet := Finset.min'_mem st.readySet hne
      obtain ⟨hact, hdeg, und, hnd, hpop⟩ := (readySet_mem_iff st uid).1 hready
      rw [mergeRunFuel_succ_nonempty n st hne und hnd]
      have hinv' := mergeStep_inv inv hdisj hkFloor_dist hkFloor_lvl₁ hkFloor_lvl₂ hready hnd
      have hlt := mergeStep_measure_lt inv hdisj hkFloor_dist hkCap₁ hkCap₂ hready hnd
      have hpb' : PoppedDegBound B (st.mergeStep uid und) := by
        have hpop_eq : (st.mergeStep uid und).poppedLog =
            (uid, (st.outEdges uid).card) :: st.poppedLog := by
          cases hkind : und.kind with
          | tree side bt =>
            cases bt with
            | leaf _ => rw [hkind, MergeKind.isPoppable_leaf] at hpop; simp at hpop
            | node p r sl lt rt =>
              have hstep := mergeStep_tree_node st uid und side p r sl lt rt hkind
              dsimp only at hstep
              rw [hstep, (connectToSet_fields _ _ _ _).2.2.2.2.2.2.2.2.1,
                (connectToSet_fields _ _ _ _).2.2.2.2.2.2.2.2.1,
                (connectToSet_fields _ _ _ _).2.2.2.2.2.2.2.2.1]
          | cand k =>
            by_cases hblock : ∃ vid ∈ st.outEdges uid, ∃ vnd ql,
                st.nodes vid = some vnd ∧ st.placedLvl vnd.pt = some ql ∧
                (k : WithTop ℤ) ≤ ql ∧ dist und.pt vnd.pt < (2 : ℝ) ^ k
            · obtain ⟨_, _, _, _, _, _, hstep⟩ := mergeStep_cand_block st uid und k hkind hblock
              dsimp only at hstep
              rw [hstep, (connectToSet_fields _ _ _ _).2.2.2.2.2.2.2.2.1]
            · have hnb : ∀ vid ∈ st.outEdges uid, ∀ vnd ql,
                  st.nodes vid = some vnd → st.placedLvl vnd.pt = some ql →
                  (k : WithTop ℤ) ≤ ql → ¬ dist und.pt vnd.pt < (2 : ℝ) ^ k :=
                fun vid hvid vnd ql hnv hpl hle hlt ↦
                  hblock ⟨vid, hvid, vnd, ql, hnv, hpl, hle, hlt⟩
              have hpar := inv.exists_parent_cand hdisj hact hdeg hnd hkind
              obtain ⟨_, _, _, _, _, hstep⟩ := mergeStep_cand_place st uid und k hkind hnb hpar
              rw [hstep]
        rw [poppedDegBound_iff]
        intro u deg hu
        rw [hpop_eq, List.mem_cons] at hu
        rcases hu with heq | hold
        · simp only [Prod.mk.injEq] at heq
          rw [heq.2]; exact hdeg_step st inv uid hready
        · exact (poppedDegBound_iff B st).1 hpb u deg hold
      exact ih (st.mergeStep uid und) hinv' hpb' (by omega)
    · rw [mergeRunFuel_succ_empty n st hne]
      exact ⟨inv, hpb, hne⟩

/-- When `st.readySet` is empty under `MergeInv`, no poppable active nodes remain: every active
node is a tree leaf, there are no active candidates or internal tree nodes, and every point in
`S₁ ∪ S₂` has been placed. -/
public theorem MergeInv.all_placed_of_readySet_empty {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hempty : ¬ st.readySet.Nonempty) :
    (∀ id ∈ st.active, ∀ nd, st.nodes id = some nd → nd.kind.isPoppable = false) ∧
    (∀ x, x ∈ S₁ ∨ x ∈ S₂ → st.placedLvl x ≠ none) := by
  classical
  have hno_pop : ∀ id ∈ st.active, ∀ nd, st.nodes id = some nd → nd.kind.isPoppable = false := by
    by_contra hex; push Not at hex
    let popSet := st.active.filter fun id ↦
      match st.nodes id with | some nd => nd.kind.isPoppable = true | none => false
    have hpop_ne : popSet.Nonempty := by
      obtain ⟨id, hid, nd, hnd, hne⟩ := hex
      refine ⟨id, Finset.mem_filter.2 ⟨hid, ?_⟩⟩
      cases hp : nd.kind.isPoppable
      · exact absurd hp hne
      · simp [hnd, hp]
    have hex_max : ∀ (S : Finset ℕ), S.Nonempty → (∀ id ∈ S, id < st.nextId) →
        ∃ m ∈ S, ∃ mnd, st.nodes m = some mnd ∧
          ∀ u ∈ S, ∀ und, st.nodes u = some und → ¬ MergeNode.prioLt mnd und := by
      intro S
      induction S using Finset.induction_on with
      | empty => rintro ⟨_, h⟩; simp at h
      | insert a s ha ih =>
        intro _ hlt
        have ha_lt : a < st.nextId := hlt a (Finset.mem_insert_self a s)
        obtain ⟨and_, hand⟩ := Option.isSome_iff_exists.1 ((inv.nodes_dom a).1 ha_lt)
        by_cases hs : s.Nonempty
        · obtain ⟨m, hm, mnd, hmnd, hmax⟩ := ih hs
            (fun id hid ↦ hlt id (Finset.mem_insert_of_mem hid))
          have hne_am : and_.id ≠ mnd.id := by
            rw [inv.nodes_id a and_ hand, inv.nodes_id m mnd hmnd]
            exact fun h ↦ ha (h ▸ hm)
          rcases MergeNode.prioLt_trichotomy hne_am with hlt_am | hlt_ma
          · refine ⟨m, Finset.mem_insert_of_mem hm, mnd, hmnd, fun u hu und hund ↦ ?_⟩
            rcases Finset.mem_insert.1 hu with rfl | hus
            · rw [hand] at hund; have := Option.some.inj hund; subst this
              exact MergeNode.prioLt_asymm hlt_am
            · exact hmax u hus und hund
          · refine ⟨a, Finset.mem_insert_self a s, and_, hand, fun u hu und hund ↦ ?_⟩
            rcases Finset.mem_insert.1 hu with rfl | hus
            · rw [hand] at hund; have := Option.some.inj hund; subst this
              exact MergeNode.prioLt_irrefl and_
            · intro hlt_au
              exact hmax u hus und hund (MergeNode.prioLt_trans hlt_ma hlt_au)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
          refine ⟨a, Finset.mem_insert_self a ∅, and_, hand, fun u hu und hund ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hu; subst hu
          rw [hand] at hund; have := Option.some.inj hund; subst this
          exact MergeNode.prioLt_irrefl and_
    obtain ⟨m, hm, mnd, hmnd, hm_max⟩ := hex_max popSet hpop_ne
      (fun id hid ↦ inv.active_lt id (Finset.mem_filter.1 hid).1)
    have hm_act : m ∈ st.active := (Finset.mem_filter.1 hm).1
    have hm_pop : mnd.kind.isPoppable = true := by
      have h := (Finset.mem_filter.1 hm).2
      simp only [hmnd] at h; exact h
    have hm_rad_pos : 0 < mnd.rad := by
      cases hk : mnd.kind with
      | cand k => rw [(inv.cand_spec m mnd k hmnd hk).1]; positivity
      | tree s bt =>
        cases bt with
        | leaf _ => rw [hk, MergeKind.isPoppable_leaf] at hm_pop; simp at hm_pop
        | node p r sl lt rt =>
          have hts := inv.tree_sub m mnd s (.node p r sl lt rt) hmnd hk
          rw [hts.2.1, BallTree.rad_node]
          cases s
          · have hns := subtree_node_spec T₂ (by simpa using hts.2.2)
            rw [hns.1]; positivity
          · have hns := subtree_node_spec T₁ (by simpa using hts.2.2)
            rw [hns.1]; positivity
    have hm_deg0 : st.inDeg m = 0 := by
      rw [inv.inDeg_eq m hm_act, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hmem
      obtain ⟨_, und, mnd', hnu, hnm', _, hpr⟩ := (inv.outEdges_iff u hu m).1 hmem
      rw [hmnd] at hnm'; have := Option.some.inj hnm'; subst this
      cases hpop_u : und.kind.isPoppable
      · cases hku : und.kind with
        | cand _ => rw [hku, MergeKind.isPoppable_cand] at hpop_u; simp at hpop_u
        | tree s bt =>
          cases bt with
          | node _ _ _ _ _ => rw [hku, MergeKind.isPoppable_node] at hpop_u; simp at hpop_u
          | leaf p =>
            have hts := inv.tree_sub u und s (.leaf p) hnu hku
            have hru : und.rad = 0 := by rw [hts.2.1, BallTree.rad_leaf]
            have hle := MergeNode.prioLt_rad_le hpr
            linarith
      · have hu_pop : u ∈ popSet := Finset.mem_filter.2 ⟨hu, by simp [hnu, hpop_u]⟩
        exact hm_max u hu_pop und hnu hpr
    exact hempty ⟨m, (readySet_mem_iff st m).2 ⟨hm_act, hm_deg0, mnd, hmnd, hm_pop⟩⟩
  refine ⟨hno_pop, fun x hx ↦ ?_⟩
  rcases inv.point_status x hx with hpl | ⟨cid, hcid, cnd, k, hcnd, hck, _⟩ |
    ⟨tid, htid, tnd, s, p, r, sl, lt, rt, htnd, htk, _, _⟩
  · exact hpl
  · have := hno_pop cid hcid cnd hcnd; rw [hck, MergeKind.isPoppable_cand] at this; simp at this
  · have := hno_pop tid htid tnd htnd; rw [htk, MergeKind.isPoppable_node] at this; simp at this

end Papers.arxiv_2603_22500
