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

public import Papers.arxiv_2603_22500.MergeRun

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Linear-Time Net-Tree Merge and $2^{O(\delta)} n \log n$ Greedy Tree Construction (Lemma 2.3)

Completes the complexity analysis and net-tree extraction for the local-maximum dual-tree merge,
and implements balanced divide-and-conquer construction of a compressed net-tree (and hence a
binary greedy ball tree) on any nonempty finite set `S` in a finite doubling metric space.

## Main definitions

- `mergeNetTrees`: merges two disjoint compressed net-trees `T₁ : NetTree S₁` and `T₂ : NetTree S₂`
  into `NetTree (S₁ ∪ S₂)`, returning the merged tree together with its exact operation count.
- `buildNetTree`: balanced divide-and-conquer construction of `NetTree S` via `mergeNetTrees`,
  returning the tree together with its exact operation count.

## Main results

- `MergeInv.deg_le_of_ready`: every popped node has conflict-graph out-degree at most
  `3 + 4 * ⌊256 ^ δ⌋`.
- `MergeInv.reblockLog_length_le`: total subsequent re-blockings are at most
  `4 * ⌊4 ^ δ⌋ * (|S₁| + |S₂|)`.
- `mergeNetTrees_steps_le` (**Lemma 2.3, bullet 2**, `lem:construction`, `main.tex:299`):
  merging `T₁` and `T₂` takes at most `64 * 2 ^ (10 * δ) * (|S₁| + |S₂|)` operations.
- `buildNetTree_steps_le` (**Lemma 2.3, bullet 1**, `lem:construction`, `main.tex:298`):
  constructing a greedy tree on `S` takes at most
  `64 * 2 ^ (10 * δ) * |S| * (2 * log₂ |S| + 1)` operations.
- `buildNetTree_nodeCount` (**Lemma 2.3, bullet 3**, `lem:construction`, `main.tex:300`):
  the resulting binary greedy tree has exact size `2 * |S| - 1` nodes.
-/

public section

namespace Papers.arxiv_2603_22500

/-! ### Per-pop degree bound and reblocking complexity bounds -/

/-- Helper: any finite set `Z ⊆ S` whose points satisfy `∀ l : ℤ, T.level x = l → r ≤ 2^l`
is `r`-packed (`IsRPacked r Z`) by `T.packing`. -/
private lemma isRPacked_of_level_ge {P : Type*} [MetricSpace P] {S : Finset P}
    (T : NetTree S) {Z : Finset P} {r : ℝ}
    (hsub : ∀ x ∈ Z, x ∈ S)
    (hlev : ∀ x ∈ Z, ∀ l : ℤ, T.level x = (l : WithTop ℤ) → r ≤ (2 : ℝ) ^ l) :
    IsRPacked r Z := by
  rw [isRPacked_iff]
  intro a ha b hb hab
  have haS := hsub a ha
  have hbS := hsub b hb
  cases hla : T.level a with
  | top =>
    cases hlb : T.level b with
    | top =>
      have har : a = T.root := by by_contra h; exact T.level_ne_top a haS h hla
      have hbr : b = T.root := by by_contra h; exact T.level_ne_top b hbS h hlb
      exact absurd (har.trans hbr.symm) hab
    | coe lb =>
      have h1 := hlev b hb lb hlb
      have h2 := T.packing a haS b hbS hab lb (hla ▸ le_top) (hlb ▸ le_rfl)
      linarith
  | coe la =>
    cases hlb : T.level b with
    | top =>
      have h1 := hlev a ha la hla
      have h2 := T.packing a haS b hbS hab la (hla ▸ le_rfl) (hlb ▸ le_top)
      linarith
    | coe lb =>
      have h1 := hlev a ha la hla
      have h2 := hlev b hb lb hlb
      have hpack := T.packing a haS b hbS hab (min la lb)
        (by rw [hla]; exact WithTop.coe_le_coe.2 (min_le_left la lb))
        (by rw [hlb]; exact WithTop.coe_le_coe.2 (min_le_right la lb))
      rcases le_total la lb with hle | hle
      · rw [min_eq_left hle] at hpack; linarith
      · rw [min_eq_right hle] at hpack; linarith

/-- **Per-pop conflict-graph degree bound**: in any state satisfying `MergeInv` on a finite metric
space, every ready node `uid` has at most `3 + 4 * ⌊256 ^ δ⌋` outgoing conflict neighbors. -/
public theorem MergeInv.deg_le_of_ready {P : Type*} [MetricSpace P] [Finite P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hdisj : Disjoint S₁ S₂)
    {uid : ℕ} (hready : uid ∈ st.readySet) :
    (st.outEdges uid).card ≤ 3 + 4 * Nat.floor ((256 : ℝ) ^ doublingDim P) := by
  classical
  have : Nonempty P := ⟨T₁.root⟩
  obtain ⟨hact, _, und, hnd, hpop⟩ := (readySet_mem_iff st uid).1 hready
  have hrad_pos : 0 < und.rad := by
    cases hk : und.kind with
    | cand k => rw [(inv.cand_spec uid und k hnd hk).1]; positivity
    | tree s bt =>
      cases bt with
      | leaf _ => rw [hk, MergeKind.isPoppable_leaf] at hpop; simp at hpop
      | node p r sl lt rt =>
        have hts := inv.tree_sub uid und s (.node p r sl lt rt) hnd hk
        rw [hts.2.1, BallTree.rad_node]
        cases s
        · have hns := subtree_node_spec T₂ (by simpa using hts.2.2)
          rw [hns.1]; positivity
        · have hns := subtree_node_spec T₁ (by simpa using hts.2.2)
          rw [hns.1]; positivity
  set nbrs := st.outEdges uid
  let A0 := nbrs.filter (· < 3)
  let A1 := nbrs.filter fun v ↦ 3 ≤ v ∧
    match st.nodes v with | some ⟨_, _, _, .tree true _⟩ => true | _ => false
  let A2 := nbrs.filter fun v ↦ 3 ≤ v ∧
    match st.nodes v with | some ⟨_, _, _, .tree false _⟩ => true | _ => false
  let A3 := nbrs.filter fun v ↦ 3 ≤ v ∧
    match st.nodes v with | some nd => nd.kind.isTree = false ∧ nd.pt ∈ S₁ | none => false
  let A4 := nbrs.filter fun v ↦ 3 ≤ v ∧
    match st.nodes v with | some nd => nd.kind.isTree = false ∧ nd.pt ∈ S₂ | none => false
  have hcover : nbrs ⊆ A0 ∪ (A1 ∪ (A2 ∪ (A3 ∪ A4))) := by
    intro v hv
    by_cases h3 : v < 3
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, h3⟩)
    · push Not at h3
      obtain ⟨_, _, vnd, _, hnv, _, _⟩ := (inv.outEdges_iff uid hact v).1 hv
      cases hkv : vnd.kind with
      | tree s bt =>
        cases s
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          refine Finset.mem_filter.2 ⟨hv, h3, ?_⟩
          cases vnd with | mk i pt rd kd => simp only [hnv]; simp only at hkv; subst hkv; simp
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          refine Finset.mem_filter.2 ⟨hv, h3, ?_⟩
          cases vnd with | mk i pt rd kd => simp only [hnv]; simp only at hkv; subst hkv; simp
      | cand k =>
        have hcs := inv.cand_spec v vnd k hnv hkv
        rcases hcs.2.2.2 with ⟨hv1, _⟩ | ⟨hv2, _⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ ?_)))
          exact Finset.mem_filter.2 ⟨hv, h3, by simp [hnv, hkv, hv1]⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ ?_)))
          exact Finset.mem_filter.2 ⟨hv, h3, by simp [hnv, hkv, hv2]⟩
  have hA0 : A0.card ≤ 3 := by
    have hsub : A0 ⊆ Finset.range 3 := fun v hv ↦ Finset.mem_range.2 (Finset.mem_filter.1 hv).2
    exact (Finset.card_le_card hsub).trans (by simp)
  -- For any `v ∈ nbrs` with `3 ≤ v`, `v` lies in `closedBall und.pt (2 * und.rad)` and has
  -- `spawnParent v = some pid` with `und.rad ≤ pnd.rad`.
  have hnbr_prop : ∀ v ∈ nbrs, 3 ≤ v →
      ∃ vnd pid pnd, st.nodes v = some vnd ∧ v ∈ st.active ∧
        dist und.pt vnd.pt ≤ 2 * und.rad ∧
        st.spawnParent v = some pid ∧ st.nodes pid = some pnd ∧ und.rad ≤ pnd.rad := by
    intro v hv h3
    obtain ⟨hv_act, und', vnd, hnu', hnv, hdist, hpr⟩ := (inv.outEdges_iff uid hact v).1 hv
    rw [hnd] at hnu'; have := Option.some.inj hnu'; subst this
    have hv_lt : v < st.nextId := inv.active_lt v hv_act
    obtain ⟨pid, hsp⟩ := Option.isSome_iff_exists.1 (inv.spawn_some v h3 hv_lt)
    obtain ⟨hplt, hpna, pnd, hnp, htele, _⟩ := inv.spawn_spec v vnd pid hnv hsp
    have hrad_le := MergeNode.prioLt_rad_le hpr
    have hd_pu : dist pnd.pt und.pt ≤ pnd.rad + und.rad := by
      have htri := dist_triangle pnd.pt vnd.pt und.pt
      rw [dist_comm pnd.pt vnd.pt, dist_comm vnd.pt und.pt] at htri
      linarith
    have hpr_up := inv.past_pop_prio pid (lt_trans hplt hv_lt) hpna uid hact pnd und hnp hnd hd_pu
    exact ⟨vnd, pid, pnd, hnv, hv_act, by linarith, hsp, hnp, MergeNode.prioLt_rad_le hpr_up⟩
  -- Common packing bound helper for any subset `B ⊆ nbrs` injecting into `S` at level `≥ R / 32`.
  let ptOf (v : ℕ) : P := match st.nodes v with | some vnd => vnd.pt | none => T₁.root
  have hpack_sub : ∀ {S : Finset P} (T : NetTree S) (B : Finset ℕ),
      (∀ v ∈ B, v ∈ nbrs ∧ 3 ≤ v) →
      Set.InjOn ptOf (B : Set ℕ) →
      (∀ v ∈ B, ∀ vnd, st.nodes v = some vnd →
        vnd.pt ∈ S ∧ ∀ l : ℤ, T.level vnd.pt = (l : WithTop ℤ) → und.rad / 32 ≤ (2 : ℝ) ^ l) →
      B.card ≤ Nat.floor ((256 : ℝ) ^ doublingDim P) := by
    intro S T B hB hinj hlev
    let Z := B.image ptOf
    have hZ_card : Z.card = B.card := Finset.card_image_of_injOn hinj
    have hZ_sub : ∀ x ∈ Z, x ∈ S := by
      intro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨vnd, _, _, hnv, _⟩ := hnbr_prop v (hB v hv).1 (hB v hv).2
      simpa [ptOf, hnv] using (hlev v hv vnd hnv).1
    have hZ_lev : ∀ x ∈ Z, ∀ l : ℤ, T.level x = (l : WithTop ℤ) → und.rad / 32 ≤ (2 : ℝ) ^ l := by
      intro x hx l hl; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨vnd, _, _, hnv, _⟩ := hnbr_prop v (hB v hv).1 (hB v hv).2
      have hpt : ptOf v = vnd.pt := by simp [ptOf, hnv]
      rw [hpt] at hl
      exact (hlev v hv vnd hnv).2 l hl
    have hZ_pack : IsRPacked (und.rad / 32) Z := isRPacked_of_level_ge T hZ_sub hZ_lev
    have hZ_ball : (Z : Set P) ⊆ Metric.closedBall und.pt (2 * und.rad) := by
      intro x hx; rw [Finset.mem_coe] at hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨vnd, _, _, hnv, _, hdist, _⟩ := hnbr_prop v (hB v hv).1 (hB v hv).2
      rw [Metric.mem_closedBall, dist_comm]
      simpa [ptOf, hnv] using hdist
    have hbound := standard_packing_lemma (by positivity : (0 : ℝ) < und.rad / 32)
      (by linarith) hZ_pack hZ_ball
    have hratio : 4 * (2 * und.rad) / (und.rad / 32) = 256 := by
      field_simp [hrad_pos.ne']; ring
    rw [hratio, hZ_card] at hbound
    exact Nat.le_floor hbound
  -- Bound `A1` (side-`true` active tree nodes).
  have hA1 : A1.card ≤ Nat.floor ((256 : ℝ) ^ doublingDim P) := by
    have hA1_tree : ∀ v ∈ A1, ∃ vnd bt, st.nodes v = some vnd ∧ vnd.kind = .tree true bt := by
      intro v hv
      have h := (Finset.mem_filter.1 hv).2.2
      cases hnv : st.nodes v with
      | none => simp only [hnv, Bool.false_eq_true] at h
      | some vnd =>
        cases vnd with | mk i pt rd kd =>
          cases kd with
          | cand _ => simp only [hnv, Bool.false_eq_true] at h
          | tree s bt =>
            cases s
            · simp only [hnv, Bool.false_eq_true] at h
            · exact ⟨⟨i, pt, rd, .tree true bt⟩, bt, rfl, rfl⟩
    refine hpack_sub T₁ A1 (fun v hv ↦ ⟨(Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2.1⟩)
      ?_ ?_
    · intro v₁ h1 v₂ h2 hpt
      obtain ⟨vnd₁, bt₁, hnv1, hk1⟩ := hA1_tree v₁ h1
      obtain ⟨vnd₂, bt₂, hnv2, hk2⟩ := hA1_tree v₂ h2
      have ha1 := (inv.outEdges_iff uid hact v₁).1 (Finset.mem_filter.1 h1).1 |>.1
      have ha2 := (inv.outEdges_iff uid hact v₂).1 (Finset.mem_filter.1 h2).1 |>.1
      have heq : vnd₁.pt = vnd₂.pt := by simpa [ptOf, hnv1, hnv2] using hpt
      have hts1 := inv.tree_sub v₁ vnd₁ true bt₁ hnv1 hk1
      have hts2 := inv.tree_sub v₂ vnd₂ true bt₂ hnv2 hk2
      have hsp1 := subtree_spec T₁ (by simpa using hts1.2.2)
      have hsp2 := subtree_spec T₁ (by simpa using hts2.2.2)
      have hx2 : bt₁.pt ∈ bt₂.ptList := by rw [← hts1.1, heq, hts2.1]; exact hsp2.1
      obtain ⟨_, _, huniq⟩ := inv.active_tree_part₁ bt₁.pt (hsp1.2.1 _ hsp1.1)
      exact (huniq v₁ ⟨ha1, vnd₁, bt₁, hnv1, hk1, hsp1.1⟩).trans
        (huniq v₂ ⟨ha2, vnd₂, bt₂, hnv2, hk2, hx2⟩).symm
    · intro v hv vnd hnv
      obtain ⟨vnd', bt, hnv', hk'⟩ := hA1_tree v hv
      rw [hnv] at hnv'; have := Option.some.inj hnv'; subst this
      obtain ⟨vnd'', pid, pnd, hnv'', hv_act, _, hsp, hnp, hprad⟩ :=
        hnbr_prop v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2.1
      rw [hnv] at hnv''; have := Option.some.inj hnv''; subst this
      obtain ⟨pnd', pbt, hnp', hpk', sl, lt, rt, hpbt_eq, hchild⟩ :=
        inv.spawn_tree_child v hv_act vnd true bt pid hnv hk' hsp
      rw [hnp] at hnp'; have := Option.some.inj hnp'; subst this
      have hpts := inv.tree_sub pid pnd true pbt hnp hpk'
      have hns := subtree_node_spec T₁ (by rw [← hpbt_eq]; simpa using hpts.2.2)
      have hp_rad : pnd.rad = 32 * (2 : ℝ) ^ sl := by
        rw [hpts.2.1, hpbt_eq, BallTree.rad_node]; exact hns.1
      have hts := inv.tree_sub v vnd true bt hnv hk'
      rcases hchild with rfl | rfl
      · refine ⟨by rw [hts.1, hns.2.2.2.2.2.2.1]; exact hns.2.1, fun l hl ↦ ?_⟩
        rw [hts.1, hns.2.2.2.2.2.2.1] at hl
        have hlt := T₁.level_lt_parent rt.pt hns.2.2.1 hns.2.2.2.1
        rw [hns.2.2.2.2.1, hns.2.2.2.2.2.1, hl] at hlt
        have hsl_le : sl ≤ l := (WithTop.coe_lt_coe.1 hlt).le
        have hpow : (2 : ℝ) ^ sl ≤ (2 : ℝ) ^ l := zpow_le_zpow_right₀ (by norm_num) hsl_le
        linarith
      · refine ⟨by rw [hts.1]; exact hns.2.2.1, fun l hl ↦ ?_⟩
        rw [hts.1, hns.2.2.2.2.1] at hl
        have hsl : sl = l := WithTop.coe_inj.1 hl
        rw [← hsl]; linarith
  -- Bound `A2` (side-`false` active tree nodes).
  have hA2 : A2.card ≤ Nat.floor ((256 : ℝ) ^ doublingDim P) := by
    have hA2_tree : ∀ v ∈ A2, ∃ vnd bt, st.nodes v = some vnd ∧ vnd.kind = .tree false bt := by
      intro v hv
      have h := (Finset.mem_filter.1 hv).2.2
      cases hnv : st.nodes v with
      | none => simp only [hnv, Bool.false_eq_true] at h
      | some vnd =>
        cases vnd with | mk i pt rd kd =>
          cases kd with
          | cand _ => simp only [hnv, Bool.false_eq_true] at h
          | tree s bt =>
            cases s
            · exact ⟨⟨i, pt, rd, .tree false bt⟩, bt, rfl, rfl⟩
            · simp only [hnv, Bool.false_eq_true] at h
    refine hpack_sub T₂ A2 (fun v hv ↦ ⟨(Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2.1⟩)
      ?_ ?_
    · intro v₁ h1 v₂ h2 hpt
      obtain ⟨vnd₁, bt₁, hnv1, hk1⟩ := hA2_tree v₁ h1
      obtain ⟨vnd₂, bt₂, hnv2, hk2⟩ := hA2_tree v₂ h2
      have ha1 := (inv.outEdges_iff uid hact v₁).1 (Finset.mem_filter.1 h1).1 |>.1
      have ha2 := (inv.outEdges_iff uid hact v₂).1 (Finset.mem_filter.1 h2).1 |>.1
      have heq : vnd₁.pt = vnd₂.pt := by simpa [ptOf, hnv1, hnv2] using hpt
      have hts1 := inv.tree_sub v₁ vnd₁ false bt₁ hnv1 hk1
      have hts2 := inv.tree_sub v₂ vnd₂ false bt₂ hnv2 hk2
      have hsp1 := subtree_spec T₂ (by simpa using hts1.2.2)
      have hsp2 := subtree_spec T₂ (by simpa using hts2.2.2)
      have hx2 : bt₁.pt ∈ bt₂.ptList := by rw [← hts1.1, heq, hts2.1]; exact hsp2.1
      obtain ⟨_, _, huniq⟩ := inv.active_tree_part₂ bt₁.pt (hsp1.2.1 _ hsp1.1)
      exact (huniq v₁ ⟨ha1, vnd₁, bt₁, hnv1, hk1, hsp1.1⟩).trans
        (huniq v₂ ⟨ha2, vnd₂, bt₂, hnv2, hk2, hx2⟩).symm
    · intro v hv vnd hnv
      obtain ⟨vnd', bt, hnv', hk'⟩ := hA2_tree v hv
      rw [hnv] at hnv'; have := Option.some.inj hnv'; subst this
      obtain ⟨vnd'', pid, pnd, hnv'', hv_act, _, hsp, hnp, hprad⟩ :=
        hnbr_prop v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2.1
      rw [hnv] at hnv''; have := Option.some.inj hnv''; subst this
      obtain ⟨pnd', pbt, hnp', hpk', sl, lt, rt, hpbt_eq, hchild⟩ :=
        inv.spawn_tree_child v hv_act vnd false bt pid hnv hk' hsp
      rw [hnp] at hnp'; have := Option.some.inj hnp'; subst this
      have hpts := inv.tree_sub pid pnd false pbt hnp hpk'
      have hns := subtree_node_spec T₂ (by rw [← hpbt_eq]; simpa using hpts.2.2)
      have hp_rad : pnd.rad = 32 * (2 : ℝ) ^ sl := by
        rw [hpts.2.1, hpbt_eq, BallTree.rad_node]; exact hns.1
      have hts := inv.tree_sub v vnd false bt hnv hk'
      rcases hchild with rfl | rfl
      · refine ⟨by rw [hts.1, hns.2.2.2.2.2.2.1]; exact hns.2.1, fun l hl ↦ ?_⟩
        rw [hts.1, hns.2.2.2.2.2.2.1] at hl
        have hlt := T₂.level_lt_parent rt.pt hns.2.2.1 hns.2.2.2.1
        rw [hns.2.2.2.2.1, hns.2.2.2.2.2.1, hl] at hlt
        have hsl_le : sl ≤ l := (WithTop.coe_lt_coe.1 hlt).le
        have hpow : (2 : ℝ) ^ sl ≤ (2 : ℝ) ^ l := zpow_le_zpow_right₀ (by norm_num) hsl_le
        linarith
      · refine ⟨by rw [hts.1]; exact hns.2.2.1, fun l hl ↦ ?_⟩
        rw [hts.1, hns.2.2.2.2.1] at hl
        have hsl : sl = l := WithTop.coe_inj.1 hl
        rw [← hsl]; linarith
  -- Bound `A3` (candidates with `pt ∈ S₁`).
  have hA3 : A3.card ≤ Nat.floor ((256 : ℝ) ^ doublingDim P) := by
    have hA3_cand : ∀ v ∈ A3, ∃ vnd k, st.nodes v = some vnd ∧ vnd.kind = .cand k ∧
        vnd.pt ∈ S₁ := by
      intro v hv
      have h := (Finset.mem_filter.1 hv).2.2
      cases hnv : st.nodes v with
      | none => simp only [hnv, Bool.false_eq_true] at h
      | some vnd =>
        simp only [hnv] at h
        cases hkv : vnd.kind with
        | tree _ _ => rw [hkv, MergeKind.isTree_tree] at h; simp at h
        | cand k => exact ⟨vnd, k, rfl, hkv, h.2⟩
    refine hpack_sub T₁ A3 (fun v hv ↦ ⟨(Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2.1⟩)
      ?_ ?_
    · intro v₁ h1 v₂ h2 hpt
      obtain ⟨vnd₁, k₁, hnv1, hk1, _⟩ := hA3_cand v₁ h1
      obtain ⟨vnd₂, k₂, hnv2, hk2, _⟩ := hA3_cand v₂ h2
      have ha1 := (inv.outEdges_iff uid hact v₁).1 (Finset.mem_filter.1 h1).1 |>.1
      have ha2 := (inv.outEdges_iff uid hact v₂).1 (Finset.mem_filter.1 h2).1 |>.1
      exact inv.active_cand_inj v₁ ha1 v₂ ha2 vnd₁ vnd₂ k₁ k₂ hnv1 hnv2 hk1 hk2
        (by simpa [ptOf, hnv1, hnv2] using hpt)
    · intro v hv vnd hnv
      obtain ⟨vnd', k, hnv', hk', hv1⟩ := hA3_cand v hv
      rw [hnv] at hnv'; have := Option.some.inj hnv'; subst this
      obtain ⟨vnd'', pid, pnd, hnv'', hv_act, _, hsp, hnp, hprad⟩ :=
        hnbr_prop v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2.1
      rw [hnv] at hnv''; have := Option.some.inj hnv''; subst this
      obtain ⟨pnd', hnp', hside⟩ := inv.spawn_cand_lvl v hv_act vnd k pid hnv hk' hsp
      rw [hnp] at hnp'; have := Option.some.inj hnp'; subst this
      refine ⟨hv1, fun l hl ↦ ?_⟩
      rcases hside with ⟨_, hle⟩ | ⟨hv2, _⟩
      · have := hle l hl; linarith
      · exact absurd hv2 (Finset.disjoint_left.1 hdisj hv1)
  -- Bound `A4` (candidates with `pt ∈ S₂`).
  have hA4 : A4.card ≤ Nat.floor ((256 : ℝ) ^ doublingDim P) := by
    have hA4_cand : ∀ v ∈ A4, ∃ vnd k, st.nodes v = some vnd ∧ vnd.kind = .cand k ∧
        vnd.pt ∈ S₂ := by
      intro v hv
      have h := (Finset.mem_filter.1 hv).2.2
      cases hnv : st.nodes v with
      | none => simp only [hnv, Bool.false_eq_true] at h
      | some vnd =>
        simp only [hnv] at h
        cases hkv : vnd.kind with
        | tree _ _ => rw [hkv, MergeKind.isTree_tree] at h; simp at h
        | cand k => exact ⟨vnd, k, rfl, hkv, h.2⟩
    refine hpack_sub T₂ A4 (fun v hv ↦ ⟨(Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2.1⟩)
      ?_ ?_
    · intro v₁ h1 v₂ h2 hpt
      obtain ⟨vnd₁, k₁, hnv1, hk1, _⟩ := hA4_cand v₁ h1
      obtain ⟨vnd₂, k₂, hnv2, hk2, _⟩ := hA4_cand v₂ h2
      have ha1 := (inv.outEdges_iff uid hact v₁).1 (Finset.mem_filter.1 h1).1 |>.1
      have ha2 := (inv.outEdges_iff uid hact v₂).1 (Finset.mem_filter.1 h2).1 |>.1
      exact inv.active_cand_inj v₁ ha1 v₂ ha2 vnd₁ vnd₂ k₁ k₂ hnv1 hnv2 hk1 hk2
        (by simpa [ptOf, hnv1, hnv2] using hpt)
    · intro v hv vnd hnv
      obtain ⟨vnd', k, hnv', hk', hv2⟩ := hA4_cand v hv
      rw [hnv] at hnv'; have := Option.some.inj hnv'; subst this
      obtain ⟨vnd'', pid, pnd, hnv'', hv_act, _, hsp, hnp, hprad⟩ :=
        hnbr_prop v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2.1
      rw [hnv] at hnv''; have := Option.some.inj hnv''; subst this
      obtain ⟨pnd', hnp', hside⟩ := inv.spawn_cand_lvl v hv_act vnd k pid hnv hk' hsp
      rw [hnp] at hnp'; have := Option.some.inj hnp'; subst this
      refine ⟨hv2, fun l hl ↦ ?_⟩
      rcases hside with ⟨hv1, _⟩ | ⟨_, hle⟩
      · exact absurd hv2 (Finset.disjoint_left.1 hdisj hv1)
      · have := hle l hl; linarith
  calc nbrs.card
      ≤ (A0 ∪ (A1 ∪ (A2 ∪ (A3 ∪ A4)))).card := Finset.card_le_card hcover
    _ ≤ A0.card + (A1 ∪ (A2 ∪ (A3 ∪ A4))).card := Finset.card_union_le ..
    _ ≤ A0.card + (A1.card + (A2 ∪ (A3 ∪ A4)).card) :=
        Nat.add_le_add_left (Finset.card_union_le ..) _
    _ ≤ A0.card + (A1.card + (A2.card + (A3 ∪ A4).card)) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le ..) _) _
    _ ≤ A0.card + (A1.card + (A2.card + (A3.card + A4.card))) := by
        have := Finset.card_union_le A3 A4; omega
    _ ≤ 3 + 4 * Nat.floor ((256 : ℝ) ^ doublingDim P) := by omega

/-- **Reblocking count bound**: the total number of subsequent (non-first) candidate re-blockings
across the entire merge is at most `4 * ⌊4 ^ δ⌋ * (|S₁| + |S₂|)`. -/
public theorem MergeInv.reblockLog_length_le {P : Type*} [MetricSpace P] [Finite P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) :
    st.reblockLog.length ≤ 4 * Nat.floor ((4 : ℝ) ^ doublingDim P) * (S₁.card + S₂.card) := by
  classical
  have : Nonempty P := ⟨T₁.root⟩
  let E : Finset (P × ℤ × P) := st.reblockLog.toFinset
  have hnd : st.reblockLog.Nodup := List.Nodup.of_map (fun e ↦ (e.1, e.2.1)) inv.reblockLog_nodup
  have hlen : st.reblockLog.length = E.card := (List.toFinset_card_of_nodup hnd).symm
  rw [hlen]
  -- Group `E` by `(b, isS1, offset)` where `b ∈ S₁ ∪ S₂`, `isS1 : Bool`, `offset : Bool`.
  let U : Finset P := S₁ ∪ S₂
  let bucket (b : P) (isS1 off : Bool) : Finset (P × ℤ × P) :=
    E.filter fun e ↦
      e.2.2 = b ∧
      (if isS1 then e.1 ∈ S₁ ∧ (e.2.1 : WithTop ℤ) ≤ T₁.level e.1
       else e.1 ∈ S₂ ∧ (e.2.1 : WithTop ℤ) ≤ T₂.level e.1) ∧
      (match st.placedLvl b with
       | some (kb : ℤ) => if off then kb = e.2.1 else kb = e.2.1 + 1
       | _ => false)
  have hcover : E ⊆ U.biUnion fun b ↦
      (bucket b true true ∪ bucket b true false) ∪
      (bucket b false true ∪ bucket b false false) := by
    intro ⟨y, k, b⟩ he
    have hmem : (y, k, b) ∈ st.reblockLog := List.mem_toFinset.1 he
    obtain ⟨_, hy_side, _, kb, hplb, hkb⟩ := inv.reblockLog_spec y k b hmem
    have hbU : b ∈ U := Finset.mem_union.2 (inv.placed_mem b (kb : WithTop ℤ) hplb)
    refine Finset.mem_biUnion.2 ⟨b, hbU, ?_⟩
    rcases hy_side with hy1 | hy2
    · refine Finset.mem_union_left _ ?_
      rcases hkb with h0 | h1
      · exact Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨he, rfl, by simp [hy1], by rw [hplb]; simp [h0]⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨he, rfl, by simp [hy1], by rw [hplb]; simp [h1]⟩)
    · refine Finset.mem_union_right _ ?_
      rcases hkb with h0 | h1
      · exact Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨he, rfl, by simp [hy2], by rw [hplb]; simp [h0]⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨he, rfl, by simp [hy2], by rw [hplb]; simp [h1]⟩)
  -- Each bucket has cardinality `≤ Nat.floor (4 ^ doublingDim P)` by `standard_packing_lemma`.
  have hbucket_le : ∀ b isS1 off,
      (bucket b isS1 off).card ≤ Nat.floor ((4 : ℝ) ^ doublingDim P) := by
    intro b isS1 off
    cases hplb : st.placedLvl b with
    | none =>
      have hemp : bucket b isS1 off = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he; have h := (Finset.mem_filter.1 he).2.2.2; simp [hplb] at h
      rw [hemp]; simp
    | some lb =>
      cases lb with
      | top =>
        have hemp : bucket b isS1 off = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he; have h := (Finset.mem_filter.1 he).2.2.2; simp [hplb] at h
        rw [hemp]; simp
      | coe kb =>
        let k0 : ℤ := if off then kb else kb - 1
        let Z : Finset P := (bucket b isS1 off).image Prod.fst
        have hinj : Set.InjOn Prod.fst (bucket b isS1 off : Set (P × ℤ × P)) := by
          rintro ⟨y₁, k₁, b₁⟩ h1 ⟨y₂, k₂, b₂⟩ h2 hy_eq
          dsimp only at hy_eq; subst hy_eq
          have hf1 := (Finset.mem_filter.1 h1).2
          have hf2 := (Finset.mem_filter.1 h2).2
          have hb1 : b₁ = b := hf1.1
          have hb2 : b₂ = b := hf2.1
          have hk1 : k₁ = k0 := by
            have h := hf1.2.2; rw [hplb] at h
            cases off <;> simp only [k0, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
          have hk2 : k₂ = k0 := by
            have h := hf2.2.2; rw [hplb] at h
            cases off <;> simp only [k0, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
          subst hb1; subst hb2; subst hk1; subst hk2; rfl
        have hZ_card : Z.card = (bucket b isS1 off).card := Finset.card_image_of_injOn hinj
        have hZ_ball : (Z : Set P) ⊆ Metric.closedBall b ((2 : ℝ) ^ k0) := by
          intro y hy; rw [Finset.mem_coe] at hy
          obtain ⟨⟨y', k', b'⟩, he, hy'⟩ := Finset.mem_image.1 hy
          dsimp only at hy'; subst hy'
          have hf := Finset.mem_filter.1 he
          have hb' : b' = b := hf.2.1
          have hk' : k' = k0 := by
            have h := hf.2.2.2; rw [hplb] at h
            cases off <;> simp only [k0, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
          have hdist := (inv.reblockLog_spec y' k' b' (List.mem_toFinset.1 hf.1)).2.2.1
          rw [hb', hk'] at hdist
          rw [Metric.mem_closedBall]; exact hdist.le
        have hZ_pack : IsRPacked ((2 : ℝ) ^ k0) Z := by
          rw [isRPacked_iff]
          intro y₁ h1 y₂ h2 hy12
          obtain ⟨⟨y₁', k₁, _⟩, he1, hy1⟩ := Finset.mem_image.1 h1
          dsimp only at hy1; subst hy1
          obtain ⟨⟨y₂', k₂, _⟩, he2, hy2⟩ := Finset.mem_image.1 h2
          dsimp only at hy2; subst hy2
          have hf1 := (Finset.mem_filter.1 he1).2
          have hf2 := (Finset.mem_filter.1 he2).2
          have hk1 : k₁ = k0 := by
            have h := hf1.2.2; rw [hplb] at h
            cases off <;> simp only [k0, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
          have hk2 : k₂ = k0 := by
            have h := hf2.2.2; rw [hplb] at h
            cases off <;> simp only [k0, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega
          rw [hk1] at hf1; rw [hk2] at hf2
          cases isS1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hf1 hf2
            exact T₂.packing y₁' hf1.2.1.1 y₂' hf2.2.1.1 hy12 k0 hf1.2.1.2 hf2.2.1.2
          · simp only [↓reduceIte] at hf1 hf2
            exact T₁.packing y₁' hf1.2.1.1 y₂' hf2.2.1.1 hy12 k0 hf1.2.1.2 hf2.2.1.2
        have h2k0 : (0 : ℝ) < (2 : ℝ) ^ k0 := by positivity
        have hbound := standard_packing_lemma h2k0 (by linarith) hZ_pack hZ_ball
        have hratio : 4 * (2 : ℝ) ^ k0 / (2 : ℝ) ^ k0 = 4 := by field_simp [h2k0.ne']
        rw [hratio, hZ_card] at hbound
        exact Nat.le_floor hbound
  have hU_card : U.card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
  calc E.card
      ≤ (U.biUnion fun b ↦
          (bucket b true true ∪ bucket b true false) ∪
          (bucket b false true ∪ bucket b false false)).card := Finset.card_le_card hcover
    _ ≤ ∑ b ∈ U, ((bucket b true true ∪ bucket b true false) ∪
          (bucket b false true ∪ bucket b false false)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ U, (4 * Nat.floor ((4 : ℝ) ^ doublingDim P)) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have h1 := Finset.card_union_le (bucket b true true ∪ bucket b true false)
          (bucket b false true ∪ bucket b false false)
        have h2 := Finset.card_union_le (bucket b true true) (bucket b true false)
        have h3 := Finset.card_union_le (bucket b false true) (bucket b false false)
        have b1 := hbucket_le b true true
        have b2 := hbucket_le b true false
        have b3 := hbucket_le b false true
        have b4 := hbucket_le b false false
        omega
    _ = U.card * (4 * Nat.floor ((4 : ℝ) ^ doublingDim P)) := by simp
    _ ≤ (S₁.card + S₂.card) * (4 * Nat.floor ((4 : ℝ) ^ doublingDim P)) :=
        Nat.mul_le_mul_right _ hU_card
    _ = 4 * Nat.floor ((4 : ℝ) ^ doublingDim P) * (S₁.card + S₂.card) := by ring

/-- **Total merge step bound**: any state satisfying `MergeInv` and the per-pop degree bound
`PoppedDegBound (3 + 4 * ⌊256 ^ δ⌋)` has total operation count at most
`64 * 2 ^ (10 * δ) * (|S₁| + |S₂|)`. -/
public theorem MergeInv.steps_le {P : Type*} [MetricSpace P] [Finite P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hdisj : Disjoint S₁ S₂)
    (hpb : PoppedDegBound (3 + 4 * Nat.floor ((256 : ℝ) ^ doublingDim P)) st) :
    (st.steps : ℝ) ≤ 64 * (2 : ℝ) ^ (10 * doublingDim P) * (S₁.card + S₂.card : ℝ) := by
  classical
  have hne_roots : T₁.root ≠ T₂.root := fun h ↦
    Finset.disjoint_left.1 hdisj T₁.root_mem (h ▸ T₂.root_mem)
  have : Nontrivial P := ⟨⟨T₁.root, T₂.root, hne_roots⟩⟩
  have hδ1 : 1 ≤ doublingDim P := one_le_doublingDim P
  set B := 3 + 4 * Nat.floor ((256 : ℝ) ^ doublingDim P)
  have hsum_le : (st.poppedLog.map fun e ↦ 1 + e.2).sum ≤ st.poppedLog.length * (1 + B) := by
    have haux : ∀ (L : List (ℕ × ℕ)), (∀ u d, (u, d) ∈ L → d ≤ B) →
        (L.map fun e ↦ 1 + e.2).sum ≤ L.length * (1 + B) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hL
        have hhd : hd.2 ≤ B := hL hd.1 hd.2 (List.mem_cons_self ..)
        have htl := ih (fun u d hu ↦ hL u d (List.mem_cons_of_mem _ hu))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    exact haux st.poppedLog ((poppedDegBound_iff B st).1 hpb)
  have htree_le := inv.activeTreeCount_le hdisj
  have hpl_le : placedNonRootCount S₁ S₂ T₁.root st ≤ S₁.card + S₂.card := by
    rw [placedNonRootCount_eq]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le S₁ S₂)
    exact @Finset.filter_subset _ _ (fun _ ↦ Classical.propDecidable _) _
  have hfb_le : st.firstBlockLog.length ≤ S₁.card + S₂.card := by
    have hsub : st.firstBlockLog.toFinset ⊆ S₁ ∪ S₂ := fun x hx ↦
      Finset.mem_union.2 (inv.firstBlockLog_sub x (List.mem_toFinset.1 hx))
    calc st.firstBlockLog.length
        = st.firstBlockLog.toFinset.card :=
          (List.toFinset_card_of_nodup inv.firstBlockLog_nodup).symm
      _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
  have hrb_le := inv.reblockLog_length_le
  have hpop_len : st.poppedLog.length ≤
      (3 + 4 * Nat.floor ((4 : ℝ) ^ doublingDim P)) * (S₁.card + S₂.card) := by
    rw [inv.popped_count_eq]
    have h1 : activeTreeCount st true - 1 + (activeTreeCount st false - 1) ≤ S₁.card + S₂.card := by
      omega
    have hmul : (3 + 4 * Nat.floor ((4 : ℝ) ^ doublingDim P)) * (S₁.card + S₂.card) =
        3 * (S₁.card + S₂.card) +
          4 * Nat.floor ((4 : ℝ) ^ doublingDim P) * (S₁.card + S₂.card) := by ring
    omega
  have hsteps_nat : st.steps ≤
      3 + (3 + 4 * Nat.floor ((4 : ℝ) ^ doublingDim P)) * (S₁.card + S₂.card) * (1 + B) := by
    rw [inv.steps_eq]
    exact Nat.add_le_add_left (hsum_le.trans (Nat.mul_le_mul_right (1 + B) hpop_len)) 3
  -- Real arithmetic using `4^δ = 2^(2δ) ≥ 4`, `256^δ = 2^(8δ) ≥ 256`, `|S₁| + |S₂| ≥ 2`.
  have h4_eq : (4 : ℝ) ^ doublingDim P = (2 : ℝ) ^ (2 * doublingDim P) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h256_eq : (256 : ℝ) ^ doublingDim P = (2 : ℝ) ^ (8 * doublingDim P) := by
    have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
    rw [h256, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h4_ge : (4 : ℝ) ≤ (4 : ℝ) ^ doublingDim P := by
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 : ℝ) ^ doublingDim P := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
  have h256_ge : (256 : ℝ) ≤ (256 : ℝ) ^ doublingDim P := by
    calc (256 : ℝ) = (256 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 256).symm
      _ ≤ (256 : ℝ) ^ doublingDim P := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
  have hfl4 : ((Nat.floor ((4 : ℝ) ^ doublingDim P) : ℕ) : ℝ) ≤ (4 : ℝ) ^ doublingDim P :=
    Nat.floor_le (by positivity)
  have hfl256 : ((Nat.floor ((256 : ℝ) ^ doublingDim P) : ℕ) : ℝ) ≤ (256 : ℝ) ^ doublingDim P :=
    Nat.floor_le (by positivity)
  have hf1 : (3 + 4 * (Nat.floor ((4 : ℝ) ^ doublingDim P) : ℝ)) ≤
      5 * (4 : ℝ) ^ doublingDim P := by linarith
  have hf2 : ((1 + B : ℕ) : ℝ) ≤ 5 * (256 : ℝ) ^ doublingDim P := by
    dsimp [B]; push_cast; linarith
  have hcard_ge : (2 : ℝ) ≤ (S₁.card + S₂.card : ℝ) := by
    have h1 : 1 ≤ S₁.card := Finset.card_pos.2 ⟨T₁.root, T₁.root_mem⟩
    have h2 : 1 ≤ S₂.card := Finset.card_pos.2 ⟨T₂.root, T₂.root_mem⟩
    exact_mod_cast (by omega : 2 ≤ S₁.card + S₂.card)
  have hprod : (4 : ℝ) ^ doublingDim P * (256 : ℝ) ^ doublingDim P =
      (2 : ℝ) ^ (10 * doublingDim P) := by
    rw [h4_eq, h256_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have h210_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * doublingDim P) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hcast : (st.steps : ℝ) ≤
      3 + (3 + 4 * (Nat.floor ((4 : ℝ) ^ doublingDim P) : ℝ)) *
        (S₁.card + S₂.card : ℝ) * ((1 + B : ℕ) : ℝ) := by
    exact_mod_cast hsteps_nat
  have hmul_le : (3 + 4 * (Nat.floor ((4 : ℝ) ^ doublingDim P) : ℝ)) *
      (S₁.card + S₂.card : ℝ) * ((1 + B : ℕ) : ℝ) ≤
      25 * (2 : ℝ) ^ (10 * doublingDim P) * (S₁.card + S₂.card : ℝ) := by
    have h1 : (3 + 4 * (Nat.floor ((4 : ℝ) ^ doublingDim P) : ℝ)) * ((1 + B : ℕ) : ℝ) ≤
        (5 * (4 : ℝ) ^ doublingDim P) * (5 * (256 : ℝ) ^ doublingDim P) :=
      mul_le_mul hf1 hf2 (by positivity) (by positivity)
    have h2 : (5 * (4 : ℝ) ^ doublingDim P) * (5 * (256 : ℝ) ^ doublingDim P) =
        25 * (2 : ℝ) ^ (10 * doublingDim P) := by rw [← hprod]; ring
    rw [h2] at h1
    calc (3 + 4 * (Nat.floor ((4 : ℝ) ^ doublingDim P) : ℝ)) *
          (S₁.card + S₂.card : ℝ) * ((1 + B : ℕ) : ℝ)
        = ((3 + 4 * (Nat.floor ((4 : ℝ) ^ doublingDim P) : ℝ)) * ((1 + B : ℕ) : ℝ)) *
          (S₁.card + S₂.card : ℝ) := by ring
      _ ≤ (25 * (2 : ℝ) ^ (10 * doublingDim P)) * (S₁.card + S₂.card : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 25 * (2 : ℝ) ^ (10 * doublingDim P) * (S₁.card + S₂.card : ℝ) := by ring
  have h3_le : (3 : ℝ) ≤ 3 * (2 : ℝ) ^ (10 * doublingDim P) * (S₁.card + S₂.card : ℝ) := by
    nlinarith
  linarith

/-! ### `mergeNetTrees`: extracting the merged `NetTree (S₁ ∪ S₂)` (Lemma 2.3, bullet 2) -/

/-- Compute valid lower/upper integer level bounds `(kFloor, kCap)` for merging `T₁` and `T₂`. -/
public noncomputable def mergeLevelBounds {P : Type*} [MetricSpace P] [DecidableEq P]
    {S₁ S₂ : Finset P} (T₁ : NetTree S₁) (T₂ : NetTree S₂) : ℤ × ℤ :=
  let L₂ : ℤ := Int.floor (Real.logb 2 (dist T₁.root T₂.root))
  let U : Finset P := S₁ ∪ S₂
  let distLvls : Finset ℤ :=
    ((U ×ˢ U).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ Int.floor (Real.logb 2 (dist p.1 p.2))
  let lvls₁ : Finset ℤ := (S₁.erase T₁.root).image T₁.intLevel
  let lvls₂ : Finset ℤ := (S₂.erase T₂.root).image T₂.intLevel
  let allLow : Finset ℤ := insert L₂ (distLvls ∪ lvls₁ ∪ lvls₂)
  let allHigh : Finset ℤ := insert L₂ ((lvls₁ ∪ lvls₂).image (· + 1))
  (allLow.inf' (Finset.insert_nonempty L₂ _) id, allHigh.sup' (Finset.insert_nonempty L₂ _) id)

private lemma mergeLevelBounds_spec {P : Type*} [MetricSpace P] [DecidableEq P]
    {S₁ S₂ : Finset P} (T₁ : NetTree S₁) (T₂ : NetTree S₂) :
    let b := mergeLevelBounds T₁ T₂
    b.1 ≤ Int.floor (Real.logb 2 (dist T₁.root T₂.root)) ∧
    (∀ a, (a ∈ S₁ ∨ a ∈ S₂) → ∀ c, (c ∈ S₁ ∨ c ∈ S₂) → a ≠ c →
      b.1 ≤ Int.floor (Real.logb 2 (dist a c))) ∧
    (∀ x ∈ S₁, x ≠ T₁.root → b.1 ≤ T₁.intLevel x) ∧
    (∀ x ∈ S₂, x ≠ T₂.root → b.1 ≤ T₂.intLevel x) ∧
    (∀ x ∈ S₁, x ≠ T₁.root → T₁.intLevel x + 1 ≤ b.2) ∧
    (∀ x ∈ S₂, x ≠ T₂.root → T₂.intLevel x + 1 ≤ b.2) := by
  unfold mergeLevelBounds
  dsimp only
  refine ⟨Finset.inf'_le id (Finset.mem_insert_self ..), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha c hc hac
    refine Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ ?_)))
    exact Finset.mem_image.2 ⟨(a, c), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_union.2 ha, Finset.mem_union.2 hc⟩, hac⟩, rfl⟩
  · intro x hx hne
    refine Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ ?_)))
    exact Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hne, hx⟩, rfl⟩
  · intro x hx hne
    refine Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hne, hx⟩, rfl⟩
  · intro x hx hne
    refine Finset.le_sup' id (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.2 ⟨T₁.intLevel x, Finset.mem_union_left _
      (Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hne, hx⟩, rfl⟩), rfl⟩
  · intro x hx hne
    refine Finset.le_sup' id (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.2 ⟨T₂.intLevel x, Finset.mem_union_right _
      (Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hne, hx⟩, rfl⟩), rfl⟩

/-- Final state obtained by running the local-maximum dual-tree merge to termination. -/
public noncomputable def mergeFinalState {P : Type*} [MetricSpace P] [DecidableEq P]
    {S₁ S₂ : Finset P} (T₁ : NetTree S₁) (T₂ : NetTree S₂) : MergeState P :=
  let b := mergeLevelBounds T₁ T₂
  let init := MergeState.mergeInit T₁ T₂
  mergeRunFuel (mergeMeasure S₁ S₂ b.1 b.2 init) init

/-- `mergeFinalState T₁ T₂` satisfies `MergeInv` and has empty `readySet`. -/
public theorem mergeFinalState_inv_done {P : Type*} [MetricSpace P] [DecidableEq P]
    {S₁ S₂ : Finset P} (T₁ : NetTree S₁) (T₂ : NetTree S₂) (hdisj : Disjoint S₁ S₂) :
    let b := mergeLevelBounds T₁ T₂
    MergeInv T₁ T₂ b.1 (mergeFinalState T₁ T₂) ∧
    ¬ (mergeFinalState T₁ T₂).readySet.Nonempty := by
  classical
  have hb := mergeLevelBounds_spec T₁ T₂
  set b := mergeLevelBounds T₁ T₂
  set init := MergeState.mergeInit T₁ T₂
  have hinit := mergeInit_inv T₁ T₂ hdisj b.1 hb.1
  have htriv : ∀ st, MergeInv T₁ T₂ b.1 st →
      ∀ uid ∈ st.readySet, (st.outEdges uid).card ≤ 2 * (S₁.card + S₂.card) := by
    intro st inv uid hready
    have hact : uid ∈ st.active := (readySet_mem_iff st uid).1 hready |>.1
    have hsub : st.outEdges uid ⊆ st.active :=
      (inv.outEdges_sub_erase hact).trans (Finset.erase_subset uid st.active)
    let T1set := st.active.filter fun id ↦
      match st.nodes id with | some ⟨_, _, _, .tree s _⟩ => s = true | _ => false
    let T2set := st.active.filter fun id ↦
      match st.nodes id with | some ⟨_, _, _, .tree s _⟩ => s = false | _ => false
    let Cset := st.active.filter fun id ↦
      match st.nodes id with | some nd => nd.kind.isTree = false | none => false
    have hcov : st.active ⊆ T1set ∪ (T2set ∪ Cset) := by
      intro id hid
      obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.1 ((inv.nodes_dom id).1 (inv.active_lt id hid))
      cases hk : nd.kind with
      | cand k =>
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hid, by simp [hnd, hk]⟩))
      | tree s bt =>
        cases s
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hid, ?_⟩))
          cases nd with | mk i pt rd kd => simp only [hnd]; simp only at hk; subst hk; rfl
        · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hid, ?_⟩)
          cases nd with | mk i pt rd kd => simp only [hnd]; simp only at hk; subst hk; rfl
    have hT1 : T1set.card ≤ S₁.card := by
      have := (inv.activeTreeCount_le hdisj).1
      rwa [activeTreeCount_eq] at this
    have hT2 : T2set.card ≤ S₂.card := by
      have := (inv.activeTreeCount_le hdisj).2.1
      rwa [activeTreeCount_eq] at this
    have hC : Cset.card ≤ S₁.card + S₂.card := by
      let ptOf (id : ℕ) : P := match st.nodes id with | some nd => nd.pt | none => T₁.root
      have hC_cand : ∀ id ∈ Cset, ∃ nd k, st.nodes id = some nd ∧ nd.kind = .cand k := by
        intro id hid
        have h := (Finset.mem_filter.1 hid).2
        cases hnd : st.nodes id with
        | none => simp only [hnd, Bool.false_eq_true] at h
        | some nd =>
          simp only [hnd] at h
          cases hk : nd.kind with
          | tree _ _ => rw [hk, MergeKind.isTree_tree] at h; simp at h
          | cand k => exact ⟨nd, k, rfl, hk⟩
      have hinj : Set.InjOn ptOf (Cset : Set ℕ) := by
        intro id₁ h1 id₂ h2 hpt
        obtain ⟨nd₁, k₁, hn1, hk1⟩ := hC_cand id₁ h1
        obtain ⟨nd₂, k₂, hn2, hk2⟩ := hC_cand id₂ h2
        exact inv.active_cand_inj id₁ (Finset.mem_filter.1 h1).1 id₂ (Finset.mem_filter.1 h2).1
          nd₁ nd₂ k₁ k₂ hn1 hn2 hk1 hk2 (by simpa [ptOf, hn1, hn2] using hpt)
      have himg : Cset.image ptOf ⊆ S₁ ∪ S₂ := by
        intro x hx; obtain ⟨id, hid, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨nd, k, hnd, hk⟩ := hC_cand id hid
        have hcs := (inv.cand_spec id nd k hnd hk).2.2.2
        rw [Finset.mem_union]
        rcases hcs with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (by simpa [ptOf, hnd] using h1)
        · exact Or.inr (by simpa [ptOf, hnd] using h2)
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg).trans (Finset.card_union_le S₁ S₂)
    calc (st.outEdges uid).card
        ≤ st.active.card := Finset.card_le_card hsub
      _ ≤ (T1set ∪ (T2set ∪ Cset)).card := Finset.card_le_card hcov
      _ ≤ T1set.card + (T2set ∪ Cset).card := Finset.card_union_le ..
      _ ≤ T1set.card + (T2set.card + Cset.card) := Nat.add_le_add_left (Finset.card_union_le ..) _
      _ ≤ 2 * (S₁.card + S₂.card) := by omega
  have hrun := mergeRunFuel_inv_done (B := 2 * (S₁.card + S₂.card)) hdisj hb.2.1 hb.2.2.1
    hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 htriv
    (mergeMeasure S₁ S₂ b.1 b.2 init) init hinit (mergeInit_poppedDegBound T₁ T₂ _) le_rfl
  exact ⟨hrun.1, hrun.2.2⟩

/-- On a finite metric space, `mergeFinalState T₁ T₂` satisfies `PoppedDegBound (3 + 4⌊256^δ⌋)`. -/
public theorem mergeFinalState_poppedDegBound {P : Type*} [MetricSpace P] [Finite P]
    [DecidableEq P] {S₁ S₂ : Finset P} (T₁ : NetTree S₁) (T₂ : NetTree S₂)
    (hdisj : Disjoint S₁ S₂) :
    PoppedDegBound (3 + 4 * Nat.floor ((256 : ℝ) ^ doublingDim P)) (mergeFinalState T₁ T₂) := by
  have hb := mergeLevelBounds_spec T₁ T₂
  set b := mergeLevelBounds T₁ T₂
  set init := MergeState.mergeInit T₁ T₂
  have hinit := mergeInit_inv T₁ T₂ hdisj b.1 hb.1
  have hrun := mergeRunFuel_inv_done
    (B := 3 + 4 * Nat.floor ((256 : ℝ) ^ doublingDim P))
    hdisj hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    (fun st inv uid hready ↦ inv.deg_le_of_ready hdisj hready)
    (mergeMeasure S₁ S₂ b.1 b.2 init) init hinit (mergeInit_poppedDegBound T₁ T₂ _) le_rfl
  exact hrun.2.1

/-- **Linear-time net-tree merge (`lem:construction`, bullet 2, `main.tex:299`)**: merges two
disjoint compressed net-trees `T₁ : NetTree S₁` and `T₂ : NetTree S₂` into `NetTree (S₁ ∪ S₂)`
and returns `(mergedTree, exactOperationCount)`. -/
public noncomputable def mergeNetTrees {P : Type*} [MetricSpace P] [DecidableEq P]
    {S₁ S₂ : Finset P} (T₁ : NetTree S₁) (T₂ : NetTree S₂) (hdisj : Disjoint S₁ S₂) :
    NetTree (S₁ ∪ S₂) × ℕ := by
  have hdone := mergeFinalState_inv_done T₁ T₂ hdisj
  set st := mergeFinalState T₁ T₂
  have inv : MergeInv T₁ T₂ (mergeLevelBounds T₁ T₂).1 st := hdone.1
  have hempty : ¬ st.readySet.Nonempty := hdone.2
  have hall := inv.all_placed_of_readySet_empty hempty
  let levelFn : P → WithTop ℤ := fun x ↦ (st.placedLvl x).getD ⊤
  have hpl_some : ∀ x ∈ S₁ ∪ S₂, st.placedLvl x = some (levelFn x) := by
    intro x hx
    have hne := hall.2 x (Finset.mem_union.1 hx)
    cases hl : st.placedLvl x with
    | none => exact absurd hl hne
    | some l => simp [levelFn, hl]
  have hroot_lvl : levelFn T₁.root = ⊤ := by
    simp [levelFn, inv.placed_root₁]
  let parentFn : P → P := fun x ↦ if x = T₁.root then T₁.root else st.placedPar x
  let tree : NetTree (S₁ ∪ S₂) :=
    { root := T₁.root
      level := levelFn
      parent := parentFn
      children := st.placedCh
      root_mem := Finset.mem_union_left S₂ T₁.root_mem
      level_root := hroot_lvl
      parent_root := by simp [parentFn]
      level_ne_top := fun p hp hne htop ↦ by
        have h1 := hpl_some p hp; rw [htop] at h1
        exact hne (inv.placed_ne_top p h1)
      parent_mem := fun p hp hne ↦ by
        have h1 := hpl_some p hp
        cases hlp : levelFn p with
        | top => rw [hlp] at h1; exact absurd (inv.placed_ne_top p h1) hne
        | coe k =>
          rw [hlp] at h1
          obtain ⟨_, ql, hql, _, _⟩ := inv.placed_parent_spec p k h1
          have hmem : st.placedPar p ∈ S₁ ∪ S₂ := Finset.mem_union.2 (inv.placed_mem _ ql hql)
          simpa [parentFn, hne] using hmem
      level_lt_parent := fun p hp hne ↦ by
        have h1 := hpl_some p hp
        cases hlp : levelFn p with
        | top => rw [hlp] at h1; exact absurd (inv.placed_ne_top p h1) hne
        | coe k =>
          rw [hlp] at h1
          obtain ⟨_, ql, hql, hlt, _⟩ := inv.placed_parent_spec p k h1
          have hpar_lvl : levelFn (parentFn p) = ql := by
            simp only [parentFn, hne, ↓reduceIte, levelFn, hql, Option.getD_some]
          rw [hpar_lvl]; exact hlt
      dist_parent_lt := fun p hp hne k hk ↦ by
        have h1 := hpl_some p hp; rw [hk] at h1
        obtain ⟨_, _, _, _, hdist⟩ := inv.placed_parent_spec p k h1
        simpa [parentFn, hne] using hdist
      packing := fun p hp q hq hpq k hkp hkq ↦
        inv.placed_packing p (levelFn p) q (levelFn q) (hpl_some p hp) (hpl_some q hq) hpq k hkp hkq
      covering := fun k x hx ↦ by
        -- Helper: at termination, Disjunct 1 of `level_coverage_status` must hold.
        have hcov_term : ∀ w,
            ((w ∈ S₁ ∧ w ≠ T₁.root ∧ ((k - 1 : ℤ) : WithTop ℤ) ≤ T₁.level w) ∨
             (w ∈ S₂ ∧ w ≠ T₂.root ∧ ((k - 1 : ℤ) : WithTop ℤ) ≤ T₂.level w) ∨
             (w = T₂.root ∧ k ≤ Int.floor (Real.logb 2 (dist T₁.root T₂.root)))) →
            ∃ a ∈ S₁ ∪ S₂, (k : WithTop ℤ) ≤ levelFn a ∧ dist w a < (2 : ℝ) ^ k := by
          intro w hw
          rcases inv.level_coverage_status w k hw with ⟨a, la, hpla, hla, hda⟩ |
            ⟨cid, hcid, cnd, k', hcnd, hck, _, _⟩ |
            ⟨tid, htid, tnd, s, bt, htnd, htk, hwmem, hwne, _, _⟩
          · refine ⟨a, Finset.mem_union.2 (inv.placed_mem a la hpla), ?_, hda⟩
            simp only [levelFn, hpla, Option.getD_some]; exact hla
          · have hnp := hall.1 cid hcid cnd hcnd
            rw [hck, MergeKind.isPoppable_cand] at hnp; simp at hnp
          · cases hbtc : bt with
            | leaf q =>
              rw [hbtc, BallTree.ptList_leaf, List.mem_singleton] at hwmem
              rw [hbtc, BallTree.pt_leaf] at hwne; exact absurd hwmem hwne
            | node p r sl lt rt =>
              have hnp := hall.1 tid htid tnd htnd
              rw [htk, hbtc, MergeKind.isPoppable_node] at hnp; simp at hnp
        have h2pow : 2 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
          rw [mul_comm, ← zpow_add_one₀ (by norm_num)]; congr 1; omega
        rcases Finset.mem_union.1 hx with hx1 | hx2
        · obtain ⟨w, hw1, hlev, hxw⟩ := T₁.covering (k - 1) x hx1
          rw [h2pow] at hxw
          by_cases hwr : w = T₁.root
          · refine ⟨T₁.root, Finset.mem_union_left S₂ T₁.root_mem,
              by rw [hroot_lvl]; exact le_top, ?_⟩
            rw [hwr] at hxw
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            linarith
          · obtain ⟨a, haU, hla, hwa⟩ := hcov_term w (Or.inl ⟨hw1, hwr, hlev⟩)
            refine ⟨a, haU, hla, ?_⟩
            have htri := dist_triangle x w a; linarith
        · obtain ⟨w, hw2, hlev, hxw⟩ := T₂.covering (k - 1) x hx2
          rw [h2pow] at hxw
          by_cases hwr : w = T₂.root
          · by_cases hkL : k ≤ Int.floor (Real.logb 2 (dist T₁.root T₂.root))
            · obtain ⟨a, haU, hla, hwa⟩ := hcov_term w (Or.inr (Or.inr ⟨hwr, hkL⟩))
              refine ⟨a, haU, hla, ?_⟩
              have htri := dist_triangle x w a; linarith
            · push Not at hkL
              have hne_r : T₁.root ≠ T₂.root := fun h ↦
                Finset.disjoint_left.1 hdisj T₁.root_mem (h ▸ T₂.root_mem)
              have hd_pos : 0 < dist T₁.root T₂.root := dist_pos.2 hne_r
              have hd_lt : dist T₁.root T₂.root <
                  (2 : ℝ) ^ (Int.floor (Real.logb 2 (dist T₁.root T₂.root)) + 1) := by
                have h1 : Real.logb 2 (dist T₁.root T₂.root) <
                    ((Int.floor (Real.logb 2 (dist T₁.root T₂.root)) + 1 : ℤ) : ℝ) := by
                  push_cast; exact Int.lt_floor_add_one _
                have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
                rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos, Real.rpow_intCast] at h2
                exact h2
              have hpow : (2 : ℝ) ^ (Int.floor (Real.logb 2 (dist T₁.root T₂.root)) + 1) ≤
                  (2 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
              refine ⟨T₁.root, Finset.mem_union_left S₂ T₁.root_mem,
                by rw [hroot_lvl]; exact le_top, ?_⟩
              rw [hwr] at hxw
              have htri := dist_triangle x T₂.root T₁.root
              rw [dist_comm T₂.root T₁.root] at htri
              linarith
          · obtain ⟨a, haU, hla, hwa⟩ := hcov_term w (Or.inr (Or.inl ⟨hw2, hwr, hlev⟩))
            refine ⟨a, haU, hla, ?_⟩
            have htri := dist_triangle x w a; linarith
      children_nodup := fun p _ ↦ inv.placed_ch_nodup p
      mem_children_iff := fun p _ c ↦ by
        rw [inv.placed_ch_mem p c]
        constructor
        · rintro ⟨⟨kc, hkc⟩, hpc⟩
          have hcU : c ∈ S₁ ∪ S₂ := Finset.mem_union.2 (inv.placed_mem c _ hkc)
          have hc_ne : c ≠ T₁.root := (inv.placed_parent_spec c kc hkc).1
          exact ⟨hcU, hc_ne, by simp [parentFn, hc_ne, hpc]⟩
        · rintro ⟨hcU, hc_ne, hpc⟩
          have h1 := hpl_some c hcU
          cases hlc : levelFn c with
          | top => rw [hlc] at h1; exact absurd (inv.placed_ne_top c h1) hc_ne
          | coe kc =>
            rw [hlc] at h1
            exact ⟨⟨kc, h1⟩, by simpa [parentFn, hc_ne] using hpc⟩
      children_sorted := fun p _ ↦
        (inv.placed_ch_sorted p).imp_of_mem fun {c₁ c₂} hc₁ hc₂ h ↦ by
          obtain ⟨⟨k₁, hk1⟩, _⟩ := (inv.placed_ch_mem p c₁).1 hc₁
          obtain ⟨⟨k₂, hk2⟩, _⟩ := (inv.placed_ch_mem p c₂).1 hc₂
          have h1 : levelFn c₁ = (k₁ : WithTop ℤ) := by simp [levelFn, hk1]
          have h2 : levelFn c₂ = (k₂ : WithTop ℤ) := by simp [levelFn, hk2]
          rw [h1, h2]; exact h _ _ hk1 hk2 }
  exact (tree, st.steps)

/-- **Lemma 2.3 (bullet 2, `lem:construction`, `main.tex:299`)**:
Merging two disjoint greedy trees `T₁ : NetTree S₁` and `T₂ : NetTree S₂` in a finite metric space
of doubling dimension `δ` runs in at most `64 * 2 ^ (10 * δ) * (|S₁| + |S₂|) = 2^{O(δ)}(|S₁|+|S₂|)`
operations. -/
public theorem mergeNetTrees_steps_le {P : Type*} [MetricSpace P] [Finite P] [DecidableEq P]
    {S₁ S₂ : Finset P} (T₁ : NetTree S₁) (T₂ : NetTree S₂) (hdisj : Disjoint S₁ S₂) :
    ((mergeNetTrees T₁ T₂ hdisj).2 : ℝ) ≤
      64 * (2 : ℝ) ^ (10 * doublingDim P) * (S₁.card + S₂.card : ℝ) := by
  have hsteps_eq : (mergeNetTrees T₁ T₂ hdisj).2 = (mergeFinalState T₁ T₂).steps := by
    unfold mergeNetTrees; rfl
  rw [hsteps_eq]
  exact (mergeFinalState_inv_done T₁ T₂ hdisj).1.steps_le hdisj
    (mergeFinalState_poppedDegBound T₁ T₂ hdisj)

/-! ### Balanced divide-and-conquer `buildNetTree` (Lemma 2.3, bullets 1 and 3) -/

/-- Helper splitting any `Finset P` with `2 ≤ S.card` into two disjoint nonempty halves of sizes
`S.card / 2` and `S.card - S.card / 2`. -/
private noncomputable def splitFinsetHalf {P : Type*} [DecidableEq P] (S : Finset P)
    (h2 : 2 ≤ S.card) :
    { p : Finset P × Finset P //
      p.1.card = S.card / 2 ∧ p.2.card = S.card - S.card / 2 ∧
      p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = S } := by
  let L := S.toList
  have hL_nd : L.Nodup := Finset.nodup_toList S
  have hL_len : L.length = S.card := Finset.length_toList S
  let m := S.card / 2
  let L₁ := L.take m
  let L₂ := L.drop m
  have hcat : L₁ ++ L₂ = L := List.take_append_drop m L
  have hnd_app := List.nodup_append.1 (hcat ▸ hL_nd)
  let S₁ := L₁.toFinset
  let S₂ := L₂.toFinset
  have hc1 : S₁.card = m := by
    rw [List.toFinset_card_of_nodup hnd_app.1, List.length_take, hL_len]
    omega
  have hc2 : S₂.card = S.card - m := by
    rw [List.toFinset_card_of_nodup hnd_app.2.1, List.length_drop, hL_len]
  have hne1 : S₁.Nonempty := Finset.card_pos.1 (by omega)
  have hne2 : S₂.Nonempty := Finset.card_pos.1 (by omega)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hnd_app.2.2 x (List.mem_toFinset.1 hx1) x (List.mem_toFinset.1 hx2) rfl
  have hunion : S₁ ∪ S₂ = S := by
    ext x
    simp only [Finset.mem_union, S₁, S₂, List.mem_toFinset, ← List.mem_append, hcat, L,
      Finset.mem_toList]
  exact ⟨(S₁, S₂), hc1, hc2, hne1, hne2, hdisj, hunion⟩

/-- **Balanced divide-and-conquer greedy tree construction (`lem:construction`, bullet 1,
`main.tex:298`)**: builds a compressed net-tree `NetTree S` on any nonempty `S : Finset P` by
recursively halving `S` and merging via `mergeNetTrees`, returning `(tree, exactOperationCount)`. -/
public noncomputable def buildNetTree {P : Type*} [MetricSpace P] [DecidableEq P]
    (S : Finset P) (hS : S.Nonempty) : NetTree S × ℕ :=
  if h2 : 2 ≤ S.card then
    let sp := splitFinsetHalf S h2
    let S₁ := sp.1.1
    let S₂ := sp.1.2
    have hlt1 : S₁.card < S.card := by
      change sp.1.1.card < S.card
      have := sp.2.1; omega
    have hlt2 : S₂.card < S.card := by
      change sp.1.2.card < S.card
      have := sp.2.2.1; omega
    let r₁ := buildNetTree S₁ sp.2.2.2.1
    let r₂ := buildNetTree S₂ sp.2.2.2.2.1
    let rm := mergeNetTrees r₁.1 r₂.1 sp.2.2.2.2.2.1
    (sp.2.2.2.2.2.2 ▸ rm.1, r₁.2 + r₂.2 + rm.2)
  else
    have hcard1 : S.card = 1 := by
      have hpos : 1 ≤ S.card := Finset.card_pos.2 hS; omega
    let p := hS.choose
    have hEq : ({p} : Finset P) = S := by
      exact (Finset.eq_singleton_iff_unique_mem.2 ⟨hS.choose_spec, fun x hx ↦ by
        by_contra hne
        have hsub : ({x, p} : Finset P) ⊆ S := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hx
          · exact hS.choose_spec
        have h2' : 2 ≤ ({x, p} : Finset P).card := by
          rw [Finset.card_pair hne]
        have := (Finset.card_le_card hsub).trans_eq hcard1
        omega⟩).symm
    (hEq ▸ NetTree.singleton p, 1)
termination_by S.card

/-- **Lemma 2.3 (bullet 1, `lem:construction`, `main.tex:298`)**:
Constructing a greedy tree on any nonempty subset `S` of a finite metric space of doubling
dimension `δ` takes at most `64 * 2 ^ (10 * δ) * |S| * (2 * log₂ |S| + 1) = 2^{O(δ)} |S| log |S|`
operations. -/
public theorem buildNetTree_steps_le {P : Type*} [MetricSpace P] [Finite P] [DecidableEq P]
    (S : Finset P) (hS : S.Nonempty) :
    ((buildNetTree S hS).2 : ℝ) ≤
      64 * (2 : ℝ) ^ (10 * doublingDim P) * (S.card : ℝ) *
        (2 * Real.logb 2 (S.card : ℝ) + 1) := by
  have : Nonempty P := ⟨hS.choose⟩
  have hδ0 : 0 ≤ doublingDim P := by
    rw [doublingDim_eq]
    have h1 : (1 : ℝ) ≤ (doublingConst P : ℝ) := by exact_mod_cast one_le_doublingConst P
    exact Real.logb_nonneg (by norm_num) h1
  set C : ℝ := 64 * (2 : ℝ) ^ (10 * doublingDim P)
  have hC_ge : 64 ≤ C := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * doublingDim P) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    dsimp [C]; linarith
  suffices ∀ (n : ℕ) (S : Finset P) (hS : S.Nonempty), S.card ≤ n →
      ((buildNetTree S hS).2 : ℝ) ≤ C * (S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1) from
    this S.card S hS le_rfl
  intro n
  induction n with
  | zero =>
    intro S hS hle
    have := Finset.card_pos.2 hS; omega
  | succ n ih =>
    intro S hS hle
    unfold buildNetTree
    by_cases h2 : 2 ≤ S.card
    · simp only [h2, ↓reduceDIte]
      set sp := splitFinsetHalf S h2
      set S₁ := sp.1.1
      set S₂ := sp.1.2
      have hc1 : S₁.card = S.card / 2 := sp.2.1
      have hc2 : S₂.card = S.card - S.card / 2 := sp.2.2.1
      have hne1 : S₁.Nonempty := sp.2.2.2.1
      have hne2 : S₂.Nonempty := sp.2.2.2.2.1
      have hdisj : Disjoint S₁ S₂ := sp.2.2.2.2.2.1
      have hih1 := ih S₁ hne1 (by omega)
      have hih2 := ih S₂ hne2 (by omega)
      have hm := mergeNetTrees_steps_le (buildNetTree S₁ hne1).1 (buildNetTree S₂ hne2).1 hdisj
      have hsum_card : (S₁.card : ℝ) + (S₂.card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast (by omega : S₁.card + S₂.card = S.card)
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
      have hS1_pos : (0 : ℝ) < (S₁.card : ℝ) := by exact_mod_cast (by omega : 0 < S₁.card)
      have hS2_pos : (0 : ℝ) < (S₂.card : ℝ) := by exact_mod_cast (by omega : 0 < S₂.card)
      have hcast_steps :
          (((buildNetTree S₁ hne1).2 + (buildNetTree S₂ hne2).2 +
            (mergeNetTrees (buildNetTree S₁ hne1).1 (buildNetTree S₂ hne2).1 hdisj).2 : ℕ) : ℝ) ≤
          C * (S₁.card : ℝ) * (2 * Real.logb 2 (S₁.card : ℝ) + 1) +
          C * (S₂.card : ℝ) * (2 * Real.logb 2 (S₂.card : ℝ) + 1) +
          C * (S.card : ℝ) := by
        push_cast; rw [← hsum_card]; linarith
      -- Algebraic recurrence step for the balanced split.
      have halg :
          (S₁.card : ℝ) * (2 * Real.logb 2 (S₁.card : ℝ) + 1) +
          (S₂.card : ℝ) * (2 * Real.logb 2 (S₂.card : ℝ) + 1) + (S.card : ℝ) ≤
          (S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1) := by
        by_cases h3 : S.card = 2
        · have hs1 : S₁.card = 1 := by omega
          have hs2 : S₂.card = 1 := by omega
          rw [h3, hs1, hs2]
          simp only [Nat.cast_one, Nat.cast_ofNat, Real.logb_one]
          rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          norm_num
        · -- For `S.card ≥ 3`, both `S₁.card` and `S₂.card` are `≤ (2/3) * S.card`,
          -- and `(2/3)^2 = 4/9 ≤ 1/2`, so `2 * log₂(Sᵢ.card) + 1 ≤ 2 * log₂(S.card)`.
          have hlog_step : ∀ k : ℕ, 0 < k → 3 * k ≤ 2 * S.card →
              2 * Real.logb 2 (k : ℝ) + 1 ≤ 2 * Real.logb 2 (S.card : ℝ) := by
            intro k hk h3k
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
            have hsq : (2 : ℝ) * ((k : ℝ) ^ 2) ≤ (S.card : ℝ) ^ 2 := by
              have h3kr : 3 * (k : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast h3k
              nlinarith
            have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
              (by positivity) hsq
            rw [Real.logb_mul (by norm_num) (by positivity),
              Real.logb_self_eq_one (by norm_num),
              Real.logb_pow, Real.logb_pow] at hlog
            push_cast at hlog
            linarith
          have h1 := hlog_step S₁.card (by omega) (by omega)
          have h2' := hlog_step S₂.card (by omega) (by omega)
          have m1 := mul_le_mul_of_nonneg_left h1 hS1_pos.le
          have m2 := mul_le_mul_of_nonneg_left h2' hS2_pos.le
          have hmul :
              (S₁.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ)) +
              (S₂.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ)) =
              (S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ)) := by
            rw [← add_mul, hsum_card]
          linarith
      calc (((buildNetTree S₁ hne1).2 + (buildNetTree S₂ hne2).2 +
              (mergeNetTrees (buildNetTree S₁ hne1).1 (buildNetTree S₂ hne2).1 hdisj).2 : ℕ) : ℝ)
          ≤ C * ((S₁.card : ℝ) * (2 * Real.logb 2 (S₁.card : ℝ) + 1) +
              (S₂.card : ℝ) * (2 * Real.logb 2 (S₂.card : ℝ) + 1) + (S.card : ℝ)) := by
            linarith
        _ ≤ C * ((S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left halg (by linarith)
        _ = C * (S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1) := by ring
    · simp only [h2, ↓reduceDIte]
      have hcard1 : S.card = 1 := by have := Finset.card_pos.2 hS; omega
      rw [hcard1]; simp; linarith

/-- **Lemma 2.3 (bullet 3, `lem:construction`, `main.tex:300`)**:
The binary greedy tree built by `buildNetTree S hS` has exact size `2 * |S| - 1` nodes. -/
public theorem buildNetTree_nodeCount {P : Type*} [MetricSpace P] [DecidableEq P]
    (S : Finset P) (hS : S.Nonempty) :
    (buildNetTree S hS).1.toBallTree.nodeCount = 2 * S.card - 1 :=
  (buildNetTree S hS).1.toBallTree_nodeCount

/-- **Lemma 2.3 (bullet 2, diameter-doubling form)**:
Merging two disjoint greedy trees `T₁ : NetTree S₁` and `T₂ : NetTree S₂` runs in at most
`64 * 2 ^ (20 * diamDoublingDim P) * (|S₁| + |S₂|)` operations. -/
public theorem mergeNetTrees_steps_le_diam {P : Type*} [MetricSpace P] [Finite P] [DecidableEq P]
    {S₁ S₂ : Finset P} (T₁ : NetTree S₁) (T₂ : NetTree S₂) (hdisj : Disjoint S₁ S₂) :
    ((mergeNetTrees T₁ T₂ hdisj).2 : ℝ) ≤
      64 * (2 : ℝ) ^ (20 * diamDoublingDim P) * (S₁.card + S₂.card : ℝ) := by
  have : Nonempty P := ⟨T₁.root⟩
  have hdim : doublingDim P ≤ 2 * diamDoublingDim P := doublingDim_le_two_mul_diamDoublingDim P
  have hpow : (2 : ℝ) ^ (10 * doublingDim P) ≤ (2 : ℝ) ^ (20 * diamDoublingDim P) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hnonneg : (0 : ℝ) ≤ S₁.card + S₂.card := by positivity
  calc ((mergeNetTrees T₁ T₂ hdisj).2 : ℝ)
      ≤ 64 * (2 : ℝ) ^ (10 * doublingDim P) * (S₁.card + S₂.card : ℝ) :=
        mergeNetTrees_steps_le T₁ T₂ hdisj
    _ ≤ 64 * (2 : ℝ) ^ (20 * diamDoublingDim P) * (S₁.card + S₂.card : ℝ) := by
        gcongr

/-- **Lemma 2.3 (bullet 1, diameter-doubling form)**:
Constructing a greedy tree on `S` takes at most
`64 * 2 ^ (20 * diamDoublingDim P) * |S| * (2 * log₂ |S| + 1)` operations. -/
public theorem buildNetTree_steps_le_diam {P : Type*} [MetricSpace P] [Finite P] [DecidableEq P]
    (S : Finset P) (hS : S.Nonempty) :
    ((buildNetTree S hS).2 : ℝ) ≤
      64 * (2 : ℝ) ^ (20 * diamDoublingDim P) * (S.card : ℝ) *
        (2 * Real.logb 2 (S.card : ℝ) + 1) := by
  have : Nonempty P := ⟨hS.choose⟩
  have hdim : doublingDim P ≤ 2 * diamDoublingDim P := doublingDim_le_two_mul_diamDoublingDim P
  have hpow : (2 : ℝ) ^ (10 * doublingDim P) ≤ (2 : ℝ) ^ (20 * diamDoublingDim P) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlog : 0 ≤ 2 * Real.logb 2 (S.card : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
    have h2 : 0 ≤ Real.logb 2 (S.card : ℝ) := Real.logb_nonneg (by norm_num) h1
    linarith
  have hnonneg : 0 ≤ (S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1) :=
    mul_nonneg (Nat.cast_nonneg _) hlog
  calc ((buildNetTree S hS).2 : ℝ)
      ≤ 64 * (2 : ℝ) ^ (10 * doublingDim P) * (S.card : ℝ) *
          (2 * Real.logb 2 (S.card : ℝ) + 1) :=
        buildNetTree_steps_le S hS
    _ = (64 * (2 : ℝ) ^ (10 * doublingDim P)) *
          ((S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1)) := by ring
    _ ≤ (64 * (2 : ℝ) ^ (20 * diamDoublingDim P)) *
          ((S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hnonneg
    _ = 64 * (2 : ℝ) ^ (20 * diamDoublingDim P) * (S.card : ℝ) *
          (2 * Real.logb 2 (S.card : ℝ) + 1) := by ring

end Papers.arxiv_2603_22500
