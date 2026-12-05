module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinSpec
import Mathlib.Tactic.Linarith

/-!
# Step Invariants for Tsin's 3-Edge-Connected Components Algorithm

Defines the reverse-preorder invariant `TsinInv` and the inner-loop invariants `Step3Inv` (child
processing) and `Step4Inv` (incoming back-edge processing) for `tsinProcessVertex`, proving fold
preservation and exact cut-degree conservation for `TsinCorrectness.lean`.

## Main definitions

* `Papers.«arxiv-2605.13074».TsinInv`: global reverse-preorder invariant after processing
  `{tin ≥ k}`.
* `Papers.«arxiv-2605.13074».Step3Inv`, `Papers.«arxiv-2605.13074».Step4Inv`: inner fold invariants
  for child absorption and incoming back-edge absorption.

## Main results

* `Papers.«arxiv-2605.13074».step3_fold`, `Papers.«arxiv-2605.13074».step4_fold`: fold preservation
  theorems for `tsinChildStep` and `tsinInBackStep`.
* `Papers.«arxiv-2605.13074».step3_unique_min`, `Papers.«arxiv-2605.13074».step4_mem_preserved`:
  survival lemmas for the witness node of a Type II 2-edge-cut.
-/

public section

namespace Papers.arxiv_2605_13074

/-! ### Helper predicates and algebraic lemmas -/

/-- Descending chain rooted inside `T.subtree c` (used for `tsinActive st c`). -/
@[expose] def SubChainOK {U : MultiGraph} (T : DFSTree U) (st : TsinState U) (c : Fin U.n) :
    List (Fin U.n) → Prop
  | [] => True
  | v :: rest =>
    v ∈ T.subtree c ∧ 3 ≤ st.curDeg v ∧ T.outBackEdges v ⊆ T.outBackEdges c ∧
    st.tail v = rest ∧ ChainOK T st v rest

theorem subChainOK_mem {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {c : Fin U.n} {P : List (Fin U.n)} (h : SubChainOK T st c P) :
    ∀ v ∈ P, v ∈ T.subtree c ∧ 3 ≤ st.curDeg v ∧ T.outBackEdges v ⊆ T.outBackEdges c := by
  cases P with
  | nil => intro _ hm; simp at hm
  | cons u rest =>
    obtain ⟨hu_sub, hu_deg, hu_out, _, hch⟩ := h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨hu_sub, hu_deg, hu_out⟩
    · obtain ⟨hv_u, _, hv_deg, hv_out⟩ := chainOK_mem_props hch v hv'
      exact ⟨T.subtree_subset_of_mem hu_sub hv_u, hv_deg, Finset.Subset.trans hv_out hu_out⟩

private theorem subChainOK_suffix {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {c : Fin U.n} {P : List (Fin U.n)} (h : SubChainOK T st c P) {pref rem : List (Fin U.n)}
    (heq : P = pref ++ rem) : SubChainOK T st c rem := by
  cases pref with
  | nil => simpa [heq] using h
  | cons u pref' =>
    subst heq
    obtain ⟨hu_sub, _, hu_out, _, hch⟩ := h
    have hrem := chainOK_suffix hch (pref := pref') (rem := rem) rfl
    cases rem with
    | nil => trivial
    | cons v rest =>
      obtain ⟨hv_u, _, hv_deg, hv_out, hv_tail, hv_ch⟩ := hrem
      exact ⟨T.subtree_subset_of_mem hu_sub hv_u, hv_deg, Finset.Subset.trans hv_out hu_out,
        hv_tail, hv_ch⟩

theorem subChainOK_of_active {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {c : Fin U.n} (hc_ge : 2 ≤ st.curDeg c) (hch : ChainOK T st c (st.tail c)) :
    SubChainOK T st c (tsinActive st c) := by
  rw [tsinActive_eq]
  split_ifs with h2
  · cases htail : st.tail c with
    | nil => trivial
    | cons v rest =>
      rw [htail] at hch
      obtain ⟨hv_sub, _, hv_deg, hv_out, hv_tail, hv_ch⟩ := hch
      exact ⟨hv_sub, hv_deg, hv_out, hv_tail, hv_ch⟩
  · exact ⟨T.self_mem_subtree c, by omega, Finset.Subset.refl _, rfl, hch⟩

private theorem subChainOK_telescope {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} {st : TsinState U} {c : Fin U.n} (hc_ne_r : c ≠ T.root)
    {P : List (Fin U.n)} (hsub : SubChainOK T st c P)
    (hdeg : ∀ v ∈ P, st.curDeg v = U.cutDeg (T.cutBlock v (st.tail v)))
    {pref rem : List (Fin U.n)} (heq : P = pref ++ rem)
    {v₁ : Fin U.n} {pref' : List (Fin U.n)} (hpref : pref = v₁ :: pref') :
    match rem with
    | [] => (pref.map fun v => st.curDeg v - 2).sum = (T.outBackEdges v₁).card - 1 ∧
        1 ≤ (T.outBackEdges v₁).card
    | u :: _ => (pref.map fun v => st.curDeg v - 2).sum =
        (T.outBackEdges v₁).card - (T.outBackEdges u).card ∧
        T.outBackEdges u ⊆ T.outBackEdges v₁ := by
  subst hpref; subst heq
  obtain ⟨hv1_sub, _, _, hv1_tail, hv1_ch⟩ := hsub
  have hv1_ne_r : v₁ ≠ T.root := fun hr => by
    subst hr
    have h1 := (T.mem_subtree_iff c T.root).mp hv1_sub
    rw [DFSTree.inSubtree_iff] at h1; have := T.tin_root
    exact hc_ne_r (T.tin_inj (by omega))
  have hd1 := hdeg v₁ List.mem_cons_self
  rw [hv1_tail] at hd1
  cases pref' with
  | nil =>
    cases rem with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      change st.curDeg v₁ = U.cutDeg (T.subtree v₁) at hd1
      rw [U.cutDeg_subtree T v₁] at hd1
      simp only [hv1_ne_r, ↓reduceIte] at hd1
      have hne := (T.outBackEdges_nonempty_of_twoEdgeConn h2 hv1_ne_r).card_pos
      exact ⟨by omega, hne⟩
    | cons u rest =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      change st.curDeg v₁ = U.cutDeg (T.subtree v₁ \ T.subtree u) at hd1
      have ⟨hu_sub, hu_ne, _, hu_out, _, _⟩ := hv1_ch
      rw [U.cutDeg_sdiff_subtree T hu_sub hu_ne hu_out] at hd1
      simp only [hv1_ne_r, ↓reduceIte] at hd1
      exact ⟨by omega, hu_out⟩
  | cons v₂ pref'' =>
    have ⟨hv2_sub, hv2_ne, _, hv2_out, _, _⟩ := hv1_ch
    change st.curDeg v₁ = U.cutDeg (T.subtree v₁ \ T.subtree v₂) at hd1
    rw [U.cutDeg_sdiff_subtree T hv2_sub hv2_ne hv2_out] at hd1
    simp only [hv1_ne_r, ↓reduceIte] at hd1
    have hrec := chainOK_telescope h2 hv1_ch
      (fun v hv => hdeg v (List.mem_cons_of_mem _ hv)) (pref := v₂ :: pref'') (rem := rem) rfl rfl
    have hle12 := Finset.card_le_card hv2_out
    cases rem with
    | nil =>
      simp only [List.map_cons, List.sum_cons] at hrec ⊢
      exact ⟨by omega, by omega⟩
    | cons u rest =>
      simp only [List.map_cons, List.sum_cons] at hrec ⊢
      have hle2u := Finset.card_le_card hrec.2
      exact ⟨by omega, Finset.Subset.trans hrec.2 hv2_out⟩

theorem child_mem_subtree {U : MultiGraph} {T : DFSTree U} {w c : Fin U.n}
    (hc : c ∈ T.childrenSet w) : c ∈ T.subtree w ∧ c ≠ w ∧ c ≠ T.root ∧ T.tin w < T.tin c := by
  obtain ⟨hc_ne_r, hpar⟩ := (T.mem_childrenSet w c).mp hc
  have hp := T.parent_props c hc_ne_r
  rw [hpar] at hp
  have hcw : c ∈ T.subtree w := (T.mem_subtree_iff w c).mpr
    ⟨Nat.le_of_lt hp.1, lt_of_lt_of_le (T.tin_lt_tout c).1 hp.2.1⟩
  exact ⟨hcw, fun h => by subst h; omega, hc_ne_r, hp.1⟩

theorem two_le_outBackEdges_of_three_le_curDeg {U : MultiGraph}
    (h2 : U.IsTwoEdgeConnected) {T : DFSTree U} {st : TsinState U} {v : Fin U.n}
    (hv_ne_r : v ≠ T.root) (hdeg : st.curDeg v = U.cutDeg (T.cutBlock v (st.tail v)))
    (hch : ChainOK T st v (st.tail v)) (hge3 : 3 ≤ st.curDeg v) :
    2 ≤ (T.outBackEdges v).card := by
  cases htail : st.tail v with
  | nil =>
    rw [htail] at hdeg; simp only [DFSTree.cutBlock_nil] at hdeg
    rw [U.cutDeg_subtree T v] at hdeg; simp only [hv_ne_r, ↓reduceIte] at hdeg; omega
  | cons u rest =>
    rw [htail] at hdeg hch; simp only [DFSTree.cutBlock_cons] at hdeg
    obtain ⟨hu_sub, hu_ne, _, hu_out, _, _⟩ := hch
    have hu_ne_r : u ≠ T.root := fun hr => by
      subst hr; have h1 := (T.mem_subtree_iff v T.root).mp hu_sub
      rw [DFSTree.inSubtree_iff] at h1; have := T.tin_root; exact hv_ne_r (T.tin_inj (by omega))
    have hpos := (T.outBackEdges_nonempty_of_twoEdgeConn h2 hu_ne_r).card_pos
    rw [U.cutDeg_sdiff_subtree T hu_sub hu_ne hu_out] at hdeg
    simp only [hv_ne_r, ↓reduceIte] at hdeg
    have hle := Finset.card_le_card hu_out; omega

theorem chainOK_card_strict_of_mem_tail {U : MultiGraph} {T : DFSTree U}
    {st : TsinState U} {v y : Fin U.n} (hv_ne_r : v ≠ T.root)
    (hdeg : st.curDeg v = U.cutDeg (T.cutBlock v (st.tail v)))
    (hch : ChainOK T st v (st.tail v)) (hge3 : 3 ≤ st.curDeg v) (hy : y ∈ st.tail v) :
    (T.outBackEdges y).card < (T.outBackEdges v).card := by
  cases htail : st.tail v with
  | nil => rw [htail] at hy; simp at hy
  | cons u rest =>
    rw [htail] at hdeg hch hy
    obtain ⟨hu_sub, hu_ne, _, hu_out, _, hrest⟩ := hch
    simp only [DFSTree.cutBlock_cons] at hdeg
    rw [U.cutDeg_sdiff_subtree T hu_sub hu_ne hu_out] at hdeg
    simp only [hv_ne_r, ↓reduceIte] at hdeg
    have hy_out : T.outBackEdges y ⊆ T.outBackEdges u := by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Finset.Subset.refl _
      · exact (chainOK_mem_props hrest y hy').2.2.2
    have hle1 := Finset.card_le_card hy_out
    have hle2 := Finset.card_le_card hu_out
    omega

theorem chainOK_mem_pair_order {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {top : Fin U.n} {P : List (Fin U.n)} (hch : ChainOK T st top P) {a b : Fin U.n}
    (ha : a ∈ P) (hb : b ∈ P) : a = b ∨ a ∈ st.tail b ∨ b ∈ st.tail a := by
  induction P generalizing top with
  | nil => simp at ha
  | cons u rest ih =>
    obtain ⟨_, _, _, _, hu_tail, hrest⟩ := hch
    rcases List.mem_cons.mp ha with rfl | ha' <;>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hu_tail ▸ hb'))
    · exact Or.inr (Or.inl (hu_tail ▸ ha'))
    · exact ih hrest ha' hb'

theorem outBackEdges_child_sub {U : MultiGraph} {T : DFSTree U} {w c : Fin U.n}
    (hc : c ∈ T.childrenSet w) {e : Fin U.m} (he : e ∈ T.outBackEdges c) :
    e ∈ T.outBackEdges w ∨ e ∈ T.inBackSet w := by
  obtain ⟨hcw, _, _, htwc⟩ := child_mem_subtree hc
  obtain ⟨hnt, hlo, hhi⟩ := (T.mem_outBackEdges_iff c e).mp he
  by_cases hlt : T.tin (T.hiEp e) < T.tin w
  · exact Or.inl ((T.mem_outBackEdges_iff w e).mpr ⟨hnt, T.subtree_subset_of_mem hcw hlo, hlt⟩)
  · right
    have hhl := T.hiEp_loEp_props e
    have hc_hi : c ∈ T.subtree (T.hiEp e) := by
      rcases T.subtree_disjoint_or_nested (T.hiEp e) c with hd | hsub | hsub
      · exact absurd hlo (Finset.disjoint_left.mp hd hhl.2.1)
      · exfalso
        have hhi_c := (T.mem_subtree_iff c (T.hiEp e)).mp (hsub (T.self_mem_subtree _))
        rw [DFSTree.inSubtree_iff] at hhi_c; omega
      · exact hsub (T.self_mem_subtree c)
    have hpar_c := (T.mem_childrenSet w c).mp hc
    have hcw_hi : w ∈ T.subtree (T.hiEp e) := by
      have hc_hi' := (T.mem_subtree_iff _ c).mp hc_hi
      have hne : T.hiEp e ≠ c := fun h => by rw [h] at hhi; exact Nat.lt_irrefl _ hhi
      have := T.parent_step_in (T.hiEp e) c hpar_c.1 hc_hi'.1 hc_hi'.2 hne
      rw [hpar_c.2] at this; exact (T.mem_subtree_iff _ w).mpr this
    have hw_hi' := (T.mem_subtree_iff _ w).mp hcw_hi
    rw [DFSTree.inSubtree_iff] at hw_hi'
    exact (T.mem_inBackSet w e).mpr ⟨hnt, T.tin_inj (by omega)⟩

/-- Number of remaining incoming back-edges whose descendant endpoint lies in `S`. -/
@[expose] def pendingIn {U : MultiGraph} (T : DFSTree U) (remIn : List (Fin U.m))
    (S : Finset (Fin U.n)) : ℕ :=
  (remIn.filter fun e => decide (T.loEp e ∈ S)).length

theorem pendingIn_eq {U : MultiGraph} (T : DFSTree U) (remIn : List (Fin U.m))
    (S : Finset (Fin U.n)) :
    pendingIn T remIn S = (remIn.filter fun e => decide (T.loEp e ∈ S)).length := rfl

private theorem pendingIn_union_disjoint {U : MultiGraph} (T : DFSTree U)
    {X Y : Finset (Fin U.n)} (hd : Disjoint X Y) (remIn : List (Fin U.m)) :
    pendingIn T remIn (X ∪ Y) = pendingIn T remIn X + pendingIn T remIn Y := by
  unfold pendingIn
  induction remIn with
  | nil => simp
  | cons e rest ih =>
    simp only [List.filter_cons]
    have h1 : T.loEp e ∈ X → T.loEp e ∉ Y := fun hx hy => Finset.disjoint_left.mp hd hx hy
    by_cases hX : T.loEp e ∈ X <;> by_cases hY : T.loEp e ∈ Y
    · exact absurd hY (h1 hX)
    · have hXY : T.loEp e ∈ X ∪ Y := Finset.mem_union_left _ hX
      simp only [decide_eq_true_eq.mpr hXY, decide_eq_true_eq.mpr hX,
        decide_eq_false_iff_not.mpr hY, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hXY : T.loEp e ∈ X ∪ Y := Finset.mem_union_right _ hY
      simp only [decide_eq_true_eq.mpr hXY, decide_eq_false_iff_not.mpr hX,
        decide_eq_true_eq.mpr hY, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hXY : T.loEp e ∉ X ∪ Y := fun h => (Finset.mem_union.mp h).elim hX hY
      simp only [decide_eq_false_iff_not.mpr hXY, decide_eq_false_iff_not.mpr hX,
        decide_eq_false_iff_not.mpr hY, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem list_filter_length_eq_card {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (P : α → Prop) [DecidablePred P] :
    (l.filter fun x => decide (P x)).length = (l.toFinset.filter P).card := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    simp only [List.filter_cons, List.toFinset_cons, Finset.filter_insert]
    by_cases hP : P a
    · simp only [hP, decide_true, ↓reduceIte, List.length_cons]
      rw [Finset.card_insert_of_notMem (fun hm =>
        ha (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)), ih hrest]
    · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte, ih hrest]

private theorem betweenDeg_region_child {U : MultiGraph} (T : DFSTree U) {w c : Fin U.n}
    (hc : c ∈ T.childrenSet w) {X Y : Finset (Fin U.n)}
    (hwX : w ∈ X) (hX_sub : X ⊆ T.subtree w) (hX_disj : Disjoint X (T.subtree c))
    (hcY : c ∈ Y) (hY_sub : Y ⊆ T.subtree c) :
    U.betweenDeg X Y =
      1 + (Finset.univ.filter fun e : Fin U.m => e ∈ T.inBackSet w ∧ T.loEp e ∈ Y).card := by
  classical
  have hcp := (T.mem_childrenSet w c).mp hc
  have hpe_props := T.parent_props c hcp.1
  rw [hcp.2] at hpe_props
  rw [U.betweenDeg_eq_card]
  have hset : (Finset.univ.filter fun e : Fin U.m =>
      (U.ep1 e ∈ X ∧ U.ep2 e ∈ Y) ∨ (U.ep1 e ∈ Y ∧ U.ep2 e ∈ X)) =
      insert (T.parentEdge c)
        (Finset.univ.filter fun e : Fin U.m => e ∈ T.inBackSet w ∧ T.loEp e ∈ Y) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      have hcr_c : U.Crosses (T.subtree c) e := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨Finset.disjoint_left.mp hX_disj h1, hY_sub h2⟩
        · exact Or.inl ⟨hY_sub h1, Finset.disjoint_left.mp hX_disj h2⟩
      by_cases ht : T.IsTreeEdge e
      · obtain ⟨u, hu, rfl⟩ := ht
        exact Or.inl (congrArg T.parentEdge ((T.parentEdge_crosses_subtree_iff hu).mp hcr_c))
      · right
        have hec : e ∈ T.outBackEdges c := (T.mem_outBackEdges c e).mpr ⟨ht, hcr_c⟩
        have hhl := T.hiEp_loEp_props e
        have hhi_X : T.hiEp e ∈ X ∧ T.loEp e ∈ Y := by
          have hhi_not_c : T.hiEp e ∉ T.subtree c := by
            have hlt := ((T.mem_outBackEdges_iff c e).mp hec).2.2
            intro hm; have hm' := (T.mem_subtree_iff c _).mp hm
            rw [DFSTree.inSubtree_iff] at hm'; omega
          rcases hhl.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨h1 ▸ ha, h2 ▸ hb⟩
          · exact absurd (hY_sub (h1 ▸ ha)) hhi_not_c
          · exact absurd (hY_sub (h2 ▸ hb)) hhi_not_c
          · exact ⟨h2 ▸ hb, h1 ▸ ha⟩
        rcases outBackEdges_child_sub hc hec with hew | hein
        · exfalso
          have hlt := ((T.mem_outBackEdges_iff w e).mp hew).2.2
          have hhi_w := (T.mem_subtree_iff w _).mp (hX_sub hhi_X.1)
          rw [DFSTree.inSubtree_iff] at hhi_w; omega
        · exact ⟨hein, hhi_X.2⟩
    · rintro (rfl | ⟨hein, hloY⟩)
      · rcases hpe_props.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [h1]; exact hwX, by rw [h2]; exact hcY⟩
        · exact Or.inr ⟨by rw [h1]; exact hcY, by rw [h2]; exact hwX⟩
      · obtain ⟨_, hhi⟩ := (T.mem_inBackSet w e).mp hein
        have hhl := T.hiEp_loEp_props e
        rw [hhi] at hhl
        rcases hhl.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [h1]; exact hwX, by rw [h2]; exact hloY⟩
        · exact Or.inr ⟨by rw [h1]; exact hloY, by rw [h2]; exact hwX⟩
  rw [hset, Finset.card_insert_of_notMem]
  · omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.mem_inBackSet]
    rintro ⟨⟨hnt, _⟩, _⟩; exact hnt ⟨c, hcp.1, rfl⟩

private theorem betweenDeg_sdiff_subchain {U : MultiGraph} (T : DFSTree U) {w c v₁ : Fin U.n}
    (hc : c ∈ T.childrenSet w) (hv1_c : v₁ ∈ T.subtree c)
    (hv1_out : T.outBackEdges v₁ ⊆ T.outBackEdges c)
    {R Y : Finset (Fin U.n)} (hwR : w ∈ R) (hR_sub : R ⊆ T.subtree w)
    (hTc_R : T.subtree c ⊆ R) (hv1_Y : v₁ ∈ Y) (hY_sub : Y ⊆ T.subtree v₁) :
    U.betweenDeg (R \ T.subtree v₁) Y =
      1 + (Finset.univ.filter fun e : Fin U.m => e ∈ T.inBackSet w ∧ T.loEp e ∈ Y).card := by
  classical
  obtain ⟨hcw, _, hc_ne_r, htwc⟩ := child_mem_subtree hc
  have hv1_w : v₁ ∈ T.subtree w := T.subtree_subset_of_mem hcw hv1_c
  have hv1_ne_w : v₁ ≠ w := fun h => by
    rw [h] at hv1_c
    have h1 := (T.mem_subtree_iff c w).mp hv1_c; rw [DFSTree.inSubtree_iff] at h1; omega
  have hv1_ne_r : v₁ ≠ T.root := fun hr => by
    subst hr; have h1 := (T.mem_subtree_iff c T.root).mp hv1_c
    rw [DFSTree.inSubtree_iff] at h1; have := T.tin_root; exact hc_ne_r (T.tin_inj (by omega))
  have hpv1 := T.parent_props v₁ hv1_ne_r
  have hpar_in : T.parent v₁ ∈ R \ T.subtree v₁ := by
    refine Finset.mem_sdiff.mpr ⟨?_, fun hm => by
      have hm' := (T.mem_subtree_iff v₁ _).mp hm; rw [DFSTree.inSubtree_iff] at hm'; omega⟩
    by_cases hvc : v₁ = c
    · subst hvc; rw [((T.mem_childrenSet w v₁).mp hc).2]; exact hwR
    · have hv1_c' := (T.mem_subtree_iff c v₁).mp hv1_c
      exact hTc_R ((T.mem_subtree_iff c _).mpr
        (T.parent_step_in c v₁ hv1_ne_r hv1_c'.1 hv1_c'.2 (Ne.symm hvc)))
  rw [U.betweenDeg_eq_card]
  have hset : (Finset.univ.filter fun e : Fin U.m =>
      (U.ep1 e ∈ R \ T.subtree v₁ ∧ U.ep2 e ∈ Y) ∨
      (U.ep1 e ∈ Y ∧ U.ep2 e ∈ R \ T.subtree v₁)) =
      insert (T.parentEdge v₁)
        (Finset.univ.filter fun e : Fin U.m => e ∈ T.inBackSet w ∧ T.loEp e ∈ Y) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      have hcr_v1 : U.Crosses (T.subtree v₁) e := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨(Finset.mem_sdiff.mp h1).2, hY_sub h2⟩
        · exact Or.inl ⟨hY_sub h1, (Finset.mem_sdiff.mp h2).2⟩
      by_cases ht : T.IsTreeEdge e
      · obtain ⟨u, hu, rfl⟩ := ht
        exact Or.inl (congrArg T.parentEdge ((T.parentEdge_crosses_subtree_iff hu).mp hcr_v1))
      · right
        have hev1 : e ∈ T.outBackEdges v₁ := (T.mem_outBackEdges v₁ e).mpr ⟨ht, hcr_v1⟩
        have hec : e ∈ T.outBackEdges c := hv1_out hev1
        have hhl := T.hiEp_loEp_props e
        have hhi_X : T.hiEp e ∈ R \ T.subtree v₁ ∧ T.loEp e ∈ Y := by
          have hhi_not : T.hiEp e ∉ T.subtree v₁ := by
            have hlt := ((T.mem_outBackEdges_iff v₁ e).mp hev1).2.2
            intro hm; have hm' := (T.mem_subtree_iff v₁ _).mp hm
            rw [DFSTree.inSubtree_iff] at hm'; omega
          rcases hhl.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨h1 ▸ ha, h2 ▸ hb⟩
          · exact absurd (hY_sub (h1 ▸ ha)) hhi_not
          · exact absurd (hY_sub (h2 ▸ hb)) hhi_not
          · exact ⟨h2 ▸ hb, h1 ▸ ha⟩
        rcases outBackEdges_child_sub hc hec with hew | hein
        · exfalso
          have hlt := ((T.mem_outBackEdges_iff w e).mp hew).2.2
          have hhi_w := (T.mem_subtree_iff w _).mp (hR_sub (Finset.mem_sdiff.mp hhi_X.1).1)
          rw [DFSTree.inSubtree_iff] at hhi_w; omega
        · exact ⟨hein, hhi_X.2⟩
    · rintro (rfl | ⟨hein, hloY⟩)
      · rcases hpv1.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [h1]; exact hpar_in, by rw [h2]; exact hv1_Y⟩
        · exact Or.inr ⟨by rw [h1]; exact hv1_Y, by rw [h2]; exact hpar_in⟩
      · obtain ⟨_, hhi⟩ := (T.mem_inBackSet w e).mp hein
        have hhl := T.hiEp_loEp_props e
        rw [hhi] at hhl
        have hw_in : w ∈ R \ T.subtree v₁ := Finset.mem_sdiff.mpr ⟨hwR, fun hm => by
          have hm' := (T.mem_subtree_iff v₁ w).mp hm
          have hv1_w' := (T.mem_subtree_iff w v₁).mp hv1_w
          rw [DFSTree.inSubtree_iff] at hm' hv1_w'
          exact hv1_ne_w (T.tin_inj (le_antisymm hm'.1 hv1_w'.1))⟩
        rcases hhl.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [h1]; exact hw_in, by rw [h2]; exact hloY⟩
        · exact Or.inr ⟨by rw [h1]; exact hloY, by rw [h2]; exact hw_in⟩
  rw [hset, Finset.card_insert_of_notMem]
  · omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, T.mem_inBackSet]
    rintro ⟨⟨hnt, _⟩, _⟩; exact hnt ⟨v₁, hv1_ne_r, rfl⟩

/-! ### Reverse-preorder inductive invariant -/

/-- Reverse-preorder invariant after processing all vertices `u` with `k ≤ T.tin u`. -/
structure TsinInv {U : MultiGraph} (T : DFSTree U) (st : TsinState U) (k : ℕ) : Prop where
  /-- Stored `lowpt` matches `T.lowSpec` on all processed vertices. -/
  lowpt_eq : ∀ u, k ≤ T.tin u → st.lowpt u = T.lowSpec u
  /-- Stored `curDeg` equals the cut-degree of the surviving block `T.cutBlock u (st.tail u)`. -/
  curDeg_eq : ∀ u, k ≤ T.tin u → st.curDeg u = U.cutDeg (T.cutBlock u (st.tail u))
  /-- Every processed non-root vertex has `curDeg ≥ 2`. -/
  curDeg_ge_two : ∀ u, k ≤ T.tin u → u ≠ T.root → 2 ≤ st.curDeg u
  /-- Every processed vertex maintains a valid descending chain `st.tail u`. -/
  tail_ok : ∀ u, k ≤ T.tin u → ChainOK T st u (st.tail u)
  /-- No 2-edge-cut strictly inside `T.subtree u` contains any active node of `u`. -/
  active_no_cut : ∀ u, k ≤ T.tin u → ∀ v ∈ tsinActive st u, NoInnerCut T u v
  /-- Active witness existence for descendants separated by discovery-time threshold `t_cut`. -/
  active_witness : ∀ u, k ≤ T.tin u → ∀ z ∈ T.subtree u, ∀ t_cut ≤ T.tin u,
    2 ≤ (T.outBackEdges z).card →
    (∀ e ∈ T.outBackEdges z, T.tin (T.hiEp e) < t_cut) →
    (∀ e ∈ T.outBackEdges u, e ∉ T.outBackEdges z → t_cut ≤ T.tin (T.hiEp e)) →
    ∃ y ∈ tsinActive st u, y ∈ T.subtree z ∧ T.outBackEdges y = T.outBackEdges z
  /-- Every absorption pointer is either fixed or points to a strict ancestor in `T`. -/
  dsuParent_lt_or_eq : ∀ x, st.dsuParent x = x ∨ T.tin (st.dsuParent x) < T.tin x
  /-- Every absorption pointer connects 3-edge-connected vertices. -/
  dsuParent_threeEdgeConn : ∀ x, U.ThreeEdgeConn x (st.dsuParent x)
  /-- Unprocessed vertices remain self-parented. -/
  dsuParent_unprocessed : ∀ x, T.tin x < k → st.dsuParent x = x
  /-- Every unabsorbed vertex with `curDeg ≥ 3` lies in the active chain of a top processed root. -/
  open_in_active : ∀ x, k ≤ T.tin x → st.dsuParent x = x → 3 ≤ st.curDeg x →
    ∃ u, k ≤ T.tin u ∧ (u = T.root ∨ T.tin (T.parent u) < k) ∧ x ∈ tsinActive st u

theorem tsinInv_init {U : MultiGraph} (T : DFSTree U) :
    TsinInv T (tsinInit U) U.n where
  lowpt_eq := fun u hu => absurd (T.tin_lt u) (Nat.not_lt.mpr hu)
  curDeg_eq := fun u hu => absurd (T.tin_lt u) (Nat.not_lt.mpr hu)
  curDeg_ge_two := fun u hu _ => absurd (T.tin_lt u) (Nat.not_lt.mpr hu)
  tail_ok := fun u hu => absurd (T.tin_lt u) (Nat.not_lt.mpr hu)
  active_no_cut := fun u hu => absurd (T.tin_lt u) (Nat.not_lt.mpr hu)
  active_witness := fun u hu => absurd (T.tin_lt u) (Nat.not_lt.mpr hu)
  dsuParent_lt_or_eq := fun _ => Or.inl rfl
  dsuParent_threeEdgeConn := fun x => U.threeEdgeConn_refl x
  dsuParent_unprocessed := fun _ _ => rfl
  open_in_active := fun x hx => absurd (T.tin_lt x) (Nat.not_lt.mpr hx)

/-! ### Step-by-step analysis of `tsinProcessVertex` -/

theorem upBack_fold_props {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T)
    (w : Fin U.n) :
    let low1 := (L.upBack w).foldl (tsinUpBackStep T) (T.tin w)
    low1 ≤ T.tin w ∧
    (∀ e ∈ L.upBack w, low1 ≤ T.tin (T.hiEp e)) ∧
    (low1 = T.tin w ∨ ∃ e ∈ L.upBack w, T.tin (T.hiEp e) = low1) := by
  suffices ∀ (l : List (Fin U.m)) (acc : ℕ),
      let r := l.foldl (tsinUpBackStep T) acc
      r ≤ acc ∧ (∀ e ∈ l, r ≤ T.tin (T.hiEp e)) ∧
      (r = acc ∨ ∃ e ∈ l, T.tin (T.hiEp e) = r) by
    exact this (L.upBack w) (T.tin w)
  intro l
  induction l with
  | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
  | cons e rest ih =>
    intro acc
    have h := ih (min acc (T.tin (T.hiEp e)))
    simp only [List.foldl_cons, tsinUpBackStep_eq] at h ⊢
    refine ⟨le_trans h.1 (min_le_left _ _), ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he''
      · exact le_trans h.1 (min_le_right _ _)
      · exact h.2.1 e' he''
    · rcases h.2.2 with heq | ⟨e', he', heq⟩
      · rcases min_choice acc (T.tin (T.hiEp e)) with hm | hm
        · exact Or.inl (heq.trans hm)
        · exact Or.inr ⟨e, List.mem_cons_self, (heq.trans hm).symm⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', heq⟩

/-- Region covered by `w` and a processed prefix `cs` of its children. -/
@[expose] def childRegion {U : MultiGraph} (T : DFSTree U) (w : Fin U.n) (cs : List (Fin U.n)) :
    Finset (Fin U.n) :=
  insert w (cs.toFinset.biUnion T.subtree)

private theorem childRegion_sub {U : MultiGraph} {T : DFSTree U} {w : Fin U.n}
    {cs : List (Fin U.n)} (hcs : ∀ c ∈ cs, c ∈ T.childrenSet w) :
    childRegion T w cs ⊆ T.subtree w := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hmem
  · exact T.self_mem_subtree x
  · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hmem
    exact T.subtree_subset_of_mem (child_mem_subtree (hcs c (List.mem_toFinset.mp hc))).1 hxc

theorem childRegion_all {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T)
    (w : Fin U.n) : childRegion T w (L.children w) = T.subtree w := by
  apply Finset.Subset.antisymm
  · exact childRegion_sub (fun c hc => (L.mem_children_iff w c).mp hc)
  · intro x hx
    by_cases hxw : x = w
    · subst hxw; exact Finset.mem_insert_self _ _
    · obtain ⟨c, hc, hxc⟩ := T.exists_unique_child_subtree hx hxw
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨c, List.mem_toFinset.mpr ((L.mem_children_iff w c).mpr hc), hxc⟩)

private theorem disjoint_childRegion_subtree {U : MultiGraph} {T : DFSTree U} {w c : Fin U.n}
    {cs : List (Fin U.n)} (hcs : ∀ c' ∈ cs, c' ∈ T.childrenSet w)
    (hc : c ∈ T.childrenSet w) (hnc : c ∉ cs) :
    Disjoint (childRegion T w cs) (T.subtree c) := by
  rw [Finset.disjoint_left]
  intro x hx hxc
  rcases Finset.mem_insert.mp hx with rfl | hmem
  · have hxc' := (T.mem_subtree_iff c x).mp hxc
    have htc := (child_mem_subtree hc).2.2.2
    rw [DFSTree.inSubtree_iff] at hxc'; omega
  · obtain ⟨c', hc', hxc'⟩ := Finset.mem_biUnion.mp hmem
    have hc'_mem := List.mem_toFinset.mp hc'
    have hne : c' ≠ c := fun h => hnc (h ▸ hc'_mem)
    exact Finset.disjoint_left.mp (T.disjoint_subtree_children (hcs c' hc'_mem) hc hne) hxc' hxc

/-- Active block during Step 3 (`children w`) fold. -/
@[expose] def step3Block {U : MultiGraph} (T : DFSTree U) (w : Fin U.n) (cs : List (Fin U.n))
    (P : List (Fin U.n)) : Finset (Fin U.n) :=
  match P with
  | [] => childRegion T w cs
  | v :: _ => childRegion T w cs \ T.subtree v

theorem step3Block_nil {U : MultiGraph} (T : DFSTree U) (w : Fin U.n) (cs : List (Fin U.n)) :
    step3Block T w cs [] = childRegion T w cs := rfl

theorem step3Block_cons {U : MultiGraph} (T : DFSTree U) (w : Fin U.n) (cs : List (Fin U.n))
    (v : Fin U.n) (rest : List (Fin U.n)) :
    step3Block T w cs (v :: rest) = childRegion T w cs \ T.subtree v := rfl

/-- Loop invariant for Step 3 (`(L.children w).foldl (tsinChildStep st w) ...`). -/
structure Step3Inv {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T)
    (st : TsinState U) (w : Fin U.n) (cs : List (Fin U.n))
    (deg low : ℕ) (P : List (Fin U.n)) (par : Fin U.n → Fin U.n) : Prop where
  /-- Running minimum `low` is at most `T.tin w`. -/
  low_le_tin : low ≤ T.tin w
  /-- `low` bounds all upward back-edges leaving `w`. -/
  low_le_upBack : ∀ e ∈ L.upBack w, low ≤ T.tin (T.hiEp e)
  /-- `low` bounds `T.lowSpec c` for all processed children `c ∈ cs`. -/
  low_le_children : ∀ c ∈ cs, low ≤ T.lowSpec c
  /-- Either `low = T.tin w` or some non-tree edge from `childRegion T w cs` achieves `low`. -/
  low_witness : low = T.tin w ∨
    ∃ e₀ : Fin U.m, ¬T.IsTreeEdge e₀ ∧ T.loEp e₀ ∈ childRegion T w cs ∧
      T.tin (T.hiEp e₀) = low
  /-- Surviving path `P` is empty or the active chain of a processed child achieving `low`. -/
  P_source : P = [] ∨ ∃ c ∈ cs, P = tsinActive st c ∧ T.lowSpec c = low
  /-- Cut-degree plus twice pending incoming back-edges into the current block. -/
  deg_eq : deg = U.cutDeg (step3Block T w cs P) +
    2 * pendingIn T (L.inBack w) (step3Block T w cs P)
  /-- Monotonicity of parent pointers. -/
  par_lt_or_eq : ∀ x, par x = x ∨ T.tin (par x) < T.tin x
  /-- 3-edge-connectivity soundness of parent pointers. -/
  par_threeEdgeConn : ∀ x, U.ThreeEdgeConn x (par x)
  /-- Unprocessed vertices (including `w`) remain self-parented. -/
  par_unprocessed : ∀ x, T.tin x ≤ T.tin w → par x = x
  /-- Vertices outside active chains of processed children keep their prior parent. -/
  par_outside : ∀ x, (∀ c ∈ cs, x ∉ tsinActive st c) → par x = st.dsuParent x
  /-- Active vertices of processed children are either absorbed into `w` or still in `P`. -/
  par_inside : ∀ c ∈ cs, ∀ x ∈ tsinActive st c, par x = w ∨ x ∈ P

private theorem step3_preserve {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (L : TsinLists U T) {st : TsinState U} {k : ℕ}
    (hinv : TsinInv T st (k + 1)) {w : Fin U.n} (hw : T.tin w = k)
    {cs : List (Fin U.n)} (hcs_sub : ∀ c' ∈ cs, c' ∈ T.childrenSet w)
    {c : Fin U.n} (hc : c ∈ T.childrenSet w) (hnc : c ∉ cs)
    {deg low : ℕ} {P : List (Fin U.n)} {par : Fin U.n → Fin U.n}
    (hs3 : Step3Inv L st w cs deg low P par) :
    let res := tsinChildStep st w (deg, low, P, par) c
    Step3Inv L st w (cs ++ [c]) res.1 res.2.1 res.2.2.1 res.2.2.2 := by
  classical
  obtain ⟨hcw, hcw_ne, hc_ne_r, htwc⟩ := child_mem_subtree hc
  have hkc : k + 1 ≤ T.tin c := by omega
  have hlow_c : st.lowpt c = T.lowSpec c := hinv.lowpt_eq c hkc
  have hdeg_c : st.curDeg c = U.cutDeg (T.cutBlock c (st.tail c)) := hinv.curDeg_eq c hkc
  have hge2_c : 2 ≤ st.curDeg c := hinv.curDeg_ge_two c hkc hc_ne_r
  have hch_c : ChainOK T st c (st.tail c) := hinv.tail_ok c hkc
  have hsub_c : SubChainOK T st c (tsinActive st c) := subChainOK_of_active hge2_c hch_c
  have hdisj : Disjoint (childRegion T w cs) (T.subtree c) :=
    disjoint_childRegion_subtree hcs_sub hc hnc
  have hR_union : childRegion T w (cs ++ [c]) = childRegion T w cs ∪ T.subtree c := by
    ext x
    simp only [childRegion, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.notMem_empty, or_false]
    constructor
    · rintro (rfl | ⟨c', hc' | rfl, hxc'⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨c', hc', hxc'⟩)
      · exact Or.inr hxc'
    · rintro ((rfl | ⟨c', hc', hxc'⟩) | hxc)
      · exact Or.inl rfl
      · exact Or.inr ⟨c', Or.inl hc', hxc'⟩
      · exact Or.inr ⟨c, Or.inr rfl, hxc⟩
  have hinBack_eq : ∀ S : Finset (Fin U.n),
      pendingIn T (L.inBack w) S =
      (Finset.univ.filter fun e : Fin U.m => e ∈ T.inBackSet w ∧ T.loEp e ∈ S).card := by
    intro S
    unfold pendingIn
    rw [list_filter_length_eq_card _ (L.inBack_nodup w)]
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, L.mem_inBack_iff]
  have hPc_ge2 : ∀ v ∈ tsinActive st c, 2 ≤ st.curDeg v := fun v hv =>
    le_trans (by omega) (subChainOK_mem hsub_c v hv).2.1
  have hPc_deg_eq : ∀ v ∈ tsinActive st c, st.curDeg v = U.cutDeg (T.cutBlock v (st.tail v)) := by
    intro v hv
    have hv_c := (subChainOK_mem hsub_c v hv).1
    have hv_c' := (T.mem_subtree_iff c v).mp hv_c
    rw [DFSTree.inSubtree_iff] at hv_c'
    exact hinv.curDeg_eq v (by omega)
  have hPc_sum : ((tsinActive st c).map fun v => st.curDeg v - 2).sum + 2 =
      U.cutDeg (T.subtree c) := by
    cases hPc : tsinActive st c with
    | nil =>
      simp only [List.map_nil, List.sum_nil, Nat.zero_add]
      rw [tsinActive_eq] at hPc
      split_ifs at hPc with h2c
      rw [hPc] at hdeg_c; simp only [DFSTree.cutBlock_nil] at hdeg_c; omega
    | cons v₁ rest =>
      have htel := subChainOK_telescope h2 hc_ne_r hsub_c hPc_deg_eq (pref := v₁ :: rest)
        (rem := []) (by simp [hPc]) rfl
      rw [U.cutDeg_subtree T c]; simp only [hc_ne_r, ↓reduceIte]
      have hout_eq : (T.outBackEdges v₁).card = (T.outBackEdges c).card := by
        rw [tsinActive_eq] at hPc
        split_ifs at hPc with h2c
        · rw [hPc] at hdeg_c hch_c
          simp only [DFSTree.cutBlock_cons] at hdeg_c
          obtain ⟨hv1_sub, hv1_ne, _, hv1_out, _, _⟩ := hch_c
          rw [U.cutDeg_sdiff_subtree T hv1_sub hv1_ne hv1_out] at hdeg_c
          simp only [hc_ne_r, ↓reduceIte] at hdeg_c
          have := Finset.card_le_card hv1_out; omega
        · cases hPc; rfl
      omega
  have hP_props : ∀ v ∈ P, ∃ cb ∈ cs, v ∈ tsinActive st cb ∧ 3 ≤ st.curDeg v ∧
      v ∈ T.subtree cb ∧ T.tin w < T.tin v := by
    intro v hv
    rcases hs3.P_source with rfl | ⟨cb, hcb, hPeq, _⟩
    · simp at hv
    · have hcb_sub := hcs_sub cb hcb
      obtain ⟨_, _, hcb_ne_r, htwcb⟩ := child_mem_subtree hcb_sub
      have hsub_cb := subChainOK_of_active (hinv.curDeg_ge_two cb (by omega) hcb_ne_r)
        (hinv.tail_ok cb (by omega))
      rw [hPeq] at hv
      obtain ⟨hv_cb, hv_deg, _⟩ := subChainOK_mem hsub_cb v hv
      have hv_cb' := (T.mem_subtree_iff cb v).mp hv_cb
      rw [DFSTree.inSubtree_iff] at hv_cb'
      exact ⟨cb, hcb, hv, hv_deg, hv_cb, by omega⟩
  have hactive_disj : ∀ c₁ ∈ T.childrenSet w, ∀ c₂ ∈ T.childrenSet w, c₁ ≠ c₂ →
      ∀ x, x ∈ tsinActive st c₁ → x ∉ tsinActive st c₂ := by
    intro c₁ hc1 c₂ hc2 hne x hx1 hx2
    have h1 := (child_mem_subtree hc1); have h2' := (child_mem_subtree hc2)
    have hs1 := subChainOK_of_active (hinv.curDeg_ge_two c₁ (by omega) h1.2.2.1)
      (hinv.tail_ok c₁ (by omega))
    have hs2 := subChainOK_of_active (hinv.curDeg_ge_two c₂ (by omega) h2'.2.2.1)
      (hinv.tail_ok c₂ (by omega))
    exact Finset.disjoint_left.mp (T.disjoint_subtree_children hc1 hc2 hne)
      (subChainOK_mem hs1 x hx1).1 (subChainOK_mem hs2 x hx2).1
  simp only [tsinChildStep_eq]
  split_ifs with hlt
  · -- Branch 1: `st.lowpt c < low`; absorb `P`, keep `Pc`
    have hP_ge2 : ∀ v ∈ P, 2 ≤ st.curDeg v := fun v hv => by
      obtain ⟨_, _, _, h3, _, _⟩ := hP_props v hv; omega
    have habs := tsinAbsorbList_props w st.curDeg deg par P hP_ge2
    dsimp only at habs ⊢
    -- Step 1: absorbing `P` brings `deg` to `U.cutDeg (childRegion T w cs) + 2 * pendingIn(R)`
    have hdeg_mid : (tsinAbsorbList w st.curDeg (deg, par) P).1 =
        U.cutDeg (childRegion T w cs) +
        2 * pendingIn T (L.inBack w) (childRegion T w cs) := by
      rw [habs.1, hs3.deg_eq]
      cases hP : P with
      | nil => simp [step3Block]
      | cons v₁ rest =>
        rcases hs3.P_source with hnil | ⟨cb, hcb, hPeq, _⟩
        · rw [hP] at hnil; cases hnil
        · have hcb_sub := hcs_sub cb hcb
          obtain ⟨hcbw, _, hcb_ne_r, htwcb⟩ := child_mem_subtree hcb_sub
          have hsub_cb := subChainOK_of_active (hinv.curDeg_ge_two cb (by omega) hcb_ne_r)
            (hinv.tail_ok cb (by omega))
          have hcb_deg_eq : ∀ v ∈ tsinActive st cb,
              st.curDeg v = U.cutDeg (T.cutBlock v (st.tail v)) := by
            intro v hv
            have hv' := (T.mem_subtree_iff cb v).mp (subChainOK_mem hsub_cb v hv).1
            rw [DFSTree.inSubtree_iff] at hv'; exact hinv.curDeg_eq v (by omega)
          have htel := subChainOK_telescope h2 hcb_ne_r hsub_cb hcb_deg_eq
            (pref := v₁ :: rest) (rem := []) (by rw [← hPeq, hP]; simp) rfl
          have hv1_cb := (subChainOK_mem hsub_cb v₁ (by rw [← hPeq, hP]; exact List.mem_cons_self))
          have hv1_ne_r : v₁ ≠ T.root := fun hr => by
            subst hr; have h1 := (T.mem_subtree_iff cb T.root).mp hv1_cb.1
            rw [DFSTree.inSubtree_iff] at h1; have := T.tin_root
            exact hcb_ne_r (T.tin_inj (by omega))
          have hTc_R : T.subtree cb ⊆ childRegion T w cs := fun x hx =>
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨cb, List.mem_toFinset.mpr hcb, hx⟩)
          have hTv1_R : T.subtree v₁ ⊆ childRegion T w cs :=
            Finset.Subset.trans (T.subtree_subset_of_mem hv1_cb.1) hTc_R
          have hadd := U.cutDeg_union_disjoint
            (X := childRegion T w cs \ T.subtree v₁) (Y := T.subtree v₁) Finset.sdiff_disjoint
          rw [Finset.sdiff_union_of_subset hTv1_R] at hadd
          have hbet := betweenDeg_sdiff_subchain T hcb_sub hv1_cb.1 hv1_cb.2.2
            (R := childRegion T w cs) (Finset.mem_insert_self _ _) (childRegion_sub hcs_sub) hTc_R
            (T.self_mem_subtree v₁) (Finset.Subset.refl _)
          have hpend := pendingIn_union_disjoint T (X := childRegion T w cs \ T.subtree v₁)
            (Y := T.subtree v₁) Finset.sdiff_disjoint (L.inBack w)
          rw [Finset.sdiff_union_of_subset hTv1_R] at hpend
          rw [U.cutDeg_subtree T v₁] at hadd; simp only [hv1_ne_r, ↓reduceIte] at hadd
          rw [← hinBack_eq (T.subtree v₁)] at hbet
          dsimp only [step3Block] at htel ⊢; omega
    -- Step 2: show `step3Block T w (cs ++ [c]) (tsinActive st c)` has exact same `deg`
    have hdeg_final : (tsinAbsorbList w st.curDeg (deg, par) P).1 =
        U.cutDeg (step3Block T w (cs ++ [c]) (tsinActive st c)) +
        2 * pendingIn T (L.inBack w) (step3Block T w (cs ++ [c]) (tsinActive st c)) := by
      rw [hdeg_mid]
      cases hPc : tsinActive st c with
      | nil =>
        have hcut_c : U.cutDeg (T.subtree c) = 2 := by
          rw [tsinActive_eq] at hPc
          split_ifs at hPc with h2c
          rw [hPc] at hdeg_c
          simp only [DFSTree.cutBlock_nil] at hdeg_c; omega
        dsimp only [step3Block]; rw [hR_union]
        have hadd := U.cutDeg_union_disjoint hdisj
        have hbet := betweenDeg_region_child T hc (X := childRegion T w cs)
          (Finset.mem_insert_self _ _) (childRegion_sub hcs_sub) hdisj
          (T.self_mem_subtree c) (Finset.Subset.refl _)
        have hpend := pendingIn_union_disjoint T hdisj (L.inBack w)
        rw [← hinBack_eq (T.subtree c)] at hbet; omega
      | cons v₁ rest =>
        dsimp only [step3Block]; rw [hR_union]
        rw [tsinActive_eq] at hPc
        split_ifs at hPc with h2c
        · -- `curDeg c = 2`, `tail c = v₁ :: rest`, so `(R ∪ T_c) \ T_{v₁} = R ∪ (T_c \ T_{v₁})`
          rw [hPc] at hdeg_c hch_c
          simp only [DFSTree.cutBlock_cons] at hdeg_c
          obtain ⟨hv1_c, hv1_ne_c, _, _, _, _⟩ := hch_c
          have hblock_eq : (childRegion T w cs ∪ T.subtree c) \ T.subtree v₁ =
              childRegion T w cs ∪ (T.subtree c \ T.subtree v₁) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            have hdisj_v1 : x ∈ childRegion T w cs → x ∉ T.subtree v₁ := fun hx hv1 =>
              Finset.disjoint_left.mp hdisj hx (T.subtree_subset_of_mem hv1_c hv1)
            tauto
          rw [hblock_eq]
          have hdisj' : Disjoint (childRegion T w cs) (T.subtree c \ T.subtree v₁) :=
            Disjoint.mono_right Finset.sdiff_subset hdisj
          have hadd := U.cutDeg_union_disjoint hdisj'
          have hc_in_sdiff : c ∈ T.subtree c \ T.subtree v₁ :=
            Finset.mem_sdiff.mpr ⟨T.self_mem_subtree c, fun hm => by
              have h1 := (T.mem_subtree_iff c v₁).mp hv1_c
              have h2' := (T.mem_subtree_iff v₁ c).mp hm
              rw [DFSTree.inSubtree_iff] at h1 h2'
              exact hv1_ne_c (T.tin_inj (le_antisymm h2'.1 h1.1))⟩
          have hbet := betweenDeg_region_child T hc (X := childRegion T w cs)
            (Finset.mem_insert_self _ _) (childRegion_sub hcs_sub) hdisj
            hc_in_sdiff Finset.sdiff_subset
          have hpend := pendingIn_union_disjoint T hdisj' (L.inBack w)
          rw [← hinBack_eq (T.subtree c \ T.subtree v₁)] at hbet; omega
        · -- `curDeg c ≥ 3`, `v₁ = c`, so `(R ∪ T_c) \ T_c = R`!
          cases hPc
          have hblock_eq : (childRegion T w cs ∪ T.subtree c) \ T.subtree c =
              childRegion T w cs := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
            have : x ∈ childRegion T w cs → x ∉ T.subtree c :=
              fun hx => Finset.disjoint_left.mp hdisj hx
            tauto
          rw [hblock_eq]
    obtain ⟨ec, hec, hec_eq⟩ := T.exists_outBackEdge_eq_lowSpec h2 hc_ne_r
    have hec_props := (T.mem_outBackEdges_iff c ec).mp hec
    have hlow_tin := hs3.low_le_tin
    refine ⟨by omega, fun e he => le_trans (Nat.le_of_lt hlt) (hs3.low_le_upBack e he), ?_, ?_,
      Or.inr ⟨c, by simp, rfl, hlow_c.symm⟩, hdeg_final, ?_, ?_, ?_, ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact le_trans (Nat.le_of_lt hlt) (hs3.low_le_children c' hc')
      · simp only [List.mem_singleton] at hc'; subst hc'; rw [hlow_c]
    · right
      refine ⟨ec, hec_props.1, ?_, hec_eq.trans hlow_c.symm⟩
      rw [hR_union]; exact Finset.mem_union_right _ hec_props.2.1
    · intro x
      by_cases hx : x ∈ P
      · rw [habs.2.1 x hx]; right
        obtain ⟨_, _, _, _, _, hgt⟩ := hP_props x hx; exact hgt
      · rw [habs.2.2 x hx]; exact hs3.par_lt_or_eq x
    · intro x
      by_cases hx : x ∈ P
      · rw [habs.2.1 x hx]
        rcases hs3.P_source with rfl | ⟨cb, hcb, hPeq, hcb_low⟩
        · simp at hx
        · have hcb_sub := hcs_sub cb hcb
          obtain ⟨_, _, hcb_ne_r, htwcb⟩ := child_mem_subtree hcb_sub
          have hsub_cb := subChainOK_of_active (hinv.curDeg_ge_two cb (by omega) hcb_ne_r)
            (hinv.tail_ok cb (by omega))
          rw [hPeq] at hx
          have hno := hinv.active_no_cut cb (by omega) x hx
          have hcb_ne_c : c ≠ cb := fun h => hnc (h ▸ hcb)
          refine threeEdgeConn_of_absorb_child h2 T hcb_sub (subChainOK_mem hsub_cb x hx).1 hno
            (Or.inr ⟨ec, hec_props.1, Finset.mem_sdiff.mpr
              ⟨T.subtree_subset_of_mem hcw hec_props.2.1,
                Finset.disjoint_left.mp (T.disjoint_subtree_children hc hcb_sub hcb_ne_c)
                  hec_props.2.1⟩, by omega⟩)
      · rw [habs.2.2 x hx]; exact hs3.par_threeEdgeConn x
    · intro x hx
      have hnx : x ∉ P := fun hm => by
        obtain ⟨_, _, _, _, _, hgt⟩ := hP_props x hm; omega
      rw [habs.2.2 x hnx]; exact hs3.par_unprocessed x hx
    · intro x hx
      have hnx : x ∉ P := fun hm => by
        obtain ⟨cb, hcb, hx_cb, _⟩ := hP_props x hm
        exact hx cb (List.mem_append_left _ hcb) hx_cb
      rw [habs.2.2 x hnx]
      exact hs3.par_outside x (fun c' hc' => hx c' (List.mem_append_left _ hc'))
    · intro c' hc' x hx
      rcases List.mem_append.mp hc' with hc' | hc'
      · by_cases hxP : x ∈ P
        · exact Or.inl (habs.2.1 x hxP)
        · rw [habs.2.2 x hxP]
          exact Or.inl ((hs3.par_inside c' hc' x hx).resolve_right hxP)
      · simp only [List.mem_singleton] at hc'; subst hc'
        exact Or.inr hx
  · -- Branch 2: `low ≤ st.lowpt c`; absorb `Pc`, keep `P`
    have habs := tsinAbsorbList_props w st.curDeg deg par (tsinActive st c) hPc_ge2
    dsimp only at habs ⊢
    have hdeg_final : (tsinAbsorbList w st.curDeg (deg, par) (tsinActive st c)).1 =
        U.cutDeg (step3Block T w (cs ++ [c]) P) +
        2 * pendingIn T (L.inBack w) (step3Block T w (cs ++ [c]) P) := by
      rw [habs.1, hs3.deg_eq]
      have hblock_eq : step3Block T w (cs ++ [c]) P = step3Block T w cs P ∪ T.subtree c := by
        cases hP : P with
        | nil => dsimp only [step3Block]; exact hR_union
        | cons v₁ rest =>
          dsimp only [step3Block]; rw [hR_union]
          obtain ⟨cb, hcb, _, _, hv1_cb, _⟩ := hP_props v₁ (hP ▸ List.mem_cons_self)
          have hdisj_v1c : Disjoint (T.subtree v₁) (T.subtree c) :=
            Disjoint.mono_left (T.subtree_subset_of_mem hv1_cb)
              (T.disjoint_subtree_children (hcs_sub cb hcb) hc (fun h => hnc (h ▸ hcb)))
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          have : x ∈ T.subtree c → x ∉ T.subtree v₁ :=
            fun h => Finset.disjoint_right.mp hdisj_v1c h
          tauto
      have hdisj_B : Disjoint (step3Block T w cs P) (T.subtree c) := by
        cases P with
        | nil => exact hdisj
        | cons v₁ rest => exact Disjoint.mono_left Finset.sdiff_subset hdisj
      have hw_B : w ∈ step3Block T w cs P := by
        cases hP : P with
        | nil => exact Finset.mem_insert_self _ _
        | cons v₁ rest =>
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun hm => ?_⟩
          obtain ⟨_, _, _, _, _, hv1_gt⟩ := hP_props v₁ (hP ▸ List.mem_cons_self)
          have hm' := (T.mem_subtree_iff v₁ w).mp hm; rw [DFSTree.inSubtree_iff] at hm'; omega
      have hB_sub : step3Block T w cs P ⊆ T.subtree w := by
        cases P with
        | nil => exact childRegion_sub hcs_sub
        | cons v₁ rest => exact Finset.Subset.trans Finset.sdiff_subset (childRegion_sub hcs_sub)
      rw [hblock_eq]
      have hadd := U.cutDeg_union_disjoint hdisj_B
      have hbet := betweenDeg_region_child T hc hw_B hB_sub hdisj_B
        (T.self_mem_subtree c) (Finset.Subset.refl _)
      have hpend := pendingIn_union_disjoint T hdisj_B (L.inBack w)
      rw [← hinBack_eq (T.subtree c)] at hbet; omega
    refine ⟨hs3.low_le_tin, hs3.low_le_upBack, ?_, ?_, ?_, hdeg_final, ?_, ?_, ?_, ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact hs3.low_le_children c' hc'
      · simp only [List.mem_singleton] at hc'; subst hc'; omega
    · rcases hs3.low_witness with hlow_eq | ⟨e₀, hnt0, hlo0, hhi0⟩
      · exact Or.inl hlow_eq
      · exact Or.inr ⟨e₀, hnt0, by rw [hR_union]; exact Finset.mem_union_left _ hlo0, hhi0⟩
    · rcases hs3.P_source with rfl | ⟨cb, hcb, hPeq, hlow⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨cb, List.mem_append_left _ hcb, hPeq, hlow⟩
    · intro x
      by_cases hx : x ∈ tsinActive st c
      · rw [habs.2.1 x hx]; right
        have hx_c := (T.mem_subtree_iff c x).mp (subChainOK_mem hsub_c x hx).1
        rw [DFSTree.inSubtree_iff] at hx_c; omega
      · rw [habs.2.2 x hx]; exact hs3.par_lt_or_eq x
    · intro x
      by_cases hx : x ∈ tsinActive st c
      · rw [habs.2.1 x hx]
        have hx_props := subChainOK_mem hsub_c x hx
        have hno := hinv.active_no_cut c hkc x hx
        rcases hs3.low_witness with hlow_eq | ⟨e₀, hnt0, hlo0, hhi0⟩
        · -- `low = T.tin w ≤ T.lowSpec c`: every `e ∈ outBackEdges x` is in `inBack w`!
          have hx_ne_r : x ≠ T.root := fun hr => by
            subst hr; have h1 := (T.mem_subtree_iff c T.root).mp hx_props.1
            rw [DFSTree.inSubtree_iff] at h1; have := T.tin_root
            exact hc_ne_r (T.tin_inj (by omega))
          obtain ⟨ex, hex⟩ := T.outBackEdges_nonempty_of_twoEdgeConn h2 hx_ne_r
          have hex_c : ex ∈ T.outBackEdges c := hx_props.2.2 hex
          have hex_in : ex ∈ T.inBackSet w := by
            rcases outBackEdges_child_sub hc hex_c with hew | hein
            · exfalso
              have hlt1 := ((T.mem_outBackEdges_iff w ex).mp hew).2.2
              have hle2 := T.lowSpec_le_of_mem_outBackEdges hex_c; omega
            · exact hein
          exact threeEdgeConn_of_absorb_inBack h2 T hc hx_props.1 hno hex_in
            ((T.mem_outBackEdges_iff x ex).mp hex).2.1
        · refine threeEdgeConn_of_absorb_child h2 T hc hx_props.1 hno
            (Or.inr ⟨e₀, hnt0, Finset.mem_sdiff.mpr
              ⟨childRegion_sub hcs_sub hlo0, Finset.disjoint_left.mp hdisj hlo0⟩, by omega⟩)
      · rw [habs.2.2 x hx]; exact hs3.par_threeEdgeConn x
    · intro x hx
      have hnx : x ∉ tsinActive st c := fun hm => by
        have hm' := (T.mem_subtree_iff c x).mp (subChainOK_mem hsub_c x hm).1
        rw [DFSTree.inSubtree_iff] at hm'; omega
      rw [habs.2.2 x hnx]; exact hs3.par_unprocessed x hx
    · intro x hx
      have hnx : x ∉ tsinActive st c := hx c (by simp)
      rw [habs.2.2 x hnx]
      exact hs3.par_outside x (fun c' hc' => hx c' (List.mem_append_left _ hc'))
    · intro c' hc' x hx
      rcases List.mem_append.mp hc' with hc' | hc'
      · have hne : c' ≠ c := fun h => hnc (h ▸ hc')
        have hnx : x ∉ tsinActive st c := hactive_disj c' (hcs_sub c' hc') c hc hne x hx
        rw [habs.2.2 x hnx]; exact hs3.par_inside c' hc' x hx
      · simp only [List.mem_singleton] at hc'; subst hc'
        exact Or.inl (habs.2.1 x hx)

/-- Loop invariant for Step 4 (`(L.inBack w).foldl (tsinInBackStep T st w) ...`). -/
structure Step4Inv {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T)
    (st : TsinState U) (w : Fin U.n) (doneIn remIn : List (Fin U.m))
    (deg : ℕ) (P : List (Fin U.n)) (par : Fin U.n → Fin U.n) : Prop where
  /-- Surviving path `P` is empty or a valid sub-chain of a single child `c` of `w`. -/
  P_sub : P = [] ∨ ∃ c ∈ T.childrenSet w, SubChainOK T st c P ∧
    (∀ v ∈ P, v ∈ tsinActive st c) ∧ (∀ v ∈ P, NoInnerCut T c v)
  /-- Algebraic cut-degree plus twice remaining pending incoming back-edges. -/
  deg_eq : deg = U.cutDeg (T.cutBlock w P) + 2 * pendingIn T remIn (T.cutBlock w P)
  /-- Processed incoming back-edges have descendant endpoint outside all subtrees in `P`. -/
  done_not_in : ∀ e ∈ doneIn, ∀ v ∈ P, T.loEp e ∉ T.subtree v
  /-- Monotonicity of parent pointers. -/
  par_lt_or_eq : ∀ x, par x = x ∨ T.tin (par x) < T.tin x
  /-- 3-edge-connectivity soundness of parent pointers. -/
  par_threeEdgeConn : ∀ x, U.ThreeEdgeConn x (par x)
  /-- Unprocessed vertices (including `w`) remain self-parented. -/
  par_unprocessed : ∀ x, T.tin x ≤ T.tin w → par x = x
  /-- Vertices outside active child chains keep their prior parent. -/
  par_outside : ∀ x, (∀ c ∈ T.childrenSet w, x ∉ tsinActive st c) → par x = st.dsuParent x
  /-- Every vertex in an active child chain is either absorbed into `w` or still in `P`. -/
  par_inside : ∀ c ∈ T.childrenSet w, ∀ x ∈ tsinActive st c, par x = w ∨ x ∈ P

private theorem step4_preserve {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (L : TsinLists U T) {st : TsinState U} {k : ℕ}
    (hinv : TsinInv T st (k + 1)) {w : Fin U.n} (hw : T.tin w = k)
    {doneIn remIn : List (Fin U.m)} {e : Fin U.m}
    (hsplit : L.inBack w = doneIn ++ e :: remIn)
    {deg : ℕ} {P : List (Fin U.n)} {par : Fin U.n → Fin U.n}
    (hs4 : Step4Inv L st w doneIn (e :: remIn) deg P par) :
    let res := tsinInBackStep T st w (deg, P, par) e
    Step4Inv L st w (doneIn ++ [e]) remIn res.1 res.2.1 res.2.2 := by
  classical
  have hnodup_all := L.inBack_nodup w
  rw [hsplit] at hnodup_all
  have hnodup_rem : (e :: remIn).Nodup := (List.nodup_append.mp hnodup_all).2.1
  have he_in : e ∈ T.inBackSet w := (L.mem_inBack_iff w e).mp (by rw [hsplit]; simp)
  have hlo_w : T.loEp e ∈ T.subtree w := by
    have hhl := T.hiEp_loEp_props e
    rw [((T.mem_inBackSet w e).mp he_in).2] at hhl; exact hhl.2.1
  have hP_ge2 : ∀ v ∈ P, 2 ≤ st.curDeg v := fun v hv => by
    rcases hs4.P_sub with rfl | ⟨c, _, hsub, _, _⟩
    · simp at hv
    · have := (subChainOK_mem hsub v hv).2.1; omega
  obtain ⟨pref, rem, hP_eq, hpref_in, hrem_not, habs_eq⟩ :=
    tsinAbsorbPrefix_props T w (T.loEp e) st.curDeg deg P par hP_ge2
  have hpref_ge2 : ∀ v ∈ pref, 2 ≤ st.curDeg v := fun v hv =>
    hP_ge2 v (hP_eq ▸ List.mem_append_left _ hv)
  have habs := tsinAbsorbList_props w st.curDeg deg par pref hpref_ge2
  simp only [tsinInBackStep_eq]
  rw [habs_eq]; dsimp only
  have hdeg1 : (tsinAbsorbList w st.curDeg (deg, par) pref).1 =
      U.cutDeg (T.cutBlock w rem) + 2 * pendingIn T (e :: remIn) (T.cutBlock w rem) := by
    rw [habs.1, hs4.deg_eq]
    cases hpref_case : pref with
    | nil =>
      rw [hpref_case, List.nil_append] at hP_eq
      simp [← hP_eq]
    | cons v₁ pref' =>
      rcases hs4.P_sub with hP_nil | ⟨c, hc, hsub_c, _, _⟩
      · rw [hP_nil, hpref_case] at hP_eq; cases hP_eq
      · obtain ⟨hcw, _, hc_ne_r, htwc⟩ := child_mem_subtree hc
        have hP_deg_eq : ∀ v ∈ P, st.curDeg v = U.cutDeg (T.cutBlock v (st.tail v)) := by
          intro v hv
          have hv' := (T.mem_subtree_iff c v).mp (subChainOK_mem hsub_c v hv).1
          rw [DFSTree.inSubtree_iff] at hv'; exact hinv.curDeg_eq v (by omega)
        have hv1_in_P : v₁ ∈ P := by rw [hP_eq, hpref_case]; exact List.mem_cons_self
        have hv1_props := subChainOK_mem hsub_c v₁ hv1_in_P
        have hv1_ne_r : v₁ ≠ T.root := fun hr => by
          subst hr; have h1 := (T.mem_subtree_iff c T.root).mp hv1_props.1
          rw [DFSTree.inSubtree_iff] at h1; have := T.tin_root; exact hc_ne_r (T.tin_inj (by omega))
        have hP_head : T.cutBlock w P = T.subtree w \ T.subtree v₁ := by
          rw [hP_eq, hpref_case]; rfl
        rw [hP_head]
        have hin_rem_eq : ∀ Y : Finset (Fin U.n), Y ⊆ T.subtree v₁ →
            pendingIn T (e :: remIn) Y =
            (Finset.univ.filter fun e' : Fin U.m => e' ∈ T.inBackSet w ∧ T.loEp e' ∈ Y).card := by
          intro Y hY_sub
          unfold pendingIn
          rw [list_filter_length_eq_card _ hnodup_rem]
          congr 1; ext e'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
          constructor
          · rintro ⟨hm, hlo⟩
            exact ⟨(L.mem_inBack_iff w e').mp (by rw [hsplit]; exact List.mem_append_right _ hm),
              hlo⟩
          · rintro ⟨hin, hlo⟩
            have hmem_all : e' ∈ doneIn ++ e :: remIn := hsplit ▸ (L.mem_inBack_iff w e').mpr hin
            rcases List.mem_append.mp hmem_all with hdone | hrem_m
            · exact absurd (hY_sub hlo) (hs4.done_not_in e' hdone v₁ hv1_in_P)
            · exact ⟨hrem_m, hlo⟩
        cases hrem_case : rem with
        | nil =>
          simp only [DFSTree.cutBlock_nil]
          have htel := subChainOK_telescope h2 hc_ne_r hsub_c hP_deg_eq
            (pref := v₁ :: pref') (rem := []) (by rw [hP_eq, hpref_case, hrem_case]) rfl
          have hsub_v1w : T.subtree v₁ ⊆ T.subtree w :=
            T.subtree_subset_of_mem (T.subtree_subset_of_mem hcw hv1_props.1)
          have hadd := U.cutDeg_union_disjoint
            (X := T.subtree w \ T.subtree v₁) (Y := T.subtree v₁) Finset.sdiff_disjoint
          rw [Finset.sdiff_union_of_subset hsub_v1w, U.cutDeg_subtree T v₁] at hadd
          simp only [hv1_ne_r, ↓reduceIte] at hadd
          have hbet := betweenDeg_sdiff_subchain T hc hv1_props.1 hv1_props.2.2
            (T.self_mem_subtree w) (Finset.Subset.refl _) (T.subtree_subset_of_mem hcw)
            (T.self_mem_subtree v₁) (Finset.Subset.refl _)
          have hpend := pendingIn_union_disjoint T (X := T.subtree w \ T.subtree v₁)
            (Y := T.subtree v₁) Finset.sdiff_disjoint (e :: remIn)
          rw [Finset.sdiff_union_of_subset hsub_v1w] at hpend
          rw [← hin_rem_eq (T.subtree v₁) (Finset.Subset.refl _)] at hbet
          dsimp only at htel; omega
        | cons v₂ rest2 =>
          simp only [DFSTree.cutBlock_cons]
          have htel := subChainOK_telescope h2 hc_ne_r hsub_c hP_deg_eq
            (pref := v₁ :: pref') (rem := v₂ :: rest2) (by rw [hP_eq, hpref_case, hrem_case]) rfl
          have hsub_rem := subChainOK_suffix hsub_c (hP_eq.trans (by rw [hrem_case]))
          have hv2_in_v1 : v₂ ∈ T.subtree v₁ ∧ v₂ ≠ v₁ := by
            have hch_v1 : ChainOK T st v₁ (pref' ++ v₂ :: rest2) := by
              rw [hP_eq, hpref_case, hrem_case] at hsub_c
              exact hsub_c.2.2.2.2
            have hm := chainOK_mem_props hch_v1 v₂ (by simp)
            exact ⟨hm.1, hm.2.1⟩
          have hsub_v21 : T.subtree v₂ ⊆ T.subtree v₁ := T.subtree_subset_of_mem hv2_in_v1.1
          have hsub_v1w : T.subtree v₁ ⊆ T.subtree w :=
            T.subtree_subset_of_mem (T.subtree_subset_of_mem hcw hv1_props.1)
          have hdisj_Y : Disjoint (T.subtree w \ T.subtree v₁) (T.subtree v₁ \ T.subtree v₂) :=
            Disjoint.mono_right Finset.sdiff_subset Finset.sdiff_disjoint
          have hunion_Y : (T.subtree w \ T.subtree v₁) ∪ (T.subtree v₁ \ T.subtree v₂) =
              T.subtree w \ T.subtree v₂ := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
            have h1 : x ∈ T.subtree v₂ → x ∈ T.subtree v₁ := fun h => hsub_v21 h
            have h2' : x ∈ T.subtree v₁ → x ∈ T.subtree w := fun h => hsub_v1w h
            tauto
          have hv1_in_Y : v₁ ∈ T.subtree v₁ \ T.subtree v₂ :=
            Finset.mem_sdiff.mpr ⟨T.self_mem_subtree v₁, fun hm => by
              have h1 := (T.mem_subtree_iff v₁ v₂).mp hv2_in_v1.1
              have h2' := (T.mem_subtree_iff v₂ v₁).mp hm
              rw [DFSTree.inSubtree_iff] at h1 h2'
              exact hv2_in_v1.2 (T.tin_inj (le_antisymm h2'.1 h1.1))⟩
          have hadd := U.cutDeg_union_disjoint hdisj_Y
          rw [hunion_Y] at hadd
          dsimp only at htel
          rw [U.cutDeg_sdiff_subtree T hv2_in_v1.1 hv2_in_v1.2 htel.2] at hadd
          simp only [hv1_ne_r, ↓reduceIte] at hadd
          have hbet := betweenDeg_sdiff_subchain T hc hv1_props.1 hv1_props.2.2
            (T.self_mem_subtree w) (Finset.Subset.refl _) (T.subtree_subset_of_mem hcw)
            hv1_in_Y Finset.sdiff_subset
          have hpend := pendingIn_union_disjoint T hdisj_Y (e :: remIn)
          rw [hunion_Y] at hpend
          rw [← hin_rem_eq (T.subtree v₁ \ T.subtree v₂) Finset.sdiff_subset] at hbet
          have hle_out := Finset.card_le_card htel.2; omega
  have hlo_rem : T.loEp e ∈ T.cutBlock w rem := by
    cases hrem_case : rem with
    | nil => exact hlo_w
    | cons v₂ rest2 =>
      refine Finset.mem_sdiff.mpr ⟨hlo_w, fun hm => ?_⟩
      exact hrem_not v₂ rest2 hrem_case ((T.mem_subtree_iff v₂ _).mp hm)
  have hdeg_final : (tsinAbsorbList w st.curDeg (deg, par) pref).1 - 2 =
      U.cutDeg (T.cutBlock w rem) + 2 * pendingIn T remIn (T.cutBlock w rem) := by
    rw [hdeg1]; unfold pendingIn
    simp only [List.filter_cons, decide_eq_true_eq.mpr hlo_rem, ↓reduceIte,
      List.length_cons]; omega
  refine ⟨?_, hdeg_final, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hs4.P_sub with rfl | ⟨c, hc, hsub, hmem_act, hno⟩
    · cases pref with
      | nil => exact Or.inl (by simpa using hP_eq.symm)
      | cons _ _ => cases hP_eq
    · exact Or.inr ⟨c, hc, subChainOK_suffix hsub hP_eq,
        fun v hv => hmem_act v (hP_eq ▸ List.mem_append_right _ hv),
        fun v hv => hno v (hP_eq ▸ List.mem_append_right _ hv)⟩
  · intro e' he' v hv
    rcases List.mem_append.mp he' with hdone | heq_e
    · exact hs4.done_not_in e' hdone v (hP_eq ▸ List.mem_append_right _ hv)
    · simp only [List.mem_singleton] at heq_e; subst heq_e
      cases hrem_case : rem with
      | nil => rw [hrem_case] at hv; simp at hv
      | cons v₂ rest2 =>
        rw [hrem_case] at hv
        rcases hs4.P_sub with hP_nil | ⟨c, _, hsub, _, _⟩
        · rw [hP_nil, hrem_case] at hP_eq; exact absurd hP_eq (by simp)
        · have hsub_rem := subChainOK_suffix hsub (hP_eq.trans (by rw [hrem_case]))
          have hv_v2 : v ∈ T.subtree v₂ := by
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact T.self_mem_subtree v
            · exact (chainOK_mem_props hsub_rem.2.2.2.2 v hv').1
          intro hlo_v
          exact hrem_not v₂ rest2 hrem_case
            ((T.mem_subtree_iff v₂ _).mp (T.subtree_subset_of_mem hv_v2 hlo_v))
  · intro x
    by_cases hx : x ∈ pref
    · rw [habs.2.1 x hx]; right
      rcases hs4.P_sub with hP_nil | ⟨c, hc, hsub, _, _⟩
      · rw [hP_nil] at hP_eq; exact absurd (hP_eq ▸ List.mem_append_left _ hx) (by simp)
      · have hx_c := (T.mem_subtree_iff c x).mp
          (subChainOK_mem hsub x (hP_eq ▸ List.mem_append_left _ hx)).1
        have htwc := (child_mem_subtree hc).2.2.2
        rw [DFSTree.inSubtree_iff] at hx_c; omega
    · rw [habs.2.2 x hx]; exact hs4.par_lt_or_eq x
  · intro x
    by_cases hx : x ∈ pref
    · rw [habs.2.1 x hx]
      rcases hs4.P_sub with hP_nil | ⟨c, hc, hsub, _, hno⟩
      · rw [hP_nil] at hP_eq; exact absurd (hP_eq ▸ List.mem_append_left _ hx) (by simp)
      · have hx_P := hP_eq ▸ List.mem_append_left _ hx
        exact threeEdgeConn_of_absorb_inBack h2 T hc (subChainOK_mem hsub x hx_P).1 (hno x hx_P)
          he_in ((T.mem_subtree_iff x _).mpr (hpref_in x hx))
    · rw [habs.2.2 x hx]; exact hs4.par_threeEdgeConn x
  · intro x hx
    have hnx : x ∉ pref := fun hm => by
      rcases hs4.P_sub with hP_nil | ⟨c, hc, hsub, _, _⟩
      · rw [hP_nil] at hP_eq; exact absurd (hP_eq ▸ List.mem_append_left _ hm) (by simp)
      · have hx_c := (T.mem_subtree_iff c x).mp
          (subChainOK_mem hsub x (hP_eq ▸ List.mem_append_left _ hm)).1
        have htwc := (child_mem_subtree hc).2.2.2
        rw [DFSTree.inSubtree_iff] at hx_c; omega
    rw [habs.2.2 x hnx]; exact hs4.par_unprocessed x hx
  · intro x hx
    have hnx : x ∉ pref := fun hm => by
      rcases hs4.P_sub with hP_nil | ⟨c, hc, _, hmem_act, _⟩
      · rw [hP_nil] at hP_eq; exact absurd (hP_eq ▸ List.mem_append_left _ hm) (by simp)
      · exact hx c hc (hmem_act x (hP_eq ▸ List.mem_append_left _ hm))
    rw [habs.2.2 x hnx]; exact hs4.par_outside x hx
  · intro c' hc' x hx
    by_cases hxp : x ∈ pref
    · exact Or.inl (habs.2.1 x hxp)
    · rw [habs.2.2 x hxp]
      rcases hs4.par_inside c' hc' x hx with hpw | hxP
      · exact Or.inl hpw
      · rw [hP_eq] at hxP
        exact Or.inr ((List.mem_append.mp hxP).resolve_left hxp)

/-! ### Fold lemmas and `active_witness` helpers -/

theorem step3_fold {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (L : TsinLists U T) {st : TsinState U} {k : ℕ}
    (hinv : TsinInv T st (k + 1)) {w : Fin U.n} (hw : T.tin w = k) :
    let deg0 := U.cutDeg {w}
    let low1 := (L.upBack w).foldl (tsinUpBackStep T) (T.tin w)
    let res := (L.children w).foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)
    Step3Inv L st w (L.children w) res.1 res.2.1 res.2.2.1 res.2.2.2 := by
  suffices ∀ (pref suff : List (Fin U.n)), L.children w = pref ++ suff →
      ∀ (acc : ℕ × ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)),
      Step3Inv L st w pref acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 →
      let res := suff.foldl (tsinChildStep st w) acc
      Step3Inv L st w (pref ++ suff) res.1 res.2.1 res.2.2.1 res.2.2.2 by
    have hup := upBack_fold_props L w
    have hinit : Step3Inv L st w [] (U.cutDeg {w})
        ((L.upBack w).foldl (tsinUpBackStep T) (T.tin w)) [] st.dsuParent := by
      refine ⟨hup.1, hup.2.1, fun _ h => by simp at h, ?_, Or.inl rfl, ?_,
        hinv.dsuParent_lt_or_eq, hinv.dsuParent_threeEdgeConn,
        fun x hx => hinv.dsuParent_unprocessed x (by omega), fun _ _ => rfl,
        fun _ h => by simp at h⟩
      · rcases hup.2.2 with heq | ⟨e, he, heq⟩
        · exact Or.inl heq
        · obtain ⟨hnt, hlo⟩ := (T.mem_upBackSet w e).mp ((L.mem_upBack_iff w e).mp he)
          exact Or.inr ⟨e, hnt, by simp [childRegion, hlo], heq⟩
      · have hR : step3Block T w [] [] = {w} := by simp [step3Block, childRegion]
        have hzero : pendingIn T (L.inBack w) {w} = 0 := by
          unfold pendingIn
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro e he
          simp only [Finset.mem_singleton, decide_eq_true_eq]
          obtain ⟨_, hhi⟩ := (T.mem_inBackSet w e).mp ((L.mem_inBack_iff w e).mp he)
          have hlt := (T.hiEp_loEp_props e).1; rw [hhi] at hlt
          exact fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
        rw [hR, hzero]; omega
    simpa using this [] (L.children w) rfl _ hinit
  intro pref suff
  induction suff generalizing pref with
  | nil => intro _ acc h; simpa using h
  | cons c suff' ih =>
    intro hsplit acc h
    have hnd := L.children_nodup w
    rw [hsplit] at hnd
    have hnc : c ∉ pref := fun hm =>
      (List.nodup_append.mp hnd).2.2 c hm c List.mem_cons_self rfl
    have hcs_sub : ∀ c' ∈ pref, c' ∈ T.childrenSet w := fun c' hc' =>
      (L.mem_children_iff w c').mp (by rw [hsplit]; exact List.mem_append_left _ hc')
    have hc_mem : c ∈ T.childrenSet w :=
      (L.mem_children_iff w c).mp (by rw [hsplit]; simp)
    have hnext := step3_preserve h2 L hinv hw hcs_sub hc_mem hnc h
    have hres := ih (pref ++ [c]) (by simpa [List.append_assoc] using hsplit) _ hnext
    simpa [List.append_assoc] using hres

theorem step4_fold {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    {T : DFSTree U} (L : TsinLists U T) {st : TsinState U} {k : ℕ}
    (hinv : TsinInv T st (k + 1)) {w : Fin U.n} (hw : T.tin w = k)
    {deg2 : ℕ} {P2 : List (Fin U.n)} {par2 : Fin U.n → Fin U.n}
    (hinit : Step4Inv L st w [] (L.inBack w) deg2 P2 par2) :
    let res := (L.inBack w).foldl (tsinInBackStep T st w) (deg2, P2, par2)
    Step4Inv L st w (L.inBack w) [] res.1 res.2.1 res.2.2 := by
  suffices ∀ (done rem : List (Fin U.m)), L.inBack w = done ++ rem →
      ∀ (acc : ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)),
      Step4Inv L st w done rem acc.1 acc.2.1 acc.2.2 →
      let res := rem.foldl (tsinInBackStep T st w) acc
      Step4Inv L st w (done ++ rem) [] res.1 res.2.1 res.2.2 by
    simpa using this [] (L.inBack w) rfl _ hinit
  intro done rem
  induction rem generalizing done with
  | nil => intro _ acc h; simpa using h
  | cons e rem' ih =>
    intro hsplit acc h
    have hnext := step4_preserve h2 L hinv hw hsplit h
    have hres := ih (done ++ [e]) (by simpa [List.append_assoc] using hsplit) _ hnext
    simpa [List.append_assoc] using hres

theorem step3_unique_min {U : MultiGraph} {st : TsinState U} {w c : Fin U.n}
    {cs : List (Fin U.n)} (hnd : cs.Nodup) (hc : c ∈ cs) {t_cut deg0 low1 : ℕ}
    {par0 : Fin U.n → Fin U.n}
    (hlow1 : t_cut ≤ low1) (hlc : st.lowpt c < t_cut)
    (hothers : ∀ c' ∈ cs, c' ≠ c → t_cut ≤ st.lowpt c') :
    let res := cs.foldl (tsinChildStep st w) (deg0, low1, [], par0)
    res.2.1 = st.lowpt c ∧ res.2.2.1 = tsinActive st c := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
  have h1_ge : ∀ (l : List (Fin U.n)) (acc : ℕ × ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)),
      t_cut ≤ acc.2.1 → (∀ c' ∈ l, t_cut ≤ st.lowpt c') →
      t_cut ≤ (l.foldl (tsinChildStep st w) acc).2.1 := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons a rest ih =>
      intro acc h hall
      apply ih
      · simp only [tsinChildStep_eq]
        split_ifs with hlt
        · exact hall a List.mem_cons_self
        · exact h
      · exact fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')
  have h2_keep : ∀ (l : List (Fin U.n)) (acc : ℕ × ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)),
      acc.2.1 < t_cut → (∀ c' ∈ l, t_cut ≤ st.lowpt c') →
      (l.foldl (tsinChildStep st w) acc).2.1 = acc.2.1 ∧
      (l.foldl (tsinChildStep st w) acc).2.2.1 = acc.2.2.1 := by
    intro l
    induction l with
    | nil => intro acc _ _; exact ⟨rfl, rfl⟩
    | cons a rest ih =>
      intro acc hlt hall
      have hge := hall a List.mem_cons_self
      have hnot : ¬(st.lowpt a < acc.2.1) := by omega
      simp only [List.foldl_cons, tsinChildStep_eq]
      simp only [hnot, ↓reduceIte]
      exact ih _ hlt (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
  have hnc1 : ∀ c' ∈ l₁, c' ≠ c := fun c' hc' heq => by
    subst heq; exact (List.nodup_append.mp hnd).2.2 c' hc' c' List.mem_cons_self rfl
  have hnc2 : ∀ c' ∈ l₂, c' ≠ c := fun c' hc' heq => by
    subst heq; exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 hc'
  have hmid := h1_ge l₁ (deg0, low1, [], par0) hlow1
    (fun c' hc' => hothers c' (List.mem_append_left _ hc') (hnc1 c' hc'))
  simp only [List.foldl_append, List.foldl_cons]
  set acc1 := l₁.foldl (tsinChildStep st w) (deg0, low1, [], par0)
  have hlt_c : st.lowpt c < acc1.2.1 := by omega
  simp only [tsinChildStep_eq]
  simp only [hlt_c, ↓reduceIte]
  exact h2_keep l₂ _ hlc (fun c' hc' => hothers c' (by simp [hc']) (hnc2 c' hc'))

theorem step4_mem_preserved {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {w y : Fin U.n} {es : List (Fin U.m)} {deg : ℕ} {P : List (Fin U.n)}
    {par : Fin U.n → Fin U.n}
    (hge : ∀ v ∈ P, 2 ≤ st.curDeg v)
    (hyP : y ∈ P) (hnot : ∀ e ∈ es, ¬T.InSubtree y (T.loEp e)) :
    y ∈ (es.foldl (tsinInBackStep T st w) (deg, P, par)).2.1 := by
  induction es generalizing deg P par with
  | nil => exact hyP
  | cons e rest ih =>
    obtain ⟨pref, rem, hPeq, hpin, _, habs⟩ :=
      tsinAbsorbPrefix_props T w (T.loEp e) st.curDeg deg P par hge
    simp only [List.foldl_cons, tsinInBackStep_eq]
    rw [habs]; dsimp only
    have hynot : y ∉ pref := fun hm => hnot e List.mem_cons_self (hpin y hm)
    have hyrem : y ∈ rem := (List.mem_append.mp (hPeq ▸ hyP)).resolve_left hynot
    exact ih (fun v hv => hge v (hPeq ▸ List.mem_append_right _ hv)) hyrem
      (fun e' he' => hnot e' (List.mem_cons_of_mem _ he'))

theorem chainOK_congr {U : MultiGraph} {T : DFSTree U} {st st' : TsinState U}
    {top : Fin U.n} {P : List (Fin U.n)}
    (hch : ChainOK T st top P)
    (heq : ∀ v ∈ P, st'.curDeg v = st.curDeg v ∧ st'.tail v = st.tail v) :
    ChainOK T st' top P := by
  induction P generalizing top with
  | nil => trivial
  | cons v rest ih =>
    obtain ⟨hv_sub, hv_ne, hv_deg, hv_out, hv_tail, hrest⟩ := hch
    obtain ⟨hd, ht⟩ := heq v List.mem_cons_self
    refine ⟨hv_sub, hv_ne, hd.symm ▸ hv_deg, hv_out, ht.trans hv_tail,
      ih hrest (fun u hu => heq u (List.mem_cons_of_mem _ hu))⟩

end Papers.arxiv_2605_13074
