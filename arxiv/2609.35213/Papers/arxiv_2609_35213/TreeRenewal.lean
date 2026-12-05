module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Papers.arxiv_2609_35213.Defs
public import Papers.arxiv_2609_35213.TreeReturns

import Papers.arxiv_2609_35213.TreeBridgeDyck

/-!
# Regular Tree First-Return Enumeration, Parent-Hitting Shift, and Renewal Equation

This module establishes the combinatorial and probabilistic renewal structure of simple random
walk returns on the $D$-regular tree $\mathbb{T}_D$ (`SimpleGraph.regularTreeGraph D`):

* **Catalan enumeration of first-return walks**:
  Via radial projection onto nested `DyckWord`s (`outsidePart = 0`), the number of
  $2(k + 1)$-step first-return walks at the root is $D (D - 1)^k C_k$, giving the exact formula
  $f_{\mathbb{T}}(2n) = \frac{D}{2(D - 1)} c_n \rho^{2n}$.
* **Child-to-parent hitting shift**:
  Decomposing a root first-return walk by its first step to one of the $D$ neighbors of the root
  yields `treeFirstReturnCount D (r + 1) = D * treeHitParentCount D r` and
  `treeFirstReturnProb D (r + 1) = treeHitParentProb D r`.
* **Closed-walk renewal equation**:
  Splitting any positive-length closed walk at its first return time yields the exact convolution
  identities `treeReturnCount_renewal` and `treeReturnProb_renewal`.

## Main declarations

* `Papers.«arxiv-2609.35213».treeFirstReturnCount_two_mul_succ`,
  `Papers.«arxiv-2609.35213».treeFirstReturnProb_two_mul`: exact Catalan enumeration of even-time
  first-return counts and probabilities on $\mathbb{T}_D$.
* `Papers.«arxiv-2609.35213».treeFirstReturnCount_succ_eq_mul_treeHitParentCount`,
  `Papers.«arxiv-2609.35213».treeFirstReturnProb_succ`,
  `Papers.«arxiv-2609.35213».treeHitParentCount_zero`,
  `Papers.«arxiv-2609.35213».treeHitParentProb_zero`: first-step shift identities between root
  first returns and child-to-parent hitting times.
* `Papers.«arxiv-2609.35213».treeReturnCount_renewal`,
  `Papers.«arxiv-2609.35213».treeReturnProb_renewal`: combinatorial and probabilistic renewal
  equations for closed walks on $\mathbb{T}_D$.

## Source correspondence

Corresponds to the combinatorial first-return, parent-hitting, and renewal steps in the proof of
Section 3 (`\label{lem:tree}`) of `R-bridges.tex`
(`arXiv:2609.35213`), proved in Lean under standard Lean axioms.

-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_35213

section EnumerationAndRenewal

private lemma dyckHeight_eq_zero_iff (p : DyckWord) (j : ℕ) :
    dyckHeight p j = 0 ↔
      (p.toList.take j).count DyckStep.U = (p.toList.take j).count DyckStep.D := by
  rw [dyckHeight_def]
  have hle := p.count_D_le_count_U j
  omega

private lemma dyckWord_semilength_eq_zero_iff {p : DyckWord} :
    p.semilength = 0 ↔ p = 0 := by
  rw [← p.toList_eq_nil, List.eq_nil_iff_length_eq_zero, ← p.two_mul_semilength_eq_length]
  omega

private lemma forall_dyckHeight_ne_zero_iff_outsidePart_eq_zero {k : ℕ} {p : DyckWord}
    (hp : p.semilength = k + 1) :
    (∀ j : ℕ, 0 < j → j < 2 * (k + 1) → dyckHeight p j ≠ 0) ↔ p.outsidePart = 0 := by
  have hp0 : p ≠ 0 := fun h ↦ by rw [dyckWord_semilength_eq_zero_iff.mpr h] at hp; omega
  have hlen : p.toList.length = 2 * (k + 1) := by
    rw [← p.two_mul_semilength_eq_length, hp]
  constructor
  · intro h
    have hfr_lt : p.firstReturn + 1 ≤ 2 * (k + 1) := by
      have := p.firstReturn_lt_length hp0
      omega
    have hfr_zero : dyckHeight p (p.firstReturn + 1) = 0 :=
      (dyckHeight_eq_zero_iff p _).mpr (p.count_take_firstReturn_add_one hp0)
    have hfr_eq : p.firstReturn + 1 = 2 * (k + 1) := by
      by_contra hne
      exact h (p.firstReturn + 1) (Nat.succ_pos _) (by omega) hfr_zero
    have hdecomp := p.nest_insidePart_add_outsidePart hp0
    have hfr_add := congrArg DyckWord.firstReturn hdecomp
    rw [DyckWord.firstReturn_add, ite_eq_right_iff.mpr (fun hc ↦ absurd hc DyckWord.nest_ne_zero),
      DyckWord.firstReturn_nest, ← p.insidePart.two_mul_semilength_eq_length] at hfr_add
    have hsemi := p.semilength_insidePart_add_semilength_outsidePart_add_one hp0
    rw [hp] at hsemi
    exact dyckWord_semilength_eq_zero_iff.mp (by omega)
  · intro hout j hj0 hjlt
    have hdecomp := p.nest_insidePart_add_outsidePart hp0
    rw [hout, add_zero] at hdecomp
    have hsemi := p.semilength_insidePart_add_semilength_outsidePart_add_one hp0
    rw [hout, DyckWord.semilength_zero, hp] at hsemi
    have hfr : p.firstReturn = 2 * k + 1 := by
      rw [← hdecomp, DyckWord.firstReturn_nest, ← p.insidePart.two_mul_semilength_eq_length]
      omega
    rw [ne_eq, dyckHeight_eq_zero_iff]
    have hj_pred : j - 1 < p.firstReturn := by omega
    have hlt := p.count_D_lt_count_U_of_lt_firstReturn hj_pred
    rw [show j - 1 + 1 = j by omega] at hlt
    exact hlt.ne'

private lemma dist_regularTreeRoot_eq_zero_iff {D : ℕ} (hD : 1 ≤ D) (v : RegularTreeVertex D) :
    (regularTreeGraph D).dist (regularTreeRoot D) v = 0 ↔ v = regularTreeRoot D := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  rw [dist_regularTreeGraph_root]
  have hbranch : ∀ u : RegularTreeBranch d, u.depth = 0 ↔ u = .base := by
    intro u
    cases u with
    | base => simp [RegularTreeBranch.depth_base]
    | branch j l => simp [RegularTreeBranch.depth_branch]
  exact hbranch v

private def nestedDyckEquiv (k : ℕ) :
    {q : DyckWord // q.semilength = k} ≃
      {p : {p : DyckWord // p.semilength = k + 1} // p.1.outsidePart = 0} where
  toFun q := ⟨⟨q.1.nest, by rw [DyckWord.semilength_nest, q.2]⟩, DyckWord.outsidePart_nest⟩
  invFun p := ⟨p.1.1.insidePart, by
    have hp0 : p.1.1 ≠ 0 := fun h ↦ by
      have hs := p.1.2
      rw [dyckWord_semilength_eq_zero_iff.mpr h] at hs
      omega
    have hs := p.1.1.semilength_insidePart_add_semilength_outsidePart_add_one hp0
    rw [p.2, DyckWord.semilength_zero, p.1.2] at hs
    omega⟩
  left_inv q := Subtype.ext q.1.insidePart_nest
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    have hp0 : p.1.1 ≠ 0 := fun h ↦ by
      have hs := p.1.2
      rw [dyckWord_semilength_eq_zero_iff.mpr h] at hs
      omega
    have hd := p.1.1.nest_insidePart_add_outsidePart hp0
    rw [p.2, add_zero] at hd
    exact hd

/-- Exact enumeration of `2 * (k + 1)`-step first-return walks on `regularTreeGraph D` (`D ≥ 1`):
`treeFirstReturnCount D (2 * (k + 1)) = D * (D - 1) ^ k * catalan k`. -/
theorem treeFirstReturnCount_two_mul_succ {D : ℕ} (hD : 1 ≤ D) (k : ℕ) :
    treeFirstReturnCount D (2 * (k + 1)) = D * (D - 1) ^ k * catalan k := by
  classical
  have hbij_bridge :
      treeFirstReturnCount D (2 * (k + 1)) =
        (Finset.univ.filter fun w : TreeBridgeWalk D (k + 1) ↦
          (walkToDyckWord w).1.outsidePart = 0).card := by
    rw [treeFirstReturnCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ ↦ ⟨TreeBridgeWalk.mk p (mem_treeFirstReturnWalks.mp hp).1, by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← forall_dyckHeight_ne_zero_iff_outsidePart_eq_zero (walkToDyckWord _).2]
          intro j hj0 hjlt
          rw [← dist_getVert_eq_dyckHeight, ne_eq, dist_regularTreeRoot_eq_zero_iff hD]
          exact (mem_treeFirstReturnWalks.mp hp).2.2 j hj0 hjlt⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w.val, by
          rw [mem_treeFirstReturnWalks]
          refine ⟨w.length_val, by omega, fun j hj0 hjlt ↦ ?_⟩
          rw [ne_eq, ← dist_regularTreeRoot_eq_zero_iff hD, dist_getVert_eq_dyckHeight]
          exact (forall_dyckHeight_ne_zero_iff_outsidePart_eq_zero (walkToDyckWord w).2).mpr
            (Finset.mem_filter.mp hw).2 j hj0 hjlt⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (TreeBridgeWalk.ext rfl) }
  rw [hbij_bridge]
  have hpart :
      (Finset.univ.filter fun w : TreeBridgeWalk D (k + 1) ↦
        (walkToDyckWord w).1.outsidePart = 0).card =
        ∑ p ∈ Finset.univ.filter (fun p : {p : DyckWord // p.semilength = k + 1} ↦
          p.1.outsidePart = 0),
          (Finset.univ.filter fun w : TreeBridgeWalk D (k + 1) ↦ walkToDyckWord w = p).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        exists_eq_right']
    · intro p _ q _ hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2
      exact hpq ((Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2)
  rw [hpart]
  have hfiber :
      ∀ p ∈ Finset.univ.filter (fun p : {p : DyckWord // p.semilength = k + 1} ↦
        p.1.outsidePart = 0),
        (Finset.univ.filter fun w : TreeBridgeWalk D (k + 1) ↦ walkToDyckWord w = p).card =
          D * (D - 1) ^ k := by
    intro p hp
    have hout : p.1.outsidePart = 0 := (Finset.mem_filter.mp hp).2
    have hp0 : p.1 ≠ 0 := fun h ↦ by
      have hs := p.2
      rw [dyckWord_semilength_eq_zero_iff.mpr h] at hs
      omega
    have hexc : dyckExcursionCount p.1 = 1 := by
      rw [dyckExcursionCount_of_ne_zero hp0, hout, dyckExcursionCount_zero, add_zero]
    rw [card_treeBridgeWalk_preimage_eq hD (k + 1) p, hexc, pow_one, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hcard_dyck :
      (Finset.univ.filter (fun p : {p : DyckWord // p.semilength = k + 1} ↦
        p.1.outsidePart = 0)).card = catalan k := by
    rw [← Fintype.card_coe, ← DyckWord.card_dyckWord_semilength_eq_catalan k]
    exact Fintype.card_congr
      ((Equiv.subtypeEquivRight (by simp)).trans (nestedDyckEquiv k).symm)
  rw [hcard_dyck]
  ring

private lemma rho_sq_eq {D : ℕ} (hD : 1 ≤ D) :
    rho D ^ 2 = 4 * ((D : ℝ) - 1) / (D : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rw [rho_def, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-- Exact closed form for even-time first-return probabilities on $\mathbb{T}_D$ (`D ≥ 2`):
$f_{\mathbb{T}}(2n) = \frac{D}{2(D - 1)} c_n \rho^{2n}$ for all $n \in \mathbb{N}$. -/
theorem treeFirstReturnProb_two_mul {D : ℕ} (hD : 2 ≤ D) (n : ℕ) :
    treeFirstReturnProb D (2 * n) =
      ((D : ℝ) / (2 * ((D : ℝ) - 1))) * treeCatalanCoeff n * rho D ^ (2 * n) := by
  cases n with
  | zero => simp
  | succ k =>
    have hD1 : 1 ≤ D := by omega
    have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have hD0 : (D : ℝ) ≠ 0 := by linarith
    have hDm1 : (D : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    rw [treeFirstReturnProb_def, treeFirstReturnCount_two_mul_succ hD1 k, treeCatalanCoeff_succ]
    push_cast
    rw [Nat.cast_sub hD1, Nat.cast_one, pow_mul (rho D) 2 (k + 1), rho_sq_eq hD1, div_pow,
      mul_pow, ← pow_mul (D : ℝ) 2 (k + 1)]
    field_simp [hD0, hDm1, h4]
    ring

private def swapRegularTreeBranch {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    RegularTreeBranch k → RegularTreeBranch k
  | .base => .base
  | .branch j l => .branch (σ j) l

private lemma swapRegularTreeBranch_involutive {k : ℕ} (i : Fin (k + 1)) (v : RegularTreeBranch k) :
    swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩)
      (swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) v) = v := by
  cases v with
  | base => rfl
  | branch j l => simp [swapRegularTreeBranch]

private lemma swapRegularTreeBranch_parent {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (v : RegularTreeBranch k) :
    (swapRegularTreeBranch σ v).parent = Option.map (swapRegularTreeBranch σ) v.parent := by
  cases v with
  | base => simp [swapRegularTreeBranch, RegularTreeBranch.parent_base]
  | branch j l =>
    cases l with
    | nil => simp [swapRegularTreeBranch, RegularTreeBranch.parent_branch_nil]
    | cons c l => simp [swapRegularTreeBranch, RegularTreeBranch.parent_branch_cons]

private lemma swapRegularTreeBranch_adj {k : ℕ} (i : Fin (k + 1)) {u v : RegularTreeBranch k}
    (h : (regularTreeBranchGraph k).Adj u v) :
    (regularTreeBranchGraph k).Adj
      (swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) u)
      (swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) v) := by
  rw [regularTreeBranchGraph_adj] at h ⊢
  rcases h with hvu | huv
  · exact Or.inl (by rw [swapRegularTreeBranch_parent, hvu]; rfl)
  · exact Or.inr (by rw [swapRegularTreeBranch_parent, huv]; rfl)

private def swapBranchWalk {k : ℕ} (i : Fin (k + 1)) :
    ∀ {u v : RegularTreeBranch k},
      (regularTreeBranchGraph k).Walk u v →
        (regularTreeBranchGraph k).Walk
          (swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) u)
          (swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) v)
  | _, _, .nil => .nil
  | _, _, .cons hadj q => .cons (swapRegularTreeBranch_adj i hadj) (swapBranchWalk i q)

private lemma length_swapBranchWalk {k : ℕ} (i : Fin (k + 1)) {u v : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) :
    (swapBranchWalk i p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [swapBranchWalk]
    rw [Walk.length_cons, Walk.length_cons, ih]

private lemma getVert_swapBranchWalk {k : ℕ} (i : Fin (k + 1)) {u v : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) (j : ℕ) :
    (swapBranchWalk i p).getVert j =
      swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) (p.getVert j) := by
  induction p generalizing j with
  | nil => simp [swapBranchWalk]
  | cons _ q ih =>
    cases j with
    | zero => rfl
    | succ m => exact ih m

private lemma support_swapBranchWalk {k : ℕ} (i : Fin (k + 1)) {u v : RegularTreeBranch k}
    (p : (regularTreeBranchGraph k).Walk u v) :
    (swapBranchWalk i p).support =
      p.support.map (swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩)) := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [swapBranchWalk]
    rw [Walk.support_cons, Walk.support_cons, List.map_cons, ih]

private lemma swapRegularTreeBranch_eq_base_iff {k : ℕ} (i : Fin (k + 1))
    (v : RegularTreeBranch k) :
    swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) v = .base ↔ v = .base := by
  cases v <;> simp [swapRegularTreeBranch]

private lemma not_adj_base_self (k : ℕ) :
    ¬ (regularTreeBranchGraph k).Adj .base .base := by
  rw [regularTreeBranchGraph_adj, RegularTreeBranch.parent_base]
  simp

private lemma not_adj_base_branch_cons {k : ℕ} (i : Fin (k + 1)) (c : Fin k)
    (l : List (Fin k)) :
    ¬ (regularTreeBranchGraph k).Adj .base (.branch i (c :: l)) := by
  rw [regularTreeBranchGraph_adj, RegularTreeBranch.parent_branch_cons,
    RegularTreeBranch.parent_base]
  simp

private def rootNeighborIndex {k : ℕ} :
    (w : RegularTreeBranch k) → (regularTreeBranchGraph k).Adj .base w → Fin (k + 1)
  | .base, h => False.elim (not_adj_base_self k h)
  | .branch i [], _ => i
  | .branch i (c :: l), h => False.elim (not_adj_base_branch_cons i c l h)

private lemma eq_branch_rootNeighborIndex {k : ℕ} (w : RegularTreeBranch k)
    (hadj : (regularTreeBranchGraph k).Adj .base w) :
    w = .branch (rootNeighborIndex w hadj) [] := by
  cases w with
  | base => exact False.elim (not_adj_base_self k hadj)
  | branch i l =>
    cases l with
    | nil => rfl
    | cons c l => exact False.elim (not_adj_base_branch_cons i c l hadj)

private lemma swap_branch_zero {k : ℕ} (i : Fin (k + 1)) :
    swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩)
      (.branch ⟨0, Nat.succ_pos k⟩ []) = .branch i [] := by
  simp [swapRegularTreeBranch]

private lemma swap_branch_self {k : ℕ} (i : Fin (k + 1)) :
    swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) (.branch i []) =
      .branch ⟨0, Nat.succ_pos k⟩ [] := by
  simp [swapRegularTreeBranch]

private lemma swap_base {k : ℕ} (i : Fin (k + 1)) :
    swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) .base = .base := rfl

private def IsFirstReturnBranchWalk (k r : ℕ)
    (p : (regularTreeBranchGraph k).Walk .base .base) : Prop :=
  p.length = r + 1 ∧ ∀ j : ℕ, 0 < j → j < r + 1 → p.getVert j ≠ .base

private def firstReturnBranchEquiv {k r : ℕ} :
    Fin (k + 1) × {q // q ∈ treeHitParentWalks k r} ≃
      {p : (regularTreeBranchGraph k).Walk .base .base // IsFirstReturnBranchWalk k r p} where
  toFun := fun ⟨i, ⟨q, hq⟩⟩ ↦
    let hadj : (regularTreeBranchGraph k).Adj .base (.branch i []) :=
      regularTreeBranchGraph_adj.mpr (Or.inl (RegularTreeBranch.parent_branch_nil i))
    let q' : (regularTreeBranchGraph k).Walk (.branch i []) .base :=
      (swapBranchWalk i q).copy (swap_branch_zero i) (swap_base i)
    ⟨Walk.cons hadj q', by
      have hq_mem := mem_treeHitParentWalks.mp hq
      have hq'_len : q'.length = r := by
        rw [Walk.length_copy, length_swapBranchWalk, hq_mem.1]
      refine ⟨by rw [Walk.length_cons, hq'_len], fun j hj0 hjlt ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      change q'.getVert m ≠ RegularTreeBranch.base
      rw [Walk.getVert_copy, getVert_swapBranchWalk, ne_eq, swapRegularTreeBranch_eq_base_iff]
      exact hq_mem.2 m (by omega)⟩
  invFun := fun ⟨p, hp⟩ ↦
    match p, hp with
    | .nil, hp => False.elim (by
        have hlen := hp.1
        rw [Walk.length_nil] at hlen
        omega)
    | @Walk.cons _ _ _ w _ hadj q, hp =>
      let i := rootNeighborIndex w hadj
      let q₀ : (regularTreeBranchGraph k).Walk (.branch ⟨0, Nat.succ_pos k⟩ []) .base :=
        (swapBranchWalk i q).copy
          (by rw [eq_branch_rootNeighborIndex w hadj, swap_branch_self i]) (swap_base i)
      ⟨i, ⟨q₀, by
        rw [mem_treeHitParentWalks]
        have hq_len : q.length = r := by
          have hl := hp.1
          rw [Walk.length_cons] at hl
          omega
        have hq₀_len : q₀.length = r := by
          rw [Walk.length_copy, length_swapBranchWalk, hq_len]
        refine ⟨hq₀_len, fun j hjlt ↦ ?_⟩
        rw [Walk.getVert_copy, getVert_swapBranchWalk, ne_eq, swapRegularTreeBranch_eq_base_iff]
        exact hp.2 (j + 1) (Nat.succ_pos j) (by omega)⟩⟩
  left_inv := fun ⟨i, ⟨q, _⟩⟩ ↦ by
    dsimp only [rootNeighborIndex]
    refine Prod.ext rfl ?_
    apply Subtype.ext
    apply Walk.ext_support
    rw [Walk.support_copy, support_swapBranchWalk, Walk.support_copy, support_swapBranchWalk,
      List.map_map]
    have hid :
        (swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) ∘
          swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩)) = id := by
      funext v
      exact swapRegularTreeBranch_involutive i v
    rw [hid, List.map_id]
  right_inv := fun ⟨p, hp⟩ ↦ by
    cases p with
    | nil =>
      exfalso
      have hlen := hp.1
      rw [Walk.length_nil] at hlen
      omega
    | @cons _ w _ hadj q =>
      apply Subtype.ext
      apply Walk.ext_support
      dsimp only
      rw [Walk.support_cons, Walk.support_cons, Walk.support_copy, support_swapBranchWalk,
        Walk.support_copy, support_swapBranchWalk, List.map_map]
      congr 1
      let i := rootNeighborIndex w hadj
      have hid :
          (swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩) ∘
            swapRegularTreeBranch (Equiv.swap i ⟨0, Nat.succ_pos k⟩)) = id := by
        funext v
        exact swapRegularTreeBranch_involutive i v
      rw [hid, List.map_id]

/-- First-step decomposition of first-return walk counts via child-to-parent hitting walk counts:
`treeFirstReturnCount D (r + 1) = D * treeHitParentCount D r` for all `D, r : ℕ`. -/
theorem treeFirstReturnCount_succ_eq_mul_treeHitParentCount (D r : ℕ) :
    treeFirstReturnCount D (r + 1) = D * treeHitParentCount D r := by
  classical
  cases D with
  | zero =>
    rw [zero_mul, treeFirstReturnCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hlen := (mem_treeFirstReturnWalks.mp hp).1
    cases p with
    | nil => rw [Walk.length_nil] at hlen; omega
    | cons hadj _ =>
      rw [regularTreeGraph_zero] at hadj
      exact hadj
  | succ k =>
    rw [treeFirstReturnCount_def, treeHitParentCount_def]
    have hmul : (k + 1) * (treeHitParentWalks k r).card =
        Fintype.card (Fin (k + 1) × {q // q ∈ treeHitParentWalks k r}) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    rw [← Fintype.card_coe, hmul]
    have hbridge :
        {p // p ∈ treeFirstReturnWalks (k + 1) (r + 1)} ≃
          {p : (regularTreeBranchGraph k).Walk .base .base // IsFirstReturnBranchWalk k r p} :=
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, by
          have hm := mem_treeFirstReturnWalks.mp hp
          exact ⟨hm.1, hm.2.2⟩⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, mem_treeFirstReturnWalks.mpr ⟨hp.1, Nat.succ_pos r, hp.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact Fintype.card_congr (hbridge.trans firstReturnBranchEquiv.symm)

/-- Shift identity relating first-return probabilities from the root to parent-hitting probabilities
from a child (`D ≥ 1`): `treeFirstReturnProb D (r + 1) = treeHitParentProb D r`. -/
theorem treeFirstReturnProb_succ {D : ℕ} (hD : 1 ≤ D) (r : ℕ) :
    treeFirstReturnProb D (r + 1) = treeHitParentProb D r := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [treeFirstReturnProb_def, treeHitParentProb_def,
    treeFirstReturnCount_succ_eq_mul_treeHitParentCount, Nat.cast_mul, pow_succ',
    mul_div_mul_left _ _ hD0]

/-- At step `0`, no walk from a depth-1 child hits the root (`treeHitParentCount D 0 = 0`). -/
@[simp, grind =]
theorem treeHitParentCount_zero (D : ℕ) : treeHitParentCount D 0 = 0 := by
  cases D with
  | zero => simp [treeHitParentCount_def]
  | succ k =>
    have h := treeFirstReturnCount_succ_eq_mul_treeHitParentCount (k + 1) 0
    rw [zero_add, treeFirstReturnCount_odd odd_one] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Nat.succ_ne_zero k)

/-- At step `0`, `treeHitParentProb D 0 = 0`. -/
@[simp, grind =]
theorem treeHitParentProb_zero (D : ℕ) : treeHitParentProb D 0 = 0 := by
  simp [treeHitParentProb_def]

private lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

/-- Exact combinatorial renewal equation for closed walks on `regularTreeGraph D` (`1 ≤ r`):
splitting any closed walk of length `r` at its first positive return time `k ∈ [1, r]` yields
`treeReturnCount D r = ∑ k ∈ Finset.Icc 1 r, treeFirstReturnCount D k * treeReturnCount D (r - k)`.
-/
theorem treeReturnCount_renewal {D r : ℕ} (hr : 1 ≤ r) :
    treeReturnCount D r =
      ∑ k ∈ Finset.Icc 1 r, treeFirstReturnCount D k * treeReturnCount D (r - k) := by
  classical
  rw [treeReturnCount_def]
  have hsum :
      (∑ k ∈ Finset.Icc 1 r, treeFirstReturnCount D k * treeReturnCount D (r - k)) =
        ((Finset.Icc 1 r).sigma fun k ↦
          treeFirstReturnWalks D k ×ˢ treeReturnWalks D (r - k)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_product, treeFirstReturnCount_def, treeReturnCount_def]
  rw [hsum]
  symm
  refine Finset.card_bij (fun ⟨k, p₁, p₂⟩ _ ↦ p₁.append p₂) ?_ ?_ ?_
  · rintro ⟨k, p₁, p₂⟩ hmem
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      mem_treeFirstReturnWalks, mem_treeReturnWalks] at hmem
    rcases hmem with ⟨⟨_, hkr⟩, ⟨hp₁, _, _⟩, hp₂⟩
    rw [mem_treeReturnWalks, Walk.length_append, hp₁, hp₂]
    omega
  · rintro ⟨k₁, p₁, p₂⟩ hm₁ ⟨k₂, q₁, q₂⟩ hm₂ heq
    dsimp only at heq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      mem_treeFirstReturnWalks, mem_treeReturnWalks] at hm₁ hm₂
    rcases hm₁ with ⟨⟨hk₁_ge, _⟩, ⟨hp₁_len, _, hp₁_av⟩, _⟩
    rcases hm₂ with ⟨⟨hk₂_ge, _⟩, ⟨hq₁_len, _, hq₁_av⟩, _⟩
    have hk_eq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heq_k | hgt
      · exfalso
        have hv := congrArg (fun w ↦ w.getVert k₁) heq
        rw [Walk.getVert_append, Walk.getVert_append, hp₁_len, hq₁_len,
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc (lt_irrefl k₁)), Nat.sub_self,
          Walk.getVert_zero, ite_eq_left_iff.mpr (fun hc ↦ absurd hlt hc)] at hv
        exact hq₁_av k₁ (by omega) hlt hv.symm
      · exact heq_k
      · exfalso
        have hv := congrArg (fun w ↦ w.getVert k₂) heq
        rw [Walk.getVert_append, Walk.getVert_append, hp₁_len, hq₁_len,
          ite_eq_left_iff.mpr (fun hc ↦ absurd hgt hc),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc (lt_irrefl k₂)), Nat.sub_self,
          Walk.getVert_zero] at hv
        exact hp₁_av k₂ (by omega) hgt hv
    subst hk_eq
    have hsupp := congrArg Walk.support heq
    rw [Walk.support_append, Walk.support_append] at hsupp
    have hlen_supp : p₁.support.length = q₁.support.length := by
      rw [Walk.length_support, Walk.length_support, hp₁_len, hq₁_len]
    obtain ⟨hs₁, hs₂_tail⟩ := List.append_inj hsupp hlen_supp
    have hp₁q₁ : p₁ = q₁ := Walk.ext_support hs₁
    have hp₂q₂ : p₂ = q₂ := by
      apply Walk.ext_support
      rw [walk_support_eq_cons p₂, walk_support_eq_cons q₂, hs₂_tail]
    subst hp₁q₁ hp₂q₂
    rfl
  · intro p hp
    have hp_len : p.length = r := mem_treeReturnWalks.mp hp
    have hex : ∃ j : ℕ, 1 ≤ j ∧ p.getVert j = regularTreeRoot D :=
      ⟨r, hr, by rw [← hp_len, Walk.getVert_length]⟩
    let k := Nat.find hex
    have hk_spec : 1 ≤ k ∧ p.getVert k = regularTreeRoot D := Nat.find_spec hex
    have hk_pos : 0 < k := by have := hk_spec.1; omega
    have hk_le : k ≤ r := Nat.find_min' hex ⟨hr, by rw [← hp_len, Walk.getVert_length]⟩
    let p₁ : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D) :=
      (p.take k).copy rfl hk_spec.2
    let p₂ : (regularTreeGraph D).Walk (regularTreeRoot D) (regularTreeRoot D) :=
      (p.drop k).copy hk_spec.2 rfl
    have hp₁_len : (p.take k).length = k := by
      rw [Walk.take_length, hp_len, min_eq_left hk_le]
    have hp₂_len : (p.drop k).length = r - k := by
      have happ := congrArg Walk.length (Walk.append_take_drop_eq p k)
      rw [Walk.length_append, hp₁_len, hp_len] at happ
      omega
    refine ⟨⟨k, p₁, p₂⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
        mem_treeFirstReturnWalks, mem_treeReturnWalks]
      refine ⟨⟨hk_spec.1, hk_le⟩, ⟨?_, hk_pos, ?_⟩, by simpa [p₂] using hp₂_len⟩
      · simpa [p₁] using hp₁_len
      · intro j hj0 hjlt
        simp only [p₁, Walk.getVert_copy, Walk.take_getVert, min_eq_right hjlt.le]
        intro hj_eq
        exact Nat.find_min hex hjlt ⟨by omega, hj_eq⟩
    · dsimp only
      apply Walk.ext_support
      have happ := congrArg Walk.support (Walk.append_take_drop_eq p k)
      rw [Walk.support_append] at happ
      simp only [p₁, p₂, Walk.support_append, Walk.support_copy, happ]

/-- Probabilistic renewal equation for simple random walk returns on `regularTreeGraph D`
(`1 ≤ D`, `1 ≤ r`):
`treeReturnProb D r = ∑ k ∈ Finset.Icc 1 r, treeFirstReturnProb D k * treeReturnProb D (r - k)`. -/
theorem treeReturnProb_renewal {D r : ℕ} (hD : 1 ≤ D) (hr : 1 ≤ r) :
    treeReturnProb D r =
      ∑ k ∈ Finset.Icc 1 r, treeFirstReturnProb D k * treeReturnProb D (r - k) := by
  have hDr : (D : ℝ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr (by omega))
  rw [treeReturnProb_def, treeReturnCount_renewal hr, div_eq_iff hDr, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
  have hpow : (D : ℝ) ^ r = (D : ℝ) ^ k * (D : ℝ) ^ (r - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkr]
  have hDk : (D : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  have hDrk : (D : ℝ) ^ (r - k) ≠ 0 := pow_ne_zero (r - k) (Nat.cast_ne_zero.mpr (by omega))
  rw [treeFirstReturnProb_def, treeReturnProb_def, Nat.cast_mul, hpow]
  field_simp [hDk, hDrk]

end EnumerationAndRenewal

end Papers.arxiv_2609_35213
