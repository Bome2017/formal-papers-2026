module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.VisibilityGeometry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Papers.arxiv_2607_16078.LCABase

/-!
# FPT Membership Parameterized by Visibility and Polynomial-Time Decidability on LCA Trees

This module completes the formalization of the two main positive complexity theorems of Dominik
Scheder and Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using split and join*
(`arXiv:2607.16078`, Section 1.2 & Section 3.1, Theorem `FPTResult`, lines 260–262 & 838–850):

* **`visValList_eq_optRev`** and **`visDecidePadded_eq_true_iff`**: exactness of the bounded-budget
  bottom-up visibility DP (`VisibilityPolyTime.lean`) whenever
  `2 ^ (treeVisibility inst * (treeVisibility inst + 1)) ≤ budget`.
* **`stackelbergVC_mem_FPT_visibility`**:
  `StackelbergVCTree ∈ FPT encStackelbergVCTreeInstance treeVisibility`.
* **`stackelbergVC_lca_mem_P`**:
  `StackelbergVCLCA ∈ P encStackelbergVCTreeInstance`.

## Main results

* `Papers.arxiv_2607_16078.visValList_eq_optRev`.
* `Papers.arxiv_2607_16078.visDecidePadded_eq_true_iff`.
* `Papers.arxiv_2607_16078.stackelbergVC_mem_FPT_visibility`.
* `Papers.arxiv_2607_16078.stackelbergVC_lca_mem_P`.
-/

public section

namespace Papers.arxiv_2607_16078

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal NNReal BigOperators

section VisibilityDPExactness

/-- Encode a Boolean predicate `f : ℕ → Bool` on `{0, ..., n - 1}` as a bitmask `< 2 ^ n`. -/
private def maskOfPred (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * maskOfPred (fun i => f (i + 1)) n + if f 0 then 1 else 0

private lemma maskOfPred_lt (f : ℕ → Bool) : ∀ n, maskOfPred f n < 2 ^ n
  | 0 => by simp [maskOfPred]
  | n + 1 => by
      have ih := maskOfPred_lt (fun i => f (i + 1)) n
      dsimp only [maskOfPred]
      rw [pow_succ']
      cases f 0 <;> simp <;> omega

private lemma maskOfPred_testBit (f : ℕ → Bool) :
    ∀ (n j : ℕ), j < n → (maskOfPred f n).testBit j = f j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj => by
      dsimp only [maskOfPred]
      cases j with
      | zero =>
        cases hf : f 0
        · simp [Nat.testBit_zero]
        · simp [Nat.testBit_zero]
      | succ j' =>
        have ih := maskOfPred_testBit (fun i => f (i + 1)) n j' (by omega)
        cases hf : f 0
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.testBit_succ]
          have hdiv : 2 * maskOfPred (fun i => f (i + 1)) n / 2 =
              maskOfPred (fun i => f (i + 1)) n := by omega
          simpa only [Nat.shiftRight_eq_div_pow, pow_one, hdiv] using ih
        · simp only [↓reduceIte, Nat.testBit_succ]
          have hdiv : (2 * maskOfPred (fun i => f (i + 1)) n + 1) / 2 =
              maskOfPred (fun i => f (i + 1)) n := by omega
          simpa only [Nat.shiftRight_eq_div_pow, pow_one, hdiv] using ih

private lemma mem_maskSelectList_iff (l : List ℕ) (mask v : ℕ) :
    v ∈ maskSelectList l mask ↔
      ∃ (i : ℕ) (hi : i < l.length), l[i] = v ∧ mask.testBit i = true := by
  rw [maskSelectList_eq_map]
  simp only [List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, idx, ⟨hzip, hbit⟩, rfl⟩
    rw [List.mem_iff_getElem] at hzip
    obtain ⟨i, hi, hpair⟩ := hzip
    simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hi hpair
    exact ⟨i, hi, hpair.1, hpair.2 ▸ hbit⟩
  · rintro ⟨i, hi, rfl, hbit⟩
    refine ⟨l[i], i, ⟨?_, hbit⟩, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp [List.getElem_zipIdx]⟩

private lemma nodup_maskSelectList {l : List ℕ} (hnd : l.Nodup) (mask : ℕ) :
    (maskSelectList l mask).Nodup := by
  rw [maskSelectList_eq_map]
  have hsub : ((l.zipIdx.filter fun p => mask.testBit p.2).map Prod.fst).Sublist
      (l.zipIdx.map Prod.fst) :=
    (List.filter_sublist).map Prod.fst
  have hmap : l.zipIdx.map Prod.fst = l := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [hmap] at hsub
  exact hsub.nodup hnd

private lemma length_maskSelectList_le (l : List ℕ) (mask : ℕ) :
    (maskSelectList l mask).length ≤ l.length := by
  rw [maskSelectList_eq_map, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Upper bound: on any induced subgraph `H` of an independent-`P` instance `inst`, `optRev` is at
most `sumWeightsNat inst`. -/
private lemma optRev_induced_le_sumWeightsNat (inst : StackelbergVCTreeInstance)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    (H : Finset {x // x ∈ inst.graph.vertices}) (C : Commitment {v // v ∈ H}) :
    optRev (inducedSubgraph inst.graph.induced H) (restrictFinset H inst.toPriceable)
      (fun v => inst.toWeight v.1) C ≤
    WithBot.some ((sumWeightsNat inst : ℕ) : ℝ≥0∞) := by
  have hIndH : (inducedSubgraph inst.graph.induced H).IsIndepSet
      ((restrictFinset H inst.toPriceable : Finset _) : Set _) := by
    intro a ha b hb hne hadj
    exact hInd (mem_restrictFinset.mp ha) (mem_restrictFinset.mp hb)
      (fun h => hne (Subtype.ext h)) hadj
  have hup := optRev_le_sum_fixed_of_isIndepSet (G := inducedSubgraph inst.graph.induced H)
    (P := restrictFinset H inst.toPriceable) (w := fun v => inst.toWeight v.1) (C := C) hIndH
  refine hup.trans (WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr ?_))
  rw [sumWeightsNat_eq_sum, Nat.cast_sum]
  calc
    ∑ v ∈ (restrictFinset H inst.toPriceable)ᶜ, inst.toWeight v.1
      ≤ ∑ v : {x // x ∈ H}, inst.toWeight v.1 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    _ = ∑ v ∈ H, ((weightLookup inst.weights v.1 : ℕ) : ℝ≥0) := by
        rw [← Finset.sum_attach H]
        exact Finset.sum_congr rfl fun v _ => StackelbergVCTreeInstance.toWeight_apply inst v.1
    _ ≤ ∑ v : {x // x ∈ inst.graph.vertices}, ((weightLookup inst.weights v.1 : ℕ) : ℝ≥0) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le

private lemma addCapNat_eq_of_le {cap a b : ℕ} (hle : a + b ≤ cap) :
    addCapNat cap a b = a + b := by
  rw [addCapNat_eq_min, Nat.min_eq_right hle]

private lemma foldl_addCapNat_eq_sum {α : Type*} (cap : ℕ) (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init + (l.map f).sum ≤ cap →
      l.foldl (fun acc x => addCapNat cap acc (f x)) init = init + (l.map f).sum
  | [], init, _ => by simp
  | x :: rest, init, hle => by
      simp only [List.map_cons, List.sum_cons] at hle ⊢
      rw [List.foldl_cons, addCapNat_eq_of_le (by omega),
        foldl_addCapNat_eq_sum cap f rest (init + f x) (by omega)]
      omega

private lemma foldl_max_eq_sup {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ),
      (init ≤ l.foldl (fun best x => if decide (best < f x) then f x else best) init) ∧
      (∀ x ∈ l, f x ≤ l.foldl (fun best x => if decide (best < f x) then f x else best) init) ∧
      (l.foldl (fun best x => if decide (best < f x) then f x else best) init = init ∨
        ∃ x ∈ l, l.foldl (fun best x => if decide (best < f x) then f x else best) init = f x)
  | [], init => ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
  | a :: rest, init => by
      set nxt := if decide (init < f a) then f a else init
      have hnxt1 : init ≤ nxt := by dsimp only [nxt]; by_cases h : init < f a <;> simp [h]; omega
      have hnxt2 : f a ≤ nxt := by dsimp only [nxt]; by_cases h : init < f a <;> simp [h]; omega
      have hnxtEq : nxt = init ∨ nxt = f a := by
        dsimp only [nxt]; by_cases h : init < f a <;> simp [h]
      obtain ⟨h1, h2, h3⟩ := foldl_max_eq_sup f rest nxt
      rw [List.foldl_cons]
      refine ⟨hnxt1.trans h1, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hrest
        · exact hnxt2.trans h1
        · exact h2 x hrest
      · rcases h3 with hEq | ⟨x, hx, hEq⟩
        · rcases hnxtEq with h | h
          · exact Or.inl (hEq.trans h)
          · exact Or.inr ⟨a, List.mem_cons_self, hEq.trans h⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hEq⟩

private lemma withBot_sum_some {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, WithBot.some ((f a : ℕ) : ℝ≥0∞)) = WithBot.some (((∑ a ∈ s, f a : ℕ) : ℝ≥0∞)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Nat.cast_add]
    rfl

/-- **Exactness of `solveVisComponent`**: on any `VisCompSplitData` component whose border
subtrees are already correctly populated in `dpMap`, `solveVisComponent` computes
`optRev` on `H`. -/
private lemma solveVisComponent_eq_optRev (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    {H comp borderSet : Finset {x // x ∈ inst.graph.vertices}}
    (d : VisCompSplitData inst.graph.induced inst.toPriceable (bfsRoot inst.graph ht)
      H comp borderSet)
    {compVerts pinnedSold border : List ℕ}
    (hc : IsUpwardClosedComp inst compVerts)
    (hCompEq : compVertsFinset inst compVerts = comp)
    (hPinNd : pinnedSold.Nodup) (hBorNd : border.Nodup)
    (hDisjPB : ∀ v, v ∈ pinnedSold → v ∉ border)
    (hPinSub : ∀ v ∈ pinnedSold, v ∈ compVerts ∧ v ∈ inst.priceable)
    (hBorIff : ∀ q : {x // x ∈ inst.graph.vertices}, q.1 ∈ border ↔ q ∈ borderSet)
    (hBorMemVerts : ∀ v ∈ border, v ∈ inst.graph.vertices)
    (hLenLe : pinnedSold.length + border.length ≤ treeVisibility inst)
    {budget : ℕ} (hB : 2 ^ (treeVisibility inst * (treeVisibility inst + 1)) ≤ budget)
    (C₀ : Commitment {v // v ∈ H})
    (hC₀_yes : ∀ x ∈ C₀.yes, x.1 ∈ comp ∧ x.1 ∉ borderSet)
    (hC₀_no : ∀ x ∈ C₀.no, x.1 ∈ comp ∧ x.1 ∈ inst.toPriceable ∧ x.1 ∉ borderSet)
    (hC₀_exact : ∀ v ∈ comp, v ∈ inst.toPriceable → v ∉ borderSet →
      ∃ hv : v ∈ H, (⟨v, hv⟩ : {x // x ∈ H}) ∈ C₀.yes ∨ (⟨v, hv⟩ : {x // x ∈ H}) ∈ C₀.no)
    (hPinMatch : ∀ x : {v // v ∈ comp},
      (⟨x.1, d.comp_sub x.2⟩ : {v // v ∈ H}) ∈ C₀.yes ↔ x.1.1 ∈ pinnedSold)
    (dpMap : List (ℕ × (ℕ × ℕ)))
    (hDP : ∀ q ∈ borderSet,
      optRev (inducedSubgraph inst.graph.induced (subtreeVerts inst.graph.induced
          (bfsRoot inst.graph ht) q))
        (restrictFinset (subtreeVerts inst.graph.induced (bfsRoot inst.graph ht) q)
          inst.toPriceable)
        (fun v => inst.toWeight v.1)
        (Commitment.singletonYes ⟨q, mem_subtreeVerts.mpr (isAncestor_refl _ _ q)⟩) =
        WithBot.some (((lookupVisDP dpMap q.1).1 : ℕ) : ℝ≥0∞) ∧
      optRev (inducedSubgraph inst.graph.induced (subtreeVerts inst.graph.induced
          (bfsRoot inst.graph ht) q))
        (restrictFinset (subtreeVerts inst.graph.induced (bfsRoot inst.graph ht) q)
          inst.toPriceable)
        (fun v => inst.toWeight v.1)
        (Commitment.singletonNo ⟨q, mem_subtreeVerts.mpr (isAncestor_refl _ _ q)⟩) =
        WithBot.some (((lookupVisDP dpMap q.1).2 : ℕ) : ℝ≥0∞)) :
    optRev (inducedSubgraph inst.graph.induced H) (restrictFinset H inst.toPriceable)
      (fun v => inst.toWeight v.1) C₀ =
    WithBot.some ((solveVisComponent inst (bfsOrder inst.graph) (sumWeightsNat inst) budget dpMap
      compVerts pinnedSold border : ℕ) : ℝ≥0∞) := by
  let G := inst.graph.induced
  let P := inst.toPriceable
  let r := bfsRoot inst.graph ht
  let ord := bfsOrder inst.graph
  let cap := sumWeightsNat inst
  have hT : G.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have hSplit := optRev_visComp_split hT d inst.toWeight C₀ hC₀_yes hC₀_no hC₀_exact
  dsimp only at hSplit
  have hCapH : optRev (inducedSubgraph G H) (restrictFinset H P) (fun v => inst.toWeight v.1) C₀ ≤
      WithBot.some ((cap : ℕ) : ℝ≥0∞) :=
    optRev_induced_le_sumWeightsNat inst hInd H C₀
  have h2leB : 2 ^ border.length ≤ budget :=
    (visibilityBudget_bounds (by omega : border.length ≤ treeVisibility inst)).1.trans hB
  have hminB : min budget (2 ^ border.length) = 2 ^ border.length := min_eq_right h2leB
  -- Evaluation lemma for any bitmask `mask : ℕ`.
  have hEvalMask : ∀ mask : ℕ,
      let A : Finset {x // x ∈ inst.graph.vertices} :=
        borderSet.filter fun q => q.1 ∈ maskSelectList border mask
      WithBot.some ((evalVisBorderMask inst ord cap budget dpMap compVerts pinnedSold border mask :
          ℕ) : ℝ≥0∞) =
      optRev (inducedSubgraph G comp) (restrictFinset comp P) (fun x => inst.toWeight x.1)
          (exactSoldCommitment (restrictFinset comp P)
            ((Finset.univ.filter fun x => (⟨x.1, d.comp_sub x.2⟩ : {v // v ∈ H}) ∈ C₀.yes) ∪
              restrictFinset comp A)) +
        ∑ q ∈ borderSet,
          optRev (inducedSubgraph G (subtreeVerts G r q))
            (restrictFinset (subtreeVerts G r q) P) (fun x => inst.toWeight x.1)
            (if q ∈ A then
              Commitment.singletonYes ⟨q, mem_subtreeVerts.mpr (isAncestor_refl G r q)⟩
             else
              Commitment.singletonNo ⟨q, mem_subtreeVerts.mpr (isAncestor_refl G r q)⟩) := by
    intro mask A
    have hAsub : A ⊆ borderSet := Finset.filter_subset _ _
    let soldList := pinnedSold ++ maskSelectList border mask
    have hSelSub : ∀ v ∈ maskSelectList border mask, v ∈ border := fun v hv => by
      obtain ⟨i, hi, rfl, _⟩ := (mem_maskSelectList_iff border mask v).mp hv
      exact List.getElem_mem hi
    have hSoldNd : soldList.Nodup := List.nodup_append.mpr
      ⟨hPinNd, nodup_maskSelectList hBorNd mask, fun a ha b hb hEq =>
        hDisjPB a ha (hEq ▸ hSelSub b hb)⟩
    have hSoldSub : ∀ v ∈ soldList, v ∈ compVerts ∧ v ∈ inst.priceable := by
      intro v hv
      rcases List.mem_append.mp hv with h1 | h2
      · exact hPinSub v h1
      · have hvB := hSelSub v h2
        have hvV := hBorMemVerts v hvB
        have hvBS : (⟨v, hvV⟩ : {x // x ∈ inst.graph.vertices}) ∈ borderSet :=
          (hBorIff ⟨v, hvV⟩).mp hvB
        exact ⟨mem_compVertsFinset.mp (hCompEq.symm ▸ d.border_sub_comp hvBS),
          (StackelbergVCTreeInstance.mem_toPriceable inst ⟨v, hvV⟩).mp (d.border_sub_P hvBS)⟩
    have hSoldLen : soldList.length ≤ treeVisibility inst := by
      dsimp only [soldList]
      rw [List.length_append]
      have := length_maskSelectList_le border mask
      omega
    have hLP := solveSoldLP_eq_optRev inst ht hInd compVerts soldList hc hSoldNd hSoldSub
      hSoldLen hB
    dsimp only at hLP
    -- Reindex `compVertsFinset inst compVerts` to `comp`.
    let eC : {v // v ∈ compVertsFinset inst compVerts} ≃ {v // v ∈ comp} :=
      { toFun := fun x => ⟨x.1, hCompEq ▸ x.2⟩
        invFun := fun y => ⟨y.1, hCompEq.symm ▸ y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hCompLP : optRev (inducedSubgraph G comp) (restrictFinset comp P)
        (fun x => inst.toWeight x.1)
        (exactSoldCommitment (restrictFinset comp P)
          ((Finset.univ.filter fun x => (⟨x.1, d.comp_sub x.2⟩ : {v // v ∈ H}) ∈ C₀.yes) ∪
            restrictFinset comp A)) =
        WithBot.some ((solveSoldLP inst ord compVerts soldList cap budget : ℕ) : ℝ≥0∞) := by
      rw [← hLP]
      symm
      apply iso_optRev_eq eC
      · intro _ _; rfl
      · intro _; rw [mem_restrictFinset, mem_restrictFinset]; rfl
      · intro _; rfl
      · intro x
        change x ∈ (exactSoldCommitment _ _).yes ↔ (⟨x.1, hCompEq ▸ x.2⟩ : {v // v ∈ comp}) ∈
          (exactSoldCommitment _ _).yes
        simp only [exactSoldCommitment_yes, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, mem_restrictFinset, soldList, List.mem_append, A]
        rw [hPinMatch ⟨x.1, hCompEq ▸ x.2⟩]
        constructor
        · rintro (h1 | h2)
          · exact Or.inl h1
          · exact Or.inr ⟨(hBorIff x.1).mp (hSelSub x.1.1 h2), h2⟩
        · rintro (h1 | ⟨_, h2⟩)
          · exact Or.inl h1
          · exact Or.inr h2
      · intro x
        change x ∈ (exactSoldCommitment _ _).no ↔ (⟨x.1, hCompEq ▸ x.2⟩ : {v // v ∈ comp}) ∈
          (exactSoldCommitment _ _).no
        simp only [exactSoldCommitment_no, Finset.mem_sdiff, mem_restrictFinset,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, soldList,
          List.mem_append, A]
        rw [hPinMatch ⟨x.1, hCompEq ▸ x.2⟩]
        constructor
        · rintro ⟨hxP, hxNot⟩
          exact ⟨hxP, fun h => hxNot (h.imp id fun h2 => h2.2)⟩
        · rintro ⟨hxP, hxNot⟩
          exact ⟨hxP, fun h => hxNot (h.imp id fun h2 => ⟨(hBorIff x.1).mp (hSelSub x.1.1 h2), h2⟩)⟩
    -- Express the border subtree sum as `WithBot.some (∑ q ∈ borderSet, childVal q)`.
    let childVal : {x // x ∈ inst.graph.vertices} → ℕ :=
      fun q => if q ∈ A then (lookupVisDP dpMap q.1).1 else (lookupVisDP dpMap q.1).2
    have hChildSumEq : (∑ q ∈ borderSet,
        optRev (inducedSubgraph G (subtreeVerts G r q))
          (restrictFinset (subtreeVerts G r q) P) (fun x => inst.toWeight x.1)
          (if q ∈ A then
            Commitment.singletonYes ⟨q, mem_subtreeVerts.mpr (isAncestor_refl G r q)⟩
           else
            Commitment.singletonNo ⟨q, mem_subtreeVerts.mpr (isAncestor_refl G r q)⟩)) =
        WithBot.some (((∑ q ∈ borderSet, childVal q : ℕ) : ℝ≥0∞)) := by
      rw [← withBot_sum_some]
      refine Finset.sum_congr rfl fun q hq => ?_
      dsimp only [childVal]
      by_cases hqA : q ∈ A
      · simp only [hqA, ↓reduceIte]; exact (hDP q hq).1
      · simp only [hqA, ↓reduceIte]; exact (hDP q hq).2
    -- Total sum ≤ `cap` because `optRev comp + ∑ childOpt ≤ optRev H C₀ ≤ cap`.
    have hTotLeCap : solveSoldLP inst ord compVerts soldList cap budget +
        ∑ q ∈ borderSet, childVal q ≤ cap := by
      have hleOpt : optRev (inducedSubgraph G comp) (restrictFinset comp P)
            (fun x => inst.toWeight x.1)
            (exactSoldCommitment (restrictFinset comp P)
              ((Finset.univ.filter fun x => (⟨x.1, d.comp_sub x.2⟩ : {v // v ∈ H}) ∈ C₀.yes) ∪
                restrictFinset comp A)) +
          ∑ q ∈ borderSet,
            optRev (inducedSubgraph G (subtreeVerts G r q))
              (restrictFinset (subtreeVerts G r q) P) (fun x => inst.toWeight x.1)
              (if q ∈ A then
                Commitment.singletonYes ⟨q, mem_subtreeVerts.mpr (isAncestor_refl G r q)⟩
               else
                Commitment.singletonNo ⟨q, mem_subtreeVerts.mpr (isAncestor_refl G r q)⟩) ≤
          WithBot.some ((cap : ℕ) : ℝ≥0∞) := by
        refine le_trans ?_ hCapH
        rw [hSplit]
        exact le_iSup₂_of_le A hAsub le_rfl
      rw [hCompLP, hChildSumEq] at hleOpt
      have hsumBot : WithBot.some ((solveSoldLP inst ord compVerts soldList cap budget : ℕ) :
            ℝ≥0∞) +
          WithBot.some (((∑ q ∈ borderSet, childVal q : ℕ) : ℝ≥0∞)) =
          WithBot.some (((solveSoldLP inst ord compVerts soldList cap budget +
            ∑ q ∈ borderSet, childVal q : ℕ) : ℝ≥0∞)) := by
        rw [Nat.cast_add]; rfl
      rw [hsumBot, WithBot.coe_le_coe] at hleOpt
      exact_mod_cast hleOpt
    -- Match `border.zipIdx.foldl` to `∑ q ∈ borderSet, childVal q`.
    have hZipMapSum : (border.zipIdx.map fun p =>
        if mask.testBit p.2 then (lookupVisDP dpMap p.1).1 else (lookupVisDP dpMap p.1).2).sum =
        ∑ q ∈ borderSet, childVal q := by
      have hsumFin : (border.zipIdx.map fun p =>
          if mask.testBit p.2 then (lookupVisDP dpMap p.1).1 else (lookupVisDP dpMap p.1).2).sum =
          ∑ i : Fin border.length,
            if mask.testBit i.val then (lookupVisDP dpMap border[i]).1
            else (lookupVisDP dpMap border[i]).2 := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp [List.getElem_zipIdx]
      rw [hsumFin]
      refine Finset.sum_bij (fun (i : Fin border.length) _ =>
          (⟨border[i], hBorMemVerts border[i] (List.getElem_mem i.isLt)⟩ :
            {x // x ∈ inst.graph.vertices}))
        (fun i _ => (hBorIff _).mp (List.getElem_mem i.isLt))
        (fun i₁ _ i₂ _ hEq =>
          Fin.ext ((List.Nodup.getElem_inj_iff hBorNd).mp (congrArg Subtype.val hEq)))
        (fun q hq => by
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hBorIff q).mpr hq)
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext hget⟩)
        (fun i _ => by
          dsimp only [childVal]
          let qi : {x // x ∈ inst.graph.vertices} :=
            ⟨border[i], hBorMemVerts border[i] (List.getElem_mem i.isLt)⟩
          have hqiB : qi ∈ borderSet := (hBorIff qi).mp (List.getElem_mem i.isLt)
          have hmemA : qi ∈ A ↔ mask.testBit i.val = true := by
            simp only [A, Finset.mem_filter, hqiB, true_and, mem_maskSelectList_iff]
            constructor
            · rintro ⟨j, hj, hget, hbit⟩
              have : j = i.val := (List.Nodup.getElem_inj_iff hBorNd).mp hget
              exact this ▸ hbit
            · intro hbit; exact ⟨i.val, i.isLt, rfl, hbit⟩
          change (if mask.testBit i.val = true then (lookupVisDP dpMap qi.1).1
            else (lookupVisDP dpMap qi.1).2) =
            if qi ∈ A then (lookupVisDP dpMap qi.1).1 else (lookupVisDP dpMap qi.1).2
          simp only [hmemA])
    have hChildFold : border.zipIdx.foldl
        (fun acc p => addCapNat cap acc
          (if mask.testBit p.2 then (lookupVisDP dpMap p.1).1 else (lookupVisDP dpMap p.1).2)) 0 =
        ∑ q ∈ borderSet, childVal q := by
      have hle : 0 + (border.zipIdx.map fun p =>
          if mask.testBit p.2 then (lookupVisDP dpMap p.1).1 else (lookupVisDP dpMap p.1).2).sum ≤
          cap := by rw [zero_add, hZipMapSum]; omega
      rw [foldl_addCapNat_eq_sum cap _ border.zipIdx 0 hle, zero_add, hZipMapSum]
    rw [evalVisBorderMask_eq_addCap]
    dsimp only
    rw [hChildFold, addCapNat_eq_of_le hTotLeCap, hCompLP, hChildSumEq, Nat.cast_add]
    rfl
  -- Combine over `List.range (2 ^ border.length)`.
  rw [hSplit, solveVisComponent_eq_foldl, hminB]
  obtain ⟨_, hge, hach⟩ := foldl_max_eq_sup
    (fun mask => evalVisBorderMask inst ord cap budget dpMap compVerts pinnedSold border mask)
    (List.range (2 ^ border.length)) 0
  apply le_antisymm
  · refine iSup₂_le fun A hA => ?_
    let mask := maskOfPred (fun i =>
      decide (∃ q ∈ A, q.1 = border.getD i 0)) border.length
    have hmaskLt : mask < 2 ^ border.length := maskOfPred_lt _ _
    have hAeq : borderSet.filter (fun q => q.1 ∈ maskSelectList border mask) = A := by
      ext q
      simp only [Finset.mem_filter, mem_maskSelectList_iff]
      constructor
      · rintro ⟨hqB, i, hi, hget, hbit⟩
        have htb := maskOfPred_testBit (fun i =>
          decide (∃ q ∈ A, q.1 = border.getD i 0)) border.length i hi
        rw [htb, decide_eq_true_eq] at hbit
        obtain ⟨q', hq'A, hq'Eq⟩ := hbit
        have hgetD : border.getD i 0 = border[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have : q' = q := Subtype.ext (hq'Eq.trans (hgetD.trans hget))
        exact this ▸ hq'A
      · intro hqA
        have hqB : q ∈ borderSet := hA hqA
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((hBorIff q).mpr hqB)
        refine ⟨hqB, i, hi, hget, ?_⟩
        rw [maskOfPred_testBit _ border.length i hi, decide_eq_true_eq]
        have hgetD : border.getD i 0 = border[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact ⟨q, hqA, hget.symm.trans hgetD.symm⟩
    have hev := hEvalMask mask
    dsimp only at hev
    rw [hAeq] at hev
    rw [← hev]
    have hle := hge mask (List.mem_range.mpr hmaskLt)
    exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hle)
  · rcases hach with hzero | ⟨mask, hmaskMem, hEq⟩
    · rw [hzero, Nat.cast_zero]
      have h0le : (WithBot.some (0 : ℝ≥0∞)) ≤
          WithBot.some ((evalVisBorderMask inst ord cap budget dpMap compVerts pinnedSold border 0 :
            ℕ) : ℝ≥0∞) :=
        WithBot.coe_le_coe.mpr zero_le
      refine h0le.trans ?_
      rw [hEvalMask 0]
      exact le_iSup₂_of_le (borderSet.filter fun q => q.1 ∈ maskSelectList border 0)
        (Finset.filter_subset _ _) le_rfl
    · rw [hEq, hEvalMask mask]
      exact le_iSup₂_of_le (borderSet.filter fun q => q.1 ∈ maskSelectList border mask)
        (Finset.filter_subset _ _) le_rfl

private lemma foldl_visDP_preserves (inst : StackelbergVCTreeInstance) (ord : List ℕ)
    (cap budget : ℕ) :
    ∀ (l : List ℕ) (dpMap : List (ℕ × (ℕ × ℕ))) (u : ℕ),
      u ∉ l →
      lookupVisDP (l.foldl (fun acc v =>
        if inst.priceable.contains v then
          (v, computeVisVertexDP inst ord cap budget acc v) :: acc
        else acc) dpMap) u = lookupVisDP dpMap u
  | [], _, _, _ => rfl
  | v :: rest, dpMap, u, hu => by
      have hvu : v ≠ u := fun h => hu (h ▸ List.mem_cons_self)
      have huRest : u ∉ rest := fun h => hu (List.mem_cons_of_mem _ h)
      rw [List.foldl_cons, foldl_visDP_preserves inst ord cap budget rest _ u huRest]
      by_cases hvP : inst.priceable.contains v = true
      · simp only [hvP, ↓reduceIte]; exact lookupVisDP_cons_ne hvu _ dpMap
      · simp only [hvP, Bool.false_eq_true, ↓reduceIte]

/-- **Bottom-up visibility DP invariant**: for every priceable vertex `u ∈ P`,
`lookupVisDP (visDPAllTables inst budget) u` stores `(optRev T_u {u}, optRev T_u {ū})`. -/
private lemma visDPAllTables_spec (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    {budget : ℕ} (hB : 2 ^ (treeVisibility inst * (treeVisibility inst + 1)) ≤ budget) :
    let G := inst.graph.induced
    let P := inst.toPriceable
    let r := bfsRoot inst.graph ht
    let dpMap := visDPAllTables inst budget
    ∀ u : {x // x ∈ inst.graph.vertices}, u ∈ P →
      optRev (inducedSubgraph G (subtreeVerts G r u)) (restrictFinset (subtreeVerts G r u) P)
          (fun v => inst.toWeight v.1)
          (Commitment.singletonYes ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩) =
        WithBot.some (((lookupVisDP dpMap u.1).1 : ℕ) : ℝ≥0∞) ∧
      optRev (inducedSubgraph G (subtreeVerts G r u)) (restrictFinset (subtreeVerts G r u) P)
          (fun v => inst.toWeight v.1)
          (Commitment.singletonNo ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩) =
        WithBot.some (((lookupVisDP dpMap u.1).2 : ℕ) : ℝ≥0∞) := by
  intro G P r dpMap
  set ord := bfsOrder inst.graph
  set cap := sumWeightsNat inst
  have hT : G.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have key : ∀ (rem : ℕ) (u : {x // x ∈ inst.graph.vertices}),
      ord.length - ord.idxOf u.1 ≤ rem → u ∈ P →
      optRev (inducedSubgraph G (subtreeVerts G r u)) (restrictFinset (subtreeVerts G r u) P)
          (fun v => inst.toWeight v.1)
          (Commitment.singletonYes ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩) =
        WithBot.some (((lookupVisDP dpMap u.1).1 : ℕ) : ℝ≥0∞) ∧
      optRev (inducedSubgraph G (subtreeVerts G r u)) (restrictFinset (subtreeVerts G r u) P)
          (fun v => inst.toWeight v.1)
          (Commitment.singletonNo ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩) =
        WithBot.some (((lookupVisDP dpMap u.1).2 : ℕ) : ℝ≥0∞) := by
    intro rem
    induction rem with
    | zero =>
      intro u hrem _
      have huOrd : u.1 ∈ ord := (mem_bfsOrder_of_isTreeBool ht u.1).mpr u.2
      have := List.idxOf_lt_length_of_mem huOrd
      omega
    | succ rem ih =>
      intro u hrem huP
      have huOrd : u.1 ∈ ord := (mem_bfsOrder_of_isTreeBool ht u.1).mpr u.2
      have huRev : u.1 ∈ ord.reverse := List.mem_reverse.mpr huOrd
      obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem huRev
      have hndRev : ord.reverse.Nodup := List.nodup_reverse.mpr (bfsOrder_nodup inst.graph)
      rw [hsplit, List.nodup_append, List.nodup_cons] at hndRev
      have huNotSuff : u.1 ∉ suff := hndRev.2.1.1
      set preMap := pref.foldl (fun acc v =>
        if inst.priceable.contains v then
          (v, computeVisVertexDP inst ord cap budget acc v) :: acc
        else acc) []
      have huPBool : inst.priceable.contains u.1 = true :=
        List.contains_iff_mem.mpr ((StackelbergVCTreeInstance.mem_toPriceable inst u).mp huP)
      have hfinU : lookupVisDP dpMap u.1 = computeVisVertexDP inst ord cap budget preMap u.1 := by
        dsimp only [dpMap]
        rw [visDPAllTables_eq_foldl]
        dsimp only
        rw [hsplit, List.foldl_append, List.foldl_cons,
          foldl_visDP_preserves inst ord cap budget suff _ u.1 huNotSuff]
        simp only [huPBool, ↓reduceIte, lookupVisDP_cons_eq]
        rfl
      have hPreOfGt : ∀ q : {x // x ∈ inst.graph.vertices},
          ord.idxOf u.1 < ord.idxOf q.1 →
          lookupVisDP preMap q.1 = lookupVisDP dpMap q.1 := by
        intro q hlt
        have hqOrd : q.1 ∈ ord := (mem_bfsOrder_of_isTreeBool ht q.1).mpr q.2
        have hqNotRest : q.1 ∉ u.1 :: suff := by
          intro hqIn
          have hposU : ord.reverse.idxOf u.1 = pref.length := by
            rw [hsplit, List.idxOf_append_of_notMem
              (fun h => hndRev.2.2 u.1 h u.1 List.mem_cons_self rfl), List.idxOf_cons_self,
              Nat.add_zero]
          have hposQ : pref.length ≤ ord.reverse.idxOf q.1 := by
            rw [hsplit, List.idxOf_append_of_notMem (fun h => hndRev.2.2 q.1 h q.1 hqIn rfl)]
            omega
          have hordNd : ord.Nodup := bfsOrder_nodup inst.graph
          have hrevIdx (x : ℕ) (hx : x ∈ ord) :
              ord.reverse.idxOf x + ord.idxOf x + 1 = ord.length := by
            have hxLt := List.idxOf_lt_length_of_mem hx
            have hlenR : ord.length - 1 - ord.idxOf x < ord.reverse.length := by
              rw [List.length_reverse]; omega
            have hget : ord.reverse[ord.length - 1 - ord.idxOf x]'hlenR = x := by
              rw [List.getElem_reverse]
              have heq : ord.length - 1 - (ord.length - 1 - ord.idxOf x) = ord.idxOf x := by omega
              simp only [heq]
              exact List.getElem_idxOf hxLt
            have hidx := List.Nodup.idxOf_getElem (List.nodup_reverse.mpr hordNd)
              (ord.length - 1 - ord.idxOf x) hlenR
            rw [hget] at hidx
            omega
          have h1 := hrevIdx u.1 huOrd
          have h2 := hrevIdx q.1 hqOrd
          omega
        dsimp only [dpMap]
        rw [visDPAllTables_eq_foldl]
        dsimp only
        rw [hsplit, List.foldl_append]
        exact (foldl_visDP_preserves inst ord cap budget (u.1 :: suff) preMap q.1 hqNotRest).symm
      set cs := childrenOf inst.graph ord u.1
      -- Exact branch match for every child `c` of `u` and both `buy = true / false`.
      have hBranchEq : ∀ (i : Fin cs.length) (buy : Bool),
          let c : {x // x ∈ inst.graph.vertices} :=
            ⟨cs[i], (mem_bfsOrder_of_isTreeBool ht cs[i]).mp
              (childrenOf_subset_ord inst.graph ord u.1 cs[i] (List.getElem_mem i.isLt))⟩
          optRev (inducedSubgraph G (insert u (subtreeVerts G r c)))
            (restrictFinset (insert u (subtreeVerts G r c)) P) (fun v => inst.toWeight v.1)
            (if buy then Commitment.singletonYes ⟨u, Finset.mem_insert_self u _⟩
             else Commitment.singletonNo ⟨u, Finset.mem_insert_self u _⟩) =
          WithBot.some ((solveVisComponent inst ord cap budget preMap
            (branchCompVerts inst ord u.1 c.1) (if buy then [u.1] else [])
            (branchBorderList inst u.1 c.1) : ℕ) : ℝ≥0∞) := by
        intro i buy c
        have hcMem : c.1 ∈ childrenOf inst.graph ord u.1 := List.getElem_mem i.isLt
        have ⟨hadj, hanc⟩ := (mem_childrenOf_iff_isChild ht).mp hcMem
        have hcNotP : c ∉ P := fun hcP => hInd huP hcP hadj.ne hadj
        let comp := canSeeFilter G P u (insert u (subtreeVerts G r c))
        let borderSet := (comp ∩ P).erase u
        have hd := branch_visCompSplitData inst ht hcMem
        have hcUp := branch_visComp_isUpwardClosed inst ht hInd huP hcMem
        have hCompEq := compVertsFinset_branchCompVerts inst ht hInd huP hcMem
        have hBorIff := mem_branchBorderList_iff inst ht hInd huP hcMem
        have hBorNd : (branchBorderList inst u.1 c.1).Nodup := by
          rw [branchBorderList_eq_filter]
          exact (nodup_visiblePriceableList inst c.1).filter _
        have hBorMemV : ∀ v ∈ branchBorderList inst u.1 c.1, v ∈ inst.graph.vertices := by
          intro v hv
          rw [branchBorderList_eq_filter] at hv
          have hvVis := (List.mem_filter.mp hv).1
          have hcNotP' : c.1 ∉ inst.priceable := fun h =>
            hcNotP ((StackelbergVCTreeInstance.mem_toPriceable inst c).mpr h)
          exact ((mem_visiblePriceableList_iff inst c.2 hcNotP' v).mp hvVis).1
        have hLenB := branchBorderList_len_le inst ht hInd huP hcMem
        have hDPBor : ∀ q ∈ borderSet,
            optRev (inducedSubgraph G (subtreeVerts G r q))
              (restrictFinset (subtreeVerts G r q) P) (fun v => inst.toWeight v.1)
              (Commitment.singletonYes ⟨q, mem_subtreeVerts.mpr (isAncestor_refl G r q)⟩) =
              WithBot.some (((lookupVisDP preMap q.1).1 : ℕ) : ℝ≥0∞) ∧
            optRev (inducedSubgraph G (subtreeVerts G r q))
              (restrictFinset (subtreeVerts G r q) P) (fun v => inst.toWeight v.1)
              (Commitment.singletonNo ⟨q, mem_subtreeVerts.mpr (isAncestor_refl G r q)⟩) =
              WithBot.some (((lookupVisDP preMap q.1).2 : ℕ) : ℝ≥0∞) := by
          intro q hq
          have ⟨hqu, hqInt⟩ := Finset.mem_erase.mp hq
          have ⟨hqComp, hqP⟩ := Finset.mem_inter.mp hqInt
          have hqAnc : IsAncestor G r u q := by
            rcases Finset.mem_insert.mp (mem_canSeeFilter.mp hqComp).1 with rfl | hsub
            · exact absurd rfl hqu
            · exact isAncestor_trans hT hanc (mem_subtreeVerts.mp hsub)
          have hltQ : ord.idxOf u.1 < ord.idxOf q.1 := idxOf_lt_of_isAncestor ht hqAnc hqu.symm
          rw [hPreOfGt q hltQ]
          exact ih q (by omega) hqP
        have huInComp : u ∈ comp :=
          mem_canSeeFilter.mpr ⟨Finset.mem_insert_self u _, canSee_refl _ _ _⟩
        have huNotBor : u ∉ borderSet := Finset.notMem_erase u _
        have hPinNd : (if buy then [u.1] else []).Nodup := by cases buy <;> simp
        have hDisjPB : ∀ v, v ∈ (if buy then [u.1] else []) →
            v ∉ branchBorderList inst u.1 c.1 := by
          intro v hv hvB
          cases buy
          · simp at hv
          · simp only [↓reduceIte, List.mem_singleton] at hv
            subst hv
            exact huNotBor ((hBorIff u).mp hvB)
        have hPinSub : ∀ v ∈ (if buy then [u.1] else []),
            v ∈ branchCompVerts inst ord u.1 c.1 ∧ v ∈ inst.priceable := by
          intro v hv
          cases buy
          · simp at hv
          · simp only [↓reduceIte, List.mem_singleton] at hv
            subst hv
            exact ⟨mem_compVertsFinset.mp (hCompEq.symm ▸ huInComp),
              (StackelbergVCTreeInstance.mem_toPriceable inst u).mp huP⟩
        have hLenLe : (if buy then [u.1] else []).length + (branchBorderList inst u.1 c.1).length ≤
            treeVisibility inst := by
          cases buy <;> simp <;> omega
        refine solveVisComponent_eq_optRev inst ht hInd hd hcUp hCompEq hPinNd hBorNd hDisjPB
          hPinSub hBorIff hBorMemV hLenLe hB _ ?_ ?_ ?_ ?_ preMap hDPBor
        · intro x hx
          cases buy
          · simp at hx
          · simp only [↓reduceIte, Commitment.singletonYes_yes, Finset.mem_singleton] at hx
            have hxEq : x.1 = u := congrArg Subtype.val hx
            rw [hxEq]; exact ⟨huInComp, huNotBor⟩
        · intro x hx
          cases buy
          · simp only [Bool.false_eq_true, ↓reduceIte, Commitment.singletonNo_no,
              Finset.mem_singleton] at hx
            have hxEq : x.1 = u := congrArg Subtype.val hx
            rw [hxEq]; exact ⟨huInComp, huP, huNotBor⟩
          · simp at hx
        · intro v hvComp hvP hvNotBor
          have hvu : v = u := by
            by_contra hne
            exact hvNotBor (Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr ⟨hvComp, hvP⟩⟩)
          subst hvu
          refine ⟨Finset.mem_insert_self v _, ?_⟩
          cases buy <;> simp
        · intro x
          cases buy
          · simp
          · simp [Subtype.ext_iff]
      -- Combine children sums for `buy = true`/`false` via `optRev_subtree_eq_sum_children`.
      have hComb (buy : Bool) :
          optRev (inducedSubgraph G (subtreeVerts G r u))
            (restrictFinset (subtreeVerts G r u) P) (fun v => inst.toWeight v.1)
            (if buy then Commitment.singletonYes ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩
             else Commitment.singletonNo ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩) =
          WithBot.some (((if buy then (computeVisVertexDP inst ord cap budget preMap u.1).1
            else (computeVisVertexDP inst ord cap budget preMap u.1).2 : ℕ) : ℝ≥0∞)) := by
        have hSubEq := optRev_subtree_eq_sum_children inst ht huP buy
        dsimp only at hSubEq
        let branchVal : ℕ → ℕ := fun c =>
          solveVisComponent inst ord cap budget preMap (branchCompVerts inst ord u.1 c)
            (if buy then [u.1] else []) (branchBorderList inst u.1 c)
        have hSumFin : (∑ i : Fin cs.length,
            let c : {x // x ∈ inst.graph.vertices} :=
              ⟨cs[i], (mem_bfsOrder_of_isTreeBool ht cs[i]).mp
                (childrenOf_subset_ord inst.graph ord u.1 cs[i] (List.getElem_mem i.isLt))⟩
            optRev (inducedSubgraph G (insert u (subtreeVerts G r c)))
              (restrictFinset (insert u (subtreeVerts G r c)) P) (fun v => inst.toWeight v.1)
              (if buy then Commitment.singletonYes ⟨u, Finset.mem_insert_self u _⟩
               else Commitment.singletonNo ⟨u, Finset.mem_insert_self u _⟩)) =
            WithBot.some (((∑ i : Fin cs.length, branchVal cs[i] : ℕ) : ℝ≥0∞)) := by
          rw [← withBot_sum_some]
          refine Finset.sum_congr rfl fun i _ => hBranchEq i buy
        rw [hSubEq, hSumFin]
        have hSumLeCap : ∑ i : Fin cs.length, branchVal cs[i] ≤ cap := by
          have hup := optRev_induced_le_sumWeightsNat inst hInd (subtreeVerts G r u)
            (if buy then Commitment.singletonYes ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩
             else Commitment.singletonNo ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩)
          rw [hSubEq, hSumFin, WithBot.coe_le_coe] at hup
          exact_mod_cast hup
        have hListSum : (cs.map branchVal).sum = ∑ i : Fin cs.length, branchVal cs[i] := by
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem (by simp)
          intro i h1 h2; simp
        have hFoldPair : ∀ (l : List ℕ) (a b : ℕ),
            (l.foldl (fun acc c =>
              (addCapNat cap acc.1 (solveVisComponent inst ord cap budget preMap
                (branchCompVerts inst ord u.1 c) [u.1] (branchBorderList inst u.1 c)),
               addCapNat cap acc.2 (solveVisComponent inst ord cap budget preMap
                (branchCompVerts inst ord u.1 c) [] (branchBorderList inst u.1 c)))) (a, b)).1 =
            l.foldl (fun acc c => addCapNat cap acc (solveVisComponent inst ord cap budget preMap
              (branchCompVerts inst ord u.1 c) [u.1] (branchBorderList inst u.1 c))) a ∧
            (l.foldl (fun acc c =>
              (addCapNat cap acc.1 (solveVisComponent inst ord cap budget preMap
                (branchCompVerts inst ord u.1 c) [u.1] (branchBorderList inst u.1 c)),
               addCapNat cap acc.2 (solveVisComponent inst ord cap budget preMap
                (branchCompVerts inst ord u.1 c) [] (branchBorderList inst u.1 c)))) (a, b)).2 =
            l.foldl (fun acc c => addCapNat cap acc (solveVisComponent inst ord cap budget preMap
              (branchCompVerts inst ord u.1 c) [] (branchBorderList inst u.1 c))) b := by
          intro l
          induction l with
          | nil => intro a b; exact ⟨rfl, rfl⟩
          | cons c rest ihL => intro a b; exact ihL _ _
        rw [computeVisVertexDP_eq_foldl, ← hListSum]
        cases buy
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(hFoldPair cs 0 0).2]
          have hfold := foldl_addCapNat_eq_sum cap branchVal cs 0
            (by rw [zero_add, hListSum]; exact hSumLeCap)
          simp only [zero_add, branchVal, Bool.false_eq_true, ↓reduceIte] at hfold ⊢
          rw [hfold]
        · simp only [↓reduceIte]
          rw [(hFoldPair cs 0 0).1]
          have hfold := foldl_addCapNat_eq_sum cap branchVal cs 0
            (by rw [zero_add, hListSum]; exact hSumLeCap)
          simp only [zero_add, branchVal, ↓reduceIte] at hfold ⊢
          rw [hfold]
      rw [hfinU]
      exact ⟨by simpa using hComb true, by simpa using hComb false⟩
  intro u huP
  exact key ord.length u (Nat.sub_le _ _) huP

/-- **Exactness of `visValList`**: on every independent-`P` tree `inst` with sufficient budget
`2 ^ (k * (k + 1)) ≤ budget` (where `k = treeVisibility inst`), `visValList inst budget` computes
the exact optimal Stackelberg revenue `optRev`. -/
theorem visValList_eq_optRev (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    {budget : ℕ} (hB : 2 ^ (treeVisibility inst * (treeVisibility inst + 1)) ≤ budget) :
    optRev inst.graph.induced inst.toPriceable inst.toWeight Commitment.empty =
      WithBot.some ((visValList inst budget : ℕ) : ℝ≥0∞) := by
  let G := inst.graph.induced
  let P := inst.toPriceable
  let r := bfsRoot inst.graph ht
  have hrHead : (bfsOrder inst.graph).headD 0 = r.1 := (bfsRoot_val_eq_headD inst.graph ht).symm
  have hDP := visDPAllTables_spec inst ht hInd hB
  by_cases hrP : r ∈ P
  · have hrP' : r.1 ∈ inst.priceable := (StackelbergVCTreeInstance.mem_toPriceable inst r).mp hrP
    have hVal := visValList_of_priceable budget (hrHead.symm ▸ hrP')
    dsimp only at hVal
    rw [hrHead] at hVal
    rw [hVal]
    have hSubUniv : subtreeVerts G r r = Finset.univ := by
      ext v; simp [mem_subtreeVerts, isAncestor_root]
    have hRootOpt (buy : Bool) :
        optRev G P inst.toWeight
          (if buy then Commitment.singletonYes r else Commitment.singletonNo r) =
        WithBot.some (((if buy then (lookupVisDP (visDPAllTables inst budget) r.1).1
          else (lookupVisDP (visDPAllTables inst budget) r.1).2 : ℕ) : ℝ≥0∞)) := by
      rw [← optRev_induced_univ_eq (G := G) P inst.toWeight]
      let e : {v // v ∈ (Finset.univ : Finset _)} ≃ {v // v ∈ subtreeVerts G r r} :=
        { toFun := fun x => ⟨x.1, hSubUniv.symm ▸ x.2⟩
          invFun := fun y => ⟨y.1, Finset.mem_univ y.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hIso : optRev (inducedSubgraph G Finset.univ) (restrictFinset Finset.univ P)
          (fun x => inst.toWeight x.1)
          ((if buy then Commitment.singletonYes r else Commitment.singletonNo r).restrictSub
            Finset.univ) =
          optRev (inducedSubgraph G (subtreeVerts G r r)) (restrictFinset (subtreeVerts G r r) P)
            (fun x => inst.toWeight x.1)
            (if buy then Commitment.singletonYes ⟨r, mem_subtreeVerts.mpr (isAncestor_refl G r r)⟩
             else Commitment.singletonNo ⟨r, mem_subtreeVerts.mpr (isAncestor_refl G r r)⟩) := by
        apply iso_optRev_eq e
        · intro _ _; rfl
        · intro _; simp [e, mem_restrictFinset]
        · intro _; rfl
        · intro x; cases buy <;> simp [e, Commitment.mem_restrictSub_yes, Subtype.ext_iff]
        · intro x; cases buy <;> simp [e, Commitment.mem_restrictSub_no, Subtype.ext_iff]
      rw [hIso]
      cases buy
      · simpa using (hDP r hrP).2
      · simpa using (hDP r hrP).1
    rw [optRev_root_eq_max G P inst.toWeight r]
    have hy := hRootOpt true
    have hn := hRootOpt false
    simp only [↓reduceIte, Bool.false_eq_true] at hy hn
    rw [hy, hn]
    rcases le_total (lookupVisDP (visDPAllTables inst budget) r.1).1
        (lookupVisDP (visDPAllTables inst budget) r.1).2 with hle | hle
    · rw [max_eq_right hle]
      exact max_eq_right (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hle))
    · rw [max_eq_left hle]
      exact max_eq_left (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hle))
  · have hrNotP' : r.1 ∉ inst.priceable := fun h =>
      hrP ((StackelbergVCTreeInstance.mem_toPriceable inst r).mpr h)
    have hVal := visValList_of_fixed budget (hrHead.symm ▸ hrNotP')
    dsimp only at hVal
    rw [hVal]
    rw [← optRev_induced_univ_eq (G := G) P inst.toWeight Commitment.empty]
    have hd := root_visCompSplitData inst ht hrP
    have hcUp := root_visComp_isUpwardClosed inst ht hrP
    have hCompEq := compVertsFinset_rootCompVerts inst ht hrP
    have hBorNd : (visiblePriceableList inst r.1).Nodup := nodup_visiblePriceableList inst r.1
    have hBorIff : ∀ q : {x // x ∈ inst.graph.vertices},
        q.1 ∈ visiblePriceableList inst r.1 ↔ q ∈ visiblePriceable G P r := fun q => by
      rw [mem_visiblePriceableList_iff inst r.2 hrNotP' q.1]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨q.2, h⟩⟩
    have hBorMemV : ∀ v ∈ visiblePriceableList inst r.1, v ∈ inst.graph.vertices := fun v hv =>
      ((mem_visiblePriceableList_iff inst r.2 hrNotP' v).mp hv).1
    have hLenLe : ([] : List ℕ).length + (visiblePriceableList inst r.1).length ≤
        treeVisibility inst := by
      simp only [List.length_nil, zero_add]
      rw [length_visiblePriceableList_eq inst r.2 hrNotP', treeVisibility_eq]
      exact card_visiblePriceable_le_visibilityNum G P hrP
    have hSolve := solveVisComponent_eq_optRev inst ht hInd hd hcUp hCompEq List.nodup_nil hBorNd
      (fun _ h => nomatch h) (fun _ h => nomatch h) hBorIff hBorMemV hLenLe hB
      (Commitment.empty.restrictSub Finset.univ)
      (fun _ h => by simp [Commitment.mem_restrictSub_yes] at h)
      (fun _ h => by simp [Commitment.mem_restrictSub_no] at h)
      (fun v hvComp hvP hvNotBor => absurd (mem_visiblePriceable.mpr
        ⟨hvP, (mem_canSeeFilter.mp hvComp).2⟩) hvNotBor)
      (fun _ => by simp [Commitment.mem_restrictSub_yes])
      (visDPAllTables inst budget) (fun q hq => hDP q (mem_visiblePriceable.mp hq).1)
    rw [rootCompVerts_eq_filter] at hSolve
    dsimp only at hSolve
    rw [hrHead] at hSolve ⊢
    exact hSolve

/-- Soundness and completeness of the unary-padded visibility decider `visDecidePadded` whenever
`2 ^ (treeVisibility inst * (treeVisibility inst + 1)) ≤ budget`. -/
theorem visDecidePadded_eq_true_iff (inst : StackelbergVCTreeInstance) {budget : ℕ}
    (hB : 2 ^ (treeVisibility inst * (treeVisibility inst + 1)) ≤ budget) :
    visDecidePadded (inst, budget) = true ↔ inst ∈ StackelbergVCTree := by
  rw [visDecidePadded_eq_ite]
  rw [mem_StackelbergVCTree_iff]
  by_cases htree : isTreeBool inst.graph = true
  · have hTreeProp : inst.graph.induced.IsTree := (isTreeBool_eq_true_iff inst.graph).mp htree
    simp only [htree, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hTreeProp, true_and]
    by_cases hadj : hasAdjPriceableBool inst = true
    · simp only [hadj, ↓reduceIte, true_iff]
      obtain ⟨u, v, huP, hvP, huv⟩ := (hasAdjPriceableBool_eq_true_iff inst).mp hadj
      rw [optRev_eq_top_of_adj_priceable huP hvP huv]
      exact WithBot.coe_le_coe.mpr le_top
    · have hadjF : hasAdjPriceableBool inst = false := Bool.eq_false_iff.mpr hadj
      simp only [hadjF, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hInd := isIndepSet_of_hasAdjPriceableBool_false hadjF
      rw [visValList_eq_optRev inst htree hInd hB, WithBot.coe_le_coe]
      exact ⟨fun h => Nat.cast_le.mpr h, fun h => Nat.cast_le.mp h⟩
  · have htreeF : isTreeBool inst.graph = false := Bool.eq_false_iff.mpr htree
    have hNotTree : ¬inst.graph.induced.IsTree := fun h =>
      htree ((isTreeBool_eq_true_iff inst.graph).mpr h)
    simp [htreeF, hNotTree]

end VisibilityDPExactness

section ComplexityTheorems

/-- **Theorem `FPTResult` (Section 1.2, lines 260–262 & Section 3.1, lines 838–850 of
`arXiv:2607.16078`)**: Stackelberg Vertex Cover on trees is fixed-parameter tractable when
parameterized by the visibility number `treeVisibility`. -/
theorem stackelbergVC_mem_FPT_visibility :
    StackelbergVCTree ∈ FPT encStackelbergVCTreeInstance treeVisibility := by
  have hVisBin : ComputableInPolyTime treeVisibilityBool encStackelbergVCTreeInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_treeVisibilityBool
  let expFn : StackelbergVCTreeInstance → ℕ :=
    fun inst => treeVisibilityBool inst * (treeVisibilityBool inst + 1)
  have hExpPT : ComputableInPolyTime expFn encStackelbergVCTreeInstance encNat :=
    ComputableInPolyTime.binary_mul.comp
      (hVisBin.prod
        (ComputableInPolyTime.binary_add' hVisBin (ComputableInPolyTime.const (1 : ℕ))))
  have hExpBound : ∀ inst, expFn inst ≤ treeVisibility inst * (treeVisibility inst + 1) := by
    intro inst
    dsimp only [expFn]
    rw [treeVisibilityBool_eq_treeVisibility inst]
  have hpad : ComputableInFPTTime (fun inst => (inst, 2 ^ expFn inst))
      encStackelbergVCTreeInstance (encPair encStackelbergVCTreeInstance encUnary) treeVisibility :=
    computableInFPTTime_pair_two_pow_unary_of_poly (G := fun k => k * (k + 1)) hExpPT hExpBound
  refine mem_FPT_of_polyTime_padded hpad computableInPolyTime_visDecidePadded fun inst => ?_
  have hB : 2 ^ (treeVisibility inst * (treeVisibility inst + 1)) ≤ 2 ^ expFn inst := by
    dsimp only [expFn]
    rw [treeVisibilityBool_eq_treeVisibility inst]
  exact (visDecidePadded_eq_true_iff inst hB).symm

/-- **Polynomial-time decidability on LCA trees (Section 1.2 & Section 3.1 of `arXiv:2607.16078`)**:
Stackelberg Vertex Cover on trees with visibility at most `2` (equivalently LCA trees by
`isLCATree_iff_visibilityNum_le_two`) belongs to `P`. -/
theorem stackelbergVC_lca_mem_P :
    StackelbergVCLCA ∈ P encStackelbergVCTreeInstance := by
  rw [Cslib.Complexity.mem_P]
  let decLCA : StackelbergVCTreeInstance → Bool :=
    fun inst => !decide (2 < treeVisibilityBool inst) && visDecidePadded (inst, 64)
  refine ⟨decLCA, ?_, ?_⟩
  · have hVisBin : ComputableInPolyTime treeVisibilityBool encStackelbergVCTreeInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_treeVisibilityBool
    have hLt : ComputableInPolyTime (fun inst => decide (2 < treeVisibilityBool inst))
        encStackelbergVCTreeInstance encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const (2 : ℕ)) hVisBin
    have hLe2 : ComputableInPolyTime (fun inst => !decide (2 < treeVisibilityBool inst))
        encStackelbergVCTreeInstance encBool :=
      (ComputableInPolyTime.ite' hLt (ComputableInPolyTime.const false)
        (ComputableInPolyTime.const true)).of_enc_eq fun inst => by
        cases decide (2 < treeVisibilityBool inst) <;> rfl
    have hPair : ComputableInPolyTime (fun inst : StackelbergVCTreeInstance => (inst, (64 : ℕ)))
        encStackelbergVCTreeInstance (encPair encStackelbergVCTreeInstance encUnary) :=
      (ComputableInPolyTime.id' (encIn := encStackelbergVCTreeInstance)).prod
        (ComputableInPolyTime.const (64 : ℕ))
    have hDec : ComputableInPolyTime (fun inst => visDecidePadded (inst, 64))
        encStackelbergVCTreeInstance encBool :=
      computableInPolyTime_visDecidePadded.comp hPair
    exact (ComputableInPolyTime.ite' hLe2 hDec (ComputableInPolyTime.const false)).of_enc_eq
      fun inst => by dsimp only [decLCA]; cases !decide (2 < treeVisibilityBool inst) <;> rfl
  · intro inst
    rw [mem_StackelbergVCLCA_iff]
    dsimp only [decLCA]
    rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      treeVisibilityBool_eq_treeVisibility inst]
    constructor
    · rintro ⟨hTree, hVis⟩
      have h64 : 2 ^ (treeVisibility inst * (treeVisibility inst + 1)) ≤ 64 := by
        have hexp : treeVisibility inst * (treeVisibility inst + 1) ≤ 6 := by nlinarith
        exact (Nat.pow_le_pow_right (by omega) hexp).trans (by norm_num)
      exact ⟨hVis, (visDecidePadded_eq_true_iff inst h64).mpr hTree⟩
    · rintro ⟨hVis, hDec⟩
      have h64 : 2 ^ (treeVisibility inst * (treeVisibility inst + 1)) ≤ 64 := by
        have hexp : treeVisibility inst * (treeVisibility inst + 1) ≤ 6 := by nlinarith
        exact (Nat.pow_le_pow_right (by omega) hexp).trans (by norm_num)
      exact ⟨(visDecidePadded_eq_true_iff inst h64).mp hDec, hVis⟩

end ComplexityTheorems

end Papers.arxiv_2607_16078
