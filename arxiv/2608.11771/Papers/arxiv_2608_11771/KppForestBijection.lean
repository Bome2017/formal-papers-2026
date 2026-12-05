module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_11771.KppConjecture2

/-!
# KPP Forest Bijection and Proofs of Conjectures 1 and 2 (`arXiv:2608.11771`, Sections 1 and 2)

Completes Section 2 and the Section 1 enumerative consequences of Zhicong Lin, Yongzhou Wen, and
Sherry H. F. Yan, *Bijective proofs of several conjectures on Jacobi permutations*
(`Jacobi-V0804.tex`, lines 265–268, 342–362, 473–475, and
629–1204): the unrestricted increasing-tree bijection `κ`, the Kuznetsov–Pak–Postnikov forest
bijection `μ : Z_n ≃ ET_n`, the compositions `ν = μ ∘ ω` and `δ = κ⁻¹ ∘ ν`, the refined
alternating-permutation enumeration, the Entringer recurrence, and the bijective proofs of
Conjectures 1 and 2 under standard Lean axioms.

## Main declarations

- `kappaEquivIncreasingTree`, `evenIncreasingTrees`, `mem_evenIncreasingTrees_iff`,
  `card_evenIncreasingTrees`, `evenIncreasingTreesN`.
- `IsKppForest`, `unusedLabels`, `admissibleLabels`, `kppPos`, `muStep`, `muForestAux`, `muForest`,
  `mu`, `muInvForestAux`, `muInvForest`, `muInv`, `muEquivEvenIncreasingTree`, `lem_mu`,
  `kppForwardExample_spec`.
- `nu`, `nuEquivEvenIncreasingTree`, `lem_comp`, `altPermsFirstSecond`, `eta`, `etaInv`,
  `etaEquiv`, `swapAdjVal`, `gamma`, `gammaEquiv`, `lem_Alt`, `entringer_recurrence`.
- `delta`, `deltaEquivJacobiPermsN`, `delta_stats`, `deltaRefinedEquiv`, `conjecture_2`,
  `jCpenLast_symm`, `eq_J_last_left`, `conjecture_1`, `card_jacobiPermsN_eq_eulerZigzag`.

## Source correspondence

`Jacobi-V0804.tex`:
- Unrestricted $\kappa : \mathfrak{S}_S \to \mathcal{T}_S$ and $\mathcal{ET}_S$ (lines 468,
  473–475): `kappaEquivIncreasingTree`, `evenIncreasingTrees`, `evenIncreasingTreesN`.
- Forest construction of $\mu : \mathcal{Z}_n \to \mathcal{ET}_n$, Figure 2
  (`fig:kpp-forward-process`, lines 629–1146), and Lemma `lem-mu` (`eq-mu`, lines 1152–1163):
  `IsKppForest`, `mu`, `muInv`, `muEquivEvenIncreasingTree`, `lem_mu`, `kppForwardExample_spec`.
- Lemma `lem-comp` (`eq-comp`, lines 1167–1172), Lemma `lem-Alt` (lines 1174–1191, with
  complementation $(n - 1) + 1 - \tau_j = n - \tau_j$ on $\mathfrak{S}_{n-1}$ matching first letter
  $n - k$), and Entringer recurrence (lines 265–268): `nu`, `lem_comp`, `etaEquiv`, `gammaEquiv`,
  `lem_Alt`, `entringer_recurrence`.
- Bijection $\delta = \kappa^{-1} \circ \nu$, Conjecture 2 (`con2`, lines 352–354, 1195–1203),
  joint symmetry of $(\mathsf{cpen}, \mathsf{last})$ (line 361), first equality of `eq-J-last`
  (line 343), and Conjecture 1 (`con1`, lines 348–349, 361): `deltaEquivJacobiPermsN`,
  `deltaRefinedEquiv`, `conjecture_2`, `jCpenLast_symm`, `eq_J_last_left`, `conjecture_1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11771

/-! ### 1. Unrestricted `κ` Bijection and Increasing Even Tree Finsets -/

section UnrestrictedKappaAndEvenTrees

/-- Unrestricted bijection `κ` between permutations of a finite set `S` of positive integers and
increasing trees on `S`. -/
def kappaEquivIncreasingTree (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) :
    { w : List ℕ // w ∈ permFinset S } ≃ { t : OrderedTree ℕ // IsIncreasingTree S t } where
  toFun w := ⟨kappa w.1, isIncreasingTree_kappa hS (mem_permFinset_iff.mp w.2)⟩
  invFun t :=
    let ht := (isIncreasingTree_def S t.1).mp t.2
    have h0S : 0 ∉ S := fun h ↦ Nat.lt_irrefl 0 (hS 0 h)
    have hp : IsPermOf S (kappaInv t.1) := by
      have h := isPermOf_kappaInv ht.1; rwa [ht.2.2.1, ht.2.2.2, Finset.erase_insert h0S] at h
    ⟨kappaInv t.1, mem_permFinset_iff.mpr hp⟩
  left_inv w := Subtype.ext <| kappaInv_kappa (mem_permFinset_iff.mp w.2).nodup
  right_inv t := Subtype.ext <| kappa_kappaInv hS t.2

@[simp] theorem kappaEquivIncreasingTree_apply_coe (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x)
    (w : { w : List ℕ // w ∈ permFinset S }) :
    (kappaEquivIncreasingTree S hS w).1 = kappa w.1 := by rw [kappaEquivIncreasingTree]; rfl

@[simp] theorem kappaEquivIncreasingTree_symm_apply_coe (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x)
    (t : { t : OrderedTree ℕ // IsIncreasingTree S t }) :
    ((kappaEquivIncreasingTree S hS).symm t).1 = kappaInv t.1 := by
  rw [kappaEquivIncreasingTree]; rfl

/-- The finset of increasing even trees on `S`, constructed as the image of `jacobiPerms S` under
`kappa`. -/
def evenIncreasingTrees (S : Finset ℕ) : Finset (OrderedTree ℕ) := (jacobiPerms S).image kappa

theorem evenIncreasingTrees_def (S : Finset ℕ) :
    evenIncreasingTrees S = (jacobiPerms S).image kappa := by rw [evenIncreasingTrees]

/-- For any finite set `S` of positive integers, `evenIncreasingTrees S` consists precisely of the
ordered trees satisfying `IsEvenIncreasingTree S`. -/
theorem mem_evenIncreasingTrees_iff {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) {t : OrderedTree ℕ} :
    t ∈ evenIncreasingTrees S ↔ IsEvenIncreasingTree S t := by
  rw [evenIncreasingTrees_def, Finset.mem_image]
  refine ⟨fun ⟨w, hw, hw_eq⟩ ↦ ?_, fun ht ↦ ?_⟩
  · have hm := mem_jacobiPerms_iff.mp hw
    exact hw_eq ▸ (isEvenIncreasingTree_kappa_iff hS hm.1).mpr hm.2
  · refine ⟨((kappaEquivEvenIncreasingTree S hS).symm ⟨t, ht⟩).1,
      ((kappaEquivEvenIncreasingTree S hS).symm ⟨t, ht⟩).2, ?_⟩
    have h := congrArg Subtype.val ((kappaEquivEvenIncreasingTree S hS).apply_symm_apply ⟨t, ht⟩)
    rwa [kappaEquivEvenIncreasingTree_apply_coe] at h

/-- For any finite set `S`, the cardinality of `evenIncreasingTrees S` equals that of
`jacobiPerms S`. -/
theorem card_evenIncreasingTrees (S : Finset ℕ) :
    (evenIncreasingTrees S).card = (jacobiPerms S).card := by
  rw [evenIncreasingTrees_def]; refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ h ↦ ?_
  rw [← kappaInv_kappa (mem_jacobiPerms_iff.mp hw₁).1.nodup,
    ← kappaInv_kappa (mem_jacobiPerms_iff.mp hw₂).1.nodup, h]

/-- The finset of increasing even trees on `{1, ..., n}`. -/
def evenIncreasingTreesN (n : ℕ) : Finset (OrderedTree ℕ) := evenIncreasingTrees (posRange n)

theorem evenIncreasingTreesN_def (n : ℕ) :
    evenIncreasingTreesN n = evenIncreasingTrees (posRange n) := by rw [evenIncreasingTreesN]

@[simp, grind =] theorem mem_evenIncreasingTreesN_iff {n : ℕ} {t : OrderedTree ℕ} :
    t ∈ evenIncreasingTreesN n ↔ IsEvenIncreasingTree (posRange n) t := by
  rw [evenIncreasingTreesN_def]
  exact mem_evenIncreasingTrees_iff fun _ hx ↦ (mem_posRange_iff.mp hx).1

end UnrestrictedKappaAndEvenTrees

/-! ### 2. KPP Forest Bijection `μ : Z_n ≃ ET_n` and `lem-mu` -/

section KppForestBijection

private abbrev forestLabels (F : List (OrderedTree ℕ)) : List ℕ :=
  (F.map OrderedTree.preOrderLabels).flatten

/-- Structural invariant characterizing an intermediate forest `F` after `r` steps of the
Kuznetsov–Pak–Postnikov insertion process on `{1, ..., n}`. -/
def IsKppForest (n r : ℕ) (F : List (OrderedTree ℕ)) : Prop :=
  (∀ t ∈ F, AllNodesEvenChildren t ∧ t.IsDistinctLabels ∧ t.IsAugmentedIncreasing) ∧
    (F.map OrderedTree.label).Pairwise (· < ·) ∧ (F.map OrderedTree.preOrderLabels).flatten.Nodup ∧
    (∀ x ∈ (F.map OrderedTree.preOrderLabels).flatten, x ∈ posRange n) ∧
    (F.map OrderedTree.nodeCount).sum = r

theorem isKppForest_def (n r : ℕ) (F : List (OrderedTree ℕ)) :
    IsKppForest n r F ↔
      (∀ t ∈ F, AllNodesEvenChildren t ∧ t.IsDistinctLabels ∧ t.IsAugmentedIncreasing) ∧
        (F.map OrderedTree.label).Pairwise (· < ·) ∧
        (F.map OrderedTree.preOrderLabels).flatten.Nodup ∧
        (∀ x ∈ (F.map OrderedTree.preOrderLabels).flatten, x ∈ posRange n) ∧
        (F.map OrderedTree.nodeCount).sum = r := by rw [IsKppForest]

/-- Increasing list of labels in `{1, ..., n}` not yet appearing in any tree of `F`. -/
@[expose] def unusedLabels (n : ℕ) (F : List (OrderedTree ℕ)) : List ℕ :=
  (List.range' 1 n).filter fun a ↦ decide (a ∉ (F.map OrderedTree.preOrderLabels).flatten)

theorem unusedLabels_def (n : ℕ) (F : List (OrderedTree ℕ)) :
    unusedLabels n F =
      (List.range' 1 n).filter fun a ↦ decide (a ∉ (F.map OrderedTree.preOrderLabels).flatten) :=
  rfl

/-- Increasing list of admissible unused labels `a` in `{1, ..., n}` for which `F` has an even
number of roots strictly greater than `a`. -/
@[expose] def admissibleLabels (n : ℕ) (F : List (OrderedTree ℕ)) : List ℕ :=
  (unusedLabels n F).filter fun a ↦ decide (Even (F.countP fun t ↦ decide (a < t.label)))

theorem admissibleLabels_def (n : ℕ) (F : List (OrderedTree ℕ)) :
    admissibleLabels n F =
      (unusedLabels n F).filter fun a ↦ decide (Even (F.countP fun t ↦ decide (a < t.label))) :=
  rfl

/-- One-based selection position `p_r` at stage `r` in the KPP construction: `z_r` when `r` is odd,
and `n - r + 2 - z_r` when `r` is even. -/
@[expose] def kppPos (n r zr : ℕ) : ℕ := if Odd r then zr else n - r + 2 - zr

theorem kppPos_def (n r zr : ℕ) : kppPos n r zr = if Odd r then zr else n - r + 2 - zr := rfl

/-- Single forward insertion step of the KPP forest construction at stage `r` with parameter `zr`.
Selects the `p_r`-th admissible label `i_r` and adopts all roots of `F` with label `> i_r` as its
ordered children. -/
@[expose] def muStep (n r zr : ℕ) (F : List (OrderedTree ℕ)) : List (OrderedTree ℕ) :=
  let ir := (admissibleLabels n F)[kppPos n r zr - 1]?.getD 0
  (F.filter fun t ↦ decide (t.label < ir)) ++ [.node ir (F.filter fun t ↦ decide (ir < t.label))]

theorem muStep_def (n r zr : ℕ) (F : List (OrderedTree ℕ)) :
    muStep n r zr F =
      let ir := (admissibleLabels n F)[kppPos n r zr - 1]?.getD 0
      (F.filter fun t ↦ decide (t.label < ir)) ++
        [.node ir (F.filter fun t ↦ decide (ir < t.label))] := rfl

/-- Auxiliary tail-recursive KPP forest iteration starting at stage `r` and forest `F`. -/
@[expose] def muForestAux (n r : ℕ) (F : List (OrderedTree ℕ)) : List ℕ → List (OrderedTree ℕ)
  | [] => F
  | zr :: zs => muForestAux n (r + 1) (muStep n r zr F) zs

/-- Forest `F_k` produced by inserting the entries of `z` sequentially starting from `F_0 = []`. -/
@[expose] def muForest (n : ℕ) (z : List ℕ) : List (OrderedTree ℕ) := muForestAux n 1 [] z

theorem muForest_def (n : ℕ) (z : List ℕ) : muForest n z = muForestAux n 1 [] z := rfl

/-- Kuznetsov–Pak–Postnikov map `μ : Z_n → ET_n`, adjoining root `0` above `muForest n z`. -/
@[expose] def mu (n : ℕ) (z : List ℕ) : OrderedTree ℕ := .node 0 (muForest n z)

theorem mu_def (n : ℕ) (z : List ℕ) : mu n z = .node 0 (muForest n z) := rfl

/-- Fuel-bounded structural recursion peeling the last root of a nonempty KPP forest `F`, restoring
its children to the root list, and recording the stage parameter `z_r`. -/
@[expose] def muInvForestAux (n : ℕ) : ℕ → List (OrderedTree ℕ) → List ℕ
  | 0, _ | _ + 1, [] => []
  | fuel + 1, t :: ts =>
    let F := t :: ts
    let lastTree := F.getLast (List.cons_ne_nil t ts)
    let Fprev := F.dropLast ++ lastTree.children
    let p := 1 + (admissibleLabels n Fprev).idxOf lastTree.label
    muInvForestAux n fuel Fprev ++ [kppPos n (F.map OrderedTree.nodeCount).sum p]

/-- Inverse KPP forest map recovering `z` from `F` using its total node count as fuel. -/
@[expose] def muInvForest (n : ℕ) (F : List (OrderedTree ℕ)) : List ℕ :=
  muInvForestAux n (F.map OrderedTree.nodeCount).sum F

/-- Explicit inverse `μ⁻¹ : ET_n → Z_n` of the KPP bijection. -/
@[expose] def muInv (n : ℕ) (t : OrderedTree ℕ) : List ℕ := muInvForest n t.children

theorem muInv_def (n : ℕ) (t : OrderedTree ℕ) : muInv n t = muInvForest n t.children := rfl

private theorem muInvForest_ne_nil (n : ℕ) {F : List (OrderedTree ℕ)} (hF : F ≠ []) :
    let lastTree := F.getLast hF
    let Fprev := F.dropLast ++ lastTree.children
    let p := 1 + (admissibleLabels n Fprev).idxOf lastTree.label
    muInvForest n F = muInvForest n Fprev ++ [kppPos n (F.map OrderedTree.nodeCount).sum p] := by
  cases F with
  | nil => exact absurd rfl hF
  | cons t ts =>
    let lt := (t :: ts).getLast (List.cons_ne_nil t ts)
    have h1 : ((t :: ts).map OrderedTree.nodeCount).sum =
        ((t :: ts).dropLast.map OrderedTree.nodeCount).sum + lt.nodeCount := by
      conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil t ts)]
      simp [lt]
    have h2 : lt.nodeCount = 1 + (lt.children.map OrderedTree.nodeCount).sum := by
      conv_lhs => rw [← OrderedTree.node_label_children lt, OrderedTree.nodeCount_node]
    have hsum : ((t :: ts).map OrderedTree.nodeCount).sum =
        (((t :: ts).dropLast ++ lt.children).map OrderedTree.nodeCount).sum + 1 := by
      simp only [List.map_append, List.sum_append]; omega
    dsimp only [muInvForest]; conv_lhs => rw [hsum, muInvForestAux]

private theorem muForestAux_append_singleton (n r : ℕ) (F : List (OrderedTree ℕ))
    (zs : List ℕ) (zr : ℕ) :
    muForestAux n r F (zs ++ [zr]) = muStep n (r + zs.length) zr (muForestAux n r F zs) := by
  induction zs generalizing r F with
  | nil => simp [muForestAux]
  | cons x xs ih =>
    simp only [List.cons_append, muForestAux, List.length_cons]
    rw [ih (r + 1) (muStep n r x F)]; congr 1; omega

private theorem muForest_append_singleton (n : ℕ) (zs : List ℕ) (zr : ℕ) :
    muForest n (zs ++ [zr]) = muStep n (zs.length + 1) zr (muForest n zs) := by
  rw [muForest_def, muForestAux_append_singleton, Nat.add_comm 1 zs.length, ← muForest_def]

private theorem pairwise_lt_range'_one (n : ℕ) : (List.range' 1 n).Pairwise (· < ·) := by
  suffices ∀ a m : ℕ, (List.range' a m).Pairwise (· < ·) from this 1 n
  intro a m; induction m generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.pairwise_cons]
    exact ⟨fun y hy ↦ by simp only [List.mem_range'] at hy; omega, ih (a + 1)⟩

private theorem length_filter_eq_countP {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = l.countP p
  | [] => rfl
  | a :: as => by by_cases h : p a <;> simp [h, length_filter_eq_countP p as]

private theorem length_forestLabels :
    ∀ F : List (OrderedTree ℕ), (forestLabels F).length = (F.map OrderedTree.nodeCount).sum
  | [] => rfl
  | t :: ts => by
    simp only [forestLabels, List.map_cons, List.flatten_cons, List.length_append,
      OrderedTree.length_preOrderLabels, List.sum_cons]
    exact congrArg (t.nodeCount + ·) (length_forestLabels ts)

private theorem isKppForest_nil (n : ℕ) : IsKppForest n 0 [] := by rw [isKppForest_def]; simp

private theorem eq_nil_of_isKppForest_zero {n : ℕ} {F : List (OrderedTree ℕ)}
    (hF : IsKppForest n 0 F) : F = [] := by
  rcases F with _ | ⟨t, ts⟩; · rfl
  have hsum := ((isKppForest_def n 0 (t :: ts)).mp hF).2.2.2.2
  simp only [List.map_cons, List.sum_cons] at hsum; have := t.one_le_nodeCount; omega

private theorem isKppForest_iff_isEvenIncreasingTree {n : ℕ} {F : List (OrderedTree ℕ)} :
    IsKppForest n n F ↔ IsEvenIncreasingTree (posRange n) (.node 0 F) := by
  rw [isKppForest_def, isEvenIncreasingTree_def, isIncreasingTree_def]
  simp only [OrderedTree.label_node, OrderedTree.children_node, true_and]
  constructor
  · rintro ⟨htrees, hsort, hnd, hsub, hsum⟩
    have h0 : 0 ∉ forestLabels F := fun hm ↦ by have := (mem_posRange_iff.mp (hsub 0 hm)).1; omega
    have hdist : (OrderedTree.node 0 F).IsDistinctLabels := by
      rw [OrderedTree.isDistinctLabels_def, OrderedTree.preOrderLabels_node]
      exact List.nodup_cons.mpr ⟨h0, hnd⟩
    have haug : (OrderedTree.node 0 F).IsAugmentedIncreasing := by
      rw [OrderedTree.isAugmentedIncreasing_iff]
      refine ⟨(OrderedTree.isHeapOrdered_node_iff 0 F).mpr fun c hc ↦ ?_,
        (OrderedTree.isChildSorted_node_iff 0 F).mpr
          ⟨hsort, fun c hc ↦ ((OrderedTree.isAugmentedIncreasing_iff c).mp (htrees c hc).2.2).2⟩⟩
      have hcm : c.label ∈ forestLabels F :=
        List.mem_flatten.mpr ⟨c.preOrderLabels, List.mem_map_of_mem hc, c.label_mem_preOrderLabels⟩
      exact ⟨(mem_posRange_iff.mp (hsub c.label hcm)).1,
        ((OrderedTree.isAugmentedIncreasing_iff c).mp (htrees c hc).2.2).1⟩
    have hset : (forestLabels F).toFinset = posRange n := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ hsub x (List.mem_toFinset.mp hx)) ?_
      rw [List.toFinset_card_of_nodup hnd, length_forestLabels, hsum, card_posRange]
    refine ⟨⟨hdist, haug, ?_⟩, fun c hc ↦ (htrees c hc).1⟩
    ext x; simp [OrderedTree.mem_vertexFinset_iff, ← hset, forestLabels]
  · rintro ⟨⟨hdist, haug, hv⟩, heven⟩
    rw [OrderedTree.isDistinctLabels_def, OrderedTree.preOrderLabels_node, List.nodup_cons] at hdist
    rw [OrderedTree.isAugmentedIncreasing_iff] at haug
    have hheap := (OrderedTree.isHeapOrdered_node_iff 0 F).mp haug.1
    have hsort := (OrderedTree.isChildSorted_node_iff 0 F).mp haug.2
    have hsub : ∀ x ∈ forestLabels F, x ∈ posRange n := fun x hx ↦ by
      have hx' : x ∈ (OrderedTree.node 0 F).vertexFinset := by
        rw [OrderedTree.mem_vertexFinset_iff, OrderedTree.preOrderLabels_node]
        exact List.mem_cons_of_mem 0 hx
      rw [hv, Finset.mem_insert] at hx'; exact hx'.resolve_left fun h0 ↦ hdist.1 (h0 ▸ hx)
    have hset : (forestLabels F).toFinset = posRange n := by
      ext x; refine ⟨fun hx ↦ hsub x (List.mem_toFinset.mp hx), fun hx ↦ ?_⟩
      have hx' : x ∈ (OrderedTree.node 0 F).vertexFinset := hv ▸ Finset.mem_insert_of_mem hx
      rw [OrderedTree.mem_vertexFinset_iff, OrderedTree.preOrderLabels_node, List.mem_cons] at hx'
      exact List.mem_toFinset.mpr (hx'.resolve_left (by have := (mem_posRange_iff.mp hx).1; omega))
    have hsum : (F.map OrderedTree.nodeCount).sum = n := by
      rw [← length_forestLabels, ← List.toFinset_card_of_nodup hdist.2, hset, card_posRange]
    exact ⟨fun c hc ↦ ⟨heven c hc, (List.nodup_flatten.mp hdist.2).1 _ (List.mem_map_of_mem hc),
      (OrderedTree.isAugmentedIncreasing_iff c).mpr ⟨(hheap c hc).2, hsort.2 c hc⟩⟩,
      hsort.1, hdist.2, hsub, hsum⟩

private theorem mem_unusedLabels_iff {n a : ℕ} {F : List (OrderedTree ℕ)} :
    a ∈ unusedLabels n F ↔ a ∈ posRange n ∧ a ∉ forestLabels F := by
  simp only [unusedLabels_def, List.mem_filter, List.mem_range'_1, mem_posRange_iff,
    decide_eq_true_eq, forestLabels]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.1, by omega⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.1, by omega⟩, h2⟩⟩

private theorem pairwise_unusedLabels (n : ℕ) (F : List (OrderedTree ℕ)) :
    (unusedLabels n F).Pairwise (· < ·) := (pairwise_lt_range'_one n).sublist List.filter_sublist

private theorem pairwise_admissibleLabels (n : ℕ) (F : List (OrderedTree ℕ)) :
    (admissibleLabels n F).Pairwise (· < ·) :=
  (pairwise_unusedLabels n F).sublist List.filter_sublist

private theorem length_unusedLabels {n r : ℕ} {F : List (OrderedTree ℕ)} (hF : IsKppForest n r F) :
    (unusedLabels n F).length = n - r := by
  have hF' := (isKppForest_def n r F).mp hF
  rw [← List.toFinset_card_of_nodup (pairwise_unusedLabels n F).nodup]
  have hset : (unusedLabels n F).toFinset = posRange n \ (forestLabels F).toFinset := by
    ext x; simp [mem_unusedLabels_iff]
  rw [hset, Finset.card_sdiff_of_subset (fun x hx ↦ hF'.2.2.2.1 x (List.mem_toFinset.mp hx)),
    card_posRange, List.toFinset_card_of_nodup hF'.2.2.1, length_forestLabels, hF'.2.2.2.2]

private theorem admissibleLabels_nil (n : ℕ) : admissibleLabels n [] = List.range' 1 n := by
  simp [admissibleLabels_def, unusedLabels_def]

private theorem eq_filter_lt_append_filter_gt {F : List (OrderedTree ℕ)} {x : ℕ}
    (hsort : (F.map OrderedTree.label).Pairwise (· < ·)) (hne : ∀ t ∈ F, t.label ≠ x) :
    F = (F.filter fun t ↦ decide (t.label < x)) ++ (F.filter fun t ↦ decide (x < t.label)) := by
  induction F with
  | nil => rfl
  | cons t ts ih =>
    have hpw := List.pairwise_cons.mp hsort
    rcases lt_or_gt_of_ne (hne t List.mem_cons_self) with hlt | hgt
    · simp only [List.filter_cons, decide_eq_true hlt, decide_eq_false (Nat.not_lt.mpr hlt.le),
        ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact congrArg (t :: ·) (ih hpw.2 fun s hs ↦ hne s (List.mem_cons_of_mem t hs))
    · have hts_gt : ∀ s ∈ ts, x < s.label := fun s hs ↦
        hgt.trans (hpw.1 s.label (List.mem_map_of_mem hs))
      have hfl : (ts.filter fun s ↦ decide (s.label < x)) = [] :=
        List.filter_eq_nil_iff.mpr fun s hs ↦ by simp [Nat.not_lt.mpr (hts_gt s hs).le]
      have hfr : (ts.filter fun s ↦ decide (x < s.label)) = ts :=
        List.filter_eq_self.mpr fun s hs ↦ decide_eq_true (hts_gt s hs)
      simp [hgt, Nat.not_lt.mpr hgt.le, hfl, hfr]

private theorem idxOf_getElem_of_nodup' {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  induction i generalizing l with
  | zero => cases l <;> simp_all
  | succ j ih =>
    rcases l with _ | ⟨a, as⟩; · simp at hi
    have hj : j < as.length := by simpa using hi
    have hne : a ≠ as[j] := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem hj)
    rw [List.getElem_cons_succ, List.idxOf_cons_ne _ hne, ih (List.nodup_cons.mp hnd).2 hj]

private theorem countP_lt_getElem_of_pairwise {u : List ℕ} (hu : u.Pairwise (· < ·))
    (i : ℕ) (hi : i < u.length) : u.countP (fun y ↦ decide (y < u[i])) = i := by
  induction i generalizing u with
  | zero =>
    rcases u with _ | ⟨a, as⟩; · simp at hi
    have hpw := List.pairwise_cons.mp hu
    have h0 : as.countP (fun y ↦ decide (y < a)) = 0 :=
      List.countP_eq_zero.mpr fun y hy ↦ by simp [Nat.not_lt.mpr (hpw.1 y hy).le]
    simp [h0]
  | succ j ih =>
    rcases u with _ | ⟨a, as⟩; · simp at hi
    have hpw := List.pairwise_cons.mp hu
    have hj : j < as.length := by simpa using hi
    rw [List.getElem_cons_succ, List.countP_cons, decide_eq_true (hpw.1 _ (List.getElem_mem hj))]
    simp [ih hpw.2 hj]

private theorem kppPos_involutive {n r x : ℕ} (hr : r ≤ n) (hx : x ≤ n + 1 - r) :
    kppPos n r (kppPos n r x) = x := by rw [kppPos_def, kppPos_def]; split_ifs <;> omega

private theorem muStep_props {n r zr : ℕ} {F : List (OrderedTree ℕ)}
    (hr1 : 1 ≤ r) (hrn : r ≤ n) (hzr : zr ≤ n + 1 - r) (hF : IsKppForest n (r - 1) F)
    (hp1 : 1 ≤ kppPos n r zr) (hp2 : kppPos n r zr ≤ (admissibleLabels n F).length) :
    let F' := muStep n r zr F
    IsKppForest n r F' ∧ (admissibleLabels n F').length = n + 1 - r - kppPos n r zr ∧
      ∃ hF' : F' ≠ [], F'.dropLast ++ (F'.getLast hF').children = F ∧
        1 + (admissibleLabels n F).idxOf (F'.getLast hF').label = kppPos n r zr ∧
        kppPos n r (kppPos n r zr) = zr := by
  have hFd := (isKppForest_def n (r - 1) F).mp hF
  have hplt : kppPos n r zr - 1 < (admissibleLabels n F).length := by omega
  let ir := (admissibleLabels n F)[kppPos n r zr - 1]'hplt
  have hir_get : (admissibleLabels n F)[kppPos n r zr - 1]?.getD 0 = ir := by
    rw [List.getElem?_eq_getElem hplt, Option.getD_some]
  have hir_C : ir ∈ admissibleLabels n F := List.getElem_mem hplt
  have hir_adm : ir ∈ unusedLabels n F ∧ Even (F.countP fun t ↦ decide (ir < t.label)) := by
    simpa only [admissibleLabels_def, List.mem_filter, decide_eq_true_eq] using hir_C
  have hir_un := mem_unusedLabels_iff.mp hir_adm.1
  have hne_ir : ∀ t ∈ F, t.label ≠ ir := fun t ht heq ↦ hir_un.2 <|
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ht, heq ▸ t.label_mem_preOrderLabels⟩
  let left := F.filter fun t ↦ decide (t.label < ir)
  let right := F.filter fun t ↦ decide (ir < t.label)
  have hF_split : F = left ++ right := eq_filter_lt_append_filter_gt hFd.2.1 hne_ir
  have heven_right : Even right.length := by rw [length_filter_eq_countP]; exact hir_adm.2
  let F' := left ++ [OrderedTree.node ir right]
  have hmu : muStep n r zr F = F' := by rw [muStep_def]; simp only [hir_get, left, right, F']
  have hperm_flat : (forestLabels F').Perm (ir :: forestLabels F) := by
    have hf1 : forestLabels F' = forestLabels left ++ (ir :: forestLabels right) := by
      simp [F', forestLabels, OrderedTree.preOrderLabels_node]
    have hf2 : forestLabels F = forestLabels left ++ forestLabels right := by
      conv_lhs => rw [hF_split]; simp [forestLabels]
    rw [hf1, hf2]; exact List.perm_middle
  have hnd_F' : (forestLabels F').Nodup :=
    hperm_flat.nodup_iff.mpr (List.nodup_cons.mpr ⟨hir_un.2, hFd.2.2.1⟩)
  have hsub_F' : ∀ x ∈ forestLabels F', x ∈ posRange n := fun x hx ↦
    (List.mem_cons.mp (hperm_flat.mem_iff.mp hx)).elim (fun e ↦ e ▸ hir_un.1) (hFd.2.2.2.1 x)
  have hF'_kpp : IsKppForest n r F' := by
    rw [isKppForest_def]; refine ⟨?_, ?_, hnd_F', hsub_F', ?_⟩
    · intro t ht; rcases List.mem_append.mp ht with htl | hts
      · exact hFd.1 t (List.mem_of_mem_filter htl)
      · rw [List.mem_singleton.mp hts]
        refine ⟨(allNodesEvenChildren_def ir right).mpr
          ⟨heven_right, fun c hc ↦ (hFd.1 c (List.mem_of_mem_filter hc)).1⟩,
          (List.nodup_flatten.mp hnd_F').1 _ (List.mem_map_of_mem (by simp [F'])), ?_⟩
        rw [OrderedTree.isAugmentedIncreasing_iff]
        exact ⟨(OrderedTree.isHeapOrdered_node_iff ir right).mpr fun c hc ↦
          ⟨of_decide_eq_true (List.mem_filter.mp hc).2,
            ((OrderedTree.isAugmentedIncreasing_iff c).mp
              (hFd.1 c (List.mem_of_mem_filter hc)).2.2).1⟩,
          (OrderedTree.isChildSorted_node_iff ir right).mpr
            ⟨hFd.2.1.sublist (List.filter_sublist.map OrderedTree.label), fun c hc ↦
              ((OrderedTree.isAugmentedIncreasing_iff c).mp
                (hFd.1 c (List.mem_of_mem_filter hc)).2.2).2⟩⟩
    · rw [List.map_append, List.map_singleton, OrderedTree.label_node, List.pairwise_append]
      refine ⟨hFd.2.1.sublist (List.filter_sublist.map OrderedTree.label),
        List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
      rw [List.mem_singleton.mp hb]; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      exact of_decide_eq_true (List.mem_filter.mp ht).2
    · have hsum_F := hFd.2.2.2.2; conv_lhs at hsum_F => rw [hF_split]
      simp only [List.map_append, List.sum_append] at hsum_F
      simp only [F', List.map_append, List.map_singleton, OrderedTree.nodeCount_node,
        List.sum_append, List.sum_singleton]; omega
  have hadm_len : (admissibleLabels n F').length = n + 1 - r - kppPos n r zr := by
    have hnd_C' := (pairwise_admissibleLabels n F').nodup
    have hnd_U' := (pairwise_unusedLabels n F').nodup
    have hsub_CU' : (admissibleLabels n F').toFinset ⊆ (unusedLabels n F').toFinset :=
      fun x hx ↦ List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hx))
    have hsdiff : (unusedLabels n F').toFinset \ (admissibleLabels n F').toFinset =
        ((admissibleLabels n F).filter fun a ↦ decide (a < ir)).toFinset := by
      ext a
      have hun_iff : a ∈ unusedLabels n F' ↔ a ∈ unusedLabels n F ∧ a ≠ ir := by
        simp only [mem_unusedLabels_iff, hperm_flat.mem_iff, List.mem_cons, not_or]; tauto
      have hflip : ∀ hlt : a < ir, Even (F'.countP fun t ↦ decide (a < t.label)) ↔
          ¬ Even (F.countP fun t ↦ decide (a < t.label)) := fun hlt ↦ by
        have hcntF : F.countP (fun t ↦ decide (a < t.label)) =
            left.countP (fun t ↦ decide (a < t.label)) + right.length := by
          conv_lhs => rw [hF_split]
          rw [List.countP_append]; congr 1; rw [List.countP_eq_length]
          exact fun t ht ↦ decide_eq_true (hlt.trans (of_decide_eq_true (List.mem_filter.mp ht).2))
        have hcntF' : F'.countP (fun t ↦ decide (a < t.label)) =
            left.countP (fun t ↦ decide (a < t.label)) + 1 := by simp [F', List.countP_append, hlt]
        rw [hcntF', hcntF, Nat.even_add_one, Nat.even_add]
        exact ⟨fun hn hev ↦ hn (hev.mpr heven_right), fun hne hl ↦ hne (by simp [hl, heven_right])⟩
      simp only [Finset.mem_sdiff, List.mem_toFinset, admissibleLabels_def, List.mem_filter,
        decide_eq_true_eq, hun_iff, not_and]
      refine ⟨fun ⟨⟨haU, hne⟩, hnot⟩ ↦ ?_, fun ⟨⟨haU, hevF⟩, hlt⟩ ↦
        ⟨⟨haU, ne_of_lt hlt⟩, fun _ h ↦ (hflip hlt).mp h hevF⟩⟩
      have hnot' := hnot ⟨haU, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨⟨haU, Classical.not_not.mp ((hflip hlt).not.mp hnot')⟩, hlt⟩
      · exfalso; apply hnot'
        have h0 : F'.countP (fun t ↦ decide (a < t.label)) = 0 :=
          List.countP_eq_zero.mpr fun t ht ↦ by
            rcases List.mem_append.mp ht with htl | hts
            · simp [Nat.not_lt.mpr ((of_decide_eq_true (List.mem_filter.mp htl).2).trans hgt).le]
            · rw [List.mem_singleton.mp hts]; simp [Nat.not_lt.mpr hgt.le]
        simp [h0]
    have hcard_lt : ((admissibleLabels n F).filter fun a ↦ decide (a < ir)).toFinset.card =
        kppPos n r zr - 1 := by
      rw [List.toFinset_card_of_nodup ((pairwise_admissibleLabels n F).nodup.filter _),
        length_filter_eq_countP,
        countP_lt_getElem_of_pairwise (pairwise_admissibleLabels n F) _ hplt]
    have hU'_len : (unusedLabels n F').toFinset.card = n - r := by
      rw [List.toFinset_card_of_nodup hnd_U', length_unusedLabels hF'_kpp]
    have hp_ub : kppPos n r zr ≤ n + 1 - r := by
      have hle := List.Sublist.length_le (l₁ := admissibleLabels n F) List.filter_sublist
      rw [length_unusedLabels hF] at hle; omega
    have hC'_le : (admissibleLabels n F').length ≤ n - r := by
      have hle := List.Sublist.length_le (l₁ := admissibleLabels n F') List.filter_sublist
      rwa [length_unusedLabels hF'_kpp] at hle
    have hcard_eq := Finset.card_sdiff_of_subset hsub_CU'
    rw [hsdiff, hcard_lt, hU'_len, List.toFinset_card_of_nodup hnd_C'] at hcard_eq; omega
  rw [hmu]; refine ⟨hF'_kpp, hadm_len, by simp [F'], ?_, ?_, kppPos_involutive hrn hzr⟩
  · simp only [F', List.dropLast_concat, List.getLast_concat, OrderedTree.children_node]
    exact hF_split.symm
  · simp only [F', List.getLast_concat, OrderedTree.label_node]
    rw [idxOf_getElem_of_nodup' (pairwise_admissibleLabels n F).nodup _ hplt]; omega

private def IsZSeqPrefix (n : ℕ) (z : List ℕ) : Prop :=
  z.length ≤ n ∧ (∀ i : ℕ, (hi : i < z.length) → 1 ≤ z[i] ∧ z[i] ≤ n + 1 - (i + 1)) ∧
    ∀ i : ℕ, (hi : i + 1 < z.length) → if Even i then z[i] ≤ z[i + 1] else z[i + 1] < z[i]

private theorem isZSeq_iff_prefix {n : ℕ} {z : List ℕ} :
    IsZSeq n z ↔ z.length = n ∧ IsZSeqPrefix n z := by
  rw [isZSeq_def, IsZSeqPrefix]
  exact ⟨fun ⟨hl, hb, ha⟩ ↦ ⟨hl, by omega, fun i hi ↦ hb ⟨i, hl ▸ hi⟩, fun i hi ↦ ha i (hl ▸ hi)⟩,
    fun ⟨hl, _, hb, ha⟩ ↦ ⟨hl, fun i ↦ hb i.val (hl ▸ i.isLt), fun i hi ↦ ha i (hl ▸ hi)⟩⟩
private theorem isZSeqPrefix_take {n : ℕ} {z : List ℕ} (hz : IsZSeqPrefix n z) (k : ℕ) :
    IsZSeqPrefix n (z.take k) :=
  ⟨by have := hz.1; simp; omega,
    fun i hi ↦ by simpa [List.getElem_take] using hz.2.1 i (by simp at hi; omega),
    fun i hi ↦ by simpa [List.getElem_take] using hz.2.2 i (by simp at hi; omega)⟩
private theorem kpp_step_bound_iff {n s a b : ℕ} (hs1 : 1 ≤ s) (hsn : s + 1 ≤ n)
    (ha : 1 ≤ a ∧ a ≤ n + 1 - s) (hb : 1 ≤ b ∧ b ≤ n - s) :
    (if Even (s - 1) then a ≤ b else b < a) ↔
      (1 ≤ kppPos n (s + 1) b ∧ kppPos n (s + 1) b ≤ n + 1 - s - kppPos n s a) := by
  rw [kppPos_def, kppPos_def]; by_cases hev : Even (s - 1)
  · have hodd_s : Odd s := by rw [show s = (s - 1) + 1 by omega]; exact hev.add_one
    simp only [hev, hodd_s, Nat.not_odd_iff_even.mpr hodd_s.add_one, ↓reduceIte]; omega
  · have hnodd_s : ¬ Odd s := fun ho ↦ hev (by obtain ⟨m, hm⟩ := ho; exact ⟨m, by omega⟩)
    simp only [hev, hnodd_s, (Nat.not_odd_iff_even.mp hnodd_s).add_one, ↓reduceIte]; omega

private theorem zSeqPrefix_append_singleton_iff {n : ℕ} {zs : List ℕ} {zr : ℕ}
    (hzs : IsZSeqPrefix n zs) (hlen : zs.length + 1 ≤ n) :
    IsZSeqPrefix n (zs ++ [zr]) ↔ (1 ≤ zr ∧ zr ≤ n + 1 - (zs.length + 1)) ∧
      let bound := if h : zs = [] then n else n + 1 - zs.length - kppPos n zs.length (zs.getLast h)
      1 ≤ kppPos n (zs.length + 1) zr ∧ kppPos n (zs.length + 1) zr ≤ bound := by
  refine ⟨fun hz ↦ ?_, fun ⟨hzr_b, hp1, hp2⟩ ↦ ⟨by simp [hlen], fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have hzr_b : 1 ≤ zr ∧ zr ≤ n + 1 - (zs.length + 1) := by simpa using hz.2.1 zs.length (by simp)
    refine ⟨hzr_b, ?_⟩; by_cases hnil : zs = []
    · subst hnil; have ho1 : Odd 1 := by decide
      simp only [↓reduceDIte, List.length_nil, Nat.zero_add, kppPos_def, ho1, ↓reduceIte]
      exact ⟨hzr_b.1, by omega⟩
    · simp only [hnil, ↓reduceDIte, List.getLast_eq_getElem]
      have hs1 : 1 ≤ zs.length := List.length_pos_of_ne_nil hnil
      have halt := hz.2.2 (zs.length - 1) (by simp; omega)
      rw [List.getElem_append_left (by omega), show (zs ++ [zr])[zs.length - 1 + 1]'(by simp; omega)
        = zr by simp [show zs.length - 1 + 1 = zs.length by omega]] at halt
      have hprev_b := hzs.2.1 (zs.length - 1) (by omega)
      exact (kpp_step_bound_iff hs1 hlen ⟨hprev_b.1, by omega⟩ ⟨hzr_b.1, by omega⟩).mp halt
  · simp only [List.length_append, List.length_singleton] at hi; by_cases his : i < zs.length
    · simpa [List.getElem_append_left his] using hzs.2.1 i his
    · obtain rfl : i = zs.length := by omega
      simpa using hzr_b
  · by_cases his : i + 1 < zs.length
    · simpa [List.getElem_append_left (by omega : i < zs.length),
        List.getElem_append_left his] using hzs.2.2 i his
    · have hieq : i + 1 = zs.length := by simp at hi; omega
      have hnil : zs ≠ [] := List.ne_nil_of_length_pos (by omega)
      simp only [hnil, ↓reduceDIte, List.getLast_eq_getElem] at hp2
      rw [List.getElem_append_left (by omega : i < zs.length),
        show (zs ++ [zr])[i + 1]'hi = zr by simp [hieq]]
      have hprev_b := hzs.2.1 (zs.length - 1) (by omega)
      have hiff := kpp_step_bound_iff (s := zs.length) (a := zs[zs.length - 1]'(by omega))
        (b := zr) (by omega) hlen ⟨hprev_b.1, by omega⟩ ⟨hzr_b.1, by omega⟩
      simpa only [show zs.length - 1 = i by omega] using hiff.mpr ⟨hp1, hp2⟩

private theorem muForest_invariant {n : ℕ} {z : List ℕ} (hz : IsZSeqPrefix n z) :
    IsKppForest n z.length (muForest n z) ∧ muInvForest n (muForest n z) = z ∧
      (admissibleLabels n (muForest n z)).length =
        if h : z = [] then n else n + 1 - z.length - kppPos n z.length (z.getLast h) := by
  induction z using List.reverseRecOn with
  | nil => exact ⟨isKppForest_nil n, rfl, by simp [muForest, muForestAux, admissibleLabels_nil]⟩
  | append_singleton zs zr ih =>
    have hzs : IsZSeqPrefix n zs := by
      simpa [List.take_append_of_le_length] using isZSeqPrefix_take hz zs.length
    have hlen : zs.length + 1 ≤ n := by simpa using hz.1
    obtain ⟨hF, hInv, hCard⟩ := ih hzs
    obtain ⟨hzr_b, hp1, hp2⟩ := (zSeqPrefix_append_singleton_iff hzs hlen).mp hz
    rw [← hCard] at hp2
    rcases muStep_props (r := zs.length + 1) (zr := zr) (by omega) hlen hzr_b.2
      (by simpa using hF) hp1 hp2 with ⟨hF', hadm', hF'ne, hunstep, hidx, hinv_pos⟩
    rw [muForest_append_singleton]; refine ⟨by simpa using hF', ?_, ?_⟩
    · rw [muInvForest_ne_nil n hF'ne, hunstep, hidx,
        ((isKppForest_def n (zs.length + 1) _).mp hF').2.2.2.2, hinv_pos, hInv]
    · simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, ↓reduceDIte,
        List.length_append, List.length_singleton, List.getLast_concat]; exact hadm'

private theorem kppForest_unstep {n r : ℕ} {F' : List (OrderedTree ℕ)}
    (hrn : r + 1 ≤ n) (hF' : IsKppForest n (r + 1) F') :
    ∃ hF'ne : F' ≠ [], let lastTree := F'.getLast hF'ne; let F := F'.dropLast ++ lastTree.children
      let p := 1 + (admissibleLabels n F).idxOf lastTree.label; let zr := kppPos n (r + 1) p
      IsKppForest n r F ∧ (1 ≤ p ∧ p ≤ (admissibleLabels n F).length) ∧
        (1 ≤ zr ∧ zr ≤ n + 1 - (r + 1)) ∧ kppPos n (r + 1) zr = p ∧ muStep n (r + 1) zr F = F' := by
  have hF'd := (isKppForest_def n (r + 1) F').mp hF'
  have hF'ne : F' ≠ [] := fun h ↦ by have hs := hF'd.2.2.2.2; simp [h] at hs
  refine ⟨hF'ne, ?_⟩; dsimp only; let left := F'.dropLast; let ir := (F'.getLast hF'ne).label
  let right := (F'.getLast hF'ne).children; let F := left ++ right
  have hF'_eq : F' = left ++ [.node ir right] := by
    have h := (List.dropLast_append_getLast hF'ne).symm
    rwa [← OrderedTree.node_label_children (F'.getLast hF'ne)] at h
  have hlast_props := hF'd.1 (.node ir right) (by rw [hF'_eq]; simp)
  have heven_right : Even right.length := ((allNodesEvenChildren_def ir right).mp hlast_props.1).1
  have haug_last := (OrderedTree.isAugmentedIncreasing_iff _).mp hlast_props.2.2
  have hheap_last := (OrderedTree.isHeapOrdered_node_iff ir right).mp haug_last.1
  have hsort_last := (OrderedTree.isChildSorted_node_iff ir right).mp haug_last.2
  have hlt_left : ∀ t ∈ left, t.label < ir := fun t ht ↦ by
    have hpw := hF'd.2.1; rw [hF'_eq, List.map_append, List.map_singleton, OrderedTree.label_node,
      List.pairwise_append] at hpw
    exact hpw.2.2 t.label (List.mem_map_of_mem ht) ir (List.mem_singleton.mpr rfl)
  have hgt_right : ∀ t ∈ right, ir < t.label := fun t ht ↦ (hheap_last t ht).1
  have hperm_flat : (forestLabels F').Perm (ir :: forestLabels F) := by
    have hf1 : forestLabels F' = forestLabels left ++ (ir :: forestLabels right) := by
      rw [hF'_eq]; simp [forestLabels, OrderedTree.preOrderLabels_node]
    have hf2 : forestLabels F = forestLabels left ++ forestLabels right := by simp [F, forestLabels]
    rw [hf1, hf2]; exact List.perm_middle
  have hnd_cons : (ir :: forestLabels F).Nodup := hperm_flat.nodup_iff.mp hF'd.2.2.1
  have hir_not_F : ir ∉ forestLabels F := (List.nodup_cons.mp hnd_cons).1
  have hir_range : ir ∈ posRange n := hF'd.2.2.2.1 ir (hperm_flat.mem_iff.mpr List.mem_cons_self)
  have hF_kpp : IsKppForest n r F := by
    rw [isKppForest_def]; refine ⟨?_, ?_, (List.nodup_cons.mp hnd_cons).2, fun x hx ↦
      hF'd.2.2.2.1 x (hperm_flat.mem_iff.mpr (List.mem_cons_of_mem ir hx)), ?_⟩
    · intro t ht; rcases List.mem_append.mp ht with htl | htr
      · exact hF'd.1 t (by rw [hF'_eq]; exact List.mem_append_left _ htl)
      · exact ⟨((allNodesEvenChildren_def ir right).mp hlast_props.1).2 t htr,
          hlast_props.2.1.of_mem_children htr,
          (OrderedTree.isAugmentedIncreasing_iff t).mpr ⟨(hheap_last t htr).2, hsort_last.2 t htr⟩⟩
    · simp only [F, List.map_append, List.pairwise_append]
      have hpw_left : (left.map OrderedTree.label).Pairwise (· < ·) := by
        have hpw := hF'd.2.1; rw [hF'_eq, List.map_append, List.pairwise_append] at hpw; exact hpw.1
      refine ⟨hpw_left, hsort_last.1, fun a ha b hb ↦ ?_⟩
      obtain ⟨ta, hta, rfl⟩ := List.mem_map.mp ha; obtain ⟨tb, htb, rfl⟩ := List.mem_map.mp hb
      exact (hlt_left ta hta).trans (hgt_right tb htb)
    · have hsum_F' := hF'd.2.2.2.2; rw [hF'_eq] at hsum_F'
      simp only [List.map_append, List.map_singleton, OrderedTree.nodeCount_node,
        List.sum_append, List.sum_singleton] at hsum_F'
      simp only [F, List.map_append, List.sum_append]; omega
  have hir_adm : ir ∈ admissibleLabels n F := by
    rw [admissibleLabels_def, List.mem_filter, decide_eq_true_eq]
    refine ⟨mem_unusedLabels_iff.mpr ⟨hir_range, hir_not_F⟩, ?_⟩
    have h0 : left.countP (fun t ↦ decide (ir < t.label)) = 0 :=
      List.countP_eq_zero.mpr fun t ht ↦ by simp [Nat.not_lt.mpr (hlt_left t ht).le]
    have h1 : right.countP (fun t ↦ decide (ir < t.label)) = right.length :=
      List.countP_eq_length.mpr fun t ht ↦ decide_eq_true (hgt_right t ht)
    simp only [F, List.countP_append, h0, h1, Nat.zero_add]; exact heven_right
  have hidx_lt : (admissibleLabels n F).idxOf ir < (admissibleLabels n F).length :=
    List.idxOf_lt_length_iff.mpr hir_adm
  let p := 1 + (admissibleLabels n F).idxOf ir; let zr := kppPos n (r + 1) p
  have hC_ub : (admissibleLabels n F).length ≤ n - r := by
    have hsub := List.Sublist.length_le (l₁ := admissibleLabels n F) List.filter_sublist
    rwa [length_unusedLabels hF_kpp] at hsub
  have hp_ub : p ≤ n + 1 - (r + 1) := by dsimp only [p]; omega
  have hzr_bounds : 1 ≤ zr ∧ zr ≤ n + 1 - (r + 1) := by
    dsimp only [zr, p]; rw [kppPos_def]; split_ifs <;> omega
  have hkpp_zr : kppPos n (r + 1) zr = p := kppPos_involutive hrn hp_ub
  refine ⟨hF_kpp, ⟨by omega, by rw [Nat.add_comm]; exact Nat.succ_le_of_lt hidx_lt⟩,
    hzr_bounds, hkpp_zr, ?_⟩
  change muStep n (r + 1) zr F = F'; rw [muStep_def]
  have hget : (admissibleLabels n F)[kppPos n (r + 1) zr - 1]?.getD 0 = ir := by
    rw [hkpp_zr, show p - 1 = (admissibleLabels n F).idxOf ir by dsimp only [p]; omega,
      List.getElem?_eq_getElem hidx_lt, Option.getD_some, List.getElem_idxOf]
  dsimp only; rw [hget]
  have hfl : (F.filter fun t ↦ decide (t.label < ir)) = left := by
    simp only [F, List.filter_append]
    rw [List.filter_eq_self.mpr fun t ht ↦ decide_eq_true (hlt_left t ht),
      List.filter_eq_nil_iff.mpr fun t ht ↦ by simp [Nat.not_lt.mpr (hgt_right t ht).le],
      List.append_nil]
  have hfr : (F.filter fun t ↦ decide (ir < t.label)) = right := by
    simp only [F, List.filter_append]
    rw [List.filter_eq_nil_iff.mpr fun t ht ↦ by simp [Nat.not_lt.mpr (hlt_left t ht).le],
      List.filter_eq_self.mpr fun t ht ↦ decide_eq_true (hgt_right t ht), List.nil_append]
  rw [hfl, hfr, ← hF'_eq]

private theorem muInvForest_invariant :
    ∀ (r : ℕ) {n : ℕ} {F : List (OrderedTree ℕ)}, r ≤ n → IsKppForest n r F →
      (muInvForest n F).length = r ∧ IsZSeqPrefix n (muInvForest n F) ∧
        muForest n (muInvForest n F) = F
  | 0, _, F, _, hF => by
    rcases eq_nil_of_isKppForest_zero hF with rfl
    exact ⟨rfl, ⟨Nat.zero_le _, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩, rfl⟩
  | r + 1, n, F', hrn, hF' => by
    obtain ⟨hF'ne, hF, hp_b, hzr_b, hkpp_zr, hmu_eq⟩ := kppForest_unstep hrn hF'
    set lastTree := F'.getLast hF'ne; set F := F'.dropLast ++ lastTree.children
    set p := 1 + (admissibleLabels n F).idxOf lastTree.label; set zr := kppPos n (r + 1) p
    obtain ⟨hlen_prev, hz_prev, hmu_prev⟩ := muInvForest_invariant r (by omega) hF
    have hinv_eq : muInvForest n F' = muInvForest n F ++ [zr] := by
      rw [muInvForest_ne_nil n hF'ne, ((isKppForest_def n (r + 1) F').mp hF').2.2.2.2]
    rw [hinv_eq]
    have hcard_prev := (muForest_invariant hz_prev).2.2
    rw [hmu_prev, hlen_prev] at hcard_prev
    exact ⟨by simp [hlen_prev],
      (zSeqPrefix_append_singleton_iff hz_prev (by omega)).mpr
        ⟨by simpa only [hlen_prev] using hzr_b,
          by simpa only [hlen_prev, hkpp_zr, ← hcard_prev] using hp_b⟩,
      by rw [muForest_append_singleton, hlen_prev, hmu_prev, hmu_eq]⟩

/-- For every `z ∈ Z_n`, `μ(z)` is an increasing even tree on `{1, ..., n}`. -/
theorem isEvenIncreasingTree_mu {n : ℕ} {z : List ℕ} (hz : IsZSeq n z) :
    IsEvenIncreasingTree (posRange n) (mu n z) := by
  obtain ⟨hlen, hzp⟩ := isZSeq_iff_prefix.mp hz
  have hF := (muForest_invariant hzp).1; rw [hlen] at hF
  exact isKppForest_iff_isEvenIncreasingTree.mp hF

/-- Left-inverse property: `μ⁻¹(μ(z)) = z` for every `z ∈ Z_n`. -/
theorem muInv_mu {n : ℕ} {z : List ℕ} (hz : IsZSeq n z) : muInv n (mu n z) = z :=
  (muForest_invariant (isZSeq_iff_prefix.mp hz).2).2.1

/-- For every increasing even tree `t` on `{1, ..., n}`, `μ⁻¹(t)` belongs to `Z_n`. -/
theorem isZSeq_muInv {n : ℕ} {t : OrderedTree ℕ} (ht : IsEvenIncreasingTree (posRange n) t) :
    IsZSeq n (muInv n t) := by
  have ht0 : t = .node 0 t.children :=
    OrderedTree.ext ((isIncreasingTree_def _ _).mp ht.1).2.2.1 rfl
  obtain ⟨hlen, hzp, _⟩ :=
    muInvForest_invariant n le_rfl (isKppForest_iff_isEvenIncreasingTree.mpr (ht0 ▸ ht))
  exact isZSeq_iff_prefix.mpr ⟨hlen, hzp⟩

/-- Right-inverse property: `μ(μ⁻¹(t)) = t` for every increasing even tree `t` on `{1, ..., n}`. -/
theorem mu_muInv {n : ℕ} {t : OrderedTree ℕ} (ht : IsEvenIncreasingTree (posRange n) t) :
    mu n (muInv n t) = t := by
  have ht0 : t = .node 0 t.children :=
    OrderedTree.ext ((isIncreasingTree_def _ _).mp ht.1).2.2.1 rfl
  have hF := isKppForest_iff_isEvenIncreasingTree.mpr (ht0 ▸ ht)
  rw [mu_def, muInv_def, (muInvForest_invariant n le_rfl hF).2.2, ← ht0]

/-- Explicit Kuznetsov–Pak–Postnikov bijection `μ` between `zSeqFinset n` and increasing even trees
on `{1, ..., n}`. -/
def muEquivEvenIncreasingTree (n : ℕ) :
    { z : List ℕ // z ∈ zSeqFinset n } ≃
      { t : OrderedTree ℕ // IsEvenIncreasingTree (posRange n) t } where
  toFun z := ⟨mu n z.1, isEvenIncreasingTree_mu (mem_zSeqFinset_iff.mp z.2)⟩
  invFun t := ⟨muInv n t.1, mem_zSeqFinset_iff.mpr (isZSeq_muInv t.2)⟩
  left_inv z := Subtype.ext <| muInv_mu (mem_zSeqFinset_iff.mp z.2)
  right_inv t := Subtype.ext <| mu_muInv t.2

@[simp] theorem muEquivEvenIncreasingTree_apply_coe (n : ℕ)
    (z : { z : List ℕ // z ∈ zSeqFinset n }) :
    (muEquivEvenIncreasingTree n z).1 = mu n z.1 := by rw [muEquivEvenIncreasingTree]; rfl
@[simp] theorem muEquivEvenIncreasingTree_symm_apply_coe (n : ℕ)
    (t : { t : OrderedTree ℕ // IsEvenIncreasingTree (posRange n) t }) :
    ((muEquivEvenIncreasingTree n).symm t).1 = muInv n t.1 := by rw [muEquivEvenIncreasingTree]; rfl

private theorem flatMap_preOrderLeaves_muStep {n r zr : ℕ} {F : List (OrderedTree ℕ)}
    (hF : IsKppForest n (r - 1) F)
    (hp1 : 1 ≤ kppPos n r zr) (hp2 : kppPos n r zr ≤ (admissibleLabels n F).length) :
    ∃ extra : List ℕ,
      (muStep n r zr F).flatMap preOrderLeaves = F.flatMap preOrderLeaves ++ extra := by
  have hplt : kppPos n r zr - 1 < (admissibleLabels n F).length := by omega
  let ir := (admissibleLabels n F)[kppPos n r zr - 1]'hplt
  have hir_get : (admissibleLabels n F)[kppPos n r zr - 1]?.getD 0 = ir := by
    rw [List.getElem?_eq_getElem hplt, Option.getD_some]
  have hir_un : ir ∉ forestLabels F :=
    (mem_unusedLabels_iff.mp (List.mem_of_mem_filter (List.getElem_mem hplt))).2
  have hne_ir : ∀ t ∈ F, t.label ≠ ir := fun t ht heq ↦ hir_un <|
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ht, heq ▸ t.label_mem_preOrderLabels⟩
  have hF_split := eq_filter_lt_append_filter_gt ((isKppForest_def n (r - 1) F).mp hF).2.1 hne_ir
  rw [muStep_def]; dsimp only; rw [hir_get, List.flatMap_append, List.flatMap_singleton]
  by_cases hr_nil : (F.filter fun t ↦ decide (ir < t.label)) = []
  · refine ⟨[ir], ?_⟩; conv_rhs => rw [hF_split]
    rw [hr_nil, List.append_nil, preOrderLeaves_leaf]
  · refine ⟨[], ?_⟩; rw [preOrderLeaves_node_of_ne_nil ir hr_nil, List.append_nil]
    conv_rhs => rw [hF_split]; rw [List.flatMap_append]

private theorem muForest_two_eq {n z0 z1 : ℕ} (hn : 2 ≤ n)
    (hz0 : 1 ≤ z0 ∧ z0 ≤ n) (hz1 : 1 ≤ z1 ∧ z1 ≤ n - 1) (hle : z0 ≤ z1) :
    muForest n [z0, z1] = [.node z0 [], .node (n + z0 - z1) []] := by
  have hstep1 : muStep n 1 z0 [] = [.node z0 []] := by
    have ho1 : Odd 1 := by decide
    rw [muStep_def, admissibleLabels_nil, kppPos_def]
    simp only [ho1, ↓reduceIte, List.filter_nil, List.nil_append]
    have hlt0 : z0 - 1 < (List.range' 1 n).length := by rw [List.length_range']; omega
    rw [List.getElem?_eq_getElem hlt0, Option.getD_some, List.getElem_range']; congr 2; omega
  have hadm1 : admissibleLabels n [.node z0 []] = List.range' (z0 + 1) (n - z0) := by
    have hsplit : List.range' 1 n = List.range' 1 z0 ++ List.range' (z0 + 1) (n - z0) := by
      have h := (List.range'_append (s := 1) (m := z0) (n := n - z0) (step := 1)).symm
      rwa [show z0 + (n - z0) = n by omega, show 1 + 1 * z0 = z0 + 1 by omega] at h
    rw [admissibleLabels_def, unusedLabels_def, List.filter_filter, hsplit, List.filter_append]
    have h1 : (List.range' 1 z0).filter (fun a ↦
        decide (Even ([OrderedTree.node z0 []].countP fun t ↦ decide (a < t.label))) &&
          decide (a ∉ forestLabels [OrderedTree.node z0 []])) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha ↦ by
        rw [List.mem_range'_1] at ha
        by_cases heq : a = z0
        · simp [heq, forestLabels]
        · simp [show a < z0 by omega]
    have h2 : (List.range' (z0 + 1) (n - z0)).filter (fun a ↦
        decide (Even ([OrderedTree.node z0 []].countP fun t ↦ decide (a < t.label))) &&
          decide (a ∉ forestLabels [OrderedTree.node z0 []])) = List.range' (z0 + 1) (n - z0) :=
      List.filter_eq_self.mpr fun a ha ↦ by
        rw [List.mem_range'_1] at ha; have hgt : z0 < a := by omega
        simp [Nat.not_lt.mpr hgt.le, ne_of_gt hgt, forestLabels]
    rw [h1, h2, List.nil_append]
  have hstep2 : muStep n 2 z1 [.node z0 []] = [.node z0 [], .node (n + z0 - z1) []] := by
    have hnodd2 : ¬ Odd 2 := by decide
    rw [muStep_def, hadm1, kppPos_def]; simp only [hnodd2, ↓reduceIte]
    have hp2_lt : n - 2 + 2 - z1 - 1 < (List.range' (z0 + 1) (n - z0)).length := by
      rw [List.length_range']; omega
    have hir2 : (List.range' (z0 + 1) (n - z0))[n - 2 + 2 - z1 - 1]?.getD 0 = n + z0 - z1 := by
      rw [List.getElem?_eq_getElem hp2_lt, Option.getD_some, List.getElem_range']; omega
    rw [hir2]; simp [show z0 < n + z0 - z1 by omega, show ¬ n + z0 - z1 < z0 by omega]
  simp [muForest_def, muForestAux, hstep1, hstep2]

/-- For `n ≥ 2` and any sequence `z ∈ zSeqFinset n`, `μ(z)` is an increasing even tree on
`{1, ..., n}` with first preorder leaf `z[0]` and second preorder leaf `n + z[0] - z[1]`. -/
theorem lem_mu {n : ℕ} (hn : 2 ≤ n) {z : List ℕ} (hz : z ∈ zSeqFinset n) :
    IsEvenIncreasingTree (posRange n) (mu n z) ∧
      ∃ hzlen : 2 ≤ z.length,
        fleaf (mu n z) = some z[0] ∧ sleaf (mu n z) = some (n + z[0] - z[1]) := by
  have hz_seq := mem_zSeqFinset_iff.mp hz
  obtain ⟨hlen, hzp⟩ := isZSeq_iff_prefix.mp hz_seq
  have hz2 : 2 ≤ z.length := hlen ▸ hn
  refine ⟨isEvenIncreasingTree_mu hz_seq, hz2, ?_⟩
  have hprefix_leaves : ∀ k : ℕ, 2 ≤ k → k ≤ z.length → ∃ extra : List ℕ,
      (muForest n (z.take k)).flatMap preOrderLeaves = [z[0], n + z[0] - z[1]] ++ extra := by
    intro k hk2 hkle; induction k, hk2 using Nat.le_induction with
    | base =>
      refine ⟨[], ?_⟩
      have ht2 : z.take 2 = [z[0], z[1]] := by
        rcases z with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> [simp at hz2; simp at hz2; rfl]
      have hb0 := hzp.2.1 0 (by omega); have hb1 := hzp.2.1 1 (by omega)
      have halt0 := hzp.2.2 0 (by omega); simp only [Even.zero, ↓reduceIte, Nat.zero_add] at halt0
      rw [ht2, muForest_two_eq hn hb0 ⟨hb1.1, by omega⟩ halt0]; simp
    | succ m hm2 ih =>
      obtain ⟨extra, hextra⟩ := ih (by omega)
      have htake_succ : z.take (m + 1) = z.take m ++ [z[m]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      have hzp_m1 : IsZSeqPrefix n (z.take m ++ [z[m]'(by omega)]) :=
        htake_succ ▸ isZSeqPrefix_take hzp (m + 1)
      have hzp_m := isZSeqPrefix_take hzp m
      have hlen_tm : (z.take m).length = m := List.length_take_of_le (by omega)
      obtain ⟨_, hp1, hp2⟩ :=
        (zSeqPrefix_append_singleton_iff hzp_m (by rw [hlen_tm]; omega)).mp hzp_m1
      rw [← (muForest_invariant hzp_m).2.2] at hp2
      have hF_m : IsKppForest n m (muForest n (z.take m)) := by
        simpa only [hlen_tm] using (muForest_invariant hzp_m).1
      obtain ⟨extra2, hextra2⟩ := flatMap_preOrderLeaves_muStep (r := m + 1) (zr := z[m]'(by omega))
        (by simpa using hF_m) (by simpa [hlen_tm] using hp1) (by simpa [hlen_tm] using hp2)
      exact ⟨extra ++ extra2, by
        rw [htake_succ, muForest_append_singleton, hlen_tm, hextra2, hextra, List.append_assoc]⟩
  obtain ⟨extra, hextra⟩ := hprefix_leaves z.length hz2 le_rfl
  rw [List.take_length] at hextra
  have hFne : muForest n z ≠ [] := fun h ↦ by
    have hs := ((isKppForest_def n z.length _).mp (muForest_invariant hzp).1).2.2.2.2
    rw [h, hlen] at hs; simp at hs; omega
  have hleaves : preOrderLeaves (mu n z) = z[0] :: (n + z[0] - z[1]) :: extra := by
    rw [mu_def, preOrderLeaves_node_of_ne_nil 0 hFne, hextra]; rfl
  rw [fleaf_def, sleaf_def, hleaves]; exact ⟨rfl, rfl⟩

/-- Concrete verification of the KPP forward and inverse construction at `n = 11` on
`z = [2, 4, 3, 6, 2, 3, 1, 4, 2, 2, 1]`: the sequence of inserted labels, the resulting increasing
even tree, its first two preorder leaves, and exact inverse recovery. -/
theorem kppForwardExample_spec :
    let z : List ℕ := [2, 4, 3, 6, 2, 3, 1, 4, 2, 2, 1]
    let inserted : List ℕ := (List.range 11).map fun idx ↦
      (((muForest 11 (z.take (idx + 1))).getLast?).map OrderedTree.label).getD 0
    let expectedTree : OrderedTree ℕ := .node 0
      [ .node 1 [.node 2 [], .node 5 [.node 9 [], .node 11 []], .node 6 [], .node 8 []]
      , .node 3 [], .node 4 [.node 7 [], .node 10 []] ]
    inserted = [2, 9, 11, 5, 6, 8, 1, 3, 7, 10, 4] ∧ mu 11 z = expectedTree ∧
      IsEvenIncreasingTree (posRange 11) (mu 11 z) ∧ fleaf (mu 11 z) = some 2 ∧
      sleaf (mu 11 z) = some 9 ∧ muInv 11 (mu 11 z) = z := by decide

end KppForestBijection

/-! ### 3. Composition `ν = μ ∘ ω` (`lem-comp`) -/

section NuComposition

/-- Composite Kuznetsov–Pak–Postnikov bijection `ν = μ ∘ ω : Alt_n → ET_n`. -/
def nu (n : ℕ) (σ : List ℕ) : OrderedTree ℕ := mu n (omega σ)

theorem nu_def (n : ℕ) (σ : List ℕ) : nu n σ = mu n (omega σ) := by rw [nu]

/-- Explicit bijection `ν : altPerms n ≃ {t // IsEvenIncreasingTree (posRange n) t}` obtained by
composing `omegaEquivZSeq n` with `muEquivEvenIncreasingTree n`. -/
def nuEquivEvenIncreasingTree (n : ℕ) :
    { σ : List ℕ // σ ∈ altPerms n } ≃
      { t : OrderedTree ℕ // IsEvenIncreasingTree (posRange n) t } :=
  (omegaEquivZSeq n).trans (muEquivEvenIncreasingTree n)

@[simp] theorem nuEquivEvenIncreasingTree_apply_coe (n : ℕ)
    (σ : { σ : List ℕ // σ ∈ altPerms n }) :
    (nuEquivEvenIncreasingTree n σ).1 = nu n σ.1 := by simp [nuEquivEvenIncreasingTree, nu_def]

@[simp] theorem nuEquivEvenIncreasingTree_symm_apply_coe (n : ℕ)
    (t : { t : OrderedTree ℕ // IsEvenIncreasingTree (posRange n) t }) :
    ((nuEquivEvenIncreasingTree n).symm t).1 = omegaInv n (muInv n t.1) := by
  simp [nuEquivEvenIncreasingTree]

/-- For `n ≥ 2` and `σ ∈ altPerms n`, `ν(σ)` is an increasing even tree on `{1, ..., n}` with
`fleaf(ν(σ)) = σ[0]` and `sleaf(ν(σ)) = n + 1 + σ[0] - σ[1]`. -/
theorem lem_comp {n : ℕ} (hn : 2 ≤ n) {σ : List ℕ} (hσ : σ ∈ altPerms n) :
    IsEvenIncreasingTree (posRange n) (nu n σ) ∧
      ∃ hσlen : 2 ≤ σ.length,
        fleaf (nu n σ) = some σ[0] ∧ sleaf (nu n σ) = some (n + 1 + σ[0] - σ[1]) := by
  obtain ⟨hz_om, hσ2, _, hom0, hom1⟩ := lem_omega hn hσ
  obtain ⟨heven, _, hf, hs⟩ := lem_mu hn (mem_zSeqFinset_iff.mpr hz_om)
  have hm := mem_altPerms_iff.mp hσ
  have halt0 : σ[0] < σ[1] := by simpa using (isAltWord_def σ).mp hm.2 0 (by omega)
  have h1_le : 1 ≤ σ[0] :=
    (mem_posRange_iff.mp ((hm.1.mem_iff σ[0]).mp (List.getElem_mem (by omega)))).1
  rw [← nu_def] at heven hf hs; refine ⟨heven, hσ2, hom0 ▸ hf, ?_⟩
  rw [hom0, hom1] at hs; rw [hs]; congr 1; omega

end NuComposition

/-! ### 4. Refined Alternating Set `\Alt_{n,i,k}`, `lem-Alt`, and Entringer Recurrence -/

section RefinedAltAndEntringer

/-- The refined finset of alternating permutations `σ ∈ altPerms n` with first entry `k` and
second entry `k + i`. -/
def altPermsFirstSecond (n i k : ℕ) : Finset (List ℕ) :=
  (altPerms n).filter fun σ ↦ σ[0]? = some k ∧ σ[1]? = some (k + i)

theorem altPermsFirstSecond_def (n i k : ℕ) :
    altPermsFirstSecond n i k =
      (altPerms n).filter fun σ ↦ σ[0]? = some k ∧ σ[1]? = some (k + i) := by
  rw [altPermsFirstSecond]

@[simp, grind =] theorem mem_altPermsFirstSecond_iff {n i k : ℕ} {σ : List ℕ} :
    σ ∈ altPermsFirstSecond n i k ↔ σ ∈ altPerms n ∧ σ[0]? = some k ∧ σ[1]? = some (k + i) := by
  rw [altPermsFirstSecond_def, Finset.mem_filter]

/-- Base-case bijection map `η` for `i = 1`: deletes the leading entry, decrements entries strictly
above `k` by `1`, and complements in `{1, ..., n - 1}` via `y ↦ n - y`. -/
def eta (n k : ℕ) (σ : List ℕ) : List ℕ :=
  (σ.tail.map fun x ↦ if k < x then x - 1 else x).map fun y ↦ n - y

theorem eta_def (n k : ℕ) (σ : List ℕ) :
    eta n k σ = ((σ.tail.map fun x ↦ if k < x then x - 1 else x).map fun y ↦ n - y) := by rw [eta]

/-- Inverse map `η⁻¹` for `i = 1`: complements in `{1, ..., n - 1}` via `z ↦ n - z`, increments
entries `≥ k` by `1`, and prepends `k`. -/
def etaInv (n k : ℕ) (w : List ℕ) : List ℕ :=
  k :: (w.map fun z ↦ n - z).map fun y ↦ if k ≤ y then y + 1 else y

theorem etaInv_def (n k : ℕ) (w : List ℕ) :
    etaInv n k w = k :: ((w.map fun z ↦ n - z).map fun y ↦ if k ≤ y then y + 1 else y) := by
  rw [etaInv]

private def etaPoint (n k x : ℕ) : ℕ := n - if k < x then x - 1 else x
private def etaInvPoint (n k z : ℕ) : ℕ := if k ≤ n - z then n - z + 1 else n - z
private theorem eta_eq_map (n k : ℕ) (σ : List ℕ) : eta n k σ = σ.tail.map (etaPoint n k) := by
  rw [eta_def, List.map_map]; rfl
private theorem etaInv_eq_cons_map (n k : ℕ) (w : List ℕ) :
    etaInv n k w = k :: w.map (etaInvPoint n k) := by rw [etaInv_def, List.map_map]; rfl

private theorem etaPoint_antitone {n k a b : ℕ} (ha : a ∈ (posRange n).erase k)
    (hb : b ∈ (posRange n).erase k) (hab : a < b) : etaPoint n k b < etaPoint n k a := by
  obtain ⟨_, _, _⟩ := by simpa [Finset.mem_erase, mem_posRange_iff] using ha
  obtain ⟨_, _, _⟩ := by simpa [Finset.mem_erase, mem_posRange_iff] using hb
  dsimp only [etaPoint]; split_ifs <;> omega

private theorem etaInvPoint_antitone {n k a b : ℕ} (hkn : k < n)
    (ha : a ∈ posRange (n - 1)) (hb : b ∈ posRange (n - 1)) (hab : a < b) :
    etaInvPoint n k b < etaInvPoint n k a := by
  obtain ⟨_, _⟩ := mem_posRange_iff.mp ha; obtain ⟨_, _⟩ := mem_posRange_iff.mp hb
  dsimp only [etaInvPoint]; split_ifs <;> omega

private theorem etaPoint_mem {n k x : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    (hx : x ∈ (posRange n).erase k) : etaPoint n k x ∈ posRange (n - 1) := by
  obtain ⟨_, _, _⟩ := by simpa [Finset.mem_erase, mem_posRange_iff] using hx
  rw [mem_posRange_iff]; dsimp only [etaPoint]; split_ifs <;> omega

private theorem etaInvPoint_mem {n k z : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hz : z ∈ posRange (n - 1)) : etaInvPoint n k z ∈ (posRange n).erase k := by
  obtain ⟨_, _⟩ := mem_posRange_iff.mp hz
  rw [Finset.mem_erase, mem_posRange_iff]; dsimp only [etaInvPoint]; split_ifs <;> omega

private theorem etaInvPoint_etaPoint {n k x : ℕ} (hk : 1 ≤ k) (hx : x ∈ (posRange n).erase k) :
    etaInvPoint n k (etaPoint n k x) = x := by
  obtain ⟨_, _, _⟩ := by simpa [Finset.mem_erase, mem_posRange_iff] using hx
  dsimp only [etaPoint, etaInvPoint]; split_ifs <;> omega

private theorem etaPoint_etaInvPoint {n k z : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hz : z ∈ posRange (n - 1)) : etaPoint n k (etaInvPoint n k z) = z := by
  obtain ⟨_, _⟩ := mem_posRange_iff.mp hz; dsimp only [etaPoint, etaInvPoint]; split_ifs <;> omega

private theorem isPermOf_map_of_antitone {S T : Finset ℕ} {f : ℕ → ℕ} {w : List ℕ}
    (hanti : ∀ a ∈ S, ∀ b ∈ S, a < b → f b < f a)
    (hfT : ∀ a ∈ S, f a ∈ T) (hcard : S.card = T.card) (hw : IsPermOf S w) :
    IsPermOf T (w.map f) := by
  have hnd : (w.map f).Nodup := hw.nodup.map_on fun x hx y hy hxy ↦ by
    have hxS := (hw.mem_iff x).mp hx; have hyS := (hw.mem_iff y).mp hy
    rcases lt_trichotomy x y with h | rfl | h
    · exact absurd hxy (ne_of_gt (hanti x hxS y hyS h))
    · rfl
    · exact absurd hxy (ne_of_lt (hanti y hyS x hxS h))
  refine ⟨hnd, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hfT x ((hw.mem_iff x).mp hx)
  · rw [List.toFinset_card_of_nodup hnd, List.length_map, hw.length_eq, hcard]

/-- Explicit bijection `η` between `altPermsFirstSecond n 1 k` and alternating permutations of
`{1, ..., n - 1}` with first entry `n - k` whenever `2 ≤ n` and `1 ≤ k < n`. -/
def etaEquiv {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    { σ : List ℕ // σ ∈ altPermsFirstSecond n 1 k } ≃
      { w : List ℕ // w ∈ (altPerms (n - 1)).filter fun w ↦ first? w = some (n - k) } where
  toFun σ := by
    refine ⟨eta n k σ.1, ?_⟩
    obtain ⟨hσ_alt, h0, h1⟩ := mem_altPermsFirstSecond_iff.mp σ.2
    obtain ⟨hperm, halt⟩ := mem_altPerms_iff.mp hσ_alt
    have hlen : σ.1.length = n := by rw [hperm.length_eq, card_posRange]
    rcases hp : σ.1 with _ | ⟨a, rest⟩; · simp [hp] at hlen; omega
    rw [hp, List.getElem?_cons_zero, Option.some.injEq] at h0; subst a
    rw [hp, List.getElem?_cons_succ] at h1
    have hnd_cons : (k :: rest).Nodup := hp ▸ hperm.nodup
    have hrest_perm : IsPermOf ((posRange n).erase k) rest := by
      refine ⟨(List.nodup_cons.mp hnd_cons).2, ?_⟩
      ext x; simp only [List.mem_toFinset, Finset.mem_erase, ← hperm.mem_iff, hp, List.mem_cons]
      exact ⟨fun hx ↦ ⟨fun e ↦ (List.nodup_cons.mp hnd_cons).1 (e ▸ hx), Or.inr hx⟩,
        fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩
    have hcard_er : ((posRange n).erase k).card = (posRange (n - 1)).card := by
      rw [Finset.card_erase_of_mem (mem_posRange_iff.mpr ⟨hk, hkn.le⟩), card_posRange,
        card_posRange]
    have hmap_perm := isPermOf_map_of_antitone (fun _ ha _ hb ↦ etaPoint_antitone ha hb)
      (fun _ hx ↦ etaPoint_mem hn hk hkn hx) hcard_er hrest_perm
    have hmap_alt : IsAltWord (rest.map (etaPoint n k)) := by
      rw [isAltWord_def]; intro j hj; rw [List.length_map] at hj
      have hstep := (isAltWord_def (k :: rest)).mp (hp ▸ halt) (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.getElem_map, Nat.even_add_one] at hstep ⊢
      have hj0 := (hrest_perm.mem_iff rest[j]).mp (List.getElem_mem (by omega))
      have hj1 := (hrest_perm.mem_iff rest[j + 1]).mp (List.getElem_mem hj)
      by_cases hev : Even j <;> simp only [hev, not_true_eq_false, not_false_eq_true,
        ↓reduceIte] at hstep ⊢
      · exact etaPoint_antitone hj1 hj0 hstep
      · exact etaPoint_antitone hj0 hj1 hstep
    have hfirst : first? (rest.map (etaPoint n k)) = some (n - k) := by
      rcases rest with _ | ⟨b, bs⟩; · simp at h1
      rw [List.getElem?_cons_zero, Option.some.injEq] at h1; subst b
      simp only [List.map_cons, first?_cons, Option.some.injEq, etaPoint]; split_ifs <;> omega
    rw [Finset.mem_filter, mem_altPerms_iff, eta_eq_map, List.tail_cons]
    exact ⟨⟨hmap_perm, hmap_alt⟩, hfirst⟩
  invFun w := by
    refine ⟨etaInv n k w.1, ?_⟩
    obtain ⟨hw_alt, hfirst⟩ := Finset.mem_filter.mp w.2
    obtain ⟨hperm, halt⟩ := mem_altPerms_iff.mp hw_alt
    have hcard_er : (posRange (n - 1)).card = ((posRange n).erase k).card := by
      rw [Finset.card_erase_of_mem (mem_posRange_iff.mpr ⟨hk, hkn.le⟩), card_posRange,
        card_posRange]
    have hmap_perm := isPermOf_map_of_antitone (fun _ ha _ hb ↦ etaInvPoint_antitone hkn ha hb)
      (fun _ hz ↦ etaInvPoint_mem hk hkn hz) hcard_er hperm
    have hk_not : k ∉ w.1.map (etaInvPoint n k) := fun hm ↦
      (Finset.mem_erase.mp ((hmap_perm.mem_iff k).mp hm)).1 rfl
    have hcons_perm : IsPermOf (posRange n) (k :: w.1.map (etaInvPoint n k)) := by
      refine ⟨List.nodup_cons.mpr ⟨hk_not, hmap_perm.nodup⟩, ?_⟩
      ext y; simp only [List.mem_toFinset, List.mem_cons, hmap_perm.mem_iff, Finset.mem_erase]
      exact ⟨by rintro (rfl | ⟨_, hy⟩); exacts [mem_posRange_iff.mpr ⟨hk, hkn.le⟩, hy],
        fun hy ↦ if hyk : y = k then Or.inl hyk else Or.inr ⟨hyk, hy⟩⟩
    rcases hwp : w.1 with _ | ⟨z0, zs⟩
    · have hl := hperm.length_eq; rw [hwp, card_posRange] at hl; simp at hl; omega
    · rw [hwp, first?_cons, Option.some.injEq] at hfirst; subst z0
      have hz0_val : etaInvPoint n k (n - k) = k + 1 := by
        dsimp only [etaInvPoint]; split_ifs <;> omega
      have hw_cons_perm : IsPermOf (posRange (n - 1)) ((n - k) :: zs) := hwp ▸ hperm
      have hcons_alt : IsAltWord (k :: (((n - k) :: zs).map (etaInvPoint n k))) := by
        rw [isAltWord_def]; intro j hj; cases j with
        | zero =>
          change k < (etaInvPoint n k (n - k) :: zs.map (etaInvPoint n k))[0]
          rw [List.getElem_cons_zero, hz0_val]; omega
        | succ m =>
          have hm : m + 1 < ((n - k) :: zs).length := by
            simp only [List.length_cons, List.length_map] at hj ⊢; omega
          have hstep := (isAltWord_def ((n - k) :: zs)).mp (hwp ▸ halt) m hm
          have hm0 := (hw_cons_perm.mem_iff _).mp (List.getElem_mem (by omega : m < _))
          have hm1 := (hw_cons_perm.mem_iff _).mp (List.getElem_mem hm)
          simp only [List.getElem_cons_succ, List.getElem_map, Nat.even_add_one]
          by_cases hev : Even m <;> simp only [hev, not_true_eq_false, not_false_eq_true,
            ↓reduceIte] at hstep ⊢
          · exact etaInvPoint_antitone hkn hm0 hm1 hstep
          · exact etaInvPoint_antitone hkn hm1 hm0 hstep
      rw [mem_altPermsFirstSecond_iff, mem_altPerms_iff, etaInv_eq_cons_map]
      exact ⟨⟨hwp ▸ hcons_perm, hcons_alt⟩, by simp, by simp [hz0_val]⟩
  left_inv σ := Subtype.ext <| by
    obtain ⟨hσ_alt, h0, _⟩ := mem_altPermsFirstSecond_iff.mp σ.2
    obtain ⟨hperm, _⟩ := mem_altPerms_iff.mp hσ_alt
    rcases hp : σ.1 with _ | ⟨a, rest⟩; · simp [hp] at h0
    rw [hp, List.getElem?_cons_zero, Option.some.injEq] at h0; subst a
    have hnd_cons : (k :: rest).Nodup := hp ▸ hperm.nodup
    dsimp only; rw [eta_eq_map, etaInv_eq_cons_map, hp, List.tail_cons, List.map_map]; congr 1
    refine (List.map_congr_left fun x hx ↦ ?_).trans (List.map_id _)
    exact etaInvPoint_etaPoint hk (Finset.mem_erase.mpr
      ⟨fun e ↦ (List.nodup_cons.mp hnd_cons).1 (e ▸ hx),
        (hperm.mem_iff x).mp (hp ▸ List.mem_cons_of_mem k hx)⟩)
  right_inv w := Subtype.ext <| by
    obtain ⟨hw_alt, _⟩ := Finset.mem_filter.mp w.2
    obtain ⟨hperm, _⟩ := mem_altPerms_iff.mp hw_alt
    dsimp only; rw [etaInv_eq_cons_map, eta_eq_map, List.tail_cons, List.map_map]
    exact (List.map_congr_left fun z hz ↦
      etaPoint_etaInvPoint hk hkn ((hperm.mem_iff z).mp hz)).trans (List.map_id _)

@[simp] theorem etaEquiv_apply_coe {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    (σ : { σ : List ℕ // σ ∈ altPermsFirstSecond n 1 k }) :
    (etaEquiv hn hk hkn σ).1 = eta n k σ.1 := by rw [etaEquiv]; rfl
@[simp] theorem etaEquiv_symm_apply_coe {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    (w : { w : List ℕ // w ∈ (altPerms (n - 1)).filter fun w ↦ first? w = some (n - k) }) :
    ((etaEquiv hn hk hkn).symm w).1 = etaInv n k w.1 := by rw [etaEquiv]; rfl

/-- Adjacent-value transposition swapping `k` and `k + 1` and fixing all other natural numbers. -/
def swapAdjVal (k x : ℕ) : ℕ := if x = k then k + 1 else if x = k + 1 then k else x

/-- Value-swapping involution `γ` exchanging `k` and `k + 1` throughout a permutation word `σ`. -/
def gamma (k : ℕ) (σ : List ℕ) : List ℕ := σ.map (swapAdjVal k)
theorem gamma_def (k : ℕ) (σ : List ℕ) : gamma k σ = σ.map (swapAdjVal k) := by rw [gamma]

private theorem swapAdjVal_involutive (k x : ℕ) : swapAdjVal k (swapAdjVal k x) = x := by
  dsimp only [swapAdjVal]; split_ifs <;> omega
private theorem gamma_involutive (k : ℕ) (σ : List ℕ) : gamma k (gamma k σ) = σ := by
  rw [gamma_def, gamma_def, List.map_map]
  exact (List.map_congr_left fun x _ ↦ swapAdjVal_involutive k x).trans (List.map_id _)
private theorem swapAdjVal_lt_of_lt {k a b : ℕ} (hab : a < b) (hne : ¬ (a = k ∧ b = k + 1)) :
    swapAdjVal k a < swapAdjVal k b := by dsimp only [swapAdjVal]; split_ifs <;> omega

private theorem isPermOf_gamma {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) {σ : List ℕ}
    (hperm : IsPermOf (posRange n) σ) : IsPermOf (posRange n) (gamma k σ) := by
  have hnd : (gamma k σ).Nodup := by
    rw [gamma_def]; exact hperm.nodup.map fun a b h ↦ by
      have := congrArg (swapAdjVal k) h; rwa [swapAdjVal_involutive, swapAdjVal_involutive] at this
  refine ⟨hnd, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (gamma_def k σ ▸ hy))
    obtain ⟨_, _⟩ := mem_posRange_iff.mp ((hperm.mem_iff x).mp hx)
    rw [mem_posRange_iff]; dsimp only [swapAdjVal]; split_ifs <;> omega
  · rw [List.toFinset_card_of_nodup hnd, gamma_def, List.length_map, hperm.length_eq]

private theorem isAltWord_gamma_of_first_second {k m : ℕ} {σ : List ℕ}
    (hnd : σ.Nodup) (halt : IsAltWord σ) (h0 : σ[0]? = some m)
    (hnot_adj : ∀ b, σ[1]? = some b → ¬ ((m = k ∧ b = k + 1) ∨ (m = k + 1 ∧ b = k)))
    (hm_mem : m = k ∨ m = k + 1) : IsAltWord (gamma k σ) := by
  rw [isAltWord_def]; intro j hj
  have hj' : j + 1 < σ.length := by simpa [gamma_def] using hj
  have hstep := (isAltWord_def σ).mp halt j hj'
  rw [show (gamma k σ)[j] = swapAdjVal k (σ[j]'(by omega)) by simp [gamma_def],
    show (gamma k σ)[j + 1] = swapAdjVal k (σ[j + 1]'hj') by simp [gamma_def]]
  have ha0 : σ[0]'(by omega) = m := by
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h0; exact h0
  have hno_pair : ¬ (σ[j]'(by omega) = k ∧ σ[j + 1]'hj' = k + 1) ∧
      ¬ (σ[j + 1]'hj' = k ∧ σ[j]'(by omega) = k + 1) := by
    cases j with
    | zero =>
      have hb : σ[1]? = some (σ[1]'hj') := List.getElem?_eq_getElem hj'
      exact ⟨fun ⟨h1, h2⟩ ↦ hnot_adj _ hb (Or.inl ⟨ha0.symm.trans h1, h2⟩),
        fun ⟨h1, h2⟩ ↦ hnot_adj _ hb (Or.inr ⟨ha0.symm.trans h2, h1⟩)⟩
    | succ r =>
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩ <;> rcases hm_mem with rfl | rfl <;>
        [have := hnd.getElem_inj_iff.mp (ha0.trans h1.symm);
         have := hnd.getElem_inj_iff.mp (ha0.trans h2.symm);
         have := hnd.getElem_inj_iff.mp (ha0.trans h1.symm);
         have := hnd.getElem_inj_iff.mp (ha0.trans h2.symm)] <;> omega
  by_cases hev : Even j <;> simp only [hev, ↓reduceIte] at hstep ⊢
  · exact swapAdjVal_lt_of_lt hstep hno_pair.1
  · exact swapAdjVal_lt_of_lt hstep hno_pair.2

/-- Inductive-step bijection `γ` swapping `k` and `k + 1` between `altPermsFirstSecond n i k` and
`altPermsFirstSecond n (i - 1) (k + 1)` whenever `2 ≤ i` and `1 ≤ k`. -/
def gammaEquiv {n i k : ℕ} (hi : 2 ≤ i) (hk : 1 ≤ k) :
    { σ : List ℕ // σ ∈ altPermsFirstSecond n i k } ≃
      { τ : List ℕ // τ ∈ altPermsFirstSecond n (i - 1) (k + 1) } where
  toFun σ := by
    refine ⟨gamma k σ.1, ?_⟩
    obtain ⟨hσ_alt, h0, h1⟩ := mem_altPermsFirstSecond_iff.mp σ.2
    obtain ⟨hperm, halt⟩ := mem_altPerms_iff.mp hσ_alt
    have hkn : k + 1 ≤ n := by
      have := (mem_posRange_iff.mp ((hperm.mem_iff _).mp (List.mem_of_getElem? h1))).2; omega
    have halt' := isAltWord_gamma_of_first_second (k := k) (m := k) hperm.nodup halt h0
      (fun b hb ↦ by rw [h1] at hb; injection hb with hb'; omega) (Or.inl rfl)
    rw [mem_altPermsFirstSecond_iff, mem_altPerms_iff]
    refine ⟨⟨isPermOf_gamma hk hkn hperm, halt'⟩,
      by rw [gamma_def, List.getElem?_map, h0]; simp [swapAdjVal], ?_⟩
    rw [gamma_def, List.getElem?_map, h1]
    simp only [Option.map_some, Option.some.injEq, swapAdjVal]; split_ifs <;> omega
  invFun τ := by
    refine ⟨gamma k τ.1, ?_⟩
    obtain ⟨hτ_alt, h0, h1⟩ := mem_altPermsFirstSecond_iff.mp τ.2
    obtain ⟨hperm, halt⟩ := mem_altPerms_iff.mp hτ_alt
    have hkn : k + 1 ≤ n := (mem_posRange_iff.mp ((hperm.mem_iff _).mp (List.mem_of_getElem? h0))).2
    have halt' := isAltWord_gamma_of_first_second (k := k) (m := k + 1) hperm.nodup halt h0
      (fun b hb ↦ by rw [h1] at hb; injection hb with hb'; omega) (Or.inr rfl)
    rw [mem_altPermsFirstSecond_iff, mem_altPerms_iff]
    refine ⟨⟨isPermOf_gamma hk hkn hperm, halt'⟩,
      by rw [gamma_def, List.getElem?_map, h0]; simp [swapAdjVal], ?_⟩
    rw [gamma_def, List.getElem?_map, h1]
    simp only [Option.map_some, Option.some.injEq, swapAdjVal]; split_ifs <;> omega
  left_inv σ := Subtype.ext <| gamma_involutive k σ.1
  right_inv τ := Subtype.ext <| gamma_involutive k τ.1

@[simp] theorem gammaEquiv_apply_coe {n i k : ℕ} (hi : 2 ≤ i) (hk : 1 ≤ k)
    (σ : { σ : List ℕ // σ ∈ altPermsFirstSecond n i k }) :
    (gammaEquiv hi hk σ).1 = gamma k σ.1 := by rw [gammaEquiv]; rfl
@[simp] theorem gammaEquiv_symm_apply_coe {n i k : ℕ} (hi : 2 ≤ i) (hk : 1 ≤ k)
    (τ : { τ : List ℕ // τ ∈ altPermsFirstSecond n (i - 1) (k + 1) }) :
    ((gammaEquiv hi hk).symm τ).1 = gamma k τ.1 := by rw [gammaEquiv]; rfl

private theorem entringer_nat_eq_card_first (m r : ℕ) :
    entringer m (r : ℤ) = ((altPerms m).filter fun w ↦ first? w = some r).card := by
  rw [entringer_eq_card_altPerms]; congr 1; ext w
  simp only [Finset.mem_filter, first?_eq_some_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨hw, h⟩ ↦ ⟨hw, Int.ofNat.inj h⟩,
    fun ⟨hw, h⟩ ↦ ⟨hw, congrArg Nat.cast h⟩⟩

/-- For `n ≥ 2` and `i, k ≥ 1`, the number of alternating permutations in `altPerms n` with first
entry `k` and second entry `k + i` equals `entringer (n - 1) (n + 1 - i - k)`. -/
theorem lem_Alt {n i k : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hk : 1 ≤ k) :
    (altPermsFirstSecond n i k).card = entringer (n - 1) ((n + 1 : ℤ) - i - k) := by
  induction i, hi using Nat.le_induction generalizing k with
  | base =>
    rw [show ((n + 1 : ℤ) - (1 : ℕ) - (k : ℤ)) = (n : ℤ) - k by omega]
    by_cases hkn : k < n
    · rw [show ((n : ℤ) - (k : ℤ)) = ((n - k : ℕ) : ℤ) by omega, entringer_nat_eq_card_first,
        ← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr (etaEquiv hn hk hkn)
    · rw [entringer_nonpos (by omega), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ; obtain ⟨hσ_alt, _, h1⟩ := mem_altPermsFirstSecond_iff.mp hσ
      have := (mem_posRange_iff.mp
        (((mem_altPerms_iff.mp hσ_alt).1.mem_iff _).mp (List.mem_of_getElem? h1))).2; omega
  | succ m hm ih =>
    have hcard : (altPermsFirstSecond n (m + 1) k).card =
        (altPermsFirstSecond n m (k + 1)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr (gammaEquiv (by omega) hk)
    rw [hcard, ih (by omega)]; congr 1; push_cast; ring

private theorem entringer_eq_sum_altPermsFirstSecond {n k : ℕ} (hn : 2 ≤ n) (hkle : k ≤ n) :
    entringer n (k : ℤ) = ∑ i ∈ Finset.Icc 1 (n - k), (altPermsFirstSecond n i k).card := by
  rw [entringer_nat_eq_card_first]
  refine (Finset.card_eq_sum_card_fiberwise
    (f := fun σ ↦ σ[1]?.getD 0 - k) (t := Finset.Icc 1 (n - k)) fun σ hσ ↦ ?_).trans ?_
  · obtain ⟨hσ_alt, hf⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hperm, halt⟩ := mem_altPerms_iff.mp hσ_alt
    have hlen : σ.length = n := by rw [hperm.length_eq, card_posRange]
    have h0 : σ[0]'(by omega) = k := by
      rw [first?_def, List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)),
        Option.some.injEq, List.head_eq_getElem] at hf; exact hf
    have hlt01 : k < σ[1]'(by omega) := by simpa [h0] using (isAltWord_def σ).mp halt 0 (by omega)
    have h1_ub : σ[1]'(by omega) ≤ n :=
      (mem_posRange_iff.mp ((hperm.mem_iff _).mp (List.getElem_mem (by omega)))).2
    rw [Finset.mem_coe, Finset.mem_Icc]; dsimp only
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; omega
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    congr 1; ext σ; simp only [Finset.mem_filter, mem_altPermsFirstSecond_iff]; constructor
    · rintro ⟨⟨hσ_alt, hf⟩, hdiff⟩
      obtain ⟨hperm, halt⟩ := mem_altPerms_iff.mp hσ_alt
      have hlen : σ.length = n := by rw [hperm.length_eq, card_posRange]
      have h0_eq : σ[0]? = some k := by rwa [← List.head?_eq_getElem?, ← first?_def]
      have h0_val : σ[0]'(by omega) = k := by
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h0_eq; exact h0_eq
      have hlt01 : k < σ[1]'(by omega) := by
        simpa [h0_val] using (isAltWord_def σ).mp halt 0 (by omega)
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdiff
      exact ⟨hσ_alt, h0_eq, by rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]; omega⟩
    · rintro ⟨hσ_alt, h0, h1⟩
      rw [first?_def, List.head?_eq_getElem?, h0, h1, Option.getD_some]
      exact ⟨⟨hσ_alt, rfl⟩, by omega⟩

/-- Bijective Entringer recurrence `E_{n,k} = E_{n,k+1} + E_{n-1,n-k}` for `2 ≤ n` and
`1 ≤ k < n`. -/
theorem entringer_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    entringer n k = entringer n (k + 1 : ℤ) + entringer (n - 1) ((n : ℤ) - k) := by
  rw [entringer_eq_sum_altPermsFirstSecond hn hkn.le,
    show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
    entringer_eq_sum_altPermsFirstSecond hn (by omega)]
  have hsplit : Finset.Icc 1 (n - k) = insert 1 (Finset.Icc 2 (n - k)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), lem_Alt hn le_rfl hk1,
    show ((n + 1 : ℤ) - (1 : ℕ) - (k : ℤ)) = (n : ℤ) - k by omega, Nat.add_comm]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi₂; omega)
    (fun j hj ↦ ⟨j + 1, by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun i hi ↦ ?_
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (gammaEquiv (Finset.mem_Icc.mp hi).1 hk1)

end RefinedAltAndEntringer

/-! ### 5. Bijection `δ = κ⁻¹ ∘ ν` and Proofs of Conjectures 1 and 2 -/

section DeltaAndConjectures

/-- Composite bijection `δ = κ⁻¹ ∘ ν : Alt_n → J_n` mapping alternating permutations to Jacobi
permutations. -/
def delta (n : ℕ) (σ : List ℕ) : List ℕ := kappaInv (nu n σ)

theorem delta_def (n : ℕ) (σ : List ℕ) : delta n σ = kappaInv (nu n σ) := by rw [delta]

/-- Explicit bijection `δ : altPerms n ≃ jacobiPermsN n`. -/
def deltaEquivJacobiPermsN (n : ℕ) :
    { σ : List ℕ // σ ∈ altPerms n } ≃ { w : List ℕ // w ∈ jacobiPermsN n } :=
  ((nuEquivEvenIncreasingTree n).trans
    (kappaEquivEvenIncreasingTree (posRange n) (fun _ hx ↦ (mem_posRange_iff.mp hx).1)).symm).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [jacobiPermsN_def])

@[simp] theorem deltaEquivJacobiPermsN_apply_coe (n : ℕ)
    (σ : { σ : List ℕ // σ ∈ altPerms n }) :
    (deltaEquivJacobiPermsN n σ).1 = delta n σ.1 := by simp [deltaEquivJacobiPermsN, delta_def]

@[simp] theorem deltaEquivJacobiPermsN_symm_apply_coe (n : ℕ)
    (w : { w : List ℕ // w ∈ jacobiPermsN n }) :
    ((deltaEquivJacobiPermsN n).symm w).1 = omegaInv n (muInv n (kappa w.1)) := by
  simp [deltaEquivJacobiPermsN]

/-- For `n ≥ 2` and `σ ∈ altPerms n`, `δ(σ) ∈ jacobiPermsN n` satisfies `last?(δ(σ)) = some σ[0]`
and `cpen?(n, δ(σ)) = some (σ[1] - σ[0])`. -/
theorem delta_stats {n : ℕ} (hn : 2 ≤ n) {σ : List ℕ} (hσ : σ ∈ altPerms n) :
    delta n σ ∈ jacobiPermsN n ∧
      ∃ hσlen : 2 ≤ σ.length,
        last? (delta n σ) = some σ[0] ∧ cpen? n (delta n σ) = some (σ[1] - σ[0]) := by
  have hd_mem : delta n σ ∈ jacobiPermsN n := by
    simpa only [deltaEquivJacobiPermsN_apply_coe] using (deltaEquivJacobiPermsN n ⟨σ, hσ⟩).2
  have hd_mem' : delta n σ ∈ jacobiPerms (posRange n) := by rwa [← jacobiPermsN_def]
  obtain ⟨heven_nu, hσ2, hf_nu, hs_nu⟩ := lem_comp hn hσ
  have hkap_delta : kappa (delta n σ) = nu n σ := by
    rw [delta_def]
    exact kappa_kappaInv (fun _ hx ↦ (mem_posRange_iff.mp hx).1)
      ((isEvenIncreasingTree_def _ _).mp heven_nu).1
  obtain ⟨_, hlast, hcpen⟩ := lem_kappa (S := posRange n)
    (fun _ hx ↦ (mem_posRange_iff.mp hx).1) (by rw [card_posRange]; exact hn) hd_mem'
  rw [hkap_delta, hf_nu] at hlast; rw [card_posRange, hkap_delta, hs_nu] at hcpen
  have hm := mem_altPerms_iff.mp hσ
  have halt0 : σ[0] < σ[1] := by simpa using (isAltWord_def σ).mp hm.2 0 (by omega)
  have h1_ub : σ[1] ≤ n :=
    (mem_posRange_iff.mp ((hm.1.mem_iff _).mp (List.getElem_mem (by omega)))).2
  exact ⟨hd_mem, hσ2, hlast, by rw [hcpen, Option.map_some, Option.some.injEq]; omega⟩

/-- Restricted bijection `δ` between `altPermsFirstSecond n i k` and Jacobi permutations of
`{1, ..., n}` with `cpen? n w = some i` and `last? w = some k` for `n ≥ 2`. -/
def deltaRefinedEquiv {n i k : ℕ} (hn : 2 ≤ n) :
    { σ : List ℕ // σ ∈ altPermsFirstSecond n i k } ≃
      { w : List ℕ // w ∈ (jacobiPermsN n).filter fun w ↦
          cpen? n w = some i ∧ last? w = some k } where
  toFun σ := ⟨delta n σ.1, by
    obtain ⟨hσ_alt, h0, h1⟩ := mem_altPermsFirstSecond_iff.mp σ.2
    obtain ⟨hd_mem, hσ2, hlast, hcpen⟩ := delta_stats hn hσ_alt
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h0 h1
    exact Finset.mem_filter.mpr ⟨hd_mem, by rw [hcpen, h0, h1]; congr 1; omega,
      hlast.trans (congrArg some h0)⟩⟩
  invFun w :=
    let σ := (deltaEquivJacobiPermsN n).symm ⟨w.1, (Finset.mem_filter.mp w.2).1⟩
    ⟨σ.1, by
      obtain ⟨hw_jac, hcpen, hlast⟩ := Finset.mem_filter.mp w.2
      have hdel : delta n σ.1 = w.1 := by
        simpa only [deltaEquivJacobiPermsN_apply_coe] using
          congrArg Subtype.val ((deltaEquivJacobiPermsN n).apply_symm_apply ⟨w.1, hw_jac⟩)
      obtain ⟨_, hσ2, hlast', hcpen'⟩ := delta_stats hn σ.2
      rw [hdel, hlast] at hlast'; rw [hdel, hcpen] at hcpen'
      have h0 : σ.1[0] = k := Option.some.inj hlast'.symm
      have hdiff : σ.1[1] - σ.1[0] = i := Option.some.inj hcpen'.symm
      have halt0 : σ.1[0] < σ.1[1] := by
        simpa using (isAltWord_def σ.1).mp (mem_altPerms_iff.mp σ.2).2 0 (by omega)
      exact mem_altPermsFirstSecond_iff.mpr ⟨σ.2,
        by rw [List.getElem?_eq_getElem (by omega), h0],
        by rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]; omega⟩⟩
  left_inv σ := Subtype.ext <| by
    have h := congrArg Subtype.val ((deltaEquivJacobiPermsN n).symm_apply_apply
      ⟨σ.1, (mem_altPermsFirstSecond_iff.mp σ.2).1⟩)
    rw [deltaEquivJacobiPermsN_symm_apply_coe, deltaEquivJacobiPermsN_apply_coe] at h
    dsimp only; rw [deltaEquivJacobiPermsN_symm_apply_coe]; exact h
  right_inv w := Subtype.ext <| by
    have h := congrArg Subtype.val ((deltaEquivJacobiPermsN n).apply_symm_apply
      ⟨w.1, (Finset.mem_filter.mp w.2).1⟩)
    rw [deltaEquivJacobiPermsN_apply_coe, deltaEquivJacobiPermsN_symm_apply_coe] at h
    dsimp only; rw [deltaEquivJacobiPermsN_symm_apply_coe]; exact h

@[simp] theorem deltaRefinedEquiv_apply_coe {n i k : ℕ} (hn : 2 ≤ n)
    (σ : { σ : List ℕ // σ ∈ altPermsFirstSecond n i k }) :
    (deltaRefinedEquiv hn σ).1 = delta n σ.1 := by rw [deltaRefinedEquiv]; rfl

@[simp] theorem deltaRefinedEquiv_symm_apply_coe {n i k : ℕ} (hn : 2 ≤ n)
    (w : { w : List ℕ // w ∈ (jacobiPermsN n).filter fun w ↦
        cpen? n w = some i ∧ last? w = some k }) :
    ((deltaRefinedEquiv hn).symm w).1 = omegaInv n (muInv n (kappa w.1)) := by
  rw [deltaRefinedEquiv]; dsimp only; exact deltaEquivJacobiPermsN_symm_apply_coe n _

/-- Joint distribution of `(cpen, last)` on `jacobiPermsN n`: for all `n ≥ 2` and `i, k ≥ 1`,
`jCpenLast n i k = entringer (n - 1) (n + 1 - i - k)`. -/
theorem conjecture_2 {n i k : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hk : 1 ≤ k) :
    jCpenLast n i k = entringer (n - 1) ((n + 1 : ℤ) - i - k) := by
  rw [jCpenLast_def, ← lem_Alt hn hi hk, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (deltaRefinedEquiv hn).symm

/-- Symmetry of the joint distribution `(cpen, last)` on `jacobiPermsN n` for `n ≥ 2` and
`i, k ≥ 1`. -/
theorem jCpenLast_symm {n i k : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hk : 1 ≤ k) :
    jCpenLast n i k = jCpenLast n k i := by
  rw [conjecture_2 hn hi hk, conjecture_2 hn hk hi]; congr 1; ring

/-- Equidistribution of the first entry on alternating permutations with the last entry on Jacobi
permutations: `entringer n k = jLast n k` for all `n, k : ℕ`. -/
theorem eq_J_last_left (n k : ℕ) : entringer n k = jLast n k := by
  rcases n with _ | _ | m
  · rw [entringer_zero, jLast_def, jacobiPermsN_zero_eq, Finset.filter_singleton]; simp
  · rw [jLast_def, base_perms_eval.1, Finset.filter_singleton]
    rcases k with _ | _ | r
    · simp [entringer_nonpos]
    · decide
    · rw [entringer_gt (by omega)]; simp
  · have hn : 2 ≤ m + 2 := by omega
    rw [entringer_nat_eq_card_first, jLast_def]
    refine Finset.card_bij (fun σ _ ↦ delta (m + 2) σ) (fun σ hσ ↦ ?_)
      (fun σ₁ hσ₁ σ₂ hσ₂ h ↦ ?_) (fun w hw ↦ ?_)
    · obtain ⟨hσ_alt, hf⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hd_mem, hσ2, hlast, _⟩ := delta_stats hn hσ_alt
      rw [first?_def, List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)),
        Option.some.injEq, List.head_eq_getElem] at hf
      exact Finset.mem_filter.mpr ⟨hd_mem, hlast.trans (congrArg some hf)⟩
    · have heq : deltaEquivJacobiPermsN (m + 2) ⟨σ₁, (Finset.mem_filter.mp hσ₁).1⟩ =
          deltaEquivJacobiPermsN (m + 2) ⟨σ₂, (Finset.mem_filter.mp hσ₂).1⟩ :=
        Subtype.ext (by simpa only [deltaEquivJacobiPermsN_apply_coe] using h)
      exact congrArg Subtype.val ((deltaEquivJacobiPermsN (m + 2)).injective heq)
    · obtain ⟨hw_jac, hlast⟩ := Finset.mem_filter.mp hw
      let σ := (deltaEquivJacobiPermsN (m + 2)).symm ⟨w, hw_jac⟩
      have hdel : delta (m + 2) σ.1 = w := by
        simpa only [deltaEquivJacobiPermsN_apply_coe] using
          congrArg Subtype.val ((deltaEquivJacobiPermsN (m + 2)).apply_symm_apply ⟨w, hw_jac⟩)
      obtain ⟨_, hσ2, hlast', _⟩ := delta_stats hn σ.2; rw [hdel, hlast] at hlast'
      refine ⟨σ.1, Finset.mem_filter.mpr ⟨σ.2, ?_⟩, hdel⟩
      rw [first?_def, List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)),
        List.head_eq_getElem]; exact hlast'.symm

private theorem card_filter_option_fiberwise {S : Finset (List ℕ)}
    (p : List ℕ → Prop) [DecidablePred p] (g : List ℕ → Option ℕ) {n : ℕ}
    (hg : ∀ w ∈ S, ∃ v ∈ Finset.Icc 1 n, g w = some v) :
    ((S.filter p).card) = ∑ i ∈ Finset.Icc 1 n, (S.filter fun w ↦ p w ∧ g w = some i).card := by
  refine (Finset.card_eq_sum_card_fiberwise
    (f := fun w ↦ (g w).getD 0) (t := Finset.Icc 1 n) fun w hw ↦ ?_).trans ?_
  · obtain ⟨v, hv, hgw⟩ := hg w (Finset.mem_filter.mp hw).1
    rw [Finset.mem_coe]; dsimp only; rwa [hgw, Option.getD_some]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext w; simp only [Finset.mem_filter, and_assoc]
    refine and_congr_right fun hwS ↦ and_congr_right fun _ ↦ ?_
    obtain ⟨v, _, hgw⟩ := hg w hwS; rw [hgw]; simp

/-- Equidistribution of `cpen` on Jacobi permutations with the Entringer numbers: for all `n ≥ 2`
and `k ≥ 1`, `jCpen n k = entringer n k`. -/
theorem conjecture_1 {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    jCpen n k = entringer n k := by
  have hlast_mem : ∀ w ∈ jacobiPermsN n, ∃ v ∈ Finset.Icc 1 n, last? w = some v := fun w hw ↦ by
    have hperm := (mem_jacobiPermsN_iff.mp hw).1
    have hwne : w ≠ [] := List.ne_nil_of_length_pos (by rw [hperm.length_eq, card_posRange]; omega)
    exact ⟨w.getLast hwne, posRange_def n ▸ (hperm.mem_iff _).mp (List.getLast_mem hwne),
      by rw [last?_def, List.getLast?_eq_some_getLast hwne]⟩
  have hcpen_mem : ∀ w ∈ jacobiPermsN n, ∃ v ∈ Finset.Icc 1 n, cpen? n w = some v := fun w hw ↦ by
    have hperm := (mem_jacobiPermsN_iff.mp hw).1
    have hw2 : 2 ≤ w.length := by rw [hperm.length_eq, card_posRange]; exact hn
    obtain ⟨hp1, hpn⟩ :=
      mem_posRange_iff.mp ((hperm.mem_iff w[w.length - 2]).mp (List.getElem_mem (by omega)))
    exact ⟨cpen n w hw2, Finset.mem_Icc.mpr ⟨by rw [cpen_def]; omega, by rw [cpen_def]; omega⟩,
      by simp [cpen?_def, hw2]⟩
  rw [eq_J_last_left, jCpen_def, jLast_def, card_filter_option_fiberwise _ last? hlast_mem,
    card_filter_option_fiberwise _ (cpen? n) hcpen_mem]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 : ((jacobiPermsN n).filter fun w ↦ cpen? n w = some k ∧ last? w = some i).card =
      jCpenLast n k i := by rw [jCpenLast_def]
  have h2 : ((jacobiPermsN n).filter fun w ↦ last? w = some k ∧ cpen? n w = some i).card =
      jCpenLast n i k := by rw [jCpenLast_def]; congr 1; ext w; simp [and_comm]
  rw [h1, h2, jCpenLast_symm hn hk (Finset.mem_Icc.mp hi).1]

/-- For every `n : ℕ`, the number of Jacobi permutations of `{1, ..., n}` equals the Euler zigzag
number `Nat.eulerZigzag n`. -/
theorem card_jacobiPermsN_eq_eulerZigzag (n : ℕ) :
    (jacobiPermsN n).card = Nat.eulerZigzag n := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (deltaEquivJacobiPermsN n), Fintype.card_coe,
    card_altPerms]

end DeltaAndConjectures

end Papers.arxiv_2608_11771
