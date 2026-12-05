module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Brignall, "Hereditary pattern-free
   classes are not always 2-wqo", arXiv:2607.22921 (v1), https://arxiv.org/abs/2607.22921v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_22921.Widdershins
public import Papers.arxiv_2607_22921.NotTwoWqo

/-!
# Pattern-Freeness of the Widdershins Age $\mathcal{C} = \mathrm{Age}(W_\infty)$

Formalizes the main proof of `arXiv:2607.22921v1`
(`2wqo-pattern.tex`):

1. **Clean patterns in $W_\infty$**: `IsCleanEmbeddedPattern` requires every vertical layer
   `patternLayer m j` to map wholly into `WiddershinsVertex.uSet` or wholly into
   `WiddershinsVertex.vSet`.
2. **Interval propagation**: for $m \ge 3$ and consecutive layers $L_j, L_{j+1}$ of a clean
   $(m, r)$-pattern embedded in $W_\infty$:
   - $L_j$ and $L_{j+1}$ lie in opposite parts (`clean_consecutive_layers_opposite_parts`),
   - the inter-layer adjacency relation is a half-graph relation in $\{<, \le, >, \ge\}$
     (`clean_consecutive_layers_isHalfGraphRel`),
   - any interval $I$ containing at least $k$ vertices of $L_j$ satisfies that $I^+$ contains at
     least $k - 1$ vertices of $L_{j+1}$ (`clean_consecutive_layers_interval_propagation`).
3. **Main theorem**: deleting at most one exceptional row per layer turns any $(14, 4)$-pattern in
   $W_\infty$ into a clean $(10, 4)$-pattern (`exists_clean_subpattern_of_embedding`), whose first
   and fourth layers yield a contradiction via three interval expansions and order adjacency
   (`not_isCleanEmbeddedPattern_ten_four`). Hence `widdershinsClass` is $(14, 4)$-pattern-free
   (`widdershinsClass_isPatternFreeAt_fourteen_four`), pattern-free
   (`widdershinsClass_isPatternFree`), hereditary, and not `2`-wqo
   (`widdershinsClass_hereditary_patternFree_not_isTwoWqo`), witnessed non-trivially on $W_4$
   (`finWiddershinsGraph_four_witness`).

## Main declarations

- `Papers.arxiv_2607_22921.IsCleanEmbeddedPattern`,
  `Papers.arxiv_2607_22921.isCleanEmbeddedPattern_def`,
  `Papers.arxiv_2607_22921.isCleanEmbeddedPattern_iff`.
- `Papers.arxiv_2607_22921.clean_consecutive_layers_opposite_parts`,
  `Papers.arxiv_2607_22921.clean_consecutive_layers_isHalfGraphRel`,
  `Papers.arxiv_2607_22921.clean_consecutive_layers_interval_propagation`,
  `Papers.arxiv_2607_22921.lemma_interval_propagation`.
- `Papers.arxiv_2607_22921.exists_clean_subpattern_of_embedding`,
  `Papers.arxiv_2607_22921.not_isCleanEmbeddedPattern_ten_four`,
  `Papers.arxiv_2607_22921.widdershinsGraph_isPatternFreeAt_fourteen_four`,
  `Papers.arxiv_2607_22921.widdershinsClass_isPatternFreeAt_fourteen_four`,
  `Papers.arxiv_2607_22921.widdershinsClass_isPatternFree`,
  `Papers.arxiv_2607_22921.widdershinsClass_hereditary_patternFree_not_isTwoWqo`,
  `Papers.arxiv_2607_22921.finWiddershinsGraph_four_witness`.

## Source correspondence

Corresponds to `2wqo-pattern.tex` (`arXiv:2607.22921v1`):
- Lines 299–300 (clean pattern definition): `IsCleanEmbeddedPattern`.
- Lines 302–335:
  `clean_consecutive_layers_opposite_parts`, `clean_consecutive_layers_isHalfGraphRel`,
  `clean_consecutive_layers_interval_propagation`, `lemma_interval_propagation`.
- Lines 264–266 and 337–381 (`\label{thm:main}` and proof):
  `exists_clean_subpattern_of_embedding`, `not_isCleanEmbeddedPattern_ten_four`,
  `widdershinsGraph_isPatternFreeAt_fourteen_four`,
  `widdershinsClass_isPatternFreeAt_fourteen_four`, `widdershinsClass_isPatternFree`,
  `widdershinsClass_hereditary_patternFree_not_isTwoWqo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_22921

open SimpleGraph

/-! ### 1. Clean Embedded Patterns and Interval Propagation -/

section CleanAndIntervalPropagation

/-- A pattern `P : SimpleGraph (Fin m × Fin r)` embedded into `widdershinsGraph` via
`f : P ↪g widdershinsGraph` is **clean** if `P` is an `(m, r)`-pattern and the image of each
vertical layer `patternLayer m j` lies wholly inside `WiddershinsVertex.uSet` or wholly inside
`WiddershinsVertex.vSet`. -/
@[expose] def IsCleanEmbeddedPattern {m r : ℕ} {P : SimpleGraph (Fin m × Fin r)}
    (f : P ↪g widdershinsGraph) : Prop :=
  P.IsPattern ∧
    ∀ j : Fin r, f '' patternLayer m j ⊆ WiddershinsVertex.uSet ∨
      f '' patternLayer m j ⊆ WiddershinsVertex.vSet

/-- Definitional unfolding of `IsCleanEmbeddedPattern`. -/
lemma isCleanEmbeddedPattern_def {m r : ℕ} {P : SimpleGraph (Fin m × Fin r)}
    (f : P ↪g widdershinsGraph) :
    IsCleanEmbeddedPattern f =
      (P.IsPattern ∧
        ∀ j : Fin r, f '' patternLayer m j ⊆ WiddershinsVertex.uSet ∨
          f '' patternLayer m j ⊆ WiddershinsVertex.vSet) := rfl

/-- Pointwise row-index characterization of `IsCleanEmbeddedPattern`. -/
@[simp, grind =]
lemma isCleanEmbeddedPattern_iff {m r : ℕ} {P : SimpleGraph (Fin m × Fin r)}
    {f : P ↪g widdershinsGraph} :
    IsCleanEmbeddedPattern f ↔
      P.IsPattern ∧
        ∀ j : Fin r, (∀ i : Fin m, f (i, j) ∈ WiddershinsVertex.uSet) ∨
          (∀ i : Fin m, f (i, j) ∈ WiddershinsVertex.vSet) := by
  rw [isCleanEmbeddedPattern_def]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  constructor <;> rintro (h | h)
  · exact Or.inl fun i ↦ h ⟨(i, j), rfl, rfl⟩
  · exact Or.inr fun i ↦ h ⟨(i, j), rfl, rfl⟩
  · exact Or.inl <| Set.image_subset_iff.mpr fun p hp ↦ by
      obtain rfl : p.2 = j := hp
      exact h p.1
  · exact Or.inr <| Set.image_subset_iff.mpr fun p hp ↦ by
      obtain rfl : p.2 = j := hp
      exact h p.1

/-- Part (1) of interval propagation: for `m ≥ 3`, consecutive layers `j` and `j'` of a clean
`(m, r)`-pattern embedded in `widdershinsGraph` lie in opposite parts (`uSet` and `vSet`). -/
theorem clean_consecutive_layers_opposite_parts {m r : ℕ} (hm : 3 ≤ m)
    {P : SimpleGraph (Fin m × Fin r)} {f : P ↪g widdershinsGraph}
    (hclean : IsCleanEmbeddedPattern f) {j j' : Fin r} (hjj' : j'.1 = j.1 + 1) :
    (f '' patternLayer m j ⊆ WiddershinsVertex.uSet ∧
        f '' patternLayer m j' ⊆ WiddershinsVertex.vSet) ∨
      (f '' patternLayer m j ⊆ WiddershinsVertex.vSet ∧
        f '' patternLayer m j' ⊆ WiddershinsVertex.uSet) := by
  have hm2 : 2 ≤ m := by omega
  rcases hclean.2 j with hjU | hjV <;> rcases hclean.2 j' with hj'U | hj'V
  · exfalso
    refine hclean.1.not_isAntiCompleteBetween_of_succ hm2 hjj' ?_
    refine isAntiCompleteBetween_iff.mpr fun p hp q hq hadj ↦ ?_
    have hne_pq : p ≠ q := fun h ↦ by
      have h1 : p.2 = j := hp
      have h2 : q.2 = j' := hq
      have hval := congrArg Fin.val (h1.symm.trans ((congrArg Prod.snd h).trans h2))
      omega
    exact isIndepSet_widdershinsGraph_uSet (hjU ⟨p, hp, rfl⟩) (hj'U ⟨q, hq, rfl⟩)
      (f.injective.ne hne_pq) (f.map_rel_iff.mpr hadj)
  · exact Or.inl ⟨hjU, hj'V⟩
  · exact Or.inr ⟨hjV, hj'U⟩
  · exfalso
    refine hclean.1.not_isCompleteBetween_of_succ hm2 hjj' ?_
    intro p hp q hq
    have hne_pq : p ≠ q := fun h ↦ by
      have h1 : p.2 = j := hp
      have h2 : q.2 = j' := hq
      have hval := congrArg Fin.val (h1.symm.trans ((congrArg Prod.snd h).trans h2))
      omega
    exact f.map_rel_iff.mp (isClique_widdershinsGraph_vSet (hjV ⟨p, hp, rfl⟩)
      (hj'V ⟨q, hq, rfl⟩) (f.injective.ne hne_pq))

private lemma exists_three_ordered_of_injective {m : ℕ} (hm : 3 ≤ m)
    {g : Fin m → WiddershinsVertex} (hg : Function.Injective g) :
    ∃ a b c : Fin m, g a < g b ∧ g b < g c := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  have h01 : g i₀ ≠ g i₁ := hg.ne fun h ↦ by
    have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have h02 : g i₀ ≠ g i₂ := hg.ne fun h ↦ by
    have := congrArg Fin.val h; dsimp [i₀, i₂] at this; omega
  have h12 : g i₁ ≠ g i₂ := hg.ne fun h ↦ by
    have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
  rcases lt_or_gt_of_ne h01 with hlt01 | hgt01
  · rcases lt_or_gt_of_ne h12 with hlt12 | hgt12
    · exact ⟨i₀, i₁, i₂, hlt01, hlt12⟩
    · rcases lt_or_gt_of_ne h02 with hlt02 | hgt02
      · exact ⟨i₀, i₂, i₁, hlt02, hgt12⟩
      · exact ⟨i₂, i₀, i₁, hgt02, hlt01⟩
  · rcases lt_or_gt_of_ne h02 with hlt02 | hgt02
    · exact ⟨i₁, i₀, i₂, hgt01, hlt02⟩
    · rcases lt_or_gt_of_ne h12 with hlt12 | hgt12
      · exact ⟨i₁, i₂, i₀, hlt12, hgt02⟩
      · exact ⟨i₂, i₁, i₀, hgt12, hgt01⟩

/-- Part (2) of interval propagation: for `m ≥ 3`, the inter-layer adjacency relation between
consecutive layers `j` and `j'` of a clean `(m, r)`-pattern embedded in `widdershinsGraph` is a
half-graph relation (`<`, `≤`, `>`, or `≥`). -/
theorem clean_consecutive_layers_isHalfGraphRel {m r : ℕ} (hm : 3 ≤ m)
    {P : SimpleGraph (Fin m × Fin r)} {f : P ↪g widdershinsGraph}
    (hclean : IsCleanEmbeddedPattern f) {j j' : Fin r} (hjj' : j'.1 = j.1 + 1) :
    IsHalfGraphRel (P.patternAdjBetween j j') := by
  have hginj : Function.Injective (fun i : Fin m ↦ f (i, j)) := fun i₁ i₂ h ↦
    (Prod.mk.inj (f.injective h)).1
  obtain ⟨a, b, c, hab, hbc⟩ := exists_three_ordered_of_injective hm hginj
  have hac : a ≠ c := fun h ↦ by
    subst h
    exact lt_asymm hab hbc
  rcases clean_consecutive_layers_opposite_parts hm hclean hjj' with ⟨hjU, hj'V⟩ | ⟨hjV, hj'U⟩
  · have hsub_w := widdershinsGraph_neighborSet_inter_vSet_subset_of_lt_lt hab hbc
      (hjU ⟨(a, j), rfl, rfl⟩) (hjU ⟨(b, j), rfl, rfl⟩) (hjU ⟨(c, j), rfl, rfl⟩)
    refine hclean.1.isHalfGraphRel_of_neighborSet_subset hjj' hac (Or.inr fun p hp ↦ ?_)
    have hmem : f p ∈ widdershinsGraph.neighborSet (f (c, j)) ∩ WiddershinsVertex.vSet :=
      ⟨f.map_rel_iff.mpr hp.1, hj'V ⟨p, hp.2, rfl⟩⟩
    exact ⟨f.map_rel_iff.mp (hsub_w hmem).1, hp.2⟩
  · have hsub_w := widdershinsGraph_neighborSet_inter_uSet_subset_of_lt_lt hab hbc
      (hjV ⟨(a, j), rfl, rfl⟩) (hjV ⟨(b, j), rfl, rfl⟩) (hjV ⟨(c, j), rfl, rfl⟩)
    refine hclean.1.isHalfGraphRel_of_neighborSet_subset hjj' hac (Or.inl fun p hp ↦ ?_)
    have hmem : f p ∈ widdershinsGraph.neighborSet (f (a, j)) ∩ WiddershinsVertex.uSet :=
      ⟨f.map_rel_iff.mpr hp.1, hj'U ⟨p, hp.2, rfl⟩⟩
    exact ⟨f.map_rel_iff.mp (hsub_w hmem).1, hp.2⟩

/-- Part (3) of interval propagation: for `m ≥ 3` and consecutive layers `j, j'` of a clean
`(m, r)`-pattern embedded in `widdershinsGraph`, if an order-connected interval `I` contains at
least `k` vertices of `f '' patternLayer m j`, then `intervalExpand I` contains at least `k - 1`
vertices of `f '' patternLayer m j'`. -/
theorem clean_consecutive_layers_interval_propagation {m r : ℕ} (hm : 3 ≤ m)
    {P : SimpleGraph (Fin m × Fin r)} {f : P ↪g widdershinsGraph}
    (hclean : IsCleanEmbeddedPattern f) {j j' : Fin r} (hjj' : j'.1 = j.1 + 1)
    {I : Set WiddershinsVertex} (hI : I.OrdConnected) {k : ℕ}
    (hk : k ≤ (I ∩ f '' patternLayer m j).ncard) :
    k - 1 ≤ (WiddershinsVertex.intervalExpand I ∩ f '' patternLayer m j').ncard := by
  classical
  cases k with
  | zero => exact Nat.zero_le _
  | succ k' =>
    have hk1 : 1 ≤ k' + 1 := Nat.succ_pos k'
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ f (i, j) ∈ I
    have hinj : Set.InjOn (fun i : Fin m ↦ f (i, j)) (S : Set (Fin m)) := fun i₁ _ i₂ _ h ↦
      (Prod.mk.inj (f.injective h)).1
    have himg : ((S.image fun i : Fin m ↦ f (i, j) : Finset WiddershinsVertex) :
        Set WiddershinsVertex) = I ∩ f '' patternLayer m j := by
      ext w
      rw [Finset.coe_image, Set.mem_image]
      constructor
      · rintro ⟨i, hiS, rfl⟩
        rw [Finset.mem_coe, Finset.mem_filter] at hiS
        exact ⟨hiS.2, ⟨(i, j), rfl, rfl⟩⟩
      · rintro ⟨hwI, ⟨p, hpL, rfl⟩⟩
        obtain rfl : p.2 = j := hpL
        exact ⟨p.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwI⟩), rfl⟩
    have hScard : k' + 1 ≤ S.card := by
      rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset, himg]
      exact hk
    have hhalf := clean_consecutive_layers_isHalfGraphRel hm hclean hjj'
    obtain ⟨a, haS, b, hbS, _, hdiff⟩ :=
      hhalf.exists_neighborSet_inter_patternLayer_sdiff_natCard_ge hk1 hScard
    let A : Set (Fin m × Fin r) := P.neighborSet (a, j) ∩ patternLayer m j'
    let B : Set (Fin m × Fin r) := P.neighborSet (b, j) ∩ patternLayer m j'
    have hsub : f '' (B \ A) ⊆ WiddershinsVertex.intervalExpand I ∩ f '' patternLayer m j' := by
      rintro _ ⟨p, ⟨⟨hpB, hpL⟩, hpA⟩, rfl⟩
      have hna : ¬ P.Adj (a, j) p := fun hadj ↦ hpA ⟨hadj, hpL⟩
      have hne_ab : a ≠ b := by
        intro hab
        subst hab
        exact hna hpB
      have hne_fab : f (a, j) ≠ f (b, j) := f.injective.ne fun h ↦
        hne_ab (Prod.mk.inj h).1
      have haI : f (a, j) ∈ I := (Finset.mem_filter.mp haS).2
      have hbI : f (b, j) ∈ I := (Finset.mem_filter.mp hbS).2
      have hsame :
          (f (a, j) ∈ WiddershinsVertex.uSet ∧ f (b, j) ∈ WiddershinsVertex.uSet) ∨
            (f (a, j) ∈ WiddershinsVertex.vSet ∧ f (b, j) ∈ WiddershinsVertex.vSet) := by
        rcases hclean.2 j with hjU | hjV
        · exact Or.inl ⟨hjU ⟨(a, j), rfl, rfl⟩, hjU ⟨(b, j), rfl, rfl⟩⟩
        · exact Or.inr ⟨hjV ⟨(a, j), rfl, rfl⟩, hjV ⟨(b, j), rfl, rfl⟩⟩
      have hxor : Xor (widdershinsGraph.Adj (f p) (f (a, j)))
          (widdershinsGraph.Adj (f p) (f (b, j))) := by
        refine Or.inr ⟨?_, ?_⟩
        · rw [widdershinsGraph.adj_comm]
          exact f.map_rel_iff.mpr hpB
        · rw [widdershinsGraph.adj_comm]
          exact fun hadj ↦ hna (f.map_rel_iff.mp hadj)
      exact ⟨mem_intervalExpand_of_adj_xor hI hne_fab haI hbI hsame hxor, ⟨p, hpL, rfl⟩⟩
    have hfin_target : (WiddershinsVertex.intervalExpand I ∩ f '' patternLayer m j').Finite :=
      ((Set.toFinite (patternLayer m j')).image f).inter_of_right _
    have hcard_img : (B \ A).ncard = (f '' (B \ A)).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_image_of_injective f.injective (B \ A)).symm
    have hle1 : (k' + 1) - 1 ≤ (B \ A).ncard := by
      rw [← Nat.card_coe_set_eq]
      exact hdiff
    exact hle1.trans (hcard_img ▸ Set.ncard_le_ncard hsub hfin_target)

/-- Combined interval-propagation lemma: for `m ≥ 3` and consecutive layers `L_j, L_{j+1}` of
a clean `(m, r)`-pattern in $W_\infty$, (1) `L_j` and `L_{j+1}` lie in opposite parts, (2) the
inter-layer adjacency is a half-graph relation, and (3) any interval `I` with at least `k` vertices
in `L_j` expands to `I^+` with at least `k - 1` vertices in `L_{j+1}`. -/
theorem lemma_interval_propagation {m r : ℕ} (hm : 3 ≤ m)
    {P : SimpleGraph (Fin m × Fin r)} {f : P ↪g widdershinsGraph}
    (hclean : IsCleanEmbeddedPattern f) {j j' : Fin r} (hjj' : j'.1 = j.1 + 1) :
    ((f '' patternLayer m j ⊆ WiddershinsVertex.uSet ∧
        f '' patternLayer m j' ⊆ WiddershinsVertex.vSet) ∨
      (f '' patternLayer m j ⊆ WiddershinsVertex.vSet ∧
        f '' patternLayer m j' ⊆ WiddershinsVertex.uSet)) ∧
      IsHalfGraphRel (P.patternAdjBetween j j') ∧
      ∀ (I : Set WiddershinsVertex), I.OrdConnected → ∀ k : ℕ,
        k ≤ (I ∩ f '' patternLayer m j).ncard →
        k - 1 ≤ (WiddershinsVertex.intervalExpand I ∩ f '' patternLayer m j').ncard :=
  ⟨clean_consecutive_layers_opposite_parts hm hclean hjj',
    clean_consecutive_layers_isHalfGraphRel hm hclean hjj',
    fun _ hI _ hk ↦ clean_consecutive_layers_interval_propagation hm hclean hjj' hI hk⟩

end CleanAndIntervalPropagation

/-! ### 2. Cleaning $(14, 4)$-Patterns and Main Theorem -/

section MainTheorem

private noncomputable def badRowsAt (P : SimpleGraph (Fin 14 × Fin 4))
    (f : P ↪g widdershinsGraph) (j : Fin 4) : Finset (Fin 14) := by
  classical
  exact if P.IsClique (patternLayer 14 j) then
    Finset.univ.filter fun i : Fin 14 ↦ f (i, j) ∈ WiddershinsVertex.uSet
  else
    Finset.univ.filter fun i : Fin 14 ↦ f (i, j) ∈ WiddershinsVertex.vSet

private lemma badRowsAt_card_le_one {P : SimpleGraph (Fin 14 × Fin 4)} (hP : P.IsPattern)
    (f : P ↪g widdershinsGraph) (j : Fin 4) : (badRowsAt P f j).card ≤ 1 := by
  classical
  dsimp only [badRowsAt]
  split_ifs with hcl
  · refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    rw [Finset.mem_filter] at hi₁ hi₂
    have hcl_img : widdershinsGraph.IsClique (f '' patternLayer 14 j) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      exact f.map_rel_iff.mpr (hcl hp hq fun h ↦ hpq (congrArg f h))
    have hsub := subsingleton_inter_uSet_of_isClique hcl_img
    have hfeq := hsub ⟨⟨(i₁, j), rfl, rfl⟩, hi₁.2⟩ ⟨⟨(i₂, j), rfl, rfl⟩, hi₂.2⟩
    exact (Prod.mk.inj (f.injective hfeq)).1
  · refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    rw [Finset.mem_filter] at hi₁ hi₂
    have hind : P.IsIndepSet (patternLayer 14 j) := (hP.layer_clique_or_indep j).resolve_left hcl
    have hind_img : widdershinsGraph.IsIndepSet (f '' patternLayer 14 j) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq hadj
      exact hind hp hq (fun h ↦ hpq (congrArg f h)) (f.map_rel_iff.mp hadj)
    have hsub := subsingleton_inter_vSet_of_isIndepSet hind_img
    have hfeq := hsub ⟨⟨(i₁, j), rfl, rfl⟩, hi₁.2⟩ ⟨⟨(i₂, j), rfl, rfl⟩, hi₂.2⟩
    exact (Prod.mk.inj (f.injective hfeq)).1

/-- Deleting at most one exceptional row from each of the four layers of a `(14, 4)`-pattern
embedded in `widdershinsGraph` yields a strictly increasing row embedding `σ : Fin 10 ↪o Fin 14`
whose pullback is a clean `(10, 4)`-pattern in `widdershinsGraph`. -/
theorem exists_clean_subpattern_of_embedding {P : SimpleGraph (Fin 14 × Fin 4)}
    (hP : P.IsPattern) (f : P ↪g widdershinsGraph) :
    ∃ σ : Fin 10 ↪o Fin 14, IsCleanEmbeddedPattern (f.comp (P.subpatternRowsEmbedding σ)) := by
  classical
  let bad : Finset (Fin 14) := Finset.univ.biUnion (badRowsAt P f)
  have hbad_card : bad.card ≤ 4 := by
    have h1 : bad.card ≤ ∑ j : Fin 4, (badRowsAt P f j).card := Finset.card_biUnion_le
    have h2 : (∑ j : Fin 4, (badRowsAt P f j).card) ≤ ∑ _j : Fin 4, 1 :=
      Finset.sum_le_sum fun j _ ↦ badRowsAt_card_le_one hP f j
    have h3 : (∑ _j : Fin 4, 1) = 4 := by simp
    omega
  let good : Finset (Fin 14) := Finset.univ \ bad
  have hgood_card : 10 ≤ good.card := by
    rw [Finset.card_sdiff]
    have huniv : (Finset.univ : Finset (Fin 14)).card = 14 := by simp
    have hinter : (bad ∩ Finset.univ).card ≤ 4 := by simpa using hbad_card
    omega
  let σ : Fin 10 ↪o Fin 14 := (Fin.castLEOrderEmb hgood_card).trans (good.orderEmbOfFin rfl)
  refine ⟨σ, ?_⟩
  rw [isCleanEmbeddedPattern_iff]
  refine ⟨hP.subpatternRows σ, fun j ↦ ?_⟩
  by_cases hcl : P.IsClique (patternLayer 14 j)
  · refine Or.inr fun i ↦ ?_
    have hmem : σ i ∈ good := Finset.orderEmbOfFin_mem good rfl (Fin.castLEOrderEmb hgood_card i)
    have hnbad : σ i ∉ badRowsAt P f j := fun h ↦
      (Finset.mem_sdiff.mp hmem).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)
    have hnu : f (σ i, j) ∉ WiddershinsVertex.uSet := by
      intro hu
      apply hnbad
      simp only [badRowsAt, hcl, ↓reduceIte, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hu⟩
    exact (WiddershinsVertex.mem_vSet_iff_notMem_uSet _).mpr hnu
  · refine Or.inl fun i ↦ ?_
    have hmem : σ i ∈ good := Finset.orderEmbOfFin_mem good rfl (Fin.castLEOrderEmb hgood_card i)
    have hnbad : σ i ∉ badRowsAt P f j := fun h ↦
      (Finset.mem_sdiff.mp hmem).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)
    have hnv : f (σ i, j) ∉ WiddershinsVertex.vSet := by
      intro hv
      apply hnbad
      simp only [badRowsAt, hcl, ↓reduceIte, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hv⟩
    exact (WiddershinsVertex.mem_uSet_iff_notMem_vSet _).mpr hnv

private lemma exists_extremal_layer0_Icc {P : SimpleGraph (Fin 10 × Fin 4)}
    (f : P ↪g widdershinsGraph) :
    ∃ a b : WiddershinsVertex, a ≤ b ∧
      a ∈ f '' patternLayer 10 0 ∧ b ∈ f '' patternLayer 10 0 ∧
      10 ≤ (Set.Icc a b ∩ f '' patternLayer 10 0).ncard := by
  classical
  let S₀ : Set WiddershinsVertex := f '' patternLayer 10 0
  let F₀ : Finset WiddershinsVertex := Finset.univ.image fun i : Fin 10 ↦ f (i, 0)
  have hF₀_inj : Set.InjOn (fun i : Fin 10 ↦ f (i, 0)) (Finset.univ : Finset (Fin 10)) :=
    fun i₁ _ i₂ _ h ↦ (Prod.mk.inj (f.injective h)).1
  have hF₀_card : F₀.card = 10 := by
    rw [Finset.card_image_of_injOn hF₀_inj, Finset.card_univ, Fintype.card_fin]
  have hF₀_ne : F₀.Nonempty := Finset.card_pos.mp (by omega)
  have hF₀_coe : (F₀ : Set WiddershinsVertex) = S₀ := by
    ext x
    simp only [F₀, S₀, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Set.mem_image, mem_patternLayer_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(i, 0), rfl, rfl⟩
    · rintro ⟨⟨i, j⟩, hj, rfl⟩
      obtain rfl : j = 0 := hj
      exact ⟨i, rfl⟩
  have hsub : S₀ ⊆ Set.Icc (F₀.min' hF₀_ne) (F₀.max' hF₀_ne) := by
    intro x hx
    rw [← hF₀_coe, Finset.mem_coe] at hx
    exact ⟨F₀.min'_le x hx, F₀.le_max' x hx⟩
  refine ⟨F₀.min' hF₀_ne, F₀.max' hF₀_ne,
    F₀.min'_le (F₀.max' hF₀_ne) (F₀.max'_mem hF₀_ne), ?_, ?_, ?_⟩
  · change F₀.min' hF₀_ne ∈ S₀
    rw [← hF₀_coe, Finset.mem_coe]
    exact F₀.min'_mem hF₀_ne
  · change F₀.max' hF₀_ne ∈ S₀
    rw [← hF₀_coe, Finset.mem_coe]
    exact F₀.max'_mem hF₀_ne
  · change 10 ≤ (Set.Icc (F₀.min' hF₀_ne) (F₀.max' hF₀_ne) ∩ S₀).ncard
    rw [Set.inter_eq_right.mpr hsub, ← hF₀_coe, Set.ncard_coe_finset]
    omega

private lemma opp_parts_layer0_layer3 {P : SimpleGraph (Fin 10 × Fin 4)}
    {f : P ↪g widdershinsGraph} (hclean : IsCleanEmbeddedPattern f) :
    (f '' patternLayer 10 0 ⊆ WiddershinsVertex.uSet ∧
        f '' patternLayer 10 3 ⊆ WiddershinsVertex.vSet) ∨
      (f '' patternLayer 10 0 ⊆ WiddershinsVertex.vSet ∧
        f '' patternLayer 10 3 ⊆ WiddershinsVertex.uSet) := by
  have h01 := clean_consecutive_layers_opposite_parts (by omega) hclean (j := 0) (j' := 1) rfl
  have h12 := clean_consecutive_layers_opposite_parts (by omega) hclean (j := 1) (j' := 2) rfl
  have h23 := clean_consecutive_layers_opposite_parts (by omega) hclean (j := 2) (j' := 3) rfl
  have hne1 : (f '' patternLayer 10 1).Nonempty := ⟨f (0, 1), ⟨(0, 1), rfl, rfl⟩⟩
  have hne2 : (f '' patternLayer 10 2).Nonempty := ⟨f (0, 2), ⟨(0, 2), rfl, rfl⟩⟩
  rcases h01 with ⟨h0U, h1V⟩ | ⟨h0V, h1U⟩
  · rcases h12 with ⟨h1U, _⟩ | ⟨_, h2U⟩
    · obtain ⟨x, hx⟩ := hne1
      exact absurd (h1U hx) ((WiddershinsVertex.mem_vSet_iff_notMem_uSet x).mp (h1V hx))
    · rcases h23 with ⟨_, h3V⟩ | ⟨h2V, _⟩
      · exact Or.inl ⟨h0U, h3V⟩
      · obtain ⟨x, hx⟩ := hne2
        exact absurd (h2U hx) ((WiddershinsVertex.mem_vSet_iff_notMem_uSet x).mp (h2V hx))
  · rcases h12 with ⟨_, h2V⟩ | ⟨h1V, _⟩
    · rcases h23 with ⟨h2U, _⟩ | ⟨_, h3U⟩
      · obtain ⟨x, hx⟩ := hne2
        exact absurd (h2U hx) ((WiddershinsVertex.mem_vSet_iff_notMem_uSet x).mp (h2V hx))
      · exact Or.inr ⟨h0V, h3U⟩
    · obtain ⟨x, hx⟩ := hne1
      exact absurd (h1U hx) ((WiddershinsVertex.mem_vSet_iff_notMem_uSet x).mp (h1V hx))

/-- No clean `(10, 4)`-pattern embeds into `widdershinsGraph` as an induced subgraph. -/
theorem not_isCleanEmbeddedPattern_ten_four {P : SimpleGraph (Fin 10 × Fin 4)}
    (f : P ↪g widdershinsGraph) : ¬ IsCleanEmbeddedPattern f := by
  intro hclean
  obtain ⟨a, b, hab, haS₀, hbS₀, hcard0⟩ := exists_extremal_layer0_Icc f
  have hI_conn : (Set.Icc a b).OrdConnected := Set.ordConnected_Icc
  have hcard1 : 9 ≤ (WiddershinsVertex.intervalExpandIter 1 (Set.Icc a b) ∩
      f '' patternLayer 10 1).ncard := by
    rw [WiddershinsVertex.intervalExpandIter_succ_apply, WiddershinsVertex.intervalExpandIter_zero]
    exact (Nat.le_refl 9).trans
      (clean_consecutive_layers_interval_propagation (by omega) hclean (j := 0) (j' := 1) rfl
        hI_conn hcard0)
  have hcard2 : 8 ≤ (WiddershinsVertex.intervalExpandIter 2 (Set.Icc a b) ∩
      f '' patternLayer 10 2).ncard := by
    rw [WiddershinsVertex.intervalExpandIter_succ_apply]
    exact (Nat.le_refl 8).trans
      (clean_consecutive_layers_interval_propagation (by omega) hclean (j := 1) (j' := 2) rfl
        (WiddershinsVertex.ordConnected_intervalExpandIter 1 hI_conn) hcard1)
  have hcard3 : 7 ≤ (WiddershinsVertex.intervalExpandIter 3 (Set.Icc a b) ∩
      f '' patternLayer 10 3).ncard := by
    rw [WiddershinsVertex.intervalExpandIter_succ_apply]
    exact (Nat.le_refl 7).trans
      (clean_consecutive_layers_interval_propagation (by omega) hclean (j := 2) (j' := 3) rfl
        (WiddershinsVertex.ordConnected_intervalExpandIter 2 hI_conn) hcard2)
  have hopp03 := opp_parts_layer0_layer3 hclean
  have hS₃_part :
      f '' patternLayer 10 3 ⊆ WiddershinsVertex.uSet ∨
        f '' patternLayer 10 3 ⊆ WiddershinsVertex.vSet :=
    hopp03.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
  have ha_not : a ∉ f '' patternLayer 10 3 := by
    intro ha3
    rcases hopp03 with ⟨h0U, h3V⟩ | ⟨h0V, h3U⟩
    · exact (WiddershinsVertex.mem_vSet_iff_notMem_uSet a).mp (h3V ha3) (h0U haS₀)
    · exact (WiddershinsVertex.mem_vSet_iff_notMem_uSet a).mp (h0V haS₀) (h3U ha3)
  have hb_not : b ∉ f '' patternLayer 10 3 := by
    intro hb3
    rcases hopp03 with ⟨h0U, h3V⟩ | ⟨h0V, h3U⟩
    · exact (WiddershinsVertex.mem_vSet_iff_notMem_uSet b).mp (h3V hb3) (h0U hbS₀)
    · exact (WiddershinsVertex.mem_vSet_iff_notMem_uSet b).mp (h0V hbS₀) (h3U hb3)
  have hcard3' :
      7 ≤ (f '' patternLayer 10 3 ∩
        WiddershinsVertex.intervalExpandIter 3 (Set.Icc a b)).ncard := by
    rwa [Set.inter_comm]
  obtain ⟨w, hwS₃, haw, hwb, hncov_aw, hncov_wb⟩ :=
    WiddershinsVertex.exists_mem_Ioo_not_covBy hab hS₃_part ha_not hb_not hcard3'
  have hadj_aw : widdershinsGraph.Adj a w ↔ w ∈ WiddershinsVertex.vSet :=
    widdershinsGraph_adj_iff_of_lt_of_not_covBy haw hncov_aw
  have hadj_wb : widdershinsGraph.Adj w b ↔ b ∈ WiddershinsVertex.vSet :=
    widdershinsGraph_adj_iff_of_lt_of_not_covBy hwb hncov_wb
  have hdiff_adj : Xor (widdershinsGraph.Adj a w) (widdershinsGraph.Adj b w) := by
    rw [widdershinsGraph.adj_comm b w, hadj_aw, hadj_wb]
    rcases hopp03 with ⟨h0U, h3V⟩ | ⟨h0V, h3U⟩
    · exact Or.inl ⟨h3V hwS₃, (WiddershinsVertex.mem_uSet_iff_notMem_vSet b).mp (h0U hbS₀)⟩
    · exact Or.inr ⟨h0V hbS₀, (WiddershinsVertex.mem_uSet_iff_notMem_vSet w).mp (h3U hwS₃)⟩
  obtain ⟨pa, hpaL, rfl⟩ := haS₀
  obtain ⟨pb, hpbL, rfl⟩ := hbS₀
  obtain ⟨pw, hpwL, rfl⟩ := hwS₃
  have hdist : 1 < Int.natAbs (((0 : Fin 4) : ℤ) - ((3 : Fin 4) : ℤ)) := by decide
  rcases hclean.1.complete_or_antiComplete_of_natAbs_gt_one hdist with hcomp | hanti
  · have h1 : widdershinsGraph.Adj (f pa) (f pw) := f.map_rel_iff.mpr (hcomp hpaL hpwL)
    have h2 : widdershinsGraph.Adj (f pb) (f pw) := f.map_rel_iff.mpr (hcomp hpbL hpwL)
    rcases hdiff_adj with ⟨_, hn⟩ | ⟨_, hn⟩ <;> exact hn (by assumption)
  · have h1 : ¬ widdershinsGraph.Adj (f pa) (f pw) := fun hadj ↦
      isAntiCompleteBetween_iff.mp hanti hpaL hpwL (f.map_rel_iff.mp hadj)
    have h2 : ¬ widdershinsGraph.Adj (f pb) (f pw) := fun hadj ↦
      isAntiCompleteBetween_iff.mp hanti hpbL hpwL (f.map_rel_iff.mp hadj)
    rcases hdiff_adj with ⟨h, _⟩ | ⟨h, _⟩
    · exact h1 h
    · exact h2 h

/-- `widdershinsGraph` ($W_\infty$) is `(14, 4)`-pattern-free. -/
theorem widdershinsGraph_isPatternFreeAt_fourteen_four :
    widdershinsGraph.IsPatternFreeAt 14 4 := by
  rw [isPatternFreeAt_iff_isEmpty_embedding]
  intro P hP
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨σ, hclean⟩ := exists_clean_subpattern_of_embedding hP f
  exact not_isCleanEmbeddedPattern_ten_four (f.comp (P.subpatternRowsEmbedding σ)) hclean

/-- The hereditary graph class $\mathcal{C} = \mathrm{Age}(W_\infty)$ (`widdershinsClass`) is
`(14, 4)`-pattern-free. -/
theorem widdershinsClass_isPatternFreeAt_fourteen_four :
    widdershinsClass.IsPatternFreeAt 14 4 :=
  (widdershinsClass_isPatternFreeAt_iff 14 4).mpr widdershinsGraph_isPatternFreeAt_fourteen_four

/-- The hereditary graph class $\mathcal{C} = \mathrm{Age}(W_\infty)$ is pattern-free. -/
theorem widdershinsClass_isPatternFree : widdershinsClass.IsPatternFree :=
  ⟨14, 4, by omega, by omega, widdershinsClass_isPatternFreeAt_fourteen_four⟩

/-- Combined headline theorem of the Widdershins construction: `widdershinsClass` is a
hereditary, pattern-free graph class that is not `2`-well-quasi-ordered. -/
theorem widdershinsClass_hereditary_patternFree_not_isTwoWqo :
    IsHereditaryGraphClass widdershinsClass ∧
      widdershinsClass.IsPatternFree ∧
      ¬ widdershinsClass.IsTwoWqo :=
  ⟨isHereditaryGraphClass_widdershinsClass,
    widdershinsClass_isPatternFree,
    not_isTwoWqo_widdershinsClass⟩

/-- Concrete non-degeneracy witness: the 8-vertex finite Widdershins graph `finWiddershinsGraph 4`
belongs to `widdershinsClass`, has `u_1` adjacent to `v_1` and `v_3`, and has `u_1` non-adjacent
to `v_2`. -/
theorem finWiddershinsGraph_four_witness :
    widdershinsClass (finWiddershinsGraph 4) ∧
      (finWiddershinsGraph 4).Adj (.inl 0) (.inr 0) ∧
      ¬ (finWiddershinsGraph 4).Adj (.inl 0) (.inr 1) ∧
      (finWiddershinsGraph 4).Adj (.inl 0) (.inr 2) := by
  refine ⟨finWiddershinsGraph_mem_widdershinsClass 4, ?_, ?_, ?_⟩
  · rw [finWiddershinsGraph_adj_inl_inr]; exact Or.inl rfl
  · rw [finWiddershinsGraph_adj_inl_inr]; simp only [Fin.val_zero, Fin.val_one]; omega
  · rw [finWiddershinsGraph_adj_inl_inr]; simp

end MainTheorem

end Papers.arxiv_2607_22921
