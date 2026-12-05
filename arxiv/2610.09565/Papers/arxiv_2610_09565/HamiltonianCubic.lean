module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.CirculantDynamic
public import Papers.arxiv_2610_09565.DiamondStructure.Oum
public import Papers.arxiv_2610_09565.ExceptionalGraphs
public import Papers.arxiv_2610_09565.HamiltonianCubic.BaseColorings
public import Papers.arxiv_2610_09565.HamiltonianCubic.CycleProjection
public import Papers.arxiv_2610_09565.HamiltonianCubic.SingleDiamondStep

/-!
# Characterization of 3-Dynamic 5-Colorability for Hamiltonian Claw-Free Cubic Graphs

This module proves Theorem 8 of Gutierrez and Ugarte
(`arXiv:2610.09565`) under standard Lean axioms: a finite Hamiltonian claw-free `3`-regular simple
graph `G` satisfies $\chi_3^d(G) \le 5$ (equivalently $\chi(G^2) \le 5$) if and only if `G` is not
isomorphic to any of the four exceptional graphs $C_3 \square K_2$ (`triangularPrism`), $X_{12}$
(`graphX12`), $X_{16}^1$ (`graphX16One`), or $X_{16}^2$ (`graphX16Two`).

## Main declarations

- `Papers.arxiv_2610_09565.IsExceptionalHamClawFreeCubic`: predicate certifying that `G` is
  isomorphic to `triangularPrism`, `graphX12`, `graphX16One`, or `graphX16Two`, with
  `isExceptionalHamClawFreeCubic_def`, `@[simp] isExceptionalHamClawFreeCubic_iff`, and
  `isExceptionalHamClawFreeCubic_congr`.
- `Papers.arxiv_2610_09565.dynamicChromaticNumber_eq_six_of_isExceptionalHamClawFreeCubic`:
  every exceptional graph satisfies $\chi_3^d(G) = 6$.
- `Papers.arxiv_2610_09565.dynamicChromaticNumber_le_five_iff_of_isHamiltonian_of_isClawFree`:
  Theorem 8, full iff characterization of $\chi_3^d(G) \le 5$ (named
  `dynamicChromaticNumber_le_five_iff_of_isHamiltonian_of_isClawFree_of_isRegularOfDegree_three`).
- `Papers.arxiv_2610_09565.chromaticNumber_square_le_five_iff`:
  square-chromatic form $\chi(G^2) \le 5$ iff `¬ IsExceptionalHamClawFreeCubic G` (named
  `chromaticNumber_square_le_five_iff_of_isHamiltonian_of_isClawFree_of_isRegularOfDegree_three`).
- `Papers.arxiv_2610_09565.diamondRingGraph_three_witness`: concrete non-vacuity witness on the
  `12`-vertex ring of three diamonds (`diamondRingGraph 3`).

## Source correspondence

Corresponds to `sections/cubic.tex` (lines 307--620).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

section ExceptionalPredicate

/-- Predicate certifying that a graph `G` is isomorphic to one of the four exceptional Hamiltonian
claw-free cubic graphs $C_3 \square K_2$, $X_{12}$, $X_{16}^1$, or $X_{16}^2$. -/
def IsExceptionalHamClawFreeCubic {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g triangularPrism) ∨ Nonempty (G ≃g graphX12) ∨
    Nonempty (G ≃g graphX16One) ∨ Nonempty (G ≃g graphX16Two)

/-- Definitional expansion of `IsExceptionalHamClawFreeCubic`. -/
theorem isExceptionalHamClawFreeCubic_def {V : Type*} (G : SimpleGraph V) :
    IsExceptionalHamClawFreeCubic G =
      (Nonempty (G ≃g triangularPrism) ∨ Nonempty (G ≃g graphX12) ∨
        Nonempty (G ≃g graphX16One) ∨ Nonempty (G ≃g graphX16Two)) :=
  rfl

/-- Logical characterization of `IsExceptionalHamClawFreeCubic`. -/
@[simp, grind =]
lemma isExceptionalHamClawFreeCubic_iff {V : Type*} {G : SimpleGraph V} :
    IsExceptionalHamClawFreeCubic G ↔
      Nonempty (G ≃g triangularPrism) ∨ Nonempty (G ≃g graphX12) ∨
        Nonempty (G ≃g graphX16One) ∨ Nonempty (G ≃g graphX16Two) :=
  Iff.rfl

/-- Isomorphism invariance of `IsExceptionalHamClawFreeCubic`. -/
lemma isExceptionalHamClawFreeCubic_congr {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') : IsExceptionalHamClawFreeCubic G ↔ IsExceptionalHamClawFreeCubic G' := by
  constructor
  · rintro (h | h | h | h) <;> obtain ⟨e⟩ := h
    · exact Or.inl ⟨φ.symm.trans e⟩
    · exact Or.inr (Or.inl ⟨φ.symm.trans e⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨φ.symm.trans e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ.symm.trans e⟩))
  · rintro (h | h | h | h) <;> obtain ⟨e⟩ := h
    · exact Or.inl ⟨φ.trans e⟩
    · exact Or.inr (Or.inl ⟨φ.trans e⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨φ.trans e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ.trans e⟩))

/-- Every exceptional graph in `{C_3 □ K_2, X_{12}, X_{16}^1, X_{16}^2}` has `3`-dynamic chromatic
number `6`. -/
theorem dynamicChromaticNumber_eq_six_of_isExceptionalHamClawFreeCubic {V : Type*}
    {G : SimpleGraph V} (hex : IsExceptionalHamClawFreeCubic G) :
    dynamicChromaticNumber G 3 = 6 := by
  rcases hex with h | h | h | h <;> obtain ⟨e⟩ := h
  · rw [dynamicChromaticNumber_congr e 3, dynamicChromaticNumber_triangularPrism]
  · rw [dynamicChromaticNumber_congr e 3, dynamicChromaticNumber_graphX12]
  · rw [dynamicChromaticNumber_congr e 3, dynamicChromaticNumber_graphX16One]
  · rw [dynamicChromaticNumber_congr e 3, dynamicChromaticNumber_graphX16Two]

end ExceptionalPredicate

section SmallDiamondHelpers

private lemma empty_common_nbrs_congr {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {u v : V} (hempty : ∀ z : V, ¬ (G.Adj u z ∧ G.Adj v z)) :
    ∀ w : W, ¬ (G'.Adj (φ u) w ∧ G'.Adj (φ v) w) := by
  intro w ⟨h1, h2⟩
  refine hempty (φ.symm w) ⟨?_, ?_⟩
  · exact φ.map_adj_iff.mp (by simpa using h1)
  · exact φ.map_adj_iff.mp (by simpa using h2)

/-- In `triangleDiamondGraph H srcPort tgtPort (fun _ ↦ 0)` over a loopless multigraph `H`, the
endpoints `.inl (srcPort e₀)` and `.inl (tgtPort e₀)` of any edge `e₀` share no common neighbor. -/
private lemma no_common_nbr_zero_diamonds_of_loopless {α β : Type*} {H : Graph α β}
    (hloopless : H.Loopless)
    {srcPort tgtPort : E(H) → V(H) × Fin 3}
    (hlink : ∀ e : E(H), H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1)
    (hsrc_inj : ∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂)
    (htgt_inj : ∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂)
    (hsrc_ne_tgt2 : ∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂) (e₀ : E(H)) :
    ∀ z, ¬ ((triangleDiamondGraph H srcPort tgtPort (fun _ ↦ 0)).Adj (.inl (srcPort e₀)) z ∧
      (triangleDiamondGraph H srcPort tgtPort (fun _ ↦ 0)).Adj (.inl (tgtPort e₀)) z) := by
  have hnloop : ∀ e : E(H), (srcPort e).1 ≠ (tgtPort e).1 := fun e heq ↦ by
    have hl := hlink e
    rw [congrArg Subtype.val heq, Graph.isLink_self_iff] at hl
    exact hloopless.not_isLoopAt _ _ hl
  rintro (q | n) ⟨h1, h2⟩
  · rcases h1.2 with ⟨hs_fst, _⟩ | ⟨e₁, _, ⟨hs1, hq1⟩ | ⟨ht1, hq1⟩⟩
    · rcases h2.2 with ⟨ht_fst, _⟩ | ⟨e₂, _, ⟨hs2, _⟩ | ⟨ht2, hq2⟩⟩
      · exact hnloop e₀ (hs_fst.trans ht_fst.symm)
      · exact hsrc_ne_tgt2 e₂ e₀ hs2.symm
      · have he₂ : e₂ = e₀ := htgt_inj e₂ e₀ ht2.symm
        subst he₂; exact h1.1 hq2.symm
    · have he₁ : e₁ = e₀ := hsrc_inj e₁ e₀ hs1.symm
      subst he₁; exact h2.1 hq1.symm
    · exact hsrc_ne_tgt2 e₀ e₁ ht1
  · exact Nat.not_lt_zero _ n.idx_lt

/-- Every triangle-free edge of `triangularPrism` is a rung `((i, 0), (i, 1))` or `((i, 1), (i, 0))`
for some `i : Fin 3`. -/
private lemma triangularPrism_adj_no_common_nbr_iff (u v : Fin 3 × Fin 2) :
    (triangularPrism.Adj u v ∧ ∀ w, ¬ (triangularPrism.Adj u w ∧ triangularPrism.Adj v w)) →
      ∃ i : Fin 3, (u = (i, 0) ∧ v = (i, 1)) ∨ (u = (i, 1) ∧ v = (i, 0)) := by
  revert u v; decide

/-- Every triangle-free edge of `graphX12` is an inter-triangle edge `graphX12InterEdges k` (up to
orientation) for some `k : Fin 6`. -/
private lemma graphX12_adj_no_common_nbr_iff (u v : Fin 4 × Fin 3) :
    (graphX12.Adj u v ∧ ∀ w, ¬ (graphX12.Adj u w ∧ graphX12.Adj v w)) →
      ∃ k : Fin 6, (u = (graphX12InterEdges k).1 ∧ v = (graphX12InterEdges k).2) ∨
        (u = (graphX12InterEdges k).2 ∧ v = (graphX12InterEdges k).1) := by
  revert u v; decide

/-- Distinct indices `k₁ ≠ k₂` in `Fin 6` give disjoint endpoint sets in `graphX12InterEdges`. -/
private lemma graphX12InterEdges_sym2_injective {k₁ k₂ : Fin 6}
    (h : s((graphX12InterEdges k₁).1, (graphX12InterEdges k₁).2) =
      s((graphX12InterEdges k₂).1, (graphX12InterEdges k₂).2)) :
    k₁ = k₂ := by
  revert k₁ k₂ h; decide

/-- Inserting one diamond into any triangle-free edge `(u, v)` of `triangularPrism` yields a graph
with `χ_3^d ≤ 5`. -/
private lemma dynamicChromaticNumber_insertDiamond_triangularPrism_of_no_common_nbr
    {u v : Fin 3 × Fin 2} (hadj : triangularPrism.Adj u v)
    (hno : ∀ w, ¬ (triangularPrism.Adj u w ∧ triangularPrism.Adj v w)) :
    dynamicChromaticNumber (insertDiamond triangularPrism u v) 3 ≤ 5 := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := triangularPrism_adj_no_common_nbr_iff u v ⟨hadj, hno⟩
  · exact dynamicChromaticNumber_insertDiamond_triangularPrism_rung_le_five i
  · rw [dynamicChromaticNumber_congr (insertDiamondSymmIso triangularPrism (i, 1) (i, 0)) 3]
    exact dynamicChromaticNumber_insertDiamond_triangularPrism_rung_le_five i

/-- Inserting one diamond into any triangle-free edge `(u, v)` of `graphX12` produces a graph
isomorphic to `graphX16One` or `graphX16Two`. -/
private lemma insertDiamond_graphX12_iso_of_no_common_nbr
    {u v : Fin 4 × Fin 3} (hadj : graphX12.Adj u v)
    (hno : ∀ w, ¬ (graphX12.Adj u w ∧ graphX12.Adj v w)) :
    Nonempty (insertDiamond graphX12 u v ≃g graphX16One) ∨
      Nonempty (insertDiamond graphX12 u v ≃g graphX16Two) := by
  obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := graphX12_adj_no_common_nbr_iff u v ⟨hadj, hno⟩
  · exact insertDiamond_graphX12_iso k
  · rcases insertDiamond_graphX12_iso k with h | h <;> obtain ⟨e⟩ := h
    · exact Or.inl ⟨(insertDiamondSymmIso graphX12 _ _).trans e⟩
    · exact Or.inr ⟨(insertDiamondSymmIso graphX12 _ _).trans e⟩

/-- Inserting two diamonds in series at the right tail `(.inr 3, .inl v)` of any triangle-free edge
`(u, v)` of `graphX12` yields a graph with `χ_3^d ≤ 5`. -/
private lemma dynamicChromaticNumber_insertTwoDiamonds_series_of_no_common_nbr
    {u v : Fin 4 × Fin 3} (hadj : graphX12.Adj u v)
    (hno : ∀ w, ¬ (graphX12.Adj u w ∧ graphX12.Adj v w)) :
    dynamicChromaticNumber (insertDiamond (insertDiamond graphX12 u v) (.inr 3) (.inl v)) 3 ≤
      5 := by
  obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := graphX12_adj_no_common_nbr_iff u v ⟨hadj, hno⟩
  · exact (dynamicChromaticNumber_insertTwoDiamonds_graphX12_series_le_five k).2
  · -- Transport along insertDiamondSymmIso: maps (.inr 3, .inl (graphX12InterEdges k).1) to
    -- (.inr 0, .inl (graphX12InterEdges k).1), which by insertDiamondSymmIso is isomorphic to
    -- (.inl (graphX12InterEdges k).1, .inr 0)!
    let a := (graphX12InterEdges k).1
    let b := (graphX12InterEdges k).2
    let e₁ := insertDiamondIso (insertDiamondSymmIso graphX12 b a) (.inr 3) (.inl a)
    have he₁_u : insertDiamondSymmIso graphX12 b a (.inr 3) = .inr 0 := rfl
    have he₁_v : insertDiamondSymmIso graphX12 b a (.inl a) = .inl a := rfl
    rw [dynamicChromaticNumber_congr e₁ 3, he₁_u, he₁_v,
      dynamicChromaticNumber_congr (insertDiamondSymmIso (insertDiamond graphX12 a b) (.inr 0)
        (.inl a)) 3]
    exact (dynamicChromaticNumber_insertTwoDiamonds_graphX12_series_le_five k).1

/-- Inserting two diamonds into any two distinct triangle-free edges `(u₁, v₁)` and `(u₂, v₂)`
(`s(u₁, v₁) ≠ s(u₂, v₂)`) of `graphX12` yields a graph with `χ_3^d ≤ 5`. -/
private lemma dynamicChromaticNumber_insertTwoDiamonds_distinct_of_no_common_nbr
    {u₁ v₁ u₂ v₂ : Fin 4 × Fin 3}
    (hadj₁ : graphX12.Adj u₁ v₁) (hno₁ : ∀ w, ¬ (graphX12.Adj u₁ w ∧ graphX12.Adj v₁ w))
    (hadj₂ : graphX12.Adj u₂ v₂) (hno₂ : ∀ w, ¬ (graphX12.Adj u₂ w ∧ graphX12.Adj v₂ w))
    (hne : (s(u₁, v₁) : Sym2 (Fin 4 × Fin 3)) ≠ s(u₂, v₂)) :
    dynamicChromaticNumber
      (insertDiamond (insertDiamond graphX12 u₁ v₁) (.inl u₂) (.inl v₂)) 3 ≤ 5 := by
  obtain ⟨k₁, hk₁⟩ := graphX12_adj_no_common_nbr_iff u₁ v₁ ⟨hadj₁, hno₁⟩
  obtain ⟨k₂, hk₂⟩ := graphX12_adj_no_common_nbr_iff u₂ v₂ ⟨hadj₂, hno₂⟩
  have hsym₁ : (s(u₁, v₁) : Sym2 _) = s((graphX12InterEdges k₁).1, (graphX12InterEdges k₁).2) := by
    rcases hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have hsym₂ : (s(u₂, v₂) : Sym2 _) = s((graphX12InterEdges k₂).1, (graphX12InterEdges k₂).2) := by
    rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have hk_ne : k₁ ≠ k₂ := fun hk_eq ↦
    hne (hsym₁.trans (hk_eq ▸ hsym₂.symm))
  have hbase := dynamicChromaticNumber_insertTwoDiamonds_graphX12_distinct_le_five hk_ne
  let a₁ := (graphX12InterEdges k₁).1
  let b₁ := (graphX12InterEdges k₁).2
  let a₂ := (graphX12InterEdges k₂).1
  let b₂ := (graphX12InterEdges k₂).2
  rcases hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbase
  · rw [dynamicChromaticNumber_congr (insertDiamondSymmIso _ _ _) 3]
    exact hbase
  · let e := insertDiamondIso (insertDiamondSymmIso graphX12 b₁ a₁) (.inl a₂) (.inl b₂)
    rw [dynamicChromaticNumber_congr e 3]
    exact hbase
  · let e := (insertDiamondIso (insertDiamondSymmIso graphX12 b₁ a₁) (.inl b₂) (.inl a₂)).trans
      (insertDiamondSymmIso (insertDiamond graphX12 a₁ b₁) (.inl b₂) (.inl a₂))
    rw [dynamicChromaticNumber_congr e 3]
    exact hbase

/-- Every `insertDiamond F u v` contains a `K_4 - e` whose degree-`3` vertices `.inr 1`, `.inr 2`
force `dynamicChromaticNumber (insertDiamond F u v) 3 ≥ 4`. -/
private lemma four_le_dynamicChromaticNumber_insertDiamond {W : Type*} [Finite W]
    (F : SimpleGraph W) (u v : W) : 4 ≤ dynamicChromaticNumber (insertDiamond F u v) 3 := by
  let G' := insertDiamond F u v
  have hd0 : G'.Adj (.inr 1) (.inr 0) := by simp [G', diamondGraph_adj]
  have hd2 : G'.Adj (.inr 1) (.inr 2) := by simp [G', diamondGraph_adj]
  have hd3 : G'.Adj (.inr 1) (.inr 3) := by simp [G', diamondGraph_adj]
  obtain ⟨φ, hφ⟩ := exists_isDynamicColoring_dynamicChromaticNumber G' 3
  have h3_le : ((3 : ℕ) : ℕ∞) ≤ (G'.neighborSet (.inr 1)).encard := by
    have hsub : ({.inr 0, .inr 2, .inr 3} : Set (W ⊕ Fin 4)) ⊆ G'.neighborSet (.inr 1) := by
      rintro z (rfl | rfl | rfl); exacts [hd0, hd2, hd3]
    have hcard3 : ({.inr 0, .inr 2, .inr 3} : Set (W ⊕ Fin 4)).encard = 3 := by
      rw [Set.encard_insert_of_notMem, Set.encard_pair]
      · norm_num
      · simp
      · simp
    exact (show ((3 : ℕ) : ℕ∞) = 3 from rfl) ▸ hcard3 ▸ Set.encard_mono hsub
  have hdyn := hφ.2 (.inr 1)
  rw [min_eq_left h3_le] at hdyn
  have hnot_mem : φ (.inr 1) ∉ φ '' G'.neighborSet (.inr 1) := by
    rintro ⟨z, hz, hφz⟩; exact hφ.adj_ne hz hφz.symm
  have h4_enat : ((4 : ℕ) : ℕ∞) ≤
      (Set.univ : Set (Fin (dynamicChromaticNumber G' 3))).encard := by
    calc ((4 : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) + 1 := rfl
      _ ≤ (φ '' G'.neighborSet (.inr 1)).encard + 1 := add_le_add_left hdyn 1
      _ = (insert (φ (.inr 1)) (φ '' G'.neighborSet (.inr 1))).encard :=
          (Set.encard_insert_of_notMem hnot_mem).symm
      _ ≤ (Set.univ : Set _).encard := Set.encard_mono (Set.subset_univ _)
  simpa using h4_enat

end SmallDiamondHelpers

section MainTheorem

/-- Theorem 8: let `G` be a finite Hamiltonian claw-free `3`-regular
simple graph. Then $\chi_3^d(G) \le 5$ if and only if `G` is not isomorphic to any of
$C_3 \square K_2$, $X_{12}$, $X_{16}^1$, or $X_{16}^2$. -/
theorem dynamicChromaticNumber_le_five_iff_of_isHamiltonian_of_isClawFree_of_isRegularOfDegree_three
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hHam : G.IsHamiltonian) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    dynamicChromaticNumber G 3 ≤ 5 ↔ ¬ IsExceptionalHamClawFreeCubic G := by
  refine ⟨fun hle hex ↦ ?_, fun hnotEx ↦ ?_⟩
  · have h6 := dynamicChromaticNumber_eq_six_of_isExceptionalHamClawFreeCubic hex
    omega
  · -- First handle K_4 and rings of diamonds
    by_cases hK4 : Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4)))
    · obtain ⟨e⟩ := hK4
      rw [dynamicChromaticNumber_congr e 3]
      exact (dynamicChromaticNumber_completeGraph_fin_four_three).le.trans (by omega)
    · by_cases hRing : IsRingOfDiamonds G
      · exact dynamicChromaticNumber_le_five_of_isRingOfDiamonds hRing
      · -- Apply Corollary 6 (connected_bridgeless_clawFree_cubic_structure)
        have hconn : G.Connected := hHam.connected
        have hbridgeless : ∀ e, ¬ G.IsBridge e := fun _ hb ↦ hb.not_isHamiltonian hHam
        obtain ⟨α, β, H, srcPort, tgtPort, diamondCount, hFV, hFE, hHconn, hloopless, _, hHdeg,
          hExp⟩ :=
          connected_bridgeless_clawFree_cubic_structure hconn hbridgeless hcf hreg hK4 hRing
        obtain ⟨hlink, hsrc_ne_tgt, hsrc_inj, htgt_inj, hsrc_ne_tgt2, _, ⟨isoG⟩⟩ := hExp
        classical
        cases nonempty_fintype V(H)
        cases nonempty_fintype E(H)
        have hneV : Nonempty V(H) := by
          obtain ⟨v₀⟩ := hHam.nonempty
          rcases isoG v₀ with ⟨x, _⟩ | n
          · exact ⟨x⟩
          · exact ⟨(srcPort n.edge).1⟩
        have hnloop_edge : ∀ e : E(H), (srcPort e).1 ≠ (tgtPort e).1 := fun e heq ↦ by
          have hl := hlink e
          rw [congrArg Subtype.val heq, Graph.isLink_self_iff] at hl
          exact hloopless.not_isLoopAt _ _ hl
        -- Transport Hamiltonicity from G to TG := triangleDiamondGraph H srcPort tgtPort ...
        have hTG_ham : ∀ [Fintype ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount)]
            [DecidableEq ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount)],
            (triangleDiamondGraph H srcPort tgtPort diamondCount).IsHamiltonian := by
          intro _ _ hcard_ne
          have hV_ne : Fintype.card V ≠ 1 := fun h ↦ hcard_ne (isoG.card_eq.symm.trans h)
          obtain ⟨a, p, hp⟩ := hHam hV_ne
          exact ⟨isoG a, p.map isoG.toHom, hp.map isoG.bijective⟩
        -- Project the Hamiltonian cycle of TG to hamBaseGraph r mate!
        obtain ⟨r, mate, hmate_invol, hmate_ne, hr_ge2, hr_even, ⟨isoBase⟩⟩ :=
          exists_projectedBaseGraph_of_isHamiltonian hneV hloopless hHdeg hlink hsrc_ne_tgt
            hsrc_inj htgt_inj hsrc_ne_tgt2 hTG_ham
        -- Note projectedBaseGraph r mate ... = hamBaseGraph r mate ... definitionally
        let F0 := triangleDiamondGraph H srcPort tgtPort (fun _ ↦ 0)
        have isoHam : F0 ≃g hamBaseGraph r mate hmate_invol hmate_ne := isoBase
        rw [dynamicChromaticNumber_congr isoG 3]
        have hnotEx_TG :
            ¬ IsExceptionalHamClawFreeCubic
                (triangleDiamondGraph H srcPort tgtPort diamondCount) :=
          fun hex ↦ hnotEx ((isExceptionalHamClawFreeCubic_congr isoG).mpr hex)
        -- Case split on whether F0 is isomorphic to triangularPrism or graphX12!
        by_cases hPrism : Nonempty (hamBaseGraph r mate hmate_invol hmate_ne ≃g triangularPrism)
        · -- Subcase 1: F0 ≃g triangularPrism!
          obtain ⟨eP⟩ := hPrism
          let φP : F0 ≃g triangularPrism := isoHam.trans eP
          -- If diamondCount = 0 everywhere, TG = F0 ≃g triangularPrism, contradicting hnotEx_TG!
          by_cases hall0 : ∀ e : E(H), diamondCount e = 0
          · have hdc_eq : diamondCount = (fun _ ↦ 0) := funext hall0
            subst hdc_eq
            exact absurd (Or.inl ⟨φP⟩) hnotEx_TG
          · push Not at hall0
            obtain ⟨e₀, he₀_ne⟩ := hall0
            have he₀_pos : 1 ≤ diamondCount e₀ := Nat.pos_of_ne_zero he₀_ne
            -- Define c₁ := Function.update (fun _ ↦ 0) e₀ 1
            let c₁ : E(H) → ℕ := Function.update (fun _ ↦ 0) e₀ 1
            have hc₁_le : ∀ e : E(H), c₁ e ≤ diamondCount e := fun e ↦ by
              by_cases h : e = e₀
              · subst h; simpa [c₁] using he₀_pos
              · simp [c₁, h]
            have hiso1 := (succDiamondCountIso H srcPort tgtPort (fun _ ↦ 0)
              hsrc_inj htgt_inj hsrc_ne_tgt2 e₀ (hnloop_edge e₀)).symm.trans
              (insertDiamondIso φP (.inl (srcPort e₀)) (.inl (tgtPort e₀)))
            have hadjP : triangularPrism.Adj (φP (.inl (srcPort e₀))) (φP (.inl (tgtPort e₀))) :=
              φP.map_adj_iff.mpr ⟨hsrc_ne_tgt e₀, Or.inr ⟨e₀, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
            have hnoP := empty_common_nbrs_congr φP
              (no_common_nbr_zero_diamonds_of_loopless hloopless hlink hsrc_inj htgt_inj
                hsrc_ne_tgt2 e₀)
            have hle5_c₁ :
                dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₁) 3 ≤ 5 := by
              rw [dynamicChromaticNumber_congr hiso1 3]
              exact dynamicChromaticNumber_insertDiamond_triangularPrism_of_no_common_nbr hadjP hnoP
            have h4_c₁ :
                4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₁) 3 := by
              rw [dynamicChromaticNumber_congr hiso1 3]
              exact four_le_dynamicChromaticNumber_insertDiamond _ _ _
            exact (dynamicChromaticNumber_triangleDiamondGraph_le_of_le srcPort tgtPort c₁
              diamondCount hsrc_ne_tgt hsrc_inj htgt_inj hsrc_ne_tgt2 hc₁_le
              (fun e _ ↦ hnloop_edge e) h4_c₁).trans hle5_c₁
        · by_cases hX12 : Nonempty (hamBaseGraph r mate hmate_invol hmate_ne ≃g graphX12)
          · -- Subcase 2: F0 ≃g graphX12!
            obtain ⟨eX⟩ := hX12
            let φX : F0 ≃g graphX12 := isoHam.trans eX
            let tot := ∑ e : E(H), diamondCount e
            -- If tot = 0, TG = F0 ≃g graphX12, contradicting hnotEx_TG!
            by_cases htot0 : tot = 0
            · have hdc_eq : diamondCount = (fun _ ↦ 0) := by
                funext e
                exact Finset.sum_eq_zero_iff.mp htot0 e (Finset.mem_univ e)
              subst hdc_eq
              exact absurd (Or.inr (Or.inl ⟨φX⟩)) hnotEx_TG
            · -- If tot = 1, there is a unique edge e₀ with diamondCount e₀ = 1 and all others 0,
              -- so TG ≃g graphX16One or graphX16Two, contradicting hnotEx_TG!
              by_cases htot1 : tot = 1
              · have hex1 : ∃ e₀ : E(H), diamondCount e₀ ≠ 0 := by
                  by_contra hall0; push Not at hall0
                  have : tot = 0 := Finset.sum_eq_zero fun e _ ↦ hall0 e
                  omega
                obtain ⟨e₀, he₀_ne⟩ := hex1
                have hsum_er := Finset.add_sum_erase Finset.univ diamondCount (Finset.mem_univ e₀)
                have he₀_eq1 : diamondCount e₀ = 1 := by omega
                have hrest0 : ∀ e ∈ Finset.univ.erase e₀, diamondCount e = 0 :=
                  Finset.sum_eq_zero_iff.mp (by omega)
                have hdc_eq : diamondCount = Function.update (fun _ ↦ 0) e₀ 1 := by
                  funext e
                  by_cases h : e = e₀
                  · subst h; simp [he₀_eq1]
                  · simp [h, hrest0 e (Finset.mem_erase.mpr ⟨h, Finset.mem_univ e⟩)]
                rw [hdc_eq] at hnotEx_TG
                have hiso1 := (succDiamondCountIso H srcPort tgtPort (fun _ ↦ 0)
                  hsrc_inj htgt_inj hsrc_ne_tgt2 e₀ (hnloop_edge e₀)).symm.trans
                  (insertDiamondIso φX (.inl (srcPort e₀)) (.inl (tgtPort e₀)))
                have hadjX : graphX12.Adj (φX (.inl (srcPort e₀))) (φX (.inl (tgtPort e₀))) :=
                  φX.map_adj_iff.mpr ⟨hsrc_ne_tgt e₀, Or.inr ⟨e₀, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
                have hnoX := empty_common_nbrs_congr φX
                  (no_common_nbr_zero_diamonds_of_loopless hloopless hlink hsrc_inj htgt_inj
                    hsrc_ne_tgt2 e₀)
                rcases insertDiamond_graphX12_iso_of_no_common_nbr hadjX hnoX with h16 | h16 <;>
                  obtain ⟨e16⟩ := h16
                · exact absurd (Or.inr (Or.inr (Or.inl ⟨hiso1.trans e16⟩))) hnotEx_TG
                · exact absurd (Or.inr (Or.inr (Or.inr ⟨hiso1.trans e16⟩))) hnotEx_TG
              · -- Otherwise tot ≥ 2! Either some edge e₀ has diamondCount e₀ ≥ 2, or two distinct
                -- edges e₁ ≠ e₂ each have diamondCount ≥ 1!
                by_cases hex2 : ∃ e₀ : E(H), 2 ≤ diamondCount e₀
                · obtain ⟨e₀, he₀_ge2⟩ := hex2
                  let c₁ : E(H) → ℕ := Function.update (fun _ ↦ 0) e₀ 1
                  let c₂ : E(H) → ℕ := Function.update c₁ e₀ 2
                  have hc₂_le : ∀ e : E(H), c₂ e ≤ diamondCount e := fun e ↦ by
                    by_cases h : e = e₀
                    · subst h; simpa [c₂] using he₀_ge2
                    · simp [c₂, c₁, h]
                  have hc₂_eq : c₂ = Function.update c₁ e₀ (c₁ e₀ + 1) := by
                    funext e
                    by_cases h : e = e₀
                    · subst h; simp [c₂, c₁]
                    · simp [c₂, h]
                  let hiso1 := (succDiamondCountIso H srcPort tgtPort (fun _ ↦ 0)
                    hsrc_inj htgt_inj hsrc_ne_tgt2 e₀ (hnloop_edge e₀)).symm.trans
                    (insertDiamondIso φX (.inl (srcPort e₀)) (.inl (tgtPort e₀)))
                  have hiso2_raw := (succDiamondCountIso H srcPort tgtPort c₁
                    hsrc_inj htgt_inj hsrc_ne_tgt2 e₀ (hnloop_edge e₀)).symm
                  -- Notice edgeTailEndpoints H srcPort tgtPort c₁ e₀ = (.inr ⟨e₀, 0, 3, _⟩, ...)
                  -- which hiso1 maps to (.inr 3, .inl (φX (.inl (tgtPort e₀))))!
                  have hiso2 := hiso2_raw.trans (insertDiamondIso hiso1
                    (edgeTailEndpoints H srcPort tgtPort c₁ e₀).1
                    (edgeTailEndpoints H srcPort tgtPort c₁ e₀).2)
                  have hc1_ne : c₁ e₀ ≠ 0 := by simp [c₁]
                  have htail1 : hiso1 (edgeTailEndpoints H srcPort tgtPort c₁ e₀).1 = .inr 3 := by
                    rw [edgeTailEndpoints_fst_of_ne_zero hc1_ne]
                    change (insertDiamondIso φX (.inl (srcPort e₀)) (.inl (tgtPort e₀)))
                      ((succDiamondCountIso H srcPort tgtPort (fun _ ↦ 0)
                        hsrc_inj htgt_inj hsrc_ne_tgt2 e₀ (hnloop_edge e₀)).symm
                        (.inr ⟨e₀, c₁ e₀ - 1, 3,
                          Nat.sub_lt (Nat.pos_of_ne_zero hc1_ne) Nat.one_pos⟩)) = .inr 3
                    rw [succDiamondCountIso_symm_inr_of_eq_not_lt rfl (Nat.not_lt_zero _)]
                    rfl
                  have htail2 : hiso1 (edgeTailEndpoints H srcPort tgtPort c₁ e₀).2 =
                      .inl (φX (.inl (tgtPort e₀))) := by
                    rw [edgeTailEndpoints_snd]
                    change (insertDiamondIso φX (.inl (srcPort e₀)) (.inl (tgtPort e₀)))
                      ((succDiamondCountIso H srcPort tgtPort (fun _ ↦ 0)
                        hsrc_inj htgt_inj hsrc_ne_tgt2 e₀ (hnloop_edge e₀)).symm
                        (.inl (tgtPort e₀))) = .inl (φX (.inl (tgtPort e₀)))
                    rw [succDiamondCountIso_symm_inl]
                    rfl
                  have hadjX : graphX12.Adj (φX (.inl (srcPort e₀))) (φX (.inl (tgtPort e₀))) :=
                    φX.map_adj_iff.mpr ⟨hsrc_ne_tgt e₀, Or.inr ⟨e₀, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
                  have hnoX := empty_common_nbrs_congr φX
                    (no_common_nbr_zero_diamonds_of_loopless hloopless hlink hsrc_inj htgt_inj
                      hsrc_ne_tgt2 e₀)
                  have hle5_c₂ :
                      dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₂) 3 ≤ 5 := by
                    rw [hc₂_eq, dynamicChromaticNumber_congr hiso2 3, htail1, htail2]
                    exact dynamicChromaticNumber_insertTwoDiamonds_series_of_no_common_nbr hadjX
                      hnoX
                  have h4_c₂ :
                      4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₂) 3 := by
                    rw [hc₂_eq, dynamicChromaticNumber_congr hiso2 3]
                    exact four_le_dynamicChromaticNumber_insertDiamond _ _ _
                  exact (dynamicChromaticNumber_triangleDiamondGraph_le_of_le srcPort tgtPort c₂
                    diamondCount hsrc_ne_tgt hsrc_inj htgt_inj hsrc_ne_tgt2 hc₂_le
                    (fun e _ ↦ hnloop_edge e) h4_c₂).trans hle5_c₂
                · -- Every edge has diamondCount e ≤ 1, and ∑ diamondCount ≥ 2, so there exist two
                  -- distinct edges e₁ ≠ e₂ with diamondCount e₁ ≥ 1 and diamondCount e₂ ≥ 1!
                  push Not at hex2
                  have hex_e₁ : ∃ e₁ : E(H), diamondCount e₁ ≠ 0 := by
                    by_contra hall0; push Not at hall0
                    have : tot = 0 := Finset.sum_eq_zero fun e _ ↦ hall0 e
                    omega
                  obtain ⟨e₁, he₁_ne⟩ := hex_e₁
                  have he₁_le1 : diamondCount e₁ ≤ 1 := Nat.lt_succ_iff.mp (hex2 e₁)
                  have hsum_er := Finset.add_sum_erase Finset.univ diamondCount (Finset.mem_univ e₁)
                  have hex_e₂ : ∃ e₂ ∈ Finset.univ.erase e₁, diamondCount e₂ ≠ 0 := by
                    by_contra hall0; push Not at hall0
                    have h0 : ∑ e ∈ Finset.univ.erase e₁, diamondCount e = 0 :=
                      Finset.sum_eq_zero hall0
                    omega
                  obtain ⟨e₂, he₂_mem, he₂_ne⟩ := hex_e₂
                  have he₁₂_ne : e₁ ≠ e₂ := (Finset.mem_erase.mp he₂_mem).1.symm
                  let c₁ : E(H) → ℕ := Function.update (fun _ ↦ 0) e₁ 1
                  let c₂ : E(H) → ℕ := Function.update c₁ e₂ 1
                  have hc₂_le : ∀ e : E(H), c₂ e ≤ diamondCount e := fun e ↦ by
                    by_cases h2 : e = e₂
                    · subst h2; simp only [c₂, Function.update_self]; omega
                    · by_cases h1 : e = e₁
                      · subst h1; simp [c₂, c₁, h2]; omega
                      · simp [c₂, c₁, h1, h2]
                  let hiso1 := (succDiamondCountIso H srcPort tgtPort (fun _ ↦ 0)
                    hsrc_inj htgt_inj hsrc_ne_tgt2 e₁ (hnloop_edge e₁)).symm.trans
                    (insertDiamondIso φX (.inl (srcPort e₁)) (.inl (tgtPort e₁)))
                  have hc₁_e₂ : c₁ e₂ = 0 := by simp [c₁, he₁₂_ne.symm]
                  have hc₂_eq : c₂ = Function.update c₁ e₂ (c₁ e₂ + 1) := by
                    funext e
                    by_cases h : e = e₂
                    · subst h; simp [c₂, hc₁_e₂]
                    · simp [c₂, h]
                  have hiso2 := (succDiamondCountIso H srcPort tgtPort c₁
                    hsrc_inj htgt_inj hsrc_ne_tgt2 e₂ (hnloop_edge e₂)).symm.trans
                    (insertDiamondIso hiso1
                      (edgeTailEndpoints H srcPort tgtPort c₁ e₂).1
                      (edgeTailEndpoints H srcPort tgtPort c₁ e₂).2)
                  have htail1 : hiso1 (edgeTailEndpoints H srcPort tgtPort c₁ e₂).1 =
                      .inl (φX (.inl (srcPort e₂))) := by
                    rw [edgeTailEndpoints_fst_of_eq_zero hc₁_e₂]
                    change (insertDiamondIso φX (.inl (srcPort e₁)) (.inl (tgtPort e₁)))
                      ((succDiamondCountIso H srcPort tgtPort (fun _ ↦ 0)
                        hsrc_inj htgt_inj hsrc_ne_tgt2 e₁ (hnloop_edge e₁)).symm
                        (.inl (srcPort e₂))) = .inl (φX (.inl (srcPort e₂)))
                    rw [succDiamondCountIso_symm_inl]
                    rfl
                  have htail2 : hiso1 (edgeTailEndpoints H srcPort tgtPort c₁ e₂).2 =
                      .inl (φX (.inl (tgtPort e₂))) := by
                    rw [edgeTailEndpoints_snd]
                    change (insertDiamondIso φX (.inl (srcPort e₁)) (.inl (tgtPort e₁)))
                      ((succDiamondCountIso H srcPort tgtPort (fun _ ↦ 0)
                        hsrc_inj htgt_inj hsrc_ne_tgt2 e₁ (hnloop_edge e₁)).symm
                        (.inl (tgtPort e₂))) = .inl (φX (.inl (tgtPort e₂)))
                    rw [succDiamondCountIso_symm_inl]
                    rfl
                  have hadj₁ : graphX12.Adj (φX (.inl (srcPort e₁))) (φX (.inl (tgtPort e₁))) :=
                    φX.map_adj_iff.mpr ⟨hsrc_ne_tgt e₁, Or.inr ⟨e₁, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
                  have hadj₂ : graphX12.Adj (φX (.inl (srcPort e₂))) (φX (.inl (tgtPort e₂))) :=
                    φX.map_adj_iff.mpr ⟨hsrc_ne_tgt e₂, Or.inr ⟨e₂, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
                  have hno₁ := empty_common_nbrs_congr φX
                    (no_common_nbr_zero_diamonds_of_loopless hloopless hlink hsrc_inj htgt_inj
                      hsrc_ne_tgt2 e₁)
                  have hno₂ := empty_common_nbrs_congr φX
                    (no_common_nbr_zero_diamonds_of_loopless hloopless hlink hsrc_inj htgt_inj
                      hsrc_ne_tgt2 e₂)
                  have hsym_ne : (s(φX (.inl (srcPort e₁)), φX (.inl (tgtPort e₁))) : Sym2 _) ≠
                      s(φX (.inl (srcPort e₂)), φX (.inl (tgtPort e₂))) := by
                    intro hsym
                    rw [Sym2.eq_iff] at hsym
                    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact he₁₂_ne (hsrc_inj e₁ e₂ (Sum.inl.inj (φX.injective h1)))
                    · exact hsrc_ne_tgt2 e₁ e₂ (Sum.inl.inj (φX.injective h1))
                  have hle5_c₂ :
                      dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₂) 3 ≤ 5 := by
                    rw [hc₂_eq, dynamicChromaticNumber_congr hiso2 3, htail1, htail2]
                    exact dynamicChromaticNumber_insertTwoDiamonds_distinct_of_no_common_nbr
                      hadj₁ hno₁ hadj₂ hno₂ hsym_ne
                  have h4_c₂ :
                      4 ≤ dynamicChromaticNumber (triangleDiamondGraph H srcPort tgtPort c₂) 3 := by
                    rw [hc₂_eq, dynamicChromaticNumber_congr hiso2 3]
                    exact four_le_dynamicChromaticNumber_insertDiamond _ _ _
                  exact (dynamicChromaticNumber_triangleDiamondGraph_le_of_le srcPort tgtPort c₂
                    diamondCount hsrc_ne_tgt hsrc_inj htgt_inj hsrc_ne_tgt2 hc₂_le
                    (fun e _ ↦ hnloop_edge e) h4_c₂).trans hle5_c₂
          · -- Subcase 3: F0 is neither triangularPrism nor graphX12!
            -- Then dynamicChromaticNumber F0 3 ≤ 5 by dynamicChromaticNumber_hamBaseGraph_le_five!
            have hle5_F0 : dynamicChromaticNumber F0 3 ≤ 5 := by
              rw [dynamicChromaticNumber_congr isoHam 3]
              exact dynamicChromaticNumber_hamBaseGraph_le_five hr_ge2 hr_even hPrism hX12
            have h4_F0 : 4 ≤ dynamicChromaticNumber F0 3 := by
              rw [dynamicChromaticNumber_congr isoHam 3]
              have : Nonempty (Fin r × Fin 3) := ⟨(⟨0, by omega⟩, 0)⟩
              exact (IsRegularOfDegree.dynamicChromaticNumber_three_bounds
                hamBaseGraph_isRegularOfDegree_three).1
            exact (dynamicChromaticNumber_triangleDiamondGraph_le_of_le srcPort tgtPort
              (fun _ ↦ 0) diamondCount hsrc_ne_tgt hsrc_inj htgt_inj hsrc_ne_tgt2
              (fun _ ↦ Nat.zero_le _) (fun e _ ↦ hnloop_edge e) h4_F0).trans hle5_F0

/-- Square-chromatic form of Theorem 8: for any finite Hamiltonian
claw-free `3`-regular simple graph `G`, $\chi(G^2) \le 5$ if and only if `G` is not isomorphic to
any of $C_3 \square K_2$, $X_{12}$, $X_{16}^1$, or $X_{16}^2$. -/
theorem chromaticNumber_square_le_five_iff_of_isHamiltonian_of_isClawFree_of_isRegularOfDegree_three
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (hHam : G.IsHamiltonian) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    G.square.chromaticNumber ≤ 5 ↔ ¬ IsExceptionalHamClawFreeCubic G := by
  have heq : G.square.chromaticNumber = (dynamicChromaticNumber G 3 : ℕ∞) := by
    rw [coe_dynamicChromaticNumber_eq_dynamicChromaticNumberENat,
      IsRegularOfDegree.dynamicChromaticNumberENat_eq_square_chromaticNumber hreg]
  rw [heq, show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, ENat.natCast_le_natCast]
  exact dynamicChromaticNumber_le_five_iff_of_isHamiltonian_of_isClawFree_of_isRegularOfDegree_three
    hHam hcf hreg

end MainTheorem

section Witnesses

private def diamondRingThreeCycle : (diamondRingGraph 3).Walk (0, 0) (0, 0) :=
  .cons (v := (0, 1)) (by decide) (.cons (v := (0, 2)) (by decide)
    (.cons (v := (0, 3)) (by decide) (.cons (v := (1, 0)) (by decide)
      (.cons (v := (1, 1)) (by decide) (.cons (v := (1, 2)) (by decide)
        (.cons (v := (1, 3)) (by decide) (.cons (v := (2, 0)) (by decide)
          (.cons (v := (2, 1)) (by decide) (.cons (v := (2, 2)) (by decide)
            (.cons (v := (2, 3)) (by decide) (.cons (v := (0, 0)) (by decide) .nil)))))))))))

private instance instDecidableRelDiamondRingGraphThree : DecidableRel (diamondRingGraph 3).Adj :=
  fun u v ↦ decidable_of_iff _ (by rfl)

/-- Non-vacuity witness on the `12`-vertex ring of three diamonds (`diamondRingGraph 3`): it is
Hamiltonian, claw-free, `3`-regular, non-exceptional, and satisfies $\chi_3^d \le 5$. -/
theorem diamondRingGraph_three_witness :
    (diamondRingGraph 3).IsHamiltonian ∧
      (diamondRingGraph 3).IsClawFree ∧
      (diamondRingGraph 3).IsRegularOfDegree 3 ∧
      ¬ IsExceptionalHamClawFreeCubic (diamondRingGraph 3) ∧
      dynamicChromaticNumber (diamondRingGraph 3) 3 ≤ 5 := by
  have hHam : (diamondRingGraph 3).IsHamiltonian :=
    (show diamondRingThreeCycle.IsHamiltonianCycle from
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          ⟨(Walk.isPath_def _).mpr (by decide), by decide⟩, rfl⟩).isHamiltonian
  have hreg : (diamondRingGraph 3).IsRegularOfDegree 3 := by
    intro u; rw [← (diamondRingGraph 3).card_neighborFinset_eq_degree]
    revert u; decide
  have hcf : (diamondRingGraph 3).IsClawFree := by
    intro u t hsub hnt
    have hsub' : t ⊆ (diamondRingGraph 3).neighborFinset u := fun x hx ↦
      (mem_neighborFinset _ _ _).mpr (hsub hx)
    have hcard_nbr : ((diamondRingGraph 3).neighborFinset u).card = 3 := by
      rw [card_neighborFinset_eq_degree, hreg u]
    have heq : t = (diamondRingGraph 3).neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub' (by rw [hcard_nbr, hnt.2])
    have hex_adj : ∀ v : Fin 3 × Fin 4, ∃ a b : Fin 3 × Fin 4,
        (diamondRingGraph 3).Adj v a ∧ (diamondRingGraph 3).Adj v b ∧
        (diamondRingGraph 3).Adj a b := by
      decide
    obtain ⟨a, b, hva, hvb, hab⟩ := hex_adj u
    exact hnt.1 (heq ▸ (mem_neighborFinset _ _ _).mpr hva)
      (heq ▸ (mem_neighborFinset _ _ _).mpr hvb) hab.ne hab
  have hle5 : dynamicChromaticNumber (diamondRingGraph 3) 3 ≤ 5 :=
    dynamicChromaticNumber_le_five_of_isRingOfDiamonds ⟨3, by decide, ⟨RelIso.refl _⟩⟩
  have hnotEx : ¬ IsExceptionalHamClawFreeCubic (diamondRingGraph 3) :=
    (dynamicChromaticNumber_le_five_iff_of_isHamiltonian_of_isClawFree_of_isRegularOfDegree_three
      hHam hcf hreg).mp hle5
  exact ⟨hHam, hcf, hreg, hnotEx, hle5⟩

/-- Compiling counterexample for `README.md#formalization-notes` Item 1: $C_{12}(1, 3)$
(`circulantOneThree 12`) is finite, simple, and `4`-regular (`d = 4`), yet for `r = 3` satisfies
`dynamicChromaticNumber (circulantOneThree 12) 3 = 4 ≠ 6 = χ((circulantOneThree 12)^2)`. -/
theorem errata_regular_square_counterexample :
    (circulantOneThree 12).IsRegularOfDegree 4 ∧
      dynamicChromaticNumber (circulantOneThree 12) 3 = 4 ∧
      (circulantOneThree 12).square.chromaticNumber.toNat = 6 ∧
      dynamicChromaticNumber (circulantOneThree 12) 3 ≠
        (circulantOneThree 12).square.chromaticNumber.toNat := by
  have hreg := isRegularOfDegree_four_circulantOneThree (p := 12) (by decide)
  have h3 : dynamicChromaticNumber (circulantOneThree 12) 3 = 4 := by
    rw [dynamicChromaticNumber_circulantOneThree_three (by decide)]; decide
  have hsq : (circulantOneThree 12).square.chromaticNumber.toNat = 6 := by
    rw [chromaticNumber_square_circulantOneThree (by decide)]
    simp
  exact ⟨hreg, h3, hsq, by omega⟩

end Witnesses

end Papers.arxiv_2610_09565
