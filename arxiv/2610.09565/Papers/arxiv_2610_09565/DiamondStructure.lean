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

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2610_09565.DynamicColoring
public import Papers.arxiv_2610_09565.IncidenceChoosability
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Diamond Structure and Preservation Bounds for 3-Dynamic Colorings

This module formalizes the foundational diamond-chain constructions and $3$-dynamic coloring
preservation results for claw-free cubic graphs under standard Lean axioms:

1. **Rings of diamonds (`diamondRingGraph`, `IsRingOfDiamonds`)**: canonical rings of $m \ge 2$
   diamonds (`K_4 - e`) on `Fin m × Fin 4`, proving
   `dynamicChromaticNumber_le_five_of_isRingOfDiamonds` and the exact value
   `dynamicChromaticNumber_eq_four_of_isRingOfDiamonds`.
2. **Strings of diamonds (`replaceEdgeWithDiamonds`, `addDiamondString`)**: edge-replacement and
   triangle-edge-insertion diamond string operations together with the two preservation bounds
   `dynamicChromaticNumber_le_of_isObtainedByReplacingEdgeWithDiamonds` and
   `dynamicChromaticNumber_le_max_six_of_isObtainedByAddingDiamondString`.
3. **Triangle--diamond expansions (`triangleDiamondGraph`, `TriangleDiamondNode`)**: canonical
   replacement of every vertex of a multigraph $H$ by a triangle and every edge by a possibly
   empty string of diamonds, together with the multigraph degree/port correspondence predicate
   `IsTriangleDiamondExpansion`.

The extended Oum decomposition, claw-free cubic upper bound $\chi_3^d(G) \le 6$, and bridgeless
specialization are built on top of this module in
`Papers.arxiv_2610_09565.DiamondStructure.Oum`.

## Main declarations

- `Papers.arxiv_2610_09565.diamondRingGraph`, `Papers.arxiv_2610_09565.IsRingOfDiamonds`,
  `Papers.arxiv_2610_09565.dynamicChromaticNumber_eq_four_of_isRingOfDiamonds`,
  `Papers.arxiv_2610_09565.dynamicChromaticNumber_le_five_of_isRingOfDiamonds`
- `Papers.arxiv_2610_09565.replaceEdgeWithDiamonds`,
  `Papers.arxiv_2610_09565.IsObtainedByReplacingEdgeWithDiamonds`,
  `Papers.arxiv_2610_09565.addDiamondString`,
  `Papers.arxiv_2610_09565.IsObtainedByAddingDiamondString`,
  `Papers.arxiv_2610_09565.dynamicChromaticNumber_le_of_isObtainedByReplacingEdgeWithDiamonds`,
  `Papers.arxiv_2610_09565.dynamicChromaticNumber_le_max_six_of_isObtainedByAddingDiamondString`
- `Papers.arxiv_2610_09565.TriangleDiamondNode`,
  `Papers.arxiv_2610_09565.triangleDiamondGraph`,
  `Papers.arxiv_2610_09565.IsTriangleDiamondExpansion`

## Source correspondence

Corresponds to `sections/cubic.tex` (lines 1--143):

- Lines 4--14: `diamondRingGraph`, `IsRingOfDiamonds`,
  `dynamicChromaticNumber_eq_four_of_isRingOfDiamonds`,
  `dynamicChromaticNumber_le_five_of_isRingOfDiamonds`.
- Lines 64--126: `replaceEdgeWithDiamonds`,
  `IsObtainedByReplacingEdgeWithDiamonds`, `addDiamondString`, `IsObtainedByAddingDiamondString`,
  `dynamicChromaticNumber_le_of_isObtainedByReplacingEdgeWithDiamonds`,
  `dynamicChromaticNumber_le_max_six_of_isObtainedByAddingDiamondString`.
- Lines 131--143: `TriangleDiamondNode`, `triangleDiamondGraph`, `IsTriangleDiamondExpansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

private lemma encard_triple_le_image {α β : Type*} {s : Set α} {f : α → β} (c₁ c₂ c₃ : β)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (h1 : ∃ x ∈ s, f x = c₁) (h2 : ∃ x ∈ s, f x = c₂) (h3 : ∃ x ∈ s, f x = c₃) :
    min (3 : ℕ∞) s.encard ≤ (f '' s).encard := by
  refine le_trans (min_le_left _ _) ?_
  have hsub : ({c₁, c₂, c₃} : Set β) ⊆ f '' s := by
    rintro c (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3
  have hcard : ({c₁, c₂, c₃} : Set β).encard = 3 := by
    rw [Set.encard_insert_of_notMem, Set.encard_pair h23]
    · norm_num
    · simp [h12, h13]
  exact hcard ▸ Set.encard_le_encard hsub

/-! ### 1. Rings of Diamonds -/

section DiamondRings

/-- The canonical ring of `m` diamonds (`K₄ - e`) on `Fin m × Fin 4`: each block `(i, ·)` induces
`diamondGraph`, and for `2 ≤ m` vertex `(i, 3)` is joined cyclically to `(i + 1 mod m, 0)`. -/
def diamondRingGraph (m : ℕ) : SimpleGraph (Fin m × Fin 4) where
  Adj u v :=
    (u.1 = v.1 ∧ diamondGraph.Adj u.2 v.2) ∨
      (2 ≤ m ∧ ((v.1.1 = (u.1.1 + 1) % m ∧ u.2 = 3 ∧ v.2 = 0) ∨
        (u.1.1 = (v.1.1 + 1) % m ∧ v.2 = 3 ∧ u.2 = 0)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨hm, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨hm, Or.inr ⟨h1, h2, h3⟩⟩
    · exact Or.inr ⟨hm, Or.inl ⟨h1, h2, h3⟩⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨_, ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩⟩
    · exact diamondGraph.loopless.irrefl _ h2
    · exact absurd (h2.symm.trans h3) (by decide)
    · exact absurd (h3.symm.trans h2) (by decide)⟩

/-- Definitional expansion of `diamondRingGraph`. -/
theorem diamondRingGraph_def (m : ℕ) :
    diamondRingGraph m =
      { Adj := fun u v ↦
          (u.1 = v.1 ∧ diamondGraph.Adj u.2 v.2) ∨
            (2 ≤ m ∧ ((v.1.1 = (u.1.1 + 1) % m ∧ u.2 = 3 ∧ v.2 = 0) ∨
              (u.1.1 = (v.1.1 + 1) % m ∧ v.2 = 3 ∧ u.2 = 0)))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨h1, h2⟩ | ⟨hm, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨hm, Or.inr ⟨h1, h2, h3⟩⟩
          · exact Or.inr ⟨hm, Or.inl ⟨h1, h2, h3⟩⟩⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨_, h2⟩ | ⟨_, ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩⟩
          · exact diamondGraph.loopless.irrefl _ h2
          · exact absurd (h2.symm.trans h3) (by decide)
          · exact absurd (h3.symm.trans h2) (by decide)⟩ } :=
  rfl

/-- Adjacency characterization for `diamondRingGraph`. -/
@[simp, grind =]
lemma diamondRingGraph_adj (m : ℕ) {u v : Fin m × Fin 4} :
    (diamondRingGraph m).Adj u v ↔
      (u.1 = v.1 ∧ diamondGraph.Adj u.2 v.2) ∨
        (2 ≤ m ∧ ((v.1.1 = (u.1.1 + 1) % m ∧ u.2 = 3 ∧ v.2 = 0) ∨
          (u.1.1 = (v.1.1 + 1) % m ∧ v.2 = 3 ∧ u.2 = 0))) :=
  Iff.rfl

/-- Decidable adjacency for `diamondRingGraph`. -/
instance instDecidableRelDiamondRingGraph (m : ℕ) :
    DecidableRel (diamondRingGraph m).Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∨ _))

/-- A simple graph `G` is a **ring of diamonds** if it is isomorphic to `diamondRingGraph m` for
some `m ≥ 2`. -/
def IsRingOfDiamonds {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g diamondRingGraph m)

/-- Definitional expansion of `IsRingOfDiamonds`. -/
theorem isRingOfDiamonds_def {V : Type*} (G : SimpleGraph V) :
    IsRingOfDiamonds G = ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g diamondRingGraph m) :=
  rfl

/-- Logical characterization of `IsRingOfDiamonds`. -/
@[simp, grind =]
lemma isRingOfDiamonds_iff {V : Type*} (G : SimpleGraph V) :
    IsRingOfDiamonds G ↔ ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g diamondRingGraph m) :=
  Iff.rfl

/-- `IsRingOfDiamonds` is invariant under graph isomorphism. -/
theorem IsRingOfDiamonds.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsRingOfDiamonds G ↔ IsRingOfDiamonds H :=
  ⟨fun ⟨m, hm, ⟨φ⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans φ⟩⟩,
    fun ⟨m, hm, ⟨φ⟩⟩ ↦ ⟨m, hm, ⟨e.trans φ⟩⟩⟩

private lemma mod_succ_eq_iff {m : ℕ} (hm : 2 ≤ m) {a b : Fin m} :
    b.1 = (a.1 + 1) % m ↔ a.1 = (b.1 + m - 1) % m := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases ha1 : a.1 + 1 = m
  · have hmod1 : (a.1 + 1) % m = 0 := by rw [ha1, Nat.mod_self]
    rw [hmod1]
    constructor
    · intro hb0; rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · intro ha'
      by_cases hb0 : b.1 = 0
      · exact hb0
      · have hbm : b.1 + m - 1 = (b.1 - 1) + m := by omega
        have hmod2 : (b.1 + m - 1) % m = b.1 - 1 := by
          rw [hbm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
  · have hmod1 : (a.1 + 1) % m = a.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    constructor
    · intro hb'
      rw [hb', show a.1 + 1 + m - 1 = a.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · intro ha'
      by_cases hb0 : b.1 = 0
      · rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega)] at ha'; omega
      · have hbm : b.1 + m - 1 = (b.1 - 1) + m := by omega
        rw [hbm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at ha'; omega

private lemma mod_succ_ne {m : ℕ} (hm : 2 ≤ m) (a : Fin m) : (a.1 + 1) % m ≠ a.1 := by
  have ha := a.isLt
  by_cases ha1 : a.1 + 1 = m
  · rw [ha1, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- For every `m ≥ 2`, `diamondRingGraph m` is `3`-regular. -/
theorem diamondRingGraph_isRegularOfDegree_three {m : ℕ} (hm : 2 ≤ m) :
    (diamondRingGraph m).IsRegularOfDegree 3 := by
  intro ⟨i, a⟩
  let next : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hip : i.1 = (prev.1 + 1) % m := (mod_succ_eq_iff hm).mpr rfl
  have hni : next ≠ i := fun h ↦ mod_succ_ne hm i (congrArg Fin.val h)
  have hpi : prev ≠ i := fun h ↦ by
    have hp := hip
    rw [h] at hp
    exact mod_succ_ne hm i hp.symm
  rw [← (diamondRingGraph m).card_neighborFinset_eq_degree]
  fin_cases a
  · have hN : (diamondRingGraph m).neighborFinset (i, 0) = {(i, 1), (i, 2), (prev, 3)} := by
      ext ⟨j, b⟩
      simp only [SimpleGraph.mem_neighborFinset, diamondRingGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨_, ⟨_, h0, _⟩ | ⟨hij, hb, _⟩⟩)
        · fin_cases b <;> simp_all
        · exact absurd h0 (by decide)
        · exact Or.inr (Or.inr ⟨Fin.ext ((mod_succ_eq_iff hm).mp hij), hb⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, by simp⟩
        · exact Or.inl ⟨rfl, by simp⟩
        · exact Or.inr ⟨hm, Or.inr ⟨hip, by simp, by simp⟩⟩
    change ((diamondRingGraph m).neighborFinset (i, 0)).card = 3
    rw [hN, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [hpi.symm]
  · have hN : (diamondRingGraph m).neighborFinset (i, 1) = {(i, 0), (i, 2), (i, 3)} := by
      ext ⟨j, b⟩
      simp only [SimpleGraph.mem_neighborFinset, diamondRingGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨_, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩)
        · fin_cases b <;> simp_all
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inl ⟨rfl, by simp⟩
    change ((diamondRingGraph m).neighborFinset (i, 1)).card = 3
    rw [hN, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
  · have hN : (diamondRingGraph m).neighborFinset (i, 2) = {(i, 0), (i, 1), (i, 3)} := by
      ext ⟨j, b⟩
      simp only [SimpleGraph.mem_neighborFinset, diamondRingGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨_, ⟨_, h2, _⟩ | ⟨_, _, h2⟩⟩)
        · fin_cases b <;> simp_all
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inl ⟨rfl, by simp⟩
    change ((diamondRingGraph m).neighborFinset (i, 2)).card = 3
    rw [hN, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
  · have hN : (diamondRingGraph m).neighborFinset (i, 3) = {(i, 1), (i, 2), (next, 0)} := by
      ext ⟨j, b⟩
      simp only [SimpleGraph.mem_neighborFinset, diamondRingGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨_, ⟨hji, _, hb⟩ | ⟨_, _, h3⟩⟩)
        · fin_cases b <;> simp_all
        · exact Or.inr (Or.inr ⟨Fin.ext hji, hb⟩)
        · exact absurd h3 (by decide)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, by simp⟩
        · exact Or.inl ⟨rfl, by simp⟩
        · exact Or.inr ⟨hm, Or.inl ⟨rfl, by simp, by simp⟩⟩
    change ((diamondRingGraph m).neighborFinset (i, 3)).card = 3
    rw [hN, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [hni.symm]

/-- Cyclic coloring `u ↦ u.2` is a `3`-dynamic `4`-coloring of `diamondRingGraph m` (`2 ≤ m`). -/
theorem isDynamicColoring_diamondRingGraph_three {m : ℕ} (hm : 2 ≤ m) :
    IsDynamicColoring (diamondRingGraph m) 3 (fun u : Fin m × Fin 4 ↦ u.2) := by
  refine ⟨fun ⟨_, a⟩ ⟨_, b⟩ hadj ↦ ?_, fun ⟨i, a⟩ ↦ ?_⟩
  · rcases hadj with ⟨_, h⟩ | ⟨_, ⟨_, h0, h3⟩ | ⟨_, h0, h3⟩⟩
    · exact h.ne
    · change a ≠ b; dsimp only at h0 h3; rw [h0, h3]; decide
    · change a ≠ b; dsimp only at h0 h3; rw [h0, h3]; decide
  · let prev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    let next : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hip : i.1 = (prev.1 + 1) % m := (mod_succ_eq_iff hm).mpr rfl
    fin_cases a
    · exact encard_triple_le_image (1 : Fin 4) 2 3 (by decide) (by decide) (by decide)
        ⟨(i, 1), by simp, rfl⟩ ⟨(i, 2), by simp, rfl⟩
        ⟨(prev, 3), by simp [hm, hip], rfl⟩
    · exact encard_triple_le_image (0 : Fin 4) 2 3 (by decide) (by decide) (by decide)
        ⟨(i, 0), by simp, rfl⟩ ⟨(i, 2), by simp, rfl⟩ ⟨(i, 3), by simp, rfl⟩
    · exact encard_triple_le_image (0 : Fin 4) 1 3 (by decide) (by decide) (by decide)
        ⟨(i, 0), by simp, rfl⟩ ⟨(i, 1), by simp, rfl⟩ ⟨(i, 3), by simp, rfl⟩
    · exact encard_triple_le_image (0 : Fin 4) 1 2 (by decide) (by decide) (by decide)
        ⟨(next, 0), by simp [next, hm], rfl⟩
        ⟨(i, 1), by simp, rfl⟩ ⟨(i, 2), by simp, rfl⟩

/-- Exact `3`-dynamic chromatic number of `diamondRingGraph m` (`2 ≤ m`):
$\chi_3^d(\mathrm{ring}_m) = 4$. -/
theorem dynamicChromaticNumber_diamondRingGraph_eq_four {m : ℕ} (hm : 2 ≤ m) :
    dynamicChromaticNumber (diamondRingGraph m) 3 = 4 := by
  refine le_antisymm ?_ ?_
  · rw [dynamicChromaticNumber_le_iff_dynamicColorable]
    exact ⟨fun u ↦ u.2, isDynamicColoring_diamondRingGraph_three hm⟩
  · have h := min_r_degree_add_one_le_dynamicChromaticNumber (diamondRingGraph m) 3
      (⟨0, by omega⟩, 0)
    rwa [diamondRingGraph_isRegularOfDegree_three hm, min_self] at h

/-- Every ring of diamonds has `3`-dynamic chromatic number equal to `4`. -/
theorem dynamicChromaticNumber_eq_four_of_isRingOfDiamonds {V : Type*}
    {G : SimpleGraph V} (h : IsRingOfDiamonds G) : dynamicChromaticNumber G 3 = 4 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := h
  rw [dynamicChromaticNumber_congr e 3, dynamicChromaticNumber_diamondRingGraph_eq_four hm]

/-- Every ring of diamonds satisfies $\chi_3^d(G) \le 5$. -/
theorem dynamicChromaticNumber_le_five_of_isRingOfDiamonds {V : Type*}
    {G : SimpleGraph V} (h : IsRingOfDiamonds G) : dynamicChromaticNumber G 3 ≤ 5 := by
  rw [dynamicChromaticNumber_eq_four_of_isRingOfDiamonds h]
  decide

end DiamondRings

/-! ### 2. Strings of Diamonds and Preservation Bounds -/

section DiamondStrings

private lemma perm_two_fin {n : ℕ} {a b a' b' : Fin n} (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ σ : Equiv.Perm (Fin n), σ a = a' ∧ σ b = b' := by
  let τ₁ := Equiv.swap a a'
  have h1 : τ₁ b ≠ a' := fun h ↦
    hab (τ₁.injective ((Equiv.swap_apply_left a a').trans h.symm))
  let τ₂ := Equiv.swap (τ₁ b) b'
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · simp [τ₁, τ₂, Equiv.swap_apply_of_ne_of_ne h1.symm hab']
  · simp [τ₂]

private lemma perm_three_fin {n : ℕ} {a b c a' b' c' : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') :
    ∃ σ : Equiv.Perm (Fin n), σ a = a' ∧ σ b = b' ∧ σ c = c' := by
  obtain ⟨σ₂, ha2, hb2⟩ := perm_two_fin hab hab'
  have hca' : σ₂ c ≠ a' := fun h ↦ hac (σ₂.injective (ha2.trans h.symm))
  have hcb' : σ₂ c ≠ b' := fun h ↦ hbc (σ₂.injective (hb2.trans h.symm))
  let τ := Equiv.swap (σ₂ c) c'
  refine ⟨σ₂.trans τ, ?_, ?_, ?_⟩
  · simp [τ, ha2, Equiv.swap_apply_of_ne_of_ne hca'.symm hac']
  · simp [τ, hb2, Equiv.swap_apply_of_ne_of_ne hcb'.symm hbc']
  · simp [τ]

/-- Replaces the edge `s(u, v)` of `F` by a string of `k` diamonds (`k = 0` leaves `F` unchanged).
The diamond chain runs from `u` to `(0, 0)` and from `(k - 1, 3)` to `v`. -/
def replaceEdgeWithDiamonds {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ) :
    SimpleGraph (V ⊕ (Fin k × Fin 4)) where
  Adj x y := match x, y with
    | .inl a, .inl b => if k = 0 then F.Adj a b else (F.deleteEdges {s(u, v)}).Adj a b
    | .inl a, .inr p => (a = u ∧ p.1.1 = 0 ∧ p.2 = 0) ∨ (a = v ∧ p.1.1 + 1 = k ∧ p.2 = 3)
    | .inr p, .inl a => (a = u ∧ p.1.1 = 0 ∧ p.2 = 0) ∨ (a = v ∧ p.1.1 + 1 = k ∧ p.2 = 3)
    | .inr p, .inr q =>
        (p.1 = q.1 ∧ diamondGraph.Adj p.2 q.2) ∨
          (p.1.1 + 1 = q.1.1 ∧ p.2 = 3 ∧ q.2 = 0) ∨
          (q.1.1 + 1 = p.1.1 ∧ q.2 = 3 ∧ p.2 = 0)
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl a => cases y with
      | inl b => dsimp only at h ⊢; split_ifs at h ⊢ <;> exact h.symm
      | inr q => exact h
    | inr p => cases y with
      | inl b => exact h
      | inr q =>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl a =>
      dsimp only at h
      split_ifs at h with hk
      · exact F.loopless.irrefl _ h
      · simp at h
    | inr p =>
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact diamondGraph.loopless.irrefl _ h2
      · omega
      · omega⟩

/-- Adjacency characterization for `replaceEdgeWithDiamonds` between original vertices. -/
@[simp, grind =]
lemma replaceEdgeWithDiamonds_adj_inl_inl {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ)
    (a b : V) :
    (replaceEdgeWithDiamonds F u v k).Adj (.inl a) (.inl b) ↔
      if k = 0 then F.Adj a b else (F.deleteEdges {s(u, v)}).Adj a b :=
  Iff.rfl

/-- Adjacency characterization for `replaceEdgeWithDiamonds` between original and diamond
vertices. -/
@[simp, grind =]
lemma replaceEdgeWithDiamonds_adj_inl_inr {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ)
    (a : V) (p : Fin k × Fin 4) :
    (replaceEdgeWithDiamonds F u v k).Adj (.inl a) (.inr p) ↔
      (a = u ∧ p.1.1 = 0 ∧ p.2 = 0) ∨ (a = v ∧ p.1.1 + 1 = k ∧ p.2 = 3) :=
  Iff.rfl

/-- Adjacency characterization for `replaceEdgeWithDiamonds` between diamond and original
vertices. -/
@[simp, grind =]
lemma replaceEdgeWithDiamonds_adj_inr_inl {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ)
    (p : Fin k × Fin 4) (a : V) :
    (replaceEdgeWithDiamonds F u v k).Adj (.inr p) (.inl a) ↔
      (a = u ∧ p.1.1 = 0 ∧ p.2 = 0) ∨ (a = v ∧ p.1.1 + 1 = k ∧ p.2 = 3) :=
  Iff.rfl

/-- Adjacency characterization for `replaceEdgeWithDiamonds` between diamond vertices. -/
@[simp, grind =]
lemma replaceEdgeWithDiamonds_adj_inr_inr {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ)
    (p q : Fin k × Fin 4) :
    (replaceEdgeWithDiamonds F u v k).Adj (.inr p) (.inr q) ↔
      (p.1 = q.1 ∧ diamondGraph.Adj p.2 q.2) ∨
        (p.1.1 + 1 = q.1.1 ∧ p.2 = 3 ∧ q.2 = 0) ∨
        (q.1.1 + 1 = p.1.1 ∧ q.2 = 3 ∧ p.2 = 0) :=
  Iff.rfl

/-- Replacing an edge by `0` diamonds yields a graph isomorphic to `F`. -/
def replaceEdgeWithDiamondsZeroIso {V : Type*} (F : SimpleGraph V) (u v : V) :
    replaceEdgeWithDiamonds F u v 0 ≃g F where
  toFun := Sum.elim id (fun p ↦ p.1.elim0)
  invFun := Sum.inl
  left_inv x := by rcases x with a | ⟨i, _⟩; exacts [rfl, i.elim0]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with a | ⟨i, _⟩ <;> rcases y with b | ⟨j, _⟩
    · rfl
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0

/-- Predicate expressing that `G` is obtained from `F` by replacing an edge `uv` of `F` with a
(possibly empty) string of diamonds. -/
def IsObtainedByReplacingEdgeWithDiamonds {V W : Type*} (F : SimpleGraph V)
    (G : SimpleGraph W) : Prop :=
  ∃ u v : V, F.Adj u v ∧ ∃ k : ℕ, Nonempty (G ≃g replaceEdgeWithDiamonds F u v k)

/-- Definitional expansion of `IsObtainedByReplacingEdgeWithDiamonds`. -/
theorem isObtainedByReplacingEdgeWithDiamonds_def {V W : Type*} (F : SimpleGraph V)
    (G : SimpleGraph W) :
    IsObtainedByReplacingEdgeWithDiamonds F G =
      ∃ u v : V, F.Adj u v ∧ ∃ k : ℕ, Nonempty (G ≃g replaceEdgeWithDiamonds F u v k) :=
  rfl

/-- Adds a string of `k` diamonds joining `u` and `v` while keeping all existing edges of `F`. -/
def addDiamondString {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ) :
    SimpleGraph (V ⊕ (Fin k × Fin 4)) where
  Adj x y := match x, y with
    | .inl a, .inl b => F.Adj a b
    | .inl a, .inr p => (a = u ∧ p.1.1 = 0 ∧ p.2 = 0) ∨ (a = v ∧ p.1.1 + 1 = k ∧ p.2 = 3)
    | .inr p, .inl a => (a = u ∧ p.1.1 = 0 ∧ p.2 = 0) ∨ (a = v ∧ p.1.1 + 1 = k ∧ p.2 = 3)
    | .inr p, .inr q =>
        (p.1 = q.1 ∧ diamondGraph.Adj p.2 q.2) ∨
          (p.1.1 + 1 = q.1.1 ∧ p.2 = 3 ∧ q.2 = 0) ∨
          (q.1.1 + 1 = p.1.1 ∧ q.2 = 3 ∧ p.2 = 0)
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl a => cases y with
      | inl b => exact h.symm
      | inr q => exact h
    | inr p => cases y with
      | inl b => exact h
      | inr q =>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl a => exact F.loopless.irrefl _ h
    | inr p =>
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact diamondGraph.loopless.irrefl _ h2
      · omega
      · omega⟩

/-- Adjacency characterization for `addDiamondString` between original vertices. -/
@[simp, grind =]
lemma addDiamondString_adj_inl_inl {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ) (a b : V) :
    (addDiamondString F u v k).Adj (.inl a) (.inl b) ↔ F.Adj a b :=
  Iff.rfl

/-- Adjacency characterization for `addDiamondString` between original and diamond vertices. -/
@[simp, grind =]
lemma addDiamondString_adj_inl_inr {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ)
    (a : V) (p : Fin k × Fin 4) :
    (addDiamondString F u v k).Adj (.inl a) (.inr p) ↔
      (a = u ∧ p.1.1 = 0 ∧ p.2 = 0) ∨ (a = v ∧ p.1.1 + 1 = k ∧ p.2 = 3) :=
  Iff.rfl

/-- Adjacency characterization for `addDiamondString` between diamond and original vertices. -/
@[simp, grind =]
lemma addDiamondString_adj_inr_inl {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ)
    (p : Fin k × Fin 4) (a : V) :
    (addDiamondString F u v k).Adj (.inr p) (.inl a) ↔
      (a = u ∧ p.1.1 = 0 ∧ p.2 = 0) ∨ (a = v ∧ p.1.1 + 1 = k ∧ p.2 = 3) :=
  Iff.rfl

/-- Adjacency characterization for `addDiamondString` between diamond vertices. -/
@[simp, grind =]
lemma addDiamondString_adj_inr_inr {V : Type*} (F : SimpleGraph V) (u v : V) (k : ℕ)
    (p q : Fin k × Fin 4) :
    (addDiamondString F u v k).Adj (.inr p) (.inr q) ↔
      (p.1 = q.1 ∧ diamondGraph.Adj p.2 q.2) ∨
        (p.1.1 + 1 = q.1.1 ∧ p.2 = 3 ∧ q.2 = 0) ∨
        (q.1.1 + 1 = p.1.1 ∧ q.2 = 3 ∧ p.2 = 0) :=
  Iff.rfl

/-- Predicate expressing that `G` is obtained from `F` by adding a nonempty string of diamonds
joining `u` and `v`. -/
def IsObtainedByAddingDiamondString {V W : Type*} (F : SimpleGraph V) (u v : V)
    (G : SimpleGraph W) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃g addDiamondString F u v k)

/-- Definitional expansion of `IsObtainedByAddingDiamondString`. -/
theorem isObtainedByAddingDiamondString_def {V W : Type*} (F : SimpleGraph V) (u v : V)
    (G : SimpleGraph W) :
    IsObtainedByAddingDiamondString F u v G =
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃g addDiamondString F u v k) :=
  rfl

private lemma encard_eq_of_bij_set {α β γ : Type*} {s : Set α} {t : Set β} {f : α → γ} {g : β → γ}
    (h1 : ∀ a ∈ s, ∃ b ∈ t, f a = g b) (h2 : ∀ b ∈ t, ∃ a ∈ s, g b = f a) :
    (f '' s).encard = (g '' t).encard := by
  have heq : f '' s = g '' t := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩; obtain ⟨b, hb, hab⟩ := h1 a ha; exact ⟨b, hb, hab.symm⟩
    · rintro ⟨b, hb, rfl⟩; obtain ⟨a, ha, hab⟩ := h2 b hb; exact ⟨a, ha, hab.symm⟩
  rw [heq]

private lemma diamondChain_dynamic_at {V : Type*} {k : ℕ}
    {G : SimpleGraph (V ⊕ (Fin k × Fin 4))} {α : Type*} {ψ : V ⊕ (Fin k × Fin 4) → α}
    (uCol vCol col0 col1 col2 col3 : α)
    (h12 : col1 ≠ col2) (h01 : col0 ≠ col1) (h02 : col0 ≠ col2) (h03 : col0 ≠ col3)
    (h13 : col1 ≠ col3) (h23 : col2 ≠ col3)
    (hu1 : uCol ≠ col1) (hu2 : uCol ≠ col2) (hv1 : vCol ≠ col1) (hv2 : vCol ≠ col2)
    (h_block : ∀ (i : Fin k) (a b : Fin 4), diamondGraph.Adj a b →
      G.Adj (.inr (i, a)) (.inr (i, b)))
    (h_link : ∀ i : Fin k, (hi : i.1 + 1 < k) →
      G.Adj (.inr (i, 3)) (.inr (⟨i.1 + 1, hi⟩, 0)))
    (h_end0 : ∀ i : Fin k, i.1 = 0 → ∃ y, G.Adj (.inr (i, 0)) y ∧ ψ y = uCol)
    (h_end3 : ∀ i : Fin k, i.1 + 1 = k → ∃ y, G.Adj (.inr (i, 3)) y ∧ ψ y = vCol)
    (h_col : ∀ i : Fin k, ψ (.inr (i, 0)) = col0 ∧ ψ (.inr (i, 1)) = col1 ∧
      ψ (.inr (i, 2)) = col2 ∧ ψ (.inr (i, 3)) = col3)
    (i : Fin k) (a : Fin 4) :
    min (3 : ℕ∞) (G.neighborSet (.inr (i, a))).encard ≤
      (ψ '' G.neighborSet (.inr (i, a))).encard := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := h_col i
  have hik : i.1 < k := i.isLt
  fin_cases a
  · by_cases h0 : i.1 = 0
    · obtain ⟨y, hyadj, hycol⟩ := h_end0 i h0
      exact encard_triple_le_image col1 col2 uCol h12 hu1.symm hu2.symm
        ⟨.inr (i, 1), h_block i 0 1 (by simp), hi1⟩
        ⟨.inr (i, 2), h_block i 0 2 (by simp), hi2⟩
        ⟨y, hyadj, hycol⟩
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero h0
      let prev : Fin k := ⟨i.1 - 1, by omega⟩
      have hsucc : prev.1 + 1 < k := by
        change (i.1 - 1) + 1 < k
        omega
      have hlink' := (h_link prev hsucc).symm
      have heq : (⟨prev.1 + 1, hsucc⟩ : Fin k) = i :=
        Fin.ext (by change (i.1 - 1) + 1 = i.1; omega)
      rw [heq] at hlink'
      exact encard_triple_le_image col1 col2 col3 h12 h13 h23
        ⟨.inr (i, 1), h_block i 0 1 (by simp), hi1⟩
        ⟨.inr (i, 2), h_block i 0 2 (by simp), hi2⟩
        ⟨.inr (prev, 3), hlink', (h_col prev).2.2.2⟩
  · exact encard_triple_le_image col0 col2 col3 h02 h03 h23
      ⟨.inr (i, 0), h_block i 1 0 (by simp), hi0⟩
      ⟨.inr (i, 2), h_block i 1 2 (by simp), hi2⟩
      ⟨.inr (i, 3), h_block i 1 3 (by simp), hi3⟩
  · exact encard_triple_le_image col0 col1 col3 h01 h03 h13
      ⟨.inr (i, 0), h_block i 2 0 (by simp), hi0⟩
      ⟨.inr (i, 1), h_block i 2 1 (by simp), hi1⟩
      ⟨.inr (i, 3), h_block i 2 3 (by simp), hi3⟩
  · by_cases hk : i.1 + 1 = k
    · obtain ⟨y, hyadj, hycol⟩ := h_end3 i hk
      exact encard_triple_le_image col1 col2 vCol h12 hv1.symm hv2.symm
        ⟨.inr (i, 1), h_block i 3 1 (by simp), hi1⟩
        ⟨.inr (i, 2), h_block i 3 2 (by simp), hi2⟩
        ⟨y, hyadj, hycol⟩
    · have hsucc : i.1 + 1 < k := by omega
      let next : Fin k := ⟨i.1 + 1, hsucc⟩
      exact encard_triple_le_image col1 col2 col0 h12 h01.symm h02.symm
        ⟨.inr (i, 1), h_block i 3 1 (by simp), hi1⟩
        ⟨.inr (i, 2), h_block i 3 2 (by simp), hi2⟩
        ⟨.inr (next, 0), h_link i hsucc, (h_col next).1⟩

private lemma replaceEdge_neighbor_encard_eq {V α : Type*} {F : SimpleGraph V}
    {u v x y : V} {m : ℕ} (hne_uv : u ≠ v) (hxy : F.Adj x y) (hpair : s(x, y) = s(u, v))
    (p_end : Fin (m + 1) × Fin 4) {φ : V → α} {ψ : V ⊕ (Fin (m + 1) × Fin 4) → α}
    (hψ_inl : ∀ w : V, ψ (.inl w) = φ w) (hψ_end : ψ (.inr p_end) = φ y)
    (h_end_adj : (replaceEdgeWithDiamonds F u v (m + 1)).Adj (.inl x) (.inr p_end))
    (h_only_end : ∀ p : Fin (m + 1) × Fin 4,
      (replaceEdgeWithDiamonds F u v (m + 1)).Adj (.inl x) (.inr p) → p = p_end) :
    (ψ '' (replaceEdgeWithDiamonds F u v (m + 1)).neighborSet (.inl x)).encard =
        (φ '' F.neighborSet x).encard ∧
      ((replaceEdgeWithDiamonds F u v (m + 1)).neighborSet (.inl x)).encard =
        (F.neighborSet x).encard := by
  classical
  let G := replaceEdgeWithDiamonds F u v (m + 1)
  let g : V → V ⊕ (Fin (m + 1) × Fin 4) := fun w ↦ if w = y then .inr p_end else .inl w
  have hg_bij : Set.BijOn g (F.neighborSet x) (G.neighborSet (.inl x)) := by
    refine ⟨fun w hw ↦ ?_, fun w₁ _ w₂ _ hw ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hwy : w = y
      · subst hwy; simpa [g, G] using h_end_adj
      · have hne_e : s(x, w) ≠ s(u, v) := by
          intro he
          rw [← hpair, Sym2.eq_iff] at he
          rcases he with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hwy rfl
          · rw [Sym2.eq_iff] at hpair
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne_uv h1
            · exact hne_uv h1.symm
        simp only [G, g, hwy, ↓reduceIte, mem_neighborSet, replaceEdgeWithDiamonds_adj_inl_inl,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hw, hne_e⟩
    · by_cases hw1 : w₁ = y <;> by_cases hw2 : w₂ = y <;> simp_all [g]
    · rcases z with w | p
      · simp only [G, mem_neighborSet, replaceEdgeWithDiamonds_adj_inl_inl, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, deleteEdges_adj, Set.mem_singleton_iff] at hz
        have hwy : w ≠ y := fun h ↦ hz.2 (by rw [← hpair, h])
        exact ⟨w, hz.1, by simp [g, hwy]⟩
      · exact ⟨y, hxy, by simp [g, h_only_end p hz]⟩
  have hg_col : ∀ w ∈ F.neighborSet x, ψ (g w) = φ w := fun w _ ↦ by
    by_cases hwy : w = y
    · subst hwy; simpa [g] using hψ_end
    · simpa [g, hwy] using hψ_inl w
  refine ⟨encard_eq_of_bij_set
    (fun z hz ↦ by obtain ⟨w, hw, rfl⟩ := hg_bij.2.2 hz; exact ⟨w, hw, hg_col w hw⟩)
    (fun w hw ↦ ⟨g w, hg_bij.1 hw, (hg_col w hw).symm⟩),
    (Set.encard_congr (hg_bij.equiv g)).symm⟩

/-- Replacing an adjacent edge `s(u, v)` with `k` diamonds does not increase `χ₃ᵈ` whenever
`4 ≤ χ₃ᵈ(F)`. -/
theorem dynamicChromaticNumber_replaceEdgeWithDiamonds_le {V : Type*} [Finite V]
    {F : SimpleGraph V} {u v : V} (huv : F.Adj u v)
    (h4 : 4 ≤ dynamicChromaticNumber F 3) (k : ℕ) :
    dynamicChromaticNumber (replaceEdgeWithDiamonds F u v k) 3 ≤ dynamicChromaticNumber F 3 := by
  classical
  cases k with
  | zero =>
    rw [dynamicChromaticNumber_congr (replaceEdgeWithDiamondsZeroIso F u v) 3]
  | succ m =>
    let k0 := dynamicChromaticNumber F 3
    have hk4 : 4 ≤ k0 := h4
    obtain ⟨φ₀, hφ₀⟩ := exists_isDynamicColoring_dynamicChromaticNumber F 3
    let c : Fin 4 → Fin k0 := Fin.castLE hk4
    have hc_inj : Function.Injective c := Fin.castLE_injective hk4
    obtain ⟨σ, hσu, hσv⟩ := perm_two_fin (hφ₀.adj_ne huv) (hc_inj.ne (by decide : (0 : Fin 4) ≠ 3))
    let φ : V → Fin k0 := σ ∘ φ₀
    have hφ : IsDynamicColoring F 3 φ := hφ₀.comp_injective σ.injective
    let dcol : Fin 4 → Fin k0 := ![c 3, c 1, c 2, c 0]
    have hdcol_inj : Function.Injective dcol := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij (hc_inj.ne (by decide))
    let ψ : V ⊕ (Fin (m + 1) × Fin 4) → Fin k0 := Sum.elim φ (fun p ↦ dcol p.2)
    have hne_uv : u ≠ v := huv.ne
    rw [dynamicChromaticNumber_le_iff_dynamicColorable]
    refine ⟨ψ, fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
      · simp only [replaceEdgeWithDiamonds_adj_inl_inl, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, deleteEdges_adj] at hxy
        exact hφ.adj_ne hxy.1
      · simp only [replaceEdgeWithDiamonds_adj_inl_inr] at hxy
        rcases hxy with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
        · change φ a ≠ dcol 0; rw [show φ a = c 0 from hσu]; exact hc_inj.ne (by decide)
        · change φ a ≠ dcol 3; rw [show φ a = c 3 from hσv]; exact hc_inj.ne (by decide)
      · simp only [replaceEdgeWithDiamonds_adj_inr_inl] at hxy
        rcases hxy with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
        · change dcol 0 ≠ φ b; rw [show φ b = c 0 from hσu]; exact hc_inj.ne (by decide)
        · change dcol 3 ≠ φ b; rw [show φ b = c 3 from hσv]; exact hc_inj.ne (by decide)
      · simp only [replaceEdgeWithDiamonds_adj_inr_inr] at hxy
        rcases hxy with ⟨_, hab⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact hdcol_inj.ne hab.ne
        · exact hc_inj.ne (by decide)
        · exact hc_inj.ne (by decide)
    · rcases z with x | ⟨i, a⟩
      · by_cases hxu : x = u
        · subst hxu
          have heq := replaceEdge_neighbor_encard_eq (m := m) hne_uv huv rfl
            (⟨0, Nat.succ_pos m⟩, 0) (fun _ ↦ rfl)
            (show ψ (.inr (⟨0, Nat.succ_pos m⟩, 0)) = φ v from hσv.symm)
            (by simp) (fun p hp ↦ by
              simp only [replaceEdgeWithDiamonds_adj_inl_inr] at hp
              rcases hp with ⟨_, h0, ha0⟩ | ⟨hx, _, _⟩
              · ext <;> simp_all
              · exact absurd hx hne_uv)
          rw [heq.1, heq.2]; exact hφ.2 x
        · by_cases hxv : x = v
          · subst hxv
            have heq := replaceEdge_neighbor_encard_eq (m := m) hne_uv huv.symm
              (Sym2.eq_swap) (⟨m, Nat.lt_succ_self m⟩, 3) (fun _ ↦ rfl)
              (show ψ (.inr (⟨m, Nat.lt_succ_self m⟩, 3)) = φ u from hσu.symm)
              (by simp) (fun p hp ↦ by
                simp only [replaceEdgeWithDiamonds_adj_inl_inr] at hp
                rcases hp with ⟨hx, _, _⟩ | ⟨_, hm, ha3⟩
                · exact absurd hx.symm hne_uv
                · exact Prod.ext (Fin.ext (by simpa using hm)) ha3)
            rw [heq.1, heq.2]; exact hφ.2 x
          · have hg_bij : Set.BijOn Sum.inl (F.neighborSet x)
                ((replaceEdgeWithDiamonds F u v (m + 1)).neighborSet (.inl x)) := by
              refine ⟨fun w hw ↦ ?_, fun _ _ _ _ h ↦ Sum.inl_injective h, fun z hz ↦ ?_⟩
              · simp only [mem_neighborSet, replaceEdgeWithDiamonds_adj_inl_inl,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, deleteEdges_adj,
                  Set.mem_singleton_iff, Sym2.eq_iff]
                exact ⟨hw, fun h ↦ h.elim (fun h' ↦ hxu h'.1) (fun h' ↦ hxv h'.1)⟩
              · rcases z with w | p
                · simp only [mem_neighborSet, replaceEdgeWithDiamonds_adj_inl_inl,
                    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    deleteEdges_adj] at hz
                  exact ⟨w, hz.1, rfl⟩
                · simp only [mem_neighborSet, replaceEdgeWithDiamonds_adj_inl_inr] at hz
                  rcases hz with ⟨hx, _⟩ | ⟨hx, _⟩ <;> contradiction
            have him : (ψ '' (replaceEdgeWithDiamonds F u v (m + 1)).neighborSet (.inl x)).encard =
                (φ '' F.neighborSet x).encard :=
              encard_eq_of_bij_set
                (fun z hz ↦ by obtain ⟨w, hw, rfl⟩ := hg_bij.2.2 hz; exact ⟨w, hw, rfl⟩)
                (fun w hw ↦ ⟨.inl w, hg_bij.1 hw, rfl⟩)
            have hnc : ((replaceEdgeWithDiamonds F u v (m + 1)).neighborSet (.inl x)).encard =
                (F.neighborSet x).encard :=
              (Set.encard_congr (hg_bij.equiv Sum.inl)).symm
            rw [him, hnc]; exact hφ.2 x
      · exact diamondChain_dynamic_at (G := replaceEdgeWithDiamonds F u v (m + 1)) (ψ := ψ)
          (c 0) (c 3) (c 3) (c 1) (c 2) (c 0)
          (hc_inj.ne (by decide)) (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
          (hc_inj.ne (by decide)) (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
          (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
          (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
          (fun j a' b' hab ↦ Or.inl ⟨rfl, hab⟩)
          (fun j hj ↦ Or.inr (Or.inl ⟨by simp, rfl, rfl⟩))
          (fun j hj0 ↦ ⟨.inl u, Or.inl ⟨rfl, hj0, rfl⟩, hσu⟩)
          (fun j hjm ↦ ⟨.inl v, Or.inr ⟨rfl, hjm, rfl⟩, hσv⟩)
          (fun j ↦ ⟨rfl, rfl, rfl, rfl⟩) i a

/-- If `F` has maximum degree `3` and `G` is obtained from `F` by replacing an edge `uv` with a
string of diamonds, then $\chi_3^d(G) \le \chi_3^d(F)$. -/
theorem dynamicChromaticNumber_le_of_isObtainedByReplacingEdgeWithDiamonds {V W : Type*}
    [Fintype V] {F : SimpleGraph V} [DecidableRel F.Adj] {G : SimpleGraph W}
    (hmax : F.maxDegree = 3) (hG : IsObtainedByReplacingEdgeWithDiamonds F G) :
    dynamicChromaticNumber G 3 ≤ dynamicChromaticNumber F 3 := by
  have hne : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    simp [maxDegree_of_subsingleton] at hmax
  obtain ⟨x, hx⟩ := F.exists_maximal_degree_vertex
  have hdeg3 : F.degree x = 3 := hx.symm.trans hmax
  have h4 : 4 ≤ dynamicChromaticNumber F 3 := by
    have h := min_r_degree_add_one_le_dynamicChromaticNumber F 3 x
    rwa [hdeg3, min_self] at h
  obtain ⟨u, v, huv, k, ⟨e⟩⟩ := hG
  rw [dynamicChromaticNumber_congr e 3]
  exact dynamicChromaticNumber_replaceEdgeWithDiamonds_le huv h4 k

/-- Adding a nonempty string of `k` diamonds joining two adjacent vertices `u, v` with common
neighbor `w` increases $\chi_3^d$ to at most $\max(\chi_3^d(F), 6)$. -/
theorem dynamicChromaticNumber_addDiamondString_le_max_six {V : Type*} [Finite V]
    {F : SimpleGraph V} {u v w : V}
    (huv : F.Adj u v) (huw : F.Adj u w) (hvw : F.Adj v w) (k : ℕ) (hk : 1 ≤ k) :
    dynamicChromaticNumber (addDiamondString F u v k) 3 ≤ max (dynamicChromaticNumber F 3) 6 := by
  classical
  let k0 := dynamicChromaticNumber F 3
  let M := max k0 6
  have hkM : k0 ≤ M := le_max_left _ _
  have h6M : 6 ≤ M := le_max_right _ _
  obtain ⟨φ₀, hφ₀⟩ := exists_isDynamicColoring_dynamicChromaticNumber F 3
  have hφ₁ : IsDynamicColoring F 3 (Fin.castLE hkM ∘ φ₀) :=
    hφ₀.comp_injective (Fin.castLE_injective hkM)
  let c : Fin 6 → Fin M := Fin.castLE h6M
  have hc_inj : Function.Injective c := Fin.castLE_injective h6M
  obtain ⟨σ, hσu, hσv, hσw⟩ := perm_three_fin
    (hφ₁.adj_ne huv) (hφ₁.adj_ne huw) (hφ₁.adj_ne hvw)
    (hc_inj.ne (by decide : (0 : Fin 6) ≠ 1))
    (hc_inj.ne (by decide : (0 : Fin 6) ≠ 2))
    (hc_inj.ne (by decide : (1 : Fin 6) ≠ 2))
  let φ : V → Fin M := σ ∘ Fin.castLE hkM ∘ φ₀
  have hφ : IsDynamicColoring F 3 φ := hφ₁.comp_injective σ.injective
  let dcol : Fin 4 → Fin M := ![c 3, c 2, c 5, c 4]
  have hdcol_inj : Function.Injective dcol := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (hc_inj.ne (by decide))
  let ψ : V ⊕ (Fin k × Fin 4) → Fin M := Sum.elim φ (fun p ↦ dcol p.2)
  rw [dynamicChromaticNumber_le_iff_dynamicColorable]
  refine ⟨ψ, fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
    · exact hφ.adj_ne ((addDiamondString_adj_inl_inl F u v k a b).mp hxy)
    · simp only [addDiamondString_adj_inl_inr] at hxy
      rcases hxy with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
      · change φ a ≠ dcol 0; rw [show φ a = c 0 from hσu]; exact hc_inj.ne (by decide)
      · change φ a ≠ dcol 3; rw [show φ a = c 1 from hσv]; exact hc_inj.ne (by decide)
    · simp only [addDiamondString_adj_inr_inl] at hxy
      rcases hxy with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
      · change dcol 0 ≠ φ b; rw [show φ b = c 0 from hσu]; exact hc_inj.ne (by decide)
      · change dcol 3 ≠ φ b; rw [show φ b = c 1 from hσv]; exact hc_inj.ne (by decide)
    · simp only [addDiamondString_adj_inr_inr] at hxy
      rcases hxy with ⟨_, hab⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact hdcol_inj.ne hab.ne
      · exact hc_inj.ne (by decide)
      · exact hc_inj.ne (by decide)
  · rcases z with x | ⟨i, a⟩
    · by_cases hxu : x = u
      · subst hxu
        exact encard_triple_le_image (c 1) (c 2) (c 3)
          (hc_inj.ne (by decide)) (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
          ⟨.inl v, huv, hσv⟩ ⟨.inl w, huw, hσw⟩
          ⟨.inr (⟨0, hk⟩, 0), Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
      · by_cases hxv : x = v
        · subst hxv
          exact encard_triple_le_image (c 0) (c 2) (c 4)
            (hc_inj.ne (by decide)) (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
            ⟨.inl u, huv.symm, hσu⟩ ⟨.inl w, hvw, hσw⟩
            ⟨.inr (⟨k - 1, by omega⟩, 3), Or.inr ⟨rfl, by simp; omega, rfl⟩, rfl⟩
        · have hg_bij : Set.BijOn Sum.inl (F.neighborSet x)
              ((addDiamondString F u v k).neighborSet (.inl x)) := by
            refine ⟨fun q hq ↦ (addDiamondString_adj_inl_inl F u v k x q).mpr hq,
              fun _ _ _ _ h ↦ Sum.inl_injective h, fun y hy ↦ ?_⟩
            rcases y with q | p
            · exact ⟨q, (addDiamondString_adj_inl_inl F u v k x q).mp hy, rfl⟩
            · simp only [mem_neighborSet, addDiamondString_adj_inl_inr] at hy
              rcases hy with ⟨hx, _⟩ | ⟨hx, _⟩ <;> contradiction
          have him : (ψ '' (addDiamondString F u v k).neighborSet (.inl x)).encard =
              (φ '' F.neighborSet x).encard :=
            encard_eq_of_bij_set
              (fun y hy ↦ by obtain ⟨q, hq, rfl⟩ := hg_bij.2.2 hy; exact ⟨q, hq, rfl⟩)
              (fun q hq ↦ ⟨.inl q, hg_bij.1 hq, rfl⟩)
          have hnc : ((addDiamondString F u v k).neighborSet (.inl x)).encard =
              (F.neighborSet x).encard :=
            (Set.encard_congr (hg_bij.equiv Sum.inl)).symm
          rw [him, hnc]; exact hφ.2 x
    · exact diamondChain_dynamic_at (G := addDiamondString F u v k) (ψ := ψ)
        (c 0) (c 1) (c 3) (c 2) (c 5) (c 4)
        (hc_inj.ne (by decide)) (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
        (hc_inj.ne (by decide)) (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
        (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
        (hc_inj.ne (by decide)) (hc_inj.ne (by decide))
        (fun j a' b' hab ↦ Or.inl ⟨rfl, hab⟩)
        (fun j hj ↦ Or.inr (Or.inl ⟨by simp, rfl, rfl⟩))
        (fun j hj0 ↦ ⟨.inl u, Or.inl ⟨rfl, hj0, rfl⟩, hσu⟩)
        (fun j hjk ↦ ⟨.inl v, Or.inr ⟨rfl, hjk, rfl⟩, hσv⟩)
        (fun j ↦ ⟨rfl, rfl, rfl, rfl⟩) i a

/-- Adding a nonempty string of diamonds joining two adjacent vertices `u, v` with common neighbor
`w` produces a graph `G` with $\chi_3^d(G) \le \max(\chi_3^d(F), 6)$. -/
theorem dynamicChromaticNumber_le_max_six_of_isObtainedByAddingDiamondString {V W : Type*}
    [Finite V] {F : SimpleGraph V} {G : SimpleGraph W}
    {u v w : V} (huv : F.Adj u v) (huw : F.Adj u w) (hvw : F.Adj v w)
    (hG : IsObtainedByAddingDiamondString F u v G) :
    dynamicChromaticNumber G 3 ≤ max (dynamicChromaticNumber F 3) 6 := by
  obtain ⟨k, hk, ⟨e⟩⟩ := hG
  rw [dynamicChromaticNumber_congr e 3]
  exact dynamicChromaticNumber_addDiamondString_le_max_six huv huw hvw k hk

end DiamondStrings

/-! ### 3. Triangle--Diamond Expansions -/

section TriangleDiamondExpansion

/-- Vertex indices inside the diamond chains of `triangleDiamondGraph H srcPort tgtPort
diamondCount`: `edge` selects an actual edge `e ∈ E(H)`, `idx < diamondCount e` selects the
diamond along `e`, and `vert : Fin 4` selects the vertex within `diamondGraph`. -/
@[ext]
structure TriangleDiamondNode {α β : Type*} (H : Graph α β) (diamondCount : E(H) → ℕ) where
  /-- Edge of `H` supporting the diamond string. -/
  edge : E(H)
  /-- Zero-based index of the diamond along the string for `edge`. -/
  idx : ℕ
  /-- Vertex index inside `SimpleGraph.diamondGraph`. -/
  vert : Fin 4
  /-- Bound ensuring `idx` lies in `Fin (diamondCount edge)`. -/
  idx_lt : idx < diamondCount edge

/-- Decidable equality for `TriangleDiamondNode` given `DecidableEq E(H)`. -/
instance instDecidableEqTriangleDiamondNode {α β : Type*} (H : Graph α β)
    (diamondCount : E(H) → ℕ) [DecidableEq E(H)] :
    DecidableEq (TriangleDiamondNode H diamondCount) := fun p q ↦
  if h1 : p.edge = q.edge then
    if h2 : p.idx = q.idx then
      if h3 : p.vert = q.vert then isTrue (TriangleDiamondNode.ext h1 h2 h3)
      else isFalse (fun h ↦ h3 (congrArg TriangleDiamondNode.vert h))
    else isFalse (fun h ↦ h2 (congrArg TriangleDiamondNode.idx h))
  else isFalse (fun h ↦ h1 (congrArg TriangleDiamondNode.edge h))

/-- Equivalence between `TriangleDiamondNode H diamondCount` and the sigma type
`(e : E(H)) × Fin (diamondCount e) × Fin 4`. -/
def triangleDiamondNodeEquiv {α β : Type*} (H : Graph α β) (diamondCount : E(H) → ℕ) :
    TriangleDiamondNode H diamondCount ≃ (e : E(H)) × Fin (diamondCount e) × Fin 4 where
  toFun p := ⟨p.edge, ⟨p.idx, p.idx_lt⟩, p.vert⟩
  invFun p := ⟨p.1, p.2.1.1, p.2.2, p.2.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finiteness of `TriangleDiamondNode` when `E(H)` is finite. -/
instance instFiniteTriangleDiamondNode {α β : Type*} (H : Graph α β)
    (diamondCount : E(H) → ℕ) [Finite E(H)] :
    Finite (TriangleDiamondNode H diamondCount) :=
  Finite.of_equiv _ (triangleDiamondNodeEquiv H diamondCount).symm

/-- `triangleDiamondGraph H srcPort tgtPort diamondCount` is the simple graph obtained from the
multigraph `H` by replacing each actual vertex `x ∈ V(H)` with a triangle `{x} × Fin 3` and each
actual edge `e ∈ E(H)` joining `srcPort e` and `tgtPort e` with a string of `diamondCount e`
diamonds (`0` diamonds yields a direct edge when `srcPort e ≠ tgtPort e`). -/
def triangleDiamondGraph {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ) :
    SimpleGraph ((V(H) × Fin 3) ⊕ TriangleDiamondNode H diamondCount) where
  Adj u v := match u, v with
    | .inl p, .inl q =>
        p ≠ q ∧
          ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨
            ∃ e : E(H), diamondCount e = 0 ∧
              ((p = srcPort e ∧ q = tgtPort e) ∨ (p = tgtPort e ∧ q = srcPort e)))
    | .inl p, .inr q =>
        (p = srcPort q.edge ∧ q.idx = 0 ∧ q.vert = 0) ∨
          (p = tgtPort q.edge ∧ q.idx + 1 = diamondCount q.edge ∧ q.vert = 3)
    | .inr p, .inl q =>
        (q = srcPort p.edge ∧ p.idx = 0 ∧ p.vert = 0) ∨
          (q = tgtPort p.edge ∧ p.idx + 1 = diamondCount p.edge ∧ p.vert = 3)
    | .inr p, .inr q =>
        p.edge = q.edge ∧
          ((p.idx = q.idx ∧ diamondGraph.Adj p.vert q.vert) ∨
            (p.idx + 1 = q.idx ∧ p.vert = 3 ∧ q.vert = 0) ∨
            (q.idx + 1 = p.idx ∧ q.vert = 3 ∧ p.vert = 0))
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl p => cases y with
      | inl q =>
        refine ⟨h.1.symm, ?_⟩
        rcases h.2 with ⟨h1, h2⟩ | ⟨e, he0, hpq | hpq⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨e, he0, Or.inr ⟨hpq.2, hpq.1⟩⟩
        · exact Or.inr ⟨e, he0, Or.inl ⟨hpq.2, hpq.1⟩⟩
      | inr q => exact h
    | inr p => cases y with
      | inl q => exact h
      | inr q =>
        refine ⟨h.1.symm, ?_⟩
        rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl p => exact h.1 rfl
    | inr p =>
      rcases h.2 with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact diamondGraph.loopless.irrefl _ h2
      · omega
      · omega⟩

/-- Adjacency characterization for `triangleDiamondGraph` between triangle ports. -/
@[simp, grind =]
lemma triangleDiamondGraph_adj_inl_inl {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ)
    (p q : V(H) × Fin 3) :
    (triangleDiamondGraph H srcPort tgtPort diamondCount).Adj (.inl p) (.inl q) ↔
      p ≠ q ∧
        ((p.1 = q.1 ∧ p.2 ≠ q.2) ∨
          ∃ e : E(H), diamondCount e = 0 ∧
            ((p = srcPort e ∧ q = tgtPort e) ∨ (p = tgtPort e ∧ q = srcPort e))) :=
  Iff.rfl

/-- Adjacency characterization for `triangleDiamondGraph` between triangle port and diamond node. -/
@[simp, grind =]
lemma triangleDiamondGraph_adj_inl_inr {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ)
    (p : V(H) × Fin 3) (q : TriangleDiamondNode H diamondCount) :
    (triangleDiamondGraph H srcPort tgtPort diamondCount).Adj (.inl p) (.inr q) ↔
      (p = srcPort q.edge ∧ q.idx = 0 ∧ q.vert = 0) ∨
        (p = tgtPort q.edge ∧ q.idx + 1 = diamondCount q.edge ∧ q.vert = 3) :=
  Iff.rfl

/-- Adjacency characterization for `triangleDiamondGraph` between diamond node and triangle port. -/
@[simp, grind =]
lemma triangleDiamondGraph_adj_inr_inl {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ)
    (p : TriangleDiamondNode H diamondCount) (q : V(H) × Fin 3) :
    (triangleDiamondGraph H srcPort tgtPort diamondCount).Adj (.inr p) (.inl q) ↔
      (q = srcPort p.edge ∧ p.idx = 0 ∧ p.vert = 0) ∨
        (q = tgtPort p.edge ∧ p.idx + 1 = diamondCount p.edge ∧ p.vert = 3) :=
  Iff.rfl

/-- Adjacency characterization for `triangleDiamondGraph` between diamond nodes. -/
@[simp, grind =]
lemma triangleDiamondGraph_adj_inr_inr {α β : Type*} (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ)
    (p q : TriangleDiamondNode H diamondCount) :
    (triangleDiamondGraph H srcPort tgtPort diamondCount).Adj (.inr p) (.inr q) ↔
      p.edge = q.edge ∧
        ((p.idx = q.idx ∧ diamondGraph.Adj p.vert q.vert) ∨
          (p.idx + 1 = q.idx ∧ p.vert = 3 ∧ q.vert = 0) ∨
          (q.idx + 1 = p.idx ∧ q.vert = 3 ∧ p.vert = 0)) :=
  Iff.rfl

/-- Witnessed bundle certifying that `G` is isomorphic to `triangleDiamondGraph H srcPort tgtPort
diamondCount` where `srcPort, tgtPort` induce a bijection between edge ends of `H` and triangle
ports `V(H) × Fin 3`, and every loop of `H` carries a nonempty string of diamonds. -/
def IsTriangleDiamondExpansion {V α β : Type*} (G : SimpleGraph V) (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ) : Prop :=
  (∀ e : E(H), H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1) ∧
    (∀ e : E(H), srcPort e ≠ tgtPort e) ∧
    (∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂) ∧
    (∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂) ∧
    (∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂) ∧
    (∀ e : E(H), (srcPort e).1 = (tgtPort e).1 → 1 ≤ diamondCount e) ∧
    Nonempty (G ≃g triangleDiamondGraph H srcPort tgtPort diamondCount)

/-- Definitional expansion of `IsTriangleDiamondExpansion`. -/
theorem isTriangleDiamondExpansion_def {V α β : Type*} (G : SimpleGraph V) (H : Graph α β)
    (srcPort tgtPort : E(H) → V(H) × Fin 3) (diamondCount : E(H) → ℕ) :
    IsTriangleDiamondExpansion G H srcPort tgtPort diamondCount =
      ((∀ e : E(H), H.IsLink e.1 (srcPort e).1.1 (tgtPort e).1.1) ∧
        (∀ e : E(H), srcPort e ≠ tgtPort e) ∧
        (∀ e₁ e₂ : E(H), srcPort e₁ = srcPort e₂ → e₁ = e₂) ∧
        (∀ e₁ e₂ : E(H), tgtPort e₁ = tgtPort e₂ → e₁ = e₂) ∧
        (∀ e₁ e₂ : E(H), srcPort e₁ ≠ tgtPort e₂) ∧
        (∀ e : E(H), (srcPort e).1 = (tgtPort e).1 → 1 ≤ diamondCount e) ∧
        Nonempty (G ≃g triangleDiamondGraph H srcPort tgtPort diamondCount)) :=
  rfl

end TriangleDiamondExpansion

end Papers.arxiv_2610_09565
