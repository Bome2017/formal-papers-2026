module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos Dúcz, Anna Gujgiczer, "Domination
   and packing in graphs", arXiv:2602.18402, https://arxiv.org/abs/2602.18402. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2602_18402.Intro

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Domination and Packing in Homogeneously Orderable Graphs

Formalization of Section 3 of Ákos Dúcz and Anna Gujgiczer, *Domination and packing in graphs*
(`arXiv:2602.18402`), verified under standard Lean axioms.

## Main declarations

- `IsHomogeneousSet`, `isHomogeneousSet_iff_neighborSet_sdiff_eq`: nonempty modules `A ⊆ V(G)`.
- `IsLiteralHomogeneousN2DomSet`, `IsLiteralHExtremal`, `IsLiteralHomogeneouslyOrderable`:
  literal unproper definitions, refuted by `isLiteralHExtremal_cycleGraph_five_zero`,
  `not_exists_literalHomogeneousN2DomSet_subset_closedNeighbor_cycleGraph_five`,
  `isLiteralHomogeneouslyOrderable_rooksGraphThree`, and
  `two_mul_packingNumber_lt_dominationNumber_rooksGraphThree` on `(⊤ : SimpleGraph (Fin 3)) □ ⊤`.
- `IsHomogeneousN2DomSet`, `isHomogeneousN2DomSet_iff_ne_connectedComponentSupp`,
  `isHomogeneousN2DomSet_iff_ne_univ_of_connected`, `IsHExtremal`, `IsHomogeneouslyOrderable`,
  `exists_homogeneousN2DomSet_subset_closedNeighborSet`, `IsTwoIsometricHomogeneousOrdering`,
  `exists_twoIsometric_homogeneousOrdering`,
  `dominationNumber_le_two_mul_packingNumber_of_isHomogeneouslyOrderable`,
  `isHomogeneouslyOrderable_cycleGraph_four`,
  `dominationNumber_eq_two_mul_packingNumber_cycleGraph_four`.

## Source correspondence

- `main.tex` (Section 3, lines 356–391):
  - Definitions (`main.tex:359-361`): `IsHomogeneousSet`, `IsHomogeneousN2DomSet`,
    `IsHExtremal`, `IsHomogeneouslyOrderable`.
  - `\label{lem:hom_ord_n}` (`main.tex:365-373`):
    `exists_homogeneousN2DomSet_subset_closedNeighborSet`.
  - Theorem 3.2 & `C_4` sharpness (`main.tex:377-391`):
    `exists_twoIsometric_homogeneousOrdering`,
    `dominationNumber_le_two_mul_packingNumber_of_isHomogeneouslyOrderable`,
    `dominationNumber_eq_two_mul_packingNumber_cycleGraph_four`.

## Formalization Notes

- Omitted properness condition (`D ≠ V(G)` / `D ⊂ N^2[v]`) and unstated suffix `2`-isometry in
  Theorem 3.2 (`main.tex:359-379`): refuted on `cycleGraph 5` and `K_3 □ K_3` and repaired with
  `IsHomogeneousN2DomSet` and `exists_twoIsometric_homogeneousOrdering`
  (`README.md#formalization-notes` §2).
-/

public section

namespace Papers.arxiv_2602_18402

open SimpleGraph

/-! ### 1. Homogeneous Sets -/

section HomogeneousSet

variable {V : Type*}

/-- A vertex subset `A ⊆ V` is homogeneous in `G` if `A` is nonempty and every vertex outside `A`
is adjacent either to all of `A` or to none of `A` (`G.IsModule A`). -/
def IsHomogeneousSet (G : SimpleGraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ G.IsModule A

theorem isHomogeneousSet_def (G : SimpleGraph V) (A : Set V) :
    IsHomogeneousSet G A = (A.Nonempty ∧ G.IsModule A) := by
  rfl

@[simp, grind =]
theorem isHomogeneousSet_iff {G : SimpleGraph V} {A : Set V} :
    IsHomogeneousSet G A ↔ A.Nonempty ∧ G.IsModule A := by
  rfl

/-- Equivalence between `IsHomogeneousSet` and identical exterior neighborhoods
`N_G(u) \ A = N_G(w) \ A` for all `u, w ∈ A`. -/
theorem isHomogeneousSet_iff_neighborSet_sdiff_eq {G : SimpleGraph V} {A : Set V} :
    IsHomogeneousSet G A ↔
      A.Nonempty ∧ ∀ u ∈ A, ∀ w ∈ A, G.neighborSet u \ A = G.neighborSet w \ A := by
  rw [isHomogeneousSet_iff, isModule_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmod u hu w hw ↦ ?_, fun heq x hx u w hu hw ↦ ?_⟩
  · ext x
    simp only [Set.mem_sdiff, mem_neighborSet]
    exact ⟨fun ⟨hux, hxA⟩ ↦ ⟨(hmod hxA hu hw).mp hux.symm |>.symm, hxA⟩,
      fun ⟨hwx, hxA⟩ ↦ ⟨(hmod hxA hw hu).mp hwx.symm |>.symm, hxA⟩⟩
  · have hmem : x ∈ G.neighborSet u \ A ↔ x ∈ G.neighborSet w \ A := by
      rw [heq u hu w hw]
    simp only [Set.mem_sdiff, mem_neighborSet, hx, not_false_eq_true, and_true] at hmem
    simpa [adj_comm] using hmem

/-- Every singleton `{v}` is a homogeneous set in `G`. -/
theorem isHomogeneousSet_singleton (G : SimpleGraph V) (v : V) : IsHomogeneousSet G {v} :=
  ⟨Set.singleton_nonempty v, G.isModule_singleton v⟩

end HomogeneousSet

/-! ### 2. Unguarded Literal Definitions and Genuine-Carrier Counterexamples -/

section LiteralCounterexamples

/-- Literal unguarded homogeneous dominating set of `N^2_G[v]` omitting Brandstädt–Dragan–Nicolai's
properness condition (`D ≠ V(G)` on nontrivial connected components). -/
def IsLiteralHomogeneousN2DomSet {V : Type*} (G : SimpleGraph V) (v : V) (D : Set V) : Prop :=
  D ⊆ secondClosedNeighborSet G v ∧
    IsHomogeneousSet G D ∧
    G.IsSubsetDominatingSet (secondClosedNeighborSet G v) D

theorem isLiteralHomogeneousN2DomSet_def {V : Type*} (G : SimpleGraph V) (v : V) (D : Set V) :
    IsLiteralHomogeneousN2DomSet G v D =
      (D ⊆ secondClosedNeighborSet G v ∧
        IsHomogeneousSet G D ∧
        G.IsSubsetDominatingSet (secondClosedNeighborSet G v) D) := by
  rfl

@[simp, grind =]
theorem isLiteralHomogeneousN2DomSet_iff {V : Type*} {G : SimpleGraph V} {v : V} {D : Set V} :
    IsLiteralHomogeneousN2DomSet G v D ↔
      D ⊆ secondClosedNeighborSet G v ∧
        IsHomogeneousSet G D ∧
        G.IsSubsetDominatingSet (secondClosedNeighborSet G v) D := by
  rfl

/-- Literal unguarded h-extremality of `v` in `G` (allowing `D = Set.univ` whenever `G` has radius
at most `2` from `v`). -/
def IsLiteralHExtremal {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ D : Set V, IsLiteralHomogeneousN2DomSet G v D

theorem isLiteralHExtremal_def {V : Type*} (G : SimpleGraph V) (v : V) :
    IsLiteralHExtremal G v = ∃ D : Set V, IsLiteralHomogeneousN2DomSet G v D := by
  rfl

@[simp, grind =]
theorem isLiteralHExtremal_iff {V : Type*} {G : SimpleGraph V} {v : V} :
    IsLiteralHExtremal G v ↔ ∃ D : Set V, IsLiteralHomogeneousN2DomSet G v D := by
  rfl

/-- Literal unguarded homogeneous orderability of a finite graph `G`. -/
def IsLiteralHomogeneouslyOrderable {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ σ : Fin (Fintype.card V) ≃ V,
    ∀ k : Fin (Fintype.card V),
      IsLiteralHExtremal (G.induce {u : V | k ≤ σ.symm u}) ⟨σ k, (σ.symm_apply_apply k).ge⟩

theorem isLiteralHomogeneouslyOrderable_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsLiteralHomogeneouslyOrderable G =
      ∃ σ : Fin (Fintype.card V) ≃ V,
        ∀ k : Fin (Fintype.card V),
          IsLiteralHExtremal (G.induce {u : V | k ≤ σ.symm u})
            ⟨σ k, (σ.symm_apply_apply k).ge⟩ := by
  rfl

@[simp, grind =]
theorem isLiteralHomogeneouslyOrderable_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsLiteralHomogeneouslyOrderable G ↔
      ∃ σ : Fin (Fintype.card V) ≃ V,
        ∀ k : Fin (Fintype.card V),
          IsLiteralHExtremal (G.induce {u : V | k ≤ σ.symm u})
            ⟨σ k, (σ.symm_apply_apply k).ge⟩ := by
  rfl

private lemma secondClosedNeighborSet_cycleGraph_five (v : Fin 5) :
    secondClosedNeighborSet (cycleGraph 5) v = Set.univ := by
  ext u
  simp only [Set.mem_univ, iff_true, mem_secondClosedNeighborSet_iff]
  fin_cases v <;> fin_cases u <;> decide

/-- Under the literal unguarded definition, vertex `0` of `cycleGraph 5` is h-extremal via the
improper homogeneous set `D = Set.univ`. -/
theorem isLiteralHExtremal_cycleGraph_five_zero : IsLiteralHExtremal (cycleGraph 5) 0 := by
  refine ⟨Set.univ, ?_, ⟨⟨0, trivial⟩, (cycleGraph 5).isModule_univ⟩, ?_⟩
  · rw [secondClosedNeighborSet_cycleGraph_five]
  · exact (cycleGraph 5).isSubsetDominatingSet_self _ |>.mono_right (by
      rw [secondClosedNeighborSet_cycleGraph_five])

/-- Counterexample on `cycleGraph 5` refuting the unguarded closed-neighborhood reduction lemma:
although `0` satisfies `IsLiteralHExtremal (cycleGraph 5) 0`, no subset `D' ⊆ N_{C_5}[0]` is a
homogeneous set dominating `N^2_{C_5}[0] = Set.univ`. -/
theorem not_exists_literalHomogeneousN2DomSet_subset_closedNeighbor_cycleGraph_five :
    ¬ ∃ D' : Set (Fin 5),
      IsLiteralHomogeneousN2DomSet (cycleGraph 5) 0 D' ∧
        D' ⊆ (cycleGraph 5).closedNeighborSet 0 := by
  rintro ⟨D', hlit, hsub_N⟩
  rw [isLiteralHomogeneousN2DomSet_iff] at hlit
  rcases hlit with ⟨_, ⟨hD'_ne, hD'_mod⟩, hD'_dom⟩
  rw [secondClosedNeighborSet_cycleGraph_five, isSubsetDominatingSet_univ_iff] at hD'_dom
  have htriv : IsTrivialModule D' := isPrimeGraph_cycleGraph_of_five_le (le_rfl : 5 ≤ 5) hD'_mod
  rcases isTrivialModule_iff.mp htriv with rfl | hsubsing
  · have h2 : (2 : Fin 5) ∈ (cycleGraph 5).closedNeighborSet 0 := hsub_N trivial
    rw [mem_closedNeighborSet] at h2
    revert h2
    decide
  · obtain ⟨x, hx⟩ := hD'_ne
    have hD'_eq : D' = ({x} : Finset (Fin 5)) := by
      ext y
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      exact ⟨fun hy ↦ hsubsing hy hx, fun hy ↦ hy ▸ hx⟩
    rw [hD'_eq] at hD'_dom
    have hle := (cycleGraph 5).dominationNumber_le_of_isDominatingSet hD'_dom
    rw [dominationNumber_cycleGraph_five, Finset.card_singleton] at hle
    omega

/-- The `3 × 3` Rook's graph `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` is
connected. -/
theorem connected_rooksGraphThree :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Connected := by
  let R := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))
  refine ⟨fun x y ↦ ?_⟩
  have hstep1 : R.Reachable x (y.1, x.2) := by
    rcases eq_or_ne x.1 y.1 with h1 | h1
    · rw [← h1]
    · exact Adj.reachable (Or.inl ⟨h1, rfl⟩)
  have hstep2 : R.Reachable (y.1, x.2) y := by
    rcases eq_or_ne x.2 y.2 with h2 | h2
    · rw [← Prod.eta y, h2]
    · exact Adj.reachable (Or.inr ⟨h2, rfl⟩)
  exact hstep1.trans hstep2

/-- Under the literal unguarded definition, the `3 × 3` Rook's graph `K_3 □ K_3` is homogeneously
orderable via the row-major vertex ordering (`N^2_{G^{\ge k}}[v_k] = Set.univ` at every suffix). -/
theorem isLiteralHomogeneouslyOrderable_rooksGraphThree :
    IsLiteralHomogeneouslyOrderable
      ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) := by
  let R := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))
  let σ : Fin (Fintype.card (Fin 3 × Fin 3)) ≃ Fin 3 × Fin 3 :=
    (finCongr (by decide : Fintype.card (Fin 3 × Fin 3) = 3 * 3)).trans finProdFinEquiv.symm
  rw [isLiteralHomogeneouslyOrderable_iff]
  refine ⟨σ, fun k ↦ ?_⟩
  let S : Set (Fin 3 × Fin 3) := {u | k ≤ σ.symm u}
  let Gk := R.induce S
  have hN2_univ : secondClosedNeighborSet Gk ⟨σ k, (σ.symm_apply_apply k).ge⟩ = Set.univ := by
    ext ⟨u, hu⟩
    simp only [Set.mem_univ, iff_true, mem_secondClosedNeighborSet_iff]
    let vk := σ k
    have hk_val : (k : ℕ) = (vk.2 : ℕ) + 3 * (vk.1 : ℕ) := by
      have hsymm : σ.symm vk = k := σ.symm_apply_apply k
      have hval : (σ.symm vk : ℕ) = (finProdFinEquiv vk : ℕ) := rfl
      rw [← hsymm, hval, finProdFinEquiv_apply_val]
    have hu_val : (k : ℕ) ≤ (u.2 : ℕ) + 3 * (u.1 : ℕ) := by
      have hle : (k : ℕ) ≤ (σ.symm u : ℕ) := hu
      have hval : (σ.symm u : ℕ) = (finProdFinEquiv u : ℕ) := rfl
      rwa [hval, finProdFinEquiv_apply_val] at hle
    have hw_mem : k ≤ σ.symm (u.1, vk.2) := by
      change (k : ℕ) ≤ (finProdFinEquiv (u.1, vk.2) : ℕ)
      rw [finProdFinEquiv_apply_val]
      dsimp only
      have hu2 : (u.2 : ℕ) < 3 := u.2.isLt
      have hvk2 : (vk.2 : ℕ) < 3 := vk.2.isLt
      omega
    let w : S := ⟨(u.1, vk.2), hw_mem⟩
    rcases eq_or_ne u.1 vk.1 with h1 | h1
    · rcases eq_or_ne u.2 vk.2 with h2 | h2
      · exact Or.inl (Subtype.ext (Prod.ext h1 h2))
      · exact Or.inr (Or.inl (Or.inr ⟨h2, h1⟩))
    · rcases eq_or_ne u.2 vk.2 with h2 | h2
      · exact Or.inr (Or.inl (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr ⟨w, Or.inr ⟨h2, rfl⟩, Or.inl ⟨h1, rfl⟩⟩)
  rw [isLiteralHExtremal_iff]
  refine ⟨Set.univ, ?_⟩
  rw [isLiteralHomogeneousN2DomSet_iff, hN2_univ]
  exact ⟨Set.Subset.rfl, ⟨⟨⟨σ k, (σ.symm_apply_apply k).ge⟩, trivial⟩, Gk.isModule_univ⟩,
    Gk.isSubsetDominatingSet_self Set.univ⟩

/-- The `2`-packing number of `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` is `1`
(every pair of vertices shares the closed-neighborhood witness `(x.1, y.2)`). -/
theorem packingNumber_rooksGraphThree :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).packingNumber = 1 := by
  let R := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))
  refine le_antisymm ?_ R.one_le_packingNumber_of_nonempty
  obtain ⟨P, hP, hcard⟩ := R.exists_isTwoPacking_card_eq_packingNumber
  rw [← hcard, Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have hdisj := (isTwoPacking_iff R (P : Set (Fin 3 × Fin 3))).mp hP hx hy hne
  have hmem_x : (x.1, y.2) ∈ R.closedNeighborSet x := by
    rw [mem_closedNeighborSet]
    rcases eq_or_ne y.2 x.2 with h2 | h2
    · exact Or.inl (Prod.ext rfl h2)
    · exact Or.inr (Or.inr ⟨h2.symm, rfl⟩)
  have hmem_y : (x.1, y.2) ∈ R.closedNeighborSet y := by
    rw [mem_closedNeighborSet]
    rcases eq_or_ne x.1 y.1 with h1 | h1
    · exact Or.inl (Prod.ext h1 rfl)
    · exact Or.inr (Or.inl ⟨h1.symm, rfl⟩)
  exact Set.disjoint_left.mp hdisj hmem_x hmem_y

/-- The domination number of `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))` is `3`. -/
theorem dominationNumber_rooksGraphThree :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).dominationNumber = 3 := by
  let R := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))
  refine le_antisymm ?_ ?_
  · let D₀ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
    have hD₀ : R.IsDominatingSet (D₀ : Set (Fin 3 × Fin 3)) := by
      rw [isDominatingSet_iff]
      rintro ⟨r, c⟩ hu
      have hmem : (r, r) ∈ D₀ := by fin_cases r <;> decide
      have hne : c ≠ r := fun h ↦ hu (Finset.mem_coe.mpr (h ▸ hmem))
      exact ⟨(r, r), Finset.mem_coe.mpr hmem, Or.inr ⟨hne, rfl⟩⟩
    have hcard : D₀.card = 3 := by decide
    exact (R.dominationNumber_le_of_isDominatingSet hD₀).trans_eq hcard
  · obtain ⟨D, hD, hcard⟩ := R.exists_isDominatingSet_card_eq_dominationNumber
    change 3 ≤ R.dominationNumber
    rw [← hcard]
    by_contra hlt
    have hle2 : D.card ≤ 2 := by omega
    have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have hr_lt : (D.image Prod.fst).card < (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_image_le.trans_lt (by omega)
    have hc_lt : (D.image Prod.snd).card < (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_image_le.trans_lt (by omega)
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hr_lt
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hc_lt
    have hnot_mem : (r₀, c₀) ∉ (D : Set (Fin 3 × Fin 3)) := fun hm ↦
      hr₀ (Finset.mem_image.mpr ⟨(r₀, c₀), hm, rfl⟩)
    obtain ⟨d, hdD, hadj⟩ := (R.isDominatingSet_iff _).mp hD (r₀, c₀) hnot_mem
    rcases hadj with ⟨_, hc_eq⟩ | ⟨_, hr_eq⟩
    · exact hc₀ (Finset.mem_image.mpr ⟨d, hdD, hc_eq.symm⟩)
    · exact hr₀ (Finset.mem_image.mpr ⟨d, hdD, hr_eq.symm⟩)

/-- Genuine-carrier counterexample refuting the unguarded `γ(G) ≤ 2 ρ(G)` bound: the connected
Rook's graph `K_3 □ K_3` satisfies `IsLiteralHomogeneouslyOrderable`, yet `2 ρ = 2 < 3 = γ`. -/
theorem two_mul_packingNumber_lt_dominationNumber_rooksGraphThree :
    IsLiteralHomogeneouslyOrderable
        ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) ∧
      2 * ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).packingNumber <
        ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).dominationNumber := by
  refine ⟨isLiteralHomogeneouslyOrderable_rooksGraphThree, ?_⟩
  rw [packingNumber_rooksGraphThree, dominationNumber_rooksGraphThree]
  omega

end LiteralCounterexamples

/-! ### 3. Repaired Proper Homogeneous Orderability and Closed-Neighborhood Reduction -/

section ProperHomogeneousOrderable

variable {V W : Type*}

/-- A subset `D` is a proper homogeneous dominating set of `N^2_G[v]` if `D ⊆ N^2_G[v]`, `D` is a
homogeneous set in `G`, `D` dominates `N^2_G[v]` in `G`, and `D` is a proper subset of `N^2_G[v]`
whenever `N^2_G[v]` contains a vertex other than `v` (matching Brandstädt–Dragan–Nicolai's
properness condition `1 ≤ |D| < |V|` on nontrivial connected components). -/
def IsHomogeneousN2DomSet (G : SimpleGraph V) (v : V) (D : Set V) : Prop :=
  D ⊆ secondClosedNeighborSet G v ∧
    IsHomogeneousSet G D ∧
    G.IsSubsetDominatingSet (secondClosedNeighborSet G v) D ∧
    (secondClosedNeighborSet G v ⊆ {v} ∨ D ⊂ secondClosedNeighborSet G v)

theorem isHomogeneousN2DomSet_def (G : SimpleGraph V) (v : V) (D : Set V) :
    IsHomogeneousN2DomSet G v D =
      (D ⊆ secondClosedNeighborSet G v ∧
        IsHomogeneousSet G D ∧
        G.IsSubsetDominatingSet (secondClosedNeighborSet G v) D ∧
        (secondClosedNeighborSet G v ⊆ {v} ∨ D ⊂ secondClosedNeighborSet G v)) := by
  rfl

@[simp, grind =]
theorem isHomogeneousN2DomSet_iff {G : SimpleGraph V} {v : V} {D : Set V} :
    IsHomogeneousN2DomSet G v D ↔
      D ⊆ secondClosedNeighborSet G v ∧
        IsHomogeneousSet G D ∧
        G.IsSubsetDominatingSet (secondClosedNeighborSet G v) D ∧
        (secondClosedNeighborSet G v ⊆ {v} ∨ D ⊂ secondClosedNeighborSet G v) := by
  rfl

private lemma secondClosedNeighborSet_subset_connectedComponentSupp (G : SimpleGraph V) (v : V) :
    secondClosedNeighborSet G v ⊆ (G.connectedComponentMk v).supp := by
  intro u hu
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  rcases mem_secondClosedNeighborSet_iff.mp hu with rfl | hadj | ⟨w, huw, hwv⟩
  · exact Reachable.refl _
  · exact hadj.reachable
  · exact huw.reachable.trans hwv.reachable

/-- Equivalence between properness inside `N^2_G[v]` and properness inside the connected component
of `v` (Brandstädt–Dragan–Nicolai's condition `D ≠ C` on nontrivial components `C`). -/
theorem isHomogeneousN2DomSet_iff_ne_connectedComponentSupp {G : SimpleGraph V} {v : V}
    {D : Set V} :
    IsHomogeneousN2DomSet G v D ↔
      D ⊆ secondClosedNeighborSet G v ∧
        IsHomogeneousSet G D ∧
        G.IsSubsetDominatingSet (secondClosedNeighborSet G v) D ∧
        ((G.connectedComponentMk v).supp ⊆ {v} ∨ D ≠ (G.connectedComponentMk v).supp) := by
  rw [isHomogeneousN2DomSet_iff]
  refine and_congr_right fun hsub ↦ and_congr_right fun hhom ↦ and_congr_right fun _ ↦ ?_
  have hN2_comp := secondClosedNeighborSet_subset_connectedComponentSupp G v
  have hsub_single_iff :
      secondClosedNeighborSet G v ⊆ {v} ↔ (G.connectedComponentMk v).supp ⊆ {v} := by
    refine ⟨fun h u hu ↦ ?_, fun h ↦ hN2_comp.trans h⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hu
    obtain ⟨p⟩ := hu.symm
    cases p with
    | nil => exact Set.mem_singleton v
    | @cons _ w _ hadj _ =>
      have hw : w ∈ secondClosedNeighborSet G v :=
        mem_secondClosedNeighborSet_iff.mpr (Or.inr (Or.inl hadj.symm))
      exact absurd (Set.mem_singleton_iff.mp (h hw)).symm hadj.ne
  have heq_iff : D = secondClosedNeighborSet G v ↔ D = (G.connectedComponentMk v).supp := by
    refine ⟨fun hDeq ↦ ?_, fun hDeq ↦ Set.Subset.antisymm hsub (hDeq ▸ hN2_comp)⟩
    refine Set.Subset.antisymm (hDeq ▸ hN2_comp) fun u hu ↦ ?_
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hu
    obtain ⟨p⟩ := hu.symm
    have hvD : v ∈ D := hDeq ▸ self_mem_secondClosedNeighborSet G v
    have hmod : G.IsModule D := (isHomogeneousSet_iff.mp hhom).2
    have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ D → y ∈ D := by
      intro x y q hxD
      induction q with
      | nil => exact hxD
      | @cons a b c hadj _ ih =>
        apply ih
        by_contra hbD
        have hadj_bv : G.Adj b v := (hmod.adj_iff hbD hxD hvD).mp hadj.symm
        have hb_N2 : b ∈ secondClosedNeighborSet G v :=
          mem_secondClosedNeighborSet_iff.mpr (Or.inr (Or.inl hadj_bv))
        exact hbD (hDeq ▸ hb_N2)
    exact hwalk p hvD
  rw [hsub_single_iff, Set.ssubset_iff_subset_ne, and_iff_right hsub, Ne, heq_iff]

/-- On any connected simple graph with at least two vertices, `IsHomogeneousN2DomSet G v D` holds
if and only if `D ⊆ N^2_G[v]` is a proper homogeneous set (`D ≠ Set.univ`) dominating `N^2_G[v]`. -/
theorem isHomogeneousN2DomSet_iff_ne_univ_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {v : V} {D : Set V} :
    IsHomogeneousN2DomSet G v D ↔
      D ⊆ secondClosedNeighborSet G v ∧
        IsHomogeneousSet G D ∧
        G.IsSubsetDominatingSet (secondClosedNeighborSet G v) D ∧
        D ≠ Set.univ := by
  rw [isHomogeneousN2DomSet_iff_ne_connectedComponentSupp]
  have hsupp : (G.connectedComponentMk v).supp = Set.univ := by
    ext u
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_univ, iff_true]
    exact hconn u v
  rw [hsupp]
  have hnot_sub : ¬ (Set.univ : Set V) ⊆ {v} := by
    intro h
    obtain ⟨u, huv⟩ := exists_ne v
    exact huv (Set.mem_singleton_iff.mp (h (Set.mem_univ u)))
  simp [hnot_sub]

/-- A vertex `v` is h-extremal in `G` if `N^2_G[v]` admits a proper homogeneous dominating set. -/
def IsHExtremal (G : SimpleGraph V) (v : V) : Prop :=
  ∃ D : Set V, IsHomogeneousN2DomSet G v D

theorem isHExtremal_def (G : SimpleGraph V) (v : V) :
    IsHExtremal G v = ∃ D : Set V, IsHomogeneousN2DomSet G v D := by
  rfl

@[simp, grind =]
theorem isHExtremal_iff {G : SimpleGraph V} {v : V} :
    IsHExtremal G v ↔ ∃ D : Set V, IsHomogeneousN2DomSet G v D := by
  rfl

/-- A finite simple graph `G` is homogeneously orderable if its vertices admit an ordering
`v_1, ..., v_n` in which each `v_k` is h-extremal in the induced suffix subgraph `G^{\ge k}`. -/
def IsHomogeneouslyOrderable [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ σ : Fin (Fintype.card V) ≃ V,
    ∀ k : Fin (Fintype.card V),
      IsHExtremal (G.induce {u : V | k ≤ σ.symm u}) ⟨σ k, (σ.symm_apply_apply k).ge⟩

theorem isHomogeneouslyOrderable_def [Fintype V] (G : SimpleGraph V) :
    IsHomogeneouslyOrderable G =
      ∃ σ : Fin (Fintype.card V) ≃ V,
        ∀ k : Fin (Fintype.card V),
          IsHExtremal (G.induce {u : V | k ≤ σ.symm u}) ⟨σ k, (σ.symm_apply_apply k).ge⟩ := by
  rfl

@[simp, grind =]
theorem isHomogeneouslyOrderable_iff [Fintype V] {G : SimpleGraph V} :
    IsHomogeneouslyOrderable G ↔
      ∃ σ : Fin (Fintype.card V) ≃ V,
        ∀ k : Fin (Fintype.card V),
          IsHExtremal (G.induce {u : V | k ≤ σ.symm u}) ⟨σ k, (σ.symm_apply_apply k).ge⟩ := by
  rfl

private lemma image_secondClosedNeighborSet_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    e '' secondClosedNeighborSet G v = secondClosedNeighborSet H (e v) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_secondClosedNeighborSet_iff] at hx ⊢
    rcases hx with rfl | hadj | ⟨w, hxw, hwv⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (e.map_adj_iff.mpr hadj))
    · exact Or.inr (Or.inr ⟨e w, e.map_adj_iff.mpr hxw, e.map_adj_iff.mpr hwv⟩)
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_secondClosedNeighborSet_iff] at hy ⊢
    rcases hy with heq | hadj | ⟨w, hyw, hwv⟩
    · exact Or.inl (by simp [heq])
    · exact Or.inr (Or.inl (e.map_adj_iff.mp (by simpa using hadj)))
    · exact Or.inr (Or.inr ⟨e.symm w,
        e.map_adj_iff.mp (by simpa using hyw),
        e.map_adj_iff.mp (by simpa using hwv)⟩)

private lemma isHomogeneousN2DomSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (D : Set V) :
    IsHomogeneousN2DomSet H (e v) (e '' D) ↔ IsHomogeneousN2DomSet G v D := by
  rw [isHomogeneousN2DomSet_iff, isHomogeneousN2DomSet_iff, ← image_secondClosedNeighborSet_iso e v,
    Set.image_subset_image_iff e.injective, isHomogeneousSet_iff, isHomogeneousSet_iff,
    Set.image_nonempty, e.isModule_image_iff, e.isSubsetDominatingSet_image_iff]
  have hsingle : e '' secondClosedNeighborSet G v ⊆ {e v} ↔
      secondClosedNeighborSet G v ⊆ {v} := by
    rw [← Set.image_singleton, Set.image_subset_image_iff e.injective]
  have hssub : e '' D ⊂ e '' secondClosedNeighborSet G v ↔ D ⊂ secondClosedNeighborSet G v :=
    ⟨fun h ↦ ⟨(Set.image_subset_image_iff e.injective).mp h.1, fun h2 ↦
      h.2 ((Set.image_subset_image_iff e.injective).mpr h2)⟩,
      fun h ↦ ⟨Set.image_mono h.1, fun h2 ↦ h.2 ((Set.image_subset_image_iff e.injective).mp h2)⟩⟩
  rw [hsingle, hssub]

private lemma isHExtremal_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    IsHExtremal G v ↔ IsHExtremal H (e v) := by
  rw [isHExtremal_iff, isHExtremal_iff]
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨e '' D, (isHomogeneousN2DomSet_image_iff e v D).mpr hD⟩,
    fun ⟨D', hD'⟩ ↦ ⟨e ⁻¹' D', ?_⟩⟩
  rw [← isHomogeneousN2DomSet_image_iff e v (e ⁻¹' D'), Set.image_preimage_eq D' e.surjective]
  exact hD'

/-- Closed-neighborhood reduction for h-extremal vertices: if `v` is h-extremal in `G`, then
there exists a proper homogeneous dominating set `D'` of `N^2_G[v]` with `D' ⊆ N_G[v]` (and if
`N^2_G[v] \ N_G[v]` is nonempty, `D'` can even be chosen inside the open neighborhood `N_G(v)`). -/
theorem exists_homogeneousN2DomSet_subset_closedNeighborSet {G : SimpleGraph V} {v : V}
    (hv : IsHExtremal G v) :
    ∃ D' : Set V,
      IsHomogeneousN2DomSet G v D' ∧
        D' ⊆ G.closedNeighborSet v ∧
        ((secondClosedNeighborSet G v \ G.closedNeighborSet v).Nonempty →
          D' ⊆ G.neighborSet v) := by
  obtain ⟨D, hD⟩ := isHExtremal_iff.mp hv
  rcases isHomogeneousN2DomSet_iff.mp hD with ⟨hsub, hhom, hdom, hprop⟩
  rcases isHomogeneousSet_iff.mp hhom with ⟨hD_ne, hD_mod⟩
  by_cases hvD : v ∈ D
  · let H : Set V := secondClosedNeighborSet G v \ G.closedNeighborSet v
    by_cases hH_ne : H.Nonempty
    · have hH_sub_D : H ⊆ D := by
        intro h hhH
        by_contra hhD
        rcases (G.isSubsetDominatingSet_iff _ _).mp hdom h hhH.1 with hhD' | ⟨x, hxD, hadj_xh⟩
        · exact hhD hhD'
        · have hadj_hv : G.Adj h v := (hD_mod.adj_iff hhD hxD hvD).mp hadj_xh.symm
          exact hhH.2 ((G.mem_closedNeighborSet v h).mpr (Or.inr hadj_hv.symm))
      obtain ⟨h₀, hh₀⟩ := hH_ne
      have hnot_single : ¬ secondClosedNeighborSet G v ⊆ {v} := fun hsingle ↦
        hh₀.2 (by
          rw [Set.mem_singleton_iff.mp (hsingle hh₀.1)]
          exact G.self_mem_closedNeighborSet v)
      have hssub : D ⊂ secondClosedNeighborSet G v := hprop.resolve_left hnot_single
      let D' : Set V := G.neighborSet v \ D
      have hD'_ne : D'.Nonempty := by
        obtain ⟨y, hy_N2, hy_notD⟩ := Set.exists_of_ssubset hssub
        have hy_notH : y ∉ H := fun hyH ↦ hy_notD (hH_sub_D hyH)
        have hy_N1 : y ∈ G.closedNeighborSet v := by
          by_contra hy_notN1
          exact hy_notH ⟨hy_N2, hy_notN1⟩
        rcases (G.mem_closedNeighborSet v y).mp hy_N1 with rfl | hadj_vy
        · exact absurd hvD hy_notD
        · exact ⟨y, hadj_vy, hy_notD⟩
      have hD'_sub_open : D' ⊆ G.neighborSet v := Set.sdiff_subset
      have hD'_sub_N1 : D' ⊆ G.closedNeighborSet v :=
        hD'_sub_open.trans (G.neighborSet_subset_closedNeighborSet v)
      have hD'_sub_N2 : D' ⊆ secondClosedNeighborSet G v :=
        hD'_sub_N1.trans (closedNeighborSet_subset_secondClosedNeighborSet G v)
      have hD'_ssub : D' ⊂ secondClosedNeighborSet G v :=
        ⟨hD'_sub_N2, fun hall ↦
          have hv_in : v ∈ D' := hall (self_mem_secondClosedNeighborSet G v)
          (G.irrefl hv_in.1)⟩
      have hD'_mod : G.IsModule D' := by
        rw [isModule_iff]
        intro x hx_notD' y₁ y₂ hy₁ hy₂
        by_cases hxD : x ∈ D
        · have hadj₁ : G.Adj x y₁ :=
            ((hD_mod.adj_iff hy₁.2 hvD hxD).mp hy₁.1.symm).symm
          have hadj₂ : G.Adj x y₂ :=
            ((hD_mod.adj_iff hy₂.2 hvD hxD).mp hy₂.1.symm).symm
          exact iff_of_true hadj₁ hadj₂
        · have hx_notN1 : x ∉ G.closedNeighborSet v := by
            rintro hxN1
            rcases (G.mem_closedNeighborSet v x).mp hxN1 with rfl | hadj_vx
            · exact hxD hvD
            · exact hx_notD' ⟨hadj_vx, hxD⟩
          have hnadj₁ : ¬ G.Adj x y₁ := fun hadj₁ ↦
            hxD (hH_sub_D ⟨mem_secondClosedNeighborSet_iff.mpr
              (Or.inr (Or.inr ⟨y₁, hadj₁, hy₁.1.symm⟩)), hx_notN1⟩)
          have hnadj₂ : ¬ G.Adj x y₂ := fun hadj₂ ↦
            hxD (hH_sub_D ⟨mem_secondClosedNeighborSet_iff.mpr
              (Or.inr (Or.inr ⟨y₂, hadj₂, hy₂.1.symm⟩)), hx_notN1⟩)
          exact iff_of_false hnadj₁ hnadj₂
      have hD'_dom : G.IsSubsetDominatingSet (secondClosedNeighborSet G v) D' := by
        rw [isSubsetDominatingSet_iff]
        obtain ⟨y₀, hy₀⟩ := hD'_ne
        intro u hu_N2
        by_cases huD : u ∈ D
        · right
          exact ⟨y₀, hy₀, (hD_mod.adj_iff hy₀.2 hvD huD).mp hy₀.1.symm⟩
        · left
          have hu_notH : u ∉ H := fun huH ↦ huD (hH_sub_D huH)
          have hu_N1 : u ∈ G.closedNeighborSet v := by
            by_contra hu_notN1
            exact hu_notH ⟨hu_N2, hu_notN1⟩
          rcases (G.mem_closedNeighborSet v u).mp hu_N1 with rfl | hadj_vu
          · exact absurd hvD huD
          · exact ⟨hadj_vu, huD⟩
      refine ⟨D', isHomogeneousN2DomSet_iff.mpr
        ⟨hD'_sub_N2, isHomogeneousSet_iff.mpr ⟨hD'_ne, hD'_mod⟩, hD'_dom, Or.inr hD'_ssub⟩,
        hD'_sub_N1, fun _ ↦ hD'_sub_open⟩
    · have hN2_sub_N1 : secondClosedNeighborSet G v ⊆ G.closedNeighborSet v := by
        intro u hu
        by_contra hu_notN1
        exact hH_ne ⟨u, hu, hu_notN1⟩
      exact ⟨D, hD, hsub.trans hN2_sub_N1, fun hne ↦ absurd hne hH_ne⟩
  · rcases (G.isSubsetDominatingSet_iff _ _).mp hdom v
        (self_mem_secondClosedNeighborSet G v) with hvD' | ⟨x, hxD, hadj_xv⟩
    · exact absurd hvD' hvD
    · have hD_sub_open : D ⊆ G.neighborSet v := fun d hdD ↦
        (hD_mod.adj_iff hvD hxD hdD).mp hadj_xv.symm
      exact ⟨D, hD, hD_sub_open.trans (G.neighborSet_subset_closedNeighborSet v),
        fun _ ↦ hD_sub_open⟩

end ProperHomogeneousOrderable

/-! ### 4. `2`-Isometric Homogeneous Orderings and the Main Domination–Packing Bound -/

section TwoIsometricAndMainTheorem

/-- If `v₀` is h-extremal in `G` and deleting `v₀` breaks distance at most `2` between some pair
of remaining vertices, then `N^2_G[v₀] = N_G[v₀]` (so `N_G[v₀]` is a connected component of `G` in
which `v₀` is universal). -/
private lemma secondClosedNeighborSet_eq_closedNeighborSet_of_not_twoIsometric {V : Type*}
    {G : SimpleGraph V} {v₀ : V} (hv₀ : IsHExtremal G v₀)
    (hbreak : ¬ ∀ u w : {x : V | x ≠ v₀},
      G.edist u.1 w.1 ≤ 2 → (G.induce {x : V | x ≠ v₀}).edist u w ≤ 2) :
    secondClosedNeighborSet G v₀ = G.closedNeighborSet v₀ := by
  push Not at hbreak
  obtain ⟨x, y, hxy_le2, hxy_gt2⟩ := hbreak
  let G' := G.induce {z : V | z ≠ v₀}
  have hx_not_N2' : y ∉ secondClosedNeighborSet G' x := by
    rw [mem_secondClosedNeighborSet_iff_edist, edist_comm]
    exact not_le.mpr hxy_gt2
  rw [mem_secondClosedNeighborSet_iff] at hx_not_N2'
  push Not at hx_not_N2'
  rcases hx_not_N2' with ⟨hyx_ne, hnadj_yx, hno_common'⟩
  have hx_ne_y : x.1 ≠ y.1 := fun h ↦ hyx_ne (Subtype.ext h.symm)
  have hnadj_xy : ¬ G.Adj x.1 y.1 := fun h ↦ hnadj_yx h.symm
  have hxy_in_N2 : y.1 ∈ secondClosedNeighborSet G x.1 := by
    rwa [mem_secondClosedNeighborSet_iff_edist, edist_comm]
  rcases mem_secondClosedNeighborSet_iff.mp hxy_in_N2 with heq | hadj | ⟨w, hyw, hwx⟩
  · exact absurd heq.symm hx_ne_y
  · exact absurd hadj.symm hnadj_xy
  · have hw_eq_v₀ : w = v₀ := by
      by_contra hw_ne
      exact hno_common' ⟨w, hw_ne⟩ hyw hwx
    rw [hw_eq_v₀] at hyw hwx
    have hadj_v₀x : G.Adj v₀ x.1 := hwx
    have hadj_v₀y : G.Adj v₀ y.1 := hyw.symm
    have huniq_common : ∀ z : V, G.Adj x.1 z → G.Adj y.1 z → z = v₀ := by
      intro z hxz hyz
      by_contra hz_ne
      exact hno_common' ⟨z, hz_ne⟩ hyz hxz.symm
    refine Set.Subset.antisymm ?_ (closedNeighborSet_subset_secondClosedNeighborSet G v₀)
    by_contra hnot_sub
    have hH_ne : (secondClosedNeighborSet G v₀ \ G.closedNeighborSet v₀).Nonempty := by
      obtain ⟨h, hh_N2, hh_notN1⟩ := Set.not_subset.mp hnot_sub
      exact ⟨h, hh_N2, hh_notN1⟩
    obtain ⟨D', hD', _, hD'_open⟩ := exists_homogeneousN2DomSet_subset_closedNeighborSet hv₀
    have hD'_sub_open : D' ⊆ G.neighborSet v₀ := hD'_open hH_ne
    rcases isHomogeneousN2DomSet_iff.mp hD' with ⟨_, hhom', hdom', _⟩
    rcases isHomogeneousSet_iff.mp hhom' with ⟨⟨d₀, hd₀⟩, hD'_mod⟩
    have hd₀_ne_v₀ : d₀ ≠ v₀ := (hD'_sub_open hd₀).ne.symm
    have hx_N2_v₀ : x.1 ∈ secondClosedNeighborSet G v₀ :=
      mem_secondClosedNeighborSet_iff.mpr (Or.inr (Or.inl hadj_v₀x.symm))
    have hy_N2_v₀ : y.1 ∈ secondClosedNeighborSet G v₀ :=
      mem_secondClosedNeighborSet_iff.mpr (Or.inr (Or.inl hadj_v₀y.symm))
    have hx_in_D' : x.1 ∈ D' := by
      by_contra hx_notD'
      rcases (G.isSubsetDominatingSet_iff _ _).mp hdom' x.1 hx_N2_v₀ with hxD' | ⟨dx, hdx, hadj_dx⟩
      · exact hx_notD' hxD'
      · have hadj_xd₀ : G.Adj x.1 d₀ := (hD'_mod.adj_iff hx_notD' hdx hd₀).mp hadj_dx.symm
        by_cases hy_in_D' : y.1 ∈ D'
        · exact hnadj_xy ((hD'_mod.adj_iff hx_notD' hd₀ hy_in_D').mp hadj_xd₀)
        · rcases (G.isSubsetDominatingSet_iff _ _).mp hdom' y.1 hy_N2_v₀ with
            hyD' | ⟨dy, hdy, hadj_dy⟩
          · exact hy_in_D' hyD'
          · have hadj_yd₀ : G.Adj y.1 d₀ := (hD'_mod.adj_iff hy_in_D' hdy hd₀).mp hadj_dy.symm
            exact hd₀_ne_v₀ (huniq_common d₀ hadj_xd₀ hadj_yd₀)
    have hy_in_D' : y.1 ∈ D' := by
      by_contra hy_notD'
      rcases (G.isSubsetDominatingSet_iff _ _).mp hdom' y.1 hy_N2_v₀ with hyD' | ⟨dy, hdy, hadj_dy⟩
      · exact hy_notD' hyD'
      · have hadj_yx : G.Adj y.1 x.1 := (hD'_mod.adj_iff hy_notD' hdy hx_in_D').mp hadj_dy.symm
        exact hnadj_xy hadj_yx.symm
    obtain ⟨h, hh_N2, hh_notN1⟩ := hH_ne
    have hh_notD' : h ∉ D' := fun hhD' ↦
      hh_notN1 (G.neighborSet_subset_closedNeighborSet v₀ (hD'_sub_open hhD'))
    rcases (G.isSubsetDominatingSet_iff _ _).mp hdom' h hh_N2 with hhD' | ⟨dh, hdh, hadj_dh⟩
    · exact hh_notD' hhD'
    · have hadj_hx : G.Adj h x.1 := (hD'_mod.adj_iff hh_notD' hdh hx_in_D').mp hadj_dh.symm
      have hadj_hy : G.Adj h y.1 := (hD'_mod.adj_iff hh_notD' hdh hy_in_D').mp hadj_dh.symm
      have hh_eq : h = v₀ := huniq_common h hadj_hx.symm hadj_hy.symm
      exact hh_notN1 (hh_eq ▸ G.self_mem_closedNeighborSet v₀)

private def induceUnivIso {V : Type*} (G : SimpleGraph V) {S : Set V} (h : ∀ u, u ∈ S) :
    G.induce S ≃g G :=
  { toFun := Subtype.val
    invFun := fun u ↦ ⟨u, h u⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

private def induceCongrIso {V : Type*} (G : SimpleGraph V) {S T : Set V}
    (h : ∀ u, u ∈ S ↔ u ∈ T) : G.induce S ≃g G.induce T :=
  { toFun := fun u ↦ ⟨u.1, (h u.1).mp u.2⟩
    invFun := fun u ↦ ⟨u.1, (h u.1).mpr u.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

private def induceSubIso {V : Type*} (G : SimpleGraph V) {S : Set V} {P : Set S} {T : Set V}
    (hfwd : ∀ t : P, t.1.1 ∈ T) (hmem : ∀ u : T, u.1 ∈ S)
    (hbwd : ∀ u : T, (⟨u.1, hmem u⟩ : S) ∈ P) :
    (G.induce S).induce P ≃g G.induce T :=
  { toFun := fun t ↦ ⟨t.1.1, hfwd t⟩
    invFun := fun u ↦ ⟨⟨u.1, hmem u⟩, hbwd u⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

/-- Restricting an injective homogeneous rank function `rk : V → ℕ` to the complement `Cᶜ` of a
closed-under-adjacency vertex set `C` preserves h-extremality of every suffix. -/
private lemma isHExtremal_induce_compl_of_closed {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hcl : ∀ ⦃u w : V⦄, u ∈ C → G.Adj u w → w ∈ C) {rk : V → ℕ}
    (hord : ∀ v : V, IsHExtremal (G.induce {u : V | rk v ≤ rk u}) ⟨v, Nat.le_refl _⟩)
    (s : {u : V | u ∉ C}) :
    IsHExtremal
      ((G.induce {u : V | u ∉ C}).induce {t : {u : V | u ∉ C} | rk s.1 ≤ rk t.1})
      ⟨s, Nat.le_refl _⟩ := by
  let U : Set V := {u : V | rk s.1 ≤ rk u}
  let GU := G.induce U
  let US : Set {u : V | u ∉ C} := {t | rk s.1 ≤ rk t.1}
  let GUS := (G.induce {u : V | u ∉ C}).induce US
  obtain ⟨D, hD⟩ := isHExtremal_iff.mp (hord s.1)
  rcases isHomogeneousN2DomSet_iff.mp hD with ⟨hD_sub, ⟨hD_ne, hD_mod⟩, hD_dom, hD_prop⟩
  have hN2_notC : ∀ z ∈ secondClosedNeighborSet GU ⟨s.1, Nat.le_refl _⟩, z.1 ∉ C := by
    intro z hz hzC
    rcases mem_secondClosedNeighborSet_iff.mp hz with heq | hadj | ⟨w, hzw, hws⟩
    · exact s.2 (congrArg Subtype.val heq ▸ hzC)
    · exact s.2 (hcl hzC hadj)
    · exact s.2 (hcl (hcl hzC hzw) hws)
  let emb : GUS ↪g GU :=
    { toFun := fun t ↦ ⟨t.1.1, t.2⟩
      inj' := fun t₁ t₂ h ↦ by
        dsimp only at h
        have hval : t₁.1.1 = t₂.1.1 := congrArg (Subtype.val : U → V) h
        exact Subtype.ext (Subtype.ext hval)
      map_rel_iff' := Iff.rfl }
  have himg_N2 : emb '' secondClosedNeighborSet GUS ⟨s, Nat.le_refl _⟩ =
      secondClosedNeighborSet GU ⟨s.1, Nat.le_refl _⟩ := by
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨t, ht, rfl⟩
      rcases mem_secondClosedNeighborSet_iff.mp ht with rfl | hadj | ⟨w, htw, hws⟩
      · exact self_mem_secondClosedNeighborSet GU _
      · exact mem_secondClosedNeighborSet_iff.mpr (Or.inr (Or.inl hadj))
      · exact mem_secondClosedNeighborSet_iff.mpr (Or.inr (Or.inr ⟨emb w, htw, hws⟩))
    · have hz_notC : z.1 ∉ C := hN2_notC z hz
      refine ⟨⟨⟨z.1, hz_notC⟩, z.2⟩, ?_, rfl⟩
      rw [mem_secondClosedNeighborSet_iff]
      rcases mem_secondClosedNeighborSet_iff.mp hz with heq | hadj | ⟨w, hzw, hws⟩
      · have hval : z.1 = s.1 := congrArg Subtype.val heq
        exact Or.inl (Subtype.ext (Subtype.ext hval))
      · exact Or.inr (Or.inl hadj)
      · have hw_notC : w.1 ∉ C := fun hwC ↦ s.2 (hcl hwC hws)
        exact Or.inr (Or.inr ⟨⟨⟨w.1, hw_notC⟩, w.2⟩, hzw, hws⟩)
  let DS : Set US := emb ⁻¹' D
  have himg_DS : emb '' DS = D := by
    refine Set.Subset.antisymm (Set.image_preimage_subset emb D) fun z hzD ↦ ?_
    exact ⟨⟨⟨z.1, hN2_notC z (hD_sub hzD)⟩, z.2⟩, hzD, rfl⟩
  have hDS_sub : DS ⊆ secondClosedNeighborSet GUS ⟨s, Nat.le_refl _⟩ := by
    rw [← Set.image_subset_image_iff emb.injective, himg_DS, himg_N2]; exact hD_sub
  have hDS_ne : DS.Nonempty := by rw [← Set.image_nonempty, himg_DS]; exact hD_ne
  have hDS_mod : GUS.IsModule DS := emb.isModule_preimage hD_mod
  have hDS_dom : GUS.IsSubsetDominatingSet (secondClosedNeighborSet GUS ⟨s, Nat.le_refl _⟩) DS := by
    rw [isSubsetDominatingSet_iff]
    intro t ht
    have hzt : emb t ∈ secondClosedNeighborSet GU ⟨s.1, Nat.le_refl _⟩ := by
      rw [← himg_N2]; exact ⟨t, ht, rfl⟩
    rcases (GU.isSubsetDominatingSet_iff _ _).mp hD_dom (emb t) hzt with hmem | ⟨z, hzD, hadj⟩
    · exact Or.inl hmem
    · rw [← himg_DS] at hzD
      obtain ⟨d, hdDS, rfl⟩ := hzD
      exact Or.inr ⟨d, hdDS, hadj⟩
  have hDS_prop : secondClosedNeighborSet GUS ⟨s, Nat.le_refl _⟩ ⊆ {⟨s, Nat.le_refl _⟩} ∨
      DS ⊂ secondClosedNeighborSet GUS ⟨s, Nat.le_refl _⟩ := by
    rcases hD_prop with hsingle | hssub
    · left
      intro t ht
      have hzt : emb t ∈ ({⟨s.1, Nat.le_refl _⟩} : Set U) :=
        hsingle (by rw [← himg_N2]; exact ⟨t, ht, rfl⟩)
      exact Set.mem_singleton_iff.mpr (emb.injective (Set.mem_singleton_iff.mp hzt))
    · right
      refine ⟨hDS_sub, fun hall ↦ hssub.2 ?_⟩
      rw [← himg_N2, ← himg_DS]; exact Set.image_mono hall
  exact isHExtremal_iff.mpr ⟨DS, isHomogeneousN2DomSet_iff.mpr
    ⟨hDS_sub, isHomogeneousSet_iff.mpr ⟨hDS_ne, hDS_mod⟩, hDS_dom, hDS_prop⟩⟩

private lemma exists_twoIsometric_rank_aux.{u} :
    ∀ (n : ℕ) (V : Type u) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V),
        (∃ rk : V → ℕ, Function.Injective rk ∧
          ∀ v : V, IsHExtremal (G.induce {u : V | rk v ≤ rk u}) ⟨v, Nat.le_refl _⟩) →
        ∃ rk : V → ℕ, Function.Injective rk ∧
          (∀ v : V, IsHExtremal (G.induce {u : V | rk v ≤ rk u}) ⟨v, Nat.le_refl _⟩) ∧
          ∀ (v : V) (u w : {x : V | rk v ≤ rk x}),
            G.edist u.1 w.1 ≤ 2 → (G.induce {x : V | rk v ≤ rk x}).edist u w ≤ 2 := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih V _ hcard G ⟨rk₀, hrk₀_inj, hrk₀_ord⟩
  classical
  rcases eq_or_ne n 0 with rfl | hn_pos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨isEmptyElim, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  · have huniv_ne : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
    obtain ⟨v₀, _, hv₀_min⟩ := Finset.univ.exists_min_image rk₀ huniv_ne
    have hv₀_le : ∀ u : V, rk₀ v₀ ≤ rk₀ u := fun u ↦ hv₀_min u (Finset.mem_univ u)
    have hv₀_ext : IsHExtremal G v₀ :=
      (isHExtremal_iso_iff (induceUnivIso G hv₀_le) ⟨v₀, Nat.le_refl _⟩).mp (hrk₀_ord v₀)
    by_cases hiso_v₀ : ∀ u w : {x : V | x ≠ v₀},
        G.edist u.1 w.1 ≤ 2 → (G.induce {x : V | x ≠ v₀}).edist u w ≤ 2
    · let S : Set V := {x : V | x ≠ v₀}
      let GS := G.induce S
      have hcard_S : Fintype.card S < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := v₀) (not_not.mpr rfl)
      have hex_S : ∃ rkS : S → ℕ, Function.Injective rkS ∧
          ∀ s : S, IsHExtremal (GS.induce {t : S | rkS s ≤ rkS t}) ⟨s, Nat.le_refl _⟩ := by
        refine ⟨fun s ↦ rk₀ s.1, fun s₁ s₂ h ↦ Subtype.ext (hrk₀_inj h), fun s ↦ ?_⟩
        have hs_gt : rk₀ v₀ < rk₀ s.1 :=
          lt_of_le_of_ne (hv₀_le s.1) fun h ↦ s.2 (hrk₀_inj h).symm
        let isoS := induceSubIso G (S := S) (P := {t : S | rk₀ s.1 ≤ rk₀ t.1})
          (T := {u : V | rk₀ s.1 ≤ rk₀ u}) (fun t ↦ t.2)
          (fun u h ↦ by
            have hle : rk₀ s.1 ≤ rk₀ u.1 := u.2
            rw [h] at hle; omega)
          (fun u ↦ u.2)
        exact (isHExtremal_iso_iff isoS ⟨s, Nat.le_refl _⟩).mpr (hrk₀_ord s.1)
      obtain ⟨rk', hrk'_inj, hrk'_ord, hrk'_iso⟩ :=
        ih (Fintype.card S) hcard_S S rfl GS hex_S
      let rk : V → ℕ := fun u ↦ if h : u = v₀ then 0 else rk' ⟨u, h⟩ + 1
      have hrk_v₀ : rk v₀ = 0 := by simp [rk]
      have hrk_ne : ∀ {u : V} (hu : u ≠ v₀), rk u = rk' ⟨u, hu⟩ + 1 := fun hu ↦ by simp [rk, hu]
      have hrk_inj : Function.Injective rk := by
        intro u₁ u₂ heq
        by_cases h1 : u₁ = v₀ <;> by_cases h2 : u₂ = v₀
        · rw [h1, h2]
        · rw [h1, hrk_v₀, hrk_ne h2] at heq; omega
        · rw [h2, hrk_v₀, hrk_ne h1] at heq; omega
        · rw [hrk_ne h1, hrk_ne h2] at heq
          exact congrArg Subtype.val (hrk'_inj (Nat.add_right_cancel heq))
      refine ⟨rk, hrk_inj, fun v ↦ ?_, fun v u w hedist ↦ ?_⟩
      · by_cases hv : v = v₀
        · subst v
          exact (isHExtremal_iso_iff (induceUnivIso G (S := {u : V | rk v₀ ≤ rk u})
            fun u ↦ by change rk v₀ ≤ rk u; rw [hrk_v₀]; exact Nat.zero_le _)
            ⟨v₀, Nat.le_refl _⟩).mpr hv₀_ext
        · let s : S := ⟨v, hv⟩
          have hrv : rk v = rk' s + 1 := hrk_ne hv
          let iso_v := induceSubIso G (S := S) (P := {t : S | rk' s ≤ rk' t})
            (T := {u : V | rk v ≤ rk u})
            (fun t ↦ by
              change rk v ≤ rk t.1.1
              have ht_le : rk' s ≤ rk' t.1 := t.2
              have hrt : rk t.1.1 = rk' t.1 + 1 := hrk_ne t.1.2; omega)
            (fun u h ↦ by
              have hle : rk v ≤ rk u.1 := u.2
              have hru : rk u.1 = 0 := h ▸ hrk_v₀; omega)
            (fun u ↦ by
              have hu_ne : u.1 ≠ v₀ := fun h ↦ by
                have hle : rk v ≤ rk u.1 := u.2
                have hru : rk u.1 = 0 := h ▸ hrk_v₀; omega
              change rk' s ≤ rk' ⟨u.1, hu_ne⟩
              have hle : rk v ≤ rk u.1 := u.2
              have hru : rk u.1 = rk' ⟨u.1, hu_ne⟩ + 1 := hrk_ne hu_ne; omega)
          exact (isHExtremal_iso_iff iso_v ⟨s, Nat.le_refl _⟩).mp (hrk'_ord s)
      · by_cases hv : v = v₀
        · subst v
          let iso₀ := induceUnivIso G (S := {x : V | rk v₀ ≤ rk x}) fun x ↦ by
            change rk v₀ ≤ rk x; rw [hrk_v₀]; exact Nat.zero_le _
          exact (iso₀.edist_eq u w).symm.trans_le hedist
        · let s : S := ⟨v, hv⟩
          have hrv : rk v = rk' s + 1 := hrk_ne hv
          have hu_ne : u.1 ≠ v₀ := fun h ↦ by
            have hle : rk v ≤ rk u.1 := u.2; have hru : rk u.1 = 0 := h ▸ hrk_v₀; omega
          have hw_ne : w.1 ≠ v₀ := fun h ↦ by
            have hle : rk v ≤ rk w.1 := w.2; have hrw : rk w.1 = 0 := h ▸ hrk_v₀; omega
          have hu_le : rk' s ≤ rk' ⟨u.1, hu_ne⟩ := by
            have hle : rk v ≤ rk u.1 := u.2
            have hru : rk u.1 = rk' ⟨u.1, hu_ne⟩ + 1 := hrk_ne hu_ne; omega
          have hw_le : rk' s ≤ rk' ⟨w.1, hw_ne⟩ := by
            have hle : rk v ≤ rk w.1 := w.2
            have hrw : rk w.1 = rk' ⟨w.1, hw_ne⟩ + 1 := hrk_ne hw_ne; omega
          have hedist_sub := hrk'_iso s ⟨⟨u.1, hu_ne⟩, hu_le⟩ ⟨⟨w.1, hw_ne⟩, hw_le⟩
            (hiso_v₀ ⟨u.1, hu_ne⟩ ⟨w.1, hw_ne⟩ hedist)
          let hom_v : GS.induce {t : S | rk' s ≤ rk' t} →g G.induce {x : V | rk v ≤ rk x} :=
            ⟨fun t ↦ ⟨t.1.1, by
              change rk v ≤ rk t.1.1; have ht_le : rk' s ≤ rk' t.1 := t.2
              have hrt : rk t.1.1 = rk' t.1 + 1 := hrk_ne t.1.2; omega⟩, id⟩
          exact (hom_v.edist_le ⟨⟨u.1, hu_ne⟩, hu_le⟩ ⟨⟨w.1, hw_ne⟩, hw_le⟩).trans hedist_sub
    · have hN2_eq_N1 : secondClosedNeighborSet G v₀ = G.closedNeighborSet v₀ :=
        secondClosedNeighborSet_eq_closedNeighborSet_of_not_twoIsometric hv₀_ext hiso_v₀
      let C : Set V := G.closedNeighborSet v₀
      have hv₀C : v₀ ∈ C := G.self_mem_closedNeighborSet v₀
      have hC_closed : ∀ ⦃a b : V⦄, a ∈ C → G.Adj a b → b ∈ C := by
        intro a b ha hadj
        change b ∈ G.closedNeighborSet v₀
        rw [← hN2_eq_N1, mem_secondClosedNeighborSet_iff]
        rcases (G.mem_closedNeighborSet v₀ a).mp ha with rfl | hadj_v₀a
        · exact Or.inr (Or.inl hadj.symm)
        · exact Or.inr (Or.inr ⟨a, hadj.symm, hadj_v₀a.symm⟩)
      let S : Set V := {u : V | u ∉ C}
      let GS := G.induce S
      have hcard_S : Fintype.card S < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := v₀) (not_not.mpr hv₀C)
      have hex_S : ∃ rkS : S → ℕ, Function.Injective rkS ∧
          ∀ s : S, IsHExtremal (GS.induce {t : S | rkS s ≤ rkS t}) ⟨s, Nat.le_refl _⟩ :=
        ⟨fun s ↦ rk₀ s.1, fun s₁ s₂ h ↦ Subtype.ext (hrk₀_inj h),
          isHExtremal_induce_compl_of_closed hC_closed hrk₀_ord⟩
      obtain ⟨rk'', hrk''_inj, hrk''_ord, hrk''_iso⟩ :=
        ih (Fintype.card S) hcard_S S rfl GS hex_S
      let base : V → ℕ := fun u ↦ (Fintype.equivFin V u).1
      have hbase_lt : ∀ u : V, base u < n := fun u ↦ hcard ▸ (Fintype.equivFin V u).isLt
      have hbase_inj : Function.Injective base := fun u₁ u₂ h ↦
        (Fintype.equivFin V).injective (Fin.ext h)
      let rk : V → ℕ := fun u ↦
        if huC : u ∈ C then if u = v₀ then n else base u else (n + 1) + rk'' ⟨u, huC⟩
      have hrk_v₀ : rk v₀ = n := by simp [rk, hv₀C]
      have hrk_C : ∀ {u : V}, u ∈ C → u ≠ v₀ → rk u = base u := fun huC hne ↦ by
        simp [rk, huC, hne]
      have hrk_notC : ∀ {u : V} (hu : u ∉ C), rk u = (n + 1) + rk'' ⟨u, hu⟩ := fun hu ↦ by
        simp [rk, hu]
      have hrk_le_n_of_C : ∀ {u : V}, u ∈ C → rk u ≤ n := fun {u} huC ↦ by
        by_cases h : u = v₀
        · rw [h, hrk_v₀]
        · rw [hrk_C huC h]; exact (hbase_lt u).le
      have hrk_inj : Function.Injective rk := by
        intro u₁ u₂ heq
        by_cases hC1 : u₁ ∈ C <;> by_cases hC2 : u₂ ∈ C
        · by_cases hv1 : u₁ = v₀ <;> by_cases hv2 : u₂ = v₀
          · rw [hv1, hv2]
          · rw [hv1, hrk_v₀, hrk_C hC2 hv2] at heq; linarith [hbase_lt u₂]
          · rw [hv2, hrk_v₀, hrk_C hC1 hv1] at heq; linarith [hbase_lt u₁]
          · rw [hrk_C hC1 hv1, hrk_C hC2 hv2] at heq; exact hbase_inj heq
        · have hle1 := hrk_le_n_of_C hC1
          rw [hrk_notC hC2] at heq; omega
        · have hle2 := hrk_le_n_of_C hC2
          rw [hrk_notC hC1] at heq; omega
        · rw [hrk_notC hC1, hrk_notC hC2] at heq
          exact congrArg Subtype.val (hrk''_inj (Nat.add_left_cancel heq))
      refine ⟨rk, hrk_inj, fun v ↦ ?_, fun v u w hedist ↦ ?_⟩
      · by_cases hvC : v ∈ C
        · let U : Set V := {u : V | rk v ≤ rk u}
          let GU := G.induce U
          by_cases hvv₀ : v = v₀
          · subst v
            have hN2_single :
                secondClosedNeighborSet GU ⟨v₀, Nat.le_refl _⟩ ⊆ {⟨v₀, Nat.le_refl _⟩} := by
              intro z hz
              have hz_in_C : z.1 ∈ C := by
                rcases mem_secondClosedNeighborSet_iff.mp hz with heq | hadj | ⟨m, hzm, hmv₀⟩
                · exact congrArg Subtype.val heq ▸ hv₀C
                · exact hC_closed hv₀C hadj.symm
                · exact hC_closed (hC_closed hv₀C hmv₀.symm) hzm.symm
              have hz_rk : rk v₀ ≤ rk z.1 := z.2
              have hz_eq : z.1 = v₀ := by
                by_contra hne
                have hrz := hrk_C hz_in_C hne
                have hlt := hbase_lt z.1
                omega
              exact Set.mem_singleton_iff.mpr (Subtype.ext hz_eq)
            refine isHExtremal_iff.mpr
              ⟨{⟨v₀, Nat.le_refl _⟩}, isHomogeneousN2DomSet_iff.mpr ?_⟩
            exact ⟨Set.singleton_subset_iff.mpr (self_mem_secondClosedNeighborSet GU _),
              isHomogeneousSet_singleton GU _,
              (GU.isSubsetDominatingSet_self _).anti_left hN2_single, Or.inl hN2_single⟩
          · have hv₀_mem_U : v₀ ∈ U := by
              change rk v ≤ rk v₀
              rw [hrk_v₀]; exact hrk_le_n_of_C hvC
            let v₀U : U := ⟨v₀, hv₀_mem_U⟩
            have hadj_vv₀ : G.Adj v v₀ := by
              rcases (G.mem_closedNeighborSet v₀ v).mp hvC with rfl | hadj
              · exact absurd rfl hvv₀
              · exact hadj.symm
            have hv₀_in_N2 : v₀U ∈ secondClosedNeighborSet GU ⟨v, Nat.le_refl _⟩ :=
              mem_secondClosedNeighborSet_iff.mpr (Or.inr (Or.inl hadj_vv₀.symm))
            have hN2_in_C : ∀ z ∈ secondClosedNeighborSet GU ⟨v, Nat.le_refl _⟩, z.1 ∈ C := by
              intro z hz
              rcases mem_secondClosedNeighborSet_iff.mp hz with heq | hadj | ⟨m, hzm, hmv⟩
              · exact congrArg Subtype.val heq ▸ hvC
              · exact hC_closed hvC hadj.symm
              · exact hC_closed (hC_closed hvC hmv.symm) hzm.symm
            refine isHExtremal_iff.mpr ⟨{v₀U}, isHomogeneousN2DomSet_iff.mpr ?_⟩
            refine ⟨Set.singleton_subset_iff.mpr hv₀_in_N2,
              isHomogeneousSet_singleton GU v₀U, ?_, Or.inr ?_⟩
            · rw [isSubsetDominatingSet_iff]
              intro z hz
              rcases (G.mem_closedNeighborSet v₀ z.1).mp (hN2_in_C z hz) with heq | hadj
              · exact Or.inl (Subtype.ext heq)
              · exact Or.inr ⟨v₀U, Set.mem_singleton v₀U, hadj⟩
            · refine ⟨Set.singleton_subset_iff.mpr hv₀_in_N2, fun hall ↦ hvv₀ ?_⟩
              exact congrArg Subtype.val
                (Set.mem_singleton_iff.mp (hall (self_mem_secondClosedNeighborSet GU _)))
        · let s : S := ⟨v, hvC⟩
          have hrv : rk v = (n + 1) + rk'' s := hrk_notC hvC
          let iso_v := induceSubIso G (S := S) (P := {t : S | rk'' s ≤ rk'' t})
            (T := {u : V | rk v ≤ rk u})
            (fun t ↦ by
              change rk v ≤ rk t.1.1
              have ht_le : rk'' s ≤ rk'' t.1 := t.2
              have hrt : rk t.1.1 = (n + 1) + rk'' t.1 := hrk_notC t.1.2
              omega)
            (fun u huC ↦ by
              have hle : rk v ≤ rk u.1 := u.2
              have hu_le_n := hrk_le_n_of_C huC
              omega)
            (fun u ↦ by
              have hu_notC : u.1 ∉ C := fun huC ↦ by
                have hle : rk v ≤ rk u.1 := u.2
                have hu_le_n := hrk_le_n_of_C huC
                omega
              change rk'' s ≤ rk'' ⟨u.1, hu_notC⟩
              have hle : rk v ≤ rk u.1 := u.2
              have hru : rk u.1 = (n + 1) + rk'' ⟨u.1, hu_notC⟩ := hrk_notC hu_notC
              omega)
          exact (isHExtremal_iso_iff iso_v ⟨s, Nat.le_refl _⟩).mp (hrk''_ord s)
      · let U : Set V := {x : V | rk v ≤ rk x}
        let GU := G.induce U
        have huw_N2 : u.1 ∈ secondClosedNeighborSet G w.1 :=
          mem_secondClosedNeighborSet_iff_edist.mpr hedist
        by_cases hvC : v ∈ C
        · by_cases hwC : w.1 ∈ C
          · have huC : u.1 ∈ C := by
              rcases mem_secondClosedNeighborSet_iff.mp huw_N2 with heq | hadj | ⟨m, hum, hmw⟩
              · rw [heq]; exact hwC
              · exact hC_closed hwC hadj.symm
              · exact hC_closed (hC_closed hwC hmw.symm) hum.symm
            by_cases hvv₀ : v = v₀
            · subst v
              have hu_eq : u.1 = v₀ := by
                by_contra hne
                have hle : rk v₀ ≤ rk u.1 := u.2
                have hru := hrk_C huC hne
                have hlt := hbase_lt u.1
                omega
              have hw_eq : w.1 = v₀ := by
                by_contra hne
                have hle : rk v₀ ≤ rk w.1 := w.2
                have hrw := hrk_C hwC hne
                have hlt := hbase_lt w.1
                omega
              simp [Subtype.ext (hu_eq.trans hw_eq.symm)]
            · have hv₀_mem_U : v₀ ∈ U := by
                change rk v ≤ rk v₀
                rw [hrk_v₀]; exact hrk_le_n_of_C hvC
              let v₀U : U := ⟨v₀, hv₀_mem_U⟩
              rw [← mem_secondClosedNeighborSet_iff_edist, mem_secondClosedNeighborSet_iff]
              rcases (G.mem_closedNeighborSet v₀ u.1).mp huC with hu_eq | hadj_v₀u
              · rcases (G.mem_closedNeighborSet v₀ w.1).mp hwC with hw_eq | hadj_v₀w
                · exact Or.inl (Subtype.ext (hu_eq.trans hw_eq.symm))
                · exact Or.inr (Or.inl (show G.Adj u.1 w.1 by rwa [hu_eq]))
              · rcases (G.mem_closedNeighborSet v₀ w.1).mp hwC with hw_eq | hadj_v₀w
                · exact Or.inr (Or.inl (show G.Adj u.1 w.1 by rw [hw_eq]; exact hadj_v₀u.symm))
                · exact Or.inr (Or.inr ⟨v₀U, hadj_v₀u.symm, hadj_v₀w⟩)
          · have hS_sub_U : ∀ x : V, x ∉ C → x ∈ U := by
              intro x hx_notC; change rk v ≤ rk x
              have hv_le_n := hrk_le_n_of_C hvC
              rw [hrk_notC hx_notC]; omega
            rw [← mem_secondClosedNeighborSet_iff_edist, mem_secondClosedNeighborSet_iff]
            rcases mem_secondClosedNeighborSet_iff.mp huw_N2 with heq | hadj | ⟨m, hum, hmw⟩
            · exact Or.inl (Subtype.ext heq)
            · exact Or.inr (Or.inl hadj)
            · have hm_notC : m ∉ C := fun hmC ↦ hwC (hC_closed hmC hmw)
              exact Or.inr (Or.inr ⟨⟨m, hS_sub_U m hm_notC⟩, hum, hmw⟩)
        · let s : S := ⟨v, hvC⟩
          have hrv : rk v = (n + 1) + rk'' s := hrk_notC hvC
          have hu_notC : u.1 ∉ C := fun huC ↦ by
            have hle : rk v ≤ rk u.1 := u.2
            have hu_le_n := hrk_le_n_of_C huC
            omega
          have hw_notC : w.1 ∉ C := fun hwC ↦ by
            have hle : rk v ≤ rk w.1 := w.2
            have hw_le_n := hrk_le_n_of_C hwC
            omega
          have hu_le : rk'' s ≤ rk'' ⟨u.1, hu_notC⟩ := by
            have hle : rk v ≤ rk u.1 := u.2
            have hru : rk u.1 = (n + 1) + rk'' ⟨u.1, hu_notC⟩ := hrk_notC hu_notC
            omega
          have hw_le : rk'' s ≤ rk'' ⟨w.1, hw_notC⟩ := by
            have hle : rk v ≤ rk w.1 := w.2
            have hrw : rk w.1 = (n + 1) + rk'' ⟨w.1, hw_notC⟩ := hrk_notC hw_notC
            omega
          have hedist_S : GS.edist ⟨u.1, hu_notC⟩ ⟨w.1, hw_notC⟩ ≤ 2 := by
            rw [← mem_secondClosedNeighborSet_iff_edist, mem_secondClosedNeighborSet_iff]
            rcases mem_secondClosedNeighborSet_iff.mp huw_N2 with heq | hadj | ⟨m, hum, hmw⟩
            · exact Or.inl (Subtype.ext heq)
            · exact Or.inr (Or.inl hadj)
            · have hm_notC : m ∉ C := fun hmC ↦ hw_notC (hC_closed hmC hmw)
              exact Or.inr (Or.inr ⟨⟨m, hm_notC⟩, hum, hmw⟩)
          have hedist_sub :=
            hrk''_iso s ⟨⟨u.1, hu_notC⟩, hu_le⟩ ⟨⟨w.1, hw_notC⟩, hw_le⟩ hedist_S
          let hom_v : GS.induce {t : S | rk'' s ≤ rk'' t} →g GU :=
            ⟨fun t ↦ ⟨t.1.1, by
              change rk v ≤ rk t.1.1
              have ht_le : rk'' s ≤ rk'' t.1 := t.2
              have hrt : rk t.1.1 = (n + 1) + rk'' t.1 := hrk_notC t.1.2
              omega⟩, id⟩
          exact (hom_v.edist_le ⟨⟨u.1, hu_notC⟩, hu_le⟩ ⟨⟨w.1, hw_notC⟩, hw_le⟩).trans hedist_sub

/-- Rank-function formulation of `2`-isometric homogeneous orderings: every finite graph admitting
an injective homogeneous rank function admits an injective `2`-isometric homogeneous rank
function. -/
private lemma exists_twoIsometric_rank {V : Type*} [Finite V] (G : SimpleGraph V)
    (hex : ∃ rk : V → ℕ, Function.Injective rk ∧
      ∀ v : V, IsHExtremal (G.induce {u : V | rk v ≤ rk u}) ⟨v, Nat.le_refl _⟩) :
    ∃ rk : V → ℕ, Function.Injective rk ∧
      (∀ v : V, IsHExtremal (G.induce {u : V | rk v ≤ rk u}) ⟨v, Nat.le_refl _⟩) ∧
      ∀ (v : V) (u w : {x : V | rk v ≤ rk x}),
        G.edist u.1 w.1 ≤ 2 → (G.induce {x : V | rk v ≤ rk x}).edist u w ≤ 2 := by
  let _ := Fintype.ofFinite V
  exact exists_twoIsometric_rank_aux (Fintype.card V) V rfl G hex

/-- A homogeneous ordering `σ : Fin (Fintype.card V) ≃ V` of `G` whose induced suffix subgraphs
`G^{\ge k}` are all `2`-isometric in `G`. -/
def IsTwoIsometricHomogeneousOrdering {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) : Prop :=
  (∀ k : Fin (Fintype.card V),
    IsHExtremal (G.induce {u : V | k ≤ σ.symm u}) ⟨σ k, (σ.symm_apply_apply k).ge⟩) ∧
  ∀ (k : Fin (Fintype.card V)) (u w : {x : V | k ≤ σ.symm x}),
    G.edist u.1 w.1 ≤ 2 → (G.induce {x : V | k ≤ σ.symm x}).edist u w ≤ 2

theorem isTwoIsometricHomogeneousOrdering_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) :
    IsTwoIsometricHomogeneousOrdering G σ =
      ((∀ k : Fin (Fintype.card V),
        IsHExtremal (G.induce {u : V | k ≤ σ.symm u}) ⟨σ k, (σ.symm_apply_apply k).ge⟩) ∧
      ∀ (k : Fin (Fintype.card V)) (u w : {x : V | k ≤ σ.symm x}),
        G.edist u.1 w.1 ≤ 2 → (G.induce {x : V | k ≤ σ.symm x}).edist u w ≤ 2) := by
  rfl

@[simp, grind =]
theorem isTwoIsometricHomogeneousOrdering_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} :
    IsTwoIsometricHomogeneousOrdering G σ ↔
      (∀ k : Fin (Fintype.card V),
        IsHExtremal (G.induce {u : V | k ≤ σ.symm u}) ⟨σ k, (σ.symm_apply_apply k).ge⟩) ∧
      ∀ (k : Fin (Fintype.card V)) (u w : {x : V | k ≤ σ.symm x}),
        G.edist u.1 w.1 ≤ 2 → (G.induce {x : V | k ≤ σ.symm x}).edist u w ≤ 2 := by
  rfl

/-- Every finite homogeneously orderable graph `G` admits a `2`-isometric homogeneous ordering. -/
theorem exists_twoIsometric_homogeneousOrdering {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsHomogeneouslyOrderable G) :
    ∃ σ : Fin (Fintype.card V) ≃ V, IsTwoIsometricHomogeneousOrdering G σ := by
  obtain ⟨σ₀, hσ₀⟩ := isHomogeneouslyOrderable_iff.mp hG
  have hex_rk : ∃ rk : V → ℕ, Function.Injective rk ∧
      ∀ v : V, IsHExtremal (G.induce {u : V | rk v ≤ rk u}) ⟨v, Nat.le_refl _⟩ := by
    refine ⟨fun u ↦ (σ₀.symm u).1, fun u₁ u₂ h ↦ σ₀.symm.injective (Fin.ext h), fun v ↦ ?_⟩
    have hv := hσ₀ (σ₀.symm v)
    let iso_v := induceCongrIso G (S := {u : V | σ₀.symm v ≤ σ₀.symm u})
      (T := {u : V | (σ₀.symm v).1 ≤ (σ₀.symm u).1}) fun _ ↦ Iff.rfl
    have hpt : iso_v ⟨σ₀ (σ₀.symm v), (σ₀.symm_apply_apply (σ₀.symm v)).ge⟩ =
        ⟨v, Nat.le_refl _⟩ := Subtype.ext (σ₀.apply_symm_apply v)
    rw [← hpt]
    exact (isHExtremal_iso_iff iso_v _).mp hv
  obtain ⟨rk, hrk_inj, hrk_ord, hrk_iso⟩ := exists_twoIsometric_rank G hex_rk
  let _ : LinearOrder V := LinearOrder.lift' rk hrk_inj
  let oiso : Fin (Fintype.card V) ≃o (Finset.univ : Finset V) :=
    (Finset.univ : Finset V).orderIsoOfFin Finset.card_univ
  let uequiv : (Finset.univ : Finset V) ≃ V :=
    ⟨Subtype.val, fun v ↦ ⟨v, Finset.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σ : Fin (Fintype.card V) ≃ V := oiso.toEquiv.trans uequiv
  have hle_iff : ∀ (k : Fin (Fintype.card V)) (u : V),
      k ≤ σ.symm u ↔ rk (σ k) ≤ rk u := by
    intro k u
    have h1 : k ≤ σ.symm u ↔ oiso k ≤ oiso (σ.symm u) := oiso.le_iff_le.symm
    have h2 : oiso (σ.symm u) = ⟨u, Finset.mem_univ u⟩ := oiso.apply_symm_apply _
    rw [h1, h2]; rfl
  refine ⟨σ, isTwoIsometricHomogeneousOrdering_iff.mpr ⟨fun k ↦ ?_, fun k u w hedist ↦ ?_⟩⟩
  · let iso_k := induceCongrIso G (S := {u : V | rk (σ k) ≤ rk u})
      (T := {u : V | k ≤ σ.symm u}) fun u ↦ (hle_iff k u).symm
    exact (isHExtremal_iso_iff iso_k ⟨σ k, Nat.le_refl _⟩).mp (hrk_ord (σ k))
  · have hu' : rk (σ k) ≤ rk u.1 := (hle_iff k u.1).mp u.2
    have hw' : rk (σ k) ≤ rk w.1 := (hle_iff k w.1).mp w.2
    have hedist_rk := hrk_iso (σ k) ⟨u.1, hu'⟩ ⟨w.1, hw'⟩ hedist
    let hom_k : G.induce {x : V | rk (σ k) ≤ rk x} →g G.induce {x : V | k ≤ σ.symm x} :=
      ⟨fun x ↦ ⟨x.1, (hle_iff k x.1).mpr x.2⟩, id⟩
    exact (hom_k.edist_le ⟨u.1, hu'⟩ ⟨w.1, hw'⟩).trans hedist_rk

/-- Main domination–packing bound for homogeneously orderable graphs: for every finite
homogeneously orderable graph `G`, `γ(G) ≤ 2 ρ(G)`. -/
theorem dominationNumber_le_two_mul_packingNumber_of_isHomogeneouslyOrderable {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : IsHomogeneouslyOrderable G) :
    G.dominationNumber ≤ 2 * G.packingNumber := by
  classical
  obtain ⟨σ, hσ⟩ := exists_twoIsometric_homogeneousOrdering hG
  rcases isTwoIsometricHomogeneousOrdering_iff.mp hσ with ⟨hord, hiso⟩
  have hex_f : ∀ w : V, ∃ fw : V,
      (∀ u : V, σ.symm w ≤ σ.symm u → G.edist u w ≤ 2 →
        u ∈ G.closedNeighborSet w ∨ G.Adj fw u) := by
    intro w
    let k := σ.symm w
    let Gk := G.induce {u : V | k ≤ σ.symm u}
    have hwk_mem : w ∈ {u : V | k ≤ σ.symm u} := le_refl k
    have hwk_ext : IsHExtremal Gk ⟨w, hwk_mem⟩ := by
      have hk := hord k
      have hpt : (⟨σ k, (σ.symm_apply_apply k).ge⟩ : {u : V | k ≤ σ.symm u}) = ⟨w, hwk_mem⟩ :=
        Subtype.ext (σ.apply_symm_apply w)
      rwa [hpt] at hk
    obtain ⟨Dk, hDk, hDk_sub_N1, _⟩ := exists_homogeneousN2DomSet_subset_closedNeighborSet hwk_ext
    rcases isHomogeneousN2DomSet_iff.mp hDk with ⟨_, hDk_hom, hDk_dom, _⟩
    rcases isHomogeneousSet_iff.mp hDk_hom with ⟨⟨d₀, hd₀⟩, hDk_mod⟩
    refine ⟨d₀.1, fun u hku hedist ↦ ?_⟩
    have hedist_Gk : Gk.edist ⟨u, hku⟩ ⟨w, hwk_mem⟩ ≤ 2 :=
      hiso k ⟨u, hku⟩ ⟨w, hwk_mem⟩ hedist
    by_cases huDk : (⟨u, hku⟩ : {x : V | k ≤ σ.symm x}) ∈ Dk
    · left
      rcases (Gk.mem_closedNeighborSet ⟨w, hwk_mem⟩ ⟨u, hku⟩).mp (hDk_sub_N1 huDk) with heq | hadj
      · exact (G.mem_closedNeighborSet w u).mpr (Or.inl (congrArg Subtype.val heq))
      · exact (G.mem_closedNeighborSet w u).mpr (Or.inr hadj)
    · right
      rcases (Gk.isSubsetDominatingSet_iff _ _).mp hDk_dom ⟨u, hku⟩
          (mem_secondClosedNeighborSet_iff_edist.mpr hedist_Gk) with
        huDk' | ⟨d, hdDk, hadj_du⟩
      · exact absurd huDk' huDk
      · exact ((hDk_mod.adj_iff huDk hdDk hd₀).mp hadj_du.symm).symm
  choose f hf using hex_f
  let OptPackings : Finset (Finset V) :=
    Finset.univ.filter fun P : Finset V ↦
      G.IsTwoPacking (P : Set V) ∧ P.card = G.packingNumber
  have hOpt_ne : OptPackings.Nonempty := by
    obtain ⟨P₀, hP₀, hcard₀⟩ := G.exists_isTwoPacking_card_eq_packingNumber
    exact ⟨P₀, Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, hP₀, hcard₀⟩⟩
  obtain ⟨P, hP_mem, hP_min⟩ :=
    OptPackings.exists_min_image (fun Q : Finset V ↦ ∑ v ∈ Q, (σ.symm v : ℕ)) hOpt_ne
  obtain ⟨_, hP_pack, hP_card⟩ := Finset.mem_filter.mp hP_mem
  let D : Finset V := P ∪ P.image f
  have hdom : G.IsDominatingSet (D : Set V) := by
    rw [isDominatingSet_iff]
    intro w hw
    by_contra! hnone
    have hndom_P : ∀ z ∈ P, w ∉ G.closedNeighborSet z := by
      intro z hz hmem
      have hzD : z ∈ (D : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left _ hz)
      rcases (G.mem_closedNeighborSet z w).mp hmem with rfl | hadj
      · exact hw hzD
      · exact hnone z hzD hadj.symm
    have hwP : w ∉ P := fun hw_in ↦ hndom_P w hw_in (G.self_mem_closedNeighborSet w)
    have hnot_ins : ¬ G.IsTwoPacking ((insert w P : Finset V) : Set V) := by
      intro hP_ins
      have hle := G.le_packingNumber_of_isTwoPacking hP_ins
      rw [Finset.card_insert_of_notMem hwP, hP_card] at hle; omega
    have hex_close : ∃ z ∈ P, ¬ Disjoint (G.closedNeighborSet w) (G.closedNeighborSet z) := by
      by_contra! hall
      apply hnot_ins
      rw [Finset.coe_insert, isTwoPacking_iff]
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxP
      · rcases Set.mem_insert_iff.mp hy with rfl | hyP
        · exact absurd rfl hxy
        · exact hall y hyP
      · rcases Set.mem_insert_iff.mp hy with rfl | hyP
        · exact (hall x hxP).symm
        · exact (isTwoPacking_iff G (P : Set V)).mp hP_pack hxP hyP hxy
    have hclose_prop : ∀ z ∈ P, ¬ Disjoint (G.closedNeighborSet w) (G.closedNeighborSet z) →
        σ.symm w < σ.symm z ∧ G.Adj (f w) z := by
      intro z hz hndisj
      have hzw_ne : z ≠ w := fun h ↦ hwP (h ▸ hz)
      have hedist_zw : G.edist z w ≤ 2 := by
        by_contra hgt
        have h3 : (3 : ℕ∞) ≤ G.edist z w := by
          have h23 : (2 : ℕ∞) + 1 = 3 := by norm_num
          rw [← h23, ENat.add_one_le_iff (by simp)]
          exact not_le.mp hgt
        exact hndisj ((G.disjoint_closedNeighborSet_iff_three_le_edist hzw_ne).mpr h3).symm
      have hw_lt_z : σ.symm w < σ.symm z := by
        by_contra! hz_le_w
        rcases hf z w hz_le_w (by rwa [SimpleGraph.edist_comm]) with hw_in_Nz | hadj_fz_w
        · exact hndom_P z hz hw_in_Nz
        · have hfz_D : f z ∈ (D : Set V) :=
            Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem f hz))
          exact hnone (f z) hfz_D hadj_fz_w.symm
      refine ⟨hw_lt_z, ?_⟩
      rcases hf w z hw_lt_z.le hedist_zw with hz_in_Nw | hadj_fw_z
      · exfalso
        apply hndom_P z hz
        rcases (G.mem_closedNeighborSet w z).mp hz_in_Nw with hzw_eq | hadj_wz
        · rw [hzw_eq]; exact G.self_mem_closedNeighborSet w
        · exact (G.mem_closedNeighborSet z w).mpr (Or.inr hadj_wz.symm)
      · exact hadj_fw_z
    obtain ⟨z, hz_mem, hz_ndisj⟩ := hex_close
    have huniq : ∀ z' ∈ P, ¬ Disjoint (G.closedNeighborSet w) (G.closedNeighborSet z') →
        z' = z := by
      intro z' hz'_mem hz'_ndisj
      by_contra hne
      have hadj_z := (hclose_prop z hz_mem hz_ndisj).2
      have hadj_z' := (hclose_prop z' hz'_mem hz'_ndisj).2
      have hdisj := (isTwoPacking_iff G (P : Set V)).mp hP_pack hz'_mem hz_mem hne
      exact Set.disjoint_left.mp hdisj
        ((G.mem_closedNeighborSet z' (f w)).mpr (Or.inr hadj_z'.symm))
        ((G.mem_closedNeighborSet z (f w)).mpr (Or.inr hadj_z.symm))
    let P' : Finset V := insert w (P.erase z)
    have hw_notMem_erase : w ∉ P.erase z := fun hm ↦ hwP (Finset.mem_of_mem_erase hm)
    have hP'_pack : G.IsTwoPacking (P' : Set V) := by
      rw [Finset.coe_insert, isTwoPacking_iff]
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hx_er
      · rcases Set.mem_insert_iff.mp hy with rfl | hy_er
        · exact absurd rfl hxy
        · rw [Finset.mem_coe, Finset.mem_erase] at hy_er
          by_contra hnd
          exact hy_er.1 (huniq y hy_er.2 hnd)
      · rcases Set.mem_insert_iff.mp hy with rfl | hy_er
        · rw [Finset.mem_coe, Finset.mem_erase] at hx_er
          by_contra hnd
          exact hx_er.1 (huniq x hx_er.2 fun hd ↦ hnd hd.symm)
        · exact (isTwoPacking_iff G (P : Set V)).mp hP_pack
            (Finset.mem_of_mem_erase hx_er) (Finset.mem_of_mem_erase hy_er) hxy
    have hP'_card : P'.card = G.packingNumber := by
      rw [Finset.card_insert_of_notMem hw_notMem_erase, Finset.card_erase_of_mem hz_mem, hP_card]
      have hpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨z, hz_mem⟩
      rw [← hP_card]; omega
    have hlt_idx : (σ.symm w : ℕ) < (σ.symm z : ℕ) := (hclose_prop z hz_mem hz_ndisj).1
    have hsum_lt : ∑ v ∈ P', (σ.symm v : ℕ) < ∑ v ∈ P, (σ.symm v : ℕ) := by
      have hsum_P := (Finset.add_sum_erase P (fun v ↦ (σ.symm v : ℕ)) hz_mem).symm
      have hsum_P' : ∑ v ∈ P', (σ.symm v : ℕ) =
          (σ.symm w : ℕ) + ∑ v ∈ P.erase z, (σ.symm v : ℕ) := Finset.sum_insert hw_notMem_erase
      omega
    exact not_lt_of_ge
      (hP_min P' (Finset.mem_filter.mpr ⟨Finset.mem_univ P', hP'_pack, hP'_card⟩)) hsum_lt
  calc
    G.dominationNumber ≤ D.card := G.dominationNumber_le_of_isDominatingSet hdom
    _ ≤ P.card + (P.image f).card := Finset.card_union_le P (P.image f)
    _ ≤ P.card + P.card := Nat.add_le_add_left Finset.card_image_le P.card
    _ = 2 * G.packingNumber := by omega

end TwoIsometricAndMainTheorem

/-! ### 5. Sharpness on `cycleGraph 4` -/

section CycleFourSharpness

private lemma isHExtremal_induce_cycleGraph_four (k : Fin 4) :
    IsHExtremal ((cycleGraph 4).induce {u : Fin 4 | k ≤ u}) ⟨k, le_refl k⟩ := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases hk with rfl | rfl | rfl | rfl
  · let D₀ : Set {u : Fin 4 | (0 : Fin 4) ≤ u} := {x | x.1 = 1 ∨ x.1 = 3}
    refine isHExtremal_iff.mpr ⟨D₀, isHomogeneousN2DomSet_iff.mpr ?_⟩
    have hN2 : secondClosedNeighborSet ((cycleGraph 4).induce {u : Fin 4 | (0 : Fin 4) ≤ u})
        ⟨0, by decide⟩ = Set.univ := by
      ext ⟨u, hu⟩
      simp only [Set.mem_univ, iff_true, mem_secondClosedNeighborSet_iff]
      revert hu
      fin_cases u
      · intro _; exact Or.inl rfl
      · intro _; exact Or.inr (Or.inl (by change (cycleGraph 4).Adj 1 0; decide))
      · intro _; exact Or.inr (Or.inr ⟨⟨1, by decide⟩,
          by change (cycleGraph 4).Adj 2 1; decide, by change (cycleGraph 4).Adj 1 0; decide⟩)
      · intro _; exact Or.inr (Or.inl (by change (cycleGraph 4).Adj 3 0; decide))
    rw [hN2]
    refine ⟨Set.subset_univ _, isHomogeneousSet_iff.mpr ⟨⟨⟨1, by decide⟩, Or.inl rfl⟩, ?_⟩,
      ?_, Or.inr ⟨Set.subset_univ _, fun hall ↦ ?_⟩⟩
    · rw [isModule_iff]
      intro ⟨x, _⟩ hx ⟨u, _⟩ ⟨w, _⟩ hu hw
      change ¬(x = 1 ∨ x = 3) at hx
      change u = 1 ∨ u = 3 at hu
      change w = 1 ∨ w = 3 at hw
      change (cycleGraph 4).Adj x u ↔ (cycleGraph 4).Adj x w
      revert hx hu hw
      fin_cases x <;> fin_cases u <;> fin_cases w <;> decide
    · rw [isSubsetDominatingSet_univ_iff, isDominatingSet_iff]
      intro ⟨u, _⟩ hu
      change ¬(u = 1 ∨ u = 3) at hu
      refine ⟨⟨1, by decide⟩, Or.inl rfl, ?_⟩
      change (cycleGraph 4).Adj u 1
      revert hu
      fin_cases u <;> decide
    · have h0 : (⟨0, by decide⟩ : {u : Fin 4 | (0 : Fin 4) ≤ u}) ∈ D₀ := hall (Set.mem_univ _)
      change (0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3 at h0
      revert h0; decide
  · let w₂ : {u : Fin 4 | (1 : Fin 4) ≤ u} := ⟨2, by decide⟩
    refine isHExtremal_iff.mpr ⟨{w₂}, isHomogeneousN2DomSet_iff.mpr ?_⟩
    have hN2 : secondClosedNeighborSet ((cycleGraph 4).induce {u : Fin 4 | (1 : Fin 4) ≤ u})
        ⟨1, by decide⟩ = Set.univ := by
      ext ⟨u, hu⟩
      simp only [Set.mem_univ, iff_true, mem_secondClosedNeighborSet_iff]
      revert hu
      fin_cases u
      · intro hu; exact absurd hu (by decide)
      · intro _; exact Or.inl rfl
      · intro _; exact Or.inr (Or.inl (by change (cycleGraph 4).Adj 2 1; decide))
      · intro _; exact Or.inr (Or.inr ⟨w₂, by change (cycleGraph 4).Adj 3 2; decide,
          by change (cycleGraph 4).Adj 2 1; decide⟩)
    rw [hN2]
    refine ⟨Set.subset_univ _, isHomogeneousSet_singleton _ w₂, ?_,
      Or.inr ⟨Set.subset_univ _, fun hall ↦ ?_⟩⟩
    · rw [isSubsetDominatingSet_univ_iff, isDominatingSet_iff]
      intro ⟨u, hu⟩ hne
      refine ⟨w₂, Set.mem_singleton w₂, ?_⟩
      change (cycleGraph 4).Adj u 2
      have hu2 : u ≠ 2 := fun h ↦ hne (Set.mem_singleton_iff.mpr (Subtype.ext h))
      revert hu hu2
      fin_cases u <;> decide
    · have h1 : (⟨1, by decide⟩ : {u : Fin 4 | (1 : Fin 4) ≤ u}) ∈ ({w₂} : Set _) :=
        hall (Set.mem_univ _)
      simp [w₂] at h1
  · let w₂ : {u : Fin 4 | (2 : Fin 4) ≤ u} := ⟨2, by decide⟩
    refine isHExtremal_iff.mpr ⟨{w₂}, isHomogeneousN2DomSet_iff.mpr ?_⟩
    have hN2 : secondClosedNeighborSet ((cycleGraph 4).induce {u : Fin 4 | (2 : Fin 4) ≤ u})
        ⟨2, by decide⟩ = Set.univ := by
      ext ⟨u, hu⟩
      simp only [Set.mem_univ, iff_true, mem_secondClosedNeighborSet_iff]
      revert hu
      fin_cases u
      · intro hu; exact absurd hu (by decide)
      · intro hu; exact absurd hu (by decide)
      · intro _; exact Or.inl rfl
      · intro _; exact Or.inr (Or.inl (by change (cycleGraph 4).Adj 3 2; decide))
    rw [hN2]
    refine ⟨Set.subset_univ _, isHomogeneousSet_singleton _ w₂, ?_,
      Or.inr ⟨Set.subset_univ _, fun hall ↦ ?_⟩⟩
    · rw [isSubsetDominatingSet_univ_iff, isDominatingSet_iff]
      intro ⟨u, hu⟩ hne
      refine ⟨w₂, Set.mem_singleton w₂, ?_⟩
      change (cycleGraph 4).Adj u 2
      have hu2 : u ≠ 2 := fun h ↦ hne (Set.mem_singleton_iff.mpr (Subtype.ext h))
      revert hu hu2
      fin_cases u <;> decide
    · have h3 : (⟨3, by decide⟩ : {u : Fin 4 | (2 : Fin 4) ≤ u}) ∈ ({w₂} : Set _) :=
        hall (Set.mem_univ _)
      simp [w₂] at h3
  · let w₃ : {u : Fin 4 | (3 : Fin 4) ≤ u} := ⟨3, by decide⟩
    refine isHExtremal_iff.mpr ⟨{w₃}, isHomogeneousN2DomSet_iff.mpr ?_⟩
    have hsub : secondClosedNeighborSet ((cycleGraph 4).induce {u : Fin 4 | (3 : Fin 4) ≤ u})
        ⟨3, by decide⟩ ⊆ {w₃} := by
      rintro ⟨u, hu⟩ -
      change (⟨u, hu⟩ : {u : Fin 4 | (3 : Fin 4) ≤ u}) = w₃
      apply Subtype.ext
      change u = 3
      revert hu
      fin_cases u <;> decide
    exact ⟨Set.singleton_subset_iff.mpr (self_mem_secondClosedNeighborSet _ _),
      isHomogeneousSet_singleton _ w₃,
      ((cycleGraph 4).induce _).isSubsetDominatingSet_self _ |>.anti_left hsub,
      Or.inl hsub⟩

/-- The `4`-cycle `cycleGraph 4` is homogeneously orderable. -/
theorem isHomogeneouslyOrderable_cycleGraph_four : IsHomogeneouslyOrderable (cycleGraph 4) := by
  let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
    finCongr (by decide : Fintype.card (Fin 4) = 4)
  rw [isHomogeneouslyOrderable_iff]
  refine ⟨σ, fun k ↦ ?_⟩
  let iso_k := induceCongrIso (cycleGraph 4) (S := {u : Fin 4 | σ k ≤ u})
    (T := {u : Fin 4 | k ≤ σ.symm u}) fun _ ↦ Iff.rfl
  exact (isHExtremal_iso_iff iso_k ⟨σ k, le_refl (σ k)⟩).mp
    (isHExtremal_induce_cycleGraph_four (σ k))

/-- Sharpness of the constant `2` for homogeneously orderable graphs: `cycleGraph 4` is
homogeneously orderable and satisfies `γ(C_4) = 2 = 2 ρ(C_4)`. -/
theorem dominationNumber_eq_two_mul_packingNumber_cycleGraph_four :
    IsHomogeneouslyOrderable (cycleGraph 4) ∧
      (cycleGraph 4).dominationNumber = 2 * (cycleGraph 4).packingNumber := by
  refine ⟨isHomogeneouslyOrderable_cycleGraph_four, ?_⟩
  rw [dominationNumber_cycleGraph_four, packingNumber_cycleGraph_four]

end CycleFourSharpness

end Papers.arxiv_2602_18402
