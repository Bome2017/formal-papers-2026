module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11410.TreeMachinery

/-!
# Bipartite Peeling, Approximate Extremal Partitions, and Center-Embedding Helpers

Reusable structural helpers for Lemma `\label{commonlem}` (`Section 3.1`) of Shagnik Das,
Bruce Reed, and Jozef Skokan, *On Balance, To What Degree is Burr's Conjecture True?*
(`arXiv:2606.11410`).

## Main declarations

- `IsApproxExtremalPartition` (`_def`, `_iff`, `symm`, `isApproxExtremalPartition_of`):
  partition `(C, D)` of `Fin n` where `Gᶜ[C, D]`, `G[C]`, and `G[D]` have minimum degree at
  least `n / 2 - 2 * t₁` and `G[C, D]` has maximum degree at most `t₁`.
- `exists_bipartite_core_of_sum_gt`: bipartite `k`-core extraction with edge-loss
  bound and outside-degree bound `< k`.
- `exists_bipartite_maxDeg_lt_after_delete`,
  `exists_bipartite_maxDeg_lt_right_filter`: bipartite vertex-deletion lemmas for
  bounding maximum cross-degree below `K` when total cross-edges are below `K ^ 2`.
- `exists_copy_of_center_bipartite_split`,
  `exists_copy_of_center_clique_split`: center-based tree-embedding lemmas into dense
  bipartite and dense two-clique subgraphs using Hall's theorem (`exists_extend_tree_copy_of_hall`)
  and greedy subtree extension (`exists_extend_forest_copy_greedy`).

## Source correspondence

- `RamseyUnbalancedTrees.tex`:
  - Lemma `\label{commonlem}` (`line 318`): `IsApproxExtremalPartition`.
  - Section 3.1 (`lines 339–363`, `408–417`): bipartite deletion helpers and center-splitting
    embeddings.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410

open SimpleGraph

/-! ### 1. Approximate Extremal Partitions -/

section ApproxExtremal

/-- A bipartition `(C, D)` of `Fin n` is an **approximate extremal partition** for `G` at
parameter `t₁` if `Gᶜ[C, D]`, `G[C]`, and `G[D]` all have minimum degree at least `n / 2 - 2 * t₁`
while `G[C, D]` has maximum degree at most `t₁`. -/
def IsApproxExtremalPartition {n : ℕ} (G : SimpleGraph (Fin n)) (t₁ : ℕ)
    (C D : Finset (Fin n)) : Prop :=
  Disjoint C D ∧ C ∪ D = Finset.univ ∧
    (∀ [DecidableRel G.Adj],
      (∀ v ∈ C,
        (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((Gᶜ.neighborFinset v ∩ D).card : ℝ) ∧
        (G.neighborFinset v ∩ D).card ≤ t₁ ∧
        (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((G.neighborFinset v ∩ C).card : ℝ)) ∧
      (∀ v ∈ D,
        (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((Gᶜ.neighborFinset v ∩ C).card : ℝ) ∧
        (G.neighborFinset v ∩ C).card ≤ t₁ ∧
        (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((G.neighborFinset v ∩ D).card : ℝ)))

/-- Definitional expansion of `IsApproxExtremalPartition`. -/
theorem isApproxExtremalPartition_def {n : ℕ} (G : SimpleGraph (Fin n)) (t₁ : ℕ)
    (C D : Finset (Fin n)) :
    IsApproxExtremalPartition G t₁ C D =
      (Disjoint C D ∧ C ∪ D = Finset.univ ∧
        (∀ [DecidableRel G.Adj],
          (∀ v ∈ C,
            (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((Gᶜ.neighborFinset v ∩ D).card : ℝ) ∧
            (G.neighborFinset v ∩ D).card ≤ t₁ ∧
            (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((G.neighborFinset v ∩ C).card : ℝ)) ∧
          (∀ v ∈ D,
            (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((Gᶜ.neighborFinset v ∩ C).card : ℝ) ∧
            (G.neighborFinset v ∩ C).card ≤ t₁ ∧
            (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((G.neighborFinset v ∩ D).card : ℝ)))) := rfl

/-- Characterization of `IsApproxExtremalPartition`. -/
@[simp, grind =] theorem isApproxExtremalPartition_iff {n : ℕ} {G : SimpleGraph (Fin n)} {t₁ : ℕ}
    {C D : Finset (Fin n)} :
    IsApproxExtremalPartition G t₁ C D ↔
      Disjoint C D ∧ C ∪ D = Finset.univ ∧
        (∀ [DecidableRel G.Adj],
          (∀ v ∈ C,
            (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((Gᶜ.neighborFinset v ∩ D).card : ℝ) ∧
            (G.neighborFinset v ∩ D).card ≤ t₁ ∧
            (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((G.neighborFinset v ∩ C).card : ℝ)) ∧
          (∀ v ∈ D,
            (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((Gᶜ.neighborFinset v ∩ C).card : ℝ) ∧
            (G.neighborFinset v ∩ C).card ≤ t₁ ∧
            (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((G.neighborFinset v ∩ D).card : ℝ))) := Iff.rfl

/-- Symmetry of `IsApproxExtremalPartition` under swapping `C` and `D`. -/
theorem IsApproxExtremalPartition.symm {n : ℕ} {G : SimpleGraph (Fin n)} {t₁ : ℕ}
    {C D : Finset (Fin n)} (h : IsApproxExtremalPartition G t₁ C D) :
    IsApproxExtremalPartition G t₁ D C :=
  ⟨h.1.symm, Finset.union_comm C D ▸ h.2.1, fun {_} ↦ ⟨(h.2.2).2, (h.2.2).1⟩⟩

/-- Convenience constructor for `IsApproxExtremalPartition` fixing a single `[DecidableRel]`. -/
theorem isApproxExtremalPartition_of {n : ℕ} (G : SimpleGraph (Fin n)) [hDec₀ : DecidableRel G.Adj]
    {t₁ : ℕ} {C D : Finset (Fin n)} (hdisj : Disjoint C D) (hcov : C ∪ D = Finset.univ)
    (hC : ∀ v ∈ C,
      (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((Gᶜ.neighborFinset v ∩ D).card : ℝ) ∧
      (G.neighborFinset v ∩ D).card ≤ t₁ ∧
      (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((G.neighborFinset v ∩ C).card : ℝ))
    (hD : ∀ v ∈ D,
      (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((Gᶜ.neighborFinset v ∩ C).card : ℝ) ∧
      (G.neighborFinset v ∩ C).card ≤ t₁ ∧
      (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ ((G.neighborFinset v ∩ D).card : ℝ)) :
    IsApproxExtremalPartition G t₁ C D :=
  ⟨hdisj, hcov, fun {hDec} ↦ by
    obtain rfl : hDec = hDec₀ := Subsingleton.elim _ _
    exact ⟨hC, hD⟩⟩

end ApproxExtremal

/-! ### 2. Bipartite Core Extraction and Deletion Lemmas -/

section BipartitePeeling

private lemma sum_neighborFinset_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X Y : Finset V) :
    ∑ x ∈ X, (H.neighborFinset x ∩ Y).card = ∑ y ∈ Y, (H.neighborFinset y ∩ X).card := by
  classical
  have hL : ∑ x ∈ X, (H.neighborFinset x ∩ Y).card =
      ∑ x ∈ X, ∑ y ∈ Y, if H.Adj x y then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [mem_neighborFinset]
  have hR : ∑ y ∈ Y, (H.neighborFinset y ∩ X).card =
      ∑ y ∈ Y, ∑ x ∈ X, if H.Adj x y then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [mem_neighborFinset, H.adj_comm]
  rw [hL, hR, Finset.sum_comm]

private lemma sum_neighborFinset_inter_erase_left {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X Y : Finset V) {x : V} (hx : x ∈ X) :
    ∑ a ∈ X, (H.neighborFinset a ∩ Y).card =
      ∑ a ∈ X.erase x, (H.neighborFinset a ∩ Y).card + (H.neighborFinset x ∩ Y).card := by
  rw [add_comm, ← Finset.add_sum_erase X (fun a ↦ (H.neighborFinset a ∩ Y).card) hx]

private lemma sum_neighborFinset_inter_erase_right {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X Y : Finset V) {y : V} (hy : y ∈ Y) :
    ∑ a ∈ X, (H.neighborFinset a ∩ Y).card =
      ∑ a ∈ X, (H.neighborFinset a ∩ Y.erase y).card + (H.neighborFinset y ∩ X).card := by
  rw [sum_neighborFinset_inter_comm H X Y,
    sum_neighborFinset_inter_erase_left H Y X hy,
    sum_neighborFinset_inter_comm H (Y.erase y) X]

private lemma exists_bipartite_core_aux {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, ∀ X Y : Finset V, X.card + Y.card = m →
      (k - 1) * (X.card + Y.card) < ∑ x ∈ X, (H.neighborFinset x ∩ Y).card →
      ∃ X₁ ⊆ X, ∃ Y₁ ⊆ Y, X₁.Nonempty ∧ Y₁.Nonempty ∧
        (∀ x ∈ X₁, k ≤ (H.neighborFinset x ∩ Y₁).card) ∧
        (∀ y ∈ Y₁, k ≤ (H.neighborFinset y ∩ X₁).card) ∧
        (∑ x ∈ X, (H.neighborFinset x ∩ Y).card) -
            (k - 1) * ((X.card - X₁.card) + (Y.card - Y₁.card)) ≤
          ∑ x ∈ X₁, (H.neighborFinset x ∩ Y₁).card := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro X Y hm hsum
    by_cases hX : ∀ x ∈ X, k ≤ (H.neighborFinset x ∩ Y).card
    · by_cases hY : ∀ y ∈ Y, k ≤ (H.neighborFinset y ∩ X).card
      · have hXne : X.Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hsum
        have hYne : Y.Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hsum
        exact ⟨X, Finset.Subset.rfl, Y, Finset.Subset.rfl, hXne, hYne, hX, hY, by simp⟩
      · push Not at hY; obtain ⟨y, hyY, hy_lt⟩ := hY
        let Y' := Y.erase y
        have hY'card : Y'.card + 1 = Y.card := Finset.card_erase_add_one hyY
        have hsum_eq := sum_neighborFinset_inter_erase_right H X Y hyY
        change ∑ a ∈ X, (H.neighborFinset a ∩ Y).card =
          ∑ a ∈ X, (H.neighborFinset a ∩ Y').card + (H.neighborFinset y ∩ X).card at hsum_eq
        have hlt' : (k - 1) * (X.card + Y'.card) < ∑ x ∈ X, (H.neighborFinset x ∩ Y').card := by
          have : X.card + Y.card = X.card + Y'.card + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one] at hsum; omega
        obtain ⟨X₁, hX₁, Y₁, hY₁, hXne, hYne, hXdeg, hYdeg, hloss⟩ :=
          ih (X.card + Y'.card) (by omega) X Y' rfl hlt'
        have hX₁_le : X₁.card ≤ X.card := Finset.card_le_card hX₁
        have hY₁_le : Y₁.card ≤ Y'.card := Finset.card_le_card hY₁
        refine ⟨X₁, hX₁, Y₁, hY₁.trans (Finset.erase_subset y Y), hXne, hYne, hXdeg, hYdeg, ?_⟩
        have hmul_eq : (k - 1) * ((X.card - X₁.card) + (Y.card - Y₁.card)) =
            (k - 1) * ((X.card - X₁.card) + (Y'.card - Y₁.card)) + (k - 1) := by
          have : (X.card - X₁.card) + (Y.card - Y₁.card) =
              (X.card - X₁.card) + (Y'.card - Y₁.card) + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one]
        rw [hmul_eq]; omega
    · push Not at hX; obtain ⟨x, hxX, hx_lt⟩ := hX
      let X' := X.erase x
      have hX'card : X'.card + 1 = X.card := Finset.card_erase_add_one hxX
      have hsum_eq := sum_neighborFinset_inter_erase_left H X Y hxX
      change ∑ a ∈ X, (H.neighborFinset a ∩ Y).card =
        ∑ a ∈ X', (H.neighborFinset a ∩ Y).card + (H.neighborFinset x ∩ Y).card at hsum_eq
      have hlt' : (k - 1) * (X'.card + Y.card) < ∑ a ∈ X', (H.neighborFinset a ∩ Y).card := by
        have : X.card + Y.card = X'.card + Y.card + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one] at hsum; omega
      obtain ⟨X₁, hX₁, Y₁, hY₁, hXne, hYne, hXdeg, hYdeg, hloss⟩ :=
        ih (X'.card + Y.card) (by omega) X' Y rfl hlt'
      have hX₁_le : X₁.card ≤ X'.card := Finset.card_le_card hX₁
      have hY₁_le : Y₁.card ≤ Y.card := Finset.card_le_card hY₁
      refine ⟨X₁, hX₁.trans (Finset.erase_subset x X), Y₁, hY₁, hXne, hYne, hXdeg, hYdeg, ?_⟩
      have hmul_eq : (k - 1) * ((X.card - X₁.card) + (Y.card - Y₁.card)) =
          (k - 1) * ((X'.card - X₁.card) + (Y.card - Y₁.card)) + (k - 1) := by
        have : (X.card - X₁.card) + (Y.card - Y₁.card) =
            (X'.card - X₁.card) + (Y.card - Y₁.card) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      rw [hmul_eq]; omega

/-- **Bipartite `k`-core extraction**: if `(k - 1) * (X₀.card + Y₀.card)` is strictly less than
the number of `H`-edges between `X₀` and `Y₀` (`1 ≤ k`), then `X₀, Y₀` contain nonempty subsets
`X₁ ⊆ X₀`, `Y₁ ⊆ Y₀` with minimum cross-degree at least `k` and at most
`(k - 1) * (X₀.card + Y₀.card)` deleted edges. -/
theorem exists_bipartite_core_of_sum_gt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X₀ Y₀ : Finset V} {k : ℕ} (hk : 1 ≤ k)
    (hsum : (k - 1) * (X₀.card + Y₀.card) < ∑ x ∈ X₀, (H.neighborFinset x ∩ Y₀).card) :
    ∃ X₁ ⊆ X₀, ∃ Y₁ ⊆ Y₀, X₁.Nonempty ∧ Y₁.Nonempty ∧
      (∀ x ∈ X₁, k ≤ (H.neighborFinset x ∩ Y₁).card) ∧
      (∀ y ∈ Y₁, k ≤ (H.neighborFinset y ∩ X₁).card) ∧
      (∑ x ∈ X₀, (H.neighborFinset x ∩ Y₀).card) - (k - 1) * (X₀.card + Y₀.card) ≤
        ∑ x ∈ X₁, (H.neighborFinset x ∩ Y₁).card := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hXne, hYne, hXdeg, hYdeg, hloss⟩ :=
    exists_bipartite_core_aux H k hk (X₀.card + Y₀.card) X₀ Y₀ rfl hsum
  refine ⟨X₁, hX₁, Y₁, hY₁, hXne, hYne, hXdeg, hYdeg, ?_⟩
  have h1 : (X₀.card - X₁.card) + (Y₀.card - Y₁.card) ≤ X₀.card + Y₀.card := by omega
  exact le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left (k - 1) h1) _) hloss

private lemma exists_bipartite_maxDeg_lt_aux {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {K : ℝ} (hK : 0 < K) :
    ∀ m : ℕ, ∀ X Y : Finset V, X.card + Y.card = m →
      ∀ r : ℕ, (∑ x ∈ X, ((H.neighborFinset x ∩ Y).card : ℝ)) + (r : ℝ) * K < K ^ 2 →
      ∃ C' ⊆ X, ∃ D' ⊆ Y,
        ((X.card - C'.card : ℕ) + (Y.card - D'.card : ℕ) : ℝ) < K - (r : ℝ) ∧
        (∀ x ∈ C', ((H.neighborFinset x ∩ D').card : ℝ) < K) ∧
        (∀ y ∈ D', ((H.neighborFinset y ∩ C').card : ℝ) < K) := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro X Y hm r hsum
    by_cases hX : ∀ x ∈ X, ((H.neighborFinset x ∩ Y).card : ℝ) < K
    · by_cases hY : ∀ y ∈ Y, ((H.neighborFinset y ∩ X).card : ℝ) < K
      · refine ⟨X, Finset.Subset.rfl, Y, Finset.Subset.rfl, ?_, hX, hY⟩
        simp only [Nat.sub_self, add_zero, Nat.cast_zero]
        have hrK : (r : ℝ) * K < K ^ 2 := by
          have hnn : (0 : ℝ) ≤ ∑ x ∈ X, ((H.neighborFinset x ∩ Y).card : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          linarith
        have hr_lt : (r : ℝ) < K := (mul_lt_mul_iff_left₀ hK).mp (by linarith [sq K])
        linarith
      · push Not at hY; obtain ⟨y, hyY, hy_ge⟩ := hY
        let Y' := Y.erase y
        have hY'card : Y'.card + 1 = Y.card := Finset.card_erase_add_one hyY
        have hsum_eq := sum_neighborFinset_inter_erase_right H X Y hyY
        have hsum_real : ∑ a ∈ X, ((H.neighborFinset a ∩ Y).card : ℝ) =
            ∑ a ∈ X, ((H.neighborFinset a ∩ Y').card : ℝ) +
              ((H.neighborFinset y ∩ X).card : ℝ) := by exact_mod_cast hsum_eq
        have hsum' : (∑ a ∈ X, ((H.neighborFinset a ∩ Y').card : ℝ)) +
            ((r + 1 : ℕ) : ℝ) * K < K ^ 2 := by push_cast; linarith
        obtain ⟨C', hC', D', hD', hdel, hCdeg, hDdeg⟩ :=
          ih (X.card + Y'.card) (by omega) X Y' rfl (r + 1) hsum'
        have hC'_le : C'.card ≤ X.card := Finset.card_le_card hC'
        have hD'_le : D'.card ≤ Y'.card := Finset.card_le_card hD'
        refine ⟨C', hC', D', hD'.trans (Finset.erase_subset y Y), ?_, hCdeg, hDdeg⟩
        have hnat : (X.card - C'.card) + (Y.card - D'.card) =
            (X.card - C'.card) + (Y'.card - D'.card) + 1 := by omega
        have hreal : ((X.card - C'.card : ℕ) + (Y.card - D'.card : ℕ) : ℝ) =
            ((X.card - C'.card : ℕ) + (Y'.card - D'.card : ℕ) : ℝ) + 1 := by
          exact_mod_cast hnat
        push_cast at hdel ⊢; linarith
    · push Not at hX; obtain ⟨x, hxX, hx_ge⟩ := hX
      let X' := X.erase x
      have hX'card : X'.card + 1 = X.card := Finset.card_erase_add_one hxX
      have hsum_eq := sum_neighborFinset_inter_erase_left H X Y hxX
      have hsum_real : ∑ a ∈ X, ((H.neighborFinset a ∩ Y).card : ℝ) =
          ∑ a ∈ X', ((H.neighborFinset a ∩ Y).card : ℝ) +
            ((H.neighborFinset x ∩ Y).card : ℝ) := by exact_mod_cast hsum_eq
      have hsum' : (∑ a ∈ X', ((H.neighborFinset a ∩ Y).card : ℝ)) +
          ((r + 1 : ℕ) : ℝ) * K < K ^ 2 := by push_cast; linarith
      obtain ⟨C', hC', D', hD', hdel, hCdeg, hDdeg⟩ :=
        ih (X'.card + Y.card) (by omega) X' Y rfl (r + 1) hsum'
      have hC'_le : C'.card ≤ X'.card := Finset.card_le_card hC'
      have hD'_le : D'.card ≤ Y.card := Finset.card_le_card hD'
      refine ⟨C', hC'.trans (Finset.erase_subset x X), D', hD', ?_, hCdeg, hDdeg⟩
      have hnat : (X.card - C'.card) + (Y.card - D'.card) =
          (X'.card - C'.card) + (Y.card - D'.card) + 1 := by omega
      have hreal : ((X.card - C'.card : ℕ) + (Y.card - D'.card : ℕ) : ℝ) =
          ((X'.card - C'.card : ℕ) + (Y.card - D'.card : ℕ) : ℝ) + 1 := by
        exact_mod_cast hnat
      push_cast at hdel ⊢; linarith

/-- **Bipartite edge-count vertex deletion**: if `H[X₀, Y₀]` has strictly fewer than `K ^ 2`
edges (`0 < K`), deleting at most `K` vertices leaves `C' ⊆ X₀`, `D' ⊆ Y₀` with maximum
cross-degree `< K`. -/
theorem exists_bipartite_maxDeg_lt_after_delete {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X₀ Y₀ : Finset V} {K : ℝ} (hK : 0 < K)
    (hsum : ∑ x ∈ X₀, ((H.neighborFinset x ∩ Y₀).card : ℝ) < K ^ 2) :
    ∃ C' ⊆ X₀, ∃ D' ⊆ Y₀,
      ((X₀.card - C'.card : ℕ) : ℝ) + ((Y₀.card - D'.card : ℕ) : ℝ) < K ∧
      (∀ x ∈ C', ((H.neighborFinset x ∩ D').card : ℝ) < K) ∧
      (∀ y ∈ D', ((H.neighborFinset y ∩ C').card : ℝ) < K) := by
  obtain ⟨C', hC', D', hD', hdel, hCdeg, hDdeg⟩ :=
    exists_bipartite_maxDeg_lt_aux H hK (X₀.card + Y₀.card) X₀ Y₀ rfl 0 (by simpa using hsum)
  exact ⟨C', hC', D', hD', by simpa using hdel, hCdeg, hDdeg⟩

/-- **One-sided bipartite deletion**: if `H[A, B]` has strictly fewer than `K ^ 2` edges (`0 < K`),
filtering `B` to vertices of cross-degree `< K` deletes strictly fewer than `K` vertices of `B`. -/
theorem exists_bipartite_maxDeg_lt_right_filter {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {A B : Finset V} {K : ℝ} (hK : 0 < K)
    (hsum : ∑ a ∈ A, ((H.neighborFinset a ∩ B).card : ℝ) < K ^ 2) :
    ∃ B' ⊆ B,
      ((B.card - B'.card : ℕ) : ℝ) < K ∧
      (∀ b ∈ B', ((H.neighborFinset b ∩ A).card : ℝ) < K) := by
  let B' := B.filter fun b ↦ ((H.neighborFinset b ∩ A).card : ℝ) < K
  let Bad := B.filter fun b ↦ K ≤ ((H.neighborFinset b ∩ A).card : ℝ)
  have hpart : B'.card + Bad.card = B.card := by
    simpa [B', Bad, not_lt] using Finset.card_filter_add_card_filter_not
      (s := B) (p := fun b ↦ ((H.neighborFinset b ∩ A).card : ℝ) < K)
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ B
  have hBad_sum : (Bad.card : ℝ) * K ≤ ∑ b ∈ B, ((H.neighborFinset b ∩ A).card : ℝ) := by
    calc (Bad.card : ℝ) * K
        = ∑ _b ∈ Bad, K := by simp
      _ ≤ ∑ b ∈ Bad, ((H.neighborFinset b ∩ A).card : ℝ) :=
          Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2
      _ ≤ ∑ b ∈ B, ((H.neighborFinset b ∩ A).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B)
            fun _ _ _ ↦ Nat.cast_nonneg _
  have hcomm : ∑ b ∈ B, ((H.neighborFinset b ∩ A).card : ℝ) =
      ∑ a ∈ A, ((H.neighborFinset a ∩ B).card : ℝ) := by
    exact_mod_cast sum_neighborFinset_inter_comm H B A
  have hBad_lt : (Bad.card : ℝ) < K := by
    have hmul : (Bad.card : ℝ) * K < K * K := by rw [← sq K]; linarith
    exact (mul_lt_mul_iff_left₀ hK).mp hmul
  refine ⟨B', hB'_sub, ?_, fun b hb ↦ (Finset.mem_filter.mp hb).2⟩
  rw [show B.card - B'.card = Bad.card by omega]
  exact hBad_lt

end BipartitePeeling

/-! ### 3. Center-Splitting Embedding Helpers (`Section 3.1`) -/

section CenterEmbeddings

private lemma exists_balanced_subset_of_parts {V : Type*} [DecidableEq V]
    {N C D : Finset V} {t₁ t₂ : ℕ} (hdisj : Disjoint C D) (ht₁ : 1 ≤ t₁) (ht₁₂ : 2 * t₁ ≤ t₂)
    (hN : t₂ ≤ N.card) (hC : t₁ ≤ (N ∩ C).card) (hD : t₁ ≤ (N ∩ D).card)
    (hCD : (N ∩ C).card ≤ (N ∩ D).card) :
    ∃ M ⊆ N, M.card = t₂ ∧ (M ∩ C).card ≤ t₂ / 2 ∧ t₁ ≤ (M ∩ D).card := by
  obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq hC
  let k₂ := min (N ∩ D).card (t₂ - t₁)
  have hk₂_le : k₂ ≤ (N ∩ D).card := min_le_left _ _
  obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq hk₂_le
  have hdisj₁₂ : Disjoint A₁ A₂ := Disjoint.mono
    (hA₁sub.trans Finset.inter_subset_right) (hA₂sub.trans Finset.inter_subset_right) hdisj
  have hA₁₂_sub : A₁ ∪ A₂ ⊆ N := Finset.union_subset
    (hA₁sub.trans Finset.inter_subset_left) (hA₂sub.trans Finset.inter_subset_left)
  have hA₁₂_card : (A₁ ∪ A₂).card = t₁ + k₂ := by
    rw [Finset.card_union_of_disjoint hdisj₁₂, hA₁card, hA₂card]
  have hrem_le : t₂ - (t₁ + k₂) ≤ (N \ (A₁ ∪ A₂)).card := by
    rw [Finset.card_sdiff_of_subset hA₁₂_sub, hA₁₂_card]; omega
  obtain ⟨A₃, hA₃sub, hA₃card⟩ := Finset.exists_subset_card_eq hrem_le
  have hdisj₃ : Disjoint (A₁ ∪ A₂) A₃ :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ (Finset.mem_sdiff.mp (hA₃sub hz2)).2 hz1
  let M := (A₁ ∪ A₂) ∪ A₃
  have hMsub : M ⊆ N := Finset.union_subset hA₁₂_sub (hA₃sub.trans Finset.sdiff_subset)
  have hMcard : M.card = t₂ := by
    rw [Finset.card_union_of_disjoint hdisj₃, hA₁₂_card, hA₃card]; omega
  have hMD : t₁ ≤ (M ∩ D).card := by
    have hA₂_sub_MD : A₂ ⊆ M ∩ D := Finset.subset_inter
      (Finset.subset_union_left.trans' Finset.subset_union_right)
      (hA₂sub.trans Finset.inter_subset_right)
    exact (by rw [hA₂card]; exact le_min hD (by omega) : t₁ ≤ A₂.card).trans
      (Finset.card_le_card hA₂_sub_MD)
  have hMC : (M ∩ C).card ≤ t₂ / 2 := by
    by_cases hD_lt : (N ∩ D).card ≤ t₂ / 2
    · exact (Finset.card_le_card (Finset.inter_subset_inter hMsub Finset.Subset.rfl)).trans
        (hCD.trans hD_lt)
    · push Not at hD_lt
      have hk₂_ge : t₂ - t₂ / 2 ≤ k₂ := by
        rw [Nat.le_min]; exact ⟨by omega, by omega⟩
      have hA₂_sub_M_sdiff_C : A₂ ⊆ M \ C := fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hx),
          Finset.disjoint_right.mp hdisj (hA₂sub.trans Finset.inter_subset_right hx)⟩
      have hsplit := Finset.card_sdiff_add_card_inter M C
      have hcard_sdiff : A₂.card ≤ (M \ C).card := Finset.card_le_card hA₂_sub_M_sdiff_C
      omega
  exact ⟨M, hMsub, hMcard, hMC, hMD⟩

private lemma exists_balanced_subset_of_parts_near_half {V : Type*} [DecidableEq V]
    {N C D : Finset V} {t₁ t₂ : ℕ} (hdisj : Disjoint C D) (ht₁ : 1 ≤ t₁) (ht₁₂ : 2 * t₁ ≤ t₂)
    (hN : t₂ - 1 ≤ N.card) (hC : t₁ ≤ (N ∩ C).card) (hD : t₁ ≤ (N ∩ D).card)
    (hCD : (N ∩ C).card ≤ (N ∩ D).card) :
    ∃ M ⊆ N, min t₂ N.card ≤ M.card ∧
      t₁ ≤ (M ∩ C).card ∧ (M ∩ C).card ≤ t₂ / 2 ∧ t₁ ≤ (M ∩ D).card := by
  have hdisj_N : Disjoint (N ∩ C) (N ∩ D) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hN_two_t₁ : 2 * t₁ ≤ N.card := by
    have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left : (N ∩ C) ∪ (N ∩ D) ⊆ N)
    rw [Finset.card_union_of_disjoint hdisj_N] at hle
    omega
  let m := min t₂ N.card
  have hm_ge : t₂ - 1 ≤ m := le_min (by omega) hN
  have hm_le_t₂ : m ≤ t₂ := min_le_left _ _
  have hm_le_N : m ≤ N.card := min_le_right _ _
  have hm_ge_two_t₁ : 2 * t₁ ≤ m := le_min ht₁₂ hN_two_t₁
  obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq hC
  let k₂ := min (N ∩ D).card (m - t₁)
  have hk₂_le : k₂ ≤ (N ∩ D).card := min_le_left _ _
  obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq hk₂_le
  have hdisj₁₂ : Disjoint A₁ A₂ := Disjoint.mono
    (hA₁sub.trans Finset.inter_subset_right) (hA₂sub.trans Finset.inter_subset_right) hdisj
  have hA₁₂_sub : A₁ ∪ A₂ ⊆ N := Finset.union_subset
    (hA₁sub.trans Finset.inter_subset_left) (hA₂sub.trans Finset.inter_subset_left)
  have hA₁₂_card : (A₁ ∪ A₂).card = t₁ + k₂ := by
    rw [Finset.card_union_of_disjoint hdisj₁₂, hA₁card, hA₂card]
  have hrem_le : m - (t₁ + k₂) ≤ (N \ (A₁ ∪ A₂)).card := by
    rw [Finset.card_sdiff_of_subset hA₁₂_sub, hA₁₂_card]; omega
  obtain ⟨A₃, hA₃sub, hA₃card⟩ := Finset.exists_subset_card_eq hrem_le
  have hdisj₃ : Disjoint (A₁ ∪ A₂) A₃ :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ (Finset.mem_sdiff.mp (hA₃sub hz2)).2 hz1
  let M := (A₁ ∪ A₂) ∪ A₃
  have hMsub : M ⊆ N := Finset.union_subset hA₁₂_sub (hA₃sub.trans Finset.sdiff_subset)
  have hMcard : M.card = m := by
    rw [Finset.card_union_of_disjoint hdisj₃, hA₁₂_card, hA₃card]; omega
  have hMC_ge : t₁ ≤ (M ∩ C).card := by
    have hA₁_sub_MC : A₁ ⊆ M ∩ C := Finset.subset_inter
      (Finset.subset_union_left.trans' Finset.subset_union_left)
      (hA₁sub.trans Finset.inter_subset_right)
    exact hA₁card ▸ Finset.card_le_card hA₁_sub_MC
  have hMD : t₁ ≤ (M ∩ D).card := by
    have hA₂_sub_MD : A₂ ⊆ M ∩ D := Finset.subset_inter
      (Finset.subset_union_left.trans' Finset.subset_union_right)
      (hA₂sub.trans Finset.inter_subset_right)
    exact (by rw [hA₂card]; exact le_min hD (by omega) : t₁ ≤ A₂.card).trans
      (Finset.card_le_card hA₂_sub_MD)
  have hMC : (M ∩ C).card ≤ t₂ / 2 := by
    by_cases hD_lt : (N ∩ D).card ≤ t₂ / 2
    · exact (Finset.card_le_card (Finset.inter_subset_inter hMsub Finset.Subset.rfl)).trans
        (hCD.trans hD_lt)
    · push Not at hD_lt
      have hk₂_ge : m - t₂ / 2 ≤ k₂ := by
        rw [Nat.le_min]; exact ⟨by omega, by omega⟩
      have hA₂_sub_M_sdiff_C : A₂ ⊆ M \ C := fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hx),
          Finset.disjoint_right.mp hdisj (hA₂sub.trans Finset.inter_subset_right hx)⟩
      have hsplit := Finset.card_sdiff_add_card_inter M C
      have hcard_sdiff : A₂.card ≤ (M \ C).card := Finset.card_le_card hA₂_sub_M_sdiff_C
      omega
  exact ⟨M, hMsub, hMcard.ge, hMC_ge, hMC, hMD⟩

private def singleton_copy {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    (c : W) (v : V) : ((T.induce ({c} : Set W)).Copy G) :=
  ⟨⟨fun _ ↦ v, fun {x y} hxy ↦ by
    have h1 : x = y := Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans
      (Set.mem_singleton_iff.mp y.2).symm)
    exact False.elim (T.loopless.irrefl x.1 (h1 ▸ hxy))⟩,
    fun x y _ ↦ Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans
      (Set.mem_singleton_iff.mp y.2).symm)⟩

private lemma target_overlap_lt_ncard {W V : Type*} [Finite W] {T : SimpleGraph W}
    {G : SimpleGraph V} {S₀ S₁ : Set W} (hsub : S₀ ⊆ S₁) (φ₀ : (T.induce S₀).Copy G)
    (target : W → Set V) {w : W} (hwS₁ : w ∈ S₁) (_hw₀ : w ∉ S₀)
    (hno : ∀ x : S₀, φ₀ x ∈ target w → False) :
    {x : S₀ | φ₀ x ∈ target w}.ncard +
      {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}.ncard < S₁.ncard := by
  have h1 : {x : S₀ | φ₀ x ∈ target w}.ncard = 0 := by
    have : {x : S₀ | φ₀ x ∈ target w} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hno
    rw [this, Set.ncard_empty]
  have hsub_S₁ : {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)} ⊆ S₁ \ {w} :=
    fun x hx ↦ ⟨hx.1.1.1, hx.1.2⟩
  have h2 := Set.ncard_le_ncard hsub_S₁ (Set.toFinite (S₁ \ {w}))
  have h3 := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hwS₁)
    (Set.toFinite S₁)
  rw [Set.ncard_singleton] at h3
  have _ := hsub
  omega

private def copyCast' {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {A B : Set W} (hAB : A = B) (φ : (T.induce A).Copy G) : (T.induce B).Copy G := by
  subst hAB; exact φ

private lemma copyCast'_apply {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {A B : Set W} (hAB : A = B) (φ : (T.induce A).Copy G) (x : B) :
    copyCast' hAB φ x = φ ⟨x.1, hAB ▸ x.2⟩ := by subst hAB; rfl

private lemma exists_extend_tree_copy_from_root_greedy {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V} (hT : T.IsTree)
    {c : W} {S₁ : Set W} (hcS₁ : c ∈ S₁) (hS₁ : (T.induce S₁).IsTree)
    (φ₀ : (T.induce ({c} : Set W)).Copy G) (target : W → Set V)
    (hdeg : ∀ w ∈ S₁ \ {c}, ∀ p ∈ S₁, T.Adj p w → (p ≠ c → ¬ T.Adj c w) →
      ∀ u : V, (∀ hp : p ∈ ({c} : Set W), u = φ₀ ⟨p, hp⟩) →
      (p ∉ ({c} : Set W) → u ∈ target p) →
        ({x : ({c} : Set W) | φ₀ x ∈ target w}.ncard +
          {x ∈ (S₁ \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard) <
          (G.neighborSet u ∩ target w).ncard) :
    ∃ ψ : (T.induce S₁).Copy G,
      (∀ x : ({c} : Set W), ψ ⟨x.1, Set.singleton_subset_iff.mpr hcS₁ x.2⟩ = φ₀ x) ∧
      (∀ w : S₁, w.1 ≠ c → ψ w ∈ target w.1) := by
  classical
  have hS₀_tree : (T.induce ({c} : Set W)).IsTree := by
    have : Unique ({c} : Set W) := ⟨⟨⟨c, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
    exact ⟨⟨fun x y ↦ Subsingleton.elim x y ▸ Reachable.refl x⟩, hT.isAcyclic.induce _⟩
  have hsub : ({c} : Set W) ⊆ S₁ := Set.singleton_subset_iff.mpr hcS₁
  obtain ⟨S, hS0_eq, hSm_eq, hSk_tree, hSk_step⟩ :=
    IsTree.exists_subtree_growth_chain hT hS₀_tree hS₁ hsub
  have hSk_sub : ∀ k ≤ S₁.ncard - ({c} : Set W).ncard, S k ⊆ S₁ := fun k hk ↦ by
    induction hn : S₁.ncard - ({c} : Set W).ncard - k generalizing k with
    | zero => rw [show k = S₁.ncard - ({c} : Set W).ncard by omega, hSm_eq]
    | succ d ih => exact (hSk_step k (by omega)).1.trans (ih (k + 1) (by omega) (by omega))
  have hS0_sub : ∀ k ≤ S₁.ncard - ({c} : Set W).ncard, ({c} : Set W) ⊆ S k := fun k hk ↦ by
    induction k with
    | zero => rw [hS0_eq]
    | succ k ih => exact (ih (by omega)).trans (hSk_step k (by omega)).1
  have hchain : ∀ k (hk : k ≤ S₁.ncard - ({c} : Set W).ncard),
      ∃ ψ : (T.induce (S k)).Copy G,
        (∀ x : ({c} : Set W), ψ ⟨x.1, hS0_sub k hk x.2⟩ = φ₀ x) ∧
        (∀ w : S k, w.1 ≠ c → ψ w ∈ target w.1) := by
    intro k; induction k with
    | zero =>
      exact fun _ ↦ ⟨copyCast' hS0_eq.symm φ₀, fun x ↦ by simp [copyCast'_apply],
        fun w hw ↦ False.elim (hw (Set.mem_singleton_iff.mp (hS0_eq ▸ w.2)))⟩
    | succ k ih =>
      intro hk; have hklt : k < S₁.ncard - ({c} : Set W).ncard := by omega
      obtain ⟨φ, hφ₀, hφt⟩ := ih hklt.le
      obtain ⟨_, w, hw_not, hSk1_eq, p, ⟨hpS, hpw⟩, hp_uniq⟩ := hSk_step k hklt
      have hwS₁ : w ∈ S₁ := hSk_sub (k + 1) hk (hSk1_eq ▸ Set.mem_insert w (S k))
      have hw_not₀ : w ∉ ({c} : Set W) := fun h ↦ hw_not (hS0_sub k hklt.le h)
      have hcSk : c ∈ S k := hS0_sub k hklt.le rfl
      have h_no_cw : p ≠ c → ¬ T.Adj c w := fun hpc hcw ↦ by
        let r := (hSk_tree k hklt.le).uniquePath ⟨c, hcSk⟩ ⟨p, hpS⟩
        let rT : T.Walk c p := r.map (Embedding.induce (G := T) (S k)).toHom
        have hrT : rT.IsPath := ((hSk_tree k hklt.le).uniquePath_isPath ⟨c, hcSk⟩ ⟨p, hpS⟩).map
          Subtype.val_injective
        let cT : T.Walk c p := .cons hcw (.cons hpw.symm .nil)
        have hcT : cT.IsPath := Walk.IsPath.mk' (by simp [cT, hcw.ne, hpc.symm, hpw.ne.symm])
        have heq : rT = cT := Subtype.mk.inj ((hT.isAcyclic.subsingleton_path c p).elim
          ⟨rT, hrT⟩ ⟨cT, hcT⟩)
        have hw_supp : w ∈ (r.map (Embedding.induce (G := T) (S k)).toHom).support := by
          change w ∈ rT.support; rw [heq]; simp [cT]
        rw [Walk.support_map, List.mem_map] at hw_supp
        obtain ⟨x, _, rfl⟩ := hw_supp
        exact hw_not x.2
      have hdeg_w := hdeg w ⟨hwS₁, hw_not₀⟩ p (hSk_sub k hklt.le hpS) hpw h_no_cw
        (φ ⟨p, hpS⟩) (fun hp ↦ hφ₀ ⟨p, hp⟩) (fun hp ↦ hφt ⟨p, hpS⟩ hp)
      have hused_le : (Set.range φ ∩ target w).ncard ≤ {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard +
          {x ∈ (S₁ \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard := by
        let A₀ : Set ({c} : Set W) := {x : ({c} : Set W) | φ₀ x ∈ target w}
        let A₁ : Set W := {x ∈ (S₁ \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}
        have hsub_rng : Set.range φ ∩ target w ⊆ (fun x : ({c} : Set W) ↦ φ₀ x) '' A₀ ∪
            ((fun x : ↥(S k \ {c}) ↦ φ ⟨x.1, x.2.1⟩) '' {x : ↥(S k \ {c}) | x.1 ∈ A₁}) := by
          rintro v ⟨⟨y, rfl⟩, hvw⟩
          by_cases hy₀ : y.1 ∈ ({c} : Set W)
          · exact Or.inl ⟨⟨y.1, hy₀⟩,
              by dsimp [A₀]; rw [← hφ₀ ⟨y.1, hy₀⟩]; exact hvw, (hφ₀ ⟨y.1, hy₀⟩).symm⟩
          · exact Or.inr ⟨⟨y.1, y.2, hy₀⟩,
              ⟨⟨⟨hSk_sub k hklt.le y.2, hy₀⟩, fun heq ↦ hw_not (heq ▸ y.2)⟩,
                Set.not_disjoint_iff.mpr ⟨φ y, hφt y hy₀, hvw⟩⟩, rfl⟩
        have hA₁ : ((fun x : ↥(S k \ {c}) ↦ φ ⟨x.1, x.2.1⟩) ''
            {x : ↥(S k \ {c}) | x.1 ∈ A₁}).ncard ≤ A₁.ncard := by
          refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
          rw [← Set.ncard_image_of_injective _ (Subtype.val_injective :
            Function.Injective fun x : ↥(S k \ {c}) ↦ x.1)]
          exact Set.ncard_le_ncard (fun x ⟨y, hy, heq⟩ ↦ heq ▸ hy) (Set.toFinite _)
        exact (Set.ncard_le_ncard hsub_rng (Set.toFinite _)).trans
          ((Set.ncard_union_le _ _).trans (add_le_add (Set.ncard_image_le (Set.toFinite _)) hA₁))
      have hnonempty : ((G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) \ Set.range φ).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hsplit := Set.ncard_sdiff_add_ncard_of_subset
          (Set.inter_subset_left : (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) ∩ Set.range φ ⊆
            G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) (Set.toFinite _)
        rw [show (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) \
          ((G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) ∩ Set.range φ) =
          (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) \ Set.range φ from by ext; simp] at hsplit
        have := Set.ncard_le_ncard (fun _ ⟨⟨_, ht⟩, hr⟩ ↦ ⟨hr, ht⟩ :
          (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) ∩ Set.range φ ≤ Set.range φ ∩ target w)
          (Set.toFinite _)
        omega
      obtain ⟨v, ⟨huv, hv_tgt⟩, hv_rng⟩ := hnonempty
      obtain ⟨ψ, hψ_ext, hψ_w⟩ := Copy.exists_extend_insert hw_not hpS
        (fun q hq hqw ↦ hp_uniq q ⟨hq, hqw⟩) φ hv_rng huv
      refine ⟨copyCast' hSk1_eq.symm ψ,
        fun x ↦ by rw [copyCast'_apply, hψ_ext ⟨x.1, hS0_sub k hklt.le x.2⟩, hφ₀ x], fun x hx ↦ ?_⟩
      rw [copyCast'_apply]
      rcases Set.mem_insert_iff.mp (show x.1 ∈ insert w (S k) from hSk1_eq ▸ x.2) with hxw | hxS
      · rw [show ∀ h1 : x.1 ∈ insert w (S k), ψ ⟨x.1, h1⟩ = v from fun _ ↦
          (congrArg ψ (Subtype.ext hxw)).trans hψ_w, hxw]; exact hv_tgt
      · rw [show ∀ h1 : x.1 ∈ insert w (S k), ψ ⟨x.1, h1⟩ = φ ⟨x.1, hxS⟩ from fun _ ↦
          hψ_ext ⟨x.1, hxS⟩]; exact hφt ⟨x.1, hxS⟩ hx
  obtain ⟨ψ, hψ₀, hψt⟩ := hchain (S₁.ncard - ({c} : Set W).ncard) le_rfl
  exact ⟨copyCast' hSm_eq ψ, fun x ↦ by rw [copyCast'_apply, hψ₀ x],
    fun w hw ↦ by rw [copyCast'_apply]; exact hψt ⟨w.1, hSm_eq.symm ▸ w.2⟩ hw⟩

private lemma center_hall_noncenter_obstruction {W : Type*} [Finite W] {T : SimpleGraph W}
    {V : Type*} [Finite V] {H : SimpleGraph V}
    {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) {I₁ I₂ : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (L : Set W) (hL : L = treeLeavesInPart₂ T I₂)
    (φ : (T.induce (Lᶜ : Set W)).Copy H)
    {L' : Set W} (hL'sub : L' ⊆ L)
    (hno_c : ¬ ∃ ℓ ∈ L', T.Adj ℓ c)
    (hU_deg : ∀ p : (Lᶜ : Set W), p.1 ∈ I₁ → p.1 ≠ c → (∃ ℓ ∈ L', T.Adj ℓ p.1) →
      (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤ (H.neighborSet (φ p)).ncard) :
    ¬ ({v : V | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) v}.ncard <
      L'.ncard + (φ ⁻¹' {v : V | ∃ p : (Lᶜ : Set W),
        (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) v}).ncard) := by
  intro hlt
  let U : Set V := {v : V | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) v}
  change U.ncard < L'.ncard + (φ ⁻¹' U).ncard at hlt
  have hL'ne : L'.Nonempty := by
    by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he; subst he; simp [U] at hlt
  obtain ⟨ℓ₀, hℓ₀⟩ := hL'ne
  have hℓ₀L : ℓ₀ ∈ treeLeavesInPart₂ T I₂ := hL ▸ hL'sub hℓ₀
  let p₀ : (Lᶜ : Set W) := ⟨leafParent T ℓ₀, fun hpL ↦ by
    rw [hL] at hpL
    exact Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₀L.1 hℓ₀L.2) hpL.2⟩
  have hp₀_adj : T.Adj ℓ₀ p₀.1 := adj_leafParent_of_isLeaf hℓ₀L.1
  have hp₀_I₁ : p₀.1 ∈ I₁ := leafParent_mem_part₁ hBip hℓ₀L.1 hℓ₀L.2
  have hp₀_ne_c : p₀.1 ≠ c := fun h ↦ hno_c ⟨ℓ₀, hℓ₀, h ▸ hp₀_adj⟩
  have hU_ge : (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤ (U.ncard : ℝ) := by
    have hsub : H.neighborSet (φ p₀) ⊆ U := fun v hv ↦ ⟨p₀, ⟨ℓ₀, hℓ₀, hp₀_adj⟩, hv⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite U)
    exact (hU_deg p₀ hp₀_I₁ hp₀_ne_c ⟨ℓ₀, hℓ₀, hp₀_adj⟩).trans (Nat.cast_le.mpr hle)
  have hc_sub : T.neighborSet c ∩ treeLeavesInPart₂ T I₂ ⊆ L \ L' := fun ℓ hℓ ↦
    ⟨hL ▸ hℓ.2, fun hℓL' ↦ hno_c ⟨ℓ, hℓL', hℓ.1.symm⟩⟩
  have hL_sdiff : (L \ L').ncard ≤ L.ncard - L'.ncard := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hL'sub (Set.toFinite L)
    omega
  have hc_lt : (t₂ : ℝ) / 4 < ((L.ncard - L'.ncard : ℕ) : ℝ) := by
    have h1 := Set.ncard_le_ncard hc_sub (Set.toFinite (L \ L'))
    have h2 : (T.neighborSet c ∩ treeLeavesInPart₂ T I₂).ncard ≤ L.ncard - L'.ncard :=
      h1.trans hL_sdiff
    have h3 : (t₂ : ℝ) / 4 < ((T.neighborSet c ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) :=
      isTreeCenter_iff.mp hc_center
    exact h3.trans_le (Nat.cast_le.mpr h2)
  have hL_le : L.ncard ≤ t₂ := by
    rw [hL, ← hc₂]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite I₂)
  have hL'_le : L'.ncard ≤ L.ncard := Set.ncard_le_ncard hL'sub (Set.toFinite L)
  have hL'_real : (L'.ncard : ℝ) < (3 / 4 : ℝ) * (t₂ : ℝ) := by
    have h1 : (L'.ncard : ℝ) + ((L.ncard - L'.ncard : ℕ) : ℝ) = (L.ncard : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hL'_le
    have h2 : (L.ncard : ℝ) ≤ (t₂ : ℝ) := Nat.cast_le.mpr hL_le
    linarith
  have hpre_le : (φ ⁻¹' U).ncard ≤ 2 * t₁ - 1 := by
    have hsub_compl : (φ ⁻¹' U).ncard ≤ (Lᶜ : Set W).ncard := by
      simpa [Nat.card_coe_set_eq] using
        Set.ncard_le_ncard (Set.subset_univ (φ ⁻¹' U)) (Set.toFinite _)
    exact hsub_compl.trans (hL ▸ ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂
      ht₁ hT.pos_right)
  have hpre_real : ((φ ⁻¹' U).ncard : ℝ) ≤ 2 * (t₁ : ℝ) := by
    have : ((φ ⁻¹' U).ncard : ℝ) ≤ ((2 * t₁ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hpre_le
    have : ((2 * t₁ - 1 : ℕ) : ℝ) ≤ 2 * (t₁ : ℝ) := by
      exact_mod_cast (Nat.sub_le (2 * t₁) 1)
    linarith
  have hlt_real : (U.ncard : ℝ) < (L'.ncard : ℝ) + ((φ ⁻¹' U).ncard : ℝ) := by
    exact_mod_cast hlt
  linarith

private lemma ncard_preimage_sdiff_le {α β : Type*} [Finite β]
    (φ : α → β) (hf : Function.Injective φ) (U M : Set β) :
    (φ ⁻¹' (U \ M)).ncard ≤ (U \ M).ncard := by
  rw [← Set.ncard_image_of_injective (φ ⁻¹' (U \ M)) hf]
  exact Set.ncard_le_ncard (Set.image_preimage_subset φ (U \ M)) (Set.toFinite _)

private lemma card_sdiff_inter_le {V : Type*} [DecidableEq V]
    (A C M : Finset V) :
    (A ∩ C).card - (M ∩ C).card ≤ ((A ∩ C) \ M).card := by
  have hsub_sdiff : (A ∩ C) \ (M ∩ C) ⊆ (A ∩ C) \ M := fun z hz ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hz ⊢
    exact ⟨hz.1, fun h ↦ hz.2 ⟨h, hz.1.2⟩⟩
  have hle := Finset.card_sdiff_add_card_inter (A ∩ C) (M ∩ C)
  have hinter_le : ((A ∩ C) ∩ (M ∩ C)).card ≤ (M ∩ C).card :=
    Finset.card_le_card Finset.inter_subset_right
  exact (by omega : (A ∩ C).card - (M ∩ C).card ≤ ((A ∩ C) \ (M ∩ C)).card).trans
    (Finset.card_le_card hsub_sdiff)

private lemma card_sdiff_inter_add_one_le {V : Type*} [DecidableEq V]
    (A C M : Finset V) (v : V) :
    (A ∩ C).card - (M ∩ C).card - 1 ≤ (((A ∩ C) \ M).erase v).card := by
  have h1 : ((A ∩ C) \ M).card - 1 ≤ (((A ∩ C) \ M).erase v).card :=
    Finset.pred_card_le_card_erase
  have h2 := card_sdiff_inter_le A C M
  omega

private lemma center_bipartite_hdeg {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂) {c : W} (hc_I₁ : c ∈ I₁)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {C' D' M : Finset (Fin n)} {v : Fin n} (hdisj : Disjoint C' D')
    (hCD_deg : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset x ∩ D').card : ℝ))
    (hDC_deg : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset y ∩ C').card : ℝ))
    (hMsub : M ⊆ H.neighborFinset v) (hMC : (M ∩ C').card ≤ t₂ / 2)
    (hMD : t₁ ≤ (M ∩ D').card) (hv_not_M : v ∉ M)
    [DecidablePred (· ∈ I₁)] [DecidablePred (T.Adj c)] :
    let L := treeLeavesInPart₂ T I₂
    let φ₀ : (T.induce ({c} : Set W)).Copy H := singleton_copy c v
    let target : W → Set (Fin n) := fun w ↦
      if w ∈ I₁ then ((C' \ M).erase v : Finset (Fin n))
      else if T.Adj c w then ((M ∩ D' : Finset (Fin n)) : Set (Fin n))
      else ((D'.erase v : Finset (Fin n)) : Set (Fin n))
    ∀ w ∈ (Lᶜ : Set W) \ {c}, ∀ p ∈ (Lᶜ : Set W), T.Adj p w → (p ≠ c → ¬ T.Adj c w) →
      ∀ u : Fin n, (∀ hp : p ∈ ({c} : Set W), u = φ₀ ⟨p, hp⟩) →
      (p ∉ ({c} : Set W) → u ∈ target p) →
      ({x : ({c} : Set W) | φ₀ x ∈ target w}.ncard +
        {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard) <
        (H.neighborSet u ∩ target w).ncard := by
  classical
  intro L φ₀ target w ⟨hwL, hwc⟩ p _hpL hpw hncw u hu₀ hu_not
  let A_target : Set (Fin n) := ((C' \ M).erase v : Finset (Fin n))
  let B_root : Set (Fin n) := ((M ∩ D' : Finset (Fin n)) : Set (Fin n))
  let B_other : Set (Fin n) := ((D'.erase v : Finset (Fin n)) : Set (Fin n))
  have hA_disj_B_other : Disjoint A_target B_other := by
    rw [Finset.disjoint_coe]
    exact hdisj.mono (Finset.erase_subset _ _ |>.trans Finset.sdiff_subset)
      (Finset.erase_subset _ _)
  have hB_root_sub : B_root ⊆ B_other := fun x hx ↦ by
    simp only [B_root, B_other, Finset.mem_coe, Finset.mem_inter, Finset.mem_erase] at hx ⊢
    exact ⟨fun h ↦ hv_not_M (h ▸ hx.1), hx.2⟩
  have hA_disj_B_root : Disjoint A_target B_root := hA_disj_B_other.mono_right hB_root_sub
  have hc_not_L : c ∉ L := fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2
  have hno_φ₀ : ∀ x : ({c} : Set W), φ₀ x ∈ target w → False := fun x hx ↦ by
    have hfx : φ₀ x = v := rfl
    rw [hfx] at hx
    rcases Set.eq_univ_iff_forall.mp hcov w with hw₁ | hw₂
    · simp only [target, hw₁, ↓reduceIte, Finset.mem_coe, Finset.mem_erase] at hx
      exact hx.1 rfl
    · have hnw₁ : w ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hw₂
      by_cases hcw : T.Adj c w
      · simp only [target, hnw₁, ↓reduceIte, hcw, Finset.mem_coe, Finset.mem_inter] at hx
        exact hv_not_M hx.1
      · simp only [target, hnw₁, ↓reduceIte, hcw, Finset.mem_coe, Finset.mem_erase] at hx
        exact hx.1 rfl
  have hLc_card : (Lᶜ : Set W).ncard ≤ 2 * t₁ - 1 :=
    ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
  rcases Set.eq_univ_iff_forall.mp hcov w with hw₁ | hw₂
  · have hp₂ : p ∈ I₂ := hBip.mem_of_mem_adj hw₁ hpw.symm
    have hpc : p ≠ c := fun h ↦ Set.disjoint_left.mp hBip.disjoint (h ▸ hc_I₁) hp₂
    have hp_not_I₁ : p ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hp₂
    have hu_mem : u ∈ target p := hu_not (by simpa using hpc)
    have huD : u ∈ D' := by
      by_cases hcp : T.Adj c p
      · simp only [target, hp_not_I₁, ↓reduceIte, hcp, Finset.mem_coe, Finset.mem_inter] at hu_mem
        exact hu_mem.2
      · simp only [target, hp_not_I₁, ↓reduceIte, hcp, Finset.mem_coe, Finset.mem_erase] at hu_mem
        exact hu_mem.2
    have hLHS : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard +
        {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard <
        (Lᶜ : Set W).ncard :=
      target_overlap_lt_ncard (Set.singleton_subset_iff.mpr hc_not_L) φ₀ target hwL hwc hno_φ₀
    have hsub_nbr : (((H.neighborFinset u ∩ C') \ M).erase v : Finset (Fin n)) ⊆
        (H.neighborSet u ∩ target w).toFinset := by
      intro z hz
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter, mem_neighborFinset] at hz
      simp only [Set.mem_toFinset, Set.mem_inter_iff, mem_neighborSet, target, hw₁, ↓reduceIte,
        Finset.mem_coe, Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨hz.2.1.1, ⟨hz.1, hz.2.1.2, hz.2.2⟩⟩
    have hRHS_card : (H.neighborFinset u ∩ C').card - (M ∩ C').card - 1 ≤
        (H.neighborSet u ∩ target w).ncard := by
      rw [Set.ncard_eq_toFinset_card']
      exact le_trans (card_sdiff_inter_add_one_le (H.neighborFinset u) C' M v)
        (Finset.card_le_card hsub_nbr)
    have hdeg_real := hDC_deg u huD
    have hdeg_nat : 3 * t₂ / 4 + 2 * t₁ ≤ (H.neighborFinset u ∩ C').card := by
      have h4 : 3 * (t₂ : ℝ) + 8 * (t₁ : ℝ) ≤ 4 * ((H.neighborFinset u ∩ C').card : ℝ) := by
        linarith
      have h4_nat : 3 * t₂ + 8 * t₁ ≤ 4 * (H.neighborFinset u ∩ C').card := by exact_mod_cast h4
      omega
    omega
  · have hnw₁ : w ∉ I₁ := Set.disjoint_right.mp hBip.disjoint hw₂
    have hp₁ : p ∈ I₁ := hBip.symm.mem_of_mem_adj hw₂ hpw.symm
    by_cases hpc : p = c
    · have hu_eq : u = v := hu₀ (hpc ▸ rfl)
      have hcw : T.Adj c w := hpc ▸ hpw
      have hsub_target : ∀ x ∈ ((Lᶜ : Set W) \ {c}) \ {w},
          ¬ Disjoint (target x) (target w) → x ∈ I₂ := by
        intro x _ hnd
        by_contra hxI₂
        have hxI₁ : x ∈ I₁ := (Set.eq_univ_iff_forall.mp hcov x).resolve_right hxI₂
        simp only [target, hxI₁, ↓reduceIte, hnw₁, hcw] at hnd
        exact hnd hA_disj_B_root
      have h1_zero : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard = 0 := by
        have : {x : ({c} : Set W) | φ₀ x ∈ target w} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr hno_φ₀
        rw [this, Set.ncard_empty]
      have hsub_set : {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)} ⊆
          (I₂ \ L) \ {w} := fun x hx ↦ ⟨⟨hsub_target x hx.1 hx.2, hx.1.1.1⟩, hx.1.2⟩
      have h2_lt : {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤
          t₁ - 2 := by
        have hw_in : w ∈ I₂ \ L := ⟨hw₂, hwL⟩
        have hI₂L : (I₂ \ L).ncard ≤ t₁ - 1 :=
          hT.card_sdiff_treeLeavesInPart₂_le ht₁ hBip hcov hc₁ hc₂
        have hcard_sdiff := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr hw_in) (Set.toFinite (I₂ \ L))
        rw [Set.ncard_singleton] at hcard_sdiff
        exact (Set.ncard_le_ncard hsub_set (Set.toFinite _)).trans (by omega)
      have hRHS_ge : t₁ ≤ (H.neighborSet u ∩ target w).ncard := by
        have hsub_M : ((M ∩ D' : Finset (Fin n)) : Set (Fin n)) ⊆ H.neighborSet u ∩ target w := by
          intro z hz
          simp only [Finset.mem_coe, Finset.mem_inter] at hz
          refine ⟨hu_eq ▸ (H.mem_neighborFinset v z).mp (hMsub hz.1), ?_⟩
          simpa [target, hnw₁, hcw] using hz
        exact hMD.trans (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_M (Set.toFinite _))
      omega
    · have hcw : ¬ T.Adj c w := hncw hpc
      have hu_mem : u ∈ target p := hu_not (by simpa using hpc)
      have huC : u ∈ C' := by
        simp only [target, hp₁, ↓reduceIte, Finset.mem_coe, Finset.mem_erase,
          Finset.mem_sdiff] at hu_mem
        exact hu_mem.2.1
      have hLHS : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard +
          {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard <
          (Lᶜ : Set W).ncard :=
        target_overlap_lt_ncard (Set.singleton_subset_iff.mpr hc_not_L) φ₀ target hwL hwc hno_φ₀
      have hsub_nbr : ((H.neighborFinset u ∩ D').erase v : Finset (Fin n)) ⊆
          (H.neighborSet u ∩ target w).toFinset := by
        intro z hz
        simp only [Finset.mem_erase, Finset.mem_inter, mem_neighborFinset] at hz
        simp only [Set.mem_toFinset, Set.mem_inter_iff, mem_neighborSet, target, hnw₁, ↓reduceIte,
          hcw, Finset.mem_coe, Finset.mem_erase]
        exact ⟨hz.2.1, hz.1, hz.2.2⟩
      have hRHS_card : (H.neighborFinset u ∩ D').card - 1 ≤
          (H.neighborSet u ∩ target w).ncard := by
        rw [Set.ncard_eq_toFinset_card']
        exact le_trans Finset.pred_card_le_card_erase (Finset.card_le_card hsub_nbr)
      have hdeg_real := hCD_deg u huC
      have hdeg_nat : 3 * t₂ / 4 + 2 * t₁ ≤ (H.neighborFinset u ∩ D').card := by
        have h4 : 3 * (t₂ : ℝ) + 8 * (t₁ : ℝ) ≤ 4 * ((H.neighborFinset u ∩ D').card : ℝ) := by
          linarith
        have h4_nat : 3 * t₂ + 8 * t₁ ≤ 4 * (H.neighborFinset u ∩ D').card := by exact_mod_cast h4
        omega
      omega

/-- **Center bipartite-split embedding** (`lines 344–347`): if disjoint sets `C', D' ⊆ Fin n` have
bipartite minimum `H`-degree at least `(3 / 4) * t₂ + 2 * t₁`, `T` is a `(t₁, t₂)`-tree with
center `c`, and some `v` has `t₂ ≤ H.degree v` and at least `t₁` `H`-neighbors in both `C'` and
`D'`, then `T ⊑ H`. -/
theorem exists_copy_of_center_bipartite_split {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {C' D' : Finset (Fin n)} (hdisj : Disjoint C' D')
    (hCD_deg : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset x ∩ D').card : ℝ))
    (hDC_deg : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset y ∩ C').card : ℝ))
    {v : Fin n} (hv_deg : t₂ ≤ H.degree v)
    (hvC : t₁ ≤ (H.neighborFinset v ∩ C').card) (hvD : t₁ ≤ (H.neighborFinset v ∩ D').card) :
    T ⊑ H := by
  classical
  wlog hCD_le : (H.neighborFinset v ∩ C').card ≤ (H.neighborFinset v ∩ D').card
    generalizing C' D'
  · exact this hdisj.symm hDC_deg hCD_deg hvD hvC (le_of_not_ge hCD_le)
  have ht₁₂ : 2 * t₁ ≤ t₂ := by omega
  obtain ⟨M, hMsub, hMcard, hMC, hMD⟩ := exists_balanced_subset_of_parts hdisj ht₁ ht₁₂
    (by rwa [H.card_neighborFinset_eq_degree]) hvC hvD hCD_le
  have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
  let L := treeLeavesInPart₂ T I₂
  have hL_sub : L ⊆ T.leafSet := treeLeavesInPart₂_subset_leafSet T I₂
  have hc_not_L : c ∉ L := fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2
  have hLc_tree : (T.induce (Lᶜ : Set W)).IsTree :=
    IsTree.induce_compl_of_subset_leafSet hT.isTree hL_sub ⟨c, hc_not_L⟩
  let φ₀ : (T.induce ({c} : Set W)).Copy H := singleton_copy c v
  let A_target : Set (Fin n) := ((C' \ M).erase v : Finset (Fin n))
  let B_root : Set (Fin n) := ((M ∩ D' : Finset (Fin n)) : Set (Fin n))
  let B_other : Set (Fin n) := ((D'.erase v : Finset (Fin n)) : Set (Fin n))
  let target : W → Set (Fin n) := fun w ↦
    if w ∈ I₁ then A_target else if T.Adj c w then B_root else B_other
  have hv_not_M : v ∉ M := fun h ↦ H.notMem_neighborFinset_self v (hMsub h)
  have hdeg := center_bipartite_hdeg hT ht₁ h500 hBip hcov hc₁ hc₂ hc_I₁ H hdisj
    hCD_deg hDC_deg hMsub hMC hMD hv_not_M
  obtain ⟨φ, hφ₀, hφt⟩ := exists_extend_tree_copy_from_root_greedy hT.isTree hc_not_L hLc_tree
    φ₀ target hdeg
  have hall := (exists_extend_tree_copy_of_hall hBip (by simp [L]) φ).mpr
  refine ⟨hall ?_ |>.choose⟩
  rintro ⟨L', hL'sub, hL'ne, hlt⟩
  let U : Set (Fin n) := {z : Fin n | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}
  by_cases h_c : ∃ ℓ ∈ L', T.Adj ℓ c
  · have hM_sub_U : (M : Set (Fin n)) ⊆ U := by
      intro z hz
      obtain ⟨ℓ, hℓL', hℓc⟩ := h_c
      refine ⟨⟨c, hc_not_L⟩, ⟨ℓ, hℓL', hℓc⟩, ?_⟩
      have hφc : φ ⟨c, hc_not_L⟩ = v := hφ₀ ⟨c, rfl⟩
      rw [hφc]
      exact (H.mem_neighborFinset v z).mp (hMsub hz)
    have hpre_M : φ ⁻¹' (U ∩ M) ⊆ Subtype.val ⁻¹' (I₂ \ L) := by
      rintro x ⟨_, hxM⟩
      by_cases hxc : x.1 = c
      · have hxv : φ x = v := (congrArg φ (Subtype.ext hxc)).trans (hφ₀ ⟨c, rfl⟩)
        exact False.elim (hv_not_M (hxv ▸ hxM))
      · have hxt := hφt x hxc
        rcases Set.eq_univ_iff_forall.mp hcov x.1 with hx₁ | hx₂
        · simp only [target, hx₁, ↓reduceIte, A_target, Finset.mem_coe, Finset.mem_erase,
            Finset.mem_sdiff] at hxt
          exact False.elim (hxt.2.2 hxM)
        · exact ⟨hx₂, x.2⟩
    have hpre_M_card : (φ ⁻¹' (U ∩ M)).ncard ≤ (I₂ \ L).ncard := by
      have hsub_img : Subtype.val '' (φ ⁻¹' (U ∩ M)) ⊆ I₂ \ L := by
        rintro y ⟨x, hx, rfl⟩; exact hpre_M hx
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard hsub_img (Set.toFinite _)
    have hM_eq : U ∩ M = M := Set.inter_eq_right.mpr hM_sub_U
    have hU_split := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_left : U ∩ M ⊆ U) (Set.toFinite U)
    have hU_sdiff_eq : U \ (U ∩ M) = U \ M := by ext z; simp
    rw [hU_sdiff_eq, hM_eq, Set.ncard_coe_finset, hMcard] at hU_split
    have hpre_split := Set.ncard_sdiff_add_ncard_of_subset
      (Set.preimage_mono Set.inter_subset_left : φ ⁻¹' (U ∩ M) ⊆ φ ⁻¹' U) (Set.toFinite (φ ⁻¹' U))
    have hpre_sdiff_eq : (φ ⁻¹' U) \ (φ ⁻¹' (U ∩ M)) = φ ⁻¹' (U \ M) := by ext x; simp
    rw [hpre_sdiff_eq] at hpre_split
    have hpre_sdiff_le : (φ ⁻¹' (U \ M)).ncard ≤ (U \ M).ncard :=
      ncard_preimage_sdiff_le φ φ.injective U M
    have hL_I₂ : L'.ncard + (I₂ \ L).ncard ≤ t₂ := by
      have hL_sub_I₂ : L ⊆ I₂ := Set.inter_subset_right
      have hsum_I₂ := Set.ncard_sdiff_add_ncard_of_subset hL_sub_I₂ (Set.toFinite I₂)
      rw [hc₂] at hsum_I₂
      have hL'L : L'.ncard ≤ L.ncard := Set.ncard_le_ncard hL'sub (Set.toFinite L)
      omega
    change U.ncard < L'.ncard + (φ ⁻¹' U).ncard at hlt
    omega
  · exact center_hall_noncenter_obstruction hT ht₁ hBip hcov hc₁ hc₂ hc_center L rfl φ
      hL'sub h_c (fun p hp₁ hpc _ ↦ by
        have hpt := hφt p hpc
        simp only [target, hp₁, ↓reduceIte, A_target, Finset.mem_coe, Finset.mem_erase,
          Finset.mem_sdiff] at hpt
        have hC'_le : (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
            ((H.neighborFinset (φ p) ∩ D').card : ℝ) := hCD_deg (φ p) hpt.2.1
        have hsub : ((H.neighborFinset (φ p) ∩ D' : Finset (Fin n)) : Set (Fin n)) ⊆
            H.neighborSet (φ p) := fun z hz ↦ (H.mem_neighborFinset _ _).mp
          (Finset.mem_inter.mp hz).1
        exact hC'_le.trans (Nat.cast_le.mpr
          (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _)))) hlt

private lemma center_clique_hall {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c) (hc_I₁ : c ∈ I₁)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {C' M : Finset (Fin n)} {v : Fin n}
    (hCC_deg : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset x ∩ C').card : ℝ))
    (hMsub : M ⊆ H.neighborFinset v) (hM_ge_pred : t₂ - 1 ≤ M.card)
    (hNc_le_M : (T.neighborSet c).ncard ≤ M.card) (hMC_le : (M ∩ C').card ≤ t₂ / 2)
    (hv_not_M : v ∉ M) [DecidablePred (T.Adj c)]
    (φ : (T.induce ((treeLeavesInPart₂ T I₂)ᶜ : Set W)).Copy H)
    (hφ₀ : ∀ x : ({c} : Set W),
      φ ⟨x.1, Set.singleton_subset_iff.mpr (fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2)
        x.2⟩ = singleton_copy (T := T) (G := H) c v x)
    (hφt : ∀ w : ((treeLeavesInPart₂ T I₂)ᶜ : Set W), w.1 ≠ c →
      φ w ∈ (if T.Adj c w.1 then ((M ∩ C' : Finset (Fin n)) : Set (Fin n))
        else ((C' \ M).erase v : Finset (Fin n)))) :
    ¬ ∃ L' : Set W, L' ⊆ treeLeavesInPart₂ T I₂ ∧ L'.Nonempty ∧
      let U : Set (Fin n) :=
        {z : Fin n | ∃ p : ((treeLeavesInPart₂ T I₂)ᶜ : Set W),
          (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}
      U.ncard < L'.ncard + (φ ⁻¹' U).ncard := by
  classical
  let L := treeLeavesInPart₂ T I₂
  have hc_not_L : c ∉ L := fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2
  rintro ⟨L', hL'sub, hL'ne, hlt⟩
  let U : Set (Fin n) := {z : Fin n | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ H.Adj (φ p) z}
  by_cases h_c : ∃ ℓ ∈ L', T.Adj ℓ c
  · have hM_sub_U : (M : Set (Fin n)) ⊆ U := by
      intro z hz
      obtain ⟨ℓ, hℓL', hℓc⟩ := h_c
      refine ⟨⟨c, hc_not_L⟩, ⟨ℓ, hℓL', hℓc⟩, ?_⟩
      have hφc : φ ⟨c, hc_not_L⟩ = v := hφ₀ ⟨c, rfl⟩
      rw [hφc]
      exact (H.mem_neighborFinset v z).mp (hMsub hz)
    have hM_eq : U ∩ M = M := Set.inter_eq_right.mpr hM_sub_U
    have hU_split := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_left : U ∩ M ⊆ U) (Set.toFinite U)
    have hU_sdiff_eq : U \ (U ∩ M) = U \ M := by ext z; simp
    rw [hU_sdiff_eq, hM_eq, Set.ncard_coe_finset] at hU_split
    have hpre_split := Set.ncard_sdiff_add_ncard_of_subset
      (Set.preimage_mono Set.inter_subset_left : φ ⁻¹' (U ∩ M) ⊆ φ ⁻¹' U) (Set.toFinite (φ ⁻¹' U))
    have hpre_sdiff_eq : (φ ⁻¹' U) \ (φ ⁻¹' (U ∩ M)) = φ ⁻¹' (U \ M) := by ext x; simp
    rw [hpre_sdiff_eq] at hpre_split
    have hpre_sdiff_le : (φ ⁻¹' (U \ M)).ncard ≤ (U \ M).ncard :=
      ncard_preimage_sdiff_le φ φ.injective U M
    by_cases h_other : ∃ ℓ ∈ L', ¬ T.Adj ℓ c
    · obtain ⟨ℓ₁, hℓ₁L', hℓ₁c⟩ := h_other
      have hℓ₁L : ℓ₁ ∈ treeLeavesInPart₂ T I₂ := hL'sub hℓ₁L'
      let p₁ : (Lᶜ : Set W) := ⟨leafParent T ℓ₁, fun hpL ↦
        Set.disjoint_left.mp hBip.disjoint (leafParent_mem_part₁ hBip hℓ₁L.1 hℓ₁L.2) hpL.2⟩
      have hp₁_adj : T.Adj ℓ₁ p₁.1 := adj_leafParent_of_isLeaf hℓ₁L.1
      have hp₁_I₁ : p₁.1 ∈ I₁ := leafParent_mem_part₁ hBip hℓ₁L.1 hℓ₁L.2
      have hp₁_ne_c : p₁.1 ≠ c := fun h ↦ hℓ₁c (h ▸ hp₁_adj)
      have hncp₁ : ¬ T.Adj c p₁.1 := fun hadj ↦
        Set.disjoint_left.mp hBip.disjoint hp₁_I₁ (hBip.mem_of_mem_adj hc_I₁ hadj)
      have hp₁_C' : φ p₁ ∈ C' := by
        have hpt := hφt p₁ hp₁_ne_c
        simp only [hncp₁, ↓reduceIte, Finset.mem_coe, Finset.mem_erase, Finset.mem_sdiff] at hpt
        exact hpt.2.1
      have hsub_UM : (((H.neighborFinset (φ p₁) ∩ C') \ M : Finset (Fin n)) : Set (Fin n)) ⊆
          U \ M := by
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_inter, mem_neighborFinset] at hz
        exact ⟨⟨p₁, ⟨ℓ₁, hℓ₁L', hp₁_adj⟩, hz.1.1⟩, hz.2⟩
      have hUM_ge : 2 * t₁ + 1 ≤ (U \ M).ncard := by
        have hsub_card := Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_UM (Set.toFinite _)
        have h2 := card_sdiff_inter_le (H.neighborFinset (φ p₁)) C' M
        have hdeg_real := hCC_deg (φ p₁) hp₁_C'
        have hdeg_nat : 3 * t₂ / 4 + 2 * t₁ ≤ (H.neighborFinset (φ p₁) ∩ C').card := by
          have h4 : 3 * (t₂ : ℝ) + 8 * (t₁ : ℝ) ≤
              4 * ((H.neighborFinset (φ p₁) ∩ C').card : ℝ) := by linarith
          have h4_nat : 3 * t₂ + 8 * t₁ ≤ 4 * (H.neighborFinset (φ p₁) ∩ C').card := by
            exact_mod_cast h4
          omega
        omega
      have hL'_le : L'.ncard ≤ t₂ := by
        have h1 := Set.ncard_le_ncard hL'sub (Set.toFinite L)
        have h2 : L.ncard ≤ t₂ := hc₂ ▸ Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite I₂)
        exact h1.trans h2
      have hpre_le : (φ ⁻¹' U).ncard ≤ 2 * t₁ - 1 := by
        have hsub_compl : (φ ⁻¹' U).ncard ≤ (Lᶜ : Set W).ncard := by
          simpa [Nat.card_coe_set_eq] using
            Set.ncard_le_ncard (Set.subset_univ (φ ⁻¹' U)) (Set.toFinite _)
        exact hsub_compl.trans (ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂
          ht₁ hT.pos_right)
      change U.ncard < L'.ncard + (φ ⁻¹' U).ncard at hlt
      omega
    · push Not at h_other
      have hL'_sub_Nc : L' ⊆ T.neighborSet c ∩ L := fun ℓ hℓ ↦
        ⟨(h_other ℓ hℓ).symm, hL'sub hℓ⟩
      have hpre_M : Subtype.val '' (φ ⁻¹' (U ∩ M)) ⊆ T.neighborSet c ∩ Lᶜ := by
        rintro y ⟨x, ⟨_, hxM⟩, rfl⟩
        refine ⟨?_, x.2⟩
        by_cases hxc : x.1 = c
        · have hxv : φ x = v := (congrArg φ (Subtype.ext hxc)).trans (hφ₀ ⟨c, rfl⟩)
          exact False.elim (hv_not_M (hxv ▸ hxM))
        · have hxt := hφt x hxc
          by_contra hncx
          have hncx' : ¬ T.Adj c x.1 := fun h ↦ hncx h
          simp only [hncx', ↓reduceIte, Finset.mem_coe, Finset.mem_erase, Finset.mem_sdiff] at hxt
          exact hxt.2.2 hxM
      have hpre_M_card : (φ ⁻¹' (U ∩ M)).ncard ≤ (T.neighborSet c ∩ Lᶜ).ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard hpre_M (Set.toFinite _)
      have hsum_Nc : (T.neighborSet c ∩ L).ncard + (T.neighborSet c ∩ Lᶜ).ncard =
          (T.neighborSet c).ncard := by
        have hdisj_Nc : Disjoint (T.neighborSet c ∩ L) (T.neighborSet c ∩ Lᶜ) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
        have hunion_Nc : (T.neighborSet c ∩ L) ∪ (T.neighborSet c ∩ Lᶜ) = T.neighborSet c := by
          ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
        rw [← Set.ncard_union_eq hdisj_Nc (Set.toFinite _) (Set.toFinite _), hunion_Nc]
      have hL'_le : L'.ncard ≤ (T.neighborSet c ∩ L).ncard :=
        Set.ncard_le_ncard hL'_sub_Nc (Set.toFinite _)
      change U.ncard < L'.ncard + (φ ⁻¹' U).ncard at hlt
      omega
  · exact center_hall_noncenter_obstruction hT ht₁ hBip hcov hc₁ hc₂ hc_center L rfl φ
      hL'sub h_c (fun p hp₁ hpc _ ↦ by
        have hncp : ¬ T.Adj c p.1 := fun hadj ↦
          Set.disjoint_left.mp hBip.disjoint hp₁ (hBip.mem_of_mem_adj hc_I₁ hadj)
        have hpt := hφt p hpc
        simp only [hncp, ↓reduceIte, Finset.mem_coe, Finset.mem_erase, Finset.mem_sdiff] at hpt
        have hC'_le : (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
            ((H.neighborFinset (φ p) ∩ C').card : ℝ) := hCC_deg (φ p) hpt.2.1
        have hsub : ((H.neighborFinset (φ p) ∩ C' : Finset (Fin n)) : Set (Fin n)) ⊆
            H.neighborSet (φ p) := fun z hz ↦ (H.mem_neighborFinset _ _).mp
          (Finset.mem_inter.mp hz).1
        exact hC'_le.trans (Nat.cast_le.mpr
          (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub (Set.toFinite _)))) hlt

/-- **Center clique-split embedding** (`lines 356–358`): if disjoint sets `C', D' ⊆ Fin n` both
have internal minimum `H`-degree at least `(3 / 4) * t₂ + 2 * t₁`, `T` is a `(t₁, t₂)`-tree with
center `c`, and some `v` has `t₂ - 1 ≤ H.degree v`, `(T.neighborSet c).ncard ≤ H.degree v`, and
at least `t₁` `H`-neighbors in both `C'` and `D'`, then `T ⊑ H`. -/
theorem exists_copy_of_center_clique_split {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    {c : W} (hc_center : IsTreeCenter T I₂ t₂ c)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {C' D' : Finset (Fin n)} (hdisj : Disjoint C' D')
    (hCC_deg : ∀ x ∈ C', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset x ∩ C').card : ℝ))
    (hDD_deg : ∀ y ∈ D', (3 / 4 : ℝ) * (t₂ : ℝ) + 2 * (t₁ : ℝ) ≤
      ((H.neighborFinset y ∩ D').card : ℝ))
    {v : Fin n} (hv_deg : t₂ - 1 ≤ H.degree v)
    (hc_deg : (T.neighborSet c).ncard ≤ H.degree v)
    (hvC : t₁ ≤ (H.neighborFinset v ∩ C').card) (hvD : t₁ ≤ (H.neighborFinset v ∩ D').card) :
    T ⊑ H := by
  classical
  wlog hCD_le : (H.neighborFinset v ∩ C').card ≤ (H.neighborFinset v ∩ D').card
    generalizing C' D'
  · exact this hdisj.symm hDD_deg hCC_deg hvD hvC (le_of_not_ge hCD_le)
  have ht₁₂ : 2 * t₁ ≤ t₂ := by omega
  obtain ⟨M, hMsub, hMcard, hMC_ge, hMC_le, _⟩ := exists_balanced_subset_of_parts_near_half hdisj
    ht₁ ht₁₂ (by rwa [H.card_neighborFinset_eq_degree]) hvC hvD hCD_le
  have hM_ge_pred : t₂ - 1 ≤ M.card := (le_min (by omega) hv_deg).trans hMcard
  have hc_I₁ : c ∈ I₁ := hc_center.mem_part₁ hBip hcov
  have hNc_le_t₂ : (T.neighborSet c).ncard ≤ t₂ := by
    have hsub : T.neighborSet c ⊆ I₂ := fun w hw ↦ hBip.mem_of_mem_adj hc_I₁ hw
    exact (Set.ncard_le_ncard hsub (Set.toFinite I₂)).trans_eq hc₂
  have hNc_le_M : (T.neighborSet c).ncard ≤ M.card :=
    (le_min hNc_le_t₂ ((H.card_neighborFinset_eq_degree v).symm ▸ hc_deg)).trans hMcard
  let L := treeLeavesInPart₂ T I₂
  have hL_sub : L ⊆ T.leafSet := treeLeavesInPart₂_subset_leafSet T I₂
  have hc_not_L : c ∉ L := fun h ↦ Set.disjoint_left.mp hBip.disjoint hc_I₁ h.2
  have hLc_tree : (T.induce (Lᶜ : Set W)).IsTree :=
    IsTree.induce_compl_of_subset_leafSet hT.isTree hL_sub ⟨c, hc_not_L⟩
  let φ₀ : (T.induce ({c} : Set W)).Copy H := singleton_copy c v
  let B_root : Set (Fin n) := ((M ∩ C' : Finset (Fin n)) : Set (Fin n))
  let C_other : Set (Fin n) := ((C' \ M).erase v : Finset (Fin n))
  let target : W → Set (Fin n) := fun w ↦ if T.Adj c w then B_root else C_other
  have hv_not_M : v ∉ M := fun h ↦ H.notMem_neighborFinset_self v (hMsub h)
  have hdisj_root_other : Disjoint B_root C_other := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro z hz1 hz2
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz2).2).2 (Finset.mem_inter.mp hz1).1
  have hdeg : ∀ w ∈ (Lᶜ : Set W) \ {c}, ∀ p ∈ (Lᶜ : Set W), T.Adj p w → (p ≠ c → ¬ T.Adj c w) →
      ∀ u : Fin n, (∀ hp : p ∈ ({c} : Set W), u = φ₀ ⟨p, hp⟩) →
      (p ∉ ({c} : Set W) → u ∈ target p) →
      ({x : ({c} : Set W) | φ₀ x ∈ target w}.ncard +
        {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard) <
        (H.neighborSet u ∩ target w).ncard := by
    intro w ⟨hwL, hwc⟩ p _hpL hpw hncw u hu₀ hu_not
    have hno_φ₀ : ∀ x : ({c} : Set W), φ₀ x ∈ target w → False := fun x hx ↦ by
      have hfx : φ₀ x = v := rfl
      rw [hfx] at hx
      by_cases hcw : T.Adj c w
      · simp only [target, hcw, ↓reduceIte, B_root, Finset.mem_coe, Finset.mem_inter] at hx
        exact hv_not_M hx.1
      · simp only [target, hcw, ↓reduceIte, C_other, Finset.mem_coe, Finset.mem_erase] at hx
        exact hx.1 rfl
    have hLc_card : (Lᶜ : Set W).ncard ≤ 2 * t₁ - 1 :=
      ncard_compl_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
    by_cases hpc : p = c
    · have hu_eq : u = v := hu₀ (hpc ▸ rfl)
      have hcw : T.Adj c w := hpc ▸ hpw
      have h1_zero : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard = 0 := by
        have : {x : ({c} : Set W) | φ₀ x ∈ target w} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr hno_φ₀
        rw [this, Set.ncard_empty]
      have hsub_set : {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)} ⊆
          (I₂ \ L) \ {w} := fun x hx ↦ by
        have hcx : T.Adj c x := by
          by_contra hncx
          apply hx.2
          simp only [target, hncx, ↓reduceIte, hcw]
          exact hdisj_root_other.symm
        exact ⟨⟨hBip.mem_of_mem_adj hc_I₁ hcx, hx.1.1.1⟩, hx.1.2⟩
      have hw₂ : w ∈ I₂ := hBip.mem_of_mem_adj hc_I₁ hcw
      have h2_lt : {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard ≤
          t₁ - 2 := by
        have hw_in : w ∈ I₂ \ L := ⟨hw₂, hwL⟩
        have hI₂L : (I₂ \ L).ncard ≤ t₁ - 1 :=
          hT.card_sdiff_treeLeavesInPart₂_le ht₁ hBip hcov hc₁ hc₂
        have hcard_sdiff := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr hw_in) (Set.toFinite (I₂ \ L))
        rw [Set.ncard_singleton] at hcard_sdiff
        exact (Set.ncard_le_ncard hsub_set (Set.toFinite _)).trans (by omega)
      have hRHS_ge : t₁ ≤ (H.neighborSet u ∩ target w).ncard := by
        have hsub_M : ((M ∩ C' : Finset (Fin n)) : Set (Fin n)) ⊆ H.neighborSet u ∩ target w := by
          intro z hz
          simp only [Finset.mem_coe, Finset.mem_inter] at hz
          refine ⟨hu_eq ▸ (H.mem_neighborFinset v z).mp (hMsub hz.1), ?_⟩
          simpa [target, hcw, B_root] using hz
        exact hMC_ge.trans (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard hsub_M (Set.toFinite _))
      omega
    · have hcw : ¬ T.Adj c w := hncw hpc
      have hu_mem : u ∈ target p := hu_not (by simpa using hpc)
      have huC : u ∈ C' := by
        by_cases hcp : T.Adj c p
        · simp only [target, hcp, ↓reduceIte, B_root, Finset.mem_coe, Finset.mem_inter] at hu_mem
          exact hu_mem.2
        · simp only [target, hcp, ↓reduceIte, C_other, Finset.mem_coe, Finset.mem_erase,
            Finset.mem_sdiff] at hu_mem
          exact hu_mem.2.1
      have hLHS : {x : ({c} : Set W) | φ₀ x ∈ target w}.ncard +
          {x ∈ ((Lᶜ : Set W) \ {c}) \ {w} | ¬ Disjoint (target x) (target w)}.ncard <
          (Lᶜ : Set W).ncard :=
        target_overlap_lt_ncard (Set.singleton_subset_iff.mpr hc_not_L) φ₀ target
          hwL hwc hno_φ₀
      have hsub_nbr : (((H.neighborFinset u ∩ C') \ M).erase v : Finset (Fin n)) ⊆
          (H.neighborSet u ∩ target w).toFinset := by
        intro z hz
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter, mem_neighborFinset] at hz
        simp only [Set.mem_toFinset, Set.mem_inter_iff, mem_neighborSet, target, hcw, ↓reduceIte,
          C_other, Finset.mem_coe, Finset.mem_erase, Finset.mem_sdiff]
        exact ⟨hz.2.1.1, ⟨hz.1, hz.2.1.2, hz.2.2⟩⟩
      have hRHS_card : (H.neighborFinset u ∩ C').card - (M ∩ C').card - 1 ≤
          (H.neighborSet u ∩ target w).ncard := by
        rw [Set.ncard_eq_toFinset_card']
        exact le_trans (card_sdiff_inter_add_one_le (H.neighborFinset u) C' M v)
          (Finset.card_le_card hsub_nbr)
      have hdeg_real := hCC_deg u huC
      have hdeg_nat : 3 * t₂ / 4 + 2 * t₁ ≤ (H.neighborFinset u ∩ C').card := by
        have h4 : 3 * (t₂ : ℝ) + 8 * (t₁ : ℝ) ≤ 4 * ((H.neighborFinset u ∩ C').card : ℝ) := by
          linarith
        have h4_nat : 3 * t₂ + 8 * t₁ ≤ 4 * (H.neighborFinset u ∩ C').card := by exact_mod_cast h4
        omega
      omega
  obtain ⟨φ, hφ₀, hφt⟩ := exists_extend_tree_copy_from_root_greedy hT.isTree hc_not_L hLc_tree
    φ₀ target hdeg
  have hall := (exists_extend_tree_copy_of_hall hBip (by simp [L]) φ).mpr
  refine ⟨hall ?_ |>.choose⟩
  exact center_clique_hall hT ht₁ h500 hBip hcov hc₁ hc₂ hc_center hc_I₁ H hCC_deg hMsub
    hM_ge_pred hNc_le_M hMC_le hv_not_M φ hφ₀ hφt

end CenterEmbeddings

end Papers.arxiv_2606_11410
