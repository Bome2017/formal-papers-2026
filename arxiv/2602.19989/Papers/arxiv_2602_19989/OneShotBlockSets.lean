module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2602_19989.OneShotBlocks
public import Papers.arxiv_2602_19989.OneShotModel
public import Papers.arxiv_2602_19989.OneShotPermUtils
public import Papers.arxiv_2602_19989.Permissibility

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Realized Quarter Sets and Paired Block Orderings (`2 ≤ s`)

Constructs the deterministic decoding from `OneShotModel` sample coordinates to quarter block sets
`oneShotBlockSet` and `K`-permissible adjacent pair orderings `pairedBlockOrderings` (`2 ≤ s`,
`arXiv:2602.19989v1`, Section 2.3):

1. **Quarter block sets (`oneShotBlockSet`)**: disjointness, cardinality `q`, union and sum
   identities over `partsOfBlock`, endpoint quarter characterizations, and quarter-complement
   invariance lemmas for `.head` and `.tail` conditioning.
2. **Paired block orderings (`pairedBlockOrderings`)**: exact modular decoding of
   `u : Fin (oneShotPairMod q)` into a `K`-permissible pair of orderings of `(T_A, T_B)`, with
   coordinatewise anti-concentration bounds (`card_pairedBlockOrderings_fst_sum_eq_le`,
   `card_pairedBlockOrderings_snd_sum_eq_le`).

## Main declarations

* `Papers.arxiv_2602_19989.oneShotBlockSet`,
  `Papers.arxiv_2602_19989.card_oneShotBlockSet`,
  `Papers.arxiv_2602_19989.oneShotBlockSet_disjoint`,
  `Papers.arxiv_2602_19989.sum_partsOfBlock_oneShotBlockSet`: realized quarter-block sets.
* `Papers.arxiv_2602_19989.pairedBlockOrderings`,
  `Papers.arxiv_2602_19989.pairedBlockOrderings_isPermissiblePair`,
  `Papers.arxiv_2602_19989.pairedBlockOrderings_ordering`,
  `Papers.arxiv_2602_19989.card_pairedBlockOrderings_fst_sum_eq_le`,
  `Papers.arxiv_2602_19989.card_pairedBlockOrderings_snd_sum_eq_le`: decoded pair orderings and
  anti-concentration bounds.

## Source correspondence

* Section 2.3 of
  `new.tex` (`arXiv:2602.19989v1`).

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

/-! ### 1. Realized Quarter Block Sets (`2 ≤ s`) -/

/-- Canonical balanced 4-partition of `D_ℓ` fallback when a raw coordinate falls outside
`balancedQuadPartitions`. -/
private noncomputable def safeBalancedSplit {G : Type*} [DecidableEq G] (D : Finset G)
    (hD4 : 4 ∣ #D) (f : D → Fin 4) : D → Fin 4 := by
  classical
  exact if f ∈ D.balancedQuadPartitions then f
    else Classical.choose (Finset.balancedQuadPartitions_nonempty hD4)

private lemma safeBalancedSplit_mem {G : Type*} [DecidableEq G] (D : Finset G) (hD4 : 4 ∣ #D)
    (f : D → Fin 4) : safeBalancedSplit D hD4 f ∈ D.balancedQuadPartitions := by
  classical
  dsimp only [safeBalancedSplit]
  split_ifs with h
  · exact h
  · exact Classical.choose_spec (Finset.balancedQuadPartitions_nonempty hD4)

private noncomputable def oneShotBlockSetOf {G : Type*} [DecidableEq G] {s m q : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (ℓ : Fin s) (k : Fin 4) :
    Finset G :=
  if h0 : ℓ.1 = 0 then
    permBlockSet hq e₀ (ω .head).raw.down k
  else if hlast : ℓ.1 = s - 1 then
    permBlockSet hq e_last (ω .tail).raw.down k
  else
    let ℓ_mid : Fin (s - 2) := ⟨ℓ.1 - 1, by have := ℓ.2; omega⟩
    let D_mid := D (splitBlockFin ℓ_mid)
    have hD_eq : D ℓ = D_mid :=
      congrArg D (Fin.ext (by rw [splitBlockFin_val]; dsimp only [ℓ_mid]; omega))
    splitBlockSet D_mid
      (safeBalancedSplit D_mid (hD_eq ▸ hD4 ℓ) (ω (.split ℓ_mid)).raw) k

/-- The realized quarter subset `T_idx` (`idx : Fin (4 * s)`) at sample `ω` (`2 ≤ s`). -/
noncomputable def oneShotBlockSet {G : Type*} [DecidableEq G] {s m q : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (idx : Fin (4 * s)) :
    Finset G :=
  oneShotBlockSetOf hq hs hD4 e₀ e_last ω (blockOfIdx idx) (quarterOfIdx idx)

theorem oneShotBlockSet_eq_of_eq {G : Type*} [DecidableEq G] {s m q : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    {ω₁ ω₂ : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v} (idx : Fin (4 * s))
    (heq : ω₁ (coordOfBlock hs (blockOfIdx idx)) = ω₂ (coordOfBlock hs (blockOfIdx idx))) :
    oneShotBlockSet hq hs hD4 e₀ e_last ω₁ idx = oneShotBlockSet hq hs hD4 e₀ e_last ω₂ idx := by
  dsimp only [oneShotBlockSet, oneShotBlockSetOf]
  set ℓ := blockOfIdx idx
  split_ifs with h0 hlast
  · have hc : coordOfBlock hs ℓ = .head := by rw [coordOfBlock_def, dite_eq_left h0]
    rw [hc] at heq
    rw [heq]
  · have hc : coordOfBlock hs ℓ = .tail := by
      rw [coordOfBlock_def, dite_eq_right h0, dite_eq_left hlast]
    rw [hc] at heq
    rw [heq]
  · have hc := coordOfBlock_split hs h0 hlast
    rw [hc] at heq
    rw [heq]

theorem oneShotBlockSet_subset {G : Type*} [DecidableEq G] {s m q : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (idx : Fin (4 * s)) :
    oneShotBlockSet hq hs hD4 e₀ e_last ω idx ⊆ D (blockOfIdx idx) := by
  dsimp only [oneShotBlockSet, oneShotBlockSetOf]
  split_ifs with h0 hlast
  · intro x hx
    have hsub := permBlockSet_subset hq e₀ (ω .head).raw.down (quarterOfIdx idx) hx
    have hℓ : (⟨0, by omega⟩ : Fin s) = blockOfIdx idx := Fin.ext h0.symm
    rwa [← hℓ]
  · intro x hx
    have hsub := permBlockSet_subset hq e_last (ω .tail).raw.down (quarterOfIdx idx) hx
    have hℓ : (⟨s - 1, by omega⟩ : Fin s) = blockOfIdx idx := Fin.ext hlast.symm
    rwa [← hℓ]
  · intro x hx
    have hℓ : splitBlockFin (⟨(blockOfIdx idx).1 - 1,
        by have := (blockOfIdx idx).2; omega⟩ : Fin (s - 2)) = blockOfIdx idx :=
      Fin.ext (by simp only [splitBlockFin_val]; omega)
    have hsub := splitBlockSet_subset _ _ (quarterOfIdx idx) hx
    rw [hℓ] at hsub
    exact hsub

theorem card_oneShotBlockSet {G : Type*} [DecidableEq G] {s m q : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (idx : Fin (4 * s)) :
    #(oneShotBlockSet hq hs (fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩) e₀ e_last ω idx) = q := by
  dsimp only [oneShotBlockSet, oneShotBlockSetOf]
  split_ifs with h0 hlast
  · exact card_permBlockSet hq e₀ (ω .head).raw.down (quarterOfIdx idx)
  · exact card_permBlockSet hq e_last (ω .tail).raw.down (quarterOfIdx idx)
  · exact card_splitBlockSet (hD_card _ |>.trans hq) (safeBalancedSplit_mem _ _ _) _

theorem oneShotBlockSet_disjoint_of_same_block {G : Type*} [DecidableEq G] {s m q : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)
    {idx₁ idx₂ : Fin (4 * s)} (hb : blockOfIdx idx₁ = blockOfIdx idx₂) (hne : idx₁ ≠ idx₂) :
    Disjoint (oneShotBlockSet hq hs hD4 e₀ e_last ω idx₁)
      (oneShotBlockSet hq hs hD4 e₀ e_last ω idx₂) := by
  have hq_ne : quarterOfIdx idx₁ ≠ quarterOfIdx idx₂ := fun hq_eq ↦ hne (by
    rw [← idxOfBlockQuarter_block_quarter idx₁, ← idxOfBlockQuarter_block_quarter idx₂, hb, hq_eq])
  dsimp only [oneShotBlockSet]
  rw [hb]
  dsimp only [oneShotBlockSetOf]
  split_ifs with h0 hlast
  · exact permBlockSet_disjoint hq e₀ (ω .head).raw.down hq_ne
  · exact permBlockSet_disjoint hq e_last (ω .tail).raw.down hq_ne
  · exact splitBlockSet_disjoint (G := G) _ _ hq_ne

theorem oneShotBlockSet_disjoint {G : Type*} [DecidableEq G] {s m q : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (hD_pair : Pairwise fun ℓ₁ ℓ₂ : Fin s ↦ Disjoint (D ℓ₁) (D ℓ₂))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) :
    Pairwise fun idx₁ idx₂ : Fin (4 * s) ↦
      Disjoint (oneShotBlockSet hq hs hD4 e₀ e_last ω idx₁)
        (oneShotBlockSet hq hs hD4 e₀ e_last ω idx₂) := by
  intro idx₁ idx₂ hne
  by_cases hb : blockOfIdx idx₁ = blockOfIdx idx₂
  · exact oneShotBlockSet_disjoint_of_same_block hq hs hD4 e₀ e_last ω hb hne
  · exact Finset.disjoint_of_subset_left (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx₁)
      (Finset.disjoint_of_subset_right (oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx₂)
        (hD_pair hb))

theorem biUnion_partsOfBlock_oneShotBlockSet {G : Type*} [DecidableEq G] {s m q : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s) (hD_card : ∀ ℓ : Fin s, #(D ℓ) = m)
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (ℓ : Fin s) :
    let hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ) := fun ℓ ↦ ⟨q, by rw [hD_card ℓ, hq]⟩
    (partsOfBlock ℓ).biUnion (oneShotBlockSet hq hs hD4 e₀ e_last ω) = D ℓ := by
  intro hD4
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨idx, hidx, hxT⟩
    have hb := (mem_partsOfBlock_iff ℓ idx).mp hidx
    exact hb ▸ oneShotBlockSet_subset hq hs hD4 e₀ e_last ω idx hxT
  · rw [Finset.card_biUnion]
    · have hterm : ∀ idx ∈ partsOfBlock ℓ,
          #(oneShotBlockSet hq hs hD4 e₀ e_last ω idx) = q :=
        fun idx _ ↦ card_oneShotBlockSet hq hs hD_card e₀ e_last ω idx
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_partsOfBlock, smul_eq_mul,
        hD_card ℓ, hq]
    · intro idx₁ h₁ idx₂ h₂ hne
      have hb : blockOfIdx idx₁ = blockOfIdx idx₂ :=
        (mem_partsOfBlock_iff ℓ idx₁).mp h₁ |>.trans ((mem_partsOfBlock_iff ℓ idx₂).mp h₂).symm
      exact oneShotBlockSet_disjoint_of_same_block hq hs hD4 e₀ e_last ω hb hne

/-- Sum of block-set sums over `partsOfBlock ℓ` equals `∑ x ∈ D ℓ, x`. -/
theorem sum_partsOfBlock_oneShotBlockSet {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {s m q : ℕ} (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s)
    (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v) (ℓ : Fin s) :
    ∑ idx ∈ partsOfBlock ℓ, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x =
      ∑ d ∈ D ℓ, d := by
  have hbij : ∑ idx ∈ partsOfBlock ℓ, ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω idx, x =
      ∑ k : Fin 4,
        ∑ x ∈ oneShotBlockSet hq hs hD4 e₀ e_last ω (idxOfBlockQuarter ℓ k), x := by
    refine Finset.sum_bij (fun idx _ ↦ quarterOfIdx idx) (fun _ _ ↦ Finset.mem_univ _)
      (fun idx₁ h₁ idx₂ h₂ hEq ↦ by
        have hb : blockOfIdx idx₁ = blockOfIdx idx₂ :=
          (mem_partsOfBlock_iff ℓ idx₁).mp h₁ |>.trans ((mem_partsOfBlock_iff ℓ idx₂).mp h₂).symm
        rw [← idxOfBlockQuarter_block_quarter idx₁, ← idxOfBlockQuarter_block_quarter idx₂,
          hb, hEq])
      (fun k _ ↦ ⟨idxOfBlockQuarter ℓ k,
        (mem_partsOfBlock_iff ℓ _).mpr (blockOfIdx_idxOfBlockQuarter ℓ k),
        quarterOfIdx_idxOfBlockQuarter ℓ k⟩)
      (fun idx hidx ↦ by
        have hb := (mem_partsOfBlock_iff ℓ idx).mp hidx
        have hidx_eq : idx = idxOfBlockQuarter ℓ (quarterOfIdx idx) := by
          rw [← hb, idxOfBlockQuarter_block_quarter]
        congr 2)
  rw [hbij]
  have hsub_gen : ∀ k : Fin 4,
      oneShotBlockSet hq hs hD4 e₀ e_last ω (idxOfBlockQuarter ℓ k) =
        oneShotBlockSetOf hq hs hD4 e₀ e_last ω ℓ k := by
    intro k
    dsimp only [oneShotBlockSet]
    rw [blockOfIdx_idxOfBlockQuarter, quarterOfIdx_idxOfBlockQuarter]
  simp_rw [hsub_gen]
  dsimp only [oneShotBlockSetOf]
  by_cases h0 : ℓ.1 = 0
  · simp_rw [dite_eq_left h0]
    have hℓ : D ℓ = D ⟨0, by omega⟩ := congrArg D (Fin.ext h0)
    rw [hℓ, sum_permBlockSet_univ hq e₀ (ω .head).raw.down]
  · simp_rw [dite_eq_right h0]
    by_cases hlast : ℓ.1 = s - 1
    · simp_rw [dite_eq_left hlast]
      have hℓ : D ℓ = D ⟨s - 1, by omega⟩ := congrArg D (Fin.ext hlast)
      rw [hℓ, sum_permBlockSet_univ hq e_last (ω .tail).raw.down]
    · simp_rw [dite_eq_right hlast]
      let ℓ_mid : Fin (s - 2) := ⟨ℓ.1 - 1, by have := ℓ.2; omega⟩
      let D_mid := D (splitBlockFin ℓ_mid)
      have hℓ_eq : splitBlockFin ℓ_mid = ℓ :=
        Fin.ext (by rw [splitBlockFin_val]; dsimp only [ℓ_mid]; omega)
      have hD_eq : D ℓ = D_mid := congrArg D hℓ_eq.symm
      rw [sum_splitBlockSet_univ D_mid _, ← hD_eq]

theorem oneShotBlockSet_blockZero {G : Type*} [DecidableEq G] {s m q : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)
    {idx : Fin (4 * s)} (hb : blockOfIdx idx = ⟨0, by omega⟩) :
    oneShotBlockSet hq hs hD4 e₀ e_last ω idx =
      permBlockSet hq e₀ (ω .head).raw.down (quarterOfIdx idx) := by
  dsimp only [oneShotBlockSet, oneShotBlockSetOf]
  rw [dite_eq_left (congrArg Fin.val hb)]

theorem oneShotBlockSet_blockLast {G : Type*} [DecidableEq G] {s m q : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)
    {idx : Fin (4 * s)} (hb : blockOfIdx idx = ⟨s - 1, by omega⟩) :
    oneShotBlockSet hq hs hD4 e₀ e_last ω idx =
      permBlockSet hq e_last (ω .tail).raw.down (quarterOfIdx idx) := by
  dsimp only [oneShotBlockSet, oneShotBlockSetOf]
  have h0 : (blockOfIdx idx).1 ≠ 0 := by rw [hb]; dsimp; omega
  rw [dite_eq_right h0, dite_eq_left (congrArg Fin.val hb)]

private lemma splitBlockSet_safeBalancedSplit_eq {G : Type*} [DecidableEq G]
    (D : Finset G) (hD4 : 4 ∣ #D) (f : D → Fin 4) (hf : f ∈ D.balancedQuadPartitions)
    (k : Fin 4) :
    splitBlockSet D (safeBalancedSplit D hD4 f) k = splitBlockSet D f k := by
  classical
  dsimp only [safeBalancedSplit]
  rw [ite_eq_left hf]

private lemma splitBlockSet_congr_mid {G : Type*} [DecidableEq G] {s m q : ℕ}
    (D : Fin s → Finset G) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)
    {ℓ₁ ℓ₂ : Fin (s - 2)} (hℓ : ℓ₁ = ℓ₂) (hdiv : 4 ∣ #(D (splitBlockFin ℓ₁)))
    (k : Fin 4) :
    splitBlockSet (D (splitBlockFin ℓ₁))
      (safeBalancedSplit (D (splitBlockFin ℓ₁)) hdiv (ω (.split ℓ₁)).raw) k =
    splitBlockSet (D (splitBlockFin ℓ₂))
      (safeBalancedSplit (D (splitBlockFin ℓ₂)) (hD4 (splitBlockFin ℓ₂)) (ω (.split ℓ₂)).raw)
      k := by
  subst hℓ
  rfl

theorem oneShotBlockSet_split_of_mem {G : Type*} [DecidableEq G] {s m q : ℕ} (hq : m = 4 * q)
    {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    (ω : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v)
    (ℓ₀ : Fin (s - 2)) (k : Fin 4)
    (hmem : (ω (.split ℓ₀)).raw ∈ (D (splitBlockFin ℓ₀)).balancedQuadPartitions) :
    oneShotBlockSet hq hs hD4 e₀ e_last ω (idxOfBlockQuarter (splitBlockFin ℓ₀) k) =
      splitBlockSet (D (splitBlockFin ℓ₀)) (ω (.split ℓ₀)).raw k := by
  dsimp only [oneShotBlockSet, oneShotBlockSetOf]
  rw [blockOfIdx_idxOfBlockQuarter, quarterOfIdx_idxOfBlockQuarter]
  have h0 : (splitBlockFin ℓ₀).1 ≠ 0 := by rw [splitBlockFin_val]; omega
  have hlast : (splitBlockFin ℓ₀).1 ≠ s - 1 := by
    have := ℓ₀.2; rw [splitBlockFin_val]; omega
  rw [dite_eq_right h0, dite_eq_right hlast]
  have hℓ_eq : (⟨(splitBlockFin ℓ₀).1 - 1,
      by have := ℓ₀.2; rw [splitBlockFin_val]; omega⟩ : Fin (s - 2)) = ℓ₀ :=
    Fin.ext (by simp only [splitBlockFin_val]; omega)
  rw [splitBlockSet_congr_mid D hD4 ω hℓ_eq _ k,
    splitBlockSet_safeBalancedSplit_eq _ _ _ hmem k]

theorem oneShotBlockSet_eq_of_eqOn_compl_quarterZero {G : Type*} [DecidableEq G] {s m q : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    {ω₁ ω₂ : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v}
    {idx : Fin (4 * s)} (hidx : idx.1 ≠ 0) (heq_other : ∀ v, v ≠ .head → ω₁ v = ω₂ v)
    (heq_head : ∀ j : Fin m, q ≤ j.1 → (ω₁ .head).raw.down j = (ω₂ .head).raw.down j) :
    oneShotBlockSet hq hs hD4 e₀ e_last ω₁ idx = oneShotBlockSet hq hs hD4 e₀ e_last ω₂ idx := by
  by_cases hb0 : blockOfIdx idx = ⟨0, by omega⟩
  · have hq0 : quarterOfIdx idx ≠ 0 := fun hq_eq ↦ hidx (by
      have h1 : idx = idxOfBlockQuarter ⟨0, by omega⟩ 0 := by
        rw [← hb0, ← hq_eq, idxOfBlockQuarter_block_quarter]
      rw [h1, idxOfBlockQuarter_zero_zero (by omega)])
    rw [oneShotBlockSet_blockZero hq hs hD4 e₀ e_last ω₁ hb0,
      oneShotBlockSet_blockZero hq hs hD4 e₀ e_last ω₂ hb0]
    ext x
    simp only [mem_permBlockSet_iff, mem_quarterFin_iff]
    constructor <;> rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩ <;> refine ⟨j, ⟨hj1, hj2⟩, ?_⟩
    · have hq1 : 1 ≤ (quarterOfIdx idx).1 := Nat.pos_of_ne_zero fun h ↦ hq0 (Fin.ext h)
      have hle : q ≤ j.1 := le_trans (Nat.le_mul_of_pos_left q hq1) hj1
      rw [heq_head ⟨j.1, by omega⟩ hle]
    · have hq1 : 1 ≤ (quarterOfIdx idx).1 := Nat.pos_of_ne_zero fun h ↦ hq0 (Fin.ext h)
      have hle : q ≤ j.1 := le_trans (Nat.le_mul_of_pos_left q hq1) hj1
      rw [heq_head ⟨j.1, by omega⟩ hle]
  · refine oneShotBlockSet_eq_of_eq hq hs hD4 e₀ e_last idx (heq_other _ fun hc ↦ hb0 ?_)
    exact coordOfBlock_injective hs (hc.trans (coordOfBlock_head hs).symm)

theorem oneShotBlockSet_eq_of_eqOn_compl_quarterThree {G : Type*} [DecidableEq G] {s m q : ℕ}
    (hq : m = 4 * q) {D : Fin s → Finset G} (hs : 2 ≤ s) (hD4 : ∀ ℓ : Fin s, 4 ∣ #(D ℓ))
    (e₀ : Fin m ≃ D ⟨0, by omega⟩) (e_last : Fin m ≃ D ⟨s - 1, by omega⟩)
    {ω₁ ω₂ : ∀ v : OneShotCoord s, CoordVal D m (oneShotPairMod q) v}
    {idx : Fin (4 * s)} (hidx : idx.1 ≠ 4 * s - 1) (heq_other : ∀ v, v ≠ .tail → ω₁ v = ω₂ v)
    (heq_tail : ∀ j : Fin m, j.1 < 3 * q → (ω₁ .tail).raw.down j = (ω₂ .tail).raw.down j) :
    oneShotBlockSet hq hs hD4 e₀ e_last ω₁ idx = oneShotBlockSet hq hs hD4 e₀ e_last ω₂ idx := by
  by_cases hbL : blockOfIdx idx = ⟨s - 1, by omega⟩
  · have hq3 : quarterOfIdx idx ≠ 3 := fun hq_eq ↦ hidx (by
      have h1 : idx = idxOfBlockQuarter ⟨s - 1, by omega⟩ 3 := by
        rw [← hbL, ← hq_eq, idxOfBlockQuarter_block_quarter]
      rw [h1, idxOfBlockQuarter_last_three (by omega)])
    rw [oneShotBlockSet_blockLast hq hs hD4 e₀ e_last ω₁ hbL,
      oneShotBlockSet_blockLast hq hs hD4 e₀ e_last ω₂ hbL]
    ext x
    simp only [mem_permBlockSet_iff, mem_quarterFin_iff]
    constructor <;> rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩ <;> refine ⟨j, ⟨hj1, hj2⟩, ?_⟩
    · have hq_le3 : (quarterOfIdx idx).1 + 1 ≤ 3 := by have := (quarterOfIdx idx).2; omega
      have hlt : j.1 < 3 * q := lt_of_lt_of_le hj2 (Nat.mul_le_mul_right q hq_le3)
      rw [heq_tail ⟨j.1, by omega⟩ hlt]
    · have hq_le3 : (quarterOfIdx idx).1 + 1 ≤ 3 := by have := (quarterOfIdx idx).2; omega
      have hlt : j.1 < 3 * q := lt_of_lt_of_le hj2 (Nat.mul_le_mul_right q hq_le3)
      rw [heq_tail ⟨j.1, by omega⟩ hlt]
  · refine oneShotBlockSet_eq_of_eq hq hs hD4 e₀ e_last idx (heq_other _ fun hc ↦ hbL ?_)
    exact coordOfBlock_injective hs (hc.trans (coordOfBlock_tail hs).symm)

/-! ### 2. Paired Block Orderings and Pairwise Anti-Concentration -/

/-- Deterministic decoding of `u : Fin (oneShotPairMod q)` into a `K`-permissible pair of
length-`q` orderings on `(T_A, T_B)`. -/
noncomputable def pairedBlockOrderings {G : Type*} [AddCommGroup G] [DecidableEq G] {q K : ℕ}
    (T_A T_B : Finset G) (hA : #T_A = q) (hB : #T_B = q)
    (hTA : AddDissociated (T_A : Set G)) (hTB : AddDissociated (T_B : Set G))
    (hKq : 4 * K ≤ q) (u : Fin (oneShotPairMod q)) : (Fin q → G) × (Fin q → G) := by
  classical
  let Good := permissiblePairsFinset T_A T_B hA hB K
  have hGood_pos : 0 < #Good := (card_permissiblePairsFinset_bounds hKq hTA hTB hA hB).1
  let g := Good.equivFin.symm ⟨u.1 % #Good, Nat.mod_lt u.1 hGood_pos⟩
  let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
  let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
  exact (fun i ↦ (e_A (g.1.1 i)).1, fun j ↦ (e_B (g.1.2 j)).1)

theorem pairedBlockOrderings_isPermissiblePair {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q K : ℕ} (T_A T_B : Finset G) (hA : #T_A = q) (hB : #T_B = q)
    (hTA : AddDissociated (T_A : Set G)) (hTB : AddDissociated (T_B : Set G))
    (hKq : 4 * K ≤ q) (u : Fin (oneShotPairMod q)) :
    let p := pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u
    IsPermissiblePair K p.1 p.2 := by
  classical
  dsimp only [pairedBlockOrderings]
  let Good := permissiblePairsFinset T_A T_B hA hB K
  have hGood_pos : 0 < #Good := (card_permissiblePairsFinset_bounds hKq hTA hTB hA hB).1
  let g := Good.equivFin.symm ⟨u.1 % #Good, Nat.mod_lt u.1 hGood_pos⟩
  exact (mem_permissiblePairsFinset_iff hA hB K g.1).mp g.2

theorem pairedBlockOrderings_ordering {G : Type*} [AddCommGroup G] [DecidableEq G] {q K : ℕ}
    (T_A T_B : Finset G) (hA : #T_A = q) (hB : #T_B = q)
    (hTA : AddDissociated (T_A : Set G)) (hTB : AddDissociated (T_B : Set G))
    (hKq : 4 * K ≤ q) (u : Fin (oneShotPairMod q)) :
    let p := pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u
    (Function.Injective p.1 ∧ (∀ i, p.1 i ∈ T_A) ∧ ∑ i, p.1 i = ∑ x ∈ T_A, x) ∧
    (Function.Injective p.2 ∧ (∀ j, p.2 j ∈ T_B) ∧ ∑ j, p.2 j = ∑ x ∈ T_B, x) := by
  classical
  dsimp only [pairedBlockOrderings]
  let Good := permissiblePairsFinset T_A T_B hA hB K
  have hGood_pos : 0 < #Good := (card_permissiblePairsFinset_bounds hKq hTA hTB hA hB).1
  let g := Good.equivFin.symm ⟨u.1 % #Good, Nat.mod_lt u.1 hGood_pos⟩
  let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
  let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
  have hinjA : Function.Injective (fun i ↦ (e_A (g.1.1 i)).1) := fun i₁ i₂ hEq ↦
    g.1.1.injective (e_A.injective (Subtype.ext hEq))
  have hinjB : Function.Injective (fun j ↦ (e_B (g.1.2 j)).1) := fun j₁ j₂ hEq ↦
    g.1.2.injective (e_B.injective (Subtype.ext hEq))
  have himgA : Finset.univ.image (fun i ↦ (e_A (g.1.1 i)).1) = T_A := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (e_A _).2) ?_
    rw [Finset.card_image_of_injective _ hinjA, Finset.card_univ, Fintype.card_fin, hA]
  have himgB : Finset.univ.image (fun j ↦ (e_B (g.1.2 j)).1) = T_B := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (e_B _).2) ?_
    rw [Finset.card_image_of_injective _ hinjB, Finset.card_univ, Fintype.card_fin, hB]
  refine ⟨⟨hinjA, fun i ↦ (e_A _).2, ?_⟩, ⟨hinjB, fun j ↦ (e_B _).2, ?_⟩⟩
  · conv_rhs => rw [← himgA]
    exact (Finset.sum_image (f := id) fun i₁ _ i₂ _ hEq ↦ hinjA hEq).symm
  · conv_rhs => rw [← himgB]
    exact (Finset.sum_image (f := id) fun j₁ _ j₂ _ hEq ↦ hinjB hEq).symm

theorem pairedBlockOrderings_congr {G : Type*} [AddCommGroup G] [DecidableEq G] {q K : ℕ}
    {T_A₁ T_A₂ T_B₁ T_B₂ : Finset G} (hTA_eq : T_A₁ = T_A₂) (hTB_eq : T_B₁ = T_B₂)
    (hA₁ : #T_A₁ = q) (hA₂ : #T_A₂ = q) (hB₁ : #T_B₁ = q) (hB₂ : #T_B₂ = q)
    (hTA₁ : AddDissociated (T_A₁ : Set G)) (hTA₂ : AddDissociated (T_A₂ : Set G))
    (hTB₁ : AddDissociated (T_B₁ : Set G)) (hTB₂ : AddDissociated (T_B₂ : Set G))
    (hKq : 4 * K ≤ q) {u₁ u₂ : Fin (oneShotPairMod q)} (hu : u₁ = u₂) :
    pairedBlockOrderings T_A₁ T_B₁ hA₁ hB₁ hTA₁ hTB₁ hKq u₁ =
      pairedBlockOrderings T_A₂ T_B₂ hA₂ hB₂ hTA₂ hTB₂ hKq u₂ := by
  subst hTA_eq hTB_eq hu
  rfl

private lemma card_pairedBlockOrderings_filter_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q K : ℕ} (hKq : 4 * K ≤ q) {T_A T_B : Finset G} (hA : #T_A = q) (hB : #T_B = q)
    (hTA : AddDissociated (T_A : Set G)) (hTB : AddDissociated (T_B : Set G))
    (P : (Fin q → G) × (Fin q → G) → Prop) [DecidablePred P]
    {m : ℕ} (hm : #(Finset.univ.filter (fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
        let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
        let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
        P (fun i ↦ (e_A (π.1 i)).1, fun j ↦ (e_B (π.2 j)).1))) * m ≤
      Nat.factorial q * Nat.factorial q) :
    #(Finset.univ.filter (fun u : Fin (oneShotPairMod q) ↦
        P (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u))) * m ≤
      2 * oneShotPairMod q := by
  classical
  let Good := permissiblePairsFinset T_A T_B hA hB K
  have hbounds := card_permissiblePairsFinset_bounds hKq hTA hTB hA hB
  let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
  let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
  let gOf : Fin #Good → (Fin q → G) × (Fin q → G) := fun i ↦
    let g := Good.equivFin.symm i
    (fun r ↦ (e_A (g.1.1 r)).1, fun s ↦ (e_B (g.1.2 s)).1)
  have hmod := card_mod_filter_eq hbounds.1 hbounds.2.1 gOf P
  have hfilter_eq : Finset.univ.filter (fun u : Fin (oneShotPairMod q) ↦
      P (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u)) =
      Finset.univ.filter (fun u : Fin (oneShotPairMod q) ↦
        P (gOf ⟨u.1 % #Good, Nat.mod_lt u.1 hbounds.1⟩)) := by
    refine Finset.ext fun u ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hbij : #(Finset.univ.filter fun i : Fin #Good ↦ P (gOf i)) =
      #(Good.filter fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
        P (fun i ↦ (e_A (π.1 i)).1, fun j ↦ (e_B (π.2 j)).1)) := by
    refine Finset.card_bij (fun i _ ↦ (Good.equivFin.symm i).1)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨(Good.equivFin.symm i).2, (Finset.mem_filter.mp hi).2⟩)
      (fun i₁ _ i₂ _ hEq ↦ Good.equivFin.symm.injective (Subtype.ext hEq))
      (fun π hπ ↦ ⟨Good.equivFin ⟨π, (Finset.mem_filter.mp hπ).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [gOf] using (Finset.mem_filter.mp hπ).2⟩, by simp⟩)
  have hsub : #(Good.filter fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
      P (fun i ↦ (e_A (π.1 i)).1, fun j ↦ (e_B (π.2 j)).1)) ≤
      #(Finset.univ.filter fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
        P (fun i ↦ (e_A (π.1 i)).1, fun j ↦ (e_B (π.2 j)).1)) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ Good))
  rw [hfilter_eq, hmod, hbij]
  calc
    (oneShotPairMod q / #Good * #(Good.filter fun π ↦
        P (fun i ↦ (e_A (π.1 i)).1, fun j ↦ (e_B (π.2 j)).1))) * m
      = (oneShotPairMod q / #Good) * (#(Good.filter fun π ↦
          P (fun i ↦ (e_A (π.1 i)).1, fun j ↦ (e_B (π.2 j)).1)) * m) := by ring
    _ ≤ (oneShotPairMod q / #Good) * (Nat.factorial q * Nat.factorial q) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right m hsub).trans hm)
    _ ≤ (oneShotPairMod q / #Good) * (2 * #Good) := Nat.mul_le_mul_left _ hbounds.2.2
    _ = 2 * ((oneShotPairMod q / #Good) * #Good) := by ring
    _ = 2 * oneShotPairMod q := by rw [Nat.div_mul_cancel hbounds.2.1]

theorem card_pairedBlockOrderings_fst_sum_eq_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q K : ℕ} (hKq : 4 * K ≤ q) {T_A T_B : Finset G} (hA : #T_A = q) (hB : #T_B = q)
    (hTA : AddDissociated (T_A : Set G)) (hTB : AddDissociated (T_B : Set G))
    (S : Finset (Fin q)) (x : G) :
    #(Finset.univ.filter (fun u : Fin (oneShotPairMod q) ↦
        ∑ i ∈ S, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u).1 i = x)) *
        Nat.choose q #S ≤ 2 * oneShotPairMod q := by
  classical
  refine card_pairedBlockOrderings_filter_le hKq hA hB hTA hTB
    (fun p ↦ ∑ i ∈ S, p.1 i = x) ?_
  let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
  let F := Finset.univ.filter (fun π₁ : Equiv.Perm (Fin q) ↦ ∑ i ∈ S, (e_A (π₁ i)).1 = x)
  have hprod : Finset.univ.filter (fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
      ∑ i ∈ S, (e_A (π.1 i)).1 = x) = F ×ˢ Finset.univ := by
    ext π
    simp [F]
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc
    (#F * Nat.factorial q) * Nat.choose q #S
      = (#F * Nat.choose q #S) * Nat.factorial q := by ring
    _ ≤ Nat.factorial q * Nat.factorial q :=
        Nat.mul_le_mul_right _ (card_perm_subset_sum_eq_le hTA e_A S x)

theorem card_pairedBlockOrderings_snd_sum_eq_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q K : ℕ} (hKq : 4 * K ≤ q) {T_A T_B : Finset G} (hA : #T_A = q) (hB : #T_B = q)
    (hTA : AddDissociated (T_A : Set G)) (hTB : AddDissociated (T_B : Set G))
    (S : Finset (Fin q)) (x : G) :
    #(Finset.univ.filter (fun u : Fin (oneShotPairMod q) ↦
        ∑ j ∈ S, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u).2 j = x)) *
        Nat.choose q #S ≤ 2 * oneShotPairMod q := by
  classical
  refine card_pairedBlockOrderings_filter_le hKq hA hB hTA hTB
    (fun p ↦ ∑ j ∈ S, p.2 j = x) ?_
  let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
  let F := Finset.univ.filter (fun π₂ : Equiv.Perm (Fin q) ↦ ∑ j ∈ S, (e_B (π₂ j)).1 = x)
  have hprod : Finset.univ.filter (fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
      ∑ j ∈ S, (e_B (π.2 j)).1 = x) = Finset.univ ×ˢ F := by
    ext π
    simp [F]
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc
    (Nat.factorial q * #F) * Nat.choose q #S
      = Nat.factorial q * (#F * Nat.choose q #S) := by ring
    _ ≤ Nat.factorial q * Nat.factorial q :=
        Nat.mul_le_mul_left _ (card_perm_subset_sum_eq_le hTB e_B S x)

theorem card_pairedBlockOrderings_pair_sum_eq_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q K : ℕ} (hKq : 4 * K ≤ q) {T_A T_B : Finset G} (hA : #T_A = q) (hB : #T_B = q)
    (hTA : AddDissociated (T_A : Set G)) (hTB : AddDissociated (T_B : Set G))
    (S₁ S₂ : Finset (Fin q)) (x : G) :
    #(Finset.univ.filter (fun u : Fin (oneShotPairMod q) ↦
        ∑ i ∈ S₁, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u).1 i +
          ∑ j ∈ S₂, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u).2 j = x)) *
        Nat.choose q #S₁ ≤ 2 * oneShotPairMod q ∧
    #(Finset.univ.filter (fun u : Fin (oneShotPairMod q) ↦
        ∑ i ∈ S₁, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u).1 i +
          ∑ j ∈ S₂, (pairedBlockOrderings T_A T_B hA hB hTA hTB hKq u).2 j = x)) *
        Nat.choose q #S₂ ≤ 2 * oneShotPairMod q := by
  classical
  let P : (Fin q → G) × (Fin q → G) → Prop := fun p ↦
    ∑ i ∈ S₁, p.1 i + ∑ j ∈ S₂, p.2 j = x
  refine ⟨card_pairedBlockOrderings_filter_le hKq hA hB hTA hTB P ?_,
      card_pairedBlockOrderings_filter_le hKq hA hB hTA hTB P ?_⟩
  · let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
    let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
    rw [Finset.card_filter, Fintype.sum_prod_type_right, Finset.sum_mul]
    dsimp only [P]
    calc
      ∑ π₂ : Equiv.Perm (Fin q),
          (∑ π₁ : Equiv.Perm (Fin q), if ∑ i ∈ S₁, (e_A (π₁ i)).1 +
              ∑ j ∈ S₂, (e_B (π₂ j)).1 = x then 1 else 0) * Nat.choose q #S₁
        ≤ ∑ _π₂ : Equiv.Perm (Fin q), Nat.factorial q := by
          refine Finset.sum_le_sum fun π₂ _ ↦ ?_
          have hrew : (∑ π₁ : Equiv.Perm (Fin q),
              if ∑ i ∈ S₁, (e_A (π₁ i)).1 + ∑ j ∈ S₂, (e_B (π₂ j)).1 = x then 1 else 0) =
              #(Finset.univ.filter fun π₁ : Equiv.Perm (Fin q) ↦
                ∑ i ∈ S₁, (e_A (π₁ i)).1 = x - ∑ j ∈ S₂, (e_B (π₂ j)).1) := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun π₁ _ ↦ ?_
            simp only [eq_sub_iff_add_eq]
          rw [hrew]
          exact card_perm_subset_sum_eq_le hTA e_A S₁ _
      _ = Nat.factorial q * Nat.factorial q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul]
  · let e_A : Fin q ≃ T_A := (finCongr hA.symm).trans T_A.equivFin.symm
    let e_B : Fin q ≃ T_B := (finCongr hB.symm).trans T_B.equivFin.symm
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul]
    dsimp only [P]
    calc
      ∑ π₁ : Equiv.Perm (Fin q),
          (∑ π₂ : Equiv.Perm (Fin q), if ∑ i ∈ S₁, (e_A (π₁ i)).1 +
              ∑ j ∈ S₂, (e_B (π₂ j)).1 = x then 1 else 0) * Nat.choose q #S₂
        ≤ ∑ _π₁ : Equiv.Perm (Fin q), Nat.factorial q := by
          refine Finset.sum_le_sum fun π₁ _ ↦ ?_
          have hrew : (∑ π₂ : Equiv.Perm (Fin q),
              if ∑ i ∈ S₁, (e_A (π₁ i)).1 + ∑ j ∈ S₂, (e_B (π₂ j)).1 = x then 1 else 0) =
              #(Finset.univ.filter fun π₂ : Equiv.Perm (Fin q) ↦
                ∑ j ∈ S₂, (e_B (π₂ j)).1 = x - ∑ i ∈ S₁, (e_A (π₁ i)).1) := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun π₂ _ ↦ ?_
            simp only [add_comm (∑ i ∈ S₁, (e_A (π₁ i)).1), eq_sub_iff_add_eq]
          rw [hrew]
          exact card_perm_subset_sum_eq_le hTB e_B S₂ _
      _ = Nat.factorial q * Nat.factorial q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul]

end Papers.arxiv_2602_19989
