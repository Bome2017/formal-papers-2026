module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Salazar, Abraham Duarte, Mauricio G.
   C. Resende, J. Manuel Colmenar, "Metaheuristic algorithms for the induced P-median problem
   with upgrades", arXiv:2602.16170v1, https://arxiv.org/abs/2602.16170v1, DOI:
   https://doi.org/10.1016/j.knosys.2026.115579. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Median Configuration Space, Hamming Distance, and Best-Improving Swap Neighborhood

This module formalizes the combinatorial search space, Hamming distance, swap neighborhood,
and best-improving swap step for the induced *p*-median problem with upgrades from
`IpMU.tex` (`arXiv:2602.16170v1`):

1. **Median configuration space (`MedianConfig`)**: the subtype `{S : Finset V // S.card = p}` of
   `p`-element median subsets of a finite vertex type `V`, with exact cardinality
   `Nat.choose (Fintype.card V) p` (`card_powersetCard_univ`, `card_medianConfig`).
2. **Hamming distance (`medianHammingDist`, `medianHammingDistReal`)**: the normalized symmetric
   difference distance `(S ∆ S').card / 2` (and its real counterpart), symmetry, equal-cardinality
   set-difference identities (`card_sdiff_eq_of_card_eq`, `card_symmDiff_eq_two_mul_sdiff`,
   `medianHammingDist_eq_card_sdiff`), exact coercion equality
   (`coe_medianHammingDist_eq_real`), definiteness (`medianHammingDist_eq_zero_iff`), triangle
   inequality on fixed-size sets (`medianHammingDist_triangle`), and single-swap characterization
   (`medianHammingDist_eq_one_iff`).
3. **Swap neighborhood and best-improving swap (`swapNeighborhood`, `IsSwapLocalMinimum`,
   `bestImprovingSwap`)**: the unit-Hamming-distance neighborhood of `p`-element subsets, symmetry,
   irreflexivity, exact degree `p * (Fintype.card V - p)` (`card_swapNeighborhood`), local
   optimality, and deterministic best-improving swap step minimizing `f` over `swapNeighborhood`.
4. **Concrete `Fin 4`, `p = 2` witness (`swapNeighborhood_fin4_witness`)**: verifies the `6`
   configurations, degree-`4` neighborhood of `{0, 1}`, Hamming distance `2` separation from
   `{2, 3}`, and `bestImprovingSwap` stepping to the unique minimum-objective swap neighbor.

## Main declarations

- `Papers.arxiv_2602_16170.MedianConfig`, `Papers.arxiv_2602_16170.card_powersetCard_univ`,
  `Papers.arxiv_2602_16170.card_medianConfig`.
- `Papers.arxiv_2602_16170.medianHammingDist`, `Papers.arxiv_2602_16170.medianHammingDist_def`,
  `Papers.arxiv_2602_16170.medianHammingDistReal`,
  `Papers.arxiv_2602_16170.medianHammingDistReal_def`,
  `Papers.arxiv_2602_16170.medianHammingDist_self`,
  `Papers.arxiv_2602_16170.medianHammingDistReal_self`,
  `Papers.arxiv_2602_16170.medianHammingDist_comm`,
  `Papers.arxiv_2602_16170.medianHammingDistReal_comm`,
  `Papers.arxiv_2602_16170.card_sdiff_eq_of_card_eq`,
  `Papers.arxiv_2602_16170.card_symmDiff_eq_two_mul_sdiff`,
  `Papers.arxiv_2602_16170.medianHammingDist_eq_card_sdiff`,
  `Papers.arxiv_2602_16170.coe_medianHammingDist_eq_real`,
  `Papers.arxiv_2602_16170.medianHammingDist_eq_zero_iff`,
  `Papers.arxiv_2602_16170.medianHammingDist_triangle`,
  `Papers.arxiv_2602_16170.medianHammingDist_eq_one_iff`.
- `Papers.arxiv_2602_16170.swapNeighborhood`, `Papers.arxiv_2602_16170.swapNeighborhood_def`,
  `Papers.arxiv_2602_16170.mem_swapNeighborhood_iff`,
  `Papers.arxiv_2602_16170.card_of_mem_swapNeighborhood`,
  `Papers.arxiv_2602_16170.swapNeighborhood_symm`,
  `Papers.arxiv_2602_16170.mem_swapNeighborhood_comm`,
  `Papers.arxiv_2602_16170.notMem_swapNeighborhood_self`,
  `Papers.arxiv_2602_16170.card_swapNeighborhood`.
- `Papers.arxiv_2602_16170.IsSwapLocalMinimum`,
  `Papers.arxiv_2602_16170.isSwapLocalMinimum_def`,
  `Papers.arxiv_2602_16170.isSwapLocalMinimum_iff`,
  `Papers.arxiv_2602_16170.exists_min_swapNeighborhood`,
  `Papers.arxiv_2602_16170.bestImprovingSwap`, `Papers.arxiv_2602_16170.bestImprovingSwap_def`,
  `Papers.arxiv_2602_16170.card_bestImprovingSwap`,
  `Papers.arxiv_2602_16170.bestImprovingSwap_card`,
  `Papers.arxiv_2602_16170.bestImprovingSwap_eq_self_iff`,
  `Papers.arxiv_2602_16170.bestImprovingSwap_eq_self_of_isSwapLocalMinimum`,
  `Papers.arxiv_2602_16170.bestImprovingSwap_mem_swapNeighborhood`,
  `Papers.arxiv_2602_16170.bestImprovingSwap_lt_of_not_isSwapLocalMinimum`,
  `Papers.arxiv_2602_16170.bestImprovingSwap_le_of_mem_swapNeighborhood`,
  `Papers.arxiv_2602_16170.bestImprovingSwap_obj_le`.
- `Papers.arxiv_2602_16170.swapNeighborhood_fin4_witness`.

## Source correspondence

- `IpMU.tex` (`arXiv:2602.16170v1`):
  - Combinatorial median search space of size `\binom{n}{p}` (line 468, `\label{eq:visual-v}` at
    line 811, line 819): `MedianConfig`, `card_powersetCard_univ`, `card_medianConfig`.
  - Hamming distance `\label{eq:Hamm}` (lines 531–537): `medianHammingDist`,
    `medianHammingDistReal`, `medianHammingDist_eq_card_sdiff`, `coe_medianHammingDist_eq_real`,
    `medianHammingDist_eq_one_iff`.
  - Swap local search `\label{alg:SWAP_LS}` (lines 528–562) and search space graph edge rule
    `\label{eq:visual-e}` (lines 809–820): `swapNeighborhood`, `card_swapNeighborhood`,
    `IsSwapLocalMinimum`, `bestImprovingSwap`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_16170

open scoped symmDiff

/-! ### Median configuration space -/

section MedianConfigSpace

/-- The space of `p`-element median subsets of a vertex type `V`. -/
abbrev MedianConfig (V : Type*) (p : ℕ) :=
  {S : Finset V // S.card = p}

/-- The number of `p`-element subsets of `Finset.univ` on a finite type `V` is
`(Fintype.card V).choose p`. -/
theorem card_powersetCard_univ (V : Type*) [Fintype V] (p : ℕ) :
    ((Finset.univ : Finset V).powersetCard p).card = (Fintype.card V).choose p := by
  rw [Finset.card_powersetCard, Finset.card_univ]

/-- The cardinality of the `p`-median configuration space `MedianConfig V p` is
`(Fintype.card V).choose p`. -/
theorem card_medianConfig (V : Type*) [Fintype V] (p : ℕ) :
    Fintype.card (MedianConfig V p) = (Fintype.card V).choose p :=
  Fintype.card_finset_len (α := V) p

end MedianConfigSpace

/-! ### Hamming distance between median configurations -/

section HammingDistance

/-- Normalized Hamming distance `|S ∆ S'| / 2` (in `ℕ`) between two finite vertex sets. -/
noncomputable def medianHammingDist {V : Type*} (S S' : Finset V) : ℕ := by
  classical exact (S ∆ S').card / 2

/-- Definitional unfolding of `Papers.arxiv_2602_16170.medianHammingDist`. -/
lemma medianHammingDist_def {V : Type*} (S S' : Finset V) :
    medianHammingDist S S' = (by classical exact (S ∆ S').card / 2) := rfl

/-- Real-valued normalized Hamming distance `|(S ∆ S')| / 2` between two finite vertex sets. -/
noncomputable def medianHammingDistReal {V : Type*} (S S' : Finset V) : ℝ := by
  classical exact ((S ∆ S').card : ℝ) / 2

/-- Definitional unfolding of `Papers.arxiv_2602_16170.medianHammingDistReal`. -/
lemma medianHammingDistReal_def {V : Type*} (S S' : Finset V) :
    medianHammingDistReal S S' = (by classical exact ((S ∆ S').card : ℝ) / 2) := rfl

/-- The normalized Hamming distance from any finite set `S` to itself is `0`. -/
@[simp, grind =] theorem medianHammingDist_self {V : Type*} (S : Finset V) :
    medianHammingDist S S = 0 := by
  classical simp [medianHammingDist_def]

/-- The real-valued normalized Hamming distance from any finite set `S` to itself is `0`. -/
@[simp, grind =] theorem medianHammingDistReal_self {V : Type*} (S : Finset V) :
    medianHammingDistReal S S = 0 := by
  classical simp [medianHammingDistReal_def]

/-- `medianHammingDist` is symmetric in its two set arguments. -/
theorem medianHammingDist_comm {V : Type*} (S S' : Finset V) :
    medianHammingDist S S' = medianHammingDist S' S := by
  classical simp [medianHammingDist_def, symmDiff_comm]

/-- `medianHammingDistReal` is symmetric in its two set arguments. -/
theorem medianHammingDistReal_comm {V : Type*} (S S' : Finset V) :
    medianHammingDistReal S S' = medianHammingDistReal S' S := by
  classical simp [medianHammingDistReal_def, symmDiff_comm]

/-- Equal-cardinality finite sets `S` and `S'` have equal set-difference cardinalities
`#(S \ S') = #(S' \ S)`. -/
theorem card_sdiff_eq_of_card_eq {V : Type*} [DecidableEq V] {S S' : Finset V}
    (h : S.card = S'.card) : (S \ S').card = (S' \ S).card :=
  Finset.card_sdiff_comm h

/-- For finite sets `S` and `S'` of equal cardinality, `(S ∆ S').card = 2 * (S \ S').card`. -/
theorem card_symmDiff_eq_two_mul_sdiff {V : Type*} [DecidableEq V] {S S' : Finset V}
    (h : S.card = S'.card) : (S ∆ S').card = 2 * (S \ S').card := by
  have hdisj : Disjoint (S \ S') (S' \ S) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj, card_sdiff_eq_of_card_eq h, two_mul]

private lemma medianHammingDist_eq_symmDiff_card_div {V : Type*} [DecidableEq V]
    (S S' : Finset V) : medianHammingDist S S' = (S ∆ S').card / 2 := by
  rw [medianHammingDist_def]
  convert rfl

private lemma medianHammingDistReal_eq_symmDiff_card_div {V : Type*} [DecidableEq V]
    (S S' : Finset V) : medianHammingDistReal S S' = ((S ∆ S').card : ℝ) / 2 := by
  rw [medianHammingDistReal_def]
  convert rfl

/-- For finite sets `S` and `S'` of equal cardinality, `medianHammingDist S S' = (S \ S').card`. -/
theorem medianHammingDist_eq_card_sdiff {V : Type*} [DecidableEq V] {S S' : Finset V}
    (h : S.card = S'.card) : medianHammingDist S S' = (S \ S').card := by
  rw [medianHammingDist_eq_symmDiff_card_div, card_symmDiff_eq_two_mul_sdiff h,
    Nat.mul_div_right _ (by decide)]

/-- On equal-cardinality finite sets `S` and `S'`, the integer Hamming distance casts exactly to
`medianHammingDistReal S S'` without floor-division rounding loss. -/
theorem coe_medianHammingDist_eq_real {V : Type*} {S S' : Finset V} (h : S.card = S'.card) :
    (medianHammingDist S S' : ℝ) = medianHammingDistReal S S' := by
  classical
  rw [medianHammingDist_eq_card_sdiff h, medianHammingDistReal_eq_symmDiff_card_div,
    card_symmDiff_eq_two_mul_sdiff h]
  push_cast
  exact (mul_div_cancel_left₀ _ (by norm_num)).symm

/-- On equal-cardinality finite sets `S` and `S'`, `medianHammingDist S S' = 0` iff `S = S'`. -/
theorem medianHammingDist_eq_zero_iff {V : Type*} {S S' : Finset V} (h : S.card = S'.card) :
    medianHammingDist S S' = 0 ↔ S = S' := by
  classical
  rw [medianHammingDist_eq_card_sdiff h, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact Finset.subset_iff_eq_of_card_le h.ge

/-- Triangle inequality for `medianHammingDist` along three finite sets of equal cardinality. -/
theorem medianHammingDist_triangle {V : Type*} {S₁ S₂ S₃ : Finset V}
    (h₁₂ : S₁.card = S₂.card) (h₂₃ : S₂.card = S₃.card) :
    medianHammingDist S₁ S₃ ≤ medianHammingDist S₁ S₂ + medianHammingDist S₂ S₃ := by
  classical
  rw [medianHammingDist_eq_card_sdiff (h₁₂.trans h₂₃), medianHammingDist_eq_card_sdiff h₁₂,
    medianHammingDist_eq_card_sdiff h₂₃]
  have hsub : S₁ \ S₃ ⊆ (S₁ \ S₂) ∪ (S₂ \ S₃) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases hx2 : x ∈ S₂
    · exact Or.inr ⟨hx2, hx.2⟩
    · exact Or.inl ⟨hx.1, hx2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma sdiff_insert_erase_eq_singleton {V : Type*} [DecidableEq V] {S : Finset V}
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) : S \ insert v (S.erase u) = {u} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hxS, hnx⟩
    by_contra hxu
    exact hnx (Or.inr ⟨hxu, hxS⟩)
  · rintro rfl
    exact ⟨hu, fun h ↦ h.elim (fun huv ↦ hv (huv ▸ hu)) fun h ↦ h.1 rfl⟩

private lemma insert_erase_sdiff_eq_singleton {V : Type*} [DecidableEq V] {S : Finset V}
    {u v : V} (hv : v ∉ S) : insert v (S.erase u) \ S = {v} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨_, hxS⟩, hnxS⟩
    · rfl
    · exact absurd hxS hnxS
  · rintro rfl
    exact ⟨Or.inl rfl, hv⟩

private lemma card_insert_erase_eq {V : Type*} [DecidableEq V] {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∉ S) : (insert v (S.erase u)).card = S.card := by
  have hv_not : v ∉ S.erase u := fun h ↦ hv (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hu,
    Nat.sub_add_cancel (Finset.card_pos.mpr ⟨u, hu⟩)]

/-- On equal-cardinality finite sets `S` and `S'`, `medianHammingDist S S' = 1` iff `S'` is
obtained from `S` by swapping one element `u ∈ S` out for one element `v ∉ S`. -/
theorem medianHammingDist_eq_one_iff {V : Type*} [DecidableEq V] {S S' : Finset V}
    (h : S.card = S'.card) :
    medianHammingDist S S' = 1 ↔ ∃ u ∈ S, ∃ v ∉ S, S' = insert v (S.erase u) := by
  constructor
  · intro h1
    have hdiff1 : (S \ S').card = 1 := by rwa [← medianHammingDist_eq_card_sdiff h]
    have hdiff2 : (S' \ S).card = 1 := by rwa [← card_sdiff_eq_of_card_eq h]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdiff1
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff2
    have huS : u ∈ S := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).1
    have huS' : u ∉ S' := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).2
    have hvS' : v ∈ S' := (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)).1
    have hvS : v ∉ S := (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)).2
    refine ⟨u, huS, v, hvS, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hxS'
      by_cases hxS : x ∈ S
      · refine Or.inr ⟨fun hxu ↦ huS' (hxu ▸ hxS'), hxS⟩
      · left
        have hxmem : x ∈ S' \ S := Finset.mem_sdiff.mpr ⟨hxS', hxS⟩
        rw [hv, Finset.mem_singleton] at hxmem
        exact hxmem
    · rintro (rfl | ⟨hxu, hxS⟩)
      · exact hvS'
      · by_contra hxS'
        have hxmem : x ∈ S \ S' := Finset.mem_sdiff.mpr ⟨hxS, hxS'⟩
        rw [hu, Finset.mem_singleton] at hxmem
        exact hxu hxmem
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [medianHammingDist_eq_card_sdiff h, sdiff_insert_erase_eq_singleton hu hv,
      Finset.card_singleton]

end HammingDistance

/-! ### Swap neighborhood and best-improving swap step -/

section SwapNeighborhood

/-- The swap neighborhood `Ω(S)` of `p`-element subsets of `V` at Hamming distance `1` from
`S`. -/
noncomputable def swapNeighborhood (V : Type*) [Fintype V] (p : ℕ) (S : Finset V) :
    Finset (Finset V) := by
  classical
  exact ((Finset.univ : Finset V).powersetCard p).filter (fun S' ↦ medianHammingDist S S' = 1)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.swapNeighborhood`. -/
lemma swapNeighborhood_def (V : Type*) [Fintype V] (p : ℕ) (S : Finset V) :
    swapNeighborhood V p S = (by
      classical
      exact ((Finset.univ : Finset V).powersetCard p).filter
        (fun S' ↦ medianHammingDist S S' = 1)) := rfl

/-- Membership in `swapNeighborhood V p S` holds iff `S'.card = p` and
`medianHammingDist S S' = 1`. -/
@[simp, grind =] theorem mem_swapNeighborhood_iff {V : Type*} [Fintype V] {p : ℕ}
    {S S' : Finset V} :
    S' ∈ swapNeighborhood V p S ↔ S'.card = p ∧ medianHammingDist S S' = 1 := by
  classical rw [swapNeighborhood_def, Finset.mem_filter, Finset.mem_powersetCard_univ]

/-- Every member of `swapNeighborhood V p S` has cardinality `p`. -/
theorem card_of_mem_swapNeighborhood {V : Type*} [Fintype V] {p : ℕ} {S S' : Finset V}
    (h : S' ∈ swapNeighborhood V p S) : S'.card = p :=
  (mem_swapNeighborhood_iff.mp h).1

/-- Symmetry of swap adjacency when the base set `S` has cardinality `p`. -/
theorem swapNeighborhood_symm {V : Type*} [Fintype V] {p : ℕ} {S S' : Finset V}
    (hS : S.card = p) (h : S' ∈ swapNeighborhood V p S) : S ∈ swapNeighborhood V p S' :=
  mem_swapNeighborhood_iff.mpr ⟨hS, (medianHammingDist_comm S' S).trans
    (mem_swapNeighborhood_iff.mp h).2⟩

/-- Commutativity of membership in `swapNeighborhood` when both sets have cardinality `p`. -/
theorem mem_swapNeighborhood_comm {V : Type*} [Fintype V] {p : ℕ} {S S' : Finset V}
    (hS : S.card = p) (hS' : S'.card = p) :
    S' ∈ swapNeighborhood V p S ↔ S ∈ swapNeighborhood V p S' :=
  ⟨swapNeighborhood_symm hS, swapNeighborhood_symm hS'⟩

/-- No set `S` belongs to its own swap neighborhood. -/
theorem notMem_swapNeighborhood_self {V : Type*} [Fintype V] (p : ℕ) (S : Finset V) :
    S ∉ swapNeighborhood V p S := by
  simp

/-- For any `p`-element subset `S` of a finite type `V`, the swap neighborhood
`swapNeighborhood V p S` has cardinality `p * (Fintype.card V - p)`. -/
theorem card_swapNeighborhood {V : Type*} [Fintype V] {p : ℕ} {S : Finset V}
    (hS : S.card = p) : (swapNeighborhood V p S).card = p * (Fintype.card V - p) := by
  classical
  have hprod : (S ×ˢ (Finset.univ \ S)).card = p * (Fintype.card V - p) := by
    rw [Finset.card_product, hS, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hS]
  rw [← hprod]
  symm
  refine Finset.card_bij (fun uv _ ↦ insert uv.2 (S.erase uv.1)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_product, Finset.mem_sdiff] at huv
    have hcard : S.card = (insert v (S.erase u)).card :=
      (card_insert_erase_eq huv.1 huv.2.2).symm
    exact mem_swapNeighborhood_iff.mpr
      ⟨hcard.symm.trans hS, (medianHammingDist_eq_one_iff hcard).mpr
        ⟨u, huv.1, v, huv.2.2, rfl⟩⟩
  · rintro ⟨u₁, v₁⟩ huv₁ ⟨u₂, v₂⟩ huv₂ heq
    rw [Finset.mem_product, Finset.mem_sdiff] at huv₁ huv₂
    have hu : ({u₁} : Finset V) = {u₂} := by
      rw [← sdiff_insert_erase_eq_singleton huv₁.1 huv₁.2.2, heq,
        sdiff_insert_erase_eq_singleton huv₂.1 huv₂.2.2]
    have hv : ({v₁} : Finset V) = {v₂} := by
      rw [← insert_erase_sdiff_eq_singleton huv₁.2.2, heq,
        insert_erase_sdiff_eq_singleton huv₂.2.2]
    exact Prod.ext (Finset.singleton_injective hu) (Finset.singleton_injective hv)
  · intro T hT
    have hTcard : S.card = T.card := hS.trans (card_of_mem_swapNeighborhood hT).symm
    have hTdist : medianHammingDist S T = 1 := (mem_swapNeighborhood_iff.mp hT).2
    obtain ⟨u, hu, v, hv, rfl⟩ := (medianHammingDist_eq_one_iff hTcard).mp hTdist
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩,
      rfl⟩

/-- `S` is a swap local minimum of `f` at size `p` if no neighbor in `swapNeighborhood V p S` has
strictly smaller objective value. -/
def IsSwapLocalMinimum {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) (S : Finset V) :
    Prop :=
  ∀ S' ∈ swapNeighborhood V p S, f S ≤ f S'

/-- Definitional unfolding of `Papers.arxiv_2602_16170.IsSwapLocalMinimum`. -/
lemma isSwapLocalMinimum_def {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) (S : Finset V) :
    IsSwapLocalMinimum f p S = ∀ S' ∈ swapNeighborhood V p S, f S ≤ f S' := rfl

/-- Characterization of `Papers.arxiv_2602_16170.IsSwapLocalMinimum`. -/
@[simp, grind =] theorem isSwapLocalMinimum_iff {V : Type*} [Fintype V] {f : Finset V → ℝ}
    {p : ℕ} {S : Finset V} :
    IsSwapLocalMinimum f p S ↔ ∀ S' ∈ swapNeighborhood V p S, f S ≤ f S' := Iff.rfl

/-- Existence of a swap neighbor minimizing `f` whenever `swapNeighborhood V p S` contains a
strictly improving neighbor. -/
theorem exists_min_swapNeighborhood {V : Type*} [Fintype V] (f : Finset V → ℝ) {p : ℕ}
    {S : Finset V} (h : ∃ T ∈ swapNeighborhood V p S, f T < f S) :
    ∃ T ∈ swapNeighborhood V p S, f T < f S ∧ ∀ U ∈ swapNeighborhood V p S, f T ≤ f U := by
  obtain ⟨T₀, hT₀_mem, hT₀_lt⟩ := h
  obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image (swapNeighborhood V p S) f ⟨T₀, hT₀_mem⟩
  exact ⟨T, hT_mem, (hT_min T₀ hT₀_mem).trans_lt hT₀_lt, hT_min⟩

/-- Deterministic best-improving swap step: if `S` has cardinality `p` and admits a strictly
improving neighbor in `swapNeighborhood V p S`, return a minimizer of `f` on
`swapNeighborhood V p S`; otherwise return `S`. -/
noncomputable def bestImprovingSwap (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S : Finset V) : Finset V := by
  classical
  exact if h : S.card = p ∧ ∃ T ∈ swapNeighborhood V p S, f T < f S then
    Classical.choose (exists_min_swapNeighborhood f h.2)
  else S

/-- Definitional unfolding of `Papers.arxiv_2602_16170.bestImprovingSwap`. -/
lemma bestImprovingSwap_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) (S : Finset V) :
    bestImprovingSwap V f p S = by
      classical
      exact if h : S.card = p ∧ ∃ T ∈ swapNeighborhood V p S, f T < f S then
        Classical.choose (exists_min_swapNeighborhood f h.2)
      else S := rfl

/-- `bestImprovingSwap` always preserves the cardinality of `S`. -/
@[simp] theorem card_bestImprovingSwap {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S : Finset V) : (bestImprovingSwap V f p S).card = S.card := by
  classical
  rw [bestImprovingSwap_def]
  split_ifs with h
  · exact (card_of_mem_swapNeighborhood (Classical.choose_spec
      (exists_min_swapNeighborhood f h.2)).1).trans h.1.symm
  · rfl

/-- When `S.card = p`, `bestImprovingSwap V f p S` also has cardinality `p`. -/
theorem bestImprovingSwap_card {V : Type*} [Fintype V] (f : Finset V → ℝ) {p : ℕ} {S : Finset V}
    (hS : S.card = p) : (bestImprovingSwap V f p S).card = p :=
  (card_bestImprovingSwap f p S).trans hS

/-- Whenever `S` is a swap local minimum, `bestImprovingSwap` returns `S`. -/
theorem bestImprovingSwap_eq_self_of_isSwapLocalMinimum {V : Type*} [Fintype V]
    {f : Finset V → ℝ} {p : ℕ} {S : Finset V} (hmin : IsSwapLocalMinimum f p S) :
    bestImprovingSwap V f p S = S := by
  classical
  rw [bestImprovingSwap_def]
  split_ifs with h
  · obtain ⟨T, hT_mem, hT_lt⟩ := h.2
    exact absurd (hmin T hT_mem) (not_le_of_gt hT_lt)
  · rfl

private lemma exists_improving_of_not_isSwapLocalMinimum {V : Type*} [Fintype V]
    {f : Finset V → ℝ} {p : ℕ} {S : Finset V} (hmin : ¬ IsSwapLocalMinimum f p S) :
    ∃ T ∈ swapNeighborhood V p S, f T < f S := by
  rw [isSwapLocalMinimum_iff] at hmin
  push Not at hmin
  exact hmin

/-- For a `p`-element set `S`, `bestImprovingSwap V f p S = S` iff `S` is a swap local minimum of
`f`. -/
theorem bestImprovingSwap_eq_self_iff {V : Type*} [Fintype V] {f : Finset V → ℝ} {p : ℕ}
    {S : Finset V} (hS : S.card = p) :
    bestImprovingSwap V f p S = S ↔ IsSwapLocalMinimum f p S := by
  refine ⟨fun heq ↦ ?_, bestImprovingSwap_eq_self_of_isSwapLocalMinimum⟩
  by_contra hnot
  have hex := exists_improving_of_not_isSwapLocalMinimum hnot
  classical
  rw [bestImprovingSwap_def] at heq
  split_ifs at heq with h
  · have hmem := (Classical.choose_spec (exists_min_swapNeighborhood f h.2)).1
    rw [heq] at hmem
    exact notMem_swapNeighborhood_self p S hmem
  · exact absurd ⟨hS, hex⟩ h

/-- When a `p`-element set `S` is not a swap local minimum, `bestImprovingSwap V f p S` lies in
`swapNeighborhood V p S`. -/
theorem bestImprovingSwap_mem_swapNeighborhood {V : Type*} [Fintype V] {f : Finset V → ℝ}
    {p : ℕ} {S : Finset V} (hS : S.card = p) (hmin : ¬ IsSwapLocalMinimum f p S) :
    bestImprovingSwap V f p S ∈ swapNeighborhood V p S := by
  have hex := exists_improving_of_not_isSwapLocalMinimum hmin
  classical
  rw [bestImprovingSwap_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_min_swapNeighborhood f h.2)).1
  · exact absurd ⟨hS, hex⟩ h

/-- When a `p`-element set `S` is not a swap local minimum, `bestImprovingSwap V f p S` strictly
decreases `f`. -/
theorem bestImprovingSwap_lt_of_not_isSwapLocalMinimum {V : Type*} [Fintype V]
    {f : Finset V → ℝ} {p : ℕ} {S : Finset V} (hS : S.card = p)
    (hmin : ¬ IsSwapLocalMinimum f p S) :
    f (bestImprovingSwap V f p S) < f S := by
  have hex := exists_improving_of_not_isSwapLocalMinimum hmin
  classical
  rw [bestImprovingSwap_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_min_swapNeighborhood f h.2)).2.1
  · exact absurd ⟨hS, hex⟩ h

/-- On any `p`-element set `S`, `bestImprovingSwap V f p S` achieves objective at most that of
every neighbor `U ∈ swapNeighborhood V p S`. -/
theorem bestImprovingSwap_le_of_mem_swapNeighborhood {V : Type*} [Fintype V] (f : Finset V → ℝ)
    {p : ℕ} {S U : Finset V} (hS : S.card = p) (hU : U ∈ swapNeighborhood V p S) :
    f (bestImprovingSwap V f p S) ≤ f U := by
  classical
  rw [bestImprovingSwap_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_min_swapNeighborhood f h.2)).2.2 U hU
  · have hmin : IsSwapLocalMinimum f p S := by
      rw [isSwapLocalMinimum_iff]
      intro T hT
      by_contra hlt
      exact h ⟨hS, T, hT, lt_of_not_ge hlt⟩
    exact hmin U hU

/-- `bestImprovingSwap` never worsens the objective value `f`. -/
theorem bestImprovingSwap_obj_le {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S : Finset V) : f (bestImprovingSwap V f p S) ≤ f S := by
  classical
  rw [bestImprovingSwap_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_min_swapNeighborhood f h.2)).2.1.le
  · exact le_rfl

end SwapNeighborhood

/-! ### Concrete `Fin 4`, `p = 2` witness -/

section Witness

private lemma mem_swapNeighborhood_fin4_cases {U : Finset (Fin 4)}
    (hU : U ∈ swapNeighborhood (Fin 4) 2 ({0, 1} : Finset (Fin 4))) :
    U = {0, 2} ∨ U = {0, 3} ∨ U = {1, 2} ∨ U = {1, 3} := by
  have hcard : ({0, 1} : Finset (Fin 4)).card = U.card :=
    (by decide : ({0, 1} : Finset (Fin 4)).card = 2).trans (card_of_mem_swapNeighborhood hU).symm
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    (medianHammingDist_eq_one_iff hcard).mp (mem_swapNeighborhood_iff.mp hU).2
  fin_cases u <;> fin_cases v <;>
    first | decide | exact absurd hu (by decide) | exact absurd (by decide) hv

private lemma mem_swapNeighborhood_fin4_one_three_cases {U : Finset (Fin 4)}
    (hU : U ∈ swapNeighborhood (Fin 4) 2 ({1, 3} : Finset (Fin 4))) :
    U = {0, 1} ∨ U = {0, 3} ∨ U = {1, 2} ∨ U = {2, 3} := by
  have hcard : ({1, 3} : Finset (Fin 4)).card = U.card :=
    (by decide : ({1, 3} : Finset (Fin 4)).card = 2).trans (card_of_mem_swapNeighborhood hU).symm
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    (medianHammingDist_eq_one_iff hcard).mp (mem_swapNeighborhood_iff.mp hU).2
  fin_cases u <;> fin_cases v <;>
    first | decide | exact absurd hu (by decide) | exact absurd (by decide) hv

private lemma mem_swapNeighborhood_fin4_two_three_cases {U : Finset (Fin 4)}
    (hU : U ∈ swapNeighborhood (Fin 4) 2 ({2, 3} : Finset (Fin 4))) :
    U = {0, 2} ∨ U = {0, 3} ∨ U = {1, 2} ∨ U = {1, 3} := by
  have hcard : ({2, 3} : Finset (Fin 4)).card = U.card :=
    (by decide : ({2, 3} : Finset (Fin 4)).card = 2).trans (card_of_mem_swapNeighborhood hU).symm
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    (medianHammingDist_eq_one_iff hcard).mp (mem_swapNeighborhood_iff.mp hU).2
  fin_cases u <;> fin_cases v <;>
    first | decide | exact absurd hu (by decide) | exact absurd (by decide) hv

/-- Concrete witness on `Fin 4` with `p = 2` and objective `f S = ∑ i ∈ S, (2 : ℝ) ^ (3 - i.1)`:
verifies the `6` median configurations, degree-`4` swap neighborhood of `{0, 1}`, membership of
`{0, 2}`, non-membership of `{2, 3}` at Hamming distance `2`, `bestImprovingSwap` stepping from
`{0, 1}` to the unique minimum-objective swap neighbor `{1, 3}`, and then to the swap local
minimum `{2, 3}`. -/
theorem swapNeighborhood_fin4_witness :
    let f : Finset (Fin 4) → ℝ := fun S ↦ ∑ i ∈ S, (2 : ℝ) ^ (3 - i.1)
    Fintype.card (MedianConfig (Fin 4) 2) = 6 ∧
    (swapNeighborhood (Fin 4) 2 ({0, 1} : Finset (Fin 4))).card = 4 ∧
    ({0, 2} : Finset (Fin 4)) ∈ swapNeighborhood (Fin 4) 2 ({0, 1} : Finset (Fin 4)) ∧
    ({2, 3} : Finset (Fin 4)) ∉ swapNeighborhood (Fin 4) 2 ({0, 1} : Finset (Fin 4)) ∧
    medianHammingDist ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) = 2 ∧
    bestImprovingSwap (Fin 4) f 2 ({0, 1} : Finset (Fin 4)) = ({1, 3} : Finset (Fin 4)) ∧
    (∀ U ∈ swapNeighborhood (Fin 4) 2 ({0, 1} : Finset (Fin 4)),
      f ({1, 3} : Finset (Fin 4)) ≤ f U) ∧
    f ({1, 3} : Finset (Fin 4)) < f ({0, 1} : Finset (Fin 4)) ∧
    bestImprovingSwap (Fin 4) f 2 ({1, 3} : Finset (Fin 4)) = ({2, 3} : Finset (Fin 4)) ∧
    IsSwapLocalMinimum f 2 ({2, 3} : Finset (Fin 4)) := by
  intro f
  have hf01 : f {0, 1} = 12 := by
    dsimp only [f]; rw [Finset.sum_pair (by decide)]; norm_num
  have hf02 : f {0, 2} = 10 := by
    dsimp only [f]; rw [Finset.sum_pair (by decide)]; norm_num
  have hf03 : f {0, 3} = 9 := by
    dsimp only [f]; rw [Finset.sum_pair (by decide)]; norm_num
  have hf12 : f {1, 2} = 6 := by
    dsimp only [f]; rw [Finset.sum_pair (by decide)]; norm_num
  have hf13 : f {1, 3} = 5 := by
    dsimp only [f]; rw [Finset.sum_pair (by decide)]; norm_num
  have hf23 : f {2, 3} = 3 := by
    dsimp only [f]; rw [Finset.sum_pair (by decide)]; norm_num
  have hdist01_02 :
      medianHammingDist ({0, 1} : Finset (Fin 4)) ({0, 2} : Finset (Fin 4)) = 1 := by
    rw [medianHammingDist_eq_card_sdiff (by decide)]; decide
  have hdist01_13 :
      medianHammingDist ({0, 1} : Finset (Fin 4)) ({1, 3} : Finset (Fin 4)) = 1 := by
    rw [medianHammingDist_eq_card_sdiff (by decide)]; decide
  have hdist01_23 :
      medianHammingDist ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) = 2 := by
    rw [medianHammingDist_eq_card_sdiff (by decide)]; decide
  have hdist13_23 :
      medianHammingDist ({1, 3} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) = 1 := by
    rw [medianHammingDist_eq_card_sdiff (by decide)]; decide
  have hmem02 : ({0, 2} : Finset (Fin 4)) ∈ swapNeighborhood (Fin 4) 2 {0, 1} :=
    mem_swapNeighborhood_iff.mpr ⟨by decide, hdist01_02⟩
  have hmem13 : ({1, 3} : Finset (Fin 4)) ∈ swapNeighborhood (Fin 4) 2 {0, 1} :=
    mem_swapNeighborhood_iff.mpr ⟨by decide, hdist01_13⟩
  have hmem23 : ({2, 3} : Finset (Fin 4)) ∈ swapNeighborhood (Fin 4) 2 {1, 3} :=
    mem_swapNeighborhood_iff.mpr ⟨by decide, hdist13_23⟩
  have hnot_loc01 : ¬ IsSwapLocalMinimum f 2 ({0, 1} : Finset (Fin 4)) := fun h ↦ by
    have hle := h {1, 3} hmem13
    rw [hf01, hf13] at hle
    norm_num at hle
  have hnot_loc13 : ¬ IsSwapLocalMinimum f 2 ({1, 3} : Finset (Fin 4)) := fun h ↦ by
    have hle := h {2, 3} hmem23
    rw [hf13, hf23] at hle
    norm_num at hle
  have hstep01 :
      bestImprovingSwap (Fin 4) f 2 ({0, 1} : Finset (Fin 4)) = ({1, 3} : Finset (Fin 4)) := by
    have hmem := bestImprovingSwap_mem_swapNeighborhood (by decide) hnot_loc01
    have hle := bestImprovingSwap_le_of_mem_swapNeighborhood f (by decide) hmem13
    rcases mem_swapNeighborhood_fin4_cases hmem with h | h | h | h
    · rw [h, hf02, hf13] at hle; norm_num at hle
    · rw [h, hf03, hf13] at hle; norm_num at hle
    · rw [h, hf12, hf13] at hle; norm_num at hle
    · exact h
  have hstep13 :
      bestImprovingSwap (Fin 4) f 2 ({1, 3} : Finset (Fin 4)) = ({2, 3} : Finset (Fin 4)) := by
    have hmem := bestImprovingSwap_mem_swapNeighborhood (by decide) hnot_loc13
    have hle := bestImprovingSwap_le_of_mem_swapNeighborhood f (by decide) hmem23
    rcases mem_swapNeighborhood_fin4_one_three_cases hmem with h | h | h | h
    · rw [h, hf01, hf23] at hle; norm_num at hle
    · rw [h, hf03, hf23] at hle; norm_num at hle
    · rw [h, hf12, hf23] at hle; norm_num at hle
    · exact h
  refine ⟨?_, ?_, hmem02, ?_, hdist01_23, hstep01, ?_, ?_, hstep13, ?_⟩
  · rw [card_medianConfig]; decide
  · rw [card_swapNeighborhood (by decide)]; decide
  · intro hmem
    have h1 := (mem_swapNeighborhood_iff.mp hmem).2
    omega
  · intro U hU
    rcases mem_swapNeighborhood_fin4_cases hU with rfl | rfl | rfl | rfl
    · rw [hf13, hf02]; norm_num
    · rw [hf13, hf03]; norm_num
    · rw [hf13, hf12]; norm_num
    · exact le_rfl
  · rw [hf13, hf01]; norm_num
  · intro U hU
    rcases mem_swapNeighborhood_fin4_two_three_cases hU with rfl | rfl | rfl | rfl
    · rw [hf23, hf02]; norm_num
    · rw [hf23, hf03]; norm_num
    · rw [hf23, hf12]; norm_num
    · rw [hf23, hf13]; norm_num

end Witness

end Papers.arxiv_2602_16170
