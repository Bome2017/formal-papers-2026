module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Nasrin Soltankhah,
and Mohsen Ghasemi, "Subgroup Perfect Codes in Bi-Cayley Graphs", arXiv:2610.16235 (v1),
https://arxiv.org/abs/2610.16235. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Domination.PerfectCode
public import PaperLib.Combinatorics.SimpleGraph.CayleyPerfectCode
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Preliminaries on Bi-Cayley Graphs and Subgroup Perfect Codes

Foundational definitions, left-transversal characterizations, vertex-set decompositions, and
concrete dihedral benchmarks for perfect codes of the form $A_0 \cup B_1$ in bi-Cayley graphs
$\mathrm{BC}(G; R, L, S)$ over groups.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2610_16235`.

- **Left transversals in subsets**:
  `IsLeftTransversalIn`, `isLeftTransversalIn_def`,
  `isLeftTransversalIn_iff`, `IsLeftTransversalIn.pairwiseDisjoint`,
  `IsLeftTransversalIn.mul_eq`, `IsLeftTransversalIn.subset`,
  `isLeftTransversalIn_self_mul_iff`, `isLeftTransversalIn_empty`,
  `isLeftTransversalIn_singleton_one`, `IsLeftTransversalIn.injOn_mul`,
  `isLeftTransversalIn_iff_injOn_mul`, `IsLeftTransversalIn.mulEquiv`,
  `isLeftTransversalIn_iff_existsUnique`, `IsLeftTransversalIn.existsUnique`,
  `IsLeftTransversalIn.existsUnique_smul`,
  `isLeftTransversalIn_univ_iff_isComplement`, `IsLeftTransversalIn.card_mul`,
  `IsLeftTransversalIn.union`, `isLeftTransversalIn_union_iff`,
  `isLeftTransversalIn_compl_mul_iff_isComplement`.
- **Bi-Cayley subset pairs and group-level perfect codes**:
  `biCayleyCode`, `biCayleyCode_def`,
  `inl_mem_biCayleyCode`, `inr_mem_biCayleyCode`,
  `mem_biCayleyCode_iff`, `preimage_inl_biCayleyCode`,
  `preimage_inr_biCayleyCode`, `biCayleyCode_empty`,
  `biCayleyCode_univ`, `biCayleySwapIso`,
  `image_sumComm_biCayleyCode`, `isPerfectCode_biCayley_swap_iff`,
  `IsBiCayleyPerfectCode`, `isBiCayleyPerfectCode_def`,
  `isBiCayleyPerfectCode_iff`, `IsBiCayleyPerfectCode.symm`,
  `isBiCayleyPerfectCode_comm`.
- **Neighborhoods, partitions, and subgroup left-transversal criteria**:
  `neighborSet_biCayley_inl_eq_biCayleyCode`,
  `neighborSet_biCayley_inr_eq_biCayleyCode`,
  `setNeighborSet_biCayleyCode`,
  `isPerfectCode_iff_option_neighborSet_partition`,
  `isPartition_and_card_insert_image_neighborSet`,
  `isPerfectCode_biCayley_biCayleyCode_iff`,
  `isBiCayleyPerfectCode_subgroup_iff`,
  `vertex_biCayley_partition_of_isPerfectCode`.
- **Diagonal subgroup perfect codes and counterexamples**:
  `not_isPerfectCode_biCayley_zmod_two_overlap`,
  `not_isPerfectCode_biCayley_dihedral_three_overlap`,
  `isPerfectCode_biCayley_diag_iff`,
  `isBiCayleyPerfectCode_diag_iff`.
- **Order-`6` dihedral benchmark**:
  `dihedral_three_presentation_relations`,
  `isPerfectCode_biCayley_dihedral_three_fig`,
  `isBiCayleyPerfectCode_dihedral_three_zpowers_sr_zero`.

## Source correspondence

Formalizes Sections 1 and 2 of `arXiv:2610.16235v1`
(`subgroupPerfectCodesBi-CayleyGraphs.tex`, lines 78–177):
- Bi-Cayley subset codes $A_0 \cup B_1$ and perfect codes of $G$ (Section 1, lines 97–98):
  `biCayleyCode`, `IsBiCayleyPerfectCode`,
  `IsBiCayleyPerfectCode.symm`.
- Figure 1 (`\label{FigD6}`, lines 99–136):
  `dihedral_three_presentation_relations`,
  `isPerfectCode_biCayley_dihedral_three_fig`,
  `isBiCayleyPerfectCode_dihedral_three_zpowers_sr_zero`.
- Disjoint left translates $U * V$ and left transversals in subsets (Section 2,
  lines 148–155): `IsLeftTransversalIn`, `isLeftTransversalIn_self_mul_iff`,
  `isLeftTransversalIn_univ_iff_isComplement`.
- Equation `\eqref{Neighbor}` (lines 157–160):
  `neighborSet_biCayley_inl_eq_biCayleyCode`,
  `neighborSet_biCayley_inr_eq_biCayleyCode`,
  `setNeighborSet_biCayleyCode`.
- Proposition 2.1 (`\label{Partition}`, lines 162–164):
  `isPerfectCode_iff_option_neighborSet_partition`,
  `isPartition_and_card_insert_image_neighborSet`.
- Equation `\eqref{Vertex-Perfect}` (lines 166–168):
  `vertex_biCayley_partition_of_isPerfectCode`.
- Lemma 2.2 (`\label{LeftTrans-Lem}`, lines 170–172, generalized to arbitrary groups):
  `isPerfectCode_biCayley_biCayleyCode_iff`,
  `isBiCayleyPerfectCode_subgroup_iff`.
- Corollary 2.3 (`\label{LeftTransversal}`, lines 174–176):
  `not_isPerfectCode_biCayley_zmod_two_overlap`,
  `not_isPerfectCode_biCayley_dihedral_three_overlap`,
  `isPerfectCode_biCayley_diag_iff`,
  `isBiCayleyPerfectCode_diag_iff`.

## Formalization Notes

In Corollary 2.3 (`\label{LeftTransversal}`, lines 174–176 of `arXiv:2610.16235v1`), the converse
implication states that if both $R \cup S^{-1} \cup \{1_G\}$ and $L \cup S \cup \{1_G\}$ are left
transversals of $H$ in $G$, then $H_0 \cup H_1$ is a perfect code in $\mathrm{BC}(G; R, L, S)$.
Because set union collapses overlapping elements between $R$, $S^{-1}$, and $\{1_G\}$ (and between
$L$, $S$, and $\{1_G\}$), this converse requires the disjointness conditions $1_G \notin S$,
$R \cap S^{-1} = \emptyset$, and $L \cap S = \emptyset$. Counterexamples satisfying all standing
bi-Cayley hypotheses (including connectedness and $1_G \notin S$) are given on the cyclic group of
order $2$ (`not_isPerfectCode_biCayley_zmod_two_overlap`) and on the non-abelian
dihedral group $D_6$ (`not_isPerfectCode_biCayley_dihedral_three_overlap`), and the
exact equivalence with these disjointness conditions is proved in
`isPerfectCode_biCayley_diag_iff`.
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Disjoint Left Translates and Left Transversals in Subsets -/

namespace Papers.arxiv_2610_16235

open SimpleGraph

section LeftTransversalIn

variable {G : Type*} [Group G]

/-- A subset `U ⊆ G` is a **left transversal** of a subgroup `H ≤ G` in a subset `X ⊆ G` if the
left coset translates `u • (H : Set G)` for `u ∈ U` are pairwise disjoint and their pointwise
product `U * (H : Set G)` equals `X`. -/
def IsLeftTransversalIn (H : Subgroup G) (U X : Set G) : Prop :=
  U.PairwiseDisjoint (fun u ↦ u • (H : Set G)) ∧ U * (H : Set G) = X

lemma isLeftTransversalIn_def (H : Subgroup G) (U X : Set G) :
    IsLeftTransversalIn H U X =
      (U.PairwiseDisjoint (fun u ↦ u • (H : Set G)) ∧ U * (H : Set G) = X) := rfl

@[simp, grind =]
lemma isLeftTransversalIn_iff (H : Subgroup G) (U X : Set G) :
    IsLeftTransversalIn H U X ↔
      U.PairwiseDisjoint (fun u ↦ u • (H : Set G)) ∧ U * (H : Set G) = X := Iff.rfl

/-- Pairwise disjointness of the left coset translates `u • H` (`u ∈ U`). -/
theorem IsLeftTransversalIn.pairwiseDisjoint {H : Subgroup G} {U X : Set G}
    (h : IsLeftTransversalIn H U X) : U.PairwiseDisjoint (fun u ↦ u • (H : Set G)) := h.1

/-- Pointwise product identity `U * H = X` for a left transversal `U` of `H` in `X`. -/
theorem IsLeftTransversalIn.mul_eq {H : Subgroup G} {U X : Set G}
    (h : IsLeftTransversalIn H U X) : U * (H : Set G) = X := h.2

/-- Every left transversal `U` of `H` in `X` is contained in `X`. -/
theorem IsLeftTransversalIn.subset {H : Subgroup G} {U X : Set G}
    (h : IsLeftTransversalIn H U X) : U ⊆ X := by
  intro u hu
  rw [← h.2]
  exact ⟨u, hu, 1, H.one_mem, mul_one u⟩

/-- A subset `U ⊆ G` is a left transversal of `H` in `U * H` if and only if the left coset
translates `(u • H)_{u ∈ U}` are pairwise disjoint. -/
theorem isLeftTransversalIn_self_mul_iff (H : Subgroup G) (U : Set G) :
    IsLeftTransversalIn H U (U * (H : Set G)) ↔
      U.PairwiseDisjoint (fun u ↦ u • (H : Set G)) := by
  rw [isLeftTransversalIn_iff, and_iff_left rfl]

/-- The empty set is a left transversal of `H` in `∅`. -/
theorem isLeftTransversalIn_empty (H : Subgroup G) :
    IsLeftTransversalIn H (∅ : Set G) (∅ : Set G) :=
  ⟨Set.pairwiseDisjoint_empty, Set.empty_mul⟩

/-- The singleton `{1}` is a left transversal of `H` in `H`. -/
theorem isLeftTransversalIn_singleton_one (H : Subgroup G) :
    IsLeftTransversalIn H ({1} : Set G) (H : Set G) := by
  refine ⟨Set.pairwiseDisjoint_singleton 1 _, ?_⟩
  ext x
  simp

/-- Group multiplication `(u, h) ↦ u * h` is injective on `U ×ˢ H` when `U` is a left transversal
of `H` in `X`. -/
theorem IsLeftTransversalIn.injOn_mul {H : Subgroup G} {U X : Set G}
    (h : IsLeftTransversalIn H U X) :
    Set.InjOn (fun p : G × G ↦ p.1 * p.2) (U ×ˢ (H : Set G)) := by
  rintro ⟨u₁, h₁⟩ ⟨hu₁, hh₁⟩ ⟨u₂, h₂⟩ ⟨hu₂, hh₂⟩ (hmul : u₁ * h₁ = u₂ * h₂)
  have hu_eq : u₁ = u₂ := by
    by_contra hne
    have hmem₁ : u₁ * h₁ ∈ u₁ • (H : Set G) := ⟨h₁, hh₁, rfl⟩
    have hmem₂ : u₁ * h₁ ∈ u₂ • (H : Set G) := ⟨h₂, hh₂, hmul.symm⟩
    exact Set.disjoint_left.mp (h.1 hu₁ hu₂ hne) hmem₁ hmem₂
  subst hu_eq
  exact Prod.ext rfl (mul_left_cancel hmul)

/-- `U` is a left transversal of `H` in `X` if and only if multiplication is injective on `U ×ˢ H`
and `U * H = X`. -/
theorem isLeftTransversalIn_iff_injOn_mul (H : Subgroup G) (U X : Set G) :
    IsLeftTransversalIn H U X ↔
      Set.InjOn (fun p : G × G ↦ p.1 * p.2) (U ×ˢ (H : Set G)) ∧ U * (H : Set G) = X := by
  refine ⟨fun h ↦ ⟨h.injOn_mul, h.2⟩, fun ⟨hinj, hmul⟩ ↦ ⟨?_, hmul⟩⟩
  intro u₁ hu₁ u₂ hu₂ hne
  refine Set.disjoint_left.mpr fun x ⟨h₁, hh₁, hx₁⟩ ⟨h₂, hh₂, hx₂⟩ ↦ hne ?_
  have heq := hinj (x₁ := (u₁, h₁)) (x₂ := (u₂, h₂)) ⟨hu₁, hh₁⟩ ⟨hu₂, hh₂⟩
    (show u₁ * h₁ = u₂ * h₂ from hx₁.trans hx₂.symm)
  exact congrArg Prod.fst heq

/-- Canonical multiplication equivalence `U × H ≃ X` induced by a left transversal `U` of `H` in
`X`. -/
noncomputable def IsLeftTransversalIn.mulEquiv {H : Subgroup G} {U X : Set G}
    (h : IsLeftTransversalIn H U X) : U × H ≃ X :=
  Equiv.ofBijective
    (fun p : U × H ↦ ⟨p.1.1 * p.2.1, h.2 ▸ Set.mul_mem_mul p.1.2 p.2.2⟩)
    ⟨fun p₁ p₂ heq ↦ by
      have hp := h.injOn_mul (x₁ := (p₁.1.1, p₁.2.1)) (x₂ := (p₂.1.1, p₂.2.1))
        ⟨p₁.1.2, p₁.2.2⟩ ⟨p₂.1.2, p₂.2.2⟩ (Subtype.ext_iff.mp heq)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp)),
     fun ⟨x, hx⟩ ↦ by
      rw [← h.2, Set.mem_mul] at hx
      obtain ⟨u, hu, y, hy, rfl⟩ := hx
      exact ⟨(⟨u, hu⟩, ⟨y, hy⟩), rfl⟩⟩

@[simp]
lemma IsLeftTransversalIn.coe_mulEquiv_apply {H : Subgroup G} {U X : Set G}
    (h : IsLeftTransversalIn H U X) (p : U × H) :
    (h.mulEquiv p : G) = p.1.1 * p.2.1 := rfl

/-- Unique-factorization characterization of `IsLeftTransversalIn H U X`. -/
theorem isLeftTransversalIn_iff_existsUnique (H : Subgroup G) (U X : Set G) :
    IsLeftTransversalIn H U X ↔
      (∀ u ∈ U, ∀ h ∈ H, u * h ∈ X) ∧
        ∀ x ∈ X, ∃! p : G × G, p.1 ∈ U ∧ p.2 ∈ H ∧ p.1 * p.2 = x := by
  rw [isLeftTransversalIn_iff_injOn_mul]
  refine ⟨fun ⟨hinj, hmul⟩ ↦ ⟨fun u hu y hy ↦ hmul ▸ Set.mul_mem_mul hu hy, fun x hx ↦ ?_⟩,
    fun ⟨hmem, huniq⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← hmul, Set.mem_mul] at hx
    obtain ⟨u, hu, y, hy, rfl⟩ := hx
    refine ⟨(u, y), ⟨hu, hy, rfl⟩, fun ⟨u', y'⟩ ⟨hu', hy', hmul'⟩ ↦ ?_⟩
    exact hinj (x₁ := (u', y')) (x₂ := (u, y)) ⟨hu', hy'⟩ ⟨hu, hy⟩ hmul'
  · rintro ⟨u₁, h₁⟩ ⟨hu₁, hh₁⟩ ⟨u₂, h₂⟩ ⟨hu₂, hh₂⟩ (hmul : u₁ * h₁ = u₂ * h₂)
    exact (huniq (u₁ * h₁) (hmem u₁ hu₁ h₁ hh₁)).unique ⟨hu₁, hh₁, rfl⟩ ⟨hu₂, hh₂, hmul.symm⟩
  · refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨u, hu, y, hy, rfl⟩
      exact hmem u hu y hy
    · obtain ⟨⟨u, y⟩, ⟨hu, hy, rfl⟩, _⟩ := huniq x hx
      exact Set.mul_mem_mul hu hy

/-- Every element `x ∈ X` factors uniquely as `u * h` with `u ∈ U` and `h ∈ H`. -/
theorem IsLeftTransversalIn.existsUnique {H : Subgroup G} {U X : Set G}
    (h : IsLeftTransversalIn H U X) {x : G} (hx : x ∈ X) :
    ∃! p : G × G, p.1 ∈ U ∧ p.2 ∈ H ∧ p.1 * p.2 = x :=
  ((isLeftTransversalIn_iff_existsUnique H U X).mp h).2 x hx

/-- Every element `x ∈ X` belongs to a unique left coset translate `u • H` with `u ∈ U`. -/
theorem IsLeftTransversalIn.existsUnique_smul {H : Subgroup G} {U X : Set G}
    (h : IsLeftTransversalIn H U X) {x : G} (hx : x ∈ X) :
    ∃! u : G, u ∈ U ∧ x ∈ u • (H : Set G) := by
  obtain ⟨⟨u, y⟩, ⟨hu, hy, rfl⟩, huniq⟩ := h.existsUnique hx
  refine ⟨u, ⟨hu, y, hy, rfl⟩, fun u' ⟨hu', y', hy', hmul'⟩ ↦ ?_⟩
  exact congrArg Prod.fst (huniq (u', y') ⟨hu', hy', hmul'⟩)

/-- A subset `U ⊆ G` is a left transversal of `H` in `Set.univ` if and only if `U` is a left
complement of `H` in `G`. -/
theorem isLeftTransversalIn_univ_iff_isComplement (H : Subgroup G) (U : Set G) :
    IsLeftTransversalIn H U Set.univ ↔ Subgroup.IsComplement U (H : Set G) := by
  refine ⟨fun h ↦ ⟨fun p₁ p₂ heq ↦ ?_, fun g ↦ ?_⟩,
    fun hc ↦ ⟨hc.pairwiseDisjoint_smul, hc.mul_eq⟩⟩
  · have hp := h.injOn_mul (x₁ := (p₁.1.1, p₁.2.1)) (x₂ := (p₂.1.1, p₂.2.1))
      ⟨p₁.1.2, p₁.2.2⟩ ⟨p₂.1.2, p₂.2.2⟩ heq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  · obtain ⟨⟨u, y⟩, ⟨hu, hy, rfl⟩, _⟩ := h.existsUnique (Set.mem_univ g)
    exact ⟨(⟨u, hu⟩, ⟨y, hy⟩), rfl⟩

/-- If `U` is a left transversal of `H` in `X`, then `Nat.card U * Nat.card H = Nat.card X`. -/
theorem IsLeftTransversalIn.card_mul {H : Subgroup G} {U X : Set G}
    (h : IsLeftTransversalIn H U X) : Nat.card U * Nat.card H = Nat.card X :=
  (Nat.card_prod U H).symm.trans (Nat.card_congr h.mulEquiv)

/-- Disjoint target sets combine left transversals: if `U₁` is a left transversal of `H` in `X₁`,
`U₂` is a left transversal of `H` in `X₂`, and `Disjoint X₁ X₂`, then `U₁ ∪ U₂` is a left
transversal of `H` in `X₁ ∪ X₂`. -/
theorem IsLeftTransversalIn.union {H : Subgroup G} {U₁ U₂ X₁ X₂ : Set G}
    (h₁ : IsLeftTransversalIn H U₁ X₁) (h₂ : IsLeftTransversalIn H U₂ X₂)
    (hd : Disjoint X₁ X₂) : IsLeftTransversalIn H (U₁ ∪ U₂) (X₁ ∪ X₂) := by
  refine ⟨?_, by rw [Set.union_mul, h₁.2, h₂.2]⟩
  have hsmul_sub : ∀ {U X : Set G}, U * (H : Set G) = X →
      ∀ {u : G}, u ∈ U → u • (H : Set G) ⊆ X := by
    intro U X hmul u hu x ⟨y, hy, hxy⟩
    rw [← hmul, ← hxy]
    exact Set.mul_mem_mul hu hy
  rintro u₁ (hu₁ | hu₁) u₂ (hu₂ | hu₂) hne
  · exact h₁.1 hu₁ hu₂ hne
  · exact hd.mono (hsmul_sub h₁.2 hu₁) (hsmul_sub h₂.2 hu₂)
  · exact hd.symm.mono (hsmul_sub h₂.2 hu₁) (hsmul_sub h₁.2 hu₂)
  · exact h₂.1 hu₁ hu₂ hne

/-- For disjoint subsets `U₁` and `U₂`, `U₁ ∪ U₂` is a left transversal of `H` in `X` if and only
if `U₁` is a left transversal of `H` in `U₁ * H`, `U₂` is a left transversal of `H` in `U₂ * H`,
`U₁ * H` and `U₂ * H` are disjoint, and `(U₁ * H) ∪ (U₂ * H) = X`. -/
theorem isLeftTransversalIn_union_iff {H : Subgroup G} {U₁ U₂ : Set G} (hdU : Disjoint U₁ U₂)
    (X : Set G) :
    IsLeftTransversalIn H (U₁ ∪ U₂) X ↔
      IsLeftTransversalIn H U₁ (U₁ * (H : Set G)) ∧
        IsLeftTransversalIn H U₂ (U₂ * (H : Set G)) ∧
        Disjoint (U₁ * (H : Set G)) (U₂ * (H : Set G)) ∧
        U₁ * (H : Set G) ∪ U₂ * (H : Set G) = X := by
  refine ⟨fun h ↦ ⟨⟨h.1.subset Set.subset_union_left, rfl⟩,
      ⟨h.1.subset Set.subset_union_right, rfl⟩, ?_, by rw [← Set.union_mul, h.2]⟩,
    fun ⟨h₁, h₂, hdX, hX⟩ ↦ hX ▸ h₁.union h₂ hdX⟩
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨u₁, hu₁, y₁, hy₁, rfl⟩ ⟨u₂, hu₂, y₂, hy₂, heq⟩
  have hne : u₁ ≠ u₂ := fun h_eq ↦ Set.disjoint_left.mp hdU hu₁ (h_eq ▸ hu₂)
  exact Set.disjoint_left.mp
    (h.1 (Set.mem_union_left _ hu₁) (Set.mem_union_right _ hu₂) hne)
    ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩

/-- Complementary left-transversal splitting: `B` is a left transversal of `H` in `B * H` and
`A ∪ {1}` is a left transversal of `H` in `Set.univ \ (B * H)` if and only if `1 ∉ B`,
`Disjoint A B`, and `A ∪ B ∪ {1}` is a left complement of `H` in `G`. -/
theorem isLeftTransversalIn_compl_mul_iff_isComplement (H : Subgroup G) (A B : Set G) :
    (IsLeftTransversalIn H B (B * (H : Set G)) ∧
        IsLeftTransversalIn H (A ∪ {1}) (Set.univ \ (B * (H : Set G)))) ↔
      (1 : G) ∉ B ∧ Disjoint A B ∧ Subgroup.IsComplement (A ∪ B ∪ {1}) (H : Set G) := by
  have hunion_eq : A ∪ B ∪ {1} = (A ∪ {1}) ∪ B := Set.union_right_comm A B {1}
  refine ⟨fun ⟨hB, hA⟩ ↦ ?_, fun ⟨h1B, hdAB, hcomp⟩ ↦ ?_⟩
  · have hd_sets : Disjoint (Set.univ \ (B * (H : Set G))) (B * (H : Set G)) :=
      Set.disjoint_sdiff_left
    have hd_sub : Disjoint (A ∪ {1}) B := hd_sets.mono hA.subset hB.subset
    have h1B : (1 : G) ∉ B := fun h1 ↦
      Set.disjoint_left.mp hd_sub (Set.mem_union_right A rfl) h1
    have hdAB : Disjoint A B := hd_sub.mono_left Set.subset_union_left
    have huniv : (Set.univ \ (B * (H : Set G))) ∪ (B * (H : Set G)) = Set.univ :=
      Set.sdiff_union_of_subset (Set.subset_univ _)
    have htot : IsLeftTransversalIn H (A ∪ B ∪ {1}) Set.univ := by
      rw [hunion_eq, ← huniv]
      exact hA.union hB hd_sets
    exact ⟨h1B, hdAB, (isLeftTransversalIn_univ_iff_isComplement H _).mp htot⟩
  · have hd_sub : Disjoint (A ∪ {1}) B :=
      Set.disjoint_union_left.mpr ⟨hdAB, Set.disjoint_singleton_left.mpr h1B⟩
    have htot : IsLeftTransversalIn H ((A ∪ {1}) ∪ B) Set.univ := by
      rw [← hunion_eq]
      exact (isLeftTransversalIn_univ_iff_isComplement H _).mpr hcomp
    obtain ⟨hA, hB, hdX, hcov⟩ := (isLeftTransversalIn_union_iff hd_sub Set.univ).mp htot
    have hsdiff : (A ∪ {1}) * (H : Set G) = Set.univ \ (B * (H : Set G)) := by
      ext x
      refine ⟨fun hx ↦ ⟨Set.mem_univ x, Set.disjoint_left.mp hdX hx⟩, fun ⟨_, hxnot⟩ ↦ ?_⟩
      exact (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ x) |>.resolve_right hxnot
    exact ⟨hB, hsdiff ▸ hA⟩

end LeftTransversalIn

/-! ### 2. Bi-Cayley Subset Codes and Group-Level Perfect Codes -/

section BiCayleyCode

/-- The bi-Cayley vertex subset $A_0 \cup B_1 \subseteq G \oplus G$ formed from a left-copy subset
`A ⊆ G` and a right-copy subset `B ⊆ G`. -/
def biCayleyCode {G : Type*} (A B : Set G) : Set (G ⊕ G) :=
  Sum.inl '' A ∪ Sum.inr '' B

lemma biCayleyCode_def {G : Type*} (A B : Set G) :
    biCayleyCode A B = Sum.inl '' A ∪ Sum.inr '' B := rfl

@[simp, grind =]
lemma inl_mem_biCayleyCode {G : Type*} (A B : Set G) (g : G) :
    Sum.inl g ∈ biCayleyCode A B ↔ g ∈ A := by
  simp [biCayleyCode]

@[simp, grind =]
lemma inr_mem_biCayleyCode {G : Type*} (A B : Set G) (g : G) :
    Sum.inr g ∈ biCayleyCode A B ↔ g ∈ B := by
  simp [biCayleyCode]

lemma mem_biCayleyCode_iff {G : Type*} (A B : Set G) (x : G ⊕ G) :
    x ∈ biCayleyCode A B ↔ (∃ a ∈ A, Sum.inl a = x) ∨ (∃ b ∈ B, Sum.inr b = x) := by
  simp [biCayleyCode]

@[simp]
lemma preimage_inl_biCayleyCode {G : Type*} (A B : Set G) :
    Sum.inl ⁻¹' biCayleyCode A B = A := by
  ext g; simp

@[simp]
lemma preimage_inr_biCayleyCode {G : Type*} (A B : Set G) :
    Sum.inr ⁻¹' biCayleyCode A B = B := by
  ext g; simp

@[simp]
lemma biCayleyCode_empty {G : Type*} :
    biCayleyCode (∅ : Set G) (∅ : Set G) = ∅ := by
  ext (g | g) <;> simp

@[simp]
lemma biCayleyCode_univ {G : Type*} :
    biCayleyCode (Set.univ : Set G) (Set.univ : Set G) = Set.univ := by
  ext (g | g) <;> simp

/-- Swapping the two copies of `G` via `Equiv.sumComm G G` yields a canonical graph isomorphism
between `biCayleySum R L S` and `biCayleySum L R S⁻¹`. -/
@[simps!]
def biCayleySwapIso {G : Type*} [Group G] (R L S : Set G) :
    biCayleySum R L S ≃g biCayleySum L R S⁻¹ where
  toEquiv := Equiv.sumComm G G
  map_rel_iff' {u v} := by
    rcases u with g | g <;> rcases v with h | h
    · simp [biCayleySum_def]
    · change (biCayleySum L R S⁻¹).Adj (Sum.inr g) (Sum.inl h) ↔ _
      rw [biCayleySum_adj_inr_inl_iff_mem_inv, inv_inv, biCayleySum_adj_inl_inr]
    · change (biCayleySum L R S⁻¹).Adj (Sum.inl g) (Sum.inr h) ↔ _
      rw [biCayleySum_adj_inl_inr, biCayleySum_adj_inr_inl_iff_mem_inv]
    · simp [biCayleySum_def]

@[simp]
lemma image_swap_biCayleyCode {G : Type*} (A B : Set G) :
    Sum.swap '' biCayleyCode A B = biCayleyCode B A := by
  ext (g | g) <;> simp [Set.mem_image]

lemma image_sumComm_biCayleyCode {G : Type*} (A B : Set G) :
    Equiv.sumComm G G '' biCayleyCode A B = biCayleyCode B A := by
  simp

/-- Swapping the left and right copies transforms a perfect code `A_0 ∪ B_1` in `biCayleySum R L S`
into a perfect code `B_0 ∪ A_1` in `biCayleySum L R S⁻¹`. -/
theorem isPerfectCode_biCayley_swap_iff {G : Type*} [Group G] (R L S A B : Set G) :
    (biCayleySum L R S⁻¹).IsPerfectCode (biCayleyCode B A) ↔
      (biCayleySum R L S).IsPerfectCode (biCayleyCode A B) := by
  rw [← image_sumComm_biCayleyCode A B]
  exact (biCayleySwapIso R L S).isPerfectCode_image_iff

/-- Two subsets `A, B ⊆ G` form a **bi-Cayley perfect code** of `G` (`A_0 ∪ B_1` is a perfect code
of `G`) if `biCayleyCode A B` is a perfect code in `biCayleySum R L S` for some inverse-closed
subsets `R, L ⊆ G` with `1 ∉ R ∪ L` and some cross-connection subset `S ⊆ G`. -/
def IsBiCayleyPerfectCode {G : Type*} [Group G] (A B : Set G) : Prop :=
  ∃ R L S : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
    (biCayleySum R L S).IsPerfectCode (biCayleyCode A B)

lemma isBiCayleyPerfectCode_def {G : Type*} [Group G] (A B : Set G) :
    IsBiCayleyPerfectCode A B =
      (∃ R L S : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        (biCayleySum R L S).IsPerfectCode (biCayleyCode A B)) := rfl

@[simp, grind =]
lemma isBiCayleyPerfectCode_iff {G : Type*} [Group G] (A B : Set G) :
    IsBiCayleyPerfectCode A B ↔
      ∃ R L S : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        (biCayleySum R L S).IsPerfectCode (biCayleyCode A B) := Iff.rfl

/-- Symmetry of bi-Cayley perfect codes of a group: if `A_0 ∪ B_1` occurs as a perfect code in
some bi-Cayley graph over `G`, then so does `B_0 ∪ A_1`. -/
theorem IsBiCayleyPerfectCode.symm {G : Type*} [Group G] {A B : Set G}
    (h : IsBiCayleyPerfectCode A B) : IsBiCayleyPerfectCode B A := by
  obtain ⟨R, L, S, hR, hL, hRL, hperf⟩ := h
  refine ⟨L, R, S⁻¹, hL, hR, by rwa [Set.union_comm], ?_⟩
  exact (isPerfectCode_biCayley_swap_iff R L S A B).mpr hperf

/-- `A_0 ∪ B_1` is a bi-Cayley perfect code of `G` if and only if `B_0 ∪ A_1` is. -/
theorem isBiCayleyPerfectCode_comm {G : Type*} [Group G] (A B : Set G) :
    IsBiCayleyPerfectCode A B ↔ IsBiCayleyPerfectCode B A :=
  ⟨IsBiCayleyPerfectCode.symm, IsBiCayleyPerfectCode.symm⟩

end BiCayleyCode

/-! ### 3. Bi-Cayley Neighborhoods and Vertex Partition Characterization -/

section NeighborhoodAndPartition

/-- Pointwise open neighborhood of a left-copy vertex `Sum.inl x` in `biCayleySum R L S` expressed
as `biCayleyCode (R * {x}) (S * {x})`. -/
theorem neighborSet_biCayley_inl_eq_biCayleyCode {G : Type*} [Group G] {R : Set G} (L S : Set G)
    (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R) (x : G) :
    (biCayleySum R L S).neighborSet (Sum.inl x) = biCayleyCode (R * {x}) (S * {x}) :=
  neighborSet_biCayleySum_inl L S hR hR₁ x

/-- Pointwise open neighborhood of a right-copy vertex `Sum.inr x` in `biCayleySum R L S` expressed
as `biCayleyCode (S⁻¹ * {x}) (L * {x})`. -/
theorem neighborSet_biCayley_inr_eq_biCayleyCode {G : Type*} [Group G] (R : Set G) {L : Set G}
    (S : Set G) (hL : L⁻¹ = L) (hL₁ : (1 : G) ∉ L) (x : G) :
    (biCayleySum R L S).neighborSet (Sum.inr x) = biCayleyCode (S⁻¹ * {x}) (L * {x}) := by
  rw [neighborSet_biCayleySum_inr R S hL hL₁ x, biCayleyCode_def, Set.union_comm]

private lemma mem_set_mul_iff_mul_inv {G : Type*} [Group G] {T A : Set G} {y : G} :
    y ∈ T * A ↔ ∃ a ∈ A, y * a⁻¹ ∈ T := by
  rw [Set.mem_mul]
  refine ⟨?_, fun ⟨a, ha, hy⟩ ↦ ⟨y * a⁻¹, hy, a, ha, inv_mul_cancel_right y a⟩⟩
  rintro ⟨t, ht, a, ha, rfl⟩
  exact ⟨a, ha, by rwa [mul_inv_cancel_right]⟩

/-- Open neighborhood of a bi-Cayley subset pair `biCayleyCode A B` in `biCayleySum R L S` when `R`
and `L` are inverse-closed and `1 ∉ R ∪ L`. -/
theorem setNeighborSet_biCayleyCode {G : Type*} [Group G] {R L : Set G} (S A B : Set G)
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L) :
    (biCayleySum R L S).setNeighborSet (biCayleyCode A B) =
      biCayleyCode (R * A ∪ S⁻¹ * B) (S * A ∪ L * B) := by
  have hR₁ : (1 : G) ∉ R := fun h ↦ hRL (Set.mem_union_left L h)
  have hL₁ : (1 : G) ∉ L := fun h ↦ hRL (Set.mem_union_right R h)
  ext (y | y)
  · rw [mem_setNeighborSet, inl_mem_biCayleyCode, Set.mem_union,
      mem_set_mul_iff_mul_inv, mem_set_mul_iff_mul_inv]
    refine ⟨?_, ?_⟩
    · rintro ⟨a | b, hc, hadj⟩
      · rw [inl_mem_biCayleyCode] at hc
        rw [biCayleySum_adj_inl_inl L S hR hR₁] at hadj
        exact Or.inl ⟨a, hc, hadj⟩
      · rw [inr_mem_biCayleyCode] at hc
        rw [biCayleySum_adj_inr_inl_iff_mem_inv] at hadj
        exact Or.inr ⟨b, hc, hadj⟩
    · rintro (⟨a, ha, hy⟩ | ⟨b, hb, hy⟩)
      · exact ⟨Sum.inl a, (inl_mem_biCayleyCode A B a).mpr ha,
          (biCayleySum_adj_inl_inl L S hR hR₁ a y).mpr hy⟩
      · exact ⟨Sum.inr b, (inr_mem_biCayleyCode A B b).mpr hb,
          (biCayleySum_adj_inr_inl_iff_mem_inv R L S b y).mpr hy⟩
  · rw [mem_setNeighborSet, inr_mem_biCayleyCode, Set.mem_union,
      mem_set_mul_iff_mul_inv, mem_set_mul_iff_mul_inv]
    refine ⟨?_, ?_⟩
    · rintro ⟨a | b, hc, hadj⟩
      · rw [inl_mem_biCayleyCode] at hc
        rw [biCayleySum_adj_inl_inr] at hadj
        exact Or.inl ⟨a, hc, hadj⟩
      · rw [inr_mem_biCayleyCode] at hc
        rw [biCayleySum_adj_inr_inr R S hL hL₁] at hadj
        exact Or.inr ⟨b, hc, hadj⟩
    · rintro (⟨a, ha, hy⟩ | ⟨b, hb, hy⟩)
      · exact ⟨Sum.inl a, (inl_mem_biCayleyCode A B a).mpr ha,
          (biCayleySum_adj_inl_inr R L S a y).mpr hy⟩
      · exact ⟨Sum.inr b, (inr_mem_biCayleyCode A B b).mpr hb,
          (biCayleySum_adj_inr_inr R S hL hL₁ b y).mpr hy⟩

/-- Indexed open-neighborhood partition characterization of perfect codes: a vertex set `C` is a
perfect code in `Γ` if and only if the `Option C`-indexed family sending `none` to `C` and
`some c` to `Γ.neighborSet c` is pairwise disjoint and covers `Set.univ`. -/
theorem isPerfectCode_iff_option_neighborSet_partition {V : Type*} (Γ : SimpleGraph V)
    (C : Set V) :
    Γ.IsPerfectCode C ↔
      Pairwise (Function.onFun Disjoint fun i : Option C ↦ i.elim C fun c ↦ Γ.neighborSet c.1) ∧
        (⋃ i : Option C, i.elim C fun c ↦ Γ.neighborSet c.1) = Set.univ := by
  let F : Option C → Set V := fun i ↦ i.elim C fun c ↦ Γ.neighborSet c.1
  have hiUnion : (⋃ i : Option C, F i) = C ∪ ⋃ c ∈ C, Γ.neighborSet c := by
    ext v
    simp only [F, Set.mem_iUnion, Set.mem_union, Option.exists, Subtype.exists]
    rfl
  refine ⟨fun h ↦ ⟨?_, hiUnion.trans h.union_iUnion_neighborSet_eq_univ⟩,
    fun ⟨hdisj, hcov⟩ ↦ ?_⟩
  · rintro (_ | c₁) (_ | c₂) hne
    · exact False.elim (hne rfl)
    · exact h.disjoint_neighborSet c₂.2
    · exact (h.disjoint_neighborSet c₁.2).symm
    · exact h.pairwiseDisjoint_neighborSet c₁.2 c₂.2 fun heq ↦ hne (congrArg some (Subtype.ext heq))
  · rw [isPerfectCode_iff]
    refine ⟨fun u hu w hw _ hadj ↦ ?_, fun v hv ↦ ?_⟩
    · have hdisj_u : Disjoint C (Γ.neighborSet u) :=
        hdisj (i := none) (j := some ⟨u, hu⟩) (fun h ↦ by cases h)
      exact Set.disjoint_left.mp hdisj_u hw hadj
    · have hv_mem : v ∈ C ∪ ⋃ c ∈ C, Γ.neighborSet c := hiUnion ▸ hcov.symm ▸ Set.mem_univ v
      obtain ⟨c, hc, hadj⟩ := Set.mem_iUnion₂.mp (hv_mem.resolve_left hv)
      refine ⟨c, ⟨hc, hadj.symm⟩, fun c' ⟨hc', hadj'⟩ ↦ by_contra fun hne ↦ ?_⟩
      have hdisj_cc' : Disjoint (Γ.neighborSet c') (Γ.neighborSet c) :=
        hdisj (i := some ⟨c', hc'⟩) (j := some ⟨c, hc⟩) fun heq ↦
          hne (Subtype.ext_iff.mp (Option.some.inj heq))
      exact Set.disjoint_left.mp hdisj_cc' hadj'.symm hadj

/-- For a finite nonempty perfect code `C` with no isolated codewords, the family
`insert C (Γ.neighborSet '' C)` is a set partition of `V` of cardinality `Nat.card C + 1`. -/
theorem isPartition_and_card_insert_image_neighborSet {V : Type*}
    {Γ : SimpleGraph V} {C : Set V} [Finite C] (h : Γ.IsPerfectCode C) (hC : C.Nonempty)
    (hnb : ∀ c ∈ C, (Γ.neighborSet c).Nonempty) :
    Setoid.IsPartition (insert C (Γ.neighborSet '' C)) ∧
      Nat.card (insert C (Γ.neighborSet '' C) : Set (Set V)) = Nat.card C + 1 :=
  ⟨h.isPartition_insert_image_neighborSet hC hnb, h.card_insert_image_neighborSet hC hnb⟩

end NeighborhoodAndPartition

/-! ### 4. Subgroup Left-Transversal Characterization and Vertex Decomposition -/

section SubgroupBiCayley

variable {G : Type*} [Group G]

private lemma mem_closedNeighborSet_biCayley_inl_inl {R : Set G} (L S : Set G)
    (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R) (h g : G) :
    Sum.inl g ∈ (biCayleySum R L S).closedNeighborSet (Sum.inl h) ↔ g * h⁻¹ ∈ R ∪ {1} := by
  rw [mem_closedNeighborSet, Sum.inl.injEq, biCayleySum_adj_inl_inl L S hR hR₁, Set.mem_union,
    Set.mem_singleton_iff, mul_inv_eq_one, or_comm]

private lemma mem_closedNeighborSet_biCayley_inr_inl (R L S : Set G) (k g : G) :
    Sum.inl g ∈ (biCayleySum R L S).closedNeighborSet (Sum.inr k) ↔ g * k⁻¹ ∈ S⁻¹ := by
  rw [mem_closedNeighborSet, biCayleySum_adj_inr_inl_iff_mem_inv]
  simp

private lemma leftTransversal_of_closedNeighborSet_inl {R L S : Set G}
    (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R) {H K : Subgroup G}
    (huniq_inl : ∀ g : G, ∃! c, c ∈ biCayleyCode (H : Set G) (K : Set G) ∧
      Sum.inl g ∈ (biCayleySum R L S).closedNeighborSet c) :
    IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set G)) ∧
      IsLeftTransversalIn H (R ∪ {1}) (Set.univ \ (S⁻¹ * (K : Set G))) := by
  have hinj_SK : Set.InjOn (fun p : G × G ↦ p.1 * p.2) (S⁻¹ ×ˢ (K : Set G)) := by
    rintro ⟨t₁, k₁⟩ ⟨ht₁, hk₁⟩ ⟨t₂, k₂⟩ ⟨ht₂, hk₂⟩ (hmul : t₁ * k₁ = t₂ * k₂)
    have hc₁ : Sum.inl (t₁ * k₁) ∈ (biCayleySum R L S).closedNeighborSet (Sum.inr k₁) := by
      rw [mem_closedNeighborSet_biCayley_inr_inl, mul_inv_cancel_right]; exact ht₁
    have hc₂ : Sum.inl (t₁ * k₁) ∈ (biCayleySum R L S).closedNeighborSet (Sum.inr k₂) := by
      rw [hmul, mem_closedNeighborSet_biCayley_inr_inl, mul_inv_cancel_right]; exact ht₂
    have hk_eq : k₁ = k₂ := Sum.inr.inj <|
      (huniq_inl (t₁ * k₁)).unique ⟨(inr_mem_biCayleyCode _ _ k₁).mpr hk₁, hc₁⟩
        ⟨(inr_mem_biCayleyCode _ _ k₂).mpr hk₂, hc₂⟩
    subst hk_eq
    exact Prod.ext (mul_right_cancel hmul) rfl
  have hinj_RH : Set.InjOn (fun p : G × G ↦ p.1 * p.2) ((R ∪ {1}) ×ˢ (H : Set G)) := by
    rintro ⟨r₁, h₁⟩ ⟨hr₁, hh₁⟩ ⟨r₂, h₂⟩ ⟨hr₂, hh₂⟩ (hmul : r₁ * h₁ = r₂ * h₂)
    have hc₁ : Sum.inl (r₁ * h₁) ∈ (biCayleySum R L S).closedNeighborSet (Sum.inl h₁) := by
      rw [mem_closedNeighborSet_biCayley_inl_inl L S hR hR₁, mul_inv_cancel_right]; exact hr₁
    have hc₂ : Sum.inl (r₁ * h₁) ∈ (biCayleySum R L S).closedNeighborSet (Sum.inl h₂) := by
      rw [hmul, mem_closedNeighborSet_biCayley_inl_inl L S hR hR₁, mul_inv_cancel_right]; exact hr₂
    have hh_eq : h₁ = h₂ := Sum.inl.inj <|
      (huniq_inl (r₁ * h₁)).unique ⟨(inl_mem_biCayleyCode _ _ h₁).mpr hh₁, hc₁⟩
        ⟨(inl_mem_biCayleyCode _ _ h₂).mpr hh₂, hc₂⟩
    subst hh_eq
    exact Prod.ext (mul_right_cancel hmul) rfl
  have hmul_RH : (R ∪ {1}) * (H : Set G) = Set.univ \ (S⁻¹ * (K : Set G)) := by
    ext g
    refine ⟨?_, fun ⟨_, hgnot⟩ ↦ ?_⟩
    · rintro ⟨r, hr, h, hh, rfl⟩
      refine ⟨Set.mem_univ _, ?_⟩
      rintro ⟨t, ht, k, hk, hmul⟩
      dsimp only at hmul
      have hc₁ : Sum.inl (r * h) ∈ (biCayleySum R L S).closedNeighborSet (Sum.inl h) := by
        rw [mem_closedNeighborSet_biCayley_inl_inl L S hR hR₁, mul_inv_cancel_right]; exact hr
      have hc₂ : Sum.inl (r * h) ∈ (biCayleySum R L S).closedNeighborSet (Sum.inr k) := by
        rw [← hmul, mem_closedNeighborSet_biCayley_inr_inl, mul_inv_cancel_right]; exact ht
      have heq := (huniq_inl (r * h)).unique
        ⟨(inl_mem_biCayleyCode _ _ h).mpr hh, hc₁⟩
        ⟨(inr_mem_biCayleyCode _ _ k).mpr hk, hc₂⟩
      cases heq
    · obtain ⟨c, ⟨hc, hgc⟩, _⟩ := huniq_inl g
      rcases c with h | k
      · rw [inl_mem_biCayleyCode] at hc
        rw [mem_closedNeighborSet_biCayley_inl_inl L S hR hR₁] at hgc
        exact ⟨g * h⁻¹, hgc, h, hc, inv_mul_cancel_right g h⟩
      · rw [inr_mem_biCayleyCode] at hc
        rw [mem_closedNeighborSet_biCayley_inr_inl] at hgc
        exact False.elim (hgnot ⟨g * k⁻¹, hgc, k, hc, inv_mul_cancel_right g k⟩)
  exact ⟨(isLeftTransversalIn_iff_injOn_mul K S⁻¹ _).mpr ⟨hinj_SK, rfl⟩,
    (isLeftTransversalIn_iff_injOn_mul H (R ∪ {1}) _).mpr ⟨hinj_RH, hmul_RH⟩⟩

private lemma existsUnique_closedNeighborSet_inl_of_leftTransversal {R L S : Set G}
    (hR : R⁻¹ = R) (hR₁ : (1 : G) ∉ R) {H K : Subgroup G}
    (hSK : IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set G)))
    (hRH : IsLeftTransversalIn H (R ∪ {1}) (Set.univ \ (S⁻¹ * (K : Set G)))) (g : G) :
    ∃! c, c ∈ biCayleyCode (H : Set G) (K : Set G) ∧
      Sum.inl g ∈ (biCayleySum R L S).closedNeighborSet c := by
  by_cases hg : g ∈ S⁻¹ * (K : Set G)
  · obtain ⟨⟨t, k⟩, ⟨ht, hk, htk⟩, huniq⟩ := hSK.existsUnique hg
    refine ⟨Sum.inr k, ⟨(inr_mem_biCayleyCode _ _ k).mpr hk, ?_⟩, fun c ⟨hc, hgc⟩ ↦ ?_⟩
    · rw [mem_closedNeighborSet_biCayley_inr_inl, ← htk, mul_inv_cancel_right]; exact ht
    · rcases c with h' | k'
      · rw [inl_mem_biCayleyCode] at hc
        rw [mem_closedNeighborSet_biCayley_inl_inl L S hR hR₁] at hgc
        have hmem_sdiff : g ∈ Set.univ \ (S⁻¹ * (K : Set G)) :=
          hRH.2 ▸ ⟨g * h'⁻¹, hgc, h', hc, inv_mul_cancel_right g h'⟩
        exact False.elim (hmem_sdiff.2 hg)
      · rw [inr_mem_biCayleyCode] at hc
        rw [mem_closedNeighborSet_biCayley_inr_inl] at hgc
        have hp := huniq (g * k'⁻¹, k') ⟨hgc, hc, inv_mul_cancel_right g k'⟩
        exact congrArg Sum.inr (congrArg Prod.snd hp)
  · have hg_sdiff : g ∈ Set.univ \ (S⁻¹ * (K : Set G)) := ⟨Set.mem_univ g, hg⟩
    obtain ⟨⟨r, h⟩, ⟨hr, hh, hrh⟩, huniq⟩ := hRH.existsUnique hg_sdiff
    refine ⟨Sum.inl h, ⟨(inl_mem_biCayleyCode _ _ h).mpr hh, ?_⟩, fun c ⟨hc, hgc⟩ ↦ ?_⟩
    · rw [mem_closedNeighborSet_biCayley_inl_inl L S hR hR₁, ← hrh, mul_inv_cancel_right]; exact hr
    · rcases c with h' | k'
      · rw [inl_mem_biCayleyCode] at hc
        rw [mem_closedNeighborSet_biCayley_inl_inl L S hR hR₁] at hgc
        have hp := huniq (g * h'⁻¹, h') ⟨hgc, hc, inv_mul_cancel_right g h'⟩
        exact congrArg Sum.inl (congrArg Prod.snd hp)
      · rw [inr_mem_biCayleyCode] at hc
        rw [mem_closedNeighborSet_biCayley_inr_inl] at hgc
        exact False.elim (hg ⟨g * k'⁻¹, hgc, k', hc, inv_mul_cancel_right g k'⟩)

/-- **Left-transversal criterion for subgroup perfect codes in bi-Cayley graphs**: for
inverse-closed subsets `R, L ⊆ G` with `1 ∉ R ∪ L`, a subgroup pair `H_0 ∪ K_1` is a perfect code
in `biCayleySum R L S` if and only if `S⁻¹` is a left transversal of `K` in `S⁻¹ * K`, `S` is a left
transversal of `H` in `S * H`, `R ∪ {1}` is a left transversal of `H` in `G \ (S⁻¹ * K)`, and
`L ∪ {1}` is a left transversal of `K` in `G \ (S * H)`. -/
theorem isPerfectCode_biCayley_biCayleyCode_iff {R L S : Set G}
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L) (H K : Subgroup G) :
    (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G)) ↔
      IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set G)) ∧
        IsLeftTransversalIn H S (S * (H : Set G)) ∧
        IsLeftTransversalIn H (R ∪ {1}) (Set.univ \ (S⁻¹ * (K : Set G))) ∧
        IsLeftTransversalIn K (L ∪ {1}) (Set.univ \ (S * (H : Set G))) := by
  have hR₁ : (1 : G) ∉ R := fun h ↦ hRL (Set.mem_union_left L h)
  have hL₁ : (1 : G) ∉ L := fun h ↦ hRL (Set.mem_union_right R h)
  refine ⟨fun hperf ↦ ?_, fun ⟨hSK, hSH, hRH, hLK⟩ ↦ ?_⟩
  · have hperf_swap : (biCayleySum L R S⁻¹).IsPerfectCode (biCayleyCode (K : Set G) (H : Set G)) :=
      (isPerfectCode_biCayley_swap_iff R L S (H : Set G) (K : Set G)).mpr hperf
    have hun_left := isPerfectCode_iff_existsUnique_closedNeighborSet.mp hperf
    have hun_right := isPerfectCode_iff_existsUnique_closedNeighborSet.mp hperf_swap
    obtain ⟨hSK, hRH⟩ :=
      leftTransversal_of_closedNeighborSet_inl hR hR₁ fun g ↦ hun_left (Sum.inl g)
    obtain ⟨hSH, hLK⟩ :=
      leftTransversal_of_closedNeighborSet_inl hL hL₁ fun g ↦ hun_right (Sum.inl g)
    rw [inv_inv] at hSH hLK
    exact ⟨hSK, hSH, hRH, hLK⟩
  · rw [isPerfectCode_iff_existsUnique_closedNeighborSet]
    rintro (g | g)
    · exact existsUnique_closedNeighborSet_inl_of_leftTransversal hR hR₁ hSK hRH g
    · have hSH' : IsLeftTransversalIn H (S⁻¹)⁻¹ ((S⁻¹)⁻¹ * (H : Set G)) := by
        rwa [inv_inv]
      have hLK' : IsLeftTransversalIn K (L ∪ {1}) (Set.univ \ ((S⁻¹)⁻¹ * (H : Set G))) := by
        rwa [inv_inv]
      obtain ⟨c, ⟨hc, hgc⟩, huniq⟩ :=
        existsUnique_closedNeighborSet_inl_of_leftTransversal hL hL₁ hSH' hLK' g
      let e := biCayleySwapIso R L S
      have he_mem : ∀ x : G ⊕ G,
          e.symm x ∈ biCayleyCode (H : Set G) (K : Set G) ↔
            x ∈ biCayleyCode (K : Set G) (H : Set G) := by
        rintro (x | x) <;> simp [e]
      have he_closed : ∀ x : G ⊕ G,
          Sum.inr g ∈ (biCayleySum R L S).closedNeighborSet (e.symm x) ↔
            Sum.inl g ∈ (biCayleySum L R S⁻¹).closedNeighborSet x := fun x ↦ by
        have himg := e.symm.image_closedNeighborSet x
        refine ⟨fun hmem ↦ ?_, fun hmem ↦ himg ▸ ⟨Sum.inl g, hmem, rfl⟩⟩
        rw [← himg] at hmem
        obtain ⟨u, hu, hu_eq⟩ := hmem
        have hu_inl : u = Sum.inl g := e.symm.injective hu_eq
        exact hu_inl ▸ hu
      refine ⟨e.symm c, ⟨(he_mem c).mpr hc, (he_closed c).mpr hgc⟩, fun d ⟨hd, hgd⟩ ↦ ?_⟩
      have hd_mem : e d ∈ biCayleyCode (K : Set G) (H : Set G) :=
        (he_mem (e d)).mp (by simpa only [e.symm_apply_apply] using hd)
      have hgd_closed : Sum.inl g ∈ (biCayleySum L R S⁻¹).closedNeighborSet (e d) :=
        (he_closed (e d)).mp (by simpa only [e.symm_apply_apply] using hgd)
      have hd_eq : e d = c := huniq (e d) ⟨hd_mem, hgd_closed⟩
      exact e.injective (hd_eq.trans (e.apply_symm_apply c).symm)

/-- Existential group-level left-transversal characterization of when `H_0 ∪ K_1` is a subgroup
perfect code of `G`. -/
theorem isBiCayleyPerfectCode_subgroup_iff (H K : Subgroup G) :
    IsBiCayleyPerfectCode (H : Set G) (K : Set G) ↔
      ∃ R L S : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set G)) ∧
        IsLeftTransversalIn H S (S * (H : Set G)) ∧
        IsLeftTransversalIn H (R ∪ {1}) (Set.univ \ (S⁻¹ * (K : Set G))) ∧
        IsLeftTransversalIn K (L ∪ {1}) (Set.univ \ (S * (H : Set G))) := by
  rw [isBiCayleyPerfectCode_iff]
  refine exists_congr fun R ↦ exists_congr fun L ↦ exists_congr fun S ↦ ?_
  refine ⟨fun ⟨hR, hL, hRL, hperf⟩ ↦ ⟨hR, hL, hRL,
      (isPerfectCode_biCayley_biCayleyCode_iff hR hL hRL H K).mp hperf⟩,
    fun ⟨hR, hL, hRL, h1, h2, h3, h4⟩ ↦ ⟨hR, hL, hRL,
      (isPerfectCode_biCayley_biCayleyCode_iff hR hL hRL H K).mpr ⟨h1, h2, h3, h4⟩⟩⟩

private lemma three_part_group_partition_of_leftTransversal {A B : Set G} (hA₁ : (1 : G) ∉ A)
    {H K : Subgroup G}
    (hAH : IsLeftTransversalIn H (A ∪ {1}) (Set.univ \ (B * (K : Set G)))) :
    IsLeftTransversalIn H A (A * (H : Set G)) ∧
      Disjoint (A * (H : Set G)) (H : Set G) ∧
      Disjoint (A * (H : Set G)) (B * (K : Set G)) ∧
      Disjoint (H : Set G) (B * (K : Set G)) ∧
      A * (H : Set G) ∪ (B * (K : Set G)) ∪ (H : Set G) = Set.univ := by
  have hdA1 : Disjoint A ({1} : Set G) := Set.disjoint_singleton_right.mpr hA₁
  obtain ⟨hA, _, hd_AH_1H, hcov_sdiff⟩ :=
    (isLeftTransversalIn_union_iff hdA1 (Set.univ \ (B * (K : Set G)))).mp hAH
  have h1H : ({1} : Set G) * (H : Set G) = (H : Set G) := by ext x; simp
  rw [h1H] at hd_AH_1H hcov_sdiff
  have hd_sdiff : Disjoint (Set.univ \ (B * (K : Set G))) (B * (K : Set G)) :=
    Set.disjoint_sdiff_left
  rw [← hcov_sdiff] at hd_sdiff
  obtain ⟨hd_AH_BK, hd_H_BK⟩ := Set.disjoint_union_left.mp hd_sdiff
  have huniv : A * (H : Set G) ∪ (B * (K : Set G)) ∪ (H : Set G) = Set.univ := by
    calc A * (H : Set G) ∪ (B * (K : Set G)) ∪ (H : Set G)
        = (A * (H : Set G) ∪ (H : Set G)) ∪ (B * (K : Set G)) := Set.union_right_comm _ _ _
      _ = (Set.univ \ (B * (K : Set G))) ∪ (B * (K : Set G)) := by rw [hcov_sdiff]
      _ = Set.univ := Set.sdiff_union_of_subset (Set.subset_univ _)
  exact ⟨hA, hd_AH_1H, hd_AH_BK, hd_H_BK, huniv⟩

/-- **Six-part vertex decomposition for bi-Cayley subgroup perfect codes**: if `H_0 ∪ K_1` is a
perfect code in `biCayleySum R L S` (`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`), then `R` and `S` are left
transversals of `H` in `R * H` and `S * H`, `L` and `S⁻¹` are left transversals of `K` in `L * K`
and `S⁻¹ * K`, and the six vertex sets `(R * H)_0`, `(S * H)_1`, `(L * K)_1`, `(S⁻¹ * K)_0`,
`H_0`, `K_1` are pairwise disjoint with union `Set.univ`. -/
theorem vertex_biCayley_partition_of_isPerfectCode {R L S : Set G}
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L) {H K : Subgroup G}
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    IsLeftTransversalIn H R (R * (H : Set G)) ∧
      IsLeftTransversalIn H S (S * (H : Set G)) ∧
      IsLeftTransversalIn K L (L * (K : Set G)) ∧
      IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set G)) ∧
      List.Pairwise Disjoint
        [Sum.inl '' (R * (H : Set G)), Sum.inr '' (S * (H : Set G)),
         Sum.inr '' (L * (K : Set G)), Sum.inl '' (S⁻¹ * (K : Set G)),
         Sum.inl '' (H : Set G), Sum.inr '' (K : Set G)] ∧
      (Sum.inl '' (R * (H : Set G))) ∪ (Sum.inr '' (S * (H : Set G))) ∪
          (Sum.inr '' (L * (K : Set G))) ∪ (Sum.inl '' (S⁻¹ * (K : Set G))) ∪
          (Sum.inl '' (H : Set G)) ∪ (Sum.inr '' (K : Set G)) = Set.univ := by
  have hR₁ : (1 : G) ∉ R := fun h ↦ hRL (Set.mem_union_left L h)
  have hL₁ : (1 : G) ∉ L := fun h ↦ hRL (Set.mem_union_right R h)
  obtain ⟨hSK, hSH, hRH, hLK⟩ :=
    (isPerfectCode_biCayley_biCayleyCode_iff hR hL hRL H K).mp hperf
  obtain ⟨hR_tr, hd_RH_H, hd_RH_SK, hd_H_SK, huniv_L⟩ :=
    three_part_group_partition_of_leftTransversal hR₁ hRH
  obtain ⟨hL_tr, hd_LK_K, hd_LK_SH, hd_K_SH, huniv_R⟩ :=
    three_part_group_partition_of_leftTransversal hL₁ hLK
  have hd_inl_inr : ∀ X Y : Set G, Disjoint (Sum.inl '' X) (Sum.inr '' Y) := fun X Y ↦
    Set.disjoint_left.mpr fun _ ⟨_, _, hx⟩ ⟨_, _, hy⟩ ↦ (by cases hx.trans hy.symm)
  have hd_inl : ∀ {X Y : Set G}, Disjoint X Y →
      Disjoint (Sum.inl '' X : Set (G ⊕ G)) (Sum.inl '' Y) :=
    fun hd ↦ Set.disjoint_image_of_injective Sum.inl_injective hd
  have hd_inr : ∀ {X Y : Set G}, Disjoint X Y →
      Disjoint (Sum.inr '' X : Set (G ⊕ G)) (Sum.inr '' Y) :=
    fun hd ↦ Set.disjoint_image_of_injective Sum.inr_injective hd
  refine ⟨hR_tr, hSH, hL_tr, hSK, ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨hd_inl_inr _ _, hd_inl_inr _ _, hd_inl hd_RH_SK, hd_inl hd_RH_H, hd_inl_inr _ _⟩,
      ⟨hd_inr hd_LK_SH.symm, (hd_inl_inr _ _).symm, (hd_inl_inr _ _).symm, hd_inr hd_K_SH.symm⟩,
      ⟨(hd_inl_inr _ _).symm, (hd_inl_inr _ _).symm, hd_inr hd_LK_K⟩,
      ⟨hd_inl hd_H_SK.symm, hd_inl_inr _ _⟩,
      ⟨hd_inl_inr _ _, fun _ ↦ False.elim⟩⟩
  · ext (g | g)
    · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
        and_false, exists_false, or_false, Set.mem_univ, iff_true]
      have hg : g ∈ R * (H : Set G) ∪ (S⁻¹ * (K : Set G)) ∪ (H : Set G) :=
        huniv_L.symm ▸ Set.mem_univ g
      exact hg
    · simp only [Set.mem_union, Set.mem_image, Sum.inr.injEq, exists_eq_right, reduceCtorEq,
        and_false, exists_false, false_or, or_false, Set.mem_univ, iff_true]
      have hg : g ∈ L * (K : Set G) ∪ (S * (H : Set G)) ∪ (K : Set G) :=
        huniv_R.symm ▸ Set.mem_univ g
      rcases hg with (hg | hg) | hg
      · exact Or.inl (Or.inr hg)
      · exact Or.inl (Or.inl hg)
      · exact Or.inr hg

/-! ### 5. Diagonal Subgroup Perfect Codes: Counterexamples and Repaired Criterion -/

/-- **Counterexample on $\mathbb{Z}/2\mathbb{Z}$ to the unguarded diagonal converse**: for the
trivial subgroup `H = ⊥` of `Multiplicative (ZMod 2)` with `R = L = S = {ofAdd 1}`, the graph
`biCayleySum R L S` is connected (`C_4`), `1 ∉ R ∪ L`, `1 ∉ S`, and both `R ∪ S⁻¹ ∪ {1}` and
`L ∪ S ∪ {1}` are left complements of `H`, yet `H_0 ∪ H_1` is not a perfect code because `R` and
`S⁻¹` overlap at `ofAdd 1`. -/
theorem not_isPerfectCode_biCayley_zmod_two_overlap :
    let R : Set (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd 1}
    let L : Set (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd 1}
    let S : Set (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd 1}
    let H : Subgroup (Multiplicative (ZMod 2)) := ⊥
    R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : Multiplicative (ZMod 2)) ∉ R ∪ L ∧
      (1 : Multiplicative (ZMod 2)) ∉ S ∧
      (biCayleySum R L S).Connected ∧
      Subgroup.IsComplement (R ∪ S⁻¹ ∪ {1}) (H : Set (Multiplicative (ZMod 2))) ∧
      Subgroup.IsComplement (L ∪ S ∪ {1}) (H : Set (Multiplicative (ZMod 2))) ∧
      ¬ (biCayleySum R L S).IsPerfectCode
        (biCayleyCode (H : Set (Multiplicative (ZMod 2)))
          (H : Set (Multiplicative (ZMod 2)))) := by
  dsimp only
  let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg1_inv : g1⁻¹ = g1 := by decide
  have hR_inv : ({g1} : Set (Multiplicative (ZMod 2)))⁻¹ = {g1} := by
    rw [Set.inv_singleton, hg1_inv]
  have h1_not_RL : (1 : Multiplicative (ZMod 2)) ∉ ({g1} : Set _) ∪ {g1} := by decide
  have h1_not_S : (1 : Multiplicative (ZMod 2)) ∉ ({g1} : Set _) := by decide
  have huniv : ({g1} : Set (Multiplicative (ZMod 2))) ∪ {g1} ∪ {1} = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    generalize ha : x.toAdd = a; fin_cases a
    · exact Or.inr (Multiplicative.toAdd.injective ha)
    · exact Or.inl (Or.inl (Multiplicative.toAdd.injective ha))
  have hcomp_L : Subgroup.IsComplement (({g1} : Set _) ∪ {g1} ∪ {1})
      ((⊥ : Subgroup (Multiplicative (ZMod 2))) : Set (Multiplicative (ZMod 2))) := by
    rw [huniv, Subgroup.coe_bot]; exact Subgroup.isComplement_univ_singleton
  have hconn : (biCayleySum ({g1} : Set _) {g1} {g1}).Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inl 1, fun u ↦ ?_⟩
    have hadj00 : (biCayleySum ({g1} : Set _) {g1} {g1}).Adj (Sum.inl 1) (Sum.inl g1) := by
      rw [biCayleySum_adj_inl_inl _ _ hR_inv h1_not_S]; decide
    have hadj01 : (biCayleySum ({g1} : Set _) {g1} {g1}).Adj (Sum.inl 1) (Sum.inr g1) := by
      rw [biCayleySum_adj_inl_inr]; decide
    have hadj11 : (biCayleySum ({g1} : Set _) {g1} {g1}).Adj (Sum.inr g1) (Sum.inr 1) := by
      rw [biCayleySum_adj_inr_inr _ _ hR_inv h1_not_S]; decide
    rcases u with x | x <;> generalize hx : x.toAdd = a <;> fin_cases a
    · exact (Multiplicative.toAdd.injective hx : x = 1) ▸ Reachable.refl _
    · exact (Multiplicative.toAdd.injective hx : x = g1) ▸ hadj00.reachable
    · exact (Multiplicative.toAdd.injective hx : x = 1) ▸ hadj01.reachable.trans hadj11.reachable
    · exact (Multiplicative.toAdd.injective hx : x = g1) ▸ hadj01.reachable
  have hnot_perf : ¬ (biCayleySum ({g1} : Set _) {g1} {g1}).IsPerfectCode
      (biCayleyCode ((⊥ : Subgroup (Multiplicative (ZMod 2))) : Set _)
        ((⊥ : Subgroup (Multiplicative (ZMod 2))) : Set _)) := by
    intro hperf
    have hg_not : Sum.inl g1 ∉ biCayleyCode ((⊥ : Subgroup (Multiplicative (ZMod 2))) : Set _)
        ((⊥ : Subgroup (Multiplicative (ZMod 2))) : Set _) := by
      rw [inl_mem_biCayleyCode, SetLike.mem_coe, Subgroup.mem_bot]; decide
    obtain ⟨_, _, huniq⟩ := hperf.existsUnique_adj hg_not
    have hadj_l : (biCayleySum ({g1} : Set _) {g1} {g1}).Adj (Sum.inl g1) (Sum.inl 1) := by
      rw [biCayleySum_adj_inl_inl _ _ hR_inv h1_not_S]; decide
    have hadj_r : (biCayleySum ({g1} : Set _) {g1} {g1}).Adj (Sum.inl g1) (Sum.inr 1) := by
      rw [biCayleySum_adj_inl_inr]; decide
    have heq₁ := huniq (Sum.inl 1) ⟨(inl_mem_biCayleyCode _ _ 1).mpr (Subgroup.one_mem ⊥), hadj_l⟩
    have heq₂ := huniq (Sum.inr 1) ⟨(inr_mem_biCayleyCode _ _ 1).mpr (Subgroup.one_mem ⊥), hadj_r⟩
    cases heq₁.trans heq₂.symm
  exact ⟨hR_inv, hR_inv, h1_not_RL, h1_not_S, hconn, by rwa [hR_inv], hcomp_L, hnot_perf⟩

private lemma mem_zpowers_sr_zero_iff (x : DihedralGroup 3) :
    x ∈ Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3) ↔
      x = 1 ∨ x = DihedralGroup.sr 0 := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨?_, fun hx ↦ hx.elim (fun h ↦ ⟨0, by rw [zpow_zero, h]⟩)
    fun h ↦ ⟨1, by rw [zpow_one, h]⟩⟩
  rintro ⟨k, rfl⟩
  have h2 : (DihedralGroup.sr 0 : DihedralGroup 3) ^ (2 : ℤ) = 1 := by decide
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact Or.inl (by rw [show m + m = 2 * m by ring, zpow_mul, h2, one_zpow])
  · exact Or.inr (by rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one])

private lemma isComplement_zpowers_sr_zero_of_forall (T : Set (DihedralGroup 3))
    (hex : ∀ g : DihedralGroup 3,
      ∃ t ∈ T, ∃ h : DihedralGroup 3, (h = 1 ∨ h = DihedralGroup.sr 0) ∧ t * h = g ∧
        ∀ t' ∈ T, ∀ h' : DihedralGroup 3, (h' = 1 ∨ h' = DihedralGroup.sr 0) →
          t' * h' = g → t' = t ∧ h' = h) :
    Subgroup.IsComplement T
      (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3) : Set (DihedralGroup 3)) := by
  rw [Subgroup.isComplement_iff_existsUnique]
  intro g
  obtain ⟨t, ht, h, hh, hmul, huniq⟩ := hex g
  refine ⟨(⟨t, ht⟩, ⟨h, (mem_zpowers_sr_zero_iff h).mpr hh⟩), hmul, ?_⟩
  rintro ⟨⟨t', ht'⟩, ⟨h', hh'⟩⟩ hmul'
  obtain ⟨rfl, rfl⟩ := huniq t' ht' h' ((mem_zpowers_sr_zero_iff h').mp hh') hmul'
  rfl

/-- **Counterexample on the non-abelian dihedral group $D_6$ to the unguarded diagonal converse**:
for the order-`2` reflection subgroup `H = ⟨sr 0⟩` of `DihedralGroup 3` with `R = L = {sr 1}` and
`S = {sr 1, sr 2}`, `biCayleySum R L S` is connected, `1 ∉ R ∪ L`, `1 ∉ S`, and both
`R ∪ S⁻¹ ∪ {1}` and `L ∪ S ∪ {1}` are left complements of `H` in `D_6`, yet `H_0 ∪ H_1` is not a
perfect code because `R` and `S⁻¹` overlap at `sr 1`. -/
theorem not_isPerfectCode_biCayley_dihedral_three_overlap :
    let R : Set (DihedralGroup 3) := {DihedralGroup.sr 1}
    let L : Set (DihedralGroup 3) := {DihedralGroup.sr 1}
    let S : Set (DihedralGroup 3) := {DihedralGroup.sr 1, DihedralGroup.sr 2}
    let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers (DihedralGroup.sr 0)
    R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : DihedralGroup 3) ∉ R ∪ L ∧
      (1 : DihedralGroup 3) ∉ S ∧
      (biCayleySum R L S).Connected ∧
      Subgroup.IsComplement (R ∪ S⁻¹ ∪ {1}) (H : Set (DihedralGroup 3)) ∧
      Subgroup.IsComplement (L ∪ S ∪ {1}) (H : Set (DihedralGroup 3)) ∧
      ¬ (biCayleySum R L S).IsPerfectCode
        (biCayleyCode (H : Set (DihedralGroup 3)) (H : Set (DihedralGroup 3))) := by
  dsimp only
  let R : Set (DihedralGroup 3) := {DihedralGroup.sr 1}
  let S : Set (DihedralGroup 3) := {DihedralGroup.sr 1, DihedralGroup.sr 2}
  let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers (DihedralGroup.sr 0)
  have hR_inv : R⁻¹ = R := Set.inv_singleton _
  have hS_inv : S⁻¹ = S := by
    ext x; simp only [S, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases x with i | i <;> fin_cases i <;> decide
  have h1_not_R : (1 : DihedralGroup 3) ∉ R := by rw [Set.mem_singleton_iff]; decide
  have h1_not_RL : (1 : DihedralGroup 3) ∉ R ∪ R := by rw [Set.union_self]; exact h1_not_R
  have h1_not_S : (1 : DihedralGroup 3) ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have hcomp_L : Subgroup.IsComplement (R ∪ S ∪ {1}) (H : Set (DihedralGroup 3)) := by
    refine isComplement_zpowers_sr_zero_of_forall _ fun g ↦ ?_
    simp only [R, S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases g with i | i <;> fin_cases i <;> decide
  have hconn : (biCayleySum R R S).Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨Sum.inl 1, fun u ↦ ?_⟩
    let Γ := biCayleySum R R S
    have hadj_inl : ∀ g h : DihedralGroup 3,
        h * g⁻¹ = DihedralGroup.sr 1 → Γ.Adj (Sum.inl g) (Sum.inl h) := fun g h hh ↦ by
      rw [biCayleySum_adj_inl_inl R S hR_inv h1_not_R]; exact hh
    have hadj_cross : ∀ g h : DihedralGroup 3,
        (h * g⁻¹ = DihedralGroup.sr 1 ∨ h * g⁻¹ = DihedralGroup.sr 2) →
          Γ.Adj (Sum.inl g) (Sum.inr h) := fun g h hh ↦ (biCayleySum_adj_inl_inr R R S g h).mpr hh
    have h_l_sr1 := (hadj_inl 1 (.sr 1) (by decide)).reachable
    have h_r_sr1 := (hadj_cross 1 (.sr 1) (Or.inl (by decide))).reachable
    have h_r_sr2 := (hadj_cross 1 (.sr 2) (Or.inr (by decide))).reachable
    have h_r_r0 := h_l_sr1.trans (hadj_cross (.sr 1) (.r 0) (Or.inl (by decide))).reachable
    have h_r_r2 := h_l_sr1.trans (hadj_cross (.sr 1) (.r 2) (Or.inr (by decide))).reachable
    have h_l_r1 := h_r_sr2.trans (hadj_cross (.r 1) (.sr 2) (Or.inl (by decide))).symm.reachable
    have h_l_r2 := h_r_sr1.trans (hadj_cross (.r 2) (.sr 1) (Or.inr (by decide))).symm.reachable
    have h_l_sr0 := h_r_r2.trans (hadj_cross (.sr 0) (.r 2) (Or.inl (by decide))).symm.reachable
    have h_l_sr2 := h_r_r0.trans (hadj_cross (.sr 2) (.r 0) (Or.inr (by decide))).symm.reachable
    have h_r_sr0 := h_l_r1.trans (hadj_cross (.r 1) (.sr 0) (Or.inr (by decide))).reachable
    have h_r_r1 := h_l_sr2.trans (hadj_cross (.sr 2) (.r 1) (Or.inl (by decide))).reachable
    rcases u with (i | i) | (i | i) <;> fin_cases i
    exacts [Reachable.refl _, h_l_r1, h_l_r2, h_l_sr0, h_l_sr1, h_l_sr2,
      h_r_r0, h_r_r1, h_r_r2, h_r_sr0, h_r_sr1, h_r_sr2]
  have hnot_perf : ¬ (biCayleySum R R S).IsPerfectCode
      (biCayleyCode (H : Set (DihedralGroup 3)) (H : Set (DihedralGroup 3))) := by
    intro hperf
    have hsr1_not : Sum.inl (DihedralGroup.sr 1) ∉
        biCayleyCode (H : Set (DihedralGroup 3)) (H : Set (DihedralGroup 3)) := by
      rw [inl_mem_biCayleyCode, SetLike.mem_coe, mem_zpowers_sr_zero_iff]; decide
    obtain ⟨_, _, huniq⟩ := hperf.existsUnique_adj hsr1_not
    have hadj_l : (biCayleySum R R S).Adj (Sum.inl (DihedralGroup.sr 1)) (Sum.inl 1) := by
      rw [biCayleySum_adj_inl_inl R S hR_inv h1_not_R]; decide
    have hadj_r : (biCayleySum R R S).Adj (Sum.inl (DihedralGroup.sr 1)) (Sum.inr 1) :=
      (biCayleySum_adj_inl_inr R R S _ _).mpr (Or.inl (by decide))
    have heq₁ := huniq (Sum.inl 1) ⟨(inl_mem_biCayleyCode _ _ 1).mpr H.one_mem, hadj_l⟩
    have heq₂ := huniq (Sum.inr 1) ⟨(inr_mem_biCayleyCode _ _ 1).mpr H.one_mem, hadj_r⟩
    cases heq₁.trans heq₂.symm
  exact ⟨hR_inv, hR_inv, h1_not_RL, h1_not_S, hconn, hS_inv ▸ hcomp_L, hcomp_L, hnot_perf⟩

/-- **Sharp diagonal left-complement criterion**: for inverse-closed subsets `R, L ⊆ G` with
`1 ∉ R ∪ L` and a subgroup `H ≤ G`, `H_0 ∪ H_1` is a perfect code in `biCayleySum R L S` if and only
if `1 ∉ S`, `Disjoint R S⁻¹`, `Disjoint L S`, and both `R ∪ S⁻¹ ∪ {1}` and `L ∪ S ∪ {1}` are left
complements of `H` in `G`. -/
theorem isPerfectCode_biCayley_diag_iff {R L S : Set G}
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L) (H : Subgroup G) :
    (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (H : Set G)) ↔
      (1 : G) ∉ S ∧ Disjoint R S⁻¹ ∧ Disjoint L S ∧
        Subgroup.IsComplement (R ∪ S⁻¹ ∪ {1}) (H : Set G) ∧
        Subgroup.IsComplement (L ∪ S ∪ {1}) (H : Set G) := by
  rw [isPerfectCode_biCayley_biCayleyCode_iff hR hL hRL H H]
  have h1 : (IsLeftTransversalIn H S⁻¹ (S⁻¹ * (H : Set G)) ∧
      IsLeftTransversalIn H (R ∪ {1}) (Set.univ \ (S⁻¹ * (H : Set G)))) ↔
      (1 : G) ∉ S ∧ Disjoint R S⁻¹ ∧ Subgroup.IsComplement (R ∪ S⁻¹ ∪ {1}) (H : Set G) := by
    rw [isLeftTransversalIn_compl_mul_iff_isComplement H R S⁻¹, Set.mem_inv, inv_one]
  have h2 : (IsLeftTransversalIn H S (S * (H : Set G)) ∧
      IsLeftTransversalIn H (L ∪ {1}) (Set.univ \ (S * (H : Set G)))) ↔
      (1 : G) ∉ S ∧ Disjoint L S ∧ Subgroup.IsComplement (L ∪ S ∪ {1}) (H : Set G) :=
    isLeftTransversalIn_compl_mul_iff_isComplement H L S
  tauto

/-- Group-level existence characterization of when a single subgroup `H ≤ G` forms a diagonal
subgroup perfect code `H_0 ∪ H_1` of `G`. -/
theorem isBiCayleyPerfectCode_diag_iff (H : Subgroup G) :
    IsBiCayleyPerfectCode (H : Set G) (H : Set G) ↔
      ∃ R L S : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        (1 : G) ∉ S ∧ Disjoint R S⁻¹ ∧ Disjoint L S ∧
        Subgroup.IsComplement (R ∪ S⁻¹ ∪ {1}) (H : Set G) ∧
        Subgroup.IsComplement (L ∪ S ∪ {1}) (H : Set G) := by
  rw [isBiCayleyPerfectCode_iff]
  refine exists_congr fun R ↦ exists_congr fun L ↦ exists_congr fun S ↦ ?_
  refine ⟨fun ⟨hR, hL, hRL, hperf⟩ ↦ ⟨hR, hL, hRL,
      (isPerfectCode_biCayley_diag_iff hR hL hRL H).mp hperf⟩,
    fun ⟨hR, hL, hRL, h1S, hdRS, hdLS, hcR, hcL⟩ ↦ ⟨hR, hL, hRL,
      (isPerfectCode_biCayley_diag_iff hR hL hRL H).mpr ⟨h1S, hdRS, hdLS, hcR, hcL⟩⟩⟩

end SubgroupBiCayley

/-! ### 6. Concrete Dihedral Benchmark on $D_6$ -/

section DihedralThreeBenchmark

/-- Standard dihedral presentation relations $a^3 = 1$, $b^2 = 1$, $a b = b a^{-1}$ and carrier
equality $\langle b \rangle = \{1, b\}$ for `a = DihedralGroup.r 1` and `b = DihedralGroup.sr 0` in
`DihedralGroup 3` ($D_6$). -/
theorem dihedral_three_presentation_relations :
    let a : DihedralGroup 3 := DihedralGroup.r 1
    let b : DihedralGroup 3 := DihedralGroup.sr 0
    a ^ 3 = 1 ∧ b ^ 2 = 1 ∧ a * b = b * a⁻¹ ∧
      (Subgroup.zpowers b : Set (DihedralGroup 3)) = {1, b} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  ext x
  rw [SetLike.mem_coe, mem_zpowers_sr_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Concrete $D_6$ benchmark: in `DihedralGroup 3`, with `a = DihedralGroup.r 1` and
`b = DihedralGroup.sr 0`, the subgroup `H = ⟨b⟩ = {1, b}` forms a perfect code `H_0 ∪ H_1` in the
bi-Cayley graph `biCayleySum {a ^ 2 * b} {a ^ 2 * b} {a * b}`. -/
theorem isPerfectCode_biCayley_dihedral_three_fig :
    let a : DihedralGroup 3 := DihedralGroup.r 1
    let b : DihedralGroup 3 := DihedralGroup.sr 0
    let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers b
    (biCayleySum {a ^ 2 * b} {a ^ 2 * b} {a * b}).IsPerfectCode
      (biCayleyCode (H : Set (DihedralGroup 3)) (H : Set (DihedralGroup 3))) := by
  dsimp only
  let a : DihedralGroup 3 := DihedralGroup.r 1
  let b : DihedralGroup 3 := DihedralGroup.sr 0
  let H : Subgroup (DihedralGroup 3) := Subgroup.zpowers b
  have hR : ({a ^ 2 * b} : Set (DihedralGroup 3))⁻¹ = {a ^ 2 * b} := Set.inv_singleton _
  have hRL : (1 : DihedralGroup 3) ∉ ({a ^ 2 * b} : Set (DihedralGroup 3)) ∪ {a ^ 2 * b} := by
    rw [Set.union_self, Set.mem_singleton_iff]; decide
  rw [isPerfectCode_biCayley_diag_iff hR hR hRL H]
  have hS_inv : ({a * b} : Set (DihedralGroup 3))⁻¹ = {a * b} := Set.inv_singleton _
  have h1S : (1 : DihedralGroup 3) ∉ ({a * b} : Set (DihedralGroup 3)) := by
    rw [Set.mem_singleton_iff]; decide
  have hd : Disjoint ({a ^ 2 * b} : Set (DihedralGroup 3)) {a * b} := by
    rw [Set.disjoint_singleton]; decide
  have hcomp : Subgroup.IsComplement
      (({a ^ 2 * b} : Set (DihedralGroup 3)) ∪ {a * b} ∪ {1})
      (H : Set (DihedralGroup 3)) := by
    refine isComplement_zpowers_sr_zero_of_forall _ fun g ↦ ?_
    simp only [Set.mem_union, Set.mem_singleton_iff, a, b]
    rcases g with i | i <;> fin_cases i <;> decide
  rw [hS_inv]
  exact ⟨h1S, hd, hd, hcomp, hcomp⟩

/-- In `DihedralGroup 3` ($D_6$), the order-`2` subgroup `H = ⟨sr 0⟩` is a bi-Cayley subgroup
perfect code of `DihedralGroup 3`. -/
theorem isBiCayleyPerfectCode_dihedral_three_zpowers_sr_zero :
    IsBiCayleyPerfectCode
      (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3) : Set (DihedralGroup 3))
      (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 3) : Set (DihedralGroup 3)) := by
  let a : DihedralGroup 3 := DihedralGroup.r 1
  let b : DihedralGroup 3 := DihedralGroup.sr 0
  have hR : ({a ^ 2 * b} : Set (DihedralGroup 3))⁻¹ = {a ^ 2 * b} := Set.inv_singleton _
  have hRL : (1 : DihedralGroup 3) ∉ ({a ^ 2 * b} : Set (DihedralGroup 3)) ∪ {a ^ 2 * b} := by
    rw [Set.union_self, Set.mem_singleton_iff]; decide
  exact ⟨{a ^ 2 * b}, {a ^ 2 * b}, {a * b}, hR, hR, hRL, isPerfectCode_biCayley_dihedral_three_fig⟩

end DihedralThreeBenchmark

end Papers.arxiv_2610_16235
