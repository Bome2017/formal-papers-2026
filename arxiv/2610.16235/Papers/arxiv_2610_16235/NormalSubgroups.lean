module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Nasrin Soltankhah,
and Mohsen Ghasemi, "Subgroup Perfect Codes in Bi-Cayley Graphs", arXiv:2610.16235 (v1),
https://arxiv.org/abs/2610.16235. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_16235.Preliminaries

/-!
# Subgroup Perfect Codes and Normal Subgroups in Bi-Cayley Graphs

Structural constraints, admissible cross-connection families, normal-subgroup involutive-coset
criteria, odd-order/odd-index existence theorems, and abelian cross-edge obstructions for subgroup
perfect codes of the form $H_0 \cup K_1$ in bi-Cayley graphs $\mathrm{BC}(G; R, L, S)$.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2610_16235`.

- **Cross-edge disjointness and product-group disconnectedness**:
  `disjoint_mul_of_isPerfectCode_biCayleyCode`,
  `inter_mul_eq_empty_of_isPerfectCode_biCayleyCode`,
  `eq_empty_of_mul_eq_univ_of_isPerfectCode_biCayleyCode`,
  `not_connected_of_mul_eq_univ_of_isPerfectCode_biCayleyCode`,
  `not_isPerfectCode_biCayleyCode_of_mul_eq_univ_of_connected`.
- **Admissible cross-connection sets and partition construction**:
  `admissibleCrossSets`, `admissibleCrossSets_def`,
  `mem_admissibleCrossSets_iff`, `inv_mem_admissibleCrossSets_iff`,
  `empty_mem_admissibleCrossSets`, `admissibleCrossSets_nonempty`,
  `mem_admissibleCrossSets_of_isPerfectCode_biCayleyCode`,
  `isPerfectCode_biCayley_of_mem_admissibleCrossSets`,
  `isBiCayleyPerfectCode_of_mem_admissibleCrossSets`.
- **Order-`12` dihedral benchmark**:
  `dihedral_six_presentation_relations`,
  `mem_admissibleCrossSets_dihedral_six_example`,
  `isPerfectCode_biCayley_dihedral_six_example`,
  `isBiCayleyPerfectCode_dihedral_six_example`.
- **Normal-subgroup square property, symmetry laws, counterexamples, and repaired criteria**
 :
  `NormalSquareProperty`, `normalSquareProperty_def`,
  `normalSquareProperty_iff`, `normalSquareProperty_iff_biCayleyCode`,
  `NormalSquareProperty.of_isPerfectCode_biCayley`,
  `inv_mul_eq_mul_of_isPerfectCode_biCayley_normal`,
  `eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne`,
  `not_exists_isPerfectCode_biCayley_zmod_three_fixed_s`,
  `exists_admissible_normalSquareProperty_and_not_isBiCayleyPerfectCode_zmod_twelve`,
  `isBiCayleyPerfectCode_and_not_normalSquareProperty_empty_zmod_four_prod`,
  `exists_isPerfectCode_biCayley_normal_iff`,
  `isBiCayleyPerfectCode_normal_iff`,
  `exists_isPerfectCode_biCayley_empty_normal_iff`.
- **Odd-order/odd-index existence and nontrivial abelian cross-edge obstruction**:
  `exists_isPerfectCode_biCayley_empty_of_odd_card_or_index`,
  `isBiCayleyPerfectCode_of_odd_card_or_index`,
  `eq_empty_of_isPerfectCode_biCayley_bot_left_normal`,
  `eq_empty_of_isPerfectCode_biCayley_bot_left`,
  `eq_empty_of_isPerfectCode_biCayley_singleton_one_left`,
  `not_connected_of_isPerfectCode_biCayley_singleton_one_left`,
  `isBiCayleyPerfectCode_of_odd_card`.

## Source correspondence

Formalizes the general and normal-subgroup portion of Section 3 of
`arXiv:2610.16235v1`
(`subgroupPerfectCodesBi-CayleyGraphs.tex`, lines 178–286):
- Claim 3.1 (`\label{SInterKH}`, lines 180–186) and connectedness remark (line 187):
  `disjoint_mul_of_isPerfectCode_biCayleyCode`,
  `inter_mul_eq_empty_of_isPerfectCode_biCayleyCode`,
  `eq_empty_of_mul_eq_univ_of_isPerfectCode_biCayleyCode`,
  `not_connected_of_mul_eq_univ_of_isPerfectCode_biCayleyCode`,
  `not_isPerfectCode_biCayleyCode_of_mul_eq_univ_of_connected`.
- Definition 3.2 (`\label{S-S-Inverse}`, lines 189–193) and Equation `\eqref{Construction}`
  (lines 194–199):
  `admissibleCrossSets`, `empty_mem_admissibleCrossSets`,
  `admissibleCrossSets_nonempty`,
  `mem_admissibleCrossSets_of_isPerfectCode_biCayleyCode`,
  `isPerfectCode_biCayley_of_mem_admissibleCrossSets`,
  `isBiCayleyPerfectCode_of_mem_admissibleCrossSets`.
- Example 3.3 (lines 200–205):
  `dihedral_six_presentation_relations`,
  `mem_admissibleCrossSets_dihedral_six_example`,
  `isPerfectCode_biCayley_dihedral_six_example`,
  `isBiCayleyPerfectCode_dihedral_six_example`.
- Property 3.4 (`\label{Property}`, lines 207–212) and Theorem 3.5 (`\label{Perfect-Property}`,
  lines 206–254):
  `NormalSquareProperty`, `normalSquareProperty_iff_biCayleyCode`,
  `NormalSquareProperty.of_isPerfectCode_biCayley`,
  `inv_mul_eq_mul_of_isPerfectCode_biCayley_normal`,
  `eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne`,
  `not_exists_isPerfectCode_biCayley_zmod_three_fixed_s`,
  `exists_admissible_normalSquareProperty_and_not_isBiCayleyPerfectCode_zmod_twelve`,
  `isBiCayleyPerfectCode_and_not_normalSquareProperty_empty_zmod_four_prod`,
  `exists_isPerfectCode_biCayley_normal_iff`,
  `isBiCayleyPerfectCode_normal_iff`,
  `exists_isPerfectCode_biCayley_empty_normal_iff`.
- Corollary 3.6 (`\label{OddOrder}`, lines 255–267):
  `exists_isPerfectCode_biCayley_empty_of_odd_card_or_index`,
  `isBiCayleyPerfectCode_of_odd_card_or_index`.
- Proposition 3.7 (`\label{AbeliSEmpty}`, lines 269–280) and connectedness note (line 268):
  `eq_empty_of_isPerfectCode_biCayley_bot_left_normal`,
  `eq_empty_of_isPerfectCode_biCayley_bot_left`,
  `eq_empty_of_isPerfectCode_biCayley_singleton_one_left`,
  `not_connected_of_isPerfectCode_biCayley_singleton_one_left`.
- Corollary 3.8 (lines 281–286):
  `isBiCayleyPerfectCode_of_odd_card`.

## Formalization Notes

In Theorem 3.5 (`\label{Perfect-Property}`, lines 206–254 of `arXiv:2610.16235v1`), Property 3.4
depends on a parameter $S \in \mathcal{S}$ that is left unquantified in the
theorem statement. Moreover, when $H$ and $K$ are normal in $G$, any perfect code $H_0 \cup K_1$ in
$\mathrm{BC}(G; R, L, S)$ additionally satisfies the symmetry identities $S^{-1} K = S H$ and
$(S H)^{-1} = S H$ (`inv_mul_eq_mul_of_isPerfectCode_biCayley_normal`), which force
$S = \emptyset$ whenever $|H| \neq |K|$ in a finite group
(`eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne`). Consequently, none of the
three natural quantifications over $S \in \mathcal{S}$ makes Property 3.4 alone equivalent to
perfect-code existence:
- *Fixed $S \in \mathcal{S}$*: on $\mathbb{Z}/3\mathbb{Z}$ with $H = K = \{0\}$ and $S = \{1\}$,
  $S \in \mathcal{S}$ and Property 3.4 holds, yet $S^{-1} K \neq S H$, so no valid $R, L$ exist
  (`not_exists_isPerfectCode_biCayley_zmod_three_fixed_s`).
- *Existential $S \in \mathcal{S}$*: on $\mathbb{Z}/12\mathbb{Z}$ with $H = \langle 6 \rangle$,
  $K = \langle 4 \rangle$, and $S = \{3, 1\}$, $S \in \mathcal{S}$ and Property 3.4 holds, yet
  $H_0 \cup K_1$ is not a perfect code in any bi-Cayley graph over $\mathbb{Z}/12\mathbb{Z}$
  (`exists_admissible_normalSquareProperty_and_not_isBiCayleyPerfectCode_zmod_twelve`).
- *Universal $S \in \mathcal{S}$*: on $(\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$
  with $H = K = \langle (2, 0) \rangle$, $H_0 \cup H_1$ is a subgroup perfect code of $G$, yet
  Property 3.4 fails at $S = \emptyset \in \mathcal{S}$
  (`isBiCayleyPerfectCode_and_not_normalSquareProperty_empty_zmod_four_prod`).

Adding the normal symmetry conditions $S^{-1} K = S H$ and $(S H)^{-1} = S H$ yields exact
equivalences at full group generality (`exists_isPerfectCode_biCayley_normal_iff`,
`isBiCayleyPerfectCode_normal_iff`, and at $S = \emptyset$,
`exists_isPerfectCode_biCayley_empty_normal_iff`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_16235

open SimpleGraph

/-! ### 1. Cross-Edge Disjointness and Product-Group Disconnectedness -/

section DisjointnessAndConnectedness

variable {G : Type*} [Group G]

/-- If `H_0 ∪ K_1` is a perfect code in `biCayleySum R L S` for subgroups `H, K ≤ G`, then the
cross-connection set `S` is disjoint from the pointwise product `K * H`. -/
theorem disjoint_mul_of_isPerfectCode_biCayleyCode {R L S : Set G} {H K : Subgroup G}
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    Disjoint S ((K : Set G) * (H : Set G)) := by
  refine Set.disjoint_left.mpr ?_
  rintro s hs ⟨k, hk, h, hh, rfl⟩
  have hinl : Sum.inl h⁻¹ ∈ biCayleyCode (H : Set G) (K : Set G) :=
    (inl_mem_biCayleyCode _ _ h⁻¹).mpr (H.inv_mem hh)
  have hinr : Sum.inr k ∈ biCayleyCode (H : Set G) (K : Set G) :=
    (inr_mem_biCayleyCode _ _ k).mpr hk
  have hadj : (biCayleySum R L S).Adj (Sum.inl h⁻¹) (Sum.inr k) := by
    rw [biCayleySum_adj_inl_inr, inv_inv]
    exact hs
  exact hperf.isIndepSet hinl hinr (by simp) hadj

/-- Pointwise intersection form `S ∩ (K * H) = ∅` when `H_0 ∪ K_1` is a perfect code in
`biCayleySum R L S`. -/
theorem inter_mul_eq_empty_of_isPerfectCode_biCayleyCode {R L S : Set G} {H K : Subgroup G}
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    S ∩ ((K : Set G) * (H : Set G)) = ∅ :=
  (disjoint_mul_of_isPerfectCode_biCayleyCode hperf).inter_eq

private lemma subgroup_mul_eq_univ_symm {H K : Subgroup G}
    (hKH : (K : Set G) * (H : Set G) = Set.univ) :
    (H : Set G) * (K : Set G) = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨k, hk, h, hh, hmul⟩ := Set.mem_mul.mp (hKH.symm ▸ Set.mem_univ g⁻¹)
  refine Set.mem_mul.mpr ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, ?_⟩
  rw [← mul_inv_rev, hmul, inv_inv]

/-- When `K * H = Set.univ`, if either `H_0 ∪ K_1` or `K_0 ∪ H_1` is a perfect code in
`biCayleySum R L S`, then the cross-connection set `S` is empty. -/
theorem eq_empty_of_mul_eq_univ_of_isPerfectCode_biCayleyCode {R L S : Set G}
    {H K : Subgroup G} (hKH : (K : Set G) * (H : Set G) = Set.univ)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G)) ∨
      (biCayleySum R L S).IsPerfectCode (biCayleyCode (K : Set G) (H : Set G))) :
    S = ∅ := by
  rcases hperf with hp | hp
  · have hd := disjoint_mul_of_isPerfectCode_biCayleyCode hp
    exact Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦
      Set.disjoint_left.mp hd hs (hKH.symm ▸ Set.mem_univ s)
  · have hd := disjoint_mul_of_isPerfectCode_biCayleyCode hp
    exact Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦
      Set.disjoint_left.mp hd hs ((subgroup_mul_eq_univ_symm hKH).symm ▸ Set.mem_univ s)

/-- When `K * H = Set.univ`, any bi-Cayley graph `biCayleySum R L S` admitting either `H_0 ∪ K_1` or
`K_0 ∪ H_1` as a perfect code is disconnected. -/
theorem not_connected_of_mul_eq_univ_of_isPerfectCode_biCayleyCode {R L S : Set G}
    {H K : Subgroup G} (hKH : (K : Set G) * (H : Set G) = Set.univ)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G)) ∨
      (biCayleySum R L S).IsPerfectCode (biCayleyCode (K : Set G) (H : Set G))) :
    ¬ (biCayleySum R L S).Connected := by
  rw [eq_empty_of_mul_eq_univ_of_isPerfectCode_biCayleyCode hKH hperf]
  exact not_connected_biCayleySum_empty R L

/-- When `K * H = Set.univ` and `biCayleySum R L S` is connected, neither `H_0 ∪ K_1` nor
`K_0 ∪ H_1` is a perfect code in `biCayleySum R L S`. -/
theorem not_isPerfectCode_biCayleyCode_of_mul_eq_univ_of_connected {R L S : Set G}
    {H K : Subgroup G} (hKH : (K : Set G) * (H : Set G) = Set.univ)
    (hconn : (biCayleySum R L S).Connected) :
    ¬ (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G)) ∧
      ¬ (biCayleySum R L S).IsPerfectCode (biCayleyCode (K : Set G) (H : Set G)) :=
  ⟨fun hp ↦ not_connected_of_mul_eq_univ_of_isPerfectCode_biCayleyCode hKH (Or.inl hp) hconn,
   fun hp ↦ not_connected_of_mul_eq_univ_of_isPerfectCode_biCayleyCode hKH (Or.inr hp) hconn⟩

end DisjointnessAndConnectedness

/-! ### 2. Admissible Cross-Connection Sets and Partition Sufficiency -/

section AdmissibleCrossSets

variable {G : Type*} [Group G]

/-- The family $\mathcal{S}(H, K)$ of **admissible cross-connection sets** `S ⊆ G` for a subgroup
pair `(H, K)`: subsets `S` disjoint from `K * H` such that `S⁻¹` is a left transversal of `K` in
`S⁻¹ * K` and `S` is a left transversal of `H` in `S * H`. -/
def admissibleCrossSets (H K : Subgroup G) : Set (Set G) :=
  {S : Set G | Disjoint S ((K : Set G) * (H : Set G)) ∧
    IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set G)) ∧
    IsLeftTransversalIn H S (S * (H : Set G))}

lemma admissibleCrossSets_def (H K : Subgroup G) :
    admissibleCrossSets H K =
      {S : Set G | Disjoint S ((K : Set G) * (H : Set G)) ∧
        IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set G)) ∧
        IsLeftTransversalIn H S (S * (H : Set G))} := rfl

@[simp, grind =]
lemma mem_admissibleCrossSets_iff {H K : Subgroup G} {S : Set G} :
    S ∈ admissibleCrossSets H K ↔
      Disjoint S ((K : Set G) * (H : Set G)) ∧
        IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set G)) ∧
        IsLeftTransversalIn H S (S * (H : Set G)) := Iff.rfl

/-- Inversion swaps the roles of `H` and `K` in `admissibleCrossSets`:
`S⁻¹ ∈ admissibleCrossSets K H ↔ S ∈ admissibleCrossSets H K`. -/
theorem inv_mem_admissibleCrossSets_iff (H K : Subgroup G) (S : Set G) :
    S⁻¹ ∈ admissibleCrossSets K H ↔ S ∈ admissibleCrossSets H K := by
  have hd_iff : Disjoint S⁻¹ ((H : Set G) * (K : Set G)) ↔
      Disjoint S ((K : Set G) * (H : Set G)) := by
    simp only [Set.disjoint_left, Set.mem_inv, Set.mem_mul]
    refine ⟨fun h s hs ⟨k, hk, x, hx, hmul⟩ ↦ ?_, fun h s hs ⟨x, hx, k, hk, hmul⟩ ↦ ?_⟩
    · refine h (a := s⁻¹) (by rwa [inv_inv]) ⟨x⁻¹, H.inv_mem hx, k⁻¹, K.inv_mem hk, ?_⟩
      rw [← mul_inv_rev, hmul]
    · refine h (a := s⁻¹) hs ⟨k⁻¹, K.inv_mem hk, x⁻¹, H.inv_mem hx, ?_⟩
      rw [← mul_inv_rev, hmul]
  rw [mem_admissibleCrossSets_iff, mem_admissibleCrossSets_iff, inv_inv, hd_iff, and_left_comm]
  tauto

/-- The empty cross-connection set belongs to `admissibleCrossSets H K`. -/
theorem empty_mem_admissibleCrossSets (H K : Subgroup G) :
    (∅ : Set G) ∈ admissibleCrossSets H K := by
  rw [mem_admissibleCrossSets_iff, Set.inv_empty, Set.empty_mul, Set.empty_mul]
  exact ⟨Set.empty_disjoint _, isLeftTransversalIn_empty K, isLeftTransversalIn_empty H⟩

/-- `admissibleCrossSets H K` is always nonempty, witnessed by `∅`. -/
theorem admissibleCrossSets_nonempty (H K : Subgroup G) :
    (admissibleCrossSets H K).Nonempty :=
  ⟨∅, empty_mem_admissibleCrossSets H K⟩

private lemma disjoint_inv_mul_of_disjoint_mul {H K : Subgroup G} {S : Set G}
    (hd : Disjoint S ((K : Set G) * (H : Set G))) :
    Disjoint (S⁻¹ * (K : Set G)) (H : Set G) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨t, ht, k, hk, rfl⟩ hh
  have htS : t⁻¹ ∈ S := Set.mem_inv.mp ht
  have htKH : t⁻¹ ∈ (K : Set G) * (H : Set G) := by
    refine Set.mem_mul.mpr ⟨k, hk, (t * k)⁻¹, H.inv_mem hh, ?_⟩
    rw [mul_inv_rev, mul_inv_cancel_left]
  exact Set.disjoint_left.mp hd htS htKH

private lemma disjoint_mul_right_of_disjoint_mul {H K : Subgroup G} {S : Set G}
    (hd : Disjoint S ((K : Set G) * (H : Set G))) :
    Disjoint (S * (H : Set G)) (K : Set G) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, h, hh, rfl⟩ hk
  have hsKH : s ∈ (K : Set G) * (H : Set G) :=
    ⟨s * h, hk, h⁻¹, H.inv_mem hh, mul_inv_cancel_right s h⟩
  exact Set.disjoint_left.mp hd hs hsKH

private lemma isLeftTransversalIn_inv_of_isPerfectCode {R L S : Set G} {H K : Subgroup G}
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    IsLeftTransversalIn K S⁻¹ (S⁻¹ * (K : Set G)) := by
  have hd_SK_H := disjoint_inv_mul_of_disjoint_mul
    (disjoint_mul_of_isPerfectCode_biCayleyCode hperf)
  rw [isLeftTransversalIn_iff_injOn_mul]
  refine ⟨?_, rfl⟩
  rintro ⟨t₁, k₁⟩ ⟨ht₁, hk₁⟩ ⟨t₂, k₂⟩ ⟨ht₂, hk₂⟩ (hmul : t₁ * k₁ = t₂ * k₂)
  have hv_not : Sum.inl (t₁ * k₁) ∉ biCayleyCode (H : Set G) (K : Set G) := by
    rw [inl_mem_biCayleyCode]
    exact Set.disjoint_left.mp hd_SK_H ⟨t₁, ht₁, k₁, hk₁, rfl⟩
  have hadj₁ : (biCayleySum R L S).Adj (Sum.inl (t₁ * k₁)) (Sum.inr k₁) := by
    rw [biCayleySum_adj_inl_inr, mul_inv_rev, mul_inv_cancel_left]
    exact Set.mem_inv.mp ht₁
  have hadj₂ : (biCayleySum R L S).Adj (Sum.inl (t₁ * k₁)) (Sum.inr k₂) := by
    rw [hmul, biCayleySum_adj_inl_inr, mul_inv_rev, mul_inv_cancel_left]
    exact Set.mem_inv.mp ht₂
  have hk_eq : k₁ = k₂ := Sum.inr.inj <| (hperf.existsUnique_adj hv_not).unique
    ⟨(inr_mem_biCayleyCode _ _ k₁).mpr hk₁, hadj₁⟩
    ⟨(inr_mem_biCayleyCode _ _ k₂).mpr hk₂, hadj₂⟩
  subst hk_eq
  exact Prod.ext (mul_right_cancel hmul) rfl

/-- Necessity of admissible cross-connection sets: whenever `H_0 ∪ K_1` is a perfect code in
`biCayleySum R L S`, `S` belongs to `admissibleCrossSets H K`. -/
theorem mem_admissibleCrossSets_of_isPerfectCode_biCayleyCode {R L S : Set G} {H K : Subgroup G}
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    S ∈ admissibleCrossSets H K := by
  have hswap : (biCayleySum L R S⁻¹).IsPerfectCode (biCayleyCode (K : Set G) (H : Set G)) :=
    (isPerfectCode_biCayley_swap_iff R L S (H : Set G) (K : Set G)).mpr hperf
  have hSH := isLeftTransversalIn_inv_of_isPerfectCode hswap
  rw [inv_inv] at hSH
  exact ⟨disjoint_mul_of_isPerfectCode_biCayleyCode hperf,
    isLeftTransversalIn_inv_of_isPerfectCode hperf, hSH⟩

private lemma leftTransversalIn_union_one_sdiff_of_partition {A X : Set G} {N : Subgroup G}
    (hA : IsLeftTransversalIn N A (A * (N : Set G)))
    (hdAX : Disjoint (A * (N : Set G)) (X ∪ (N : Set G)))
    (hdXN : Disjoint X (N : Set G))
    (hcov : A * (N : Set G) ∪ X ∪ (N : Set G) = Set.univ) :
    (1 : G) ∉ A ∧ IsLeftTransversalIn N (A ∪ {1}) (Set.univ \ X) := by
  have hdAN : Disjoint (A * (N : Set G)) (N : Set G) :=
    hdAX.mono_right Set.subset_union_right
  have hdAX' : Disjoint (A * (N : Set G)) X :=
    hdAX.mono_right Set.subset_union_left
  have h1A : (1 : G) ∉ A := fun h1 ↦
    Set.disjoint_left.mp hdAN ⟨1, h1, 1, N.one_mem, mul_one 1⟩ N.one_mem
  have h1N : ({1} : Set G) * (N : Set G) = (N : Set G) := by ext x; simp
  have hsdiff : A * (N : Set G) ∪ ({1} : Set G) * (N : Set G) = Set.univ \ X := by
    rw [h1N]
    ext x
    refine ⟨?_, fun ⟨_, hxX⟩ ↦ ?_⟩
    · rintro (hxA | hxN)
      · exact ⟨Set.mem_univ x, Set.disjoint_left.mp hdAX' hxA⟩
      · exact ⟨Set.mem_univ x, Set.disjoint_right.mp hdXN hxN⟩
    · rcases (hcov.symm ▸ Set.mem_univ x : x ∈ A * (N : Set G) ∪ X ∪ (N : Set G)) with
        (hxA | hxX') | hxN
      · exact Or.inl hxA
      · exact False.elim (hxX hxX')
      · exact Or.inr hxN
  refine ⟨h1A, (isLeftTransversalIn_union_iff (Set.disjoint_singleton_right.mpr h1A) _).mpr ?_⟩
  exact ⟨hA, h1N.symm ▸ isLeftTransversalIn_singleton_one N, h1N.symm ▸ hdAN, hsdiff⟩

/-- **Three-part coset partition construction for bi-Cayley subgroup perfect codes**: given
`S ∈ admissibleCrossSets H K` and inverse-closed subsets `R, L ⊆ G` that are left transversals of
`H` in `R * H` and of `K` in `L * K` such that `R * H` is disjoint from `(S⁻¹ * K) ∪ H` with
`(R * H) ∪ (S⁻¹ * K) ∪ H = Set.univ` and `L * K` is disjoint from `(S * H) ∪ K` with
`(L * K) ∪ (S * H) ∪ K = Set.univ`, `H_0 ∪ K_1` is a perfect code in `biCayleySum R L S`. -/
theorem isPerfectCode_biCayley_of_mem_admissibleCrossSets {R L S : Set G} {H K : Subgroup G}
    (hS : S ∈ admissibleCrossSets H K) (hR : R⁻¹ = R) (hL : L⁻¹ = L)
    (hR_tr : IsLeftTransversalIn H R (R * (H : Set G)))
    (hL_tr : IsLeftTransversalIn K L (L * (K : Set G)))
    (hdR : Disjoint (R * (H : Set G)) (S⁻¹ * (K : Set G) ∪ (H : Set G)))
    (hcovR : R * (H : Set G) ∪ S⁻¹ * (K : Set G) ∪ (H : Set G) = Set.univ)
    (hdL : Disjoint (L * (K : Set G)) (S * (H : Set G) ∪ (K : Set G)))
    (hcovL : L * (K : Set G) ∪ S * (H : Set G) ∪ (K : Set G) = Set.univ) :
    (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G)) := by
  obtain ⟨hdS, hSK, hSH⟩ := hS
  obtain ⟨h1R, hRH⟩ := leftTransversalIn_union_one_sdiff_of_partition hR_tr hdR
    (disjoint_inv_mul_of_disjoint_mul hdS) hcovR
  obtain ⟨h1L, hLK⟩ := leftTransversalIn_union_one_sdiff_of_partition hL_tr hdL
    (disjoint_mul_right_of_disjoint_mul hdS) hcovL
  have hRL : (1 : G) ∉ R ∪ L := fun h ↦ h.elim h1R h1L
  exact (isPerfectCode_biCayley_biCayleyCode_iff hR hL hRL H K).mpr ⟨hSK, hSH, hRH, hLK⟩

/-- Group-level existence consequence of the three-part coset partition construction: under the
hypotheses of `isPerfectCode_biCayley_of_mem_admissibleCrossSets`, `H_0 ∪ K_1` is a bi-Cayley
subgroup perfect code of `G`. -/
theorem isBiCayleyPerfectCode_of_mem_admissibleCrossSets {R L S : Set G} {H K : Subgroup G}
    (hS : S ∈ admissibleCrossSets H K) (hR : R⁻¹ = R) (hL : L⁻¹ = L)
    (hR_tr : IsLeftTransversalIn H R (R * (H : Set G)))
    (hL_tr : IsLeftTransversalIn K L (L * (K : Set G)))
    (hdR : Disjoint (R * (H : Set G)) (S⁻¹ * (K : Set G) ∪ (H : Set G)))
    (hcovR : R * (H : Set G) ∪ S⁻¹ * (K : Set G) ∪ (H : Set G) = Set.univ)
    (hdL : Disjoint (L * (K : Set G)) (S * (H : Set G) ∪ (K : Set G)))
    (hcovL : L * (K : Set G) ∪ S * (H : Set G) ∪ (K : Set G) = Set.univ) :
    IsBiCayleyPerfectCode (H : Set G) (K : Set G) := by
  obtain ⟨h1R, _⟩ := leftTransversalIn_union_one_sdiff_of_partition hR_tr hdR
    (disjoint_inv_mul_of_disjoint_mul hS.1) hcovR
  obtain ⟨h1L, _⟩ := leftTransversalIn_union_one_sdiff_of_partition hL_tr hdL
    (disjoint_mul_right_of_disjoint_mul hS.1) hcovL
  exact ⟨R, L, S, hR, hL, fun h ↦ h.elim h1R h1L,
    isPerfectCode_biCayley_of_mem_admissibleCrossSets hS hR hL hR_tr hL_tr hdR hcovR hdL hcovL⟩

end AdmissibleCrossSets

/-! ### 3. Concrete Order-`12` Dihedral Benchmark on $D_{12}$ -/

section DihedralSixBenchmark

private lemma mem_zpowers_iff_of_sq_eq_one {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1)
    (x : G) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  rw [Subgroup.mem_zpowers_iff]
  have hg2 : g ^ (2 : ℤ) = 1 := by simpa using hg
  refine ⟨?_, fun hx ↦ hx.elim (fun h ↦ ⟨0, by rw [zpow_zero, h]⟩)
    fun h ↦ ⟨1, by rw [zpow_one, h]⟩⟩
  rintro ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact Or.inl (by rw [show m + m = 2 * m by ring, zpow_mul, hg2, one_zpow])
  · exact Or.inr (by rw [zpow_add, zpow_mul, hg2, one_zpow, one_mul, zpow_one])

/-- Standard dihedral presentation relations $a^6 = 1$, $b^2 = 1$, $a b = b a^{-1}$ and carrier
identities $\langle b \rangle = \{1, b\}$, $\langle a^3 b \rangle = \{1, a^3 b\}$ for
`a = DihedralGroup.r 1` and `b = DihedralGroup.sr 0` in `DihedralGroup 6` ($D_{12}$). -/
theorem dihedral_six_presentation_relations :
    let a : DihedralGroup 6 := DihedralGroup.r 1
    let b : DihedralGroup 6 := DihedralGroup.sr 0
    a ^ 6 = 1 ∧ b ^ 2 = 1 ∧ a * b = b * a⁻¹ ∧
      (Subgroup.zpowers b : Set (DihedralGroup 6)) = {1, b} ∧
      (Subgroup.zpowers (a ^ 3 * b) : Set (DihedralGroup 6)) = {1, a ^ 3 * b} := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · ext x
    rw [SetLike.mem_coe, mem_zpowers_iff_of_sq_eq_one (by decide : (DihedralGroup.sr 0) ^ 2 = 1),
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · ext x
    rw [SetLike.mem_coe,
      mem_zpowers_iff_of_sq_eq_one
        (by decide : ((DihedralGroup.r 1 : DihedralGroup 6) ^ 3 * DihedralGroup.sr 0) ^ 2 = 1),
      Set.mem_insert_iff, Set.mem_singleton_iff]

/-- In `DihedralGroup 6` ($D_{12}$) with `a = DihedralGroup.r 1` and `b = DihedralGroup.sr 0`,
the four-element rotation set `S = {a, a ^ 2, a ^ 4, a ^ 5}` belongs to
`admissibleCrossSets (Subgroup.zpowers b) (Subgroup.zpowers (a ^ 3 * b))`. -/
theorem mem_admissibleCrossSets_dihedral_six_example :
    let a : DihedralGroup 6 := DihedralGroup.r 1
    let b : DihedralGroup 6 := DihedralGroup.sr 0
    let H : Subgroup (DihedralGroup 6) := Subgroup.zpowers b
    let K : Subgroup (DihedralGroup 6) := Subgroup.zpowers (a ^ 3 * b)
    ({a, a ^ 2, a ^ 4, a ^ 5} : Set (DihedralGroup 6)) ∈ admissibleCrossSets H K := by
  dsimp only
  let a : DihedralGroup 6 := DihedralGroup.r 1
  let b : DihedralGroup 6 := DihedralGroup.sr 0
  let H : Subgroup (DihedralGroup 6) := Subgroup.zpowers b
  let K : Subgroup (DihedralGroup 6) := Subgroup.zpowers (a ^ 3 * b)
  let S : Set (DihedralGroup 6) := {a, a ^ 2, a ^ 4, a ^ 5}
  obtain ⟨_, _, _, hH_coe, hK_coe⟩ := dihedral_six_presentation_relations
  have hS_mem : ∀ x : DihedralGroup 6,
      x ∈ S ↔ x = .r 1 ∨ x = .r 2 ∨ x = .r 4 ∨ x = .r 5 := by
    intro x
    simp only [S, a, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases x with i | i <;> fin_cases i <;> decide
  have hS_inv : S⁻¹ = S := by
    ext x
    rw [Set.mem_inv, hS_mem, hS_mem]
    rcases x with i | i <;> fin_cases i <;> decide
  rw [mem_admissibleCrossSets_iff, hS_inv, isLeftTransversalIn_iff_injOn_mul,
    isLeftTransversalIn_iff_injOn_mul]
  refine ⟨Set.disjoint_left.mpr ?_, ⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
  · intro x hxS hxKH
    rw [hK_coe, hH_coe, Set.mem_mul] at hxKH
    obtain ⟨k, hk, h, hh, rfl⟩ := hxKH
    rw [hS_mem] at hxS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk hh
    rcases hk with rfl | rfl <;> rcases hh with rfl | rfl <;> revert hxS <;> decide
  · rintro ⟨s₁, k₁⟩ ⟨hs₁, hk₁⟩ ⟨s₂, k₂⟩ ⟨hs₂, hk₂⟩ (hmul : s₁ * k₁ = s₂ * k₂)
    change k₁ ∈ (K : Set (DihedralGroup 6)) at hk₁
    change k₂ ∈ (K : Set (DihedralGroup 6)) at hk₂
    rw [hK_coe] at hk₁ hk₂
    rw [hS_mem] at hs₁ hs₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk₁ hk₂
    rcases hs₁ with rfl | rfl | rfl | rfl <;>
      rcases hs₂ with rfl | rfl | rfl | rfl <;>
      rcases hk₁ with rfl | rfl <;>
      rcases hk₂ with rfl | rfl <;>
      revert hmul <;> decide
  · rintro ⟨s₁, h₁⟩ ⟨hs₁, hh₁⟩ ⟨s₂, h₂⟩ ⟨hs₂, hh₂⟩ (hmul : s₁ * h₁ = s₂ * h₂)
    change h₁ ∈ (H : Set (DihedralGroup 6)) at hh₁
    change h₂ ∈ (H : Set (DihedralGroup 6)) at hh₂
    rw [hH_coe] at hh₁ hh₂
    rw [hS_mem] at hs₁ hs₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh₁ hh₂
    rcases hs₁ with rfl | rfl | rfl | rfl <;>
      rcases hs₂ with rfl | rfl | rfl | rfl <;>
      rcases hh₁ with rfl | rfl <;>
      rcases hh₂ with rfl | rfl <;>
      revert hmul <;> decide

/-- Concrete $D_{12}$ construction: for `a = DihedralGroup.r 1` and `b = DihedralGroup.sr 0` in
`DihedralGroup 6`, the non-conjugate reflection subgroups `H = ⟨b⟩` and `K = ⟨a ^ 3 * b⟩` form a
perfect code `H_0 ∪ K_1` in `biCayleySum {a ^ 3 * b} {a ^ 3} {a, a ^ 2, a ^ 4, a ^ 5}`. -/
theorem isPerfectCode_biCayley_dihedral_six_example :
    let a : DihedralGroup 6 := DihedralGroup.r 1
    let b : DihedralGroup 6 := DihedralGroup.sr 0
    let H : Subgroup (DihedralGroup 6) := Subgroup.zpowers b
    let K : Subgroup (DihedralGroup 6) := Subgroup.zpowers (a ^ 3 * b)
    (biCayleySum {a ^ 3 * b} {a ^ 3} {a, a ^ 2, a ^ 4, a ^ 5}).IsPerfectCode
      (biCayleyCode (H : Set (DihedralGroup 6)) (K : Set (DihedralGroup 6))) := by
  dsimp only
  let a : DihedralGroup 6 := DihedralGroup.r 1
  let b : DihedralGroup 6 := DihedralGroup.sr 0
  let H : Subgroup (DihedralGroup 6) := Subgroup.zpowers b
  let K : Subgroup (DihedralGroup 6) := Subgroup.zpowers (a ^ 3 * b)
  let R : Set (DihedralGroup 6) := {a ^ 3 * b}
  let L : Set (DihedralGroup 6) := {a ^ 3}
  let S : Set (DihedralGroup 6) := {a, a ^ 2, a ^ 4, a ^ 5}
  obtain ⟨_, _, _, hH_coe, hK_coe⟩ := dihedral_six_presentation_relations
  have hR_inv : R⁻¹ = R := by dsimp only [R]; rw [Set.inv_singleton]; congr 1
  have hL_inv : L⁻¹ = L := by dsimp only [L]; rw [Set.inv_singleton]; congr 1
  have hR_tr : IsLeftTransversalIn H R (R * (H : Set (DihedralGroup 6))) :=
    ⟨Set.pairwiseDisjoint_singleton _ _, rfl⟩
  have hL_tr : IsLeftTransversalIn K L (L * (K : Set (DihedralGroup 6))) :=
    ⟨Set.pairwiseDisjoint_singleton _ _, rfl⟩
  have hRH_eq : R * (H : Set (DihedralGroup 6)) = {.sr 3, .r 3} := by
    ext x
    rw [hH_coe, Set.mem_mul]
    simp only [R, a, b, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_left, exists_eq_or_imp]
    rcases x with i | i <;> fin_cases i <;> decide
  have hLK_eq : L * (K : Set (DihedralGroup 6)) = {.r 3, .sr 0} := by
    ext x
    rw [hK_coe, Set.mem_mul]
    simp only [L, a, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_left, exists_eq_or_imp]
    rcases x with i | i <;> fin_cases i <;> decide
  have hSK_eq : S⁻¹ * (K : Set (DihedralGroup 6)) =
      {.r 1, .r 2, .r 4, .r 5, .sr 1, .sr 2, .sr 4, .sr 5} := by
    ext x
    rw [hK_coe, Set.mem_mul]
    simp only [S, a, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left]
    rcases x with i | i <;> fin_cases i <;> decide
  have hSH_eq : S * (H : Set (DihedralGroup 6)) =
      {.r 1, .r 2, .r 4, .r 5, .sr 1, .sr 2, .sr 4, .sr 5} := by
    ext x
    rw [hH_coe, Set.mem_mul]
    simp only [S, a, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    rcases x with i | i <;> fin_cases i <;> decide
  refine isPerfectCode_biCayley_of_mem_admissibleCrossSets
    mem_admissibleCrossSets_dihedral_six_example hR_inv hL_inv hR_tr hL_tr ?_ ?_ ?_ ?_
  · rw [hRH_eq, hSK_eq, hH_coe]
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
    rcases x with i | i <;> fin_cases i <;> revert hx₁ hx₂ <;> decide
  · rw [hRH_eq, hSK_eq, hH_coe]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases x with i | i <;> fin_cases i <;> decide
  · rw [hLK_eq, hSH_eq, hK_coe]
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
    rcases x with i | i <;> fin_cases i <;> revert hx₁ hx₂ <;> decide
  · rw [hLK_eq, hSH_eq, hK_coe]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases x with i | i <;> fin_cases i <;> decide

/-- In `DihedralGroup 6` ($D_{12}$), `H = ⟨sr 0⟩` and `K = ⟨(r 1) ^ 3 * sr 0⟩` form a bi-Cayley
subgroup perfect code `H_0 ∪ K_1` of `DihedralGroup 6`. -/
theorem isBiCayleyPerfectCode_dihedral_six_example :
    let a : DihedralGroup 6 := DihedralGroup.r 1
    let b : DihedralGroup 6 := DihedralGroup.sr 0
    IsBiCayleyPerfectCode
      (Subgroup.zpowers b : Set (DihedralGroup 6))
      (Subgroup.zpowers (a ^ 3 * b) : Set (DihedralGroup 6)) := by
  dsimp only
  let a : DihedralGroup 6 := DihedralGroup.r 1
  let b : DihedralGroup 6 := DihedralGroup.sr 0
  have hR_inv : ({a ^ 3 * b} : Set (DihedralGroup 6))⁻¹ = {a ^ 3 * b} := by
    rw [Set.inv_singleton]; congr 1
  have hL_inv : ({a ^ 3} : Set (DihedralGroup 6))⁻¹ = {a ^ 3} := by
    rw [Set.inv_singleton]; congr 1
  have hRL : (1 : DihedralGroup 6) ∉ ({a ^ 3 * b} : Set (DihedralGroup 6)) ∪ {a ^ 3} := by
    simp only [a, b, Set.mem_union, Set.mem_singleton_iff]; decide
  exact ⟨{a ^ 3 * b}, {a ^ 3}, {a, a ^ 2, a ^ 4, a ^ 5}, hR_inv, hL_inv, hRL,
    isPerfectCode_biCayley_dihedral_six_example⟩

end DihedralSixBenchmark

/-! ### 4. Normal-Subgroup Square Property, Symmetry Laws, Counterexamples, and Repaired Theorem -/

section NormalSquarePropertyDefs

variable {G : Type*} [Group G]

/-- **Normal-subgroup involutive-coset square property** for a subgroup pair `(H, K)` and
cross-connection set `S ⊆ G`: every element `g ∉ S⁻¹ * K` with `g ^ 2 ∈ H` has an involution in its
coset `g * H`, and every element `g ∉ S * H` with `g ^ 2 ∈ K` has an involution in its coset
`g * K`. -/
def NormalSquareProperty (H K : Subgroup G) (S : Set G) : Prop :=
  (∀ g ∉ S⁻¹ * (K : Set G), g ^ 2 ∈ H → ∃ h ∈ H, (g * h) ^ 2 = 1) ∧
    (∀ g ∉ S * (H : Set G), g ^ 2 ∈ K → ∃ k ∈ K, (g * k) ^ 2 = 1)

lemma normalSquareProperty_def (H K : Subgroup G) (S : Set G) :
    NormalSquareProperty H K S =
      ((∀ g ∉ S⁻¹ * (K : Set G), g ^ 2 ∈ H → ∃ h ∈ H, (g * h) ^ 2 = 1) ∧
        (∀ g ∉ S * (H : Set G), g ^ 2 ∈ K → ∃ k ∈ K, (g * k) ^ 2 = 1)) := rfl

@[simp, grind =]
lemma normalSquareProperty_iff {H K : Subgroup G} {S : Set G} :
    NormalSquareProperty H K S ↔
      (∀ g ∉ S⁻¹ * (K : Set G), g ^ 2 ∈ H → ∃ h ∈ H, (g * h) ^ 2 = 1) ∧
        (∀ g ∉ S * (H : Set G), g ^ 2 ∈ K → ∃ k ∈ K, (g * k) ^ 2 = 1) := Iff.rfl

/-- Vertex-level reformulation of `NormalSquareProperty H K S` on `G ⊕ G`: for every vertex
`v ∉ (S⁻¹ * K)_0 ∪ (S * H)_1` whose componentwise square lies in `H_0 ∪ K_1`, there exists a
codeword `w ∈ H_0 ∪ K_1` in the same copy as `v` whose product with `v` squares to `1`. -/
theorem normalSquareProperty_iff_biCayleyCode (H K : Subgroup G) (S : Set G) :
    NormalSquareProperty H K S ↔
      ∀ v : G ⊕ G, v ∉ biCayleyCode (S⁻¹ * (K : Set G)) (S * (H : Set G)) →
        v.map (· ^ 2) (· ^ 2) ∈ biCayleyCode (H : Set G) (K : Set G) →
        ∃ w ∈ biCayleyCode (H : Set G) (K : Set G),
          w.isLeft = v.isLeft ∧ (v.elim id id * w.elim id id) ^ 2 = 1 := by
  rw [normalSquareProperty_iff]
  refine ⟨fun ⟨hL, hR⟩ v hv hv2 ↦ ?_, fun h ↦ ⟨fun g hg hg2 ↦ ?_, fun g hg hg2 ↦ ?_⟩⟩
  · rcases v with g | g
    · rw [inl_mem_biCayleyCode] at hv
      rw [Sum.map_inl, inl_mem_biCayleyCode, SetLike.mem_coe] at hv2
      obtain ⟨x, hx, hsq⟩ := hL g hv hv2
      exact ⟨Sum.inl x, (inl_mem_biCayleyCode _ _ x).mpr hx, rfl, hsq⟩
    · rw [inr_mem_biCayleyCode] at hv
      rw [Sum.map_inr, inr_mem_biCayleyCode, SetLike.mem_coe] at hv2
      obtain ⟨x, hx, hsq⟩ := hR g hv hv2
      exact ⟨Sum.inr x, (inr_mem_biCayleyCode _ _ x).mpr hx, rfl, hsq⟩
  · obtain ⟨w, hw, hw_left, hsq⟩ := h (Sum.inl g)
      (by rwa [inl_mem_biCayleyCode])
      (by rw [Sum.map_inl, inl_mem_biCayleyCode]; exact hg2)
    rcases w with x | x
    · exact ⟨x, (inl_mem_biCayleyCode _ _ x).mp hw, hsq⟩
    · simp at hw_left
  · obtain ⟨w, hw, hw_left, hsq⟩ := h (Sum.inr g)
      (by rwa [inr_mem_biCayleyCode])
      (by rw [Sum.map_inr, inr_mem_biCayleyCode]; exact hg2)
    rcases w with x | x
    · simp at hw_left
    · exact ⟨x, (inr_mem_biCayleyCode _ _ x).mp hw, hsq⟩

end NormalSquarePropertyDefs

section NormalNecessityAndSymmetry

variable {G : Type*} [Group G]

private lemma exists_mul_sq_eq_one_of_leftTransversal {R X : Set G} (hR : R⁻¹ = R)
    {N : Subgroup G} [N.Normal] (hRN : IsLeftTransversalIn N (R ∪ {1}) X)
    {g : G} (hg : g ∈ X) (hg2 : g ^ 2 ∈ N) :
    ∃ n ∈ N, (g * n) ^ 2 = 1 := by
  obtain ⟨⟨r, n₁⟩, ⟨hr, hn₁, hmul⟩, huniq⟩ := hRN.existsUnique hg
  dsimp only at hr hn₁ hmul
  have hr_inv : r⁻¹ ∈ R ∪ {1} := by
    rcases hr with hrR | hr1
    · exact Set.mem_union_left _ (hR ▸ Set.inv_mem_inv.mpr hrR)
    · rw [Set.mem_singleton_iff.mp hr1, inv_one]
      exact Set.mem_union_right _ rfl
  have hmk_eq : (QuotientGroup.mk r : G ⧸ N) = QuotientGroup.mk g := by
    rw [← hmul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n₁).mpr hn₁, mul_one]
  have hrg_mem : r * g ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hmk_eq, ← sq, ← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff (g ^ 2)).mpr hg2
  have hp_eq := huniq (r⁻¹, r * g) ⟨hr_inv, hrg_mem, inv_mul_cancel_left r g⟩
  have hr_eq : r⁻¹ = r := congrArg Prod.fst hp_eq
  refine ⟨n₁⁻¹, N.inv_mem hn₁, ?_⟩
  have hgn : g * n₁⁻¹ = r := (eq_mul_inv_of_mul_eq hmul).symm
  calc (g * n₁⁻¹) ^ 2 = r * r := by rw [hgn, sq]
    _ = r⁻¹ * r := by conv_lhs => arg 1; rw [← hr_eq]
    _ = 1 := inv_mul_cancel r

/-- **Necessity of `NormalSquareProperty` for normal subgroups**: if `H, K ⊴ G` are normal
subgroups and `H_0 ∪ K_1` is a perfect code in `biCayleySum R L S` (`R⁻¹ = R`, `L⁻¹ = L`,
`1 ∉ R ∪ L`), then `NormalSquareProperty H K S` holds. -/
theorem NormalSquareProperty.of_isPerfectCode_biCayley {R L S : Set G}
    {H K : Subgroup G} [H.Normal] [K.Normal]
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    NormalSquareProperty H K S := by
  obtain ⟨_, _, hRH, hLK⟩ := (isPerfectCode_biCayley_biCayleyCode_iff hR hL hRL H K).mp hperf
  refine ⟨fun g hg hg2 ↦
      exists_mul_sq_eq_one_of_leftTransversal hR hRH ⟨Set.mem_univ g, hg⟩ hg2,
    fun g hg hg2 ↦
      exists_mul_sq_eq_one_of_leftTransversal hL hLK ⟨Set.mem_univ g, hg⟩ hg2⟩

private lemma set_mul_subgroup_eq_of_sdiff_eq {U A : Set G} {N : Subgroup G}
    (hU : U * (N : Set G) = Set.univ \ A) :
    A * (N : Set G) = A := by
  refine Set.Subset.antisymm ?_ fun a ha ↦ ⟨a, ha, 1, N.one_mem, mul_one a⟩
  rintro _ ⟨a, ha, n, hn, rfl⟩
  dsimp only
  by_contra han
  have hmemU : a * n ∈ U * (N : Set G) := by
    rw [hU]
    exact ⟨Set.mem_univ _, han⟩
  obtain ⟨u, hu, n', hn', hmul⟩ := Set.mem_mul.mp hmemU
  have haU : a ∈ U * (N : Set G) := by
    refine Set.mem_mul.mpr ⟨u, hu, n' * n⁻¹, N.mul_mem hn' (N.inv_mem hn), ?_⟩
    calc u * (n' * n⁻¹) = (u * n') * n⁻¹ := (mul_assoc u n' n⁻¹).symm
      _ = (a * n) * n⁻¹ := by rw [hmul]
      _ = a := mul_inv_cancel_right a n
  rw [hU] at haU
  exact haU.2 ha

private lemma set_inv_eq_self_of_sdiff_eq {R A : Set G} (hR : R⁻¹ = R) {N : Subgroup G}
    [N.Normal] (hRN : (R ∪ {1}) * (N : Set G) = Set.univ \ A) :
    A⁻¹ = A := by
  have hU_inv : ∀ x : G, x ∈ (R ∪ {1}) * (N : Set G) → x⁻¹ ∈ (R ∪ {1}) * (N : Set G) := by
    rintro _ ⟨r, hr, n, hn, rfl⟩
    dsimp only
    have hr_inv : r⁻¹ ∈ R ∪ {1} := by
      rcases hr with hrR | hr1
      · exact Set.mem_union_left _ (hR ▸ Set.inv_mem_inv.mpr hrR)
      · rw [Set.mem_singleton_iff.mp hr1, inv_one]
        exact Set.mem_union_right _ rfl
    refine Set.mem_mul.mpr ⟨r⁻¹, hr_inv, r * n⁻¹ * r⁻¹, ‹N.Normal›.conj_mem n⁻¹ (N.inv_mem hn) r,
      by group⟩
  ext x
  rw [Set.mem_inv]
  by_contra hiff
  have hmem_iff : x⁻¹ ∈ Set.univ \ A ↔ x ∈ Set.univ \ A := by
    rw [← hRN]
    exact ⟨fun hx ↦ inv_inv x ▸ hU_inv x⁻¹ hx, hU_inv x⟩
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, not_iff_not] at hmem_iff
  exact hiff hmem_iff

private lemma normal_coe_mul_comm (N : Subgroup G) [N.Normal] (T : Set G) :
    (N : Set G) * T = T * (N : Set G) := by
  ext x
  simp only [Set.mem_mul, SetLike.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, t, ht, rfl⟩
    refine ⟨t, ht, t⁻¹ * n * t, ?_, by group⟩
    simpa using ‹N.Normal›.conj_mem n hn t⁻¹
  · rintro ⟨t, ht, n, hn, rfl⟩
    refine ⟨t * n * t⁻¹, ‹N.Normal›.conj_mem n hn t, t, ht, by group⟩

private lemma set_mul_inv_rev (X Y : Set G) : (X * Y)⁻¹ = Y⁻¹ * X⁻¹ := by
  ext z
  simp only [Set.mem_inv, Set.mem_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨y⁻¹, by simpa using hy, x⁻¹, by simpa using hx, by rw [← mul_inv_rev, hxy, inv_inv]⟩
  · rintro ⟨y, hy, x, hx, hyx⟩
    exact ⟨x⁻¹, hx, y⁻¹, hy, by rw [← mul_inv_rev, hyx]⟩

private lemma subgroup_coe_inv (N : Subgroup G) : (N : Set G)⁻¹ = (N : Set G) := by
  ext x
  simp

/-- **Normal-subgroup cross-coset symmetry laws**: if `H, K ⊴ G` are normal subgroups and
`H_0 ∪ K_1` is a perfect code in `biCayleySum R L S` (`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`), then
`S⁻¹ * K = S * H` and `S * H` is inverse-closed (`(S * H)⁻¹ = S * H`). -/
theorem inv_mul_eq_mul_of_isPerfectCode_biCayley_normal {R L S : Set G}
    {H K : Subgroup G} [H.Normal] [K.Normal]
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) :
    S⁻¹ * (K : Set G) = S * (H : Set G) ∧ (S * (H : Set G))⁻¹ = S * (H : Set G) := by
  obtain ⟨_, _, hRH, hLK⟩ := (isPerfectCode_biCayley_biCayleyCode_iff hR hL hRL H K).mp hperf
  have hSK_H : (S⁻¹ * (K : Set G)) * (H : Set G) = S⁻¹ * (K : Set G) :=
    set_mul_subgroup_eq_of_sdiff_eq hRH.mul_eq
  have hSH_K : (S * (H : Set G)) * (K : Set G) = S * (H : Set G) :=
    set_mul_subgroup_eq_of_sdiff_eq hLK.mul_eq
  have hSK_inv : (S⁻¹ * (K : Set G))⁻¹ = S⁻¹ * (K : Set G) :=
    set_inv_eq_self_of_sdiff_eq hR hRH.mul_eq
  have heq : S⁻¹ * (K : Set G) = S * (H : Set G) := by
    calc S⁻¹ * (K : Set G)
        = (S⁻¹ * (K : Set G))⁻¹ := hSK_inv.symm
      _ = ((S⁻¹ * (K : Set G)) * (H : Set G))⁻¹ := by rw [hSK_H]
      _ = (H : Set G)⁻¹ * (S⁻¹ * (K : Set G))⁻¹ := set_mul_inv_rev _ _
      _ = (H : Set G) * ((K : Set G)⁻¹ * (S⁻¹)⁻¹) := by
            rw [subgroup_coe_inv, set_mul_inv_rev]
      _ = (H : Set G) * ((K : Set G) * S) := by rw [subgroup_coe_inv, inv_inv]
      _ = (H : Set G) * (S * (K : Set G)) := by rw [normal_coe_mul_comm K S]
      _ = ((H : Set G) * S) * (K : Set G) := ( mul_assoc _ _ _ ).symm
      _ = (S * (H : Set G)) * (K : Set G) := by rw [normal_coe_mul_comm H S]
      _ = S * (H : Set G) := hSH_K
  exact ⟨heq, by rw [← heq, hSK_inv]⟩

/-- **Unequal-order normal-subgroup cross-edge vanishing**: in a finite group `G`, if `H, K ⊴ G`
are normal subgroups with `Nat.card H ≠ Nat.card K` and `H_0 ∪ K_1` is a perfect code in
`biCayleySum R L S` (`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`), then `S = ∅`. -/
theorem eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne [Finite G] {R L S : Set G}
    {H K : Subgroup G} [H.Normal] [K.Normal]
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G)))
    (hcard : Nat.card H ≠ Nat.card K) :
    S = ∅ := by
  obtain ⟨_, hSK, hSH⟩ := mem_admissibleCrossSets_of_isPerfectCode_biCayleyCode hperf
  obtain ⟨heq, _⟩ := inv_mul_eq_mul_of_isPerfectCode_biCayley_normal hR hL hRL hperf
  let eInv : ↥S ≃ ↥S⁻¹ :=
    { toFun := fun x ↦ ⟨x.1⁻¹, Set.inv_mem_inv.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1⁻¹, Set.mem_inv.mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (inv_inv x.1)
      right_inv := fun y ↦ Subtype.ext (inv_inv y.1) }
  have hcard_S : Nat.card ↥S = Nat.card ↥S⁻¹ := Nat.card_congr eInv
  have hmul_eq : Nat.card ↥S * Nat.card H = Nat.card ↥S * Nat.card K := by
    calc Nat.card ↥S * Nat.card H
        = Nat.card ↥(S * (H : Set G)) := hSH.card_mul
      _ = Nat.card ↥(S⁻¹ * (K : Set G)) := by rw [heq]
      _ = Nat.card ↥S⁻¹ * Nat.card K := hSK.card_mul.symm
      _ = Nat.card ↥S * Nat.card K := by rw [hcard_S]
  have hS_zero : Nat.card ↥S = 0 := by
    by_contra hne
    exact hcard (Nat.mul_left_cancel (Nat.pos_of_ne_zero hne) hmul_eq)
  refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_
  have hpos : 0 < Nat.card ↥S := @Nat.card_pos ↥S ⟨⟨s, hs⟩⟩ Subtype.finite
  omega

end NormalNecessityAndSymmetry

section NormalSufficiencyAndCharacterizations

variable {G : Type*} [Group G]

private lemma exists_inv_eq_self_leftTransversalIn_compl (N : Subgroup G) [N.Normal] (A : Set G)
    (hAN : A * (N : Set G) = A) (hA_one : (1 : G) ∉ A) (hA_inv : A⁻¹ = A)
    (hsq : ∀ g ∉ A, g ^ 2 ∈ N → ∃ n ∈ N, (g * n) ^ 2 = 1) :
    ∃ R : Set G, R⁻¹ = R ∧ (1 : G) ∉ R ∧ IsLeftTransversalIn N (R ∪ {1}) (Set.univ \ A) := by
  classical
  let AQ : Set (G ⧸ N) := QuotientGroup.mk '' A
  have hmk_mem : ∀ g : G, (QuotientGroup.mk g : G ⧸ N) ∈ AQ ↔ g ∈ A := fun g ↦ by
    refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
    rintro ⟨a, ha, hmk⟩
    have han : a⁻¹ * g ∈ N := QuotientGroup.eq.mp hmk
    have hg_mem : a * (a⁻¹ * g) ∈ A * (N : Set G) := ⟨a, ha, a⁻¹ * g, han, rfl⟩
    rwa [mul_inv_cancel_left, hAN] at hg_mem
  have h1_not_AQ : (1 : G ⧸ N) ∉ AQ := by
    rw [← QuotientGroup.mk_one N, hmk_mem]
    exact hA_one
  have hinv_AQ : ∀ q : G ⧸ N, q⁻¹ ∈ AQ ↔ q ∈ AQ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_inv, hmk_mem, hmk_mem, ← Set.mem_inv, hA_inv]
  let liftQ : G ⧸ N → G := fun q ↦ Classical.choose (QuotientGroup.mk_surjective q)
  have hliftQ : ∀ q : G ⧸ N, QuotientGroup.mk (liftQ q) = q :=
    fun q ↦ Classical.choose_spec (QuotientGroup.mk_surjective q)
  have hex_inv : ∀ q : G ⧸ N, q ∉ AQ → q = q⁻¹ →
      ∃ z : G, QuotientGroup.mk z = q ∧ z ^ 2 = 1 := fun q hqA hqi ↦ by
    have hl_not : liftQ q ∉ A := by
      rw [← hmk_mem, hliftQ]
      exact hqA
    have hl_sq : (liftQ q) ^ 2 ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hliftQ, sq, mul_eq_one_iff_eq_inv]
      exact hqi
    obtain ⟨n, hn, hzn⟩ := hsq (liftQ q) hl_not hl_sq
    refine ⟨liftQ q * n, ?_, hzn⟩
    rw [QuotientGroup.mk_mul, hliftQ, (QuotientGroup.eq_one_iff n).mpr hn, mul_one]
  let pairRep : Sym2 (G ⧸ N) → G ⧸ N := fun p ↦
    if hp : ∃ q : G ⧸ N, p = s(q, q⁻¹) then Classical.choose hp else 1
  have hpairRep : ∀ q : G ⧸ N, pairRep s(q, q⁻¹) = q ∨ pairRep s(q, q⁻¹) = q⁻¹ := fun q ↦ by
    have hex : ∃ q' : G ⧸ N, s(q, q⁻¹) = s(q', q'⁻¹) := ⟨q, rfl⟩
    have hspec : s(q, q⁻¹) = s(pairRep s(q, q⁻¹), (pairRep s(q, q⁻¹))⁻¹) := by
      simp only [pairRep, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    exact (Sym2.eq_iff.mp hspec.symm).imp And.left And.left
  let σ : G ⧸ N → G := fun q ↦
    if q = 1 then 1
    else if hqA : q ∈ AQ then liftQ q
    else if hqi : q = q⁻¹ then Classical.choose (hex_inv q hqA hqi)
    else if q = pairRep s(q, q⁻¹) then liftQ (pairRep s(q, q⁻¹))
    else (liftQ (pairRep s(q, q⁻¹)))⁻¹
  have hσ1 : σ 1 = 1 := by simp [σ]
  have hσ_mk : ∀ q : G ⧸ N, QuotientGroup.mk (σ q) = q := fun q ↦ by
    dsimp only [σ]
    split_ifs with hq1 hqA hqi hqp
    · subst hq1; exact QuotientGroup.mk_one N
    · exact hliftQ q
    · exact (Classical.choose_spec (hex_inv q hqA hqi)).1
    · rw [← hqp, hliftQ]
    · rw [QuotientGroup.mk_inv, hliftQ]
      exact (hpairRep q).elim (fun h1 ↦ False.elim (hqp h1.symm)) fun h1 ↦ by rw [h1, inv_inv]
  have hσ_fixed : ∀ (x : G ⧸ N), x ≠ 1 → ∀ (hxA : x ∉ AQ) (hxi : x = x⁻¹),
      σ x = Classical.choose (hex_inv x hxA hxi) := fun x hx1 hxA hxi ↦ by
    dsimp only [σ]
    split_ifs <;> first | contradiction | rfl
  have hσ_pair : ∀ (x : G ⧸ N), x ≠ 1 → x ∉ AQ → x ≠ x⁻¹ →
      σ x = if x = pairRep s(x, x⁻¹) then liftQ (pairRep s(x, x⁻¹))
            else (liftQ (pairRep s(x, x⁻¹)))⁻¹ := fun x hx1 hxA hxi ↦ by
    simp only [σ, hx1, hxA, hxi, ↓reduceIte, ↓reduceDIte]
  have hσ_inv : ∀ q : G ⧸ N, q ∉ AQ → (σ q)⁻¹ = σ q⁻¹ := fun q hqA ↦ by
    by_cases hq1 : q = 1
    · rw [hq1, inv_one, hσ1, inv_one]
    · by_cases hqi : q = q⁻¹
      · conv_rhs => rw [← hqi]
        rw [hσ_fixed q hq1 hqA hqi]
        have hz2 := (Classical.choose_spec (hex_inv q hqA hqi)).2
        rw [sq] at hz2
        exact mul_eq_one_iff_inv_eq.mp hz2
      · have hqinvA : q⁻¹ ∉ AQ := mt (hinv_AQ q).mp hqA
        have hsym : s(q⁻¹, (q⁻¹)⁻¹) = s(q, q⁻¹) := by rw [inv_inv, Sym2.eq_swap]
        rw [hσ_pair q hq1 hqA hqi,
          hσ_pair q⁻¹ (inv_ne_one.mpr hq1) hqinvA (by rw [inv_inv]; exact Ne.symm hqi), hsym]
        by_cases hqp : q = pairRep s(q, q⁻¹)
        · have hqp' : q⁻¹ ≠ pairRep s(q, q⁻¹) := fun h ↦ hqi (hqp.trans h.symm)
          split_ifs; rfl
        · have hqp' : q⁻¹ = pairRep s(q, q⁻¹) := ((hpairRep q).resolve_left (Ne.symm hqp)).symm
          split_ifs; exact inv_inv _
  let R : Set G := σ '' {q : G ⧸ N | q ∉ AQ ∧ q ≠ 1}
  have hR_inv : R⁻¹ = R := by
    ext x
    simp only [R, Set.mem_inv, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨q, ⟨hqA, hq1⟩, hxq⟩ ↦
        ⟨q⁻¹, ⟨mt (hinv_AQ q).mp hqA, inv_ne_one.mpr hq1⟩,
          by rw [← hσ_inv q hqA, hxq, inv_inv]⟩,
      ?_⟩
    rintro ⟨q, ⟨hqA, hq1⟩, rfl⟩
    exact ⟨q⁻¹, ⟨mt (hinv_AQ q).mp hqA, inv_ne_one.mpr hq1⟩, (hσ_inv q hqA).symm⟩
  have hR_one : (1 : G) ∉ R := fun ⟨q, ⟨_, hq1⟩, hσq⟩ ↦
    hq1 (by rw [← hσ_mk q, hσq, QuotientGroup.mk_one N])
  have hR_union : R ∪ {1} = σ '' {q : G ⧸ N | q ∉ AQ} := by
    ext x
    simp only [R, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨q, ⟨hqA, _⟩, rfl⟩ | rfl)
      · exact ⟨q, hqA, rfl⟩
      · exact ⟨1, h1_not_AQ, hσ1⟩
    · rintro ⟨q, hqA, rfl⟩
      by_cases hq1 : q = 1
      · exact Or.inr (hq1 ▸ hσ1)
      · exact Or.inl ⟨q, ⟨hqA, hq1⟩, rfl⟩
  refine ⟨R, hR_inv, hR_one, ?_⟩
  rw [hR_union, isLeftTransversalIn_iff_injOn_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, n₁⟩ ⟨⟨q₁, _, rfl⟩, hn₁⟩ ⟨u₂, n₂⟩ ⟨⟨q₂, _, rfl⟩, hn₂⟩
      (hmul : σ q₁ * n₁ = σ q₂ * n₂)
    have hq_eq : q₁ = q₂ := by
      calc q₁ = QuotientGroup.mk (σ q₁) * 1 := by rw [hσ_mk, mul_one]
        _ = QuotientGroup.mk (σ q₁ * n₁) := by
              rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n₁).mpr hn₁]
        _ = QuotientGroup.mk (σ q₂ * n₂) := by rw [hmul]
        _ = q₂ := by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n₂).mpr hn₂, mul_one,
              hσ_mk]
    subst hq_eq
    exact Prod.ext rfl (mul_left_cancel hmul)
  · ext g
    simp only [Set.mem_mul, Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_sdiff,
      Set.mem_univ, true_and]
    refine ⟨?_, fun hgA ↦ ?_⟩
    · rintro ⟨_, ⟨q, hqA, rfl⟩, n, hn, rfl⟩
      rw [← hmk_mem, QuotientGroup.mk_mul, hσ_mk, (QuotientGroup.eq_one_iff n).mpr hn, mul_one]
      exact hqA
    · have hqA : (QuotientGroup.mk g : G ⧸ N) ∉ AQ := mt (hmk_mem g).mp hgA
      refine ⟨σ (QuotientGroup.mk g), ⟨QuotientGroup.mk g, hqA, rfl⟩,
        (σ (QuotientGroup.mk g))⁻¹ * g, QuotientGroup.eq.mp (hσ_mk _),
        mul_inv_cancel_left _ g⟩

private lemma set_mul_subgroup_idem (T : Set G) (N : Subgroup G) :
    (T * (N : Set G)) * (N : Set G) = T * (N : Set G) := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 1, N.one_mem, mul_one x⟩
  rintro _ ⟨_, htn₁, n₂, hn₂, rfl⟩
  obtain ⟨t, ht, n₁, hn₁, rfl⟩ := Set.mem_mul.mp htn₁
  exact Set.mem_mul.mpr ⟨t, ht, n₁ * n₂, N.mul_mem hn₁ hn₂, (mul_assoc t n₁ n₂).symm⟩

/-- **Sharp characterization of bi-Cayley subgroup perfect codes for normal subgroups at a fixed
cross-connection set `S`**: for normal subgroups `H, K ⊴ G` and `S ⊆ G`, there exist inverse-closed
subsets `R, L ⊆ G` with `1 ∉ R ∪ L` such that `H_0 ∪ K_1` is a perfect code in `biCayleySum R L S`
if and only if `S ∈ admissibleCrossSets H K`, `S⁻¹ * K = S * H`, `(S * H)⁻¹ = S * H`, and
`NormalSquareProperty H K S` holds. -/
theorem exists_isPerfectCode_biCayley_normal_iff (H K : Subgroup G) [H.Normal] [K.Normal]
    (S : Set G) :
    (∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) ↔
      S ∈ admissibleCrossSets H K ∧
        S⁻¹ * (K : Set G) = S * (H : Set G) ∧
        (S * (H : Set G))⁻¹ = S * (H : Set G) ∧
        NormalSquareProperty H K S := by
  refine ⟨?_, ?_⟩
  · rintro ⟨R, L, hR, hL, hRL, hperf⟩
    obtain ⟨heq, hinv⟩ := inv_mul_eq_mul_of_isPerfectCode_biCayley_normal hR hL hRL hperf
    exact ⟨mem_admissibleCrossSets_of_isPerfectCode_biCayleyCode hperf, heq, hinv,
      NormalSquareProperty.of_isPerfectCode_biCayley hR hL hRL hperf⟩
  · rintro ⟨⟨hdS, hSK, hSH⟩, heq, hinv, ⟨hsqH, hsqK⟩⟩
    have h1_not_SH : (1 : G) ∉ S * (H : Set G) := fun h1 ↦
      Set.disjoint_left.mp (disjoint_mul_right_of_disjoint_mul hdS) h1 K.one_mem
    have h1_not_SK : (1 : G) ∉ S⁻¹ * (K : Set G) := heq.symm ▸ h1_not_SH
    have hSK_H : (S⁻¹ * (K : Set G)) * (H : Set G) = S⁻¹ * (K : Set G) := by
      rw [heq, set_mul_subgroup_idem]
    have hSH_K : (S * (H : Set G)) * (K : Set G) = S * (H : Set G) := by
      rw [← heq, set_mul_subgroup_idem]
    have hSK_inv : (S⁻¹ * (K : Set G))⁻¹ = S⁻¹ * (K : Set G) := by rw [heq, hinv]
    obtain ⟨R, hR, h1R, hRH⟩ := exists_inv_eq_self_leftTransversalIn_compl H
      (S⁻¹ * (K : Set G)) hSK_H h1_not_SK hSK_inv hsqH
    obtain ⟨L, hL, h1L, hLK⟩ := exists_inv_eq_self_leftTransversalIn_compl K
      (S * (H : Set G)) hSH_K h1_not_SH hinv hsqK
    have hRL : (1 : G) ∉ R ∪ L := fun h ↦ h.elim h1R h1L
    exact ⟨R, L, hR, hL, hRL,
      (isPerfectCode_biCayley_biCayleyCode_iff hR hL hRL H K).mpr ⟨hSK, hSH, hRH, hLK⟩⟩

/-- **Sharp group-level characterization of bi-Cayley subgroup perfect codes for normal
subgroups**: for normal subgroups `H, K ⊴ G`, `H_0 ∪ K_1` is a bi-Cayley subgroup perfect code of
`G` if and only if there exists `S ∈ admissibleCrossSets H K` satisfying `S⁻¹ * K = S * H`,
`(S * H)⁻¹ = S * H`, and `NormalSquareProperty H K S`. -/
theorem isBiCayleyPerfectCode_normal_iff (H K : Subgroup G) [H.Normal] [K.Normal] :
    IsBiCayleyPerfectCode (H : Set G) (K : Set G) ↔
      ∃ S ∈ admissibleCrossSets H K,
        S⁻¹ * (K : Set G) = S * (H : Set G) ∧
        (S * (H : Set G))⁻¹ = S * (H : Set G) ∧
        NormalSquareProperty H K S := by
  rw [isBiCayleyPerfectCode_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨R, L, S, hR, hL, hRL, hperf⟩
    obtain ⟨hS, heq, hinv, hsq⟩ :=
      (exists_isPerfectCode_biCayley_normal_iff H K S).mp ⟨R, L, hR, hL, hRL, hperf⟩
    exact ⟨S, hS, heq, hinv, hsq⟩
  · rintro ⟨S, hS, heq, hinv, hsq⟩
    obtain ⟨R, L, hR, hL, hRL, hperf⟩ :=
      (exists_isPerfectCode_biCayley_normal_iff H K S).mpr ⟨hS, heq, hinv, hsq⟩
    exact ⟨R, L, S, hR, hL, hRL, hperf⟩

/-- At the empty cross-connection set `S = ∅`, normal subgroups `H, K ⊴ G` form a perfect code
`H_0 ∪ K_1` in `biCayleySum R L ∅` for some inverse-closed `R, L ⊆ G` with `1 ∉ R ∪ L` if and only
if `NormalSquareProperty H K ∅` holds. -/
theorem exists_isPerfectCode_biCayley_empty_normal_iff (H K : Subgroup G) [H.Normal] [K.Normal] :
    (∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G))) ↔
      NormalSquareProperty H K ∅ := by
  rw [exists_isPerfectCode_biCayley_normal_iff H K ∅]
  simp

end NormalSufficiencyAndCharacterizations

section NormalCounterexamples

private lemma set_mul_singleton_one {G : Type*} [Group G] (T : Set G) :
    T * ({1} : Set G) = T := by
  ext x
  simp

private lemma mem_zpowers_iff_of_cube_eq_one {G : Type*} [Group G] {g : G} (hg : g ^ 3 = 1)
    (x : G) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g ∨ x = g ^ 2 := by
  rw [Subgroup.mem_zpowers_iff]
  have hg3 : g ^ (3 : ℤ) = 1 := by simpa using hg
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨k, rfl⟩
    have hdiv : k = 3 * (k / 3) + k % 3 := by omega
    have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by omega)
    have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by omega)
    rw [hdiv, zpow_add, zpow_mul, hg3, one_zpow, one_mul]
    interval_cases (k % 3)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by norm_cast))
  · rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by norm_cast⟩

/-- **Counterexample on $\mathbb{Z}/3\mathbb{Z}$ for a fixed admissible cross-connection set `S`**:
for `H = K = ⊥` in `Multiplicative (ZMod 3)` and `S = {ofAdd 1}`, `S ∈ admissibleCrossSets H K` and
`NormalSquareProperty H K S` holds, yet no inverse-closed `R, L` with `1 ∉ R ∪ L` make `H_0 ∪ K_1`
a perfect code in `biCayleySum R L S` because `S⁻¹ * K ≠ S * H`. -/
theorem not_exists_isPerfectCode_biCayley_zmod_three_fixed_s :
    let G := Multiplicative (ZMod 3)
    let H : Subgroup G := ⊥
    let K : Subgroup G := ⊥
    let S : Set G := {Multiplicative.ofAdd 1}
    S ∈ admissibleCrossSets H K ∧
      NormalSquareProperty H K S ∧
      ¬ ∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
        (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G)) := by
  dsimp only
  let G := Multiplicative (ZMod 3)
  let H : Subgroup G := ⊥
  let S : Set G := {Multiplicative.ofAdd 1}
  have hS : S ∈ admissibleCrossSets H H := by
    rw [mem_admissibleCrossSets_iff, isLeftTransversalIn_self_mul_iff,
      isLeftTransversalIn_self_mul_iff, Subgroup.coe_bot, set_mul_singleton_one,
      Set.inv_singleton]
    refine ⟨?_, Set.pairwiseDisjoint_singleton _ _, Set.pairwiseDisjoint_singleton _ _⟩
    rw [Set.disjoint_singleton]
    decide
  have hsq_bot : ∀ g : G, g ^ 2 ∈ H → ∃ h ∈ H, (g * h) ^ 2 = 1 := by
    intro g hg2
    rw [Subgroup.mem_bot] at hg2
    exact ⟨1, H.one_mem, by rw [mul_one]; exact hg2⟩
  have hprop : NormalSquareProperty H H S :=
    ⟨fun g _ hg2 ↦ hsq_bot g hg2, fun g _ hg2 ↦ hsq_bot g hg2⟩
  have hnot : ¬ ∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
      (biCayleySum R L S).IsPerfectCode (biCayleyCode (H : Set G) (H : Set G)) := by
    rintro ⟨R, L, hR, hL, hRL, hperf⟩
    obtain ⟨heq, _⟩ := inv_mul_eq_mul_of_isPerfectCode_biCayley_normal hR hL hRL hperf
    rw [Subgroup.coe_bot, set_mul_singleton_one, set_mul_singleton_one, Set.inv_singleton] at heq
    have hmem : (Multiplicative.ofAdd 1 : G) ∈ S := rfl
    rw [← heq, Set.mem_singleton_iff] at hmem
    revert hmem
    decide
  exact ⟨hS, hprop, hnot⟩

/-- **Counterexample on $\mathbb{Z}/12\mathbb{Z}$ refuting existential sufficiency of
`NormalSquareProperty`**: in `Multiplicative (ZMod 12)`, for the order-`2` subgroup
`H = ⟨ofAdd 6⟩`, the order-`3` subgroup `K = ⟨ofAdd 4⟩`, and `S = {ofAdd 3, ofAdd 1}`, one has
`S ∈ admissibleCrossSets H K` and `NormalSquareProperty H K S`, yet `H_0 ∪ K_1` is not a perfect
code in any bi-Cayley graph over `Multiplicative (ZMod 12)`. -/
theorem exists_admissible_normalSquareProperty_and_not_isBiCayleyPerfectCode_zmod_twelve :
    let G := Multiplicative (ZMod 12)
    let H : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 6)
    let K : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 4)
    let S : Set G := {Multiplicative.ofAdd 3, Multiplicative.ofAdd 1}
    S ∈ admissibleCrossSets H K ∧
      NormalSquareProperty H K S ∧
      ¬ IsBiCayleyPerfectCode (H : Set G) (K : Set G) := by
  dsimp only
  let G := Multiplicative (ZMod 12)
  let H : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 6)
  let K : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 4)
  let S : Set G := {Multiplicative.ofAdd 3, Multiplicative.ofAdd 1}
  have hH_mem : ∀ x : G, x ∈ H ↔ x = 1 ∨ x = Multiplicative.ofAdd 6 :=
    mem_zpowers_iff_of_sq_eq_one (by decide : (Multiplicative.ofAdd 6 : G) ^ 2 = 1)
  have hK_mem : ∀ x : G, x ∈ K ↔
      x = 1 ∨ x = Multiplicative.ofAdd 4 ∨ x = Multiplicative.ofAdd 8 := by
    intro x
    have h := mem_zpowers_iff_of_cube_eq_one (by decide : (Multiplicative.ofAdd 4 : G) ^ 3 = 1) x
    have hsq : (Multiplicative.ofAdd 4 : G) ^ 2 = Multiplicative.ofAdd 8 := by decide
    rwa [hsq] at h
  have hS_inv_mem : ∀ x : G, x ∈ S⁻¹ ↔ x = .ofAdd 9 ∨ x = .ofAdd 11 := by
    intro x
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp only [S, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases a <;> decide
  have hS : S ∈ admissibleCrossSets H K := by
    rw [mem_admissibleCrossSets_iff, isLeftTransversalIn_iff_injOn_mul,
      isLeftTransversalIn_iff_injOn_mul]
    refine ⟨Set.disjoint_left.mpr ?_, ⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
    · rintro s hs ⟨k, hk, h, hh, rfl⟩
      change k ∈ K at hk
      change h ∈ H at hh
      rw [hK_mem] at hk
      rw [hH_mem] at hh
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hk with rfl | rfl | rfl <;> rcases hh with rfl | rfl <;> revert hs <;> decide
    · rintro ⟨t₁, k₁⟩ ⟨ht₁, hk₁⟩ ⟨t₂, k₂⟩ ⟨ht₂, hk₂⟩ (hmul : t₁ * k₁ = t₂ * k₂)
      change k₁ ∈ K at hk₁
      change k₂ ∈ K at hk₂
      rw [hK_mem] at hk₁ hk₂
      rw [hS_inv_mem] at ht₁ ht₂
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;>
        rcases hk₁ with rfl | rfl | rfl <;> rcases hk₂ with rfl | rfl | rfl <;>
        revert hmul <;> decide
    · rintro ⟨s₁, y₁⟩ ⟨hs₁, hy₁⟩ ⟨s₂, y₂⟩ ⟨hs₂, hy₂⟩ (hmul : s₁ * y₁ = s₂ * y₂)
      change y₁ ∈ H at hy₁
      change y₂ ∈ H at hy₂
      rw [hH_mem] at hy₁ hy₂
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs₁ hs₂
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
        revert hmul <;> decide
  have hprop : NormalSquareProperty H K S := by
    refine ⟨fun g hg_not hg2 ↦ ?_, fun g _ hg2 ↦ ?_⟩
    · rw [hH_mem] at hg2
      have hg_not_odd : ∀ t : G, (t = .ofAdd 9 ∨ t = .ofAdd 11) → ∀ k ∈ K, t * k ≠ g :=
        fun t ht k hk htk ↦ hg_not ⟨t, (hS_inv_mem t).mpr ht, k, hk, htk⟩
      obtain ⟨ga, rfl⟩ := Multiplicative.ofAdd.surjective g
      fin_cases ga
      · exact ⟨1, H.one_mem, by decide⟩
      · exfalso; exact hg_not_odd (.ofAdd 9) (Or.inl rfl) (.ofAdd 4)
          ((hK_mem _).mpr (Or.inr (Or.inl rfl))) (by decide)
      · exfalso; revert hg2; decide
      · exfalso; exact hg_not_odd (.ofAdd 11) (Or.inr rfl) (.ofAdd 4)
          ((hK_mem _).mpr (Or.inr (Or.inl rfl))) (by decide)
      · exfalso; revert hg2; decide
      · exfalso; exact hg_not_odd (.ofAdd 9) (Or.inl rfl) (.ofAdd 8)
          ((hK_mem _).mpr (Or.inr (Or.inr rfl))) (by decide)
      · exact ⟨1, H.one_mem, by decide⟩
      · exfalso; exact hg_not_odd (.ofAdd 11) (Or.inr rfl) (.ofAdd 8)
          ((hK_mem _).mpr (Or.inr (Or.inr rfl))) (by decide)
      · exfalso; revert hg2; decide
      · exfalso; exact hg_not_odd (.ofAdd 9) (Or.inl rfl) 1 K.one_mem (by decide)
      · exfalso; revert hg2; decide
      · exfalso; exact hg_not_odd (.ofAdd 11) (Or.inr rfl) 1 K.one_mem (by decide)
    · refine ⟨g ^ 2, hg2, ?_⟩
      rw [hK_mem] at hg2
      have hcube : (g ^ 2) ^ 3 = 1 := by
        rcases hg2 with h | h | h <;> rw [h] <;> decide
      calc (g * g ^ 2) ^ 2 = (g ^ 3) ^ 2 := by rw [← pow_succ']
        _ = (g ^ 2) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 1 := hcube
  have hcardH : Nat.card H = 2 := by
    let φ : Fin 2 → H
      | 0 => ⟨1, H.one_mem⟩
      | 1 => ⟨Multiplicative.ofAdd 6, (hH_mem _).mpr (Or.inr rfl)⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun i₁ i₂ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hval := congrArg Subtype.val heq
        fin_cases i₁ <;> fin_cases i₂ <;> first | rfl |
          (exfalso; simp only [φ] at hval; revert hval; decide)
      · rcases (hH_mem x).mp hx with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    simpa using (Nat.card_congr (Equiv.ofBijective φ hbij)).symm
  have hcardK : Nat.card K = 3 := by
    let ψ : Fin 3 → K
      | 0 => ⟨1, K.one_mem⟩
      | 1 => ⟨Multiplicative.ofAdd 4, (hK_mem _).mpr (Or.inr (Or.inl rfl))⟩
      | 2 => ⟨Multiplicative.ofAdd 8, (hK_mem _).mpr (Or.inr (Or.inr rfl))⟩
    have hbij : Function.Bijective ψ := by
      refine ⟨fun i₁ i₂ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hval := congrArg Subtype.val heq
        fin_cases i₁ <;> fin_cases i₂ <;> first | rfl |
          (exfalso; simp only [ψ] at hval; revert hval; decide)
      · rcases (hK_mem x).mp hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    simpa using (Nat.card_congr (Equiv.ofBijective ψ hbij)).symm
  have hnot : ¬ IsBiCayleyPerfectCode (H : Set G) (K : Set G) := by
    rintro ⟨R', L', S', hR', hL', hRL', hperf⟩
    have hS'_empty : S' = ∅ :=
      eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne hR' hL' hRL' hperf
        (by rw [hcardH, hcardK]; decide)
    subst hS'_empty
    have hprop0 := NormalSquareProperty.of_isPerfectCode_biCayley hR' hL' hRL' hperf
    obtain ⟨h, hh, hsq⟩ := hprop0.1 (Multiplicative.ofAdd 3) (by simp)
      ((hH_mem _).mpr (Or.inr (by decide)))
    rcases (hH_mem h).mp hh with rfl | rfl <;> revert hsq <;> decide
  exact ⟨hS, hprop, hnot⟩

/-- **Counterexample on $(\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$ refuting
universal necessity of `NormalSquareProperty` over all `S ∈ admissibleCrossSets H K`**: in
`Multiplicative (ZMod 4) × Multiplicative (ZMod 4)`, for `H = ⟨(ofAdd 2, 1)⟩`, one has
`∅ ∈ admissibleCrossSets H H` and `H_0 ∪ H_1` is a bi-Cayley subgroup perfect code of `G`, yet
`NormalSquareProperty H H ∅` fails at `g = (ofAdd 1, 1)`. -/
theorem isBiCayleyPerfectCode_and_not_normalSquareProperty_empty_zmod_four_prod :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)
    let H : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd 2, 1)
    (∅ : Set G) ∈ admissibleCrossSets H H ∧
      IsBiCayleyPerfectCode (H : Set G) (H : Set G) ∧
      ¬ NormalSquareProperty H H ∅ := by
  dsimp only
  let M := Multiplicative (ZMod 4)
  let G := M × M
  let a2 : G := (Multiplicative.ofAdd 2, 1)
  let H : Subgroup G := Subgroup.zpowers a2
  have hH_mem : ∀ x : G, x ∈ H ↔ x = 1 ∨ x = a2 :=
    mem_zpowers_iff_of_sq_eq_one (by decide : a2 ^ 2 = 1)
  let S : Set G :=
    {(Multiplicative.ofAdd 1, 1),
     (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1),
     (Multiplicative.ofAdd 1, Multiplicative.ofAdd 2),
     (Multiplicative.ofAdd 1, Multiplicative.ofAdd 3),
     (1, Multiplicative.ofAdd 1),
     (1, Multiplicative.ofAdd 3)}
  have hSinv_mem : ∀ x : G, x ∈ S⁻¹ ↔
      x = (.ofAdd 3, 1) ∨ x = (.ofAdd 3, .ofAdd 3) ∨ x = (.ofAdd 3, .ofAdd 2) ∨
        x = (.ofAdd 3, .ofAdd 1) ∨ x = (1, .ofAdd 3) ∨ x = (1, .ofAdd 1) := by
    rintro ⟨u, v⟩
    obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
    simp only [S, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases ua <;> fin_cases va <;> decide
  have hSH_mem : ∀ x : G, x ∈ S * (H : Set G) ↔
      x.1.toAdd = 1 ∨ x.1.toAdd = 3 ∨ x.2.toAdd = 1 ∨ x.2.toAdd = 3 := by
    rintro ⟨u, v⟩
    obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
    rw [Set.mem_mul]
    simp only [SetLike.mem_coe, hH_mem, S, a2, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left]
    fin_cases ua <;> fin_cases va <;> decide
  have hSK_mem : ∀ x : G, x ∈ S⁻¹ * (H : Set G) ↔
      x.1.toAdd = 1 ∨ x.1.toAdd = 3 ∨ x.2.toAdd = 1 ∨ x.2.toAdd = 3 := by
    rintro ⟨u, v⟩
    obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
    rw [Set.mem_mul]
    simp only [SetLike.mem_coe, hH_mem, hSinv_mem, a2, exists_eq_or_imp, exists_eq_left]
    fin_cases ua <;> fin_cases va <;> decide
  have heq : S⁻¹ * (H : Set G) = S * (H : Set G) := by
    ext x
    rw [hSK_mem, hSH_mem]
  have hinv : (S * (H : Set G))⁻¹ = S * (H : Set G) := by
    ext ⟨u, v⟩
    obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
    rw [Set.mem_inv, hSH_mem, hSH_mem]
    fin_cases ua <;> fin_cases va <;> decide
  have hS_adm : S ∈ admissibleCrossSets H H := by
    have hHH : (H : Set G) * (H : Set G) = (H : Set G) := by simp
    rw [mem_admissibleCrossSets_iff, hHH, isLeftTransversalIn_iff_injOn_mul,
      isLeftTransversalIn_iff_injOn_mul]
    refine ⟨Set.disjoint_left.mpr ?_, ⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
    · intro s hs hh
      change s ∈ H at hh
      rw [hH_mem] at hh
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hh with rfl | rfl <;> revert hs <;> decide
    · rintro ⟨t₁, y₁⟩ ⟨ht₁, hy₁⟩ ⟨t₂, y₂⟩ ⟨ht₂, hy₂⟩ hmul
      change y₁ ∈ H at hy₁
      change y₂ ∈ H at hy₂
      rw [hH_mem] at hy₁ hy₂
      rw [hSinv_mem] at ht₁ ht₂
      rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases ht₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
        revert hmul <;> decide
    · rintro ⟨s₁, y₁⟩ ⟨hs₁, hy₁⟩ ⟨s₂, y₂⟩ ⟨hs₂, hy₂⟩ hmul
      change y₁ ∈ H at hy₁
      change y₂ ∈ H at hy₂
      rw [hH_mem] at hy₁ hy₂
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs₁ hs₂
      rcases hs₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
        revert hmul <;> decide
  have hsqS : ∀ g : G, g ∉ S * (H : Set G) → g ^ 2 ∈ H → ∃ h ∈ H, (g * h) ^ 2 = 1 := by
    rintro ⟨u, v⟩ hg_not _
    obtain ⟨ua, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨va, rfl⟩ := Multiplicative.ofAdd.surjective v
    rw [hSH_mem] at hg_not
    refine ⟨1, H.one_mem, ?_⟩
    rw [mul_one]
    fin_cases ua <;> fin_cases va <;> revert hg_not <;> decide
  have hperf_G : IsBiCayleyPerfectCode (H : Set G) (H : Set G) :=
    (isBiCayleyPerfectCode_normal_iff H H).mpr
      ⟨S, hS_adm, heq, hinv, ⟨fun g hg hg2 ↦ hsqS g (heq ▸ hg) hg2, hsqS⟩⟩
  have hnot_empty : ¬ NormalSquareProperty H H ∅ := by
    intro hprop0
    obtain ⟨h, hh, hsq⟩ := hprop0.1 (Multiplicative.ofAdd 1, 1) (by simp)
      ((hH_mem _).mpr (Or.inr (by decide)))
    rcases (hH_mem h).mp hh with rfl | rfl <;> revert hsq <;> decide
  exact ⟨empty_mem_admissibleCrossSets H H, hperf_G, hnot_empty⟩

end NormalCounterexamples

/-! ### 5. Odd-Order / Odd-Index Existence and Nontrivial Abelian Cross-Edge Obstruction -/

section OddOrderAndAbelianObstruction

private lemma exists_mul_sq_eq_one_of_odd_card_or_index {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (hN : Odd (Nat.card N) ∨ Odd N.index)
    {g : G} (hg2 : g ^ 2 ∈ N) :
    ∃ n ∈ N, (g * n) ^ 2 = 1 := by
  rcases hN with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hfin : Finite N := Nat.finite_of_card_ne_zero (by omega)
    cases nonempty_fintype N
    have hpowN : (⟨g ^ 2, hg2⟩ : N) ^ Nat.card N = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hpow : (g ^ 2) ^ (2 * m + 1) = 1 := by
      rw [← hm]
      exact congrArg Subtype.val hpowN
    refine ⟨(g ^ 2) ^ m, N.pow_mem hg2 m, ?_⟩
    calc (g * (g ^ 2) ^ m) ^ 2 = (g * g ^ (2 * m)) ^ 2 := by rw [← pow_mul]
      _ = (g ^ (2 * m + 1)) ^ 2 := by rw [← pow_succ']
      _ = g ^ (2 * (2 * m + 1)) := by rw [← pow_mul, mul_comm]
      _ = (g ^ 2) ^ (2 * m + 1) := by rw [pow_mul]
      _ = 1 := hpow
  · have hcardQ : Nat.card (G ⧸ N) = 2 * m + 1 := hm
    have hfinQ : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by omega)
    cases nonempty_fintype (G ⧸ N)
    let q : G ⧸ N := QuotientGroup.mk g
    have hq2 : q ^ 2 = 1 := by
      change QuotientGroup.mk g ^ 2 = 1
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff (g ^ 2)).mpr hg2
    have hq_odd : q ^ (2 * m + 1) = 1 := by
      rw [← hcardQ, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hq1 : q = 1 := by
      calc q = 1 ^ m * q := by simp
        _ = (q ^ 2) ^ m * q := by rw [hq2]
        _ = q ^ (2 * m + 1) := by rw [← pow_mul, ← pow_succ]
        _ = 1 := hq_odd
    have hgN : g ∈ N := (QuotientGroup.eq_one_iff g).mp hq1
    exact ⟨g⁻¹, N.inv_mem hgN, by simp⟩

/-- **Odd-order / odd-index existence at `S = ∅`**: for normal subgroups `H, K ⊴ G`, if
`Odd (Nat.card H) ∨ Odd H.index` and `Odd (Nat.card K) ∨ Odd K.index`, then there exist
inverse-closed subsets `R, L ⊆ G` with `1 ∉ R ∪ L` such that `H_0 ∪ K_1` is a perfect code in
`biCayleySum R L ∅`. -/
theorem exists_isPerfectCode_biCayley_empty_of_odd_card_or_index {G : Type*} [Group G]
    {H K : Subgroup G} [H.Normal] [K.Normal]
    (hH : Odd (Nat.card H) ∨ Odd H.index) (hK : Odd (Nat.card K) ∨ Odd K.index) :
    ∃ R L : Set G, R⁻¹ = R ∧ L⁻¹ = L ∧ (1 : G) ∉ R ∪ L ∧
      (biCayleySum R L ∅).IsPerfectCode (biCayleyCode (H : Set G) (K : Set G)) :=
  (exists_isPerfectCode_biCayley_empty_normal_iff H K).mpr
    ⟨fun _ _ hg2 ↦ exists_mul_sq_eq_one_of_odd_card_or_index hH hg2,
     fun _ _ hg2 ↦ exists_mul_sq_eq_one_of_odd_card_or_index hK hg2⟩

/-- **Odd-order / odd-index existence of bi-Cayley subgroup perfect codes**: for normal subgroups
`H, K ⊴ G`, if `Odd (Nat.card H) ∨ Odd H.index` and `Odd (Nat.card K) ∨ Odd K.index`, then
`H_0 ∪ K_1` is a bi-Cayley subgroup perfect code of `G`. -/
theorem isBiCayleyPerfectCode_of_odd_card_or_index {G : Type*} [Group G]
    {H K : Subgroup G} [H.Normal] [K.Normal]
    (hH : Odd (Nat.card H) ∨ Odd H.index) (hK : Odd (Nat.card K) ∨ Odd K.index) :
    IsBiCayleyPerfectCode (H : Set G) (K : Set G) := by
  obtain ⟨R, L, hR, hL, hRL, hperf⟩ :=
    exists_isPerfectCode_biCayley_empty_of_odd_card_or_index hH hK
  exact ⟨R, L, ∅, hR, hL, hRL, hperf⟩

/-- **Normal cross-edge vanishing with a trivial left code part**: if `H ⊴ G` is a nontrivial
normal subgroup and `(⊥)_0 ∪ H_1` is a perfect code in `biCayleySum R L S` (`R⁻¹ = R`, `L⁻¹ = L`,
`1 ∉ R ∪ L`), then `S = ∅`. -/
theorem eq_empty_of_isPerfectCode_biCayley_bot_left_normal {G : Type*} [Group G]
    {R L S : Set G} {H : Subgroup G} [H.Normal]
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L) (hH : H ≠ ⊥)
    (hperf : (biCayleySum R L S).IsPerfectCode
      (biCayleyCode ((⊥ : Subgroup G) : Set G) (H : Set G))) :
    S = ∅ := by
  obtain ⟨_, hSH, _⟩ := mem_admissibleCrossSets_of_isPerfectCode_biCayleyCode hperf
  obtain ⟨heq, hinv⟩ := inv_mul_eq_mul_of_isPerfectCode_biCayley_normal hR hL hRL hperf
  rw [Subgroup.coe_bot, set_mul_singleton_one] at heq hinv
  obtain ⟨⟨h, hh⟩, hh1_sub⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  have hh1 : h ≠ 1 := fun h0 ↦ hh1_sub (Subtype.ext h0)
  refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ hh1 ?_
  have hs_inv : s ∈ S⁻¹ := hinv.symm ▸ hs
  have hsh_inv : s * h ∈ S⁻¹ := by
    rw [hinv, ← heq]
    exact ⟨s, hs_inv, h, hh, rfl⟩
  have hp := hSH.injOn_mul (x₁ := (s * h, 1)) (x₂ := (s, h))
    ⟨hsh_inv, H.one_mem⟩ ⟨hs_inv, hh⟩ (mul_one (s * h))
  exact (congrArg Prod.snd hp).symm

/-- **Abelian cross-edge vanishing with a trivial left code part**: in an abelian group `G`, if
`H ≤ G` is a nontrivial subgroup and `(⊥)_0 ∪ H_1` is a perfect code in `biCayleySum R L S`
(`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`), then `S = ∅`. -/
theorem eq_empty_of_isPerfectCode_biCayley_bot_left {G : Type*} [CommGroup G]
    {R L S : Set G} {H : Subgroup G}
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L) (hH : H ≠ ⊥)
    (hperf : (biCayleySum R L S).IsPerfectCode
      (biCayleyCode ((⊥ : Subgroup G) : Set G) (H : Set G))) :
    S = ∅ :=
  eq_empty_of_isPerfectCode_biCayley_bot_left_normal hR hL hRL hH hperf

/-- Singleton-carrier form of `eq_empty_of_isPerfectCode_biCayley_bot_left`: in an abelian group
`G`, if `H ≤ G` is nontrivial and `{1}_0 ∪ H_1` is a perfect code in `biCayleySum R L S` (`R⁻¹ = R`,
`L⁻¹ = L`, `1 ∉ R ∪ L`), then `S = ∅`. -/
theorem eq_empty_of_isPerfectCode_biCayley_singleton_one_left {G : Type*} [CommGroup G]
    {R L S : Set G} {H : Subgroup G}
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L) (hH : H ≠ ⊥)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode ({1} : Set G) (H : Set G))) :
    S = ∅ := by
  rw [← Subgroup.coe_bot] at hperf
  exact eq_empty_of_isPerfectCode_biCayley_bot_left hR hL hRL hH hperf

/-- In an abelian group `G`, for any nontrivial subgroup `H ≤ G`, no connected bi-Cayley graph
`biCayleySum R L S` (`R⁻¹ = R`, `L⁻¹ = L`, `1 ∉ R ∪ L`) admits `{1}_0 ∪ H_1` as a perfect code. -/
theorem not_connected_of_isPerfectCode_biCayley_singleton_one_left {G : Type*} [CommGroup G]
    {R L S : Set G} {H : Subgroup G}
    (hR : R⁻¹ = R) (hL : L⁻¹ = L) (hRL : (1 : G) ∉ R ∪ L) (hH : H ≠ ⊥)
    (hperf : (biCayleySum R L S).IsPerfectCode (biCayleyCode ({1} : Set G) (H : Set G))) :
    ¬ (biCayleySum R L S).Connected := by
  rw [eq_empty_of_isPerfectCode_biCayley_singleton_one_left hR hL hRL hH hperf]
  exact not_connected_biCayleySum_empty R L

/-- **Odd-order group criterion**: if `G` is a group of odd cardinality (`Odd (Nat.card G)`), then
for any normal subgroups `H, K ⊴ G`, `H_0 ∪ K_1` is a bi-Cayley subgroup perfect code of `G`. -/
theorem isBiCayleyPerfectCode_of_odd_card {G : Type*} [Group G]
    (H K : Subgroup G) [H.Normal] [K.Normal] (hG : Odd (Nat.card G)) :
    IsBiCayleyPerfectCode (H : Set G) (K : Set G) := by
  have hH : Odd (Nat.card H) := (Nat.odd_mul.mp (H.card_mul_index.symm ▸ hG)).1
  have hK : Odd (Nat.card K) := (Nat.odd_mul.mp (K.card_mul_index.symm ▸ hG)).1
  exact isBiCayleyPerfectCode_of_odd_card_or_index (Or.inl hH) (Or.inl hK)

end OddOrderAndAbelianObstruction

end Papers.arxiv_2610_16235
