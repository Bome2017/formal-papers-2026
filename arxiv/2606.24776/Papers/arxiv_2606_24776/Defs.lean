module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Xu, "A disproof of the uniform
   witness conjecture", arXiv:2606.24776, https://arxiv.org/abs/2606.24776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ErdosFranklPach
public import PaperLib.Combinatorics.SetFamily.FranklPach

/-!
# Definitions and Extension Calculus for Uniform Witness Families

This module introduces the extremal function `uniformWitnessExtremalOn` (`W_{d, s}(α)`) and
`uniformWitnessExtremal` (`W_{d, s}(n)`) for uniform set systems with fixed-size missing traces
(`Finset.HasForbiddenSubsetAt`), connects them with the Erdős–Ko–Rado theorem, VC-dimension, and
the uniform witness conjecture (`Finset.UniformErdosFranklPachConjecture`), and develops the basic
membership, uniformity, disjointness, and counting API for the extension operator
`extensionFamily d 𝒜 U`.

## Main declarations

* `Papers.arxiv_2606_24776.uniformWitnessExtremalOn`: maximum cardinality of a `(d + 1)`-uniform
  `s`-witness family on a finite ground type `α`, with `card_le_uniformWitnessExtremalOn`,
  `exists_eq_uniformWitnessExtremalOn`, `uniformWitnessExtremalOn_le_iff`,
  `uniformWitnessExtremalOn_congr`, and `uniformWitnessExtremalOn_eq_of_card_eq`.
* `Papers.arxiv_2606_24776.uniformWitnessExtremal`: specialized extremal function `W_{d, s}(n)`
  on `Fin n`, together with the star lower bound (`choose_pred_le_uniformWitnessExtremal`),
  Erdős–Frankl–Pach upper bound (`uniformWitnessExtremal_le_efpExtremal`), exact `s = 0`
  evaluation (`uniformWitnessExtremal_zero_eq_choose_pred`), and equivalence with
  `Finset.UniformErdosFranklPachConjectureAt`.
* `Papers.arxiv_2606_24776.vcDim_le_iff_forall_exists_hasForbiddenSubset`: characterization of
  `(d + 1)`-uniform families with VC-dimension at most `d` via missing traces on each edge.
* `Papers.arxiv_2606_24776.extensionFamily`: the lifted `(d + 1)`-uniform family `ℱ(𝒜, U)`
  extending a pattern family `𝒜 ⊆ 2^C` into a disjoint tail `U`, with membership, uniformity,
  Boolean-operation preservation, and exact cardinality lemmas (`card_extensionFamily`).

## Source correspondence

From `uniform_witness_disproof.tex` (`arXiv:2606.24776`):

* Section 1 (`uniform_witness_disproof.tex:160-174`): VC-dimension equivalence
  (`vcDim_le_iff_forall_exists_hasForbiddenSubset`), `s`-witness families
  (`Finset.HasForbiddenSubsetAt`), extremal function `W_{d, s}(n)` (`uniformWitnessExtremal`),
  `s = 0` Erdős–Ko–Rado evaluation (`uniformWitnessExtremal_zero_eq_choose_pred`), star witness
  (`choose_pred_le_uniformWitnessExtremal`), and Conjecture `\label{conj:witness}`
  (`Finset.UniformErdosFranklPachConjecture` / `Finset.UniformErdosFranklPachConjectureAt`).
* Section 2 (`uniform_witness_disproof.tex:191-195`): extension family `ℱ(𝒜, U)`
  (`extensionFamily`) and its structural and counting lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_24776

open Finset
open scoped Nat

/-! ### Uniform witness extremal function -/

section UniformWitnessExtremal

private lemma hasForbiddenSubsetAt_congr_decidableEq {α : Type*} (d₁ d₂ : DecidableEq α)
    (ℱ : Finset (Finset α)) (s : ℕ) :
    @Finset.HasForbiddenSubsetAt α d₁ ℱ s = @Finset.HasForbiddenSubsetAt α d₂ ℱ s := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rfl

/-- The uniform witness extremal number `W_{d, s}(α)`: the maximum cardinality of a
`(d + 1)`-uniform family `ℱ : Finset (Finset α)` satisfying `ℱ.HasForbiddenSubsetAt s`. -/
noncomputable def uniformWitnessExtremalOn (d s : ℕ) (α : Type*) [Fintype α] : ℕ := by
  classical
  exact (((Finset.univ : Finset α).powersetCard (d + 1)).powerset.filter
    (fun ℱ : Finset (Finset α) ↦ ℱ.HasForbiddenSubsetAt s)).sup Finset.card

/-- Every `(d + 1)`-uniform family `ℱ` on `α` satisfying `HasForbiddenSubsetAt s` has
cardinality at most `uniformWitnessExtremalOn d s α`. -/
theorem card_le_uniformWitnessExtremalOn {d s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hforb : ℱ.HasForbiddenSubsetAt s) :
    #ℱ ≤ uniformWitnessExtremalOn d s α := by
  classical
  unfold uniformWitnessExtremalOn
  refine Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩)
  · intro F hF
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, hℱ hF⟩
  · rwa [hasForbiddenSubsetAt_congr_decidableEq _ ‹DecidableEq α› ℱ s]

/-- There exists a `(d + 1)`-uniform family `ℱ` on `α` satisfying `HasForbiddenSubsetAt s`
and attaining `#ℱ = uniformWitnessExtremalOn d s α`. -/
theorem exists_eq_uniformWitnessExtremalOn (d s : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ ℱ : Finset (Finset α),
      (ℱ : Set (Finset α)).Sized (d + 1) ∧
      ℱ.HasForbiddenSubsetAt s ∧
      #ℱ = uniformWitnessExtremalOn d s α := by
  let 𝒞 : Finset (Finset (Finset α)) := by
    classical
    exact ((Finset.univ : Finset α).powersetCard (d + 1)).powerset.filter
      (fun ℱ : Finset (Finset α) ↦ ℱ.HasForbiddenSubsetAt s)
  have hne : 𝒞.Nonempty := by
    classical
    exact ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.hasForbiddenSubsetAt_empty s⟩⟩
  obtain ⟨ℱ, hℱmem, hmax⟩ := Finset.exists_mem_eq_sup 𝒞 hne Finset.card
  have hℱmem' : ℱ ∈ ((Finset.univ : Finset α).powersetCard (d + 1)).powerset ∧
      ℱ.HasForbiddenSubsetAt s := by
    classical
    exact Finset.mem_filter.mp hℱmem
  refine ⟨ℱ, fun F hF ↦ (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hℱmem'.1 hF)).2,
    hℱmem'.2, ?_⟩
  classical
  unfold uniformWitnessExtremalOn
  rw [← hmax]
  refine congr_arg (Finset.sup · Finset.card) ?_
  ext ℱ'
  simp only [𝒞, Finset.mem_filter, Finset.mem_powerset]
  exact and_congr_right fun _ ↦ iff_of_eq (by congr 1)

/-- Upper-bound characterization of `uniformWitnessExtremalOn`: `uniformWitnessExtremalOn d s α ≤ m`
if and only if every `(d + 1)`-uniform `s`-witness family on `α` has size at most `m`. -/
theorem uniformWitnessExtremalOn_le_iff {d s m : ℕ} {α : Type*} [Fintype α] [DecidableEq α] :
    uniformWitnessExtremalOn d s α ≤ m ↔
      ∀ ℱ : Finset (Finset α), (ℱ : Set (Finset α)).Sized (d + 1) →
        ℱ.HasForbiddenSubsetAt s → #ℱ ≤ m := by
  refine ⟨fun h ℱ hℱ hforb ↦ (card_le_uniformWitnessExtremalOn hℱ hforb).trans h, fun h ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hforb, hcard⟩ := exists_eq_uniformWitnessExtremalOn d s α
  exact hcard ▸ h ℱ hℱ hforb

private theorem hasForbiddenSubsetAt_image_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {ℱ : Finset (Finset α)} {s : ℕ} (h : ℱ.HasForbiddenSubsetAt s) :
    (ℱ.image (Finset.map e.toEmbedding)).HasForbiddenSubsetAt s := by
  intro F' hF'
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hF'
  obtain ⟨B, hBF, hBcard, hBne⟩ := h F hF
  refine ⟨B.map e.toEmbedding, Finset.map_subset_map.mpr hBF, ?_, ?_⟩
  · rwa [Finset.card_map]
  · intro G' hG'
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hG'
    rw [← Finset.map_inter]
    intro hEq
    exact hBne G hG (Finset.map_injective e.toEmbedding hEq)

/-- Equivalent finite ground types have equal uniform witness extremal numbers. -/
theorem uniformWitnessExtremalOn_congr {d s : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) :
    uniformWitnessExtremalOn d s α = uniformWitnessExtremalOn d s β := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, hforb, hcard⟩ := exists_eq_uniformWitnessExtremalOn d s α
    rw [← hcard]
    let ℱ' : Finset (Finset β) := ℱ.image (Finset.map e.toEmbedding)
    have hcard' : #ℱ = #ℱ' :=
      (Finset.card_image_of_injective ℱ (Finset.map_injective e.toEmbedding)).symm
    rw [hcard']
    refine card_le_uniformWitnessExtremalOn (fun F hF ↦ ?_)
      (hasForbiddenSubsetAt_image_equiv e hforb)
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hF
    rw [Finset.card_map, hℱ hA]
  · obtain ⟨ℱ, hℱ, hforb, hcard⟩ := exists_eq_uniformWitnessExtremalOn d s β
    rw [← hcard]
    let ℱ' : Finset (Finset α) := ℱ.image (Finset.map e.symm.toEmbedding)
    have hcard' : #ℱ = #ℱ' :=
      (Finset.card_image_of_injective ℱ (Finset.map_injective e.symm.toEmbedding)).symm
    rw [hcard']
    refine card_le_uniformWitnessExtremalOn (fun F hF ↦ ?_)
      (hasForbiddenSubsetAt_image_equiv e.symm hforb)
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hF
    rw [Finset.card_map, hℱ hA]

/-- Any finite ground type `α` of cardinality `n` satisfies
`uniformWitnessExtremalOn d s α = uniformWitnessExtremalOn d s (Fin n)`. -/
theorem uniformWitnessExtremalOn_eq_of_card_eq {d s n : ℕ} {α : Type*} [Fintype α]
    (h : Fintype.card α = n) :
    uniformWitnessExtremalOn d s α = uniformWitnessExtremalOn d s (Fin n) :=
  uniformWitnessExtremalOn_congr (Fintype.equivFinOfCardEq h)

/-- The uniform witness extremal number `W_{d, s}(n)` on `Fin n`: the maximum cardinality of a
`(d + 1)`-uniform `s`-witness family in `(Finset.univ : Finset (Fin n)).powersetCard (d + 1)`. -/
noncomputable def uniformWitnessExtremal (d s n : ℕ) : ℕ :=
  uniformWitnessExtremalOn d s (Fin n)

/-- Definitional unfolding of `uniformWitnessExtremal`. -/
theorem uniformWitnessExtremal_def (d s n : ℕ) :
    uniformWitnessExtremal d s n = uniformWitnessExtremalOn d s (Fin n) := by
  unfold uniformWitnessExtremal
  rfl

/-- Every `(d + 1)`-uniform `s`-witness family `ℱ` on `Fin n` satisfies
`#ℱ ≤ uniformWitnessExtremal d s n`. -/
theorem card_le_uniformWitnessExtremal {d s n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized (d + 1)) (hforb : ℱ.HasForbiddenSubsetAt s) :
    #ℱ ≤ uniformWitnessExtremal d s n := by
  rw [uniformWitnessExtremal_def]
  exact card_le_uniformWitnessExtremalOn hℱ hforb

/-- There exists a `(d + 1)`-uniform `s`-witness family `ℱ` on `Fin n` attaining
`#ℱ = uniformWitnessExtremal d s n`. -/
theorem exists_eq_uniformWitnessExtremal (d s n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized (d + 1) ∧
      ℱ.HasForbiddenSubsetAt s ∧
      #ℱ = uniformWitnessExtremal d s n := by
  rw [uniformWitnessExtremal_def]
  exact exists_eq_uniformWitnessExtremalOn d s (Fin n)

/-- The `(d + 1)`-uniform star family gives the lower bound
`(n - 1).choose d ≤ uniformWitnessExtremal d s n` for all `1 ≤ n` and `s ≤ d`. -/
theorem choose_pred_le_uniformWitnessExtremal {d s n : ℕ} (hn : 1 ≤ n) (hs : s ≤ d) :
    (n - 1).choose d ≤ uniformWitnessExtremal d s n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ℱ, hℱ, hforb, _, hcard⟩ :=
    Finset.exists_sized_hasForbiddenSubsetAt_card_eq_choose_pred (α := Fin n) hs
  rw [Fintype.card_fin] at hcard
  rw [← hcard]
  exact card_le_uniformWitnessExtremal hℱ hforb

/-- Every `(d + 1)`-uniform `s`-witness family with `s ≤ d` has VC-dimension at most `d`,
so `uniformWitnessExtremal d s n ≤ Finset.efpExtremal d n`. -/
theorem uniformWitnessExtremal_le_efpExtremal {d s n : ℕ} (hs : s ≤ d) :
    uniformWitnessExtremal d s n ≤ Finset.efpExtremal d n := by
  obtain ⟨ℱ, hℱ, hforb, hcard⟩ := exists_eq_uniformWitnessExtremal d s n
  rw [← hcard]
  refine Finset.card_le_efpExtremal hℱ ?_
  refine Finset.vcDim_le_of_forall_exists_subset_notMem_trace hℱ fun F hF ↦ ?_
  obtain ⟨B, hB⟩ := Finset.exists_hasForbiddenSubset_of_hasForbiddenSubsetAt hℱ hs hforb F hF
  exact ⟨B, hB.subset, (Finset.hasForbiddenSubset_iff_notMem_trace.mp hB).2⟩

/-- Frankl–Pach upper bound for `s`-witness families (`s ≤ d`):
`uniformWitnessExtremal d s n ≤ n.choose d`. -/
theorem uniformWitnessExtremal_le_choose {d s n : ℕ} (hs : s ≤ d) :
    uniformWitnessExtremal d s n ≤ n.choose d :=
  (uniformWitnessExtremal_le_efpExtremal hs).trans (Finset.efpExtremal_le_choose d n)

/-- Equivalence between `Finset.UniformErdosFranklPachConjectureAt n d s` and the extremal
inequality `uniformWitnessExtremal d s n ≤ (n - 1).choose d` for `2 * (d + 1) ≤ n` and
`s ≤ d`. -/
theorem uniformErdosFranklPachConjectureAt_iff_uniformWitnessExtremal_le (n d s : ℕ) :
    Finset.UniformErdosFranklPachConjectureAt n d s ↔
      (2 * (d + 1) ≤ n → s ≤ d → uniformWitnessExtremal d s n ≤ (n - 1).choose d) := by
  rw [Finset.uniformErdosFranklPachConjectureAt_def]
  refine ⟨fun hconj hn hs ↦ ?_, fun hle hn hs ℱ hℱ hforb ↦ ?_⟩
  · obtain ⟨ℱ, hℱ, hforb, hcard⟩ := exists_eq_uniformWitnessExtremal d s n
    exact hcard ▸ hconj hn hs ℱ hℱ hforb
  · exact (card_le_uniformWitnessExtremal hℱ hforb).trans (hle hn hs)

/-- Exact evaluation at `s = 0`: for all `2 * (d + 1) ≤ n`,
`uniformWitnessExtremal d 0 n = (n - 1).choose d` by the Erdős–Ko–Rado theorem. -/
theorem uniformWitnessExtremal_zero_eq_choose_pred {d n : ℕ} (hn : 2 * (d + 1) ≤ n) :
    uniformWitnessExtremal d 0 n = (n - 1).choose d := by
  have hhi : uniformWitnessExtremal d 0 n ≤ (n - 1).choose d :=
    (uniformErdosFranklPachConjectureAt_iff_uniformWitnessExtremal_le n d 0).mp
      (Finset.uniformErdosFranklPachConjectureAt_zero n d) hn (Nat.zero_le d)
  have hlo : (n - 1).choose d ≤ uniformWitnessExtremal d 0 n :=
    choose_pred_le_uniformWitnessExtremal (by omega) (Nat.zero_le d)
  omega

/-- For a `(d + 1)`-uniform family `ℱ` on an arbitrary type `α`, `ℱ.vcDim ≤ d` holds if and
only if every `F ∈ ℱ` admits a forbidden subset in `ℱ`. -/
theorem vcDim_le_iff_forall_exists_hasForbiddenSubset {α : Type*} [DecidableEq α] {d : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) :
    ℱ.vcDim ≤ d ↔ ∀ F ∈ ℱ, ∃ B, ℱ.HasForbiddenSubset F B := by
  refine ⟨fun hvc ↦ Finset.exists_hasForbiddenSubset_of_sized_vcDim_le hℱ hvc, fun hforb ↦ ?_⟩
  refine Finset.vcDim_le_of_forall_exists_subset_notMem_trace hℱ fun F hF ↦ ?_
  obtain ⟨B, hB⟩ := hforb F hF
  exact ⟨B, hB.subset, (Finset.hasForbiddenSubset_iff_notMem_trace.mp hB).2⟩

end UniformWitnessExtremal

/-! ### Extension family operator -/

section ExtensionFamily

variable {α : Type*} [DecidableEq α]

/-- The extension family `ℱ(𝒜, U) = {P ∪ A | P ∈ 𝒜, A ∈ U.powersetCard (d + 1 - #P)}` of
`(d + 1)`-element sets formed by extending patterns `P ∈ 𝒜` (with `#P ≤ d + 1`) by subsets
`A ⊆ U`. Patterns with `#P > d + 1` contribute nothing, avoiding natural-number subtraction
truncation at zero. -/
def extensionFamily (d : ℕ) (𝒜 : Finset (Finset α)) (U : Finset α) : Finset (Finset α) :=
  𝒜.biUnion fun P ↦
    if #P ≤ d + 1 then (U.powersetCard (d + 1 - #P)).image (fun A ↦ P ∪ A) else ∅

/-- Definitional unfolding of `extensionFamily`. -/
theorem extensionFamily_def (d : ℕ) (𝒜 : Finset (Finset α)) (U : Finset α) :
    extensionFamily d 𝒜 U =
      𝒜.biUnion fun P ↦
        if #P ≤ d + 1 then (U.powersetCard (d + 1 - #P)).image (fun A ↦ P ∪ A) else ∅ := by
  unfold extensionFamily
  rfl

/-- Membership characterization for `extensionFamily`. -/
@[simp, grind =]
theorem mem_extensionFamily {d : ℕ} {𝒜 : Finset (Finset α)} {U F : Finset α} :
    F ∈ extensionFamily d 𝒜 U ↔
      ∃ P ∈ 𝒜, #P ≤ d + 1 ∧ ∃ A ∈ U.powersetCard (d + 1 - #P), P ∪ A = F := by
  rw [extensionFamily_def, Finset.mem_biUnion]
  refine ⟨fun ⟨P, hP, hmem⟩ ↦ ?_, fun ⟨P, hP, hle, A, hA, hF⟩ ↦ ?_⟩
  · split_ifs at hmem with hle
    · obtain ⟨A, hA, hF⟩ := Finset.mem_image.mp hmem
      exact ⟨P, hP, hle, A, hA, hF⟩
    · exact False.elim (Finset.notMem_empty F hmem)
  · refine ⟨P, hP, ?_⟩
    simp only [hle, ↓reduceIte, Finset.mem_image]
    exact ⟨A, hA, hF⟩

/-- The extension of the empty pattern family is empty. -/
@[simp]
theorem extensionFamily_empty_left (d : ℕ) (U : Finset α) :
    extensionFamily d (∅ : Finset (Finset α)) U = ∅ := by
  ext F
  simp

/-- Extending a union of pattern families yields the union of the extensions. -/
theorem extensionFamily_union (d : ℕ) (𝒜 ℬ : Finset (Finset α)) (U : Finset α) :
    extensionFamily d (𝒜 ∪ ℬ) U = extensionFamily d 𝒜 U ∪ extensionFamily d ℬ U := by
  ext F
  simp only [mem_extensionFamily, Finset.mem_union]
  constructor
  · rintro ⟨P, hP | hP, hle, A, hA, hF⟩
    · exact Or.inl ⟨P, hP, hle, A, hA, hF⟩
    · exact Or.inr ⟨P, hP, hle, A, hA, hF⟩
  · rintro (⟨P, hP, hle, A, hA, hF⟩ | ⟨P, hP, hle, A, hA, hF⟩)
    · exact ⟨P, Or.inl hP, hle, A, hA, hF⟩
    · exact ⟨P, Or.inr hP, hle, A, hA, hF⟩

/-- Monotonicity of `extensionFamily` in the pattern family `𝒜`. -/
theorem extensionFamily_mono {d : ℕ} {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ ℬ) (U : Finset α) :
    extensionFamily d 𝒜 U ⊆ extensionFamily d ℬ U := by
  intro F hF
  obtain ⟨P, hP, hle, A, hA, hF⟩ := mem_extensionFamily.mp hF
  exact mem_extensionFamily.mpr ⟨P, h𝒜 hP, hle, A, hA, hF⟩

/-- When `P ⊆ C`, `A ⊆ U`, and `Disjoint C U`, intersecting `P ∪ A` with `C` recovers `P`
and intersecting with `U` recovers `A`. -/
theorem union_inter_of_subset_disjoint {C U P A : Finset α} (hCU : Disjoint C U)
    (hPC : P ⊆ C) (hAU : A ⊆ U) :
    (P ∪ A) ∩ C = P ∧ (P ∪ A) ∩ U = A := by
  have hAC : A ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hCU.mono Subset.rfl hAU).symm
  have hPU : P ∩ U = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hCU.mono hPC Subset.rfl)
  refine ⟨?_, ?_⟩
  · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hPC, hAC, Finset.union_empty]
  · rw [Finset.union_inter_distrib_right, hPU, Finset.empty_union, Finset.inter_eq_left.mpr hAU]

/-- Every `F ∈ extensionFamily d 𝒜 U` splits uniquely as `(F ∩ C) ∪ (F ∩ U)` with
`F ∩ C ∈ 𝒜`, `#(F ∩ C) ≤ d + 1`, and `F ∩ U ∈ U.powersetCard (d + 1 - #(F ∩ C))` whenever
`Disjoint C U` and every pattern in `𝒜` lies in `C`. -/
theorem mem_extensionFamily_split {d : ℕ} {C U F : Finset α} {𝒜 : Finset (Finset α)}
    (hCU : Disjoint C U) (h𝒜 : ∀ P ∈ 𝒜, P ⊆ C) (hF : F ∈ extensionFamily d 𝒜 U) :
    F ∩ C ∈ 𝒜 ∧ #(F ∩ C) ≤ d + 1 ∧ F ∩ U ∈ U.powersetCard (d + 1 - #(F ∩ C)) ∧
      (F ∩ C) ∪ (F ∩ U) = F := by
  obtain ⟨P, hP, hle, A, hA, rfl⟩ := mem_extensionFamily.mp hF
  have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
  obtain ⟨hFC, hFU⟩ := union_inter_of_subset_disjoint hCU (h𝒜 P hP) hAU
  rw [hFC, hFU]
  exact ⟨hP, hle, hA, rfl⟩

/-- When `Disjoint C U` and `∀ P ∈ 𝒜, P ⊆ C`, `extensionFamily d 𝒜 U` is `(d + 1)`-uniform. -/
theorem sized_extensionFamily {d : ℕ} {C U : Finset α} {𝒜 : Finset (Finset α)}
    (hCU : Disjoint C U) (h𝒜 : ∀ P ∈ 𝒜, P ⊆ C) :
    (extensionFamily d 𝒜 U : Set (Finset α)).Sized (d + 1) := by
  intro F hF
  obtain ⟨P, hP, hle, A, hA, rfl⟩ := mem_extensionFamily.mp hF
  have hA' := Finset.mem_powersetCard.mp hA
  have hdisj : Disjoint P A := hCU.mono (h𝒜 P hP) hA'.1
  rw [Finset.card_union_of_disjoint hdisj, hA'.2]
  omega

/-- Disjoint pattern families inside `C` have disjoint extensions into a disjoint tail `U`. -/
theorem disjoint_extensionFamily {d : ℕ} {C U : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (hCU : Disjoint C U) (h𝒜 : ∀ P ∈ 𝒜, P ⊆ C) (hℬ : ∀ P ∈ ℬ, P ⊆ C)
    (hdisj : Disjoint 𝒜 ℬ) :
    Disjoint (extensionFamily d 𝒜 U) (extensionFamily d ℬ U) := by
  rw [Finset.disjoint_left]
  intro F hF₁ hF₂
  have h₁ := (mem_extensionFamily_split hCU h𝒜 hF₁).1
  have h₂ := (mem_extensionFamily_split hCU hℬ hF₂).1
  exact Finset.disjoint_left.mp hdisj h₁ h₂

/-- Extending a set difference `𝒜 \ ℬ` of pattern families inside `C` equals the difference of
their extensions into a disjoint tail `U`. -/
theorem extensionFamily_sdiff {d : ℕ} {C U : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (hCU : Disjoint C U) (h𝒜 : ∀ P ∈ 𝒜, P ⊆ C) (hℬ : ∀ P ∈ ℬ, P ⊆ C) :
    extensionFamily d (𝒜 \ ℬ) U = extensionFamily d 𝒜 U \ extensionFamily d ℬ U := by
  ext F
  simp only [Finset.mem_sdiff, mem_extensionFamily]
  constructor
  · rintro ⟨P, ⟨hP₁, hP₂⟩, hle, A, hA, rfl⟩
    have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
    obtain ⟨hFC, _⟩ := union_inter_of_subset_disjoint hCU (h𝒜 P hP₁) hAU
    refine ⟨⟨P, hP₁, hle, A, hA, rfl⟩, ?_⟩
    rintro ⟨Q, hQ₂, _, B, hB, hEq⟩
    have hBU : B ⊆ U := (Finset.mem_powersetCard.mp hB).1
    have hQC : (Q ∪ B) ∩ C = Q := (union_inter_of_subset_disjoint hCU (hℬ Q hQ₂) hBU).1
    rw [hEq, hFC] at hQC
    exact hP₂ (hQC ▸ hQ₂)
  · rintro ⟨⟨P, hP₁, hle, A, hA, rfl⟩, hnot⟩
    refine ⟨P, ⟨hP₁, fun hP₂ ↦ hnot ⟨P, hP₂, hle, A, hA, rfl⟩⟩, hle, A, hA, rfl⟩

/-- Exact cardinality of extending a single pattern `P ⊆ C` with `#P ≤ d + 1` into a disjoint
tail `U`: `#(extensionFamily d {P} U) = (#U).choose (d + 1 - #P)`. -/
theorem card_extensionFamily_singleton {d : ℕ} {C U P : Finset α} (hCU : Disjoint C U)
    (hPC : P ⊆ C) (hle : #P ≤ d + 1) :
    #(extensionFamily d {P} U) = (#U).choose (d + 1 - #P) := by
  have heq : extensionFamily d {P} U =
      (U.powersetCard (d + 1 - #P)).image (fun A ↦ P ∪ A) := by
    ext F
    simp [hle]
  rw [heq, Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro A hA B hB hAB
  dsimp only at hAB
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
  have h1 := (union_inter_of_subset_disjoint hCU hPC hA.1).2
  have h2 := (union_inter_of_subset_disjoint hCU hPC hB.1).2
  rw [← h1, ← h2, hAB]

/-- Exact cardinality of `extensionFamily d 𝒜 U` when `Disjoint C U` and every `P ∈ 𝒜`
satisfies `P ⊆ C` and `#P ≤ d + 1`. -/
theorem card_extensionFamily {d : ℕ} {C U : Finset α} {𝒜 : Finset (Finset α)}
    (hCU : Disjoint C U) (h𝒜 : ∀ P ∈ 𝒜, P ⊆ C ∧ #P ≤ d + 1) :
    #(extensionFamily d 𝒜 U) = ∑ P ∈ 𝒜, (#U).choose (d + 1 - #P) := by
  rw [extensionFamily_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPC := (h𝒜 P hP).1
    have hle := (h𝒜 P hP).2
    simp only [hle, ↓reduceIte]
    rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
    intro A hA B hB hAB
    dsimp only at hAB
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
    have h1 := (union_inter_of_subset_disjoint hCU hPC hA.1).2
    have h2 := (union_inter_of_subset_disjoint hCU hPC hB.1).2
    rw [← h1, ← h2, hAB]
  · intro P hP Q hQ hPQ
    simp only [Function.onFun, (h𝒜 P hP).2, (h𝒜 Q hQ).2, ↓reduceIte, Finset.disjoint_left]
    intro F hFP hFQ
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hFP
    obtain ⟨B, hB, hEq⟩ := Finset.mem_image.mp hFQ
    have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
    have hBU : B ⊆ U := (Finset.mem_powersetCard.mp hB).1
    have h1 := (union_inter_of_subset_disjoint hCU (h𝒜 P hP).1 hAU).1
    have h2 := (union_inter_of_subset_disjoint hCU (h𝒜 Q hQ).1 hBU).1
    rw [← hEq, h2] at h1
    exact hPQ h1.symm

end ExtensionFamily

end Papers.arxiv_2606_24776
