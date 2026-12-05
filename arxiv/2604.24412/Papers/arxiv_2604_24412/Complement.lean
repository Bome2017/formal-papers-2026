module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.Defs

import Mathlib.Data.Fintype.Card

/-!
# Complement Construction, Sufficient Conditions `(K1)`–`(K3)`, and the `h = 3` Case

This module formalizes Section 1 of
*"Note on polychromatic coloring of hereditary hypergraph families II"* (`arXiv:2604.24412v1`)
together with the explicit `h = 3` construction certifying Theorem `\ref{thm:h3}`:

1. **Conditions `(K1)`–`(K3)`**: `PropertyK1`, `PropertyK2`, `PropertyK3` on a family
   `K : Finset (Finset V)` of subsets of an `(3 * h - 1)`-element vertex type `V`.
2. **Complement construction**: `complementAux h K` (`\mathcal{G} = \binom{V}{h} \setminus \K`)
   and `complementHypergraph h K` (`E(\HH) = \{V \setminus B : B \in \mathcal{G}\}`), proving
   `(2 * h - 1)`-uniformity (`complementHypergraph_isUniform`) and Lemma `\ref{lem:sufficient}`
   (`complementHypergraph_no_polychromatic_three_coloring`,
   `complementHypergraph_heavy_restricted_twoColorable`, `complementHypergraph_properties_of_K123`).
3. **SplitMix64 family and `h = 3` theorem**: `finsetBitmask`, `splitMixSigma`, and
   `appendixFamily h s t`, yielding an unconditional proof under standard Lean axioms of
   Theorem `\ref{thm:h3}` (`exists_five_uniform_no_polychromatic_three_coloring`) using `s₃ = 443`,
   `t₃ = 625000` on `Fin 8`.

## Main declarations

- `Papers.arxiv_2604_24412.PropertyK1`, `Papers.arxiv_2604_24412.PropertyK2`,
  `Papers.arxiv_2604_24412.PropertyK3`: conditions `(K1)`, `(K2)`, `(K3)`.
- `Papers.arxiv_2604_24412.complementAux`, `Papers.arxiv_2604_24412.complementHypergraph`,
  `complementHypergraph_isUniform`, `complementHypergraph_properties_of_K123`.
- `Papers.arxiv_2604_24412.finsetBitmask`, `Papers.arxiv_2604_24412.splitMixSigma`,
  `Papers.arxiv_2604_24412.appendixFamily`,
  `Papers.arxiv_2604_24412.propertyK1_of_allMasksOfCard`,
  `Papers.arxiv_2604_24412.propertyK2_of_allMasksOfCard`,
  `Papers.arxiv_2604_24412.propertyK3_of_allMasksOfCard`.
- `Papers.arxiv_2604_24412.exists_five_uniform_no_polychromatic_three_coloring`: Theorem `h = 3`.

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`:
  `\label{sec:complement}` (`PropertyK1`, `PropertyK2`, `PropertyK3`, `complementAux`,
  `complementHypergraph`), `\label{lem:sufficient}` (`complementHypergraph_properties_of_K123`),
  `\label{thm:h3}` (`exists_five_uniform_no_polychromatic_three_coloring`),
  `\label{app:finite}` (`finsetBitmask`, `splitMixSigma`, `appendixFamily`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_24412

open Finset Hypergraph

section ConditionsAndConstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Condition `(K1)` for a family `K : Finset (Finset V)`: every `(h - 1)`-subset `A` of `V`
admits at least one vertex `v ∈ V \ A` such that `insert v A ∉ K`. -/
def PropertyK1 (h : ℕ) (K : Finset (Finset V)) : Prop :=
  ∀ A ∈ (Finset.univ : Finset V).powersetCard (h - 1),
    ∃ v ∈ Finset.univ \ A, insert v A ∉ K

/-- Definitional unfolding of `PropertyK1`. -/
lemma propertyK1_def (h : ℕ) (K : Finset (Finset V)) :
    PropertyK1 h K ↔
      ∀ A ∈ (Finset.univ : Finset V).powersetCard (h - 1),
        ∃ v ∈ Finset.univ \ A, insert v A ∉ K := Iff.rfl

/-- Characterization of `PropertyK1`. -/
@[simp, grind =]
theorem propertyK1_iff {h : ℕ} {K : Finset (Finset V)} :
    PropertyK1 h K ↔
      ∀ A ∈ (Finset.univ : Finset V).powersetCard (h - 1),
        ∃ v ∈ Finset.univ \ A, insert v A ∉ K := Iff.rfl

/-- Condition `(K2)` for a family `K : Finset (Finset V)`: every `2 * h`-subset `X` of `V`
contains an `h`-subset `R` such that both `R ∈ K` and `X \ R ∈ K`. -/
def PropertyK2 (h : ℕ) (K : Finset (Finset V)) : Prop :=
  ∀ X ∈ (Finset.univ : Finset V).powersetCard (2 * h),
    ∃ R ∈ X.powersetCard h, R ∈ K ∧ X \ R ∈ K

/-- Definitional unfolding of `PropertyK2`. -/
lemma propertyK2_def (h : ℕ) (K : Finset (Finset V)) :
    PropertyK2 h K ↔
      ∀ X ∈ (Finset.univ : Finset V).powersetCard (2 * h),
        ∃ R ∈ X.powersetCard h, R ∈ K ∧ X \ R ∈ K := Iff.rfl

/-- Characterization of `PropertyK2`. -/
@[simp, grind =]
theorem propertyK2_iff {h : ℕ} {K : Finset (Finset V)} :
    PropertyK2 h K ↔
      ∀ X ∈ (Finset.univ : Finset V).powersetCard (2 * h),
        ∃ R ∈ X.powersetCard h, R ∈ K ∧ X \ R ∈ K := Iff.rfl

/-- Condition `(K3)` for a family `K : Finset (Finset V)`: every `h`-subset `Y` of `V` admits an
`(h - 1)`-subset `U ⊆ V \ Y` such that `insert y U ∈ K` for every `y ∈ Y`. -/
def PropertyK3 (h : ℕ) (K : Finset (Finset V)) : Prop :=
  ∀ Y ∈ (Finset.univ : Finset V).powersetCard h,
    ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1), ∀ y ∈ Y, insert y U ∈ K

/-- Definitional unfolding of `PropertyK3`. -/
lemma propertyK3_def (h : ℕ) (K : Finset (Finset V)) :
    PropertyK3 h K ↔
      ∀ Y ∈ (Finset.univ : Finset V).powersetCard h,
        ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1), ∀ y ∈ Y, insert y U ∈ K := Iff.rfl

/-- Characterization of `PropertyK3`. -/
@[simp, grind =]
theorem propertyK3_iff {h : ℕ} {K : Finset (Finset V)} :
    PropertyK3 h K ↔
      ∀ Y ∈ (Finset.univ : Finset V).powersetCard h,
        ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1), ∀ y ∈ Y, insert y U ∈ K := Iff.rfl

/-- The auxiliary `h`-uniform family `\mathcal{G} = \binom{V}{h} \setminus K`. -/
def complementAux (h : ℕ) (K : Finset (Finset V)) : Finset (Finset V) :=
  (Finset.univ : Finset V).powersetCard h \ K

/-- Definitional unfolding of `complementAux`. -/
lemma complementAux_def (h : ℕ) (K : Finset (Finset V)) :
    complementAux h K = (Finset.univ : Finset V).powersetCard h \ K := rfl

/-- Membership characterization for `complementAux h K`. -/
@[simp, grind =]
theorem mem_complementAux_iff {h : ℕ} {K : Finset (Finset V)} {B : Finset V} :
    B ∈ complementAux h K ↔ B.card = h ∧ B ∉ K := by
  simp [complementAux_def, Finset.mem_sdiff, Finset.mem_powersetCard]

/-- The complement hypergraph `H` associated to `K` on `V`, with vertex set `Set.univ` and
hyperedges `{V \ B | B ∈ \binom{V}{h} \setminus K}`. -/
def complementHypergraph (h : ℕ) (K : Finset (Finset V)) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | ∃ B ∈ complementAux h K, ((Finset.univ \ B : Finset V) : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `complementHypergraph h K` is `Set.univ`. -/
@[simp]
theorem complementHypergraph_vertexSet (h : ℕ) (K : Finset (Finset V)) :
    V(complementHypergraph h K) = Set.univ := rfl

/-- Membership characterization for hyperedges of `complementHypergraph h K`. -/
@[simp, grind =]
theorem mem_complementHypergraph_edgeSet_iff {h : ℕ} {K : Finset (Finset V)} {e : Set V} :
    e ∈ E(complementHypergraph h K) ↔
      ∃ B ∈ complementAux h K, ((Finset.univ \ B : Finset V) : Set V) = e := Iff.rfl

/-- When `#V = 3 * h - 1` and `2 ≤ h`, `complementHypergraph h K` is `(2 * h - 1)`-uniform. -/
theorem complementHypergraph_isUniform {h : ℕ} {K : Finset (Finset V)}
    (hh : 2 ≤ h) (hcard : Fintype.card V = 3 * h - 1) :
    (complementHypergraph h K).IsUniform (2 * h - 1) := by
  rw [Hypergraph.isUniform_def]
  rintro e ⟨B, hB, rfl⟩
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
    hcard]
  have hBcard : B.card = h := (mem_complementAux_iff.mp hB).1
  omega

end ConditionsAndConstruction

section EquivTransport

private def mapEquivFamily {U V : Type*} [DecidableEq V] (e : U ≃ V)
    (K : Finset (Finset U)) : Finset (Finset V) :=
  K.image fun S ↦ S.map e.toEmbedding

private lemma mem_mapEquivFamily_iff {U V : Type*} [DecidableEq V]
    (e : U ≃ V) {K : Finset (Finset U)} {T : Finset V} :
    T ∈ mapEquivFamily e K ↔ T.map e.symm.toEmbedding ∈ K := by
  simp only [mapEquivFamily, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have heq : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
      ext x
      simp
    rwa [heq]
  · intro hT
    refine ⟨T.map e.symm.toEmbedding, hT, ?_⟩
    ext y
    simp

/-- Transports an `h`-uniform family `K` satisfying `(K1)`, `(K2)`, and `(K3)` from
`Fin (3 * h - 1)` to any finite type `V` of cardinality `3 * h - 1`. -/
theorem exists_K_of_fin {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ}
    (hcard : Fintype.card V = 3 * h - 1)
    (hex : ∃ K : Finset (Finset (Fin (3 * h - 1))),
      K ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h ∧
      PropertyK1 h K ∧ PropertyK2 h K ∧ PropertyK3 h K) :
    ∃ K : Finset (Finset V),
      K ⊆ (Finset.univ : Finset V).powersetCard h ∧
      PropertyK1 h K ∧ PropertyK2 h K ∧ PropertyK3 h K := by
  let e : Fin (3 * h - 1) ≃ V :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  obtain ⟨K₀, hK₀sub, hk1, hk2, hk3⟩ := hex
  refine ⟨mapEquivFamily e K₀, ?_, ?_, ?_, ?_⟩
  · intro T hT
    simp only [mapEquivFamily, Finset.mem_image] at hT
    obtain ⟨S, hSK, rfl⟩ := hT
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp (hK₀sub hSK)).2]⟩
  · intro A hA
    let A₀ : Finset (Fin (3 * h - 1)) := A.map e.symm.toEmbedding
    have hA₀ : A₀ ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (h - 1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp hA).2]⟩
    obtain ⟨v₀, hv₀, hnotK⟩ := hk1 A₀ hA₀
    have hv₀notA : e v₀ ∉ A := fun hmem ↦
      (Finset.mem_sdiff.mp hv₀).2
        (by simpa [A₀] using Finset.mem_map_of_mem e.symm.toEmbedding hmem)
    refine ⟨e v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₀notA⟩, ?_⟩
    rw [mem_mapEquivFamily_iff]
    have hins : (insert (e v₀) A).map e.symm.toEmbedding = insert v₀ A₀ := by
      ext x
      simp [A₀]
    rwa [hins]
  · intro X hX
    let X₀ : Finset (Fin (3 * h - 1)) := X.map e.symm.toEmbedding
    have hX₀ : X₀ ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (2 * h) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp hX).2]⟩
    obtain ⟨R₀, hR₀, hRK, hSK⟩ := hk2 X₀ hX₀
    obtain ⟨hR₀X, hR₀card⟩ := Finset.mem_powersetCard.mp hR₀
    let R : Finset V := R₀.map e.toEmbedding
    have hRX : R ⊆ X := by
      intro v hv
      obtain ⟨u, huR₀, rfl⟩ := Finset.mem_map.mp hv
      have huX₀ := hR₀X huR₀
      simpa [X₀] using huX₀
    refine ⟨R, Finset.mem_powersetCard.mpr ⟨hRX, by rw [Finset.card_map, hR₀card]⟩, ?_, ?_⟩
    · rw [mem_mapEquivFamily_iff]
      have heq : R.map e.symm.toEmbedding = R₀ := by ext x; simp [R]
      rwa [heq]
    · rw [mem_mapEquivFamily_iff]
      have heq : (X \ R).map e.symm.toEmbedding = X₀ \ R₀ := by
        ext x
        simp [X₀, R]
      rwa [heq]
  · intro Y hY
    let Y₀ : Finset (Fin (3 * h - 1)) := Y.map e.symm.toEmbedding
    have hY₀ : Y₀ ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp hY).2]⟩
    obtain ⟨U₀, hU₀, hUstar⟩ := hk3 Y₀ hY₀
    obtain ⟨hU₀Y, hU₀card⟩ := Finset.mem_powersetCard.mp hU₀
    let U : Finset V := U₀.map e.toEmbedding
    have hUY : U ⊆ Finset.univ \ Y := by
      intro v hv
      obtain ⟨u, huU₀, rfl⟩ := Finset.mem_map.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heuY ↦ ?_⟩
      exact (Finset.mem_sdiff.mp (hU₀Y huU₀)).2 (by simpa [Y₀] using heuY)
    refine ⟨U, Finset.mem_powersetCard.mpr ⟨hUY, by rw [Finset.card_map, hU₀card]⟩,
      fun y hyY ↦ ?_⟩
    rw [mem_mapEquivFamily_iff]
    have hins : (insert y U).map e.symm.toEmbedding = insert (e.symm y) U₀ := by
      ext x
      simp [U, Equiv.eq_symm_apply]
    rw [hins]
    exact hUstar (e.symm y) (by simpa [Y₀] using Finset.mem_map_of_mem e.symm.toEmbedding hyY)

end EquivTransport

section SufficientLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under `(K1)` with `#V = 3 * h - 1` and `2 ≤ h`, `complementHypergraph h K` admits no
polychromatic `3`-coloring. -/
theorem complementHypergraph_no_polychromatic_three_coloring {h : ℕ} {K : Finset (Finset V)}
    (hh : 2 ≤ h) (hcard : Fintype.card V = 3 * h - 1) (hk1 : PropertyK1 h K) :
    ¬ IsPolychromaticColorable (complementHypergraph h K) 3 := by
  rintro ⟨c, hc⟩
  have hsum : ∑ j : Fin 3, #(Finset.univ.filter fun v : V ↦ c v = j) = Fintype.card V := by
    simpa [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V)) (t := Finset.univ)
        (f := c) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hsmall : ∃ j : Fin 3, #(Finset.univ.filter fun v : V ↦ c v = j) ≤ h - 1 := by
    by_contra! hge
    have hsum_ge : 3 * h ≤ ∑ j : Fin 3, #(Finset.univ.filter fun v : V ↦ c v = j) := by
      have hle : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          h ≤ #(Finset.univ.filter fun v : V ↦ c v = j) :=
        fun j _ ↦ by have := hge j; omega
      calc
        3 * h = ∑ _j : Fin 3, h := by simp
        _ ≤ ∑ j : Fin 3, #(Finset.univ.filter fun v : V ↦ c v = j) := Finset.sum_le_sum hle
    omega
  obtain ⟨j, hj⟩ := hsmall
  let S : Finset V := Finset.univ.filter fun v ↦ c v = j
  have hAle : h - 1 ≤ Fintype.card V := by
    rw [hcard]; omega
  obtain ⟨A, hSA, hAcard⟩ := Finset.exists_superset_card_eq hj hAle
  have hAmem : A ∈ (Finset.univ : Finset V).powersetCard (h - 1) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩
  obtain ⟨v, hv, hvnotK⟩ := hk1 A hAmem
  have hvnotA : v ∉ A := (Finset.mem_sdiff.mp hv).2
  let B : Finset V := insert v A
  have hBmem : B ∈ complementAux h K :=
    mem_complementAux_iff.mpr ⟨by rw [Finset.card_insert_of_notMem hvnotA, hAcard]; omega, hvnotK⟩
  have hemem : ((Finset.univ \ B : Finset V) : Set V) ∈ E(complementHypergraph h K) :=
    mem_complementHypergraph_edgeSet_iff.mpr ⟨B, hBmem, rfl⟩
  obtain ⟨w, hw, hcw⟩ := hc _ hemem j
  have hw_notB : w ∉ B := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw)).2
  have hw_notS : w ∉ S := fun hwS ↦ hw_notB (Finset.mem_insert_of_mem (hSA hwS))
  exact hw_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hcw⟩)

private lemma mem_heavyPart_trace_complement_iff {h : ℕ} {K : Finset (Finset V)}
    {X : Set V} {Xf : Finset V} (hXf : (Xf : Set V) = X) {f : Set V} :
    f ∈ E(heavyPart (trace (complementHypergraph h K) X) h) ↔
      ∃ B ∈ complementAux h K, ((Xf \ B : Finset V) : Set V) = f ∧ h ≤ (Xf \ B).card := by
  rw [mem_heavyPart_edgeSet_iff, mem_trace_edgeSet_iff]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hheavy⟩
    obtain ⟨B, hB, rfl⟩ := mem_complementHypergraph_edgeSet_iff.mp he
    have heq : ((Finset.univ \ B : Finset V) : Set V) ∩ X = ((Xf \ B : Finset V) : Set V) := by
      rw [← hXf]
      ext x
      simp [and_comm]
    refine ⟨B, hB, heq.symm, ?_⟩
    rw [heq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hheavy
    exact hheavy
  · rintro ⟨B, hB, rfl, hcard⟩
    refine ⟨⟨((Finset.univ \ B : Finset V) : Set V),
      mem_complementHypergraph_edgeSet_iff.mpr ⟨B, hB, rfl⟩, ?_⟩, ?_⟩
    · rw [← hXf]
      ext x
      simp [and_comm]
    · rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact hcard

private lemma exists_mem_of_not_subset_of_le_card {α : Type*}
    {S T : Finset α} (hcard : T.card < S.card) : ∃ v ∈ S, v ∉ T := by
  by_contra! hsub
  exact hcard.not_ge (Finset.card_le_card hsub)

/-- Under `(K2)` and `(K3)` with `#V = 3 * h - 1` and `2 ≤ h`, every `h`-heavy restricted
subhypergraph of `complementHypergraph h K` is polychromatic `2`-colorable. -/
theorem complementHypergraph_heavy_restricted_twoColorable {h : ℕ} {K : Finset (Finset V)}
    (hh : 2 ≤ h) (hcard : Fintype.card V = 3 * h - 1)
    (hk2 : PropertyK2 h K) (hk3 : PropertyK3 h K) :
    ∀ H' : Hypergraph V,
      IsRestrictedSubhypergraph H' (complementHypergraph h K) →
      IsHeavy H' h → IsPolychromaticColorable H' 2 := by
  intro H' hrest hh'
  obtain ⟨X, -, hsub⟩ := exists_isSubhypergraph_heavyPart_of_isRestrictedSubhypergraph hrest hh'
  refine IsPolychromaticColorable.of_isSubhypergraph hsub ?_
  classical
  let Xf : Finset V := X.toFinset
  have hXf : (Xf : Set V) = X := Set.coe_toFinset X
  by_cases hle : Xf.card ≤ 2 * h - 2
  · obtain ⟨C₀, hC₀X, hC₀card⟩ :=
      Finset.exists_subset_card_eq (Nat.min_le_left Xf.card (h - 1))
    let C₁ : Finset V := Xf \ C₀
    have hC₁card : C₁.card ≤ h - 1 := by
      have hC₁s : C₁.card = Xf.card - C₀.card := Finset.card_sdiff_of_subset hC₀X
      rw [hC₀card] at hC₁s
      by_cases hsm : Xf.card ≤ h - 1
      · simp only [min_eq_left hsm, Nat.sub_self] at hC₁s; omega
      · have hle' : h - 1 ≤ Xf.card := by omega
        simp only [min_eq_right hle'] at hC₁s; omega
    refine ⟨fun v ↦ if v ∈ C₀ then 0 else 1, fun f hf j ↦ ?_⟩
    obtain ⟨B, -, rfl, hBcard⟩ := (mem_heavyPart_trace_complement_iff hXf).mp hf
    have hsubX : Xf \ B ⊆ Xf := Finset.sdiff_subset
    fin_cases j
    · have hnot : ¬ Xf \ B ⊆ Xf \ C₀ := fun hss ↦
        (lt_of_le_of_lt hC₁card (by omega : h - 1 < h)).not_ge
          (hBcard.trans (Finset.card_le_card hss))
      rw [Finset.not_subset] at hnot
      obtain ⟨v, hv, hvnot⟩ := hnot
      have hvC₀ : v ∈ C₀ := by
        have := hsubX hv
        simp only [Finset.mem_sdiff] at hvnot
        tauto
      exact ⟨v, Finset.mem_coe.mpr hv, by simp [hvC₀]⟩
    · have hnot : ¬ Xf \ B ⊆ C₀ := fun hss ↦
        (lt_of_le_of_lt (hC₀card.symm ▸ Nat.min_le_right _ _) (by omega : h - 1 < h)).not_ge
          (hBcard.trans (Finset.card_le_card hss))
      rw [Finset.not_subset] at hnot
      obtain ⟨v, hv, hvnotC₀⟩ := hnot
      exact ⟨v, Finset.mem_coe.mpr hv, by simp [hvnotC₀]⟩
  · by_cases heq1 : Xf.card = 2 * h - 1
    · let Y : Finset V := Finset.univ \ Xf
      have hYcard : Y.card = h := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Xf), Finset.card_univ, hcard, heq1]
        omega
      have hYmem : Y ∈ (Finset.univ : Finset V).powersetCard h :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hYcard⟩
      obtain ⟨U, hUmem, hUstar⟩ := hk3 Y hYmem
      obtain ⟨hUY, hUcard⟩ := Finset.mem_powersetCard.mp hUmem
      have hUX : U ⊆ Xf := fun u hu ↦ by
        have := hUY hu
        simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at this
        exact this
      have hXUcard : (Xf \ U).card = h := by
        rw [Finset.card_sdiff_of_subset hUX, heq1, hUcard]; omega
      refine ⟨fun v ↦ if v ∈ U then 1 else 0, fun f hf j ↦ ?_⟩
      obtain ⟨B, hB, rfl, hBcard⟩ := (mem_heavyPart_trace_complement_iff hXf).mp hf
      obtain ⟨hB_card, hBnotK⟩ := mem_complementAux_iff.mp hB
      fin_cases j
      · obtain ⟨v, hv, hvnotU⟩ :=
          exists_mem_of_not_subset_of_le_card (S := Xf \ B) (T := U) (by omega)
        exact ⟨v, Finset.mem_coe.mpr hv, by simp [hvnotU]⟩
      · by_contra! hno1
        have hss : Xf \ B ⊆ Xf \ U := fun v hv ↦ by
          have hvnotU : v ∉ U := fun hvU ↦ by
            have := hno1 v (Finset.mem_coe.mpr hv)
            simp [hvU] at this
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hvnotU⟩
        have hEqf : Xf \ B = Xf \ U :=
          Finset.eq_of_subset_of_card_le hss (by omega)
        have hBX : B ∩ Xf = U := by
          ext v
          constructor
          · rintro hv
            obtain ⟨hvB, hvX⟩ := Finset.mem_inter.mp hv
            by_contra hvU
            have hmem : v ∈ Xf \ U := Finset.mem_sdiff.mpr ⟨hvX, hvU⟩
            rw [← hEqf, Finset.mem_sdiff] at hmem
            exact hmem.2 hvB
          · intro hvU
            have hvX : v ∈ Xf := hUX hvU
            refine Finset.mem_inter.mpr ⟨?_, hvX⟩
            by_contra hvB
            have hmem : v ∈ Xf \ B := Finset.mem_sdiff.mpr ⟨hvX, hvB⟩
            rw [hEqf, Finset.mem_sdiff] at hmem
            exact hmem.2 hvU
        have hUB : U ⊆ B := fun u hu ↦ (Finset.mem_inter.mp (hBX ▸ hu)).1
        have hBUcard : (B \ U).card = 1 := by
          rw [Finset.card_sdiff_of_subset hUB, hB_card, hUcard]; omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hBUcard
        have hyBU : y ∈ B \ U := hy ▸ Finset.mem_singleton_self y
        have hyB : y ∈ B := (Finset.mem_sdiff.mp hyBU).1
        have hyU : y ∉ U := (Finset.mem_sdiff.mp hyBU).2
        have hyY : y ∈ Y := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ y, fun hyX ↦ hyU ?_⟩
          rw [← hBX]
          exact Finset.mem_inter.mpr ⟨hyB, hyX⟩
        have hBeq : B = insert y U := by
          ext z
          simp only [Finset.mem_insert]
          constructor
          · intro hzB
            by_cases hzU : z ∈ U
            · exact Or.inr hzU
            · left
              have hzBU : z ∈ B \ U := Finset.mem_sdiff.mpr ⟨hzB, hzU⟩
              rw [hy, Finset.mem_singleton] at hzBU
              exact hzBU
          · rintro (rfl | hzU)
            · exact hyB
            · exact hUB hzU
        exact hBnotK (hBeq ▸ hUstar y hyY)
    · by_cases heq2 : Xf.card = 2 * h
      · have hXmem : Xf ∈ (Finset.univ : Finset V).powersetCard (2 * h) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Xf, heq2⟩
        obtain ⟨R, hRmem, hRK, hSK⟩ := hk2 Xf hXmem
        obtain ⟨hRX, hRcard⟩ := Finset.mem_powersetCard.mp hRmem
        have hScard : (Xf \ R).card = h := by
          rw [Finset.card_sdiff_of_subset hRX, heq2, hRcard]; omega
        refine ⟨fun v ↦ if v ∈ R then 0 else 1, fun f hf j ↦ ?_⟩
        obtain ⟨B, hB, rfl, hBcard⟩ := (mem_heavyPart_trace_complement_iff hXf).mp hf
        obtain ⟨hB_card, hBnotK⟩ := mem_complementAux_iff.mp hB
        fin_cases j
        · by_contra! hno0
          have hdisj : Disjoint (Xf \ B) R := Finset.disjoint_left.mpr fun v hv hvR ↦ by
            have := hno0 v (Finset.mem_coe.mpr hv)
            simp [hvR] at this
          have hss : Xf \ B ⊆ Xf \ R :=
            Finset.subset_sdiff.mpr ⟨Finset.sdiff_subset, hdisj⟩
          have hEqf : Xf \ B = Xf \ R :=
            Finset.eq_of_subset_of_card_le hss (by omega)
          have hRB : R ⊆ B := fun r hr ↦ by
            have hrX : r ∈ Xf := hRX hr
            by_contra hrB
            have hmem : r ∈ Xf \ B := Finset.mem_sdiff.mpr ⟨hrX, hrB⟩
            rw [hEqf, Finset.mem_sdiff] at hmem
            exact hmem.2 hr
          have hBeq : B = R := (Finset.eq_of_subset_of_card_le hRB (by omega)).symm
          exact hBnotK (hBeq ▸ hRK)
        · by_contra! hno1
          have hss : Xf \ B ⊆ R := fun v hv ↦ by
            by_contra hvR
            have := hno1 v (Finset.mem_coe.mpr hv)
            simp [hvR] at this
          have hEqf : Xf \ B = R :=
            Finset.eq_of_subset_of_card_le hss (by omega)
          have hSB : Xf \ R ⊆ B := fun s hs ↦ by
            obtain ⟨hsX, hsR⟩ := Finset.mem_sdiff.mp hs
            by_contra hsB
            have hmem : s ∈ Xf \ B := Finset.mem_sdiff.mpr ⟨hsX, hsB⟩
            rw [hEqf] at hmem
            exact hsR hmem
          have hBeq : B = Xf \ R := (Finset.eq_of_subset_of_card_le hSB (by omega)).symm
          exact hBnotK (hBeq ▸ hSK)
      · have hgt : 2 * h + 1 ≤ Xf.card := by omega
        obtain ⟨X₀, hX₀X, hX₀card⟩ := Finset.exists_subset_card_eq (by omega : 2 * h ≤ Xf.card)
        have hX₀mem : X₀ ∈ (Finset.univ : Finset V).powersetCard (2 * h) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X₀, hX₀card⟩
        obtain ⟨R, hRmem, hRK, -⟩ := hk2 X₀ hX₀mem
        obtain ⟨hRX₀, hRcard⟩ := Finset.mem_powersetCard.mp hRmem
        have hRX : R ⊆ Xf := hRX₀.trans hX₀X
        refine ⟨fun v ↦ if v ∈ R then 0 else 1, fun f hf j ↦ ?_⟩
        obtain ⟨B, hB, rfl, hBcard⟩ := (mem_heavyPart_trace_complement_iff hXf).mp hf
        obtain ⟨hB_card, hBnotK⟩ := mem_complementAux_iff.mp hB
        fin_cases j
        · by_contra! hno0
          have hRB : R ⊆ B := fun r hr ↦ by
            by_contra hrB
            have := hno0 r (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hRX hr, hrB⟩))
            simp [hr] at this
          have hBeq : B = R := (Finset.eq_of_subset_of_card_le hRB (by omega)).symm
          exact hBnotK (hBeq ▸ hRK)
        · by_contra! hno1
          have hXR_sub : Xf \ R ⊆ B := fun v hv ↦ by
            obtain ⟨hvX, hvR⟩ := Finset.mem_sdiff.mp hv
            by_contra hvB
            have := hno1 v (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hvX, hvB⟩))
            simp [hvR] at this
          have hXRcard : (Xf \ R).card ≥ h + 1 := by
            rw [Finset.card_sdiff_of_subset hRX, hRcard]; omega
          have hleB := Finset.card_le_card hXR_sub
          omega

/-- If `K : Finset (Finset V)` satisfies `(K1)`, `(K2)`, and `(K3)` with `#V = 3 * h - 1` and
`2 ≤ h`, then `complementHypergraph h K` is `(2 * h - 1)`-uniform, has no polychromatic
`3`-coloring, and all of its `h`-heavy restricted subhypergraphs are polychromatic `2`-colorable.
-/
theorem complementHypergraph_properties_of_K123 {h : ℕ} {K : Finset (Finset V)}
    (hh : 2 ≤ h) (hcard : Fintype.card V = 3 * h - 1)
    (hk1 : PropertyK1 h K) (hk2 : PropertyK2 h K) (hk3 : PropertyK3 h K) :
    (complementHypergraph h K).IsUniform (2 * h - 1) ∧
      ¬ IsPolychromaticColorable (complementHypergraph h K) 3 ∧
      ∀ H' : Hypergraph V,
        IsRestrictedSubhypergraph H' (complementHypergraph h K) →
        IsHeavy H' h → IsPolychromaticColorable H' 2 :=
  ⟨complementHypergraph_isUniform hh hcard,
   complementHypergraph_no_polychromatic_three_coloring hh hcard hk1,
   complementHypergraph_heavy_restricted_twoColorable hh hcard hk2 hk3⟩

end SufficientLemma

section SplitMixWitness

/-- The integer bitmask `b(S) = ∑ i ∈ S, 2 ^ (i : ℕ)` of a subset `S : Finset (Fin n)`. -/
def finsetBitmask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ (i : ℕ)

/-- Definitional unfolding of `finsetBitmask`. -/
lemma finsetBitmask_def {n : ℕ} (S : Finset (Fin n)) :
    finsetBitmask S = ∑ i ∈ S, 2 ^ (i : ℕ) := rfl

/-- The SplitMix64 `64`-bit modulus `2 ^ 64`. -/
def splitMixMod64 : ℕ := 18446744073709551616

/-- The SplitMix64 odd increment constant `0x9e3779b97f4a7c15`. -/
def splitMixGamma : ℕ := 0x9e3779b97f4a7c15

/-- The SplitMix64 mixing function `σ(x)` modulo `2 ^ 64`. -/
def splitMixSigma (x : ℕ) : ℕ :=
  let z0 := (x + splitMixGamma) % splitMixMod64
  let z1 := (Nat.xor z0 (z0 / 1073741824) * 0xbf58476d1ce4e5b9) % splitMixMod64
  let z2 := (Nat.xor z1 (z1 / 134217728) * 0x94d049bb133111eb) % splitMixMod64
  Nat.xor z2 (z2 / 2147483648)

/-- Definitional unfolding of `splitMixSigma`. -/
lemma splitMixSigma_def (x : ℕ) :
    splitMixSigma x =
      let z0 := (x + splitMixGamma) % splitMixMod64
      let z1 := (Nat.xor z0 (z0 / 1073741824) * 0xbf58476d1ce4e5b9) % splitMixMod64
      let z2 := (Nat.xor z1 (z1 / 134217728) * 0x94d049bb133111eb) % splitMixMod64
      Nat.xor z2 (z2 / 2147483648) := rfl

/-- Decidable membership predicate `σ(s ⊕ ((c * b) mod 2^64)) mod 10^6 < t` on bitmasks. -/
def appendixMaskMem (s t b : ℕ) : Bool :=
  Nat.ble (splitMixSigma (Nat.xor s ((splitMixGamma * b) % splitMixMod64)) % 1000000 + 1) t

private lemma ble_succ_eq_true_iff (x t : ℕ) : Nat.ble (x + 1) t = true ↔ x < t :=
  iff_of_eq Nat.ble_eq

/-- Characterization of `appendixMaskMem s t b = true` as strict inequality `< t`. -/
theorem appendixMaskMem_eq_true_iff (s t b : ℕ) :
    appendixMaskMem s t b = true ↔
      splitMixSigma (Nat.xor s ((splitMixGamma * b) % splitMixMod64)) % 1000000 < t :=
  ble_succ_eq_true_iff _ t

/-- Deterministic SplitMix64 `h`-subset family on `Fin (3 * h - 1)` with seed `s` and
threshold `t`. -/
def appendixFamily (h s t : ℕ) : Finset (Finset (Fin (3 * h - 1))) :=
  ((Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h).filter
    fun S ↦ appendixMaskMem s t (finsetBitmask S)

/-- Definitional unfolding of `appendixFamily`. -/
lemma appendixFamily_def (h s t : ℕ) :
    appendixFamily h s t =
      ((Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h).filter
        fun S ↦ appendixMaskMem s t (finsetBitmask S) := rfl

/-- Membership characterization for `appendixFamily h s t`. -/
@[simp, grind =]
theorem mem_appendixFamily_iff {h s t : ℕ} {S : Finset (Fin (3 * h - 1))} :
    S ∈ appendixFamily h s t ↔ S.card = h ∧ appendixMaskMem s t (finsetBitmask S) = true := by
  simp [appendixFamily_def]

/-- Every member of `appendixFamily h s t` is an `h`-element subset of `Fin (3 * h - 1)`. -/
theorem appendixFamily_subset_powersetCard (h s t : ℕ) :
    appendixFamily h s t ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h :=
  Finset.filter_subset _ _

private theorem splitMixSigma_eq_shiftRight (x : ℕ) :
    splitMixSigma x =
      let z0 := (x + splitMixGamma) % (2 ^ 64)
      let z1 := (Nat.xor z0 (z0 >>> 30) * 0xbf58476d1ce4e5b9) % (2 ^ 64)
      let z2 := (Nat.xor z1 (z1 >>> 27) * 0x94d049bb133111eb) % (2 ^ 64)
      Nat.xor z2 (z2 >>> 31) := by
  simp only [splitMixSigma, splitMixMod64, Nat.shiftRight_eq_div_pow]
  norm_num

end SplitMixWitness

section BitmaskReflection

private lemma sum_two_pow_lt_of_lt {n k : ℕ} {S : Finset (Fin n)}
    (hS : ∀ j ∈ S, (j : ℕ) < k) : ∑ j ∈ S, 2 ^ (j : ℕ) < 2 ^ k := by
  classical
  have hsub : S.image (Fin.val : Fin n → ℕ) ⊆ Finset.range k := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hS j hj)
  calc
    ∑ j ∈ S, 2 ^ (j : ℕ) = ∑ x ∈ S.image (Fin.val : Fin n → ℕ), 2 ^ x := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Fin.ext hab
    _ ≤ ∑ x ∈ Finset.range k, 2 ^ x := Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ k - 1 := by
      clear hsub hS S
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
    _ < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos

/-- Every bitmask of a subset of `Fin n` is strictly less than `2 ^ n`. -/
lemma finsetBitmask_lt {n : ℕ} (S : Finset (Fin n)) : finsetBitmask S < 2 ^ n := by
  rw [finsetBitmask_def]
  exact sum_two_pow_lt_of_lt fun j _ ↦ j.2

/-- Membership of `i : Fin n` in `S` holds if and only if bit `i` of `finsetBitmask S` is `1`. -/
lemma mem_iff_finsetBitmask_bit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    i ∈ S ↔ (finsetBitmask S / 2 ^ (i : ℕ)) % 2 = 1 := by
  classical
  let Slo := S.filter fun j : Fin n ↦ (j : ℕ) < i
  let Shi := S.filter fun j : Fin n ↦ (i : ℕ) < j
  have hlow_lt : ∑ j ∈ Slo, 2 ^ (j : ℕ) < 2 ^ (i : ℕ) :=
    sum_two_pow_lt_of_lt fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hhi_dvd : 2 * 2 ^ (i : ℕ) ∣ ∑ j ∈ Shi, 2 ^ (j : ℕ) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hij : (i : ℕ) + 1 ≤ j := (Finset.mem_filter.mp hj).2
    rw [← Nat.pow_succ']
    exact Nat.pow_dvd_pow 2 hij
  obtain ⟨q, hq⟩ := hhi_dvd
  have hpart : S = Slo ∪ ((if i ∈ S then {i} else ∅) ∪ Shi) := by
    ext j
    dsimp only [Slo, Shi]
    simp only [Finset.mem_union, Finset.mem_filter]
    split_ifs with hi
    · simp only [Finset.mem_singleton]
      constructor
      · intro hj
        rcases lt_trichotomy (j : ℕ) (i : ℕ) with hlt | heq | hgt
        · exact Or.inl ⟨hj, hlt⟩
        · exact Or.inr (Or.inl (Fin.ext heq))
        · exact Or.inr (Or.inr ⟨hj, hgt⟩)
      · rintro (⟨hj, _⟩ | rfl | ⟨hj, _⟩) <;> assumption
    · simp only [Finset.notMem_empty, false_or]
      constructor
      · intro hj
        have hne : (j : ℕ) ≠ i := fun heq ↦ hi (Fin.ext heq ▸ hj)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hj, hlt⟩
        · exact Or.inr ⟨hj, hgt⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> assumption
  have hd1 : Disjoint Slo ((if i ∈ S then {i} else ∅) ∪ Shi) := by
    rw [Finset.disjoint_left]
    intro j hj
    have hjlt : (j : ℕ) < i := (Finset.mem_filter.mp hj).2
    dsimp only [Shi]
    split_ifs <;> simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
      Finset.mem_filter, false_or]
    · rintro (rfl | ⟨_, hgt⟩) <;> omega
    · rintro ⟨_, hgt⟩; omega
  have hd2 : Disjoint (if i ∈ S then ({i} : Finset (Fin n)) else ∅) Shi := by
    rw [Finset.disjoint_left]
    intro j hj
    dsimp only [Shi]
    split_ifs at hj
    · simp only [Finset.mem_singleton] at hj
      subst hj
      simp
    · simp at hj
  have hsum : finsetBitmask S =
      ∑ j ∈ Slo, 2 ^ (j : ℕ) + (if i ∈ S then 2 ^ (i : ℕ) else 0) + 2 * 2 ^ (i : ℕ) * q := by
    rw [finsetBitmask_def]
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, ← hq, add_assoc]
    congr 1
    split_ifs <;> simp
  have hdiv : finsetBitmask S / 2 ^ (i : ℕ) =
      (if i ∈ S then 1 else 0) + 2 * q := by
    have hpos : 0 < 2 ^ (i : ℕ) := Nat.two_pow_pos (i : ℕ)
    have hrewrite : finsetBitmask S =
        ∑ j ∈ Slo, 2 ^ (j : ℕ) + 2 ^ (i : ℕ) * ((if i ∈ S then 1 else 0) + 2 * q) := by
      rw [hsum]
      split_ifs <;> ring
    rw [hrewrite, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow_lt, zero_add]
  rw [hdiv, add_comm, Nat.mul_add_mod_self_left]
  split_ifs with hi <;> simp [hi]

/-- Inserting a fresh element `a ∉ S` adds `2 ^ (a : ℕ)` to `finsetBitmask S`. -/
lemma finsetBitmask_insert_of_notMem {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S) :
    finsetBitmask (insert a S) = finsetBitmask S + 2 ^ (a : ℕ) := by
  rw [finsetBitmask_def, Finset.sum_insert ha, add_comm, ← finsetBitmask_def]

/-- Subtracting a subset `B ⊆ A` subtracts `finsetBitmask B` from `finsetBitmask A`. -/
lemma finsetBitmask_sdiff_of_subset {n : ℕ} {A B : Finset (Fin n)} (hBA : B ⊆ A) :
    finsetBitmask (A \ B) = finsetBitmask A - finsetBitmask B := by
  have hsum := Finset.sum_sdiff hBA (f := fun i : Fin n ↦ 2 ^ (i : ℕ))
  rw [← finsetBitmask_def, ← finsetBitmask_def, ← finsetBitmask_def] at hsum
  omega

/-- Two subsets of `Fin n` have equal bitmasks if and only if they are equal. -/
lemma finsetBitmask_eq_finsetBitmask_iff {n : ℕ} {S T : Finset (Fin n)} :
    finsetBitmask S = finsetBitmask T ↔ S = T := by
  refine ⟨fun h ↦ Finset.ext fun i ↦ ?_, congrArg finsetBitmask⟩
  rw [mem_iff_finsetBitmask_bit S i, mem_iff_finsetBitmask_bit T i, h]

/-- Decidable check of condition `(K1)` on a bitmask `a` in `n` bits. -/
def checkK1Mask (n s t a : ℕ) : Bool :=
  (List.range n).any fun v ↦
    let b := 2 ^ v
    (a / b) % 2 == 0 && !appendixMaskMem s t (a + b)

/-- Recursive helper checking `(K2)` over candidate bit indices `bits` with remaining size `rem`
and accumulated subset bitmask `rMask`. -/
def checkK2MaskGo (s t x : ℕ) : List ℕ → ℕ → ℕ → Bool
  | _, 0, rMask => appendixMaskMem s t rMask && appendixMaskMem s t (x - rMask)
  | [], _ + 1, _ => false
  | v :: vs, rem' + 1, rMask =>
    checkK2MaskGo s t x vs rem' (rMask + 2 ^ v) || checkK2MaskGo s t x vs (rem' + 1) rMask

/-- Decidable check of condition `(K2)` on a bitmask `x` in `n` bits for `h`-subsets. -/
def checkK2Mask (n h s t x : ℕ) : Bool :=
  let xBits := (List.range n).filter fun v ↦ (x / 2 ^ v) % 2 == 1
  checkK2MaskGo s t x xBits h 0

/-- Recursive helper checking `(K3)` over complement bit indices `bits` with remaining size `rem`
and accumulated subset bitmask `uMask`. -/
def checkK3MaskGo (n s t y : ℕ) : List ℕ → ℕ → ℕ → Bool
  | _, 0, uMask =>
    let yBits := (List.range n).filter fun v ↦ (y / 2 ^ v) % 2 == 1
    yBits.all fun v ↦ appendixMaskMem s t (uMask + 2 ^ v)
  | [], _ + 1, _ => false
  | v :: vs, rem' + 1, uMask =>
    checkK3MaskGo n s t y vs rem' (uMask + 2 ^ v) || checkK3MaskGo n s t y vs (rem' + 1) uMask

/-- Decidable check of condition `(K3)` on a bitmask `y` in `n` bits for `h`-subsets. -/
def checkK3Mask (n h s t y : ℕ) : Bool :=
  let cBits := (List.range n).filter fun v ↦ (y / 2 ^ v) % 2 == 0
  checkK3MaskGo n s t y cBits (h - 1) 0

/-- Soundness of `checkK1Mask` on `finsetBitmask A` for `(K1)` membership in `appendixFamily`. -/
theorem checkK1Mask_sound {h s t : ℕ} {A : Finset (Fin (3 * h - 1))}
    (hchk : checkK1Mask (3 * h - 1) s t (finsetBitmask A) = true) :
    ∃ v ∈ Finset.univ \ A, insert v A ∉ appendixFamily h s t := by
  simp only [checkK1Mask, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hchk
  obtain ⟨v, hvn, hnotmem, hnotK⟩ := hchk
  let vf : Fin (3 * h - 1) := ⟨v, hvn⟩
  have hvfnotA : vf ∉ A := by
    rw [mem_iff_finsetBitmask_bit]
    simp [vf, hnotmem]
  refine ⟨vf, Finset.mem_sdiff.mpr ⟨Finset.mem_univ vf, hvfnotA⟩, ?_⟩
  rw [mem_appendixFamily_iff, finsetBitmask_insert_of_notMem hvfnotA]
  rintro ⟨-, hmem⟩
  simp [vf, hnotK] at hmem

private lemma checkK2Mask_go_sound {n h s t : ℕ}
    {X : Finset (Fin n)} :
    ∀ (bits : List ℕ) (rem : ℕ) (R₀ : Finset (Fin n)),
      bits.Nodup →
      (∀ v ∈ bits, ∃ hvn : v < n, ⟨v, hvn⟩ ∈ X ∧ ⟨v, hvn⟩ ∉ R₀) →
      R₀ ⊆ X →
      R₀.card + rem = h →
      checkK2MaskGo s t (finsetBitmask X) bits rem (finsetBitmask R₀) = true →
      ∃ R ∈ X.powersetCard h,
        appendixMaskMem s t (finsetBitmask R) = true ∧
          appendixMaskMem s t (finsetBitmask (X \ R)) = true := by
  intro bits rem
  induction bits generalizing rem with
  | nil =>
    intro R₀ _ _ hR₀X hcard hgo
    cases rem with
    | zero =>
      simp only [checkK2MaskGo, Bool.and_eq_true] at hgo
      refine ⟨R₀, Finset.mem_powersetCard.mpr ⟨hR₀X, by omega⟩, hgo.1, ?_⟩
      rw [finsetBitmask_sdiff_of_subset hR₀X]
      exact hgo.2
    | succ rem' => simp [checkK2MaskGo] at hgo
  | cons v vs ih =>
    intro R₀ hnd hbits hR₀X hcard hgo
    cases rem with
    | zero =>
      simp only [checkK2MaskGo, Bool.and_eq_true] at hgo
      refine ⟨R₀, Finset.mem_powersetCard.mpr ⟨hR₀X, by omega⟩, hgo.1, ?_⟩
      rw [finsetBitmask_sdiff_of_subset hR₀X]
      exact hgo.2
    | succ rem' =>
      simp only [checkK2MaskGo, Bool.or_eq_true] at hgo
      have hnd_cons := List.nodup_cons.mp hnd
      have hv := hbits v (List.mem_cons_self)
      obtain ⟨hvn, hvX, hvR₀⟩ := hv
      let vf : Fin n := ⟨v, hvn⟩
      rcases hgo with htake | hskip
      · rw [← finsetBitmask_insert_of_notMem hvR₀] at htake
        refine ih rem' (insert vf R₀) hnd_cons.2 (fun u hu ↦ ?_)
          (Finset.insert_subset_iff.mpr ⟨hvX, hR₀X⟩)
          (by rw [Finset.card_insert_of_notMem hvR₀]; omega) htake
        obtain ⟨hun, huX, huR₀⟩ := hbits u (List.mem_cons_of_mem v hu)
        exact ⟨hun, huX, fun hmem ↦ by
          rcases Finset.mem_insert.mp hmem with heq | huR
          · exact hnd_cons.1 (Fin.mk.inj heq ▸ hu)
          · exact huR₀ huR⟩
      · refine ih (rem' + 1) R₀ hnd_cons.2 (fun u hu ↦ hbits u (List.mem_cons_of_mem v hu))
          hR₀X hcard hskip

private lemma checkK2Mask_sound {h s t : ℕ} {X : Finset (Fin (3 * h - 1))}
    (hX : X.card = 2 * h) (hchk : checkK2Mask (3 * h - 1) h s t (finsetBitmask X) = true) :
    ∃ R ∈ X.powersetCard h, R ∈ appendixFamily h s t ∧ X \ R ∈ appendixFamily h s t := by
  have hbits := checkK2Mask_go_sound (n := 3 * h - 1) (h := h) (s := s) (t := t) (X := X)
    ((List.range (3 * h - 1)).filter fun v ↦ (finsetBitmask X / 2 ^ v) % 2 == 1) h ∅
    ((List.nodup_range).filter _)
    (fun v hv ↦ by
      have hv' := List.mem_filter.mp hv
      have hvn : v < 3 * h - 1 := List.mem_range.mp hv'.1
      have hbit : (finsetBitmask X / 2 ^ v) % 2 = 1 := by simpa using hv'.2
      exact ⟨hvn, (mem_iff_finsetBitmask_bit X ⟨v, hvn⟩).mpr hbit, Finset.notMem_empty _⟩)
    (Finset.empty_subset X) (by simp)
  rw [show finsetBitmask (∅ : Finset (Fin (3 * h - 1))) = 0 by simp [finsetBitmask_def]] at hbits
  obtain ⟨R, hRmem, hRK, hSK⟩ := hbits hchk
  obtain ⟨hRX, hRcard⟩ := Finset.mem_powersetCard.mp hRmem
  refine ⟨R, hRmem, mem_appendixFamily_iff.mpr ⟨hRcard, hRK⟩, mem_appendixFamily_iff.mpr ⟨?_, hSK⟩⟩
  rw [Finset.card_sdiff_of_subset hRX, hX, hRcard]; omega

private lemma checkK3Mask_go_sound {n h s t : ℕ} {Y : Finset (Fin n)} :
    ∀ (bits : List ℕ) (rem : ℕ) (U₀ : Finset (Fin n)),
      bits.Nodup →
      (∀ v ∈ bits, ∃ hvn : v < n, ⟨v, hvn⟩ ∉ Y ∧ ⟨v, hvn⟩ ∉ U₀) →
      U₀ ⊆ Finset.univ \ Y →
      U₀.card + rem = h - 1 →
      checkK3MaskGo n s t (finsetBitmask Y) bits rem (finsetBitmask U₀) = true →
      ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1),
        ∀ y ∈ Y, appendixMaskMem s t (finsetBitmask U + 2 ^ (y : ℕ)) = true := by
  intro bits rem
  induction bits generalizing rem with
  | nil =>
    intro U₀ _ _ hU₀ hcard hgo
    cases rem with
    | zero =>
      simp only [checkK3MaskGo, List.all_eq_true, List.mem_filter, List.mem_range,
        beq_iff_eq] at hgo
      refine ⟨U₀, Finset.mem_powersetCard.mpr ⟨hU₀, by omega⟩, fun y hy ↦ ?_⟩
      exact hgo (y : ℕ) ⟨y.2, (mem_iff_finsetBitmask_bit Y y).mp hy⟩
    | succ rem' => simp [checkK3MaskGo] at hgo
  | cons v vs ih =>
    intro U₀ hnd hbits hU₀ hcard hgo
    cases rem with
    | zero =>
      simp only [checkK3MaskGo, List.all_eq_true, List.mem_filter, List.mem_range,
        beq_iff_eq] at hgo
      refine ⟨U₀, Finset.mem_powersetCard.mpr ⟨hU₀, by omega⟩, fun y hy ↦ ?_⟩
      exact hgo (y : ℕ) ⟨y.2, (mem_iff_finsetBitmask_bit Y y).mp hy⟩
    | succ rem' =>
      simp only [checkK3MaskGo, Bool.or_eq_true] at hgo
      obtain ⟨hvn, hvnotY, hvnotU₀⟩ := hbits v List.mem_cons_self
      have hnd_cons := List.nodup_cons.mp hnd
      let vf : Fin n := ⟨v, hvn⟩
      rcases hgo with htake | hskip
      · rw [← finsetBitmask_insert_of_notMem hvnotU₀] at htake
        refine ih rem' (insert vf U₀) hnd_cons.2 (fun u hu ↦ ?_)
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ vf, hvnotY⟩, hU₀⟩)
          (by rw [Finset.card_insert_of_notMem hvnotU₀]; omega) htake
        obtain ⟨hun, hunotY, huU₀⟩ := hbits u (List.mem_cons_of_mem v hu)
        exact ⟨hun, hunotY, fun hmem ↦ by
          rcases Finset.mem_insert.mp hmem with heq | huU
          · exact hnd_cons.1 (Fin.mk.inj heq ▸ hu)
          · exact huU₀ huU⟩
      · refine ih (rem' + 1) U₀ hnd_cons.2 (fun u hu ↦ hbits u (List.mem_cons_of_mem v hu))
          hU₀ hcard hskip

private lemma checkK3Mask_sound {h s t : ℕ} (hh : 1 ≤ h) {Y : Finset (Fin (3 * h - 1))}
    (hchk : checkK3Mask (3 * h - 1) h s t (finsetBitmask Y) = true) :
    ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1),
      ∀ y ∈ Y, insert y U ∈ appendixFamily h s t := by
  have hbits := checkK3Mask_go_sound (n := 3 * h - 1) (h := h) (s := s) (t := t) (Y := Y)
    ((List.range (3 * h - 1)).filter fun v ↦ (finsetBitmask Y / 2 ^ v) % 2 == 0) (h - 1) ∅
    ((List.nodup_range).filter _)
    (fun v hv ↦ by
      have hv' := List.mem_filter.mp hv
      have hvn : v < 3 * h - 1 := List.mem_range.mp hv'.1
      have hbit : (finsetBitmask Y / 2 ^ v) % 2 = 0 := by simpa using hv'.2
      refine ⟨hvn, ?_, Finset.notMem_empty _⟩
      rw [mem_iff_finsetBitmask_bit]
      simp [hbit])
    (Finset.empty_subset _) (by simp)
  rw [show finsetBitmask (∅ : Finset (Fin (3 * h - 1))) = 0 by simp [finsetBitmask_def]] at hbits
  obtain ⟨U, hUmem, hUok⟩ := hbits hchk
  obtain ⟨hUY, hUcard⟩ := Finset.mem_powersetCard.mp hUmem
  refine ⟨U, hUmem, fun y hy ↦ ?_⟩
  have hynotU : y ∉ U := fun hyU ↦ (Finset.mem_sdiff.mp (hUY hyU)).2 hy
  rw [mem_appendixFamily_iff, Finset.card_insert_of_notMem hynotU, hUcard,
    finsetBitmask_insert_of_notMem hynotU]
  exact ⟨by omega, hUok y hy⟩

/-- Recursive helper enumerating all bitmasks of Hamming weight `k` on the lowest `n` bits. -/
def allMasksOfCardGo : ℕ → ℕ → List ℕ
  | 0, 0 => [0]
  | 0, _ + 1 => []
  | _ + 1, 0 => [0]
  | m + 1, j + 1 =>
    (allMasksOfCardGo m (j + 1)) ++ (allMasksOfCardGo m j).map (· + 2 ^ m)

/-- List of all `k`-bitmasks in `n` bits (`0 ≤ m < 2 ^ n`). -/
def allMasksOfCard (n k : ℕ) : List ℕ :=
  allMasksOfCardGo n k

/-- Definitional unfolding of `allMasksOfCard`. -/
lemma allMasksOfCard_def (n k : ℕ) : allMasksOfCard n k = allMasksOfCardGo n k := rfl

private lemma mem_allMasksOfCard_go {m j : ℕ} :
    ∀ {S : Finset (Fin m)}, S.card = j → finsetBitmask S ∈ allMasksOfCardGo m j := by
  induction m generalizing j with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ x.elim0
    subst hSe
    rw [Finset.card_empty] at hS
    subst hS
    simp [allMasksOfCardGo, finsetBitmask_def]
  | succ m ih =>
    intro S hS
    cases j with
    | zero =>
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      subst hSe
      simp [allMasksOfCardGo, finsetBitmask_def]
    | succ j =>
      simp only [allMasksOfCardGo, List.mem_append, List.mem_map]
      let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      by_cases htop : top ∈ S
      · right
        let f : {x : Fin (m + 1) // x ∈ S.erase top} → Fin m := fun x ↦
          ⟨(x.1 : ℕ), by
            have hne : x.1 ≠ top := Finset.ne_of_mem_erase x.2
            have hlt : (x.1 : ℕ) < m + 1 := x.1.2
            have hne' : (x.1 : ℕ) ≠ m := fun h ↦ hne (Fin.ext h)
            omega⟩
        have hfinj : Function.Injective f := fun a b hab ↦
          Subtype.ext (Fin.ext (Fin.mk.inj hab))
        let S' : Finset (Fin m) := (S.erase top).attach.image f
        have hS'card : S'.card = j := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach,
            Finset.card_erase_of_mem htop, hS]
          rfl
        refine ⟨finsetBitmask S', ih hS'card, ?_⟩
        have hmaskS' : finsetBitmask S' = ∑ x ∈ S.erase top, 2 ^ (x : ℕ) := by
          rw [finsetBitmask_def, Finset.sum_image (fun a _ b _ hab ↦ hfinj hab)]
          exact Finset.sum_attach (S.erase top) (fun x : Fin (m + 1) ↦ 2 ^ (x : ℕ))
        have hSsum : finsetBitmask S = finsetBitmask S' + 2 ^ m := by
          rw [hmaskS', finsetBitmask_def,
            ← Finset.add_sum_erase S (fun x : Fin (m + 1) ↦ 2 ^ (x : ℕ)) htop]
          simp [top, add_comm]
        exact hSsum.symm
      · left
        let f : {x : Fin (m + 1) // x ∈ S} → Fin m := fun x ↦
          ⟨(x.1 : ℕ), by
            have hne : x.1 ≠ top := fun h ↦ htop (h ▸ x.2)
            have hne' : (x.1 : ℕ) ≠ m := fun h ↦ hne (Fin.ext h)
            omega⟩
        have hfinj : Function.Injective f := fun a b hab ↦
          Subtype.ext (Fin.ext (Fin.mk.inj hab))
        let S' : Finset (Fin m) := S.attach.image f
        have hS'card : S'.card = j + 1 := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach, hS]
        have hmaskS' : finsetBitmask S' = finsetBitmask S := by
          rw [finsetBitmask_def, finsetBitmask_def,
            Finset.sum_image (fun a _ b _ hab ↦ hfinj hab)]
          exact Finset.sum_attach S (fun x : Fin (m + 1) ↦ 2 ^ (x : ℕ))
        rw [← hmaskS']
        exact ih hS'card

/-- Reflection criterion for `(K1)` via `allMasksOfCard` and `checkK1Mask`. -/
lemma propertyK1_of_allMasksOfCard {h s t : ℕ}
    (hall : (allMasksOfCard (3 * h - 1) (h - 1)).all (checkK1Mask (3 * h - 1) s t) = true) :
    PropertyK1 h (appendixFamily h s t) := by
  intro A hA
  have hmem : finsetBitmask A ∈ allMasksOfCard (3 * h - 1) (h - 1) :=
    mem_allMasksOfCard_go (Finset.mem_powersetCard.mp hA).2
  exact checkK1Mask_sound (List.all_eq_true.mp hall _ hmem)

/-- Reflection criterion for `(K2)` via `allMasksOfCard` and `checkK2Mask`. -/
lemma propertyK2_of_allMasksOfCard {h s t : ℕ}
    (hall : (allMasksOfCard (3 * h - 1) (2 * h)).all (checkK2Mask (3 * h - 1) h s t) = true) :
    PropertyK2 h (appendixFamily h s t) := by
  intro X hX
  have hXcard : X.card = 2 * h := (Finset.mem_powersetCard.mp hX).2
  have hmem : finsetBitmask X ∈ allMasksOfCard (3 * h - 1) (2 * h) :=
    mem_allMasksOfCard_go hXcard
  exact checkK2Mask_sound hXcard (List.all_eq_true.mp hall _ hmem)

/-- Reflection criterion for `(K3)` via `allMasksOfCard` and `checkK3Mask`. -/
lemma propertyK3_of_allMasksOfCard {h s t : ℕ} (hh : 1 ≤ h)
    (hall : (allMasksOfCard (3 * h - 1) h).all (checkK3Mask (3 * h - 1) h s t) = true) :
    PropertyK3 h (appendixFamily h s t) := by
  intro Y hY
  have hmem : finsetBitmask Y ∈ allMasksOfCard (3 * h - 1) h :=
    mem_allMasksOfCard_go (Finset.mem_powersetCard.mp hY).2
  exact checkK3Mask_sound hh (List.all_eq_true.mp hall _ hmem)

end BitmaskReflection

section CaseH3

universe u

private theorem propertyK1_h3 : PropertyK1 3 (appendixFamily 3 443 625000) :=
  propertyK1_of_allMasksOfCard (by decide)

private theorem propertyK2_h3 : PropertyK2 3 (appendixFamily 3 443 625000) :=
  propertyK2_of_allMasksOfCard (by decide)

private theorem propertyK3_h3 : PropertyK3 3 (appendixFamily 3 443 625000) :=
  propertyK3_of_allMasksOfCard (by decide) (by decide)

/-- There exists a finite `5`-uniform hypergraph which has no polychromatic `3`-coloring, while
every `3`-heavy restricted subhypergraph is polychromatic `2`-colorable. -/
theorem exists_five_uniform_no_polychromatic_three_coloring :
    ∃ (V : Type u) (H : Hypergraph V),
      V(H).Finite ∧
      H.IsUniform 5 ∧
      ¬ IsPolychromaticColorable H 3 ∧
      ∀ H' : Hypergraph V,
        IsRestrictedSubhypergraph H' H → IsHeavy H' 3 → IsPolychromaticColorable H' 2 := by
  have hcard : Fintype.card (ULift.{u} (Fin 8)) = 3 * 3 - 1 := by simp
  obtain ⟨K, -, hk1, hk2, hk3⟩ := exists_K_of_fin hcard
    ⟨appendixFamily 3 443 625000, appendixFamily_subset_powersetCard 3 443 625000,
      propertyK1_h3, propertyK2_h3, propertyK3_h3⟩
  refine ⟨ULift.{u} (Fin 8), complementHypergraph 3 K, Set.toFinite _, ?_⟩
  simpa using complementHypergraph_properties_of_K123
    (V := ULift.{u} (Fin 8)) (h := 3) (K := K) (by decide) hcard hk1 hk2 hk3

end CaseH3

end Papers.arxiv_2604_24412

end
