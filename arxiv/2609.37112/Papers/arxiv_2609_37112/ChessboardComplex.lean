module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Huo, Guangjun Zhu, Jiaxin Li, "The
   $\mathrm{v}$-number of powers of ideals associated with chessboard complexes",
   arXiv:2609.37112 (v1), https://arxiv.org/abs/2609.37112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.VNumber
public import PaperLib.RingTheory.StanleyReisner.FacetIdeal

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators

/-!
# Chessboard Complexes, Ideals, and Hall Minimal Vertex Covers

This module develops the combinatorial and ideal-theoretic foundations for chessboard complexes
$\Delta_{m,n}$ on `Fin m × Fin n` under standard Lean axioms.

## Main declarations

- `chessboardComplex`, `rookGraph`, `rookEmbedding`, `isFacet_chessboardComplex_iff`,
  `isFacet_coe_chessboardComplex_iff`, `empty_notMem_facets_chessboardComplex`:
  the chessboard complex on `Fin m × Fin n`, rook embeddings `Fin m ↪ Fin n`, and facet
  classification when `m ≤ n`.
- `chessboardSRIdeal`, `isMinimalNonFace_chessboardComplex_iff`, `chessboardSRIdeal_eq_span_pairs`,
  `chessboardSRIdeal_eq_sup_span`, `chessboardSRIdeal_one_one_eq_bot`, `chessboardSRIdeal_ne_bot`,
  `alphaDeg_chessboardSRIdeal_pow`, `mem_associatedPrimes_chessboardSRIdeal_iff`,
  `coordVarIdeal_rookGraph_compl_inj`, `coordVarDeg_rookGraph_compl`:
  the Stanley–Reisner ideal of `chessboardComplex m n`, its quadratic generators, initial degree
  of powers, associated prime decomposition, and coordinate degrees.
- `chessboardFacetIdeal`, `squarefreeMonomial_rookGraph`, `chessboardFacetIdeal_eq_span`,
  `chessboardFacetIdeal_ne_bot`, `chessboardFacetIdeal_one_eq_idealOfVars`,
  `alphaDeg_chessboardFacetIdeal_pow`, `isVertexCover_product_chessboardComplex`,
  `product_nonempty_of_card_add_eq`, `coordVarIdeal_product_inj`,
  `isMinimalVertexCover_chessboardComplex_iff`, `mem_associatedPrimes_chessboardFacetIdeal_iff`,
  `coordVarDeg_product`:
  the facet ideal of `chessboardComplex m n`, initial degree of powers, Hall minimal vertex cover
  characterization as Cartesian rectangles `U ×ˢ V` with `U.card + V.card = n + 1`, associated
  primes, and coordinate degrees.
- `chessboardComplex_three_three_facetIdeal`, `chessboardComplex_three_three_srIdeal`:
  explicit generator lists for `Δ_{3,3}`.

## Source correspondence

Formalizes Section 2 and the
primary decompositions in Section 3 and Section 4 of `arXiv:2609.37112v1`
(`vnumberchessboard.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37112

open MvPolynomial

private lemma X_mem_coordVarIdeal_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {T : Set V} {v : V} :
    X v ∈ coordVarIdeal R T ↔ v ∈ T := by
  rw [← mem_coordVarSet_iff, coordVarSet_coordVarIdeal]

private lemma coordVarIdeal_inj {V R : Type*} [CommSemiring R] [Nontrivial R] {S T : Set V} :
    coordVarIdeal R S = coordVarIdeal R T ↔ S = T :=
  ⟨fun h ↦ by simpa using congr_arg coordVarSet h, fun h ↦ h ▸ rfl⟩

/-! ### 1. Chessboard complex and rook embeddings -/

section ChessboardComplex

/-- The chessboard complex on `Fin m × Fin n`, whose faces are non-attacking rook placements
(subsets `F` on which both `Prod.fst` and `Prod.snd` are injective). -/
def chessboardComplex (m n : ℕ) : LowerSet (Set (Fin m × Fin n)) :=
  ⟨{F : Set (Fin m × Fin n) | Set.InjOn Prod.fst F ∧ Set.InjOn Prod.snd F},
    fun _ _ hTF hF ↦ ⟨hF.1.mono hTF, hF.2.mono hTF⟩⟩

/-- Definitional expansion of `chessboardComplex`. -/
lemma chessboardComplex_def (m n : ℕ) :
    chessboardComplex m n =
      ⟨{F : Set (Fin m × Fin n) | Set.InjOn Prod.fst F ∧ Set.InjOn Prod.snd F},
        fun _ _ hTF hF ↦ ⟨hF.1.mono hTF, hF.2.mono hTF⟩⟩ := rfl

/-- Membership criterion for `chessboardComplex m n`. -/
@[simp, grind =]
lemma mem_chessboardComplex_iff {m n : ℕ} {F : Set (Fin m × Fin n)} :
    F ∈ chessboardComplex m n ↔ Set.InjOn Prod.fst F ∧ Set.InjOn Prod.snd F := Iff.rfl

/-- Pairwise non-attacking characterization of membership in `chessboardComplex m n`. -/
theorem mem_chessboardComplex_iff_pairwise {m n : ℕ} {F : Set (Fin m × Fin n)} :
    F ∈ chessboardComplex m n ↔ F.Pairwise (fun x y ↦ x.1 ≠ y.1 ∧ x.2 ≠ y.2) := by
  rw [mem_chessboardComplex_iff]
  constructor
  · rintro ⟨hfst, hsnd⟩ x hx y hy hxy
    exact ⟨fun h ↦ hxy (hfst hx hy h), fun h ↦ hxy (hsnd hx hy h)⟩
  · intro hpair
    exact ⟨fun x hx y hy h ↦ by_contra fun hxy ↦ (hpair hx hy hxy).1 h,
      fun x hx y hy h ↦ by_contra fun hxy ↦ (hpair hx hy hxy).2 h⟩

/-- The empty placement belongs to `chessboardComplex m n`. -/
theorem empty_mem_chessboardComplex (m n : ℕ) :
    (∅ : Set (Fin m × Fin n)) ∈ chessboardComplex m n :=
  ⟨Set.injOn_empty _, Set.injOn_empty _⟩

/-- Every singleton placement belongs to `chessboardComplex m n`. -/
theorem singleton_mem_chessboardComplex {m n : ℕ} (x : Fin m × Fin n) :
    ({x} : Set (Fin m × Fin n)) ∈ chessboardComplex m n :=
  ⟨Set.injOn_singleton _ _, Set.injOn_singleton _ _⟩

/-- The rook graph `{(i, q i) | i : Fin m}` associated with an embedding `q : Fin m ↪ Fin n`. -/
def rookGraph {m n : ℕ} (q : Fin m ↪ Fin n) : Finset (Fin m × Fin n) :=
  Finset.univ.image fun i ↦ (i, q i)

/-- Definitional expansion of `rookGraph`. -/
lemma rookGraph_def {m n : ℕ} (q : Fin m ↪ Fin n) :
    rookGraph q = Finset.univ.image fun i ↦ (i, q i) := rfl

/-- Membership criterion for `rookGraph q`. -/
@[simp, grind =]
lemma mem_rookGraph_iff {m n : ℕ} {q : Fin m ↪ Fin n} {x : Fin m × Fin n} :
    x ∈ rookGraph q ↔ q x.1 = x.2 := by
  rw [rookGraph_def, Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨x.1, Finset.mem_univ _, Prod.ext rfl h⟩⟩
  rintro ⟨i, _, rfl⟩
  rfl

/-- Every `rookGraph q` has cardinality `m`. -/
@[simp]
theorem rookGraph_card {m n : ℕ} (q : Fin m ↪ Fin n) : (rookGraph q).card = m := by
  rw [rookGraph_def, Finset.card_image_of_injective _ fun i₁ i₂ h ↦ (Prod.ext_iff.mp h).1,
    Finset.card_univ, Fintype.card_fin]

/-- Every rook graph defines a face of `chessboardComplex m n`. -/
theorem rookGraph_mem_chessboardComplex {m n : ℕ} (q : Fin m ↪ Fin n) :
    (rookGraph q : Set (Fin m × Fin n)) ∈ chessboardComplex m n := by
  rw [mem_chessboardComplex_iff]
  refine ⟨fun x hx y hy hfst ↦ ?_, fun x hx y hy hsnd ↦ ?_⟩
  · have hx' : q x.1 = x.2 := mem_rookGraph_iff.mp (Finset.mem_coe.mp hx)
    have hy' : q y.1 = y.2 := mem_rookGraph_iff.mp (Finset.mem_coe.mp hy)
    exact Prod.ext hfst (hx'.symm.trans ((congrArg q hfst).trans hy'))
  · have hx' : q x.1 = x.2 := mem_rookGraph_iff.mp (Finset.mem_coe.mp hx)
    have hy' : q y.1 = y.2 := mem_rookGraph_iff.mp (Finset.mem_coe.mp hy)
    have hfst : x.1 = y.1 := q.injective (hx'.trans (hsnd.trans hy'.symm))
    exact Prod.ext hfst hsnd

/-- `rookGraph` is injective on `Fin m ↪ Fin n`. -/
theorem rookGraph_inj {m n : ℕ} {q₁ q₂ : Fin m ↪ Fin n} :
    rookGraph q₁ = rookGraph q₂ ↔ q₁ = q₂ := by
  refine ⟨fun h ↦ DFunLike.ext _ _ fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hi : (i, q₁ i) ∈ rookGraph q₂ := h ▸ mem_rookGraph_iff.mpr rfl
  exact (mem_rookGraph_iff.mp hi).symm

/-- Set-level range description of `rookGraph q`. -/
theorem coe_rookGraph_eq_range {m n : ℕ} (q : Fin m ↪ Fin n) :
    (rookGraph q : Set (Fin m × Fin n)) = Set.range fun i ↦ (i, q i) := by
  ext x
  simp only [Finset.mem_coe, mem_rookGraph_iff, Set.mem_range]
  exact ⟨fun h ↦ ⟨x.1, Prod.ext rfl h⟩, fun ⟨i, hi⟩ ↦ hi ▸ rfl⟩

/-- Canonical rook embedding `Fin m ↪ Fin n` when `m ≤ n`. -/
def rookEmbedding {m n : ℕ} (hmn : m ≤ n) : Fin m ↪ Fin n :=
  Fin.castLEEmb hmn

/-- Definitional expansion of `rookEmbedding`. -/
lemma rookEmbedding_def {m n : ℕ} (hmn : m ≤ n) :
    rookEmbedding hmn = Fin.castLEEmb hmn := rfl

/-- Evaluation of `rookEmbedding`. -/
@[simp]
lemma rookEmbedding_apply {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    rookEmbedding hmn i = Fin.castLE hmn i := rfl

private noncomputable def embedOfCardLe {α β : Type*}
    (A : Finset α) (B : Finset β) (hAB : A.card ≤ B.card) : A ↪ B :=
  ((Fintype.equivFin A).toEmbedding.trans
    (Fin.castLEEmb (by simpa [Fintype.card_coe] using hAB))).trans
    (Fintype.equivFin B).symm.toEmbedding

/-- For `m ≤ n`, the facets of `chessboardComplex m n` are precisely the rook graphs of
embeddings `q : Fin m ↪ Fin n`. -/
theorem isFacet_chessboardComplex_iff {m n : ℕ} (hmn : m ≤ n) {F : Set (Fin m × Fin n)} :
    (chessboardComplex m n).IsFacet F ↔
      ∃ q : Fin m ↪ Fin n, F = (rookGraph q : Set (Fin m × Fin n)) := by
  classical
  rw [LowerSet.isFacet_iff]
  constructor
  · rintro ⟨hF, hmax⟩
    have hF' := mem_chessboardComplex_iff.mp hF
    let σ : Finset (Fin m × Fin n) := F.toFinite.toFinset
    have hσ_coe : (σ : Set (Fin m × Fin n)) = F := F.toFinite.coe_toFinset
    let R₀ : Finset (Fin m) := σ.image Prod.fst
    let C₀ : Finset (Fin n) := σ.image Prod.snd
    have hR₀_card : R₀.card = σ.card :=
      Finset.card_image_of_injOn (fun x hx y hy h ↦ hF'.1 (hσ_coe ▸ hx) (hσ_coe ▸ hy) h)
    have hC₀_card : C₀.card = σ.card :=
      Finset.card_image_of_injOn (fun x hx y hy h ↦ hF'.2 (hσ_coe ▸ hx) (hσ_coe ▸ hy) h)
    let R₁ : Finset (Fin m) := Finset.univ \ R₀
    let C₁ : Finset (Fin n) := Finset.univ \ C₀
    have hR₁_card : R₁.card = m - σ.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hR₀_card]
    have hC₁_card : C₁.card = n - σ.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hC₀_card]
    let e : R₁ ↪ C₁ := embedOfCardLe R₁ C₁ (by rw [hR₁_card, hC₁_card]; omega)
    let qFun : Fin m → Fin n := fun i ↦
      if hi : i ∈ R₀ then (Classical.choose (Finset.mem_image.mp hi)).2
      else (e ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
    have hq_mem_C₀ {i : Fin m} (hi : i ∈ R₀) : qFun i ∈ C₀ := by
      dsimp only [qFun]
      rw [dite_eq_left hi]
      have hspec := Classical.choose_spec (Finset.mem_image.mp hi)
      exact Finset.mem_image.mpr ⟨_, hspec.1, rfl⟩
    have hq_notMem_C₀ {i : Fin m} (hi : i ∉ R₀) : qFun i ∉ C₀ := by
      dsimp only [qFun]
      rw [dite_eq_right hi]
      have hmem := (e ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2
      exact (Finset.mem_sdiff.mp hmem).2
    have hq_inj : Function.Injective qFun := by
      intro i₁ i₂ heq
      by_cases hi₁ : i₁ ∈ R₀ <;> by_cases hi₂ : i₂ ∈ R₀
      · have h1 := Classical.choose_spec (Finset.mem_image.mp hi₁)
        have h2 := Classical.choose_spec (Finset.mem_image.mp hi₂)
        have heq_snd : (Classical.choose (Finset.mem_image.mp hi₁)).2 =
            (Classical.choose (Finset.mem_image.mp hi₂)).2 := by
          simpa [qFun, hi₁, hi₂] using heq
        have hpair_eq := hF'.2 (hσ_coe ▸ Finset.mem_coe.mpr h1.1)
          (hσ_coe ▸ Finset.mem_coe.mpr h2.1) heq_snd
        exact h1.2.symm.trans ((congrArg Prod.fst hpair_eq).trans h2.2)
      · exact False.elim (hq_notMem_C₀ hi₂ (heq ▸ hq_mem_C₀ hi₁))
      · exact False.elim (hq_notMem_C₀ hi₁ (heq.symm ▸ hq_mem_C₀ hi₂))
      · have hsub_eq : e ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩ =
            e ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, hi₂⟩⟩ :=
          Subtype.ext (by simpa [qFun, hi₁, hi₂] using heq)
        exact congrArg Subtype.val (e.injective hsub_eq)
    let q : Fin m ↪ Fin n := ⟨qFun, hq_inj⟩
    have hF_sub : F ⊆ (rookGraph q : Set (Fin m × Fin n)) := by
      intro x hxF
      have hxσ : x ∈ σ := by rw [← hσ_coe] at hxF; exact Finset.mem_coe.mp hxF
      have hi : x.1 ∈ R₀ := Finset.mem_image.mpr ⟨x, hxσ, rfl⟩
      have hspec := Classical.choose_spec (Finset.mem_image.mp hi)
      have hpair_eq := hF'.1 (hσ_coe ▸ Finset.mem_coe.mpr hspec.1) hxF hspec.2
      have hqx : q x.1 = x.2 := by
        change qFun x.1 = x.2
        dsimp only [qFun]
        rw [dite_eq_left hi]
        exact congrArg Prod.snd hpair_eq
      exact Finset.mem_coe.mpr (mem_rookGraph_iff.mpr hqx)
    exact ⟨q, Set.Subset.antisymm hF_sub (hmax (rookGraph_mem_chessboardComplex q) hF_sub)⟩
  · rintro ⟨q, rfl⟩
    refine ⟨rookGraph_mem_chessboardComplex q, fun T hT hsub x hxT ↦ ?_⟩
    have hfst_mem : (x.1, q x.1) ∈ T :=
      hsub (Finset.mem_coe.mpr (mem_rookGraph_iff.mpr rfl))
    have hxeq : x = (x.1, q x.1) := (mem_chessboardComplex_iff.mp hT).1 hxT hfst_mem rfl
    exact hxeq ▸ Finset.mem_coe.mpr (mem_rookGraph_iff.mpr rfl)

/-- Finite-set facet characterization of `chessboardComplex m n` for `m ≤ n`. -/
theorem isFacet_coe_chessboardComplex_iff {m n : ℕ} (hmn : m ≤ n) {σ : Finset (Fin m × Fin n)} :
    (chessboardComplex m n).IsFacet (σ : Set (Fin m × Fin n)) ↔
      ∃ q : Fin m ↪ Fin n, σ = rookGraph q := by
  rw [isFacet_chessboardComplex_iff hmn]
  exact exists_congr fun q ↦ Finset.coe_inj

/-- When `1 ≤ m` and `m ≤ n`, the empty set is not a facet of `chessboardComplex m n`. -/
theorem empty_notMem_facets_chessboardComplex {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∅ : Set (Fin m × Fin n)) ∉ (chessboardComplex m n).facets := by
  rw [LowerSet.mem_facets_iff, isFacet_chessboardComplex_iff hmn]
  rintro ⟨q, hemp⟩
  have hq : rookGraph q = ∅ := Finset.coe_eq_empty.mp hemp.symm
  have hcard := congrArg Finset.card hq
  rw [rookGraph_card, Finset.card_empty] at hcard
  omega

end ChessboardComplex

/-! ### 2. Stanley–Reisner ideal of the chessboard complex -/

section StanleyReisner

/-- The Stanley–Reisner ideal of `chessboardComplex m n` in `MvPolynomial (Fin m × Fin n) R`. -/
noncomputable def chessboardSRIdeal (R : Type*) [CommSemiring R] (m n : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n) R) :=
  stanleyReisnerIdeal R (chessboardComplex m n)

/-- Definitional expansion of `chessboardSRIdeal`. -/
lemma chessboardSRIdeal_def (R : Type*) [CommSemiring R] (m n : ℕ) :
    chessboardSRIdeal R m n = stanleyReisnerIdeal R (chessboardComplex m n) := rfl

/-- `chessboardSRIdeal R m n` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_chessboardSRIdeal (R : Type*) [CommSemiring R] (m n : ℕ) :
    IsSquarefreeMonomialIdeal (chessboardSRIdeal R m n) :=
  isSquarefreeMonomialIdeal_stanleyReisnerIdeal R (chessboardComplex m n)

/-- `chessboardSRIdeal R m n` is a monomial ideal. -/
theorem isMonomialIdeal_chessboardSRIdeal (R : Type*) [CommSemiring R] (m n : ℕ) :
    IsMonomialIdeal (chessboardSRIdeal R m n) :=
  isMonomialIdeal_stanleyReisnerIdeal R (chessboardComplex m n)

section HomogeneousSR

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `chessboardSRIdeal R m n` is homogeneous with respect to `homogeneousSubmodule`. -/
theorem isHomogeneous_chessboardSRIdeal (R : Type*) [CommSemiring R] (m n : ℕ) :
    (chessboardSRIdeal R m n).IsHomogeneous (homogeneousSubmodule (Fin m × Fin n) R) :=
  isHomogeneous_stanleyReisnerIdeal R (chessboardComplex m n)

end HomogeneousSR

/-- Over any reduced commutative ring `R`, `chessboardSRIdeal R m n` is radical. -/
theorem isRadical_chessboardSRIdeal (R : Type*) [CommRing R] [IsReduced R] (m n : ℕ) :
    (chessboardSRIdeal R m n).IsRadical :=
  (isSquarefreeMonomialIdeal_chessboardSRIdeal R m n).isRadical

/-- The minimal non-faces of `chessboardComplex m n` are precisely the pairs `{a, b}` of distinct
cells sharing a row or a column. -/
theorem isMinimalNonFace_chessboardComplex_iff {m n : ℕ} {S : Finset (Fin m × Fin n)} :
    (chessboardComplex m n).IsMinimalNonFace S ↔
      ∃ a b : Fin m × Fin n, a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) ∧ S = {a, b} := by
  classical
  rw [LowerSet.isMinimalNonFace_iff]
  constructor
  · rintro ⟨hSnot, hmin⟩
    rw [mem_chessboardComplex_iff, not_and_or] at hSnot
    have hex : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) := by
      rcases hSnot with hnot | hnot
      · simp only [Set.InjOn, Finset.mem_coe, not_forall] at hnot
        obtain ⟨a, ha, b, hb, h1, hne⟩ := hnot
        exact ⟨a, ha, b, hb, hne, Or.inl h1⟩
      · simp only [Set.InjOn, Finset.mem_coe, not_forall] at hnot
        obtain ⟨a, ha, b, hb, h2, hne⟩ := hnot
        exact ⟨a, ha, b, hb, hne, Or.inr h2⟩
    obtain ⟨a, ha, b, hb, hne, hrc⟩ := hex
    have hsub : ({a, b} : Finset (Fin m × Fin n)) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha
      · rw [Finset.mem_singleton.mp hx']; exact hb
    have hpair_not : (({a, b} : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ∉
        chessboardComplex m n := by
      rw [mem_chessboardComplex_iff]
      rintro ⟨hfst, hsnd⟩
      rcases hrc with h1 | h2
      · exact hne (hfst (by simp) (by simp) h1)
      · exact hne (hsnd (by simp) (by simp) h2)
    have hns : ¬ ({a, b} : Finset (Fin m × Fin n)) ⊂ S := fun hss ↦ hpair_not (hmin hss)
    have heq : S = {a, b} := by
      by_contra hne_set
      exact hns (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hc ↦ hne_set hc.symm⟩)
    exact ⟨a, b, hne, hrc, heq⟩
  · rintro ⟨a, b, hne, hrc, rfl⟩
    refine ⟨?_, fun T hT ↦ ?_⟩
    · rw [mem_chessboardComplex_iff]
      rintro ⟨hfst, hsnd⟩
      rcases hrc with h1 | h2
      · exact hne (hfst (by simp) (by simp) h1)
      · exact hne (hsnd (by simp) (by simp) h2)
    · have hsub : (T : Set (Fin m × Fin n)).Subsingleton := by
        intro x hx y hy
        by_contra hxy
        have hxab : x = a ∨ x = b := by
          simpa using hT.1 (Finset.mem_coe.mp hx)
        have hyab : y = a ∨ y = b := by
          simpa using hT.1 (Finset.mem_coe.mp hy)
        have haT : a ∈ T := by
          rcases hxab with hxa | hxb
          · exact hxa ▸ Finset.mem_coe.mp hx
          · rcases hyab with hya | hyb
            · exact hya ▸ Finset.mem_coe.mp hy
            · exact absurd (hxb.trans hyb.symm) hxy
        have hbT : b ∈ T := by
          rcases hxab with hxa | hxb
          · rcases hyab with hya | hyb
            · exact absurd (hxa.trans hya.symm) hxy
            · exact hyb ▸ Finset.mem_coe.mp hy
          · exact hxb ▸ Finset.mem_coe.mp hx
        have hpair_sub : ({a, b} : Finset (Fin m × Fin n)) ⊆ T := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact haT
          · rw [Finset.mem_singleton.mp hz']; exact hbT
        exact hT.2 hpair_sub
      exact ⟨hsub.injOn Prod.fst, hsub.injOn Prod.snd⟩

/-- If `a ≠ b` share a row or column, then `X a * X b ∈ chessboardSRIdeal R m n`. -/
theorem X_mul_X_mem_chessboardSRIdeal (R : Type*) [CommSemiring R] {m n : ℕ}
    {a b : Fin m × Fin n} (hne : a ≠ b) (hrc : a.1 = b.1 ∨ a.2 = b.2) :
    (X a : MvPolynomial (Fin m × Fin n) R) * X b ∈ chessboardSRIdeal R m n := by
  have hnot : (({a, b} : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ∉
      chessboardComplex m n := by
    rw [mem_chessboardComplex_iff]
    rintro ⟨hfst, hsnd⟩
    rcases hrc with h1 | h2
    · exact hne (hfst (by simp) (by simp) h1)
    · exact hne (hsnd (by simp) (by simp) h2)
  have hmem := squarefreeMonomial_mem_stanleyReisnerIdeal R hnot
  rwa [squarefreeMonomial_def, Finset.prod_pair hne] at hmem

/-- `chessboardSRIdeal R m n` is generated by quadratic monomials `X a * X b` for distinct
collinear cells `a, b`. -/
theorem chessboardSRIdeal_eq_span_pairs (R : Type*) [CommSemiring R] (m n : ℕ) :
    chessboardSRIdeal R m n =
      Ideal.span {(X a : MvPolynomial (Fin m × Fin n) R) * X b |
        (a : Fin m × Fin n) (b : Fin m × Fin n) (_ : a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2))} := by
  rw [chessboardSRIdeal_def, stanleyReisnerIdeal_eq_span_isMinimalNonFace]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, isMinimalNonFace_chessboardComplex_iff]
  constructor
  · rintro ⟨S, ⟨a, b, hne, hrc, rfl⟩, rfl⟩
    rw [squarefreeMonomial_def, Finset.prod_pair hne]
    exact ⟨a, b, ⟨hne, hrc⟩, rfl⟩
  · rintro ⟨a, b, ⟨hne, hrc⟩, rfl⟩
    refine ⟨{a, b}, ⟨a, b, hne, hrc, rfl⟩, ?_⟩
    rw [squarefreeMonomial_def, Finset.prod_pair hne]

/-- Decomposition of `chessboardSRIdeal R m n` as the supremum of row-conflict and column-conflict
quadratic monomial ideals. -/
theorem chessboardSRIdeal_eq_sup_span (R : Type*) [CommSemiring R] (m n : ℕ) :
    chessboardSRIdeal R m n =
      Ideal.span {(X (i, j) : MvPolynomial (Fin m × Fin n) R) * X (i, j') |
          (i : Fin m) (j : Fin n) (j' : Fin n) (_ : j < j')} ⊔
        Ideal.span {(X (i, j) : MvPolynomial (Fin m × Fin n) R) * X (i', j) |
          (i : Fin m) (i' : Fin m) (j : Fin n) (_ : i < i')} := by
  refine le_antisymm ?_ (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_))
  · rw [chessboardSRIdeal_eq_span_pairs, Ideal.span_le]
    rintro _ ⟨a, b, ⟨hne, hrc⟩, rfl⟩
    rcases hrc with h1 | h2
    · have h2ne : a.2 ≠ b.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      rcases lt_trichotomy a.2 b.2 with hlt | heq | hgt
      · refine Ideal.mem_sup_left (Ideal.subset_span ?_)
        exact ⟨a.1, a.2, b.2, hlt, by rw [show (a.1, a.2) = a from rfl, h1]⟩
      · exact absurd heq h2ne
      · refine Ideal.mem_sup_left (Ideal.subset_span ?_)
        exact ⟨b.1, b.2, a.2, hgt, by rw [show (b.1, b.2) = b from rfl, ← h1, mul_comm]⟩
    · have h1ne : a.1 ≠ b.1 := fun h1 ↦ hne (Prod.ext h1 h2)
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · refine Ideal.mem_sup_right (Ideal.subset_span ?_)
        exact ⟨a.1, b.1, a.2, hlt, by rw [show (a.1, a.2) = a from rfl, h2]⟩
      · exact absurd heq h1ne
      · refine Ideal.mem_sup_right (Ideal.subset_span ?_)
        exact ⟨b.1, a.1, b.2, hgt, by rw [show (b.1, b.2) = b from rfl, ← h2, mul_comm]⟩
  · rintro _ ⟨i, j, j', hlt, rfl⟩
    exact X_mul_X_mem_chessboardSRIdeal R (fun h ↦ hlt.ne (congrArg Prod.snd h)) (Or.inl rfl)
  · rintro _ ⟨i, i', j, hlt, rfl⟩
    exact X_mul_X_mem_chessboardSRIdeal R (fun h ↦ hlt.ne (congrArg Prod.fst h)) (Or.inr rfl)

/-- On the `1 × 1` chessboard, the Stanley–Reisner ideal is zero. -/
theorem chessboardSRIdeal_one_one_eq_bot (R : Type*) [CommSemiring R] :
    chessboardSRIdeal R 1 1 = ⊥ := by
  rw [chessboardSRIdeal_eq_sup_span]
  have h1 : {(X (i, j) : MvPolynomial (Fin 1 × Fin 1) R) * X (i, j') |
      (i : Fin 1) (j : Fin 1) (j' : Fin 1) (_ : j < j')} = ∅ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, j, j', hlt, _⟩
    exact hlt.ne (Subsingleton.elim j j')
  have h2 : {(X (i, j) : MvPolynomial (Fin 1 × Fin 1) R) * X (i', j) |
      (i : Fin 1) (i' : Fin 1) (j : Fin 1) (_ : i < i')} = ∅ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, i', _, hlt, _⟩
    exact hlt.ne (Subsingleton.elim i i')
  rw [h1, h2, Ideal.span_empty, bot_sup_eq]

/-- Over `[Nontrivial R]`, when `1 ≤ m`, `m ≤ n`, and `2 ≤ n`, `chessboardSRIdeal R m n ≠ ⊥`. -/
theorem chessboardSRIdeal_ne_bot (R : Type*) [CommSemiring R] [Nontrivial R] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 2 ≤ n) : chessboardSRIdeal R m n ≠ ⊥ := by
  intro hbot
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, lt_of_lt_of_le hm hmn⟩
  let j₁ : Fin n := ⟨1, hn⟩
  have hne : (i₀, j₀) ≠ (i₀, j₁) := fun h ↦ by
    have := congrArg (fun x : Fin m × Fin n ↦ x.2.1) h
    simp [j₀, j₁] at this
  have hmem : (X (i₀, j₀) : MvPolynomial (Fin m × Fin n) R) * X (i₀, j₁) ∈
      chessboardSRIdeal R m n :=
    X_mul_X_mem_chessboardSRIdeal R hne (Or.inl rfl)
  rw [hbot, Ideal.mem_bot] at hmem
  have hc := congrArg (fun p : MvPolynomial (Fin m × Fin n) R ↦
    p.coeff (Finsupp.single (i₀, j₀) 1 + Finsupp.single (i₀, j₁) 1)) hmem
  rw [X, X, monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

private lemma pow_span_deg_ge {V R : Type*} [CommSemiring R] {S : Set (MvPolynomial V R)}
    {d₀ : ℕ} (hS : ∀ g ∈ S, ∀ a ∈ g.support, d₀ ≤ a.sum fun _ e ↦ e) :
    ∀ (t : ℕ) (f : MvPolynomial V R), f ∈ Ideal.span S ^ t →
      ∀ a ∈ f.support, d₀ * t ≤ a.sum fun _ e ↦ e := by
  classical
  have hbase : ∀ v ∈ Ideal.span S, ∀ a ∈ v.support, d₀ ≤ a.sum fun _ e ↦ e := by
    intro v hv
    refine Submodule.span_induction (fun g hg a ha ↦ hS g hg a ha) (fun a ha ↦ by simp at ha)
      (fun x y _ _ hx hy a ha ↦ ?_) (fun r x _ hx a ha ↦ ?_) hv
    · rcases Finset.mem_union.mp (support_add ha) with ha' | ha'
      · exact hx a ha'
      · exact hy a ha'
    · obtain ⟨a₁, _, a₂, ha₂, rfl⟩ := Finset.mem_add.mp (support_mul r x ha)
      have hdeg := hx a₂ ha₂
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      omega
  intro t
  induction t with
  | zero =>
    intro f _ a _
    simp
  | succ t ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun u hu v hv a ha ↦ ?_)
      (fun x y hx hy a ha ↦ ?_)
    · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Finset.mem_add.mp (support_mul u v ha)
      have h1 := ih u hu a₁ ha₁
      have h2 := hbase v hv a₂ ha₂
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      calc
        d₀ * (t + 1) = d₀ * t + d₀ := by ring
        _ ≤ (a₁.sum fun _ e ↦ e) + (a₂.sum fun _ e ↦ e) := Nat.add_le_add h1 h2
    · rcases Finset.mem_union.mp (support_add ha) with ha' | ha'
      · exact hx a ha'
      · exact hy a ha'

/-- Over `[Field k]`, for `1 ≤ m`, `m ≤ n`, `2 ≤ n`, and any `t : ℕ`,
`alphaDeg (chessboardSRIdeal k m n ^ t) = 2 * t`. -/
theorem alphaDeg_chessboardSRIdeal_pow {k : Type*} [Field k] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 2 ≤ n) (t : ℕ) :
    alphaDeg (chessboardSRIdeal k m n ^ t) = 2 * t := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, lt_of_lt_of_le hm hmn⟩
  let j₁ : Fin n := ⟨1, hn⟩
  have hne : (i₀, j₀) ≠ (i₀, j₁) := fun h ↦ by
    have := congrArg (fun x : Fin m × Fin n ↦ x.2.1) h
    simp [j₀, j₁] at this
  let g : MvPolynomial (Fin m × Fin n) k := X (i₀, j₀) * X (i₀, j₁)
  have hg_mem : g ∈ chessboardSRIdeal k m n :=
    X_mul_X_mem_chessboardSRIdeal k hne (Or.inl rfl)
  have hg_hom : g.IsHomogeneous 2 := by
    simpa [g] using (isHomogeneous_X k (i₀, j₀)).mul (isHomogeneous_X k (i₀, j₁))
  have hgt_mem : g ^ t ∈ chessboardSRIdeal k m n ^ t := Ideal.pow_mem_pow hg_mem t
  have hgt_ne : g ^ t ≠ 0 := pow_ne_zero t (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  have hgt_hom : (g ^ t).IsHomogeneous (2 * t) := by
    simpa [Nat.smul_one_eq_cast] using hg_hom.pow t
  have hle : alphaDeg (chessboardSRIdeal k m n ^ t) ≤ 2 * t :=
    Nat.sInf_le ⟨g ^ t, hgt_mem, hgt_ne, hgt_hom⟩
  have hge : 2 * t ≤ alphaDeg (chessboardSRIdeal k m n ^ t) := by
    rw [alphaDeg_def]
    refine le_csInf ⟨2 * t, g ^ t, hgt_mem, hgt_ne, hgt_hom⟩ ?_
    rintro d ⟨f, hfI, hf0, hfhom⟩
    obtain ⟨a, ha⟩ := support_nonempty.mpr hf0
    have hdeg_a : a.sum (fun _ e ↦ e) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hfhom (mem_support_iff.mp ha)
    have hS : ∀ p ∈ {(X a : MvPolynomial (Fin m × Fin n) k) * X b |
          (a : Fin m × Fin n) (b : Fin m × Fin n) (_ : a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2))},
        ∀ x ∈ p.support, 2 ≤ x.sum fun _ e ↦ e := by
      rintro _ ⟨a₁, b₁, _, rfl⟩ x hx
      rw [X, X, monomial_mul_monomial, mul_one] at hx
      classical
      rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hx
      subst hx
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    rw [chessboardSRIdeal_eq_span_pairs] at hfI
    rw [← hdeg_a]
    exact pow_span_deg_ge hS t f hfI a ha
  exact le_antisymm hle hge

/-- Over `[Field k]` and `m ≤ n`, the associated primes of `chessboardSRIdeal k m n` are
precisely the coordinate variable ideals of the complements of rook graphs `rookGraph q`. -/
theorem mem_associatedPrimes_chessboardSRIdeal_iff {k : Type*} [Field k] {m n : ℕ}
    (hmn : m ≤ n) {P : Ideal (MvPolynomial (Fin m × Fin n) k)} :
    P ∈ (chessboardSRIdeal k m n).associatedPrimes ↔
      ∃ q : Fin m ↪ Fin n, P = coordVarIdeal k (rookGraph q : Set (Fin m × Fin n))ᶜ := by
  rw [(isSquarefreeMonomialIdeal_chessboardSRIdeal k m n).associatedPrimes_eq_minimalPrimes]
  have hSR_le (q : Fin m ↪ Fin n) :
      chessboardSRIdeal k m n ≤ coordVarIdeal k (rookGraph q : Set (Fin m × Fin n))ᶜ := by
    rw [chessboardSRIdeal_def, stanleyReisnerIdeal_eq_iInf_isFacet_coordVarIdeal_compl]
    exact iInf₂_le _ ((isFacet_chessboardComplex_iff hmn).mpr ⟨q, rfl⟩)
  constructor
  · intro hP
    let F : Set (Fin m × Fin n) := (coordVarSet P)ᶜ
    have hF : F ∈ chessboardComplex m n := by
      by_contra hFnot
      let σ : Finset (Fin m × Fin n) := F.toFinite.toFinset
      have hσ_not : (σ : Set (Fin m × Fin n)) ∉ chessboardComplex m n := by
        simpa [σ, F.toFinite.coe_toFinset] using hFnot
      have hprod : squarefreeMonomial k σ ∈ P :=
        hP.le (squarefreeMonomial_mem_stanleyReisnerIdeal k hσ_not)
      rw [squarefreeMonomial_def] at hprod
      obtain ⟨x, hxσ, hxP⟩ := hP.isPrime.prod_mem_iff.mp hprod
      have hxF : x ∈ F := by simpa [σ, F.toFinite.mem_toFinset] using hxσ
      exact hxF hxP
    obtain ⟨M, hFM, hMfacet⟩ := LowerSet.exists_subset_isFacet hF
    obtain ⟨q, rfl⟩ := (isFacet_chessboardComplex_iff hmn).mp hMfacet
    have hsub : coordVarIdeal k (rookGraph q : Set (Fin m × Fin n))ᶜ ≤ P := by
      rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx_notF : x ∉ F := fun hxF ↦ hx (hFM hxF)
      simpa [F] using hx_notF
    refine ⟨q, le_antisymm ?_ hsub⟩
    exact hP.2 ⟨isPrime_coordVarIdeal k _, hSR_le q⟩ hsub
  · rintro ⟨q, rfl⟩
    refine ⟨⟨isPrime_coordVarIdeal k _, hSR_le q⟩, fun Q ⟨hQprime, hSR_Q⟩ hQP ↦ ?_⟩
    let F : Set (Fin m × Fin n) := (coordVarSet Q)ᶜ
    have hF : F ∈ chessboardComplex m n := by
      by_contra hFnot
      let σ : Finset (Fin m × Fin n) := F.toFinite.toFinset
      have hσ_not : (σ : Set (Fin m × Fin n)) ∉ chessboardComplex m n := by
        simpa [σ, F.toFinite.coe_toFinset] using hFnot
      have hprod : squarefreeMonomial k σ ∈ Q :=
        hSR_Q (squarefreeMonomial_mem_stanleyReisnerIdeal k hσ_not)
      rw [squarefreeMonomial_def] at hprod
      obtain ⟨x, hxσ, hxQ⟩ := hQprime.prod_mem_iff.mp hprod
      have hxF : x ∈ F := by simpa [σ, F.toFinite.mem_toFinset] using hxσ
      exact hxF hxQ
    have hsub_F : (rookGraph q : Set (Fin m × Fin n)) ⊆ F := by
      intro x hx hxQ
      rw [mem_coordVarSet_iff] at hxQ
      have hmem := hQP hxQ
      rw [X_mem_coordVarIdeal_iff] at hmem
      exact hmem hx
    have hfacet := LowerSet.isFacet_iff.mp ((isFacet_chessboardComplex_iff hmn).mpr ⟨q, rfl⟩)
    have hF_sub : F ⊆ (rookGraph q : Set (Fin m × Fin n)) := hfacet.2 hF hsub_F
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨x, hx_compl, rfl⟩
    have hx_notF : x ∉ F := fun hxF ↦ hx_compl (hF_sub hxF)
    simpa [F] using hx_notF

/-- Injectivity of `q ↦ coordVarIdeal k (rookGraph q : Set _)ᶜ`. -/
theorem coordVarIdeal_rookGraph_compl_inj {k : Type*} [CommSemiring k] [Nontrivial k] {m n : ℕ}
    {q₁ q₂ : Fin m ↪ Fin n} :
    coordVarIdeal k (rookGraph q₁ : Set (Fin m × Fin n))ᶜ =
      coordVarIdeal k (rookGraph q₂ : Set (Fin m × Fin n))ᶜ ↔ q₁ = q₂ := by
  rw [coordVarIdeal_inj, compl_inj_iff, Finset.coe_inj, rookGraph_inj]

/-- Double-sum presentation of `coordVarDeg (rookGraph q : Set (Fin m × Fin n))ᶜ s`. -/
theorem coordVarDeg_rookGraph_compl_eq_sum {m n : ℕ} (q : Fin m ↪ Fin n)
    (s : (Fin m × Fin n) →₀ ℕ) :
    coordVarDeg (rookGraph q : Set (Fin m × Fin n))ᶜ s =
      ∑ i : Fin m, ∑ j : Fin n, if j = q i then 0 else s (i, j) := by
  classical
  rw [coordVarDeg_eq_sum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Set.mem_compl_iff, Finset.mem_coe, mem_rookGraph_iff]
  by_cases hj : j = q i
  · rw [ite_eq_right (fun h ↦ h hj.symm), ite_eq_left hj]
  · rw [ite_eq_left (fun h ↦ hj h.symm), ite_eq_right hj]

/-- Sum decomposition of the coordinate degree on `(rookGraph q : Set (Fin m × Fin n))ᶜ`. -/
theorem coordVarDeg_rookGraph_compl {m n : ℕ} (q : Fin m ↪ Fin n)
    (s : (Fin m × Fin n) →₀ ℕ) :
    coordVarDeg (rookGraph q : Set (Fin m × Fin n))ᶜ s + ∑ i : Fin m, s (i, q i) =
      s.sum (fun _ e ↦ e) := by
  rw [coordVarDeg_rookGraph_compl_eq_sum]
  have hsplit : (∑ i : Fin m, ∑ j : Fin n, if j = q i then 0 else s (i, j)) +
      ∑ i : Fin m, s (i, q i) = ∑ i : Fin m, ∑ j : Fin n, s (i, j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : s (i, q i) = ∑ j : Fin n, if j = q i then s (i, j) else 0 := by simp
    rw [hcol, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = q i <;> simp [hj]
  rw [hsplit, ← Fintype.sum_prod_type, ← coordVarDeg_univ s, coordVarDeg_eq_sum_fintype]
  simp

end StanleyReisner

/-! ### 3. Facet ideal and Hall minimal vertex cover characterization -/

section FacetIdeal

/-- The facet ideal of `chessboardComplex m n` in `MvPolynomial (Fin m × Fin n) R`. -/
noncomputable def chessboardFacetIdeal (R : Type*) [CommSemiring R] (m n : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n) R) :=
  facetIdeal R (chessboardComplex m n)

/-- Definitional expansion of `chessboardFacetIdeal`. -/
lemma chessboardFacetIdeal_def (R : Type*) [CommSemiring R] (m n : ℕ) :
    chessboardFacetIdeal R m n = facetIdeal R (chessboardComplex m n) := rfl

/-- `chessboardFacetIdeal R m n` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_chessboardFacetIdeal (R : Type*) [CommSemiring R] (m n : ℕ) :
    IsSquarefreeMonomialIdeal (chessboardFacetIdeal R m n) :=
  isSquarefreeMonomialIdeal_facetIdeal R (chessboardComplex m n)

/-- `chessboardFacetIdeal R m n` is a monomial ideal. -/
theorem isMonomialIdeal_chessboardFacetIdeal (R : Type*) [CommSemiring R] (m n : ℕ) :
    IsMonomialIdeal (chessboardFacetIdeal R m n) :=
  isMonomialIdeal_facetIdeal R (chessboardComplex m n)

section HomogeneousFacet

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `chessboardFacetIdeal R m n` is homogeneous with respect to `homogeneousSubmodule`. -/
theorem isHomogeneous_chessboardFacetIdeal (R : Type*) [CommSemiring R] (m n : ℕ) :
    (chessboardFacetIdeal R m n).IsHomogeneous (homogeneousSubmodule (Fin m × Fin n) R) :=
  isHomogeneous_facetIdeal R (chessboardComplex m n)

end HomogeneousFacet

/-- Over any reduced commutative ring `R`, `chessboardFacetIdeal R m n` is radical. -/
theorem isRadical_chessboardFacetIdeal (R : Type*) [CommRing R] [IsReduced R] (m n : ℕ) :
    (chessboardFacetIdeal R m n).IsRadical :=
  isRadical_facetIdeal R (chessboardComplex m n)

/-- Product formula for the squarefree monomial of a rook graph. -/
theorem squarefreeMonomial_rookGraph (R : Type*) [CommSemiring R] {m n : ℕ}
    (q : Fin m ↪ Fin n) :
    squarefreeMonomial R (rookGraph q) =
      ∏ i : Fin m, (X (i, q i) : MvPolynomial (Fin m × Fin n) R) := by
  rw [squarefreeMonomial_def, rookGraph_def, Finset.prod_image]
  intro i₁ _ i₂ _ h
  exact (Prod.ext_iff.mp h).1

/-- For `m ≤ n`, `chessboardFacetIdeal R m n` is spanned by the rook monomials
`∏ i : Fin m, X (i, q i)`. -/
theorem chessboardFacetIdeal_eq_span (R : Type*) [CommSemiring R] {m n : ℕ} (hmn : m ≤ n) :
    chessboardFacetIdeal R m n =
      Ideal.span ((fun q : Fin m ↪ Fin n ↦
        ∏ i : Fin m, (X (i, q i) : MvPolynomial (Fin m × Fin n) R)) '' Set.univ) := by
  rw [chessboardFacetIdeal_def, facetIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, isFacet_coe_chessboardComplex_iff hmn, Set.mem_univ,
    true_and]
  constructor
  · rintro ⟨σ, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, (squarefreeMonomial_rookGraph R q).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨rookGraph q, ⟨q, rfl⟩, squarefreeMonomial_rookGraph R q⟩

/-- Over `[Nontrivial R]` and `m ≤ n`, `chessboardFacetIdeal R m n ≠ ⊥`. -/
theorem chessboardFacetIdeal_ne_bot (R : Type*) [CommSemiring R] [Nontrivial R] {m n : ℕ}
    (hmn : m ≤ n) : chessboardFacetIdeal R m n ≠ ⊥ := by
  intro hbot
  let q : Fin m ↪ Fin n := rookEmbedding hmn
  have hmem : squarefreeMonomial R (rookGraph q) ∈ chessboardFacetIdeal R m n := by
    rw [chessboardFacetIdeal_def]
    exact squarefreeMonomial_mem_facetIdeal R ((isFacet_coe_chessboardComplex_iff hmn).mpr ⟨q, rfl⟩)
  rw [hbot, Ideal.mem_bot] at hmem
  have hsupp := congrArg MvPolynomial.support hmem
  rw [support_squarefreeMonomial, support_zero] at hsupp
  exact Finset.singleton_ne_empty _ hsupp

/-- For `m = 1` and `1 ≤ n`, `chessboardFacetIdeal R 1 n` equals `idealOfVars (Fin 1 × Fin n) R`. -/
theorem chessboardFacetIdeal_one_eq_idealOfVars (R : Type*) [CommSemiring R] {n : ℕ}
    (hn : 1 ≤ n) : chessboardFacetIdeal R 1 n = idealOfVars (Fin 1 × Fin n) R := by
  rw [chessboardFacetIdeal_eq_span R hn, ← coordVarIdeal_univ, coordVarIdeal_def, Set.image_univ]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(0, q 0), ?_⟩
    rw [Fin.prod_univ_one]
  · rintro ⟨⟨i, j⟩, rfl⟩
    refine ⟨⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
    rw [Fin.prod_univ_one, Fin.eq_zero i]
    rfl

/-- Over `[Field k]`, for `m ≤ n` and any `t : ℕ`,
`alphaDeg (chessboardFacetIdeal k m n ^ t) = m * t`. -/
theorem alphaDeg_chessboardFacetIdeal_pow {k : Type*} [Field k] {m n : ℕ}
    (hmn : m ≤ n) (t : ℕ) :
    alphaDeg (chessboardFacetIdeal k m n ^ t) = m * t := by
  let q : Fin m ↪ Fin n := rookEmbedding hmn
  let g : MvPolynomial (Fin m × Fin n) k := squarefreeMonomial k (rookGraph q)
  have hg_mem : g ∈ chessboardFacetIdeal k m n := by
    rw [chessboardFacetIdeal_def]
    exact squarefreeMonomial_mem_facetIdeal k ((isFacet_coe_chessboardComplex_iff hmn).mpr ⟨q, rfl⟩)
  have hg_hom : g.IsHomogeneous m := by
    simpa [g, rookGraph_card] using isHomogeneous_squarefreeMonomial k (rookGraph q)
  have hg_ne : g ≠ 0 := by
    intro hz
    have hsupp := congrArg MvPolynomial.support hz
    rw [show g = squarefreeMonomial k (rookGraph q) from rfl, support_squarefreeMonomial,
      support_zero] at hsupp
    exact Finset.singleton_ne_empty _ hsupp
  have hgt_mem : g ^ t ∈ chessboardFacetIdeal k m n ^ t := Ideal.pow_mem_pow hg_mem t
  have hgt_ne : g ^ t ≠ 0 := pow_ne_zero t hg_ne
  have hgt_hom : (g ^ t).IsHomogeneous (m * t) := by
    simpa [Nat.smul_one_eq_cast] using hg_hom.pow t
  have hle : alphaDeg (chessboardFacetIdeal k m n ^ t) ≤ m * t :=
    Nat.sInf_le ⟨g ^ t, hgt_mem, hgt_ne, hgt_hom⟩
  have hge : m * t ≤ alphaDeg (chessboardFacetIdeal k m n ^ t) := by
    rw [alphaDeg_def]
    refine le_csInf ⟨m * t, g ^ t, hgt_mem, hgt_ne, hgt_hom⟩ ?_
    rintro d ⟨f, hfI, hf0, hfhom⟩
    obtain ⟨a, ha⟩ := support_nonempty.mpr hf0
    have hdeg_a : a.sum (fun _ e ↦ e) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hfhom (mem_support_iff.mp ha)
    have hS : ∀ p ∈ ((fun q : Fin m ↪ Fin n ↦
          ∏ i : Fin m, (X (i, q i) : MvPolynomial (Fin m × Fin n) k)) '' Set.univ),
        ∀ x ∈ p.support, m ≤ x.sum fun _ e ↦ e := by
      rintro _ ⟨q', _, rfl⟩ x hx
      have hhom :
          (∏ i : Fin m, (X (i, q' i) : MvPolynomial (Fin m × Fin n) k)).IsHomogeneous m := by
        simpa [squarefreeMonomial_rookGraph, rookGraph_card] using
          isHomogeneous_squarefreeMonomial k (rookGraph q')
      have hx_deg : x.sum (fun _ e ↦ e) = m := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (mem_support_iff.mp hx)
      omega
    rw [chessboardFacetIdeal_eq_span k hmn] at hfI
    rw [← hdeg_a]
    exact pow_span_deg_ge hS t f hfI a ha
  exact le_antisymm hle hge

/-- A Cartesian rectangle `U ×ˢ V` with `n + 1 ≤ U.card + V.card` is a vertex cover of
`chessboardComplex m n` when `m ≤ n`. -/
theorem isVertexCover_product_chessboardComplex {m n : ℕ} (hmn : m ≤ n)
    {U : Finset (Fin m)} {V : Finset (Fin n)} (hcard : n + 1 ≤ U.card + V.card) :
    (chessboardComplex m n).IsVertexCover
      ((U ×ˢ V : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) := by
  intro G hG
  obtain ⟨q, rfl⟩ := (isFacet_chessboardComplex_iff hmn).mp hG
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have himg : U.image q ⊆ Finset.univ \ V := by
    intro j hj
    obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hqV ↦ ?_⟩
    have hmem : (i, q i) ∈ ((U ×ˢ V : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ∩
        (rookGraph q : Set (Fin m × Fin n)) :=
      ⟨Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hiU, hqV⟩),
        Finset.mem_coe.mpr (mem_rookGraph_iff.mpr rfl)⟩
    rw [hemp] at hmem
    exact hmem
  have hle := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ q.injective,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
  have hV : V.card ≤ n := by simpa using Finset.card_le_univ V
  omega

/-- If `m ≤ n` and `U.card + V.card = n + 1`, then both `U` and `V` are nonempty. -/
theorem product_nonempty_of_card_add_eq {m n : ℕ} (hmn : m ≤ n)
    {U : Finset (Fin m)} {V : Finset (Fin n)} (hcard : U.card + V.card = n + 1) :
    1 ≤ U.card ∧ 1 ≤ V.card := by
  have hU : U.card ≤ m := by simpa using Finset.card_le_univ U
  have hV : V.card ≤ n := by simpa using Finset.card_le_univ V
  omega

/-- Injectivity of `(U, V) ↦ coordVarIdeal k (U ×ˢ V)` on rectangles with
`U.card + V.card = n + 1`. -/
theorem coordVarIdeal_product_inj {k : Type*} [CommSemiring k] [Nontrivial k] {m n : ℕ}
    (hmn : m ≤ n) {U₁ U₂ : Finset (Fin m)} {V₁ V₂ : Finset (Fin n)}
    (h₁ : U₁.card + V₁.card = n + 1) (h₂ : U₂.card + V₂.card = n + 1)
    (heq : coordVarIdeal k ((U₁ ×ˢ V₁ : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) =
      coordVarIdeal k ((U₂ ×ˢ V₂ : Finset (Fin m × Fin n)) : Set (Fin m × Fin n))) :
    U₁ = U₂ ∧ V₁ = V₂ := by
  rw [coordVarIdeal_inj, Finset.coe_inj] at heq
  obtain ⟨hU₁, hV₁⟩ := product_nonempty_of_card_add_eq hmn h₁
  obtain ⟨hU₂, hV₂⟩ := product_nonempty_of_card_add_eq hmn h₂
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hU₁
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hV₁
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hU₂
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp hV₂
  refine ⟨Finset.ext fun i ↦ ?_, Finset.ext fun j ↦ ?_⟩
  · constructor
    · intro hi
      have hm : (i, j₀) ∈ U₂ ×ˢ V₂ := heq ▸ Finset.mem_product.mpr ⟨hi, hj₀⟩
      exact (Finset.mem_product.mp hm).1
    · intro hi
      have hm : (i, j₁) ∈ U₁ ×ˢ V₁ := heq.symm ▸ Finset.mem_product.mpr ⟨hi, hj₁⟩
      exact (Finset.mem_product.mp hm).1
  · constructor
    · intro hj
      have hm : (i₀, j) ∈ U₂ ×ˢ V₂ := heq ▸ Finset.mem_product.mpr ⟨hi₀, hj⟩
      exact (Finset.mem_product.mp hm).2
    · intro hj
      have hm : (i₁, j) ∈ U₁ ×ˢ V₁ := heq.symm ▸ Finset.mem_product.mpr ⟨hi₁, hj⟩
      exact (Finset.mem_product.mp hm).2

private lemma exists_subset_card_eq {α : Type*} {s : Finset α} {k : ℕ}
    (hk : k ≤ s.card) : ∃ t ⊆ s, t.card = k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    rw [Finset.card_empty, Nat.le_zero] at hk
    exact ⟨∅, Finset.Subset.rfl, by simp [hk]⟩
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hk
    rcases Nat.le_or_eq_of_le_succ hk with hle | rfl
    · obtain ⟨t, hts, htcard⟩ := ih hle
      exact ⟨t, hts.trans (Finset.subset_insert a s), htcard⟩
    · exact ⟨insert a s, Finset.Subset.rfl, Finset.card_insert_of_notMem ha⟩

/-- Hall minimal vertex cover characterization: for `m ≤ n`, the minimal vertex covers of
`chessboardComplex m n` are precisely the Cartesian rectangles `U ×ˢ V` with
`U.card + V.card = n + 1`. -/
theorem isMinimalVertexCover_chessboardComplex_iff {m n : ℕ} (hmn : m ≤ n)
    {C : Set (Fin m × Fin n)} :
    (chessboardComplex m n).IsMinimalVertexCover C ↔
      ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
        U.card + V.card = n + 1 ∧
        C = ((U ×ˢ V : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) := by
  classical
  constructor
  · intro hC
    let Cfin : Finset (Fin m × Fin n) := C.toFinite.toFinset
    have hCfin_coe : (Cfin : Set (Fin m × Fin n)) = C := C.toFinite.coe_toFinset
    let t : Fin m → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j : Fin n ↦ (i, j) ∉ Cfin
    have hnot_inj : ¬ ∃ q : Fin m → Fin n, Function.Injective q ∧ ∀ i, q i ∈ t i := by
      rintro ⟨q, hq_inj, hq_mem⟩
      let q' : Fin m ↪ Fin n := ⟨q, hq_inj⟩
      obtain ⟨x, hxC, hxq⟩ := hC.isVertexCover ((isFacet_chessboardComplex_iff hmn).mpr ⟨q', rfl⟩)
      have hqx : q x.1 = x.2 := mem_rookGraph_iff.mp (Finset.mem_coe.mp hxq)
      have hx_in : (x.1, q x.1) ∈ Cfin := by
        rw [← Finset.mem_coe, hCfin_coe, hqx]
        exact hxC
      exact ((Finset.mem_filter.mp (hq_mem x.1)).2 hx_in).elim
    rw [← Finset.all_card_le_biUnion_card_iff_existsInjective'] at hnot_inj
    push Not at hnot_inj
    obtain ⟨U, hU_lt⟩ := hnot_inj
    let B : Finset (Fin n) := U.biUnion t
    have hB_lt : B.card < U.card := hU_lt
    let V : Finset (Fin n) := Finset.univ \ B
    have hV_card : V.card = n - B.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hB_le : B.card ≤ n := by simpa using Finset.card_le_univ B
    have hU_le : U.card ≤ m := by simpa using Finset.card_le_univ U
    have hk_le : n + 1 - U.card ≤ V.card := by omega
    obtain ⟨V', hV'_sub, hV'_card⟩ := exists_subset_card_eq hk_le
    have hsum : U.card + V'.card = n + 1 := by omega
    have hsub_C : ((U ×ˢ V' : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ⊆ C := by
      rintro ⟨i, j⟩ hij
      obtain ⟨hiU, hjV'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hij)
      have hjV : j ∈ V := hV'_sub hjV'
      have hjB : j ∉ B := (Finset.mem_sdiff.mp hjV).2
      have hjt : j ∉ t i := fun hmem ↦ hjB (Finset.mem_biUnion.mpr ⟨i, hiU, hmem⟩)
      have hij_Cfin : (i, j) ∈ Cfin := by
        by_contra hnot
        exact hjt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      rw [← hCfin_coe]
      exact Finset.mem_coe.mpr hij_Cfin
    have hVC' := isVertexCover_product_chessboardComplex hmn (by omega : n + 1 ≤ U.card + V'.card)
    exact ⟨U, V', hsum, (hC.eq_of_subset hVC' hsub_C).symm⟩
  · rintro ⟨U, V, hcard, rfl⟩
    refine ⟨isVertexCover_product_chessboardComplex hmn (by omega), fun D hD hDC x hxC ↦ ?_⟩
    rcases x with ⟨i₀, j₀⟩
    obtain ⟨hi₀, hj₀⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hxC)
    by_contra hxD
    let U₁ : Finset (Fin m) := U.erase i₀
    let V₁ : Finset (Fin n) := Finset.univ \ V
    have hU₁_card : U₁.card = U.card - 1 := Finset.card_erase_of_mem hi₀
    have hV₁_card : V₁.card = n - V.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hV_le : V.card ≤ n := by simpa using Finset.card_le_univ V
    let e₁ : U₁ ↪ V₁ := embedOfCardLe U₁ V₁ (by rw [hU₁_card, hV₁_card]; omega)
    let U₂ : Finset (Fin m) := Finset.univ \ U
    let V₂ : Finset (Fin n) := V.erase j₀
    have hU₂_card : U₂.card = m - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hV₂_card : V₂.card = V.card - 1 := Finset.card_erase_of_mem hj₀
    let e₂ : U₂ ↪ V₂ := embedOfCardLe U₂ V₂ (by rw [hU₂_card, hV₂_card]; omega)
    let qFun : Fin m → Fin n := fun i ↦
      if hi0 : i = i₀ then j₀
      else if hiU : i ∈ U then (e₁ ⟨i, Finset.mem_erase.mpr ⟨hi0, hiU⟩⟩).1
      else (e₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩⟩).1
    have hq_not_V {i : Fin m} (hi0 : i ≠ i₀) (hiU : i ∈ U) : qFun i ∉ V := by
      dsimp only [qFun]
      rw [dite_eq_right hi0, dite_eq_left hiU]
      exact (Finset.mem_sdiff.mp (e₁ ⟨i, Finset.mem_erase.mpr ⟨hi0, hiU⟩⟩).2).2
    have hq_mem_V₂ {i : Fin m} (hiU : i ∉ U) : qFun i ∈ V.erase j₀ := by
      have hi0 : i ≠ i₀ := fun h ↦ hiU (h ▸ hi₀)
      dsimp only [qFun]
      rw [dite_eq_right hi0, dite_eq_right hiU]
      exact (e₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩⟩).2
    have hq_inj : Function.Injective qFun := by
      intro i₁ i₂ heq
      by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
      · exact h1.trans h2.symm
      · have hq1 : qFun i₁ = j₀ := by dsimp only [qFun]; rw [dite_eq_left h1]
        by_cases h2U : i₂ ∈ U
        · exact absurd hj₀ (hq1 ▸ heq ▸ hq_not_V h2 h2U)
        · exact absurd (heq.symm.trans hq1) (Finset.mem_erase.mp (hq_mem_V₂ h2U)).1
      · have hq2 : qFun i₂ = j₀ := by dsimp only [qFun]; rw [dite_eq_left h2]
        by_cases h1U : i₁ ∈ U
        · exact absurd hj₀ (hq2 ▸ heq.symm ▸ hq_not_V h1 h1U)
        · exact absurd (heq.trans hq2) (Finset.mem_erase.mp (hq_mem_V₂ h1U)).1
      · by_cases h1U : i₁ ∈ U <;> by_cases h2U : i₂ ∈ U
        · have hsub : e₁ ⟨i₁, Finset.mem_erase.mpr ⟨h1, h1U⟩⟩ =
              e₁ ⟨i₂, Finset.mem_erase.mpr ⟨h2, h2U⟩⟩ :=
            Subtype.ext (by simpa [qFun, h1, h2, h1U, h2U] using heq)
          exact congrArg Subtype.val (e₁.injective hsub)
        · exact absurd (Finset.erase_subset _ _ (heq ▸ hq_mem_V₂ h2U)) (hq_not_V h1 h1U)
        · exact absurd (Finset.erase_subset _ _ (heq.symm ▸ hq_mem_V₂ h1U)) (hq_not_V h2 h2U)
        · have hsub : e₂ ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1U⟩⟩ =
              e₂ ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2U⟩⟩ :=
            Subtype.ext (by simpa [qFun, h1, h2, h1U, h2U] using heq)
          exact congrArg Subtype.val (e₂.injective hsub)
    let q : Fin m ↪ Fin n := ⟨qFun, hq_inj⟩
    obtain ⟨y, hyD, hyq⟩ := hD ((isFacet_chessboardComplex_iff hmn).mpr ⟨q, rfl⟩)
    have hyC := Finset.mem_product.mp (Finset.mem_coe.mp (hDC hyD))
    have hqy : q y.1 = y.2 := mem_rookGraph_iff.mp (Finset.mem_coe.mp hyq)
    by_cases hy0 : y.1 = i₀
    · have hy_eq : y = (i₀, j₀) := Prod.ext hy0 (by rw [← hqy, hy0]; simp [q, qFun])
      exact hxD (hy_eq ▸ hyD)
    · exact hq_not_V hy0 hyC.1 (by change q y.1 ∈ V; rw [hqy]; exact hyC.2)

/-- Over `[Field k]` and `m ≤ n`, the associated primes of `chessboardFacetIdeal k m n` are
precisely `coordVarIdeal k (U ×ˢ V)` for `U.card + V.card = n + 1`. -/
theorem mem_associatedPrimes_chessboardFacetIdeal_iff {k : Type*} [Field k] {m n : ℕ}
    (hmn : m ≤ n) {P : Ideal (MvPolynomial (Fin m × Fin n) k)} :
    P ∈ (chessboardFacetIdeal k m n).associatedPrimes ↔
      ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
        U.card + V.card = n + 1 ∧
        P = coordVarIdeal k ((U ×ˢ V : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) := by
  rw [chessboardFacetIdeal_def, mem_associatedPrimes_facetIdeal_iff]
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨U, V, hcard, rfl⟩ := (isMinimalVertexCover_chessboardComplex_iff hmn).mp hC
    exact ⟨U, V, hcard, rfl⟩
  · rintro ⟨U, V, hcard, rfl⟩
    exact ⟨_, (isMinimalVertexCover_chessboardComplex_iff hmn).mpr ⟨U, V, hcard, rfl⟩, rfl⟩

/-- Double-sum formula for `coordVarDeg` on a Cartesian rectangle `U ×ˢ V`. -/
theorem coordVarDeg_product {m n : ℕ} (U : Finset (Fin m)) (V : Finset (Fin n))
    (s : (Fin m × Fin n) →₀ ℕ) :
    coordVarDeg ((U ×ˢ V : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) s =
      ∑ i ∈ U, ∑ j ∈ V, s (i, j) := by
  classical
  rw [coordVarDeg_eq_sum_filter, ← Finset.sum_product]
  have hsub : s.support.filter (fun x : Fin m × Fin n ↦ x ∈ ((U ×ˢ V : Finset _) : Set _)) ⊆
      U ×ˢ V := fun x hx ↦ Finset.mem_coe.mp (Finset.mem_filter.mp hx).2
  refine Finset.sum_subset hsub fun x hx hnot ↦ ?_
  by_contra hs0
  exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hs0, Finset.mem_coe.mpr hx⟩)

end FacetIdeal

/-! ### 4. Illustrative `3 × 3` chessboard complex example -/

section SimpleExample

private lemma fin3_embedding_cases (q : Fin 3 ↪ Fin 3) :
    (q 0 = 0 ∧ q 1 = 1 ∧ q 2 = 2) ∨
    (q 0 = 0 ∧ q 1 = 2 ∧ q 2 = 1) ∨
    (q 0 = 1 ∧ q 1 = 0 ∧ q 2 = 2) ∨
    (q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 0) ∨
    (q 0 = 2 ∧ q 1 = 0 ∧ q 2 = 1) ∨
    (q 0 = 2 ∧ q 1 = 1 ∧ q 2 = 0) := by
  have h01 : q 0 ≠ q 1 := fun h ↦ absurd (q.injective h) (by decide)
  have h02 : q 0 ≠ q 2 := fun h ↦ absurd (q.injective h) (by decide)
  have h12 : q 1 ≠ q 2 := fun h ↦ absurd (q.injective h) (by decide)
  have hcases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  rcases hcases (q 0) with h0 | h0 | h0 <;> rcases hcases (q 1) with h1 | h1 | h1 <;>
    rcases hcases (q 2) with h2 | h2 | h2 <;> simp_all

/-- Explicit generator list for the facet ideal `chessboardFacetIdeal R 3 3` of `Δ_{3,3}` over
any commutative semiring `R`. -/
theorem chessboardComplex_three_three_facetIdeal (R : Type*) [CommSemiring R] :
    chessboardFacetIdeal R 3 3 =
      Ideal.span
        ({ X (0, 0) * X (1, 1) * X (2, 2),
           X (0, 0) * X (1, 2) * X (2, 1),
           X (0, 1) * X (1, 0) * X (2, 2),
           X (0, 1) * X (1, 2) * X (2, 0),
           X (0, 2) * X (1, 0) * X (2, 1),
           X (0, 2) * X (1, 1) * X (2, 0) } : Set (MvPolynomial (Fin 3 × Fin 3) R)) := by
  rw [chessboardFacetIdeal_eq_span R (le_rfl : 3 ≤ 3)]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_univ, true_and, Fin.prod_univ_three, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl⟩
    rcases fin3_embedding_cases q with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp [h0, h1, h2, mul_assoc]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨⟨![0, 1, 2], by decide⟩, by simp [mul_assoc]⟩
    · refine ⟨⟨![0, 2, 1], by decide⟩, by simp [mul_assoc]⟩
    · refine ⟨⟨![1, 0, 2], by decide⟩, by simp [mul_assoc]⟩
    · refine ⟨⟨![1, 2, 0], by decide⟩, by simp [mul_assoc]⟩
    · refine ⟨⟨![2, 0, 1], by decide⟩, by simp [mul_assoc]⟩
    · refine ⟨⟨![2, 1, 0], by decide⟩, by simp [mul_assoc]⟩

/-- Explicit quadratic generator description for the Stanley–Reisner ideal `chessboardSRIdeal R 3 3`
of `Δ_{3,3}`: it is spanned by all same-row and same-column pairs of variables. -/
theorem chessboardComplex_three_three_srIdeal (R : Type*) [CommSemiring R] [Nontrivial R] :
    chessboardSRIdeal R 3 3 =
      Ideal.span
        ({ X ((0 : Fin 3), (0 : Fin 3)) * X (0, 1), X (0, 0) * X (0, 2), X (0, 1) * X (0, 2),
           X (1, 0) * X (1, 1), X (1, 0) * X (1, 2), X (1, 1) * X (1, 2),
           X (2, 0) * X (2, 1), X (2, 0) * X (2, 2), X (2, 1) * X (2, 2),
           X (0, 0) * X (1, 0), X (0, 0) * X (2, 0), X (1, 0) * X (2, 0),
           X (0, 1) * X (1, 1), X (0, 1) * X (2, 1), X (1, 1) * X (2, 1),
           X (0, 2) * X (1, 2), X (0, 2) * X (2, 2), X (1, 2) * X (2, 2) } :
          Set (MvPolynomial (Fin 3 × Fin 3) R)) := by
  rw [chessboardSRIdeal_eq_span_pairs R]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, ⟨hab, hline⟩, rfl⟩
    rcases a with ⟨i, j₁⟩
    rcases b with ⟨i', j₂⟩
    dsimp only at hline
    have hcases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
    rcases hcases i with rfl | rfl | rfl <;> rcases hcases j₁ with rfl | rfl | rfl <;>
      rcases hcases i' with rfl | rfl | rfl <;> rcases hcases j₂ with rfl | rfl | rfl <;>
      simp_all [mul_comm]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(0, 0), (0, 1), ⟨by decide, Or.inl rfl⟩, rfl⟩
    · exact ⟨(0, 0), (0, 2), ⟨by decide, Or.inl rfl⟩, rfl⟩
    · exact ⟨(0, 1), (0, 2), ⟨by decide, Or.inl rfl⟩, rfl⟩
    · exact ⟨(1, 0), (1, 1), ⟨by decide, Or.inl rfl⟩, rfl⟩
    · exact ⟨(1, 0), (1, 2), ⟨by decide, Or.inl rfl⟩, rfl⟩
    · exact ⟨(1, 1), (1, 2), ⟨by decide, Or.inl rfl⟩, rfl⟩
    · exact ⟨(2, 0), (2, 1), ⟨by decide, Or.inl rfl⟩, rfl⟩
    · exact ⟨(2, 0), (2, 2), ⟨by decide, Or.inl rfl⟩, rfl⟩
    · exact ⟨(2, 1), (2, 2), ⟨by decide, Or.inl rfl⟩, rfl⟩
    · exact ⟨(0, 0), (1, 0), ⟨by decide, Or.inr rfl⟩, rfl⟩
    · exact ⟨(0, 0), (2, 0), ⟨by decide, Or.inr rfl⟩, rfl⟩
    · exact ⟨(1, 0), (2, 0), ⟨by decide, Or.inr rfl⟩, rfl⟩
    · exact ⟨(0, 1), (1, 1), ⟨by decide, Or.inr rfl⟩, rfl⟩
    · exact ⟨(0, 1), (2, 1), ⟨by decide, Or.inr rfl⟩, rfl⟩
    · exact ⟨(1, 1), (2, 1), ⟨by decide, Or.inr rfl⟩, rfl⟩
    · exact ⟨(0, 2), (1, 2), ⟨by decide, Or.inr rfl⟩, rfl⟩
    · exact ⟨(0, 2), (2, 2), ⟨by decide, Or.inr rfl⟩, rfl⟩
    · exact ⟨(1, 2), (2, 2), ⟨by decide, Or.inr rfl⟩, rfl⟩

end SimpleExample

end Papers.arxiv_2609_37112
end
