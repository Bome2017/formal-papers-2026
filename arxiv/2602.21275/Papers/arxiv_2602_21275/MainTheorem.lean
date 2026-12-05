module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Papers.arxiv_2602_21275.AlgebraicIndependence
public import Papers.arxiv_2602_21275.Collinearity
public import Papers.arxiv_2602_21275.Classification
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import Mathlib.Tactic.Linarith

/-!
# Main Theorem: Half-Size No-Three-Collinear Sets Not Finitely Partitionable

This module proves Property 1, Property 2, and the Main Theorem of Putterman, Sawhney, and
Valiant, *On infinite sets with no $3$ on a line* (`arXiv:2602.21275`, `CC0 1.0`,
`main_single_clean3.tex`):

1. **Property 1 (half-size no-three-collinear subsets)**: every finite subset `P` of
   `pairPointSet t` (for algebraically independent `t : ℕ → ℝ`) contains a subset `P' ⊆ P` of
   size at least `|P| / 2` with no three collinear points, via max-cut bipartite subgraphs and the
   triangle-only collinearity classification.
2. **Property 2 (Ramsey non-partitionability)**: `pairPointSet t` cannot be covered by finitely
   many `NoThreeCollinear` sets, via multicolor clique Ramsey theory for `K_3`.
3. **Main Theorem**: existence of an infinite planar set `A ⊆ EuclideanSpace ℝ (Fin 2)` whose
   finite subsets always admit half-size `NoThreeCollinear` subsets yet which admits no finite
   partition into `NoThreeCollinear` pieces, together with non-degenerate finite witnesses for
   `HasHalfNoThreeCollinear`.

## Main declarations

* `Papers.«arxiv-2602.21275».HasHalfNoThreeCollinear`,
  `Papers.«arxiv-2602.21275».hasHalfNoThreeCollinear_def`,
  `Papers.«arxiv-2602.21275».hasHalfNoThreeCollinear_iff`,
  `Papers.«arxiv-2602.21275».hasHalfNoThreeCollinear_iff_nat`,
  `Papers.«arxiv-2602.21275».hasHalfNoThreeCollinear_mono`: finite half-size no-three-collinear
  property and downward monotonicity.
* `Papers.«arxiv-2602.21275».pairPointSet_half_noThreeCollinear`,
  `Papers.«arxiv-2602.21275».finPairPointSet_hasHalfNoThreeCollinear`: Property 1 for
  `pairPointSet t` and `finPairPointSet t N`.
* `Papers.«arxiv-2602.21275».exists_nondegenerate_hasHalfNoThreeCollinear`,
  `Papers.«arxiv-2602.21275».exists_finset_card_eq_hasHalfNoThreeCollinear`: unconditional
  non-degenerate finite witnesses for `HasHalfNoThreeCollinear`.
* `Papers.«arxiv-2602.21275».mem_finPairPointSet_of_ne`,
  `Papers.«arxiv-2602.21275».not_isEdgeRamsey_of_finPairPointSet_cover`,
  `Papers.«arxiv-2602.21275».pairPointSet_not_finite_cover`,
  `Papers.«arxiv-2602.21275».pairPointSet_not_finite_union`,
  `Papers.«arxiv-2602.21275».pairPointSet_not_finite_partition`: Property 2 (Ramsey
  non-partitionability).
* `Papers.«arxiv-2602.21275».exists_infinite_set_half_noThreeCollinear_not_finite_union`,
  `Papers.«arxiv-2602.21275».exists_infinite_set_half_noThreeCollinear_not_finite_partition`: Main
  Theorem.

## Source correspondence

* `main_single_clean3.tex`:
  - Section 2, line 310 (Property 1): `Papers.«arxiv-2602.21275».HasHalfNoThreeCollinear`,
    `Papers.«arxiv-2602.21275».pairPointSet_half_noThreeCollinear`,
    `Papers.«arxiv-2602.21275».finPairPointSet_hasHalfNoThreeCollinear`.
  - Section 2, line 312 (Property 2): `Papers.«arxiv-2602.21275».pairPointSet_not_finite_cover`,
    `Papers.«arxiv-2602.21275».pairPointSet_not_finite_union`,
    `Papers.«arxiv-2602.21275».pairPointSet_not_finite_partition`.
  - Section 1, Theorem (`\label{thm:main}`, lines 240–246):
    `Papers.«arxiv-2602.21275».exists_infinite_set_half_noThreeCollinear_not_finite_union`,
    `Papers.«arxiv-2602.21275».exists_infinite_set_half_noThreeCollinear_not_finite_partition`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_21275

/-! ### Section 1: Half-Size No-Three-Collinear Property and Property 1 -/

section HalfNoThreeCollinear

/-- A finite planar set `S` satisfies `HasHalfNoThreeCollinear S` if every subset `P ⊆ S` contains
a subset `P' ⊆ P` of size at least `|P| / 2` with no three collinear points. -/
def HasHalfNoThreeCollinear (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ P ⊆ S, ∃ P' ⊆ P, (P.card : ℝ) / 2 ≤ (P'.card : ℝ) ∧
    NoThreeCollinear ℝ (P' : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `Papers.«arxiv-2602.21275».HasHalfNoThreeCollinear`. -/
theorem hasHalfNoThreeCollinear_def (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    HasHalfNoThreeCollinear S ↔
      ∀ P ⊆ S, ∃ P' ⊆ P, (P.card : ℝ) / 2 ≤ (P'.card : ℝ) ∧
        NoThreeCollinear ℝ (P' : Set (EuclideanSpace ℝ (Fin 2))) :=
  Iff.rfl

@[simp, grind =]
theorem hasHalfNoThreeCollinear_iff {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    HasHalfNoThreeCollinear S ↔
      ∀ P ⊆ S, ∃ P' ⊆ P, (P.card : ℝ) / 2 ≤ (P'.card : ℝ) ∧
        NoThreeCollinear ℝ (P' : Set (EuclideanSpace ℝ (Fin 2))) :=
  Iff.rfl

/-- Natural-number characterization of `Papers.«arxiv-2602.21275».HasHalfNoThreeCollinear`. -/
theorem hasHalfNoThreeCollinear_iff_nat {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    HasHalfNoThreeCollinear S ↔
      ∀ P ⊆ S, ∃ P' ⊆ P, P.card ≤ 2 * P'.card ∧
        NoThreeCollinear ℝ (P' : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [hasHalfNoThreeCollinear_iff]
  refine forall₂_congr fun P _ ↦ exists_congr fun P' ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  constructor
  · intro h
    have hR : (P.card : ℝ) ≤ ((2 * P'.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  · intro h
    have hR : (P.card : ℝ) ≤ 2 * (P'.card : ℝ) := by
      exact_mod_cast h
    linarith

/-- `HasHalfNoThreeCollinear` is downward closed under subset inclusion. -/
theorem hasHalfNoThreeCollinear_mono {S T : Finset (EuclideanSpace ℝ (Fin 2))}
    (hST : S ⊆ T) (hT : HasHalfNoThreeCollinear T) : HasHalfNoThreeCollinear S :=
  fun P hPS ↦ hT P (hPS.trans hST)

/-- Every finite subset `P` of `pairPointSet t` (for `ℚ`-algebraically independent `t : ℕ → ℝ`)
contains a subset `P' ⊆ P` with `|P| / 2 ≤ |P'|` and no three collinear points. -/
theorem pairPointSet_half_noThreeCollinear {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ pairPointSet t) :
    ∃ P' ⊆ P, (P.card : ℝ) / 2 ≤ (P'.card : ℝ) ∧
      NoThreeCollinear ℝ (P' : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let toSym2 (p : P) : Sym2 ℕ :=
    Classical.choose (mem_pairPointSet_iff_sym2.mp (hP p.2))
  have htoSym2_diag : ∀ p : P, ¬ (toSym2 p).IsDiag := fun p ↦
    (Classical.choose_spec (mem_pairPointSet_iff_sym2.mp (hP p.2))).1
  have htoSym2_eq : ∀ p : P, pairSym2 t (toSym2 p) = p.1 := fun p ↦
    (Classical.choose_spec (mem_pairPointSet_iff_sym2.mp (hP p.2))).2
  have htoSym2_inj : Function.Injective toSym2 := by
    intro p q hpq
    apply Subtype.ext
    rw [← htoSym2_eq p, ← htoSym2_eq q, hpq]
  let E : Finset (Sym2 ℕ) := P.attach.image toSym2
  have hE_card : E.card = P.card := by
    rw [Finset.card_image_of_injective _ htoSym2_inj, Finset.card_attach]
  have hE_diag : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp he
    exact htoSym2_diag p
  have hE_mem : ∀ e ∈ E, pairSym2 t e ∈ P := by
    intro e he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp he
    rw [htoSym2_eq p]
    exact p.2
  let V : Finset ℕ := E.biUnion Sym2.toFinset
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ s(u.1, v.1) ∈ E
      symm := ⟨fun _ _ ⟨hne, he⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hG_card : G.edgeFinset.card = E.card := by
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        simpa using he.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hE_diag s(a, b) he
        have ha : a ∈ V := Finset.mem_biUnion.mpr ⟨s(a, b), he, by simp⟩
        have hb : b ∈ V := Finset.mem_biUnion.mpr ⟨s(a, b), he, by simp⟩
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨fun h ↦ hab (congrArg Subtype.val h), he⟩
  obtain ⟨H, _, hHG, hHbip, hHcard⟩ :=
    SimpleGraph.exists_isBipartite_le_two_mul_card_edgeFinset_ge G
  have hH_mem_E : ∀ e ∈ H.edgeFinset, e.map Subtype.val ∈ E := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact (hHG he).2
  let P' : Finset (EuclideanSpace ℝ (Fin 2)) :=
    H.edgeFinset.image fun e ↦ pairSym2 t (e.map Subtype.val)
  have hP'_sub : P' ⊆ P := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact hE_mem _ (hH_mem_E e he)
  have hP'_card : P'.card = H.edgeFinset.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
    have hd₁ : ¬ (e₁.map Subtype.val).IsDiag := hE_diag _ (hH_mem_E e₁ he₁)
    have hd₂ : ¬ (e₂.map Subtype.val).IsDiag := hE_diag _ (hH_mem_E e₂ he₂)
    exact Sym2.map.injective Subtype.val_injective
      (pairSym2_injOn_not_isDiag ht hd₁ hd₂ heq)
  have hcard_le : P.card ≤ 2 * P'.card := by
    rw [← hE_card, ← hG_card, hP'_card]
    exact hHcard
  have hcard_real : (P.card : ℝ) / 2 ≤ (P'.card : ℝ) := by
    have hR : (P.card : ℝ) ≤ 2 * (P'.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  refine ⟨P', hP'_sub, hcard_real, ?_⟩
  rw [noThreeCollinear_iff]
  intro p₁ p₂ p₃ hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃ hcol
  obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
  obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
  obtain ⟨e₃', he₃', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₃)
  let e₁ : Sym2 ℕ := e₁'.map Subtype.val
  let e₂ : Sym2 ℕ := e₂'.map Subtype.val
  let e₃ : Sym2 ℕ := e₃'.map Subtype.val
  have hd₁ : ¬ e₁.IsDiag := hE_diag _ (hH_mem_E e₁' he₁')
  have hd₂ : ¬ e₂.IsDiag := hE_diag _ (hH_mem_E e₂' he₂')
  have hd₃ : ¬ e₃.IsDiag := hE_diag _ (hH_mem_E e₃' he₃')
  have h₁₂' : e₁ ≠ e₂ := fun h ↦ h₁₂ (by simp [e₁, e₂, h])
  have h₁₃' : e₁ ≠ e₃ := fun h ↦ h₁₃ (by simp [e₁, e₃, h])
  have h₂₃' : e₂ ≠ e₃ := fun h ↦ h₂₃ (by simp [e₂, e₃, h])
  obtain ⟨i, j, k, hij, hjk, hik, hm₁, hm₂, hm₃⟩ :=
    exists_triangle_of_collinear_pairSym2_triple ht hd₁ hd₂ hd₃ h₁₂' h₁₃' h₂₃' hcol
  have hT_sub : ({e₁, e₂, e₃} : Finset (Sym2 ℕ)) ⊆ {s(i, j), s(j, k), s(i, k)} := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hT_card : ({e₁, e₂, e₃} : Finset (Sym2 ℕ)).card = 3 :=
    Finset.card_eq_three.mpr ⟨e₁, e₂, e₃, h₁₂', h₁₃', h₂₃', rfl⟩
  have hU_card : ({s(i, j), s(j, k), s(i, k)} : Finset (Sym2 ℕ)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
  have hTU : ({e₁, e₂, e₃} : Finset (Sym2 ℕ)) = {s(i, j), s(j, k), s(i, k)} :=
    Finset.eq_of_subset_of_card_le hT_sub (by omega)
  have hH_adj : ∀ {a b : ℕ}, a ≠ b → s(a, b) ∈ ({e₁, e₂, e₃} : Finset (Sym2 ℕ)) →
      ∃ (ha : a ∈ V) (hb : b ∈ V), H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b _ hab_mem
    have hex : ∃ e' ∈ H.edgeFinset, e'.map Subtype.val = s(a, b) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hab_mem
      rcases hab_mem with h | h | h
      · exact ⟨e₁', he₁', h.symm⟩
      · exact ⟨e₂', he₂', h.symm⟩
      · exact ⟨e₃', he₃', h.symm⟩
    obtain ⟨e', he', he'map⟩ := hex
    rw [SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he'
      simp only [Sym2.map_mk, Sym2.eq_iff] at he'map
      rcases he'map with ⟨hua, hvb⟩ | ⟨hub, hva⟩
      · refine ⟨hua ▸ u.2, hvb ▸ v.2, ?_⟩
        convert he' using 1
        · exact Subtype.ext hua.symm
        · exact Subtype.ext hvb.symm
      · refine ⟨hva ▸ v.2, hub ▸ u.2, ?_⟩
        convert he'.symm using 1
        · exact Subtype.ext hva.symm
        · exact Subtype.ext hub.symm
  obtain ⟨hi, hj, huv⟩ := hH_adj hij (hTU ▸ by simp)
  obtain ⟨hj', hk, hvw⟩ := hH_adj hjk (hTU ▸ by simp)
  obtain ⟨hi', hk', huw⟩ := hH_adj hik (hTU ▸ by simp)
  have hcl : H.IsNClique 3 ({⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩} : Finset V) :=
    (SimpleGraph.is3Clique_triple_iff (G := H)).mpr ⟨huv, huw, hvw⟩
  exact hHbip.cliqueFree (by decide : 2 < 3) _ hcl

/-- For every `ℚ`-algebraically independent sequence `t : ℕ → ℝ` and every `N : ℕ`, the finite
pair-point set `finPairPointSet t N` satisfies `HasHalfNoThreeCollinear`. -/
theorem finPairPointSet_hasHalfNoThreeCollinear {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    (N : ℕ) : HasHalfNoThreeCollinear (finPairPointSet t N) := by
  rw [hasHalfNoThreeCollinear_iff]
  intro P hPN
  exact pairPointSet_half_noThreeCollinear ht P
    ((Finset.coe_subset.mpr hPN).trans (finPairPointSet_subset_pairPointSet t N))

end HalfNoThreeCollinear

/-! ### Section 2: Property 2 (Ramsey Non-Partitionability) and Non-Degenerate Witnesses -/

section RamseyNonPartitionability

/-- Any pair-point `pairPoint t x.1 y.1` with distinct indices `x ≠ y` in `Fin N` belongs to
`finPairPointSet t N`. -/
theorem mem_finPairPointSet_of_ne {t : ℕ → ℝ} {N : ℕ} {x y : Fin N} (hxy : x ≠ y) :
    pairPoint t x.1 y.1 ∈ finPairPointSet t N := by
  classical
  rw [finPairPointSet_def, Finset.mem_image]
  have hne : x.1 ≠ y.1 := Fin.val_ne_of_ne hxy
  rcases hne.lt_or_gt with hlt | hlt
  · refine ⟨(x.1, y.1), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ?_, hlt⟩, rfl⟩
    exact ⟨Finset.mem_range.mpr x.isLt, Finset.mem_range.mpr y.isLt, hne⟩
  · refine ⟨(y.1, x.1), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ?_, hlt⟩,
      pairPoint_symm t y.1 x.1⟩
    exact ⟨Finset.mem_range.mpr y.isLt, Finset.mem_range.mpr x.isLt, hne.symm⟩

/-- Unconditional non-degenerate witness showing that `HasHalfNoThreeCollinear` is jointly
inhabited by a finite set of cardinality at least `2` that is not itself `NoThreeCollinear`. -/
theorem exists_nondegenerate_hasHalfNoThreeCollinear :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      2 ≤ S.card ∧ HasHalfNoThreeCollinear S ∧
        ¬ NoThreeCollinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨t, ht⟩ := exists_nat_real
  refine ⟨finPairPointSet t 4, ?_, finPairPointSet_hasHalfNoThreeCollinear ht 4, ?_⟩
  · rw [card_finPairPointSet ht 4]
    decide
  · intro hncol
    have hp01 : pairPoint t 0 1 ∈ (finPairPointSet t 4 : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.mem_coe.mpr (mem_finPairPointSet_of_ne (by decide : (0 : Fin 4) ≠ 1))
    have hp12 : pairPoint t 1 2 ∈ (finPairPointSet t 4 : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.mem_coe.mpr (mem_finPairPointSet_of_ne (by decide : (1 : Fin 4) ≠ 2))
    have hp02 : pairPoint t 0 2 ∈ (finPairPointSet t 4 : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.mem_coe.mpr (mem_finPairPointSet_of_ne (by decide : (0 : Fin 4) ≠ 2))
    have hne01_12 : pairPoint t 0 1 ≠ pairPoint t 1 2 := by
      rw [ne_eq, pairPoint_eq_pairPoint_iff ht (by decide) (by decide), Sym2.eq_iff]
      decide
    have hne01_02 : pairPoint t 0 1 ≠ pairPoint t 0 2 := by
      rw [ne_eq, pairPoint_eq_pairPoint_iff ht (by decide) (by decide), Sym2.eq_iff]
      decide
    have hne12_02 : pairPoint t 1 2 ≠ pairPoint t 0 2 := by
      rw [ne_eq, pairPoint_eq_pairPoint_iff ht (by decide) (by decide), Sym2.eq_iff]
      decide
    exact (noThreeCollinear_iff.mp hncol) hp01 hp12 hp02 hne01_12 hne01_02 hne12_02
      (collinear_pairPoint_triangle t 0 1 2)

/-- For every `k : ℕ`, there exists a finite planar set `S` of exact cardinality `k` satisfying
`HasHalfNoThreeCollinear S`. -/
theorem exists_finset_card_eq_hasHalfNoThreeCollinear (k : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ HasHalfNoThreeCollinear S := by
  obtain ⟨t, ht⟩ := exists_nat_real
  have hk_le : k ≤ (finPairPointSet t (k + 2)).card := by
    rw [card_finPairPointSet ht (k + 2), Nat.choose_two_right]
    have hprod : 2 * k ≤ (k + 2) * (k + 2 - 1) := by
      have h1 : k + 2 - 1 = k + 1 := by omega
      rw [h1]
      nlinarith
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk_le
  exact ⟨S, hS_card, hasHalfNoThreeCollinear_mono hS_sub
    (finPairPointSet_hasHalfNoThreeCollinear ht (k + 2))⟩

/-- A finite covering of `finPairPointSet t N` by `m` sets with no three collinear points rules out
the `m`-color triangle edge-Ramsey property for `K_N`. -/
theorem not_isEdgeRamsey_of_finPairPointSet_cover {t : ℕ → ℝ}
    (ht : AlgebraicIndependent ℚ t) {N m : ℕ} {B : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (hcov : (finPairPointSet t N : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ i, B i)
    (hB : ∀ i, NoThreeCollinear ℝ (B i)) :
    ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin m ↦ (⊤ : SimpleGraph (Fin 3))) := by
  classical
  intro hR
  let pt (e : (⊤ : SimpleGraph (Fin N)).edgeSet) : EuclideanSpace ℝ (Fin 2) :=
    pairSym2 t (e.1.map Fin.val)
  have hpt_mem : ∀ e : (⊤ : SimpleGraph (Fin N)).edgeSet, pt e ∈ ⋃ i, B i := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
      dsimp only [pt]
      rw [Sym2.map_mk, pairSym2_mk]
      exact hcov (Finset.mem_coe.mpr (mem_finPairPointSet_of_ne he))
  let C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin m) := fun e ↦
    Classical.choose (Set.mem_iUnion.mp (hpt_mem e))
  have hC_mem : ∀ {x y : Fin N} (hxy : x ≠ y),
      pairPoint t x.1 y.1 ∈ B (C ⟨s(x, y), hxy⟩) := by
    intro x y hxy
    have heq : pt ⟨s(x, y), hxy⟩ = pairPoint t x.1 y.1 := by
      dsimp only [pt]
      rw [Sym2.map_mk, pairSym2_mk]
    exact heq ▸ Classical.choose_spec (Set.mem_iUnion.mp (hpt_mem ⟨s(x, y), hxy⟩))
  obtain ⟨c, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp hR C
  let a : ℕ := (f 0).1
  let b : ℕ := (f 1).1
  let d : ℕ := (f 2).1
  have hab : a ≠ b := Fin.val_ne_of_ne (f.injective.ne (by decide))
  have had : a ≠ d := Fin.val_ne_of_ne (f.injective.ne (by decide))
  have hbd : b ≠ d := Fin.val_ne_of_ne (f.injective.ne (by decide))
  have hadj01 :=
    (SimpleGraph.TopEdgeLabeling.labelGraph_adj (C := C) (k := c) (f 0) (f 1)).mp
      (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1))
  have hadj12 :=
    (SimpleGraph.TopEdgeLabeling.labelGraph_adj (C := C) (k := c) (f 1) (f 2)).mp
      (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2))
  have hadj02 :=
    (SimpleGraph.TopEdgeLabeling.labelGraph_adj (C := C) (k := c) (f 0) (f 2)).mp
      (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2))
  obtain ⟨h01, hc01⟩ := hadj01
  obtain ⟨h12, hc12⟩ := hadj12
  obtain ⟨h02, hc02⟩ := hadj02
  rw [SimpleGraph.EdgeLabeling.get_eq] at hc01 hc12 hc02
  have hp01 : pairPoint t a b ∈ B c := by simpa [a, b, hc01] using hC_mem h01
  have hp12 : pairPoint t b d ∈ B c := by simpa [b, d, hc12] using hC_mem h12
  have hp02 : pairPoint t a d ∈ B c := by simpa [a, d, hc02] using hC_mem h02
  have hne1 : pairPoint t a b ≠ pairPoint t b d := by
    rw [ne_eq, pairPoint_eq_pairPoint_iff ht hab hbd, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hab h1
    · exact had h1
  have hne2 : pairPoint t a b ≠ pairPoint t a d := by
    rw [ne_eq, pairPoint_eq_pairPoint_iff ht hab had, Sym2.eq_iff]
    rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact hbd h2
    · exact had h1
  have hne3 : pairPoint t b d ≠ pairPoint t a d := by
    rw [ne_eq, pairPoint_eq_pairPoint_iff ht hbd had, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hab h1.symm
    · exact hbd h1
  exact (noThreeCollinear_iff.mp (hB c)) hp01 hp12 hp02 hne1 hne2 hne3
    (collinear_pairPoint_triangle t a b d)

/-- For a `ℚ`-algebraically independent sequence `t : ℕ → ℝ`, `pairPointSet t` cannot be covered
by finitely many sets each having no three collinear points. -/
theorem pairPointSet_not_finite_cover {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t) :
    ¬ ∃ (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
      pairPointSet t ⊆ (⋃ i, B i) ∧ ∀ i, NoThreeCollinear ℝ (B i) := by
  rintro ⟨m, B, hcov, hB⟩
  let N : ℕ := SimpleGraph.multicolorCliqueRamsey (fun _ : Fin m ↦ 3)
  have hcovN : (finPairPointSet t N : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ i, B i :=
    (finPairPointSet_subset_pairPointSet t N).trans hcov
  exact not_isEdgeRamsey_of_finPairPointSet_cover ht hcovN hB
    (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin m ↦ 3))

/-- For a `ℚ`-algebraically independent sequence `t : ℕ → ℝ`, every finite union decomposition of
`pairPointSet t` contains a piece with three collinear points. -/
theorem pairPointSet_not_finite_union {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (hun : pairPointSet t = ⋃ i, B i) :
    ∃ i, ¬ NoThreeCollinear ℝ (B i) := by
  by_contra h
  push Not at h
  exact pairPointSet_not_finite_cover ht ⟨m, B, hun.subset, h⟩

/-- For a `ℚ`-algebraically independent sequence `t : ℕ → ℝ`, `pairPointSet t` cannot be
partitioned into finitely many pairwise disjoint sets each having no three collinear points. -/
theorem pairPointSet_not_finite_partition {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t) :
    ¬ ∃ (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
      Pairwise (Function.onFun Disjoint B) ∧ pairPointSet t = ⋃ i, B i ∧
        ∀ i, NoThreeCollinear ℝ (B i) := by
  rintro ⟨m, B, _, hun, hB⟩
  exact pairPointSet_not_finite_cover ht ⟨m, B, hun.subset, hB⟩

end RamseyNonPartitionability

/-! ### Section 3: Main Theorem -/

section MainTheorem

/-- There exists an infinite subset `A` of `EuclideanSpace ℝ (Fin 2)` such that every finite
subset `P ⊆ A` has a subset `P' ⊆ P` of size at least `|P| / 2` with no three collinear points,
yet `A` cannot be written as a finite union of `NoThreeCollinear` sets. -/
theorem exists_infinite_set_half_noThreeCollinear_not_finite_union :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)), A.Infinite ∧
      (∀ P : Finset (EuclideanSpace ℝ (Fin 2)), (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A →
        ∃ P' ⊆ P, (P.card : ℝ) / 2 ≤ (P'.card : ℝ) ∧
          NoThreeCollinear ℝ (P' : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
        A = ⋃ i, B i → ∃ i, ¬ NoThreeCollinear ℝ (B i)) := by
  obtain ⟨t, ht⟩ := exists_nat_real
  exact ⟨pairPointSet t, pairPointSet_infinite ht, pairPointSet_half_noThreeCollinear ht,
    pairPointSet_not_finite_union ht⟩

/-- Partition form with explicit subset cardinality `n`: there exists an infinite subset `A` of
`EuclideanSpace ℝ (Fin 2)` such that every `n`-point subset `P ⊆ A` has a `NoThreeCollinear`
subset `P' ⊆ P` of size at least `n / 2`, yet every finite partition of `A` contains a piece with
three collinear points. -/
theorem exists_infinite_set_half_noThreeCollinear_not_finite_partition :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)), A.Infinite ∧
      (∀ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A → P.card = n →
        ∃ P' ⊆ P, (n : ℝ) / 2 ≤ (P'.card : ℝ) ∧
          NoThreeCollinear ℝ (P' : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
        Pairwise (Function.onFun Disjoint B) →
        A = ⋃ i, B i → ∃ i, ¬ NoThreeCollinear ℝ (B i)) := by
  obtain ⟨A, hinf, hhalf, hnot⟩ := exists_infinite_set_half_noThreeCollinear_not_finite_union
  refine ⟨A, hinf, fun n P hPA hcard ↦ ?_, fun m B _ hun ↦ hnot m B hun⟩
  subst hcard
  exact hhalf P hPA

end MainTheorem

end Papers.arxiv_2602_21275
