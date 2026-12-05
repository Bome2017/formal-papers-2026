module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štefan Gyürki, "An infinite family of
   intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure",
   arXiv:2609.25282, https://arxiv.org/abs/2609.25282v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25282.Defs

import PaperLib.Combinatorics.AssociationScheme.RankFiveComm

/-!
# Rank-Six Lower Bound, Doubly Regular Tournaments, and the Doubling Construction

Formalizes Sections 2.3, 2.4, and 3.1 of Štefan Gyürki, *"An infinite family of intransitive
directed strongly regular graphs with rank 6 Weisfeiler--Leman closure"* (`arXiv:2609.25282`) on top
of `PaperLib.Combinatorics.Digraph.DoublyRegularTournament` and
`PaperLib.Combinatorics.AssociationScheme.RankFiveComm`:

1. **Rank-six and noncommutativity lower bound for proper DSRG mergings (`prop:rankSix` /
   `\label{ranksix}`)**:
   `not_isCommAssociationScheme_of_properDSRG_merging`, `six_le_card_of_properDSRG_merging`, and
   `nontrivial_merging_of_properDSRG`.
2. **Doubly regular tournaments (`Section 2.4`)**:
   uses canonical `Digraph.IsDoublyRegularTournament` and bridges the paper's four matrix
   equations over `ℝ` (`isDoublyRegularTournament_iff_matrix_eq`) and the DSRG parameter bridge
   (`isDSRGWith_of_isDoublyRegularTournament`).
3. **The doubling construction (`Section 3.1`, Lemma `\label{thm:doubling}`)**:
   layer-swap isomorphism `paperDoublingIsoDoublingDigraph : (paperDoublingDigraph T).Iso
   (doublingDigraph T).reverse` (`(x, i) ↦ (x, 1 - i)`), looplessness
   `isLoopless_paperDoublingDigraph`, block adjacency matrix `adjMatrix_paperDoublingDigraph`
   (`twoLayerBlock B Bᵀ B Bᵀ`), quadratic identity `adjMatrix_paperDoublingDigraph_sq_add`
   (`A^2 + A = (2q + 1) • J`), and proper DSRG parameters `isDSRGWith_paperDoublingDigraph` and
   `isProperDSRGWith_paperDoublingDigraph`.

## Main declarations

- `Papers.arxiv_2609_25282.not_isCommAssociationScheme_of_properDSRG_merging`
- `Papers.arxiv_2609_25282.six_le_card_of_properDSRG_merging`
- `Papers.arxiv_2609_25282.nontrivial_merging_of_properDSRG`
- `Papers.arxiv_2609_25282.isDSRGWith_of_isDoublyRegularTournament`
- `Papers.arxiv_2609_25282.isDoublyRegularTournament_iff_matrix_eq`
- `Papers.arxiv_2609_25282.paperDoublingIsoDoublingDigraph`
- `Papers.arxiv_2609_25282.isLoopless_paperDoublingDigraph`
- `Papers.arxiv_2609_25282.adjMatrix_paperDoublingDigraph`
- `Papers.arxiv_2609_25282.adjMatrix_paperDoublingDigraph_sq_add`
- `Papers.arxiv_2609_25282.isDSRGWith_paperDoublingDigraph`
- `Papers.arxiv_2609_25282.isProperDSRGWith_paperDoublingDigraph`

## Source correspondence

- `MScript35.tex` (`arXiv:2609.25282`):
  - Proposition `\label{ranksix}` (lines 234--239):
    `not_isCommAssociationScheme_of_properDSRG_merging`, `six_le_card_of_properDSRG_merging`,
    `nontrivial_merging_of_properDSRG`.
  - Section 2.4 (lines 296--312): `Digraph.IsDoublyRegularTournament`,
    `isDoublyRegularTournament_iff_matrix_eq`, `isDSRGWith_of_isDoublyRegularTournament`.
  - Section 3.1 & Lemma `\label{thm:doubling}` (lines 323--347): `paperDoublingIsoDoublingDigraph`,
    `isLoopless_paperDoublingDigraph`, `adjMatrix_paperDoublingDigraph`,
    `adjMatrix_paperDoublingDigraph_sq_add`, `isDSRGWith_paperDoublingDigraph`,
    `isProperDSRGWith_paperDoublingDigraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25282

open AssociationScheme Digraph Finset Function
open scoped Matrix

/-! ### 1. Rank-Six and Noncommutativity Lower Bound -/

section RankSixLowerBound

private lemma adjMatrix_mem_boseMesnerSubalgebra_of_sum {X I : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A)
    {D : Digraph X} {S : Finset I} (hS : D.adjMatrix ℂ = ∑ i ∈ S, A i) :
    D.adjMatrix ℂ ∈ hA.boseMesnerSubalgebra := by
  classical
  rw [hA.mem_boseMesnerSubalgebra_iff]
  refine ⟨fun i ↦ if i ∈ S then 1 else 0, ?_⟩
  rw [hS]
  simp [Finset.sum_ite_mem]

/-- If a proper DSRG `D` is obtained as a merging `D.adjMatrix ℂ = ∑ i ∈ S, A i` in an
association scheme `(A_i)_{i ∈ I}`, then the association scheme is noncommutative
(`MScript35.tex` lines 234--239). -/
theorem not_isCommAssociationScheme_of_properDSRG_merging {X I : Type*} [Fintype X]
    [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A)
    {D : Digraph X} {v k t l μ : ℕ} (hD : D.IsProperDSRGWith v k t l μ)
    {S : Finset I} (hS : D.adjMatrix ℂ = ∑ i ∈ S, A i) :
    ¬ IsCommAssociationScheme i₀ A :=
  hA.not_isCommAssociationScheme_of_dsrg hD.isDSRGWith.isLoopless
    (adjMatrix_mem_boseMesnerSubalgebra_of_sum hA hS) hD.t_pos hD.t_lt_k
    (hD.isDSRGWith.adjMatrix_mul_allOnes ℝ) (hD.isDSRGWith.allOnes_mul_adjMatrix ℝ)
    (hD.isDSRGWith.adjMatrix_sq ℝ)

/-- If a proper DSRG `D` is obtained as a merging `D.adjMatrix ℂ = ∑ i ∈ S, A i` in an
association scheme `(A_i)_{i ∈ I}`, then the scheme has rank at least `6`
(`MScript35.tex` lines 234--239). -/
theorem six_le_card_of_properDSRG_merging {X I : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A)
    {D : Digraph X} {v k t l μ : ℕ} (hD : D.IsProperDSRGWith v k t l μ)
    {S : Finset I} (hS : D.adjMatrix ℂ = ∑ i ∈ S, A i) :
    6 ≤ Fintype.card I :=
  hA.six_le_card_of_dsrg hD.isDSRGWith.isLoopless
    (adjMatrix_mem_boseMesnerSubalgebra_of_sum hA hS) hD.t_pos hD.t_lt_k
    (hD.isDSRGWith.adjMatrix_mul_allOnes ℝ) (hD.isDSRGWith.allOnes_mul_adjMatrix ℝ)
    (hD.isDSRGWith.adjMatrix_sq ℝ)

/-- Any merging `D.adjMatrix ℂ = ∑ i ∈ S, A i` of a proper DSRG in an association scheme
uses a nontrivial proper nonempty subset `S` (`S.Nonempty ∧ S ≠ Finset.univ`). -/
theorem nontrivial_merging_of_properDSRG {X I : Type*} [Fintype X] [DecidableEq X]
    [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A)
    {D : Digraph X} {v k t l μ : ℕ} (hD : D.IsProperDSRGWith v k t l μ)
    {S : Finset I} (hS : D.adjMatrix ℂ = ∑ i ∈ S, A i) :
    S.Nonempty ∧ S ≠ Finset.univ := by
  classical
  obtain ⟨x₀⟩ := hA.nonempty_vertex
  have hi₀ : i₀ ∉ S := by
    intro hmem
    have hdiag : D.adjMatrix ℂ x₀ x₀ = (∑ i ∈ S, A i) x₀ x₀ := by rw [hS]
    have hsplit :=
      Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hmem) (f := fun i ↦ A i x₀ x₀)
    rw [Finset.sum_singleton] at hsplit
    rw [Digraph.adjMatrix_apply_of_not_adj (hD.isDSRGWith.isLoopless x₀), Matrix.sum_apply,
      ← hsplit, add_comm, hA.apply_i₀, Matrix.one_apply_eq] at hdiag
    have hnonneg : ∀ i ∈ S \ {i₀}, 0 ≤ (A i x₀ x₀).re := fun i _ ↦ by
      by_cases h0 : A i x₀ x₀ = 0
      · simp [h0]
      · have h1 : A i x₀ x₀ = 1 := Or.resolve_left (hA.isZeroOneMatrix i x₀ x₀) h0
        simp [h1]
    have hre := congr_arg Complex.re hdiag
    simp only [Complex.zero_re, Complex.add_re, Complex.one_re, Complex.re_sum] at hre
    linarith [Finset.sum_nonneg hnonneg]
  refine ⟨?_, fun huniv ↦ hi₀ (huniv ▸ Finset.mem_univ i₀)⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  rw [hempty, Finset.sum_empty] at hS
  have hrow := hD.isDSRGWith.adjMatrix_mul_allOnes ℂ
  rw [hS, Matrix.zero_mul] at hrow
  have h0 := congr_fun (congr_fun hrow x₀) x₀
  simp only [Matrix.zero_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul, mul_one] at h0
  exact Nat.ne_of_gt hD.k_pos (Nat.cast_eq_zero.mp h0.symm)

end RankSixLowerBound

/-! ### 2. Doubly Regular Tournaments (`Section 2.4`) -/

section DoublyRegularTournament

/-- Every doubly regular tournament with parameter `q` is a DSRG with parameters
`(4q + 3, 2q + 1, 0, q, q + 1)` (`MScript35.tex` lines 310--311). -/
theorem isDSRGWith_of_isDoublyRegularTournament {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : T.IsDoublyRegularTournament q) :
    T.IsDSRGWith (4 * q + 3) (2 * q + 1) 0 q (q + 1) :=
  h.isDSRGWith

/-- Matrix equation characterization of doubly regular tournaments over `ℝ`
(`MScript35.tex` lines 302--309), bridged from `Digraph.isDoublyRegularTournament_iff_matrix_eq`. -/
theorem isDoublyRegularTournament_iff_matrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : Digraph V) (q : ℕ) :
    T.IsDoublyRegularTournament q ↔
      Nonempty V ∧
        T.adjMatrix ℝ * allOnes V ℝ = ((2 * q + 1 : ℕ) : ℝ) • allOnes V ℝ ∧
        allOnes V ℝ * T.adjMatrix ℝ = ((2 * q + 1 : ℕ) : ℝ) • allOnes V ℝ ∧
        T.adjMatrix ℝ + (T.adjMatrix ℝ)ᵀ = allOnes V ℝ - 1 ∧
        T.adjMatrix ℝ * (T.adjMatrix ℝ)ᵀ =
          ((q + 1 : ℕ) : ℝ) • (1 : Matrix V V ℝ) + (q : ℝ) • allOnes V ℝ ∧
        (T.adjMatrix ℝ)ᵀ * T.adjMatrix ℝ =
          ((q + 1 : ℕ) : ℝ) • (1 : Matrix V V ℝ) + (q : ℝ) • allOnes V ℝ ∧
        T.adjMatrix ℝ * T.adjMatrix ℝ =
          (q : ℝ) • T.adjMatrix ℝ + ((q + 1 : ℕ) : ℝ) • (T.adjMatrix ℝ)ᵀ := by
  refine ⟨fun h ↦ ⟨h.nonempty, h.adjMatrix_mul_allOnes ℝ, h.allOnes_mul_adjMatrix ℝ,
    h.adjMatrix_add_transpose ℝ, h.adjMatrix_mul_transpose ℝ, h.transpose_mul_adjMatrix ℝ,
    h.adjMatrix_sq ℝ⟩, ?_⟩
  rintro ⟨hne, _, _, hadd, hBBt, _, _⟩
  exact (Digraph.isDoublyRegularTournament_iff_matrix_eq ℝ).mpr ⟨hne, hadd, hBBt⟩

end DoublyRegularTournament

/-! ### 3. The Doubling Construction (`Section 3.1`, Lemma `\label{thm:doubling}`) -/

section PaperDoublingConstruction

/-- Layer-swap isomorphism `(x, i) ↦ (x, 1 - i)` between `paperDoublingDigraph T` (column-block
convention `[[B, Bᵀ], [B, Bᵀ]]`) and `(doublingDigraph T).reverse` (the converse of Duval's
row-block convention `[[B, B], [Bᵀ, Bᵀ]]`). -/
@[expose] def paperDoublingIsoDoublingDigraph {V : Type*} (T : Digraph V) :
    (paperDoublingDigraph T).Iso (doublingDigraph T).reverse where
  toFun p := (p.1, 1 - p.2)
  invFun p := (p.1, 1 - p.2)
  left_inv := fun ⟨x, i⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun ⟨x, i⟩ ↦ by fin_cases i <;> rfl
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨x, i⟩; rcases q with ⟨y, j⟩
    fin_cases j <;> simp

lemma paperDoublingIsoDoublingDigraph_def {V : Type*} (T : Digraph V) :
    paperDoublingIsoDoublingDigraph T =
      { toFun := fun p ↦ (p.1, 1 - p.2)
        invFun := fun p ↦ (p.1, 1 - p.2)
        left_inv := fun ⟨x, i⟩ ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨x, i⟩ ↦ by fin_cases i <;> rfl
        map_rel_iff' := fun {p q} ↦ by
          rcases p with ⟨x, i⟩; rcases q with ⟨y, j⟩
          fin_cases j <;> simp } := rfl

@[simp] theorem paperDoublingIsoDoublingDigraph_apply {V : Type*} (T : Digraph V)
    (x : V) (i : Fin 2) :
    paperDoublingIsoDoublingDigraph T (x, i) = (x, 1 - i) := rfl

@[simp] theorem paperDoublingIsoDoublingDigraph_symm_apply {V : Type*} (T : Digraph V)
    (x : V) (i : Fin 2) :
    (paperDoublingIsoDoublingDigraph T).symm (x, i) = (x, 1 - i) := rfl

/-- The doubling digraph `paperDoublingDigraph T` of a loopless digraph `T` is loopless. -/
theorem isLoopless_paperDoublingDigraph {V : Type*} {T : Digraph V} (h : T.IsLoopless) :
    (paperDoublingDigraph T).IsLoopless :=
  (paperDoublingIsoDoublingDigraph T).isLoopless_iff.mpr
    (isLoopless_reverse_iff.mpr (isLoopless_doublingDigraph h))

/-- The adjacency matrix of `paperDoublingDigraph T` is the `2 × 2` block matrix
`twoLayerBlock B Bᵀ B Bᵀ = [[B, Bᵀ], [B, Bᵀ]]` (`MScript35.tex` lines 330--335), where
`B = T.adjMatrix R`. -/
theorem adjMatrix_paperDoublingDigraph {V : Type*} (T : Digraph V) (R : Type*)
    [Zero R] [One R] :
    (paperDoublingDigraph T).adjMatrix R =
      twoLayerBlock (T.adjMatrix R) (T.adjMatrix R)ᵀ (T.adjMatrix R) (T.adjMatrix R)ᵀ := by
  classical
  apply twoLayerBlock_ext <;> intro u v <;> simp [adjMatrix_apply]

/-- Quadratic identity `A^2 + A = (2q + 1) • J` for `paperDoublingDigraph T` when `T` is a
doubly regular tournament with parameter `q` (`MScript35.tex` line 346). -/
theorem adjMatrix_paperDoublingDigraph_sq_add {V : Type*} [Fintype V]
    {T : Digraph V} {q : ℕ} (h : T.IsDoublyRegularTournament q) (R : Type*) [Ring R] :
    (paperDoublingDigraph T).adjMatrix R * (paperDoublingDigraph T).adjMatrix R +
        (paperDoublingDigraph T).adjMatrix R =
      ((2 * q + 1 : ℕ) : R) • allOnes (V × Fin 2) R := by
  classical
  let A := T.adjMatrix R
  let J := allOnes V R
  have hsq : A * A = (q : R) • A + ((q + 1 : ℕ) : R) • Aᵀ := h.adjMatrix_sq R
  have hsqT : Aᵀ * Aᵀ = (q : R) • Aᵀ + ((q + 1 : ℕ) : R) • A := by
    simpa [A, adjMatrix_transpose] using h.reverse.adjMatrix_sq R
  have hAAT : A * Aᵀ = ((q + 1 : ℕ) : R) • (1 : Matrix V V R) + (q : R) • J :=
    h.adjMatrix_mul_transpose R
  have hATA : Aᵀ * A = ((q + 1 : ℕ) : R) • (1 : Matrix V V R) + (q : R) • J :=
    h.transpose_mul_adjMatrix R
  have hadd : A + Aᵀ = J - 1 := h.adjMatrix_add_transpose R
  have hstep : ∀ X : Matrix V V R,
      X = ((q + 1 : ℕ) : R) • (A + Aᵀ + 1) + (q : R) • J →
      X = ((2 * q + 1 : ℕ) : R) • J := fun X hX ↦ by
    rw [hX, hadd, sub_add_cancel]; ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    noncomm_ring
  have hCol0 : A * A + Aᵀ * A + A = ((2 * q + 1 : ℕ) : R) • J := hstep _ <| by
    rw [hsq, hATA]; ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    noncomm_ring
  have hCol1 : A * Aᵀ + Aᵀ * Aᵀ + Aᵀ = ((2 * q + 1 : ℕ) : R) • J := hstep _ <| by
    rw [hAAT, hsqT]; ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    noncomm_ring
  rw [adjMatrix_paperDoublingDigraph, twoLayerBlock_mul, twoLayerBlock_add, hCol0, hCol1,
    ← twoLayerBlock_smul, twoLayerBlock_allOnes]

/-- **Lemma `thm:doubling` (`MScript35.tex` lines 339--347)**: for any doubly regular tournament
`T` with parameter `q`, `paperDoublingDigraph T` is a DSRG with parameters
`(8q + 6, 4q + 2, 2q + 1, 2q, 2q + 1)`. -/
theorem isDSRGWith_paperDoublingDigraph {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : T.IsDoublyRegularTournament q) :
    (paperDoublingDigraph T).IsDSRGWith
      (8 * q + 6) (4 * q + 2) (2 * q + 1) (2 * q) (2 * q + 1) :=
  (PaperLib.Digraph.Iso.isDSRGWith_iff (paperDoublingIsoDoublingDigraph T)).mpr
    (PaperLib.Digraph.isDSRGWith_reverse_iff.mpr (isDSRGWith_doublingDigraph h))

/-- For any doubly regular tournament `T` with parameter `q`, `paperDoublingDigraph T` is a
proper DSRG with parameters `(8q + 6, 4q + 2, 2q + 1, 2q, 2q + 1)`. -/
theorem isProperDSRGWith_paperDoublingDigraph {V : Type*} [Fintype V] {T : Digraph V} {q : ℕ}
    (h : T.IsDoublyRegularTournament q) :
    (paperDoublingDigraph T).IsProperDSRGWith
      (8 * q + 6) (4 * q + 2) (2 * q + 1) (2 * q) (2 * q + 1) :=
  (PaperLib.Digraph.Iso.isProperDSRGWith_iff (paperDoublingIsoDoublingDigraph T)).mpr
    (PaperLib.Digraph.isProperDSRGWith_reverse_iff.mpr (isProperDSRGWith_doublingDigraph h))

end PaperDoublingConstruction

end Papers.arxiv_2609_25282
