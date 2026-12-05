module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hanxin Liu and Yisheng Song,
"New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks",
arXiv:2609.07227 (v1, 2026-09-07), https://arxiv.org/abs/2609.07227.
Original paper copyright (c) 2026 Hanxin Liu and Yisheng Song, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensor is implied. See README.md. -/

public import Papers.arxiv_2609_07227.DoublySimple

/-!
# Quadratic $K_{5t}$ Block Bounds for Limited Zarankiewicz Numbers and Biquadratic SOS Rank

This module formalizes Section 3 of Hanxin Liu and Yisheng Song, *New Bounds for Limited
Zarankiewicz Numbers from $K_{5t}$ Blocks* (`arXiv:2609.07227v1`, Section 3) unconditionally in
standard Lean axioms:

1. **Explicit $\mathbb{Z}_5$-block augmentation of $I(K_{5t})$**: on the partitioned vertex type
   `SimpleGraph.K5tVert t = Fin t × ZMod 5` of cardinality `5 * t`, we construct the `3 * t`
   within-block nondegenerate $2$-edges `SimpleGraph.k5tWithinEdges t`
   (`SimpleGraph.k5tWithinEdge1`, `SimpleGraph.k5tWithinEdge2`, `SimpleGraph.k5tWithinEdge3`) and
   the `20 * t.choose 2 = 10 * t * (t - 1)` cross-block nondegenerate $2$-edges
   `SimpleGraph.k5tCrossEdges t` (`SimpleGraph.k5tCrossEdgeF`, `SimpleGraph.k5tCrossEdgeH`), their
   disjoint union `SimpleGraph.k5tEdges2 t`, and the complete-incidence augmented bipartite graph
   `SimpleGraph.k5tAugGraph t`.
2. **Admissibility and exact SOS rank**: for every `t : ℕ`, we prove simplicity
   (`SimpleGraph.isSimple_k5tAugGraph`), absence of generalized $C_4$-cycles via Conditions 2 and 3
   (`SimpleGraph.not_hasCond2_k5tAugGraph`, `SimpleGraph.not_hasCond3_k5tAugGraph`), full limited
   admissibility (`SimpleGraph.isAdmissibleLimited_k5tAugGraph`), and for `1 ≤ t` the exact
   doubly simple biquadratic SOS rank `35 * t ^ 2 - 12 * t`
   (`SimpleGraph.biquadraticSosRankOf_doublySimpleForm_k5tAugGraph`).
3. **Quadratic lower bounds, asymptotic relative gap $2 / 5$, and small-$t$ specializations**: for
   every `1 ≤ t`, we establish
   `35 * t ^ 2 - 12 * t ≤ limitedZarankiewicz ((5 * t).choose 2) (5 * t)` and
   `35 * t ^ 2 - 12 * t ≤ maxBiquadraticSosRank ((5 * t).choose 2) (5 * t)`, prove both the
   sharp relative gap bound `(10 * t - 7) / (25 * t - 5)` and the displayed lower bound
   `(10 * t - 12) / (25 * t - 5)` together with their common limit `2 / 5` as `t → ∞`, and deduce
   concrete numerical bounds for `t = 1, 2, 3, 4`.

## Main declarations

- `SimpleGraph.K5tVert`, `SimpleGraph.card_k5tVert`
- `SimpleGraph.k5tWithinEdge1`, `SimpleGraph.k5tWithinEdge2`, `SimpleGraph.k5tWithinEdge3`,
  `SimpleGraph.k5tWithinEdges`, `SimpleGraph.card_k5tWithinEdges`
- `SimpleGraph.k5tCrossEdgeF`, `SimpleGraph.k5tCrossEdgeH`, `SimpleGraph.k5tCrossEdges`,
  `SimpleGraph.card_k5tCrossEdges`, `SimpleGraph.card_k5tCrossEdges_eq_mul`
- `SimpleGraph.k5tEdges2`, `SimpleGraph.disjoint_k5tWithinEdges_k5tCrossEdges`,
  `SimpleGraph.card_k5tEdges2_eq_add`, `SimpleGraph.card_k5tEdges2`,
  `SimpleGraph.forall_isNondegenerate_k5tEdges2`
- `SimpleGraph.k5tAugGraph`, `SimpleGraph.isSimple_k5tAugGraph`,
  `SimpleGraph.not_hasCond2_k5tAugGraph`, `SimpleGraph.not_hasCond3_k5tAugGraph`,
  `SimpleGraph.isAdmissibleLimited_k5tAugGraph`,
  `SimpleGraph.biquadraticSosRankOf_doublySimpleForm_k5tAugGraph`
- `SimpleGraph.k5t_lower_bound_eq`, `SimpleGraph.le_limitedZarankiewicz_k5t`,
  `SimpleGraph.thirtyFive_mul_sq_sub_twelve_mul_le_limitedZarankiewicz_k5t`,
  `SimpleGraph.le_maxBiquadraticSosRank_k5t`,
  `SimpleGraph.thirtyFive_mul_sq_sub_twelve_mul_le_maxBiquadraticSosRank_k5t`,
  `SimpleGraph.zarankiewicz_k5t_eq`
- `SimpleGraph.k5t_sharp_gap_ratio_eq`, `SimpleGraph.k5t_relative_gap_ge_sharp`,
  `SimpleGraph.k5t_displayed_gap_ratio_eq`, `SimpleGraph.k5t_relative_gap_ge_displayed`,
  `SimpleGraph.tendsto_k5t_sharp_gap_lower_bound`,
  `SimpleGraph.tendsto_k5t_displayed_gap_lower_bound`
- `SimpleGraph.twentyThree_le_limitedZarankiewicz_ten_five`,
  `SimpleGraph.oneHundredSixteen_le_limitedZarankiewicz_fortyFive_ten`,
  `SimpleGraph.twoHundredSeventyNine_le_limitedZarankiewicz_oneHundredFive_fifteen`,
  `SimpleGraph.fiveHundredTwelve_le_limitedZarankiewicz_oneHundredNinety_twenty`,
  `SimpleGraph.twoHundredSeventyNine_le_limitedZarankiewicz_twoHundredTen_fifteen`,
  `SimpleGraph.fiveHundredTwelve_le_limitedZarankiewicz_threeHundredEighty_twenty`

## Source correspondence

All references below correspond to `arXiv:2609.07227v1`
(`New_Bounds_for_Limited_Zarankiewicz_Numbers_from_K__5t__Blocks.tex`
):

- Section `\label{3}` and Table `\label{tab:1}` (lines 231–253, Step 1 lines 278–306, Step 2 lines
  308–374): `K5tVert`, `k5tWithinEdge1`, `k5tWithinEdge2`, `k5tWithinEdge3`, `k5tWithinEdges`,
  `card_k5tWithinEdges`, `k5tCrossEdgeF`, `k5tCrossEdgeH`, `k5tCrossEdges`, `card_k5tCrossEdges`,
  `card_k5tCrossEdges_eq_mul`, `k5tEdges2`, `disjoint_k5tWithinEdges_k5tCrossEdges`,
  `card_k5tEdges2_eq_add`, `card_k5tEdges2`, `forall_isNondegenerate_k5tEdges2`, `k5tAugGraph`,
  `isSimple_k5tAugGraph`, `not_hasCond2_k5tAugGraph`, `not_hasCond3_k5tAugGraph`,
  `isAdmissibleLimited_k5tAugGraph`, `biquadraticSosRankOf_doublySimpleForm_k5tAugGraph`.
- Theorem `\label{T2}` (lines 255–276 and 369–377): `k5t_lower_bound_eq`,
  `le_limitedZarankiewicz_k5t`, `thirtyFive_mul_sq_sub_twelve_mul_le_limitedZarankiewicz_k5t`,
  `le_maxBiquadraticSosRank_k5t`, `thirtyFive_mul_sq_sub_twelve_mul_le_maxBiquadraticSosRank_k5t`,
  `zarankiewicz_k5t_eq`, `k5t_sharp_gap_ratio_eq`, `k5t_relative_gap_ge_sharp`,
  `k5t_displayed_gap_ratio_eq`, `k5t_relative_gap_ge_displayed`,
  `tendsto_k5t_sharp_gap_lower_bound`, `tendsto_k5t_displayed_gap_lower_bound`.
- Closing Remark of Section `\label{3}` (lines 381–383):
  `twentyThree_le_limitedZarankiewicz_ten_five`,
  `oneHundredSixteen_le_limitedZarankiewicz_fortyFive_ten`,
  `twoHundredSeventyNine_le_limitedZarankiewicz_oneHundredFive_fifteen`,
  `fiveHundredTwelve_le_limitedZarankiewicz_oneHundredNinety_twenty`,
  `twoHundredSeventyNine_le_limitedZarankiewicz_twoHundredTen_fifteen`,
  `fiveHundredTwelve_le_limitedZarankiewicz_threeHundredEighty_twenty`.

## Formalization Notes

Minor typographical notes in Section 3 of `arXiv:2609.07227v1` (none falsifies any compiled
inequality):

1. **Theorem `\label{T2}`, Eq. (6) vs. proof (line 274 vs. line 376)**: Subtracting
   `z = 25 t^2 - 5 t` from `z_L ≥ 35 t^2 - 12 t` yields the relative gap lower bound
   `(10 t^2 - 7 t) / (25 t^2 - 5 t) = (10 t - 7) / (25 t - 5)` derived on line 376, whereas
   displayed Eq. (6) on line 274 writes
   `(10 t^2 - 12 t) / (25 t^2 - 5 t) = (10 t - 12) / (25 t - 5)`.
   Since `10 t - 12 ≤ 10 t - 7` and `25 t - 5 > 0` for all `t ≥ 1`, both lower bounds hold for
   every `t ≥ 1` and both converge to `2 / 5`; both are formalized here.
2. **Proof of Theorem `\label{T2}` exposition typos (lines 280, 294, 304, 319, 330, 365)**:
   Lines 280 and 304 print `{0, 1, 2, 3, 5}` for `ZMod 5 = {0, 1, 2, 3, 4}`, line 294 writes
   `k ∈ Z_4` for `k ∈ Z_5`, and lines 319, 330, and 365 quote an alternate indexing
   `(1_i 3_i, 4_i; 1_i 4_i, 0_i)` when discussing `e_i^2`, whereas Step 1 (line 291) defines
   `e_i^2 = (1_i 3_i, 0_i; 2_i 3_i, 1_i)`, which is directly verified admissible below.
3. **Section 3 Remark parameter substitution (line 382)**: For `t = 3` and `t = 4`, line 382
   substitutes `2 * (5 * t).choose 2` (`210` and `380`) instead of `(5 * t).choose 2` (`105` and
   `190`) into the first argument of `z_L`, writing `z_L(210, 15) ≥ 279` and `z_L(380, 20) ≥ 512`.
   Both the intended specializations `z_L(105, 15) ≥ 279`, `z_L(190, 20) ≥ 512` and the literal
   written inequalities `z_L(210, 15) ≥ 279`, `z_L(380, 20) ≥ 512` hold and are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2609_07227

open Finset SimpleGraph

/-! ### 1. Explicit $\mathbb{Z}_5$-Block Construction on $K_{5t}$ -/

section Construction

/-- Vertex type `Fin t × ZMod 5` of $K_{5t}$, partitioned into `t` disjoint $5$-vertex blocks
labeled by the cyclic group `ZMod 5`. -/
abbrev K5tVert (t : ℕ) : Type := Fin t × ZMod 5

/-- `K5tVert t` has cardinality `5 * t`. -/
theorem card_k5tVert (t : ℕ) : Fintype.card (K5tVert t) = 5 * t := by
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]

/-- Decidable equality on `CompleteEdge (K5tVert t)`. -/
instance instDecidableEqCompleteEdgeK5tVert (t : ℕ) : DecidableEq (CompleteEdge (K5tVert t)) :=
  inferInstanceAs (DecidableEq {e : Sym2 (Fin t × ZMod 5) // ¬ e.IsDiag})

/-- Decidable equality on `TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)`. -/
instance instDecidableEqTwoEdgeK5tVert (t : ℕ) :
    DecidableEq (TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)) :=
  inferInstanceAs (DecidableEq {e : Sym2 (CompleteEdge (K5tVert t) × K5tVert t) // ¬ e.IsDiag})

/-- First within-block nondegenerate $2$-edge `(((b, 0)(b, 1), (b, 2)); ((b, 0)(b, 2), (b, 3)))`
inside block `b : Fin t`. -/
def k5tWithinEdge1 {t : ℕ} (b : Fin t) : TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t) :=
  TwoEdge.mkOfNe
    (c₁ := (⟨s((b, 0), (b, 1)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
      (b, 2)))
    (c₂ := (⟨s((b, 0), (b, 2)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
      (b, 3)))
    (fun h ↦ absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))

/-- Definitional unfolding of `SimpleGraph.k5tWithinEdge1`. -/
theorem k5tWithinEdge1_def {t : ℕ} (b : Fin t) :
    k5tWithinEdge1 b =
      TwoEdge.mkOfNe
        (c₁ := (⟨s((b, 0), (b, 1)),
          by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩, (b, 2)))
        (c₂ := (⟨s((b, 0), (b, 2)),
          by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩, (b, 3)))
        (fun h ↦ absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)) := rfl

@[simp, grind =] theorem coe_k5tWithinEdge1 {t : ℕ} (b : Fin t) :
    (k5tWithinEdge1 b).1 =
      s((⟨s((b, 0), (b, 1)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
          (b, 2)),
        (⟨s((b, 0), (b, 2)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
          (b, 3))) := rfl

/-- Second within-block nondegenerate $2$-edge `(((b, 1)(b, 3), (b, 0)); ((b, 2)(b, 3), (b, 1)))`
inside block `b : Fin t`. -/
def k5tWithinEdge2 {t : ℕ} (b : Fin t) : TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t) :=
  TwoEdge.mkOfNe
    (c₁ := (⟨s((b, 1), (b, 3)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
      (b, 0)))
    (c₂ := (⟨s((b, 2), (b, 3)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
      (b, 1)))
    (fun h ↦ absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))

/-- Definitional unfolding of `SimpleGraph.k5tWithinEdge2`. -/
theorem k5tWithinEdge2_def {t : ℕ} (b : Fin t) :
    k5tWithinEdge2 b =
      TwoEdge.mkOfNe
        (c₁ := (⟨s((b, 1), (b, 3)),
          by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩, (b, 0)))
        (c₂ := (⟨s((b, 2), (b, 3)),
          by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩, (b, 1)))
        (fun h ↦ absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)) := rfl

@[simp, grind =] theorem coe_k5tWithinEdge2 {t : ℕ} (b : Fin t) :
    (k5tWithinEdge2 b).1 =
      s((⟨s((b, 1), (b, 3)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
          (b, 0)),
        (⟨s((b, 2), (b, 3)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
          (b, 1))) := rfl

/-- Third within-block nondegenerate $2$-edge `(((b, 2)(b, 4), (b, 1)); ((b, 3)(b, 4), (b, 2)))`
inside block `b : Fin t`. -/
def k5tWithinEdge3 {t : ℕ} (b : Fin t) : TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t) :=
  TwoEdge.mkOfNe
    (c₁ := (⟨s((b, 2), (b, 4)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
      (b, 1)))
    (c₂ := (⟨s((b, 3), (b, 4)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
      (b, 2)))
    (fun h ↦ absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))

/-- Definitional unfolding of `SimpleGraph.k5tWithinEdge3`. -/
theorem k5tWithinEdge3_def {t : ℕ} (b : Fin t) :
    k5tWithinEdge3 b =
      TwoEdge.mkOfNe
        (c₁ := (⟨s((b, 2), (b, 4)),
          by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩, (b, 1)))
        (c₂ := (⟨s((b, 3), (b, 4)),
          by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩, (b, 2)))
        (fun h ↦ absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)) := rfl

@[simp, grind =] theorem coe_k5tWithinEdge3 {t : ℕ} (b : Fin t) :
    (k5tWithinEdge3 b).1 =
      s((⟨s((b, 2), (b, 4)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
          (b, 1)),
        (⟨s((b, 3), (b, 4)), by simp only [Sym2.mk_isDiag_iff, Prod.mk.injEq, true_and]; decide⟩,
          (b, 2))) := rfl

/-- Finite set of all `3 * t` within-block $2$-edges across the `t` blocks of `K5tVert t`. -/
def k5tWithinEdges (t : ℕ) : Finset (TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)) :=
  Finset.univ.biUnion fun b : Fin t ↦ {k5tWithinEdge1 b, k5tWithinEdge2 b, k5tWithinEdge3 b}

/-- Definitional unfolding of `SimpleGraph.k5tWithinEdges`. -/
theorem k5tWithinEdges_def (t : ℕ) :
    k5tWithinEdges t =
      Finset.univ.biUnion fun b : Fin t ↦ {k5tWithinEdge1 b, k5tWithinEdge2 b, k5tWithinEdge3 b} :=
  rfl

@[simp, grind =] theorem mem_k5tWithinEdges {t : ℕ}
    {e : TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)} :
    e ∈ k5tWithinEdges t ↔
      ∃ b : Fin t, e = k5tWithinEdge1 b ∨ e = k5tWithinEdge2 b ∨ e = k5tWithinEdge3 b := by
  simp [k5tWithinEdges]

/-- Cross-block nondegenerate $2$-edge `f_{i, j}^{(k)} =
(((i, k)(j, k + 1), (j, k + 2)); ((i, k + 1)(j, k + 2), (i, k + 3)))` for `i ≠ j` in `Fin t` and
`k : ZMod 5`. -/
def k5tCrossEdgeF {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 5) :
    TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t) :=
  TwoEdge.mkOfNe
    (c₁ := (⟨s((i, k), (j, k + 1)), by simp [hij]⟩, (j, k + 2)))
    (c₂ := (⟨s((i, k + 1), (j, k + 2)), by simp [hij]⟩, (i, k + 3)))
    (by simp [hij.symm])

/-- Definitional unfolding of `SimpleGraph.k5tCrossEdgeF`. -/
theorem k5tCrossEdgeF_def {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 5) :
    k5tCrossEdgeF i j hij k =
      TwoEdge.mkOfNe
        (c₁ := (⟨s((i, k), (j, k + 1)), by simp [hij]⟩, (j, k + 2)))
        (c₂ := (⟨s((i, k + 1), (j, k + 2)), by simp [hij]⟩, (i, k + 3)))
        (by simp [hij.symm]) := rfl

@[simp, grind =] theorem coe_k5tCrossEdgeF {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 5) :
    (k5tCrossEdgeF i j hij k).1 =
      s((⟨s((i, k), (j, k + 1)), by simp [hij]⟩, (j, k + 2)),
        (⟨s((i, k + 1), (j, k + 2)), by simp [hij]⟩, (i, k + 3))) := rfl

/-- Cross-block nondegenerate $2$-edge `h_{i, j}^{(k)} =
(((i, k)(j, k + 2), (j, k + 3)); ((i, k + 1)(j, k + 3), (i, k + 4)))` for `i ≠ j` in `Fin t` and
`k : ZMod 5`. -/
def k5tCrossEdgeH {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 5) :
    TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t) :=
  TwoEdge.mkOfNe
    (c₁ := (⟨s((i, k), (j, k + 2)), by simp [hij]⟩, (j, k + 3)))
    (c₂ := (⟨s((i, k + 1), (j, k + 3)), by simp [hij]⟩, (i, k + 4)))
    (by simp [hij.symm])

/-- Definitional unfolding of `SimpleGraph.k5tCrossEdgeH`. -/
theorem k5tCrossEdgeH_def {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 5) :
    k5tCrossEdgeH i j hij k =
      TwoEdge.mkOfNe
        (c₁ := (⟨s((i, k), (j, k + 2)), by simp [hij]⟩, (j, k + 3)))
        (c₂ := (⟨s((i, k + 1), (j, k + 3)), by simp [hij]⟩, (i, k + 4)))
        (by simp [hij.symm]) := rfl

@[simp, grind =] theorem coe_k5tCrossEdgeH {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 5) :
    (k5tCrossEdgeH i j hij k).1 =
      s((⟨s((i, k), (j, k + 2)), by simp [hij]⟩, (j, k + 3)),
        (⟨s((i, k + 1), (j, k + 3)), by simp [hij]⟩, (i, k + 4))) := rfl

/-- Finite set of all `20 * t.choose 2` cross-block $2$-edges across all ordered pairs `i ≠ j` in
`Fin t` and cyclic shifts `k : ZMod 5`. -/
def k5tCrossEdges (t : ℕ) : Finset (TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)) :=
  (Finset.univ : Finset (Fin t)).offDiag.attach.biUnion fun ⟨p, hp⟩ ↦
    (Finset.univ : Finset (ZMod 5)).biUnion fun k ↦
      {k5tCrossEdgeF p.1 p.2 (Finset.mem_offDiag.mp hp).2.2 k,
        k5tCrossEdgeH p.1 p.2 (Finset.mem_offDiag.mp hp).2.2 k}

/-- Definitional unfolding of `SimpleGraph.k5tCrossEdges`. -/
theorem k5tCrossEdges_def (t : ℕ) :
    k5tCrossEdges t =
      (Finset.univ : Finset (Fin t)).offDiag.attach.biUnion fun ⟨p, hp⟩ ↦
        (Finset.univ : Finset (ZMod 5)).biUnion fun k ↦
          {k5tCrossEdgeF p.1 p.2 (Finset.mem_offDiag.mp hp).2.2 k,
            k5tCrossEdgeH p.1 p.2 (Finset.mem_offDiag.mp hp).2.2 k} := rfl

@[simp, grind =] theorem mem_k5tCrossEdges {t : ℕ}
    {e : TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)} :
    e ∈ k5tCrossEdges t ↔
      ∃ (i j : Fin t) (hij : i ≠ j) (k : ZMod 5),
        e = k5tCrossEdgeF i j hij k ∨ e = k5tCrossEdgeH i j hij k := by
  rw [k5tCrossEdges_def, Finset.mem_biUnion]
  refine ⟨fun ⟨⟨⟨i, j⟩, hp⟩, _, hmem⟩ ↦ ?_, fun ⟨i, j, hij, k, he⟩ ↦ ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact ⟨i, j, (Finset.mem_offDiag.mp hp).2.2, k, hk⟩
  · have hp : (i, j) ∈ (Finset.univ : Finset (Fin t)).offDiag := by simp [hij]
    refine ⟨⟨(i, j), hp⟩, Finset.mem_attach _ _, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩⟩
    simpa using he

/-- Full $2$-edge set `k5tWithinEdges t ∪ k5tCrossEdges t` of the $K_{5t}$ block construction. -/
def k5tEdges2 (t : ℕ) : Finset (TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)) :=
  k5tWithinEdges t ∪ k5tCrossEdges t

/-- Definitional unfolding of `SimpleGraph.k5tEdges2`. -/
theorem k5tEdges2_def (t : ℕ) : k5tEdges2 t = k5tWithinEdges t ∪ k5tCrossEdges t := rfl

@[simp, grind =] theorem mem_k5tEdges2 {t : ℕ}
    {e : TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)} :
    e ∈ k5tEdges2 t ↔ e ∈ k5tWithinEdges t ∨ e ∈ k5tCrossEdges t :=
  Finset.mem_union

/-- Complete-incidence augmented bipartite graph on `CompleteEdge (K5tVert t)` and `K5tVert t`
equipped with `k5tEdges2 t`. -/
def k5tAugGraph (t : ℕ) : AugmentedBipartiteGraph (CompleteEdge (K5tVert t)) (K5tVert t) :=
  AugmentedBipartiteGraph.ofCompleteIncidence (K5tVert t) (k5tEdges2 t)

/-- Definitional unfolding of `SimpleGraph.k5tAugGraph`. -/
theorem k5tAugGraph_def (t : ℕ) :
    k5tAugGraph t = AugmentedBipartiteGraph.ofCompleteIncidence (K5tVert t) (k5tEdges2 t) := rfl

@[simp, grind =] theorem edges1_k5tAugGraph (t : ℕ) :
    (k5tAugGraph t).edges1 = completeIncidenceEdges1 (K5tVert t) := rfl

@[simp, grind =] theorem edges2_k5tAugGraph (t : ℕ) :
    (k5tAugGraph t).edges2 = k5tEdges2 t := rfl

end Construction

/-! ### 2. Cell Invariants, Edge Counts, and Admissibility of `k5tAugGraph` -/

section Admissibility

private def withinEdgeAt {t : ℕ} (b : Fin t) :
    Fin 3 → TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)
  | 0 => k5tWithinEdge1 b
  | 1 => k5tWithinEdge2 b
  | 2 => k5tWithinEdge3 b

private def withinHalfCoord : Fin 3 × Bool → ZMod 5 × ZMod 5 × ZMod 5
  | (0, false) => (0, 1, 2)
  | (0, true) => (0, 2, 3)
  | (1, false) => (1, 3, 0)
  | (1, true) => (2, 3, 1)
  | (2, false) => (2, 4, 1)
  | (2, true) => (3, 4, 2)

private lemma mem_withinEdgeAt_iff {t : ℕ} (b : Fin t) (a : Fin 3)
    (c : CompleteEdge (K5tVert t) × K5tVert t) :
    c ∈ (withinEdgeAt b a).1 ↔
      ∃ side : Bool,
        c.1.1 = s((b, (withinHalfCoord (a, side)).1), (b, (withinHalfCoord (a, side)).2.1)) ∧
        c.2 = (b, (withinHalfCoord (a, side)).2.2) := by
  fin_cases a <;>
    simp [withinEdgeAt, withinHalfCoord, Bool.exists_bool, Prod.ext_iff, Subtype.ext_iff]

private lemma withinHalf_row_inj :
    ∀ u₁ u₂ : Fin 3 × Bool,
      s((withinHalfCoord u₁).1, (withinHalfCoord u₁).2.1) =
        s((withinHalfCoord u₂).1, (withinHalfCoord u₂).2.1) → u₁ = u₂ := by
  decide

private lemma withinHalf_not_endpoint :
    ∀ u : Fin 3 × Bool,
      (withinHalfCoord u).2.2 ≠ (withinHalfCoord u).1 ∧
        (withinHalfCoord u).2.2 ≠ (withinHalfCoord u).2.1 := by
  decide

private lemma withinEdgeAt_cell_inj {t : ℕ} {b₁ b₂ : Fin t} {a₁ a₂ : Fin 3}
    {c : CompleteEdge (K5tVert t) × K5tVert t}
    (hc₁ : c ∈ (withinEdgeAt b₁ a₁).1) (hc₂ : c ∈ (withinEdgeAt b₂ a₂).1) :
    b₁ = b₂ ∧ a₁ = a₂ := by
  obtain ⟨s₁, hr₁, hv₁⟩ := (mem_withinEdgeAt_iff b₁ a₁ c).mp hc₁
  obtain ⟨s₂, hr₂, hv₂⟩ := (mem_withinEdgeAt_iff b₂ a₂ c).mp hc₂
  have hb : b₁ = b₂ := congrArg Prod.fst (hv₁.symm.trans hv₂)
  subst hb
  have hrow : s((withinHalfCoord (a₁, s₁)).1, (withinHalfCoord (a₁, s₁)).2.1) =
      s((withinHalfCoord (a₂, s₂)).1, (withinHalfCoord (a₂, s₂)).2.1) := by
    simpa [Sym2.map_mk] using congrArg (Sym2.map Prod.snd) (hr₁.symm.trans hr₂)
  exact ⟨rfl, congrArg Prod.fst (withinHalf_row_inj _ _ hrow)⟩

private lemma withinEdgeAt_inj {t : ℕ} {b₁ b₂ : Fin t} {a₁ a₂ : Fin 3}
    (h : withinEdgeAt b₁ a₁ = withinEdgeAt b₂ a₂) : b₁ = b₂ ∧ a₁ = a₂ := by
  obtain ⟨c₁, c₂, hne, heq⟩ := TwoEdge.exists_mkOfNe (withinEdgeAt b₁ a₁)
  have hm₁ : c₁ ∈ (withinEdgeAt b₁ a₁).1 := heq ▸ Sym2.mem_mk_left c₁ c₂
  exact withinEdgeAt_cell_inj hm₁ (h ▸ hm₁)

/-- `k5tWithinEdges t` has cardinality `3 * t` for every `t : ℕ`. -/
@[simp] theorem card_k5tWithinEdges (t : ℕ) : #(k5tWithinEdges t) = 3 * t := by
  rw [k5tWithinEdges_def, Finset.card_biUnion]
  · have h3 : ∀ b : Fin t,
        #({k5tWithinEdge1 b, k5tWithinEdge2 b, k5tWithinEdge3 b} : Finset _) = 3 := fun b ↦ by
      have h12 : k5tWithinEdge1 b ≠ k5tWithinEdge2 b := fun h ↦
        absurd (withinEdgeAt_inj (a₁ := 0) (a₂ := 1) h).2 (by decide)
      have h13 : k5tWithinEdge1 b ≠ k5tWithinEdge3 b := fun h ↦
        absurd (withinEdgeAt_inj (a₁ := 0) (a₂ := 2) h).2 (by decide)
      have h23 : k5tWithinEdge2 b ≠ k5tWithinEdge3 b := fun h ↦
        absurd (withinEdgeAt_inj (a₁ := 1) (a₂ := 2) h).2 (by decide)
      simp [h12, h13, h23]
    simp_rw [h3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    have ha₁ : ∃ a₁ : Fin 3, e = withinEdgeAt b₁ a₁ := by
      rcases Finset.mem_insert.mp he₁ with rfl | h
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_insert.mp h with rfl | h'
        · exact ⟨1, rfl⟩
        · exact ⟨2, Finset.mem_singleton.mp h'⟩
    have ha₂ : ∃ a₂ : Fin 3, e = withinEdgeAt b₂ a₂ := by
      rcases Finset.mem_insert.mp he₂ with rfl | h
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_insert.mp h with rfl | h'
        · exact ⟨1, rfl⟩
        · exact ⟨2, Finset.mem_singleton.mp h'⟩
    obtain ⟨a₁, rfl⟩ := ha₁
    obtain ⟨a₂, heq⟩ := ha₂
    exact hne (withinEdgeAt_inj heq).1

private def crossEdgeAt {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 5) :
    Bool → TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)
  | false => k5tCrossEdgeF i j hij k
  | true => k5tCrossEdgeH i j hij k

private def crossLocalCoord : Bool → ZMod 5 → Bool → ZMod 5 × ZMod 5 × Bool × ZMod 5
  | false, k, false => (k, k + 1, true, k + 2)
  | false, k, true => (k + 1, k + 2, false, k + 3)
  | true, k, false => (k, k + 2, true, k + 3)
  | true, k, true => (k + 1, k + 3, false, k + 4)

private lemma mem_crossEdgeAt_iff {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 5) (tag : Bool)
    (c : CompleteEdge (K5tVert t) × K5tVert t) :
    c ∈ (crossEdgeAt i j hij k tag).1 ↔
      ∃ side : Bool,
        c.1.1 = s((i, (crossLocalCoord tag k side).1), (j, (crossLocalCoord tag k side).2.1)) ∧
        c.2 = (if (crossLocalCoord tag k side).2.2.1 then j else i,
          (crossLocalCoord tag k side).2.2.2) := by
  cases tag <;>
    simp [crossEdgeAt, crossLocalCoord, Bool.exists_bool, Prod.ext_iff, Subtype.ext_iff]

private lemma crossLocal_diff :
    ∀ u : Bool × ZMod 5 × Bool,
      (crossLocalCoord u.1 u.2.1 u.2.2).2.1 - (crossLocalCoord u.1 u.2.1 u.2.2).1 =
        if u.1 then 2 else 1 := by
  decide

private lemma crossLocal_sum_diff_ne_zero :
    ∀ p : Bool × Bool, ((if p.1 then (2 : ZMod 5) else 1) + (if p.2 then 2 else 1)) ≠ 0 := by
  decide

private def invCrossLocal (x y : ZMod 5) (colJ : Bool) : Bool × ZMod 5 × Bool :=
  (decide (y - x = 2), if colJ then x else x - 1, !colJ)

private lemma invCrossLocal_left_inv :
    ∀ u : Bool × ZMod 5 × Bool,
      invCrossLocal (crossLocalCoord u.1 u.2.1 u.2.2).1 (crossLocalCoord u.1 u.2.1 u.2.2).2.1
        (crossLocalCoord u.1 u.2.1 u.2.2).2.2.1 = u := by
  decide

private lemma crossLocal_not_endpoint :
    ∀ u : Bool × ZMod 5 × Bool,
      if (crossLocalCoord u.1 u.2.1 u.2.2).2.2.1 then
        (crossLocalCoord u.1 u.2.1 u.2.2).2.2.2 ≠ (crossLocalCoord u.1 u.2.1 u.2.2).2.1
      else
        (crossLocalCoord u.1 u.2.1 u.2.2).2.2.2 ≠ (crossLocalCoord u.1 u.2.1 u.2.2).1 := by
  decide

private lemma crossEdgeAt_cell_inj {t : ℕ} {i₁ j₁ i₂ j₂ : Fin t} (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂)
    {k₁ k₂ : ZMod 5} {tag₁ tag₂ : Bool} {c : CompleteEdge (K5tVert t) × K5tVert t}
    (hc₁ : c ∈ (crossEdgeAt i₁ j₁ hij₁ k₁ tag₁).1)
    (hc₂ : c ∈ (crossEdgeAt i₂ j₂ hij₂ k₂ tag₂).1) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ ∧ tag₁ = tag₂ := by
  obtain ⟨s₁, hr₁, hv₁⟩ := (mem_crossEdgeAt_iff i₁ j₁ hij₁ k₁ tag₁ c).mp hc₁
  obtain ⟨s₂, hr₂, hv₂⟩ := (mem_crossEdgeAt_iff i₂ j₂ hij₂ k₂ tag₂ c).mp hc₂
  rcases Sym2.eq_iff.mp (hr₁.symm.trans hr₂) with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · obtain ⟨rfl, hx⟩ := Prod.mk.inj hA
    obtain ⟨rfl, hy⟩ := Prod.mk.inj hB
    have hcol : (crossLocalCoord tag₁ k₁ s₁).2.2.1 = (crossLocalCoord tag₂ k₂ s₂).2.2.1 := by
      have hfst := congrArg Prod.fst (hv₁.symm.trans hv₂)
      cases hc1 : (crossLocalCoord tag₁ k₁ s₁).2.2.1 <;>
        cases hc2 : (crossLocalCoord tag₂ k₂ s₂).2.2.1 <;>
        simp_all [hij₁.symm]
    have hinv₁ := invCrossLocal_left_inv (tag₁, k₁, s₁)
    have hinv₂ := invCrossLocal_left_inv (tag₂, k₂, s₂)
    dsimp only at hinv₁ hinv₂
    rw [hx, hy, hcol, hinv₂] at hinv₁
    exact ⟨rfl, rfl, (Prod.mk.inj (Prod.mk.inj hinv₁).2).1.symm, (Prod.mk.inj hinv₁).1.symm⟩
  · obtain ⟨_, hx⟩ := Prod.mk.inj hA
    obtain ⟨_, hy⟩ := Prod.mk.inj hB
    have hd₁ := crossLocal_diff (tag₁, k₁, s₁)
    have hd₂ := crossLocal_diff (tag₂, k₂, s₂)
    dsimp only at hd₁ hd₂
    have hsum : ((if tag₁ then (2 : ZMod 5) else 1) + (if tag₂ then 2 else 1)) = 0 := by
      rw [← hd₁, ← hd₂, hx, hy]; ring
    exact absurd hsum (crossLocal_sum_diff_ne_zero (tag₁, tag₂))

private lemma crossEdgeAt_inj {t : ℕ} {i₁ j₁ i₂ j₂ : Fin t} (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂)
    {k₁ k₂ : ZMod 5} {tag₁ tag₂ : Bool}
    (h : crossEdgeAt i₁ j₁ hij₁ k₁ tag₁ = crossEdgeAt i₂ j₂ hij₂ k₂ tag₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ ∧ tag₁ = tag₂ := by
  obtain ⟨c₁, c₂, _, heq⟩ := TwoEdge.exists_mkOfNe (crossEdgeAt i₁ j₁ hij₁ k₁ tag₁)
  have hm₁ : c₁ ∈ (crossEdgeAt i₁ j₁ hij₁ k₁ tag₁).1 := heq ▸ Sym2.mem_mk_left c₁ c₂
  exact crossEdgeAt_cell_inj hij₁ hij₂ hm₁ (h ▸ hm₁)

/-- `k5tCrossEdges t` has cardinality `10 * t * (t - 1)` for every `t : ℕ`. -/
theorem card_k5tCrossEdges_eq_mul (t : ℕ) : #(k5tCrossEdges t) = 10 * t * (t - 1) := by
  rw [k5tCrossEdges_def, Finset.card_biUnion]
  · have hpair : ∀ x : {p // p ∈ (Finset.univ : Finset (Fin t)).offDiag},
        #((Finset.univ : Finset (ZMod 5)).biUnion fun k ↦
          {k5tCrossEdgeF x.1.1 x.1.2 (Finset.mem_offDiag.mp x.2).2.2 k,
            k5tCrossEdgeH x.1.1 x.1.2 (Finset.mem_offDiag.mp x.2).2.2 k}) = 10 := fun ⟨p, hp⟩ ↦ by
      have hij := (Finset.mem_offDiag.mp hp).2.2
      rw [Finset.card_biUnion]
      · have h2 : ∀ k : ZMod 5,
            #({k5tCrossEdgeF p.1 p.2 hij k, k5tCrossEdgeH p.1 p.2 hij k} : Finset _) = 2 :=
          fun k ↦ Finset.card_pair fun h ↦
            Bool.false_ne_true (crossEdgeAt_inj hij hij (tag₁ := false) (tag₂ := true) h).2.2.2
        simp_rw [h2]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      · intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
        have ht₁ : ∃ tag₁ : Bool, e = crossEdgeAt p.1 p.2 hij k₁ tag₁ := by
          rcases Finset.mem_insert.mp he₁ with rfl | h
          · exact ⟨false, rfl⟩
          · exact ⟨true, Finset.mem_singleton.mp h⟩
        have ht₂ : ∃ tag₂ : Bool, e = crossEdgeAt p.1 p.2 hij k₂ tag₂ := by
          rcases Finset.mem_insert.mp he₂ with rfl | h
          · exact ⟨false, rfl⟩
          · exact ⟨true, Finset.mem_singleton.mp h⟩
        obtain ⟨tag₁, rfl⟩ := ht₁
        obtain ⟨tag₂, heq⟩ := ht₂
        exact hne (crossEdgeAt_inj hij hij heq).2.2.1
    simp_rw [hpair]
    rw [Finset.sum_const, Finset.card_attach, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    cases t with
    | zero => rfl
    | succ k =>
      have hmul : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        have h : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        rw [h, Nat.add_sub_cancel]
      rw [hmul, Nat.add_sub_cancel]
      ring
  · intro ⟨p₁, hp₁⟩ _ ⟨p₂, hp₂⟩ _ hne
    have hij₁ := (Finset.mem_offDiag.mp hp₁).2.2
    have hij₂ := (Finset.mem_offDiag.mp hp₂).2.2
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at he₁ he₂
    obtain ⟨k₁, h₁⟩ := he₁
    obtain ⟨k₂, h₂⟩ := he₂
    have ht₁ : ∃ tag₁ : Bool, e = crossEdgeAt p₁.1 p₁.2 hij₁ k₁ tag₁ :=
      h₁.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
    have ht₂ : ∃ tag₂ : Bool, e = crossEdgeAt p₂.1 p₂.2 hij₂ k₂ tag₂ :=
      h₂.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
    obtain ⟨tag₁, rfl⟩ := ht₁
    obtain ⟨tag₂, heq⟩ := ht₂
    obtain ⟨hi, hj, -, -⟩ := crossEdgeAt_inj hij₁ hij₂ heq
    exact hne (Subtype.ext (Prod.ext hi hj))

/-- `k5tCrossEdges t` has cardinality `20 * t.choose 2` (`20` cross-block $2$-edges per unordered
block pair). -/
@[simp] theorem card_k5tCrossEdges (t : ℕ) : #(k5tCrossEdges t) = 20 * t.choose 2 := by
  have h2 : 2 * t.choose 2 = t * (t - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
  rw [card_k5tCrossEdges_eq_mul]
  calc
    10 * t * (t - 1) = 10 * (t * (t - 1)) := by ring
    _ = 10 * (2 * t.choose 2) := by rw [h2]
    _ = 20 * t.choose 2 := by ring

private lemma not_same_cell_within_cross {t : ℕ} {b i j : Fin t} (hij : i ≠ j) {a : Fin 3}
    {k : ZMod 5} {tag : Bool} {c : CompleteEdge (K5tVert t) × K5tVert t}
    (hw : c ∈ (withinEdgeAt b a).1) (hc : c ∈ (crossEdgeAt i j hij k tag).1) : False := by
  obtain ⟨sw, hrw, -⟩ := (mem_withinEdgeAt_iff b a c).mp hw
  obtain ⟨sc, hrc, -⟩ := (mem_crossEdgeAt_iff i j hij k tag c).mp hc
  rcases Sym2.eq_iff.mp (hrw.symm.trans hrc) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hij ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
  · exact hij ((congrArg Prod.fst h2).symm.trans (congrArg Prod.fst h1))

private lemma exists_withinEdgeAt_of_mem {t : ℕ}
    {e : TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)} (he : e ∈ k5tWithinEdges t) :
    ∃ (b : Fin t) (a : Fin 3), e = withinEdgeAt b a := by
  obtain ⟨b, rfl | rfl | rfl⟩ := mem_k5tWithinEdges.mp he
  exacts [⟨b, 0, rfl⟩, ⟨b, 1, rfl⟩, ⟨b, 2, rfl⟩]

private lemma exists_crossEdgeAt_of_mem {t : ℕ}
    {e : TwoEdge (CompleteEdge (K5tVert t)) (K5tVert t)} (he : e ∈ k5tCrossEdges t) :
    ∃ (i j : Fin t) (hij : i ≠ j) (k : ZMod 5) (tag : Bool), e = crossEdgeAt i j hij k tag := by
  obtain ⟨i, j, hij, k, rfl | rfl⟩ := mem_k5tCrossEdges.mp he
  exacts [⟨i, j, hij, k, false, rfl⟩, ⟨i, j, hij, k, true, rfl⟩]

/-- Within-block $2$-edges and cross-block $2$-edges of $K_{5t}$ are disjoint. -/
theorem disjoint_k5tWithinEdges_k5tCrossEdges (t : ℕ) :
    Disjoint (k5tWithinEdges t) (k5tCrossEdges t) := by
  rw [Finset.disjoint_left]
  intro e hw hc
  obtain ⟨b, a, rfl⟩ := exists_withinEdgeAt_of_mem hw
  obtain ⟨i, j, hij, k, tag, heq⟩ := exists_crossEdgeAt_of_mem hc
  obtain ⟨c₁, c₂, _, hmk⟩ := TwoEdge.exists_mkOfNe (withinEdgeAt b a)
  have hm : c₁ ∈ (withinEdgeAt b a).1 := hmk ▸ Sym2.mem_mk_left c₁ c₂
  exact not_same_cell_within_cross hij hm (heq ▸ hm)

/-- For every `t : ℕ`, `#(k5tEdges2 t) = 3 * t + 10 * t * (t - 1)`. -/
theorem card_k5tEdges2_eq_add (t : ℕ) : #(k5tEdges2 t) = 3 * t + 10 * t * (t - 1) := by
  rw [k5tEdges2_def, Finset.card_union_of_disjoint (disjoint_k5tWithinEdges_k5tCrossEdges t),
    card_k5tWithinEdges, card_k5tCrossEdges_eq_mul]

/-- For every `1 ≤ t`, `k5tEdges2 t` has cardinality `10 * t ^ 2 - 7 * t`. -/
theorem card_k5tEdges2 {t : ℕ} (ht : 1 ≤ t) : #(k5tEdges2 t) = 10 * t ^ 2 - 7 * t := by
  rw [card_k5tEdges2_eq_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel]
  have h1 : 3 * (k + 1) + 10 * (k + 1) * k + 7 * (k + 1) = 10 * (k + 1) ^ 2 := by ring
  omega

/-- Every $2$-edge in `k5tEdges2 t` is nondegenerate. -/
theorem forall_isNondegenerate_k5tEdges2 (t : ℕ) :
    ∀ e ∈ k5tEdges2 t, e.IsNondegenerate := by
  intro e he
  rcases mem_k5tEdges2.mp he with hw | hc
  · obtain ⟨b, rfl | rfl | rfl⟩ := mem_k5tWithinEdges.mp hw
    · rw [k5tWithinEdge1_def, TwoEdge.isNondegenerate_mkOfNe]
      refine ⟨fun h ↦ ?_, fun h ↦ absurd (Prod.mk.inj h).2 (by decide)⟩
      have hs : s((0 : ZMod 5), 1) = s(0, 2) := by
        simpa [Sym2.map_mk] using congrArg (fun r : CompleteEdge (K5tVert t) ↦
          r.1.map Prod.snd) h
      exact absurd hs (by decide)
    · rw [k5tWithinEdge2_def, TwoEdge.isNondegenerate_mkOfNe]
      refine ⟨fun h ↦ ?_, fun h ↦ absurd (Prod.mk.inj h).2 (by decide)⟩
      have hs : s((1 : ZMod 5), 3) = s(2, 3) := by
        simpa [Sym2.map_mk] using congrArg (fun r : CompleteEdge (K5tVert t) ↦
          r.1.map Prod.snd) h
      exact absurd hs (by decide)
    · rw [k5tWithinEdge3_def, TwoEdge.isNondegenerate_mkOfNe]
      refine ⟨fun h ↦ ?_, fun h ↦ absurd (Prod.mk.inj h).2 (by decide)⟩
      have hs : s((2 : ZMod 5), 4) = s(3, 4) := by
        simpa [Sym2.map_mk] using congrArg (fun r : CompleteEdge (K5tVert t) ↦
          r.1.map Prod.snd) h
      exact absurd hs (by decide)
  · obtain ⟨i, j, hij, k, rfl | rfl⟩ := mem_k5tCrossEdges.mp hc
    · rw [k5tCrossEdgeF_def, TwoEdge.isNondegenerate_mkOfNe]
      refine ⟨fun h ↦ ?_, fun h ↦ hij.symm (congrArg Prod.fst h)⟩
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hk : (0 : ZMod 5) = 1 := by linear_combination (Prod.mk.inj h1).2
        exact absurd hk (by decide)
      · exact hij (Prod.mk.inj h1).1
    · rw [k5tCrossEdgeH_def, TwoEdge.isNondegenerate_mkOfNe]
      refine ⟨fun h ↦ ?_, fun h ↦ hij.symm (congrArg Prod.fst h)⟩
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hk : (0 : ZMod 5) = 1 := by linear_combination (Prod.mk.inj h1).2
        exact absurd hk (by decide)
      · exact hij (Prod.mk.inj h1).1

/-- Simplicity Condition (S) for `k5tAugGraph t`: no $2$-edge shares a cell with any $1$-edge or
with another distinct $2$-edge. -/
theorem isSimple_k5tAugGraph (t : ℕ) : (k5tAugGraph t).IsSimple := by
  rw [AugmentedBipartiteGraph.isSimple_iff, edges1_k5tAugGraph, edges2_k5tAugGraph]
  refine ⟨fun e he c hc hm1 ↦ ?_, fun e₁ he₁ e₂ he₂ hne c hc₁ hc₂ ↦ ?_⟩
  · rw [mem_completeIncidenceEdges1] at hm1
    rcases mem_k5tEdges2.mp he with hw | hcr
    · obtain ⟨b, a, rfl⟩ := exists_withinEdgeAt_of_mem hw
      obtain ⟨side, hr, hv⟩ := (mem_withinEdgeAt_iff b a c).mp hc
      rw [hr, hv, Sym2.mem_iff] at hm1
      have hne := withinHalf_not_endpoint (a, side)
      rcases hm1 with h | h
      · exact hne.1 (Prod.mk.inj h).2
      · exact hne.2 (Prod.mk.inj h).2
    · obtain ⟨i, j, hij, k, tag, rfl⟩ := exists_crossEdgeAt_of_mem hcr
      obtain ⟨side, hr, hv⟩ := (mem_crossEdgeAt_iff i j hij k tag c).mp hc
      rw [hr, hv, Sym2.mem_iff] at hm1
      have hne := crossLocal_not_endpoint (tag, k, side)
      dsimp only at hne
      cases hcol : (crossLocalCoord tag k side).2.2.1
      · rw [hcol] at hm1 hne
        rcases hm1 with h | h
        · exact hne (Prod.mk.inj h).2
        · exact hij (Prod.mk.inj h).1
      · rw [hcol] at hm1 hne
        rcases hm1 with h | h
        · exact hij.symm (Prod.mk.inj h).1
        · exact hne (Prod.mk.inj h).2
  · rcases mem_k5tEdges2.mp he₁ with hw₁ | hcr₁ <;> rcases mem_k5tEdges2.mp he₂ with hw₂ | hcr₂
    · obtain ⟨b₁, a₁, rfl⟩ := exists_withinEdgeAt_of_mem hw₁
      obtain ⟨b₂, a₂, rfl⟩ := exists_withinEdgeAt_of_mem hw₂
      obtain ⟨rfl, rfl⟩ := withinEdgeAt_cell_inj hc₁ hc₂
      exact hne rfl
    · obtain ⟨b₁, a₁, rfl⟩ := exists_withinEdgeAt_of_mem hw₁
      obtain ⟨i₂, j₂, hij₂, k₂, tag₂, rfl⟩ := exists_crossEdgeAt_of_mem hcr₂
      exact not_same_cell_within_cross hij₂ hc₁ hc₂
    · obtain ⟨i₁, j₁, hij₁, k₁, tag₁, rfl⟩ := exists_crossEdgeAt_of_mem hcr₁
      obtain ⟨b₂, a₂, rfl⟩ := exists_withinEdgeAt_of_mem hw₂
      exact not_same_cell_within_cross hij₁ hc₂ hc₁
    · obtain ⟨i₁, j₁, hij₁, k₁, tag₁, rfl⟩ := exists_crossEdgeAt_of_mem hcr₁
      obtain ⟨i₂, j₂, hij₂, k₂, tag₂, rfl⟩ := exists_crossEdgeAt_of_mem hcr₂
      obtain ⟨rfl, rfl, rfl, rfl⟩ := crossEdgeAt_cell_inj hij₁ hij₂ hc₁ hc₂
      exact hne rfl

private def withinOccPred (x y z : ZMod 5) : Prop :=
  z = x ∨ z = y ∨
    ∃ u : Fin 3 × Bool,
      s(x, y) = s((withinHalfCoord u).1, (withinHalfCoord u).2.1) ∧ z = (withinHalfCoord u).2.2

private instance instDecidableWithinOccPred (x y z : ZMod 5) : Decidable (withinOccPred x y z) :=
  decidable_of_iff
    (z = x ∨ z = y ∨
      ∃ u : Fin 3 × Bool,
        ((x = (withinHalfCoord u).1 ∧ y = (withinHalfCoord u).2.1) ∨
          (x = (withinHalfCoord u).2.1 ∧ y = (withinHalfCoord u).1)) ∧
          z = (withinHalfCoord u).2.2)
    (by simp [withinOccPred])

private lemma isOccupied_within_iff {t : ℕ} (b : Fin t) (x y : ZMod 5)
    {r : CompleteEdge (K5tVert t)} (hr : r.1 = s((b, x), (b, y))) (v : K5tVert t) :
    (k5tAugGraph t).IsOccupied (r, v) ↔ v.1 = b ∧ withinOccPred x y v.2 := by
  rw [k5tAugGraph_def, AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence]
  dsimp only
  constructor
  · rintro (h1 | ⟨e, he, hc⟩)
    · rw [hr, Sym2.mem_iff] at h1
      rcases h1 with rfl | rfl
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · rcases mem_k5tEdges2.mp he with hw | hcr
      · obtain ⟨b', a, rfl⟩ := exists_withinEdgeAt_of_mem hw
        obtain ⟨side, hr', hv'⟩ := (mem_withinEdgeAt_iff b' a (r, v)).mp hc
        dsimp only at hr' hv'
        have hb : b = b' := by
          rcases Sym2.eq_iff.mp (hr.symm.trans hr') with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            exact (Prod.mk.inj h1).1
        subst hb
        have hs : s(x, y) = s((withinHalfCoord (a, side)).1, (withinHalfCoord (a, side)).2.1) := by
          simpa [Sym2.map_mk] using congrArg (Sym2.map Prod.snd) (hr.symm.trans hr')
        exact ⟨congrArg Prod.fst hv', Or.inr (Or.inr ⟨(a, side), hs, congrArg Prod.snd hv'⟩)⟩
      · obtain ⟨i, j, hij, k, tag, rfl⟩ := exists_crossEdgeAt_of_mem hcr
        obtain ⟨side, hr', -⟩ := (mem_crossEdgeAt_iff i j hij k tag (r, v)).mp hc
        dsimp only at hr'
        rcases Sym2.eq_iff.mp (hr.symm.trans hr') with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hij
        · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hij
  · rintro ⟨hb, rfl | rfl | ⟨⟨a, side⟩, hs, hz⟩⟩
    · left; rw [hr, ← Prod.eta v, hb]; exact Sym2.mem_mk_left _ _
    · left; rw [hr, ← Prod.eta v, hb]; exact Sym2.mem_mk_right _ _
    · right
      refine ⟨withinEdgeAt b a, mem_k5tEdges2.mpr (Or.inl ?_), ?_⟩
      · fin_cases a
        · exact mem_k5tWithinEdges.mpr ⟨b, Or.inl rfl⟩
        · exact mem_k5tWithinEdges.mpr ⟨b, Or.inr (Or.inl rfl)⟩
        · exact mem_k5tWithinEdges.mpr ⟨b, Or.inr (Or.inr rfl)⟩
      · rw [mem_withinEdgeAt_iff]
        refine ⟨side, ?_, Prod.ext hb hz⟩
        dsimp only
        rw [hr]
        simpa [Sym2.map_mk] using congrArg (Sym2.map (Prod.mk b)) hs

private def crossColOcc (x y z : ZMod 5) : Prop :=
  z = x ∨
    (y - x = 1 ∧ z = x + 2) ∨
    (y - x = 2 ∧ z = x + 3) ∨
    ((y - x = 3 ∨ y - x = 4) ∧ z = x + 1)

private instance instDecidableCrossColOcc (x y z : ZMod 5) : Decidable (crossColOcc x y z) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private lemma crossLocal_imp_crossColOcc :
    ∀ u : Bool × ZMod 5 × Bool,
      if (crossLocalCoord u.1 u.2.1 u.2.2).2.2.1 then
        crossColOcc (crossLocalCoord u.1 u.2.1 u.2.2).2.1
          (crossLocalCoord u.1 u.2.1 u.2.2).1 (crossLocalCoord u.1 u.2.1 u.2.2).2.2.2
      else
        crossColOcc (crossLocalCoord u.1 u.2.1 u.2.2).1
          (crossLocalCoord u.1 u.2.1 u.2.2).2.1 (crossLocalCoord u.1 u.2.1 u.2.2).2.2.2 := by
  decide

private lemma isOccupied_cross_left_of_crossColOcc {t : ℕ} {i j : Fin t} (hij : i ≠ j)
    {x y z : ZMod 5} {r : CompleteEdge (K5tVert t)} (hr : r.1 = s((i, x), (j, y)))
    (hc : crossColOcc x y z) :
    (k5tAugGraph t).IsOccupied (r, (i, z)) := by
  rw [k5tAugGraph_def, AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence]
  dsimp only
  rcases hc with rfl | ⟨hd, rfl⟩ | ⟨hd, rfl⟩ | ⟨hd | hd, rfl⟩
  · left; rw [hr]; exact Sym2.mem_mk_left _ _
  · right
    refine ⟨k5tCrossEdgeF i j hij (x - 1),
      mem_k5tEdges2.mpr (Or.inr (mem_k5tCrossEdges.mpr ⟨i, j, hij, x - 1, Or.inl rfl⟩)), ?_⟩
    have hy : y = x + 1 := by linear_combination hd
    have h1 : x - 1 + 1 = x := by ring
    have h2 : x - 1 + 2 = y := by rw [hy]; ring
    have h3 : x - 1 + 3 = x + 2 := by ring
    rw [coe_k5tCrossEdgeF, Sym2.mem_iff]; right
    exact Prod.ext (Subtype.ext (by dsimp only; rw [hr, h1, h2])) (by dsimp only; rw [h3])
  · right
    refine ⟨k5tCrossEdgeH i j hij (x - 1),
      mem_k5tEdges2.mpr (Or.inr (mem_k5tCrossEdges.mpr ⟨i, j, hij, x - 1, Or.inr rfl⟩)), ?_⟩
    have hy : y = x + 2 := by linear_combination hd
    have h1 : x - 1 + 1 = x := by ring
    have h2 : x - 1 + 3 = y := by rw [hy]; ring
    have h3 : x - 1 + 4 = x + 3 := by ring
    rw [coe_k5tCrossEdgeH, Sym2.mem_iff]; right
    exact Prod.ext (Subtype.ext (by dsimp only; rw [hr, h1, h2])) (by dsimp only; rw [h3])
  · right
    refine ⟨k5tCrossEdgeH j i hij.symm y,
      mem_k5tEdges2.mpr (Or.inr (mem_k5tCrossEdges.mpr ⟨j, i, hij.symm, y, Or.inr rfl⟩)), ?_⟩
    have hx : y + 2 = x := by
      have h3 : (3 : ZMod 5) = -2 := by decide
      rw [h3] at hd
      linear_combination hd
    have hz : y + 3 = x + 1 := by rw [← hx]; ring
    rw [coe_k5tCrossEdgeH, Sym2.mem_iff]; left
    exact Prod.ext (Subtype.ext (by dsimp only; rw [hr, hx, Sym2.eq_swap])) (by dsimp only; rw [hz])
  · right
    refine ⟨k5tCrossEdgeF j i hij.symm y,
      mem_k5tEdges2.mpr (Or.inr (mem_k5tCrossEdges.mpr ⟨j, i, hij.symm, y, Or.inl rfl⟩)), ?_⟩
    have hx : y + 1 = x := by
      have h4 : (4 : ZMod 5) = -1 := by decide
      rw [h4] at hd
      linear_combination hd
    have hz : y + 2 = x + 1 := by rw [← hx]; ring
    rw [coe_k5tCrossEdgeF, Sym2.mem_iff]; left
    exact Prod.ext (Subtype.ext (by dsimp only; rw [hr, hx, Sym2.eq_swap])) (by dsimp only; rw [hz])

private lemma isOccupied_cross_iff {t : ℕ} {i j : Fin t} (hij : i ≠ j) (x y : ZMod 5)
    {r : CompleteEdge (K5tVert t)} (hr : r.1 = s((i, x), (j, y))) (v : K5tVert t) :
    (k5tAugGraph t).IsOccupied (r, v) ↔
      (v.1 = i ∧ crossColOcc x y v.2) ∨ (v.1 = j ∧ crossColOcc y x v.2) := by
  constructor
  · intro hocc
    rw [k5tAugGraph_def, AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence] at hocc
    dsimp only at hocc
    rcases hocc with h1 | ⟨e, he, hc⟩
    · rw [hr, Sym2.mem_iff] at h1
      rcases h1 with rfl | rfl
      · exact Or.inl ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · rcases mem_k5tEdges2.mp he with hw | hcr
      · obtain ⟨b, a, rfl⟩ := exists_withinEdgeAt_of_mem hw
        obtain ⟨side, hr', -⟩ := (mem_withinEdgeAt_iff b a (r, v)).mp hc
        dsimp only at hr'
        rcases Sym2.eq_iff.mp (hr.symm.trans hr') with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm) hij
        · exact absurd ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm) hij
      · obtain ⟨i', j', hij', k, tag, rfl⟩ := exists_crossEdgeAt_of_mem hcr
        obtain ⟨side, hr', hv'⟩ := (mem_crossEdgeAt_iff i' j' hij' k tag (r, v)).mp hc
        dsimp only at hr' hv'
        have hloc := crossLocal_imp_crossColOcc (tag, k, side)
        dsimp only at hloc
        rcases Sym2.eq_iff.mp (hr.symm.trans hr') with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          cases hcol : (crossLocalCoord tag k side).2.2.1
          · rw [hcol] at hv' hloc
            exact Or.inl ⟨congrArg Prod.fst hv', congrArg Prod.snd hv' ▸ hloc⟩
          · rw [hcol] at hv' hloc
            exact Or.inr ⟨congrArg Prod.fst hv', congrArg Prod.snd hv' ▸ hloc⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          cases hcol : (crossLocalCoord tag k side).2.2.1
          · rw [hcol] at hv' hloc
            exact Or.inr ⟨congrArg Prod.fst hv', congrArg Prod.snd hv' ▸ hloc⟩
          · rw [hcol] at hv' hloc
            exact Or.inl ⟨congrArg Prod.fst hv', congrArg Prod.snd hv' ▸ hloc⟩
  · rintro (⟨hv, hc⟩ | ⟨hv, hc⟩)
    · rw [← Prod.eta v, hv]; exact isOccupied_cross_left_of_crossColOcc hij hr hc
    · rw [← Prod.eta v, hv]
      exact isOccupied_cross_left_of_crossColOcc hij.symm (hr.trans Sym2.eq_swap) hc

private lemma not_withinOccPred_opp :
    ¬ withinOccPred 0 1 3 ∧ ¬ withinOccPred 2 3 0 ∧ ¬ withinOccPred 3 4 1 := by
  decide

private lemma not_crossColOcc_oppF : ∀ k : ZMod 5, ¬ crossColOcc k (k + 1) (k + 3) := by
  decide

private lemma not_crossColOcc_oppH : ∀ k : ZMod 5, ¬ crossColOcc k (k + 2) (k + 4) := by
  decide

/-- Condition 2 fails for `k5tAugGraph t`: no $2$-edge has both opposite cells occupied. -/
theorem not_hasCond2_k5tAugGraph (t : ℕ) : ¬ (k5tAugGraph t).HasCond2 := by
  rw [AugmentedBipartiteGraph.hasCond2_def, edges2_k5tAugGraph]
  rintro ⟨e, he, r₁, r₂, c₁, c₂, heq, -, -, ho₁, ho₂⟩
  have hopp_not : ∀ {p₁ p₂ : CompleteEdge (K5tVert t)} {q₁ q₂ : K5tVert t},
      e.1 = s((p₁, q₁), (p₂, q₂)) →
      ¬ ((k5tAugGraph t).IsOccupied (p₁, q₂) ∧ (k5tAugGraph t).IsOccupied (p₂, q₁)) → False :=
    fun hs hnot ↦ by
      rcases Sym2.eq_iff.mp (heq.symm.trans hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact hnot ⟨ho₁, ho₂⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact hnot ⟨ho₂, ho₁⟩
  rcases mem_k5tEdges2.mp he with hw | hcr
  · obtain ⟨b, rfl | rfl | rfl⟩ := mem_k5tWithinEdges.mp hw
    · exact hopp_not (coe_k5tWithinEdge1 b) fun ⟨h1, _⟩ ↦
        not_withinOccPred_opp.1 ((isOccupied_within_iff b 0 1 rfl (b, 3)).mp h1).2
    · exact hopp_not (coe_k5tWithinEdge2 b) fun ⟨_, h2⟩ ↦
        not_withinOccPred_opp.2.1 ((isOccupied_within_iff b 2 3 rfl (b, 0)).mp h2).2
    · exact hopp_not (coe_k5tWithinEdge3 b) fun ⟨_, h2⟩ ↦
        not_withinOccPred_opp.2.2 ((isOccupied_within_iff b 3 4 rfl (b, 1)).mp h2).2
  · obtain ⟨i, j, hij, k, rfl | rfl⟩ := mem_k5tCrossEdges.mp hcr
    · exact hopp_not (coe_k5tCrossEdgeF i j hij k) fun ⟨h1, _⟩ ↦ by
        rcases (isOccupied_cross_iff hij k (k + 1) rfl (i, k + 3)).mp h1 with ⟨_, hc⟩ | ⟨hji, _⟩
        · exact not_crossColOcc_oppF k hc
        · exact hij hji
    · exact hopp_not (coe_k5tCrossEdgeH i j hij k) fun ⟨h1, _⟩ ↦ by
        rcases (isOccupied_cross_iff hij k (k + 2) rfl (i, k + 4)).mp h1 with ⟨_, hc⟩ | ⟨hji, _⟩
        · exact not_crossColOcc_oppH k hc
        · exact hij hji

private lemma within_c3_col_forced :
    (∀ z : ZMod 5, z ≠ 2 → z ≠ 3 → withinOccPred 0 1 z → withinOccPred 0 2 z → z = 0) ∧
    (∀ z : ZMod 5, z ≠ 0 → z ≠ 1 → withinOccPred 1 3 z → withinOccPred 2 3 z → z = 3) ∧
    (∀ z : ZMod 5, z ≠ 1 → z ≠ 2 → withinOccPred 2 4 z → withinOccPred 3 4 z → z = 4) :=
  ⟨by decide, by decide, by decide⟩

private lemma within_c3_not_within_triple :
    (∀ u w : ZMod 5, u ≠ w → s(u, w) ≠ s(0, 1) → s(u, w) ≠ s(0, 2) →
      ¬ (withinOccPred u w 0 ∧ withinOccPred u w 2 ∧ withinOccPred u w 3)) ∧
    (∀ u w : ZMod 5, u ≠ w → s(u, w) ≠ s(1, 3) → s(u, w) ≠ s(2, 3) →
      ¬ (withinOccPred u w 3 ∧ withinOccPred u w 0 ∧ withinOccPred u w 1)) ∧
    (∀ u w : ZMod 5, u ≠ w → s(u, w) ≠ s(2, 4) → s(u, w) ≠ s(3, 4) →
      ¬ (withinOccPred u w 4 ∧ withinOccPred u w 1 ∧ withinOccPred u w 2)) :=
  ⟨by decide, by decide, by decide⟩

private lemma within_c3_not_cross_triple :
    (∀ x y : ZMod 5, ¬ (crossColOcc x y 0 ∧ crossColOcc x y 2 ∧ crossColOcc x y 3)) ∧
    (∀ x y : ZMod 5, ¬ (crossColOcc x y 3 ∧ crossColOcc x y 0 ∧ crossColOcc x y 1)) ∧
    (∀ x y : ZMod 5, ¬ (crossColOcc x y 4 ∧ crossColOcc x y 1 ∧ crossColOcc x y 2)) :=
  ⟨by decide, by decide, by decide⟩

private lemma crossF_c3_not_both :
    (∀ k z : ZMod 5, ¬ (crossColOcc k (k + 1) z ∧ crossColOcc (k + 1) (k + 2) z)) ∧
    (∀ k z : ZMod 5, z ≠ k + 2 →
      ¬ (crossColOcc (k + 1) k z ∧ crossColOcc (k + 2) (k + 1) z)) :=
  ⟨by decide, by decide⟩

private lemma crossH_c3_not_both :
    (∀ k z : ZMod 5, ¬ (crossColOcc k (k + 2) z ∧ crossColOcc (k + 1) (k + 3) z)) ∧
    (∀ k z : ZMod 5, z ≠ k + 3 →
      ¬ (crossColOcc (k + 2) k z ∧ crossColOcc (k + 3) (k + 1) z)) :=
  ⟨by decide, by decide⟩

private lemma not_within_row_triple {t : ℕ} (b : Fin t) {x₁ y₁ x₂ y₂ z z₁ z₂ : ZMod 5}
    (hw_not : ∀ u w : ZMod 5, u ≠ w → s(u, w) ≠ s(x₁, y₁) → s(u, w) ≠ s(x₂, y₂) →
      ¬ (withinOccPred u w z ∧ withinOccPred u w z₁ ∧ withinOccPred u w z₂))
    (hc_not : ∀ x y : ZMod 5, ¬ (crossColOcc x y z ∧ crossColOcc x y z₁ ∧ crossColOcc x y z₂))
    {r₃ : CompleteEdge (K5tVert t)}
    (hr₃_1 : r₃.1 ≠ s((b, x₁), (b, y₁))) (hr₃_2 : r₃.1 ≠ s((b, x₂), (b, y₂)))
    (ho_z : (k5tAugGraph t).IsOccupied (r₃, (b, z)))
    (ho_1 : (k5tAugGraph t).IsOccupied (r₃, (b, z₁)))
    (ho_2 : (k5tAugGraph t).IsOccupied (r₃, (b, z₂))) : False := by
  obtain ⟨⟨⟨b₁, u⟩, ⟨b₂, w⟩⟩, hrep⟩ := Quot.exists_rep r₃.1
  have hr₃_eq : r₃.1 = s((b₁, u), (b₂, w)) := hrep.symm
  by_cases hb : b₁ = b₂
  · subst hb
    have huw : u ≠ w := fun h ↦ r₃.2 (hr₃_eq ▸ Sym2.mk_isDiag_iff.mpr (Prod.ext rfl h))
    obtain ⟨hb_eq, hw0⟩ := (isOccupied_within_iff b₁ u w hr₃_eq (b, z)).mp ho_z
    subst hb_eq
    have hw1 := ((isOccupied_within_iff b u w hr₃_eq (b, z₁)).mp ho_1).2
    have hw2 := ((isOccupied_within_iff b u w hr₃_eq (b, z₂)).mp ho_2).2
    have hne1 : s(u, w) ≠ s(x₁, y₁) := fun h ↦ hr₃_1 <| by
      rw [hr₃_eq]; simpa [Sym2.map_mk] using congrArg (Sym2.map (Prod.mk b)) h
    have hne2 : s(u, w) ≠ s(x₂, y₂) := fun h ↦ hr₃_2 <| by
      rw [hr₃_eq]; simpa [Sym2.map_mk] using congrArg (Sym2.map (Prod.mk b)) h
    exact hw_not u w huw hne1 hne2 ⟨hw0, hw1, hw2⟩
  · rcases (isOccupied_cross_iff hb u w hr₃_eq (b, z)).mp ho_z with ⟨rfl, hc0⟩ | ⟨rfl, hc0⟩
    · have hc1 := ((isOccupied_cross_iff hb u w hr₃_eq (b, z₁)).mp ho_1).resolve_right
        fun h ↦ hb h.1
      have hc2 := ((isOccupied_cross_iff hb u w hr₃_eq (b, z₂)).mp ho_2).resolve_right
        fun h ↦ hb h.1
      exact hc_not u w ⟨hc0, hc1.2, hc2.2⟩
    · have hc1 := ((isOccupied_cross_iff hb u w hr₃_eq (b, z₁)).mp ho_1).resolve_left
        fun h ↦ hb h.1.symm
      have hc2 := ((isOccupied_cross_iff hb u w hr₃_eq (b, z₂)).mp ho_2).resolve_left
        fun h ↦ hb h.1.symm
      exact hc_not w u ⟨hc0, hc1.2, hc2.2⟩

/-- Condition 3 fails for `k5tAugGraph t`: no $2$-edge completes a five-cell generalized
$C_4$-configuration. -/
theorem not_hasCond3_k5tAugGraph (t : ℕ) : ¬ (k5tAugGraph t).HasCond3 := by
  rw [AugmentedBipartiteGraph.hasCond3_iff, edges2_k5tAugGraph]
  rintro ⟨e, he, r₁, r₂, r₃, c₁, c₂, l, heq, hr₃₁, hr₃₂, hlc₁, hlc₂, o_kl, o_kj, o_kq, o_il, o_pl⟩
  have hsym : ∀ {p₁ p₂ : CompleteEdge (K5tVert t)} {q₁ q₂ : K5tVert t},
      e.1 = s((p₁, q₁), (p₂, q₂)) →
      (r₃ ≠ p₁ → r₃ ≠ p₂ → l ≠ q₁ → l ≠ q₂ →
        (k5tAugGraph t).IsOccupied (r₃, l) →
        (k5tAugGraph t).IsOccupied (r₃, q₁) →
        (k5tAugGraph t).IsOccupied (r₃, q₂) →
        (k5tAugGraph t).IsOccupied (p₁, l) →
        (k5tAugGraph t).IsOccupied (p₂, l) → False) → False :=
    fun hs H ↦ by
      rcases Sym2.eq_iff.mp (heq.symm.trans hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact H hr₃₁ hr₃₂ hlc₁ hlc₂ o_kl o_kj o_kq o_il o_pl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact H hr₃₂ hr₃₁ hlc₂ hlc₁ o_kl o_kq o_kj o_pl o_il
  rcases mem_k5tEdges2.mp he with hw | hcr
  · obtain ⟨b, rfl | rfl | rfl⟩ := mem_k5tWithinEdges.mp hw
    · refine hsym (coe_k5tWithinEdge1 b) fun h31 h32 hl1 hl2 okl okj okq oil opl ↦ ?_
      obtain ⟨hb_l, hw1⟩ := (isOccupied_within_iff b 0 1 rfl l).mp oil
      have hw2 := ((isOccupied_within_iff b 0 2 rfl l).mp opl).2
      have hz0 : l.2 = 0 := within_c3_col_forced.1 l.2
        (fun h ↦ hl1 (Prod.ext hb_l h)) (fun h ↦ hl2 (Prod.ext hb_l h)) hw1 hw2
      have hl_eq : l = (b, 0) := Prod.ext hb_l hz0
      rw [hl_eq] at okl
      exact not_within_row_triple b within_c3_not_within_triple.1
        within_c3_not_cross_triple.1 (fun h ↦ h31 (Subtype.ext h)) (fun h ↦ h32 (Subtype.ext h))
        okl okj okq
    · refine hsym (coe_k5tWithinEdge2 b) fun h31 h32 hl1 hl2 okl okj okq oil opl ↦ ?_
      obtain ⟨hb_l, hw1⟩ := (isOccupied_within_iff b 1 3 rfl l).mp oil
      have hw2 := ((isOccupied_within_iff b 2 3 rfl l).mp opl).2
      have hz3 : l.2 = 3 := within_c3_col_forced.2.1 l.2
        (fun h ↦ hl1 (Prod.ext hb_l h)) (fun h ↦ hl2 (Prod.ext hb_l h)) hw1 hw2
      have hl_eq : l = (b, 3) := Prod.ext hb_l hz3
      rw [hl_eq] at okl
      exact not_within_row_triple b within_c3_not_within_triple.2.1
        within_c3_not_cross_triple.2.1 (fun h ↦ h31 (Subtype.ext h)) (fun h ↦ h32 (Subtype.ext h))
        okl okj okq
    · refine hsym (coe_k5tWithinEdge3 b) fun h31 h32 hl1 hl2 okl okj okq oil opl ↦ ?_
      obtain ⟨hb_l, hw1⟩ := (isOccupied_within_iff b 2 4 rfl l).mp oil
      have hw2 := ((isOccupied_within_iff b 3 4 rfl l).mp opl).2
      have hz4 : l.2 = 4 := within_c3_col_forced.2.2 l.2
        (fun h ↦ hl1 (Prod.ext hb_l h)) (fun h ↦ hl2 (Prod.ext hb_l h)) hw1 hw2
      have hl_eq : l = (b, 4) := Prod.ext hb_l hz4
      rw [hl_eq] at okl
      exact not_within_row_triple b within_c3_not_within_triple.2.2
        within_c3_not_cross_triple.2.2 (fun h ↦ h31 (Subtype.ext h)) (fun h ↦ h32 (Subtype.ext h))
        okl okj okq
  · obtain ⟨i, j, hij, k, rfl | rfl⟩ := mem_k5tCrossEdges.mp hcr
    · refine hsym (coe_k5tCrossEdgeF i j hij k) fun _ _ hl1 _ _ _ _ oil opl ↦ ?_
      rcases (isOccupied_cross_iff hij k (k + 1) rfl l).mp oil with ⟨hli, hc1⟩ | ⟨hlj, hc1⟩
      · have hc2 := ((isOccupied_cross_iff hij (k + 1) (k + 2) rfl l).mp opl).resolve_right
          fun h ↦ hij (hli.symm.trans h.1)
        exact crossF_c3_not_both.1 k l.2 ⟨hc1, hc2.2⟩
      · have hc2 := ((isOccupied_cross_iff hij (k + 1) (k + 2) rfl l).mp opl).resolve_left
          fun h ↦ hij (h.1.symm.trans hlj)
        exact crossF_c3_not_both.2 k l.2 (fun h ↦ hl1 (Prod.ext hlj h)) ⟨hc1, hc2.2⟩
    · refine hsym (coe_k5tCrossEdgeH i j hij k) fun _ _ hl1 _ _ _ _ oil opl ↦ ?_
      rcases (isOccupied_cross_iff hij k (k + 2) rfl l).mp oil with ⟨hli, hc1⟩ | ⟨hlj, hc1⟩
      · have hc2 := ((isOccupied_cross_iff hij (k + 1) (k + 3) rfl l).mp opl).resolve_right
          fun h ↦ hij (hli.symm.trans h.1)
        exact crossH_c3_not_both.1 k l.2 ⟨hc1, hc2.2⟩
      · have hc2 := ((isOccupied_cross_iff hij (k + 1) (k + 3) rfl l).mp opl).resolve_left
          fun h ↦ hij (h.1.symm.trans hlj)
        exact crossH_c3_not_both.2 k l.2 (fun h ↦ hl1 (Prod.ext hlj h)) ⟨hc1, hc2.2⟩

/-- For every `t : ℕ`, `k5tAugGraph t` is an admissible limited augmented bipartite graph. -/
theorem isAdmissibleLimited_k5tAugGraph (t : ℕ) : (k5tAugGraph t).IsAdmissibleLimited := by
  rw [k5tAugGraph_def, isAdmissibleLimited_ofCompleteIncidence_iff]
  exact ⟨isSimple_k5tAugGraph t, not_hasCond2_k5tAugGraph t, not_hasCond3_k5tAugGraph t⟩

/-- Closed-form quadratic simplification `2 * (5 * t).choose 2 + 10 * t ^ 2 - 7 * t =
35 * t ^ 2 - 12 * t` for `1 ≤ t`. -/
theorem k5t_lower_bound_eq {t : ℕ} (ht : 1 ≤ t) :
    2 * (5 * t).choose 2 + 10 * t ^ 2 - 7 * t = 35 * t ^ 2 - 12 * t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h2 : 2 * (5 * (k + 1)).choose 2 = (5 * (k + 1)) * (5 * (k + 1) - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (5 * (k + 1))).two_dvd
  have hsub : 5 * (k + 1) - 1 = 5 * k + 4 := by omega
  rw [h2, hsub]
  have hpoly :
      (5 * (k + 1)) * (5 * k + 4) + 10 * (k + 1) ^ 2 + 12 * (k + 1) =
        35 * (k + 1) ^ 2 + 7 * (k + 1) := by ring
  omega

/-- For every `1 ≤ t`, the doubly simple biquadratic form of `k5tAugGraph t` has exact SOS rank
`35 * t ^ 2 - 12 * t`. -/
theorem biquadraticSosRankOf_doublySimpleForm_k5tAugGraph {t : ℕ} (ht : 1 ≤ t) :
    Optimization.SumOfSquares.biquadraticSosRankOf (k5tAugGraph t).doublySimpleForm =
      35 * t ^ 2 - 12 * t := by
  have hadm := isAdmissibleLimited_k5tAugGraph t
  rw [AugmentedBipartiteGraph.isAdmissibleLimited_def] at hadm
  rw [biquadraticSosRankOf_doublySimpleForm_eq_totalEdges (isSimple_k5tAugGraph t) hadm.2,
    AugmentedBipartiteGraph.totalEdges_def, edges1_k5tAugGraph, edges2_k5tAugGraph,
    card_completeIncidenceEdges1, card_k5tVert, card_k5tEdges2 ht, ← k5t_lower_bound_eq ht]
  have hle : 7 * t ≤ 10 * t ^ 2 := by nlinarith
  omega

end Admissibility

/-! ### 3. Main Quadratic $t$-Bounds and Asymptotic Gap Analysis -/

section MainBounds

/-- Binomial-plus-quadratic lower bound on `limitedZarankiewicz ((5 * t).choose 2) (5 * t)` for
every `1 ≤ t`. -/
theorem le_limitedZarankiewicz_k5t {t : ℕ} (ht : 1 ≤ t) :
    2 * (5 * t).choose 2 + 10 * t ^ 2 - 7 * t ≤
      limitedZarankiewicz ((5 * t).choose 2) (5 * t) := by
  have h := le_limitedZarankiewicz_of_ofCompleteIncidence (V := K5tVert t) (E₂ := k5tEdges2 t)
    (isSimple_k5tAugGraph t) (not_hasCond2_k5tAugGraph t) (not_hasCond3_k5tAugGraph t)
  rw [card_k5tVert, card_k5tEdges2 ht] at h
  have hle : 7 * t ≤ 10 * t ^ 2 := by nlinarith
  omega

/-- Quadratic lower bound `35 * t ^ 2 - 12 * t ≤ limitedZarankiewicz ((5 * t).choose 2) (5 * t)`
for every `1 ≤ t`. -/
theorem thirtyFive_mul_sq_sub_twelve_mul_le_limitedZarankiewicz_k5t {t : ℕ} (ht : 1 ≤ t) :
    35 * t ^ 2 - 12 * t ≤ limitedZarankiewicz ((5 * t).choose 2) (5 * t) :=
  k5t_lower_bound_eq ht ▸ le_limitedZarankiewicz_k5t ht

/-- Binomial-plus-quadratic lower bound on `maxBiquadraticSosRank ((5 * t).choose 2) (5 * t)` for
every `1 ≤ t`. -/
theorem le_maxBiquadraticSosRank_k5t {t : ℕ} (ht : 1 ≤ t) :
    2 * (5 * t).choose 2 + 10 * t ^ 2 - 7 * t ≤
      Optimization.SumOfSquares.maxBiquadraticSosRank ((5 * t).choose 2) (5 * t) :=
  (le_limitedZarankiewicz_k5t ht).trans (limitedZarankiewicz_le_maxBiquadraticSosRank _ _)

/-- Quadratic lower bound `35 * t ^ 2 - 12 * t ≤ maxBiquadraticSosRank ((5 * t).choose 2) (5 * t)`
for every `1 ≤ t`. -/
theorem thirtyFive_mul_sq_sub_twelve_mul_le_maxBiquadraticSosRank_k5t {t : ℕ} (ht : 1 ≤ t) :
    35 * t ^ 2 - 12 * t ≤
      Optimization.SumOfSquares.maxBiquadraticSosRank ((5 * t).choose 2) (5 * t) :=
  k5t_lower_bound_eq ht ▸ le_maxBiquadraticSosRank_k5t ht

/-- Exact classical Zarankiewicz value `zarankiewicz ((5 * t).choose 2) (5 * t) 2 2 =
25 * t ^ 2 - 5 * t` for every `t : ℕ`. -/
theorem zarankiewicz_k5t_eq (t : ℕ) :
    zarankiewicz ((5 * t).choose 2) (5 * t) 2 2 = 25 * t ^ 2 - 5 * t := by
  rw [zarankiewicz_choose_two_two_two]
  cases t with
  | zero => simp
  | succ k =>
    have h2 : 2 * (5 * (k + 1)).choose 2 = (5 * (k + 1)) * (5 * (k + 1) - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (5 * (k + 1))).two_dvd
    have hsub : 5 * (k + 1) - 1 = 5 * k + 4 := by omega
    rw [h2, hsub]
    have hpoly : (5 * (k + 1)) * (5 * k + 4) + 5 * (k + 1) = 25 * (k + 1) ^ 2 := by ring
    omega

/-- Algebraic cancellation `(10 * t ^ 2 - 7 * t) / (25 * t ^ 2 - 5 * t) =
(10 * t - 7) / (25 * t - 5)` over `ℝ` for `1 ≤ t`. -/
theorem k5t_sharp_gap_ratio_eq {t : ℕ} (ht : 1 ≤ t) :
    (10 * (t : ℝ) ^ 2 - 7 * (t : ℝ)) / (25 * (t : ℝ) ^ 2 - 5 * (t : ℝ)) =
      (10 * (t : ℝ) - 7) / (25 * (t : ℝ) - 5) := by
  have ht_pos : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have ht_ne : (t : ℝ) ≠ 0 := by linarith
  have hden_ne : 25 * (t : ℝ) - 5 ≠ 0 := by linarith
  have hden2_ne : 25 * (t : ℝ) ^ 2 - 5 * (t : ℝ) ≠ 0 := by nlinarith
  field_simp

/-- Sharp relative gap lower bound `(10 * t - 7) / (25 * t - 5) ≤ (z_L - z) / z` at
`m = (5 * t).choose 2` and `n = 5 * t` for every `1 ≤ t`. -/
theorem k5t_relative_gap_ge_sharp {t : ℕ} (ht : 1 ≤ t) :
    (10 * (t : ℝ) - 7) / (25 * (t : ℝ) - 5) ≤
      ((limitedZarankiewicz ((5 * t).choose 2) (5 * t) : ℝ) -
          (zarankiewicz ((5 * t).choose 2) (5 * t) 2 2 : ℝ)) /
        (zarankiewicz ((5 * t).choose 2) (5 * t) 2 2 : ℝ) := by
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hz_nat := zarankiewicz_k5t_eq t
  have hz_le : 5 * t ≤ 25 * t ^ 2 := by nlinarith
  have hz_real : (zarankiewicz ((5 * t).choose 2) (5 * t) 2 2 : ℝ) =
      25 * (t : ℝ) ^ 2 - 5 * (t : ℝ) := by
    rw [hz_nat, Nat.cast_sub hz_le]; push_cast; ring
  have hzL_le : 12 * t ≤ 35 * t ^ 2 := by nlinarith
  have hzL_real : 35 * (t : ℝ) ^ 2 - 12 * (t : ℝ) ≤
      (limitedZarankiewicz ((5 * t).choose 2) (5 * t) : ℝ) := by
    have hcast : ((35 * t ^ 2 - 12 * t : ℕ) : ℝ) ≤
        (limitedZarankiewicz ((5 * t).choose 2) (5 * t) : ℝ) := by
      exact_mod_cast thirtyFive_mul_sq_sub_twelve_mul_le_limitedZarankiewicz_k5t ht
    rw [Nat.cast_sub hzL_le] at hcast
    push_cast at hcast
    exact hcast
  have hz_pos : 0 < 25 * (t : ℝ) ^ 2 - 5 * (t : ℝ) := by nlinarith
  rw [hz_real, ← k5t_sharp_gap_ratio_eq ht]
  exact div_le_div_of_nonneg_right (by linarith) hz_pos.le

/-- Algebraic cancellation `(10 * t ^ 2 - 12 * t) / (25 * t ^ 2 - 5 * t) =
(10 * t - 12) / (25 * t - 5)` over `ℝ` for `1 ≤ t`. -/
theorem k5t_displayed_gap_ratio_eq {t : ℕ} (ht : 1 ≤ t) :
    (10 * (t : ℝ) ^ 2 - 12 * (t : ℝ)) / (25 * (t : ℝ) ^ 2 - 5 * (t : ℝ)) =
      (10 * (t : ℝ) - 12) / (25 * (t : ℝ) - 5) := by
  have ht_pos : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have ht_ne : (t : ℝ) ≠ 0 := by linarith
  have hden_ne : 25 * (t : ℝ) - 5 ≠ 0 := by linarith
  have hden2_ne : 25 * (t : ℝ) ^ 2 - 5 * (t : ℝ) ≠ 0 := by nlinarith
  field_simp

/-- Displayed relative gap lower bound `(10 * t - 12) / (25 * t - 5) ≤ (z_L - z) / z` at
`m = (5 * t).choose 2` and `n = 5 * t` for every `1 ≤ t`. -/
theorem k5t_relative_gap_ge_displayed {t : ℕ} (ht : 1 ≤ t) :
    (10 * (t : ℝ) - 12) / (25 * (t : ℝ) - 5) ≤
      ((limitedZarankiewicz ((5 * t).choose 2) (5 * t) : ℝ) -
          (zarankiewicz ((5 * t).choose 2) (5 * t) 2 2 : ℝ)) /
        (zarankiewicz ((5 * t).choose 2) (5 * t) 2 2 : ℝ) := by
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hle : (10 * (t : ℝ) - 12) / (25 * (t : ℝ) - 5) ≤
      (10 * (t : ℝ) - 7) / (25 * (t : ℝ) - 5) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact hle.trans (k5t_relative_gap_ge_sharp ht)

private lemma tendsto_k5t_gap_aux (c : ℝ) :
    Filter.Tendsto (fun t : ℕ ↦ (10 * (t : ℝ) - c) / (25 * (t : ℝ) - 5))
      Filter.atTop (nhds ((2 : ℝ) / 5)) := by
  have hden : Filter.Tendsto (fun t : ℕ ↦ 25 * (t : ℝ) - 5) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-5 : ℝ)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 25))
  have hrem : Filter.Tendsto (fun t : ℕ ↦ (2 - c) * (25 * (t : ℝ) - 5)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hden).const_mul (2 - c)
  have hlim : Filter.Tendsto (fun t : ℕ ↦ (2 : ℝ) / 5 + (2 - c) / (25 * (t : ℝ) - 5))
      Filter.atTop (nhds ((2 : ℝ) / 5)) := by
    simpa [div_eq_mul_inv] using hrem.const_add ((2 : ℝ) / 5)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with t ht
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hne : 25 * (t : ℝ) - 5 ≠ 0 := by linarith
  field_simp
  ring

/-- The sharp relative gap lower bound `(10 * t - 7) / (25 * t - 5)` converges to `2 / 5` as
`t → ∞`. -/
theorem tendsto_k5t_sharp_gap_lower_bound :
    Filter.Tendsto (fun t : ℕ ↦ (10 * (t : ℝ) - 7) / (25 * (t : ℝ) - 5))
      Filter.atTop (nhds ((2 : ℝ) / 5)) :=
  tendsto_k5t_gap_aux 7

/-- The displayed relative gap lower bound `(10 * t - 12) / (25 * t - 5)` converges to `2 / 5` as
`t → ∞`. -/
theorem tendsto_k5t_displayed_gap_lower_bound :
    Filter.Tendsto (fun t : ℕ ↦ (10 * (t : ℝ) - 12) / (25 * (t : ℝ) - 5))
      Filter.atTop (nhds ((2 : ℝ) / 5)) :=
  tendsto_k5t_gap_aux 12

end MainBounds

/-! ### 4. Concrete Numerical Specializations -/

section ConcreteSpecializations

/-- Specialization at `t = 1`: `23 ≤ limitedZarankiewicz 10 5`. -/
theorem twentyThree_le_limitedZarankiewicz_ten_five : 23 ≤ limitedZarankiewicz 10 5 := by
  have h := thirtyFive_mul_sq_sub_twelve_mul_le_limitedZarankiewicz_k5t (t := 1) le_rfl
  have hc : (5 * 1).choose 2 = 10 := by decide
  simpa [hc] using h

/-- Specialization at `t = 2`: `116 ≤ limitedZarankiewicz 45 10`. -/
theorem oneHundredSixteen_le_limitedZarankiewicz_fortyFive_ten :
    116 ≤ limitedZarankiewicz 45 10 := by
  have h := thirtyFive_mul_sq_sub_twelve_mul_le_limitedZarankiewicz_k5t (t := 2) (by decide)
  have hc : (5 * 2).choose 2 = 45 := by decide
  simpa [hc] using h

/-- Specialization at `t = 3`: `279 ≤ limitedZarankiewicz 105 15`. -/
theorem twoHundredSeventyNine_le_limitedZarankiewicz_oneHundredFive_fifteen :
    279 ≤ limitedZarankiewicz 105 15 := by
  have h := thirtyFive_mul_sq_sub_twelve_mul_le_limitedZarankiewicz_k5t (t := 3) (by decide)
  have hc : (5 * 3).choose 2 = 105 := by decide
  simpa [hc] using h

/-- Specialization at `t = 4`: `512 ≤ limitedZarankiewicz 190 20`. -/
theorem fiveHundredTwelve_le_limitedZarankiewicz_oneHundredNinety_twenty :
    512 ≤ limitedZarankiewicz 190 20 := by
  have h := thirtyFive_mul_sq_sub_twelve_mul_le_limitedZarankiewicz_k5t (t := 4) (by decide)
  have hc : (5 * 4).choose 2 = 190 := by decide
  simpa [hc] using h

/-- Excess-row lower bound `279 ≤ limitedZarankiewicz 210 15`
(via `zarankiewicz 210 15 2 2 = 315`). -/
theorem twoHundredSeventyNine_le_limitedZarankiewicz_twoHundredTen_fifteen :
    279 ≤ limitedZarankiewicz 210 15 := by
  have hz : zarankiewicz 210 15 2 2 = 210 + (15 : ℕ).choose 2 :=
    zarankiewicz_eq_add_choose_two (by decide) (by decide)
  have hle : 279 ≤ zarankiewicz 210 15 2 2 := by rw [hz]; decide
  exact hle.trans (zarankiewicz_le_limitedZarankiewicz 210 15)

/-- Excess-row lower bound `512 ≤ limitedZarankiewicz 380 20`
(via `zarankiewicz 380 20 2 2 = 570`). -/
theorem fiveHundredTwelve_le_limitedZarankiewicz_threeHundredEighty_twenty :
    512 ≤ limitedZarankiewicz 380 20 := by
  have hz : zarankiewicz 380 20 2 2 = 380 + (20 : ℕ).choose 2 :=
    zarankiewicz_eq_add_choose_two (by decide) (by decide)
  have hle : 512 ≤ zarankiewicz 380 20 2 2 := by rw [hz]; decide
  exact hle.trans (zarankiewicz_le_limitedZarankiewicz 380 20)

end ConcreteSpecializations

end Papers.arxiv_2609_07227
