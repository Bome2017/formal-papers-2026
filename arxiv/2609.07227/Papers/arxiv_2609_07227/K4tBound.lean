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
# Quadratic $t$-Bound for $K_{4t}$ and Exact Value $z_L(6, 4) = 14$

This module formalizes the $\mathbb{Z}_4$-block complete-incidence construction on $K_{4t}$, the
resulting quadratic lower bounds for $z_L(\binom{4t}{2}, 4t)$ and
$\mathrm{BSR}(\binom{4t}{2}, 4t)$ with asymptotic relative gap limit $1/4$, and the exact base-case
evaluation $z_L(6, 4) = 14$ from Hanxin Liu and Yisheng Song, *New Bounds for Limited Zarankiewicz
Numbers from $K_{5t}$ Blocks* (`arXiv:2609.07227v1`, Sections 1–2) under standard Lean axioms:

1. **Explicit $\mathbb{Z}_4$-block construction on $K_{4t}$**: on the vertex set
   `K4tVert t = Fin t × ZMod 4` of cardinality $4t$, we construct $2t$ nondegenerate
   within-block $2$-edges (`k4tWithinEdges t`) and $4t(t - 1) = 8\binom{t}{2}$
   nondegenerate cross-block $2$-edges (`k4tCrossEdges t`), forming
   `k4tEdges2 t` of cardinality $4t^2 - 2t$ (for $t \ge 1$) and its complete-incidence
   augmentation `k4tAugGraph t`. We prove nondegeneracy, simplicity, absence of
   Conditions 2 and 3, and full admissibility (`isAdmissibleLimited_k4tAugGraph`).
2. **Quadratic $t$-bound and asymptotic relative gap**: for every integer $t \ge 1$,
   `2 * (4 * t).choose 2 + 4 * t ^ 2 - 2 * t = 20 * t ^ 2 - 6 * t` bounds both
   `limitedZarankiewicz ((4 * t).choose 2) (4 * t)` and
   `maxBiquadraticSosRank ((4 * t).choose 2) (4 * t)` from below, and the relative gap
   `(z_L - z) / z` is bounded below by `(2 * t - 1) / (8 * t - 2)`, which converges to $1 / 4$ as
   $t \to \infty$.
3. **Exact small value $z_L(6, 4) = 14$**: combining the $t = 1$ lower bound with a combinatorial
   extremal-uniqueness and missing-column pigeonhole proof that every admissible $2$-edge set on
   $K_4$ has cardinality at most $2$, we establish `limitedZarankiewicz 6 4 = 14`.

## Main declarations

- `Papers.arxiv_2609_07227.K4tVert`, `Papers.arxiv_2609_07227.card_k4tVert`,
  `Papers.arxiv_2609_07227.k4tCompleteEdge`
- `Papers.arxiv_2609_07227.k4tWithinEdge1`, `Papers.arxiv_2609_07227.k4tWithinEdge2`,
  `Papers.arxiv_2609_07227.k4tWithinEdges`, `Papers.arxiv_2609_07227.card_k4tWithinEdges`
- `Papers.arxiv_2609_07227.k4tCrossEdge`, `Papers.arxiv_2609_07227.k4tCrossEdges`,
  `Papers.arxiv_2609_07227.card_k4tCrossEdges`
- `Papers.arxiv_2609_07227.k4tEdges2`, `Papers.arxiv_2609_07227.k4tAugGraph`,
  `Papers.arxiv_2609_07227.forall_isNondegenerate_k4tEdges2`,
  `Papers.arxiv_2609_07227.card_k4tEdges2`, `Papers.arxiv_2609_07227.isSimple_k4tAugGraph`,
  `Papers.arxiv_2609_07227.not_hasCond2_k4tAugGraph`,
  `Papers.arxiv_2609_07227.not_hasCond3_k4tAugGraph`,
  `Papers.arxiv_2609_07227.isAdmissibleLimited_k4tAugGraph`
- `Papers.arxiv_2609_07227.k4t_lower_bound_eq`,
  `Papers.arxiv_2609_07227.le_limitedZarankiewicz_k4t`,
  `Papers.arxiv_2609_07227.twenty_mul_sq_sub_six_mul_le_limitedZarankiewicz_k4t`,
  `Papers.arxiv_2609_07227.le_maxBiquadraticSosRank_k4t`,
  `Papers.arxiv_2609_07227.twenty_mul_sq_sub_six_mul_le_maxBiquadraticSosRank_k4t`,
  `Papers.arxiv_2609_07227.zarankiewicz_k4t_eq`, `Papers.arxiv_2609_07227.k4t_gap_ratio_eq`,
  `Papers.arxiv_2609_07227.k4t_relative_gap_ge`,
  `Papers.arxiv_2609_07227.tendsto_k4t_relative_gap_lower_bound`
- `Papers.arxiv_2609_07227.le_limitedZarankiewicz_six_four`,
  `Papers.arxiv_2609_07227.limitedZarankiewicz_six_four_le`,
  `Papers.arxiv_2609_07227.limitedZarankiewicz_six_four`,
  `Papers.arxiv_2609_07227.limitedZarankiewicz_four_six`,
  `Papers.arxiv_2609_07227.fourteen_le_maxBiquadraticSosRank_six_four`

## Source correspondence

All references below correspond to `arXiv:2609.07227v1`
(`New_Bounds_for_Limited_Zarankiewicz_Numbers_from_K__5t__Blocks.tex`
):

- Section 1 (lines 134–149): `limitedZarankiewicz_six_four`,
  `twenty_mul_sq_sub_six_mul_le_limitedZarankiewicz_k4t`,
  `twenty_mul_sq_sub_six_mul_le_maxBiquadraticSosRank_k4t`.
- Theorem `\label{T1}` (lines 204–226): `K4tVert`, `k4tEdges2`, `k4tAugGraph`,
  `isAdmissibleLimited_k4tAugGraph`, `k4t_lower_bound_eq`, `le_limitedZarankiewicz_k4t`,
  `le_maxBiquadraticSosRank_k4t`, `zarankiewicz_k4t_eq`, `k4t_gap_ratio_eq`,
  `k4t_relative_gap_ge`, `tendsto_k4t_relative_gap_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07227

open Finset SimpleGraph

/-! ### 1. Explicit $\mathbb{Z}_4$-Block Construction on $K_{4t}$ -/

section K4tConstruction

/-- Vertex type `Fin t × ZMod 4` for the $K_{4t}$ block construction, partitioning $4t$ vertices
into $t$ disjoint blocks of size $4$ labeled by `ZMod 4`. -/
abbrev K4tVert (t : ℕ) : Type := Fin t × ZMod 4

/-- The vertex type `K4tVert t` has cardinality `4 * t`. -/
theorem card_k4tVert (t : ℕ) : Fintype.card (K4tVert t) = 4 * t := by
  simp [K4tVert, mul_comm]

/-- Decidable equality instance on `CompleteEdge (K4tVert t)`. -/
instance instDecidableEqCompleteEdgeK4tVert (t : ℕ) :
    DecidableEq (CompleteEdge (K4tVert t)) :=
  inferInstanceAs (DecidableEq {e : Sym2 (Fin t × ZMod 4) // ¬ e.IsDiag})

/-- Decidable equality instance on `TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)`. -/
instance instDecidableEqTwoEdgeK4tVert (t : ℕ) :
    DecidableEq (TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)) :=
  inferInstanceAs (DecidableEq {e : Sym2 (CompleteEdge (K4tVert t) × K4tVert t) // ¬ e.IsDiag})

/-- Construct an unordered non-diagonal edge `{u, v} : CompleteEdge (K4tVert t)` from two distinct
vertices `u ≠ v` in `K4tVert t`. -/
def k4tCompleteEdge {t : ℕ} {u v : K4tVert t} (h : u ≠ v) : CompleteEdge (K4tVert t) :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- Definitional unfolding of `SimpleGraph.k4tCompleteEdge`. -/
theorem k4tCompleteEdge_def {t : ℕ} {u v : K4tVert t} (h : u ≠ v) :
    k4tCompleteEdge h = ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ := rfl

/-- Symmetry of `k4tCompleteEdge` in its two endpoints. -/
theorem k4tCompleteEdge_comm {t : ℕ} {u v : K4tVert t} (h : u ≠ v) :
    k4tCompleteEdge h = k4tCompleteEdge h.symm := Subtype.ext Sym2.eq_swap

@[simp, grind =] theorem mem_k4tCompleteEdge_iff {t : ℕ} {w u v : K4tVert t} (h : u ≠ v) :
    w ∈ (k4tCompleteEdge h).1 ↔ w = u ∨ w = v := Sym2.mem_iff

@[simp, grind =] theorem k4tCompleteEdge_eq_iff {t : ℕ} {u₁ v₁ u₂ v₂ : K4tVert t}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    k4tCompleteEdge h₁ = k4tCompleteEdge h₂ ↔ (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  simp [k4tCompleteEdge, Subtype.ext_iff]

private lemma exists_k4tCompleteEdge {t : ℕ} (r : CompleteEdge (K4tVert t)) :
    ∃ (u v : K4tVert t) (h : u ≠ v), r = k4tCompleteEdge h := by
  obtain ⟨⟨u, v⟩, hrep⟩ := Quot.exists_rep r.1
  exact ⟨u, v, fun h ↦ r.2 (hrep ▸ Sym2.mk_isDiag_iff.mpr h), Subtype.ext hrep.symm⟩

private lemma k4tVert_ne_of_right {t : ℕ} (b : Fin t) {x y : ZMod 4} (h : x ≠ y) :
    (b, x) ≠ (b, y) := fun heq ↦ h (Prod.mk.inj heq).2

private lemma k4tVert_ne_of_left {t : ℕ} {i j : Fin t} (hij : i ≠ j) (x y : ZMod 4) :
    (i, x) ≠ (j, y) := fun heq ↦ hij (Prod.mk.inj heq).1

/-- First within-block nondegenerate $2$-edge
`(((b, 0)(b, 1), (b, 2)); ((b, 0)(b, 2), (b, 3)))` in block `b : Fin t`. -/
def k4tWithinEdge1 {t : ℕ} (b : Fin t) : TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t) :=
  TwoEdge.mkOfNe (c₁ := (k4tCompleteEdge (by intro h; exact absurd (Prod.mk.inj h).2 (by decide) :
      (b, (0 : ZMod 4)) ≠ (b, 1)), (b, 2)))
    (c₂ := (k4tCompleteEdge (by intro h; exact absurd (Prod.mk.inj h).2 (by decide) :
      (b, (0 : ZMod 4)) ≠ (b, 2)), (b, 3)))
    (by intro h; exact absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))

/-- Definitional unfolding of `SimpleGraph.k4tWithinEdge1`. -/
theorem k4tWithinEdge1_def {t : ℕ} (b : Fin t) :
    k4tWithinEdge1 b =
      TwoEdge.mkOfNe
        (c₁ := (k4tCompleteEdge (by intro h; exact absurd (Prod.mk.inj h).2 (by decide) :
          (b, (0 : ZMod 4)) ≠ (b, 1)), (b, 2)))
        (c₂ := (k4tCompleteEdge (by intro h; exact absurd (Prod.mk.inj h).2 (by decide) :
          (b, (0 : ZMod 4)) ≠ (b, 2)), (b, 3)))
        (by intro h; exact absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)) := rfl

/-- Second within-block nondegenerate $2$-edge
`(((b, 0)(b, 3), (b, 1)); ((b, 1)(b, 3), (b, 2)))` in block `b : Fin t`. -/
def k4tWithinEdge2 {t : ℕ} (b : Fin t) : TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t) :=
  TwoEdge.mkOfNe (c₁ := (k4tCompleteEdge (by intro h; exact absurd (Prod.mk.inj h).2 (by decide) :
      (b, (0 : ZMod 4)) ≠ (b, 3)), (b, 1)))
    (c₂ := (k4tCompleteEdge (by intro h; exact absurd (Prod.mk.inj h).2 (by decide) :
      (b, (1 : ZMod 4)) ≠ (b, 3)), (b, 2)))
    (by intro h; exact absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide))

/-- Definitional unfolding of `SimpleGraph.k4tWithinEdge2`. -/
theorem k4tWithinEdge2_def {t : ℕ} (b : Fin t) :
    k4tWithinEdge2 b =
      TwoEdge.mkOfNe
        (c₁ := (k4tCompleteEdge (by intro h; exact absurd (Prod.mk.inj h).2 (by decide) :
          (b, (0 : ZMod 4)) ≠ (b, 3)), (b, 1)))
        (c₂ := (k4tCompleteEdge (by intro h; exact absurd (Prod.mk.inj h).2 (by decide) :
          (b, (1 : ZMod 4)) ≠ (b, 3)), (b, 2)))
        (by intro h; exact absurd (Prod.mk.inj (Prod.mk.inj h).2).2 (by decide)) := rfl

/-- Finite set of all $2t$ within-block $2$-edges across the $t$ blocks of `K4tVert t`. -/
def k4tWithinEdges (t : ℕ) : Finset (TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)) :=
  (Finset.univ.image k4tWithinEdge1) ∪ (Finset.univ.image k4tWithinEdge2)

/-- Definitional unfolding of `SimpleGraph.k4tWithinEdges`. -/
theorem k4tWithinEdges_def (t : ℕ) :
    k4tWithinEdges t = (Finset.univ.image k4tWithinEdge1) ∪ (Finset.univ.image k4tWithinEdge2) :=
  rfl

@[simp, grind =] theorem mem_k4tWithinEdges {t : ℕ}
    {e : TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)} :
    e ∈ k4tWithinEdges t ↔
      (∃ b : Fin t, k4tWithinEdge1 b = e) ∨ (∃ b : Fin t, k4tWithinEdge2 b = e) := by
  simp [k4tWithinEdges]

/-- Cross-block nondegenerate $2$-edge
`(((i, k)(j, k + 1), (j, k + 2)); ((i, k + 1)(j, k + 2), (i, k + 3)))` for ordered distinct block
indices `i ≠ j` in `Fin t` and cyclic shift `k : ZMod 4`. -/
def k4tCrossEdge {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 4) :
    TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t) :=
  TwoEdge.mkOfNe
    (c₁ := (k4tCompleteEdge (by intro h; exact hij (Prod.mk.inj h).1 :
      (i, k) ≠ (j, k + 1)), (j, k + 2)))
    (c₂ := (k4tCompleteEdge (by intro h; exact hij (Prod.mk.inj h).1 :
      (i, k + 1) ≠ (j, k + 2)), (i, k + 3)))
    (by intro h; exact hij.symm (Prod.mk.inj (Prod.mk.inj h).2).1)

/-- Definitional unfolding of `SimpleGraph.k4tCrossEdge`. -/
theorem k4tCrossEdge_def {t : ℕ} (i j : Fin t) (hij : i ≠ j) (k : ZMod 4) :
    k4tCrossEdge i j hij k =
      TwoEdge.mkOfNe
        (c₁ := (k4tCompleteEdge (by intro h; exact hij (Prod.mk.inj h).1 :
          (i, k) ≠ (j, k + 1)), (j, k + 2)))
        (c₂ := (k4tCompleteEdge (by intro h; exact hij (Prod.mk.inj h).1 :
          (i, k + 1) ≠ (j, k + 2)), (i, k + 3)))
        (by intro h; exact hij.symm (Prod.mk.inj (Prod.mk.inj h).2).1) := rfl

/-- Finite set of all $4t(t - 1) = 8\binom{t}{2}$ cross-block $2$-edges across all ordered pairs of
distinct blocks `i ≠ j` in `Fin t` and cyclic shifts `k : ZMod 4`. -/
def k4tCrossEdges (t : ℕ) : Finset (TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)) :=
  (Finset.univ : Finset ({p : Fin t × Fin t // p.1 ≠ p.2} × ZMod 4)).image
    fun q ↦ k4tCrossEdge q.1.1.1 q.1.1.2 q.1.2 q.2

/-- Definitional unfolding of `SimpleGraph.k4tCrossEdges`. -/
theorem k4tCrossEdges_def (t : ℕ) :
    k4tCrossEdges t =
      (Finset.univ : Finset ({p : Fin t × Fin t // p.1 ≠ p.2} × ZMod 4)).image
        (fun q ↦ k4tCrossEdge q.1.1.1 q.1.1.2 q.1.2 q.2) := rfl

@[simp, grind =] theorem mem_k4tCrossEdges {t : ℕ}
    {e : TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)} :
    e ∈ k4tCrossEdges t ↔
      ∃ (i j : Fin t) (hij : i ≠ j) (k : ZMod 4), k4tCrossEdge i j hij k = e := by
  simp only [k4tCrossEdges, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨⟨⟨i, j⟩, hij⟩, k⟩, h⟩ ↦ ⟨i, j, hij, k, h⟩,
    fun ⟨i, j, hij, k, h⟩ ↦ ⟨⟨⟨(i, j), hij⟩, k⟩, h⟩⟩

/-- Combined $2$-edge set `k4tWithinEdges t ∪ k4tCrossEdges t` on `K4tVert t`. -/
def k4tEdges2 (t : ℕ) : Finset (TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)) :=
  k4tWithinEdges t ∪ k4tCrossEdges t

/-- Definitional unfolding of `SimpleGraph.k4tEdges2`. -/
theorem k4tEdges2_def (t : ℕ) : k4tEdges2 t = k4tWithinEdges t ∪ k4tCrossEdges t := rfl

@[simp, grind =] theorem mem_k4tEdges2 {t : ℕ}
    {e : TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)} :
    e ∈ k4tEdges2 t ↔ e ∈ k4tWithinEdges t ∨ e ∈ k4tCrossEdges t := Finset.mem_union

/-- Complete-incidence augmented bipartite graph on `K4tVert t` with $2$-edge set `k4tEdges2 t`. -/
def k4tAugGraph (t : ℕ) : AugmentedBipartiteGraph (CompleteEdge (K4tVert t)) (K4tVert t) :=
  AugmentedBipartiteGraph.ofCompleteIncidence (K4tVert t) (k4tEdges2 t)

/-- Definitional unfolding of `SimpleGraph.k4tAugGraph`. -/
theorem k4tAugGraph_def (t : ℕ) :
    k4tAugGraph t = AugmentedBipartiteGraph.ofCompleteIncidence (K4tVert t) (k4tEdges2 t) := rfl

@[simp, grind =] theorem edges1_k4tAugGraph (t : ℕ) :
    (k4tAugGraph t).edges1 = completeIncidenceEdges1 (K4tVert t) := rfl

@[simp, grind =] theorem edges2_k4tAugGraph (t : ℕ) :
    (k4tAugGraph t).edges2 = k4tEdges2 t := rfl

/-! #### Cell-Membership, Nondegeneracy, Disjointness, and Exact Edge Counts -/

private lemma mem_k4tWithinEdge1_iff {t : ℕ} {b : Fin t}
    {c : CompleteEdge (K4tVert t) × K4tVert t} :
    c ∈ (k4tWithinEdge1 b).1 ↔
      c = (k4tCompleteEdge (k4tVert_ne_of_right b (by decide : (0 : ZMod 4) ≠ 1)), (b, 2)) ∨
      c = (k4tCompleteEdge (k4tVert_ne_of_right b (by decide : (0 : ZMod 4) ≠ 2)), (b, 3)) := by
  rw [k4tWithinEdge1_def, TwoEdge.mem_mkOfNe_iff]

private lemma mem_k4tWithinEdge2_iff {t : ℕ} {b : Fin t}
    {c : CompleteEdge (K4tVert t) × K4tVert t} :
    c ∈ (k4tWithinEdge2 b).1 ↔
      c = (k4tCompleteEdge (k4tVert_ne_of_right b (by decide : (0 : ZMod 4) ≠ 3)), (b, 1)) ∨
      c = (k4tCompleteEdge (k4tVert_ne_of_right b (by decide : (1 : ZMod 4) ≠ 3)), (b, 2)) := by
  rw [k4tWithinEdge2_def, TwoEdge.mem_mkOfNe_iff]

private lemma mem_k4tCrossEdge_iff {t : ℕ} {i j : Fin t} {hij : i ≠ j} {k : ZMod 4}
    {c : CompleteEdge (K4tVert t) × K4tVert t} :
    c ∈ (k4tCrossEdge i j hij k).1 ↔
      c = (k4tCompleteEdge (k4tVert_ne_of_left hij k (k + 1)), (j, k + 2)) ∨
      c = (k4tCompleteEdge (k4tVert_ne_of_left hij (k + 1) (k + 2)), (i, k + 3)) := by
  rw [k4tCrossEdge_def, TwoEdge.mem_mkOfNe_iff]

private lemma zmod4_add_one_ne (k : ZMod 4) : k ≠ k + 1 := by revert k; decide
private lemma zmod4_add_two_ne (k : ZMod 4) : k + 1 ≠ k + 2 := by revert k; decide
private lemma zmod4_add_three_ne_add_one (k : ZMod 4) : k + 3 ≠ k + 1 := by revert k; decide
private lemma zmod4_add_two_ne_add_three (k : ZMod 4) : k + 2 ≠ k + 3 := by revert k; decide
private lemma zmod4_sub_one_eq_add_three (x : ZMod 4) : x - 1 = x + 3 := by revert x; decide

/-- Every $2$-edge in `k4tEdges2 t` is nondegenerate. -/
theorem forall_isNondegenerate_k4tEdges2 (t : ℕ) :
    ∀ e ∈ k4tEdges2 t, e.IsNondegenerate := by
  intro e he
  rcases mem_k4tEdges2.mp he with hw | hc
  · rcases mem_k4tWithinEdges.mp hw with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [k4tWithinEdge1_def, TwoEdge.isNondegenerate_mkOfNe]
      refine ⟨?_, k4tVert_ne_of_right b (by decide)⟩
      rw [ne_eq, k4tCompleteEdge_eq_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact absurd (Prod.mk.inj h).2 (by decide)
    · rw [k4tWithinEdge2_def, TwoEdge.isNondegenerate_mkOfNe]
      refine ⟨?_, k4tVert_ne_of_right b (by decide)⟩
      rw [ne_eq, k4tCompleteEdge_eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd (Prod.mk.inj h).2 (by decide)
  · rcases mem_k4tCrossEdges.mp hc with ⟨i, j, hij, k, rfl⟩
    rw [k4tCrossEdge_def, TwoEdge.isNondegenerate_mkOfNe]
    refine ⟨?_, k4tVert_ne_of_left hij.symm (k + 2) (k + 3)⟩
    rw [ne_eq, k4tCompleteEdge_eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact zmod4_add_one_ne k (Prod.mk.inj h).2
    · exact hij (Prod.mk.inj h).1

private lemma within_row_same_block {t : ℕ} {e : TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)}
    (he : e ∈ k4tWithinEdges t) {c : CompleteEdge (K4tVert t) × K4tVert t} (hc : c ∈ e.1) :
    ∃ (b : Fin t) (x y : ZMod 4) (hxy : (b, x) ≠ (b, y)),
      c.1 = k4tCompleteEdge hxy ∧ c.2.1 = b := by
  rcases mem_k4tWithinEdges.mp he with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rcases mem_k4tWithinEdge1_iff.mp hc with rfl | rfl
    · exact ⟨b, 0, 1, k4tVert_ne_of_right b (by decide), rfl, rfl⟩
    · exact ⟨b, 0, 2, k4tVert_ne_of_right b (by decide), rfl, rfl⟩
  · rcases mem_k4tWithinEdge2_iff.mp hc with rfl | rfl
    · exact ⟨b, 0, 3, k4tVert_ne_of_right b (by decide), rfl, rfl⟩
    · exact ⟨b, 1, 3, k4tVert_ne_of_right b (by decide), rfl, rfl⟩

private lemma cross_row_ne_within_row {t : ℕ} {i j b : Fin t} (hij : i ≠ j)
    {x y u v : ZMod 4} (h1 : (i, x) ≠ (j, y)) (h2 : (b, u) ≠ (b, v)) :
    k4tCompleteEdge h1 ≠ k4tCompleteEdge h2 := by
  rw [ne_eq, k4tCompleteEdge_eq_iff]
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> exact hij ((Prod.mk.inj ha).1.trans (Prod.mk.inj hb).1.symm)

private lemma not_mem_within_and_cross {t : ℕ}
    {ew ec : TwoEdge (CompleteEdge (K4tVert t)) (K4tVert t)}
    (hw : ew ∈ k4tWithinEdges t) (hc : ec ∈ k4tCrossEdges t)
    {c : CompleteEdge (K4tVert t) × K4tVert t} (hcw : c ∈ ew.1) (hcc : c ∈ ec.1) : False := by
  obtain ⟨b, u, v, huv, hrw, _⟩ := within_row_same_block hw hcw
  rcases mem_k4tCrossEdges.mp hc with ⟨i, j, hij, k, rfl⟩
  rcases mem_k4tCrossEdge_iff.mp hcc with rfl | rfl <;>
  · dsimp only at hrw
    exact cross_row_ne_within_row hij _ huv hrw

private lemma within1_eq_of_mem_cell {t : ℕ} {b₁ b₂ : Fin t}
    {c : CompleteEdge (K4tVert t) × K4tVert t}
    (h1 : c ∈ (k4tWithinEdge1 b₁).1) (h2 : c ∈ (k4tWithinEdge1 b₂).1) : b₁ = b₂ := by
  rcases mem_k4tWithinEdge1_iff.mp h1 with rfl | rfl <;>
    rcases mem_k4tWithinEdge1_iff.mp h2 with heq | heq <;>
    exact (Prod.mk.inj (Prod.mk.inj heq).2).1

private lemma within2_eq_of_mem_cell {t : ℕ} {b₁ b₂ : Fin t}
    {c : CompleteEdge (K4tVert t) × K4tVert t}
    (h1 : c ∈ (k4tWithinEdge2 b₁).1) (h2 : c ∈ (k4tWithinEdge2 b₂).1) : b₁ = b₂ := by
  rcases mem_k4tWithinEdge2_iff.mp h1 with rfl | rfl <;>
    rcases mem_k4tWithinEdge2_iff.mp h2 with heq | heq <;>
    exact (Prod.mk.inj (Prod.mk.inj heq).2).1

private lemma not_mem_within1_and_within2 {t : ℕ} {b₁ b₂ : Fin t}
    {c : CompleteEdge (K4tVert t) × K4tVert t}
    (h1 : c ∈ (k4tWithinEdge1 b₁).1) (h2 : c ∈ (k4tWithinEdge2 b₂).1) : False := by
  have hb : b₁ = b₂ := by
    rcases mem_k4tWithinEdge1_iff.mp h1 with rfl | rfl <;>
      rcases mem_k4tWithinEdge2_iff.mp h2 with heq | heq <;>
      exact (Prod.mk.inj (Prod.mk.inj heq).2).1
  subst hb
  rcases mem_k4tWithinEdge1_iff.mp h1 with rfl | rfl <;>
    rcases mem_k4tWithinEdge2_iff.mp h2 with heq | heq
  · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).2 (by decide)
  · rcases (k4tCompleteEdge_eq_iff _ _).mp (Prod.mk.inj heq).1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      exact absurd (Prod.mk.inj ha).2 (by decide)
  · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).2 (by decide)
  · exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).2 (by decide)

private lemma cross_params_eq_of_mem_cell {t : ℕ} {i₁ j₁ i₂ j₂ : Fin t}
    {hij₁ : i₁ ≠ j₁} {hij₂ : i₂ ≠ j₂} {k₁ k₂ : ZMod 4}
    {c : CompleteEdge (K4tVert t) × K4tVert t}
    (h1 : c ∈ (k4tCrossEdge i₁ j₁ hij₁ k₁).1) (h2 : c ∈ (k4tCrossEdge i₂ j₂ hij₂ k₂).1) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  rcases mem_k4tCrossEdge_iff.mp h1 with rfl | rfl <;>
    rcases mem_k4tCrossEdge_iff.mp h2 with heq | heq
  · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
    obtain ⟨rfl, hk⟩ := Prod.mk.inj hc
    have hk' : k₁ = k₂ := add_right_cancel hk
    subst hk'
    rcases (k4tCompleteEdge_eq_iff _ _).mp hr with ⟨hi, _⟩ | ⟨hij', _⟩
    · exact ⟨(Prod.mk.inj hi).1, rfl, rfl⟩
    · exact absurd (Prod.mk.inj hij').2 (zmod4_add_one_ne k₁)
  · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
    obtain ⟨hj₁i₂, hk⟩ := Prod.mk.inj hc
    subst hj₁i₂
    rcases (k4tCompleteEdge_eq_iff _ _).mp hr with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact absurd (Prod.mk.inj ha).1 hij₁
    · have hk' : k₁ = k₂ := add_right_cancel (Prod.mk.inj hb).2
      subst hk'
      exact absurd hk (zmod4_add_two_ne_add_three k₁)
  · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
    obtain ⟨hi₁j₂, hk⟩ := Prod.mk.inj hc
    subst hi₁j₂
    rcases (k4tCompleteEdge_eq_iff _ _).mp hr with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact absurd (Prod.mk.inj ha).1 hij₂.symm
    · have hk' : k₁ = k₂ := add_right_cancel (Prod.mk.inj ha).2
      subst hk'
      exact absurd hk (zmod4_add_two_ne_add_three k₁).symm
  · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
    obtain ⟨rfl, hk⟩ := Prod.mk.inj hc
    have hk' : k₁ = k₂ := add_right_cancel hk
    subst hk'
    rcases (k4tCompleteEdge_eq_iff _ _).mp hr with ⟨_, hj⟩ | ⟨_, hij'⟩
    · exact ⟨rfl, (Prod.mk.inj hj).1, rfl⟩
    · exact absurd (Prod.mk.inj hij').2 (zmod4_add_two_ne k₁).symm

/-- Exact count of within-block $2$-edges: `#(k4tWithinEdges t) = 2 * t`. -/
theorem card_k4tWithinEdges (t : ℕ) : #(k4tWithinEdges t) = 2 * t := by
  have h1_mem : ∀ b : Fin t,
      (k4tCompleteEdge (k4tVert_ne_of_right b (by decide : (0 : ZMod 4) ≠ 1)), (b, 2)) ∈
        (k4tWithinEdge1 b).1 := fun b ↦ mem_k4tWithinEdge1_iff.mpr (Or.inl rfl)
  have h2_mem : ∀ b : Fin t,
      (k4tCompleteEdge (k4tVert_ne_of_right b (by decide : (0 : ZMod 4) ≠ 3)), (b, 1)) ∈
        (k4tWithinEdge2 b).1 := fun b ↦ mem_k4tWithinEdge2_iff.mpr (Or.inl rfl)
  have hinj1 : Function.Injective (k4tWithinEdge1 (t := t)) := fun b₁ b₂ heq ↦
    within1_eq_of_mem_cell (h1_mem b₁) (heq ▸ h1_mem b₁)
  have hinj2 : Function.Injective (k4tWithinEdge2 (t := t)) := fun b₁ b₂ heq ↦
    within2_eq_of_mem_cell (h2_mem b₁) (heq ▸ h2_mem b₁)
  have hdisj : Disjoint (Finset.univ.image (k4tWithinEdge1 (t := t)))
      (Finset.univ.image (k4tWithinEdge2 (t := t))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨b₂, _, heq⟩
    exact not_mem_within1_and_within2 (h1_mem b₁) (heq ▸ h1_mem b₁)
  rw [k4tWithinEdges_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_univ, Fintype.card_fin, two_mul]

/-- Exact count of cross-block $2$-edges: `#(k4tCrossEdges t) = 4 * (t * (t - 1))`. -/
theorem card_k4tCrossEdges (t : ℕ) : #(k4tCrossEdges t) = 4 * (t * (t - 1)) := by
  have hinj : Function.Injective
      (fun q : {p : Fin t × Fin t // p.1 ≠ p.2} × ZMod 4 ↦
        k4tCrossEdge q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    rintro ⟨⟨⟨i₁, j₁⟩, hij₁⟩, k₁⟩ ⟨⟨⟨i₂, j₂⟩, hij₂⟩, k₂⟩ heq
    dsimp only at heq
    have hm : (k4tCompleteEdge (k4tVert_ne_of_left hij₁ k₁ (k₁ + 1)), (j₁, k₁ + 2)) ∈
        (k4tCrossEdge i₁ j₁ hij₁ k₁).1 := mem_k4tCrossEdge_iff.mpr (Or.inl rfl)
    obtain ⟨hi, hj, hk⟩ := cross_params_eq_of_mem_cell hm (heq ▸ hm)
    cases hi; cases hj; cases hk; rfl
  have hoff : Fintype.card {p : Fin t × Fin t // p.1 ≠ p.2} = t * (t - 1) := by
    have hpart : #(Finset.univ.filter fun p : Fin t × Fin t ↦ p.1 = p.2) +
        #(Finset.univ.filter fun p : Fin t × Fin t ↦ p.1 ≠ p.2) = t * t := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    have hdiag : #(Finset.univ.filter fun p : Fin t × Fin t ↦ p.1 = p.2) = t := by
      have himg : (Finset.univ.filter fun p : Fin t × Fin t ↦ p.1 = p.2) =
          Finset.univ.image (fun i : Fin t ↦ (i, i)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_subtype, Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [k4tCrossEdges_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, hoff, ZMod.card, mul_comm]

/-- Disjointness of within-block and cross-block $2$-edge sets on `K4tVert t`. -/
theorem disjoint_k4tWithinEdges_k4tCrossEdges (t : ℕ) :
    Disjoint (k4tWithinEdges t) (k4tCrossEdges t) := by
  rw [Finset.disjoint_left]
  intro e hw hc
  obtain ⟨c₁, _, hne, heq⟩ := TwoEdge.exists_mkOfNe e
  have hmem : c₁ ∈ e.1 := heq ▸ (TwoEdge.mem_mkOfNe_iff hne).mpr (Or.inl rfl)
  exact not_mem_within_and_cross hw hc hmem hmem

/-- For `1 ≤ t`, `k4tEdges2 t` has cardinality `4 * t ^ 2 - 2 * t`. -/
theorem card_k4tEdges2 {t : ℕ} (ht : 1 ≤ t) : #(k4tEdges2 t) = 4 * t ^ 2 - 2 * t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [k4tEdges2_def, Finset.card_union_of_disjoint (disjoint_k4tWithinEdges_k4tCrossEdges _),
    card_k4tWithinEdges, card_k4tCrossEdges, Nat.add_sub_cancel]
  have hsub : 2 * (k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
  zify [hsub]
  ring

/-! #### Simplicity and Occupancy Characterization -/

/-- For every `t : ℕ`, `k4tAugGraph t` satisfies the simplicity condition (S). -/
theorem isSimple_k4tAugGraph (t : ℕ) : (k4tAugGraph t).IsSimple := by
  rw [AugmentedBipartiteGraph.isSimple_iff, edges1_k4tAugGraph, edges2_k4tAugGraph]
  refine ⟨fun e he c hc hmem1 ↦ ?_, fun e₁ he₁ e₂ he₂ hne c hc₁ hc₂ ↦ hne ?_⟩
  · rw [mem_completeIncidenceEdges1] at hmem1
    rcases mem_k4tEdges2.mp he with hw | hcr
    · rcases mem_k4tWithinEdges.mp hw with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · rcases mem_k4tWithinEdge1_iff.mp hc with rfl | rfl <;>
        · dsimp only at hmem1
          rcases (mem_k4tCompleteEdge_iff _).mp hmem1 with h | h <;>
            exact absurd (Prod.mk.inj h).2 (by decide)
      · rcases mem_k4tWithinEdge2_iff.mp hc with rfl | rfl <;>
        · dsimp only at hmem1
          rcases (mem_k4tCompleteEdge_iff _).mp hmem1 with h | h <;>
            exact absurd (Prod.mk.inj h).2 (by decide)
    · rcases mem_k4tCrossEdges.mp hcr with ⟨i, j, hij, k, rfl⟩
      rcases mem_k4tCrossEdge_iff.mp hc with rfl | rfl
      · dsimp only at hmem1
        rcases (mem_k4tCompleteEdge_iff _).mp hmem1 with h | h
        · exact hij.symm (Prod.mk.inj h).1
        · exact (zmod4_add_two_ne k).symm (Prod.mk.inj h).2
      · dsimp only at hmem1
        rcases (mem_k4tCompleteEdge_iff _).mp hmem1 with h | h
        · exact zmod4_add_three_ne_add_one k (Prod.mk.inj h).2
        · exact hij (Prod.mk.inj h).1
  · rcases mem_k4tEdges2.mp he₁ with hw₁ | hcr₁ <;>
      rcases mem_k4tEdges2.mp he₂ with hw₂ | hcr₂
    · rcases mem_k4tWithinEdges.mp hw₁ with ⟨b₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
        rcases mem_k4tWithinEdges.mp hw₂ with ⟨b₂, rfl⟩ | ⟨b₂, rfl⟩
      · exact congrArg k4tWithinEdge1 (within1_eq_of_mem_cell hc₁ hc₂)
      · exact False.elim (not_mem_within1_and_within2 hc₁ hc₂)
      · exact False.elim (not_mem_within1_and_within2 hc₂ hc₁)
      · exact congrArg k4tWithinEdge2 (within2_eq_of_mem_cell hc₁ hc₂)
    · exact False.elim (not_mem_within_and_cross hw₁ hcr₂ hc₁ hc₂)
    · exact False.elim (not_mem_within_and_cross hw₂ hcr₁ hc₂ hc₁)
    · rcases mem_k4tCrossEdges.mp hcr₁ with ⟨i₁, j₁, hij₁, k₁, rfl⟩
      rcases mem_k4tCrossEdges.mp hcr₂ with ⟨i₂, j₂, hij₂, k₂, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := cross_params_eq_of_mem_cell hc₁ hc₂
      rfl

private def withinOccZ4 (x y z : ZMod 4) : Prop :=
  z = x ∨ z = y ∨
    ((x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) ∧ z = 2) ∨
    ((x = 0 ∧ y = 2 ∨ x = 2 ∧ y = 0) ∧ z = 3) ∨
    ((x = 0 ∧ y = 3 ∨ x = 3 ∧ y = 0) ∧ z = 1) ∨
    ((x = 1 ∧ y = 3 ∨ x = 3 ∧ y = 1) ∧ z = 2)

private instance (x y z : ZMod 4) : Decidable (withinOccZ4 x y z) := by
  unfold withinOccZ4; infer_instance

private def crossOccLeftZ4 (x y z : ZMod 4) : Prop :=
  z = x ∨ (y = x + 1 ∧ z = x + 2) ∨ (y = x + 3 ∧ z = x + 1)

private instance (x y z : ZMod 4) : Decidable (crossOccLeftZ4 x y z) := by
  unfold crossOccLeftZ4; infer_instance

private lemma within_cell_eq_iff {t : ℕ} {b b₀ b' : Fin t} {x y x₀ y₀ z z₀ : ZMod 4}
    (hxy : (b, x) ≠ (b, y)) (h₀ : (b₀, x₀) ≠ (b₀, y₀)) :
    (k4tCompleteEdge hxy, (b', z)) = (k4tCompleteEdge h₀, (b₀, z₀)) ↔
      b' = b ∧ b₀ = b ∧ ((x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀)) ∧ z = z₀ := by
  constructor
  · intro heq
    obtain ⟨hr, hc⟩ := Prod.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    rcases (k4tCompleteEdge_eq_iff _ _).mp hr with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      obtain ⟨_, rfl⟩ := Prod.mk.inj hy
      exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      obtain ⟨_, rfl⟩ := Prod.mk.inj hy
      exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨rfl, rfl, hpair, rfl⟩
    refine Prod.ext ((k4tCompleteEdge_eq_iff hxy h₀).mpr ?_) rfl
    exact hpair.imp (fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl⟩) (fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl⟩)

private lemma isOccupied_k4tAugGraph_within {t : ℕ} {b : Fin t} {x y : ZMod 4}
    (hxy : (b, x) ≠ (b, y)) (c : K4tVert t) :
    (k4tAugGraph t).IsOccupied (k4tCompleteEdge hxy, c) ↔
      c.1 = b ∧ withinOccZ4 x y c.2 := by
  rcases c with ⟨b', z⟩
  rw [k4tAugGraph_def, AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence]
  dsimp only
  rw [mem_k4tCompleteEdge_iff]
  constructor
  · rintro ((heq | heq) | ⟨e, he, hmem⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · rcases mem_k4tEdges2.mp he with hw | hcr
      · rcases mem_k4tWithinEdges.mp hw with ⟨b₀, rfl⟩ | ⟨b₀, rfl⟩
        · rcases mem_k4tWithinEdge1_iff.mp hmem with heq | heq
          · obtain ⟨hb', _, hp, hz⟩ := (within_cell_eq_iff hxy _).mp heq
            exact ⟨hb', Or.inr (Or.inr (Or.inl ⟨hp, hz⟩))⟩
          · obtain ⟨hb', _, hp, hz⟩ := (within_cell_eq_iff hxy _).mp heq
            exact ⟨hb', Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hz⟩)))⟩
        · rcases mem_k4tWithinEdge2_iff.mp hmem with heq | heq
          · obtain ⟨hb', _, hp, hz⟩ := (within_cell_eq_iff hxy _).mp heq
            exact ⟨hb', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hz⟩))))⟩
          · obtain ⟨hb', _, hp, hz⟩ := (within_cell_eq_iff hxy _).mp heq
            exact ⟨hb', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hz⟩))))⟩
      · rcases mem_k4tCrossEdges.mp hcr with ⟨i, j, hij, k, rfl⟩
        rcases mem_k4tCrossEdge_iff.mp hmem with heq | heq <;>
          exact absurd (Prod.mk.inj heq).1.symm (cross_row_ne_within_row hij _ hxy)
  · rintro ⟨hb', hz⟩
    subst hb'
    rcases hz with rfl | rfl | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨k4tWithinEdge1 b',
        mem_k4tEdges2.mpr (Or.inl (mem_k4tWithinEdges.mpr (Or.inl ⟨b', rfl⟩))),
        mem_k4tWithinEdge1_iff.mpr (Or.inl ((within_cell_eq_iff hxy _).mpr ⟨rfl, rfl, hp, rfl⟩))⟩
    · exact Or.inr ⟨k4tWithinEdge1 b',
        mem_k4tEdges2.mpr (Or.inl (mem_k4tWithinEdges.mpr (Or.inl ⟨b', rfl⟩))),
        mem_k4tWithinEdge1_iff.mpr (Or.inr ((within_cell_eq_iff hxy _).mpr ⟨rfl, rfl, hp, rfl⟩))⟩
    · exact Or.inr ⟨k4tWithinEdge2 b',
        mem_k4tEdges2.mpr (Or.inl (mem_k4tWithinEdges.mpr (Or.inr ⟨b', rfl⟩))),
        mem_k4tWithinEdge2_iff.mpr (Or.inl ((within_cell_eq_iff hxy _).mpr ⟨rfl, rfl, hp, rfl⟩))⟩
    · exact Or.inr ⟨k4tWithinEdge2 b',
        mem_k4tEdges2.mpr (Or.inl (mem_k4tWithinEdges.mpr (Or.inr ⟨b', rfl⟩))),
        mem_k4tWithinEdge2_iff.mpr (Or.inr ((within_cell_eq_iff hxy _).mpr ⟨rfl, rfl, hp, rfl⟩))⟩

private lemma isOccupied_k4tAugGraph_cross_left {t : ℕ} {i j : Fin t} (hij : i ≠ j)
    {x y : ZMod 4} (hxy : (i, x) ≠ (j, y)) (z : ZMod 4) :
    (k4tAugGraph t).IsOccupied (k4tCompleteEdge hxy, (i, z)) ↔ crossOccLeftZ4 x y z := by
  rw [k4tAugGraph_def, AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence]
  dsimp only
  rw [mem_k4tCompleteEdge_iff]
  constructor
  · rintro ((heq | heq) | ⟨e, he, hmem⟩)
    · exact Or.inl (Prod.mk.inj heq).2
    · exact absurd (Prod.mk.inj heq).1 hij
    · rcases mem_k4tEdges2.mp he with hw | hcr
      · obtain ⟨b, u, v, huv, hrw, _⟩ := within_row_same_block hw hmem
        exact absurd hrw (cross_row_ne_within_row hij hxy huv)
      · rcases mem_k4tCrossEdges.mp hcr with ⟨i', j', hij', k, rfl⟩
        rcases mem_k4tCrossEdge_iff.mp hmem with heq | heq
        · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
          obtain ⟨hij_eq, rfl⟩ := Prod.mk.inj hc
          rcases (k4tCompleteEdge_eq_iff _ _).mp hr with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact absurd ((Prod.mk.inj hb).1.trans hij_eq.symm) hij.symm
          · have hx : x = k + 1 := (Prod.mk.inj ha).2
            have hy : y = k := (Prod.mk.inj hb).2
            refine Or.inr (Or.inr ⟨?_, ?_⟩)
            · rw [hx, hy, ← zmod4_sub_one_eq_add_three]; ring
            · rw [hx]; ring
        · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
          obtain ⟨hii_eq, rfl⟩ := Prod.mk.inj hc
          rcases (k4tCompleteEdge_eq_iff _ _).mp hr with ⟨ha, hb⟩ | ⟨ha, _⟩
          · have hx : x = k + 1 := (Prod.mk.inj ha).2
            have hy : y = k + 2 := (Prod.mk.inj hb).2
            refine Or.inr (Or.inl ⟨?_, ?_⟩)
            · rw [hx, hy]; ring
            · rw [hx]; ring
          · exact absurd (hii_eq.symm.trans (Prod.mk.inj ha).1) hij'
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · refine Or.inr ⟨k4tCrossEdge i j hij (x - 1),
        mem_k4tEdges2.mpr (Or.inr (mem_k4tCrossEdges.mpr ⟨i, j, hij, x - 1, rfl⟩)),
        mem_k4tCrossEdge_iff.mpr (Or.inr ?_)⟩
      refine Prod.ext ?_ (Prod.ext rfl (by ring))
      rw [k4tCompleteEdge_eq_iff]
      exact Or.inl ⟨Prod.ext rfl (by ring), Prod.ext rfl (by ring)⟩
    · refine Or.inr ⟨k4tCrossEdge j i hij.symm (x - 1),
        mem_k4tEdges2.mpr (Or.inr (mem_k4tCrossEdges.mpr ⟨j, i, hij.symm, x - 1, rfl⟩)),
        mem_k4tCrossEdge_iff.mpr (Or.inl ?_)⟩
      refine Prod.ext ?_ (Prod.ext rfl (by ring))
      rw [k4tCompleteEdge_eq_iff]
      exact Or.inr ⟨Prod.ext rfl (by ring), Prod.ext rfl (zmod4_sub_one_eq_add_three x).symm⟩

private lemma isOccupied_k4tAugGraph_cross {t : ℕ} {i j : Fin t} (hij : i ≠ j)
    {x y : ZMod 4} (hxy : (i, x) ≠ (j, y)) (c : K4tVert t) :
    (k4tAugGraph t).IsOccupied (k4tCompleteEdge hxy, c) ↔
      (c.1 = i ∧ crossOccLeftZ4 x y c.2) ∨ (c.1 = j ∧ crossOccLeftZ4 y x c.2) := by
  rcases c with ⟨b, z⟩
  dsimp only
  by_cases hbi : b = i
  · subst hbi
    simp only [true_and, hij, false_and, or_false]
    exact isOccupied_k4tAugGraph_cross_left hij hxy z
  · by_cases hbj : b = j
    · subst hbj
      simp only [hbi, false_and, true_and, false_or]
      rw [k4tCompleteEdge_comm hxy]
      exact isOccupied_k4tAugGraph_cross_left hij.symm hxy.symm z
    · simp only [hbi, hbj, false_and, or_self, iff_false]
      rw [k4tAugGraph_def, AugmentedBipartiteGraph.isOccupied_ofCompleteIncidence]
      dsimp only
      rw [mem_k4tCompleteEdge_iff]
      rintro ((heq | heq) | ⟨e, he, hmem⟩)
      · exact hbi (Prod.mk.inj heq).1
      · exact hbj (Prod.mk.inj heq).1
      · rcases mem_k4tEdges2.mp he with hw | hcr
        · obtain ⟨b₀, u, v, huv, hrw, _⟩ := within_row_same_block hw hmem
          exact cross_row_ne_within_row hij hxy huv hrw
        · rcases mem_k4tCrossEdges.mp hcr with ⟨i', j', hij', k, rfl⟩
          rcases mem_k4tCrossEdge_iff.mp hmem with heq | heq
          · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
            obtain ⟨rfl, _⟩ := Prod.mk.inj hc
            rcases (k4tCompleteEdge_eq_iff _ _).mp hr with ⟨_, hb⟩ | ⟨hb, _⟩
            · exact hbj (Prod.mk.inj hb).1.symm
            · exact hbi (Prod.mk.inj hb).1.symm
          · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
            obtain ⟨rfl, _⟩ := Prod.mk.inj hc
            rcases (k4tCompleteEdge_eq_iff _ _).mp hr with ⟨ha, _⟩ | ⟨_, ha⟩
            · exact hbi (Prod.mk.inj ha).1.symm
            · exact hbj (Prod.mk.inj ha).1.symm

/-! #### Absence of Conditions 2 and 3 and Admissibility -/

private lemma not_withinOccZ4_0_1_3 : ¬ withinOccZ4 0 1 3 := by decide
private lemma not_withinOccZ4_0_3_2 : ¬ withinOccZ4 0 3 2 := by decide
private lemma not_crossOccLeftZ4_opp (k : ZMod 4) : ¬ crossOccLeftZ4 k (k + 1) (k + 3) := by
  revert k; decide

/-- For every `t : ℕ`, `k4tAugGraph t` does not satisfy Condition 2. -/
theorem not_hasCond2_k4tAugGraph (t : ℕ) : ¬ (k4tAugGraph t).HasCond2 := by
  rw [AugmentedBipartiteGraph.hasCond2_def, edges2_k4tAugGraph]
  rintro ⟨e, he, r₁, r₂, c₁, c₂, heq, _, _, ho1, ho2⟩
  have hopp : ∀ {a₁ a₂ : CompleteEdge (K4tVert t)} {d₁ d₂ : K4tVert t}
      (ha : (a₁, d₁) ≠ (a₂, d₂)), e = TwoEdge.mkOfNe ha →
      (k4tAugGraph t).IsOccupied (a₁, d₂) ∧ (k4tAugGraph t).IsOccupied (a₂, d₁) := by
    intro a₁ a₂ d₁ d₂ ha rfl
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact ⟨ho1, ho2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact ⟨ho2, ho1⟩
  rcases mem_k4tEdges2.mp he with hw | hcr
  · rcases mem_k4tWithinEdges.mp hw with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨h1, _⟩ := hopp _ (k4tWithinEdge1_def b)
      exact not_withinOccZ4_0_1_3 ((isOccupied_k4tAugGraph_within _ _).mp h1).2
    · obtain ⟨h1, _⟩ := hopp _ (k4tWithinEdge2_def b)
      exact not_withinOccZ4_0_3_2 ((isOccupied_k4tAugGraph_within _ _).mp h1).2
  · rcases mem_k4tCrossEdges.mp hcr with ⟨i, j, hij, k, rfl⟩
    obtain ⟨h1, _⟩ := hopp _ (k4tCrossEdge_def i j hij k)
    rcases (isOccupied_k4tAugGraph_cross hij _ _).mp h1 with ⟨_, hz⟩ | ⟨hji, _⟩
    · exact not_crossOccLeftZ4_opp k hz
    · exact hij hji

private lemma not_cross_cond3_left (k z : ZMod 4) :
    ¬ (crossOccLeftZ4 k (k + 1) z ∧ crossOccLeftZ4 (k + 1) (k + 2) z) := by
  revert k z; decide

private lemma not_cross_cond3_right (k z : ZMod 4) (hz : z ≠ k + 2) :
    ¬ (crossOccLeftZ4 (k + 1) k z ∧ crossOccLeftZ4 (k + 2) (k + 1) z) := by
  revert k z; decide

private lemma within1_col_eq_zero (z : ZMod 4) (h2 : z ≠ 2) (h3 : z ≠ 3)
    (ho1 : withinOccZ4 0 1 z) (ho2 : withinOccZ4 0 2 z) : z = 0 := by
  revert z; decide

private lemma within2_col_eq_three (z : ZMod 4) (h1 : z ≠ 1) (h2 : z ≠ 2)
    (ho1 : withinOccZ4 0 3 z) (ho2 : withinOccZ4 1 3 z) : z = 3 := by
  revert z; decide

private lemma not_within_row_triple_023 (x y : ZMod 4) (hxy : x ≠ y)
    (hne1 : ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
    (hne2 : ¬ ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0))) :
    ¬ (withinOccZ4 x y 0 ∧ withinOccZ4 x y 2 ∧ withinOccZ4 x y 3) := by
  revert x y; decide

private lemma not_within_row_triple_312 (x y : ZMod 4) (hxy : x ≠ y)
    (hne1 : ¬ ((x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)))
    (hne2 : ¬ ((x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1))) :
    ¬ (withinOccZ4 x y 3 ∧ withinOccZ4 x y 1 ∧ withinOccZ4 x y 2) := by
  revert x y; decide

private lemma not_cross_row_triple_023 (x y : ZMod 4) :
    ¬ (crossOccLeftZ4 x y 0 ∧ crossOccLeftZ4 x y 2 ∧ crossOccLeftZ4 x y 3) := by
  revert x y; decide

private lemma not_cross_row_triple_312 (x y : ZMod 4) :
    ¬ (crossOccLeftZ4 x y 3 ∧ crossOccLeftZ4 x y 1 ∧ crossOccLeftZ4 x y 2) := by
  revert x y; decide

private lemma not_within_hasCond3_branch {t : ℕ} {b : Fin t}
    {x₁ y₁ x₂ y₂ z₁ z₂ : ZMod 4}
    {hxy₁ : (b, x₁) ≠ (b, y₁)} {hxy₂ : (b, x₂) ≠ (b, y₂)}
    {r₃ : CompleteEdge (K4tVert t)} {c₃ : K4tVert t}
    (ha1 : r₃ ≠ k4tCompleteEdge hxy₁) (ha2 : r₃ ≠ k4tCompleteEdge hxy₂)
    (hd1 : c₃ ≠ (b, z₁)) (hd2 : c₃ ≠ (b, z₂))
    (ho3 : (k4tAugGraph t).IsOccupied (r₃, c₃))
    (ho_d1 : (k4tAugGraph t).IsOccupied (r₃, (b, z₁)))
    (ho_d2 : (k4tAugGraph t).IsOccupied (r₃, (b, z₂)))
    (ho_a1 : (k4tAugGraph t).IsOccupied (k4tCompleteEdge hxy₁, c₃))
    (ho_a2 : (k4tAugGraph t).IsOccupied (k4tCompleteEdge hxy₂, c₃))
    {z₀ : ZMod 4}
    (hz₀ : ∀ z : ZMod 4, z ≠ z₁ → z ≠ z₂ → withinOccZ4 x₁ y₁ z → withinOccZ4 x₂ y₂ z → z = z₀)
    (hcross_no : ∀ x y : ZMod 4,
      ¬ (crossOccLeftZ4 x y z₀ ∧ crossOccLeftZ4 x y z₁ ∧ crossOccLeftZ4 x y z₂))
    (hwithin_no : ∀ x y : ZMod 4, x ≠ y →
      ¬ ((x = x₁ ∧ y = y₁) ∨ (x = y₁ ∧ y = x₁)) →
      ¬ ((x = x₂ ∧ y = y₂) ∨ (x = y₂ ∧ y = x₂)) →
      ¬ (withinOccZ4 x y z₀ ∧ withinOccZ4 x y z₁ ∧ withinOccZ4 x y z₂)) : False := by
  rcases c₃ with ⟨b₃, z₃⟩
  obtain ⟨hb₃, hw_a1⟩ := (isOccupied_k4tAugGraph_within hxy₁ (b₃, z₃)).mp ho_a1
  subst hb₃
  obtain ⟨_, hw_a2⟩ := (isOccupied_k4tAugGraph_within hxy₂ (b₃, z₃)).mp ho_a2
  have hz3 : z₃ = z₀ := hz₀ z₃ (fun h ↦ hd1 (Prod.ext rfl h)) (fun h ↦ hd2 (Prod.ext rfl h))
    hw_a1 hw_a2
  subst hz3
  obtain ⟨⟨b₁, x⟩, ⟨b₂, y⟩, huv, rfl⟩ := exists_k4tCompleteEdge r₃
  by_cases hb12 : b₁ = b₂
  · subst hb12
    have hb : b₃ = b₁ := ((isOccupied_k4tAugGraph_within huv (b₃, z₁)).mp ho_d1).1
    subst hb
    exact hwithin_no x y (fun h ↦ huv (Prod.ext rfl h))
      (fun h ↦ ha1 <| (k4tCompleteEdge_eq_iff _ _).mpr <|
        h.imp (fun ⟨hx, hy⟩ ↦ ⟨Prod.ext rfl hx, Prod.ext rfl hy⟩)
          (fun ⟨hx, hy⟩ ↦ ⟨Prod.ext rfl hx, Prod.ext rfl hy⟩))
      (fun h ↦ ha2 <| (k4tCompleteEdge_eq_iff _ _).mpr <|
        h.imp (fun ⟨hx, hy⟩ ↦ ⟨Prod.ext rfl hx, Prod.ext rfl hy⟩)
          (fun ⟨hx, hy⟩ ↦ ⟨Prod.ext rfl hx, Prod.ext rfl hy⟩))
      ⟨((isOccupied_k4tAugGraph_within huv _).mp ho3).2,
        ((isOccupied_k4tAugGraph_within huv _).mp ho_d1).2,
        ((isOccupied_k4tAugGraph_within huv _).mp ho_d2).2⟩
  · rcases (isOccupied_k4tAugGraph_cross hb12 huv (b₃, z₁)).mp ho_d1 with ⟨hb, hz1⟩ | ⟨hb, hz1⟩
    · subst hb
      have hz0 : crossOccLeftZ4 x y z₃ := by
        rcases (isOccupied_k4tAugGraph_cross hb12 huv (b₃, z₃)).mp ho3 with ⟨_, h⟩ | ⟨h', _⟩
        · exact h
        · exact absurd h' hb12
      have hz2 : crossOccLeftZ4 x y z₂ := by
        rcases (isOccupied_k4tAugGraph_cross hb12 huv (b₃, z₂)).mp ho_d2 with ⟨_, h⟩ | ⟨h', _⟩
        · exact h
        · exact absurd h' hb12
      exact hcross_no x y ⟨hz0, hz1, hz2⟩
    · subst hb
      have hz0 : crossOccLeftZ4 y x z₃ := by
        rcases (isOccupied_k4tAugGraph_cross hb12 huv (b₃, z₃)).mp ho3 with ⟨h', _⟩ | ⟨_, h⟩
        · exact absurd h'.symm hb12
        · exact h
      have hz2 : crossOccLeftZ4 y x z₂ := by
        rcases (isOccupied_k4tAugGraph_cross hb12 huv (b₃, z₂)).mp ho_d2 with ⟨h', _⟩ | ⟨_, h⟩
        · exact absurd h'.symm hb12
        · exact h
      exact hcross_no y x ⟨hz0, hz1, hz2⟩

/-- For every `t : ℕ`, `k4tAugGraph t` does not satisfy Condition 3. -/
theorem not_hasCond3_k4tAugGraph (t : ℕ) : ¬ (k4tAugGraph t).HasCond3 := by
  rw [AugmentedBipartiteGraph.hasCond3_iff, edges2_k4tAugGraph]
  rintro ⟨e, he, r₁, r₂, r₃, c₁, c₂, c₃, heq, hr31, hr32, hc31, hc32, o1, o2, o3, o4, o5⟩
  have hcanon : ∀ {a₁ a₂ : CompleteEdge (K4tVert t)} {d₁ d₂ : K4tVert t}
      (ha : (a₁, d₁) ≠ (a₂, d₂)), e = TwoEdge.mkOfNe ha →
      r₃ ≠ a₁ ∧ r₃ ≠ a₂ ∧ c₃ ≠ d₁ ∧ c₃ ≠ d₂ ∧
      (k4tAugGraph t).IsOccupied (r₃, d₁) ∧ (k4tAugGraph t).IsOccupied (r₃, d₂) ∧
      (k4tAugGraph t).IsOccupied (a₁, c₃) ∧ (k4tAugGraph t).IsOccupied (a₂, c₃) := by
    intro a₁ a₂ d₁ d₂ ha rfl
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨hr31, hr32, hc31, hc32, o2, o3, o4, o5⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact ⟨hr32, hr31, hc32, hc31, o3, o2, o5, o4⟩
  rcases mem_k4tEdges2.mp he with hw | hcr
  · rcases mem_k4tWithinEdges.mp hw with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨ha1, ha2, hd1, hd2, ho_d1, ho_d2, ho_a1, ho_a2⟩ := hcanon _ (k4tWithinEdge1_def b)
      exact not_within_hasCond3_branch ha1 ha2 hd1 hd2 o1 ho_d1 ho_d2 ho_a1 ho_a2
        within1_col_eq_zero not_cross_row_triple_023 not_within_row_triple_023
    · obtain ⟨ha1, ha2, hd1, hd2, ho_d1, ho_d2, ho_a1, ho_a2⟩ := hcanon _ (k4tWithinEdge2_def b)
      exact not_within_hasCond3_branch ha1 ha2 hd1 hd2 o1 ho_d1 ho_d2 ho_a1 ho_a2
        within2_col_eq_three not_cross_row_triple_312 not_within_row_triple_312
  · rcases mem_k4tCrossEdges.mp hcr with ⟨i, j, hij, k, rfl⟩
    obtain ⟨_, _, hd1, _, _, _, ho_a1, ho_a2⟩ := hcanon _ (k4tCrossEdge_def i j hij k)
    rcases c₃ with ⟨b₃, z₃⟩
    rcases (isOccupied_k4tAugGraph_cross hij _ (b₃, z₃)).mp ho_a1 with ⟨hb, hz_a1⟩ | ⟨hb, hz_a1⟩
    · subst hb
      rcases (isOccupied_k4tAugGraph_cross hij _ (b₃, z₃)).mp ho_a2 with ⟨_, hz_a2⟩ | ⟨hb', _⟩
      · exact not_cross_cond3_left k z₃ ⟨hz_a1, hz_a2⟩
      · exact hij hb'
    · subst hb
      rcases (isOccupied_k4tAugGraph_cross hij _ (b₃, z₃)).mp ho_a2 with ⟨hb', _⟩ | ⟨_, hz_a2⟩
      · exact hij hb'.symm
      · exact not_cross_cond3_right k z₃ (fun h ↦ hd1 (Prod.ext rfl h)) ⟨hz_a1, hz_a2⟩

/-- For every `t : ℕ`, `k4tAugGraph t` is an admissible limited augmented bipartite graph. -/
theorem isAdmissibleLimited_k4tAugGraph (t : ℕ) : (k4tAugGraph t).IsAdmissibleLimited :=
  (isAdmissibleLimited_ofCompleteIncidence_iff (k4tEdges2 t)).mpr
    ⟨isSimple_k4tAugGraph t, not_hasCond2_k4tAugGraph t, not_hasCond3_k4tAugGraph t⟩

end K4tConstruction

/-! ### 2. Quadratic $t$-Bound for $K_{4t}$ and Asymptotic Relative Gap -/

section K4tMainBounds

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- Closed-form quadratic identity `2 * (4 * t).choose 2 + 4 * t ^ 2 - 2 * t = 20 * t ^ 2 - 6 * t`
for `1 ≤ t`. -/
theorem k4t_lower_bound_eq {t : ℕ} (ht : 1 ≤ t) :
    2 * (4 * t).choose 2 + 4 * t ^ 2 - 2 * t = 20 * t ^ 2 - 6 * t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h4 : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
  rw [two_mul_choose_two_eq, h4]
  have h1 : 2 * (k + 1) ≤ 4 * (k + 1) * (4 * k + 3) + 4 * (k + 1) ^ 2 := by nlinarith
  have h2 : 6 * (k + 1) ≤ 20 * (k + 1) ^ 2 := by nlinarith
  zify [h1, h2]
  ring

/-- Quadratic lower bound on the limited augmented Zarankiewicz number for $K_{4t}$: for `1 ≤ t`,
`2 * (4 * t).choose 2 + 4 * t ^ 2 - 2 * t ≤ limitedZarankiewicz ((4 * t).choose 2) (4 * t)`. -/
theorem le_limitedZarankiewicz_k4t {t : ℕ} (ht : 1 ≤ t) :
    2 * (4 * t).choose 2 + 4 * t ^ 2 - 2 * t ≤
      limitedZarankiewicz ((4 * t).choose 2) (4 * t) := by
  have h := le_limitedZarankiewicz_of_ofCompleteIncidence
    (isSimple_k4tAugGraph t) (not_hasCond2_k4tAugGraph t) (not_hasCond3_k4tAugGraph t)
  rw [card_k4tVert, card_k4tEdges2 ht] at h
  have hsub : 2 * t ≤ 4 * t ^ 2 := by nlinarith
  rwa [Nat.add_sub_assoc hsub]

/-- Expanded quadratic lower bound `20 * t ^ 2 - 6 * t ≤ limitedZarankiewicz ((4 * t).choose 2)
(4 * t)` for `1 ≤ t`. -/
theorem twenty_mul_sq_sub_six_mul_le_limitedZarankiewicz_k4t {t : ℕ} (ht : 1 ≤ t) :
    20 * t ^ 2 - 6 * t ≤ limitedZarankiewicz ((4 * t).choose 2) (4 * t) :=
  k4t_lower_bound_eq ht ▸ le_limitedZarankiewicz_k4t ht

/-- Quadratic lower bound on the maximal biquadratic SOS rank for $K_{4t}$: for `1 ≤ t`,
`2 * (4 * t).choose 2 + 4 * t ^ 2 - 2 * t ≤ maxBiquadraticSosRank ((4 * t).choose 2) (4 * t)`. -/
theorem le_maxBiquadraticSosRank_k4t {t : ℕ} (ht : 1 ≤ t) :
    2 * (4 * t).choose 2 + 4 * t ^ 2 - 2 * t ≤
      Optimization.SumOfSquares.maxBiquadraticSosRank ((4 * t).choose 2) (4 * t) :=
  (le_limitedZarankiewicz_k4t ht).trans (limitedZarankiewicz_le_maxBiquadraticSosRank _ _)

/-- Expanded quadratic lower bound
`20 * t ^ 2 - 6 * t ≤ maxBiquadraticSosRank ((4 * t).choose 2) (4 * t)` for `1 ≤ t`. -/
theorem twenty_mul_sq_sub_six_mul_le_maxBiquadraticSosRank_k4t {t : ℕ} (ht : 1 ≤ t) :
    20 * t ^ 2 - 6 * t ≤
      Optimization.SumOfSquares.maxBiquadraticSosRank ((4 * t).choose 2) (4 * t) :=
  k4t_lower_bound_eq ht ▸ le_maxBiquadraticSosRank_k4t ht

/-- Exact classical Zarankiewicz number on $K_{4t}$ dimensions:
`zarankiewicz ((4 * t).choose 2) (4 * t) 2 2 = 16 * t ^ 2 - 4 * t`. -/
theorem zarankiewicz_k4t_eq (t : ℕ) :
    zarankiewicz ((4 * t).choose 2) (4 * t) 2 2 = 16 * t ^ 2 - 4 * t := by
  rw [zarankiewicz_choose_two_two_two, two_mul_choose_two_eq]
  cases t with
  | zero => simp
  | succ k =>
    have h4 : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
    rw [h4]
    have hsub : 4 * (k + 1) ≤ 16 * (k + 1) ^ 2 := by nlinarith
    zify [hsub]
    ring

/-- Algebraic cancellation identity for the $K_{4t}$ relative gap lower bound for `1 ≤ t`. -/
theorem k4t_gap_ratio_eq {t : ℕ} (ht : 1 ≤ t) :
    (4 * (t : ℝ) ^ 2 - 2 * (t : ℝ)) / (16 * (t : ℝ) ^ 2 - 4 * (t : ℝ)) =
      (2 * (t : ℝ) - 1) / (8 * (t : ℝ) - 2) := by
  have htR : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hne2t : (2 : ℝ) * (t : ℝ) ≠ 0 := by linarith
  have hnum : 4 * (t : ℝ) ^ 2 - 2 * (t : ℝ) = (2 * (t : ℝ)) * (2 * (t : ℝ) - 1) := by ring
  have hden : 16 * (t : ℝ) ^ 2 - 4 * (t : ℝ) = (2 * (t : ℝ)) * (8 * (t : ℝ) - 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hne2t]

/-- Relative gap lower bound `(2 * t - 1) / (8 * t - 2) ≤ (z_L - z) / z` on $K_{4t}$ dimensions
for `1 ≤ t`. -/
theorem k4t_relative_gap_ge {t : ℕ} (ht : 1 ≤ t) :
    (2 * (t : ℝ) - 1) / (8 * (t : ℝ) - 2) ≤
      ((limitedZarankiewicz ((4 * t).choose 2) (4 * t) : ℝ) -
        (zarankiewicz ((4 * t).choose 2) (4 * t) 2 2 : ℝ)) /
        (zarankiewicz ((4 * t).choose 2) (4 * t) 2 2 : ℝ) := by
  rw [← k4t_gap_ratio_eq ht]
  have hz_eq : zarankiewicz ((4 * t).choose 2) (4 * t) 2 2 = 2 * (4 * t).choose 2 :=
    zarankiewicz_choose_two_two_two (4 * t)
  have hsub2 : 2 * t ≤ 4 * t ^ 2 := by nlinarith
  have hsub4 : 4 * t ≤ 16 * t ^ 2 := by nlinarith
  have hbound : zarankiewicz ((4 * t).choose 2) (4 * t) 2 2 + (4 * t ^ 2 - 2 * t) ≤
      limitedZarankiewicz ((4 * t).choose 2) (4 * t) := by
    rw [hz_eq, ← Nat.add_sub_assoc hsub2]
    exact le_limitedZarankiewicz_k4t ht
  have hboundR : (zarankiewicz ((4 * t).choose 2) (4 * t) 2 2 : ℝ) +
      (4 * (t : ℝ) ^ 2 - 2 * (t : ℝ)) ≤
      (limitedZarankiewicz ((4 * t).choose 2) (4 * t) : ℝ) := by
    have hcast : ((zarankiewicz ((4 * t).choose 2) (4 * t) 2 2 + (4 * t ^ 2 - 2 * t) : ℕ) : ℝ) ≤
        (limitedZarankiewicz ((4 * t).choose 2) (4 * t) : ℝ) := Nat.cast_le.mpr hbound
    simpa [Nat.cast_sub hsub2] using hcast
  have hzR : (zarankiewicz ((4 * t).choose 2) (4 * t) 2 2 : ℝ) =
      16 * (t : ℝ) ^ 2 - 4 * (t : ℝ) := by
    rw [zarankiewicz_k4t_eq, Nat.cast_sub hsub4]
    push_cast
    ring
  have htR : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hz_pos : 0 < 16 * (t : ℝ) ^ 2 - 4 * (t : ℝ) := by nlinarith
  rw [hzR]
  exact div_le_div_of_nonneg_right (by linarith) hz_pos.le

/-- Asymptotic convergence `(2 * t - 1) / (8 * t - 2) → 1 / 4` as `t → ∞`. -/
theorem tendsto_k4t_relative_gap_lower_bound :
    Filter.Tendsto (fun t : ℕ ↦ (2 * (t : ℝ) - 1) / (8 * (t : ℝ) - 2))
      Filter.atTop (nhds ((1 : ℝ) / 4)) := by
  have hinv : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto
      (fun t : ℕ ↦ (2 - ((t : ℝ))⁻¹) / (8 - 2 * ((t : ℝ))⁻¹))
      Filter.atTop (nhds ((2 - 0) / (8 - 2 * 0))) :=
    (tendsto_const_nhds.sub hinv).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)) (by norm_num)
  have hval : ((2 : ℝ) - 0) / (8 - 2 * 0) = (1 : ℝ) / 4 := by norm_num
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  field_simp [ht0]

end K4tMainBounds

end Papers.arxiv_2609_07227
