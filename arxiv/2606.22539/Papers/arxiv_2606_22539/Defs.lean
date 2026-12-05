module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabh Singh, "Proof of the Finiteness of the
   Chromatic Number of Two-Dimensional Lacunary Distance Graphs", arXiv:2606.22539,
   https://arxiv.org/abs/2606.22539. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.LacunaryMatrix.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Definitions for Two-Dimensional Lacunary Integer Distance Graphs

This module introduces the basic definitions for integer distance graphs on $\mathbb{Z}^2$,
lacunary displacement sequences in $\mathbb{Z}^2 \setminus \{\mathbf{0}\}$, and lonely
vector sets with respect to nearest-integer distance on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$.
Infinite sequences are indexed over `ℕ` (0-based; any 1-based sequence shifts by `k ↦ k + 1`).

## Main declarations

- `Papers.arxiv_2606_22539.toEuclidean`: canonical embedding of $\mathbb{Z}^2$ into
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2606_22539.intDistanceGraph`: the integer distance graph $G(\mathbb{Z}^2, D)$
  on vertex set `ℤ × ℤ`.
- `Papers.arxiv_2606_22539.IsLacunary2D`: exponential Euclidean-norm growth of a sequence
  `d : ℕ → ℤ × ℤ` in $\mathbb{Z}^2 \setminus \{\mathbf{0}\}$, together with strict monotonicity
  of norms and injectivity (`IsLacunary2D.injective`).
- `Papers.arxiv_2606_22539.IsLonelyWith`, `Papers.arxiv_2606_22539.IsLonely`: loneliness of a
  distance set $D \subseteq \mathbb{Z}^2$ with multiplier $\boldsymbol{\alpha} \in [0, 1)^2$
  and gap $\delta > 0$.

## Source correspondence

- `main-paper.tex` (`arXiv:2606.22539`):
  - Section 1 (`intDistanceGraph`, Definition 1 `IsLacunary2D`).
  - Section 2 (Definition 2 `IsLonelyWith`, `IsLonely`).

## Formalization Notes

None for the definitions in Sections 1–2.
-/

@[expose] public section

namespace Papers.arxiv_2606_22539

/-- Canonical embedding of an integer lattice vector `(x, y) : ℤ × ℤ` into `EuclideanSpace ℝ
(Fin 2)`. -/
noncomputable def toEuclidean (v : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(v.1 : ℝ), (v.2 : ℝ)]

/-- Definitional unfolding of `toEuclidean`. -/
theorem toEuclidean_def (v : ℤ × ℤ) :
    toEuclidean v = WithLp.toLp 2 ![(v.1 : ℝ), (v.2 : ℝ)] := rfl

/-- Zero coordinate of `toEuclidean v`. -/
@[simp, grind =]
theorem toEuclidean_apply_zero (v : ℤ × ℤ) : toEuclidean v 0 = (v.1 : ℝ) := rfl

/-- First coordinate of `toEuclidean v`. -/
@[simp, grind =]
theorem toEuclidean_apply_one (v : ℤ × ℤ) : toEuclidean v 1 = (v.2 : ℝ) := rfl

/-- `toEuclidean` maps `(0, 0)` to `0`. -/
@[simp, grind =]
theorem toEuclidean_zero : toEuclidean (0 : ℤ × ℤ) = 0 := by
  ext i
  fin_cases i <;> simp

/-- `toEuclidean` preserves addition. -/
theorem toEuclidean_add (u v : ℤ × ℤ) : toEuclidean (u + v) = toEuclidean u + toEuclidean v := by
  ext i
  fin_cases i <;> simp

/-- `toEuclidean` preserves subtraction. -/
theorem toEuclidean_sub (u v : ℤ × ℤ) : toEuclidean (u - v) = toEuclidean u - toEuclidean v := by
  ext i
  fin_cases i <;> simp

/-- `toEuclidean` preserves negation. -/
theorem toEuclidean_neg (v : ℤ × ℤ) : toEuclidean (-v) = -toEuclidean v := by
  ext i
  fin_cases i <;> simp

/-- `toEuclidean` is injective. -/
theorem toEuclidean_injective : Function.Injective toEuclidean := by
  intro u v huv
  have h0 : toEuclidean u 0 = toEuclidean v 0 := congrArg (fun f ↦ f 0) huv
  have h1 : toEuclidean u 1 = toEuclidean v 1 := congrArg (fun f ↦ f 1) huv
  simp only [toEuclidean_apply_zero, toEuclidean_apply_one, Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

/-- `toEuclidean v = 0` if and only if `v = 0`. -/
@[simp, grind =]
theorem toEuclidean_eq_zero_iff {v : ℤ × ℤ} : toEuclidean v = 0 ↔ v = 0 := by
  rw [← toEuclidean_zero]
  exact toEuclidean_injective.eq_iff

/-- Squared Euclidean norm of `toEuclidean v`. -/
theorem norm_toEuclidean_sq (v : ℤ × ℤ) :
    ‖toEuclidean v‖ ^ 2 = (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- A nonzero integer vector `v : ℤ × ℤ` has strictly positive Euclidean norm. -/
theorem norm_toEuclidean_pos {v : ℤ × ℤ} (hv : v ≠ 0) : 0 < ‖toEuclidean v‖ :=
  norm_pos_iff.mpr (mt toEuclidean_eq_zero_iff.mp hv)

/-- The integer distance graph $G(\mathbb{Z}^2, D)$ on vertex set `ℤ × ℤ`: distinct vertices
`u` and `v` are adjacent iff `u - v ∈ D` or `v - u ∈ D`. -/
def intDistanceGraph (D : Set (ℤ × ℤ)) : SimpleGraph (ℤ × ℤ) where
  Adj u v := u ≠ v ∧ (u - v ∈ D ∨ v - u ∈ D)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `intDistanceGraph`. -/
@[simp, grind =]
theorem intDistanceGraph_adj {D : Set (ℤ × ℤ)} {u v : ℤ × ℤ} :
    (intDistanceGraph D).Adj u v ↔ u ≠ v ∧ (u - v ∈ D ∨ v - u ∈ D) := Iff.rfl

/-- When `0 ∉ D`, adjacency in `intDistanceGraph D` reduces to `u - v ∈ D ∨ v - u ∈ D`. -/
theorem intDistanceGraph_adj_of_zero_notMem {D : Set (ℤ × ℤ)} (h0 : (0 : ℤ × ℤ) ∉ D)
    {u v : ℤ × ℤ} :
    (intDistanceGraph D).Adj u v ↔ u - v ∈ D ∨ v - u ∈ D := by
  rw [intDistanceGraph_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  rw [sub_self] at h
  exact h.elim h0 h0

/-- A sequence of nonzero integer vectors `d : ℕ → ℤ × ℤ` is *lacunary* if there exists `r > 1`
such that `r * ‖toEuclidean (d k)‖ ≤ ‖toEuclidean (d (k + 1))‖` for all `k`. -/
def IsLacunary2D (d : ℕ → ℤ × ℤ) : Prop :=
  (∀ k : ℕ, d k ≠ 0) ∧ ∃ r : ℝ, 1 < r ∧ ∀ k : ℕ, r * ‖toEuclidean (d k)‖ ≤ ‖toEuclidean (d (k + 1))‖

/-- Definitional unfolding of `IsLacunary2D`. -/
theorem isLacunary2D_def (d : ℕ → ℤ × ℤ) :
    IsLacunary2D d =
      ((∀ k : ℕ, d k ≠ 0) ∧
        ∃ r : ℝ, 1 < r ∧ ∀ k : ℕ, r * ‖toEuclidean (d k)‖ ≤ ‖toEuclidean (d (k + 1))‖) := rfl

/-- Characterization of `IsLacunary2D`. -/
@[simp, grind =]
theorem isLacunary2D_iff {d : ℕ → ℤ × ℤ} :
    IsLacunary2D d ↔
      (∀ k : ℕ, d k ≠ 0) ∧
        ∃ r : ℝ, 1 < r ∧ ∀ k : ℕ, r * ‖toEuclidean (d k)‖ ≤ ‖toEuclidean (d (k + 1))‖ :=
  Iff.rfl

/-- Every term of a lacunary 2D integer sequence is nonzero. -/
theorem IsLacunary2D.ne_zero {d : ℕ → ℤ × ℤ} (hd : IsLacunary2D d) (k : ℕ) : d k ≠ 0 := hd.1 k

/-- The Euclidean norms of a lacunary 2D integer sequence are strictly increasing. -/
theorem IsLacunary2D.strictMono_norm {d : ℕ → ℤ × ℤ} (hd : IsLacunary2D d) :
    StrictMono (fun k ↦ ‖toEuclidean (d k)‖) := by
  rcases hd.2 with ⟨r, hr, hstep⟩
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hpos : 0 < ‖toEuclidean (d k)‖ := norm_toEuclidean_pos (hd.ne_zero k)
  exact (lt_mul_of_one_lt_left hpos hr).trans_le (hstep k)

/-- Every lacunary 2D integer sequence consists of pairwise distinct vectors. -/
theorem IsLacunary2D.injective {d : ℕ → ℤ × ℤ} (hd : IsLacunary2D d) : Function.Injective d := by
  intro i j hij
  have hnorm : ‖toEuclidean (d i)‖ = ‖toEuclidean (d j)‖ := by rw [hij]
  exact hd.strictMono_norm.injective hnorm

/-- A distance set `D : Set (ℤ × ℤ)` is *lonely with gap `δ`* (`0 < δ`) if there exists a
multiplier `α ∈ [0, 1) × [0, 1)` such that `δ ≤ Real.distInt (d.1 * α.1 + d.2 * α.2)` for all
`d ∈ D`. -/
def IsLonelyWith (D : Set (ℤ × ℤ)) (δ : ℝ) : Prop :=
  ∃ α : ℝ × ℝ, α.1 ∈ Set.Ico (0 : ℝ) 1 ∧ α.2 ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < δ ∧
    ∀ d ∈ D, δ ≤ Real.distInt ((d.1 : ℝ) * α.1 + (d.2 : ℝ) * α.2)

/-- Definitional unfolding of `IsLonelyWith`. -/
theorem isLonelyWith_def (D : Set (ℤ × ℤ)) (δ : ℝ) :
    IsLonelyWith D δ =
      (∃ α : ℝ × ℝ, α.1 ∈ Set.Ico (0 : ℝ) 1 ∧ α.2 ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < δ ∧
        ∀ d ∈ D, δ ≤ Real.distInt ((d.1 : ℝ) * α.1 + (d.2 : ℝ) * α.2)) := rfl

/-- Characterization of `IsLonelyWith`. -/
@[simp, grind =]
theorem isLonelyWith_iff {D : Set (ℤ × ℤ)} {δ : ℝ} :
    IsLonelyWith D δ ↔
      ∃ α : ℝ × ℝ, α.1 ∈ Set.Ico (0 : ℝ) 1 ∧ α.2 ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < δ ∧
        ∀ d ∈ D, δ ≤ Real.distInt ((d.1 : ℝ) * α.1 + (d.2 : ℝ) * α.2) := Iff.rfl

/-- The gap constant `δ` of `IsLonelyWith D δ` is strictly positive. -/
theorem IsLonelyWith.pos {D : Set (ℤ × ℤ)} {δ : ℝ} (hD : IsLonelyWith D δ) : 0 < δ :=
  let ⟨_, _, _, hδ, _⟩ := hD; hδ

/-- Any lonely distance set avoids the zero vector `(0, 0)`. -/
theorem IsLonelyWith.zero_notMem {D : Set (ℤ × ℤ)} {δ : ℝ} (hD : IsLonelyWith D δ) :
    (0 : ℤ × ℤ) ∉ D := by
  intro h0
  obtain ⟨α, _, _, hδ, h⟩ := hD
  have hle := h 0 h0
  simp only [Prod.fst_zero, Int.cast_zero, zero_mul, Prod.snd_zero, add_zero,
    Real.distInt_zero] at hle
  linarith

/-- A distance set `D : Set (ℤ × ℤ)` is *lonely* if it is lonely with some positive gap `δ > 0`. -/
def IsLonely (D : Set (ℤ × ℤ)) : Prop := ∃ δ : ℝ, IsLonelyWith D δ

/-- Definitional unfolding of `IsLonely`. -/
theorem isLonely_def (D : Set (ℤ × ℤ)) : IsLonely D = (∃ δ : ℝ, IsLonelyWith D δ) := rfl

/-- Characterization of `IsLonely`. -/
@[simp, grind =]
theorem isLonely_iff {D : Set (ℤ × ℤ)} : IsLonely D ↔ ∃ δ : ℝ, IsLonelyWith D δ := Iff.rfl

/-- Obtaining `IsLonely` from `IsLonelyWith`. -/
theorem IsLonelyWith.isLonely {D : Set (ℤ × ℤ)} {δ : ℝ} (hD : IsLonelyWith D δ) : IsLonely D :=
  ⟨δ, hD⟩

end Papers.arxiv_2606_22539
