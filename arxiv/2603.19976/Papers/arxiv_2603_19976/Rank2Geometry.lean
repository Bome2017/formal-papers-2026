module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19976.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-2 Nonnegative Gram Geometry

Formalization of Section 3 of *Constrained Nonnegative Gram Feasibility is
$\exists\mathbb{R}$-Complete* (`arXiv:2603.19976`):

1. **Anchor rows and anchor rigidity** (`IsAnchorPair`; `anchor_rigidity`): if $W = H H^\top$
with $H \in \mathbb{R}_+^{n \times 2}$
   satisfies $W_{ee} = 1$, $W_{ff} = 1$, and $W_{ef} = 0$, then up to swapping the two coordinates,
   $h_e = (1, 0)$ and $h_f = (0, 1)$.
2. **Coordinate-swap invariance** (`swapCols2`, `exists_normalized_anchors_of_rank2`): swapping the
   two columns of $H \in \mathbb{R}_+^{n \times 2}$ preserves nonnegativity and leaves $H H^\top$
   invariant, allowing every rank-2 realization with anchors $(e, f)$ to be normalized to
   $h_e = (1, 0)$ and $h_f = (0, 1)$.
3. **Variable rows, coordinate extraction, multiplication identity, and arithmetic realization**
   (`IsVariableRow`; `variable_encoding`; `coordinate_extraction`;
   `multiplication_identity`; `arithmetic_realization`): normalized variable rows satisfy $h_u =
   (x_u, 1)$ with
   $x_u = W_{eu} \ge 0$ and $\langle h_u, h_v \rangle = W_{uv} = x_u x_v + 1$, translating
   unit, addition, and multiplication relations into affine constraints on Gram entries.

## Main declarations

- `IsAnchorPair`.
- `anchor_rigidity`.
- `swapCols2`, `isNonnegMatrix_swapCols2`, `gramMatrix_swapCols2`,
  `exists_normalized_anchors_of_rank2`.
- `IsVariableRow`.
- `variable_encoding`.
- `coordinate_extraction`.
- `multiplication_identity`.
- `arithmetic_realization`.

## Source correspondence

- `03_geometry.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

/-! ### Anchor Rows, Anchor Rigidity, and Column-Swap Normalization -/

/-- Anchor row predicate: two indices `e, f` in a matrix `W` are anchors if
`W e e = 1`, `W f f = 1`, and `W e f = 0`. -/
def IsAnchorPair {n : Type*} (W : Matrix n n ℝ) (e f : n) : Prop :=
  W e e = 1 ∧ W f f = 1 ∧ W e f = 0

lemma isAnchorPair_def {n : Type*} (W : Matrix n n ℝ) (e f : n) :
    IsAnchorPair W e f = (W e e = 1 ∧ W f f = 1 ∧ W e f = 0) := rfl

@[simp, grind =] lemma isAnchorPair_iff {n : Type*} {W : Matrix n n ℝ} {e f : n} :
    IsAnchorPair W e f ↔ W e e = 1 ∧ W f f = 1 ∧ W e f = 0 := Iff.rfl

/-- **Anchor rigidity**: if `H : Matrix n (Fin 2) ℝ` is entrywise
nonnegative and `gramMatrix H` satisfies the anchor constraints for `(e, f)`, then up to swapping
the two coordinates, `h_e = (1, 0)` and `h_f = (0, 1)`. -/
theorem anchor_rigidity {n : Type*} {H : Matrix n (Fin 2) ℝ} (hH : IsNonnegMatrix H)
    {e f : n} (hanc : IsAnchorPair (gramMatrix H) e f) :
    (H e 0 = 1 ∧ H e 1 = 0 ∧ H f 0 = 0 ∧ H f 1 = 1) ∨
      (H e 0 = 0 ∧ H e 1 = 1 ∧ H f 0 = 1 ∧ H f 1 = 0) := by
  rcases hanc with ⟨hee, hff, hef⟩
  simp only [gramMatrix_apply, Fin.sum_univ_two] at hee hff hef
  have ha : 0 ≤ H e 0 := hH e 0
  have hb : 0 ≤ H e 1 := hH e 1
  have hc : 0 ≤ H f 0 := hH f 0
  have hd : 0 ≤ H f 1 := hH f 1
  have hac_nonneg : 0 ≤ H e 0 * H f 0 := mul_nonneg ha hc
  have hbd_nonneg : 0 ≤ H e 1 * H f 1 := mul_nonneg hb hd
  have hac : H e 0 * H f 0 = 0 := by linarith
  have hbd : H e 1 * H f 1 = 0 := by linarith
  rcases mul_eq_zero.mp hac with ha0 | hc0
  · have hb1 : H e 1 = 1 := by
      have hsq : H e 1 ^ 2 = 1 := by nlinarith
      nlinarith
    have hd0 : H f 1 = 0 := by
      rw [hb1, one_mul] at hbd
      exact hbd
    have hc1 : H f 0 = 1 := by
      have hsq : H f 0 ^ 2 = 1 := by nlinarith
      nlinarith
    exact Or.inr ⟨ha0, hb1, hc1, hd0⟩
  · have hd1 : H f 1 = 1 := by
      have hsq : H f 1 ^ 2 = 1 := by nlinarith
      nlinarith
    have hb0 : H e 1 = 0 := by
      rw [hd1, mul_one] at hbd
      exact hbd
    have ha1 : H e 0 = 1 := by
      have hsq : H e 0 ^ 2 = 1 := by nlinarith
      nlinarith
    exact Or.inl ⟨ha1, hb0, hc0, hd1⟩

/-- Swap the two columns of a rank-2 factor matrix `H : Matrix n (Fin 2) ℝ`. -/
def swapCols2 {n : Type*} (H : Matrix n (Fin 2) ℝ) : Matrix n (Fin 2) ℝ :=
  fun i k ↦ H i (Equiv.swap (0 : Fin 2) 1 k)

lemma swapCols2_def {n : Type*} (H : Matrix n (Fin 2) ℝ) :
    swapCols2 H = fun i k ↦ H i (Equiv.swap (0 : Fin 2) 1 k) := rfl

@[simp, grind =] lemma swapCols2_apply_zero {n : Type*} (H : Matrix n (Fin 2) ℝ) (i : n) :
    swapCols2 H i 0 = H i 1 := rfl

@[simp, grind =] lemma swapCols2_apply_one {n : Type*} (H : Matrix n (Fin 2) ℝ) (i : n) :
    swapCols2 H i 1 = H i 0 := rfl

/-- Swapping the two columns preserves entrywise nonnegativity. -/
theorem isNonnegMatrix_swapCols2 {n : Type*} {H : Matrix n (Fin 2) ℝ} (hH : IsNonnegMatrix H) :
    IsNonnegMatrix (swapCols2 H) := fun i k ↦ by
  fin_cases k
  · exact hH i 1
  · exact hH i 0

/-- Swapping the two columns leaves the Gram matrix `H * Hᵀ` invariant. -/
@[simp, grind =] theorem gramMatrix_swapCols2 {n : Type*} (H : Matrix n (Fin 2) ℝ) :
    gramMatrix (swapCols2 H) = gramMatrix H := by
  ext i j
  simp only [gramMatrix_apply, Fin.sum_univ_two, swapCols2_apply_zero, swapCols2_apply_one]
  ring

/-- Normalization of rank-2 anchors: any nonnegative rank-2 factor matrix
satisfying the anchor constraints for `(e, f)` admits a nonnegative rank-2 factor matrix `H'` with
the exact same Gram matrix (`gramMatrix H' = gramMatrix H`) and canonical anchor rows
`H' e = (1, 0)` and `H' f = (0, 1)`. -/
theorem exists_normalized_anchors_of_rank2 {n : Type*} {H : Matrix n (Fin 2) ℝ}
    (hH : IsNonnegMatrix H) {e f : n} (hanc : IsAnchorPair (gramMatrix H) e f) :
    ∃ H' : Matrix n (Fin 2) ℝ,
      IsNonnegMatrix H' ∧
      gramMatrix H' = gramMatrix H ∧
      H' e 0 = 1 ∧ H' e 1 = 0 ∧ H' f 0 = 0 ∧ H' f 1 = 1 := by
  rcases anchor_rigidity hH hanc with h1 | h2
  · exact ⟨H, hH, rfl, h1⟩
  · refine ⟨swapCols2 H, isNonnegMatrix_swapCols2 hH, gramMatrix_swapCols2 H, ?_⟩
    simp [h2]

/-! ### Variable Rows, Coordinate Extraction, Multiplication Identity, and Arithmetic Realization -/

/-- Variable row predicate: relative to anchor `f`, an index `u` is a
variable row in `W` if `W f u = 1`. -/
def IsVariableRow {n : Type*} (W : Matrix n n ℝ) (f u : n) : Prop :=
  W f u = 1

lemma isVariableRow_def {n : Type*} (W : Matrix n n ℝ) (f u : n) :
    IsVariableRow W f u = (W f u = 1) := rfl

@[simp, grind =] lemma isVariableRow_iff {n : Type*} {W : Matrix n n ℝ} {f u : n} :
    IsVariableRow W f u ↔ W f u = 1 := Iff.rfl

/-- **Variable encoding**: under the anchor normalization
`h_e = (1, 0)` and `h_f = (0, 1)`, every nonnegative variable row `u` satisfying `W f u = 1` has
the unique representation `h_u = (x_u, 1)` for a unique scalar `x_u ≥ 0` (namely `x_u = H u 0`). -/
theorem variable_encoding {n : Type*} {H : Matrix n (Fin 2) ℝ} (hH : IsNonnegMatrix H)
    {f u : n} (hf0 : H f 0 = 0) (hf1 : H f 1 = 1)
    (hu : IsVariableRow (gramMatrix H) f u) :
    ∃! x : ℝ, 0 ≤ x ∧ H u 0 = x ∧ H u 1 = 1 := by
  rw [isVariableRow_iff, gramMatrix_apply, Fin.sum_univ_two, hf0, hf1, zero_mul, zero_add,
    one_mul] at hu
  refine ⟨H u 0, ⟨hH u 0, rfl, hu⟩, ?_⟩
  rintro x ⟨_, hx0, _⟩
  exact hx0.symm

/-- **Coordinate extraction**: under the normalized anchor
assumption `h_e = (1, 0)` and `h_f = (0, 1)`, if `u` is a variable row encoding `x_u`
(`h_u = (x_u, 1)`), then `W e u = x_u`. -/
theorem coordinate_extraction {n : Type*} (H : Matrix n (Fin 2) ℝ) {e u : n} {x : ℝ}
    (he0 : H e 0 = 1) (he1 : H e 1 = 0) (hu0 : H u 0 = x) (hu1 : H u 1 = 1) :
    gramMatrix H e u = x := by
  simp only [gramMatrix_apply, Fin.sum_univ_two, he0, he1, hu0, hu1]
  ring

/-- **Multiplication identity**: if variable rows `u` and
`v` encode scalars `x_u` and `x_v` (`h_u = (x_u, 1)` and `h_v = (x_v, 1)`), then
`W u v = x_u * x_v + 1`. -/
theorem multiplication_identity {n : Type*} (H : Matrix n (Fin 2) ℝ) {u v : n} {x y : ℝ}
    (hu0 : H u 0 = x) (hu1 : H u 1 = 1) (hv0 : H v 0 = y) (hv1 : H v 1 = 1) :
    gramMatrix H u v = x * y + 1 := by
  simp only [gramMatrix_apply, Fin.sum_univ_two, hu0, hu1, hv0, hv1]
  ring

/-- **Arithmetic realization in rank 2**: under normalized
anchors `h_e = (1, 0)`, `h_f = (0, 1)` and variable rows `u, v, w` encoding `x_u, x_v, x_w`:
1. `x_u = 1 ↔ W e u = 1`,
2. `x_u + x_v = x_w ↔ W e u + W e v - W e w = 0`,
3. `x_u * x_v = x_w ↔ W u v - W e w - 1 = 0`. -/
theorem arithmetic_realization {n : Type*} (H : Matrix n (Fin 2) ℝ) {e u v w : n}
    {xu xv xw : ℝ} (he0 : H e 0 = 1) (he1 : H e 1 = 0)
    (hu0 : H u 0 = xu) (hu1 : H u 1 = 1)
    (hv0 : H v 0 = xv) (hv1 : H v 1 = 1)
    (hw0 : H w 0 = xw) (hw1 : H w 1 = 1) :
    (xu = 1 ↔ gramMatrix H e u = 1) ∧
    (xu + xv = xw ↔ gramMatrix H e u + gramMatrix H e v - gramMatrix H e w = 0) ∧
    (xu * xv = xw ↔ gramMatrix H u v - gramMatrix H e w - 1 = 0) := by
  have heu : gramMatrix H e u = xu := coordinate_extraction H he0 he1 hu0 hu1
  have hev : gramMatrix H e v = xv := coordinate_extraction H he0 he1 hv0 hv1
  have hew : gramMatrix H e w = xw := coordinate_extraction H he0 he1 hw0 hw1
  have huv : gramMatrix H u v = xu * xv + 1 := multiplication_identity H hu0 hu1 hv0 hv1
  refine ⟨?_, ?_, ?_⟩
  · rw [heu]
  · rw [heu, hev, hew]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [huv, hew]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Papers.arxiv_2603_19976
