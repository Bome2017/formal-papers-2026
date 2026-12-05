module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Albach, Jean-François Barraud,
   Misha Bialy, Johanna Bimmermann, Ana Chávez Cáliz, Mihai Damian, Lina Deschamps, Umberto
   Hryniewicz, Vincent Humilière, Boris Khesin, Levin Maier, Agustin Moreno, Alexandru Oancea,
   Olga Paris-Romaskevich, Alfonso Sorrentino, Serge Tabachnikov, "Open problems in billiards
   and quantitative symplectic geometry", arXiv:2602.12896, https://arxiv.org/abs/2602.12896v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.IntervalCases

/-!
# Parallelogram Tiling Billiards and Foldable Universal Covers (`Paris-Romaskevich.tex`)

Lean 4 formalization of the geometric constructions and Proposition 1 in Olga
Paris-Romaskevich's contribution
(`Contributions/Paris-Romaskevich.tex`, lines 37, 64–91) to
*Open problems in billiards and quantitative symplectic geometry* (`arXiv:2602.12896v1`):

1. **Vertex defect of a parallelogram tiling (`Paris-Romaskevich.tex`, line 64)**:
   `parallelogramVertexDefect α = 4 α - 2 π`, vanishing if and only if `α = π / 2`
   (`parallelogramVertexDefect_eq_zero_iff`).
2. **Accordion folding and planar affine holonomy (`Paris-Romaskevich.tex`, lines 65–70)**:
   - Planar affine isometries `AffineIsom2` (`linear` part `fold_L` in `O(2)` plus translation),
     axial reflections `axialRefl2 θ p`, and four-edge vertex holonomy `vertexHolonomy α v`
     (`refl2_mul_refl2`, `four_edge_reflections_eq_rot2`, `vertexHolonomy_eq`).
3. **Foldability Conditions C1/C2 and Proposition 1 (`Prop_angles_for_cover`, Marty–P.-R.,
   `Paris-Romaskevich.tex`, lines 71–91)**:
   - Parallelogram lattice `parallelogramLattice a b α = ℤ a ⊕ ℤ b` with edge vectors
     `vecA a = (a, 0)` and `vecB b α = (b cos α, b sin α)`, and folding translation subgroup
     `foldingTranslations a b α` (`fold(ker fold_L)`).
   - Condition C1 (`IsFiniteLinearHolonomy α`: `rot2 (4 α) ^ q = 1` for some `q > 0`) and
     Condition C2 (`IsRankTwoFoldingLattice a b α`: `foldingTranslations a b α` is a full-rank
     discrete lattice commensurable with `parallelogramLattice a b α`).
   - Complete biconditional (`prop_angles_for_cover_iff`): for `a, b > 0` and acute
     `α ∈ (0, π / 2)`, `IsFiniteLinearHolonomy α ∧ IsRankTwoFoldingLattice a b α` holds
     **if and only if**
     (1) `α ∈ {π / 12, 5 π / 12, π / 6, π / 3, π / 8, 3 π / 8, π / 4}` and
     (2) `rot2 (4 α)` preserves the rational lattice `ℚ a ⊕ ℚ b`
     (`PreservesRationalParallelogramLattice a b α`).
   - At `α = π / 4`, `rot2 (4 α) = -I₂`, which preserves `ℚ a ⊕ ℚ b` unconditionally for all
     `a, b > 0` (`rot2_four_mul_pi_div_four`, `preservesRationalParallelogramLattice_pi_div_four`).

## Main declarations

- `Papers.arxiv_2602_12896.parallelogramVertexDefect`,
  `Papers.arxiv_2602_12896.parallelogramVertexDefect_eq_zero_iff`.
- `Papers.arxiv_2602_12896.rot2`, `Papers.arxiv_2602_12896.refl2`,
  `Papers.arxiv_2602_12896.refl2_mul_refl2`,
  `Papers.arxiv_2602_12896.four_edge_reflections_eq_rot2`,
  `Papers.arxiv_2602_12896.rot2_four_mul_pi_div_four`.
- `Papers.arxiv_2602_12896.AffineIsom2`, `Papers.arxiv_2602_12896.axialRefl2`,
  `Papers.arxiv_2602_12896.vertexHolonomy`, `Papers.arxiv_2602_12896.vertexHolonomy_eq`.
- `Papers.arxiv_2602_12896.parallelogramLattice`,
  `Papers.arxiv_2602_12896.foldingTranslations`,
  `Papers.arxiv_2602_12896.IsFiniteLinearHolonomy`,
  `Papers.arxiv_2602_12896.IsRankTwoFoldingLattice`,
  `Papers.arxiv_2602_12896.PreservesRationalParallelogramLattice`,
  `Papers.arxiv_2602_12896.crystallographic_acute_angles_iff`,
  `Papers.arxiv_2602_12896.prop_angles_for_cover_iff`.

## Source correspondence

- `Contributions/Paris-Romaskevich.tex` (lines 37, 64–91,
  including Proposition `\label{Prop_angles_for_cover}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix Real

namespace Papers.arxiv_2602_12896

/-! ### Vertex defect and planar folding holonomy -/

/-- Vertex defect `4 α - 2 π` of a planar parallelogram tiling with interior angle `α`. -/
def parallelogramVertexDefect (α : ℝ) : ℝ :=
  4 * α - 2 * Real.pi

/-- A parallelogram tiling is locally foldable (`parallelogramVertexDefect α = 0`) if and only if
`α = π / 2` (rectangular tiles). -/
theorem parallelogramVertexDefect_eq_zero_iff (α : ℝ) :
    parallelogramVertexDefect α = 0 ↔ α = Real.pi / 2 := by
  unfold parallelogramVertexDefect
  constructor <;> intro h <;> linarith

/-- `2 × 2` counterclockwise rotation matrix `R_θ` by angle `θ`. -/
def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

/-- `2 × 2` orthogonal reflection matrix across the line through the origin at angle `θ`. -/
def refl2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos (2 * θ) else Real.sin (2 * θ))
    else (if j = 0 then Real.sin (2 * θ) else -Real.cos (2 * θ))

private lemma rot2_zero : rot2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2]

private lemma rot2_add (θ₁ θ₂ : ℝ) : rot2 (θ₁ + θ₂) = rot2 θ₁ * rot2 θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
  · rw [Real.cos_add]; ring
  · rw [Real.sin_add]; ring
  · rw [Real.sin_add]
  · rw [Real.cos_add]; ring

private lemma rot2_pow (θ : ℝ) (n : ℕ) : rot2 θ ^ n = rot2 ((n : ℝ) * θ) := by
  induction n with
  | zero => simp [rot2_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← rot2_add]
    congr 1
    push_cast
    ring

private lemma rot2_det (θ : ℝ) : (rot2 θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rot2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  calc Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ
    _ = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
    _ = 1 := Real.cos_sq_add_sin_sq θ

/-- The composition of two planar reflections across lines at angles `θ₁` and `θ₂` is the rotation
`rot2 (2 * (θ₁ - θ₂))`. -/
theorem refl2_mul_refl2 (θ₁ θ₂ : ℝ) :
    refl2 θ₁ * refl2 θ₂ = rot2 (2 * (θ₁ - θ₂)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [refl2, rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
  · rw [show 2 * (θ₁ - θ₂) = 2 * θ₁ - 2 * θ₂ by ring, Real.cos_sub]
  · rw [show 2 * (θ₁ - θ₂) = 2 * θ₁ - 2 * θ₂ by ring, Real.sin_sub]
    ring
  · rw [show 2 * (θ₁ - θ₂) = 2 * θ₁ - 2 * θ₂ by ring, Real.sin_sub]
    ring
  · rw [show 2 * (θ₁ - θ₂) = 2 * θ₁ - 2 * θ₂ by ring, Real.cos_sub]
    ring

/-- Composing the four edge reflections around a vertex of a parallelogram with interior angles `α`
and `π - α` (directions `0`, `α`, `π`, `π + α`) yields the rotation `rot2 (4 * α)`. -/
theorem four_edge_reflections_eq_rot2 (α : ℝ) :
    (refl2 (Real.pi + α) * refl2 Real.pi) * (refl2 α * refl2 0) = rot2 (4 * α) := by
  rw [refl2_mul_refl2, refl2_mul_refl2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
  · rw [show 4 * α = 2 * (Real.pi + α - Real.pi) + 2 * (α - 0) by ring, Real.cos_add]
    ring
  · rw [show 4 * α = 2 * (Real.pi + α - Real.pi) + 2 * (α - 0) by ring, Real.sin_add]
    ring
  · rw [show 4 * α = 2 * (Real.pi + α - Real.pi) + 2 * (α - 0) by ring, Real.sin_add]
  · rw [show 4 * α = 2 * (Real.pi + α - Real.pi) + 2 * (α - 0) by ring, Real.cos_add]
    ring

/-- At `α = π / 4`, the vertex holonomy `rot2 (4 * α)` equals `-1`, which preserves every lattice
`ℚ a ⊕ ℚ b` regardless of the side lengths `a, b`. -/
theorem rot2_four_mul_pi_div_four :
    rot2 (4 * (Real.pi / 4)) = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h4 : 4 * (Real.pi / 4) = Real.pi := by ring
  rw [h4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot2, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      Real.cos_pi, Real.sin_pi, neg_zero]

/-! ### Planar affine folding holonomy (`fold`, `fold_L`, and vertex loops) -/

/-- Planar affine isometry `x ↦ linear *ᵥ x + trans` in `Isom(ℝ²)`, separating the orthogonal
linear part `fold_L` from the translation part (`Paris-Romaskevich.tex`, lines 66–71). -/
@[ext]
structure AffineIsom2 where
  /-- Orthogonal linear part `fold_L ∈ O(2)`. -/
  linear : Matrix (Fin 2) (Fin 2) ℝ
  /-- Translation vector in `ℝ²`. -/
  trans : Fin 2 → ℝ

/-- Action of a planar affine isometry on `ℝ²`. -/
def AffineIsom2.apply (g : AffineIsom2) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  g.linear *ᵥ x + g.trans

/-- Composition of two planar affine isometries. -/
def AffineIsom2.comp (g₁ g₂ : AffineIsom2) : AffineIsom2 where
  linear := g₁.linear * g₂.linear
  trans := g₁.linear *ᵥ g₂.trans + g₁.trans

@[simp]
theorem AffineIsom2.comp_apply (g₁ g₂ : AffineIsom2) (x : Fin 2 → ℝ) :
    (g₁.comp g₂).apply x = g₁.apply (g₂.apply x) := by
  simp only [AffineIsom2.apply, AffineIsom2.comp, Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

/-- Axial reflection across the line through `p : Fin 2 → ℝ` at angle `θ : ℝ`. -/
def axialRefl2 (θ : ℝ) (p : Fin 2 → ℝ) : AffineIsom2 where
  linear := refl2 θ
  trans := p - refl2 θ *ᵥ p

/-- Accordion folding isometry around a vertex `v` of a parallelogram tiling with angle `α`,
composing the four axial reflections across the edges incident to `v`. -/
def vertexHolonomy (α : ℝ) (v : Fin 2 → ℝ) : AffineIsom2 :=
  ((axialRefl2 (Real.pi + α) v).comp (axialRefl2 Real.pi v)).comp
    ((axialRefl2 α v).comp (axialRefl2 0 v))

/-- Around any vertex `v`, the four-edge accordion folding `vertexHolonomy α v` is the planar
rotation of angle `4 * α` centered at `v` (`Paris-Romaskevich.tex`, line 97). -/
theorem vertexHolonomy_eq (α : ℝ) (v : Fin 2 → ℝ) :
    vertexHolonomy α v = ⟨rot2 (4 * α), v - rot2 (4 * α) *ᵥ v⟩ := by
  have hlin : (refl2 (Real.pi + α) * refl2 Real.pi) * (refl2 α * refl2 0) = rot2 (4 * α) :=
    four_edge_reflections_eq_rot2 α
  ext : 1
  · exact hlin
  · dsimp only [vertexHolonomy, AffineIsom2.comp, axialRefl2]
    have h1 : refl2 α *ᵥ (v - refl2 0 *ᵥ v) + (v - refl2 α *ᵥ v) =
        v - (refl2 α * refl2 0) *ᵥ v := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      abel
    rw [h1, ← add_assoc]
    have h2 : refl2 Real.pi *ᵥ (v - (refl2 α * refl2 0) *ᵥ v) + (v - refl2 Real.pi *ᵥ v) =
        v - (refl2 Real.pi * (refl2 α * refl2 0)) *ᵥ v := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      abel
    have h2' : (refl2 (Real.pi + α) * refl2 Real.pi) *ᵥ (v - (refl2 α * refl2 0) *ᵥ v) +
        refl2 (Real.pi + α) *ᵥ (v - refl2 Real.pi *ᵥ v) =
        refl2 (Real.pi + α) *ᵥ (v - (refl2 Real.pi * (refl2 α * refl2 0)) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, h2]
    rw [h2']
    have h3 : refl2 (Real.pi + α) *ᵥ (v - (refl2 Real.pi * (refl2 α * refl2 0)) *ᵥ v) +
        (v - refl2 (Real.pi + α) *ᵥ v) =
        v - ((refl2 (Real.pi + α) * refl2 Real.pi) * (refl2 α * refl2 0)) *ᵥ v := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    rw [h3, hlin]

/-! ### Parallelogram lattice, Conditions C1/C2, and Proposition 1 (`Prop_angles_for_cover`) -/

/-- First side vector `a = (a, 0)` of a parallelogram tile. -/
def parallelogramVecA (a : ℝ) : Fin 2 → ℝ := ![a, 0]

/-- Second side vector `b = (b cos α, b sin α)` of a parallelogram tile with angle `α`. -/
def parallelogramVecB (b α : ℝ) : Fin 2 → ℝ := ![b * Real.cos α, b * Real.sin α]

/-- Basis matrix `[a | b]` whose columns are the parallelogram side vectors `a` and `b`. -/
def parallelogramBasisMatrix (a b α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then parallelogramVecA a i else parallelogramVecB b α i

private lemma isUnit_parallelogramBasisMatrix_det {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : 0 < α) (hpi : α < Real.pi) :
    IsUnit (parallelogramBasisMatrix a b α).det := by
  rw [Matrix.det_fin_two]
  simp only [parallelogramBasisMatrix, parallelogramVecA, parallelogramVecB, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hpos : 0 < a * (b * Real.sin α) - b * Real.cos α * 0 := by
    have : 0 < a * (b * Real.sin α) := mul_pos ha (mul_pos hb hsin)
    linarith
  exact IsUnit.mk0 _ hpos.ne'

private lemma isUnit_one_sub_rot2_det {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi / 2) :
    IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - rot2 (4 * α)).det := by
  rw [Matrix.det_fin_two]
  simp only [rot2, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hlt : Real.cos (4 * α) < 1 := by
    rcases le_or_gt (4 * α) Real.pi with hle | hgt
    · rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle (by linarith)
    · rw [← Real.cos_two_pi_sub, ← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hpos : 0 < (1 - Real.cos (4 * α)) * (1 - Real.cos (4 * α)) -
      (0 - -Real.sin (4 * α)) * (0 - Real.sin (4 * α)) := by
    have hid : (1 - Real.cos (4 * α)) * (1 - Real.cos (4 * α)) -
        (0 - -Real.sin (4 * α)) * (0 - Real.sin (4 * α)) = 2 * (1 - Real.cos (4 * α)) := by
      have hsc := Real.cos_sq_add_sin_sq (4 * α)
      nlinarith
    rw [hid]
    linarith
  exact IsUnit.mk0 _ hpos.ne'

/-- The rank-`2` parallelogram lattice `ℤ a ⊕ ℤ b ⊂ ℝ²`. -/
def parallelogramLattice (a b α : ℝ) : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ {parallelogramVecA a, parallelogramVecB b α}

/-- The translation subgroup `fold(ker fold_L) ⊂ ℝ²` generated by the relative vertex-holonomy
translations `(rot2 (4 * α) ^ j) *ᵥ ((1 - rot2 (4 * α)) *ᵥ v)` for `v ∈ ℤ a ⊕ ℤ b`
(`Paris-Romaskevich.tex`, lines 71–78). -/
def foldingTranslations (a b α : ℝ) : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ { w : Fin 2 → ℝ | ∃ (j : ℕ) (v : Fin 2 → ℝ),
    v ∈ parallelogramLattice a b α ∧
    w = (rot2 (4 * α) ^ j) *ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ) - rot2 (4 * α)) *ᵥ v) }

/-- **Condition C1 (`Paris-Romaskevich.tex`, line 75)**: the linear holonomy subgroup generated by
`rot2 (4 * α)` in `O(2)` is finite (`rot2 (4 * α) ^ q = 1` for some `q > 0`). -/
def IsFiniteLinearHolonomy (α : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ rot2 (4 * α) ^ q = 1

/-- **Condition C2 (`Paris-Romaskevich.tex`, line 76)**: the translation image
`foldingTranslations a b α` (`fold(ker fold_L)`) is a discrete rank-`2` lattice in `ℝ²`
commensurable with `parallelogramLattice a b α`. -/
def IsRankTwoFoldingLattice (a b α : ℝ) : Prop :=
  ∃ D₁ D₂ : ℕ, 0 < D₁ ∧ 0 < D₂ ∧
    (∀ v ∈ parallelogramLattice a b α, (D₁ : ℤ) • v ∈ foldingTranslations a b α) ∧
    (∀ w ∈ foldingTranslations a b α, (D₂ : ℤ) • w ∈ parallelogramLattice a b α)

/-- **Condition 2 of Proposition 1 (`Paris-Romaskevich.tex`, line 87)**:
the rational lattice `ℚ a ⊕ ℚ b` is preserved by `rot2 (4 * α)`. -/
def PreservesRationalParallelogramLattice (a b α : ℝ) : Prop :=
  ∃ Q : Matrix (Fin 2) (Fin 2) ℚ,
    rot2 (4 * α) * parallelogramBasisMatrix a b α = parallelogramBasisMatrix a b α * Q.map Rat.cast

/-- At `α = π / 4`, `PreservesRationalParallelogramLattice a b (π / 4)` holds for all `a, b`
(`Paris-Romaskevich.tex`, line 91). -/
theorem preservesRationalParallelogramLattice_pi_div_four (a b : ℝ) :
    PreservesRationalParallelogramLattice a b (Real.pi / 4) := by
  refine ⟨(-1 : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast, ?_⟩
  rw [rot2_four_mul_pi_div_four, neg_one_mul]
  have hmap : ((-1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) =
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmap, mul_neg_one]

/-- **Crystallographic trace condition**: if `rot2 (4 * α)` preserves a rank-`2` lattice
(so `P * rot2 (4 * α) = A.map Int.cast * P` for an invertible real matrix `P` and an integer
matrix `A : Matrix (Fin 2) (Fin 2) ℤ`), then `2 * cos (4 * α)` is an integer. -/
theorem exists_int_trace_of_conj_intMatrix {α : ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsUnit P.det)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hconj : P * rot2 (4 * α) = A.map Int.cast * P) :
    ∃ k : ℤ, 2 * Real.cos (4 * α) = (k : ℝ) := by
  refine ⟨Matrix.trace A, ?_⟩
  have htr_rot : Matrix.trace (rot2 (4 * α)) = 2 * Real.cos (4 * α) := by
    simp only [rot2, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  have htr_int : Matrix.trace (A.map (Int.cast : ℤ → ℝ)) = ((Matrix.trace A : ℤ) : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, Int.cast_sum]
  have hP_inv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hsim : rot2 (4 * α) = P⁻¹ * (A.map Int.cast) * P := by
    calc rot2 (4 * α) = (P⁻¹ * P) * rot2 (4 * α) := by rw [hP_inv, one_mul]
      _ = P⁻¹ * (P * rot2 (4 * α)) := by rw [Matrix.mul_assoc]
      _ = P⁻¹ * (A.map Int.cast * P) := by rw [hconj]
      _ = P⁻¹ * (A.map Int.cast) * P := by rw [Matrix.mul_assoc]
  rw [← htr_rot, hsim, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv P hP, one_mul, htr_int]

private lemma cos_four_mul_eq_one_half_iff {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi / 2) :
    Real.cos (4 * α) = 1 / 2 ↔ α = Real.pi / 12 ∨ α = 5 * Real.pi / 12 := by
  constructor
  · intro hcos
    rcases le_or_gt (4 * α) Real.pi with hle | hgt
    · have h4 : 4 * α = Real.pi / 3 := by
        apply Real.injOn_cos ⟨by linarith, hle⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        rw [hcos, Real.cos_pi_div_three]
      left; linarith
    · have h4 : 2 * Real.pi - 4 * α = Real.pi / 3 := by
        apply Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        rw [Real.cos_two_pi_sub, hcos, Real.cos_pi_div_three]
      right; linarith
  · rintro (rfl | rfl)
    · rw [show 4 * (Real.pi / 12) = Real.pi / 3 by ring, Real.cos_pi_div_three]
    · rw [show 4 * (5 * Real.pi / 12) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_three]

private lemma cos_four_mul_eq_zero_iff {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi / 2) :
    Real.cos (4 * α) = 0 ↔ α = Real.pi / 8 ∨ α = 3 * Real.pi / 8 := by
  constructor
  · intro hcos
    rcases le_or_gt (4 * α) Real.pi with hle | hgt
    · have h4 : 4 * α = Real.pi / 2 := by
        apply Real.injOn_cos ⟨by linarith, hle⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        rw [hcos, Real.cos_pi_div_two]
      left; linarith
    · have h4 : 2 * Real.pi - 4 * α = Real.pi / 2 := by
        apply Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        rw [Real.cos_two_pi_sub, hcos, Real.cos_pi_div_two]
      right; linarith
  · rintro (rfl | rfl)
    · rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    · rw [show 4 * (3 * Real.pi / 8) = 2 * Real.pi - Real.pi / 2 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_two]

private lemma cos_four_mul_eq_neg_one_half_iff {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi / 2) :
    Real.cos (4 * α) = -(1 / 2) ↔ α = Real.pi / 6 ∨ α = Real.pi / 3 := by
  constructor
  · intro hcos
    rcases le_or_gt (4 * α) Real.pi with hle | hgt
    · have h4 : 4 * α = 2 * Real.pi / 3 := by
        apply Real.injOn_cos ⟨by linarith, hle⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        rw [hcos, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      left; linarith
    · have h4 : 2 * Real.pi - 4 * α = 2 * Real.pi / 3 := by
        apply Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        rw [Real.cos_two_pi_sub, hcos, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
      right; linarith
  · rintro (rfl | rfl)
    · rw [show 4 * (Real.pi / 6) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    · rw [show 4 * (Real.pi / 3) = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
        Real.cos_two_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_four_mul_eq_neg_one_iff {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi / 2) :
    Real.cos (4 * α) = -1 ↔ α = Real.pi / 4 := by
  constructor
  · intro hcos
    rcases le_or_gt (4 * α) Real.pi with hle | hgt
    · have h4 : 4 * α = Real.pi := by
        apply Real.injOn_cos ⟨by linarith, hle⟩ ⟨by positivity, le_rfl⟩
        rw [hcos, Real.cos_pi]
      linarith
    · have h4 : 2 * Real.pi - 4 * α = Real.pi := by
        apply Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, le_rfl⟩
        rw [Real.cos_two_pi_sub, hcos, Real.cos_pi]
      linarith
  · rintro rfl
    rw [show 4 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]

/-- **Classification of crystallographic acute angles (`Prop_angles_for_cover`, Marty–P.-R.)**:
for an acute parallelogram angle `α ∈ (0, π / 2)`, the crystallographic trace condition
`∃ k : ℤ, 2 * cos (4 * α) = k` holds if and only if `α` is one of the seven angles
`π / 12`, `5 π / 12`, `π / 6`, `π / 3`, `π / 8`, `3 π / 8`, or `π / 4`. -/
theorem crystallographic_acute_angles_iff {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi / 2) :
    (∃ k : ℤ, 2 * Real.cos (4 * α) = (k : ℝ)) ↔
      α = Real.pi / 12 ∨ α = 5 * Real.pi / 12 ∨ α = Real.pi / 6 ∨ α = Real.pi / 3 ∨
        α = Real.pi / 8 ∨ α = 3 * Real.pi / 8 ∨ α = Real.pi / 4 := by
  constructor
  · rintro ⟨k, hk⟩
    have hlo : ((-2 : ℤ) : ℝ) ≤ (k : ℝ) := by
      push_cast
      linarith [Real.neg_one_le_cos (4 * α)]
    have hhi : (k : ℝ) ≤ ((2 : ℤ) : ℝ) := by
      push_cast
      linarith [Real.cos_le_one (4 * α)]
    have hk_lo : -2 ≤ k := Int.cast_le.1 hlo
    have hk_hi : k ≤ 2 := Int.cast_le.1 hhi
    interval_cases k
    · have hcos : Real.cos (4 * α) = -1 := by push_cast at hk; linarith
      right; right; right; right; right; right
      exact (cos_four_mul_eq_neg_one_iff h0 hpi).1 hcos
    · have hcos : Real.cos (4 * α) = -(1 / 2) := by push_cast at hk; linarith
      rcases (cos_four_mul_eq_neg_one_half_iff h0 hpi).1 hcos with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have hcos : Real.cos (4 * α) = 0 := by push_cast at hk; linarith
      rcases (cos_four_mul_eq_zero_iff h0 hpi).1 hcos with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · have hcos : Real.cos (4 * α) = 1 / 2 := by push_cast at hk; linarith
      rcases (cos_four_mul_eq_one_half_iff h0 hpi).1 hcos with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exfalso
      have hcos : Real.cos (4 * α) = 1 := by push_cast at hk; linarith
      rcases le_or_gt (4 * α) Real.pi with hle | hgt
      · have h4 : 4 * α = 0 := by
          apply Real.injOn_cos ⟨by linarith, hle⟩ ⟨le_rfl, Real.pi_pos.le⟩
          rw [hcos, Real.cos_zero]
        linarith
      · have h4 : 2 * Real.pi - 4 * α = 0 := by
          apply Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨le_rfl, Real.pi_pos.le⟩
          rw [Real.cos_two_pi_sub, hcos, Real.cos_zero]
        linarith
  · rintro (h | h | h | h | h | h | h)
    · refine ⟨1, ?_⟩
      have hc := (cos_four_mul_eq_one_half_iff h0 hpi).2 (Or.inl h)
      push_cast; linarith
    · refine ⟨1, ?_⟩
      have hc := (cos_four_mul_eq_one_half_iff h0 hpi).2 (Or.inr h)
      push_cast; linarith
    · refine ⟨-1, ?_⟩
      have hc := (cos_four_mul_eq_neg_one_half_iff h0 hpi).2 (Or.inl h)
      push_cast; linarith
    · refine ⟨-1, ?_⟩
      have hc := (cos_four_mul_eq_neg_one_half_iff h0 hpi).2 (Or.inr h)
      push_cast; linarith
    · refine ⟨0, ?_⟩
      have hc := (cos_four_mul_eq_zero_iff h0 hpi).2 (Or.inl h)
      push_cast; linarith
    · refine ⟨0, ?_⟩
      have hc := (cos_four_mul_eq_zero_iff h0 hpi).2 (Or.inr h)
      push_cast; linarith
    · refine ⟨-2, ?_⟩
      have hc := (cos_four_mul_eq_neg_one_iff h0 hpi).2 h
      push_cast; linarith

private lemma rot2_twelve_pow_eq_one_of_crystallographic {α : ℝ}
    (hα : α = Real.pi / 12 ∨ α = 5 * Real.pi / 12 ∨ α = Real.pi / 6 ∨ α = Real.pi / 3 ∨
      α = Real.pi / 8 ∨ α = 3 * Real.pi / 8 ∨ α = Real.pi / 4) :
    rot2 (4 * α) ^ 12 = 1 := by
  rw [rot2_pow]
  have heven : ∃ m : ℤ, ((12 : ℕ) : ℝ) * (4 * α) = (m : ℝ) * (2 * Real.pi) := by
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by push_cast; ring⟩
    · exact ⟨10, by push_cast; ring⟩
    · exact ⟨4, by push_cast; ring⟩
    · exact ⟨8, by push_cast; ring⟩
    · exact ⟨3, by push_cast; ring⟩
    · exact ⟨9, by push_cast; ring⟩
    · exact ⟨6, by push_cast; ring⟩
  obtain ⟨m, hm⟩ := heven
  have hm' : ((12 : ℕ) : ℝ) * (4 * α) = ((2 * m : ℤ) : ℝ) * Real.pi := by
    rw [hm, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [hm']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot2, Matrix.of_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, zero_ne_one, one_ne_zero]
  · rw [Real.cos_int_mul_pi, Even.neg_one_zpow ⟨m, two_mul m⟩]
  · rw [Real.sin_int_mul_pi, neg_zero]
  · rw [Real.sin_int_mul_pi]
  · rw [Real.cos_int_mul_pi, Even.neg_one_zpow ⟨m, two_mul m⟩]

private def intVecToReal (c : Fin 2 → ℤ) : Fin 2 → ℝ := fun i ↦ (c i : ℝ)

private def intVecToRat (c : Fin 2 → ℤ) : Fin 2 → ℚ := fun i ↦ (c i : ℚ)

private def ratVecToReal (d : Fin 2 → ℚ) : Fin 2 → ℝ := fun i ↦ (d i : ℝ)

private lemma mem_parallelogramLattice_iff_exists_intVec {a b α : ℝ} (v : Fin 2 → ℝ) :
    v ∈ parallelogramLattice a b α ↔
      ∃ c : Fin 2 → ℤ, v = parallelogramBasisMatrix a b α *ᵥ intVecToReal c := by
  have hmul (c : Fin 2 → ℤ) :
      parallelogramBasisMatrix a b α *ᵥ intVecToReal c =
        c 0 • parallelogramVecA a + c 1 • parallelogramVecB b α := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, parallelogramBasisMatrix, intVecToReal]
    ring
  constructor
  · intro hv
    rw [parallelogramLattice] at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro x (rfl | rfl)
      · exact ⟨![1, 0], by rw [hmul]; simp⟩
      · exact ⟨![0, 1], by rw [hmul]; simp⟩
    · exact ⟨0, by rw [hmul]; simp⟩
    · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
      refine ⟨cx + cy, ?_⟩
      rw [hmul, hmul, hmul]
      simp only [Pi.add_apply, add_smul]
      abel
    · rintro k x _ ⟨cx, rfl⟩
      refine ⟨k • cx, ?_⟩
      rw [hmul, hmul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]
  · rintro ⟨c, rfl⟩
    rw [hmul, parallelogramLattice]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ (c 0) (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ (c 1) (Submodule.subset_span (by simp)))

private def lucasRec (num : ℤ) (den : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => num * lucasRec num den (n + 1) - (den : ℤ) ^ 2 * lucasRec num den n

private lemma rat_trace_int_of_pow_eq_one {Q : Matrix (Fin 2) (Fin 2) ℚ} {q : ℕ} (hq : 0 < q)
    (hpow : Q ^ q = 1) (hdet : Q.det = 1) :
    ∃ k : ℤ, Matrix.trace Q = (k : ℚ) := by
  set t : ℚ := Matrix.trace Q
  have hd : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hch : Q ^ 2 = t • Q - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sq, t, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero]
    · linarith
    · ring
    · ring
    · linarith
  let num : ℤ := t.num
  let den : ℕ := t.den
  have hden_pos : 0 < den := t.den_pos
  have hcop : Nat.Coprime num.natAbs den := t.reduced
  have ht_eq : t = (num : ℚ) / (den : ℚ) := (Rat.num_div_den t).symm
  let p : ℕ → ℤ := lucasRec num den
  have hp_cop : ∀ n : ℕ, 1 ≤ n → Nat.Coprime (p n).natAbs den := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | hgt
      · simp [p, lucasRec]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
        · simpa [p, lucasRec] using hcop
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
          have hp_eq : p (m + 2) = num * p (m + 1) - (den : ℤ) ^ 2 * p m := rfl
          have h1 : Nat.Coprime (p (m + 1)).natAbs den := ih (m + 1) (by omega) (by omega)
          have hprod : Nat.Coprime (num * p (m + 1)).natAbs den := by
            rw [Int.natAbs_mul]
            exact hcop.mul_left h1
          have hmod : (p (m + 2) : ZMod den) = (num * p (m + 1) : ZMod den) := by
            rw [hp_eq]
            push_cast
            simp
          have hisUnit_natAbs :
              ∀ x : ℤ, IsUnit ((x.natAbs : ℕ) : ZMod den) ↔ IsUnit (x : ZMod den) := by
            intro x
            rcases Int.natAbs_eq x with hx | hx
            · have h1' : (x : ZMod den) = ((x.natAbs : ℕ) : ZMod den) := by
                conv_lhs => rw [hx]
                simp
              rw [h1']
            · have h1' : (x : ZMod den) = -((x.natAbs : ℕ) : ZMod den) := by
                conv_lhs => rw [hx]
                simp
              rw [h1', IsUnit.neg_iff]
          rw [← ZMod.isUnit_iff_coprime, hisUnit_natAbs] at hprod ⊢
          rw [hmod, ← Int.cast_mul]
          exact hprod
  let a : ℕ → ℚ
    | 0 => 0
    | n + 1 => (p (n + 1) : ℚ) / ((den : ℚ) ^ n)
  let b : ℕ → ℚ
    | 0 => -1
    | n + 1 => a n
  have hQpow : ∀ n : ℕ, Q ^ n = a n • Q - b n • 1 := by
    intro n
    induction n with
    | zero => simp [a, b]
    | succ n ih =>
      rw [pow_succ', ih, mul_sub, mul_smul_comm, mul_smul_comm, ← sq, hch, mul_one]
      have ha_rec : a (n + 1) = t * a n - b n := by
        cases n with
        | zero => simp [a, b, p, lucasRec]
        | succ m =>
          have hden0 : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hden_pos.ne'
          cases m with
          | zero => simp [a, b, p, lucasRec, ht_eq]
          | succ k =>
            change ((num * p (k + 2) - (den : ℤ) ^ 2 * p (k + 1) : ℤ) : ℚ) /
                ((den : ℚ) ^ (k + 2)) =
              t * ((p (k + 2) : ℚ) / ((den : ℚ) ^ (k + 1))) -
                ((p (k + 1) : ℚ) / ((den : ℚ) ^ k))
            rw [ht_eq]
            push_cast
            field_simp [hden0]
            ring
      have hb_rec : b (n + 1) = a n := rfl
      rw [ha_rec, hb_rec, smul_sub, sub_smul, mul_smul, smul_comm t (a n)]
      abel
  have hq_eq := hQpow q
  rw [hpow] at hq_eq
  by_cases haq : a q = 0
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    dsimp only [a] at haq
    have hden0 : ((den : ℚ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 hden_pos.ne')
    have hp0 : (p (m + 1) : ℚ) = 0 := (div_eq_zero_iff.1 haq).resolve_right hden0
    have hp0' : p (m + 1) = 0 := Int.cast_eq_zero.1 hp0
    have hcop_q := hp_cop (m + 1) (by omega)
    rw [hp0', Int.natAbs_zero, Nat.coprime_zero_left] at hcop_q
    refine ⟨num, ?_⟩
    rw [ht_eq, hcop_q]
    simp
  · have hQ_scalar : Q = ((1 + b q) / a q) • 1 := by
      have h1 : a q • Q = (1 + b q) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
        rw [add_smul, one_smul]
        calc a q • Q = (a q • Q - b q • 1) + b q • 1 := by abel
          _ = 1 + b q • 1 := by rw [← hq_eq]
      calc Q = ((a q)⁻¹ * a q) • Q := by rw [inv_mul_cancel₀ haq, one_smul]
        _ = (a q)⁻¹ • (a q • Q) := by rw [smul_smul]
        _ = (a q)⁻¹ • ((1 + b q) • 1) := by rw [h1]
        _ = ((1 + b q) / a q) • 1 := by rw [smul_smul, div_eq_inv_mul]
    set c : ℚ := (1 + b q) / a q
    have hc2 : c ^ 2 = 1 := by
      have hd' := congrArg Matrix.det hQ_scalar
      rw [hdet, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd'
      exact hd'.symm
    have hcases : c = 1 ∨ c = -1 := sq_eq_one_iff.1 hc2
    rcases hcases with hc | hc
    · refine ⟨2, ?_⟩
      change Matrix.trace Q = 2
      rw [hQ_scalar, hc, one_smul]
      simp [Matrix.trace, Matrix.diag]
    · refine ⟨-2, ?_⟩
      change Matrix.trace Q = -2
      rw [hQ_scalar, hc]
      simp [Matrix.trace, Matrix.diag]

/-- **Proposition 1 (`\label{Prop_angles_for_cover}`, Marty–P.-R., `Paris-Romaskevich.tex`,
lines 82–89)**: for a parallelogram tiling with side lengths `a, b > 0` and acute angle
`α ∈ (0, π / 2)`, the universal cover is foldable (Conditions C1 and C2: finite linear holonomy
`IsFiniteLinearHolonomy α` and discrete rank-`2` folding translation lattice
`IsRankTwoFoldingLattice a b α`) **if and only if**:
1. `α ∈ {π / 12, 5 π / 12, π / 6, π / 3, π / 8, 3 π / 8, π / 4}`, and
2. `rot2 (4 * α)` preserves the rational lattice `ℚ a ⊕ ℚ b`
   (`PreservesRationalParallelogramLattice a b α`). -/
theorem prop_angles_for_cover_iff {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : 0 < α) (hpi : α < Real.pi / 2) :
    (IsFiniteLinearHolonomy α ∧ IsRankTwoFoldingLattice a b α) ↔
      (α = Real.pi / 12 ∨ α = 5 * Real.pi / 12 ∨ α = Real.pi / 6 ∨ α = Real.pi / 3 ∨
        α = Real.pi / 8 ∨ α = 3 * Real.pi / 8 ∨ α = Real.pi / 4) ∧
      PreservesRationalParallelogramLattice a b α := by
  have hP_unit : IsUnit (parallelogramBasisMatrix a b α).det :=
    isUnit_parallelogramBasisMatrix_det ha hb h0 (by linarith [Real.pi_pos])
  set P := parallelogramBasisMatrix a b α
  constructor
  · rintro ⟨⟨q, hq_pos, hq_pow⟩, ⟨D₁, D₂, hD₁, hD₂, hsub₁, hsub₂⟩⟩
    have hrot_mem : ∀ v ∈ parallelogramLattice a b α,
        ((D₂ * D₁ : ℕ) : ℤ) • (rot2 (4 * α) *ᵥ v) ∈ parallelogramLattice a b α := by
      intro v hv
      have h1 : (D₁ : ℤ) • v ∈ foldingTranslations a b α := hsub₁ v hv
      have hrot_shift : rot2 (4 * α) *ᵥ ((D₁ : ℤ) • v) ∈ foldingTranslations a b α := by
        rw [foldingTranslations] at h1 ⊢
        refine Submodule.span_induction ?_ ?_ ?_ ?_ h1
        · rintro w ⟨j, u, hu, rfl⟩
          refine Submodule.subset_span ⟨j + 1, u, hu, ?_⟩
          rw [pow_succ', Matrix.mulVec_mulVec]
        · simp
        · rintro x y _ _ hx hy
          rw [Matrix.mulVec_add]
          exact Submodule.add_mem _ hx hy
        · rintro k x _ hx
          have hsm : rot2 (4 * α) *ᵥ (k • x) = k • (rot2 (4 * α) *ᵥ x) := by
            ext i
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]
            ring
          rw [hsm]
          exact Submodule.smul_mem _ k hx
      have h2 := hsub₂ _ hrot_shift
      have hsm2 : (D₂ : ℤ) • (rot2 (4 * α) *ᵥ ((D₁ : ℤ) • v)) =
          ((D₂ * D₁ : ℕ) : ℤ) • (rot2 (4 * α) *ᵥ v) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]
        ring
      rwa [hsm2] at h2
    have hA : parallelogramVecA a ∈ parallelogramLattice a b α :=
      Submodule.subset_span (by simp)
    have hB : parallelogramVecB b α ∈ parallelogramLattice a b α :=
      Submodule.subset_span (by simp)
    obtain ⟨cA, hcA⟩ := (mem_parallelogramLattice_iff_exists_intVec _).1 (hrot_mem _ hA)
    obtain ⟨cB, hcB⟩ := (mem_parallelogramLattice_iff_exists_intVec _).1 (hrot_mem _ hB)
    let D : ℤ := ((D₂ * D₁ : ℕ) : ℤ)
    have hD_ne : (D : ℝ) ≠ 0 := by
      dsimp only [D]
      exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero hD₂.ne' hD₁.ne')
    let Q : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ ((if j = 0 then cA i else cB i : ℤ) : ℚ) / (D : ℚ)
    let QR : Matrix (Fin 2) (Fin 2) ℝ := Q.map Rat.cast
    have hconj : rot2 (4 * α) * P = P * QR := by
      ext i j
      fin_cases j
      · change (rot2 (4 * α) * P) i 0 = (P * QR) i 0
        have h0' := congrFun hcA i
        simp only [Pi.smul_apply, zsmul_eq_mul] at h0'
        have hcolA : (rot2 (4 * α) * P) i 0 = (rot2 (4 * α) *ᵥ parallelogramVecA a) i := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, parallelogramBasisMatrix]
        have hcolR : (P * QR) i 0 = (P *ᵥ intVecToReal cA) i / (D : ℝ) := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, QR, Q, intVecToReal,
            Fin.sum_univ_two, div_eq_mul_inv]
          ring
        rw [hcolA, hcolR, ← h0', mul_div_cancel_left₀ _ hD_ne]
      · change (rot2 (4 * α) * P) i 1 = (P * QR) i 1
        have h1' := congrFun hcB i
        simp only [Pi.smul_apply, zsmul_eq_mul] at h1'
        have hcolB : (rot2 (4 * α) * P) i 1 = (rot2 (4 * α) *ᵥ parallelogramVecB b α) i := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, parallelogramBasisMatrix]
        have hcolR : (P * QR) i 1 = (P *ᵥ intVecToReal cB) i / (D : ℝ) := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, QR, Q, intVecToReal,
            Fin.sum_univ_two, div_eq_mul_inv]
          ring
        rw [hcolB, hcolR, ← h1', mul_div_cancel_left₀ _ hD_ne]
    refine ⟨?_, Q, hconj⟩
    rw [← crystallographic_acute_angles_iff h0 hpi]
    have hP_inv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_unit
    have hQ_real : QR = P⁻¹ * rot2 (4 * α) * P := by
      calc QR = (P⁻¹ * P) * QR := by rw [hP_inv, one_mul]
        _ = P⁻¹ * (P * QR) := by rw [Matrix.mul_assoc]
        _ = P⁻¹ * (rot2 (4 * α) * P) := by rw [hconj]
        _ = P⁻¹ * rot2 (4 * α) * P := by rw [Matrix.mul_assoc]
    have hQ_pow_real : (Q ^ q).map (Rat.cast : ℚ → ℝ) = 1 := by
      have hmap_pow : ∀ m : ℕ, (Q ^ m).map (Rat.cast : ℚ → ℝ) = QR ^ m := by
        intro m
        induction m with
        | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
        | succ m ih =>
          rw [pow_succ', pow_succ', ← ih]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [QR, Matrix.mul_apply, Fin.sum_univ_two]
      have hconj_pow : ∀ m : ℕ, (P⁻¹ * rot2 (4 * α) * P) ^ m = P⁻¹ * rot2 (4 * α) ^ m * P := by
        intro m
        induction m with
        | zero => simp [hP_inv]
        | succ m ih =>
          rw [pow_succ', ih]
          calc (P⁻¹ * rot2 (4 * α) * P) * (P⁻¹ * rot2 (4 * α) ^ m * P)
            _ = P⁻¹ * rot2 (4 * α) * (P * P⁻¹) * rot2 (4 * α) ^ m * P := by
                simp only [Matrix.mul_assoc]
            _ = P⁻¹ * rot2 (4 * α) * 1 * rot2 (4 * α) ^ m * P := by
                rw [Matrix.mul_nonsing_inv P hP_unit]
            _ = P⁻¹ * (rot2 (4 * α) * rot2 (4 * α) ^ m) * P := by
                simp only [mul_one, Matrix.mul_assoc]
            _ = P⁻¹ * rot2 (4 * α) ^ (m + 1) * P := by rw [← pow_succ']
      rw [hmap_pow, hQ_real, hconj_pow, hq_pow, mul_one, hP_inv]
    have hQ_pow : Q ^ q = 1 :=
      Matrix.map_injective Rat.cast_injective
        (hQ_pow_real.trans (Matrix.map_one (Rat.cast : ℚ → ℝ) Rat.cast_zero Rat.cast_one).symm)
    have hQ_det : Q.det = 1 := by
      have hdet_real : ((Q.det : ℚ) : ℝ) = QR.det := by
        simp [QR, Matrix.det_fin_two]
      rw [hQ_real, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, rot2_det,
        Ring.inverse_eq_inv', mul_one, inv_mul_cancel₀ hP_unit.ne_zero] at hdet_real
      exact_mod_cast hdet_real
    obtain ⟨k, hk⟩ := rat_trace_int_of_pow_eq_one hq_pos hQ_pow hQ_det
    refine ⟨k, ?_⟩
    have htr_rot : Matrix.trace (rot2 (4 * α)) = 2 * Real.cos (4 * α) := by
      simp only [rot2, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    have htr_Q_real : Matrix.trace QR = ((Matrix.trace Q : ℚ) : ℝ) := by
      simp [QR, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    calc 2 * Real.cos (4 * α) = Matrix.trace (rot2 (4 * α)) := htr_rot.symm
      _ = Matrix.trace (P * P⁻¹ * rot2 (4 * α)) := by
          rw [Matrix.mul_nonsing_inv P hP_unit, one_mul]
      _ = Matrix.trace (P⁻¹ * rot2 (4 * α) * P) := by
          rw [← Matrix.trace_mul_cycle]
      _ = Matrix.trace QR := by rw [← hQ_real]
      _ = ((Matrix.trace Q : ℚ) : ℝ) := htr_Q_real
      _ = ((k : ℤ) : ℝ) := by rw [hk, Rat.cast_intCast]
  · rintro ⟨hα, ⟨Q, hconj⟩⟩
    have h12 : rot2 (4 * α) ^ 12 = 1 := rot2_twelve_pow_eq_one_of_crystallographic hα
    refine ⟨⟨12, by omega, h12⟩, ?_⟩
    have hP_inv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_unit
    have hQ_real : Q.map (Rat.cast : ℚ → ℝ) = P⁻¹ * rot2 (4 * α) * P := by
      calc Q.map (Rat.cast : ℚ → ℝ) = (P⁻¹ * P) * Q.map Rat.cast := by rw [hP_inv, one_mul]
        _ = P⁻¹ * (P * Q.map Rat.cast) := by rw [Matrix.mul_assoc]
        _ = P⁻¹ * (rot2 (4 * α) * P) := by rw [hconj]
        _ = P⁻¹ * rot2 (4 * α) * P := by rw [Matrix.mul_assoc]
    have h1Q_real : (1 - rot2 (4 * α)) * P = P * (1 - Q).map Rat.cast := by
      have hsub : ((1 : Matrix (Fin 2) (Fin 2) ℚ) - Q).map (Rat.cast : ℚ → ℝ) =
          1 - Q.map Rat.cast := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hsub, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hconj]
    have h1Q_unit : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℚ) - Q).det := by
      have hdet_real : (((1 - Q).det : ℚ) : ℝ) = ((1 - rot2 (4 * α)).det) := by
        have hmap1Q : ((1 : Matrix (Fin 2) (Fin 2) ℚ) - Q).map (Rat.cast : ℚ → ℝ) =
            P⁻¹ * (1 - rot2 (4 * α)) * P := by
          calc ((1 : Matrix (Fin 2) (Fin 2) ℚ) - Q).map (Rat.cast : ℚ → ℝ)
            _ = (P⁻¹ * P) * ((1 - Q).map Rat.cast) := by rw [hP_inv, one_mul]
            _ = P⁻¹ * (P * (1 - Q).map Rat.cast) := by rw [Matrix.mul_assoc]
            _ = P⁻¹ * ((1 - rot2 (4 * α)) * P) := by rw [← h1Q_real]
            _ = P⁻¹ * (1 - rot2 (4 * α)) * P := by rw [Matrix.mul_assoc]
        have hd1 : (((1 - Q).det : ℚ) : ℝ) = ((1 - Q).map (Rat.cast : ℚ → ℝ)).det := by
          simp [Matrix.det_fin_two]
        rw [hd1, hmap1Q, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
        have hcomm : (Ring.inverse P.det) * (1 - rot2 (4 * α)).det * P.det =
            (1 - rot2 (4 * α)).det := by
          rw [Ring.inverse_eq_inv']
          field_simp [hP_unit.ne_zero]
        exact hcomm
      have hne0 : (1 - Q).det ≠ 0 := by
        intro h0'
        rw [h0', Rat.cast_zero] at hdet_real
        exact (isUnit_one_sub_rot2_det h0 hpi).ne_zero hdet_real.symm
      exact IsUnit.mk0 _ hne0
    let Qinv : Matrix (Fin 2) (Fin 2) ℚ := (1 - Q)⁻¹
    let D₁ : ℕ := (Qinv 0 0).den * (Qinv 0 1).den * (Qinv 1 0).den * (Qinv 1 1).den
    have hD₁ : 0 < D₁ := by
      dsimp only [D₁]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Qinv 0 0).den_pos (Qinv 0 1).den_pos)
        (Qinv 1 0).den_pos) (Qinv 1 1).den_pos
    let M : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun r ↦ Q ^ r * (1 - Q)
    let rowDen : ℕ → ℕ := fun r ↦
      (M r 0 0).den * (M r 0 1).den * (M r 1 0).den * (M r 1 1).den
    let D₂ : ℕ := ∏ r ∈ Finset.range 12, rowDen r
    have hD₂ : 0 < D₂ := by
      refine Finset.prod_pos fun r _ ↦ ?_
      dsimp only [rowDen]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (M r 0 0).den_pos (M r 0 1).den_pos)
        (M r 1 0).den_pos) (M r 1 1).den_pos
    refine ⟨D₁, D₂, hD₁, hD₂, ?_, ?_⟩
    · intro v hv
      obtain ⟨c, rfl⟩ := (mem_parallelogramLattice_iff_exists_intVec _).1 hv
      let dQ : Fin 2 → ℚ := ((D₁ : ℚ) • Qinv) *ᵥ intVecToRat c
      have hdQ_int : ∀ i : Fin 2, ∃ z : ℤ, dQ i = (z : ℚ) := by
        intro i
        fin_cases i
        · refine ⟨(Qinv 0 0).num * ((Qinv 0 1).den * (Qinv 1 0).den * (Qinv 1 1).den : ℕ) * c 0 +
              (Qinv 0 1).num * ((Qinv 0 0).den * (Qinv 1 0).den * (Qinv 1 1).den : ℕ) * c 1, ?_⟩
          dsimp only [dQ, D₁, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
            intVecToRat]
          have hd00 : ((Qinv 0 0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Qinv 0 0).den_pos.ne'
          have hd01 : ((Qinv 0 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Qinv 0 1).den_pos.ne'
          have hmul00 : ((Qinv 0 0).den : ℚ) * Qinv 0 0 = (Qinv 0 0).num := by
            conv_lhs => rhs; rw [← Rat.num_div_den (Qinv 0 0)]
            exact mul_div_cancel₀ _ hd00
          have hmul01 : ((Qinv 0 1).den : ℚ) * Qinv 0 1 = (Qinv 0 1).num := by
            conv_lhs => rhs; rw [← Rat.num_div_den (Qinv 0 1)]
            exact mul_div_cancel₀ _ hd01
          rw [Fin.sum_univ_two]
          push_cast
          linear_combination
            ((Qinv 0 1).den * (Qinv 1 0).den * (Qinv 1 1).den * c 0 : ℚ) * hmul00 +
            ((Qinv 0 0).den * (Qinv 1 0).den * (Qinv 1 1).den * c 1 : ℚ) * hmul01
        · refine ⟨(Qinv 1 0).num * ((Qinv 0 0).den * (Qinv 0 1).den * (Qinv 1 1).den : ℕ) * c 0 +
              (Qinv 1 1).num * ((Qinv 0 0).den * (Qinv 0 1).den * (Qinv 1 0).den : ℕ) * c 1, ?_⟩
          dsimp only [dQ, D₁, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
            intVecToRat]
          have hd10 : ((Qinv 1 0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Qinv 1 0).den_pos.ne'
          have hd11 : ((Qinv 1 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Qinv 1 1).den_pos.ne'
          have hmul10 : ((Qinv 1 0).den : ℚ) * Qinv 1 0 = (Qinv 1 0).num := by
            conv_lhs => rhs; rw [← Rat.num_div_den (Qinv 1 0)]
            exact mul_div_cancel₀ _ hd10
          have hmul11 : ((Qinv 1 1).den : ℚ) * Qinv 1 1 = (Qinv 1 1).num := by
            conv_lhs => rhs; rw [← Rat.num_div_den (Qinv 1 1)]
            exact mul_div_cancel₀ _ hd11
          rw [Fin.sum_univ_two]
          push_cast
          linear_combination
            ((Qinv 0 0).den * (Qinv 0 1).den * (Qinv 1 1).den * c 0 : ℚ) * hmul10 +
            ((Qinv 0 0).den * (Qinv 0 1).den * (Qinv 1 0).den * c 1 : ℚ) * hmul11
      choose c' hc' using hdQ_int
      let w : Fin 2 → ℝ := P *ᵥ intVecToReal c'
      have hw_mem : w ∈ parallelogramLattice a b α :=
        (mem_parallelogramLattice_iff_exists_intVec _).2 ⟨c', rfl⟩
      have hgen : (1 - rot2 (4 * α)) *ᵥ w ∈ foldingTranslations a b α := by
        refine Submodule.subset_span ⟨0, w, hw_mem, ?_⟩
        simp
      have heq : (D₁ : ℤ) • (P *ᵥ intVecToReal c) = (1 - rot2 (4 * α)) *ᵥ w := by
        have h1Q_mul : (1 - Q) *ᵥ dQ = (D₁ : ℚ) • intVecToRat c := by
          dsimp only [dQ, Qinv]
          rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
          congr 1
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 - Q) h1Q_unit, Matrix.one_mulVec]
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, h1Q_real, ← Matrix.mulVec_mulVec]
        have hc'_map : intVecToReal c' = ratVecToReal dQ := by
          ext i; simp [intVecToReal, ratVecToReal, hc']
        rw [hc'_map]
        have hmap_mulVec : ((1 - Q).map (Rat.cast : ℚ → ℝ)) *ᵥ ratVecToReal dQ =
            ratVecToReal ((1 - Q) *ᵥ dQ) := by
          ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ratVecToReal]
        rw [hmap_mulVec, h1Q_mul]
        ext i
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsmul_eq_mul, intVecToReal,
          intVecToRat, ratVecToReal]
        ring
      rw [heq]
      exact hgen
    · intro w hw
      rw [foldingTranslations] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro u ⟨j, v, hv, rfl⟩
        obtain ⟨c, rfl⟩ := (mem_parallelogramLattice_iff_exists_intVec _).1 hv
        let r : ℕ := j % 12
        have hr_lt : r < 12 := Nat.mod_lt j (by omega)
        have hpow_r : rot2 (4 * α) ^ j = rot2 (4 * α) ^ r := by
          have hj : j = 12 * (j / 12) + r := (Nat.div_add_mod j 12).symm
          conv_lhs => rw [hj, pow_add, pow_mul, h12, one_pow, one_mul]
        have hM_real : rot2 (4 * α) ^ r * (1 - rot2 (4 * α)) * P = P * (M r).map Rat.cast := by
          have hmap_pow : ∀ m : ℕ, (Q ^ m).map (Rat.cast : ℚ → ℝ) = (Q.map Rat.cast) ^ m := by
            intro m
            induction m with
            | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
            | succ m ih =>
              rw [pow_succ', pow_succ', ← ih]
              ext i j
              fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          have hconj_pow : ∀ m : ℕ, rot2 (4 * α) ^ m * P = P * (Q.map Rat.cast) ^ m := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hconj,
                Matrix.mul_assoc]
          have hM_mul : (M r).map (Rat.cast : ℚ → ℝ) =
              (Q ^ r).map Rat.cast * (1 - Q).map Rat.cast := by
            dsimp only [M]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
          rw [hM_mul, hmap_pow, ← Matrix.mul_assoc P, ← hconj_pow,
            Matrix.mul_assoc (rot2 (4 * α) ^ r), h1Q_real, Matrix.mul_assoc]
        let mQ : Fin 2 → ℚ := ((D₂ : ℚ) • M r) *ᵥ intVecToRat c
        have hmQ_int : ∀ i : Fin 2, ∃ z : ℤ, mQ i = (z : ℚ) := by
          intro i
          have hdiv : rowDen r ∣ D₂ :=
            Finset.dvd_prod_of_mem rowDen (Finset.mem_range.2 hr_lt)
          obtain ⟨K, hK⟩ := hdiv
          have hd_entry (j' : Fin 2) : ∃ z : ℤ, (D₂ : ℚ) * M r i j' = (z : ℚ) := by
            have hden_div : (M r i j').den ∣ rowDen r := by
              fin_cases i <;> fin_cases j' <;> dsimp only [rowDen]
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
              · exact dvd_mul_left _ _
            obtain ⟨L, hL⟩ := dvd_trans hden_div ⟨K, hK⟩
            refine ⟨(M r i j').num * (L : ℤ), ?_⟩
            have hden0 : ((M r i j').den : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.2 (M r i j').den_pos.ne'
            have hmul : ((M r i j').den : ℚ) * M r i j' = (M r i j').num := by
              conv_lhs => rhs; rw [← Rat.num_div_den (M r i j')]
              exact mul_div_cancel₀ _ hden0
            have hL' : (D₂ : ℚ) = (L : ℚ) * ((M r i j').den : ℚ) := by
              have hcast : (D₂ : ℚ) = (((M r i j').den * L : ℕ) : ℚ) := congrArg Nat.cast hL
              rw [hcast, Nat.cast_mul, mul_comm]
            calc (D₂ : ℚ) * M r i j' = (L : ℚ) * (((M r i j').den : ℚ) * M r i j') := by
                  rw [hL', mul_assoc]
              _ = (((M r i j').num * (L : ℤ) : ℤ) : ℚ) := by
                  rw [hmul, Int.cast_mul, Int.cast_natCast]
                  ring
          obtain ⟨z0, hz0⟩ := hd_entry 0
          obtain ⟨z1, hz1⟩ := hd_entry 1
          refine ⟨z0 * c 0 + z1 * c 1, ?_⟩
          dsimp only [mQ, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, intVecToRat]
          rw [Fin.sum_univ_two, hz0, hz1]
          push_cast
          ring
        choose c' hc' using hmQ_int
        have heq : (D₂ : ℤ) • (rot2 (4 * α) ^ j *ᵥ
            ((1 - rot2 (4 * α)) *ᵥ (P *ᵥ intVecToReal c))) =
            P *ᵥ intVecToReal c' := by
          rw [hpow_r, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM_real,
            ← Matrix.mulVec_mulVec]
          have hc'_map : intVecToReal c' = ratVecToReal mQ := by
            ext i; simp [intVecToReal, ratVecToReal, hc']
          rw [hc'_map]
          ext i
          simp [mQ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsmul_eq_mul,
            intVecToReal, intVecToRat, ratVecToReal]
          ring
        rw [heq]
        exact (mem_parallelogramLattice_iff_exists_intVec _).2 ⟨c', rfl⟩
      · simp
      · rintro x y _ _ hx hy
        rw [smul_add]
        exact Submodule.add_mem _ hx hy
      · rintro k x _ hx
        rw [smul_comm]
        exact Submodule.smul_mem _ k hx

end Papers.arxiv_2602_12896
