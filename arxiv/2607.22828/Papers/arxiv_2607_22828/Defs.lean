module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyula Károlyi, József Solymosi, "A
   Salem-Spencer-Type Construction for Large Subsets of Integer Grids with No Isosceles Right
   Triangles", arXiv:2607.22828, https://arxiv.org/abs/2607.22828v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import Mathlib.Tactic.LinearCombination

/-!
# Core Definitions and the Isosceles Right Triangle Equation (`arXiv:2607.22828v1`)

This module formalizes the foundational definitions and preliminaries from Gyula Károlyi and
József Solymosi's preprint *A Salem--Spencer-Type Construction for Large Subsets of Integer Grids
with No Isosceles Right Triangles* (`arXiv:2607.22828v1`) under standard Lean axioms:

1. **Planar integer grids and Euclidean isosceles right triangles**: the grid
   $\{0, 1, \dots, n - 1\}^2 \subseteq \mathbb{Z}^2$ (`gridSquare`), the Euclidean plane embedding
   `planePoint` into `EuclideanSpace ℝ (Fin 2)`, nondegenerate isosceles right triangles
   (`IsRightIsoscelesAt`, `IsNondegenIRT`), IRT-free subsets (`IsIRTFree`), and the extremal
   function $F(n)$ (`maxIRTFreeCard`).
2. **Gaussian-integer characterization**: the canonical lattice identification `gridEquivGaussian`
   between $\mathbb{Z}^2$ and `GaussianInt`, and the algebraic characterization of clockwise and
   general isosceles right triangles via $a + i c = (1 + i) b$ (`isClockwiseIRT_iff_eq`,
   `isRightIsoscelesAt_planePoint_iff`, `eq_of_irt_eq_of_coincide`,
   `isIRTFree_image_toGridPoint_iff`).
3. **Carry-free alphabets and peeling orders**: nontrivial Gaussian bases (`IsNontrivialGaussian`),
   partial residue systems (`IsPartialResidueSystem`), IRT-carry-free alphabets (`IsIRTCarryFree`),
   and IRT-peeling orders (`IsIRTPeelingOrder`).

## Main declarations

* `gaussianI`, `ofGridPoint`, `toGridPoint`, `gridEquivGaussian`, `planePoint`, `gridSquare`.
* `IsRightIsoscelesAt`, `IsNondegenIRT`, `IsClockwiseIRT`, `isClockwiseIRT_iff_eq`,
  `isRightIsoscelesAt_planePoint_iff`, `eq_of_irt_eq_of_coincide`.
* `IsIRTFree`, `IsGaussianIRTFree`, `isIRTFree_image_toGridPoint_iff`, `maxIRTFreeCard`,
  `card_le_maxIRTFreeCard_of_gaussian_box`.
* `IsNontrivialGaussian`, `isNontrivialGaussian_iff_one_lt_norm`,
  `isNontrivialGaussian_iff_one_lt_complex_norm`, `IsPartialResidueSystem`, `IsIRTCarryFree`,
  `peelingSuffix`, `IsIRTPeelingOrder`.

## Source correspondence

* `main.tex`:
  * Introduction (Section 1): `gridSquare`, `IsNondegenIRT`, `IsIRTFree`, `maxIRTFreeCard`.
  * Observation `\label{lem:irt-equation}` and Equation `\eqref{eq:irt}`:
    `IsClockwiseIRT`, `isClockwiseIRT_iff_eq`, `isRightIsoscelesAt_planePoint_iff`,
    `eq_of_irt_eq_of_coincide`, `isIRTFree_image_toGridPoint_iff`.
  * Definition `\label{def:carry-free}` and Equation `\eqref{eq:carry}`:
    `IsNontrivialGaussian`, `IsPartialResidueSystem`, `IsIRTCarryFree`.
  * Definition `\label{def:peeling}` and Equation `\eqref{eq:peeling}`:
    `peelingSuffix`, `IsIRTPeelingOrder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_22828

open Complex Finset

/-! ### Gaussian integer unit `i` and grid identifications -/

section GridAndGaussian

/-- The imaginary unit `i = ⟨0, 1⟩` in `GaussianInt`. -/
def gaussianI : GaussianInt := ⟨0, 1⟩

/-- Definitional unfolding of `gaussianI`. -/
theorem gaussianI_def : gaussianI = ⟨0, 1⟩ := by rfl

/-- Real part of `gaussianI`. -/
@[simp, grind =]
theorem gaussianI_re : gaussianI.re = 0 := by rfl

/-- Imaginary part of `gaussianI`. -/
@[simp, grind =]
theorem gaussianI_im : gaussianI.im = 1 := by rfl

/-- Squaring `gaussianI` yields `-1`. -/
@[simp, grind =]
theorem gaussianI_sq : gaussianI * gaussianI = -1 := by
  ext <;> simp [gaussianI_def]

/-- Coercion of `gaussianI` to `ℂ` equals `Complex.I`. -/
@[simp, grind =]
theorem toComplex_gaussianI : (gaussianI : ℂ) = Complex.I := by
  simp [gaussianI_def, GaussianInt.toComplex_def]

/-- `1 + gaussianI` is nonzero in `GaussianInt`. -/
theorem one_add_gaussianI_ne_zero : (1 + gaussianI : GaussianInt) ≠ 0 := by
  intro h
  have hre : (1 + gaussianI : GaussianInt).re = 0 := by rw [h]; rfl
  simp [gaussianI_def] at hre

/-- Embedding of an integer grid point `(x, y) ∈ ℤ × ℤ` as `x + i y ∈ GaussianInt`. -/
def ofGridPoint (p : ℤ × ℤ) : GaussianInt := ⟨p.1, p.2⟩

/-- Definitional unfolding of `ofGridPoint`. -/
theorem ofGridPoint_def (p : ℤ × ℤ) : ofGridPoint p = ⟨p.1, p.2⟩ := by rfl

/-- Real part of `ofGridPoint p`. -/
@[simp, grind =]
theorem ofGridPoint_re (p : ℤ × ℤ) : (ofGridPoint p).re = p.1 := by rfl

/-- Imaginary part of `ofGridPoint p`. -/
@[simp, grind =]
theorem ofGridPoint_im (p : ℤ × ℤ) : (ofGridPoint p).im = p.2 := by rfl

/-- `ofGridPoint` is injective. -/
theorem ofGridPoint_injective : Function.Injective ofGridPoint := by
  intro p q hpq
  ext
  · exact congrArg Zsqrtd.re hpq
  · exact congrArg Zsqrtd.im hpq

/-- Projection of a Gaussian integer `z ∈ GaussianInt` to `(z.re, z.im) ∈ ℤ × ℤ`. -/
def toGridPoint (z : GaussianInt) : ℤ × ℤ := (z.re, z.im)

/-- Definitional unfolding of `toGridPoint`. -/
theorem toGridPoint_def (z : GaussianInt) : toGridPoint z = (z.re, z.im) := by rfl

/-- First coordinate of `toGridPoint z`. -/
@[simp, grind =]
theorem toGridPoint_fst (z : GaussianInt) : (toGridPoint z).1 = z.re := by rfl

/-- Second coordinate of `toGridPoint z`. -/
@[simp, grind =]
theorem toGridPoint_snd (z : GaussianInt) : (toGridPoint z).2 = z.im := by rfl

/-- `toGridPoint` is injective. -/
theorem toGridPoint_injective : Function.Injective toGridPoint := by
  intro z w hzw
  ext
  · exact congrArg Prod.fst hzw
  · exact congrArg Prod.snd hzw

/-- `toGridPoint (ofGridPoint p) = p`. -/
@[simp, grind =]
theorem toGridPoint_ofGridPoint (p : ℤ × ℤ) : toGridPoint (ofGridPoint p) = p := by rfl

/-- `ofGridPoint (toGridPoint z) = z`. -/
@[simp, grind =]
theorem ofGridPoint_toGridPoint (z : GaussianInt) : ofGridPoint (toGridPoint z) = z := by
  ext <;> simp [ofGridPoint_def, toGridPoint_def]

/-- `toGridPoint` is additive. -/
@[simp, grind =]
theorem toGridPoint_add (z w : GaussianInt) :
    toGridPoint (z + w) = ((toGridPoint z).1 + (toGridPoint w).1,
      (toGridPoint z).2 + (toGridPoint w).2) := by rfl

/-- Canonical equivalence `(ℤ × ℤ) ≃ GaussianInt`. -/
def gridEquivGaussian : (ℤ × ℤ) ≃ GaussianInt where
  toFun := ofGridPoint
  invFun := toGridPoint
  left_inv := toGridPoint_ofGridPoint
  right_inv := ofGridPoint_toGridPoint

/-- Evaluation of `gridEquivGaussian`. -/
@[simp, grind =]
theorem gridEquivGaussian_apply (p : ℤ × ℤ) : gridEquivGaussian p = ofGridPoint p := by rfl

/-- Inverse evaluation of `gridEquivGaussian`. -/
@[simp, grind =]
theorem gridEquivGaussian_symm_apply (z : GaussianInt) :
    gridEquivGaussian.symm z = toGridPoint z := by rfl

/-- Embedding of `ℤ × ℤ` into the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ), (p.2 : ℝ)]

/-- Definitional unfolding of `planePoint`. -/
theorem planePoint_def (p : ℤ × ℤ) : planePoint p = !₂[(p.1 : ℝ), (p.2 : ℝ)] := by rfl

/-- Zeroth coordinate of `planePoint p`. -/
@[simp, grind =]
theorem planePoint_apply_zero (p : ℤ × ℤ) : planePoint p 0 = (p.1 : ℝ) := by rfl

/-- First coordinate of `planePoint p`. -/
@[simp, grind =]
theorem planePoint_apply_one (p : ℤ × ℤ) : planePoint p 1 = (p.2 : ℝ) := by rfl

/-- `planePoint` is injective. -/
theorem planePoint_injective : Function.Injective planePoint := by
  intro p q hpq
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := by simpa using congrArg (fun v ↦ v 0) hpq
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := by simpa using congrArg (fun v ↦ v 1) hpq
  ext
  · exact Int.cast_injective h0
  · exact Int.cast_injective h1

/-- Squared Euclidean distance between `planePoint p` and `planePoint q`. -/
theorem dist_sq_planePoint (p q : ℤ × ℤ) :
    dist (planePoint p) (planePoint q) ^ 2 =
      ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Euclidean inner product of `planePoint p - planePoint q` and `planePoint r - planePoint q`. -/
theorem inner_planePoint_sub (p q r : ℤ × ℤ) :
    inner ℝ (planePoint p - planePoint q) (planePoint r - planePoint q) =
      ((p.1 : ℝ) - q.1) * ((r.1 : ℝ) - q.1) + ((p.2 : ℝ) - q.2) * ((r.2 : ℝ) - q.2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply]
  ring

/-- The finite integer square grid `{0, 1, ..., n - 1}^2 ⊆ ℤ × ℤ`. -/
def gridSquare (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n

/-- Definitional unfolding of `gridSquare`. -/
theorem gridSquare_def (n : ℕ) :
    gridSquare n = Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n := by rfl

/-- Membership characterization for `gridSquare n`. -/
@[simp, grind =]
theorem mem_gridSquare {n : ℕ} {p : ℤ × ℤ} :
    p ∈ gridSquare n ↔ (0 ≤ p.1 ∧ p.1 < n) ∧ (0 ≤ p.2 ∧ p.2 < n) := by
  simp [gridSquare_def]

/-- Cardinality of `gridSquare n` is `n ^ 2`. -/
@[simp, grind =]
theorem card_gridSquare (n : ℕ) : (gridSquare n).card = n ^ 2 := by
  rw [gridSquare_def, Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast, sq]

/-- `gridSquare 0` is empty. -/
@[simp, grind =]
theorem gridSquare_zero : gridSquare 0 = ∅ := by
  simp [gridSquare_def]

end GridAndGaussian

/-! ### Geometric and Gaussian-integer isosceles right triangles -/

section IsoscelesRightTriangles

/-- Three points `a, b, c` in the Euclidean plane form a possibly degenerate isosceles right
triangle with right angle at `b` if `dist a b = dist c b` and `a - b` is orthogonal to `c - b`. -/
def IsRightIsoscelesAt (a b c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  dist a b = dist c b ∧ inner ℝ (a - b) (c - b) = 0

/-- Definitional unfolding of `IsRightIsoscelesAt`. -/
theorem isRightIsoscelesAt_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    IsRightIsoscelesAt a b c = (dist a b = dist c b ∧ inner ℝ (a - b) (c - b) = 0) := by rfl

/-- Unfolding equivalence for `IsRightIsoscelesAt`. -/
@[simp, grind =]
theorem isRightIsoscelesAt_iff {a b c : EuclideanSpace ℝ (Fin 2)} :
    IsRightIsoscelesAt a b c ↔ dist a b = dist c b ∧ inner ℝ (a - b) (c - b) = 0 := by rfl

/-- Swapping the two leg endpoints preserves `IsRightIsoscelesAt`. -/
theorem isRightIsoscelesAt_symm {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : IsRightIsoscelesAt a b c) : IsRightIsoscelesAt c b a := by
  rw [isRightIsoscelesAt_iff] at h ⊢
  exact ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩

/-- Translation invariance of `IsRightIsoscelesAt`. -/
theorem isRightIsoscelesAt_add {a b c v : EuclideanSpace ℝ (Fin 2)} :
    IsRightIsoscelesAt (a + v) (b + v) (c + v) ↔ IsRightIsoscelesAt a b c := by
  simp [dist_eq_norm]

/-- Three points `a, b, c` in the Euclidean plane form a nondegenerate isosceles right triangle if
they are not all equal and form a right isosceles triangle at one of the three vertices. -/
def IsNondegenIRT (a b c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (a ≠ b ∨ b ≠ c ∨ a ≠ c) ∧
    (IsRightIsoscelesAt a b c ∨ IsRightIsoscelesAt b a c ∨ IsRightIsoscelesAt a c b)

/-- Definitional unfolding of `IsNondegenIRT`. -/
theorem isNondegenIRT_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    IsNondegenIRT a b c =
      ((a ≠ b ∨ b ≠ c ∨ a ≠ c) ∧
        (IsRightIsoscelesAt a b c ∨ IsRightIsoscelesAt b a c ∨ IsRightIsoscelesAt a c b)) := by
  rfl

/-- Unfolding equivalence for `IsNondegenIRT`. -/
@[simp, grind =]
theorem isNondegenIRT_iff {a b c : EuclideanSpace ℝ (Fin 2)} :
    IsNondegenIRT a b c ↔
      (a ≠ b ∨ b ≠ c ∨ a ≠ c) ∧
        (IsRightIsoscelesAt a b c ∨ IsRightIsoscelesAt b a c ∨ IsRightIsoscelesAt a c b) := by
  rfl

/-- Translation invariance of `IsNondegenIRT`. -/
theorem isNondegenIRT_add {a b c v : EuclideanSpace ℝ (Fin 2)} :
    IsNondegenIRT (a + v) (b + v) (c + v) ↔ IsNondegenIRT a b c := by
  simp [dist_eq_norm]

/-- Any nondegenerate isosceles right triangle has pairwise distinct vertices. -/
theorem pairwise_ne_of_isNondegenIRT {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : IsNondegenIRT a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  rcases h with ⟨hne, htri⟩
  have hsq : ∀ u v w : EuclideanSpace ℝ (Fin 2), IsRightIsoscelesAt u v w →
      (u ≠ v ∨ v ≠ w ∨ u ≠ w) → u ≠ v ∧ v ≠ w ∧ u ≠ w := by
    intro u v w huvw hdis
    rw [isRightIsoscelesAt_iff] at huvw
    have huv : u ≠ v := by
      intro heq
      have hdv : dist w v = 0 := by rw [← huvw.1, heq, dist_self]
      have hwv : w = v := dist_eq_zero.mp hdv
      rcases hdis with h1 | h1 | h1
      · exact h1 heq
      · exact h1 hwv.symm
      · exact h1 (heq.trans hwv.symm)
    have hwv : w ≠ v := by
      intro heq
      have hdu : dist u v = 0 := by rw [huvw.1, heq, dist_self]
      exact huv (dist_eq_zero.mp hdu)
    have huw : u ≠ w := by
      intro heq
      have h0 : inner ℝ (u - v) (u - v) = 0 := by
        nth_rw 2 [heq]
        exact huvw.2
      exact huv (sub_eq_zero.mp (inner_self_eq_zero.mp h0))
    exact ⟨huv, hwv.symm, huw⟩
  rcases htri with h1 | h1 | h1
  · exact hsq a b c h1 hne
  · have h' := hsq b a c h1 (by tauto)
    exact ⟨h'.1.symm, h'.2.2, h'.2.1⟩
  · have h' := hsq a c b h1 (by tauto)
    exact ⟨h'.2.2, h'.2.1.symm, h'.1⟩

/-- Clockwise rotation by `π / 2` around `b` carries `c` to `a`, i.e. `a - b = -i * (c - b)`. -/
def IsClockwiseIRT (a b c : GaussianInt) : Prop :=
  (a : ℂ) - (b : ℂ) = -Complex.I * ((c : ℂ) - (b : ℂ))

/-- Definitional unfolding of `IsClockwiseIRT`. -/
theorem isClockwiseIRT_def (a b c : GaussianInt) :
    IsClockwiseIRT a b c = ((a : ℂ) - (b : ℂ) = -Complex.I * ((c : ℂ) - (b : ℂ))) := by rfl

/-- Unfolding equivalence for `IsClockwiseIRT`. -/
@[simp, grind =]
theorem isClockwiseIRT_iff {a b c : GaussianInt} :
    IsClockwiseIRT a b c ↔ (a : ℂ) - (b : ℂ) = -Complex.I * ((c : ℂ) - (b : ℂ)) := by rfl

/-- Three Gaussian integers `a, b, c ∈ ℤ[i]` form a clockwise possibly degenerate isosceles right
triangle with right angle at `b` iff `a + i * c = (1 + i) * b`. -/
theorem isClockwiseIRT_iff_eq {a b c : GaussianInt} :
    IsClockwiseIRT a b c ↔ a + gaussianI * c = (1 + gaussianI) * b := by
  rw [isClockwiseIRT_iff, ← GaussianInt.toComplex_inj]
  simp only [GaussianInt.toComplex_add, GaussianInt.toComplex_mul,
    GaussianInt.toComplex_one, toComplex_gaussianI]
  constructor <;> intro h <;> linear_combination h

/-- The algebraic equation `a + i * c = (1 + i) * b` in `ℤ[i]` forces `a = b = c` whenever any two
of `a, b, c` coincide. -/
theorem eq_of_irt_eq_of_coincide {a b c : GaussianInt}
    (h : a + gaussianI * c = (1 + gaussianI) * b) (hco : a = b ∨ b = c ∨ a = c) :
    a = b ∧ b = c := by
  have hi_ne : gaussianI ≠ 0 := by
    intro h0
    have him : gaussianI.im = 0 := by rw [h0]; rfl
    simp at him
  rcases hco with rfl | rfl | rfl
  · refine ⟨rfl, ?_⟩
    have hc : gaussianI * c = gaussianI * a := by linear_combination h
    exact (mul_left_cancel₀ hi_ne hc).symm
  · refine ⟨?_, rfl⟩
    linear_combination h
  · have hab : (1 + gaussianI) * a = (1 + gaussianI) * b := by linear_combination h
    have heq := mul_left_cancel₀ one_add_gaussianI_ne_zero hab
    exact ⟨heq, heq.symm⟩

private lemma int_perp_eq_norm_sq {u1 u2 v1 v2 : ℤ}
    (hd : u1 ^ 2 + u2 ^ 2 = v1 ^ 2 + v2 ^ 2) (hi : u1 * v1 + u2 * v2 = 0) :
    (u1 = v2 ∧ u2 = -v1) ∨ (u1 = -v2 ∧ u2 = v1) := by
  have hprod : ((u1 - v2) ^ 2 + (u2 + v1) ^ 2) * ((u1 + v2) ^ 2 + (u2 - v1) ^ 2) = 0 := by
    calc
      ((u1 - v2) ^ 2 + (u2 + v1) ^ 2) * ((u1 + v2) ^ 2 + (u2 - v1) ^ 2)
        = (u1 ^ 2 + u2 ^ 2 - (v1 ^ 2 + v2 ^ 2)) ^ 2 + 4 * (u1 * v1 + u2 * v2) ^ 2 := by ring
      _ = 0 := by rw [hd, hi]; ring
  rcases mul_eq_zero.mp hprod with h1 | h2
  · left
    have hsq1 : (u1 - v2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u2 + v1)]
    have hsq2 : (u2 + v1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u1 - v2)]
    have ha : u1 - v2 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg _))
    have hb : u2 + v1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq2 (sq_nonneg _))
    exact ⟨by linarith, by linarith⟩
  · right
    have hsq1 : (u1 + v2) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u2 - v1)]
    have hsq2 : (u2 - v1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u1 + v2)]
    have ha : u1 + v2 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg _))
    have hb : u2 - v1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq2 (sq_nonneg _))
    exact ⟨by linarith, by linarith⟩

/-- Geometric characterization on the lattice: `planePoint (toGridPoint a)`, `planePoint
(toGridPoint b)`, `planePoint (toGridPoint c)` form a possibly degenerate isosceles right triangle
with right angle at `b` iff `a + i * c = (1 + i) * b` or `c + i * a = (1 + i) * b`. -/
theorem isRightIsoscelesAt_planePoint_iff {a b c : GaussianInt} :
    IsRightIsoscelesAt (planePoint (toGridPoint a)) (planePoint (toGridPoint b))
      (planePoint (toGridPoint c)) ↔
      IsClockwiseIRT a b c ∨ IsClockwiseIRT c b a := by
  rw [isRightIsoscelesAt_iff, isClockwiseIRT_iff_eq, isClockwiseIRT_iff_eq]
  have hdist :
      dist (planePoint (toGridPoint a)) (planePoint (toGridPoint b)) =
        dist (planePoint (toGridPoint c)) (planePoint (toGridPoint b)) ↔
      ((a.re : ℝ) - b.re) ^ 2 + ((a.im : ℝ) - b.im) ^ 2 =
        ((c.re : ℝ) - b.re) ^ 2 + ((c.im : ℝ) - b.im) ^ 2 := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_planePoint, dist_sq_planePoint]
    simp
  rw [hdist, inner_planePoint_sub]
  simp only [toGridPoint_fst, toGridPoint_snd]
  constructor
  · rintro ⟨hd, hi⟩
    have hdZ : (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 =
        (c.re - b.re) ^ 2 + (c.im - b.im) ^ 2 := by
      exact_mod_cast hd
    have hiZ : (a.re - b.re) * (c.re - b.re) + (a.im - b.im) * (c.im - b.im) = 0 := by
      exact_mod_cast hi
    rcases int_perp_eq_norm_sq hdZ hiZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      ext <;> simp [gaussianI_def] <;> linarith
    · right
      ext <;> simp [gaussianI_def] <;> linarith
  · rintro (h | h)
    · have hre : a.re - b.re = c.im - b.im := by
        have := congrArg Zsqrtd.re h
        simp [gaussianI_def] at this
        linarith
      have him : a.im - b.im = -(c.re - b.re) := by
        have := congrArg Zsqrtd.im h
        simp [gaussianI_def] at this
        linarith
      refine ⟨?_, ?_⟩
      · exact_mod_cast (by
          have : (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 =
              (c.re - b.re) ^ 2 + (c.im - b.im) ^ 2 := by
            rw [hre, him]; ring
          exact this)
      · exact_mod_cast (by
          have : (a.re - b.re) * (c.re - b.re) + (a.im - b.im) * (c.im - b.im) = 0 := by
            rw [hre, him]; ring
          exact this)
    · have hre : c.re - b.re = a.im - b.im := by
        have := congrArg Zsqrtd.re h
        simp [gaussianI_def] at this
        linarith
      have him : c.im - b.im = -(a.re - b.re) := by
        have := congrArg Zsqrtd.im h
        simp [gaussianI_def] at this
        linarith
      refine ⟨?_, ?_⟩
      · exact_mod_cast (by
          have : (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 =
              (c.re - b.re) ^ 2 + (c.im - b.im) ^ 2 := by
            rw [hre, him]; ring
          exact this)
      · exact_mod_cast (by
          have : (a.re - b.re) * (c.re - b.re) + (a.im - b.im) * (c.im - b.im) = 0 := by
            rw [hre, him]; ring
          exact this)

end IsoscelesRightTriangles

/-! ### IRT-free sets and the extremal grid size `F(n)` -/

section ExtremalGrid

/-- A set `S ⊆ ℤ × ℤ` is **IRT-free** if it contains no nondegenerate isosceles right triangle. -/
def IsIRTFree (S : Set (ℤ × ℤ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ IsNondegenIRT (planePoint a) (planePoint b) (planePoint c)

/-- Definitional unfolding of `IsIRTFree`. -/
theorem isIRTFree_def (S : Set (ℤ × ℤ)) :
    IsIRTFree S =
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        ¬ IsNondegenIRT (planePoint a) (planePoint b) (planePoint c)) := by
  rfl

/-- Characterization of `IsIRTFree`. -/
@[simp, grind =]
theorem isIRTFree_iff {S : Set (ℤ × ℤ)} :
    IsIRTFree S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        ¬ IsNondegenIRT (planePoint a) (planePoint b) (planePoint c) := by
  rfl

/-- Subsets of IRT-free sets are IRT-free. -/
theorem IsIRTFree.mono {S T : Set (ℤ × ℤ)} (hT : IsIRTFree T) (hST : S ⊆ T) : IsIRTFree S :=
  fun a ha b hb c hc ↦ hT a (hST ha) b (hST hb) c (hST hc)

/-- Translating an IRT-free set in `ℤ × ℤ` preserves IRT-freeness. -/
theorem isIRTFree_image_add {S : Set (ℤ × ℤ)} (hS : IsIRTFree S) (v : ℤ × ℤ) :
    IsIRTFree ((fun p : ℤ × ℤ ↦ (p.1 + v.1, p.2 + v.2)) '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hirt
  have hp : ∀ p : ℤ × ℤ, planePoint (p.1 + v.1, p.2 + v.2) = planePoint p + planePoint v := by
    intro p
    ext i
    fin_cases i <;> simp [planePoint_def]
  rw [hp a, hp b, hp c, isNondegenIRT_add] at hirt
  exact hS a ha b hb c hc hirt

/-- A set `S ⊆ ℤ[i]` is **IRT-free** (`IsGaussianIRTFree`) if every solution `a, b, c ∈ S` to
`a + i * c = (1 + i) * b` is degenerate (`a = b = c`). -/
def IsGaussianIRTFree (S : Set GaussianInt) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + gaussianI * c = (1 + gaussianI) * b → a = b ∧ b = c

/-- Definitional unfolding of `IsGaussianIRTFree`. -/
theorem isGaussianIRTFree_def (S : Set GaussianInt) :
    IsGaussianIRTFree S =
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + gaussianI * c = (1 + gaussianI) * b → a = b ∧ b = c) := by
  rfl

/-- Characterization of `IsGaussianIRTFree`. -/
@[simp, grind =]
theorem isGaussianIRTFree_iff {S : Set GaussianInt} :
    IsGaussianIRTFree S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + gaussianI * c = (1 + gaussianI) * b → a = b ∧ b = c := by
  rfl

/-- Subsets of `IsGaussianIRTFree` sets are `IsGaussianIRTFree`. -/
theorem IsGaussianIRTFree.mono {S T : Set GaussianInt} (hT : IsGaussianIRTFree T) (hST : S ⊆ T) :
    IsGaussianIRTFree S :=
  fun a ha b hb c hc heq ↦ hT a (hST ha) b (hST hb) c (hST hc) heq

/-- The empty set in `GaussianInt` is IRT-free. -/
theorem isGaussianIRTFree_empty : IsGaussianIRTFree (∅ : Set GaussianInt) := by
  simp [isGaussianIRTFree_iff]

/-- Any singleton in `GaussianInt` is IRT-free. -/
theorem isGaussianIRTFree_singleton (z : GaussianInt) :
    IsGaussianIRTFree ({z} : Set GaussianInt) := by
  intro a ha b hb c hc _
  simp only [Set.mem_singleton_iff] at ha hb hc
  exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩

/-- Translating a `GaussianInt` set preserves `IsGaussianIRTFree`. -/
theorem isGaussianIRTFree_image_add {S : Set GaussianInt} (hS : IsGaussianIRTFree S)
    (w : GaussianInt) : IsGaussianIRTFree ((· + w) '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ heq
  have heq' : a + gaussianI * c = (1 + gaussianI) * b := by
    linear_combination heq
  obtain ⟨hab, hbc⟩ := hS a ha b hb c hc heq'
  exact ⟨congrArg (· + w) hab, congrArg (· + w) hbc⟩

/-- Geometric IRT-freeness of `toGridPoint '' S` in `ℤ × ℤ` is equivalent to `IsGaussianIRTFree S`
in `GaussianInt`. -/
theorem isIRTFree_image_toGridPoint_iff {S : Set GaussianInt} :
    IsIRTFree (toGridPoint '' S) ↔ IsGaussianIRTFree S := by
  constructor
  · intro hS a ha b hb c hc heq
    by_contra hnot
    have hne : a ≠ b ∨ b ≠ c ∨ a ≠ c := by tauto
    have hpne : planePoint (toGridPoint a) ≠ planePoint (toGridPoint b) ∨
        planePoint (toGridPoint b) ≠ planePoint (toGridPoint c) ∨
        planePoint (toGridPoint a) ≠ planePoint (toGridPoint c) := by
      rcases hne with h | h | h
      · left; exact fun h' ↦ h (toGridPoint_injective (planePoint_injective h'))
      · right; left; exact fun h' ↦ h (toGridPoint_injective (planePoint_injective h'))
      · right; right; exact fun h' ↦ h (toGridPoint_injective (planePoint_injective h'))
    have hcw : IsClockwiseIRT a b c := isClockwiseIRT_iff_eq.mpr heq
    have hright : IsRightIsoscelesAt (planePoint (toGridPoint a)) (planePoint (toGridPoint b))
        (planePoint (toGridPoint c)) :=
      isRightIsoscelesAt_planePoint_iff.mpr (Or.inl hcw)
    exact hS (toGridPoint a) ⟨a, ha, rfl⟩ (toGridPoint b) ⟨b, hb, rfl⟩
      (toGridPoint c) ⟨c, hc, rfl⟩ ⟨hpne, Or.inl hright⟩
  · rintro hS _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hirt
    have hpne := pairwise_ne_of_isNondegenIRT hirt
    have hne : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
      ⟨fun h ↦ hpne.1 (by rw [h]), fun h ↦ hpne.2.1 (by rw [h]), fun h ↦ hpne.2.2 (by rw [h])⟩
    rcases hirt.2 with h1 | h1 | h1
    · rcases isRightIsoscelesAt_planePoint_iff.mp h1 with hcw | hcw
      · exact hne.1 (hS a ha b hb c hc (isClockwiseIRT_iff_eq.mp hcw)).1
      · exact hne.2.1 (hS c hc b hb a ha (isClockwiseIRT_iff_eq.mp hcw)).1.symm
    · rcases isRightIsoscelesAt_planePoint_iff.mp h1 with hcw | hcw
      · exact hne.1 (hS b hb a ha c hc (isClockwiseIRT_iff_eq.mp hcw)).1.symm
      · exact hne.2.2 (hS c hc a ha b hb (isClockwiseIRT_iff_eq.mp hcw)).1.symm
    · rcases isRightIsoscelesAt_planePoint_iff.mp h1 with hcw | hcw
      · exact hne.2.2 (hS a ha c hc b hb (isClockwiseIRT_iff_eq.mp hcw)).1
      · exact hne.2.1 (hS b hb c hc a ha (isClockwiseIRT_iff_eq.mp hcw)).1

/-- `F(n)`: the largest cardinality of an IRT-free subset of `{0, 1, ..., n - 1}^2`. -/
noncomputable def maxIRTFreeCard (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℤ × ℤ), S ⊆ gridSquare n ∧ IsIRTFree (S : Set (ℤ × ℤ)) ∧ S.card = k}

/-- Definitional unfolding of `maxIRTFreeCard`. -/
theorem maxIRTFreeCard_def (n : ℕ) :
    maxIRTFreeCard n =
      sSup {k : ℕ | ∃ S : Finset (ℤ × ℤ),
        S ⊆ gridSquare n ∧ IsIRTFree (S : Set (ℤ × ℤ)) ∧ S.card = k} := by
  rfl

private theorem bddAbove_irtFree_cards (n : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset (ℤ × ℤ),
      S ⊆ gridSquare n ∧ IsIRTFree (S : Set (ℤ × ℤ)) ∧ S.card = k} :=
  ⟨(gridSquare n).card, by rintro k ⟨S, hS, -, rfl⟩; exact Finset.card_le_card hS⟩

private theorem nonempty_irtFree_cards (n : ℕ) :
    {k : ℕ | ∃ S : Finset (ℤ × ℤ),
      S ⊆ gridSquare n ∧ IsIRTFree (S : Set (ℤ × ℤ)) ∧ S.card = k}.Nonempty :=
  ⟨0, ⟨∅, Finset.empty_subset _, fun _ ha ↦ by simp at ha, rfl⟩⟩

/-- Any IRT-free subset of `gridSquare n` has cardinality at most `maxIRTFreeCard n`. -/
theorem card_le_maxIRTFreeCard {n : ℕ} {S : Finset (ℤ × ℤ)} (hsub : S ⊆ gridSquare n)
    (hirt : IsIRTFree (S : Set (ℤ × ℤ))) : S.card ≤ maxIRTFreeCard n :=
  le_csSup (bddAbove_irtFree_cards n) ⟨S, hsub, hirt, rfl⟩

/-- `maxIRTFreeCard n` is attained by some IRT-free subset of `gridSquare n`. -/
theorem exists_irtFree_card_eq_maxIRTFreeCard (n : ℕ) :
    ∃ S : Finset (ℤ × ℤ), S ⊆ gridSquare n ∧ IsIRTFree (S : Set (ℤ × ℤ)) ∧
      S.card = maxIRTFreeCard n :=
  Nat.sSup_mem (nonempty_irtFree_cards n) (bddAbove_irtFree_cards n)

/-- Upper bound `maxIRTFreeCard n ≤ n ^ 2`. -/
theorem maxIRTFreeCard_le_sq (n : ℕ) : maxIRTFreeCard n ≤ n ^ 2 := by
  obtain ⟨S, hsub, -, hcard⟩ := exists_irtFree_card_eq_maxIRTFreeCard n
  rw [← hcard]
  exact (Finset.card_le_card hsub).trans_eq (card_gridSquare n)

/-- `maxIRTFreeCard` is monotone in `n`. -/
theorem maxIRTFreeCard_mono {m n : ℕ} (hmn : m ≤ n) : maxIRTFreeCard m ≤ maxIRTFreeCard n := by
  obtain ⟨S, hsub, hirt, hcard⟩ := exists_irtFree_card_eq_maxIRTFreeCard m
  rw [← hcard]
  refine card_le_maxIRTFreeCard (fun p hp ↦ ?_) hirt
  have hmem := mem_gridSquare.mp (hsub hp)
  exact mem_gridSquare.mpr ⟨⟨hmem.1.1, lt_of_lt_of_le hmem.1.2 (by exact_mod_cast hmn)⟩,
    ⟨hmem.2.1, lt_of_lt_of_le hmem.2.2 (by exact_mod_cast hmn)⟩⟩

/-- `maxIRTFreeCard 0 = 0`. -/
@[simp, grind =]
theorem maxIRTFreeCard_zero : maxIRTFreeCard 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using maxIRTFreeCard_le_sq 0)

/-- For `n ≥ 1`, `1 ≤ maxIRTFreeCard n`. -/
theorem one_le_maxIRTFreeCard {n : ℕ} (hn : 1 ≤ n) : 1 ≤ maxIRTFreeCard n := by
  have hsub : ({(0, 0)} : Finset (ℤ × ℤ)) ⊆ gridSquare n := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact mem_gridSquare.mpr ⟨⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩
  have hirt : IsIRTFree (({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro a ha b hb c hc htri
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb hc
    subst ha hb hc
    rcases htri.1 with h | h | h <;> exact h rfl
  simpa using card_le_maxIRTFreeCard hsub hirt

/-- Any `IsGaussianIRTFree` finite set `A ⊆ GaussianInt` fitting inside an `n × n` translated box
gives `A.card ≤ maxIRTFreeCard n`. -/
theorem card_le_maxIRTFreeCard_of_gaussian_box {n : ℕ} {A : Finset GaussianInt}
    (hA : IsGaussianIRTFree (A : Set GaussianInt)) (x₀ y₀ : ℤ)
    (hbox : ∀ z ∈ A, x₀ ≤ z.re ∧ z.re < x₀ + n ∧ y₀ ≤ z.im ∧ z.im < y₀ + n) :
    A.card ≤ maxIRTFreeCard n := by
  let shift : GaussianInt := ⟨-x₀, -y₀⟩
  let A' : Finset GaussianInt := A.image (· + shift)
  let S : Finset (ℤ × ℤ) := A'.image toGridPoint
  have hS_sub : S ⊆ gridSquare n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hbox z hz
    refine mem_gridSquare.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [shift]; linarith
    · simp [shift]; linarith
    · simp [shift]; linarith
    · simp [shift]; linarith
  have hS_irt : IsIRTFree (S : Set (ℤ × ℤ)) := by
    have hA' : IsGaussianIRTFree (A' : Set GaussianInt) := by
      simpa [A', Finset.coe_image] using isGaussianIRTFree_image_add hA shift
    have himg : (S : Set (ℤ × ℤ)) = toGridPoint '' (A' : Set GaussianInt) := by
      simp [S, Finset.coe_image]
    rw [himg]
    exact isIRTFree_image_toGridPoint_iff.mpr hA'
  have hcard : S.card = A.card := by
    rw [Finset.card_image_of_injective _ toGridPoint_injective]
    exact Finset.card_image_of_injective _ (add_left_injective shift)
  rw [← hcard]
  exact card_le_maxIRTFreeCard hS_sub hS_irt

end ExtremalGrid

/-! ### Carry-free alphabets and peeling orders -/

section CarryFreeAndPeeling

/-- Real-norm squared of a Gaussian integer equals its algebraic norm. -/
private theorem norm_eq_complex_norm_sq (z : GaussianInt) : (z.norm : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]

/-- A Gaussian integer `β` is **nontrivial** if it is neither `0` nor a unit in `ℤ[i]`. -/
def IsNontrivialGaussian (β : GaussianInt) : Prop :=
  β ≠ 0 ∧ ¬ IsUnit β

/-- Definitional unfolding of `IsNontrivialGaussian`. -/
theorem isNontrivialGaussian_def (β : GaussianInt) :
    IsNontrivialGaussian β = (β ≠ 0 ∧ ¬ IsUnit β) := by rfl

/-- Characterization of `IsNontrivialGaussian`. -/
@[simp, grind =]
theorem isNontrivialGaussian_iff {β : GaussianInt} :
    IsNontrivialGaussian β ↔ β ≠ 0 ∧ ¬ IsUnit β := by rfl

/-- A Gaussian integer `β` is nontrivial iff `1 < β.norm`. -/
theorem isNontrivialGaussian_iff_one_lt_norm {β : GaussianInt} :
    IsNontrivialGaussian β ↔ 1 < β.norm := by
  rw [isNontrivialGaussian_iff, Zsqrtd.norm_eq_one_iff.symm]
  constructor
  · rintro ⟨h0, h1⟩
    have hpos : 0 < β.norm := GaussianInt.norm_pos.mpr h0
    omega
  · intro h
    exact ⟨GaussianInt.norm_pos.mp (by omega), by omega⟩

/-- A Gaussian integer `β` is nontrivial iff `1 < ‖(β : ℂ)‖`. -/
theorem isNontrivialGaussian_iff_one_lt_complex_norm {β : GaussianInt} :
    IsNontrivialGaussian β ↔ 1 < ‖(β : ℂ)‖ := by
  rw [isNontrivialGaussian_iff_one_lt_norm]
  have hsq : ((β.norm : ℝ)) = ‖(β : ℂ)‖ ^ 2 := norm_eq_complex_norm_sq β
  constructor
  · intro h
    have h1 : (1 : ℝ) < ‖(β : ℂ)‖ ^ 2 := by
      rw [← hsq]
      exact_mod_cast h
    nlinarith [norm_nonneg (β : ℂ)]
  · intro h
    have h1 : (1 : ℝ) < (β.norm : ℝ) := by
      rw [hsq]
      nlinarith [norm_nonneg (β : ℂ)]
    exact_mod_cast h1

/-- A set `P ⊆ ℤ[i]` is a **partial system of residues modulo `β`** if `a - b ∉ β ℤ[i]` for all
distinct `a, b ∈ P`. -/
def IsPartialResidueSystem (β : GaussianInt) (P : Set GaussianInt) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (β ∣ a - b)

/-- Definitional unfolding of `IsPartialResidueSystem`. -/
theorem isPartialResidueSystem_def (β : GaussianInt) (P : Set GaussianInt) :
    IsPartialResidueSystem β P = (∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (β ∣ a - b)) := by rfl

/-- Characterization of `IsPartialResidueSystem`. -/
@[simp, grind =]
theorem isPartialResidueSystem_iff {β : GaussianInt} {P : Set GaussianInt} :
    IsPartialResidueSystem β P ↔ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (β ∣ a - b) := by rfl

/-- Subsets of partial residue systems modulo `β` are partial residue systems modulo `β`. -/
theorem IsPartialResidueSystem.mono {β : GaussianInt} {P Q : Set GaussianInt}
    (hQ : IsPartialResidueSystem β Q) (hPQ : P ⊆ Q) : IsPartialResidueSystem β P :=
  fun a ha b hb hne ↦ hQ a (hPQ ha) b (hPQ hb) hne

/-- If `‖(a - b : ℂ)‖ < ‖(β : ℂ)‖` for all distinct `a, b ∈ P`, then `P` is a partial system of
residues modulo `β`. -/
theorem isPartialResidueSystem_of_complex_norm_lt {β : GaussianInt} {P : Set GaussianInt}
    (h : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ‖((a - b : GaussianInt) : ℂ)‖ < ‖(β : ℂ)‖) :
    IsPartialResidueSystem β P := by
  intro a ha b hb hne hdvd
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero, sub_eq_zero] at hq
    exact hne hq
  have h1 : (1 : ℝ) ≤ (q.norm : ℝ) := by
    exact_mod_cast GaussianInt.norm_pos.mpr hq0
  have hnorm : ((a - b : GaussianInt).norm : ℝ) = (β.norm : ℝ) * (q.norm : ℝ) := by
    exact_mod_cast (by rw [hq, Zsqrtd.norm_mul])
  have hlt := h a ha b hb hne
  have hsq : ((a - b : GaussianInt).norm : ℝ) < (β.norm : ℝ) := by
    rw [norm_eq_complex_norm_sq, norm_eq_complex_norm_sq]
    nlinarith [norm_nonneg ((a - b : GaussianInt) : ℂ), norm_nonneg (β : ℂ)]
  nlinarith [show (0 : ℝ) ≤ (β.norm : ℝ) from by exact_mod_cast GaussianInt.norm_nonneg β]

/-- A subset `P ⊆ ℤ[i]` is an **IRT-carry-free alphabet in base `β`** if `β` is nontrivial, `P` is
a partial system of residues modulo `β`, and for all `a, b, c ∈ P`,
`β ∣ a + i * c - (1 + i) * b` implies `a + i * c = (1 + i) * b`. -/
def IsIRTCarryFree (β : GaussianInt) (P : Set GaussianInt) : Prop :=
  IsNontrivialGaussian β ∧ IsPartialResidueSystem β P ∧
    ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
      β ∣ a + gaussianI * c - (1 + gaussianI) * b →
      a + gaussianI * c = (1 + gaussianI) * b

/-- Definitional unfolding of `IsIRTCarryFree`. -/
theorem isIRTCarryFree_def (β : GaussianInt) (P : Set GaussianInt) :
    IsIRTCarryFree β P =
      (IsNontrivialGaussian β ∧ IsPartialResidueSystem β P ∧
        ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
          β ∣ a + gaussianI * c - (1 + gaussianI) * b →
          a + gaussianI * c = (1 + gaussianI) * b) := by
  rfl

/-- Characterization of `IsIRTCarryFree`. -/
@[simp, grind =]
theorem isIRTCarryFree_iff {β : GaussianInt} {P : Set GaussianInt} :
    IsIRTCarryFree β P ↔
      IsNontrivialGaussian β ∧ IsPartialResidueSystem β P ∧
        ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
          β ∣ a + gaussianI * c - (1 + gaussianI) * b →
          a + gaussianI * c = (1 + gaussianI) * b := by
  rfl

/-- Subsets of IRT-carry-free alphabets in base `β` are IRT-carry-free in base `β`. -/
theorem IsIRTCarryFree.mono {β : GaussianInt} {P Q : Set GaussianInt}
    (hQ : IsIRTCarryFree β Q) (hPQ : P ⊆ Q) : IsIRTCarryFree β P :=
  ⟨hQ.1, hQ.2.1.mono hPQ, fun a ha b hb c hc hdvd ↦
    hQ.2.2 a (hPQ ha) b (hPQ hb) c (hPQ hc) hdvd⟩

/-- The `t`-th suffix `R_t = {p_t, ..., p_{q-1}}` (0-indexed) of an ordered list `p`. -/
def peelingSuffix (p : List GaussianInt) (t : ℕ) : Set GaussianInt :=
  {z | z ∈ p.drop t}

/-- Definitional unfolding of `peelingSuffix`. -/
theorem peelingSuffix_def (p : List GaussianInt) (t : ℕ) :
    peelingSuffix p t = {z | z ∈ p.drop t} := by rfl

/-- Membership characterization for `peelingSuffix`. -/
@[simp, grind =]
theorem mem_peelingSuffix {p : List GaussianInt} {t : ℕ} {z : GaussianInt} :
    z ∈ peelingSuffix p t ↔ z ∈ p.drop t := by rfl

/-- The `0`-th suffix equals the set of all elements of `p`. -/
@[simp, grind =]
theorem peelingSuffix_zero (p : List GaussianInt) :
    peelingSuffix p 0 = {z | z ∈ p} := by
  simp [peelingSuffix_def]

/-- `p[t]` belongs to `peelingSuffix p t`. -/
theorem getElem_mem_peelingSuffix (p : List GaussianInt) (t : Fin p.length) :
    p[t] ∈ peelingSuffix p t := by
  rw [mem_peelingSuffix]
  have h := List.getElem_mem (l := p.drop t) (n := 0) (by simp)
  simpa using h

/-- An ordered duplicate-free list `p = [p_0, ..., p_{q-1}]` is an **IRT-peeling order** if for
every `t`, the only solution to `a + i * c = (1 + i) * p_t` with `a, c ∈ peelingSuffix p t` is
`a = c = p_t`. -/
def IsIRTPeelingOrder (p : List GaussianInt) : Prop :=
  p.Nodup ∧
    ∀ t : Fin p.length, ∀ a ∈ peelingSuffix p t, ∀ c ∈ peelingSuffix p t,
      a + gaussianI * c = (1 + gaussianI) * p[t] → a = p[t] ∧ c = p[t]

/-- Definitional unfolding of `IsIRTPeelingOrder`. -/
theorem isIRTPeelingOrder_def (p : List GaussianInt) :
    IsIRTPeelingOrder p =
      (p.Nodup ∧
        ∀ t : Fin p.length, ∀ a ∈ peelingSuffix p t, ∀ c ∈ peelingSuffix p t,
          a + gaussianI * c = (1 + gaussianI) * p[t] → a = p[t] ∧ c = p[t]) := by
  rfl

/-- Characterization of `IsIRTPeelingOrder`. -/
@[simp, grind =]
theorem isIRTPeelingOrder_iff {p : List GaussianInt} :
    IsIRTPeelingOrder p ↔
      p.Nodup ∧
        ∀ t : Fin p.length, ∀ a ∈ peelingSuffix p t, ∀ c ∈ peelingSuffix p t,
          a + gaussianI * c = (1 + gaussianI) * p[t] → a = p[t] ∧ c = p[t] := by
  rfl

end CarryFreeAndPeeling

end Papers.arxiv_2607_22828
