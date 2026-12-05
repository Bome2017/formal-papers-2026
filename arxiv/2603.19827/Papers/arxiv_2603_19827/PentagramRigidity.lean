module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Richter-Gebert, "An almost trivial
   observation about the icosahedron", arXiv:2603.19827, https://arxiv.org/abs/2603.19827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2603_19827.PentagramMap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rigidity of the Doubly Iterated Planar Pentagram Map

Algebraic classification of non-degenerate planar pentagons `X` whose doubly iterated pentagram map
image `P²(X)` is homothetic to `X`, proved under standard Lean axioms: normalizing three vertices to
`(0, 0), (1, 0), (0, 1)` reduces incidence and parallelism to `x² + x - 1 = 0`, showing `X` is an
affine image of `regularPentagon` or `regularPentagram`.

## Main declarations

* `IsPentagramImage.unique`: uniqueness of the pentagram map image under `NoThreeCollinearPoly`.
* `homBasisP1`..`homPointQ1`, `sec5_det_p3_p4_p5`, `sec5_det_p2_p3_p4`, `sec5_det_l1_l2_linf`,
  `sec5_det_g1_g2_linf`, `sec5_literal_q3_discrepancy`: Section 5 homogeneous coordinates,
  determinant factorizations, and source discrepancy counterexample.
* `noThreeCollinearPoly_regularPentagon`, `noThreeCollinearPoly_regularPentagram`,
  `exists_iterated_pentagram_homothetic_regularPentagon`,
  `exists_iterated_pentagram_homothetic_regularPentagram`: non-collinearity and converse existence.
* `eq_normPentagonPos_or_normPentagonNeg_of_normalized`,
  `pentagon_affineImage_of_iterated_pentagram_homothetic`: normalized classification and rigidity.

## Source correspondence

* `Kepler.tex` (`arXiv:2603.19827v1`), Section 4, Theorem 4
  (`Kepler.tex:345-347`) and Section 5 (`Kepler.tex:366-437`).
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2603_19827

/-! ### 1. Uniqueness of the Pentagram Image and Homogeneous Coordinate Identities -/

/-- If no three vertices of `X` are collinear, the pentagram map image of `X` is unique. -/
theorem IsPentagramImage.unique {X Q₁ Q₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : NoThreeCollinearPoly X) (h1 : IsPentagramImage X Q₁) (h2 : IsPentagramImage X Q₂) :
    Q₁ = Q₂ := h1.eq_of_noThreeCollinear hX h2

/-- Homogeneous coordinate vector `(0, 0, 1)` of the origin `p₁`. -/
@[expose] def homBasisP1 : Fin 3 → ℝ := ![0, 0, 1]

/-- Homogeneous coordinate vector `(1, 0, 1)` of the horizontal basis point `p₂`. -/
@[expose] def homBasisP2 : Fin 3 → ℝ := ![1, 0, 1]

/-- Homogeneous coordinate vector `(0, 1, 1)` of the vertical basis point `p₅`. -/
@[expose] def homBasisP5 : Fin 3 → ℝ := ![0, 1, 1]

/-- Homogeneous point `(1, 0, 0)` at infinity in the horizontal direction. -/
@[expose] def homInfX : Fin 3 → ℝ := ![1, 0, 0]

/-- Homogeneous point `(0, 1, 0)` at infinity in the vertical direction. -/
@[expose] def homInfY : Fin 3 → ℝ := ![0, 1, 0]

/-- Homogeneous coordinate vector `(0, 0, 1)` of the line at infinity `l_∞`. -/
@[expose] def homLineInf : Fin 3 → ℝ := ![0, 0, 1]

/-- Homogeneous coordinate vector `(x, y, 1)` of the free point `r₁`. -/
@[expose] def homPointR1 (x y : ℝ) : Fin 3 → ℝ := ![x, y, 1]

/-- Homogeneous coordinate vector `(1 - y, y, 1)` of `q₃ = (p₂ ∨ p₅) ∧ (r₁ ∨ ∞_x)`. -/
@[expose] def homPointQ3 (y : ℝ) : Fin 3 → ℝ := ![1 - y, y, 1]

/-- Homogeneous coordinate vector `(x, 1 - x, 1)` of `q₄ = (p₂ ∨ p₅) ∧ (r₁ ∨ ∞_y)`. -/
@[expose] def homPointQ4 (x : ℝ) : Fin 3 → ℝ := ![x, 1 - x, 1]

/-- Homogeneous coordinate vector `(x - x y, x y, 1 - y)` of `q₂ = (p₁ ∨ q₃) ∧ (r₁ ∨ ∞_y)`. -/
@[expose] def homPointQ2 (x y : ℝ) : Fin 3 → ℝ := ![x - x * y, x * y, 1 - y]

/-- Homogeneous coordinate vector `(x y, y - x y, 1 - x)` of `q₅ = (p₁ ∨ q₄) ∧ (r₁ ∨ ∞_x)`. -/
@[expose] def homPointQ5 (x y : ℝ) : Fin 3 → ℝ := ![x * y, y - x * y, 1 - x]

/-- Homogeneous coordinate vector `((x - 1)(y - 1)y, (1 - x)y², (2 - 2x - y)y)` of `p₄`. -/
@[expose] def homPointP4 (x y : ℝ) : Fin 3 → ℝ :=
  ![((x - 1) * (y - 1)) * y, ((1 - x) * y) * y, (2 - 2 * x - y) * y]

/-- Homogeneous coordinate vector `((1 - y)x², (x - 1)(y - 1)x, (2 - x - 2y)x)` of `p₃`. -/
@[expose] def homPointP3 (x y : ℝ) : Fin 3 → ℝ :=
  ![((1 - y) * x) * x, ((x - 1) * (y - 1)) * x, (2 - x - 2 * y) * x]

/-- Reduced homogeneous coordinate vector `((x - 1)x, (x - 1)x, 2x² - 1)` of `q₁` on `x = y`. -/
@[expose] def homPointQ1 (x : ℝ) : Fin 3 → ℝ := ![(x - 1) * x, (x - 1) * x, 2 * x ^ 2 - 1]

private lemma vec3_ext_iff {u v : Fin 3 → ℝ} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
    fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ by fin_cases i; exacts [h0, h1, h2]⟩

private lemma forall_fin5 {P : Fin 5 → Prop} :
    (∀ i : Fin 5, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by fin_cases i; exacts [h0, h1, h2, h3, h4]⟩

/-- Cross-product derivation of the points at infinity `∞_x` and `∞_y` from `l_∞, p₁, p₂, p₅`. -/
theorem sec5_cross_inf_points :
    homLineInf ⨯₃ (homBasisP1 ⨯₃ homBasisP2) = (-1 : ℝ) • homInfX ∧
      homLineInf ⨯₃ (homBasisP1 ⨯₃ homBasisP5) = (-1 : ℝ) • homInfY := by
  rw [vec3_ext_iff, vec3_ext_iff]
  simp [cross_apply, homLineInf, homBasisP1, homBasisP2, homBasisP5, homInfX, homInfY]

/-- Cross-product proportionality `(p₂ ⨯₃ p₅) ⨯₃ (r₁ ⨯₃ ∞_x) = -q₃(y)`. -/
theorem sec5_cross_q3 (x y : ℝ) :
    (homBasisP2 ⨯₃ homBasisP5) ⨯₃ (homPointR1 x y ⨯₃ homInfX) = (-1 : ℝ) • homPointQ3 y := by
  ext i; fin_cases i <;> simp [cross_apply, homBasisP2, homBasisP5, homPointR1, homInfX, homPointQ3]

/-- Cross-product proportionality `(p₂ ⨯₃ p₅) ⨯₃ (r₁ ⨯₃ ∞_y) = -q₄(x)`. -/
theorem sec5_cross_q4 (x y : ℝ) :
    (homBasisP2 ⨯₃ homBasisP5) ⨯₃ (homPointR1 x y ⨯₃ homInfY) = (-1 : ℝ) • homPointQ4 x := by
  ext i; fin_cases i <;>
    simp [cross_apply, homBasisP2, homBasisP5, homPointR1, homInfY, homPointQ4]; ring

/-- Cross-product proportionalities for `q₂(x, y)` and `q₅(x, y)`. -/
theorem sec5_cross_q2_q5 (x y : ℝ) :
    (homBasisP1 ⨯₃ homPointQ3 y) ⨯₃ (homPointR1 x y ⨯₃ homInfY) = homPointQ2 x y ∧
      (homBasisP1 ⨯₃ homPointQ4 x) ⨯₃ (homPointR1 x y ⨯₃ homInfX) = (-1 : ℝ) • homPointQ5 x y :=
  ⟨by ext i; fin_cases i <;>
      simp [cross_apply, homBasisP1, homPointQ3, homPointR1, homInfY, homPointQ2] <;> ring,
   by ext i; fin_cases i <;>
      simp [cross_apply, homBasisP1, homPointQ4, homPointR1, homInfX, homPointQ5]; ring⟩

/-- Cross-product proportionalities for `p₄(x, y)` and `p₃(x, y)`. -/
theorem sec5_cross_p4_p3 (x y : ℝ) :
    (homBasisP1 ⨯₃ homPointQ3 y) ⨯₃ (homBasisP2 ⨯₃ homPointQ5 x y) = homPointP4 x y ∧
      (homBasisP1 ⨯₃ homPointQ4 x) ⨯₃ (homBasisP5 ⨯₃ homPointQ2 x y) =
        (-1 : ℝ) • homPointP3 x y :=
  ⟨by ext i; fin_cases i <;>
      simp [cross_apply, homBasisP1, homPointQ3, homBasisP2, homPointQ5, homPointP4] <;> ring,
   by ext i; fin_cases i <;>
      simp [cross_apply, homBasisP1, homPointQ4, homBasisP5, homPointQ2, homPointP3] <;> ring⟩

/-- Cross-product proportionality `(p₅ ⨯₃ q₂(x, x)) ⨯₃ (p₂ ⨯₃ q₅(x, x)) = (1 - 2x) • q₁(x)`. -/
theorem sec5_cross_q1 (x : ℝ) :
    (homBasisP5 ⨯₃ homPointQ2 x x) ⨯₃ (homBasisP2 ⨯₃ homPointQ5 x x) =
      (1 - 2 * x) • homPointQ1 x := by
  ext i; fin_cases i <;>
    simp [cross_apply, homBasisP5, homPointQ2, homBasisP2, homPointQ5, homPointQ1] <;> ring

/-- Factorization of `det(p₃, p₄, p₅)` into linear non-collinearity factors. -/
theorem sec5_det_p3_p4_p5 (x y : ℝ) :
    Matrix.det (Matrix.of ![homPointP3 x y, homPointP4 x y, homBasisP5]) =
      x * y * (1 - 2 * x) * (y - 1) * (x + y - 1) := by
  simp [Matrix.det_fin_three, homPointP3, homPointP4, homBasisP5]; ring

/-- Factorization of `det(p₂, p₃, p₄)` into linear non-collinearity factors. -/
theorem sec5_det_p2_p3_p4 (x y : ℝ) :
    Matrix.det (Matrix.of ![homBasisP2, homPointP3 x y, homPointP4 x y]) =
      x * y * (1 - 2 * y) * (x - 1) * (x + y - 1) := by
  simp [Matrix.det_fin_three, homBasisP2, homPointP3, homPointP4]; ring

/-- Factorization of `det(q₂ ⨯₃ q₅, p₃ ⨯₃ p₄, l_∞)` isolating the symmetry factor `x - y`. -/
theorem sec5_det_l1_l2_linf (x y : ℝ) :
    Matrix.det (Matrix.of ![homPointQ2 x y ⨯₃ homPointQ5 x y,
      homPointP3 x y ⨯₃ homPointP4 x y, homLineInf]) =
      2 * (x - y) * x * y * (x - 1) * (y - 1) * (x + y - 1) ^ 2 := by
  simp [Matrix.det_fin_three, cross_apply, homLineInf, homPointQ2, homPointQ5, homPointP3,
    homPointP4]; ring

/-- Factorization of `det(q₃(x) ⨯₃ q₁(x), p₅ ⨯₃ p₄(x, x), l_∞)` isolating `x² + x - 1`. -/
theorem sec5_det_g1_g2_linf (x : ℝ) :
    Matrix.det (Matrix.of ![homPointQ3 x ⨯₃ homPointQ1 x,
      homBasisP5 ⨯₃ homPointP4 x x, homLineInf]) =
      2 * x * (x - 1) * (2 * x - 1) * (x ^ 2 + x - 1) := by
  simp [Matrix.det_fin_three, cross_apply, homLineInf, homPointQ3, homPointQ1, homBasisP5,
    homPointP4]; ring

/-- At the regular-pentagon parameter `x = y = Real.goldenRatio - 1`, `(p₂ ⨯₃ p₅) ⨯₃ (r₁ ⨯₃ ∞_x)`
is proportional to `![1 - x, x, 1]` and is not proportional to `![x, 1 - x, 1]`, while
`(p₁ ⨯₃ q₃) ⨯₃ (r₁ ⨯₃ ∞_x)` is not proportional to `q₂(x, x)`. -/
theorem sec5_literal_q3_discrepancy :
    let x := Real.goldenRatio - 1
    (homBasisP2 ⨯₃ homBasisP5) ⨯₃ (homPointR1 x x ⨯₃ homInfX) = (-1 : ℝ) • ![1 - x, x, 1] ∧
      (¬ ∃ c : ℝ,
        (homBasisP2 ⨯₃ homBasisP5) ⨯₃ (homPointR1 x x ⨯₃ homInfX) = c • ![x, 1 - x, 1]) ∧
      (¬ ∃ c : ℝ,
        (homBasisP1 ⨯₃ homPointQ3 x) ⨯₃ (homPointR1 x x ⨯₃ homInfX) = c • homPointQ2 x x) := by
  intro x
  have hφsq := Real.goldenRatio_sq
  have hxne : 2 * x ≠ 1 := fun h2x ↦ by
    rw [show Real.goldenRatio = 3 / 2 by dsimp [x] at h2x; linarith] at hφsq; norm_num at hφsq
  refine ⟨by simpa [homPointQ3] using sec5_cross_q3 x x, ?_, ?_⟩
  · rintro ⟨c, hc⟩; rw [sec5_cross_q3 x x, homPointQ3] at hc
    have h0 := congrFun hc 0; have h2 := congrFun hc 2
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h2
    exact hxne (by linear_combination h0 - x * h2)
  · rintro ⟨c, hc⟩; have h1 := congrFun hc 1; have h2 := congrFun hc 2
    simp only [cross_apply, homBasisP1, homPointQ3, homPointR1, homInfX, homPointQ2,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1 h2
    have hxsq : x ^ 2 + x - 1 = 0 := by dsimp [x]; linear_combination hφsq
    exact hxne (by linear_combination h1 - h2 + (1 + c) * hxsq)

/-! ### 2. Converse Existence and Non-Collinearity on Golden-Ratio Pentagons -/

private lemma goldenConj_sq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); rw [Real.goldenConj]; nlinarith

private lemma det_homVec2_eq (a b c : EuclideanSpace ℝ (Fin 2)) :
    Matrix.det (Matrix.of ![homVec2 a, homVec2 b, homVec2 c]) =
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  simp [Matrix.det_fin_three, homVec2_def]; ring

private lemma fin5_triple_sorted (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ a b c : Fin 5, a < b ∧ b < c ∧ ({i, j, k} : Finset (Fin 5)) = {a, b, c} := by decide +revert

private lemma fin5_lt_cases (a b c : Fin 5) (hab : a < b) (hbc : b < c) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 4) ∨
      (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨ (a = 0 ∧ b = 3 ∧ c = 4) ∨
      (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 1 ∧ b = 3 ∧ c = 4) ∨
      (a = 2 ∧ b = 3 ∧ c = 4) := by decide +revert

private def modelPentagon (t : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[t, 1], !₂[1, t], !₂[0, 1]]⟩

@[simp] private lemma modelPentagon_zero (t : ℝ) : modelPentagon t 0 = !₂[0, 0] := rfl
@[simp] private lemma modelPentagon_one (t : ℝ) : modelPentagon t 1 = !₂[1, 0] := rfl
@[simp] private lemma modelPentagon_two (t : ℝ) : modelPentagon t 2 = !₂[t, 1] := rfl
@[simp] private lemma modelPentagon_three (t : ℝ) : modelPentagon t 3 = !₂[1, t] := rfl
@[simp] private lemma modelPentagon_four (t : ℝ) : modelPentagon t 4 = !₂[0, 1] := rfl

private lemma modelPentagon_eq_pos : modelPentagon Real.goldenRatio = normPentagonPos := by
  rw [Polygon.ext_iff, forall_fin5]; simp
private lemma modelPentagon_eq_neg : modelPentagon Real.goldenConj = normPentagonNeg := by
  rw [Polygon.ext_iff, forall_fin5]; simp

private lemma noThreeCollinearPoly_modelPentagon {t : ℝ} (ht : t ^ 2 = t + 1) :
    NoThreeCollinearPoly (modelPentagon t) := by
  rw [noThreeCollinearPoly_iff]; intro i j k hij hik hjk
  obtain ⟨a, b, c, hab, hbc, hset⟩ := fin5_triple_sorted i j k hij hik hjk
  have himg : ({modelPentagon t i, modelPentagon t j, modelPentagon t k} :
      Set (EuclideanSpace ℝ (Fin 2))) = {modelPentagon t a, modelPentagon t b, modelPentagon t c} :=
    by simpa [Set.image_insert_eq, Set.image_singleton] using
      congrArg (fun s : Finset (Fin 5) ↦ (modelPentagon t '' (s : Set (Fin 5)))) hset
  rw [himg, collinear_iff_det_eq_zero, det_homVec2_eq]
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0] at ht; norm_num at ht
  rcases fin5_lt_cases a b c hab hbc with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [modelPentagon_zero, modelPentagon_one, modelPentagon_two, modelPentagon_three,
      modelPentagon_four, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    (intro hd; apply ht0; nlinarith [ht, hd])

/-- No three vertices of `normPentagonPos` are collinear. -/
theorem noThreeCollinearPoly_normPentagonPos : NoThreeCollinearPoly normPentagonPos :=
  modelPentagon_eq_pos ▸ noThreeCollinearPoly_modelPentagon Real.goldenRatio_sq

/-- No three vertices of `normPentagonNeg` are collinear. -/
theorem noThreeCollinearPoly_normPentagonNeg : NoThreeCollinearPoly normPentagonNeg :=
  modelPentagon_eq_neg ▸ noThreeCollinearPoly_modelPentagon goldenConj_sq

/-- No three vertices of `regularPentagon` are collinear. -/
theorem noThreeCollinearPoly_regularPentagon : NoThreeCollinearPoly regularPentagon := by
  obtain ⟨e, he⟩ := (isAffineImagePoly_iff _ _).1 isAffineImagePoly_normPentagonPos_regularPentagon
  exact (noThreeCollinearPoly_map_iff e).1 (he ▸ noThreeCollinearPoly_normPentagonPos)

/-- No three vertices of `regularPentagram` are collinear. -/
theorem noThreeCollinearPoly_regularPentagram : NoThreeCollinearPoly regularPentagram := by
  obtain ⟨e, he⟩ := (isAffineImagePoly_iff _ _).1 isAffineImagePoly_normPentagonNeg_regularPentagram
  exact (noThreeCollinearPoly_map_iff e).1 (he ▸ noThreeCollinearPoly_normPentagonNeg)

private noncomputable def modelPentagram (t : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨![!₂[1, 1], !₂[t - 1, 1], !₂[2 - t, t - 1], !₂[t - 1, 2 - t], !₂[1, t - 1]]⟩

@[simp] private lemma modelPentagram_zero (t : ℝ) : modelPentagram t 0 = !₂[1, 1] := rfl
@[simp] private lemma modelPentagram_one (t : ℝ) : modelPentagram t 1 = !₂[t - 1, 1] := rfl
@[simp] private lemma modelPentagram_two (t : ℝ) : modelPentagram t 2 = !₂[2 - t, t - 1] := rfl
@[simp] private lemma modelPentagram_three (t : ℝ) : modelPentagram t 3 = !₂[t - 1, 2 - t] := rfl
@[simp] private lemma modelPentagram_four (t : ℝ) : modelPentagram t 4 = !₂[1, t - 1] := rfl

/-- Explicit pentagram map image `Q = P(normPentagonPos)` of `normPentagonPos`. -/
noncomputable def pentagramPos : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  modelPentagram Real.goldenRatio

/-- Explicit doubly iterated pentagram map image `R = P²(normPentagonPos)`, homothetic to
`normPentagonPos` with scaling factor `5 - 3 * Real.goldenRatio`. -/
noncomputable def iteratedPentagramPos : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨fun i ↦ (5 - 3 * Real.goldenRatio) • normPentagonPos i +
    !₂[Real.goldenRatio - 1, Real.goldenRatio - 1]⟩

@[simp] theorem iteratedPentagramPos_apply (i : Fin 5) :
    iteratedPentagramPos i = (5 - 3 * Real.goldenRatio) • normPentagonPos i +
      !₂[Real.goldenRatio - 1, Real.goldenRatio - 1] := by rfl

/-- Explicit pentagram map image `Q = P(normPentagonNeg)` of `normPentagonNeg`. -/
noncomputable def pentagramNeg : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  modelPentagram Real.goldenConj

/-- Explicit doubly iterated pentagram map image `R = P²(normPentagonNeg)`, homothetic to
`normPentagonNeg` with scaling factor `5 - 3 * Real.goldenConj`. -/
noncomputable def iteratedPentagramNeg : Polygon (EuclideanSpace ℝ (Fin 2)) 5 :=
  ⟨fun i ↦ (5 - 3 * Real.goldenConj) • normPentagonNeg i +
    !₂[Real.goldenConj - 1, Real.goldenConj - 1]⟩

@[simp] theorem iteratedPentagramNeg_apply (i : Fin 5) :
    iteratedPentagramNeg i = (5 - 3 * Real.goldenConj) • normPentagonNeg i +
      !₂[Real.goldenConj - 1, Real.goldenConj - 1] := by rfl

private lemma mem_joinLine_of_det_eq_zero {a b x : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hdet : (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) = 0) :
    toProj2 x ∈ Projectivization.joinLine (toProj2 a) (toProj2 b) := by
  rwa [mem_joinLine_toProj2_iff_collinear hab, collinear_iff_det_eq_zero, det_homVec2_eq]

private lemma isPentagramImage_modelPentagon {t : ℝ} (ht : t ^ 2 = t + 1) :
    IsPentagramImage (modelPentagon t) (modelPentagram t) := by
  have hinj := (noThreeCollinearPoly_modelPentagon ht).injective
  rw [isPentagramImage_iff, forall_fin5]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    refine mem_joinLine_of_det_eq_zero (hinj.ne (by decide)) ?_ <;>
    simp only [Fin.zero_add, Fin.reduceAdd, modelPentagon_zero, modelPentagon_one,
      modelPentagon_two, modelPentagon_three, modelPentagon_four, modelPentagram_zero,
      modelPentagram_one, modelPentagram_two, modelPentagram_three, modelPentagram_four,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    nlinarith [ht]

private lemma sub_two_ne_zero_of_sq {t : ℝ} (ht : t ^ 2 = t + 1) : t - 2 ≠ 0 := fun h ↦ by
  rw [show t = 2 by linarith] at ht; norm_num at ht

private lemma five_sub_three_ne_zero_of_sq {t : ℝ} (ht : t ^ 2 = t + 1) : 5 - 3 * t ≠ 0 := by
  rw [← show (t - 2) ^ 2 = 5 - 3 * t by linear_combination ht]
  exact pow_ne_zero 2 (sub_two_ne_zero_of_sq ht)

private lemma modelPentagram_eq_map_homothety {t : ℝ} (ht : t ^ 2 = t + 1) :
    modelPentagram t =
      (modelPentagon t).map (homothetyAffineEquiv (sub_two_ne_zero_of_sq ht) !₂[1, 1]) := by
  rw [Polygon.ext_iff, forall_fin5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [PiLp.ext_iff, Fin.forall_fin_two] <;>
    simp only [Polygon.map_apply, homothetyAffineEquiv_apply, modelPentagon_zero, modelPentagon_one,
      modelPentagon_two, modelPentagon_three, modelPentagon_four, modelPentagram_zero,
      modelPentagram_one, modelPentagram_two, modelPentagram_three, modelPentagram_four,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    exact ⟨by nlinarith [ht], by nlinarith [ht]⟩

private lemma isPentagramImage_modelPentagram {t : ℝ} (ht : t ^ 2 = t + 1) :
    IsPentagramImage (modelPentagram t)
      ⟨fun i ↦ (5 - 3 * t) • modelPentagon t i + !₂[t - 1, t - 1]⟩ ∧
    NoThreeCollinearPoly (modelPentagram t) := by
  set e := homothetyAffineEquiv (sub_two_ne_zero_of_sq ht) !₂[1, 1]
  have hQ : modelPentagram t = (modelPentagon t).map e := modelPentagram_eq_map_homothety ht
  have hR : (⟨fun i ↦ (5 - 3 * t) • modelPentagon t i + !₂[t - 1, t - 1]⟩ :
      Polygon (EuclideanSpace ℝ (Fin 2)) 5) = (modelPentagram t).map e := by
    rw [hQ, Polygon.ext_iff]; intro i; rw [PiLp.ext_iff, Fin.forall_fin_two]
    simp only [Polygon.map_apply, e, homothetyAffineEquiv_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linear_combination -((modelPentagon t i) 0) * ht,
      by linear_combination -((modelPentagon t i) 1) * ht⟩
  refine ⟨?_, by rw [hQ, noThreeCollinearPoly_map_iff]; exact noThreeCollinearPoly_modelPentagon ht⟩
  rw [hR, hQ, isPentagramImage_map_affineEquiv_iff, ← hQ]; exact isPentagramImage_modelPentagon ht

private lemma iterated_pentagram_model_spec {t : ℝ} (ht : t ^ 2 = t + 1)
    {P Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5} (hP : modelPentagon t = P)
    (hQ : modelPentagram t = Q) (hR : ∀ i, R i = (5 - 3 * t) • P i + !₂[t - 1, t - 1]) :
    IsPentagramImage P Q ∧ IsPentagramImage Q R ∧ IsHomothetic R P ∧
      ∀ Q' R', IsPentagramImage P Q' → IsPentagramImage Q' R' → Q' = Q ∧ R' = R := by
  subst hP hQ
  have h1 := isPentagramImage_modelPentagon ht
  obtain ⟨h2', hnc⟩ := isPentagramImage_modelPentagram ht
  have hReq : (⟨fun i ↦ (5 - 3 * t) • modelPentagon t i + !₂[t - 1, t - 1]⟩ :
      Polygon (EuclideanSpace ℝ (Fin 2)) 5) = R := by
    rw [Polygon.ext_iff]; exact fun i ↦ (hR i).symm
  have h2 : IsPentagramImage (modelPentagram t) R := hReq ▸ h2'
  refine ⟨h1, h2, (isHomothetic_iff _ _).2
    ⟨5 - 3 * t, !₂[t - 1, t - 1], five_sub_three_ne_zero_of_sq ht, hR⟩, fun Q' R' hQ' hR' ↦ ?_⟩
  rcases IsPentagramImage.unique (noThreeCollinearPoly_modelPentagon ht) hQ' h1 with rfl
  exact ⟨rfl, IsPentagramImage.unique hnc hR' h2⟩

/-- Explicit iterated pentagram images, homothety with factor `5 - 3 * Real.goldenRatio`, and
uniqueness on `normPentagonPos`. -/
theorem iterated_pentagram_normPentagonPos_spec :
    IsPentagramImage normPentagonPos pentagramPos ∧
      IsPentagramImage pentagramPos iteratedPentagramPos ∧
      IsHomothetic iteratedPentagramPos normPentagonPos ∧
      ∀ Q R, IsPentagramImage normPentagonPos Q → IsPentagramImage Q R →
        Q = pentagramPos ∧ R = iteratedPentagramPos :=
  iterated_pentagram_model_spec Real.goldenRatio_sq modelPentagon_eq_pos rfl
    iteratedPentagramPos_apply

/-- Explicit iterated pentagram images, homothety with factor `5 - 3 * Real.goldenConj`, and
uniqueness on `normPentagonNeg`. -/
theorem iterated_pentagram_normPentagonNeg_spec :
    IsPentagramImage normPentagonNeg pentagramNeg ∧
      IsPentagramImage pentagramNeg iteratedPentagramNeg ∧
      IsHomothetic iteratedPentagramNeg normPentagonNeg ∧
      ∀ Q R, IsPentagramImage normPentagonNeg Q → IsPentagramImage Q R →
        Q = pentagramNeg ∧ R = iteratedPentagramNeg :=
  iterated_pentagram_model_spec goldenConj_sq modelPentagon_eq_neg rfl
    iteratedPentagramNeg_apply

/-- `normPentagonPos` admits a doubly iterated pentagram image homothetic to itself. -/
theorem exists_iterated_pentagram_homothetic_normPentagonPos :
    ∃ Q R, IsPentagramImage normPentagonPos Q ∧ IsPentagramImage Q R ∧
      IsHomothetic R normPentagonPos :=
  ⟨pentagramPos, iteratedPentagramPos, iterated_pentagram_normPentagonPos_spec.1,
    iterated_pentagram_normPentagonPos_spec.2.1, iterated_pentagram_normPentagonPos_spec.2.2.1⟩

/-- `normPentagonNeg` admits a doubly iterated pentagram image homothetic to itself. -/
theorem exists_iterated_pentagram_homothetic_normPentagonNeg :
    ∃ Q R, IsPentagramImage normPentagonNeg Q ∧ IsPentagramImage Q R ∧
      IsHomothetic R normPentagonNeg :=
  ⟨pentagramNeg, iteratedPentagramNeg, iterated_pentagram_normPentagonNeg_spec.1,
    iterated_pentagram_normPentagonNeg_spec.2.1, iterated_pentagram_normPentagonNeg_spec.2.2.1⟩

private lemma exists_homothetic_of_affineImage {X Y : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hXY : IsAffineImagePoly X Y)
    (hY : ∃ Q R, IsPentagramImage Y Q ∧ IsPentagramImage Q R ∧ IsHomothetic R Y) :
    ∃ Q R, IsPentagramImage X Q ∧ IsPentagramImage Q R ∧ IsHomothetic R X := by
  obtain ⟨e, rfl⟩ := (isAffineImagePoly_iff _ _).1 hXY; obtain ⟨Q, R, hQ, hR, hHom⟩ := hY
  exact ⟨Q.map e, R.map e, (isPentagramImage_map_affineEquiv_iff e).2 hQ,
    (isPentagramImage_map_affineEquiv_iff e).2 hR, (isHomothetic_map_affineEquiv_iff e).2 hHom⟩

/-- `regularPentagon` admits a doubly iterated pentagram image homothetic to itself. -/
theorem exists_iterated_pentagram_homothetic_regularPentagon :
    ∃ Q R, IsPentagramImage regularPentagon Q ∧ IsPentagramImage Q R ∧
      IsHomothetic R regularPentagon :=
  exists_homothetic_of_affineImage isAffineImagePoly_normPentagonPos_regularPentagon.symm
    exists_iterated_pentagram_homothetic_normPentagonPos

/-- `regularPentagram` admits a doubly iterated pentagram image homothetic to itself. -/
theorem exists_iterated_pentagram_homothetic_regularPentagram :
    ∃ Q R, IsPentagramImage regularPentagram Q ∧ IsPentagramImage Q R ∧
      IsHomothetic R regularPentagram :=
  exists_homothetic_of_affineImage isAffineImagePoly_normPentagonNeg_regularPentagram.symm
    exists_iterated_pentagram_homothetic_normPentagonNeg

/-! ### 3. Normalized Classification and Affine Rigidity -/

private lemma sub_mul_eq_of_mem_joinLine {a b p : EuclideanSpace ℝ (Fin 2)}
    (h : toProj2 p ∈ Projectivization.joinLine (toProj2 a) (toProj2 b)) :
    (b 0 - a 0) * (p 1 - a 1) = (b 1 - a 1) * (p 0 - a 0) := by
  by_cases hab : a = b
  · subst hab; ring
  · rw [mem_joinLine_toProj2_iff_collinear hab, collinear_iff_det_eq_zero, det_homVec2_eq] at h
    linarith

private lemma diag_parallel_of_iterated {X Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : NoThreeCollinearPoly X) (hR : IsPentagramImage Q R)
    {c : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hc : c ≠ 0)
    (hRX : ∀ i : Fin 5, R i = c • X i + v) (j : Fin 5) :
    Q (j + 2) ≠ Q (j + 4) ∧
      (Q (j + 4) 0 - Q (j + 2) 0) * (X (j + 1) 1 - X j 1) =
        (Q (j + 4) 1 - Q (j + 2) 1) * (X (j + 1) 0 - X j 0) ∧
      (Q (j + 4) 0 - Q (j + 2) 0) * (R j 1 - Q (j + 2) 1) =
        (Q (j + 4) 1 - Q (j + 2) 1) * (R j 0 - Q (j + 2) 0) := by
  have hj12 : j + 1 + 1 = j + 2 := by decide +revert
  have hj14 : j + 1 + 3 = j + 4 := by decide +revert
  have hj_ne : j ≠ j + 1 := by decide +revert
  have hm1 := ((isPentagramImage_iff _ _).1 hR j).2
  have hm2 : toProj2 (R (j + 1)) ∈
      Projectivization.joinLine (toProj2 (Q (j + 2))) (toProj2 (Q (j + 4))) := by
    simpa only [hj12, hj14] using ((isPentagramImage_iff _ _).1 hR (j + 1)).1
  have hQne : Q (j + 2) ≠ Q (j + 4) := fun hQe ↦ by
    rw [hQe, mem_joinLine_toProj2_self_iff] at hm1 hm2
    have hRe : c • X j + v = c • X (j + 1) + v := by rw [← hRX j, ← hRX (j + 1), hm1, hm2]
    have hsmul : c • (X j - X (j + 1)) = 0 := by
      rw [smul_sub]; exact sub_eq_zero.2 (add_right_cancel hRe)
    exact (smul_eq_zero.1 hsmul).elim hc (fun hs ↦ hX.injective.ne hj_ne (sub_eq_zero.1 hs))
  have he1 := sub_mul_eq_of_mem_joinLine hm1; have he2 := sub_mul_eq_of_mem_joinLine hm2
  have he1' : (Q (j + 4) 0 - Q (j + 2) 0) * (R j 1 - Q (j + 2) 1) =
      (Q (j + 4) 1 - Q (j + 2) 1) * (R j 0 - Q (j + 2) 0) := by linear_combination -he1
  have hdiff : (Q (j + 4) 0 - Q (j + 2) 0) * (R (j + 1) 1 - R j 1) =
      (Q (j + 4) 1 - Q (j + 2) 1) * (R (j + 1) 0 - R j 0) := by linear_combination he2 - he1'
  have hd (k : Fin 2) : R (j + 1) k - R j k = c * (X (j + 1) k - X j k) := by
    simp only [hRX, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hd 0, hd 1] at hdiff
  exact ⟨hQne, mul_left_cancel₀ hc (by linear_combination hdiff), he1'⟩

private lemma det_ne_zero_of_noThreeCollinear {X : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : NoThreeCollinearPoly X) {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (X j 0 - X i 0) * (X k 1 - X i 1) - (X j 1 - X i 1) * (X k 0 - X i 0) ≠ 0 := by
  have hnc := (noThreeCollinearPoly_iff X).1 hX i j k hij hik hjk
  rwa [collinear_iff_det_eq_zero, det_homVec2_eq] at hnc

private lemma vec3_eq_smul_homVec2 {u : Fin 3 → ℝ} {p : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h0 : u 0 = s * p 0) (h1 : u 1 = s * p 1) (h2 : u 2 = s) : u = s • homVec2 p := by
  rw [vec3_ext_iff]; simp only [homVec2_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one]
  exact ⟨h0, h1, h2⟩

private lemma homPointP3_eq_smul {x y : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : (2 - x - 2 * y) * p 0 = (1 - y) * x) (h1 : (2 - x - 2 * y) * p 1 = (1 - x) * (1 - y)) :
    homPointP3 x y = (x * (2 - x - 2 * y)) • homVec2 p :=
  vec3_eq_smul_homVec2
    (by simp only [homPointP3, Matrix.cons_val_zero]; linear_combination -x * h0)
    (by simp only [homPointP3, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination -x * h1)
    (by simp only [homPointP3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring)

private lemma homPointP4_eq_smul {x y : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : (2 - 2 * x - y) * p 0 = (1 - x) * (1 - y)) (h1 : (2 - 2 * x - y) * p 1 = (1 - x) * y) :
    homPointP4 x y = (y * (2 - 2 * x - y)) • homVec2 p :=
  vec3_eq_smul_homVec2
    (by simp only [homPointP4, Matrix.cons_val_zero]; linear_combination -y * h0)
    (by simp only [homPointP4, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination -y * h1)
    (by simp only [homPointP4, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring)

private lemma det_smul_homVec2 {a b c : EuclideanSpace ℝ (Fin 2)} {sa sb sc : ℝ}
    {ua ub uc : Fin 3 → ℝ}
    (ha : ua = sa • homVec2 a) (hb : ub = sb • homVec2 b) (hc : uc = sc • homVec2 c) :
    Matrix.det (Matrix.of ![ua, ub, uc]) =
      sa * sb * sc * Matrix.det (Matrix.of ![homVec2 a, homVec2 b, homVec2 c]) := by
  subst ha hb hc; simp [Matrix.det_fin_three, homVec2_def]; ring

private lemma det_cross_homVec2_homLineInf
    {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)} {s₁ t₁ s₂ t₂ : ℝ} {u₁ v₁ u₂ v₂ : Fin 3 → ℝ}
    (hu₁ : u₁ = s₁ • homVec2 a₁) (hv₁ : v₁ = t₁ • homVec2 b₁)
    (hu₂ : u₂ = s₂ • homVec2 a₂) (hv₂ : v₂ = t₂ • homVec2 b₂) :
    Matrix.det (Matrix.of ![u₁ ⨯₃ v₁, u₂ ⨯₃ v₂, homLineInf]) =
      s₁ * t₁ * s₂ * t₂ *
        ((b₁ 0 - a₁ 0) * (b₂ 1 - a₂ 1) - (b₁ 1 - a₁ 1) * (b₂ 0 - a₂ 0)) := by
  subst hu₁ hv₁ hu₂ hv₂; simp [Matrix.det_fin_three, cross_apply, homVec2_def, homLineInf]; ring

private lemma normalized_Q_and_ne {X Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : NoThreeCollinearPoly X) (h0 : X 0 = !₂[0, 0]) (h1 : X 1 = !₂[1, 0]) (h4 : X 4 = !₂[0, 1])
    (hQ : IsPentagramImage X Q) (hR : IsPentagramImage Q R)
    {c : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hc : c ≠ 0) (hRX : ∀ i : Fin 5, R i = c • X i + v) :
    let x := v 0; let y := v 1
    x ≠ 0 ∧ y ≠ 0 ∧ 1 - x ≠ 0 ∧ 1 - y ≠ 0 ∧ x + y - 1 ≠ 0 ∧
      X 3 0 ≠ 0 ∧ X 2 1 ≠ 0 ∧ Q 1 0 = x ∧ Q 4 1 = y ∧ Q 2 0 = 1 - y ∧ Q 2 1 = y ∧
      X 3 0 * y = X 3 1 * (1 - y) ∧ X 2 0 * (1 - x) = X 2 1 * x := by
  intro x y
  have hQ' := (isPentagramImage_iff _ _).1 hQ; have hR' := (isPentagramImage_iff _ _).1 hR
  have ⟨hX00, hX01, hX10, hX11, hX40, hX41⟩ :
      X 0 0 = 0 ∧ X 0 1 = 0 ∧ X 1 0 = 1 ∧ X 1 1 = 0 ∧ X 4 0 = 0 ∧ X 4 1 = 1 :=
    ⟨by rw [h0]; rfl, by rw [h0]; rfl, by rw [h1]; rfl, by rw [h1]; rfl,
      by rw [h4]; rfl, by rw [h4]; rfl⟩
  have hR00 : R 0 0 = x := by
    simp only [hRX 0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hX00, mul_zero, zero_add, x]
  have hR01 : R 0 1 = y := by
    simp only [hRX 0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hX01, mul_zero, zero_add, y]
  obtain ⟨hQ24_ne, hpar0, hline0⟩ := diag_parallel_of_iterated hX hR hc hRX 0
  simp only [Fin.zero_add, hX10, hX11, hX00, hX01, hR00, hR01] at hQ24_ne hpar0 hline0
  have hQ42_1 : Q 4 1 = Q 2 1 := by linear_combination -hpar0
  have hQ42_0_ne : Q 4 0 - Q 2 0 ≠ 0 := fun hz ↦
    hQ24_ne (PiLp.ext_iff.2 (Fin.forall_fin_two.2 ⟨(sub_eq_zero.1 hz).symm, hQ42_1.symm⟩))
  have hQ21 : Q 2 1 = y := sub_eq_zero.1 <| mul_left_cancel₀ hQ42_0_ne <| by
    linear_combination -hline0 - (x - Q 2 0) * hQ42_1
  have hQ41 : Q 4 1 = y := hQ42_1.trans hQ21
  obtain ⟨hQ13_ne, hpar4, _⟩ := diag_parallel_of_iterated hX hR hc hRX 4
  simp only [Fin.reduceAdd, hX00, hX01, hX40, hX41] at hQ13_ne hpar4
  have hQ31_0 : Q 3 0 = Q 1 0 := by linear_combination -hpar4
  have hQ31_1_ne : Q 3 1 - Q 1 1 ≠ 0 := fun hz ↦
    hQ13_ne (PiLp.ext_iff.2 (Fin.forall_fin_two.2 ⟨hQ31_0.symm, (sub_eq_zero.1 hz).symm⟩))
  have hR0_Q13 := sub_mul_eq_of_mem_joinLine (hR' 0).1
  simp only [Fin.zero_add, hR00, hR01] at hR0_Q13
  have hQ10 : Q 1 0 = x := sub_eq_zero.1 <| mul_left_cancel₀ hQ31_1_ne <| by
    linear_combination hR0_Q13 - (y - Q 1 1) * hQ31_0
  have hQ30 : Q 3 0 = x := hQ31_0.trans hQ10
  have hQ20 : Q 2 0 = 1 - y := by
    have h := sub_mul_eq_of_mem_joinLine (hQ' 2).2
    simp only [Fin.reduceAdd, hX10, hX11, hX40, hX41, hQ21] at h; linear_combination -h
  have hQ31 : Q 3 1 = 1 - x := by
    have h := sub_mul_eq_of_mem_joinLine (hQ' 3).1
    simp only [Fin.reduceAdd, hX10, hX11, hX40, hX41, hQ30] at h; linear_combination h
  have hX31_ne : X 3 1 ≠ 0 := fun hz ↦ det_ne_zero_of_noThreeCollinear hX (i := 0) (j := 1)
    (k := 3) (by decide) (by decide) (by decide) (by rw [hX00, hX01, hX10, hX11, hz]; ring)
  have hX30_ne : X 3 0 ≠ 0 := fun hz ↦ det_ne_zero_of_noThreeCollinear hX (i := 0) (j := 4)
    (k := 3) (by decide) (by decide) (by decide) (by rw [hX00, hX01, hX40, hX41, hz]; ring)
  have hX21_ne : X 2 1 ≠ 0 := fun hz ↦ det_ne_zero_of_noThreeCollinear hX (i := 0) (j := 1)
    (k := 2) (by decide) (by decide) (by decide) (by rw [hX00, hX01, hX10, hX11, hz]; ring)
  have hX20_ne : X 2 0 ≠ 0 := fun hz ↦ det_ne_zero_of_noThreeCollinear hX (i := 0) (j := 4)
    (k := 2) (by decide) (by decide) (by decide) (by rw [hX00, hX01, hX40, hX41, hz]; ring)
  have hX023_ne : X 2 0 * X 3 1 - X 2 1 * X 3 0 ≠ 0 := fun hz ↦
    det_ne_zero_of_noThreeCollinear hX (i := 0) (j := 2) (k := 3)
      (by decide) (by decide) (by decide) (by rw [hX00, hX01]; linear_combination hz)
  have hX3_rel : X 3 0 * y = X 3 1 * (1 - y) := by
    have h := sub_mul_eq_of_mem_joinLine (hQ' 2).1
    simp only [Fin.reduceAdd, hX00, hX01, hQ20, hQ21] at h; linear_combination -h
  have hX2_rel : X 2 0 * (1 - x) = X 2 1 * x := by
    have h := sub_mul_eq_of_mem_joinLine (hQ' 3).2
    simp only [Fin.reduceAdd, hX00, hX01, hQ30, hQ31] at h; linear_combination -h
  have hy_ne : y ≠ 0 := fun hy ↦ hX31_ne (by linear_combination -hX3_rel + (X 3 0 + X 3 1) * hy)
  have h1y_ne : 1 - y ≠ 0 := fun h1y ↦
    hX30_ne (by linear_combination hX3_rel + (X 3 0 + X 3 1) * h1y)
  have hx_ne : x ≠ 0 := fun hx ↦ hX20_ne (by linear_combination hX2_rel + (X 2 0 + X 2 1) * hx)
  have h1x_ne : 1 - x ≠ 0 := fun h1x ↦
    hX21_ne (by linear_combination -hX2_rel + (X 2 0 + X 2 1) * h1x)
  have hxy1_ne : x + y - 1 ≠ 0 := fun hxy ↦ hX023_ne <|
    mul_right_cancel₀ (mul_ne_zero hx_ne hy_ne) <| by
      linear_combination X 3 1 * (1 - y) * hX2_rel - X 2 1 * x * hX3_rel + X 2 0 * X 3 1 * hxy
  exact ⟨hx_ne, hy_ne, h1x_ne, h1y_ne, hxy1_ne, hX30_ne, hX21_ne, hQ10, hQ41, hQ20, hQ21,
    hX3_rel, hX2_rel⟩

private lemma normalized_xy_relations {X Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : NoThreeCollinearPoly X) (h0 : X 0 = !₂[0, 0]) (h1 : X 1 = !₂[1, 0]) (h4 : X 4 = !₂[0, 1])
    (hQ : IsPentagramImage X Q) (hR : IsPentagramImage Q R)
    {c : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hc : c ≠ 0) (hRX : ∀ i : Fin 5, R i = c • X i + v) :
    let x := v 0; let y := v 1
    x ≠ 0 ∧ y ≠ 0 ∧ 1 - x ≠ 0 ∧ 1 - y ≠ 0 ∧ x + y - 1 ≠ 0 ∧
      Q 1 0 = x ∧ Q 4 1 = y ∧ Q 2 0 = 1 - y ∧ Q 2 1 = y ∧
      (1 - y) * Q 1 1 = x * y ∧ (1 - x) * Q 4 0 = x * y ∧
      (2 - x - 2 * y) * X 2 0 = (1 - y) * x ∧ (2 - x - 2 * y) * X 2 1 = (1 - x) * (1 - y) ∧
      (2 - 2 * x - y) * X 3 0 = (1 - x) * (1 - y) ∧ (2 - 2 * x - y) * X 3 1 = (1 - x) * y := by
  intro x y
  obtain ⟨hx_ne, hy_ne, h1x_ne, h1y_ne, hxy1_ne, hX30_ne, hX21_ne, hQ10, hQ41, hQ20, hQ21,
    hX3_rel, hX2_rel⟩ := normalized_Q_and_ne hX h0 h1 h4 hQ hR hc hRX
  have hQ' := (isPentagramImage_iff _ _).1 hQ
  have ⟨hX00, hX01, hX10, hX11, hX40, hX41⟩ :
      X 0 0 = 0 ∧ X 0 1 = 0 ∧ X 1 0 = 1 ∧ X 1 1 = 0 ∧ X 4 0 = 0 ∧ X 4 1 = 1 :=
    ⟨by rw [h0]; rfl, by rw [h0]; rfl, by rw [h1]; rfl, by rw [h1]; rfl,
      by rw [h4]; rfl, by rw [h4]; rfl⟩
  have hQ11_rel : (1 - y) * Q 1 1 = x * y := mul_left_cancel₀ hX30_ne <| by
    have h := sub_mul_eq_of_mem_joinLine (hQ' 1).2
    simp only [Fin.reduceAdd, hX00, hX01, hQ10] at h; linear_combination (1 - y) * h - x * hX3_rel
  have hQ40_rel : (1 - x) * Q 4 0 = x * y := mul_left_cancel₀ hX21_ne <| by
    have h := sub_mul_eq_of_mem_joinLine (hQ' 4).1
    simp only [Fin.reduceAdd, hX00, hX01, hQ41] at h; linear_combination -(1 - x) * h + y * hX2_rel
  have hX30_rel : (2 - 2 * x - y) * X 3 0 = (1 - x) * (1 - y) := mul_left_cancel₀ hy_ne <| by
    have h := sub_mul_eq_of_mem_joinLine (hQ' 4).2
    simp only [Fin.reduceAdd, hX10, hX11, hQ41] at h
    linear_combination -(1 - x) * (1 - y) * h +
      (1 - x - (1 - x) * Q 4 0) * hX3_rel + X 3 0 * y * hQ40_rel
  have hX31_rel : (2 - 2 * x - y) * X 3 1 = (1 - x) * y := mul_left_cancel₀ h1y_ne <| by
    linear_combination -(2 - 2 * x - y) * hX3_rel + y * hX30_rel
  have hX21_rel : (2 - x - 2 * y) * X 2 1 = (1 - x) * (1 - y) := mul_left_cancel₀ hx_ne <| by
    have h := sub_mul_eq_of_mem_joinLine (hQ' 1).1
    simp only [Fin.reduceAdd, hX40, hX41, hQ10] at h
    linear_combination (1 - x) * (1 - y) * h -
      (1 - y - (1 - y) * Q 1 1) * hX2_rel + X 2 1 * x * hQ11_rel
  have hX20_rel : (2 - x - 2 * y) * X 2 0 = (1 - y) * x := mul_left_cancel₀ h1x_ne <| by
    linear_combination (2 - x - 2 * y) * hX2_rel + x * hX21_rel
  exact ⟨hx_ne, hy_ne, h1x_ne, h1y_ne, hxy1_ne, hQ10, hQ41, hQ20, hQ21, hQ11_rel, hQ40_rel,
    hX20_rel, hX21_rel, hX30_rel, hX31_rel⟩

private lemma normalized_symmetry_and_coords {X Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : NoThreeCollinearPoly X) (h0 : X 0 = !₂[0, 0]) (h1 : X 1 = !₂[1, 0]) (h4 : X 4 = !₂[0, 1])
    (hQ : IsPentagramImage X Q) (hR : IsPentagramImage Q R)
    {c : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hc : c ≠ 0) (hRX : ∀ i : Fin 5, R i = c • X i + v) :
    ∃ x : ℝ, x ≠ 0 ∧ 1 - x ≠ 0 ∧ 1 - 2 * x ≠ 0 ∧ 2 - 3 * x ≠ 0 ∧ Q 2 = !₂[1 - x, x] ∧
      homBasisP5 = (1 : ℝ) • homVec2 (X 4) ∧
      (2 - 3 * x) * X 2 0 = (1 - x) * x ∧ (2 - 3 * x) * X 2 1 = (1 - x) ^ 2 ∧
      (2 - 3 * x) * X 3 0 = (1 - x) ^ 2 ∧ (2 - 3 * x) * X 3 1 = (1 - x) * x := by
  obtain ⟨hx_ne, hy_ne, h1x_ne, h1y_ne, hxy1_ne, hQ10, hQ41, hQ20, hQ21, hQ11_rel, hQ40_rel,
    hX20_rel, hX21_rel, hX30_rel, hX31_rel⟩ :=
      normalized_xy_relations hX h0 h1 h4 hQ hR hc hRX
  set x : ℝ := v 0; set y : ℝ := v 1
  have hd3_ne : 2 - 2 * x - y ≠ 0 := fun hd ↦
    mul_ne_zero h1x_ne h1y_ne (by rw [hd, zero_mul] at hX30_rel; exact hX30_rel.symm)
  have hd2_ne : 2 - x - 2 * y ≠ 0 := fun hd ↦
    mul_ne_zero h1x_ne h1y_ne (by rw [hd, zero_mul] at hX21_rel; exact hX21_rel.symm)
  have hhomP5 : homBasisP5 = (1 : ℝ) • homVec2 (X 4) :=
    vec3_eq_smul_homVec2 (by rw [h4]; simp [homBasisP5]) (by rw [h4]; simp [homBasisP5]) rfl
  have hhomP3 := homPointP3_eq_smul hX20_rel hX21_rel
  have hhomP4 := homPointP4_eq_smul hX30_rel hX31_rel
  have hhomQ2 : homPointQ2 x y = (1 - y) • homVec2 (Q 1) :=
    vec3_eq_smul_homVec2 (by simp only [homPointQ2, Matrix.cons_val_zero, hQ10]; ring)
      (by simp only [homPointQ2, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hQ11_rel.symm)
      rfl
  have hhomQ5 : homPointQ5 x y = (1 - x) • homVec2 (Q 4) :=
    vec3_eq_smul_homVec2 (by simp only [homPointQ5, Matrix.cons_val_zero]; exact hQ40_rel.symm)
      (by simp only [homPointQ5, Matrix.cons_val_one, Matrix.cons_val_zero, hQ41]; ring) rfl
  have h12x_ne : 1 - 2 * x ≠ 0 := by
    have hnc := (noThreeCollinearPoly_iff X).1 hX 2 3 4 (by decide) (by decide) (by decide)
    rw [collinear_iff_det_eq_zero] at hnc
    have hdet := det_smul_homVec2 hhomP3 hhomP4 hhomP5; rw [sec5_det_p3_p4_p5] at hdet
    intro h0'; rw [h0'] at hdet; simp only [mul_zero, zero_mul, mul_one] at hdet
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx_ne hd2_ne) (mul_ne_zero hy_ne hd3_ne)) hnc
      hdet.symm
  obtain ⟨_, hpar2, _⟩ := diag_parallel_of_iterated hX hR hc hRX 2
  simp only [Fin.reduceAdd] at hpar2
  have hdetL : Matrix.det (Matrix.of ![homPointQ2 x y ⨯₃ homPointQ5 x y,
      homPointP3 x y ⨯₃ homPointP4 x y, homLineInf]) = 0 := by
    rw [det_cross_homVec2_homLineInf hhomQ2 hhomQ5 hhomP3 hhomP4,
      show (Q 4 0 - Q 1 0) * (X 3 1 - X 2 1) - (Q 4 1 - Q 1 1) * (X 3 0 - X 2 0) = 0 by
        linear_combination -hpar2, mul_zero]
  rw [sec5_det_l1_l2_linf] at hdetL
  have hprod_ne : 2 * x * y * (x - 1) * (y - 1) * (x + y - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx_ne) hy_ne)
      (fun hz : x - 1 = 0 ↦ h1x_ne (by linear_combination -hz)))
      (fun hz : y - 1 = 0 ↦ h1y_ne (by linear_combination -hz))) (pow_ne_zero 2 hxy1_ne)
  have hxy_eq : x = y := sub_eq_zero.1 <| mul_right_cancel₀ hprod_ne (by linear_combination hdetL)
  rw [← hxy_eq] at hd3_ne hQ20 hQ21 hX20_rel hX21_rel hX30_rel hX31_rel
  exact ⟨x, hx_ne, h1x_ne, h12x_ne, by rwa [show 2 - 2 * x - x = 2 - 3 * x by ring] at hd3_ne,
    PiLp.ext_iff.2 (Fin.forall_fin_two.2 ⟨hQ20, hQ21⟩), hhomP5,
    by linear_combination hX20_rel, by linear_combination hX21_rel,
    by linear_combination hX30_rel, by linear_combination hX31_rel⟩

/-- Any non-degenerate pentagon `X` normalized at `X 0 = (0, 0)`, `X 1 = (1, 0)`, `X 4 = (0, 1)`
whose doubly iterated pentagram image is homothetic to `X` equals `normPentagonPos` or
`normPentagonNeg`. -/
theorem eq_normPentagonPos_or_normPentagonNeg_of_normalized
    {X Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5} (hX : NoThreeCollinearPoly X)
    (h0 : X 0 = !₂[0, 0]) (h1 : X 1 = !₂[1, 0]) (h4 : X 4 = !₂[0, 1])
    (hQ : IsPentagramImage X Q) (hR : IsPentagramImage Q R) (hHom : IsHomothetic R X) :
    X = normPentagonPos ∨ X = normPentagonNeg := by
  obtain ⟨c, v, hc, hRX⟩ := (isHomothetic_iff _ _).1 hHom
  obtain ⟨x, hx_ne, h1x_ne, h12x_ne, hd_eq, hQ2, hhomP5, hX20_x, hX21_x, hX30_x, hX31_x⟩ :=
    normalized_symmetry_and_coords hX h0 h1 h4 hQ hR hc hRX
  have hQ' := (isPentagramImage_iff _ _).1 hQ
  have hQ0_13 := sub_mul_eq_of_mem_joinLine (hQ' 0).1
  rw [show (0 : Fin 5) + 1 = 1 from rfl, show (0 : Fin 5) + 3 = 3 from rfl,
    show X 1 0 = 1 by rw [h1]; rfl, show X 1 1 = 0 by rw [h1]; rfl] at hQ0_13
  have hQ0_42 := sub_mul_eq_of_mem_joinLine (hQ' 0).2
  rw [show (0 : Fin 5) + 2 = 2 from rfl, show (0 : Fin 5) + 4 = 4 from rfl,
    show X 4 0 = 0 by rw [h4]; rfl, show X 4 1 = 1 by rw [h4]; rfl] at hQ0_42
  have hQ0_eq1 : (x ^ 2 + x - 1) * Q 0 1 - (1 - x) * x * Q 0 0 = -(1 - x) * x := by
    linear_combination (2 - 3 * x) * hQ0_13 - Q 0 1 * hX30_x + (Q 0 0 - 1) * hX31_x
  have hQ0_eq2 : (x ^ 2 + x - 1) * Q 0 0 - (1 - x) * x * Q 0 1 = -(1 - x) * x := by
    linear_combination -(2 - 3 * x) * hQ0_42 - Q 0 0 * hX21_x + (Q 0 1 - 1) * hX20_x
  have hQ01_eq_00 : Q 0 1 = Q 0 0 := sub_eq_zero.1 <|
    mul_left_cancel₀ (fun hz : 2 * x - 1 = 0 ↦ h12x_ne (by linear_combination -hz)) <| by
      linear_combination hQ0_eq1 - hQ0_eq2
  have hQ00_rel : (2 * x ^ 2 - 1) * Q 0 0 = (x - 1) * x := by
    linear_combination hQ0_eq2 + (1 - x) * x * hQ01_eq_00
  have hhomQ1 : homPointQ1 x = (2 * x ^ 2 - 1) • homVec2 (Q 0) :=
    vec3_eq_smul_homVec2 hQ00_rel.symm (by rw [hQ01_eq_00]; exact hQ00_rel.symm) rfl
  have hhomQ3 : homPointQ3 x = (1 : ℝ) • homVec2 (Q 2) :=
    vec3_eq_smul_homVec2 (by rw [hQ2]; simp [homPointQ3]) (by rw [hQ2]; simp [homPointQ3]) rfl
  have hhomP4_x : homPointP4 x x = (x * (2 - 3 * x)) • homVec2 (X 3) := by
    rw [show 2 - 3 * x = 2 - 2 * x - x by ring]
    exact homPointP4_eq_smul (by linear_combination hX30_x) (by linear_combination hX31_x)
  obtain ⟨_, hpar3, _⟩ := diag_parallel_of_iterated hX hR hc hRX 3
  simp only [Fin.reduceAdd] at hpar3
  have hdetG : Matrix.det (Matrix.of ![homPointQ3 x ⨯₃ homPointQ1 x,
      homBasisP5 ⨯₃ homPointP4 x x, homLineInf]) = 0 := by
    rw [det_cross_homVec2_homLineInf hhomQ3 hhomQ1 hhomP5 hhomP4_x,
      show (Q 0 0 - Q 2 0) * (X 3 1 - X 4 1) - (Q 0 1 - Q 2 1) * (X 3 0 - X 4 0) = 0 by
        linear_combination hpar3, mul_zero]
  rw [sec5_det_g1_g2_linf] at hdetG
  have hquad : x ^ 2 + x - 1 = 0 :=
    (mul_eq_zero.1 hdetG).resolve_left <| mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hx_ne) (fun hz ↦ h1x_ne (by linear_combination -hz)))
      (fun hz ↦ h12x_ne (by linear_combination -hz))
  have hfac : (x - (Real.goldenRatio - 1)) * (x - (Real.goldenConj - 1)) = 0 := by
    have hsum : Real.goldenRatio + Real.goldenConj = 1 := by
      rw [Real.goldenRatio, Real.goldenConj]; ring
    have hmul : Real.goldenRatio * Real.goldenConj = -1 := by
      rw [mul_comm]; exact Real.goldenConj_mul_goldenRatio
    linear_combination hquad + (x - 1) * hsum + hmul
  have mk_eq {t : ℝ} (ht : t ^ 2 = t + 1) (hxt : x = t - 1) : X = modelPentagon t := by
    have h20 : X 2 0 = t := mul_left_cancel₀ hd_eq <| by
      linear_combination hX20_x + (2 * t - x + 2) * hxt + 2 * ht
    have h21 : X 2 1 = 1 := mul_left_cancel₀ hd_eq <| by linear_combination hX21_x + hquad
    have h30 : X 3 0 = 1 := mul_left_cancel₀ hd_eq <| by linear_combination hX30_x + hquad
    have h31 : X 3 1 = t := mul_left_cancel₀ hd_eq <| by
      linear_combination hX31_x + (2 * t - x + 2) * hxt + 2 * ht
    rw [Polygon.ext_iff, forall_fin5]
    exact ⟨h0, h1, PiLp.ext_iff.2 (Fin.forall_fin_two.2 ⟨h20, h21⟩),
      PiLp.ext_iff.2 (Fin.forall_fin_two.2 ⟨h30, h31⟩), h4⟩
  rcases mul_eq_zero.1 hfac with hxpos | hxneg
  · exact Or.inl (modelPentagon_eq_pos ▸ mk_eq Real.goldenRatio_sq (sub_eq_zero.1 hxpos))
  · exact Or.inr (modelPentagon_eq_neg ▸ mk_eq goldenConj_sq (sub_eq_zero.1 hxneg))

/-- Any planar pentagon `X` with no three collinear vertices whose doubly iterated pentagram map
image is homothetic to `X` is an affine image of either `regularPentagon` or `regularPentagram`. -/
theorem pentagon_affineImage_of_iterated_pentagram_homothetic
    {X Q R : Polygon (EuclideanSpace ℝ (Fin 2)) 5}
    (hX : NoThreeCollinearPoly X) (hQ : IsPentagramImage X Q) (hR : IsPentagramImage Q R)
    (hHom : IsHomothetic R X) :
    IsAffineImagePoly X regularPentagon ∨ IsAffineImagePoly X regularPentagram := by
  have hd : (X 1 - X 0) 0 * (X 4 - X 0) 1 - (X 1 - X 0) 1 * (X 4 - X 0) 0 ≠ 0 :=
    det_ne_zero_of_noThreeCollinear hX (i := 0) (j := 1) (k := 4)
      (by decide) (by decide) (by decide)
  set e := basis2AffineEquiv (X 0) (X 1 - X 0) (X 4 - X 0) hd
  have he0 : e !₂[0, 0] = X 0 := by simp [e]
  have he1 : e !₂[1, 0] = X 1 := by simp [e]
  have he4 : e !₂[0, 1] = X 4 := by simp [e]
  have hXX' : IsAffineImagePoly X (X.map e.symm) :=
    (isAffineImagePoly_iff _ _).2 ⟨e, by rw [Polygon.ext_iff]; intro i; simp⟩
  rcases eq_normPentagonPos_or_normPentagonNeg_of_normalized
    ((noThreeCollinearPoly_map_iff e.symm).2 hX)
    (by simp [← he0]) (by simp [← he1]) (by simp [← he4])
    ((isPentagramImage_map_affineEquiv_iff e.symm).2 hQ)
    ((isPentagramImage_map_affineEquiv_iff e.symm).2 hR)
    ((isHomothetic_map_affineEquiv_iff e.symm).2 hHom) with hpos | hneg
  · rw [hpos] at hXX'; exact Or.inl (hXX'.trans isAffineImagePoly_normPentagonPos_regularPentagon)
  · rw [hneg] at hXX'; exact Or.inr (hXX'.trans isAffineImagePoly_normPentagonNeg_regularPentagram)

end Papers.arxiv_2603_19827

end
