module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic

/-!
# Helper Operators and Monomial Bounds for the 2D Counterexample

Provides explicit `2 × 2` continuous linear operators (`coord2`, `toLp2CLM`, `mat2CLM`) on
`EuclideanSpace ℝ (Fin 2)` together with exact inverse formulas (`mat2CLM_inverse`), Euclidean norm
bounds (`norm_sq_euclidean2`, `abs_coord_le_norm2`, `norm_toLp2_le_abs_add`), and
triangle-inequality bounds for two-variable monomials (`term_abs_le`, `term_abs_le_pos`,
`term_abs_le_neg`, `abs_sub_le'`, `abs_add3_le`, `abs_add4_le`, `abs_add5_le`, `abs_add6_le`,
`abs_add7_le`).
-/

@[expose] public section

namespace Papers.arxiv_2601_15323

noncomputable section

/-- Coordinate projection `x ↦ x i` on `EuclideanSpace ℝ (Fin 2)` as a continuous linear form. -/
def coord2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of `coord2`. -/
lemma coord2_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : coord2 i x = x i := rfl

/-- Canonical linear equivalence `WithLp.toLp 2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
def toLp2CLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Explicit `2 × 2` matrix operator `[[a, b], [c, d]]` on `EuclideanSpace ℝ (Fin 2)`. -/
def mat2CLM (a b c d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Evaluation of `mat2CLM`. -/
lemma mat2CLM_apply (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    mat2CLM a b c d v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1] := rfl

/-- Identity matrix representation `mat2CLM 1 0 0 1 = 1`. -/
lemma mat2CLM_id :
    mat2CLM 1 0 0 1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;> simp [mat2CLM_apply]

/-- Addition of `2 × 2` matrix operators. -/
lemma mat2CLM_add (a b c d a' b' c' d' : ℝ) :
    mat2CLM a b c d + mat2CLM a' b' c' d' = mat2CLM (a + a') (b + b') (c + c') (d + d') := by
  ext v i; fin_cases i <;> simp [mat2CLM_apply] <;> ring

/-- Subtraction of `2 × 2` matrix operators. -/
lemma mat2CLM_sub (a b c d a' b' c' d' : ℝ) :
    mat2CLM a b c d - mat2CLM a' b' c' d' = mat2CLM (a - a') (b - b') (c - c') (d - d') := by
  ext v i; fin_cases i <;> simp [mat2CLM_apply] <;> ring

/-- Scalar multiplication of a `2 × 2` matrix operator. -/
lemma mat2CLM_smul (r a b c d : ℝ) :
    r • mat2CLM a b c d = mat2CLM (r * a) (r * b) (r * c) (r * d) := by
  ext v i; fin_cases i <;> simp [mat2CLM_apply] <;> ring

/-- Composition of `2 × 2` matrix operators. -/
lemma mat2CLM_comp (a b c d a' b' c' d' : ℝ) :
    (mat2CLM a b c d).comp (mat2CLM a' b' c' d') =
      mat2CLM (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext v i; fin_cases i <;> simp [mat2CLM_apply] <;> ring

/-- Closed-form inverse of an invertible `2 × 2` matrix operator. -/
lemma mat2CLM_inverse {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (mat2CLM a b c d).inverse =
      mat2CLM (d / (a * d - b * c)) (-b / (a * d - b * c))
        (-c / (a * d - b * c)) (a / (a * d - b * c)) := by
  have hd : ∀ x y : ℝ, x * (y / (a * d - b * c)) = (x * y) / (a * d - b * c) :=
    fun x y ↦ (mul_div_assoc x y _).symm
  have hd' : ∀ x y : ℝ, (x / (a * d - b * c)) * y = (x * y) / (a * d - b * c) :=
    fun x y ↦ div_mul_eq_mul_div x _ y
  refine ContinuousLinearMap.inverse_eq ?_ ?_ <;>
    (rw [mat2CLM_comp, ← mat2CLM_id]; congr 1 <;>
      simp only [hd, hd', ← add_div] <;>
      first
      | (rw [show a * d + b * -c = a * d - b * c by ring, div_self hdet])
      | (rw [show c * -b + d * a = a * d - b * c by ring, div_self hdet])
      | (rw [show d * a + -b * c = a * d - b * c by ring, div_self hdet])
      | (rw [show -c * b + a * d = a * d - b * c by ring, div_self hdet])
      | (rw [show a * -b + b * a = 0 by ring, zero_div])
      | (rw [show c * d + d * -c = 0 by ring, zero_div])
      | (rw [show d * b + -b * d = 0 by ring, zero_div])
      | (rw [show (-c) * a + a * c = 0 by ring, zero_div]))

/-- Squared Euclidean norm in `EuclideanSpace ℝ (Fin 2)`. -/
lemma norm_sq_euclidean2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Coordinate bound `|x i| ≤ ‖x‖` in `EuclideanSpace ℝ (Fin 2)`. -/
lemma abs_coord_le_norm2 (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  have hsq := norm_sq_euclidean2 x
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;>
    nlinarith only [hsq, norm_nonneg x, sq_abs (x 0), sq_abs (x 1),
      sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Triangle upper bound `‖WithLp.toLp 2 ![a, b]‖ ≤ |a| + |b|`. -/
lemma norm_toLp2_le_abs_add (a b : ℝ) :
    ‖WithLp.toLp 2 ![a, b]‖ ≤ |a| + |b| := by
  have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_sq_euclidean2]; rfl
  nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![a, b]), abs_nonneg a, abs_nonneg b,
    sq_abs a, sq_abs b]

/-- Monomial bound `|c * u ^ i * v ^ j| ≤ |c| * r ^ d` for `|u|, |v| ≤ r ≤ 1` and `d ≤ i + j`. -/
lemma term_abs_le {c u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) (hr1 : r ≤ 1)
    (d i j : ℕ) (hd : d ≤ i + j) :
    |c * u ^ i * v ^ j| ≤ |c| * r ^ d := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg u) hu
  have h1 : |u ^ i * v ^ j| ≤ r ^ d := by
    rw [abs_mul, abs_pow, abs_pow]
    calc |u| ^ i * |v| ^ j ≤ r ^ i * r ^ j :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) hu i)
            (pow_le_pow_left₀ (abs_nonneg v) hv j) (pow_nonneg (abs_nonneg v) j) (pow_nonneg hr0 i)
      _ = r ^ (i + j) := (pow_add r i j).symm
      _ ≤ r ^ d := pow_le_pow_of_le_one hr0 hr1 hd
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

/-- Nonnegative-coefficient monomial bound. -/
lemma term_abs_le_pos {c u v r : ℝ} (hc : 0 ≤ c) (hu : |u| ≤ r) (hv : |v| ≤ r)
    (hr1 : r ≤ 1) (d i j : ℕ) (hd : d ≤ i + j) :
    |c * u ^ i * v ^ j| ≤ c * r ^ d := by
  simpa [abs_of_nonneg hc] using term_abs_le (c := c) hu hv hr1 d i j hd

/-- Negated-coefficient monomial bound. -/
lemma term_abs_le_neg {c u v r : ℝ} (hc : 0 ≤ c) (hu : |u| ≤ r) (hv : |v| ≤ r)
    (hr1 : r ≤ 1) (d i j : ℕ) (hd : d ≤ i + j) :
    |-c * u ^ i * v ^ j| ≤ c * r ^ d := by
  simpa [abs_neg, abs_of_nonneg hc] using term_abs_le (c := -c) hu hv hr1 d i j hd

/-- Triangle inequality `|a - b| ≤ |a| + |b|`. -/
lemma abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- Three-term triangle inequality. -/
lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

/-- Four-term triangle inequality. -/
lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add3_le a b c]

/-- Five-term triangle inequality. -/
lemma abs_add5_le (a b c d e : ℝ) : |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a + b + c + d) e, abs_add4_le a b c d]

/-- Six-term triangle inequality. -/
lemma abs_add6_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith [abs_add_le (a + b + c + d + e) f, abs_add5_le a b c d e]

/-- Seven-term triangle inequality. -/
lemma abs_add7_le (a b c d e f g : ℝ) :
    |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  linarith [abs_add_le (a + b + c + d + e + f) g, abs_add6_le a b c d e f]

end
end Papers.arxiv_2601_15323
