module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Hung Tran, "A Projection Identity for
   Simplices: Sharp Inequalities, Converse Results, and Affine Projections", arXiv:2609.01226
   (v1), https://arxiv.org/abs/2609.01226. Original paper copyright (c) 2026 Quang Hung Tran,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2609_01226.RightSimplexCases

/-!
# Vector Form of the Simplex Projection Identity

This module formalizes Section 7 ("The vector form") of Quang Hung Tran, *A Projection Identity for
Simplices: Sharp Inequalities, Converse Results, and Affine Projections* (`arXiv:2609.01226v1`).

Given `n ≥ 2` nonzero pairwise orthogonal vectors `u_0, ..., u_{n-1}` in a real inner product
space `V` with diagonal sum `v = ∑ j, u_j`, the orthogonal projection onto the line `ℝ ∙ v` maps
`u_i` to `(‖u_i‖ ^ 2 / ‖v‖ ^ 2) • v`. Specializing the right-simplex projection identity to this
diagonal line yields a one-parameter family of weighted norm-square identities and sharp norm-sum
inequalities parametrized by `t ∈ ℝ`, together with complete equality characterizations for `t = 0`
and `t ≠ 0`, explicit sharpness witnesses in `EuclideanSpace ℝ (Fin n)`, the `t = -1` difference
specialization, and an explicit bridge recovering the motivating line inequality on `ℝ^n`.

## Main declarations

* `Papers.«arxiv-2609.01226».inner_orthogonal_sum_eq_norm_sq`,
  `Papers.«arxiv-2609.01226».norm_sum_orthogonal_sq`,
  `Papers.«arxiv-2609.01226».norm_sum_orthogonal_pos`,
  `Papers.«arxiv-2609.01226».starProjection_span_sum_orthogonal`: inner product with `v = ∑ j, u_j`,
  Pythagorean identity `‖v‖ ^ 2 = ∑ i, ‖u_i‖ ^ 2`, positivity `0 < ‖v‖`, and orthogonal
  projection formula onto `ℝ ∙ v`.
* `Papers.«arxiv-2609.01226».sum_norm_starProjection_span_sum_add_smul_sq_div`,
  `Papers.«arxiv-2609.01226».vector_projection_identity`,
  `Papers.«arxiv-2609.01226».vector_projection_inequality`: normalized diagonal-projection
  identity, weighted vector identity, and sharp one-parameter vector inequality for all `t : ℝ`.
* `Papers.«arxiv-2609.01226».vector_projection_eq_at_zero`,
  `Papers.«arxiv-2609.01226».vector_projection_eq_of_norm_eq`,
  `Papers.«arxiv-2609.01226».vector_projection_eq_iff_of_ne_zero`,
  `Papers.«arxiv-2609.01226».vector_projection_sharp`: equality characterizations for `t = 0` and
  `t ≠ 0`, and sharpness in `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2609.01226».vector_projection_sub_identity`,
  `Papers.«arxiv-2609.01226».vector_projection_sub_inequality`,
  `Papers.«arxiv-2609.01226».vector_projection_sub_eq_iff`,
  `Papers.«arxiv-2609.01226».sum_norm_sub_starProjection_span_sum_le`,
  `Papers.«arxiv-2609.01226».vector_projection_sub_sharp`: `t = -1` difference identity, sharp
  inequality with constant `√(n - 1)`, equal-norm equality criterion, and sharpness.
* `Papers.«arxiv-2609.01226».vector_projection_eq_rightSimplex_line`,
  `Papers.«arxiv-2609.01226».vector_projection_sub_recovers_motivating`: bridge connecting Section 7
  to Section 3 (`rightSimplex_dist_sq_div_sum` at `λ = -t` and `rightSimplex_line_dist_sum_le`).

## Source correspondence

`projection_identity_simplices.tex` (Section 7, `\label{sec:vector}`,
`arXiv:2609.01226v1`):
* Projection onto `ℝ v` (lines 796–804) → `inner_orthogonal_sum_eq_norm_sq`,
  `norm_sum_orthogonal_sq`, `norm_sum_orthogonal_pos`, `starProjection_span_sum_orthogonal`.
* `\label{thm:vector}` (`\eqref{eq:vec1}`, `\eqref{eq:vec2}`, lines 808–855) →
  `sum_norm_starProjection_span_sum_add_smul_sq_div`, `vector_projection_identity`,
  `vector_projection_inequality`, `vector_projection_eq_at_zero`,
  `vector_projection_eq_of_norm_eq`, `vector_projection_eq_iff_of_ne_zero`,
  `vector_projection_sharp`.
* `\label{cor:vector}` (lines 857–876) → `vector_projection_sub_identity`,
  `vector_projection_sub_inequality`, `vector_projection_sub_eq_iff`,
  `sum_norm_sub_starProjection_span_sum_le`, `vector_projection_sub_sharp`,
  `vector_projection_eq_rightSimplex_line`, `vector_projection_sub_recovers_motivating`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace

private lemma lagrange_sum_sq {n : ℕ} (x y : Fin n → ℝ) :
    2 * ((∑ i, x i ^ 2) * (∑ j, y j ^ 2) - (∑ i, x i * y i) ^ 2) =
      ∑ i, ∑ j, (x i * y j - x j * y i) ^ 2 := by
  have expand (i j : Fin n) :
      (x i * y j - x j * y i) ^ 2 =
        x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2 - 2 * ((x i * y i) * (x j * y j)) := by
    ring
  simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma quadratic_coeff_pos {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    0 < (n : ℝ) * t ^ 2 + 2 * t + 1 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num
  · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hnt : 0 < ((n : ℝ) - 1) * t ^ 2 := mul_pos (by linarith) ht2
    have hsq : 0 ≤ (t + 1) ^ 2 := sq_nonneg (t + 1)
    linarith

section GeneralInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For pairwise orthogonal vectors `u_0, ..., u_{n-1}` in a real inner product space, the inner
product of `u_i` with the diagonal sum `∑ j, u_j` equals `‖u_i‖ ^ 2`. -/
theorem inner_orthogonal_sum_eq_norm_sq {n : ℕ} {u : Fin n → V}
    (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) (i : Fin n) :
    ⟪u i, ∑ j, u j⟫_ℝ = ‖u i‖ ^ 2 := by
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (u i)
  · intro j _ hji
    exact hu_orth hji.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Pythagorean identity for pairwise orthogonal vectors in a real inner product space:
`‖∑ i, u_i‖ ^ 2 = ∑ i, ‖u_i‖ ^ 2`. -/
theorem norm_sum_orthogonal_sq {n : ℕ} {u : Fin n → V}
    (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) :
    ‖∑ i, u i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ inner_orthogonal_sum_eq_norm_sq hu_orth i

/-- For `n ≥ 2` nonzero pairwise orthogonal vectors `u_0, ..., u_{n-1}`, their sum `∑ i, u_i`
has strictly positive norm. -/
theorem norm_sum_orthogonal_pos {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) :
    0 < ‖∑ i, u i‖ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hsq : 0 < ‖∑ i, u i‖ ^ 2 := by
    rw [norm_sum_orthogonal_sq hu_orth]
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr (hu_ne i₀)) 2)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i₀))
  nlinarith [norm_nonneg (∑ i, u i)]

/-- For pairwise orthogonal vectors `u_0, ..., u_{n-1}` in a real inner product space, the
orthogonal projection of `u_i` onto the line spanned by `v = ∑ j, u_j` equals
`(‖u_i‖ ^ 2 / ‖v‖ ^ 2) • v`. -/
theorem starProjection_span_sum_orthogonal {n : ℕ} {u : Fin n → V}
    (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) (i : Fin n) :
    (Submodule.span ℝ ({∑ j, u j} : Set V)).starProjection (u i) =
      (‖u i‖ ^ 2 / ‖∑ j, u j‖ ^ 2) • ∑ j, u j := by
  rw [Submodule.starProjection_singleton, real_inner_comm,
    inner_orthogonal_sum_eq_norm_sq hu_orth]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

private lemma norm_smul_sum_add_smul_sq {n : ℕ} {u : Fin n → V}
    (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) (t : ℝ) (i : Fin n) :
    ‖‖u i‖ ^ 2 • (∑ j, u j) + (t * ‖∑ j, u j‖ ^ 2) • u i‖ ^ 2 =
      (1 + 2 * t) * ‖∑ j, u j‖ ^ 2 * ‖u i‖ ^ 4 + t ^ 2 * ‖∑ j, u j‖ ^ 4 * ‖u i‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm, inner_orthogonal_sum_eq_norm_sq hu_orth i, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Normalized diagonal-line projection identity: for `n ≥ 2` nonzero pairwise orthogonal vectors
`u_0, ..., u_{n-1}`, orthogonal projection `Q` onto `span ℝ {∑ j, u_j}`, and every `t : ℝ`,
`∑ i, ‖Q u_i + t • u_i‖ ^ 2 / ‖u_i‖ ^ 2 = n t^2 + 2 t + 1`. -/
theorem sum_norm_starProjection_span_sum_add_smul_sq_div {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) (t : ℝ) :
    ∑ i, ‖(Submodule.span ℝ ({∑ j, u j} : Set V)).starProjection (u i) + t • u i‖ ^ 2 /
      ‖u i‖ ^ 2 = (n : ℝ) * t ^ 2 + 2 * t + 1 := by
  set v : V := ∑ j, u j
  have hv_pos : 0 < ‖v‖ := norm_sum_orthogonal_pos hn hu_ne hu_orth
  have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_pos.ne'
  have hterm (i : Fin n) :
      ‖(Submodule.span ℝ ({v} : Set V)).starProjection (u i) + t • u i‖ ^ 2 / ‖u i‖ ^ 2 =
        (1 + 2 * t) * (‖u i‖ ^ 2 / ‖v‖ ^ 2) + t ^ 2 := by
    have hui : ‖u i‖ ≠ 0 := norm_ne_zero_iff.mpr (hu_ne i)
    have hsmul :
        (Submodule.span ℝ ({v} : Set V)).starProjection (u i) + t • u i =
          (‖v‖ ^ 2)⁻¹ • (‖u i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u i) := by
      rw [starProjection_span_sum_orthogonal hu_orth i, smul_add, smul_smul, smul_smul]
      congr 1
      · rw [div_eq_inv_mul]
      · congr 1
        field_simp [hv_sq_ne]
    rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      norm_smul_sum_add_smul_sq hu_orth t i]
    field_simp [hv_sq_ne, hui]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    ← norm_sum_orthogonal_sq hu_orth, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  change (1 + 2 * t) * (‖v‖ ^ 2 / ‖v‖ ^ 2) + (n : ℝ) * t ^ 2 = (n : ℝ) * t ^ 2 + 2 * t + 1
  rw [div_self hv_sq_ne]
  ring

/-- Vector projection identity: for `n ≥ 2` nonzero pairwise orthogonal vectors `u_0, ..., u_{n-1}`
in a real inner product space with sum `v = ∑ j, u_j`, and for every `t : ℝ`,
`∑ i, ‖‖u_i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u_i‖ ^ 2 / ‖u_i‖ ^ 2 = (n t^2 + 2 t + 1) * ‖v‖ ^ 4`. -/
theorem vector_projection_identity {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) (t : ℝ) :
    ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) + (t * ‖∑ j, u j‖ ^ 2) • u i‖ ^ 2 / ‖u i‖ ^ 2 =
      ((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖∑ j, u j‖ ^ 4 := by
  set v : V := ∑ j, u j
  have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sum_orthogonal_pos hn hu_ne hu_orth).ne'
  have hterm (i : Fin n) :
      ‖‖u i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u i‖ ^ 2 / ‖u i‖ ^ 2 =
        ‖v‖ ^ 4 *
          (‖(Submodule.span ℝ ({v} : Set V)).starProjection (u i) + t • u i‖ ^ 2 / ‖u i‖ ^ 2) := by
    have hsmul :
        ‖u i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u i =
          ‖v‖ ^ 2 • ((Submodule.span ℝ ({v} : Set V)).starProjection (u i) + t • u i) := by
      rw [starProjection_span_sum_orthogonal hu_orth i, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ hv_sq_ne, mul_comm (‖v‖ ^ 2) t]
    rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_div_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_norm_starProjection_span_sum_add_smul_sq_div hn hu_ne hu_orth t, mul_comm]

/-- Sharp one-parameter vector inequality: for `n ≥ 2` nonzero pairwise orthogonal vectors
`u_0, ..., u_{n-1}` in a real inner product space with sum `v = ∑ j, u_j`, and for every `t : ℝ`,
`∑ i, ‖‖u_i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u_i‖ ≤ √(n t^2 + 2 t + 1) * ‖v‖ ^ 3`. -/
theorem vector_projection_inequality {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) (t : ℝ) :
    ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) + (t * ‖∑ j, u j‖ ^ 2) • u i‖ ≤
      √((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖∑ j, u j‖ ^ 3 := by
  set v : V := ∑ j, u j
  let x : Fin n → ℝ := fun i ↦ ‖‖u i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u i‖ / ‖u i‖
  let y : Fin n → ℝ := fun i ↦ ‖u i‖
  have hxy (i : Fin n) : x i * y i = ‖‖u i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u i‖ :=
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hu_ne i))
  have hcs : (∑ i, x i * y i) ^ 2 ≤ (∑ i, x i ^ 2) * (∑ j, y j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hx2 : ∑ i, x i ^ 2 = ((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖v‖ ^ 4 := by
    simp_rw [x, div_pow]
    exact vector_projection_identity hn hu_ne hu_orth t
  have hy2 : ∑ j, y j ^ 2 = ‖v‖ ^ 2 := (norm_sum_orthogonal_sq hu_orth).symm
  have hq : 0 ≤ (n : ℝ) * t ^ 2 + 2 * t + 1 := (quadratic_coeff_pos hn t).le
  have hsq_le :
      (∑ i, ‖‖u i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u i‖) ^ 2 ≤
        (√((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖v‖ ^ 3) ^ 2 := by
    simp_rw [← hxy]
    rw [mul_pow, Real.sq_sqrt hq, ← pow_mul]
    calc
      (∑ i, x i * y i) ^ 2 ≤ (((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖v‖ ^ 4) * ‖v‖ ^ 2 := by
        rwa [hx2, hy2] at hcs
      _ = ((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖v‖ ^ 6 := by ring
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (norm_nonneg v) 3))

/-- At `t = 0`, equality in the one-parameter vector inequality holds unconditionally for every
pairwise orthogonal configuration `u_0, ..., u_{n-1}`:
`∑ i, ‖‖u_i‖ ^ 2 • (∑ j, u_j)‖ = ‖∑ j, u_j‖ ^ 3`. -/
theorem vector_projection_eq_at_zero {n : ℕ} {u : Fin n → V}
    (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) :
    ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j)‖ = ‖∑ j, u j‖ ^ 3 := by
  have hterm (i : Fin n) : ‖‖u i‖ ^ 2 • (∑ j, u j)‖ = ‖u i‖ ^ 2 * ‖∑ j, u j‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖u i‖)]
  simp_rw [hterm, ← Finset.sum_mul, ← norm_sum_orthogonal_sq hu_orth]
  ring

/-- Equal-length sufficiency: if `n ≥ 2` pairwise orthogonal vectors `u_0, ..., u_{n-1}` all have
the same norm, then equality holds in the one-parameter vector inequality for every `t : ℝ`. -/
theorem vector_projection_eq_of_norm_eq {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) (hu_eq : ∀ i j, ‖u i‖ = ‖u j‖)
    (t : ℝ) :
    ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) + (t * ‖∑ j, u j‖ ^ 2) • u i‖ =
      √((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖∑ j, u j‖ ^ 3 := by
  set v : V := ∑ j, u j
  let i₀ : Fin n := ⟨0, by omega⟩
  set a : ℝ := ‖u i₀‖
  have ha_nonneg : 0 ≤ a := norm_nonneg (u i₀)
  have hu_norm (i : Fin n) : ‖u i‖ = a := hu_eq i i₀
  have hv_sq : ‖v‖ ^ 2 = (n : ℝ) * a ^ 2 := by
    rw [norm_sum_orthogonal_sq hu_orth]
    simp_rw [hu_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv_norm : ‖v‖ = √(n : ℝ) * a := by
    have h0 : 0 ≤ √(n : ℝ) * a := mul_nonneg (Real.sqrt_nonneg _) ha_nonneg
    rw [← Real.sqrt_sq (norm_nonneg v), hv_sq, Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq ha_nonneg]
  have hq : 0 ≤ (n : ℝ) * t ^ 2 + 2 * t + 1 := (quadratic_coeff_pos hn t).le
  have hterm (i : Fin n) :
      ‖‖u i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u i‖ =
        √(n : ℝ) * √((n : ℝ) * t ^ 2 + 2 * t + 1) * a ^ 3 := by
    have hrhs_nonneg : 0 ≤ √(n : ℝ) * √((n : ℝ) * t ^ 2 + 2 * t + 1) * a ^ 3 :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg ha_nonneg 3)
    have hsq :
        ‖‖u i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u i‖ ^ 2 =
          (√(n : ℝ) * √((n : ℝ) * t ^ 2 + 2 * t + 1) * a ^ 3) ^ 2 := by
      rw [norm_smul_sum_add_smul_sq hu_orth t i, hu_norm i, hv_sq,
        show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, hv_sq]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hq]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hrhs_nonneg]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hv_norm]
  have hnsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  calc
    (n : ℝ) * (√(n : ℝ) * √((n : ℝ) * t ^ 2 + 2 * t + 1) * a ^ 3) =
        √((n : ℝ) * t ^ 2 + 2 * t + 1) * ((n : ℝ) * √(n : ℝ) * a ^ 3) := by ring
    _ = √((n : ℝ) * t ^ 2 + 2 * t + 1) * (√(n : ℝ) ^ 2 * √(n : ℝ) * a ^ 3) := by rw [hnsq]
    _ = √((n : ℝ) * t ^ 2 + 2 * t + 1) * (√(n : ℝ) * a) ^ 3 := by ring

/-- For `n ≥ 2` nonzero pairwise orthogonal vectors `u_0, ..., u_{n-1}` in a real inner product
space with sum `v = ∑ j, u_j` and any nonzero parameter `t ≠ 0`, equality holds in
`∑ i, ‖‖u_i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u_i‖ ≤ √(n t^2 + 2 t + 1) * ‖v‖ ^ 3` if and only if
all vectors `u_i` have equal norm. -/
theorem vector_projection_eq_iff_of_ne_zero {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0))
    {t : ℝ} (ht : t ≠ 0) :
    ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) + (t * ‖∑ j, u j‖ ^ 2) • u i‖ =
      √((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖∑ j, u j‖ ^ 3 ↔
      ∀ i j, ‖u i‖ = ‖u j‖ := by
  refine ⟨fun heq i j ↦ ?_, fun hu_eq ↦ vector_projection_eq_of_norm_eq hn hu_orth hu_eq t⟩
  set v : V := ∑ k, u k
  let x : Fin n → ℝ := fun k ↦ ‖‖u k‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u k‖ / ‖u k‖
  let y : Fin n → ℝ := fun k ↦ ‖u k‖
  have hxy (k : Fin n) : x k * y k = ‖‖u k‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u k‖ :=
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hu_ne k))
  have hx2 : ∑ k, x k ^ 2 = ((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖v‖ ^ 4 := by
    simp_rw [x, div_pow]
    exact vector_projection_identity hn hu_ne hu_orth t
  have hy2 : ∑ k, y k ^ 2 = ‖v‖ ^ 2 := (norm_sum_orthogonal_sq hu_orth).symm
  have hq : 0 ≤ (n : ℝ) * t ^ 2 + 2 * t + 1 := (quadratic_coeff_pos hn t).le
  have hsum_sq :
      (∑ k, x k * y k) ^ 2 = (∑ k, x k ^ 2) * (∑ k, y k ^ 2) := by
    simp_rw [hxy]
    rw [heq, mul_pow, Real.sq_sqrt hq, hx2, hy2]
    ring
  have hlag : ∑ a, ∑ b, (x a * y b - x b * y a) ^ 2 = 0 := by
    rw [← lagrange_sum_sq, hsum_sq, sub_self, mul_zero]
  have houter : ∑ b, (x i * y b - x b * y i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hlag i (Finset.mem_univ i)
  have hpair : (x i * y j - x j * y i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp houter j (Finset.mem_univ j)
  have hprop : x i * y j = x j * y i := sub_eq_zero.mp (sq_eq_zero_iff.mp hpair)
  have hyi : y i ≠ 0 := norm_ne_zero_iff.mpr (hu_ne i)
  have hyj : y j ≠ 0 := norm_ne_zero_iff.mpr (hu_ne j)
  have hratio_sq :
      ‖‖u i‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u i‖ ^ 2 / ‖u i‖ ^ 4 =
        ‖‖u j‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u j‖ ^ 2 / ‖u j‖ ^ 4 := by
    have hdiv : x i / y i = x j / y j := (div_eq_div_iff hyi hyj).mpr hprop
    have hdiv' (k : Fin n) :
        x k / y k = ‖‖u k‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u k‖ / ‖u k‖ ^ 2 := by
      simp only [x, y, div_div, sq]
    rw [hdiv' i, hdiv' j] at hdiv
    have hsq := congrArg (· ^ 2) hdiv
    simpa only [div_pow, ← pow_mul] using hsq
  have hcalc (k : Fin n) :
      ‖‖u k‖ ^ 2 • v + (t * ‖v‖ ^ 2) • u k‖ ^ 2 / ‖u k‖ ^ 4 =
        (1 + 2 * t) * ‖v‖ ^ 2 + t ^ 2 * ‖v‖ ^ 4 / ‖u k‖ ^ 2 := by
    have huk : ‖u k‖ ≠ 0 := norm_ne_zero_iff.mpr (hu_ne k)
    rw [norm_smul_sum_add_smul_sq hu_orth t k]
    field_simp [huk]
    ring
  rw [hcalc i, hcalc j, add_left_cancel_iff] at hratio_sq
  have ht2v4_ne : t ^ 2 * ‖v‖ ^ 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 4 (norm_sum_orthogonal_pos hn hu_ne hu_orth).ne')
  have hsq_eq : ‖u i‖ ^ 2 = ‖u j‖ ^ 2 := by
    have hmul := (div_eq_div_iff (pow_ne_zero 2 hyi) (pow_ne_zero 2 hyj)).mp hratio_sq
    exact mul_left_cancel₀ ht2v4_ne hmul.symm
  nlinarith [norm_nonneg (u i), norm_nonneg (u j)]

/-- Difference specialization (`t = -1`) of the vector projection identity: for `n ≥ 2` nonzero
pairwise orthogonal vectors `u_0, ..., u_{n-1}` in a real inner product space with sum
`v = ∑ j, u_j`, `∑ i, ‖‖u_i‖ ^ 2 • v - ‖v‖ ^ 2 • u_i‖ ^ 2 / ‖u_i‖ ^ 2 = (n - 1) * ‖v‖ ^ 4`. -/
theorem vector_projection_sub_identity {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) :
    ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) - ‖∑ j, u j‖ ^ 2 • u i‖ ^ 2 / ‖u i‖ ^ 2 =
      ((n : ℝ) - 1) * ‖∑ j, u j‖ ^ 4 := by
  have h := vector_projection_identity hn hu_ne hu_orth (-1)
  have hsub (i : Fin n) :
      ‖u i‖ ^ 2 • (∑ j, u j) + ((-1 : ℝ) * ‖∑ j, u j‖ ^ 2) • u i =
        ‖u i‖ ^ 2 • (∑ j, u j) - ‖∑ j, u j‖ ^ 2 • u i := by
    rw [neg_one_mul, neg_smul, sub_eq_add_neg]
  simp_rw [hsub] at h
  rw [h]
  ring

/-- Sharp parameter-free vector difference inequality (`t = -1`): for `n ≥ 2` nonzero pairwise
orthogonal vectors `u_0, ..., u_{n-1}` in a real inner product space with sum `v = ∑ j, u_j`,
`∑ i, ‖‖u_i‖ ^ 2 • v - ‖v‖ ^ 2 • u_i‖ ≤ √(n - 1) * ‖v‖ ^ 3`. -/
theorem vector_projection_sub_inequality {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) :
    ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) - ‖∑ j, u j‖ ^ 2 • u i‖ ≤
      √((n : ℝ) - 1) * ‖∑ j, u j‖ ^ 3 := by
  have h := vector_projection_inequality hn hu_ne hu_orth (-1)
  have hsub (i : Fin n) :
      ‖u i‖ ^ 2 • (∑ j, u j) + ((-1 : ℝ) * ‖∑ j, u j‖ ^ 2) • u i =
        ‖u i‖ ^ 2 • (∑ j, u j) - ‖∑ j, u j‖ ^ 2 • u i := by
    rw [neg_one_mul, neg_smul, sub_eq_add_neg]
  simp_rw [hsub] at h
  have hcoeff : (n : ℝ) * (-1 : ℝ) ^ 2 + 2 * (-1 : ℝ) + 1 = (n : ℝ) - 1 := by ring
  rwa [hcoeff] at h

/-- Equality characterization for the `t = -1` vector difference inequality: for `n ≥ 2` nonzero
pairwise orthogonal vectors `u_0, ..., u_{n-1}` in a real inner product space with sum
`v = ∑ j, u_j`, equality holds in
`∑ i, ‖‖u_i‖ ^ 2 • v - ‖v‖ ^ 2 • u_i‖ ≤ √(n - 1) * ‖v‖ ^ 3` if and only if all `u_i`
have equal norm. -/
theorem vector_projection_sub_eq_iff {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) :
    ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) - ‖∑ j, u j‖ ^ 2 • u i‖ =
      √((n : ℝ) - 1) * ‖∑ j, u j‖ ^ 3 ↔
      ∀ i j, ‖u i‖ = ‖u j‖ := by
  have h := vector_projection_eq_iff_of_ne_zero hn hu_ne hu_orth (t := -1) (by norm_num)
  have hsub (i : Fin n) :
      ‖u i‖ ^ 2 • (∑ j, u j) + ((-1 : ℝ) * ‖∑ j, u j‖ ^ 2) • u i =
        ‖u i‖ ^ 2 • (∑ j, u j) - ‖∑ j, u j‖ ^ 2 • u i := by
    rw [neg_one_mul, neg_smul, sub_eq_add_neg]
  have hcoeff : (n : ℝ) * (-1 : ℝ) ^ 2 + 2 * (-1 : ℝ) + 1 = (n : ℝ) - 1 := by ring
  simp_rw [hsub] at h
  rwa [hcoeff] at h

/-- Dividing the `t = -1` vector difference inequality by `‖v‖ ^ 2` recovers the motivating
distance bound onto the diagonal line `span ℝ {v}` (`v = ∑ j, u_j`):
`∑ i, ‖u_i - Q u_i‖ ≤ √(n - 1) * ‖v‖`. -/
theorem sum_norm_sub_starProjection_span_sum_le {n : ℕ} (hn : 2 ≤ n) {u : Fin n → V}
    (hu_ne : ∀ i, u i ≠ 0) (hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0)) :
    ∑ i, ‖u i - (Submodule.span ℝ ({∑ j, u j} : Set V)).starProjection (u i)‖ ≤
      √((n : ℝ) - 1) * ‖∑ j, u j‖ := by
  set v : V := ∑ j, u j
  have hv_pos : 0 < ‖v‖ := norm_sum_orthogonal_pos hn hu_ne hu_orth
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := pow_pos hv_pos 2
  have hterm (i : Fin n) :
      ‖u i - (Submodule.span ℝ ({v} : Set V)).starProjection (u i)‖ =
        ‖‖u i‖ ^ 2 • v - ‖v‖ ^ 2 • u i‖ / ‖v‖ ^ 2 := by
    have hdiff :
        u i - (Submodule.span ℝ ({v} : Set V)).starProjection (u i) =
          -(‖v‖ ^ 2)⁻¹ • (‖u i‖ ^ 2 • v - ‖v‖ ^ 2 • u i) := by
      rw [starProjection_span_sum_orthogonal hu_orth i, neg_smul, smul_sub, smul_smul, smul_smul,
        inv_mul_cancel₀ hv_sq_pos.ne', one_smul, neg_sub, div_eq_inv_mul]
    rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hv_sq_pos.le),
      inv_mul_eq_div]
  simp_rw [hterm, ← Finset.sum_div]
  rw [div_le_iff₀ hv_sq_pos]
  calc
    ∑ i, ‖‖u i‖ ^ 2 • v - ‖v‖ ^ 2 • u i‖ ≤ √((n : ℝ) - 1) * ‖v‖ ^ 3 :=
      vector_projection_sub_inequality hn hu_ne hu_orth
    _ = √((n : ℝ) - 1) * ‖v‖ * ‖v‖ ^ 2 := by ring

end GeneralInnerProductSpace

section SharpnessAndBridge

/-- Sharpness of the constant `√(n t^2 + 2 t + 1)` in `EuclideanSpace ℝ (Fin n)`: for every
`n ≥ 2` and every `t : ℝ`, there exist `n` nonzero pairwise orthogonal vectors in `ℝ^n` with
strictly positive diagonal norm achieving equality in the one-parameter vector inequality. -/
theorem vector_projection_sharp {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, u i ≠ 0) ∧
      Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0) ∧
      0 < ‖∑ j, u j‖ ^ 3 ∧
      ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) + (t * ‖∑ j, u j‖ ^ 2) • u i‖ =
        √((n : ℝ) * t ^ 2 + 2 * t + 1) * ‖∑ j, u j‖ ^ 3 := by
  let u : Fin n → EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ
  have hon : Orthonormal ℝ u := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  have hu_ne : ∀ i, u i ≠ 0 := fun i hi ↦ by
    have h1 := hon.1 i
    simp [hi] at h1
  have hu_orth : Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0) := hon.2
  refine ⟨u, hu_ne, hu_orth, pow_pos (norm_sum_orthogonal_pos hn hu_ne hu_orth) 3, ?_⟩
  exact vector_projection_eq_of_norm_eq hn hu_orth (fun i j ↦ by rw [hon.1 i, hon.1 j]) t

/-- Sharpness of the constant `√(n - 1)` in `EuclideanSpace ℝ (Fin n)`: for every `n ≥ 2`, there
exist `n` nonzero pairwise orthogonal vectors in `ℝ^n` with strictly positive diagonal norm
achieving equality in the `t = -1` vector difference inequality. -/
theorem vector_projection_sub_sharp {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, u i ≠ 0) ∧
      Pairwise (fun i j ↦ ⟪u i, u j⟫_ℝ = 0) ∧
      0 < ‖∑ j, u j‖ ^ 3 ∧
      ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) - ‖∑ j, u j‖ ^ 2 • u i‖ =
        √((n : ℝ) - 1) * ‖∑ j, u j‖ ^ 3 := by
  obtain ⟨u, hu_ne, hu_orth, hv_pos, heq⟩ := vector_projection_sharp hn (-1)
  have hsub (i : Fin n) :
      ‖u i‖ ^ 2 • (∑ j, u j) + ((-1 : ℝ) * ‖∑ j, u j‖ ^ 2) • u i =
        ‖u i‖ ^ 2 • (∑ j, u j) - ‖∑ j, u j‖ ^ 2 • u i := by
    rw [neg_one_mul, neg_smul, sub_eq_add_neg]
  have hcoeff : (n : ℝ) * (-1 : ℝ) ^ 2 + 2 * (-1 : ℝ) + 1 = (n : ℝ) - 1 := by ring
  simp_rw [hsub] at heq
  rw [hcoeff] at heq
  exact ⟨u, hu_ne, hu_orth, hv_pos, heq⟩

/-- **Section 7 to Section 3 specialization**: for a right edge system `u` in `ℝ^n` (`n ≥ 2`),
taking `L = ℝ ∙ orthotopeOpposite u` (dimension `1`) and `λ = -t` in
`rightSimplex_dist_sq_div_sum` multiplies by `‖orthotopeOpposite u‖ ^ 4` to yield
`vector_projection_identity`. -/
theorem vector_projection_eq_rightSimplex_line {n : ℕ} (hn : 2 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u) (t : ℝ) :
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ orthotopeOpposite u
    Module.finrank ℝ L = 1 ∧
      ∑ i, ‖‖u i‖ ^ 2 • orthotopeOpposite u + (t * ‖orthotopeOpposite u‖ ^ 2) • u i‖ ^ 2 /
          ‖u i‖ ^ 2 =
        ‖orthotopeOpposite u‖ ^ 4 * normalizedProjDistSqSum u L (-t) := by
  let v := orthotopeOpposite u
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ v
  have hv_pos : 0 < ‖v‖ := norm_sum_orthogonal_pos hn hu.ne_zero hu.pairwise_inner_eq_zero
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hv_ne
  refine ⟨hL, ?_⟩
  have h_right := rightSimplex_dist_sq_div_sum hu hL (-t)
  rw [← normalizedProjDistSqSum_def] at h_right
  have hvec := vector_projection_identity hn hu.ne_zero hu.pairwise_inner_eq_zero t
  have hcoeff : (n : ℝ) * (-t) ^ 2 - 2 * ((1 : ℕ) : ℝ) * (-t) + ((1 : ℕ) : ℝ) =
      (n : ℝ) * t ^ 2 + 2 * t + 1 := by
    norm_num
  rw [h_right, hcoeff]
  change ∑ i, ‖‖u i‖ ^ 2 • (∑ j, u j) + (t * ‖∑ j, u j‖ ^ 2) • u i‖ ^ 2 / ‖u i‖ ^ 2 =
    ‖∑ j, u j‖ ^ 4 * ((n : ℝ) * t ^ 2 + 2 * t + 1)
  rw [hvec, mul_comm]

/-- **Recovery of the motivating diagonal-line inequality**: for a right edge system `u` in `ℝ^n`
(`n ≥ 2`), dividing `vector_projection_sub_inequality` by `‖orthotopeOpposite u‖ ^ 2` recovers
`rightSimplex_line_dist_sum_le` on the diagonal line `ℝ ∙ orthotopeOpposite u`. -/
theorem vector_projection_sub_recovers_motivating {n : ℕ} (hn : 2 ≤ n)
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : IsRightEdgeSystem u) :
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ orthotopeOpposite u
    Module.finrank ℝ L = 1 ∧
      ∑ i, dist (u i) (L.starProjection (u i)) ≤
        √((n : ℝ) - 1) * dist 0 (orthotopeOpposite u) := by
  let v := orthotopeOpposite u
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ v
  have hv_pos : 0 < ‖v‖ := norm_sum_orthogonal_pos hn hu.ne_zero hu.pairwise_inner_eq_zero
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hv_ne
  refine ⟨hL, ?_⟩
  have hbound := sum_norm_sub_starProjection_span_sum_le hn hu.ne_zero hu.pairwise_inner_eq_zero
  rw [orthotopeOpposite_def, dist_zero_left]
  simpa only [dist_eq_norm] using hbound

end SharpnessAndBridge

end Papers.arxiv_2609_01226

end
