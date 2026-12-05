module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import Papers.arxiv_2604_23104.ModeLeastSquares

import Mathlib.Tactic.FinCases

/-!
# Least-Squares Perturbation Stability and Outer-Product Telescoping Bounds

This module proves quantitative Lipschitz perturbation bounds for column least-squares recovery on
partially observed matrices and multilinear outer-product Frobenius telescoping inequalities inside
`namespace Papers.arxiv_2604_23104`:

1. **Quantitative perturbation bounds for column least-squares recovery**:
   coordinatewise and global `ℓ²` Lipschitz stability `abs_colLeastSquaresVec_sub_le_of_completion`,
   `colLeastSquares_perturbation_explicit`, and `exists_colLeastSquares_perturbation_bound` under
   simultaneous perturbations `(A', w')` of `(A, w)`.
2. **Multilinear outer-product perturbation telescoping bounds**:
   two-mode `Matrix.vecMulVec` Frobenius perturbation and general `m`-mode telescoping stability
   `frobeniusNorm_outerProd_sub_le` and `exists_frobeniusNorm_outerProd_sub_le` for
   `Matrix.outerProd`, together with concrete `2 × 2` rank-one non-vacuity benchmarks.

## Main declarations

* `Papers.arxiv_2604_23104.abs_colLeastSquaresVec_sub_le_of_completion`,
  `Papers.arxiv_2604_23104.colLeastSquares_perturbation_explicit`,
  `Papers.arxiv_2604_23104.exists_colLeastSquares_perturbation_bound`.
* `Papers.arxiv_2604_23104.frobNorm_vecMulVec`,
  `Papers.arxiv_2604_23104.frobNorm_vecMulVec_sub_le`,
  `Papers.arxiv_2604_23104.frobeniusNorm_outerProd_eq_prod_norm`,
  `Papers.arxiv_2604_23104.outerProdPerturbConst`,
  `Papers.arxiv_2604_23104.frobeniusNorm_outerProd_sub_le`,
  `Papers.arxiv_2604_23104.exists_frobeniusNorm_outerProd_sub_le`,
  `Papers.arxiv_2604_23104.frobeniusNorm_outerProd_sub_le_of_le_mul`,
  `Papers.arxiv_2604_23104.exists_frobeniusNorm_outerProd_sub_le_of_le_mul`.
* `Papers.arxiv_2604_23104.lsWitnessLeft`, `Papers.arxiv_2604_23104.lsWitnessRight`,
  `Papers.arxiv_2604_23104.lsWitnessMatrix`, `Papers.arxiv_2604_23104.lsWitnessObs`,
  `Papers.arxiv_2604_23104.colLeastSquaresVec_lsWitness_eq`,
  `Papers.arxiv_2604_23104.lsWitness_perturbation_nonvacuous`,
  `Papers.arxiv_2604_23104.lsWitness_outerProd_perturbation_nonvacuous`.

## Source correspondence

Formalizes the least-squares and outer-product perturbation steps of Section 5 of
`arXiv:2604.23104v1`:
* Equations `\label{ls_w}`, `\label{u2bound}` (lines
  1914–2003, 2047–2056): `abs_colLeastSquaresVec_sub_le_of_completion`,
  `colLeastSquares_perturbation_explicit`, `exists_colLeastSquares_perturbation_bound`.
* Equation `\label{base}` and outer-product telescoping (lines 2005–2014, 2059–2066):
  `frobNorm_vecMulVec_sub_le`, `outerProdPerturbConst`, `frobeniusNorm_outerProd_sub_le`,
  `exists_frobeniusNorm_outerProd_sub_le`, `frobeniusNorm_outerProd_sub_le_of_le_mul`,
  `exists_frobeniusNorm_outerProd_sub_le_of_le_mul`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2604_23104

open Matrix PaperLib.Matrix

/-! ### 1. Quantitative Perturbation Bounds for Column Least-Squares Recovery -/

section ColLeastSquaresPerturbation

variable {R_idx C_idx : Type*}

private lemma norm_toLp_finset_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    ‖WithLp.toLp 2 (fun p : S ↦ f p.1)‖ ^ 2 = ∑ p ∈ S, (f p) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simpa [Real.norm_eq_abs, sq_abs] using S.sum_attach (fun p ↦ (f p) ^ 2)

private lemma norm_toLp_finset_eq {α : Type*} (S : Finset α) (f : α → ℝ) :
    ‖WithLp.toLp 2 (fun p : S ↦ f p.1)‖ = Real.sqrt (∑ p ∈ S, (f p) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_finset_sq]

private lemma abs_sum_mul_le_norm_toLp_finset {α : Type*} (S : Finset α) (f g : α → ℝ) :
    |∑ p ∈ S, f p * g p| ≤
      ‖WithLp.toLp 2 (fun p : S ↦ f p.1)‖ * ‖WithLp.toLp 2 (fun p : S ↦ g p.1)‖ := by
  have hinner :
      ⟪WithLp.toLp 2 (fun p : S ↦ f p.1), WithLp.toLp 2 (fun p : S ↦ g p.1)⟫_ℝ =
        ∑ p ∈ S, f p * g p := by
    rw [PiLp.inner_apply]
    simpa [mul_comm] using S.sum_attach (fun p ↦ f p * g p)
  rw [← hinner]
  exact abs_real_inner_le_norm _ _

/-- The squared `ℓ²` weight of any vector `z : R_idx → ℝ` restricted to `obsColSlice Ω j` never
exceeds `‖WithLp.toLp 2 z‖ ^ 2`. -/
theorem sum_sq_obsColSlice_le_norm_sq [Fintype R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) (z : R_idx → ℝ) (j : C_idx) :
    (∑ p ∈ obsColSlice Ω j, (z p.1) ^ 2) ≤ ‖WithLp.toLp 2 z‖ ^ 2 := by
  classical
  have hinj : Set.InjOn Prod.fst (obsColSlice Ω j : Set (R_idx × C_idx)) := by
    intro p hp q hq hpq
    exact Prod.ext hpq ((mem_obsColSlice.mp hp).2.trans (mem_obsColSlice.mp hq).2.symm)
  rw [← Finset.sum_image (f := fun i : R_idx ↦ (z i) ^ 2) hinj, PiLp.norm_sq_eq_of_L2]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ((obsColSlice Ω j).image Prod.fst)) fun _ _ _ ↦ sq_nonneg _

/-- Norm form of `sum_sq_obsColSlice_le_norm_sq`:
`√(∑ p ∈ obsColSlice Ω j, (z p.1) ^ 2) ≤ ‖WithLp.toLp 2 z‖`. -/
theorem sqrt_sum_sq_obsColSlice_le_norm [Fintype R_idx] [DecidableEq C_idx]
    (Ω : Finset (R_idx × C_idx)) (z : R_idx → ℝ) (j : C_idx) :
    Real.sqrt (∑ p ∈ obsColSlice Ω j, (z p.1) ^ 2) ≤ ‖WithLp.toLp 2 z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 z))]
  exact Real.sqrt_le_sqrt (sum_sq_obsColSlice_le_norm_sq Ω z j)

/-- Columnwise perturbation bound for `colLeastSquaresVec`: if `(w, u_star)` is a rank-one
completion of `(A, Ω)` and column `j` has slice weight `c ≤ √(∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2)`
with `0 < c`, then whenever `‖WithLp.toLp 2 (w' - w)‖ ≤ c / 2`, the perturbed slice weight satisfies
`0 < ∑ p ∈ obsColSlice Ω j, (w' p.1) ^ 2` and
`|colLeastSquaresVec A' Ω w' j - u_star j| ≤
(2 / c) * (matObsNorm (A' - A) Ω + |u_star j| * ‖WithLp.toLp 2 (w' - w)‖)`. -/
theorem abs_colLeastSquaresVec_sub_le_of_completion [Fintype R_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} (A' : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)}
    {w w' : R_idx → ℝ} {u_star : C_idx → ℝ} {j : C_idx} {c : ℝ}
    (hcomp : IsMatrixRankOneCompletion A Ω w u_star) (hc : 0 < c)
    (hw_slice : c ≤ Real.sqrt (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2))
    (hw_pert : ‖WithLp.toLp 2 (w' - w)‖ ≤ c / 2) :
    0 < (∑ p ∈ obsColSlice Ω j, (w' p.1) ^ 2) ∧
      |colLeastSquaresVec A' Ω w' j - u_star j| ≤
        (2 / c) * (matObsNorm (A' - A) Ω + |u_star j| * ‖WithLp.toLp 2 (w' - w)‖) := by
  set S := obsColSlice Ω j
  let wVec : EuclideanSpace ℝ S := WithLp.toLp 2 (fun p : S ↦ w p.1.1)
  let w'Vec : EuclideanSpace ℝ S := WithLp.toLp 2 (fun p : S ↦ w' p.1.1)
  let δwVec : EuclideanSpace ℝ S := WithLp.toLp 2 (fun p : S ↦ (w' - w) p.1.1)
  let δaVec : EuclideanSpace ℝ S := WithLp.toLp 2 (fun p : S ↦ (A' - A) p.1.1 j)
  have hw_eq : ‖wVec‖ = Real.sqrt (∑ p ∈ S, (w p.1) ^ 2) :=
    norm_toLp_finset_eq S (fun p ↦ w p.1)
  have hw'_sq : ‖w'Vec‖ ^ 2 = ∑ p ∈ S, (w' p.1) ^ 2 :=
    norm_toLp_finset_sq S (fun p ↦ w' p.1)
  have hδw_le : ‖δwVec‖ ≤ ‖WithLp.toLp 2 (w' - w)‖ := by
    rw [show ‖δwVec‖ = Real.sqrt (∑ p ∈ S, ((w' - w) p.1) ^ 2) from
      norm_toLp_finset_eq S (fun p ↦ (w' - w) p.1)]
    exact sqrt_sum_sq_obsColSlice_le_norm Ω (w' - w) j
  have hδa_le : ‖δaVec‖ ≤ matObsNorm (A' - A) Ω := by
    rw [show ‖δaVec‖ = Real.sqrt (∑ p ∈ S, ((A' - A) p.1 j) ^ 2) from
      norm_toLp_finset_eq S (fun p ↦ (A' - A) p.1 j), matObsNorm_def]
    refine Real.sqrt_le_sqrt ?_
    have heq : (∑ p ∈ S, ((A' - A) p.1 j) ^ 2) = ∑ p ∈ S, ((A' - A) p.1 p.2) ^ 2 :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(mem_obsColSlice.mp hp).2]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp ↦ (mem_obsColSlice.mp hp).1) fun _ _ _ ↦ sq_nonneg _
  have hw_decomp : wVec = w'Vec - δwVec := by ext p; simp [wVec, w'Vec, δwVec]
  have hw_tri : ‖wVec‖ ≤ ‖w'Vec‖ + ‖δwVec‖ := by
    calc ‖wVec‖ = ‖w'Vec - δwVec‖ := by rw [hw_decomp]
      _ ≤ ‖w'Vec‖ + ‖δwVec‖ := norm_sub_le _ _
  have hw'_lower : c / 2 ≤ ‖w'Vec‖ := by
    linarith [hw_eq ▸ hw_slice, hδw_le.trans hw_pert]
  have hw'_pos : 0 < ‖w'Vec‖ := lt_of_lt_of_le (by positivity) hw'_lower
  have hD'_pos : 0 < ∑ p ∈ S, (w' p.1) ^ 2 := by
    rw [← hw'_sq]; exact sq_pos_of_pos hw'_pos
  refine ⟨hD'_pos, ?_⟩
  let g : R_idx × C_idx → ℝ := fun p ↦ (A' - A) p.1 j - u_star j * (w' - w) p.1
  let gVec : EuclideanSpace ℝ S := WithLp.toLp 2 (fun p : S ↦ g p.1)
  have hg_decomp : gVec = δaVec - u_star j • δwVec := by
    ext p; simp [gVec, g, δaVec, δwVec]
  have hg_norm : ‖gVec‖ ≤ matObsNorm (A' - A) Ω + |u_star j| * ‖WithLp.toLp 2 (w' - w)‖ := by
    calc ‖gVec‖ = ‖δaVec - u_star j • δwVec‖ := by rw [hg_decomp]
      _ ≤ ‖δaVec‖ + ‖u_star j • δwVec‖ := norm_sub_le _ _
      _ = ‖δaVec‖ + |u_star j| * ‖δwVec‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ matObsNorm (A' - A) Ω + |u_star j| * ‖WithLp.toLp 2 (w' - w)‖ := by gcongr
  have hsum_id :
      (∑ p ∈ S, w' p.1 * A' p.1 j) - (∑ p ∈ S, (w' p.1) ^ 2) * u_star j =
        ∑ p ∈ S, w' p.1 * g p := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpΩ, hpj⟩ := mem_obsColSlice.mp hp
    have hAp : A p.1 j = w p.1 * u_star j :=
      hpj ▸ isMatrixRankOneCompletion_iff.mp hcomp p hpΩ
    simp only [g, Matrix.sub_apply, Pi.sub_apply]
    rw [hAp]
    ring
  have hquot_id :
      colLeastSquaresVec A' Ω w' j - u_star j = (∑ p ∈ S, w' p.1 * g p) / ‖w'Vec‖ ^ 2 := by
    rw [colLeastSquaresVec_apply]
    change (∑ p ∈ S, w' p.1 * A' p.1 j) / (∑ p ∈ S, (w' p.1) ^ 2) - u_star j = _
    rw [div_sub' hD'_pos.ne', hsum_id, hw'_sq]
  have hcs : |∑ p ∈ S, w' p.1 * g p| ≤ ‖w'Vec‖ * ‖gVec‖ :=
    abs_sum_mul_le_norm_toLp_finset S (fun p ↦ w' p.1) g
  calc |colLeastSquaresVec A' Ω w' j - u_star j|
      = |∑ p ∈ S, w' p.1 * g p| / ‖w'Vec‖ ^ 2 := by
        rw [hquot_id, abs_div, abs_of_pos (sq_pos_of_pos hw'_pos)]
    _ ≤ (‖w'Vec‖ * ‖gVec‖) / ‖w'Vec‖ ^ 2 := by gcongr
    _ = ‖gVec‖ / ‖w'Vec‖ := by rw [sq, mul_div_mul_left _ _ hw'_pos.ne']
    _ ≤ ‖gVec‖ / (c / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hw'_lower
    _ = (2 / c) * ‖gVec‖ := by ring
    _ ≤ (2 / c) * (matObsNorm (A' - A) Ω + |u_star j| * ‖WithLp.toLp 2 (w' - w)‖) := by gcongr

/-- Explicit global `ℓ²` perturbation bound for column least-squares recovery on a partially
observed rank-one matrix. -/
theorem colLeastSquares_perturbation_explicit [Fintype R_idx] [Fintype C_idx] [DecidableEq C_idx]
    {A A' : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    {w w' : R_idx → ℝ} {u_star u' : C_idx → ℝ} {c : ℝ}
    (hcomp : IsMatrixRankOneCompletion A Ω w u_star) (hc : 0 < c)
    (hw_slice : ∀ j : C_idx, c ≤ Real.sqrt (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2))
    (hw_pert : ‖WithLp.toLp 2 (w' - w)‖ ≤ c / 2)
    (hu' : IsColLeastSquaresMinimizer A' Ω w' u') :
    u' = colLeastSquaresVec A' Ω w' ∧
      ‖WithLp.toLp 2 (u' - u_star)‖ ≤
        ((2 / c) * (1 + ‖WithLp.toLp 2 u_star‖) * (Real.sqrt (Fintype.card C_idx : ℝ) + 1)) *
          (matObsNorm (A' - A) Ω + ‖WithLp.toLp 2 (w' - w)‖) := by
  have hcol := fun j ↦
    abs_colLeastSquaresVec_sub_le_of_completion A' hcomp hc (hw_slice j) hw_pert
  have hw'_nz : ∀ j : C_idx, ∃ i : R_idx, (i, j) ∈ Ω ∧ w' i ≠ 0 := by
    intro j
    have hpos := (hcol j).1
    by_contra! hall
    have hzero : ∑ p ∈ obsColSlice Ω j, (w' p.1) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hpΩ, hpj⟩ := mem_obsColSlice.mp hp
      simp [hall p.1 (hpj ▸ hpΩ)]
    linarith
  have hu'_eq : u' = colLeastSquaresVec A' Ω w' :=
    (isColLeastSquaresMinimizer_iff_eq_colLeastSquaresVec hw'_nz u').mp hu'
  refine ⟨hu'_eq, ?_⟩
  set K₀ := (2 / c) * (1 + ‖WithLp.toLp 2 u_star‖)
  set S_err := matObsNorm (A' - A) Ω + ‖WithLp.toLp 2 (w' - w)‖
  have hK₀_pos : 0 < K₀ := by positivity
  have hS_nonneg : 0 ≤ S_err :=
    add_nonneg (matObsNorm_nonneg _ _) (norm_nonneg _)
  have hcoord : ∀ j : C_idx, |u' j - u_star j| ≤ K₀ * S_err := by
    intro j
    have hju : |u_star j| ≤ ‖WithLp.toLp 2 u_star‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 u_star) j
    have hj_bound := (hcol j).2
    rw [← hu'_eq] at hj_bound
    have hstep :
        (2 / c) * (matObsNorm (A' - A) Ω + |u_star j| * ‖WithLp.toLp 2 (w' - w)‖) ≤
          (2 / c) * (matObsNorm (A' - A) Ω + ‖WithLp.toLp 2 u_star‖ * ‖WithLp.toLp 2 (w' - w)‖) :=
      by gcongr
    have hstep2 :
        (2 / c) * (matObsNorm (A' - A) Ω + ‖WithLp.toLp 2 u_star‖ * ‖WithLp.toLp 2 (w' - w)‖) ≤
          K₀ * S_err := by
      have ha : 0 ≤ matObsNorm (A' - A) Ω := matObsNorm_nonneg _ _
      have hb : 0 ≤ ‖WithLp.toLp 2 (w' - w)‖ := norm_nonneg _
      have hu0 : 0 ≤ ‖WithLp.toLp 2 u_star‖ := norm_nonneg _
      have hquad :
          matObsNorm (A' - A) Ω + ‖WithLp.toLp 2 u_star‖ * ‖WithLp.toLp 2 (w' - w)‖ ≤
            (1 + ‖WithLp.toLp 2 u_star‖) * S_err := by
        dsimp only [S_err]
        nlinarith
      calc (2 / c) * (matObsNorm (A' - A) Ω + ‖WithLp.toLp 2 u_star‖ * ‖WithLp.toLp 2 (w' - w)‖)
          ≤ (2 / c) * ((1 + ‖WithLp.toLp 2 u_star‖) * S_err) :=
            mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = K₀ * S_err := by dsimp only [K₀]; ring
    exact (hj_bound.trans hstep).trans hstep2
  have hsq :
      ‖WithLp.toLp 2 (u' - u_star)‖ ^ 2 ≤
        ((K₀ * (Real.sqrt (Fintype.card C_idx : ℝ) + 1)) * S_err) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum_le :
        (∑ j : C_idx, ‖(u' - u_star) j‖ ^ 2) ≤ ∑ _j : C_idx, (K₀ * S_err) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    have hcard_le :
        (Fintype.card C_idx : ℝ) ≤ (Real.sqrt (Fintype.card C_idx : ℝ) + 1) ^ 2 := by
      have hsq_c : Real.sqrt (Fintype.card C_idx : ℝ) ^ 2 = (Fintype.card C_idx : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      nlinarith [Real.sqrt_nonneg (Fintype.card C_idx : ℝ)]
    calc ∑ j : C_idx, ‖(u' - u_star) j‖ ^ 2
        ≤ ∑ _j : C_idx, (K₀ * S_err) ^ 2 := hsum_le
      _ = (Fintype.card C_idx : ℝ) * (K₀ * S_err) ^ 2 := by simp
      _ ≤ (Real.sqrt (Fintype.card C_idx : ℝ) + 1) ^ 2 * (K₀ * S_err) ^ 2 := by gcongr
      _ = ((K₀ * (Real.sqrt (Fintype.card C_idx : ℝ) + 1)) * S_err) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Quantitative perturbation bound for partially observed matrix least-squares recovery**:
if `(w, u_star)` is a rank-one completion of `(A, Ω)`, `Ω` is column-full, and all observed entries
of `A` on `Ω` are nonzero, there exist `ε > 0` and `L > 0` (depending only on `A, Ω, w, u_star`)
such that whenever `matObsNorm (A' - A) Ω < ε`, `‖WithLp.toLp 2 (w' - w)‖ < ε`, and
`IsColLeastSquaresMinimizer A' Ω w' u'`, one has `u' = colLeastSquaresVec A' Ω w'` and
`‖WithLp.toLp 2 (u' - u_star)‖ ≤ L * (matObsNorm (A' - A) Ω + ‖WithLp.toLp 2 (w' - w)‖)`. -/
theorem exists_colLeastSquares_perturbation_bound [Fintype R_idx] [Fintype C_idx]
    [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)}
    {w : R_idx → ℝ} {u_star : C_idx → ℝ}
    (hcomp : IsMatrixRankOneCompletion A Ω w u_star) (hfull : IsColFull Ω)
    (hne : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) :
    ∃ ε > 0, ∃ L > 0,
      ∀ (A' : Matrix R_idx C_idx ℝ) (w' : R_idx → ℝ) (u' : C_idx → ℝ),
        matObsNorm (A' - A) Ω < ε →
        ‖WithLp.toLp 2 (w' - w)‖ < ε →
        IsColLeastSquaresMinimizer A' Ω w' u' →
        u' = colLeastSquaresVec A' Ω w' ∧
          ‖WithLp.toLp 2 (u' - u_star)‖ ≤
            L * (matObsNorm (A' - A) Ω + ‖WithLp.toLp 2 (w' - w)‖) := by
  by_cases hC : Nonempty C_idx
  · let sliceNorm : C_idx → ℝ := fun j ↦ Real.sqrt (∑ p ∈ obsColSlice Ω j, (w p.1) ^ 2)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ sliceNorm Finset.univ_nonempty
    set c := sliceNorm j₀
    have hc : 0 < c := by
      obtain ⟨i₀, hi₀⟩ := isColFull_iff.mp hfull j₀
      have hw₀ : w i₀ ≠ 0 := fun h0 ↦
        hne (i₀, j₀) hi₀ (by rw [isMatrixRankOneCompletion_iff.mp hcomp (i₀, j₀) hi₀, h0, zero_mul])
      have hpos_sum : 0 < ∑ p ∈ obsColSlice Ω j₀, (w p.1) ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_ne_zero hw₀)
          (Finset.single_le_sum (f := fun p : R_idx × C_idx ↦ (w p.1) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (mem_obsColSlice.mpr ⟨hi₀, rfl⟩))
      exact Real.sqrt_pos.mpr hpos_sum
    refine ⟨c / 2, by positivity,
      (2 / c) * (1 + ‖WithLp.toLp 2 u_star‖) * (Real.sqrt (Fintype.card C_idx : ℝ) + 1),
      by positivity, fun A' w' u' _ hw' hu' ↦
        colLeastSquares_perturbation_explicit hcomp hc (fun j ↦ hj₀ j (Finset.mem_univ j))
          hw'.le hu'⟩
  · have : IsEmpty C_idx := not_nonempty_iff.mp hC
    refine ⟨1, one_pos, 1, one_pos, fun A' w' u' _ _ _ ↦ ⟨funext isEmptyElim, ?_⟩⟩
    have hzero : WithLp.toLp 2 (u' - u_star) = 0 := by ext j; exact isEmptyElim j
    rw [hzero, norm_zero, one_mul]
    exact add_nonneg (matObsNorm_nonneg _ _) (norm_nonneg _)

end ColLeastSquaresPerturbation

/-! ### 2. Multilinear Outer-Product Perturbation Telescoping Bounds -/

section OuterProdPerturbation

/-- The matrix Frobenius norm of a rank-one `Matrix.vecMulVec a b` factors as the product of the
factor Euclidean norms. -/
theorem frobNorm_vecMulVec {R_idx C_idx : Type*} [Fintype R_idx] [Fintype C_idx]
    (a : R_idx → ℝ) (b : C_idx → ℝ) :
    frobNorm (Matrix.vecMulVec a b) = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  have hsq : frobNorm (Matrix.vecMulVec a b) ^ 2 =
      (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) ^ 2 := by
    rw [frobNorm_sq_eq_sum_sq, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Two-mode rank-one matrix perturbation bound:
`frobNorm (vecMulVec a' b' - vecMulVec a b) ≤
‖toLp 2 (a' - a)‖ * ‖toLp 2 b'‖ + ‖toLp 2 a‖ * ‖toLp 2 (b' - b)‖`. -/
theorem frobNorm_vecMulVec_sub_le {R_idx C_idx : Type*} [Fintype R_idx] [Fintype C_idx]
    (a a' : R_idx → ℝ) (b b' : C_idx → ℝ) :
    frobNorm (Matrix.vecMulVec a' b' - Matrix.vecMulVec a b) ≤
      ‖WithLp.toLp 2 (a' - a)‖ * ‖WithLp.toLp 2 b'‖ +
        ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 (b' - b)‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hsplit :
      Matrix.vecMulVec a' b' - Matrix.vecMulVec a b =
        Matrix.vecMulVec (a' - a) b' + Matrix.vecMulVec a (b' - b) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply]
    ring
  calc frobNorm (Matrix.vecMulVec a' b' - Matrix.vecMulVec a b)
      = ‖Matrix.vecMulVec (a' - a) b' + Matrix.vecMulVec a (b' - b)‖ := by
        rw [hsplit, frobNorm_eq_frobenius_norm]
    _ ≤ ‖Matrix.vecMulVec (a' - a) b'‖ + ‖Matrix.vecMulVec a (b' - b)‖ := norm_add_le _ _
    _ = frobNorm (Matrix.vecMulVec (a' - a) b') + frobNorm (Matrix.vecMulVec a (b' - b)) := by
        rw [← frobNorm_eq_frobenius_norm, ← frobNorm_eq_frobenius_norm]
    _ = ‖WithLp.toLp 2 (a' - a)‖ * ‖WithLp.toLp 2 b'‖ +
          ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 (b' - b)‖ := by
        rw [frobNorm_vecMulVec, frobNorm_vecMulVec]

/-- Euclidean-norm factorization of `Matrix.frobeniusNorm (Matrix.outerProd u)`:
`frobeniusNorm (outerProd u) = ∏ k : ι, ‖WithLp.toLp 2 (u k)‖`. -/
theorem frobeniusNorm_outerProd_eq_prod_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] (u : (k : ι) → Θ k → ℝ) :
    frobeniusNorm (outerProd u) = ∏ k : ι, ‖WithLp.toLp 2 (u k)‖ := by
  rw [frobeniusNorm_outerProd]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (u k))), PiLp.norm_sq_eq_of_L2]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun x _ ↦ by simp [Real.norm_eq_abs, sq])

/-- Explicit positive constant `∏ t : Fin m, (1 + ‖WithLp.toLp 2 (u t)‖)` governing local
telescoping stability of the `m`-mode outer product around `u`. -/
noncomputable def outerProdPerturbConst {m : ℕ} {Θ : Fin m → Type*} [∀ t, Fintype (Θ t)]
    (u : (t : Fin m) → Θ t → ℝ) : ℝ :=
  ∏ t : Fin m, (1 + ‖WithLp.toLp 2 (u t)‖)

theorem outerProdPerturbConst_def {m : ℕ} {Θ : Fin m → Type*} [∀ t, Fintype (Θ t)]
    (u : (t : Fin m) → Θ t → ℝ) :
    outerProdPerturbConst u = ∏ t : Fin m, (1 + ‖WithLp.toLp 2 (u t)‖) := by rfl

/-- `outerProdPerturbConst u` is strictly positive for every mode tuple `u`. -/
theorem outerProdPerturbConst_pos {m : ℕ} {Θ : Fin m → Type*} [∀ t, Fintype (Θ t)]
    (u : (t : Fin m) → Θ t → ℝ) :
    0 < outerProdPerturbConst u := by
  rw [outerProdPerturbConst_def]
  exact Finset.prod_pos fun t _ ↦ by positivity

/-- Helper factoring `frobeniusNorm` of a difference of `m + 1`-mode outer products that share the
same last factor `u (Fin.last m)`. -/
private lemma frobeniusNorm_outerProd_update_last_sub {m : ℕ} {Θ : Fin (m + 1) → Type*}
    [∀ t, Fintype (Θ t)] (u u' : (t : Fin (m + 1)) → Θ t → ℝ) :
    frobeniusNorm (outerProd (Function.update u' (Fin.last m) (u (Fin.last m))) - outerProd u) =
      frobeniusNorm (outerProd (fun t : Fin m ↦ u' t.castSucc) -
        outerProd (fun t : Fin m ↦ u t.castSucc)) * ‖WithLp.toLp 2 (u (Fin.last m))‖ := by
  set w := Function.update u' (Fin.last m) (u (Fin.last m))
  let u₀ : (t : Fin m) → Θ t.castSucc → ℝ := fun t ↦ u t.castSucc
  let u'₀ : (t : Fin m) → Θ t.castSucc → ℝ := fun t ↦ u' t.castSucc
  have hsq :
      frobeniusNorm (outerProd w - outerProd u) ^ 2 =
        (frobeniusNorm (outerProd u'₀ - outerProd u₀) * ‖WithLp.toLp 2 (u (Fin.last m))‖) ^ 2 := by
    rw [sq_frobeniusNorm, mul_pow, sq_frobeniusNorm, frobeniusInner_def, frobeniusInner_def,
      PiLp.norm_sq_eq_of_L2, ← (Fin.snocEquiv Θ).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun θ₀ _ ↦ ?_
    have hw_eval : outerProd w (Fin.snocEquiv Θ (x, θ₀)) =
        outerProd u'₀ θ₀ * u (Fin.last m) x := by
      rw [outerProd_apply, Fin.prod_univ_castSucc, outerProd_apply]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        change w t.castSucc (Fin.snoc θ₀ x t.castSucc) = u'₀ t (θ₀ t)
        rw [Fin.snoc_castSucc, show w t.castSucc = u' t.castSucc from
          Function.update_of_ne (Fin.castSucc_ne_last t) _ _]
      · change w (Fin.last m) (Fin.snoc θ₀ x (Fin.last m)) = u (Fin.last m) x
        rw [Fin.snoc_last, show w (Fin.last m) = u (Fin.last m) from
          Function.update_self (Fin.last m) _ _]
    have hu_eval : outerProd u (Fin.snocEquiv Θ (x, θ₀)) =
        outerProd u₀ θ₀ * u (Fin.last m) x := by
      rw [outerProd_apply, Fin.prod_univ_castSucc, outerProd_apply]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        change u t.castSucc (Fin.snoc θ₀ x t.castSucc) = u₀ t (θ₀ t)
        rw [Fin.snoc_castSucc]
      · change u (Fin.last m) (Fin.snoc θ₀ x (Fin.last m)) = u (Fin.last m) x
        rw [Fin.snoc_last]
    simp only [Pi.sub_apply, hw_eval, hu_eval, Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (frobeniusNorm_nonneg _) (norm_nonneg _))).mp hsq

/-- **Explicit multilinear outer-product perturbation bound**: whenever
`‖WithLp.toLp 2 (u' t - u t)‖ ≤ 1` for every mode `t : Fin m`,
`frobeniusNorm (outerProd u' - outerProd u) ≤
outerProdPerturbConst u * ∑ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖`. -/
theorem frobeniusNorm_outerProd_sub_le {m : ℕ} {Θ : Fin m → Type*} [∀ t, Fintype (Θ t)]
    (u u' : (t : Fin m) → Θ t → ℝ)
    (hpert : ∀ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖ ≤ 1) :
    frobeniusNorm (outerProd u' - outerProd u) ≤
      outerProdPerturbConst u * ∑ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖ := by
  induction m with
  | zero =>
    have heq : outerProd u' = outerProd u := by ext θ; simp [outerProd_apply]
    simp [heq]
  | succ m ih =>
    set w := Function.update u' (Fin.last m) (u (Fin.last m))
    let u₀ : (t : Fin m) → Θ t.castSucc → ℝ := fun t ↦ u t.castSucc
    let u'₀ : (t : Fin m) → Θ t.castSucc → ℝ := fun t ↦ u' t.castSucc
    have hsplit : outerProd u' - outerProd u =
        (outerProd u' - outerProd w) + (outerProd w - outerProd u) := by abel
    have hpiece1_eq :
        outerProd u' - outerProd w =
          outerProd (Function.update u' (Fin.last m) (u' (Fin.last m) - u (Fin.last m))) := by
      have hu'_self : u' = Function.update u' (Fin.last m) (u' (Fin.last m)) :=
        (Function.update_eq_self (Fin.last m) u').symm
      calc outerProd u' - outerProd w
          = outerProdLinearMap (Fin.last m) u' (u' (Fin.last m)) -
              outerProdLinearMap (Fin.last m) u' (u (Fin.last m)) := by
            rw [outerProdLinearMap_apply, outerProdLinearMap_apply, ← hu'_self]
        _ = outerProdLinearMap (Fin.last m) u' (u' (Fin.last m) - u (Fin.last m)) :=
            (map_sub (outerProdLinearMap (Fin.last m) u') _ _).symm
        _ = outerProd (Function.update u' (Fin.last m) (u' (Fin.last m) - u (Fin.last m))) :=
            outerProdLinearMap_apply _ _ _
    have hprod_le :
        (∏ t : Fin m, ‖WithLp.toLp 2 (u' t.castSucc)‖) ≤ outerProdPerturbConst u := by
      rw [outerProdPerturbConst_def, Fin.prod_univ_castSucc]
      have hinit_le :
          (∏ t : Fin m, ‖WithLp.toLp 2 (u' t.castSucc)‖) ≤
            ∏ t : Fin m, (1 + ‖WithLp.toLp 2 (u t.castSucc)‖) := by
        have hterm : ∀ t : Fin m,
            ‖WithLp.toLp 2 (u' t.castSucc)‖ ≤ 1 + ‖WithLp.toLp 2 (u t.castSucc)‖ := by
          intro t
          have hdecomp : WithLp.toLp 2 (u' t.castSucc) =
              WithLp.toLp 2 (u' t.castSucc - u t.castSucc) + WithLp.toLp 2 (u t.castSucc) := by
            ext x; simp
          calc ‖WithLp.toLp 2 (u' t.castSucc)‖
              ≤ ‖WithLp.toLp 2 (u' t.castSucc - u t.castSucc)‖ +
                  ‖WithLp.toLp 2 (u t.castSucc)‖ := by rw [hdecomp]; exact norm_add_le _ _
            _ ≤ 1 + ‖WithLp.toLp 2 (u t.castSucc)‖ :=
              add_le_add (hpert t.castSucc) le_rfl
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hterm a) ihs
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      have hlast_one : 1 ≤ 1 + ‖WithLp.toLp 2 (u (Fin.last m))‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      calc (∏ t : Fin m, ‖WithLp.toLp 2 (u' t.castSucc)‖)
           = (∏ t : Fin m, ‖WithLp.toLp 2 (u' t.castSucc)‖) * 1 := (mul_one _).symm
        _ ≤ (∏ t : Fin m, (1 + ‖WithLp.toLp 2 (u t.castSucc)‖)) *
              (1 + ‖WithLp.toLp 2 (u (Fin.last m))‖) :=
          mul_le_mul hinit_le hlast_one zero_le_one
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
    have hpiece1 :
        frobeniusNorm (outerProd u' - outerProd w) ≤
          outerProdPerturbConst u * ‖WithLp.toLp 2 (u' (Fin.last m) - u (Fin.last m))‖ := by
      rw [hpiece1_eq, frobeniusNorm_outerProd_eq_prod_norm, Fin.prod_univ_castSucc]
      have hupd_init :
          (∏ t : Fin m,
              ‖WithLp.toLp 2
                (Function.update u' (Fin.last m)
                  (u' (Fin.last m) - u (Fin.last m)) t.castSucc)‖) =
            ∏ t : Fin m, ‖WithLp.toLp 2 (u' t.castSucc)‖ :=
        Finset.prod_congr rfl fun t _ ↦ by
          rw [Function.update_of_ne (Fin.castSucc_ne_last t)]
      rw [hupd_init, Function.update_self]
      exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
    have hpiece2 :
        frobeniusNorm (outerProd w - outerProd u) ≤
          outerProdPerturbConst u *
            ∑ t : Fin m, ‖WithLp.toLp 2 (u' t.castSucc - u t.castSucc)‖ := by
      rw [frobeniusNorm_outerProd_update_last_sub]
      have hih := ih u₀ u'₀ (fun t ↦ hpert t.castSucc)
      have hlast_le : ‖WithLp.toLp 2 (u (Fin.last m))‖ ≤ 1 + ‖WithLp.toLp 2 (u (Fin.last m))‖ :=
        by linarith
      have hconst_succ :
          outerProdPerturbConst u₀ * (1 + ‖WithLp.toLp 2 (u (Fin.last m))‖) =
            outerProdPerturbConst u := by
        rw [outerProdPerturbConst_def, outerProdPerturbConst_def, Fin.prod_univ_castSucc]
      calc frobeniusNorm (outerProd u'₀ - outerProd u₀) * ‖WithLp.toLp 2 (u (Fin.last m))‖
          ≤ (outerProdPerturbConst u₀ * ∑ t : Fin m, ‖WithLp.toLp 2 (u'₀ t - u₀ t)‖) *
              (1 + ‖WithLp.toLp 2 (u (Fin.last m))‖) :=
            mul_le_mul hih hlast_le (norm_nonneg _)
              (mul_nonneg (outerProdPerturbConst_pos u₀).le
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        _ = (outerProdPerturbConst u₀ * (1 + ‖WithLp.toLp 2 (u (Fin.last m))‖)) *
              ∑ t : Fin m, ‖WithLp.toLp 2 (u' t.castSucc - u t.castSucc)‖ := by ring
        _ = outerProdPerturbConst u *
              ∑ t : Fin m, ‖WithLp.toLp 2 (u' t.castSucc - u t.castSucc)‖ := by rw [hconst_succ]
    calc frobeniusNorm (outerProd u' - outerProd u)
        ≤ frobeniusNorm (outerProd u' - outerProd w) +
            frobeniusNorm (outerProd w - outerProd u) := by
          rw [hsplit]; exact frobeniusNorm_add_le _ _
      _ ≤ outerProdPerturbConst u * ‖WithLp.toLp 2 (u' (Fin.last m) - u (Fin.last m))‖ +
            outerProdPerturbConst u *
              ∑ t : Fin m, ‖WithLp.toLp 2 (u' t.castSucc - u t.castSucc)‖ :=
          add_le_add hpiece1 hpiece2
      _ = outerProdPerturbConst u * ∑ t : Fin (m + 1), ‖WithLp.toLp 2 (u' t - u t)‖ := by
          rw [Fin.sum_univ_castSucc]
          ring

/-- **Multilinear outer-product perturbation theorem**: for any reference mode tuple
`u : (t : Fin m) → Fin (n t) → ℝ`, there exists `M > 0` depending only on `u` such that for all
`u' : (t : Fin m) → Fin (n t) → ℝ` satisfying `∀ t, ‖WithLp.toLp 2 (u' t - u t)‖ ≤ 1`,
`frobeniusNorm (outerProd u' - outerProd u) ≤ M * ∑ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖`. -/
theorem exists_frobeniusNorm_outerProd_sub_le {m : ℕ} {n : Fin m → ℕ}
    (u : (t : Fin m) → Fin (n t) → ℝ) :
    ∃ M > 0, ∀ u' : (t : Fin m) → Fin (n t) → ℝ,
      (∀ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖ ≤ 1) →
      frobeniusNorm (outerProd u' - outerProd u) ≤
        M * ∑ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖ :=
  ⟨outerProdPerturbConst u, outerProdPerturbConst_pos u,
    fun u' hpert ↦ frobeniusNorm_outerProd_sub_le u u' hpert⟩

/-- Explicit linear-error corollary for `Matrix.outerProd`: if `0 < C₁`, `0 ≤ δ`, `C₁ * δ ≤ 1`, and
`∀ t, ‖WithLp.toLp 2 (u' t - u t)‖ ≤ C₁ * δ`, then
`frobeniusNorm (outerProd u' - outerProd u) ≤ (outerProdPerturbConst u * (m + 1) * C₁) * δ` with
strictly positive constant `outerProdPerturbConst u * (m + 1) * C₁ > 0`. -/
theorem frobeniusNorm_outerProd_sub_le_of_le_mul {m : ℕ} {Θ : Fin m → Type*}
    [∀ t, Fintype (Θ t)] (u u' : (t : Fin m) → Θ t → ℝ)
    {C₁ δ : ℝ} (hC₁ : 0 < C₁) (hδ : 0 ≤ δ) (hC₁δ : C₁ * δ ≤ 1)
    (hpert : ∀ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖ ≤ C₁ * δ) :
    frobeniusNorm (outerProd u' - outerProd u) ≤
      (outerProdPerturbConst u * ((m : ℝ) + 1) * C₁) * δ := by
  have hM_pos : 0 < outerProdPerturbConst u := outerProdPerturbConst_pos u
  have hC₁δ_nn : 0 ≤ C₁ * δ := mul_nonneg hC₁.le hδ
  have hsum_le : (∑ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖) ≤ (m : ℝ) * (C₁ * δ) := by
    calc (∑ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖)
        ≤ ∑ _t : Fin m, C₁ * δ := Finset.sum_le_sum fun t _ ↦ hpert t
      _ = (m : ℝ) * (C₁ * δ) := by simp
  calc frobeniusNorm (outerProd u' - outerProd u)
      ≤ outerProdPerturbConst u * ∑ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖ :=
        frobeniusNorm_outerProd_sub_le u u' fun t ↦ (hpert t).trans hC₁δ
    _ ≤ outerProdPerturbConst u * ((m : ℝ) * (C₁ * δ)) :=
        mul_le_mul_of_nonneg_left hsum_le hM_pos.le
    _ = outerProdPerturbConst u * (m : ℝ) * (C₁ * δ) := by ring
    _ ≤ outerProdPerturbConst u * ((m : ℝ) + 1) * (C₁ * δ) := by
        have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
        gcongr
    _ = (outerProdPerturbConst u * ((m : ℝ) + 1) * C₁) * δ := by ring

/-- Existential linear-error corollary for `Matrix.outerProd`: given
`u : (t : Fin m) → Fin (n t) → ℝ` and `0 < C₁`, there exists an explicit `C₂ > 0` depending only on
`u` and `C₁` such that whenever `0 ≤ δ`, `C₁ * δ ≤ 1`, and
`∀ t, ‖WithLp.toLp 2 (u' t - u t)‖ ≤ C₁ * δ`, one has
`frobeniusNorm (outerProd u' - outerProd u) ≤ C₂ * δ`. -/
theorem exists_frobeniusNorm_outerProd_sub_le_of_le_mul {m : ℕ} {n : Fin m → ℕ}
    (u : (t : Fin m) → Fin (n t) → ℝ) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C₂ > 0, ∀ (u' : (t : Fin m) → Fin (n t) → ℝ) (δ : ℝ),
      0 ≤ δ → C₁ * δ ≤ 1 →
      (∀ t : Fin m, ‖WithLp.toLp 2 (u' t - u t)‖ ≤ C₁ * δ) →
      frobeniusNorm (outerProd u' - outerProd u) ≤ C₂ * δ :=
  ⟨outerProdPerturbConst u * ((m : ℝ) + 1) * C₁,
    mul_pos (mul_pos (outerProdPerturbConst_pos u) (by positivity)) hC₁,
    fun u' δ hδ hC₁δ hpert ↦
      frobeniusNorm_outerProd_sub_le_of_le_mul u u' hC₁ hδ hC₁δ hpert⟩

end OuterProdPerturbation

/-! ### 3. Concrete `Fin 2 × Fin 2` Rank-One Non-Vacuity Benchmarks -/

section Witnesses

/-- Reference left factor `(1, 2)` on `Fin 2` for the `2 × 2` least-squares benchmark. -/
def lsWitnessLeft : Fin 2 → ℝ := ![1, 2]

/-- Reference right factor `(3, 4)` on `Fin 2` for the `2 × 2` least-squares benchmark. -/
def lsWitnessRight : Fin 2 → ℝ := ![3, 4]

/-- Rank-one `2 × 2` benchmark matrix `vecMulVec ![1, 2] ![3, 4] = !![3, 4; 6, 8]`. -/
def lsWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec lsWitnessLeft lsWitnessRight

/-- Partial `3`-entry L-shaped observation set `{(0, 0), (1, 0), (1, 1)}` on `Fin 2 × Fin 2`. -/
def lsWitnessObs : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0), (1, 1)}

/-- Exact observed seminorm of `lsWitnessMatrix` on `lsWitnessObs`: `√(3² + 6² + 8²) = √109`. -/
theorem matObsNorm_lsWitness : matObsNorm lsWitnessMatrix lsWitnessObs = Real.sqrt 109 := by
  rw [matObsNorm_def, lsWitnessObs]
  simp [lsWitnessMatrix, lsWitnessLeft, lsWitnessRight, Matrix.vecMulVec_apply]
  norm_num

/-- `(lsWitnessLeft, lsWitnessRight)` is a rank-one completion of `(lsWitnessMatrix, lsWitnessObs)`,
`lsWitnessObs` is column-full, and all observed entries are nonzero. -/
theorem isMatrixRankOneCompletion_lsWitness :
    IsMatrixRankOneCompletion lsWitnessMatrix lsWitnessObs lsWitnessLeft lsWitnessRight ∧
      IsColFull lsWitnessObs ∧
      ∀ p ∈ lsWitnessObs, lsWitnessMatrix p.1 p.2 ≠ 0 := by
  refine ⟨isMatrixRankOneCompletion_iff.mpr fun p _ ↦ rfl, ?_, ?_⟩
  · rw [isColFull_iff]
    intro j
    fin_cases j
    · exact ⟨0, by simp [lsWitnessObs]⟩
    · exact ⟨1, by simp [lsWitnessObs]⟩
  · intro p hp
    simp only [lsWitnessObs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [lsWitnessMatrix, lsWitnessLeft, lsWitnessRight, Matrix.vecMulVec_apply]

/-- Closed-form least squares `colLeastSquaresVec` on `(lsWitnessMatrix, lsWitnessObs)` recovers
`lsWitnessRight = ![3, 4]` exactly. -/
theorem colLeastSquaresVec_lsWitness_eq :
    colLeastSquaresVec lsWitnessMatrix lsWitnessObs lsWitnessLeft = lsWitnessRight := by
  obtain ⟨hcomp, hfull, hne⟩ := isMatrixRankOneCompletion_lsWitness
  exact colLeastSquaresVec_eq_of_completion hcomp hfull hne

/-- `lsWitnessRight` is the unique least-squares minimizer for `(lsWitnessMatrix, lsWitnessObs)`
given `lsWitnessLeft`. -/
theorem isColLeastSquaresMinimizer_lsWitness_iff (u : Fin 2 → ℝ) :
    IsColLeastSquaresMinimizer lsWitnessMatrix lsWitnessObs lsWitnessLeft u ↔
      u = lsWitnessRight := by
  obtain ⟨hcomp, hfull, hne⟩ := isMatrixRankOneCompletion_lsWitness
  exact isColLeastSquaresMinimizer_iff_eq_of_completion hcomp hfull hne

/-- Non-vacuity benchmark witnessing simultaneous satisfaction of the system-matrix spectral bound
and least-squares perturbation stability on `(lsWitnessMatrix, lsWitnessObs)`. -/
theorem lsWitness_perturbation_nonvacuous :
    (0 < extractableSysPerturbConst lsWitnessObs ∧
      ∀ δA : Matrix (Fin 2) (Fin 2) ℝ,
        maxSingularValue
            (extractableSysMatrix (lsWitnessMatrix + δA) lsWitnessObs -
              extractableSysMatrix lsWitnessMatrix lsWitnessObs) ≤
          extractableSysPerturbConst lsWitnessObs * matObsNorm δA lsWitnessObs) ∧
    ∃ ε > 0, ∃ L > 0,
      ∀ (A' : Matrix (Fin 2) (Fin 2) ℝ) (w' u' : Fin 2 → ℝ),
        matObsNorm (A' - lsWitnessMatrix) lsWitnessObs < ε →
        ‖WithLp.toLp 2 (w' - lsWitnessLeft)‖ < ε →
        IsColLeastSquaresMinimizer A' lsWitnessObs w' u' →
        u' = colLeastSquaresVec A' lsWitnessObs w' ∧
          ‖WithLp.toLp 2 (u' - lsWitnessRight)‖ ≤
            L * (matObsNorm (A' - lsWitnessMatrix) lsWitnessObs +
              ‖WithLp.toLp 2 (w' - lsWitnessLeft)‖) := by
  obtain ⟨hcomp, hfull, hne⟩ := isMatrixRankOneCompletion_lsWitness
  exact ⟨⟨extractableSysPerturbConst_pos lsWitnessObs,
      fun δA ↦ extractableSysMatrix_sub_maxSingularValue_le lsWitnessMatrix δA lsWitnessObs⟩,
    exists_colLeastSquares_perturbation_bound hcomp hfull hne⟩

/-- Non-vacuity benchmark for `frobeniusNorm_outerProd_sub_le` on a nontrivial `2`-mode perturbed
factor tuple on `(Fin 2 → Fin 2) → ℝ`. -/
theorem lsWitness_outerProd_perturbation_nonvacuous :
    ∃ u u' : (t : Fin 2) → Fin 2 → ℝ,
      outerProd u' ≠ outerProd u ∧
      (∀ t : Fin 2, ‖WithLp.toLp 2 (u' t - u t)‖ ≤ 1) ∧
      frobeniusNorm (outerProd u' - outerProd u) ≤
        outerProdPerturbConst u * ∑ t : Fin 2, ‖WithLp.toLp 2 (u' t - u t)‖ := by
  let u : (t : Fin 2) → Fin 2 → ℝ := ![lsWitnessLeft, lsWitnessRight]
  let u' : (t : Fin 2) → Fin 2 → ℝ := ![![(3 : ℝ) / 2, 2], ![3, 4]]
  have hpert : ∀ t : Fin 2, ‖WithLp.toLp 2 (u' t - u t)‖ ≤ 1 := by
    intro t
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
    fin_cases t <;>
      simp [u, u', lsWitnessLeft, lsWitnessRight, Fin.sum_univ_two, Real.norm_eq_abs]
    norm_num
  have hne : outerProd u' ≠ outerProd u := by
    intro heq
    have h0 := congrFun heq (fun _ ↦ 0)
    simp [outerProd_apply, Fin.prod_univ_two, u, u', lsWitnessLeft, lsWitnessRight] at h0
    norm_num at h0
  exact ⟨u, u', hne, hpert, frobeniusNorm_outerProd_sub_le u u' hpert⟩

end Witnesses

end Papers.arxiv_2604_23104
