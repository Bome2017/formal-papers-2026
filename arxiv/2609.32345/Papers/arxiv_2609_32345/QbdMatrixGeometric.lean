module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Uri Yechiali,
   "Equilibrium Joining Strategies for Queues in Two-Phase Random Environment",
   arXiv:2609.32345 (v1), https://arxiv.org/abs/2609.32345v1. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2609_32345.QueueDynamics

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Quasi-Birth-and-Death Matrix-Geometric Stationary Distribution and Singular-Perturbation Limits

Matrix-geometric stationary theory and singular-perturbation limits on `Fin 2 × ℕ` for an
infinite-buffer `M/M/1`-type queue operating in a two-phase continuous-time Markov environment:
geometric queue distributions (`geomQueueDist`), `2 × 2` QBD rate blocks on `Fin 2`, Neuts's
minimal nonnegative rate matrix `qbdRateMatrix` via monotone fixed-point iteration and a
continuity drift sub-eigenvector construction, the matrix-geometric stationary distribution
`p_n = p_0 R^n` (`qbdStationaryDist`), and pointwise convergence in both rapid-oscillation and
slow-transition singular-perturbation regimes.

## Main declarations

* **Geometric queue distribution**: `geomQueueDist`, `geomQueueDist_nonneg`,
  `hasSum_geomQueueDist`, `tsum_geomQueueDist`, `hasSum_succ_mul_geomQueueDist`,
  `tsum_succ_mul_geomQueueDist`.
* **Two-phase QBD `2 × 2` rate blocks**: `qbdUpBlock`, `qbdDiagBlock`, `qbdDownBlock`,
  `qbdBoundaryBlock`, `qbdUpBlock_add_qbdDiagBlock_add_qbdDownBlock`, `qbdBoundaryBlock_eq`,
  `det_neg_qbdDiagBlock_pos`, `isUnit_neg_qbdDiagBlock`, `inv_neg_qbdDiagBlock_pos`.
* **Neuts's minimal nonnegative rate matrix**: `qbdRateIter`, `qbdRateIter_nonneg`,
  `qbdRateIter_mono_step`, `qbdRateIter_le_of_quad_eq`, `qbdRateMatrix`, `tendsto_qbdRateIter`,
  `qbdRateMatrix_nonneg`, `qbdRateMatrix_quad_eq`, `qbdRateMatrix_le_of_quad_eq`,
  `exists_geom_bound_qbdRateMatrix_pow`, `isUnit_one_sub_qbdRateMatrix`,
  `hasSum_qbdRateMatrix_pow`, `one_sub_qbdRateMatrix_mul_boundary`, `qbdRateMatrix_mulVec_mu`.
* **Matrix-geometric stationary distribution**: `qbdStationaryZero`, `qbdStationaryDist`,
  `qbdStationaryZero_pos`, `qbdStationaryDist_nonneg`, `hasSum_qbdStationaryDist`,
  `tsum_qbdStationaryDist`, `isTwoPhaseQueueStationary_qbdStationaryDist`,
  `isTwoPhaseQueueStationary_qbdStationaryDist_one`.
* **Rapid and slow singular-perturbation limits**:
  `eventually_qbdStationaryDist_le_geom_rapid`, `tendsto_qbdStationaryDist_rapid`,
  `eventually_qbdStationaryDist_le_geom_slow`, `tendsto_qbdRateMatrix_slow`,
  `tendsto_qbdStationaryDist_slow`.

## Source correspondence

Corresponds to Konstantin Avrachenkov and Uri Yechiali, *"Equilibrium Joining Strategies for Queues
in Two-Phase Random Environment"*, `arXiv:2609.32345v1` (`StrategicEnvConfarxiv.tex`):
* Section 4.1 and Section 5.1:
  `geomQueueDist`, `hasSum_geomQueueDist`, `tsum_geomQueueDist`, `hasSum_succ_mul_geomQueueDist`,
  `tsum_succ_mul_geomQueueDist`, `eventually_qbdStationaryDist_le_geom_rapid`,
  `tendsto_qbdStationaryDist_rapid`.
* Section 4.2 and Section 5.2:
  `eventually_qbdStationaryDist_le_geom_slow`, `tendsto_qbdRateMatrix_slow`,
  `tendsto_qbdStationaryDist_slow`.
* Section 6 (Numerical example, QBD matrix-geometric distribution $p_n = p_0 \mathcal{R}^n$ for
  finite switching rates, lines 926–941): `qbdUpBlock`, `qbdDiagBlock`, `qbdDownBlock`,
  `qbdBoundaryBlock`, `qbdRateIter`, `qbdRateMatrix`, `qbdRateMatrix_quad_eq`,
  `qbdRateMatrix_le_of_quad_eq`, `qbdStationaryZero`, `qbdStationaryDist`,
  `qbdStationaryZero_pos`, `isTwoPhaseQueueStationary_qbdStationaryDist`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32345

open Filter Finset ProbabilityTheory
open scoped Matrix Topology

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma sum_fin_two_otherPhase {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) (i : Fin 2) :
    ∑ j : Fin 2, f j = f i + f (otherPhase i) := by
  rcases fin_two_cases i with rfl | rfl <;> simp [Fin.sum_univ_two, add_comm]

/-! ### 1. Geometric queue distribution (`geomQueueDist`) -/

section GeomQueueDist

/-- Geometric stationary queue-length probability mass function `(1 - ρ) * ρ ^ n` on `ℕ` at traffic
intensity `ρ`. -/
noncomputable def geomQueueDist (ρ : ℝ) (n : ℕ) : ℝ := (1 - ρ) * ρ ^ n
theorem geomQueueDist_def (ρ : ℝ) (n : ℕ) : geomQueueDist ρ n = (1 - ρ) * ρ ^ n := rfl
@[simp, grind =] theorem geomQueueDist_apply (ρ : ℝ) (n : ℕ) :
    geomQueueDist ρ n = (1 - ρ) * ρ ^ n := rfl

/-- Pointwise nonnegativity of `geomQueueDist ρ n` for `0 ≤ ρ ≤ 1`. -/
theorem geomQueueDist_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (n : ℕ) :
    0 ≤ geomQueueDist ρ n := mul_nonneg (sub_nonneg.mpr hρ1) (pow_nonneg hρ0 n)

/-- Normalization series `HasSum (geomQueueDist ρ) 1` for `0 ≤ ρ < 1`. -/
theorem hasSum_geomQueueDist {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (geomQueueDist ρ) 1 := by
  rw [show (1 : ℝ) = (1 - ρ) * (1 - ρ)⁻¹ from (mul_inv_cancel₀ (sub_ne_zero.mpr hρ1.ne')).symm]
  exact ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (1 - ρ)).congr_fun fun _ ↦ rfl

/-- Summability of `geomQueueDist ρ` for `0 ≤ ρ < 1`. -/
theorem summable_geomQueueDist {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (geomQueueDist ρ) := (hasSum_geomQueueDist hρ0 hρ1).summable

/-- Total-mass identity `∑' n, geomQueueDist ρ n = 1` for `0 ≤ ρ < 1`. -/
theorem tsum_geomQueueDist {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n, geomQueueDist ρ n = 1 := (hasSum_geomQueueDist hρ0 hρ1).tsum_eq

/-- Mean customer-count series `HasSum (fun n ↦ (n + 1 : ℝ) * geomQueueDist ρ n) (1 - ρ)⁻¹` for
`0 ≤ ρ < 1`. -/
theorem hasSum_succ_mul_geomQueueDist {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * geomQueueDist ρ n) (1 - ρ)⁻¹ := by
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
  have hchoose := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm).mul_left (1 - ρ)
  rw [show (1 - ρ) * (1 / (1 - ρ) ^ (1 + 1)) = (1 - ρ)⁻¹ by field_simp [h1ρ]] at hchoose
  exact hchoose.congr_fun fun n ↦ by
    rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, geomQueueDist_apply]; ring

/-- `tsum` evaluation `∑' n : ℕ, (n + 1 : ℝ) * geomQueueDist ρ n = (1 - ρ)⁻¹` for `0 ≤ ρ < 1`. -/
theorem tsum_succ_mul_geomQueueDist {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, (n + 1 : ℝ) * geomQueueDist ρ n = (1 - ρ)⁻¹ :=
  (hasSum_succ_mul_geomQueueDist hρ0 hρ1).tsum_eq

end GeomQueueDist

/-! ### 2. Two-phase QBD `2 × 2` rate blocks (`Fin 2`) -/

section QbdBlocks

/-- Upward level-transition rate block `diag(effLam)` of the two-phase QBD generator. -/
def qbdUpBlock (effLam : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal effLam
theorem qbdUpBlock_def (effLam : Fin 2 → ℝ) : qbdUpBlock effLam = Matrix.diagonal effLam := rfl
@[simp, grind =] theorem qbdUpBlock_apply (effLam : Fin 2 → ℝ) (i j : Fin 2) :
    qbdUpBlock effLam i j = if j = i then effLam i else 0 := by
  rw [qbdUpBlock_def, Matrix.diagonal_apply]
  rcases eq_or_ne j i with rfl | h; · simp
  · simp [h, h.symm]

/-- Interior intra-level diagonal rate block `twoPhaseEnvGen eta - diag(effLam + mu)` of the
two-phase QBD generator. -/
def qbdDiagBlock (effLam mu eta : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoPhaseEnvGen eta - Matrix.diagonal (fun i ↦ effLam i + mu i)
theorem qbdDiagBlock_def (effLam mu eta : Fin 2 → ℝ) :
    qbdDiagBlock effLam mu eta =
      twoPhaseEnvGen eta - Matrix.diagonal (fun i ↦ effLam i + mu i) := rfl
@[simp, grind =] theorem qbdDiagBlock_apply (effLam mu eta : Fin 2 → ℝ) (i j : Fin 2) :
    qbdDiagBlock effLam mu eta i j = if j = i then -(effLam i + mu i + eta i) else eta i := by
  rw [qbdDiagBlock_def, Matrix.sub_apply, twoPhaseEnvGen_apply, Matrix.diagonal_apply]
  rcases eq_or_ne j i with rfl | h
  · simp; ring
  · simp [h, h.symm]

/-- Downward service-completion rate block `diag(mu)` of the two-phase QBD generator. -/
def qbdDownBlock (mu : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal mu
theorem qbdDownBlock_def (mu : Fin 2 → ℝ) : qbdDownBlock mu = Matrix.diagonal mu := rfl
@[simp, grind =] theorem qbdDownBlock_apply (mu : Fin 2 → ℝ) (i j : Fin 2) :
    qbdDownBlock mu i j = if j = i then mu i else 0 := by
  rw [qbdDownBlock_def, Matrix.diagonal_apply]
  rcases eq_or_ne j i with rfl | h; · simp
  · simp [h, h.symm]

/-- Level-`0` boundary rate block `twoPhaseEnvGen eta - diag(effLam)` of the two-phase QBD
generator. -/
def qbdBoundaryBlock (effLam eta : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoPhaseEnvGen eta - Matrix.diagonal effLam
theorem qbdBoundaryBlock_def (effLam eta : Fin 2 → ℝ) :
    qbdBoundaryBlock effLam eta = twoPhaseEnvGen eta - Matrix.diagonal effLam := rfl
@[simp, grind =] theorem qbdBoundaryBlock_apply (effLam eta : Fin 2 → ℝ) (i j : Fin 2) :
    qbdBoundaryBlock effLam eta i j = if j = i then -(effLam i + eta i) else eta i := by
  rw [qbdBoundaryBlock_def, Matrix.sub_apply, twoPhaseEnvGen_apply, Matrix.diagonal_apply]
  rcases eq_or_ne j i with rfl | h
  · simp; ring
  · simp [h, h.symm]

/-- Summing the upward, diagonal, and downward QBD rate blocks recovers `twoPhaseEnvGen eta`. -/
theorem qbdUpBlock_add_qbdDiagBlock_add_qbdDownBlock (effLam mu eta : Fin 2 → ℝ) :
    qbdUpBlock effLam + qbdDiagBlock effLam mu eta + qbdDownBlock mu = twoPhaseEnvGen eta := by
  ext i j; simp only [Matrix.add_apply, qbdUpBlock_apply, qbdDiagBlock_apply, qbdDownBlock_apply,
    twoPhaseEnvGen_apply]; split_ifs <;> ring

/-- Decomposition of the level-`0` boundary block as `qbdDiagBlock effLam mu eta + qbdDownBlock mu`.
-/
theorem qbdBoundaryBlock_eq (effLam mu eta : Fin 2 → ℝ) :
    qbdBoundaryBlock effLam eta = qbdDiagBlock effLam mu eta + qbdDownBlock mu := by
  ext i j; simp only [Matrix.add_apply, qbdBoundaryBlock_apply, qbdDiagBlock_apply,
    qbdDownBlock_apply]; split_ifs <;> ring

private lemma det_neg_qbdDiagBlock_eq (effLam mu eta : Fin 2 → ℝ) :
    (-qbdDiagBlock effLam mu eta).det = (effLam 0 + mu 0) * (effLam 1 + mu 1) +
      eta 0 * (effLam 1 + mu 1) + eta 1 * (effLam 0 + mu 0) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.neg_apply, qbdDiagBlock_apply, ↓reduceIte, one_ne_zero, zero_ne_one]; ring

/-- Under nonnegative effective arrival rates and strictly positive service and switching rates,
`(-qbdDiagBlock effLam mu eta).det` is strictly positive. -/
theorem det_neg_qbdDiagBlock_pos {effLam mu eta : Fin 2 → ℝ} (heff : ∀ i, 0 ≤ effLam i)
    (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i) :
    0 < (-qbdDiagBlock effLam mu eta).det := by
  rw [det_neg_qbdDiagBlock_eq]
  have h0 := add_pos_of_nonneg_of_pos (heff 0) (hmu 0)
  have h1 := add_pos_of_nonneg_of_pos (heff 1) (hmu 1)
  exact add_pos (add_pos (mul_pos h0 h1) (mul_pos (heta 0) h1)) (mul_pos (heta 1) h0)

/-- Nonsingularity of `-qbdDiagBlock effLam mu eta` under `0 ≤ effLam`, `0 < mu`, and `0 < eta`. -/
theorem isUnit_neg_qbdDiagBlock {effLam mu eta : Fin 2 → ℝ} (heff : ∀ i, 0 ≤ effLam i)
    (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i) :
    IsUnit (-qbdDiagBlock effLam mu eta) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_neg_qbdDiagBlock_pos heff hmu heta).ne'.isUnit

private lemma inv_neg_qbdDiagBlock_eq_of_det_ne_zero {effLam mu eta : Fin 2 → ℝ}
    (hdet : (-qbdDiagBlock effLam mu eta).det ≠ 0) :
    (-qbdDiagBlock effLam mu eta)⁻¹ =
      ((-qbdDiagBlock effLam mu eta).det)⁻¹ • Matrix.of fun i j ↦
        if j = i then effLam (otherPhase i) + mu (otherPhase i) + eta (otherPhase i)
        else eta i := by
  let d := (-qbdDiagBlock effLam mu eta).det
  refine Matrix.inv_eq_right_inv ?_
  have hd_eq : (effLam 0 + mu 0 + eta 0) * (effLam 1 + mu 1 + eta 1) - eta 0 * eta 1 = d := by
    dsimp only [d]; rw [det_neg_qbdDiagBlock_eq]; ring
  ext i j; rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, qbdDiagBlock_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, otherPhase_zero, otherPhase_one,
      ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, neg_neg]
  · field_simp [hdet]; linear_combination hd_eq
  · ring
  · ring
  · field_simp [hdet]; linear_combination hd_eq

/-- Entrywise strict positivity of `(-qbdDiagBlock effLam mu eta)⁻¹` under `0 ≤ effLam`, `0 < mu`,
and `0 < eta`. -/
theorem inv_neg_qbdDiagBlock_pos {effLam mu eta : Fin 2 → ℝ} (heff : ∀ i, 0 ≤ effLam i)
    (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i) (i j : Fin 2) :
    0 < (-qbdDiagBlock effLam mu eta)⁻¹ i j := by
  have hdet := det_neg_qbdDiagBlock_pos heff hmu heta
  rw [inv_neg_qbdDiagBlock_eq_of_det_ne_zero hdet.ne']
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  refine mul_pos (inv_pos.mpr hdet) ?_
  split_ifs
  · exact add_pos (add_pos_of_nonneg_of_pos (heff _) (hmu _)) (heta _)
  · exact heta i

end QbdBlocks

/-! ### 3. Neuts's minimal nonnegative rate matrix (`qbdRateMatrix`) -/

section QbdRateMatrix

/-- Fixed-point iterates `R_0 = 0`, `R_{k+1} = (A_0 + R_k^2 A_2) (-A_1)⁻¹` approximating Neuts's
minimal nonnegative QBD rate matrix. -/
noncomputable def qbdRateIter (effLam mu eta : Fin 2 → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 0
  | k + 1 => (qbdUpBlock effLam + qbdRateIter effLam mu eta k ^ 2 * qbdDownBlock mu) *
      (-qbdDiagBlock effLam mu eta)⁻¹

@[simp, grind =] theorem qbdRateIter_zero (effLam mu eta : Fin 2 → ℝ) :
    qbdRateIter effLam mu eta 0 = 0 := rfl

@[simp, grind =] theorem qbdRateIter_succ (effLam mu eta : Fin 2 → ℝ) (k : ℕ) :
    qbdRateIter effLam mu eta (k + 1) =
      (qbdUpBlock effLam + qbdRateIter effLam mu eta k ^ 2 * qbdDownBlock mu) *
        (-qbdDiagBlock effLam mu eta)⁻¹ := rfl

private lemma mul_apply_nonneg_fin_two {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : Fin 2) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]; exact sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

private lemma pow_apply_nonneg_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ (n : ℕ) (i j : Fin 2), 0 ≤ (A ^ n) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | n + 1, i, j => by
    rw [pow_succ]; exact mul_apply_nonneg_fin_two (pow_apply_nonneg_fin_two hA n) hA i j

private lemma mul_apply_mono_of_nonneg_fin_two {A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hA₁ : ∀ i j, 0 ≤ A₁ i j) (hB₁ : ∀ i j, 0 ≤ B₁ i j)
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ i j, B₁ i j ≤ B₂ i j) (i j : Fin 2) :
    (A₁ * B₁) i j ≤ (A₂ * B₂) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sum_le_sum fun k _ ↦ mul_le_mul (hA i k) (hB k j) (hB₁ k j) ((hA₁ i k).trans (hA i k))

private lemma vecMul_mono_of_nonneg_fin_two {u v : Fin 2 → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (huv : ∀ i, u i ≤ v i) (j : Fin 2) : (u ᵥ* M) j ≤ (v ᵥ* M) j := by
  simp only [Matrix.vecMul, dotProduct]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (huv i) (hM i j)

private lemma qbdUpBlock_nonneg {effLam : Fin 2 → ℝ} (heff : ∀ i, 0 ≤ effLam i) (i j : Fin 2) :
    0 ≤ qbdUpBlock effLam i j := by rw [qbdUpBlock_apply]; split_ifs; exacts [heff i, le_rfl]

private lemma qbdDownBlock_nonneg {mu : Fin 2 → ℝ} (hmu : ∀ i, 0 ≤ mu i) (i j : Fin 2) :
    0 ≤ qbdDownBlock mu i j := by rw [qbdDownBlock_apply]; split_ifs; exacts [hmu i, le_rfl]

private lemma qbdRateStep_mono {effLam mu eta : Fin 2 → ℝ} (heff : ∀ i, 0 ≤ effLam i)
    (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i) {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hXY : ∀ i j, X i j ≤ Y i j) (i j : Fin 2) :
    ((qbdUpBlock effLam + X ^ 2 * qbdDownBlock mu) * (-qbdDiagBlock effLam mu eta)⁻¹) i j ≤
      ((qbdUpBlock effLam + Y ^ 2 * qbdDownBlock mu) * (-qbdDiagBlock effLam mu eta)⁻¹) i j := by
  have hsq_nn := pow_apply_nonneg_fin_two hX 2
  have hdown := qbdDownBlock_nonneg (fun c ↦ (hmu c).le)
  exact mul_apply_mono_of_nonneg_fin_two
    (fun a b ↦ add_nonneg (qbdUpBlock_nonneg heff a b)
      (mul_apply_nonneg_fin_two hsq_nn hdown a b))
    (fun a b ↦ (inv_neg_qbdDiagBlock_pos heff hmu heta a b).le)
    (fun a b ↦ add_le_add le_rfl (mul_apply_mono_of_nonneg_fin_two hsq_nn hdown
      (fun c d ↦ by rw [sq, sq]; exact mul_apply_mono_of_nonneg_fin_two hX hX hXY hXY c d)
      (fun _ _ ↦ le_rfl) a b))
    (fun _ _ ↦ le_rfl) i j

section IteratesOrder

variable {effLam mu eta : Fin 2 → ℝ}

/-- Entrywise nonnegativity of all Neuts rate-matrix iterates `qbdRateIter`. -/
theorem qbdRateIter_nonneg (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) : ∀ (k : ℕ) (i j : Fin 2), 0 ≤ qbdRateIter effLam mu eta k i j
  | 0, _, _ => le_rfl
  | k + 1, i, j => by
    rw [qbdRateIter_succ]
    exact mul_apply_nonneg_fin_two
      (fun a b ↦ add_nonneg (qbdUpBlock_nonneg heff a b)
        (mul_apply_nonneg_fin_two
          (pow_apply_nonneg_fin_two (qbdRateIter_nonneg heff hmu heta k) 2)
          (qbdDownBlock_nonneg (fun c ↦ (hmu c).le)) a b))
      (fun a b ↦ (inv_neg_qbdDiagBlock_pos heff hmu heta a b).le) i j

/-- One-step entrywise monotonicity `qbdRateIter k i j ≤ qbdRateIter (k + 1) i j`. -/
theorem qbdRateIter_mono_step (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) :
    ∀ (k : ℕ) (i j : Fin 2),
      qbdRateIter effLam mu eta k i j ≤ qbdRateIter effLam mu eta (k + 1) i j
  | 0, i, j => (qbdRateIter_nonneg heff hmu heta 1 i j).trans_eq' (by simp)
  | k + 1, i, j => qbdRateStep_mono heff hmu heta (qbdRateIter_nonneg heff hmu heta k)
      (qbdRateIter_mono_step heff hmu heta k) i j

/-- Entrywise monotonicity of `k ↦ qbdRateIter effLam mu eta k i j`. -/
theorem qbdRateIter_mono (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) (i j : Fin 2) :
    Monotone (fun k : ℕ ↦ qbdRateIter effLam mu eta k i j) :=
  monotone_nat_of_le_succ fun k ↦ qbdRateIter_mono_step heff hmu heta k i j

/-- Every entrywise-nonnegative solution `S` of `A_0 + S * A_1 + S^2 * A_2 = 0` entrywise dominates
all iterates `qbdRateIter effLam mu eta k`. -/
theorem qbdRateIter_le_of_quad_eq (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS_nonneg : ∀ i j, 0 ≤ S i j)
    (hS_eq : qbdUpBlock effLam + S * qbdDiagBlock effLam mu eta + S ^ 2 * qbdDownBlock mu = 0) :
    ∀ (k : ℕ) (i j : Fin 2), qbdRateIter effLam mu eta k i j ≤ S i j := by
  have hdet := (det_neg_qbdDiagBlock_pos heff hmu heta).ne'.isUnit
  have hS_fp : (qbdUpBlock effLam + S ^ 2 * qbdDownBlock mu) * (-qbdDiagBlock effLam mu eta)⁻¹ =
      S := by
    have hlin : qbdUpBlock effLam + S ^ 2 * qbdDownBlock mu =
        S * (-qbdDiagBlock effLam mu eta) := by
      ext a b; have hab := congr_fun (congr_fun hS_eq a) b
      simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.zero_apply] at hab ⊢
      linarith
    rw [hlin, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  intro k; induction k with
  | zero => intro i j; simp [hS_nonneg i j]
  | succ k ih =>
    intro i j; rw [qbdRateIter_succ, ← hS_fp]
    exact qbdRateStep_mono heff hmu heta (qbdRateIter_nonneg heff hmu heta k) ih i j

end IteratesOrder

private lemma vecMul_qbdRateIter_le_smul {effLam mu eta u : Fin 2 → ℝ} {r : ℝ}
    (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (hu : ∀ i, 0 ≤ u i) (hr : 0 ≤ r)
    (hsub : ∀ j, (u ᵥ* (qbdUpBlock effLam + r • qbdDiagBlock effLam mu eta +
      (r ^ 2) • qbdDownBlock mu)) j ≤ 0) :
    ∀ (k : ℕ) (j : Fin 2), (u ᵥ* qbdRateIter effLam mu eta k) j ≤ r * u j := by
  let invD := (-qbdDiagBlock effLam mu eta)⁻¹
  have hdet := (det_neg_qbdDiagBlock_pos heff hmu heta).ne'.isUnit
  have hinv_nn : ∀ a b, 0 ≤ invD a b := fun a b ↦ (inv_neg_qbdDiagBlock_pos heff hmu heta a b).le
  have hstep_base (j : Fin 2) :
      ((u ᵥ* (qbdUpBlock effLam + (r ^ 2) • qbdDownBlock mu)) ᵥ* invD) j ≤ r * u j := by
    have hle (l : Fin 2) : (u ᵥ* (qbdUpBlock effLam + (r ^ 2) • qbdDownBlock mu)) l ≤
        ((r • u) ᵥ* (-qbdDiagBlock effLam mu eta)) l := by
      have hl := hsub l
      simp only [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_neg, Matrix.smul_vecMul,
        Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hl ⊢; linarith
    have hmul := vecMul_mono_of_nonneg_fin_two hinv_nn hle j
    rwa [Matrix.vecMul_vecMul (r • u), Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
      Pi.smul_apply, smul_eq_mul] at hmul
  intro k; induction k with
  | zero => intro j; simp only [qbdRateIter_zero, Matrix.vecMul_zero, Pi.zero_apply]; exact
      mul_nonneg hr (hu j)
  | succ k ih =>
    intro j; let Rk := qbdRateIter effLam mu eta k
    have hRk_nn := qbdRateIter_nonneg heff hmu heta k
    have hRk_sq (l : Fin 2) : (u ᵥ* (Rk ^ 2)) l ≤ r ^ 2 * u l := by
      rw [sq, ← Matrix.vecMul_vecMul]
      calc ((u ᵥ* Rk) ᵥ* Rk) l ≤ ((r • u) ᵥ* Rk) l := vecMul_mono_of_nonneg_fin_two hRk_nn ih l
        _ = r * (u ᵥ* Rk) l := by rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
        _ ≤ r * (r * u l) := mul_le_mul_of_nonneg_left (ih l) hr
        _ = r ^ 2 * u l := by ring
    have hmid (l : Fin 2) : (u ᵥ* (qbdUpBlock effLam + Rk ^ 2 * qbdDownBlock mu)) l ≤
        (u ᵥ* (qbdUpBlock effLam + (r ^ 2) • qbdDownBlock mu)) l := by
      simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, Matrix.vecMul_smul,
        ← Matrix.smul_vecMul, Pi.add_apply]
      exact add_le_add le_rfl
        (vecMul_mono_of_nonneg_fin_two (qbdDownBlock_nonneg fun c ↦ (hmu c).le) hRk_sq l)
    rw [qbdRateIter_succ, ← Matrix.vecMul_vecMul]
    exact (vecMul_mono_of_nonneg_fin_two hinv_nn hmid j).trans (hstep_base j)

private def qbdDriftPolyP (effLam mu eta : Fin 2 → ℝ) (i : Fin 2) (z : ℝ) : ℝ :=
  (z - 1) * (mu i * z - effLam i) - eta i * z

private def qbdDriftPolyG (effLam mu eta : Fin 2 → ℝ) (z : ℝ) : ℝ :=
  (z - 1) * (mu 0 * z - effLam 0) * (mu 1 * z - effLam 1) -
    z * (eta 0 * (mu 1 * z - effLam 1) + eta 1 * (mu 0 * z - effLam 0))

private lemma qbdDriftPolyP_mul_sub_eq (effLam mu eta : Fin 2 → ℝ) (z : ℝ) :
    qbdDriftPolyP effLam mu eta 0 z * qbdDriftPolyP effLam mu eta 1 z -
      eta 0 * eta 1 * z ^ 2 = (z - 1) * qbdDriftPolyG effLam mu eta z := by
  simp only [qbdDriftPolyP, qbdDriftPolyG]; ring

private lemma qbdCharMatrix_apply (effLam mu eta : Fin 2 → ℝ) (z : ℝ) (i j : Fin 2) :
    (qbdUpBlock effLam + z • qbdDiagBlock effLam mu eta + (z ^ 2) • qbdDownBlock mu) i j =
      if j = i then qbdDriftPolyP effLam mu eta i z else eta i * z := by
  simp only [Matrix.add_apply, Matrix.smul_apply, qbdUpBlock_apply, qbdDiagBlock_apply,
    qbdDownBlock_apply, qbdDriftPolyP, smul_eq_mul]; split_ifs <;> ring

private lemma sub_eigenvector_charMatrix_eval (effLam mu eta : Fin 2 → ℝ) (z : ℝ) :
    let u : Fin 2 → ℝ := ![eta 1 * z, -qbdDriftPolyP effLam mu eta 0 z]
    let Q := qbdUpBlock effLam + z • qbdDiagBlock effLam mu eta + (z ^ 2) • qbdDownBlock mu
    (u ᵥ* Q) 0 = 0 ∧ (u ᵥ* Q) 1 = (1 - z) * qbdDriftPolyG effLam mu eta z := by
  have hId := qbdDriftPolyP_mul_sub_eq effLam mu eta z
  refine ⟨?_, ?_⟩
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, qbdCharMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one]; ring
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, qbdCharMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero]
    linear_combination -hId

private lemma exists_drift_sub_eigenvector {effLam mu eta : Fin 2 → ℝ} (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ u : Fin 2 → ℝ, (∀ i, 0 < u i) ∧
      ∀ j, (u ᵥ* (qbdUpBlock effLam + r • qbdDiagBlock effLam mu eta +
        (r ^ 2) • qbdDownBlock mu)) j ≤ 0 := by
  have heta_sum : 0 < eta 0 + eta 1 := add_pos (heta 0) (heta 1)
  have hP1 : qbdDriftPolyP effLam mu eta 0 1 < 0 := by simp only [qbdDriftPolyP]; linarith [heta 0]
  have hg1 : qbdDriftPolyG effLam mu eta 1 < 0 := by
    have heq : qbdDriftPolyG effLam mu eta 1 = -((eta 0 + eta 1) *
        (avgRate (twoPhaseEnvMarginal eta) mu - avgRate (twoPhaseEnvMarginal eta) effLam)) := by
      simp only [qbdDriftPolyG, avgRate_def, twoPhaseEnvMarginal_apply, otherPhase_zero,
        otherPhase_one]; field_simp [heta_sum.ne']; ring
    linarith [mul_pos heta_sum (sub_pos.mpr hdrift)]
  have hcontP : Continuous (qbdDriftPolyP effLam mu eta 0) := by unfold qbdDriftPolyP; fun_prop
  have hcontG : Continuous (qbdDriftPolyG effLam mu eta) := by unfold qbdDriftPolyG; fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((hcontP.tendsto 1).eventually (gt_mem_nhds hP1)).and
      ((hcontG.tendsto 1).eventually (gt_mem_nhds hg1)))
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  let r : ℝ := 1 - ε
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [r]; linarith [min_le_right (δ / 2) (1 / 2)], by dsimp [r]; linarith⟩
  obtain ⟨hPr, hgr⟩ := hδ (by
    rw [Real.dist_eq, show r - 1 = -ε by dsimp [r]; ring, abs_neg, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  refine ⟨r, hr_mem, ![eta 1 * r, -qbdDriftPolyP effLam mu eta 0 r],
    fun i ↦ by rcases fin_two_cases i with rfl | rfl; exacts [mul_pos (heta 1) hr_mem.1,
      neg_pos.mpr hPr], fun j ↦ ?_⟩
  obtain ⟨he0, he1⟩ := sub_eigenvector_charMatrix_eval effLam mu eta r
  rcases fin_two_cases j with rfl | rfl
  · exact he0.le
  · rw [he1]; exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr_mem.2.le) hgr.le

/-- Neuts's minimal nonnegative rate matrix `R`, defined entrywise as the supremum of the monotone
fixed-point iterates `qbdRateIter effLam mu eta k`. -/
noncomputable def qbdRateMatrix (effLam mu eta : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ⨆ k : ℕ, qbdRateIter effLam mu eta k i j

theorem qbdRateMatrix_def (effLam mu eta : Fin 2 → ℝ) :
    qbdRateMatrix effLam mu eta = Matrix.of fun i j ↦ ⨆ k : ℕ, qbdRateIter effLam mu eta k i j :=
  rfl

section RateMatrixProperties

variable {effLam mu eta : Fin 2 → ℝ}

/-- Minimality of `qbdRateMatrix` below any entrywise-nonnegative solution `S` of
`qbdUpBlock effLam + S * qbdDiagBlock effLam mu eta + S ^ 2 * qbdDownBlock mu = 0`. -/
theorem qbdRateMatrix_le_of_quad_eq (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS_nonneg : ∀ i j, 0 ≤ S i j)
    (hS_eq : qbdUpBlock effLam + S * qbdDiagBlock effLam mu eta + S ^ 2 * qbdDownBlock mu = 0)
    (i j : Fin 2) : qbdRateMatrix effLam mu eta i j ≤ S i j := by
  rw [qbdRateMatrix_def, Matrix.of_apply]
  exact ciSup_le fun k ↦ qbdRateIter_le_of_quad_eq heff hmu heta hS_nonneg hS_eq k i j

private lemma bddAbove_qbdRateIter (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    (i j : Fin 2) : BddAbove (Set.range fun k : ℕ ↦ qbdRateIter effLam mu eta k i j) := by
  obtain ⟨r, hr_mem, u, hu_pos, hsub⟩ := exists_drift_sub_eigenvector heta hdrift
  have hiter := vecMul_qbdRateIter_le_smul heff hmu heta (fun a ↦ (hu_pos a).le) hr_mem.1.le hsub
  refine ⟨r * u j / u i, ?_⟩; rintro _ ⟨k, rfl⟩
  rw [le_div_iff₀ (hu_pos i), mul_comm _ (u i)]
  have hRk_nn := qbdRateIter_nonneg heff hmu heta k
  exact (single_le_sum (f := fun l ↦ u l * qbdRateIter effLam mu eta k l j)
    (fun l _ ↦ mul_nonneg (hu_pos l).le (hRk_nn l j)) (mem_univ i)).trans (hiter k j)

/-- Under negative average queue drift, `qbdRateIter effLam mu eta k` converges to
`qbdRateMatrix effLam mu eta` as `k → ∞`. -/
theorem tendsto_qbdRateIter (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    Tendsto (fun k ↦ qbdRateIter effLam mu eta k) atTop (𝓝 (qbdRateMatrix effLam mu eta)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  rw [qbdRateMatrix_def, Matrix.of_apply]
  exact tendsto_atTop_ciSup (qbdRateIter_mono heff hmu heta i j)
    (bddAbove_qbdRateIter heff hmu heta hdrift i j)

/-- Entrywise nonnegativity of `qbdRateMatrix effLam mu eta` under negative average queue drift. -/
theorem qbdRateMatrix_nonneg (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    (i j : Fin 2) : 0 ≤ qbdRateMatrix effLam mu eta i j := by
  rw [qbdRateMatrix_def, Matrix.of_apply]
  exact le_trans (by simp) (le_ciSup (bddAbove_qbdRateIter heff hmu heta hdrift i j) 0)

/-- `qbdRateMatrix effLam mu eta` satisfies Neuts's quadratic matrix equation
`A_0 + R * A_1 + R^2 * A_2 = 0`. -/
theorem qbdRateMatrix_quad_eq (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    qbdUpBlock effLam + qbdRateMatrix effLam mu eta * qbdDiagBlock effLam mu eta +
      qbdRateMatrix effLam mu eta ^ 2 * qbdDownBlock mu = 0 := by
  let R := qbdRateMatrix effLam mu eta
  have hlim := tendsto_qbdRateIter heff hmu heta hdrift
  have hrhs_cont : Continuous (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
      (qbdUpBlock effLam + X ^ 2 * qbdDownBlock mu) * (-qbdDiagBlock effLam mu eta)⁻¹) := by
    fun_prop
  have hrhs : Tendsto (fun k ↦ qbdRateIter effLam mu eta (k + 1)) atTop
      (𝓝 ((qbdUpBlock effLam + R ^ 2 * qbdDownBlock mu) * (-qbdDiagBlock effLam mu eta)⁻¹)) :=
    ((hrhs_cont.tendsto R).comp hlim).congr fun k ↦ (qbdRateIter_succ effLam mu eta k).symm
  have hfp : R = (qbdUpBlock effLam + R ^ 2 * qbdDownBlock mu) *
      (-qbdDiagBlock effLam mu eta)⁻¹ :=
    tendsto_nhds_unique (hlim.comp (tendsto_add_atTop_nat 1)) hrhs
  have hdet := (det_neg_qbdDiagBlock_pos heff hmu heta).ne'.isUnit
  have hmul : R * (-qbdDiagBlock effLam mu eta) = qbdUpBlock effLam + R ^ 2 * qbdDownBlock mu := by
    calc R * (-qbdDiagBlock effLam mu eta)
        = (qbdUpBlock effLam + R ^ 2 * qbdDownBlock mu) *
            ((-qbdDiagBlock effLam mu eta)⁻¹ * (-qbdDiagBlock effLam mu eta)) := by
              nth_rw 1 [hfp]; rw [Matrix.mul_assoc]
      _ = qbdUpBlock effLam + R ^ 2 * qbdDownBlock mu := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  ext i j; have hij := congr_fun (congr_fun hmul i) j
  simp only [R, Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
  linarith

private lemma qbdRateMatrix_pow_le_of_sub_eigenvector (heff : ∀ i, 0 ≤ effLam i)
    (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    {u : Fin 2 → ℝ} {r m M' : ℝ} (hm : 0 < m) (hlow : ∀ i, m ≤ u i) (hhigh : ∀ i, u i ≤ M')
    (hr : 0 ≤ r)
    (hsub : ∀ j, (u ᵥ* (qbdUpBlock effLam + r • qbdDiagBlock effLam mu eta +
      (r ^ 2) • qbdDownBlock mu)) j ≤ 0) :
    ∀ (n : ℕ) (i j : Fin 2), (qbdRateMatrix effLam mu eta ^ n) i j ≤ (M' / m) * r ^ n := by
  let R := qbdRateMatrix effLam mu eta
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ hm.le.trans (hlow i)
  have hiter := vecMul_qbdRateIter_le_smul heff hmu heta hu_nn hr hsub
  have hlim := tendsto_qbdRateIter heff hmu heta hdrift
  have huR (j : Fin 2) : (u ᵥ* R) j ≤ r * u j := by
    have hcont : Continuous (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ (u ᵥ* X) j) := by
      simp only [Matrix.vecMul, dotProduct]; fun_prop
    exact le_of_tendsto ((hcont.tendsto R).comp hlim) (Eventually.of_forall fun k ↦ hiter k j)
  have hR_nn := qbdRateMatrix_nonneg heff hmu heta hdrift
  have hpow (n : ℕ) : ∀ j, (u ᵥ* (R ^ n)) j ≤ r ^ n * u j := by
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j; rw [pow_succ, ← Matrix.vecMul_vecMul]
      calc ((u ᵥ* R ^ n) ᵥ* R) j ≤ (((r ^ n) • u) ᵥ* R) j :=
            vecMul_mono_of_nonneg_fin_two hR_nn ih j
        _ = r ^ n * (u ᵥ* R) j := by rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
        _ ≤ r ^ n * (r * u j) := mul_le_mul_of_nonneg_left (huR j) (pow_nonneg hr n)
        _ = r ^ (n + 1) * u j := by rw [pow_succ]; ring
  intro n i j
  have hRn_nn := pow_apply_nonneg_fin_two hR_nn n
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm _ m]
  calc m * (R ^ n) i j ≤ u i * (R ^ n) i j := mul_le_mul_of_nonneg_right (hlow i) (hRn_nn i j)
    _ ≤ (u ᵥ* (R ^ n)) j := single_le_sum (f := fun l ↦ u l * (R ^ n) l j)
        (fun l _ ↦ mul_nonneg (hu_nn l) (hRn_nn l j)) (mem_univ i)
    _ ≤ r ^ n * u j := hpow n j
    _ ≤ r ^ n * M' := mul_le_mul_of_nonneg_left (hhigh j) (pow_nonneg hr n)
    _ = M' * r ^ n := mul_comm _ _

/-- Geometric decay bound on powers of `qbdRateMatrix effLam mu eta` under negative average queue
drift. -/
theorem exists_geom_bound_qbdRateMatrix_pow (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0,
      ∀ (n : ℕ) (i j : Fin 2), (qbdRateMatrix effLam mu eta ^ n) i j ≤ M * r ^ n := by
  obtain ⟨r, hr_mem, u, hu_pos, hsub⟩ := exists_drift_sub_eigenvector heta hdrift
  have hm : 0 < min (u 0) (u 1) := lt_min (hu_pos 0) (hu_pos 1)
  have hM' : 0 < max (u 0) (u 1) := lt_of_lt_of_le (hu_pos 0) (le_max_left _ _)
  exact ⟨r, hr_mem, max (u 0) (u 1) / min (u 0) (u 1), div_pos hM' hm,
    qbdRateMatrix_pow_le_of_sub_eigenvector heff hmu heta hdrift hm
      (fun i ↦ by rcases fin_two_cases i with rfl | rfl; exacts [min_le_left _ _, min_le_right _ _])
      (fun i ↦ by rcases fin_two_cases i with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _])
      hr_mem.1.le hsub⟩

private lemma one_sub_mul_sum_pow (R : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) :
    (1 - R) * ∑ k ∈ range N, R ^ k = 1 - R ^ N ∧
      (∑ k ∈ range N, R ^ k) * (1 - R) = 1 - R ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    exact ⟨by rw [sum_range_succ, Matrix.mul_add, ih.1, sub_mul, Matrix.one_mul, ← pow_succ']; abel,
      by rw [sum_range_succ, Matrix.add_mul, ih.2, mul_sub, Matrix.mul_one, ← pow_succ]; abel⟩

private lemma summable_and_mul_tsum_qbdRateMatrix_pow (heff : ∀ i, 0 ≤ effLam i)
    (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    let R := qbdRateMatrix effLam mu eta
    Summable (fun n : ℕ ↦ R ^ n) ∧
      (1 - R) * (∑' n : ℕ, R ^ n) = 1 ∧ (∑' n : ℕ, R ^ n) * (1 - R) = 1 := by
  let R := qbdRateMatrix effLam mu eta
  obtain ⟨r, ⟨hr0, hr1⟩, M, _, hbound⟩ :=
    exists_geom_bound_qbdRateMatrix_pow heff hmu heta hdrift
  have hRn_nn (n : ℕ) := pow_apply_nonneg_fin_two (qbdRateMatrix_nonneg heff hmu heta hdrift) n
  have hsum : Summable (fun n : ℕ ↦ R ^ n) :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
      Summable.of_nonneg_of_le (fun n ↦ hRn_nn n i j) (fun n ↦ hbound n i j)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left M)
  have hpow0 : Tendsto (fun N : ℕ ↦ R ^ N) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      squeeze_zero (fun N ↦ hRn_nn N i j) (fun N ↦ hbound N i j)
        (by simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul M)
  have hrhs : Tendsto (fun N : ℕ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) - R ^ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow0
  have hl : Tendsto (fun N ↦ (1 - R) * ∑ k ∈ range N, R ^ k) atTop
      (𝓝 ((1 - R) * ∑' k, R ^ k)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp hsum.hasSum.tendsto_sum_nat
  have hr : Tendsto (fun N ↦ (∑ k ∈ range N, R ^ k) * (1 - R)) atTop
      (𝓝 ((∑' k, R ^ k) * (1 - R))) :=
    ((continuous_id.matrix_mul continuous_const).tendsto _).comp hsum.hasSum.tendsto_sum_nat
  exact ⟨hsum,
    tendsto_nhds_unique hl (by simpa only [(one_sub_mul_sum_pow R _).1] using hrhs),
    tendsto_nhds_unique hr (by simpa only [(one_sub_mul_sum_pow R _).2] using hrhs)⟩

/-- Nonsingularity of `1 - qbdRateMatrix effLam mu eta` under negative average queue drift. -/
theorem isUnit_one_sub_qbdRateMatrix (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    IsUnit (1 - qbdRateMatrix effLam mu eta) := by
  obtain ⟨_, hl, hr⟩ := summable_and_mul_tsum_qbdRateMatrix_pow heff hmu heta hdrift
  exact ⟨⟨1 - qbdRateMatrix effLam mu eta, ∑' n : ℕ, qbdRateMatrix effLam mu eta ^ n, hl, hr⟩, rfl⟩

/-- Neumann series `HasSum (fun n ↦ R ^ n) (1 - R)⁻¹` for `qbdRateMatrix effLam mu eta`. -/
theorem hasSum_qbdRateMatrix_pow (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    HasSum (fun n : ℕ ↦ qbdRateMatrix effLam mu eta ^ n)
      (1 - qbdRateMatrix effLam mu eta)⁻¹ := by
  obtain ⟨hsum, hl, _⟩ := summable_and_mul_tsum_qbdRateMatrix_pow heff hmu heta hdrift
  rw [Matrix.inv_eq_right_inv hl]; exact hsum.hasSum

/-- Entrywise nonnegativity of `(1 - qbdRateMatrix effLam mu eta)⁻¹`. -/
theorem inv_one_sub_qbdRateMatrix_nonneg (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    (i j : Fin 2) : 0 ≤ (1 - qbdRateMatrix effLam mu eta)⁻¹ i j := by
  have hsum := Pi.hasSum.mp (Pi.hasSum.mp (hasSum_qbdRateMatrix_pow heff hmu heta hdrift) i) j
  rw [← hsum.tsum_eq]
  exact tsum_nonneg fun n ↦
    pow_apply_nonneg_fin_two (qbdRateMatrix_nonneg heff hmu heta hdrift) n i j

/-- Boundary generator factorization `(1 - R) * (B_0 + R * A_2) = twoPhaseEnvGen eta`. -/
theorem one_sub_qbdRateMatrix_mul_boundary (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    (1 - qbdRateMatrix effLam mu eta) *
      (qbdBoundaryBlock effLam eta + qbdRateMatrix effLam mu eta * qbdDownBlock mu) =
      twoPhaseEnvGen eta := by
  let R := qbdRateMatrix effLam mu eta
  rw [qbdBoundaryBlock_eq effLam mu eta]
  calc (1 - R) * (qbdDiagBlock effLam mu eta + qbdDownBlock mu + R * qbdDownBlock mu)
      = (qbdUpBlock effLam + qbdDiagBlock effLam mu eta + qbdDownBlock mu) -
          (qbdUpBlock effLam + R * qbdDiagBlock effLam mu eta + R ^ 2 * qbdDownBlock mu) := by
            simp only [R, sub_mul, mul_add, Matrix.one_mul, sq, Matrix.mul_assoc]; abel
    _ = twoPhaseEnvGen eta := by
          rw [qbdRateMatrix_quad_eq heff hmu heta hdrift, sub_zero,
            qbdUpBlock_add_qbdDiagBlock_add_qbdDownBlock]

private lemma twoPhaseEnvGen_mulVec_one (eta : Fin 2 → ℝ) :
    twoPhaseEnvGen eta *ᵥ (1 : Fin 2 → ℝ) = 0 := by
  ext i; rcases fin_two_cases i with rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma boundary_add_rate_mulVec_one (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    (qbdBoundaryBlock effLam eta + qbdRateMatrix effLam mu eta * qbdDownBlock mu) *ᵥ
      (1 : Fin 2 → ℝ) = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_qbdRateMatrix heff hmu heta hdrift)
  have hfac := congr_arg (· *ᵥ (1 : Fin 2 → ℝ))
    (one_sub_qbdRateMatrix_mul_boundary heff hmu heta hdrift)
  rw [← Matrix.mulVec_mulVec, twoPhaseEnvGen_mulVec_one] at hfac
  have hinv := congr_arg ((1 - qbdRateMatrix effLam mu eta)⁻¹ *ᵥ ·) hfac
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv

/-- Rate-conservation identity `qbdRateMatrix effLam mu eta *ᵥ mu = effLam`. -/
theorem qbdRateMatrix_mulVec_mu (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    qbdRateMatrix effLam mu eta *ᵥ mu = effLam := by
  have h0 := boundary_add_rate_mulVec_one heff hmu heta hdrift
  rw [Matrix.add_mulVec, qbdBoundaryBlock_def, Matrix.sub_mulVec, twoPhaseEnvGen_mulVec_one,
    zero_sub, ← Matrix.mulVec_mulVec, qbdDownBlock_def] at h0
  have hd (v : Fin 2 → ℝ) : Matrix.diagonal v *ᵥ (1 : Fin 2 → ℝ) = v := by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [hd effLam, hd mu] at h0
  ext i; have hi := congr_fun h0 i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi; linarith

end RateMatrixProperties

end QbdRateMatrix

/-! ### 4. Matrix-geometric stationary distribution $p_n = p_0 \mathcal{R}^n$ -/

section QbdStationaryDist

/-- Level-`0` stationary probability vector `p_0 = twoPhaseEnvMarginal eta ᵥ* (1 - R)` of the
two-phase QBD queue. -/
noncomputable def qbdStationaryZero (effLam mu eta : Fin 2 → ℝ) : Fin 2 → ℝ :=
  twoPhaseEnvMarginal eta ᵥ* (1 - qbdRateMatrix effLam mu eta)
theorem qbdStationaryZero_def (effLam mu eta : Fin 2 → ℝ) :
    qbdStationaryZero effLam mu eta =
      twoPhaseEnvMarginal eta ᵥ* (1 - qbdRateMatrix effLam mu eta) := rfl

/-- Matrix-geometric stationary queue distribution `p_n(i) = (p_0 ᵥ* R^n)_i` on `Fin 2 × ℕ`. -/
noncomputable def qbdStationaryDist (effLam mu eta : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) : ℝ :=
  (qbdStationaryZero effLam mu eta ᵥ* (qbdRateMatrix effLam mu eta ^ n)) i
theorem qbdStationaryDist_def (effLam mu eta : Fin 2 → ℝ) (i : Fin 2) (n : ℕ) :
    qbdStationaryDist effLam mu eta i n =
      (qbdStationaryZero effLam mu eta ᵥ* (qbdRateMatrix effLam mu eta ^ n)) i := rfl
@[simp, grind =] theorem qbdStationaryDist_zero (effLam mu eta : Fin 2 → ℝ) (i : Fin 2) :
    qbdStationaryDist effLam mu eta i 0 = qbdStationaryZero effLam mu eta i := by
  simp [qbdStationaryDist_def]

section StationaryProperties

variable {effLam mu eta : Fin 2 → ℝ}

private lemma qbdStationaryZero_vecMul_boundary (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    qbdStationaryZero effLam mu eta ᵥ*
      (qbdBoundaryBlock effLam eta + qbdRateMatrix effLam mu eta * qbdDownBlock mu) = 0 := by
  rw [qbdStationaryZero_def, Matrix.vecMul_vecMul,
    one_sub_qbdRateMatrix_mul_boundary heff hmu heta hdrift, twoPhaseEnvMarginal_vecMul_gen]

private lemma qbdStationaryZero_vecMul_inv_one_sub (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    qbdStationaryZero effLam mu eta ᵥ* (1 - qbdRateMatrix effLam mu eta)⁻¹ =
      twoPhaseEnvMarginal eta := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_qbdRateMatrix heff hmu heta hdrift)
  rw [qbdStationaryZero_def, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]

/-- Strict positivity of both empty-queue stationary probabilities `qbdStationaryZero effLam mu eta`
under negative average queue drift. -/
theorem qbdStationaryZero_pos (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    (i : Fin 2) : 0 < qbdStationaryZero effLam mu eta i := by
  let R := qbdRateMatrix effLam mu eta
  let B := qbdBoundaryBlock effLam eta + R * qbdDownBlock mu
  let p₀ := qbdStationaryZero effLam mu eta
  have hR_nn := qbdRateMatrix_nonneg heff hmu heta hdrift
  have hdown_nn := qbdDownBlock_nonneg (fun c ↦ (hmu c).le)
  have hB01 : 0 < B 0 1 := by
    have hmul := mul_apply_nonneg_fin_two hR_nn hdown_nn 0 1
    simp only [B, Matrix.add_apply, qbdBoundaryBlock_apply, one_ne_zero, ↓reduceIte]
    linarith [heta 0]
  have hB10 : 0 < B 1 0 := by
    have hmul := mul_apply_nonneg_fin_two hR_nn hdown_nn 1 0
    simp only [B, Matrix.add_apply, qbdBoundaryBlock_apply, zero_ne_one, ↓reduceIte]
    linarith [heta 1]
  have hrow0 : B 0 0 + B 0 1 = 0 := by
    simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congr_fun (boundary_add_rate_mulVec_one heff hmu heta hdrift) 0
  have hpB0 : p₀ 0 * B 0 0 + p₀ 1 * B 1 0 = 0 := by
    simpa [p₀, B, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using
      congr_fun (qbdStationaryZero_vecMul_boundary heff hmu heta hdrift) 0
  have hrel : B 0 1 * p₀ 0 = B 1 0 * p₀ 1 := by linear_combination p₀ 0 * hrow0 - hpB0
  have hp0_pos : 0 < p₀ 0 := by
    by_contra hle; push Not at hle
    have hp1_le : p₀ 1 ≤ 0 := nonpos_of_mul_nonpos_right
      (by linarith [mul_nonpos_of_nonneg_of_nonpos hB01.le hle]) hB10
    have hinv_nn := inv_one_sub_qbdRateMatrix_nonneg heff hmu heta hdrift
    have hrec := congr_fun (qbdStationaryZero_vecMul_inv_one_sub heff hmu heta hdrift) 0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at hrec
    linarith [twoPhaseEnvMarginal_pos heta 0,
      add_nonpos (mul_nonpos_of_nonpos_of_nonneg hle (hinv_nn 0 0))
        (mul_nonpos_of_nonpos_of_nonneg hp1_le (hinv_nn 1 0))]
  rcases fin_two_cases i with rfl | rfl
  · exact hp0_pos
  · exact pos_of_mul_pos_right (by linarith [mul_pos hB01 hp0_pos]) hB10.le

/-- Pointwise nonnegativity of `qbdStationaryDist effLam mu eta i n` under negative average queue
drift. -/
theorem qbdStationaryDist_nonneg (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    (i : Fin 2) (n : ℕ) : 0 ≤ qbdStationaryDist effLam mu eta i n := by
  rw [qbdStationaryDist_def]; simp only [Matrix.vecMul, dotProduct]
  exact sum_nonneg fun j _ ↦ mul_nonneg (qbdStationaryZero_pos heff hmu heta hdrift j).le
    (pow_apply_nonneg_fin_two (qbdRateMatrix_nonneg heff hmu heta hdrift) n j i)

/-- Phase-marginal `HasSum` identity: summing `qbdStationaryDist effLam mu eta i n` over `n : ℕ`
recovers `twoPhaseEnvMarginal eta i`. -/
theorem hasSum_qbdStationaryDist (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    (i : Fin 2) : HasSum (qbdStationaryDist effLam mu eta i) (twoPhaseEnvMarginal eta i) := by
  let p₀ := qbdStationaryZero effLam mu eta
  let ev : Matrix (Fin 2) (Fin 2) ℝ →+ ℝ :=
    ⟨⟨fun M ↦ (p₀ ᵥ* M) i, by simp⟩, fun A B ↦ by simp [Matrix.vecMul_add]⟩
  have hcont : Continuous ev := by
    change Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ j : Fin 2, p₀ j * M j i); fun_prop
  have hm := (hasSum_qbdRateMatrix_pow heff hmu heta hdrift).map ev hcont
  rwa [show (ev : Matrix (Fin 2) (Fin 2) ℝ → ℝ) ((1 - qbdRateMatrix effLam mu eta)⁻¹) =
      twoPhaseEnvMarginal eta i from
        congr_fun (qbdStationaryZero_vecMul_inv_one_sub heff hmu heta hdrift) i] at hm

/-- Phase-marginal `tsum` identity `∑' n, qbdStationaryDist effLam mu eta i n = twoPhaseEnvMarginal
eta i`. -/
theorem tsum_qbdStationaryDist (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    (i : Fin 2) : ∑' n, qbdStationaryDist effLam mu eta i n = twoPhaseEnvMarginal eta i :=
  (hasSum_qbdStationaryDist heff hmu heta hdrift i).tsum_eq

/-- Under negative average queue drift and `∀ i, a i * lam i = effLam i`, the matrix-geometric
distribution `qbdStationaryDist effLam mu eta` satisfies `IsTwoPhaseQueueStationary`. -/
theorem isTwoPhaseQueueStationary_qbdStationaryDist {lam a : Fin 2 → ℝ}
    (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    (ha : ∀ i, a i * lam i = effLam i) :
    IsTwoPhaseQueueStationary lam mu eta (fun i _ ↦ a i) (qbdStationaryDist effLam mu eta) := by
  let p := qbdStationaryDist effLam mu eta
  let p₀ := qbdStationaryZero effLam mu eta
  let R := qbdRateMatrix effLam mu eta
  have hfiber (i : Fin 2) :
      HasSum (fun x : Fin 2 × ℕ ↦ if x.1 = i then p i x.2 else 0) (twoPhaseEnvMarginal eta i) := by
    have hinj : Function.Injective (fun n : ℕ ↦ (i, n)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [← hinj.hasSum_iff (fun x hx ↦ ite_eq_right fun h ↦ hx ⟨x.2, Prod.ext h.symm rfl⟩)]
    exact (hasSum_qbdStationaryDist heff hmu heta hdrift i).congr_fun fun _ ↦ by simp [p]
  have hsum_uncurry : HasSum (Function.uncurry p) 1 := by
    have hadd := (hfiber 0).add (hfiber 1)
    have hm : twoPhaseEnvMarginal eta 0 + twoPhaseEnvMarginal eta 1 = 1 := by
      simpa only [Fin.sum_univ_two] using sum_twoPhaseEnvMarginal (add_pos (heta 0) (heta 1)).ne'
    rw [hm] at hadd
    exact hadd.congr_fun fun ⟨i, n⟩ ↦ by rcases fin_two_cases i with rfl | rfl <;> simp
  rw [isTwoPhaseQueueStationary_iff]
  refine ⟨qbdStationaryDist_nonneg heff hmu heta hdrift, hsum_uncurry.summable,
    hsum_uncurry.tsum_eq, fun i ↦ ?_, fun i n ↦ ?_⟩
  · have hb := congr_fun (qbdStationaryZero_vecMul_boundary heff hmu heta hdrift) i
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, Pi.add_apply, Pi.zero_apply] at hb
    have hb1 : (p₀ ᵥ* qbdBoundaryBlock effLam eta) i =
        -(effLam i + eta i) * p i 0 + eta (otherPhase i) * p (otherPhase i) 0 := by
      simp only [p, p₀, qbdStationaryDist_zero, Matrix.vecMul, dotProduct,
        sum_fin_two_otherPhase _ i, qbdBoundaryBlock_apply, ↓reduceIte,
        (otherPhase_ne_self i).symm]; ring
    have hb2 : ((p₀ ᵥ* R) ᵥ* qbdDownBlock mu) i = mu i * p i 1 := by
      rw [qbdDownBlock_def, Matrix.vecMul_diagonal]
      simp [p, p₀, R, qbdStationaryDist_def, mul_comm]
    rw [hb1, hb2] at hb; rw [ha i]; linarith
  · have hn : (p₀ ᵥ* (R ^ n * (qbdUpBlock effLam + R * qbdDiagBlock effLam mu eta +
        R ^ 2 * qbdDownBlock mu))) i = 0 := by
      rw [qbdRateMatrix_quad_eq heff hmu heta hdrift, Matrix.mul_zero, Matrix.vecMul_zero]; rfl
    have hexp : p₀ ᵥ* (R ^ n * (qbdUpBlock effLam + R * qbdDiagBlock effLam mu eta +
        R ^ 2 * qbdDownBlock mu)) = (p₀ ᵥ* R ^ n) ᵥ* qbdUpBlock effLam +
          (p₀ ᵥ* R ^ (n + 1)) ᵥ* qbdDiagBlock effLam mu eta +
          (p₀ ᵥ* R ^ (n + 2)) ᵥ* qbdDownBlock mu := by
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, ← pow_succ, ← pow_add, Matrix.vecMul_add,
        ← Matrix.vecMul_vecMul]
    have hvec (m : ℕ) : p₀ ᵥ* R ^ m = fun j ↦ p j m := rfl
    rw [hexp, Pi.add_apply, Pi.add_apply, hvec n, hvec (n + 1), hvec (n + 2)] at hn
    have hu : ((fun j ↦ p j n) ᵥ* qbdUpBlock effLam) i = effLam i * p i n := by
      rw [qbdUpBlock_def, Matrix.vecMul_diagonal, mul_comm]
    have hd : ((fun j ↦ p j (n + 1)) ᵥ* qbdDiagBlock effLam mu eta) i =
        -(effLam i + mu i + eta i) * p i (n + 1) +
          eta (otherPhase i) * p (otherPhase i) (n + 1) := by
      simp only [Matrix.vecMul, dotProduct, sum_fin_two_otherPhase _ i, qbdDiagBlock_apply,
        ↓reduceIte, (otherPhase_ne_self i).symm]; ring
    have hdn : ((fun j ↦ p j (n + 2)) ᵥ* qbdDownBlock mu) i = mu i * p i (n + 2) := by
      rw [qbdDownBlock_def, Matrix.vecMul_diagonal, mul_comm]
    rw [hu, hd, hdn] at hn; rw [ha i]; linarith

end StationaryProperties

/-- Specialization of `isTwoPhaseQueueStationary_qbdStationaryDist` to unit joining probability
`a = 1`. -/
theorem isTwoPhaseQueueStationary_qbdStationaryDist_one {lam mu eta : Fin 2 → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) lam < avgRate (twoPhaseEnvMarginal eta) mu) :
    IsTwoPhaseQueueStationary lam mu eta (fun _ _ ↦ 1) (qbdStationaryDist lam mu eta) :=
  isTwoPhaseQueueStationary_qbdStationaryDist hlam hmu heta hdrift fun i ↦ one_mul (lam i)

end QbdStationaryDist

/-! ### 5. Rapid and slow singular-perturbation limits on `Fin 2 × ℕ` -/

section SingularPerturbations

private lemma sum_qbdStationaryZero_le_one {effLam mu eta : Fin 2 → ℝ}
    (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu) :
    qbdStationaryZero effLam mu eta 0 + qbdStationaryZero effLam mu eta 1 ≤ 1 := by
  have hp := isTwoPhaseQueueStationary_qbdStationaryDist_one heff hmu heta hdrift
  have hle (i : Fin 2) :
      qbdStationaryZero effLam mu eta i ≤ ∑' n, qbdStationaryDist effLam mu eta i n := by
    rw [← qbdStationaryDist_zero]; exact (hp.summable_phase i).le_tsum 0 fun n _ ↦ hp.nonneg i n
  linarith [hle 0, hle 1, hp.tsum_add_tsum]

private lemma qbdStationaryDist_le_of_pow_le {effLam mu eta : Fin 2 → ℝ} {B : ℝ} {n : ℕ}
    (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i) (heta : ∀ i, 0 < eta i)
    (hdrift : avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu)
    (hB : ∀ j k, (qbdRateMatrix effLam mu eta ^ n) j k ≤ B) (i : Fin 2) :
    qbdStationaryDist effLam mu eta i n ≤ B := by
  have hp0_pos := qbdStationaryZero_pos heff hmu heta hdrift
  have hRn_nn := pow_apply_nonneg_fin_two (qbdRateMatrix_nonneg heff hmu heta hdrift) n
  have hB_nn : 0 ≤ B := (hRn_nn 0 i).trans (hB 0 i)
  rw [qbdStationaryDist_def]; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  calc qbdStationaryZero effLam mu eta 0 * (qbdRateMatrix effLam mu eta ^ n) 0 i +
          qbdStationaryZero effLam mu eta 1 * (qbdRateMatrix effLam mu eta ^ n) 1 i
      ≤ qbdStationaryZero effLam mu eta 0 * B + qbdStationaryZero effLam mu eta 1 * B :=
        add_le_add (mul_le_mul_of_nonneg_left (hB 0 i) (hp0_pos 0).le)
          (mul_le_mul_of_nonneg_left (hB 1 i) (hp0_pos 1).le)
    _ = (qbdStationaryZero effLam mu eta 0 + qbdStationaryZero effLam mu eta 1) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right
        (sum_qbdStationaryZero_le_one heff hmu heta hdrift) hB_nn
    _ = B := one_mul B

private lemma tendsto_mul_zero_of_eventually_abs_le {α : Type*} {l : Filter α}
    {f g : α → ℝ} {K : ℝ} (hK : ∀ᶠ x in l, |f x| ≤ K) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun x ↦ f x * g x) l (𝓝 0) := by
  refine squeeze_zero_norm' (hK.mono fun x hx ↦ ?_)
    (by simpa only [norm_zero, mul_zero] using (tendsto_const_nhds (x := max K 0)).mul hg.norm)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left K 0)) (abs_nonneg (g x))

/-! #### 5A. Rapid-oscillation singular-perturbation limit -/

section RapidOscillation

variable {α : Type*} {l : Filter α} {effLam mu : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ} {C : ℝ}

private lemma eventually_avgRate_lt_rapid (hC : 0 < C)
    (hdrift : avgRate (ratioEnvMarginal C) effLam < avgRate (ratioEnvMarginal C) mu)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    ∀ᶠ x in l, avgRate (twoPhaseEnvMarginal (etaFam x)) effLam <
      avgRate (twoPhaseEnvMarginal (etaFam x)) mu := by
  have hmarg := tendsto_twoPhaseEnvMarginal_of_tendsto_div (by linarith : 1 + C ≠ 0)
    (heta_pos.mono fun x hx ↦ ⟨(hx 1).ne', (add_pos (hx 0) (hx 1)).ne'⟩) heta_ratio
  have hlim (r : Fin 2 → ℝ) : Tendsto (fun x ↦ avgRate (twoPhaseEnvMarginal (etaFam x)) r) l
      (𝓝 (avgRate (ratioEnvMarginal C) r)) := by
    simp_rw [avgRate_def]
    exact ((tendsto_pi_nhds.mp hmarg 0).mul tendsto_const_nhds).add
      ((tendsto_pi_nhds.mp hmarg 1).mul tendsto_const_nhds)
  exact (hlim effLam).eventually_lt (hlim mu) hdrift

/-- Uniform geometric tail bound on `qbdStationaryDist effLam mu (etaFam x)` in the
rapid-oscillation regime `etaFam x 1 → ∞`, `etaFam x 0 / etaFam x 1 → C > 0`. -/
theorem eventually_qbdStationaryDist_le_geom_rapid
    (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hdrift : avgRate (ratioEnvMarginal C) effLam < avgRate (ratioEnvMarginal C) mu)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_top : Tendsto (fun x ↦ etaFam x 1) l atTop)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0,
      ∀ᶠ x in l, ∀ i n, qbdStationaryDist effLam mu (etaFam x) i n ≤ M * θ ^ n := by
  have h1C_pos : 0 < 1 + C := by linarith
  let lamBar := avgRate (ratioEnvMarginal C) effLam
  let muBar := avgRate (ratioEnvMarginal C) mu
  have hmuBar_pos : 0 < muBar := avgRate_pos (ratioEnvMarginal_pos hC) hmu
  have hlamBar_nn : 0 ≤ lamBar := avgRate_nonneg (ratioEnvMarginal_nonneg hC.le) heff
  let ρBar := lamBar / muBar
  have hρBar_lt : ρBar < 1 := (div_lt_one hmuBar_pos).mpr hdrift
  let θ : ℝ := (1 + ρBar) / 2
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [θ]; linarith [div_nonneg hlamBar_nn hmuBar_pos.le], by dsimp [θ]; linarith⟩
  have hmu_θ_gt : lamBar < muBar * θ := by
    have hρ_lt_θ : ρBar < θ := by dsimp [θ]; linarith
    linarith [(div_lt_iff₀ hmuBar_pos).mp hρ_lt_θ]
  have hP_lim : Tendsto (fun x ↦ -qbdDriftPolyP effLam mu (etaFam x) 0 θ / etaFam x 1) l
      (𝓝 (C * θ)) := by
    have h0 : Tendsto (fun x ↦ -((θ - 1) * (mu 0 * θ - effLam 0)) / etaFam x 1 +
        (etaFam x 0 / etaFam x 1) * θ) l (𝓝 (0 + C * θ)) :=
      (tendsto_const_nhds.div_atTop heta_top).add (heta_ratio.mul tendsto_const_nhds)
    rw [zero_add] at h0
    refine h0.congr' (heta_pos.mono fun x hx ↦ ?_)
    simp only [qbdDriftPolyP]; field_simp [(hx 1).ne']; ring
  have hg_lim_val : -θ * (1 + C) * (muBar * θ - lamBar) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hθ_mem.1) h1C_pos)
      (sub_pos.mpr hmu_θ_gt)
  have hg_lim : Tendsto (fun x ↦ qbdDriftPolyG effLam mu (etaFam x) θ / etaFam x 1) l
      (𝓝 (-θ * (1 + C) * (muBar * θ - lamBar))) := by
    have hcomb : -θ * (C * (mu 1 * θ - effLam 1) + (mu 0 * θ - effLam 0)) =
        -θ * (1 + C) * (muBar * θ - lamBar) := by
      dsimp only [muBar, lamBar]
      rw [avgRate_ratioEnvMarginal h1C_pos.ne' mu, avgRate_ratioEnvMarginal h1C_pos.ne' effLam]
      field_simp [h1C_pos.ne']; ring
    have h0 : Tendsto (fun x ↦
        ((θ - 1) * (mu 0 * θ - effLam 0) * (mu 1 * θ - effLam 1)) / etaFam x 1 -
          θ * ((etaFam x 0 / etaFam x 1) * (mu 1 * θ - effLam 1) + (mu 0 * θ - effLam 0))) l
        (𝓝 (0 - θ * (C * (mu 1 * θ - effLam 1) + (mu 0 * θ - effLam 0)))) :=
      (tendsto_const_nhds.div_atTop heta_top).sub
        (tendsto_const_nhds.mul ((heta_ratio.mul tendsto_const_nhds).add tendsto_const_nhds))
    simp only [zero_sub, ← neg_mul, hcomb] at h0
    refine h0.congr' (heta_pos.mono fun x hx ↦ ?_)
    simp only [qbdDriftPolyG]; field_simp [(hx 1).ne']
  have hCθ_pos : 0 < C * θ := mul_pos hC hθ_mem.1
  let m : ℝ := min θ (C * θ / 2)
  let M' : ℝ := max θ (2 * C * θ)
  have hm_pos : 0 < m := lt_min hθ_mem.1 (half_pos hCθ_pos)
  have hM'_pos : 0 < M' := lt_of_lt_of_le hθ_mem.1 (le_max_left _ _)
  have hevP1 := hP_lim.eventually (lt_mem_nhds (half_lt_self hCθ_pos))
  have hevP2 := hP_lim.eventually (gt_mem_nhds (by linarith : C * θ < 2 * C * θ))
  have hevg := hg_lim.eventually (gt_mem_nhds hg_lim_val)
  have hev_drift := eventually_avgRate_lt_rapid hC hdrift heta_pos heta_ratio
  refine ⟨θ, hθ_mem, M' / m, div_pos hM'_pos hm_pos,
    (heta_pos.and (hev_drift.and (hevP1.and (hevP2.and hevg)))).mono fun x hx i n ↦ ?_⟩
  rcases hx with ⟨hx_pos, hx_drift, hx_Plow, hx_Phigh, hx_g⟩
  let w : Fin 2 → ℝ := ![θ, -qbdDriftPolyP effLam mu (etaFam x) 0 θ / etaFam x 1]
  have hw_low (j : Fin 2) : m ≤ w j := by
    rcases fin_two_cases j with rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans hx_Plow.le
  have hw_high (j : Fin 2) : w j ≤ M' := by
    rcases fin_two_cases j with rfl | rfl
    · exact le_max_left _ _
    · exact hx_Phigh.le.trans (le_max_right _ _)
  have hgx_neg : qbdDriftPolyG effLam mu (etaFam x) θ < 0 :=
    ((div_neg_iff.mp hx_g).resolve_left fun h ↦ h.2.not_gt (hx_pos 1)).1
  have hw_sub (j : Fin 2) : (w ᵥ* (qbdUpBlock effLam + θ • qbdDiagBlock effLam mu (etaFam x) +
      (θ ^ 2) • qbdDownBlock mu)) j ≤ 0 := by
    let u : Fin 2 → ℝ := ![etaFam x 1 * θ, -qbdDriftPolyP effLam mu (etaFam x) 0 θ]
    have hwu : w = (etaFam x 1)⁻¹ • u := by
      ext k; rcases fin_two_cases k with rfl | rfl
      · simp [w, u, inv_mul_cancel_left₀ (hx_pos 1).ne']
      · simp [w, u, div_eq_inv_mul]
    rw [hwu, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
    obtain ⟨he0, he1⟩ := sub_eigenvector_charMatrix_eval effLam mu (etaFam x) θ
    rcases fin_two_cases j with rfl | rfl
    · rw [he0, mul_zero]
    · rw [he1]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hx_pos 1).le)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ_mem.2.le) hgx_neg.le)
  exact qbdStationaryDist_le_of_pow_le heff hmu hx_pos hx_drift
    (fun j k ↦ qbdRateMatrix_pow_le_of_sub_eigenvector heff hmu hx_pos hx_drift hm_pos hw_low
      hw_high hθ_mem.1.le hw_sub n j k) i

/-- **Rapid-oscillation singular-perturbation limit**: as `etaFam x 1 → ∞` with
`etaFam x 0 / etaFam x 1 → C > 0` under negative averaged drift
`avgRate (ratioEnvMarginal C) effLam < avgRate (ratioEnvMarginal C) mu`, the QBD stationary
distribution `qbdStationaryDist effLam mu (etaFam x) i n` converges pointwise to
`ratioEnvMarginal C i * geomQueueDist (avgRate (ratioEnvMarginal C) effLam / avgRate
(ratioEnvMarginal C) mu) n`. -/
theorem tendsto_qbdStationaryDist_rapid
    (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i) (hC : 0 < C)
    (hdrift : avgRate (ratioEnvMarginal C) effLam < avgRate (ratioEnvMarginal C) mu)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_top : Tendsto (fun x ↦ etaFam x 1) l atTop)
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) (n : ℕ) :
    Tendsto (fun x ↦ qbdStationaryDist effLam mu (etaFam x) i n) l
      (𝓝 (ratioEnvMarginal C i *
        geomQueueDist (avgRate (ratioEnvMarginal C) effLam /
          avgRate (ratioEnvMarginal C) mu) n)) := by
  let p : α → Fin 2 → ℕ → ℝ := fun x ↦ qbdStationaryDist effLam mu (etaFam x)
  let π : α → ℕ → ℝ := fun x k ↦ p x 0 k + p x 1 k
  let lamBar := avgRate (ratioEnvMarginal C) effLam
  let muBar := avgRate (ratioEnvMarginal C) mu
  let ρBar := lamBar / muBar
  have hmuBar_pos : 0 < muBar := avgRate_pos (ratioEnvMarginal_pos hC) hmu
  have hρBar_nn : 0 ≤ ρBar := div_nonneg (avgRate_nonneg (ratioEnvMarginal_nonneg hC.le) heff)
    hmuBar_pos.le
  have hρBar_lt : ρBar < 1 := (div_lt_one hmuBar_pos).mpr hdrift
  obtain ⟨θ, ⟨hθ0, hθ1⟩, M, _, hev_geom⟩ :=
    eventually_qbdStationaryDist_le_geom_rapid heff hmu hC hdrift heta_pos heta_top heta_ratio
  have hevE := heta_pos.and ((eventually_avgRate_lt_rapid hC hdrift heta_pos heta_ratio).and
    hev_geom)
  have hmarg_lim := tendsto_twoPhaseEnvMarginal_of_tendsto_div (by linarith : 1 + C ≠ 0)
    (heta_pos.mono fun x hx ↦ ⟨(hx 1).ne', (add_pos (hx 0) (hx 1)).ne'⟩) heta_ratio
  have hphase_diff (j : Fin 2) (k : ℕ) :
      Tendsto (fun x ↦ p x j k - ratioEnvMarginal C j * π x k) l (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ p x j k - twoPhaseEnvMarginal (etaFam x) j * π x k) l (𝓝 0) := by
      refine squeeze_zero_norm' (hevE.mono fun x ⟨hx_pos, hx_drift, _⟩ ↦ ?_)
        (tendsto_const_nhds.div_atTop heta_top :
          Tendsto (fun x ↦ 2 * (1 * effLam 0 + mu 0) / etaFam x 1) l (𝓝 0))
      have hp := isTwoPhaseQueueStationary_qbdStationaryDist_one heff hmu hx_pos hx_drift
      have hb := hp.abs_phase_switch_diff_le (M := 1) (fun _ ↦ by simp) (heff 0) (hmu 0).le k
      have hsum_pos : 0 < etaFam x 0 + etaFam x 1 := add_pos (hx_pos 0) (hx_pos 1)
      have hident : p x j k - twoPhaseEnvMarginal (etaFam x) j * π x k =
          (if j = 0 then 1 else -1) *
            (etaFam x 0 * p x 0 k - etaFam x 1 * p x 1 k) / (etaFam x 0 + etaFam x 1) := by
        rcases fin_two_cases j with rfl | rfl <;>
          simp only [π, twoPhaseEnvMarginal_apply, otherPhase_zero, otherPhase_one, ↓reduceIte,
            one_ne_zero] <;> field_simp [hsum_pos.ne'] <;> ring
      rw [Real.norm_eq_abs, hident, abs_div, abs_mul, abs_of_pos hsum_pos]
      have hsign : |(if j = 0 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
      rw [hsign, one_mul]
      exact (div_le_div_of_nonneg_right hb hsum_pos.le).trans
        (div_le_div_of_nonneg_left (by linarith [heff 0, hmu 0]) (hx_pos 1)
          (by linarith [hx_pos 0]))
    have hπ_bdd : ∀ᶠ x in l, |π x k| ≤ 2 := hevE.mono fun x ⟨hx_pos, hx_drift, _⟩ ↦ by
      have hp := isTwoPhaseQueueStationary_qbdStationaryDist_one heff hmu hx_pos hx_drift
      rw [abs_of_nonneg (add_nonneg (hp.nonneg 0 k) (hp.nonneg 1 k))]
      linarith [hp.le_one 0 k, hp.le_one 1 k]
    have h2 := tendsto_mul_zero_of_eventually_abs_le hπ_bdd (by
      simpa only [sub_self] using (tendsto_pi_nhds.mp hmarg_lim j).sub
        (tendsto_const_nhds (x := ratioEnvMarginal C j)))
    simpa only [add_zero, show ∀ x, (p x j k - twoPhaseEnvMarginal (etaFam x) j * π x k) +
      π x k * (twoPhaseEnvMarginal (etaFam x) j - ratioEnvMarginal C j) =
      p x j k - ratioEnvMarginal C j * π x k from fun _ ↦ by ring] using h1.add h2
  have hlevel_step (k : ℕ) : Tendsto (fun x ↦ π x (k + 1) - ρBar * π x k) l (𝓝 0) := by
    have hlhs : Tendsto (fun x ↦ (effLam 0 * p x 0 k + effLam 1 * p x 1 k) - lamBar * π x k)
        l (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := effLam 0)).mul (hphase_diff 0 k)).add
        ((tendsto_const_nhds (x := effLam 1)).mul (hphase_diff 1 k))
      rw [mul_zero, mul_zero, add_zero] at h
      exact h.congr fun _ ↦ by dsimp only [lamBar]; rw [avgRate_def]; ring
    have hrhs : Tendsto (fun x ↦
        (mu 0 * p x 0 (k + 1) + mu 1 * p x 1 (k + 1)) - muBar * π x (k + 1)) l (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := mu 0)).mul (hphase_diff 0 (k + 1))).add
        ((tendsto_const_nhds (x := mu 1)).mul (hphase_diff 1 (k + 1)))
      rw [mul_zero, mul_zero, add_zero] at h
      exact h.congr fun _ ↦ by dsimp only [muBar]; rw [avgRate_def]; ring
    have hsub := hlhs.sub hrhs; rw [sub_zero] at hsub
    have hdiff_mu : Tendsto (fun x ↦ muBar * π x (k + 1) - lamBar * π x k) l (𝓝 0) :=
      hsub.congr' (hevE.mono fun x ⟨hx_pos, hx_drift, _⟩ ↦ by
        have hbal := (isTwoPhaseQueueStationary_qbdStationaryDist_one heff hmu hx_pos
          hx_drift).level_balance k
        simp only [one_mul] at hbal
        change (effLam 0 * p x 0 k + effLam 1 * p x 1 k - lamBar * π x k) -
          (mu 0 * p x 0 (k + 1) + mu 1 * p x 1 (k + 1) - muBar * π x (k + 1)) = _
        linarith)
    have hdiv := hdiff_mu.const_mul muBar⁻¹; rw [mul_zero] at hdiv
    exact hdiv.congr fun _ ↦ by dsimp only [ρBar]; field_simp [hmuBar_pos.ne']
  have hπ_pow (k : ℕ) : Tendsto (fun x ↦ π x k - ρBar ^ k * π x 0) l (𝓝 0) := by
    induction k with
    | zero => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
    | succ k ih =>
      have h := (hlevel_step k).add ((tendsto_const_nhds (x := ρBar)).mul ih)
      rw [mul_zero, add_zero] at h; exact h.congr fun _ ↦ by rw [pow_succ']; ring
  have hdom : Tendsto (fun x ↦ ∑' k : ℕ, (π x k - ρBar ^ k * π x 0)) l (𝓝 (∑' _ : ℕ, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one hρBar_nn hρBar_lt).add
        ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left (2 * M)))
      hπ_pow
      (hevE.mono fun x ⟨hx_pos, hx_drift, hx_geom⟩ k ↦ by
        have hp := isTwoPhaseQueueStationary_qbdStationaryDist_one heff hmu hx_pos hx_drift
        have hsum_π : HasSum (π x) 1 := by
          simpa only [π, hp.tsum_add_tsum] using
            (hp.summable_phase 0).hasSum.add (hp.summable_phase 1).hasSum
        have hπ0_nn : 0 ≤ π x 0 := add_nonneg (hp.nonneg 0 0) (hp.nonneg 1 0)
        have hπ0_le1 : π x 0 ≤ 1 := by
          rw [← hsum_π.tsum_eq]
          exact hsum_π.summable.le_tsum 0 fun m _ ↦ add_nonneg (hp.nonneg 0 m) (hp.nonneg 1 m)
        have hπk_nn : 0 ≤ π x k := add_nonneg (hp.nonneg 0 k) (hp.nonneg 1 k)
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (abs_sub _ _).trans (add_le_add
          (by rw [abs_of_nonneg (mul_nonneg (pow_nonneg hρBar_nn k) hπ0_nn)]
              exact (mul_le_mul_of_nonneg_left hπ0_le1 (pow_nonneg hρBar_nn k)).trans_eq
                (mul_one _))
          (by rw [abs_of_nonneg hπk_nn]; linarith [hx_geom 0 k, hx_geom 1 k])))
  rw [tsum_zero] at hdom
  have h1ρ_ne : 1 - ρBar ≠ 0 := (sub_pos.mpr hρBar_lt).ne'
  have htsum_eq : ∀ᶠ x in l, ∑' k : ℕ, (π x k - ρBar ^ k * π x 0) =
      1 - (1 - ρBar)⁻¹ * π x 0 := hevE.mono fun x ⟨hx_pos, hx_drift, _⟩ ↦ by
    have hp := isTwoPhaseQueueStationary_qbdStationaryDist_one heff hmu hx_pos hx_drift
    have hsum_π : HasSum (π x) 1 := by
      simpa only [π, hp.tsum_add_tsum] using
        (hp.summable_phase 0).hasSum.add (hp.summable_phase 1).hasSum
    exact (hsum_π.sub ((hasSum_geometric_of_lt_one hρBar_nn hρBar_lt).mul_right (π x 0))).tsum_eq
  have hπ0 : Tendsto (fun x ↦ π x 0) l (𝓝 (1 - ρBar)) := by
    have hsub1 : Tendsto (fun x ↦ 1 - (1 - ρBar)⁻¹ * π x 0) l (𝓝 0) := hdom.congr' htsum_eq
    have hm := (tendsto_const_nhds (x := 1 - ρBar)).sub ((tendsto_const_nhds (x := 1 - ρBar)).mul
      hsub1)
    rw [mul_zero, sub_zero] at hm
    exact hm.congr fun x ↦ by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ h1ρ_ne, one_mul, sub_sub_cancel]
  have hπn : Tendsto (fun x ↦ π x n) l (𝓝 (geomQueueDist ρBar n)) := by
    have hm := (hπ_pow n).add ((tendsto_const_nhds (x := ρBar ^ n)).mul hπ0)
    rw [zero_add, mul_comm (ρBar ^ n), ← geomQueueDist_apply] at hm
    exact hm.congr fun _ ↦ sub_add_cancel _ _
  have hfin := (hphase_diff i n).add ((tendsto_const_nhds (x := ratioEnvMarginal C i)).mul hπn)
  rw [zero_add] at hfin; exact hfin.congr fun _ ↦ sub_add_cancel _ _

end RapidOscillation

/-! #### 5B. Slow-transition singular-perturbation limit -/

section SlowTransitions

variable {α : Type*} {l : Filter α} {effLam mu : Fin 2 → ℝ} {etaFam : α → Fin 2 → ℝ} {C : ℝ}

private lemma avgRate_lt_of_phase_lt {eta : Fin 2 → ℝ} (heta : ∀ i, 0 < eta i)
    (hstab : ∀ i, effLam i < mu i) :
    avgRate (twoPhaseEnvMarginal eta) effLam < avgRate (twoPhaseEnvMarginal eta) mu := by
  have hp := twoPhaseEnvMarginal_pos heta
  rw [avgRate_def, avgRate_def]
  exact add_lt_add (mul_lt_mul_of_pos_left (hstab 0) (hp 0))
    (mul_lt_mul_of_pos_left (hstab 1) (hp 1))

private lemma tendsto_eta_zero_both (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (j : Fin 2) :
    Tendsto (fun x ↦ etaFam x j) l (𝓝 0) := by
  rcases fin_two_cases j with rfl | rfl
  · exact Tendsto.congr' (heta_pos.mono fun x hx ↦ div_mul_cancel₀ _ (hx 1).ne')
      (by simpa only [mul_zero] using heta_ratio.mul heta_zero)
  · exact heta_zero

private lemma exists_slow_pow_bound (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i)
    (hstab : ∀ i, effLam i < mu i) (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ x in l, ∀ (n : ℕ) (i j : Fin 2),
      (qbdRateMatrix effLam mu (etaFam x) ^ n) i j ≤ θ ^ n := by
  let ρMax := max (effLam 0 / mu 0) (effLam 1 / mu 1)
  have hρ0 : 0 ≤ ρMax := le_trans (div_nonneg (heff 0) (hmu 0).le) (le_max_left _ _)
  have hρ1 : ρMax < 1 := max_lt ((div_lt_one (hmu 0)).mpr (hstab 0))
    ((div_lt_one (hmu 1)).mpr (hstab 1))
  let θ : ℝ := (1 + ρMax) / 2
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have heta_both := tendsto_eta_zero_both heta_pos heta_zero heta_ratio
  have hone_sub (j : Fin 2) : ∀ᶠ x in l,
      (((1 : Fin 2 → ℝ) ᵥ* (qbdUpBlock effLam + θ • qbdDiagBlock effLam mu (etaFam x) +
        (θ ^ 2) • qbdDownBlock mu)) j) ≤ 0 := by
    have hρj_lt : effLam j / mu j < θ := by
      have hle : effLam j / mu j ≤ ρMax := by
        rcases fin_two_cases j with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
      dsimp [θ]; linarith
    have hlim_neg : (θ - 1) * (mu j * θ - effLam j) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hθ_mem.2)
        (by linarith [(div_lt_iff₀ (hmu j)).mp hρj_lt])
    have hlim : Tendsto (fun x ↦
        ((1 : Fin 2 → ℝ) ᵥ* (qbdUpBlock effLam + θ • qbdDiagBlock effLam mu (etaFam x) +
          (θ ^ 2) • qbdDownBlock mu)) j) l (𝓝 ((θ - 1) * (mu j * θ - effLam j))) := by
      have h0 : Tendsto (fun x ↦ (θ - 1) * (mu j * θ - effLam j) +
          (etaFam x (otherPhase j) - etaFam x j) * θ) l
          (𝓝 ((θ - 1) * (mu j * θ - effLam j) + (0 - 0) * θ)) :=
        tendsto_const_nhds.add (((heta_both (otherPhase j)).sub (heta_both j)).mul
          tendsto_const_nhds)
      simp only [sub_self, zero_mul, add_zero] at h0
      refine h0.congr fun x ↦ ?_
      simp only [Matrix.vecMul, dotProduct, sum_fin_two_otherPhase _ j, Pi.one_apply, one_mul,
        qbdCharMatrix_apply, qbdDriftPolyP, ↓reduceIte, (otherPhase_ne_self j).symm]; ring
    exact (hlim.eventually (gt_mem_nhds hlim_neg)).mono fun _ hx ↦ hx.le
  refine ⟨θ, hθ_mem, (heta_pos.and ((hone_sub 0).and (hone_sub 1))).mono fun x ⟨hx_pos, hx0, hx1⟩
    n i j ↦ ?_⟩
  have hbound := qbdRateMatrix_pow_le_of_sub_eigenvector heff hmu hx_pos
    (avgRate_lt_of_phase_lt hx_pos hstab) (u := 1) (m := 1) (M' := 1) one_pos
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hθ_mem.1.le
    (fun k ↦ by rcases fin_two_cases k with rfl | rfl; exacts [hx0, hx1]) n i j
  simpa only [div_self one_ne_zero, one_mul] using hbound

/-- Uniform geometric tail bound on `qbdStationaryDist effLam mu (etaFam x)` in the
slow-transition regime `etaFam x 1 → 0`, `etaFam x 0 / etaFam x 1 → C`. -/
theorem eventually_qbdStationaryDist_le_geom_slow
    (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i) (hstab : ∀ i, effLam i < mu i)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0,
      ∀ᶠ x in l, ∀ i n, qbdStationaryDist effLam mu (etaFam x) i n ≤ M * θ ^ n := by
  obtain ⟨θ, hθ_mem, hev_pow⟩ :=
    exists_slow_pow_bound heff hmu hstab heta_pos heta_zero heta_ratio
  refine ⟨θ, hθ_mem, 1, one_pos, (heta_pos.and hev_pow).mono fun x ⟨hx_pos, hx_pow⟩ i n ↦ ?_⟩
  rw [one_mul]
  exact qbdStationaryDist_le_of_pow_le heff hmu hx_pos (avgRate_lt_of_phase_lt hx_pos hstab)
    (fun j k ↦ hx_pow n j k) i

/-- In the slow-transition regime `etaFam x 1 → 0`, `etaFam x 0 / etaFam x 1 → C` with within-phase
stability `effLam i < mu i`, `qbdRateMatrix effLam mu (etaFam x)` converges to
`Matrix.diagonal (fun i ↦ effLam i / mu i)`. -/
theorem tendsto_qbdRateMatrix_slow
    (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i) (hstab : ∀ i, effLam i < mu i)
    (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) :
    Tendsto (fun x ↦ qbdRateMatrix effLam mu (etaFam x)) l
      (𝓝 (Matrix.diagonal (fun i ↦ effLam i / mu i))) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hev_pow⟩ :=
    exists_slow_pow_bound heff hmu hstab heta_pos heta_zero heta_ratio
  have heta_both := tendsto_eta_zero_both heta_pos heta_zero heta_ratio
  have hgen_zero (i j : Fin 2) :
      Tendsto (fun x ↦ twoPhaseEnvGen (etaFam x) i j) l (𝓝 0) := by
    simp_rw [twoPhaseEnvGen_apply]; split_ifs
    · simpa only [neg_zero] using (heta_both i).neg
    · exact heta_both i
  have hinv_bdd (i k : Fin 2) : ∀ᶠ x in l,
      |(1 - qbdRateMatrix effLam mu (etaFam x))⁻¹ i k| ≤ (1 - θ)⁻¹ :=
    (heta_pos.and hev_pow).mono fun x ⟨hx_pos, hx_pow⟩ ↦ by
      have hx_drift := avgRate_lt_of_phase_lt hx_pos hstab
      rw [abs_of_nonneg (inv_one_sub_qbdRateMatrix_nonneg heff hmu hx_pos hx_drift i k)]
      have hsum_R := Pi.hasSum.mp (Pi.hasSum.mp
        (hasSum_qbdRateMatrix_pow heff hmu hx_pos hx_drift) i) k
      have hsum_θ := hasSum_geometric_of_lt_one hθ0.le hθ1
      rw [← hsum_R.tsum_eq, ← hsum_θ.tsum_eq]
      exact Summable.tsum_le_tsum (fun n ↦ hx_pow n i k) hsum_R.summable hsum_θ.summable
  have hprod_zero (i j : Fin 2) : Tendsto (fun x ↦
      ((1 - qbdRateMatrix effLam mu (etaFam x))⁻¹ * twoPhaseEnvGen (etaFam x)) i j) l (𝓝 0) := by
    simp_rw [Matrix.mul_apply, Fin.sum_univ_two]
    simpa only [add_zero] using
      (tendsto_mul_zero_of_eventually_abs_le (hinv_bdd i 0) (hgen_zero 0 j)).add
        (tendsto_mul_zero_of_eventually_abs_le (hinv_bdd i 1) (hgen_zero 1 j))
  have hB_plus_RA2_zero (i j : Fin 2) : Tendsto (fun x ↦
      (qbdBoundaryBlock effLam (etaFam x) +
        qbdRateMatrix effLam mu (etaFam x) * qbdDownBlock mu) i j) l (𝓝 0) := by
    refine (hprod_zero i j).congr' (heta_pos.mono fun x hx_pos ↦ ?_)
    have hx_drift := avgRate_lt_of_phase_lt hx_pos hstab
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_qbdRateMatrix heff hmu hx_pos hx_drift)
    have hfac := congr_arg ((1 - qbdRateMatrix effLam mu (etaFam x))⁻¹ * ·)
      (one_sub_qbdRateMatrix_mul_boundary heff hmu hx_pos hx_drift)
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] at hfac
    exact congr_fun (congr_fun hfac.symm i) j
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hB_lim : Tendsto (fun x ↦ qbdBoundaryBlock effLam (etaFam x) i j) l
      (𝓝 (-(Matrix.diagonal effLam i j))) := by
    simp_rw [qbdBoundaryBlock_def, Matrix.sub_apply]
    simpa only [zero_sub] using (hgen_zero i j).sub tendsto_const_nhds
  have hRA2_lim : Tendsto (fun x ↦
      (qbdRateMatrix effLam mu (etaFam x) * qbdDownBlock mu) i j) l
      (𝓝 (Matrix.diagonal effLam i j)) := by
    have h := (hB_plus_RA2_zero i j).sub hB_lim; rw [zero_sub, neg_neg] at h
    exact h.congr fun _ ↦ by simp [Matrix.add_apply]
  have hmul_eq (x : α) : (qbdRateMatrix effLam mu (etaFam x) * qbdDownBlock mu) i j =
      qbdRateMatrix effLam mu (etaFam x) i j * mu j := by
    rw [qbdDownBlock_def, Matrix.mul_diagonal]
  simp_rw [hmul_eq] at hRA2_lim
  have hdiv := hRA2_lim.mul_const (mu j)⁻¹
  have htarget : Matrix.diagonal effLam i j * (mu j)⁻¹ =
      Matrix.diagonal (fun k ↦ effLam k / mu k) i j := by
    rcases eq_or_ne i j with rfl | hij
    · simp [div_eq_mul_inv]
    · simp [hij]
  rw [htarget] at hdiv
  exact hdiv.congr fun _ ↦ by rw [mul_assoc, mul_inv_cancel₀ (hmu j).ne', mul_one]

/-- **Slow-transition singular-perturbation limit**: as `etaFam x 1 → 0` with
`etaFam x 0 / etaFam x 1 → C > 0` under within-phase stability `∀ i, effLam i < mu i`, the QBD
stationary distribution `qbdStationaryDist effLam mu (etaFam x) i n` converges pointwise to
`ratioEnvMarginal C i * geomQueueDist (effLam i / mu i) n`. -/
theorem tendsto_qbdStationaryDist_slow
    (heff : ∀ i, 0 ≤ effLam i) (hmu : ∀ i, 0 < mu i) (hstab : ∀ i, effLam i < mu i)
    (hC : 0 < C) (heta_pos : ∀ᶠ x in l, ∀ i, 0 < etaFam x i)
    (heta_zero : Tendsto (fun x ↦ etaFam x 1) l (𝓝 0))
    (heta_ratio : Tendsto (fun x ↦ etaFam x 0 / etaFam x 1) l (𝓝 C)) (i : Fin 2) (n : ℕ) :
    Tendsto (fun x ↦ qbdStationaryDist effLam mu (etaFam x) i n) l
      (𝓝 (ratioEnvMarginal C i * geomQueueDist (effLam i / mu i) n)) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun k ↦ effLam k / mu k)
  have hmarg := tendsto_twoPhaseEnvMarginal_of_tendsto_div (by linarith : 1 + C ≠ 0)
    (heta_pos.mono fun x hx ↦ ⟨(hx 1).ne', (add_pos (hx 0) (hx 1)).ne'⟩) heta_ratio
  have hR := tendsto_qbdRateMatrix_slow heff hmu hstab heta_pos heta_zero heta_ratio
  have hcont : Continuous (fun p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ ↦
      ((p.1 ᵥ* (1 - p.2)) ᵥ* (p.2 ^ n)) i) := by
    simp only [Matrix.vecMul, dotProduct]; fun_prop
  have hlim := (hcont.tendsto (ratioEnvMarginal C, D)).comp (hmarg.prodMk_nhds hR)
  have hval : ((ratioEnvMarginal C ᵥ* (1 - D)) ᵥ* (D ^ n)) i =
      ratioEnvMarginal C i * geomQueueDist (effLam i / mu i) n := by
    have hDpow : D ^ n = Matrix.diagonal (fun k ↦ (effLam k / mu k) ^ n) :=
      Matrix.diagonal_pow (fun k ↦ effLam k / mu k) n
    have h1D : (1 : Matrix (Fin 2) (Fin 2) ℝ) - D =
        Matrix.diagonal (fun k ↦ 1 - effLam k / mu k) := by
      ext a b; by_cases h : a = b <;> simp [D, h]
    rw [hDpow, h1D, geomQueueDist_apply]
    rcases fin_two_cases i with rfl | rfl <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
        one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add] <;> ring
  rwa [hval] at hlim

end SlowTransitions

end SingularPerturbations

end Papers.arxiv_2609_32345
