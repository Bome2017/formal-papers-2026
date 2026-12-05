module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2608_25300.CARESAVScheme
public import Papers.arxiv_2608_25300.SAVFramework

/-!
# CARE-SAV Fixed-Space Perturbation Stability

Formalization of the fixed-space perturbation stability recurrence for the nonlinear explicit
extrapolation in the reduced CARE-SAV scheme (Lemma 5.3 and Appendix F).

## Main declarations

- `discreteTimeDiff`, `IsPerturbedCARESAVStep`, `careSAVStateError`, `careSAVResidualNorm`,
  `outerMatrix`, `l2_opNorm_outerMatrix_le`, `careSAVPerturbMatrix`,
  `l2_opNorm_careSAVPerturbMatrix_sub_one_le`, `isUnit_and_l2_opNorm_inv_careSAVPerturbMatrix_le`,
  `careSAVPerturbMatrix_mul_error_increment_eq`, `careSAVMaxStep`, `careSAVStabilityConst`,
  `careSAVStateError_succ_le`, `exists_careSAV_perturbation_stability`,
  `careSAVStateError_startup_le`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 5.3, Lemma `\label{lem:Fixed-space Perturbation Stability}` (lines 819--837) and
    Appendix F (`\label{sec:pf:lem:Fixed-space Perturbation Stability}`,
    `\label{eq:SM fixed-space error equations}`--`\label{eq:SM scalar increment bound}`,
    lines 1420--1489).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2608_25300

/-! ### 1. Fixed-Space Perturbation Stability -/

section PerturbationStability
open scoped Matrix.Norms.L2Operator

/-- Forward discrete time difference `dt⁻¹ • (v (n + 1) - v n)` for any vector-valued sequence
`v : ℕ → E`. -/
noncomputable def discreteTimeDiff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (v : ℕ → E) (n : ℕ) : E :=
  dt⁻¹ • (v (n + 1) - v n)

theorem discreteTimeDiff_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (v : ℕ → E) (n : ℕ) :
    discreteTimeDiff dt v n = dt⁻¹ • (v (n + 1) - v n) := by rfl

/-- Perturbed CARE-SAV single-step equations for a reference sequence `(c_*^n, d_*^{n+1/2}, r_*^n)`
with derivative-scale residuals `(ρ_c, ρ_d, ρ_r)`. -/
def IsPerturbedCARESAVStep {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_star c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ)
    (c_next d_half : EuclideanSpace ℝ (Fin K)) (r_next : ℝ)
    (ρ_c ρ_d : EuclideanSpace ℝ (Fin K)) (ρ_r : ℝ) : Prop :=
  (dt⁻¹ • (c_next - c_n) = G_K.toEuclideanLin d_half + ρ_c) ∧
    (d_half = L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
      ((1 / 2 : ℝ) * (r_next + r_n)) • b_star + ρ_d) ∧
    (dt⁻¹ * (r_next - r_n) = (1 / 2 : ℝ) * ⟪b_star, dt⁻¹ • (c_next - c_n)⟫_ℝ + ρ_r)

theorem isPerturbedCARESAVStep_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_star c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ)
    (c_next d_half : EuclideanSpace ℝ (Fin K)) (r_next : ℝ)
    (ρ_c ρ_d : EuclideanSpace ℝ (Fin K)) (ρ_r : ℝ) :
    IsPerturbedCARESAVStep L_K G_K dt b_star c_n r_n c_next d_half r_next ρ_c ρ_d ρ_r =
      ((dt⁻¹ • (c_next - c_n) = G_K.toEuclideanLin d_half + ρ_c) ∧
        (d_half = L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
          ((1 / 2 : ℝ) * (r_next + r_n)) • b_star + ρ_d) ∧
        (dt⁻¹ * (r_next - r_n) = (1 / 2 : ℝ) * ⟪b_star, dt⁻¹ • (c_next - c_n)⟫_ℝ + ρ_r)) := by
  rfl

@[simp, grind =]
theorem isPerturbedCARESAVStep_iff {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_star c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ)
    (c_next d_half : EuclideanSpace ℝ (Fin K)) (r_next : ℝ)
    (ρ_c ρ_d : EuclideanSpace ℝ (Fin K)) (ρ_r : ℝ) :
    IsPerturbedCARESAVStep L_K G_K dt b_star c_n r_n c_next d_half r_next ρ_c ρ_d ρ_r ↔
      (dt⁻¹ • (c_next - c_n) = G_K.toEuclideanLin d_half + ρ_c) ∧
        (d_half = L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
          ((1 / 2 : ℝ) * (r_next + r_n)) • b_star + ρ_d) ∧
        (dt⁻¹ * (r_next - r_n) = (1 / 2 : ℝ) * ⟪b_star, dt⁻¹ • (c_next - c_n)⟫_ℝ + ρ_r) :=
  Iff.rfl

/-- At zero residuals `(0, 0, 0)`, `IsPerturbedCARESAVStep` coincides with `IsCARESAVStep`. -/
theorem isPerturbedCARESAVStep_zero_iff {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b c_n : EuclideanSpace ℝ (Fin K)) (r_n : ℝ)
    (c_next d_half : EuclideanSpace ℝ (Fin K)) (r_next : ℝ) :
    IsPerturbedCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next 0 0 0 ↔
      IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next := by
  rw [isPerturbedCARESAVStep_iff, isCARESAVStep_iff, add_zero, add_zero, add_zero]

/-- Combined reduced state error `‖c_* - c‖ + |r_* - r|`. -/
noncomputable def careSAVStateError {K : ℕ} (c_star c : EuclideanSpace ℝ (Fin K))
    (r_star r : ℝ) : ℝ :=
  ‖c_star - c‖ + |r_star - r|

theorem careSAVStateError_def {K : ℕ} (c_star c : EuclideanSpace ℝ (Fin K)) (r_star r : ℝ) :
    careSAVStateError c_star c r_star r = ‖c_star - c‖ + |r_star - r| := by rfl

theorem careSAVStateError_nonneg {K : ℕ} (c_star c : EuclideanSpace ℝ (Fin K)) (r_star r : ℝ) :
    0 ≤ careSAVStateError c_star c r_star r :=
  add_nonneg (norm_nonneg _) (abs_nonneg _)

@[simp, grind =]
theorem careSAVStateError_self {K : ℕ} (c : EuclideanSpace ℝ (Fin K)) (r : ℝ) :
    careSAVStateError c c r r = 0 := by
  simp [careSAVStateError_def]

/-- Combined derivative-scale residual norm `‖ρ_c‖ + ‖ρ_d‖ + |ρ_r|`. -/
noncomputable def careSAVResidualNorm {K : ℕ} (ρ_c ρ_d : EuclideanSpace ℝ (Fin K))
    (ρ_r : ℝ) : ℝ :=
  ‖ρ_c‖ + ‖ρ_d‖ + |ρ_r|

theorem careSAVResidualNorm_def {K : ℕ} (ρ_c ρ_d : EuclideanSpace ℝ (Fin K)) (ρ_r : ℝ) :
    careSAVResidualNorm ρ_c ρ_d ρ_r = ‖ρ_c‖ + ‖ρ_d‖ + |ρ_r| := by rfl

theorem careSAVResidualNorm_nonneg {K : ℕ} (ρ_c ρ_d : EuclideanSpace ℝ (Fin K)) (ρ_r : ℝ) :
    0 ≤ careSAVResidualNorm ρ_c ρ_d ρ_r :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)

@[simp, grind =]
theorem careSAVResidualNorm_zero {K : ℕ} :
    careSAVResidualNorm (0 : EuclideanSpace ℝ (Fin K)) 0 0 = 0 := by
  simp [careSAVResidualNorm_def]

/-- Rank-one outer-product matrix `(u vᵀ)_{i,j} = u_i v_j` on `Fin K`. -/
def outerMatrix {K : ℕ} (u v : EuclideanSpace ℝ (Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j

theorem outerMatrix_def {K : ℕ} (u v : EuclideanSpace ℝ (Fin K)) :
    outerMatrix u v = Matrix.of fun i j ↦ u.ofLp i * v.ofLp j := by rfl

@[simp, grind =]
theorem outerMatrix_apply {K : ℕ} (u v : EuclideanSpace ℝ (Fin K)) (i j : Fin K) :
    outerMatrix u v i j = u.ofLp i * v.ofLp j := by rfl

/-- Action of `outerMatrix u v` on a vector `x` equals `⟪v, x⟫_ℝ • u`. -/
theorem outerMatrix_toEuclideanLin {K : ℕ} (u v x : EuclideanSpace ℝ (Fin K)) :
    (outerMatrix u v).toEuclideanLin x = ⟪v, x⟫_ℝ • u := by
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, outerMatrix_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Spectral (`ℓ₂`-operator) norm bound `‖outerMatrix u v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem l2_opNorm_outerMatrix_le {K : ℕ} (u v : EuclideanSpace ℝ (Fin K)) :
    ‖outerMatrix u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg u) (norm_nonneg v)) fun x ↦ ?_
  change ‖(outerMatrix u v).toEuclideanLin x‖ ≤ ‖u‖ * ‖v‖ * ‖x‖
  rw [outerMatrix_toEuclideanLin, norm_smul, Real.norm_eq_abs]
  calc |⟪v, x⟫_ℝ| * ‖u‖ ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

/-- Fixed-space perturbation amplification matrix
`I_K - (dt / 2) • (G_K * L_K) - (dt / 4) • (G_K * outerMatrix b b)`. -/
noncomputable def careSAVPerturbMatrix {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (dt : ℝ) (b : EuclideanSpace ℝ (Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
  1 - (dt / 2) • (G_K * L_K) - (dt / 4) • (G_K * outerMatrix b b)

theorem careSAVPerturbMatrix_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (dt : ℝ) (b : EuclideanSpace ℝ (Fin K)) :
    careSAVPerturbMatrix L_K G_K dt b =
      1 - (dt / 2) • (G_K * L_K) - (dt / 4) • (G_K * outerMatrix b b) := by rfl

/-- Spectral perturbation bound
`‖careSAVPerturbMatrix L_K G_K dt b - 1‖ ≤ ((1/2)‖G_K‖‖L_K‖ + (1/4)‖G_K‖ B_b²) dt`. -/
theorem l2_opNorm_careSAVPerturbMatrix_sub_one_le {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    {dt B_b : ℝ} (hdt : 0 ≤ dt) {b : EuclideanSpace ℝ (Fin K)} (hb : ‖b‖ ≤ B_b) :
    ‖careSAVPerturbMatrix L_K G_K dt b - 1‖ ≤
      ((1 / 2 : ℝ) * ‖G_K‖ * ‖L_K‖ + (1 / 4 : ℝ) * ‖G_K‖ * B_b ^ 2) * dt := by
  have hB_b : 0 ≤ B_b := (norm_nonneg b).trans hb
  rw [careSAVPerturbMatrix_def,
    show (1 : Matrix (Fin K) (Fin K) ℝ) - (dt / 2) • (G_K * L_K) -
        (dt / 4) • (G_K * outerMatrix b b) - 1 =
      -((dt / 2) • (G_K * L_K) + (dt / 4) • (G_K * outerMatrix b b)) by abel,
    norm_neg]
  have h1 : ‖(dt / 2) • (G_K * L_K)‖ ≤ (1 / 2 : ℝ) * ‖G_K‖ * ‖L_K‖ * dt := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (dt / 2) * ‖G_K * L_K‖ ≤ (dt / 2) * (‖G_K‖ * ‖L_K‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul G_K L_K) (by linarith)
      _ = (1 / 2 : ℝ) * ‖G_K‖ * ‖L_K‖ * dt := by ring
  have h2 : ‖(dt / 4) • (G_K * outerMatrix b b)‖ ≤ (1 / 4 : ℝ) * ‖G_K‖ * B_b ^ 2 * dt := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have hbb : ‖outerMatrix b b‖ ≤ B_b ^ 2 := by
      calc ‖outerMatrix b b‖ ≤ ‖b‖ * ‖b‖ := l2_opNorm_outerMatrix_le b b
        _ ≤ B_b * B_b := mul_le_mul hb hb (norm_nonneg b) hB_b
        _ = B_b ^ 2 := (sq B_b).symm
    calc (dt / 4) * ‖G_K * outerMatrix b b‖
        ≤ (dt / 4) * (‖G_K‖ * ‖outerMatrix b b‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul G_K _) (by linarith)
      _ ≤ (dt / 4) * (‖G_K‖ * B_b ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbb (norm_nonneg G_K)) (by linarith)
      _ = (1 / 4 : ℝ) * ‖G_K‖ * B_b ^ 2 * dt := by ring
  linarith [norm_add_le ((dt / 2) • (G_K * L_K)) ((dt / 4) • (G_K * outerMatrix b b))]

/-- Invertibility and uniform spectral inverse bound `‖K_n⁻¹‖ ≤ 2` under the small-step condition
`((1/2)‖G_K‖‖L_K‖ + (1/4)‖G_K‖ B_b²) dt ≤ 1/2`. -/
theorem isUnit_and_l2_opNorm_inv_careSAVPerturbMatrix_le {K : ℕ}
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ) {dt B_b : ℝ} (hdt : 0 ≤ dt)
    {b : EuclideanSpace ℝ (Fin K)} (hb : ‖b‖ ≤ B_b)
    (hsmall : ((1 / 2 : ℝ) * ‖G_K‖ * ‖L_K‖ + (1 / 4 : ℝ) * ‖G_K‖ * B_b ^ 2) * dt ≤ 1 / 2) :
    IsUnit (careSAVPerturbMatrix L_K G_K dt b) ∧
      ‖(careSAVPerturbMatrix L_K G_K dt b)⁻¹‖ ≤ 2 := by
  set E := careSAVPerturbMatrix L_K G_K dt b - 1
  have hE : ‖E‖ ≤ 1 / 2 :=
    (l2_opNorm_careSAVPerturbMatrix_sub_one_le L_K G_K hdt hb).trans hsmall
  have h1inv : ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ ≤ 1 := by
    rw [inv_one]
    by_cases hK : Nonempty (Fin K)
    · rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
    · have : IsEmpty (Fin K) := not_nonempty_iff.mp hK
      have h0 : (1 : Matrix (Fin K) (Fin K) ℝ) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; exact zero_le_one
  have hprod : ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ * ‖E‖ ≤ 1 / 2 :=
    (mul_le_of_le_one_left (norm_nonneg E) h1inv).trans hE
  have hprod_lt : ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ * ‖E‖ < 1 := by linarith
  obtain ⟨hu, hinv⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one hprod_lt
  rw [add_sub_cancel] at hu hinv
  refine ⟨hu, hinv.trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Exact fixed-space error increment identity relating
`(careSAVPerturbMatrix L_K G_K dt b) (e_c^{n+1} - e_c^n)` and `e_r^{n+1} - e_r^n` to the current
errors `(e_c^n, e_r^n)`, the nonlinear direction defect `β = b_* - b`, and the step residuals. -/
theorem careSAVPerturbMatrix_mul_error_increment_eq {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} {dt : ℝ} (hdt : dt ≠ 0)
    {b_star b c_star_n c_star_next d_star c_n c_next d_half ρ_c ρ_d : EuclideanSpace ℝ (Fin K)}
    {r_star_n r_star_next r_n r_next ρ_r : ℝ}
    (hRef : IsPerturbedCARESAVStep L_K G_K dt b_star c_star_n r_star_n c_star_next d_star
      r_star_next ρ_c ρ_d ρ_r)
    (hNum : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next) :
    let e_c_n := c_star_n - c_n
    let e_c_next := c_star_next - c_next
    let e_r_n := r_star_n - r_n
    let e_r_next := r_star_next - r_next
    let β := b_star - b
    let χ := (1 / 2 : ℝ) * ⟪β, dt⁻¹ • (c_star_next - c_star_n)⟫_ℝ + ρ_r
    (e_r_next - e_r_n = (1 / 2 : ℝ) * ⟪b, e_c_next - e_c_n⟫_ℝ + dt * χ) ∧
      (careSAVPerturbMatrix L_K G_K dt b).toEuclideanLin (e_c_next - e_c_n) =
        dt • (G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n) +
            e_r_n • G_K.toEuclideanLin b +
            ((1 / 2 : ℝ) * (r_star_next + r_star_n)) • G_K.toEuclideanLin β +
            G_K.toEuclideanLin ρ_d + ρ_c) +
          (dt ^ 2 / 2 * χ) • G_K.toEuclideanLin b := by
  intro e_c_n e_c_next e_r_n e_r_next β χ
  rcases (isPerturbedCARESAVStep_iff L_K G_K dt b_star c_star_n r_star_n c_star_next d_star
    r_star_next ρ_c ρ_d ρ_r).mp hRef with ⟨hRc, hRd, hRr⟩
  rcases (isCARESAVStep_iff L_K G_K dt b c_n r_n c_next d_half r_next).mp hNum with ⟨hNc, hNd, hNr⟩
  have hde_c : e_c_next - e_c_n =
      dt • (G_K.toEuclideanLin (d_star - d_half) + ρ_c) := by
    have h1 : dt⁻¹ • (e_c_next - e_c_n) = G_K.toEuclideanLin (d_star - d_half) + ρ_c := by
      have he : e_c_next - e_c_n = (c_star_next - c_star_n) - (c_next - c_n) := by
        dsimp only [e_c_next, e_c_n]; abel
      rw [he, smul_sub, hRc, hNc, map_sub]; abel
    calc e_c_next - e_c_n
        = (dt * dt⁻¹) • (e_c_next - e_c_n) := by rw [mul_inv_cancel₀ hdt, one_smul]
      _ = dt • (dt⁻¹ • (e_c_next - e_c_n)) := mul_smul dt dt⁻¹ _
      _ = dt • (G_K.toEuclideanLin (d_star - d_half) + ρ_c) := by rw [h1]
  have hde_r : e_r_next - e_r_n = (1 / 2 : ℝ) * ⟪b, e_c_next - e_c_n⟫_ℝ + dt * χ := by
    have hsub : dt⁻¹ * (e_r_next - e_r_n) =
        (1 / 2 : ℝ) * ⟪b, dt⁻¹ • (e_c_next - e_c_n)⟫_ℝ + χ := by
      have h1 : dt⁻¹ * (e_r_next - e_r_n) =
          (1 / 2 : ℝ) * ⟪b_star, dt⁻¹ • (c_star_next - c_star_n)⟫_ℝ + ρ_r -
            (1 / 2 : ℝ) * ⟪b, dt⁻¹ • (c_next - c_n)⟫_ℝ := by
        rw [show e_r_next - e_r_n = (r_star_next - r_star_n) - (r_next - r_n) by
            dsimp only [e_r_next, e_r_n]; ring,
          mul_sub, hRr, hNr]
      have he_smul : dt⁻¹ • (e_c_next - e_c_n) =
          dt⁻¹ • (c_star_next - c_star_n) - dt⁻¹ • (c_next - c_n) := by
        have he : e_c_next - e_c_n = (c_star_next - c_star_n) - (c_next - c_n) := by
          dsimp only [e_c_next, e_c_n]; abel
        rw [he, smul_sub]
      rw [h1, he_smul, inner_sub_right]
      dsimp only [χ, β]
      rw [inner_sub_left]; ring
    rw [real_inner_smul_right] at hsub
    have hmul := congrArg (dt * ·) hsub
    have hleft : dt * (dt⁻¹ * (e_r_next - e_r_n)) = e_r_next - e_r_n := by
      rw [← mul_assoc, mul_inv_cancel₀ hdt, one_mul]
    have hright : dt * ((1 / 2 : ℝ) * (dt⁻¹ * ⟪b, e_c_next - e_c_n⟫_ℝ) + χ) =
        (1 / 2 : ℝ) * ⟪b, e_c_next - e_c_n⟫_ℝ + dt * χ := by
      field_simp [hdt]
    linarith
  have he_r_mid : (1 / 2 : ℝ) * (e_r_next + e_r_n) =
      e_r_n + (1 / 4 : ℝ) * ⟪b, e_c_next - e_c_n⟫_ℝ + (dt / 2) * χ := by linarith
  have he_c_mid :
      (1 / 2 : ℝ) • (e_c_next + e_c_n) = e_c_n + (1 / 2 : ℝ) • (e_c_next - e_c_n) := by
    module
  have he_d : d_star - d_half =
      L_K.toEuclideanLin (e_c_n + (1 / 2 : ℝ) • (e_c_next - e_c_n)) +
        (e_r_n + (1 / 4 : ℝ) * ⟪b, e_c_next - e_c_n⟫_ℝ + (dt / 2) * χ) • b +
        ((1 / 2 : ℝ) * (r_star_next + r_star_n)) • β + ρ_d := by
    have hsub : d_star - d_half =
        L_K.toEuclideanLin ((1 / 2 : ℝ) • (e_c_next + e_c_n)) +
          ((1 / 2 : ℝ) * (e_r_next + e_r_n)) • b +
          ((1 / 2 : ℝ) * (r_star_next + r_star_n)) • β + ρ_d := by
      rw [hRd, hNd]
      have hL : L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_star_next + c_star_n)) -
          L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) =
          L_K.toEuclideanLin ((1 / 2 : ℝ) • (e_c_next + e_c_n)) := by
        rw [← map_sub, ← smul_sub]; congr 2; dsimp only [e_c_next, e_c_n]; abel
      have hrb : ((1 / 2 : ℝ) * (r_star_next + r_star_n)) • b_star -
          ((1 / 2 : ℝ) * (r_next + r_n)) • b =
          ((1 / 2 : ℝ) * (e_r_next + e_r_n)) • b +
            ((1 / 2 : ℝ) * (r_star_next + r_star_n)) • β := by
        dsimp only [β, e_r_next, e_r_n]
        have : (1 / 2 : ℝ) * (r_star_next - r_next + (r_star_n - r_n)) =
            (1 / 2 : ℝ) * (r_star_next + r_star_n) - (1 / 2 : ℝ) * (r_next + r_n) := by ring
        rw [this, sub_smul, smul_sub]; abel
      calc L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_star_next + c_star_n)) +
              ((1 / 2 : ℝ) * (r_star_next + r_star_n)) • b_star + ρ_d -
              (L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n)) +
                ((1 / 2 : ℝ) * (r_next + r_n)) • b)
          = (L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_star_next + c_star_n)) -
              L_K.toEuclideanLin ((1 / 2 : ℝ) • (c_next + c_n))) +
            (((1 / 2 : ℝ) * (r_star_next + r_star_n)) • b_star -
              ((1 / 2 : ℝ) * (r_next + r_n)) • b) + ρ_d := by abel
        _ = _ := by rw [hL, hrb]; abel
    rw [hsub, he_c_mid, he_r_mid]
  refine ⟨hde_r, ?_⟩
  have hKlin : ∀ v : EuclideanSpace ℝ (Fin K),
      (careSAVPerturbMatrix L_K G_K dt b).toEuclideanLin v =
        v - (dt / 2) • G_K.toEuclideanLin (L_K.toEuclideanLin v) -
          (dt / 4) • G_K.toEuclideanLin (⟪b, v⟫_ℝ • b) := fun v ↦ by
    rw [careSAVPerturbMatrix_def, map_sub, map_sub, Matrix.toLpLin_one, map_smul, map_smul,
      Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      outerMatrix_toEuclideanLin]
  rw [hKlin (e_c_next - e_c_n)]
  nth_rw 1 [hde_c]
  rw [he_d]
  simp only [map_add, map_smul, smul_add, smul_smul]
  module

/-- Explicit positive time-step threshold
`(1 + ‖G_K‖ * ‖L_K‖ + (1 / 2) * ‖G_K‖ * B_b ^ 2)⁻¹` ensuring both `dt ≤ 1` and
`((1 / 2) * ‖G_K‖ * ‖L_K‖ + (1 / 4) * ‖G_K‖ * B_b ^ 2) * dt ≤ 1 / 2`. -/
noncomputable def careSAVMaxStep {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (B_b : ℝ) : ℝ :=
  (1 + ‖G_K‖ * ‖L_K‖ + (1 / 2 : ℝ) * ‖G_K‖ * B_b ^ 2)⁻¹

theorem careSAVMaxStep_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (B_b : ℝ) :
    careSAVMaxStep L_K G_K B_b = (1 + ‖G_K‖ * ‖L_K‖ + (1 / 2 : ℝ) * ‖G_K‖ * B_b ^ 2)⁻¹ := by rfl

/-- Strict positivity `0 < careSAVMaxStep L_K G_K B_b` for any matrices `L_K, G_K` and `B_b : ℝ`. -/
theorem careSAVMaxStep_pos {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (B_b : ℝ) :
    0 < careSAVMaxStep L_K G_K B_b := by
  rw [careSAVMaxStep_def]
  have hG := norm_nonneg G_K; have hL := norm_nonneg L_K
  exact inv_pos.mpr (by positivity)

/-- Upper bound `careSAVMaxStep L_K G_K B_b ≤ 1`. -/
theorem careSAVMaxStep_le_one {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (B_b : ℝ) :
    careSAVMaxStep L_K G_K B_b ≤ 1 := by
  rw [careSAVMaxStep_def]
  have h1 : 1 ≤ 1 + ‖G_K‖ * ‖L_K‖ + (1 / 2 : ℝ) * ‖G_K‖ * B_b ^ 2 := by
    have hG := norm_nonneg G_K; have hL := norm_nonneg L_K
    linarith [mul_nonneg hG hL, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hG)
      (sq_nonneg B_b)]
  exact inv_le_one_of_one_le₀ h1

/-- Whenever `0 ≤ dt` and `dt ≤ careSAVMaxStep L_K G_K B_b`, both `dt ≤ 1` and the spectral
perturbation smallness bound hold. -/
theorem careSAVPerturbMatrix_small_of_le_maxStep {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    {dt B_b : ℝ} (hdt : 0 ≤ dt) (hle : dt ≤ careSAVMaxStep L_K G_K B_b) :
    dt ≤ 1 ∧
      ((1 / 2 : ℝ) * ‖G_K‖ * ‖L_K‖ + (1 / 4 : ℝ) * ‖G_K‖ * B_b ^ 2) * dt ≤ 1 / 2 := by
  refine ⟨hle.trans (careSAVMaxStep_le_one L_K G_K B_b), ?_⟩
  set D := 1 + ‖G_K‖ * ‖L_K‖ + (1 / 2 : ℝ) * ‖G_K‖ * B_b ^ 2
  have hG := norm_nonneg G_K; have hL := norm_nonneg L_K
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hD_dt : D * dt ≤ 1 := by
    calc D * dt ≤ D * D⁻¹ := mul_le_mul_of_nonneg_left hle hD_pos.le
      _ = 1 := mul_inv_cancel₀ hD_pos.ne'
  have hsub : 2 * (((1 / 2 : ℝ) * ‖G_K‖ * ‖L_K‖ + (1 / 4 : ℝ) * ‖G_K‖ * B_b ^ 2) * dt) ≤
      D * dt := by
    have : 2 * ((1 / 2 : ℝ) * ‖G_K‖ * ‖L_K‖ + (1 / 4 : ℝ) * ‖G_K‖ * B_b ^ 2) ≤ D := by
      dsimp only [D]; linarith
    calc 2 * (((1 / 2 : ℝ) * ‖G_K‖ * ‖L_K‖ + (1 / 4 : ℝ) * ‖G_K‖ * B_b ^ 2) * dt)
        = (2 * ((1 / 2 : ℝ) * ‖G_K‖ * ‖L_K‖ + (1 / 4 : ℝ) * ‖G_K‖ * B_b ^ 2)) * dt := by ring
      _ ≤ D * dt := mul_le_mul_of_nonneg_right this hdt
  linarith

/-- Explicit fixed-space perturbation stability constant `C_K ≥ 0` depending only on
`(‖G_K‖, ‖L_K‖, L_b, B_b, B_r, B_t)` and independent of the step index `n` and time step `dt`. -/
noncomputable def careSAVStabilityConst {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (L_b B_b B_r B_t : ℝ) : ℝ :=
  let C_c := 2 * (1 + ‖G_K‖ * (1 + ‖L_K‖ + (3 / 2 : ℝ) * B_b) +
    (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t))
  C_c + ((1 / 2 : ℝ) * B_b * C_c + (3 / 4 : ℝ) * L_b * B_t + 1)

theorem careSAVStabilityConst_def {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (L_b B_b B_r B_t : ℝ) :
    careSAVStabilityConst L_K G_K L_b B_b B_r B_t =
      let C_c := 2 * (1 + ‖G_K‖ * (1 + ‖L_K‖ + (3 / 2 : ℝ) * B_b) +
        (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t))
      C_c + ((1 / 2 : ℝ) * B_b * C_c + (3 / 4 : ℝ) * L_b * B_t + 1) := by rfl

theorem careSAVStabilityConst_nonneg {K : ℕ} (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    {L_b B_b B_r B_t : ℝ} (hL_b : 0 ≤ L_b) (hB_b : 0 ≤ B_b) (hB_r : 0 ≤ B_r)
    (hB_t : 0 ≤ B_t) :
    0 ≤ careSAVStabilityConst L_K G_K L_b B_b B_r B_t := by
  rw [careSAVStabilityConst_def]; dsimp only
  have hG := norm_nonneg G_K; have hL := norm_nonneg L_K
  positivity

private lemma careSAVStateError_rhs_le {K : ℕ}
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ) {dt L_b B_b B_r B_t E_n E_prev K_n r_mid χ : ℝ}
    {e_c_n b β ρ_c ρ_d : EuclideanSpace ℝ (Fin K)} {e_r_n ρ_r : ℝ}
    (hdt : 0 < dt) (hdt_le_one : dt ≤ 1)
    (hL_b : 0 ≤ L_b) (hB_b : 0 ≤ B_b) (hB_r : 0 ≤ B_r) (hB_t : 0 ≤ B_t)
    (hE_n : 0 ≤ E_n) (hE_prev : 0 ≤ E_prev) (hK_n : 0 ≤ K_n)
    (hec_le : ‖e_c_n‖ ≤ E_n) (her_le : |e_r_n| ≤ E_n)
    (hK_def : K_n = ‖ρ_c‖ + ‖ρ_d‖ + |ρ_r|)
    (hb : ‖b‖ ≤ B_b) (hr_mid : |r_mid| ≤ B_r)
    (hβ_le : ‖β‖ ≤ (3 / 2 : ℝ) * L_b * (E_n + E_prev))
    (hχ_le : |χ| ≤ (B_t / 2) * ‖β‖ + |ρ_r|) :
    let C_c : ℝ := 2 * (1 + ‖G_K‖ * (1 + ‖L_K‖ + (3 / 2 : ℝ) * B_b) +
      (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t))
    2 * ‖dt • (G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n) +
        e_r_n • G_K.toEuclideanLin b +
        r_mid • G_K.toEuclideanLin β +
        G_K.toEuclideanLin ρ_d + ρ_c) +
      (dt ^ 2 / 2 * χ) • G_K.toEuclideanLin b‖ ≤ C_c * dt * (E_n + E_prev + K_n) := by
  intro C_c
  have hG_nn := norm_nonneg G_K; have hL_nn := norm_nonneg L_K
  have hGb : ‖G_K.toEuclideanLin b‖ ≤ ‖G_K‖ * B_b :=
    (G_K.l2_opNorm_mulVec b).trans (mul_le_mul_of_nonneg_left hb hG_nn)
  have ht1 : ‖G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n)‖ ≤ ‖G_K‖ * ‖L_K‖ * E_n := by
    have h1 := G_K.l2_opNorm_mulVec (L_K.toEuclideanLin e_c_n)
    have h2 := L_K.l2_opNorm_mulVec e_c_n
    calc ‖G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n)‖
        ≤ ‖G_K‖ * ‖L_K.toEuclideanLin e_c_n‖ := h1
      _ ≤ ‖G_K‖ * (‖L_K‖ * ‖e_c_n‖) := mul_le_mul_of_nonneg_left h2 hG_nn
      _ ≤ ‖G_K‖ * (‖L_K‖ * E_n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hec_le hL_nn) hG_nn
      _ = ‖G_K‖ * ‖L_K‖ * E_n := by ring
  have ht2 : ‖e_r_n • G_K.toEuclideanLin b‖ ≤ ‖G_K‖ * B_b * E_n := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul her_le hGb (norm_nonneg _) hE_n).trans_eq (by ring)
  have ht3 : ‖r_mid • G_K.toEuclideanLin β‖ ≤ ‖G_K‖ * B_r * ‖β‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hr_mid (G_K.l2_opNorm_mulVec β) (norm_nonneg _) hB_r).trans_eq (by ring)
  have ht4 : ‖G_K.toEuclideanLin ρ_d‖ ≤ ‖G_K‖ * ‖ρ_d‖ := G_K.l2_opNorm_mulVec ρ_d
  have hdt_sq : dt ^ 2 ≤ dt := by nlinarith
  have ht6 : ‖(dt ^ 2 / 2 * χ) • G_K.toEuclideanLin b‖ ≤
      dt * ((1 / 4 : ℝ) * ‖G_K‖ * B_b * B_t * ‖β‖ + (1 / 2 : ℝ) * ‖G_K‖ * B_b * |ρ_r|) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < dt ^ 2 / 2)]
    calc dt ^ 2 / 2 * |χ| * ‖G_K.toEuclideanLin b‖
        ≤ (dt / 2) * |χ| * (‖G_K‖ * B_b) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg χ)) hGb
            (norm_nonneg _) (mul_nonneg (by linarith) (abs_nonneg χ))
      _ ≤ (dt / 2) * ((B_t / 2) * ‖β‖ + |ρ_r|) * (‖G_K‖ * B_b) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hχ_le (by linarith)) (mul_nonneg hG_nn hB_b)
      _ = dt * ((1 / 4 : ℝ) * ‖G_K‖ * B_b * B_t * ‖β‖ +
            (1 / 2 : ℝ) * ‖G_K‖ * B_b * |ρ_r|) := by ring
  set inner_v := G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n) +
    e_r_n • G_K.toEuclideanLin b + r_mid • G_K.toEuclideanLin β +
    G_K.toEuclideanLin ρ_d + ρ_c
  have hinner_le : ‖inner_v‖ ≤
      (‖G_K‖ * ‖L_K‖ + ‖G_K‖ * B_b) * E_n + ‖G_K‖ * B_r * ‖β‖ +
        ‖G_K‖ * ‖ρ_d‖ + ‖ρ_c‖ := by
    have htri1 := norm_add_le
      (G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n) + e_r_n • G_K.toEuclideanLin b +
        r_mid • G_K.toEuclideanLin β + G_K.toEuclideanLin ρ_d) ρ_c
    have htri2 := norm_add_le
      (G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n) + e_r_n • G_K.toEuclideanLin b +
        r_mid • G_K.toEuclideanLin β) (G_K.toEuclideanLin ρ_d)
    have htri3 := norm_add_le
      (G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n) + e_r_n • G_K.toEuclideanLin b)
      (r_mid • G_K.toEuclideanLin β)
    have htri4 := norm_add_le
      (G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n)) (e_r_n • G_K.toEuclideanLin b)
    linarith
  have hdt_inner : ‖dt • inner_v‖ ≤
      dt * ((‖G_K‖ * ‖L_K‖ + ‖G_K‖ * B_b) * E_n + ‖G_K‖ * B_r * ‖β‖ +
        ‖G_K‖ * ‖ρ_d‖ + ‖ρ_c‖) := by
    rw [norm_smul, Real.norm_of_nonneg hdt.le]
    exact mul_le_mul_of_nonneg_left hinner_le hdt.le
  have hβ_term : (‖G_K‖ * B_r + (1 / 4 : ℝ) * ‖G_K‖ * B_b * B_t) * ‖β‖ ≤
      (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t) * (E_n + E_prev) := by
    calc (‖G_K‖ * B_r + (1 / 4 : ℝ) * ‖G_K‖ * B_b * B_t) * ‖β‖
        ≤ (‖G_K‖ * B_r + (1 / 4 : ℝ) * ‖G_K‖ * B_b * B_t) *
            ((3 / 2 : ℝ) * L_b * (E_n + E_prev)) :=
          mul_le_mul_of_nonneg_left hβ_le (by positivity)
      _ = (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t) * (E_n + E_prev) := by
          ring
  have hres_term : ‖G_K‖ * ‖ρ_d‖ + ‖ρ_c‖ + (1 / 2 : ℝ) * ‖G_K‖ * B_b * |ρ_r| ≤
      (1 + ‖G_K‖ * (1 + (1 / 2 : ℝ) * B_b)) * K_n := by
    rw [hK_def]
    have hGB_nn : 0 ≤ ‖G_K‖ * B_b := mul_nonneg hG_nn hB_b
    nlinarith [norm_nonneg ρ_c, norm_nonneg ρ_d, abs_nonneg ρ_r]
  have hcomb : (‖G_K‖ * ‖L_K‖ + ‖G_K‖ * B_b) * E_n +
      (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t) * (E_n + E_prev) +
      (1 + ‖G_K‖ * (1 + (1 / 2 : ℝ) * B_b)) * K_n ≤ (C_c / 2) * (E_n + E_prev + K_n) := by
    have hCc_half : C_c / 2 = 1 + ‖G_K‖ * (1 + ‖L_K‖ + (3 / 2 : ℝ) * B_b) +
        (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t) := by
      dsimp only [C_c]; ring
    have hβ_coeff_nn : 0 ≤ (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t) := by
      positivity
    have hGL_nn : 0 ≤ ‖G_K‖ * ‖L_K‖ := mul_nonneg hG_nn hL_nn
    have hGB_nn : 0 ≤ ‖G_K‖ * B_b := mul_nonneg hG_nn hB_b
    have hc1 : ‖G_K‖ * ‖L_K‖ + ‖G_K‖ * B_b +
        (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t) ≤ C_c / 2 := by
      rw [hCc_half]; linarith
    have hc2 : (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t) ≤ C_c / 2 := by
      rw [hCc_half]; linarith
    have hc3 : 1 + ‖G_K‖ * (1 + (1 / 2 : ℝ) * B_b) ≤ C_c / 2 := by
      rw [hCc_half]; linarith
    have htE := mul_le_mul_of_nonneg_right hc1 hE_n
    have htP := mul_le_mul_of_nonneg_right hc2 hE_prev
    have htK := mul_le_mul_of_nonneg_right hc3 hK_n
    linarith
  have hsum_dt : ‖dt • inner_v + (dt ^ 2 / 2 * χ) • G_K.toEuclideanLin b‖ ≤
      dt * ((C_c / 2) * (E_n + E_prev + K_n)) := by
    calc ‖dt • inner_v + (dt ^ 2 / 2 * χ) • G_K.toEuclideanLin b‖
        ≤ ‖dt • inner_v‖ + ‖(dt ^ 2 / 2 * χ) • G_K.toEuclideanLin b‖ := norm_add_le _ _
      _ ≤ dt * ((‖G_K‖ * ‖L_K‖ + ‖G_K‖ * B_b) * E_n +
            (‖G_K‖ * B_r + (1 / 4 : ℝ) * ‖G_K‖ * B_b * B_t) * ‖β‖ +
            (‖G_K‖ * ‖ρ_d‖ + ‖ρ_c‖ + (1 / 2 : ℝ) * ‖G_K‖ * B_b * |ρ_r|)) := by
          linarith [hdt_inner, ht6]
      _ ≤ dt * ((C_c / 2) * (E_n + E_prev + K_n)) :=
          mul_le_mul_of_nonneg_left (by linarith [hβ_term, hres_term, hcomb]) hdt.le
  linarith

private lemma careSAVStateError_step_core {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ} {dt L_b B_b B_r B_t : ℝ}
    (hdt : 0 < dt) (hdt_max : dt ≤ careSAVMaxStep L_K G_K B_b)
    (hL_b : 0 ≤ L_b) (hB_b : 0 ≤ B_b) (hB_r : 0 ≤ B_r) (hB_t : 0 ≤ B_t)
    {b_star b c_star_n c_star_next d_star c_n c_next d_half ρ_c ρ_d : EuclideanSpace ℝ (Fin K)}
    {r_star_n r_star_next r_n r_next ρ_r E_prev : ℝ}
    (hE_prev : 0 ≤ E_prev)
    (hRef : IsPerturbedCARESAVStep L_K G_K dt b_star c_star_n r_star_n c_star_next d_star
      r_star_next ρ_c ρ_d ρ_r)
    (hNum : IsCARESAVStep L_K G_K dt b c_n r_n c_next d_half r_next)
    (hβ_bound : ‖b_star - b‖ ≤ (L_b / 2) * (3 * ‖c_star_n - c_n‖ + E_prev))
    (hb : ‖b‖ ≤ B_b)
    (hr_star : |(1 / 2 : ℝ) * (r_star_next + r_star_n)| ≤ B_r)
    (hDt : ‖dt⁻¹ • (c_star_next - c_star_n)‖ ≤ B_t) :
    let C_K := careSAVStabilityConst L_K G_K L_b B_b B_r B_t
    careSAVStateError c_star_next c_next r_star_next r_next ≤
      (1 + C_K * dt) * careSAVStateError c_star_n c_n r_star_n r_n +
        C_K * dt * E_prev + C_K * dt * careSAVResidualNorm ρ_c ρ_d ρ_r := by
  intro C_K
  obtain ⟨hdt_le_one, hsmall⟩ := careSAVPerturbMatrix_small_of_le_maxStep L_K G_K hdt.le hdt_max
  set e_c_n := c_star_n - c_n; set e_c_next := c_star_next - c_next
  set e_r_n := r_star_n - r_n; set e_r_next := r_star_next - r_next
  set β := b_star - b
  set χ := (1 / 2 : ℝ) * ⟪β, dt⁻¹ • (c_star_next - c_star_n)⟫_ℝ + ρ_r
  set E_n := careSAVStateError c_star_n c_n r_star_n r_n
  set K_n := careSAVResidualNorm ρ_c ρ_d ρ_r
  have hE_n : 0 ≤ E_n := careSAVStateError_nonneg _ _ _ _
  have hK_n : 0 ≤ K_n := careSAVResidualNorm_nonneg _ _ _
  obtain ⟨hde_r, hKeq⟩ := careSAVPerturbMatrix_mul_error_increment_eq hdt.ne' hRef hNum
  obtain ⟨hunit, hKinv_le⟩ :=
    isUnit_and_l2_opNorm_inv_careSAVPerturbMatrix_le L_K G_K hdt.le hb hsmall
  have hβ_le : ‖β‖ ≤ (3 / 2 : ℝ) * L_b * (E_n + E_prev) := by
    have : 3 * ‖e_c_n‖ + E_prev ≤ 3 * (E_n + E_prev) := by
      dsimp only [E_n, careSAVStateError, e_c_n]
      linarith [abs_nonneg (r_star_n - r_n)]
    calc ‖β‖ ≤ (L_b / 2) * (3 * ‖e_c_n‖ + E_prev) := hβ_bound
      _ ≤ (L_b / 2) * (3 * (E_n + E_prev)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = (3 / 2 : ℝ) * L_b * (E_n + E_prev) := by ring
  have hχ_le : |χ| ≤ (B_t / 2) * ‖β‖ + |ρ_r| := by
    have h1 : |(1 / 2 : ℝ) * ⟪β, dt⁻¹ • (c_star_next - c_star_n)⟫_ℝ| ≤ (B_t / 2) * ‖β‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |⟪β, dt⁻¹ • (c_star_next - c_star_n)⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖β‖ * ‖dt⁻¹ • (c_star_next - c_star_n)‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (‖β‖ * B_t) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hDt (norm_nonneg β)) (by norm_num)
        _ = (B_t / 2) * ‖β‖ := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 le_rfl)
  set C_c : ℝ := 2 * (1 + ‖G_K‖ * (1 + ‖L_K‖ + (3 / 2 : ℝ) * B_b) +
    (3 / 2 : ℝ) * L_b * ‖G_K‖ * (B_r + (1 / 4 : ℝ) * B_b * B_t))
  set rhs := dt • (G_K.toEuclideanLin (L_K.toEuclideanLin e_c_n) +
      e_r_n • G_K.toEuclideanLin b +
      ((1 / 2 : ℝ) * (r_star_next + r_star_n)) • G_K.toEuclideanLin β +
      G_K.toEuclideanLin ρ_d + ρ_c) +
    (dt ^ 2 / 2 * χ) • G_K.toEuclideanLin b
  have hdec_eq : e_c_next - e_c_n =
      (careSAVPerturbMatrix L_K G_K dt b)⁻¹.toEuclideanLin rhs := by
    have hinv_mul : (careSAVPerturbMatrix L_K G_K dt b)⁻¹ *
        careSAVPerturbMatrix L_K G_K dt b = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
    rw [← hKeq, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hinv_mul,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hdec_norm_le : ‖e_c_next - e_c_n‖ ≤ 2 * ‖rhs‖ := by
    rw [hdec_eq]
    exact ((careSAVPerturbMatrix L_K G_K dt b)⁻¹.l2_opNorm_mulVec rhs).trans
      (mul_le_mul_of_nonneg_right hKinv_le (norm_nonneg rhs))
  have hrhs_le : 2 * ‖rhs‖ ≤ C_c * dt * (E_n + E_prev + K_n) :=
    careSAVStateError_rhs_le L_K G_K hdt hdt_le_one hL_b hB_b hB_r hB_t hE_n hE_prev hK_n
      (by dsimp only [E_n, careSAVStateError, e_c_n]; linarith [abs_nonneg e_r_n])
      (by dsimp only [E_n, careSAVStateError, e_r_n]; linarith [norm_nonneg e_c_n])
      (careSAVResidualNorm_def ρ_c ρ_d ρ_r) hb hr_star hβ_le hχ_le
  have hdec_final : ‖e_c_next - e_c_n‖ ≤ C_c * dt * (E_n + E_prev + K_n) :=
    hdec_norm_le.trans hrhs_le
  have hder_final : |e_r_next - e_r_n| ≤
      ((1 / 2 : ℝ) * B_b * C_c + (3 / 4 : ℝ) * L_b * B_t + 1) * dt * (E_n + E_prev + K_n) := by
    rw [hde_r]
    have hp1 : |(1 / 2 : ℝ) * ⟪b, e_c_next - e_c_n⟫_ℝ| ≤
        (1 / 2 : ℝ) * B_b * C_c * dt * (E_n + E_prev + K_n) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |⟪b, e_c_next - e_c_n⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖b‖ * ‖e_c_next - e_c_n‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (B_b * (C_c * dt * (E_n + E_prev + K_n))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hb hdec_final (norm_nonneg _) hB_b) (by norm_num)
        _ = (1 / 2 : ℝ) * B_b * C_c * dt * (E_n + E_prev + K_n) := by ring
    have hp2 : |dt * χ| ≤ dt * ((3 / 4 : ℝ) * L_b * B_t * (E_n + E_prev) + K_n) := by
      rw [abs_mul, abs_of_pos hdt]
      refine mul_le_mul_of_nonneg_left ?_ hdt.le
      have hrr : |ρ_r| ≤ K_n := by
        dsimp only [K_n, careSAVResidualNorm]; linarith [norm_nonneg ρ_c, norm_nonneg ρ_d]
      calc |χ| ≤ (B_t / 2) * ‖β‖ + |ρ_r| := hχ_le
        _ ≤ (B_t / 2) * ((3 / 2 : ℝ) * L_b * (E_n + E_prev)) + K_n :=
            add_le_add (mul_le_mul_of_nonneg_left hβ_le (by linarith)) hrr
        _ = (3 / 4 : ℝ) * L_b * B_t * (E_n + E_prev) + K_n := by ring
    have htri := abs_add_le ((1 / 2 : ℝ) * ⟪b, e_c_next - e_c_n⟫_ℝ) (dt * χ)
    have haux : dt * ((3 / 4 : ℝ) * L_b * B_t * (E_n + E_prev) + K_n) ≤
        ((3 / 4 : ℝ) * L_b * B_t + 1) * dt * (E_n + E_prev + K_n) := by
      have hdiff : ((3 / 4 : ℝ) * L_b * B_t + 1) * dt * (E_n + E_prev + K_n) -
          dt * ((3 / 4 : ℝ) * L_b * B_t * (E_n + E_prev) + K_n) =
          dt * ((E_n + E_prev) + (3 / 4 : ℝ) * L_b * B_t * K_n) := by ring
      have hnn : 0 ≤ dt * ((E_n + E_prev) + (3 / 4 : ℝ) * L_b * B_t * K_n) := by positivity
      linarith
    linarith
  have hec_next : ‖e_c_next‖ ≤ ‖e_c_n‖ + ‖e_c_next - e_c_n‖ := by
    simpa only [add_sub_cancel] using norm_add_le e_c_n (e_c_next - e_c_n)
  have her_next : |e_r_next| ≤ |e_r_n| + |e_r_next - e_r_n| := by
    simpa only [add_sub_cancel] using abs_add_le e_r_n (e_r_next - e_r_n)
  have hCK_eq : C_K = C_c + ((1 / 2 : ℝ) * B_b * C_c + (3 / 4 : ℝ) * L_b * B_t + 1) := by
    dsimp only [C_K]; rw [careSAVStabilityConst_def]
  have hsum : C_c * dt * (E_n + E_prev + K_n) +
      ((1 / 2 : ℝ) * B_b * C_c + (3 / 4 : ℝ) * L_b * B_t + 1) * dt * (E_n + E_prev + K_n) =
      C_K * dt * E_n + C_K * dt * E_prev + C_K * dt * K_n := by
    rw [hCK_eq]; ring
  dsimp only [careSAVStateError, E_n] at hec_next her_next hdec_final hder_final hsum ⊢
  linarith

/-- Quantitative fixed-space perturbation stability recurrence for two-step explicit
extrapolation `cnExtrapolate` under `0 < dt` and `dt ≤ careSAVMaxStep L_K G_K B_b`. -/
theorem careSAVStateError_succ_le {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    {b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {S : Set (EuclideanSpace ℝ (Fin K))} {dt L_b B_b B_r B_t : ℝ}
    (hdt : 0 < dt) (hdt_max : dt ≤ careSAVMaxStep L_K G_K B_b)
    (hL_b : 0 ≤ L_b) (hB_b : 0 ≤ B_b) (hB_r : 0 ≤ B_r) (hB_t : 0 ≤ B_t)
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S, ‖b_K x - b_K y‖ ≤ L_b * ‖x - y‖)
    {c_star_prev c_star_n c_star_next d_star : EuclideanSpace ℝ (Fin K)}
    {c_prev c_n c_next d_half ρ_c ρ_d : EuclideanSpace ℝ (Fin K)}
    {r_star_prev r_star_n r_star_next r_prev r_n r_next ρ_r : ℝ}
    (hc_star_S : cnExtrapolate c_star_prev c_star_n ∈ S)
    (hc_num_S : cnExtrapolate c_prev c_n ∈ S)
    (hRef : IsPerturbedCARESAVStep L_K G_K dt (b_K (cnExtrapolate c_star_prev c_star_n))
      c_star_n r_star_n c_star_next d_star r_star_next ρ_c ρ_d ρ_r)
    (hNum : IsCARESAVStep L_K G_K dt (b_K (cnExtrapolate c_prev c_n))
      c_n r_n c_next d_half r_next)
    (hb : ‖b_K (cnExtrapolate c_prev c_n)‖ ≤ B_b)
    (hr_star : |(1 / 2 : ℝ) * (r_star_next + r_star_n)| ≤ B_r)
    (hDt : ‖dt⁻¹ • (c_star_next - c_star_n)‖ ≤ B_t) :
    let C_K := careSAVStabilityConst L_K G_K L_b B_b B_r B_t
    careSAVStateError c_star_next c_next r_star_next r_next ≤
      (1 + C_K * dt) * careSAVStateError c_star_n c_n r_star_n r_n +
        C_K * dt * careSAVStateError c_star_prev c_prev r_star_prev r_prev +
        C_K * dt * careSAVResidualNorm ρ_c ρ_d ρ_r := by
  have hβ : ‖b_K (cnExtrapolate c_star_prev c_star_n) - b_K (cnExtrapolate c_prev c_n)‖ ≤
      (L_b / 2) *
        (3 * ‖c_star_n - c_n‖ + careSAVStateError c_star_prev c_prev r_star_prev r_prev) := by
    have hext : cnExtrapolate c_star_prev c_star_n - cnExtrapolate c_prev c_n =
        (3 / 2 : ℝ) • (c_star_n - c_n) - (1 / 2 : ℝ) • (c_star_prev - c_prev) := by
      rw [cnExtrapolate_def, cnExtrapolate_def, smul_sub, smul_sub]; abel
    have hnorm : ‖cnExtrapolate c_star_prev c_star_n - cnExtrapolate c_prev c_n‖ ≤
        (1 / 2 : ℝ) *
          (3 * ‖c_star_n - c_n‖ + careSAVStateError c_star_prev c_prev r_star_prev r_prev) := by
      rw [hext, careSAVStateError_def]
      have htri := norm_sub_le ((3 / 2 : ℝ) • (c_star_n - c_n))
        ((1 / 2 : ℝ) • (c_star_prev - c_prev))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
      linarith [abs_nonneg (r_star_prev - r_prev)]
    calc ‖b_K (cnExtrapolate c_star_prev c_star_n) - b_K (cnExtrapolate c_prev c_n)‖
        ≤ L_b * ‖cnExtrapolate c_star_prev c_star_n - cnExtrapolate c_prev c_n‖ :=
          hb_lip _ hc_star_S _ hc_num_S
      _ ≤ L_b * ((1 / 2 : ℝ) *
            (3 * ‖c_star_n - c_n‖ + careSAVStateError c_star_prev c_prev r_star_prev r_prev)) :=
          mul_le_mul_of_nonneg_left hnorm hL_b
      _ = _ := by ring
  exact careSAVStateError_step_core hdt hdt_max hL_b hB_b hB_r hB_t
    (careSAVStateError_nonneg _ _ _ _) hRef hNum hβ hb hr_star hDt

/-- Fixed-space perturbation stability: there exist `dt₀ > 0` and `C_K ≥ 0` independent of `n`,
`dt`, and the sequences `(c_*, r_*, c, r)` such that for all `0 < dt ≤ dt₀` and `1 ≤ n`, the
two-step error recurrence `E_{n+1} ≤ (1 + C_K dt) E_n + C_K dt E_{n-1} + C_K dt 𝒦_n` holds. -/
theorem exists_careSAV_perturbation_stability {K : ℕ}
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (S : Set (EuclideanSpace ℝ (Fin K))) {L_b B_b B_r B_t : ℝ}
    (hL_b : 0 ≤ L_b) (hB_b : 0 ≤ B_b) (hB_r : 0 ≤ B_r) (hB_t : 0 ≤ B_t)
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S, ‖b_K x - b_K y‖ ≤ L_b * ‖x - y‖) :
    ∃ dt₀ > 0, ∃ C_K ≥ 0, ∀ {dt : ℝ}, 0 < dt → dt ≤ dt₀ →
      ∀ {c_star d_star c d_half ρ_c ρ_d : ℕ → EuclideanSpace ℝ (Fin K)}
        {r_star r ρ_r : ℕ → ℝ} {n : ℕ},
        1 ≤ n →
        careSAVExtrapolate n (c_star (n - 1)) (c_star n) ∈ S →
        careSAVExtrapolate n (c (n - 1)) (c n) ∈ S →
        IsPerturbedCARESAVStep L_K G_K dt
          (b_K (careSAVExtrapolate n (c_star (n - 1)) (c_star n)))
          (c_star n) (r_star n) (c_star (n + 1)) (d_star n) (r_star (n + 1))
          (ρ_c n) (ρ_d n) (ρ_r n) →
        IsCARESAVStep L_K G_K dt (b_K (careSAVExtrapolate n (c (n - 1)) (c n)))
          (c n) (r n) (c (n + 1)) (d_half n) (r (n + 1)) →
        ‖b_K (careSAVExtrapolate n (c (n - 1)) (c n))‖ ≤ B_b →
        |(1 / 2 : ℝ) * (r_star (n + 1) + r_star n)| ≤ B_r →
        ‖discreteTimeDiff dt c_star n‖ ≤ B_t →
        careSAVStateError (c_star (n + 1)) (c (n + 1)) (r_star (n + 1)) (r (n + 1)) ≤
          (1 + C_K * dt) * careSAVStateError (c_star n) (c n) (r_star n) (r n) +
            C_K * dt * careSAVStateError (c_star (n - 1)) (c (n - 1))
              (r_star (n - 1)) (r (n - 1)) +
            C_K * dt * careSAVResidualNorm (ρ_c n) (ρ_d n) (ρ_r n) := by
  refine ⟨careSAVMaxStep L_K G_K B_b, careSAVMaxStep_pos L_K G_K B_b,
    careSAVStabilityConst L_K G_K L_b B_b B_r B_t,
    careSAVStabilityConst_nonneg L_K G_K hL_b hB_b hB_r hB_t, ?_⟩
  intro dt hdt hdt_max c_star d_star c d_half ρ_c ρ_d r_star r ρ_r n hn
    hc_star_S hc_num_S hRef hNum hb hr_star hDt
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  rw [careSAVExtrapolate_of_ne_zero hn0, ← cnExtrapolate_def] at hc_star_S hc_num_S hRef hNum hb
  rw [discreteTimeDiff_def] at hDt
  exact careSAVStateError_succ_le hdt hdt_max hL_b hB_b hB_r hB_t hb_lip
    hc_star_S hc_num_S hRef hNum hb hr_star hDt

/-- Startup-step (`n = 0`, where `careSAVExtrapolate 0 _ c₀ = c₀`, corresponding to `E_{-1} = E_0`)
perturbation stability bound `E_1 ≤ (1 + 2 * C_K * dt) * E_0 + C_K * dt * K_0`. -/
theorem careSAVStateError_startup_le {K : ℕ}
    {L_K G_K : Matrix (Fin K) (Fin K) ℝ}
    {b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {S : Set (EuclideanSpace ℝ (Fin K))} {dt L_b B_b B_r B_t : ℝ}
    (hdt : 0 < dt) (hdt_max : dt ≤ careSAVMaxStep L_K G_K B_b)
    (hL_b : 0 ≤ L_b) (hB_b : 0 ≤ B_b) (hB_r : 0 ≤ B_r) (hB_t : 0 ≤ B_t)
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S, ‖b_K x - b_K y‖ ≤ L_b * ‖x - y‖)
    {c_star_0 c_star_1 d_star c_0 c_1 d_half ρ_c ρ_d : EuclideanSpace ℝ (Fin K)}
    {r_star_0 r_star_1 r_0 r_1 ρ_r : ℝ}
    (hc_star_S : c_star_0 ∈ S) (hc_num_S : c_0 ∈ S)
    (hRef : IsPerturbedCARESAVStep L_K G_K dt (b_K c_star_0) c_star_0 r_star_0 c_star_1 d_star
      r_star_1 ρ_c ρ_d ρ_r)
    (hNum : IsCARESAVStep L_K G_K dt (b_K c_0) c_0 r_0 c_1 d_half r_1)
    (hb : ‖b_K c_0‖ ≤ B_b)
    (hr_star : |(1 / 2 : ℝ) * (r_star_1 + r_star_0)| ≤ B_r)
    (hDt : ‖dt⁻¹ • (c_star_1 - c_star_0)‖ ≤ B_t) :
    let C_K := careSAVStabilityConst L_K G_K L_b B_b B_r B_t
    careSAVStateError c_star_1 c_1 r_star_1 r_1 ≤
      (1 + 2 * C_K * dt) * careSAVStateError c_star_0 c_0 r_star_0 r_0 +
        C_K * dt * careSAVResidualNorm ρ_c ρ_d ρ_r := by
  intro C_K
  set E_0 := careSAVStateError c_star_0 c_0 r_star_0 r_0
  have hβ : ‖b_K c_star_0 - b_K c_0‖ ≤ (L_b / 2) * (3 * ‖c_star_0 - c_0‖ + E_0) := by
    have h2 : ‖c_star_0 - c_0‖ ≤ (1 / 2 : ℝ) * (3 * ‖c_star_0 - c_0‖ + E_0) := by
      dsimp only [E_0, careSAVStateError]
      linarith [norm_nonneg (c_star_0 - c_0), abs_nonneg (r_star_0 - r_0)]
    calc ‖b_K c_star_0 - b_K c_0‖ ≤ L_b * ‖c_star_0 - c_0‖ := hb_lip _ hc_star_S _ hc_num_S
      _ ≤ L_b * ((1 / 2 : ℝ) * (3 * ‖c_star_0 - c_0‖ + E_0)) :=
          mul_le_mul_of_nonneg_left h2 hL_b
      _ = _ := by ring
  have hcore := careSAVStateError_step_core hdt hdt_max hL_b hB_b hB_r hB_t
    (careSAVStateError_nonneg _ _ _ _) hRef hNum hβ hb hr_star hDt
  linarith

end PerturbationStability

end Papers.arxiv_2608_25300
