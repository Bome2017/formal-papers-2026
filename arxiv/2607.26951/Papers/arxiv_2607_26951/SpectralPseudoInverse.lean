module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengchang Chen, "A Spectral-Domain
   Pseudo-Inverse Construction Method for Unitary Diagonalizable Linear Inverse Problems",
   arXiv:2607.26951, https://arxiv.org/abs/2607.26951. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2607_26951.UnitaryDiagonalization

/-!
# Construction and Properties of the Spectral-Domain Pseudo-Inverse

This module formalizes Section 4 of Shengchang Chen, *"A Spectral-Domain Pseudo-Inverse
Construction Method for Unitary Diagonalizable Linear Inverse Problems"* (`arXiv:2607.26951v1`), in
standard Lean axioms.

For square complex matrices $G = T^{\mathrm{H}} \Lambda T$ diagonalized by a unitary matrix $T$
with spectral values $\lambda_k \in \mathbb{C}$, we establish the exact spectral representation
$G^+ = T^{\mathrm{H}} \Lambda^+ T$ of the Moore--Penrose generalized inverse `Matrix.pinv` together
with unit-norm vector amplification $|\lambda_k|^{-1}$ along nonzero small spectral components. For
any regularization parameter $\alpha > 0$, we define the scalar spectral filter
$q_\alpha(z) = \overline{z} / (|z|^2 + \alpha)$, the diagonal filter matrix
$Q_\alpha = \mathrm{diag}(q_\alpha(\lambda_k))$, and the spectral-domain pseudo-inverse operator
$G_\alpha^\# = T^{\mathrm{H}} Q_\alpha T$, proving its $\ell^2$-operator norm formula, its sharp
bounded-stability bound $\|G_\alpha^\#\|_2 \le 1 / (2\sqrt{\alpha})$ with equality characterization
$|\lambda_k| = \sqrt{\alpha}$, its exact spectral-norm error formula against $G^+$, its
consistency $G_\alpha^\# \to G^+$ as $\alpha \to 0^+$ across matrices, operators, and Euclidean
vectors, and the componentwise transform-domain solution formula
$(T G_\alpha^\# d)_k = (\overline{\lambda_k} / (|\lambda_k|^2 + \alpha)) (T d)_k$.

## Main declarations

- `Papers.arxiv_2607_26951.div_sq_add_le_one_div_two_mul_sqrt`,
  `Papers.arxiv_2607_26951.div_sq_add_eq_one_div_two_mul_sqrt_iff`: sharp upper bound
  $x / (x^2 + \alpha) \le 1 / (2\sqrt{\alpha})$ for $\alpha > 0$, $x \ge 0$ and attainment iff
  $x = \sqrt{\alpha}$.
- `Papers.arxiv_2607_26951.spectralPinv`, `Papers.arxiv_2607_26951.spectralDiagPinv`,
  `Papers.arxiv_2607_26951.pinv_diagonal`: scalar spectral reciprocal $\lambda_k^+$ ($1/\lambda_k$
  for $\lambda_k \neq 0$, $0$ for $\lambda_k = 0$) and diagonal matrix
  $\Lambda^+ = \mathrm{diag}(\lambda_k^+)$.
- `Papers.arxiv_2607_26951.IsDiagByUnitary.isMoorePenroseInverse_spectral`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.pinv_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isDiagByUnitary_pinv`: verification of the four Penrose
  equations for $T^{\mathrm{H}} \Lambda^+ T$ and identification $G^+ = T^{\mathrm{H}} \Lambda^+ T$.
- `Papers.arxiv_2607_26951.IsDiagByUnitary.pinv_toEuclideanLin_unitaryColsBasis`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_unit_norm_pinv_apply_eq_inv_norm`: unit-norm
  eigenvector amplification $\|G^+ \delta\|_2 = |\lambda_k|^{-1}$ for $\lambda_k \neq 0$.
- `Papers.arxiv_2607_26951.spectralFilter`, `Papers.arxiv_2607_26951.norm_spectralFilter_le`,
  `Papers.arxiv_2607_26951.norm_spectralFilter_eq_iff`,
  `Papers.arxiv_2607_26951.spectralFilterDiag`, `Papers.arxiv_2607_26951.spectralPseudoInv`,
  `Papers.arxiv_2607_26951.isDiagByUnitary_spectralPseudoInv`: spectral filter
  $q_\alpha(\lambda_k)$, diagonal filter matrix $Q_\alpha$, and spectral-domain pseudo-inverse
  $G_\alpha^\# = T^{\mathrm{H}} Q_\alpha T$.
- `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_eq_norm_spectralFilterDiag`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_eq_sup'`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_le`,
  `Papers.arxiv_2607_26951.opNorm_toEuclideanCLM_spectralPseudoInv_le`,
  `Papers.arxiv_2607_26951.norm_toEuclideanLin_spectralPseudoInv_le`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_eq_iff`: unitary $\ell^2$-operator norm
  invariance, sharp bounded stability $\|G_\alpha^\#\|_2 \le 1 / (2\sqrt{\alpha})$, Euclidean
  vector stability, and maximum-attainment characterization.
- `Papers.arxiv_2607_26951.tendsto_spectralFilter_of_ne_zero`,
  `Papers.arxiv_2607_26951.tendsto_spectralFilter`,
  `Papers.arxiv_2607_26951.tendsto_spectralFilterDiag`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.l2_opNorm_spectralPseudoInv_sub_pinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tendsto_spectralPseudoInv_pinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tendsto_l2_opNorm_spectralPseudoInv_sub_pinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tendsto_spectralPseudoInv_toEuclideanCLM_pinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tendsto_spectralPseudoInv_toEuclideanLin_pinv`: scalar,
  diagonal, exact operator-norm error, matrix, and Euclidean-vector consistency as $\alpha \to 0^+$.
- `Papers.arxiv_2607_26951.mulVec_spectralPseudoInv_transform`,
  `Papers.arxiv_2607_26951.mulVec_spectralPseudoInv_transform_apply`,
  `Papers.arxiv_2607_26951.conjTranspose_mulVec_transform_spectralPseudoInv`: transform-domain
  componentwise filtering and inverse-transform reconstruction for $m_\alpha = G_\alpha^\# d$.

## Source correspondence

- Section 4.1 (`arXiv:2607.26951v1`, lines 165–178): `Papers.arxiv_2607_26951.spectralPinv`,
  `Papers.arxiv_2607_26951.spectralDiagPinv`,
  `Papers.arxiv_2607_26951.isMoorePenroseInverse_diagonal_spectralDiagPinv`,
  `Papers.arxiv_2607_26951.pinv_diagonal`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isMoorePenroseInverse_spectral`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.pinv_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isDiagByUnitary_pinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.pinv_toEuclideanLin_unitaryColsBasis`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.exists_unit_norm_pinv_apply_eq_inv_norm`.
- Section 4.2, Theorem 2 (`arXiv:2607.26951v1`, lines 179–214):
  `Papers.arxiv_2607_26951.div_sq_add_le_one_div_two_mul_sqrt`,
  `Papers.arxiv_2607_26951.div_sq_add_eq_one_div_two_mul_sqrt_iff`,
  `Papers.arxiv_2607_26951.spectralFilter`, `Papers.arxiv_2607_26951.spectralFilter_of_pos`,
  `Papers.arxiv_2607_26951.spectralFilter_of_nonpos`,
  `Papers.arxiv_2607_26951.norm_spectralFilter_of_pos`,
  `Papers.arxiv_2607_26951.norm_spectralFilter_le`,
  `Papers.arxiv_2607_26951.norm_spectralFilter_eq_iff`,
  `Papers.arxiv_2607_26951.tendsto_spectralFilter_of_ne_zero`,
  `Papers.arxiv_2607_26951.tendsto_spectralFilter`,
  `Papers.arxiv_2607_26951.spectralFilterDiag`,
  `Papers.arxiv_2607_26951.tendsto_spectralFilterDiag`,
  `Papers.arxiv_2607_26951.spectralPseudoInv`,
  `Papers.arxiv_2607_26951.isDiagByUnitary_spectralPseudoInv`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_eq_norm_spectralFilterDiag`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_eq_sup'`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_le`,
  `Papers.arxiv_2607_26951.opNorm_toEuclideanCLM_spectralPseudoInv_le`,
  `Papers.arxiv_2607_26951.norm_toEuclideanLin_spectralPseudoInv_le`,
  `Papers.arxiv_2607_26951.l2_opNorm_spectralPseudoInv_eq_iff`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.l2_opNorm_spectralPseudoInv_sub_pinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tendsto_spectralPseudoInv_pinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tendsto_l2_opNorm_spectralPseudoInv_sub_pinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tendsto_spectralPseudoInv_toEuclideanCLM_pinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tendsto_spectralPseudoInv_toEuclideanLin_pinv`.
- Section 4.2 (`arXiv:2607.26951v1`, lines 215–222):
  `Papers.arxiv_2607_26951.mulVec_spectralPseudoInv_transform`,
  `Papers.arxiv_2607_26951.mulVec_spectralPseudoInv_transform_apply`,
  `Papers.arxiv_2607_26951.conjTranspose_mulVec_transform_spectralPseudoInv`.
-/

public section

open scoped ComplexOrder

namespace Papers.arxiv_2607_26951

open Matrix

private lemma sq_sub_sqrt_eq {α x : ℝ} (hα : 0 ≤ α) :
    (x - Real.sqrt α) ^ 2 = x ^ 2 + α - x * (2 * Real.sqrt α) := by
  calc (x - Real.sqrt α) ^ 2
      = x ^ 2 - 2 * x * Real.sqrt α + Real.sqrt α ^ 2 := by ring
    _ = x ^ 2 + α - x * (2 * Real.sqrt α) := by rw [Real.sq_sqrt hα]; ring

/-- For $\alpha > 0$ and $x \ge 0$, the regularized reciprocal profile $x / (x^2 + \alpha)$ is at
most $1 / (2 \sqrt{\alpha})$. -/
theorem div_sq_add_le_one_div_two_mul_sqrt {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    x / (x ^ 2 + α) ≤ 1 / (2 * Real.sqrt α) := by
  have hden : 0 < x ^ 2 + α := add_pos_of_nonneg_of_pos (pow_nonneg hx 2) hα
  have hsqrt : 0 < 2 * Real.sqrt α := mul_pos two_pos (Real.sqrt_pos.mpr hα)
  rw [div_le_div_iff₀ hden hsqrt, one_mul]
  linarith [sq_nonneg (x - Real.sqrt α), sq_sub_sqrt_eq (x := x) hα.le]

/-- For $\alpha > 0$ and $x \ge 0$, the regularized reciprocal profile $x / (x^2 + \alpha)$ attains
its upper bound $1 / (2 \sqrt{\alpha})$ if and only if $x = \sqrt{\alpha}$. -/
theorem div_sq_add_eq_one_div_two_mul_sqrt_iff {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    x / (x ^ 2 + α) = 1 / (2 * Real.sqrt α) ↔ x = Real.sqrt α := by
  have hden : 0 < x ^ 2 + α := add_pos_of_nonneg_of_pos (pow_nonneg hx 2) hα
  have hsqrt : 0 < 2 * Real.sqrt α := mul_pos two_pos (Real.sqrt_pos.mpr hα)
  rw [div_eq_div_iff hden.ne' hsqrt.ne', one_mul]
  have hexp := sq_sub_sqrt_eq (x := x) hα.le
  constructor
  · intro hEq
    have hzero : (x - Real.sqrt α) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · rintro rfl
    linarith [Real.sq_sqrt hα.le]

/-! ### Scalar Spectral Pseudoinverse and Spectral Filter -/

/-- The scalar spectral Moore--Penrose reciprocal of $z \in \mathbb{C}$, equal to $0$ when $z = 0$
and $1 / z$ when $z \neq 0$. -/
noncomputable def spectralPinv (z : ℂ) : ℂ := if z = 0 then 0 else 1 / z

lemma spectralPinv_def (z : ℂ) : spectralPinv z = if z = 0 then 0 else 1 / z := by rfl

/-- At $z = 0$, the scalar spectral Moore--Penrose reciprocal vanishes. -/
@[simp, grind =]
theorem spectralPinv_zero : spectralPinv 0 = 0 := by simp [spectralPinv]

/-- For a nonzero complex number $z$, `spectralPinv z` equals $1 / z$. -/
theorem spectralPinv_of_ne_zero {z : ℂ} (hz : z ≠ 0) : spectralPinv z = 1 / z := by
  simp [spectralPinv, hz]

/-- For a nonzero complex number $z$, `spectralPinv z` agrees with the algebraic inverse $z^{-1}$.
-/
theorem spectralPinv_eq_inv {z : ℂ} (hz : z ≠ 0) : spectralPinv z = z⁻¹ := by
  rw [spectralPinv_of_ne_zero hz, one_div]

/-- First scalar Penrose identity $z \cdot z^+ \cdot z = z$. -/
theorem mul_spectralPinv_mul (z : ℂ) : z * spectralPinv z * z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [spectralPinv_of_ne_zero hz, mul_one_div_cancel hz, one_mul]

/-- Second scalar Penrose identity $z^+ \cdot z \cdot z^+ = z^+$. -/
theorem spectralPinv_mul_mul (z : ℂ) :
    spectralPinv z * z * spectralPinv z = spectralPinv z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [spectralPinv_of_ne_zero hz, one_div_mul_cancel hz, one_mul]

/-- The product $z \cdot z^+$ is self-conjugate (equal to $1$ for $z \neq 0$ and $0$ for
$z = 0$). -/
theorem star_mul_spectralPinv (z : ℂ) : star (z * spectralPinv z) = z * spectralPinv z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [spectralPinv_of_ne_zero hz, mul_one_div_cancel hz, star_one]

/-- The product $z^+ \cdot z$ is self-conjugate. -/
theorem star_spectralPinv_mul (z : ℂ) : star (spectralPinv z * z) = spectralPinv z * z := by
  rw [mul_comm (spectralPinv z) z, star_mul_spectralPinv]

/-- For a nonzero complex number $z$, the modulus of `spectralPinv z` equals $|z|^{-1}$. -/
theorem norm_spectralPinv {z : ℂ} (hz : z ≠ 0) : ‖spectralPinv z‖ = ‖z‖⁻¹ := by
  rw [spectralPinv_eq_inv hz, norm_inv]

/-- The regularized spectral filter factor $q_\alpha(z) = \overline{z} / (|z|^2 + \alpha)$ for
$\alpha > 0$ and $z \in \mathbb{C}$ (and $0$ outside the positive regularization domain
$\alpha > 0$). -/
noncomputable def spectralFilter (α : ℝ) (z : ℂ) : ℂ :=
  if 0 < α then star z / ((‖z‖ ^ 2 + α : ℝ) : ℂ) else 0

lemma spectralFilter_def (α : ℝ) (z : ℂ) :
    spectralFilter α z = if 0 < α then star z / ((‖z‖ ^ 2 + α : ℝ) : ℂ) else 0 := by rfl

/-- For $\alpha > 0$, `spectralFilter α z` equals $\overline{z} / (|z|^2 + \alpha)$. -/
theorem spectralFilter_of_pos {α : ℝ} (hα : 0 < α) (z : ℂ) :
    spectralFilter α z = star z / ((‖z‖ ^ 2 + α : ℝ) : ℂ) := by
  simp [spectralFilter, hα]

/-- For $\alpha \le 0$, `spectralFilter α z` vanishes. -/
theorem spectralFilter_of_nonpos {α : ℝ} (hα : α ≤ 0) (z : ℂ) :
    spectralFilter α z = 0 := by
  simp [spectralFilter, not_lt.mpr hα]

@[simp, grind =]
theorem spectralFilter_zero (α : ℝ) : spectralFilter α 0 = 0 := by simp [spectralFilter]

/-- For $\alpha > 0$, the modulus of the spectral filter $q_\alpha(z)$ is
$|z| / (|z|^2 + \alpha)$. -/
theorem norm_spectralFilter_of_pos {α : ℝ} (hα : 0 < α) (z : ℂ) :
    ‖spectralFilter α z‖ = ‖z‖ / (‖z‖ ^ 2 + α) := by
  have hden : 0 < ‖z‖ ^ 2 + α := add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) hα
  rw [spectralFilter_of_pos hα z, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hden]

/-- For $\alpha > 0$, every spectral filter factor satisfies
$|q_\alpha(z)| \le 1 / (2\sqrt{\alpha})$. -/
theorem norm_spectralFilter_le {α : ℝ} (hα : 0 < α) (z : ℂ) :
    ‖spectralFilter α z‖ ≤ 1 / (2 * Real.sqrt α) := by
  rw [norm_spectralFilter_of_pos hα z]
  exact div_sq_add_le_one_div_two_mul_sqrt hα (norm_nonneg z)

/-- For $\alpha > 0$, the spectral filter factor attains $|q_\alpha(z)| = 1 / (2\sqrt{\alpha})$ if
and only if $|z| = \sqrt{\alpha}$. -/
theorem norm_spectralFilter_eq_iff {α : ℝ} (hα : 0 < α) (z : ℂ) :
    ‖spectralFilter α z‖ = 1 / (2 * Real.sqrt α) ↔ ‖z‖ = Real.sqrt α := by
  rw [norm_spectralFilter_of_pos hα z]
  exact div_sq_add_eq_one_div_two_mul_sqrt_iff hα (norm_nonneg z)

/-- For $\alpha > 0$ and $z \neq 0$, the discrepancy between the regularized filter $q_\alpha(z)$
and $1 / z$ equals $-\alpha / (z (|z|^2 + \alpha))$. -/
theorem spectralFilter_sub_spectralPinv_of_ne_zero {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ≠ 0) :
    spectralFilter α z - spectralPinv z = -((α : ℂ) / (z * ((‖z‖ ^ 2 + α : ℝ) : ℂ))) := by
  have hden_pos : 0 < ‖z‖ ^ 2 + α := add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) hα
  have hden : ((‖z‖ ^ 2 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
    rfl
  rw [spectralFilter_of_pos hα z, spectralPinv_of_ne_zero hz, div_sub_div _ _ hden hz,
    mul_comm z ((‖z‖ ^ 2 + α : ℝ) : ℂ), ← neg_div]
  refine congrArg (· / (((‖z‖ ^ 2 + α : ℝ) : ℂ) * z)) ?_
  rw [mul_comm (star z) z, hzz, Complex.ofReal_add]
  ring

/-- For $\alpha > 0$ and any $z \in \mathbb{C}$, the scalar regularization error
$|q_\alpha(z) - z^+|$ vanishes at $z = 0$ and equals $\alpha / (|z| (|z|^2 + \alpha))$ for
$z \neq 0$. -/
theorem norm_spectralFilter_sub_spectralPinv {α : ℝ} (hα : 0 < α) (z : ℂ) :
    ‖spectralFilter α z - spectralPinv z‖ =
      if z = 0 then 0 else α / (‖z‖ * (‖z‖ ^ 2 + α)) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hden_pos : 0 < ‖z‖ ^ 2 + α := add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) hα
    simp only [hz, ↓reduceIte]
    rw [spectralFilter_sub_spectralPinv_of_ne_zero hα hz, norm_neg, norm_div,
      norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hα, abs_of_pos hden_pos]

/-- For $z \neq 0$, the spectral filter $q_\alpha(z) = \overline{z} / (|z|^2 + \alpha)$ converges
to $1 / z$ as $\alpha \to 0^+$. -/
theorem tendsto_spectralFilter_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    Filter.Tendsto (fun α : ℝ ↦ spectralFilter α z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / z)) := by
  have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hcont : Continuous (fun α : ℝ ↦ ((‖z‖ ^ 2 + α : ℝ) : ℂ)) := by fun_prop
  have hden : Filter.Tendsto (fun α : ℝ ↦ ((‖z‖ ^ 2 + α : ℝ) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
    simpa only [add_zero] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : star z / ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 / z := by
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
      rfl
    rw [div_eq_div_iff hnorm hz, one_mul, mul_comm, hzz]
  rw [← hlim]
  refine (tendsto_const_nhds.div hden hnorm).congr' ?_
  exact eventually_nhdsWithin_of_forall fun α hα ↦
    (spectralFilter_of_pos (Set.mem_Ioi.mp hα) z).symm

/-- For every $z \in \mathbb{C}$ (both nonzero and zero), the spectral filter $q_\alpha(z)$
converges to `spectralPinv z` as $\alpha \to 0^+$. -/
theorem tendsto_spectralFilter (z : ℂ) :
    Filter.Tendsto (fun α : ℝ ↦ spectralFilter α z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (spectralPinv z)) := by
  by_cases hz : z = 0
  · subst hz
    simp only [spectralFilter_zero, spectralPinv_def, ↓reduceIte]
    exact tendsto_const_nhds
  · rw [spectralPinv_of_ne_zero hz]
    exact tendsto_spectralFilter_of_ne_zero hz

/-! ### Exact Spectral Moore--Penrose Generalized Inverse -/

section SpectralDiagPinv

variable {n : Type*} [DecidableEq n]

/-- The spectral Moore--Penrose diagonal matrix $\Lambda^+ = \mathrm{diag}(\lambda_k^+)$, whose
$k$-th diagonal entry is $1 / \lambda_k$ when $\lambda_k \neq 0$ and $0$ when $\lambda_k = 0$. -/
noncomputable def spectralDiagPinv (lam : n → ℂ) : Matrix n n ℂ :=
  diagonal (fun k ↦ spectralPinv (lam k))

lemma spectralDiagPinv_def (lam : n → ℂ) :
    spectralDiagPinv lam = diagonal (fun k ↦ spectralPinv (lam k)) := by rfl

@[simp, grind =]
theorem spectralDiagPinv_apply (lam : n → ℂ) (i j : n) :
    spectralDiagPinv lam i j = if i = j then spectralPinv (lam i) else 0 := by
  rw [spectralDiagPinv, diagonal_apply]

@[simp]
theorem spectralDiagPinv_zero : spectralDiagPinv (0 : n → ℂ) = 0 := by
  ext i j
  simp [spectralDiagPinv]

end SpectralDiagPinv

section ExactSpectralPinv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For any complex diagonal matrix $\mathrm{diag}(\lambda)$, `spectralDiagPinv lam` satisfies all
four Moore--Penrose equations. -/
theorem isMoorePenroseInverse_diagonal_spectralDiagPinv (lam : n → ℂ) :
    (diagonal lam).IsMoorePenroseInverse (spectralDiagPinv lam) := by
  rw [isMoorePenroseInverse_iff, spectralDiagPinv_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun k ↦ mul_spectralPinv_mul (lam k))
  · rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun k ↦ spectralPinv_mul_mul (lam k))
  · rw [diagonal_mul_diagonal]
    change (diagonal fun k ↦ lam k * spectralPinv (lam k))ᴴ = _
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun k ↦ star_mul_spectralPinv (lam k))
  · rw [diagonal_mul_diagonal]
    change (diagonal fun k ↦ spectralPinv (lam k) * lam k)ᴴ = _
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun k ↦ star_spectralPinv_mul (lam k))

/-- The Moore--Penrose pseudoinverse of a complex diagonal matrix $\mathrm{diag}(\lambda)$ is
`spectralDiagPinv lam`. -/
theorem pinv_diagonal (lam : n → ℂ) : (diagonal lam).pinv = spectralDiagPinv lam :=
  pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_diagonal_spectralDiagPinv lam)

/-- If $G = T^{\mathrm{H}} \mathrm{diag}(\lambda) T$ is diagonalized by a unitary matrix $T$, then
$T^{\mathrm{H}} \Lambda^+ T$ satisfies all four Moore--Penrose equations for $G$. -/
theorem IsDiagByUnitary.isMoorePenroseInverse_spectral {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) :
    G.IsMoorePenroseInverse (Tᴴ * spectralDiagPinv lam * T) := by
  have hP : IsDiagByUnitary (Tᴴ * spectralDiagPinv lam * T) T
      (fun k ↦ spectralPinv (lam k)) :=
    (isDiagByUnitary_iff _ _ _).mpr ⟨hG.mem_unitaryGroup, by rw [spectralDiagPinv_def]⟩
  have hGP := hG.mul_same hP
  have hPG := hP.mul_same hG
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hGP.mul_same hG).eq, hG.eq]
    exact congrArg (fun d ↦ Tᴴ * diagonal d * T)
      (funext fun k ↦ mul_spectralPinv_mul (lam k))
  · rw [(hPG.mul_same hP).eq, hP.eq]
    exact congrArg (fun d ↦ Tᴴ * diagonal d * T)
      (funext fun k ↦ spectralPinv_mul_mul (lam k))
  · change (G * (Tᴴ * spectralDiagPinv lam * T))ᴴ = G * (Tᴴ * spectralDiagPinv lam * T)
    rw [hGP.conjTranspose.eq, hGP.eq]
    exact congrArg (fun d ↦ Tᴴ * diagonal d * T)
      (funext fun k ↦ star_mul_spectralPinv (lam k))
  · change ((Tᴴ * spectralDiagPinv lam * T) * G)ᴴ = (Tᴴ * spectralDiagPinv lam * T) * G
    rw [hPG.conjTranspose.eq, hPG.eq]
    exact congrArg (fun d ↦ Tᴴ * diagonal d * T)
      (funext fun k ↦ star_spectralPinv_mul (lam k))

/-- Spectral representation of the Moore--Penrose generalized inverse: if $G$ is diagonalized by a
unitary matrix $T$ with spectral values $\lambda$, then $G^+ = T^{\mathrm{H}} \Lambda^+ T$. -/
theorem IsDiagByUnitary.pinv_eq {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) :
    G.pinv = Tᴴ * spectralDiagPinv lam * T :=
  pinv_eq_iff_isMoorePenroseInverse.mpr hG.isMoorePenroseInverse_spectral

/-- Whenever $G$ is diagonalized by a unitary matrix $T$ with spectral values $\lambda_k$, its
Moore--Penrose generalized inverse $G^+$ is diagonalized by the same unitary $T$ with spectral
values $\lambda_k^+$. -/
theorem IsDiagByUnitary.isDiagByUnitary_pinv {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) :
    IsDiagByUnitary G.pinv T (fun k ↦ spectralPinv (lam k)) :=
  (isDiagByUnitary_iff _ _ _).mpr ⟨hG.mem_unitaryGroup, by rw [hG.pinv_eq, spectralDiagPinv_def]⟩

/-- Action of $G^+$ on the $k$-th orthonormal column vector of $T^{\mathrm{H}}$: it scales that
basis vector by the spectral reciprocal $\lambda_k^+$. -/
theorem IsDiagByUnitary.pinv_toEuclideanLin_unitaryColsBasis {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) (k : n) :
    G.pinv.toEuclideanLin
        (unitaryColsBasis (U := Tᴴ) (Unitary.star_mem hG.mem_unitaryGroup) k) =
      spectralPinv (lam k) •
        unitaryColsBasis (U := Tᴴ) (Unitary.star_mem hG.mem_unitaryGroup) k := by
  have hTT : T * Tᴴ = 1 :=
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp hG.mem_unitaryGroup).2
  rw [unitaryColsBasis_apply, toLpLin_apply, ← mulVec_single_one Tᴴ k, WithLp.ofLp_toLp,
    hG.pinv_eq, ← mulVec_mulVec, mulVec_mulVec _ T Tᴴ, hTT, one_mulVec, ← mulVec_mulVec,
    spectralDiagPinv_def]
  have hdiag : diagonal (fun j ↦ spectralPinv (lam j)) *ᵥ Pi.single k (1 : ℂ) =
      spectralPinv (lam k) • Pi.single k (1 : ℂ) := by
    ext i
    by_cases hik : i = k <;> simp [mulVec_diagonal, hik]
  rw [hdiag, mulVec_smul]
  simp only [WithLp.toLp_smul]

/-- Small-spectral-value amplification for the exact generalized inverse: for every nonzero
spectral value $\lambda_k \neq 0$ of $G = T^{\mathrm{H}} \Lambda T$, there exists a unit-norm
perturbation vector $\delta \in \mathbb{C}^n$ (`‖δ‖ = 1`) amplified by
$\|G^+ \delta\|_2 = |\lambda_k|^{-1}$. -/
theorem IsDiagByUnitary.exists_unit_norm_pinv_apply_eq_inv_norm {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {k : n} (hk : lam k ≠ 0) :
    ∃ δ : EuclideanSpace ℂ n, ‖δ‖ = 1 ∧ ‖G.pinv.toEuclideanLin δ‖ = ‖lam k‖⁻¹ := by
  let hTh : Tᴴ ∈ unitaryGroup n ℂ := Unitary.star_mem hG.mem_unitaryGroup
  let δ : EuclideanSpace ℂ n := unitaryColsBasis hTh k
  have hnorm : ‖δ‖ = 1 := (unitaryColsBasis hTh).orthonormal.1 k
  refine ⟨δ, hnorm, ?_⟩
  rw [hG.pinv_toEuclideanLin_unitaryColsBasis k, spectralPinv_of_ne_zero hk, norm_smul,
    hnorm, mul_one, one_div, norm_inv]

end ExactSpectralPinv

/-! ### Spectral-Domain Pseudo-Inverse Operator: Stability, Consistency, and Transform Solution -/

section SpectralFilterDiag

variable {n : Type*} [DecidableEq n]

/-- The diagonal spectral filter matrix $Q_\alpha = \mathrm{diag}(q_\alpha(\lambda_k))$ associated
with regularization parameter $\alpha \in \mathbb{R}$ and spectral values $\lambda : n \to
\mathbb{C}$. -/
noncomputable def spectralFilterDiag (α : ℝ) (lam : n → ℂ) : Matrix n n ℂ :=
  diagonal (fun k ↦ spectralFilter α (lam k))

lemma spectralFilterDiag_def (α : ℝ) (lam : n → ℂ) :
    spectralFilterDiag α lam = diagonal (fun k ↦ spectralFilter α (lam k)) := by rfl

@[simp, grind =]
theorem spectralFilterDiag_apply (α : ℝ) (lam : n → ℂ) (i j : n) :
    spectralFilterDiag α lam i j = if i = j then spectralFilter α (lam i) else 0 := by
  rw [spectralFilterDiag, diagonal_apply]

@[simp]
theorem spectralFilterDiag_zero (α : ℝ) : spectralFilterDiag α (0 : n → ℂ) = 0 := by
  ext i j
  simp [spectralFilterDiag]

/-- As $\alpha \to 0^+$, the diagonal filter matrix $Q_\alpha$ converges entrywise to the exact
spectral pseudoinverse diagonal matrix $\Lambda^+$. -/
theorem tendsto_spectralFilterDiag (lam : n → ℂ) :
    Filter.Tendsto (fun α : ℝ ↦ spectralFilterDiag α lam)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (spectralDiagPinv lam)) := by
  rw [spectralDiagPinv_def]
  exact continuous_id.matrix_diagonal.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun k ↦ tendsto_spectralFilter (lam k))

end SpectralFilterDiag

section SpectralPseudoInv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral-domain pseudo-inverse operator $G_\alpha^\# = T^{\mathrm{H}} Q_\alpha T$
associated with transform matrix $T$, spectral values $\lambda$, and regularization parameter
$\alpha$. -/
noncomputable def spectralPseudoInv (T : Matrix n n ℂ) (lam : n → ℂ) (α : ℝ) : Matrix n n ℂ :=
  Tᴴ * spectralFilterDiag α lam * T

lemma spectralPseudoInv_def (T : Matrix n n ℂ) (lam : n → ℂ) (α : ℝ) :
    spectralPseudoInv T lam α = Tᴴ * spectralFilterDiag α lam * T := by rfl

@[simp, grind =]
theorem spectralPseudoInv_apply (T : Matrix n n ℂ) (lam : n → ℂ) (α : ℝ) (i j : n) :
    spectralPseudoInv T lam α i j =
      ∑ k : n, star (T k i) * spectralFilter α (lam k) * T k j := by
  have hEq : spectralPseudoInv T lam α =
      Tᴴ * diagonal (fun k ↦ spectralFilter α (lam k)) * T := by
    rw [spectralPseudoInv_def, spectralFilterDiag_def]
  rw [congrFun (congrFun hEq i) j, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [conjTranspose_apply]
  · exact fun l _ hl ↦ by simp [hl]
  · exact fun hmem ↦ absurd (Finset.mem_univ k) hmem

@[simp]
theorem spectralPseudoInv_zero (T : Matrix n n ℂ) (α : ℝ) :
    spectralPseudoInv T (0 : n → ℂ) α = 0 := by
  rw [spectralPseudoInv_def, spectralFilterDiag_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- Whenever $T$ is unitary, the spectral-domain pseudo-inverse operator $G_\alpha^\#$ is
diagonalized by $T$ with spectral values $q_\alpha(\lambda_k)$. -/
theorem isDiagByUnitary_spectralPseudoInv {T : Matrix n n ℂ} (hT : T ∈ unitaryGroup n ℂ)
    (lam : n → ℂ) (α : ℝ) :
    IsDiagByUnitary (spectralPseudoInv T lam α) T (fun k ↦ spectralFilter α (lam k)) :=
  (isDiagByUnitary_iff _ _ _).mpr ⟨hT, by rw [spectralPseudoInv_def, spectralFilterDiag_def]⟩

private lemma pi_norm_eq_pi_norm_norm {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (f : ι → E) : ‖f‖ = ‖fun i ↦ ‖f i‖‖ := by
  simp only [Pi.norm_def, nnNorm_norm]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_conjTranspose_mul_mul_of_mem_unitaryGroup {T : Matrix n n ℂ}
    (hT : T ∈ unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    ‖Tᴴ * M * T‖ = ‖M‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ hT, ← star_eq_conjTranspose,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hT)]

open scoped Matrix.Norms.L2Operator in
/-- Unitary invariance of the $\ell^2$-operator norm for the spectral-domain pseudo-inverse:
$\|G_\alpha^\#\|_2 = \|Q_\alpha\|_2$ whenever $T$ is unitary. -/
theorem l2_opNorm_spectralPseudoInv_eq_norm_spectralFilterDiag {T : Matrix n n ℂ}
    (hT : T ∈ unitaryGroup n ℂ) (lam : n → ℂ) (α : ℝ) :
    ‖spectralPseudoInv T lam α‖ = ‖spectralFilterDiag α lam‖ := by
  rw [spectralPseudoInv_def, l2_opNorm_conjTranspose_mul_mul_of_mem_unitaryGroup hT]

open scoped Matrix.Norms.L2Operator in
/-- For unitary $T$ and $\alpha > 0$, the $\ell^2$-operator norm of $G_\alpha^\#$ equals the
supremum norm of the nonnegative spectral profile $k \mapsto |\lambda_k| / (|\lambda_k|^2 +
\alpha)$. -/
theorem l2_opNorm_spectralPseudoInv {T : Matrix n n ℂ} (hT : T ∈ unitaryGroup n ℂ)
    (lam : n → ℂ) {α : ℝ} (hα : 0 < α) :
    ‖spectralPseudoInv T lam α‖ = ‖fun k : n ↦ ‖lam k‖ / (‖lam k‖ ^ 2 + α)‖ := by
  rw [l2_opNorm_spectralPseudoInv_eq_norm_spectralFilterDiag hT lam α, spectralFilterDiag_def,
    l2_opNorm_diagonal, pi_norm_eq_pi_norm_norm]
  exact congrArg norm (funext fun k ↦ norm_spectralFilter_of_pos hα (lam k))

open scoped Matrix.Norms.L2Operator in
/-- On a nonempty finite index type `n`, for unitary $T$ and $\alpha > 0$, the $\ell^2$-operator
norm of $G_\alpha^\#$ equals $\max_k |\lambda_k| / (|\lambda_k|^2 + \alpha)$. -/
theorem l2_opNorm_spectralPseudoInv_eq_sup' [Nonempty n] {T : Matrix n n ℂ}
    (hT : T ∈ unitaryGroup n ℂ) (lam : n → ℂ) {α : ℝ} (hα : 0 < α) :
    ‖spectralPseudoInv T lam α‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun k : n ↦ ‖lam k‖ / (‖lam k‖ ^ 2 + α)) := by
  let g : n → ℝ := fun k ↦ ‖lam k‖ / (‖lam k‖ ^ 2 + α)
  have hg : ∀ k : n, 0 ≤ g k := fun k ↦
    div_nonneg (norm_nonneg (lam k)) (add_pos_of_nonneg_of_pos (sq_nonneg ‖lam k‖) hα).le
  rw [l2_opNorm_spectralPseudoInv hT lam hα]
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty g fun k _ ↦
    (le_abs_self (g k)).trans (Real.norm_eq_abs (g k) ▸ norm_le_pi_norm g k))
  let k₀ : n := Classical.arbitrary n
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty g :=
    (hg k₀).trans (Finset.le_sup' g (Finset.mem_univ k₀))
  refine (pi_norm_le_iff_of_nonneg hsup_nonneg).mpr fun k ↦ ?_
  rw [Real.norm_of_nonneg (hg k)]
  exact Finset.le_sup' g (Finset.mem_univ k)

open scoped Matrix.Norms.L2Operator in
/-- Bounded stability of the spectral-domain pseudo-inverse: for unitary $T$ and $\alpha > 0$,
$\|G_\alpha^\#\|_2 \le 1 / (2\sqrt{\alpha})$. -/
theorem l2_opNorm_spectralPseudoInv_le {T : Matrix n n ℂ} (hT : T ∈ unitaryGroup n ℂ)
    (lam : n → ℂ) {α : ℝ} (hα : 0 < α) :
    ‖spectralPseudoInv T lam α‖ ≤ 1 / (2 * Real.sqrt α) := by
  rw [l2_opNorm_spectralPseudoInv_eq_norm_spectralFilterDiag hT lam α, spectralFilterDiag_def,
    l2_opNorm_diagonal]
  have hbound_nonneg : 0 ≤ 1 / (2 * Real.sqrt α) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two (Real.sqrt_nonneg α))
  exact (pi_norm_le_iff_of_nonneg hbound_nonneg).mpr
    fun k ↦ norm_spectralFilter_le hα (lam k)

/-- Operator-norm bounded stability on `EuclideanSpace ℂ n`: for unitary $T$ and $\alpha > 0$,
the continuous linear operator induced by $G_\alpha^\#$ has operator norm at most
$1 / (2\sqrt{\alpha})$. -/
theorem opNorm_toEuclideanCLM_spectralPseudoInv_le {T : Matrix n n ℂ}
    (hT : T ∈ unitaryGroup n ℂ) (lam : n → ℂ) {α : ℝ} (hα : 0 < α) :
    ‖toEuclideanCLM (𝕜 := ℂ) (spectralPseudoInv T lam α)‖ ≤ 1 / (2 * Real.sqrt α) := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2_opNorm_toEuclideanCLM]
  exact l2_opNorm_spectralPseudoInv_le hT lam hα

/-- Euclidean vector stability of the spectral-domain pseudo-inverse: for unitary $T$, $\alpha > 0$,
and any data vector $d \in \mathbb{C}^n$,
$\|G_\alpha^\# d\|_2 \le (1 / (2\sqrt{\alpha})) \|d\|_2$. -/
theorem norm_toEuclideanLin_spectralPseudoInv_le {T : Matrix n n ℂ}
    (hT : T ∈ unitaryGroup n ℂ) (lam : n → ℂ) {α : ℝ} (hα : 0 < α)
    (d : EuclideanSpace ℂ n) :
    ‖(spectralPseudoInv T lam α).toEuclideanLin d‖ ≤ (1 / (2 * Real.sqrt α)) * ‖d‖ := by
  rw [← toEuclideanCLM_apply]
  exact ((toEuclideanCLM (𝕜 := ℂ) (spectralPseudoInv T lam α)).le_opNorm d).trans
    (mul_le_mul_of_nonneg_right (opNorm_toEuclideanCLM_spectralPseudoInv_le hT lam hα)
      (norm_nonneg d))

open scoped Matrix.Norms.L2Operator in
/-- Attainment of the bounded-stability upper bound: for unitary $T$ and $\alpha > 0$,
$\|G_\alpha^\#\|_2 = 1 / (2\sqrt{\alpha})$ if and only if some spectral value satisfies
$|\lambda_k| = \sqrt{\alpha}$. -/
theorem l2_opNorm_spectralPseudoInv_eq_iff {T : Matrix n n ℂ} (hT : T ∈ unitaryGroup n ℂ)
    (lam : n → ℂ) {α : ℝ} (hα : 0 < α) :
    ‖spectralPseudoInv T lam α‖ = 1 / (2 * Real.sqrt α) ↔
      ∃ k : n, ‖lam k‖ = Real.sqrt α := by
  let f : n → ℂ := fun k ↦ spectralFilter α (lam k)
  have hpos : 0 < 1 / (2 * Real.sqrt α) :=
    one_div_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hα))
  constructor
  · intro hEq
    rw [l2_opNorm_spectralPseudoInv_eq_norm_spectralFilterDiag hT lam α, spectralFilterDiag_def,
      l2_opNorm_diagonal] at hEq
    by_cases hne : Nonempty n
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : n ↦ ‖f j‖)
      have hk_eq : ‖f k‖ = ‖f‖ := by
        refine le_antisymm (norm_le_pi_norm f k) ?_
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg (f k))).mpr fun j ↦ ?_
        rw [← hk]
        exact Finset.le_sup' (fun i : n ↦ ‖f i‖) (Finset.mem_univ j)
      exact ⟨k, (norm_spectralFilter_eq_iff hα (lam k)).mp (hk_eq.trans hEq)⟩
    · have hempty : IsEmpty n := not_nonempty_iff.mp hne
      have hzero : ‖f‖ = 0 := by simp [Pi.norm_def]
      linarith
  · rintro ⟨k, hk⟩
    refine le_antisymm (l2_opNorm_spectralPseudoInv_le hT lam hα) ?_
    rw [l2_opNorm_spectralPseudoInv_eq_norm_spectralFilterDiag hT lam α, spectralFilterDiag_def,
      l2_opNorm_diagonal]
    calc 1 / (2 * Real.sqrt α) = ‖f k‖ :=
          ((norm_spectralFilter_eq_iff hα (lam k)).mpr hk).symm
      _ ≤ ‖f‖ := norm_le_pi_norm f k

open scoped Matrix.Norms.L2Operator in
/-- Exact $\ell^2$-operator norm error formula between the spectral-domain pseudo-inverse
$G_\alpha^\#$ and the Moore--Penrose generalized inverse $G^+$ for $\alpha > 0$. -/
theorem IsDiagByUnitary.l2_opNorm_spectralPseudoInv_sub_pinv {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) :
    ‖spectralPseudoInv T lam α - G.pinv‖ =
      ‖fun k : n ↦ if lam k = 0 then (0 : ℝ) else α / (‖lam k‖ * (‖lam k‖ ^ 2 + α))‖ := by
  have hsub : spectralPseudoInv T lam α - G.pinv =
      Tᴴ * diagonal (fun k ↦ spectralFilter α (lam k) - spectralPinv (lam k)) *
        T := by
    rw [spectralPseudoInv_def, hG.pinv_eq, spectralFilterDiag_def, spectralDiagPinv_def,
      ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  rw [hsub, l2_opNorm_conjTranspose_mul_mul_of_mem_unitaryGroup hG.mem_unitaryGroup,
    l2_opNorm_diagonal, pi_norm_eq_pi_norm_norm]
  exact congrArg norm (funext fun k ↦ norm_spectralFilter_sub_spectralPinv hα (lam k))

/-- Consistency of the spectral-domain pseudo-inverse: if $G = T^{\mathrm{H}} \Lambda T$ is
diagonalized by a unitary matrix $T$, then $G_\alpha^\# \to G^+$ as $\alpha \to 0^+$. -/
theorem IsDiagByUnitary.tendsto_spectralPseudoInv_pinv {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) :
    Filter.Tendsto (fun α : ℝ ↦ spectralPseudoInv T lam α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds G.pinv) := by
  rw [hG.pinv_eq]
  simp only [spectralPseudoInv_def]
  exact (tendsto_const_nhds.mul (tendsto_spectralFilterDiag lam)).mul tendsto_const_nhds

open scoped Matrix.Norms.L2Operator in
/-- Spectral-norm consistency: if $G = T^{\mathrm{H}} \Lambda T$ is diagonalized by a unitary
matrix $T$, then $\|G_\alpha^\# - G^+\|_2 \to 0$ as $\alpha \to 0^+$. -/
theorem IsDiagByUnitary.tendsto_l2_opNorm_spectralPseudoInv_sub_pinv {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) :
    Filter.Tendsto (fun α : ℝ ↦ ‖spectralPseudoInv T lam α - G.pinv‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp hG.tendsto_spectralPseudoInv_pinv

/-- Continuous-linear-operator consistency on `EuclideanSpace ℂ n`: as $\alpha \to 0^+$, the
bounded operator induced by $G_\alpha^\#$ converges in operator norm to that of $G^+$. -/
theorem IsDiagByUnitary.tendsto_spectralPseudoInv_toEuclideanCLM_pinv {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) :
    Filter.Tendsto (fun α : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (spectralPseudoInv T lam α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (toEuclideanCLM (𝕜 := ℂ) G.pinv)) :=
  continuous_toEuclideanCLM.continuousAt.tendsto.comp hG.tendsto_spectralPseudoInv_pinv

/-- Euclidean-vector consistency: for every $d \in \mathbb{C}^n$, the regularized solution
$G_\alpha^\# d$ converges in `EuclideanSpace ℂ n` to the exact Moore--Penrose solution $G^+ d$ as
$\alpha \to 0^+$. -/
theorem IsDiagByUnitary.tendsto_spectralPseudoInv_toEuclideanLin_pinv {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) (d : EuclideanSpace ℂ n) :
    Filter.Tendsto (fun α : ℝ ↦ (spectralPseudoInv T lam α).toEuclideanLin d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (G.pinv.toEuclideanLin d)) := by
  simp only [← toEuclideanCLM_apply (𝕜 := ℂ)]
  exact (continuous_eval_const d).continuousAt.tendsto.comp
    hG.tendsto_spectralPseudoInv_toEuclideanCLM_pinv

/-- Transform-domain representation of the regularized solution $m_\alpha = G_\alpha^\# d$: for
unitary $T$, $T m_\alpha = Q_\alpha (T d)$. -/
theorem mulVec_spectralPseudoInv_transform {T : Matrix n n ℂ} (hT : T ∈ unitaryGroup n ℂ)
    (lam : n → ℂ) (α : ℝ) (d : n → ℂ) :
    T *ᵥ (spectralPseudoInv T lam α *ᵥ d) = spectralFilterDiag α lam *ᵥ (T *ᵥ d) := by
  have hTT : T * Tᴴ = 1 :=
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp hT).2
  rw [spectralPseudoInv_def, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTT,
    Matrix.one_mul, ← mulVec_mulVec]

/-- Componentwise transform-domain solution formula: for unitary $T$, $\alpha > 0$,
$\widetilde{d} = T d$, and $m_\alpha = G_\alpha^\# d$, the $k$-th transform component
$(T m_\alpha)_k$ equals $(\overline{\lambda_k} / (|\lambda_k|^2 + \alpha)) \widetilde{d}_k$. -/
theorem mulVec_spectralPseudoInv_transform_apply {T : Matrix n n ℂ} (hT : T ∈ unitaryGroup n ℂ)
    (lam : n → ℂ) {α : ℝ} (hα : 0 < α) (d : n → ℂ) (k : n) :
    (T *ᵥ (spectralPseudoInv T lam α *ᵥ d)) k =
      (star (lam k) / ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)) * (T *ᵥ d) k := by
  rw [mulVec_spectralPseudoInv_transform hT lam α d, spectralFilterDiag_def, mulVec_diagonal,
    spectralFilter_of_pos hα]

/-- Inverse-transform reconstruction of the regularized solution $m_\alpha = G_\alpha^\# d$ from
its transform-domain vector $T m_\alpha$: $T^{\mathrm{H}} (T m_\alpha) = m_\alpha$. -/
theorem conjTranspose_mulVec_transform_spectralPseudoInv {T : Matrix n n ℂ}
    (hT : T ∈ unitaryGroup n ℂ) (lam : n → ℂ) (α : ℝ) (d : n → ℂ) :
    Tᴴ *ᵥ (T *ᵥ (spectralPseudoInv T lam α *ᵥ d)) = spectralPseudoInv T lam α *ᵥ d := by
  have hThT : Tᴴ * T = 1 :=
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp hT).1
  rw [mulVec_mulVec, hThT, one_mulVec]

end SpectralPseudoInv

end Papers.arxiv_2607_26951
