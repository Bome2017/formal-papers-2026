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

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Papers.arxiv_2607_26951.SpectralPseudoInverse

/-!
# Equivalence of the Spectral-Domain Pseudo-Inverse with Classical Regularization

This module formalizes Section 1 (Equations (3)–(4)) and Section 6 of Shengchang Chen, *"A
Spectral-Domain Pseudo-Inverse Construction Method for Unitary Diagonalizable Linear Inverse
Problems"* (`arXiv:2607.26951v1`), under standard Lean axioms.

For square complex matrices $G = T^{\mathrm{H}} \Lambda T$ diagonalized by a unitary matrix $T$
with spectral values $\lambda_k \in \mathbb{C}$, we establish:

1. **Numerical equivalence with zeroth-order Tikhonov regularization**: for every regularization
   parameter $\alpha > 0$, the damped Gram matrix $G^{\mathrm{H}} G + \alpha I$ and its inverse
   admit explicit unitary spectral decompositions, the Tikhonov operator
   $(G^{\mathrm{H}} G + \alpha I)^{-1} G^{\mathrm{H}}$ factors as
   $T^{\mathrm{H}} (|\Lambda|^2 + \alpha I)^{-1} \overline{\Lambda} T$ and coincides identically
   with the spectral-domain pseudo-inverse $G_\alpha^\# = T^{\mathrm{H}} Q_\alpha T$, the
   resulting operator is invariant under the choice of unitary diagonalization of $G$, and
   $m_\alpha = G_\alpha^\# d$ is the unique global minimizer of the quadratic Tikhonov objective
   $\|G m - d\|_2^2 + \alpha \|m\|_2^2$ on Euclidean space.
2. **Comparison with tolerance-truncated SVD (TSVD) and frequency-domain filtering**: we express
   the intrinsic TSVD projector, truncated operator, and pseudoinverse `G.truncSvdPinv tol` in the
   transform domain via the hard-truncation scalar filter
   `Papers.arxiv_2607_26951.tsvdScalarFilter`, prove global continuity and strict attenuation
   $0 < |\lambda|^2 / (|\lambda|^2 + \alpha) < 1$ of the frequency-domain spectral filter
   $H_\alpha(\omega) = \overline{\lambda(\omega)} / (|\lambda(\omega)|^2 + \alpha)$ on nonzero
   modes, and establish threshold discontinuity of the hard-truncation filter along the circle
   $|z| = \mathrm{tol}$ for $\mathrm{tol} > 0$.

## Main declarations

- `Papers.arxiv_2607_26951.inv_norm_mul_star_spectralPhase`: polar reciprocal identity
  $|z|^{-1} \overline{p(z)} = z^+$ for $z \neq 0$, relating `Papers.arxiv_2607_26951.spectralPhase`
  and `Papers.arxiv_2607_26951.spectralPinv`.
- `Papers.arxiv_2607_26951.spectralFilter_mul_self_eq`,
  `Papers.arxiv_2607_26951.spectralFilter_eq_attenuation_mul_spectralPinv`,
  `Papers.arxiv_2607_26951.spectralFilter_attenuation_bounds`,
  `Papers.arxiv_2607_26951.continuous_spectralFilter`,
  `Papers.arxiv_2607_26951.continuous_spectralFilter_comp`: continuous frequency-domain transfer
  filter $H_\alpha(\omega) = \overline{\lambda(\omega)} / (|\lambda(\omega)|^2 + \alpha)$, smooth
  gain factor $|z|^2 / (|z|^2 + \alpha) \in (0, 1)$, and strict attenuation against $z^+$.
- `Papers.arxiv_2607_26951.tsvdScalarFilter`, `Papers.arxiv_2607_26951.tsvdScalarFilter_of_pos`,
  `Papers.arxiv_2607_26951.tsvdScalarFilter_of_nonpos`,
  `Papers.arxiv_2607_26951.norm_tsvdScalarFilter`,
  `Papers.arxiv_2607_26951.not_continuousAt_tsvdScalarFilter_of_norm_eq`,
  `Papers.arxiv_2607_26951.not_continuousAt_tsvdScalarFilter`: scalar hard-truncation filter and
  its discontinuity at the truncation threshold $|z| = \mathrm{tol}$.
- `Papers.arxiv_2607_26951.spectralModDiag_sq_add_smul_one`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.conjTranspose_mul_self_add_smul_one_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isDiagByUnitary_conjTranspose_mul_self_add_smul_one`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.inv_conjTranspose_mul_self_add_smul_one_eq_conj_inv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.inv_conjTranspose_mul_self_add_smul_one_eq`: spectral
  representations of $|\Lambda|^2 + \alpha I$, $G^{\mathrm{H}} G + \alpha I$, and
  $(G^{\mathrm{H}} G + \alpha I)^{-1}$.
- `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovMatrix_eq_conj_inv_mul_star`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.spectralPseudoInv_eq_tikhonovMatrix`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovMatrix_mulVec_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.spectralPseudoInv_mulVec_eq_tikhonovMatrix`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovMatrix_mulVec_eq_transform`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.mulVec_tikhonovMatrix_transform_apply`,
  `Papers.arxiv_2607_26951.spectralPseudoInv_eq_of_isDiagByUnitary`: operator, vector,
  transform-domain, and representation-invariance equivalence between $G_\alpha^\#$ and
  zeroth-order Tikhonov regularization.
- `Papers.arxiv_2607_26951.IsDiagByUnitary.spectralPseudoInv_stationary_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovObjective_sub_spectralPseudoInv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isLeast_tikhonovObjective_spectralPseudoInv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovObjective_eq_spectralPseudoInv_iff`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.norm_spectralPseudoInv_toEuclideanLin_anti`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.norm_spectralPseudoInv_toEuclideanLin_le_pinv`:
  variational optimality, uniqueness, quadratic excess, and norm monotonicity of
  $m_\alpha = G_\alpha^\# d$.
- `Papers.arxiv_2607_26951.IsDiagByUnitary.spectralPseudoInv_mul_self_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.truncSvdProj_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.truncSvdTol_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.truncSvdPinv_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isDiagByUnitary_truncSvdPinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.mulVec_truncSvdPinv_transform_apply`: spectral
  resolution and transform representations of continuous spectral filtering versus TSVD hard
  truncation.

## Source correspondence

- Section 1, Equations (3)–(4) (`arXiv:2607.26951v1`, lines 57–68):
  `Papers.arxiv_2607_26951.IsDiagByUnitary.spectralPseudoInv_stationary_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovObjective_sub_spectralPseudoInv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isLeast_tikhonovObjective_spectralPseudoInv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovObjective_eq_spectralPseudoInv_iff`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.norm_spectralPseudoInv_toEuclideanLin_anti`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.norm_spectralPseudoInv_toEuclideanLin_le_pinv`.
- Section 6.1, Equation (19) (`arXiv:2607.26951v1`, lines 237–262):
  `Papers.arxiv_2607_26951.spectralModDiag_sq_add_smul_one`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.conjTranspose_mul_self_add_smul_one_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isDiagByUnitary_conjTranspose_mul_self_add_smul_one`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.inv_conjTranspose_mul_self_add_smul_one_eq_conj_inv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.inv_conjTranspose_mul_self_add_smul_one_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovMatrix_eq_conj_inv_mul_star`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.spectralPseudoInv_eq_tikhonovMatrix`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovMatrix_mulVec_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.spectralPseudoInv_mulVec_eq_tikhonovMatrix`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.tikhonovMatrix_mulVec_eq_transform`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.mulVec_tikhonovMatrix_transform_apply`,
  `Papers.arxiv_2607_26951.spectralPseudoInv_eq_of_isDiagByUnitary`.
- Section 6.2, Equation (20) (`arXiv:2607.26951v1`, lines 263–272):
  `Papers.arxiv_2607_26951.inv_norm_mul_star_spectralPhase`,
  `Papers.arxiv_2607_26951.spectralFilter_mul_self_eq`,
  `Papers.arxiv_2607_26951.spectralFilter_eq_attenuation_mul_spectralPinv`,
  `Papers.arxiv_2607_26951.spectralFilter_attenuation_bounds`,
  `Papers.arxiv_2607_26951.continuous_spectralFilter`,
  `Papers.arxiv_2607_26951.continuous_spectralFilter_comp`,
  `Papers.arxiv_2607_26951.tsvdScalarFilter`,
  `Papers.arxiv_2607_26951.tsvdScalarFilter_of_pos`,
  `Papers.arxiv_2607_26951.tsvdScalarFilter_of_nonpos`,
  `Papers.arxiv_2607_26951.norm_tsvdScalarFilter`,
  `Papers.arxiv_2607_26951.not_continuousAt_tsvdScalarFilter_of_norm_eq`,
  `Papers.arxiv_2607_26951.not_continuousAt_tsvdScalarFilter`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.spectralPseudoInv_mul_self_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.truncSvdProj_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.truncSvdTol_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.truncSvdPinv_eq`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.isDiagByUnitary_truncSvdPinv`,
  `Papers.arxiv_2607_26951.IsDiagByUnitary.mulVec_truncSvdPinv_transform_apply`.
-/

public section

open scoped ComplexOrder

namespace Papers.arxiv_2607_26951

open Matrix

/-! ### Continuous Frequency-Domain Attenuation vs. Hard-Truncation Filtering -/

/-- Polar reciprocal identity: for every nonzero $z \in \mathbb{C}$, multiplying $|z|^{-1}$ by the
conjugate of `spectralPhase z` yields the scalar Moore--Penrose reciprocal `spectralPinv z`. -/
theorem inv_norm_mul_star_spectralPhase {z : ℂ} (hz : z ≠ 0) :
    (‖z‖ : ℂ)⁻¹ * star (spectralPhase z) = spectralPinv z := by
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [spectralPinv_eq_inv hz]
  refine eq_inv_of_mul_eq_one_right ?_
  calc z * ((‖z‖ : ℂ)⁻¹ * star (spectralPhase z))
      = ((‖z‖ : ℂ) * spectralPhase z) * ((‖z‖ : ℂ)⁻¹ * star (spectralPhase z)) := by
          nth_rw 1 [← norm_mul_spectralPhase z]
    _ = ((‖z‖ : ℂ) * (‖z‖ : ℂ)⁻¹) * (spectralPhase z * star (spectralPhase z)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hnorm_ne, spectralPhase_mul_star_self, mul_one]

/-- For $\alpha > 0$ and $z \in \mathbb{C}$, multiplying the spectral filter $q_\alpha(z)$ by $z$
yields the real attenuation gain $|z|^2 / (|z|^2 + \alpha)$. -/
theorem spectralFilter_mul_self_eq {α : ℝ} (hα : 0 < α) (z : ℂ) :
    spectralFilter α z * z = ((‖z‖ ^ 2 / (‖z‖ ^ 2 + α) : ℝ) : ℂ) := by
  have hden_pos : 0 < ‖z‖ ^ 2 + α := add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) hα
  have hden_ne : ((‖z‖ ^ 2 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, RCLike.mul_conj, Complex.ofReal_pow]
    rfl
  rw [spectralFilter_of_pos hα z, div_mul_eq_mul_div, div_eq_iff hden_ne, hzz, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ hden_pos.ne']

/-- Filter-factor decomposition: for $\alpha > 0$ and $z \in \mathbb{C}$, the regularized filter
$q_\alpha(z)$ equals the smooth real gain $|z|^2 / (|z|^2 + \alpha)$ times `spectralPinv z`. -/
theorem spectralFilter_eq_attenuation_mul_spectralPinv {α : ℝ} (hα : 0 < α) (z : ℂ) :
    spectralFilter α z = ((‖z‖ ^ 2 / (‖z‖ ^ 2 + α) : ℝ) : ℂ) * spectralPinv z := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [← spectralFilter_mul_self_eq hα z, spectralPinv_eq_inv hz, mul_assoc, mul_inv_cancel₀ hz,
      mul_one]

/-- Strict continuous attenuation on nonzero spectral components: for $\alpha > 0$ and $z \neq 0$,
the attenuation factor $|z|^2 / (|z|^2 + \alpha)$ lies strictly in $(0, 1)$ and
$|q_\alpha(z)| < |z^+|$. -/
theorem spectralFilter_attenuation_bounds {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : z ≠ 0) :
    0 < ‖z‖ ^ 2 / (‖z‖ ^ 2 + α) ∧
      ‖z‖ ^ 2 / (‖z‖ ^ 2 + α) < 1 ∧
      ‖spectralFilter α z‖ < ‖spectralPinv z‖ := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hden_pos : 0 < ‖z‖ ^ 2 + α := add_pos hsq_pos hα
  have hlt : ‖z‖ ^ 2 < ‖z‖ ^ 2 + α := lt_add_of_pos_right (‖z‖ ^ 2) hα
  refine ⟨div_pos hsq_pos hden_pos, (div_lt_one hden_pos).mpr hlt, ?_⟩
  rw [norm_spectralFilter_of_pos hα z, norm_spectralPinv hz, ← one_div,
    div_lt_div_iff₀ hden_pos hnorm_pos, one_mul, ← sq]
  exact hlt

/-- For every $\alpha > 0$, the scalar spectral filter $q_\alpha(z) = \overline{z} / (|z|^2 +
\alpha)$ is continuous on the entire complex plane $\mathbb{C}$. -/
theorem continuous_spectralFilter {α : ℝ} (hα : 0 < α) : Continuous (spectralFilter α) := by
  rw [funext (spectralFilter_of_pos hα)]
  refine continuous_star.div (by fun_prop) fun z ↦ ?_
  exact Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ‖z‖) hα).ne'

/-- Frequency-domain transfer-function continuity: for $\alpha > 0$ and any continuous spectral
transfer function $\lambda : \Omega \to \mathbb{C}$ on a topological space $\Omega$, the
regularized filter $\omega \mapsto \overline{\lambda(\omega)} / (|\lambda(\omega)|^2 + \alpha)$ is
continuous on $\Omega$. -/
theorem continuous_spectralFilter_comp {Ω : Type*} [TopologicalSpace Ω] {α : ℝ} (hα : 0 < α)
    {lam : Ω → ℂ} (hlam : Continuous lam) :
    Continuous (fun ω ↦ spectralFilter α (lam ω)) :=
  (continuous_spectralFilter hα).comp hlam

/-- Scalar hard-truncation filter associated with TSVD tolerance `tol : ℝ`, equal to
`spectralPinv z` ($1 / z$) when $|z| > 0$ and $|z| \ge \mathrm{tol}$, and $0$ otherwise. -/
noncomputable def tsvdScalarFilter (tol : ℝ) (z : ℂ) : ℂ :=
  if 0 < ‖z‖ ∧ tol ≤ ‖z‖ then spectralPinv z else 0

lemma tsvdScalarFilter_def (tol : ℝ) (z : ℂ) :
    tsvdScalarFilter tol z = if 0 < ‖z‖ ∧ tol ≤ ‖z‖ then spectralPinv z else 0 := by rfl

@[simp, grind =]
theorem tsvdScalarFilter_zero (tol : ℝ) : tsvdScalarFilter tol 0 = 0 := by
  simp [tsvdScalarFilter]

/-- For a strictly positive tolerance `0 < tol`, `tsvdScalarFilter tol z` equals `spectralPinv z`
for $|z| \ge \mathrm{tol}$ and $0$ for $|z| < \mathrm{tol}$. -/
theorem tsvdScalarFilter_of_pos {tol : ℝ} (htol : 0 < tol) (z : ℂ) :
    tsvdScalarFilter tol z = if tol ≤ ‖z‖ then spectralPinv z else 0 := by
  rw [tsvdScalarFilter_def]
  exact if_ctx_congr ⟨fun h ↦ h.2, fun h ↦ ⟨htol.trans_le h, h⟩⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- For a nonpositive tolerance `tol ≤ 0`, `tsvdScalarFilter tol z` performs no truncation and
coincides with `spectralPinv z` for every $z \in \mathbb{C}$. -/
theorem tsvdScalarFilter_of_nonpos {tol : ℝ} (htol : tol ≤ 0) (z : ℂ) :
    tsvdScalarFilter tol z = spectralPinv z := by
  rw [tsvdScalarFilter_def]
  by_cases hz : z = 0
  · subst hz
    simp
  · have hcond : 0 < ‖z‖ ∧ tol ≤ ‖z‖ := ⟨norm_pos_iff.mpr hz, htol.trans (norm_nonneg z)⟩
    simp [hcond]

/-- Modulus of the scalar hard-truncation filter `tsvdScalarFilter tol z`. -/
theorem norm_tsvdScalarFilter (tol : ℝ) (z : ℂ) :
    ‖tsvdScalarFilter tol z‖ = if 0 < ‖z‖ ∧ tol ≤ ‖z‖ then ‖z‖⁻¹ else 0 := by
  rw [tsvdScalarFilter_def]
  split_ifs with h
  · exact norm_spectralPinv (norm_pos_iff.mp h.1)
  · exact norm_zero

/-- Discontinuity of TSVD hard truncation along the threshold circle: for $\mathrm{tol} > 0$,
`tsvdScalarFilter tol` is not continuous at any complex number $w$ with $|w| = \mathrm{tol}$. -/
theorem not_continuousAt_tsvdScalarFilter_of_norm_eq {tol : ℝ} (htol : 0 < tol) {w : ℂ}
    (hw : ‖w‖ = tol) : ¬ ContinuousAt (tsvdScalarFilter tol) w := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont tol⁻¹ (inv_pos.mpr htol)
  let r : ℝ := max (1 / 2) (1 - δ / (2 * tol))
  have hr_nonneg : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
  have hr_lt_one : r < 1 := max_lt (by norm_num) (sub_lt_self 1 (by positivity))
  have hsub_lt : (1 - r) * tol < δ := by
    have hle : 1 - δ / (2 * tol) ≤ r := le_max_right _ _
    have h1 : 1 - r ≤ δ / (2 * tol) := by linarith
    calc (1 - r) * tol ≤ (δ / (2 * tol)) * tol :=
          mul_le_mul_of_nonneg_right h1 htol.le
      _ = δ / 2 := by field_simp [htol.ne']
      _ < δ := half_lt_self hδ_pos
  let z : ℂ := (r : ℂ) * w
  have hz_norm : ‖z‖ = r * tol := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nonneg, hw]
  have hz_lt : ‖z‖ < tol := by
    rw [hz_norm]
    nlinarith
  have hdist : dist z w < δ := by
    have hzw : z - w = ((r - 1 : ℝ) : ℂ) * w := by
      dsimp only [z]
      push_cast
      ring
    rw [Complex.dist_eq, hzw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr_lt_one), neg_sub, hw]
    exact hsub_lt
  have hval_z : tsvdScalarFilter tol z = 0 := by
    have hnot : ¬ tol ≤ ‖z‖ := not_le.mpr hz_lt
    simp [tsvdScalarFilter_of_pos htol, hnot]
  have hval_w : tsvdScalarFilter tol w = w⁻¹ := by
    simp [tsvdScalarFilter_of_pos htol, hw.ge,
      spectralPinv_eq_inv (norm_pos_iff.mp (hw.symm ▸ htol))]
  have hlt := hδ hdist
  rw [hval_z, hval_w, dist_zero_left, norm_inv, hw] at hlt
  exact lt_irrefl _ hlt

/-- Threshold discontinuity of the TSVD scalar filter: for $\mathrm{tol} > 0$,
`tsvdScalarFilter tol` is not continuous at $(\mathrm{tol} : \mathbb{C})$. -/
theorem not_continuousAt_tsvdScalarFilter {tol : ℝ} (htol : 0 < tol) :
    ¬ ContinuousAt (tsvdScalarFilter tol) (tol : ℂ) := by
  refine not_continuousAt_tsvdScalarFilter_of_norm_eq htol ?_
  rw [Complex.norm_real, Real.norm_of_nonneg htol.le]

/-! ### Equivalence with Zeroth-Order Tikhonov Regularization -/

section TikhonovEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonal identity $|\Lambda|^2 + \alpha I = \mathrm{diag}(|\lambda_k|^2 + \alpha)$ for the
modulus matrix `spectralModDiag lam`. -/
theorem spectralModDiag_sq_add_smul_one (lam : n → ℂ) (α : ℝ) :
    ((spectralModDiag lam).map Complex.ofReal) ^ 2 + (α : ℂ) • 1 =
      diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)) := by
  rw [map_ofReal_spectralModDiag, sq, diagonal_mul_diagonal, smul_one_eq_diagonal, diagonal_add]
  refine congrArg diagonal (funext fun k ↦ ?_)
  rw [Complex.ofReal_add, Complex.ofReal_pow, sq]

/-- Spectral representation of the damped Gram matrix: if $G = T^{\mathrm{H}} \mathrm{diag}(\lambda)
T$ is diagonalized by a unitary matrix $T$, then
$G^{\mathrm{H}} G + \alpha I = T^{\mathrm{H}} \mathrm{diag}(|\lambda_k|^2 + \alpha) T$. -/
theorem IsDiagByUnitary.conjTranspose_mul_self_add_smul_one_eq {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) (α : ℝ) :
    Gᴴ * G + (α : ℂ) • 1 =
      Tᴴ * diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)) * T := by
  have hThT : Tᴴ * T = 1 :=
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp hG.mem_unitaryGroup).1
  have hscalar : (α : ℂ) • (1 : Matrix n n ℂ) = Tᴴ * diagonal (fun _ : n ↦ (α : ℂ)) * T := by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hThT]
  rw [hG.conjTranspose_mul_self.eq, hscalar, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  exact congrArg (fun d ↦ Tᴴ * diagonal d * T)
    (funext fun k ↦ (Complex.ofReal_add (‖lam k‖ ^ 2) α).symm)

/-- Whenever $G$ is diagonalized by a unitary matrix $T$ with spectral values $\lambda_k$, the
damped Gram matrix $G^{\mathrm{H}} G + \alpha I$ is diagonalized by $T$ with spectral values
$|\lambda_k|^2 + \alpha$. -/
theorem IsDiagByUnitary.isDiagByUnitary_conjTranspose_mul_self_add_smul_one {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) (α : ℝ) :
    IsDiagByUnitary (Gᴴ * G + (α : ℂ) • 1) T (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)) :=
  (isDiagByUnitary_iff _ _ _).mpr
    ⟨hG.mem_unitaryGroup, hG.conjTranspose_mul_self_add_smul_one_eq α⟩

private lemma inv_diagonal_norm_sq_add {lam : n → ℂ} {α : ℝ} (hα : 0 < α) :
    (diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)))⁻¹ =
      diagonal (fun k ↦ (((‖lam k‖ ^ 2 + α)⁻¹ : ℝ) : ℂ)) := by
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal]
  refine (congrArg diagonal (funext fun k ↦ ?_)).trans diagonal_one
  have hden : 0 < ‖lam k‖ ^ 2 + α := add_pos_of_nonneg_of_pos (sq_nonneg ‖lam k‖) hα
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hden.ne', Complex.ofReal_one]

/-- Spectral representation of the inverse damped Gram matrix for $\alpha > 0$:
$(G^{\mathrm{H}} G + \alpha I)^{-1} = T^{\mathrm{H}} \mathrm{diag}((|\lambda_k|^2 + \alpha)^{-1})
T$. -/
theorem IsDiagByUnitary.inv_conjTranspose_mul_self_add_smul_one_eq {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) :
    (Gᴴ * G + (α : ℂ) • 1)⁻¹ =
      Tᴴ * diagonal (fun k ↦ (((‖lam k‖ ^ 2 + α)⁻¹ : ℝ) : ℂ)) * T := by
  obtain ⟨hThT, hTT⟩ :=
    (mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp hG.mem_unitaryGroup
  refine inv_eq_left_inv ?_
  rw [hG.conjTranspose_mul_self_add_smul_one_eq α]
  calc (Tᴴ * diagonal (fun k ↦ (((‖lam k‖ ^ 2 + α)⁻¹ : ℝ) : ℂ)) * T) *
          (Tᴴ * diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)) * T)
      = Tᴴ * diagonal (fun k ↦ (((‖lam k‖ ^ 2 + α)⁻¹ : ℝ) : ℂ)) * (T * Tᴴ) *
          diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)) * T := by
          simp only [Matrix.mul_assoc]
    _ = Tᴴ * (diagonal (fun k ↦ (((‖lam k‖ ^ 2 + α)⁻¹ : ℝ) : ℂ)) *
          diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ))) * T := by
          rw [hTT, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = Tᴴ * 1 * T := by
          rw [diagonal_mul_diagonal]
          refine congrArg (fun M ↦ Tᴴ * M * T)
            ((congrArg diagonal (funext fun k ↦ ?_)).trans diagonal_one)
          have hden : 0 < ‖lam k‖ ^ 2 + α := add_pos_of_nonneg_of_pos (sq_nonneg ‖lam k‖) hα
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hden.ne', Complex.ofReal_one]
    _ = 1 := by rw [Matrix.mul_one, hThT]

/-- Conjugated diagonal-inverse form of $(G^{\mathrm{H}} G + \alpha I)^{-1}$ for $\alpha > 0$:
$(G^{\mathrm{H}} G + \alpha I)^{-1} = T^{\mathrm{H}} (|\Lambda|^2 + \alpha I)^{-1} T$. -/
theorem IsDiagByUnitary.inv_conjTranspose_mul_self_add_smul_one_eq_conj_inv {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) :
    (Gᴴ * G + (α : ℂ) • 1)⁻¹ =
      Tᴴ * (diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)))⁻¹ * T := by
  rw [inv_diagonal_norm_sq_add hα, hG.inv_conjTranspose_mul_self_add_smul_one_eq hα]

/-- Spectral factorization of the zeroth-order Tikhonov operator for $\alpha > 0$: if
$G = T^{\mathrm{H}} \Lambda T$ is unitarily diagonalized, then
$(G^{\mathrm{H}} G + \alpha I)^{-1} G^{\mathrm{H}} = T^{\mathrm{H}} (|\Lambda|^2 + \alpha I)^{-1}
\overline{\Lambda} T$. -/
theorem IsDiagByUnitary.tikhonovMatrix_eq_conj_inv_mul_star {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) :
    G.tikhonovMatrix α =
      Tᴴ * (diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)))⁻¹ * diagonal (star lam) * T := by
  have hTT : T * Tᴴ = 1 :=
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp hG.mem_unitaryGroup).2
  rw [tikhonovMatrix_def]
  change (Gᴴ * G + (α : ℂ) • 1)⁻¹ * Gᴴ = _
  rw [hG.inv_conjTranspose_mul_self_add_smul_one_eq_conj_inv hα, hG.conjTranspose.eq]
  calc (Tᴴ * (diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)))⁻¹ * T) *
          (Tᴴ * diagonal (star lam) * T)
      = Tᴴ * (diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)))⁻¹ * (T * Tᴴ) *
          diagonal (star lam) * T := by simp only [Matrix.mul_assoc]
    _ = Tᴴ * (diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)))⁻¹ *
          diagonal (star lam) * T := by rw [hTT, Matrix.mul_one]

/-- Exact operator equivalence between the spectral-domain pseudo-inverse and zeroth-order Tikhonov
regularization: for $G = T^{\mathrm{H}} \Lambda T$ and $\alpha > 0$,
$G_\alpha^\# = (G^{\mathrm{H}} G + \alpha I)^{-1} G^{\mathrm{H}}$. -/
theorem IsDiagByUnitary.spectralPseudoInv_eq_tikhonovMatrix {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) :
    spectralPseudoInv T lam α = G.tikhonovMatrix α := by
  rw [hG.tikhonovMatrix_eq_conj_inv_mul_star hα, inv_diagonal_norm_sq_add hα,
    spectralPseudoInv_def, spectralFilterDiag_def]
  have hmul : Tᴴ * diagonal (fun k ↦ (((‖lam k‖ ^ 2 + α)⁻¹ : ℝ) : ℂ)) * diagonal (star lam) * T =
      Tᴴ * (diagonal (fun k ↦ (((‖lam k‖ ^ 2 + α)⁻¹ : ℝ) : ℂ)) * diagonal (star lam)) * T := by
    simp only [Matrix.mul_assoc]
  rw [hmul, diagonal_mul_diagonal]
  refine congrArg (fun d ↦ Tᴴ * diagonal d * T) (funext fun k ↦ ?_)
  rw [spectralFilter_of_pos hα, Pi.star_apply, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

/-- Spectral vector formula for the zeroth-order Tikhonov regularized solution
$m_\alpha = (G^{\mathrm{H}} G + \alpha I)^{-1} G^{\mathrm{H}} d$ when $G = T^{\mathrm{H}} \Lambda T$
and $\alpha > 0$. -/
theorem IsDiagByUnitary.tikhonovMatrix_mulVec_eq {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) (d : n → ℂ) :
    G.tikhonovMatrix α *ᵥ d =
      (Tᴴ * (diagonal (fun k ↦ ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)))⁻¹ *
        diagonal (star lam) * T) *ᵥ d := by
  rw [hG.tikhonovMatrix_eq_conj_inv_mul_star hα]

/-- Numerical vector equivalence: for $G = T^{\mathrm{H}} \Lambda T$, $\alpha > 0$, and any data
vector $d \in \mathbb{C}^n$, the spectral-domain pseudo-inverse solution $G_\alpha^\# d$ equals the
zeroth-order Tikhonov solution $(G^{\mathrm{H}} G + \alpha I)^{-1} G^{\mathrm{H}} d$. -/
theorem IsDiagByUnitary.spectralPseudoInv_mulVec_eq_tikhonovMatrix {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) (d : n → ℂ) :
    spectralPseudoInv T lam α *ᵥ d = G.tikhonovMatrix α *ᵥ d := by
  rw [hG.spectralPseudoInv_eq_tikhonovMatrix hα]

/-- Three-stage transform-domain evaluation of the Tikhonov regularized solution: forward unitary
transform $T d$, diagonal spectral filtering by $Q_\alpha$, and inverse unitary transform
$T^{\mathrm{H}}$. -/
theorem IsDiagByUnitary.tikhonovMatrix_mulVec_eq_transform {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) (d : n → ℂ) :
    G.tikhonovMatrix α *ᵥ d = Tᴴ *ᵥ (spectralFilterDiag α lam *ᵥ (T *ᵥ d)) := by
  rw [← hG.spectralPseudoInv_mulVec_eq_tikhonovMatrix hα d,
    ← mulVec_spectralPseudoInv_transform hG.mem_unitaryGroup lam α d,
    conjTranspose_mulVec_transform_spectralPseudoInv hG.mem_unitaryGroup lam α d]

/-- Componentwise transform-domain identity for the Tikhonov solution: for $\alpha > 0$, the $k$-th
transform component $(T (G.\mathrm{tikhonovMatrix}\;\alpha\;d))_k$ equals
$(\overline{\lambda_k} / (|\lambda_k|^2 + \alpha)) (T d)_k$. -/
theorem IsDiagByUnitary.mulVec_tikhonovMatrix_transform_apply {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) (d : n → ℂ) (k : n) :
    (T *ᵥ (G.tikhonovMatrix α *ᵥ d)) k =
      (star (lam k) / ((‖lam k‖ ^ 2 + α : ℝ) : ℂ)) * (T *ᵥ d) k := by
  rw [← hG.spectralPseudoInv_mulVec_eq_tikhonovMatrix hα d,
    mulVec_spectralPseudoInv_transform_apply hG.mem_unitaryGroup lam hα d k]

/-- Representation invariance of `Papers.arxiv_2607_26951.spectralPseudoInv`: if $(T_1, \lambda_1)$
and $(T_2, \lambda_2)$ are any two unitary diagonalizations of the same matrix $G$, then for every
$\alpha > 0$ they induce the exact same pseudo-inverse operator $G_\alpha^\#$. -/
theorem spectralPseudoInv_eq_of_isDiagByUnitary {G T₁ T₂ : Matrix n n ℂ} {lam₁ lam₂ : n → ℂ}
    (hG₁ : IsDiagByUnitary G T₁ lam₁) (hG₂ : IsDiagByUnitary G T₂ lam₂) {α : ℝ} (hα : 0 < α) :
    spectralPseudoInv T₁ lam₁ α = spectralPseudoInv T₂ lam₂ α :=
  (hG₁.spectralPseudoInv_eq_tikhonovMatrix hα).trans
    (hG₂.spectralPseudoInv_eq_tikhonovMatrix hα).symm

/-- First-order normal-equation stationarity of the spectral-domain regularized solution
$m_\alpha = G_\alpha^\# d$ on `EuclideanSpace ℂ n` for $\alpha > 0$:
$G^{\mathrm{H}} (G m_\alpha - d) + \alpha m_\alpha = 0$. -/
theorem IsDiagByUnitary.spectralPseudoInv_stationary_eq {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) (d : EuclideanSpace ℂ n) :
    let m_α := (spectralPseudoInv T lam α).toEuclideanLin d
    Gᴴ.toEuclideanLin (G.toEuclideanLin m_α - d) + (α : ℂ) • m_α = 0 := by
  dsimp only
  rw [hG.spectralPseudoInv_eq_tikhonovMatrix hα]
  exact tikhonovMatrix_stationary_eq G d hα

/-- Exact quadratic excess of the Tikhonov objective around the spectral-domain pseudo-inverse
solution $m_\alpha = G_\alpha^\# d$ for $\alpha > 0$:
$\|G m - d\|_2^2 + \alpha \|m\|_2^2 - (\|G m_\alpha - d\|_2^2 + \alpha \|m_\alpha\|_2^2)
= \|G (m - m_\alpha)\|_2^2 + \alpha \|m - m_\alpha\|_2^2$. -/
theorem IsDiagByUnitary.tikhonovObjective_sub_spectralPseudoInv {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α)
    (d m : EuclideanSpace ℂ n) :
    let m_α := (spectralPseudoInv T lam α).toEuclideanLin d
    G.tikhonovObjective d α m - G.tikhonovObjective d α m_α =
      ‖G.toEuclideanLin (m - m_α)‖ ^ 2 + α * ‖m - m_α‖ ^ 2 := by
  dsimp only
  rw [hG.spectralPseudoInv_eq_tikhonovMatrix hα]
  exact tikhonovObjective_sub_tikhonovMatrix G d hα m

/-- Global variational optimality of the spectral-domain pseudo-inverse: for $G = T^{\mathrm{H}}
\Lambda T$ and $\alpha > 0$, $m_\alpha = G_\alpha^\# d$ minimizes the Tikhonov objective
$\|G m - d\|_2^2 + \alpha \|m\|_2^2$ over all $m \in \mathbb{C}^n$. -/
theorem IsDiagByUnitary.isLeast_tikhonovObjective_spectralPseudoInv {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α)
    (d : EuclideanSpace ℂ n) :
    IsLeast (Set.range (G.tikhonovObjective d α))
      (G.tikhonovObjective d α ((spectralPseudoInv T lam α).toEuclideanLin d)) := by
  rw [hG.spectralPseudoInv_eq_tikhonovMatrix hα]
  exact isLeast_tikhonovObjective G d hα

/-- Unique global minimization of the Tikhonov objective by the spectral-domain pseudo-inverse: for
$G = T^{\mathrm{H}} \Lambda T$ and $\alpha > 0$, a model vector $m$ attains the minimum Tikhonov
objective value if and only if $m = G_\alpha^\# d$. -/
theorem IsDiagByUnitary.tikhonovObjective_eq_spectralPseudoInv_iff {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α)
    (d m : EuclideanSpace ℂ n) :
    G.tikhonovObjective d α m =
      G.tikhonovObjective d α ((spectralPseudoInv T lam α).toEuclideanLin d) ↔
      m = (spectralPseudoInv T lam α).toEuclideanLin d := by
  rw [hG.spectralPseudoInv_eq_tikhonovMatrix hα]
  exact tikhonovObjective_eq_iff G d hα m

/-- Damping norm monotonicity for the spectral-domain pseudo-inverse: for $0 < \alpha \le \beta$,
$\|G_\beta^\# d\|_2 \le \|G_\alpha^\# d\|_2$. -/
theorem IsDiagByUnitary.norm_spectralPseudoInv_toEuclideanLin_anti {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α β : ℝ} (hα : 0 < α) (hle : α ≤ β)
    (d : EuclideanSpace ℂ n) :
    ‖(spectralPseudoInv T lam β).toEuclideanLin d‖ ≤
      ‖(spectralPseudoInv T lam α).toEuclideanLin d‖ := by
  rw [hG.spectralPseudoInv_eq_tikhonovMatrix (hα.trans_le hle),
    hG.spectralPseudoInv_eq_tikhonovMatrix hα]
  exact norm_tikhonovMatrix_toEuclideanLin_anti G d hα hle

/-- Norm shrinkage relative to the exact Moore--Penrose solution: for $G = T^{\mathrm{H}} \Lambda T$
and $\alpha > 0$, $\|G_\alpha^\# d\|_2 \le \|G^+ d\|_2$. -/
theorem IsDiagByUnitary.norm_spectralPseudoInv_toEuclideanLin_le_pinv {G T : Matrix n n ℂ}
    {lam : n → ℂ} (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α)
    (d : EuclideanSpace ℂ n) :
    ‖(spectralPseudoInv T lam α).toEuclideanLin d‖ ≤ ‖G.pinv.toEuclideanLin d‖ := by
  rw [hG.spectralPseudoInv_eq_tikhonovMatrix hα]
  exact norm_tikhonovMatrix_toEuclideanLin_le_pinv G d hα

end TikhonovEquivalence

/-! ### Spectral Resolution and TSVD Hard-Truncation Representation -/

section TSVDComparison

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral resolution operator of the spectral-domain pseudo-inverse: for $G = T^{\mathrm{H}}
\Lambda T$ and $\alpha > 0$, $G_\alpha^\# G = T^{\mathrm{H}} \mathrm{diag}(|\lambda_k|^2 /
(|\lambda_k|^2 + \alpha)) T$ attenuates each spectral mode smoothly by $|\lambda_k|^2 /
(|\lambda_k|^2 + \alpha)$. -/
theorem IsDiagByUnitary.spectralPseudoInv_mul_self_eq {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) {α : ℝ} (hα : 0 < α) :
    spectralPseudoInv T lam α * G =
      Tᴴ * diagonal (fun k ↦ ((‖lam k‖ ^ 2 / (‖lam k‖ ^ 2 + α) : ℝ) : ℂ)) * T := by
  have hprod := (isDiagByUnitary_spectralPseudoInv hG.mem_unitaryGroup lam α).mul_same hG
  rw [hprod.eq]
  exact congrArg (fun d ↦ Tᴴ * diagonal d * T)
    (funext fun k ↦ spectralFilter_mul_self_eq hα (lam k))

private lemma analytic_svd_isometries {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) :
    (analyticLeftUnitary T lam)ᴴ * analyticLeftUnitary T lam = 1 ∧
      (analyticRightUnitary T)ᴴ * analyticRightUnitary T = 1 :=
  ⟨((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose _).mp
      hG.isUnorderedSVD_analytic.left_mem_unitaryGroup).1,
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose _).mp
      hG.isUnorderedSVD_analytic.right_mem_unitaryGroup).1⟩

/-- Spectral representation of the right-singular TSVD projector `G.truncSvdProj tol` for a matrix
$G = T^{\mathrm{H}} \Lambda T$ diagonalized by a unitary matrix $T$: it projects onto transform
modes satisfying $|\lambda_k| > 0$ and $|\lambda_k| \ge \mathrm{tol}$. -/
theorem IsDiagByUnitary.truncSvdProj_eq {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) (tol : ℝ) :
    G.truncSvdProj tol =
      Tᴴ * diagonal (fun k ↦ if 0 < ‖lam k‖ ∧ tol ≤ ‖lam k‖ then (1 : ℂ) else 0) * T := by
  obtain ⟨hU, hV⟩ := analytic_svd_isometries hG
  have hEq : G = analyticLeftUnitary T lam *
      diagonal (fun k ↦ RCLike.ofReal ‖lam k‖) * (analyticRightUnitary T)ᴴ :=
    hG.isUnorderedSVD_analytic.eq
  rw [truncSvdProj_eq_of_svd (σ := fun k ↦ ‖lam k‖) hEq hU hV (fun k ↦ norm_nonneg (lam k)) tol,
    conjTranspose_analyticRightUnitary, analyticRightUnitary_def]

/-- Spectral representation of the tolerance-truncated operator `G.truncSvdTol tol` for a matrix
$G = T^{\mathrm{H}} \Lambda T$ diagonalized by a unitary matrix $T$: it retains spectral values
$\lambda_k$ with $|\lambda_k| > 0$ and $|\lambda_k| \ge \mathrm{tol}$ and sets smaller modes to
zero. -/
theorem IsDiagByUnitary.truncSvdTol_eq {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) (tol : ℝ) :
    G.truncSvdTol tol =
      Tᴴ * diagonal (fun k ↦ if 0 < ‖lam k‖ ∧ tol ≤ ‖lam k‖ then lam k else 0) * T := by
  obtain ⟨hU, hV⟩ := analytic_svd_isometries hG
  have hEq : G = analyticLeftUnitary T lam *
      diagonal (fun k ↦ RCLike.ofReal ‖lam k‖) * (analyticRightUnitary T)ᴴ :=
    hG.isUnorderedSVD_analytic.eq
  rw [truncSvdTol_eq_of_svd (σ := fun k ↦ ‖lam k‖) hEq hU hV (fun k ↦ norm_nonneg (lam k)) tol,
    analyticLeftUnitary_def, conjTranspose_analyticRightUnitary,
    Matrix.mul_assoc Tᴴ (spectralPhaseDiag lam), spectralPhaseDiag_def, diagonal_mul_diagonal]
  refine congrArg (fun d ↦ Tᴴ * diagonal d * T) (funext fun k ↦ ?_)
  split_ifs
  · exact spectralPhase_mul_norm (lam k)
  · exact mul_zero (spectralPhase (lam k))

/-- Spectral representation of the tolerance-truncated SVD pseudoinverse `G.truncSvdPinv tol` for
any matrix $G = T^{\mathrm{H}} \Lambda T$ diagonalized by a unitary matrix $T$ and any tolerance
`tol : ℝ`: `G.truncSvdPinv tol` acts in the transform domain by `tsvdScalarFilter tol`. -/
theorem IsDiagByUnitary.truncSvdPinv_eq {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) (tol : ℝ) :
    G.truncSvdPinv tol =
      Tᴴ * diagonal (fun k ↦ tsvdScalarFilter tol (lam k)) * T := by
  obtain ⟨hU, hV⟩ := analytic_svd_isometries hG
  have hEq : G = analyticLeftUnitary T lam *
      diagonal (fun k ↦ RCLike.ofReal ‖lam k‖) * (analyticRightUnitary T)ᴴ :=
    hG.isUnorderedSVD_analytic.eq
  rw [truncSvdPinv_eq_of_svd (σ := fun k ↦ ‖lam k‖) hEq hU hV (fun k ↦ norm_nonneg (lam k)) tol,
    analyticRightUnitary_def, analyticLeftUnitary_def, conjTranspose_mul,
    conjTranspose_conjTranspose, spectralPhaseDiag_def, diagonal_conjTranspose]
  calc Tᴴ * diagonal (fun k ↦ if 0 < ‖lam k‖ ∧ tol ≤ ‖lam k‖ then ((‖lam k‖)⁻¹ : ℂ) else 0) *
          (diagonal (star fun k ↦ spectralPhase (lam k)) * T)
      = Tᴴ * (diagonal (fun k ↦ if 0 < ‖lam k‖ ∧ tol ≤ ‖lam k‖ then ((‖lam k‖)⁻¹ : ℂ) else 0) *
          diagonal (star fun k ↦ spectralPhase (lam k))) * T := by
          simp only [Matrix.mul_assoc]
    _ = Tᴴ * diagonal (fun k ↦ tsvdScalarFilter tol (lam k)) * T := by
          rw [diagonal_mul_diagonal]
          refine congrArg (fun d ↦ Tᴴ * diagonal d * T) (funext fun k ↦ ?_)
          rw [Pi.star_apply, tsvdScalarFilter_def]
          split_ifs with h
          · exact inv_norm_mul_star_spectralPhase (norm_pos_iff.mp h.1)
          · exact zero_mul _

/-- Whenever $G$ is diagonalized by a unitary matrix $T$ with spectral values $\lambda_k$, its
tolerance-truncated SVD pseudoinverse `G.truncSvdPinv tol` is diagonalized by $T$ with spectral
values `tsvdScalarFilter tol (lam k)`. -/
theorem IsDiagByUnitary.isDiagByUnitary_truncSvdPinv {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) (tol : ℝ) :
    IsDiagByUnitary (G.truncSvdPinv tol) T (fun k ↦ tsvdScalarFilter tol (lam k)) :=
  (isDiagByUnitary_iff _ _ _).mpr ⟨hG.mem_unitaryGroup, hG.truncSvdPinv_eq tol⟩

/-- Componentwise transform-domain formula for the TSVD regularized solution
$m_{\mathrm{tol}} = (G.\mathrm{truncSvdPinv}\;\mathrm{tol})\,d$: the $k$-th transform component
scales $(T d)_k$ by the hard-truncation factor `tsvdScalarFilter tol (lam k)`. -/
theorem IsDiagByUnitary.mulVec_truncSvdPinv_transform_apply {G T : Matrix n n ℂ} {lam : n → ℂ}
    (hG : IsDiagByUnitary G T lam) (tol : ℝ) (d : n → ℂ) (k : n) :
    (T *ᵥ (G.truncSvdPinv tol *ᵥ d)) k =
      tsvdScalarFilter tol (lam k) * (T *ᵥ d) k := by
  have hTT : T * Tᴴ = 1 :=
    ((mem_unitaryGroup_iff_conjTranspose_mul_and_mul_conjTranspose T).mp hG.mem_unitaryGroup).2
  have hvec : T *ᵥ (G.truncSvdPinv tol *ᵥ d) =
      diagonal (fun j ↦ tsvdScalarFilter tol (lam j)) *ᵥ (T *ᵥ d) := by
    rw [hG.truncSvdPinv_eq tol, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTT,
      Matrix.one_mul, ← mulVec_mulVec]
  rw [hvec, mulVec_diagonal]

end TSVDComparison

end Papers.arxiv_2607_26951
