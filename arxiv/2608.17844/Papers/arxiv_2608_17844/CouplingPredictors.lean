module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Hultin, Lucas Åkerstedt, B. L. G.
   Jonsson, "Investigation of the Asymptotic Properties of Active Impedance in Large Finite
   Array Antennas", arXiv:2608.17844 (v2), https://arxiv.org/abs/2608.17844v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17844.MultilevelToeplitz
public import Papers.arxiv_2608_17844.PortCouplingFourier
public import Papers.arxiv_2608_17844.Preconditioner

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Scattering-to-Impedance Perturbation Theory and Active Impedance Predictors

This module formalizes the scattering-to-impedance Cayley conversion, strict $\ell_2$-passivity and
Neumann series expansion, strong/weak coupling resolvent factorizations, exact quadratic remainder
and Lipschitz perturbation bounds for $Z_p$ and center-element active impedance $Z_{a,c}$, the
scattering-based predictor $\xi_S$, counterexamples and sharp repairs for near-field $\ell_2$-norm
monotonicity and `eq:ZAexp`, and a joint non-vacuity witness on a $3 \times 3$ planar regular array
with finite margin from Section II-E and Appendix B (`app:scaling`) of Hultin, Åkerstedt, and
Jonsson (`arXiv:2608.17844v2`).

## Main declarations

- `Papers.arxiv_2608_17844.passiveImpedanceOfScattering`,
  `Papers.arxiv_2608_17844.opNorm_lt_one_iff_forall_norm_lt`,
  `Papers.arxiv_2608_17844.inv_one_sub_eq_tsum_pow`,
  `Papers.arxiv_2608_17844.inv_one_sub_add_eq_mul_inv`:
  Cayley scattering-to-impedance conversion, strict $\ell_2$-contractivity characterization,
  Neumann series, and strong/weak coupling resolvent factorization.
- `Papers.arxiv_2608_17844.passiveImpedance_sub_zetaL_quadratic_remainder`,
  `Papers.arxiv_2608_17844.norm_passiveImpedance_sub_zetaL_le`,
  `Papers.arxiv_2608_17844.norm_activeImpedance_center_sub_zetaL_le`,
  `Papers.arxiv_2608_17844.xiSPredictor`,
  `Papers.arxiv_2608_17844.norm_xiSPredictor_sub_zetaL_entry_le`:
  exact quadratic remainder, $Z_p$ and $Z_{a,c}$ perturbation bounds, and $\xi_S$ predictor.
- `Papers.arxiv_2608_17844.exists_isSymm_toeplitz_opNorm_lt_one_nearField_not_isUnit`,
  `Papers.arxiv_2608_17844.opNorm_nearField_lt_one_of_opNorm_add_lt_one`,
  `Papers.arxiv_2608_17844.exists_boresight_activeImpedance_not_le_mul_norm_mulVec`,
  `Papers.arxiv_2608_17844.exists_planar3x3_mom_and_scattering_model`:
  counterexamples and sharp repairs for near-field $\ell_2$-norm monotonicity and `eq:ZAexp`, plus
  joint intended-domain non-vacuity on a $3 \times 3$ planar array with margin.

## Source correspondence

- `eq:S2Z`, `eq:predS` (`bare_jrnl.tex:355-358, 368-371`, Section II-E) and
  `eq:neumann`, `eq:Sexp`, `eq:ZAexp` (`bare_jrnl.tex:676-702`, Appendix B `app:scaling`,
  `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.passiveImpedanceOfScattering`,
  `Papers.arxiv_2608_17844.scattering_eq_cayley_passiveImpedance`,
  `Papers.arxiv_2608_17844.opNorm_lt_one_iff_forall_norm_lt`,
  `Papers.arxiv_2608_17844.inv_one_sub_eq_tsum_pow`,
  `Papers.arxiv_2608_17844.inv_one_sub_add_eq_mul_inv`,
  `Papers.arxiv_2608_17844.passiveImpedance_sub_zetaL_quadratic_remainder`,
  `Papers.arxiv_2608_17844.norm_passiveImpedance_sub_zetaL_le`,
  `Papers.arxiv_2608_17844.exists_isSymm_toeplitz_opNorm_lt_one_nearField_not_isUnit`,
  `Papers.arxiv_2608_17844.opNorm_nearField_lt_one_of_opNorm_add_lt_one`,
  `Papers.arxiv_2608_17844.exists_boresight_activeImpedance_not_le_mul_norm_mulVec`,
  `Papers.arxiv_2608_17844.norm_activeImpedance_center_sub_zetaL_le`,
  `Papers.arxiv_2608_17844.xiSPredictor`,
  `Papers.arxiv_2608_17844.norm_xiSPredictor_sub_zetaL_entry_le`.

## Formalization notes

- In Appendix B `app:scaling` (`bare_jrnl.tex:702`), the prose asserts that
  $\|S\|_2 < 1 \implies \|S_L\|_2 < 1$ and hence $\mathbb{I} - S_L$ is invertible; banded
  near-field truncation of a passive symmetric Toeplitz scattering matrix can increase the
  $\ell_2$ operator norm above $1$ and make $\mathbb{I} - S_L$ singular
  (`exists_isSymm_toeplitz_opNorm_lt_one_nearField_not_isUnit`), while invertibility holds under
  either the explicit coercivity hypothesis of `bare_jrnl.tex:697` or the small-tail condition
  $\|S\|_2 + \|S_W\|_2 < 1$ (`opNorm_nearField_lt_one_of_opNorm_add_lt_one`); see
  `Papers/arxiv_2608_17844/README.md`.
- In `eq:ZAexp` (`bare_jrnl.tex:698-701`, Appendix B `app:scaling`), the right-hand side writes
  $G_3 \|\hat{e}_c^{\mathrm{T}} I_{p,c}^{-1} S_W I_p\|_2$ in place of
  $G_3 \|S_W (\mathbb{I} - S_L)^{-1} I_p\|_2$ (or $(G_3 / G_2) \|S_W\|_2 \|I_p\|_2$, where $G_3$
  in `norm_activeImpedance_center_sub_zetaL_le` absorbs $|I_{p,c}|^{-1}$); see
  `exists_boresight_activeImpedance_not_le_mul_norm_mulVec`,
  `norm_activeImpedance_center_sub_zetaL_le`, and `Papers/arxiv_2608_17844/README.md`.
-/

public section

namespace Papers.arxiv_2608_17844

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### Scattering-to-Impedance Cayley Transform, Neumann Series, and Perturbation Bounds -/

/-- Passive impedance matrix $Z_p = Z_0 (\mathbb{I} + S)(\mathbb{I} - S)^{-1}$ associated with
scattering matrix $S$ at reference port impedance $Z_0$ (`eq:S2Z`, `bare_jrnl.tex:355-358`). -/
def passiveImpedanceOfScattering {n : Type*} [Fintype n] [DecidableEq n]
    (Z_0 : ℝ) (S : Matrix n n ℂ) : Matrix n n ℂ :=
  (Z_0 : ℂ) • ((1 + S) * (1 - S)⁻¹)

theorem passiveImpedanceOfScattering_def {n : Type*} [Fintype n] [DecidableEq n]
    (Z_0 : ℝ) (S : Matrix n n ℂ) :
    passiveImpedanceOfScattering Z_0 S = (Z_0 : ℂ) • ((1 + S) * (1 - S)⁻¹) := by
  rfl

/-- Inverse Cayley relation $S = (Z_p - Z_0 \mathbb{I})(Z_p + Z_0 \mathbb{I})^{-1}$ for $Z_0 \ne 0$
and nonsingular $\mathbb{I} - S$. -/
theorem scattering_eq_cayley_passiveImpedance {n : Type*} [Fintype n] [DecidableEq n]
    {Z_0 : ℝ} (hZ0 : Z_0 ≠ 0) {S : Matrix n n ℂ} (hS : IsUnit (1 - S)) :
    let Z_p := passiveImpedanceOfScattering Z_0 S
    IsUnit (Z_p + (Z_0 : ℂ) • (1 : Matrix n n ℂ)) ∧
      (Z_p - (Z_0 : ℂ) • (1 : Matrix n n ℂ)) *
        (Z_p + (Z_0 : ℂ) • (1 : Matrix n n ℂ))⁻¹ = S := by
  intro Z_p
  have hdet := (Matrix.isUnit_iff_isUnit_det (1 - S)).mp hS
  have h2Z0 : (2 * (Z_0 : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hZ0)
  have hsum_eq : Z_p + (Z_0 : ℂ) • (1 : Matrix n n ℂ) = (2 * (Z_0 : ℂ)) • (1 - S)⁻¹ := by
    have h1 : (1 : Matrix n n ℂ) = (1 - S) * (1 - S)⁻¹ :=
      (Matrix.mul_nonsing_inv (1 - S) hdet).symm
    calc
      Z_p + (Z_0 : ℂ) • (1 : Matrix n n ℂ)
          = (Z_0 : ℂ) • ((1 + S) * (1 - S)⁻¹ + (1 - S) * (1 - S)⁻¹) := by
            rw [show Z_p = passiveImpedanceOfScattering Z_0 S from rfl,
              passiveImpedanceOfScattering_def, ← h1, smul_add]
      _ = (Z_0 : ℂ) • (((1 + S) + (1 - S)) * (1 - S)⁻¹) := by rw [← Matrix.add_mul]
      _ = (2 * (Z_0 : ℂ)) • (1 - S)⁻¹ := by
            have htwo : (1 + S) + (1 - S) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
              ext i j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
              ring
            rw [htwo, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]
  have hdiff_eq : Z_p - (Z_0 : ℂ) • (1 : Matrix n n ℂ) = (2 * (Z_0 : ℂ)) • (S * (1 - S)⁻¹) := by
    have h1 : (1 : Matrix n n ℂ) = (1 - S) * (1 - S)⁻¹ :=
      (Matrix.mul_nonsing_inv (1 - S) hdet).symm
    calc
      Z_p - (Z_0 : ℂ) • (1 : Matrix n n ℂ)
          = (Z_0 : ℂ) • ((1 + S) * (1 - S)⁻¹ - (1 - S) * (1 - S)⁻¹) := by
            rw [show Z_p = passiveImpedanceOfScattering Z_0 S from rfl,
              passiveImpedanceOfScattering_def, ← h1, smul_sub]
      _ = (Z_0 : ℂ) • (((1 + S) - (1 - S)) * (1 - S)⁻¹) := by rw [← Matrix.sub_mul]
      _ = (2 * (Z_0 : ℂ)) • (S * (1 - S)⁻¹) := by
            have htwo : (1 + S) - (1 - S) = (2 : ℂ) • S := by
              ext i j
              simp
              ring
            rw [htwo, Matrix.smul_mul, smul_smul, mul_comm]
  have hinv_cand :
      ((2 * (Z_0 : ℂ)) • (1 - S)⁻¹) * ((2 * (Z_0 : ℂ))⁻¹ • (1 - S)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h2Z0, one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  have hinv_left :
      ((2 * (Z_0 : ℂ))⁻¹ • (1 - S)) * ((2 * (Z_0 : ℂ)) • (1 - S)⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h2Z0, one_smul,
      Matrix.mul_nonsing_inv _ hdet]
  have hunit : IsUnit (Z_p + (Z_0 : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [hsum_eq]
    exact ⟨⟨_, _, hinv_cand, hinv_left⟩, rfl⟩
  refine ⟨hunit, ?_⟩
  have hsum_inv : (Z_p + (Z_0 : ℂ) • (1 : Matrix n n ℂ))⁻¹ = (2 * (Z_0 : ℂ))⁻¹ • (1 - S) := by
    rw [hsum_eq]
    exact Matrix.inv_eq_right_inv hinv_cand
  rw [hdiff_eq, hsum_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h2Z0,
    one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Strict $\ell_2$-passivity $\|S u\|_2 < \|u\|_2$ for all nonzero port excitations $u \ne 0$ is
equivalent on finite-dimensional port spaces to $\|S\|_2 < 1$ (`bare_jrnl.tex:676, 702`,
Appendix B `app:scaling`). -/
theorem opNorm_lt_one_iff_forall_norm_lt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (S : Matrix n n ℂ) :
    (∀ u : EuclideanSpace ℂ n, u ≠ 0 → ‖S.toEuclideanLin u‖ < ‖u‖) ↔ ‖S‖ < 1 := by
  constructor
  · intro h
    obtain ⟨v, hv1, _, hvS⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self S
    have hv_ne : v ≠ 0 := by
      intro hv0
      simp [hv0] at hv1
    rw [← hvS, ← hv1]
    exact h v hv_ne
  · intro hS u hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    calc
      ‖S.toEuclideanLin u‖ ≤ ‖S‖ * ‖u‖ := Matrix.norm_toEuclideanLin_le S u
      _ < 1 * ‖u‖ := mul_lt_mul_of_pos_right hS hu_pos
      _ = ‖u‖ := one_mul _

/-- Neumann series expansion $(\mathbb{I} - S)^{-1} = \sum_{k=0}^{\infty} S^k$ and resolvent norm
bound $\|(\mathbb{I} - S)^{-1}\|_2 \le (1 - \|S\|_2)^{-1}$ for $\|S\|_2 < 1$ (`eq:neumann`,
`bare_jrnl.tex:676-680`, Appendix B `app:scaling`). -/
theorem inv_one_sub_eq_tsum_pow {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : ‖S‖ < 1) :
    IsUnit (1 - S) ∧ Summable (fun k : ℕ ↦ S ^ k) ∧
      (1 - S)⁻¹ = ∑' k : ℕ, S ^ k ∧ ‖(1 - S)⁻¹‖ ≤ (1 - ‖S‖)⁻¹ := by
  have hunit : IsUnit (1 - S) := isUnit_one_sub_of_norm_lt_one hS
  have hsum : Summable (fun k : ℕ ↦ S ^ k) := summable_geometric_of_norm_lt_one hS
  have hmul : (1 - S) * ∑' k : ℕ, S ^ k = 1 := mul_neg_geom_series S hS
  have hinv : (1 - S)⁻¹ = ∑' k : ℕ, S ^ k := Matrix.inv_eq_right_inv hmul
  have hdet := (Matrix.isUnit_iff_isUnit_det (1 - S)).mp hunit
  have hpos : 0 < 1 - ‖S‖ := sub_pos.mpr hS
  have hnorm : ‖(1 - S)⁻¹‖ ≤ (1 - ‖S‖)⁻¹ := by
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (inv_nonneg.mpr hpos.le) fun x ↦ ?_
    let y : EuclideanSpace ℂ n := (1 - S)⁻¹.toEuclideanLin x
    have hxy : (1 - S).toEuclideanLin y = x := by
      simp only [y, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hdet,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    have hsub : y - S.toEuclideanLin y = x := by
      simpa [Matrix.toEuclideanLin, LinearMap.sub_apply] using hxy
    have htri : ‖y‖ - ‖S‖ * ‖y‖ ≤ ‖x‖ := by
      have h1 : ‖y‖ - ‖S.toEuclideanLin y‖ ≤ ‖y - S.toEuclideanLin y‖ := norm_sub_norm_le _ _
      have h2 : ‖S.toEuclideanLin y‖ ≤ ‖S‖ * ‖y‖ := Matrix.norm_toEuclideanLin_le S y
      rw [hsub] at h1
      linarith
    have hmul_le : (1 - ‖S‖) * ‖y‖ ≤ ‖x‖ := by linarith
    calc
      ‖(1 - S)⁻¹.toEuclideanLin x‖ = ‖y‖ := rfl
      _ ≤ (1 - ‖S‖)⁻¹ * ((1 - ‖S‖) * ‖y‖) := by
            rw [inv_mul_cancel_left₀ hpos.ne']
      _ ≤ (1 - ‖S‖)⁻¹ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hpos.le)
  exact ⟨hunit, hsum, hinv, hnorm⟩

/-! ### Strong/Weak Coupling Resolvent Expansion and Perturbation Bounds -/

/-- Resolvent factorization $(\mathbb{I} - (S_L + S_W))^{-1} =
(\mathbb{I} - S_L)^{-1} (\mathbb{I} - S_W (\mathbb{I} - S_L)^{-1})^{-1}$ for strong/weak coupling
decompositions $S = S_L + S_W$ (`eq:Sexp`, `bare_jrnl.tex:682-687`, Appendix B `app:scaling`). -/
theorem inv_one_sub_add_eq_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {S_L S_W : Matrix n n ℂ}
    (hL : IsUnit (1 - S_L)) (hS : IsUnit (1 - (S_L + S_W))) :
    IsUnit (1 - S_W * (1 - S_L)⁻¹) ∧
      (1 - (S_L + S_W))⁻¹ = (1 - S_L)⁻¹ * (1 - S_W * (1 - S_L)⁻¹)⁻¹ := by
  have hdetL := (Matrix.isUnit_iff_isUnit_det (1 - S_L)).mp hL
  have hdetS := (Matrix.isUnit_iff_isUnit_det (1 - (S_L + S_W))).mp hS
  have hfac : (1 - S_W * (1 - S_L)⁻¹) * (1 - S_L) = 1 - (S_L + S_W) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetL,
      Matrix.mul_one, sub_sub]
  have hunitW : IsUnit (1 - S_W * (1 - S_L)⁻¹) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_of_mul_isUnit_left (y := (1 - S_L).det) ?_
    rwa [← Matrix.det_mul, hfac]
  have hdetW := (Matrix.isUnit_iff_isUnit_det (1 - S_W * (1 - S_L)⁻¹)).mp hunitW
  refine ⟨hunitW, Matrix.inv_eq_right_inv ?_⟩
  rw [← hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - S_L),
    Matrix.mul_nonsing_inv _ hdetL, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdetW]

/-- Normalized strong-coupling impedance factor
$\zeta_L = (\mathbb{I} + S_L)(\mathbb{I} - S_L)^{-1}$ (`bare_jrnl.tex:689-697`,
Appendix B `app:scaling`). -/
def zetaL {n : Type*} [Fintype n] [DecidableEq n] (S_L : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 + S_L) * (1 - S_L)⁻¹

theorem zetaL_def {n : Type*} [Fintype n] [DecidableEq n] (S_L : Matrix n n ℂ) :
    zetaL S_L = (1 + S_L) * (1 - S_L)⁻¹ := by
  rfl

private lemma one_add_zetaL {n : Type*} [Fintype n] [DecidableEq n]
    {S_L : Matrix n n ℂ} (hL : IsUnit (1 - S_L)) :
    1 + zetaL S_L = (2 : ℂ) • (1 - S_L)⁻¹ := by
  have hdetL := (Matrix.isUnit_iff_isUnit_det (1 - S_L)).mp hL
  have h1 : (1 : Matrix n n ℂ) = (1 - S_L) * (1 - S_L)⁻¹ :=
    (Matrix.mul_nonsing_inv (1 - S_L) hdetL).symm
  calc
    1 + zetaL S_L
        = (1 - S_L) * (1 - S_L)⁻¹ + (1 + S_L) * (1 - S_L)⁻¹ := by
          rw [zetaL, ← h1]
    _ = ((1 - S_L) + (1 + S_L)) * (1 - S_L)⁻¹ := (Matrix.add_mul _ _ _).symm
    _ = (2 : ℂ) • (1 - S_L)⁻¹ := by
          have htwo : (1 - S_L) + (1 + S_L) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [htwo, Matrix.smul_mul, Matrix.one_mul]

private lemma passiveImpedance_sub_zetaL_exact {n : Type*} [Fintype n] [DecidableEq n]
    (Z_0 : ℝ) {S_L S_W : Matrix n n ℂ}
    (hL : IsUnit (1 - S_L)) (hS : IsUnit (1 - (S_L + S_W))) :
    passiveImpedanceOfScattering Z_0 (S_L + S_W) - (Z_0 : ℂ) • zetaL S_L =
      (2 * (Z_0 : ℂ)) • ((1 - (S_L + S_W))⁻¹ * S_W * (1 - S_L)⁻¹) := by
  have hdetL := (Matrix.isUnit_iff_isUnit_det (1 - S_L)).mp hL
  have hdetS := (Matrix.isUnit_iff_isUnit_det (1 - (S_L + S_W))).mp hS
  have hcayley_S :
      (1 + (S_L + S_W)) * (1 - (S_L + S_W))⁻¹ = (2 : ℂ) • (1 - (S_L + S_W))⁻¹ - 1 := by
    have h1 : (1 : Matrix n n ℂ) = (1 - (S_L + S_W)) * (1 - (S_L + S_W))⁻¹ :=
      (Matrix.mul_nonsing_inv _ hdetS).symm
    have htwo : (2 : ℂ) • (1 : Matrix n n ℂ) - (1 - (S_L + S_W)) = 1 + (S_L + S_W) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc
      (1 + (S_L + S_W)) * (1 - (S_L + S_W))⁻¹
          = ((2 : ℂ) • (1 : Matrix n n ℂ) - (1 - (S_L + S_W))) * (1 - (S_L + S_W))⁻¹ := by
            rw [htwo]
      _ = (2 : ℂ) • (1 - (S_L + S_W))⁻¹ - 1 := by
            rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ← h1]
  have hcayley_L : zetaL S_L = (2 : ℂ) • (1 - S_L)⁻¹ - 1 := by
    have h := one_add_zetaL hL
    calc
      zetaL S_L = (1 + zetaL S_L) - 1 := by abel
      _ = (2 : ℂ) • (1 - S_L)⁻¹ - 1 := by rw [h]
  have hres_diff :
      (1 - (S_L + S_W))⁻¹ - (1 - S_L)⁻¹ =
        (1 - (S_L + S_W))⁻¹ * S_W * (1 - S_L)⁻¹ := by
    calc
      (1 - (S_L + S_W))⁻¹ - (1 - S_L)⁻¹
          = (1 - (S_L + S_W))⁻¹ * ((1 - S_L) - (1 - (S_L + S_W))) * (1 - S_L)⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc (1 - (S_L + S_W))⁻¹ (1 - S_L) (1 - S_L)⁻¹,
              Matrix.mul_nonsing_inv _ hdetL, Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hdetS, Matrix.one_mul]
      _ = (1 - (S_L + S_W))⁻¹ * S_W * (1 - S_L)⁻¹ := by
            have hsub : (1 - S_L) - (1 - (S_L + S_W)) = S_W := by abel
            rw [hsub]
  rw [passiveImpedanceOfScattering_def, hcayley_S, hcayley_L, ← smul_sub]
  have hdiff2 :
      ((2 : ℂ) • (1 - (S_L + S_W))⁻¹ - 1) - ((2 : ℂ) • (1 - S_L)⁻¹ - 1) =
        (2 : ℂ) • ((1 - (S_L + S_W))⁻¹ - (1 - S_L)⁻¹) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdiff2, hres_diff, smul_smul, mul_comm]

/-- First-order expansion of $Z_p$ around $Z_0 \zeta_L$ with exact quadratic remainder in
$S_W (\mathbb{I} - S_L)^{-1}$ (`bare_jrnl.tex:689-697`, Appendix B `app:scaling`). -/
theorem passiveImpedance_sub_zetaL_quadratic_remainder {n : Type*} [Fintype n] [DecidableEq n]
    (Z_0 : ℝ) {S_L S_W : Matrix n n ℂ}
    (hL : IsUnit (1 - S_L)) (hS : IsUnit (1 - (S_L + S_W))) :
    passiveImpedanceOfScattering Z_0 (S_L + S_W) -
        (Z_0 : ℂ) • (zetaL S_L + (1 + zetaL S_L) * S_W * (1 - S_L)⁻¹) =
      (Z_0 : ℂ) •
        ((1 + zetaL S_L) * (S_W * (1 - S_L)⁻¹) ^ 2 *
          (1 - S_W * (1 - S_L)⁻¹)⁻¹) := by
  obtain ⟨hunitW, hinvS⟩ := inv_one_sub_add_eq_mul_inv hL hS
  have hdetW := (Matrix.isUnit_iff_isUnit_det (1 - S_W * (1 - S_L)⁻¹)).mp hunitW
  have hdiff := passiveImpedance_sub_zetaL_exact Z_0 hL hS
  let T : Matrix n n ℂ := S_W * (1 - S_L)⁻¹
  have hT_inv : (1 - T)⁻¹ - 1 = T * (1 - T)⁻¹ := by
    have h1 : (1 : Matrix n n ℂ) = (1 - T) * (1 - T)⁻¹ :=
      (Matrix.mul_nonsing_inv (1 - T) hdetW).symm
    calc
      (1 - T)⁻¹ - 1 = 1 * (1 - T)⁻¹ - (1 - T) * (1 - T)⁻¹ := by rw [Matrix.one_mul, ← h1]
      _ = (1 - (1 - T)) * (1 - T)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = T * (1 - T)⁻¹ := by
            have hsub : 1 - (1 - T) = T := by abel
            rw [hsub]
  have h1z := one_add_zetaL hL
  calc
    passiveImpedanceOfScattering Z_0 (S_L + S_W) -
        (Z_0 : ℂ) • (zetaL S_L + (1 + zetaL S_L) * S_W * (1 - S_L)⁻¹)
        = (passiveImpedanceOfScattering Z_0 (S_L + S_W) - (Z_0 : ℂ) • zetaL S_L) -
            (Z_0 : ℂ) • ((1 + zetaL S_L) * T) := by
          simp only [T, smul_add, sub_add_eq_sub_sub, Matrix.mul_assoc]
    _ = (Z_0 : ℂ) • ((2 : ℂ) • ((1 - (S_L + S_W))⁻¹ * T) - (1 + zetaL S_L) * T) := by
          rw [hdiff, mul_comm (2 : ℂ) (Z_0 : ℂ), ← smul_smul, ← smul_sub]
          simp only [T, Matrix.mul_assoc]
    _ = (Z_0 : ℂ) • ((1 + zetaL S_L) * (((1 - T)⁻¹ - 1) * T)) := by
          congr 1
          rw [hinvS, h1z]
          simp only [T, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
            Matrix.mul_assoc]
    _ = (Z_0 : ℂ) • ((1 + zetaL S_L) * T ^ 2 * (1 - T)⁻¹) := by
          have hcomm : ((1 - T)⁻¹ - 1) * T = T ^ 2 * (1 - T)⁻¹ := by
            -- Note T * (1 - T) = (1 - T) * T, so (1 - T)⁻¹ * T = T * (1 - T)⁻¹.
            have hcommT : (1 - T) * T = T * (1 - T) := by
              simp [Matrix.sub_mul, Matrix.mul_sub]
            have hinv_comm : (1 - T)⁻¹ * T = T * (1 - T)⁻¹ := by
              calc
                (1 - T)⁻¹ * T
                    = (1 - T)⁻¹ * T * ((1 - T) * (1 - T)⁻¹) := by
                      rw [Matrix.mul_nonsing_inv _ hdetW, Matrix.mul_one]
                _ = (1 - T)⁻¹ * ((1 - T) * T) * (1 - T)⁻¹ := by
                      simp only [Matrix.mul_assoc, hcommT]
                _ = T * (1 - T)⁻¹ := by
                      rw [← Matrix.mul_assoc (1 - T)⁻¹, Matrix.nonsing_inv_mul _ hdetW,
                        Matrix.one_mul]
            rw [hT_inv, Matrix.mul_assoc, hinv_comm, ← Matrix.mul_assoc, sq]
          rw [hcomm, Matrix.mul_assoc]

private lemma isUnit_and_inv_norm_le_of_coercive {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {G_2 : ℝ} (hG2 : 0 < G_2)
    (hcoerc : ∀ u : EuclideanSpace ℂ n, G_2 * ‖u‖ ≤ ‖A.toEuclideanLin u‖) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ G_2⁻¹ := by
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    let u : EuclideanSpace ℂ n := WithLp.toLp 2 (x - y)
    have hAu : A.toEuclideanLin u = 0 := by
      apply WithLp.ofLp_injective 2
      simpa [u, Matrix.mulVec_sub, sub_eq_zero] using hxy
    have hle := hcoerc u
    rw [hAu, norm_zero] at hle
    have hu0 : ‖u‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hG2) (norm_nonneg u)
    have hxy0 : x - y = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hu0)
    exact sub_eq_zero.mp hxy0
  have hunit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← LinearMap.det_toLin']
    intro hdet0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff] at hdet0
    rcases hdet0 with ⟨v, hv_ker, hv_ne⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv_ker
    exact hv_ne (hinj (by simpa using hv_ker))
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  refine ⟨hunit, ?_⟩
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (inv_nonneg.mpr hG2.le) fun x ↦ ?_
  let y : EuclideanSpace ℂ n := A⁻¹.toEuclideanLin x
  have hAy : A.toEuclideanLin y = x := by
    simp only [y, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_nonsing_inv _ hdet,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hle := hcoerc y
  rw [hAy] at hle
  calc
    ‖A⁻¹.toEuclideanLin x‖ = G_2⁻¹ * (G_2 * ‖y‖) := by
          rw [inv_mul_cancel_left₀ hG2.ne']
    _ ≤ G_2⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hG2.le)

/-- Lipschitz operator-norm bound $\|Z_p - Z_0 \zeta_L\|_2 \le G_1 \|S_W\|_2$ with explicit
constant $G_1 = 2 |Z_0| / (G_2 (1 - \|S_L + S_W\|_2))$ under $\|S\|_2 < 1$ and
$\|(\mathbb{I} - S_L) u\|_2 \ge G_2 \|u\|_2$ (`bare_jrnl.tex:697`, Appendix B `app:scaling`). -/
theorem norm_passiveImpedance_sub_zetaL_le {n : Type*} [Fintype n] [DecidableEq n]
    (Z_0 : ℝ) {S_L S_W : Matrix n n ℂ} {G_2 : ℝ}
    (hS : ‖S_L + S_W‖ < 1) (hG2 : 0 < G_2)
    (hcoerc : ∀ u : EuclideanSpace ℂ n, G_2 * ‖u‖ ≤ ‖(1 - S_L).toEuclideanLin u‖) :
    let G_1 : ℝ := 2 * |Z_0| / (G_2 * (1 - ‖S_L + S_W‖))
    IsUnit (1 - S_L) ∧
      ‖passiveImpedanceOfScattering Z_0 (S_L + S_W) - (Z_0 : ℂ) • zetaL S_L‖ ≤
        G_1 * ‖S_W‖ := by
  intro G_1
  obtain ⟨hunitL, hnormL⟩ := isUnit_and_inv_norm_le_of_coercive hG2 hcoerc
  obtain ⟨hunitS, _, _, hnormS⟩ := inv_one_sub_eq_tsum_pow hS
  refine ⟨hunitL, ?_⟩
  rw [passiveImpedance_sub_zetaL_exact Z_0 hunitL hunitS, norm_smul]
  have h2Z0 : ‖(2 * (Z_0 : ℂ))‖ = 2 * |Z_0| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [h2Z0]
  have hpos1 : 0 < 1 - ‖S_L + S_W‖ := sub_pos.mpr hS
  have hprod_le :
      ‖(1 - (S_L + S_W))⁻¹ * S_W * (1 - S_L)⁻¹‖ ≤
        (1 - ‖S_L + S_W‖)⁻¹ * ‖S_W‖ * G_2⁻¹ := by
    have h1 :
        ‖(1 - (S_L + S_W))⁻¹ * S_W * (1 - S_L)⁻¹‖ ≤
          ‖(1 - (S_L + S_W))⁻¹‖ * ‖S_W‖ * ‖(1 - S_L)⁻¹‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have h2 :
        ‖(1 - (S_L + S_W))⁻¹‖ * ‖S_W‖ ≤ (1 - ‖S_L + S_W‖)⁻¹ * ‖S_W‖ :=
      mul_le_mul_of_nonneg_right hnormS (norm_nonneg _)
    exact h1.trans (mul_le_mul h2 hnormL (norm_nonneg _) (by positivity))
  calc
    (2 * |Z_0|) * ‖(1 - (S_L + S_W))⁻¹ * S_W * (1 - S_L)⁻¹‖
        ≤ (2 * |Z_0|) * ((1 - ‖S_L + S_W‖)⁻¹ * ‖S_W‖ * G_2⁻¹) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = G_1 * ‖S_W‖ := by
          simp only [G_1]
          field_simp [hG2.ne', hpos1.ne']

/-- Repaired center-element active impedance perturbation bound (`eq:ZAexp`,
`bare_jrnl.tex:698-701`, Appendix B `app:scaling`): under $\|S\|_2 < 1$,
$\|(\mathbb{I} - S_L) u\|_2 \ge G_2 \|u\|_2$, and $I_c \ne 0$,
$|Z_{a,c} - I_c^{-1} Z_0 (\hat{e}_c^{\mathrm{T}} \zeta_L I)|$ is bounded by both
$G_3 \|S_W (\mathbb{I} - S_L)^{-1} I\|_2$ and $(G_3 / G_2) \|S_W\|_2 \|I\|_2$. -/
theorem norm_activeImpedance_center_sub_zetaL_le {n : Type*} [Fintype n] [DecidableEq n]
    (Z_0 : ℝ) {S_L S_W : Matrix n n ℂ} {G_2 : ℝ} {I : n → ℂ} {c : n}
    (hS : ‖S_L + S_W‖ < 1) (hG2 : 0 < G_2)
    (hcoerc : ∀ u : EuclideanSpace ℂ n, G_2 * ‖u‖ ≤ ‖(1 - S_L).toEuclideanLin u‖)
    (hIc : I c ≠ 0) :
    let Z_p := passiveImpedanceOfScattering Z_0 (S_L + S_W)
    let uI : EuclideanSpace ℂ n := WithLp.toLp 2 I
    let G_3 : ℝ := 2 * |Z_0| / (‖I c‖ * (1 - ‖S_L + S_W‖))
    ‖activeImpedanceVec Z_p I c - (I c)⁻¹ * ((Z_0 : ℂ) * (zetaL S_L *ᵥ I) c)‖ ≤
        G_3 * ‖S_W.toEuclideanLin ((1 - S_L)⁻¹.toEuclideanLin uI)‖ ∧
      G_3 * ‖S_W.toEuclideanLin ((1 - S_L)⁻¹.toEuclideanLin uI)‖ ≤
        (G_3 / G_2) * (‖S_W‖ * ‖uI‖) := by
  intro Z_p uI G_3
  obtain ⟨hunitL, hnormL⟩ := isUnit_and_inv_norm_le_of_coercive hG2 hcoerc
  obtain ⟨hunitS, _, _, hnormS⟩ := inv_one_sub_eq_tsum_pow hS
  have hpos1 : 0 < 1 - ‖S_L + S_W‖ := sub_pos.mpr hS
  have hIc_pos : 0 < ‖I c‖ := norm_pos_iff.mpr hIc
  have hG3_nonneg : 0 ≤ G_3 := by positivity
  have hdiff_vec :
      activeImpedanceVec Z_p I c - (I c)⁻¹ * ((Z_0 : ℂ) * (zetaL S_L *ᵥ I) c) =
        (I c)⁻¹ * (((Z_p - (Z_0 : ℂ) • zetaL S_L) *ᵥ I) c) := by
    have hzp : (Z_p *ᵥ I) c = ∑ j : n, Z_p c j * I j := by simp [Matrix.mulVec, dotProduct]
    simp only [activeImpedanceVec_apply, activeImpedance_def, ← hzp, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
  rw [hdiff_vec, passiveImpedance_sub_zetaL_exact Z_0 hunitL hunitS]
  let v : EuclideanSpace ℂ n :=
    (1 - (S_L + S_W))⁻¹.toEuclideanLin (S_W.toEuclideanLin ((1 - S_L)⁻¹.toEuclideanLin uI))
  have hv_apply :
      (((2 * (Z_0 : ℂ)) • ((1 - (S_L + S_W))⁻¹ * S_W * (1 - S_L)⁻¹)) *ᵥ I) c =
        (2 * (Z_0 : ℂ)) * v c := by
    have hlin :
        ((1 - (S_L + S_W))⁻¹ * S_W * (1 - S_L)⁻¹).toEuclideanLin uI = v := by
      simp only [v, Matrix.mul_toEuclideanLin_apply]
    have hc_eq := congrFun (congrArg (WithLp.ofLp) hlin) c
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact congrArg ((2 * (Z_0 : ℂ)) * ·) hc_eq
  rw [hv_apply, norm_mul, norm_inv, norm_mul]
  have h2Z0 : ‖(2 * (Z_0 : ℂ))‖ = 2 * |Z_0| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [h2Z0]
  have hvc_le : ‖v c‖ ≤ ‖v‖ := by
    have hsq : ‖v c‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ c)
    exact le_of_sq_le_sq hsq (norm_nonneg v)
  have hv_le :
      ‖v‖ ≤ (1 - ‖S_L + S_W‖)⁻¹ * ‖S_W.toEuclideanLin ((1 - S_L)⁻¹.toEuclideanLin uI)‖ :=
    (Matrix.norm_toEuclideanLin_le _ _).trans
      (mul_le_mul_of_nonneg_right hnormS (norm_nonneg _))
  refine ⟨?_, ?_⟩
  · calc
      ‖I c‖⁻¹ * ((2 * |Z_0|) * ‖v c‖)
          ≤ ‖I c‖⁻¹ * ((2 * |Z_0|) *
              ((1 - ‖S_L + S_W‖)⁻¹ *
                ‖S_W.toEuclideanLin ((1 - S_L)⁻¹.toEuclideanLin uI)‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hvc_le.trans hv_le) (by positivity))
              (inv_nonneg.mpr hIc_pos.le)
      _ = G_3 * ‖S_W.toEuclideanLin ((1 - S_L)⁻¹.toEuclideanLin uI)‖ := by
            simp only [G_3]
            field_simp [hIc_pos.ne', hpos1.ne']
  · have huI_res : ‖(1 - S_L)⁻¹.toEuclideanLin uI‖ ≤ G_2⁻¹ * ‖uI‖ :=
      (Matrix.norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_right hnormL (norm_nonneg _))
    calc
      G_3 * ‖S_W.toEuclideanLin ((1 - S_L)⁻¹.toEuclideanLin uI)‖
          ≤ G_3 * (‖S_W‖ * ‖(1 - S_L)⁻¹.toEuclideanLin uI‖) :=
            mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le _ _) hG3_nonneg
      _ ≤ G_3 * (‖S_W‖ * (G_2⁻¹ * ‖uI‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left huI_res (norm_nonneg _)) hG3_nonneg
      _ = (G_3 / G_2) * (‖S_W‖ * ‖uI‖) := by
            field_simp [hG2.ne']

/-- Small-tail repair for `bare_jrnl.tex:702` (Appendix B `app:scaling`): whenever
$\|S\|_2 + \|S_W\|_2 < 1$ with $S = S_L + S_W$, we have $\|S_L\|_2 < 1$ and $\mathbb{I} - S_L$ is
invertible with $\|(\mathbb{I} - S_L)^{-1}\|_2 \le (1 - \|S\|_2 - \|S_W\|_2)^{-1}$. -/
theorem opNorm_nearField_lt_one_of_opNorm_add_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {S S_L S_W : Matrix n n ℂ} (hsplit : S = S_L + S_W)
    (htail : ‖S‖ + ‖S_W‖ < 1) :
    ‖S_L‖ < 1 ∧ IsUnit (1 - S_L) ∧ ‖(1 - S_L)⁻¹‖ ≤ (1 - ‖S‖ - ‖S_W‖)⁻¹ := by
  have hSL_eq : S_L = S - S_W := eq_sub_of_add_eq hsplit.symm
  have hSL_le : ‖S_L‖ ≤ ‖S‖ + ‖S_W‖ := by
    rw [hSL_eq]
    exact norm_sub_le S S_W
  have hSL_lt : ‖S_L‖ < 1 := lt_of_le_of_lt hSL_le htail
  obtain ⟨hunit, _, _, hinv_le⟩ := inv_one_sub_eq_tsum_pow hSL_lt
  refine ⟨hSL_lt, hunit, hinv_le.trans ?_⟩
  have hpos : 0 < 1 - ‖S‖ - ‖S_W‖ := by linarith
  exact inv_anti₀ hpos (by linarith)

/-! ### Frobenius-Norm Helper and Counterexamples (`Papers/arxiv_2608_17844/README.md`) -/

private lemma opNorm_le_of_sum_norm_sq_le {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hsum : (∑ i : m, ∑ j : m, ‖M i j‖ ^ 2) ≤ c ^ 2) :
    ‖M‖ ≤ c := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le hc fun x ↦ ?_
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hrow (i : m) :
        ‖(M.toEuclideanLin x) i‖ ^ 2 ≤ (∑ j : m, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
      have happly : (M.toEuclideanLin x) i = ∑ j : m, M i j * x j := rfl
      rw [happly, PiLp.norm_sq_eq_of_L2]
      calc
        ‖∑ j : m, M i j * x j‖ ^ 2
            ≤ (∑ j : m, ‖M i j * x j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ j : m, ‖M i j‖ * ‖x j‖) ^ 2 := by simp_rw [norm_mul]
        _ ≤ (∑ j : m, ‖M i j‖ ^ 2) * (∑ j : m, ‖x j‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    calc
      ∑ i : m, ‖(M.toEuclideanLin x) i‖ ^ 2
          ≤ ∑ i : m, (∑ j : m, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : m, ∑ j : m, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ c ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
      _ = (c * ‖x‖) ^ 2 := (mul_pow c ‖x‖ 2).symm
  exact le_of_sq_le_sq hsq (mul_nonneg hc (norm_nonneg x))

/-- Counterexample to `bare_jrnl.tex:702` (Appendix B `app:scaling`:
$\|S\|_2 < 1 \implies \|S_L\|_2 < 1$ and invertibility of $\mathbb{I} - S_L$): there exists a
passive, complex-symmetric $3 \times 3$ Toeplitz scattering matrix $S = S_L + S_W$ with strictly
decaying coupling magnitudes $|s_0| > |s_1| > |s_2| > 0$ and $\|S\|_2 < 1$, whose distance-$\le 1$
near-field truncation $S_L$ satisfies $\|S_L\|_2 \ge 1$ and has singular $\mathbb{I} - S_L$. -/
theorem exists_isSymm_toeplitz_opNorm_lt_one_nearField_not_isUnit :
    ∃ S S_L S_W : Matrix (Fin 3) (Fin 3) ℂ,
      S.IsSymm ∧ S_L.IsSymm ∧ S_W.IsSymm ∧ S = S_L + S_W ∧
      (∀ i j i' j' : Fin 3, (i.1 : ℤ) - (j.1 : ℤ) = (i'.1 : ℤ) - (j'.1 : ℤ) → S i j = S i' j') ∧
      ‖S 0 2‖ < ‖S 0 1‖ ∧ ‖S 0 1‖ < ‖S 0 0‖ ∧
      (∀ i j : Fin 3, |((i.1 : ℤ) - (j.1 : ℤ))| ≤ 1 → S_L i j = S i j ∧ S_W i j = 0) ∧
      (∀ i j : Fin 3, 1 < |((i.1 : ℤ) - (j.1 : ℤ))| → S_L i j = 0 ∧ S_W i j = S i j) ∧
      ‖S‖ < 1 ∧ 1 ≤ ‖S_L‖ ∧ ¬ IsUnit (1 - S_L) := by
  let s1 : ℝ := Real.sqrt 2 / 4
  let S_real : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = j then (1 / 2 : ℝ)
      else if |((i.1 : ℤ) - (j.1 : ℤ))| = 1 then s1
      else (-1 / 4 : ℝ)
  let SL_real : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = j then (1 / 2 : ℝ)
      else if |((i.1 : ℤ) - (j.1 : ℤ))| = 1 then s1
      else 0
  let SW_real : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if |((i.1 : ℤ) - (j.1 : ℤ))| = 2 then (-1 / 4 : ℝ) else 0
  let S : Matrix (Fin 3) (Fin 3) ℂ := S_real.map Complex.ofReal
  let S_L : Matrix (Fin 3) (Fin 3) ℂ := SL_real.map Complex.ofReal
  let S_W : Matrix (Fin 3) (Fin 3) ℂ := SW_real.map Complex.ofReal
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨S, S_L, S_W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S, S_real]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S_L, SL_real]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S_W, SW_real]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S, S_L, S_W, S_real, SL_real, SW_real]
  · intro i j i' j' hdiff
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [S, S_real] at hdiff ⊢
  · have h02 : ‖S 0 2‖ = 1 / 4 := by
      simp [S, S_real]
    have h01 : ‖S 0 1‖ = s1 := by
      have hs1_nonneg : 0 ≤ s1 := by positivity
      simp [S, S_real, Real.norm_eq_abs, abs_of_nonneg hs1_nonneg]
    rw [h02, h01]
    simp only [s1]
    linarith
  · have h01 : ‖S 0 1‖ = s1 := by
      have hs1_nonneg : 0 ≤ s1 := by positivity
      simp [S, S_real, Real.norm_eq_abs, abs_of_nonneg hs1_nonneg]
    have h00 : ‖S 0 0‖ = 1 / 2 := by
      simp [S, S_real]
    rw [h01, h00]
    simp only [s1]
    linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [S, S_L, S_W, S_real, SL_real, SW_real] at hij ⊢
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [S, S_L, S_W, S_real, SL_real, SW_real] at hij ⊢
  · -- Prove ‖S‖ ≤ 19 / 20 < 1 via real-imaginary quadratic sum of squares.
    have hle19 : ‖S‖ ≤ 19 / 20 := by
      refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (by norm_num) fun u ↦ ?_
      have hreal_bound (x0 x1 x2 : ℝ) :
          (x0 / 2 + s1 * x1 - x2 / 4) ^ 2 +
              (s1 * x0 + x1 / 2 + s1 * x2) ^ 2 +
              (-x0 / 4 + s1 * x1 + x2 / 2) ^ 2 ≤
            (19 / 20 : ℝ) ^ 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
        have hid :
            (9 / 10 : ℝ) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) -
              ((x0 / 2 + s1 * x1 - x2 / 4) ^ 2 +
                (s1 * x0 + x1 / 2 + s1 * x2) ^ 2 +
                (-x0 / 4 + s1 * x1 + x2 / 2) ^ 2) =
              ((x0 + x2) / 2 - (3 * Real.sqrt 2 / 8) * x1) ^ 2 +
                (7 / 160 : ℝ) * (x0 + x2) ^ 2 +
                (19 / 160 : ℝ) * x1 ^ 2 +
                (27 / 160 : ℝ) * (x0 - x2) ^ 2 := by
          simp only [s1]
          ring_nf
          rw [hs2]
          ring
        have h910 :
            (x0 / 2 + s1 * x1 - x2 / 4) ^ 2 +
                (s1 * x0 + x1 / 2 + s1 * x2) ^ 2 +
                (-x0 / 4 + s1 * x1 + x2 / 2) ^ 2 ≤
              (9 / 10 : ℝ) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
          nlinarith [hid, sq_nonneg ((x0 + x2) / 2 - (3 * Real.sqrt 2 / 8) * x1),
            sq_nonneg (x0 + x2), sq_nonneg x1, sq_nonneg (x0 - x2)]
        have h910_le : (9 / 10 : ℝ) ≤ (19 / 20 : ℝ) ^ 2 := by norm_num
        exact h910.trans (mul_le_mul_of_nonneg_right h910_le (by positivity))
      have hsq : ‖S.toEuclideanLin u‖ ^ 2 ≤ ((19 / 20 : ℝ) * ‖u‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
          Fin.sum_univ_three]
        have hu0 : (S.toEuclideanLin u) 0 = u 0 / 2 + (s1 : ℂ) * u 1 - u 2 / 4 := by
          change (∑ j : Fin 3, S 0 j * u j) = _
          rw [Fin.sum_univ_three]
          simp [S, S_real]
          ring
        have hu1 : (S.toEuclideanLin u) 1 = (s1 : ℂ) * u 0 + u 1 / 2 + (s1 : ℂ) * u 2 := by
          change (∑ j : Fin 3, S 1 j * u j) = _
          rw [Fin.sum_univ_three]
          simp [S, S_real]
          ring
        have hu2 : (S.toEuclideanLin u) 2 = -u 0 / 4 + (s1 : ℂ) * u 1 + u 2 / 2 := by
          change (∑ j : Fin 3, S 2 j * u j) = _
          rw [Fin.sum_univ_three]
          simp [S, S_real]
          ring
        rw [hu0, hu1, hu2]
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre := hreal_bound (u 0).re (u 1).re (u 2).re
        have him := hreal_bound (u 0).im (u 1).im (u 2).im
        simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re,
          Complex.add_im, Complex.sub_im, Complex.div_ofNat_im, Complex.mul_im, add_zero,
          Complex.neg_im]
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    linarith
  · -- Exhibit unit-eigenvalue vector v = (1, √2, 1) with S_L v = v, giving 1 ≤ ‖S_L‖.
    let v : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 fun i ↦ if i = 1 then (Real.sqrt 2 : ℂ) else 1
    have hv_pos : 0 < ‖v‖ := by
      refine norm_pos_iff.mpr fun hv0 ↦ ?_
      have h0 := congrFun (congrArg WithLp.ofLp hv0) 0
      simp [v] at h0
    have hSLv : S_L.toEuclideanLin v = v := by
      apply WithLp.ofLp_injective 2
      ext i
      change (∑ j : Fin 3, S_L i j * v j) = v i
      rw [Fin.sum_univ_three]
      have hs1_mul : ((s1 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 / 2 := by
        simp only [s1, Complex.ofReal_div, Complex.ofReal_ofNat]
        linear_combination (1 / 4 : ℂ) * (by exact_mod_cast hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2)
      fin_cases i
      · simp [S_L, SL_real, v]
        linear_combination hs1_mul
      · simp [S_L, SL_real, v, s1]
        ring
      · simp [S_L, SL_real, v]
        linear_combination hs1_mul
    have hle := Matrix.norm_toEuclideanLin_le S_L v
    rw [hSLv] at hle
    exact le_of_mul_le_mul_right (by linarith) hv_pos
  · -- Hence (1 - S_L) *ᵥ v = 0 for v ≠ 0, so 1 - S_L is not a unit.
    intro hunit
    let v : Fin 3 → ℂ := fun i ↦ if i = 1 then (Real.sqrt 2 : ℂ) else 1
    have hs1_mul : ((s1 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 / 2 := by
      simp only [s1, Complex.ofReal_div, Complex.ofReal_ofNat]
      linear_combination (1 / 4 : ℂ) * (by exact_mod_cast hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2)
    have hker : (1 - S_L) *ᵥ v = 0 := by
      ext i
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i
      · simp [S_L, SL_real, v]
        linear_combination -hs1_mul
      · simp [S_L, SL_real, v, s1]
        ring
      · simp [S_L, SL_real, v]
        linear_combination -hs1_mul
    have hv0 : v = 0 := by
      have h1 := congrArg ((1 - S_L)⁻¹ *ᵥ ·) hker
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have h0 := congrFun hv0 0
    simp [v] at h0

/-- Counterexample to the literal right-hand side
$G_3 \|\hat{e}_c^{\mathrm{T}} I_{p,c}^{-1} S_W I_p\|_2$ of `eq:ZAexp` (`bare_jrnl.tex:698-701`,
Appendix B `app:scaling`), as well as the full-vector variant $G_3 \|S_W I_p\|_2$: for a
$7$-element symmetric array (`c = 3`), reference impedance $Z_0 = 1$, uniform boresight current
$I_p = (1, \dots, 1)^{\mathrm{T}}$ ($I_{p,c} = 1$), symmetric nearest-neighbor Toeplitz matrix
$S_L$ with $\|S_L\|_2 < 1$, and symmetric far-field ($|i - j| \ge 2$) matrix $S_W$ with
$\|S_L + S_W\|_2 < 1$, we have $S_W I_p = 0$ (hence
$\hat{e}_c^{\mathrm{T}} I_{p,c}^{-1} S_W I_p = 0$) while
$Z_{a,c} \ne I_{p,c}^{-1} Z_0 (\hat{e}_c^{\mathrm{T}} \zeta_L I_p)$, so no real constant $G_3$
satisfies either
$|Z_{a,c} - I_{p,c}^{-1} Z_0 (\hat{e}_c^{\mathrm{T}} \zeta_L I_p)| \le
G_3 |I_{p,c}^{-1} (\hat{e}_c^{\mathrm{T}} S_W I_p)|$ or
$|Z_{a,c} - I_{p,c}^{-1} Z_0 (\hat{e}_c^{\mathrm{T}} \zeta_L I_p)| \le G_3 \|S_W I_p\|_2$. -/
theorem exists_boresight_activeImpedance_not_le_mul_norm_mulVec :
    ∃ (S_L S_W : Matrix (Fin 7) (Fin 7) ℂ),
      let I : Fin 7 → ℂ := fun _ ↦ 1
      let uI : EuclideanSpace ℂ (Fin 7) := WithLp.toLp 2 I
      let Z_p := passiveImpedanceOfScattering 1 (S_L + S_W)
      S_L.IsSymm ∧ S_W.IsSymm ∧
      (∀ i j i' j' : Fin 7,
        (i.1 : ℤ) - (j.1 : ℤ) = (i'.1 : ℤ) - (j'.1 : ℤ) → S_L i j = S_L i' j') ∧
      (∀ i j : Fin 7, |((i.1 : ℤ) - (j.1 : ℤ))| ≤ 1 → S_W i j = 0) ∧
      ‖S_L‖ < 1 ∧ ‖S_L + S_W‖ < 1 ∧
      S_W.toEuclideanLin uI = 0 ∧
      (I 3)⁻¹ * (S_W *ᵥ I) 3 = 0 ∧
      ∀ G_3 : ℝ,
        ¬ (‖activeImpedanceVec Z_p I 3 - (I 3)⁻¹ * ((1 : ℂ) * (zetaL S_L *ᵥ I) 3)‖ ≤
            G_3 * ‖(I 3)⁻¹ * (S_W *ᵥ I) 3‖) ∧
        ¬ (‖activeImpedanceVec Z_p I 3 - (I 3)⁻¹ * ((1 : ℂ) * (zetaL S_L *ᵥ I) 3)‖ ≤
            G_3 * ‖S_W.toEuclideanLin uI‖) := by
  let S_L : Matrix (Fin 7) (Fin 7) ℂ :=
    Matrix.of fun i j ↦ if |((i.1 : ℤ) - (j.1 : ℤ))| = 1 then (1 / 4 : ℂ) else 0
  let S_W : Matrix (Fin 7) (Fin 7) ℂ :=
    Matrix.of fun i j ↦
      if (min i.1 j.1 = 0 ∧ max i.1 j.1 = 3) ∨
         (min i.1 j.1 = 3 ∧ max i.1 j.1 = 6) ∨
         (min i.1 j.1 = 1 ∧ max i.1 j.1 = 5) then (-1 / 10 : ℂ)
      else if (min i.1 j.1 = 1 ∧ max i.1 j.1 = 3) ∨
              (min i.1 j.1 = 3 ∧ max i.1 j.1 = 5) ∨
              (min i.1 j.1 = 0 ∧ max i.1 j.1 = 6) then (1 / 10 : ℂ)
      else 0
  let I : Fin 7 → ℂ := fun _ ↦ 1
  let uI : EuclideanSpace ℂ (Fin 7) := WithLp.toLp 2 I
  let Z_p := passiveImpedanceOfScattering 1 (S_L + S_W)
  have hSW_near : ∀ i j : Fin 7, |((i.1 : ℤ) - (j.1 : ℤ))| ≤ 1 → S_W i j = 0 := by
    intro i j hij
    rw [abs_le] at hij
    simp only [S_W, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso
      simp only [min_def, max_def] at h1
      rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs at * <;> omega
    · exfalso
      simp only [min_def, max_def] at h2
      rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs at * <;> omega
    · rfl
  have hSL_sq (i j : Fin 7) :
      ‖S_L i j‖ ^ 2 = if |((i.1 : ℤ) - (j.1 : ℤ))| = 1 then (1 / 16 : ℝ) else 0 := by
    simp only [S_L, Matrix.of_apply]
    split_ifs <;> norm_num
  have hSW_sq (i j : Fin 7) :
      ‖S_W i j‖ ^ 2 =
        if (min i.1 j.1 = 0 ∧ max i.1 j.1 = 3) ∨
           (min i.1 j.1 = 3 ∧ max i.1 j.1 = 6) ∨
           (min i.1 j.1 = 1 ∧ max i.1 j.1 = 5) then (1 / 100 : ℝ)
        else if (min i.1 j.1 = 1 ∧ max i.1 j.1 = 3) ∨
                (min i.1 j.1 = 3 ∧ max i.1 j.1 = 5) ∨
                (min i.1 j.1 = 0 ∧ max i.1 j.1 = 6) then (1 / 100 : ℝ)
        else 0 := by
    simp only [S_W, Matrix.of_apply]
    split_ifs <;> norm_num
  have hSL_sum : (∑ i : Fin 7, ∑ j : Fin 7, ‖S_L i j‖ ^ 2) = 3 / 4 := by
    simp_rw [hSL_sq]
    simp only [Fin.sum_univ_seven]
    norm_num
  have hSW_sum : (∑ i : Fin 7, ∑ j : Fin 7, ‖S_W i j‖ ^ 2) = 3 / 25 := by
    simp_rw [hSW_sq]
    simp only [Fin.sum_univ_seven]
    norm_num
  have hSL_norm : ‖S_L‖ < 1 := by
    have hle : ‖S_L‖ ≤ 9 / 10 := by
      refine opNorm_le_of_sum_norm_sq_le S_L (by norm_num) ?_
      rw [hSL_sum]
      norm_num
    linarith
  have hS_norm : ‖S_L + S_W‖ < 1 := by
    have hle : ‖S_L + S_W‖ ≤ 19 / 20 := by
      refine opNorm_le_of_sum_norm_sq_le (S_L + S_W) (by norm_num) ?_
      have hdisj (i j : Fin 7) :
          ‖(S_L + S_W) i j‖ ^ 2 = ‖S_L i j‖ ^ 2 + ‖S_W i j‖ ^ 2 := by
        by_cases h1 : |((i.1 : ℤ) - (j.1 : ℤ))| = 1
        · have hw0 : S_W i j = 0 := hSW_near i j (by omega)
          simp [Matrix.add_apply, hw0]
        · have hl0 : S_L i j = 0 := by simp [S_L, h1]
          simp [Matrix.add_apply, hl0]
      simp_rw [hdisj, Finset.sum_add_distrib]
      rw [hSL_sum, hSW_sum]
      norm_num
    linarith
  have hSW_I : S_W.toEuclideanLin uI = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    change (∑ j : Fin 7, S_W i j * I j) = 0
    rw [Fin.sum_univ_seven]
    fin_cases i <;> simp [S_W, I] <;> norm_num
  have hSW_c : (I 3)⁻¹ * (S_W *ᵥ I) 3 = 0 := by
    have h3 : (S_W *ᵥ I) 3 = 0 := by
      have h0 : (S_W *ᵥ I) 3 = (S_W.toEuclideanLin uI) 3 := rfl
      rw [h0, hSW_I]
      rfl
    rw [h3, mul_zero]
  refine ⟨S_L, S_W, ?_, ?_, ?_, hSW_near, hSL_norm, hS_norm, hSW_I, hSW_c, ?_⟩
  · ext i j
    simp only [S_L, Matrix.transpose_apply, Matrix.of_apply, abs_sub_comm]
  · ext i j
    simp only [S_W, Matrix.transpose_apply, Matrix.of_apply, Nat.min_comm, Nat.max_comm]
  · intro i j i' j' hdiff
    simp only [S_L, Matrix.of_apply, hdiff]
  · -- Compute exact rational resolvent actions w = (1 - S_L)⁻¹ *ᵥ I and y = (1 - S)⁻¹ *ᵥ I.
    obtain ⟨hunitL, _, _, _⟩ := inv_one_sub_eq_tsum_pow hSL_norm
    obtain ⟨hunitS, _, _, _⟩ := inv_one_sub_eq_tsum_pow hS_norm
    let w : Fin 7 → ℂ :=
      ![142 / 97, 180 / 97, 190 / 97, 192 / 97, 190 / 97, 180 / 97, 142 / 97]
    let y : Fin 7 → ℂ :=
      ![3178 / 2273, 4248 / 2273, 4522 / 2273, 4748 / 2273, 4522 / 2273, 4248 / 2273,
        3178 / 2273]
    have hw_sol : (1 - S_L) *ᵥ w = I := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, I]
      fin_cases i <;> simp [S_L, w] <;> norm_num
    have hy_sol : (1 - (S_L + S_W)) *ᵥ y = I := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, I]
      fin_cases i <;> simp [S_L, S_W, y] <;> norm_num
    have hw_inv : (1 - S_L)⁻¹ *ᵥ I = w := by
      rw [← hw_sol, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitL),
        Matrix.one_mulVec]
    have hy_inv : (1 - (S_L + S_W))⁻¹ *ᵥ I = y := by
      rw [← hy_sol, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitS),
        Matrix.one_mulVec]
    have hdiff_c :
        activeImpedanceVec Z_p I 3 - (I 3)⁻¹ * ((1 : ℂ) * (zetaL S_L *ᵥ I) 3) =
          2 * (y 3 - w 3) := by
      have hIc1 : I 3 = 1 := rfl
      have hza : activeImpedanceVec Z_p I 3 = (Z_p *ᵥ I) 3 := by
        simp [activeImpedanceVec_apply, activeImpedance_def, hIc1, Matrix.mulVec, dotProduct]
      rw [hza, hIc1, inv_one, one_mul, one_mul]
      -- Since (1 + A) * (1 - A)⁻¹ = 2 • (1 - A)⁻¹ - 1, (Z_p - zetaL S_L) *ᵥ I = 2 • (y - w).
      have hzp_eq : Z_p *ᵥ I = (2 : ℂ) • y - I := by
        have hdetS := (Matrix.isUnit_iff_isUnit_det _).mp hunitS
        have h1 : (1 : Matrix (Fin 7) (Fin 7) ℂ) =
            (1 - (S_L + S_W)) * (1 - (S_L + S_W))⁻¹ :=
          (Matrix.mul_nonsing_inv _ hdetS).symm
        have hId : Z_p = (2 : ℂ) • (1 - (S_L + S_W))⁻¹ - 1 := by
          simp only [Z_p, passiveImpedanceOfScattering_def, Complex.ofReal_one, one_smul]
          have htwo :
              1 + (S_L + S_W) =
                (2 : ℂ) • (1 : Matrix (Fin 7) (Fin 7) ℂ) - (1 - (S_L + S_W)) := by
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [htwo, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ← h1]
        rw [hId, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hy_inv]
      have hzl_eq : zetaL S_L *ᵥ I = (2 : ℂ) • w - I := by
        have h1z := one_add_zetaL hunitL
        have hId : zetaL S_L = (2 : ℂ) • (1 - S_L)⁻¹ - 1 := by
          calc
            zetaL S_L = (1 + zetaL S_L) - 1 := by abel
            _ = (2 : ℂ) • (1 - S_L)⁻¹ - 1 := by rw [h1z]
        rw [hId, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hw_inv]
      rw [hzp_eq, hzl_eq]
      simp [Pi.sub_apply, Pi.smul_apply]
      ring
    have hne :
        activeImpedanceVec Z_p I 3 - (I 3)⁻¹ * ((1 : ℂ) * (zetaL S_L *ᵥ I) 3) ≠ 0 := by
      rw [hdiff_c]
      simp only [y, w, Matrix.cons_val]
      norm_num
    intro G_3
    refine ⟨?_, ?_⟩
    · intro hbound
      rw [hSW_c, norm_zero, mul_zero] at hbound
      exact (norm_pos_iff.mpr hne).not_ge hbound
    · intro hbound
      rw [hSW_I, norm_zero, mul_zero] at hbound
      exact (norm_pos_iff.mpr hne).not_ge hbound

/-! ### Scattering-Based Predictor $\xi_S$ and $3 \times 3$ Planar Array Non-Vacuity -/

/-- Idealized-scattering active-impedance error predictor
$\xi_S = |[Z_0 (\mathbb{I} + S_{\mathrm{ideal}})(\mathbb{I} - S_{\mathrm{ideal}})^{-1}]_{cj}| /
|Z_{p,cc}|$ (`eq:predS`, `bare_jrnl.tex:368-371`). -/
def xiSPredictor {n : Type*} [Fintype n] [DecidableEq n]
    (Z_0 : ℝ) (S_ideal : Matrix n n ℂ) (Z_pcc : ℂ) (c j : n) : ℝ :=
  ‖passiveImpedanceOfScattering Z_0 S_ideal c j‖ / ‖Z_pcc‖

/-- Perturbation bound showing that the $(c, j)$ entry in the numerator of $\xi_S$ deviates from
$Z_0 [\zeta_L]_{cj}$ by $O(\|S_W\|_2)$ (`bare_jrnl.tex:367-371`). -/
theorem norm_xiSPredictor_sub_zetaL_entry_le {n : Type*} [Fintype n] [DecidableEq n]
    (Z_0 : ℝ) {S_L S_W : Matrix n n ℂ} {G_2 : ℝ} (Z_pcc : ℂ) (c j : n)
    (hS : ‖S_L + S_W‖ < 1) (hG2 : 0 < G_2)
    (hcoerc : ∀ u : EuclideanSpace ℂ n, G_2 * ‖u‖ ≤ ‖(1 - S_L).toEuclideanLin u‖) :
    |xiSPredictor Z_0 (S_L + S_W) Z_pcc c j - ‖(Z_0 : ℂ) * zetaL S_L c j‖ / ‖Z_pcc‖| ≤
      ((2 * |Z_0| / (G_2 * (1 - ‖S_L + S_W‖))) * ‖S_W‖) / ‖Z_pcc‖ := by
  obtain ⟨_, hmat_le⟩ := norm_passiveImpedance_sub_zetaL_le Z_0 hS hG2 hcoerc
  rw [xiSPredictor, ← sub_div, abs_div, abs_norm]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg Z_pcc)
  let D : Matrix n n ℂ :=
    passiveImpedanceOfScattering Z_0 (S_L + S_W) - (Z_0 : ℂ) • zetaL S_L
  have htri :
      |‖passiveImpedanceOfScattering Z_0 (S_L + S_W) c j‖ - ‖(Z_0 : ℂ) * zetaL S_L c j‖| ≤
        ‖D c j‖ := by
    simpa [D] using abs_norm_sub_norm_le
      (passiveImpedanceOfScattering Z_0 (S_L + S_W) c j) ((Z_0 : ℂ) * zetaL S_L c j)
  have hentry_le : ‖D c j‖ ≤ ‖D‖ := by
    let eVec : n → ℂ := fun k ↦ if k = j then 1 else 0
    let ej : EuclideanSpace ℂ n := WithLp.toLp 2 eVec
    have hej_norm : ‖ej‖ = 1 := by
      have hsq : ‖ej‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
        · simp [ej, eVec]
        · intro k _ hkj; simp [ej, eVec, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      nlinarith [norm_nonneg ej]
    have hDcj : (D.toEuclideanLin ej) c = D c j := by
      change (∑ k : n, D c k * eVec k) = D c j
      rw [Finset.sum_eq_single j]
      · simp [eVec]
      · intro k _ hkj; simp [eVec, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h1 : ‖(D.toEuclideanLin ej) c‖ ≤ ‖D.toEuclideanLin ej‖ := by
      have hsq : ‖(D.toEuclideanLin ej) c‖ ^ 2 ≤ ‖D.toEuclideanLin ej‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (f := fun k ↦ ‖(D.toEuclideanLin ej).ofLp k‖ ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ c)
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    rw [hDcj] at h1
    exact h1.trans ((Matrix.norm_toEuclideanLin_le D ej).trans (by rw [hej_norm, mul_one]))
  exact htri.trans (hentry_le.trans hmat_le)

/-- Joint intended-domain non-vacuity witness on a $3 \times 3$ planar regular array
(`N₂ = 3, N₁ = 3`, $2 \times 2$ element mesh blocks `N₀ = 2`, non-empty margin `Fin 2`) matching
Figures 1–3 (`fig:ToepStruct`, `fig:PAcalc`, `fig:4Dillustration`,
`bare_jrnl.tex:173-178, 386-391, 410-415`): simultaneously inhabits a non-Hermitian
complex-symmetric 2-level MBT matrix $Z_A$, nonzero margin coupling $Z_B$, nonsingular partitioned
MoM matrix $Z$, strictly positive-definite block-diagonal preconditioner $P$, and strictly passive
$9$-port scattering decomposition $S = S_L + S_W$ with $\|S\|_2 + \|S_W\|_2 < 1$. -/
theorem exists_planar3x3_mom_and_scattering_model :
    ∃ (Z_A : Matrix (Fin 3 × Fin 3 × Fin 2) (Fin 3 × Fin 3 × Fin 2) ℂ)
      (Z_B : Matrix (Fin 2) (Fin 3 × Fin 3 × Fin 2) ℂ)
      (Z_C : Matrix (Fin 2) (Fin 2) ℂ)
      (S S_L S_W : Matrix (Fin 9) (Fin 9) ℂ),
      IsBlockToeplitz2 Z_A ∧ Z_A.IsSymm ∧ Z_Aᴴ ≠ Z_A ∧ Z_B ≠ 0 ∧
      (momPartitionedMatrix Z_A Z_B Z_C).IsSymm ∧
      IsUnit Z_A ∧ IsUnit (momPartitionedMatrix Z_A Z_B Z_C) ∧
      (momPreconditioner
        (Z_A.submatrix
          (fun ip : (Fin 3 × Fin 3) × Fin 2 ↦ (ip.1.1, ip.1.2, ip.2))
          (fun ip : (Fin 3 × Fin 3) × Fin 2 ↦ (ip.1.1, ip.1.2, ip.2)))
        (Z_B.submatrix id (fun ip : (Fin 3 × Fin 3) × Fin 2 ↦ (ip.1.1, ip.1.2, ip.2)))
        Z_C).PosDef ∧
      S.IsSymm ∧ S = S_L + S_W ∧ S_W ≠ 0 ∧ ‖S‖ + ‖S_W‖ < 1 := by
  let M_A : Matrix (Fin 3 × Fin 3 × Fin 2) (Fin 3 × Fin 3 × Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if |((i.1.1 : ℤ) - (j.1.1 : ℤ))| + |((i.2.1.1 : ℤ) - (j.2.1.1 : ℤ))| = 1 ∧
          i.2.2 = j.2.2 then
        Complex.I / 100
      else
        0
  let Z_A : Matrix (Fin 3 × Fin 3 × Fin 2) (Fin 3 × Fin 3 × Fin 2) ℂ := 1 - M_A
  let Z_B : Matrix (Fin 2) (Fin 3 × Fin 3 × Fin 2) ℂ :=
    Matrix.of fun c i ↦ if c = 0 ∧ i = (0, 0, 0) then Complex.I / 100 else 0
  let Z_C : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hMA_symm : M_A.IsSymm := by
    ext ⟨i₂, i₁, p⟩ ⟨j₂, j₁, q⟩
    simp only [Matrix.transpose_apply, M_A, Matrix.of_apply]
    have habs2 : |((j₂.1 : ℤ) - (i₂.1 : ℤ))| = |((i₂.1 : ℤ) - (j₂.1 : ℤ))| := abs_sub_comm _ _
    have habs1 : |((j₁.1 : ℤ) - (i₁.1 : ℤ))| = |((i₁.1 : ℤ) - (j₁.1 : ℤ))| := abs_sub_comm _ _
    rw [habs2, habs1]
    by_cases hpq : p = q
    · subst hpq; rfl
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp]
  have hZA_symm : Z_A.IsSymm := Matrix.IsSymm.sub Matrix.isSymm_one hMA_symm
  have hZA_mbt : IsBlockToeplitz2 Z_A := by
    rw [isBlockToeplitz2_def]
    intro i j i' j' hd2 hd1
    ext p q
    simp only [block2_apply, Z_A, Matrix.sub_apply, Matrix.one_apply, M_A, Matrix.of_apply,
      hd2, hd1]
    by_cases h0 : (i'.1.1 : ℤ) - (j'.1.1 : ℤ) = 0 ∧ (i'.2.1 : ℤ) - (j'.2.1 : ℤ) = 0
    · have hi : i = j := by
        ext <;> omega
      have hi' : i' = j' := by
        ext <;> omega
      rcases i with ⟨i₂, i₁⟩
      rcases j with ⟨j₂, j₁⟩
      rcases i' with ⟨i₂', i₁'⟩
      rcases j' with ⟨j₂', j₁'⟩
      cases hi
      cases hi'
      simp
    · have hne : ¬ (i.1 = j.1 ∧ i.2 = j.2 ∧ p = q) := by
        rintro ⟨h1, h2, _⟩
        exact h0 ⟨by rw [← hd2, h1]; ring, by rw [← hd1, h2]; ring⟩
      have hne' : ¬ (i'.1 = j'.1 ∧ i'.2 = j'.2 ∧ p = q) := by
        rintro ⟨h1, h2, _⟩
        exact h0 ⟨by rw [h1]; ring, by rw [h2]; ring⟩
      have heq1 : ((i.1, i.2, p) = (j.1, j.2, q)) ↔ False := by
        simp only [Prod.mk.injEq, iff_false]
        exact hne
      have heq2 : ((i'.1, i'.2, p) = (j'.1, j'.2, q)) ↔ False := by
        simp only [Prod.mk.injEq, iff_false]
        exact hne'
      simp [heq1, heq2]
  have hZA_notH : Z_Aᴴ ≠ Z_A := by
    intro hH
    have hentry := congrFun (congrFun hH (1, 0, 0)) (0, 0, 0)
    have hval1 : Z_Aᴴ (1, 0, 0) (0, 0, 0) = Complex.I / 100 := by
      simp [Z_A, M_A]
      ring
    have hval2 : Z_A (1, 0, 0) (0, 0, 0) = -Complex.I / 100 := by
      simp [Z_A, M_A]
      ring
    rw [hval1, hval2] at hentry
    have him := congrArg Complex.im hentry
    simp at him
    linarith
  have hZB_ne : Z_B ≠ 0 := by
    intro h0
    have hentry := congrFun (congrFun h0 0) (0, 0, 0)
    simp [Z_B, Complex.I_ne_zero] at hentry
  have hMA_norm : ‖M_A‖ < 1 := by
    have hle : ‖M_A‖ ≤ 1 / 5 := by
      refine opNorm_le_of_sum_norm_sq_le M_A (by norm_num) ?_
      have hentry_le (i j : Fin 3 × Fin 3 × Fin 2) : ‖M_A i j‖ ^ 2 ≤ 1 / 10000 := by
        simp only [M_A, Matrix.of_apply]
        split_ifs
        · rw [norm_div, Complex.norm_I]
          norm_num
        · norm_num
      calc
        ∑ i : Fin 3 × Fin 3 × Fin 2, ∑ j : Fin 3 × Fin 3 × Fin 2, ‖M_A i j‖ ^ 2
            ≤ ∑ _i : Fin 3 × Fin 3 × Fin 2, ∑ _j : Fin 3 × Fin 3 × Fin 2, (1 / 10000 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_le i j
        _ = 324 / 10000 := by norm_num
        _ ≤ (1 / 5 : ℝ) ^ 2 := by norm_num
    linarith
  have hZA_unit : IsUnit Z_A := isUnit_one_sub_of_norm_lt_one hMA_norm
  let E_full :
      Matrix ((Fin 3 × Fin 3 × Fin 2) ⊕ Fin 2) ((Fin 3 × Fin 3 × Fin 2) ⊕ Fin 2) ℂ :=
    Matrix.fromBlocks M_A (-Z_Bᵀ) (-Z_B) 0
  have hZ_eq : momPartitionedMatrix Z_A Z_B Z_C = 1 - E_full := by
    ext r s
    cases r <;> cases s <;>
      simp [momPartitionedMatrix_def, Z_A, Z_C, E_full, Matrix.one_apply]
  have hE_norm : ‖E_full‖ < 1 := by
    have hle : ‖E_full‖ ≤ 1 / 4 := by
      refine opNorm_le_of_sum_norm_sq_le E_full (by norm_num) ?_
      have hentry_le (r s : (Fin 3 × Fin 3 × Fin 2) ⊕ Fin 2) :
          ‖E_full r s‖ ^ 2 ≤ 1 / 10000 := by
        cases r with
        | inl i =>
          cases s with
          | inl j =>
            simp only [E_full, Matrix.fromBlocks_apply₁₁, M_A, Matrix.of_apply]
            split_ifs
            · rw [norm_div, Complex.norm_I]; norm_num
            · norm_num
          | inr d =>
            simp only [E_full, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
              Matrix.transpose_apply, norm_neg, Z_B, Matrix.of_apply]
            split_ifs
            · rw [norm_div, Complex.norm_I]; norm_num
            · norm_num
        | inr c =>
          cases s with
          | inl j =>
            simp only [E_full, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, norm_neg,
              Z_B, Matrix.of_apply]
            split_ifs
            · rw [norm_div, Complex.norm_I]; norm_num
            · norm_num
          | inr d =>
            simp [E_full]
      calc
        ∑ r : (Fin 3 × Fin 3 × Fin 2) ⊕ Fin 2,
            ∑ s : (Fin 3 × Fin 3 × Fin 2) ⊕ Fin 2, ‖E_full r s‖ ^ 2
            ≤ ∑ _r : (Fin 3 × Fin 3 × Fin 2) ⊕ Fin 2,
                ∑ _s : (Fin 3 × Fin 3 × Fin 2) ⊕ Fin 2, (1 / 10000 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hentry_le r s
        _ = 400 / 10000 := by norm_num
        _ ≤ (1 / 4 : ℝ) ^ 2 := by norm_num
    linarith
  have hZ_unit : IsUnit (momPartitionedMatrix Z_A Z_B Z_C) := by
    rw [hZ_eq]
    exact isUnit_one_sub_of_norm_lt_one hE_norm
  have hZ_symm : (momPartitionedMatrix Z_A Z_B Z_C).IsSymm :=
    (isSymm_momPartitionedMatrix_iff Z_A Z_B Z_C).mpr ⟨hZA_symm, Matrix.isSymm_one⟩
  let eAssoc : (Fin 3 × Fin 3) × Fin 2 ≃ Fin 3 × Fin 3 × Fin 2 :=
    Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 2)
  have hZA_sub_unit :
      IsUnit (Z_A.submatrix eAssoc eAssoc) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det Z_A).mp hZA_unit
  let eSum : ((Fin 3 × Fin 3) × Fin 2) ⊕ Fin 2 ≃ (Fin 3 × Fin 3 × Fin 2) ⊕ Fin 2 :=
    Equiv.sumCongr eAssoc (Equiv.refl (Fin 2))
  have hZ_sub_eq :
      momPartitionedMatrix
          (Z_A.submatrix eAssoc eAssoc)
          (Z_B.submatrix id eAssoc)
          Z_C =
        (momPartitionedMatrix Z_A Z_B Z_C).submatrix eSum eSum := by
    ext r s
    cases r <;> cases s <;> simp [momPartitionedMatrix_def, eSum]
  have hZ_sub_unit :
      IsUnit
        (momPartitionedMatrix
          (Z_A.submatrix eAssoc eAssoc)
          (Z_B.submatrix id eAssoc)
          Z_C) := by
    rw [hZ_sub_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hZ_unit
  have hP_posDef := posDef_momPreconditioner hZA_sub_unit hZ_sub_unit
  let S_L : Matrix (Fin 9) (Fin 9) ℂ :=
    Matrix.of fun i j ↦ if i = j then (1 / 10 : ℂ) else 0
  let S_W : Matrix (Fin 9) (Fin 9) ℂ :=
    Matrix.of fun i j ↦
      if (i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0) then (1 / 100 : ℂ) else 0
  let S : Matrix (Fin 9) (Fin 9) ℂ := S_L + S_W
  have hS_symm : S.IsSymm := by
    ext i j
    simp only [S, Matrix.transpose_apply, Matrix.add_apply, S_L, S_W, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, zero_add]
      by_cases h08 : (j = 0 ∧ i = 8) ∨ (j = 8 ∧ i = 0)
      · have h80 : (i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0) := by tauto
        simp [h08, h80]
      · have h80 : ¬ ((i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0)) := by tauto
        simp [h08, h80]
  have hSW_ne : S_W ≠ 0 := by
    intro h0
    have hentry := congrFun (congrFun h0 0) 8
    simp [S_W] at hentry
  have hSW_le : ‖S_W‖ ≤ 1 / 10 := by
    refine opNorm_le_of_sum_norm_sq_le S_W (by norm_num) ?_
    have hentry_le (i j : Fin 9) : ‖S_W i j‖ ^ 2 ≤ 1 / 10000 := by
      simp only [S_W, Matrix.of_apply]
      split_ifs <;> norm_num
    calc
      ∑ i : Fin 9, ∑ j : Fin 9, ‖S_W i j‖ ^ 2
          ≤ ∑ _i : Fin 9, ∑ _j : Fin 9, (1 / 10000 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_le i j
      _ = 81 / 10000 := by norm_num
      _ ≤ (1 / 10 : ℝ) ^ 2 := by norm_num
  have hSL_le : ‖S_L‖ ≤ 3 / 10 := by
    refine opNorm_le_of_sum_norm_sq_le S_L (by norm_num) ?_
    have hsum : (∑ i : Fin 9, ∑ j : Fin 9, ‖S_L i j‖ ^ 2) = 9 / 100 := by
      have hentry (i j : Fin 9) :
          ‖S_L i j‖ ^ 2 = if i = j then (1 / 100 : ℝ) else 0 := by
        simp only [S_L, Matrix.of_apply]
        split_ifs <;> norm_num
      simp_rw [hentry]
      simp
      norm_num
    rw [hsum]
    norm_num
  have hS_add_lt : ‖S‖ + ‖S_W‖ < 1 := by
    have hS_le : ‖S‖ ≤ ‖S_L‖ + ‖S_W‖ := norm_add_le S_L S_W
    linarith
  exact ⟨Z_A, Z_B, Z_C, S, S_L, S_W, hZA_mbt, hZA_symm, hZA_notH, hZB_ne,
    hZ_symm, hZA_unit, hZ_unit, hP_posDef, hS_symm, rfl, hSW_ne, hS_add_lt⟩

end

end Papers.arxiv_2608_17844
