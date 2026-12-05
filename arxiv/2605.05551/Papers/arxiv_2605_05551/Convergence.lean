module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Li, Lingsheng Meng, "The double
   splitting iteration method for solving the large indefinite least squares problem",
   arXiv:2605.05551 (v1), https://arxiv.org/abs/2605.05551v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2605_05551.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Spectral Analysis and Unconditional Convergence of the Double Splitting Method

This module formalizes Young's quadratic root modulus criterion, the spectral radius analysis of
the double splitting (DS) block iteration operator $W$, the unconditional convergence theorem for
all $\alpha > 0$ and arbitrary initial guesses, the total least squares (TLS) specialization, and
an explicit non-degenerate intended-domain witness from Li and Meng (`arXiv:2605.05551v1`,
Sections 2 and 3).

## Main declarations

- `Papers.arxiv_2605_05551.young_quadratic_roots_norm_lt_one_iff`: Young's necessary and
  sufficient condition $|q| < 1 \wedge |p| < 1 + q$ for all complex roots of $z^2 - p z + q = 0$ to
  lie strictly inside the unit disk.
- `Papers.arxiv_2605_05551.dsIterMatrix_mulVec_eq_smul_iff`: equivalence between eigenpairs of
  $W$ and the coupled block eigenvalue system (2.5).
- `Papers.arxiv_2605_05551.dsIterMatrix_eigenvalue_quadratic`: reduction of any complex
  eigenvalue $\mu$ of $W$ to the Rayleigh-quotient quadratic equation (2.7).
- `Papers.arxiv_2605_05551.dsIterMatrix_eigenvalue_norm_lt_one`,
  `Papers.arxiv_2605_05551.spectralRadius_dsIterMatrix_lt_one`: proof that $\rho(W) < 1$ for
  every $\alpha > 0$ whenever $A^T J A$ is symmetric positive definite.
- `Papers.arxiv_2605_05551.tendsto_dsIterate_atTop`,
  `Papers.arxiv_2605_05551.tendsto_dsIterate_isLeast_ilsObjective`: Theorem 2.1, proving
  unconditional convergence of the DS iteration to the unique solution of the normal equation (1.2)
  and unique global minimizer of the ILS problem (1.1).
- `Papers.arxiv_2605_05551.tls_normalMatrix_and_rhs_eq`,
  `Papers.arxiv_2605_05551.tendsto_dsIterate_tls`: Example 3.2 total least squares equivalence.
- `Papers.arxiv_2605_05551.exists_nondegenerate_ds_ils_instance`: concrete $2 \times 2$
  non-degenerate indefinite least squares witness.

## Source correspondence

- `DS_Iteration.tex` (`arXiv:2605.05551v1`), Lemma 2.1, Equations (2.5), (2.6),
  (2.7), Theorem 2.1, and Example 3.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05551

open Filter Matrix Polynomial Topology

/-! ### Lemma 2.1: Quadratic root modulus criterion (Young 1971) -/

section QuadraticRoots

private lemma quadratic_factor_no_zero_on_Icc
    {p q : ℝ} {z₁ z₂ : ℂ} (hsum : z₁ + z₂ = (p : ℂ)) (hprod : z₁ * z₂ = (q : ℂ))
    (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) {s : ℝ} (hs : |s| = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 + s * t * p + t ^ 2 * q ≠ 0 := by
  intro hzero
  have hcast : ((1 + s * t * p + t ^ 2 * q : ℝ) : ℂ) = 0 := by exact_mod_cast hzero
  have hs2 : (s : ℂ) ^ 2 = 1 := by
    have hs2r : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
    exact_mod_cast hs2r
  have hfac :
      ((1 + s * t * p + t ^ 2 * q : ℝ) : ℂ) =
        (1 + (s : ℂ) * (t : ℂ) * z₁) * (1 + (s : ℂ) * (t : ℂ) * z₂) := by
    push_cast
    linear_combination -(s : ℂ) * (t : ℂ) * hsum - (t : ℂ) ^ 2 * hprod -
      (t : ℂ) ^ 2 * z₁ * z₂ * hs2
  rw [hfac, mul_eq_zero] at hcast
  have tabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  rcases hcast with h1 | h2
  · have heq1 : (s : ℂ) * (t : ℂ) * z₁ = -1 := eq_neg_of_add_eq_zero_right h1
    have hnorm1 : ‖(s : ℂ) * (t : ℂ) * z₁‖ = 1 := by rw [heq1, norm_neg, norm_one]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hs, one_mul] at hnorm1
    nlinarith [abs_nonneg t, norm_nonneg z₁]
  · have heq2 : (s : ℂ) * (t : ℂ) * z₂ = -1 := eq_neg_of_add_eq_zero_right h2
    have hnorm2 : ‖(s : ℂ) * (t : ℂ) * z₂‖ = 1 := by rw [heq2, norm_neg, norm_one]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hs, one_mul] at hnorm2
    nlinarith [abs_nonneg t, norm_nonneg z₂]

/-- **Young's quadratic root modulus criterion** (`DS_Iteration.tex`, Lemma 2.1, citing Young
1971): both complex roots of the real quadratic equation $z^2 - p z + q = 0$ satisfy $|z| < 1$
if and only if $|q| < 1$ and $|p| < 1 + q$. -/
theorem young_quadratic_roots_norm_lt_one_iff (p q : ℝ) :
    (∀ z : ℂ, z ^ 2 - (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < 1) ↔
      |q| < 1 ∧ |p| < 1 + q := by
  refine ⟨fun hroots ↦ ?_, fun ⟨hq, hp⟩ z hz ↦ ?_⟩
  · let P : ℂ[X] := X ^ 2 - C (p : ℂ) * X + C (q : ℂ)
    have hdeg : P.degree ≠ 0 := by
      have hnat : P.natDegree = 2 := by
        dsimp [P]
        compute_degree!
      rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hnat; omega), hnat]
      decide
    obtain ⟨z₁, hz₁_eval⟩ := IsAlgClosed.exists_root P hdeg
    have hz₁_root : z₁ ^ 2 - (p : ℂ) * z₁ + (q : ℂ) = 0 := by
      simpa [P] using hz₁_eval
    set z₂ : ℂ := (p : ℂ) - z₁
    have hz₂_root : z₂ ^ 2 - (p : ℂ) * z₂ + (q : ℂ) = 0 := by
      dsimp [z₂]; linear_combination hz₁_root
    have hz₁ : ‖z₁‖ < 1 := hroots z₁ hz₁_root
    have hz₂ : ‖z₂‖ < 1 := hroots z₂ hz₂_root
    have hsum : z₁ + z₂ = (p : ℂ) := by dsimp [z₂]; ring
    have hprod : z₁ * z₂ = (q : ℂ) := by dsimp [z₂]; linear_combination -hz₁_root
    have hq : |q| < 1 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hprod, norm_mul]
      nlinarith [norm_nonneg z₁, norm_nonneg z₂]
    have hneg_pos : 0 < 1 - p + q := by
      by_contra hle
      push Not at hle
      let f : ℝ → ℝ := fun t ↦ 1 + (-1) * t * p + t ^ 2 * q
      have h0 : f 0 = 1 := by simp [f]
      have h1 : f 1 ≤ 0 := by simp [f]; linarith
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ))
        (by fun_prop : Continuous f).continuousOn ⟨h1, by linarith⟩
      exact quadratic_factor_no_zero_on_Icc hsum hprod hz₁ hz₂ (by norm_num) ht hft
    have hpos_pos : 0 < 1 + p + q := by
      by_contra hle
      push Not at hle
      let g : ℝ → ℝ := fun t ↦ 1 + 1 * t * p + t ^ 2 * q
      have h0 : g 0 = 1 := by simp [g]
      have h1 : g 1 ≤ 0 := by simp [g]; linarith
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ))
        (by fun_prop : Continuous g).continuousOn ⟨h1, by linarith⟩
      exact quadratic_factor_no_zero_on_Icc hsum hprod hz₁ hz₂ (by norm_num) ht hgt
    exact ⟨hq, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have hq_lt : q < 1 := (abs_lt.mp hq).2
    have hp1 : 0 < 1 - p + q := by linarith [(abs_lt.mp hp).2]
    have hp2 : 0 < 1 + p + q := by linarith [(abs_lt.mp hp).1]
    rcases eq_or_ne z.im 0 with hy | hy
    · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hy
      have hre : z.re ^ 2 - p * z.re + q = 0 := by
        have hre0 : (z ^ 2 - (p : ℂ) * z + (q : ℂ)).re = 0 := by rw [hz]; simp
        have hre_id :
            (z ^ 2 - (p : ℂ) * z + (q : ℂ)).re = z.re ^ 2 - p * z.re + q := by
          simp [sq, hy]
        linarith
      have hlt_one : z.re < 1 := by
        by_contra hge
        push Not at hge
        have h0 : 0 ≤ z.re - 1 := sub_nonneg.mpr hge
        have h2p : 0 < 2 - p := by linarith
        nlinarith [sq_nonneg (z.re - 1)]
      have hgt_neg_one : -1 < z.re := by
        by_contra hle
        push Not at hle
        have h0 : 0 ≤ -z.re - 1 := by linarith
        have h2p : 0 < 2 + p := by linarith
        nlinarith [sq_nonneg (-z.re - 1)]
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hgt_neg_one, hlt_one⟩
    · have him0 : (z ^ 2 - (p : ℂ) * z + (q : ℂ)).im = 0 := by rw [hz]; simp
      have him_id : (z ^ 2 - (p : ℂ) * z + (q : ℂ)).im = (2 * z.re - p) * z.im := by
        simp [sq]; ring
      have hp_eq : p = 2 * z.re := by
        have hmul : (2 * z.re - p) * z.im = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | hy0
        · linarith
        · exact absurd hy0 hy
      have hre0 : (z ^ 2 - (p : ℂ) * z + (q : ℂ)).re = 0 := by rw [hz]; simp
      have hre_id :
          (z ^ 2 - (p : ℂ) * z + (q : ℂ)).re = z.re ^ 2 - z.im ^ 2 - p * z.re + q := by
        simp [sq]
      have hnormSq_eq : z.re ^ 2 + z.im ^ 2 = q := by nlinarith
      have hsq_lt : ‖z‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith
      nlinarith [norm_nonneg z]

end QuadraticRoots

/-! ### Eigenvalue analysis and spectral radius of the DS iteration matrix -/

section SpectralAnalysis

variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]

/-- **Block eigenvalue system (Equation (2.5))**: $(\mu, [\ell_1; \ell_2])$ is an eigenpair of the
complexified DS iteration matrix $W$ if and only if $R \ell_1 + S \ell_2 = \mu P \ell_1$ and
$\ell_1 = \mu \ell_2$. -/
theorem dsIterMatrix_mulVec_eq_smul_iff
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} {α : ℝ} (hα : 0 < α)
    (μ : ℂ) (ℓ₁ ℓ₂ : n → ℂ) :
    ((dsIterMatrix A₁ A₂ α).map Complex.ofReal) *ᵥ Sum.elim ℓ₁ ℓ₂ = μ • Sum.elim ℓ₁ ℓ₂ ↔
      ((dsR A₂).map Complex.ofReal *ᵥ ℓ₁ + (dsS α).map Complex.ofReal *ᵥ ℓ₂ =
          μ • ((dsP A₁ α).map Complex.ofReal *ᵥ ℓ₁)) ∧
        ℓ₁ = μ • ℓ₂ := by
  have hP_unit : IsUnit ((dsP A₁ α).map Complex.ofReal) :=
    Matrix.isUnit_map_ofReal_iff.mpr (isUnit_dsP A₁ hα)
  have hP_inv : ((dsP A₁ α).map Complex.ofReal)⁻¹ = (dsP A₁ α)⁻¹.map Complex.ofReal :=
    Matrix.inv_map_ofReal (isUnit_dsP A₁ hα)
  have htop :
      (fun i : n ↦ (((dsIterMatrix A₁ A₂ α).map Complex.ofReal) *ᵥ Sum.elim ℓ₁ ℓ₂) (Sum.inl i)) =
        ((dsP A₁ α).map Complex.ofReal)⁻¹ *ᵥ
          ((dsR A₂).map Complex.ofReal *ᵥ ℓ₁ + (dsS α).map Complex.ofReal *ᵥ ℓ₂) := by
    rw [hP_inv, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    ext i
    simp [dsIterMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply,
      Finset.sum_mul]
  have hbot :
      (fun i : n ↦ (((dsIterMatrix A₁ A₂ α).map Complex.ofReal) *ᵥ Sum.elim ℓ₁ ℓ₂) (Sum.inr i)) =
        ℓ₁ := by
    ext i
    simp [dsIterMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
      apply_ite]
  refine ⟨fun heig ↦ ?_, fun ⟨heq1, heq2⟩ ↦ ?_⟩
  · have h1 :
        ((dsP A₁ α).map Complex.ofReal)⁻¹ *ᵥ
          ((dsR A₂).map Complex.ofReal *ᵥ ℓ₁ + (dsS α).map Complex.ofReal *ᵥ ℓ₂) =
        μ • ℓ₁ := by
      rw [← htop]
      ext i
      exact congr_fun heig (Sum.inl i)
    have h2 : ℓ₁ = μ • ℓ₂ := by
      rw [← hbot]
      ext i
      exact congr_fun heig (Sum.inr i)
    have h1' :
        (dsR A₂).map Complex.ofReal *ᵥ ℓ₁ + (dsS α).map Complex.ofReal *ᵥ ℓ₂ =
          μ • ((dsP A₁ α).map Complex.ofReal *ᵥ ℓ₁) := by
      have hmul := congr_arg (((dsP A₁ α).map Complex.ofReal) *ᵥ ·) h1
      rw [mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP_unit),
        one_mulVec, mulVec_smul] at hmul
      exact hmul
    exact ⟨h1', h2⟩
  · ext i
    rcases i with i | i
    · have h1' :
          ((dsP A₁ α).map Complex.ofReal)⁻¹ *ᵥ
            ((dsR A₂).map Complex.ofReal *ᵥ ℓ₁ + (dsS α).map Complex.ofReal *ᵥ ℓ₂) =
          μ • ℓ₁ := by
        rw [heq1, ← mulVec_smul, mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP_unit), one_mulVec]
      have htop_i := congr_fun htop i
      have h1'_i := congr_fun h1' i
      simpa using htop_i.trans h1'_i
    · have hbot_i := congr_fun hbot i
      have heq2_i := congr_fun heq2 i
      simpa using hbot_i.trans heq2_i

/-- **Exclusion of unit eigenvalue ($\mu \neq 1$)**: when $\alpha > 0$ and $A^T J A$ is symmetric
positive definite, $1$ cannot be an eigenvalue of $W$, and the lower block $\ell_2$ of any
eigenvector is nonzero. -/
theorem dsIterMatrix_eigenvalue_ne_one_and_lower_ne_zero
    [DecidableEq p] [DecidableEq q]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} {α : ℝ} (hα : 0 < α)
    (hSPD : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef)
    {μ : ℂ} {ℓ₁ ℓ₂ : n → ℂ} (hℓ : Sum.elim ℓ₁ ℓ₂ ≠ 0)
    (heig : ((dsIterMatrix A₁ A₂ α).map Complex.ofReal) *ᵥ Sum.elim ℓ₁ ℓ₂ = μ • Sum.elim ℓ₁ ℓ₂) :
    μ ≠ 1 ∧ ℓ₂ ≠ 0 := by
  obtain ⟨heq1, heq2⟩ := (dsIterMatrix_mulVec_eq_smul_iff hα μ ℓ₁ ℓ₂).mp heig
  have hℓ₂ : ℓ₂ ≠ 0 := by
    intro h0
    apply hℓ
    ext i
    rcases i with i | i <;> simp [heq2, h0]
  refine ⟨fun hμ1 ↦ ?_, hℓ₂⟩
  subst hμ1
  rw [one_smul] at heq1 heq2
  rw [heq2] at heq1
  have hker :
      (((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).map Complex.ofReal) *ᵥ ℓ₂ = 0 := by
    rw [← dsP_sub_dsR_sub_dsS A₁ A₂ α]
    have hmap :
        (dsP A₁ α - dsR A₂ - dsS α).map Complex.ofReal =
          (dsP A₁ α).map Complex.ofReal - (dsR A₂).map Complex.ofReal -
            (dsS α).map Complex.ofReal := by
      ext i j; simp
    rw [hmap, sub_mulVec, sub_mulVec, ← heq1]
    abel
  have hunit : IsUnit (((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).map Complex.ofReal) :=
    Matrix.isUnit_map_ofReal_iff.mpr hSPD.isUnit
  have h0 : ℓ₂ = 0 := by
    have hmul := congr_arg
      ((((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).map Complex.ofReal)⁻¹ *ᵥ ·) hker
    rw [mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit),
      one_mulVec, mulVec_zero] at hmul
    exact hmul
  exact hℓ₂ h0

/-- **Rayleigh-quotient quadratic equation (Equations (2.6)–(2.7))**: every complex eigenvalue
$\mu$ of $W$ with eigenvector $[\ell_1; \ell_2]$ satisfies
$\mu^2 - \frac{a_2}{\alpha + a_1} \mu - \frac{\alpha}{\alpha + a_1} = 0$,
where $0 \le a_2 < a_1$ are the complex Rayleigh quotients of $A_2^T A_2$ and $A_1^T A_1$ at
$\ell_2 \neq 0$. -/
theorem dsIterMatrix_eigenvalue_quadratic
    [DecidableEq p] [DecidableEq q]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} {α : ℝ} (hα : 0 < α)
    (hSPD : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef)
    {μ : ℂ} {ℓ₁ ℓ₂ : n → ℂ} (hℓ : Sum.elim ℓ₁ ℓ₂ ≠ 0)
    (heig : ((dsIterMatrix A₁ A₂ α).map Complex.ofReal) *ᵥ Sum.elim ℓ₁ ℓ₂ = μ • Sum.elim ℓ₁ ℓ₂) :
    let a₁ := (A₁ᵀ * A₁).complexRayleighQuotient ℓ₂
    let a₂ := (A₂ᵀ * A₂).complexRayleighQuotient ℓ₂
    0 ≤ a₂ ∧ a₂ < a₁ ∧ 0 < α + a₁ ∧
      μ ^ 2 - ((a₂ / (α + a₁) : ℝ) : ℂ) * μ + ((-α / (α + a₁) : ℝ) : ℂ) = 0 := by
  obtain ⟨_, hℓ₂⟩ := dsIterMatrix_eigenvalue_ne_one_and_lower_ne_zero hα hSPD hℓ heig
  obtain ⟨heq1, heq2⟩ := (dsIterMatrix_mulVec_eq_smul_iff hα μ ℓ₁ ℓ₂).mp heig
  rw [heq2, mulVec_smul, mulVec_smul, smul_smul, ← sq] at heq1
  have hpencil :
      ((μ ^ 2) • (dsP A₁ α).map Complex.ofReal *ᵥ ℓ₂ -
        μ • (dsR A₂).map Complex.ofReal *ᵥ ℓ₂ -
        (dsS α).map Complex.ofReal *ᵥ ℓ₂) = 0 := by
    rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm]
    exact heq1.symm
  have hinner0 :
      star ℓ₂ ⬝ᵥ
        ((μ ^ 2) • (dsP A₁ α).map Complex.ofReal *ᵥ ℓ₂ -
          μ • (dsR A₂).map Complex.ofReal *ᵥ ℓ₂ -
          (dsS α).map Complex.ofReal *ᵥ ℓ₂) = 0 := by
    rw [hpencil, dotProduct_zero]
  have hsymm_A1 : (A₁ᵀ * A₁).IsSymm := (posDef_transpose_mul_of_posDef_normal hSPD).1
  have hsymm_A2 : (A₂ᵀ * A₂).IsSymm := (posSemidef_dsR A₂).1
  have hP_quad :
      star ℓ₂ ⬝ᵥ ((dsP A₁ α).map Complex.ofReal *ᵥ ℓ₂) =
        (((α * Matrix.complexNormSq ℓ₂ + (A₁ᵀ * A₁).complexQuadForm ℓ₂ : ℝ)) : ℂ) := by
    have hP_map :
        (dsP A₁ α).map Complex.ofReal =
          (α : ℂ) • (1 : Matrix n n ℂ) + (A₁ᵀ * A₁).map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [dsP_def, hij]
    rw [hP_map, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      Matrix.star_dotProduct_self_eq_ofReal_complexNormSq,
      hsymm_A1.star_dotProduct_map_ofReal_mulVec_eq_ofReal]
    push_cast; ring
  have hR_quad :
      star ℓ₂ ⬝ᵥ ((dsR A₂).map Complex.ofReal *ᵥ ℓ₂) =
        (((A₂ᵀ * A₂).complexQuadForm ℓ₂ : ℝ) : ℂ) := by
    simpa [dsR_def] using hsymm_A2.star_dotProduct_map_ofReal_mulVec_eq_ofReal ℓ₂
  have hS_quad :
      star ℓ₂ ⬝ᵥ ((dsS α).map Complex.ofReal *ᵥ ℓ₂) =
        ((α * Matrix.complexNormSq ℓ₂ : ℝ) : ℂ) := by
    have hS_map : (dsS α).map Complex.ofReal = (α : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [dsS_def, hij]
    rw [hS_map, smul_mulVec, one_mulVec, dotProduct_smul,
      Matrix.star_dotProduct_self_eq_ofReal_complexNormSq]
    push_cast; ring
  rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    hP_quad, hR_quad, hS_quad] at hinner0
  have hnsq_pos : 0 < Matrix.complexNormSq ℓ₂ := Matrix.complexNormSq_pos_iff.mpr hℓ₂
  have hnsq_ne : (Matrix.complexNormSq ℓ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnsq_pos.ne'
  dsimp only
  have ha₂_nonneg : 0 ≤ (A₂ᵀ * A₂).complexRayleighQuotient ℓ₂ := by
    rw [Matrix.complexRayleighQuotient_def]
    exact div_nonneg ((posSemidef_dsR A₂).complexQuadForm_nonneg ℓ₂) hnsq_pos.le
  have hdiff_pos :
      0 < (A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ - (A₂ᵀ * A₂).complexRayleighQuotient ℓ₂ := by
    have hdiff_q :
        ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).complexQuadForm ℓ₂ =
          (A₁ᵀ * A₁).complexQuadForm ℓ₂ - (A₂ᵀ * A₂).complexQuadForm ℓ₂ := by
      rw [ilsMatrix_transpose_mul_signature_mul, Matrix.complexQuadForm_def,
        Matrix.complexQuadForm_def, Matrix.complexQuadForm_def]
      have hsub_map :
          (A₁ᵀ * A₁ - A₂ᵀ * A₂).map Complex.ofReal =
            (A₁ᵀ * A₁).map Complex.ofReal - (A₂ᵀ * A₂).map Complex.ofReal := by
        ext i j; simp
      rw [hsub_map, sub_mulVec, dotProduct_sub, Complex.sub_re]
    have hpos_rq :
        0 < ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).complexRayleighQuotient ℓ₂ :=
      hSPD.complexRayleighQuotient_pos hℓ₂
    rw [Matrix.complexRayleighQuotient_def, hdiff_q, sub_div] at hpos_rq
    rw [Matrix.complexRayleighQuotient_def, Matrix.complexRayleighQuotient_def]
    exact hpos_rq
  have hden_pos : 0 < α + (A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ := by linarith
  have hden_ne : ((α + (A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hq1_eq :
      ((A₁ᵀ * A₁).complexQuadForm ℓ₂ : ℂ) =
        ((A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ : ℂ) * (Matrix.complexNormSq ℓ₂ : ℂ) := by
    have h1 :
        (A₁ᵀ * A₁).complexQuadForm ℓ₂ =
          (A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ * Matrix.complexNormSq ℓ₂ := by
      rw [Matrix.complexRayleighQuotient_def, div_mul_cancel₀ _ hnsq_pos.ne']
    exact_mod_cast h1
  have hq2_eq :
      ((A₂ᵀ * A₂).complexQuadForm ℓ₂ : ℂ) =
        ((A₂ᵀ * A₂).complexRayleighQuotient ℓ₂ : ℂ) * (Matrix.complexNormSq ℓ₂ : ℂ) := by
    have h2 :
        (A₂ᵀ * A₂).complexQuadForm ℓ₂ =
          (A₂ᵀ * A₂).complexRayleighQuotient ℓ₂ * Matrix.complexNormSq ℓ₂ := by
      rw [Matrix.complexRayleighQuotient_def, div_mul_cancel₀ _ hnsq_pos.ne']
    exact_mod_cast h2
  have hpoly_scaled :
      (((α + (A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ : ℝ) : ℂ) * μ ^ 2 -
          ((A₂ᵀ * A₂).complexRayleighQuotient ℓ₂ : ℂ) * μ - (α : ℂ)) *
        (Matrix.complexNormSq ℓ₂ : ℂ) = 0 := by
    rw [← hinner0, smul_eq_mul, smul_eq_mul]
    push_cast
    rw [hq1_eq, hq2_eq]
    ring
  have hpoly :
      ((α + (A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ : ℝ) : ℂ) * μ ^ 2 -
        ((A₂ᵀ * A₂).complexRayleighQuotient ℓ₂ : ℂ) * μ - (α : ℂ) = 0 :=
    (mul_eq_zero.mp hpoly_scaled).resolve_right hnsq_ne
  refine ⟨ha₂_nonneg, by linarith, hden_pos, ?_⟩
  apply mul_left_cancel₀ hden_ne
  push_cast at hpoly ⊢
  have hdiv1 :
      ((α : ℂ) + ((A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ : ℂ)) *
        (((A₂ᵀ * A₂).complexRayleighQuotient ℓ₂ : ℂ) /
          ((α : ℂ) + ((A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ : ℂ))) =
      ((A₂ᵀ * A₂).complexRayleighQuotient ℓ₂ : ℂ) :=
    mul_div_cancel₀ _ (by exact_mod_cast hden_pos.ne')
  have hdiv2 :
      ((α : ℂ) + ((A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ : ℂ)) *
        (-(α : ℂ) / ((α : ℂ) + ((A₁ᵀ * A₁).complexRayleighQuotient ℓ₂ : ℂ))) =
      -(α : ℂ) :=
    mul_div_cancel₀ _ (by exact_mod_cast hden_pos.ne')
  linear_combination hpoly - μ * hdiv1 + hdiv2

/-- Every complex eigenvalue $\mu$ of the DS iteration matrix $W$ satisfies $|\mu| < 1$ for all
$\alpha > 0$ whenever $A^T J A$ is symmetric positive definite. -/
theorem dsIterMatrix_eigenvalue_norm_lt_one
    [DecidableEq p] [DecidableEq q]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} {α : ℝ} (hα : 0 < α)
    (hSPD : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef)
    (μ : ℂ) (ℓ : n ⊕ n → ℂ) (hℓ : ℓ ≠ 0)
    (heig : ((dsIterMatrix A₁ A₂ α).map Complex.ofReal) *ᵥ ℓ = μ • ℓ) :
    ‖μ‖ < 1 := by
  have hℓ_split : ℓ = Sum.elim (ℓ ∘ Sum.inl) (ℓ ∘ Sum.inr) := by
    ext i; rcases i with i | i <;> rfl
  rw [hℓ_split] at hℓ heig
  obtain ⟨ha₂, ha₂_lt, hden_pos, hquad⟩ :=
    dsIterMatrix_eigenvalue_quadratic hα hSPD hℓ heig
  set a₁ := (A₁ᵀ * A₁).complexRayleighQuotient (ℓ ∘ Sum.inr)
  set a₂ := (A₂ᵀ * A₂).complexRayleighQuotient (ℓ ∘ Sum.inr)
  set p_c := a₂ / (α + a₁)
  set q_c := -α / (α + a₁)
  refine (young_quadratic_roots_norm_lt_one_iff p_c q_c).mpr ⟨?_, ?_⟩ μ hquad
  · rw [abs_lt]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hden_pos]; linarith
    · rw [div_lt_iff₀ hden_pos]; linarith
  · have hp_nonneg : 0 ≤ p_c := div_nonneg ha₂ hden_pos.le
    rw [abs_of_nonneg hp_nonneg]
    have h1q : 1 + q_c = a₁ / (α + a₁) := by
      dsimp [q_c]
      rw [one_add_div hden_pos.ne']
      ring
    rw [h1q]
    exact div_lt_div_of_pos_right ha₂_lt hden_pos

/-- **Spectral radius bound ($\rho(W) < 1$)**: for every $\alpha > 0$ and every ILS problem with
$A^T J A \succ 0$, the spectral radius of the DS iteration matrix $W$ is strictly less than $1$. -/
theorem spectralRadius_dsIterMatrix_lt_one
    [DecidableEq p] [DecidableEq q]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} {α : ℝ} (hα : 0 < α)
    (hSPD : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef) :
    spectralRadius ℂ ((dsIterMatrix A₁ A₂ α).map Complex.ofReal) < 1 :=
  Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one.mpr
    (dsIterMatrix_eigenvalue_norm_lt_one hα hSPD)

/-- Matrix power convergence $W^k \to 0$ as $k \to \infty$ in $\mathbb{R}^{2n \times 2n}$ for
every $\alpha > 0$ whenever $A^T J A \succ 0$. -/
theorem tendsto_dsIterMatrix_pow_atTop_nhds_zero
    [DecidableEq p] [DecidableEq q]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} {α : ℝ} (hα : 0 < α)
    (hSPD : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef) :
    Tendsto (fun k : ℕ ↦ dsIterMatrix A₁ A₂ α ^ k) atTop (nhds 0) := by
  have hc :
      Tendsto (fun k : ℕ ↦ ((dsIterMatrix A₁ A₂ α).map Complex.ofReal) ^ k) atTop (nhds 0) :=
    (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mpr
      (spectralRadius_dsIterMatrix_lt_one hα hSPD)
  let f : ℕ → (n ⊕ n → n ⊕ n → ℂ) := fun k ↦ ((dsIterMatrix A₁ A₂ α).map Complex.ofReal) ^ k
  have hc' : Tendsto f atTop (nhds 0) := hc
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hc_ij : Tendsto (fun k : ℕ ↦ f k i j) atTop (nhds 0) :=
    ((continuous_apply j).tendsto 0).comp (((continuous_apply i).tendsto 0).comp hc')
  have hij := (Complex.continuous_re.tendsto 0).comp hc_ij
  have hfun :
      (Complex.re ∘ fun k : ℕ ↦ f k i j) =
        fun k : ℕ ↦ (dsIterMatrix A₁ A₂ α ^ k) i j := by
    ext k
    simp only [Function.comp_apply, f]
    change (((dsIterMatrix A₁ A₂ α).map Complex.ofRealHom ^ k) i j).re =
      (dsIterMatrix A₁ A₂ α ^ k) i j
    rw [← Matrix.map_pow (dsIterMatrix A₁ A₂ α) Complex.ofRealHom k]
    rfl
  rwa [hfun] at hij

end SpectralAnalysis

/-! ### Theorem 2.1: Unconditional convergence of the DS iteration method -/

section MainTheorem

variable {p q n : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype n] [DecidableEq n]

/-- **Theorem 2.1 (`DS_Iteration.tex`)**: For any positive parameter $\alpha > 0$,
any partitioned ILS system $A = [A_1; A_2]$, $b = [b_1; b_2]$ whose normal matrix
$A^T J A = A_1^T A_1 - A_2^T A_2$ is symmetric positive definite, and any initial vectors
$x^0, x^1 \in \mathbb{R}^n$, the double splitting (DS) two-step iteration sequence $\{x^k\}$
converges to the unique solution $x_* = (A^T J A)^{-1} A^T J b$ of the normal equation (1.2). -/
theorem tendsto_dsIterate_atTop
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hSPD : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef)
    {α : ℝ} (hα : 0 < α) (b₁ : p → ℝ) (b₂ : q → ℝ) (x₀ x₁ : n → ℝ) :
    Tendsto (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁) atTop
      (nhds (((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂)⁻¹ *ᵥ
        ((ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂)))) := by
  set A := ilsMatrix A₁ A₂
  set J : Matrix (p ⊕ q) (p ⊕ q) ℝ := ilsSignature
  set b := ilsRhs b₁ b₂
  set x_star : n → ℝ := (Aᵀ * J * A)⁻¹ *ᵥ (Aᵀ *ᵥ (J *ᵥ b))
  have hnorm : (Aᵀ * J * A) *ᵥ x_star = Aᵀ *ᵥ (J *ᵥ b) := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hSPD.isUnit),
      one_mulVec]
  have hpow : Tendsto (fun k : ℕ ↦ dsIterMatrix A₁ A₂ α ^ k) atTop (nhds 0) :=
    tendsto_dsIterMatrix_pow_atTop_nhds_zero hα hSPD
  rw [← tendsto_sub_nhds_zero_iff, tendsto_pi_nhds]
  intro i
  simp only [Pi.sub_apply, Pi.zero_apply]
  have herr :
      (fun k : ℕ ↦ dsIterate A₁ A₂ b₁ b₂ α x₀ x₁ k i - x_star i) =
        fun k : ℕ ↦ ((dsIterMatrix A₁ A₂ α ^ k) *ᵥ augVec (x₁ - x_star) (x₀ - x_star))
          (Sum.inr i) := by
    ext k
    have hk := congr_fun (augVec_dsIterate_sub_eq_pow_mulVec (isUnit_dsP A₁ hα) hnorm x₀ x₁ k)
      (Sum.inr i)
    simpa using hk
  rw [herr]
  simp only [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : n ⊕ n,
      Tendsto (fun k : ℕ ↦
        (dsIterMatrix A₁ A₂ α ^ k) (Sum.inr i) j * augVec (x₁ - x_star) (x₀ - x_star) j)
        atTop (nhds 0) := fun j ↦ by
    have hpow_ij : Tendsto (fun k : ℕ ↦ (dsIterMatrix A₁ A₂ α ^ k) (Sum.inr i) j) atTop (nhds 0) :=
      ((continuous_apply j).tendsto 0).comp (((continuous_apply (Sum.inr i)).tendsto 0).comp hpow)
    simpa using hpow_ij.mul_const (augVec (x₁ - x_star) (x₀ - x_star) j)
  classical
  induction (Finset.univ : Finset (n ⊕ n)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    simpa using (hterm j).add ih

/-- **Global ILS minimization limit**: under the hypotheses of Theorem 2.1, the DS iterates
converge to the unique global minimizer of the indefinite least squares objective
$(b - A x)^T J (b - A x)$ over $\mathbb{R}^n$. -/
theorem tendsto_dsIterate_isLeast_ilsObjective
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hSPD : ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef)
    {α : ℝ} (hα : 0 < α) (b₁ : p → ℝ) (b₂ : q → ℝ) (x₀ x₁ : n → ℝ) :
    ∃ x_star : n → ℝ,
      Tendsto (dsIterate A₁ A₂ b₁ b₂ α x₀ x₁) atTop (nhds x_star) ∧
      IsLeast (Set.range (ilsObjective (ilsMatrix A₁ A₂) ilsSignature (ilsRhs b₁ b₂)))
        (ilsObjective (ilsMatrix A₁ A₂) ilsSignature (ilsRhs b₁ b₂) x_star) := by
  set x_star : n → ℝ :=
    ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂)⁻¹ *ᵥ
      ((ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂))
  have hnorm :
      ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂) *ᵥ x_star =
        (ilsMatrix A₁ A₂)ᵀ *ᵥ (ilsSignature *ᵥ ilsRhs b₁ b₂) := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hSPD.isUnit),
      one_mulVec]
  exact ⟨x_star, tendsto_dsIterate_atTop hSPD hα b₁ b₂ x₀ x₁,
    isLeast_ilsObjective_of_normalEq isSymm_ilsSignature hSPD hnorm⟩

end MainTheorem

/-! ### Example 3.2 (Total Least Squares equivalence) and non-degenerate witness -/

section Examples

/-- **Total least squares (TLS) reduction (Example 3.2)**: setting $A_1 = B$, $A_2 = \sigma I$,
$b_1 = d$, and $b_2 = 0$ yields $A^T J A = B^T B - \sigma^2 I$ and $A^T J b = B^T d$. -/
theorem tls_normalMatrix_and_rhs_eq
    {p n : Type*} [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    (B : Matrix p n ℝ) (d : p → ℝ) (σ : ℝ) :
    (ilsMatrix B (σ • (1 : Matrix n n ℝ)))ᵀ * ilsSignature *
        ilsMatrix B (σ • (1 : Matrix n n ℝ)) =
      Bᵀ * B - (σ ^ 2) • (1 : Matrix n n ℝ) ∧
    (ilsMatrix B (σ • (1 : Matrix n n ℝ)))ᵀ *ᵥ
        (ilsSignature *ᵥ ilsRhs d (0 : n → ℝ)) =
      Bᵀ *ᵥ d := by
  refine ⟨?_, ?_⟩
  · rw [ilsMatrix_transpose_mul_signature_mul, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, sq]
  · rw [ilsMatrix_transpose_mul_signature_mulVec, mulVec_zero, sub_zero]

/-- **DS convergence for the TLS problem (Example 3.2)**: whenever $B^T B - \sigma^2 I$ is
symmetric positive definite, the DS iteration on $A = [B; \sigma I]$, $b = [d; 0]$ converges for
every $\alpha > 0$ and every initial guess pair $x^0, x^1$ to
$x_{\mathrm{TLS}} = (B^T B - \sigma^2 I)^{-1} B^T d$. -/
theorem tendsto_dsIterate_tls
    {p n : Type*} [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    {B : Matrix p n ℝ} {σ : ℝ}
    (hTLS : (Bᵀ * B - (σ ^ 2) • (1 : Matrix n n ℝ)).PosDef)
    {α : ℝ} (hα : 0 < α) (d : p → ℝ) (x₀ x₁ : n → ℝ) :
    Tendsto (dsIterate B (σ • (1 : Matrix n n ℝ)) d (0 : n → ℝ) α x₀ x₁) atTop
      (nhds ((Bᵀ * B - (σ ^ 2) • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Bᵀ *ᵥ d))) := by
  obtain ⟨hmat, hrhs⟩ := tls_normalMatrix_and_rhs_eq B d σ
  have hSPD :
      ((ilsMatrix B (σ • (1 : Matrix n n ℝ)))ᵀ * ilsSignature *
        ilsMatrix B (σ • (1 : Matrix n n ℝ))).PosDef := by
    rwa [hmat]
  have hconv := tendsto_dsIterate_atTop hSPD hα d (0 : n → ℝ) x₀ x₁
  rwa [hmat, hrhs] at hconv

/-- **Non-degenerate intended-domain witness**: there exists a genuinely indefinite ($A_2 \neq 0$)
$3 \times 2$ ILS system ($p = 2, q = 1, n = 2$) whose normal matrix
$A^T J A = A_1^T A_1 - A_2^T A_2$ is symmetric positive definite, so all hypotheses of Theorem 2.1
are jointly inhabited. -/
theorem exists_nondegenerate_ds_ils_instance :
    ∃ (A₁ : Matrix (Fin 2) (Fin 2) ℝ) (A₂ : Matrix (Fin 1) (Fin 2) ℝ),
      A₂ ≠ 0 ∧ ((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let A₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨A₁, A₂, ?_, ?_⟩
  · intro h0
    have h00 : A₂ 0 0 = (0 : Matrix (Fin 1) (Fin 2) ℝ) 0 0 := congr_fun (congr_fun h0 0) 0
    simp [A₂] at h00
  · have hnorm_eq :
        (ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂ =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1 := by
      rw [ilsMatrix_transpose_mul_signature_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A₁, A₂, Matrix.mul_apply] <;>
        norm_num
    rw [hnorm_eq]
    have hpos2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 2)
    refine hpos2.add_posSemidef ?_
    rw [Matrix.posSemidef_iff_dotProduct_mulVec (R := ℝ) (n := Fin 2)]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
      norm_num
      nlinarith [sq_nonneg (x 0 - x 1)]

end Examples

end Papers.arxiv_2605_05551
