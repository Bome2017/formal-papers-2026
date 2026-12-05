module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Siddik Cadirci, Martin Singull,
   "Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix
   Changes", arXiv:2609.14506 (v1), https://arxiv.org/abs/2609.14506. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Papers.arxiv_2609_14506.MonitoringModel

/-!
# Spectral Divergence Measures, Invariance, and Monitoring Statistics (`arXiv:2609.14506v1`)

This module formalizes Sections 2.2 and 2.3 (`\label{eq:KL10}`–`\label{eq:Tb}`, Remark 1) of
Mehmet Sıddık Çadırcı and Martin Singull, *Bootstrap-Calibrated Spectral Divergence Tests for
Online Detection of Covariance Matrix Changes* (`arXiv:2609.14506v1`,
`main.tex` lines 227–296).

## Main declarations

* `Papers.«arxiv-2609.14506».klDiv10`, `Papers.«arxiv-2609.14506».klDiv01`,
  `Papers.«arxiv-2609.14506».jeffreysDiv`, `Papers.«arxiv-2609.14506».bhattacharyyaDiv`,
  `Papers.«arxiv-2609.14506».DivergenceKind`, `Papers.«arxiv-2609.14506».spectralDivergence`:
  the four Gaussian spectral divergences on $\Psi = \Sigma_0^{-1/2} \Sigma_1 \Sigma_0^{-1/2}$.
* `Papers.«arxiv-2609.14506».klDiv10_eq_sum_eigenvalues`,
  `Papers.«arxiv-2609.14506».klDiv01_eq_sum_eigenvalues`,
  `Papers.«arxiv-2609.14506».jeffreysDiv_eq_sum_eigenvalues`,
  `Papers.«arxiv-2609.14506».bhattacharyyaDiv_eq_sum_eigenvalues`: eigenvalue-sum formulas.
* `Papers.«arxiv-2609.14506».spectralDivergence_nonneg`,
  `Papers.«arxiv-2609.14506».spectralDivergence_eq_zero_iff`,
  `Papers.«arxiv-2609.14506».spectralDivergence_pos_of_ne_one`,
  `Papers.«arxiv-2609.14506».spectralDivergence_orthogonal_conj`,
  `Papers.«arxiv-2609.14506».spectralDivergence_relativeCov_congr`: nonnegativity,
  zero-iff-identity, and nonsingular congruence invariance.
* `Papers.«arxiv-2609.14506».inv_add_log_sub_one_lt_sub_log_sub_one`,
  `Papers.«arxiv-2609.14506».klDiv01_lt_klDiv10_of_scalar_gt_one`: Remark 1 global-inflation
  asymmetry ($D_{\mathrm{KL}}(P_0 \| P_1) < D_{\mathrm{KL}}(P_1 \| P_0)$ for $\gamma > 1$).
* `Papers.«arxiv-2609.14506».monitoringStat`,
  `Papers.«arxiv-2609.14506».monitoringStat_relativeCov_congr`: scaled window-level monitoring
  statistics $T_t(D; k) = k D(\widehat{R}_t(k))$.

## Source correspondence

* Section 2.2 (`\label{eq:KL10}`–`\label{eq:Bhatt}`, Remark 1): `klDiv10`, `klDiv01`,
  `jeffreysDiv`, `bhattacharyyaDiv`, `spectralDivergence`, `*_eq_sum_eigenvalues`,
  `spectralDivergence_nonneg`, `spectralDivergence_eq_zero_iff`,
  `spectralDivergence_relativeCov_congr`, `klDiv01_lt_klDiv10_of_scalar_gt_one`.
* Section 2.3 (`\label{eq:Tklr}`–`\label{eq:Tb}`): `monitoringStat`, `monitoringStat_nonneg`,
  `monitoringStat_eq_zero_iff`, `monitoringStat_relativeCov_congr`.
-/

@[expose] public section

noncomputable section

open Real Set
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2609_14506

/-! ### 1. Four Spectral Divergences and Eigenvalue-Sum Identities -/

section SpectralDivergences

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward/reverse Gaussian Kullback–Leibler divergence
`D_KL(P₁ ‖ P₀)(Ψ) = (1/2) * (tr(Ψ) - log |Ψ| - p)` (`\label{eq:KL10}`). -/
def klDiv10 (Ψ : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Ψ.trace - Real.log Ψ.det - Fintype.card ι)

/-- Definitional unfolding of `klDiv10`. -/
theorem klDiv10_def (Ψ : Matrix ι ι ℝ) :
    klDiv10 Ψ = (1 / 2 : ℝ) * (Ψ.trace - Real.log Ψ.det - Fintype.card ι) :=
  rfl

/-- Opposite Gaussian Kullback–Leibler divergence
`D_KL(P₀ ‖ P₁)(Ψ) = (1/2) * (tr(Ψ⁻¹) + log |Ψ| - p)` (`\label{eq:KL01}`). -/
def klDiv01 (Ψ : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Ψ⁻¹.trace + Real.log Ψ.det - Fintype.card ι)

/-- Definitional unfolding of `klDiv01`. -/
theorem klDiv01_def (Ψ : Matrix ι ι ℝ) :
    klDiv01 Ψ = (1 / 2 : ℝ) * (Ψ⁻¹.trace + Real.log Ψ.det - Fintype.card ι) :=
  rfl

/-- Symmetrized Jeffreys divergence
`D_J(Ψ) = D_KL(P₁ ‖ P₀)(Ψ) + D_KL(P₀ ‖ P₁)(Ψ)` (`\label{eq:Jeffreys}`). -/
def jeffreysDiv (Ψ : Matrix ι ι ℝ) : ℝ :=
  klDiv10 Ψ + klDiv01 Ψ

/-- Definitional unfolding of `jeffreysDiv`. -/
theorem jeffreysDiv_def (Ψ : Matrix ι ι ℝ) :
    jeffreysDiv Ψ = klDiv10 Ψ + klDiv01 Ψ :=
  rfl

/-- Explicit trace formula `D_J(Ψ) = (1/2) * (tr(Ψ) + tr(Ψ⁻¹) - 2p)`. -/
theorem jeffreysDiv_eq_trace (Ψ : Matrix ι ι ℝ) :
    jeffreysDiv Ψ = (1 / 2 : ℝ) * (Ψ.trace + Ψ⁻¹.trace - 2 * Fintype.card ι) := by
  rw [jeffreysDiv_def, klDiv10_def, klDiv01_def]
  ring

/-- Gaussian Bhattacharyya distance
`D_B(Ψ) = (1/2) * log (|(I_p + Ψ) / 2| / |Ψ|^(1/2))` (`\label{eq:Bhatt}`). -/
def bhattacharyyaDiv (Ψ : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (((1 / 2 : ℝ) • (1 + Ψ)).det / Real.sqrt Ψ.det)

/-- Definitional unfolding of `bhattacharyyaDiv`. -/
theorem bhattacharyyaDiv_def (Ψ : Matrix ι ι ℝ) :
    bhattacharyyaDiv Ψ =
      (1 / 2 : ℝ) * Real.log (((1 / 2 : ℝ) • (1 + Ψ)).det / Real.sqrt Ψ.det) :=
  rfl

/-- Enumeration of the four spectral divergence families studied in `arXiv:2609.14506v1`. -/
inductive DivergenceKind : Type
  | kl10
  | kl01
  | jeffreys
  | bhattacharyya
  deriving DecidableEq, Repr

/-- Unified spectral divergence functional `D(Ψ)` indexed by `DivergenceKind`. -/
def spectralDivergence (d : DivergenceKind) (Ψ : Matrix ι ι ℝ) : ℝ :=
  match d with
  | .kl10 => klDiv10 Ψ
  | .kl01 => klDiv01 Ψ
  | .jeffreys => jeffreysDiv Ψ
  | .bhattacharyya => bhattacharyyaDiv Ψ

@[simp, grind =]
theorem spectralDivergence_kl10 (Ψ : Matrix ι ι ℝ) :
    spectralDivergence .kl10 Ψ = klDiv10 Ψ :=
  rfl

@[simp, grind =]
theorem spectralDivergence_kl01 (Ψ : Matrix ι ι ℝ) :
    spectralDivergence .kl01 Ψ = klDiv01 Ψ :=
  rfl

@[simp, grind =]
theorem spectralDivergence_jeffreys (Ψ : Matrix ι ι ℝ) :
    spectralDivergence .jeffreys Ψ = jeffreysDiv Ψ :=
  rfl

@[simp, grind =]
theorem spectralDivergence_bhattacharyya (Ψ : Matrix ι ι ℝ) :
    spectralDivergence .bhattacharyya Ψ = bhattacharyyaDiv Ψ :=
  rfl

/-- `klDiv01 Ψ` equals `klDiv10 Ψ⁻¹` for every matrix `Ψ`. -/
theorem klDiv01_eq_klDiv10_inv {Ψ : Matrix ι ι ℝ} :
    klDiv01 Ψ = klDiv10 Ψ⁻¹ := by
  rw [klDiv01_def, klDiv10_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Real.log_inv, sub_neg_eq_add]

/-- Two-matrix Gaussian formula for Bhattacharyya distance:
`D_B(S₀⁻¹/² S₁ S₀⁻¹/²) = (1/2) * log (|(S₀ + S₁) / 2| / (√|S₀| * √|S₁|))`. -/
theorem bhattacharyyaDiv_relativeCov_eq {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (hS₁ : S₁.PosDef) :
    bhattacharyyaDiv (relativeCov S₀ S₁) =
      (1 / 2 : ℝ) * Real.log (((1 / 2 : ℝ) • (S₀ + S₁)).det /
        (Real.sqrt S₀.det * Real.sqrt S₁.det)) := by
  rw [bhattacharyyaDiv_def]
  congr 2
  have hmid : (1 / 2 : ℝ) • (S₀ + S₁) =
      Matrix.covSqrt S₀ * ((1 / 2 : ℝ) • (1 + relativeCov S₀ S₁)) * Matrix.covSqrt S₀ := by
    have h1 : Matrix.covSqrt S₀ * (1 + relativeCov S₀ S₁) * Matrix.covSqrt S₀ = S₀ + S₁ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS₀.posSemidef.covSqrt_mul_self,
        covSqrt_mul_relativeCov_mul_covSqrt hS₀ S₁]
    rw [Matrix.mul_smul, smul_mul_assoc, h1]
  have hdet_sqrt : (Matrix.covSqrt S₀).det * (Matrix.covSqrt S₀).det = S₀.det := by
    rw [← Matrix.det_mul, hS₀.posSemidef.covSqrt_mul_self]
  have hdet_mid : ((1 / 2 : ℝ) • (S₀ + S₁)).det =
      S₀.det * ((1 / 2 : ℝ) • (1 + relativeCov S₀ S₁)).det := by
    rw [hmid, Matrix.det_mul, Matrix.det_mul]
    calc (Matrix.covSqrt S₀).det * ((1 / 2 : ℝ) • (1 + relativeCov S₀ S₁)).det *
          (Matrix.covSqrt S₀).det
        = ((Matrix.covSqrt S₀).det * (Matrix.covSqrt S₀).det) *
            ((1 / 2 : ℝ) • (1 + relativeCov S₀ S₁)).det := by ring
      _ = S₀.det * ((1 / 2 : ℝ) • (1 + relativeCov S₀ S₁)).det := by rw [hdet_sqrt]
  have hsqrt_rel : Real.sqrt (relativeCov S₀ S₁).det =
      Real.sqrt S₁.det / Real.sqrt S₀.det := by
    rw [det_relativeCov hS₀ S₁, Real.sqrt_div hS₁.det_pos.le]
  have hsqrt0_ne : Real.sqrt S₀.det ≠ 0 := (Real.sqrt_pos.mpr hS₀.det_pos).ne'
  have hsqrt1_ne : Real.sqrt S₁.det ≠ 0 := (Real.sqrt_pos.mpr hS₁.det_pos).ne'
  rw [hdet_mid, hsqrt_rel]
  field_simp [hsqrt0_ne, hsqrt1_ne]
  rw [Real.sq_sqrt hS₀.det_pos.le]

private lemma eq_one_of_eigenvalues_eq_one {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (heig : ∀ i, hM.eigenvalues i = 1) : M = 1 := by
  conv_lhs => rw [hM.spectral_theorem]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) = (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig i]
    · simp [hij]
  rw [Unitary.conjStarAlgAut_apply, hdiag, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hM.eigenvectorUnitary

private lemma inv_trace_eq_sum_inv_eigenvalues {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    Ψ⁻¹.trace = ∑ j, (hΨ.isHermitian.eigenvalues j)⁻¹ := by
  set U : Matrix ι ι ℝ := (hΨ.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  set D : Matrix ι ι ℝ := Matrix.diagonal hΨ.isHermitian.eigenvalues
  set Dinv : Matrix ι ι ℝ := Matrix.diagonal fun j ↦ (hΨ.isHermitian.eigenvalues j)⁻¹
  have hspec : Ψ = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hΨ.isHermitian.spectral_theorem
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hΨ.isHermitian.eigenvectorUnitary
  have hUtU : star U * U = 1 := Unitary.coe_star_mul_self hΨ.isHermitian.eigenvectorUnitary
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [(hΨ.eigenvalues_pos i).ne']
    · simp [hij]
  have hinv : Ψ⁻¹ = U * Dinv * star U := by
    refine Matrix.inv_eq_right_inv ?_
    calc Ψ * (U * Dinv * star U)
        = U * (D * ((star U * U) * Dinv)) * star U := by
          rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = U * 1 * star U := by rw [hUtU, Matrix.one_mul, hDD]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  rw [hinv, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
  simp [Dinv]

/-- Eigenvalue-sum representation of `klDiv10` (`\label{eq:KL10}`):
`D_KL(P₁ ‖ P₀)(Ψ) = (1/2) * ∑ j, (λ_j - log λ_j - 1)`. -/
theorem klDiv10_eq_sum_eigenvalues {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    klDiv10 Ψ = (1 / 2 : ℝ) * ∑ j,
      (hΨ.isHermitian.eigenvalues j - Real.log (hΨ.isHermitian.eigenvalues j) - 1) := by
  have htr : Ψ.trace = ∑ j, hΨ.isHermitian.eigenvalues j := by
    simpa using hΨ.isHermitian.trace_eq_sum_eigenvalues
  have hdet : Ψ.det = ∏ j, hΨ.isHermitian.eigenvalues j := by
    simpa using hΨ.isHermitian.det_eq_prod_eigenvalues
  have hlog : Real.log Ψ.det = ∑ j, Real.log (hΨ.isHermitian.eigenvalues j) := by
    rw [hdet, Real.log_prod fun j _ ↦ (hΨ.eigenvalues_pos j).ne']
  rw [klDiv10_def, htr, hlog]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Eigenvalue-sum representation of `klDiv01` (`\label{eq:KL01}`):
`D_KL(P₀ ‖ P₁)(Ψ) = (1/2) * ∑ j, (λ_j⁻¹ + log λ_j - 1)`. -/
theorem klDiv01_eq_sum_eigenvalues {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    klDiv01 Ψ = (1 / 2 : ℝ) * ∑ j,
      ((hΨ.isHermitian.eigenvalues j)⁻¹ + Real.log (hΨ.isHermitian.eigenvalues j) - 1) := by
  have hdet : Ψ.det = ∏ j, hΨ.isHermitian.eigenvalues j := by
    simpa using hΨ.isHermitian.det_eq_prod_eigenvalues
  have hlog : Real.log Ψ.det = ∑ j, Real.log (hΨ.isHermitian.eigenvalues j) := by
    rw [hdet, Real.log_prod fun j _ ↦ (hΨ.eigenvalues_pos j).ne']
  rw [klDiv01_def, inv_trace_eq_sum_inv_eigenvalues hΨ, hlog]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- Eigenvalue-sum representation of `jeffreysDiv` (`\label{eq:Jeffreys}`):
`D_J(Ψ) = (1/2) * ∑ j, (λ_j + λ_j⁻¹ - 2)`. -/
theorem jeffreysDiv_eq_sum_eigenvalues {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    jeffreysDiv Ψ = (1 / 2 : ℝ) * ∑ j,
      (hΨ.isHermitian.eigenvalues j + (hΨ.isHermitian.eigenvalues j)⁻¹ - 2) := by
  rw [jeffreysDiv_def, klDiv10_eq_sum_eigenvalues hΨ, klDiv01_eq_sum_eigenvalues hΨ, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Eigenvalue-sum representation of `bhattacharyyaDiv` (`\label{eq:Bhatt}`):
`D_B(Ψ) = (1/2) * ∑ j, log ((1 + λ_j) / (2 * √λ_j))`. -/
theorem bhattacharyyaDiv_eq_sum_eigenvalues {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    bhattacharyyaDiv Ψ = (1 / 2 : ℝ) * ∑ j,
      Real.log ((1 + hΨ.isHermitian.eigenvalues j) /
        (2 * Real.sqrt (hΨ.isHermitian.eigenvalues j))) := by
  set lam := hΨ.isHermitian.eigenvalues
  set U : Matrix ι ι ℝ := (hΨ.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  set D : Matrix ι ι ℝ := Matrix.diagonal lam
  have hspec : Ψ = U * D * star U := by
    simpa [U, D, lam, Unitary.conjStarAlgAut_apply] using hΨ.isHermitian.spectral_theorem
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hΨ.isHermitian.eigenvectorUnitary
  have hdetU : U.det * (star U).det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hmid_eq : (1 / 2 : ℝ) • (1 + Ψ) =
      U * Matrix.diagonal (fun j ↦ (1 + lam j) / 2) * star U := by
    have hdiag : (1 / 2 : ℝ) • (1 + D) = Matrix.diagonal (fun j ↦ (1 + lam j) / 2) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D, div_eq_inv_mul]
      · simp [D, hij]
    calc (1 / 2 : ℝ) • (1 + Ψ)
        = (1 / 2 : ℝ) • (U * 1 * star U + U * D * star U) := by
          rw [hspec, Matrix.mul_one, hUU]
      _ = U * ((1 / 2 : ℝ) • (1 + D)) * star U := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_smul, smul_mul_assoc]
      _ = U * Matrix.diagonal (fun j ↦ (1 + lam j) / 2) * star U := by rw [hdiag]
  have hdet_mid : ((1 / 2 : ℝ) • (1 + Ψ)).det = ∏ j, (1 + lam j) / 2 := by
    rw [hmid_eq, Matrix.det_mul, Matrix.det_mul]
    calc U.det * (Matrix.diagonal fun j ↦ (1 + lam j) / 2).det * (star U).det
        = (U.det * (star U).det) * (Matrix.diagonal fun j ↦ (1 + lam j) / 2).det := by ring
      _ = ∏ j, (1 + lam j) / 2 := by rw [hdetU, one_mul, Matrix.det_diagonal]
  have hdet_Ψ : Ψ.det = ∏ j, lam j := by
    simpa [lam] using hΨ.isHermitian.det_eq_prod_eigenvalues
  have hsqrt_Ψ : Real.sqrt Ψ.det = ∏ j, Real.sqrt (lam j) := by
    rw [hdet_Ψ, Real.sqrt_prod Finset.univ fun j _ ↦ (hΨ.eigenvalues_pos j).le]
  have hquot : ((1 / 2 : ℝ) • (1 + Ψ)).det / Real.sqrt Ψ.det =
      ∏ j, (1 + lam j) / (2 * Real.sqrt (lam j)) := by
    rw [hdet_mid, hsqrt_Ψ, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [bhattacharyyaDiv_def, hquot, Real.log_prod fun j _ ↦ ?_]
  have hlamj : 0 < lam j := hΨ.eigenvalues_pos j
  positivity

end SpectralDivergences

/-! ### 2. Nonnegativity, Definiteness, and Nonsingular Congruence Invariance -/

section DivergenceProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of `klDiv10`: `0 ≤ klDiv10 Ψ` for every positive-definite `Ψ`. -/
theorem klDiv10_nonneg {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) : 0 ≤ klDiv10 Ψ := by
  rw [klDiv10_def]
  have hle := Matrix.log_det_le_trace_sub_card hΨ
  linarith

/-- Definiteness of `klDiv10`: `klDiv10 Ψ = 0 ↔ Ψ = 1` for every positive-definite `Ψ`. -/
theorem klDiv10_eq_zero_iff {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    klDiv10 Ψ = 0 ↔ Ψ = 1 := by
  rw [klDiv10_def, ← Matrix.log_det_eq_trace_sub_card_iff hΨ]
  constructor <;> intro h <;> linarith

/-- Nonnegativity of `klDiv01`: `0 ≤ klDiv01 Ψ` for every positive-definite `Ψ`. -/
theorem klDiv01_nonneg {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) : 0 ≤ klDiv01 Ψ := by
  rw [klDiv01_eq_klDiv10_inv]
  exact klDiv10_nonneg hΨ.inv

/-- Definiteness of `klDiv01`: `klDiv01 Ψ = 0 ↔ Ψ = 1` for every positive-definite `Ψ`. -/
theorem klDiv01_eq_zero_iff {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    klDiv01 Ψ = 0 ↔ Ψ = 1 := by
  rw [klDiv01_eq_klDiv10_inv, klDiv10_eq_zero_iff hΨ.inv]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_one]⟩
  calc Ψ = Ψ * 1 := (Matrix.mul_one Ψ).symm
    _ = Ψ * Ψ⁻¹ := by rw [h]
    _ = 1 := Matrix.mul_nonsing_inv Ψ (isUnit_iff_ne_zero.mpr hΨ.det_pos.ne')

/-- Nonnegativity of `jeffreysDiv`: `0 ≤ jeffreysDiv Ψ` for every positive-definite `Ψ`. -/
theorem jeffreysDiv_nonneg {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) : 0 ≤ jeffreysDiv Ψ :=
  add_nonneg (klDiv10_nonneg hΨ) (klDiv01_nonneg hΨ)

/-- Definiteness of `jeffreysDiv`: `jeffreysDiv Ψ = 0 ↔ Ψ = 1` for every positive-definite `Ψ`. -/
theorem jeffreysDiv_eq_zero_iff {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    jeffreysDiv Ψ = 0 ↔ Ψ = 1 := by
  rw [jeffreysDiv_def, add_eq_zero_iff_of_nonneg (klDiv10_nonneg hΨ) (klDiv01_nonneg hΨ),
    klDiv10_eq_zero_iff hΨ, klDiv01_eq_zero_iff hΨ, and_self]

private lemma one_le_one_add_div_two_sqrt {x : ℝ} (hx : 0 < x) :
    1 ≤ (1 + x) / (2 * Real.sqrt x) := by
  have hden : 0 < 2 * Real.sqrt x := by positivity
  rw [le_div_iff₀ hden, one_mul]
  have hsq : 0 ≤ (1 - Real.sqrt x) ^ 2 := sq_nonneg _
  have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  nlinarith

private lemma one_lt_one_add_div_two_sqrt {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    1 < (1 + x) / (2 * Real.sqrt x) := by
  have hden : 0 < 2 * Real.sqrt x := by positivity
  rw [lt_div_iff₀ hden, one_mul]
  have hsqrt_ne : 1 - Real.sqrt x ≠ 0 := by
    intro h
    have h1 : Real.sqrt x = 1 := (sub_eq_zero.mp h).symm
    have h2 : x = 1 := by
      have := congrArg (fun t ↦ t * t) h1
      simpa [Real.mul_self_sqrt hx.le] using this
    exact hne h2
  have hsq : 0 < (1 - Real.sqrt x) ^ 2 := sq_pos_of_ne_zero hsqrt_ne
  have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  nlinarith

/-- Nonnegativity of `bhattacharyyaDiv`: `0 ≤ bhattacharyyaDiv Ψ` for positive-definite `Ψ`. -/
theorem bhattacharyyaDiv_nonneg {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    0 ≤ bhattacharyyaDiv Ψ := by
  rw [bhattacharyyaDiv_eq_sum_eigenvalues hΨ]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact Real.log_nonneg (one_le_one_add_div_two_sqrt (hΨ.eigenvalues_pos j))

/-- Definiteness of `bhattacharyyaDiv`: `bhattacharyyaDiv Ψ = 0 ↔ Ψ = 1` for every
positive-definite `Ψ`. -/
theorem bhattacharyyaDiv_eq_zero_iff {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    bhattacharyyaDiv Ψ = 0 ↔ Ψ = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [bhattacharyyaDiv_eq_sum_eigenvalues hΨ, mul_eq_zero] at h0
    rcases h0 with hhalf | hsum
    · norm_num at hhalf
    · refine eq_one_of_eigenvalues_eq_one hΨ.isHermitian fun j ↦ ?_
      by_contra hne
      have hterm_nn : ∀ i ∈ Finset.univ, 0 ≤ Real.log
          ((1 + hΨ.isHermitian.eigenvalues i) /
            (2 * Real.sqrt (hΨ.isHermitian.eigenvalues i))) :=
        fun i _ ↦ Real.log_nonneg (one_le_one_add_div_two_sqrt (hΨ.eigenvalues_pos i))
      have hj_pos : 0 < Real.log
          ((1 + hΨ.isHermitian.eigenvalues j) /
            (2 * Real.sqrt (hΨ.isHermitian.eigenvalues j))) :=
        Real.log_pos (one_lt_one_add_div_two_sqrt (hΨ.eigenvalues_pos j) hne)
      have hlt := Finset.sum_lt_sum (s := Finset.univ)
        (f := fun _ : ι ↦ (0 : ℝ))
        (g := fun i ↦ Real.log ((1 + hΨ.isHermitian.eigenvalues i) /
          (2 * Real.sqrt (hΨ.isHermitian.eigenvalues i))))
        hterm_nn ⟨j, Finset.mem_univ j, hj_pos⟩
      simp only [Finset.sum_const_zero] at hlt
      exact hlt.ne' hsum
  · have hhalf : (1 / 2 : ℝ) • ((1 : Matrix ι ι ℝ) + 1) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
        norm_num
      · simp [hij]
    rw [bhattacharyyaDiv_def, h1, hhalf, Matrix.det_one, Real.sqrt_one, div_one, Real.log_one,
      mul_zero]

/-- At the identity matrix `1`, every `spectralDivergence d 1` vanishes. -/
@[simp, grind =]
theorem spectralDivergence_one (d : DivergenceKind) :
    spectralDivergence d (1 : Matrix ι ι ℝ) = 0 := by
  cases d with
  | kl10 => exact (klDiv10_eq_zero_iff Matrix.PosDef.one).mpr rfl
  | kl01 => exact (klDiv01_eq_zero_iff Matrix.PosDef.one).mpr rfl
  | jeffreys => exact (jeffreysDiv_eq_zero_iff Matrix.PosDef.one).mpr rfl
  | bhattacharyya => exact (bhattacharyyaDiv_eq_zero_iff Matrix.PosDef.one).mpr rfl

/-- Unified nonnegativity: `0 ≤ spectralDivergence d Ψ` for every divergence `d` and
positive-definite `Ψ`. -/
theorem spectralDivergence_nonneg (d : DivergenceKind) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    0 ≤ spectralDivergence d Ψ := by
  cases d with
  | kl10 => exact klDiv10_nonneg hΨ
  | kl01 => exact klDiv01_nonneg hΨ
  | jeffreys => exact jeffreysDiv_nonneg hΨ
  | bhattacharyya => exact bhattacharyyaDiv_nonneg hΨ

/-- Unified identity of indiscernibles (`\label{sec:model}`):
`spectralDivergence d Ψ = 0 ↔ Ψ = 1` for every divergence `d` and positive-definite `Ψ`. -/
theorem spectralDivergence_eq_zero_iff (d : DivergenceKind) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) :
    spectralDivergence d Ψ = 0 ↔ Ψ = 1 := by
  cases d with
  | kl10 => exact klDiv10_eq_zero_iff hΨ
  | kl01 => exact klDiv01_eq_zero_iff hΨ
  | jeffreys => exact jeffreysDiv_eq_zero_iff hΨ
  | bhattacharyya => exact bhattacharyyaDiv_eq_zero_iff hΨ

/-- Strict positivity under any alternative `Ψ ≠ 1`: `0 < spectralDivergence d Ψ`. -/
theorem spectralDivergence_pos_of_ne_one (d : DivergenceKind) {Ψ : Matrix ι ι ℝ}
    (hΨ : Ψ.PosDef) (hne : Ψ ≠ 1) :
    0 < spectralDivergence d Ψ :=
  lt_of_le_of_ne (spectralDivergence_nonneg d hΨ)
    (Ne.symm ((spectralDivergence_eq_zero_iff d hΨ).not.mpr hne))

/-- Strict positivity under `S₁ ≠ S₀` (`H₁`): for positive-definite `S₀, S₁` with `S₁ ≠ S₀`,
`0 < spectralDivergence d (relativeCov S₀ S₁)`. -/
theorem spectralDivergence_relativeCov_pos_of_ne (d : DivergenceKind) {S₀ S₁ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (hne : S₁ ≠ S₀) :
    0 < spectralDivergence d (relativeCov S₀ S₁) :=
  spectralDivergence_pos_of_ne_one d (posDef_relativeCov hS₀ hS₁)
    ((relativeCov_eq_one_iff hS₀).not.mpr hne)

/-- Orthogonal similarity invariance of `spectralDivergence d`: if `U * Uᵀ = 1`, then
`spectralDivergence d (U * Ψ * Uᵀ) = spectralDivergence d Ψ`. -/
theorem spectralDivergence_orthogonal_conj (d : DivergenceKind) {Ψ U : Matrix ι ι ℝ}
    (hU : U * Uᵀ = 1) :
    spectralDivergence d (U * Ψ * Uᵀ) = spectralDivergence d Ψ := by
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have hdetU : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  have htr : (U * Ψ * Uᵀ).trace = Ψ.trace := by
    rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
  have hdet : (U * Ψ * Uᵀ).det = Ψ.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc U.det * Ψ.det * Uᵀ.det = (U.det * Uᵀ.det) * Ψ.det := by ring
      _ = Ψ.det := by rw [hdetU, one_mul]
  have hUdet_unit : IsUnit U.det := IsUnit.of_mul_eq_one Uᵀ.det hdetU
  have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr hUdet_unit
  have hUt_unit : IsUnit Uᵀ := (Matrix.isUnit_iff_isUnit_det Uᵀ).mpr
    (by rw [Matrix.det_transpose]; exact hUdet_unit)
  have hinv_tr : (U * Ψ * Uᵀ)⁻¹.trace = Ψ⁻¹.trace := by
    by_cases hΨ_unit : IsUnit Ψ
    · have hinv : (U * Ψ * Uᵀ)⁻¹ = U * Ψ⁻¹ * Uᵀ := by
        refine Matrix.inv_eq_right_inv ?_
        calc (U * Ψ * Uᵀ) * (U * Ψ⁻¹ * Uᵀ)
            = U * (Ψ * ((Uᵀ * U) * Ψ⁻¹)) * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * (Ψ * Ψ⁻¹) * Uᵀ := by rw [hUtU, Matrix.one_mul]
          _ = 1 := by
              rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Ψ).mp hΨ_unit),
                Matrix.mul_one, hU]
      rw [hinv, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
    · have hconj_not_unit : ¬ IsUnit (U * Ψ * Uᵀ) := fun h ↦
        hΨ_unit ((hU_unit.mul_left_iff).mp ((hUt_unit.mul_right_iff).mp h))
      rw [Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp
            hconj_not_unit),
          Matrix.nonsing_inv_apply_not_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).not.mp hΨ_unit)]
  have hmid_det : ((1 / 2 : ℝ) • (1 + U * Ψ * Uᵀ)).det = ((1 / 2 : ℝ) • (1 + Ψ)).det := by
    have hmat : (1 / 2 : ℝ) • (1 + U * Ψ * Uᵀ) = U * ((1 / 2 : ℝ) • (1 + Ψ)) * Uᵀ := by
      calc (1 / 2 : ℝ) • (1 + U * Ψ * Uᵀ)
          = (1 / 2 : ℝ) • (U * 1 * Uᵀ + U * Ψ * Uᵀ) := by rw [Matrix.mul_one, hU]
        _ = U * ((1 / 2 : ℝ) • (1 + Ψ)) * Uᵀ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_smul, smul_mul_assoc]
    rw [hmat, Matrix.det_mul, Matrix.det_mul]
    calc U.det * ((1 / 2 : ℝ) • (1 + Ψ)).det * Uᵀ.det
        = (U.det * Uᵀ.det) * ((1 / 2 : ℝ) • (1 + Ψ)).det := by ring
      _ = ((1 / 2 : ℝ) • (1 + Ψ)).det := by rw [hdetU, one_mul]
  cases d with
  | kl10 => rw [spectralDivergence_kl10, spectralDivergence_kl10, klDiv10_def, klDiv10_def,
      htr, hdet]
  | kl01 => rw [spectralDivergence_kl01, spectralDivergence_kl01, klDiv01_def, klDiv01_def,
      hinv_tr, hdet]
  | jeffreys => rw [spectralDivergence_jeffreys, spectralDivergence_jeffreys, jeffreysDiv_def,
      jeffreysDiv_def, klDiv10_def, klDiv10_def, klDiv01_def, klDiv01_def, htr, hdet, hinv_tr]
  | bhattacharyya => rw [spectralDivergence_bhattacharyya, spectralDivergence_bhattacharyya,
      bhattacharyyaDiv_def, bhattacharyyaDiv_def, hmid_det, hdet]

/-- **Nonsingular congruence invariance of spectral divergences**: for positive-definite `S₀` and
invertible `A` (`IsUnit A.det`), `spectralDivergence d (relativeCov (A * S₀ * Aᵀ) (A * S₁ * Aᵀ))`
equals `spectralDivergence d (relativeCov S₀ S₁)`. -/
theorem spectralDivergence_relativeCov_congr (d : DivergenceKind)
    {S₀ S₁ A : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hA : IsUnit A.det) :
    spectralDivergence d (relativeCov (A * S₀ * Aᵀ) (A * S₁ * Aᵀ)) =
      spectralDivergence d (relativeCov S₀ S₁) := by
  obtain ⟨hUUt, _, heq⟩ := orthogonal_congruence_relativeCov (S₁ := S₁) hS₀ hA
  rw [heq, spectralDivergence_orthogonal_conj d hUUt]

/-- **Full nonsingular affine invariance of spectral divergences on centered sample covariances**:
transforming observations by `X ↦ A.toEuclideanLin X + b` with invertible `A` leaves
`spectralDivergence d (relativeCov (centeredWindowSampleCov X ...) (centeredWindowSampleCov X ...))`
invariant whenever the historical centered sample covariance is positive definite. -/
theorem spectralDivergence_relativeCov_centeredWindowSampleCov_affine {Ω : Type*}
    (d : DivergenceKind) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (A : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) (t₀ k₀ t₁ k₁ : ℕ) (ω : Ω)
    (hS₀ : (centeredWindowSampleCov X t₀ k₀ ω).PosDef) (hA : IsUnit A.det) :
    spectralDivergence d
        (relativeCov
          (centeredWindowSampleCov (fun s u ↦ A.toEuclideanLin (X s u) + b) t₀ k₀ ω)
          (centeredWindowSampleCov (fun s u ↦ A.toEuclideanLin (X s u) + b) t₁ k₁ ω)) =
      spectralDivergence d
        (relativeCov (centeredWindowSampleCov X t₀ k₀ ω) (centeredWindowSampleCov X t₁ k₁ ω)) := by
  rw [centeredWindowSampleCov_affine, centeredWindowSampleCov_affine,
    spectralDivergence_relativeCov_congr d hS₀ hA]

end DivergenceProperties

/-! ### 3. Remark 1 (Global-Inflation Asymmetry) and Monitoring Statistics -/

section RemarkAndMonitoringStats

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Scalar asymmetry under global inflation (`1 < γ`)** (Section 2.2, Remark 1):
for every `γ > 1`, `γ⁻¹ + Real.log γ - 1 < γ - Real.log γ - 1`. -/
theorem inv_add_log_sub_one_lt_sub_log_sub_one {γ : ℝ} (hγ : 1 < γ) :
    γ⁻¹ + Real.log γ - 1 < γ - Real.log γ - 1 := by
  let g : ℝ → ℝ := fun x ↦ x - x⁻¹ - 2 * Real.log x
  have hg_cont : ContinuousOn g (Set.Ici 1) := by
    refine ContinuousOn.sub (continuousOn_id.sub (continuousOn_inv₀.mono fun x hx ↦
      (zero_lt_one.trans_le hx).ne')) ?_
    exact continuousOn_const.mul (continuousOn_id.log fun x hx ↦ (zero_lt_one.trans_le hx).ne')
  have hg_deriv : ∀ x ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt g (1 - -(x ^ 2)⁻¹ - 2 * x⁻¹) x := fun x hx ↦ by
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have h1 := (hasDerivAt_id x).sub (hasDerivAt_inv hx_pos.ne')
    have h2 := (Real.hasDerivAt_log hx_pos.ne').const_mul 2
    have hsub := h1.sub h2
    have hfun : (id - fun y : ℝ ↦ y⁻¹) - (fun y : ℝ ↦ 2 * Real.log y) = g := by
      ext y; simp [g]
    rw [hfun] at hsub
    exact hsub
  have hg_pos : ∀ x ∈ interior (Set.Ici (1 : ℝ)),
      (0 : ℝ) < 1 - -(x ^ 2)⁻¹ - 2 * x⁻¹ := fun x hx ↦ by
    rw [interior_Ici] at hx
    have hsub : 1 - x⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hx).ne'
    have hsq : 0 < (1 - x⁻¹) ^ 2 := sq_pos_of_ne_zero hsub
    rw [← inv_pow]
    linarith
  have hg_mono : StrictMonoOn g (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) hg_cont fun x hx ↦
      (hg_deriv x hx).deriv ▸ hg_pos x hx
  have hlt : g 1 < g γ := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hγ.le) hγ
  change (1 : ℝ) - 1⁻¹ - 2 * Real.log 1 < γ - γ⁻¹ - 2 * Real.log γ at hlt
  have h1 : (1 : ℝ) - 1⁻¹ - 2 * Real.log 1 = 0 := by norm_num
  linarith

/-- **Remark 1**: under global covariance inflation `S₁ = γ • S₀` with `γ > 1` in dimension
`p ≥ 1` (`[Nonempty ι]`), the forward KL divergence `klDiv10` strictly exceeds `klDiv01`. -/
theorem klDiv01_lt_klDiv10_of_scalar_gt_one [Nonempty ι] {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    {γ : ℝ} (hγ : 1 < γ) :
    klDiv01 (relativeCov S₀ (γ • S₀)) < klDiv10 (relativeCov S₀ (γ • S₀)) := by
  have hrel : relativeCov S₀ (γ • S₀) = γ • (1 : Matrix ι ι ℝ) := by
    rw [relativeCov_def, Matrix.mul_smul, smul_mul_assoc, ← relativeCov_def,
      relativeCov_self hS₀]
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hinv : (γ • (1 : Matrix ι ι ℝ))⁻¹ = γ⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hγ_pos.ne', one_smul]
  have htr : (γ • (1 : Matrix ι ι ℝ)).trace = (Fintype.card ι : ℝ) * γ := by
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]
  have hinv_tr : (γ • (1 : Matrix ι ι ℝ))⁻¹.trace = (Fintype.card ι : ℝ) * γ⁻¹ := by
    rw [hinv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]
  have hdet : Real.log (γ • (1 : Matrix ι ι ℝ)).det = (Fintype.card ι : ℝ) * Real.log γ := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Real.log_pow]
  rw [hrel, klDiv01_def, klDiv10_def, htr, hinv_tr, hdet]
  have hp_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hscalar := inv_add_log_sub_one_lt_sub_log_sub_one hγ
  nlinarith

/-- Window-level monitoring statistic `T_t(D; k) = k * D(R)` (`\label{eq:Tklr}`–`\label{eq:Tb}`). -/
def monitoringStat (d : DivergenceKind) (k : ℕ) (R : Matrix ι ι ℝ) : ℝ :=
  (k : ℝ) * spectralDivergence d R

/-- Unfolding lemma for `monitoringStat`. -/
theorem monitoringStat_def (d : DivergenceKind) (k : ℕ) (R : Matrix ι ι ℝ) :
    monitoringStat d k R = (k : ℝ) * spectralDivergence d R :=
  rfl

/-- At the identity relative covariance `1`, `monitoringStat d k 1 = 0`. -/
@[simp, grind =]
theorem monitoringStat_one (d : DivergenceKind) (k : ℕ) :
    monitoringStat d k (1 : Matrix ι ι ℝ) = 0 := by
  rw [monitoringStat_def, spectralDivergence_one, mul_zero]

/-- Nonnegativity of `monitoringStat d k R` for positive-definite `R`. -/
theorem monitoringStat_nonneg (d : DivergenceKind) (k : ℕ) {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    0 ≤ monitoringStat d k R :=
  mul_nonneg (Nat.cast_nonneg k) (spectralDivergence_nonneg d hR)

/-- For nonzero window length `k ≠ 0` and positive-definite `R`, `monitoringStat d k R = 0` holds if
and only if `R = 1`. -/
theorem monitoringStat_eq_zero_iff (d : DivergenceKind) {k : ℕ} (hk : k ≠ 0)
    {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    monitoringStat d k R = 0 ↔ R = 1 := by
  rw [monitoringStat_def, mul_eq_zero, Nat.cast_eq_zero, or_iff_right hk,
    spectralDivergence_eq_zero_iff d hR]

/-- Nonsingular congruence invariance of `monitoringStat d k`: for positive-definite `S₀` and
invertible `A` (`IsUnit A.det`),
`monitoringStat d k (relativeCov (A * S₀ * Aᵀ) (A * S₁ * Aᵀ))` equals
`monitoringStat d k (relativeCov S₀ S₁)`. -/
theorem monitoringStat_relativeCov_congr (d : DivergenceKind) (k : ℕ) {S₀ S₁ A : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hA : IsUnit A.det) :
    monitoringStat d k (relativeCov (A * S₀ * Aᵀ) (A * S₁ * Aᵀ)) =
      monitoringStat d k (relativeCov S₀ S₁) := by
  rw [monitoringStat_def, monitoringStat_def, spectralDivergence_relativeCov_congr d hS₀ hA]

end RemarkAndMonitoringStats

end Papers.arxiv_2609_14506

end
