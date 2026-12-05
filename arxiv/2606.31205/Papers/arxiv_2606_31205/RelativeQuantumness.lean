module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atirat Meunson, Tanapat Deesuwan,
   "Cumulant-based quantum relative Rényi functional", arXiv:2606.31205 (v1),
   https://arxiv.org/abs/2606.31205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Papers.arxiv_2606_31205.Defs

import PaperLib.InformationTheory.QuantumEntropy.GoldenThompson
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.StdBasis
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Extended Parameter Analysis, Relative Quantumness, and CoP Channels

Formalizes Sections 7 and 8.1 of Meunson and Deesuwan, *"Cumulant-based quantum relative Rényi
functional"* (`arXiv:2606.31205v1`), under standard Lean axioms.

## Main declarations

- **Monotonicity**: `regSpectralProb`, `regSpectralSum`, `regTiltedProb`,
  `hasDerivAt_regCuQRenyi_eq_classicalRelEntropy_div_sq`, `deriv_regCuQRenyi_nonneg`,
  `deriv_regCuQRenyi_eq_zero_iff`, `tendsto_regCuQRenyi_one`, `monotoneOn_regCuQRenyi_Iio_one`,
  `monotoneOn_regCuQRenyi_Ioi_one`, `monotoneOn_regCuQRenyi`, `strictMonoOn_regCuQRenyi_of_ne`.
- **Relative quantumness**: `regCuQRenyi_zero_eq`, `regCuQRenyi_zero_nonpos`, `relativeQuantumness`,
  `regRelativeQuantumness`, `relativeQuantumness_nonneg_of_ker_eq`,
  `relativeQuantumness_eq_zero_iff_of_ker_eq`, `relativeQuantumness_pos_iff_of_ker_eq`,
  `regRelativeQuantumness_nonneg`, `regRelativeQuantumness_eq_zero_iff`,
  `regRelativeQuantumness_pos_iff`.
- **CoP channels & QDPI**: `isDensityMatrix_of_isCPTP`, `IsCoPChannel`,
  `ker_eq_of_isCPTP_of_posDef`, `relativeQuantumness_cptp_regState_nonneg`, `CoPQDPIConjecture`,
  `unitaryChannel`, `depolarizingChannel`, `diagDephasingChannel`, and exact QDPI identities.

## Source correspondence (`section07.tex`)

`\label{Relative Quantumness}` (monotonicity), `\label{Th12}` (order-zero nonpositivity),
`\label{quantumness}` / `\label{eq:comm-equivalence}` (relative quantumness),
`\label{conj:QDPI-alpha0}` (CoP channels and QDPI conjecture).
Sections 8.2 (`\label{sec:QDPI-numerical}`, Figures `f1`–`f4`) and 8.3 are numerical experiments.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Matrix NormedSpace Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2606_31205

/-! ### Part 1: Spectral Tilting and Global Monotonicity -/

section ClassicalGibbs
variable {n : Type*} [Fintype n]

private lemma sub_lt_mul_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have h := mul_lt_mul_of_pos_left (neg_lt_neg (Real.log_lt_sub_one_of_pos (div_pos hb ha)
    fun hd ↦ hne ((div_eq_one_iff_eq ha.ne').mp hd).symm)) ha
  rw [show -Real.log (b / a) = Real.log (a / b) by rw [← Real.log_inv, inv_div]] at h
  linarith [show a * -(b / a - 1) = a - b by field_simp [ha.ne']; ring]

private lemma sub_le_mul_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) :=
  if h : a = b then by subst h; simp [div_self ha.ne'] else (sub_lt_mul_log_div ha hb h).le

private lemma classicalRelEntropy_nonneg_of_pos {q p : n → ℝ} (hq : ∀ j, 0 < q j)
    (hp : ∀ j, 0 < p j) (hsumq : ∑ j, q j = 1) (hsump : ∑ j, p j = 1) :
    0 ≤ classicalRelEntropy q p := by
  have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ sub_le_mul_log_div (hq j) (hp j)
  rw [classicalRelEntropy_def]; rwa [Finset.sum_sub_distrib, hsumq, hsump, sub_self] at hle

private lemma classicalRelEntropy_eq_zero_iff_of_pos {q p : n → ℝ} (hq : ∀ j, 0 < q j)
    (hp : ∀ j, 0 < p j) (hsumq : ∑ j, q j = 1) (hsump : ∑ j, p j = 1) :
    classicalRelEntropy q p = 0 ↔ q = p := by
  refine ⟨fun h0 ↦ funext fun j ↦ ?_, fun hqp ↦ by
    rw [hqp, classicalRelEntropy_def]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [div_self (hp j).ne', Real.log_one, mul_zero]⟩
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    sub_nonneg.mpr (sub_le_mul_log_div (hq i) (hp i))).mp (by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← classicalRelEntropy_def, h0, hsumq,
        hsump, sub_self, sub_zero]) j (Finset.mem_univ j)
  by_contra hne; linarith [sub_lt_mul_log_div (hq j) (hp j) hne]
end ClassicalGibbs

section GlobalMonotonicity
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma re_trace_mul_cfc_of_isHermitian (A : Matrix n n ℂ) {B : Matrix n n ℂ}
    (hB : B.IsHermitian) (f : ℝ → ℝ) : (A * cfc f B).trace.re = ∑ j : n,
      (⟪hB.eigenvectorBasis j, A.toEuclideanLin (hB.eigenvectorBasis j)⟫_ℂ).re *
        f (hB.eigenvalues j) := by
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  rw [show (A * cfc f B).trace = ∑ j : n, (star U * A * U) j j * (f (hB.eigenvalues j) : ℂ) by
      rw [hB.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Matrix.mul_assoc A,
        trace_mul_cycle, ← Matrix.mul_assoc]; simp [U, Matrix.trace, Matrix.mul_diagonal],
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (star U * A * U) j j =
        ⟪hB.eigenvectorBasis j, A.toEuclideanLin (hB.eigenvectorBasis j)⟫_ℂ by
      simp only [Matrix.mul_apply, Matrix.star_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, toLpLin_apply, mulVec, Finset.sum_mul, Pi.star_apply, RCLike.star_def,
        IsHermitian.eigenvectorUnitary_apply, U]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Spectral weight `⟨eⱼ | ρ_ε | eⱼ⟩` in the eigenbasis of the regularized relative surprisal. -/
def regSpectralProb (ρ σ : Matrix n n ℂ) (ε : ℝ) (j : n) : ℝ :=
  (⟪(isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)).eigenvectorBasis j,
    (regState ρ ε).toEuclideanLin
      ((isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)).eigenvectorBasis j)⟫_ℂ).re
theorem regSpectralProb_def (ρ σ : Matrix n n ℂ) (ε : ℝ) (j : n) : regSpectralProb ρ σ ε j =
    (⟪(isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)).eigenvectorBasis j,
      (regState ρ ε).toEuclideanLin ((isHermitian_quantumRelSurprisal
        (regState ρ ε) (regState σ ε)).eigenvectorBasis j)⟫_ℂ).re := by rfl
/-- Spectral moment-generating sum `∑ j, p'_ε(j) exp((α - 1) λ̃ⱼ)` for the regularized states. -/
def regSpectralSum (ρ σ : Matrix n n ℂ) (ε α : ℝ) : ℝ :=
  ∑ j : n, regSpectralProb ρ σ ε j * Real.exp ((α - 1) *
    (isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)).eigenvalues j)
theorem regSpectralSum_def (ρ σ : Matrix n n ℂ) (ε α : ℝ) :
    regSpectralSum ρ σ ε α = ∑ j : n, regSpectralProb ρ σ ε j * Real.exp ((α - 1) *
      (isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)).eigenvalues j) := by rfl
/-- Exponentially tilted spectral distribution `qⱼ(α) := p'_ε(j) exp((α - 1) λ̃ⱼ) / κ(α)`. -/
def regTiltedProb (ρ σ : Matrix n n ℂ) (ε α : ℝ) (j : n) : ℝ :=
  regSpectralProb ρ σ ε j * Real.exp ((α - 1) *
    (isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)).eigenvalues j) /
      regSpectralSum ρ σ ε α
theorem regTiltedProb_def (ρ σ : Matrix n n ℂ) (ε α : ℝ) (j : n) :
    regTiltedProb ρ σ ε α j = regSpectralProb ρ σ ε j * Real.exp ((α - 1) *
      (isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)).eigenvalues j) /
        regSpectralSum ρ σ ε α := by rfl

/-- Uniform lower bound `ε / |n| ≤ regSpectralProb ρ σ ε j` for `ρ.PosSemidef` and `ε ≤ 1`. -/
theorem regSpectralProb_ge_div_card {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ≤ 1) (j : n) : ε / (Fintype.card n : ℝ) ≤ regSpectralProb ρ σ ε j := by
  set hΔ := isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)
  set v : n → ℂ := (hΔ.eigenvectorBasis j).ofLp
  have hnorm1 : (star v ⬝ᵥ v).re = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    simp [inner_self_eq_norm_sq_to_K, hΔ.eigenvectorBasis.orthonormal.1 j]
  have hnn := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp (loewner_le_regState hρ hε)).dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, one_mulVec,
    dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hnorm1, mul_one] at hnn
  have heq : regSpectralProb ρ σ ε j = (star v ⬝ᵥ regState ρ ε *ᵥ v).re := by
    rw [regSpectralProb_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  linarith
/-- Strict positivity of `regSpectralProb ρ σ ε j` for a density matrix `ρ` and `ε ∈ (0, 1]`. -/
theorem regSpectralProb_pos {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (j : n) : 0 < regSpectralProb ρ σ ε j :=
  have := hρ.nonempty; lt_of_lt_of_le (div_pos hε.1 (Nat.cast_pos.mpr Fintype.card_pos))
    (regSpectralProb_ge_div_card hρ.posSemidef σ hε.2 j)
/-- Unit-sum normalization `∑ j, regSpectralProb ρ σ ε j = 1` for `ε ∈ [0, 1]`. -/
theorem sum_regSpectralProb {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) : ∑ j : n, regSpectralProb ρ σ ε j = 1 := by
  set hΔ := isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)
  have h := re_trace_mul_cfc_of_isHermitian (regState ρ ε) hΔ (fun _ : ℝ ↦ (1 : ℝ))
  simp only [cfc_const_one ℝ _ hΔ.isSelfAdjoint, mul_one,
    (isDensityMatrix_regState hρ hε).trace, Complex.one_re] at h; exact h.symm
/-- Spectral identity `regSpectralSum ρ σ ε α = cuQGenFun (regState ρ ε) (regState σ ε) (α - 1)`.
-/
theorem regSpectralSum_eq_cuQGenFun {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (α : ℝ) :
    regSpectralSum ρ σ ε α = cuQGenFun (regState ρ ε) (regState σ ε) (α - 1) := by
  set hΔ := isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)
  rw [cuQGenFun_of_posDef (posDef_regState hρ hε),
    show exp ((α - 1) • quantumRelSurprisal (regState ρ ε) (regState σ ε)) =
        cfc (fun x : ℝ ↦ Real.exp ((α - 1) * x)) (quantumRelSurprisal (regState ρ ε) (regState σ ε))
      by rw [← (hΔ.smul (IsSelfAdjoint.all (α - 1))).cfc_exp, ← cfc_comp_smul (α - 1) Real.exp _
        Real.continuous_exp.continuousOn hΔ.isSelfAdjoint]; rfl,
    re_trace_mul_cfc_of_isHermitian (regState ρ ε) hΔ (fun x : ℝ ↦ Real.exp ((α - 1) * x))]; rfl
/-- Positivity of `regSpectralSum ρ σ ε α`. -/
theorem regSpectralSum_pos {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (α : ℝ) : 0 < regSpectralSum ρ σ ε α :=
  regSpectralSum_eq_cuQGenFun hρ σ hε α ▸ cuQGenFun_pos_of_isDensityMatrix
    (isDensityMatrix_regState hρ (Set.Ioc_subset_Icc_self hε)) (regState σ ε) (α - 1)
/-- Strict positivity of every tilted spectral weight `regTiltedProb ρ σ ε α j`. -/
theorem regTiltedProb_pos {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (α : ℝ) (j : n) : 0 < regTiltedProb ρ σ ε α j :=
  div_pos (mul_pos (regSpectralProb_pos hρ σ hε j) (Real.exp_pos _)) (regSpectralSum_pos hρ σ hε α)
/-- Unit-sum normalization `∑ j, regTiltedProb ρ σ ε α j = 1` of the tilted distribution. -/
theorem sum_regTiltedProb {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (α : ℝ) : ∑ j : n, regTiltedProb ρ σ ε α j = 1 := by
  simp_rw [regTiltedProb_def]
  rw [← Finset.sum_div, ← regSpectralSum_def, div_self (regSpectralSum_pos hρ σ hε α).ne']

/-- Exact quotient-rule derivative of `t ↦ regCuQRenyi t ρ σ ε` at every `α ≠ 1`. -/
theorem hasDerivAt_regCuQRenyi_eq_classicalRelEntropy_div_sq {ρ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {α : ℝ}
    (hα : α ≠ 1) : HasDerivAt (fun t ↦ regCuQRenyi t ρ σ ε)
      (classicalRelEntropy (regTiltedProb ρ σ ε α) (regSpectralProb ρ σ ε) / (α - 1) ^ 2) α := by
  set hΔ := isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)
  set p := regSpectralProb ρ σ ε; set q := regTiltedProb ρ σ ε α
  set κ : ℝ → ℝ := fun t ↦ regSpectralSum ρ σ ε t
  set κ' : ℝ := ∑ j : n, p j * hΔ.eigenvalues j * Real.exp ((α - 1) * hΔ.eigenvalues j)
  have hκ_pos : 0 < κ α := regSpectralSum_pos hρ σ hε α
  have hκ_deriv : HasDerivAt κ κ' α := by
    simpa [κ, κ', regSpectralSum_def, p, hΔ] using HasDerivAt.fun_sum fun j _ ↦ by
      simpa only [Function.comp_def, id_eq, one_mul, mul_comm (Real.exp _), mul_assoc] using
        ((Real.hasDerivAt_exp ((α - 1) * hΔ.eigenvalues j)).comp α
          (((hasDerivAt_id α).sub_const 1).mul_const (hΔ.eigenvalues j))).const_mul (p j)
  have hquot := (hκ_deriv.log hκ_pos.ne').fun_div ((hasDerivAt_id α).sub_const 1)
    (sub_ne_zero.mpr hα)
  have hnum : (κ' / κ α) * (α - 1) - Real.log (κ α) * 1 = classicalRelEntropy q p := by
    have hdiv : κ' / κ α = ∑ j : n, q j * hΔ.eigenvalues j := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [q, regTiltedProb_def, p, κ]; ring
    rw [hdiv, classicalRelEntropy_def, mul_comm _ (α - 1), Finset.mul_sum,
      ← show Real.log (κ α) * ∑ j : n, q j = Real.log (κ α) * 1 by
        rw [sum_regTiltedProb hρ σ hε α], Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpj : p j ≠ 0 := (regSpectralProb_pos hρ σ hε j).ne'
    rw [show q j / p j = Real.exp ((α - 1) * hΔ.eigenvalues j) / κ α by
          rw [show q j = p j * Real.exp ((α - 1) * hΔ.eigenvalues j) / κ α from
            regTiltedProb_def ρ σ ε α j]; field_simp [hpj, hκ_pos.ne'],
      Real.log_div (Real.exp_pos _).ne' hκ_pos.ne', Real.log_exp]; ring
  rw [show (fun t : ℝ ↦ regCuQRenyi t ρ σ ε) = fun t : ℝ ↦ Real.log (κ t) / (t - 1) from
    funext fun t ↦ by rw [regCuQRenyi_def, cuQRenyiReal_def, cuQCGF_def,
      ← regSpectralSum_eq_cuQGenFun hρ σ hε t, div_eq_inv_mul]]
  rwa [id_eq, hnum] at hquot

/-- Nonnegativity of the derivative of `α ↦ regCuQRenyi α ρ σ ε` at every `α ≠ 1`. -/
theorem deriv_regCuQRenyi_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {α : ℝ} (hα : α ≠ 1) :
    0 ≤ deriv (fun t ↦ regCuQRenyi t ρ σ ε) α :=
  (hasDerivAt_regCuQRenyi_eq_classicalRelEntropy_div_sq hρ σ hε hα).deriv ▸
    div_nonneg (classicalRelEntropy_nonneg_of_pos (regTiltedProb_pos hρ σ hε α)
      (regSpectralProb_pos hρ σ hε) (sum_regTiltedProb hρ σ hε α)
      (sum_regSpectralProb hρ σ (Set.Ioc_subset_Icc_self hε))) (sq_nonneg _)
/-- Regularized states `regState ρ ε` and `regState σ ε` coincide iff `ε = 1` or `ρ = σ`. -/
theorem regState_eq_iff (ρ σ : Matrix n n ℂ) (ε : ℝ) :
    regState ρ ε = regState σ ε ↔ ε = 1 ∨ ρ = σ := by
  rw [regState_def, regState_def, add_left_inj, ← sub_eq_zero, ← smul_sub, smul_eq_zero,
    sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- Vanishing criterion for the derivative of `α ↦ regCuQRenyi α ρ σ ε` at `α ≠ 1`. -/
theorem deriv_regCuQRenyi_eq_zero_iff {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {α : ℝ} (hα : α ≠ 1) :
    deriv (fun t ↦ regCuQRenyi t ρ σ ε) α = 0 ↔ regState ρ ε = regState σ ε := by
  rw [(hasDerivAt_regCuQRenyi_eq_classicalRelEntropy_div_sq hρ σ hε hα).deriv, div_eq_zero_iff,
    sq_eq_zero_iff, sub_eq_zero, or_iff_left hα,
    classicalRelEntropy_eq_zero_iff_of_pos (regTiltedProb_pos hρ σ hε α)
      (regSpectralProb_pos hρ σ hε) (sum_regTiltedProb hρ σ hε α)
      (sum_regSpectralProb hρ σ (Set.Ioc_subset_Icc_self hε))]
  set hΔ := isHermitian_quantumRelSurprisal (regState ρ ε) (regState σ ε)
  have hκ_pos : 0 < regSpectralSum ρ σ ε α := regSpectralSum_pos hρ σ hε α
  refine ⟨fun hqp ↦ ?_, fun heq ↦ funext fun j ↦ ?_⟩
  · set c : ℝ := Real.log (regSpectralSum ρ σ ε α) / (α - 1)
    have heig (j : n) : hΔ.eigenvalues j = c := by
      have hj := congrFun hqp j; rw [regTiltedProb_def] at hj
      have hlog := congrArg Real.log (show Real.exp ((α - 1) * hΔ.eigenvalues j) =
        regSpectralSum ρ σ ε α from mul_left_cancel₀ (regSpectralProb_pos hρ σ hε j).ne'
          (by linarith [(div_eq_iff hκ_pos.ne').mp hj]))
      rw [Real.log_exp] at hlog
      exact eq_div_of_mul_eq (sub_ne_zero.mpr hα) (mul_comm (hΔ.eigenvalues j) (α - 1) ▸ hlog)
    have hΔ_eq : cfc Real.log (regState ρ ε) - cfc Real.log (regState σ ε) =
        c • (1 : Matrix n n ℂ) := by
      rw [← quantumRelSurprisal_def, hΔ.spectral_theorem, Unitary.conjStarAlgAut_apply,
        show diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) = (c : ℂ) • (1 : Matrix n n ℂ) by
          ext i j; by_cases hij : i = j <;> simp [hij, heig], Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self, Complex.coe_smul]
    have hexp_eq : regState ρ ε = Real.exp c • regState σ ε := by
      rw [← (posDef_regState hρ hε).exp_cfc_log, eq_add_of_sub_eq' hΔ_eq,
        Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]),
        (posDef_regState hσ hε).exp_cfc_log,
        show exp (c • (1 : Matrix n n ℂ)) = Real.exp c • (1 : Matrix n n ℂ) by
          rw [← ((isHermitian_one (n := n) (α := ℂ)).smul (IsSelfAdjoint.all c)).cfc_exp,
            ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one],
        Matrix.mul_smul, Matrix.mul_one]
    have htr := congrArg (fun M ↦ M.trace.re) hexp_eq
    simp only [trace_smul, (isDensityMatrix_regState hρ (Set.Ioc_subset_Icc_self hε)).trace,
      (isDensityMatrix_regState hσ (Set.Ioc_subset_Icc_self hε)).trace, Complex.real_smul,
      mul_one, Complex.one_re, Complex.ofReal_re] at htr
    rw [hexp_eq, ← htr, one_smul]
  · have heig0 (k : n) : hΔ.eigenvalues k = 0 :=
      congrFun (hΔ.eigenvalues_eq_zero_iff.mpr (by rw [quantumRelSurprisal_def, heq, sub_self])) k
    have hκ1 : regSpectralSum ρ σ ε α = 1 := by
      rw [regSpectralSum_def]; simpa [heig0] using
        sum_regSpectralProb hρ σ (Set.Ioc_subset_Icc_self hε)
    rw [regTiltedProb_def, heig0 j, mul_zero, Real.exp_zero, mul_one, hκ1, div_one]

private lemma tendsto_regCuQRenyi_one_aux {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (σ : Matrix n n ℂ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    let hρ_reg := isDensityMatrix_regState hρ (Set.Ioc_subset_Icc_self hε)
    Tendsto (fun α : ℝ ↦ regCuQRenyi α ρ σ ε) (𝓝[≠] 1)
      (𝓝 ((supportState hρ_reg.posSemidef *
        supportRelSurprisal hρ_reg.posSemidef (regState σ ε)).trace.re)) := by
  intro hρ_reg; have hd := hasDerivAt_cuQCGF hρ_reg (regState σ ε) 0
  simp only [zero_smul, exp_zero, Matrix.mul_one, cuQGenFun_zero_of_isDensityMatrix hρ_reg,
    div_one] at hd
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hα ↦ sub_ne_zero.mpr hα⟩)).congr'
    (by filter_upwards [self_mem_nhdsWithin] with α _
        simp only [Function.comp_apply, slope_def_field, sub_zero, cuQCGF_zero hρ_reg,
          regCuQRenyi_def, cuQRenyiReal_def, div_eq_inv_mul])
/-- Punctured limit of `α ↦ regCuQRenyi α ρ σ ε` as `α → 1` equals `S(ρ_ε ‖ σ_ε)`. -/
theorem tendsto_regCuQRenyi_one {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun α : ℝ ↦ regCuQRenyi α ρ σ ε) (𝓝[≠] 1)
      (𝓝 (((regState ρ ε).relativeEntropy (regState σ ε)).toReal)) :=
  (toReal_relativeEntropy_eq_re_trace_supportState (isAdmissiblePair_regState hρ hσ hε)).symm ▸
    tendsto_regCuQRenyi_one_aux hρ σ hε

private lemma monotoneOn_regCuQRenyi_of_convex {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (σ : Matrix n n ℂ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {D : Set ℝ} (hD : Convex ℝ D)
    (h1 : (1 : ℝ) ∉ D) : MonotoneOn (fun α ↦ regCuQRenyi α ρ σ ε) D :=
  monotoneOn_of_deriv_nonneg hD
    (fun _ hx ↦ (hasDerivAt_regCuQRenyi_eq_classicalRelEntropy_div_sq hρ σ hε
      fun h ↦ h1 (h ▸ hx)).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (hasDerivAt_regCuQRenyi_eq_classicalRelEntropy_div_sq hρ σ hε
      fun h ↦ h1 (h ▸ interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun _ hx ↦ deriv_regCuQRenyi_nonneg hρ σ hε fun h ↦ h1 (h ▸ interior_subset hx))
/-- Monotonicity of `α ↦ regCuQRenyi α ρ σ ε` on `(-∞, 1)`. -/
theorem monotoneOn_regCuQRenyi_Iio_one {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (σ : Matrix n n ℂ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    MonotoneOn (fun α ↦ regCuQRenyi α ρ σ ε) (Set.Iio 1) :=
  monotoneOn_regCuQRenyi_of_convex hρ σ hε (convex_Iio 1) (lt_irrefl 1)
/-- Monotonicity of `α ↦ regCuQRenyi α ρ σ ε` on `(1, ∞)`. -/
theorem monotoneOn_regCuQRenyi_Ioi_one {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (σ : Matrix n n ℂ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    MonotoneOn (fun α ↦ regCuQRenyi α ρ σ ε) (Set.Ioi 1) :=
  monotoneOn_regCuQRenyi_of_convex hρ σ hε (convex_Ioi 1) (lt_irrefl 1)

/-- Global monotonicity of `α ↦ regCuQRenyi α ρ σ ε` on `ℝ \ {1}`. -/
theorem monotoneOn_regCuQRenyi {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    MonotoneOn (fun α ↦ regCuQRenyi α ρ σ ε) ({1}ᶜ : Set ℝ) := by
  intro α₁ hα₁ α₂ hα₂ hle
  rcases lt_or_gt_of_ne (show α₁ ≠ 1 from hα₁) with h₁ | h₁
  · rcases lt_or_gt_of_ne (show α₂ ≠ 1 from hα₂) with h₂ | h₂
    · exact monotoneOn_regCuQRenyi_Iio_one hρ σ hε h₁ h₂ hle
    · have hlim := tendsto_regCuQRenyi_one_aux hρ σ hε
      exact (ge_of_tendsto (hlim.mono_left (nhdsWithin_mono 1 fun _ hx ↦ ne_of_lt hx))
        (by filter_upwards [Ioo_mem_nhdsLT h₁] with t ht
            exact monotoneOn_regCuQRenyi_Iio_one hρ σ hε h₁ ht.2 ht.1.le)).trans
        (le_of_tendsto (hlim.mono_left (nhdsWithin_mono 1 fun _ hx ↦ ne_of_gt hx))
          (by filter_upwards [Ioo_mem_nhdsGT h₂] with t ht
              exact monotoneOn_regCuQRenyi_Ioi_one hρ σ hε ht.1 h₂ ht.2.le))
  · exact monotoneOn_regCuQRenyi_Ioi_one hρ σ hε h₁ (lt_of_lt_of_le h₁ hle) hle

/-- Strict global monotonicity of `α ↦ regCuQRenyi α ρ σ ε` on `ℝ \ {1}` when `ρ ≠ σ` and
`ε ∈ (0, 1)`. -/
theorem strictMonoOn_regCuQRenyi_of_ne {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hne : ρ ≠ σ) :
    StrictMonoOn (fun α ↦ regCuQRenyi α ρ σ ε) ({1}ᶜ : Set ℝ) := by
  have hε' := Set.Ioo_subset_Ioc_self hε
  have hreg_ne : regState ρ ε ≠ regState σ ε := by
    rw [ne_eq, regState_eq_iff]; push Not; exact ⟨hε.2.ne, hne⟩
  have hstrict {D : Set ℝ} (hD : Convex ℝ D) (h1 : (1 : ℝ) ∉ D) :
      StrictMonoOn (fun α ↦ regCuQRenyi α ρ σ ε) D := strictMonoOn_of_deriv_pos hD
    (fun _ hx ↦ (hasDerivAt_regCuQRenyi_eq_classicalRelEntropy_div_sq hρ σ hε'
      fun h ↦ h1 (h ▸ hx)).continuousAt.continuousWithinAt)
    (fun _ hx ↦ lt_of_le_of_ne
      (deriv_regCuQRenyi_nonneg hρ σ hε' fun h ↦ h1 (h ▸ interior_subset hx))
      (Ne.symm ((deriv_regCuQRenyi_eq_zero_iff hρ hσ hε'
        fun h ↦ h1 (h ▸ interior_subset hx)).not.mpr hreg_ne)))
  intro α₁ hα₁ α₂ hα₂ hlt
  rcases lt_or_gt_of_ne (show α₁ ≠ 1 from hα₁) with h₁ | h₁
  · rcases lt_or_gt_of_ne (show α₂ ≠ 1 from hα₂) with h₂ | h₂
    · exact hstrict (convex_Iio 1) (lt_irrefl 1) h₁ h₂ hlt
    · exact lt_of_lt_of_le
        (hstrict (convex_Iio 1) (lt_irrefl 1) h₁ (by linarith : (α₁ + 1) / 2 < 1) (by linarith))
        (monotoneOn_regCuQRenyi hρ σ hε' (ne_of_lt (by linarith)) hα₂ (by linarith))
  · exact hstrict (convex_Ioi 1) (lt_irrefl 1) h₁ (h₁.trans hlt) hlt
end GlobalMonotonicity

/-! ### Part 2: Order-Zero Regularized Functional and Relative Quantumness -/

section RelativeQuantumness
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Closed-form expression for `regCuQRenyi 0 ρ σ ε` as a negative log trace exponential. -/
theorem regCuQRenyi_zero_eq {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix n n ℂ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    regCuQRenyi 0 ρ σ ε = -Real.log ((regState ρ ε *
      exp (cfc Real.log (regState σ ε) - cfc Real.log (regState ρ ε))).trace.re) := by
  rw [regCuQRenyi_eq 0 hρ σ hε, show ((0 : ℝ) - 1) • (cfc Real.log (regState ρ ε) -
      cfc Real.log (regState σ ε)) = cfc Real.log (regState σ ε) - cfc Real.log (regState ρ ε) by
    rw [zero_sub, neg_one_smul, neg_sub]]; norm_num
/-- Nonpositivity of `regCuQRenyi 0 ρ σ ε` via the Golden–Thompson inequality. -/
theorem regCuQRenyi_zero_nonpos {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) : regCuQRenyi 0 ρ σ ε ≤ 0 := by
  rw [regCuQRenyi_zero_eq hρ σ hε, neg_nonpos]
  have hgt := (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (regState ρ ε)))
    |>.re_trace_exp_add_le (quantumRelSurprisal_def (regState σ ε) (regState ρ ε) ▸
      isHermitian_quantumRelSurprisal (regState σ ε) (regState ρ ε))
  rw [add_sub_cancel, (posDef_regState hρ hε).exp_cfc_log, (posDef_regState hσ hε).exp_cfc_log,
    (isDensityMatrix_regState hσ (Set.Ioc_subset_Icc_self hε)).re_trace] at hgt
  exact Real.log_nonneg hgt

/-- Relative quantumness `Q(ρ ‖ σ) := -cuQRenyiReal 0 ρ σ`. -/
def relativeQuantumness (ρ σ : Matrix n n ℂ) : ℝ := -cuQRenyiReal 0 ρ σ
theorem relativeQuantumness_def (ρ σ : Matrix n n ℂ) :
    relativeQuantumness ρ σ = -cuQRenyiReal 0 ρ σ := by rfl
/-- Regularized relative quantumness `Q(ρ_ε ‖ σ_ε) := -regCuQRenyi 0 ρ σ ε`. -/
def regRelativeQuantumness (ρ σ : Matrix n n ℂ) (ε : ℝ) : ℝ := -regCuQRenyi 0 ρ σ ε
theorem regRelativeQuantumness_def (ρ σ : Matrix n n ℂ) (ε : ℝ) :
    regRelativeQuantumness ρ σ ε = -regCuQRenyi 0 ρ σ ε := by rfl
/-- Regularized relative quantumness equals `relativeQuantumness` on the regularized states. -/
theorem regRelativeQuantumness_eq_relativeQuantumness (ρ σ : Matrix n n ℂ) (ε : ℝ) :
    regRelativeQuantumness ρ σ ε = relativeQuantumness (regState ρ ε) (regState σ ε) := by
  rw [regRelativeQuantumness_def, regCuQRenyi_def, relativeQuantumness_def]

private lemma cfc_log_commute_iff {m : Type*} [Fintype m] [DecidableEq m] {P Q : Matrix m m ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    cfc Real.log P * cfc Real.log Q = cfc Real.log Q * cfc Real.log P ↔ P * Q = Q * P := by
  have hlogP := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log P)
  have hlogQ := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Q)
  refine ⟨fun h ↦ ?_, fun h ↦ (hQ.isHermitian.cfc_mul_eq_mul_cfc hQ.isHermitian
    (hP.isHermitian.cfc_mul_eq_mul_cfc hP.isHermitian h Real.log).symm Real.log).symm⟩
  have h1 := hlogP.cfc_mul_eq_mul_cfc hlogP h Real.exp; rw [hlogP.cfc_exp, hP.exp_cfc_log] at h1
  have h2 := hlogQ.cfc_mul_eq_mul_cfc hlogQ h1.symm Real.exp
  rw [hlogQ.cfc_exp, hQ.exp_cfc_log] at h2; exact h2.symm

private lemma supportIsometry_conj_of_ker_eq {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker σ.mulVecLin) :
    supportIsometry hρ * ((supportIsometry hρ)ᴴ * σ * supportIsometry hρ) *
      (supportIsometry hρ)ᴴ = σ := by
  set V := supportIsometry hρ
  have hρQ : ρ * (1 - V * Vᴴ) = 0 := by
    simpa only [V, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      conjTranspose_conjTranspose, hρ.isHermitian.eq, conjTranspose_zero] using
      congrArg conjTranspose (one_sub_supportIsometry_mul_conjTranspose_mul hρ)
  have hσQ : σ * (1 - V * Vᴴ) = 0 := by
    ext i j
    have hcol : ((1 : Matrix n n ℂ) - V * Vᴴ) *ᵥ Pi.single j 1 ∈ LinearMap.ker ρ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hρQ, zero_mulVec]
    rw [hker, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec] at hcol
    simpa [mulVec_single, mul_one] using congrFun hcol i
  have h2 : σ * (V * Vᴴ) = σ := (sub_eq_zero.mp (by simpa [Matrix.mul_sub] using hσQ)).symm
  have h1 : (V * Vᴴ) * σ = σ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hσ.isHermitian.eq] using
      congrArg conjTranspose h2
  calc V * (Vᴴ * σ * V) * Vᴴ = ((V * Vᴴ) * σ) * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
    _ = σ := by rw [h1, h2]

private lemma posDef_support_conj_of_ker_eq {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker σ.mulVecLin) :
    ((supportIsometry hρ)ᴴ * σ * supportIsometry hρ).PosDef := by
  set V := supportIsometry hρ
  refine (hσ.conjTranspose_mul_mul_same V).posDef_iff_mulVec_injective.mpr fun y₁ y₂ hy ↦ ?_
  have hσVy : σ *ᵥ (V *ᵥ (y₁ - y₂)) = 0 := by
    rw [← supportIsometry_conj_of_ker_eq hρ hσ hker, mulVec_mulVec,
      Matrix.mul_assoc (V * (Vᴴ * σ * V)), conjTranspose_mul_supportIsometry hρ, Matrix.mul_one,
      ← mulVec_mulVec, mulVec_sub, hy, sub_self, mulVec_zero]
  have hρVy : ρ *ᵥ (V *ᵥ (y₁ - y₂)) = 0 := by
    have hmem : V *ᵥ (y₁ - y₂) ∈ LinearMap.ker σ.mulVecLin := hσVy; rwa [← hker] at hmem
  exact sub_eq_zero.mp ((posDef_supportState hρ).mulVec_injective <| by
    rw [supportState_def, ← mulVec_mulVec, ← mulVec_mulVec, hρVy, mulVec_zero, mulVec_zero])

private lemma relativeQuantumness_support_gt_of_ker_eq {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker σ.mulVecLin) :
    let σs := (supportIsometry hρ.posSemidef)ᴴ * σ * supportIsometry hρ.posSemidef
    let A := cfc Real.log (supportState hρ.posSemidef); let B := cfc Real.log σs - A
    relativeQuantumness ρ σ = Real.log ((exp A * exp B).trace.re) ∧
      (exp (A + B)).trace.re = 1 ∧ 1 ≤ (exp A * exp B).trace.re := by
  intro σs A B; set V := supportIsometry hρ.posSemidef
  have hV : Vᴴ * V = 1 := conjTranspose_mul_supportIsometry hρ.posSemidef
  have hσV : V * σs * Vᴴ = σ := supportIsometry_conj_of_ker_eq hρ.posSemidef hσ.posSemidef hker
  have hlogσ : Vᴴ * cfc Real.log σ * V = cfc Real.log σs := by
    conv_lhs => rw [← hσV, cfc_conj_of_conjTranspose_mul_self hV Real.log_zero σs]
    calc Vᴴ * (V * cfc Real.log σs * Vᴴ) * V
        = (Vᴴ * V) * cfc Real.log σs * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = cfc Real.log σs := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have hA : A.IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (supportState hρ.posSemidef))
  have hB : B.IsHermitian := by
    simpa only [A, B, quantumRelSurprisal_def] using
      isHermitian_quantumRelSurprisal σs (supportState hρ.posSemidef)
  have htr : (exp (A + B)).trace.re = 1 := by
    rw [show A + B = cfc Real.log σs by simp [A, B],
      (posDef_support_conj_of_ker_eq hρ.posSemidef hσ.posSemidef hker).exp_cfc_log,
      ← trace_conj_of_conjTranspose_mul_self hV σs, hσV, hσ.trace, Complex.one_re]
  refine ⟨?_, htr, by simpa [htr] using hA.re_trace_exp_add_le hB⟩
  rw [relativeQuantumness_def, cuQRenyiReal_def, cuQCGF_def,
    cuQGenFun_of_posSemidef hρ.posSemidef, supportRelSurprisal_def, hlogσ,
    (posDef_supportState hρ.posSemidef).exp_cfc_log]; norm_num [A, B]

/-- Nonnegativity of relative quantumness for density matrices sharing the same kernel. -/
theorem relativeQuantumness_nonneg_of_ker_eq {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker σ.mulVecLin) :
    0 ≤ relativeQuantumness ρ σ := by
  obtain ⟨heq, _, hge⟩ := relativeQuantumness_support_gt_of_ker_eq hρ hσ hker
  rw [heq]; exact Real.log_nonneg hge

/-- Vanishing criterion for equal-support density matrices:
`relativeQuantumness ρ σ = 0` iff `ρ * σ = σ * ρ`. -/
theorem relativeQuantumness_eq_zero_iff_of_ker_eq {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker σ.mulVecLin) :
    relativeQuantumness ρ σ = 0 ↔ ρ * σ = σ * ρ := by
  obtain ⟨heq, htr, hgt⟩ := relativeQuantumness_support_gt_of_ker_eq hρ hσ hker
  set V := supportIsometry hρ.posSemidef; set ρs := supportState hρ.posSemidef
  set σs := Vᴴ * σ * V; set A := cfc Real.log ρs; set B := cfc Real.log σs - A
  have hA : A.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log ρs)
  have hB : B.IsHermitian := by
    simpa only [A, B, quantumRelSurprisal_def] using isHermitian_quantumRelSurprisal σs ρs
  rw [heq, show Real.log ((exp A * exp B).trace.re) = 0 ↔
        RCLike.re (exp (A + B)).trace = RCLike.re (exp A * exp B).trace by
      simp only [RCLike.re_to_complex, htr, Real.log_eq_zero]
      exact ⟨fun h ↦ by rcases h with h0 | h1 | hm1 <;> linarith, fun h ↦ Or.inr (Or.inl h.symm)⟩,
    hA.re_trace_exp_add_eq_iff hB, show A * B = B * A ↔
        cfc Real.log ρs * cfc Real.log σs = cfc Real.log σs * cfc Real.log ρs by
      simp only [A, B, Matrix.mul_sub, Matrix.sub_mul, sub_eq_sub_iff_add_eq_add]
      exact ⟨fun h ↦ by simpa [add_comm] using h, fun h ↦ by simpa [add_comm] using h⟩,
    cfc_log_commute_iff (posDef_supportState hρ.posSemidef)
      (posDef_support_conj_of_ker_eq hρ.posSemidef hσ.posSemidef hker)]
  have hρV : V * ρs * Vᴴ = ρ := supportIsometry_conj_supportState hρ.posSemidef
  have hσV : V * σs * Vᴴ = σ := supportIsometry_conj_of_ker_eq hρ.posSemidef hσ.posSemidef hker
  have hV : Vᴴ * V = 1 := conjTranspose_mul_supportIsometry hρ.posSemidef
  have hconj (X Y : Matrix (SupportIdx hρ.posSemidef) (SupportIdx hρ.posSemidef) ℂ) :
      (V * X * Vᴴ) * (V * Y * Vᴴ) = V * (X * Y) * Vᴴ :=
    calc (V * X * Vᴴ) * (V * Y * Vᴴ) = V * (X * (Vᴴ * V) * Y) * Vᴴ := by simp [Matrix.mul_assoc]
      _ = V * (X * Y) * Vᴴ := by rw [hV, Matrix.mul_one]
  refine ⟨fun hcomm ↦ by rw [← hρV, ← hσV, hconj, hconj, hcomm], fun hcomm ↦ ?_⟩
  have hcancel (M : Matrix (SupportIdx hρ.posSemidef) (SupportIdx hρ.posSemidef) ℂ) :
      Vᴴ * (V * M * Vᴴ) * V = M :=
    calc Vᴴ * (V * M * Vᴴ) * V = (Vᴴ * V) * M * (Vᴴ * V) := by simp [Matrix.mul_assoc]
      _ = M := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have hback := congrArg (fun M ↦ Vᴴ * M * V)
    (show V * (ρs * σs) * Vᴴ = V * (σs * ρs) * Vᴴ by rw [← hconj, ← hconj, hρV, hσV, hcomm])
  rwa [hcancel, hcancel] at hback

/-- Strict positivity for equal-support density matrices:
`0 < relativeQuantumness ρ σ` iff `ρ * σ ≠ σ * ρ`. -/
theorem relativeQuantumness_pos_iff_of_ker_eq {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker σ.mulVecLin) :
    0 < relativeQuantumness ρ σ ↔ ρ * σ ≠ σ * ρ := by
  rw [lt_iff_le_and_ne, and_iff_right (relativeQuantumness_nonneg_of_ker_eq hρ hσ hker),
    ne_comm, ne_eq, relativeQuantumness_eq_zero_iff_of_ker_eq hρ hσ hker]
/-- Nonnegativity of regularized relative quantumness for `ε ∈ (0, 1]`. -/
theorem regRelativeQuantumness_nonneg {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ regRelativeQuantumness ρ σ ε := neg_nonneg.mpr (regCuQRenyi_zero_nonpos hρ hσ hε)
/-- Vanishing criterion for regularized relative quantumness for `ε ∈ (0, 1)`. -/
theorem regRelativeQuantumness_eq_zero_iff {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    regRelativeQuantumness ρ σ ε = 0 ↔ ρ * σ = σ * ρ := by
  have hε' := Set.Ioo_subset_Ioc_self hε
  rw [regRelativeQuantumness_eq_relativeQuantumness, relativeQuantumness_eq_zero_iff_of_ker_eq
      (isDensityMatrix_regState hρ (Set.Ioc_subset_Icc_self hε'))
      (isDensityMatrix_regState hσ (Set.Ioc_subset_Icc_self hε'))
      (by rw [LinearMap.ker_eq_bot.mpr (posDef_regState hρ hε').mulVec_injective,
        LinearMap.ker_eq_bot.mpr (posDef_regState hσ hε').mulVec_injective]),
    ← sub_eq_zero, regState_commutator, smul_eq_zero, sq_eq_zero_iff, sub_eq_zero,
    or_iff_right (ne_of_gt hε.2), sub_eq_zero]
/-- Strict positivity for regularized relative quantumness for `ε ∈ (0, 1)`. -/
theorem regRelativeQuantumness_pos_iff {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 < regRelativeQuantumness ρ σ ε ↔ ρ * σ ≠ σ * ρ := by
  rw [lt_iff_le_and_ne, and_iff_right (regRelativeQuantumness_nonneg hρ hσ
    (Set.Ioo_subset_Ioc_self hε)), ne_comm, ne_eq, regRelativeQuantumness_eq_zero_iff hρ hσ hε]
end RelativeQuantumness

/-! ### Part 3: Commutativity-Preserving Channels and the QDPI Conjecture -/

section CoPChannelsBasic
variable {n : Type*} [Fintype n]

/-- Every CPTP channel maps density matrices to density matrices. -/
theorem isDensityMatrix_of_isCPTP {𝒩 : Module.End ℂ (Matrix n n ℂ)} (h𝒩 : Matrix.IsCPTP 𝒩)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) : (𝒩 ρ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨h𝒩.1.posSemidef hρ.posSemidef, (h𝒩.2 ρ).trans hρ.trace⟩
/-- A CPTP channel is commutativity-preserving (CoP) if it maps commuting density matrices to
commuting outputs. -/
def IsCoPChannel (𝒩 : Module.End ℂ (Matrix n n ℂ)) : Prop :=
  Matrix.IsCPTP 𝒩 ∧ ∀ ρ σ : Matrix n n ℂ, ρ.IsDensityMatrix → σ.IsDensityMatrix →
    ρ * σ = σ * ρ → 𝒩 ρ * 𝒩 σ = 𝒩 σ * 𝒩 ρ
theorem isCoPChannel_def (𝒩 : Module.End ℂ (Matrix n n ℂ)) :
    IsCoPChannel 𝒩 = (Matrix.IsCPTP 𝒩 ∧ ∀ ρ σ : Matrix n n ℂ, ρ.IsDensityMatrix →
      σ.IsDensityMatrix → ρ * σ = σ * ρ → 𝒩 ρ * 𝒩 σ = 𝒩 σ * 𝒩 ρ) := by rfl
theorem isCoPChannel_iff {𝒩 : Module.End ℂ (Matrix n n ℂ)} :
    IsCoPChannel 𝒩 ↔ Matrix.IsCPTP 𝒩 ∧ ∀ ρ σ : Matrix n n ℂ, ρ.IsDensityMatrix →
      σ.IsDensityMatrix → ρ * σ = σ * ρ → 𝒩 ρ * 𝒩 σ = 𝒩 σ * 𝒩 ρ := by rfl
/-- The identity channel is commutativity-preserving. -/
@[simp] theorem isCoPChannel_id : IsCoPChannel (LinearMap.id : Module.End ℂ (Matrix n n ℂ)) :=
  ⟨Matrix.isCPTP_id, fun _ _ _ _ hcomm ↦ hcomm⟩
/-- Composition of two commutativity-preserving channels is commutativity-preserving. -/
theorem IsCoPChannel.comp {𝒩₁ 𝒩₂ : Module.End ℂ (Matrix n n ℂ)} (h₁ : IsCoPChannel 𝒩₁)
    (h₂ : IsCoPChannel 𝒩₂) : IsCoPChannel (𝒩₁ ∘ₗ 𝒩₂) :=
  ⟨h₁.1.comp h₂.1, fun _ _ hρ hσ hcomm ↦ h₁.2 _ _ (isDensityMatrix_of_isCPTP h₂.1 hρ)
    (isDensityMatrix_of_isCPTP h₂.1 hσ) (h₂.2 _ _ hρ hσ hcomm)⟩

private lemma ker_le_of_isCompletelyPositive_of_posDef {𝒩 : Module.End ℂ (Matrix n n ℂ)}
    (h𝒩 : Matrix.IsCompletelyPositive 𝒩) {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    LinearMap.ker (𝒩 ρ).mulVecLin ≤ LinearMap.ker (𝒩 σ).mulVecLin := by
  classical
  by_cases hn : Nonempty n
  · have hne : (Finset.univ : Finset n).Nonempty := Finset.univ_nonempty
    set a := Finset.univ.inf' hne hρ.isHermitian.eigenvalues
    set b := Finset.univ.sup' hne hσ.isHermitian.eigenvalues
    have ha : 0 < a := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hρ.eigenvalues_pos i
    have hb : 0 < b := lt_of_lt_of_le (hσ.eigenvalues_pos hne.choose)
      (Finset.le_sup' _ (Finset.mem_univ _))
    have hρ_ge : (ρ - a • (1 : Matrix n n ℂ)).PosSemidef := Matrix.le_iff.mp <| by
      rw [← Algebra.algebraMap_eq_smul_one,
        algebraMap_le_iff_le_spectrum hρ.isHermitian.isSelfAdjoint,
        hρ.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩; exact Finset.inf'_le _ (Finset.mem_univ i)
    have hσ_le : (b • (1 : Matrix n n ℂ) - σ).PosSemidef := Matrix.le_iff.mp <| by
      rw [← Algebra.algebraMap_eq_smul_one,
        le_algebraMap_iff_spectrum_le hσ.isHermitian.isSelfAdjoint,
        hσ.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩; exact Finset.le_sup' _ (Finset.mem_univ i)
    have hc : 0 < a / b := div_pos ha hb
    have hmap : (𝒩 ρ - (a / b) • 𝒩 σ).PosSemidef := by
      have h := h𝒩.posSemidef (show (ρ - (a / b) • σ).PosSemidef by
        convert hρ_ge.add (hσ_le.smul hc.le) using 1
        rw [smul_sub, smul_smul, div_mul_cancel₀ _ hb.ne']; abel)
      rwa [map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul] at h
    intro v hv; rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    have hσ_psd := h𝒩.posSemidef hσ.posSemidef
    have hnn := Complex.nonneg_iff.mp (hmap.dotProduct_mulVec_nonneg v)
    have hσ_nn := Complex.nonneg_iff.mp (hσ_psd.dotProduct_mulVec_nonneg v)
    rw [Matrix.sub_mulVec, hv, zero_sub, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul,
      Complex.neg_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hnn
    exact hσ_psd.dotProduct_mulVec_zero_iff.mp
      (Complex.ext (by simp only [Complex.zero_re]; nlinarith [hnn.1, hσ_nn.1])
        (by simp only [Complex.zero_im, ← hσ_nn.2]))
  · intro v _; have : IsEmpty n := not_nonempty_iff.mp hn; exact Subsingleton.elim _ _
/-- Any CPTP channel maps positive definite matrices to outputs with identical kernels. -/
theorem ker_eq_of_isCPTP_of_posDef {𝒩 : Module.End ℂ (Matrix n n ℂ)} (h𝒩 : Matrix.IsCPTP 𝒩)
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    LinearMap.ker (𝒩 ρ).mulVecLin = LinearMap.ker (𝒩 σ).mulVecLin :=
  le_antisymm (ker_le_of_isCompletelyPositive_of_posDef h𝒩.1 hρ hσ)
    (ker_le_of_isCompletelyPositive_of_posDef h𝒩.1 hσ hρ)
end CoPChannelsBasic

section DiagDephasingDef
variable {n : Type*} [DecidableEq n]
/-- Completely decohering (diagonal dephasing) channel `X ↦ diagonal (fun i ↦ X i i)`. -/
def diagDephasingChannel : Module.End ℂ (Matrix n n ℂ) where
  toFun X := Matrix.diagonal (fun i ↦ X i i)
  map_add' _ _ := by ext i j; by_cases hij : i = j <;> simp [hij]
  map_smul' _ _ := by ext i j; by_cases hij : i = j <;> simp [hij]
theorem diagDephasingChannel_def :
    ⇑(diagDephasingChannel (n := n)) = fun X ↦ Matrix.diagonal (fun i ↦ X i i) := by rfl
@[simp, grind =] theorem diagDephasingChannel_apply (X : Matrix n n ℂ) :
    diagDephasingChannel X = Matrix.diagonal (fun i ↦ X i i) := by rfl
end DiagDephasingDef

/-- Conjectured quantum data-processing inequality for regularized relative quantumness under
commutativity-preserving channels on non-commuting density matrices. -/
def CoPQDPIConjecture (n : Type*) [Fintype n] [DecidableEq n] : Prop :=
  ∀ (ρ σ : Matrix n n ℂ) (ε : ℝ) (𝒩 : Module.End ℂ (Matrix n n ℂ)),
    ρ.IsDensityMatrix → σ.IsDensityMatrix → ρ * σ ≠ σ * ρ → ε ∈ Set.Ioo (0 : ℝ) 1 →
    IsCoPChannel 𝒩 →
    LinearMap.ker (𝒩 (regState σ ε)).mulVecLin ≤ LinearMap.ker (𝒩 (regState ρ ε)).mulVecLin →
    0 ≤ relativeQuantumness (𝒩 (regState ρ ε)) (𝒩 (regState σ ε)) ∧
      relativeQuantumness (𝒩 (regState ρ ε)) (𝒩 (regState σ ε)) ≤ regRelativeQuantumness ρ σ ε
theorem coPQDPIConjecture_def (n : Type*) [Fintype n] [DecidableEq n] :
    CoPQDPIConjecture n = (∀ (ρ σ : Matrix n n ℂ) (ε : ℝ) (𝒩 : Module.End ℂ (Matrix n n ℂ)),
      ρ.IsDensityMatrix → σ.IsDensityMatrix → ρ * σ ≠ σ * ρ → ε ∈ Set.Ioo (0 : ℝ) 1 →
      IsCoPChannel 𝒩 →
      LinearMap.ker (𝒩 (regState σ ε)).mulVecLin ≤ LinearMap.ker (𝒩 (regState ρ ε)).mulVecLin →
      0 ≤ relativeQuantumness (𝒩 (regState ρ ε)) (𝒩 (regState σ ε)) ∧
        relativeQuantumness (𝒩 (regState ρ ε)) (𝒩 (regState σ ε)) ≤
          regRelativeQuantumness ρ σ ε) := by rfl
theorem coPQDPIConjecture_iff (n : Type*) [Fintype n] [DecidableEq n] :
    CoPQDPIConjecture n ↔ ∀ (ρ σ : Matrix n n ℂ) (ε : ℝ) (𝒩 : Module.End ℂ (Matrix n n ℂ)),
      ρ.IsDensityMatrix → σ.IsDensityMatrix → ρ * σ ≠ σ * ρ → ε ∈ Set.Ioo (0 : ℝ) 1 →
      IsCoPChannel 𝒩 →
      LinearMap.ker (𝒩 (regState σ ε)).mulVecLin ≤ LinearMap.ker (𝒩 (regState ρ ε)).mulVecLin →
      0 ≤ relativeQuantumness (𝒩 (regState ρ ε)) (𝒩 (regState σ ε)) ∧
        relativeQuantumness (𝒩 (regState ρ ε)) (𝒩 (regState σ ε)) ≤
          regRelativeQuantumness ρ σ ε := by rfl

section CoPChannelFamilies
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unconditional nonnegativity of relative quantumness after applying any CPTP channel `𝒩` to
regularized density matrices. -/
theorem relativeQuantumness_cptp_regState_nonneg {𝒩 : Module.End ℂ (Matrix n n ℂ)}
    (h𝒩 : Matrix.IsCPTP 𝒩) {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ relativeQuantumness (𝒩 (regState ρ ε)) (𝒩 (regState σ ε)) :=
  relativeQuantumness_nonneg_of_ker_eq
    (isDensityMatrix_of_isCPTP h𝒩 (isDensityMatrix_regState hρ (Set.Ioc_subset_Icc_self hε)))
    (isDensityMatrix_of_isCPTP h𝒩 (isDensityMatrix_regState hσ (Set.Ioc_subset_Icc_self hε)))
    (ker_eq_of_isCPTP_of_posDef h𝒩 (posDef_regState hρ hε) (posDef_regState hσ hε))

/-- Unitary conjugation channel `X ↦ U * X * Uᴴ`. -/
def unitaryChannel (U : Matrix.unitaryGroup n ℂ) : Module.End ℂ (Matrix n n ℂ) where
  toFun X := (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp
theorem unitaryChannel_def (U : Matrix.unitaryGroup n ℂ) :
    ⇑(unitaryChannel U) = fun X ↦ (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ := by rfl
@[simp, grind =] theorem unitaryChannel_apply (U : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    unitaryChannel U X = (U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ := by rfl
/-- Every unitary conjugation channel is commutativity-preserving (and CPTP). -/
theorem isCoPChannel_unitaryChannel (U : Matrix.unitaryGroup n ℂ) :
    IsCoPChannel (unitaryChannel U) := by
  set W : Matrix n n ℂ := ↑U
  have hU : Wᴴ * W = 1 := by simpa [W, star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  refine ⟨⟨Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose (fun _ : Unit ↦ W)
      (fun _ ↦ by simp [W]), fun X ↦ by rw [unitaryChannel_apply, trace_mul_cycle]; simp [W, hU]⟩,
    fun ρ σ _ _ hcomm ↦ ?_⟩
  simp only [unitaryChannel_apply]
  calc W * ρ * Wᴴ * (W * σ * Wᴴ) = W * (ρ * (Wᴴ * W) * σ) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (σ * (Wᴴ * W) * ρ) * Wᴴ := by simp only [hU, Matrix.mul_one, hcomm]
    _ = W * σ * Wᴴ * (W * ρ * Wᴴ) := by simp only [Matrix.mul_assoc]
/-- Exact invariance of regularized relative quantumness under unitary channels. -/
theorem relativeQuantumness_unitaryChannel_regState (U : Matrix.unitaryGroup n ℂ)
    (ρ σ : Matrix n n ℂ) (ε : ℝ) :
    relativeQuantumness (unitaryChannel U (regState ρ ε)) (unitaryChannel U (regState σ ε)) =
      regRelativeQuantumness ρ σ ε := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  rw [regRelativeQuantumness_eq_relativeQuantumness, relativeQuantumness_def,
    relativeQuantumness_def, unitaryChannel_apply, unitaryChannel_apply,
    cuQRenyiReal_eq_of_isometry_conj hU]

private lemma single_mul_mul_conjTranspose_single (i j : n) (X : Matrix n n ℂ) :
    Matrix.single i j (1 : ℂ) * X * (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single i i (X j j) := by
  ext a b; simp only [Matrix.mul_apply, conjTranspose_single, star_one, Matrix.single_apply]
  rw [Finset.sum_eq_single j (fun _ _ hk ↦ by simp [Ne.symm hk]) (by simp),
    Finset.sum_eq_single j (fun _ _ hl ↦ by simp [Ne.symm hl]) (by simp)]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]

/-- Finite-dimensional depolarizing channel `X ↦ (1 - p) • X + (p / |n|) • (X.trace • 1)`. -/
def depolarizingChannel (p : ℝ) : Module.End ℂ (Matrix n n ℂ) where
  toFun X := (1 - p) • X + (p / (Fintype.card n : ℝ)) • (X.trace • (1 : Matrix n n ℂ))
  map_add' X Y := by rw [trace_add, add_smul, smul_add, smul_add]; abel
  map_smul' c X := by
    simp only [RingHom.id_apply, smul_add, trace_smul, smul_eq_mul, mul_smul,
      smul_comm (1 - p : ℝ) c, smul_comm (p / (Fintype.card n : ℝ)) c]
theorem depolarizingChannel_def (p : ℝ) :
    ⇑(depolarizingChannel (n := n) p) = fun X ↦
      (1 - p) • X + (p / (Fintype.card n : ℝ)) • (X.trace • (1 : Matrix n n ℂ)) := by rfl
@[simp, grind =] theorem depolarizingChannel_apply (p : ℝ) (X : Matrix n n ℂ) :
    depolarizingChannel p X =
      (1 - p) • X + (p / (Fintype.card n : ℝ)) • (X.trace • (1 : Matrix n n ℂ)) := by rfl
/-- The depolarizing channel is commutativity-preserving (and CPTP) for `p ∈ [0, 1]`. -/
theorem isCoPChannel_depolarizingChannel [Nonempty n] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsCoPChannel (depolarizingChannel (n := n) p) := by
  let Φtr : Module.End ℂ (Matrix n n ℂ) :=
    { toFun := fun X ↦ X.trace • (1 : Matrix n n ℂ)
      map_add' := fun X Y ↦ by rw [trace_add, add_smul]
      map_smul' := fun c X ↦ by simp [trace_smul, mul_smul] }
  have hΦtr_cp : Matrix.IsCompletelyPositive Φtr := by
    refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose
      (fun s : n × n ↦ Matrix.single s.1 s.2 (1 : ℂ)) fun X ↦ ?_
    simp_rw [single_mul_mul_conjTranspose_single, Fintype.sum_prod_type]
    ext a b; simp only [Φtr, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a (fun _ _ hi ↦ by simp [hi]) (by simp)]
    by_cases hab : a = b <;> simp [hab, Matrix.trace, Matrix.diag]
  refine ⟨⟨?_, fun X ↦ ?_⟩, fun ρ σ hρ hσ hcomm ↦ ?_⟩
  · rw [show depolarizingChannel (n := n) p = (1 - p) • (LinearMap.id : Module.End ℂ _) +
        (p / (Fintype.card n : ℝ)) • Φtr by ext X a b; rfl]
    exact (Matrix.isCompletelyPositive_id.smul (sub_nonneg.mpr hp.2)).add
      (hΦtr_cp.smul (div_nonneg hp.1 (Nat.cast_nonneg _)))
  · have hcard : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [depolarizingChannel_apply, trace_add, trace_smul, trace_smul, trace_smul, trace_one,
      Complex.real_smul, Complex.real_smul, smul_eq_mul]; push_cast; field_simp [hcard]; ring
  · rw [show depolarizingChannel p ρ = regState ρ p by
          rw [depolarizingChannel_apply, hρ.trace, one_smul, regState_def],
        show depolarizingChannel p σ = regState σ p by
          rw [depolarizingChannel_apply, hσ.trace, one_smul, regState_def],
        ← sub_eq_zero, regState_commutator, sub_eq_zero.mpr hcomm, smul_zero]
/-- Applying `depolarizingChannel p` to `regState ρ ε` yields
`regState ρ (1 - (1 - p) * (1 - ε))`. -/
theorem depolarizingChannel_regState {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (p ε : ℝ) :
    depolarizingChannel p (regState ρ ε) = regState ρ (1 - (1 - p) * (1 - ε)) := by
  have : Nonempty n := hρ.nonempty
  have hcard : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr : (regState ρ ε).trace = 1 := by
    rw [regState_def, trace_add, trace_smul, trace_smul, hρ.trace, trace_one,
      Complex.real_smul, Complex.real_smul, mul_one]; push_cast; field_simp [hcard]; ring
  rw [depolarizingChannel_apply, htr, one_smul, regState_def, regState_def, smul_add, smul_smul,
    smul_smul, add_assoc, ← add_smul]
  refine congrArg₂ (· + ·) (congrArg (· • ρ) (by ring)) (congrArg (· • (1 : Matrix n n ℂ)) ?_)
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]; ring

/-- The diagonal dephasing channel is commutativity-preserving (and CPTP). -/
theorem isCoPChannel_diagDephasingChannel : IsCoPChannel (diagDephasingChannel (n := n)) := by
  refine ⟨⟨Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose
      (fun k : n ↦ Matrix.single k k (1 : ℂ)) fun X ↦ ?_, fun X ↦ by
        simp [diagDephasingChannel_apply, Matrix.trace, Matrix.diag]⟩,
    fun _ _ _ _ _ ↦ by
      simp only [diagDephasingChannel_apply, diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _⟩
  simp_rw [single_mul_mul_conjTranspose_single]; ext a b
  simp only [diagDephasingChannel_apply, diagonal_apply, Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun _ _ hk ↦ by simp [hk]) (by simp)]
  by_cases hab : a = b <;> simp [hab]
/-- Whenever a CPTP channel `𝒩` maps `regState ρ ε` and `regState σ ε` to commuting outputs, the
output relative quantumness vanishes. -/
theorem relativeQuantumness_eq_zero_of_commute_outputs {𝒩 : Module.End ℂ (Matrix n n ℂ)}
    (h𝒩 : Matrix.IsCPTP 𝒩) {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hcomm : 𝒩 (regState ρ ε) * 𝒩 (regState σ ε) = 𝒩 (regState σ ε) * 𝒩 (regState ρ ε)) :
    relativeQuantumness (𝒩 (regState ρ ε)) (𝒩 (regState σ ε)) = 0 :=
  (relativeQuantumness_eq_zero_iff_of_ker_eq
    (isDensityMatrix_of_isCPTP h𝒩 (isDensityMatrix_regState hρ (Set.Ioc_subset_Icc_self hε)))
    (isDensityMatrix_of_isCPTP h𝒩 (isDensityMatrix_regState hσ (Set.Ioc_subset_Icc_self hε)))
    (ker_eq_of_isCPTP_of_posDef h𝒩 (posDef_regState hρ hε) (posDef_regState hσ hε))).mpr hcomm
/-- Output relative quantumness vanishes identically under the diagonal dephasing channel. -/
theorem relativeQuantumness_diagDephasingChannel_regState {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    relativeQuantumness (diagDephasingChannel (regState ρ ε))
      (diagDephasingChannel (regState σ ε)) = 0 :=
  relativeQuantumness_eq_zero_of_commute_outputs isCoPChannel_diagDephasingChannel.1 hρ hσ hε (by
    simp only [diagDephasingChannel_apply, diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _)
/-- Exact QDPI monotonicity for the diagonal dephasing channel. -/
theorem relativeQuantumness_diagDephasingChannel_regState_le {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    relativeQuantumness (diagDephasingChannel (regState ρ ε))
      (diagDephasingChannel (regState σ ε)) ≤ regRelativeQuantumness ρ σ ε :=
  relativeQuantumness_diagDephasingChannel_regState hρ hσ hε ▸
    regRelativeQuantumness_nonneg hρ hσ hε
end CoPChannelFamilies

end Papers.arxiv_2606_31205
