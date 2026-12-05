module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10765.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Lp.Matrix
import Papers.arxiv_2607_10765.HolderMoments
import Papers.arxiv_2607_10765.OperatorNorms
import Papers.arxiv_2607_10765.PauliAlgebra
import Papers.arxiv_2607_10765.TrotterBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Trotter Comparison Bounds for Moments and Connected Correlators

This module formalizes the Trotter comparison estimates (`lem:moment_compare` and
`lem:trotter_compare`) for Chaithanya Rayudu and Jun Takahashi, *"Spectral gap of Lee-Yang
Hamiltonians"* (`arXiv:2607.10765v1`), comparing the exact and Trotterized one- and two-insertion
moments and connected two-point correlation functions at lattice times $t = k \epsilon$.

## Main declarations

* `Papers.arxiv_2607_10765.norm_exactMomentOne_sub_trotterMomentOne_le`:
  comparison bound `‖G_1 - G_{1,ε}‖ ≤ 16 (β Γ^2 + W) ε`.
* `Papers.arxiv_2607_10765.norm_exactMomentTwo_sub_trotterMomentTwo_le`:
  comparison bound `‖G_2(k ε) - G_{2,ε}(k)‖ ≤ 16 (β Γ^2 + W) ε`.
* `Papers.arxiv_2607_10765.trotter_compare_le`:
  Trotter comparison bound `‖f_S(k ε) - f_{S,ε}(k)‖ ≤ C_T ε` for `1 ≤ k ≤ M - 1`.

## Source correspondence

* `lem:moment_compare` (`main.tex:620-702`): `norm_exactMomentOne_sub_trotterMomentOne_le`,
  `norm_exactMomentTwo_sub_trotterMomentTwo_le`.
* `lem:trotter_compare` (`main.tex:257-263, 704-715`): `trotter_compare_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_10765

section TrotterComparison

private theorem eigenvalues_ge_of_sub_smul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) {b : ℝ} (hPb : (P - (b : ℂ) • 1).PosSemidef)
    (j : ι) : b ≤ hP.eigenvalues j := by
  let v : ι → ℂ := ⇑(hP.eigenvectorBasis j)
  have hortho : (star v ⬝ᵥ v) = 1 := by
    have hinner : ⟪hP.eigenvectorBasis j, hP.eigenvectorBasis j⟫_ℂ = 1 := by
      have hite := orthonormal_iff_ite.mp hP.eigenvectorBasis.orthonormal j j
      simp only [↓reduceIte] at hite
      exact hite
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact hinner
  have hnonneg : 0 ≤ RCLike.re (star v ⬝ᵥ ((P - (b : ℂ) • 1) *ᵥ v)) :=
    hPb.re_dotProduct_nonneg v
  have heig : hP.eigenvalues j = RCLike.re (star v ⬝ᵥ (P *ᵥ v)) := hP.eigenvalues_eq j
  have hcalc : star v ⬝ᵥ ((P - (b : ℂ) • 1) *ᵥ v) =
      star v ⬝ᵥ (P *ᵥ v) - (b : ℂ) * (star v ⬝ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  rw [hcalc, hortho, mul_one, map_sub] at hnonneg
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hnonneg
  rw [RCLike.re_to_complex] at heig
  linarith

private theorem re_trace_pow_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (N : ℕ) :
    (P ^ N).trace.re = ∑ j : ι, hP.eigenvalues j ^ N := by
  rw [hP.trace_pow_eq_sum_eigenvalues_pow N, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  norm_cast

private theorem re_trace_pow_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) {b : ℝ} (hb : 0 < b)
    (hPb : (P - (b : ℂ) • 1).PosSemidef) {M : ℕ} (hM : 1 ≤ M) :
    (P ^ (M - 1)).trace.re ≤ b⁻¹ * (P ^ M).trace.re := by
  have heig : ∀ j : ι, b ≤ hP.eigenvalues j := eigenvalues_ge_of_sub_smul_posSemidef hP hPb
  have hmul : b * (P ^ (M - 1)).trace.re ≤ (P ^ M).trace.re := by
    rw [re_trace_pow_eq_sum_eigenvalues hP (M - 1), re_trace_pow_eq_sum_eigenvalues hP M,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpow_nonneg : 0 ≤ hP.eigenvalues j ^ (M - 1) := pow_nonneg (hb.le.trans (heig j)) _
    calc
      b * hP.eigenvalues j ^ (M - 1) ≤ hP.eigenvalues j * hP.eigenvalues j ^ (M - 1) :=
        mul_le_mul_of_nonneg_right (heig j) hpow_nonneg
      _ = hP.eigenvalues j ^ M := by rw [← pow_succ', Nat.sub_add_cancel hM]
  exact (le_inv_mul_iff₀ hb).mpr hmul

private theorem pow_sub_pow_eq_sum_range {R : Type*} [Ring R] (A B : R) :
    ∀ m : ℕ, A ^ m - B ^ m = ∑ j ∈ Finset.range m, B ^ j * (A - B) * A ^ (m - 1 - j)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ']
    have hfirst : B ^ 0 * (A - B) * A ^ (m + 1 - 1 - 0) = (A - B) * A ^ m := by simp
    have htail : (∑ j ∈ Finset.range m, B ^ (j + 1) * (A - B) * A ^ (m + 1 - 1 - (j + 1))) =
        B * ∑ j ∈ Finset.range m, B ^ j * (A - B) * A ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ' B j, show m + 1 - 1 - (j + 1) = m - 1 - j by omega]
      simp only [mul_assoc]
    rw [hfirst, htail, ← pow_sub_pow_eq_sum_range A B m, pow_succ' A m, pow_succ' B m]
    noncomm_ring

private theorem abs_sub_one_le_exp_sub_one {x u : ℝ} (hlo : Real.exp (-u) ≤ x)
    (hhi : x ≤ Real.exp u) : |x - 1| ≤ Real.exp u - 1 := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : 0 ≤ Real.exp u * (Real.exp u + Real.exp (-u) - 2) := by
    rw [show Real.exp u * (Real.exp u + Real.exp (-u) - 2) = (Real.exp u - 1) ^ 2 by
      rw [mul_sub, mul_add, hprod]; ring]
    exact sq_nonneg _
  have hsum : 2 ≤ Real.exp u + Real.exp (-u) := by
    linarith [(mul_nonneg_iff_of_pos_left hexp_pos).mp hsq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h hexp.le
  rw [Real.exp_neg, inv_mul_cancel₀ hexp.ne'] at hmul
  linarith

private theorem exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
  rw [Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne'] at hmul
  have hexp_le : Real.exp u ≤ 2 := (Real.exp_le_exp.mpr hu1).trans exp_half_le_two
  nlinarith

private theorem isHermitian_neg_smul_fieldHamiltonian {n : ℕ} (sys : TwoQubitSystem n)
    (h ε : ℝ) : (-(ε : ℂ) • fieldHamiltonian sys h).IsHermitian := by
  simpa [Complex.real_smul] using
    (isHermitian_fieldHamiltonian sys h).smul (IsSelfAdjoint.all (-ε : ℝ))

private theorem posSemidef_exp_neg_smul_fieldHamiltonian {n : ℕ} (sys : TwoQubitSystem n)
    (h ε : ℝ) : (NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h)).PosSemidef :=
  (isHermitian_neg_smul_fieldHamiltonian sys h ε).posDef_exp.posSemidef

private theorem step_numerical_bounds {n : ℕ} {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {h β : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β) {M : ℕ} (hM : 2 ≤ M)
    (hΓ : (β / M) * gammaBound sys h ≤ 1 / 2)
    (hCT : constCT sys h β * (β / M) ≤ 1) :
    let ε := β / M
    let Γ := gammaBound sys h
    let η := 2 * ε ^ 2 * Γ ^ 2
    let δ := η / Real.exp (-ε * Γ)
    0 ≤ ε ∧ 0 ≤ η ∧ 0 ≤ δ ∧
      Real.exp (ε * Γ) ≤ 2 ∧ (M : ℝ) * δ ≤ 1 / 2 ∧ Real.exp ((M : ℝ) * δ) ≤ 2 ∧
      (M : ℝ) * η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) ≤ 8 * β * Γ ^ 2 * ε ∧
      Real.exp ((M : ℝ) * δ) - 1 ≤ 8 * β * Γ ^ 2 * ε ∧ 5 * ε * sys.bondWeight ≤ 1 := by
  intro ε Γ η δ
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hε : 0 ≤ ε := div_nonneg hβ hM_pos.le
  have hΓ_nonneg : 0 ≤ Γ := gammaBound_nonneg hsys hh
  have hW_nonneg : 0 ≤ sys.bondWeight := hsys.bondWeight_nonneg
  have hη : 0 ≤ η := by positivity
  have hδ : 0 ≤ δ := div_nonneg hη (Real.exp_pos _).le
  have hexp_εΓ : Real.exp (ε * Γ) ≤ 2 := (Real.exp_le_exp.mpr hΓ).trans exp_half_le_two
  have hMη : (M : ℝ) * η = 2 * β * Γ ^ 2 * ε := by
    calc (M : ℝ) * (2 * ε ^ 2 * Γ ^ 2) = 2 * ((M : ℝ) * ε) * Γ ^ 2 * ε := by ring
      _ = 2 * β * Γ ^ 2 * ε := by rw [mul_div_cancel₀ β hM_pos.ne']
  have hδ_eq : δ = Real.exp (ε * Γ) * η := by
    rw [show δ = η / Real.exp (-(ε * Γ)) by dsimp [δ]; congr 2; ring, Real.exp_neg,
      div_inv_eq_mul, mul_comm]
  have hnonneg2 : 0 ≤ 2 * β * Γ ^ 2 * ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hβ) (sq_nonneg _)) hε
  have hMδ_le_mul : (M : ℝ) * δ ≤ 4 * β * Γ ^ 2 * ε := by
    rw [hδ_eq, ← mul_assoc, mul_comm (M : ℝ) (Real.exp (ε * Γ)), mul_assoc, hMη]
    exact (mul_le_mul_of_nonneg_right hexp_εΓ hnonneg2).trans_eq (by ring)
  have hCT_expanded : 48 * (β * Γ ^ 2 + sys.bondWeight) * ε ≤ 1 := by rwa [constCT_def] at hCT
  have h48β : 48 * β * Γ ^ 2 * ε ≤ 1 := by nlinarith [mul_nonneg hW_nonneg hε]
  have hMδ_half : (M : ℝ) * δ ≤ 1 / 2 := by linarith
  have hexp_Mδ : Real.exp ((M : ℝ) * δ) ≤ 2 :=
    (Real.exp_le_exp.mpr hMδ_half).trans exp_half_le_two
  have hexp_sub : Real.exp ((M : ℝ) * δ) - 1 ≤ 8 * β * Γ ^ 2 * ε :=
    (exp_sub_one_le_two_mul (mul_nonneg hM_pos.le hδ) hMδ_half).trans (by linarith)
  have hprod_le : (M : ℝ) * η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) ≤
      8 * β * Γ ^ 2 * ε := by
    have h1 : Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) ≤ 4 :=
      (mul_le_mul hexp_εΓ hexp_Mδ (Real.exp_pos _).le (by positivity)).trans_eq (by norm_num)
    rw [hMη, show 2 * β * Γ ^ 2 * ε * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) =
      (2 * β * Γ ^ 2 * ε) * (Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ)) by ring]
    exact (mul_le_mul_of_nonneg_left h1 hnonneg2).trans_eq (by ring)
  have h5W : 5 * ε * sys.bondWeight ≤ 1 := by
    nlinarith [mul_nonneg hW_nonneg hε, mul_nonneg (mul_nonneg hβ (sq_nonneg Γ)) hε]
  exact ⟨hε, hη, hδ, hexp_εΓ, hMδ_half, hexp_Mδ, hprod_le, hexp_sub, h5W⟩

private theorem step_schatten_prod_le {n : ℕ} {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {h β : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β) {M : ℕ} (hM : 2 ≤ M)
    (hΓ : (β / M) * gammaBound sys h ≤ 1 / 2) {p : ℕ} (hp : p ≤ M - 1) :
    let ε := β / M
    let T_op := NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h)
    let S_op := trotterStep sys ε h
    let Γ := gammaBound sys h
    let η := 2 * ε ^ 2 * Γ ^ 2
    let δ := η / Real.exp (-ε * Γ)
    ‖S_op - T_op‖ *
      (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ p *
      (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - p) ≤
      η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re := by
  intro ε T_op S_op Γ η δ
  have hε : 0 ≤ ε := div_nonneg hβ (by positivity)
  have hM1 : 1 ≤ M - 1 := by omega
  have hM1_ne : M - 1 ≠ 0 := by omega
  have hT_herm : T_op.IsHermitian := isHermitian_exp_neg_beta_fieldHamiltonian sys h ε
  have hS_herm : S_op.IsHermitian := isHermitian_trotterStep sys ε h
  have hT_psd : T_op.PosSemidef := posSemidef_exp_neg_smul_fieldHamiltonian sys h ε
  have hS_psd : S_op.PosSemidef := (posDef_trotterStep sys ε h).posSemidef
  have hb_pos : 0 < Real.exp (-ε * Γ) := Real.exp_pos _
  have hT_lb : (T_op - (Real.exp (-ε * Γ) : ℂ) • 1).PosSemidef :=
    exp_fieldHamiltonian_sub_posSemidef hsys hh hε
  have hS_lb : (S_op - (Real.exp (-ε * Γ) : ℂ) • 1).PosSemidef :=
    trotterStep_sub_exp_posSemidef hsys hh hε
  have hST : ‖S_op - T_op‖ ≤ η := by
    simpa [S_op, T_op, η, Γ] using norm_trotterStep_sub_exp_le hsys hh hε hΓ
  have hTS : ‖T_op - S_op‖ ≤ η := by simpa [norm_sub_rev] using hST
  have hratio := trace_pow_ratio_bounds hT_herm hS_herm hb_pos hT_lb hS_lb hTS hM1
  have hS_pos_re : 0 < (S_op ^ (M - 1)).trace.re := re_trace_trotterStep_pow_pos sys ε h (M - 1)
  have htr_T_le : (T_op ^ (M - 1)).trace.re ≤
      Real.exp (((M - 1 : ℕ) : ℝ) * δ) * (S_op ^ (M - 1)).trace.re := by
    have hdiv : (T_op ^ (M - 1)).trace.re / (S_op ^ (M - 1)).trace.re ≤
        Real.exp (((M - 1 : ℕ) : ℝ) * δ) := hratio.2.2.1.trans hratio.2.2.2
    exact (div_le_iff₀ hS_pos_re).mp hdiv
  have hpow_sch : (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ (M - 1) ≤
      (Real.exp δ * Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1) := by
    rw [schattenNorm_natCast_pow_eq_re_trace hT_psd hM1, mul_pow,
      schattenNorm_natCast_pow_eq_re_trace hS_psd hM1, ← Real.exp_nat_mul]
    exact htr_T_le
  have hsch_S_nonneg : 0 ≤ Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op :=
    Matrix.schattenNorm_nonneg _ _
  have hsch_T_le : Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op ≤
      Real.exp δ * Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op :=
    le_of_pow_le_pow_left₀ hM1_ne (mul_nonneg (Real.exp_pos _).le hsch_S_nonneg) hpow_sch
  have hsch_T_nonneg : 0 ≤ Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op :=
    Matrix.schattenNorm_nonneg _ _
  have hδ_nonneg : 0 ≤ δ := div_nonneg (by positivity) hb_pos.le
  have hstep_pow : (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ p *
      (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - p) ≤
      Real.exp ((M : ℝ) * δ) * (S_op ^ (M - 1)).trace.re := by
    have hp_le : (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ p ≤
        (Real.exp δ * Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ p :=
      pow_le_pow_left₀ hsch_T_nonneg hsch_T_le p
    have hexp_mono : Real.exp ((p : ℝ) * δ) ≤ Real.exp ((M : ℝ) * δ) := by
      refine Real.exp_le_exp.mpr ?_
      have hpM : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : p ≤ M)
      exact mul_le_mul_of_nonneg_right hpM hδ_nonneg
    calc
      (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ p *
          (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - p)
          ≤ (Real.exp δ * Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ p *
              (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - p) :=
            mul_le_mul_of_nonneg_right hp_le (pow_nonneg hsch_S_nonneg _)
      _ = (Real.exp δ) ^ p *
            ((Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ p *
              (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - p)) := by
            rw [mul_pow]; ring
      _ = Real.exp ((p : ℝ) * δ) *
            (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1) := by
            rw [← Real.exp_nat_mul, ← pow_add, Nat.add_sub_cancel' hp]
      _ = Real.exp ((p : ℝ) * δ) * (S_op ^ (M - 1)).trace.re := by
            rw [schattenNorm_natCast_pow_eq_re_trace hS_psd hM1]
      _ ≤ Real.exp ((M : ℝ) * δ) * (S_op ^ (M - 1)).trace.re :=
            mul_le_mul_of_nonneg_right hexp_mono hS_pos_re.le
  have hS_sub : (S_op ^ (M - 1)).trace.re ≤ Real.exp (ε * Γ) * (S_op ^ M).trace.re := by
    have hinv := re_trace_pow_sub_one_le hS_herm hb_pos hS_lb (by omega : 1 ≤ M)
    rwa [show (Real.exp (-ε * Γ))⁻¹ = Real.exp (ε * Γ) by
      rw [show -ε * Γ = -(ε * Γ) by ring, Real.exp_neg, inv_inv]] at hinv
  have hS_M_nonneg : 0 ≤ (S_op ^ M).trace.re := (re_trace_trotterStep_pow_pos sys ε h M).le
  calc
    ‖S_op - T_op‖ *
        (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ p *
        (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - p)
        = ‖S_op - T_op‖ *
            ((Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ p *
              (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - p)) := by ring
    _ ≤ η * (Real.exp ((M : ℝ) * δ) * (S_op ^ (M - 1)).trace.re) :=
          mul_le_mul hST hstep_pow (by positivity) (by positivity)
    _ ≤ η * (Real.exp ((M : ℝ) * δ) * (Real.exp (ε * Γ) * (S_op ^ M).trace.re)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hS_sub (Real.exp_pos _).le) (by positivity)
    _ = η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re := by ring

private theorem norm_trace_pow_ratio_sub_one_le {n : ℕ} {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) {h β : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β) {M : ℕ} (hM : 2 ≤ M)
    (hΓ : (β / M) * gammaBound sys h ≤ 1 / 2) :
    let ε := β / M
    let T_op := NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h)
    let S_op := trotterStep sys ε h
    let Γ := gammaBound sys h
    let η := 2 * ε ^ 2 * Γ ^ 2
    let δ := η / Real.exp (-ε * Γ)
    ‖(T_op ^ M).trace / (S_op ^ M).trace - 1‖ ≤ Real.exp ((M : ℝ) * δ) - 1 := by
  intro ε T_op S_op Γ η δ
  have hε : 0 ≤ ε := div_nonneg hβ (by positivity)
  have hT_herm : T_op.IsHermitian := isHermitian_exp_neg_beta_fieldHamiltonian sys h ε
  have hS_herm : S_op.IsHermitian := isHermitian_trotterStep sys ε h
  have hb_pos : 0 < Real.exp (-ε * Γ) := Real.exp_pos _
  have hT_lb : (T_op - (Real.exp (-ε * Γ) : ℂ) • 1).PosSemidef :=
    exp_fieldHamiltonian_sub_posSemidef hsys hh hε
  have hS_lb : (S_op - (Real.exp (-ε * Γ) : ℂ) • 1).PosSemidef :=
    trotterStep_sub_exp_posSemidef hsys hh hε
  have hTS : ‖T_op - S_op‖ ≤ η := by
    simpa [norm_sub_rev, S_op, T_op, η, Γ] using norm_trotterStep_sub_exp_le hsys hh hε hΓ
  have hratio := trace_pow_ratio_bounds hT_herm hS_herm hb_pos hT_lb hS_lb hTS (by omega : 1 ≤ M)
  have hlo : Real.exp (-(M : ℝ) * δ) ≤ (T_op ^ M).trace.re / (S_op ^ M).trace.re :=
    hratio.1.trans hratio.2.1
  have hhi : (T_op ^ M).trace.re / (S_op ^ M).trace.re ≤ Real.exp ((M : ℝ) * δ) :=
    hratio.2.2.1.trans hratio.2.2.2
  have him_T : (T_op ^ M).trace.im = 0 := im_trace_pow_eq_zero hT_herm M
  have him_S : (S_op ^ M).trace.im = 0 := im_trace_pow_eq_zero hS_herm M
  have hT_eq : (T_op ^ M).trace = ((T_op ^ M).trace.re : ℂ) := Complex.ext rfl him_T
  have hS_eq : (S_op ^ M).trace = ((S_op ^ M).trace.re : ℂ) := Complex.ext rfl him_S
  rw [hT_eq, hS_eq, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_sub_one_le_exp_sub_one (by simpa [neg_mul] using hlo) hhi

private theorem norm_moment_sub_of_trace_num_le {G_exact G_trotter num_T num_S tr_T tr_S : ℂ}
    {C_num C_den : ℝ} (hG : ‖G_exact‖ ≤ 1) (hG_eq : G_exact = num_T / tr_T)
    (hGt_eq : G_trotter = num_S / tr_S) (htr_T : tr_T ≠ 0) (htr_S_pos : 0 < tr_S.re)
    (htr_S_im : tr_S.im = 0) (hnum : ‖num_S - num_T‖ ≤ C_num * tr_S.re)
    (hden : ‖tr_T / tr_S - 1‖ ≤ C_den) :
    ‖G_exact - G_trotter‖ ≤ C_num + C_den := by
  have htr_S_eq : tr_S = (tr_S.re : ℂ) := Complex.ext rfl htr_S_im
  have hnorm_tr_S : ‖tr_S‖ = tr_S.re := by
    conv_lhs => rw [htr_S_eq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htr_S_pos]
  have hid : G_trotter - G_exact = (num_S - num_T) / tr_S + G_exact * (tr_T / tr_S - 1) := by
    rw [hGt_eq, sub_div]
    have hmul : G_exact * (tr_T / tr_S) = num_T / tr_S := by
      rw [hG_eq]
      field_simp [htr_T]
    calc
      num_S / tr_S - G_exact
          = (num_S / tr_S - G_exact * (tr_T / tr_S)) + G_exact * (tr_T / tr_S - 1) := by ring
      _ = (num_S / tr_S - num_T / tr_S) + G_exact * (tr_T / tr_S - 1) := by rw [hmul]
  have h1 : ‖(num_S - num_T) / tr_S‖ ≤ C_num := by
    rw [norm_div, hnorm_tr_S]
    exact (div_le_iff₀ htr_S_pos).mpr hnum
  have h2 : ‖G_exact * (tr_T / tr_S - 1)‖ ≤ C_den := by
    rw [norm_mul]
    calc
      ‖G_exact‖ * ‖tr_T / tr_S - 1‖ ≤ 1 * C_den :=
        mul_le_mul hG hden (norm_nonneg _) zero_le_one
      _ = C_den := one_mul C_den
  rw [norm_sub_rev, hid]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- One-insertion moment comparison bound (`lem:moment_compare`):
`‖exactMomentOne sys h β S - trotterMomentOne sys S (β / M) h M‖ ≤ 16 * (β * Γ^2 + W) * (β / M)`.
-/
theorem norm_exactMomentOne_sub_trotterMomentOne_le {n : ℕ} {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) (S : Finset (Fin n)) {h β : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β)
    {M : ℕ} (hM : 2 ≤ M) (hΓ : (β / M) * gammaBound sys h ≤ 1 / 2)
    (hCT : constCT sys h β * (β / M) ≤ 1) :
    ‖exactMomentOne sys h β S - trotterMomentOne sys S (β / M) h M‖ ≤
      16 * (β * (gammaBound sys h) ^ 2 + sys.bondWeight) * (β / M) := by
  let ε := β / M
  let T_op := NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h)
  let S_op := trotterStep sys ε h
  let Z := pauliZProd S
  let Ztilde := conjPauliZProd sys S ε
  let Γ := gammaBound sys h
  let η := 2 * ε ^ 2 * Γ ^ 2
  let δ := η / Real.exp (-ε * Γ)
  obtain ⟨hε, hη, _, _, _, _, hprod_le, hexp_sub, _⟩ :=
    step_numerical_bounds hsys hh hβ hM hΓ hCT
  have hM1 : 1 ≤ M := by omega
  have hM_ne : M ≠ 0 := by omega
  have hS_psd : S_op.PosSemidef := (posDef_trotterStep sys ε h).posSemidef
  have hS_herm : S_op.IsHermitian := isHermitian_trotterStep sys ε h
  have hT_psd : T_op.PosSemidef := posSemidef_exp_neg_smul_fieldHamiltonian sys h ε
  have hS_pos_re : 0 < (S_op ^ M).trace.re := re_trace_trotterStep_pow_pos sys ε h M
  have hT_ne : (T_op ^ M).trace ≠ 0 := by
    have hT_pos : 0 < (T_op ^ M).trace.re :=
      re_trace_pow_pos (isHermitian_exp_neg_beta_fieldHamiltonian sys h ε) (Real.exp_pos _)
        (exp_fieldHamiltonian_sub_posSemidef hsys hh hε) M
    intro hz
    exact hT_pos.ne' (by simp [hz])
  have hterm1 : ‖((Ztilde - Z) * S_op ^ M).trace‖ ≤
      (5 * ε * sys.bondWeight) * (S_op ^ M).trace.re := by
    let A : Fin 2 → QubitMat n := ![Ztilde - Z, 1]
    let m : Fin 1 → ℕ := ![M]
    have hholder := norm_trace_interleaved_pow_same_le A S_op hS_psd m hM1 (by simp [m])
    have hLHS : (A 0 * ((List.finRange 1).map fun j ↦ S_op ^ m j * A j.succ).prod) =
        (Ztilde - Z) * S_op ^ M := by
      simp [A, m, List.finRange_succ]
    have h5εW_nonneg : 0 ≤ 5 * ε * sys.bondWeight :=
      mul_nonneg (mul_nonneg (by positivity) hε) hsys.bondWeight_nonneg
    have hA : ∏ i : Fin 2, ‖A i‖ ≤ 5 * ε * sys.bondWeight := by
      calc
        ∏ i : Fin 2, ‖A i‖ = ‖Ztilde - Z‖ * ‖(1 : QubitMat n)‖ := by simp [A]
        _ ≤ (5 * ε * sys.bondWeight) * 1 :=
          mul_le_mul (norm_conjPauliZProd_sub_le hsys S hh hε hΓ) Matrix.l2_opNorm_one_le
            (norm_nonneg _) h5εW_nonneg
        _ = 5 * ε * sys.bondWeight := mul_one _
    rw [hLHS] at hholder
    exact hholder.trans (mul_le_mul_of_nonneg_right hA hS_pos_re.le)
  have hterm2 : ‖(Z * (S_op ^ M - T_op ^ M)).trace‖ ≤
      ((M : ℝ) * η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ)) * (S_op ^ M).trace.re := by
    have htel : Z * (S_op ^ M - T_op ^ M) =
        ∑ j ∈ Finset.range M, Z * (T_op ^ j * (S_op - T_op) * S_op ^ (M - 1 - j)) := by
      rw [pow_sub_pow_eq_sum_range S_op T_op M, Finset.mul_sum]
    rw [htel, Matrix.trace_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range M, ‖(Z * (T_op ^ j * (S_op - T_op) * S_op ^ (M - 1 - j))).trace‖
          ≤ ∑ _j ∈ Finset.range M,
              (η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < M := Finset.mem_range.mp hj
            have hj_le : j ≤ M - 1 := by omega
            let A : Fin 3 → QubitMat n := ![Z, S_op - T_op, 1]
            let B : Fin 2 → QubitMat n := ![T_op, S_op]
            let m : Fin 2 → ℕ := ![j, M - 1 - j]
            have hB : ∀ i, (B i).PosSemidef := fun i ↦ by fin_cases i <;> assumption
            have hsum_m : ∑ i, m i = M - 1 := by
              simp [m, Fin.sum_univ_two]
              omega
            have hm : 0 < ∑ i, m i := by omega
            have hholder := norm_trace_interleaved_pow_le A B hB m hm
            dsimp only at hholder
            have hLHS : (A 0 * ((List.finRange 2).map fun i ↦ B i ^ m i * A i.succ).prod) =
                Z * (T_op ^ j * (S_op - T_op) * S_op ^ (M - 1 - j)) := by
              simp [A, B, m, List.finRange_succ, Matrix.mul_assoc]
            have hA : ∏ i : Fin 3, ‖A i‖ ≤ ‖S_op - T_op‖ := le_of_eq (by
              rw [show ∏ i : Fin 3, ‖A i‖ = ‖Z‖ * ‖S_op - T_op‖ by
                  simp [A, Fin.prod_univ_three],
                show ‖Z‖ = 1 from norm_pauliZProd S, one_mul])
            have hB_prod : ∏ i : Fin 2, (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) (B i)) ^ m i =
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ j *
                  (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - j) := by
              simp [B, m]
            rw [hLHS, hsum_m, hB_prod] at hholder
            have hbound : ‖S_op - T_op‖ *
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ j *
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - j) ≤
                η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re :=
              step_schatten_prod_le hsys hh hβ hM hΓ hj_le
            have hB_nonneg : 0 ≤ (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ j *
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - j) :=
              mul_nonneg (pow_nonneg (Matrix.schattenNorm_nonneg _ _) _)
                (pow_nonneg (Matrix.schattenNorm_nonneg _ _) _)
            exact hholder.trans ((mul_le_mul_of_nonneg_right hA hB_nonneg).trans
              (by simpa [mul_assoc] using hbound))
      _ = ((M : ℝ) * η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ)) * (S_op ^ M).trace.re := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hnum : ‖(Ztilde * S_op ^ M).trace - (Z * T_op ^ M).trace‖ ≤
      (5 * ε * sys.bondWeight + 8 * β * Γ ^ 2 * ε) * (S_op ^ M).trace.re := by
    have hid : (Ztilde * S_op ^ M).trace - (Z * T_op ^ M).trace =
        ((Ztilde - Z) * S_op ^ M).trace + (Z * (S_op ^ M - T_op ^ M)).trace := by
      rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
      ring
    rw [hid]
    have h2' : ‖(Z * (S_op ^ M - T_op ^ M)).trace‖ ≤ (8 * β * Γ ^ 2 * ε) * (S_op ^ M).trace.re :=
      hterm2.trans (mul_le_mul_of_nonneg_right hprod_le hS_pos_re.le)
    exact (norm_add_le _ _).trans ((add_le_add hterm1 h2').trans_eq (by ring))
  have hden : ‖(T_op ^ M).trace / (S_op ^ M).trace - 1‖ ≤ 8 * β * Γ ^ 2 * ε :=
    (norm_trace_pow_ratio_sub_one_le hsys hh hβ hM hΓ).trans hexp_sub
  have hmain := norm_moment_sub_of_trace_num_le
    (norm_exactMomentOne_le sys hβ S)
    (exactMomentOne_eq_trace_pow sys h β S hM_ne)
    (trotterMomentOne_def sys S ε h M)
    hT_ne hS_pos_re (im_trace_pow_eq_zero hS_herm M) hnum hden
  have hW_nonneg : 0 ≤ sys.bondWeight := hsys.bondWeight_nonneg
  exact hmain.trans (by nlinarith [mul_nonneg hW_nonneg hε])

/-- Two-insertion moment comparison bound (`lem:moment_compare`):
`‖exactMomentTwo sys h β S (k * (β / M)) - trotterMomentTwo sys S (β / M) h M k‖ ≤`
`16 * (β * Γ^2 + W) * (β / M)`. -/
theorem norm_exactMomentTwo_sub_trotterMomentTwo_le {n : ℕ} {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) (S : Finset (Fin n)) {h β : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β)
    {M k : ℕ} (hM : 2 ≤ M) (hk : k ≤ M) (hΓ : (β / M) * gammaBound sys h ≤ 1 / 2)
    (hCT : constCT sys h β * (β / M) ≤ 1) :
    ‖exactMomentTwo sys h β S (k * (β / M)) - trotterMomentTwo sys S (β / M) h M k‖ ≤
      16 * (β * (gammaBound sys h) ^ 2 + sys.bondWeight) * (β / M) := by
  let ε := β / M
  let T_op := NormedSpace.exp (-(ε : ℂ) • fieldHamiltonian sys h)
  let S_op := trotterStep sys ε h
  let Z := pauliZProd S
  let Ztilde := conjPauliZProd sys S ε
  let Γ := gammaBound sys h
  let η := 2 * ε ^ 2 * Γ ^ 2
  let δ := η / Real.exp (-ε * Γ)
  obtain ⟨hε, hη, _, _, _, _, hprod_le, hexp_sub, h5W⟩ :=
    step_numerical_bounds hsys hh hβ hM hΓ hCT
  have hM1 : 1 ≤ M := by omega
  have hM_ne : M ≠ 0 := by omega
  have hS_psd : S_op.PosSemidef := (posDef_trotterStep sys ε h).posSemidef
  have hS_herm : S_op.IsHermitian := isHermitian_trotterStep sys ε h
  have hT_psd : T_op.PosSemidef := posSemidef_exp_neg_smul_fieldHamiltonian sys h ε
  have hS_pos_re : 0 < (S_op ^ M).trace.re := re_trace_trotterStep_pow_pos sys ε h M
  have hT_ne : (T_op ^ M).trace ≠ 0 := by
    have hT_pos : 0 < (T_op ^ M).trace.re :=
      re_trace_pow_pos (isHermitian_exp_neg_beta_fieldHamiltonian sys h ε) (Real.exp_pos _)
        (exp_fieldHamiltonian_sub_posSemidef hsys hh hε) M
    intro hz
    exact hT_pos.ne' (by simp [hz])
  have hZtilde_sub : ‖Ztilde - Z‖ ≤ 5 * ε * sys.bondWeight :=
    norm_conjPauliZProd_sub_le hsys S hh hε hΓ
  have hZtilde_norm : ‖Ztilde‖ ≤ 2 := by
    calc
      ‖Ztilde‖ = ‖(Ztilde - Z) + Z‖ := by rw [sub_add_cancel]
      _ ≤ ‖Ztilde - Z‖ + ‖Z‖ := norm_add_le _ _
      _ ≤ 5 * ε * sys.bondWeight + 1 := by rw [norm_pauliZProd]; linarith
      _ ≤ 2 := by linarith
  have hk_mem : (k : ℝ) * ε ∈ Set.Icc 0 β := by
    refine ⟨mul_nonneg (Nat.cast_nonneg k) hε, ?_⟩
    calc
      (k : ℝ) * ε ≤ (M : ℝ) * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hε
      _ = β := mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hM_ne)
  have hterm1 : ‖(Ztilde * S_op ^ k * Ztilde * S_op ^ (M - k)).trace -
      (Z * S_op ^ k * Z * S_op ^ (M - k)).trace‖ ≤
      (15 * ε * sys.bondWeight) * (S_op ^ M).trace.re := by
    have hid : Ztilde * S_op ^ k * Ztilde * S_op ^ (M - k) -
        Z * S_op ^ k * Z * S_op ^ (M - k) =
        Ztilde * S_op ^ k * (Ztilde - Z) * S_op ^ (M - k) +
          (Ztilde - Z) * S_op ^ k * Z * S_op ^ (M - k) := by
      noncomm_ring
    rw [← Matrix.trace_sub, hid, Matrix.trace_add]
    have hm_sum : k + (M - k) = M := Nat.add_sub_cancel' hk
    have ha : ‖(Ztilde * S_op ^ k * (Ztilde - Z) * S_op ^ (M - k)).trace‖ ≤
        (2 * (5 * ε * sys.bondWeight)) * (S_op ^ M).trace.re := by
      let A : Fin 3 → QubitMat n := ![Ztilde, Ztilde - Z, 1]
      let m : Fin 2 → ℕ := ![k, M - k]
      have hholder := norm_trace_interleaved_pow_same_le A S_op hS_psd m hM1 (by simp [m, hm_sum])
      have hLHS : (A 0 * ((List.finRange 2).map fun j ↦ S_op ^ m j * A j.succ).prod) =
          Ztilde * S_op ^ k * (Ztilde - Z) * S_op ^ (M - k) := by
        simp [A, m, List.finRange_succ, Matrix.mul_assoc]
      have hA : ∏ i : Fin 3, ‖A i‖ ≤ 2 * (5 * ε * sys.bondWeight) := by
        rw [show ∏ i : Fin 3, ‖A i‖ = ‖Ztilde‖ * ‖Ztilde - Z‖ by simp [A, Fin.prod_univ_three]]
        exact mul_le_mul hZtilde_norm hZtilde_sub (norm_nonneg _) zero_le_two
      rw [hLHS] at hholder
      exact hholder.trans (mul_le_mul_of_nonneg_right hA hS_pos_re.le)
    have hb : ‖((Ztilde - Z) * S_op ^ k * Z * S_op ^ (M - k)).trace‖ ≤
        (5 * ε * sys.bondWeight) * (S_op ^ M).trace.re := by
      let A : Fin 3 → QubitMat n := ![Ztilde - Z, Z, 1]
      let m : Fin 2 → ℕ := ![k, M - k]
      have hholder := norm_trace_interleaved_pow_same_le A S_op hS_psd m hM1 (by simp [m, hm_sum])
      have hLHS : (A 0 * ((List.finRange 2).map fun j ↦ S_op ^ m j * A j.succ).prod) =
          (Ztilde - Z) * S_op ^ k * Z * S_op ^ (M - k) := by
        simp [A, m, List.finRange_succ, Matrix.mul_assoc]
      have hA : ∏ i : Fin 3, ‖A i‖ ≤ 5 * ε * sys.bondWeight := by
        rw [show ∏ i : Fin 3, ‖A i‖ = ‖Ztilde - Z‖ * ‖Z‖ by simp [A, Fin.prod_univ_three]]
        rw [show ‖Z‖ = 1 from norm_pauliZProd S, mul_one]
        exact hZtilde_sub
      rw [hLHS] at hholder
      exact hholder.trans (mul_le_mul_of_nonneg_right hA hS_pos_re.le)
    exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have hterm2_left : ‖(Z * (S_op ^ k - T_op ^ k) * Z * S_op ^ (M - k)).trace‖ ≤
      (k : ℝ) * (η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re) := by
    have htel : Z * (S_op ^ k - T_op ^ k) * Z * S_op ^ (M - k) =
        ∑ j ∈ Finset.range k,
          Z * T_op ^ j * (S_op - T_op) * S_op ^ (k - 1 - j) * Z * S_op ^ (M - k) := by
      rw [pow_sub_pow_eq_sum_range S_op T_op k, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_assoc]
    rw [htel, Matrix.trace_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range k,
          ‖(Z * T_op ^ j * (S_op - T_op) * S_op ^ (k - 1 - j) * Z * S_op ^ (M - k)).trace‖
          ≤ ∑ _j ∈ Finset.range k,
              (η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < k := Finset.mem_range.mp hj
            have hj_le : j ≤ M - 1 := by omega
            let A : Fin 4 → QubitMat n := ![Z, S_op - T_op, Z, 1]
            let B : Fin 3 → QubitMat n := ![T_op, S_op, S_op]
            let m : Fin 3 → ℕ := ![j, k - 1 - j, M - k]
            have hB : ∀ i, (B i).PosSemidef := fun i ↦ by fin_cases i <;> assumption
            have hsum_m : ∑ i, m i = M - 1 := by
              simp [m, Fin.sum_univ_three]
              omega
            have hm : 0 < ∑ i, m i := by omega
            have hholder := norm_trace_interleaved_pow_le A B hB m hm
            dsimp only at hholder
            have hLHS : (A 0 * ((List.finRange 3).map fun i ↦ B i ^ m i * A i.succ).prod) =
                Z * T_op ^ j * (S_op - T_op) * S_op ^ (k - 1 - j) * Z * S_op ^ (M - k) := by
              simp [A, B, m, List.finRange_succ, Matrix.mul_assoc]
            have hA : ∏ i : Fin 4, ‖A i‖ ≤ ‖S_op - T_op‖ := le_of_eq (by
              rw [show ∏ i : Fin 4, ‖A i‖ = ‖Z‖ * ‖S_op - T_op‖ * ‖Z‖ by
                  simp [A, Fin.prod_univ_four],
                show ‖Z‖ = 1 from norm_pauliZProd S, one_mul, mul_one])
            have hB_prod : ∏ i : Fin 3, (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) (B i)) ^ m i =
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ j *
                  (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - j) := by
              simp [B, m, Fin.prod_univ_three, mul_assoc, ← pow_add,
                show k - 1 - j + (M - k) = M - 1 - j by omega]
            rw [hLHS, hsum_m, hB_prod] at hholder
            have hbound : ‖S_op - T_op‖ *
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ j *
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - j) ≤
                η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re :=
              step_schatten_prod_le hsys hh hβ hM hΓ hj_le
            have hB_nonneg : 0 ≤ (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ j *
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - j) :=
              mul_nonneg (pow_nonneg (Matrix.schattenNorm_nonneg _ _) _)
                (pow_nonneg (Matrix.schattenNorm_nonneg _ _) _)
            exact hholder.trans ((mul_le_mul_of_nonneg_right hA hB_nonneg).trans
              (by simpa [mul_assoc] using hbound))
      _ = (k : ℝ) * (η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hterm2_right : ‖(Z * T_op ^ k * Z * (S_op ^ (M - k) - T_op ^ (M - k))).trace‖ ≤
      ((M - k : ℕ) : ℝ) *
        (η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re) := by
    have htel : Z * T_op ^ k * Z * (S_op ^ (M - k) - T_op ^ (M - k)) =
        ∑ j ∈ Finset.range (M - k),
          Z * T_op ^ k * Z * T_op ^ j * (S_op - T_op) * S_op ^ (M - k - 1 - j) := by
      rw [pow_sub_pow_eq_sum_range S_op T_op (M - k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_assoc]
    rw [htel, Matrix.trace_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range (M - k),
          ‖(Z * T_op ^ k * Z * T_op ^ j * (S_op - T_op) * S_op ^ (M - k - 1 - j)).trace‖
          ≤ ∑ _j ∈ Finset.range (M - k),
              (η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < M - k := Finset.mem_range.mp hj
            have hkj_le : k + j ≤ M - 1 := by omega
            let A : Fin 4 → QubitMat n := ![Z, Z, S_op - T_op, 1]
            let B : Fin 3 → QubitMat n := ![T_op, T_op, S_op]
            let m : Fin 3 → ℕ := ![k, j, M - k - 1 - j]
            have hB : ∀ i, (B i).PosSemidef := fun i ↦ by fin_cases i <;> assumption
            have hsum_m : ∑ i, m i = M - 1 := by
              simp [m, Fin.sum_univ_three]
              omega
            have hm : 0 < ∑ i, m i := by omega
            have hholder := norm_trace_interleaved_pow_le A B hB m hm
            dsimp only at hholder
            have hLHS : (A 0 * ((List.finRange 3).map fun i ↦ B i ^ m i * A i.succ).prod) =
                Z * T_op ^ k * Z * T_op ^ j * (S_op - T_op) * S_op ^ (M - k - 1 - j) := by
              simp [A, B, m, List.finRange_succ, Matrix.mul_assoc]
            have hA : ∏ i : Fin 4, ‖A i‖ ≤ ‖S_op - T_op‖ := le_of_eq (by
              rw [show ∏ i : Fin 4, ‖A i‖ = ‖Z‖ * ‖Z‖ * ‖S_op - T_op‖ by
                  simp [A, Fin.prod_univ_four],
                show ‖Z‖ = 1 from norm_pauliZProd S, one_mul, one_mul])
            have hB_prod : ∏ i : Fin 3, (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) (B i)) ^ m i =
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ (k + j) *
                  (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - (k + j)) := by
              simp [B, m, Fin.prod_univ_three, ← pow_add,
                show M - k - 1 - j = M - 1 - (k + j) by omega]
            rw [hLHS, hsum_m, hB_prod] at hholder
            have hbound : ‖S_op - T_op‖ *
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ (k + j) *
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - (k + j)) ≤
                η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re :=
              step_schatten_prod_le hsys hh hβ hM hΓ hkj_le
            have hB_nonneg : 0 ≤ (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) T_op) ^ (k + j) *
                (Matrix.schattenNorm ((M - 1 : ℕ) : ℝ) S_op) ^ (M - 1 - (k + j)) :=
              mul_nonneg (pow_nonneg (Matrix.schattenNorm_nonneg _ _) _)
                (pow_nonneg (Matrix.schattenNorm_nonneg _ _) _)
            exact hholder.trans ((mul_le_mul_of_nonneg_right hA hB_nonneg).trans
              (by simpa [mul_assoc] using hbound))
      _ = ((M - k : ℕ) : ℝ) *
            (η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hterm2 : ‖(Z * S_op ^ k * Z * S_op ^ (M - k)).trace -
      (Z * T_op ^ k * Z * T_op ^ (M - k)).trace‖ ≤
      (8 * β * Γ ^ 2 * ε) * (S_op ^ M).trace.re := by
    have hid : Z * S_op ^ k * Z * S_op ^ (M - k) - Z * T_op ^ k * Z * T_op ^ (M - k) =
        Z * (S_op ^ k - T_op ^ k) * Z * S_op ^ (M - k) +
          Z * T_op ^ k * Z * (S_op ^ (M - k) - T_op ^ (M - k)) := by
      noncomm_ring
    rw [← Matrix.trace_sub, hid, Matrix.trace_add]
    have hsum_k : (k : ℝ) + ((M - k : ℕ) : ℝ) = (M : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hk
    calc
      ‖(Z * (S_op ^ k - T_op ^ k) * Z * S_op ^ (M - k)).trace +
          (Z * T_op ^ k * Z * (S_op ^ (M - k) - T_op ^ (M - k))).trace‖
          ≤ ‖(Z * (S_op ^ k - T_op ^ k) * Z * S_op ^ (M - k)).trace‖ +
              ‖(Z * T_op ^ k * Z * (S_op ^ (M - k) - T_op ^ (M - k))).trace‖ := norm_add_le _ _
      _ ≤ (k : ℝ) * (η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re) +
            ((M - k : ℕ) : ℝ) *
              (η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ) * (S_op ^ M).trace.re) :=
            add_le_add hterm2_left hterm2_right
      _ = ((M : ℝ) * η * Real.exp (ε * Γ) * Real.exp ((M : ℝ) * δ)) * (S_op ^ M).trace.re := by
            rw [← add_mul, hsum_k]; ring
      _ ≤ (8 * β * Γ ^ 2 * ε) * (S_op ^ M).trace.re :=
            mul_le_mul_of_nonneg_right hprod_le hS_pos_re.le
  have hnum : ‖(Ztilde * S_op ^ k * Ztilde * S_op ^ (M - k)).trace -
      (Z * T_op ^ k * Z * T_op ^ (M - k)).trace‖ ≤
      (15 * ε * sys.bondWeight + 8 * β * Γ ^ 2 * ε) * (S_op ^ M).trace.re := by
    have hsplit : (Ztilde * S_op ^ k * Ztilde * S_op ^ (M - k)).trace -
        (Z * T_op ^ k * Z * T_op ^ (M - k)).trace =
        ((Ztilde * S_op ^ k * Ztilde * S_op ^ (M - k)).trace -
          (Z * S_op ^ k * Z * S_op ^ (M - k)).trace) +
        ((Z * S_op ^ k * Z * S_op ^ (M - k)).trace -
          (Z * T_op ^ k * Z * T_op ^ (M - k)).trace) := by
      ring
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have hden : ‖(T_op ^ M).trace / (S_op ^ M).trace - 1‖ ≤ 8 * β * Γ ^ 2 * ε :=
    (norm_trace_pow_ratio_sub_one_le hsys hh hβ hM hΓ).trans hexp_sub
  have hmain := norm_moment_sub_of_trace_num_le
    (norm_exactMomentTwo_le sys hβ S hk_mem)
    (exactMomentTwo_eq_trace_pow sys h β S hM_ne hk)
    (trotterMomentTwo_def sys S ε h M k)
    hT_ne hS_pos_re (im_trace_pow_eq_zero hS_herm M) hnum hden
  have hW_nonneg : 0 ≤ sys.bondWeight := hsys.bondWeight_nonneg
  exact hmain.trans (by nlinarith [mul_nonneg hW_nonneg hε])

/-- Trotter comparison lemma for the connected two-point correlation function
(`lem:trotter_compare`): for `M ≥ 2`, `ε = β / M`, `ε Γ ≤ 1 / 2`, `C_T ε ≤ 1`, and
`1 ≤ k ≤ M - 1`,
`‖exactCorr sys h β S (k * ε) - trotterCorr sys S ε h M k‖ ≤ constCT sys h β * ε`. -/
theorem trotter_compare_le {n : ℕ} {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (S : Finset (Fin n)) {h β : ℝ} (hh : 0 ≤ h) (hβ : 0 ≤ β) {M k : ℕ} (hM : 2 ≤ M)
    (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) (hΓ : (β / M) * gammaBound sys h ≤ 1 / 2)
    (hCT : constCT sys h β * (β / M) ≤ 1) :
    ‖exactCorr sys h β S (k * (β / M)) - trotterCorr sys S (β / M) h M k‖ ≤
      constCT sys h β * (β / M) := by
  have hk_le : k ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hmom1 := norm_exactMomentOne_sub_trotterMomentOne_le hsys S hh hβ hM hΓ hCT
  have hmom2 := norm_exactMomentTwo_sub_trotterMomentTwo_le hsys S hh hβ hM hk_le hΓ hCT
  have hn1 : ‖exactMomentOne sys h β S‖ ≤ 1 := norm_exactMomentOne_le sys hβ S
  have hn2 : ‖trotterMomentOne sys S (β / M) h M‖ ≤ 1 :=
    norm_trotterMomentOne_le sys S (β / M) h hM1
  have hsum_norm : ‖exactMomentOne sys h β S + trotterMomentOne sys S (β / M) h M‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith)
  rw [exactCorr_eq_momentSub, trotterCorr_eq_momentSub hk1 hkM]
  have hid : (exactMomentTwo sys h β S (k * (β / M)) - exactMomentOne sys h β S ^ 2) -
      (trotterMomentTwo sys S (β / M) h M k - trotterMomentOne sys S (β / M) h M ^ 2) =
      (exactMomentTwo sys h β S (k * (β / M)) - trotterMomentTwo sys S (β / M) h M k) -
        (exactMomentOne sys h β S + trotterMomentOne sys S (β / M) h M) *
          (exactMomentOne sys h β S - trotterMomentOne sys S (β / M) h M) := by
    ring
  rw [hid]
  calc
    ‖(exactMomentTwo sys h β S (k * (β / M)) - trotterMomentTwo sys S (β / M) h M k) -
        (exactMomentOne sys h β S + trotterMomentOne sys S (β / M) h M) *
          (exactMomentOne sys h β S - trotterMomentOne sys S (β / M) h M)‖
        ≤ ‖exactMomentTwo sys h β S (k * (β / M)) - trotterMomentTwo sys S (β / M) h M k‖ +
            ‖exactMomentOne sys h β S + trotterMomentOne sys S (β / M) h M‖ *
              ‖exactMomentOne sys h β S - trotterMomentOne sys S (β / M) h M‖ := by
          rw [← norm_mul]
          exact norm_sub_le _ _
    _ ≤ 16 * (β * (gammaBound sys h) ^ 2 + sys.bondWeight) * (β / M) +
          2 * (16 * (β * (gammaBound sys h) ^ 2 + sys.bondWeight) * (β / M)) := by
          refine add_le_add hmom2 ?_
          exact mul_le_mul hsum_norm hmom1 (norm_nonneg _) zero_le_two
    _ = constCT sys h β * (β / M) := by
          rw [constCT_def]
          ring

end TrotterComparison

end Papers.arxiv_2607_10765
