module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiale Tang and Bin Zhu,
"Line Spectral Estimation Using a G-Filter: Atomic Norm Minimization with Multiple Output Vectors",
arXiv:2601.18279 (v1), https://arxiv.org/abs/2601.18279.
Original paper copyright (c) 2026 Jiale Tang and Bin Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv_2601_18279/README.md.
-/

public import Papers.arxiv_2601_18279.CovarianceSubspace

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Carathéodory--Fejér-Type Decomposition and Nullspace Polynomial Root Characterization

This module formalizes the Carathéodory--Fejér-type decomposition (`\label{thm:C-F_type_decomp}`,
Georgiou 2000) and the eigenvector nullspace polynomial root characterization
(`\eqref{rat_func_sym}`) from Section 3.2 of `arXiv:2601.18279v1`.

## Main declarations

- `exists_cf_decomp_of_isGFilterCovarianceSubspace`,
  `exists_cf_decomp_of_gFilterCovarianceOp`: existence of a positive atomic decomposition
  $S = \mathbf{G}(\boldsymbol{\theta}) \mathrm{diag}(\boldsymbol{\rho})
  \mathbf{G}(\boldsymbol{\theta})^*$ for rank $r < n$.
- `unique_cf_decomp`: uniqueness of the decomposition for $r < n$ up to a unique permutation
  $\sigma \in S_r$.
- `exists_cf_decomp_of_posSemidef`: Pisarenko full-rank reduction extending existence to all
  rank-$n$ positive semidefinite matrices in the G-filter covariance subspace.
- `gFilterNullPolyEval`, `gFilterNullPolyEval_def`, `gFilterNullPolyEval_nonneg`,
  `gFilterNullPolyEval_eq_zero_iff`: nonnegative nullspace evaluation
  $G^*(e^{i\theta}) U_{\perp} U_{\perp}^* G(e^{i\theta})$ and exact localization of the
  true frequencies $\{\theta_1, \dots, \theta_r\}$ in $[0, 2\pi)$.

## Source correspondence

Corresponds to Section 3.2 (`\label{subsec_C-F dep}`, lines 421–460) of `arXiv:2601.18279v1`:
- Theorem 1: `exists_cf_decomp_of_isGFilterCovarianceSubspace`,
  `exists_cf_decomp_of_gFilterCovarianceOp`, `unique_cf_decomp`,
  `exists_cf_decomp_of_posSemidef`.
- `\eqref{rat_func_sym}`: `gFilterNullPolyEval`, `gFilterNullPolyEval_def`,
  `gFilterNullPolyEval_nonneg`, `gFilterNullPolyEval_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory Matrix
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2601_18279

/-! ### Helper lemmas -/

private lemma mat_mul_mulVec {m k p : Type*} [Fintype k] [Fintype p]
    (M : Matrix m k ℂ) (N : Matrix k p ℂ) (v : p → ℂ) :
    (M * N) *ᵥ v = M *ᵥ (N *ᵥ v) := (mulVec_mulVec v M N).symm

private lemma star_dotProduct_self_eq_ofReal_sum_normSq' {m : Type*} [Fintype m] (v : m → ℂ) :
    star v ⬝ᵥ v = ((∑ i : m, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj]

private lemma star_dotProduct_self_re_nonneg {m : Type*} [Fintype m] (v : m → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_eq_ofReal_sum_normSq', Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)

private lemma star_dotProduct_self_re_eq_zero_iff {m : Type*} [Fintype m] (v : m → ℂ) :
    (star v ⬝ᵥ v).re = 0 ↔ v = 0 := by
  rw [star_dotProduct_self_eq_ofReal_sum_normSq', Complex.ofReal_re,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)]
  constructor
  · intro h; ext i; exact Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i))
  · intro h i _; simp [h]

private lemma gFilterMatrix_mul_diagonal_mul_conjTranspose_eq_sum {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (θ : Fin r → ℝ) (ρ : Fin r → ℝ) :
    gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) * (gFilterMatrix A b θ)ᴴ =
      ∑ k : Fin r, (ρ k : ℂ) •
        Matrix.vecMulVec (gFilterFreqVec A b (θ k)) (star (gFilterFreqVec A b (θ k))) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    gFilterMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp [mul_assoc, mul_left_comm]
  · intro l _ hlk; simp [hlk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma injective_snoc_Ico {r : ℕ} {θ : Fin r → ℝ} (hθ_inj : Function.Injective θ)
    {ϑ : ℝ} (hnot : ϑ ∉ Set.range θ) :
    Function.Injective (Fin.snoc θ ϑ : Fin (r + 1) → ℝ) := by
  intro a c hac
  revert c
  refine a.lastCases ?_ (fun a₀ ↦ ?_)
  · intro c hac
    revert hac
    refine c.lastCases (fun _ ↦ rfl) (fun c₀ hac ↦ ?_)
    rw [Fin.snoc_last, Fin.snoc_castSucc] at hac
    exact False.elim (hnot ⟨c₀, hac.symm⟩)
  · intro c hac
    revert hac
    refine c.lastCases (fun hac ↦ ?_) (fun c₀ hac ↦ ?_)
    · rw [Fin.snoc_castSucc, Fin.snoc_last] at hac
      exact False.elim (hnot ⟨a₀, hac⟩)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hac
      exact congrArg Fin.castSucc (hθ_inj hac)

private lemma mem_Ico_snoc {r : ℕ} {θ : Fin r → ℝ}
    (hθ_mem : ∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    {ϑ : ℝ} (hϑ_mem : ϑ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (a : Fin (r + 1)) :
    (Fin.snoc θ ϑ : Fin (r + 1) → ℝ) a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
  a.lastCases (by simpa using hϑ_mem) (fun a₀ ↦ by simpa using hθ_mem a₀)

private lemma diagonal_sqrt_mul_conjTranspose {r : ℕ} {ρ : Fin r → ℝ} (hρ : ∀ k, 0 ≤ ρ k) :
    let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun k ↦ (Real.sqrt (ρ k) : ℂ))
    D * Dᴴ = Matrix.diagonal (Complex.ofReal ∘ ρ) := by
  dsimp only
  ext i j
  by_cases hij : i = j
  · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ i)]
  · simp [hij]

/-! ### 1. Carathéodory--Fejér-type decomposition -/

section CaratheodoryFejerDecomposition

/-- Theorem 1 (`\label{thm:C-F_type_decomp}`, Georgiou 2000) in subspace form: every positive
semidefinite matrix $S \in \mathbb{C}^{n \times n}$ of rank $r < n$ satisfying the G-filter
covariance subspace constraint admits a decomposition $S = \mathbf{G}(\boldsymbol{\theta})
\mathrm{diag}(\boldsymbol{\rho}) \mathbf{G}(\boldsymbol{\theta})^*$ with strictly positive
weights $\rho_k > 0$ and pairwise distinct angular frequencies $\theta_k \in [0, 2\pi)$. -/
theorem exists_cf_decomp_of_isGFilterCovarianceSubspace {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS_psd : S.PosSemidef)
    (hS_sub : IsGFilterCovarianceSubspace A b S) (hr : S.rank = r) (hr_lt : r < n) :
    ∃ (ρ : Fin r → ℝ) (θ : Fin r → ℝ),
      (∀ k, 0 < ρ k) ∧ (∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
        Function.Injective θ ∧
        S = gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) *
          (gFilterMatrix A b θ)ᴴ := by
  have _ := hr_lt
  obtain ⟨Y, hY⟩ := hS_psd.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin r) (by simp [hr])
  let X : Matrix (Fin n) (Fin r) ℂ := Yᴴ
  have hXX : X * Xᴴ = S := by simpa [X] using hY.symm
  have hX_rank : X.rank = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    refine le_antisymm (by simpa using X.rank_le_card_width) ?_
    calc r = S.rank := hr.symm
      _ = (X * Xᴴ).rank := by rw [hXX]
      _ ≤ X.rank := Matrix.rank_mul_le_left X Xᴴ
  have hX_inj : Function.Injective X.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective X).mp hX_rank
  let Pperp := 1 - rankOneProj b
  have hPp_herm : Pperp.IsHermitian := isHermitian_one_sub_rankOneProj b
  have hgram_eq : (Pperp * X) * (Pperp * X)ᴴ = (Pperp * A * X) * (Pperp * A * X)ᴴ := by
    have h1 : (Pperp * X) * (Pperp * X)ᴴ = Pperp * S * Pperp := by
      rw [conjTranspose_mul, hPp_herm.eq, ← hXX]; simp only [Matrix.mul_assoc]
    have h2 : (Pperp * A * X) * (Pperp * A * X)ᴴ = Pperp * (A * S * Aᴴ) * Pperp := by
      rw [conjTranspose_mul, conjTranspose_mul, hPp_herm.eq, ← hXX]; simp only [Matrix.mul_assoc]
    rw [h1, h2]
    have hsub : Pperp * S * Pperp - Pperp * (A * S * Aᴴ) * Pperp = 0 := by
      calc Pperp * S * Pperp - Pperp * (A * S * Aᴴ) * Pperp
          = Pperp * (S - A * S * Aᴴ) * Pperp := by
              simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = 0 := hS_sub.2
    exact sub_eq_zero.mp hsub
  obtain ⟨U, hU⟩ := mul_conjTranspose_eq_iff_exists_unitary.mp hgram_eq
  obtain ⟨Q, θ, hθ_mem, hU_diag⟩ := exists_unitary_mul_diagonal_exp_of_mem_unitaryGroup U
  set Xtilde : Matrix (Fin n) (Fin r) ℂ := X * (Q : Matrix (Fin r) (Fin r) ℂ)
  have hQ_mul_Qh : (Q : Matrix (Fin r) (Fin r) ℂ) * (Q : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self Q
  have hQh_mul_Q : (Q : Matrix (Fin r) (Fin r) ℂ)ᴴ * (Q : Matrix (Fin r) (Fin r) ℂ) = 1 :=
    Unitary.coe_star_mul_self Q
  have hXtXt : Xtilde * Xtildeᴴ = S := by
    dsimp [Xtilde]
    calc (X * (Q : Matrix (Fin r) (Fin r) ℂ)) * (X * (Q : Matrix (Fin r) (Fin r) ℂ))ᴴ
        = X * ((Q : Matrix (Fin r) (Fin r) ℂ) * (Q : Matrix (Fin r) (Fin r) ℂ)ᴴ) * Xᴴ := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = S := by rw [hQ_mul_Qh, Matrix.mul_one, hXX]
  have hXt_inj : Function.Injective Xtilde.mulVec := by
    intro c₁ c₂ heq
    have h1 : X *ᵥ ((Q : Matrix (Fin r) (Fin r) ℂ) *ᵥ c₁) =
        X *ᵥ ((Q : Matrix (Fin r) (Fin r) ℂ) *ᵥ c₂) := by
      simpa [Xtilde, mulVec_mulVec] using heq
    have h2 := congrArg ((Q : Matrix (Fin r) (Fin r) ℂ)ᴴ *ᵥ ·) (hX_inj h1)
    simpa [mulVec_mulVec, hQh_mul_Q] using h2
  let d : Fin r → ℂ := fun k ↦ Complex.exp (Complex.I * (θ k : ℂ))
  have hXt_eig : Pperp * Xtilde * Matrix.diagonal d = Pperp * A * Xtilde := by
    have hUQ : (U : Matrix (Fin r) (Fin r) ℂ) * (Q : Matrix (Fin r) (Fin r) ℂ) =
        (Q : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal d := by
      rw [hU_diag]
      calc (Q : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal d *
              (Q : Matrix (Fin r) (Fin r) ℂ)ᴴ * (Q : Matrix (Fin r) (Fin r) ℂ)
          = (Q : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal d *
              ((Q : Matrix (Fin r) (Fin r) ℂ)ᴴ * (Q : Matrix (Fin r) (Fin r) ℂ)) := by
              simp only [Matrix.mul_assoc]
        _ = (Q : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal d := by rw [hQh_mul_Q, Matrix.mul_one]
    calc Pperp * Xtilde * Matrix.diagonal d
        = (Pperp * X) * ((Q : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal d) := by
            dsimp [Xtilde]; simp only [Matrix.mul_assoc]
      _ = (Pperp * X) * ((U : Matrix (Fin r) (Fin r) ℂ) * (Q : Matrix (Fin r) (Fin r) ℂ)) := by
            rw [← hUQ]
      _ = (Pperp * X * (U : Matrix (Fin r) (Fin r) ℂ)) * (Q : Matrix (Fin r) (Fin r) ℂ) := by
            simp only [Matrix.mul_assoc]
      _ = (Pperp * A * X) * (Q : Matrix (Fin r) (Fin r) ℂ) := by rw [← hU]
      _ = Pperp * A * Xtilde := by dsimp [Xtilde]; simp only [Matrix.mul_assoc]
  have hcol_alpha :
      ∀ k : Fin r, ∃ α : ℂ, Xtilde *ᵥ Pi.single k 1 = α • gFilterFreqVec A b (θ k) := by
    intro k
    have hcol : Pperp *ᵥ (d k • (Xtilde *ᵥ Pi.single k 1)) =
        Pperp *ᵥ (A *ᵥ (Xtilde *ᵥ Pi.single k 1)) := by
      calc Pperp *ᵥ (d k • (Xtilde *ᵥ Pi.single k 1))
          = d k • (Pperp *ᵥ (Xtilde *ᵥ Pi.single k 1)) := mulVec_smul Pperp (d k) _
        _ = (Pperp * Xtilde) *ᵥ (d k • Pi.single k 1) := by
              rw [← mat_mul_mulVec, mulVec_smul]
        _ = (Pperp * Xtilde) *ᵥ (Matrix.diagonal d *ᵥ Pi.single k 1) := by
              rw [diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
        _ = (Pperp * Xtilde * Matrix.diagonal d) *ᵥ Pi.single k 1 :=
              (mat_mul_mulVec (Pperp * Xtilde) (Matrix.diagonal d) _).symm
        _ = (Pperp * A * Xtilde) *ᵥ Pi.single k 1 := by rw [hXt_eig]
        _ = Pperp *ᵥ (A *ᵥ (Xtilde *ᵥ Pi.single k 1)) := by
              rw [Matrix.mul_assoc, mat_mul_mulVec, mat_mul_mulVec]
    have hdiff :
        Pperp *ᵥ (d k • (Xtilde *ᵥ Pi.single k 1) - A *ᵥ (Xtilde *ᵥ Pi.single k 1)) = 0 := by
      rw [mulVec_sub, hcol, sub_self]
    obtain ⟨α, hα⟩ := one_sub_rankOneProj_mulVec_eq_zero_iff.mp hdiff
    refine ⟨α * (d k)⁻¹, ?_⟩
    let R := d k • (1 : Matrix (Fin n) (Fin n) ℂ) - A
    have hR_unit : IsUnit R := hG.isComplexSchurStable.isUnit_exp_smul_one_sub (θ k)
    have hR_det : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR_unit
    have hR_x : R *ᵥ (Xtilde *ᵥ Pi.single k 1) = α • b := by
      dsimp [R]; rw [sub_mulVec, smul_mulVec, one_mulVec]; exact hα
    have hR_g : R *ᵥ ((α * (d k)⁻¹) • gFilterFreqVec A b (θ k)) = α • b := by
      rw [mulVec_smul, gFilterFreqVec_def, smul_one_sub_mulVec_gFilterTransfer A b hR_unit,
        smul_smul, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
    have heqR := congrArg (R⁻¹ *ᵥ ·) (hR_x.trans hR_g.symm)
    rw [← mat_mul_mulVec R⁻¹ R, ← mat_mul_mulVec R⁻¹ R, nonsing_inv_mul R hR_det,
      one_mulVec, one_mulVec] at heqR
    exact heqR
  choose α hα_eq using hcol_alpha
  have hα_ne : ∀ k : Fin r, α k ≠ 0 := fun k h0 ↦ by
    have hcol0 : Xtilde *ᵥ Pi.single k 1 = 0 := by rw [hα_eq k, h0, zero_smul]
    have hsingle0 : (Pi.single k (1 : ℂ) : Fin r → ℂ) = 0 :=
      hXt_inj (hcol0.trans (mulVec_zero Xtilde).symm)
    simpa using congrFun hsingle0 k
  let ρ : Fin r → ℝ := fun k ↦ Complex.normSq (α k)
  have hρ_pos : ∀ k : Fin r, 0 < ρ k := fun k ↦ Complex.normSq_pos.mpr (hα_ne k)
  have hθ_inj : Function.Injective θ := by
    intro j k hjk
    by_contra hne
    have hsingle_inv : ∀ i : Fin r, Xtilde *ᵥ Pi.single i (α i)⁻¹ = gFilterFreqVec A b (θ i) := by
      intro i
      have hpi : (Pi.single i (α i)⁻¹ : Fin r → ℂ) = (α i)⁻¹ • Pi.single i 1 := by
        ext m; simp [Pi.single_apply]
      rw [hpi, mulVec_smul, hα_eq i, smul_smul, inv_mul_cancel₀ (hα_ne i), one_smul]
    let c : Fin r → ℂ := Pi.single j (α j)⁻¹ - Pi.single k (α k)⁻¹
    have hXc : Xtilde *ᵥ c = 0 := by
      dsimp [c]; rw [mulVec_sub, hsingle_inv j, hsingle_inv k, hjk, sub_self]
    have hc0 : c = 0 := hXt_inj (hXc.trans (mulVec_zero Xtilde).symm)
    have hcj := congrFun hc0 j
    simp [c, hne, hα_ne j] at hcj
  refine ⟨ρ, θ, hρ_pos, hθ_mem, hθ_inj, ?_⟩
  rw [← hXtXt, gFilterMatrix_mul_diagonal_mul_conjTranspose_eq_sum]
  ext i j
  have hXt_entry : ∀ a : Fin n, ∀ k : Fin r,
      Xtilde a k = α k * gFilterFreqVec A b (θ k) a := fun a k ↦ by
    have h := congrFun (hα_eq k) a
    simpa [Matrix.mulVec_single, mul_one] using h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, ρ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnormSq : ((Complex.normSq (α k) : ℝ) : ℂ) = α k * star (α k) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [hXt_entry i k, hXt_entry j k, star_mul', hnormSq]
  ring

/-- Theorem 1 (`\label{thm:C-F_type_decomp}`, Georgiou 2000): if $S = \Gamma(A, \mathbf{b},
\mu)$ for a G-filter $(A, \mathbf{b})$ and finite nonnegative spectral measure $\mu$, and
$\mathrm{rank}(S) = r < n$, then $S = \mathbf{G}(\boldsymbol{\theta})
\mathrm{diag}(\boldsymbol{\rho}) \mathbf{G}(\boldsymbol{\theta})^*$ for positive weights
$\rho_k > 0$ and pairwise distinct angular frequencies $\theta_k \in [0, 2\pi)$. -/
theorem exists_cf_decomp_of_gFilterCovarianceOp {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : (gFilterCovarianceOp A b μ).rank = r)
    (hr_lt : r < n) :
    ∃ (ρ : Fin r → ℝ) (θ : Fin r → ℝ),
      (∀ k, 0 < ρ k) ∧ (∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
        Function.Injective θ ∧
        gFilterCovarianceOp A b μ =
          gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) *
            (gFilterMatrix A b θ)ᴴ :=
  exists_cf_decomp_of_isGFilterCovarianceSubspace hG
    (posSemidef_gFilterCovarianceOp hG.isComplexSchurStable b μ)
    (isGFilterCovarianceSubspace_gFilterCovarianceOp hG.isComplexSchurStable b μ)
    hr hr_lt

/-- Uniqueness of the Carathéodory--Fejér-type decomposition for
$r < n$: two representations with positive weights and pairwise distinct frequencies in $[0, 2\pi)$
agree up to a unique permutation $\sigma \in S_r$. -/
theorem unique_cf_decomp {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b) (hr : r < n)
    {ρ ρ' : Fin r → ℝ} (hρ : ∀ k, 0 < ρ k) (hρ' : ∀ k, 0 < ρ' k)
    {θ θ' : Fin r → ℝ}
    (hθ_mem : ∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hθ'_mem : ∀ k, θ' k ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hθ_inj : Function.Injective θ) (hθ'_inj : Function.Injective θ')
    (heq : gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) *
        (gFilterMatrix A b θ)ᴴ =
      gFilterMatrix A b θ' * Matrix.diagonal (Complex.ofReal ∘ ρ') *
        (gFilterMatrix A b θ')ᴴ) :
    ∃! σ : Equiv.Perm (Fin r), (∀ k, θ' (σ k) = θ k) ∧ (∀ k, ρ' (σ k) = ρ k) := by
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun k ↦ (Real.sqrt (ρ k) : ℂ))
  let D' : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun k ↦ (Real.sqrt (ρ' k) : ℂ))
  let X := gFilterMatrix A b θ * D
  let Y := gFilterMatrix A b θ' * D'
  have hXY : X * Xᴴ = Y * Yᴴ := by
    have h1 : X * Xᴴ = gFilterMatrix A b θ * (D * Dᴴ) * (gFilterMatrix A b θ)ᴴ := by
      dsimp [X]; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have h2 : Y * Yᴴ = gFilterMatrix A b θ' * (D' * D'ᴴ) * (gFilterMatrix A b θ')ᴴ := by
      dsimp [Y]; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, h2, diagonal_sqrt_mul_conjTranspose fun k ↦ (hρ k).le,
      diagonal_sqrt_mul_conjTranspose fun k ↦ (hρ' k).le, heq]
  obtain ⟨U, hU⟩ := mul_conjTranspose_eq_iff_exists_unitary.mp hXY
  have hex : ∀ j : Fin r, ∃ i : Fin r, θ i = θ' j := by
    intro j
    by_contra hnot
    push Not at hnot
    let θ_ext : Fin (r + 1) → ℝ := Fin.snoc θ (θ' j)
    have hinj_ext := mulVec_injective_gFilterMatrix hG (Nat.succ_le_of_lt hr)
      (injective_snoc_Ico hθ_inj fun ⟨i, hi⟩ ↦ hnot i hi) (mem_Ico_snoc hθ_mem (hθ'_mem j))
    let s' : ℂ := (Real.sqrt (ρ' j) : ℂ)
    have hs'_ne : s' ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hρ' j))
    let c_ext : Fin (r + 1) → ℂ :=
      Fin.snoc (fun i ↦ (Real.sqrt (ρ i) : ℂ) * (U : Matrix (Fin r) (Fin r) ℂ) i j) (-s')
    have hG_zero : gFilterMatrix A b θ_ext *ᵥ c_ext = 0 := by
      rw [gFilterMatrix_mulVec, Fin.sum_univ_castSucc]
      have hlast : c_ext (Fin.last r) • gFilterFreqVec A b (θ_ext (Fin.last r)) =
          -(s' • gFilterFreqVec A b (θ' j)) := by simp [c_ext, θ_ext, neg_smul]
      have hY_col : Y *ᵥ Pi.single j 1 = s' • gFilterFreqVec A b (θ' j) := by
        have hpi : (Pi.single j s' : Fin r → ℂ) = s' • Pi.single j 1 := by
          ext m; simp [Pi.single_apply]
        dsimp [Y, D']
        rw [← mulVec_mulVec, diagonal_mulVec_single, mul_one, hpi, mulVec_smul,
          gFilterMatrix_mulVec_single]
      have hcast : ∑ i : Fin r, c_ext i.castSucc • gFilterFreqVec A b (θ_ext i.castSucc) =
          s' • gFilterFreqVec A b (θ' j) := by
        rw [← hY_col, hU, mat_mul_mulVec]
        dsimp [X, D]
        rw [mat_mul_mulVec, gFilterMatrix_mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [c_ext, θ_ext, Matrix.mulVec, dotProduct, mul_smul, Pi.single_apply, diagonal_apply]
      rw [hcast, hlast, add_neg_cancel]
    have hc0 : c_ext = 0 := hinj_ext (hG_zero.trans (mulVec_zero _).symm)
    have hclast : c_ext (Fin.last r) = 0 := congrFun hc0 (Fin.last r)
    simp [c_ext, hs'_ne] at hclast
  choose f hf using hex
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    hθ'_inj ((hf j₁).symm.trans ((congrArg θ h).trans (hf j₂)))
  let τ : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let σ : Equiv.Perm (Fin r) := τ.symm
  have hθ_perm : ∀ k : Fin r, θ' (σ k) = θ k := fun k ↦ by
    have h1 := hf (σ k)
    have h2 : f (σ k) = k := τ.apply_symm_apply k
    rwa [h2, eq_comm] at h1
  have hreidx : gFilterMatrix A b θ' * Matrix.diagonal (Complex.ofReal ∘ ρ') *
      (gFilterMatrix A b θ')ᴴ =
      gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ (ρ' ∘ σ)) *
        (gFilterMatrix A b θ)ᴴ := by
    rw [gFilterMatrix_mul_diagonal_mul_conjTranspose_eq_sum,
      gFilterMatrix_mul_diagonal_mul_conjTranspose_eq_sum, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hθ_perm k]
  have hdiff_zero : gFilterMatrix A b θ *
      Matrix.diagonal (fun k ↦ ((ρ' (σ k) - ρ k : ℝ) : ℂ)) * (gFilterMatrix A b θ)ᴴ = 0 := by
    have h1 : gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ (ρ' ∘ σ)) *
        (gFilterMatrix A b θ)ᴴ -
        gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) * (gFilterMatrix A b θ)ᴴ = 0 :=
      sub_eq_zero.mpr (hreidx.symm.trans heq.symm)
    convert h1 using 1
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hG_inj := mulVec_injective_gFilterMatrix hG hr.le hθ_inj hθ_mem
  have hGhG_pos : ((gFilterMatrix A b θ)ᴴ * gFilterMatrix A b θ).PosDef :=
    PosDef.conjTranspose_mul_self _ hG_inj
  have hdet : IsUnit ((gFilterMatrix A b θ)ᴴ * gFilterMatrix A b θ).det :=
    (isUnit_iff_isUnit_det _).mp hGhG_pos.isUnit
  let L : Matrix (Fin r) (Fin n) ℂ :=
    ((gFilterMatrix A b θ)ᴴ * gFilterMatrix A b θ)⁻¹ * (gFilterMatrix A b θ)ᴴ
  have hL : L * gFilterMatrix A b θ = 1 := by
    dsimp [L]; rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet]
  have hLh : (gFilterMatrix A b θ)ᴴ * Lᴴ = 1 := by
    rw [← conjTranspose_mul, hL, conjTranspose_one]
  have hD_zero : Matrix.diagonal (fun i ↦ ((ρ' (σ i) - ρ i : ℝ) : ℂ)) = 0 := by
    calc Matrix.diagonal (fun i ↦ ((ρ' (σ i) - ρ i : ℝ) : ℂ))
        = (L * gFilterMatrix A b θ) *
            Matrix.diagonal (fun i ↦ ((ρ' (σ i) - ρ i : ℝ) : ℂ)) *
            ((gFilterMatrix A b θ)ᴴ * Lᴴ) := by rw [hL, hLh, Matrix.one_mul, Matrix.mul_one]
      _ = L * (gFilterMatrix A b θ *
            Matrix.diagonal (fun i ↦ ((ρ' (σ i) - ρ i : ℝ) : ℂ)) *
            (gFilterMatrix A b θ)ᴴ) * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hdiff_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hρ_perm : ∀ k : Fin r, ρ' (σ k) = ρ k := fun k ↦ by
    have hkk := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M k k) hD_zero
    simp only [diagonal_apply_eq, Matrix.zero_apply, Complex.ofReal_eq_zero, sub_eq_zero] at hkk
    exact hkk
  refine ⟨σ, ⟨hθ_perm, hρ_perm⟩, fun σ' ⟨hθ_perm', _⟩ ↦ ?_⟩
  exact Equiv.ext fun k ↦ hθ'_inj ((hθ_perm' k).trans (hθ_perm k).symm)

/-- Theorem 1 (`\label{thm:C-F_type_decomp}`, Georgiou 2000), combined existence and uniqueness
up to permutation: if $S = \Gamma(A, \mathbf{b}, \mu)$ for a G-filter $(A, \mathbf{b})$ and
finite nonnegative spectral measure $\mu$, and $\mathrm{rank}(S) = r < n$, then there exist
positive weights $\rho_k > 0$ and pairwise distinct angular frequencies $\theta_k \in [0, 2\pi)$
realizing $S = \mathbf{G}(\boldsymbol{\theta}) \mathrm{diag}(\boldsymbol{\rho})
\mathbf{G}(\boldsymbol{\theta})^*$, and any two such representations agree up to a unique
permutation $\sigma \in S_r$. -/
theorem existsUnique_cf_decomp_of_gFilterCovarianceOp {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : (gFilterCovarianceOp A b μ).rank = r)
    (hr_lt : r < n) :
    ∃ (ρ : Fin r → ℝ) (θ : Fin r → ℝ),
      (∀ k, 0 < ρ k) ∧ (∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
        Function.Injective θ ∧
        gFilterCovarianceOp A b μ =
          gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) *
            (gFilterMatrix A b θ)ᴴ ∧
        ∀ {ρ' : Fin r → ℝ} {θ' : Fin r → ℝ},
          (∀ k, 0 < ρ' k) → (∀ k, θ' k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) →
          Function.Injective θ' →
          gFilterCovarianceOp A b μ =
            gFilterMatrix A b θ' * Matrix.diagonal (Complex.ofReal ∘ ρ') *
              (gFilterMatrix A b θ')ᴴ →
          ∃! σ : Equiv.Perm (Fin r), (∀ k, θ' (σ k) = θ k) ∧ (∀ k, ρ' (σ k) = ρ k) := by
  obtain ⟨ρ, θ, hρ, hθ_mem, hθ_inj, hdecomp⟩ :=
    exists_cf_decomp_of_gFilterCovarianceOp hG μ hr hr_lt
  exact ⟨ρ, θ, hρ, hθ_mem, hθ_inj, hdecomp, fun hρ' hθ'_mem hθ'_inj hdecomp' ↦
    unique_cf_decomp hG hr_lt hρ hρ' hθ_mem hθ'_mem hθ_inj hθ'_inj (hdecomp.symm.trans hdecomp')⟩

/-- Pisarenko full-rank reduction: every positive semidefinite matrix $S \in
\mathbb{C}^{n \times n}$ satisfying the G-filter covariance subspace constraint (including the
full-rank case $\mathrm{rank}(S) = n$) admits a finite atomic representation with at most $n$
atoms. -/
theorem exists_cf_decomp_of_posSemidef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS_psd : S.PosSemidef)
    (hS_sub : IsGFilterCovarianceSubspace A b S) :
    ∃ (q : ℕ) (ρ : Fin q → ℝ) (θ : Fin q → ℝ),
      q ≤ n ∧ (∀ k, 0 < ρ k) ∧ (∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
        S = gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) *
          (gFilterMatrix A b θ)ᴴ := by
  have hr_le : S.rank ≤ n := by simpa using S.rank_le_card_width
  rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
  · obtain ⟨ρ, θ, hρ, hθ, _, hdecomp⟩ :=
      exists_cf_decomp_of_isGFilterCovarianceSubspace hG hS_psd hS_sub rfl hr_lt
    exact ⟨S.rank, ρ, θ, hr_le, hρ, hθ, hdecomp⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, ![], ![], le_rfl, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, Subsingleton.elim _ _⟩
    · have : NeZero n := ⟨hn.ne'⟩
      have hS_unit : IsUnit S :=
        Matrix.mulVec_injective_iff_isUnit.mp
          ((Matrix.rank_eq_card_iff_mulVec_injective S).mp (by simpa using hr_eq))
      have hS_pos : S.PosDef := hS_psd.posDef_iff_isUnit.mpr hS_unit
      let g₀ := gFilterFreqVec A b 0
      obtain ⟨ρ₀, hρ₀, hS₁_psd, hS₁_lt⟩ :=
        exists_pos_posSemidef_rank_lt_of_posDef hS_pos (hG.gFilterFreqVec_ne_zero 0)
      let S₁ := S - (ρ₀ : ℂ) • Matrix.vecMulVec g₀ (star g₀)
      have hS₁_sub : IsGFilterCovarianceSubspace A b S₁ := by
        refine ⟨hS₁_psd.isHermitian, ?_⟩
        let Pperp := 1 - rankOneProj b
        have hsub : S₁ - A * S₁ * Aᴴ =
            (S - A * S * Aᴴ) - (ρ₀ : ℂ) • (Matrix.vecMulVec g₀ (star g₀) -
              A * Matrix.vecMulVec g₀ (star g₀) * Aᴴ) := by
          dsimp [S₁]
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
          abel
        change Pperp * (S₁ - A * S₁ * Aᴴ) * Pperp = 0
        calc Pperp * (S₁ - A * S₁ * Aᴴ) * Pperp
            = Pperp * ((S - A * S * Aᴴ) - (ρ₀ : ℂ) • (Matrix.vecMulVec g₀ (star g₀) -
                A * Matrix.vecMulVec g₀ (star g₀) * Aᴴ)) * Pperp :=
              congrArg (fun M ↦ Pperp * M * Pperp) hsub
          _ = Pperp * (S - A * S * Aᴴ) * Pperp -
                (ρ₀ : ℂ) • (Pperp * (Matrix.vecMulVec g₀ (star g₀) -
                  A * Matrix.vecMulVec g₀ (star g₀) * Aᴴ) * Pperp) := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = 0 := by
                rw [hS_sub.2,
                  one_sub_rankOneProj_mul_gFilterFreqVec_sub_conj_mul_one_sub_rankOneProj
                    hG.isComplexSchurStable b 0, smul_zero, sub_zero]
      obtain ⟨ρ₁, θ₁, hρ₁, hθ₁, _, hdecomp₁⟩ :=
        exists_cf_decomp_of_isGFilterCovarianceSubspace hG hS₁_psd hS₁_sub rfl hS₁_lt
      refine ⟨S₁.rank + 1, Fin.cons ρ₀ ρ₁, Fin.cons 0 θ₁, Nat.succ_le_of_lt hS₁_lt, ?_, ?_, ?_⟩
      · exact Fin.cases hρ₀ hρ₁
      · exact Fin.cases ⟨le_rfl, by positivity⟩ hθ₁
      · rw [gFilterMatrix_mul_diagonal_mul_conjTranspose_eq_sum, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← gFilterMatrix_mul_diagonal_mul_conjTranspose_eq_sum, ← hdecomp₁]
        dsimp [S₁, g₀]; abel

end CaratheodoryFejerDecomposition

/-! ### 2. Eigenvector nullspace polynomial root characterization (`\eqref{rat_func_sym}`) -/

section NullspacePolynomialRoots

/-- Nonnegative rational/trigonometric nullspace evaluation
$d(e^{i\theta}, e^{-i\theta}) = G^*(e^{i\theta}) U_{\perp} U_{\perp}^* G(e^{i\theta})$ from
`\eqref{rat_func_sym}`. -/
def gFilterNullPolyEval {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (U_perp : Matrix (Fin n) (Fin m) ℂ) (θ : ℝ) : ℝ :=
  (star (gFilterFreqVec A b θ) ⬝ᵥ ((U_perp * U_perpᴴ) *ᵥ gFilterFreqVec A b θ)).re

/-- Definitional unfolding of `gFilterNullPolyEval`. -/
theorem gFilterNullPolyEval_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (U_perp : Matrix (Fin n) (Fin m) ℂ) (θ : ℝ) :
    gFilterNullPolyEval A b U_perp θ =
      (star (gFilterFreqVec A b θ) ⬝ᵥ ((U_perp * U_perpᴴ) *ᵥ gFilterFreqVec A b θ)).re := rfl

private lemma gFilterNullPolyEval_eq_normSq_dotProduct {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (U_perp : Matrix (Fin n) (Fin m) ℂ) (θ : ℝ) :
    gFilterNullPolyEval A b U_perp θ =
      (star (U_perpᴴ *ᵥ gFilterFreqVec A b θ) ⬝ᵥ (U_perpᴴ *ᵥ gFilterFreqVec A b θ)).re := by
  rw [gFilterNullPolyEval_def]
  congr 1
  simp only [dotProduct, Matrix.mul_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  have hL : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m,
      star (gFilterFreqVec A b θ i) * (U_perp i k * star (U_perp j k) * gFilterFreqVec A b θ j)) =
      ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        star (gFilterFreqVec A b θ i) *
          (U_perp i k * star (U_perp j k) * gFilterFreqVec A b θ j) := by
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm (f := fun j k ↦ star (gFilterFreqVec A b θ i) *
        (U_perp i k * star (U_perp j k) * gFilterFreqVec A b θ j))]
    rw [Finset.sum_comm (f := fun i k ↦ ∑ j : Fin n, star (gFilterFreqVec A b θ i) *
      (U_perp i k * star (U_perp j k) * gFilterFreqVec A b θ j))]
  rw [hL]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm (f := fun i j ↦ star (gFilterFreqVec A b θ i) *
    (U_perp i k * star (U_perp j k) * gFilterFreqVec A b θ j))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Nonnegativity $G^*(e^{i\theta}) U_{\perp} U_{\perp}^* G(e^{i\theta}) \ge 0$ for all
$\theta \in \mathbb{R}$. -/
theorem gFilterNullPolyEval_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (U_perp : Matrix (Fin n) (Fin m) ℂ) (θ : ℝ) :
    0 ≤ gFilterNullPolyEval A b U_perp θ := by
  rw [gFilterNullPolyEval_eq_normSq_dotProduct]
  exact star_dotProduct_self_re_nonneg _

/-- Exact frequency localization via the zero-eigenspace matrix $U_{\perp}$ (`\eqref{rat_func_sym}`,
Georgiou 2000 Prop. 2): if $S = \mathbf{G}(\boldsymbol{\theta}) \mathrm{diag}(\boldsymbol{\rho})
\mathbf{G}(\boldsymbol{\theta})^*$ with $r < n$, $\rho_k > 0$, and distinct frequencies
$\theta_k \in [0, 2\pi)$, and $U_{\perp} \in \mathbb{C}^{n \times (n - r)}$ is an isometry
($U_{\perp}^* U_{\perp} = I$) spanning $\ker(S)$ ($S U_{\perp} = 0$), then for any
$\vartheta \in [0, 2\pi)$, $G^*(e^{i\vartheta}) U_{\perp} U_{\perp}^* G(e^{i\vartheta}) = 0$ if and
only if $\vartheta \in \{\theta_1, \dots, \theta_r\}$. -/
theorem gFilterNullPolyEval_eq_zero_iff {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b) (hr : r < n)
    {ρ : Fin r → ℝ} (hρ : ∀ k, 0 < ρ k)
    {θ : Fin r → ℝ} (hθ_mem : ∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hθ_inj : Function.Injective θ)
    {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S = gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) *
      (gFilterMatrix A b θ)ᴴ)
    {U_perp : Matrix (Fin n) (Fin (n - r)) ℂ}
    (hU_iso : U_perpᴴ * U_perp = 1) (hU_null : S * U_perp = 0)
    {ϑ : ℝ} (hϑ_mem : ϑ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    gFilterNullPolyEval A b U_perp ϑ = 0 ↔ ϑ ∈ Set.range θ := by
  have hcol_null : ∀ k : Fin r, U_perpᴴ *ᵥ gFilterFreqVec A b (θ k) = 0 := by
    intro k
    let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (ρ i) : ℂ))
    let M : Matrix (Fin (n - r)) (Fin r) ℂ := U_perpᴴ * gFilterMatrix A b θ * D
    have hMM : M * Mᴴ = 0 := by
      have hUSU : U_perpᴴ * S * U_perp = 0 := by rw [Matrix.mul_assoc, hU_null, Matrix.mul_zero]
      rw [hS, ← diagonal_sqrt_mul_conjTranspose fun i ↦ (hρ i).le] at hUSU
      calc M * Mᴴ
          = U_perpᴴ * (gFilterMatrix A b θ * (D * Dᴴ) * (gFilterMatrix A b θ)ᴴ) * U_perp := by
              dsimp [M]; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
              simp only [Matrix.mul_assoc]
        _ = 0 := hUSU
    have hcolM : M *ᵥ Pi.single k 1 = 0 := by
      ext j
      have hjj : (M * Mᴴ) j j = 0 :=
        congrArg (fun N : Matrix (Fin (n - r)) (Fin (n - r)) ℂ ↦ N j j) hMM
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hjj
      have hre : ∑ i : Fin r, Complex.normSq (M j i) = 0 := by
        have h0 := congrArg Complex.re hjj
        simpa [Complex.normSq_apply, ← sq] using h0
      have hall :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (M j i)).mp hre
      have hjk : M j k = 0 := Complex.normSq_eq_zero.mp (hall k (Finset.mem_univ k))
      have hvec : (M *ᵥ Pi.single k 1) j = M j k := by
        simp [Matrix.mulVec_single]
      exact hvec.trans hjk
    have hs_ne : (Real.sqrt (ρ k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hρ k))
    have hscaled : (Real.sqrt (ρ k) : ℂ) • (U_perpᴴ *ᵥ gFilterFreqVec A b (θ k)) = 0 := by
      have h1 : M *ᵥ Pi.single k 1 =
          (Real.sqrt (ρ k) : ℂ) • (U_perpᴴ *ᵥ gFilterFreqVec A b (θ k)) := by
        have hpi : (Pi.single k (Real.sqrt (ρ k) : ℂ) : Fin r → ℂ) =
            Real.sqrt (ρ k) • Pi.single k 1 := by
          ext m; simp [Pi.single_apply, Complex.real_smul]
        calc M *ᵥ Pi.single k 1
            = (U_perpᴴ * gFilterMatrix A b θ) *ᵥ (D *ᵥ Pi.single k 1) :=
                mat_mul_mulVec _ _ _
          _ = (U_perpᴴ * gFilterMatrix A b θ) *ᵥ ((Real.sqrt (ρ k) : ℂ) • Pi.single k 1) := by
                dsimp [D]; rw [diagonal_mulVec_single, mul_one, hpi]
          _ = (Real.sqrt (ρ k) : ℂ) • ((U_perpᴴ * gFilterMatrix A b θ) *ᵥ Pi.single k 1) :=
                mulVec_smul _ _ _
          _ = (Real.sqrt (ρ k) : ℂ) • (U_perpᴴ *ᵥ gFilterFreqVec A b (θ k)) := by
                rw [mat_mul_mulVec, gFilterMatrix_mulVec_single]
      rwa [← h1]
    exact (smul_eq_zero.mp hscaled).resolve_left hs_ne
  rw [gFilterNullPolyEval_eq_normSq_dotProduct, star_dotProduct_self_re_eq_zero_iff]
  refine ⟨fun hϑ0 ↦ ?_, ?_⟩
  · by_contra hnot
    let θ_ext : Fin (r + 1) → ℝ := Fin.snoc θ ϑ
    have hθ_ext_inj := injective_snoc_Ico hθ_inj hnot
    have hθ_ext_mem := mem_Ico_snoc hθ_mem hϑ_mem
    have hθ_ext_null : ∀ a : Fin (r + 1), U_perpᴴ *ᵥ gFilterFreqVec A b (θ_ext a) = 0 :=
      fun a ↦ a.lastCases (by simpa [θ_ext] using hϑ0)
        (fun a₀ ↦ by simpa [θ_ext] using hcol_null a₀)
    let B : Matrix (Fin n) (Fin (r + 1) ⊕ Fin (n - r)) ℂ :=
      Matrix.fromCols (gFilterMatrix A b θ_ext) U_perp
    have hB_not_inj : ¬ Function.Injective B.mulVec := by
      intro hinj
      have hcard := (Matrix.rank_eq_card_iff_mulVec_injective B).mpr hinj
      have hle : B.rank ≤ Fintype.card (Fin n) := B.rank_le_card_height
      rw [hcard, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hle
      omega
    have hker_ne : LinearMap.ker B.mulVecLin ≠ ⊥ := fun hbot ↦
      hB_not_inj (LinearMap.ker_eq_bot.mp hbot)
    obtain ⟨v, hv_mem, hv_ne⟩ :=
      Submodule.ne_bot_iff (LinearMap.ker B.mulVecLin) |>.mp hker_ne
    have hv0 : B *ᵥ v = 0 := LinearMap.mem_ker.mp hv_mem
    let c : Fin (r + 1) → ℂ := v ∘ Sum.inl
    let d : Fin (n - r) → ℂ := v ∘ Sum.inr
    have hsplit : gFilterMatrix A b θ_ext *ᵥ c + U_perp *ᵥ d = 0 := by
      simpa [B, c, d, fromCols_mulVec] using hv0
    have hUc : U_perpᴴ *ᵥ (gFilterMatrix A b θ_ext *ᵥ c) = 0 := by
      rw [gFilterMatrix_mulVec]
      change U_perpᴴ.mulVecLin (∑ a : Fin (r + 1), c a • gFilterFreqVec A b (θ_ext a)) = 0
      rw [map_sum U_perpᴴ.mulVecLin]
      exact Finset.sum_eq_zero fun a _ ↦ by
        change U_perpᴴ *ᵥ (c a • gFilterFreqVec A b (θ_ext a)) = 0
        rw [mulVec_smul, hθ_ext_null a, smul_zero]
    have hd0 : d = 0 := by
      have hU := congrArg (U_perpᴴ *ᵥ ·) hsplit
      rw [mulVec_add, hUc, zero_add, ← mat_mul_mulVec, hU_iso, one_mulVec, mulVec_zero] at hU
      exact hU
    have hc0 : c = 0 := by
      rw [hd0, mulVec_zero, add_zero] at hsplit
      exact mulVec_injective_gFilterMatrix hG (Nat.succ_le_of_lt hr) hθ_ext_inj hθ_ext_mem
        (hsplit.trans (mulVec_zero _).symm)
    apply hv_ne
    ext x
    rcases x with a | j
    · exact congrFun hc0 a
    · exact congrFun hd0 j
  · rintro ⟨k, rfl⟩
    exact hcol_null k

/-- Minimum characterization of the spectral line frequencies (`\eqref{rat_func_sym}`, Georgiou
2000 Prop. 2): when $0 < r < n$, the distinct frequencies $\{\theta_1, \dots, \theta_r\}$ are
precisely the global points of minimum of the nonnegative nullspace function
$d(e^{i\theta}, e^{-i\theta}) = G^*(e^{i\theta}) U_{\perp} U_{\perp}^* G(e^{i\theta})$ on
$[0, 2\pi)$. -/
theorem isMinOn_gFilterNullPolyEval_iff {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    (hr0 : 0 < r) (hr : r < n)
    {ρ : Fin r → ℝ} (hρ : ∀ k, 0 < ρ k)
    {θ : Fin r → ℝ} (hθ_mem : ∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hθ_inj : Function.Injective θ)
    {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S = gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) *
      (gFilterMatrix A b θ)ᴴ)
    {U_perp : Matrix (Fin n) (Fin (n - r)) ℂ}
    (hU_iso : U_perpᴴ * U_perp = 1) (hU_null : S * U_perp = 0)
    {ϑ : ℝ} (hϑ_mem : ϑ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    IsMinOn (gFilterNullPolyEval A b U_perp) (Set.Ico (0 : ℝ) (2 * Real.pi)) ϑ ↔
      ϑ ∈ Set.range θ := by
  have hiff := gFilterNullPolyEval_eq_zero_iff hG hr hρ hθ_mem hθ_inj hS hU_iso hU_null hϑ_mem
  refine ⟨fun hmin ↦ hiff.mp ?_, fun hmem ↦ ?_⟩
  · let k₀ : Fin r := ⟨0, hr0⟩
    have h0 : gFilterNullPolyEval A b U_perp (θ k₀) = 0 :=
      (gFilterNullPolyEval_eq_zero_iff hG hr hρ hθ_mem hθ_inj hS hU_iso hU_null
        (hθ_mem k₀)).mpr ⟨k₀, rfl⟩
    have hle : gFilterNullPolyEval A b U_perp ϑ ≤ gFilterNullPolyEval A b U_perp (θ k₀) :=
      hmin (hθ_mem k₀)
    linarith [gFilterNullPolyEval_nonneg A b U_perp ϑ]
  · intro x _
    rw [hiff.mpr hmem]
    exact gFilterNullPolyEval_nonneg A b U_perp x

/-- Existence of an orthonormal nullspace basis matrix $U_{\perp} \in \mathbb{C}^{n \times (n - r)}$
($U_{\perp}^* U_{\perp} = I$ and $S U_{\perp} = 0$) for any Carathéodory--Fejér-type covariance
matrix $S = \mathbf{G}(\boldsymbol{\theta}) \mathrm{diag}(\boldsymbol{\rho})
\mathbf{G}(\boldsymbol{\theta})^*$ with $r < n$. -/
theorem exists_isometry_nullspace_of_cf_decomp {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b) (hr : r < n)
    (ρ : Fin r → ℝ) {θ : Fin r → ℝ}
    (hθ_mem : ∀ k, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hθ_inj : Function.Injective θ)
    {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S = gFilterMatrix A b θ * Matrix.diagonal (Complex.ofReal ∘ ρ) *
      (gFilterMatrix A b θ)ᴴ) :
    ∃ U_perp : Matrix (Fin n) (Fin (n - r)) ℂ,
      U_perpᴴ * U_perp = 1 ∧ S * U_perp = 0 := by
  let v : Fin r → EuclideanSpace ℂ (Fin n) := fun k ↦ WithLp.toLp 2 (gFilterFreqVec A b (θ k))
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : gFilterMatrix A b θ *ᵥ c = 0 := by
      rw [gFilterMatrix_mulVec]
      ext i
      have hi := congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x.ofLp i) hc
      simpa [v] using hi
    exact congrFun
      (mulVec_injective_gFilterMatrix hG hr.le hθ_inj hθ_mem (hvec.trans (mulVec_zero _).symm))
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ (Set.range v)
  have hW_dim : Module.finrank ℂ W = r := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hW_orth_dim : Module.finrank ℂ Wᗮ = n - r := by
    have htot := Submodule.finrank_add_finrank_orthogonal W
    rw [hW_dim, finrank_euclideanSpace_fin] at htot
    omega
  let e : Fin (n - r) ≃ Fin (Module.finrank ℂ Wᗮ) := finCongr hW_orth_dim.symm
  let b_orth := stdOrthonormalBasis ℂ Wᗮ
  let U_perp : Matrix (Fin n) (Fin (n - r)) ℂ := Matrix.of fun i j ↦ (b_orth (e j)).1.ofLp i
  refine ⟨U_perp, ?_, ?_⟩
  · ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U_perp]
    have hinner : inner ℂ (b_orth (e j₁)).1 (b_orth (e j₂)).1 =
        ∑ i : Fin n, star ((b_orth (e j₁)).1.ofLp i) * (b_orth (e j₂)).1.ofLp i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
    have hsub : inner ℂ (b_orth (e j₁)).1 (b_orth (e j₂)).1 =
        inner ℂ (b_orth (e j₁)) (b_orth (e j₂)) := rfl
    have horth := orthonormal_iff_ite.mp b_orth.orthonormal (e j₁) (e j₂)
    change _ = (1 : Matrix (Fin (n - r)) (Fin (n - r)) ℂ) j₁ j₂
    rw [← hinner, hsub, horth, Matrix.one_apply]
    simp [e.injective.eq_iff]
  · have hGU : (gFilterMatrix A b θ)ᴴ * U_perp = 0 := by
      ext k j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gFilterMatrix_apply,
        Matrix.of_apply, Matrix.zero_apply, U_perp]
      have hmemW : v k ∈ W := Submodule.subset_span ⟨k, rfl⟩
      have hinner : inner ℂ (v k) (b_orth (e j)).1 =
          ∑ i : Fin n, star (gFilterFreqVec A b (θ k) i) * (b_orth (e j)).1.ofLp i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
      rw [← hinner]
      exact Submodule.inner_right_of_mem_orthogonal hmemW (b_orth (e j)).2
    rw [hS, Matrix.mul_assoc, hGU, Matrix.mul_zero]

end NullspacePolynomialRoots

end Papers.arxiv_2601_18279
