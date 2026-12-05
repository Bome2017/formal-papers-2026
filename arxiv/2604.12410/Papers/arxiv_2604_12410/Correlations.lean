module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Urbanowski, "Notes on some
   inequalities, resulting uncertainty relations and correlations", arXiv:2604.12410 (v3),
   https://arxiv.org/abs/2604.12410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12410.ProductUncertainty

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Quantum Correlations, Pearson Coefficients, Correlation Matrices, and Elliptic Bounds

This module formalizes Section 6 and Figures 1–2 of Krzysztof Urbanowski, *Notes on some
inequalities, resulting uncertainty relations and correlations* (`arXiv:2604.12410v3`),
under standard Lean axioms.

## Main declarations

- **Covariance & Pearson**: `complexCovariance_eq_complexExpectation_deviationOp`,
  `quantumPearson_eq_zero_of_isUncorrelatedIn`, `rs_uncertainty_two_iff_quantumPearson_le_one`,
  `quantumPearson_self_commutator_zero`, `exists_quantumPearson_zero_pos_stdDev`.
- **Two-dimensional space**: `not_isUncorrelatedIn_of_finrank_eq_two` (**Theorem 1**),
  `complexCovariance_ne_zero_of_finrank_eq_two_of_not_eigenvector`,
  `isABEntangled_of_finrank_eq_two_of_not_eigenvector` (**Corollary 1**),
  `exists_finrank_two_noncomm_isABEntangled`.
- **Pearson uncertainty relations**: `rs_uncertainty_{three,four,fin}_pearson`,
  `buzano_rs_uncertainty_three_pearson`, `weak_buzano_rs_uncertainty_three_pearson`
  (plus $r_{12} = 1$ substitutions), `lupu_schwarz_rs_uncertainty_three_pearson`,
  `weak_lupu_schwarz_rs_uncertainty_three_pearson`, and their `iff` equivalences.
- **Correlation determinants**: `det_corrMatrix2_{nonneg,le_one,eq_one_iff}`,
  `det_corrMatrix2_nonneg_iff_rs_uncertainty_two`, `det_corrMatrix3_{nonneg,le_one,eq_one_iff}`.
- **Theorem 2, Corollary 2 & elliptic region**:
  `det_corrMatrix3_eq_neg_sq_of_quantumPearson_eq_one`,
  `quantumPearson_eq_of_quantumPearson_eq_one` (**Theorem 2**),
  `quantumPearson_eq_of_isIntelligentState`, `quantumPearson_sum_sq_le_one_of_uncorrelated`,
  `corrMatrix3_det_nonneg_iff_sq_sub_mul_le`, `quantumPearson_sub_mul_abs_le`,
  `quantumPearson_sub_mul_abs_le_sqrt_one_sub_sq`, `sqrt_one_sub_sq_antitone`,
  `quantumPearson_diagonal_collapse`, `quantumPearson_eq_one_of_eq_one_right` (**Corollary 2**),
  `isIntelligentState_trans`, `exists_noncomm_three_intelligent_witness`.

## Source correspondence

- `urba-16-06-2025-1c4.tex` (`arXiv:2604.12410v3`), Section 6:
  - `\label{C}`: `complexCovariance_eq_complexExpectation_deviationOp`.
  - **Theorem 1** & **Corollary 1**: `not_isUncorrelatedIn_of_finrank_eq_two`,
    `isABEntangled_of_finrank_eq_two_of_not_eigenvector`,
    `complexCovariance_ne_zero_of_finrank_eq_two_of_not_eigenvector`, witness on `QubitSpace 1`.
  - `\label{r1}`, `\label{r-2}`, `\label{r1-RS}`, `\label{RS3r}`, `\label{RS4r}`,
    `\label{B1ar}`, `\label{B2ar}`, `\label{Lu1ar}`: Pearson basics &
    multi-observable inequalities.
  - `\label{R2}`, `\label{R3}`: `det_corrMatrix2_*`, `det_corrMatrix3_*`.
  - `\label{R3r=1}`, `\label{R3r=1-sol}`, **Theorem 2**, `\label{r-A1A2=0}`:
    `quantumPearson_eq_of_quantumPearson_eq_one` & uncorrelated bounds.
  - Figs 1–2 & **Corollary 2**: elliptic bounds, diagonal
    collapse, `quantumPearson_eq_one_of_eq_one_right`, `isIntelligentState_trans`, witness.
  - Prose claim after Theorem 2 on $(A_1 A_2 A_3)$-entanglement: see
    `Papers/arxiv_2604_12410/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_12410

open scoped InnerProductSpace Matrix
open QuantumInformation

section PearsonFundamentals

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a symmetric operator $A$, the complex quantum covariance equals the complex expectation of
$\delta_\phi A\,\delta_\phi B$:
$\mathcal{C}_\phi(A, B) = \langle \phi, \delta_\phi A\,\delta_\phi B\,\phi \rangle$. -/
theorem complexCovariance_eq_complexExpectation_deviationOp
    {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (φ : H) :
    complexCovariance A B φ =
      complexExpectation (deviationOp A φ ∘ₗ deviationOp B φ) φ := by
  rw [complexCovariance_apply, complexExpectation_apply, LinearMap.comp_apply]
  exact isSymmetric_deviationOp hA φ φ (deviationOp B φ φ)

/-- If observables $A$ and $B$ are fully uncorrelated in state $\phi$, then
$r_\phi(A, B) = 0$. -/
theorem quantumPearson_eq_zero_of_isUncorrelatedIn
    {A B : H →ₗ[ℂ] H} {φ : H} (h : IsUncorrelatedIn A B φ) : quantumPearson A B φ = 0 := by
  have hC : complexCovariance A B φ = 0 := ((isUncorrelatedIn_iff A B φ).mp h).2.2
  rw [quantumPearson_apply, hC, norm_zero, zero_div]

/-- When $\Delta_\phi A_1 > 0$ and $\Delta_\phi A_2 > 0$, the two-observable Robertson–Schrödinger
uncertainty relation is equivalent to $r_\phi(A_1, A_2) \le 1$. -/
theorem rs_uncertainty_two_iff_quantumPearson_le_one
    {A₁ A₂ : H →ₗ[ℂ] H} {φ : H} (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) :
    ‖complexCovariance A₁ A₂ φ‖ ≤ stdDev A₁ φ * stdDev A₂ φ ↔
      quantumPearson A₁ A₂ φ ≤ 1 := by
  rw [quantumPearson_apply, div_le_one (mul_pos h₁ h₂)]

/-- For any observable $A$ and state $\phi$ with $\Delta_\phi A > 0$, the self-correlation
coefficient is $1$ even though the self-commutator $[A, A]$ vanishes. -/
theorem quantumPearson_self_commutator_zero {A : H →ₗ[ℂ] H} {φ : H} (hA : 0 < stdDev A φ) :
    quantumPearson A A φ = 1 ∧ commutatorOp A A = 0 :=
  ⟨quantumPearson_self hA, commutatorOp_self A⟩

private noncomputable def witnessMat1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0

private noncomputable def witnessMat3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun | 0, 2 => 1 | 1, 1 => 1 | 2, 0 => 1 | _, _ => 0

private lemma witnessMat1_isHermitian : witnessMat1.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMat1]

private lemma witnessMat3_isHermitian : witnessMat3.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMat3]

/-- Concrete three-dimensional witness on `EuclideanSpace ℂ (Fin 3)` exhibiting two symmetric
non-commuting observables $A_1, A_3$ and two distinct normalized states $\phi \ne \psi$ such that
$\Delta_\phi A_1 > 0$, $\Delta_\phi A_3 > 0$, and $r_\phi(A_1, A_3) = 0$, while
$r_\psi(A_1, A_3) > 0$. -/
theorem exists_quantumPearson_zero_pos_stdDev :
    ∃ (A₁ A₃ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
      (φ ψ : EuclideanSpace ℂ (Fin 3)),
      A₁.IsSymmetric ∧ A₃.IsSymmetric ∧ commutatorOp A₁ A₃ ≠ 0 ∧
        IsNormalizedState φ ∧ IsNormalizedState ψ ∧ φ ≠ ψ ∧
        0 < stdDev A₁ φ ∧ 0 < stdDev A₃ φ ∧
        quantumPearson A₁ A₃ φ = 0 ∧ 0 < quantumPearson A₁ A₃ ψ := by
  let A₁ := witnessMat1.toEuclideanLin
  let A₃ := witnessMat3.toEuclideanLin
  let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  let φ : EuclideanSpace ℂ (Fin 3) := e0
  let ψ : EuclideanSpace ℂ (Fin 3) := (3 / 5 : ℂ) • e0 + (4 / 5 : ℂ) • e1
  have hA₁ : A₁.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr witnessMat1_isHermitian
  have hA₃ : A₃.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr witnessMat3_isHermitian
  have hA₁e0 : A₁ e0 = e1 := by
    ext i; fin_cases i <;> simp [A₁, e0, e1, witnessMat1, Matrix.toLpLin_apply] <;> rfl
  have hA₁e1 : A₁ e1 = e0 := by
    ext i; fin_cases i <;> simp [A₁, e0, e1, witnessMat1, Matrix.toLpLin_apply] <;> rfl
  have hA₁e2 : A₁ e2 = 0 := by
    ext i; fin_cases i <;> simp [A₁, e2, witnessMat1, Matrix.toLpLin_apply] <;> rfl
  have hA₃e0 : A₃ e0 = e2 := by
    ext i; fin_cases i <;> simp [A₃, e0, e2, witnessMat3, Matrix.toLpLin_apply] <;> rfl
  have hA₃e1 : A₃ e1 = e1 := by
    ext i; fin_cases i <;> simp [A₃, e1, witnessMat3, Matrix.toLpLin_apply] <;> rfl
  have he00 : ⟪e0, e0⟫_ℂ = 1 := by simp [e0]
  have he11 : ⟪e1, e1⟫_ℂ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he02 : ⟪e0, e2⟫_ℂ = 0 := by simp [e0, e2, EuclideanSpace.inner_single_left]
  have he12 : ⟪e1, e2⟫_ℂ = 0 := by simp [e1, e2, EuclideanSpace.inner_single_left]
  have hφ : IsNormalizedState φ := by simp [isNormalizedState_iff, φ, e0]
  have hψ : IsNormalizedState ψ := by
    rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
    simp only [ψ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      map_div₀, map_ofNat, he00, he01, he10, he11]; norm_num
  have hne : φ ≠ ψ := fun h ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v.ofLp 1) h
    simp [φ, ψ, e0, e1] at h1; norm_num at h1
  have hcomm : commutatorOp A₁ A₃ ≠ 0 := fun h ↦ by
    have hv := congr_arg (fun T ↦ (T e0).ofLp 1) h
    simp [commutatorOp_apply, hA₃e0, hA₁e2, hA₁e0, hA₃e1, e1] at hv
  have hd1φ : deviationOp A₁ φ φ = e1 := by
    rw [deviationOp_apply, expectationValue_apply]
    change A₁ e0 - ((⟪e0, A₁ e0⟫_ℂ).re : ℂ) • e0 = e1; rw [hA₁e0, he01]; simp
  have hd3φ : deviationOp A₃ φ φ = e2 := by
    rw [deviationOp_apply, expectationValue_apply]
    change A₃ e0 - ((⟪e0, A₃ e0⟫_ℂ).re : ℂ) • e0 = e2; rw [hA₃e0, he02]; simp
  have hs1φ : 0 < stdDev A₁ φ := by simp [stdDev_apply, hd1φ, e1]
  have hs3φ : 0 < stdDev A₃ φ := by simp [stdDev_apply, hd3φ, e2]
  have hrφ : quantumPearson A₁ A₃ φ = 0 := by
    rw [quantumPearson_eq_zero_iff hs1φ hs3φ, complexCovariance_apply, hd1φ, hd3φ, he12]
  have hA₁ψ : A₁ ψ = (4 / 5 : ℂ) • e0 + (3 / 5 : ℂ) • e1 := by
    simp only [ψ, map_add, map_smul, hA₁e0, hA₁e1]; abel
  have hA₃ψ : A₃ ψ = (4 / 5 : ℂ) • e1 + (3 / 5 : ℂ) • e2 := by
    simp only [ψ, map_add, map_smul, hA₃e0, hA₃e1]; abel
  have hexp1ψ : (expectationValue A₁ ψ : ℂ) = 24 / 25 := by
    rw [coe_expectationValue_of_isSymmetric hA₁ ψ, hA₁ψ]
    simp only [ψ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      map_div₀, map_ofNat, he00, he01, he10, he11]; norm_num
  have hexp3ψ : (expectationValue A₃ ψ : ℂ) = 16 / 25 := by
    rw [coe_expectationValue_of_isSymmetric hA₃ ψ, hA₃ψ]
    simp only [ψ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      map_div₀, map_ofNat, he01, he02, he11, he12]; norm_num
  have hcexp13ψ : complexExpectation (A₁ ∘ₗ A₃) ψ = 12 / 25 := by
    rw [complexExpectation_apply, LinearMap.comp_apply, hA₃ψ, map_add, map_smul, map_smul,
      hA₁e1, hA₁e2, smul_zero, add_zero]
    simp only [ψ, inner_add_left, inner_smul_left, inner_smul_right, map_div₀, map_ofNat,
      he00, he10]; norm_num
  have hnormψ : 0 < ‖complexCovariance A₁ A₃ ψ‖ := by
    rw [complexCovariance_eq_complexExpectation_comp_sub hψ hA₁ hA₃, hcexp13ψ, hexp1ψ, hexp3ψ]
    norm_num
  have hrψ : 0 < quantumPearson A₁ A₃ ψ := by
    rw [quantumPearson_apply]
    exact div_pos hnormψ (lt_of_lt_of_le hnormψ (rs_uncertainty_two A₁ A₃ ψ))
  exact ⟨A₁, A₃, φ, ψ, hA₁, hA₃, hcomm, hφ, hψ, hne, hs1φ, hs3φ, hrφ, hrψ⟩

end PearsonFundamentals

section TwoDimensionalSpace

/-- **Theorem 1**: in a two-dimensional complex inner product space ($\dim_{\mathbb{C}} H = 2$),
no normalized state $\phi$ can render a pair of symmetric observables $A, B$ fully uncorrelated
(`IsUncorrelatedIn A B φ`). -/
theorem not_isUncorrelatedIn_of_finrank_eq_two
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hdim : Module.finrank ℂ H = 2) {A B : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ¬ IsUncorrelatedIn A B φ := by
  intro hunc
  obtain ⟨hnotA, hnotB, hC⟩ := (isUncorrelatedIn_iff A B φ).mp hunc
  let u : H := deviationOp A φ φ
  let v : H := deviationOp B φ φ
  have hu : u ≠ 0 := fun h0 ↦
    hnotA ⟨_, sub_eq_zero.mp (by simpa only [u, deviationOp_apply] using h0)⟩
  have hv : v ≠ 0 := fun h0 ↦
    hnotB ⟨_, sub_eq_zero.mp (by simpa only [v, deviationOp_apply] using h0)⟩
  have huv : ⟪u, v⟫_ℂ = 0 := by simpa only [u, v, complexCovariance_apply] using hC
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have huu : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  have hli : LinearIndependent ℂ ![u, v] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hsum : c 0 • u + c 1 • v = 0 := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hc
    have hc0 : c 0 = 0 := (mul_eq_zero.mp <| by
      simpa only [inner_add_right, inner_smul_right, huv, mul_zero, add_zero,
        inner_zero_right] using congr_arg (fun w ↦ ⟪u, w⟫_ℂ) hsum).resolve_right huu
    have hc1 : c 1 = 0 := (mul_eq_zero.mp <| by
      simpa only [inner_add_right, inner_smul_right, hvu, mul_zero, zero_add,
        inner_zero_right] using congr_arg (fun w ↦ ⟪v, w⟫_ℂ) hsum).resolve_right hvv
    fin_cases i <;> assumption
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  have htop : Submodule.span ℂ (Set.range ![u, v]) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hli |>.trans (Fintype.card_fin 2)).trans hdim.symm)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (htop.symm ▸ Submodule.mem_top : φ ∈ Submodule.span ℂ (Set.range ![u, v]))
  have hlin : φ = c 0 • u + c 1 • v := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hc.symm
  have huφ : ⟪u, φ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_self_deviationOp_eq_zero hφ hA, map_zero]
  have hvφ : ⟪v, φ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_self_deviationOp_eq_zero hφ hB, map_zero]
  have hc0 : c 0 = 0 := (mul_eq_zero.mp <| by
    simpa only [huφ, inner_add_right, inner_smul_right, huv, mul_zero, add_zero] using
      (congr_arg (fun w ↦ ⟪u, w⟫_ℂ) hlin).symm).resolve_right huu
  have hc1 : c 1 = 0 := (mul_eq_zero.mp <| by
    simpa only [hvφ, inner_add_right, inner_smul_right, hvu, mul_zero, zero_add] using
      (congr_arg (fun w ↦ ⟪v, w⟫_ℂ) hlin).symm).resolve_right hvv
  rw [hc0, hc1, zero_smul, zero_smul, add_zero] at hlin; exact hφ.ne_zero hlin

/-- **Corollary 1** (covariance form): in a two-dimensional complex inner product space, any
normalized state $\phi$ that is not an eigenvector of either symmetric observable $A$ or $B$ has
nonzero complex quantum covariance $\mathcal{C}_\phi(A, B) \ne 0$. -/
theorem complexCovariance_ne_zero_of_finrank_eq_two_of_not_eigenvector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hdim : Module.finrank ℂ H = 2) {A B : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hnotA : ¬ ∃ μ : ℂ, A φ = μ • φ) (hnotB : ¬ ∃ μ : ℂ, B φ = μ • φ) :
    complexCovariance A B φ ≠ 0 := fun hC ↦
  not_isUncorrelatedIn_of_finrank_eq_two hdim hφ hA hB
    ((isUncorrelatedIn_iff A B φ).mpr ⟨hnotA, hnotB, hC⟩)

/-- **Corollary 1** (entanglement form): in a two-dimensional complex inner product space, every
normalized state $\phi$ that is not an eigenstate of either symmetric observable $A$ or $B$ is
$(AB)$-entangled. -/
theorem isABEntangled_of_finrank_eq_two_of_not_eigenvector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hdim : Module.finrank ℂ H = 2) {A B : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hnotA : ¬ ∃ μ : ℂ, A φ = μ • φ) (hnotB : ¬ ∃ μ : ℂ, B φ = μ • φ) :
    IsABEntangled A B φ :=
  (isABEntangled_iff A B φ).mpr
    (complexCovariance_ne_zero_of_finrank_eq_two_of_not_eigenvector
      hdim hφ hA hB hnotA hnotB)

/-- Non-vacuity witness for Theorem 1 and Corollary 1 on `QubitSpace 1`: `pauliXOp 0` and
`pauliZOp 0` do not commute and are $(AB)$-entangled in the normalized non-eigenstate
$\frac{3}{5}|0\rangle + \frac{4}{5}|1\rangle$. -/
theorem exists_finrank_two_noncomm_isABEntangled :
    ∃ φ : QubitSpace 1,
      IsNormalizedState φ ∧
        (pauliXOp (0 : Fin 1)).IsSymmetric ∧ (pauliZOp (0 : Fin 1)).IsSymmetric ∧
        commutatorOp (pauliXOp (0 : Fin 1)) (pauliZOp (0 : Fin 1)) ≠ 0 ∧
        (¬ ∃ μ : ℂ, pauliXOp (0 : Fin 1) φ = μ • φ) ∧
        (¬ ∃ μ : ℂ, pauliZOp (0 : Fin 1) φ = μ • φ) ∧
        IsABEntangled (pauliXOp (0 : Fin 1)) (pauliZOp (0 : Fin 1)) φ := by
  let x0 : Fin 1 → Bool := fun _ ↦ false
  let x1 : Fin 1 → Bool := bitFlip (0 : Fin 1) x0
  have hx01 : x0 ≠ x1 := (bitFlip_ne_self 0 x0).symm
  have hflip1 : bitFlip (0 : Fin 1) x1 = x0 := bitFlip_bitFlip 0 x0
  let φ : QubitSpace 1 := (3 / 5 : ℂ) • ket x0 + (4 / 5 : ℂ) • ket x1
  have h00 : ⟪ket x0, ket x0⟫_ℂ = 1 := inner_ket_self x0
  have h11 : ⟪ket x1, ket x1⟫_ℂ = 1 := inner_ket_self x1
  have h01 : ⟪ket x0, ket x1⟫_ℂ = 0 := inner_ket_of_ne hx01
  have h10 : ⟪ket x1, ket x0⟫_ℂ = 0 := inner_ket_of_ne hx01.symm
  have hφ : IsNormalizedState φ := by
    rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
    simp only [φ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      map_div₀, map_ofNat, h00, h01, h10, h11]; norm_num
  have hXsymm : (pauliXOp (0 : Fin 1)).IsSymmetric := isSymmetric_pauliXOp 0
  have hZsymm : (pauliZOp (0 : Fin 1)).IsSymmetric := isSymmetric_pauliZOp 0
  have hZ0 : pauliZOp (0 : Fin 1) (ket x0) = ket x0 := by
    rw [pauliZOp_ket, show x0 0 = false from rfl, bitSpin_false, Complex.ofReal_one, one_smul]
  have hZ1 : pauliZOp (0 : Fin 1) (ket x1) = -ket x1 := by
    rw [pauliZOp_ket, show x1 0 = true from bitFlip_same 0 x0, bitSpin_true,
      Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  have hcomm : commutatorOp (pauliXOp (0 : Fin 1)) (pauliZOp (0 : Fin 1)) ≠ 0 := fun h ↦ by
    have hv := congr_arg (fun T ↦ ⟪ket x1, T (ket x0)⟫_ℂ) h
    rw [commutatorOp_apply, hZ0, pauliXOp_ket, show bitFlip 0 x0 = x1 from rfl, hZ1,
      inner_sub_right, inner_neg_right, h11, LinearMap.zero_apply, inner_zero_right] at hv
    norm_num at hv
  have hnotX : ¬ ∃ μ : ℂ, pauliXOp (0 : Fin 1) φ = μ • φ := by
    rintro ⟨μ, hμ⟩
    have hXφ : pauliXOp (0 : Fin 1) φ = (3 / 5 : ℂ) • ket x1 + (4 / 5 : ℂ) • ket x0 := by
      simp only [φ, map_add, map_smul, pauliXOp_ket, hflip1]; rfl
    have e0 := congr_arg (fun w ↦ ⟪ket x0, w⟫_ℂ) (hXφ.symm.trans hμ)
    have e1 := congr_arg (fun w ↦ ⟪ket x1, w⟫_ℂ) (hXφ.symm.trans hμ)
    simp only [φ, inner_add_right, inner_smul_right, h00, h01, h10, h11] at e0 e1
    have hsq : (4 / 5 : ℂ) ^ 2 = (3 / 5 : ℂ) ^ 2 := by
      linear_combination (4 / 5 : ℂ) * e0 - (3 / 5 : ℂ) * e1
    norm_num at hsq
  have hnotZ : ¬ ∃ μ : ℂ, pauliZOp (0 : Fin 1) φ = μ • φ := by
    rintro ⟨μ, hμ⟩
    have hZφ : pauliZOp (0 : Fin 1) φ = (3 / 5 : ℂ) • ket x0 - (4 / 5 : ℂ) • ket x1 := by
      simp only [φ, map_add, map_smul, hZ0, hZ1, smul_neg, sub_eq_add_neg]
    have e0 := congr_arg (fun w ↦ ⟪ket x0, w⟫_ℂ) (hZφ.symm.trans hμ)
    have e1 := congr_arg (fun w ↦ ⟪ket x1, w⟫_ℂ) (hZφ.symm.trans hμ)
    simp only [φ, inner_sub_right, inner_add_right, inner_smul_right, h00, h01, h10, h11] at e0 e1
    have h2 : (2 : ℂ) = 0 := by linear_combination (5 / 3 : ℂ) * e0 - (5 / 4 : ℂ) * e1
    norm_num at h2
  have hdim : Module.finrank ℂ (QubitSpace 1) = 2 :=
    singleQubitSpaceEquiv.toLinearEquiv.finrank_eq.trans
      (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 2))
  exact ⟨φ, hφ, hXsymm, hZsymm, hcomm, hnotX, hnotZ,
    isABEntangled_of_finrank_eq_two_of_not_eigenvector hdim hφ hXsymm hZsymm hnotX hnotZ⟩

end TwoDimensionalSpace

section PearsonUncertaintyRelations

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Equivalence between the three-observable Robertson–Schrödinger uncertainty relation
(`\label{RS3}`) and its Pearson-coefficient form $r_\phi(A_1, A_2) r_\phi(A_2, A_3)
r_\phi(A_1, A_3) \le 1$ (`\label{RS3r}`). -/
theorem rs_uncertainty_three_iff_pearson {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    (‖complexCovariance A₁ A₂ φ‖ * ‖complexCovariance A₂ A₃ φ‖ *
        ‖complexCovariance A₁ A₃ φ‖ ≤
      stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2) ↔
      quantumPearson A₁ A₂ φ * quantumPearson A₂ A₃ φ *
        quantumPearson A₁ A₃ φ ≤ 1 := by
  rw [← div_le_one (by positivity)]
  simp only [quantumPearson_apply]; field_simp [h₁.ne', h₂.ne', h₃.ne']

/-- Three-observable Robertson–Schrödinger uncertainty relation in Pearson-coefficient form
(`\label{RS3r}`). -/
theorem rs_uncertainty_three_pearson {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    quantumPearson A₁ A₂ φ * quantumPearson A₂ A₃ φ * quantumPearson A₁ A₃ φ ≤ 1 :=
  (rs_uncertainty_three_iff_pearson h₁ h₂ h₃).mp (rs_uncertainty_three A₁ A₂ A₃ φ)

/-- Equivalence between the four-observable Robertson–Schrödinger uncertainty relation
(`\label{RS4}`) and its Pearson-coefficient form (`\label{RS4r}`). -/
theorem rs_uncertainty_four_iff_pearson {A₁ A₂ A₃ A₄ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ)
    (h₃ : 0 < stdDev A₃ φ) (h₄ : 0 < stdDev A₄ φ) :
    (‖complexCovariance A₁ A₂ φ‖ * ‖complexCovariance A₁ A₃ φ‖ *
        ‖complexCovariance A₁ A₄ φ‖ * ‖complexCovariance A₂ A₃ φ‖ *
        ‖complexCovariance A₂ A₄ φ‖ * ‖complexCovariance A₃ A₄ φ‖ ≤
      stdDev A₁ φ ^ 3 * stdDev A₂ φ ^ 3 * stdDev A₃ φ ^ 3 * stdDev A₄ φ ^ 3) ↔
      quantumPearson A₁ A₂ φ * quantumPearson A₁ A₃ φ *
        quantumPearson A₁ A₄ φ * quantumPearson A₂ A₃ φ *
        quantumPearson A₂ A₄ φ * quantumPearson A₃ A₄ φ ≤ 1 := by
  rw [← div_le_one (by positivity)]
  simp only [quantumPearson_apply]; field_simp [h₁.ne', h₂.ne', h₃.ne', h₄.ne']

/-- Four-observable Robertson–Schrödinger uncertainty relation in Pearson-coefficient form
(`\label{RS4r}`). -/
theorem rs_uncertainty_four_pearson {A₁ A₂ A₃ A₄ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ)
    (h₃ : 0 < stdDev A₃ φ) (h₄ : 0 < stdDev A₄ φ) :
    quantumPearson A₁ A₂ φ * quantumPearson A₁ A₃ φ *
      quantumPearson A₁ A₄ φ * quantumPearson A₂ A₃ φ *
      quantumPearson A₂ A₄ φ * quantumPearson A₃ A₄ φ ≤ 1 :=
  (rs_uncertainty_four_iff_pearson h₁ h₂ h₃ h₄).mp (rs_uncertainty_four A₁ A₂ A₃ A₄ φ)

private lemma prod_Ioi_mul_eq_prod_pow {n : ℕ} (a : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i * a j)) = ∏ i : Fin n, a i ^ (n - 1) := by
  have hright :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a j) = ∏ i : Fin n, a i ^ (Finset.Iio i).card := by
    have hite : ∀ i : Fin n,
        (∏ j ∈ Finset.Ioi i, a j) = ∏ j : Fin n, if i < j then a j else 1 := fun i ↦ by
      rw [← Finset.prod_filter]; congr 1; ext j; simp
    simp_rw [hite]; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (∏ i : Fin n, if i < j then a j else 1) = ∏ _i ∈ Finset.Iio j, a j := by
      rw [← Finset.prod_filter]; congr 1; ext i; simp
    rw [hj, Finset.prod_const]
  simp_rw [Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl (fun i _ ↦ Finset.prod_const _), hright, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add, ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦
      lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)),
    show Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i from by ext x; simp [ne_comm],
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- Equivalence between the general $n$-observable Robertson–Schrödinger product uncertainty
relation and its Pearson-coefficient form $\prod_{i < j} r_\phi(A_i, A_j) \le 1$. -/
theorem rs_uncertainty_fin_iff_pearson {n : ℕ} (A : Fin n → H →ₗ[ℂ] H) (φ : H)
    (h : ∀ i : Fin n, 0 < stdDev (A i) φ) :
    ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖complexCovariance (A i) (A j) φ‖) ≤
      ∏ i : Fin n, stdDev (A i) φ ^ (n - 1)) ↔
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, quantumPearson (A i) (A j) φ) ≤ 1 := by
  have hprod : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, quantumPearson (A i) (A j) φ) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖complexCovariance (A i) (A j) φ‖) /
        (∏ i : Fin n, stdDev (A i) φ ^ (n - 1)) := by
    simp only [quantumPearson_apply, Finset.prod_div_distrib]
    rw [prod_Ioi_mul_eq_prod_pow (fun i ↦ stdDev (A i) φ)]
  rw [hprod, div_le_one (Finset.prod_pos fun i _ ↦ pow_pos (h i) _)]

/-- General $n$-observable Robertson–Schrödinger product uncertainty relation in
Pearson-coefficient form: $\prod_{i < j} r_\phi(A_i, A_j) \le 1$. -/
theorem rs_uncertainty_fin_pearson {n : ℕ} (A : Fin n → H →ₗ[ℂ] H) (φ : H)
    (h : ∀ i : Fin n, 0 < stdDev (A i) φ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, quantumPearson (A i) (A j) φ) ≤ 1 :=
  (rs_uncertainty_fin_iff_pearson A φ h).mp (rs_uncertainty_fin A φ)

/-- Equivalence between the Buzano-type three-observable Robertson–Schrödinger uncertainty
relation (`\label{B1a}`) and its Pearson-coefficient form
$2 r_\phi(A_1, A_3) r_\phi(A_2, A_3) \le 1 + r_\phi(A_1, A_2)$ (`\label{B1ar}`). -/
theorem buzano_rs_uncertainty_three_iff_pearson {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    (2 * ‖complexCovariance A₁ A₃ φ * complexCovariance A₃ A₂ φ‖ ≤
      (stdDev A₁ φ * stdDev A₂ φ + ‖complexCovariance A₁ A₂ φ‖) * stdDev A₃ φ ^ 2) ↔
      2 * (quantumPearson A₁ A₃ φ * quantumPearson A₂ A₃ φ) ≤
        1 + quantumPearson A₁ A₂ φ := by
  rw [← div_le_div_iff_of_pos_right (by positivity)]
  simp only [quantumPearson_apply, norm_mul, norm_complexCovariance_comm A₃ A₂ φ]
  field_simp [h₁.ne', h₂.ne', h₃.ne']

/-- Buzano-type three-observable Robertson–Schrödinger uncertainty relation in
Pearson-coefficient form (`\label{B1ar}`):
$2 r_\phi(A_1, A_3) r_\phi(A_2, A_3) \le 1 + r_\phi(A_1, A_2)$. -/
theorem buzano_rs_uncertainty_three_pearson {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    2 * (quantumPearson A₁ A₃ φ * quantumPearson A₂ A₃ φ) ≤ 1 + quantumPearson A₁ A₂ φ :=
  (buzano_rs_uncertainty_three_iff_pearson h₁ h₂ h₃).mp (buzano_rs_uncertainty_three A₁ A₂ A₃ φ)

/-- Equivalence between the weakened Buzano-type three-observable uncertainty relation
(`\label{B2a}`) and its Pearson-coefficient form $r_\phi(A_1, A_3) r_\phi(A_2, A_3) \le 1$
(`\label{B2ar}`). -/
theorem weak_buzano_rs_uncertainty_three_iff_pearson {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    (‖complexCovariance A₁ A₃ φ * complexCovariance A₃ A₂ φ‖ ≤
      stdDev A₁ φ * stdDev A₂ φ * stdDev A₃ φ ^ 2) ↔
      quantumPearson A₁ A₃ φ * quantumPearson A₂ A₃ φ ≤ 1 := by
  rw [← div_le_one (by positivity)]
  simp only [quantumPearson_apply, norm_mul, norm_complexCovariance_comm A₃ A₂ φ]
  field_simp [h₁.ne', h₂.ne', h₃.ne']

/-- Weakened Buzano-type three-observable uncertainty relation in Pearson-coefficient form
(`\label{B2ar}`): $r_\phi(A_1, A_3) r_\phi(A_2, A_3) \le 1$. -/
theorem weak_buzano_rs_uncertainty_three_pearson {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    quantumPearson A₁ A₃ φ * quantumPearson A₂ A₃ φ ≤ 1 :=
  (weak_buzano_rs_uncertainty_three_iff_pearson h₁ h₂ h₃).mp
    (weak_buzano_rs_uncertainty_three A₁ A₂ A₃ φ)

/-- Substituting $r_\phi(A_1, A_2) = 1$ into `\label{B1ar}` yields `\label{B2ar}`. -/
theorem weak_buzano_rs_uncertainty_three_pearson_of_buzano_eq_one
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (hr₁₂ : quantumPearson A₁ A₂ φ = 1) :
    quantumPearson A₁ A₃ φ * quantumPearson A₂ A₃ φ ≤ 1 := by
  have hb := buzano_rs_uncertainty_three_pearson (A₃ := A₃) h₁ h₂ h₃
  rw [hr₁₂] at hb; linarith

/-- Substituting $r_\phi(A_1, A_2) = 1$ into `\label{RS3r}` also yields `\label{B2ar}`. -/
theorem weak_buzano_rs_uncertainty_three_pearson_of_rs_three_eq_one
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (hr₁₂ : quantumPearson A₁ A₂ φ = 1) :
    quantumPearson A₁ A₃ φ * quantumPearson A₂ A₃ φ ≤ 1 := by
  have hrs := rs_uncertainty_three_pearson (A₃ := A₃) h₁ h₂ h₃
  rw [hr₁₂, one_mul] at hrs; linarith

/-- Equivalence between the Lupu–Schwarz three-observable Robertson–Schrödinger uncertainty
relation (`\label{Lu1a}`) and its Pearson-coefficient form (`\label{Lu1ar}`):
$r_{12}^2 + r_{13}^2 + r_{23}^2 \le 1 + 2 r_{12} r_{13} r_{23}$. -/
theorem lupu_schwarz_rs_uncertainty_three_iff_pearson {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    (stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 +
        stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 +
        stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2 -
        2 * ‖complexCovariance A₁ A₂ φ * complexCovariance A₂ A₃ φ *
          complexCovariance A₁ A₃ φ‖ ≤
      stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2) ↔
      quantumPearson A₁ A₂ φ ^ 2 + quantumPearson A₁ A₃ φ ^ 2 +
        quantumPearson A₂ A₃ φ ^ 2 ≤
        1 + 2 * (quantumPearson A₁ A₂ φ * quantumPearson A₁ A₃ φ *
          quantumPearson A₂ A₃ φ) := by
  have hden : 0 < stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2 := by positivity
  simp only [quantumPearson_apply, norm_mul, norm_complexCovariance_comm A₃ A₁ φ]
  constructor <;> intro h
  · rw [← mul_le_mul_iff_right₀ hden]; field_simp [h₁.ne', h₂.ne', h₃.ne']; linarith
  · rw [← mul_le_mul_iff_right₀ hden] at h; field_simp [h₁.ne', h₂.ne', h₃.ne'] at h; linarith

/-- Lupu–Schwarz three-observable Robertson–Schrödinger uncertainty relation in
Pearson-coefficient form (`\label{Lu1ar}`):
$r_\phi(A_1, A_2)^2 + r_\phi(A_1, A_3)^2 + r_\phi(A_2, A_3)^2 \le
1 + 2 r_\phi(A_1, A_2) r_\phi(A_1, A_3) r_\phi(A_2, A_3)$. -/
theorem lupu_schwarz_rs_uncertainty_three_pearson {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    quantumPearson A₁ A₂ φ ^ 2 + quantumPearson A₁ A₃ φ ^ 2 +
      quantumPearson A₂ A₃ φ ^ 2 ≤
      1 + 2 * (quantumPearson A₁ A₂ φ * quantumPearson A₁ A₃ φ *
        quantumPearson A₂ A₃ φ) :=
  (lupu_schwarz_rs_uncertainty_three_iff_pearson h₁ h₂ h₃).mp
    (lupu_schwarz_rs_uncertainty_three A₁ A₂ A₃ φ)

/-- Equivalence between the weakened Lupu–Schwarz three-observable uncertainty relation
(`\label{Lu2a}`) and the Pearson-coefficient sum-of-squares bound
$r_\phi(A_2, A_3)^2 + r_\phi(A_3, A_1)^2 + r_\phi(A_1, A_2)^2 \le 3$. -/
theorem weak_lupu_schwarz_rs_uncertainty_three_iff_pearson
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    ((1 / 3 : ℝ) *
        (stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 +
          stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 +
          stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2) ≤
      stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2) ↔
      quantumPearson A₂ A₃ φ ^ 2 + quantumPearson A₃ A₁ φ ^ 2 +
        quantumPearson A₁ A₂ φ ^ 2 ≤ 3 := by
  have hden : 0 < stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2 := by positivity
  simp only [quantumPearson_apply]
  constructor <;> intro h
  · rw [← mul_le_mul_iff_right₀ hden]; field_simp [h₁.ne', h₂.ne', h₃.ne']; linarith
  · rw [← mul_le_mul_iff_right₀ hden] at h; field_simp [h₁.ne', h₂.ne', h₃.ne'] at h; linarith

/-- Weakened Lupu–Schwarz three-observable uncertainty relation in Pearson-coefficient form:
$r_\phi(A_2, A_3)^2 + r_\phi(A_3, A_1)^2 + r_\phi(A_1, A_2)^2 \le 3$. -/
theorem weak_lupu_schwarz_rs_uncertainty_three_pearson {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    quantumPearson A₂ A₃ φ ^ 2 + quantumPearson A₃ A₁ φ ^ 2 +
      quantumPearson A₁ A₂ φ ^ 2 ≤ 3 :=
  (weak_lupu_schwarz_rs_uncertainty_three_iff_pearson h₁ h₂ h₃).mp
    (weak_lupu_schwarz_rs_uncertainty_three A₁ A₂ A₃ φ)

end PearsonUncertaintyRelations

section CorrelationDeterminants

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma one_sub_quantumPearson_sq_nonneg {A B : H →ₗ[ℂ] H} {φ : H}
    (hA : 0 < stdDev A φ) (hB : 0 < stdDev B φ) : 0 ≤ 1 - quantumPearson A B φ ^ 2 := by
  have := quantumPearson_le_one hA hB; have := quantumPearson_nonneg A B φ; nlinarith

/-- Nonnegativity of the $2 \times 2$ correlation matrix determinant (`\label{R2}`):
$\det \mathbf{C}_{M(2)} \ge 0$ whenever $\Delta_\phi A_1 > 0$ and $\Delta_\phi A_2 > 0$. -/
theorem det_corrMatrix2_nonneg {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) : 0 ≤ (corrMatrix2 A₁ A₂ φ).det := by
  rw [det_corrMatrix2]; exact one_sub_quantumPearson_sq_nonneg h₁ h₂

/-- Upper bound on the $2 \times 2$ correlation matrix determinant:
$\det \mathbf{C}_{M(2)} \le 1$. -/
theorem det_corrMatrix2_le_one (A₁ A₂ : H →ₗ[ℂ] H) (φ : H) : (corrMatrix2 A₁ A₂ φ).det ≤ 1 := by
  rw [det_corrMatrix2]; linarith [sq_nonneg (quantumPearson A₁ A₂ φ)]

/-- $\det \mathbf{C}_{M(2)} = 1$ if and only if $r_\phi(A_1, A_2) = 0$. -/
theorem det_corrMatrix2_eq_one_iff (A₁ A₂ : H →ₗ[ℂ] H) (φ : H) :
    (corrMatrix2 A₁ A₂ φ).det = 1 ↔ quantumPearson A₁ A₂ φ = 0 := by
  rw [det_corrMatrix2, sub_eq_self, sq_eq_zero_iff]

/-- When $\Delta_\phi A_1 > 0$ and $\Delta_\phi A_2 > 0$, $\det \mathbf{C}_{M(2)} = 1$ if and only
if $\mathcal{C}_\phi(A_1, A_2) = 0$. -/
theorem det_corrMatrix2_eq_one_iff_complexCovariance_eq_zero {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) :
    (corrMatrix2 A₁ A₂ φ).det = 1 ↔ complexCovariance A₁ A₂ φ = 0 := by
  rw [det_corrMatrix2_eq_one_iff, quantumPearson_eq_zero_iff h₁ h₂]

/-- Nonnegativity of $\det \mathbf{C}_{M(2)}$ is equivalent to $r_\phi(A_1, A_2) \le 1$. -/
theorem det_corrMatrix2_nonneg_iff_quantumPearson_le_one (A₁ A₂ : H →ₗ[ℂ] H) (φ : H) :
    0 ≤ (corrMatrix2 A₁ A₂ φ).det ↔ quantumPearson A₁ A₂ φ ≤ 1 := by
  rw [det_corrMatrix2, sub_nonneg, sq_le_one_iff_abs_le_one,
    abs_of_nonneg (quantumPearson_nonneg A₁ A₂ φ)]

/-- Equivalence (`\label{R2}`) between $\det \mathbf{C}_{M(2)} \ge 0$ and the two-observable
Robertson–Schrödinger uncertainty relation when $\Delta_\phi A_1, \Delta_\phi A_2 > 0$. -/
theorem det_corrMatrix2_nonneg_iff_rs_uncertainty_two {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) :
    0 ≤ (corrMatrix2 A₁ A₂ φ).det ↔
      ‖complexCovariance A₁ A₂ φ‖ ≤ stdDev A₁ φ * stdDev A₂ φ := by
  rw [det_corrMatrix2_nonneg_iff_quantumPearson_le_one,
    rs_uncertainty_two_iff_quantumPearson_le_one h₁ h₂]

/-- Nonnegativity of the $3 \times 3$ correlation matrix determinant (`\label{R3}`), derived from
the Pearson-form Lupu–Schwarz uncertainty relation (`\label{Lu1ar}`). -/
theorem det_corrMatrix3_nonneg {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    0 ≤ (corrMatrix3 A₁ A₂ A₃ φ).det := by
  rw [det_corrMatrix3]; linarith [lupu_schwarz_rs_uncertainty_three_pearson (A₃ := A₃) h₁ h₂ h₃]

private lemma sum_sq_le_three_mul_one_sub_det_corrMatrix3
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    quantumPearson A₁ A₂ φ ^ 2 + quantumPearson A₁ A₃ φ ^ 2 + quantumPearson A₂ A₃ φ ^ 2 ≤
      3 * (1 - (corrMatrix3 A₁ A₂ A₃ φ).det) := by
  have hid : 3 * (1 - (corrMatrix3 A₁ A₂ A₃ φ).det) =
      (quantumPearson A₁ A₃ φ ^ 2 * (1 - quantumPearson A₂ A₃ φ ^ 2) +
        quantumPearson A₂ A₃ φ ^ 2 +
        (quantumPearson A₁ A₂ φ - quantumPearson A₁ A₃ φ * quantumPearson A₂ A₃ φ) ^ 2) +
      (quantumPearson A₁ A₂ φ ^ 2 * (1 - quantumPearson A₁ A₃ φ ^ 2) +
        quantumPearson A₁ A₃ φ ^ 2 +
        (quantumPearson A₂ A₃ φ - quantumPearson A₁ A₂ φ * quantumPearson A₁ A₃ φ) ^ 2) +
      (quantumPearson A₂ A₃ φ ^ 2 * (1 - quantumPearson A₁ A₂ φ ^ 2) +
        quantumPearson A₁ A₂ φ ^ 2 +
        (quantumPearson A₁ A₃ φ - quantumPearson A₂ A₃ φ * quantumPearson A₁ A₂ φ) ^ 2) := by
    rw [det_corrMatrix3]; ring
  have ha : 0 ≤ quantumPearson A₁ A₃ φ ^ 2 * (1 - quantumPearson A₂ A₃ φ ^ 2) :=
    mul_nonneg (sq_nonneg _) (one_sub_quantumPearson_sq_nonneg h₂ h₃)
  have hb : 0 ≤ quantumPearson A₁ A₂ φ ^ 2 * (1 - quantumPearson A₁ A₃ φ ^ 2) :=
    mul_nonneg (sq_nonneg _) (one_sub_quantumPearson_sq_nonneg h₁ h₃)
  have hc : 0 ≤ quantumPearson A₂ A₃ φ ^ 2 * (1 - quantumPearson A₁ A₂ φ ^ 2) :=
    mul_nonneg (sq_nonneg _) (one_sub_quantumPearson_sq_nonneg h₁ h₂)
  linarith [hid,
    sq_nonneg (quantumPearson A₁ A₂ φ - quantumPearson A₁ A₃ φ * quantumPearson A₂ A₃ φ),
    sq_nonneg (quantumPearson A₂ A₃ φ - quantumPearson A₁ A₂ φ * quantumPearson A₁ A₃ φ),
    sq_nonneg (quantumPearson A₁ A₃ φ - quantumPearson A₂ A₃ φ * quantumPearson A₁ A₂ φ)]

/-- Upper bound $\det \mathbf{C}_{M(3)} \le 1$ when $\Delta_\phi A_i > 0$ for $i = 1, 2, 3$. -/
theorem det_corrMatrix3_le_one {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    (corrMatrix3 A₁ A₂ A₃ φ).det ≤ 1 := by
  linarith [sum_sq_le_three_mul_one_sub_det_corrMatrix3 (A₃ := A₃) h₁ h₂ h₃,
    sq_nonneg (quantumPearson A₁ A₂ φ), sq_nonneg (quantumPearson A₁ A₃ φ),
    sq_nonneg (quantumPearson A₂ A₃ φ)]

/-- Characterization of $\det \mathbf{C}_{M(3)} = 1$: for observables with positive standard
deviations, $\det \mathbf{C}_{M(3)} = 1$ if and only if all three pairwise Pearson coefficients
vanish. -/
theorem det_corrMatrix3_eq_one_iff {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    (corrMatrix3 A₁ A₂ A₃ φ).det = 1 ↔
      quantumPearson A₁ A₂ φ = 0 ∧
        quantumPearson A₁ A₃ φ = 0 ∧ quantumPearson A₂ A₃ φ = 0 := by
  constructor
  · intro hdet
    have hle := sum_sq_le_three_mul_one_sub_det_corrMatrix3 (A₃ := A₃) h₁ h₂ h₃
    rw [hdet, sub_self, mul_zero] at hle
    have h12 := sq_nonneg (quantumPearson A₁ A₂ φ)
    have h13 := sq_nonneg (quantumPearson A₁ A₃ φ)
    have h23 := sq_nonneg (quantumPearson A₂ A₃ φ)
    exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
      sq_eq_zero_iff.mp (by linarith)⟩
  · rintro ⟨hr12, hr13, hr23⟩
    rw [det_corrMatrix3, hr12, hr13, hr23]; norm_num

/-- Covariance characterization of $\det \mathbf{C}_{M(3)} = 1$: when $\Delta_\phi A_i > 0$,
$\det \mathbf{C}_{M(3)} = 1$ if and only if all three pairwise complex covariances vanish. -/
theorem det_corrMatrix3_eq_one_iff_complexCovariance_eq_zero
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    (corrMatrix3 A₁ A₂ A₃ φ).det = 1 ↔
      complexCovariance A₁ A₂ φ = 0 ∧
        complexCovariance A₁ A₃ φ = 0 ∧ complexCovariance A₂ A₃ φ = 0 := by
  rw [det_corrMatrix3_eq_one_iff h₁ h₂ h₃, quantumPearson_eq_zero_iff h₁ h₂,
    quantumPearson_eq_zero_iff h₁ h₃, quantumPearson_eq_zero_iff h₂ h₃]

end CorrelationDeterminants

section Theorem2Corollary2AndEllipticRegion

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Specialization `\label{R3r=1}` of $\det \mathbf{C}_{M(3)}$ when $r_\phi(A_1, A_2) = 1$:
$\det \mathbf{C}_{M(3)} = -(r_\phi(A_1, A_3) - r_\phi(A_2, A_3))^2$. -/
theorem det_corrMatrix3_eq_neg_sq_of_quantumPearson_eq_one
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H} (hr : quantumPearson A₁ A₂ φ = 1) :
    (corrMatrix3 A₁ A₂ A₃ φ).det = -(quantumPearson A₁ A₃ φ - quantumPearson A₂ A₃ φ) ^ 2 := by
  rw [det_corrMatrix3, hr]; ring

/-- **Theorem 2** (`\label{R3r=1-sol}`): if $r_\phi(A_1, A_2) = 1$ and $\Delta_\phi A_i > 0$ for
$i = 1, 2, 3$, then $r_\phi(A_1, A_3) = r_\phi(A_2, A_3)$. -/
theorem quantumPearson_eq_of_quantumPearson_eq_one
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (hr : quantumPearson A₁ A₂ φ = 1) :
    quantumPearson A₁ A₃ φ = quantumPearson A₂ A₃ φ := by
  have hnonneg := det_corrMatrix3_nonneg (A₃ := A₃) h₁ h₂ h₃
  rw [det_corrMatrix3_eq_neg_sq_of_quantumPearson_eq_one hr] at hnonneg
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Companion to Theorem 2 formulated directly with `IsIntelligentState A₁ A₂ φ`. -/
theorem quantumPearson_eq_of_isIntelligentState
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (hint : IsIntelligentState A₁ A₂ φ) :
    quantumPearson A₁ A₃ φ = quantumPearson A₂ A₃ φ :=
  quantumPearson_eq_of_quantumPearson_eq_one h₁ h₂ h₃ <| by
    rw [quantumPearson_apply, rs_uncertainty_two_eq_of_isIntelligentState hint,
      div_self (ne_of_gt (mul_pos h₁ h₂))]

/-- Uncorrelated-pair spherical bound (`\label{r-A1A2=0}`): if $\mathcal{C}_\phi(A_1, A_2) = 0$
and $\Delta_\phi A_i > 0$ for $i = 1, 2, 3$, then
$r_\phi(A_1, A_3)^2 + r_\phi(A_2, A_3)^2 \le 1$. -/
theorem quantumPearson_sum_sq_le_one_of_uncorrelated
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (hc : complexCovariance A₁ A₂ φ = 0) :
    quantumPearson A₁ A₃ φ ^ 2 + quantumPearson A₂ A₃ φ ^ 2 ≤ 1 := by
  have hnonneg := det_corrMatrix3_nonneg (A₃ := A₃) h₁ h₂ h₃
  rw [det_corrMatrix3, (quantumPearson_eq_zero_iff h₁ h₂).mpr hc] at hnonneg; linarith

/-- Reduction of the $3 \times 3$ correlation determinant to the $2 \times 2$ correlation
determinant when $r_\phi(A_1, A_2) = 0$ and $r_\phi(A_1, A_3) = 0$. -/
theorem det_corrMatrix3_eq_det_corrMatrix2_of_eq_zero
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (hr₁₂ : quantumPearson A₁ A₂ φ = 0) (hr₁₃ : quantumPearson A₁ A₃ φ = 0) :
    (corrMatrix3 A₁ A₂ A₃ φ).det = (corrMatrix2 A₂ A₃ φ).det := by
  rw [det_corrMatrix3, det_corrMatrix2, hr₁₂, hr₁₃]; ring

/-- When $\mathcal{C}_\phi(A_1, A_2) = 0$ and $\mathcal{C}_\phi(A_1, A_3) = 0$, the bound
`\label{r-A1A2=0}` reduces to the two-observable bound $r_\phi(A_2, A_3)^2 \le 1$. -/
theorem quantumPearson_sq_le_one_of_two_uncorrelated
    {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (hc₁₂ : complexCovariance A₁ A₂ φ = 0) (hc₁₃ : complexCovariance A₁ A₃ φ = 0) :
    quantumPearson A₂ A₃ φ ^ 2 ≤ 1 := by
  have hsum := quantumPearson_sum_sq_le_one_of_uncorrelated (A₃ := A₃) h₁ h₂ h₃ hc₁₂
  rw [(quantumPearson_eq_zero_iff h₁ h₃).mpr hc₁₃] at hsum; linarith

/-- Elliptic-region algebraic characterization (Figures 1–2):
$1 + 2 r x y - r^2 - x^2 - y^2 \ge 0$ if and only if $(y - r x)^2 \le (1 - r^2)(1 - x^2)$. -/
theorem corrMatrix3_det_nonneg_iff_sq_sub_mul_le (r x y : ℝ) :
    0 ≤ 1 + 2 * r * x * y - r ^ 2 - x ^ 2 - y ^ 2 ↔
      (y - r * x) ^ 2 ≤ (1 - r ^ 2) * (1 - x ^ 2) := by
  rw [show 1 + 2 * r * x * y - r ^ 2 - x ^ 2 - y ^ 2 =
    (1 - r ^ 2) * (1 - x ^ 2) - (y - r * x) ^ 2 by ring, sub_nonneg]

/-- Elliptic-region bound for Figures 1–2:
$|r_\phi(A_1, A_3) - r_\phi(A_1, A_2) r_\phi(A_2, A_3)| \le
\sqrt{(1 - r_\phi(A_1, A_2)^2)(1 - r_\phi(A_2, A_3)^2)}$. -/
theorem quantumPearson_sub_mul_abs_le {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    |quantumPearson A₁ A₃ φ - quantumPearson A₁ A₂ φ * quantumPearson A₂ A₃ φ| ≤
      Real.sqrt ((1 - quantumPearson A₁ A₂ φ ^ 2) * (1 - quantumPearson A₂ A₃ φ ^ 2)) := by
  have hnonneg := det_corrMatrix3_nonneg (A₃ := A₃) h₁ h₂ h₃
  rw [det_corrMatrix3] at hnonneg; rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((corrMatrix3_det_nonneg_iff_sq_sub_mul_le _ _ _).mp (by linarith))

/-- Strip-width bound for Figures 1–2:
$|r_\phi(A_1, A_3) - r_\phi(A_1, A_2) r_\phi(A_2, A_3)| \le
\sqrt{1 - r_\phi(A_1, A_2)^2}$. -/
theorem quantumPearson_sub_mul_abs_le_sqrt_one_sub_sq {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ) :
    |quantumPearson A₁ A₃ φ - quantumPearson A₁ A₂ φ * quantumPearson A₂ A₃ φ| ≤
      Real.sqrt (1 - quantumPearson A₁ A₂ φ ^ 2) := by
  have hle12 := one_sub_quantumPearson_sq_nonneg h₁ h₂
  have hle23 : 1 - quantumPearson A₂ A₃ φ ^ 2 ≤ 1 := by
    linarith [sq_nonneg (quantumPearson A₂ A₃ φ)]
  exact (quantumPearson_sub_mul_abs_le h₁ h₂ h₃).trans (Real.sqrt_le_sqrt (by nlinarith))

/-- Monotone narrowing of the strip half-width $r \mapsto \sqrt{1 - r^2}$ on $[0, 1]$ as
$r_\phi(A_1, A_2)$ increases toward $1$ (Figures 1–2). -/
theorem sqrt_one_sub_sq_antitone :
    AntitoneOn (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) (Set.Icc 0 1) := fun _ hr _ hs _ ↦
  Real.sqrt_le_sqrt (by nlinarith [hr.1, hr.2, hs.1, hs.2])

/-- Diagonal collapse characterization: $|r_{13} - r_{23}| \le 0$ iff $r_{13} = r_{23}$. -/
theorem quantumPearson_abs_sub_le_zero_iff {A₁ A₂ A₃ : H →ₗ[ℂ] H} (φ : H) :
    |quantumPearson A₁ A₃ φ - quantumPearson A₂ A₃ φ| ≤ 0 ↔
      quantumPearson A₁ A₃ φ = quantumPearson A₂ A₃ φ := by
  rw [abs_nonpos_iff, sub_eq_zero]

/-- Diagonal collapse at $r_\phi(A_1, A_2) = 1$ (Figure 2(f)): the elliptic region collapses to
$|r_\phi(A_1, A_3) - r_\phi(A_2, A_3)| \le 0$, equivalently
$r_\phi(A_1, A_3) = r_\phi(A_2, A_3)$. -/
theorem quantumPearson_diagonal_collapse {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (hr : quantumPearson A₁ A₂ φ = 1) :
    |quantumPearson A₁ A₃ φ - quantumPearson A₂ A₃ φ| ≤ 0 ∧
      (|quantumPearson A₁ A₃ φ - quantumPearson A₂ A₃ φ| ≤ 0 ↔
        quantumPearson A₁ A₃ φ = quantumPearson A₂ A₃ φ) := by
  have hbound := quantumPearson_sub_mul_abs_le_sqrt_one_sub_sq (A₃ := A₃) h₁ h₂ h₃
  rw [hr, one_mul, one_pow, sub_self, Real.sqrt_zero] at hbound
  exact ⟨hbound, quantumPearson_abs_sub_le_zero_iff φ⟩

/-- **Corollary 2** (Pearson form): if $\Delta_\phi A_i > 0$ for $i = 1, 2, 3$ and
$r_\phi(A_1, A_2) = 1$ and $r_\phi(A_2, A_3) = 1$, then $r_\phi(A_1, A_3) = 1$. -/
theorem quantumPearson_eq_one_of_eq_one_right {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (hr₁₂ : quantumPearson A₁ A₂ φ = 1) (hr₂₃ : quantumPearson A₂ A₃ φ = 1) :
    quantumPearson A₁ A₃ φ = 1 :=
  (quantumPearson_eq_of_quantumPearson_eq_one h₁ h₂ h₃ hr₁₂).trans hr₂₃

/-- Transitivity of intelligent states: if $\phi$ is intelligent for $(A_1, A_2)$ and for
$(A_2, A_3)$, then it is intelligent for $(A_1, A_3)$. -/
theorem isIntelligentState_trans {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁₂ : IsIntelligentState A₁ A₂ φ) (h₂₃ : IsIntelligentState A₂ A₃ φ) :
    IsIntelligentState A₁ A₃ φ := by
  obtain ⟨z₁, hz₁⟩ := (isIntelligentState_iff A₁ A₂ φ).mp h₁₂
  obtain ⟨z₂, hz₂⟩ := (isIntelligentState_iff A₂ A₃ φ).mp h₂₃
  exact (isIntelligentState_iff A₁ A₃ φ).mpr ⟨z₁ * z₂, by rw [hz₁, hz₂, smul_smul]⟩

/-- **Corollary 2** (intelligent-state form in a normed inner product space): if
$\Delta_\phi A_i > 0$ for $i = 1, 2, 3$ and $r_\phi(A_1, A_2) = r_\phi(A_2, A_3) = 1$, then
$\phi$ is an intelligent state for $(A_1, A_3)$. -/
theorem isIntelligentState_of_quantumPearson_eq_one_right
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {A₁ A₂ A₃ : H' →ₗ[ℂ] H'} {φ : H'}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (hr₁₂ : quantumPearson A₁ A₂ φ = 1) (hr₂₃ : quantumPearson A₂ A₃ φ = 1) :
    IsIntelligentState A₁ A₃ φ :=
  (quantumPearson_eq_one_iff_isIntelligentState h₁ h₃).mp
    (quantumPearson_eq_one_of_eq_one_right h₁ h₂ h₃ hr₁₂ hr₂₃)

/-- Joint non-vacuity witness for Theorem 2 and Corollary 2 on `QubitSpace 1`: in the normalized
state $\phi = |0\rangle$, the three pairwise non-commuting symmetric observables
$A_1 = X_0$, $A_2 = Y_0$, $A_3 = X_0 + Y_0$ satisfy $\Delta_\phi A_i > 0$,
$r_\phi(A_1, A_2) = r_\phi(A_2, A_3) = r_\phi(A_1, A_3) = 1$, and
`IsABCEntangled A₁ A₂ A₃ φ`. -/
theorem exists_noncomm_three_intelligent_witness :
    ∃ (φ : QubitSpace 1) (A₁ A₂ A₃ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1),
      IsNormalizedState φ ∧ A₁.IsSymmetric ∧ A₂.IsSymmetric ∧ A₃.IsSymmetric ∧
        commutatorOp A₁ A₂ ≠ 0 ∧ commutatorOp A₂ A₃ ≠ 0 ∧ commutatorOp A₁ A₃ ≠ 0 ∧
        0 < stdDev A₁ φ ∧ 0 < stdDev A₂ φ ∧ 0 < stdDev A₃ φ ∧
        quantumPearson A₁ A₂ φ = 1 ∧ quantumPearson A₂ A₃ φ = 1 ∧
        quantumPearson A₁ A₃ φ = 1 ∧ IsABCEntangled A₁ A₂ A₃ φ := by
  let x0 : Fin 1 → Bool := fun _ ↦ false
  let x1 : Fin 1 → Bool := bitFlip (0 : Fin 1) x0
  let φ : QubitSpace 1 := ket x0
  let A₁ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliXOp (0 : Fin 1)
  let A₂ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := pauliYOp (0 : Fin 1)
  let A₃ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 := A₁ + A₂
  have hφ := isNormalizedState_ket x0
  have hA₁ := isSymmetric_pauliXOp (0 : Fin 1)
  have hA₂ := isSymmetric_pauliYOp (0 : Fin 1)
  have hA₃ := hA₁.add hA₂
  have hcomm12 : commutatorOp A₁ A₂ ≠ 0 := fun h ↦ by
    have hv := congr_arg (fun T ↦ ⟪φ, T φ⟫_ℂ) h
    have hZ0 : pauliZOp (0 : Fin 1) φ = φ := by
      rw [pauliZOp_ket, show x0 0 = false from rfl, bitSpin_false, Complex.ofReal_one, one_smul]
    rw [show commutatorOp A₁ A₂ = ((2 : ℂ) * Complex.I) • pauliZOp 0 from
        commutatorOp_pauliXOp_pauliYOp_same 0, LinearMap.smul_apply, hZ0, inner_smul_right,
      inner_ket_self, mul_one, LinearMap.zero_apply, inner_zero_right] at hv
    norm_num [Complex.ext_iff] at hv
  have hcomm23 : commutatorOp A₂ A₃ ≠ 0 := fun h ↦ hcomm12 <| by
    rw [show A₃ = A₁ + A₂ from rfl, commutatorOp_add_right, commutatorOp_self, add_zero,
      commutatorOp_skew, neg_eq_zero] at h; exact h
  have hcomm13 : commutatorOp A₁ A₃ ≠ 0 := fun h ↦ hcomm12 <| by
    rw [show A₃ = A₁ + A₂ from rfl, commutatorOp_add_right, commutatorOp_self, zero_add] at h
    exact h
  have hd1 : deviationOp A₁ φ φ = ket x1 := deviationOp_pauliXOp_ket 0 x0
  have hd2 : deviationOp A₂ φ φ = Complex.I • ket x1 := by
    rw [deviationOp_apply, expectationValue_pauliYOp_ket, Complex.ofReal_zero, zero_smul,
      sub_zero, pauliYOp_ket, show x0 0 = false from rfl, bitSpin_false, Complex.ofReal_one,
      mul_one]
  have hd3 : deviationOp A₃ φ φ = (1 + Complex.I) • ket x1 := by
    rw [show A₃ = A₁ + A₂ from rfl, deviationOp_add, LinearMap.add_apply, hd1, hd2,
      add_smul, one_smul]
  have hs1 : 0 < stdDev A₁ φ := by rw [stdDev_pauliXOp_ket]; exact zero_lt_one
  have hs2 : 0 < stdDev A₂ φ := by rw [stdDev_pauliYOp_ket]; exact zero_lt_one
  have hs3 : 0 < stdDev A₃ φ := by
    rw [stdDev_apply, hd3, norm_pos_iff]
    exact smul_ne_zero (by norm_num [Complex.ext_iff]) (ket_ne_zero x1)
  have hint12 : IsIntelligentState A₁ A₂ φ :=
    (isIntelligentState_iff A₁ A₂ φ).mpr ⟨-Complex.I, by rw [hd1, hd2, smul_smul]; simp⟩
  have hint32 : IsIntelligentState A₃ A₂ φ := (isIntelligentState_iff A₃ A₂ φ).mpr
    ⟨1 - Complex.I, by rw [hd2, hd3, smul_smul, show (1 - Complex.I) * Complex.I = 1 + Complex.I
      by linear_combination -Complex.I_sq]⟩
  have hr12 := (quantumPearson_eq_one_iff_isIntelligentState hs1 hs2).mpr hint12
  have hr23 : quantumPearson A₂ A₃ φ = 1 := by
    rw [quantumPearson_comm]
    exact (quantumPearson_eq_one_iff_isIntelligentState hs3 hs2).mpr hint32
  have hr13 := quantumPearson_eq_one_of_eq_one_right hs1 hs2 hs3 hr12 hr23
  have hent_of {X Y : QubitSpace 1 →ₗ[ℂ] QubitSpace 1} (hx : 0 < stdDev X φ)
      (hy : 0 < stdDev Y φ) (hr : quantumPearson X Y φ = 1) : IsABEntangled X Y φ :=
    (isABEntangled_iff _ _ _).mpr fun h0 ↦ by linarith [(quantumPearson_eq_zero_iff hx hy).mpr h0]
  exact ⟨φ, A₁, A₂, A₃, hφ, hA₁, hA₂, hA₃, hcomm12, hcomm23, hcomm13, hs1, hs2, hs3, hr12, hr23,
    hr13, (isABCEntangled_iff A₁ A₂ A₃ φ).mpr
      ⟨hent_of hs1 hs2 hr12, hent_of hs1 hs3 hr13, hent_of hs2 hs3 hr23⟩⟩

end Theorem2Corollary2AndEllipticRegion

end Papers.arxiv_2604_12410
