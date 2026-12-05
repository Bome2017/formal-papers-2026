module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17883.OneBodySpace
public import Papers.arxiv_2610_17883.SingularOperators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Spectrum of `h_{Λ,K}` on `\mathcal{H}_{K,L}^{(1)}` and Eigenvalue Comparison

This module formalizes Corollary 3.6 and Proposition 3.7
(`\label{prop:eigenvalue_comparison_spin}`, `\eqref{eq:eigenvalue_comparison_spin}`) of
`arXiv:2610.17883v1`, together with the exact `\delta = 1` discrete Neumann Laplacian spectrum,
Weyl perturbation bound, Parseval identities, unitary evolution action on eigenmodes, and
transferred eigenvector bounds on `\mathcal{H}_{K,L}^{(1)}`.

## Main declarations

- `Papers.arxiv_2610_17883.eigModeIndex`, `spinOneBodyEigVal`, `spinOneBodyEigVec`,
  `spinOneBodyEigVec_mem_oneBodySpace`, `oneBodyHamOp_spinOneBodyEigVec`,
  `oneBodyHamSubOp_spinOneBodyEigVec`, `spinOneBodyEigVal_strictMono`,
  `spinOneBodyEigVec_orthonormal`, `spinOneBodyEigBasis`, `cor_lambdakj`:
  Corollary 3.6, exact eigenvalues `\lambda_{K,j}` and orthonormal
  eigenbasis `f_{K,j}` of `h_{Λ,K}` on `\mathcal{H}_{K,L}^{(1)}`.
- `Papers.arxiv_2610_17883.norm_sq_eq_sum_inner_spinOneBodyEigVec`,
  `sum_abs_spinOneBodyEigVec_zero_sq_le_one`, `exp_oneBodyHamOp_inner_spinOneBodyEigVec`:
  Parseval identity on `\mathcal{H}_{K,L}^{(1)}`, boundary-site Bessel bound
  `\sum_j |f_{K,j}(1)|^2 \le 1`, and spectral action of `e^{-i t h_{Λ,K}}`.
- `Papers.arxiv_2610_17883.neumannEigVec`, `hDeltaMat_one_mulVec_neumannEigVec`,
  `hDeltaEigVal_one_eq`, `norm_hDeltaOp_sub_one_le`, `abs_hDeltaEigVal_sub_one_le`:
  exact cosine spectrum of `h_1` and Weyl perturbation bound `|\lambda_n - \lambda_n(1)| ≤ 2(1-δ)`.
- `Papers.arxiv_2610_17883.spinApproxEnergy`, `spinApproxEnergyDeriv`,
  `spinApproxEnergyDeriv_pos`, `prop_eigenvalue_comparison_spin`:
  Proposition 3.7 (`\label{prop:eigenvalue_comparison_spin}`,
  `\eqref{eq:eigenvalue_comparison_spin}`).
- `Papers.arxiv_2610_17883.abs_spinOneBodyEigVec_le`, `abs_spinOneBodyEigVec_last_zero`:
  uniform `1 / \sqrt{L - 1}` and boundary `L / 2` eigenvector bounds transferred to `f_{K,j}`.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`:
  Section 3, lines 845–1047: Corollary 3.6 and Proposition 3.7
  (`\label{prop:eigenvalue_comparison_spin}`, `\eqref{eq:eigenvalue_comparison_spin}`).

## Formalization Notes

None for Corollary 3.6 and Proposition 3.7.
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Corollary 3.6: Exact Spectrum and Eigenbasis of `h_{Λ,K}` -/

section Corollary36

/-- Parity-filtered mode index `n_K(j)` from Corollary 3.6:
`2 * j - 2` if `K` is even, and `2 * j - 1` if `K` is odd. -/
def eigModeIndex (K : ℤ) (j : ℕ) : ℕ := if Even K then 2 * j - 2 else 2 * j - 1
theorem eigModeIndex_def (K : ℤ) (j : ℕ) :
    eigModeIndex K j = if Even K then 2 * j - 2 else 2 * j - 1 := by rfl

/-- For `L ≥ 2` and `1 ≤ j ≤ |\mathcal{K}_K|`, `eigModeIndex K j < L - 1`. -/
theorem eigModeIndex_lt {L : ℕ} (hL : 2 ≤ L) {K : ℤ} {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ (relMomentaSet L K).card) : eigModeIndex K j < L - 1 := by
  rw [eigModeIndex_def]; rw [card_relMomentaSet] at hj2
  by_cases hLe : Even L
  · rcases hLe with ⟨q, rfl⟩
    by_cases hK : Even K <;> simp only [Even.add_self, ↓reduceIte, hK] at hj2 ⊢ <;> omega
  · rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩
    simp only [Nat.not_even_iff_odd.mpr ⟨q, rfl⟩, ↓reduceIte] at hj2
    by_cases hK : Even K <;> simp only [hK, ↓reduceIte] <;> omega

/-- `eigModeIndex K` is strictly increasing on `j ≥ 1`. -/
theorem eigModeIndex_strictMono (K : ℤ) {j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hlt : j₁ < j₂) :
    eigModeIndex K j₁ < eigModeIndex K j₂ := by
  rw [eigModeIndex_def, eigModeIndex_def]; split_ifs <;> omega

private lemma neg_one_pow_eigModeIndex {K : ℤ} {j : ℕ} (hj1 : 1 ≤ j) :
    (((-1 : ℝ) ^ eigModeIndex K j : ℝ) : ℂ) = (-1 : ℂ) ^ K := by
  rw [eigModeIndex_def]
  by_cases hK : Even K
  · rcases hK with ⟨r, rfl⟩; simp only [Even.add_self, ↓reduceIte]
    rw [show 2 * j - 2 = 2 * (j - 1) by omega, pow_mul, show r + r = 2 * r by ring, zpow_mul]
    norm_num
  · rcases Int.not_even_iff_odd.mp hK with ⟨r, rfl⟩
    simp only [Int.not_even_iff_odd.mpr ⟨r, rfl⟩, ↓reduceIte]
    rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega, pow_succ, pow_mul,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_one]; norm_num

/-- Exact `j`-th eigenvalue `\lambda_{K,j}` of `h_{Λ,K}` on `\mathcal{H}_{K,L}^{(1)}`
(Corollary 3.6). -/
noncomputable def spinOneBodyEigVal (L : ℕ) (K : ℤ) (j : ℕ) : ℝ :=
  if h : eigModeIndex K j < L - 1 then hDeltaEigVal L (deltaParam L K) ⟨eigModeIndex K j, h⟩
  else 0
theorem spinOneBodyEigVal_def (L : ℕ) (K : ℤ) (j : ℕ) :
    spinOneBodyEigVal L K j =
      if h : eigModeIndex K j < L - 1 then hDeltaEigVal L (deltaParam L K) ⟨eigModeIndex K j, h⟩
      else 0 := by rfl
theorem spinOneBodyEigVal_of_lt {L : ℕ} {K : ℤ} {j : ℕ} (h : eigModeIndex K j < L - 1) :
    spinOneBodyEigVal L K j = hDeltaEigVal L (deltaParam L K) ⟨eigModeIndex K j, h⟩ := by
  rw [spinOneBodyEigVal_def, dite_eq_left h]

/-- Exact normalized `j`-th eigenvector `f_{K,j}` of `h_{Λ,K}` on `\mathcal{H}_{K,L}^{(1)}`
(Corollary 3.6). -/
noncomputable def spinOneBodyEigVec (L : ℕ) (K : ℤ) (j : ℕ) :
    EuclideanSpace ℂ (Fin (L - 1)) :=
  if h : eigModeIndex K j < L - 1 then
    WithLp.toLp 2 fun i : Fin (L - 1) ↦
      ((hDeltaEigVecNorm L (deltaParam L K) ⟨eigModeIndex K j, h⟩).ofLp i : ℂ)
  else 0
theorem spinOneBodyEigVec_def (L : ℕ) (K : ℤ) (j : ℕ) :
    spinOneBodyEigVec L K j =
      if h : eigModeIndex K j < L - 1 then
        WithLp.toLp 2 fun i : Fin (L - 1) ↦
          ((hDeltaEigVecNorm L (deltaParam L K) ⟨eigModeIndex K j, h⟩).ofLp i : ℂ)
      else 0 := by rfl
theorem spinOneBodyEigVec_of_lt {L : ℕ} {K : ℤ} {j : ℕ} (h : eigModeIndex K j < L - 1) :
    spinOneBodyEigVec L K j =
      WithLp.toLp 2 fun i : Fin (L - 1) ↦
        ((hDeltaEigVecNorm L (deltaParam L K) ⟨eigModeIndex K j, h⟩).ofLp i : ℂ) := by
  rw [spinOneBodyEigVec_def, dite_eq_left h]
theorem spinOneBodyEigVec_ofLp_of_lt {L : ℕ} {K : ℤ} {j : ℕ} (h : eigModeIndex K j < L - 1)
    (i : Fin (L - 1)) :
    (spinOneBodyEigVec L K j).ofLp i =
      ((hDeltaEigVecNorm L (deltaParam L K) ⟨eigModeIndex K j, h⟩).ofLp i : ℂ) := by
  rw [spinOneBodyEigVec_of_lt h]

/-- Every parity-filtered normalized eigenvector `f_{K,j}` lies in `OneBodySpace L K`. -/
theorem spinOneBodyEigVec_mem_oneBodySpace {L : ℕ} (hL : 2 ≤ L) {K : ℤ} {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ (relMomentaSet L K).card) :
    spinOneBodyEigVec L K j ∈ OneBodySpace L K := by
  have hlt := eigModeIndex_lt hL hj1 hj2; rw [mem_oneBodySpace_iff_rev]; intro i
  rw [spinOneBodyEigVec_ofLp_of_lt hlt, spinOneBodyEigVec_ofLp_of_lt hlt,
    hDeltaEigVecNorm_rev, Complex.ofReal_mul, neg_one_pow_eigModeIndex hj1]

/-- Eigenvalue equation `h_{Λ,K} f_{K,j} = λ_{K,j} f_{K,j}` on `EuclideanSpace ℂ (Fin (L - 1))`. -/
theorem oneBodyHamOp_spinOneBodyEigVec {L : ℕ} (hL : 4 ≤ L) {K : ℤ}
    (hδ0 : 0 < deltaParam L K) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (relMomentaSet L K).card) :
    oneBodyHamOp L K (spinOneBodyEigVec L K j) =
      (spinOneBodyEigVal L K j : ℂ) • spinOneBodyEigVec L K j := by
  have hlt := eigModeIndex_lt (by omega) hj1 hj2
  let n : Fin (L - 1) := ⟨eigModeIndex K j, hlt⟩
  have heig := hDeltaOp_hDeltaEigVecNorm hL hδ0 (deltaParam_le_one L K) n
  ext i
  rw [oneBodyHamOp_def, hDeltaCLM_def, Matrix.toEuclideanCLM_apply_apply,
    spinOneBodyEigVal_of_lt hlt, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    spinOneBodyEigVec_ofLp_of_lt hlt]
  have hsum :
      ∑ k : Fin (L - 1), ((hDeltaMat L (deltaParam L K)).map Complex.ofReal) i k *
          (spinOneBodyEigVec L K j) k =
        (((hDeltaOp L (deltaParam L K) (hDeltaEigVecNorm L (deltaParam L K) n)).ofLp i : ℝ) :
          ℂ) := by
    rw [hDeltaOp_def, Matrix.toEuclideanCLM_apply_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.map_apply, Complex.ofReal_mul]
    rw [show (spinOneBodyEigVec L K j) k = (spinOneBodyEigVec L K j).ofLp k from rfl,
      spinOneBodyEigVec_ofLp_of_lt hlt]
  rw [hsum, heig, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

/-- Eigenvalue equation for the restricted one-body Hamiltonian `oneBodyHamSubOp L K`. -/
theorem oneBodyHamSubOp_spinOneBodyEigVec {L : ℕ} (hL : 4 ≤ L) {K : ℤ}
    (hδ0 : 0 < deltaParam L K) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ (relMomentaSet L K).card) :
    oneBodyHamSubOp L K
        ⟨spinOneBodyEigVec L K j, spinOneBodyEigVec_mem_oneBodySpace (by omega) hj1 hj2⟩ =
      (spinOneBodyEigVal L K j : ℂ) •
        ⟨spinOneBodyEigVec L K j, spinOneBodyEigVec_mem_oneBodySpace (by omega) hj1 hj2⟩ :=
  Subtype.ext <| by
    simpa only [oneBodyHamSubOp_apply, SetLike.val_smul] using
      oneBodyHamOp_spinOneBodyEigVec hL hδ0 hj1 hj2

/-- Strict monotonicity of `spinOneBodyEigVal L K` on `\mathcal{J}_{K,L}`. -/
theorem spinOneBodyEigVal_strictMono {L : ℕ} (hL : 4 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K) :
    StrictMonoOn (spinOneBodyEigVal L K) (Finset.Icc 1 (relMomentaSet L K).card : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ hlt; rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  rw [spinOneBodyEigVal_of_lt (eigModeIndex_lt (by omega) hj₁.1 hj₁.2),
    spinOneBodyEigVal_of_lt (eigModeIndex_lt (by omega) hj₂.1 hj₂.2)]
  exact hDeltaEigVal_strictMono hL hδ0 (deltaParam_le_one L K)
    (Fin.lt_def.mpr (eigModeIndex_strictMono K hj₁.1 hlt))

/-- Exact orthonormality inner product formula for `spinOneBodyEigVec L K` on
`\mathcal{J}_{K,L}`. -/
theorem spinOneBodyEigVec_inner_eq {L : ℕ} (hL : 4 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ Finset.Icc 1 (relMomentaSet L K).card)
    (hj₂ : j₂ ∈ Finset.Icc 1 (relMomentaSet L K).card) :
    ⟪spinOneBodyEigVec L K j₁, spinOneBodyEigVec L K j₂⟫_ℂ = if j₁ = j₂ then 1 else 0 := by
  rw [Finset.mem_Icc] at hj₁ hj₂
  have h1 := eigModeIndex_lt (by omega) hj₁.1 hj₁.2
  have h2 := eigModeIndex_lt (by omega) hj₂.1 hj₂.2
  let n₁ : Fin (L - 1) := ⟨eigModeIndex K j₁, h1⟩; let n₂ : Fin (L - 1) := ⟨eigModeIndex K j₂, h2⟩
  have hreal : ⟪spinOneBodyEigVec L K j₁, spinOneBodyEigVec L K j₂⟫_ℂ =
      (⟪hDeltaEigVecNorm L (deltaParam L K) n₁, hDeltaEigVecNorm L (deltaParam L K) n₂⟫_ℝ : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, RCLike.star_def, star_trivial, Complex.ofReal_mul]
    rw [show (spinOneBodyEigVec L K j₁) i = (spinOneBodyEigVec L K j₁).ofLp i from rfl,
      show (spinOneBodyEigVec L K j₂) i = (spinOneBodyEigVec L K j₂).ofLp i from rfl,
      spinOneBodyEigVec_ofLp_of_lt h1, spinOneBodyEigVec_ofLp_of_lt h2, Complex.conj_ofReal]
  rw [hreal, (orthonormal_iff_ite.mp (hDeltaEigVecNorm_orthonormal hL hδ0
    (deltaParam_le_one L K))) n₁ n₂]
  have hiff : n₁ = n₂ ↔ j₁ = j₂ := ⟨fun heq ↦ by
    have hval := congrArg Fin.val heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd hval (ne_of_lt (eigModeIndex_strictMono K hj₁.1 hlt))
    · rfl
    · exact absurd hval.symm (ne_of_lt (eigModeIndex_strictMono K hj₂.1 hgt)),
    fun h ↦ by subst h; rfl⟩
  by_cases h : j₁ = j₂ <;> simp [h, hiff]

/-- Orthonormality of `{f_{K,j} : j ∈ \mathcal{J}_{K,L}}` inside `OneBodySpace L K`. -/
theorem spinOneBodyEigVec_orthonormal {L : ℕ} (hL : 4 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K) :
    Orthonormal ℂ (fun j : {j // j ∈ Finset.Icc (1 : ℕ) (relMomentaSet L K).card} ↦
      (⟨spinOneBodyEigVec L K j.1,
        spinOneBodyEigVec_mem_oneBodySpace (by omega) (Finset.mem_Icc.mp j.2).1
          (Finset.mem_Icc.mp j.2).2⟩ : OneBodySpace L K)) := by
  rw [orthonormal_iff_ite]; intro j₁ j₂
  change ⟪spinOneBodyEigVec L K j₁.1, spinOneBodyEigVec L K j₂.1⟫_ℂ = _
  rw [spinOneBodyEigVec_inner_eq hL hδ0 j₁.2 j₂.2]
  by_cases h : j₁ = j₂ <;> simp [h, Subtype.coe_ne_coe.mpr]

/-- Orthonormal eigenbasis of `OneBodySpace L K` formed by `spinOneBodyEigVec L K`
(Corollary 3.6). -/
noncomputable def spinOneBodyEigBasis {L : ℕ} (hL : 4 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K) :
    OrthonormalBasis {j // j ∈ Finset.Icc (1 : ℕ) (relMomentaSet L K).card} ℂ
      (OneBodySpace L K) :=
  have h1mem : 1 ∈ Finset.Icc (1 : ℕ) (relMomentaSet L K).card := Finset.mem_Icc.mpr ⟨le_rfl, by
    rw [card_relMomentaSet]
    rcases Nat.even_or_odd L with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · by_cases hK : Even K <;> simp only [Even.add_self, ↓reduceIte, hK] <;> omega
    · simp only [Nat.not_even_iff_odd.mpr ⟨q, rfl⟩, ↓reduceIte]; omega⟩
  have : Nonempty {j // j ∈ Finset.Icc (1 : ℕ) (relMomentaSet L K).card} := ⟨⟨1, h1mem⟩⟩
  have hon := spinOneBodyEigVec_orthonormal hL hδ0
  OrthonormalBasis.mk hon (le_of_eq (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by
    rw [Fintype.card_coe, Nat.card_Icc, finrank_oneBodySpace]; omega)).symm)
theorem spinOneBodyEigBasis_apply {L : ℕ} (hL : 4 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K)
    (j : {j // j ∈ Finset.Icc (1 : ℕ) (relMomentaSet L K).card}) :
    ((spinOneBodyEigBasis hL hδ0 j : OneBodySpace L K) : EuclideanSpace ℂ (Fin (L - 1))) =
      spinOneBodyEigVec L K j.1 := by
  rw [spinOneBodyEigBasis, OrthonormalBasis.coe_mk]

/-- **Corollary 3.6**: exact parity-filtered eigenvalues and orthonormal
eigenbasis of `h_{Λ,K}` restricted to `\mathcal{H}_{K,L}^{(1)}`. -/
theorem cor_lambdakj {L : ℕ} (hL : 4 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K) :
    StrictMonoOn (spinOneBodyEigVal L K) (Finset.Icc 1 (relMomentaSet L K).card : Set ℕ) ∧
    (∀ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
      spinOneBodyEigVec L K j ∈ OneBodySpace L K ∧
      oneBodyHamOp L K (spinOneBodyEigVec L K j) =
        (spinOneBodyEigVal L K j : ℂ) • spinOneBodyEigVec L K j) ∧
    (∀ j : {j // j ∈ Finset.Icc (1 : ℕ) (relMomentaSet L K).card},
      oneBodyHamSubOp L K (spinOneBodyEigBasis hL hδ0 j) =
        (spinOneBodyEigVal L K j.1 : ℂ) • spinOneBodyEigBasis hL hδ0 j) := by
  refine ⟨spinOneBodyEigVal_strictMono hL hδ0, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · rw [Finset.mem_Icc] at hj
    exact ⟨spinOneBodyEigVec_mem_oneBodySpace (by omega) hj.1 hj.2,
      oneBodyHamOp_spinOneBodyEigVec hL hδ0 hj.1 hj.2⟩
  · apply Subtype.ext; rw [oneBodyHamSubOp_apply, SetLike.val_smul, spinOneBodyEigBasis_apply]
    have hj := Finset.mem_Icc.mp j.2; exact oneBodyHamOp_spinOneBodyEigVec hL hδ0 hj.1 hj.2

/-- Parseval identity on `\mathcal{H}_{K,L}^{(1)}` in the `spinOneBodyEigVec` eigenbasis. -/
theorem norm_sq_eq_sum_inner_spinOneBodyEigVec {L : ℕ} (hL : 4 ≤ L) {K : ℤ}
    (hδ0 : 0 < deltaParam L K) {f : EuclideanSpace ℂ (Fin (L - 1))}
    (hf : f ∈ OneBodySpace L K) :
    ‖f‖ ^ 2 =
      ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card, ‖⟪spinOneBodyEigVec L K j, f⟫_ℂ‖ ^ 2 := by
  rw [show ‖f‖ ^ 2 = ‖(⟨f, hf⟩ : OneBodySpace L K)‖ ^ 2 from rfl,
    ← (spinOneBodyEigBasis hL hδ0).sum_sq_norm_inner_right ⟨f, hf⟩,
    ← Finset.sum_coe_sort (Finset.Icc (1 : ℕ) (relMomentaSet L K).card)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖⟪((spinOneBodyEigBasis hL hδ0 j : OneBodySpace L K) :
    EuclideanSpace ℂ (Fin (L - 1))), f⟫_ℂ‖ ^ 2 = _
  rw [spinOneBodyEigBasis_apply]

/-- Bessel bound at the boundary site `X = 1` (index `0`):
`\sum_{j \in \mathcal{J}_{K,L}} |f_{K,j}(1)|^2 \le 1`. -/
theorem sum_abs_spinOneBodyEigVec_zero_sq_le_one {L : ℕ} (hL : 4 ≤ L) {K : ℤ}
    (hδ0 : 0 < deltaParam L K) :
    ∑ j ∈ Finset.Icc 1 (relMomentaSet L K).card,
      ‖(spinOneBodyEigVec L K j).ofLp ⟨0, by omega⟩‖ ^ 2 ≤ 1 := by
  let e₀ : EuclideanSpace ℂ (Fin (L - 1)) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)
  have hon : Orthonormal ℂ
      (fun j : {j // j ∈ Finset.Icc (1 : ℕ) (relMomentaSet L K).card} ↦
        spinOneBodyEigVec L K j.1) := by
    rw [orthonormal_iff_ite]; intro j₁ j₂; rw [spinOneBodyEigVec_inner_eq hL hδ0 j₁.2 j₂.2]
    by_cases h : j₁ = j₂ <;> simp [h, Subtype.coe_ne_coe.mpr]
  have hbessel := hon.sum_inner_products_le (s := Finset.univ) (x := e₀)
  rw [show ‖e₀‖ = 1 by simp [e₀, EuclideanSpace.single, PiLp.norm_single], one_pow] at hbessel
  rw [← Finset.sum_coe_sort (Finset.Icc (1 : ℕ) (relMomentaSet L K).card)]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le hbessel
  rw [show ⟪spinOneBodyEigVec L K j.1, e₀⟫_ℂ =
      starRingEnd ℂ ((spinOneBodyEigVec L K j.1).ofLp ⟨0, by omega⟩) by
    simp [e₀, EuclideanSpace.inner_single_right], RCLike.norm_conj]

/-- Action of the unitary propagator `e^{-i t h_{Λ,K}}` on eigenmode projections. -/
theorem exp_oneBodyHamOp_inner_spinOneBodyEigVec {L : ℕ} (hL : 4 ≤ L) {K : ℤ}
    (hδ0 : 0 < deltaParam L K) {j : ℕ} (hj : j ∈ Finset.Icc 1 (relMomentaSet L K).card)
    (t : ℝ) (f : EuclideanSpace ℂ (Fin (L - 1))) :
    ⟪spinOneBodyEigVec L K j,
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • oneBodyHamOp L K) f⟫_ℂ =
      Complex.exp (-Complex.I * (spinOneBodyEigVal L K j : ℂ) * (t : ℂ)) *
        ⟪spinOneBodyEigVec L K j, f⟫_ℂ := by
  rw [Finset.mem_Icc] at hj
  let B : EuclideanSpace ℂ (Fin (L - 1)) →L[ℂ] EuclideanSpace ℂ (Fin (L - 1)) :=
    (-Complex.I * (t : ℂ)) • oneBodyHamOp L K
  have hBeig : ContinuousLinearMap.adjoint B (spinOneBodyEigVec L K j) =
      (Complex.I * (t : ℂ) * (spinOneBodyEigVal L K j : ℂ)) • spinOneBodyEigVec L K j := by
    have hBadj : ContinuousLinearMap.adjoint B = (Complex.I * (t : ℂ)) • oneBodyHamOp L K := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      change star ((-Complex.I * (t : ℂ)) • oneBodyHamOp L K) = _
      rw [star_smul, (oneBodyHamOp_isSelfAdjoint L K).star_eq]; congr 1; simp
    rw [hBadj, smul_apply, oneBodyHamOp_spinOneBodyEigVec hL hδ0 hj.1 hj.2, smul_smul]
  rw [← ContinuousLinearMap.adjoint_inner_left,
    show ContinuousLinearMap.adjoint (NormedSpace.exp B) =
      NormedSpace.exp (ContinuousLinearMap.adjoint B) by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        NormedSpace.star_exp],
    ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hBeig, inner_smul_left]
  congr 1; rw [Complex.exp_eq_exp_ℂ, ← Complex.star_def, NormedSpace.star_exp]
  congr 1; simp [mul_assoc, mul_comm, mul_left_comm]

end Corollary36

/-! ### 2. Exact `δ = 1` Neumann Laplacian and Weyl Perturbation Bound -/

section NeumannAndWeyl

/-- Discrete Neumann cosine eigenfunction `i ↦ cos(n π (i + 1/2) / (L - 1))` of `h_1`. -/
noncomputable def neumannEigVec (L n : ℕ) : Fin (L - 1) → ℝ :=
  fun i ↦ Real.cos ((n : ℝ) * Real.pi * ((i.1 : ℝ) + 1 / 2) / ((L : ℝ) - 1))
theorem neumannEigVec_def (L n : ℕ) :
    neumannEigVec L n = fun i : Fin (L - 1) ↦
      Real.cos ((n : ℝ) * Real.pi * ((i.1 : ℝ) + 1 / 2) / ((L : ℝ) - 1)) := by rfl

private lemma cos_nat_mul_pi_add_real (n : ℕ) (x : ℝ) :
    Real.cos ((n : ℝ) * Real.pi + x) = (-1 : ℝ) ^ n * Real.cos x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * Real.pi + x = ((k : ℝ) * Real.pi + x) + Real.pi by
      push_cast; ring, Real.cos_add_pi, ih, pow_succ]; ring

/-- Action of the discrete Neumann Laplacian `h_1` on `neumannEigVec L n` (lines 993–998). -/
theorem hDeltaMat_one_mulVec_neumannEigVec {L : ℕ} (hL : 4 ≤ L) (n : ℕ) :
    hDeltaMat L 1 *ᵥ neumannEigVec L n =
      (2 - 2 * Real.cos ((n : ℝ) * Real.pi / ((L : ℝ) - 1))) • neumannEigVec L n := by
  have hL1 : (L : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  set θ : ℝ := (n : ℝ) * Real.pi / ((L : ℝ) - 1)
  have hval : ∀ i : Fin (L - 1), neumannEigVec L n i = Real.cos (θ * ((i.1 : ℝ) + 1 / 2)) :=
    fun i ↦ by rw [neumannEigVec_def]; dsimp only; congr 1; simp only [θ]; ring
  have hrec : ∀ α : ℝ, Real.cos (α + θ) + Real.cos (α - θ) = 2 * Real.cos α * Real.cos θ :=
    fun α ↦ by rw [Real.cos_add, Real.cos_sub]; ring
  ext i; rw [hDeltaMat_mulVec_apply (by omega : 3 ≤ L), Pi.smul_apply, smul_eq_mul]
  split_ifs with h0 hlast
  · rw [hval i, hval ⟨1, by omega⟩, h0]; simp only [Nat.cast_zero, zero_add, Nat.cast_one]
    have h1 := hrec (θ * (1 / 2))
    rw [show θ * (1 / 2) + θ = θ * (1 + 1 / 2) by ring,
      show θ * (1 / 2) - θ = -(θ * (1 / 2)) by ring, Real.cos_neg] at h1; linarith
  · rw [hval i, hval ⟨i.1 - 1, by omega⟩,
      show (i.1 : ℝ) = (L : ℝ) - 2 by
        rw [show i.1 = L - 2 by omega, Nat.cast_sub (by omega : 2 ≤ L)]; norm_num,
      show ((i.1 - 1 : ℕ) : ℝ) = (L : ℝ) - 3 by
        rw [show i.1 - 1 = L - 3 by omega, Nat.cast_sub (by omega : 3 ≤ L)]; norm_num]
    have hα : θ * (((L : ℝ) - 2) + 1 / 2) = (n : ℝ) * Real.pi - θ / 2 := by
      simp only [θ]; field_simp [hL1]; ring
    have hbc : Real.cos (θ * (((L : ℝ) - 2) + 1 / 2) + θ) =
        Real.cos (θ * (((L : ℝ) - 2) + 1 / 2)) := by
      rw [show θ * (((L : ℝ) - 2) + 1 / 2) + θ = (n : ℝ) * Real.pi + θ / 2 by linarith, hα,
        sub_eq_add_neg, cos_nat_mul_pi_add_real, cos_nat_mul_pi_add_real, Real.cos_neg]
    have h1 := hrec (θ * (((L : ℝ) - 2) + 1 / 2))
    rw [hbc, show θ * (((L : ℝ) - 2) + 1 / 2) - θ = θ * (((L : ℝ) - 3) + 1 / 2) by ring] at h1
    linarith
  · rw [hval i, hval ⟨i.1 - 1, by omega⟩, hval ⟨i.1 + 1, by omega⟩,
      show ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
      show ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 by push_cast; rfl]
    have h1 := hrec (θ * ((i.1 : ℝ) + 1 / 2))
    rw [show θ * ((i.1 : ℝ) + 1 / 2) + θ = θ * ((i.1 : ℝ) + 1 + 1 / 2) by ring,
      show θ * ((i.1 : ℝ) + 1 / 2) - θ = θ * ((i.1 : ℝ) - 1 + 1 / 2) by ring] at h1; linarith

private lemma neumannEigVec_ne_zero {L : ℕ} (hL : 4 ≤ L) (n : Fin (L - 1)) :
    neumannEigVec L n.1 ≠ 0 := by
  intro hzero; have h0 := congrFun hzero ⟨0, by omega⟩
  rw [neumannEigVec_def] at h0; simp only [Nat.cast_zero, zero_add, Pi.zero_apply] at h0
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  have hn_lt : (n.1 : ℝ) < (L : ℝ) - 1 := by
    have := Nat.cast_lt (α := ℝ).mpr n.2
    rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at this
  have harg_lt : (n.1 : ℝ) * Real.pi * (1 / 2) / ((L : ℝ) - 1) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hL1 two_pos]; nlinarith [Real.pi_pos]
  exact (Real.cos_pos_of_mem_Ioo
    ⟨by have : 0 ≤ (n.1 : ℝ) * Real.pi * (1 / 2) / ((L : ℝ) - 1) := by positivity
        linarith [Real.pi_pos], harg_lt⟩).ne' h0

/-- Exact eigenvalues of `h_1`: `\lambda_n(1) = 2 - 2 cos(n π / (L - 1))` (lines 995–998). -/
theorem hDeltaEigVal_one_eq {L : ℕ} (hL : 4 ≤ L) (n : Fin (L - 1)) :
    hDeltaEigVal L 1 n = 2 - 2 * Real.cos ((n.1 : ℝ) * Real.pi / ((L : ℝ) - 1)) := by
  have : Nonempty (Fin (L - 1)) := ⟨⟨0, by omega⟩⟩
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  let ν : Fin (L - 1) → ℝ := fun k ↦ 2 - 2 * Real.cos ((k.1 : ℝ) * Real.pi / ((L : ℝ) - 1))
  have hν_mono : StrictMono ν := fun a b hab ↦ by
    have hlt_a := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) Real.pi_pos) hL1
    have hb_le : (b.1 : ℝ) * Real.pi / ((L : ℝ) - 1) ≤ Real.pi := by
      rw [div_le_iff₀ hL1]
      have hb : (b.1 : ℝ) ≤ (L : ℝ) - 1 := by
        have := Nat.cast_le (α := ℝ).mpr (le_of_lt b.2)
        rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at this
      nlinarith [Real.pi_pos]
    dsimp only [ν]
    linarith [Real.strictAntiOn_cos ⟨by positivity, le_trans hlt_a.le hb_le⟩
      ⟨by positivity, hb_le⟩ hlt_a]
  let u : Fin (L - 1) → EuclideanSpace ℝ (Fin (L - 1)) := fun k ↦
    ‖WithLp.toLp 2 (neumannEigVec L k.1)‖⁻¹ • WithLp.toLp 2 (neumannEigVec L k.1)
  have hu_on : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro a b
    have hpos_a : 0 < ‖WithLp.toLp 2 (neumannEigVec L a.1)‖ :=
      norm_pos_iff.mpr fun h0 ↦ neumannEigVec_ne_zero hL a (congrArg WithLp.ofLp h0)
    dsimp only [u]; rw [inner_smul_left, inner_smul_right, conj_trivial]
    split_ifs with hab
    · subst hab; rw [real_inner_self_eq_norm_sq]; field_simp [hpos_a.ne']
    · have hdot : neumannEigVec L a.1 ⬝ᵥ neumannEigVec L b.1 = 0 := by
        have h1 : (hDeltaMat L 1 *ᵥ neumannEigVec L a.1) ⬝ᵥ neumannEigVec L b.1 =
            ν a * (neumannEigVec L a.1 ⬝ᵥ neumannEigVec L b.1) := by
          rw [hDeltaMat_one_mulVec_neumannEigVec hL a.1, smul_dotProduct, smul_eq_mul]
        have h2 : neumannEigVec L a.1 ⬝ᵥ (hDeltaMat L 1 *ᵥ neumannEigVec L b.1) =
            ν b * (neumannEigVec L a.1 ⬝ᵥ neumannEigVec L b.1) := by
          rw [hDeltaMat_one_mulVec_neumannEigVec hL b.1, dotProduct_smul, smul_eq_mul]
        have h3 : (hDeltaMat L 1 *ᵥ neumannEigVec L a.1) ⬝ᵥ neumannEigVec L b.1 =
            neumannEigVec L a.1 ⬝ᵥ (hDeltaMat L 1 *ᵥ neumannEigVec L b.1) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_hDeltaMat L 1).eq]
        exact (mul_eq_zero.mp (by linarith :
          (ν a - ν b) * (neumannEigVec L a.1 ⬝ᵥ neumannEigVec L b.1) = 0)).resolve_left
          (sub_ne_zero.mpr (hν_mono.injective.ne hab))
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm, hdot]
  let bNeu : OrthonormalBasis (Fin (L - 1)) ℝ (EuclideanSpace ℝ (Fin (L - 1))) :=
    OrthonormalBasis.mk hu_on (le_of_eq (hu_on.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [finrank_euclideanSpace])).symm)
  let w := bNeu.reindex ((finCongr (Fintype.card_fin (L - 1))).symm.trans Fin.revPerm)
  let μ : Fin (Fintype.card (Fin (L - 1))) → ℝ :=
    fun r ↦ ν (Fin.cast (Fintype.card_fin (L - 1)) r.rev)
  have hμ : Antitone μ := fun _ _ hrs ↦
    hν_mono.monotone (by simpa only [Fin.le_def, Fin.val_cast] using Fin.rev_le_rev.mpr hrs)
  have hw : ∀ r, (hDeltaMat L 1).toEuclideanLin (w r) = μ r • w r := fun r ↦ by
    rw [show w r = u (Fin.cast (Fintype.card_fin (L - 1)) r.rev) by simp [w, bNeu]]
    dsimp only [u, μ]
    rw [← Matrix.toEuclideanCLM_apply, ← hDeltaOp_def, map_smul, hDeltaOp_toLp,
      hDeltaMat_one_mulVec_neumannEigVec hL]
    exact smul_comm (‖WithLp.toLp 2 (neumannEigVec L _)‖⁻¹ : ℝ)
      (ν (Fin.cast (Fintype.card_fin (L - 1)) r.rev)) (WithLp.toLp 2 (neumannEigVec L _))
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_hDeltaMat L 1))
    finrank_euclideanSpace w hμ hw
  let i : Fin (Fintype.card (Fin (L - 1))) := Fin.cast (Fintype.card_fin (L - 1)).symm n
  have hinc := eigenvaluesInc_hDeltaMat_eq hL one_pos le_rfl i
  rw [show Fin.cast (Fintype.card_fin (L - 1)) i = n by simp [i]] at hinc
  rw [← hinc, Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀]
  simpa only [μ, Fin.rev_rev, Fin.cast_cast, Fin.cast_refl, id_eq, i] using congrFun heq i.rev

private lemma norm_partial_shift_le {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (p : Fin m → Prop) [DecidablePred p] (g : ∀ i, p i → Fin m)
    (hg : ∀ i hi j hj, g i hi = g j hj → i = j) :
    ‖WithLp.toLp 2 (fun i : Fin m ↦ if h : p i then x.ofLp (g i h) else 0)‖ ≤ ‖x‖ := by
  let f : Fin m → Fin m := fun i ↦ if h : p i then g i h else i
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i),
      ‖(if h : p i then x.ofLp (g i h) else 0)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have himg : ∑ i ∈ Finset.univ.filter p, ‖(if h : p i then x.ofLp (g i h) else 0)‖ ^ 2 =
      ∑ j ∈ (Finset.univ.filter p).image f, ‖x.ofLp j‖ ^ 2 := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [f, (Finset.mem_filter.mp hi).2]
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      simp only [f, ha', hb', ↓reduceDIte] at heq; exact hg a ha' b hb' heq
  rw [hzero, add_zero, himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

/-- Operator norm bound `‖h_δ - h_1‖ ≤ 2 (1 - δ)` for `δ ≤ 1` (line 1001). -/
theorem norm_hDeltaOp_sub_one_le {L : ℕ} (hL : 3 ≤ L) {δ : ℝ} (hδ1 : δ ≤ 1) :
    ‖hDeltaOp L δ - hDeltaOp L 1‖ ≤ 2 * (1 - δ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
  let sL : EuclideanSpace ℝ (Fin (L - 1)) :=
    WithLp.toLp 2 fun i : Fin (L - 1) ↦ if h : i.1 + 1 < L - 1 then x.ofLp ⟨i.1 + 1, h⟩ else 0
  let sR : EuclideanSpace ℝ (Fin (L - 1)) :=
    WithLp.toLp 2 fun i : Fin (L - 1) ↦ if h : 0 < i.1 then x.ofLp ⟨i.1 - 1, by omega⟩ else 0
  have hdiff : (hDeltaOp L δ - hDeltaOp L 1) x = (1 - δ) • (sL + sR) := by
    ext i
    rw [sub_apply, WithLp.ofLp_sub, Pi.sub_apply, show x = WithLp.toLp 2 x.ofLp from rfl,
      hDeltaOp_toLp, hDeltaOp_toLp]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add, Pi.add_apply]
    rw [hDeltaMat_mulVec_apply hL, hDeltaMat_mulVec_apply hL]; dsimp only [sL, sR]
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte, show 0 + 1 < L - 1 by omega, lt_irrefl, add_zero]; ring
    · by_cases hlast : i.1 + 1 = L - 1
      · simp only [h0, hlast, lt_irrefl, ↓reduceDIte, show 0 < i.1 by omega, zero_add]; ring
      · simp only [h0, hlast, ↓reduceDIte, show i.1 + 1 < L - 1 by omega,
          show 0 < i.1 by omega]; ring
  have hsL_le : ‖sL‖ ≤ ‖x‖ := norm_partial_shift_le x (fun i ↦ i.1 + 1 < L - 1)
    (fun i h ↦ ⟨i.1 + 1, h⟩)
    (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hsR_le : ‖sR‖ ≤ ‖x‖ := norm_partial_shift_le x (fun i ↦ 0 < i.1)
    (fun i _ ↦ ⟨i.1 - 1, by omega⟩)
    (fun a ha b hb h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - δ)]
  nlinarith [norm_add_le sL sR]

/-- Weyl perturbation bound `|\lambda_n(\delta) - \lambda_n(1)| \le 2 (1 - \delta)`
(lines 1004–1008). -/
theorem abs_hDeltaEigVal_sub_one_le {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (n : Fin (L - 1)) :
    |hDeltaEigVal L δ n - hDeltaEigVal L 1 n| ≤ 2 * (1 - δ) := by
  let i : Fin (Fintype.card (Fin (L - 1))) := Fin.cast (Fintype.card_fin (L - 1)).symm n
  have hδ_eq := eigenvaluesInc_hDeltaMat_eq hL hδ0 hδ1 i
  have h1_eq := eigenvaluesInc_hDeltaMat_eq hL one_pos le_rfl i
  rw [show Fin.cast (Fintype.card_fin (L - 1)) i = n by simp [i]] at hδ_eq h1_eq
  rw [← hδ_eq, ← h1_eq, Matrix.IsHermitian.eigenvaluesInc_def,
    Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀,
    Matrix.IsHermitian.eigenvalues₀]
  refine LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_hDeltaMat L δ))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_hDeltaMat L 1))
    finrank_euclideanSpace (fun x ↦ ?_) i.rev
  rw [show ((hDeltaMat L δ).toEuclideanLin - (hDeltaMat L 1).toEuclideanLin) x =
      (hDeltaOp L δ - hDeltaOp L 1) x by simp [hDeltaOp_def, Matrix.toEuclideanCLM_apply]]
  exact ((hDeltaOp L δ - hDeltaOp L 1).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_hDeltaOp_sub_one_le (by omega) hδ1) (norm_nonneg x))

end NeumannAndWeyl

/-! ### 3. Proposition 3.7: Eigenvalue Comparison for Spin Wave Modes -/

section Proposition37

/-- Approximate dispersion energy `E_{K,j} = 2 - 2 δ cos(2π j / L)` (Proposition 3.7). -/
noncomputable def spinApproxEnergy (L : ℕ) (K : ℤ) (j : ℕ) : ℝ :=
  2 - 2 * deltaParam L K * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))
theorem spinApproxEnergy_def (L : ℕ) (K : ℤ) (j : ℕ) :
    spinApproxEnergy L K j =
      2 - 2 * deltaParam L K * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ)) := by rfl

/-- Scale factor `E'_{K,j} = (4π δ / L) sin(2π j / L)` (Proposition 3.7). -/
noncomputable def spinApproxEnergyDeriv (L : ℕ) (K : ℤ) (j : ℕ) : ℝ :=
  (4 * Real.pi * deltaParam L K / (L : ℝ)) * Real.sin (2 * Real.pi * (j : ℝ) / (L : ℝ))
theorem spinApproxEnergyDeriv_def (L : ℕ) (K : ℤ) (j : ℕ) :
    spinApproxEnergyDeriv L K j =
      (4 * Real.pi * deltaParam L K / (L : ℝ)) *
        Real.sin (2 * Real.pi * (j : ℝ) / (L : ℝ)) := by rfl

/-- Positivity of `spinApproxEnergyDeriv L K j` on `targetIndexSet L K` when `0 < δ`. -/
theorem spinApproxEnergyDeriv_pos {L : ℕ} (hL : 2 ≤ L) {K : ℤ} (hδ0 : 0 < deltaParam L K)
    {j : ℕ} (hj : j ∈ targetIndexSet L K) : 0 < spinApproxEnergyDeriv L K j := by
  obtain ⟨hj1, hj2⟩ := (mem_targetIndexSet_iff hL K j).mp hj
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2j_lt : 2 * (j : ℝ) < (L : ℝ) := by exact_mod_cast hj2
  rw [spinApproxEnergyDeriv_def]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2 * Real.pi * (j : ℝ) / (L : ℝ))
    (by rw [div_lt_iff₀ hLpos]; nlinarith [Real.pi_pos])
  positivity

private lemma abs_grid_dist_le {L : ℕ} (hL : 4 ≤ L) (K : ℤ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < L) :
    |(eigModeIndex K j : ℝ) * Real.pi / ((L : ℝ) - 1) -
      2 * Real.pi * (j : ℝ) / (L : ℝ)| ≤ 2 * Real.pi / (L : ℝ) := by
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have h2j_r : 2 * (j : ℝ) < (L : ℝ) := by exact_mod_cast hj2
  rw [show (eigModeIndex K j : ℝ) * Real.pi / ((L : ℝ) - 1) - 2 * Real.pi * (j : ℝ) / (L : ℝ) =
      Real.pi * ((eigModeIndex K j : ℝ) * (L : ℝ) - 2 * (j : ℝ) * ((L : ℝ) - 1)) /
        ((L : ℝ) * ((L : ℝ) - 1)) by field_simp [hLpos.ne', hL1.ne'],
    abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (mul_pos hLpos hL1),
    div_le_div_iff₀ (mul_pos hLpos hL1) hLpos]
  have hnum : |(eigModeIndex K j : ℝ) * (L : ℝ) - 2 * (j : ℝ) * ((L : ℝ) - 1)| ≤
      2 * ((L : ℝ) - 1) := by
    rw [eigModeIndex_def]; by_cases hK : Even K <;> simp only [hK, ↓reduceIte]
    · rw [Nat.cast_sub (by omega : 2 ≤ 2 * j)]; push_cast; rw [abs_le]; constructor <;> linarith
    · rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; rw [abs_le]; constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left hnum Real.pi_pos.le]

private lemma sin_two_pi_div_ge {L j : ℕ} (hL : 4 ≤ L) (hj1 : 1 ≤ j) (hj2 : 2 * j < L) :
    2 / (L : ℝ) ≤ Real.sin (2 * Real.pi * (j : ℝ) / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have h2j_le : 2 * (j : ℝ) ≤ (L : ℝ) - 1 := by
    have h := Nat.cast_le (α := ℝ).mpr (by omega : 2 * j ≤ L - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h
  set q : ℝ := 2 * Real.pi * (j : ℝ) / (L : ℝ)
  by_cases hhalf : q ≤ Real.pi / 2
  · have hj := Real.mul_le_sin (by positivity) hhalf
    rw [show 2 / Real.pi * q = 4 * (j : ℝ) / (L : ℝ) by
      simp only [q]; field_simp [Real.pi_ne_zero, hLpos.ne']; ring] at hj
    linarith [(div_le_div_iff_of_pos_right hLpos).mpr (by linarith : (2 : ℝ) ≤ 4 * (j : ℝ))]
  · push Not at hhalf
    have hq_le : q ≤ Real.pi := by simp only [q]; rw [div_le_iff₀ hLpos]; nlinarith [Real.pi_pos]
    have hj := Real.mul_le_sin (by linarith : 0 ≤ Real.pi - q) (by linarith)
    rw [Real.sin_pi_sub, show 2 / Real.pi * (Real.pi - q) =
        2 * ((L : ℝ) - 2 * (j : ℝ)) / (L : ℝ) by
      simp only [q]; field_simp [Real.pi_ne_zero, hLpos.ne']] at hj
    linarith [(div_le_div_iff_of_pos_right hLpos).mpr
      (by linarith : (2 : ℝ) ≤ 2 * ((L : ℝ) - 2 * (j : ℝ)))]

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

/-- **Proposition 3.7 (`\label{prop:eigenvalue_comparison_spin}`,
`\eqref{eq:eigenvalue_comparison_spin}`)**: for fixed `K : ℤ`, when `L` is sufficiently large,
every `j ∈ targetIndexSet L K` satisfies `|\lambda_{K,j} - E_{K,j}| ≤ C E'_{K,j}` and
`|(\lambda_{K,j} - E_{K,j}) / E'_{K,j}| ≤ C`. -/
theorem prop_eigenvalue_comparison_spin (K : ℤ) :
    ∃ (C : ℝ) (L₀ : ℕ), 4 ≤ L₀ ∧ 0 < C ∧ ∀ {L : ℕ}, L₀ ≤ L →
      0 < deltaParam L K ∧
      ∀ j ∈ targetIndexSet L K,
        0 < spinApproxEnergyDeriv L K j ∧
        |spinOneBodyEigVal L K j - spinApproxEnergy L K j| ≤ C * spinApproxEnergyDeriv L K j ∧
        |(spinOneBodyEigVal L K j - spinApproxEnergy L K j) / spinApproxEnergyDeriv L K j| ≤
          C := by
  let C₁ : ℝ := 4 / 3 * (1 + Real.pi) + (1 + Real.pi / 2)
  let C₂ : ℝ := (3 + (K : ℝ) ^ 2) * Real.pi / 2
  let C : ℝ := max C₁ C₂; let L₀ : ℕ := max 4 (3 * K.natAbs + 1)
  refine ⟨C, L₀, le_max_left _ _, lt_of_lt_of_le (by dsimp only [C₁]; positivity) (le_max_left _ _),
    fun {L} hLge ↦ ?_⟩
  have hL : 4 ≤ L := le_trans (le_max_left _ _) hLge
  have hLbig : 3 * K.natAbs + 1 ≤ L := le_trans (le_max_right _ _) hLge
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  set δ : ℝ := deltaParam L K; have hδ1 : δ ≤ 1 := deltaParam_le_one L K
  have hδ_ge_half : (1 / 2 : ℝ) ≤ δ := by
    have harg_le : |Real.pi * (K : ℝ) / (L : ℝ)| ≤ Real.pi / 3 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hLpos,
        show |(K : ℝ)| = (K.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast],
        div_le_iff₀ hLpos]
      have : 3 * (K.natAbs : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 3 * K.natAbs ≤ L)
      nlinarith [Real.pi_pos]
    rw [show δ = Real.cos (Real.pi * (K : ℝ) / (L : ℝ)) from deltaParam_def L K,
      ← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans harg_le (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ harg_le
  have hδ0 : 0 < δ := by linarith
  refine ⟨hδ0, fun j hj ↦ ?_⟩
  have hderiv_pos := spinApproxEnergyDeriv_pos (by omega) hδ0 hj
  obtain ⟨hj1, hj2⟩ := (mem_targetIndexSet_iff (by omega) K j).mp hj
  have hn_lt : eigModeIndex K j < L - 1 := eigModeIndex_lt (by omega) hj1
    (by rw [targetIndexSet_def, Finset.mem_filter, Finset.mem_Icc] at hj; exact hj.1.2)
  set n : ℕ := eigModeIndex K j
  set a : ℝ := (n : ℝ) * Real.pi / ((L : ℝ) - 1); set q : ℝ := 2 * Real.pi * (j : ℝ) / (L : ℝ)
  have hsinq : 2 / (L : ℝ) ≤ Real.sin q := sin_two_pi_div_ge hL hj1 hj2
  have hsinq_pos : 0 < Real.sin q := lt_of_lt_of_le (by positivity) hsinq
  have hmain :
      |spinOneBodyEigVal L K j - spinApproxEnergy L K j| ≤ C * spinApproxEnergyDeriv L K j := by
    by_cases hn2 : 2 ≤ n
    · -- Regular modes `n ≥ 2`: Proposition 3.5 + grid comparison.
      have hdist : |a - q| ≤ 2 * Real.pi / (L : ℝ) := abs_grid_dist_le hL K hj1 hj2
      have hprop35 : |spinOneBodyEigVal L K j - approxEigVal L δ n| ≤ approxEigValDeriv L δ n := by
        rw [spinOneBodyEigVal_of_lt hn_lt]
        exact prop_hdelta_eigenvalues_comparison hL hδ0 hδ1 (n := ⟨n, hn_lt⟩) hn2
      have hsina_le : Real.sin a ≤ (1 + Real.pi) * Real.sin q := by
        have hlip := (abs_le.mp ((Real.abs_sin_sub_sin_le a q).trans hdist)).2
        have := mul_le_mul_of_nonneg_left hsinq Real.pi_pos.le
        linarith [show 2 * Real.pi / (L : ℝ) = Real.pi * (2 / (L : ℝ)) by ring]
      have hderiv_cmp :
          approxEigValDeriv L δ n ≤ 4 / 3 * (1 + Real.pi) * spinApproxEnergyDeriv L K j := by
        rw [approxEigValDeriv_def, spinApproxEnergyDeriv_def]
        have hcoef : 4 * Real.pi / ((L : ℝ) - 1) * δ ≤ 4 / 3 * (4 * Real.pi * δ / (L : ℝ)) := by
          rw [show 4 * Real.pi / ((L : ℝ) - 1) * δ = 4 * Real.pi * δ / ((L : ℝ) - 1) by ring,
            show 4 / 3 * (4 * Real.pi * δ / (L : ℝ)) = 16 * Real.pi * δ / (3 * (L : ℝ)) by ring,
            div_le_div_iff₀ hL1 (by positivity)]
          nlinarith [mul_pos Real.pi_pos hδ0]
        have hsina_nn : 0 ≤ Real.sin a :=
          (Real.sin_pos_of_pos_of_lt_pi
            (by have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
            (by simp only [a]; rw [div_lt_iff₀ hL1]
                have := Nat.cast_lt (α := ℝ).mpr hn_lt
                rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at this
                nlinarith [Real.pi_pos])).le
        calc 4 * Real.pi / ((L : ℝ) - 1) * δ * Real.sin a
            ≤ (4 / 3 * (4 * Real.pi * δ / (L : ℝ))) * Real.sin a :=
              mul_le_mul_of_nonneg_right hcoef hsina_nn
          _ ≤ (4 / 3 * (4 * Real.pi * δ / (L : ℝ))) * ((1 + Real.pi) * Real.sin q) :=
              mul_le_mul_of_nonneg_left hsina_le (by positivity)
          _ = 4 / 3 * (1 + Real.pi) * ((4 * Real.pi * δ / (L : ℝ)) * Real.sin q) := by ring
      have hgrid_cmp : |approxEigVal L δ n - spinApproxEnergy L K j| ≤
          (1 + Real.pi / 2) * spinApproxEnergyDeriv L K j := by
        rw [approxEigVal_def, spinApproxEnergy_def, spinApproxEnergyDeriv_def,
          show 2 - 2 * δ * Real.cos a - (2 - 2 * δ * Real.cos q) =
            2 * δ * (Real.cos q - Real.cos a) by ring,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]
        have hcos : |Real.cos q - Real.cos a| ≤ |a - q| * (Real.sin q + |a - q| / 2) := by
          rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
          have h1 : |Real.sin ((q - a) / 2)| ≤ |a - q| / 2 :=
            Real.abs_sin_le_abs.trans (by rw [abs_div, abs_two, abs_sub_comm])
          have h2 : |Real.sin ((q + a) / 2)| ≤ Real.sin q + |a - q| / 2 := by
            have hlip := Real.abs_sin_sub_sin_le ((q + a) / 2) q
            rw [show (q + a) / 2 - q = (a - q) / 2 by ring, abs_div, abs_two] at hlip
            have htri := abs_sub_abs_le_abs_sub (Real.sin ((q + a) / 2)) (Real.sin q)
            rw [abs_of_pos hsinq_pos] at htri; linarith
          linarith [mul_le_mul h2 h1 (abs_nonneg _) (by positivity)]
        have hinner : Real.sin q + |a - q| / 2 ≤ (1 + Real.pi / 2) * Real.sin q := by
          have := mul_le_mul_of_nonneg_left hsinq (by positivity : 0 ≤ Real.pi / 2)
          linarith [show Real.pi / 2 * (2 / (L : ℝ)) = (2 * Real.pi / (L : ℝ)) / 2 by ring]
        calc 2 * δ * |Real.cos q - Real.cos a|
            ≤ 2 * δ * ((2 * Real.pi / (L : ℝ)) * ((1 + Real.pi / 2) * Real.sin q)) :=
              mul_le_mul_of_nonneg_left (hcos.trans (mul_le_mul hdist hinner (by positivity)
                (by positivity))) (by positivity)
          _ = (1 + Real.pi / 2) * ((4 * Real.pi * δ / (L : ℝ)) * Real.sin q) := by ring
      have := abs_sub_le (spinOneBodyEigVal L K j) (approxEigVal L δ n) (spinApproxEnergy L K j)
      have : C₁ ≤ C := le_max_left _ _; dsimp only [C₁] at this; nlinarith
    · -- Lowest mode `n ∈ {0, 1}` (`j = 1`): `h_1` Neumann spectrum + Weyl's inequality.
      have hj_eq : j = 1 := by
        have : n < 2 := by omega
        dsimp only [n] at this; rw [eigModeIndex_def] at this; split_ifs at this <;> omega
      subst hj_eq
      have hweyl : |spinOneBodyEigVal L K 1 - hDeltaEigVal L 1 ⟨n, hn_lt⟩| ≤ 2 * (1 - δ) := by
        rw [spinOneBodyEigVal_of_lt hn_lt]; exact abs_hDeltaEigVal_sub_one_le hL hδ0 hδ1 ⟨n, hn_lt⟩
      have h1subδ : 2 * (1 - δ) ≤ Real.pi ^ 2 * (K : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
        rw [show δ = Real.cos (Real.pi * (K : ℝ) / (L : ℝ)) from deltaParam_def L K]
        linarith [one_sub_cos_le_sq_div_two (Real.pi * (K : ℝ) / (L : ℝ)),
          show (Real.pi * (K : ℝ) / (L : ℝ)) ^ 2 = Real.pi ^ 2 * (K : ℝ) ^ 2 / (L : ℝ) ^ 2 by ring]
      have hdiff1 : |hDeltaEigVal L 1 ⟨n, hn_lt⟩ - spinApproxEnergy L K 1| ≤
          (6 + (K : ℝ) ^ 2) * Real.pi ^ 2 / (L : ℝ) ^ 2 := by
        rw [hDeltaEigVal_one_eq hL ⟨n, hn_lt⟩, spinApproxEnergy_def]
        change |2 - 2 * Real.cos a - (2 - 2 * δ * Real.cos q)| ≤ _
        rw [show 2 - 2 * Real.cos a - (2 - 2 * δ * Real.cos q) =
            (2 * (1 - Real.cos a) - 2 * (1 - Real.cos q)) - 2 * (1 - δ) * Real.cos q by ring]
        have ha_le : a ≤ 4 / 3 * (Real.pi / (L : ℝ)) := by
          have hn1_r : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
          calc a ≤ Real.pi / ((L : ℝ) - 1) :=
                (div_le_div_iff_of_pos_right hL1).mpr (by nlinarith [Real.pi_pos])
            _ ≤ 4 / 3 * (Real.pi / (L : ℝ)) := by
                rw [show 4 / 3 * (Real.pi / (L : ℝ)) = 4 * Real.pi / (3 * (L : ℝ)) by ring,
                  div_le_div_iff₀ hL1 (by positivity)]; nlinarith [Real.pi_pos]
        have hcosa_le : 2 * (1 - Real.cos a) ≤ 2 * (Real.pi ^ 2 / (L : ℝ) ^ 2) := by
          have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ a) ha_le 2
          rw [show (4 / 3 * (Real.pi / (L : ℝ))) ^ 2 =
              16 / 9 * (Real.pi ^ 2 / (L : ℝ) ^ 2) by ring] at h2
          linarith [one_sub_cos_le_sq_div_two a, show (0 : ℝ) ≤ Real.pi ^ 2 / (L : ℝ) ^ 2 by
            positivity]
        have hcosq_le : 2 * (1 - Real.cos q) ≤ 4 * (Real.pi ^ 2 / (L : ℝ) ^ 2) := by
          linarith [one_sub_cos_le_sq_div_two q,
            show q ^ 2 = 4 * (Real.pi ^ 2 / (L : ℝ) ^ 2) by
              simp only [q, Nat.cast_one, mul_one]; ring]
        have hterm1 : |2 * (1 - Real.cos a) - 2 * (1 - Real.cos q)| ≤
            6 * (Real.pi ^ 2 / (L : ℝ) ^ 2) := by
          rw [abs_le]; constructor <;> linarith [Real.cos_le_one a, Real.cos_le_one q]
        have hterm2 : |2 * (1 - δ) * Real.cos q| ≤ Real.pi ^ 2 * (K : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (1 - δ))]
          exact (mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one q)).trans h1subδ
        linarith [abs_sub (2 * (1 - Real.cos a) - 2 * (1 - Real.cos q)) (2 * (1 - δ) * Real.cos q),
          show (6 + (K : ℝ) ^ 2) * Real.pi ^ 2 / (L : ℝ) ^ 2 =
            6 * (Real.pi ^ 2 / (L : ℝ) ^ 2) + Real.pi ^ 2 * (K : ℝ) ^ 2 / (L : ℝ) ^ 2 by ring]
      have hderiv_lb : 4 * Real.pi / (L : ℝ) ^ 2 ≤ spinApproxEnergyDeriv L K 1 := by
        rw [spinApproxEnergyDeriv_def]
        have hcoef : 2 * Real.pi / (L : ℝ) ≤ 4 * Real.pi * δ / (L : ℝ) := by
          rw [div_le_div_iff_of_pos_right hLpos]; nlinarith [Real.pi_pos]
        calc 4 * Real.pi / (L : ℝ) ^ 2 = (2 * Real.pi / (L : ℝ)) * (2 / (L : ℝ)) := by ring
          _ ≤ (4 * Real.pi * δ / (L : ℝ)) * Real.sin q :=
              mul_le_mul hcoef hsinq (by positivity) (by positivity)
      have htot : |spinOneBodyEigVal L K 1 - spinApproxEnergy L K 1| ≤
          C₂ * (4 * Real.pi / (L : ℝ) ^ 2) := by
        dsimp only [C₂]
        linarith [abs_sub_le (spinOneBodyEigVal L K 1) (hDeltaEigVal L 1 ⟨n, hn_lt⟩)
          (spinApproxEnergy L K 1),
          show (3 + (K : ℝ) ^ 2) * Real.pi / 2 * (4 * Real.pi / (L : ℝ) ^ 2) =
            Real.pi ^ 2 * (K : ℝ) ^ 2 / (L : ℝ) ^ 2 +
              (6 + (K : ℝ) ^ 2) * Real.pi ^ 2 / (L : ℝ) ^ 2 by ring]
      have : C₂ ≤ C := le_max_right _ _
      have : 0 ≤ C₂ := by dsimp only [C₂]; positivity
      nlinarith
  refine ⟨hderiv_pos, hmain, ?_⟩
  rw [abs_div, abs_of_pos hderiv_pos, div_le_iff₀ hderiv_pos]; exact hmain

end Proposition37

/-! ### 4. Transferred Eigenvector Bounds on `\mathcal{H}_{K,L}^{(1)}` -/

section TransferredBounds

/-- Uniform `1 / √(L - 1)` `ℓ^∞` bound on `spinOneBodyEigVec L K j`, transferred from
Proposition 3.3 (`prop_3_8_a_uniform`). -/
theorem abs_spinOneBodyEigVec_le (K : ℤ) :
    ∃ (C : ℝ) (L₀ : ℕ), 4 ≤ L₀ ∧ 0 < C ∧ ∀ {L : ℕ}, L₀ ≤ L →
      ∀ j ∈ Finset.Icc 1 (relMomentaSet L K).card, ∀ i : Fin (L - 1),
        ‖(spinOneBodyEigVec L K j).ofLp i‖ ≤ C / Real.sqrt ((L : ℝ) - 1) := by
  obtain ⟨C₀, L₀, hL₀, hprop⟩ := prop_3_8_a_uniform K
  refine ⟨max C₀ 1, L₀, hL₀, lt_of_lt_of_le one_pos (le_max_right _ _), fun {L} hLge j hj i ↦ ?_⟩
  have hL : 4 ≤ L := le_trans hL₀ hLge; rw [Finset.mem_Icc] at hj
  have hlt := eigModeIndex_lt (by omega) hj.1 hj.2
  rw [spinOneBodyEigVec_ofLp_of_lt hlt, Complex.norm_real, Real.norm_eq_abs]
  exact ((hprop hLge).2 ⟨eigModeIndex K j, hlt⟩ i).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- Boundary-site bound for the highest mode `j = L / 2` (when `L` and `K` are even),
transferred from Proposition 3.4 (`prop_3_8_b`). -/
theorem abs_spinOneBodyEigVec_last_zero {L : ℕ} (hL : 4 ≤ L) (hLe : Even L)
    {K : ℤ} (hKe : Even K) (hδ0 : 0 < deltaParam L K) :
    ‖(spinOneBodyEigVec L K (L / 2)).ofLp ⟨0, by omega⟩‖ ≤
      Real.pi / ((L : ℝ) - 1) ^ (3 / 2 : ℝ) := by
  rcases hLe with ⟨q, rfl⟩
  have hidx : eigModeIndex K ((q + q) / 2) = q + q - 2 := by
    rw [eigModeIndex_def, ite_eq_left hKe]; omega
  have hlt : eigModeIndex K ((q + q) / 2) < q + q - 1 := by omega
  rw [spinOneBodyEigVec_ofLp_of_lt hlt, Complex.norm_real, Real.norm_eq_abs]
  have hbound := prop_3_8_b hL hδ0 (deltaParam_le_one (q + q) K)
    (n := ⟨eigModeIndex K ((q + q) / 2), hlt⟩) (by dsimp; omega)
  have hnum : ((q + q : ℕ) : ℝ) - 1 - (eigModeIndex K ((q + q) / 2) : ℝ) = 1 := by
    rw [hidx, Nat.cast_sub (by omega : 2 ≤ q + q)]; push_cast; ring
  simpa only [hnum, one_mul] using hbound

end TransferredBounds

end Papers.arxiv_2610_17883
