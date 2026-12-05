module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Nguyen Hoang Pham,
   Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran, and Quyen Phuong Le, "Hidden Convexity in
   Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming
   Approach", arXiv:2610.36350 (v2), https://arxiv.org/abs/2610.36350.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_36350.CholeskySpectralSOCP

import Mathlib.Analysis.Matrix.Order

/-!
# Model Extensions: Multi-Factor Risk, Period-Block Shocks, and Market Impact

This module formalizes `\label{sec:ext}` of `arXiv:2610.36350v2`
(`research_v2.tex`), establishing that the Cholesky–spectral
simultaneous diagonalisation (`\label{thm:joint-diag}`) and closed-form box-bounded SOCP duality
gap bound (`\label{thm:socp-exact}(b)`, `\label{eq:err-bound}`) extend to three structural
generalizations of the baseline model:

1. **Multi-factor thermal risk (`\label{sec:ext}`)**: replacing the single Arrhenius factor with
   an `r`-factor covariance `Σ = B Bᵀ + diag(dDiag)` (`B ∈ ℝ^{d×r}`, `dDiag ≥ 0`) preserves
   positive semidefiniteness, positive definiteness when `dDiag > 0`, simultaneous
   Cholesky–spectral diagonalisation, and the closed-form SOCP relaxation error bound
   (`multiFactorRiskMatrix`, `multiFactorRiskMatrix_posSemidef`, `multiFactorRiskMatrix_posDef`,
   `multiFactor_simultaneous_diagonalization`, `multiFactor_socp_duality_gap_bound`,
   `multiFactor_socp_duality_gap_bound_of_isCompact`).
2. **Period-specific independent thermal shocks (`\label{sec:ext}`)**: when each planning period
   `t ∈ Fin T` carries its own covariance block `SigmaPeriod t ∈ 𝕊₊^K`, the horizon risk matrix
   `blockPeriodRiskMatrix SigmaPeriod` on `Fin (T * K)` decomposes additively across period slices
   `periodSlice x t`, remains positive semidefinite, and admits period-wise Cholesky–spectral
   diagonalisation (`quadForm_blockPeriodRiskMatrix`, `blockPeriodRiskMatrix_posSemidef`,
   `blockPeriod_simultaneous_diagonalization`).
3. **Positive market impact `β > 0` (`\label{sec:ext}`)**: for `H = H_store + β v vᵀ`
   (`coAllocationCostMatrix Hstore β v`) with `H_store ∈ 𝕊₊₊ᵈ` and `β ≥ 0` (including `β > 0`),
   positive definiteness of `H`, simultaneous Cholesky–spectral diagonalisation, and the
   `β`-dependent `R_T` SOCP error bound hold unchanged (`marketImpact_simultaneous_diagonalization`,
   `marketImpact_socp_duality_gap_bound_of_isCompact`).

## Main declarations

- Multi-factor risk: `multiFactorRiskMatrix`, `multiFactorRiskMatrix_def`,
  `multiFactorRiskMatrix_apply`, `posSemidef_mul_transpose_self`,
  `multiFactorRiskMatrix_posSemidef`, `multiFactorRiskMatrix_posDef`,
  `multiFactor_simultaneous_diagonalization`, `multiFactor_socp_duality_gap_bound`,
  `multiFactor_socp_duality_gap_bound_of_isCompact`.
- Period-block risk: `blockPeriodRiskMatrix`, `periodSlice`, `quadForm_blockPeriodRiskMatrix`,
  `blockPeriodRiskMatrix_posSemidef`, `blockPeriod_simultaneous_diagonalization`.
- Market impact: `marketImpact_simultaneous_diagonalization`,
  `marketImpact_socp_duality_gap_bound_of_isCompact`.

## Source correspondence

- `\label{sec:ext}`: `multiFactorRiskMatrix`, `multiFactor_simultaneous_diagonalization`,
  `multiFactor_socp_duality_gap_bound`, `multiFactor_socp_duality_gap_bound_of_isCompact`,
  `blockPeriodRiskMatrix`, `quadForm_blockPeriodRiskMatrix`,
  `blockPeriod_simultaneous_diagonalization`, `marketImpact_simultaneous_diagonalization`,
  `marketImpact_socp_duality_gap_bound_of_isCompact`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2610_36350

noncomputable section

/-! ### Extensions (`\label{sec:ext}`): Multi-Factor, Period-Block, and Market-Impact -/

section Extensions

/-- Multi-factor thermal risk matrix `Σ = B * Bᵀ + diag(dDiag)` for factor loading matrix
`B : Matrix (Fin d) (Fin r) ℝ` and idiosyncratic diagonal `dDiag : Fin d → ℝ`
(`\label{sec:ext}`). -/
def multiFactorRiskMatrix {d r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ) (dDiag : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  B * Bᵀ + Matrix.diagonal dDiag

/-- Definitional unfolding of `multiFactorRiskMatrix`. -/
lemma multiFactorRiskMatrix_def {d r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ) (dDiag : Fin d → ℝ) :
    multiFactorRiskMatrix B dDiag = B * Bᵀ + Matrix.diagonal dDiag := rfl

@[simp, grind =]
lemma multiFactorRiskMatrix_apply {d r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ) (dDiag : Fin d → ℝ)
    (i j : Fin d) :
    multiFactorRiskMatrix B dDiag i j = (B * Bᵀ) i j + Matrix.diagonal dDiag i j := rfl

/-- `B * Bᵀ` is positive semidefinite for any `B : Matrix (Fin d) (Fin r) ℝ`. -/
theorem posSemidef_mul_transpose_self {d r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ) :
    (B * Bᵀ).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose B
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- `multiFactorRiskMatrix B dDiag` is positive semidefinite whenever `dDiag ≥ 0`. -/
theorem multiFactorRiskMatrix_posSemidef {d r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ)
    {dDiag : Fin d → ℝ} (hd : ∀ j, 0 ≤ dDiag j) :
    (multiFactorRiskMatrix B dDiag).PosSemidef := by
  rw [multiFactorRiskMatrix_def]
  exact (posSemidef_mul_transpose_self B).add (Matrix.posSemidef_diagonal_iff.mpr hd)

/-- `multiFactorRiskMatrix B dDiag` is positive definite whenever `dDiag > 0`. -/
theorem multiFactorRiskMatrix_posDef {d r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ)
    {dDiag : Fin d → ℝ} (hd : ∀ j, 0 < dDiag j) :
    (multiFactorRiskMatrix B dDiag).PosDef := by
  rw [multiFactorRiskMatrix_def]
  exact posSemidef_add_posDef (posSemidef_mul_transpose_self B)
    (Matrix.posDef_diagonal_iff.mpr hd)

/-- **Multi-factor simultaneous diagonalisation (`\label{sec:ext}`)**:
for any `r`-factor risk matrix `Σ = B Bᵀ + diag(dDiag)` with `dDiag ≥ 0` and any `H ∈ 𝕊₊₊ᵈ`,
`\label{thm:joint-diag}` (`simultaneous_diagonalization_of_posDef_posSemidef`) applies verbatim. -/
theorem multiFactor_simultaneous_diagonalization {d r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ)
    {dDiag : Fin d → ℝ} (hd : ∀ j, 0 ≤ dDiag j) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    ∃ (T Tinv : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      Tinv * T = 1 ∧ T * Tinv = 1 ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        quadForm H x = ‖Tinv.toEuclideanLin x‖ ^ 2 ∧
        quadForm (multiFactorRiskMatrix B dDiag) x =
          ∑ j : Fin d, lam j * ((Tinv.toEuclideanLin x).ofLp j) ^ 2) :=
  simultaneous_diagonalization_of_posDef_posSemidef (multiFactorRiskMatrix_posSemidef B hd) hH

/-- **Multi-factor SOCP error bound (`\label{sec:ext}`)**:
for any agent whose risk matrix has the multi-factor form `p.sigma = multiFactorRiskMatrix B dDiag`
(`dDiag ≥ 0`) and `p.costMat.PosDef`, the closed-form box-bounded SOCP duality gap bound
`0 ≤ ψ(ρ) - ψ_relax(ρ) ≤ RT² ∑_{j ∈ J₋(ρ)} |λ_j - ρ|` remains valid. -/
theorem multiFactor_socp_duality_gap_bound {d r : ℕ} (p : AgentParams d)
    (B : Matrix (Fin d) (Fin r) ℝ) {dDiag : Fin d → ℝ} (hd : ∀ j, 0 ≤ dDiag j)
    (hSigma : p.sigma = multiFactorRiskMatrix B dDiag) (hH : p.costMat.PosDef)
    {RT ρ : ℝ} (hne : p.feasible.Nonempty)
    (hRT : ∀ x ∈ p.feasible, ∀ j : Fin d,
      |((choleskySpectralDiag
        (hSigma ▸ multiFactorRiskMatrix_posSemidef B hd) hH).toDiag x).ofLp j| ≤ RT)
    (hbdd : BddBelow (p.dinkelbachObjective ρ '' p.feasible)) :
    let D := choleskySpectralDiag (hSigma ▸ multiFactorRiskMatrix_posSemidef B hd) hH
    0 ≤ dinkelbachValue p ρ - socpBoundedValue p D RT ρ ∧
      dinkelbachValue p ρ - socpBoundedValue p D RT ρ ≤
        RT ^ 2 * ∑ j ∈ negEigenIndexSet D.eigenvalues ρ, |D.eigenvalues j - ρ| :=
  socp_bounded_duality_gap_bound p _ hne hRT hbdd

/-- **Compactness-derived multi-factor SOCP error bound (`\label{sec:ext}`)**:
on any nonempty compact `p.feasible` in positive dimension `d`, setting
`RT := maxTransformedInfNorm p D` yields the multi-factor SOCP duality gap bound directly from
compactness. -/
theorem multiFactor_socp_duality_gap_bound_of_isCompact {d r : ℕ} [NeZero d] (p : AgentParams d)
    (B : Matrix (Fin d) (Fin r) ℝ) {dDiag : Fin d → ℝ} (hd : ∀ j, 0 ≤ dDiag j)
    (hSigma : p.sigma = multiFactorRiskMatrix B dDiag) (hH : p.costMat.PosDef)
    (hcomp : IsCompact p.feasible) (hne : p.feasible.Nonempty) (ρ : ℝ) :
    let D := choleskySpectralDiag (hSigma ▸ multiFactorRiskMatrix_posSemidef B hd) hH
    let RT := maxTransformedInfNorm p D
    0 ≤ dinkelbachValue p ρ - socpBoundedValue p D RT ρ ∧
      dinkelbachValue p ρ - socpBoundedValue p D RT ρ ≤
        RT ^ 2 * ∑ j ∈ negEigenIndexSet D.eigenvalues ρ, |D.eigenvalues j - ρ| :=
  socp_duality_gap_bound_of_isCompact p _ hcomp hne ρ

/-- Period-specific block-diagonal risk covariance matrix on `Fin (T * K)` (`\label{sec:ext}`):
entry `(i, j)` equals `SigmaPeriod (i / K) (i % K) (j % K)` when `i` and `j` belong to the same
planning period (`i / K = j / K`), and `0` otherwise. -/
def blockPeriodRiskMatrix {T K : ℕ} [NeZero K]
    (SigmaPeriod : Fin T → Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin (T * K)) (Fin (T * K)) ℝ :=
  Matrix.of fun i j ↦
    let ti : ℕ := i.1 / K
    let tj : ℕ := j.1 / K
    if h : ti = tj ∧ ti < T then
      SigmaPeriod ⟨ti, h.2⟩ ⟨i.1 % K, Nat.mod_lt _ (NeZero.pos K)⟩
        ⟨j.1 % K, Nat.mod_lt _ (NeZero.pos K)⟩
    else 0

private lemma div_lt_of_fin_mul {T K : ℕ} (i : Fin (T * K)) : i.1 / K < T := by
  rcases eq_or_ne K 0 with rfl | hK
  · exact absurd i.2 (by simp)
  · exact Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, i.2])

/-- Period slice `x_t ∈ EuclideanSpace ℝ (Fin K)` of a horizon vector
`x ∈ EuclideanSpace ℝ (Fin (T * K))`. -/
def periodSlice {T K : ℕ} (x : EuclideanSpace ℝ (Fin (T * K))) (t : Fin T) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k : Fin K ↦
    x.ofLp ⟨t.1 * K + k.1, by
      have ht : t.1 + 1 ≤ T := t.2
      calc t.1 * K + k.1 < t.1 * K + K := Nat.add_lt_add_left k.2 _
        _ = (t.1 + 1) * K := by ring
        _ ≤ T * K := Nat.mul_le_mul_right K ht⟩

private lemma mul_add_div_lt {t k K : ℕ} (hk : k < K) : (t * K + k) / K = t := by
  rw [Nat.mul_comm t K, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le k) hk),
    Nat.div_eq_of_lt hk, Nat.add_zero]

private lemma mul_add_mod_lt {t k K : ℕ} (hk : k < K) : (t * K + k) % K = k := by
  rw [Nat.mul_comm t K, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

/-- **Period-wise quadratic decomposition (`\label{sec:ext}`)**:
the quadratic form of `blockPeriodRiskMatrix SigmaPeriod` splits into the sum of per-period
quadratic forms `∑ t : Fin T, quadForm (SigmaPeriod t) (periodSlice x t)`. -/
theorem quadForm_blockPeriodRiskMatrix {T K : ℕ} [NeZero K]
    (SigmaPeriod : Fin T → Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin (T * K))) :
    quadForm (blockPeriodRiskMatrix SigmaPeriod) x =
      ∑ t : Fin T, quadForm (SigmaPeriod t) (periodSlice x t) := by
  have hKpos : 0 < K := NeZero.pos K
  let e : Fin T × Fin K ≃ Fin (T * K) :=
    { toFun := fun tk ↦ ⟨tk.1.1 * K + tk.2.1, by
        calc tk.1.1 * K + tk.2.1 < tk.1.1 * K + K := Nat.add_lt_add_left tk.2.2 _
          _ = (tk.1.1 + 1) * K := by ring
          _ ≤ T * K := Nat.mul_le_mul_right K tk.1.2⟩
      invFun := fun i ↦ (⟨i.1 / K, div_lt_of_fin_mul i⟩, ⟨i.1 % K, Nat.mod_lt _ hKpos⟩)
      left_inv := fun ⟨t, k⟩ ↦ by
        ext <;> dsimp
        · exact mul_add_div_lt k.2
        · exact mul_add_mod_lt k.2
      right_inv := fun i ↦ by
        ext; dsimp
        rw [Nat.mul_comm, Nat.div_add_mod] }
  rw [quadForm_eq_sum]
  simp_rw [quadForm_eq_sum]
  rw [← e.sum_comp]
  simp_rw [← e.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hdiv1 : (t.1 * K + k₁.1) / K = t.1 := mul_add_div_lt k₁.2
    have hdiv2 : (t.1 * K + k₂.1) / K = t.1 := mul_add_div_lt k₂.2
    have hmod1 : (t.1 * K + k₁.1) % K = k₁.1 := mul_add_mod_lt k₁.2
    have hmod2 : (t.1 * K + k₂.1) % K = k₂.1 := mul_add_mod_lt k₂.2
    have he1 : (e (t, k₁)).1 = t.1 * K + k₁.1 := rfl
    have he2 : (e (t, k₂)).1 = t.1 * K + k₂.1 := rfl
    simp only [blockPeriodRiskMatrix, Matrix.of_apply, he1, he2]
    split_ifs with hif
    · have ht_eq : (⟨(t.1 * K + k₁.1) / K, hif.2⟩ : Fin T) = t := Fin.ext hdiv1
      have hk1_eq : (⟨(t.1 * K + k₁.1) % K, Nat.mod_lt _ hKpos⟩ : Fin K) = k₁ := Fin.ext hmod1
      have hk2_eq : (⟨(t.1 * K + k₂.1) % K, Nat.mod_lt _ hKpos⟩ : Fin K) = k₂ := Fin.ext hmod2
      rw [ht_eq, hk1_eq, hk2_eq]
      rfl
    · exfalso
      exact hif ⟨by rw [hdiv1, hdiv2], by rw [hdiv1]; exact t.2⟩
  · intro t' _ ht'
    refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
    have hdiv1 : (t.1 * K + k₁.1) / K = t.1 := mul_add_div_lt k₁.2
    have hdiv2 : (t'.1 * K + k₂.1) / K = t'.1 := mul_add_div_lt k₂.2
    have he1 : (e (t, k₁)).1 = t.1 * K + k₁.1 := rfl
    have he2 : (e (t', k₂)).1 = t'.1 * K + k₂.1 := rfl
    simp only [blockPeriodRiskMatrix, Matrix.of_apply, he1, he2]
    split_ifs with hif
    · exfalso
      rw [hdiv1, hdiv2] at hif
      exact ht' (Fin.ext hif.1.symm)
    · ring
  · intro ht; exact absurd (Finset.mem_univ t) ht

/-- Positive semidefiniteness of `blockPeriodRiskMatrix` when every period block is PSD. -/
theorem blockPeriodRiskMatrix_posSemidef {T K : ℕ} [NeZero K]
    {SigmaPeriod : Fin T → Matrix (Fin K) (Fin K) ℝ}
    (hpsd : ∀ t, (SigmaPeriod t).PosSemidef) :
    (blockPeriodRiskMatrix SigmaPeriod).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, blockPeriodRiskMatrix, Matrix.of_apply]
    by_cases h₁ : j.1 / K = i.1 / K ∧ j.1 / K < T
    · have h₂ : i.1 / K = j.1 / K ∧ i.1 / K < T := ⟨h₁.1.symm, h₁.1 ▸ h₁.2⟩
      split_ifs
      · have ht_eq : (⟨j.1 / K, h₁.2⟩ : Fin T) = ⟨i.1 / K, h₂.2⟩ := Fin.ext h₁.1
        rw [ht_eq]
        have hsym := (hpsd ⟨i.1 / K, h₂.2⟩).isHermitian.eq
        have hentry := congrFun (congrFun hsym ⟨i.1 % K, Nat.mod_lt _ (NeZero.pos K)⟩)
          ⟨j.1 % K, Nat.mod_lt _ (NeZero.pos K)⟩
        simpa [Matrix.conjTranspose_apply, star_trivial] using hentry
    · have h₂ : ¬(i.1 / K = j.1 / K ∧ i.1 / K < T) := fun h ↦
        h₁ ⟨h.1.symm, h.1 ▸ h.2⟩
      split_ifs
      rfl
  · simp only [star_trivial]
    let x : EuclideanSpace ℝ (Fin (T * K)) := WithLp.toLp 2 v
    have hq : v ⬝ᵥ (blockPeriodRiskMatrix SigmaPeriod).mulVec v =
        quadForm (blockPeriodRiskMatrix SigmaPeriod) x := (quadForm_eq_dotProduct _ x).symm
    rw [hq, quadForm_blockPeriodRiskMatrix]
    exact Finset.sum_nonneg fun t _ ↦ quadForm_nonneg (hpsd t) (periodSlice x t)

/-- **Period-wise simultaneous Cholesky–spectral diagonalisation (`\label{sec:ext}`)**:
when each planning period `t : Fin T` has risk covariance `SigmaPeriod t ∈ 𝕊₊^K` and cost matrix
`HPeriod t ∈ 𝕊₊₊^K`, each period `t` admits an invertible transform `T_t` (`Tinv_t * T_t = 1`) and
nonnegative generalized eigenvalues `lam_t ≥ 0` diagonalizing `(SigmaPeriod t, HPeriod t)` on the
period slice `periodSlice x t`, decomposing both horizon quadratic forms additively across
`Fin T`. -/
theorem blockPeriod_simultaneous_diagonalization {T K : ℕ} [NeZero K]
    {SigmaPeriod HPeriod : Fin T → Matrix (Fin K) (Fin K) ℝ}
    (hpsd : ∀ t, (SigmaPeriod t).PosSemidef) (hpd : ∀ t, (HPeriod t).PosDef) :
    ∃ (Tmat Tinv : Fin T → Matrix (Fin K) (Fin K) ℝ) (lam : Fin T → Fin K → ℝ),
      (∀ t, Tinv t * Tmat t = 1 ∧ Tmat t * Tinv t = 1 ∧ ∀ k, 0 ≤ lam t k) ∧
      ∀ x : EuclideanSpace ℝ (Fin (T * K)),
        quadForm (blockPeriodRiskMatrix HPeriod) x =
          ∑ t : Fin T, ‖(Tinv t).toEuclideanLin (periodSlice x t)‖ ^ 2 ∧
        quadForm (blockPeriodRiskMatrix SigmaPeriod) x =
          ∑ t : Fin T, ∑ k : Fin K,
            lam t k * (((Tinv t).toEuclideanLin (periodSlice x t)).ofLp k) ^ 2 := by
  let D : ∀ t : Fin T, CholeskySpectralDiag K (SigmaPeriod t) (HPeriod t) :=
    fun t ↦ choleskySpectralDiag (hpsd t) (hpd t)
  refine ⟨fun t ↦ (D t).transform, fun t ↦ (D t).transformInv, fun t ↦ (D t).eigenvalues,
    fun t ↦ ⟨(D t).transformInv_mul_transform, (D t).transform_mul_transformInv,
      (D t).eigenvalues_nonneg⟩,
    fun x ↦ ⟨?_, ?_⟩⟩
  · rw [quadForm_blockPeriodRiskMatrix]
    exact Finset.sum_congr rfl fun t _ ↦ (D t).quadForm_cost_eq_norm_toDiag_sq (periodSlice x t)
  · rw [quadForm_blockPeriodRiskMatrix]
    exact Finset.sum_congr rfl fun t _ ↦ (D t).quadForm_sigma_eq_sum_toDiag (periodSlice x t)

/-- **Positive market impact `β > 0` (`\label{sec:ext}`)**:
for `H_store ∈ 𝕊₊₊ᵈ`, `β ≥ 0` (including `β > 0`), `v ∈ ℝᵈ`, and `Σ ∈ 𝕊₊ᵈ`, the co-allocation
matrix `H = H_store + β v vᵀ` remains positive definite and admits simultaneous Cholesky–spectral
diagonalisation. -/
theorem marketImpact_simultaneous_diagonalization {d : ℕ}
    {SigmaMat Hstore : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaMat.PosSemidef) (hH : Hstore.PosDef) {β : ℝ} (hβ : 0 ≤ β) (v : Fin d → ℝ) :
    ∃ (T Tinv : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      Tinv * T = 1 ∧ T * Tinv = 1 ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        quadForm (coAllocationCostMatrix Hstore β v) x = ‖Tinv.toEuclideanLin x‖ ^ 2 ∧
        quadForm SigmaMat x = ∑ j : Fin d, lam j * ((Tinv.toEuclideanLin x).ofLp j) ^ 2) :=
  simultaneous_diagonalization_of_posDef_posSemidef hSigma (coAllocationCostMatrix_posDef hH hβ v)

/-- **Market-impact SOCP error bound with `β`-dependent `R_T` (`\label{sec:ext}`)**:
when `p.costMat = coAllocationCostMatrix Hstore β v` with `Hstore.PosDef`, `0 ≤ β`, and
`p.sigma.PosSemidef` on nonempty compact `p.feasible`, the box-bounded SOCP error bound holds with
`RT := maxTransformedInfNorm p D` depending on `(Hstore, β, v)`. -/
theorem marketImpact_socp_duality_gap_bound_of_isCompact {d : ℕ} [NeZero d] (p : AgentParams d)
    {Hstore : Matrix (Fin d) (Fin d) ℝ} (hSigma : p.sigma.PosSemidef) (hH : Hstore.PosDef)
    {β : ℝ} (hβ : 0 ≤ β) (v : Fin d → ℝ)
    (hCost : p.costMat = coAllocationCostMatrix Hstore β v)
    (hcomp : IsCompact p.feasible) (hne : p.feasible.Nonempty) (ρ : ℝ) :
    let D := choleskySpectralDiag hSigma (hCost ▸ coAllocationCostMatrix_posDef hH hβ v)
    let RT := maxTransformedInfNorm p D
    0 ≤ dinkelbachValue p ρ - socpBoundedValue p D RT ρ ∧
      dinkelbachValue p ρ - socpBoundedValue p D RT ρ ≤
        RT ^ 2 * ∑ j ∈ negEigenIndexSet D.eigenvalues ρ, |D.eigenvalues j - ρ| :=
  socp_duality_gap_bound_of_isCompact p _ hcomp hne ρ

end Extensions

end

end Papers.arxiv_2610_36350
