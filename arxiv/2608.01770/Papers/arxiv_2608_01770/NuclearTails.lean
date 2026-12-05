module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01770.Indistinguishability
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Normalized Nuclear Norm and Ginibre / Wishart Tail Bounds (Section 4.1.1)

This module formalizes the normalized nuclear-norm functional `T(G)`, the low-rank upper bound,
Schatten 1-2-4 interpolation, the Ginibre fourth moment and nuclear-norm lower tail
(`lem:ginibre-nuclear`), submatrix/diagonal nuclear-norm compression (`eq:block-nuclear`), and the
base Wishart nuclear tail (`eq:nuclear-high-base`) from Section 4.1 of *Fidelity Estimation to a
Known Quantum State Is Nearly Quadratic in the Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and
Sunghyeon Jo).

## Main definitions

* `sqrtTraceFunc`: the spectral functional `T_r(ρ) = (1 / √r) tr(√ρ)`.
* `normalizedNuclear`: the normalized nuclear-norm functional `T(G) = ‖G‖_* / (√r ‖G‖_F)`
  (`eq:T-def`).
* `avgPureState`: `k`-copy average pure state `𝔼_{G ~ μ} |ψ_G⟩⟨ψ_G|^{⊗k}` under a matrix prior.

## Main results

* `rootFidelity_maximallyMixed_eq_sqrtTraceFunc`, `sqrtTraceFunc_eq_normalizedNuclear`:
  `F(ρ_G, I_r / r) = T_r(ρ_G) = T(G)` (`eq:T-def`).
* `normalizedNuclear_le_sqrt_of_rank_le`: low-rank upper bound `T(G) ≤ √α` (`eq:low-T`).
* `schatten_124_interpolation`, `ginibre_fourth_moment`, `ginibre_nuclear_norm_tail`: Schatten
  1-2-4 interpolation (`eq:schatten-interp`), Ginibre fourth moment (`eq:ginibre-fourth-moment`),
  and the Ginibre nuclear-norm lower tail (`lem:ginibre-nuclear`).
* `wishart_block_nuclear_lower`, `wishartBaseLaw_nuclear_tail`: nuclear-norm compression
  (`eq:block-nuclear`) and base-law nuclear tail (`eq:nuclear-high-base`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

/-! ### Normalized nuclear-norm functional (`eq:T-def`) and low-rank bound (`eq:low-T`) -/

section NuclearFunctional

/-- The spectral functional `T_r(ρ) = (1 / √r) tr(√ρ)` (`eq:T-def`, `sec:consequences`). -/
noncomputable def sqrtTraceFunc (r : ℕ) (ρ : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  (CFC.sqrt ρ).trace.re / Real.sqrt (r : ℝ)

theorem sqrtTraceFunc_eq (r : ℕ) (ρ : Matrix (Fin r) (Fin r) ℂ) :
    sqrtTraceFunc r ρ = (CFC.sqrt ρ).trace.re / Real.sqrt (r : ℝ) := by
  unfold sqrtTraceFunc; rfl

/-- The normalized nuclear-norm functional `T(G) = ‖G‖_* / (√r ‖G‖_F)` (`eq:T-def`). -/
noncomputable def normalizedNuclear {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  G.traceNorm / (Real.sqrt (r : ℝ) * ‖matrixVec G‖)

theorem normalizedNuclear_eq {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) :
    normalizedNuclear G = G.traceNorm / (Real.sqrt (r : ℝ) * ‖matrixVec G‖) := by
  unfold normalizedNuclear; rfl

/-- The `k`-copy average pure state `𝔼_{G ~ μ} |ψ_G⟩⟨ψ_G|^{⊗k}` under a prior `μ` on matrices. -/
noncomputable def avgPureState {r : ℕ} (μ : Measure (Matrix (Fin r) (Fin r) ℂ)) (k : ℕ) :
    Matrix (Fin k → Fin r × Fin r) (Fin k → Fin r × Fin r) ℂ :=
  matrixIntegral (fun G ↦ tensorPowMatrix (pureState (normalizedVec G)) k) μ

/-- Definitional unfolding of `avgPureState`. -/
theorem avgPureState_eq {r : ℕ} (μ : Measure (Matrix (Fin r) (Fin r) ℂ)) (k : ℕ) :
    avgPureState μ k =
      matrixIntegral (fun G ↦ tensorPowMatrix (pureState (normalizedVec G)) k) μ := by
  unfold avgPureState; rfl

theorem traceNorm_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    (U * A).traceNorm = A.traceNorm := by
  unfold Matrix.traceNorm
  have hU' : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU', Matrix.one_mul]

theorem traceNorm_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    (A * V).traceNorm = A.traceNorm := by
  have hVh : Vᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  rw [← Matrix.traceNorm_conjTranspose (A * V), Matrix.conjTranspose_mul,
    traceNorm_unitary_mul hVh, Matrix.traceNorm_conjTranspose]

theorem normalizedNuclear_smul_phase {r : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (G : Matrix (Fin r) (Fin r) ℂ) :
    normalizedNuclear (c • G) = normalizedNuclear G := by
  simp [normalizedNuclear, Matrix.traceNorm_smul, matrixVec_smul, norm_smul, hc]

/-- Scalar homogeneity of the matrix square root for nonnegative real scalars. -/
theorem cfc_sqrt_smul_posSemidef {r : ℕ}
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.PosSemidef) :
    CFC.sqrt ((c : ℂ) • A) = (Real.sqrt c : ℂ) • CFC.sqrt A := by
  have h1 : ((c : ℂ) • A).PosSemidef := by
    simpa [Complex.real_smul] using hA.smul hc
  have h2 : ((Real.sqrt c : ℂ) • CFC.sqrt A).PosSemidef := by
    have hsq := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    simpa [Complex.real_smul] using hsq.smul (Real.sqrt_nonneg c)
  refine (CFC.sqrt_eq_iff _ _ h1.nonneg h2.nonneg).mpr ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- For a PSD matrix `H`, `tr(√H).re = ∑ i, √(hH.eigenvalues i)`. -/
theorem re_trace_cfc_sqrt_eq_sum_sqrt_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    (CFC.sqrt H).trace.re = ∑ i : ι, Real.sqrt (hH.isHermitian.eigenvalues i) := by
  let U : Matrix ι ι ℂ := (hH.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hH.isHermitian.eigenvectorUnitary.2
  have hU1 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hspec : H = U * Matrix.diagonal (fun i ↦ (hH.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hH.isHermitian.spectral_theorem
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (hH.isHermitian.eigenvalues i) : ℂ))
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
  have hsq : (U * D * Uᴴ) * (U * D * Uᴴ) = H := by
    calc
      (U * D * Uᴴ) * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (hH.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
          congr 2
          ext i j
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          split_ifs with h
          · subst h; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hH.eigenvalues_nonneg i)]
          · rfl
      _ = H := hspec.symm
  have hsqrt : CFC.sqrt H = U * D * Uᴴ :=
    (CFC.sqrt_eq_iff H (U * D * Uᴴ) hH.nonneg (hD_psd.mul_mul_conjTranspose_same U).nonneg).mpr hsq
  rw [hsqrt, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

/-- Singular-value formula: `G.traceNorm = ∑ i, √(λ_i(G * Gᴴ))`. -/
theorem traceNorm_eq_sum_sqrt_eigenvalues_mul_conjTranspose {r : ℕ}
    (G : Matrix (Fin r) (Fin r) ℂ) :
    G.traceNorm =
      ∑ i : Fin r,
        Real.sqrt ((Matrix.posSemidef_self_mul_conjTranspose G).isHermitian.eigenvalues i) := by
  rw [← Matrix.traceNorm_conjTranspose G]
  unfold Matrix.traceNorm
  rw [Matrix.conjTranspose_conjTranspose]
  exact re_trace_cfc_sqrt_eq_sum_sqrt_eigenvalues (Matrix.posSemidef_self_mul_conjTranspose G)

/-- **Equation `eq:T-def` (Part 1)**: `F(ρ, I_r / r) = T_r(ρ)` for any `r × r` matrix `ρ`. -/
theorem rootFidelity_maximallyMixed_eq_sqrtTraceFunc {r : ℕ} (hr : 0 < r)
    (ρ : Matrix (Fin r) (Fin r) ℂ) :
    rootFidelity ρ (((r : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) = sqrtTraceFunc r ρ := by
  unfold rootFidelity sqrtTraceFunc
  have hsqrt :
      CFC.sqrt (((r : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) =
        (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    have hcast : ((r : ℝ)⁻¹ : ℂ) = (((r : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, cfc_sqrt_smul_posSemidef (by positivity) Matrix.PosSemidef.one, CFC.sqrt_one,
      Real.sqrt_inv]
  rw [hsqrt, Matrix.mul_smul, Matrix.mul_one, Matrix.traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity),
    traceNorm_eq_re_trace_of_posSemidef (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)),
    div_eq_inv_mul]

/-- **Equation `eq:T-def` (Part 2)**: `T_r(ρ_G) = T(G) = ‖G‖_* / (√r ‖G‖_F)`. -/
theorem sqrtTraceFunc_eq_normalizedNuclear {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) :
    sqrtTraceFunc r (partialTraceRight (pureState (normalizedVec G))) = normalizedNuclear G := by
  unfold sqrtTraceFunc normalizedNuclear
  rw [partialTraceRight_pureState_normalizedVec,
    cfc_sqrt_smul_posSemidef (by positivity) (Matrix.posSemidef_self_mul_conjTranspose G),
    Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _), Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr : (CFC.sqrt (G * Gᴴ)).trace.re = G.traceNorm := by
    rw [← Matrix.traceNorm_conjTranspose G]
    unfold Matrix.traceNorm
    rw [Matrix.conjTranspose_conjTranspose]
  rw [htr]
  ring

/-- Cauchy--Schwarz bound `‖G‖_* ≤ √r ‖G‖_F` (and `‖G‖_* ≥ ‖G‖_F`). -/
theorem traceNorm_le_sqrt_mul_frobenius {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) :
    G.traceNorm ≤ Real.sqrt (r : ℝ) * ‖matrixVec G‖ := by
  have H := Matrix.posSemidef_self_mul_conjTranspose G
  rw [traceNorm_eq_sum_sqrt_eigenvalues_mul_conjTranspose G]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (H.isHermitian.eigenvalues i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hsum_sq : ∑ i : Fin r, (Real.sqrt (H.isHermitian.eigenvalues i)) ^ 2 =
    ‖matrixVec G‖ ^ 2 := by
    have htr := H.isHermitian.trace_eq_sum_eigenvalues
    rw [norm_matrixVec_sq_eq_trace, htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.sq_sqrt (H.eigenvalues_nonneg i), RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re]
  rw [hsum_sq] at hcs
  have hlhs_nn : 0 ≤ ∑ i : Fin r, Real.sqrt (H.isHermitian.eigenvalues i) :=
    Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _
  have hsq : (∑ i : Fin r, Real.sqrt (H.isHermitian.eigenvalues i)) ^ 2 ≤
      (Real.sqrt (r : ℝ) * ‖matrixVec G‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    exact hcs
  nlinarith [mul_nonneg (Real.sqrt_nonneg (r : ℝ)) (norm_nonneg (matrixVec G))]

/-- Continuity of the nuclear norm `Z ↦ ‖Z‖_*` on `n × n` complex matrices. -/
theorem continuous_traceNorm (n : ℕ) :
    Continuous (fun Z : Matrix (Fin n) (Fin n) ℂ ↦ Z.traceNorm) := by
  rw [continuous_iff_continuousAt]
  intro X
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcont0 : Continuous (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ ‖matrixVec (Y - X)‖) :=
    continuous_norm.comp (continuous_matrixVec.comp (continuous_id.sub continuous_const))
  have h0 : ‖matrixVec (X - X)‖ = 0 := by simp [matrixVec_zero]
  have hnhds : (fun Y ↦ ‖matrixVec (Y - X)‖) ⁻¹' Set.Iio (ε / (Real.sqrt (n : ℝ) + 1)) ∈ 𝓝 X :=
    hcont0.continuousAt.preimage_mem_nhds
      (by rw [h0]; exact Iio_mem_nhds (div_pos hε (by positivity)))
  filter_upwards [hnhds] with Y hY
  rw [Real.dist_eq]
  have h1 : Y.traceNorm - X.traceNorm ≤ (Y - X).traceNorm := by
    have := Matrix.traceNorm_add_le (Y - X) X; rw [sub_add_cancel] at this; linarith
  have h2 : X.traceNorm - Y.traceNorm ≤ (Y - X).traceNorm := by
    have := Matrix.traceNorm_add_le (X - Y) Y
    rw [sub_add_cancel, ← neg_sub Y X, Matrix.traceNorm_neg] at this; linarith
  calc
    |Y.traceNorm - X.traceNorm| ≤ (Y - X).traceNorm := abs_le.mpr ⟨by linarith, h1⟩
    _ ≤ Real.sqrt (n : ℝ) * ‖matrixVec (Y - X)‖ := traceNorm_le_sqrt_mul_frobenius (Y - X)
    _ ≤ (Real.sqrt (n : ℝ) + 1) * ‖matrixVec (Y - X)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (Real.sqrt (n : ℝ) + 1) * (ε / (Real.sqrt (n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hY (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

theorem frobenius_le_traceNorm {r : ℕ} (G : Matrix (Fin r) (Fin r) ℂ) :
    ‖matrixVec G‖ ≤ G.traceNorm := by
  have H := Matrix.posSemidef_self_mul_conjTranspose G
  rw [traceNorm_eq_sum_sqrt_eigenvalues_mul_conjTranspose G]
  have hsq : ‖matrixVec G‖ ^ 2 ≤ (∑ i : Fin r, Real.sqrt (H.isHermitian.eigenvalues i)) ^ 2 := by
    have hsum_sq : ∑ i : Fin r, (Real.sqrt (H.isHermitian.eigenvalues i)) ^ 2 =
        ‖matrixVec G‖ ^ 2 := by
      have htr := H.isHermitian.trace_eq_sum_eigenvalues
      rw [norm_matrixVec_sq_eq_trace, htr, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Real.sq_sqrt (H.eigenvalues_nonneg i), RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_re]
    rw [← hsum_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Real.sqrt_nonneg _
  nlinarith [norm_nonneg (matrixVec G),
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Real.sqrt_nonneg (H.isHermitian.eigenvalues i)]

/-- **Equation `eq:low-T`**: if `G ≠ 0` has rank at most `α r` (`α ≥ 0`), then `T(G) ≤ √α`. -/
theorem normalizedNuclear_le_sqrt_of_rank_le {r : ℕ} {G : Matrix (Fin r) (Fin r) ℂ}
    {α : ℝ} (hα : 0 ≤ α) (hG : G ≠ 0) (hrank : (G.rank : ℝ) ≤ α * (r : ℝ)) :
    normalizedNuclear G ≤ Real.sqrt α := by
  classical
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    subst hr0
    exact hG (Subsingleton.elim G 0)
  have H := Matrix.posSemidef_self_mul_conjTranspose G
  let S := Finset.univ.filter fun i : Fin r ↦ H.isHermitian.eigenvalues i ≠ 0
  -- The number of nonzero eigenvalues of `G * Gᴴ` equals `(G * Gᴴ).rank ≤ G.rank`.
  have hS_card : S.card ≤ G.rank := by
    let U : Matrix (Fin r) (Fin r) ℂ :=
      (H.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
    have hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ := H.isHermitian.eigenvectorUnitary.2
    let D : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.diagonal (fun i ↦ (H.isHermitian.eigenvalues i : ℂ))
    have hspec : G * Gᴴ = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using H.isHermitian.spectral_theorem
    have hdiag_rank : S.card = D.rank := by
      dsimp [D]
      rw [Matrix.rank_diagonal, Fintype.card_subtype]
      refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
      simp
    have hU_inv : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hdiag_eq : D = Uᴴ * (G * Gᴴ) * U := by
      calc
        D = 1 * D * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hU_inv]
        _ = Uᴴ * (U * D * Uᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (G * Gᴴ) * U := congrArg (fun M ↦ Uᴴ * M * U) hspec.symm
    calc
      S.card = (Uᴴ * (G * Gᴴ) * U).rank := by rw [hdiag_rank, hdiag_eq]
      _ ≤ (Uᴴ * (G * Gᴴ)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (G * Gᴴ).rank := Matrix.rank_mul_le_right _ _
      _ ≤ G.rank := Matrix.rank_mul_le_left _ _
  have htr_S : G.traceNorm = ∑ i ∈ S, Real.sqrt (H.isHermitian.eigenvalues i) := by
    rw [traceNorm_eq_sum_sqrt_eigenvalues_mul_conjTranspose G]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ ?_
    have h0 : H.isHermitian.eigenvalues i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [h0, Real.sqrt_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (H.isHermitian.eigenvalues i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_S : ∑ i ∈ S, (Real.sqrt (H.isHermitian.eigenvalues i)) ^ 2 ≤ ‖matrixVec G‖ ^ 2 := by
    have htr := H.isHermitian.trace_eq_sum_eigenvalues
    rw [norm_matrixVec_sq_eq_trace, htr, Complex.re_sum]
    calc
      ∑ i ∈ S, (Real.sqrt (H.isHermitian.eigenvalues i)) ^ 2
        = ∑ i ∈ S, (H.isHermitian.eigenvalues i : ℂ).re := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Real.sq_sqrt (H.eigenvalues_nonneg i), Complex.ofReal_re]
      _ ≤ ∑ i : Fin r, (H.isHermitian.eigenvalues i : ℂ).re :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
            rw [Complex.ofReal_re]; exact H.eigenvalues_nonneg i
  have hS_real : (S.card : ℝ) ≤ α * (r : ℝ) :=
    (Nat.cast_le.mpr hS_card).trans hrank
  have hsq : G.traceNorm ^ 2 ≤ (Real.sqrt α * (Real.sqrt (r : ℝ) * ‖matrixVec G‖)) ^ 2 := by
    rw [htr_S, mul_pow, mul_pow, Real.sq_sqrt hα, Real.sq_sqrt (Nat.cast_nonneg r)]
    calc
      (∑ i ∈ S, Real.sqrt (H.isHermitian.eigenvalues i)) ^ 2
        ≤ (S.card : ℝ) * ∑ i ∈ S, (Real.sqrt (H.isHermitian.eigenvalues i)) ^ 2 := hcs
      _ ≤ (α * (r : ℝ)) * ‖matrixVec G‖ ^ 2 :=
          mul_le_mul hS_real hsum_S (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = α * ((r : ℝ) * ‖matrixVec G‖ ^ 2) := by ring
  have hden_pos : 0 < Real.sqrt (r : ℝ) * ‖matrixVec G‖ :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr_pos))
      (norm_pos_iff.mpr (mt (matrixVec_eq_zero_iff G).mp hG))
  unfold normalizedNuclear
  rw [div_le_iff₀ hden_pos]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg α) hden_pos.le)

end NuclearFunctional

/-! ### Ginibre nuclear norm (`lem:ginibre-nuclear`) and submatrix compression -/

section GinibreNuclear

/-- **Equation `eq:schatten-interp`**: Schatten 1-2-4 interpolation
`‖Z‖_F^6 ≤ ‖Z‖_*^2 * tr((Z Z^*)^2)`. -/
theorem schatten_124_interpolation {s : ℕ} (Z : Matrix (Fin s) (Fin s) ℂ) :
    ‖matrixVec Z‖ ^ 6 ≤ Z.traceNorm ^ 2 * ((Z * Zᴴ) * (Z * Zᴴ)).trace.re := by
  have H := Matrix.posSemidef_self_mul_conjTranspose Z
  let σ : Fin s → ℝ := fun i ↦ Real.sqrt (H.isHermitian.eigenvalues i)
  have hσ_nn (i : Fin s) : 0 ≤ σ i := Real.sqrt_nonneg _
  have h1 : Z.traceNorm = ∑ i : Fin s, σ i :=
    traceNorm_eq_sum_sqrt_eigenvalues_mul_conjTranspose Z
  have h2 : ‖matrixVec Z‖ ^ 2 = ∑ i : Fin s, (σ i) ^ 2 := by
    rw [norm_matrixVec_sq_eq_trace, H.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [σ, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re,
      Real.sq_sqrt (H.eigenvalues_nonneg i)]
  have h4 : ((Z * Zᴴ) * (Z * Zᴴ)).trace.re = ∑ i : Fin s, (σ i) ^ 4 := by
    let U : Matrix (Fin s) (Fin s) ℂ :=
      (H.isHermitian.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℂ)
    have hU : U ∈ Matrix.unitaryGroup (Fin s) ℂ := H.isHermitian.eigenvectorUnitary.2
    have hU1 : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    let D : Matrix (Fin s) (Fin s) ℂ :=
      Matrix.diagonal (fun i ↦ (H.isHermitian.eigenvalues i : ℂ))
    have hspec : Z * Zᴴ = U * D * Uᴴ := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def,
        Matrix.star_eq_conjTranspose] using H.isHermitian.spectral_theorem
    have hsq_mat :
        (Z * Zᴴ) * (Z * Zᴴ) =
        U * Matrix.diagonal (fun i ↦ ((H.isHermitian.eigenvalues i) ^ 2 : ℂ)) * Uᴴ := by
      calc
        (Z * Zᴴ) * (Z * Zᴴ) = (U * D * Uᴴ) * (U * D * Uᴴ) :=
          congrArg (fun M ↦ M * M) hspec
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ ((H.isHermitian.eigenvalues i) ^ 2 : ℂ)) * Uᴴ := by
              congr 2; ext i j
              simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
              split_ifs with h
              · subst h; rw [sq]
              · rfl
    rw [hsq_mat, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq_s : (σ i) ^ 2 = H.isHermitian.eigenvalues i := Real.sq_sqrt (H.eigenvalues_nonneg i)
    rw [show (σ i) ^ 4 = ((σ i) ^ 2) ^ 2 by ring, hsq_s]
    norm_cast
  -- Two Cauchy--Schwarz inequalities:
  -- `(∑ σ_i^2)^2 ≤ (∑ σ_i)(∑ σ_i^3)` and `(∑ σ_i^3)^2 ≤ (∑ σ_i^2)(∑ σ_i^4)`.
  have hcs1 : (∑ i : Fin s, (σ i) ^ 2) ^ 2 ≤ (∑ i : Fin s, σ i) * (∑ i : Fin s, (σ i) ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s))
      (fun i ↦ Real.sqrt (σ i)) (fun i ↦ Real.sqrt (σ i) * σ i)
    have hlhs : ∑ i : Fin s, Real.sqrt (σ i) * (Real.sqrt (σ i) * σ i) =
      ∑ i : Fin s, (σ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hσ_nn i), sq]
    have hr1 : ∑ i : Fin s, (Real.sqrt (σ i)) ^ 2 = ∑ i : Fin s, σ i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hσ_nn i)
    have hr2 : ∑ i : Fin s, (Real.sqrt (σ i) * σ i) ^ 2 = ∑ i : Fin s, (σ i) ^ 3 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hσ_nn i)]; ring
    rwa [hlhs, hr1, hr2] at h
  have hcs2 : (∑ i : Fin s, (σ i) ^ 3) ^ 2 ≤
      (∑ i : Fin s, (σ i) ^ 2) * (∑ i : Fin s, (σ i) ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin s))
      (fun i ↦ σ i) (fun i ↦ (σ i) ^ 2)
    have hlhs : ∑ i : Fin s, σ i * (σ i) ^ 2 = ∑ i : Fin s, (σ i) ^ 3 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hr2 : ∑ i : Fin s, ((σ i) ^ 2) ^ 2 = ∑ i : Fin s, (σ i) ^ 4 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [hlhs, hr2] at h
  rw [show ‖matrixVec Z‖ ^ 6 = (‖matrixVec Z‖ ^ 2) ^ 3 by ring, h1, h2, h4]
  set S1 := ∑ i : Fin s, σ i
  set S2 := ∑ i : Fin s, (σ i) ^ 2
  set S3 := ∑ i : Fin s, (σ i) ^ 3
  set S4 := ∑ i : Fin s, (σ i) ^ 4
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun i _ ↦ hσ_nn i
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hS3 : 0 ≤ S3 := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hσ_nn i) 3
  have hS4 : 0 ≤ S4 := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hσ_nn i) 4
  by_cases hS20 : S2 = 0
  · rw [hS20, zero_pow (by norm_num)]; positivity
  have hS2_pos : 0 < S2 := lt_of_le_of_ne hS2 (Ne.symm hS20)
  have h4pow : S2 ^ 4 ≤ S1 ^ 2 * (S2 * S4) := by
    calc
      S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
      _ ≤ (S1 * S3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = S1 ^ 2 * S3 ^ 2 := mul_pow S1 S3 2
      _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  have hmul : S2 * S2 ^ 3 ≤ S2 * (S1 ^ 2 * S4) := by linarith
  exact le_of_mul_le_mul_left hmul hS2_pos

private lemma trace_permMatrix_swap_tensorPowMatrix_two {s : ℕ}
    (M : Matrix (Fin s) (Fin s) ℂ) :
    (permMatrix s 2 (Equiv.swap 0 1) * tensorPowMatrix M 2).trace = (M * M).trace := by
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  change (permMatrix s 2 sw * tensorPowMatrix M 2).trace = (M * M).trace
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMatrix_apply, tensorPowMatrix_apply]
  have hterm (f : Fin 2 → Fin s) :
      (∑ g : Fin 2 → Fin s,
        (if (fun t ↦ f (sw t)) = g then (1 : ℂ) else 0) * ∏ k : Fin 2, M (g k) (f k)) =
      M (f 1) (f 0) * M (f 0) (f 1) := by
    rw [Finset.sum_eq_single (fun t ↦ f (sw t))]
    · simp only [↓reduceIte, one_mul]
      rw [Fin.prod_univ_two]
      simp [sw]
    · intro g _ hne; simp only [Ne.symm hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun f _ ↦ hterm f]
  let e : (Fin 2 → Fin s) ≃ Fin s × Fin s :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [e, mul_comm]

private lemma continuous_mul_conjTranspose (s : ℕ) :
    Continuous (fun Z : Matrix (Fin s) (Fin s) ℂ ↦ Z * Zᴴ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact continuous_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp (continuous_apply i :
      Continuous fun Z : Matrix (Fin s) (Fin s) ℂ ↦ Z i)).mul
      (continuous_star.comp ((continuous_apply k).comp (continuous_apply j :
        Continuous fun Z : Matrix (Fin s) (Fin s) ℂ ↦ Z j)))

/-- **Equation `eq:ginibre-fourth-moment`**: `𝔼 tr((Z Z^*)^2) = 2 s^3` for
`Z ~ complexGinibre s s`. -/
theorem ginibre_fourth_moment (s : ℕ) :
    (∫ Z : Matrix (Fin s) (Fin s) ℂ, ((Z * Zᴴ) * (Z * Zᴴ)).trace.re
      ∂complexGinibre s s) = 2 * (s : ℝ) ^ 3 := by
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hrew (Z : Matrix (Fin s) (Fin s) ℂ) :
      ((Z * Zᴴ) * (Z * Zᴴ)).trace =
        (permMatrix s 2 sw *
          tensorPowMatrix (Z * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Zᴴ) 2).trace := by
    rw [Matrix.diagonal_one, Matrix.mul_one, trace_permMatrix_swap_tensorPowMatrix_two]
  have hint_tr : Integrable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦
      (permMatrix s 2 sw * tensorPowMatrix (Z * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Zᴴ) 2).trace)
      (complexGinibre s s) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact integrable_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
      (integrable_tensorPowMatrix_ginibre (r := s) (m := 2) (fun _ ↦ 1) g f).const_mul _
  have hC :
      (∫ Z : Matrix (Fin s) (Fin s) ℂ, ((Z * Zᴴ) * (Z * Zᴴ)).trace
        ∂complexGinibre s s) = 2 * (s : ℂ) ^ 3 := by
    simp_rw [hrew]
    have hcomm :
        (∫ Z : Matrix (Fin s) (Fin s) ℂ,
          (permMatrix s 2 sw *
            tensorPowMatrix (Z * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Zᴴ) 2).trace
          ∂complexGinibre s s) =
        (permMatrix s 2 sw * matrixIntegral
          (fun Z ↦ tensorPowMatrix (Z * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Zᴴ) 2)
          (complexGinibre s s)).trace := by
      simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply, matrixIntegral_apply]
      have hint_fg (f g : Fin 2 → Fin s) :
          Integrable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦
            permMatrix s 2 sw f g *
              tensorPowMatrix (Z * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Zᴴ) 2 g f)
            (complexGinibre s s) :=
        (integrable_tensorPowMatrix_ginibre (r := s) (m := 2) (fun _ ↦ 1) g f).const_mul _
      have hint_f (f : Fin 2 → Fin s) :
          Integrable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦
            ∑ g : Fin 2 → Fin s, permMatrix s 2 sw f g *
              tensorPowMatrix (Z * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Zᴴ) 2 g f)
            (complexGinibre s s) :=
        integrable_finsetSum _ fun g _ ↦ hint_fg f g
      rw [integral_finsetSum _ fun f _ ↦ hint_f f]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [integral_finsetSum _ fun g _ ↦ hint_fg f g]
      refine Finset.sum_congr rfl fun g _ ↦ integral_const_mul _ _
    rw [hcomm, ginibre_wishart_tensor_expectation, Finset.mul_sum, Matrix.trace_sum]
    have hS2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h0 : π 0 = 0 ∨ π 0 = 1 := by
        generalize h : π 0 = a; fin_cases a <;> simp
      rcases h0 with h0 | h0
      · left; refine Equiv.ext fun i ↦ ?_; fin_cases i
        · exact h0
        · by_contra hne
          have h1 : π 1 = 0 := by
            generalize h : π 1 = b; fin_cases b <;> simp_all
          exact absurd (π.injective (h1.trans h0.symm)) (by decide)
      · right; refine Equiv.ext fun i ↦ ?_; fin_cases i
        · simpa [sw] using h0
        · by_contra hne
          have h1 : π 1 = 1 := by
            generalize h : π 1 = b; fin_cases b <;> simp_all [sw]
          exact absurd (π.injective (h1.trans h0.symm)) (by decide)
    have hsw_ne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by
      intro h
      have := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h
      simp [sw] at this
    rw [hS2, Finset.sum_pair hsw_ne]
    -- Compute each of the two terms directly via `trace_permMatrix_mul_tensorPowMatrix_diagonal`!
    have htr_p (π : Equiv.Perm (Fin 2)) :
        (permMatrix s 2 π).trace =
          MvPolynomial.aeval (fun _ : Fin s ↦ (1 : ℂ))
            (MvPolynomial.psumPart (Fin s) ℂ π.partition) := by
      have := trace_permMatrix_mul_tensorPowMatrix_diagonal (r := s) (m := 2) π (fun _ ↦ 1)
      rwa [Matrix.diagonal_one, tensorPowMatrix_one, Matrix.mul_one] at this
    have hp1 : MvPolynomial.aeval (fun _ : Fin s ↦ (1 : ℂ))
        (MvPolynomial.psumPart (Fin s) ℂ (1 : Equiv.Perm (Fin 2)).partition) = (s : ℂ) ^ 2 := by
      rw [← htr_p 1, permMatrix_one, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
      push_cast; rfl
    have hpsw : MvPolynomial.aeval (fun _ : Fin s ↦ (1 : ℂ))
        (MvPolynomial.psumPart (Fin s) ℂ sw.partition) = (s : ℂ) := by
      rw [← htr_p sw]
      have h1 := trace_permMatrix_swap_tensorPowMatrix_two (1 : Matrix (Fin s) (Fin s) ℂ)
      rw [tensorPowMatrix_one, Matrix.mul_one, Matrix.mul_one, Matrix.trace_one,
        Fintype.card_fin] at h1
      exact h1
    have hsw_sq : sw * sw = 1 := Equiv.swap_mul_self 0 1
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, permMatrix_mul, permMatrix_mul, mul_one, hsw_sq, htr_p sw, htr_p 1, hp1, hpsw]
    ring
  have hre : (∫ Z : Matrix (Fin s) (Fin s) ℂ, ((Z * Zᴴ) * (Z * Zᴴ)).trace.re
      ∂complexGinibre s s) =
      (∫ Z : Matrix (Fin s) (Fin s) ℂ, ((Z * Zᴴ) * (Z * Zᴴ)).trace
        ∂complexGinibre s s).re := by
    have hint' : Integrable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦ ((Z * Zᴴ) * (Z * Zᴴ)).trace)
        (complexGinibre s s) :=
      hint_tr.congr (.of_forall fun Z ↦ (hrew Z).symm)
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint')
  rw [hre, hC]
  norm_cast

/-- **Equation `eq:ginibre-F-tail`**: exponential lower tail for `‖Z‖_F^2` under
`complexGinibre s s`: `Pr[‖Z‖_F^2 < s^2 / 2] ≤ (exp (1 / 2) / 2)^(s^2)`. -/
theorem ginibre_frobenius_lower_tail {s : ℕ} (hs : 1 ≤ s) :
    (complexGinibre s s).real
      {Z : Matrix (Fin s) (Fin s) ℂ | ‖matrixVec Z‖ ^ 2 < (s : ℝ) ^ 2 / 2} ≤
      (Real.exp (1 / 2) / 2) ^ (s ^ 2) := by
  have : NeZero s := ⟨by omega⟩
  have hlaw : (complexGinibre s s).map (fun Z ↦ ‖matrixVec Z‖ ^ 2) =
      ProbabilityTheory.gammaMeasure ((s : ℝ) * (s : ℝ)) 1 := by
    have hof_meas : Measurable (fun z : Fin s × Fin s → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) := by
      fun_prop
    have hnorm_meas : Measurable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦ ‖matrixVec Z‖ ^ 2) :=
      ((continuous_norm.comp continuous_matrixVec).pow 2).measurable
    rw [complexGinibre_eq, Measure.map_map hnorm_meas hof_meas]
    have hcomp :
        ((fun Z : Matrix (Fin s) (Fin s) ℂ ↦ ‖matrixVec Z‖ ^ 2) ∘
          fun z : Fin s × Fin s → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) =
        fun z : Fin s × Fin s → ℂ ↦ ∑ p : Fin s × Fin s, ‖z p‖ ^ 2 := by
      funext z
      simp only [Function.comp_def, norm_matrixVec_sq, Matrix.of_apply, Fintype.sum_prod_type]
    rw [hcomp]
    simpa [Fintype.card_prod, Fintype.card_fin] using
      TauCeti.Probability.map_sum_norm_sq_pi_properComplexGaussianScalar (ι := Fin s × Fin s)
  have hmeas_norm : Measurable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦ ‖matrixVec Z‖ ^ 2) :=
    ((continuous_norm.comp continuous_matrixVec).pow 2).measurable
  have hset_eq :
      (complexGinibre s s).real
        {Z : Matrix (Fin s) (Fin s) ℂ | ‖matrixVec Z‖ ^ 2 < (s : ℝ) ^ 2 / 2} =
      (ProbabilityTheory.gammaMeasure ((s : ℝ) * (s : ℝ)) 1).real
        (Set.Iio ((s : ℝ) ^ 2 / 2)) := by
    rw [← hlaw, Measure.real, Measure.real, Measure.map_apply hmeas_norm measurableSet_Iio]
    rfl
  rw [hset_eq]
  -- Exponential Markov at `t = -1`: `Pr[X < s^2 / 2] ≤ exp(s^2 / 2) * mgf id (gamma (s^2) 1) (-1)`.
  let μ := ProbabilityTheory.gammaMeasure ((s : ℝ) * (s : ℝ)) 1
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [show μ = (complexGinibre s s).map (fun Z ↦ ‖matrixVec Z‖ ^ 2) from
      hlaw.symm]
    exact (Measure.isProbabilityMeasure_map_iff hmeas_norm.aemeasurable).mpr inferInstance
  have ha_pos : (0 : ℝ) < (s : ℝ) * (s : ℝ) := by positivity
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha_pos one_pos (t := (-1 : ℝ)) (by norm_num)
  have hmgf_val : ∫ x, Real.exp (-x) ∂μ = (2 : ℝ) ^ (-((s : ℝ) * (s : ℝ))) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    simpa [mgf, μ] using hmgf
  have hmarkov :
      μ.real (Set.Iio ((s : ℝ) ^ 2 / 2)) * Real.exp (-((s : ℝ) ^ 2 / 2)) ≤
        ∫ x, Real.exp (-x) ∂μ := by
    have hae_nn : ∀ᵐ x ∂μ, 0 ≤ x := by
      rw [show μ = (complexGinibre s s).map (fun Z ↦ ‖matrixVec Z‖ ^ 2) from
        hlaw.symm, ae_map_iff hmeas_norm.aemeasurable measurableSet_Ici]
      exact .of_forall fun _ ↦ sq_nonneg _
    have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-x)) μ := by
      refine Integrable.of_bound (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable 1 ?_
      filter_upwards [hae_nn] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hmul := mul_meas_ge_le_integral_of_nonneg
      (μ := μ) (f := fun x : ℝ ↦ Real.exp (-x))
      (.of_forall fun _ ↦ (Real.exp_pos _).le) hint_exp (Real.exp (-((s : ℝ) ^ 2 / 2)))
    have hsub : Set.Iio ((s : ℝ) ^ 2 / 2) ⊆
        {x : ℝ | Real.exp (-((s : ℝ) ^ 2 / 2)) ≤ Real.exp (-x)} := by
      intro x hx
      exact Real.exp_le_exp.mpr (by linarith [Set.mem_Iio.mp hx])
    calc
      μ.real (Set.Iio ((s : ℝ) ^ 2 / 2)) * Real.exp (-((s : ℝ) ^ 2 / 2))
        = Real.exp (-((s : ℝ) ^ 2 / 2)) * μ.real (Set.Iio ((s : ℝ) ^ 2 / 2)) := mul_comm _ _
      _ ≤ Real.exp (-((s : ℝ) ^ 2 / 2)) *
            μ.real {x : ℝ | Real.exp (-((s : ℝ) ^ 2 / 2)) ≤ Real.exp (-x)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
      _ ≤ ∫ x, Real.exp (-x) ∂μ := hmul
  rw [hmgf_val] at hmarkov
  have hfinal : μ.real (Set.Iio ((s : ℝ) ^ 2 / 2)) ≤
      Real.exp ((s : ℝ) ^ 2 / 2) * (2 : ℝ) ^ (-((s : ℝ) * (s : ℝ))) := by
    calc
      μ.real (Set.Iio ((s : ℝ) ^ 2 / 2))
        = μ.real (Set.Iio ((s : ℝ) ^ 2 / 2)) * Real.exp (-((s : ℝ) ^ 2 / 2)) *
            Real.exp ((s : ℝ) ^ 2 / 2) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (2 : ℝ) ^ (-((s : ℝ) * (s : ℝ))) * Real.exp ((s : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos _).le
      _ = Real.exp ((s : ℝ) ^ 2 / 2) * (2 : ℝ) ^ (-((s : ℝ) * (s : ℝ))) := mul_comm _ _
  refine hfinal.trans_eq ?_
  rw [div_pow, ← Real.exp_nat_mul, Real.rpow_neg (by norm_num),
    show ((s : ℝ) * (s : ℝ)) = ((s ^ 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    div_eq_mul_inv]
  congr 2
  push_cast
  ring

/-- **Lemma 4.1 (Ginibre nuclear norm, `lem:ginibre-nuclear`)**:
there exist universal constants `c_g, c'_g > 0` such that for every `s ≥ 1`,
`Pr[‖Z_s‖_* ≤ c_g s^{3/2}] ≤ exp(-c'_g s^2)`. -/
theorem ginibre_nuclear_norm_tail :
    ∃ (c_g c'_g : ℝ), 0 < c_g ∧ 0 < c'_g ∧
      ∀ (s : ℕ), 1 ≤ s →
        (complexGinibre s s).real
          {Z : Matrix (Fin s) (Fin s) ℂ | Z.traceNorm ≤ c_g * (s : ℝ) ^ (3 / 2 : ℝ)} ≤
          Real.exp (-c'_g * (s : ℝ) ^ 2) := by
  let c_star : ℝ := 1 / 30
  let c_g : ℝ := c_star / 2
  let c'_g : ℝ := (2 / Real.pi ^ 2) * c_g ^ 2
  refine ⟨c_g, c'_g, by positivity, by positivity, fun s hs ↦ ?_⟩
  let γ := complexGinibre s s
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  -- Step 1: `Z ↦ Z.traceNorm` is `√s`-Lipschitz in Frobenius norm.
  have hlip : ∀ X Y : Matrix (Fin s) (Fin s) ℂ,
      |X.traceNorm - Y.traceNorm| ≤ Real.sqrt (s : ℝ) * ‖matrixVec (X - Y)‖ := by
    intro X Y
    have h1 : X.traceNorm - Y.traceNorm ≤ (X - Y).traceNorm := by
      have := Matrix.traceNorm_add_le (X - Y) Y
      rw [sub_add_cancel] at this; linarith
    have h2 : Y.traceNorm - X.traceNorm ≤ (X - Y).traceNorm := by
      have := Matrix.traceNorm_add_le (Y - X) X
      rw [sub_add_cancel, ← neg_sub X Y, Matrix.traceNorm_neg] at this; linarith
    have habs : |X.traceNorm - Y.traceNorm| ≤ (X - Y).traceNorm :=
      abs_le.mpr ⟨by linarith, h1⟩
    exact habs.trans (traceNorm_le_sqrt_mul_frobenius (X - Y))
  -- Step 2: `𝔼[‖Z‖_*] ≥ c_star * s^{3/2}` for every `s ≥ 1`.
  have hcont_tn : Continuous (fun Z : Matrix (Fin s) (Fin s) ℂ ↦ Z.traceNorm) :=
    continuous_traceNorm s
  have hint_tn : Integrable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦ Z.traceNorm) γ := by
    -- Dominated by `√s * (1 + ‖matrixVec Z‖^2)`!
    have hint_sq : Integrable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦ ‖matrixVec Z‖ ^ 2) γ := by
      have hrew (Z : Matrix (Fin s) (Fin s) ℂ) :
          ‖matrixVec Z‖ ^ 2 =
          (tensorPowMatrix (Z * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Zᴴ) 1).trace.re := by
        rw [Matrix.diagonal_one, Matrix.mul_one, tensorPowMatrix_trace, pow_one,
          norm_matrixVec_sq_eq_trace]
      simp_rw [hrew]
      refine Complex.reCLM.integrable_comp ?_
      simp only [Matrix.trace, Matrix.diag]
      exact integrable_finsetSum _ fun f _ ↦
        integrable_tensorPowMatrix_ginibre (r := s) (m := 1) (fun _ ↦ 1) f f
    have hdom (Z : Matrix (Fin s) (Fin s) ℂ) :
        ‖Z.traceNorm‖ ≤ Real.sqrt (s : ℝ) * (1 + ‖matrixVec Z‖ ^ 2) := by
      rw [Real.norm_of_nonneg (Matrix.traceNorm_nonneg Z)]
      calc
        Z.traceNorm ≤ Real.sqrt (s : ℝ) * ‖matrixVec Z‖ := traceNorm_le_sqrt_mul_frobenius Z
        _ ≤ Real.sqrt (s : ℝ) * (1 + ‖matrixVec Z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖matrixVec Z‖ - 1)])
              (Real.sqrt_nonneg _)
    exact (((integrable_const (1 : ℝ)).add hint_sq).const_mul (Real.sqrt (s : ℝ))).mono'
      hcont_tn.aestronglyMeasurable (.of_forall hdom)
  have he_half_bound : Real.exp (1 / 2) / 2 ≤ 9 / 10 := by
    have hexp1 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hmean : c_star * (s : ℝ) ^ (3 / 2 : ℝ) ≤ ∫ Z, Z.traceNorm ∂γ := by
    have hs32 : (s : ℝ) ^ (3 / 2 : ℝ) = (s : ℝ) * Real.sqrt (s : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    by_cases hs4 : 4 ≤ s
    · -- For `s ≥ 4`: `Pr[‖Z‖_F^2 < s^2/2] ≤ (9/10)^16 < 1/4` and `Pr[tr((ZZ^*)^2) > 8 s^3] ≤ 1/4`.
      have hF_tail : γ.real {Z | ‖matrixVec Z‖ ^ 2 < (s : ℝ) ^ 2 / 2} ≤ 1 / 4 := by
        have h1 := ginibre_frobenius_lower_tail hs
        have hpow : (Real.exp (1 / 2) / 2) ^ (s ^ 2) ≤ (9 / 10 : ℝ) ^ 16 := by
          have hs16 : 16 ≤ s ^ 2 := by nlinarith
          calc
            (Real.exp (1 / 2) / 2) ^ (s ^ 2) ≤ (9 / 10 : ℝ) ^ (s ^ 2) :=
              pow_le_pow_left₀ (by positivity) he_half_bound _
            _ ≤ (9 / 10 : ℝ) ^ 16 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs16
        exact h1.trans (hpow.trans (by norm_num))
      have h4_tail : γ.real {Z | 8 * (s : ℝ) ^ 3 < ((Z * Zᴴ) * (Z * Zᴴ)).trace.re} ≤ 1 / 4 := by
        have hnn (Z : Matrix (Fin s) (Fin s) ℂ) : 0 ≤ ((Z * Zᴴ) * (Z * Zᴴ)).trace.re := by
          have hsq : ((Z * Zᴴ) * (Z * Zᴴ)).PosSemidef := by
            have hh := (Matrix.posSemidef_self_mul_conjTranspose Z).isHermitian.eq
            rw [show (Z * Zᴴ) * (Z * Zᴴ) = (Z * Zᴴ)ᴴ * (Z * Zᴴ) by rw [hh]]
            exact Matrix.posSemidef_conjTranspose_mul_self _
          exact (Complex.nonneg_iff.mp hsq.trace_nonneg).1
        have hint4 : Integrable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦
            ((Z * Zᴴ) * (Z * Zᴴ)).trace.re) γ := by
          let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
          have hrew (Z : Matrix (Fin s) (Fin s) ℂ) :
              ((Z * Zᴴ) * (Z * Zᴴ)).trace =
              (permMatrix s 2 sw *
                tensorPowMatrix (Z * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Zᴴ) 2).trace := by
            rw [Matrix.diagonal_one, Matrix.mul_one, trace_permMatrix_swap_tensorPowMatrix_two]
          have hC : Integrable (fun Z : Matrix (Fin s) (Fin s) ℂ ↦
              ((Z * Zᴴ) * (Z * Zᴴ)).trace) γ := by
            simp_rw [hrew, Matrix.trace, Matrix.diag, Matrix.mul_apply]
            exact integrable_finsetSum _ fun f _ ↦ integrable_finsetSum _ fun g _ ↦
              (integrable_tensorPowMatrix_ginibre (r := s) (m := 2) (fun _ ↦ 1) g f).const_mul _
          exact Complex.reCLM.integrable_comp hC
        have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall hnn) hint4 (8 * (s : ℝ) ^ 3)
        rw [ginibre_fourth_moment s] at hmk
        have hsub :
            {Z : Matrix (Fin s) (Fin s) ℂ | 8 * (s : ℝ) ^ 3 < ((Z * Zᴴ) * (Z * Zᴴ)).trace.re} ⊆
            {Z : Matrix (Fin s) (Fin s) ℂ |
              8 * (s : ℝ) ^ 3 ≤ ((Z * Zᴴ) * (Z * Zᴴ)).trace.re} := by
          intro Z hZ
          exact le_of_lt (Set.mem_ofPred_eq.mp hZ)
        have hle := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans hmk
        have hs3 : (0 : ℝ) < 8 * (s : ℝ) ^ 3 := by positivity
        have hdiv := (le_div_iff₀' hs3).mpr hle
        calc
          γ.real {Z | 8 * (s : ℝ) ^ 3 < ((Z * Zᴴ) * (Z * Zᴴ)).trace.re}
            ≤ (2 * (s : ℝ) ^ 3) / (8 * (s : ℝ) ^ 3) := hdiv
          _ = 1 / 4 := by field_simp [ne_of_gt hs_pos]; ring
      -- On the intersection, `‖Z‖_* ≥ (1 / 8) s^{3/2}`!
      let Good : Set (Matrix (Fin s) (Fin s) ℂ) :=
        {Z | (s : ℝ) ^ 2 / 2 ≤ ‖matrixVec Z‖ ^ 2 ∧ ((Z * Zᴴ) * (Z * Zᴴ)).trace.re ≤ 8 * (s : ℝ) ^ 3}
      have hGood_sub : Good ⊆ {Z | (1 / 8 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ) ≤ Z.traceNorm} := by
        intro Z ⟨hF, h4⟩
        have hintp := schatten_124_interpolation Z
        have hsq : ((1 / 8 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ Z.traceNorm ^ 2 := by
          have hlhs_eq : ((1 / 8 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * (8 * (s : ℝ) ^ 3) =
              ((s : ℝ) ^ 2 / 2) ^ 3 := by
            rw [hs32, mul_pow, mul_pow, Real.sq_sqrt hs_pos.le]; ring
          have hpow3 : ((s : ℝ) ^ 2 / 2) ^ 3 ≤ (‖matrixVec Z‖ ^ 2) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hF 3
          have h6 : ((s : ℝ) ^ 2 / 2) ^ 3 ≤ Z.traceNorm ^ 2 * (8 * (s : ℝ) ^ 3) := by
            calc ((s : ℝ) ^ 2 / 2) ^ 3 ≤ ‖matrixVec Z‖ ^ 6 := by
                  simpa [show (‖matrixVec Z‖ ^ 2) ^ 3 = ‖matrixVec Z‖ ^ 6 by ring] using hpow3
              _ ≤ Z.traceNorm ^ 2 * ((Z * Zᴴ) * (Z * Zᴴ)).trace.re := hintp
              _ ≤ Z.traceNorm ^ 2 * (8 * (s : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
          have h8pos : (0 : ℝ) < 8 * (s : ℝ) ^ 3 := by positivity
          nlinarith
        exact le_of_sq_le_sq hsq (Matrix.traceNorm_nonneg Z)
      have hGood_meas : (1 / 2 : ℝ) ≤ γ.real Good := by
        have hcompl : Goodᶜ =
            {Z | ‖matrixVec Z‖ ^ 2 < (s : ℝ) ^ 2 / 2} ∪
              {Z | 8 * (s : ℝ) ^ 3 < ((Z * Zᴴ) * (Z * Zᴴ)).trace.re} := by
          ext Z
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Good, not_and_or, not_le]
        have hGood_m : MeasurableSet Good := by
          have h1 : MeasurableSet {Z : Matrix (Fin s) (Fin s) ℂ | (s : ℝ) ^ 2 / 2 ≤
            ‖matrixVec Z‖ ^ 2} :=
            (isClosed_le continuous_const
              ((continuous_norm.comp continuous_matrixVec).pow 2)).measurableSet
          have h2 : MeasurableSet {Z : Matrix (Fin s) (Fin s) ℂ | ((Z * Zᴴ) * (Z * Zᴴ)).trace.re ≤
            8 * (s : ℝ) ^ 3} := by
            have hcont4 : Continuous (fun Z : Matrix (Fin s) (Fin s) ℂ ↦
                ((Z * Zᴴ) * (Z * Zᴴ)).trace.re) := by
              have hmul : Continuous (fun Z : Matrix (Fin s) (Fin s) ℂ ↦ Z * Zᴴ) :=
                continuous_mul_conjTranspose s
              refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦ ?_)
              simp only [Matrix.diag, Matrix.mul_apply]
              exact continuous_finsetSum _ fun j _ ↦
                ((continuous_apply j).comp ((continuous_apply i).comp hmul)).mul
                  ((continuous_apply i).comp ((continuous_apply j).comp hmul))
            exact (isClosed_le hcont4 continuous_const).measurableSet
          exact h1.inter h2
        have hle_compl : γ.real Goodᶜ ≤ 1 / 2 := by
          rw [hcompl]
          calc
            γ.real ({Z | ‖matrixVec Z‖ ^ 2 < (s : ℝ) ^ 2 / 2} ∪
                {Z | 8 * (s : ℝ) ^ 3 < ((Z * Zᴴ) * (Z * Zᴴ)).trace.re})
              ≤ γ.real {Z | ‖matrixVec Z‖ ^ 2 < (s : ℝ) ^ 2 / 2} +
                γ.real {Z | 8 * (s : ℝ) ^ 3 < ((Z * Zᴴ) * (Z * Zᴴ)).trace.re} :=
                measureReal_union_le _ _
            _ ≤ 1 / 4 + 1 / 4 := add_le_add hF_tail h4_tail
            _ = 1 / 2 := by norm_num
        have hprob_add : γ.real Good + γ.real Goodᶜ = 1 := by
          have := measureReal_add_measureReal_compl hGood_m (μ := γ)
          simpa using this
        linarith
      have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun Z ↦ Matrix.traceNorm_nonneg Z)
        hint_tn ((1 / 8 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ))
      have hge := (mul_le_mul_of_nonneg_left (hGood_meas.trans (measureReal_mono hGood_sub))
        (by positivity)).trans hmk
      have hcmp : c_star * (s : ℝ) ^ (3 / 2 : ℝ) ≤
        (1 / 8 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ) * (1 / 2) := by
        dsimp [c_star]; nlinarith [Real.rpow_nonneg hs_pos.le (3 / 2 : ℝ)]
      exact hcmp.trans hge
    · -- Small case `1 ≤ s ≤ 3`: use `‖Z‖_* ≥ ‖Z‖_F` and `Pr[‖Z‖_F^2 ≥ s^2 / 2] ≥ 1 / 10`.
      have hs3 : (s : ℝ) ≤ 3 := by exact_mod_cast (by omega : s ≤ 3)
      have hF_tail : γ.real {Z | ‖matrixVec Z‖ ^ 2 < (s : ℝ) ^ 2 / 2} ≤ 9 / 10 := by
        have h1 := ginibre_frobenius_lower_tail hs
        have hpow : (Real.exp (1 / 2) / 2) ^ (s ^ 2) ≤ 9 / 10 := by
          have hs1 : 1 ≤ s ^ 2 := by nlinarith
          calc
            (Real.exp (1 / 2) / 2) ^ (s ^ 2) ≤ (9 / 10 : ℝ) ^ (s ^ 2) :=
              pow_le_pow_left₀ (by positivity) he_half_bound _
            _ ≤ (9 / 10 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
            _ = 9 / 10 := pow_one _
        exact h1.trans hpow
      let Good : Set (Matrix (Fin s) (Fin s) ℂ) := {Z | (s : ℝ) ^ 2 / 2 ≤ ‖matrixVec Z‖ ^ 2}
      have hGood_meas : (1 / 10 : ℝ) ≤ γ.real Good := by
        have hGm : MeasurableSet Good :=
          (isClosed_le continuous_const
            ((continuous_norm.comp continuous_matrixVec).pow 2)).measurableSet
        have hcompl : Goodᶜ = {Z | ‖matrixVec Z‖ ^ 2 < (s : ℝ) ^ 2 / 2} := by
          ext Z; simp [Good]
        have hadd := measureReal_add_measureReal_compl hGm (μ := γ)
        simp only [probReal_univ] at hadd
        rw [hcompl] at hadd
        linarith
      have hGood_sub : Good ⊆ {Z | (s : ℝ) / Real.sqrt 2 ≤ Z.traceNorm} := by
        intro Z hZ
        have hF : (s : ℝ) / Real.sqrt 2 ≤ ‖matrixVec Z‖ := by
          have hsq : ((s : ℝ) / Real.sqrt 2) ^ 2 ≤ ‖matrixVec Z‖ ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; exact hZ
          nlinarith [norm_nonneg (matrixVec Z), div_nonneg hs_pos.le (Real.sqrt_nonneg 2)]
        exact hF.trans (frobenius_le_traceNorm Z)
      have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall fun Z ↦ Matrix.traceNorm_nonneg Z)
        hint_tn ((s : ℝ) / Real.sqrt 2)
      have hge := (mul_le_mul_of_nonneg_left (hGood_meas.trans (measureReal_mono hGood_sub))
        (by positivity)).trans hmk
      have hcmp : c_star * (s : ℝ) ^ (3 / 2 : ℝ) ≤ ((s : ℝ) / Real.sqrt 2) * (1 / 10) := by
        rw [hs32]
        have hsqrt_le : Real.sqrt (s : ℝ) * Real.sqrt 2 ≤ 3 := by
          have h1 : (Real.sqrt (s : ℝ) * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hs_pos.le, Real.sq_sqrt (by norm_num)]
            linarith
          nlinarith [mul_nonneg (Real.sqrt_nonneg (s : ℝ)) (Real.sqrt_nonneg 2)]
        dsimp [c_star]
        have hdiv : (s : ℝ) / Real.sqrt 2 * (1 / 10) = (s : ℝ) / (10 * Real.sqrt 2) := by ring
        rw [hdiv, le_div_iff₀ (by positivity)]
        nlinarith only [hsqrt_le, hs_pos]
      exact hcmp.trans hge
  -- Step 3: Apply `gaussian_concentration_ginibre` with `L = √s` and `t = c_g * s^{3/2}`!
  let L : ℝ≥0 := ⟨Real.sqrt (s : ℝ), Real.sqrt_nonneg _⟩
  have hL : 0 < (L : ℝ) := Real.sqrt_pos.mpr hs_pos
  have hconc := gaussian_concentration_ginibre (s := s) (f := fun Z ↦ Z.traceNorm) (L := L) hL hlip
    (t := c_g * (s : ℝ) ^ (3 / 2 : ℝ)) (by positivity)
  have hsub :
      {Z : Matrix (Fin s) (Fin s) ℂ | Z.traceNorm ≤ c_g * (s : ℝ) ^ (3 / 2 : ℝ)} ⊆
      {Z : Matrix (Fin s) (Fin s) ℂ |
        Z.traceNorm ≤ (∫ Y, Y.traceNorm ∂γ) - c_g * (s : ℝ) ^ (3 / 2 : ℝ)} := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    have h2cg : c_star = 2 * c_g := by dsimp [c_g]; ring
    linarith
  refine (measureReal_mono hsub).trans (hconc.trans_eq ?_)
  congr 1
  have hs32_sq : ((s : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (s : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((s : ℝ) ^ _), ← Real.rpow_mul hs_pos.le]
    norm_num
  have hL_sq : (L : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt hs_pos.le
  rw [mul_pow, hs32_sq, hL_sq]
  dsimp [c'_g]
  field_simp [ne_of_gt hs_pos]

private lemma conjTranspose_diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i ↦ star (d i)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Submatrix nuclear-norm compression: restricting a square matrix `H` to a principal submatrix
indexed by an injection `e : Fin s ↪ Fin r` does not increase the trace norm. -/
theorem traceNorm_submatrix_embedding_le {r s : ℕ} (e : Fin s ↪ Fin r)
    (H : Matrix (Fin r) (Fin r) ℂ) :
    (H.submatrix e e).traceNorm ≤ H.traceNorm := by
  classical
  let J : Finset (Fin r) := Finset.univ.image e
  let P : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ if i ∈ J then (1 : ℂ) else 0
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ if i ∈ J then (1 : ℂ) else -1
  have hD : D ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [D, conjTranspose_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hP : P = (2⁻¹ : ℂ) • (1 + D) := by
    ext i j
    simp only [P, D, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> ring
  -- First prove `(P * H * P).traceNorm ≤ H.traceNorm` via `P = (1 + D) / 2`.
  have hPHP : (P * H * P).traceNorm ≤ H.traceNorm := by
    have hexp : P * H * P = (4⁻¹ : ℂ) • (H + D * H + H * D + D * H * D) := by
      rw [hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        show (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ by norm_num]
      congr 1
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hexp, Matrix.traceNorm_smul]
    have hnorm4 : ‖(4⁻¹ : ℂ)‖ = 4⁻¹ := by norm_num
    rw [hnorm4]
    have htri : (H + D * H + H * D + D * H * D).traceNorm ≤ 4 * H.traceNorm := by
      have h1 := Matrix.traceNorm_add_le (H + D * H + H * D) (D * H * D)
      have h2 := Matrix.traceNorm_add_le (H + D * H) (H * D)
      have h3 := Matrix.traceNorm_add_le H (D * H)
      have hDH : (D * H).traceNorm = H.traceNorm := traceNorm_unitary_mul hD H
      have hHD : (H * D).traceNorm = H.traceNorm := traceNorm_mul_unitary H hD
      have hDHD : (D * H * D).traceNorm = H.traceNorm :=
        (traceNorm_mul_unitary (D * H) hD).trans hDH
      linarith
    linarith
  -- Next identify `P * H * P = V * (H.submatrix e e) * Vᴴ` for the column isometry `V`.
  let V : Matrix (Fin r) (Fin s) ℂ := Matrix.of fun i a ↦ if e a = i then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e a)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : e b ≠ e a := fun h ↦ hab (e.injective h.symm)
        simp [hab, hne]
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hVeq : V * (H.submatrix e e) * Vᴴ = P * H * P := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, P, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        by_cases hi : i ∈ J
        · rcases Finset.mem_image.mp hi with ⟨a, _, ha⟩
          by_cases hj : j ∈ J
          · rcases Finset.mem_image.mp hj with ⟨b, _, hb⟩
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single a]
              · simp [hi, hj, ha, hb]
              · intro a' _ ha'
                have hne : e a' ≠ i := fun h ↦ ha' (e.injective (h.trans ha.symm))
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hb'
              have hne : e b' ≠ j := fun h ↦ hb' (e.injective (h.trans hb.symm))
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hj, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hne : e b ≠ j := fun h ↦ hj (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h⟩)
            simp [hne]
        · simp only [hi, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have h0 : ∑ a : Fin s, (if e a = i then (1 : ℂ) else 0) * H (e a) (e b) = 0 := by
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            have hne : e a ≠ i := fun h ↦ hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
            simp [hne]
          rw [h0, zero_mul]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← Matrix.traceNorm_isometry_conj hV (H.submatrix e e), hVeq]
  exact hPHP

/-- Diagonal contraction bound: if `∀ i, 0 ≤ d i ∧ d i ≤ 1`, then
`(diag(d) * M * diag(d)).traceNorm ≤ M.traceNorm`. -/
theorem traceNorm_diagonal_contraction_le {s : ℕ} {d : Fin s → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) (M : Matrix (Fin s) (Fin s) ℂ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ)) * M * Matrix.diagonal (fun i ↦ (d i : ℂ))).traceNorm ≤
      M.traceNorm := by
  let u : Fin s → ℂ := fun i ↦ (d i : ℂ) + Complex.I * (Real.sqrt (1 - (d i) ^ 2) : ℂ)
  have hu_norm (i : Fin s) : star (u i) * u i = 1 := by
    have hle1 : (d i) ^ 2 ≤ 1 := by nlinarith [hd0 i, hd1 i]
    rw [Complex.star_def]
    simp only [u, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hsq : ((Real.sqrt (1 - (d i) ^ 2) : ℂ)) ^ 2 = ((1 - (d i) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    calc
      ((d i : ℂ) + -Complex.I * (Real.sqrt (1 - (d i) ^ 2) : ℂ)) *
          ((d i : ℂ) + Complex.I * (Real.sqrt (1 - (d i) ^ 2) : ℂ))
        = (d i : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt (1 - (d i) ^ 2) : ℂ) ^ 2 := by ring
      _ = (d i : ℂ) ^ 2 - (-1) * ((1 - (d i) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]
      _ = 1 := by push_cast; ring
  let U₁ : Matrix (Fin s) (Fin s) ℂ := Matrix.diagonal u
  let U₂ : Matrix (Fin s) (Fin s) ℂ := Matrix.diagonal (fun i ↦ star (u i))
  have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin s) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [U₁, conjTranspose_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact hu_norm i
    · rfl
  have hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin s) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [U₂, conjTranspose_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [star_star, mul_comm]; exact hu_norm i
    · rfl
  have hdiag : Matrix.diagonal (fun i ↦ (d i : ℂ)) = (2⁻¹ : ℂ) • (U₁ + U₂) := by
    ext i j
    simp only [U₁, U₂, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      dsimp [u]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    · simp
  have hexp :
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * M * Matrix.diagonal (fun i ↦ (d i : ℂ)) =
      (4⁻¹ : ℂ) • (U₁ * M * U₁ + U₁ * M * U₂ + U₂ * M * U₁ + U₂ * M * U₂) := by
    rw [hdiag, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      show (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ by norm_num]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hexp, Matrix.traceNorm_smul]
  have hnorm4 : ‖(4⁻¹ : ℂ)‖ = 4⁻¹ := by norm_num
  rw [hnorm4]
  have htri : (U₁ * M * U₁ + U₁ * M * U₂ + U₂ * M * U₁ + U₂ * M * U₂).traceNorm ≤
      4 * M.traceNorm := by
    have h1 := Matrix.traceNorm_add_le (U₁ * M * U₁ + U₁ * M * U₂ + U₂ * M * U₁) (U₂ * M * U₂)
    have h2 := Matrix.traceNorm_add_le (U₁ * M * U₁ + U₁ * M * U₂) (U₂ * M * U₁)
    have h3 := Matrix.traceNorm_add_le (U₁ * M * U₁) (U₁ * M * U₂)
    have h11 : (U₁ * M * U₁).traceNorm = M.traceNorm :=
      (traceNorm_mul_unitary (U₁ * M) hU₁).trans (traceNorm_unitary_mul hU₁ M)
    have h12 : (U₁ * M * U₂).traceNorm = M.traceNorm :=
      (traceNorm_mul_unitary (U₁ * M) hU₂).trans (traceNorm_unitary_mul hU₁ M)
    have h21 : (U₂ * M * U₁).traceNorm = M.traceNorm :=
      (traceNorm_mul_unitary (U₂ * M) hU₁).trans (traceNorm_unitary_mul hU₂ M)
    have h22 : (U₂ * M * U₂).traceNorm = M.traceNorm :=
      (traceNorm_mul_unitary (U₂ * M) hU₂).trans (traceNorm_unitary_mul hU₂ M)
    linarith
  linarith

/-- **Equation `eq:block-nuclear`**: for `G = U D_a^{1/2} Z D_a^{1/2} V^*` and an embedding
`e : Fin s ↪ Fin r` on which `a (e k) ≥ q > 0`, `‖G‖_* ≥ q ‖Z_{ee}‖_*`. -/
theorem wishart_block_nuclear_lower {r s : ℕ} {a : Fin r → ℝ} {q : ℝ} (hq : 0 < q)
    (e : Fin s ↪ Fin r) (ha_ge : ∀ k : Fin s, q ≤ a (e k))
    (U V : Matrix.unitaryGroup (Fin r) ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) :
    q * (Z.submatrix e e).traceNorm ≤ (wishartMatrix a U V Z).traceNorm := by
  let H := Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ)) * Z *
    Matrix.diagonal (fun i ↦ (Real.sqrt (a i) : ℂ))
  have hG_norm : (wishartMatrix a U V Z).traceNorm = H.traceNorm := by
    have hG : wishartMatrix a U V Z = (U : Matrix (Fin r) (Fin r) ℂ) * H *
        (V : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
      rw [wishartMatrix_eq]; simp [H, Matrix.mul_assoc]
    have hVh : (V : Matrix (Fin r) (Fin r) ℂ)ᴴ ∈ Matrix.unitaryGroup (Fin r) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
    rw [hG, traceNorm_mul_unitary _ hVh, traceNorm_unitary_mul U.2]
  rw [hG_norm]
  have hcomp := traceNorm_submatrix_embedding_le e H
  have hsub_eq : H.submatrix e e =
      Matrix.diagonal (fun k ↦ (Real.sqrt (a (e k)) : ℂ)) * Z.submatrix e e *
      Matrix.diagonal (fun k ↦ (Real.sqrt (a (e k)) : ℂ)) := by
    ext k l
    simp [H, Matrix.diagonal_mul, Matrix.mul_diagonal]
  let d : Fin s → ℝ := fun k ↦ Real.sqrt (q / a (e k))
  have hd0 (k : Fin s) : 0 ≤ d k := Real.sqrt_nonneg _
  have hd1 (k : Fin s) : d k ≤ 1 := by
    have ha_pos : 0 < a (e k) := lt_of_lt_of_le hq (ha_ge k)
    have hratio : q / a (e k) ≤ 1 := (div_le_one ha_pos).mpr (ha_ge k)
    exact (Real.sqrt_le_sqrt hratio).trans_eq Real.sqrt_one
  have hrecover :
      (q : ℂ) • Z.submatrix e e =
      Matrix.diagonal (fun k ↦ (d k : ℂ)) * (H.submatrix e e) *
        Matrix.diagonal (fun k ↦ (d k : ℂ)) := by
    rw [hsub_eq]
    ext k l
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.submatrix_apply]
    have hprod (t : Fin s) : (d t : ℂ) * (Real.sqrt (a (e t)) : ℂ) = (Real.sqrt q : ℂ) := by
      have ha_pos : 0 < a (e t) := lt_of_lt_of_le hq (ha_ge t)
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
        div_mul_cancel₀ q (ne_of_gt ha_pos)]
    have h1 : (d k : ℂ) * ((Real.sqrt (a (e k)) : ℂ) * Z (e k) (e l) *
        (Real.sqrt (a (e l)) : ℂ)) * (d l : ℂ) =
        ((d k : ℂ) * (Real.sqrt (a (e k)) : ℂ)) * ((d l : ℂ) * (Real.sqrt (a (e l)) : ℂ)) *
          Z (e k) (e l) := by ring
    rw [h1, hprod k, hprod l, ← Complex.ofReal_mul, Real.mul_self_sqrt hq.le]
  have hcon := traceNorm_diagonal_contraction_le hd0 hd1 (H.submatrix e e)
  rw [← hrecover, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hq.le] at hcon
  exact hcon.trans hcomp

/-- Restricting a Ginibre matrix `Z ~ complexGinibre r r` to a principal submatrix along an
embedding `e : Fin s ↪ Fin r` has law `complexGinibre s s`. -/
theorem map_submatrix_ginibreComplex {r s : ℕ} (e : Fin s ↪ Fin r) :
    (complexGinibre r r).map (fun Z ↦ Z.submatrix e e) =
      complexGinibre s s := by
  rw [complexGinibre_eq, complexGinibre_eq]
  have hsub_cont : Continuous (fun Z : Matrix (Fin r) (Fin r) ℂ ↦ Z.submatrix e e) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e j)).comp (continuous_apply (e i))
  have hof_r : Continuous (fun z : Fin r × Fin r → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
  have hof_s : Continuous (fun z : Fin s × Fin s → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
  rw [Measure.map_map hsub_cont.measurable hof_r.measurable]
  let restrict : (Fin r × Fin r → ℂ) → (Fin s × Fin s → ℂ) := fun z p ↦ z (e p.1, e p.2)
  have hrest_cont : Continuous restrict :=
    continuous_pi fun p ↦ continuous_apply (e p.1, e p.2)
  have hcomp :
      ((fun Z : Matrix (Fin r) (Fin r) ℂ ↦ Z.submatrix e e) ∘
        fun z : Fin r × Fin r → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) =
      (fun z : Fin s × Fin s → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) ∘ restrict := rfl
  rw [hcomp, ← Measure.map_map hof_s.measurable hrest_cont.measurable]
  congr 1
  -- Pushforward of `Measure.pi` along an injective coordinate map `p ↦ (e p.1, e p.2)`.
  let emb : Fin s × Fin s ↪ Fin r × Fin r := e.prodMap e
  let ν : Measure ℂ := TauCeti.Probability.properComplexGaussianScalar
  symm
  refine Measure.pi_eq (μ := fun _ : Fin s × Fin s ↦ ν) fun t ht ↦ ?_
  symm
  rw [Measure.map_apply hrest_cont.measurable (MeasurableSet.univ_pi ht)]
  classical
  let t' : Fin r × Fin r → Set ℂ := fun q ↦
    if h : q ∈ Set.range emb then t h.choose else Set.univ
  have hpre : restrict ⁻¹' Set.univ.pi t = Set.univ.pi t' := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, t', restrict]
    constructor
    · intro hz q
      by_cases hq : q ∈ Set.range emb
      · simp only [hq, ↓reduceDIte]
        have hspec : (e hq.choose.1, e hq.choose.2) = q := hq.choose_spec
        have hmem := hz hq.choose
        rwa [hspec] at hmem
      · simp only [hq, ↓reduceDIte]; trivial
    · intro hz p
      have hmem : emb p ∈ Set.range emb := ⟨p, rfl⟩
      have h := hz (emb p)
      simp only [hmem, ↓reduceDIte] at h
      have hch : hmem.choose = p := emb.injective hmem.choose_spec
      rwa [hch] at h
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_mul_prod_compl (Finset.univ.image emb)]
  have hcompl : ∏ q ∈ (Finset.univ.image emb)ᶜ, ν (t' q) = 1 := by
    refine Finset.prod_eq_one fun q hq ↦ ?_
    have hnot : q ∉ Set.range emb := by
      rintro ⟨p, rfl⟩
      exact (Finset.mem_compl.mp hq) (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    simp only [t', hnot, ↓reduceDIte]
    exact measure_univ
  rw [hcompl, mul_one, Finset.prod_image (fun a _ b _ h ↦ emb.injective h)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hmem : emb p ∈ Set.range emb := ⟨p, rfl⟩
  have hch : hmem.choose = p := emb.injective hmem.choose_spec
  simp only [t', hmem, ↓reduceDIte, hch]
  rfl

/-- **Equation `eq:nuclear-high-base`**: if `#{i | c₀ / r ≤ a i} ≥ β r` (`c₀, β > 0`), then under
`wishartBaseLaw r a`, `Pr[‖G‖_* < c_g c₀ β^{3/2} √r] ≤ exp(-c'_g β² r²)`. -/
theorem wishartBaseLaw_nuclear_tail {r : ℕ} {a : Fin r → ℝ} {c₀ β c_g c'_g : ℝ}
    (hc₀ : 0 < c₀) (hβ : 0 < β) (hc_g : 0 < c_g) (hc'_g : 0 < c'_g)
    (hgin : ∀ s : ℕ, 1 ≤ s →
      (complexGinibre s s).real
        {Z : Matrix (Fin s) (Fin s) ℂ | Z.traceNorm ≤ c_g * (s : ℝ) ^ (3 / 2 : ℝ)} ≤
        Real.exp (-c'_g * (s : ℝ) ^ 2))
    (hblock : β * (r : ℝ) ≤ ((Finset.univ.filter fun i : Fin r ↦ c₀ / (r : ℝ) ≤ a i).card : ℝ))
    (hr : 1 ≤ β * (r : ℝ)) :
    (wishartBaseLaw r a).real
      {G : Matrix (Fin r) (Fin r) ℂ |
        G.traceNorm < c_g * c₀ * β ^ (3 / 2 : ℝ) * Real.sqrt (r : ℝ)} ≤
      Real.exp (-c'_g * β ^ 2 * (r : ℝ) ^ 2) := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by nlinarith
  let J := Finset.univ.filter fun i : Fin r ↦ c₀ / (r : ℝ) ≤ a i
  let s : ℕ := J.card
  have hs_ge : β * (r : ℝ) ≤ (s : ℝ) := hblock
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := hr.trans hs_ge
    exact_mod_cast this
  let eJ : Fin s ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let e : Fin s ↪ Fin r := ⟨fun k ↦ (eJ k).1, fun k₁ k₂ h ↦ eJ.injective (Subtype.ext h)⟩
  have ha_ge (k : Fin s) : c₀ / (r : ℝ) ≤ a (e k) := (Finset.mem_filter.mp (eJ k).2).2
  have hsub :
      (fun t : Matrix.unitaryGroup (Fin r) ℂ ×
          (Matrix.unitaryGroup (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) ↦
        wishartMatrix a t.1 t.2.1 t.2.2) ⁻¹'
        {G | G.traceNorm < c_g * c₀ * β ^ (3 / 2 : ℝ) * Real.sqrt (r : ℝ)} ⊆
      Set.univ ×ˢ (Set.univ ×ˢ
        {Z : Matrix (Fin r) (Fin r) ℂ |
          (Z.submatrix e e).traceNorm ≤ c_g * (s : ℝ) ^ (3 / 2 : ℝ)}) := by
    intro t ht
    refine ⟨trivial, trivial, ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ht ⊢
    have hlow := wishart_block_nuclear_lower (div_pos hc₀ hr_pos) e ha_ge t.1 t.2.1 t.2.2
    have hs_rpow : (β * (r : ℝ)) ^ (3 / 2 : ℝ) ≤ (s : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hs_ge (by norm_num)
    have hrhs_eq :
        (c₀ / (r : ℝ)) * (c_g * (β * (r : ℝ)) ^ (3 / 2 : ℝ)) =
        c_g * c₀ * β ^ (3 / 2 : ℝ) * Real.sqrt (r : ℝ) := by
      rw [Real.mul_rpow hβ.le hr_pos.le, show (r : ℝ) ^ (3 / 2 : ℝ) = (r : ℝ) * Real.sqrt (r : ℝ) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr_pos, Real.rpow_one,
          Real.sqrt_eq_rpow]]
      field_simp [ne_of_gt hr_pos]
    have hlt : (c₀ / (r : ℝ)) * (t.2.2.submatrix e e).traceNorm <
        (c₀ / (r : ℝ)) * (c_g * (s : ℝ) ^ (3 / 2 : ℝ)) := by
      calc
        (c₀ / (r : ℝ)) * (t.2.2.submatrix e e).traceNorm ≤
          (wishartMatrix a t.1 t.2.1 t.2.2).traceNorm := hlow
        _ < c_g * c₀ * β ^ (3 / 2 : ℝ) * Real.sqrt (r : ℝ) := ht
        _ = (c₀ / (r : ℝ)) * (c_g * (β * (r : ℝ)) ^ (3 / 2 : ℝ)) := hrhs_eq.symm
        _ ≤ (c₀ / (r : ℝ)) * (c_g * (s : ℝ) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_rpow hc_g.le) (by positivity)
    exact (le_of_lt (lt_of_mul_lt_mul_left hlt (by positivity)))
  have hmeas_G : MeasurableSet
      {G : Matrix (Fin r) (Fin r) ℂ | G.traceNorm < c_g * c₀ * β ^ (3 / 2 : ℝ) * Real.sqrt (r : ℝ)}
        :=
    (isOpen_lt (continuous_traceNorm r) continuous_const).measurableSet
  have hmeas_s : MeasurableSet
      {Z : Matrix (Fin s) (Fin s) ℂ | Z.traceNorm ≤ c_g * (s : ℝ) ^ (3 / 2 : ℝ)} :=
    (isClosed_le (continuous_traceNorm s) continuous_const).measurableSet
  have hsub_cont : Continuous (fun Z : Matrix (Fin r) (Fin r) ℂ ↦ Z.submatrix e e) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e j)).comp (continuous_apply (e i))
  calc
    (wishartBaseLaw r a).real
        {G | G.traceNorm < c_g * c₀ * β ^ (3 / 2 : ℝ) * Real.sqrt (r : ℝ)}
      = ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
          ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
            (complexGinibre r r))).real
          ((fun t ↦ wishartMatrix a t.1 t.2.1 t.2.2) ⁻¹'
            {G | G.traceNorm < c_g * c₀ * β ^ (3 / 2 : ℝ) * Real.sqrt (r : ℝ)}) := by
        rw [wishartBaseLaw_eq, Measure.real,
          Measure.map_apply (measurable_wishartMatrix a) hmeas_G]
        rfl
    _ ≤ ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
          ((TauCeti.haarProb (Matrix.unitaryGroup (Fin r) ℂ)).prod
            (complexGinibre r r))).real
          (Set.univ ×ˢ (Set.univ ×ˢ
            {Z | (Z.submatrix e e).traceNorm ≤ c_g * (s : ℝ) ^ (3 / 2 : ℝ)})) :=
        measureReal_mono hsub
    _ = (complexGinibre r r).real
          {Z | (Z.submatrix e e).traceNorm ≤ c_g * (s : ℝ) ^ (3 / 2 : ℝ)} := by
        simp [Measure.real, Measure.prod_prod]
    _ = (complexGinibre s s).real
          {Z | Z.traceNorm ≤ c_g * (s : ℝ) ^ (3 / 2 : ℝ)} := by
        rw [← map_submatrix_ginibreComplex e, Measure.real, Measure.real,
          Measure.map_apply hsub_cont.measurable hmeas_s]
        rfl
    _ ≤ Real.exp (-c'_g * (s : ℝ) ^ 2) := hgin s hs1
    _ ≤ Real.exp (-c'_g * β ^ 2 * (r : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : β ^ 2 * (r : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs_ge 2
        nlinarith

end GinibreNuclear

end Papers.arxiv_2608_01770
