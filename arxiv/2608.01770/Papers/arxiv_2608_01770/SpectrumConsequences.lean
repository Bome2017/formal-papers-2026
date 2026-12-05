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

public import Papers.arxiv_2608_01770.Main
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# Consequences for Spectrum Estimation and Rank Testing (Section 5.2)

This module formalizes Section 5.2 (and Corollaries 1.2 and 1.3) of *Fidelity Estimation to a Known
Quantum State Is Nearly Quadratic in the Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and
Sunghyeon Jo):

## Main definitions

* `SqrtTraceEstSucceeds`, `SqrtTracePurifiedEstSucceeds`: mixed- and purified-access sample
  complexity predicates for estimating `T_r(ρ) = (1 / √r) tr(√ρ)`.
* `sortedSpectrum`, `probSqrtTrace`, `SpectrumEstSucceeds`, `SpectrumPurifiedEstSucceeds`: sorted
  eigenvalue spectrum, its normalized square-root functional `T_r(p)`, and spectrum-estimation
  success predicates.
* `rankDistance`: trace distance `dist_k(ρ)` to the set of quantum states of rank at most `k`.

## Main results

* `sqrt_trace_estimation_lower_bound`: Corollary 1.2 (`cor:half-power-intro`).
* `abs_probSqrtTrace_sub_le_sqrt_two_tvDist`: TV-continuity inequality (`eq:T-TV-continuity`).
* `spectrum_estimation_lower_bound`: Corollary 1.3 (`cor:spectrum-intro`).
* `rankDistance_eq_tail_sum`, `probSqrtTrace_le_sqrt_div_add_sqrt_tail`,
  `rank_testing_lower_bound`: the exact rank-distance tail identity (`eq:rank-distance-tail`),
  tail inequality (`eq:T-rank-tail`), and Corollary 5.1 (`cor:rank-testing`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology InnerProductSpace

namespace Papers.arxiv_2608_01770

/-! ### Corollary 1.2: Normalized square-root trace estimation (`cor:half-power-intro`) -/

section SqrtTraceEstimation

/-- Mixed-sample estimation predicate for `T_r(ρ) = (1 / √r) tr(√ρ)`. -/
def SqrtTraceEstSucceeds (r : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ E : QuantumEstimator (Fin r) n ℝ,
    ∀ ρ : Matrix (Fin r) (Fin r) ℂ, IsDensityMatrix ρ →
      (2 / 3 : ℝ) ≤ E.prob (tensorPowMatrix ρ n) {y : ℝ | |y - sqrtTraceFunc r ρ| ≤ δ}

/-- Purified-sample estimation predicate for `T_r(ρ)` (given copies of a purification `|ψ⟩` on
`ℂ^r ⊗ ℂ^r`). -/
def SqrtTracePurifiedEstSucceeds (r : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ E : QuantumEstimator (Fin r × Fin r) n ℝ,
    ∀ v : EuclideanSpace ℂ (Fin r × Fin r), ‖v‖ = 1 →
      (2 / 3 : ℝ) ≤ E.prob (tensorPowMatrix (pureState v) n)
        {y : ℝ | |y - sqrtTraceFunc r (partialTraceRight (pureState v))| ≤ δ}

/-- Mixed-copy estimation reduces to purified-copy estimation by tracing out the purifying
register. -/
theorem SqrtTraceEstSucceeds.toPurified {r n : ℕ} {δ : ℝ}
    (h : SqrtTraceEstSucceeds r δ n) : SqrtTracePurifiedEstSucceeds r δ n := by
  rcases h with ⟨E, hE⟩
  refine ⟨E.liftPurified (Fin r), fun v hv ↦ ?_⟩
  rw [E.prob_liftPurified]
  exact hE (partialTraceRight (pureState v)) (isDensityMatrix_pureState hv).partialTraceRight

/-- No `0`-copy purified estimator can estimate `T_r(ρ)` to additive error `< (1 - 1 / √2) / 2`
for `r ≥ 2` (witnessed by `|0, 0⟩` vs. `|ϕ⟩_{BE}`). -/
private lemma not_sqrtTracePurifiedEstSucceeds_zero {r : ℕ} (hr : 2 ≤ r)
    {δ : ℝ} (hδ : 2 * δ < 1 - 1 / Real.sqrt 2) :
    ¬ SqrtTracePurifiedEstSucceeds r δ 0 := by
  rintro ⟨E, hE⟩
  have hr_pos : 0 < r := by omega
  let v₀ : EuclideanSpace ℂ (Fin r × Fin r) :=
    WithLp.toLp 2 fun p ↦ if p = (⟨0, hr_pos⟩, ⟨0, hr_pos⟩) then (1 : ℂ) else 0
  have hv₀ : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (⟨0, hr_pos⟩, ⟨0, hr_pos⟩)]
      · simp [v₀]
      · intro p _ hp; simp [v₀, hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg v₀]
  let v₁ : EuclideanSpace ℂ (Fin r × Fin r) := maxEntangledB r
  have hv₁ : ‖v₁‖ = 1 := norm_maxEntangledB hr_pos
  have hρ₀ : partialTraceRight (pureState v₀) =
      Matrix.of fun i j ↦ if i = ⟨0, hr_pos⟩ ∧ j = ⟨0, hr_pos⟩ then (1 : ℂ) else 0 := by
    ext i j
    simp only [partialTraceRight_apply, pureState_apply, Matrix.of_apply, v₀]
    rw [Finset.sum_eq_single ⟨0, hr_pos⟩]
    · by_cases hi : i = ⟨0, hr_pos⟩ <;> by_cases hj : j = ⟨0, hr_pos⟩ <;> simp [hi, hj]
    · intro e _ he; simp [he]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT₀ : sqrtTraceFunc r (partialTraceRight (pureState v₀)) = 1 / Real.sqrt (r : ℝ) := by
    let P : Matrix (Fin r) (Fin r) ℂ := partialTraceRight (pureState v₀)
    have hP_psd : P.PosSemidef :=
      (isDensityMatrix_pureState hv₀).partialTraceRight.1
    have hP_sq : P * P = P := by
      ext i j
      simp only [P, hρ₀, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨0, hr_pos⟩]
      · by_cases hi : i = ⟨0, hr_pos⟩ <;> by_cases hj : j = ⟨0, hr_pos⟩ <;> simp [hi, hj]
      · intro e _ he; simp [he]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsqrt : CFC.sqrt P = P :=
      (CFC.sqrt_eq_iff P P hP_psd.nonneg hP_psd.nonneg).mpr hP_sq
    rw [sqrtTraceFunc_eq]
    change (CFC.sqrt P).trace.re / Real.sqrt (r : ℝ) = 1 / Real.sqrt (r : ℝ)
    rw [hsqrt, (isDensityMatrix_pureState hv₀).partialTraceRight.2, Complex.one_re]
  have hT₀_le : sqrtTraceFunc r (partialTraceRight (pureState v₀)) ≤ 1 / Real.sqrt 2 := by
    rw [hT₀]
    exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_le_sqrt (by exact_mod_cast hr))
  have hρ₁ : partialTraceRight (pureState v₁) =
      (((r : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) := by
    ext i j
    simp only [partialTraceRight_apply, pureState_apply, v₁, maxEntangledB_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r)]
      · simp [hij, Ne.symm hij]
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT₁ : sqrtTraceFunc r (partialTraceRight (pureState v₁)) = 1 := by
    have hcast : ((r : ℝ)⁻¹ : ℂ) = (((r : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [sqrtTraceFunc_eq, hρ₁, hcast,
      cfc_sqrt_smul_posSemidef (by positivity) Matrix.PosSemidef.one, CFC.sqrt_one,
      Real.sqrt_inv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re]
    have hsr : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr_pos)
    have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg r)
    field_simp [ne_of_gt hsr]
    linarith
  -- Apply `two_prior_lower_bound` on `n = 0` copies with Dirac measures on `v₀, v₁`.
  have hdist0 : traceDistance
      (matrixIntegral (fun v : EuclideanSpace ℂ (Fin r × Fin r) ↦ tensorPowMatrix (pureState v) 0)
        (Measure.dirac v₀))
      (matrixIntegral (fun v : EuclideanSpace ℂ (Fin r × Fin r) ↦ tensorPowMatrix (pureState v) 0)
        (Measure.dirac v₁)) < 1 / 3 := by
    have heq :
        matrixIntegral (fun v : EuclideanSpace ℂ (Fin r × Fin r) ↦ tensorPowMatrix (pureState v) 0)
          (Measure.dirac v₀) =
        matrixIntegral (fun v : EuclideanSpace ℂ (Fin r × Fin r) ↦ tensorPowMatrix (pureState v) 0)
          (Measure.dirac v₁) := by
      ext f g
      simp [matrixIntegral_apply, tensorPowMatrix_apply]
    rw [heq, traceDistance_self]
    norm_num
  exact two_prior_lower_bound
    (μ₀ := Measure.dirac v₀) (μ₁ := Measure.dirac v₁)
    (state₀ := fun v ↦ pureState v) (state₁ := fun v ↦ pureState v)
    (T := fun ρ ↦ sqrtTraceFunc r (partialTraceRight ρ))
    (L := 1 / Real.sqrt 2) (H := 1) (ε := δ) (n := 0)
    (by simp [isDensityMatrix_pureState hv₀])
    (by simp [isDensityMatrix_pureState hv₁])
    (fun f g ↦ integrable_dirac (by simp))
    (fun f g ↦ integrable_dirac (by simp))
    (by simpa [one_div] using hT₀_le)
    (by simp [hT₁])
    hδ hdist0 E
    (by simp [hE v₀ hv₀])
    (by simp [hE v₁ hv₁])

/-- **Corollary 1.2 (`cor:half-power-intro`, normalized square-root trace estimation)**:
there exist universal constants `c, C, δ₀ > 0` such that for every `r ≥ 2`, estimating
`T_r(ρ) = (1 / √r) tr(√ρ)` to additive error `δ₀` with success probability at least `2 / 3`
requires at least `c r² / (log r)^C` copies, even when given copies of an arbitrary purification
of `ρ`. -/
theorem sqrt_trace_estimation_lower_bound :
    ∃ (c C δ₀ : ℝ), 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧
      ∀ (r : ℕ), 2 ≤ r → ∀ (n : ℕ),
        (SqrtTracePurifiedEstSucceeds r δ₀ n → c * (r : ℝ) ^ 2 / (Real.log r) ^ C ≤ (n : ℝ)) ∧
        (SqrtTraceEstSucceeds r δ₀ n → c * (r : ℝ) ^ 2 / (Real.log r) ^ C ≤ (n : ℝ)) := by
  obtain ⟨γ, α_star, C₂, r₀, hγ_pos, _, _, _, hC₂_ge, hr₀_ge, hpkg⟩ := base_separated_priors_package
  let δ₀ : ℝ := min (3 * γ / 16) ((1 - 1 / Real.sqrt 2) / 4)
  have h1s2 : (0 : ℝ) < 1 - 1 / Real.sqrt 2 := by
    have hlt : (1 : ℝ) < Real.sqrt 2 := by
      have := Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
      rwa [Real.sqrt_one] at this
    rw [sub_pos, div_lt_one (by positivity)]
    exact hlt
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  let c : ℝ := min 1 ((Real.log 2) ^ C₂ / (r₀ : ℝ) ^ 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := lt_min one_pos (by positivity)
  refine ⟨c, C₂, δ₀, hc_pos, by linarith, hδ₀_pos, fun r hr n ↦ ?_⟩
  have hpur : SqrtTracePurifiedEstSucceeds r δ₀ n →
      c * (r : ℝ) ^ 2 / (Real.log r) ^ C₂ ≤ (n : ℝ) := by
    intro hsucc
    by_cases hbig : r₀ ≤ r
    · obtain ⟨m, μ₀, μ₁, hm1, hm_ge, hprob₀, hprob₁, hnz₀, hnz₁, _, _, hlow₀, hhigh₁, hdt_base⟩ :=
        hpkg r hbig
      have : IsProbabilityMeasure μ₀ := hprob₀
      have : IsProbabilityMeasure μ₁ := hprob₁
      by_contra hlt
      push Not at hlt
      have hn_le_m : n ≤ m := by
        have h1 : (n : ℝ) < (m : ℝ) := by
          have hc1 : c ≤ 1 := min_le_left _ _
          have hstep : c * (r : ℝ) ^ 2 / (Real.log r) ^ C₂ ≤ (r : ℝ) ^ 2 / (Real.log r) ^ C₂ := by
            rw [mul_div_assoc]
            exact mul_le_of_le_one_left (by positivity) hc1
          linarith
        exact_mod_cast h1.le
      have hdt_n : traceDistance (avgPureState μ₀ n) (avgPureState μ₁ n) < 1 / 3 := by
        have h1 := traceDistance_avgPureState_le_of_le hn_le_m hnz₀ hnz₁
        have h2 : 3 / (r : ℝ) ≤ 3 / 16 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by exact_mod_cast le_trans hr₀_ge hbig)
        linarith
      rcases hsucc with ⟨E, hE⟩
      have hstat₀ : ∀ᵐ G ∂μ₀, IsDensityMatrix (pureState (normalizedVec G)) :=
        hnz₀.mono fun G hG ↦ isDensityMatrix_pureState (norm_normalizedVec hG)
      have hstat₁ : ∀ᵐ G ∂μ₁, IsDensityMatrix (pureState (normalizedVec G)) :=
        hnz₁.mono fun G hG ↦ isDensityMatrix_pureState (norm_normalizedVec hG)
      have hint₀ := integrable_tensorPowMatrix_of_ae_dm (n := n)
        measurable_pureState_normalizedVec hstat₀
      have hint₁ := integrable_tensorPowMatrix_of_ae_dm (n := n)
        measurable_pureState_normalizedVec hstat₁
      have hT₀ : ∀ᵐ G ∂μ₀, sqrtTraceFunc r (partialTraceRight (pureState (normalizedVec G))) ≤
          γ / 4 := by
        filter_upwards [hlow₀] with G hlow
        rw [sqrtTraceFunc_eq_normalizedNuclear G]; exact hlow.2
      have hT₁ : ∀ᵐ G ∂μ₁, γ ≤
          sqrtTraceFunc r (partialTraceRight (pureState (normalizedVec G))) := by
        filter_upwards [hhigh₁] with G hhigh
        rw [sqrtTraceFunc_eq_normalizedNuclear G]; exact hhigh
      have hgap : 2 * δ₀ < γ - γ / 4 := by
        have : δ₀ ≤ 3 * γ / 16 := min_le_left _ _
        linarith
      have hacc₀ : ∀ᵐ G ∂μ₀, (2 / 3 : ℝ) ≤
          E.prob (tensorPowMatrix (pureState (normalizedVec G)) n)
            {y : ℝ | |y - sqrtTraceFunc r (partialTraceRight (pureState (normalizedVec G)))| ≤
              δ₀} :=
        hnz₀.mono fun G hG ↦ hE (normalizedVec G) (norm_normalizedVec hG)
      have hacc₁ : ∀ᵐ G ∂μ₁, (2 / 3 : ℝ) ≤
          E.prob (tensorPowMatrix (pureState (normalizedVec G)) n)
            {y : ℝ | |y - sqrtTraceFunc r (partialTraceRight (pureState (normalizedVec G)))| ≤
              δ₀} :=
        hnz₁.mono fun G hG ↦ hE (normalizedVec G) (norm_normalizedVec hG)
      rw [avgPureState_eq, avgPureState_eq] at hdt_n
      exact two_prior_lower_bound
        (state₀ := fun G ↦ pureState (normalizedVec G))
        (state₁ := fun G ↦ pureState (normalizedVec G))
        (T := fun ρ ↦ sqrtTraceFunc r (partialTraceRight ρ))
        hstat₀ hstat₁ hint₀ hint₁ hT₀ hT₁ hgap hdt_n E hacc₀ hacc₁
    · -- Small regime `2 ≤ r < r₀`: `n ≥ 1` while `c r² / (log r)^{C₂} ≤ 1`.
      have hδ_small : 2 * δ₀ < 1 - 1 / Real.sqrt 2 := by
        have : δ₀ ≤ (1 - 1 / Real.sqrt 2) / 4 := min_le_right _ _
        linarith
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact not_sqrtTracePurifiedEstSucceeds_zero hr hδ_small hsucc
      have hle1 : c * (r : ℝ) ^ 2 / (Real.log r) ^ C₂ ≤ 1 := by
        have hc2 : c ≤ (Real.log 2) ^ C₂ / (r₀ : ℝ) ^ 2 := min_le_right _ _
        have hlog_ge : (Real.log 2) ^ C₂ ≤ (Real.log (r : ℝ)) ^ C₂ :=
          Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log (by norm_num) (by exact_mod_cast hr))
            (by linarith)
        have hr_le : (r : ℝ) ^ 2 ≤ (r₀ : ℝ) ^ 2 := by
          have : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast (by omega : r ≤ r₀)
          nlinarith
        have hlog_pos : 0 < (Real.log (r : ℝ)) ^ C₂ :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos hlog2_pos C₂) hlog_ge
        rw [div_le_one hlog_pos]
        calc
          c * (r : ℝ) ^ 2 ≤ ((Real.log 2) ^ C₂ / (r₀ : ℝ) ^ 2) * (r₀ : ℝ) ^ 2 :=
            mul_le_mul hc2 hr_le (sq_nonneg _) (by positivity)
          _ = (Real.log 2) ^ C₂ := div_mul_cancel₀ _ (by positivity)
          _ ≤ (Real.log (r : ℝ)) ^ C₂ := hlog_ge
      exact hle1.trans (by exact_mod_cast hn1)
  exact ⟨hpur, fun hm ↦ hpur hm.toPurified⟩

end SqrtTraceEstimation

/-! ### Sorted spectrum, TV continuity (`eq:T-TV-continuity`), and Corollary 1.3 -/

section SpectrumEstimation

/-- The eigenvalues of a Hermitian `r × r` matrix sorted in nonincreasing order
`p_0 ≥ p_1 ≥ ⋯ ≥ p_{r-1}`. -/
noncomputable def sortedSpectrum {r : ℕ} {ρ : Matrix (Fin r) (Fin r) ℂ}
    (hρ : ρ.IsHermitian) : Fin r → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hρ).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := r))

/-- Normalized square-root functional `T_r(p) = (1 / √r) ∑_i √(p_i)` on spectral vectors. -/
noncomputable def probSqrtTrace (r : ℕ) (p : Fin r → ℝ) : ℝ :=
  (∑ i : Fin r, Real.sqrt (p i)) / Real.sqrt (r : ℝ)

theorem sortedSpectrum_antitone {r : ℕ} {ρ : Matrix (Fin r) (Fin r) ℂ}
    (hρ : ρ.IsHermitian) : Antitone (sortedSpectrum hρ) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hρ).eigenvalues_antitone
    (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := r))

/-- Unitary diagonalization of a Hermitian matrix `ρ` with `sortedSpectrum hρ` on the diagonal. -/
theorem exists_unitary_diag_sortedSpectrum {r : ℕ} {ρ : Matrix (Fin r) (Fin r) ℂ}
    (hρ : ρ.IsHermitian) :
    ∃ U : Matrix (Fin r) (Fin r) ℂ,
      U ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      ρ = U * Matrix.diagonal (fun j ↦ (sortedSpectrum hρ j : ℂ)) * Uᴴ := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hρ
  let hn := finrank_euclideanSpace_fin (𝕜 := ℂ) (n := r)
  let u := hS.eigenvectorBasis hn
  let U : Matrix (Fin r) (Fin r) ℂ :=
    (EuclideanSpace.basisFun (Fin r) ℂ).toBasis.toMatrix u.toBasis
  have hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ :=
    (EuclideanSpace.basisFun (Fin r) ℂ).toMatrix_orthonormalBasis_mem_unitary u
  have hU1 : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_apply (i j : Fin r) : U i j = (u j).ofLp i := by
    simp [U, Module.Basis.toMatrix_apply]
  have hU_mulVec (j : Fin r) : U *ᵥ Pi.single j (1 : ℂ) = (u j).ofLp := by
    ext i
    simp [hU_apply]
  have hρ_eig (j : Fin r) : ρ *ᵥ (u j).ofLp = (sortedSpectrum hρ j : ℂ) • (u j).ofLp := by
    have h := congrArg WithLp.ofLp (hS.apply_eigenvectorBasis hn j)
    change ρ *ᵥ (u j).ofLp = ((hS.eigenvalues hn j : ℝ) • u j).ofLp at h
    simpa [sortedSpectrum, u, Complex.real_smul] using h
  have hconj : Uᴴ * ρ * U = Matrix.diagonal (fun j ↦ (sortedSpectrum hρ j : ℂ)) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_mulVec, hρ_eig,
      Matrix.mulVec_smul, ← hU_mulVec, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec,
      Matrix.diagonal_mulVec_single]
    ext i
    simp [Pi.single_apply]
  refine ⟨U, hU, ?_⟩
  calc
    ρ = (U * Uᴴ) * ρ * (U * Uᴴ) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * ρ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun j ↦ (sortedSpectrum hρ j : ℂ)) * Uᴴ := by rw [hconj]

theorem sortedSpectrum_nonneg {r : ℕ} {ρ : Matrix (Fin r) (Fin r) ℂ}
    (hρ : ρ.PosSemidef) (j : Fin r) : 0 ≤ sortedSpectrum hρ.isHermitian j := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_sortedSpectrum hρ.isHermitian
  have hU2 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hD : Matrix.diagonal (fun i ↦ (sortedSpectrum hρ.isHermitian i : ℂ)) = Uᴴ * ρ * U := by
    calc
      Matrix.diagonal (fun i ↦ (sortedSpectrum hρ.isHermitian i : ℂ))
        = Uᴴ * (U * Matrix.diagonal (fun i ↦ (sortedSpectrum hρ.isHermitian i : ℂ)) * Uᴴ) * U := by
            simp only [Matrix.mul_assoc, hU2, Matrix.mul_one]
            rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      _ = Uᴴ * ρ * U := by rw [← hspec]
  have hD_psd : (Matrix.diagonal (fun i ↦ (sortedSpectrum hρ.isHermitian i : ℂ))).PosSemidef := by
    rw [hD]
    simpa [Matrix.conjTranspose_conjTranspose] using hρ.mul_mul_conjTranspose_same Uᴴ
  have hnn := (Matrix.posSemidef_diagonal_iff.mp hD_psd) j
  exact (Complex.nonneg_iff.mp hnn).1

theorem sum_sortedSpectrum {r : ℕ} {ρ : Matrix (Fin r) (Fin r) ℂ}
    (hρ : IsDensityMatrix ρ) : ∑ j : Fin r, sortedSpectrum hρ.1.isHermitian j = 1 := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_sortedSpectrum hρ.1.isHermitian
  have hU2 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have htr : ρ.trace = ∑ j : Fin r, (sortedSpectrum hρ.1.isHermitian j : ℂ) := by
    calc
      ρ.trace
        = (U * Matrix.diagonal (fun j ↦ (sortedSpectrum hρ.1.isHermitian j : ℂ)) * Uᴴ).trace :=
            congrArg Matrix.trace hspec
      _ = ∑ j : Fin r, (sortedSpectrum hρ.1.isHermitian j : ℂ) := by
            rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]
  have := congrArg Complex.re (hρ.2.symm.trans htr)
  simpa [Complex.re_sum] using this.symm

theorem sqrtTraceFunc_eq_probSqrtTrace {r : ℕ} {ρ : Matrix (Fin r) (Fin r) ℂ}
    (hρ : ρ.PosSemidef) :
    sqrtTraceFunc r ρ = probSqrtTrace r (sortedSpectrum hρ.isHermitian) := by
  obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_sortedSpectrum hρ.isHermitian
  have hU2 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  let D : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.diagonal (fun j ↦ (Real.sqrt (sortedSpectrum hρ.isHermitian j) : ℂ))
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro j
    exact Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩
  have hsq : (U * D * Uᴴ) * (U * D * Uᴴ) = ρ := by
    calc
      (U * D * Uᴴ) * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j ↦ (sortedSpectrum hρ.isHermitian j : ℂ)) * Uᴴ := by
          congr 2
          ext i j
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          split_ifs with h
          · subst h
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sortedSpectrum_nonneg hρ i)]
          · rfl
      _ = ρ := hspec.symm
  have hsqrt : CFC.sqrt ρ = U * D * Uᴴ :=
    (CFC.sqrt_eq_iff ρ (U * D * Uᴴ) hρ.nonneg (hD_psd.mul_mul_conjTranspose_same U).nonneg).mpr hsq
  rw [sqrtTraceFunc_eq]
  unfold probSqrtTrace
  rw [hsqrt, Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  congr 1

/-- **TV-continuity of `T_r` (`eq:T-TV-continuity`)**:
for `0 < r` and nonnegative vectors `p, q : Fin r → ℝ`,
`|T_r(p) - T_r(q)| ≤ √(2 TV(p, q))`. -/
theorem abs_probSqrtTrace_sub_le_sqrt_two_tvDist {r : ℕ} (hr : 0 < r)
    {p q : Fin r → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    |probSqrtTrace r p - probSqrtTrace r q| ≤ Real.sqrt (2 * tvDist p q) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
  have h1 : |probSqrtTrace r p - probSqrtTrace r q| ≤
      (∑ i : Fin r, |Real.sqrt (p i) - Real.sqrt (q i)|) / Real.sqrt (r : ℝ) := by
    unfold probSqrtTrace
    rw [← sub_div, abs_div, abs_of_pos hsr_pos, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hsr_pos.le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |Real.sqrt (p i) - Real.sqrt (q i)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hhel : ∑ i : Fin r, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 ≤ 2 * tvDist p q := by
    rw [tvDist_eq_half_sum_abs]
    have h2 : 2 * ((1 / 2 : ℝ) * ∑ i : Fin r, |p i - q i|) = ∑ i : Fin r, |p i - q i| := by ring
    rw [h2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have ha : 0 ≤ Real.sqrt (p i) := Real.sqrt_nonneg _
    have hb : 0 ≤ Real.sqrt (q i) := Real.sqrt_nonneg _
    have hdiff : |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i)) =
        |p i - q i| := by
      rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul]
      congr 1
      have hpa := Real.mul_self_sqrt (hp i)
      have hqb := Real.mul_self_sqrt (hq i)
      nlinarith
    have hle : |Real.sqrt (p i) - Real.sqrt (q i)| ≤ Real.sqrt (p i) + Real.sqrt (q i) := by
      rw [abs_le]; constructor <;> linarith
    calc
      (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2
        = |Real.sqrt (p i) - Real.sqrt (q i)| * |Real.sqrt (p i) - Real.sqrt (q i)| := by
          rw [← sq_abs, sq]
      _ ≤ |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i)) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = |p i - q i| := hdiff
  have hsq :
      ((∑ i : Fin r, |Real.sqrt (p i) - Real.sqrt (q i)|) / Real.sqrt (r : ℝ)) ^ 2 ≤
        2 * tvDist p q := by
    rw [div_pow, Real.sq_sqrt hrpos.le, div_le_iff₀ hrpos]
    calc
      (∑ i : Fin r, |Real.sqrt (p i) - Real.sqrt (q i)|) ^ 2
        ≤ (r : ℝ) * ∑ i : Fin r, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := hcs
      _ ≤ (r : ℝ) * (2 * tvDist p q) := mul_le_mul_of_nonneg_left hhel hrpos.le
      _ = 2 * tvDist p q * (r : ℝ) := by ring
  calc
    |probSqrtTrace r p - probSqrtTrace r q|
      ≤ (∑ i : Fin r, |Real.sqrt (p i) - Real.sqrt (q i)|) / Real.sqrt (r : ℝ) := h1
    _ = Real.sqrt (((∑ i : Fin r, |Real.sqrt (p i) - Real.sqrt (q i)|) / Real.sqrt (r : ℝ)) ^ 2) :=
        (Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsr_pos.le)).symm
    _ ≤ Real.sqrt (2 * tvDist p q) := Real.sqrt_le_sqrt hsq

/-- Mixed-sample estimation predicate for outputting a probability vector within TV distance `δ`
of `sortedSpectrum hρ`. -/
def SpectrumEstSucceeds (r : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ E : QuantumEstimator (Fin r) n (Fin r → ℝ),
    ∀ (ρ : Matrix (Fin r) (Fin r) ℂ) (hρ : IsDensityMatrix ρ),
      (2 / 3 : ℝ) ≤ E.prob (tensorPowMatrix ρ n)
        {p : Fin r → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
          tvDist p (sortedSpectrum hρ.1.isHermitian) ≤ δ}

/-- Purified-sample estimation predicate for quantum spectrum estimation. -/
def SpectrumPurifiedEstSucceeds (r : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ E : QuantumEstimator (Fin r × Fin r) n (Fin r → ℝ),
    ∀ (v : EuclideanSpace ℂ (Fin r × Fin r)) (hv : ‖v‖ = 1),
      (2 / 3 : ℝ) ≤ E.prob (tensorPowMatrix (pureState v) n)
        {p : Fin r → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
          tvDist p (sortedSpectrum
            (isDensityMatrix_pureState hv).partialTraceRight.1.isHermitian) ≤ δ}

/-- Mixed-copy spectrum estimation reduces to purified-copy spectrum estimation. -/
theorem SpectrumEstSucceeds.toPurified {r n : ℕ} {δ : ℝ}
    (h : SpectrumEstSucceeds r δ n) : SpectrumPurifiedEstSucceeds r δ n := by
  rcases h with ⟨E, hE⟩
  refine ⟨E.liftPurified (Fin r), fun v hv ↦ ?_⟩
  rw [E.prob_liftPurified]
  exact hE (partialTraceRight (pureState v)) (isDensityMatrix_pureState hv).partialTraceRight

/-- **Corollary 1.3 (`cor:spectrum-intro`, quantum spectrum estimation)**:
there exist universal constants `c, C, δ₀ > 0` such that for every `r ≥ 2`, estimating the sorted
spectrum of an arbitrary `r`-dimensional quantum state within total variation distance `δ₀` with
success probability at least `2 / 3` requires at least `c r² / (log r)^C` copies, even when given
copies of an arbitrary purification of the state. -/
theorem spectrum_estimation_lower_bound :
    ∃ (c C δ₀ : ℝ), 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧
      ∀ (r : ℕ), 2 ≤ r → ∀ (n : ℕ),
        (SpectrumPurifiedEstSucceeds r δ₀ n → c * (r : ℝ) ^ 2 / (Real.log r) ^ C ≤ (n : ℝ)) ∧
        (SpectrumEstSucceeds r δ₀ n → c * (r : ℝ) ^ 2 / (Real.log r) ^ C ≤ (n : ℝ)) := by
  obtain ⟨c, C, δ₁, hc, hC, hδ₁, hhalf⟩ := sqrt_trace_estimation_lower_bound
  let δ₀ : ℝ := δ₁ ^ 2 / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨c, C, δ₀, hc, hC, hδ₀_pos, fun r hr n ↦ ?_⟩
  have hpur : SpectrumPurifiedEstSucceeds r δ₀ n →
      c * (r : ℝ) ^ 2 / (Real.log r) ^ C ≤ (n : ℝ) := by
    rintro ⟨E, hE⟩
    refine (hhalf r hr n).1 ?_
    have hmeas_T : Measurable (probSqrtTrace r) := by
      unfold probSqrtTrace
      refine Measurable.div_const ?_ _
      exact Finset.measurable_sum _ fun i _ ↦
        Real.continuous_sqrt.measurable.comp (measurable_pi_apply i)
    refine ⟨E.map (probSqrtTrace r) hmeas_T, fun v hv ↦ ?_⟩
    rw [E.prob_map]
    let ρ := partialTraceRight (pureState v)
    have hρ : IsDensityMatrix ρ := (isDensityMatrix_pureState hv).partialTraceRight
    let S₁ : Set (Fin r → ℝ) :=
      {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ tvDist p (sortedSpectrum hρ.1.isHermitian) ≤ δ₀}
    let S₂ : Set (Fin r → ℝ) :=
      probSqrtTrace r ⁻¹' {y : ℝ | |y - sqrtTraceFunc r ρ| ≤ δ₁}
    have hS₁ : MeasurableSet S₁ := by
      have h1 : MeasurableSet {p : Fin r → ℝ | ∀ i, 0 ≤ p i} := by
        have : {p : Fin r → ℝ | ∀ i, 0 ≤ p i} = ⋂ i : Fin r, {p | 0 ≤ p i} := by ext p; simp
        rw [this]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
      have h2 : MeasurableSet {p : Fin r → ℝ | ∑ i : Fin r, p i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
          |>.measurableSet
      have h3 : MeasurableSet {p : Fin r → ℝ |
          tvDist p (sortedSpectrum hρ.1.isHermitian) ≤ δ₀} := by
        simp_rw [tvDist_eq_half_sum_abs]
        have hcont : Continuous (fun p : Fin r → ℝ ↦
            (1 / 2 : ℝ) * ∑ i : Fin r, |p i - sortedSpectrum hρ.1.isHermitian i|) :=
          continuous_const.mul (continuous_finsetSum _ fun i _ ↦
            continuous_abs.comp ((continuous_apply i).sub continuous_const))
        exact (isClosed_le hcont continuous_const).measurableSet
      exact h1.inter (h2.inter h3)
    have hS₂ : MeasurableSet S₂ :=
      hmeas_T ((isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet)
    have hsub : S₁ ⊆ S₂ := by
      intro p hp
      rcases hp with ⟨hp_nn, _, htv⟩
      change |probSqrtTrace r p - sqrtTraceFunc r ρ| ≤ δ₁
      rw [sqrtTraceFunc_eq_probSqrtTrace hρ.1]
      calc
        |probSqrtTrace r p - probSqrtTrace r (sortedSpectrum hρ.1.isHermitian)|
          ≤ Real.sqrt (2 * tvDist p (sortedSpectrum hρ.1.isHermitian)) :=
            abs_probSqrtTrace_sub_le_sqrt_two_tvDist (by omega) hp_nn
              (sortedSpectrum_nonneg hρ.1)
        _ ≤ Real.sqrt (2 * δ₀) := Real.sqrt_le_sqrt (by linarith)
        _ = δ₁ := by
            have h2δ : 2 * δ₀ = δ₁ ^ 2 := by dsimp [δ₀]; ring
            rw [h2δ, Real.sqrt_sq hδ₁.le]
    exact (hE v hv).trans
      (E.prob_mono (posSemidef_tensorPowMatrix (isDensityMatrix_pureState hv).1 n) hS₁ hS₂ hsub)
  exact ⟨hpur, fun hm ↦ hpur hm.toPurified⟩

end SpectrumEstimation

/-! ### Rank-distance tail identity (`eq:rank-distance-tail`) and Corollary 5.1 -/

section RankTesting

/-- Trace distance `dist_k(ρ)` from an `r`-dimensional state `ρ` to the set of density matrices of
rank at most `k` (`main.tex:1491-1495`). -/
noncomputable def rankDistance {r : ℕ} (k : ℕ) (ρ : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  sInf {d : ℝ | ∃ τ : Matrix (Fin r) (Fin r) ℂ,
    IsDensityMatrix τ ∧ τ.rank ≤ k ∧ d = traceDistance ρ τ}

/-- **Exact rank-distance tail identity (`eq:rank-distance-tail`)**:
for any `1 ≤ k` and density matrix `ρ` on `ℂ^r`,
`dist_k(ρ) = ∑_{j ≥ k} p_j`, where `p_0 ≥ ⋯ ≥ p_{r-1}` is `sortedSpectrum hρ.1.isHermitian`. -/
theorem rankDistance_eq_tail_sum {r k : ℕ} (hk : 1 ≤ k) {ρ : Matrix (Fin r) (Fin r) ℂ}
    (hρ : IsDensityMatrix ρ) :
    rankDistance k ρ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)),
        sortedSpectrum hρ.1.isHermitian j := by
  let S : Set ℝ := {d : ℝ | ∃ τ : Matrix (Fin r) (Fin r) ℂ,
    IsDensityMatrix τ ∧ τ.rank ≤ k ∧ d = traceDistance ρ τ}
  let p := sortedSpectrum hρ.1.isHermitian
  let tail : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)), p j
  change sInf S = tail
  have hr_pos : 0 < r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    subst h0
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    have := hρ.2
    rw [htr0] at this
    exact zero_ne_one this
  by_cases hkr : r ≤ k
  · have htail0 : tail = 0 := by
      dsimp [tail]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have := (Finset.mem_filter.mp hj).2
      omega
    rw [htail0]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨ρ, hρ, ?_, (traceDistance_self ρ).symm⟩
      · rintro d ⟨τ, _, _, rfl⟩; exact traceDistance_nonneg ρ τ
      · exact (Matrix.rank_le_height ρ).trans (by simp [hkr])
    · refine le_csInf ⟨0, ρ, hρ, (Matrix.rank_le_height ρ).trans (by simp [hkr]),
        (traceDistance_self ρ).symm⟩ ?_
      rintro d ⟨τ, _, _, rfl⟩; exact traceDistance_nonneg ρ τ
  · have hkltr : k < r := Nat.lt_of_not_ge hkr
    -- Upper bound: attain `tail` by moving the tail mass onto the top eigenstate `u_0`.
    have hmem : tail ∈ S := by
      obtain ⟨U, hU, hspec⟩ := exists_unitary_diag_sortedSpectrum hρ.1.isHermitian
      have hU2 : Uᴴ * U = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
      let q : Fin r → ℝ := fun j ↦
        if (j : ℕ) = 0 then p j + tail
        else if (j : ℕ) < k then p j
        else 0
      let τ : Matrix (Fin r) (Fin r) ℂ := U * Matrix.diagonal (fun j ↦ (q j : ℂ)) * Uᴴ
      have hp_nn : ∀ j, 0 ≤ p j := sortedSpectrum_nonneg hρ.1
      have htail_nn : 0 ≤ tail := Finset.sum_nonneg fun j _ ↦ hp_nn j
      have hq_nn (j : Fin r) : 0 ≤ q j := by
        dsimp [q]
        split_ifs
        · exact add_nonneg (hp_nn j) htail_nn
        · exact hp_nn j
        · exact le_refl 0
      have hτ_psd : τ.PosSemidef := by
        have hD : (Matrix.diagonal (fun j ↦ (q j : ℂ))).PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro j; exact Complex.nonneg_iff.mpr ⟨hq_nn j, rfl⟩
        exact hD.mul_mul_conjTranspose_same U
      have hq_sum : ∑ j : Fin r, q j = 1 := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r)))
          (p := fun j : Fin r ↦ (j : ℕ) < k) (f := p)).symm
        have hnot_eq : Finset.univ.filter (fun j : Fin r ↦ ¬ (j : ℕ) < k) =
            Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        have hsum_p : ∑ j : Fin r, p j = 1 := sum_sortedSpectrum hρ
        have hsum_lt : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k), p j + tail = 1 := by
          dsimp [tail]; rw [← hnot_eq, ← hsplit, hsum_p]
        have h0mem : (⟨0, hr_pos⟩ : Fin r) ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k) := by
          simp; omega
        have hq_eq : ∑ j : Fin r, q j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k), p j) + tail := by
          have h1 : ∑ j : Fin r, q j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k), q j := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
            have hge : k ≤ (j : ℕ) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
              exact hj
            have hne0 : (j : ℕ) ≠ 0 := by omega
            have hnotlt : ¬ (j : ℕ) < k := by omega
            simp [q, hne0, hnotlt]
          rw [h1, ← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ p h0mem]
          have hq0 : q ⟨0, hr_pos⟩ = p ⟨0, hr_pos⟩ + tail := by simp [q]
          have herase :
              ∑ j ∈ (Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k)).erase ⟨0, hr_pos⟩, q j =
              ∑ j ∈ (Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k)).erase ⟨0, hr_pos⟩, p j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne0 : (j : ℕ) ≠ 0 := by
              intro h; exact (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hlt : (j : ℕ) < k := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
            simp [q, hne0, hlt]
          rw [hq0, herase]; ring
        rw [hq_eq, hsum_lt]
      have hτ_dm : IsDensityMatrix τ := by
        refine ⟨hτ_psd, ?_⟩
        dsimp [τ]
        rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]
        exact_mod_cast hq_sum
      have hτ_rank : τ.rank ≤ k := by
        calc
          τ.rank ≤ (U * Matrix.diagonal (fun j ↦ (q j : ℂ))).rank := Matrix.rank_mul_le_left _ _
          _ ≤ (Matrix.diagonal (fun j ↦ (q j : ℂ))).rank := Matrix.rank_mul_le_right _ _
          _ ≤ k := by
            let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun j ↦ (q j : ℂ))
            let S_lt : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k)
            have hsub : LinearMap.range D.mulVecLin ≤
                Submodule.span ℂ ((fun j : Fin r ↦ Pi.single j (1 : ℂ)) '' (S_lt : Set (Fin r)))
                  := by
              rintro _ ⟨x, rfl⟩
              have hdecomp : D *ᵥ x = ∑ j ∈ S_lt, (q j * x j : ℂ) • Pi.single j (1 : ℂ) := by
                ext i
                simp only [D, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply,
                  Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
                by_cases hi : i ∈ S_lt
                · simp [hi]
                · have hge : ¬ (i : ℕ) < k := by simpa [S_lt] using hi
                  have hne0 : (i : ℕ) ≠ 0 := by omega
                  simp [hi, q, hne0, hge]
              change D *ᵥ x ∈ _
              rw [hdecomp]
              exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
                (Submodule.subset_span ⟨j, hj, rfl⟩)
            have hcard : S_lt.card = k := by
              have : S_lt = Finset.univ.image (Fin.castLE hkltr.le) := by
                ext j
                simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
                · rintro ⟨i, rfl⟩; exact i.2
              rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective _),
                Finset.card_univ, Fintype.card_fin]
            calc
              D.rank = Module.finrank ℂ (LinearMap.range D.mulVecLin) := rfl
              _ ≤ Module.finrank ℂ (Submodule.span ℂ
                    ((fun j : Fin r ↦ Pi.single j (1 : ℂ)) '' (S_lt : Set (Fin r)))) :=
                  Submodule.finrank_mono hsub
              _ ≤ S_lt.card := by
                  rw [← Finset.coe_image]
                  have hfin :
                      Module.finrank ℂ (Submodule.span ℂ
                        ((S_lt.image fun j : Fin r ↦ Pi.single j (1 : ℂ)) : Set (Fin r → ℂ))) ≤
                      (S_lt.image fun j : Fin r ↦ Pi.single j (1 : ℂ)).card := by
                    simpa using finrank_span_le_card (R := ℂ)
                      ((S_lt.image fun j : Fin r ↦ Pi.single j (1 : ℂ)) : Set (Fin r → ℂ))
                  exact hfin.trans Finset.card_image_le
              _ = k := hcard
      have hdist : traceDistance ρ τ = tail := by
        have hdiff : ρ - τ = U * Matrix.diagonal (fun j ↦ ((p j - q j : ℝ) : ℂ)) * Uᴴ := by
          rw [hspec]
          dsimp [τ]
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2
          ext i j
          simp only [Matrix.sub_apply, Matrix.diagonal_apply]
          split_ifs <;> simp [p]
        unfold traceDistance
        rw [hdiff, ← Matrix.star_eq_conjTranspose, traceNorm_mul_unitary _ (Unitary.star_mem hU),
          traceNorm_unitary_mul hU]
        have htn : (Matrix.diagonal (fun j ↦ ((p j - q j : ℝ) : ℂ))).traceNorm =
            ∑ j : Fin r, |p j - q j| := by
          let D := Matrix.diagonal (fun j ↦ ((p j - q j : ℝ) : ℂ))
          have hDhD : Dᴴ * D = Matrix.diagonal (fun j ↦ (((p j - q j) ^ 2 : ℝ) : ℂ)) := by
            ext i j
            simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
            rw [Finset.sum_eq_single i]
            · by_cases hij : i = j
              · subst hij; simp [sq]
              · simp [hij]
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ _) h
          let S_abs : Matrix (Fin r) (Fin r) ℂ :=
            Matrix.diagonal (fun j ↦ ((|p j - q j| : ℝ) : ℂ))
          have hS_psd : S_abs.PosSemidef := by
            rw [Matrix.posSemidef_diagonal_iff]
            intro j; exact Complex.nonneg_iff.mpr ⟨abs_nonneg _, rfl⟩
          have hS_sq : S_abs * S_abs = Dᴴ * D := by
            rw [hDhD]
            ext i j
            simp only [S_abs, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
            split_ifs with h
            · subst h; rw [← Complex.ofReal_mul, ← sq, sq_abs]
            · rfl
          unfold Matrix.traceNorm
          have hsqrt : CFC.sqrt (Dᴴ * D) = S_abs :=
            (CFC.sqrt_eq_iff (Dᴴ * D) S_abs
              (Matrix.posSemidef_conjTranspose_mul_self D).nonneg hS_psd.nonneg).mpr hS_sq
          rw [hsqrt, Matrix.trace_diagonal, Complex.re_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _
        rw [htn]
        have hsum_abs : ∑ j : Fin r, |p j - q j| = 2 * tail := by
          have h0mem : (⟨0, hr_pos⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ h0mem]
          have h0 : |p ⟨0, hr_pos⟩ - q ⟨0, hr_pos⟩| = tail := by
            have hq0 : q ⟨0, hr_pos⟩ = p ⟨0, hr_pos⟩ + tail := by simp [q]
            rw [hq0, show p ⟨0, hr_pos⟩ - (p ⟨0, hr_pos⟩ + tail) = -tail by ring, abs_neg,
              abs_of_nonneg htail_nn]
          have hrest :
              ∑ j ∈ Finset.univ.erase ⟨0, hr_pos⟩, |p j - q j| = tail := by
            dsimp [tail]
            rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)))
              (s₂ := Finset.univ.erase ⟨0, hr_pos⟩)]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hge : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
              have hne0 : (j : ℕ) ≠ 0 := by omega
              have hnotlt : ¬ (j : ℕ) < k := by omega
              simp [q, hne0, hnotlt, abs_of_nonneg (hp_nn j)]
            · intro j hj
              have hge : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
              exact Finset.mem_erase.mpr ⟨fun h ↦ by simp [h] at hge; omega, Finset.mem_univ j⟩
            · intro j hj hnot
              have hne0 : (j : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
              have hlt : (j : ℕ) < k := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                exact hnot
              simp [q, hne0, hlt]
          rw [h0, hrest]; ring
        rw [hsum_abs]; ring
      exact ⟨τ, hτ_dm, hτ_rank, hdist.symm⟩
    -- Lower bound: Ky Fan's trace inequality on the support projector of any rank-`≤ k` state `τ`.
    have hlb : ∀ d ∈ S, tail ≤ d := by
      rintro d ⟨τ, hτ_dm, hτ_rank, rfl⟩
      let V : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := LinearMap.range τ.toEuclideanLin
      let s : ℕ := Module.finrank ℂ V
      have hs_le_k : s ≤ k := by
        have hrange : s = τ.rank := by
          have heq : LinearMap.range τ.toEuclideanLin =
              Submodule.map (WithLp.linearEquiv 2 ℂ (Fin r → ℂ)).symm.toLinearMap
                (LinearMap.range τ.mulVecLin) := by
            ext v
            simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
            constructor
            · rintro ⟨x, rfl⟩
              exact ⟨τ *ᵥ x.ofLp, ⟨x.ofLp, rfl⟩, rfl⟩
            · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
              exact ⟨WithLp.toLp 2 x, rfl⟩
          dsimp [s, V]
          calc
            Module.finrank ℂ (LinearMap.range τ.toEuclideanLin)
              = Module.finrank ℂ
                  (Submodule.map (WithLp.linearEquiv 2 ℂ (Fin r → ℂ)).symm.toLinearMap
                    (LinearMap.range τ.mulVecLin)) :=
                congrArg (fun W : Submodule ℂ (EuclideanSpace ℂ (Fin r)) ↦ Module.finrank ℂ W) heq
            _ = Module.finrank ℂ (LinearMap.range τ.mulVecLin) :=
                LinearEquiv.finrank_map_eq _ _
            _ = τ.rank := rfl
        omega
      let b : OrthonormalBasis (Fin s) ℂ V := stdOrthonormalBasis ℂ V
      let w : Fin s → EuclideanSpace ℂ (Fin r) := fun i ↦ (b i : EuclideanSpace ℂ (Fin r))
      have hw : Orthonormal ℂ w := by
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · exact b.orthonormal.1 i
        · exact b.orthonormal.2 hij
      let P : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin s, pureState (w i)
      have hP_herm : P.IsHermitian := by
        ext a c
        simp only [P, Matrix.conjTranspose_apply, Matrix.sum_apply, pureState_apply, star_sum,
          star_mul', star_star, mul_comm]
      have hP_sq : P * P = P := by
        have hortho (i j : Fin s) : pureState (w i) * pureState (w j) =
            if i = j then pureState (w i) else 0 := by
          ext a c
          simp only [Matrix.mul_apply, pureState_apply]
          have hinner : ∑ x : Fin r, star ((w i).ofLp x) * (w j).ofLp x =
              if i = j then 1 else 0 := by
            have h1 : ⟪w i, w j⟫_ℂ = if i = j then (1 : ℂ) else 0 := by
              by_cases hij : i = j
              · subst hij
                rw [inner_self_eq_norm_sq_to_K, hw.1 i]
                simp
              · rw [hw.2 hij]; simp [hij]
            simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h1
          calc
            ∑ x : Fin r, (w i).ofLp a * star ((w i).ofLp x) * ((w j).ofLp x * star ((w j).ofLp c))
              = (w i).ofLp a * star ((w j).ofLp c) *
                  ∑ x : Fin r, star ((w i).ofLp x) * (w j).ofLp x := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
            _ = (w i).ofLp a * star ((w j).ofLp c) * (if i = j then 1 else 0) := by rw [hinner]
            _ = _ := by split_ifs with h <;> simp [h]
        dsimp [P]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        simp_rw [hortho]
        simp
      have hP_mul_τ : P * τ = τ := by
        apply Matrix.ext_of_mulVec_single
        intro c
        rw [← Matrix.mulVec_mulVec]
        let v : EuclideanSpace ℂ (Fin r) := τ.toEuclideanLin (WithLp.toLp 2 (Pi.single c 1))
        have hv : v ∈ V := ⟨WithLp.toLp 2 (Pi.single c 1), rfl⟩
        have hrepr : ∑ i : Fin s, ⟪w i, v⟫_ℂ • w i = v := by
          have := b.sum_repr ⟨v, hv⟩
          simpa [w, b, OrthonormalBasis.repr_apply_apply] using congrArg Subtype.val this
        have hPv : P *ᵥ v.ofLp = v.ofLp := by
          ext a
          have ha := congrArg (fun z : EuclideanSpace ℂ (Fin r) ↦ z.ofLp a) hrepr
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul] at ha
          rw [← ha]
          simp only [P, Matrix.mulVec, dotProduct, Matrix.sum_apply, pureState_apply,
            Finset.sum_mul, EuclideanSpace.inner_eq_star_dotProduct]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine Finset.sum_congr rfl fun x _ ↦ by rw [Pi.star_apply]; ring
        exact hPv
      -- `U = 1 - 2 P` is unitary and Hermitian, giving `1 - Re tr(P ρ) ≤ d_tr(ρ, τ)`.
      let U : Matrix (Fin r) (Fin r) ℂ := 1 - (2 : ℂ) • P
      have hU_herm : Uᴴ = U := by
        dsimp [U]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
          hP_herm.eq]
        simp
      have hU_mem : U ∈ Matrix.unitaryGroup (Fin r) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hU_herm]
        dsimp [U]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, hP_sq]
        ext a c
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hre_le := Matrix.re_trace_conjTranspose_mul_le_traceNorm (ρ - τ) U hU_mem
      rw [hU_herm] at hre_le
      have htr_U : (U * (ρ - τ)).trace.re = 2 * (1 - (P * ρ).trace.re) := by
        have h1 : U * (ρ - τ) = (ρ - τ) - (2 : ℂ) • (P * ρ - τ) := by
          dsimp [U]
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, hP_mul_τ]
        rw [h1, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub,
          hρ.2, hτ_dm.2, sub_self, zero_sub, smul_eq_mul, Complex.neg_re, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
        ring
      have hdist_ge : 1 - (P * ρ).trace.re ≤ traceDistance ρ τ := by
        unfold traceDistance
        linarith [htr_U, hre_le]
      -- Ky Fan upper bound on `(P * ρ).trace.re`.
      have hPrho : (P * ρ).trace.re =
          ∑ i : Fin s, RCLike.re ⟪ρ.toEuclideanLin (w i), w i⟫_ℂ := by
        dsimp [P]
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hterm : (pureState (w i) * ρ).trace =
            star ⟪ρ.toEuclideanLin (w i), w i⟫_ℂ := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_sum, star_mul',
            Pi.star_apply, star_star]
          change ∑ a, ∑ b, (w i).ofLp a * star ((w i).ofLp b) * ρ b a =
            ∑ b, star ((w i).ofLp b) * ∑ a, ρ b a * (w i).ofLp a
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hterm, Complex.star_def, Complex.conj_re]
      have hky :=
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr
          hρ.1.isHermitian).sum_re_inner_apply_self_le_sum_eigenvalues
          (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := r)) hw
      rw [Fintype.card_fin] at hky
      have hPrho_le : (P * ρ).trace.re ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k), p j := by
        rw [hPrho]
        refine hky.trans ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ sortedSpectrum_nonneg hρ.1 j
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hs_le_k⟩
      have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k), p j) + tail = 1 := by
        have h1 := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r)))
          (p := fun j : Fin r ↦ (j : ℕ) < k) (f := p)).symm
        have hnot : Finset.univ.filter (fun j : Fin r ↦ ¬ (j : ℕ) < k) =
            Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        dsimp [tail]; rw [← hnot, ← h1, sum_sortedSpectrum hρ]
      linarith
    exact le_antisymm (csInf_le ⟨tail, hlb⟩ hmem) (le_csInf ⟨tail, hmem⟩ hlb)

/-- **Cauchy--Schwarz tail bound (`eq:T-rank-tail`)**:
for any `0 < r`, `k ≤ r`, and probability vector `p : Fin r → ℝ`,
`T_r(p) ≤ √(k / r) + √(∑_{j ≥ k} p_j)`. -/
theorem probSqrtTrace_le_sqrt_div_add_sqrt_tail {r k : ℕ} (hr : 0 < r) (hk : k ≤ r)
    {p : Fin r → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    probSqrtTrace r p ≤
      Real.sqrt ((k : ℝ) / (r : ℝ)) +
        Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)), p j) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
  let S₁ : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ (j : ℕ) < k)
  let S₂ : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ))
  have hS₁_card : S₁.card = k := by
    have : S₁ = Finset.univ.image (Fin.castLE hk) := by
      ext j
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.2
    rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective _),
      Finset.card_univ, Fintype.card_fin]
  have hsplit : ∑ i : Fin r, Real.sqrt (p i) =
      (∑ i ∈ S₁, Real.sqrt (p i)) + ∑ i ∈ S₂, Real.sqrt (p i) := by
    have h := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r)))
      (p := fun j : Fin r ↦ (j : ℕ) < k) (f := fun i ↦ Real.sqrt (p i))).symm
    have hnot : Finset.univ.filter (fun j : Fin r ↦ ¬ (j : ℕ) < k) = S₂ := by
      ext j; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    simpa [S₁, hnot] using h
  have hpart1 : (∑ i ∈ S₁, Real.sqrt (p i)) / Real.sqrt (r : ℝ) ≤ Real.sqrt ((k : ℝ) / r) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₁ (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (p i))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hS₁_card] at hcs
    have hsum1 : ∑ i ∈ S₁, (Real.sqrt (p i)) ^ 2 ≤ 1 := by
      rw [← hsum]
      refine (Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hp i)).trans_le ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ hp i
    have hsq : ((∑ i ∈ S₁, Real.sqrt (p i)) / Real.sqrt (r : ℝ)) ^ 2 ≤ (k : ℝ) / r := by
      rw [div_pow, Real.sq_sqrt hrpos.le]
      exact div_le_div_of_nonneg_right (hcs.trans (by nlinarith)) hrpos.le
    calc
      (∑ i ∈ S₁, Real.sqrt (p i)) / Real.sqrt (r : ℝ)
        = Real.sqrt (((∑ i ∈ S₁, Real.sqrt (p i)) / Real.sqrt (r : ℝ)) ^ 2) :=
          (Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
            hsr_pos.le)).symm
      _ ≤ Real.sqrt ((k : ℝ) / r) := Real.sqrt_le_sqrt hsq
  have hpart2 : (∑ i ∈ S₂, Real.sqrt (p i)) / Real.sqrt (r : ℝ) ≤
      Real.sqrt (∑ i ∈ S₂, p i) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₂ (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (p i))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard_le : (S₂.card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S₂).trans_eq (Fintype.card_fin r)
    have hsum2 : ∑ i ∈ S₂, (Real.sqrt (p i)) ^ 2 = ∑ i ∈ S₂, p i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hp i)
    rw [hsum2] at hcs
    have hsq : ((∑ i ∈ S₂, Real.sqrt (p i)) / Real.sqrt (r : ℝ)) ^ 2 ≤ ∑ i ∈ S₂, p i := by
      rw [div_pow, Real.sq_sqrt hrpos.le, div_le_iff₀ hrpos]
      have hnn : 0 ≤ ∑ i ∈ S₂, p i := Finset.sum_nonneg fun i _ ↦ hp i
      calc
        (∑ i ∈ S₂, Real.sqrt (p i)) ^ 2 ≤ (S₂.card : ℝ) * ∑ i ∈ S₂, p i := hcs
        _ ≤ (r : ℝ) * ∑ i ∈ S₂, p i := mul_le_mul_of_nonneg_right hcard_le hnn
        _ = (∑ i ∈ S₂, p i) * (r : ℝ) := by ring
    calc
      (∑ i ∈ S₂, Real.sqrt (p i)) / Real.sqrt (r : ℝ)
        = Real.sqrt (((∑ i ∈ S₂, Real.sqrt (p i)) / Real.sqrt (r : ℝ)) ^ 2) :=
          (Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
            hsr_pos.le)).symm
      _ ≤ Real.sqrt (∑ i ∈ S₂, p i) := Real.sqrt_le_sqrt hsq
  unfold probSqrtTrace
  rw [hsplit, add_div]
  linarith

/-- **Corollary 5.1 (`cor:rank-testing`, two-sided rank testing)**:
there exist universal constants `0 < α, δ < 1`, `c, C > 0`, and `r₀ ≥ 16` (with `1 ≤ α r₀`, so
both promises are non-vacuous) such that for every `r ≥ r₀`, distinguishing states with
`rank ρ ≤ α r` from states with `dist_{⌈α r⌉}(ρ) ≥ δ` with probability at least `2 / 3` requires
at least `c r² / (log r)^C` copies. -/
theorem rank_testing_lower_bound :
    ∃ (α δ c C : ℝ) (r₀ : ℕ),
      0 < α ∧ α < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < c ∧ 0 < C ∧ 16 ≤ r₀ ∧ 1 ≤ α * (r₀ : ℝ) ∧
      ∀ (r : ℕ), r₀ ≤ r → ∀ (n : ℕ),
        (∃ M : POVM Bool (Fin n → Fin r),
          (∀ ρ : Matrix (Fin r) (Fin r) ℂ, IsDensityMatrix ρ →
            (ρ.rank : ℝ) ≤ α * (r : ℝ) →
            (2 / 3 : ℝ) ≤ M.densityProb (tensorPowMatrix ρ n) false) ∧
          (∀ ρ : Matrix (Fin r) (Fin r) ℂ, IsDensityMatrix ρ →
            δ ≤ rankDistance (Nat.ceil (α * (r : ℝ))) ρ →
            (2 / 3 : ℝ) ≤ M.densityProb (tensorPowMatrix ρ n) true)) →
        c * (r : ℝ) ^ 2 / (Real.log r) ^ C ≤ (n : ℝ) := by
  obtain ⟨γ, α, C₂, r₁, hγ_pos, hγ_le1, hα_pos, hsqrt_α, hC₂_ge, hr₁_ge, hpkg⟩ :=
    base_separated_priors_package
  have hα_lt1 : α < 1 := by
    have h1 : Real.sqrt α ≤ 1 / 4 := by linarith
    have h2 : α = (Real.sqrt α) ^ 2 := (Real.sq_sqrt hα_pos.le).symm
    nlinarith [Real.sqrt_nonneg α]
  let δ : ℝ := (2 * γ / 3) ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by dsimp [δ]; nlinarith
  -- Choose `r₀` large enough so `1 ≤ α r` and `α + 1 / r ≤ (γ / 3)²` (hence `√(⌈α r⌉ / r) ≤ γ /
  -- 3`).
  have hgap_sq : 0 < (γ / 3) ^ 2 - α := by
    have hsq : α ≤ (γ / 4) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg α) hsqrt_α 2
      rwa [Real.sq_sqrt hα_pos.le] at this
    nlinarith
  let r₀ : ℕ := max r₁ (max (Nat.ceil (1 / α)) (Nat.ceil (1 / ((γ / 3) ^ 2 - α)) + 1))
  have hr₀_16 : 16 ≤ r₀ := le_trans hr₁_ge (le_max_left _ _)
  have h1_le_αr₀ : 1 ≤ α * (r₀ : ℝ) := by
    have h1 : 1 / α ≤ (r₀ : ℝ) := by
      have : (Nat.ceil (1 / α) : ℝ) ≤ (r₀ : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans this
    exact (div_le_iff₀ hα_pos).mp h1 |>.trans_eq (mul_comm _ _)
  refine ⟨α, δ, 1, C₂, r₀, hα_pos, hα_lt1, hδ_pos, hδ_lt1, one_pos, by linarith,
    hr₀_16, h1_le_αr₀, fun r hr n htest ↦ ?_⟩
  have hr₁ : r₁ ≤ r := le_trans (le_max_left _ _) hr
  have hr_pos : 0 < r := by omega
  obtain ⟨m, μ₀, μ₁, hm1, hm_ge, hprob₀, hprob₁, hnz₀, hnz₁, _, _, hlow₀, hhigh₁, hdt_base⟩ :=
    hpkg r hr₁
  have : IsProbabilityMeasure μ₀ := hprob₀
  have : IsProbabilityMeasure μ₁ := hprob₁
  by_contra hlt
  push Not at hlt
  have hn_le_m : n ≤ m := by
    have h1 : (n : ℝ) < (m : ℝ) := by
      rw [one_mul] at hlt
      linarith
    exact_mod_cast h1.le
  rcases htest with ⟨M, hM₀, hM₁⟩
  -- Lift the binary POVM `M` on `Fin r` to purified copies on `Fin r × Fin r`.
  let E : QuantumEstimator (Fin r) n Bool := QuantumEstimator.ofPOVM M id
  let Epur : QuantumEstimator (Fin r × Fin r) n Bool := E.liftPurified (Fin r)
  let Mpur : POVM Bool (Fin n → Fin r × Fin r) :=
    Epur.toBinaryPOVM (S := {false}) (measurableSet_singleton false)
  have hMpur_false (v : EuclideanSpace ℂ (Fin r × Fin r)) :
      Mpur.densityProb (tensorPowMatrix (pureState v) n) false =
        M.densityProb (tensorPowMatrix (partialTraceRight (pureState v)) n) false := by
    rw [QuantumEstimator.toBinaryPOVM_densityProb_false, E.prob_liftPurified,
      QuantumEstimator.prob_ofPOVM]
    simp
  have hMpur_true (v : EuclideanSpace ℂ (Fin r × Fin r)) :
      Mpur.densityProb (tensorPowMatrix (pureState v) n) true =
        M.densityProb (tensorPowMatrix (partialTraceRight (pureState v)) n) true := by
    rw [QuantumEstimator.toBinaryPOVM_densityProb_true, E.prob_liftPurified,
      QuantumEstimator.prob_ofPOVM]
    simp
  have hdt_n : traceDistance (avgPureState μ₀ n) (avgPureState μ₁ n) < 1 / 3 := by
    have h1 := traceDistance_avgPureState_le_of_le hn_le_m hnz₀ hnz₁
    have h2 : 3 / (r : ℝ) ≤ 3 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by exact_mod_cast le_trans hr₁_ge hr₁)
    linarith
  have hstat₀ : ∀ᵐ G ∂μ₀, IsDensityMatrix (pureState (normalizedVec G)) :=
    hnz₀.mono fun G hG ↦ isDensityMatrix_pureState (norm_normalizedVec hG)
  have hstat₁ : ∀ᵐ G ∂μ₁, IsDensityMatrix (pureState (normalizedVec G)) :=
    hnz₁.mono fun G hG ↦ isDensityMatrix_pureState (norm_normalizedVec hG)
  have hint₀ := integrable_tensorPowMatrix_of_ae_dm (n := n)
    measurable_pureState_normalizedVec hstat₀
  have hint₁ := integrable_tensorPowMatrix_of_ae_dm (n := n)
    measurable_pureState_normalizedVec hstat₁
  have hacc₀ : ∀ᵐ G ∂μ₀, (2 / 3 : ℝ) ≤
      Mpur.densityProb (tensorPowMatrix (pureState (normalizedVec G)) n) false := by
    filter_upwards [hnz₀, hlow₀] with G hG hlow
    rw [hMpur_false]
    let ρ := partialTraceRight (pureState (normalizedVec G))
    have hρ : IsDensityMatrix ρ :=
      (isDensityMatrix_pureState (norm_normalizedVec hG)).partialTraceRight
    have hrank_le : (ρ.rank : ℝ) ≤ α * (r : ℝ) := by
      have hr1 : ρ.rank ≤ G.rank := by
        dsimp [ρ]
        rw [partialTraceRight_pureState_normalizedVec]
        have hsc_ne : (((‖matrixVec G‖ ^ 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2
            (norm_ne_zero_iff.mpr (mt (matrixVec_eq_zero_iff G).mp hG))))
        rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hsc_ne)]
        exact Matrix.rank_mul_le_left G Gᴴ
      exact (Nat.cast_le.mpr hr1).trans hlow.1
    exact hM₀ ρ hρ hrank_le
  have hacc₁ : ∀ᵐ G ∂μ₁, (2 / 3 : ℝ) ≤
      Mpur.densityProb (tensorPowMatrix (pureState (normalizedVec G)) n) true := by
    let k : ℕ := Nat.ceil (α * (r : ℝ))
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ α * (r : ℝ) := by
        calc
          (1 : ℝ) ≤ α * (r₀ : ℝ) := h1_le_αr₀
          _ ≤ α * (r : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hα_pos.le
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have : α * (r : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0
        linarith)
    have hkr_le_sq : (k : ℝ) / (r : ℝ) ≤ (γ / 3) ^ 2 := by
      have hk_lt : (k : ℝ) < α * (r : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1r : 1 / (r : ℝ) ≤ (γ / 3) ^ 2 - α := by
        have hr_ge : 1 / ((γ / 3) ^ 2 - α) ≤ (r : ℝ) := by
          have : (Nat.ceil (1 / ((γ / 3) ^ 2 - α)) : ℝ) ≤ (r : ℝ) := by
            have hle : Nat.ceil (1 / ((γ / 3) ^ 2 - α)) ≤ r₀ :=
              le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
            exact_mod_cast le_trans hle hr
          exact (Nat.le_ceil _).trans this
        rw [div_le_iff₀ (Nat.cast_pos.mpr hr_pos)]
        have := (div_le_iff₀ hgap_sq).mp hr_ge
        linarith
      rw [div_le_iff₀ (Nat.cast_pos.mpr hr_pos)]
      have h1r' := (div_le_iff₀ (Nat.cast_pos.mpr hr_pos)).mp h1r
      nlinarith
    have hk_le_r : k ≤ r := by
      have hlt1 : (γ / 3) ^ 2 ≤ 1 := by nlinarith
      have : (k : ℝ) ≤ (r : ℝ) := by
        have := (div_le_iff₀ (Nat.cast_pos.mpr hr_pos)).mp (hkr_le_sq.trans hlt1)
        linarith
      exact_mod_cast this
    filter_upwards [hnz₁, hhigh₁] with G hG hhigh
    rw [hMpur_true]
    let ρ := partialTraceRight (pureState (normalizedVec G))
    have hρ : IsDensityMatrix ρ :=
      (isDensityMatrix_pureState (norm_normalizedVec hG)).partialTraceRight
    have hT_ge : γ ≤ probSqrtTrace r (sortedSpectrum hρ.1.isHermitian) := by
      rw [← sqrtTraceFunc_eq_probSqrtTrace hρ.1, sqrtTraceFunc_eq_normalizedNuclear G]
      exact hhigh
    have htail_bd := probSqrtTrace_le_sqrt_div_add_sqrt_tail hr_pos hk_le_r
      (sortedSpectrum_nonneg hρ.1) (sum_sortedSpectrum hρ)
    have hsqrt_kr : Real.sqrt ((k : ℝ) / (r : ℝ)) ≤ γ / 3 := by
      calc
        Real.sqrt ((k : ℝ) / (r : ℝ)) ≤ Real.sqrt ((γ / 3) ^ 2) := Real.sqrt_le_sqrt hkr_le_sq
        _ = γ / 3 := Real.sqrt_sq (by positivity)
    have hsqrt_tail : 2 * γ / 3 ≤
        Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)),
          sortedSpectrum hρ.1.isHermitian j) := by linarith
    have hdist_ge : δ ≤ rankDistance k ρ := by
      rw [rankDistance_eq_tail_sum hk1 hρ]
      have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * γ / 3) hsqrt_tail 2
      have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)),
          sortedSpectrum hρ.1.isHermitian j :=
        Finset.sum_nonneg fun j _ ↦ sortedSpectrum_nonneg hρ.1 j
      rwa [Real.sq_sqrt hnn] at hsq
    exact hM₁ ρ hρ hdist_ge
  rw [avgPureState_eq, avgPureState_eq] at hdt_n
  exact two_prior_binary_lower_bound hstat₀ hstat₁ hint₀ hint₁ hdt_n Mpur hacc₀ hacc₁

end RankTesting

end Papers.arxiv_2608_01770
