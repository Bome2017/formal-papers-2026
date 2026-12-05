module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natesh S. Pillai, "Microergodicity implies
   orthogonality of Matérn fields on bounded domains in $\mathbb{R}^4$", arXiv:2603.23959,
   https://arxiv.org/abs/2603.23959v1. Original paper copyright (c) 2026 Natesh S. Pillai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23959.OffDiagonalDecay
public import Papers.arxiv_2603_23959.FourierGaussianLaw
public import PaperLib.Probability.Distributions.ComplexWick
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Separating Score Statistic, Variance Control, and Mutual Singularity

Formalization of Sections 8, 9, and 2 of Natesh S. Pillai, *"Microergodicity implies orthogonality
of Matérn fields on bounded domains in $\mathbb{R}^4$"* (`arXiv:2603.23959`), establishing exact
means and $O(L_N^{-1})$ variance bounds for the localized shell score statistic $T_N$,
Borel-Cantelli almost-sure separation along sparse exponential shells, mutual singularity of the
induced path laws on $C(\overline{D}, \mathbb{R})$, and mutual singularity of countable dense
observations (including the dyadic-type grid $D_\infty$).

## Main declarations

* `Papers.arxiv_2603_23959.scoreStatistic`, `Papers.arxiv_2603_23959.scoreStatistic_def`,
  `Papers.arxiv_2603_23959.continuous_scoreStatistic`,
  `Papers.arxiv_2603_23959.measurable_scoreStatistic`,
  `Papers.arxiv_2603_23959.memLp_two_scoreStatistic`: normalized localized shell score statistic
  `T_N(f) = L_N⁻¹ ∑_{k ∈ Λ_N} δ_k (‖X_k(f)‖² / v₁(k) - 1)`, continuity, measurability, and `L²`
  integrability under `maternPathLaw`.
* `Papers.arxiv_2603_23959.scoreStatistic_means`,
  `Papers.arxiv_2603_23959.exists_scoreStatistic_means`: exact separation of expectations
  `𝔼₁[T_N] = 0` and `𝔼₂[T_N] = 1` whenever `0 < L_N` and for all `N ≥ K₀` under microergodic
  matching.
* `Papers.arxiv_2603_23959.complex_wick_covariance_normSq`,
  `Papers.arxiv_2603_23959.covariance_normSq_localizedFourierCoeff`: complex Wick squared-norm
  covariance identity `Cov(‖Z‖², ‖W‖²) = ‖𝔼[Z conj W]‖² + ‖𝔼[Z W]‖²` and specialization to
  localized Fourier coefficients `Cov_j(‖X_k‖², ‖X_ℓ‖²) = ‖Σ_j(k, ℓ)‖² + ‖Π_j(k, ℓ)‖²`.
* `Papers.arxiv_2603_23959.exists_variance_scoreStatistic_le`: threshold `K₀ ≥ 2` with uniform
  variance estimate `Var_j(T_N) ≤ C / L_N` via Young's convolution bound on `I_{N,1}` and
  positive-orthant factorization on `I_{N,2}`, plus Borel-Cantelli almost-sure convergence
  `T_{N_s} - 𝔼_j[T_{N_s}] → 0` whenever `∑_s L_{N_s}⁻¹ < ∞`.
* `Papers.arxiv_2603_23959.mutuallySingular_maternPathLaw`,
  `Papers.arxiv_2603_23959.mutuallySingular_maternObsLaw`,
  `Papers.arxiv_2603_23959.mutuallySingular_maternObsLaw_dyadicGrid`,
  `Papers.arxiv_2603_23959.exists_mutuallySingular_canonicalMatern_unitBall`: mutual singularity
  of Matérn path laws on `C(closure D, ℝ)`, mutual singularity on arbitrary countable dense subsets
  `S ⊆ D` and on `dyadicGridInDomain D`, and a concrete joint non-vacuity witness on the unit ball
  in `ℝ⁴`.

## Source correspondence

* `Maternd4.tex`: Sections 2, 8, and 9.

## Formalization Notes

None.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2603_23959

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Separating score statistic and exact expectations -/

section ScoreStatisticAndMeans

/-- Normalized shell score statistic
`T_N(f) = L_N⁻¹ ∑_{k ∈ Λ_N} δ_k (‖X_k(f)‖² / v₁(k) - 1)` on `C(closure D, ℝ)`. -/
def scoreStatistic (D : Set E4) (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ)
    (f : C(closure D, ℝ)) : ℝ :=
  (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ *
    ∑ k ∈ shellIndexSet K₀ N,
      deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k *
        (‖localizedFourierCoeff D χ k f‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k - 1)

/-- Definitional formula for `scoreStatistic`. -/
theorem scoreStatistic_def (D : Set E4) (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ)
    (f : C(closure D, ℝ)) :
    scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N f =
      (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ *
        ∑ k ∈ shellIndexSet K₀ N,
          deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k *
            (‖localizedFourierCoeff D χ k f‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k - 1) := by rfl

private lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ x, ∑ i ∈ s, g i x ∂μ) = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (g i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, g i x) μ := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
      simp only [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (hint s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Continuity of `scoreStatistic` on `C(closure D, ℝ)` for bounded `D` and valid cutoff `χ`. -/
theorem continuous_scoreStatistic {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ) :
    Continuous (scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N) := by
  have : CompactSpace (closure D) := compactSpace_closure_of_isBounded hD
  have hfun : scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N = fun f ↦
      (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹ * ∑ k ∈ shellIndexSet K₀ N,
        deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k *
          ((maternDiagVar χ σ₁ α₁ ν k)⁻¹ * ‖localizedFourierCLM D hχ k f‖ ^ 2 - 1) :=
    funext fun f ↦ by simp [scoreStatistic_def, div_eq_inv_mul]
  rw [hfun]
  refine continuous_const.mul (continuous_finset_sum_aux _ fun k _ ↦ continuous_const.mul ?_)
  exact (continuous_const.mul ((localizedFourierCLM D hχ k).continuous.norm.pow 2)).sub
    continuous_const

/-- Borel measurability of `scoreStatistic` on `C(closure D, ℝ)`. -/
theorem measurable_scoreStatistic {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ) :
    Measurable (scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N) :=
  (continuous_scoreStatistic hD hχ σ₁ α₁ σ₂ α₂ ν K₀ N).measurable

private lemma memLp_two_scoreTerm {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (σ₁ α₁ σ₂ α₂ : ℝ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (k : Fin 4 → ℕ) :
    MemLp (fun f : C(closure D, ℝ) ↦ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k *
      (‖localizedFourierCoeff D χ k f‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k - 1)) 2
      (maternPathLaw D hD σ α ν hσ hα hν) := by
  simp_rw [div_eq_inv_mul]
  exact (((hasGaussianLaw_localizedFourierCoeff hD hχ hσ hα hν k).memLp_two_normSq_complex
    |>.const_mul _).sub (memLp_const 1)).const_mul _

/-- Square-integrability (`MemLp · 2`) of `scoreStatistic` under any Matérn path law on
`C(closure D, ℝ)`. -/
theorem memLp_two_scoreStatistic {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (σ₁ α₁ σ₂ α₂ : ℝ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (K₀ N : ℕ) :
    MemLp (scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N) 2 (maternPathLaw D hD σ α ν hσ hα hν) := by
  have hsum := memLp_finsetSum' (shellIndexSet K₀ N) fun k _ ↦
    memLp_two_scoreTerm hD hχ σ₁ α₁ σ₂ α₂ hσ hα hν k
  exact (hsum.const_mul (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N)⁻¹).ae_eq
    (.of_forall fun f ↦ by simp [scoreStatistic_def, Finset.sum_apply])

private lemma integral_scoreTerm_eq {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (σ₁ α₁ σ₂ α₂ : ℝ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (k : Fin 4 → ℕ) :
    ∫ f : C(closure D, ℝ), deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k *
      (‖localizedFourierCoeff D χ k f‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k - 1)
      ∂(maternPathLaw D hD σ α ν hσ hα hν) =
      deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k *
        (maternDiagVar χ σ α ν k / maternDiagVar χ σ₁ α₁ ν k - 1) := by
  have hint := (hasGaussianLaw_localizedFourierCoeff hD hχ hσ hα hν k).integrable_normSq_complex
  simp_rw [div_eq_inv_mul]
  rw [integral_const_mul, integral_sub (hint.const_mul _) (integrable_const 1), integral_const_mul,
    (cov_formulas_maternPathLaw hD hχ hσ hα hν).2.2.2 k, integral_const, probReal_univ, one_smul]

/-- **Mean Separation of the Score Statistic**: whenever `0 < infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N`,
the statistic `scoreStatistic` has expectation `0` under the first Matérn path law and expectation
`1` under the second Matérn path law. -/
theorem scoreStatistic_means {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν) {K₀ N : ℕ}
    (hL : 0 < infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) :
    ∫ f, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N f
        ∂(maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν) = 0 ∧
      ∫ f, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N f
        ∂(maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν) = 1 := by
  refine ⟨?_, ?_⟩
  · simp_rw [scoreStatistic_def]
    rw [integral_const_mul, integral_finset_sum_aux _ fun k _ ↦
      (memLp_two_scoreTerm hD hχ σ₁ α₁ σ₂ α₂ hσ₁ hα₁ hν k).integrable one_le_two,
      Finset.sum_eq_zero fun k _ ↦ by
        rw [integral_scoreTerm_eq hD hχ σ₁ α₁ σ₂ α₂ hσ₁ hα₁ hν k,
          div_self (maternDiagVar_pos hχ hσ₁ hα₁ hν k).ne', sub_self, mul_zero], mul_zero]
  · simp_rw [scoreStatistic_def]
    rw [integral_const_mul, integral_finset_sum_aux _ fun k _ ↦
      (memLp_two_scoreTerm hD hχ σ₁ α₁ σ₂ α₂ hσ₂ hα₂ hν k).integrable one_le_two,
      Finset.sum_congr rfl (g := fun k ↦ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2) fun k _ ↦ by
        rw [integral_scoreTerm_eq hD hχ σ₁ α₁ σ₂ α₂ hσ₂ hα₂ hν k, ← deltaCoeff_def, ← sq],
      ← infoScale_def, inv_mul_cancel₀ hL.ne']

/-- **Mean Separation of the Score Statistic above Frequency Threshold `K₀`**: under microergodic
matching with `α₁ ≠ α₂`, there exists `K₀ ≥ 2` such that for every `N ≥ K₀`, `𝔼₁[T_N] = 0` and
`𝔼₂[T_N] = 1`. -/
theorem exists_scoreStatistic_means {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ N : ℕ, K₀ ≤ N →
      ∫ f, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N f
          ∂(maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν) = 0 ∧
        ∫ f, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N f
          ∂(maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν) = 1 := by
  obtain ⟨K₀, hK₀, _, _, _, _, _, _, hL_pos, _, _⟩ :=
    exists_log_growth_infoScale hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne
  exact ⟨K₀, hK₀, fun N hKN ↦ scoreStatistic_means hD hχ hσ₁ hα₁ hσ₂ hα₂ hν (hL_pos N hKN)⟩

end ScoreStatisticAndMeans

/-! ### Complex Wick covariance formula for localized Fourier coefficients -/

section ComplexWickCovariance

/-- **Complex Wick Squared-Norm Covariance Identity**: for centered jointly complex Gaussian random
variables `(Z, W)` on `(Ω, P)`,
`cov[fun ω ↦ ‖Z ω‖ ^ 2, fun ω ↦ ‖W ω‖ ^ 2; P] =`
`‖∫ ω, Z ω * star (W ω) ∂P‖ ^ 2 + ‖∫ ω, Z ω * W ω ∂P‖ ^ 2`. -/
theorem complex_wick_covariance_normSq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z W : Ω → ℂ}
    (hZW : HasGaussianLaw (fun ω ↦ (Z ω, W ω)) P)
    (hZ : ∫ ω, Z ω ∂P = 0) (hW : ∫ ω, W ω ∂P = 0) :
    cov[fun ω ↦ ‖Z ω‖ ^ 2, fun ω ↦ ‖W ω‖ ^ 2; P] =
      ‖∫ ω, Z ω * star (W ω) ∂P‖ ^ 2 + ‖∫ ω, Z ω * W ω ∂P‖ ^ 2 :=
  hZW.covariance_normSq_complex hZ hW

/-- Squared-norm covariance of localized Fourier coefficients under `maternPathLaw`:
`cov[‖X_k‖², ‖X_ℓ‖²] = ‖Σ(k, ℓ)‖² + ‖Π(k, ℓ)‖²`. -/
theorem covariance_normSq_localizedFourierCoeff
    {D : Set E4} (hD : Bornology.IsBounded D) {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (k ℓ : Fin 4 → ℕ) :
    cov[fun f : C(closure D, ℝ) ↦ ‖localizedFourierCoeff D χ k f‖ ^ 2,
        fun f : C(closure D, ℝ) ↦ ‖localizedFourierCoeff D χ ℓ f‖ ^ 2;
        maternPathLaw D hD σ α ν hσ hα hν] =
      ‖maternSigma χ σ α ν k ℓ‖ ^ 2 + ‖maternPi χ σ α ν k ℓ‖ ^ 2 := by
  have hcf := cov_formulas_maternPathLaw hD hχ hσ hα hν
  rw [complex_wick_covariance_normSq
      (hasGaussianLaw_localizedFourierCoeff_pair hD hχ hσ hα hν k ℓ) (hcf.1 k) (hcf.1 ℓ),
    hcf.2.1 k ℓ, hcf.2.2.1 k ℓ]

end ComplexWickCovariance

/-! ### Variance bound and Borel-Cantelli almost-sure convergence -/

section VarianceAndBorelCantelli

private lemma kVec_sub_eq_zVec (ℓ k : Fin 4 → ℕ) :
    kVec ℓ - kVec k = zVec (fun i ↦ (ℓ i : ℤ) - (k i : ℤ)) :=
  PiLp.ext fun i ↦ by simp [kVec_apply, zVec_apply]

private lemma kVec_eq_zVec_natCast (k : Fin 4 → ℕ) :
    kVec k = zVec (fun i ↦ (k i : ℤ)) :=
  PiLp.ext fun i ↦ by simp [kVec_apply, zVec_apply]

private lemma norm_kVec_le_norm_add_left (k ℓ : Fin 4 → ℕ) :
    ‖kVec k‖ ≤ ‖kVec k + kVec ℓ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [PiLp.add_apply, kVec_apply, kVec_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hk : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
  have hℓ : (0 : ℝ) ≤ (ℓ i : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma sum_convA_sq_sub_le_tsum {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    (p : ℝ) (Λ : Finset (Fin 4 → ℕ)) :
    (∀ k : Fin 4 → ℕ,
      ∑ ℓ ∈ Λ, convA χ p (kVec ℓ - kVec k) ^ 2 ≤
        ∑' q : Fin 4 → ℤ, convA χ p (zVec q) ^ 2) ∧
    (∀ ℓ : Fin 4 → ℕ,
      ∑ k ∈ Λ, convA χ p (kVec ℓ - kVec k) ^ 2 ≤
        ∑' q : Fin 4 → ℤ, convA χ p (zVec q) ^ 2) := by
  have hsum := summable_convA_sq_zVec hχ p
  refine ⟨fun k ↦ ?_, fun ℓ ↦ ?_⟩
  · let g : (Fin 4 → ℕ) → (Fin 4 → ℤ) := fun ℓ i ↦ (ℓ i : ℤ) - (k i : ℤ)
    have hg : Function.Injective g := fun ℓ₁ ℓ₂ h ↦ funext fun i ↦ by
      have hi := congrFun h i; dsimp [g] at hi; omega
    simp_rw [kVec_sub_eq_zVec]
    rw [← Finset.sum_image (f := fun q ↦ convA χ p (zVec q) ^ 2) (fun _ _ _ _ h ↦ hg h)]
    exact hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  · let g : (Fin 4 → ℕ) → (Fin 4 → ℤ) := fun k i ↦ (ℓ i : ℤ) - (k i : ℤ)
    have hg : Function.Injective g := fun k₁ k₂ h ↦ funext fun i ↦ by
      have hi := congrFun h i; dsimp [g] at hi; omega
    simp_rw [kVec_sub_eq_zVec]
    rw [← Finset.sum_image (f := fun q ↦ convA χ p (zVec q) ^ 2) (fun _ _ _ _ h ↦ hg h)]
    exact hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _

private lemma double_sum_convA_le_infoScale {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ) :
    ∑ k ∈ shellIndexSet K₀ N, ∑ ℓ ∈ shellIndexSet K₀ N,
        |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| * |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν ℓ| *
          convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 ≤
      (∑' q : Fin 4 → ℤ, convA χ (ν + 2) (zVec q) ^ 2) *
        infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := by
  set Λ := shellIndexSet K₀ N
  set δ : (Fin 4 → ℕ) → ℝ := deltaCoeff χ σ₁ α₁ σ₂ α₂ ν
  set S_A : ℝ := ∑' q : Fin 4 → ℤ, convA χ (ν + 2) (zVec q) ^ 2
  have hsub := sum_convA_sq_sub_le_tsum hχ (ν + 2) Λ
  have hamgm : ∀ k ℓ : Fin 4 → ℕ, |δ k| * |δ ℓ| * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 ≤
      (1 / 2 : ℝ) * (δ k ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 +
        δ ℓ ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2) := fun k ℓ ↦ by
    have hδ : |δ k| * |δ ℓ| ≤ (1 / 2 : ℝ) * (δ k ^ 2 + δ ℓ ^ 2) := by
      nlinarith [sq_abs (δ k), sq_abs (δ ℓ), sq_nonneg (|δ k| - |δ ℓ|)]
    exact (mul_le_mul_of_nonneg_right hδ (sq_nonneg _)).trans_eq (by ring)
  have h1 : ∑ k ∈ Λ, ∑ ℓ ∈ Λ, δ k ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 ≤
      S_A * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := by
    calc ∑ k ∈ Λ, ∑ ℓ ∈ Λ, δ k ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2
        = ∑ k ∈ Λ, δ k ^ 2 * ∑ ℓ ∈ Λ, convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k ∈ Λ, δ k ^ 2 * S_A :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hsub.1 k) (sq_nonneg _)
      _ = S_A * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := by rw [← Finset.sum_mul, mul_comm, infoScale_def]
  have h2 : ∑ k ∈ Λ, ∑ ℓ ∈ Λ, δ ℓ ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 ≤
      S_A * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := by
    rw [Finset.sum_comm]
    calc ∑ ℓ ∈ Λ, ∑ k ∈ Λ, δ ℓ ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2
        = ∑ ℓ ∈ Λ, δ ℓ ^ 2 * ∑ k ∈ Λ, convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 :=
          Finset.sum_congr rfl fun ℓ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ ℓ ∈ Λ, δ ℓ ^ 2 * S_A :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hsub.2 ℓ) (sq_nonneg _)
      _ = S_A * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := by rw [← Finset.sum_mul, mul_comm, infoScale_def]
  calc ∑ k ∈ Λ, ∑ ℓ ∈ Λ, |δ k| * |δ ℓ| * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2
      ≤ ∑ k ∈ Λ, ∑ ℓ ∈ Λ, (1 / 2 : ℝ) * (δ k ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 +
          δ ℓ ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ℓ _ ↦ hamgm k ℓ
    _ = (1 / 2 : ℝ) * ((∑ k ∈ Λ, ∑ ℓ ∈ Λ, δ k ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2) +
          ∑ k ∈ Λ, ∑ ℓ ∈ Λ, δ ℓ ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ S_A * infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := by linarith

private lemma exists_double_sum_convB_bound {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} {K₀ : ℕ} (hK₀ : 2 ≤ K₀) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (h_upper : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ)) :
    ∃ C_B ≥ 0, ∀ N : ℕ, ∑ k ∈ shellIndexSet K₀ N, ∑ ℓ ∈ shellIndexSet K₀ N,
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| * |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν ℓ| *
        convB χ (ν + 2) (kVec k + kVec ℓ) ^ 2 ≤ C_B := by
  obtain ⟨C₅, hC₅, hB₅⟩ := convA_add_convB_rapid_decay hχ (ν + 2) 5
  have hsumZ := summable_one_add_norm_zVec_rpow_neg (by norm_num : (2 : ℝ) < 5 / 2)
  let S_Z : ℝ := ∑' q : Fin 4 → ℤ, (1 + ‖zVec q‖) ^ (-2 * (5 / 2 : ℝ))
  have hS_Z_nn : 0 ≤ S_Z := tsum_nonneg fun q ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨C₅ ^ 2 * (c₂ * S_Z) ^ 2, by positivity, fun N ↦ ?_⟩
  set Λ := shellIndexSet K₀ N; set δ : (Fin 4 → ℕ) → ℝ := deltaCoeff χ σ₁ α₁ σ₂ α₂ ν
  have hB_pt : ∀ k ℓ : Fin 4 → ℕ, convB χ (ν + 2) (kVec k + kVec ℓ) ^ 2 ≤
      C₅ ^ 2 * ((1 + ‖kVec k‖) ^ (-5 : ℝ) * (1 + ‖kVec ℓ‖) ^ (-5 : ℝ)) := fun k ℓ ↦ by
    have hBr : convB χ (ν + 2) (kVec k + kVec ℓ) ≤ C₅ * (1 + ‖kVec k + kVec ℓ‖) ^ (-5 : ℝ) := by
      linarith [hB₅ (kVec k + kVec ℓ), convA_nonneg χ (ν + 2) (kVec k + kVec ℓ)]
    have hk_le : (1 + ‖kVec k + kVec ℓ‖) ^ (-5 : ℝ) ≤ (1 + ‖kVec k‖) ^ (-5 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith [norm_kVec_le_norm_add_left k ℓ]) (by norm_num)
    have hℓ_le : (1 + ‖kVec k + kVec ℓ‖) ^ (-5 : ℝ) ≤ (1 + ‖kVec ℓ‖) ^ (-5 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by rw [add_comm (kVec k) (kVec ℓ)]; linarith [norm_kVec_le_norm_add_left ℓ k])
        (by norm_num)
    refine (pow_le_pow_left₀ (convB_nonneg _ _ _) hBr 2).trans ?_
    rw [show (C₅ * (1 + ‖kVec k + kVec ℓ‖) ^ (-5 : ℝ)) ^ 2 =
      C₅ ^ 2 * ((1 + ‖kVec k + kVec ℓ‖) ^ (-5 : ℝ) * (1 + ‖kVec k + kVec ℓ‖) ^ (-5 : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hk_le hℓ_le
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)) (sq_nonneg C₅)
  have h1d : ∑ k ∈ Λ, |δ k| * (1 + ‖kVec k‖) ^ (-5 : ℝ) ≤ c₂ * S_Z := by
    have hδ_le : ∀ k ∈ Λ, |δ k| ≤ c₂ := fun k hk ↦ by
      have hsup := (mem_shellIndexSet.mp hk).1
      have h1k : (1 : ℝ) ≤ ‖kVec k‖ := (by exact_mod_cast (by omega : 1 ≤ K₀) : (1 : ℝ) ≤ K₀).trans
        ((Nat.cast_le.mpr hsup).trans (sup_le_norm_kVec k))
      have hr : ‖kVec k‖ ^ (-2 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1k (by norm_num : (-2 : ℝ) ≤ 0)
      exact (h_upper k hsup).trans (by nlinarith)
    let g : (Fin 4 → ℕ) → (Fin 4 → ℤ) := fun k i ↦ (k i : ℤ)
    have hg : Function.Injective g := fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)
    have hZ_le : ∑ k ∈ Λ, (1 + ‖kVec k‖) ^ (-5 : ℝ) ≤ S_Z := by
      simp_rw [kVec_eq_zVec_natCast, show (-5 : ℝ) = -2 * (5 / 2 : ℝ) by norm_num]
      rw [← Finset.sum_image (f := fun q ↦ (1 + ‖zVec q‖) ^ (-2 * (5 / 2 : ℝ)))
        (fun _ _ _ _ h ↦ hg h)]
      exact hsumZ.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    calc ∑ k ∈ Λ, |δ k| * (1 + ‖kVec k‖) ^ (-5 : ℝ)
        ≤ ∑ k ∈ Λ, c₂ * (1 + ‖kVec k‖) ^ (-5 : ℝ) := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (hδ_le k hk) (Real.rpow_nonneg (by positivity) _)
      _ = c₂ * ∑ k ∈ Λ, (1 + ‖kVec k‖) ^ (-5 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ c₂ * S_Z := mul_le_mul_of_nonneg_left hZ_le hc₂
  calc ∑ k ∈ Λ, ∑ ℓ ∈ Λ, |δ k| * |δ ℓ| * convB χ (ν + 2) (kVec k + kVec ℓ) ^ 2
      ≤ ∑ k ∈ Λ, ∑ ℓ ∈ Λ, |δ k| * |δ ℓ| *
          (C₅ ^ 2 * ((1 + ‖kVec k‖) ^ (-5 : ℝ) * (1 + ‖kVec ℓ‖) ^ (-5 : ℝ))) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ℓ _ ↦
          mul_le_mul_of_nonneg_left (hB_pt k ℓ) (by positivity)
    _ = C₅ ^ 2 * (∑ k ∈ Λ, |δ k| * (1 + ‖kVec k‖) ^ (-5 : ℝ)) ^ 2 := by
        rw [pow_two (∑ k ∈ Λ, _), Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ ≤ C₅ ^ 2 * (c₂ * S_Z) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ by positivity) h1d 2) (sq_nonneg C₅)

private lemma variance_scoreStatistic_model_le {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ σ α ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) {K₀ : ℕ} (hK₀ : 2 ≤ K₀)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h_lower : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      c₁ * ‖kVec k‖ ^ (-2 : ℝ) ≤ |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k|)
    (h_upper : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ))
    (h_ratio : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      maternDiagVar χ σ α ν k / maternDiagVar χ σ₁ α₁ ν k ≤ 2) :
    ∃ C ≥ 0, ∀ N : ℕ, K₀ ≤ N → Var[scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N;
      maternPathLaw D hD σ α ν hσ hα hν] ≤ C / infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := by
  have hc₂_nn : 0 ≤ c₂ := by
    have hsup0 : Finset.univ.sup (fun _ : Fin 4 ↦ K₀) = K₀ :=
      Finset.sup_const Finset.univ_nonempty K₀
    have hk_pos : 0 < ‖kVec (fun _ : Fin 4 ↦ K₀)‖ :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) (hsup0 ▸ sup_le_norm_kVec _)
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h_upper _ hsup0.ge))
      (Real.rpow_pos_of_pos hk_pos _)
  obtain ⟨_, _, _, _, _, _, hL_pos, _, _⟩ := log_growth_infoScale hK₀ hc₁ h_lower h_upper
  obtain ⟨C_off, hC_off, hoff⟩ := off_diagonal_maternSigma_maternPi_bounds hχ hσ hα hν
  obtain ⟨C_B, hC_B, hB_bound⟩ := exists_double_sum_convB_bound hχ hK₀ hc₂_nn h_upper
  let S_A : ℝ := ∑' q : Fin 4 → ℤ, convA χ (ν + 2) (zVec q) ^ 2
  have hS_A_nn : 0 ≤ S_A := tsum_nonneg fun _ ↦ sq_nonneg _
  let L₀ : ℝ := infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ K₀
  have hL₀_pos : 0 < L₀ := hL_pos K₀ le_rfl
  let C : ℝ := 4 * C_off ^ 2 * (S_A + C_B * L₀⁻¹)
  refine ⟨C, by positivity, fun N hKN ↦ ?_⟩
  let P := maternPathLaw D hD σ α ν hσ hα hν
  let Λ := shellIndexSet K₀ N; let L := infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N
  have hL_ge_L₀ : L₀ ≤ L := by
    dsimp only [L₀, L]; rw [infoScale_def, infoScale_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ sq_nonneg _
    rw [mem_shellIndexSet] at hk ⊢; exact ⟨hk.1, hk.2.trans hKN⟩
  have hLN_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL_ge_L₀
  let Y : (Fin 4 → ℕ) → C(closure D, ℝ) → ℝ := fun k f ↦ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k *
    (‖localizedFourierCoeff D χ k f‖ ^ 2 / maternDiagVar χ σ₁ α₁ ν k - 1)
  have hvar_eq : Var[scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N; P] =
      (L⁻¹) ^ 2 * ∑ k ∈ Λ, ∑ ℓ ∈ Λ, cov[Y k, Y ℓ; P] := by
    rw [funext (scoreStatistic_def D χ σ₁ α₁ σ₂ α₂ ν K₀ N), variance_const_mul,
      variance_fun_sum' (fun k _ ↦ memLp_two_scoreTerm hD hχ σ₁ α₁ σ₂ α₂ hσ hα hν k)]
  have hcov_le : ∀ k ∈ Λ, ∀ ℓ ∈ Λ, cov[Y k, Y ℓ; P] ≤ 4 * C_off ^ 2 *
      (|deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| * |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν ℓ| *
        (convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 + convB χ (ν + 2) (kVec k + kVec ℓ) ^ 2)) :=
    fun k hk ℓ hℓ ↦ by
      have hZk := (hasGaussianLaw_localizedFourierCoeff hD hχ hσ hα hν k).integrable_normSq_complex
      have hZℓ := (hasGaussianLaw_localizedFourierCoeff hD hχ hσ hα hν ℓ).integrable_normSq_complex
      have hcov_Y : cov[Y k, Y ℓ; P] =
          (deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k * deltaCoeff χ σ₁ α₁ σ₂ α₂ ν ℓ) /
            (maternDiagVar χ σ₁ α₁ ν k * maternDiagVar χ σ₁ α₁ ν ℓ) *
            (‖maternSigma χ σ α ν k ℓ‖ ^ 2 + ‖maternPi χ σ α ν k ℓ‖ ^ 2) := by
        dsimp only [Y]; simp_rw [div_eq_inv_mul]
        rw [covariance_const_mul_left, covariance_const_mul_right,
          covariance_sub_const_left (hZk.const_mul _) 1,
          covariance_sub_const_right (hZℓ.const_mul _) 1,
          covariance_const_mul_left, covariance_const_mul_right,
          covariance_normSq_localizedFourierCoeff hD hχ hσ hα hν k ℓ, mul_inv]; ring
      have hv1k := maternDiagVar_pos hχ hσ₁ hα₁ hν k
      have hv1ℓ := maternDiagVar_pos hχ hσ₁ hα₁ hν ℓ
      have hvk := maternDiagVar_pos hχ hσ hα hν k
      have hvℓ := maternDiagVar_pos hχ hσ hα hν ℓ
      have hvk_le := (div_le_iff₀ hv1k).mp (h_ratio k (mem_shellIndexSet.mp hk).1)
      have hvℓ_le := (div_le_iff₀ hv1ℓ).mp (h_ratio ℓ (mem_shellIndexSet.mp hℓ).1)
      have hprod_v : maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ ≤
          4 * (maternDiagVar χ σ₁ α₁ ν k * maternDiagVar χ σ₁ α₁ ν ℓ) := by nlinarith
      have hSig_sq : ‖maternSigma χ σ α ν k ℓ‖ ^ 2 ≤
          C_off ^ 2 * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 *
            (maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hoff k ℓ).1 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hvk hvℓ).le] at h1
      have hPi_sq : ‖maternPi χ σ α ν k ℓ‖ ^ 2 ≤
          C_off ^ 2 * convB χ (ν + 2) (kVec k + kVec ℓ) ^ 2 *
            (maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hoff k ℓ).2 2
        rwa [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hvk hvℓ).le] at h2
      have hsum_SP : ‖maternSigma χ σ α ν k ℓ‖ ^ 2 + ‖maternPi χ σ α ν k ℓ‖ ^ 2 ≤
          4 * C_off ^ 2 * (convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 +
            convB χ (ν + 2) (kVec k + kVec ℓ) ^ 2) *
            (maternDiagVar χ σ₁ α₁ ν k * maternDiagVar χ σ₁ α₁ ν ℓ) := by
        refine (show ‖maternSigma χ σ α ν k ℓ‖ ^ 2 + ‖maternPi χ σ α ν k ℓ‖ ^ 2 ≤
          C_off ^ 2 * (convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 +
            convB χ (ν + 2) (kVec k + kVec ℓ) ^ 2) *
            (maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) by linarith).trans ?_
        exact (mul_le_mul_of_nonneg_left hprod_v (by positivity)).trans_eq (by ring)
      rw [hcov_Y]
      have habs_δ : deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k * deltaCoeff χ σ₁ α₁ σ₂ α₂ ν ℓ ≤
          |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| * |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν ℓ| := by
        rw [← abs_mul]; exact le_abs_self _
      refine (mul_le_mul (div_le_div_of_nonneg_right habs_δ (mul_pos hv1k hv1ℓ).le) hsum_SP
        (by positivity) (by positivity)).trans_eq ?_
      field_simp [(mul_pos hv1k hv1ℓ).ne']
  have hsum_cov : ∑ k ∈ Λ, ∑ ℓ ∈ Λ, cov[Y k, Y ℓ; P] ≤ C * L := by
    have hCB_le : C_B ≤ (C_B * L₀⁻¹) * L := by
      have h1 : 1 ≤ L₀⁻¹ * L := (le_inv_mul_iff₀ hL₀_pos).mpr (by linarith)
      nlinarith
    have hI1 := double_sum_convA_le_infoScale hχ σ₁ α₁ σ₂ α₂ ν K₀ N
    have hI2 := hB_bound N
    calc ∑ k ∈ Λ, ∑ ℓ ∈ Λ, cov[Y k, Y ℓ; P]
        ≤ ∑ k ∈ Λ, ∑ ℓ ∈ Λ, 4 * C_off ^ 2 *
            (|deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| * |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν ℓ| *
              (convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2 + convB χ (ν + 2) (kVec k + kVec ℓ) ^ 2)) :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun ℓ hℓ ↦ hcov_le k hk ℓ hℓ
      _ = 4 * C_off ^ 2 *
            ((∑ k ∈ Λ, ∑ ℓ ∈ Λ, |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| *
                |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν ℓ| * convA χ (ν + 2) (kVec ℓ - kVec k) ^ 2) +
              ∑ k ∈ Λ, ∑ ℓ ∈ Λ, |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| *
                |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν ℓ| * convB χ (ν + 2) (kVec k + kVec ℓ) ^ 2) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ ≤ 4 * C_off ^ 2 * (S_A * L + (C_B * L₀⁻¹) * L) :=
          mul_le_mul_of_nonneg_left (add_le_add hI1 (hI2.trans hCB_le)) (by positivity)
      _ = C * L := by dsimp [C]; ring
  rw [hvar_eq]
  exact (mul_le_mul_of_nonneg_left hsum_cov (sq_nonneg _)).trans_eq
    (by dsimp only [L] at hLN_pos ⊢; field_simp [hLN_pos.ne'])

private lemma variance_scoreStatistic_le {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν) {K₀ : ℕ} (hK₀ : 2 ≤ K₀)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h_lower : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      c₁ * ‖kVec k‖ ^ (-2 : ℝ) ≤ |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k|)
    (h_upper : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ))
    (h_ratio : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      maternDiagVar χ σ₂ α₂ ν k / maternDiagVar χ σ₁ α₁ ν k ≤ 2) :
    ∃ C ≥ 0, ∀ N : ℕ, K₀ ≤ N →
      Var[scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N;
        maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν] ≤ C / infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ∧
      Var[scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N;
        maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν] ≤ C / infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := by
  obtain ⟨C₁, hC₁, hb₁⟩ := variance_scoreStatistic_model_le hD hχ hσ₁ hα₁ hσ₁ hα₁ hν hK₀ hc₁
    h_lower h_upper fun k _ ↦ by
      rw [div_self (maternDiagVar_pos hχ hσ₁ hα₁ hν k).ne']; norm_num
  obtain ⟨C₂, _, hb₂⟩ := variance_scoreStatistic_model_le hD hχ hσ₁ hα₁ hσ₂ hα₂ hν hK₀ hc₁
    h_lower h_upper h_ratio
  obtain ⟨_, _, _, _, _, _, hL_pos, _, _⟩ := log_growth_infoScale hK₀ hc₁ h_lower h_upper
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun N hKN ↦ ⟨?_, ?_⟩⟩
  · exact (hb₁ N hKN).trans (div_le_div_of_nonneg_right (le_max_left _ _) (hL_pos N hKN).le)
  · exact (hb₂ N hKN).trans (div_le_div_of_nonneg_right (le_max_right _ _) (hL_pos N hKN).le)

private lemma ae_tendsto_sub_integral_of_summable_variance {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ s, MemLp (X s) 2 P) {C : ℝ} (hC : 0 ≤ C) {b : ℕ → ℝ}
    (hb_ev : ∀ᶠ s in atTop, 0 ≤ b s ∧ Var[X s; P] ≤ C * b s) (hsum : Summable b) :
    ∀ᵐ ω ∂P, Tendsto (fun s : ℕ ↦ X s ω - ∫ x, X s x ∂P) atTop (𝓝 0) := by
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hb_ev
  have hae_all : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ s in atTop,
      |X s ω - ∫ x, X s x ∂P| < ((m : ℝ) + 1)⁻¹ := by
    rw [ae_all_iff]; intro m
    let ε : ℝ := ((m : ℝ) + 1)⁻¹
    have hε : 0 < ε := inv_pos.mpr (by positivity)
    let B : ℕ → ℝ := fun s ↦ if s < S₀ then Var[X s; P] / ε ^ 2 else (C / ε ^ 2) * b s
    have hB_nn : ∀ s, 0 ≤ B s := fun s ↦ by
      dsimp [B]; split_ifs with hs
      · exact div_nonneg (variance_nonneg _ _) (sq_nonneg _)
      · exact mul_nonneg (div_nonneg hC (sq_nonneg _)) (hS₀ s (not_lt.mp hs)).1
    have hB_sum : Summable B := by
      rw [← summable_nat_add_iff S₀]
      have heq : (fun k : ℕ ↦ B (k + S₀)) = fun k ↦ (C / ε ^ 2) * b (k + S₀) :=
        funext fun k ↦ by dsimp [B]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [heq]; exact ((summable_nat_add_iff S₀).mpr hsum).mul_left (C / ε ^ 2)
    let E : ℕ → Set Ω := fun s ↦ {ω | ε ≤ |X s ω - ∫ x, X s x ∂P|}
    have hPE : ∀ s, P (E s) ≤ ENNReal.ofReal (B s) := fun s ↦ by
      refine (meas_ge_le_variance_div_sq (hX s) hε).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp [B]; split_ifs with hs
      · exact le_rfl
      · rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (hS₀ s (not_lt.mp hs)).2 (sq_nonneg _)
    have htsum_lt : (∑' s : ℕ, P (E s)) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hPE)
        (lt_of_le_of_lt ?_ (@ENNReal.ofReal_lt_top (∑' s : ℕ, B s))))
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hB_nn s)]
      exact ENNReal.ofReal_le_ofReal (hB_sum.sum_le_tsum F (fun s _ ↦ hB_nn s))
    filter_upwards [MeasureTheory.ae_eventually_notMem htsum_lt] with ω hω
    exact hω.mono fun s hs ↦ not_le.mp hs
  filter_upwards [hae_all] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; rw [one_div] at hm
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hω m)
  exact ⟨S, fun s hs ↦ by rw [Real.dist_eq, sub_zero]; exact (hS s hs).trans hm⟩

private lemma ae_tendsto_scoreStatistic_sub_mean {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν) {K₀ : ℕ} (hK₀ : 2 ≤ K₀)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h_lower : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      c₁ * ‖kVec k‖ ^ (-2 : ℝ) ≤ |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k|)
    (h_upper : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ))
    (h_ratio : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      maternDiagVar χ σ₂ α₂ ν k / maternDiagVar χ σ₁ α₁ ν k ≤ 2)
    {Nseq : ℕ → ℕ} (hN : Tendsto Nseq atTop atTop)
    (hsum : Summable (fun s : ℕ ↦ (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s))⁻¹)) :
    (∀ᵐ f ∂(maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν),
      Tendsto (fun s : ℕ ↦ scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) f -
        ∫ g, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) g
          ∂(maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν)) atTop (𝓝 0)) ∧
    (∀ᵐ f ∂(maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν),
      Tendsto (fun s : ℕ ↦ scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) f -
        ∫ g, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) g
          ∂(maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν)) atTop (𝓝 0)) := by
  obtain ⟨C, hC, hvar⟩ := variance_scoreStatistic_le hD hχ hσ₁ hα₁ hσ₂ hα₂ hν hK₀ hc₁
    h_lower h_upper h_ratio
  obtain ⟨_, _, _, _, _, _, hL_pos, _, _⟩ := log_growth_infoScale hK₀ hc₁ h_lower h_upper
  have hevK : ∀ᶠ s in atTop, K₀ ≤ Nseq s := hN.eventually (eventually_ge_atTop K₀)
  refine ⟨ae_tendsto_sub_integral_of_summable_variance
      (fun s ↦ memLp_two_scoreStatistic hD hχ σ₁ α₁ σ₂ α₂ hσ₁ hα₁ hν K₀ (Nseq s)) hC
      (hevK.mono fun s hs ↦ ⟨inv_nonneg.mpr (hL_pos _ hs).le,
        div_eq_mul_inv C _ ▸ (hvar _ hs).1⟩) hsum,
    ae_tendsto_sub_integral_of_summable_variance
      (fun s ↦ memLp_two_scoreStatistic hD hχ σ₁ α₁ σ₂ α₂ hσ₂ hα₂ hν K₀ (Nseq s)) hC
      (hevK.mono fun s hs ↦ ⟨inv_nonneg.mpr (hL_pos _ hs).le,
        div_eq_mul_inv C _ ▸ (hvar _ hs).2⟩) hsum⟩

/-- **Uniform Variance Bound and Borel-Cantelli Almost-Sure Concentration of `T_N`**: under
microergodic matching `σ₁² α₁^{2ν} = σ₂² α₂^{2ν}` with `α₁ ≠ α₂`, there exist a frequency
threshold `K₀ ≥ 2` and a constant `C ≥ 0` such that:
1. `L_N` grows logarithmically (`L_N ≍ log N → ∞`), and for all `N ≥ K₀`, `𝔼₁[T_N] = 0` and
   `𝔼₂[T_N] = 1`;
2. for all `N ≥ K₀`, `Var_j(T_N) ≤ C / L_N` under both Matérn path laws `j = 1, 2`;
3. along any sequence `Nseq → ∞` with `∑_s (L_{Nseq s})⁻¹ < ∞`, `T_{Nseq s} - 𝔼_j[T_{Nseq s}] → 0`
   `𝐏_j`-almost surely for `j = 1, 2`. -/
theorem exists_variance_scoreStatistic_le {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧
      (∃ cL CL : ℝ, 0 < cL ∧ cL ≤ CL ∧ ∃ N₀ : ℕ, K₀ ≤ N₀ ∧
        (∀ N : ℕ, K₀ ≤ N → 0 < infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) ∧
        (∀ N : ℕ, N₀ ≤ N →
          cL * Real.log N ≤ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ∧
          infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ≤ CL * Real.log N) ∧
        Tendsto (fun N : ℕ ↦ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) atTop atTop) ∧
      (∀ N : ℕ, K₀ ≤ N →
        ∫ f, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N f
            ∂(maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν) = 0 ∧
          ∫ f, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N f
            ∂(maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν) = 1) ∧
      (∃ C ≥ 0, ∀ N : ℕ, K₀ ≤ N →
        Var[scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N;
          maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν] ≤ C / infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ∧
        Var[scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ N;
          maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν] ≤ C / infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) ∧
      (∀ {Nseq : ℕ → ℕ}, Tendsto Nseq atTop atTop →
        Summable (fun s : ℕ ↦ (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s))⁻¹) →
        (∀ᵐ f ∂(maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν),
          Tendsto (fun s : ℕ ↦ scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) f -
            ∫ g, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) g
              ∂(maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν)) atTop (𝓝 0)) ∧
        (∀ᵐ f ∂(maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν),
          Tendsto (fun s : ℕ ↦ scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) f -
            ∫ g, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) g
              ∂(maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν)) atTop (𝓝 0))) := by
  obtain ⟨K₀, hK₀, c₁, c₂, hc₁, _, hbounds⟩ :=
    exists_threshold_deltaCoeff_bounds hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne
  have hlog := log_growth_infoScale hK₀ hc₁
    (fun k hk ↦ (hbounds k hk).1) (fun k hk ↦ (hbounds k hk).2.1)
  have ⟨_, _, _, _, _, _, hL_pos, _, _⟩ := hlog
  refine ⟨K₀, hK₀, hlog,
    fun N hKN ↦ scoreStatistic_means hD hχ hσ₁ hα₁ hσ₂ hα₂ hν (hL_pos N hKN),
    variance_scoreStatistic_le hD hχ hσ₁ hα₁ hσ₂ hα₂ hν hK₀ hc₁
      (fun k hk ↦ (hbounds k hk).1) (fun k hk ↦ (hbounds k hk).2.1)
      (fun k hk ↦ (hbounds k hk).2.2.2),
    fun hN hsum ↦ ae_tendsto_scoreStatistic_sub_mean hD hχ hσ₁ hα₁ hσ₂ hα₂ hν hK₀ hc₁
      (fun k hk ↦ (hbounds k hk).1) (fun k hk ↦ (hbounds k hk).2.1)
      (fun k hk ↦ (hbounds k hk).2.2.2) hN hsum⟩

end VarianceAndBorelCantelli

/-! ### Mutual singularity of Matérn path laws and dense observations -/

section MutualSingularity

private lemma measurableSet_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {g : ℕ → Ω → ℝ} (hg : ∀ s, Measurable (g s)) :
    MeasurableSet {ω | Tendsto (fun s ↦ g s ω) atTop (𝓝 0)} := by
  have heq : {ω | Tendsto (fun s ↦ g s ω) atTop (𝓝 0)} =
      ⋂ m : ℕ, ⋃ S : ℕ, ⋂ (s : ℕ) (_ : S ≤ s), {ω | |g s ω| ≤ ((m : ℝ) + 1)⁻¹} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop, Real.dist_eq, sub_zero]
    refine ⟨fun h m ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨S, hS⟩ := h ((m : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
      exact ⟨S, fun s hs ↦ (hS s hs).le⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; rw [one_div] at hm
      obtain ⟨S, hS⟩ := h m
      exact ⟨S, fun s hs ↦ (hS s hs).trans_lt hm⟩
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun S ↦
    MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_Iic.preimage (continuous_abs.measurable.comp (hg s))

/-- **Path-Space Mutual Singularity**: on any bounded subset `D ⊆ ℝ⁴` with nonempty interior, two
centered stationary Matérn path laws on `C(closure D, ℝ)` with common smoothness `ν > 0`, matched
microergodic parameter `σ₁² α₁^{2ν} = σ₂² α₂^{2ν}`, and distinct inverse range parameters
`α₁ ≠ α₂` are mutually singular. -/
theorem mutuallySingular_maternPathLaw {D : Set E4} (hD : Bornology.IsBounded D)
    (hD_int : (interior D).Nonempty)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    Measure.MutuallySingular
      (maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν)
      (maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν) := by
  obtain ⟨χ, hχ⟩ := exists_isSmoothCutoff hD_int
  obtain ⟨K₀, hK₀, c₁, c₂, hc₁, _, hbounds⟩ :=
    exists_threshold_deltaCoeff_bounds hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne
  obtain ⟨cL, _, hcL, _, N₀, hKN₀, hL_pos, hL_log, _⟩ :=
    log_growth_infoScale hK₀ hc₁ (fun k hk ↦ (hbounds k hk).1) (fun k hk ↦ (hbounds k hk).2.1)
  let Nseq : ℕ → ℕ := fun s ↦ max N₀ (Nat.ceil (Real.exp (((s : ℝ) + 1) ^ 2)))
  have hN_ge_N₀ : ∀ s, N₀ ≤ Nseq s := fun _ ↦ le_max_left _ _
  have hN_ge_K₀ : ∀ s, K₀ ≤ Nseq s := fun s ↦ hKN₀.trans (hN_ge_N₀ s)
  have hN_id : ∀ s : ℕ, s ≤ Nseq s := fun s ↦ by
    have h1 : (s : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have h2 : ((s : ℝ) + 1) ^ 2 ≤ Real.exp (((s : ℝ) + 1) ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h3 : Real.exp (((s : ℝ) + 1) ^ 2) ≤ (Nseq s : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact Nat.cast_le (α := ℝ) |>.mp (h1.trans (h2.trans h3))
  have hN_top : Tendsto Nseq atTop atTop := tendsto_atTop_mono hN_id tendsto_id
  have hsum : Summable (fun s : ℕ ↦ (infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s))⁻¹) := by
    have hpser : Summable (fun s : ℕ ↦ cL⁻¹ * ((((s + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹)) :=
      ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹)).mpr
        (Real.summable_nat_rpow_inv.mpr one_lt_two)).mul_left cL⁻¹
    refine hpser.of_nonneg_of_le
      (fun s ↦ inv_nonneg.mpr (hL_pos _ (hN_ge_K₀ s)).le) fun s ↦ ?_
    have hexp_le : Real.exp (((s : ℝ) + 1) ^ 2) ≤ (Nseq s : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hlog_ge : ((s : ℝ) + 1) ^ 2 ≤ Real.log (Nseq s : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le; rwa [Real.log_exp] at h
    have hL_ge : cL * ((s : ℝ) + 1) ^ 2 ≤ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) :=
      (mul_le_mul_of_nonneg_left hlog_ge hcL.le).trans (hL_log _ (hN_ge_N₀ s)).1
    have hinv := inv_anti₀ (mul_pos hcL (by positivity : (0 : ℝ) < ((s : ℝ) + 1) ^ 2)) hL_ge
    rw [mul_inv] at hinv
    rwa [show (((s + 1 : ℕ) : ℝ) ^ (2 : ℝ)) = ((s : ℝ) + 1) ^ 2 by
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_two]]
  have hae := ae_tendsto_scoreStatistic_sub_mean hD hχ hσ₁ hα₁ hσ₂ hα₂ hν hK₀ hc₁
    (fun k hk ↦ (hbounds k hk).1) (fun k hk ↦ (hbounds k hk).2.1)
    (fun k hk ↦ (hbounds k hk).2.2.2) hN_top hsum
  let P₁ := maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν
  let P₂ := maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν
  have hae₁ : ∀ᵐ f ∂P₁,
      Tendsto (fun s ↦ scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) f) atTop (𝓝 0) := by
    refine hae.1.mono fun f hf ↦ ?_
    have h0 : ∀ s, ∫ g, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) g
        ∂(maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν) = 0 := fun s ↦
      (scoreStatistic_means hD hχ hσ₁ hα₁ hσ₂ hα₂ hν (hL_pos _ (hN_ge_K₀ s))).1
    simp_rw [h0, sub_zero] at hf; exact hf
  have hae₂ : ∀ᵐ f ∂P₂,
      Tendsto (fun s ↦ scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) f) atTop (𝓝 1) := by
    refine hae.2.mono fun f hf ↦ ?_
    have h1 : ∀ s, ∫ g, scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) g
        ∂(maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν) = 1 := fun s ↦
      (scoreStatistic_means hD hχ hσ₁ hα₁ hσ₂ hα₂ hν (hL_pos _ (hN_ge_K₀ s))).2
    simp_rw [h1] at hf
    simpa using hf.add (tendsto_const_nhds (x := (1 : ℝ)))
  let A : Set C(closure D, ℝ) :=
    {f | Tendsto (fun s ↦ scoreStatistic D χ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s) f) atTop (𝓝 0)}
  have hA_meas : MeasurableSet A := measurableSet_tendsto_zero fun s ↦
    measurable_scoreStatistic hD hχ σ₁ α₁ σ₂ α₂ ν K₀ (Nseq s)
  have hP₁_Ac : P₁ Aᶜ = 0 := ae_iff.mp hae₁
  have hP₂_A : P₂ A = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae₂)
    intro f hf0 hf1; exact zero_ne_one (tendsto_nhds_unique hf0 hf1)
  exact ⟨Aᶜ, hA_meas.compl, hP₁_Ac, (compl_compl A).symm ▸ hP₂_A⟩

/-- **Orthogonality of Stationary Matérn Fields on Bounded Domains in `ℝ⁴` from Countable Dense
Observations**: if `D ⊆ ℝ⁴` is bounded with nonempty interior, `S ⊆ D` is countable and dense in
`D` (`D ⊆ closure S`), and `Y₁, Y₂` are centered stationary Matérn Gaussian fields with common
smoothness `ν > 0`, matched microergodic parameter `σ₁² α₁^{2ν} = σ₂² α₂^{2ν}`, and `α₁ ≠ α₂`,
then their coordinate-process laws on `S → ℝ` are mutually singular. -/
theorem mutuallySingular_maternObsLaw
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Y₁ : E4 → Ω₁ → ℝ} {Y₂ : E4 → Ω₂ → ℝ}
    {σ₁ α₁ σ₂ α₂ ν : ℝ}
    (hY₁ : IsCenteredStationaryMaternField Y₁ P₁ σ₁ α₁ ν)
    (hY₂ : IsCenteredStationaryMaternField Y₂ P₂ σ₂ α₂ ν)
    {D : Set E4} (hD : Bornology.IsBounded D) (hD_int : (interior D).Nonempty)
    (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁) (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂)
    {S : Set E4} (hSD : S ⊆ D) (hS_count : S.Countable) (hDS : D ⊆ closure S) :
    Measure.MutuallySingular (maternObsLaw Y₁ P₁ S) (maternObsLaw Y₂ P₂ S) :=
  mutuallySingular_maternObsLaw_of_pathLaw hY₁ hY₂ hD hσ₁ hα₁ hσ₂ hα₂ hν hSD hS_count hDS
    (mutuallySingular_maternPathLaw hD hD_int hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne)

/-- **Orthogonality of Stationary Matérn Fields on the Dense Grid `D_∞`**: on any bounded set
`D ⊆ ℝ⁴` with nonempty interior, two centered stationary Matérn Gaussian fields satisfying the
microergodic matching condition with `α₁ ≠ α₂` induce mutually singular coordinate laws on
`dyadicGridInDomain D`. -/
theorem mutuallySingular_maternObsLaw_dyadicGrid
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Y₁ : E4 → Ω₁ → ℝ} {Y₂ : E4 → Ω₂ → ℝ}
    {σ₁ α₁ σ₂ α₂ ν : ℝ}
    (hY₁ : IsCenteredStationaryMaternField Y₁ P₁ σ₁ α₁ ν)
    (hY₂ : IsCenteredStationaryMaternField Y₂ P₂ σ₂ α₂ ν)
    {D : Set E4} (hD : Bornology.IsBounded D) (hD_int : (interior D).Nonempty)
    (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁) (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    Measure.MutuallySingular
      (maternObsLaw Y₁ P₁ (dyadicGridInDomain D))
      (maternObsLaw Y₂ P₂ (dyadicGridInDomain D)) := by
  have hsub : dyadicGridInDomain (interior D) ⊆ dyadicGridInDomain D := by
    rw [dyadicGridInDomain_def, dyadicGridInDomain_def]
    exact iUnion_mono fun _ ↦ inter_subset_inter_left _ interior_subset
  have hsing_int :
      Measure.MutuallySingular
        (maternObsLaw Y₁ P₁ (dyadicGridInDomain (interior D)))
        (maternObsLaw Y₂ P₂ (dyadicGridInDomain (interior D))) :=
    mutuallySingular_maternObsLaw hY₁ hY₂ (hD.subset interior_subset)
      (by simpa [interior_interior] using hD_int)
      hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne (dyadicGridInDomain_subset (interior D))
      (countable_dyadicGridInDomain (interior D))
      (dense_dyadicGridInDomain_of_isOpen isOpen_interior)
  let r : (dyadicGridInDomain D → ℝ) → (dyadicGridInDomain (interior D) → ℝ) :=
    fun f t ↦ f ⟨t.1, hsub t.2⟩
  have hr_meas : Measurable r :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (⟨t.1, hsub t.2⟩ : dyadicGridInDomain D)
  have hr_map₁ :
      (maternObsLaw Y₁ P₁ (dyadicGridInDomain D)).map r =
        maternObsLaw Y₁ P₁ (dyadicGridInDomain (interior D)) := by
    have hY₁_meas : Measurable (fun ω (t : dyadicGridInDomain D) ↦ Y₁ t.1 ω) :=
      measurable_pi_iff.mpr fun t ↦ hY₁.measurable t.1
    rw [maternObsLaw_def, maternObsLaw_def, Measure.map_map hr_meas hY₁_meas]
    rfl
  have hr_map₂ :
      (maternObsLaw Y₂ P₂ (dyadicGridInDomain D)).map r =
        maternObsLaw Y₂ P₂ (dyadicGridInDomain (interior D)) := by
    have hY₂_meas : Measurable (fun ω (t : dyadicGridInDomain D) ↦ Y₂ t.1 ω) :=
      measurable_pi_iff.mpr fun t ↦ hY₂.measurable t.1
    rw [maternObsLaw_def, maternObsLaw_def, Measure.map_map hr_meas hY₂_meas]
    rfl
  obtain ⟨B, hB_meas, hB₁, hB₂⟩ := hsing_int
  refine ⟨r ⁻¹' B, hB_meas.preimage hr_meas, ?_, ?_⟩
  · rw [← Measure.map_apply hr_meas hB_meas, hr_map₁, hB₁]
  · rw [← preimage_compl, ← Measure.map_apply hr_meas hB_meas.compl, hr_map₂, hB₂]

/-- Concrete joint non-vacuity witness on the unit ball `Metric.ball (0 : ℝ⁴) 1` with parameters
`(σ₁, α₁, ν) = (2, 1, 1)` and `(σ₂, α₂, ν) = (1, 2, 1)` (`2² · 1² = 1² · 2² = 4` and `1 ≠ 2`),
exhibiting genuine probability laws of centered stationary 4D Matérn Gaussian fields whose dense
grid observation laws are mutually singular. -/
theorem exists_mutuallySingular_canonicalMatern_unitBall :
    ∃ P₁ P₂ : Measure (E4 → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      IsCenteredStationaryMaternField (fun t ω ↦ ω t) P₁ 2 1 1 ∧
      IsCenteredStationaryMaternField (fun t ω ↦ ω t) P₂ 1 2 1 ∧
      Measure.MutuallySingular
        (maternObsLaw (fun t ω ↦ ω t) P₁ (dyadicGridInDomain (Metric.ball (0 : E4) 1)))
        (maternObsLaw (fun t ω ↦ ω t) P₂ (dyadicGridInDomain (Metric.ball (0 : E4) 1))) := by
  let P₁ := canonicalMaternLaw 2 1 1 zero_lt_one zero_lt_one
  let P₂ := canonicalMaternLaw 1 2 1 zero_lt_two zero_lt_one
  have hY₁ := isCenteredStationaryMaternField_eval 2 1 1 zero_lt_one zero_lt_one
  have hY₂ := isCenteredStationaryMaternField_eval 1 2 1 zero_lt_two zero_lt_one
  have hm : (2 : ℝ) ^ 2 * (1 : ℝ) ^ (2 * (1 : ℝ)) = (1 : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (1 : ℝ)) := by
    norm_num
  refine ⟨P₁, P₂, inferInstance, inferInstance, hY₁, hY₂,
    mutuallySingular_maternObsLaw_dyadicGrid hY₁ hY₂ Metric.isBounded_ball
      ⟨0, by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one⟩
      zero_lt_two zero_lt_one zero_lt_one zero_lt_two zero_lt_one hm (by norm_num)⟩

end MutualSingularity

end Papers.arxiv_2603_23959

end
