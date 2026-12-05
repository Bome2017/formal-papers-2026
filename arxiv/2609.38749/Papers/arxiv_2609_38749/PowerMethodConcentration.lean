module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Randomized Power Method Concentration and Benchmark ANOVA Dimensions

This module formalizes the spectral shift and randomized power-method PAC concentration guarantee
from Section 4.3 (`\label{PropPower}`) together with the concrete ANOVA model dimension
evaluations from Section 5 of Simon Foucart and Jingchun Shao, *Worst-Case Completion of Tensors
with Approximately Few ANOVA Terms* (`arXiv:2609.38749`), entirely under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.38749».twoSubSum`, `Papers.«arxiv-2609.38749».posSemidef_twoSubSum`,
  `Papers.«arxiv-2609.38749».posSemidef_twoSubSum_of_proj`,
  `Papers.«arxiv-2609.38749».eigMin_add_eq_two_sub_eigMax`:
  the shifted positive semidefinite operator $B = 2 \mathrm{Id} - P - Q$ and the spectral identity
  $\mathrm{eig}_{\min}(P + Q) = 2 - \mathrm{eig}_{\max}(2 \mathrm{Id} - P - Q)$.
- `Papers.«arxiv-2609.38749».powerMethodEstimator`,
  `Papers.«arxiv-2609.38749».prop_power_method_pac`,
  `Papers.«arxiv-2609.38749».exists_powerMethod_nonvacuous_witness`:
  the randomized power-method estimator $\widehat{\lambda}_{k,t}$, Proposition 8 (`PropPower`)
  under standard Gaussian initial vectors, and an explicit non-vacuity witness on `Fin 2`.
- `Papers.«arxiv-2609.38749».anovaDimFormula`, `Papers.«arxiv-2609.38749».anovaDimFormula_const`,
  `Papers.«arxiv-2609.38749».anovaDimFormula_sobol`,
  `Papers.«arxiv-2609.38749».anovaDimFormula_energy_one`,
  `Papers.«arxiv-2609.38749».anovaDimFormula_energy_two`,
  `Papers.«arxiv-2609.38749».anovaDimFormula_perovskite_one`,
  `Papers.«arxiv-2609.38749».anovaDimFormula_perovskite_two`:
  exact ANOVA model dimension evaluations for the Sobol ($577$), Energy Efficiency ($30$, $273$),
  and Multinary Perovskite Oxides ($151$, $8588$) benchmarks.

## Source correspondence

Corresponds to `OR_ANOVA.tex` (`arXiv:2609.38749`):
- Section 4.3 (L1931-1941): `twoSubSum`, `posSemidef_twoSubSum`, `posSemidef_twoSubSum_of_proj`,
  `eigMin_add_eq_two_sub_eigMax`, `eigMin_mul_two_sub_eigMin_eq`.
- Section 4.3, Proposition 8 (`\label{PropPower}`, L1953-2051): `powerMethodEstimator`,
  `prop_power_method_pac`.
- Section 5.2 (L2125), Section 5.3 (L2198), Section 5.4 (L2280-2281): `anovaDimFormula` and the
  benchmark dimension theorems.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_38749

/-! ### 1. Positive Semidefinite Spectral Shift -/

section SpectralShift

variable {ι : Type*} [DecidableEq ι]

/-- The shifted matrix `2 • 1 - P - Q`, representing $B = 2 \mathrm{Id} - P_{V^\perp} -
\Lambda^* \Lambda$ from Section 4.3. -/
def twoSubSum (P Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := (2 : ℝ) • (1 : Matrix ι ι ℝ) - P - Q

/-- Defining equation for `twoSubSum`. -/
theorem twoSubSum_def (P Q : Matrix ι ι ℝ) :
    twoSubSum P Q = (2 : ℝ) • (1 : Matrix ι ι ℝ) - P - Q := by rfl

/-- Entrywise evaluation of `twoSubSum`. -/
@[simp]
theorem twoSubSum_apply (P Q : Matrix ι ι ℝ) (i j : ι) :
    twoSubSum P Q i j = (if i = j then 2 else 0) - P i j - Q i j := by
  simp [twoSubSum_def, Matrix.one_apply]

/-- `twoSubSum P Q` is Hermitian whenever `P` and `Q` are Hermitian. -/
theorem isHermitian_twoSubSum {P Q : Matrix ι ι ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (twoSubSum P Q).IsHermitian := by
  rw [twoSubSum_def]
  exact ((Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub hP).sub hQ

private lemma twoSubSum_eq_one_sub_add_one_sub (P Q : Matrix ι ι ℝ) :
    twoSubSum P Q = (1 - P) + (1 - Q) := by
  rw [twoSubSum_def, two_smul]
  abel

/-- `twoSubSum P Q` is positive semidefinite whenever `1 - P` and `1 - Q` are positive
semidefinite. -/
theorem posSemidef_twoSubSum {P Q : Matrix ι ι ℝ}
    (h1P : (1 - P).PosSemidef) (h1Q : (1 - Q).PosSemidef) :
    (twoSubSum P Q).PosSemidef := by
  rw [twoSubSum_eq_one_sub_add_one_sub]
  exact h1P.add h1Q

section FiniteProj

variable [Fintype ι]

omit [DecidableEq ι] in
/-- Every Hermitian idempotent matrix (`P.IsHermitian` and `P * P = P`) is positive
semidefinite. -/
theorem posSemidef_of_isHermitian_idem {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (hP2 : P * P = P) : P.PosSemidef := by
  have h : Pᴴ * P = P := by rw [hP.eq, hP2]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- For any Hermitian idempotent matrix `P`, its complement `1 - P` is positive semidefinite. -/
theorem posSemidef_one_sub_of_isHermitian_idem {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (hP2 : P * P = P) : (1 - P).PosSemidef := by
  refine posSemidef_of_isHermitian_idem (Matrix.isHermitian_one.sub hP) ?_
  calc (1 - P) * (1 - P)
      = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P := by rw [hP2]; abel

/-- For orthogonal projections `P` and `Q` (`IsHermitian` and idempotent),
`twoSubSum P Q = 2 • 1 - P - Q` is positive semidefinite. -/
theorem posSemidef_twoSubSum_of_proj {P Q : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (hP2 : P * P = P) (hQ : Q.IsHermitian) (hQ2 : Q * Q = Q) :
    (twoSubSum P Q).PosSemidef :=
  posSemidef_twoSubSum (posSemidef_one_sub_of_isHermitian_idem hP hP2)
    (posSemidef_one_sub_of_isHermitian_idem hQ hQ2)

/-- Eigenvalue shift identity for `P + Q`:
`eig_min (P + Q) = 2 - eig_max (2 • 1 - P - Q)`. -/
theorem eigMin_add_eq_two_sub_eigMax [Nonempty ι] {P Q : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (hP.add hQ).minEigenvalue = 2 - (isHermitian_twoSubSum hP hQ).maxEigenvalue := by
  have hEq : twoSubSum P Q = -(P + Q) + (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [twoSubSum_def]
    abel
  have hShift :
      ((hP.add hQ).neg.add_smul_one 2).maxEigenvalue =
        (hP.add hQ).neg.maxEigenvalue + 2 := by
    rw [Matrix.IsHermitian.maxEigenvalue_def, Matrix.IsHermitian.maxEigenvalue_def]
    exact (hP.add hQ).neg.eigenvalues₀_add_smul_one 2 ⟨0, Fintype.card_pos⟩
  have hCongr :
      (isHermitian_twoSubSum hP hQ).maxEigenvalue =
        ((hP.add hQ).neg.add_smul_one 2).maxEigenvalue := by
    have hcongr : ∀ {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian),
        A = B → hA.maxEigenvalue = hB.maxEigenvalue := by
      rintro A _ hA hB rfl
      rfl
    exact hcongr _ _ hEq
  rw [hCongr, hShift, (hP.add hQ).maxEigenvalue_neg]
  ring

/-- Expression of `c = eig_min (P + Q) * (2 - eig_min (P + Q))` in terms of
`eig_max (2 • 1 - P - Q)`. -/
theorem eigMin_mul_two_sub_eigMin_eq [Nonempty ι] {P Q : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (hP.add hQ).minEigenvalue * (2 - (hP.add hQ).minEigenvalue) =
      (2 - (isHermitian_twoSubSum hP hQ).maxEigenvalue) *
        (isHermitian_twoSubSum hP hQ).maxEigenvalue := by
  rw [eigMin_add_eq_two_sub_eigMax hP hQ]
  ring

end FiniteProj

end SpectralShift

/-! ### 2. Randomized Power Method Estimator and Proposition 8 (`PropPower`) -/

section PowerMethod

/-- The randomized power-method estimator
`((5 / k) * ∑ j, ⟪g j, (B ^ t).toEuclideanLin (g j)⟫_ℝ) ^ (1 / t)` from Proposition 8. -/
noncomputable def powerMethodEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (k t : ℕ) (g : Fin k → EuclideanSpace ℝ ι) : ℝ :=
  ((5 / (k : ℝ)) * ∑ j : Fin k, ⟪g j, (B ^ t).toEuclideanLin (g j)⟫_ℝ) ^ ((1 : ℝ) / (t : ℝ))

/-- Defining equation for `powerMethodEstimator`. -/
theorem powerMethodEstimator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (k t : ℕ) (g : Fin k → EuclideanSpace ℝ ι) :
    powerMethodEstimator B k t g =
      ((5 / (k : ℝ)) * ∑ j : Fin k, ⟪g j, (B ^ t).toEuclideanLin (g j)⟫_ℝ) ^
        ((1 : ℝ) / (t : ℝ)) := by rfl

/-- When `B` is positive semidefinite, `powerMethodEstimator B k t g` is nonnegative. -/
theorem powerMethodEstimator_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (k t : ℕ) (g : Fin k → EuclideanSpace ℝ ι) :
    0 ≤ powerMethodEstimator B k t g := by
  rw [powerMethodEstimator_def]
  have hpow : (B ^ t).PosSemidef := hB.pow t
  have hmin : 0 ≤ hpow.isHermitian.minEigenvalue :=
    hpow.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hpow
  have hsum : 0 ≤ ∑ j : Fin k, ⟪g j, (B ^ t).toEuclideanLin (g j)⟫_ℝ := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hle := hpow.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (g j)
    simpa using le_trans (mul_nonneg hmin (sq_nonneg _)) hle
  exact Real.rpow_nonneg (mul_nonneg (by positivity) hsum) _

/-- Every eigenvalue of a positive semidefinite matrix is at most `maxEigenvalue`, and
`maxEigenvalue` is nonnegative on a nonempty index type. -/
theorem maxEigenvalue_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) : 0 ≤ hB.isHermitian.maxEigenvalue := by
  rw [← hB.l2_opNorm_eq_maxEigenvalue]
  exact norm_nonneg B

/-- For a positive semidefinite matrix `B`, `(B ^ t).trace ≥ maxEigenvalue ^ t`. -/
theorem maxEigenvalue_pow_le_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (t : ℕ) :
    hB.isHermitian.maxEigenvalue ^ t ≤ (B ^ t).trace := by
  obtain ⟨i₀, hi₀⟩ := hB.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [hB.isHermitian.trace_pow_eq_sum_eigenvalues_pow t]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← hi₀]
  exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (hB.eigenvalues_nonneg i) t)
    (Finset.mem_univ i₀)

/-- For a positive semidefinite matrix `B`, `(B ^ t).trace ≤ card ι * maxEigenvalue ^ t`. -/
theorem trace_pow_le_card_mul_maxEigenvalue_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (t : ℕ) :
    (B ^ t).trace ≤ (Fintype.card ι : ℝ) * hB.isHermitian.maxEigenvalue ^ t := by
  rw [hB.isHermitian.trace_pow_eq_sum_eigenvalues_pow t]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  calc ∑ i : ι, hB.isHermitian.eigenvalues i ^ t
      ≤ ∑ _i : ι, hB.isHermitian.maxEigenvalue ^ t :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hB.eigenvalues_nonneg i)
          (hB.isHermitian.eigenvalues_le_maxEigenvalue i) t
    _ = (Fintype.card ι : ℝ) * hB.isHermitian.maxEigenvalue ^ t := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- For a positive semidefinite matrix `B` and `t : ℕ`,
`maxEigenvalue (B ^ t) = maxEigenvalue B ^ t`. -/
theorem maxEigenvalue_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (t : ℕ) :
    (hB.isHermitian.pow t).maxEigenvalue = hB.isHermitian.maxEigenvalue ^ t := by
  have hspec : spectrum ℝ (B ^ t) = Set.range (fun i : ι ↦ hB.isHermitian.eigenvalues i ^ t) := by
    conv_lhs => rw [hB.isHermitian.spectral_theorem, ← map_pow, Matrix.diagonal_pow]
    simp [Pi.pow_def]
  have hrange :
      Set.range (hB.isHermitian.pow t).eigenvalues =
        Set.range (fun i : ι ↦ hB.isHermitian.eigenvalues i ^ t) := by
    rw [← (hB.isHermitian.pow t).spectrum_real_eq_range_eigenvalues, hspec]
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj⟩ := (hB.isHermitian.pow t).isGreatest_range_eigenvalues_maxEigenvalue.1
    have hj_mem : (hB.isHermitian.pow t).maxEigenvalue ∈
        Set.range (fun i : ι ↦ hB.isHermitian.eigenvalues i ^ t) := by
      rw [← hrange]
      exact ⟨j, hj⟩
    rcases hj_mem with ⟨i, hi⟩
    rw [← hi]
    exact pow_le_pow_left₀ (hB.eigenvalues_nonneg i)
      (hB.isHermitian.eigenvalues_le_maxEigenvalue i) t
  · obtain ⟨i₀, hi₀⟩ := hB.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    have h_mem : hB.isHermitian.maxEigenvalue ^ t ∈
        Set.range (hB.isHermitian.pow t).eigenvalues := by
      rw [hrange]
      exact ⟨i₀, by dsimp; rw [hi₀]⟩
    rcases h_mem with ⟨j, hj⟩
    rw [← hj]
    exact (hB.isHermitian.pow t).eigenvalues_le_maxEigenvalue j

private lemma inner_toEuclideanLin_eq_zero_of_maxEigenvalue_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (h0 : hB.isHermitian.maxEigenvalue = 0)
    (t : ℕ) (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    ⟪x, (B ^ t).toEuclideanLin x⟫_ℝ = 0 := by
  have heig : hB.isHermitian.eigenvalues = 0 := by
    ext i
    exact le_antisymm (hB.isHermitian.eigenvalues_le_maxEigenvalue i |>.trans_eq h0)
      (hB.eigenvalues_nonneg i)
  have hB0 : B = 0 := hB.isHermitian.eigenvalues_eq_zero_iff.mp heig
  rw [hB0, zero_pow ht.ne']
  simp

private lemma rpow_one_div_le_one_add {N : ℝ} (hN : 1 ≤ N) {ι_err : ℝ} (hι : 0 < ι_err)
    {t : ℕ} (ht_pos : 0 < t) (ht : Real.log N / Real.log (1 + ι_err) ≤ (t : ℝ)) :
    N ^ ((1 : ℝ) / (t : ℝ)) ≤ 1 + ι_err := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hlog_pos : 0 < Real.log (1 + ι_err) := Real.log_pos (by linarith)
  have hdiv_le : Real.log N / (t : ℝ) ≤ Real.log (1 + ι_err) := by
    rw [div_le_iff₀ htR]
    have hmul : Real.log N ≤ (t : ℝ) * Real.log (1 + ι_err) :=
      (div_le_iff₀ hlog_pos).mp ht
    linarith
  rw [Real.rpow_def_of_pos (by linarith), mul_one_div,
    ← Real.exp_log (by linarith : 0 < 1 + ι_err)]
  exact Real.exp_le_exp.mpr hdiv_le

/-- **Proposition 8 (`PropPower`)**: Let $B \in \mathbb{R}^{N \times N}$ be positive semidefinite
with largest eigenvalue $\lambda_{\max}$. For independent standard Gaussian vectors
$g^{(1)}, \ldots, g^{(k)} \in \mathbb{R}^N$, parameters $\iota, \theta > 0$, and integers
$k \ge 25 \ln(2 / \theta)$ and $t \ge \ln(9N) / \ln(1 + \iota)$, the randomized power-method
estimator $\widehat{\lambda}_{k,t}$ satisfies
$\mathbb{P}[\lambda_{\max} \le \widehat{\lambda}_{k,t} \le (1 + \iota)\lambda_{\max}] \ge
1 - \theta$. -/
theorem prop_power_method_pac {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Matrix ι ι ℝ) (hB : B.PosSemidef) (k t : ℕ)
    (g : Fin k → Ω → EuclideanSpace ℝ ι)
    (hindep : ProbabilityTheory.iIndepFun g P)
    (hgauss : ∀ j, ProbabilityTheory.HasLaw (g j)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) P)
    (ι_err θ : ℝ) (hι : 0 < ι_err) (hθ0 : 0 < θ)
    (hk : 25 * Real.log (2 / θ) ≤ (k : ℝ))
    (ht : Real.log (9 * (Fintype.card ι : ℝ)) / Real.log (1 + ι_err) ≤ (t : ℝ)) :
    1 - θ ≤ P.real
      {ω | hB.isHermitian.maxEigenvalue ≤ powerMethodEstimator B k t (fun j ↦ g j ω) ∧
        powerMethodEstimator B k t (fun j ↦ g j ω) ≤
          (1 + ι_err) * hB.isHermitian.maxEigenvalue} := by
  by_cases hθ1 : 1 < θ
  · exact (by linarith : 1 - θ ≤ 0).trans MeasureTheory.measureReal_nonneg
  have hθ_le : θ ≤ 1 := not_lt.mp hθ1
  have hcard_pos : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have ht_pos : 0 < t := by
    have hlogN : 0 < Real.log (9 * (Fintype.card ι : ℝ)) := Real.log_pos (by linarith)
    have hlogι : 0 < Real.log (1 + ι_err) := Real.log_pos (by linarith)
    have htR : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (div_pos hlogN hlogι) ht
    exact Nat.cast_pos.mp htR
  have hk_pos : 0 < k := by
    have h2θ : 1 < 2 / θ := (one_lt_div hθ0).mpr (by linarith)
    have hlogθ : 0 < Real.log (2 / θ) := Real.log_pos h2θ
    have hkR : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (mul_pos (by norm_num) hlogθ) hk
    exact Nat.cast_pos.mp hkR
  set lamMax : ℝ := hB.isHermitian.maxEigenvalue
  have hlam_nonneg : 0 ≤ lamMax := maxEigenvalue_nonneg_of_posSemidef hB
  rcases eq_or_lt_of_le hlam_nonneg with hlam0 | hlam_pos
  · have hlam0' : lamMax = 0 := hlam0.symm
    have h_univ :
        {ω | lamMax ≤ powerMethodEstimator B k t (fun j ↦ g j ω) ∧
          powerMethodEstimator B k t (fun j ↦ g j ω) ≤ (1 + ι_err) * lamMax} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, powerMethodEstimator_def,
        hlam0', mul_zero]
      have hsum0 : ∑ j : Fin k, ⟪g j ω, (B ^ t).toEuclideanLin (g j ω)⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          inner_toEuclideanLin_eq_zero_of_maxEigenvalue_eq_zero hB hlam0' t ht_pos (g j ω)
      have hdiv_ne : (1 : ℝ) / (t : ℝ) ≠ 0 := by positivity
      rw [hsum0, mul_zero, Real.zero_rpow hdiv_ne]
      exact ⟨le_rfl, le_rfl⟩
    rw [h_univ, MeasureTheory.probReal_univ]
    linarith
  set S : Matrix ι ι ℝ := B ^ t
  have hS : S.PosSemidef := hB.pow t
  set E_t : ℝ := S.trace
  have hEt_lo : lamMax ^ t ≤ E_t := maxEigenvalue_pow_le_trace_pow hB t
  have hEt_hi : E_t ≤ (Fintype.card ι : ℝ) * lamMax ^ t :=
    trace_pow_le_card_mul_maxEigenvalue_pow hB t
  have hEt_pos : 0 < E_t := lt_of_lt_of_le (pow_pos hlam_pos t) hEt_lo
  set E_nn : ℝ≥0 := ⟨E_t, hEt_pos.le⟩
  set X : Fin k → Ω → ℝ := fun j ω ↦ ⟪g j ω, S.toEuclideanLin (g j ω)⟫_ℝ - E_t
  have hX_sg : ∀ j : Fin k,
      ProbabilityTheory.HasTwoSidedSubGammaMGF (X j) (2 * E_nn ^ 2) (2 * E_nn) P := by
    intro j
    have hbase :=
      (hgauss j).hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hS.isHermitian
    have hv_le : 2 * Real.toNNReal (S * S).trace ≤ 2 * E_nn ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [Real.toNNReal_le_iff_le_coe]
      exact hS.trace_mul_self_le_trace_sq
    have hc_le : 2 * ‖S‖₊ ≤ 2 * E_nn := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact NNReal.coe_le_coe.mp hS.l2_opNorm_le_trace
    exact hbase.mono hv_le hc_le
  have hq_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, S.toEuclideanLin x⟫_ℝ - E_t) :=
    ((Continuous.inner continuous_id
      S.toEuclideanLin.toContinuousLinearMap.continuous).sub continuous_const).measurable
  have hX_indep : ProbabilityTheory.iIndepFun X P :=
    hindep.comp (fun _ x ↦ ⟪x, S.toEuclideanLin x⟫_ℝ - E_t) (fun _ ↦ hq_meas)
  have hsum_sg :
      ProbabilityTheory.HasTwoSidedSubGammaMGF (fun ω ↦ ∑ j : Fin k, X j ω)
        (k • (2 * E_nn ^ 2)) (2 * E_nn) P := by
    have hraw := ProbabilityTheory.HasTwoSidedSubGammaMGF.sum_of_iIndepFun
      (s := Finset.univ) hX_indep fun j _ ↦ hX_sg j
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
    have hsup : (Finset.univ : Finset (Fin k)).sup (fun _ ↦ 2 * E_nn) = 2 * E_nn :=
      Finset.sup_const hne (2 * E_nn)
    simpa [Finset.sum_const, Finset.card_fin, hsup] using hraw
  set u : ℝ := (4 / 5 : ℝ) * (k : ℝ) * E_t
  have hu_nonneg : 0 ≤ u := by positivity
  have htail := hsum_sg.measureReal_abs_ge_le hu_nonneg
  have hexp_le :
      -u ^ 2 / (2 * ((((k • (2 * E_nn ^ 2) : ℝ≥0) : ℝ)) + ((2 * E_nn : ℝ≥0) : ℝ) * u)) ≤
        -(k : ℝ) / 25 := by
    have hv_coe : ((k • (2 * E_nn ^ 2) : ℝ≥0) : ℝ) = 2 * (k : ℝ) * E_t ^ 2 := by
      have hEnn : (E_nn : ℝ) = E_t := rfl
      push_cast
      rw [hEnn]
      ring
    have hc_coe : ((2 * E_nn : ℝ≥0) : ℝ) = 2 * E_t := by
      push_cast [E_nn]
      rfl
    have hden_pos : 0 < (k : ℝ) * E_t ^ 2 := by positivity
    rw [hv_coe, hc_coe]
    have hcalc :
        -u ^ 2 / (2 * (2 * (k : ℝ) * E_t ^ 2 + 2 * E_t * u)) = -(4 / 45 : ℝ) * (k : ℝ) := by
      dsimp [u]
      field_simp
      ring
    rw [hcalc]
    linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have htheta_bound :
      2 * Real.exp
          (-u ^ 2 / (2 * ((((k • (2 * E_nn ^ 2) : ℝ≥0) : ℝ)) +
            ((2 * E_nn : ℝ≥0) : ℝ) * u))) ≤ θ := by
    have hk_exp : -(k : ℝ) / 25 ≤ Real.log (θ / 2) := by
      rw [Real.log_div hθ0.ne' two_ne_zero, Real.log_div two_ne_zero hθ0.ne'] at *
      linarith
    calc 2 * Real.exp
            (-u ^ 2 / (2 * ((((k • (2 * E_nn ^ 2) : ℝ≥0) : ℝ)) +
              ((2 * E_nn : ℝ≥0) : ℝ) * u)))
        ≤ 2 * Real.exp (-(k : ℝ) / 25) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
      _ ≤ 2 * Real.exp (Real.log (θ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_exp) zero_le_two
      _ = θ := by rw [Real.exp_log (by positivity)]; ring
  have hbad_le : P.real {ω | u ≤ |∑ j : Fin k, X j ω|} ≤ θ := htail.trans htheta_bound
  have hbad_null : MeasureTheory.NullMeasurableSet {ω | u ≤ |∑ j : Fin k, X j ω|} P := by
    have hX_ae : ∀ j : Fin k, AEMeasurable (X j) P := fun j ↦ (hX_sg j).right.aemeasurable
    exact nullMeasurableSet_le aemeasurable_const
      (continuous_abs.measurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hX_ae j))
  have hsub :
      {ω | u ≤ |∑ j : Fin k, X j ω|}ᶜ ⊆
        {ω | lamMax ≤ powerMethodEstimator B k t (fun j ↦ g j ω) ∧
          powerMethodEstimator B k t (fun j ↦ g j ω) ≤ (1 + ι_err) * lamMax} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    set Q : ℝ := ∑ j : Fin k, ⟪g j ω, S.toEuclideanLin (g j ω)⟫_ℝ
    have hsum_eq : ∑ j : Fin k, X j ω = Q - (k : ℝ) * E_t := by
      simp [X, Q, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq, abs_lt] at hω
    dsimp [u] at hω
    have hQ_lo : E_t ≤ (5 / (k : ℝ)) * Q := by
      have h1 : (1 / 5 : ℝ) * (k : ℝ) * E_t ≤ Q := by linarith [hω.1]
      calc E_t = (5 / (k : ℝ)) * ((1 / 5 : ℝ) * (k : ℝ) * E_t) := by field_simp
        _ ≤ (5 / (k : ℝ)) * Q := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hQ_hi : (5 / (k : ℝ)) * Q ≤ 9 * E_t := by
      have h2 : Q ≤ (9 / 5 : ℝ) * (k : ℝ) * E_t := by linarith [hω.2]
      calc (5 / (k : ℝ)) * Q
          ≤ (5 / (k : ℝ)) * ((9 / 5 : ℝ) * (k : ℝ) * E_t) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 9 * E_t := by field_simp
    have h_lo_pow : lamMax ^ t ≤ (5 / (k : ℝ)) * Q := hEt_lo.trans hQ_lo
    have h_hi_pow : (5 / (k : ℝ)) * Q ≤ 9 * (Fintype.card ι : ℝ) * lamMax ^ t := by
      calc (5 / (k : ℝ)) * Q ≤ 9 * E_t := hQ_hi
        _ ≤ 9 * ((Fintype.card ι : ℝ) * lamMax ^ t) :=
          mul_le_mul_of_nonneg_left hEt_hi (by norm_num)
        _ = 9 * (Fintype.card ι : ℝ) * lamMax ^ t := by ring
    have hrpow_inv : (lamMax ^ t) ^ ((1 : ℝ) / (t : ℝ)) = lamMax := by
      rw [← Real.rpow_natCast lamMax t, ← Real.rpow_mul hlam_nonneg,
        mul_one_div_cancel htR.ne', Real.rpow_one]
    have h_est_eq :
        powerMethodEstimator B k t (fun j ↦ g j ω) =
          ((5 / (k : ℝ)) * Q) ^ ((1 : ℝ) / (t : ℝ)) := by rfl
    simp only [Set.mem_ofPred_eq]
    rw [h_est_eq]
    refine ⟨?_, ?_⟩
    · calc lamMax = (lamMax ^ t) ^ ((1 : ℝ) / (t : ℝ)) := hrpow_inv.symm
        _ ≤ ((5 / (k : ℝ)) * Q) ^ ((1 : ℝ) / (t : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hlam_nonneg t) h_lo_pow (by positivity)
    · calc ((5 / (k : ℝ)) * Q) ^ ((1 : ℝ) / (t : ℝ))
          ≤ (9 * (Fintype.card ι : ℝ) * lamMax ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
            Real.rpow_le_rpow (by linarith [pow_pos hlam_pos t]) h_hi_pow (by positivity)
        _ = (9 * (Fintype.card ι : ℝ)) ^ ((1 : ℝ) / (t : ℝ)) *
              (lamMax ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
            Real.mul_rpow (by positivity) (pow_nonneg hlam_nonneg t)
        _ = (9 * (Fintype.card ι : ℝ)) ^ ((1 : ℝ) / (t : ℝ)) * lamMax := by rw [hrpow_inv]
        _ ≤ (1 + ι_err) * lamMax :=
            mul_le_mul_of_nonneg_right
              (rpow_one_div_le_one_add (by linarith) hι ht_pos ht) hlam_nonneg
  have hcompl : 1 - θ ≤ P.real {ω | u ≤ |∑ j : Fin k, X j ω|}ᶜ := by
    rw [MeasureTheory.probReal_compl_eq_one_sub₀ hbad_null]
    linarith
  exact hcompl.trans (MeasureTheory.measureReal_mono hsub)

/-- Concrete non-vacuity witness for `prop_power_method_pac` on `Fin 2` with
`B = Matrix.diagonal ![2, 1]`, `ι_err = 1`, `θ = 1 / 2`, `k = 35`, and `t = 5` over the product
standard Gaussian space `Fin 35 → EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_powerMethod_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (g : Fin 35 → Ω → EuclideanSpace ℝ (Fin 2))
      (hB : (Matrix.diagonal ![(2 : ℝ), 1]).PosSemidef),
      MeasureTheory.IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun g P ∧
      (∀ j, ProbabilityTheory.HasLaw (g j)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) P) ∧
      25 * Real.log (2 / (1 / 2 : ℝ)) ≤ (35 : ℝ) ∧
      Real.log (9 * (Fintype.card (Fin 2) : ℝ)) / Real.log (1 + (1 : ℝ)) ≤ (5 : ℝ) ∧
      hB.isHermitian.maxEigenvalue = 2 ∧
      (1 : ℝ) - 1 / 2 ≤
        P.real {ω | 2 ≤ powerMethodEstimator (Matrix.diagonal ![(2 : ℝ), 1]) 35 5
            (fun j ↦ g j ω) ∧
          powerMethodEstimator (Matrix.diagonal ![(2 : ℝ), 1]) 35 5 (fun j ↦ g j ω) ≤ 4} := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 1]
  have hB : B.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr
    (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  let Ω : Type := Fin 35 → EuclideanSpace ℝ (Fin 2)
  let P : MeasureTheory.Measure Ω :=
    MeasureTheory.Measure.pi fun _ : Fin 35 ↦
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
  let g : Fin 35 → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ ω j
  have hindep : ProbabilityTheory.iIndepFun g P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ measurable_id.aemeasurable
  have hgauss : ∀ j, ProbabilityTheory.HasLaw (g j)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) P :=
    fun j ↦ (MeasureTheory.measurePreserving_eval
      (fun _ : Fin 35 ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) j).hasLaw
  have hk : 25 * Real.log (2 / (1 / 2 : ℝ)) ≤ (35 : ℝ) := by
    have h4 : (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num only
    linarith [Real.log_two_lt_d9]
  have ht : Real.log (9 * (Fintype.card (Fin 2) : ℝ)) / Real.log (1 + (1 : ℝ)) ≤ (5 : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Fintype.card_fin]
    norm_num only
    rw [div_le_iff₀ hlog2_pos]
    have hle : Real.log 18 ≤ Real.log ((2 : ℝ) ^ (5 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hle
    norm_num only at hle
    linarith
  have hmax : hB.isHermitian.maxEigenvalue = 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj⟩ := hB.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      set v := hB.isHermitian.eigenvectorBasis j
      have hv_norm : ‖v‖ = 1 := hB.isHermitian.eigenvectorBasis.norm_eq_one j
      have hv_eig : B.toEuclideanLin v = hB.isHermitian.eigenvalues j • v :=
        hB.isHermitian.toEuclideanLin_eigenvectorBasis j
      have h_inner_eig : ⟪v, B.toEuclideanLin v⟫_ℝ = hB.isHermitian.maxEigenvalue := by
        rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hj]
      have h_inner_diag : ⟪v, B.toEuclideanLin v⟫_ℝ = 2 * v 0 ^ 2 + v 1 ^ 2 := by
        simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          Matrix.mulVec_diagonal]
        ring
      have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        have hsq := EuclideanSpace.real_norm_sq_eq v
        rw [hv_norm, one_pow, Fin.sum_univ_two] at hsq
        exact hsq.symm
      linarith [sq_nonneg (v 1)]
    · have hlo := hB.isHermitian.dotProduct_le_maxEigenvalue_mul ![(1 : ℝ), 0]
      have hdot1 : ![(1 : ℝ), 0] ⬝ᵥ B *ᵥ ![(1 : ℝ), 0] = 2 := by
        simp [B, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
      have hdot2 : ![(1 : ℝ), 0] ⬝ᵥ ![(1 : ℝ), 0] = 1 := by
        simp [dotProduct, Fin.sum_univ_two]
      rw [hdot1, hdot2, mul_one] at hlo
      exact hlo
  have hpac := prop_power_method_pac P B hB 35 5 g hindep hgauss 1 (1 / 2)
    zero_lt_one (by norm_num) hk ht
  rw [hmax, show (1 + (1 : ℝ)) * 2 = 4 by norm_num] at hpac
  dsimp only [B] at hpac
  exact ⟨Ω, inferInstance, P, g, hB, inferInstance, hindep, hgauss, hk, ht, hmax, hpac⟩

end PowerMethod

/-! ### 3. Concrete Benchmark ANOVA Model Dimension Calculations -/

section BenchmarkDimensions

/-- Exact ANOVA approximation space dimension formula
$k_s = \sum_{|S| \le s} \prod_{j \in S} (n_j - 1)$ from Lemma `LemEstimK`. -/
def anovaDimFormula {d : ℕ} (n : Fin d → ℕ) (s : ℕ) : ℕ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s), ∏ j ∈ S, (n j - 1)

/-- Defining equation for `anovaDimFormula`. -/
theorem anovaDimFormula_def {d : ℕ} (n : Fin d → ℕ) (s : ℕ) :
    anovaDimFormula n s =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s),
        ∏ j ∈ S, (n j - 1) := by rfl

private lemma filter_card_le_eq_biUnion_powersetCard (d s : ℕ) :
    Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s) =
      (Finset.range (s + 1)).biUnion
        (fun r ↦ (Finset.univ : Finset (Fin d)).powersetCard r) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
  exact ⟨fun h ↦ ⟨S.card, h, rfl⟩, fun ⟨r, hr, hcard⟩ ↦ hcard ▸ hr⟩

private lemma pairwiseDisjoint_powersetCard (d s : ℕ) :
    ((Finset.range (s + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun r ↦ (Finset.univ : Finset (Fin d)).powersetCard r) := by
  intro r _ r' _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro S hS hS'
  exact hne ((Finset.mem_powersetCard.mp hS).2.symm.trans (Finset.mem_powersetCard.mp hS').2)

/-- Decomposition of `anovaDimFormula` by interaction order `r ≤ s`. -/
theorem anovaDimFormula_eq_sum_powersetCard {d : ℕ} (n : Fin d → ℕ) (s : ℕ) :
    anovaDimFormula n s =
      ∑ r ∈ Finset.range (s + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard r, ∏ j ∈ S, (n j - 1) := by
  rw [anovaDimFormula_def, filter_card_le_eq_biUnion_powersetCard,
    Finset.sum_biUnion (pairwiseDisjoint_powersetCard d s)]

/-- For uniform grid sizes `n j = m`, `anovaDimFormula (fun _ ↦ m) s` equals
$\sum_{r=0}^s \binom{d}{r} (m - 1)^r$. -/
theorem anovaDimFormula_const (d m s : ℕ) :
    anovaDimFormula (fun _ : Fin d ↦ m) s =
      ∑ r ∈ Finset.range (s + 1), d.choose r * (m - 1) ^ r := by
  rw [anovaDimFormula_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm :
      ∀ S ∈ (Finset.univ : Finset (Fin d)).powersetCard r,
        (∏ _j ∈ S, (m - 1)) = (m - 1) ^ r := fun S hS ↦ by
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_fin, smul_eq_mul]

private lemma sum_powersetCard_one {α : Type*} (t : Finset α) (a : α → ℕ) :
    ∑ S ∈ t.powersetCard 1, ∏ j ∈ S, a j = ∑ j ∈ t, a j := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.powersetCard_succ_insert hx, Finset.sum_union]
    · simp only [Finset.powersetCard_zero, Finset.image_singleton, Finset.sum_singleton,
        Finset.prod_insert (Finset.notMem_empty x), Finset.prod_empty, mul_one,
        ih, Finset.sum_insert hx]
      ring
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      simp only [Finset.powersetCard_zero, Finset.image_singleton,
        Finset.mem_singleton] at hS₂
      subst hS₂
      exact hx ((Finset.mem_powersetCard.mp hS₁).1 (Finset.mem_insert_self x ∅))

private lemma sum_powersetCard_two {α : Type*} (t : Finset α) (a : α → ℕ) :
    2 * (∑ S ∈ t.powersetCard 2, ∏ j ∈ S, a j) + ∑ j ∈ t, a j ^ 2 = (∑ j ∈ t, a j) ^ 2 := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.powersetCard_succ_insert hx, Finset.sum_union]
    · have himg :
          ∑ S ∈ (t.powersetCard 1).image (insert x), ∏ j ∈ S, a j = a x * ∑ j ∈ t, a j := by
        rw [Finset.sum_image]
        · have hterm :
              ∀ T ∈ t.powersetCard 1, (∏ j ∈ insert x T, a j) = a x * ∏ j ∈ T, a j := by
            intro T hT
            have hxT : x ∉ T := fun h ↦ hx ((Finset.mem_powersetCard.mp hT).1 h)
            exact Finset.prod_insert hxT
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powersetCard_one]
        · intro T₁ hT₁ T₂ hT₂ heq
          have hx₁ : x ∉ T₁ := fun h ↦ hx ((Finset.mem_powersetCard.mp hT₁).1 h)
          have hx₂ : x ∉ T₂ := fun h ↦ hx ((Finset.mem_powersetCard.mp hT₂).1 h)
          simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using
            congrArg (fun S ↦ S.erase x) heq
      rw [himg, Finset.sum_insert hx, Finset.sum_insert hx]
      linarith
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact hx ((Finset.mem_powersetCard.mp hS₁).1 (Finset.mem_insert_self x T))

/-- Exact order-`0` ANOVA dimension: `anovaDimFormula n 0 = 1`. -/
theorem anovaDimFormula_zero {d : ℕ} (n : Fin d → ℕ) :
    anovaDimFormula n 0 = 1 := by
  rw [anovaDimFormula_eq_sum_powersetCard, Finset.sum_range_one]
  simp

/-- Exact order-`1` ANOVA dimension: `anovaDimFormula n 1 = 1 + ∑ j, (n j - 1)`. -/
theorem anovaDimFormula_one {d : ℕ} (n : Fin d → ℕ) :
    anovaDimFormula n 1 = 1 + ∑ j : Fin d, (n j - 1) := by
  rw [anovaDimFormula_eq_sum_powersetCard, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
    sum_powersetCard_one]

/-- Exact order-`2` ANOVA dimension formula via Newton's identity:
`2 * anovaDimFormula n 2 = 2 + 2 * (∑ j, a j) + ((∑ j, a j) ^ 2 - ∑ j, a j ^ 2)` where
`a j = n j - 1`. -/
theorem two_mul_anovaDimFormula_two {d : ℕ} (n : Fin d → ℕ) :
    2 * anovaDimFormula n 2 =
      2 + 2 * ∑ j : Fin d, (n j - 1) +
        ((∑ j : Fin d, (n j - 1)) ^ 2 - ∑ j : Fin d, (n j - 1) ^ 2) := by
  rw [anovaDimFormula_eq_sum_powersetCard, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
    sum_powersetCard_one]
  have h2 := sum_powersetCard_two (Finset.univ : Finset (Fin d)) (fun j ↦ n j - 1)
  omega

/-- Sobol's product function benchmark (Section 5.2, L2125): $d = 8$, $n_j = 3$, $s = 3$ yields
$k_3 = 577$. -/
theorem anovaDimFormula_sobol :
    anovaDimFormula (fun _ : Fin 8 ↦ 3) 3 = 577 := by
  rw [anovaDimFormula_const, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  decide

/-- Energy Efficiency dataset benchmark at $s = 1$ (Section 5.3, L2198):
$d = 3$, $(n_1, n_2, n_3) = (12, 4, 16)$ yields $k_1 = 30$. -/
theorem anovaDimFormula_energy_one :
    anovaDimFormula ![12, 4, 16] 1 = 30 := by
  rw [anovaDimFormula_one]
  norm_num [Fin.sum_univ_three]

/-- Energy Efficiency dataset benchmark at $s = 2$ (Section 5.3, L2198):
$d = 3$, $(n_1, n_2, n_3) = (12, 4, 16)$ yields $k_2 = 273$. -/
theorem anovaDimFormula_energy_two :
    anovaDimFormula ![12, 4, 16] 2 = 273 := by
  have h := two_mul_anovaDimFormula_two ![12, 4, 16]
  norm_num [Fin.sum_univ_three] at h
  omega

/-- Multinary Perovskite Oxides dataset benchmark at $s = 1$ (Section 5.4, L2280):
$d = 4$, $(n_1, n_2, n_3, n_4) = (39, 38, 39, 38)$ yields $k_1 = 151$. -/
theorem anovaDimFormula_perovskite_one :
    anovaDimFormula ![39, 38, 39, 38] 1 = 151 := by
  rw [anovaDimFormula_one]
  norm_num [Fin.sum_univ_four]

/-- Multinary Perovskite Oxides dataset benchmark at $s = 2$ (Section 5.4, L2281):
$d = 4$, $(n_1, n_2, n_3, n_4) = (39, 38, 39, 38)$ yields $k_2 = 8588$. -/
theorem anovaDimFormula_perovskite_two :
    anovaDimFormula ![39, 38, 39, 38] 2 = 8588 := by
  have h := two_mul_anovaDimFormula_two ![39, 38, 39, 38]
  norm_num [Fin.sum_univ_four] at h
  omega

end BenchmarkDimensions

end Papers.arxiv_2609_38749
